import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1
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
private def s2546962 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 15704342552) (lf 90119) (lf 90119)) (lf 15637881001) (lf 99740291179273090748661770) (lf 1657386792259289136)) (node (node (lf 114910844559503) (lf 16241279011) (lf 114910844559503) (lf 114910844559503)) (lf 62126769446953) (lf 63228026200147) (lf 2072769)) (node (node (lf 50031738740763) (lf 14630469699) (lf 50031738740763) (lf 50031738740763)) (lf 100617327796375) (lf 121510733373595) (lf 3162419)) (node (node (lf 53328528777233) (lf 15704457322) (lf 53328528777233) (lf 53328528777233)) (lf 139100905906333) (lf 958565) (lf 3457387))) (node (node (node (lf 4765048839) (lf 10469810204) (lf 4765048839) (lf 4765048839)) (lf 837765199746654370) (lf 7315496973) (lf 134156727894226)) (node (node (lf 12013707411) (lf 128654538260526) (lf 12013707411) (lf 12013707411)) (lf 132504104607889) (lf 5704933397) (lf 3482023)) (node (node (lf 837756402579759250) (lf 131955220676686) (lf 837756402579759250) (lf 837756402579759250)) (lf 66524816023577) (lf 105180088500219139439820828) (lf 3522881)) (node (lf 319523) (lf 869298094524989600) (lf 66528037642313) (lf 3342711))) (node (node (node (lf 95118293082253) (lf 117658348077086) (lf 95118293082253) (lf 95118293082253)) (lf 12684992683) (lf 113813078204559) (lf 991335)) (node (node (lf 116560313360530) (lf 131953610063926) (lf 116560313360530) (lf 116560313360530)) (lf 133603213598867) (lf 5973401671) (lf 3522841)) (node (node (lf 8117288054694580748428) (lf 15369715802) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 103916399648923) (lf 139103053717661) (lf 3490127)) (node (lf 1482915) (lf 1630279) (lf 130307900137643) (lf 10939924496))) (node (node (node (lf 113810124972175) (lf 12483584058) (lf 113810124972175) (lf 113810124972175)) (lf 96768768688294) (lf 123709085573325) (lf 66528306077785)) (node (node (lf 118209782210711) (lf 12483231802) (lf 118209782210711) (lf 118209782210711)) (lf 16443154611) (lf 53332287348761) (lf 3309861)) (node (node (lf 87971601760398) (lf 15705350250) (lf 87971601760398) (lf 87971601760398)) (lf 68723839311917) (lf 15101305049) (lf 3440993)) (node (lf 1035927981128999074) (lf 7047159881) (lf 139104396091627) (lf 10469212184)))) (node (node (node (node (lf 155659) (lf 16912449560) (lf 155659) (lf 155659)) (lf 32438747504683) (lf 129207314784459) (lf 132506789224625)) (node (node (lf 7674638256168252833928) (lf 16912769148) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 97318524526737) (lf 118211795902611) (lf 138554573062336)) (node (node (lf 85232590831888008332066826) (lf 15704342595) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 828762948696850582) (lf 120410617757850) (lf 3359035)) (node (node (lf 53330676293657) (lf 138554572243056) (lf 53330676293657) (lf 53330676293657)) (lf 35738222010417) (lf 2007269) (lf 3342701))) (node (node (node (lf 9740205152083120300038) (lf 131951865233436) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 1417261) (lf 15906480331) (lf 133605831098546)) (node (node (lf 14161207443) (lf 138550143057966) (lf 14161207443) (lf 14161207443)) (lf 1466419) (lf 6241820693) (lf 3178761)) (node (node (lf 1286173) (lf 119861129461846) (lf 1286173) (lf 1286173)) (lf 864792845495992488) (lf 139103322218715) (lf 3227973)) (node (lf 1368227) (lf 811075) (lf 108807751456828358694338600) (lf 3187075))) (node (node (node (lf 17043571204107) (lf 15369224222) (lf 17043571204107) (lf 17043571204107)) (lf 15906250925) (lf 113813011087502) (lf 942167)) (node (node (lf 17044108140551) (lf 105565599039546) (lf 17044108140551) (lf 17044108140551)) (lf 3825639475) (lf 119311441748167) (lf 3490077)) (node (node (lf 8117414157133615890572) (lf 133055537627226) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 103366643826842) (lf 9298167940976811344028) (lf 3293523)) (node (lf 1482925) (lf 127008023060679) (lf 1062978719843958954) (lf 105562780467216))) (node (node (node (lf 113260302041231) (lf 13825761358) (lf 113260302041231) (lf 113260302041231)) (lf 1450033) (lf 132505178595529) (lf 1711436585663037532)) (node (node (lf 84628054252200188107210760) (lf 117660629778496) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 12685058197) (lf 66526963769417) (lf 3309863)) (node (node (lf 35736342749213) (lf 16242221170) (lf 35736342749213) (lf 35736342749213)) (lf 106115557187765) (lf 1013430876934635680) (lf 3539297)) (node (lf 7046766631) (lf 15638012103) (lf 139104127639725) (lf 11677319192)))) (node (node (node (node (lf 1006706695) (lf 100066027552796) (lf 1006706695) (lf 1006706695)) (lf 58827026554891) (lf 128657491853515) (lf 7852679251)) (node (node (lf 1812127763) (lf 11677491246) (lf 1812127763) (lf 1812127763)) (lf 132503030849705) (lf 120410953375891) (lf 3227907)) (node (node (lf 120407194837147) (lf 16912449603) (lf 120407194837147) (lf 120407194837147)) (lf 35737953558581) (lf 68725987057755) (lf 3522875)) (node (lf 123705863954589) (lf 1441187618913452064) (lf 128108608643271) (lf 3457393))) (node (node (node (lf 1812062219) (lf 10603487262) (lf 1812062219) (lf 1812062219)) (lf 7315234859) (lf 15906611405) (lf 68727597867093)) (node (node (lf 7748434236364146507923) (lf 113261912113206) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 100617462112403) (lf 14832804051) (lf 3178773)) (node (node (lf 51131384569877) (lf 126458199326806) (lf 51131384569877) (lf 51131384569877)) (lf 1531963) (lf 139103053766861) (lf 3162439)) (node (lf 434211) (lf 827469) (lf 1080992018976014504) (lf 3416479))) (node (node (node (lf 43432789811215) (lf 133051511095326) (lf 43432789811215) (lf 43432789811215)) (lf 1433647) (lf 53331750412361) (lf 712759)) (node (node (lf 30238650327059) (lf 119859250413626) (lf 30238650327059) (lf 30238650327059)) (lf 3825639445) (lf 118761685926086) (lf 3440927)) (node (node (lf 10551681742394114621454) (lf 126458870415456) (lf 10551681742394114621454) (lf 10551681742394114621454)) (lf 35738222026805) (lf 1843297) (lf 3391835)) (node (lf 1368103) (lf 126458200129735) (lf 68727060930667) (lf 119856431841296))) (node (node (node (lf 18143082815497) (lf 14631067738) (lf 18143082815497) (lf 18143082815497)) (lf 62125695688745) (lf 132506252353741) (lf 16980549869)) (node (node (lf 32437673631771) (lf 126456722931776) (lf 32437673631771) (lf 32437673631771)) (lf 3825655847) (lf 123709622509769) (lf 3309867)) (node (node (lf 53328528793625) (lf 16913309820) (lf 53328528793625) (lf 53328528793625)) (lf 139100906021045) (lf 106994141370980030466244642) (lf 3309923)) (node (lf 7046897705) (lf 15638143177) (lf 9298226494919463764140) (lf 548888)))) (node (node (node (node (lf 2617368583) (lf 113260167282716) (lf 2617368583) (lf 2617368583)) (lf 102816082665643) (lf 6241787981) (lf 7718199347)) (node (node (lf 5570256915) (lf 123156980039726) (lf 5570256915) (lf 5570256915)) (lf 106114751766673) (lf 1089990970819895442) (lf 3293443)) (node (node (lf 102815008776339) (lf 13825253454) (lf 102815008776339) (lf 102815008776339)) (lf 35737953542169) (lf 68725987057749) (lf 3408193)) (node (lf 106113677893777) (lf 12953559217) (lf 127558852591782) (lf 3342709))) (node (node (node (lf 1155085) (lf 102265185058846) (lf 1155085) (lf 1155085)) (lf 4094009357) (lf 1504246261309063238) (lf 139104664576181)) (node (node (lf 10182981046451145187346) (lf 12214640694) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 133602810945683) (lf 14564368533) (lf 3277079)) (node (node (lf 121508719730843) (lf 14362280022) (lf 121508719730843) (lf 121508719730843)) (lf 1414163272302936090) (lf 123709890928797) (lf 3342667)) (node (lf 827445) (lf 1876169) (lf 1630362445917470762) (lf 3383707))) (node (node (node (lf 25840603750407) (lf 11678277678) (lf 25840603750407) (lf 25840603750407)) (lf 1360113478899384334) (lf 62127843434513) (lf 8121131065)) (node (node (lf 84023517546404981246148614) (lf 126456320278586) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 7852171285) (lf 1777753) (lf 3178789)) (node (node (lf 1288046537603203086) (lf 15033368672) (lf 1288046537603203086) (lf 1288046537603203086)) (lf 68723570860085) (lf 1585320401323098144) (lf 3244381)) (node (lf 127005875314855) (lf 4899528713) (lf 68727060930637) (lf 131951059927056))) (node (node (node (lf 82209907429036952849072136) (lf 15436374118) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 35737416605713) (lf 132506252353681) (lf 139104664395965)) (node (node (lf 32437673615379) (lf 12885884992) (lf 32437673615379) (lf 32437673615379)) (lf 3691307031) (lf 1558296054712647706) (lf 3440943)) (node (node (lf 18143888220177) (lf 15436021862) (lf 18143888220177) (lf 18143888220177)) (lf 106115557138589) (lf 1089999767986790562) (lf 3309929)) (node (lf 12416589993) (lf 50033081294923) (lf 62129454063665) (lf 15033171992))))) (node (node (node (node (node (lf 155655) (lf 16107044888) (lf 155655) (lf 155655)) (lf 15637749897) (lf 99740291233316286277107722) (lf 16175177961)) (node (node (lf 7674566190327676371080) (lf 16241680498) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 62125695639569) (lf 102158438002440724053245970) (lf 1974497)) (node (node (lf 50031738707987) (lf 15033172035) (lf 50031738707987) (lf 50031738707987)) (lf 828762948696850582) (lf 120960977617098) (lf 3309875)) (node (node (lf 53330676293661) (lf 138554169589866) (lf 53330676293661) (lf 53330676293661)) (lf 9298023808194401697964) (lf 1876195) (lf 3506539))) (node (node (node (lf 13745036271623) (lf 15369207836) (lf 13745036271623) (lf 13745036271623)) (lf 1053937981860438178) (lf 59929625468941) (lf 134156727894194)) (node (node (lf 14161191059) (lf 131953073193006) (lf 14161191059) (lf 14161191059)) (lf 8855301943827497320616) (lf 6241853525) (lf 3514795)) (node (node (lf 981871590655615122) (lf 133054732320846) (lf 981871590655615122) (lf 981871590655615122)) (lf 94300641405253634983526424) (lf 105181121517887267174711324) (lf 3547567)) (node (lf 352291) (lf 581699) (lf 66528037642281) (lf 3424633))) (node (node (node (lf 112710479126669) (lf 119857371365406) (lf 112710479126669) (lf 112710479126669)) (lf 11611234445) (lf 114363102478534) (lf 991319)) (node (node (lf 116560313417877) (lf 133053121708086) (lf 116560313417877) (lf 116560313417877)) (lf 6863008549520194945170) (lf 5973401623) (lf 3162395)) (node (node (lf 8117414157133615939732) (lf 126458467762266) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 103916399583387) (lf 139103053652125) (lf 3539279)) (node (lf 1417385) (lf 98531217821732469624815622) (lf 129207851638955) (lf 95667175669776))) (node (node (node (lf 113811198713999) (lf 12886237248) (lf 113811198713999) (lf 113811198713999)) (lf 96768768688270) (lf 132505178595533) (lf 66527500640313)) (node (node (lf 100066162565266) (lf 138550948364346) (lf 100066162565266) (lf 100066162565266)) (lf 12685090997) (lf 66526426882073) (lf 3326245)) (node (node (lf 87421510402190) (lf 16107044965) (lf 87421510402190) (lf 87421510402190)) (lf 68723839311901) (lf 15101304993) (lf 3473761)) (node (lf 1384489) (lf 7047028745) (lf 132507057873101) (lf 10603446296)))) (node (node (node (node (lf 9518817198302440800262) (lf 86871887822876) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 58827026571307) (lf 129207314800843) (lf 1085497268139327664)) (node (node (lf 1204243) (lf 100067235512366) (lf 1204243) (lf 1204243)) (lf 132503030849709) (lf 133605361361107) (lf 3162371)) (node (node (lf 85232590957988797898440714) (lf 16107044931) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 101167352037526) (lf 1810525) (lf 3391803)) (node (node (lf 53330676293649) (lf 16241328242) (lf 53330676293649) (lf 53330676293649)) (lf 35737953509409) (lf 1892455) (lf 3285391))) (node (node (node (lf 13423149193) (lf 133051376877596) (lf 13423149193) (lf 13423149193)) (lf 3288703019) (lf 13758980237) (lf 2007157)) (node (node (lf 12013756563) (lf 102266795671606) (lf 12013756563) (lf 12013756563)) (lf 63225878454323) (lf 7852433429) (lf 3178765)) (node (node (lf 15944730714125) (lf 123159664394326) (lf 15944730714125) (lf 15944730714125)) (lf 105565532897460) (lf 123709890977949) (lf 3260741)) (node (lf 1400995) (lf 630857) (lf 132506789404873) (lf 3219847))) (node (node (node (lf 17043571204103) (lf 126454441230366) (lf 17043571204103) (lf 17043571204103)) (lf 12684992653) (lf 1712209) (lf 942135)) (node (node (lf 30238650343447) (lf 12482797626) (lf 30238650343447) (lf 30238650343447)) (lf 4094074931) (lf 119311441748119) (lf 3522845)) (node (node (lf 1302559) (lf 14630715482) (lf 1302559) (lf 1302559)) (lf 103366643761306) (lf 9298167940976811278492) (lf 3342675)) (node (lf 1876141) (lf 127008023109831) (lf 129758144315562) (lf 9664225296))) (node (node (node (lf 113261375783055) (lf 14362001443) (lf 113261375783055) (lf 113261375783055)) (lf 35737416622125) (lf 114912858284177) (lf 1711436585663037500)) (node (node (lf 84628054252200188107194376) (lf 119859653066816) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 16443220149) (lf 53332287234073) (lf 3326247)) (node (node (lf 53328528793629) (lf 983141) (lf 53328528793629) (lf 53328528793629)) (lf 106115557187757) (lf 1859683) (lf 3162467)) (node (lf 3825606697) (lf 13490512009) (lf 130307900154029) (lf 12214255640)))) (node (node (node (node (lf 1543577607) (lf 102265050841116) (lf 1543577607) (lf 1543577607)) (lf 58827831861259) (lf 128657491869899) (lf 7852679219)) (node (node (lf 3422740499) (lf 113261375242286) (lf 3422740499) (lf 3422740499)) (lf 106114751783057) (lf 133605092909203) (lf 3252619)) (node (node (lf 102814874558611) (lf 117661569302606) (lf 102814874558611) (lf 102814874558611)) (lf 35737953558553) (lf 53332555816989) (lf 3277117)) (node (lf 106113677910161) (lf 1441187618913386528) (lf 127008828350631) (lf 3482023))) (node (node (node (lf 2885902347) (lf 10940039198) (lf 2885902347) (lf 2885902347)) (lf 4094042157) (lf 15906480269) (lf 68727597867061)) (node (node (lf 1220629) (lf 117659958689846) (lf 1220629) (lf 1220629)) (lf 133602945179827) (lf 16443416787) (lf 3227925)) (node (node (lf 85837127663781805736280084) (lf 128657222615126) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 33539064422427) (lf 121510733389981) (lf 3211591)) (node (lf 434217) (lf 11953940565911115726914) (lf 1925227) (lf 3473789))) (node (node (node (lf 43433863553039) (lf 10604183582) (lf 43433863553039) (lf 43433863553039)) (lf 26941189349391) (lf 62127843434569) (lf 13798705061769037660214)) (node (node (lf 47830836371475) (lf 123157785346106) (lf 47830836371475) (lf 47830836371475)) (lf 7852204085) (lf 118761685926038) (lf 3473695)) (node (node (lf 1288047087694594070) (lf 128657893703776) (lf 1288047087694594070) (lf 1288047087694594070)) (lf 35738222026797) (lf 53332555800657) (lf 3473755)) (node (lf 88859811120682653817520134) (lf 1646665) (lf 62129722712141) (lf 123154966773776))) (node (node (node (lf 26939175837705) (lf 15033720928) (lf 26939175837705) (lf 26939175837705)) (lf 35737416622097) (lf 123709085556881) (lf 16980549853)) (node (node (lf 50029859676187) (lf 128655746220096) (lf 50029859676187) (lf 50029859676187)) (lf 3825655831) (lf 123159866671304) (lf 3326251)) (node (node (lf 35736342749201) (lf 128658296356966) (lf 35736342749201) (lf 35736342749201)) (lf 103916399599773) (lf 133606435250403) (lf 3342691)) (node (lf 11879653543) (lf 14564270217) (lf 9298240007367613317292) (lf 13825064984)))) (node (node (node (node (lf 4764852231) (lf 117658213859356) (lf 4764852231) (lf 4764852231)) (lf 129204361732267) (lf 5436448781) (lf 134706483716307)) (node (node (lf 5570453523) (lf 11677769774) (lf 5570453523) (lf 5570453523)) (lf 132504104607917) (lf 1744981) (lf 3326211)) (node (node (lf 120407194820755) (lf 15369617486) (lf 120407194820755) (lf 120407194820755)) (lf 66524816023605) (lf 53332555767837) (lf 3440961)) (node (lf 123705863938193) (lf 12953559201) (lf 127008761233574) (lf 3252619))) (node (node (node (lf 42333143965709) (lf 105563719991326) (lf 42333143965709) (lf 42333143965709)) (lf 7315365933) (lf 1504246261309063182) (lf 134706483601589)) (node (node (lf 10182981059645284720658) (lf 15369420854) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 102816619585683) (lf 16443482325) (lf 3375385)) (node (node (lf 103914654638229) (lf 138552827412566) (lf 103914654638229) (lf 103914654638229)) (lf 11584825526706189451290) (lf 139103322218701) (lf 3359055)) (node (lf 10773348927599370633250) (lf 1745101) (lf 1630362445917274154) (lf 9663873040))) (node (node (node (lf 43432789794823) (lf 12214255651) (lf 43432789794823) (lf 43432789794823)) (lf 1360112928808026126) (lf 62128917192781) (lf 8121032793)) (node (node (lf 100615985488019) (lf 128655343566906) (lf 100615985488019) (lf 100615985488019)) (lf 93091568025198314593337364) (lf 53332287348821) (lf 3195173)) (node (node (lf 88521357615255) (lf 138553498501216) (lf 88521357615255) (lf 88521357615255)) (lf 68723570860077) (lf 1585320401323032608) (lf 3318163)) (node (lf 127005875364007) (lf 5973352521) (lf 68727060930605) (lf 133050571571216))) (node (node (node (lf 114908697059469) (lf 15704809578) (lf 114908697059469) (lf 114908697059469)) (lf 62126769446957) (lf 8265082710607389065360) (lf 1139544861982818492)) (node (node (lf 50029859659795) (lf 138551351017536) (lf 50029859659795) (lf 50029859659795)) (lf 101717107957927) (lf 1558296054712582170) (lf 3457327)) (node (node (lf 35736342732825) (lf 138553901154406) (lf 35736342732825) (lf 35736342732825)) (lf 106115557073053) (lf 827491) (lf 3342697)) (node (lf 11879653513) (lf 58829979639883) (lf 1657386792527921232) (lf 827416))))) (node (node (node (node (node (lf 286727) (lf 16241279000) (lf 286727) (lf 286727)) (lf 8560118009301034123400) (lf 120410416455883) (lf 16175177905)) (node (node (lf 7674638256168252850316) (lf 983075) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 62126769446929) (lf 120410953392339) (lf 1974465)) (node (node (lf 50031738707979) (lf 1876035) (lf 50031738707979) (lf 50031738707979)) (lf 101167352135846) (lf 120960977617050) (lf 3473717)) (node (node (lf 35736342700049) (lf 133057014022256) (lf 35736342700049) (lf 35736342700049)) (lf 9298023808193998979228) (lf 1908965) (lf 3539307))) (node (node (node (lf 22541129293831) (lf 126454307012636) (lf 22541129293831) (lf 22541129293831)) (lf 1053944578930204834) (lf 14027432139) (lf 134156727763122)) (node (node (lf 10403111059) (lf 133052584837166) (lf 10403111059) (lf 10403111059)) (lf 8855234388183685070992) (lf 7852466261) (lf 3547567)) (node (node (lf 981886983818403986) (lf 13825409102) (lf 981886983818403986) (lf 981886983818403986)) (lf 106115288719541) (lf 123709890978005) (lf 3178821)) (node (lf 417827) (lf 614467) (lf 62129453998121) (lf 3449251))) (node (node (node (lf 112161729937549) (lf 123155906297886) (lf 112161729937549) (lf 112161729937549)) (lf 15906218155) (lf 114363102478478) (lf 991287)) (node (node (lf 1237015) (lf 12214796342) (lf 1237015) (lf 1237015)) (lf 8929061900174174208146) (lf 5839151127) (lf 3244315)) (node (node (lf 8117414157133615939724) (lf 128657491050586) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 846779546229620890) (lf 9298167940976811344076) (lf 3162451)) (node (lf 1482921) (lf 118211393167559) (lf 129758144512202) (lf 100065222246416))) (node (node (node (lf 113811198828687) (lf 1335363) (lf 113811198828687) (lf 113811198828687)) (lf 96768768655502) (lf 114912858316945) (lf 13872496542763149099064)) (node (node (lf 117658348609682) (lf 12885450816) (lf 117658348609682) (lf 117658348609682)) (lf 12416622741) (lf 66526963769429) (lf 3162407)) (node (node (lf 1318945) (lf 16108003440) (lf 1318945) (lf 1318945)) (lf 68723570810909) (lf 15101272273) (lf 3490145)) (node (lf 3288670247) (lf 14027399367) (lf 132507057873069) (lf 286744)))) (node (node (node (node (lf 1335443) (lf 10940022812) (lf 1335443) (lf 1335443)) (lf 58827831877675) (lf 119860593524939) (lf 1990771)) (node (node (lf 1543675923) (lf 102266258800686) (lf 1543675923) (lf 1543675923)) (lf 106114751783081) (lf 133604958691475) (lf 3187075)) (node (node (lf 87421711769747) (lf 16241279043) (lf 87421711769747) (lf 87421711769747)) (lf 100617260679318) (lf 53332555817045) (lf 3473723)) (node (node (lf 88521357631633) (lf 138554706460786) (lf 88521357631633) (lf 88521357631633)) (lf 11806208974138999439392) (lf 7047274535) (lf 3375473))) (node (node (node (lf 1006739467) (lf 10469965852) (lf 1006739467) (lf 1006739467)) (lf 4094009387) (lf 14832771277) (lf 68727597867123)) (node (node (lf 14161240211) (lf 105565330604086) (lf 14161240211) (lf 14161240211)) (lf 92487031301390908245950482) (lf 102762974726248130400632852) (lf 3244301)) (node (node (lf 33537050976269) (lf 14362124374) (lf 33537050976269) (lf 33537050976269)) (lf 105565532897448) (lf 139103053766869) (lf 3293509)) (node (lf 1466531) (lf 696393) (lf 132506789404841) (lf 3375485))) (node (node (node (lf 43431850270727) (lf 128653464518686) (lf 43431850270727) (lf 43431850270727)) (lf 15906349229) (lf 53331750412365) (lf 843863)) (node (node (lf 47830836387863) (lf 113262180548666) (lf 47830836387863) (lf 47830836387863)) (lf 3557187605) (lf 119311441649815) (lf 3359007)) (node (node (lf 17044242358287) (lf 138553095848026) (lf 17044242358287) (lf 17044242358287)) (lf 102816283967642) (lf 9298154428528259072156) (lf 3424597)) (node (lf 1876149) (lf 117661570236615) (lf 129207784521898) (lf 113259361976336))) (node (node (node (lf 113261375897743) (lf 14362632278) (lf 113261375897743) (lf 113261375897743)) (lf 62125695688749) (lf 123709085573265) (lf 1711436585662906428)) (node (node (lf 1269787) (lf 123158187999296) (lf 1269787) (lf 1269787)) (lf 1499191) (lf 66526963769369) (lf 3162411)) (node (node (lf 18144022437905) (lf 1876088) (lf 18144022437905) (lf 18144022437905)) (lf 106115557187741) (lf 106993846205060452603936802) (lf 3195235)) (node (lf 3288670217) (lf 14564335817) (lf 9298240007368016167116) (lf 12482723864)))) (node (node (node (node (lf 2617319431) (lf 105563585773596) (lf 2617319431) (lf 2617319431)) (lf 90067113590792198824411146) (lf 6241755211) (lf 64329148424243)) (node (node (lf 5570224147) (lf 117659421818926) (lf 5570224147) (lf 5570224147)) (lf 132504104607919) (lf 133605361344659) (lf 3260675)) (node (node (lf 120407060603027) (lf 119860592590926) (lf 120407060603027) (lf 120407060603027)) (lf 66524816023607) (lf 68725718605909) (lf 3350935)) (node (lf 123705863954577) (lf 1441187618644951072) (lf 127558852821190) (lf 3506545))) (node (node (node (lf 5033385995) (lf 95668115193886) (lf 5033385995) (lf 5033385995)) (lf 3288702989) (lf 8707854109071898132620) (lf 112434528969722038816768052)) (node (node (lf 15944596496403) (lf 119858981978166) (lf 15944596496403) (lf 15944596496403)) (lf 102816485367955) (lf 14832836821) (lf 3277077)) (node (node (lf 85837127663781805736280076) (lf 131955757547606) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 1414163272303001642) (lf 139103053766813) (lf 3342663)) (node (lf 434221) (lf 1679561) (lf 59930565173323) (lf 3506557))) (node (node (node (lf 25840603750411) (lf 138549069316126) (lf 25840603750411) (lf 25840603750411)) (lf 1360113478899417126) (lf 62128917192783) (lf 8121131113)) (node (node (lf 30238650327047) (lf 12483076154) (lf 30238650327047) (lf 30238650327047)) (lf 4094074901) (lf 118761685827734) (lf 3490079)) (node (node (lf 1288047087694594062) (lf 131956428636256) (lf 1288047087694594062) (lf 1288047087694594062)) (lf 35738222026781) (lf 1585320401323098192) (lf 3490139)) (node (lf 100617059377319) (lf 5973286983) (lf 62129722712109) (lf 126453501706256))) (node (node (node (lf 44531361882121) (lf 1876003) (lf 44531361882121) (lf 44531361882121)) (lf 62126769446959) (lf 132506252353737) (lf 16980549821)) (node (node (lf 50029725442067) (lf 131954281152576) (lf 50029725442067) (lf 50029725442067)) (lf 3691405351) (lf 1794139) (lf 3359023)) (node (node (lf 53328528793617) (lf 131956831289446) (lf 53328528793617) (lf 53328528793617)) (lf 139100906021037) (lf 1053968771944571042) (lf 3178857)) (node (lf 12416524455) (lf 15638012041) (lf 1974385) (lf 14362001432)))) (node (node (node (node (lf 2617434119) (lf 119857237147676) (lf 2617434119) (lf 2617434119)) (lf 129205167038635) (lf 7315628109) (lf 134706483716275)) (node (node (lf 10134659219) (lf 15369355310) (lf 10134659219) (lf 10134659219)) (lf 106114751733905) (lf 5973385299) (lf 3350935)) (node (node (lf 120409073901723) (lf 126457662455886) (lf 120409073901723) (lf 120409073901723)) (lf 35737953443865) (lf 68725987057741) (lf 3473729)) (node (lf 123708011454621) (lf 12953526449) (lf 1908841) (lf 3277175))) (node (node (node (lf 9887797121270329483274) (lf 10603749406) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 7315234829) (lf 1504246261309030414) (lf 1135041811574325428)) (node (node (lf 99516339626131) (lf 126456051843126) (lf 99516339626131) (lf 99516339626131)) (lf 133603213631667) (lf 1761367) (lf 3424537)) (node (node (lf 121508719763613) (lf 123159932829786) (lf 121508719763613) (lf 121508719763613)) (lf 1414162721943142426) (lf 123709890863261) (lf 3408207)) (node (lf 1384611) (lf 1876181) (lf 1630361895557480490) (lf 85771570872336))) (node (node (node (lf 43433863667727) (lf 12215148598) (lf 43433863667727) (lf 43433863667727)) (lf 97318524477583) (lf 62128917192777) (lf 8121032761)) (node (node (lf 118208171532435) (lf 131953878499386) (lf 118208171532435) (lf 118208171532435)) (lf 12416622771) (lf 53332287348809) (lf 3227941)) (node (node (lf 87971601793174) (lf 15435874405) (lf 87971601793174) (lf 87971601793174)) (lf 68723570860061) (lf 1585320401054597152) (lf 3375457)) (node (lf 819750800968704162) (lf 7047094345) (lf 110016382146554406048989228) (lf 9664659472))) (node (node (node (lf 114908697059465) (lf 16107044899) (lf 114908697059465) (lf 114908697059465)) (lf 62125695672337) (lf 8855446076609772716176) (lf 2072817)) (node (node (lf 32437673615371) (lf 13825065027) (lf 32437673615371) (lf 32437673615371)) (lf 101717107957911) (lf 1558295504352788506) (lf 3506479)) (node (node (lf 53328528777241) (lf 131957099724906) (lf 53328528777241) (lf 53328528777241)) (lf 139101174472861) (lf 860261) (lf 3359083)) (node (lf 15637815465) (lf 58829174300683) (lf 1657386792527921200) (lf 1875992))))) (node (node (node (node (node (lf 548871) (lf 983064) (lf 548871) (lf 548871)) (lf 1400875) (lf 129206509478091) (lf 16175145137)) (node (node (lf 7674638256168252850312) (lf 1335416) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 106114751783085) (lf 133605092925651) (lf 1843393)) (node (node (lf 85231410240267290920763402) (lf 15435874371) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 101167352135830) (lf 120960977551514) (lf 3211577)) (node (node (lf 53328528744465) (lf 16107110512) (lf 53328528744465) (lf 53328528744465)) (lf 1581121) (lf 1941733) (lf 3244397))) (node (node (node (lf 40133315338247) (lf 128653330300956) (lf 40133315338247) (lf 40133315338247)) (lf 1053944579064422562) (lf 14832738507) (lf 1099011914909499570)) (node (node (lf 12013723795) (lf 11677925422) (lf 12013723795) (lf 12013723795)) (lf 8855301943827363070096) (lf 5973385237) (lf 3383707)) (node (node (lf 981886983952621714) (lf 138552290541646) (lf 981886983952621714) (lf 981886983952621714)) (lf 106115288719529) (lf 123709890977997) (lf 3195205)) (node (lf 811043) (lf 680003) (lf 108807456308923179341512744) (lf 3539321))) (node (node (node (lf 1171471) (lf 10604027934) (lf 1171471) (lf 1171471)) (lf 12685025453) (lf 114363102445710) (lf 942183)) (node (node (lf 17044108140563) (lf 138550679928886) (lf 17044108140563) (lf 17044108140563)) (lf 1482805) (lf 5839052823) (lf 3391773)) (node (node (lf 8117414155484147122316) (lf 131956025983066) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 103366643826858) (lf 8265136760400524181660) (lf 3277139)) (node (lf 1876137) (lf 127007486189767) (lf 129758144512170) (lf 102264245534736))) (node (node (node (lf 95668115996815) (lf 13825064995) (lf 95668115996815) (lf 95668115996815)) (lf 96218677297294) (lf 123709085573321) (lf 2072701)) (node (node (lf 84628054252200188107210772) (lf 113262583201856) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 16443187381) (lf 53332287332377) (lf 3211559)) (node (node (lf 18144022470681) (lf 16241279077) (lf 18144022470681) (lf 18144022470681)) (lf 95509714816837451367415836) (lf 15101272225) (lf 3514795)) (node (lf 3825541159) (lf 14564270279) (lf 139104127639757) (lf 1335320)))) (node (node (node (node (lf 1327250) (lf 95667980976156) (lf 1327250) (lf 1327250)) (lf 58827831894059) (lf 128656686547147) (lf 7852679267)) (node (node (lf 1812111379) (lf 105564793733166) (lf 1812111379) (lf 1812111379)) (lf 97318524493969) (lf 133605361377491) (lf 3195139)) (node (node (lf 102815008792731) (lf 983107) (lf 102815008792731) (lf 102815008792731)) (lf 1515577) (lf 53332555817037) (lf 3506491)) (node (node (lf 106113677910173) (lf 16912449656) (lf 106113677910173) (lf 106113677910173)) (lf 1441187618913452080) (lf 6912794663) (lf 3408241))) (node (node (node (lf 2885787659) (lf 138548935098396) (lf 2885787659) (lf 2885787659)) (lf 3020251149) (lf 15906513101) (lf 68727329415253)) (node (node (lf 14161436819) (lf 12214362166) (lf 14161436819) (lf 14161436819)) (lf 102816619602099) (lf 14564368595) (lf 3522833)) (node (node (lf 51129237020685) (lf 15369683030) (lf 51129237020685) (lf 51129237020685)) (lf 105565532881064) (lf 121510733455517) (lf 3342661)) (node (lf 1859747) (lf 696397) (lf 128108608430249) (lf 3391869))) (node (node (node (lf 25840603766799) (lf 131951999451166) (lf 25840603766799) (lf 25840603766799)) (lf 8707709976289488486540) (lf 62127843434573) (lf 843831)) (node (node (lf 47832447000599) (lf 117660227125306) (lf 47832447000599) (lf 47832447000599)) (lf 4094107701) (lf 118211661586583) (lf 3408159)) (node (node (lf 10551681742394114621454) (lf 15369764960) (lf 10551681742394114621454) (lf 10551681742394114621454)) (lf 1548349) (lf 9298167940976408625308) (lf 3359067)) (node (lf 1026919682631073954) (lf 126457663258823) (lf 1941613) (lf 117657408552976))) (node (node (node (lf 1187857) (lf 14630469667) (lf 1187857) (lf 1187857)) (lf 35737416622121) (lf 132505178595473) (lf 1711436585126035516)) (node (node (lf 17044376608779) (lf 15369502784) (lf 17044376608779) (lf 17044376608779)) (lf 3825655859) (lf 123709622509781) (lf 3244331)) (node (node (lf 35736342749209) (lf 16912449637) (lf 35736342749209) (lf 35736342749209)) (lf 103916399665309) (lf 106994141352965631956762658) (lf 3228003)) (node (lf 7046832169) (lf 15638077641) (lf 9298240007368016167084) (lf 12885426200)))) (node (node (node (node (lf 1543626759) (lf 10469531676) (lf 1543626759) (lf 1543626759)) (lf 90068884478223274941366282) (lf 5167996941) (lf 7718330419)) (node (node (lf 3422773267) (lf 119858445107246) (lf 3422773267) (lf 3422773267)) (lf 132503030849681) (lf 981902380739747986) (lf 3285391)) (node (node (lf 120409073885339) (lf 123159127523406) (lf 120409073885339) (lf 120409073885339)) (lf 66524279136281) (lf 68725718605853) (lf 3375425)) (node (lf 123708011454623) (lf 12953559225) (lf 127558852821158) (lf 3539313))) (node (node (node (lf 5033517067) (lf 100066161770526) (lf 5033517067) (lf 5033517067)) (lf 7315267629) (lf 1695823) (lf 139104664576213)) (node (node (lf 10182836931263069331474) (lf 123157516910646) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 133603213615283) (lf 16443449557) (lf 3211543)) (node (node (lf 121506840682651) (lf 133055269191766) (lf 121506840682651) (lf 121506840682651)) (lf 1414163272303001626) (lf 139103322218709) (lf 3162443)) (node (lf 827437) (lf 1745097) (lf 1630362445917470794) (lf 3539325))) (node (node (node (lf 43432789794827) (lf 11677319203) (lf 43432789794827) (lf 43432789794827)) (lf 1360113478899417102) (lf 53331750412305) (lf 8121131097)) (node (node (lf 47832447049751) (lf 15369453626) (lf 47832447049751) (lf 47832447049751)) (lf 7852236853) (lf 118211594469526) (lf 3522847)) (node (node (lf 1288047087694561294) (lf 133055940280416) (lf 1288047087694561294) (lf 1288047087694561294)) (lf 68723839311931) (lf 12986944727638820388896) (lf 3539291)) (node (lf 127005338443943) (lf 7047028807) (lf 68726792478765) (lf 128652524994576))) (node (node (node (lf 82209907429036952849072140) (lf 1876131) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 62125695688721) (lf 123709085524113) (lf 16980484317)) (node (node (lf 50031738724379) (lf 133053792796736) (lf 50031738724379) (lf 50031738724379)) (lf 3691405335) (lf 1558296054712647754) (lf 3408175)) (node (node (lf 53330676293663) (lf 133056342933606) (lf 53330676293663) (lf 53330676293663)) (lf 139100906021021) (lf 1089997568963535010) (lf 3211625)) (node (lf 15637749927) (lf 1663051) (lf 62129722695761) (lf 14630469656)))) (node (node (node (node (lf 4764917767) (lf 123155772080156) (lf 4764917767) (lf 4764917767)) (lf 129205167055019) (lf 6241755149) (lf 133605898215603)) (node (node (lf 10403094675) (lf 126455514972206) (lf 10403094675) (lf 10403094675)) (lf 132504104607913) (lf 7852433491) (lf 3416479)) (node (node (lf 120409073868947) (lf 128656685744206) (lf 120409073868947) (lf 120409073868947)) (lf 66524816023593) (lf 68725987057693) (lf 3506497)) (node (lf 1008911880453062800) (lf 12953526433) (lf 66528037642343) (lf 3309943))) (node (node (node (lf 9887797121271134789642) (lf 113260301500446) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 11879686315) (lf 1504245711217672206) (lf 991347)) (node (node (lf 117108525670547) (lf 128655075131446) (lf 117108525670547) (lf 117108525670547)) (lf 133602945163411) (lf 5973401683) (lf 3490073)) (node (node (lf 6936696433977169445004) (lf 14630559834) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 103916399648939) (lf 139103322218653) (lf 3457359)) (node (lf 1417379) (lf 125358554317000) (lf 130307900334251) (lf 86871082516496))) (node (node (node (lf 96217938927759) (lf 12482723875) (lf 96217938927759) (lf 96217938927759)) (lf 96218744414351) (lf 62128917192721) (lf 8120901689)) (node (node (lf 118209782145171) (lf 133053390143546) (lf 118209782145171) (lf 118209782145171)) (lf 12685058227) (lf 66526963769431) (lf 3260709)) (node (node (lf 87971601793166) (lf 15436914790) (lf 87971601793166) (lf 87971601793166)) (lf 68723839311925) (lf 12986944727638820388896) (lf 3408225)) (node (lf 1035923583082487970) (lf 5436416009) (lf 110016824868412175078228012) (lf 138548129792016))) (node (node (node (lf 114909770817679) (lf 16107462768) (lf 114909770817679) (lf 114909770817679)) (lf 35737416572945) (lf 1728595) (lf 2072801)) (node (node (lf 50029859659787) (lf 14362001475) (lf 50029859659787) (lf 50029859659787)) (lf 101717107859607) (lf 121510733439131) (lf 3522863)) (node (node (lf 35736342732817) (lf 133056611369066) (lf 35736342732817) (lf 35736342732817)) (lf 139100905971869) (lf 893029) (lf 3391851)) (node (lf 12416524425) (lf 99739700883462732043010058) (lf 1657386792527724592) (lf 15435874328))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x22624c8c48f09a1 0x177a4c9c7d304ee 0xa1444749958afe 0x9d43e4499784ee) (w 0x10e24cbc9970f86 0x2564492899988aa 0xfb41df499b930e 0x11241f28444933b)) (q (w 0x26863268938933f 0x1b324d1c64f1189 0x269e38b89a58f72 0x13b43ff49a982a6) (w 0x26b63dc87169357 0x54c4d7c9a70725 0x255427688029363 0x37c00749b3930e))) (q (q (w 0x26de0808152936b 0x252c42988e102ee 0x26ee32087fe9373 0x26f64a8864112b1) (w 0xd224dfc0dd001d 0x1a9439049c1814a 0x25424e2c3951387 0x1c7a4d5c9791356)) (q (w 0x271e36a83950d46 0x1e8a4e4c0ed0691 0x124c00747a38f4a 0x273608088d29397) (w 0x1e9a4e7c3ed09e5 0x15cc2ca47a78d4a 0x274e3dc86f493a3 0x27564c3864112e9)))) (q (q (q (w 0x23624ebc1770ab9 0x276632089430202 0x18a44edc0a7001d 0x1d724eec9cb09ae) (w 0x27860ab89df934a 0x214a4d1c6411345 0x191445e49e38c82 0x37c4d1c9a312f2)) (q (w 0x15cc30d84d7001e 0x1ee438449dd93ba 0x27961e589a28e13 0x77a4f3c1f5060d) (w 0xc1c0fa81cf0436 0xf2c4f289b5061a 0xefc20386710b96 0x25424dac589078a))) (q (q (w 0x18744da49e98c82 0xf141df84070b8a 0x18dc338858913ba 0x6bc2e3461d8c72) (w 0xafc00749b58356 0x7dc0e7821b03ba 0x27761e3859b0b2a 0x24e431c86411262)) (q (w 0xefc4da861d0b8e 0x18dc33885c5080e 0x1e9c33249eb8b12 0xc1c12d830f0dfe) (w 0x86c023889503ba 0x16741f781cf088e 0x166c2ca81d103ee 0x81c3158589078e))))) (q (q (q (q (w 0x27b632089308f4f 0x18a424b80a90f4e 0x171c49c863913d6 0x162431b8407077e) (w 0x26d430e85c50816 0x26b437a47a78ce2 0x27be27687f493d7 0x19fc49589390f4e)) (q (w 0x1e9e33889b50c3a 0x27b24f8c40b0a05 0x187449c87a70ae6 0xc1a30ec671136a) (w 0x7dc2d847a7861e 0x27ce4e7844293db 0x111c4fac4251339 0x276e4ed84d693ef))) (q (q (w 0xf2c4fcc64112e5 0x260443d862913b6 0x3a4edc61d1266 0x1ee43c649fb90f6) (w 0x276c24989fa93fb 0x10424edc61d1266 0x2942798505076a 0x27cc26b84d1001e)) (q (w 0x15d430d83cb09a2 0x187443d893313b6 0x18dc339867f0b12 0x119423583be8c3b) (w 0x21ee19088008ce7 0xafc31485930619 0x27ce321898093b7 0x267c1e849ff8c3a)))) (q (q (q (w 0x26d40074a018892 0x1a9436b4a038ce2 0x1ca43cd87868daf 0x99a2efc3b30bbe) (w 0x81c1a54a05843e 0x28263268978940f 0x1e32505c2bd060d 0x138c3fc4a0d93a6)) (q (w 0x280e50189fe89c7 0x20a2507c2750729 0xc1a508c9470a26 0x73c10d81dd065e) (w 0x166c31481f70152 0xefc1e389dd0b2a 0x16242b985c5080e 0x26d431c86370d02))) (q (q (w 0x190c4bc49b58ce2 0x1e4c36949b5936a 0xd5441449dd8df6 0x584052815e9427) (w 0x26d632689b4942b 0x285e46c864111c1 0x261a504c6431411 0x190c4ac4a198c86)) (q (w 0x171c2b98a089437 0x19c430e8a03136a 0x190c47c461d93fe 0x19043218930936b) (w 0x27fc4d0897893ff 0x280e08d85049343 0x5dc504c10102a9 0x287e3218894943b)))))) (q (q (q (q (q (w 0x19444624a21914e 0x19144594a238c86 0x1122512ca231272 0x80418249f793ee) (w 0x95a513c1d90b32 0x5cc3e94a29841e 0x198c3004a2b82ee 0x1d743c683950aba)) (q (w 0xb0400746638e2e 0x11b42234a2d835a 0x28c60ca8160945f 0x19044a485731285) (w 0x1ea43804a338c7e 0x6ec15686d90e03 0x28de0708162946b 0x121c26984b70c41))) (q (q (w 0x28ee1ab838e9473 0x19aa51ec2e70c79 0x17f251fc63306b2 0x1352520c2710b46) (w 0x552521c3e507da 0x32c0ab4a4593ba 0xb741614a4782e2 0x292e38487169493)) (q (w 0x5dc1ab8391066a 0x293e0cb8160949b 0x1b7c01f83b10375 0x1ad434986970d5a) (w 0xc00080b70d66 0x1bec12c43b1800a 0x55c3698a518d42 0x54039807114a7)))) (q (q (q (w 0x1aca52ac0130022 0xebc05c4a578f36 0x435586b1007e 0xdf40a243af8006) (w 0x1fbc404852b033a 0x27d2355c7f70ff2 0x1aac3f04a59895e 0x1d643cd87288d57)) (q (w 0x108c25485210766 0x1d62211c66d0cd6 0x148452bc0b914ae 0x1aaa290c4a9083e) (w 0x9c01c80070846 0xb6416a81b901da 0x8c09580250762 0x295c2914423845e))) (q (q (w 0x165a52bc4a9083e 0x295c2ad4a5b83b6 0x4ac03a80710006 0xb6416a866b0046) (w 0x8c012812b0762 0x129c254855694af 0x1ab434986b30172 0x108c52b8421007e)) (q (w 0x1c5c3ae87ad071a 0xc0ab86cd0d4e 0x1c403980110026 0xec416a82d100ea) (w 0x1bb410a8101004a 0x8c09583af0d1a 0x4117800514aa 0xb5c11c83b0800b))))) (q (q (q (q (w 0x19b201fc6690cde 0x8f41d882d505b2 0xb541d8403f807e 0x269c0ab42158472) (w 0x6d405b422f8726 0x2de00186b1075e 0xe4290803f0d55 0x8e6095800301da)) (q (w 0x1cac1d881b70765 0x1ad419a8697059a 0xc254841f0172 0x8e216bc215000e) (w 0x1d4039822f0ab6 0x1a9c3d6875d042a 0x1a7c38582d70d9a 0x4400981570d9e))) (q (q (w 0x4001810b00e2 0x1405b868d0d86 0x8c01380250256 0x23ec1b688e2800b) (w 0x6741b6813e8217 0xe43fc87ef0fda 0x8bc08080ed0166 0x940958215000a)) (q (w 0x4403980710046 0x1e2c395419d8026 0x2e41d982398d6a 0x4ac0ce87e08173) (w 0xddc464419d8046 0x156a085c10b06fa 0x51c28582d793c2 0x1ec43af410b8216)))) (q (q (q (w 0xfc2ad838d8f5e 0x143c05c43af8a22 0x108e00380030a1a 0xebc085882105ae) (w 0x44009822f033a 0x1c401380730072 0x85407680b300ea 0x40401180250256)) (q (w 0xddc1a44005800a 0x4fe1be813e8217 0x22c20cec86d001d 0x3a16bc88b00ca) (w 0x2224007437d90ba 0xe4c34387ee8a43 0xfc3d7869f0e32 0x504285853f1012))) (q (q (w 0xe43fc87e30322 0x3b4059807100e6 0x4ac0118025042a 0x1d9c3b24557800a) (w 0x156c34bc71f0d27 0x4fa358c3930d57 0x1c7c1c987ef031e 0x108c2ad87650d46)) (q (w 0xebc3fd87e31012 0x9c03980390aae 0x3b4059807500e2 0x1b0c0848025042a) (w 0xc01180b70d1a 0x6002812b0002 0x1f82002c7930e7d 0x609580230002))))))) (q (q (q (q (q (q (w 0x1bf401cc7670e81 0x1eda05bc43d0167 0xe4c390803f0d4a 0x26bc0a74109842a) (w 0x4fe4ef855a8257 0x1ec438c414f82a2 0xebe1c981518f5e 0xc254841f0171)) (q (w 0x45400740b9800e 0x108e3dc874e883f 0x6e41d845578eba 0x1a8c38741b7836e) (w 0xec63d8870a8373 0x6e43aa46b38d9e 0x218420f88d08373 0x1ad6438800e883f))) (q (q (w 0x107e20f81170226 0x3a361c4230f59 0x21cc00746ed90c6 0x1cfe430800e8e43) (w 0xb641d982390175 0x160400380030956 0xecc34e872e8177 0x119c1df42398dc6)) (q (w 0x1d061e5844285b3 0xefa16cc52705b1 0x141a29bc53b0a6e 0x1a5c1c9453b880a) (w 0x2ec3d7866c9043 0x42438c803b0d3e 0x6dc05c41098726 0x1a8437d40b9825e)))) (q (q (q (w 0x6de528871c825f 0x962096c12d0429 0xefa10ac6a70dea 0x21dc00746f588c2) (w 0x217615483368df7 0x263a01dc03b0175 0x218649d80bb8c86 0x22c2366c9fd0d99)) (q (w 0x1bfa431c9250c8a 0x194446346ff8d4a 0x21ce0ed830c90e3 0x231243bc531077d) (w 0x294645b88b309be 0x1b5252ac7b10f5d 0x1eac36d46d58d46 0x24aa52bc1bb0e0e))) (q (q (w 0xec3364a1b9436 0xee09680b9007e 0xfe497886d039d 0x73a436c7250765) (w 0x2382444c9711112 0x214a52ec8cf0c86 0x29864208a5f8c86 0x298e41b864510a5)) (q (w 0x1a760dd869d0dc5 0xb461d982d10e5e 0x160c371c5890c45 0x299e24884d294cb) (w 0x29a60d481ad0619 0x172a535c21f04c1 0x1940b14a6d843e 0x23e431f88f694df))))) (q (q (q (q (w 0x22b432288f894e3 0x22dc322895894e7 0x29de055800e94eb 0x171a2afc38d0abd) (w 0x1a1c3fc4a798ae6 0x4c095814f0fde 0x1d403880730022 0x4b401380b90002)) (q (w 0x1aa000c023004a 0xc3426b81db0796 0x190405580ad0ffe 0x293c0ae8807001e) (w 0x4e07087e7032e 0x1ebc01d86811011 0x1fe42ad875f0d3e 0x1d4038806f0026))) (q (q (w 0x1f8c01280270172 0x1fe2000c0230002 0x1a8c3b2855b0cfe 0xe4c084871f1012) (w 0x1c403980010fde 0x4b401380b900ea 0x201a000c023004a 0x43f580138c8a)) (q (w 0x6dc1c940018046 0x9e08d815c804b 0x76c132403b81b6 0x1fd4321880680e3) (w 0x6011800100e7 0x1d74011c7b90e75 0x1d4205cc43d00eb 0x15cc31441098f62)))) (q (q (q (w 0x4b600286d28257 0x53e0eb85ad0b31 0x24ba34fc067088d 0x1662351c96d0c86) (w 0x76c1334a4f83b6 0xd5c1aa882e94f7 0x23641aa882494fb 0x20ac1aa88de94ff)) (q (w 0x203c1b188a89503 0x2a164e381569507 0x295e4b58a570645 0x3a543c859001d) (w 0x21a40074a6994d2 0x160c2c4862090d3 0x2a2e24484d29513 0x20920efc1a903bd))) (q (q (w 0x236646c884b01e2 0x2a361b482af068d 0x11241f6842508f9 0x1a843c8447d888e) (w 0x256c28b893c951f 0x10bc2f94a91903e 0x1ee43be4a938b0e 0xd741078338952b)) (q (w 0xcb40e2832a952f 0xcb613983948657 0x104254cc1b70729 0x26b43be4a9b884a) (w 0x1424213840e8efb 0x5441c84a9d8a0a 0x2a8654a87ac953f 0xd222f8c5870be1)))))) (q (q (q (q (q (w 0x572551c2dd05c6 0x292c19b4aa5831e 0x6243fa4aa78722 0x2aae3d4868a9553) (w 0x2ab60dd800b0db2 0x96a557c20b0422 0xc843fc4ab1841e 0x95c4f583929567)) (q (w 0x1a34345800a956b 0x1a3652a878e8d17 0x1bda55bc23f0449 0x1c2e3858ab98f62) (w 0x201a55dc3210fe9 0xce255ec313062a 0x83c4534abf9496 0x11a41df4ac191c2))) (q (q (w 0x1a9635287109587 0x15de0d785830aed 0x171a388c7090f59 0x19ac562c2070b9e) (w 0x17862f085c6958f 0x1c724fec9fd0e75 0xe54350c7910d42 0xc5441d47918bfe)) (q (w 0x21de29688769593 0x47c2824acb8a06 0x2b3e3c98780959b 0x91c1314ad18e1a) (w 0x7cc1314ad38482 0x2b5e10785ba95ab 0x2b462dd8ad10671 0x95a56cc7b10efd)))) (q (q (q (w 0x2ae43bf4adb941a 0x1c943d487448eff 0x1cde3d487368e8b 0xffe1d983ff0e4a) (w 0x1f6216cc52505b1 0x9d455cc8a304e6 0x265c55c4add84a2 0x2b7e2e8866e9573)) (q (w 0xefa18bc31711f1 0x135c26983c509de 0x134c1f383ce95c3 0xf1426a4ae389ae) (w 0xb9c1974ae589e2 0x2ba6247850895cf 0x77a575c5d10bfd 0xf2c22449e793ce))) (q (q (w 0x2bbe29383be95db 0xefa578c35d1029 0x290c2698af3896a 0x7241534af5885a) (w 0x296652c84d495ef 0x2be627784f1077d 0xcba57dc56702b9 0x12c41df4afd8386)) (q (w 0x2c062928aee95ff 0x165a581c56302bd 0x119c37a4b0583ba 0x1bd656d85fe88cf) (w 0x2ac583c9e70619 0x3a584c0db02ba 0x1eb433747e78fce 0x2aac39246a78d4e))))) (q (q (q (q (w 0x18f2392c3b30016 0x3a33cc67905d6 0x11d41df41bd837a 0x2aae15e830c88eb) (w 0x6ea585c2bd0699 0x160c2ba42398472 0x208641085588aeb 0x15262a483bb0a95)) (q (w 0x1e522a5c45f0ab9 0x123c2694b0d8ece 0x2c4625d8620961f 0x110a589c48b0a0a) (w 0xf9c2694b158816 0x277c2ac4b1789ae 0x141258dc1531633 0x54a58ec509084e))) (q (q (w 0xaf43144b1f819a 0x2c8e3d886ce9643 0x5cc19b86b302a9 0xf942cc4b2586ae) (w 0x1acc19c4b2787de 0x103e20785029653 0x1d3a595c3630721 0x2cb627b86a78d4e)) (q (w 0x115421d80750aa9 0x2cc62e885b6965f 0x7fc1f5c3eb0055 0x1d46591875083ff) (w 0x2c8e08084fb136e 0x13ea238c47108e9 0x2a7223ac3fb01e6 0x1e4c3a94b33822e)))) (q (q (q (w 0x1e062de84f70f02 0xbac1a3479387f6 0x277c2ae4b3585c2 0x54a59cc155166f) (w 0xac0444b3b81e2 0x2cfe1e584d6967b 0x18925a0c51109f5 0x2b541334b438c3a)) (q (w 0x1a1c33f838495ab 0x13e42ab8558968b 0x1a6c38a8738968f 0x22325a4c00b0802) (w 0x179c2e24b4b857a 0x1d965868764969b 0x188a586c2810bf9 0x168c5864b4f857a))) (q (q (w 0x2d46088815e961b 0x18ec0e785e50b61 0x2d560b887e896a7 0x2d5e2ae80750871) (w 0x2c7a5acc513101d 0x2cdc0a94b5b8dae 0x2d7e22a85fa96bb 0x229c5b0c641113d)) (q (w 0x7642d6859696c7 0x2d9e228855c96cb 0x222a5b4c4ed0ab1 0x2d5441a4b6b8c8a) (w 0x2db627687e896ab 0x1fa2397c72f0765 0x19ba5b7c88f0312 0xe343344b7182a2)))))))) (q (q (q (q (q (q (q (w 0x2dd60b2815c96e7 0x2caa4efc9df02a5 0x2dde2ac87691386 0x15525bcc35d066d) (w 0xb0a5bdc5fb0eca 0x28b42f981cf16ca 0x2daa5bec573048a 0x73c2d6859703b2)) (q (w 0x1cf44cc88a30bca 0x144433487af0f62 0x1ebe2e7889d10b2 0x2d4c2cb830103b9) (w 0x1a0c2f94b538ae6 0x1ebc44c8b530386 0x224c5be85cd07ee 0x134c1e083cb014e))) (q (q (w 0x216444e83bb09a2 0x18a425b863b0c56 0x188431b88a9114e 0x225c5108b630ae6) (w 0x29de53b8b128f5f 0x2d8c2b986290f5e 0xf3c26847af90b2 0xf461e884429627)) (q (w 0xc125a9c4550bfd 0x7140ef4b7d83be 0xb8431e4b7f860a 0x15cc5c0c6210c52) (w 0xefc2f38b631707 0x156a3d7c89d0f5e 0x35c0a94b858aae 0x2e2619087e8970f)))) (q (q (q (w 0xc125c5c1f90615 0x2a41834b8d864e 0x17ac11085cc971f 0x165a5c8c3bf0852) (w 0x1ca41d94b9383b2 0x2e5632a86688e53 0x166a5cbc4871441 0x17ea4f6c59513da)) (q (w 0x19643354b998b3a 0x272e42c89ca9737 0xbac1a44b9d8f5e 0x2bc311863d173f) (w 0x125c5c885e7015a 0x13d43d78859077e 0x2d8c44e8573173a 0x2e44246800e9723))) (q (q (w 0x3a5c8c7af10b2 0x21645c88897092a 0x26fc5aa47af8f5e 0x40419e49bf90b2) (w 0x1024293850296ab 0x2e7631586689723 0x13425d0c10109f5 0x1cb41d94ba389e6)) (q (w 0x2e962b586208e5b 0x10ec5d3c0750ab5 0x5d45d5c0511753 0x1d141d94bad88ae) (w 0x2ebe05c855c8e8b 0x1d3a3aac7670ea9 0x2cac407474f935a 0x2ec62778b12935b))))) (q (q (q (q (w 0x223a5d9c40d0b89 0xdb41a44b899712 0x70c2d88b04976b 0x28b40078221057e) (w 0x9041104b058c52 0x1a0c5824bb7867e 0x29e42b9889d10b2 0x29da582c7af16c6)) (q (w 0xeec206862910b2 0x2ee61e584d094ef 0x12dc53b8bbb9442 0x1ebc2b985c50c42) (w 0x51c5ac4a7796c6 0x2db405580a10aaa 0x1cec3dc875d001e 0x229c4f683c11332))) (q (q (w 0x228c22a889d10b2 0x21643148bb71126 0x1ee6388866c8e77 0x225c39d867d1701) (w 0x102421384070856 0x2c1444c8a77077e 0x15cc2e283f7113a 0x1cee3d78b6314f2)) (q (w 0x15d242cc05102a9 0x6b41624575835e 0x7760d481dc858b 0x8822bcc1af0af1) (w 0x6ac11242218356 0x88e0d58222844b 0xb0a0f0c1a903c1 0x162451e42c3835a)))) (q (q (q (w 0x18f62c4863c947b 0x16c2113c1ab044d 0x161c2f945b18b0a 0x17b62c385ec8be7) (w 0x29222f7c5870bdd 0xe1c55c4a49835a 0x2ade0d58ab694ef 0x85a33cc4bb0cf1)) (q (w 0x15f42d342178346 0xf0e1d183c28b4f 0x1002201c3a50805 0x15f42d44401874a) (w 0x18d62c086348b53 0x1772156c1a50559 0xe9c24145dd8afe 0x74e0d081d28907))) (q (q (w 0x15b22b7c1a70add 0x69c2b8456d834e 0x28d60d28a348ae3 0x3a52bc88514ad) (w 0xe945a441ab8356 0x2abe0d18aae9573 0x2a34cc6990015 0x1a3c005469b8d36)) (q (w 0x1a46348800a8d1f 0x6ea005c6950015 0x1b6c0dd46958db2 0x1b6e36e81ba8db3) (w 0x6ea36ec6df0375 0x1c1416d41bb8dc2 0x1b7e39383b285b7 0x12b21d9c72b0765)))))) (q (q (q (q (q (w 0x1e7432944ad8e9a 0x1c163cf86528dc3 0x1b1a329c7a10ca5 0x1e9435e46c78f62) (w 0x12b63d284ac8d7b 0x1b2235fc7670d7d 0x1c8c35746c98ece 0x1b0639186c08d5f)) (q (w 0x1daa365c7230d95 0x1ea439847238f52 0x1b963d486e48e4f 0x1a3a395c7ab0ed9) (w 0x1eac36c468f8f56 0x1b7e3d586de8db3 0x1a42398c79b0edd 0x1e6c36d46918f36))) (q (q (w 0x1ca63cd87288db7 0x1b72005c78b0015 0x1e2c1d946dd8f16 0x1d263ad87488767) (w 0x1cb234cc75b0d31 0x1c54375472d8eb6 0x1bce38a86f28dd7 0x3a34dc7150d35)) (q (w 0x70400741a98352 0x6be0d7800e8383 0x3a0d6c1ad001d 0x219400741bf837e) (w 0x1d36419800e8e2b 0x3a3adc879001d 0x21fc00747679106 0x1db6406800e8ed7)))) (q (q (q (w 0x3a3b7c887001d 0x340e7400f8f82 0x73e1d4856e801b 0x15c22b6c3a90ad9) (w 0x15ec0e7456f8752 0x15b62bd856c839f 0x15e22b7c57b0add 0x162433c45718b06)) (q (w 0xefc24681aa8af3 0x1e2e05781ac8cf3 0xd242cb80ad0351 0x72417585b10442) (w 0x1e2c311863d038a 0x19e41dd867f0d06 0x15cc53c873b113a 0x1cf233ccb630f5e))) (q (q (w 0x3dc5bc479b8212 0x1e7e17e8a488f3b 0x1e8619b87110cd5 0x2c1a3d2c3550721) (w 0x90411147a98152 0x2b43d5c34d0692 0x1f0619985ba8f63 0x20361c986a10bfd)) (q (w 0x20ce15686990e05 0x2c42432c1d10615 0x12cc31448798962 0x4b40aa487f8c46) (w 0x110a443c43f1107 0x1d4427e4a498822 0x19bc5508b30960b 0x225c541856b07f6))))) (q (q (q (q (w 0x142c292853910f2 0x26b2588c8a90ba2 0x15a43e1816f0336 0x112c22c88350fd2) (w 0xe4445843901c2 0x1e143c186451386 0x22a434188a31662 0x2e2444788a10cfe)) (q (w 0x1e824d6c8a70d0e 0x223441a810106ae 0x19144458b2101c2 0x21fc31082a90c56) (w 0x134c1e089ad0ad6 0x225c1fd8a2109a2 0x22a42e888a7081e 0x1a0c45188931622))) (q (q (w 0xefc33f8687111e 0x1e8633c88a1113a 0x1e844d6c4ef1441 0x1e8644e83bf172e) (w 0x2eea588c3610d39 0x2d8c3d08b97135a 0x13ea3d0c89d077e 0x145c07b866f0d86)) (q (w 0xf044f649ad86ba 0x2d6606d81ae9693 0x2de62d185a10471 0x2e925cbc51708e9) (w 0x15ac4f64ba588fe 0x2a5421c85b70782 0x265c2ff878d0046 0x16da5dbc44b08e6)))) (q (q (q (w 0x1eb45c08a950ad6 0x2a0c596866f08fe 0xeec44e850b0a7a 0x1a9c23a4bbb8cce) (w 0x199c4078a830a2e 0xc8422c87908d4f 0x66c3f487c3132e 0xe4a3c8c165111e)) (q (w 0x1edc0ca89c3132e 0x1a9c28b866f106a 0x5943c8880f1506 0x17445db8bbb0ad2) (w 0x1a0c44788a3114e 0x2d8c44e83fb0d0e 0x199c33c88a10f42 0x109c3a08a208d4f))) (q (q (w 0x11fc59f479188c2 0x270c5c48b2a976f 0x2a0c28b866f0f6e 0x229c4478667101e) (w 0x28841e5869e9777 0x2eee0b28bbb0336 0x2a0c28b8b710725 0x6540c88997101e)) (q (w 0x1e442b481651776 0x1a0c44788a30ba2 0x1a9c44984610d0e 0x19e445087a116c6) (w 0x2a424b46a78cce 0x2eee05784968f23 0x19aa5dec56b0c51 0x5ec595468d8d1a))))))) (q (q (q (q (q (q (w 0x1edc4e187e90642 0x223c28b83630cde 0x224a5dfc8a70d0e 0x2f061fb83fb0e82) (w 0x15ac445862b169d 0x295459886450cd6 0xe4438b8719152a 0x90c21a4bc38ba2)) (q (w 0xd1c1118413048a 0x13d45e1834f057a 0x15c4194bc39142 0xcdc51f8017018e) (w 0x1c2452a815302aa 0xe4438b8719134a 0x2f0c446810106ae 0x22440b786451116))) (q (q (w 0x228c2e8860d10ae 0x22845e088a70642 0x3745434833886e 0x2a1a5e2cafb1787) (w 0x5125e2cbc5021a 0xe440aa834f01da 0x2cc43c289c30dae 0x111c4f680470ad6)) (q (w 0x224c3a083cb0856 0x2f1441a816f1066 0x28843f483211782 0x223c4538bbf101e) (w 0x1a1c2b285670ac2 0x1a9c3d08b63113a 0x19e445088a30ba2 0x20ce0068a868d4f)))) (q (q (q (w 0x1a9a5b1c47f0c49 0x220c21d46a78d06 0xaa423f8bbc9107 0x1a9c33f88a8977b) (w 0xafc06d83068d4f 0x2f1615487a6977f 0x16da5e3c5d11359 0x37c5434bc995b2)) (q (w 0xd5c08b888c9797 0x2f365958391101e 0x5bc40781111069 0x1fa41908bcd02f6) (w 0x15ac2db87851386 0x2c742818b8107ee 0x228c2e88a21091e 0x19fc341888f1152))) (q (q (w 0x228444e88a70d0e 0x225c29383bb0cf2 0x135a33cc7a10d4e 0xf0421c46a78926) (w 0x2f364e183908f43 0xe42361c6c309f1 0x1d5427c4b899712 0x2f4631f88a6979f)) (q (w 0x2f2439e4bd3914a 0x17441fd8b2c9793 0x2f5e3a884f897ab 0xd7407b86c30cd9) (w 0x2f66002843e8d87 0x19b43ce861509f1 0x2f764d3839097b7 0xebc3364bdf82a6))))) (q (q (q (q (w 0xebe316851706c6 0x9142f94be182fe 0x13525f2c5cd17c7 0x2945434be7818a) (w 0x14125f5c4d317d3 0x1b0a5f4c4d317d2 0x176411c46c38a2e 0x29543354bed8bb6)) (q (w 0x2fc62e885fa97df 0x186430887b90f39 0x3b428346118a2e 0x11fc269461987ee) (w 0x145c07b8bda8f73 0xe54350860097b7 0x3cc28b84f897e7 0x1ea605787a897eb))) (q (q (w 0x5240a2809f0181 0x2fe628a872c97ef 0x1d2c1e183ad0905 0xc404c869b0e6a) (w 0x266427b84fb0036 0x20ce44e883297f7 0x120a5fec1831041 0xfec27b47458e8a)) (q (w 0x300600d83c297ff 0x300e22a843b1332 0x1cd2602c05b0e49 0xefa603c01b0d36) (w 0x13da604c5410a86 0x15cc23f85c507ee 0x270c3a14c0b8e76 0x1cd404c869a981b)))) (q (q (q (w 0x13ec607c0330036 0x2cbc601899909ee 0x22842d083fb0b76 0x22442e787af16f6) (w 0x13ca608c45510ae 0x73c5e44c138776 0x1cb439987711806 0xfec5ab4bc98dbe)) (q (w 0x30560c483909807 0x305e1e0847f09a1 0x126260cc99909ee 0x306e26a84d10152) (w 0x30761e485ab0b29 0x165260fcb6d114d 0x2eca610c5730792 0xfec4504c23876a))) (q (q (w 0x309e2b98c1c984b 0x272c39d4c298f5e 0x300421c4c2b984e 0x26646078c018876) (w 0x16ec59784f709f6 0x16744e888a107f6 0x30445bd83d30792 0x115442b88910b9e)) (q (w 0x308c6054c0f913e 0x2cba608c4f50ae6 0x304445083fb17f6 0x8c2118a95181e) (w 0x2884321875d113e 0x224422a85550c82 0x2294453843710ae 0x2dba5fdcc1f17a2)))))) (q (q (q (q (q (w 0x18c43344c0f8d0a 0x308e60785589823 0x1ccc24183ad1801 0x264005868f0e8e) (w 0x13ec27b80310036 0x8c21184390876 0x22323a3c5550eba 0xd5c2de834f140e)) (q (w 0x223c454856b0cda 0x2954342867d1702 0x308c3ae875f152a 0x11fc3a2849b093e) (w 0x13ec27b80ed0132 0xfec448889b113a 0x108c4528c2b1142 0x113460785590eba))) (q (q (w 0x22841fd874708a2 0x2884321889f1856 0x307c5fd88a30c82 0x229445388571122) (w 0x15cc2e2449b97a2 0x228461087ae893f 0x1b7c3998c0107f6 0x173c2fd859d0b42)) (q (w 0x227c25e88911136 0xed45a489988e8f 0x15cc2e28bb307ee 0x1a045b74857886e) (w 0x300442b8c24940f 0x229c44e889f0e8e 0x228c22a84bd09ea 0x224444d86df0e66)))) (q (q (q (w 0x18dc24386208e8f 0x144433e88a89693 0x1e345cc4b6f8936 0x3004450802313a2) (w 0x115444f88a51792 0x224444d86df0e66 0x2fee31c86229733 0x17a42d788330566)) (q (w 0xfec450857313a2 0x22941e983c91732 0x15722d7c5cf113e 0x17ec3ca8693140e) (w 0x22841fd8bc90b42 0x226c2e785af0f5e 0x143c5e888a51122 0x126c28888a90a1a))) (q (q (w 0x190c5108641183e 0x115445386451116 0x1d1a2d7cb6f1146 0x1d743b18023151e) (w 0x11541e98a070aba 0xd3c5c447479146 0x186c5d14795911e 0x1e5433d86370f5f)) (q (w 0xfec5ab83c113da 0x270c01188571142 0x281c2ae87690eba 0x11542d787470d02) (w 0x288444f8b6f1146 0x14344548c1f0c82 0x126c285850f0a22 0x227427a8bd1114a))))) (q (q (q (q (w 0x2a1a24dc551114e 0x1d6429145af822a 0x309c39d45238e52 0x10242e24729891e) (w 0xf9c27947478bc6 0x189426b84b70eb3 0x2a1c055885781be 0x2294247850517d6)) (q (w 0x229c322863f1116 0x225c510850b0aa2 0x10542db489b8936 0x123c5f44415883a) (w 0x2e2634e877a96df 0x15625ccc3c909a1 0x2f463368bc9871a 0xd5c5418b331119))) (q (q (w 0x15643af8a550cda 0x123c3428c0f111e 0x1562394c7290cce 0x1da2541c3910d2e) (w 0x1564599c357179a 0x22343428c0f111e 0x18ac32c8625057a 0x222c320889f0e52)) (q (w 0x18fc452848f0c8a 0x2e0c1db873a8e53 0x2e542fd488d913a 0x295444688a10ba2) (w 0x15543b1875f151e 0x199c39488a308aa 0x190444f889b086e 0x229c31f88a5091e)))) (q (q (q (w 0x1ca624d88971442 0xf244e883f109a1 0x1e845d1488d8e76 0x140c1da83bb07ee) (w 0x135a3d0c437081e 0x1e8443b83c91796 0x15543ae8023111a 0x22a433e88a308aa)) (q (w 0x222c452848f0e52 0x1904322863f113e 0x1544453889d1442 0x2db444d849b112e) (w 0xfdc21d449b914e 0x166c1f485968e53 0xd341ba82228f43 0x18f451e8b7e9137))) (q (q (w 0x2e561aa8bfc96ff 0x2eca5e6c2eb0c79 0x2fa62b9849f084e 0x54a5f5c3b51825) (w 0x28b41a64bfd827e 0x304e0558306981f 0x28ea610c0ed10b9 0x1ec2611c281063e)) (q (w 0x17642fd47b1815e 0xedc1e48c1a8bb3 0xf244e584d09837 0x13c44538641113e) (w 0x227e5108bd30cf2 0xc1224dc49b1132 0x2f5c0a94c25857a 0x30ae29783be97af))))))))) (q (q (q (q (q (q (q (q (w 0x10c45f14c2d8a66 0x85a5f1c5c50b9a 0x17fa36dc6db0dde 0x19ba377c43b13fa) (w 0xd742ad838d871a 0x7742cb49fd8a3e 0xc2c16e82c4985f 0xc3c1ca4c31861a)) (q (w 0x30d62f185c49867 0x2672602c0571809 0xefa4cec4b5085a 0xd5c1c84c378bce) (w 0x30ee08a85049873 0x2d3261ec3570725 0xaec1864b4d8812 0x13e2620c0df187f))) (q (q (w 0xe044194c438372 0xd5c410437f86fe 0x20ce54f866c8703 0x2a7e15e821d068d) (w 0x16f2622c4950c51 0x108c60c4c478666 0x31263ae8c198046 0x140a625c0cb02a5)) (q (w 0x1572626c4310852 0x10b41df4c4f8d26 0x314615e8348885b 0x188a629c45517e1) (w 0x2df25ddc6211776 0x1d0c21e4c55857a 0x5360a684f898af 0x15bc62cc7230d29)))) (q (q (q (w 0x2f6e1ae8bda8adf 0x316e030818d02bd 0x58262ec3cb0b29 0x20d43e18061137e) (w 0x1f0e0b28171030e 0xefa4dfc4af13e1 0x1f0c3f44c5f880e 0x318e122822098c3)) (q (w 0x10025e1cbc31069 0x27c2200c86d0e6e 0x17fa39bc4bb0966 0x55c5e14c658eca) (w 0x11fc26b8bc3818a 0x1d7436b842309ee 0x1fa43e185590ed2 0x1d0422383f7008e))) (q (q (w 0x136424d88930796 0x2a1c05484d498cf 0x26fa634cbb90796 0xf1c22149bf896a) (w 0x224c6338c6898d7 0x101c61a4c678936 0x31b61f789ec986b 0x1562637c3b70a8d)) (q (w 0xa0434e4c6198c2 0x35c0ab4c7184f6 0x31d61648a3498e7 0x13da63bc3f70889) (w 0x2bca5d2cb31174a 0x112c5e04c79884e 0x31b46334b7b96f6 0xf2c44e857313a2))))) (q (q (q (q (w 0x2e92633c49b1126 0x19a4315865516f6 0x1d7c2118a9514aa 0x228463085d10eba) (w 0x229c45488a318ce 0x126c449889917a6 0x2e965e58b6a96f7 0x225c2478c61967e)) (q (w 0x229c5e98b7b18cf 0x2dee510849b1126 0xed41db85af0a9d 0x102c39d89f10a12) (w 0x2dec5b04c6d891e 0x272c4464b7b914e 0x13dc5e58bb6911b 0x2d2c3124bb79782))) (q (q (w 0x20d431b87c3136e 0x3140708ba30fd2 0x22645dc8b3f07da 0x2edc4e588358796) (w 0x1da43ae86d70846 0x222c24d889317a6 0x281c2ac49cb8c8a 0x228463388991396)) (q (w 0x2f4c5bd88a7111a 0x2d84510849b1126 0x37c26948a1914e 0x279c55549cb8926) (w 0x47c28449e7857a 0x307c4504b4b892a 0x101c22148a19132 0x2b0e2318ac296f7)))) (q (q (q (w 0x186e5dc861b18b9 0x1da25dbc49309a5 0x10443a049c5938a 0x309c60588969783) (w 0x2cfa5e5cc6d1852 0x2f2c5e0848f1786 0x2f0e1e58447008e 0x22741df84870e75)) (q (w 0x108c5e18b608e77 0x15643b4875d0dae 0x22645f587e90f86 0x126c44988a117a6) (w 0x15d23e1c4d9114e 0x121c25b862118c2 0x118c23483bf0e76 0x22845e9889d0f86))) (q (q (w 0x2884453849b1126 0x1f0e1e28a488e77 0x126c4498c6916c1 0x2f0e31586248fd3) (w 0x287a5e5c2c10699 0x19f4453873b0fd2 0x109c57f473b9142 0x17ec3b2855c8fd3)) (q (w 0x287e10985bc9143 0x142c24785af0a09 0x225c5e9851f101e 0x226439d88a90a22) (w 0x2bfe24a8c3a8b5f 0x265a2d7c5af1441 0x12bc24c446b88d6 0x13540548bb89817)))))) (q (q (q (q (q (w 0x29459f4c1f8796 0xfc44f64c29815a 0x84c5564c618b2a 0x31a60f981dc98cf) (w 0x1d02636c42f077d 0xdfc33d842f0852 0x27b45d1861f144e 0x19f444e83b50776)) (q (w 0x11ac2ff437f8796 0x19ec24385cf077e 0x1b5c5478795106a 0x15743b487631386) (w 0x22741bf8bc10896 0x225c289880f0a16 0x229c34088990e76 0x224c5e9888d1146))) (q (q (w 0xdfe2d7867d0936 0x186a235c7af13d9 0xed45e083ed07de 0x22741bf863708d6) (w 0x2f4c33e888d0796 0x2dac24d88930b5e 0x229c44c8b6d114e 0xdfe4538b611442)) (q (w 0x2a1a235c44b16b9 0x2e9426b461b9852 0x15d45a484f3078a 0x14144f888a70c36) (w 0x1cec2858b6f091e 0x224c1bf85af17a6 0x18021bfca210936 0x281c2d7449b8eca)))) (q (q (q (w 0xd221bfc89906fe 0x36c0ae45af945a 0x6e60dc83388c37 0xdfa31bc2a90609) (w 0xe43c1437f913e 0x117c632854a8e77 0x126e24d855c8ecb 0x1e56319863117d9)) (q (w 0x27b23d7c0f709f1 0x7242f9480f8ae6 0x6a241ac6710c7a 0x6243f5488d8152) (w 0x231c1bb88109127 0xe0244bc5110a26 0x279451243818a22 0xc844e2855c9133))) (q (q (w 0x227e285866c913b 0xe44451c3211189 0x231427687ea914f 0x106c25382d0938b) (w 0x4d409981eb046a 0xb46086837c846b 0x9cc46086851159 0x13042ae44a784ee)) (q (w 0x147c5bb44c1887a 0x18ac31288c293cb 0x431784ac940f 0x17441f18ab90802) (w 0x118c46087650c02 0x1dc03c83bf082e 0xd43a0844b1486 0x108c54784f707ee))))) (q (q (q (q (w 0x1d743b187610d5e 0x14445a385590ed2 0x124c24888c3116a 0x307c59f84af08fe) (w 0x22e442d88af1176 0x11c4d184370116 0x129c51188b301ba 0x6128806f00d6)) (q (w 0x6040ae810d1021 0x37400083e382ca 0x2caa000ca231166 0x15643b489c31146) (w 0x1fac40888ad0a3e 0x19b2200c18d0326 0x184452a88c31786 0xd742ac8b470ebe))) (q (q (w 0x204445a88ab0a3e 0x46c0558119015a 0x10040ae80ed021a 0x105e05c85548803) (w 0x230428f83c108aa 0x2b4342881109ae 0x224c0ae88ad021a 0x184458840102ca)) (q (w 0x37402380010f8a 0x6ea000ca231166 0x1a6411d831f059e 0x841c983950bfe) (w 0x10ec4e18a8f006e 0x1d8c12b8259087a 0x15744e980230ed2 0x22bc45884550cc6)))) (q (q (q (w 0x8613a88b910b6 0xb3c01780151559 0xe5403b8079063e 0x270c35782310726) (w 0x274c3b4825704b2 0x9d433187650a96 0x8403087c508be 0x231446088ad1126)) (q (w 0x4463867d0d02 0x11c45c885b115e 0x13b446240018116 0x64e28000802b) (w 0x12444618be11169 0x134c3e288110926 0x57457d81950322 0x231c34388ad01ba))) (q (q (w 0x20ca010c8c50cfe 0xc841d78037940e 0xd8c28b87eb02f6 0x2ac0568811116a) (w 0x9d4010810d0236 0x22b446388c51182 0x22dc343867f0d06 0xdf451188b30002)) (q (w 0x13641e08bae8003 0xd3203bc4d309ae 0x18fc4624079843e 0xf8c03b84931186) (w 0xb5c02f87c508ae 0x222c1be80dd008e 0xebe51188b30002 0x288c459802106f9))))))) (q (q (q (q (q (q (w 0x230434388ad050a 0x1f141d788b70d06 0x86000888b00be 0xf0438b80230879) (w 0x22ac26b817f187a 0x43408c80ad1022 0x230414284590042 0x19fc34188ad118e)) (q (w 0x3741d788b70d0e 0xb5c02f87c506fa 0x288c45980011116 0x1aac61e4001808e) (w 0x44445a40218a22 0x15cc2e642d79022 0xf8e052837c875f 0x22dc200c67f118d))) (q (q (w 0x98a231c5130a2e 0x229a256c339040e 0xd543f581651386 0x22b40c688111156) (w 0x41f181610326 0x46c1be46ab8f8a 0x1da400a85588d5f 0x118c1be81190d56)) (q (w 0x22dc0b286af116a 0x63440887eb1462 0x1f1400083e302c2 0x1bc086819e802b) (w 0xdf41c38551002a 0xf8c50a837c87c7 0x144416b43e38002 0x168c5f642d78a3e)))) (q (q (q (w 0x185451a46ab8b42 0x4cc336809b059a 0xdf2166c35d0676 0xb34455833b8232) (w 0xa0c4458263040e 0x22e413484a704fa 0x1da435286cb0002 0x22d427c875f14aa)) (q (w 0x1d7421180ed0d5e 0x1a14460845f0ab6 0x1a0446382d7002a 0x1aaa13ec3e3115a) (w 0x127c1b288c30902 0x167c3ca88bd0cda 0x17fc30085cf0b42 0x22fc45c885b115e))) (q (q (w 0x9f430085a315d6 0x29543b18a8f118a 0x13e427d83f70ebe 0x108c07686af116a) (w 0x230422f855b0eba 0x231c16b80150d0a 0x9f61f188ad0d02 0x9f613e82d11021)) (q (w 0x1fac5f08321006d 0xd8c1be80ab015a 0x2314168881108c6 0x2304142867f118e) (w 0x1a1c45680150d06 0x1abc45a827d116e 0x22b434388b6806f 0xdc3f58185030e))))) (q (q (q (q (w 0x3741be4015802a 0x400a8163144a 0x563508aea8003 0x2a0a01bc5a70cc9) (w 0x95a13ec4ed0642 0x3f434d42cd93d6 0xd7c1c842d181f2 0x19b21b2c31b05af)) (q (w 0xb4e1af839105a6 0xf8e135826f0d29 0x118e1ab8abf1879 0x120607d80ff0d31) (w 0x129e29e8539077d 0xe422d3c5131729 0x6ea355c3510632 0xdf2357c26b04de))) (q (q (w 0x1a723b0c8bb001a 0x9746344795863e 0x224e2498b3e84bb 0x229e25b84af0c41) (w 0x98a503c0cd0fd5 0x9cc0104a21852e 0x15cc45340218316 0x2d8614582629573)) (q (w 0x78656a81e104cd 0x99a577c4b515dd 0x140a55bc265156e 0x9925b5c507015a) (w 0x75c2cb4b6d852e 0x2dde285855896df 0x13da3c8c4af0f21 0xd1a5cac5590aae)))) (q (q (q (w 0x10a42064ba5856e 0x10ea5e1c5cd0b8e 0xb041a44bd380ea 0x2140fd83ea97c3) (w 0x27c0a44bed8106 0xfd459e409f828a 0x2f920a4c0890406 0x3112101c49f0ae6)) (q (w 0x19a21fac37d145a 0x75c13046618cc2 0xd2c055834697cb 0x31a63ae855898cb) (w 0x5040a1824b0089 0x31f607b8a9698f7 0x202a63fc0f302a9 0x1c4456f4c818302))) (q (q (w 0x1412388c35d152e 0x157c56f4c8390ee 0x11a4221455f88be 0x134444684d4990b) (w 0x322605381ac990f 0x2b6e575820f15b5 0x322e1df84b50a09 0x10b2646cabf0725)) (q (w 0x10b628485070962 0xb0a647c1c30449 0x3246314862105c2 0x111a54dca9b088d) (w 0x175c3354a5994b2 0x9e06e80268baf 0x18a2649c49115c5 0xb843144c95891e)))))) (q (q (q (q (q (w 0x2ab264bc48f0c42 0xb0c3144c99845a 0x322a64dc48f192e 0x5461e4c8b963a) (w 0x76c1854015850a 0xd5c1a488ce993b 0x6a41334c9f869e 0x7dc0ee4ca18356)) (q (w 0x1fda651c5950b36 0x83c12a4ca58312 0x32a63858338994f 0x32ae1aa817f0725) (w 0x9cc4aa846f0fa5 0x1c2c19a4cad84ea 0x173463185c48e17 0x32be3bf85ba98c7))) (q (q (w 0x1662658c0dd02b9 0x3743f34cb387e2 0x32de1e5859a996b 0x112422283e50859) (w 0x32ee1e483be9973 0xc1a65ec3cb1945 0x77c0e281f5058a 0x1a342fe4cbf9862)) (q (w 0x161462e895e8d1b 0x296459f4cc18b06 0x27da52cc3cb15da 0x952661c4af0992) (w 0xfdc2de49eb93d6 0x331e1e58598998b 0xf634886ad0079 0x17ca356c35d1051)))) (q (q (q (w 0xf246454cc9849a 0x1352645c4d709a6 0xd3c55a4ccb8792 0x333e05784d2999b) (w 0x1f0e1da8a430f85 0xd22521c0db0339 0x74431b489b9136 0x1bfc3528255066a)) (q (w 0x334664483048c6f 0x2a43124cd38616 0x32ce1e38cb299ab 0x2d607a80b50265) (w 0x3d62e384290b99 0x10a6029805d0f7d 0x10a441f804f0f99 0x22c4327891c8853))) (q (q (w 0x22dc327895099af 0x336e22c860099b3 0x3376460864f12e9 0x1572450c4551141) (w 0x207a5e9c45517a6 0x5d43e44cdf86c6 0x22ca670c8ed1076 0x22f2671c64d0c9e)) (q (w 0x338e67189310ca2 0x233441f80f11031 0x213c078882899cb 0x147c2ac4ce791ba) (w 0x33ae2f285c699d3 0x25d2438c8711275 0x193c4634ced8c9a 0x193c4254cef92f6))))) (q (q (q (q (w 0x115421d4cf1906e 0x33b6676893499e7 0x3d42e38cc90695 0x239c02e883a9993) (w 0x33de08e834c99eb 0x1e6e27d879b0875 0x6ac67cc1a904c1 0x33f6006873e99f7)) (q (w 0x33ea67fcc6519f1 0x86467f4d01801a 0x1262681c8491a02 0x1d3227fc4ff0962) (w 0x1bb2682c849001a 0x28f2683c8ef001a 0x982684c62310fe 0x1bb2685c28b0356))) (q (q (w 0xbec1944d0d8232 0xf32194c1f505ba 0x15cc2cd4d0f8f42 0x344e2b985969a23) (w 0x98268ac2e3068d 0xc3268bc1f903ea 0x17a42e34d198156 0x345616e8d149a37)) (q (w 0x347622b845f1241 0x347e2888513105d 0x1f82690c1db00d5 0x1fda691c82d09da) (w 0x10ea692c94b09da 0x1dcc0e74d278046 0xfec21c4d298d3a 0x34ae1fd843a8873)))) (q (q (q (w 0x2b8a696c10d1961 0x4646584d2f8926 0xf045ec87529963 0x3845344bd989ee) (w 0x34ce22b855c9a63 0xefa69ac511168d 0x1ac0b14d378912 0x207428f894c9a73)) (q (w 0x18b44bf4d1f9a3e 0x34ee644834892ff 0x17325e1c21f1785 0x18ac5b14d3d843e) (w 0xed41db854c96c7 0x2a4668f8a909a7f 0x347e5f080ad0c49 0x1d926a0c5d11099))) (q (q (w 0x134a6a1c4ed030e 0x2b645984d4581c6 0x11cc23b83be9a8f 0xa441458d0488ef) (w 0x70c0e48d029a93 0x1f8a681c24d0492 0xeec23d4d4b89da 0x353622a855a88f7)) (q (w 0x353e0e182251a2d 0x354613a859f0bf9 0x1f8a621c0f71885 0xfec27d4d538312) (w 0x355e08b85049aab 0x8046acc3f10b61 0x74c0d982ac9ab7 0x25c34c86e90e06)))))))) (q (q (q (q (q (q (q (w 0x95c19a83390032 0x1c5c4e9870904aa 0xce20d9c20f071e 0x274c38482570062) (w 0xe3c0d987171abb 0x83c6ae41b3841e 0x357e10785b89abb 0x1f8a6b0c5111085)) (q (w 0x27426b1c80b02fa 0x318a6b2c3f107ce 0x34142d6859703ae 0x17341018245145a) (w 0x30ba122c573093e 0x70c10d8d678b62 0x35ae1e58a609ad3 0x35b63a682bf14c5))) (q (q (w 0x1d326b7c4930e99 0xed45d98d71892a 0x35b43148d6f079a 0x35b66b585730b82) (w 0x2e026b8cd710819 0xedc6b886210ce2 0x3d42e38d6b1092 0xf326b8c5731ada)) (q (w 0x1d3405580a71916 0xefc43f8d6b0916 0x21246b680f51ae2 0x35b407a840d0ae6) (w 0x9126b5cd6b0ae6 0x121c5a486210c76 0x9162b983bb10fe 0x2e026b6cd09060d)))) (q (q (q (w 0x21246b78245186e 0x29846b5849f0ae6 0x30de3418844848b 0x91612283c914c1) (w 0xefa6b5c3bb0819 0x1d322f1c5e30b56 0x35be3108623015e 0x2e04446830714c5)) (q (w 0x18ec17082e70c72 0x15cc2cd88491ade 0x21fc31e42e1848a 0xafc6514d6f8c46) (w 0x124c5304d718e9a 0x341410d8d710c52 0x15cc2cd81f705c2 0xb863a6824513a2))) (q (q (w 0x188c6b9c2b314c5 0x7dc2f48d050c72 0x171c12289d10b36 0xb0a6bac57305c2) (w 0x340e0e481db1a06 0x340c2b982451ae1 0x16c41db863d0c46 0x9144e8859b03ee)) (q (w 0x35d407a85f30392 0x340e2b982e10b8e 0x178c6828d7310fd 0x7dc4248d0319d6) (w 0x171c12289d10b36 0x21fa681c57305c2 0x33ac2f18d050572 0x27442cd81f71092))))) (q (q (q (q (w 0x15cc17085c7048a 0xedc4074d719a06 0xae468285e91702 0x166c0fb8849015e) (w 0xb842e3824513a2 0x340e6b88d030ae6 0x17a668285e90c79 0x17a40e486390be5)) (q (w 0x35c4681862310fe 0x7dc17085c701ea 0x15cc12289d10b36 0xb862058444848b) (w 0x334a1f7c3ef0b61 0x137c27145e98352 0x201c270895889c7 0x27bc495463989c6))) (q (q (w 0x36c68c861a93df 0x18e44f789389a07 0x35c61fd89829a33 0xc1c6b9c0af14d1) (w 0xb126bac0e109a6 0xb161858305014e 0x35de1bd83791a09 0x212c6bcc24510a1)) (q (w 0x1f8a6bdc6410c7e 0x7dc13240cf819e 0x4645344d7d83fa 0x312a6bfc0e1146e) (w 0x75c6804c4b82ce 0x2a426c0c5830aea 0x74a6c1c50b0a0a 0x1ddc37286df000e)))) (q (q (q (w 0x15f40f485a90eea 0x1efc0c58844800f 0x115445846df9456 0x17445847779182) (w 0x22ce50388b29457 0x1ac2503c4550ab9 0x2bba358c3550306 0x132c3c84aef89e2)) (q (w 0x13fe05684fe8f23 0x290a543c063150d 0x1b7c6704a4381c2 0x138e27189ee8dbf) (w 0x2d824f7c00d0359 0x161c2f14b618436 0x2e065448b808bc7 0x347a3a2c3a70e89))) (q (q (w 0xd743084ce18582 0x9f60c4827c8c23 0x104268fc57917c1 0x235c67e44118a02) (w 0x36161b1883299fb 0x15626c3c23b0471 0x115c3ef4d898d26 0xc946804d8b924e)) (q (w 0xfec4d64d8d864e 0x3646212840c9b1f 0xc1a6c9c5871765 0x295456f4d9585be) (w 0x43430d4d978ebe 0x36c15f830c9b33 0x341a6cec6ed1b37 0x367e15982bf037e)))))) (q (q (q (q (q (w 0x2052601c4551805 0x1e842d84da182fa 0xf045274da38b2e 0x304c30d4da58b3a) (w 0x8842e34da781b6 0x2e265c485a89b53 0x245a6d5c0db1941 0x28c26d6c7d308b2)) (q (w 0x61c3f14daf80be 0x171c07a85f29b63 0x36d60068ca09b67 0x1dba6dbc00d0eb5) (w 0x166a6dcc96d001a 0x36c6094d0f9a1e 0x17a46d58a6f1827 0xfec27e4dbb80ca))) (q (q (w 0x36fe1fd85bc9b7b 0x9826e0c0a50245 0xda46804dc38436 0x88c5464dc586d6) (w 0xaf46844dc78392 0x35bc0ec85749b93 0x373615e8c251b97 0x36326e7c53d15f1)) (q (w 0x340d74d8d8b06 0xabc4f74dd18b06 0x375600681a89ba7 0x375e3ed84591245) (w 0x37664c4862d1309 0x376e41685171295 0xd2a36ec6dd0e25 0x1882389cc650246)))) (q (q (q (w 0x365c6a64ddd891e 0x377e064869a9b2f 0x374a6f0c1170a0d 0x378e1a6834b06e6) (w 0xd126f2c2bd068d 0x2bca6f3c36d0226 0x2bce26984d707ce 0x37a66d982490b8d)) (q (w 0xc126f5c0df060d 0x7646e94ded83b6 0x212a6f7c3070616 0x34140ec89e393c6) (w 0x19b26f8c36b06d2 0x212a5b1c4f916c6 0x37c41824df38c82 0xdac1b48d05064e))) (q (q (w 0x37d631f88529be3 0x37c415e8df790a2 0x37e61468be49be3 0x21326fdc11f19f1) (w 0x298a6fec851048a 0x38464e4df19be2 0x345468b8dd09bff 0x380e6688dee9c03)) (q (w 0x38160ec85970402 0xe3a5cfcb9f169d 0x343f34e07836e 0x131c0ab4e098ffa) (w 0x38363d886249c17 0x27ee4b0800d13f5 0x35ba707c00d0355 0x21a2708c3271ba2))))) (q (q (q (q (w 0x2072709c91b001a 0x5545048e1581e2 0x83c6578a289c2f 0x83c0788826995f) (w 0x1b3c1d88335066e 0x83c5684e199c2e 0x245c1fd893c95a3 0x38560808e149c37)) (q (w 0x248a70ec3fb1645 0x32c3fa4e1f80a6 0x193c3ff4e2181ae 0x389632789429c47) (w 0x389e455820f117d 0x1d9c714c63f0edd 0x38b600687209c57 0x6060c0817d0f75))) (q (q (w 0x38be4c5864b1189 0x38bc31f86451185 0x38c631f88049c5f 0x255c719c63f12b1) (w 0x3dc080880a9c6b 0x38e631f894a9c6f 0x22c2459ce211165 0x1f4a71dc8bf1a56)) (q (w 0x282271ec16d02e2 0x38b271fc25713ba 0x257c6db4e2d929e 0x390600687669b6f) (w 0x2ce12b80b30875 0x2382721c3f70b75 0x13c71f4e458c7e 0x2c7457985049c8f)))) (q (q (q (w 0xfc44c84e49891e 0xfb44c843e987d2 0x322431243e587ca 0x39241f483bf0976) (w 0xfa62478505163a 0x392e6a6805d13c1 0x17f2726c05d087d 0x32242694995932a)) (q (w 0x394615b8bfa9c9f 0x384268dc21d1a35 0x394e1cb8325153e 0xe4a72ac4b71479) (w 0x5bc3fc4e5784ea 0xc4c0b783909cb3 0x171c3028de89cb7 0xcdc01982168c0b))) (q (q (w 0x33541834e5d866a 0x322466a4e5f857e 0x10ce21985f299ab 0x39862c681e90b51) (w 0x294a731c05d122d 0x13c5424a5380ba 0x265c47a4e6584e6 0x2dc451d499795ba)) (q (w 0x2dc62e88d5e95bb 0x134a733c2bd0c49 0x39ae0578e69814e 0x2bf2736c05f1441) (w 0x6e427d4afd8392 0x39c642e830c9cdf 0x19041a8831b0365 0x368a739c63f0c8a))))))) (q (q (q (q (q (q (w 0x88412a81c303a2 0x15cc53c8e75840e 0x346444e4e7784a2 0x22763fa892b1272) (w 0x39e6080804f02a9 0x23a273dc20f1c8d 0x1a0c34389351aa2 0x16d42e289329aa3)) (q (w 0x16d61fb856b0b9e 0x39f60888a4302b9 0x15be31686330add 0x39fe336866f046e) (w 0x3052740c5190e59 0x102c4944e838642 0xd7c5884e858b8a 0x3a1e74187f49623))) (q (q (w 0x18042fe845b1b0d 0x34ee69d815c9b0f 0x33fa2ecc45b0bb1 0x171c6d98605049a) (w 0x290c0b04e89843e 0x244c3e780610326 0x24ac300845508be 0x39f440d4e8b8d0e)) (q (w 0x39f6288851f1252 0x1e62746c2bd119d 0x2234590479998e2 0x2682747cc251416) (w 0x2aa461e4e918b16 0x147428c872e9d27 0x8a41038db29d2b 0x28ea72ece5d066a)))) (q (q (q (w 0x171a55dc9391576 0x1cb273ac6831cea 0x17fc31885a10832 0x173c335866f0bfa) (w 0x274c52a8a8f1cea 0x3a5e38b87190e3a 0xaa474ccd090609 0x15ac44a8e5d03b6)) (q (w 0x1dcc37989331262 0x3a5a379ce910ada 0x1c5c38486f304a2 0x24c42b5892d11fe) (w 0x15b43b889330cce 0x24e434189351d22 0x18dc3db4e5d919e 0x397455d4e9b8cd6))) (q (q (w 0x24dc51288cf06ae 0x309255dc9390c7e 0x37247474e5d911a 0x18fc49b8abb1d1f) (w 0x199c2b58939144a 0x2d9e2748b669577 0xfa740c51d1d01 0x11046874e9d8566)) (q (w 0x181c2cd85c504ca 0x289452d81db0c06 0x24c42b588950d12 0x180e49986671d22) (w 0x185c3078ac70669 0x295438b87090ad6 0x78c01f46078e32 0x81c1048ceb0ade))))) (q (q (q (q (w 0x188c15482b3066a 0x15ac435892d0c56 0x8a4110456f9266 0x173c20e85c70bba) (w 0x17d42b7866b0cda 0x24dc49c8689144a 0x295430182510c0e 0x15ac38b87190e12)) (q (w 0x1cc43c389330cce 0x15be4678e910ada 0x3a4a307c70b04a9 0xe1c46783570ade) (w 0x24da2b7cabb1256 0x24e4512863f1d1e 0x199c2b5856f0c2f 0x1a0c743892a8adf))) (q (q (w 0x1bca385c275126a 0x199c3018a250d06 0x181c49b87170e12 0x14742ee46039266) (w 0x24ac49c8e7f147e 0x9ac1f189350d06 0xd5c301827504de 0x1c8c1c3886b125a)) (q (w 0x3a442b687310f0e 0x15b638c8a550ade 0x76c0ce82bf1d31 0x177674889310ad6) (w 0x24dc2ee870b1129 0x15b449c8a250c7e 0x15bc30b88cf06ae 0x34a22b6c6670ad6)))) (q (q (q (w 0x9822b7c62d0c66 0x3812301cda3191e 0x181e0ed8da30386 0x95412b801903a5) (w 0x44c15a83488033 0x368c0fe8602856b 0x180e5128a5b03b6 0x11742fd83e10ab9)) (q (w 0x24c42b586028c5b 0x1bce2b685b31d22 0x6cc18786591d35 0x24e451286450c7e) (w 0x1bcc44a8275041e 0x21ac47f88cf06ae 0x15b449a85d11d22 0x24bc3038a248de7))) (q (q (w 0x1bcc74889310ad6 0x2c843d8819c8c0f 0x289431f89370e17 0x15ac37986071272) (w 0x175a303c56d0b66 0xc7c31b869d0f6e 0x39cc0d9830f0cb2 0x83c1ab863f0c8a)) (q (w 0x19b40b28e7c8baf 0x210438b87ad0722 0xaa419a8a4d0e12 0xb1c18d86331ade) (w 0xd5c10785d707c6 0x15ac435892d11fe 0x1dcc341892b0ada 0x225474881cf0e46)))))) (q (q (q (q (q (w 0x24e431f89370bba 0x175e3338607144a 0x175c303c70b119d 0x289431f89370bba) (w 0x199c2b685b31272 0x29c182456d8ad6 0x368c100819d193a 0x24c42b58a5b03b6)) (q (w 0x6722ebc67d1d22 0x1bce3118621015e 0x1c2e0e881e31b45 0x19c673b86710de5) (w 0x24dc498856b13a6 0x28942eb889504ea 0x24e431f867d126a 0x1bce748856d1276))) (q (q (w 0x283c1a983510f29 0x62398c2750726 0x24cc10782550e16 0x1cc438b89d30de6) (w 0x15ac435892d119e 0x175c44a82751262 0x1bac33e8935144a 0x3a4431f81cf0ee6)) (q (w 0x24ac49c86451552 0x175e2b6893b0cfe 0x19d41a480ad0339 0x175c5a78b21057a) (w 0x24e4512863f126e 0x15b62b5856d1276 0x1943e781751081 0x22cc42045d780c6)))) (q (q (q (w 0x198633085548de7 0x6444a470b9d02 0x78c6d985dd040e 0x24c42b58da30386) (w 0x191451286850d02 0x73c3b986eb126e 0x15b447489390c7e 0xafc53447879d22)) (q (w 0x35bc55dc3010f2b 0x9541038db30392 0x1e1c0e881db112a 0x1a0474889310ad6) (w 0x18fc49b8a250d0a 0x1e1e2b688e91272 0x165c6d1820119a5 0x13943188664958f))) (q (q (w 0x18042ec845d0e5a 0x15542fb86688ccb 0x168432d86551d02 0x1e8c349878d0cca) (w 0x1be437e89d314aa 0x24b447f87870dee 0x1a0449d86871256 0x73c3b88685126a)) (q (w 0x15b447489390c7e 0x83c00c45f79d22 0x37342ee88cf112a 0x368c0e281e30402) (w 0x1a04498856b0b2e 0x24dc3228a250d0a 0x18fc0e787730dd6 0x3a442b688e91272))))) (q (q (q (q (w 0x12cc31e46659266 0x233c5a78b21151a 0x225412a8207041e 0x15ac33281d103b6) (w 0x28943408e911262 0x23a449c863f126e 0x19a2259c9330ada 0x17f422e86551d02)) (q (w 0x274c52a878d15d6 0x24cc2e884b30dee 0x1a1c495892d11fe 0x1a1449a86811276) (w 0x24e431f81cf0ee2 0x12ce748856d11d2 0x3a044898ba11d09 0x115442085cf0b6a))) (q (q (w 0x180474585fd08ba 0x274c32e81090f1a 0x1e1c2fb88cf0dee 0x73c3b884b30c2e) (w 0x24b447f8a250c7e 0x1a1c4958e910ad6 0x1a1449a86811276 0x12ce2b688e91272)) (q (w 0xb1c6b782bf0339 0x2254138826d0d3a 0x24dc0e785dd0ee6 0x21ac4968a250c7e) (w 0x24d43408e910ad6 0x15b447489390d0a 0x11541ff44b38966 0xffe288851d0a32)))) (q (q (q (w 0x368c1008cd11939 0x26842b6ca5b03b6 0xffa2eec5f50b6b 0x1a4c56f8aeb0c5a) (w 0x1c7438f8a55151e 0xffe2e883930e32 0x17f4106863116f1 0x16e420a866b147e)) (q (w 0x1c7454a8a55151e 0x28ec56e87170e32 0x289220ac5d106ae 0x165c49845dd8bba) (w 0x16360e8859d0b1a 0x6ea252c4a50ab1 0x29541988a3f1d2e 0x1c745478a410e32))) (q (q (w 0x233c632819c8bef 0x36cc114824d0bee 0x74412a82070b8e 0x2a3c6a88931158e) (w 0x21ac49688ff0e3a 0x24e433388950bea 0x197432c868c8bef 0x173c2fb838f0ccb)) (q (w 0x268449c88951cea 0x199c30b88cf06ae 0xcd404582ac8bef 0x1a54103819d0e02) (w 0x17f42e785db0b8e 0xe3c611831b0cba 0x274c1d887170f1a 0x233c1ab85f70dee)))))))))) (w 0x24e4344863f0c2e 0x17d4435892d05da 0x289433385dd11d2 0x5db9266))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,12215115830),(2,3481935),(3,297137347494770285183347638311),(5,14794586003383372562438),(6,1026919682631073939),(7,9799073808),(9,450584),(10,309519165923712737481087778833),(12,747804643539490373091471999016),(16,309514329630138468605683425297),(17,3383631),(18,19647258394225192422604814),(19,986406526632845459),(27,62481017768964913116192491671568973864),(28,3514703),(29,986388934446801043),(30,1541626551262151097847801211600902),(31,963869287847886934),(56,1040432131049119886),(57,1753112),(58,2892111),(59,532377691032703401500782886926),(60,1058448728716075162),(79,8117414157133615882380),(89,24181431311148993462222862),(90,703177750965524787600633831443),(91,1364634672860545038),(92,1589814654229069838),(93,16912449623),(103,711616573571579927),(122,129207784546474),(132,3416411),(133,1139513522008596634),(149,1094503917571162290),(150,2744607),(151,3481903),(159,1292586425543950368),(164,8597119583838905966732),(166,104575478007447634317598735),(167,1085494517078286505),(168,3121473),(192,79171347030045),(206,14362493014),(212,1368210),(213,1400978),(214,1466514),(215,1859730),(217,1271288134118283426971757827006145081196797986),(219,1445681871819423758),(220,1562782060006162458),(221,14905419600110310195234),(222,1384594),(223,1417362),(224,1482898),(231,194621209362531),(233,10847144912192706764806),(238,100067236446375),(239,126455515512999),(240,1035927981598785678),(255,13356179593),(257,76171292834334579537576138),(266,1860013037537509390),(267,10994736874783114616842),(272,102266259734699),(273,128654538801323),(274,128655344107691),(275,128655344124075),(279,19647258394216945615552526),(282,212523165492200682788326650029407069528578917757329434),(284,2028448957264014187371642338213922),(290,1094503917570736158),(302,100067437764751),(318,4464548965583463874585),(342,11289920813158069854226),(346,846779546430840979),(353,837769598330101906),(354,8929061902373466046630),(358,1445681871819456526),(360,123615100291544634567647238),(361,114859759342597481028821024),(363,11806479192865420779552),(364,8412728729038447321295),(365,128150416794022560659816468),(368,1058466322915647630),(395,864726316652879897),(404,105565532872871),(405,12886417590),(406,11806208971939372072977),(413,842273196547989558),(434,11806479223652350337056),(446,12215009334),(447,1425454),(448,309514329630174497402702397472),(454,1589839395187032124),(471,1094503917571096746),(472,3416379),(473,14794739153262386675778),(481,12027736550504451858438),(488,8486466158589753508040),(497,117269494144196338226946082),(498,1094495120404390089),(500,8966167083895043580058),(501,13356040329),(503,131957033410728),(506,8966135553747701907510),(511,1393950400318465135298120220238428231199621130),(512,123707272953910),(513,12175328519691929477130),(519,8634067138824709456076),(520,1053963822531436699),(522,1393961290351269586469455073771754191682142242),(523,29319845722925073020010510),(527,86322065391674),(529,3383643),(532,927828394320977935),(534,8412701700842472407194),(537,1135039063398908045),(540,12322906976431257542726),(561,37781330205425513064038426),(563,1026944424327389391),(565,63169953139549035506647062),(568,1085492869623087313),(570,104576031414278396255133725),(571,1026944424327389329),(573,8265100726655300206736),(574,72543814295617704243101838),(576,122407096840658888262115334),(577,12470512451469814947858),(589,34155991763778153507848224),(591,1094504467595583690),(594,12987034802380415344672),(595,1026944424931295389),(598,94907170881870340119027738),(601,14362107990),(608,871610736541905742518072639502),(625,123159664599129),(639,133055739748507),(656,16912629884),(657,2515266406971510306941989988876316),(667,1139536065151606984),(669,990912328437964954),(676,1135030266232520860),(677,12987016787981636993041),(683,2892123),(687,2535581007247682056356711945732113),(694,1080990919330029743),(695,2535600817310809674953263623241762),(696,16242262243),(698,15705358563),(699,16242229475),(700,16443482301),(710,1017931170577039399),(723,29319808829428677921341469),(724,13282196222757367775272),(727,133603280773274),(728,131957033337000),(730,1080988169745653935),(747,64685169089637732982636577),(748,13577366650333038387277),(749,559613582372454003302661275696),(750,124259176669297),(751,2515288693821595292415957181939756),(752,1139543212648317098),(753,8892398125847945208020),(756,12349530258),(758,1135039063399416012),(759,1135039063399415980),(760,1135037413930401964),(761,1135039063399170220),(769,72544183293560019651870895),(770,1135036313881682090),(771,601709589592034461661660889146),(775,18136064235226508149735462),(776,4612203982417885093917),(779,1135031365274132566),(780,120960976511003),(781,824246703410593939),(782,1139545412208287850),(790,111234162421339913628229664),(794,13724918087124272185396),(795,1072111691360620170398830813226),(796,15033114711),(798,138554908508340),(809,15053083658781287170102),(816,7708187196958688130282974519984208),(817,1020099166546597742856454406176),(818,37783396483989134968823856),(824,3367756931113616816270256703731178267912568879),(825,1026937277300465809),(828,1094498417932353582),(837,14351864145614343323654),(839,14499438098204019736582),(840,14647012050793696149510),(841,3514721),(842,14315123789751604543522),(843,2892097),(844,14942159955973048975366),(845,15089733908562725388294),(846,15089887040847405711394),(847,7674777888649368551568),(848,3023169),(849,1876182),(850,3547451),(851,1094492920239800467),(853,11806208973589042167833),(854,8855139785649448001595),(855,122105197422654854925770786),(856,29319845686888028321480733),(857,2580767),(858,14630928474),(862,3449113),(863,3514649),(864,3547417),(865,4612208486017445355549),(867,3416349),(868,3514653),(869,3547421),(870,3023135),(874,3514655),(875,3547423),(876,14499591230488700059682),(877,2150183021712667094620374800023562),(878,11695686131284848214050),(879,1008911880251637793),(880,14757935753601934344246),(881,133606032556210),(882,3186983),(885,3350823),(886,12886097984),(887,34156139261164601313984526),(889,963870386419318807),(890,34156139261147557071765518),(893,1876114),(895,3547439),(896,3186995),(898,14905509706191610757174),(900,3383611),(901,4516418190388738427976336524643383838119624770),(904,309519165923766777377276010522),(905,8043627195683057156252),(906,1196099),(912,15033581664),(913,3187043),(914,2028448957264014187361744988487686),(915,3187015),(916,1504313881341321230),(917,3219811),(918,14942313105852063088706),(919,15052993570294320398402),(920,67963271955192637887850520033454473248),(923,1103511116020621519),(925,2974031),(927,12483444794),(928,1040449725382910154),(930,282280555275775397087943393298),(931,1085496717980950733),(932,3318099),(934,10604396574),(935,2842945),(936,2842911),(938,3514715),(940,123159866671303),(941,15436234854),(944,819754099772031030),(946,34156139337730741036646417),(947,16241541234),(949,16107323504),(950,10470178844),(951,1196152),(955,8855364996965891448886),(958,2974017),(959,2973999),(960,32342381650910976496189482),(965,1728691),(968,119861331779735),(969,32342381650910976496230442),(970,133602945163414),(972,112736502093620529255030818),(973,27808651518889292021841934),(974,11585118278274758623261),(975,837771247530205330),(976,127008761258150),(977,3449209),(978,11806208973589243494429),(979,100617260548153),(980,1035943925054292115),(981,1053945129088696474),(983,12765561280206010277917),(984,1053958323832209555),(988,118761685434451),(992,109411771653769707727052827),(993,8634058129426230091926),(1011,1196056),(1012,1026942225236975816),(1030,34156139261156903793066016),(1031,73451099037217024275710150),(1040,29319845722916825407553568),(1049,37783211921949166198521888),(1050,1103513866007642316),(1067,601706566945448550205591273619),(1068,10551893412126692425745),(1070,1414228693312036890),(1072,16913186940),(1073,13825917006),(1074,101167351906343),(1076,13825622094),(1078,14315123807345938333762),(1080,138552827887740),(1081,1040432131183337622),(1083,1139536064883155144),(1084,133605831188693),(1085,1053908840372248633),(1087,133605831123122),(1089,24181431311140196295327758),(1091,23879015370781403396653070),(1092,1135006073687965820),(1094,14161338519),(1097,8966158069548157419667),(1099,57128644878783260614418486),(1100,13893165238),(1101,9335106446426121814170),(1102,67707741492236334253080608),(1103,1711489362825216060),(1104,34156139369260888915304480),(1105,819690870134980633),(1107,133605831155925),(1113,117659958239255),(1132,8486340030308973068315),(1215,8929278042715825545322),(1224,1094495120471548102),(1225,8264925050529462878257),(1226,7464827991973284322505618016829484),(1227,8855301942176215605295),(1228,12322934001327489499206),(1229,100954161383896490955063366),(1230,125359158403281),(1231,113813011112078),(1232,1884374),(1233,1884342),(1234,3383583),(1235,2629919),(1236,1445673074652561430),(1237,126458870415449),(1238,4612172457219889520669),(1239,1292568831210160160),(1240,19647258394216945615585302),(1241,131956428636249),(1242,12885614656),(1243,10551947470165694996502),(1244,708167595791306944670606041110),(1245,15436029976),(1246,15436873824),(1247,1058466323519676623),(1248,846779546229465235),(1249,3547457),(1250,100062068416566),(1251,1292568830941724704),(1252,103366643826715),(1253,1094493471136735379),(1254,8264979067335235330075),(1255,123159866671313),(1256,1094503917638443206),(1257,3383599),(1258,16108011632),(1259,12986944725439260139551),(1260,8486484160887862321179),(1261,73450766883216111613165715),(1262,2482463),(1263,1589788262728417302),(1264,1589788262728384526),(1265,15436333086),(1266,37782510927659966457446429),(1267,8966153550553756844182),(1268,126458870571104),(1269,1445681871819456550),(1270,8855477612254001168582),(1271,1026919683100868776),(1272,1058466873409683663),(1273,15704342615),(1274,1026940026280878283),(1275,8412692695292820635790),(1276,128658296479850),(1277,1053941280395296874),(1278,37782916796570231252451357),(1279,15436791929),(1280,1035945575932575886),(1281,990912328638914707),(1282,1058448728514674830),(1283,12987016787981637378080),(1284,10551947470165694996494),(1285,1094477526137757846),(1286,3023151),(1287,11806425149669892284448),(1288,8855419025868775497821),(1289,8855139778499468304443),(1290,87971601735822),(1291,15436562490),(1292,16107044951),(1293,15034138720),(1294,86441775180659589822799886),(1295,13355924648406880313355),(1296,1085463728873414798),(1297,1491031),(1298,1753270),(1299,1040440377856114857),(1300,11142315338119512449038),(1301,7600878243190485016591),(1302,16308986035),(1303,1013423728900579470),(1304,1013397337400287374),(1305,1058470721632542810),(1306,282280554095039643588122443794),(1307,968374535870169230),(1308,1094498968695120022),(1309,11806479192865622130736),(1310,138554908508345),(1311,14020088512500382261301),(1312,13577348635934796931113),(1313,100615985487958),(1314,1364608281359892494),(1315,10551974489564368805902),(1316,8634058125577939419334),(1317,2629947),(1318,309514328670813196232205615135),(1319,1044962120432017583),(1320,1008923976489705526),(1321,23878056036510077672480790),(1322,3416445),(1323,36269877760486248263516184),(1324,8523422700980246069390),(1325,1044962122311065775),(1326,14362820666),(1327,10603913246),(1328,14362591262),(1329,12215107614),(1330,16309330098),(1331,986407080079573139),(1332,12282151058),(1333,1058448728581857446),(1334,1062978718233223343),(1335,932341340804694166),(1336,16241918016),(1337,12886392896),(1338,15033876576),(1339,1080959577744744497),(1340,1094504467595583658),(1341,1040432130981970062),(1342,1134992872366907451),(1343,8486340029205837258813),(1344,8929061886975671803965),(1345,29319845722916825407619104),(1346,19647110820264355939139598),(1347,932325396946477102),(1348,16309330130),(1349,972895731307430035),(1351,3481969),(1352,1135030266030686301),(1353,1135039063399211180),(1354,3383659),(1355,94905289007684416478355482),(1356,19647110820272602746191886),(1357,8634058125027915120782),(1358,1053962723422486682),(1359,8966176069101918019757),(1360,3121515),(1361,102816753819802),(1362,869282149794267286),(1363,19647258443769736931311642),(1364,963823652343128097),(1365,1094477526070509718),(1366,2028404384168011861222355525255174),(1367,2170465435547780508135207559380998),(1368,11142315338119445266446),(1369,1008872843427455033),(1370,19647258394225192691040270),(1371,1053944579131490446),(1372,1094503917571219669),(1373,133602945163431),(1374,4362543159),(1375,1445688469694529562),(1376,837765196256469035),(1377,1085492868750647503),(1378,129207783759915),(1380,7084261359569871495198),(1381,9335079442422691348680),(1382,990912328639144083),(1383,3481963),(1384,32644945066126123295170586),(1385,103915594293390),(1386,96218677321870),(1387,13355929156954310008879),(1388,3416427),(1389,309519165923712734181814820878),(1390,309517654212968340240143417392),(1391,14020088508102268911676),(1392,68917073721256414755258518),(1393,1035946125889749142),(1394,1013428127551529110),(1395,134703060820136),(1396,1094495120404332698),(1397,13577366650333239574576),(1398,1040449725315760270),(1399,8412728729038447386839),(1400,7084252354570109820987),(1401,8412710711340798935190),(1402,8412710711340798976150),(1403,8855301946026721869968),(1404,1026944424662982860),(1405,1013429223841546390),(1406,12886417581),(1407,1094495670428213395),(1408,1026944424931451080),(1409,1013431422864801934),(1410,1292583126337929242),(1411,1035928531555958934),(1412,8486326528306452881555),(1413,1094477526070542490),(1414,13577348635934797078569),(1415,1094495120471548054),(1416,123617277192009961460531234),(1417,8486475169637500305608),(1418,1058466322915647686),(1419,118211594494102),(1420,1292586425544015904),(1421,29319845722898681519357974),(1422,120410617782426),(1423,10551929440923711389721),(1424,1094498968359362743),(1425,27808651491856696322809878),(1426,309504657042854804172140847118),(1427,127007620407462),(1428,1292566082363932698),(1429,11806479192865420607517),(1430,37782916774058281973399612),(1431,34155733486843123370377230),(1432,13356005721448725102666),(1433,13023964301730452537376),(1434,134702725243050),(1435,1292586425275514912),(1436,29319698112917294823981070),(1437,10551803340134145040406),(1438,62871522110316105037914252),(1439,1040449725517127830),(1440,12765709902292852490266),(1441,9335146991469098057834),(1442,1013413832088191132),(1443,29319845736440270149648410),(1444,1139544311555875029),(1445,1094495119531794579),(1446,1139539913509396685),(1447,1099011914909311159),(1448,986376289995956366),(1449,13577312604388260962352),(1450,11584965138294637936671),(1451,29319698112943136233275424),(1452,124806851977367),(1453,15975272198594319564825),(1454,29319698112917294823981078),(1455,13577312604388730871887),(1456,1085496714558021774),(1457,7708172377343631389729685710012442),(1458,1085494518957400233),(1459,12987052816778052313120),(1460,12987052816778924392473),(1461,120960977551507),(1462,1085463728604979342),(1463,1044962122311000233),(1464,109412398870107956040917039),(1465,1589839395724034140),(1466,87421510402081),(1467,1585388571379564576),(1469,1058460275534569670),(1470,8486331036855090659496),(1471,76171366576262230496919726),(1472,1135040711928479954),(1473,76171292811814382176207058),(1474,1562802403186180128),(1475,10551929453568162258970),(1476,2434149150677748454006948261855266),(1477,824256049930616982),(1478,869295345343209638),(1479,950360688727310483),(1480,1058469622188753101),(1481,1044962122311065769),(1482,29319845736440270149992480),(1483,104576695564619044209549341),(1484,1040450275608510665),(1485,14020088512500382269497),(1486,1711502556964683868),(1487,73450582312183786861117594),(1488,12765561280205473407007),(1489,8265109735504090824902),(1490,1094478076094881962),(1491,1508759207657734176),(1492,29319845686895725909377038),(1493,240188175867049786649616834577),(1494,3579082724901046706193),(1495,29319698112943135964528654),(1496,69521536631065378811396296),(1497,8707921672962785788108),(1498,869297544366366874),(1499,1094493471136465043),(1500,1040450275608510671),(1501,9003105606939157643476),(1502,133597307232307),(1503,1094475876803010707),(1504,70730683825120790760251596),(1505,8670987648019868377263),(1506,100615380738099),(1507,37783101309053012942479389),(1508,1715924790516842528),(1509,1094477525197996179),(1510,138554908508349),(1511,1932094823784398874),(1512,37783211944482009621430304),(1513,34155733468823776722681870),(1514,309519165923766794971811274812),(1515,27808651527870649867649046),(1516,60147454136610015368790030),(1517,940939013525403965817992208413),(1518,1292568831210225696),(1519,19647258430245742634549270),(1520,1094478076094660755),(1521,9298240006267967611082),(1522,1040428282691272873),(1523,118761685827607),(1524,73450951463264434129682638),(1525,15034163405),(1526,7674741838959682371724),(1527,1878069771875745852),(1528,13577366650333239771216),(1529,34155991687204313848217632),(1530,12765709898993713274909),(1531,66498742345067554189582476),(1532,1002769214442788679370135896130),(1533,1139544311555596466),(1534,29319845686869884500394006),(1535,12765628834750780817487),(1536,827042477460455760500823244872),(1537,279806791223248859707182989344),(1538,16617053865335653605904364094353457167),(1539,98832305488410670100766730),(1540,1139536064882999453),(1541,1089990971155439762),(1542,2744641),(1543,133603213525146),(1544,14020088512500382531669),(1545,828762947421692051),(1546,11806353092076122865689),(1547,118761684885575),(1548,8377170021389043374715695199281226),(1549,8929264583050610270409),(1550,1085494518957662409),(1551,1040450275608486035),(1552,1414228699687387195),(1553,96718677800186443045756969),(1554,1094477526137757862),(1555,8966203116541158547657),(1556,1040449725315375251),(1557,8412710713539419504797),(1558,1026942225773822109),(1559,8560329705972183711912),(1560,8929061901822569136274),(1561,1441253589946597408),(1562,1085496717980852429),(1563,132501755133982),(1564,11806479192865622130720),(1565,990912328638898323),(1566,11806479192865622065184),(1567,842273746773524627),(1568,968376736504135827),(1569,11621863147636018077725),(1570,1094498968963268755),(1571,109411734719749163661615131),(1572,7160225445169943149278860122120266),(1573,10551785325185745502233),(1574,130306826453197),(1575,1932097572362125344),(1576,1094478076094898330),(1577,111225787599529900205940815),(1578,73450729886136926427529384),(1579,1945599024791339022),(1580,13097638680886774136866),(1581,932332544577454225),(1582,1044962122311327951),(1583,8670996651920655474888),(1584,8855477612254001307846),(1585,1058470170803519662),(1586,103366643761299),(1587,145657469730894100294040714567449183404038),(1588,1855536378965327904),(1589,1040445877025063113),(1590,1067478470241165512),(1591,8265136760399987286172),(1592,123616834470152191827386402),(1593,10551929453568162258958),(1594,282280554205729115229634494482),(1595,114363101986891),(1596,1026942225639629000),(1597,66498447071048940483936400),(1598,94905289007702009469853725),(1599,10551947455322220896270),(1600,5829873742162616893457),(1601,9335079442422691332250),(1602,1085481323207401670),(1603,118761685827751),(1604,1466519),(1605,69823878784448976383066262),(1606,19647258443765338347929626),(1608,8966135548799832473746),(1609,8486488680436113522835),(1610,1094498968963571890),(1611,1094498968963571893),(1612,16616688737389691836617105506075492358),(1613,73450582456316567458594962),(1614,1040432681274695830),(1615,64684099083895969310842941),(1616,11745247374),(1617,1040455772025569454),(1618,981838051121045537),(1619,11142315338119512449062),(1620,1364623676401860634),(1621,11806208973588706598929),(1622,67707557569739948162424879),(1623,32644945066125572801159182),(1624,968376734960574611),(1625,1040450824827379878),(1626,118208171532312),(1627,1040455773166624934),(1628,8412701699742960402574),(1629,8523422700980582056135),(1630,8523413693780991590574),(1631,73148498426729119146492050),(1632,125908511481958),(1633,8412692696942356586638),(1634,1630414672719790122),(1635,1044962121573064870),(1636,76171182131347188388020378),(1637,1040450275608436886),(1638,57124143269719434202447886),(1639,972895729025728659),(1641,12349530278),(1642,134156727279763),(1643,126457663111246),(1644,126458871070816),(1645,13577312602188029493265),(1646,131956831862896),(1647,8264843975289668640829),(1648,1099011912359174291),(1649,15436791990),(1650,7600896314770914394139),(1651,8855274911783164182555),(1652,12987070831177165439005),(1654,131956832125040),(1655,138553901629564),(1656,126456052301854),(1657,12322934001327489499150),(1658,7600923336362504347663),(1659,986391134678106271),(1660,96768768688274),(1661,11812593810),(1662,837768498281513018),(1663,846779546095444138),(1664,8412526042313250930856),(1665,824250002012627091),(1666,810742502202261534),(1667,864790096045736000),(1668,1135040711928258738),(1669,1085463729074913426),(1670,864793943463911488),(1671,1040455773099507878),(1672,1094503917571063974),(1673,1094503917638443174),(1674,102816753819818),(1675,101716571013289),(1676,15034138713),(1677,1139539913509134509),(1678,1080977166776803345),(1679,9039999092335716810899),(1680,8523323604193573470351),(1681,85768417255452),(1682,119853277724761),(1683,1860030631871332366),(1685,12322906976431257542670),(1686,968361891486474387),(1687,8966153565948462940307),(1688,118209782210706),(1689,12986944725439192760337),(1690,37782510941183411468107802),(1691,8412683687543608770707),(1692,7600842272125008134288),(1693,846779545021571226),(1694,1058470170803527855),(1695,1135028616763613340),(1696,8633787863964255625246),(1697,36574175493945280184918033),(1698,7969961829223346978962),(1699,15385147569556775780426),(1700,8892141388779454971934),(1701,711635268088307742),(1702,12987016787981905813536),(1703,1053944579802652841),(1705,711622071800832030),(1706,12765628834750780792858),(1707,990912328639144093),(1708,131957033476264),(1709,131957033476281),(1710,124825538748690652589318155),(1711,13355929156955920621615),(1712,8043492053604476100638),(1713,711654509541335070),(1714,1094503917571219657),(1715,72544072590563283458965672),(1716,594282251772298576948570202283),(1717,119861063303371),(1718,9298253512116161364118),(1719,1135040711928217778),(1720,9298212923638247186507),(1721,116010759118998),(1722,972895729361543327),(1723,7121294485151041167390),(1724,1058472916629209118),(1725,129203220455454),(1726,128104850071694),(1727,968376736504078478),(1728,70730536080009972552138919),(1729,9298167934925336166493),(1730,37783211921949165929889821),(1731,33615797792288566055551687413644021402669643268130),(1732,1932097572630626336),(1733,9298086833846011830353),(1734,68613661539609205741576364),(1735,37782916841612276182507549),(1736,119860794867915),(1737,8671001163217602461900),(1738,851281496925184150),(1739,309519165923789313519502458912),(1740,824246703410618515),(1741,1094475325906346131),(1742,8965982411567752536128),(1743,8965982411568625025088),(1744,7084252339176946802713),(1745,1080990919329906854),(1746,1040432130981437511),(1747,828762947488833683),(1748,8707921672960638042284),(1749,824254949747777678),(1750,8265069165717538734161),(1751,1013406134097330321),(1752,711622069653323793),(1753,9298240006267967209642),(1754,8412526041763293757582),(1755,1035926881885814886),(1756,98967590600824),(1757,932346290217803935),(1758,12765628834200420999194),(1759,13355924648408021327914),(1760,981871590655615127),(1761,1058442681200779430),(1762,68915893012529460567990440),(1763,8633945524040772264110),(1764,9298253512116429856951),(1765,623995230677273731467394228391),(1767,8412728729038313152669),(1768,124806650757288),(1769,8412557571359201657000),(1770,1026919682631073959),(1771,8929151952371149840465),(1772,9298249016208954138736),(1773,981870489063325789),(1774,1099011914909573335),(1775,1012654900665982928595003260938),(1776,990912328102273181),(1777,68915671624569631903293594),(1778,1094478076094898346),(1779,7121285483450149871763),(1780,9298240006267967250602),(1781,968375087236792467),(1782,1040432681274720431),(1783,69823878640316744065187990),(1784,869298644481982494),(1785,126454441386014),(1786,10604142622),(1787,16241639454),(1788,1040437628540108969),(1789,8080516174183870578843),(1790,1040418382992457758),(1791,8523364137141049614495),(1792,8375664084311025746090),(1793,69823878640316744065188006),(1794,69823878815958778800079017),(1795,19647258430254539801411598),(1796,98967590600728),(1797,10551929462364255281166),(1798,73753441168057331587858579),(1799,1026919682631098536),(1800,623995229164649726271867469996),(1801,927840490828922958),(1802,981870484633411611),(1803,86446239585456102966550542),(1804,38884340828257813667862648739894386702),(1805,8265123242997524987979),(1806,264946977058585753522872246294),(1807,8929151935873978343439),(1808,117651435413527),(1809,15435489304),(1810,126458467663927),(1811,8633913996085943459883),(1812,1196147),(1813,1982610),(1814,1008905284121591904),(1815,1982646),(1816,16241336344),(1817,15033327712),(1818,16242180192),(1819,711654509138894875),(1820,14630674522),(1821,827014676003959742973000204302),(1822,1008885483583037465),(1823,225322920576877649162462814222),(1824,8929251051358054056050),(1825,1630414672786972714),(1826,12483190842),(1827,225322920576877649162462814225),(1828,8966144560948835467414),(1829,279803768724178316658479456278),(1830,12322780866295170981919),(1831,118761685926067),(1832,1139544311555645621),(1833,623995230714212259459847610546),(1834,138554908549305),(1835,11806425149670160719904),(1836,1008859097451470879),(1837,11806208974138932191257),(1838,8966067982160903987351),(1839,1099011912090706067),(1840,1621361843598065703),(1841,8265069139324829949967),(1842,19647110815760756311769105),(1843,1099011913835569335),(1844,972895731106341011),(1845,118761685672083),(1846,1085463728873529489),(1847,27808651491857247890653210),(1848,94907429095759373452927002),(1849,2454436501159933558788927737159714),(1852,86441553675605619815735313),(1853,264946673646399610962649014289),(1856,122408351372412926619615298),(1857,11806461196059701379097),(1860,9298240006267967332527),(1862,8966081490760426504250),(1863,1135040711928275127),(1866,123315045737123898500644930),(1870,73450139572309419695079510)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2546962,get4 s2546962 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2546962 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x35ba2fbc2071bc9 0x81c5a782bd166a 0x12cc5b885b9119e 0x233a346c5d10cce) (w 0x105412a834f0bee 0x195432e858d0cd6 0x1bfc3c687ad0bfa 0x24dc3468785152a)) (q (w 0x24b447f89390c7e 0x225447484b310d6 0x28942ed85d10bba 0x26842fa86708bb7) (w 0x274c49c863f126e 0x2a7c702803e8bef 0x24bc7288b4f0cea 0x19743c489948ce3))) (q (q (w 0xe54398845b06a6 0x1c5c3c686630726 0x24dc33888cf0bee 0x28944d0863f1552) (w 0x23a4435892d1266 0x19fc49585dd112a 0x17de2ed893b1272 0x19c634a86e50031)) (q (w 0x17540e88da303c6 0x83c6af8e7304aa 0x190454a89d30bea 0x268431f89370c0e) (w 0x21ac49688ff05da 0x16cc49c88950966 0x17dc2ee88e9144a 0x24a457f819c8bef)))) (q (q (q (w 0x146c286850b1036 0x197c49b8d870ab2 0xc7c22e863f0cba 0x283c33183930636) (w 0x21ac49688ff1552 0x1c5c49c867f1256 0x24ec2fb878d0eba 0x23a42ee88950bb6)) (q (w 0x177626c89d68bb7 0x206a2fbc0630f9d 0x181e1b18c9f022e 0x1be649b863f1271) (w 0x1cc637c85731341 0x22723c3c5db1266 0x111a3c4c92b1552 0x7442c98259008e))) (q (q (w 0x227624a8acc9083 0x28ec33586591271 0x1e5c3c789c314aa 0x24be2e8835715d6) (w 0x1a4c300865b0ab9 0x24c638e871f151e 0xe5432e865f0935 0x24ac49c8aa91262)) (q (w 0x24be497893b0cfe 0xd5c2e886650829 0x24b447f8939082b 0x2ada332c4b310d6) (w 0x244c0ed893180c6 0x265622f87cf08aa 0x28a42de804718ed 0x244c4ca8895041e))))) (q (q (q (q (w 0x19fc4958a2508aa 0x24bc22586651276 0x19962d984b3119e 0x270c52a8b9b071d) (w 0xe3a497c7970f1e 0x195432e866b02a2 0x37941a7892f0bfa 0x16e41038939144a)) (q (w 0x16cc2b884b30ba2 0x11141038cc482a3 0x24be0ed806304ce 0x2aac0d780a51135) (w 0x1f3c49788951082 0x112c22a845f1226 0x24ac51282bd0f12 0x19940a8893b0cfe))) (q (q (w 0x1e1c2d985710aea 0x23a425989d3152a 0x2fe40dd41518bb6 0x10641af83611252) (w 0xaf4334866b0c0e 0x233c32a85a30b42 0x174457584150bfa 0x12cc435892d11fe)) (q (w 0x24a457f81ae882b 0x146c286850b1036 0x197432f8d870ab2 0xe5422e82cf063e) (w 0x24ac55486630726 0x289420a893b0cfe 0x1e1c2d985711272 0x1c5c3ae878d0f5a)))) (q (q (q (w 0x24b447f85db02a2 0x57a0a8c8e910d6 0x10742ef415f80be 0x24a457f881a882b) (w 0x168e28585110a3e 0x28944d087310ad9 0x9d444a85f51266 0x180a2edc8e902a2)) (q (w 0x54413a88950bea 0xcc42ed85b311d2 0x2bf411245df9342 0x76c1308cd30c07) (w 0x76c6694607944a 0x177c30385748ccb 0x9d444a82690662 0x176c2d988e902a2))) (q (q (w 0x16d62da8a248bbf 0xd8c1a481131035 0xedc51e4607869e 0xd245138675079a) (w 0x29403182e7065e 0x199461f826519aa 0x6741608a2503b6 0x233c2da85710aea)) (q (w 0x1f3c2ed85b30bbe 0x9a413a8285112a 0x5462fa88e902a2 0x115422f85f71225) (w 0x16e454a878d15d6 0x12cc1308265040e 0x3a7418245b58ba2 0x16d41ce828d050e)))))) (q (q (q (q (q (w 0x15b449b87311266 0x28944d0863f03b6 0x24ec343892b0bea 0xa360a889390d02) (w 0xf0a2dac69b1d29 0x152a2edc69b0e6a 0x175c03187cf09c6 0x138e49c86871256)) (q (w 0x11546298da50879 0x1a4c3c684e31226 0x16e43c18a950072 0x81c02389330ba2) (w 0x15b413082650e62 0x17d42598a2503b6 0x1a0449d86871256 0x2684146826902a2))) (q (q (w 0x2b7c28f881a851b 0x36ca271c34f06da 0x2aec6d145d78442 0x175c0e481c31ade) (w 0x2684512828d0bea 0x185c49c863f126e 0x175e0a886810e62 0x81c1078de5119d)) (q (w 0x16343358255069e 0x1bfc2e885fd0caa 0x2a543d6878d0f0a 0x28942eb89330d1a) (w 0x225449c863f126e 0x544340893b051a 0x1cb47408c108b1b 0x1e342fd85d908ba)))) (q (q (q (w 0x168438545d98f5a 0x16863d685d90bf2 0xb1c51f8e8d1add 0x163413685a10376) (w 0x1a4c3c687ad1482 0x23fc3468783152a 0x1a1c495886b125a 0x24dc512828d112a)) (q (w 0x24cc2e889390c7e 0x544340893b0bae 0x19a474086e88b1b 0x2a5437f87ad0032) (w 0x17445b8820f0f0a 0x37941218b3c8bb3 0xe7c1ce8e11078e 0x30942cc8b8d072e))) (q (q (w 0x351a2efc2bd0d02 0x210422186f707ee 0x233c6e385df0b26 0x195448987cf0bb2) (w 0x117422a845f0b3a 0x290457585fd0896 0x24ac259892d11fe 0x289414688950d0e)) (q (w 0x24dc32086451342 0x24cc2e889390c7e 0x544340893b0bae 0x138c6f245d98b1a) (w 0x2dc42dc88cf040e 0x1e343c78a9514aa 0x1744343892b0966 0x6ea271c6811276))))) (q (q (q (q (w 0x1a4c3d685a1147e 0x17445b88783152a 0x90c0a445a184da 0xe5c1cf8e111bca) (w 0xaf43408c250bbe 0x168c3d68b9c8bbf 0x2cc40ce8a951c1a 0x177c2c9844307ee)) (q (w 0x314c2fd89130896 0x1744343892b0966 0x24cc27186811276 0x177e15e8dc7112a) (w 0xe5c1a480a50339 0x17de15e8c251556 0x168c2dc8aa10cd1 0xdac6f2819d040e))) (q (q (w 0x19542fb81d9007e 0x16844678dc70bbe 0x176413482770f9e 0x17442c684e31482) (w 0x18fc49b85d71266 0xa3444a8a251342 0x1a04495893b1272 0x24b447f81510d0e)) (q (w 0x6720a8c4b310d6 0x9f43fa428d8b46 0x1a0c146892a8967 0xa36259867d1276) (w 0x24ec51686070339 0x67634288e90cfa 0x23a4341828d1255 0x24e431f89370d0a)))) (q (q (q (w 0x3622146c151126a 0x19b441987b50cbe 0x196432b8a828967 0xaa452644b38966) (w 0xd5c0ce88ce89c7 0x24e431f8937051a 0x19f4342893b11d2 0x1a2a0a8c151126a)) (q (w 0xa1466d419d81fa 0x18a443f8496851b 0x29540848b62892f 0x168e02382648b1b) (w 0x1c922ebc0d50d15 0x12ac046801707b6 0x156c336841b005a 0x4cc0aa81530ab2))) (q (q (w 0x1b5434987ad026a 0xcdc38787090d92 0xb61ae80f10a3e 0x106e080851117f9) (w 0x11d2250c4a10e89 0x144c3d744ab8ea2 0x177e1068c668bb3 0x17de1c882ef066d)) (q (w 0x1c2412a82f50669 0xbc430742f593a6 0xbd438b8a3b05de 0x3e40ce42ef86ae) (w 0xbd606885d6833b 0x2baa2ebc5110cd9 0x2bc16145f984ee 0x181e4ee82568587))))))) (q (q (q (q (q (q (w 0x183e28881010b19 0x343a30bc3fb1cdd 0x3a04357468d8ae6 0x40442e860e8d93) (w 0x1bde1fd8ba08c1f 0x172a385c21b0b95 0x16ea124c23f0492 0x83c2e88d5d07fe)) (q (w 0x9d41c98717152a 0x83c19a43ff86ae 0xcd404b8c748e4b 0x3144db40978672) (w 0x1e1e1008b928e63 0xc123c4c65d0bf9 0x282216fc2df05c6 0xfec56b478f80ba))) (q (q (w 0x83c6548a288f5f 0x144458c8e788f6b 0xbc11e803c9067 0x19bc06380c90842) (w 0x295459d81350672 0x1d7c36b86cb0d4a 0xbe078835d0ed2 0xf632186491315)) (q (w 0x4d64c785111295 0x8f61b783730ec1 0x1662210c9e10ab9 0x9041c246cb8782) (w 0x96a420c349069a 0x1b3a42ec15713ba 0x9941bf486b8b1a 0x226e26c8c68912b)))) (q (q (q (w 0x2d1c2ac84c513bd 0x12fc2618bd6898b 0x1b741b344c5898a 0x8742f585ca86cf) (w 0x1f3422a87d88bd7 0x3cc58d46dd9a3a 0x24b632888c09257 0x157428884571229)) (q (w 0x7e4132492f8ab2 0x26561448262926f 0x28ac41b49d78432 0x2af445187ea93bb) (w 0x2af418b87ee9147 0x277e0e886ca862f 0x33e25e88b3019d 0x334515c05d02ad))) (q (q (w 0xa3c0ea8264949b 0x2a3671888069507 0x48a554c63f12d9 0x317c2e24abb801a) (w 0x2b1e24086ae957b 0x25a2495c5131255 0x25a47204acd9512 0x9cc0298ab495af)) (q (w 0x2d4e13a8b529637 0x1f225b1c1a90609 0x2d025bcc8e700a6 0x14443e84b9387f6) (w 0x358442a4b9d8fbe 0x2fe634b8a0e97af 0x383c1a64c119a9a 0x12ac63f4c5f93de))))) (q (q (q (q (w 0x319e285855a8957 0x131263bc6d718fd 0x115c0104c8f8202 0x245407b88188043) (w 0xb160ec82c4993f 0xe540e8830f0615 0x94c19c4ca984b2 0x94e38f870f0726)) (q (w 0x334640886451059 0x20aa669ca8f0bf9 0x4044554ceb8a3e 0x34a602181409a3b) (w 0x323a6a3c11510d1 0x35464a5898f0a22 0x3a52560cac11301 0xbcc5294d5d85a2))) (q (q (w 0xbe410a42f185e2 0x18fc49142158e2e 0x369635b80d89ac3 0x26941d887170bed) (w 0xe9444345f78d9e 0x44c3904dcd8746 0x1a4436281069c0b 0xf437c40998132)) (q (w 0x1a46288897a820f 0x3412362c2b70691 0x248237cc37306de 0x1daa720c91f0ba2) (w 0x240411c4e75801a 0x8e273bc93f10de 0x8e643e89631216 0x39f64c185111289)))) (q (q (q (w 0x92e1c1824b0281 0x179e1df85e71579 0x2d5255ec16b1029 0x144c23a4b55841e) (w 0x39fe11f8e0e88eb 0x552742c05d04b5 0x31dc3ab4e8781e2 0x11d623a816b18ef)) (q (w 0x207402e816b1c2d 0x3a2e46889151086 0x3a36470820f1301 0x3a464a586451169) (w 0x3a4e0b581750f79 0x263c4168c7d1295 0x3a2a74bc8e11302 0x83c4be4e9998fe))) (q (q (w 0x282442a4e9b91ba 0x19144c74e9d91c6 0x14c56d4e9f918e 0x3a8648b87d31b5a) (w 0x1efa63bcc77172d 0x20e2640ce931902 0x383a749c8cd00ba 0x2cea751cdb30b0e)) (q (w 0x3a644094ea582d6 0x238270bce171d33 0x1bd2753c8ab0c8a 0x20ca37ac2070b9e) (w 0x62447a483382ea 0x5c43f74ea99006 0x5dc6a94eab82ee 0x1fb43c787e29aa7)))))) (q (q (q (q (q (w 0x261a756c7f30fee 0x3ac64608eaf8c8a 0x1ad2711ce230fd5 0x24ac4164eb3801a) (w 0x24ac4944eb59296 0x24ae75a86431036 0x3ad632180cd100d 0x358c0b8816b0fc1)) (q (w 0x39d64b28e749ac7 0x3ade3f984ed1249 0x244a75cc63f10a1 0xfa75dc9250c86) (w 0x1f4201fcdb90c86 0x251a3e8c7c70f1e 0x238275ec8dd0f1e 0x3aca75fc94b0202))) (q (q (w 0x13b44704eb39282 0x3adc756878f1d83 0x13b43dd4ead9a4a 0x156c75b84570fba) (w 0x190447c4ec38ab2 0x190c3e74ec591e2 0x190c4a547cf8fba 0x61c3de4ec79252)) (q (w 0x3020c0c1810fc2 0x354452e4ec98142 0x263a6a8c4bd0c86 0x3a62765c80909da) (w 0x1fb274cc8391d26 0x29344034ec19d82 0x1b5c25e864314c2 0x147c4164ecd8ed2)))) (q (q (q (w 0x12f432188611d9f 0x15642888d8a9da3 0x147c4144ed38aba 0x14447654ed59312) (w 0x3b3c4c74ed79d86 0x3b4e76b8ed29d9f 0x26ca76bcd611249 0x15642ad8eb708aa)) (q (w 0x5d46d84ed98aa2 0x261c2af89809b63 0x190c40d455f8fba 0x31f44994edb905a) (w 0x29744308ec71036 0x368a40dce970c86 0x5f440c4c7d85f6 0x286449a4e978fe6))) (q (q (w 0x1a4c2aa84551433 0x268453c881b0e1e 0x20a276ec5511522 0xd2a0bec80302fa) (w 0x190448e4edf821e 0x3904337491d924a 0x1d446aa4ee1924e 0x2c644db4ee382aa)) (q (w 0x3941834ee58a22 0x3ba625e8eba9dcf 0xa660cc82990741 0x41c7688aff0edd) (w 0x3bae28584bd0c86 0x20fa774ca4d1dd1 0x1da436b8ee91d9a 0x2602766ceeb0ab2))))) (q (q (q (q (w 0xfdc20581cf1662 0x261c1688cb90ee6 0x2974351890f110a 0x190c326868501da) (w 0x11c02c84bd0c92 0x1b5c0668b1f02ae 0x15643ae8a950ed2 0x1a8e52f8ecd1dd6)) (q (w 0x9140e88ca71099 0x9441598b7d060a 0x1a8c0b88a608ee7 0x5c46a880bb097a) (w 0x233477289148d47 0x138433386a294bf 0x1a8c34080ba8d47 0x227468f8cd48177))) (q (q (w 0xaf41838ee7023e 0x1da40768b5a8d47 0x3bac1cb85590692 0xaf427081710d46) (w 0x1312351c4bd020e 0x24ac288836d1392 0x218415e86a31296 0x138425e8171020e)) (q (w 0x1a0405d8643019a 0x13162b98e8e8177 0x3252351c36b153d 0x368c5c18a390602) (w 0x24ae2478a890ae6 0x6b24e4cdeb16c5 0x2d6e4e48b1f857e 0x329e1db84b71625)))) (q (q (q (w 0x32e605d8b5b02a1 0x28f268fc8a709e5 0xbf45714ca7994e 0x123c653cca70c4a) (w 0xeec25d840e9aa3 0x2c7c3124ecd947a 0x123c6a8892b1d9a 0x2ec3428cb902a2)) (q (w 0x354605d81509973 0x2e34766cc890615 0x6f2772c32703b2 0x3b945718ee781be) (w 0x32e665c8d51091e 0x35460ef8ecd16f9 0x6fa766c7371479 0x37447668625057e))) (q (q (w 0x24ac5f18d51064a 0x123c342840b13e2 0x37c0d78c609aa3 0x3b3659f83cb1772) (w 0x2e0451c8c891929 0x35447668ee58aea 0x35462478a890d0a 0x6ba39bc7370c79)) (q (w 0x27c45f187371cbe 0x3b34772848f0816 0x2a246a881c5064e 0x32e43428151091e) (w 0x24d239bc0bb04a2 0x26943ae8d4d0d0a 0x233c48985110f1e 0x3a2a467c9291276)))))))) (q (q (q (q (q (q (q (w 0x1da436b8e99136e 0x33f42888b229227 0x3b62494ceb31112 0x244e2a88a911226) (w 0x9643e882771d79 0x15743b486ff0dae 0x1f4621486dd123a 0x108c70b814d1d15)) (q (w 0x3b643b4875d0dae 0x5362a88a911226 0x24a249dc64112bd 0x3acc70989fb07f6) (w 0x2534692892e9973 0x24be7618ed3173a 0x144408084ed168d 0x3acc4448cfd1b72))) (q (q (w 0x3a744a64b4782e2 0xc944f78e1099fb 0x384e0d48da29aa3 0x385e24986850ae6) (w 0x10a621489e1125d 0x297e4938eb714bd 0xe841bd83791971 0x66452f8a5304d2)) (q (w 0xc1406281d10852 0x187c7094a5f860e 0x233c2498e1714be 0x1a1423f814d0176) (w 0x52265cc1710e6e 0x10a42cc804107de 0x6a418680c5099e 0x187c63e41498926)))) (q (q (q (w 0xe7c1ce8b470292 0x11fc0a68cb9064a 0x5c405d8737119e 0x297c48941498d0a) (w 0xc1c31480c50ae6 0xa661bd829894bf 0xc2c65cc59309ad 0x244c14c84289c2f)) (q (w 0xf2468f44298d0a 0x31426b84d31c2e 0x297c15989ef0852 0x244e54486850aa2) (w 0x28f425b89cb037d 0x244c6a88b1f0c4a 0x1cdc46781491512 0x1f420a4c1710176))) (q (q (w 0xc2c36b81d11d5a 0x10a449780c50ed2 0x5c40a68b470532 0x314214414d8d0a) (w 0x11fc5448ae313de 0x9445be82b3029a 0x5c405d8737119e 0x6fc5a3414d8292)) (q (w 0x1cdc467847f0926 0x53419281710176 0x233c0a4814d194e 0x5260b880bb0e6e) (w 0x189a0a6c4cf0b35 0x187c0a64429896e 0x1f463ca8306829b 0x233c0a483271dce))))) (q (q (q (q (w 0x52639b80bb02e2 0x1cde47181011299 0x5342cc8d591771 0x37c1e58b630602) (w 0x5340d68b7c829b 0x54412880df0d0a 0x1352467c0bb0292 0x330430f891398c2)) (q (w 0x24be2c58b3f0796 0xc1c185868503be 0x2ec1288151119e 0xfcc26a48cf8292) (w 0x15620ffc02b03fe 0x6fc70843f39522 0x297e19282fd01be 0x2d1e6b68573160d))) (q (q (w 0x2cfc5b1c49314d1 0x1e546b68b470aea 0x944467815114be 0x27820a4c1490176) (w 0x3b9c0a44795808e 0xc9c3e880bb02a2 0x372c5c641498292 0xc9470847d1838a)) (q (w 0x3a3c6f581ae919f 0xaf435188cf02a2 0x278606f81ae8d47 0x2aac2c98b6309ad) (w 0x35bc2ba8b4793c2 0xaf43518dc702a2 0x2ec12881490d47 0x18fc32089768293)))) (q (q (q (w 0x2d8e675898c92ef 0x1f6c5c6c63f0fb9 0x33ae31f8984994f 0x263c767802f1059) (w 0x5c4470890f110a 0x356602e8bd29a3f 0x2634415851f005d 0x18fc48688df1102)) (q (w 0x244a017c1711a3e 0x260a489c3cb1982 0x358268fc8e3041e 0x24a26e5cceb08aa) (w 0x2c541fb81c1037e 0x112c6e583cb0e82 0x6a42cc49298aba 0x35841e5844707de))) (q (q (w 0x1b5c0ab804700ba 0x13b44944e118ed2 0x24a60b8876f1c22 0xf2c62e83ef088d) (w 0x2174023805d124a 0x1572708c2511582 0x1746b04dcb9b96 0x372c3b486d702ae)) (q (w 0x31844468bb89ac3 0x368c2c583cb1982 0x372c2768d609b97 0x15c46d181d11c22) (w 0x24a606281711252 0x25dc4c5864712f1 0x52406f89291c23 0x24a605d81510d0a)))))) (q (q (q (q (q (w 0x1cd461683d30785 0x3c41688507105a 0x10f4064894b01da 0x8c0ab878f02aa) (w 0xfdc3b4875d0dae 0x17422a8d590aba 0x22144b6890f02e2 0x252c0808d349d17)) (q (w 0x135425789cf162a 0x249459f83cb08fe 0x162c0b885511d16 0x3b640648d5c9a6b) (w 0x1b5c3ae815702aa 0x115421e87430046 0xf041e58eb700ba 0x34d426c84eb09aa))) (q (q (w 0x22144b5898f130e 0x34d60b888e1121e 0x1464345845110d9 0x242c43e89631242) (w 0x249a20cc4191312 0x246443388fd0b6a 0x157420c845508ba 0x18fc4c644198ab2)) (q (w 0xf0c1d584028b6b 0x1e3c21e87350e72 0x1a6c02e84551ab2 0x243446f88811246) (w 0x1b5c0118ceb0c7e 0xeae20c87690eba 0xe7c1ce81ff010d 0x20c2198da88807)))) (q (q (q (w 0x360c1f581990532 0x2bc0558e1709ae 0x112c36e8403060e 0x1a142a885590aba) (w 0xd45e988cc8867 0x1b5c675815501fa 0x29a403684330ed2 0x31c06483ab00aa)) (q (w 0x162c0b882511ac2 0x24a469a84ed0b66 0x2ec0a4868502a2 0x50c01783f28867) (w 0x1bc183839f072e 0x1a7c61480af0146 0x2c545bd84990a8a 0xf2c26a84af139e))) (q (q (w 0x34d42768433167e 0x5240b8855104a2 0x24a405d81510d0a 0x261c7458924805f) (w 0x83c742406f91c2 0x1bfc31f88df1246 0xeae20c83ab0ed2 0x6640a18399010d)) (q (w 0x28426b8d8307d6 0x100c18380af0156 0x1574285844b0dba 0x21e34285510ab2) (w 0x1b5c12d803302a9 0x1b404387690dfe 0x3241d5805514d2 0x5c40378d61018e))))) (q (q (q (q (w 0x162c05d81511252 0x15c46d181d104a2 0x1b63428149005e 0x96a037c58b1225) (w 0x17422a83c1016e 0x26cc75b84d51582 0x1bc03684d909da 0xbc2b88da303a2)) (q (w 0x1a140a4855104a2 0xbe49480bb02a2 0xbe01781491c21 0x3844036c1c50589) (w 0xbe0a4802f064e 0x21e02e84550841 0x2de1a482bb14d1 0xb1606f89e11c25))) (q (q (w 0xc1c15d81a90615 0xfae2c285948757 0x2da1f9cceb130d 0x1da436b815501da) (w 0x1741f984550aba 0xb141d583971dae 0x524017868502a2 0x372a05bc1710176)) (q (w 0x1262162c15113c2 0xbec2e187131bce 0xe5c6598443162a 0x12bc1d584f3139e) (w 0x1bc59f84d50ae2 0x2dc16281510796 0xbc0a480bb0aa2 0x2de0a48e110d0a)))) (q (q (q (w 0xbee76b845507e5 0x25d2201c63f130d 0x10864c284198c8e 0x71c0e18ee71bdd) (w 0x2ec0a88e11064e 0x2de0a4802f016e 0x10ce3ae84571a4d 0x107c00287290a0d)) (q (w 0x144476786d31a4a 0xcc472581570a16 0x126622a805d1d96 0x1444692849114d1) (w 0x10f4011875d1db2 0x31426984d50782 0x3adc02e84550932 0x15447658d19130e))) (q (q (w 0x13b426c802f02e2 0x135224cc685016e 0x3464162869f8796 0x2dc26c85510932) (w 0x52470886850176 0x70c0ec8e02816f 0x2dc7088327038e 0x2452017c149005e)) (q (w 0x54c02e8e930202 0x1d6426b40b782ae 0xf2c4fb40bb89a6 0xb161e48be68293) (w 0xba24ccd890e1d 0x9b462c402f8d02 0x2bac51f8a41039e 0x35ec42685d116e2))))))) (q (q (q (q (q (q (w 0x295442986410c7e 0x1d8c3af8a95151e 0x213c22a855d0eba 0x215442388310d0a) (w 0x9b6017883f1072 0x9a43b98a0d15d5 0x1ca66bb8d050742 0x1eb462986550cd5)) (q (w 0x1c943868709151e 0x1f441d082a9069e 0x21342e88729053a 0x213c22a8855048a) (w 0x212c14c88530d0a 0xbc41c88530c82 0x1ca663e8d08853b 0x1e345758a410b41))) (q (q (w 0x1ca42b58d5f152a 0x21342e8829d064e 0x211c418883d048a 0x214c320884b08aa) (w 0x215441c8685109e 0x1efc4298eb9005e 0x9b40b28d631b62 0x214a136c02f107e)) (q (w 0x9b6017826d09da 0x361a14ec48f1d99 0x11742d086310caa 0x290456f8669147e) (w 0x1a4c3c687ad0aaa 0x17446af8783152a 0x76417f814c8c63 0x18c42b58cb700de)))) (q (q (q (w 0x2124530829d17ae 0x21544238831107a 0x914426884f10a6 0x1a1442984ed1d72) (w 0x37cc017883904da 0x536340802f10a6 0xd1c18380a50355 0x37dc15e8df10692)) (q (w 0x20fa136c02f029a 0x298422a8bd7053a 0x1e0c349855d0ab2 0x213410385d10b72) (w 0x37242628de50ad6 0x1a14427863f10a2 0xc94682836b1092 0x214c276814d064e))) (q (q (w 0x18c6017885504da 0xaf41a481130e99 0x18c46b1863f10a2 0xc9c1928d0506d6) (w 0xbc1368853029a 0x2a7c2ba8dc88c63 0xdac318863f10a2 0xc941938d0510a6)) (q (w 0x1a040a6802f04da 0x190c5ad87f4805f 0x201a0a6c02f100e 0x4543b7426d8c7e) (w 0x37447518da88c63 0x2a321bcc37906f6 0x1f9a0a6c02f029a 0x26ec403437b9396))))) (q (q (q (q (w 0xa9411f86048e73 0x25fa152c3790742 0x168433843798ba2 0x1e343d68a41147e) (w 0x2dc43c28a950dfe 0x15cc400820f0ba2 0xbb42c587290ad6 0x201c3f887e50ff6)) (q (w 0xc9c1928e090452 0x1a1440187ed1012 0x201c4dd802f029a 0xbc4038e31005e) (w 0x26dc40e414d8d02 0xbc40342299676 0x190c35188048743 0xe840a682510c7e))) (q (q (w 0x6ac2e6402f805e 0xe865228256829b 0x1262017c681005d 0x1544548881b1a32) (w 0x3b3c31f8b628933 0x1a8e2e88d428b43 0x83c31b8aeb0d59 0x200c27089348c6f)) (q (w 0x1ef422f88288d5b 0x1dce56f89468eb3 0x18da3e8c5d113f9 0x1ef4413882904ee) (w 0x1fee320897a8c6f 0x9dc351481b931e 0x1f1c46d88dd11c2 0x211e47186a38fda)))) (q (q (q (w 0x19ba31bc7590c6d 0xd74336855f06f2 0x1d7c5478a550c6e 0x16842ac87690ec6) (w 0xde60c086a307e6 0xde61bc85b5131d 0x261c4c08a8f0bf1 0x218432187630fba)) (q (w 0x2efc2f445b58aba 0x95231bc02f0bf3 0x1a8e13b8765158a 0x17a23cecc430f39) (w 0x244e017818f1b32 0x329c3518d731c2d 0xc2c3b481d10dfe 0x16840708559060e))) (q (q (w 0x1a1401783f3020e 0x13646ba8d188b43 0xbc31b85510b42 0x2e22d0c9130302) (w 0x3adc76c8ca700a6 0x135403783c10dba 0x348c68c851f01c2 0x15c41bc84d91d96)) (q (w 0x154448981810b42 0x384431b8685005e 0x3840b040b98c6e 0x369c698810686f3) (w 0x2e401781930c6e 0x1dbc3218a428173 0x63c2d0cd9914d2 0x15cc394418f805e)))))) (q (q (q (q (q (w 0x250c320894a8c6f 0x2ec2c984288d47 0xe7c05c442989ae 0x3b441ae855e8e53) (w 0x16d43ac88610c86 0x34640a88637108e 0x63c0c083270aa2 0x29a20c0c6850172)) (q (w 0x5740b0806b1852 0x9440c0818f81c2 0x340a0c0c729005e 0x34c44d041df83be) (w 0x1ca40c0855f83be 0x2e4193802f04a2 0xc9c0df8d508303 0x64c6cc85b58df6))) (q (q (w 0x64c01d85b48df7 0x126476e8e968eb3 0xeec2f685511a32 0x5843128061147a) (w 0x36c15f861b015a 0x64c12882270b6a 0xbc0c086fb0eb2 0x2e419386850c6e)) (q (w 0x272c2148d028933 0x38469882bf0926 0x6040c985510932 0x6040c9855f005e) (w 0x2e4193802f04a2 0x10a65ed894a8303 0x38aa24cc181020d 0x63c083455f9b32)))) (q (q (q (w 0x1ca40c0802f04a2 0x3840ef8cbe8df7 0x60437d8e1083bf 0x157e0c9855e8df7) (w 0x136476b82fb082d 0x30a426b84d30782 0x11c54881df015a 0x34c40ae8161004e)) (q (w 0x1a142af849901c2 0xc9c0c086fb0326 0xbc2a882510172 0x1f7402989248173) (w 0x77e70f87da8303 0x265a17dc4270821 0x16141f4441184a2 0xad61b782b487d3))) (q (q (w 0x2702067c2ed019d 0xabc5cf4417814e 0x157e1718d948933 0x15ba37dc57d1711) (w 0xaf472941a7834e 0x1ca61608e0c8adf 0x399220ac57f0829 0x6c4739475982e6)) (q (w 0xb60b5802c8363 0x69a423c5730c41 0xd5c56e41a78b02 0x15be340856e9227) (w 0x11ea494c18313c9 0x32c4534447b876e 0x56c1cd834892ff 0x56e1cf82bd060e))))) (q (q (q (q (w 0x41a1cdc0db0355 0x56e01780b902b6 0x41a4cbc1ad0699 0x6aa4e0c02f0bf2) (w 0xdac69d8de50232 0x270408382bd119e 0x56e05c802f02b6 0xbc1cf80e10755)) (q (w 0x2e44bf815b0172 0x1a04017815b01c2 0x2e62ab8ed8805f 0x56e0708da714d1) (w 0x233e343802f1435 0x18a428282bf0241 0x27060668b3a92ff 0x20a2238c52508e1))) (q (q (w 0x2cea4e7c84f02ce 0x116456d49e582ce 0x209407b894293fb 0x28fe0ea8a6a941b) (w 0x368a522c2bb0359 0x27044144a6b83b6 0xdfa4e0c803109e 0x233c1bf4ac58cca)) (q (w 0x24d44e088dc95bb 0x2d6e28885589383 0x35ba4e7c9cf1005 0x2d8e15e85751b8e) (w 0x2fd25b8c3c117cd 0x7dc6e54b898846 0x2e7e62e8cb700de 0x140a4fec27713f9)))) (q (q (q (w 0x2a441fb8bdb891e 0x17443888ad10a16 0x21144a9835d01e2 0xcda388c81f11a6) (w 0x38d2568c35d01e2 0x1c444aa4be7805e 0x3954313471192b6 0x272c15f84d70b26)) (q (w 0x38453484931a06 0x39ec14e893c8c4f 0x3846cc8a68853b 0x234c750895297eb) (w 0x2e665cc83be9887 0x1ee2313c62702b5 0xbc4ad47b989b2 0x21e45c048a99152))) (q (q (w 0x25fe247897f18b3 0x28d4373800303a5 0x357a001c1a50db2 0x794001857b0afe) (w 0xce412d82330596 0x4bc1078a2916aa 0x1b3c36983b115b2 0xbc4de40038202)) (q (w 0x7961128260834b 0x3552112c5131295 0x3dc2898d4d0aae 0x38dc70a88428597) (w 0x15ee06f873e8aaf 0x28a20d2c1a506fd 0x386c0594c7d80a6 0xc3c74cbf80a6))))))))) (q (q (q (q (q (q (q (q (w 0xaec6f54ceb80ba 0xdfc3438be69a47 0x3a3c4f08a0a97cf 0x2f9c3408b630ade) (w 0x2d1c6b7456f95ba 0x2b742b784c51b8e 0x13163408be7057a 0x17e20d2c6870349)) (q (w 0x37c2f4456f873e 0x2b44359878e8bf3 0xc1c03782a9122e 0x25fc49e806f8bf2) (w 0x1a14388881f0ae6 0x59434088a911a6 0x6942b78845073e 0xbc34388cf17ce))) (q (q (w 0x310a568c4c506fe 0x253c4aa8953053a 0x39e214ec7d311a6 0x24ac37e893d0daa) (w 0xc2c0e881d904b2 0x264c027829d0bf2 0x211456881990fa6 0x22a40b2839f0ade)) (q (w 0x1a144aa88cf0d02 0x13141bf802f11a6 0x6660d28be70d0e 0x1fe449e816700dd) (w 0x1c4440f857312fe 0x189c42288a911a6 0x1a140d28be70332 0xbc3438681119e)))) (q (q (q (w 0xa72037c4c506fe 0xa764aa89931c7a 0x27bc14c89931d41 0xc1c0ec892f0566) (w 0xdfc4a985f90616 0x15be469894f12aa 0xacc4f782990549 0x17e4185830703b2)) (q (w 0x22a4037856f0ae6 0x6945f38199129e 0x1a1c34088cf0d0a 0x1be262837f005e) (w 0x89c127842f0bd9 0x10452f81ff0112 0xe5c3fc8711053a 0xe741938d510c6e))) (q (q (w 0x664313884500de 0x233c4a78be7034a 0x22a4262837f005e 0x10634386850d02) (w 0x383a037c41701c9 0x2c7c70840898432 0x6644e489a08333 0x69615f8dea8333)) (q (w 0x1020ffc171100d 0x36ca0ccc1990cca 0x1a042da42278356 0x215a127ce110332) (w 0xa6624989cb057e 0x1a1c4d08e11049e 0xa7606f8a66849f 0xa64152c64302a1))))) (q (q (q (q (w 0x363410d85710d0e 0x29ac1ce81db04c2 0x6641938041049e 0x15c434085b50d0a) (w 0x76c1308d8d0436 0x1041278a6b073a 0xe5e3428199064e 0x2984062817102ad)) (q (w 0xafc14c8d03061a 0x16e43c286d70b6a 0x261c40389810ba2 0x86c2b88397131e) (w 0x15ac6c68047040e 0x76c535826504c2 0x1a1c3428681049e 0xc9c1cf839d0082))) (q (q (w 0xa642da43978332 0x98410d85711436 0x38b412781db14d6 0xc941ce8327072e) (w 0x1a1434380410332 0xc843f340418d02 0x354c41d41998dda 0x61c3e4424f9d56)) (q (w 0x23240c487ec830f 0xe760c6861a872f 0x17a21a2c34f0689 0x2daa1cfc1af1b92) (w 0x2f242eb442f8816 0x2bc61844c58a22 0x115421c456f861a 0x16e627687ee8b6b)))) (q (q (q (w 0x5ac40a81130dd9 0x33322f6cd0d1076 0x17e61a68349040e 0x18de08c810f0ed9) (w 0x283a388c9eb0725 0x126c3b4865d1386 0x283a42bc2750aba 0x196c32f86010d42)) (q (w 0x61c3f748a984ea 0x233e2058c62830f 0x15444ff829912ed 0x20ea495c6410eb6) (w 0x134c0a8492f957a 0x29a24bbc4d909be 0x35324bfc11b1486 0xaec1a649c98a26))) (q (q (w 0x70419749eb843e 0x290e2f481bd13ff 0x24bc0c181771015 0x297e29a8504925f) (w 0x212e47881771095 0x17b408981770e99 0x1a9425645ed925e 0x299e1aa827c895b)) (q (w 0x2c1a55ecac10671 0x268470880df057e 0x3112568c92b0ede 0xb941974add857e) (w 0x69418680b103aa 0x384406f82bf0926 0x104568876f1342 0x2d0c34442e59256)))))) (q (q (q (q (q (w 0x384431485750b66 0x1042a889a115c6 0x1dbc05680a50156 0x1dba172c92b05ca) (w 0x19044a14ad18232 0x27ac10f8996963f 0x27ae1ab84b2932f 0x19f41724b478a22)) (q (w 0x6b42f08d6e96c7 0x2f260d781ab0382 0x2f9e14881d504c1 0x1b22514c05d1451) (w 0x2bc5c746c986ca 0x23c44f5897a815f 0x28f25c7ca170c82 0xafc5df86250976))) (q (q (w 0x25fe25e897e9887 0x19045c786911285 0x2ac05686288d23 0x62c0c487ba971f) (w 0x21346aa883e988b 0x349e43c8544999b 0x2126424817711dd 0x183a69ac67d131d)) (q (w 0x39226a1c3b106ae 0x2f1419b4d5181be 0x2f1638f870f0722 0x2c526aec2a90e49) (w 0x1fca216c40b085a 0x7e40444d5f82de 0xc22044c26504ce 0x32dc30f85991ab6)))) (q (q (q (w 0x35860328ca09ab7 0x1184233848715c1 0x35ce2778a3c88cf 0x35de15f84930c51) (w 0x2b865728d3715c1 0x6da649c0df1925 0x31820dbca0f04ea 0x6bc65b43eb87d6)) (q (w 0x307e1e58c1f190e 0x15c40d789e10d4d 0x34de13a85fc98c3 0x39ac51b8d210619) (w 0x2ee2690c0e1015a 0x1e1c0364d83890e 0x361e2028af880db 0x1bca6c4c40715f1))) (q (q (w 0x25b41df40cf819e 0x102c2b846f389e2 0x2f026c6cb9f0e82 0x2f8a6cac741084e) (w 0x1fa643c8b810fd2 0x22ac6d8c4590029 0x231c45888bf0f8a 0x14c4fe4db39182)) (q (w 0x371e0bf87ba93fb 0x122e1dd848b081d 0x372e0bd81850f79 0x379e0d681c11add) (w 0x379a5dbc0dd176d 0x371c3f04de7835e 0x1f640c288029b8f 0x89e0df82269bd7))))) (q (q (q (q (w 0x37be0d481bd1b45 0x89a501c4951405 0xd8c56f4227835e 0x3e0c2800e9be3) (w 0x238a6f9ccbb1321 0x204c46d88dd1be2 0x380e08c876a9bef 0xe3a704c965077d)) (q (w 0x28c06046a18d42 0x385e53d837e9c1b 0x204a6e3cdcb1b8d 0x22b26e5c7ed02f6) (w 0x35544a64e1b862e 0x251270fc983124e 0x19143ee47738ee6 0x83c0594e2b8f8a))) (q (q (w 0x13e43b940b387f6 0x38c652a81091c3e 0x23ec6c7c5d11b1d 0x205447588f311ce) (w 0x363c4274e3591ea 0x210c41f884d1016 0x38f6322896c9b1f 0x13e2729c6451301)) (q (w 0x26dc3a88e658202 0xa1419089128ea3 0x1f3449288e70fe6 0x9f23e6ce411242) (w 0x2604400891386ae 0x1352720c95311e6 0x22d21e7c0e1079e 0x394c45f4e259c4a)))) (q (q (q (w 0x39ae13e87f29ca7 0x1f8a739c20f05dd 0x211441d88531226 0x22fc32789729d0b) (w 0x3a2e0bb88ea92e7 0x252c47589130fed 0x1d545e24913927a 0xd5c1c64e8f818a)) (q (w 0x3a2c421438d8ba2 0x1d3e3a78d549d17 0x108c3d68adf1d61 0x1fdc0bd881c9d2f) (w 0xfec71b8e6e9d33 0x1fbc0b3883a9d3b 0x83c1bf4167902a 0x3a8e0b787e09d43))) (q (q (w 0xfec07b835d1cdd 0x329665288ea9d57 0x3ab647583570ee5 0x213a4efc9df04b1) (w 0x355237bc9470dee 0x2a5421183fb0f82 0x3ace145837e8f83 0x15cc21888790a99)) (q (w 0x27e44c04eb797d2 0x3af61078eaa93f3 0x3b0e10783571635 0x1fca766c64112d9) (w 0x83c74e4ecf8642 0x1e3c154886a9d3b 0x209c02e81691c32 0xd5c71b8e9d109a))))))) (q (q (q (q (q (q (w 0x396c06589a890d7 0x364e2c18d929353 0x38661da83b70a89 0x239c1ab8e6b1249) (w 0x3a76341850b122e 0x13da768c20f1635 0x83c39285bd177a 0x2a54211870907f6)) (q (w 0x10ce219855a8e4b 0x25625dec45700a6 0x1c7c34986451da6 0x3b4e00088a31872) (w 0x3b4c6ba8d4f13fd 0x39b24ffcbb70662 0x2edc34189ff0356 0x1c5c4518c3893ff))) (q (q (w 0x34c472083570e4a 0x2edc28589ff06fe 0x142c4898e9d0d06 0x6143e947258d06) (w 0x32824ffcc450ff2 0x31165db89ff00be 0x32d46bac1890e41 0x185a65ac16502ba)) (q (w 0x191430bc9811582 0x32d407689130662 0x1c946228d310002 0x1a0c5db850b06ae) (w 0x34c453947259d3a 0x1c965db87251227 0x1a143928bb71791 0x1c945db85208e4b)))) (q (q (q (w 0x245c25989248e4b 0xc3415f81aa988b 0x3906745893c996b 0x2fa42b984311a4d) (w 0xcdc5258c389a4f 0x115c09f88589497 0x38747478d54827f 0x3a3e080895314ea)) (q (w 0xbcc3aa8bc51189 0x38746aa8c39018a 0x12cc6a189810e32 0x3a140808c451d1e) (w 0x142c7424c4586ae 0x3a764e58a429d0b 0x3114742817714ea 0x3a745394c458a16))) (q (q (w 0x6e47324c45988a 0xd5c4f181b98202 0x109c2e582071d8a 0x11fc25885450862) (w 0x142c6228d271626 0x172e34187251c32 0x23ac74589eb1295 0x1a0c28585cb127a)) (q (w 0x15ac62c45cb8e4a 0x172e34285ca988b 0x263c74f80710d21 0x1e3c023837f052e) (w 0x387c3ab86d719fa 0x5dc09f87df0662 0x21544a6810111f6 0x1c6285895b124e))))) (q (q (q (q (w 0x1a0c0388d271035 0x1c634285cb0e4a 0x172e47383571dc1 0x22c431381950f99) (w 0x1c9641f89250c8a 0x19144c08db10fb9 0xcc45398eb11b66 0x206e2b186268f9b)) (q (w 0x3a5c6aa47cd8f9a 0xd5c07b817f0fae 0x2e665448b9882ff 0x2e6423f8bd51ca5) (w 0x5fc66885390a7a 0x189c5398eb106ae 0x1c439287cd02ca 0x14f465d417f8a16))) (q (q (w 0x334454484d10a72 0x17445ea89ad08fe 0x3ac41ab8e5307f6 0x189a3e6c50b14e6) (w 0x1c943e6817f032a 0x2e620bfc0710a16 0x14f41ab8bd508fe 0x213c41d884d0a72)) (q (w 0x142c392817f1b1e 0xb1c31e417f80e2 0x11fc3128a350976 0x399410682a90136) (w 0x108c6118339066e 0x1edc3d689c30d4a 0x24942e583570c8a 0x2464490891f11ce)))) (q (q (q (w 0x26e080860d0a16 0x15b2163c16f0f75 0x189e1bf85cb835e 0x385a392c50b10d6) (w 0x3140ac804700ba 0x160c25383c909aa 0x19b4154862b0c46 0x1b3c35287ad066e)) (q (w 0x38c43ab8423040e 0x2e6423f8e650372 0xd5c39285390a7a 0x4040a580710a16) (w 0x78c53541599396 0xd6c2b581a706fe 0x2f542db87af0cd2 0x108c23f8acf0f5a))) (q (q (w 0x17446aa8b990ea6 0x23cc29c853d07f6 0x56471a88f511f2 0x5fc080809b0f9a) (w 0x26e038850b0b16 0x124c0acca431345 0x15d443c8b8102ff 0xc8461c409b8136)) (q (w 0x206c42187f702de 0x270c74886411286 0x23ac756894b0f6e 0x26e038850b0136) (w 0x10e20dccea912a9 0x1eb426880230782 0x11545ea8adf08fe 0x1c9653a8eb11ca6)))))) (q (q (q (q (q (w 0x26e038809b0d11 0x10443147cd8d0e 0x198444286fa9037 0x17ec57583e103de) (w 0x1d743c687ad0aaa 0x11542c585d10f82 0x3ac4729835906b6 0x1043928a751346)) (q (w 0x1c428587cd1036 0x10474841ef8136 0x26e04d81ef06b3 0x7be23f83f71659) (w 0x34fc75b817f1625 0x173c0f7417f8136 0x142c5f48b990406 0x7bc74e89a283df))) (q (q (w 0x7be0bf85390a7a 0x35ba1adc0710136 0x1e8426a81c90602 0x2fa42b983c90be6) (w 0x29cc47884a70603 0x14f41ad835711de 0x1c404d864102fe 0x23e41ab81ee82ff)) (q (w 0x5fe04d807102fe 0x212c0f7cbb71a61 0x268c32089510d22 0x1d7c6a6435b8662) (w 0xf3c4298d4302ee 0x24944c388f91346 0x3864693835b12b2 0x26c038850b02fe)))) (q (q (q (w 0x7342c18d6e82ff 0xf3e343817e86b7 0x349c2fdc0411345 0x5fe04d817f079e) (w 0x2fa45f184310819 0x252c51986411286 0x1c6038809b02fe 0x127422684510e89)) (q (w 0x5fe053879e8137 0x1b3c1e7c3b10c1d 0x1a4617b8b548c1f 0x1c960b880cb1c95) (w 0xdfa3cfcd41109d 0x272c29047c180ba 0x2e82038c0711d3e 0x1c23e6c177170a))) (q (q (w 0x5a4751481b8ac2 0x21ae49d896c9097 0x13ca478c61f0619 0x1c449dc4b51c32) (w 0x11c1bc40719036 0x206e5ff884c86f3 0x38451b813702c1 0x2a260208a749467)) (q (w 0x251a3d7c5d10f5d 0x25f2596c91508aa 0xfec59846f78dee 0x134c0708c90970b) (w 0x19044164ba1976e 0x2f1453f835517ff 0x20fa611c9a30662 0x308a62cc9150ea2))))) (q (q (q (q (w 0x13e43a88755018a 0x33f633f80709977 0x29d4539818319a1 0x71c2c28c2e9a83) (w 0x19f40384c2f8b06 0x13540238bd89a87 0x27e40708a3307f6 0x2474351850b1346)) (q (w 0x394c1658a749b1f 0x15b26d8ceb119a2 0x36c2478c1db11e2 0x39ba6d8cbb71486) (w 0x23d26d9c0f706aa 0x387e47988150596 0x36c65db8db110d1 0x24f41aa827d0fed))) (q (q (w 0x36c44a588eb103a 0x36c40f78d409b63 0x36c66a18cfd0a16 0xf2426a80e110c5) (w 0x3532718c91b1812 0x394c53a83fb1892 0xc843fe4c499d62 0x253c4b688ef1822)) (q (w 0xdfc1e48c091c12 0x312407088f109aa 0x150c2a08b990a16 0x155400989c491e3) (w 0xfec0c48c190eba 0x29cc7298a7508aa 0x142c47881ef1d62 0x38474848f19c62)))) (q (q (q (w 0x250460483c909aa 0x36c46a18cfd11e2 0x363c6d848f180e2 0x23c42ba8ba108fe) (w 0xd5473548f18662 0x245c47389251032 0x21141aa8e8e9743 0x200260cc8ed103e)) (q (w 0x3554413898114ce 0x387c76c875d0846 0x2112533ce371832 0x24bc476881f02d2) (w 0x24bc5338ba0925f 0x3145e28e9094cf 0x11546a68bfd0d26 0x210c4a383551c2a))) (q (q (w 0x2454475881d127a 0x142c6a1892f14ce 0x18a2497c8f119fa 0x299e2698c91014e) (w 0x211460482c51c39 0x142c4a7891712a6 0x31641628c089743 0x206a162c50b1236)) (q (w 0xb1405c881b9cca 0x15045cc847f1742 0x2e628580710a86 0x19044a8899912e9) (w 0x135400283c11336 0x38746aa80c50ea6 0x278c4fc810107f6 0x2e628580b9123a)))))))) (q (q (q (q (q (q (w 0x23b4162ce591089 0x33f405c8541849e 0x2e66a1892f11e2 0x2e605c8e9d1d21) (w 0x1d422a1c67717d1 0xf2423f84d5018a 0x308a122c2451732 0x2ffc5064677979e)) (q (w 0x134c23f867701ee 0x150c4d18ec501c2 0x19de05c80710a16 0x10c45a48245077d) (w 0x142c5f485730b0e 0xfe4250424580e2 0x13e427d8133016a 0x1c5c38c84230d8e))) (q (q (w 0x29fc3ff83210722 0xcc4320895d104a 0x4cc05a84a08ea3 0x2c8c36783f90d8e) (w 0x11fc26980c50452 0x201c41683551976 0x183425e875112d6 0x32ec23f8b1307a6)) (q (w 0x9144f18ec5123a 0x2e428586771c6e 0x2e42a189e8816b 0x2d4038853f12b2) (w 0x10c45a48546816b 0x24f2099cbe90ae6 0x2d603880b50cfe 0x1c2114c3b518dd)))) (q (q (q (w 0xc6c34a42458a86 0x9145b189a287f3 0x2d605a80b900e2 0x1c42a1867f1379) (w 0x6243f342458172 0x29cc05a8245176e 0x2e4122854316c6 0x2d4122824f00e2)) (q (w 0x2e65ee8b3a816b 0x61e4ff818711d9 0x15cc122c3c91945 0x33cc6038c008943) (w 0xfec21c81050206 0x20c44268ccd0c82 0x115440d83a710a6 0x1c434080b48a87))) (q (q (w 0x151e11484f2816b 0x151a33bca1311e9 0x151e05a84b50ac2 0x34c4422816f19d5) (w 0xa644a88a4f06fe 0x254c53a86450c82 0x25643fc89170c1a 0x1d446b289e88ea3)) (q (w 0x23b460483f107ce 0x14fc05a894f12b2 0x16f23a8c0710a8e 0x1cac34781cf0346) (w 0x6c39981050206 0x26646008d550746 0x1d740118423152a 0xfec22a8b2f0aaa))))) (q (q (q (q (w 0x394c4318eb10b16 0x2fe41bf401b9346 0x6241908a4f0ab2 0x249449087f3123a) (w 0x293c172410391ce 0x1e3c2a186f6820b 0x1d7436b80230846 0x34c46a985590ed2)) (q (w 0x33d22a1c50b097a 0xfec59780471466 0xdfc2a188f311ea 0x6c14c8103020a) (w 0x13cc1e983f107ce 0x1364306850b097a 0x14fc6a180b5096a 0x6e3a880710a8e))) (q (q (w 0x3594081c2e51345 0x1d4400d84b509e6 0x151c29f8d43016a 0x293c748401b80e2) (w 0x1904608894306fe 0xf9c65287f70642 0x24f44a38c0907e2 0x250448a894b11d6)) (q (w 0x350c2a3853f0036 0x6e05a80710a16 0x6a05ac8a30729 0x2dfa00dc0710d02) (w 0x1522038cb4f057a 0x15ac5c241058d06 0x11fc1e9ca951702 0xd8c6fb8bd50f5a)))) (q (q (q (w 0x238c40988c911ba 0x33421f8c8cd11b6 0x3a7c7298eb11be2 0x228c1c8871914aa) (w 0x5ec3f3454394e6 0x5ec40545478eda 0x32c42a345558fc6 0x212c2aa46f794e6)) (q (w 0xd8c290416782ce 0xd3c69d8d0d0c6e 0x7be65881ef0a86 0x150c66883631d3d) (w 0xe7a2a1c50b14e6 0xfc42a185559396 0x1584285801b020a 0x34c437b45438a92))) (q (q (w 0x158c2a181671962 0x6c08283f10a92 0x5a453143f18a16 0x37c22a1ca7319a2) (w 0x232446e8b851542 0x233446d88e31026 0x158e2b185488c6f 0x150a0f7c1ef1a89)) (q (w 0x399c2b181ef0dee 0x18942b580a70c6e 0x12ec43c84ef15e6 0xfc41de83bb0962) (w 0x152400d850b020a 0xef62588bb083df 0x7bc75b801b142d 0x566658815887e3)))))) (q (q (q (q (q (w 0x7145518b7d1345 0x187c0918349168a 0x2c4c2498be30bd6 0x109c1f88a6d0d06) (w 0x3adc1de854d0862 0x15840f78d3f0a92 0x7bc75b83f102b2 0x1fda0acc5630a92)) (q (w 0xc3c33241ef82f6 0x19e41c88e91077b 0x270c2a48d3f1cae 0x20741b187730f6e) (w 0x251c28588eb129a 0x252c08281ef163e 0x4160ac88eb103a 0x252c0828eb7163d))) (q (q (w 0x4162a4868702b2 0x2eaa0acc4b509e5 0x39a46a241ef88ae 0x16bc74e8ea687e3) (w 0x41409b813d0036 0x1abc0648480826f 0x1b5c1ca80b702aa 0xd7c2ac87691386)) (q (w 0x23842598ec10642 0x20e474988d30fda 0x217c46a88cb1192 0x1a0c49d8136827b) (w 0xc40268098826f 0x108c21d84f71aaa 0x115c2ad875d0046 0x28540d5404d87f6)))) (q (q (q (w 0x1343e38e6d00be 0x232c42f81290296 0x9842bd8cb48133 0x1f1c753829703b6) (w 0x142c04c883903de 0x236c1fd868311a6 0x4dc46688d3072e 0x26600d81050d06)) (q (w 0x1efa240ccb11bcd 0x213441e8831009a 0x7bc1fd8e52809b 0x29d4431804d1c56) (w 0x26424081290a16 0x6c0828683026e 0xc3406f839e809b 0x1340f7c2bd03b6))) (q (q (w 0x44c67d404d8132 0x6ac24986248a87 0x38b22a4cbe5067e 0x22246dc8d070966) (w 0xd3c28585790a92 0x150c2d7837306de 0x264341804d052e 0x2124716404d820a)) (q (w 0xdcc2bc85491a02 0xa5c2a185af06de 0x264240804d0dbe 0x1360828683026e) (w 0x6c46881ef1d21 0x2fd4753404d809a 0xdfc09b850b027a 0x41434188e3009a))))) (q (q (q (q (w 0x28b43d540998036 0xf0a09ec10f026f 0xf8c06484510e4e 0x2d4515843b087e) (w 0x1d744e186d70046 0x1fac27685590ed2 0xd7c45c885b00ba 0xfec25e84b30c8a)) (q (w 0x1206285837f1ca6 0x13dc21d809b0ab1 0x269408480050eba 0x2f6204dc6cf0da6) (w 0x152626984d508fe 0x231404d8a47100d 0x3b8c07d848112d6 0x298c02e8e5307f6))) (q (q (w 0x162c30684bd10c6 0x1a0c09e837f14ea 0x142c082804d0132 0x6aa04dce9f14e6) (w 0x3ee6f28c510226 0x4e41b982230699 0x41404d82bd01f6 0x12ca04cc099009a)) (q (w 0x252c74880fb069e 0x23ac341893d11a2 0x6c2858099129a 0xe5c4694099820a) (w 0x23b409e82c48137 0x4f2162c6830136 0xb141278105009a 0x26400d86830136)))) (q (q (q (w 0x268c026c105009a 0x21e45c084931486 0x2e52026c04d0aea 0x1a14026409988fe) (w 0x19a458681a6809b 0x2a3c56787ad170a 0x13dc1b087530846 0x26e2e883fb17aa)) (q (w 0x14e429e8dcf1731 0x1eb43308c52827b 0x1e0c54a86930f1a 0x2e120d3c4550ba2) (w 0x4f446981a7188a 0x2374470809b08fe 0x233446d88e31192 0xb162c5850b11ae))) (q (q (w 0xe5e3a98acf1709 0x394c1fd84f71d62 0x142c2b588631d3e 0x321c3d0448188fe) (w 0x158425383c90a9b 0x259404d896c8ac7 0x158c04dc96111de 0x11fc24088631d3e)) (q (w 0x142c0f785611732 0x158e29e85390b16 0x4f41e48c610901 0x129a09ec583094e) (w 0x26c09e8563048a 0x162c28588631d3e 0x14e409e8b8108fe 0x137)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,12215115830),(1,47688366808428672603897123629693132814),(2,3481935),(3,297137347494770285183347638311),(5,14794586003383372562438),(6,1026919682631073939),(7,657604714795638809),(9,450584),(10,309519165923712737481087778833),(12,747804643539490373091471999016),(13,8966113035201688485947),(16,309514329630133965006056054801),(17,3383631),(18,19647258394225192422604814),(19,986406526632845459),(22,2535548817783202240660741470543901),(23,106115153797167),(27,62481017768964913116192491671568973864),(28,3514703),(29,986388934446801043),(30,1982551),(31,117659825176744),(32,1581239),(38,623995230935757854622996947150),(54,8929264587446643253417),(55,963873686900949143),(56,623995230529893451254484885678),(57,1753112),(58,2892111),(59,532377691032703401500782886926),(60,1058448728716075162),(67,279803768576604364068803043350),(68,68915671633582329186009230),(75,52174511276858908223245567086349860904),(76,63774416067403188022100000),(77,188590986487507347711517693390622674035344714694369371),(79,8117414157133615882380),(87,116010826260627),(89,264946674421302480245042307086),(90,1441251940679155744),(91,5801308950768048777592174132060182),(92,160950341171361675045633237014),(93,1008924528259776662),(103,963870386419064855),(122,129207784546474),(125,1094478076094898333),(129,16108011617),(130,76171292748756839694975132),(131,1982678),(132,3416411),(133,1139513522008596634),(149,1094503917571162290),(150,2744607),(151,3481903),(153,42041764574133294031844151901581590684),(154,1135026960918650973),(155,1094503364862263450),(158,2810224689357092197411630572604596800999104603),(159,29319845682366284873023505),(164,69823878775441777262977166),(166,129207784521874),(167,1085494517078286505),(168,1753174),(172,123160135147720),(173,968375087236645023),(175,788217906391629969),(179,105563720744993),(190,1080949679992872993),(191,102266997989527),(192,927820696128970767),(195,123158188392481),(199,69823399006950930005614736),(204,105562915151929),(206,117570471193471488694116358),(210,1094492919300546707),(211,898782251917670068164460511311),(212,1368210),(213,1400978),(214,1466514),(215,1859730),(216,299613830707999702000601530415),(217,1271288134118283426971757827006145081196797986),(219,34154552733070276633559054),(220,1080987068757049377),(221,14905419600110310195234),(222,1384594),(223,1417362),(224,1482898),(231,194621209362531),(233,10847144912192706764806),(238,100067236446375),(239,8929151952371149299727),(240,1035927981598785678),(242,8633913992795529773222),(247,76171292793791184822001839),(255,65977207496735),(257,76171292834334579537576138),(266,11843057419692470886414),(267,10994736874783114616842),(272,102266259734699),(273,128654538801323),(274,981850695974756381),(275,138554573152402),(276,1008927827197239452),(279,19647258394216945615552526),(282,212523165492200682788326650029407069528578917757329434),(284,594245071879327059109264850984),(286,6973711533059362496566),(292,129206173704365),(293,41875144472763757057525538908229812372),(295,105563720261665),(297,1059696320886729280101571313679),(302,100067437764751),(310,942104),(318,4464548965583463874585),(326,13577312602188029632529),(332,1094497869183246483),(334,986407080079843475),(338,1753209),(342,11289920813158069854226),(346,102816485187731),(353,950361788171845811),(354,23021360655213299281181219347437377477915106304058),(355,648554082684100624),(357,279806791223248854758038175773),(358,1445681871819456526),(360,123615100291544634567647238),(361,114859759342597481028821024),(363,11806479192865420779552),(364,8412728729038447321295),(365,128150416794022560659816468),(367,103916131229862),(368,1058466322915647630),(370,131956831871073),(375,37781330205429361757511722),(376,23878388113937700028153887),(378,117570471175457090184601610),(381,128657693171867),(384,23021360655213465434680693368984893640033414226103),(395,12885368887),(404,105565532872871),(405,12886417590),(406,11806208971939372072977),(413,842273196547989558),(418,842270998262923325),(428,14631313498),(429,138554774429874),(434,11806479223652350337056),(435,2515266397298923014271456770277404),(444,968374535937318927),(445,1094493471136735256),(446,12215009334),(447,1425454),(448,309514329630174497402702397472),(454,106692315775975039995224123),(459,104878927046553096636031055),(461,100616790859927),(462,6752224489640446550161),(463,1135040709310996626),(464,14508844018487257410519054),(469,102816686727318),(471,1094503917571096746),(472,3416379),(473,14794739153262386675778),(478,127005875363897),(481,12027736550504451858438),(487,1032515439619671655611281924127),(488,8486466158589753508040),(489,68626507051319342068935786182552019023),(497,117269494144196338226946082),(498,1094495120404390089),(500,1094502817254269082),(501,1080990919330308294),(503,131957033410728),(504,7969961829223347151006),(505,16242311280),(506,8966135553747701907510),(508,960678044181140015910979174434),(511,20771479611373918284407259527203119136),(512,123707272953910),(513,16107069552),(519,8634067138824709456076),(520,1080969473349263407),(522,307042076882487431396084695084),(523,103366643605651),(524,131956831314032),(525,309514329630138465305336471574),(527,86322065391674),(528,133057014972528),(529,3383643),(532,7708172398803540427430645098569757),(534,71032804604059206840533146),(535,1058466873409659027),(537,240188175867049786649616719886),(540,12322906976431257542726),(561,37781330205425513064038426),(563,73450656270314461604733078),(565,63169953139549035506647062),(568,8892357587952935330001),(570,32342344752912628957028366),(571,1026944424327389329),(573,1008923428546789520),(574,72543814295617704243101838),(577,12470512451469814947858),(581,8966171583096624423118),(587,8966135553199758000274),(588,8966135536155247419546),(589,34155991763778153507848224),(591,1094504467595583690),(592,73450914551753090765602990),(594,12987034802380415344672),(595,1026944424931295389),(597,264946977058585738679398146062),(598,130872714015405558066536474),(601,37783396411922745173442592),(608,871610736541905742518072639502),(610,37783211944481459865616416),(625,443220316574990212290379595807),(639,133055739748507),(656,16912629884),(657,2515266406971510306941989988876316),(667,1139536065151606984),(669,990912328437964954),(672,123158188507169),(673,842269899086864539),(675,85771705393185),(676,534855082268526168386226962446),(677,12987016787981636993041),(678,8523413694331284431046),(682,9298253506620750782647),(683,981871590654828571),(687,103916131229846),(694,1080990919330029743),(695,8929174493463661822102),(696,16242262243),(698,15705358563),(699,16242229475),(700,16443482301),(710,1032515441575152628765896966170),(720,100616052662429),(721,96768768655375),(723,29319808829428677921341469),(724,13282196222757367775272),(727,133603280773274),(728,131957033337000),(730,100949475383920686996774982),(732,864757655418904640),(741,1080990916444283026),(747,14020088509750865256508),(748,12765583798204147130397),(749,2069018727022511956627962493747206),(750,12987485162342346924063),(751,17780452848009533727295386665674227718),(752,1139543212648317098),(753,8892398125847945208020),(755,76473229087284912872612040),(756,12349530258),(758,7084391984306607366177),(759,1135039063399415980),(760,1135037413930401964),(761,1135039063399170220),(763,86742825904327642453377050),(764,463043377573595008880301309966),(765,1884353),(769,1053947878404726955),(770,1135036313881682090),(771,1292559484488859662),(775,710651029405472784137509625887),(776,4612203982417885093917),(779,38883691835734473333646765805460217882),(780,120960976511003),(781,824246703410593939),(782,1139545412208287850),(787,1080990916444045358),(790,111234162421339913628229664),(792,120407060603000),(794,13724918087124272185396),(796,15033114711),(798,138554908508340),(809,15053083658781287170102),(817,1020099166546597742856454406176),(818,127005942538415),(824,411078048925814595148352666896638757109794),(825,1026937277300465809),(827,8855301932278463569979),(837,14351864145614343323654),(838,8966176092743230144678),(839,14499438098204019736582),(840,777458686794466667999950790679),(841,3514721),(842,14315123789751604543522),(843,2892097),(844,14942159955973048975366),(845,15089733908562725388294),(846,15089887040847405711394),(847,1040450275608486038),(848,1661864000654606384),(849,15436824666),(850,3547451),(851,1094492920239800467),(853,11806208973589042167833),(854,1080981565830078553),(855,122105197422654854925770786),(856,29319845686888028321480733),(857,2580767),(858,14630928474),(862,3449113),(863,3514649),(864,3547417),(865,4612208486017445355549),(866,1094478076094881946),(867,3416349),(868,29231426707906249435325580566021436396928479019040),(869,127558852329543),(870,3023135),(874,3514655),(875,3547423),(876,14499591230488700059682),(877,2150183021712667094620374800023562),(878,1080977169931051089),(880,14757935753601934344246),(881,133606032556210),(882,3186983),(885,3350823),(886,12886097984),(887,34156139261164601313984526),(889,8302012232500166361208),(890,71635164107590728847581198),(892,6973711525362110013470),(893,297137347494716228791800496162),(895,3547439),(896,3186995),(898,14905509706191610757174),(900,3383611),(901,1062978718233125037),(904,19647258394225192691089440),(905,8043627195683057156252),(906,1196099),(912,15033581664),(913,3187043),(914,279803768724178321057532600345),(916,9003105611335123452051),(918,14942313105852063088706),(919,15052993570294320398402),(920,10552217703737335218207),(923,9298140900131283918875),(924,1884184),(925,2974031),(927,12483444794),(928,1040449725382910154),(930,282280555275775397087943393298),(931,1085496717980950733),(932,3318099),(934,10604396574),(935,11843291631065303212058),(938,3514715),(940,2398328957001978265617),(941,15436234854),(944,819754099772031030),(946,34156139337730741036646417),(947,16241541234),(949,16107323504),(950,10470178844),(951,1196152),(955,8855364996965891448886),(958,2974017),(959,2973999),(960,32342381650910976496189482),(963,1040455771153162409),(964,13577348635934797013040),(965,1728691),(967,86441553765684210439553055),(968,119861331779735),(969,32342381650910976496230442),(970,1589849285690908694),(972,112736502093620529255030818),(973,27808651518889292021841934),(974,37782326473739374294351901),(975,8855491084563197567006),(976,127008761258150),(977,3449209),(978,11806208973589243494429),(979,100617260548153),(980,1035943925054292115),(981,1053945129088696474),(983,896306371543924372040243961903),(984,1053958323832209555),(986,32340979549718945017839630),(988,118207567044691),(992,95662813470735),(993,8634058129426230091926),(998,240188176272882659873069162527),(999,14362476560),(1000,309519165923789306921090285597),(1011,1196056),(1012,623995230898868873924032831688),(1021,138553901154425),(1030,34156139261156903793066016),(1031,73451099037217024275710150),(1040,29319845722916825407553568),(1049,309514329630174494103362068497),(1050,1103513866007642316),(1056,76169411027718040785748122),(1059,1099011915513651410),(1067,299615645240530850851462701088),(1068,10551893412126692425745),(1070,14206428078128464511811598),(1072,16913186940),(1073,13825917006),(1074,101167351906343),(1076,13825622094),(1077,1884389),(1078,14315123807345938333762),(1080,138552827887740),(1081,1040432131183337622),(1083,1139536064883155144),(1084,133605831188693),(1085,1053908840372248633),(1087,133605831123122),(1089,24181431311140196295327758),(1091,23879015370781403396653070),(1092,1135006073687965820),(1094,14161338519),(1097,8966158069548157419667),(1098,96768164479022),(1099,57128644878783260614418486),(1100,13893165238),(1101,1855602349998571552),(1102,1094495670428459155),(1103,1711489362825216060),(1104,34156139369260888915304480),(1105,12214345785),(1107,133605831155925),(1108,36574175408367542557073440),(1113,117659958239255),(1127,8670987648569691291822),(1132,8486340030308973068315),(1161,968379483672428608),(1166,15436726350),(1172,4612122915974116999197),(1173,126456119107681),(1174,131953610063959),(1176,8634008573885262643345),(1179,833262149673730190),(1209,128658296979562),(1211,945838393240854617),(1215,986406528176349339),(1224,1094495120471548102),(1225,8264925050529462878257),(1226,788225053955334286),(1227,1058448729051619482),(1228,12322934001327489499206),(1230,125359158403281),(1231,113813011112078),(1232,1884374),(1233,1884342),(1234,3383583),(1235,2629919),(1236,19647258425742143007178777),(1237,126458870415449),(1238,4612172457219889520669),(1239,1292568831210160160),(1240,19647258394216945615585302),(1241,131956428636249),(1242,12885614656),(1243,10551947470165694996502),(1244,708167595791306944670606041110),(1245,15436029976),(1246,15436873824),(1247,1058466323519676623),(1248,708174245916458614943048925216),(1249,3547457),(1250,100062068416566),(1251,1292568830941724704),(1252,106389641527147222668673053),(1253,1094493471136735379),(1254,8264979067335235330075),(1255,1080950782457413665),(1256,1094503917638443206),(1257,3383599),(1258,16108011632),(1259,842269349196734606),(1260,8486484160887862321179),(1261,73450766883216111613165715),(1262,7600878300365559554063),(1263,91282459710525253729247246),(1264,124808999657623),(1265,15436333086),(1266,10551803339584254976022),(1267,8966153550553756844182),(1268,126458870571104),(1269,37783396411922745173434400),(1270,8855477612254001168582),(1271,1026919683100868776),(1272,1058466873409683663),(1273,15704342615),(1274,1026940026280878283),(1275,8412692695292820635790),(1276,15705358442),(1277,1053941280395296874),(1278,37783101309046414865981457),(1280,1035945575932575886),(1281,1094495670428229779),(1282,1058448728514674830),(1283,12987016787981637378080),(1284,10551947470165694996494),(1285,1094477526137757846),(1287,11806425149669892284448),(1288,8855419025868775497821),(1290,87971601735822),(1291,15436562490),(1292,16107880560),(1293,15034138720),(1294,86441775180659589822799886),(1295,13355924648406880313355),(1296,1085463728873414798),(1297,1491031),(1298,1753270),(1299,1040440377856114857),(1300,91277847339953085911261215),(1301,10551893420373096783894),(1302,16308986035),(1303,1013423728900579470),(1304,1013397337400287374),(1306,282280554095039643588122443794),(1307,968374535870169230),(1308,1094498968695120022),(1309,11806479192865622130736),(1310,138554908508345),(1311,8670811988390934077609),(1312,13577348635934796931113),(1313,12886401170),(1314,12550856883),(1315,10551974489564368805902),(1316,8634058125577939419334),(1317,309504657079788838461712367642),(1318,86441406191725022686732313),(1319,1044962120432017583),(1320,1008923976489705526),(1321,23878056036510077672480790),(1322,3416445),(1323,36269877760486248263516184),(1324,8523422700980246069390),(1325,1044962122311065775),(1326,14362820666),(1327,1139531116342124698),(1328,14362591262),(1329,12215107614),(1330,16309330098),(1331,73450582442805770187129014),(1332,12282151058),(1333,8855477611151603654824),(1334,1062978718233223343),(1335,932341340804694166),(1336,16241918016),(1337,12886392896),(1338,15033876576),(1339,1080959577744744497),(1340,1094504467595583658),(1341,1040432130981970062),(1342,1134992872366907451),(1344,8929061886975671803965),(1345,824254950418817166),(1346,19647110820264355939139598),(1347,932325396946477102),(1348,15033966688),(1349,972895731307430035),(1350,1982488),(1351,3481969),(1352,1135030266030686301),(1353,1135039063399211180),(1354,3383659),(1355,94905289007684416478355482),(1356,19647110820272602746191886),(1357,8634058125027915120782),(1358,1053962723422486682),(1359,8966176069101918019757),(1361,102816753819802),(1362,869282149794267286),(1363,19647258443769736931311642),(1364,1876083),(1365,1094477526070509718),(1366,2028404384168011861222355525255174),(1367,2170465435547780508135207559380998),(1368,11142315338119445266446),(1369,1008872843427455033),(1370,19647258394225192691040270),(1371,1053944579131490446),(1372,1094503917571219669),(1373,564566551012904980684949651611),(1374,777497073694638756173210673178),(1375,1445688469694529562),(1376,1053944579064004651),(1377,1085492868750647503),(1378,127005942538286),(1379,136128068075627420567365118791552516448262),(1380,7084261359569871495198),(1381,9335079442422691348680),(1382,15369650290),(1383,3481963),(1384,102815008776312),(1385,103915594293390),(1386,96218677321870),(1387,1089970077414260850),(1388,3416427),(1389,309519165923712734181814820878),(1390,1094498968963309715),(1391,14020088508102268911676),(1392,68917073721254765286047891),(1393,1035946125889749142),(1394,1013428127551529110),(1395,134703060820136),(1396,1094495120404332698),(1397,13577366650333239574576),(1398,1040449725315760270),(1399,8412728729038447386839),(1400,7084252354570109820987),(1401,8412710711340798935190),(1402,8412710711340798976150),(1403,8855301946026721869968),(1404,1026944424662982860),(1405,1013429223841546390),(1406,12886417581),(1407,1094495670428213395),(1408,1026944424931451080),(1409,1013431422864801934),(1410,1292583126337929242),(1411,1035928531555958934),(1412,8486326528306452881555),(1413,1094477526070542490),(1415,1094495120471548054),(1416,123617277192009961460531234),(1417,8486475169637500305608),(1418,1058466322915647686),(1419,118211594494102),(1420,1292586425544015904),(1421,23878683284360327426474001),(1422,120410617782426),(1423,126458467917914),(1424,1094498968359362743),(1426,309504657042854804172140847118),(1427,127007620407462),(1428,1292566082363932698),(1429,11806479192865420607517),(1430,8855419053355559501905),(1432,13356005721448725102666),(1433,13023964301730452537376),(1434,134702725243050),(1435,1292586425275514912),(1436,29319698112917294823981070),(1437,10551803340134145040406),(1438,62871522110316105037914252),(1439,1040449725517127830),(1440,12765709902292852490266),(1441,9335146991469098057834),(1442,1013413832088191132),(1443,37783396411922195417620512),(1444,1139544311555875029),(1445,1094495119531794579),(1446,1139539913509396685),(1447,1099011914909311159),(1448,986376289995956366),(1449,111225344855148633803726895),(1450,94904624852840169098043423),(1451,29319698112943136233275424),(1452,124806851977367),(1453,12987070831177367224352),(1454,29319698112917294823981078),(1455,13577312604388730871887),(1456,1085496714558021774),(1458,1085494518957400233),(1459,12987052816778052313120),(1460,12987052816778924392473),(1461,120960977551507),(1462,1085463728604979342),(1463,1044962122311000233),(1464,118761684787223),(1465,1589839395724034140),(1466,87421510402081),(1467,1585388571379564576),(1468,7600923328665922953231),(1469,1058460275534569670),(1472,1135040711928479954),(1473,76171292811814382176207058),(1474,109412398870107956041179215),(1475,10551929453568162258970),(1476,15237573604870793191453),(1477,824256049930616982),(1478,9664618512),(1479,133605830647955),(1480,1058469622188753101),(1481,104576695564622343550132250),(1483,104576695564619044209549341),(1485,14020088512500382269497),(1486,9298140877039728304144),(1487,1080990919330291919),(1489,8265109735504090824902),(1490,1094478076094881962),(1491,1508759207657734176),(1492,29319845686895725909377038),(1494,3579082724901046706193),(1495,29319698112943135964528654),(1497,8707921672962785788108),(1498,869297544366366874),(1499,1094493471136538771),(1500,1040450275608510671),(1501,9003105606939157643476),(1502,29319845682389375690997777),(1503,1094475876803010707),(1504,70730683825120790760251596),(1505,8670987648019868377263),(1506,1059731987518848873676346228762),(1507,37783101309053012942479389),(1508,133606837936274),(1509,1094477525197996179),(1510,138554908508349),(1512,37783211944482009621430304),(1513,34155733468823776722681870),(1514,309519165923766794971811274812),(1515,9298140884736309698590),(1517,1094495670428688586),(1518,1292568831210225696),(1519,19647258430245742634549270),(1520,1094478076094660755),(1521,9298240006267967611082),(1522,1040428282691272873),(1523,1085468127255675049),(1525,15034163405),(1526,7674741838959682371724),(1527,1878069771875745852),(1528,13577366650333239771216),(1529,34155991687204313848217632),(1530,968374535937319069),(1531,66498742345067554189582476),(1533,1139544311555596466),(1534,29319845686869884500394006),(1537,279806791223248859707182989344),(1538,16617053865335653605904364094353457167),(1540,1139536064882999453),(1541,1089990971155439762),(1542,2744641),(1543,133603213525146),(1545,828762947421692051),(1546,11806353092076122865689),(1547,118761684885575),(1549,8929264583050610270409),(1550,1085494518957662409),(1551,127008090284239),(1552,1414228699687387195),(1554,1094477526137757862),(1555,8966203116541158547657),(1556,1040449725315375251),(1557,8412710713539419504797),(1558,1026942225773822109),(1559,127008962429102),(1560,8929061901822569136274),(1561,1441253589946597408),(1562,1085496717980852429),(1563,132501755133982),(1564,11806479192865622130720),(1565,990912328638898323),(1566,11806479192865622065184),(1567,842273746773524627),(1568,968376736504135827),(1569,76171292748752439500595347),(1571,109411734719749163661615131),(1572,39881586512057158205022626006384107552),(1573,10551785325185745502233),(1574,130306826453197),(1575,1932097572362125344),(1576,1094478076094898330),(1577,111225787599529900205940815),(1578,73450729886136926427529384),(1579,1945599024791339022),(1581,932332544577454225),(1582,1044962122311327951),(1583,8412557569709464420506),(1585,1058470170803519662),(1586,103366643761299),(1587,1585388571379499040),(1588,1855536378965327904),(1589,1040445877025063113),(1590,1067478470241165512),(1592,123616834470152191827386402),(1593,10551929453568162258958),(1594,282280554205729115229634494482),(1595,309517351944682983435171766286),(1596,1026942225639629000),(1597,66498447071048940483936400),(1598,91277847339953085911261201),(1599,10551947455322220896270),(1600,711654512695975969),(1601,9335079442422691332250),(1602,1085481323207401670),(1603,118761685827751),(1604,1466519),(1605,69823878784448976383066262),(1606,19647258443765338347929626),(1607,29319845736439718850330655),(1608,8966135548799832473746),(1609,8486488680436113793171),(1610,1094498968963571890),(1611,1094498968963571893),(1612,16616688737389691836617105506075492358),(1613,73450582456316567458594962),(1614,1040432681274695830),(1615,8043708243427744768027),(1616,11745247374),(1617,1040455772025569454),(1619,16241524752),(1620,6491118844266153468700924303376398),(1621,11806208973588706598929),(1622,67707557569739948162424879),(1623,32644945066125572801159182),(1624,968376734960574611),(1625,1040450824827379878),(1627,1040455773166624934),(1628,8523418197380820164758),(1630,8523413693780991590574),(1631,304929226402487328758542961326874851360785),(1632,125908511481958),(1633,8412692696942356586638),(1634,1630414672719790122),(1635,1044962121573064870),(1636,76171182131347188388020378),(1637,1040450275608436886),(1639,972895729025728659),(1640,12215091228),(1641,1914091971288039472),(1642,134156727279763),(1643,126457663111246),(1644,126458871070816),(1645,13577312602188029493265),(1646,131956831862896),(1647,8264843975289668640829),(1648,1099011912359174291),(1649,15436791990),(1650,7600896314770914394139),(1651,8855274911783164182555),(1652,12987070831177165439005),(1653,18943669410329915909079727572120764447),(1654,131956832125040),(1655,138553901629564),(1656,126456052301854),(1657,12322934001327489499150),(1658,7600923336362504347663),(1659,986391134678106271),(1660,96768768688274),(1663,846779546095444138),(1665,824250002012627091),(1666,810742502202261534),(1667,864790096045736000),(1668,1135040711928258738),(1669,1085463729074913426),(1670,864793943463911488),(1671,1040455773099507878),(1672,1094503917571063974),(1673,1094503917638443174),(1674,102816753819818),(1675,101716571013289),(1676,15034138713),(1677,1139539913509134509),(1678,6863008500583537827867),(1679,9298212957725321977899),(1680,4685771473528055410338134263750800),(1681,968376736571383955),(1682,119853277724761),(1683,623995230714383416589069009102),(1684,66498483964537087903039633),(1685,12322906976431257542670),(1686,968361891486474387),(1687,8966153565948462940307),(1688,118209782210706),(1689,12986944725439192760337),(1690,16174252152),(1691,13577312604388730609711),(1692,7600842272125008134288),(1694,1058470170803527855),(1696,1008911881862348833),(1699,986401578629161038),(1700,8892141388779454971934),(1701,711635268088307742),(1702,12987016787981905813536),(1703,1053944579802652841),(1704,73450656243292862095245459),(1705,86867928686625),(1707,990912328639144093),(1708,279803768576604378913216659487),(1709,330794342172799683370721218246018749218966),(1710,11585361481450796834863),(1711,927784408554151967),(1712,113811198828690),(1713,86871888371745),(1714,1094503917571219657),(1715,72544072590563283458965672),(1716,594282251772298576948570202283),(1717,119861063303371),(1718,9298253512116161364118),(1719,1135040711928217778),(1720,9298212923638247186507),(1721,9298262518767942295737),(1722,1008886585242165273),(1723,1094498968694874259),(1724,1058472916629209118),(1725,129203220455454),(1726,128104850071694),(1727,968376736504078478),(1728,70730536080009972552138919),(1729,8966158070098450620623),(1730,37783211921949165929889821),(1731,68917073739274662092333259),(1732,71032804631086303169601739),(1733,9298086833846011830353),(1734,73148867564292370530435279),(1736,119860794867915),(1737,1058471821144867020),(1738,70730683838633239379574991),(1739,309519165923789313519502458912),(1740,824246703410618515),(1741,1094475325906346131),(1742,8965982411567752536128),(1743,8965982411568625025088),(1744,7084252339176946802713),(1745,1080990919329906854),(1746,118477903405421912725274630),(1747,828762947488833683),(1748,8707921672960638042284),(1749,824254949747777678),(1750,8265069165717538734161),(1751,1013406134097330321),(1753,27808651491859996669722653),(1754,8412526041763293757582),(1755,1035926881885814886),(1756,98967590600824),(1757,932346290217803935),(1758,12765628834200420999194),(1759,13355924648408021327914),(1760,981871590655615127),(1761,1058442681200779430),(1762,68915893012529460567990440),(1763,85771571175457),(1764,9298253512116429856951),(1765,837755296960430113),(1766,2914887322415409610766),(1767,8412728729038313152669),(1768,124806650757288),(1769,8412557571359201657000),(1770,1026919682631073959),(1771,8929151952371149840465),(1772,9298249016208954138736),(1773,981870489063325789),(1774,1099011914909573335),(1775,1012654900665982928595003260938),(1776,990912328102273181),(1777,68915671624569631903293594),(1778,1094478076094898346),(1780,9298240006267967250602),(1781,1080943082922844193),(1782,1040432681274720431),(1783,131956899332242),(1784,114852565058373786924490781),(1785,601708682971479263127449272524),(1786,10604142622),(1788,1040437628540108969),(1789,8080516174183870578843),(1790,1040418382992457758),(1791,8523364137141049614495),(1792,8375664084311025746090),(1793,1080966725577695344),(1794,1008909131405549664),(1795,19647258430254539801411598),(1797,10551929462364255281166),(1798,116562393989269),(1799,1026919682631098536),(1800,1982694),(1801,1080990919329906834),(1802,981870484633411611),(1803,1040432130646196270),(1804,1135030266232520905),(1805,105565330604089),(1806,264946977058585753522872246294),(1808,117651435413527),(1809,15436529688),(1810,126458468417626),(1811,8633913996085943459883),(1812,1196147),(1815,1982646),(1817,15033327712),(1818,5111761502069282085085689812615227),(1819,711654509138894875),(1820,14630674522),(1821,827014676003959742973000204302),(1822,1876023),(1823,225322920576877649162462814222),(1824,8265123235304366096417),(1825,1630414672786972714),(1826,12483190842),(1827,225322920576877649162462814225),(1828,8966144560948835467414),(1830,12322780866295170981919),(1831,118761685926067),(1832,1139544311555645621),(1833,15704965226),(1834,138554908549305),(1835,11806425149670160719904),(1837,11806208974138932191257),(1838,8966067982160903987351),(1839,1099011912090706067),(1840,1621361843598065703),(1841,8265069139324829949967),(1842,12765561280206010277919),(1843,1099011913835569335),(1846,1085463728873529489),(1848,94907429095759373452927002),(1849,37782879758955350617096239),(1850,1080962878159519856),(1851,539769061058762446553242501160),(1852,86441553675605619815735313),(1853,264946673646399610962649014289),(1854,9298212975316300472413),(1855,1026919682966642856),(1856,122408351372412926619615298),(1857,11806461196059701379097),(1859,10551803340134145040398),(1860,9298240006267967332527),(1862,1053944575439527979),(1864,14631223386),(1865,7600896314764337471503),(1866,123315045737123898500644930),(1868,981870486714064929),(1869,8855491099955487432747),(1871,16912924796),(1872,95664692748331),(1874,10551974491763392094230),(1875,12483739706),(1877,309517351981630540618521722909),(1879,16107044919),(1880,16107618416),(1881,132503030833198),(1882,5838725143),(1884,133051511152670),(1885,14362984526),(1886,309517351981630540618521763869),(1887,981886981401468955),(1888,102261091672122),(1889,309517351501898090115840081937),(1890,15436611648),(1891,14631485530),(1892,116560313606293),(1893,138546787393625),(1894,1876071),(1895,927808048926826553),(1896,264943047090355745753244368913),(1898,9298239962829606887517),(1899,16242032718),(1901,14362574876),(1903,846779545692659869),(1905,264946977058585738679398121486)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2546962 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x26c5a7857901f5 0x44c0d7409b827a 0x9161fd8bd2827b 0x134162809b0d11) (w 0xd1a04dc01b020a 0x16bc51681130356 0x7bc20f8136858b 0x6c04d88d11d22)) (q (w 0x124c39f409b820a 0x2cc42b588791702 0x238446983fb034e 0x233446d88e311ba) (w 0xdb416241a78a16 0x6c0268687034e 0x26c1ac81050136 0x1341628a16809b))) (q (q (w 0x268a04dc01b020a 0x26c2ba8579169e 0x13600d804d142e 0x3ec09c81ab0699) (w 0x349c50b409b857a 0x285a0d3c01b009a 0xc0402641ef984e 0x129c75381ef142e)) (q (w 0x134082853d1b9e 0x69e0d3801b11ae 0xfc20f7c10f181d 0x2f2c1a6809b0c3e) (w 0x7bc16281391992 0x14f43418d9315f2 0x26e026821f020a 0x4e6218842714d9)))) (q (q (q (w 0x12c425d8e671345 0x26c69381390a8a 0x1fa204dc1a7009a 0x268c2b98c2f0942) (w 0x4e6341809b009a 0xaf41ad8dcf0aa9 0x4160d381050272 0x4e625884b51625)) (q (w 0x1340828d271345 0x1c44f089e683df 0x1346938e190272 0x12c425d8e66809b) (w 0x41402681ee80e3 0x2162026c1a70136 0x19fc026409b82e6 0x6e00d8ea6820b))) (q (q (w 0x4e640a84ab11e5 0x31220d3c67d0099 0x218c7488d4102b2 0x69c08282290a16) (w 0x69e000883682b3 0x268c026867f0265 0x5dc429413382b2 0xddc162415992b2)) (q (w 0x1a0402681330036 0xd3c117401b809a 0x41414c8a42809b 0x6e00d80410036) (w 0x416322864b1315 0x4ce2538dcf1835 0x7be18680df0355 0xc3418782a9154d))))) (q (q (q (q (w 0x2b5a114c1db193a 0x98c1bf429983f2 0x22cc06788368603 0xd6655d8c5e819f) (w 0x2a121f8c05102ad 0xbc413a8a0f042a 0x2a9a10ac05d04ea 0xfc2213c2f705e6)) (q (w 0x2dc421e44318dae 0x57405687668903 0x4ce29581328943 0x13ac39744ab92d2) (w 0x3740b044e789ce 0x28244d38c3889d7 0xe441878ac48a73 0x37c66745559cae))) (q (q (w 0x230c130876703de 0x77c12c4563820a 0x230c0e881db114a 0x1b2c21e457b820a) (w 0x16742bd892303be 0x274c0118a8f051a 0x375c49187170e3a 0x12820efc7db050a)) (q (w 0xf2c59f84d50ace 0x41446180e11c22 0x340c698428d820e 0xc3c70344a1832a) (w 0x56c02388a503a2 0x6545188daf0942 0x230c070804111ee 0x6ba250c107020a)))) (q (q (q (w 0xdfc2bd856d1a06 0xe3c38b81df13a6 0x23dc708815b061e 0x41c08288c30082) (w 0x12843418985051a 0x134c690876682b7 0x3844250815b0ace 0x41c08288c301c2)) (q (w 0x1a0c4c2415b851a 0x10447b828503bf 0x77a146c1051186 0x36bc45281df84ea) (w 0x10447b828d0fb6 0x41c08288c301c2 0x36646588a80851b 0x63a250c1951a62))) (q (q (w 0x38443b38d0303b6 0x23dc146815b0942 0x41446181070082 0x128633f898c831f) (w 0x63c0c8882b06c6 0x10447b828d02b6 0x74a0adc1051186 0x1ba457e8dd303c6)) (q (w 0x74434c830b061a 0x55412c82570066 0x31c06489a513a6 0xe543ac8717018a) (w 0x63e0b9804f04e6 0x7e43c38a3f0ae1 0x32741868afd1ba6 0x11c54241e383b6)))))) (q (q (q (q (q (w 0x15ee06f8766851b 0xc840c7837f03c6 0x22044868969100a 0x23dc708858b1316) (w 0x41446181070082 0x63e653815b10a2 0x269438b8c390941 0x237c0ad885102e6)) (q (w 0x10447b88050642 0x16be4c581051186 0x2cfc1978069126d 0x3274186856f05ba) (w 0x15bc64545eb83b6 0x3b44e9825903a2 0xcb40aa89490e2e 0x229402782731cf2))) (q (q (w 0x5cc70889690bd6 0xc8446f815b10a2 0x41c02088f7100a 0x16bc4c581051186) (w 0x41c0c7857b194e 0x2a620c7c1051186 0x248c02e81df83be 0x56c428816f0796)) (q (w 0x41c02088f70642 0x76c45281d11316 0xcb608288c31c22 0x11c02e8a2f1245) (w 0x229419681df0b5f 0x63c70881d103b6 0xc840ad885102de 0x230c02088f7100a)))) (q (q (q (w 0x3b220efc98b020a 0x5040a2830d05be 0x5540ab80ed018a 0x237c2a1814485bf) (w 0x30e4134837f069e 0x1c5c1ca8a0f0722 0x10c4c682df134a 0x15a42778af90cfe)) (q (w 0x38444b4819b0956 0x56c428816f031e 0x10447b88050642 0x262c08288c3020e) (w 0xb7e341898503be 0x252458084f11995 0x25a40ab8c7f018a 0x56c42881071c22))) (q (q (w 0x5bc59584a0865b 0x23dc190815b10a2 0x262c08288c30082 0x10fc22983c28943) (w 0x1cd449183f70876 0x252434d8d8d0a0e 0x3b404880ef0192 0x5540ab8c7f065a)) (q (w 0x128438b89a50046 0x220448682df1056 0x5bc708858b007a 0x23dc0ad8851100a) (w 0x41446181070082 0x55a01ec683130a 0x269401182df8902 0x283c2b1837e865b))))) (q (q (q (q (w 0x13bc491832d0e2e 0x112c23b846d0102 0x11c3418985007a 0x21440b7818f12d2) (w 0x23dc402832102b6 0x41446181070082 0x2252040c1df1316 0x1c5c1ca8a0f04d2)) (q (w 0x11b42778923065a 0xf44c2844b08ee 0x5bc0c789690d06 0x2014190815b10a2) (w 0x230c083804111ee 0x2040ef898b020a 0x16bc1e58922807b 0xac40f7432d80ba))) (q (q (w 0x368c56b89e114d2 0x29ec13282970512 0xf4196837f1506 0x41446181df0102) (w 0x56c42881071c22 0x37c545403d831e 0xbc13a88f68103 0xf44ab81051186)) (q (w 0x127425f8744805f 0x262c276880482b7 0x10f20c7c03d12ae 0x143c2ad41df80ba) (w 0x10447b42b1889a 0x1a6a196c1051186 0x45c6f143c3818e 0x20141908a84893b)))) (q (q (q (w 0x37fc0628851049e 0xe1c01e8957193a 0x11c4c58107065a 0x76c130826914f6) (w 0x128608288c31c22 0x384428824f1509 0x255c08288c3018a 0x93e1968387007a)) (q (w 0x2fcc38f865b189d 0x1f6c0c5845f072a 0x2b5c1458289130a 0x93c18681f905ba) (w 0x11c13484a1061e 0xf44ab8a7b04c2 0x76c4c58107065a 0x93e08288c31c22))) (q (q (w 0x263214cc23f0531 0xd5c250c1471812 0x28405587a11502 0x237c6188571066a) (w 0x86410d82430482 0x93c103832d12d2 0x38440ed830d0552 0x2612255c1051186)) (q (w 0x248c22584550c16 0x13b42df83cb0aba 0x8044028571149e 0x1a4c2558ad70f0e) (w 0x255c38b871f0e12 0xa644c58107007a 0x76c185830d05ba 0x93c08288c31c22))))))) (q (q (q (q (q (q (w 0x261422a80768957 0x30e4491898d0cfa 0x293c46f856f0796 0x255c4b4820103c6) (w 0x11c0838387007a 0xc3416e829904ca 0xc2c18784ab049e 0x4144618e1103b6)) (q (w 0x1e8425041e3865a 0x15c461c80a10156 0x90c46f8c311502 0x78c56b82190436) (w 0x25a42558391069e 0xb74187824f065a 0x38440ed830b061a 0x1f6a0f1c1051186))) (q (q (w 0x5dc0c5885100be 0xb7414c826503c6 0xf44ab830b061a 0x230c70881db065a) (w 0x41c2bd824f020a 0x55a0c5c1051186 0x62440241e38c0e 0x93e18e88048487)) (q (w 0x230a14cc1e704a9 0x128608381050af6 0xcc00e81e71931 0x55412c82570122) (w 0xb3c36b86ff02ae 0x8b443282548957 0x62c45281051186 0x93c1ca422d8942)))) (q (q (q (w 0x17a225fc32d1386 0x12fc34a868b0116 0x12ac02c8055045a 0xe541c9830f059e) (w 0x230c440890d12ce 0x62c452832d020a 0x15743b486ff1386 0xd1202cc03d12ae)) (q (w 0xc3c12d8391040e 0xaec61f830703a2 0x11c0aa876701da 0x12840c588a5065a) (w 0x41a116c1051186 0x3844116834594b2 0x3842116c4a112d2 0xd162508969068a))) (q (q (w 0x41c25fc491167d 0x28743b389491c22 0x8b446f8345008e 0xcb4250803d12ae) (w 0x3ac1ec8028845b 0x36418c839105aa 0x2c35483e30d72 0x382c00f80350d16)) (q (w 0x77c21d81550122 0x8b4491805d1456 0x8c02c827304de 0x270c37f86d70d82) (w 0x259c2ae87690eba 0x255c0828881121a 0x62c452832d007a 0xa633e898c8017))))) (q (q (q (q (w 0x10fa02cc32d06be 0x3a542c7855900ea 0xd412d836703a6 0x67434c803301de) (w 0x28ac04886ff00ba 0x1d6372869d0dae 0xf8c03a80c91009 0x259c1c880590d5e)) (q (w 0x11440828881121a 0x9bc01e89570016 0x1b5c515832d04d6 0x166491818b114a) (w 0x259c0148e950965 0xcb401e8957121a 0xcc432825a80eb 0x1d419180c90d32))) (q (q (w 0x1abc34e86d90e0e 0x230c440890d12ce 0x9ac13784a1020a 0xc3c048818b114a) (w 0x201203ac32d0712 0x28ac02c80750632 0x17419686ff0dae 0x248c228818b114a)) (q (w 0x16601e89570016 0x15644c586c90051 0x24344b380590ed2 0x62c452832d1102) (w 0x255c005892308a2 0x18cc01b4059807a 0x3a0434e87790636 0x162c33e898d1d2a)))) (q (q (q (w 0x24344b38e111316 0x17d401e89571102 0x62c452826b04de 0x1a4c01bc559065a) (w 0x16438d871f0f46 0x255c005892308a2 0x1d7401b4059807a 0x55436889a50f46)) (q (w 0x62c452805d00b2 0x255c005892308a2 0xcc34d4037807a 0x96412b8091003a) (w 0x26944e98a2b02aa 0x93c588403380ba 0xe541c9888112ce 0x19f44c68e95065a))) (q (q (w 0xf44ab890d12ce 0xcc74a802880b3 0x24344b380590e2e 0x11440c588a51102) (w 0xf44ab800b1246 0x12ac1ca400b806e 0x156441087691386 0x248c02e80370016)) (q (w 0x255c440890d12ce 0x62c452832d007a 0x1bfc36b822c8017 0x255c2ac87691386) (w 0xa2019c00b007a 0x41c25f89490a22 0x1d9c250803d12ae 0x214400580331c22)))))) (q (q (q (q (q (w 0x1ea4571400b831e 0xde18789288067 0x381c0e8856f0a09 0x20143ed832104e6) (w 0x28dc0ae8047031a 0x142c28f897f1056 0xd5c5a384b31292 0x2294196803d12ae)) (q (w 0x41446184a10316 0xa446f898b0016 0x43c0c6815c8053 0x147c259898a80b3) (w 0xcb401e895706c6 0x74461f8a4280eb 0xe1c4c583211532 0x43c51b8047100a))) (q (q (w 0x20ac02c87db04e6 0xa433e898d00ea 0x128400581051186 0x41c196818b114a) (w 0xa645488568017 0x19c202cc1f10df5 0x74454c40758532 0x2014659832101d7)) (q (w 0x11c5bd84af077e 0x2cfc1e5869f0ae2 0x11544918b9f14b2 0x262c42b81070896) (w 0xcb401e895712d2 0x2c4c2802f0942 0x248a017c18b114a 0x22a408384550d3e)))) (q (q (q (w 0x2294196803d12ae 0x2c4c284a10316 0x2e4c5802f09b2 0x270c1ca84ab0725) (w 0x39c0478152805f 0x2c708408f818e 0x270c37f8ca88017 0xcb4121800a81df)) (q (w 0x221a005c03d12ae 0x11545d7403d80ba 0xfb41f38b14820b 0x63e28884f68317) (w 0x8b615d80a50699 0x90e08f80a91539 0x23e2127c397172d 0x115c219431b9256))) (q (q (w 0xd160ed859a865b 0x20221b3c0dd0dd9 0x2d846da438982de 0x254c73d8844872f) (w 0x8c419c43d98fa6 0x228c70d423b8476 0x10c6218874287db 0x320c1fb80ed110d)) (q (w 0x2c1450444338a06 0x191c6db44a18202 0x158e0b789a88957 0x17fa2bdc27517e5) (w 0x86c4ca45af850a 0x181e20585088bd7 0x2eb2319c53d1a51 0x194445f463787f6))))) (q (q (q (q (w 0xbe454c46619266 0xbc602e82f1150a 0xbe60e281c90545 0x8641b5828719fd) (w 0x14445b98b5a850f 0x283c02e82cc8cd3 0x26940aa42cd84ea 0x19e62888d4c8ce3)) (q (w 0x13ea34fc0cf1509 0x97422344fb8a26 0x1aa6023815484bb 0x20da35cc64902a1) (w 0x137439746c982ae 0x13842ae46df89b6 0x13ee07b84fa8dd3 0x4411982d51559))) (q (q (w 0xe5404780e703da 0x1a7a008c15701d2 0x9fc1fc408f87da 0xfe61c9839104f2) (w 0x111422383e718f1 0x48609085048d3f 0x108237bc1690f49 0x255237dc1db1bca)) (q (w 0x1c6e0ed867f05ca 0x374c73a82e3060d 0x2b4a393c1d512ca 0x1c5c4d28155008e) (w 0x5a4183830f1656 0x3b41a08e03109e 0xdac47a871b1312 0xd0639383731052)))) (q (q (q (w 0x9041a08b0b0841 0x10821a0c1db0e4e 0x10861a081db18a2 0x1bea393c1130ed5) (w 0x361237dc3410432 0x23d467089871bb2 0xc3c19282e7139e 0x145c1d588291312)) (q (w 0x39d43b5811f128e 0x1c6c4c481d50df6 0x1c9c4148e030682 0x2aac1f943258842) (w 0x441c84325864a 0xc9406d876a8023 0xeae1a78bdc8683 0x11c0f7806f02ae))) (q (q (w 0x3144b280891a2e 0xd04427816f061e 0xbf419388f51006 0x1be73a832505fe) (w 0x1bc68a81ef1431 0x1be19282fd05fe 0x8641a3836b15f9 0xc1419282fd00de)) (q (w 0x1bc0ed89d480df 0x1bc15e83f280df 0x22342ba8b2080df 0xbf610f8c2503b6) (w 0x2372192c0df0ed5 0x286a193c9470202 0x9521a0ca7501c2 0xa445f2425584ea)))))))) (q (q (q (q (q (q (q (w 0xfce1a88c7086d7 0x2a72210c47f09f9 0x281a37dc11f0f62 0xddc76f471b9d82) (w 0x9a413a88948e57 0x1cd614589ee8e67 0xabe1578be704c2 0x25523a2c27515d5)) (q (w 0x99c1bf46ad8d5a 0x262413a88fa8ea3 0x1dce5eb88448ecf 0x4b6515812d1c99) (w 0x25523c3ccdf11d9 0x171a36ec6dd1b5a 0x55c53047a3843e 0x18de28886368f53))) (q (q (w 0x207a3edc4df19d1 0x254c4ad89171d7a 0x1fa654888d3127a 0x239c41d8cf50271) (w 0xf601e837e8273 0xe080800302a9 0x10f23ffc28906fd 0xf7402c480588b2)) (q (w 0x2a8c70743dd8bfa 0x1946d5481b83ea 0x112421284469063 0x399430a85d6884b) (w 0xec40848a55066e 0x144450481010d9e 0x175e0628bfc8893 0x144448a848f1aad)))) (q (q (q (w 0x3ec1a7827d0a16 0x13b419089291032 0x3aec3f9804111ce 0x1a0c48b8927124a) (w 0x24ac403427d8cfa 0x399c0ec8ae68c2b 0x294056830d060e 0x135a424c39f057a)) (q (w 0x212e1e5849301be 0x185433e839f00e6 0x212c50d40738ff2 0x19f44ac839f13d2) (w 0x2146425839e8c2b 0x335472f881b0619 0x31445858241057a 0x131444e894a90af))) (q (q (w 0x215c432c62b0af2 0xe7c4248c51069e 0x190c4c782bd06b6 0x19f442881510312) (w 0x21440a88d19136a 0x212630a80730cfa 0x215a428c34f10c9 0xc1a42bce67015a)) (q (w 0x3ec20b882d006e 0x346201bc2bd10a2 0x215c01b84d91396 0x263c15e835b073e) (w 0x212418d892b0312 0x9f433e80730c2a 0x21a201bc0410d06 0x2d3c73385730f62))))) (q (q (q (q (w 0x1ce17f82bd10e6 0x1ec44ed84d71d75 0x9f643482bd10e6 0x87454f824d14f1) (w 0x1cc1738dd504fa 0x246c17f81f5123a 0x8b4120841680e7 0xc6e116886884fb)) (q (w 0x1c441cd8d5f107d 0x81c17e837f04ea 0x239c490834f0636 0x1cc18381d10082) (w 0x21a218dc037057a 0x1cc183831b082e 0x37c75d4073857a 0x1ce0398aab10d2))) (q (q (w 0x90440d8dd10dc5 0xb8c0fa82bd1616 0x188c33a8dc88483 0x2b9c42b431b857a) (w 0xc1c0fa8583035e 0x6a21adc2bd061a 0xd6c18d8c51171e 0xd6e15e830d060e)) (q (w 0x18566f284170355 0xc6e590831b1cb9 0x19cc03d80710281 0xedc31e407180fe) (w 0x2804033807107a2 0xbf40ec82230b86 0x27406d89e1184a 0x210413e8dd1045a)))) (q (q (q (w 0xbac05282bd0cea 0xc6c2c181af10ae 0x19a038c35b0c2a 0x170c50083d108da) (w 0x26d2033c2230ae6 0x1ea44d287170722 0x18c0238c7b02ca 0xedc1dd80670112)) (q (w 0xbfc2bc863d0d12 0x19d44208071061e 0x36c04e827d05d6 0x54442b822d014a) (w 0xc6c2c189e1035e 0xd6c0628615069e 0xdc15e804100e6 0xc341208c50806f))) (q (q (w 0x1562033c2bd060e 0x21ec4c0407189be 0x123c65c857480e7 0x5ec404407b992a) (w 0x22627786f280ff 0x18ca04ec10d0739 0x145c75542418336 0xbfe4e789c084fb)) (q (w 0x4fa05bc14b016d 0x68c36d413f82ea 0xd6e6ad8b3e8637 0xe7623680610889) (w 0xd6a019c0df0065 0x26bc0aa435b8796 0x17c21e8c04f04e6 0xdc46e844df849a)))))) (q (q (q (q (q (w 0x158c403437586ea 0x17c656488368af3 0x21141c8869700e1 0x9a42d146339076) (w 0x392408d81ae8b47 0x267c63684448ce7 0x1b8e07b881e8db7 0x1bce74380f11651)) (q (w 0x1f623d4c0c502ad 0x13845ab47b180a6 0x21145b488529093 0xd5c3078a1c90a3) (w 0x50e12581428c1f 0x260c4a68ceb11c5 0x2382125c92710aa 0x1faa42bc7ed0642))) (q (q (w 0x7f45f248658c8a 0x275c1bf41fd96de 0x245408088cc90f3 0x4046de487b907e) (w 0x124c16086289103 0x7ce0f98b8a9147 0x2f12452cd711299 0x56447c48a98daa)) (q (w 0x17c62f8885282b3 0x1b363c786cd16a5 0x16da459c4b70c79 0x3a444318e5307f6) (w 0x16dc39d843a9187 0x554563802e8e77 0x1b5c05b805d0192 0x7bc18784e291bf)))) (q (q (q (w 0xd7c46f44e3840e 0x14445ad84b30ed2 0x232c46a87ed1d82 0x237e46888cd10be) (w 0x20ec42782850f7d 0x28fc0fc8c2491df 0x398c42248f183aa 0x394c1228e9091ef)) (q (w 0x249a122ca751d62 0x174490490d8a22 0xe545394923909e 0x230a497c7691386) (w 0x29cc2b983910efa 0x238a461c56b1346 0x24ce53e881306c6 0x1cd2486c90d1229))) (q (q (w 0x46c37647358522 0x75c1488204926f 0x24ee13a837e840b 0x252647a845511cd) (w 0x322405281af0c51 0x255e24784d30a0a 0x15642ae84511d29 0x19bc2e7860a92cf)) (q (w 0x123c1f485050a16 0x28d4004831a87d3 0x1f8c19088528013 0xc3c18380e10637) (w 0x8d61ed823492d3 0x3412111c2231bc9 0x3ae21edc289051e 0x59c4c2c853058a))))) (q (q (q (q (w 0x26146b1498b8d0e 0x358a4c2c98b108a 0xdb6422854106da 0x1be40ea81d719e1) (w 0x262e4518d0e8df3 0xcfc53081ef14c5 0xdbc1ed86f904c2 0x26141b6868702ce)) (q (w 0x2a3c3c4838e86db 0xe3e3db87b31386 0x124c42585750c51 0x38dc40943db857e) (w 0x208c29b40f381e6 0x3cc46845378a7e 0xd5447340f39c2a 0x83c48f453f9032))) (q (q (w 0x23e472d88068df3 0x1ece68e88b48f13 0xc14062830f17bd 0x309410085989047) (w 0x5a4414498583b2 0x1a842ff498d909e 0x16be22c85ae8d43 0x2bf24cac2750bfd)) (q (w 0x8d42ac499b8082 0x1d741c983910ab6 0x1b3c4d286c70e2e 0x5ec403423586aa) (w 0x267e574801a8d8f 0x26a67088d2f1341 0x26be15f80a510e5 0x290a4e0c573171d)))) (q (q (q (w 0x2afc37b49d78082 0x19fc05d49ff86aa 0x35dc2498a67099a 0xed4407876f1146) (w 0x1532266c57312da 0x15362b983c91aca 0x121c43f88a71c9d 0x23e418b8c14914f)) (q (w 0x60c3f74317900e 0x207a500c7e10ff2 0x62c1df4a0d82f6 0x18fc47c418b937e) (w 0x3840338a70937f 0x1b161b486c49427 0x17321b4c3691749 0xefa2e2c5c50dea))) (q (q (w 0x51237acab91aca 0x26d44744a3185d2 0x28fe08084fc9467 0x13e139804f005d) (w 0x293e403816f10a5 0x26da536c40718c5 0x126a53ecc39134e 0x2a4033449b84ea)) (q (w 0xaf45908497015a 0x2a4052860694ff 0x2a0e02081669503 0x5a637681690ed9) (w 0x3b6a54fc1c515ed 0xafc6684aa18926 0x2a863b68aa10c52 0x2a9e2cb82011b45))))))) (q (q (q (q (q (q (w 0x276e24989db09ad 0x3b6c41289e10eda 0x2a84416864119a2 0x20ac31f882c904b) (w 0x1a5c5034825904a 0x3241914697941e 0x28d434c87070c7e 0x24c16481bb0db2)) (q (w 0x1a2c1fc88c48647 0x22bc42d88b906ae 0x54452c89a287f3 0x22c438b83f901a6) (w 0x11c028804b0e12 0x84c1918b25066e 0x216c45d88b906ae 0x9e413f80c5115e))) (q (q (w 0x1b6606387ea84f3 0x554024804b07f2 0x1c3c38486d50e2e 0x1261ab82790672) (w 0x1adc156864901b1 0x1a64347831d0e06 0x12c04982c90646 0x26943848155066e)) (q (w 0x118c38b8213041a 0x22e41ab80490726 0x782024c8af10b6 0x22ec511815114b2) (w 0xce44588047040e 0x2694384885902aa 0xd5c1e8837f0e2e 0x1241c8404b818a)))) (q (q (q (w 0x38ba024c3570096 0x22c1be404b8c1a 0x1a54380804b055a 0xe4410682c904fe) (w 0x1c5c19c8337187a 0x54c36789a50762 0xd5c45c885b0092 0x17dc21381528093)) (q (w 0x1dba024c3570092 0x47464d40d981ba 0x36472486730236 0x544325800b12da) (w 0x78632282ed0ca2 0x2382106c06114b1 0x133c64842138c2e 0x19f426642799946))) (q (q (w 0x1dbc1df84931706 0x19144b6854d114e 0x2c2b9865102a2 0x9fe17689a30c96) (w 0xc5a191c10d0edd 0x1f740c988f906aa 0x270c3ae855b08ae 0x144c27d87570846)) (q (w 0x9fc4c083fb02ca 0xbb40f08e910c8a 0x376c3a787a48327 0x65c74f88f907da) (w 0x33440c98a750cfe 0x59456888e10646 0x24940b180ed02c2 0x268c328815114b2))))) (q (q (q (q (w 0x191413f898112da 0x36417681e11d22 0x64e322865102a2 0x3a7a0cbc68314e9) (w 0x60c4e443178cfe 0x23e4103872b19a2 0x2b643ae86811b7e 0xfec679873d0046)) (q (w 0x26040f08e91124a 0x64c023864504fe 0xfe6176867f14ea 0xfe40328ad1026d) (w 0x9fc322864b0016 0x224c3b743f98326 0x59403b442781b2 0x1dbc191849302ba))) (q (q (w 0x42427d882d01b2 0x238422a8cf30e7a 0x11c33f8a7507f2 0x64c213892507f6) (w 0x260432881511346 0x784748864504fe 0xfe6325800b05da 0x5740b2867f0489)) (q (w 0x1dbc5db8b8f09b2 0x2494023827f01b2 0x19144d18193084e 0xfe42b585f503c2) (w 0x2c176865102a2 0x19f475842458c96 0x2dd2122c2ed048a 0x1d745a0855901da)))) (q (q (q (w 0x10fc39e80230212 0x124c26c84d70782 0x3643b781350a92 0xfec023868314ea) (w 0x268c0c98427124a 0x19440a8864b0016 0x3a44322827f1302 0xbb41228e9f03c2)) (q (w 0x15ac45188e087f3 0x1cf456c8b310f5e 0x124c26b83c1087e 0x17c1bf80d90ede) (w 0x109c49283fb008e 0x192c00589a30326 0x9fc4c0865102a2 0x91474f81e11d22))) (q (q (w 0x19141fc898705da 0x376c0768aa488c7 0x22c24184f709fa 0x2fc42d4876f075a) (w 0x1e3453987490eea 0x1dc439180d90212 0x1cf40118283050a 0x1cec69586ef039e)) (q (w 0x174423187dd08b2 0x91474f83f9130e 0x11c213892507f6 0x3a4413f89810326) (w 0x191442989a303c2 0xbb432881510c9e 0x29d20c9c64b0016 0x141457c850b0ab2)))))) (q (q (q (q (q (w 0x4043498e91163a 0x30f4024871f01da 0x25b4176865102a2 0x7860b984d90c8a) (w 0x784122c67d1d3d 0xa5c14a87dd11f2 0xfe4322885305da 0x1a1453941e184d2)) (q (w 0x19f474f827f9ce6 0xdfc4c0826905da 0x1914325800b0ae6 0x40402482448507) (w 0x23e424781731d22 0xa5c14a81e10fba 0xbb432881510506 0x15cc4c083f910a6))) (q (q (w 0x786322864b0016 0x2c7428283c91855 0x20b4748848f1322 0x12407680f10202) (w 0xa543ee88f902e6 0x214c3288151052e 0x15cc4c0896d07f2 0x784322864b0016)) (q (w 0x126176867d1d3e 0x3a7c024827f06fd 0xbb42b989810cfa 0x9a4322864b0016) (w 0xbb40ba81968093 0x81c3028ac082eb 0x391c64b8e90832f 0xa6c3ee8db902ea)))) (q (q (q (w 0xbbc53982a1053e 0x54433e8e9f032e 0x192c00582ed0ca2 0xfe432288530662) (w 0x5d61bf804904d2 0x317465b860904b9 0xd5c74f41978796 0x249442c867d0bee)) (q (w 0x5cc7488101032e 0x1f746dc88f9192e 0xa5c148828b052a 0x19440a8804902ea) (w 0x214c325800b05da 0x17da024c3f90c8a 0xbcc525417586ae 0xd5c0ba89b705ee))) (q (q (w 0x3a44080868511f2 0x3a7c1fc864510a6 0x7fc53a419785da 0x191442982ed0d06) (w 0x78433e819683c3 0xd5c2bc419787f2 0x19f474f868511f2 0x214c1768e910202)) (q (w 0x326c5c7850483c3 0x19440a88197091e 0xcc4325800b05da 0x27d4626860a832f) (w 0x135c245840f0b22 0x15cc0528c29161e 0x1dbc24785030a0a 0x19144b6865102a2))))) (q (q (q (q (w 0x65c0f0864b0016 0x65e1fc86450092 0x31e20f0c0cb100d 0x110c60f8d951aca) (w 0x360a122c01b0796 0x6c1228ac3133a 0x189461083e8848b 0x1d7c31586a514aa)) (q (w 0xd5c2ac8bd10ed2 0x19f447c8a751d3e 0x12426c86850d06 0x65c122848f0a16) (w 0x19440a8864512da 0x126325800b05da 0x23e407882351d49 0x2c043428cd114ea))) (q (q (w 0x264406283c9185a 0xfe44298049161e 0x142c442890f12d6 0x19144b68197048a) (w 0x2c176865102a2 0x3c45fe40498c96 0x30b453a80c519a2 0x112c1f2847115ea)) (q (w 0x142c1fc88530092 0x25b40cb8245091e 0xbb432881510c8a 0x562024c64b0016) (w 0xfe402486830d0a 0x12617689a30c8a 0x2cfa0cbc0cb136d 0x9160d7849301ba)))) (q (q (q (w 0x135a12ec14b0325 0x18843128591014e 0xa0e0ed8d0e84ff 0x13da14dc1911b31) (w 0x64c462429f8eaa 0xbbe0c288068543 0x38442ba8d770edd 0x19f4172895885ef)) (q (w 0x293c47c43ad8cfe 0xfdc2858ba887cb 0x140a1f4c5090a0a 0x26941fb875d18ce) (w 0xfa407681551106 0xfe63598e8687d3 0x139a207c2dd10e5 0xf1c64243c38786))) (q (q (w 0x110e2308b7a884f 0x4e2230c2471c01 0x284a09cc0411506 0xd1a238c0411a1a) (w 0x76c1308ded08c2 0x133602086ec88c3 0x10426680df1465 0x8046cf44cd90e6)) (q (w 0x76c68980410cca 0x1044478a71099a 0x133602086028403 0x28ca27bc04114e1) (w 0x13dc376820107b6 0x1046ce42018082 0x153632188e889f7 0x13dc27d820100d1))))))))) (q (q (q (q (q (q (q (q (w 0x806020888f03b6 0x7cc0fc8c891bd9 0x99453d823f054e 0x10444781db0402) (w 0x23e40f7854c83e7 0xa4468382b3054f 0x29ec132823f03e6 0x13dc44781db0402)) (q (w 0x278443941f38082 0xacc6f681db154e 0xa241478d0709ee 0x7cc020888f052e) (w 0x7ce02088f90a9a 0x1042668aa3065d 0xafc15342018cca 0x13dc0f982610dda))) (q (q (w 0x7ce020888f03b6 0x205211fcae70c49 0x212c3f3428981ee 0x9b400588650fe6) (w 0x2a136c8070e72 0x13245c142a78c7e 0x1ff43338a8d101e 0x1a0c39c84ef09e2)) (q (w 0x13dc33f880889ef 0xe3c5cd86a089ef 0x13ee2e88459050a 0xe3c4e1838b0aa9) (w 0xe2e32c866b0f6e 0x2cf41bf8d4f0cc9 0x334a2c8c26904ea 0x17d6335871d0caa)))) (q (q (q (w 0xe2c2c8838f1476 0x20042e886450fd6 0x10c2c8c7ed06ae 0x26b43f084fb0f76) (w 0x174440387ed06ae 0x261227dc80107f6 0x2d3c3128dd10992 0x3ec5e6837306de)) (q (w 0x191400587eb057a 0x2a1b7c8070c7e 0x18fc3d6847f07a6 0x145c1b18df117aa) (w 0xdcc1b787e086e7 0x1ff457c84f109f6 0x1594136880709de 0x200c34387ef0ace))) (q (q (w 0x200433f88090d06 0x2adc1bf436f89ee 0xa9c57f87e686e7 0xdbc3fb8561100e) (w 0x1fac7338590854f 0x19ac322862b0f76 0x2a543c687ad0b5e 0x10ac5c0856b0b6e)) (q (w 0x2c5ed848f07ee 0xa9c41283630c7e 0x200c2e8836f0fee 0x15842b387ef1012) (w 0x1a1c33f85650d06 0x13bc3fe8af909e2 0x9b427b8801100e 0x37b2136c8071376))))) (q (q (q (q (w 0xdec3f542a78552 0x9b44038a8d0c8a 0xe4c1c785f484db 0x14424083f086df) (w 0xe3e688800a86f7 0x1fd21e9c10d0355 0x143c43644818ca2 0x34b43f344c98a1a)) (q (w 0x13ee6cc87e689ef 0x13ec3f584f70901 0xe1c5008d5302ca 0x10c5f644818ff2) (w 0x2a212c465084a 0x1bd44ab4465992a 0xf3e1e7800a89ef 0x13ee3ee80511249))) (q (q (w 0x255448b8993197d 0xdfc36e89530fa6 0x16460208a248acf 0x9b22d7c7690a95) (w 0x17d606785b78196 0x38822fbc6290015 0xdc70845b78b6e 0x180e2c584371346)) (q (w 0x25e461488731449 0x180e05280ab0c06 0x18167178bcb0edd 0x76c304cc410edd) (w 0x181458581071c22 0x1814301876e8c0b 0x1dbc06f89a88c07 0x1dba30bc9a31342)))) (q (q (q (w 0x18240834621935e 0x180c30b81db0c42 0x18a625b8bcc8c13 0x134c31286558cea) (w 0x124c05280ab18ca 0x18247178a250ede 0x182610f86058c0a 0x36c03388731c21)) (q (w 0xa843b78ad10576 0x125408342a18296 0x182408f8a9d0922 0x19cc0d586048ce7) (w 0x1a1c15083e48ce7 0x1a840ff89588d43 0x38ba0ffc2a110a6 0x2a083c1071882))) (q (q (w 0x1a9c49c46a19a5e 0x10fc06284c70782 0x1e0c36b803902ae 0x262c2b58dbf0f0a) (w 0x185c103825f020e 0xfec3b781ff0c0a 0x11c49286731296 0xa8442986091302)) (q (w 0x189432a841683ff 0xb0424984d109ae 0x18844c282008543 0x18241508a251342) (w 0x1dbc301825f020e 0xdc44c420183fe 0x97c21b81070402 0x41e0ff876f0c06)))))) (q (q (q (q (q (w 0x2f840ffc6751799 0xb045c7862310fe 0xa8624087ee8403 0x1f8a163c2c70f7d) (w 0x5ce163818502e6 0xcda0c2c0151301 0xce2163c10106ae 0xa2c6e1441786ae)) (q (w 0x18261ab84488c0b 0x248230bc16b0fa1 0x29e400546218f62 0x1043438a748cab) (w 0x1a9e6a588528ce7 0x2a247c48f0015 0xadc00542b38566 0xae615c800a856f))) (q (q (w 0x2a31dc63b0015 0x189400546238c46 0x15ce2b9800a8c4b 0x15c235bca2d0015) (w 0x187c00545718c1a 0x187630e800a8c3f 0x2a243c4870015 0x1254005448d891a)) (q (w 0x124e249800a892b 0x2a15ec2bd0015 0xafc00542c18582 0x1b5651c800a857f) (w 0x15da377cae90015 0x2e0400545778c1a 0x1c1e555800a8e03 0x2a395cb430015)))) (q (q (q (w 0x2d2400547399706 0x1d26613800a8e77 0x2a3a7c9d10015 0x21fc0054775977e) (w 0x127e24f800a8f63 0x2a3ddc9910015 0x272c00547d19776 0x1fb662a800a8fc3)) (q (w 0x2a3f9cb4b0015 0x2ae400547f5901e 0x200657f800a8ffb 0x30c2407cc9b0015) (w 0x80c005482b8c1a 0xfd61fa800a8407 0x2a27fc60d09fd 0x3384005485997c2))) (q (q (w 0x21fe684800a90cb 0x2a447cdc90015 0x377400548939ade 0x24e65a7800a91d3) (w 0x2a4bccde50015 0x2fec005498b984a 0x264e733800a9323 0x2a4d4cc910015)) (q (w 0x126400549ad9416 0x26ee587800a8933 0x2a4e4ce490015 0x1ca400549cb9ca2) (w 0x274666a800a8e53 0x2a24bc4970015 0xebc005458d8b1a 0x27d66b6800a875f))))) (q (q (q (q (w 0x384244ec89d0015 0x183476b4a018c1a 0x211e423800a9417 0x2a509cc430015) (w 0x35dc00549e793ce 0x28d656e800a945b 0x15ba0d2c1a50015 0x2f24005456f8c1a)) (q (w 0xd6e1ad800a9473 0x2a233c4670015 0x3544005439f873e 0x1b6306806c9497) (w 0x2a527cb8f0015 0xb14005401b8036 0x299e533800a858b 0x2a245c48b0015))) (q (q (w 0x3ec0054a7197b6 0x29e66f9800a81f7 0x2a546cbb70015 0x280c0054137826e) (w 0x2a86585800a9407 0x2a095c12b0015 0x314400542fd85fa 0xde01b800a954b)) (q (w 0x2a033c0670015 0x183460546158c2a 0x1ee03d800a9557 0x2a532ca650015) (w 0x2614005484b9096 0x255e4ab800a930b 0x2a4cfc99f0015 0x230c00542238446)))) (q (q (q (w 0xf6e1ed800a9187 0x2a451c8a30015 0x183c00548f191e2 0x1b16362800a8c1f) (w 0x2a1b4c3690015 0x9fc00549c19382 0x276e4ed800a84ff 0x2a37ac6f50015)) (q (w 0x9e40054245848a 0x229e453800a84f3 0x2a4d7c9af0015 0x366c0054a7f94fe) (w 0x4ce3068132955b 0x2a306c68d0015 0x13dc005423f847e 0x2e100800a89ef))) (q (q (w 0x2962100c67711b9 0x19d4311467780ca 0x8944ac468d86ea 0x2ae60c98000844b) (w 0xd2e42c81ab0695 0x52c69881930675 0x123c54e433b8232 0x4ec17480c2953b)) (q (w 0x124c26980b10972 0x37465882c110b2 0x30e698837c8163 0xaec61f825f0699) (w 0x30c06e81630002 0x322a09dc33b04ba 0x1da20b1c11b0922 0x20842ac8269095a))))))) (q (q (q (q (q (q (w 0x2f605e814685d3 0x23cc473827d1029 0x9f623f8880828f 0x51219dc041019d) (w 0x9820a2c09f024e 0xf742ff44ad899a 0x12060c4848087bb 0x69a25cc45516ad)) (q (w 0x138459b482182e2 0x190445e44e1949a 0x2afe055862490b3 0x20dc0b786871159) (w 0x1892563c7eb0002 0x208445b4ac98552 0x42410c7eb158e 0x30e2008c8ad07da))) (q (q (w 0x2b1e41088ad07da 0x2d2568c0530165 0x11641428e3b181a 0x208445d88c10fea) (w 0x8c1bd47f59162 0x14ec45a437b934a 0x6a29dc0ed0202 0x14ec3544ad78a56)) (q (w 0x158457c84ef0292 0x268c51289a5183e 0x208445d8ac70e2e 0x22ac3438001106e) (w 0x85a29dc67f118e 0xce45c282ad036a 0x1c5c3848a95058e 0x1bc438181cf158e)))) (q (q (q (w 0x22bc42d86990ee2 0x1b6408088ad06ae 0x16c34188c10c82 0x1e3c50489b700ae) (w 0x12c00088371042 0x14ec45888c51156 0x14ac400837c836b 0x6d60da88b50096)) (q (w 0x6d44d28717158d 0x6d620086871156 0x123c21d80cf0861 0x85e6f08d5707ee) (w 0x13c445a83c10fe9 0xdec10b88bd100a 0x1c5c56b859f0046 0xfb405a808f17e6))) (q (q (w 0x23140da804b1042 0x10dc34388ad050a 0x1164000883700a2 0x2892047c6831182) (w 0x3a2205ac9a3183e 0x17441b742178ae6 0xb141a78217117e 0x19fc46288c71042)) (q (w 0x22b4142804b036a 0xdee34188c10d0e 0x15ac1fb8b31117d 0x2be41f5874116f6) (w 0x289444c8c1f0aca 0xdec445804f0f0a 0x23c4588641117a 0x22ec457885b1172))))) (q (q (q (q (w 0x231c00088371042 0x23144608687115a 0x4da027c67f0d06 0x1d04651813d1b12) (w 0x28942368899016a 0x1b9400e81d2811f 0x197434a8a851532 0x17f4520835f06c2)) (q (w 0x22bc017879706de 0x216c41082751172 0x15cc005837c816b 0x4de46085d1117e) (w 0x94405a808f13b9 0x22b400088371176 0x1f1446288c10d0e 0x231c45e8137009e))) (q (q (w 0x12c0da86830cfe 0xdbc0eb8732811f 0x231c410834f047a 0x23144608687115a) (w 0xb140da867f0d06 0x19fc34188c7026e 0x230a05ac04b036a 0x2004005834f07da)) (q (w 0x18c1be8ad7058a 0x4dc047888b016a 0x231c3438821144a 0x12c0da867f0d06) (w 0x190445e804f0f8a 0x124753404f918a 0x23e4363882c811f 0x4de29b867a816b)))) (q (q (q (w 0x23aa0dac1890541 0x1b8c49e423d8512 0x20b407b894a8513 0xdee696891286bf) (w 0x23b2200c1891419 0x100615084011b42 0x10c645d8a7910b1 0x10c429bc6f51345)) (q (w 0x231445d852d0a62 0x293c05389c88863 0xfd4053c80f08ca 0x2adc44543f59176) (w 0x1ec443804713ba 0xefc20284091162 0x18941e083e7096e 0x2ac41b84d71376))) (q (q (w 0xdf444e811b014a 0x29c428283f701da 0xf9e24788bb1042 0x2f4419b862b1591) (w 0x231c41088ab06ba 0x14ee3f981ae8a5b 0x20444cf80ed0a5a 0x123c616887718f2)) (q (w 0x1da4352850b07ea 0xf9c57788b7140e 0x208426c88b11176 0x10c412181ae8ac3) (w 0x12d41fa81290a9e 0x15841da8af315de 0x10c645d848f07ce 0xfdc5988537117d)))))) (q (q (q (q (q (w 0x14d408b88c70dde 0xfd42b584311022 0x22dc503875d152a 0x208426c88b115de) (w 0x158445d83e7076a 0x268c2b988be8863 0x23042b588c71662 0x20444f281a68a6f)) (q (w 0x1b5c1fa85370a6a 0x281c3ae8a950ed2 0x13644588aef116e 0x2bcc06287eb1042) (w 0x123c1f38561076a 0x230421888ab1176 0x2ff406188368863 0xfdc4cf80ed014a))) (q (q (w 0xed457980c50862 0x208446084550ac2 0x2bbc45b850b091e 0x10c645888bb07ce) (w 0x14cc298852d1021 0x20dc0a980c515e6 0x1b5c24780ed0002 0x22dc2ac87690d4a)) (q (w 0x136441088bb15de 0x231a296c3e70a16 0x204429a8685158e 0x3140d388211676) (w 0x270c455852d1392 0x22dc2ac87690dae 0x136441088bb15de 0x14b621883e70a16)))) (q (q (q (w 0x55c01886850021 0x272406287eb02a6 0x22bc42d88b90a02 0x1da436086d71386) (w 0x22ec57788b70ab2 0xf9c28584d91042 0x14ec2188001106e 0x1b22008c3f50a5a)) (q (w 0x27240d780c501ba 0x1da436b83f50a02 0x22ec57788b70ab2 0xf9c28584d91042) (w 0x46c41b4031808e 0x1bbc0768155035e 0xfd434f80470062 0x15643b486d7133a))) (q (q (w 0x208445d8aef116e 0x441f3850b09b2 0x15d4540837c8023 0x26ec1fa848f1772) (w 0x15cc4d140318022 0x27145e8443187ea 0x2c0445b850b1042 0x231c616881106ba)) (q (w 0xfd42ba83c910ee 0xf9c45d80110f76 0xaa401681a686bb 0x22ac1ae862b0c4a) (w 0x123c457885b1172 0x2c0445b8c2d1022 0x15d41e48877118e 0x22ec00887bb07ea))))) (q (q (q (q (w 0xdf2016c43107ce 0x26ec218802d0486 0x10f2008c0310022 0x36d2016c02313be) (w 0x6bc68740319afa 0xd766198c9c8487 0xe4209ac13512b1 0x2bc447d437d862a)) (q (w 0x2aa449c43e79266 0x25c21fac5830b12 0xd3c1ab8355026e 0x4de2c385890772) (w 0x18fc2e8838b0365 0x36a4444896d12c2 0x162c52d837f0cfe 0x21d42c385850b06))) (q (q (w 0x235c09b82ed120a 0x72c0e681c71a0e 0x24ec341896507ea 0x1a0c4b2886b14d6) (w 0x7340e38d070b06 0x38f445d41378396 0x12aa09bc1370717 0x160c32588bb14b6)) (q (w 0x7340e581c70b0a 0x10c649c838a8773 0x10f62c485831552 0x14441fd829f0e1d) (w 0x11fc4a0891b066a 0x2b344748cc10552 0x83c31f803f14ca 0x16241bf8da912c2)))) (q (q (q (w 0xd5c09b894f0b0e 0x2224683843d11ae 0x25b40e681cb038e 0x2b3214fc5831d9a) (w 0xb0e0e68a650586 0xa7c52d80491175 0x16142c18ecd12be 0xa7e33e843d11ae)) (q (w 0x23a448d85b51281 0x1bf401f803918ba 0x16540e883c104aa 0x16142c485830b2e) (w 0x71c6838137129e 0xa7c4b281cb039a 0x36a44b0820f10d6 0xdfc46b85870b06))) (q (q (w 0x296c43540398396 0x16142c182c30072 0xfe1fa80399552 0x22ec3278c2f12bd) (w 0xee4218403f807e 0xe42c48583007e 0xe4020838a8073 0xfe01488528073)) (q (w 0x307c3ad86410edd 0x4de4d084cb0152 0x2a409b81af0b35 0x2af452e4137911a) (w 0x4dc26780e4838f 0x24cc46440e58152 0x26e447c413787ce 0x73632588208397)))))))) (q (q (q (q (q (q (w 0xa7e33f8683044d 0x392161c6510001 0x396072800104ba 0x39402080a91485) (w 0x39601488c48153 0x22d4455841b118d 0xcd641b8821116e 0xefa1c5cbcd0c49)) (q (w 0xe457a43b98072 0xf9e01c8af8877f 0x27da1fac03913d9 0xe439c44318072) (w 0x3601c800c887b 0x2962255c0391859 0xe44f744cf8072 0x14b601c8aca8a03))) (q (q (w 0x330a298c0391915 0xe423b45378072 0xb6601c82d888ef 0x374a29dc0391585) (w 0xe46e2454f8072 0x159601c8af28ac3 0x2aea2c1c0391391 0xe470745858072)) (q (w 0x52601c81488b0f 0x2b82233c03908cd 0xe452545898072 0x10b601c842c8b2b) (w 0x29e22cbc0391b0d 0xe4580459b8072 0x16d601c8dce8b3f 0xe5a253c039094d)))) (q (q (q (w 0xe421943978072 0x17f601c8db48867 0x12721acc03906b1 0xe473f449d8072) (w 0x179e01c85e68cbb 0xaba33dc0391ba9 0xe440d42af8072 0x1aa601c86da8d3f)) (q (w 0x1bd2360c0390e69 0xe410646c78072 0x62e01c818a841b 0x4ca27bc03909ed) (w 0xe433b41338072 0x58e01c81628cef 0x2bba053c039014d 0xe401846c98072))) (q (q (w 0xe658883908063 0x243a36cc63f121d 0x30d436346db8c8a 0xe9451f46e38ae6) (w 0x12ec27b46f1874e 0x1d243a388e90772 0xe940c744bb8ae6 0x175c1df418f874e)) (q (w 0x13de0b787f0877f 0x32f22ebc573119d 0x60c5d346f58ae6 0x240c40b899908aa) (w 0xe8c28585290a6a 0x19ec6d14183874a 0x87c4e58d1b03fa 0xf9a0fec573042e))))) (q (q (q (q (w 0x7f405342178886 0x27844dd45298ae6 0x1b6c45786830ada 0x2c744d787148dfb) (w 0x22bc24786fd07ce 0x2a0c6e646fd8db6 0x20f447e811500ba 0x3b44bf84050e2a)) (q (w 0xf9c3648b1d14e2 0x1b6c4578891091e 0x101414e8714880b 0x101636d88af0dfa) (w 0x323237ec643121d 0x1bf447f470f86aa 0x241a202c4050dfb 0x1ce648787358c82))) (q (q (w 0x17743f04405880a 0x14144bf8715107a 0x242459889110306 0x2b6422a804111ca) (w 0x2664011875d0e7a 0xe8c1d284051206 0x1b6c45783a91216 0x1c520c1c6fd091e)) (q (w 0x241c0c18573146a 0x1b6c457890f0c82 0x142c22583be8307 0x1f844d2889a877f) (w 0xb84023871502aa 0x25fc41e8177077e 0x27c4303850b01da 0x1b6c457804111ca)))) (q (q (q (w 0x1bf424784051206 0x1c52170c18311fa 0x60c47e82e107b6 0x60e36d88af0dfa) (w 0x60e0c184bb0e71 0xf6c06f89db1925 0x1b6c45781830e2a 0xb864bf85828307)) (q (w 0x60c37e43bf81c2 0x10162f2870a8307 0x10142e68be71ba1 0x173632188fe880b) (w 0x9922eec6831205 0x144425945e58522 0x22bc3f087148e17 0x1d1e48785cd0db6))) (q (q (w 0x27d23a4c5110bb9 0xafc38a47718566 0x10f43c887711126 0x1b6c45785730ffa) (w 0x1e023a3c7470306 0xe9c1d483a50e92 0x24240c189011222 0x353c19743a98e8e)) (q (w 0x1dc610383a88e93 0x17723c0ce01111d 0x28ec38b8423031e 0x9a414587811196) (w 0x76c3328261061e 0x1b6c457804111ca 0x63e48881831202 0x39340238d7f1079)))))) (q (q (q (q (q (w 0x190c47f8037087e 0x3b427e8753000a 0xea410788cb1542 0x243c3b8818f1122) (w 0x22bc1d383a50746 0x24240c189010db6 0x63e39c867d0e8e 0x240c22a84811091)) (q (w 0x10447283a50746 0x63c48586db115e 0x37c38a428b8fe2 0x243c2e686db115e) (w 0x17764ed81ae8753 0xea42ee88a30e29 0x243c39a86db115e 0x12821d4c90f0b9a))) (q (q (w 0x23941d383a509ee 0x240436d88af0082 0x13de1d488cb0306 0x1c5415f884b160d) (w 0x13dc41e80e100ca 0x23f436d88af008e 0x27841f544f78dfa 0x173660f83cb099e)) (q (w 0x243c27b8641120e 0x1b6c45788fd0dfa 0x81c20b44f7831e 0x239433f8a7b1222) (w 0x1d5c35281010082 0x63c48589991206 0x1d4c0028e4d1122 0x232c0c189010de2)))) (q (q (q (w 0xe941d184f70752 0x105e39c86db115e 0x1d5c14289c31955 0x65427e88170f96) (w 0x28dc0b080ed0322 0x23941d383a501c2 0x232c0c7890b0082 0x22bc0c189010752)) (q (w 0x177620b883d0db6 0x3b451b828b11fd 0x266439e810909fa 0xe9c1d283a31206) (w 0x242c27b81831202 0x22bc20b883d031e 0x177437e428b8db6 0x366438a428b8516))) (q (q (w 0x13f407b88170322 0x424378883d074e 0xa2c023843f0e7a 0x24041d283a309ee) (w 0x22bc1d488cb0306 0x13b448741838db6 0x240c3f884810972 0x63c48584f70306)) (q (w 0x10447283a50746 0x60e36c86db115e 0x1b5c1ca85a302ad 0x13bc218418f9386) (w 0x6a2145c3cb183e 0x321a1d1c997023e 0x15cc1c7868307d6 0x171c12f8446874b))))) (q (q (q (q (w 0x80c3e8840d106a 0x16c41f783b5076e 0x1d3c0fb86830cfe 0xe942b98ca3071e) (w 0x72433f889283ef 0x29fc0d48221057e 0x76c2b983eb190e 0x726341838f03ee)) (q (w 0xe963d882bf0351 0x178c60f88350fa1 0xebc07a840d0d8e 0x7dc1d281c90caa) (w 0x7262b9838f0e9e 0xebc1dc83c70819 0x7de0e4857301ea 0x15cc2f981c31c25))) (q (q (w 0x15cc07a86550d06 0x98c0e18d66871f 0x110434185f31bd2 0x19541c782bf081a) (w 0xedc0e480f5075e 0x19fc2b981f70f62 0xf1c20383b883ef 0x224c24981c0871f)) (q (w 0xed421e878b079a 0x7242b9838f1766 0x2dba1c7c49f0cfe 0x35a411085870062) (w 0x1adc14f82bf0572 0x1ec45d986830882 0x127c1c783b70776 0xc60fb81c90ae6)))) (q (q (w 0xeec101c6830405 0x7dc01885c10cfe 0xae624981aa8443 0x19fc0e4843d079a) (w 0x80a1c7c22103ee 0xc42e0867f076a 0x71431e420383ee 0x29b453f81dd074b)) (q (w 0x1f441dc867f04be 0xe3c35485730796 0xc42e081c90406 0x368a018c22103ee) (w 0xf2c01887d1074a 0x80c1dc838f186a 0x15cc0e4867f0442 0x63))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,12215115830),(1,18943669410329915171187442776304508942),(2,3481935),(3,297137347494770285183347638311),(4,18943649122957368540276134029824450600),(5,124257364500594),(6,98967590600851),(7,657604714795638809),(8,986406528108871734),(9,450584),(10,309519165923712737481087778833),(12,747804643539490373091471999016),(13,995415378846400626),(16,309514329630133965006056054801),(17,3383631),(18,19647258394225192422604814),(19,986406526632845459),(20,36574175444396339576037408),(22,8377382952218088548518203918508046),(23,71946493676246668789299004826024402958),(24,1058472921126355058),(25,8486470661088258408595),(27,102816619053134),(28,8296297847301297351307029624668192),(29,986388934446801043),(30,52591188072104872689000474),(31,391223208147612954149433638942),(32,1581239),(36,16173719607),(37,1491059),(38,57124143269711187126960142),(39,123707273224246),(44,297137347494716231541116469282),(51,842273745968218226),(54,8523413677836462268531),(55,1080966727188471920),(56,12987052816778924843040),(57,128649974521913),(58,411078048925822023393198867443441444667426),(59,532377691032703401500782886926),(60,1058448728716075162),(61,70730241089731879131857010),(63,1134975280180633629),(64,972895731307700371),(67,279803768576604364068803043350),(68,1013429227600052344),(71,132503634886711),(75,52174511276858908223245567086349860904),(76,63774416067403188022100000),(77,10551893430268634284049),(78,824246153520504977),(79,8117414157133615882380),(83,8338914727845095194738),(84,14161666199),(87,116010826260627),(88,7932942212246935855218),(89,264946674421302480245042307086),(90,105563586232353),(91,708167596529302768272017711126),(92,160950341171361675045633237014),(93,1008924528259776662),(94,66497856869814173953056908),(97,118208171491382),(103,117659959279639),(108,118208171532408),(114,450644330033311207345061486624),(117,50475051297868320851886094),(119,1072111387911702669827462397966),(121,8043618172539943247899),(122,129207784546474),(125,846779546565058674),(129,16108011617),(130,34155733468823776454246414),(131,102816082419832),(132,3416411),(133,1139513522008596634),(144,66499000698567076326113426),(149,1058472920119394418),(150,23879015370789649801011222),(151,3481903),(153,8523409193480435769459),(154,1135030266030391389),(155,1135012671697158205),(156,4746593933864862576985617713332271),(157,118210050777247),(158,124807120396443),(159,3579082724898160984081),(161,5111711971772808855189187672096916),(162,544759510679549847462653173900),(163,4746593936584871744530098501935146),(164,8523373161384681005198),(166,129207784521874),(167,1085494517078286505),(168,1753174),(172,1008911880251441185),(173,34458075608697675058839570),(175,788217906391629969),(177,8523382168580378509459),(179,105563720744993),(180,864776900160266271),(185,86871082803233),(186,86745039536134485736423450),(190,1080949679992872993),(191,102266997989527),(192,927820696128970767),(193,67),(194,4746393368536256137195623459061777),(195,123158188392481),(197,1058466323519627468),(199,1072108970650359255324858507286),(201,450590),(203,86441553675610017862246425),(204,105562915151929),(206,117570471193471488694116358),(210,968375087236538482),(211,12214255646),(212,1368210),(213,1400978),(214,1466514),(215,1859730),(216,299613830707999702000601530415),(217,1271288134118283426971757827006145081196797986),(218,1008911876157349921),(219,34154552733070276633559054),(220,1080987068757049377),(221,14905419600110310195234),(222,1384594),(223,1417362),(224,1482898),(227,777497074727710497187314499610),(229,708167596012793995236951728150),(230,12214755361),(231,194621209362531),(233,10847144912192706764806),(239,12322785372643577421855),(240,65974388908055),(241,14508844018487257410486286),(242,8633913992795529773222),(247,968374537145376934),(249,127005874454574),(254,8855495628299160641650),(255,16443408573),(256,8855301948774091194429),(258,72846340961464289745772680),(262,8523364149783822516369),(265,4746544413541805826861177466486810),(266,34155069282441135797829663),(267,8670983143871089336518),(273,70729097265501268822294642),(274,1008926171352244253),(275,138554573152402),(276,4685689757393953241241532473016346),(278,842273747041968275),(279,19647258394216945615552526),(282,390660774542806199975480254115423709274138),(284,594245071879327059109264850984),(285,1414190210337841178),(286,8043645193032022056987),(287,7748497303803239137394),(288,8301958157414907936913),(289,1040449175492542610),(290,8523418197380618772594),(292,129206173704365),(293,2810212435535938036314063761064562042285187104),(295,309519165923793816569373777949),(297,1059696320886729280101571313679),(298,11142342363015744405542),(302,1302583),(310,15101255704),(316,4685796232327918672648607372558450),(318,104579868404599722252656671),(319,73753072219680453824766066),(321,8523413693231168676015),(323,106115422871725),(324,8265123215508995792923),(325,1040455223410811022),(326,43221496380180544797007894),(332,11142090152090762821673),(333,1013410532143898771),(334,986407080079843475),(335,15772426386),(336,123158187483160),(338,1753209),(339,1040432681274695731),(342,11289920813158069854226),(343,72844680538322124993282214),(344,12986944727088460570656),(345,100617462112370),(346,102816485187731),(347,102816485367922),(348,118211661357170),(350,102816619585650),(351,100617327632498),(352,102816350888050),(353,12215115863),(354,103366643654770),(355,94905288935630121780789279),(357,279806791223248854758038175773),(358,279798327561762288056119066655),(360,123615100291544634567647238),(361,114859759342597481028821024),(363,11806479192865420779552),(364,1013431426891784399),(365,128150416794022560659816468),(367,6775032974612055878588697816588302),(368,8080642278820653744242),(370,131956831871073),(372,29079742750146929419105613692732178458),(375,65975060013073),(376,23878683261842879380979743),(378,117570471175457090184601610),(379,1053968771071795320),(380,1080969475833340078),(381,128657693171867),(382,56524071293057989585592434),(383,86447051503473952019415152),(384,96768432914478),(395,15100985468),(397,86865781137438),(401,87421711769720),(402,1080982120351064176),(403,8855419042361449373723),(404,105565532872871),(405,12886417590),(406,29319845682389374684241934),(410,5111721883151140974732571075592214),(413,117660697477143),(416,123155973857376),(418,1040455772025577647),(421,103366643630194),(428,65893357062023359596052636),(429,4868350298766709493825410859974770),(430,792351447361022664150499065888),(431,981870488727281691),(434,11806479223652350337056),(435,968379483672469568),(436,869297544567799922),(437,1085494515534741673),(438,6899870500373311791134),(439,309521583996838996413585424416),(441,1053944578527313966),(442,1139535512979595432),(444,968374535937318927),(445,7932964730795164147776),(446,11806461178467179749408),(447,1425454),(448,309514329630174497402702397472),(452,1134975280180633631),(453,9298113891732022509682),(454,106692315775975039995224123),(459,8892389088408227872910),(461,100616790859927),(462,1013423729169129617),(463,1135009922716680306),(464,14508844018487257410519054),(465,8670956105778502951079),(469,1292637001266692128),(470,139103657451640),(471,1058472919582457970),(472,3416379),(473,14794739153262386675778),(476,14228750536),(478,127005875363897),(479,986406528176349298),(481,136129065463146919049809389030130734678022),(487,1032479775902164654429017956383),(488,19647258389713345988214801),(489,94018915770523),(492,38884462527692584542482336373040078880),(493,8634044614227690414194),(494,61146921975065661993044060364001869858),(497,117269494144196338226946082),(498,105563720450081),(499,123709622509772),(500,542281209391555010140188172302),(501,1080990919330308294),(502,12886392889),(504,10551893412126692392977),(505,1012669107979486760398422941730),(506,1080990919330169030),(508,11621714496409299034126),(511,20771479611373918284407259527203119136),(512,123158188490785),(513,16107069552),(514,72846451511323793389117610),(519,8523229028602338467990),(520,1080969473349263407),(522,307042076882487431396084695084),(524,131956831314032),(525,309514329630138465305336471574),(527,86322065391674),(528,1558361475654434842),(529,3383643),(530,7637875372410832822414),(531,1085494517682487497),(532,7708172398803540427430645098569757),(534,8670956116774760267930),(535,1058466873409659027),(537,42041298039091981039655947453574930446),(540,12322906976431257542726),(542,9298217486069867888754),(545,1058469621383405766),(548,2535585955985303143781221217329166),(560,69823841746828046554751146),(561,10671497271),(562,1017933926738837618),(563,8302003222002040750194),(565,63169953139549035506647062),(568,968376736504078400),(570,32342344752912628957028366),(571,123709286916241),(573,1008923428546789520),(574,72543814295617704243101838),(576,123151812403233),(577,12470512451469814947858),(579,118211795902578),(581,8634067138824910782578),(582,117112149532786),(583,120410953375858),(585,118211661160562),(586,120410684416114),(587,8338910223695174844530),(588,8338770595064497520754),(589,279805884528870633537433624608),(590,8080516178031825715357),(592,27506087995559712257204238),(594,12987034802380415344672),(595,123709890822301),(597,121510733349021),(598,70729023469517774863589542),(601,37783396411922745173442592),(604,34155733468823776722993184),(605,8892389116448727556210),(607,8523382168583599734931),(608,871610736541905742518072639502),(610,37783211944481459865616416),(612,117269494288334069109948482),(614,1053944579802718379),(615,1040449725315334286),(623,1135037413930401981),(624,240186664709775253519741476889),(625,35726755085634031725437986752489283615),(627,123314123386405014953541657),(629,968361891486392462),(637,927820696128839695),(639,121510196109427),(640,98968060395688),(656,16912629884),(657,2515266406971510306941989988876316),(660,594282251772267059997515833458),(662,1139531116342493384),(664,8523382168583801094294),(667,977399330801049742),(668,309512515282083774287235506190),(669,132505379938511),(671,7600923335263932358715),(672,123158188507169),(673,842269899086864539),(675,85771705393185),(676,534855082268526168386226962446),(677,12987016787981636993041),(678,117660630065216),(679,842273747646120104),(682,96722588789153246367678496),(683,981871590654828571),(687,103916131229846),(688,7121294495597609738408),(689,2398346975798534291481),(690,995413729243398294),(691,4868357728522676066388554661232682),(694,1080990919330029743),(695,7785363769252576936051),(696,15705333875),(697,129208120270962),(698,15705358563),(699,15436898419),(700,4427511344655111544858),(701,34155991687204313848209440),(705,986406526230118514),(706,65893098771575330949005467),(707,98967590625448),(708,8302003220902327795859),(710,1032495794575179479632694444058),(712,1753281),(714,8080642278820318175346),(715,8302021240799134081227),(717,69823546729544850863652978),(719,123709890977992),(720,100616052662429),(723,29319808829428677921341469),(724,13282196222757367775272),(727,15938495839775165251601),(730,1013431426757615773),(731,123698749366295),(732,864757655418904640),(738,581900130225930512271197724686),(741,1080990916444283026),(742,8855477605105900380302),(747,71032915284523648158122098),(748,12765583798204147130397),(749,2069018727022511956627962493747206),(751,17780452848009533727295386665674227718),(752,1139543212648317098),(754,1085463728806477966),(755,9335110971468507898056),(756,12349530258),(757,1058442131310518414),(758,7084391984306607366177),(759,1135039063399415980),(760,864791194616930334),(762,8301854575166589493271),(763,124258908258418),(764,463043377573595008880301309966),(765,1884353),(766,810744151738220686),(769,932347938948333688),(770,1085496714558021798),(771,1058466323049865370),(772,2535585955985303166299219354181646),(774,8671010163818981802098),(775,309519467786282299260091490318),(776,4612203982417885093917),(778,846779546565009522),(779,309519165923789306921090277405),(780,120960976511003),(781,824246703410593939),(782,1139545409791606890),(783,124808731189362),(784,8855364976076176875535),(785,134155586650226),(786,134154512908402),(787,1080990916444045358),(788,138554908549309),(790,111234162421339913628229664),(792,120407060603000),(793,37222278495847171376844260680000602142),(794,13724918087124272185396),(795,37782879903088132489469969),(796,15033114711),(797,134704470073458),(809,15053083658781287170102),(810,1062978720179241074),(814,98967926169768),(816,128657223237738),(817,1020099166546597742856454406176),(818,127005942538415),(820,37783211994024354503131168),(824,1860004240370647054),(825,1581152),(827,8523364149784896331926),(828,106390084321065885076414496),(829,98967590600871),(837,14351864145614343323654),(838,9334903784442890092658),(839,14499438098204019736582),(840,777458686794466667999950790679),(841,3514721),(842,14315123789751604543522),(843,279803768576604373966018437152),(844,14942159955973048975366),(845,15089733908562725388294),(846,15089887040847405711394),(847,6899915544067912818842),(848,8486470661086043594866),(849,15436824666),(850,3547451),(851,86867928883230),(853,11806208973589042167833),(854,1080987070233444441),(855,122105197422654854925770786),(856,29319845686888028321480733),(857,2580767),(858,14630928474),(859,12550824050),(860,1753203),(862,3449113),(863,3514649),(864,1085466478256726191),(865,4612208486017445355549),(866,869297544567668850),(867,1058472920589369458),(868,1013431426891849943),(869,127558852329543),(870,18777536180887004683810397234389057567),(874,1017931727581134962),(875,3547423),(878,1080987069696835665),(879,123314123386405015691821122),(880,14757935753601934344246),(881,8892389116448593272946),(882,3186983),(884,12986944724889504055321),(885,3350823),(886,12886097984),(887,986406529451376754),(889,18136064199188913963900942),(890,71032915266509249380204658),(891,11806208973589243486237),(892,8634004010904221769771),(893,8634062628076712738963),(895,3547439),(896,1135031365140103282),(898,14905509706191610757174),(899,842273746773524594),(900,3383611),(901,37783396411922195417628704),(903,19647221500734295821754394),(904,19647258394225192691089440),(905,8043627195683057156252),(909,106392334823842876836233248),(912,15033581664),(913,3187043),(914,279803768724178321057532600345),(915,1080966725443477616),(916,9003065053099081228402),(917,9334998371030180708458),(918,14942313105852063088706),(919,15052993570294320398402),(920,10552217703737335218207),(921,747675611052908593),(923,9298140900131283918875),(925,1139534964968824946),(927,12483444794),(928,1040449725382910154),(930,111225787599529898595065903),(932,8633941019891523289263),(934,10604396574),(935,1058473471284658290),(936,93469629595694),(938,3514715),(940,2398328957001978265617),(941,15436234854),(944,819754099772031030),(946,34156139337730741036646417),(947,9298239982621621100591),(949,16107323504),(950,10470178844),(951,1196152),(953,9298167939323516395550),(954,828762947421626482),(955,8855364996965891448886),(958,2974017),(959,2973999),(963,8265006121920630620221),(964,11806780964277292818463),(967,86441553765684210439553055),(969,32342381650910976496230442),(970,1589849285690908694),(972,112736502093620529255030818),(973,27808651518889292021841934),(974,37782326473739374294351901),(975,8855491084563197567006),(976,127008761258150),(977,1062978719843836079),(978,11806208973589243494429),(979,100617260548153),(980,1288112508703596558),(981,1053945129088696474),(983,896306371543924372040243961903),(984,124259109585010),(985,8043618185727237677083),(986,32340979549718945017839630),(988,118207567044691),(989,986407080079966322),(992,95662813470735),(993,8634058129426230091926),(998,240188176272882659873069162527),(999,14362476560),(1000,9003029041347177382002),(1005,106390084357094681826557981),(1008,972895729294139506),(1011,1196056),(1012,5111746643766496111482519551737903),(1014,69520134538887693346340978),(1017,986399381619105906),(1021,138553901154425),(1023,97318390079534),(1024,990912325082046578),(1026,12322933991431280402446),(1030,34156139261156903793066016),(1040,12214255649),(1041,3712121714298234006444545384112154),(1042,1277980),(1045,6863013045421294633075),(1048,932345739924988055),(1049,309514329630174494103362068497),(1056,76169411027718040785748122),(1059,1099007517198532722),(1061,8523364149785433104498),(1064,106393736979051710060412953),(1067,102258943934521),(1070,14206428078128464511811598),(1072,16913186940),(1073,13825917006),(1074,1098981675721973874),(1076,13825622094),(1078,14315123807345938333762),(1080,138552827887740),(1081,1040432131183337622),(1084,842268247806033966),(1085,8043708259925788049435),(1087,1135031363327901810),(1088,104576031409769848825667615),(1089,24181431311140196295327758),(1091,23879015370781403396653070),(1092,1135006073687965820),(1095,9298176929482153582706),(1097,1135031362992357490),(1098,96768164479022),(1099,57128644878783260614418486),(1100,13893165238),(1102,990912327095312498),(1103,1711489362825216060),(1104,34156139369260888915304480),(1105,1017931725836279922),(1106,9298212975317508284491),(1107,124259244089458),(1108,710632896440371636154793197594),(1113,138554908549300),(1127,8670987648569691291822),(1132,8486340030308973068315),(1135,296760455348787509586406979093914578059295),(1143,8855301933380122583070),(1144,8670811988390866919538),(1147,8265069173412978876431),(1158,9298140911124588765262),(1166,15436726350),(1169,8855364983772758269967),(1172,4612122915974116999197),(1173,126456119107681),(1174,131953610063959),(1175,13024266107226715193376),(1176,8634008573885262643345),(1179,986393882181984320),(1180,1099002566443196530),(1188,8855365002463449587776),(1195,990912329042026610),(1203,8276094665860160089353458796740640),(1204,7932924208287813410846),(1209,128658296979562),(1211,945838393240854617),(1212,846779546565165170),(1215,986406528176349339),(1218,8523287577596651708530),(1221,842274297670320242),(1222,8855148809891133005857),(1224,1139534962686836850),(1225,1098993770350174322),(1226,13577312604387119996975),(1227,1058448729051619482),(1228,12322934001327489499206),(1229,12416639149),(1232,1884374),(1233,1884342),(1234,3383583),(1235,2629919),(1236,8338874179505261527154),(1237,126458870415449),(1238,842274297670189170),(1239,8523220017003292156018),(1240,19647258394216945615585302),(1241,131956428636249),(1242,12885614656),(1243,10551947470165694996502),(1245,986407080079573106),(1246,15436873824),(1247,12885844032),(1248,1058472916428152946),(1249,3547457),(1251,1292568830941724704),(1254,8264979067335235330075),(1255,1080950782457413665),(1256,134150553231474),(1257,3383599),(1258,16108011632),(1259,1499282),(1260,8486484160887862321179),(1261,8523364136589078978674),(1262,7600878300365559554063),(1264,124808999657623),(1265,15436333086),(1267,8486344547653704138866),(1268,126458870571104),(1269,37783396411922745173434400),(1272,1058466873409683663),(1273,15704342615),(1276,15705358442),(1277,1053941280395296874),(1278,37783101309046414865981457),(1279,19647221536763092773609498),(1280,1884275),(1281,990912325216264306),(1282,1058448728514674830),(1283,12987016787981637378080),(1284,10551947470165694996494),(1285,13825368142),(1287,11806425149669892284448),(1288,8855419025868775497821),(1289,76170481042458755361562738),(1290,87971601735822),(1291,15436562490),(1292,16107880560),(1293,15034138720),(1294,86441775180659589822799886),(1295,13355924648406880313355),(1296,1085463728873414798),(1297,1491031),(1298,1753270),(1299,1040440377856114857),(1300,91277847339953085911261215),(1301,10551893420373096783894),(1302,1017931725567844466),(1303,1013423728900579470),(1304,66497598520821549844570252),(1305,14362869824),(1306,1017933924591100018),(1307,968374535870169230),(1308,132506922926194),(1310,138554908508345),(1313,12886401170),(1314,12550856883),(1315,10551974489564368805902),(1316,8634058125577939419334),(1318,86441406191725022686732313),(1319,124255217016946),(1320,1008923976489705526),(1321,23878056036510077672480790),(1322,3416445),(1323,36269877760486248263516184),(1326,14362820666),(1327,1139531116342124698),(1328,14362591262),(1329,12215107614),(1331,68312278770055771986509938),(1332,12282151058),(1333,8855477611151603654824),(1335,932341340804694166),(1336,990912328974811250),(1337,12886392896),(1338,15033876576),(1339,1080959577744744497),(1342,309512515282083774287235506198),(1343,8338910223695779127410),(1345,100615918420001),(1346,19647110820264355939139598),(1347,932325396946477102),(1348,15033966688),(1349,972895731307430035),(1350,972895727683526770),(1351,3481969),(1352,1135030266030686301),(1353,1135039063399211180),(1354,3383659),(1355,94905289007684416478355482),(1357,8634058125027915120782),(1358,8634062633025789968498),(1359,1080969475833340048),(1360,842273747041992818),(1361,102816753819802),(1362,846779546565034098),(1363,1080990919330046118),(1365,981904029939548275),(1366,824250001945419890),(1367,2170465435547780508135207559380998),(1368,11142315338119445266446),(1369,1008872843427455033),(1370,19647258394225192691040270),(1371,1053944579131490446),(1372,12215115806),(1375,1098993768202395762),(1376,1053944579064004651),(1378,127005942538286),(1383,3481963),(1384,264946674421302480245042307089),(1385,103915594293390),(1386,96218677321870),(1387,8302030246898272804978),(1388,3416427),(1389,309519165923712734181814820878),(1391,14020088508102268911676),(1393,1035946125889749142),(1394,1013428127551529110),(1397,13577366650333239574576),(1398,1040449725315760270),(1405,1013429223841546390),(1406,12886417581),(1409,1013431422864801934),(1411,1035928531555958934),(1412,8486326528306452881555),(1416,123617277192009961460531234),(1419,118211594494102),(1420,1292586425544015904),(1421,23878683284360327426474001),(1423,126458467917914),(1427,127007620407462),(1428,1292566082363932698),(1429,11806479192865420607517),(1430,8855419053355559501905),(1432,13356005721448725102666),(1433,13023964301730452537376),(1434,134702725243050),(1436,29319698112917294823981070),(1437,10551803340134145040406),(1438,62871522110316105037914252),(1439,1040449725517127830),(1440,12765709902292852490266),(1442,1013413832088191132),(1446,1139539913509396685),(1448,986376289995956366),(1449,111225344855148633803726895),(1450,94904624852840169098043423),(1452,124806851977367),(1453,12987070831177367224352),(1454,29319698112917294823981078),(1455,13577312604388730871887),(1458,1085494518957400233),(1459,12987052816778052313120),(1461,120960977551507),(1462,1085463728604979342),(1467,1585388571379564576),(1468,7600923328665922953231),(1469,1058460275534569670),(1474,109412398870107956041179215),(1475,10551929453568162258970),(1476,15237573604870793191453),(1478,9664618512),(1480,1058469622188753101),(1481,104576695564622343550132250),(1483,104576695564619044209549341),(1486,9298140877039728304144),(1487,1080990919330291919),(1489,8265109735504090824902),(1495,29319698112943135964528654),(1498,869297544366366874),(1502,29319845682389375690997777),(1504,70730683825120790760251596),(1505,8670987648019868377263),(1506,1059731987518848873676346228762),(1507,37783101309053012942479389),(1510,138554908508349),(1512,37783211944482009621430304),(1519,19647258430245742634549270),(1521,9298240006267967611082),(1523,1085468127255675049),(1525,15034163405),(1527,1878069771875745852),(1529,34155991687204313848217632),(1530,968374535937319069),(1531,66498742345067554189582476),(1534,29319845686869884500394006),(1537,279806791223248859707182989344),(1538,16617053865335653605904364094353457167),(1545,828762947421692051),(1546,11806353092076122865689),(1547,118761684885575),(1550,1085494518957662409),(1551,127008090284239),(1556,1040449725315375251),(1562,1085496717980852429),(1563,132501755133982),(1564,11806479192865622130720),(1565,990912328638898323),(1566,11806479192865622065184),(1567,842273746773524627),(1568,968376736504135827),(1571,109411734719749163661615131),(1573,10551785325185745502233),(1577,111225787599529900205940815),(1579,1945599024791339022),(1581,932332544577454225),(1588,1855536378965327904),(1589,1040445877025063113),(1592,123616834470152191827386402),(1593,10551929453568162258958),(1594,282280554205729115229634494482),(1595,309517351944682983435171766286),(1598,91277847339953085911261201),(1600,711654512695975969),(1604,1466519),(1606,19647258443765338347929626),(1607,29319845736439718850330655),(1614,1040432681274695830),(1615,8043708243427744768027),(1616,11745247374),(1617,1040455772025569454),(1621,11806208973588706598929),(1622,67707557569739948162424879),(1623,32644945066125572801159182),(1624,968376734960574611),(1627,1040455773166624934),(1630,8523413693780991590574),(1634,1630414672719790122),(1635,1044962121573064870),(1637,1040450275608436886),(1640,12215091228),(1643,126457663111246),(1644,126458871070816),(1645,13577312602188029493265),(1646,131956831862896),(1649,15436791990),(1650,7600896314770914394139),(1651,8855274911783164182555),(1652,12987070831177165439005),(1653,18943669410329915909079727572120764447),(1654,131956832125040),(1655,138553901629564),(1657,12322934001327489499150),(1658,7600923336362504347663),(1659,986391134678106271),(1660,96768768688274),(1663,846779546095444138),(1665,824250002012627091),(1667,864790096045736000),(1669,1085463729074913426),(1675,101716571013289),(1676,15034138713),(1679,9298212957725321977899),(1681,968376736571383955),(1682,119853277724761),(1685,12322906976431257542670),(1686,968361891486474387),(1688,118209782210706),(1689,12986944725439192760337),(1690,16174252152),(1691,13577312604388730609711),(1692,7600842272125008134288),(1694,1058470170803527855),(1699,986401578629161038),(1700,8892141388779454971934),(1702,12987016787981905813536),(1703,1053944579802652841),(1708,279803768576604378913216659487),(1710,11585361481450796834863),(1712,113811198828690),(1717,119861063303371),(1721,9298262518767942295737),(1722,1008886585242165273),(1724,1058472916629209118),(1725,129203220455454),(1728,70730536080009972552138919),(1733,9298086833846011830353),(1736,119860794867915),(1739,309519165923789313519502458912),(1740,824246703410618515),(1746,118477903405421912725274630),(1747,828762947488833683),(1749,824254949747777678),(1751,1013406134097330321),(1753,27808651491859996669722653),(1756,98967590600824),(1757,932346290217803935),(1760,981871590655615127),(1763,85771571175457),(1765,837755296960430113),(1768,124806650757288),(1773,981870489063325789),(1775,1012654900665982928595003260938),(1781,1080943082922844193),(1783,131956899332242),(1786,10604142622),(1788,1040437628540108969),(1789,8080516174183870578843),(1790,1040418382992457758),(1791,8523364137141049614495),(1792,8375664084311025746090),(1793,1080966725577695344),(1794,1008909131405549664),(1798,116562393989269),(1803,1040432130646196270),(1806,264946977058585753522872246294),(1809,15436529688),(1810,126458468417626),(1811,8633913996085943459883),(1812,1196147),(1817,15033327712),(1818,5111761502069282085085689812615227),(1820,14630674522),(1823,225322920576877649162462814222),(1824,8265123235304366096417),(1825,1630414672786972714),(1826,12483190842),(1830,12322780866295170981919),(1833,15704965226),(1834,138554908549305),(1835,11806425149670160719904),(1840,1621361843598065703),(1846,1085463728873529489),(1848,94907429095759373452927002),(1851,539769061058762446553242501160),(1854,9298212975316300472413),(1856,122408351372412926619615298),(1857,11806461196059701379097),(1859,10551803340134145040398),(1860,9298240006267967332527),(1862,1053944575439527979),(1864,14631223386),(1865,7600896314764337471503),(1866,123315045737123898500644930),(1868,981870486714064929),(1869,8855491099955487432747),(1871,16912924796),(1872,95664692748331),(1875,12483739706),(1879,16107044919),(1880,16107618416),(1881,132503030833198),(1882,5838725143),(1885,14362984526),(1887,981886981401468955),(1889,309517351501898090115840081937),(1890,15436611648),(1891,14631485530),(1893,138546787393625),(1895,927808048926826553),(1896,264943047090355745753244368913),(1898,9298239962829606887517),(1901,14362574876),(1905,264946977058585738679398121486)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2546962 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3fe02b80ff02a9 0x31e0c180c71bbd 0x1bb20e4c1d70bc9 0x5941bc41dd813a) (w 0x2524165879b0272 0x19fc47a88ed0a26 0x8f440a83fb0cfa 0x83c0a388fb09ea)) (q (w 0x190c0a884370b66 0x176a09cca7311f2 0x24400f83d7006a 0x356404381051672) (w 0x7e0c1845500ba 0xd659e82470545 0x70c1c181130379 0xed41288035038a))) (q (q (w 0x1a0c33f819b0086 0x71417c8b3c810f 0x66c341808717ee 0x10c1dd83b504a2) (w 0x29a40b78822810f 0x1d3437687e70352 0x104087811301da 0x51e4bc834f057a)) (q (w 0xd720fbc9c702a9 0x11c06289c30e66 0x281c59c8b5d0ed2 0x11540ed825103e6) (w 0x88619088088407 0x135c4bb83c10971 0x1d3465087c0847b 0x1bba12fc04710d2)))) (q (q (q (w 0x21443f142a38816 0xbe60c68bf48597 0xd762a284b10ac9 0x20ea1bccb2902a5) (w 0x5cc3f787c902da 0x256c162878682db 0x4041bc4173869e 0xe9606f84be871f)) (q (w 0x36c086809d1a71 0x255c5c883e6874f 0x2d3436343a9891e 0x332a1ebc5731376) (w 0x134a1f7c3b90d8e 0xc407a8beb0572 0x15cc39d83d707de 0x124c453843c87af))) (q (q (w 0x121c269440d8ae6 0x6aa1f7c6c707de 0x15cc1f780f5081a 0x1d0c26040f587ae) (w 0x119451681ac87df 0x193c0a88011081b 0x2bb220bc64d0c8e 0x21cc1bf44319536)) (q (w 0x10fe20189c0887b 0x7ac2ef444193aa 0x1bdc1c986ab0672 0x127e0c189c30d4a) (w 0x105e4ba8575082d 0x14b41fb88730079 0x127c3b485591daa 0x230402088f50402))))) (q (q (q (q (w 0x21f404580cb0192 0x2ac05280ed12c6 0x5ac08f88dd015a 0x46c42781151052) (w 0x146c6028432807b 0x1d742ac850b1daa 0x2d744d28451089a 0x30a4490803d02a6)) (q (w 0x2c5c1e084d9082e 0x22c4be84d709a6 0x294076896310fa 0x454414816b015a) (w 0xf60c1811b109e 0x30a4491843d1181 0x20a417f8e871896 0xf2045c84f11ba))) (q (q (w 0x3a6c2de403d8882 0x29c42b5837f07ee 0x18fc7588a2d135e 0xf9c4c38b9112fa) (w 0x2c5c01e89550b3e 0x1b3c56c80ad09a6 0x47c055811b0116 0x158a01ec11501da)) (q (w 0xde2045c8f50402 0x270474d89ff05e6 0x237442780ed0c96 0x263408f82011052) (w 0xbce08a811b11ea 0x270474d87a713fd 0x213c05580a501da 0x23d408f882911ba)))) (q (q (q (w 0xbcc46081150236 0xf440142f386fe 0x294324803d926a 0x45408d88f5131a) (w 0x94458342f385e6 0x105e05580a505ff 0x1f64205809b1241 0x11c13185eb0492)) (q (w 0x86c38b89a51d0e 0xb9c0fa867b0dee 0x23d4183830d061e 0x105c1bf409b8082) (w 0x28d42ba86250136 0x2b405580a501da 0x20a408f88dd109e 0x46c02088f5131a))) (q (q (w 0x33744ba8647022a 0x294328803c8137 0x46c08a89cf0136 0x200a01ec0411182) (w 0xbcc43988c10116 0x2ac05280ed007a 0x45404d884f023e 0x165450c403d8236)) (q (w 0xc94298408b807a 0x22c32489350922 0x22e757803d1182 0x33b466e84190b29) (w 0x7ac04b403d807a 0x270c35283930722 0xf6045803c812f 0x3d2045c1db1559)))))) (q (q (q (q (q (w 0x5f42ac409b81ba 0x6340af41159422 0x5f632588c082bf 0x3aa10dc6770831) (w 0x29dc02380eb861e 0x133c057856f1bd6 0xdfc20c8b3f041a 0x5f402088f50436)) (q (w 0x1cac72a417d8662 0xafc1ed86250b66 0x86e2498a8d0eea 0x5f42498b3f19ba) (w 0x1ab408a417d9432 0x36c496424992aa 0x5f60be80dd126a 0xbce06d808b0d41))) (q (q (w 0x76c192c56f00ed 0xe9c02382f30832 0x4344908331146e 0x59412e88c101b6) (w 0x6340c886dd12aa 0x29dc1ca410d82fa 0x1dd404589c3061e 0x33b437486490ed2)) (q (w 0x255436e810d126a 0x200c0b2818d0322 0x230402088f502fa 0x9744608d9904ba) (w 0x6364c8832e821b 0x92408a87b90bb1 0x456414894712aa 0x25f41bf8a770365)))) (q (q (q (w 0xc8432080f50116 0x21f44c389d50806 0x23d4198820105da 0x43406d88030082) (w 0x3a6c58d42498306 0x1924045803106fe 0x1f64124893519da 0x1a4c08a817d1242)) (q (w 0xcc41008bc50eaa 0x10447a817b01ee 0x36c4a388031052 0x25f20bec03d021a) (w 0x1c5c4e98ab1087e 0x11c18781d10722 0x369c681837f1612 0x6546d7861b02c2))) (q (q (w 0x1d54349811502fa 0x23d4100817b178a 0xcc4401804101b6 0x251c086882901ee) (w 0x2c2086ceb1007a 0x237408c8a190806 0x269c63940b1821a 0x35cc312410d86fa)) (q (w 0xafc24987e1034a 0x3abc4608a190cfe 0x58633f8988822b 0x2aba08ac4030229) (w 0x60c34c417d8306 0x9260c1869a8403 0xeca179c1830a45 0x60c39643b38306))))) (q (q (q (q (w 0x10660c1886c882f 0x1a2a219c1830e5d 0x60c347443f8306 0xb460c182d08883) (w 0x3a020d9c1830365 0x60c0d8449f8306 0x12c60c18e948363 0xbd21ffc18307fd)) (q (w 0x60c0ce42f58306 0x10560c18414833b 0x139a017c183005d 0x60c36f44bf8306) (w 0x139e0c189668983 0x132211ac1830469 0x60c1e144c98306 0x51e0a38aa08307))) (q (q (w 0x10447a8321130d 0x18541d58a2a8787 0x3b433843ab818a 0xeac1c880670e2e) (w 0x13f60208eb089ef 0x1d7407381310ab1 0x312c36889a50d7a 0x5dc18980cb0ac6)) (q (w 0x146e01e876a8263 0x213a291c1150ed5 0x25f44918a111dc6 0xdfc07687271c06) (w 0x2754037806701ea 0x146c4a389211d62 0x13f429181b912aa 0x10dc01b8eb08373)))) (q (q (q (w 0x13da0dcc1b90a37 0x248c1a7816f0786 0x18541bf8803109e 0x2484758806f01c2) (w 0x13f447a81b90a36 0x3ce0a580f280df 0x276a047c2ed011d 0x52c54141b981be)) (q (w 0x77602081dc8787 0x138227bc14b0be9 0x2aac59f44e182e2 0x3c41e844fd983e) (w 0x3b6c53087cf14ba 0xe4c199825687a3 0x17c431988528667 0x6bc217814c8a37))) (q (q (w 0x123c282414d96d6 0x128623f84a0885f 0x148e2fc80ed03ed 0x14b602083ab11f5) (w 0x218423a807b1299 0x1c1c033813d105e 0x25ec2b989830a5a 0xc3c447898f0c82)) (q (w 0x238c01b805d057a 0x8b6116852088eb 0x3140e8885d040e 0x17423a89ad1316) (w 0x148a23ac8e3006e 0x1a0c3b3898f0442 0x23ec15e847512b6 0x238c01b805d0082))))))) (q (q (q (q (q (q (w 0x1041c488fa8443 0x263c2b987fa8713 0x31046984475911e 0xb8c444886103ea) (w 0xe6c43945238446 0x2bf4291452d88c2 0x15d415e80410a5a 0x7bc4304523911e)) (q (w 0x15d415e846103b6 0x1c1c1d580368a5b 0x88c171888903ea 0x21544cd852d06fe) (w 0xc3c02088fb0a46 0x238c23a88e3111e 0xcc4110837e8447 0xaf430a83068443))) (q (q (w 0xc1c17e822c8757 0xcc41118221057a 0x88e19882228443 0x215411187750a41) (w 0xe6c03342218442 0xe2442a82bd069a 0x1fc41742238442 0xe2442a8223021e)) (q (w 0x1fe02088fb0442 0x8862d484170ef1 0x18042ff81f10ba6 0x7ac1158c748447) (w 0x36c10d86a0845b 0xcc61fe8a1e85fb 0xc9c1a7863f1549 0x1c7c0a98c1501da)))) (q (q (q (w 0x5c435d86bf134a 0xe2602088f509ea 0xc9c31f806f1431 0x8e21fec4f5109e) (w 0x8cc0f6850f0a1a 0x1c5c3ae83950ab2 0x2f7c1ef89a505aa 0x39c1fe8b5d02a6)) (q (w 0x213c0b8838901d2 0x3a602088f509da 0xfa20f6c40b0299 0x2fac0c5423388aa) (w 0x3740b1418b983e 0x816102837e82c7 0x281c16783e100b1 0x1c5c3ae8393072a))) (q (q (w 0x8e62078c9c80b3 0x19ba026c0c50099 0x2c440dd822f046e 0x29544d2871705a6) (w 0x2b1211bc1570d9e 0x40446442d38d5e 0x11046d242d591d6 0x3fc50489b700b6)) (q (w 0xf7e020804a8713 0x10441081710325 0xb9c16e862482e3 0x104009882085bb) (w 0x9b43fc401382e2 0xb9e696872082e3 0x362009c0131511 0x191441043fd8c7e))))) (q (q (q (q (w 0x4e3438012881f 0x224a23ac493157d 0x135a291c1af035a 0x1f4a296c4d51556) (w 0x13fc0ae4531973a 0x1f240bc881489ff 0x4c2a041799b8e 0x10c51882408a8b)) (q (w 0x159606082408ac7 0x19722d1c01302d9 0x7e6132826703f2 0x1bb43a6816f04d9) (w 0x59a132c5450026 0x14ac61d42678026 0x1514132849104ce 0x16c6295850484cb))) (q (q (w 0x16c4412817b06cd 0x4c0b2815d04da 0x1db40bd826c86cf 0x4c1b38111126e) (w 0x732088c165004e 0x736088848f12fe 0x1bb40b280270a8d 0xd9e0b280270026)) (q (w 0x14ac060867f0285 0x12140e683670382 0x59401380130222 0x1c840da86ec8183) (w 0x3040b280270026 0x164c2fb402784ca 0x4e447940c19a06 0x6d600984008223)))) (q (q (q (w 0x7360da816505cd 0x4c0b2848106f5 0xaa0e6c1cd036a 0xae041808503f6) (w 0x20e009817904d9 0x3e0b28d2d001d 0x59469680130dd9 0x214007826c810b)) (q (w 0x134a007c1cd0106 0x15a400d83fd09fe 0x39b41bf408382ca 0x6bc31f89a8810b) (w 0x37407080d90996 0x23240958e3481b3 0x5ec05680ab0d42 0x2bec0438825024a))) (q (q (w 0x6c341867f07ce 0x36bc1bf826d0026 0x26fa041c08301b2 0x4c696882502f6) (w 0x9b40418e2902ca 0xf9c215802a8107 0x2c0a015c16509e2 0x15a450a829f05f6)) (q (w 0x20c030839d0056 0x118c410402b82ca 0x20e0b284eb1a62 0x27ea043c0dd1515) (w 0x9d45498adb0b92 0x6fc0de85210ed6 0x6bc0d5873f0382 0x17c1bf80870dda)))))) (q (q (q (q (q (w 0x11dc33f8083008e 0xf9c23c844b0026 0xac23684731b22 0x3e00781cd004e) (w 0x204521402b84ce 0x11cc009847707ce 0x29431d81428103 0x32240d78625017e)) (q (w 0x19fc24384d3114e 0x59400d847707ce 0xac23980270026 0x5b404088210c96) (w 0x4c2a0800f0026 0x3c2a2402b801e 0x204236816c8103 0xae00780130056))) (q (q (w 0x2b941e280a909a1 0x20e031837e8103 0xd40e281c30705 0x10c212814500c6) (w 0x129a01ac3b50a7a 0xd41f385690102 0x15040b3867f0d06 0x9c00981650b46)) (q (w 0x3832043c02b001e 0x124c09381410ac6 0x13bc1f387010086 0x15d4500801b0ad2) (w 0x594015867f004e 0x21c2a0816d02ce 0x2742054c013001e 0x89c350809f179a)))) (q (q (q (w 0x15a427783e70086 0x19fc04380270036 0x59c34181650056 0x4c007854102da) (w 0x59a043ca010152 0x5942b4801b0266 0xac00780270026 0xdfa04fc087183e)) (q (w 0x9342f740a9852e 0x18fc0188413086a 0x10c3418035028a 0x27c1f383e50b6a) (w 0x15040b3816d0cfe 0x9c007802b010e 0x124a007c01302ca 0x103a013c4d30c7e))) (q (q (w 0x4c1f2802701be 0x1d340b786ec804f 0x28c31f86248057 0x90405082b51166) (w 0x3c089802707ce 0xf94136867f0056 0x4c0b6854502ce 0xae0d78dee804f)) (q (w 0x59400780271962 0x32c4061864f0eb6 0x1a0c013800f02ca 0xdea01ac1b5001f) (w 0xd415082e70312 0x5940098027001e 0x4e0e08522801f 0x9e26a853709ad))))) (q (q (q (q (w 0xa6201ac0411ca5 0xa1c1bf404383d6 0x27e10c837e810f 0x105a050c3530725) (w 0x156415882d30952 0x1d74355839501ce 0x2d6a051c7170d76 0x1a7427340ab9666)) (q (w 0x9bc38b875d0d56 0x293411789a504d6 0x2fe1ab80cd00ba 0xdfa061c1fd06fd) (w 0x273449e40cd9a7a 0x1b60368a6a81b3 0x3760d181a104b5 0x2eba073c1f91939))) (q (q (w 0x25a092c4c3098e 0x8a41bf412784d6 0x76c11c80e68257 0x11c5b684fa81cf) (w 0x19f4304898e8267 0x10dc0ed81330283 0xdfc02e81408267 0x25640ac88e10266)) (q (w 0x18fc4df804b1296 0x11c07341338296 0x21fa0a1c0c50283 0x5162b980f502fe) (w 0x18dc3e382970959 0x76c332814511b6 0x4043d9873714ba 0x2db20b6c08f01b2)))) (q (q (q (w 0x236c3e38ee3008e 0x19942888145027e 0x297475388e303b6 0x5141e6413f91a6) (w 0x76c33283450f42 0x1c2c53a416f8ae6 0x29cc4628e9f06ae 0x7dc13484ac82f7)) (q (w 0x14c470e417f861e 0x39c5b680c50fae 0x5bc0bf804700a2 0x5ec0ed81f30cca) (w 0x94433e816d027e 0x1460478133086e 0x40439b88df11c1 0x36621b80d905aa))) (q (q (w 0x232447088df11c5 0x183c4c7413f91a6 0xc84051416d91f2 0x183c4b78ecb1012) (w 0x2d6a051c75d16ce 0x28c3f788fb09da 0x54407a8145018a 0x28e3ae816d0c86)) (q (w 0x14e40a2c32102e1 0x23b450d895912b6 0x10dc09f817b0146 0x2e4c46d40a380ba) (w 0x39f44f5413f91a6 0x33ac4a988f31302 0x374051824b027e 0x1b4c4d28109025e)))))))) (q (q (q (q (q (q (q (w 0x19f406c81550d9e 0x23c028837f00ba 0x4cc21b858b0296 0x6b2028c14b0a82) (w 0x36643980a3857e 0x16e02d8157018a 0x10fc19b809317bd 0x73c198805b05a2)) (q (w 0x2d9c20c84b10e46 0x26943848a950d26 0x25141c887170e3e 0x162c332816f061e) (w 0x252c49f886f086e 0x147428c88d106ae 0x1c5c741405b929a 0x31405b87f7134a))) (q (q (w 0x740ce8338827f 0x274c38480b71562 0x39dc1b28717134a 0x25c3b48b670832) (w 0x83c55a826f04d6 0x17409f80f5128a 0x146428e805b06fe 0x19f44a683570966)) (q (w 0x10dc763808f1d22 0x252c468893f10de 0x14449e8e4111d6 0x1ae200ec14b0266) (w 0x3141144051801e 0x76341801c80b7 0x29f4163830f054d 0x16c4db86cf0762)))) (q (q (q (w 0x54205bc10106ae 0x35e06280d701ea 0x19f4130816f0999 0x4ce14b81db0cca) (w 0x1ae209fc01d1415 0x1a4c1294171996e 0x13641bf844916b6 0x307c08080b706ae)) (q (w 0x26fc4ac88e1131e 0x4fc0bdc63f0d72 0x4fe02586830cfa 0x13644ac81e116b9) (w 0x6260d48cb682ff 0x12ca0ceceb5071d 0x245a0dac927121a 0xd5c49281b50d06))) (q (q (w 0x7446688e7124e 0x16ac3a741cd8cfa 0xafc3d883b9078e 0x73e2b98c351472) (w 0x7340fcc84b0e7d 0xd120fdca5d027e 0x12845d141fd835e 0xed41dd83f7008e)) (q (w 0xf2c5e08741088e 0x2d7465683d88433 0x14ec2438b3f018a 0x52c10c844b08de) (w 0x8be60f84d90202 0x23ec3e4883311d9 0x1a0c10c822f08de 0x212c26c81fd06fe))))) (q (q (q (q (w 0x7340e78c1f0796 0x8be0fd813f0cfa 0x9440f980b710c1 0x21841ab819c8483) (w 0xdfc4f989b5041e 0x7ec11781510482 0x4fc33e81cd039e 0x307c5f58bc0833b)) (q (w 0x2d7453e895a83f7 0x121c1f68b3f018a 0x13640fd844b0a76 0x1a0c0808c1f0dc6) (w 0x19f409f8ea714e6 0x289209fc19d039a 0x7f209fc13f033a 0x1ad20cec3cb1096))) (q (q (w 0x38e40e6cec71096 0x3a4409f801d122a 0x3c50d401d827e 0x26d400e81770d06) (w 0x7600e800f02a2 0xc9209fc9e101cd 0x15b409f804713c2 0x5de22a86b903b6)) (q (w 0x8c402c41fd8806 0x2a3c097860104ae 0x221422a82750d9a 0x18fc20186d3134a) (w 0x7f41bf805d0f1e 0x7f67198a0b0b16 0x8be05b863f131d 0x7472281fd1c71)))) (q (q (q (w 0x269c2aa41fd8096 0x263c1bf83570f1e 0x18fc4c3867f045e 0x7f400e8e451416) (w 0x2ce20fece390096 0x1f7423e845f008e 0x4fa117c4d912b2 0x143420a413f80c6)) (q (w 0x1da43cb855907ba 0x9d459c802f08ba 0x9064f084ce8463 0x1c5c11883510aa9) (w 0x38fc0fb89a50412 0x9d412080471412 0x16cc117813f06fe 0x5ec26c85710cce))) (q (q (w 0x307c1e58b9f0202 0x25ac442894b12b2 0x162c31f86b90806 0x4fe72281fd003a) (w 0x11c4d2873101cd 0x4041ca81f70e2e 0x224221857082f7 0x1ae460f83cb173e)) (q (w 0x7409f82098c7e 0xf2c10b413f83fa 0x4fc02541fd983e 0x1d2209fc9bf00a2) (w 0xdfc10bcc9d0472 0xf5c4be8ceb0463 0x3a405580c51312 0x52c4d988030642)))))) (q (q (q (q (q (w 0x251c46e813f0b16 0x191450c8eb112aa 0x74490801d130e 0xdfc05b81608157) (w 0x162c758864519d6 0x2ac018897d130e 0x7449088dd128e 0x63c3b440ab827e)) (q (w 0x58642b871b01d3 0x2a9c30f83fb0479 0x3d464e887311b6 0x58211ec1db11c2) (w 0xdfc0ed823d018a 0x234c52e84550052 0x18020b0c8cd11c2 0x194a02cc45500b2))) (q (q (w 0xd4402c8c710982 0x2a3c38b855506a6 0x2d7436989a50a1e 0xbb42c589b717fa) (w 0xdfa11ec4550202 0xfec67588830282 0x50608082ed0b16 0x174120c0e706fd)) (q (w 0x3d40a88125008e 0x8f406281411302 0x2214492895908aa 0x16cc266414192d6) (w 0x76c332841504c2 0xdfc134827b16be 0x106c331850d0cb6 0x35345038b670052)))) (q (q (q (w 0x1d743698a8f08aa 0x1c8211ec9b7134a 0x190c0a8823d0372 0xdfa11ec1610282) (w 0x115401480d981b2 0x254c67580d88497 0x8f406280f50496 0x190c0a882ed0b16)) (q (w 0x21ca06cc1610282 0x15b40dc89e1035a 0x6ec2868416847b 0x117432f831f0ab2) (w 0xdfc0148a0f08b6 0x15541a98351047a 0x219c48c87170eba 0xab410087028377))) (q (q (w 0x1545aa81b10126 0x247c073837f04ea 0x11c00b80c501ea 0x26943848a09136e) (w 0x36443389170376 0x5840a0864302a2 0x124c3b740d985da 0x10e20a0c57314ce)) (q (w 0x5044c08881182e 0x1b4c26c8109000a 0x29d44db8b5d0d9e 0x5067538101144a) (w 0x1d7421c83d5140d 0x22043a98423000a 0x924264874b0906 0x220c286805705ea))))) (q (q (q (q (w 0x3444c083fb0f9a 0x23140a080d701aa 0x1154511896b110a 0x3a9c080886314ea) (w 0x2f7c1f9843280af 0x143c32f84e90cc6 0x2ff45ae89a50a1a 0x56a068c101136e)) (q (w 0x22045038b67012a 0x1b3c4d281090eba 0xd4400282da812b 0x24c0468c711332) (w 0x2fcc1c484330782 0x197c27684e909aa 0x191426c865b0cae 0x143c28680d1018a))) (q (q (w 0x135a046c4550f9a 0x1d741e0842304fa 0x2540468a070972 0x22fc1fd87cd0a1e) (w 0x216c06880c501ea 0x115402b86451172 0x218c5128a231d4e 0x15b202bc0d914ea)) (q (w 0x3a4503408d8ae6 0x252c3fb8d250642 0x187c03b409583b6 0x32744398047154e) (w 0x76c04a80c501ce 0x3a44596802906fe 0x24544a5893d1d8e 0x2341bf405780ae)))) (q (q (q (w 0x4fc00e805680ef 0x158c2b240578156 0x15a40dc84ef07ce 0x25607680f30336) (w 0x2b64598856b0ad9 0x1f1c04a81530d9e 0x236c1fd844b08b2 0x34633f88e30062)) (q (w 0x10ec57580470e65 0x215c0c787430f2e 0x76c33f88e301a2 0xfec00d801d0156) (w 0x4fc02b803111b6 0x9d442b8a8481a3 0x52c068837f1d26 0x25421040d18156))) (q (q (w 0x11641e087c709ae 0x1d5c21d8e4d0896 0x3a4c13a802f0e86 0x344062821706fe) (w 0x297446d801b07f6 0x2ac0a588d510be 0x6e09f80570062 0x218410b80df0a41)) (q (w 0x15c01880b70cfe 0x283a04ac01b027e 0x2541bf8ceb00e6 0x2ac2c589a50e2e) (w 0xbb409f80570062 0x50c1bf40738036 0x1cc3c78a09136e 0x19fc493401b8036))))))) (q (q (q (q (q (q (w 0x83c118407386ae 0x1c244db8339018a 0x1cc2aa8717134a 0x6c466887b123e) (w 0x15c01880ab0296 0x37c35a401b827e 0x2532039c031042e 0x83c55a83570cfe)) (q (w 0x1cc1bf827500ba 0x245446889451d8e 0x15c01880ab0036 0x5d418b401b827e) (w 0x65c4034073918a 0x25608088c500e6 0x204433f8bc7118d 0xfec04a8645009e))) (q (q (w 0x394c74888631d4e 0x2ac02b80310036 0x314013401b827e 0x112c0018b5d008e) (w 0x25f40ce821906fe 0xf2c26c83eb0ae6 0xc9c50c8955183e 0x9e176858b11ba)) (q (w 0x195202bc1f914b9 0x1d41ee82070b9e 0x1554507835306a2 0x2694547812f0e2e) (w 0x9d4176858b0da6 0x3d475a8150812b 0xdfc04a81cb018a 0x25ac4428959011a)))) (q (q (q (w 0x4fc00d802700ae 0x54204ac14b003a 0x15cc04a8643173e 0x25600d813f003a) (w 0x152c0bd84dd0445 0x2a3c2c5828508be 0x14344d2875d0da6 0x24c43ee40ab991e)) (q (w 0x76c0ce81510156 0x283a055c98112d6 0xdfc560827500ea 0x15541a983510156) (w 0x1b4c4d2812f0e2e 0x22144b582ed0b16 0x11742d2849a8157 0xd4c1a884c90d2a))) (q (q (w 0x9d402a8c8d087e 0x2b042618c8f01a6 0x133c073815106fe 0x28740628047002e) (w 0x22144ac80ab0396 0x9c02b810112d6 0x52c00e813f0036 0x11c2184055812a)) (q (w 0x112c01489530006 0xf2c0ce821906fe 0x25402a864302a2 0x742c5802700ae) (w 0x9e00d82ed027e 0x674023800306fd 0x237450c897d0516 0x15601882ed0b16))))) (q (q (q (q (w 0x2a140e880c506b5 0xdfc42b81b704ea 0x307c145819d008e 0x19fc4c7405794ba) (w 0x39c560409586ae 0x2ae19c8047018a 0x26943848a09136e 0x40404a85550e2e)) (q (w 0x9d419081f6816f 0x674023837f04da 0x2dc32181510516 0xc402a80570202) (w 0x6c09f801d004e 0x9e00d813f039a 0x2ce202ac0630861 0x191402387c508be))) (q (q (w 0x2264758822f08fa 0x231202bca7509b2 0x7ec225802902fe 0x29d402b805506fe) (w 0x289460f88991d62 0xc5a02bce910202 0xa2c02383ed0a72 0x307c1f5857300ae)) (q (w 0x3a445128ea71132 0x9c00d813f003a 0x23b42dc8a068037 0x23cc4d280310eba) (w 0xbb40f98ceb0f1e 0x29cc46488eb0b16 0x23d447c813f11ce 0x11aa013c01d0036)))) (q (q (q (w 0x133c22388ed018a 0x23cc00180470516 0xf2c5cf84d90ae6 0x7cc176858b183e) (w 0xb54475813f054a 0x7400d88f91192 0xe00d8a73004e 0x3c0a8864307c9)) (q (w 0x2ada00ec14b0037 0x74001402783b6 0xdfc13a8a288007 0x15e0078a24803b) (w 0xfa4031c4910edd 0x2e344ac84fb08ae 0xc31f86b91416 0x984271898e816f))) (q (q (w 0xa5c0ed867d0cca 0x113428e855a81a3 0x35625f84e681a7 0x35e06983190d3a) (w 0x9ac4c78c39100e 0x1d74199867d04de 0x1b4c4d2812f0e2e 0x3661bf888512d6)) (q (w 0xc640e986af0049 0x60c27340e7863a 0x30e438f869301a6 0x110410086e701ce) (w 0x201c1ab80c9018e 0x3640ab867d131e 0xbb42c580fd01f2 0xdfc442896b1416)))))) (q (q (q (q (q (w 0x36631f86b901a2 0xaac073c0d714ad 0x30e419b826f04d6 0x19f44c78357187a) (w 0x26941d887170eba 0xbb406c81550d9e 0xdfc442896b1416 0x17431f86b901a2)) (q (w 0x23844ac80d106fe 0x2dc31f86b91416 0x1c5c1de8390816f 0x263c1f88357134a) (w 0x12a068c9250fba 0x1e3402c40b7816e 0x18e031850480b3 0x17406cc17706fd))) (q (q (w 0x1ae403180ed02aa 0x20b429a8059134a 0x22142c5835306aa 0x3c411d4063930e) (w 0x128c20e841505e6 0x18046a68a0707c2 0x1c7c3848a8f0d26 0x155440687170e3a)) (q (w 0x199c2d984f500c6 0x18e4c3845512d6 0x261c031827501b1 0x391405b80030c7e) (w 0x1a22031ca0b0096 0xdfa031c063016e 0x18c71940d980da 0xfdc3a18cf280c7)))) (q (q (q (w 0x3a613a85c5005e 0xc2b98a351471 0xc25d8a2500c6 0x115407440f380c6) (w 0x1744b58885130e 0xa9439d859a81d3 0xc2b98b4d0d8e 0x2341bf80e90d12)) (q (w 0x3a607980630ae6 0x16638b80a100b1 0x3a4050c0a71449 0x3a603185730006) (w 0x3d40628ab31509 0xdfc02e82751436 0x29d44aa8959011a 0x23603180e901e6))) (q (q (w 0xdfa074c0ed1919 0x322423240f382de 0x3aec07cc57301ea 0x18e031808d0006) (w 0x18c001818b0d71 0x12544e08606811b 0x102c04683af0356 0x26fc031c00300c6)) (q (w 0xc07c8a32811b 0x1dba031c08d00c6 0x1024044808d853a 0x23604680028113) (w 0xdfc38b805d0ce1 0x132c1ab82290aaa 0x141c281898f01da 0x261c04686c90cfe))))) (q (q (q (q (w 0x249447080890d06 0x22631f800300c6 0x1ae2046c1af00d9 0x18a044c04b0112) (w 0x28d411340f98d06 0x3e407ec67f0ae6 0x22407cc00300c6 0xc04485730142)) (q (w 0x167c16c8c6a8113 0x18c044840b03da 0x3e44df80638006 0x1504031c06314e6) (w 0x14403140898296 0x1a0c07e80568143 0x28400180630112 0x226318850480c7))) (q (q (w 0x1c2474380ab1675 0xd542aa8717134a 0x95a050c8e101e2 0x17413a805913a6) (w 0x23844ac89871582 0x2ae1bf8885124a 0x15c42c5806d0c7e 0x2d7a05bc0b700c6)) (q (w 0x12a07cc57d0afe 0x31459d40b7816e 0x3c428f8229046a 0x150405b413f86ae) (w 0x139427340b78296 0x5060698b670866 0x1ae205bc0b7137d 0x12c001876f074a)))) (q (q (q (w 0x32dc1d281a88287 0x2dc31f814282b7 0x13ec22b83e8816f 0xeca0a1c9250fba) (w 0x1c1424f866d094a 0x25c3b487b70dc2 0x2ad4228844d04d6 0xdfc560805d07d2)) (q (w 0x263c1ab81430266 0x162c0a8848f0cfa 0xbb44ac88e112d6 0x1acc0e34143924a) (w 0x238407883551d0e 0x34422b812482c3 0x238409987dd09f6 0x105c11b40d1924a))) (q (q (w 0x130c26d85530982 0x49405f8806824b 0x1da41f780d308a2 0x2ad4135826f012e) (w 0xd5c1bf8ac100ba 0x25ac33e898f01a2 0x249417688e1110a 0x56400180b70286)) (q (w 0x25e03189590296 0x311a044c48f0111 0x2a54283855507ee 0x1da43ae80ed1386) (w 0x22468c8a070406 0x1a242b685350ad6 0x261c05580a1105a 0xc2c58925012e))))))))) (q (q (q (q (q (q (q (q (w 0x23840a58159016e 0x226031898112b2 0x123c0ad89e1167d 0x11145678cc4812f) (w 0xf44023870d08de 0x3c41aa8161038e 0x2604470814b105a 0x20b409f8ac106fe)) (q (w 0x2ae470888512d6 0x353c24a82bf047d 0x2ac205fc665035e 0x7442de80470efe) (w 0x11a42cc83f7088e 0x3461e385ab084e 0x12ac092c8010edd 0x19f44c780ab01a2))) (q (q (w 0x15ac04b898111c2 0xc05f837f1582 0x28d43b740ab80c6 0x26bc52f8688817f) (w 0x492068c1af092a 0xffc4c7813f8a6a 0x28441680d106fe 0x22405f80ab130e)) (q (w 0x5644b580b70006 0x26044ac88e10296 0x23c462408980c6 0xd542bc40ab8112) (w 0x2314470882d01e2 0x35341c6898e81a3 0x344092850b0a6a 0x24944c0895911c2)))) (q (q (q (w 0x2dc00180ab130e 0x224031814b02b2 0x3c409888068157 0x1e22068cc1f09b2) (w 0x142c2ac87691386 0x344512412589b2 0x5d40a940d1918a 0xd5c092842f01da)) (q (w 0x2cfc062813f131e 0x23145128c1f091e 0x22405580d1105a 0x52c0ac88e112b2) (w 0x12ca044c003016e 0x204c47181370a3e 0x2ae46980890cfa 0x297427a841f1539))) (q (q (w 0x18c00180b70156 0x9e013837e8157 0x123c1f480471d26 0x115452e88cd0296) (w 0x233446980ab11ba 0x2ae00180b700c6 0x199418780b91049 0x142c0dc81208173)) (q (w 0x1d741c8865f0ab2 0xdfc51589a50e2e 0x22433e81370172 0x2dc0a5848f0156) (w 0x2e475040d18006 0x247c672853f06f2 0x2ac031814b01a2 0x1d745bb8a7081a3))))) (q (q (q (q (w 0x55444389a507ee 0x4dc114837f00ba 0x2244bb80ab0cfa 0x135c1e0858301da) (w 0xc24780d1018a 0x3b3c4ff4125816e 0x14fc114837f041e 0x3b4092891f1032)) (q (w 0x18c06880c50b06 0x2dc00180ab0112 0x353c16e832e81a3 0x1c02092c48f0cca) (w 0x4c62458801035e 0x31426c8b191455 0x14bc2998b170b36 0x19f4098850b0956))) (q (q (w 0x27ac493413f891e 0x351c2178a5f0a16 0x344092837f027e 0x123c055808900c6) (w 0x2e2068c0b70006 0xfe454b405b80b6 0x3c402d837f11ee 0x16e1ab814b103e)) (q (w 0x166406281d110b9 0x83c2d583c9162e 0x4c41bf84ab11ee 0x19f44ad805b024a) (w 0x52c24780d112a6 0x2ac05b800300c6 0x2e6099837e80b7 0x16e044805b0549)))) (q (q (q (w 0xa94068c1b9035d 0x142c11a40f18ada 0x20a467381211d0e 0x115443e8963007a) (w 0xf60a5805d07d2 0x248410782751919 0xf448f8ce50a7e 0x6bc232403d8296)) (q (w 0xf429a8801035a 0x3c41bf82a5091e 0x2dc34480630006 0xf602d80ab0112) (w 0x3c62b680d11435 0x286c06280ed0b05 0x83c13a81e30742 0xdfa092c14b11ee))) (q (q (w 0x254c4aa812501e2 0xc055805b007a 0x52c2a080b700c6 0x16e3228010807b) (w 0xc02d803d1449 0xf601e8089016e 0x21f202dc05b1449 0xa92055c1a104aa)) (q (w 0x2dc01e80f1812e 0x289201ec0890006 0x30a40d741258022 0x22401e805a8267) (w 0x205201ec003016e 0x19f409f81370de6 0x83c4768003016e 0x239c03188f31192)))))) (q (q (q (q (q (w 0xf40f9814b19ea 0x22601e88f9054a 0x26d41f4848f02a1 0xc05b80891292) (w 0x52c67a88e711da 0xa92044c03d03e6 0x23e4044813f801e 0xc05b80f1007a)) (q (w 0xf4539803d11f2 0x9d404a8ab4807b 0x1b41bf8ac100ba 0x282c4708683130e) (w 0x18c01e85710c7e 0x1a0c01e406d937e 0x25633f803c8113 0x149429386c90b35))) (q (q (w 0x1ec51e8308816f 0x4844f082bf08ea 0x122c21781310e02 0x7203dc48f016e) (w 0x14ac40089d30b96 0x2842aa882d0e2e 0x218432183571302 0x54475d8a5d1432)) (q (w 0x18c044809500f6 0x52c001806d007a 0x1ee33f807a803b 0x1b400e88f9054a) (w 0xf403180030296 0x1ed2036c051003b 0x17413a8caf0c32 0xd5c2e585d106fe)))) (q (q (q (w 0x3aec52e8a191302 0x14ac400864310c2 0x19fc341800f02a2 0xf400e806d02ce) (w 0x26d4031814b0006 0x7600e800f02a2 0x15c4001815b0d71 0x3b6a036c01d00c6)) (q (w 0x5443218a190142 0xf4031852b012b 0xc036801d012e 0x20040d740a18112) (w 0x5443218095017e 0x1b404480a1012e 0x26d40018063003a 0x1b400e809702a2))) (q (q (w 0x190c3b740638006 0x14ac400809702a2 0x7403680630786 0x12c00ec03d0006) (w 0x1cc2db815280c7 0x4405b842f01da 0xf45128ea700b6 0x29cc0018063003a)) (q (w 0x165c5384003803a 0x18e60f80b7007b 0xe00e80570005 0x280200ec5131b65) (w 0x16d4040406d8006 0xc50b4073894e 0x22608086a28103 0xc4c783ad1345))))) (q (q (q (q (w 0x19fc4958950812b 0x268c04a80030c82 0xc04a87fb0006 0x261c1198958812b) (w 0x28840d281aa812f 0x1c641bf8c39061e 0xf3c023805d09f6 0x199c341895902da)) (q (w 0x28621b83571296 0xb2413d82810011 0x1c5c1638c3d1cae 0xde436789a50762) (w 0x4041ab8a7d136e 0x22a412f81548013 0x261c00480c50d42 0xc0a582ed0142))) (q (q (w 0x2541ab896b0b66 0x10dc470894b0202 0x24c11640a180da 0xb1c19c8c39187a) (w 0x1b3c4d283b10e2e 0x1dba05bc10106ae 0x1d7c5ad84d90fc2 0x2fe4a58959079e)) (q (w 0x3c647083570d06 0x11142038589044d 0x11c05f84670243 0x2406280b702aa) (w 0x28449280f1130e 0xbb44b5806d0b66 0xd5c4a581011346 0xc04a866711c2)))) (q (q (q (w 0x27a2050c0031342 0x2c7c05fc3570e16 0x40650b868301e3 0x2406286a1053d) (w 0x16cc4ea864112ba 0x1a24320894305da 0x199c21b8a170202 0xc03680950142)) (q (w 0x55402381208287 0x2406280b708ce 0x2754320891d12ba 0x2c7c17686670b66) (w 0x50c50b810101e2 0x28404a800313b2 0x268400189a300da 0x2fbc36740098006))) (q (q (w 0xd5c53e89b70cb2 0x1d5413e87008143 0x2840628bc50daa 0x199c34189d50ba2) (w 0x286320894306ae 0x1f541bf8a871941 0x17441b7828504ea 0x24741ed868313aa)) (q (w 0x19044a180bf0142 0xd5c2ba89f905ee 0x25400180810112 0xc4d0806d0012) (w 0x2400189a28013 0x25440398ad68013 0x1dbc495864111b2 0x1ce0768595085e))))))) (q (q (q (q (q (q (w 0x2262c0857f0cd5 0x1b400180731341 0x39a039c14b0012 0x30f416481eb0456) (w 0xec438b875d066e 0x2f7c1bc86cf134a 0x22144b5835702a6 0x2840628ae28143)) (q (w 0x28624782ed086e 0x142c26c862b17a1 0xa8c4f889bb08ea 0x10342ba89e10ede) (w 0x123c1ab80a1124a 0x18ac44f83a88143 0xaa423286250aea 0x123c1d88a55066e))) (q (q (w 0x2fe21b8ae2816f 0x1b2405f803d1249 0x1b3c0a980c51376 0xd5c0508959016e) (w 0x51461c403d891e 0x24ac4a880b70e32 0x268401e83570c82 0x1b4001808100e6)) (q (w 0xc4d18009012a 0x13e43dc8b5a8013 0x1b3c4d281090eba 0x754280403d8a22) (w 0x1b6183830b0566 0x2600180091d89 0x24039c00f1341 0x37401740038006)))) (q (q (q (w 0x37c35040098dfe 0x1da436b82de805f 0x1e72040c75d0046 0x25636185170c26) (w 0x11545fe86810269 0x3ac475f81e11512 0x104047864510c6 0x1a0474f40a18d0e)) (q (w 0x1a143bb40b78a22 0x1a0402088b7066a 0x24c19e40bf8296 0x98c0a082070492) (w 0x5c14986a50eba 0x1f143ab8423008e 0x18dc5a08ee301fe 0x1a044638511007a))) (q (q (w 0x22fc67583fb06fe 0x3144628a2501ea 0x1a1c45b858b017e 0x22e43d988b1116a) (w 0x104050885b1156 0x18c454e401787be 0x115401a861719a2 0x28947588e9f0a52)) (q (w 0x1a14340804100b6 0x3a9c34380171512 0x123c04b403d8082 0x16c7538049144a) (w 0x10401e837f00ba 0x218c00b864b0d0e 0xf7c092403d8082 0x5e0208017007a))))) (q (q (q (q (w 0xcea01ec1af0311 0x124c01e40498296 0x5c0628049167e 0x2dc2ac404987be) (w 0x24e60f84d90082 0x26dc4d2875d0ce6 0x1245128011116a 0x10445583df002e)) (q (w 0x15643ca81488093 0x4cc217850b096a 0x2cfc0628c1f09b2 0x18c5448097891e) (w 0x5c0208591014e 0x1a444db40a187be 0x15436b86a506fe 0x1544049822f0ed2))) (q (q (w 0x261c74883cb183e 0x2e7c2b98e530c8a 0x23c75f86730082 0x2842c880490c8a) (w 0x104753801707be 0x7442ce86ca802f 0x12612c8cdb100a 0x268c0208057002d)) (q (w 0x69c0c980178082 0x26aa00bc0170082 0x15668c84d9183e 0x23e4708429131d) (w 0xdfa049c1d506fd 0x94403540a1843e 0x29e130837e80d7 0xdfa05bc29106fd)))) (q (q (q (w 0x76c1bf40bf852a 0x17e02f837e81e3 0xdfa032c06506fd 0xa3c1bf40ff83ae) (w 0x426569837e8203 0x1fb2090cad506fd 0x53c1bf412584a2 0x4d6650837e8267)) (q (w 0x32f20a0c2511945 0x33fc1bf414384a2 0x5266a4837e828b 0xdfa0a7ccf906fd) (w 0x342c1bf41539a2e 0x5865e1837e82b3 0xdfa0b6ca0506fd 0x36ac1bf416f94de))) (q (q (w 0x5de6dd837e82eb 0xdfa0bdc56106fd 0x36041bf417f9b5e 0x6266ff837e8307) (w 0x1ca20c5ce0106fd 0x37ec1bf418f84a2 0x66e2b6837e832f 0x233a0d2c25113cd)) (q (w 0x2f9c1bf41a984a2 0x6c64cb837e835b 0x1eaa0ddc54306fd 0xe5c1bf41c784a2) (w 0xce12880328397 0xdfa0e6c5fd06fd 0x1e8c1bf407980f2 0x75e12886fa83ab)))))) (q (q (q (q (q (w 0xdfa0edc36b06fd 0x20c41bf41e1855e 0x7b61b6837e83d7 0xdfa0fcc6c106fd) (w 0x94410941fb91e2 0x80e12882788403 0xdfa109c28306fd 0x26bc1bf421796da)) (q (w 0x87e744837e8433 0xdfa111c2510acd 0x41c1bf422988c2 0x8ae301837e820f) (w 0xdfa116c60506fd 0x35841bf422f85d2 0x4ee09d837e846b 0x1bd20f2c1e506fd))) (q (q (w 0x10141bf423784a2 0x8f61d1837e8477 0xe9a0e4c1c906fd 0x22c1bf424984a2) (w 0x57e0af837e8117 0xdfa125cdf906fd 0x9442eb42398472 0x1b6036837e84a3)) (q (w 0xdfa046c08d06fd 0x3c0a8419d833a 0x95e020800084a7 0x53204ac6110129) (w 0xaa0a6c40b17c6 0x26c101426182c6 0x2aa04dc57301ea 0xd841ee40ab8346)))) (q (q (q (w 0xc0c941a38ba2 0x9dc63e4193802e 0x5c00189e28407 0x99617289bc84c7) (w 0x99e0c982630002 0x5c0018d7b10a5 0x9de0f5824084db 0x9e613680650096)) (q (w 0x364025427b84ce 0x9ee133827b0ae2 0x9f603b80011af1 0x20dc0cec19d14c1) (w 0x5c001826704f6 0x64c00042818326 0x19401382810507 0x99c13d827d0502))) (q (q (w 0x9e0c980170006 0x69c133c0170005 0x86c11a41a78326 0x69c50082631342) (w 0x5c0018a608437 0x86c01381fd046b 0x9ec032827684f7 0x225213bc1a70436)) (q (w 0xdbc13488ef0106 0x19fc42a879f06ae 0xc4298839109e 0x7cc0788027002e) (w 0x9e13b821b034e 0x9c13dc06506e5 0x86c0d380f104ee 0x9c0078234804f))))) (q (q (q (q (w 0x2084078827704f6 0x9e0c9821b004e 0x64c00b8003106d 0xb7404981ca846b) (w 0x28e40bb80ad155a 0x19603281eb02de 0x5c20b7c2790435 0x69c078816f0ae2)) (q (w 0x1946bc416f8436 0x5c001819c80cb 0x9ec10d81a702de 0x3c400b800300ca) (w 0x69c013821b02de 0x36c15f82fe804f 0x268c013826313ae 0xf6c01e40659402))) (q (q (w 0x20dc429863f14c2 0x5c001806504da 0x3c530416f8326 0x12c11b8a2482e3) (w 0x275a0bbc065004e 0x187442387d1091a 0x15cc1288689173e 0x1942d98027002e)) (q (w 0x3bc2d787dc833b 0x384023806109b2 0x9d44ac85cd183e 0x26fc201863f0d72) (w 0x9c00b8177033a 0x15ba030c16f00ca 0x46c21686070b26 0x102c5ac89d7084e)))) (q (q (q (w 0x5bc03280270352 0x1142af80bc833b 0xd740cf8afd065e 0x14ec0ec815d16f6) (w 0x13f42b780af015a 0x38459f84af041a 0x19f400b83cb183e 0x1160ce816f00ca)) (q (w 0x1ae2057c1cf00c9 0x1840bb80af008a 0x186141816e808b 0x135c27e848909e5) (w 0x3845cf8c1d02b6 0x15c435c83cb183e 0x5bc0308065008a 0x12545098a02817b))) (q (q (w 0x29a20adc67d13ae 0x8fa0aec0e107b6 0x1dd424a8aad03b2 0x1520bbc76f057e) (w 0x1d20cec0650b16 0x270c37f8a0f0d56 0x152c3b287690baa 0xc8c62d88070f9e)) (q (w 0x3b6c13a888512d6 0x5dc763819d0b4e 0x162c0c9898704ea 0x5c47c8a5d1436) (w 0x190c4c080271d1a 0x18405e815d02a2 0x5de022806502de 0x2d6c1c081270ed1)))))))) (q (q (q (q (q (q (w 0x21847638357033a 0x3a340bb867d02b6 0x2974321896b11f2 0x2f40ae81511436) (w 0x64c00b804500c2 0xc2022c16f004e 0x2bc0ae406184a2 0x13c412283f50286)) (q (w 0x190c0a883cb183e 0x5bc03280270c7e 0x1ae403040af808a 0x114032802703fa) (w 0x2a54721844480c3 0x203438b80470896 0xd5c2e88c3d156a 0x9d433f815d10c2))) (q (q (w 0x1a0c4c089870412 0x231447c80611d1a 0x5c02280af11c2 0x5bc03280270326) (w 0x1166cc802a804f 0x1860b285a10801 0x9a057c0510061 0x5c02280b5027e)) (q (w 0x9c410816502de 0x18434180650326 0x5c0b780271042 0xb3c0d140278326) (w 0x5c001883a808b 0x211422a803e80cb 0x8ca05ac83f109e 0x7c45040bd891e)))) (q (q (q (w 0x214c06c892a803f 0x9b400188450ae2 0x115401f8235002e 0xc41f884f108a) (w 0xfe013801700ca 0x5444f180d10335 0xfc11a88530c86 0x2d441d403f84ce)) (q (w 0x9c00b803f04ce 0xf040828a0a807f 0x134c26b80b109b2 0x9042b7882b008e) (w 0x9c17280e101e2 0x19601f804b0d72 0x2c60c98001007d 0x1dba032c0651c65))) (q (q (w 0x89435840b582c6 0x2d43b78249105a 0x2c403288e1004e 0x280422a8275007e) (w 0x5c505863f137e 0x2332032c02700ca 0x323205ac0270df2 0x233464f80b50a7e)) (q (w 0x315a068c027002e 0x19435c40d981de 0x2a9a032ce330806 0x3c40458189035e) (w 0xfc03280b105ca 0x22c31341059342 0x414058c0b1007e 0xb84475410580ca))))) (q (q (q (q (w 0x80c3e481dd0272 0x16e450387690dfe 0x23e407080f511e6 0x5c46488e7115a) (w 0x392093c0270326 0x9c0c980e58eee 0x14fc0748582827f 0xa436e82f901a2)) (q (w 0x5c4668925016a 0x38407a8275004e 0xfc0828127027e 0x15ea05ac10300ca) (w 0x6412a804303d2 0x3a3402c86eb13a6 0xa447088850ca6 0x38407a80b508aa))) (q (q (w 0x64c0938275027e 0x162c0828065007e 0x2ca00cc4bd0206 0x4e40ee841116f2) (w 0x5c00c8a328053 0x239c01488c88087 0x64c00b88ad004e 0x1660138eba8053)) (q (w 0x81c107865513e5 0xb3c1a985cf00ea 0x2a3c72b80ab16a6 0x1d8c2be89c30dfe) (w 0x281c24d88570ed2 0x16422a86390d2e 0x40c2c580650326 0x10c13a801902a2)))) (q (q (q (w 0x10e4ea8019820a 0x1b7420886210165 0xfec00e882905f2 0x3d44a3897d1d36) (w 0x64c46080e1077e 0x248446e801711ea 0x1940218a19004e 0x66082803f0032)) (q (w 0x1940584043937a 0xa2438740598086 0x83c11182f9103e 0x3841df80f512a6) (w 0x16450d895504ea 0x234c00b88ed0086 0x19400c8193116e 0x1eba00cc027007e))) (q (q (w 0xfe13a8c3d0efa 0x7443848d5d0609 0x6cc3888717061e 0x10e10782751cae) (w 0x63202cc29b13ad 0xbf44eb406583ea 0x28044d180759342 0xec4eb40ab84c6)) (q (w 0x1ac5a8403b832a 0x280403a406b8322 0xdcc046860c80eb 0x5fc02f80db01c2) (w 0x2ac0788019004e 0x23ac0188110811b 0xc2058c1dd0076 0x2ce055801901fa)))))) (q (q (w 0x14c07787430875 0x9c46687c708b2 0x37c01540b584ea 0x298441b8d7b0462) (w 0x5c001819310a6 0xd7c09540e98156 0x20b413080e106aa 0x7cc31f86b911c2)) (q (w 0x6407480590156 0x190c22c818481fb 0x3aec52e87cf10c2 0x19fc53480e102a2) (w 0x23407e80770116 0x64013828303e6 0x3bc0e90156 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,12215115830),(1,12886425631),(2,3481935),(3,297137347494770285183347638311),(4,1072086299564922611997035716622),(5,124257364500594),(6,98967590600851),(7,1761313),(8,986406528108871734),(9,16912629874),(10,309519165923712737481087778833),(11,1581242),(12,131956429242400),(13,12886196257),(14,29319808766378283138105373),(15,153825576495253248389362498283154331402271),(16,309514329630133965006056054801),(17,3383631),(18,19647258394225192422604814),(19,1695930),(20,594267439774141162841117818927),(21,16108019858),(22,8377382952218088548518203918508046),(23,8486470661088258187378),(24,1058472921126355058),(25,8486470661088258187311),(26,15705055338),(27,102816619053134),(28,8296297847301297351307029624668192),(29,1013430324963827857),(30,127008023109778),(31,2535581007247460636868387824590880),(32,1581239),(33,2040673373202383876238800226931295763088818208),(34,500916415729224516758209594190558925291554),(36,61151262878699353175269125449089949710),(37,1491059),(38,57127316186261854995341326),(39,123707273224246),(40,942113),(42,123159194681433),(43,1490977),(44,123707340349597),(45,120408738046066),(47,87420906364974),(48,1008911881929482273),(49,8523409192380924551282),(50,76472896883739457244946546),(51,842273745968218226),(53,68010157955056120810831919),(54,6789226072424991047726),(55,1080982120619196528),(56,12987052816778924843040),(57,1884193),(58,15436538015),(59,1080966172733980704),(60,1058448728715903022),(61,38884604670466447118377108465377329266),(63,1135009922716500082),(64,874050957662197947152369704974),(65,113809185431598),(66,1085460979356147758),(67,106115422855214),(68,208915598712892),(69,8523220008206661992494),(71,7708172398804795224898706913255453),(73,100616656707630),(74,563013181447299101),(75,4685798709417993086737063210123295),(76,63774416067403188022100000),(77,581901641863149195329455145007),(78,824246153520504977),(79,102815948431406),(80,129205167022126),(81,12282388594),(83,96768433111086),(84,132503030603822),(85,1884346),(87,1058472921126354977),(88,314458295467004369014734126335687527981103),(89,8855495603559880081440),(90,30908262954382299585118768387334725664),(91,132503030800430),(92,596756922002532365850288996398),(93,1008924528259776662),(94,4442380051875163796432841204817934),(95,132504104607790),(96,4685756613410847563534757090451570),(97,8855495628299160141870),(99,15089589791725851959306),(102,1058470170803527726),(103,117659959279639),(104,4746623645332425652551275107442720),(105,12987070831176561827872),(106,8276094665860160089348510792810521),(107,3925101312742167678799194081404364583195639833),(108,30409132963114783496673342188215861262),(110,166029410197518),(114,4868288391182880671931786162724896),(115,263409090406047136186487045656971166531104220813475872),(116,131953878876206),(117,55918980662457585532928014),(119,1072111387911702669827462397966),(120,127005875298350),(121,623992812715057623857087004718),(122,1058472920454709362),(124,1657386792058101839),(125,846779546565058674),(127,127004935774254),(128,97318121644078),(131,102813934747694),(132,103915459821614),(133,1139513522008596634),(134,299607786041985620508739362830),(138,131956496031856),(144,93469830922286),(146,69520134538887692943245359),(150,23879015370789649801011222),(151,3481903),(152,623992510077832910569022398578),(153,1085494517078237230),(154,9799057454),(155,1135012671697158205),(156,475416127140564098874016751663),(157,118210050646062),(158,124807120396443),(160,1040455772025569327),(161,8523413693780991590447),(162,846779546095403054),(163,842273747042017394),(164,8892141388778313203742),(166,9298240006267967594703),(167,96768432947246),(168,1753174),(169,101716235460654),(172,1085462629093359662),(173,1085487919001755762),(175,716158662750642222),(176,8670987648019868377134),(177,1040451924875534483),(179,105563720744993),(180,864776900160266271),(182,1058448727910498350),(184,10603470878),(185,76170591641860600329142333),(186,824246153117810734),(188,864776900026048537),(189,7121294495597609680942),(190,264949393471234821048244518918),(191,1013397337400287278),(192,927820696128970767),(193,70730536080009972350771246),(195,123158188392481),(196,8523364137141049483310),(197,8375664084310824402990),(199,9003065053097269018671),(201,1523767),(203,8080516174183534911534),(204,105562915151929),(205,1080990919330029614),(210,8486344547652093231151),(211,1523894),(213,1400978),(214,1085468126920122414),(215,1859730),(216,1058448729051447342),(218,5111707024241493631745852722085920),(219,34154552733070276633559054),(220,1040449723704696946),(221,842269897878888494),(222,1384594),(223,1417362),(224,1482898),(227,1053945129088532527),(228,1085494515131858990),(230,810742502202130478),(233,10847144912192706764806),(234,1062978719843835950),(235,8634062628076712517679),(237,1085494515199189038),(239,12322785372643577421855),(240,72844680538322124657705006),(241,14508844018487257410486286),(242,8633913992795328397358),(246,6899793932026177134622),(247,968374537145376934),(249,127005874454574),(251,19647110820264355939172366),(252,1085466478256726062),(253,8670811988390463815726),(255,16443408573),(256,4746544397220274239885357900750874),(258,72846340961464289342849070),(265,8523413693231168675886),(266,34155069282441135797829663),(267,1085458779393343534),(268,8523220006007638736942),(271,9298240006267967332398),(272,297137347494842347175700660264),(275,138554573152402),(276,69823841746828046554710062),(277,932347938612379694),(278,1085496714423746606),(279,23595764546721376950962168625197482010),(283,71032915266509249379713071),(284,1040432131384459310),(285,72846451511323793389076526),(286,8670956105778502885422),(289,1040449175492542610),(292,7600882804521855770671),(293,1040437628204556334),(295,309519165923793816569373777949),(297,704545),(299,12953313334),(302,1302583),(303,113260302057487),(305,15436562590),(306,131956832207031),(319,73753072219680453824766066),(325,1040455223410811022),(326,43221496380180544797007894),(336,123158187483160),(347,102816485367922),(348,118211661357170),(350,102816619585650),(351,100617327632498),(352,102816350888050),(353,12215115863),(354,103366643654770),(357,12987516721075648200734),(358,279798327561762288056119066655),(363,11806479192865420779552),(370,131956831871073),(375,65975060013073),(376,23878683261842879380979743),(380,968374535870193809),(383,1035928531555762223),(384,96768432914478),(397,86865781137438),(404,105565532872871),(405,12886417590),(406,29319845682389374684241934),(416,123155973857376),(421,103366643630194),(428,65893357062023359596052636),(431,981870488727281691),(436,869297544567799922),(439,309521583996838996413585424416),(442,1139535512979595432),(446,11806461178467179749408),(453,9298113891732022509682),(461,100616790859927),(463,1135009922716680306),(469,846779546632380530),(479,986406528176349298),(489,94018915770523),(497,117269494144196338226946082),(502,12886392889),(512,123158188490785),(513,16107069552),(529,3383643),(535,990912328974418034),(542,1040432131183132718),(562,1017933926738837618),(568,968376736504078400),(573,1008923428546789520),(579,118211795902578),(583,120410953375858),(585,118211661160562),(587,8338910223695174844530),(588,8338770595064497520754),(590,8080516178031825715357),(591,14942425704640249831496),(601,37783396411922745173442592),(610,37783211944481459865616416),(623,1135037413930401981),(624,29319661219454987001913369),(635,1013409975407730711),(640,98968060395688),(653,4543735175205014138961663719899166),(662,8043748798918967836787),(672,123158188507169),(676,534855082268526168386226962446),(678,117660630065216),(679,842273747646120104),(683,981871590654828571),(695,7785363769252576936051),(696,15705333875),(697,129208120270962),(698,15705358563),(699,15436898419),(701,34155991687204313848209440),(706,65893098771575330949005467),(707,98967590625448),(710,1032495794575179479632694444058),(723,29319808829428677921341469),(724,13282196222757367775272),(752,1139543212648317098),(755,9335110971468507898056),(756,12349530258),(758,7084391984306607366177),(765,1884353),(774,8671010163818981802098),(778,846779546565009522),(785,134155586650226),(786,134154512908402),(788,138554908549309),(790,111234162421339913628229664),(794,13724918087124272185396),(816,128657223237738),(820,37783211994024354503131168),(828,106390084321065885076414496),(829,98967590600871),(838,9334903784442890092658),(841,3514721),(843,279803768576604373966018437152),(847,6899915544067912818842),(848,8486470661086043594866),(851,86867928883230),(859,12550824050),(860,1753203),(866,869297544567668850),(875,3547423),(882,3186983),(885,3350823),(886,12886097984),(899,842273746773524594),(900,3383611),(904,19647258394225192691089440),(905,8043627195683057156252),(912,15033581664),(914,279803768724178321057532600345),(930,111225787599529898595065903),(934,10604396574),(936,93469629595694),(938,3514715),(940,2398328957001978265617),(944,819754099772031030),(951,1196152),(953,9298167939323516395550),(954,828762947421626482),(969,32342381650910976496230442),(972,112736502093620529255030818),(978,11806208973589243494429),(980,1288112508703596558),(984,124259109585010),(989,986407080079966322),(993,8634058129426230091926),(999,14362476560),(1005,106390084357094681826557981),(1012,5111746643766496111482519551737903),(1017,986399381619105906),(1023,97318390079534),(1040,12214255649),(1042,1277980),(1056,76169411027718040785748122),(1072,16913186940),(1073,13825917006),(1074,1098981675721973874),(1080,138552827887740),(1084,842268247806033966),(1087,1135031363327901810),(1095,9298176929482153582706),(1097,1135031362992357490),(1098,96768164479022),(1099,57128644878783260614418486),(1102,990912327095312498),(1105,1017931725836279922),(1106,9298212975317508284491),(1113,138554908549300),(1172,4612122915974116999197),(1173,126456119107681),(1175,13024266107226715193376),(1180,1099002566443196530),(1188,8855365002463449587776),(1204,7932924208287813410846),(1209,128658296979562),(1212,846779546565165170),(1218,8523287577596651708530),(1221,842274297670320242),(1225,1098993770350174322),(1226,13577312604387119996975),(1232,1884374),(1233,1884342),(1234,3383583),(1240,19647258394216945615585302),(1247,12885844032),(1249,3547457),(1256,134150553231474),(1257,3383599),(1258,16108011632),(1259,1499282),(1262,7600878300365559554063),(1265,15436333086),(1278,37783101309046414865981457),(1280,1884275),(1285,13825368142),(1287,11806425149669892284448),(1292,16107880560),(1293,15034138720),(1298,1753270),(1299,1040440377856114857),(1301,10551893420373096783894),(1303,1013423728900579470),(1305,14362869824),(1308,132506922926194),(1310,138554908508345),(1314,12550856883),(1315,10551974489564368805902),(1316,8634058125577939419334),(1319,124255217016946),(1320,1008923976489705526),(1321,23878056036510077672480790),(1322,3416445),(1326,14362820666),(1328,14362591262),(1329,12215107614),(1332,12282151058),(1337,12886392896),(1338,15033876576),(1343,8338910223695779127410),(1346,19647110820264355939139598),(1348,15033966688),(1351,3481969),(1352,1135030266030686301),(1354,3383659),(1358,8634062633025789968498),(1359,1080969475833340048),(1360,842273747041992818),(1361,102816753819802),(1362,846779546565034098),(1372,12215115806),(1378,127005942538286),(1384,264946674421302480245042307089),(1388,3416427),(1391,14020088508102268911676),(1416,123617277192009961460531234),(1419,118211594494102),(1421,23878683284360327426474001),(1427,127007620407462),(1429,11806479192865420607517),(1434,134702725243050),(1439,1040449725517127830),(1442,1013413832088191132),(1452,124806851977367),(1453,12987070831177367224352),(1458,1085494518957400233),(1468,7600923328665922953231),(1474,109412398870107956041179215),(1475,10551929453568162258970),(1476,15237573604870793191453),(1478,9664618512),(1483,104576695564619044209549341),(1486,9298140877039728304144),(1498,869297544366366874),(1502,29319845682389375690997777),(1504,70730683825120790760251596),(1510,138554908508349),(1525,15034163405),(1537,279806791223248859707182989344),(1545,828762947421692051),(1551,127008090284239),(1556,1040449725315375251),(1563,132501755133982),(1566,11806479192865622065184),(1567,842273746773524627),(1568,968376736504135827),(1577,111225787599529900205940815),(1588,1855536378965327904),(1593,10551929453568162258958),(1595,309517351944682983435171766286),(1600,711654512695975969),(1606,19647258443765338347929626),(1621,11806208973588706598929),(1635,1044962121573064870),(1643,126457663111246),(1644,126458871070816),(1649,15436791990),(1652,12987070831177165439005),(1655,138553901629564),(1659,986391134678106271),(1667,864790096045736000),(1676,15034138713),(1679,9298212957725321977899),(1681,968376736571383955),(1685,12322906976431257542670),(1688,118209782210706),(1689,12986944725439192760337),(1690,16174252152),(1691,13577312604388730609711),(1717,119861063303371),(1722,1008886585242165273),(1725,129203220455454),(1733,9298086833846011830353),(1739,309519165923789313519502458912),(1740,824246703410618515),(1756,98967590600824),(1760,981871590655615127),(1763,85771571175457),(1765,837755296960430113),(1768,124806650757288),(1773,981870489063325789),(1786,10604142622),(1790,1040418382992457758),(1794,1008909131405549664),(1803,1040432130646196270),(1809,15436529688),(1810,126458468417626),(1811,8633913996085943459883),(1817,15033327712),(1830,12322780866295170981919),(1833,15704965226),(1840,1621361843598065703),(1848,94907429095759373452927002),(1854,9298212975316300472413),(1864,14631223386),(1868,981870486714064929),(1871,16912924796),(1880,16107618416),(1881,132503030833198),(1885,14362984526),(1889,309517351501898090115840081937),(1890,15436611648),(1891,14631485530),(1896,264943047090355745753244368913),(1901,14362574876)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2546962 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x230408a8d311431 0x64c0748077011b 0x19fc42a40778032 0x1ec6fe8843007e) (w 0x20ec41f863f1af6 0x298441b884f1072 0x64013819310a6 0x1dc00b80030156)) (q (w 0x389c07b8c8c81d3 0x4404d8355116a 0x12c51282751022 0x5c45688ab009e) (w 0xa4479409b8326 0x11641df88eb0062 0x2c432187c902a2 0x232447389bf11f2))) (q (q (w 0x3a404d8027002e 0xa600c80ab00ee 0xec17c808f1059 0x2e340c08048811f) (w 0x108c52a8a8f011e 0x1c744e987090046 0x263c61e87170e32 0x9c50582750136)) (q (w 0x19fc31f88e10d72 0x124c06084d68093 0x654047cd31057e 0xc446d83fb016a) (w 0x29741df80e111a2 0x2d604d8027119a 0xa402480b30135 0x64055807701d2)))) (q (q (q (w 0x654070808e8167 0x30633f8860811f 0x3b1c3218981007e 0xec04781511d76) (w 0x12405a809b004e 0x2ac03b80e90052 0x39c201fc0b30032 0x1c5c012870903a2)) (q (w 0xd5465580f700a6 0x14e41387d7128a 0x9d402181a10e21 0x11645684043841e) (w 0x10c1aa87bd103a 0x9d40c980d100a6 0x10c1248d308087 0x162c01383bf01c2))) (q (q (w 0x5406040438156 0x1f3c32184591302 0xfc02181511d76 0xa402480b50166) (w 0x2ac00c80270136 0x3a404680e900ee 0x23ea00ac0190326 0x239c3e488f313fa)) (q (w 0x6601380171192 0x5c00181710029 0x5400b81868053 0x10e0398014807f) (w 0x1002024c09d13ad 0x20840148049002e 0x5d2029c193002a 0x2ba03bc17f00be))))) (q (q (q (q (w 0xa402180530076 0x2360c980151042 0x239a047c0510029 0x9c00b88c90162) (w 0x376c100409b80ee 0x190c75d886106be 0x372c74c867f026e 0x1dc046808f0136)) (q (w 0x5c02480530076 0xa4129800f004e 0x64c00a88210086 0x371a01fc03f0077) (w 0xc2029c1f300b2 0x19fc00c403180d6 0x5c3f781790062 0x1f3a00cc015004e))) (q (q (w 0x23c00c864305de 0x10c01d803f00a6 0x2084129800f0052 0x286200cc193002a) (w 0x5600c8015001e 0x142c3b9848f0261 0x21541ab8a610966 0x211441d883910a6)) (q (w 0x6601380170006 0xa6013863f0171 0x18fc6bd867d0031 0xc00a868310a6) (w 0x1a9c6994019802e 0xa400a4031986e 0xa401887be8053 0x64c41b8853002a)))) (q (q (q (w 0x1a4c1318027107e 0x20ec18d87a50e3e 0xc00c880b1072 0x142c1654029802e) (w 0x3b42ab842f00f6 0x1a4c6fe820f0672 0x18fc5308d7b0e12 0xc6c3d287170e3e)) (q (w 0x202c1aa802904c6 0x64c41b88530032 0x5c001883b1072 0x5c0018171004e) (w 0x5c0f988ac8007 0x34c06a40198326 0xc61e9815e8053 0x6b201dc92b0e41))) (q (q (w 0x84c6e885090b86 0x58c08d82390ade 0x9c11689d701b6 0xfe0788003002a) (w 0x3840c48239065d 0x10e2b88b650426 0x9c00b804b007e 0xfe00a8a010006)) (q (w 0xd5428980f7045d 0x22d43f5881109da 0x3c445588b7118a 0x21402f8031042e) (w 0x6400180150326 0x2c9c05d83cc8033 0x2d942df860b08f6 0x7e40d681330b5a)))))) (q (q (q (q (q (w 0x8e421e856f001a 0x9c11689d701b6 0x10c0788003002a 0x5c01f80190096) (w 0x545008003004e 0x6600b89be801b 0x280435c81631a61 0x34d2018c0030096)) (q (w 0x23844a5882d012a 0xc401fc0150c7e 0x10e001804b0092 0x92429683c101b1) (w 0x604070827308ae 0x1ae45058b8d007e 0x3401380190c7e 0x10c001804b0062))) (q (q (w 0x14400a86831c66 0x666ba82a0801b 0x23e447687db11f5 0xfe02480028063) (w 0x52021c27315a1 0x14e001800d02b6 0xc00687750bd1 0x14e02981a680b3)) (q (w 0x2ac006808b13ad 0x23ca02fc1a70006 0x5441fd80e101ea 0x2de43218511065a) (w 0x23b447588fb0f92 0x9c00b88e711f2 0x54055800d0cfa 0x69c029803f0006)))) (q (q (q (w 0x38407a406b80be 0x286c0108a5c80ef 0x3aec4308ec70f9e 0xd5c0da407b804e) (w 0x9c4668925124e 0xfec2888bbc810b 0x234446d88e30f8e 0x1f7c6c58042811b)) (q (w 0x2e72021c94d1306 0x1f72047ce7d1da2 0x23c259894b0042 0x214046804306ae) (w 0x3b0c4a94021804e 0x234c48b895b0fa6 0x1ac03d80770042 0x19f4013803f00be))) (q (q (w 0x69c00a80ab001a 0x3b6a010c0530006 0x3b1c52e8d190b4e 0x7941a080e104d2) (w 0x3c40798a6902b2 0x19f4013808b03e6 0x10e0018015001a 0x190c479807702a1)) (q (w 0x239c47c88eb0272 0xc01380171192 0xca4306405f801a 0x15cc02c807710fe) (w 0x3433e8027002e 0x238a001c003002a 0x72006c8e10966 0x20bc4a688a51a3e))))) (q (q (q (q (w 0x252c1af8200803b 0x214006801d0966 0x10c02f80030fd2 0x14c01081371522) (w 0x9c00b81a70cfa 0x5434180150156 0x5c01f81868007 0x100400181931042)) (q (w 0x543418003002e 0x10417288ec8007 0x6bc066400d9346 0x56001840b0fe6) (w 0x7ec15e868d0d11 0xe1c4d18a0112f2 0x3600180a1001a 0x102c06685770029))) (q (q (w 0x5ac0f640158006 0xa00bc0031902 0xdc4001401d856e 0x9e10e80028043) (w 0xa01fc0a10005 0x47c00140438d6e 0x16608b800280a7 0xa02fc11d0005)) (q (w 0x464001406b821e 0x1ee089800280ef 0xa042c3470005 0xddc001408d8692) (w 0x2561a68002811f 0xa04dc09f0005 0xaec001409d8582 0x28619f8002813f)))) (q (q (q (w 0xa055c3430005 0x2cd400140af8e0e 0x2ce09280028163 0xa05ac8970005) (w 0x58400140b9828a 0x30643280028177 0xa066c16d0005 0x2a8c00140d1987e)) (q (w 0x356447800281a7 0xa06cc54f0005 0x1c4c00140db9272 0x3ce4bc800281d3) (w 0xa07bc98b0005 0x264c00140fd82f6 0x41624c80028207 0xa087c18b0005))) (q (q (w 0x65c0014111831e 0x45e44e80028227 0xa08cc8790005 0x694001411b9c0a) (w 0x47e6918002823b 0xa092c39f0005 0x17b400141278362 0x4c616280028257)) (q (w 0xa099c13d0005 0x3ec00141378376 0x4e6420800281f7 0xa09ec1c70005) (w 0x2a84001413f9882 0x5661ac8002828b 0xa03cc0790005 0x2ed4001415b893a))))))) (q (q (q (q (q (q (w 0x57e0ea800282bb 0xa0b0caa50005 0x21c001416383ae 0xde01b8002810f) (w 0xa0b5c3750005 0x1a7c001416d83c2 0x19e033800282df 0xa0b8c6150005)) (q (w 0x228c0014175930a 0x5e60fd800282ef 0xa0bdc6c50005 0x87c001417f86d2) (w 0x61653f80028303 0xa0c3c4710005 0x8a4001400b8016 0x41e08380028313))) (q (q (w 0xa0c5c22b0005 0xd2c001418d99ee 0x4ee09d8002831f 0xa061c0c30005) (w 0x29140014191847a 0x51e0a380028327 0xa0b9c1730005 0x1bc001407f80fe)) (q (w 0x6561d5800280df 0x732001c10b0005 0x4a400b410b8242 0x28c23289a08243) (w 0x344d185751402 0x4a60b585e0801b 0x1d84023831503ed 0x9a408581491a0e)))) (q (q (q (w 0x5b205fc0b7017e 0x52601f80790322 0x21409481c10709 0x14c0898eb301b2) (w 0xfc0d6815b0292 0x5bc08f41298082 0x414449413f827e 0x15d4500867d0146)) (q (w 0x364d1800d0252 0x14c01dc03b0edd 0x2462006c9a3001a 0x10c04240f981f2) (w 0x4a60998dc0820b 0xb8c51e8d6b0475 0x370405683070206 0x2ec0b586891472))) (q (q (w 0x5e40798147086e 0x280401b80a3028a 0x268c020800d007e 0x10dc017803a8293) (w 0x15d45008037030a 0x364d1800d0292 0x2682017c0830231 0x36006803b8276)) (q (w 0x28408ccbcd0c45 0x231c5cb88b08143 0x22d402788bf1022 0x53c09486a08293) (w 0x212094c0bb007e 0x54c18141198232 0x846e081590126 0x23e01f8085011e))))) (q (q (q (q (w 0x93404786830301 0x57c0c98127010a 0x10dc00a80370aee 0x5601f89a3001a) (w 0x7da047c1271345 0x9a40b48db90332 0x6fc0e081bd0dda 0x14c089874d04be)) (q (w 0xfc4d1804100b2 0x24e04780ed002a 0x3144f189b11d89 0x9a4123810f00da) (w 0x59c1a789a10252 0x2ec2bb813301e6 0xfc4d180410126 0x5604780ed002a))) (q (q (w 0x282006c67f0019 0x280405181610f62 0x3400a85751346 0x1b4500814480db) (w 0x293c092406d9346 0x15d44d1800d1402 0x462006c06d002a 0xec00640158f62)) (q (w 0xee31f8106801b 0x331c24988b304fd 0xe640c18a25183e 0x23403c868102f6) (w 0x124c512406d8016 0x1b434486750c4a 0xe2a036c00d011a 0x289460f849309de)))) (q (q (q (w 0x2340d5806d0cfe 0x1b604d800d0096 0x3a4443180b51b2d 0x191402d8eb11d3e) (w 0x60c0908895020e 0x224c4128a89006a 0x5ec0ae86870732 0x2341a780790d02)) (q (w 0x3a442898792811f 0x29d47298863153a 0x188c23f856b144a 0xc33a88250c4a) (w 0x23c04680790d12 0x81c04d806d0096 0x18d444287988007 0x19ac32283110a2a))) (q (q (w 0xe4c0a4808915be 0x270c3aa87ad0722 0x16ec3c28783152a 0x2a742e88e9107f6) (w 0x3ac474f8e5310c6 0xc33f8a2514e6 0x2341a7807914c6 0x26c036804b011e)) (q (w 0xe04a8057040e 0xe001804b0085 0x1b602d8c771169 0x1e6125839901f9) (w 0x2054476875d0fb5 0x31cc08689a511f6 0x307c31486248113 0x10c33e8a250926)))))) (q (q (q (q (q (w 0x3402581ab031e 0xae4312408f8006 0x1f4102409385d6 0xeec26f832b0c16) (w 0x6ac2498625179a 0x7242d680b700d2 0x19f434280930b0e 0x23404d8003001a)) (q (w 0x23c512803f0096 0x252001c04b0086 0xe02580030086 0x6ac03ecc291449) (w 0xdf2046c00d0006 0x1d74018807102e6 0xc65c389a50e2e 0x294445b83630989))) (q (q (w 0x1c646388b5115a 0x263c4a583630b19 0x2e1c01886cf11f2 0x23e02981aa8063) (w 0x300c74840938006 0xf0453a8e5310c6 0x2b426984d709b2 0xc03781ab014a)) (q (w 0x12c33f808d007e 0x3a42050ca250126 0x3a7c7298863049e 0x20942b58a63016b) (w 0x23c0d58131149e 0xfc00180ab00de 0x2894050804b011a 0xc0558130811b)))) (q (q (q (w 0x12dc279408f8096 0x2b40608b1709a6 0x2ac04781231b82 0x12c04686830006) (w 0x1444634408d8126 0x2360468a24811f 0x209434380171511 0x15c046401782ce)) (q (w 0x29405684d6811b 0x3403d802a8127 0x2ae03481348143 0x44c0e081bf017d) (w 0x46a05bc0ed00a6 0x140404240bb8256 0x92c0bf808700f2 0x28bc3444079801a))) (q (q (w 0x21431180210b26 0x1d44085801d0162 0xaa017c02f0106 0x1892029c00d00a6) (w 0xac08280ad0cea 0x34025808d0086 0x1f40a740838006 0x1f6006808d0006)) (q (w 0x2a7c08282471689 0xbc041868900fa 0x23403c80030142 0x2892017c00d0096) (w 0x53c52785930126 0x34025808d014e 0x2d4758407d8006 0x21431180210ad6))))) (q (q (q (q (w 0x1ffc2c2801d0162 0x298c05088250202 0x14c017808d00fa 0x3402580c30006) (w 0x19ec08480e88043 0x1f454f875101fe 0xbc010806900f2 0xc00680530142)) (q (w 0x1c2010c08d0096 0x189428d80310c56 0xd3c0a888251522 0x414614807b015a) (w 0x62c05b80430026 0x19f4341807901da 0x234025800d0042 0x224038402f8006))) (q (q (w 0x135c531862b02a2 0x20941a785930c4a 0x293c04e80a5015a 0x4dc05c8047020e) (w 0x44c0538301029e 0x8433e868300f2 0xc046804b001a 0x189405680aa8063)) (q (w 0x1a40e6801d0162 0x76c01880a91d66 0x234025800d0042 0x5a00ec02f0006) (w 0x84341801d0176 0xc046804b00f2 0x15c401d80cc8007 0x3400180f10336)))) (q (q (q (w 0xedc0ff89d0802f 0x161c0ba83cd0356 0x3dc057816101a6 0x7bc04d8037086e) (w 0x6aa00ec0f10146 0x760c4801d0432 0xc0cd80170146 0x7bc35c4017801a)) (q (w 0x26c2b88b6501b2 0xc00b80f1007e 0xec70b4021801a 0x8600680030042) (w 0x28c562801d01a9 0xc00b867d0042 0x4ec35c4003801a 0xb0c0a840178006))) (q (q (w 0x90a00ec0030276 0x5c01b808b086e 0xc09d801d01e2 0x274c0164003801a) (w 0x283c2bd87170b3a 0x13843f7400d84ea 0x5f412d40179292 0x860408678803b)) (q (w 0x34187811f0edd 0x17422a863f137e 0x38cc0018a0b0082 0xb635c84030096) (w 0x34c0ec80270cf5 0xbe183830d012a 0x12c018c041137d 0x344075811e8077)))))))) (q (q (q (q (q (q (q (w 0x174505403f81be 0x47c0e8830f036e 0x11e06f80d1022a 0xec023867f044d) (w 0x1ae4025802d0006 0x882016ca011bea 0x128c2e981f107c2 0x15742ad89950c02)) (q (w 0x11543b48797001a 0x26044b589590012 0x162c13a805d0c7e 0x12c0188a011416) (w 0x26201802d0006 0x9d40128045036d 0x1b5c3d480ee801b 0x18bc588866a804b))) (q (q (w 0x39840f480070ef6 0x3469b8453089e 0x19fc4c785d10e8a 0x1edc4c0888512d6) (w 0x174012863f0f2e 0xec505827505da 0xb4001804b0b16 0x37d42018a010012)) (q (w 0x9bc06b8038800f 0x1d74004c02904d6 0x84412d400d8e2e 0x32437580c703a6) (w 0x1b940e9801c804b 0xb5a00ec26f07c6 0x1da44e1801d0632 0x32413780250052)))) (q (q (q (w 0x26940aa8a2b0122 0x344e9805d001a 0x26fc0068806803b 0x263c4b588850082) (w 0x964d2867d0c7e 0xb3c1b081e701cd 0x941ca839304b2 0x269409787170eba)) (q (w 0x1044df82ed0da6 0x18fc4c7896b110a 0x27c53440258cfa 0x55406280ed005e) (w 0xc02e80251456 0x201a012c63f12b2 0xa62c582ed003a 0x152401184d9011d))) (q (q (w 0x8e02e83fb1c9a 0x25ac44280290005 0xa64c0898f12b2 0x94014803f0edd) (w 0x10431f86b9137e 0x17402580070cfa 0x282c00386830006 0x4f2003cdf51402)) (q (w 0xa600180258326 0x47c61480d3065d 0xf2c0c9803d144e 0x1c02580410d72) (w 0x17a2003c0511402 0x1dc4eb402d9826 0x4fc35c402f8096 0x275c0c98095004e))))) (q (q (q (q (w 0xbc0258003004a 0x5dc0714007800e 0x268c012c57301ea 0xaa013ca25000e) (w 0x1c33e85730016 0x211435386968057 0x81c0768144805f 0xbc02e82cd03ee)) (q (w 0xc13a8007006e 0x65402e804c8063 0xc4187831b023a 0x1c01b800304ea) (w 0xc62a08ec513aa 0x55406280ed00cd 0x1c01b80031456 0x1c01b800300ba))) (q (q (w 0xac33f80308073 0x239a018c0270cfa 0x289200bc8ed002e 0x231a012c007004a) (w 0x22e445b87eb0012 0x388c4ae800c8013 0x243278cef19b2 0x4bc38b875d01ba)) (q (w 0x2a1451586d3134a 0x2cac408400980ba 0x1c5a01dc8c7009e 0x65201fc8111712) (w 0x36c06a87b1179a 0x11600380a30ae6 0x11e01880271d8a 0xe1412d8207028d)))) (q (q (q (w 0x6540e281c303a2 0xc00380b301ee 0x7440b880ae8097 0xd3c079820704b6) (w 0x1c5c025830f0722 0xe436989a5025e 0xc003803700ba 0x1144f1404d808a)) (q (w 0x1504023804d00a3 0x2682026c031004e 0x12c1878a0f00de 0x1b4c4d2812f0e2e) (w 0xdc001805d0072 0x1140238051000e 0x9c02686830062 0xc4013804500e6))) (q (q (w 0x13643dd88ea804f 0x77c2ae8d2b0782 0x54433e80168063 0x1c0188002802f) (w 0x8540728a748063 0x218c003806f0006 0x29cc2a08a250cfa 0x344d28a46808f)) (q (w 0xbc44b58807110a 0x2d6a026c05d0c8a 0x7445a84ed125e 0x22e43f58011118a) (w 0x394c74f804d10b6 0xc00383ed14ea 0x150401388630b16 0x35a026c04714e6)))))) (q (q (q (q (q (w 0x78c3ae831d0416 0x55c00e89a5150a 0x277445887eb116e 0x1984328885b1172) (w 0x1340a880cf10e2 0xc013858b008e 0x2200eca730a82 0x294a004c3130196)) (q (w 0x4b44d2858f001a 0x26426b400d9456 0x8c2a483c109b2 0x14441fd800d018a) (w 0x22e400888bd1c4a 0x3364711800910b6 0xc02e897319de 0x9c0238cd7000e))) (q (q (w 0x338c00e8a730a82 0x19fc004ca63003a 0x854341806e801b 0x204200ec0070006) (w 0x4402788b518ee 0x17400e88bf118e 0x29cc43180070006 0x28940048027001a)) (q (w 0x2522004ca6300ae 0xc02e80310cfa 0x1b4c0028007006e 0x5c01c89a50eba) (w 0x9c00188ed11e6 0x3da002c5410012 0x283c12c830f03a2 0x36003800304ea)))) (q (q (q (w 0x5e003867d00dd 0x3400b867d1431 0x26940978717000a 0xc01c805d0da6) (w 0x15040038009006e 0xbc33e884e800b 0xdc051800312d2 0x20ec2a080070012)) (q (w 0x160028a61000a 0x1c00bc1b90249 0x15d443f804a803b 0x140518027003a) (w 0x1c01b800300ba 0x150401c86d3025e 0x16409e401d8012 0x33a45ad88251d8e))) (q (q (w 0x1d7400e8d191436 0xc0138039134a 0x1403f85410146 0x278a00ec0070012) (w 0x745308007002e 0x6ba002c009000a 0x1c001846502c6 0x15ac1038014802f)) (q (w 0xfec2e88b850b76 0x5434188f4802b 0x19fc03f801711d6 0x1c01b80a311e6) (w 0xe43678ad9000a 0x20ec0138009001e 0x4bc38b800c802b 0xe402e86d3134a))))) (q (q (q (q (w 0x3600380370006 0xd3c1b180fb1015 0x1fc2e8885306de 0x9d4006884d0cfe) (w 0x3c341806f002a 0x9c00480070006 0x56519800f800a 0x6c00686831431)) (q (w 0x54004800f000a 0x19a002c00f14c2 0x28c02f818d0736 0x61c2a64009800e) (w 0x36539800511f2 0x14000825d0009 0x400480048003 0x3840198a68801f))) (q (q (w 0xac13240158006 0x6bc03240178002 0x4f4057830700ee 0x28c002800301c2) (w 0x286a00dc0070002 0x7668c8a190d2e 0x3dc0ca81d902d5 0x6142ba801d061e)) (q (w 0x3400180170036 0x3c0038001006e 0x400280610d12 0x6e0228074802f) (w 0xc1c03b81af10fd 0x28c00180e1027a 0x24a450d401d800e 0x190c3c989808047)))) (q (q (q (w 0xbac081847f1d8e 0x5140b08139040e 0x6142b580370146 0x9c187802c804f) (w 0x1fc54888250046 0x8e00e8151000e 0x81c1a78b1b0f9d 0x1ac0a3804902c2)) (q (w 0x740078d190046 0xdc00680050036 0x400b867d0006 0x366400c400f800e) (w 0x1400781650802 0x3633f8001001a 0x540c28b5905fd 0xc05180450012))) (q (q (w 0x1dc0d7400f800e 0x7400481850052 0x14003800d001e 0x8dc4d140018002) (w 0x1c21b80370006 0xf1c0a040058002 0xc2b987b10bce 0x10c0038437006e)) (q (w 0x146714009800e 0x240038437006e 0xdc53940058002 0x45c01e4009886e) (w 0x1564225850b1492 0x29d438f86930aba 0x1bc5f58009141e 0x307c26c83cb0006))))))) (q (q (q (q (q (w 0x421b803707da 0x1433f800d800e 0x421b80371346 0xdc512867d000e) (w 0x160038001086e 0x16002867f0a81 0x2007c5730299 0x2562004c0070012)) (q (w 0x50c02d8063012e 0x1c21b8037144a 0xa3414540158006 0xfb4037800d04ea) (w 0x10dc01b82370012 0x360008003000e 0x11bc5e0868317d5 0x307c32287dd002f))) (q (q (w 0x6400b87c48033 0x241f68759001a 0x289460f8003046e 0x540038437006e) (w 0x13c01f400d8002 0x121c27984f70076 0x31459f87c308fe 0x307c00a8e91001a)) (q (w 0xc5128e9f046e 0x10dc01b83ed000a 0x298c00080070012 0x1c0008437006e) (w 0x421b80371346 0x10dc01b8057000e 0x2ae2002c0070002 0x1c0008437006e)))) (q (q (q (w 0x1a04000c0050296 0x40208024800b 0x242fd80008013 0x1de413885a88013) (w 0x314c316849f0bfe 0x2a3c39280f908aa 0x28ac4d2875d0da6 0x1fda006c5d10196)) (q (w 0x13640408679017a 0x1f9400384bd003e 0x5e22a800300ba 0x4426c80211169) (w 0x11542708151003e 0x4642d80070006 0x2a2474f86450019 0x174400b400d8082))) (q (q (w 0x1bc00688090ff2 0xd400386850b16 0x10451280030002 0x218c0008009000a) (w 0x2006c0010082 0x2042006c00d0d0e 0x4445b804f00da 0x231c45f88c10ba2)) (q (w 0x277445887eb118a 0x240028041001a 0x4342858b0006 0x40208a63000e) (w 0x1600080411346 0x3c0058043092d 0x10400182370ae6 0x2600386850d02))))) (q (q (w 0x19a431581110025 0x547588e910ba2 0x1040018a891d3e 0x162c02a86850d02) (w 0x143438009006a 0x1045318001000e 0x402089a30002 0xc12b825d0007)) (w 0x402080570002 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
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
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z887 := (m.upC 17 0 [16, 25] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z896 := (m.upC 17 0 [21, 49] (by decide))
  have Z898 := (m.upC 17 0 [25, 49] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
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
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [37, 49] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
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
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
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
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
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
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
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
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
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
  intro h59 h67 h69 h76 h95 h97 h124 h128
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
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
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2546962 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z3935 u76 76),(R u1 Z8 1),(R u1 Z8 1)⟩,(R u82 Z1011 82),Z1875,(R (R Z2884 u55 55) u64 64)⟩,⟨⟨Z389,Z4011,Z389,Z389⟩,Z1200,Z2070,(R u128 (R u127 Z3294 127) 128)⟩,⟨⟨Z634,Z4083,Z634,Z634⟩,Z1381,Z2311,Z3553⟩,⟨⟨Z792,(R Z4160 u124 124),Z792,Z792⟩,Z1546,(R u34 (R u18 Z2561 18) 34),Z3806⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3953,(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z1070 u69 69),(R u34 Z1924 34),(R (R Z2959 u123 123) u125 125)⟩,⟨⟨(R u65 Z440 65),Z4029,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1228,(R u34 Z2126 34),Z3335⟩,⟨⟨(R Z665 u69 69),Z4110,(R Z665 u69 69),(R Z665 u69 69)⟩,Z1413,Z2351,Z3619⟩,⟨(R u18 (R u1 Z833 1) 18),(R Z1653 u95 95),Z2664,Z3857⟩⟩,⟨⟨⟨Z287,Z3970,Z287,Z287⟩,(R u82 Z1107 82),Z1997,(R u63 (R u59 Z3023 59) 63)⟩,⟨⟨(R (R Z509 u66 66) u76 76),Z4046,(R (R Z509 u66 66) u76 76),(R (R Z509 u66 66) u76 76)⟩,Z1280,(R u59 Z2178 59),Z3439⟩,⟨⟨Z719,Z4126,Z719,Z719⟩,Z1479,Z2374,Z3686⟩,⟨(R u82 Z903 82),Z1746,Z2736,Z3899⟩⟩,⟨⟨⟨Z335,Z3986,Z335,Z335⟩,(R (R Z1177 u95 95) u119 119),Z2039,Z3085⟩,⟨⟨Z557,(R Z4063 u124 124),Z557,Z557⟩,(R u82 Z1323 82),Z2230,Z3495⟩,⟨⟨(R (R Z775 u95 95) u111 111),Z4144,(R (R Z775 u95 95) u111 111),(R (R Z775 u95 95) u111 111)⟩,Z1515,(R u128 Z2473 128),Z3760⟩,⟨(R Z967 u67 67),(R u34 Z1813 34),Z2781,(R Z3918 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z3939 u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,Z1025,Z1886,Z2904⟩,⟨⟨Z405,Z4016,Z405,Z405⟩,Z1211,Z2094,(R u128 (R Z3316 u124 124) 128)⟩,⟨⟨Z640,Z4093,Z640,Z640⟩,(R Z1391 u123 123),(R (R Z2328 u111 111) u125 125),Z3589⟩,⟨⟨Z796,Z4164,Z796,Z796⟩,Z1617,(R u98 (R u82 Z2587 82) 98),Z3817⟩⟩,⟨⟨⟨(R Z164 u2 2),Z3957,(R Z164 u2 2),(R Z164 u2 2)⟩,Z1076,(R u98 Z1937 98),(R (R Z2964 u123 123) u125 125)⟩,⟨⟨(R u65 Z447 65),Z4033,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1235,(R u34 Z2135 34),Z3351⟩,⟨⟨Z671,Z4114,Z671,Z671⟩,(R Z1442 u124 124),Z2358,Z3635⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 (R u1 Z1669 1) 34),Z2671,Z3866⟩⟩,⟨⟨⟨Z302,Z3974,Z302,Z302⟩,(R u82 Z1115 82),(R (R Z2010 u111 111) u119 119),(R u63 (R u59 Z3030 59) 63)⟩,⟨⟨Z517,Z4050,Z517,Z517⟩,(R u18 Z1290 18),Z2198,Z3456⟩,⟨⟨Z723,Z4130,Z723,Z723⟩,(R (R Z1496 u95 95) u125 125),Z2378,Z3704⟩,⟨(R u82 Z910 82),Z1780,(R Z2749 u119 119),Z3903⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z3994,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,Z1182,Z2043,(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z590,Z4068,Z590,Z590⟩,(R u82 Z1331 82),Z2240,Z3505⟩,⟨⟨Z780,Z4148,Z780,Z780⟩,Z1527,(R Z2483 u111 111),Z3764⟩,⟨(R u18 Z974 18),(R u98 Z1828 98),Z2788,(R Z3922 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3944,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1039,(R (R Z1903 u69 69) u97 97),(R u59 Z2915 59)⟩,⟨⟨(R u1 Z417 1),Z4020,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1215,Z2103,Z3321⟩,⟨⟨Z648,Z4101,Z648,Z648⟩,Z1395,Z2332,Z3596⟩,⟨Z807,(R (R Z1629 u31 31) u64 64),Z2623,Z3829⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3961,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u18 Z1083 18),(R u98 Z1948 98),Z2977⟩,⟨⟨Z455,Z4038,Z455,Z455⟩,Z1264,(R u98 Z2148 98),Z3412⟩,⟨⟨Z690,Z4118,Z690,Z690⟩,Z1447,Z2363,Z3642⟩,⟨(R u18 Z887 18),(R u34 Z1724 34),(R Z2699 u124 124),Z3875⟩⟩,⟨⟨⟨Z309,Z3978,Z309,Z309⟩,Z1129,Z2016,(R u63 (R u59 Z3037 59) 63)⟩,⟨⟨Z524,Z4055,Z524,Z524⟩,(R u18 Z1302 18),(R (R Z2217 u111 111) u123 123),Z3463⟩,⟨⟨(R Z746 u47 47),Z4135,(R Z746 u47 47),(R Z746 u47 47)⟩,Z1501,Z2435,Z3735⟩,⟨Z917,(R (R Z1796 u67 67) u97 97),Z2755,Z3908⟩⟩,⟨⟨⟨Z364,Z3998,Z364,Z364⟩,Z1189,Z2051,(R u128 Z3214 128)⟩,⟨⟨Z621,Z4073,Z621,Z621⟩,(R u59 Z1350 59),Z2254,Z3524⟩,⟨⟨Z784,Z4152,Z784,Z784⟩,Z1533,Z2513,Z3773⟩,⟨(R u18 Z985 18),(R u98 Z1839 98),Z2804,(R Z3926 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3949,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1051,(R u34 Z1916 34),(R u59 Z2928 59)⟩,⟨⟨(R u1 Z424 1),Z4025,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1222,(R Z2115 u97 97),Z3325⟩,⟨⟨Z656,Z4106,Z656,Z656⟩,Z1406,Z2341,Z3615⟩,⟨Z817,(R u128 Z1647 128),(R (R Z2645 u119 119) u123 123),Z3849⟩⟩,⟨⟨⟨Z247,Z3965,Z247,Z247⟩,(R u18 Z1093 18),(R (R Z1979 u47 47) u55 55),Z2998⟩,⟨⟨(R Z481 u2 2),Z4042,(R Z481 u2 2),(R Z481 u2 2)⟩,Z1271,(R u98 Z2158 98),Z3427⟩,⟨⟨Z707,(R Z4122 u124 124),Z707,Z707⟩,(R (R Z1471 u31 31) u61 61),Z2368,Z3670⟩,⟨(R u18 Z898 18),(R u98 Z1737 98),(R (R Z2722 u55 55) u61 61),Z3881⟩⟩,⟨⟨⟨Z317,Z3982,Z317,Z317⟩,(R (R Z1154 u31 31) u55 55),Z2021,(R u59 Z3075 59)⟩,⟨⟨Z536,Z4059,Z536,Z536⟩,(R u18 Z1308 18),Z2223,Z3488⟩,⟨⟨(R (R Z750 u31 31) u47 47),(R Z4139 u124 124),(R (R Z750 u31 31) u47 47),(R (R Z750 u31 31) u47 47)⟩,Z1507,(R (R Z2458 u47 47) u64 64),Z3745⟩,⟨Z952,(R u34 Z1803 34),Z2767,Z3914⟩⟩,⟨⟨⟨Z378,Z4006,Z378,Z378⟩,Z1196,Z2057,Z3222⟩,⟨⟨Z630,(R Z4077 u124 124),Z630,Z630⟩,(R u59 Z1361 59),(R (R Z2299 u47 47) u61 61),Z3539⟩,⟨⟨Z788,(R Z4156 u124 124),Z788,Z788⟩,Z1538,(R Z2539 u97 97),Z3799⟩,⟨(R u82 Z1007 82),Z1854,Z2878,(R Z3931 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z3936 u76 76),(R u1 Z9 1),(R u1 Z9 1)⟩,(R u82 Z1012 82),Z1877,(R u128 Z2896 128)⟩,⟨⟨Z401,Z4012,Z401,Z401⟩,Z1201,Z2088,(R u128 (R u127 Z3298 127) 128)⟩,⟨⟨Z637,Z4085,Z637,Z637⟩,(R Z1388 u95 95),(R (R Z2323 u111 111) u125 125),Z3560⟩,⟨⟨Z793,Z4161,Z793,Z793⟩,Z1548,(R u98 (R u82 Z2577 82) 98),Z3808⟩⟩,⟨⟨⟨Z146,Z3954,Z146,Z146⟩,(R Z1072 u69 69),Z1925,(R (R Z2960 u123 123) u125 125)⟩,⟨⟨(R u65 Z441 65),Z4030,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1230,(R u34 Z2128 34),Z3337⟩,⟨⟨(R Z666 u69 69),Z4111,(R Z666 u69 69),(R Z666 u69 69)⟩,Z1418,Z2354,Z3620⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 (R u1 Z1663 1) 34),Z2665,Z3860⟩⟩,⟨⟨⟨Z288,Z3971,Z288,Z288⟩,(R u82 Z1108 82),(R (R Z2005 u111 111) u119 119),(R u63 (R u59 Z3024 59) 63)⟩,⟨⟨(R (R Z511 u66 66) u76 76),Z4047,(R (R Z511 u66 66) u76 76),(R (R Z511 u66 66) u76 76)⟩,Z1282,(R u59 Z2180 59),Z3441⟩,⟨⟨Z720,Z4127,Z720,Z720⟩,Z1481,Z2375,Z3688⟩,⟨(R u82 Z906 82),Z1770,Z2745,Z3900⟩⟩,⟨⟨⟨Z336,Z3988,Z336,Z336⟩,(R (R Z1179 u95 95) u119 119),Z2040,Z3091⟩,⟨⟨(R (R Z559 u67 67) u76 76),Z4064,(R (R Z559 u67 67) u76 76),(R (R Z559 u67 67) u76 76)⟩,(R u82 Z1325 82),Z2233,Z3496⟩,⟨⟨(R (R Z776 u95 95) u111 111),Z4145,(R (R Z776 u95 95) u111 111),(R (R Z776 u95 95) u111 111)⟩,Z1516,(R u128 Z2477 128),Z3761⟩,⟨Z970,(R u34 Z1815 34),Z2782,(R Z3919 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3940,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1027,Z1892,(R Z2908 u119 119)⟩,⟨⟨Z406,Z4017,Z406,Z406⟩,Z1212,Z2096,Z3317⟩,⟨⟨Z643,Z4095,Z643,Z643⟩,(R (R Z1392 u95 95) u123 123),Z2329,Z3591⟩,⟨⟨Z797,(R Z4165 u124 124),Z797,Z797⟩,Z1623,Z2594,Z3823⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u67 67) u76 76),Z3958,(R (R (R Z191 u66 66) u67 67) u76 76),(R (R (R Z191 u66 66) u67 67) u76 76)⟩,(R u18 Z1077 18),(R u98 Z1938 98),Z2965⟩,⟨⟨(R u65 Z449 65),Z4034,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1242,(R u34 Z2137 34),Z3372⟩,⟨⟨Z676,Z4115,Z676,Z676⟩,(R (R Z1443 u76 76) u124 124),Z2359,Z3637⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1719 34),Z2679,Z3868⟩⟩,⟨⟨⟨Z305,Z3975,Z305,Z305⟩,(R u82 Z1119 82),Z2011,(R u63 (R u59 Z3031 59) 63)⟩,⟨⟨Z518,Z4051,Z518,Z518⟩,(R u18 Z1293 18),Z2200,Z3458⟩,⟨⟨Z724,(R Z4131 u124 124),Z724,Z724⟩,(R (R Z1497 u95 95) u125 125),Z2379,Z3706⟩,⟨(R u82 Z912 82),Z1789,(R (R Z2750 u119 119) u125 125),Z3904⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z3995,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,Z1184,Z2044,(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z591,Z4069,Z591,Z591⟩,(R u82 Z1332 82),Z2241,Z3506⟩,⟨⟨Z781,(R Z4149 u124 124),Z781,Z781⟩,Z1528,Z2488,Z3765⟩,⟨(R u18 Z981 18),(R u98 Z1829 98),Z2789,(R Z3923 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z3945,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1043,(R (R Z1904 u69 69) u97 97),(R u59 Z2916 59)⟩,⟨⟨(R u1 Z420 1),Z4022,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1216,Z2106,Z3322⟩,⟨⟨Z650,Z4103,Z650,Z650⟩,Z1400,Z2333,Z3602⟩,⟨Z811,(R (R Z1630 u31 31) u64 64),Z2636,Z3830⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3962,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u18 Z1087 18),(R u98 Z1950 98),Z2978⟩,⟨⟨Z459,Z4039,Z459,Z459⟩,Z1265,(R u98 Z2151 98),Z3415⟩,⟨⟨Z694,Z4119,Z694,Z694⟩,Z1455,Z2364,Z3644⟩,⟨(R u18 Z891 18),(R u34 (R Z1729 u2 2) 34),Z2700,Z3877⟩⟩,⟨⟨⟨Z310,(R Z3979 u124 124),Z310,Z310⟩,Z1132,Z2017,(R u59 Z3042 59)⟩,⟨⟨Z525,Z4056,Z525,Z525⟩,(R u18 Z1303 18),(R (R Z2219 u111 111) u123 123),Z3464⟩,⟨⟨(R (R Z747 u31 31) u47 47),Z4136,(R (R Z747 u31 31) u47 47),(R (R Z747 u31 31) u47 47)⟩,Z1502,Z2446,Z3738⟩,⟨Z941,Z1799,Z2756,Z3909⟩⟩,⟨⟨⟨Z365,Z4000,Z365,Z365⟩,Z1190,Z2052,(R u128 Z3215 128)⟩,⟨⟨Z622,Z4074,Z622,Z622⟩,(R u59 Z1351 59),(R (R Z2275 u76 76) u124 124),Z3525⟩,⟨⟨Z785,Z4153,Z785,Z785⟩,Z1534,Z2525,Z3774⟩,⟨(R u82 Z997 82),(R u98 Z1840 98),Z2805,(R Z3928 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3950,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1053,(R u34 Z1918 34),Z2946⟩,⟨⟨(R u1 Z426 1),Z4026,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1223,Z2117,Z3327⟩,⟨⟨Z657,Z4107,Z657,Z657⟩,Z1407,Z2342,Z3616⟩,⟨Z818,(R u128 Z1648 128),(R (R Z2646 u119 119) u123 123),Z3854⟩⟩,⟨⟨⟨Z262,Z3966,Z262,Z262⟩,(R u18 Z1094 18),(R (R Z1982 u47 47) u55 55),Z3001⟩,⟨⟨(R Z483 u2 2),Z4043,(R Z483 u2 2),(R Z483 u2 2)⟩,Z1273,(R u98 Z2160 98),Z3432⟩,⟨⟨Z709,Z4123,Z709,Z709⟩,(R Z1472 u61 61),Z2369,Z3680⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1739 98),(R (R Z2724 u55 55) u61 61),(R Z3895 u76 76)⟩⟩,⟨⟨⟨Z318,Z3983,Z318,Z318⟩,(R (R Z1155 u31 31) u55 55),Z2025,(R u59 Z3079 59)⟩,⟨⟨Z550,Z4060,Z550,Z550⟩,Z1311,Z2224,Z3489⟩,⟨⟨Z751,Z4140,Z751,Z751⟩,Z1509,(R (R Z2459 u47 47) u64 64),Z3756⟩,⟨Z961,(R u34 Z1810 34),Z2768,Z3915⟩⟩,⟨⟨⟨Z383,Z4008,Z383,Z383⟩,Z1197,Z2059,(R Z3228 u125 125)⟩,⟨⟨Z631,Z4078,Z631,Z631⟩,Z1369,(R (R Z2300 u47 47) u61 61),Z3540⟩,⟨⟨Z789,Z4157,Z789,Z789⟩,Z1540,(R u34 (R u18 Z2551 18) 34),Z3800⟩,⟨(R u82 Z1008 82),Z1866,(R (R Z2880 u55 55) u64 64),(R Z3932 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z3937 u76 76),(R u1 Z10 1),(R u1 Z10 1)⟩,Z1021,Z1880,(R u128 Z2900 128)⟩,⟨⟨Z403,(R Z4013 u124 124),Z403,Z403⟩,Z1202,Z2091,(R u128 (R u127 Z3299 127) 128)⟩,⟨⟨Z638,Z4088,Z638,Z638⟩,(R (R Z1389 u95 95) u123 123),(R (R Z2325 u111 111) u125 125),Z3568⟩,⟨⟨Z794,Z4162,Z794,Z794⟩,Z1552,(R u98 (R u82 Z2583 82) 98),Z3809⟩⟩,⟨⟨⟨Z147,Z3955,Z147,Z147⟩,(R Z1074 u69 69),(R u98 Z1932 98),(R (R Z2961 u123 123) u125 125)⟩,⟨⟨(R u65 Z443 65),Z4031,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1231,(R u34 Z2131 34),Z3339⟩,⟨⟨(R Z669 u69 69),(R Z4112 u124 124),(R Z669 u69 69),(R Z669 u69 69)⟩,Z1421,Z2356,Z3632⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 (R u1 Z1666 1) 34),Z2666,Z3861⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z3972,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,(R u82 Z1109 82),(R (R Z2008 u111 111) u119 119),(R u63 (R u59 Z3025 59) 63)⟩,⟨⟨Z512,(R Z4048 u124 124),Z512,Z512⟩,Z1286,(R u59 Z2186 59),Z3445⟩,⟨⟨Z721,Z4128,Z721,Z721⟩,(R Z1494 u95 95),Z2376,Z3697⟩,⟨(R u82 Z907 82),Z1777,(R (R Z2747 u119 119) u125 125),Z3901⟩⟩,⟨⟨⟨Z346,Z3991,Z346,Z346⟩,(R (R Z1180 u95 95) u119 119),Z2041,(R Z3097 u64 64)⟩,⟨⟨(R (R Z560 u67 67) u76 76),Z4065,(R (R Z560 u67 67) u76 76),(R (R Z560 u67 67) u76 76)⟩,(R u82 Z1328 82),Z2235,Z3498⟩,⟨⟨Z777,Z4146,Z777,Z777⟩,Z1519,(R u128 Z2478 128),Z3762⟩,⟨(R u18 Z971 18),(R u98 Z1826 98),Z2783,(R Z3920 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3942,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1032,(R (R Z1900 u69 69) u97 97),Z2912⟩,⟨⟨(R u1 Z408 1),Z4018,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1213,Z2100,Z3318⟩,⟨⟨Z645,Z4097,Z645,Z645⟩,(R (R Z1393 u95 95) u123 123),Z2330,Z3594⟩,⟨⟨Z805,Z4166,Z805,Z805⟩,(R Z1627 u31 31),(R u59 Z2603 59),Z3826⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z3959 u124 124),(R u1 Z195 1),(R u1 Z195 1)⟩,(R u18 Z1081 18),(R u98 Z1942 98),Z2966⟩,⟨⟨(R u65 Z450 65),Z4035,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1259,Z2140,Z3375⟩,⟨⟨Z688,Z4116,Z688,Z688⟩,(R (R Z1445 u76 76) u124 124),Z2361,Z3639⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1720 34),Z2680,Z3873⟩⟩,⟨⟨⟨Z307,Z3976,Z307,Z307⟩,(R u82 Z1120 82),Z2013,(R u63 (R u59 Z3035 59) 63)⟩,⟨⟨Z519,Z4053,Z519,Z519⟩,(R u18 Z1296 18),Z2205,Z3460⟩,⟨⟨Z735,Z4132,Z735,Z735⟩,(R (R Z1499 u95 95) u125 125),Z2380,Z3710⟩,⟨(R u82 Z914 82),(R (R Z1794 u67 67) u97 97),(R (R Z2752 u119 119) u125 125),Z3906⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),Z3996,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,Z1186,Z2046,(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z618,Z4070,Z618,Z618⟩,Z1341,Z2242,Z3517⟩,⟨⟨Z782,(R Z4150 u124 124),Z782,Z782⟩,Z1529,Z2511,Z3767⟩,⟨(R u18 Z982 18),(R u98 Z1836 98),Z2800,(R Z3924 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3946,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1044,(R u34 Z1910 34),Z2922⟩,⟨⟨(R u1 Z421 1),Z4023,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1217,Z2109,Z3323⟩,⟨⟨Z651,Z4104,Z651,Z651⟩,Z1401,Z2335,Z3613⟩,⟨Z812,(R (R Z1631 u31 31) u64 64),(R (R Z2641 u119 119) u123 123),Z3831⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3963,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u18 Z1088 18),Z1955,Z2989⟩,⟨⟨Z460,Z4040,Z460,Z460⟩,Z1267,(R u98 Z2154 98),Z3417⟩,⟨⟨Z695,Z4120,Z695,Z695⟩,(R (R Z1469 u31 31) u61 61),Z2365,Z3651⟩,⟨(R u18 Z894 18),(R u98 Z1735 98),Z2706,Z3878⟩⟩,⟨⟨⟨Z314,Z3980,Z314,Z314⟩,(R (R Z1151 u31 31) u55 55),Z2019,(R u59 Z3073 59)⟩,⟨⟨Z529,Z4057,Z529,Z529⟩,(R u18 Z1305 18),(R (R Z2221 u111 111) u123 123),Z3465⟩,⟨⟨(R (R Z748 u31 31) u47 47),Z4137,(R (R Z748 u31 31) u47 47),(R (R Z748 u31 31) u47 47)⟩,Z1503,(R (R Z2456 u47 47) u64 64),Z3739⟩,⟨Z948,(R u34 Z1801 34),Z2757,Z3912⟩⟩,⟨⟨⟨Z366,Z4002,Z366,Z366⟩,Z1191,Z2054,(R u128 Z3216 128)⟩,⟨⟨Z625,Z4075,Z625,Z625⟩,(R u59 Z1356 59),Z2276,Z3536⟩,⟨⟨Z786,Z4154,Z786,Z786⟩,Z1535,(R Z2537 u97 97),Z3793⟩,⟨(R u82 Z998 82),(R u98 Z1841 98),Z2859,(R Z3929 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3951,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1058,(R u34 Z1922 34),Z2947⟩,⟨⟨(R u65 Z434 65),Z4027,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1225,(R u34 Z2119 34),Z3328⟩,⟨⟨Z660,Z4108,Z660,Z660⟩,Z1411,Z2343,Z3617⟩,⟨Z819,(R u128 Z1650 128),Z2647,Z3855⟩⟩,⟨⟨⟨(R Z270 u2 2),Z3967,(R Z270 u2 2),(R Z270 u2 2)⟩,(R u18 Z1095 18),(R (R Z1983 u47 47) u55 55),(R Z3017 u124 124)⟩,⟨⟨Z491,Z4044,Z491,Z491⟩,Z1274,Z2170,Z3434⟩,⟨⟨Z713,Z4124,Z713,Z713⟩,(R (R Z1473 u31 31) u61 61),Z2370,Z3682⟩,⟨(R u82 Z901 82),(R u98 Z1742 98),(R (R Z2726 u55 55) u61 61),Z3896⟩⟩,⟨⟨⟨Z320,Z3984,Z320,Z320⟩,Z1161,Z2028,(R u59 Z3080 59)⟩,⟨⟨Z551,Z4061,Z551,Z551⟩,(R u82 Z1316 82),Z2228,Z3491⟩,⟨⟨(R (R Z773 u95 95) u111 111),Z4141,(R (R Z773 u95 95) u111 111),(R (R Z773 u95 95) u111 111)⟩,Z1510,(R (R Z2460 u47 47) u64 64),Z3758⟩,⟨(R Z964 u67 67),(R u34 Z1811 34),Z2776,(R Z3916 u124 124)⟩⟩,⟨⟨⟨Z386,Z4009,Z386,Z386⟩,Z1198,Z2063,(R u128 (R u127 Z3292 127) 128)⟩,⟨⟨Z632,Z4079,Z632,Z632⟩,Z1370,(R (R Z2302 u47 47) u61 61),Z3542⟩,⟨⟨Z790,Z4158,Z790,Z790⟩,Z1542,(R u34 (R u18 Z2557 18) 34),Z3801⟩,⟨(R u82 Z1009 82),Z1868,(R (R Z2881 u55 55) u64 64),(R Z3933 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z3938 u76 76) u124 124),(R u1 Z11 1),(R u1 Z11 1)⟩,Z1023,Z1881,(R u128 Z2903 128)⟩,⟨⟨Z404,(R Z4014 u124 124),Z404,Z404⟩,Z1210,Z2093,(R u128 (R u127 Z3300 127) 128)⟩,⟨⟨Z639,Z4091,Z639,Z639⟩,(R (R Z1390 u95 95) u123 123),(R (R Z2326 u111 111) u125 125),Z3582⟩,⟨⟨Z795,(R Z4163 u124 124),Z795,Z795⟩,Z1606,(R u98 (R u82 Z2586 82) 98),Z3813⟩⟩,⟨⟨⟨Z148,Z3956,Z148,Z148⟩,(R Z1075 u69 69),(R u98 Z1936 98),(R Z2962 u123 123)⟩,⟨⟨(R u65 Z446 65),(R Z4032 u124 124),(R u65 Z446 65),(R u65 Z446 65)⟩,Z1234,(R u34 Z2132 34),Z3341⟩,⟨⟨(R Z670 u69 69),Z4113,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1425,Z2357,Z3633⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 (R u1 Z1668 1) 34),Z2670,Z3864⟩⟩,⟨⟨⟨Z300,Z3973,Z300,Z300⟩,(R u82 Z1113 82),(R (R Z2009 u111 111) u119 119),(R u63 (R u59 Z3029 59) 63)⟩,⟨⟨Z513,Z4049,Z513,Z513⟩,Z1288,(R u59 Z2190 59),Z3452⟩,⟨⟨Z722,Z4129,Z722,Z722⟩,(R (R Z1495 u95 95) u125 125),Z2377,Z3703⟩,⟨(R u82 Z909 82),Z1778,(R (R Z2748 u119 119) u125 125),Z3902⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z3993,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,(R (R Z1181 u95 95) u119 119),Z2042,Z3177⟩,⟨⟨Z588,Z4067,Z588,Z588⟩,(R u82 Z1329 82),Z2236,Z3500⟩,⟨⟨Z778,Z4147,Z778,Z778⟩,Z1525,(R u128 Z2480 128),Z3763⟩,⟨(R u18 Z972 18),(R u98 Z1827 98),Z2787,(R Z3921 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u97 97),Z3943,(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u97 97)⟩,Z1038,(R (R Z1901 u69 69) u97 97),(R u59 Z2914 59)⟩,⟨⟨(R u1 Z411 1),Z4019,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1214,Z2102,Z3319⟩,⟨⟨Z647,(R Z4099 u124 124),Z647,Z647⟩,Z1394,Z2331,Z3595⟩,⟨⟨Z806,(R Z4167 u124 124),Z806,Z806⟩,(R (R Z1628 u31 31) u64 64),(R u59 Z2614 59),Z3827⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3960,(R u1 Z200 1),(R u1 Z200 1)⟩,(R u18 Z1082 18),(R u98 Z1943 98),Z2971⟩,⟨⟨(R u65 Z452 65),Z4036,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1262,(R u98 Z2145 98),Z3399⟩,⟨⟨Z689,Z4117,Z689,Z689⟩,(R (R Z1446 u76 76) u124 124),Z2362,Z3641⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1723 34),Z2683,Z3874⟩⟩,⟨⟨⟨Z308,Z3977,Z308,Z308⟩,Z1126,Z2014,(R u63 (R u59 Z3036 59) 63)⟩,⟨⟨Z522,Z4054,Z522,Z522⟩,(R u18 Z1299 18),Z2211,Z3462⟩,⟨⟨(R Z745 u31 31),Z4134,(R Z745 u31 31),(R Z745 u31 31)⟩,Z1500,Z2381,Z3733⟩,⟨(R u82 (R Z916 u66 66) 82),(R (R Z1795 u67 67) u97 97),Z2753,Z3907⟩⟩,⟨⟨⟨Z353,Z3997,Z353,Z353⟩,Z1187,Z2047,(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z620,Z4072,Z620,Z620⟩,(R u59 Z1345 59),Z2250,Z3521⟩,⟨⟨Z783,Z4151,Z783,Z783⟩,Z1532,Z2512,Z3769⟩,⟨(R u18 Z983 18),(R u98 Z1837 98),Z2801,(R Z3925 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3947,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1046,(R u34 Z1912 34),(R u59 Z2927 59)⟩,⟨⟨(R u1 Z423 1),Z4024,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1218,(R Z2112 u97 97),Z3324⟩,⟨⟨Z654,Z4105,Z654,Z654⟩,Z1404,Z2339,Z3614⟩,⟨Z813,(R u128 Z1645 128),(R (R Z2642 u119 119) u123 123),Z3832⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3964,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u18 Z1089 18),Z1958,Z2997⟩,⟨⟨(R Z480 u2 2),Z4041,(R Z480 u2 2),(R Z480 u2 2)⟩,Z1268,(R u98 Z2157 98),Z3424⟩,⟨⟨Z701,Z4121,Z701,Z701⟩,(R (R Z1470 u31 31) u61 61),Z2367,Z3661⟩,⟨(R u18 Z896 18),(R u98 Z1736 98),(R (R Z2721 u55 55) u61 61),Z3879⟩⟩,⟨⟨⟨Z315,Z3981,Z315,Z315⟩,(R (R Z1153 u31 31) u55 55),Z2020,(R u59 Z3074 59)⟩,⟨⟨Z531,Z4058,Z531,Z531⟩,(R u18 Z1306 18),(R (R Z2222 u111 111) u123 123),Z3467⟩,⟨⟨(R (R Z749 u31 31) u47 47),Z4138,(R (R Z749 u31 31) u47 47),(R (R Z749 u31 31) u47 47)⟩,Z1504,(R Z2457 u47 47),Z3741⟩,⟨Z950,(R u34 Z1802 34),Z2762,Z3913⟩⟩,⟨⟨⟨Z377,Z4004,Z377,Z377⟩,Z1192,Z2055,(R u128 Z3217 128)⟩,⟨⟨Z628,Z4076,Z628,Z628⟩,(R u59 Z1357 59),(R (R Z2297 u47 47) u61 61),Z3538⟩,⟨⟨Z787,Z4155,Z787,Z787⟩,Z1536,(R Z2538 u97 97),Z3794⟩,⟨(R u82 Z1000 82),Z1852,Z2871,(R Z3930 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3952,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1064,(R u34 Z1923 34),Z2958⟩,⟨⟨(R u65 Z437 65),Z4028,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1226,(R u34 Z2125 34),Z3331⟩,⟨⟨Z663,Z4109,Z663,Z663⟩,Z1412,Z2345,Z3618⟩,⟨(R Z829 u76 76),(R u128 Z1651 128),Z2652,Z3856⟩⟩,⟨⟨⟨(R Z272 u2 2),Z3969,(R Z272 u2 2),(R Z272 u2 2)⟩,(R u82 Z1103 82),(R (R Z1984 u47 47) u55 55),(R u63 (R u59 Z3019 59) 63)⟩,⟨⟨Z492,Z4045,Z492,Z492⟩,Z1277,(R u59 Z2173 59),Z3437⟩,⟨⟨Z718,Z4125,Z718,Z718⟩,Z1478,Z2371,Z3684⟩,⟨(R u82 Z902 82),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2733,Z3897⟩⟩,⟨⟨⟨Z334,Z3985,Z334,Z334⟩,Z1167,Z2031,(R u59 Z3081 59)⟩,⟨⟨Z554,Z4062,Z554,Z554⟩,(R u82 Z1319 82),Z2229,Z3493⟩,⟨⟨(R (R Z774 u95 95) u111 111),Z4142,(R (R Z774 u95 95) u111 111),(R (R Z774 u95 95) u111 111)⟩,Z1513,(R Z2461 u64 64),Z3759⟩,⟨(R Z966 u67 67),(R u34 Z1812 34),Z2778,Z3917⟩⟩,⟨⟨⟨Z388,Z4010,Z388,Z388⟩,Z1199,Z2064,(R u128 (R u127 Z3293 127) 128)⟩,⟨⟨Z633,Z4081,Z633,Z633⟩,Z1375,Z2309,Z3543⟩,⟨⟨Z791,Z4159,Z791,Z791⟩,Z1545,(R u34 (R u18 Z2560 18) 34),Z3803⟩,⟨(R u82 Z1010 82),Z1874,(R (R Z2883 u55 55) u64 64),(R Z3934 u76 76)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
