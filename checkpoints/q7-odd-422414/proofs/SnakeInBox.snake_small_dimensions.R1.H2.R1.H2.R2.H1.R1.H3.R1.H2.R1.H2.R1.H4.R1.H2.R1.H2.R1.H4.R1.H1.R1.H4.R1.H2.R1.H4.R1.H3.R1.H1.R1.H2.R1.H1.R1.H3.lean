import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s2521993 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3408207) (lf 155655) (lf 155655)) (lf 1008911880251736216) (lf 7047028807) (lf 12987084341976450695248)) (node (node (lf 43431850270731) (lf 3506553) (lf 43431850270731) (lf 43431850270731)) (lf 15906250925) (lf 100949364644899552838074382) (lf 132507057627309)) (node (node (lf 14161436819) (lf 123155906297886) (lf 14161436819) (lf 14161436819)) (lf 133052988022930) (lf 1089990970954113170) (lf 13872528070710125199448)) (node (node (lf 50031738740763) (lf 136355548954736) (lf 50031738740763) (lf 50031738740763)) (lf 4362575901) (lf 123709622395033) (lf 3391773))) (node (node (node (lf 13355786375) (lf 3539287) (lf 13355786375) (lf 13355786375)) (lf 127005338427527) (lf 1663051) (lf 128108608643271)) (node (node (lf 87420906365063) (lf 3506559) (lf 87420906365063) (lf 87420906365063)) (lf 96218744414351) (lf 53331750395921) (lf 62129856716849)) (node (node (lf 1237015) (lf 1785946) (lf 1237015) (lf 1237015)) (lf 16443187381) (lf 14564368533) (lf 8657805373)) (node (lf 120409073868939) (lf 4362592303) (lf 121510733439179) (lf 3211559))) (node (node (node (lf 1812062219) (lf 3359079) (lf 1812062219) (lf 1812062219)) (lf 12416589993) (lf 1679437) (lf 66528037642281)) (node (node (lf 7600842271574581174410) (lf 85772107743256) (lf 7600842271574581174410) (lf 7600842271574581174410)) (lf 62126769446957) (lf 132505178595473) (lf 1990771)) (node (node (lf 118208171532423) (lf 119859653066816) (lf 118208171532423) (lf 118208171532423)) (lf 136901614280857) (lf 972895731106496662) (lf 1056865)) (node (lf 17044242358287) (lf 106115490054320) (lf 6241869853) (lf 3326259))) (node (node (node (lf 7453250302387237781643) (lf 3457393) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 102266259734699) (lf 14832738445) (lf 7315677259)) (node (node (lf 7674638247921714299016) (lf 105563585773596) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 132503030833297) (lf 63228026183699) (lf 8121131123)) (node (node (lf 14563877013) (lf 131955757547606) (lf 14563877013) (lf 14563877013)) (lf 12685107379) (lf 66526963769369) (lf 3350935)) (node (lf 15100797081) (lf 12027736546106405347334) (lf 1008927827197329564) (lf 3522881)))) (node (node (node (node (lf 1204363) (lf 3539279) (lf 1204363) (lf 1204363)) (lf 160532187676712) (lf 5973286921) (lf 15101305041)) (node (node (lf 25840603766799) (lf 3375485) (lf 25840603766799) (lf 25840603766799)) (lf 8707709976289488486540) (lf 114363102478534) (lf 7584211047)) (node (node (lf 29139004497941) (lf 136350046027806) (lf 29139004497941) (lf 29139004497941)) (lf 4094074931) (lf 7852433491) (lf 136905641238745)) (node (lf 102815008792731) (lf 106115557187765) (lf 8265118743802991411352) (lf 3408159))) (node (node (node (lf 11208417415) (lf 3440987) (lf 11208417415) (lf 11208417415)) (lf 3288670247) (lf 6107553867) (lf 127558852821158)) (node (node (lf 113810124972175) (lf 86871082516496) (lf 113810124972175) (lf 113810124972175)) (lf 96768768688270) (lf 62127843385361) (lf 111225898279995991999184976)) (node (node (lf 47830836387863) (lf 1982578) (lf 47830836387863) (lf 47830836387863)) (lf 9002857885867424759956) (lf 1761367) (lf 1711438234930479164)) (node (lf 8043618172539944263818) (lf 4228243487) (lf 14698569931) (lf 3326251))) (node (node (node (lf 5033385995) (lf 3539303) (lf 5033385995) (lf 5033385995)) (lf 15637749897) (lf 6241787981) (lf 132506789404873)) (node (node (lf 44531361898509) (lf 105563317338136) (lf 44531361898509) (lf 44531361898509)) (lf 62126769446929) (lf 132505178546321) (lf 63228563054643)) (node (node (lf 963857191877664902) (lf 133053792796736) (lf 963857191877664902) (lf 963857191877664902)) (lf 136901614182553) (lf 1777753) (lf 8658034753)) (node (lf 10551960982613777399822) (lf 1745097) (lf 53332555702301) (lf 3391803))) (node (node (node (lf 42333143965709) (lf 3359091) (lf 42333143965709) (lf 42333143965709)) (lf 3288703019) (lf 44535523139655) (lf 1630363545496207434)) (node (node (lf 5570224147) (lf 123155772080156) (lf 5570224147) (lf 5570224147)) (lf 7084346957107568115856) (lf 120410953392339) (lf 8121131061)) (node (node (lf 1269787) (lf 126458467762266) (lf 1269787) (lf 1269787)) (lf 846779546229620890) (lf 136903762043093) (lf 3547567)) (node (lf 10537345169) (lf 113812943986823) (lf 6510338135) (lf 3227973)))) (node (node (node (node (lf 1543626759) (lf 3277139) (lf 1543626759) (lf 1543626759)) (lf 12081004712) (lf 15638012103) (lf 7718363235)) (node (node (lf 43432789794827) (lf 3473789) (lf 43432789794827) (lf 43432789794827)) (lf 25841409253391) (lf 113813011087502) (lf 909391)) (node (node (lf 117108257235091) (lf 123156980039726) (lf 117108257235091) (lf 117108257235091)) (lf 7852204085) (lf 7852499029) (lf 136905573990584)) (node (lf 102814874558603) (lf 103916399599773) (lf 9150593986187708924056) (lf 3522847))) (node (node (node (lf 22541666230281) (lf 3318163) (lf 22541666230281) (lf 22541666230281)) (lf 3825606697) (lf 12175256455500821782538) (lf 1908841)) (node (node (lf 113811198697611) (lf 105562780467216) (lf 113811198697611) (lf 113811198697611)) (lf 35737416622125) (lf 123709085573325) (lf 132507057856721)) (node (node (lf 10256777027746147745798) (lf 117660227125306) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 35737953443865) (lf 12617996333166656897046) (lf 1056863)) (node (lf 51131384569883) (lf 96718788228421268288241712) (lf 990912328639266970) (lf 3440943))) (node (node (node (lf 11476770955) (lf 3359083) (lf 11476770955) (lf 11476770955)) (lf 3959808043) (lf 14027432139) (lf 136905372803273)) (node (node (lf 10035389090457605734408) (lf 123155503644696) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 97318524526737) (lf 8855446076609772716176) (lf 1666395090623021106)) (node (node (lf 48932092846089) (lf 123159127523406) (lf 48932092846089) (lf 48932092846089)) (lf 1116998273120665752) (lf 66526963769431) (lf 3162371)) (node (lf 10671546511) (lf 47834058006599) (lf 123709890978005) (lf 3244349))) (node (node (node (lf 95118293082253) (lf 3277173) (lf 95118293082253) (lf 95118293082253)) (lf 7315267629) (lf 44535523106831) (lf 1941613)) (node (node (lf 10134659219) (lf 136349911810076) (lf 10134659219) (lf 10134659219)) (lf 63225878454323) (lf 120410819158163) (lf 136905641074869)) (node (node (lf 50029725442067) (lf 126458870415456) (lf 50029725442067) (lf 50029725442067)) (lf 35738222026781) (lf 123709622509721) (lf 3244303)) (node (lf 15100780689) (lf 127007486173319) (lf 6376087631) (lf 3162439)))) (node (node (node (node (lf 4764917767) (lf 3408215) (lf 4764917767) (lf 4764917767)) (lf 1324083581899038726) (lf 14027399305) (lf 13208364209916567371846)) (node (node (lf 81605370723237347941498886) (lf 3383707) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 91277957943849737030778894) (lf 62128917192783) (lf 7449731119)) (node (node (lf 117110136348821) (lf 1523770) (lf 117110136348821) (lf 117110136348821)) (lf 12148170901) (lf 16443416787) (lf 1990875)) (node (lf 102815008776331) (lf 864795044787617948) (lf 12765570287955625001034) (lf 3260709))) (node (node (node (lf 900812294115631238) (lf 3473761) (lf 900812294115631238) (lf 900812294115631238)) (lf 11879653543) (lf 119860593524939) (lf 66527500755017)) (node (node (lf 113811198828687) (lf 123154966773776) (lf 113811198828687) (lf 113811198828687)) (lf 35737416622097) (lf 132505178595529) (lf 132506990739632)) (node (node (lf 87421443301511) (lf 131953878499386) (lf 87421443301511) (lf 87421443301511)) (lf 11511056563710483300376) (lf 119311441748119) (lf 778303)) (node (lf 10478164998020038606860) (lf 11806492703664571351088) (lf 6510321755) (lf 3211569))) (node (node (node (lf 13624270987) (lf 3285391) (lf 13624270987) (lf 13624270987)) (lf 102816082665643) (lf 14832771277) (lf 1117020816129196200)) (node (node (lf 14026940559) (lf 136349643374616) (lf 14026940559) (lf 14026940559)) (lf 106114751783057) (lf 63228026200147) (lf 16309313747)) (node (node (lf 10330573028832560988168) (lf 136353267253326) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 11584834534455804051498) (lf 66526963769429) (lf 3260675)) (node (lf 12953313437) (lf 47834057990151) (lf 121510733389981) (lf 3408193))) (node (node (node (lf 918828891648401546) (lf 3375481) (lf 918828891648401546) (lf 918828891648401546)) (lf 12684992683) (lf 100949364644900102929465414) (lf 893005)) (node (node (lf 12013723795) (lf 105563719991326) (lf 12013723795) (lf 12013723795)) (lf 102816485367955) (lf 1089990970954121427) (lf 136355885252788)) (node (node (lf 32437673615379) (lf 131956831289446) (lf 32437673615379) (lf 32437673615379)) (lf 4094124077) (lf 136904298930389) (lf 3277079)) (node (lf 15101075609) (lf 1035945575462789254) (lf 6375989279) (lf 3162443))))) (node (node (node (node (node (lf 141838208024582) (lf 3440975) (lf 141838208024582) (lf 141838208024582)) (lf 1008911880251736208) (lf 5973352521) (lf 12987084341976450662480)) (node (node (lf 17043571204103) (lf 3539321) (lf 17043571204103) (lf 17043571204103)) (lf 12684992653) (lf 114912858300615) (lf 16108069036)) (node (node (lf 7748434236364146507923) (lf 126454441230366) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 133053390676114) (lf 1744981) (lf 13872528070710125199416)) (node (node (lf 85231410240267290920763402) (lf 136355683172466) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 4094074909) (lf 136904298930329) (lf 3490077))) (node (node (node (lf 10134610055) (lf 3211609) (lf 10134610055) (lf 10134610055)) (lf 95668787273862) (lf 50033081294923) (lf 128108608413863)) (node (node (lf 96216999387271) (lf 3539327) (lf 96216999387271) (lf 96216999387271)) (lf 792729753094504590) (lf 62127843418129) (lf 62129722695729)) (node (node (lf 17044108140563) (lf 1835104) (lf 17044108140563) (lf 17044108140563)) (lf 12685058197) (lf 16443482325) (lf 7852630109)) (node (lf 6862900449933387776138) (lf 4362592287) (lf 14832853203) (lf 3162411))) (node (node (node (lf 2885804043) (lf 3408231) (lf 2885804043) (lf 2885804043)) (lf 15637815465) (lf 5436448843) (lf 13282160193960348811304)) (node (node (lf 7600842271574581174406) (lf 86871619387416) (lf 7600842271574581174406) (lf 7600842271574581174406)) (lf 35737416572945) (lf 132506252353741) (lf 64329148555347)) (node (node (lf 711652314142883974) (lf 123158187999296) (lf 711652314142883974) (lf 711652314142883974)) (lf 106115288604825) (lf 118761685926038) (lf 1056833)) (node (lf 10551816850382935736334) (lf 696393) (lf 6510321749) (lf 3211577))) (node (node (node (lf 1155085) (lf 3482023) (lf 1155085) (lf 1155085)) (lf 95669055742090) (lf 15906480269) (lf 7315480619)) (node (node (lf 1204243) (lf 113260167282716) (lf 1204243) (lf 1204243)) (lf 132504104607913) (lf 12470404365078758055954) (lf 7852679253)) (node (node (lf 12416393353) (lf 133055269191766) (lf 12416393353) (lf 12416393353)) (lf 12685107371) (lf 66526426767385) (lf 3449251)) (node (lf 12953313425) (lf 12027736550504451858438) (lf 1008927827197264028) (lf 3547567)))) (node (node (node (node (lf 9799024774) (lf 3211601) (lf 9799024774) (lf 9799024774)) (lf 1417385) (lf 99135754527527676485877768) (lf 15101272273)) (node (node (lf 43432789811215) (lf 3391869) (lf 43432789811215) (lf 43432789811215)) (lf 1433647) (lf 936862535504150670) (lf 7584211023)) (node (node (lf 46731190542357) (lf 1425454) (lf 46731190542357) (lf 46731190542357)) (lf 7852171315) (lf 6241853525) (lf 136904835801273)) (node (lf 120407194837147) (lf 106115557187757) (lf 9150593986187843240088) (lf 3440927))) (node (node (node (lf 13355901063) (lf 3473755) (lf 13355901063) (lf 13355901063)) (lf 3825541159) (lf 50033081278475) (lf 1044962122311188646)) (node (node (lf 113811198713999) (lf 95667175669776) (lf 113811198713999) (lf 113811198713999)) (lf 96768768655502) (lf 62128917192721) (lf 111225898279995991999184944)) (node (node (lf 47830433718279) (lf 2031736) (lf 47830433718279) (lf 47830433718279)) (lf 1515577) (lf 48934106587159) (lf 1711438234930348092)) (node (lf 8043618171440365453450) (lf 11732417495893935505438) (lf 120410684874907) (lf 3391789))) (node (node (node (lf 5033517067) (lf 3211625) (lf 5033517067) (lf 5033517067)) (lf 1400875) (lf 7315529805) (lf 132506789404841)) (node (node (lf 44533509398541) (lf 113259898847256) (lf 44533509398541) (lf 44533509398541)) (lf 91880723694654925561987088) (lf 132506252353681) (lf 1666395641519816786)) (node (node (lf 963857191810515078) (lf 136352327729216) (lf 963857191810515078) (lf 963857191810515078)) (lf 864792845361676440) (lf 53332287348821) (lf 8657969249)) (node (lf 10551960982613777367054) (lf 1745101) (lf 6510321693) (lf 3473723))) (node (node (node (lf 9887797121271134789642) (lf 3391859) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 4094009387) (lf 61028331806795) (lf 1630363545496207402)) (node (node (lf 3422773267) (lf 126454307012636) (lf 3422773267) (lf 3422773267)) (lf 8855234388183685070992) (lf 133605092925651) (lf 13724918087124272185396)) (node (node (lf 32437673631771) (lf 131956025983066) (lf 32437673631771) (lf 32437673631771)) (lf 1548349) (lf 119311441764505) (lf 3383707)) (node (lf 12953297049) (lf 127008023060679) (lf 6510338127) (lf 3260741)))) (node (node (node (node (lf 2617368583) (lf 3342675) (lf 2617368583) (lf 2617368583)) (lf 1368103) (lf 13490512009) (lf 1884387)) (node (node (lf 25840603750407) (lf 3506557) (lf 25840603750407) (lf 25840603750407)) (lf 91277957943850287122169894) (lf 1712209) (lf 909359)) (node (node (lf 99516339626131) (lf 126455514972206) (lf 99516339626131) (lf 99516339626131)) (lf 7852236853) (lf 102762974726248130400632852) (lf 1121530463204868280)) (node (lf 120407060603019) (lf 106115557138589) (lf 1794139) (lf 3178789))) (node (node (node (lf 40133852274697) (lf 3375457) (lf 40133852274697) (lf 40133852274697)) (lf 7046832169) (lf 120410416455883) (lf 66528037642343)) (node (node (lf 96217938911367) (lf 113259361976336) (lf 96217938911367) (lf 96217938911367)) (lf 26941189365777) (lf 132505178595533) (lf 132507057856689)) (node (node (lf 10256777031044682629126) (lf 119859250413626) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 66524816023593) (lf 12617996333166656798742) (lf 1056831)) (node (lf 10478020865789331144716) (lf 11806492703664705601592) (lf 1810525) (lf 3457327))) (node (node (node (lf 13624254603) (lf 3391851) (lf 13624254603) (lf 13624254603)) (lf 3154468875) (lf 14832738507) (lf 136905372803241)) (node (node (lf 9731956877) (lf 126454038577176) (lf 9731956877) (lf 9731956877)) (lf 132503030849709) (lf 1728595) (lf 16443662563)) (node (node (lf 10330428896601853558792) (lf 126457662455886) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 1531963) (lf 53332287348761) (lf 3187075)) (node (lf 87421510402190) (lf 56630151028807) (lf 123709890977997) (lf 3277119))) (node (node (node (lf 112710479126669) (lf 3309941) (lf 112710479126669) (lf 112710479126669)) (lf 7315365933) (lf 61028331806735) (lf 925805)) (node (node (lf 12013707411) (lf 95668115193886) (lf 12013707411) (lf 12013707411)) (lf 63225878437907) (lf 133605361377491) (lf 136355885498580)) (node (node (lf 32437539397643) (lf 131956428636256) (lf 32437539397643) (lf 32437539397643)) (lf 4362575931) (lf 136903762043081) (lf 3490065)) (node (lf 15101075613) (lf 127008023044231) (lf 6376087583) (lf 3211591)))) (node (node (node (node (lf 4765048839) (lf 3424599) (lf 4765048839) (lf 4765048839)) (lf 1324114368224616454) (lf 15638143177) (lf 13208364209916567371814)) (node (node (lf 87420906365067) (lf 3408255) (lf 87420906365067) (lf 87420906365067)) (lf 97318524510375) (lf 53331750412305) (lf 1974385)) (node (node (lf 954848893111279762) (lf 1572928) (lf 954848893111279762) (lf 954848893111279762)) (lf 16443154611) (lf 14295916693) (lf 1990843)) (node (lf 120407194820747) (lf 851282596235411612) (lf 12765570287955625000986) (lf 3309861))) (node (node (node (lf 900812294652502150) (lf 3490145) (lf 900812294652502150) (lf 900812294652502150)) (lf 12416524455) (lf 113263389532298) (lf 66527500754985)) (node (node (lf 6420178585566483398790) (lf 131951059927056) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 62126769446959) (lf 114912858284177) (lf 132506990543024)) (node (node (lf 118208171548823) (lf 136351925076026) (lf 118208171548823) (lf 118208171548823)) (lf 11511308765289616048152) (lf 119311441649815) (lf 1720445433782452286)) (node (lf 10537361549) (lf 12953559225) (lf 53332555816989) (lf 3162419))) (node (node (node (lf 11476885643) (lf 3375473) (lf 11476885643) (lf 11476885643)) (lf 96218878664843) (lf 15906513101) (lf 1117024664621220008)) (node (node (lf 114910844559501) (lf 86871887822876) (lf 114910844559501) (lf 114910844559501)) (lf 132504104607919) (lf 63228026216531) (lf 16309313715)) (node (node (lf 10330573028832560971784) (lf 119861129461846) (lf 10330573028832560971784) (lf 10330573028832560971784)) (lf 11584834534455804051482) (lf 53332287332377) (lf 3285391)) (node (lf 15100797085) (lf 56630151012359) (lf 123709890928797) (lf 3440961))) (node (node (node (lf 918828892453732493) (lf 3408249) (lf 918828892453732493) (lf 918828892453732493)) (lf 15906218155) (lf 100949364581849158054887438) (lf 892973)) (node (node (lf 14161207443) (lf 113260301500446) (lf 14161207443) (lf 14161207443)) (lf 133602810945683) (lf 981902380739747986) (lf 2039929)) (node (node (lf 50029859659795) (lf 133056342933606) (lf 50029859659795) (lf 50029859659795)) (lf 4094124061) (lf 123709622493337) (lf 3424537)) (node (lf 15101075601) (lf 1646665) (lf 1843297) (lf 3244363))))) (node (node (node (node (node (lf 1138823) (lf 3457359) (lf 1138823) (lf 1138823)) (lf 1008911880251703440) (lf 7047094345) (lf 12987084341976316444752)) (node (node (lf 25839664226311) (lf 3187075) (lf 25839664226311) (lf 25839664226311)) (lf 15906349229) (lf 114912858267791) (lf 15906472108)) (node (node (lf 1220629) (lf 131951999451166) (lf 1220629) (lf 1220629)) (lf 1482805) (lf 5973385299) (lf 13872528070710125068344)) (node (lf 87421711769747) (lf 4094009373) (lf 136903761928345) (lf 3522845))) (node (node (node (lf 11208351879) (lf 3359067) (lf 11208351879) (lf 11208351879)) (lf 126455112851590) (lf 5302231115) (lf 127008828350631)) (node (node (lf 113809185431687) (lf 83572547584016) (lf 113809185431687) (lf 113809185431687)) (lf 96768768688294) (lf 62128917192777) (lf 62129722499121)) (node (node (lf 47830433718291) (lf 1884262) (lf 47830433718291) (lf 47830433718291)) (lf 16443220149) (lf 14832803989) (lf 7315628093)) (node (lf 8043492070650799079562) (lf 4228341807) (lf 121510733439131) (lf 3244331))) (node (node (node (lf 5033287691) (lf 3424615) (lf 5033287691) (lf 5033287691)) (lf 12416524425) (lf 6241755211) (lf 13282196226605859799080)) (node (node (lf 1187857) (lf 1245208) (lf 1187857) (lf 1187857)) (lf 62126769446953) (lf 132505178579089) (lf 64329148555315)) (node (node (lf 963857191877664914) (lf 126456722931776) (lf 963857191877664914) (lf 963857191877664914)) (lf 136902151184553) (lf 118761685827734) (lf 8658034801)) (node (lf 10551960965571011592206) (lf 178126521466952) (lf 53332555767837) (lf 3309881))) (node (node (node (lf 15944059559947) (lf 3506545) (lf 15944059559947) (lf 15944059559947)) (lf 102266125508746) (lf 8707854109071898132620) (lf 7449894987)) (node (node (lf 1812127763) (lf 117658213859356) (lf 1812127763) (lf 1812127763)) (lf 132503030800529) (lf 12470512451469814947858) (lf 7852679221)) (node (node (lf 14564139161) (lf 136353804124246) (lf 14564139161) (lf 14564139161)) (lf 12550824107) (lf 103972048106303450790821912) (lf 3482023)) (node (lf 15100797073) (lf 118211393167559) (lf 995415378645057692) (lf 3178821)))) (node (node (node (node (lf 1105927) (lf 3260753) (lf 1105927) (lf 1105927)) (lf 1482921) (lf 14027399367) (lf 123709823844560)) (node (node (lf 43433863553039) (lf 3416479) (lf 43433863553039) (lf 43433863553039)) (lf 26941189349415) (lf 114363102478478) (lf 7584210991)) (node (node (lf 86321931657363) (lf 102266258800686) (lf 86321931657363) (lf 86321931657363)) (lf 4094107701) (lf 7852466261) (lf 136905574121688)) (node (lf 102814874558611) (lf 106115557187741) (lf 9150562459341049888920) (lf 3473695))) (node (node (node (lf 13356032135) (lf 3490139) (lf 13356032135) (lf 13356032135)) (lf 2751782921) (lf 5302214667) (lf 127558852591782)) (node (node (lf 96217938911371) (lf 1179664) (lf 96217938911371) (lf 96217938911371)) (lf 96218677297294) (lf 101553901350691461298487368) (lf 111225898279995991998988336)) (node (node (lf 47830836371475) (lf 105565599039546) (lf 47830836371475) (lf 47830836371475)) (lf 35737953542169) (lf 48934106488855) (lf 1711438234393477180)) (node (lf 1286173) (lf 1581121) (lf 14698569883) (lf 3359023))) (node (node (node (lf 9597722763) (lf 3309929) (lf 9597722763) (lf 9597722763)) (lf 3154485291) (lf 5436448781) (lf 136904835915977)) (node (node (lf 10035389090457605750796) (lf 117657945423896) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 91882494582086001678942224) (lf 8265082710607389065360) (lf 1666395641519816754)) (node (node (lf 1253401) (lf 117661569302606) (lf 1253401) (lf 1253401)) (lf 1116998273120764056) (lf 48934106603545) (lf 8657969217)) (node (lf 10671579287) (lf 14228750536) (lf 6241820701) (lf 3506491))) (node (node (node (lf 95117487743115) (lf 3424627) (lf 95117487743115) (lf 95117487743115)) (lf 4094042157) (lf 44535523139599) (lf 1630363545496010794)) (node (node (lf 5570256915) (lf 131951865233436) (lf 5570256915) (lf 5570256915)) (lf 8855301943827363070096) (lf 118211795902611) (lf 136905641320661)) (node (node (lf 50029859676187) (lf 133055537627226) (lf 50029859676187) (lf 50029859676187)) (lf 35738222026805) (lf 123709622509769) (lf 3211529)) (node (lf 15100780697) (lf 127008023109831) (lf 6510338079) (lf 3293509)))) (node (node (node (node (lf 4764852231) (lf 3391829) (lf 4764852231) (lf 4764852231)) (lf 56628003282983) (lf 14564335817) (lf 1982691)) (node (node (lf 43432789794823) (lf 3539325) (lf 43432789794823) (lf 43432789794823)) (lf 91277957943850287122169870) (lf 53331750412365) (lf 7449927759)) (node (node (lf 99516339658901) (lf 131953073193006) (lf 99516339658901) (lf 99516339658901)) (lf 12416622771) (lf 14564368595) (lf 136904768684216)) (node (lf 102815008776339) (lf 106115557073053) (lf 51133398278171) (lf 3195173))) (node (node (node (lf 9740205152083657170950) (lf 3408225) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 7046897705) (lf 113813212455051) (lf 62129454243913)) (node (node (lf 113810124955783) (lf 117657408552976) (lf 113810124955783) (lf 113810124955783)) (lf 35737416622121) (lf 114912858316945) (lf 132506789224625)) (node (node (lf 87421443301523) (lf 123157785346106) (lf 87421443301523) (lf 87421443301523)) (lf 66524816023577) (lf 12617996332616565440534) (lf 909407)) (node (lf 10478164980977407000588) (lf 11806492703664705601584) (lf 53332555817045) (lf 3506479))) (node (node (node (lf 10403045515) (lf 3457387) (lf 10403045515) (lf 10403045515)) (lf 3959775243) (lf 15906480331) (lf 136904835670185)) (node (node (lf 9731956873) (lf 131951596797976) (lf 9731956873) (lf 9731956873)) (lf 106114751783081) (lf 50033618231379) (lf 16443662547)) (node (node (lf 10330573011789929414664) (lf 131955220676686) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 33539064422427) (lf 48934106505241) (lf 3195139)) (node (lf 10671595673) (lf 56630687899719) (lf 123709890977949) (lf 3350935))) (node (node (node (lf 774704907479523466) (lf 3342709) (lf 774704907479523466) (lf 774704907479523466)) (lf 90673421238059478307651596) (lf 61028197556295) (lf 7584194637)) (node (node (lf 14161191059) (lf 1294366) (lf 14161191059) (lf 14161191059)) (lf 1378133375302656018) (lf 120410953375891) (lf 136355885498548)) (node (node (lf 50029725442059) (lf 133055940280416) (lf 50029725442059) (lf 50029725442059)) (lf 33539064504349) (lf 119311441666201) (lf 3522833)) (node (lf 12953264273) (lf 963883583378350214) (lf 6376054863) (lf 3342663)))) (node (node (node (node (lf 9597689991) (lf 3473751) (lf 9597689991) (lf 9597689991)) (lf 96218610196615) (lf 15638012041) (lf 13208364209916567142438)) (node (node (lf 96216999387275) (lf 3441023) (lf 96216999387275) (lf 96216999387275)) (lf 97318524510351) (lf 62127843434513) (lf 62129856913489)) (node (node (lf 954862087519248530) (lf 1687630) (lf 954862087519248530) (lf 954862087519248530)) (lf 12685090997) (lf 14832836821) (lf 1794235)) (node (lf 120409073901723) (lf 864795044384964764) (lf 12765570287955624935450) (lf 3326245))) (node (node (node (lf 1138699) (lf 3514795) (lf 1138699) (lf 1138699)) (lf 11342766217) (lf 119860459298954) (lf 57731273269289)) (node (node (lf 7600770206283894702214) (lf 133050571571216) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 62125695688721) (lf 132506252353743) (lf 132506722107568)) (node (node (lf 118207768879239) (lf 113262583201856) (lf 118207768879239) (lf 118207768879239)) (lf 106115288703129) (lf 118211661586583) (lf 1056889)) (node (lf 8117414155484147122316) (lf 12953559217) (lf 6241869909) (lf 3277107))) (node (node (node (lf 13624369291) (lf 3408241) (lf 13624369291) (lf 13624369291)) (lf 102815948431499) (lf 14027432077) (lf 7449976907)) (node (node (lf 14026940553) (lf 1277980) (lf 14026940553) (lf 14026940553)) (lf 132503030849681) (lf 50033618214931) (lf 1099011914909499570)) (node (node (lf 12416393367) (lf 123159664394326) (lf 12416393367) (lf 12416393367)) (lf 11584834534455803985946) (lf 66526963769417) (lf 3293443)) (node (lf 10671562897) (lf 56630687883271) (lf 123709890863261) (lf 3473729))) (node (node (node (lf 1171471) (lf 3424633) (lf 1171471) (lf 1171471)) (lf 12685025453) (lf 100949364644900102929465358) (lf 7584194637)) (node (node (lf 12013756563) (lf 117658348077086) (lf 12013756563) (lf 12013756563)) (lf 102266662445202) (lf 1089988771796639890) (lf 66528305946681)) (node (node (lf 32437673615371) (lf 136354877866086) (lf 32437673615371) (lf 32437673615371)) (lf 4362575925) (lf 136903762026649) (lf 3522841)) (node (lf 864778000343957648) (lf 5436416071) (lf 106390194929471084095537232) (lf 3342667))))) (node (node (node (node (node (lf 1204359) (lf 3490127) (lf 1204359) (lf 1204359)) (lf 1008911880117485712) (lf 7047159881) (lf 15101305049)) (node (node (lf 43431850270727) (lf 3219847) (lf 43431850270727) (lf 43431850270727)) (lf 15906218125) (lf 113813078204559) (lf 925807)) (node (node (lf 15944596496403) (lf 133051511095326) (lf 15944596496403) (lf 15944596496403)) (lf 3825639475) (lf 6241820755) (lf 13872528070709319761976)) (node (lf 87421711769739) (lf 95507501207548606221221916) (lf 9150593986187843240136) (lf 3359007))) (node (node (node (lf 13355835527) (lf 3391835) (lf 13355835527) (lf 13355835527)) (lf 126455515504774) (lf 6107537483) (lf 127558852821190)) (node (node (lf 96217938927759) (lf 85771570872336) (lf 96217938927759) (lf 96217938927759)) (lf 792729753094504590) (lf 53331750363153) (lf 62129454063665)) (node (node (lf 17044108140551) (lf 1966192) (lf 17044108140551) (lf 17044108140551)) (lf 16443154581) (lf 9003002018649834406036) (lf 1711438234930479196)) (node (lf 8043618172539944263826) (lf 4228341791) (lf 14832853195) (lf 3309867))) (node (node (node (lf 2885902347) (lf 3457383) (lf 2885902347) (lf 2885902347)) (lf 15637881001) (lf 7315497035) (lf 136905372803303)) (node (node (lf 9346855575561) (lf 102264782405656) (lf 9346855575561) (lf 9346855575561)) (lf 62125695639569) (lf 132506252353737) (lf 64329148424243)) (node (node (lf 963853893275631750) (lf 131954281152576) (lf 963853893275631750) (lf 963853893275631750)) (lf 136902151184537) (lf 118211594469526) (lf 8658034785)) (node (lf 10551960982613777399830) (lf 1679561) (lf 6510321741) (lf 3359035))) (node (node (node (lf 24740957921293) (lf 3539313) (lf 24740957921293) (lf 24740957921293)) (lf 1417261) (lf 1695823) (lf 7449698347)) (node (node (lf 3422740499) (lf 119857237147676) (lf 3422740499) (lf 3422740499)) (lf 132504104607889) (lf 12470512453668838203410) (lf 8121131093)) (node (node (lf 7969822186296669536392) (lf 123159932829786) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 12550758555) (lf 123709622509781) (lf 3514795)) (node (lf 15101075615) (lf 127007486189767) (lf 6510338139) (lf 3195205)))) (node (node (node (node (lf 2617319431) (lf 3162451) (lf 2617319431) (lf 2617319431)) (lf 1482925) (lf 14564270279) (lf 1859683)) (node (node (lf 25840603750411) (lf 3441021) (lf 25840603750411) (lf 25840603750411)) (lf 26941189349391) (lf 114363102445710) (lf 909415)) (node (node (lf 99516071190675) (lf 105564793733166) (lf 99516071190675) (lf 99516071190675)) (lf 3825639445) (lf 5973385237) (lf 136905574121656)) (node (lf 120407060603027) (lf 103916399665309) (lf 9150593986187843141784) (lf 3490079))) (node (node (node (lf 13745036271623) (lf 3539291) (lf 13745036271623) (lf 13745036271623)) (lf 7046766631) (lf 6107521035) (lf 127008761233574)) (node (node (lf 113810124955787) (lf 102264245534736) (lf 113810124955787) (lf 113810124955787)) (lf 1450033) (lf 101553901283135817486237712) (lf 111225898279995991730552880)) (node (node (lf 47830836371463) (lf 113262180548666) (lf 47830836371463) (lf 47830836371463)) (lf 66524816023605) (lf 12617996333166656897094) (lf 1056879)) (node (lf 51129237069837) (lf 11806208975238779568176) (lf 14698504347) (lf 3408175))) (node (node (node (lf 10403029131) (lf 3342697) (lf 10403029131) (lf 10403029131)) (lf 3959791659) (lf 7315628109) (lf 136904835915945)) (node (node (lf 10035389090457605750792) (lf 119856968712216) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 106114751783085) (lf 8855378520966094717072) (lf 1666395641519685682)) (node (node (lf 48929945346057) (lf 119860592590926) (lf 48929945346057) (lf 48929945346057)) (lf 1116994424494424216) (lf 53332287348809) (lf 8657838145)) (node (lf 10671579279) (lf 1630279) (lf 6241755165) (lf 3522875))) (node (node (node (lf 112709673787531) (lf 3506547) (lf 112709673787531) (lf 112709673787531)) (lf 3288702989) (lf 61028331806791) (lf 1630363544824922154)) (node (node (lf 5570453523) (lf 133051376877596) (lf 5570453523) (lf 5570453523)) (lf 1466419) (lf 133605361361107) (lf 136905641320629)) (node (node (lf 32437539397651) (lf 136354072559706) (lf 32437539397651) (lf 32437539397651)) (lf 35738222026797) (lf 136904298930391) (lf 3326221)) (node (lf 12953297041) (lf 118211393151111) (lf 6376087639) (lf 3342661)))) (node (node (node (node (lf 2617434119) (lf 3359063) (lf 2617434119) (lf 2617434119)) (lf 56628003266567) (lf 15638077641) (lf 1892455)) (node (node (lf 43433863667727) (lf 3359103) (lf 43433863667727) (lf 43433863667727)) (lf 91277957943850287122137102) (lf 53331750412361) (lf 7449927727)) (node (node (lf 117110136316053) (lf 136351119769646) (lf 117110136316053) (lf 117110136316053)) (lf 12685058227) (lf 14832804051) (lf 1121530463204868280)) (node (lf 120407194820755) (lf 864795044787683484) (lf 51133398212635) (lf 3227941))) (node (node (node (lf 756688309946753158) (lf 3440993) (lf 756688309946753158) (lf 756688309946753158)) (lf 7046766601) (lf 120410416439435) (lf 62129454243881)) (node (node (lf 113811198697607) (lf 119856431841296) (lf 113811198697607) (lf 113811198697607)) (lf 26941189333009) (lf 123709085573321) (lf 132506990739664)) (node (node (lf 118207768879251) (lf 126456320278586) (lf 118207768879251) (lf 118207768879251)) (lf 66524279021593) (lf 119311441748167) (lf 909375)) (node (lf 10478164998020038606868) (lf 11806492703664705568816) (lf 53332555817037) (lf 3522863))) (node (node (node (lf 11476787339) (lf 3506539) (lf 11476787339) (lf 11476787339)) (lf 10994520702001000833034) (lf 13758980237) (lf 1080992019110232232)) (node (node (lf 11879456911) (lf 133051108442136) (lf 11879456911) (lf 11879456911)) (lf 132503030849705) (lf 63227757764691) (lf 134706483716307)) (node (node (lf 10330573028832560988180) (lf 133054732320846) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 32439015923739) (lf 66526426882073) (lf 3227907)) (node (lf 10671595665) (lf 56630687948871) (lf 121510733455517) (lf 3375425))) (node (node (node (lf 918820095555379338) (lf 3252619) (lf 918820095555379338) (lf 918820095555379338)) (lf 11879686315) (lf 61028197556239) (lf 7584194605)) (node (node (lf 10403111059) (lf 102265185058846) (lf 10403111059) (lf 10403111059)) (lf 1378164161628233746) (lf 133605092909203) (lf 134706416484532)) (node (node (lf 50031738724379) (lf 136354475212896) (lf 50031738724379) (lf 50031738724379)) (lf 4094124085) (lf 136903762043033) (lf 3211543)) (node (lf 15100747921) (lf 1035941177416278150) (lf 6376054815) (lf 3424585)))) (node (node (node (node (lf 11208302727) (lf 3490135) (lf 11208302727) (lf 11208302727)) (lf 127005338443943) (lf 8560262142083443769480) (lf 13208364209366475784230)) (node (node (lf 113809185431691) (lf 3473791) (lf 113809185431691) (lf 113809185431691)) (lf 97318524477583) (lf 62128917192781) (lf 62129856913457)) (node (node (lf 954862087519273109) (lf 1753174) (lf 954862087519273109) (lf 954862087519273109)) (lf 12416622741) (lf 16443449557) (lf 16242131130)) (node (lf 120409073868947) (lf 4362592315) (lf 12765570287405265141786) (lf 3162407))) (node (node (node (lf 1812045835) (lf 3539297) (lf 1812045835) (lf 1812045835)) (lf 15637749927) (lf 119860593516682) (lf 66528037642313)) (node (node (lf 7600842263877932630150) (lf 136349106503696) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 35737416605713) (lf 123709085573265) (lf 1085497268139327664)) (node (node (lf 118208171532435) (lf 117660629778496) (lf 118208171532435) (lf 118208171532435)) (lf 136902151184565) (lf 118761685926086) (lf 1056881)) (node (lf 1302559) (lf 12953526449) (lf 6241869901) (lf 3309875))) (node (node (node (lf 13624500363) (lf 3441009) (lf 13624500363) (lf 13624500363)) (lf 102816082649227) (lf 15906611405) (lf 7449976875)) (node (node (lf 14027202705) (lf 102265050841116) (lf 14027202705) (lf 14027202705)) (lf 132504104607917) (lf 63227757748243) (lf 2007157)) (node (node (lf 14563877015) (lf 126458199326806) (lf 14563877015) (lf 14563877015)) (lf 11584834533905444192282) (lf 53332287234073) (lf 3326211)) (node (lf 12953313433) (lf 12027664488512367419398) (lf 1008927827197329612) (lf 3506497))) (node (node (node (lf 17043571204107) (lf 3449251) (lf 17043571204107) (lf 17043571204107)) (lf 11879686285) (lf 100949364644900102929432590) (lf 7584194605)) (node (node (lf 14161240211) (lf 119857371365406) (lf 14161240211) (lf 14161240211)) (lf 133053390684339) (lf 1089990970819895442) (lf 66527500640313)) (node (node (lf 50029859659787) (lf 133057014022256) (lf 50029859659787) (lf 50029859659787)) (lf 4362575917) (lf 136904298930377) (lf 3244315)) (node (lf 1008893188419813520) (lf 5973286983) (lf 12987084341976450695256) (lf 3359055))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x244645c82bd1221 0x261615e82c9121d 0x261445582bb1161 0x1a2434589529157) (w 0x261e20a83cc930b 0x12324c4c4930919 0x244a4c5c491081a 0x2452489c9790d1a)) (q (w 0x244e48986890d2e 0x21024c6c0890529 0x22643c3498f9132 0x234a4c9c7d71323) (w 0x265e31989958ac2 0xed24ccc8990fad 0x158446a499b9326 0x12324cec98112e6))) (q (q (w 0x1f824cfc0ab096a 0x158446247e18ed2 0x26544b849a19256 0x18cc495499592fa) (w 0x269643f887c9347 0x21fc42f49a78fb6 0xb241db485f90fa 0x15d62ba83cc9353)) (q (w 0x242a4d5c8990f59 0x21fc41b49ad8742 0x180c4d8c87d135f 0x26d631987009367) (w 0x20ca4dbc0230015 0x225c39d49b99322 0x226444b49bb8ed6 0x26fe39d8833137b)))) (q (q (q (w 0x263c43c49c18c06 0x1a2431989b50c32 0x1f1e44c87c69387 0x187c423c765108d) (w 0x26f64de8878938b 0x26d64da86890e76 0x196a3d6c9990f59 0x8c24749c7847e)) (q (w 0x272e22889869393 0x226442d49cd891e 0xf324e8c897139f 0xf3225dc4b50976) (w 0x1d9c44049d3886a 0x275e3b4879093ab 0x21943b9c83d0ee5 0x276e450873a93b3))) (q (q (w 0x1e4439d87691145 0x1ecc431878c8f23 0x277e1e7849093bb 0x243a4f0c4ab0c05) (w 0xe7c48c490f874a 0x1a1c347897893c7 0x279e0c081c893cb 0xa524e6c9cd0921)) (q (w 0x23cc47b89e984a2 0xe841cf890c93d7 0x180c37f86ae93db 0x1f5c419885b076e) (w 0x256c1f6896893df 0x27ce25f848e93e3 0x1e4c3ddc8850f75 0x19624fac20905ee))))) (q (q (q (q (w 0x12224fbc4110c46 0x27ee25989f9886a 0x1be21d8c3730761 0xddc39449fd8642) (w 0x1ae21bbc73d0dd2 0xea4ffc6bd08b6 0x273c420401f803e 0x1c1c42f86aa9083)) (q (w 0x1a3c39e86730c66 0xfdc25983cc9403 0x27740e44a03881a 0x281e18a82fc940b) (w 0x822504c7c70fad 0x272a3ccc75b0f32 0x1fac1e249cb8a2a 0x97c005475b8eb6))) (q (q (w 0x222c44688348fd7 0xcee3e1833a9417 0x24723e1c0ad0015 0x242a506c90b0172) (w 0x1dac44447c38f86 0x28461cf83b4941f 0x1f7c509c83d1075 0x201250bc601142b)) (q (w 0x20f4403480590c6 0x1e1e5078786900f 0x1f62507c9b90c01 0xed450cc88b111a) (w 0x63c0c9800a9437 0x6340c8800a943b 0x288644c8824943f 0x1d9c3e64a239066)))) (q (q (q (w 0x289e44687c8944b 0x28944164a298f12 0x28ae5108888944b 0x2a516ca170769) (w 0x1fba0c2c185030e 0x28be3ce83c50ec2 0x1222518c4b70799 0x174c5184a3387da)) (q (w 0x227644e873a9463 0x14fa2bac56b0ae9 0x1d943d94a3589e6 0x28e6057800a946f) (w 0x69e0d48009034d 0x24820d4c4b10799 0x28f648f8a3b8bde 0x28fe0cb819b0015))) (q (q (w 0x1c124eac9d50e09 0x179c4904a41934e 0x206a522c9231487 0x29263c58a4790fe) (w 0x226440b4a4b8a66 0x1eda526c879102f 0x275440f47b78ed2 0x293e523880293ab)) (q (w 0x24aa528c25b0551 0x294e491891f0aa2 0x222a52ac8171065 0x1d9c3c74a57911a) (w 0x29662bb87108f1f 0x1d9e3b3883b0c01 0x296e1c482d50421 0xaa252ec2cf0421)))))) (q (q (q (q (q (w 0x6640054a5f8172 0x298e3f283c494c3 0x29964a3868b1279 0x1d8610487610f39) (w 0xc3e1e2830f0fde 0x8223cec2d514b9 0x14f424847958f2a 0x6640ca800a94bb)) (q (w 0x29a650a83b494cf 0x24c649a85e91261 0x664535c0ad03a5 0x246c1d08a0c94db) (w 0x29c653381d294df 0xf02539c0b903a5 0x282c3024a7585b6 0x29e617c800a94ef))) (q (q (w 0x1ffa53dc5e90c01 0x29fe4198a7d9132 0x22344134a8188fe 0x252a542c8191507) (w 0x245a543c7430e7a 0x1cfc39e898105b6 0x2a2e402878c9513 0x2a363a0873d12ed)) (q (w 0x2a3e48384db11fd 0x123c24480590175 0x14cc0e588fc9523 0x1d8c3b2881b0f1a) (w 0x72a3d8c7b10f66 0x69c03047b39496 0x24320d3c4530ba6 0x23da479c8f3074e)))) (q (q (q (w 0x23ce47983a9074a 0x25a2486c6871209 0x23ea549c97b09b6 0x266444b4a958d22) (w 0xe0444bc73b076a 0x1c7438d8a8e9333 0x250426d8948951f 0x2a5e38e871b1293)) (q (w 0xaa254cc611120d 0x2a760588a9b84be 0x1962501ca030d79 0x2a7e35d86b9082e) (w 0x72a450c83d1141 0x106c35e47918f22 0x11442684aa1882a 0x2a8e2478491082a))) (q (q (w 0x2452552c76510c1 0x259a553c6870d26 0x107a554c8e90b82 0x1342555c4b90c92) (w 0x248a556c3c90796 0x22644284aaf8bd2 0x1aa442f870690a3 0x2ac61f8848e90bf)) (q (w 0x2ace1bd825106b9 0xd361a8820d0699 0xd46105820f069d 0x21b255ac2b9076d) (w 0x114421e486d90fe 0x21a644c8868956f 0x1a1244cc6710d71 0x2ae635e86b908b6))))) (q (q (q (q (w 0x196435e4abb848e 0x1a141e3845b157b 0xfbc2474abf953e 0x2abe557891e9583) (w 0xeca561c24105d1 0x13a41e64ac59432 0x248c2f688f4958f 0x2b2e05a8a389593)) (q (w 0x223a566c8790e0d 0x1d8e43e872b0ec6 0x2a567c5eb1239 0x2b4e0a08ad1827e) (w 0x217a56ac493091d 0x1cd439886730c66 0x1c9c52b887a90bf 0x22143a84ad78e06))) (q (q (w 0x824001879315b3 0x2b76370890895b7 0x1aea56fc88d10d5 0x94414c4ae1855e) (w 0x21ac446884295c7 0x2b963eb83b490d7 0x1eb614a87ad0769 0x1cd439882b906e6)) (q (w 0x1d440014ae78e72 0x10341fc47518ea6 0x1400481468ea7 0x2bae2b0860495d3) (w 0x123a42eca5710b9 0x1b843674aed8056 0x12443a9848c95df 0x2bc613b82648ea7)))) (q (q (q (w 0x1ebe3e4888d0f5d 0x1f261568af10555 0xf02579ca0906b9 0x82c10682e30736) (w 0x24ec128891695eb 0x2b3e567892295ef 0x1f3a57cc4b90799 0x19c439647698ed2)) (q (w 0x2bee1bd88e68f9f 0x2bf62e5837b0e55 0x222257fc12103a5 0x26c43834b018f8e) (w 0x2c1631987069607 0x1f723ffc9cf0ffd 0x92c15647658eca 0x1d963b28860939f))) (q (q (w 0x2152430c0b30015 0x1f2e3e58b0790c6 0x2c2613c827d0551 0x19b2585c2390551) (w 0x22344294b0d84a2 0xd743e5866a90a7 0x2c3e28c84fc8f97 0xc02588c4b9091d)) (q (w 0x4d40054b138636 0x1da41ac4b158272 0x2c661948210962f 0x1ada565cacb159d) (w 0x22144074b1b8ce2 0x22143fc480f8fca 0x28c62e88a308ff3 0x18aa58ec4bd0c19))))))) (q (q (q (q (q (q (w 0x1cc44d44b1f8c62 0xae445d49a98e72 0x155c3834915922a 0xa2c15d89149643) (w 0x245645589149647 0x1cb2582c7311609 0x148408f4b258ce6 0xf32593c103063e)) (q (w 0x151c2a183e50ace 0x15b41f285449653 0x183424185449657 0x2ca41e685150a2e) (w 0x19cc3564b2d9656 0x211643f8844965f 0xf32598c3ed0921 0xdec4704b338ba6))) (q (q (w 0xa40168546966b 0x2ce628e83cc966f 0x122259dc0b90919 0x83c1764b3d87ca) (w 0x1aec1218658967f 0x15b41e64b418d6e 0x151a5a2c5671687 0x15fc1e64b4787de)) (q (w 0x2b863388ae09693 0xf325a5c3170601 0xc8437b4b4d8a2e 0x2cca5a7c70d0e2a) (w 0x155c3824b518ba2 0x1ce439a87ca96a7 0x297652e85b08f97 0x2d5631886df0e19)))) (q (q (q (w 0x195a5abc6310e29 0x2d663868711048e 0x6a25adcb070cd9 0x2e424841a9896e) (w 0x2d7e25e848896bb 0x2d8648e85f11241 0x1dae3b588890e59 0xf140018ad90fc9)) (q (w 0x2b6619286f88fcb 0xf325b1c2410421 0x9443e54b65898e 0x24742fa891e8f97) (w 0x28be517820896cf 0x1cc433985c10e59 0x2dae20783f496d3 0x178a534ca690bfd))) (q (q (w 0x21922f0c5e10796 0x9400545e3907a 0x91c3884b6d80aa 0x2244564b6f8e1a) (w 0xaa25b9c90b16e3 0x4a40e34b7585b2 0x22343c44b778bee 0xd6c51481c896f3)) (q (w 0x1c125bdc3a706e6 0x1b844dec73b137a 0x26fe4df85fe96fb 0x16645bfca831135) (w 0x1d042dc8b818e76 0x10ac3f24b838bce 0x103431644238846 0x28a41ae4b85882e))))) (q (q (q (q (w 0x150a5c3c16b16ee 0xa141084b898ade 0x1d0c1c083b29717 0x1d2452083b2971b) (w 0x2e3e22f86849483 0x2e4633783570da1 0x1dae2cc876b1049 0x1ae2412c4db123d)) (q (w 0x19cc3344b9385c6 0x104c01d4b958d0e 0x91612280218042 0x180a209c6470d79) (w 0x71a5cbc53314aa 0x209a5ccc181074e 0x15ec1e6482796f2 0x18c435e457b8b02))) (q (q (w 0xedc3838581855e 0x15e45a44b79866a 0x2d962618b649693 0x2e6e214816d0b39) (w 0x1af435b8281171d 0x2154431882a973b 0x2156214866f0b32 0x87c005825b0421)) (q (w 0x1a041e648638442 0x71a5cfcaa10d72 0x1c1a5d0c3a702d6 0x18cc4d9c5611366) (w 0x4a42a98a4a9747 0xfb42a34ba596ee 0x2ea62dc859c974f 0x1232585cb0b0559)))) (q (q (q (w 0x17fa5d5c05d00aa 0x2ebe2cd8bad9446 0x20b4365883d10dd 0x178e2f1883a9763) (w 0x20ee51f8ad303a5 0x2ece31a84a50d51 0x189c317823f0445 0x206c4d785fe976b)) (q (w 0x14c452481ca9037 0x2ede24c86a8935f 0x180a525ca4b038d 0x228440f4bb9892e) (w 0x226c39d48a18e76 0x2ef62e589be9777 0x226a5dfc5b9137d 0x222e39d888b111a))) (q (q (w 0x1fbc1e2489b8e4e 0x2f0644487288fdf 0xecc5e1ca190e59 0x1ac43864bc586e6) (w 0x1aa44208618978f 0x207e41e881e9083 0xd7c5e4c7691145 0xac2a14bcb8e76)) (q (w 0x9c2444bcd8a7e 0x8c2484bcf891a 0x2f4e5a383ef17a3 0x2f3a5eac37b06b5) (w 0x21fc4144bd7897a 0x152438a487d90fa 0x2f341fb853e97b3 0x12245e783f897b7)))))) (q (q (q (q (q (w 0x18044dc81c897bb 0x2f862b78b5897bf 0x18025f1c56f0c19 0x2f9e2cd8be59446) (w 0x2fa622f845b0c19 0x14c24e8c9d10e75 0x1c525f5c837148e 0x2fb632786290476)) (q (w 0x8423f4c7e90789 0xb41fa4bef8682 0x18ba5f8c6270c52 0x271c3174bf387e2) (w 0x191c38649c78c4e 0x2fde419860097eb 0x195a5fcc18106bd 0x1b7c3954bfb847e))) (q (q (w 0x2ffe0c0859c97fb 0x30062998a550bf9 0x1c023f6c7ed0789 0x21cc3754c039362) (w 0x187c117864490e7 0x15bc5ed422f8c32 0x11f453f8600980b 0x108a604c08b180f)) (q (w 0xf12211c4dd09aa 0x2a0430144d5901e 0x203e41e882c89bb 0x2f6a416cbc90e75) (w 0x20b41ad4a818ace 0x1cec5bf859a905b 0x2f2607c800a96ff 0x1ada605c3ed0a7d)))) (q (q (q (w 0x22c0e44c0d8c8e 0x30461e7847e981f 0x2a1a00fc23d003d 0xeb448a4a899512) (w 0x2b662918ad8922b 0x2e62555c3e71555 0x179c5d44b998be6 0x27863a589e09753)) (q (w 0x270a1d8c39f0761 0xcd448d49c38e8a 0x23ce47989ea9827 0x2e5a0d3c5dd034d) (w 0xe9c5c349eb8bd2 0x29a63a78a68970f 0x2e925cbc5e7177d 0x17a46004ba58bda))) (q (q (w 0x21063448840977f 0x26625d7c5e7175d 0x1d1c5d149998e86 0x2f161cf8bc49747) (w 0xa4f7c74913dd 0x1d7c001475d8eba 0x1d563aa80028ebf 0xa3abc7570005)) (q (w 0x1e4c10440038eb2 0x1e4e3cb82088eb3 0x9d2104c79b0411 0x1f4c1d542758f56) (w 0xf163f383c48757 0x144a205c7f70815 0x228c39d4513902a 0x1cee44f873a8f2f))))) (q (q (q (q (w 0x9d23c0c88d0f01 0x22342894275911a 0x1dee43f877a8a27 0x1e0a205c87f0815) (w 0x1f8c3ba4783907a 0x1df63f1877c8eeb 0x1fc23c2c7e30f09 0x22143cf479b910a)) (q (w 0x1e8e44287a28f3f 0x1e523aac8870ea9 0x221c1e24795910e 0x1d5e43b8756878b) (w 0x1fa23c9c8770f25 0x216440647ab90ee 0xe42c80028fa7 0x1fb23aec8310eb9))) (q (q (w 0x1f543b747e39062 0x1ea63ea87a88edf 0x1d7a3e0c7d50f81 0x8fc4fb475f8faa) (w 0xec63a183b08fab 0x69a3f3c3a51565 0x1d045cb41a788c2 0x1fb6229860c8fd3)) (q (w 0x12023f8c3cf0911 0x20142cf85350382 0x227439d8a83148e 0x2a0c40047f79776) (w 0xa041058abc901b 0x20c65a088158d0a 0xeca41ec17717a9 0x117c35d485986e2)))) (q (q (q (w 0x28ba43fc3bf10ef 0x18ec51748858806 0x26ec3eb463b8c72 0x22364e886ac910f) (w 0x227e16f82e30421 0x1202451c43317b9 0x2a2c0e449f7949e 0x2ace542859e949f)) (q (w 0x122455ec0590879 0xa043424b97891e 0x1d7a5eac6b70d7a 0x72c600c12f025a) (w 0x305e1bf8760982b 0x1cb460cca2b0b39 0x306e1bd85c102ee 0x2e6a60ec6ed17e9))) (q (q (w 0x155c5bc4c1f8b82 0x308e55286ac9843 0x13ea612cbc30769 0x21743944c2781f6) (w 0x1cb43c381c89853 0xedc4d387068f0f 0x1adc15786311857 0x93c4fa4c2d8d76)) (q (w 0x293e527847c985f 0x293a618c0070355 0x2e72527c08b093a 0xabc6124c338c8e) (w 0x191c35b86bd0ce2 0x2236339888c984b 0x10c261ac27d05d1 0x15e460e4c378096)))))))) (q (q (q (q (q (q (q (w 0x276c3c781c69873 0x21c1ed847e9877 0x20342cc4c3d8d2a 0x31063f083b2987f) (w 0x14c2621ca2b0b35 0x155c094859b150a 0x22243954c4589b6 0x19cc214876a988f)) (q (w 0x31261a282108ed7 0x221c1d94c4b867e 0x313e33886ba989b 0xdec0bb8c430e55) (w 0x1b2c33087269887 0x1202330ca570b32 0x1f841dc4c51900a 0xfe42474c53912a))) (q (q (w 0x315621e8059000a 0x1cac41e86c70b35 0x1aa43ff84788d8f 0x286c395483d8d16) (w 0x1b842e083811437 0x31663208a2e98af 0x1c1262dc1210a89 0x17041c087638ec6)) (q (w 0x1b7c3654c5d8dc2 0x1d7c4274c5f8c1e 0x1e544258642909f 0x19a4583881c98c3) (w 0x10a41eb86110a5e 0x17046214c6389b6 0xe4e1c982109887 0x319633f867d145d)))) (q (q (q (w 0x319e19a83731481 0x1aa2634ca3f0b61 0x19cc3544c6b93a2 0x1d7c3fa83e098db) (w 0x31be3238bf08feb 0x1b1a638c4d30a85 0x1aba363c5c102ee 0x31d61db8c738eca)) (q (w 0x166a639cc730769 0x166263bc16d0b82 0x9c2a34bb19762 0x135626a84e498f3) (w 0x2e0634884291701 0x150a321c2350c85 0x19cc3934c7b8276 0xf3c269853e98fb))) (q (q (w 0x3ec27f4c7f8b32 0x189a640c5450a7e 0x32161f58c838c92 0x1c0439386311635) (w 0x321e1f586269637 0x3226208840d0d6d 0x11e2645c2e70d79 0x187a646c449088a)) (q (w 0x443af4c8f8432 0x324623f8479008a 0x14cc07484e71026 0x115421d44e78a5e) (w 0x1c0432187049927 0x325607d800a8c87 0x138a64bc18f0015 0x326636686cb01de))))) (q (q (q (q (w 0x326e22784450cd1 0x32763958a0b0bfd 0x327e1d98a150bfd 0x31f2650c2390445) (w 0x10443144ca38dc2 0x2fac2ff4ca58c5e 0x329e1b88a6897d7 0x71a654c3f30a89)) (q (w 0x1f5c1db4a0f941e 0x32b609b800a9957 0x221c508413d827a 0xb41114caf86e6) (w 0x32ce09485329963 0x1caa65ac3d70a5d 0x10346404cb78dfa 0xfac6404cb98792))) (q (q (w 0x19245ea4cbb8792 0x4846384cbd878e 0x295c4d28b1a997f 0x2a2e545847c9637) (w 0x175e2ec85d70799 0x1cac19586df0e1d 0x20d43f08a570766 0x30942498601107e)) (q (w 0x33060a08544984b 0x276a612c6471849 0x1c8c33447678ece 0x331629b85b09987) (w 0x1804663ca0b0e59 0x189a664c5cb06f6 0x1c42658c6291962 0x4041804ccb8a92)))) (q (q (q (w 0x151403e8c10999b 0x2fb46584c1183a6 0x137c0968534999f 0x334e32883cc99a3) (w 0x33562b985690799 0x321a66bc64d0c4d 0x103c5f84c878c9a 0x15f41e64cd98c4e)) (q (w 0x148c5a745858b0a 0x147422c898699b7 0xf243288b4e930f 0xd261a4821099bb) (w 0x72a66fc3470e29 0xeca0a7c0cf029e 0xdcc5084ce186e6 0x11a46618c9899c7))) (q (q (w 0x27aa234c22f07ae 0x105c5a74cc38252 0x1e8c12b4ce58792 0x21b436547a38eb2) (w 0x18c43134ce7913a 0x33ae19286f699d3 0x33b6228845317c5 0x33be32b820d0ded)) (q (w 0x32d2678c37314d1 0x1a544508cb589b6 0x33ce24986ba9143 0x309267acac50e55) (w 0xe541c94cf786e6 0xe5624c8c6c8727 0x1fc267cc38b0781 0xdec36347f18842)))))) (q (q (q (q (q (w 0x33ee21084888d8f 0x288429787f10b31 0xfb431347f1902e 0x12242078bdc99fb) (w 0x3406308861899ff 0x1ee2681c6f10e21 0xb3616687b98f2a 0x27261f789c90a89)) (q (w 0x2a682c5190799 0x277a683c0a5013e 0x18024efc53500fa 0xcac3894d098956) (w 0x4e400547138dbe 0x34362f186ac9a17 0x641f04d0f8c02 0x20da1f0c5310a5e))) (q (q (w 0x2c6e2ff88351636 0x34461e483e51901 0xeda689c0570919 0x1caa34fc7070d3e) (w 0x4440814d159416 0x3466370872a9a2f 0xf7a4d8c9b10bfd 0x186c1e2801b0fe6)) (q (w 0x34761e287f29a37 0x347e16082c50ec1 0x27d23f8c4db0fe1 0xf3c30c4d21860e) (w 0x21ce3f188729a47 0x1222692c4531671 0x115435b4d278822 0x12cc3238a331a53)))) (q (q (q (w 0x34b629b84889a57 0x2f5257cc4b315f1 0x34be1e684b90ca2 0x150a698c4b91679) (w 0x90435e4d3389ee 0x28cc55e848e9a6b 0xf2c2c34abd87da 0xddc17b4d37878e)) (q (w 0x199c32e87bd06be 0x4bc03f859d0006 0xd621bbc9e70302 0x34e61b9872d0cbe) (w 0x205269dc3e5172d 0x34a45ea481588aa 0x205640a8b409a53 0x2d3269ec4210921))) (q (q (w 0x1ef417a4b4d88a6 0x1aa42f186029a7f 0x350e2a886029a83 0x18646a2c63117a9) (w 0x123c24683cf0866 0x151c24385b09a8f 0x352e20286189a93 0x32c26a6c3f10921)) (q (w 0x145427f4cb18c8e 0x151407d8c0a9a9f 0x3dc5d34d5187da 0x106c4e34d5381fe) (w 0x300c3014d558c4e 0x355e19082109807 0x1d7a6acc81f10dd 0xf9c66b4d5b885e))))) (q (q (q (q (w 0x1c1c35383b699af 0x284c4d287d70c06 0x1a9e4ed889d1376 0x14c26aec5e30d5d) (w 0x136c2974d5f89b6 0x358e31986ae9ac3 0x29026b2c4370015 0x21f43814d678dc2)) (q (w 0x4a426d89ae90fb 0x16645428534935f 0x2896512835c9ad3 0x189a6b5c76906b9) (w 0x1c645a74d6d8c8e 0x35c61a287149adf 0xf026b9c52319d5 0x331c2ff4d75855e))) (q (q (w 0xe241084cc78b96 0x35e628f86f69aef 0x34344f04d7b8e1e 0x172c64e4d0d8956) (w 0x35fe0bb859a9afb 0x247a6c0c0291929 0x2b242f481d30282 0xaac4854d839246)) (q (w 0x361e2e588dc9b0b 0x2472279c4f31251 0x362e21b8d898d22 0x33c26c6c6991239) (w 0x143c1874cf18b72 0x6dc118826f089a 0xcd4495426f8372 0x113609d88c4861f)))) (q (q (q (w 0x143e2dc8a1719c5 0x24ac52985610899 0x12d421e444d8bf6 0xdec39644b58922) (w 0x151428a89cc942f 0x24aa6c7cb4707de 0x19046324d918ac2 0x1a1c59746418c7e)) (q (w 0x2f0e5e18ce2965f 0x2cba6c9c3350771 0xcd464f47658eca 0xe3c1084c9f8ac2) (w 0x5f43af4d958722 0xdf41d94d9782f2 0xc443954d99865e 0x338a6cdc37d0766))) (q (q (w 0x36761b98af395e6 0x176e2ee85db0799 0xcb41d94d9f8c1a 0xad41044da186da) (w 0x92438a4da38562 0x2372122c021048a 0x369e2ee8da58702 0x32826d4c49b1159)) (q (w 0x2a84650c025053e 0x18b43438927139a 0x2474207841b0792 0x36ae34789250d22) (w 0x249c35e8ca10c59 0x123c34789250d0e 0x35f26d6c691123a 0xa140de88dd06f6))))))) (q (q (q (q (q (q (w 0x1a1448c86e1050e 0x1474290871d0b5e 0x1aec22a83cd172e 0x1cbc2a4862f1942) (w 0x123c2448dab0e6a 0x191c4958691123a 0x249434389271b5a 0x248c30a89290d1e)) (q (w 0x40c10782fe850f 0x1c742d781490d0a 0x15ec5a285210a2a 0x1aec22a83cd172e) (w 0x1854143862f1942 0x249434389271b56 0x2dc0058a0d0d1e 0x122402c86931216))) (q (q (w 0xa1e348891d091e 0xbfe1e58719172d 0x30b41998c2f1b39 0x1aec15787370e5e) (w 0x1c6c48c818116f6 0xb6c108891b060a 0x115449086bb05a6 0x1b0417f83cd0866)) (q (w 0x191c325892b050e 0x23d400580e31b5a 0x16403e8a0d016e 0x1cd42a48489091e) (w 0x249c349890b1b56 0x247434789250d0e 0x16e458d42878d22 0xbfe39a872f0dc2)))) (q (q (q (w 0x33a22d7c5bb175d 0x28c1554b1b8c1e 0x30be301892296f7 0x143a674c2dd0551) (w 0x2ac4854d9d8572 0x24ac37087009b5b 0x185431386310c8e 0x1a1c493872f1252)) (q (w 0x34f26d7c68f124a 0x24644f38bff00fa 0x1cd439b8daf0e36 0xaa26d8c691123a) (w 0x2dc0054db385a6 0x16e46d84db58162 0x20cc5108837134a 0x1cd4301883f13ae))) (q (q (w 0x12f449184930e5e 0x24741438687124e 0x364a6d8c5490d22 0x6f449587e106d6) (w 0x81c66a891b107e 0xabc16d8603118a 0x74c154815f028e 0x2402e805f00a6)) (q (w 0x28345ae843d000a 0x15242c98db111ea 0x261c24987350e5e 0x248c26086931216) (w 0x12cc1e68521097a 0x1a4448e8687124e 0x74a6c9cdab050e 0x36ba6d8c197026a))))) (q (q (q (q (w 0x180c41b89a50e32 0x12f449185490e6a 0x364c49084930e5e 0x1a1c4938691123a) (w 0x2c42484287850e 0x172c653891a9b27 0x237448c82af05b6 0x16c0c981a10552)) (q (w 0x248c1e685150b62 0x1cdc2a484bd0966 0x12344c38dab0e6a 0x1a1c4934ca78162) (w 0x13ea653cca71b5f 0x143c48c4db78a2a 0x205c6b089290e36 0xb6c48d86031066))) (q (q (w 0x124c1e782a9055e 0x23142be892a9b73 0x23d40748cc306ee 0x288452b81d30a5e) (w 0x4844eb8769102e 0x2efc41f8833106a 0x1c7c2dc86c10bfa 0x1cd439b872f0a92)) (q (w 0x24644908287079e 0x36e412f805b06ef 0x1cbc2a483ed123e 0x248405882870e6a) (w 0x22b425e89230926 0x36ac25983cd0982 0x2c2c11282ac8afb 0x330e3478924977f)))) (q (q (q (w 0x2c42468daf0afa 0x188c5ea457d994e 0x249c49282ad194f 0x10d402f86870d1e) (w 0xa1c058857d0906 0x36ee349890a8afb 0x16e42fe457d8afa 0x23726dec7350e5e)) (q (w 0x32cc4624dbf8b82 0x15245a2857b123e 0x32ce14383cf0e6a 0x1cbc3968ae10769) (w 0xb41564dc18e6e 0x371616488ac9b87 0x4a446e81ed1189 0x1cdc0e481cb02d6))) (q (q (w 0x197c3944dc78e6a 0x24ac1bd86e106ba 0x5a40c7858311ba 0x134c09485b1118a) (w 0x295c523852f0a66 0x371c3c4878b144e 0x1cd439b872f0a92 0x2c1f6891f079e)) (q (w 0xa1c347892507e2 0x246438c89290afa 0x242c59d88f50e3a 0x12f4246807d0d26) (w 0x2cca6e3c687124e 0x188c3e44b338a3a 0x121c2198dc997aa 0x12f438e8b331b8e)))))) (q (q (q (q (q (w 0x242c2be82871b56 0x249434389270d26 0x37244854dc78d1e 0x249434389270d26) (w 0x120c243857d0d1e 0x34526e4c433050e 0x1c746e44d158dc2 0x27fc65086289b93)) (q (w 0x161c2598647091a 0x1a1c4938dab079a 0x1c6430a8dc707da 0xa1c34789251b92) (w 0x24ac52b8d189b97 0x23142ff8585106a 0x23745d285cb06f6 0x5a40cb818f11ea))) (q (q (w 0x372c1e585150b62 0x1c6438e89291232 0x1cdc39785491b92 0xfb448f83cf0e6a) (w 0x1a3c49283f10016 0x371c491857d050e 0x261c6198586974b 0x36ac6e38ba50a3a)) (q (w 0x24941f68687124e 0x2b925d2c2870d1e 0x72448d89911b4e 0x1f415782db02da) (w 0x177424686bb11ba 0x2cec47a8c0d0b0e 0x261c1e6845f08a6 0x1cd439b872f0a3a)))) (q (q (q (w 0x249c349890b1b56 0x1a3c49283ed0d0e 0x161e5d28921050e 0x134c36f82fb0db9) (w 0x358429787011252 0x1f5c3ed8817134a 0x2b941c083b495cb 0x188415782d30422)) (q (w 0x1adc35d86310c96 0x17043c34ae5879e 0x1154246807d0702 0x23740b68ae50ce2) (w 0x7e40f688f51236 0xf2c69b858d03c2 0x1cd439b872f0a92 0x249c349890b1b56))) (q (q (w 0x2c1f6891f0d0e 0xa1c347892507e2 0x24ac5d289210afa 0x1f8443c8c208f0f) (w 0x15ec4108817118a 0x249c39b872f1966 0x24941f6891f0d0e 0x2cec47a82870d1e)) (q (w 0x242c5d2857d087a 0x9941524ae58d26 0x20d452b8dc09843 0x1cbc2a485b90bfe) (w 0x248434389270e6a 0x16e42ff4cb3974a 0x248c65987df1426 0x1cd4397854915ca))))) (q (q (q (q (w 0x1a12659cba51242 0x1aec31182a504f6 0x24626d3c2db0d7a 0x1b7438d82ef1a72) (w 0x205c52b8d611252 0x20fc41988350ed2 0x1af431085b90bfe 0x1cd439b872f0a92)) (q (w 0x247c3438927079e 0xa1c347892507da 0x145428f8ba51242 0x34e416986849a73) (w 0x369c48d8dab079a 0x1a1c493868f124a 0x34e614386931216 0xca417f82fb1251))) (q (q (w 0x192c169832b0422 0x34e435b86bb185a 0x2b94659892306d6 0x2c39b872f0a92) (w 0x14845d2892107e2 0x246c6d583cd0a3e 0x249c34789251b4e 0x15f4349890b0d0e)) (q (w 0xbfe4958787050e 0x3f415586250db9 0x1c6c6dc837715e2 0x20cc40b8d611252) (w 0x1cd439785491b7a 0x247c349890b079e 0x24941f8800b07da 0x2e94490857d0d1e)))) (q (q (q (w 0x248c14384850926 0x147c26088ad097a 0x249c25983cd0a2a 0x6f207ecdab0d0e) (w 0x43c48c88dd031a 0x162467b836b0702 0x1cbc2fd85b9184a 0xfb46d587350e6e)) (q (w 0x2e94490857d0016 0xfc416b82110b0e 0x118c1e582d3050e 0xb6c48d8c0d17aa) (w 0x1a3c49286470d7a 0x1a4c48580fd05fe 0x1eca1bbc687124e 0x1234462807d0252))) (q (q (w 0x23d41bb89230b06 0x30345ea84551676 0x247c07e82ff0c8e 0x242c493892507da) (w 0x152434986870d1e 0xa1c1e787350e6e 0xa1e16e82aa81fb 0x18a207ec0fd1b11)) (q (w 0x19c467942ff843e 0x295c50987270c0a 0x123a1bbc87b1102 0xac1fc45218172) (w 0x161e05388ac8afb 0x842302c515184d 0x1ae4493478785ae 0xf5c4fb8cb48f67))))))))) (q (q (q (q (q (q (q (q (w 0x136c5598cb493ef 0x167c542852e9567 0x162c1e4858e950b 0xe8c3a789da8b17) (w 0x2b9611f82248b1f 0x2e960ec8d870c01 0x35da613c21f0549 0x11f448e4cb38716)) (q (w 0x1ce439b807d016e 0x22b424d8922996b 0x28340538da89a73 0x5dc3f34d779216) (w 0x249c24e88ac9b0f 0x5b42f981c89b4f 0x36ae1f383cc9b53 0x1f2a6dcc0bb0919))) (q (q (w 0x2c0459247cb86f6 0x123a6e0c37b0fce 0x2c926e3c3ef014a 0x1d253bc4ab14ee) (w 0x372635d846504fe 0x2d6266dccdb0e19 0x1222677cb4f19de 0x21ac3654dcb8972)) (q (w 0x1fee3c987fa90d7 0x373629f8d810a89 0x373e10582d3153d 0x1aac30d828d0cd5) (w 0x1cc45528847160e 0x1edc14a4dd18e6a 0x1af44ff84cc9ba7 0x4fc0cb81d29bab)))) (q (q (q (w 0x37666a785449baf 0x1f226edc43509a1 0x9926eec0050052 0x1f245df82250416) (w 0x123a6efcbbf00b6 0x37865ae8ab7956e 0x272e24789cb0a89 0x378e1f78b4716ba)) (q (w 0xfda6f2c67b0e51 0x151c2a18de7881e 0x37ae1358ada9bd3 0x1d96164876519c5) (w 0x16c26f6c64715c9 0x1ad44b04def8876 0x246c30a87650c52 0x22d449881df0e32))) (q (q (w 0x17a4398814707f2 0x124c00481d31246 0xaac06f8b5d081a 0xab412f84371676) (w 0x24c65648acf0172 0x134416d85d7040d 0x4ec29e85b108b2 0x74c15580df1262)) (q (w 0x2d7459d840d0172 0x24c65648acf086e 0x2494493833510bd 0x246c495844d118a) (w 0x336c35c839b0782 0x83411d8b8f0bae 0x1c742d8825b0536 0x14ec5df8ae5044a))))) (q (q (q (q (w 0x4ec38c83ed0a7a 0x103424980b903a6 0x247c21b8b5d1676 0x2b3c49185e91262) (w 0x20ec557485f9592 0x2b2456780b910be 0x2b3c56480b91b06 0x2d1c2d58b5c9077)) (q (w 0x2c6ee8aaf07de 0x20ec0ce819b032e 0x16ae5648acf0172 0x20ee05c81411bc5) (w 0x248c2f385ab1241 0x217e16d82068b57 0x17c11283ed16b9 0x2e415582a90476))) (q (q (w 0xfb402f8bbe9263 0x1512557c48f091a 0x360e1f78b470a2a 0xae44b984c11171) (w 0xfb43174ddd8576 0x37c61f583cc9bc7 0x2ed26f9c13f123d 0x28fc5214df587da)) (q (w 0x2b6a51fc9231592 0x22ba521c217042a 0x363c51f4df7857a 0x1aaa51fcac9039a) (w 0x1c4431886df1852 0x34741ef4c298e2a 0x347622c84d087bf 0x2974248848d07ca)))) (q (q (q (w 0x158419a8a009bf3 0x37f638e89189bf7 0x179c4908731178a 0x30a25e2c5b30ce6) (w 0x24641b984910a76 0x24ac5e2832b0e3a 0x1cd439882bb1bf6 0x179c490843714ba)) (q (w 0x78c6fc4bc58ce6 0x231421b8bc51236 0x4fc09d81410016 0x248c2f389210d36) (w 0x2b2451f85ab1216 0x2f165648a3f03a6 0xa4a6fccadf0d9d 0x35945984dfb8f6e))) (q (q (w 0x375c0a089251bff 0x2f145648a3f03a6 0x272c5d34bc5948a 0x27324e5c3ed1662) (w 0x33e2700c5150a6e 0xbc456d4e0385be 0xacc15b808501d6 0xa4c14c87e706b2)) (q (w 0x187c42487b70ed2 0x944308837b115a 0x246449488dd0982 0x1ce44858927124a) (w 0x4fc0a08dff0e6a 0x175c01e83cf0e32 0x16ac5e2871d091a 0x291451f8a5d1592)))))) (q (q (q (q (q (w 0x2b6a042c49107ca 0x19ac07582f10cf6 0x1da442987e706b2 0x1cd439c88491086) (w 0x2baa159c37b04a2 0x18c466d892b1a2a 0x18441bd82b30c32 0x24a446e8217042a)) (q (w 0x242c49288c51232 0x16ac39a87311246 0xf42eb80850b66 0x4fc0a08dff0276) (w 0xf3c38c871d1592 0x124c248853b07ca 0x28fc5228a5d091a 0x2b2409f81410016))) (q (q (w 0x291409f81411aca 0x2b2451f81d31592 0x106c2088544810b 0x2160428ace842b) (w 0x2dbc18e83bb0695 0x9c6f342b38e22 0x18ba15bc5470a86 0x1c0a421c025004e)) (q (w 0x374c4244a3f8dc2 0x2b2456580849093 0x18bc27b861494bb 0x2b9a565c3ed174e) (w 0x212430c4ae784a2 0x2e7435d8631055e 0x23741bd8a77124e 0x175c128861108be)))) (q (q (q (w 0x24644948923079a 0x1cc448588ad124a 0x1f42d587350e72 0x16cc38c871d0152) (w 0xf3c0e78d490a3a 0x2b3c2a3848507ca 0x297427a85430a92 0x2914564808503a2)) (q (w 0x2c27a8a448b57 0x2bc0e885ab174e 0x2b240428acf016a 0x21649185e9123e) (w 0x123a1f4c3e91621 0x16ae25c8bd50822 0x1d8a424c6470c51 0x2ac23b1c6e10ac2))) (q (q (w 0x202c2564a45816a 0x114c21e44ad878a 0x1b2c18582f49017 0x2c8252ec6110da2) (w 0x10441fc4a778e62 0x2b3e20783f89593 0x155c1db89a71609 0x2bae39c8731066a)) (q (w 0x2c46032806715b5 0x1ada590c6110d99 0x25c4544bc58ca2 0x2244594d15811a) (w 0x1aba68acd1511f6 0x15bc4914de7893a 0x38164d6891a9bff 0x35063a584991a81))))) (q (q (q (q (w 0x1e42703c3a911e9 0x5ac4714e09812e 0x3502705c92f11f6 0x5ac4744d418d16) (w 0x383e2e585fe9c1b 0x11f2708ce071215 0x1d2c5db4e138932 0x2c5e58b8796976f)) (q (w 0x25c47c4e1586e6 0x2f942ce4e17927a 0x2f9639c87330b76 0x1e9e12b875d0f4d) (w 0x249a70cc1f91245 0x386e249849d0d76 0x167470ec80d08f9 0x21ba70fc7390e6e))) (q (q (w 0x154436785ff1426 0x4042a188fd151e 0x241c18085cb15ba 0x1ccc1b4871b05de) (w 0x2eba367c9090e72 0x1704547886f8aa2 0x67c6a888ff11fa 0x89402a800b017a)) (q (w 0x1ccc15482a5004a 0x242446d86cf02d2 0xa92367c2591202 0x9645b6c2a916da) (w 0x294c26d8bae9c43 0x24a42dc8e23923e 0x3fc38d89210a86 0x1ccc0b48e21033e)))) (q (q (q (w 0x5b42a18e229c43 0xc0449085cb0202 0xda438d871d1252 0x1b3c70c88dd1c42) (w 0x5740fa81eb02ca 0x8441c5825903be 0xd0c1a3833d0e66 0x77c708434383f2)) (q (w 0x24621a1c3430d9f 0x77c47a4e21874e 0x242a1a1c3431c42 0x10a45f24e23859e) (w 0xda438d83009c4b 0xd0e1df83429c4f 0x23d2710ce2111e9 0x38ae48d8e298746))) (q (q (w 0x16962d2851709fd 0x10a459787ff08f9 0x314c59247ff893a 0x2c92716c3810b82) (w 0x1ce439984291832 0x38be12c82109833 0x1ffa718c2d316d9 0x1ffe39c87370e66)) (q (w 0x246a719c3431c55 0xd8c1524e358686 0x4d40ca81d29c6f 0x10a424d8be49c73) (w 0x218605688609c77 0x1c1271ec1771c75 0x10a460349b19362 0x1ce439b87330936))))))) (q (q (q (q (q (q (w 0x243e487892c980f 0xa9271fcca507e9 0x21ba720c2410476 0x29ba437c73309b6) (w 0x301a721c07d180e 0xb243ff4e458b76 0xd0c2dd8e428fff 0x1c7449043439c66)) (q (w 0x237445683431c87 0x38cc0e981d503ba 0xd0e71a839f1232 0x38cc1a181e11245) (w 0xd9c48c434382ba 0x391e71a8343073e 0xb46e6886f123d 0x24ac38d82ad1252))) (q (q (w 0x2cc0cc81690682 0x78449185bb02ca 0x62446e8a67135a 0xe7c48c819d1242) (w 0x391c71a83431c66 0x90411d82a290df 0x1f841c083b88483 0xb242558601107e)) (q (w 0x9041088e31124e 0x248c2dd8e4710de 0x23740ee81e1115a 0x6540c480b31242) (w 0x26b448c8a67033a 0x38cc19587390e66 0xa8e1a18e35073e 0xd0e24d84ab12a9)))) (q (q (q (w 0x1cdc39982bd1a19 0x1ccc2d743b98e72 0x23c42b088c090df 0x25bc2b088ce935b) (w 0x243e4f6890e9c67 0x34624f6cb650d79 0x126c26e4c5398a6 0x137639c87370e66)) (q (w 0x246a5d1c4ab1745 0xefc1554e3593c6 0x1f22723c8611c6a 0x1b6c0814e498012) (w 0x1c2c314811f0c2a 0x1c2a18de90ad2 0x248c60388ac823f 0x16ec46e46db923a))) (q (q (w 0x248436d89231c97 0x73c08f84f51c9b 0x79c724807d0172 0xcfc15181d903c6) (w 0x47e723813f1c6a 0x151c2a483cf09b9 0x16ec5f34e478a86 0x134c27a892102ee)) (q (w 0x23744918d771c8e 0x1ce439981d903ce 0x283403e813f1c6a 0x3926723892297cf) (w 0xaa40538be71159 0x21841544e4f8516 0x8441678e4f9c9e 0x394671a833f068a))))) (q (q (q (q (w 0x2cdc0e985ad0355 0x24722d6c00b0052 0x89449089cb1c7a 0x16b4003813f1bae) (w 0x79c46e88ad1246 0x96c15081d903c6 0xcfc1a282111ca2 0x47e48c811f1c6a)) (q (w 0x47c48583a51231 0x16b61e485e4823f 0x24a41bd85cb0ec5 0x1eca3b1c7330e32) (w 0x1ba439686710c82 0x1424318873306f6 0x295c4d287070e0a 0x21bc2ff8835106e))) (q (q (w 0x1d8c49081770b76 0x76446e83bf0e66 0x38d40f389230ac2 0xa8c462811f1256) (w 0x11e208fc7390656 0x10a423e47638852 0x47e08f89188f67 0xd2c18a831d06d1)) (q (w 0x97c12082a9077e 0xa8c0a081cd0016 0x3762120c861023e 0x1c6c1568b37005a) (w 0x2c1b381d3033a 0x218412081d30332 0x2c9c2a14241823e 0x4fc2c381d2964f)))) (q (q (q (w 0x161e08f8241032a 0x5046ebc0b303a5 0x25d472289569ca3 0x19aa4bac96d11de) (w 0x2e8c428896b1132 0x1804467896f1066 0x1ce439b8733180e 0x2e8e24d82a30656)) (q (w 0x4fc1518365164d 0x47c12f8e510016 0x19cc37089809ca7 0x395639b866b0d96) (w 0x25a44a98e4511d5 0x21444348e550c22 0x1ccc1a186031066 0x184442a4e558e72))) (q (q (w 0x25444b889671552 0x2a844ba8e5510ab 0x1ce439b85490b22 0x1cdc42a4e578546) (w 0x265c4ac48558e72 0x172c3398ba31082 0x26544d6899d0c22 0x25d442a83431caa)) (q (w 0x395c2a283cf1406 0xd3c0f382470c52 0x21061518733069a 0xd2a42acc49040d) (w 0x21540f3856f16de 0x31415186f71082 0x19cc41e4841827e 0x25044a38429093a)))))) (q (q (q (q (q (w 0x249a41ec7390e66 0x2fd441e89210ffe 0x18c410a83cf07ee 0x81c2b7870d0a8a) (w 0x314151833f14de 0x20aa3ffc32100fa 0x20f62cc83cf18a2 0xd3442ac1e71c99)) (q (w 0x31415188410ffe 0x1c7412c824b0b0e 0x2e403e813f023e 0x4fc0e982a1053a) (w 0x13dc30a84ed09a6 0x97c728800b1ca6 0x38ec48e47ff823e 0x210649188dd1242))) (q (q (w 0x1ffe08f83670ffd 0x1b6a4bacad103a5 0x31449189210b72 0x39444ba80b900fa) (w 0x161c3ff81db0312 0x1b6e08f871d04be 0x74c03e80b910a9 0x161c06281d90e3a)) (q (w 0x90408f8195027e 0x1f47248a6e8fff 0x161c2a1834d0ade 0x4fc08f819503a6) (w 0x161e15187ff0482 0xda418e8e410695 0x6543ff85870202 0x47c15186db0482)))) (q (q (q (w 0x35443858cfc8483 0x1b6e27683cc8b0f 0x38123ffc6230e19 0x23472648558482) (w 0x280e38d84fe932f 0x29be1b481011c4d 0x248c49386730771 0x27fc1dcc90b115a)) (q (w 0x9042a4870b19aa 0x21540f381e3077e 0x2d646e483cc9747 0x17846888485090e) (w 0x185405f8df50dee 0x13b427b854503a6 0x74a243c007027e 0x5042a28c49804e))) (q (q (w 0x9ec12e84870016 0x265c48e448794de 0x21044564997915a 0x6542a2800b07de) (w 0x121c0b481cd0332 0x312c19f811f1746 0x79c1dd81e30482 0x121e08f871d10aa)) (q (w 0x2a420c1411891 0x4fc0a08e2704ba 0x312c1dd84870a8e 0x2e8e08f8855067e) (w 0xd94005813f164d 0x2e7c1dc4b2784ba 0x150c2a485690e16 0x21045938e27027e))))) (q (q (q (q (w 0xcfc08f82a31746 0x78c1df82411896 0x121c42a81e70776 0x24740468e468773) (w 0x2d1c48588ad1246 0x7340cc81950016 0x78c0f384870772 0x9061208855023e)) (q (w 0x151c2a285151405 0x21540ec82408773 0x1cdc61f84808483 0xc5453744878e72) (w 0x1c6c4944a0386d2 0x269438286e114df 0x172c2b085ff106e 0x1ccc46288dd1256))) (q (q (w 0x248c151832b0e72 0x79c0ec8241023e 0x172c473424190aa 0x1b844ab48558b72) (w 0x22f637088bc964f 0x1b8439c87331361 0x98c1b44b9f8ac2 0x30fe18a820f1747)) (q (w 0x1fbc37586790e4d 0xc43cc876110e2 0x564084810b0066 0x20d43be8a5702ae) (w 0x154c2e585ff107e 0x1ccc46288dd115a 0x426151832b0e72 0x5661b480f91c4d)))) (q (q (q (w 0x154c40dc81b1abd 0xd4437d88c50212 0x21540ac826304ce 0x248c61f871d1242) (w 0x7640f181e7039a 0x1ce4399812115d2 0x90448f8e050546 0x24943df8a5c8213)) (q (w 0x2d40958bb50eba 0x1fc40e98531090a 0x5d40b8881710d2 0x17fc437883302d2) (w 0x18542a9899709b6 0x231448588dd1252 0x24840f187390e66 0x7640f3892310aa))) (q (q (w 0xd4c38e871b1c0a 0x904151891f0212 0x1ce43998bea8213 0x21c6387892a8fe3) (w 0x22b23e7ca570f9d 0xd9c1564997811a 0x2fae17c836894bb 0xb3c16a82110712)) (q (w 0x18444944c3f853a 0x16b61e385ac9893 0x390a554c8551551 0x19046ae4c518b82) (w 0x35f468689e10dce 0x2f340a146418956 0x8841554d7d8a86 0x18a271dc8431b93)))))))) (q (q (q (q (q (q (q (w 0xaaa723c71b0c2a 0x842724c0230052 0xb4c1084e4d84f6 0x106c5fd4e5385ae) (w 0x1c5272ac70f0e22 0x1bdc28f83c917f6 0x11244424bfb9caa 0x1aa41368231061a)) (q (w 0x1cfc35587290e4e 0x395e34686ae910b 0x3e204800f0069 0x180201ac3cb0999) (w 0x224c5098e598932 0xf245b28cbc9cb7 0x397632386b8997b 0x10a44ed880708f9))) (q (q (w 0x2d943064e5f8be2 0xc5453a8e109cc3 0x3996214859c9cc7 0x1862733c4c90799) (w 0x1c1fb486b90d6 0x31aa734c4ff1902 0x33c2635c73f0ce6 0x196a678c5fb010a)) (q (w 0x39ae38582470836 0x18a2736c2510cd5 0x1c27d4e6f8c9e 0x1c5724e7187ea) (w 0x39d6055848c9ce7 0x83c1cc4e77897e 0x114c5cb4397872e 0x250a1cccbdd07f2)))) (q (q (q (w 0x1cea73cc7410e86 0x35a24e2c611138a 0x155c4624e7b89b6 0x284c5d24e7d9256) (w 0x249c25586af10ca 0x79c49182af05b6 0xe6a5d2c1e3115a 0x247c08f8711064a)) (q (w 0x373273fc3531c42 0x393a740c005005a 0x2e941e08e7f04f2 0x247c08f87150c62) (w 0x7640f389230aa6 0x1ce439b87330a92 0xe94485839f1236 0x196a08fc3531c42))) (q (q (w 0x79c4914ba5882e 0x47c49585611c9f 0xd4c48d88c51c42 0x155c468411f873e) (w 0x154c4bb48d18aa2 0x2332468c8d111b2 0x23444b2895d0ac2 0x232c2a9894c919b)) (q (w 0x14fc2088bda92cb 0x2e2e5c586ba9cff 0x38d2741c0570549 0x23d408f835303be) (w 0x2c4557411f874e 0x3a0e74182aa955f 0x3a1625e84cb1a29 0x1b426cec7411b39))))) (q (q (q (q (w 0x356626d8d5f1ab2 0x3a1e121823f0555 0x262a2d5c3c70b55 0x29ea744c3c7087a) (w 0x1084249859d1446 0x17bc05c8b5d091e 0x29ee3298ab89447 0x2472745c0ad1535)) (q (w 0x247a746c9270932 0x1bc41e64e8f8ade 0x3a4e04b891c9d23 0x41417786df0651) (w 0x295c0db835b0e56 0x4161bd8781144e 0x28b23c0c69313d1 0x265c48e49e986e2))) (q (q (w 0x181629c8604932f 0x3a2d2c0ff0b49 0x1d0c671400f845a 0x28b62f98bfe845b) (w 0x2eda597c73f165d 0x1cf468c4bb78d16 0x2c9639f8b2497ff 0x3882671c5ef1abd)) (q (w 0x17c45cd4d1990c2 0x2ece3448bb29737 0x303a63bc5f318ed 0x17c460f4c0f8bf2) (w 0x32e620a8cb8983f 0x32ea4f3c5f313cd 0x17dc6684d5f8ae6 0x366639e8d9899a3)))) (q (q (q (w 0x163a6d0c39f1b41 0x1a2c709458f8bda 0x35062f58d409c27 0x379a72cc74b1cb1) (w 0x1d3c1d94de78d16 0x31162f78c449d2b 0xe5262ec73d18b9 0x17c445043958e96)) (q (w 0x24c600289309143 0x3702557c005155d 0x1d343b24dc18e7e 0x36762f38d9c8ecb) (w 0x26d253dc20b14f5 0x1cf45be49b58e8a 0x228e1e388a296fb 0x293a62bc73d18ad))) (q (q (w 0x1d0c67a4a4f8bf2 0x2ace2f88ab299eb 0x327a287c5e70a1d 0x17bc5424c9f8e8e) (w 0x34363a58d0c950b 0x27da6b4c5ef1ad1 0x1d0c6cd49f78d2a 0x26be2f989ae9b37)) (q (w 0x32ba3d6c3a10f59 0xe7c70a4caf873e 0x38b63a68e2c9c2b 0x31aa74bc6911cbd) (w 0x1a3c4e24c6b8d0e 0x300e3a38c02938b 0x1fda60ac5f71829 0x1d2461647f78bf2)))))) (q (q (q (q (q (w 0xdde3a08376985b 0x2de2614c73f1851 0xe7c67b4b798e92 0x30400280c2873f) (w 0x51400381488183 0x5163a58bb28187 0x35820a4c3a713cd 0x15cc68849e78bde)) (q (w 0x33de2f58e129767 0x39621dcc71d0771 0x1a4c7364d118bd6 0x328e3a28ca29ac3) (w 0x398a1cac6910729 0x17c45c04e13862e 0x293e3458a4e9703 0x143a664c7411991))) (q (q (w 0x17d44fb450f8e9e 0x378605c8de093ef 0x3852657c743195d 0xb247164e158e86) (w 0x39662f78e7a9c5b 0xe7a631c5f518c5 0x1d3c612439f8e9e 0x398e1b88896984b)) (q (w 0x2663ab87710131 0xa043b8c35119f1 0x31e60118c789cdb 0x68e00280070345) (w 0x33d273dc2dd13d9 0x1b844ea4e998702 0x18cc30c49d593ce 0x1ccc0f38c2e9d37)))) (q (q (q (w 0x20cc617c11f0e72 0x3a761a98e211c6a 0x21ba320c64110e1 0x19cc664487189b6) (w 0x3a86192870e9d3f 0x11fa751c3ed177d 0x1ce439b808707b2 0x79c71e89229d4b)) (q (w 0x78c45681d911ba 0x3a9e1a98e211c6a 0x27ac57fc07d15fd 0x298a754c73309ba) (w 0x24a466484d70cf2 0x4842988eab8e32 0x1f404081d30ea2 0x76446e88170e72))) (q (q (w 0x38c74e8a7d1d4a 0x24840cb8ea907a2 0x22b40f389231d4e 0xd4c7108e3503c6) (w 0x10b43a84ead823e 0x1b8c4944eab9d56 0x42c289c5130e32 0x77c462811f0b8a)) (q (w 0x76446e81e71246 0x388471a8c2f106a 0x10945314eaf86a6 0x1cdc39c847d0ea2) (w 0x3abc2168e9d14fa 0xf44756847d1d56 0x3a9c49081971d52 0x47c39c873701c6))))) (q (q (q (q (w 0x76446e81e71246 0x38d40f188ad1d4a 0x3a7453e83531c42 0x3aae11087c8885b) (w 0x74c492819b0016 0x14c4297812107ae 0x3a7440b811f0e72 0xe94485842d1a32)) (q (w 0x242a756c3531c42 0x3aae1a983a51d56 0x56c11582350c39 0x19c06383750eb2) (w 0x171408581b5036e 0x2043a8842514c6 0x24941eb84dd08f2 0x5a40cd800b1d56))) (q (q (w 0x263c08f87390e6e 0x79c49181df118a 0x1e143be81d911ba 0x22b47528c2f107e) (w 0x29f47108e3503c6 0xd4c2168d191d3a 0x24921bac3a51216 0xf5c0a38ae91d56)) (q (w 0x47c1ba8ea903a6 0x14a40f3892303be 0x346471a81e3115a 0x38841d2890b085a) (w 0x1c64494437586a6 0x3ab41ba84df084b 0x2ebc211859c86eb 0xdd449085bb02ee)))) (q (q (q (w 0x288408f87390e66 0x76446e81e71246 0x38d40f188ad1d4a 0x3a7453e83531c42) (w 0x18f43088c8e86eb 0x66c0058eab124a 0x3a9c49084e71d52 0x20409287550f42)) (q (w 0xf4426e89eb0816 0x34641ba83c30066 0x1cdc3998ea5085a 0xe94485811f0e72) (w 0x3a744c7881714fa 0x78c45681df118a 0x30bc41b81e71246 0x4961a98e351c42))) (q (q (w 0x249c1bac2db1ba9 0xf4c20586310c6a 0x2bf21e1c3fb08ce 0x102e495870f0dbe) (w 0x18c41ba89270c7e 0x76446e89230e66 0x904233883514ae 0x30bc092891f07f6)) (q (w 0x38d471081e303ce 0x108e1d2890b06a6 0xdd449386731a81 0x242c08f83fb08ce) (w 0x248c0f18423074a 0xd4c7108e3503ce 0x10b65ff892a86eb 0x1c64273c6471252))))))) (q (q (q (q (q (q (w 0x38f43398921124e 0x76446e8cc90b96 0xf0c492883514ae 0x47c61788370066) (w 0x22b439c83a51216 0x248c0ef88c503c6 0xf041b5837503ce 0x38d4092891f0482)) (q (w 0x3462019c3531c42 0x22b41d2890b17ce 0xd4c7108e3503c6 0xb6c6f3892686eb) (w 0x1ccc2118033055e 0x78c45683a51216 0x38846178839154a 0x55a019c3531c6a))) (q (q (w 0x298c11a81330216 0xc3a88b110ef2 0x144a099c06500d2 0x82449087e30b8a) (w 0x56c074823510de 0x4cc0b7810702aa 0x33c0348067010e 0x231408f83a701a2)) (q (w 0x248c0f188ad03be 0x20d40ec88dd03ce 0x49441f877d0eea 0xb6c49386af0066) (w 0x2a943998737055e 0xc147108c2f1072 0x242c16a82cf0422 0x1a61a98e35074a)))) (q (q (q (w 0x17142e48273145d 0x5bc08381b50366 0x137404080c70ea2 0x19fc3ac879b07c6) (w 0x185c034802f0062 0x22b40ef88c5023e 0x23740f3892303c6 0x49441f878503b2)) (q (w 0xb6c49386ad0066 0x20e455282af0e6e 0xc143998e21185e 0x242c16a82cf0422) (w 0xbe1a98e35074a 0xbc49286330815 0xb6c49386af0c62 0x242c39b8733055e))) (q (q (w 0x23740f38923074a 0x295c41c8aa503b2 0x90471a8c2f106a 0xd4c7108125123e) (w 0xc67438210805f 0x3a7a019c4251241 0x23740f389230e72 0xd4c7108e3503b2)) (q (w 0x1c64273822480d3 0x38f41328921000a 0x172c10686710d72 0xaa4584839b1992) (w 0x1a449383750556 0x90401783c106d6 0x242c39c8125123e 0x248c0f188ad074a))))) (q (q (q (q (w 0x295c0ec88dd03ce 0x38d47108c2f106a 0x17c132402f86a6 0xe6c10682251662) (w 0xf0415582a91612 0x242c017891d141a 0x38840ec8241074a 0x1902034c3531c6a)) (q (w 0x84435783050c62 0xb6c16782d5124e 0x1cac36f8069055e 0x1cdc39985cb06f6) (w 0x78c456811f0e72 0x76446e81e71246 0x20d452b8839154a 0x20ec1208e35185e))) (q (q (w 0xd4c71083a51216 0x186a034c02f123a 0x84c49280818c22 0x1ae415586310c8e) (w 0x24ac339892705b6 0x3a744c7873717fe 0x2834617883514ae 0x172c1d2890b005e)) (q (w 0x1ce4664867106f6 0x76446e81e71246 0x31e1a98e351c42 0xaac311802d1591) (w 0x288c49382db0d72 0x1c6449081770ce6 0x172c33880c71252 0x1ccc034891f1992)))) (q (q (q (w 0x23740f389230e72 0x38845068e3503b2 0x242c017891d06a6 0x14618402f874a) (w 0x31e1a883c080d3 0xaac156805f15e1 0x369a068c493091a 0x22b208fc2d905b6)) (q (w 0x47c155412583c6 0x242c71a80d1123a 0x3460178353074a 0x38d40f181e71a71) (w 0x47e01783531c42 0x4ce016862315c9 0x79c45684ab1245 0x55e493815583c6))) (q (q (w 0x123c0998e350d7a 0x47c48e802f0926 0x34606883531c42 0x38d406882db02ad) (w 0xe9448583531c42 0x35dc72740d1805e 0x38d4710802f01a2 0x331a017c3a506a6)) (q (w 0x238a068c7390e66 0x99208fc8a70936 0x55e1528e8304f6 0x2ae20adc4291835) (w 0x36435d416f8c62 0x6d6242862e8367 0xfe2139c3f70a89 0x108454243759d12)))))) (q (q (q (q (q (w 0x2db21d2c48d079e 0x329432d43a780b6 0x133c30643c38c52 0x102e1e483cb0a2e) (w 0x108e45c849d12a1 0x260a26ec0b715d9 0x18ba273c97b0c66 0x338c4ae45139c7e)) (q (w 0x10a42cf45c592ce 0x18d637089628b93 0xa9231ec4290cdd 0x190612c83511bda) (w 0x83c12c8e311c4d 0x3dc0d24779800e 0x21be11f8ab88efb 0xdac53a495d854a))) (q (q (w 0x260e22a868492c7 0x33e4659836312b9 0x2a1616d8a2394ea 0x24ac62886e115ad) (w 0x1c6c1088929067e 0x2a1419582470c82 0x1af435d86310ce2 0x7e471082db0e66)) (q (w 0x7142148a8a95e3 0x22c4908a8b82da 0x124c25e891d0e3a 0x1cdc0fd88ad15e2) (w 0x392409088f50e72 0x3892578ce2105b6 0x130448e8e4302da 0x248c46e8e2103fe)))) (q (q (q (w 0xa8c5114afd8926 0x2bc471082db15fa 0x342511c8f511ba 0xdac659865314a6) (w 0x248c151813714ea 0x194c6c880d095fb 0x34653a836b1966 0x2154588cb9f1255)) (q (w 0x844494871d067e 0xcac12386410e36 0x19c457e88c501a2 0x248c51186bd0d76) (w 0xb6c72488dd15e2 0xcfc58846419c42 0x248412385b90422 0x24a438e82591572))) (q (q (w 0xda446289230656 0x7ac0f98a750e36 0xb6c7108641071a 0x1caa320c0f901ee) (w 0x32ca511cc771456 0xa8c53a8cf912ba 0x3884005814304be 0x190616d8e490c82)) (q (w 0x1ae44aec23f1c6d 0x172c399872d0ce2 0xdac65981eb11ba 0x7e449182a314ea) (w 0x1af2578c2db1c42 0x284c300849312ba 0x1ce43998af11126 0x32cc0f588dd0b96))))) (q (q (q (q (w 0x7e449182a314ea 0x38824aec2db1c42 0x29d2578c2db1c6e 0x8745788afd9576) (w 0x26ca10ec2db0416 0x26ce39c87330936 0x1c73e83b9123d 0x2c462148e4295e3)) (q (w 0x19b465a86711c35 0x21e453e88511622 0x2ae43188af10e0e 0x92c0518027115a) (w 0x1cdc39982a50556 0x312c495832b0c82 0x29d44ae82db0ef2 0x2bc6710821d1966))) (q (q (w 0x2a7c32c83c70d09 0xb6c55c8a9f85b6 0x312c57882211623 0x8746598a750ef2) (w 0xfa432c4af19c42 0x2dc15582211572 0x1de46258af1123a 0xb6c10e8cb314ea)) (q (w 0x12f40ff421d9c42 0x1f5424743e98982 0x134c08147798556 0x205c0e2853102d2) (w 0x1c1c441887913ae 0x2b2c48f8e7d0252 0x2a7c3bc807d0542 0x1ccc1f486bd0c62)))) (q (w 0x257446286410e72 0x24ac195831f1c26 0x2c16d8211067e 0x29d412c821d04be) (w 0x1de647a8e211966 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,220453289410566),(7,1188999232510689289),(15,109962371203209),(16,109412682498185),(23,516155),(24,1049437680969285774),(25,933978),(26,8265100726655300206736),(52,981886983818403975),(64,13208386731213306257446),(66,1835103),(76,23575750664013640577925126),(96,927837191354318991),(97,117658348617879),(99,9150454358653925695640),(104,328070919392130013150001118130317669146649),(126,1777775),(130,69289822828910869462288996357571321882),(132,6936818046561613504575),(143,7600761199081552486428),(146,12953313296),(153,15637995687),(158,118207768879242),(162,13577312604388663763017),(164,1288079525166702606),(167,389328223416177169592833102629515731017742),(170,106113543315537),(171,1067455378080784550),(172,6936818043812565958807),(173,38689611147776452907720733),(183,132502963716201),(194,87421711769734),(209,837756402579759239),(211,557139818393957665187208216715),(212,123709286916303),(217,1085497264380715151),(218,8523413690482456576143),(260,222104838832168),(266,128107534688406),(270,8892199934473958121535),(278,175926223003696),(279,7302553858654636839461814853500998),(288,118209916428351),(290,1121515067826962569),(311,47189460052425859839010432891090083866),(313,69521204589668203077222534),(314,126034501461787381667807244),(323,1085463728604979342),(337,12416393279),(345,1121530462130905240),(347,8486470663288824971407),(358,33851841631294956146851856),(383,1044962122311000233),(391,136343804387353),(413,14462787817083144306712),(417,1080977166776803345),(420,1121498024121827481),(422,136352328261784),(424,136351858401432),(442,569518312424582741825109966982),(443,113950150622019640321867864),(457,106115557032093),(458,1657386792259428431),(459,105565801365660),(460,569519219266552935536223912070),(463,616566985867583821208428748859),(466,4219253764885110406635521900691482),(467,792729752087707787),(469,14757683523982301970462),(472,1441187618846343216),(476,968382784086392978),(481,9150666051479267508390),(482,216059672625224),(495,25995004526041467670028294),(496,6937391252185562137352696987500616),(500,8892272009660182266008),(517,72543851184605551442641040),(521,1121528813870252208),(529,8265069165717538734161),(530,1794162),(534,1711504205560905788),(550,1116980128896524377),(564,152227352245898735853383168925775504158504809707254201441722163272),(579,227808473316528056540720521230),(598,33853465102418673280843848),(602,65894168840374084862853258),(605,116562259992721),(618,34457559077345613054541842),(622,936862533691826311),(627,9150675058121249792105),(633,120410953375858),(647,3579078221850571399216),(649,8523413693231168536710),(656,936862535235526815),(698,119311441690777),(701,123709622419609),(702,1035945575462789271),(704,132505110650929),(706,136903761952921),(707,75264155684704447117074579),(709,1117015867454570648),(711,1927601120164192287),(722,133055739748507),(725,132505044328590),(726,121510666248348),(727,38689205305894383349112858),(738,846818694760842776950768074774),(740,12765570287405265182746),(747,121510733349021),(749,123709890822301),(752,123160135155868),(753,3023201),(770,119861331779735),(794,1089988765688963158),(797,36573880323514957748928556),(798,13355938159206903439402),(800,8892199934473958252607),(801,7627077366491404415415201427030088),(816,69293514628535288085041212604858196050),(847,62480206489913438793579396460169379896),(851,21270102383928393736209292058897662008),(867,63145348290971401981518527232611934237),(871,106114550276159),(877,968389932053233811),(905,1121523865060548665),(925,1909596618132013118),(936,213856219643910),(937,8486466158039661658246),(938,216055242899462),(939,218254266155014),(940,213308745809960),(941,220457719136328),(942,222652312666118),(943,224851335921670),(944,224853617901608),(945,100949364644906150310568006),(946,508950742720536593),(947,38689684948265196768067646),(948,3547451),(949,316946805679863730704757678140),(951,3350797),(952,9150454358104169881752),(953,3514641),(954,3547409),(956,4888573279993444646644657681563711),(957,3449113),(958,8043492070650799120522),(960,11142112676136280776718),(961,3514653),(962,3547421),(963,1085466478122492076),(967,3514655),(968,38689684934736801605795854),(969,218256548134952),(970,216057524879400),(971,1945625415150977086),(972,220455571390504),(973,3187015),(974,106114953126063),(975,3186983),(977,17531343052985563827470346),(979,17531121683048928624328710),(980,3350827),(981,218258695880776),(982,316945897915443724627797688334),(983,2580783),(984,6146099995999308540232638037934094),(985,100949364644906150310567950),(987,3547439),(988,167679013257256),(989,3186995),(992,3350835),(993,716152614698401838),(995,3383611),(996,837765749099577482),(997,32644613119307838136754202),(999,1878131345332076604),(1001,3285329),(1002,136355079839911),(1008,3547457),(1009,222656742391880),(1010,3099395317538511470598),(1011,1414162721741709338),(1012,495449291432329278),(1013,842269349062525062),(1014,1013428677374484683),(1015,224306009833544),(1016,29319845722928921511976982),(1018,30830486416546749686562822),(1019,21269879222946439962345228523874533407),(1020,3187019),(1021,181972664418344),(1023,9187577554024525258919),(1026,3481935),(1027,3514703),(1029,121510666264714),(1030,2842959),(1031,3514715),(1034,9150670554527931392200),(1035,3383639),(1037,2596433184796368979650289248952342),(1039,3514711),(1042,117655462436947),(1043,2842911),(1046,316945898985363894700081561626),(1048,9150670554527931400392),(1053,968387731083485319),(1054,4036471886348476569751980345999374),(1056,968383331963191431),(1057,127008760782983),(1058,3449191),(1059,3481959),(1060,1121528813870399654),(1063,198463056855046),(1064,3383659),(1065,3416427),(1066,119857237205085),(1068,96718788228421268221132829),(1070,3121521),(1071,72846045570359781437407376),(1072,96217938935951),(1073,8523206506205483950226),(1076,3383667),(1077,287236849790274271574143680582),(1078,3449203),(1079,1085464278763643047),(1080,284755528844466903999616098330),(1081,36272091640008665385730100),(1083,1085489020191482032),(1086,12802616914434971205688),(1087,8892326053408620945593),(1090,63145794013753893105029327159007281209),(1091,1445725856512852030),(1093,1715941834155081790),(1094,38689795687276433375739952),(1099,38689684934738452953923632),(1100,132506721845357),(1101,38689906367748573154213950),(1102,1891582219622531134),(1103,132504104632497),(1104,316947410474810426097557692478),(1105,8486488679886492393677),(1109,864786795631353905),(1118,1089950282781990928),(1126,1117015867252736089),(1128,1117015863091470423),(1145,747772005199160333164104368142),(1158,131951999442974),(1159,105565599940671),(1160,8264925050529462878257),(1161,131956831797359),(1162,1080959577744744497),(1176,64987400589595533726965899),(1188,8929206021953145167936),(1198,8892199934473958268991),(1201,1085473625417834557),(1202,7896134288640320413774),(1210,7932816108707785031814),(1217,15906463916),(1218,126457662546031),(1219,14832836817),(1220,113813010628689),(1221,113813011112078),(1222,747749031476021552104815714321),(1223,3383655),(1224,3383583),(1225,2629919),(1226,9150621011629736509529),(1227,113259361722383),(1228,4058707070319363227677),(1229,10589007594799875194928),(1230,9150666047626010296409),(1231,932357836364963985),(1232,136349643186265),(1233,136347026006119),(1234,3449209),(1235,3088705),(1236,11806425166163170754577),(1237,3383599),(1238,9150287705671201398812),(1239,284753715345052500267926495246),(1240,316949224343182218854402818104),(1241,299612925157396176192720281617),(1242,36574286196931022201487422),(1243,83022926962826),(1244,2892063),(1245,1860057022230937662),(1246,316949224343240765649289986104),(1247,38689684948265196768133182),(1248,38689684948265196499632190),(1249,36574286196931022469922886),(1250,38689869442727530151264294),(1251,9150666051479267770566),(1252,972895730972352647),(1253,1040449725315334286),(1254,977397681265098894),(1255,96218408665131),(1256,1661898638626635838),(1257,954876934080757899),(1258,316949224306261705810348916792),(1259,3547423),(1260,3023121),(1261,1927611016641495102),(1262,2482463),(1263,846813556235273157068682608655),(1264,12987016787982040104977),(1265,12482781247),(1266,16108011631),(1267,12618090910408166268998),(1268,21269615559050743809766483858041471005),(1269,38689205292383034577305622),(1270,1085495068646342832),(1271,68457696234292907224294438300803383344),(1272,8043712770668483002454),(1273,1013423728900579470),(1274,4206091864026900660242),(1275,284757342233196325944452268046),(1276,936862535705477259),(1277,1085481323408703627),(1278,136355885252793),(1279,132506722082992),(1280,4464621029226359226416),(1281,7785372778652130164890),(1282,11179150281119902154766),(1283,102266997989522),(1284,2629947),(1285,3121505),(1286,87420771614766),(1287,2596388618048186500213983888490518),(1288,11806492703664571375664),(1289,3514721),(1290,2892097),(1291,14020102016151365050397),(1292,3121473),(1293,38689906286660138213802032),(1294,120407060603014),(1295,102814874558598),(1296,3383643),(1297,316947712300436956832894017565),(1298,12802319643320634392602),(1299,3416379),(1300,2580767),(1301,3121499),(1302,12765561280205473407007),(1303,3099395317540793450536),(1304,1013431426891784399),(1305,1040449725382910154),(1306,1094495120471548102),(1307,3481903),(1308,932332543839166598),(1309,14630510679),(1310,14631485535),(1311,13872528070710058090552),(1312,36574286084320138648584248),(1313,31131758528153741401669642),(1314,1040445877024710791),(1315,3449175),(1316,2810143),(1317,232759326963731768409197854742),(1318,3088727),(1319,34155069322977379661070353),(1320,792729753295634571),(1321,136354475982937),(1322,2892119),(1323,3416445),(1324,1121530462063755417),(1325,7121294495597676847276),(1326,842269348727054478),(1327,932341891634380959),(1328,842260551895761030),(1329,213310893555784),(1330,1080977173152391232),(1331,102815008776326),(1332,240188780772721979184090939440),(1333,788217356300238987),(1334,842269348257251467),(1335,1532018),(1336,842260551560183942),(1337,932341340804694166),(1338,1085473625686343855),(1339,113643491624267574021652505),(1340,842272648134213766),(1341,136905372336297),(1342,3383631),(1343,2892111),(1344,69521536631065378811396296),(1345,3416411),(1346,1085473625619234991),(1347,16644571265),(1348,136351321169966),(1349,2231297816635083629211900868476942),(1350,16644833409),(1351,842259997576028190),(1352,62871780463815627174445190),(1353,8929260079443331440723),(1354,113260301770782),(1355,864793938631483456),(1356,1089957978155278366),(1357,842269899086741643),(1358,932347939015483531),(1360,132505715417264),(1361,72543814295617704243101838),(1362,3481969),(1363,16107552879),(1364,123159933321309),(1365,8892371093803075444872),(1366,1080987070167130256),(1367,968388282986913931),(1368,1040445877024571527),(1369,284757342233196325944452268058),(1370,96718788228421268019732497),(1371,8043712772873949134986),(1372,132506721845420),(1373,1085469226834428073),(1374,8523377664984039940300),(1375,9150670554525783654568),(1376,968388282986643591),(1377,7084382987553988771984),(1378,14056995480657270898744),(1379,986406530055766216),(1380,1049465171377447046),(1382,15200693644016407478328),(1383,1035947225669755014),(1384,968361341193633926),(1385,118208171532426),(1386,113812742193233),(1387,38690090862210908685041720),(1388,136355885326525),(1389,1918659564040838266886),(1390,1116979576859156510),(1391,3416435),(1392,132505110683697),(1393,91277957943856334436089870),(1394,128108541042822),(1395,3505174140419341164558),(1396,117657945956491),(1397,299615645461923308781659619353),(1398,936862532081139847),(1399,1666398390298755122),(1401,316932297389292601654705995802),(1402,8892199940523017183388),(1403,1116994973847191595),(1404,132505379938511),(1405,981870486714032187),(1406,72844901921767358377328809),(1407,87421509361679),(1408,3121467),(1409,13023977843318680387640),(1410,113643491664804369251631160),(1411,3481963),(1412,103915594293390),(1413,96218677321870),(1414,13355938164703320563759),(1415,1103514963975757970),(1416,74962293182684565748416680),(1417,134706416214162),(1418,87421443301514),(1419,316945898985363894700081561642),(1420,73751411801024293963628692),(1421,127006881423459),(1422,1085491220020134095),(1423,1040455772025438313),(1424,1666395641519857714),(1425,1080943079768596527),(1426,208914793332796),(1427,1089984367642452046),(1428,8302003222551797006486),(1429,1013428127551529110),(1430,8302003220902328230038),(1431,202317723467824),(1432,1040449725315760270),(1433,1013431426891849928),(1434,864776894657568827),(1435,118211594215559),(1436,121510599164104),(1437,936862535503962271),(1438,968388282987135177),(1439,8855301946026721869968),(1440,9150670557827942711496),(1441,1013429227600117964),(1442,123709622509772),(1443,968389382498336903),(1444,136904298930380),(1445,133053592002706),(1446,121510196502728),(1447,1121529363693240532),(1448,123709890977992),(1449,113643749955257344492765209),(1450,136903694131305),(1451,136903694680169),(1452,9187577558973267247304),(1453,1914090322020352042),(1454,932356186829086879),(1455,1085491219147604166),(1456,14631419999),(1457,101716906614956),(1458,132506252378321),(1459,14362984543),(1460,14020034455010061811741),(1461,977398780709625990),(1462,792729753094414482),(1463,136905573990569),(1464,79167991570447),(1465,95667175546895),(1466,869290946759630990),(1467,10551929457416385806361),(1468,7626978365443625745080110658600985),(1469,792729752825897095),(1470,36574249289927127695081528),(1471,316945898985499019732876509210),(1472,4722780864068645937214),(1473,4058720595413238890558),(1474,127007620407462),(1475,26296350451642499535708185),(1476,1121520016703504534),(1477,8892267496166426804392),(1478,1441187619047669789),(1479,15906611372),(1480,7505387856700236711194163241508891),(1481,1085497268139204777),(1482,199019188731978),(1483,981899081869263046),(1484,1288079525166702614),(1485,12765561280205808721949),(1486,132506722214096),(1488,10551960980964509982742),(1489,56826413405907541311045770),(1490,1117024664621293736),(1491,1040449725517127830),(1492,1558298803491651610),(1493,114363102093451),(1494,12802616901239355179096),(1495,38689205310399632647012378),(1496,287236849347507371761057022026),(1497,9187568539678377894089),(1498,1040455772025503878),(1499,13577312604388730871887),(1500,106390194929471083827028041),(1501,1873567821113049150),(1502,38689684948265196499484701),(1503,1035924132972314758),(1504,1855553423006335036),(1505,38689611138754958726750256),(1506,1121528814205796553),(1507,9187577559523492823249),(1508,98416425255046),(1509,316945898985363894149721702426),(1510,118761685926023),(1511,114363102478471),(1512,932356186828890247),(1513,968389382498762887),(1514,132506722107596),(1515,1085491219147604103),(1516,136904768421977),(1517,8486475169637500305608),(1518,8486466158589753508040),(1519,2596388618048186500213983888490510),(1520,75264635363109005894017224),(1521,1121520017039089872),(1522,29319808793404828972982298),(1524,130307229155533),(1525,6936818044362321772691),(1526,1121523315976634537),(1527,1121498023584923801),(1528,8560329705974331457736),(1529,1040455772629418119),(1530,1121530463808970968),(1531,15200693630821596889168),(1532,94904034426425421198606367),(1533,75264561576132708304060583),(1534,1711502557165879356),(1535,1711434386572542012),(1536,1842020078430904330),(1537,36574286156395327020269648),(1538,75264118786712700272099528),(1539,29319845736435321072132110),(1540,21269879237803836422893505246585413649),(1541,1040450275608510671),(1542,1121528814205984976),(1543,10551893428619366842385),(1544,55499650356856903830861492215396040783),(1545,105561236906009),(1546,123623216985053249499414538),(1547,1842007985816502312),(1548,34155549014893837771309082),(1549,38689611147776452572176413),(1550,9187573055923462799573),(1551,1558295504151109661),(1552,6862981525173181923466),(1553,128453091209504457738551344),(1554,5050916748227246663339448310677564),(1555,1040428282691272873),(1556,616559428347289353238593634352),(1557,316949223900419812743795114032),(1558,596758433233301074223645048888),(1561,1121528813870358736),(1562,7084401001952498221200),(1563,12175256455500821782571),(1564,9187573055923462873301),(1565,38689684934736801605828630),(1566,100949106390483070995275783),(1567,58337570675922776699854991),(1568,15975456864323064266808),(1569,38689906295681632461873181),(1570,299616249518986732073845473305),(1571,1855553423006203964),(1572,16241188963),(1573,136902151184556),(1574,38689684934738452953923640),(1575,132505111232621),(1576,12550119453),(1577,316949224306266196763780513840),(1578,569518312424587249826945130696),(1579,36574249204342790111494173),(1580,299615645535660739433752592428),(1581,118761685827607),(1582,36574249204355434696605725),(1583,1666466567536140370),(1584,33853797224871843798024232),(1585,284759458480637506245670658127),(1586,4169455099202062680104),(1587,36574286084320138648576025),(1588,8117553796212875059334),(1589,508963938806399038),(1590,13577380161132323209296),(1591,75264524642109967228846280),(1592,118761685434451),(1593,2596428236965589632700717736624176),(1594,2596428236965589632700717736591408),(1595,1558295504352436253),(1596,118211594018951),(1597,972895731106177177),(1598,1711438234930520156),(1599,856719797112265680849350508615),(1600,8929206035155875692742),(1601,1085494518957547718),(1602,1085494518957662409),(1603,1121523315976626377),(1604,132506990485703),(1605,1085495067505336465),(1606,100949364644907249755070534),(1608,8296332505088704225037623687831570),(1609,130305953980554),(1610,116008611299462),(1611,986374640459923590),(1612,916177787583101432530488442964),(1613,1630363544825077837),(1614,38689906309194081282752572),(1615,299610809426589934044477620249),(1616,11879637135),(1617,1711434386572714076),(1618,127008761258150),(1619,8892371089404827590823),(1620,1040450275608019079),(1621,15200693613227263066160),(1622,968358042658750598),(1623,495447640419819568),(1624,9187564043226314031272),(1625,106115557187752),(1627,114852675774858779662188601),(1628,1089990971021205705),(1629,8929264583050610270409),(1630,132506655137993),(1631,118761684885527),(1632,972895730300870791),(1633,1884271),(1634,66499000730108219589451930),(1636,3984933620767533785117),(1637,136905573728345),(1638,133055068405939),(1639,9187523510829668040878),(1640,12618090908207934595091),(1641,1121528814004502732),(1642,136903762043084),(1643,1121523315976560841),(1644,8560329705974532849870),(1645,1121529363693281496),(1646,1121529364297220297),(1647,1121523865061171353),(1648,11806492703664705593400),(1649,12618090910408166268950),(1650,1121529362619441353),(1651,316947713149072761414828572734),(1652,1085463728873414798),(1653,134706416484541),(1654,1121520016703463627),(1655,75264561576132710451806408),(1656,29319808829428678122758192),(1657,132506990280785),(1658,4280058992004623204408),(1659,12322934001327489499150),(1660,869297544769175725),(1661,114363102445643),(1662,1044962122311327951),(1663,8486479672687237652682),(1664,13208386731213306257478),(1665,1121515068766748853),(1666,134704336044232),(1667,113809252556943),(1668,106390195001530327535157265),(1669,716156463526068362),(1670,279807698323468965197577060369),(1671,2596428236965737283230446010368048),(1672,1585329197751697487),(1673,936862535503929483),(1674,927828394320977935),(1675,64383048328715367900954771),(1677,487302628425351566322527176500861863526471),(1678,8855446083207178027152),(1679,1842034374364004401),(1680,4206114382025037512722),(1681,13208765033582005379170),(1682,121510599155912),(1683,1049453076279804105),(1684,132506722107595),(1685,9187564043225576104141),(1686,8006855317922267128010),(1687,1121528812595175628),(1688,1085485721589465289),(1689,1094493471136465043),(1690,1085495067505270953),(1691,1117015867454570701),(1693,8043748804420351656137),(1694,113812742193227),(1695,1801471740275482642),(1697,106390195037559124554080336),(1698,132505111461993),(1699,7261699391402596966824423400988770),(1700,544759813907237043329574289551),(1701,108202919603130170362896454),(1702,1040445326933213319),(1703,1089990971155439762),(1704,1040450275608486035),(1705,1040449725315375251),(1706,9150666051479267909830),(1707,134702590951592),(1708,284755831186615783449415794710),(1709,1842022280406908934),(1710,106692426456441132325404720),(1711,9187568546825404866761),(1712,1630362445313171503),(1713,911162559004888583535002779696),(1714,986402131471908998),(1715,36574249190831991229481016),(1716,27808651550416138681237526),(1717,15975159623998677270554),(1718,1121528813870399686),(1719,1121523865262686420),(1720,1121523865061171369),(1721,134706416558269),(1722,106115490054193),(1723,716150962343518254),(1724,134706416525492),(1725,9187568547375093317812),(1726,7969961829221736317074),(1727,104575551798932480008347677),(1728,116009685147786),(1729,968391031765778567),(1730,96768164479022),(1731,1414180314733207581),(1732,1687663),(1733,120410147479663),(1734,13825335343),(1735,968387729405624455),(1737,932356186829086859),(1738,103916399558813),(1739,1842004685268148230),(1740,1441218405574623285),(1741,14020966698481915248693),(1742,29319808793399880902369297),(1743,1013428677374443677),(1744,11806492703664504217625),(1745,1819489987075645487),(1746,10469515325),(1747,131951059673167),(1748,10551947471814895312910),(1749,1040448076048335047),(1750,113809185431598),(1751,1966191),(1752,986375739837407374),(1753,1085463729074946190),(1754,113811198722191),(1755,981904030141407378),(1756,515045625707151570402731442310),(1757,1425519),(1758,12987007780782584037456),(1759,10469744731),(1760,4169378524262824124442),(1761,896312544523829383),(1762,79172421034033),(1763,968388282986668167),(1764,1040428282691043463),(1765,1085481323207401670),(1766,972895730300936330),(1767,9150670557827942441133),(1768,1052283189531942497852376997935),(1769,130870278536229392593797134),(1771,788217356300238983),(1772,73148055835491134084399250),(1773,594278926414552330732674613387),(1774,67707557569739948162424879),(1775,8486340039654755123334),(1776,8043712770123626700938),(1777,1040455773166624934),(1778,1711438234930085933),(1779,111225898279992691517685777),(1780,8486470663288824971398),(1781,18438037404183536125165574),(1783,66499000698578074529382538),(1784,1040449725651321031),(1785,87421309050966),(1786,8523413693780991524998),(1787,6862837375892594237487),(1788,1878064824006098994),(1789,130870278536229392593797158),(1790,1794106),(1791,136903762042976),(1792,977399330801049742),(1793,1085473625619234989),(1794,12886327359),(1795,10603716655),(1796,316945898985440456992453025814),(1797,7600896314770914394139),(1798,8264843959344266731547),(1799,12987084341976450662429),(1800,11678236735),(1801,8892199937773902479423),(1802,4058707070319161917482),(1803,7600923336362504347663),(1804,12953264224),(1806,104878373558647647747260430),(1807,227808473242741080245412249614),(1808,12483543103),(1809,106114751766574),(1811,6936818043812565958802),(1812,10603733055),(1813,12886196287),(1814,4169374023962335617041),(1815,842272098110234792),(1817,9150566928848098377817),(1818,12886425663),(1820,842260551761551502),(1821,1040455770549117063),(1824,101716571013289),(1825,1531994),(1826,29319808788895179749859342),(1827,127558852501670),(1828,96768768532615),(1829,85768417288283),(1830,130304208887976),(1832,968370137823658119),(1833,132503232192687),(1834,9187577558973266985127),(1835,111225898279992691584794671),(1836,34760011924705551143452694),(1837,115154907193736389051777103),(1838,1121528814205984944),(1839,38689684921235901549887502),(1840,1085491220020134100),(1841,316945898985377406598475284509),(1842,12765570287955624976410),(1843,1085484072456257681),(1844,4908912642396202648349303235002568),(1845,131957033476281),(1846,9150652519787047264408),(1847,1121523315976249510),(1848,65894353330339971014918343),(1849,128108541042835),(1850,936862535503962257),(1851,1013423729169260689),(1852,15033958529),(1853,8892375602350840471697),(1854,136349643120727),(1855,8597218685024632193230),(1856,118761685573767),(1857,96768768655499),(1858,8892344068353730928655),(1859,128104850071694),(1861,842269899086880907),(1862,131955220553809),(1863,136904298930262),(1864,1121531011081502901),(1865,113252852031503),(1866,11806353092076257116216),(1867,4722776354421503148046),(1868,4280058992004623171613),(1869,108203325476542386793103430),(1872,1121523863249158325),(1873,64987400652645378418655366)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2521993,get4 s2521993 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2521993 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b8449085b906ed 0x18c42b0871d0e0e 0x1de40f98ab91246 0xcac38d892b1252) (w 0x32cc1088a75067e 0x257446282db0e66 0x2bf21bbce2104b2 0x388412c82db071a)) (q (w 0x1af41238a848ef3 0xb6c1bb877907d2 0x307a1bbce2112ba 0x1c7449086e110fa) (w 0x1c6c43ec9290e66 0x191c53a892b0656 0xaac74382251966 0x388416d81fb017a))) (q (q (w 0x18c447a891d043a 0x1c6c43e892a950b 0xcac1238211067e 0x6cc743487d8c62) (w 0x29d40688cb30ce2 0x2a1449181ff10fa 0x25744628e2105b6 0x34647a88dd123a)) (q (w 0x97c12c82db1572 0x26ca0d9c3771c42 0xcac19f892b02de 0x29d445689230422) (w 0xe340f781f30ef2 0x9641bb891d0366 0x25744628e2105b6 0x389c709836882df)))) (q (q (q (w 0x6ce710800900aa 0x136c09485530fe1 0x24a4490891f0b72 0x280c38d871d174e) (w 0x6cc00580bd031a 0x29d44918e41044a 0x19041c681ef03e6 0x23d44ae88c51c42)) (q (w 0xb6c15482a5043a 0x2d7c736898286ef 0x1aec0998ae50c8e 0x2ac1f481ff0d7a) (w 0xe2c437464185b6 0xa9471081b31966 0x6ce16d816f0552 0x34457286470ee1))) (q (q (w 0x6cc05e80d90d7a 0xa9415483770c82 0x257471082db02de 0x3dc5d140d1843a) (w 0x344708416f8012 0x10a40458e1e81a3 0x158c62c41b3893a 0x87639987050e06)) (q (w 0x8221bbc5dd1689 0x27640674641870a 0x1de61678cf88ee3 0x25fa37bc5190ded) (w 0x1e1444a47f18dc2 0xe140338b250372 0x1e4c3e8838690df 0x1e4e2dc8e42870f))))) (q (q (q (q (w 0x219450987d18c02 0x248c45684ab0d5a 0xe1446e81ef03e6 0x1cdc399826d0cfe) (w 0x3444938e210e72 0x1ccc3e8467f9c56 0xe1a3e8c4ab0e72 0x2cbc39382c70626)) (q (w 0x16e401787330ce6 0x295c255871d1242 0x1f4441c8835154a 0x34449383ad115a) (w 0x7cc49181ef0cfe 0xb1e7108e2b11ba 0xca21c3c11b0651 0x38823e8c51b0a32))) (q (q (w 0x24aa432c2c718a2 0x2576494887d8dc2 0x260e1a282d50781 0x2a3c4ae8ced11f9) (w 0x16742cc872702da 0x215c428880f1112 0x92c12f866d087a 0x384439c87370e66)) (q (w 0x1c6c2108865058e 0x3884339871d1242 0x215e71580d1124e 0x16640b68a8f11f9) (w 0x338a4d9c7390b3a 0x2314494891f0252 0x26cc4148a4711ea 0x388438e89210e36)))) (q (q (q (w 0x16740b688f493b3 0x257439388891442 0x18342a489d919da 0x1ce4399845108a6) (w 0x10840fc8865058e 0x19cc38e89210e36 0x38ac06889271c42 0x1c444ae87269407)) (q (w 0x276451085491112 0xda418d8b2d1366 0x1740a18e27077e 0x10f40028009153a) (w 0x19cc42b8a030872 0x108438d871d1242 0x3444938e110e66 0x7e443282c706d6))) (q (q (w 0x247a02ece211c56 0x5b462248579cfa 0x2314494892b123e 0x1c74490871b11ea) (w 0x20c56d49d99c42 0x48410e81c5066e 0x13645948427085e 0x24ac26984e10b3a)) (q (w 0x22b44628929123a 0x1ce463b816d1736 0x2224510889513ae 0x19cc393888f134a) (w 0x184474d421d8e66 0x122451983cf124a 0x24a448e892b0962 0x276447a8b9b043a)))))) (q (q (q (q (q (w 0x1c9c4448a21131e 0x19fc39b873312ba 0x7ec43282c70706 0x248438d805d03f2) (w 0x249c71086730e3a 0x2a10ece2b01a2 0x2f842c38b311086 0x15bc71580d10e22)) (q (w 0xda43788e2e866f 0x302c5e480f719de 0x134c5e98d7d0a86 0x1c9c4448a2118ee) (w 0x7e439983370dbe 0x260c339861500ba 0x2ecc2b78e1106d6 0x7ec45681b3123a))) (q (q (w 0x219449082c702da 0x87471580d1124e 0x876710871b0e3a 0x97c0588b31177d) (w 0x174708821d000a 0x7ec45681b3123a 0x1c7449082c702da 0x34449388651c42)) (q (w 0x277c0e2421d9c56 0x20bc41489d7148e 0x247c09484db0b36 0x24a40d9891d043a) (w 0x1ce40b688ad118a 0x219416380d1124e 0x17471581f903f6 0x388438e89210e36)))) (q (q (q (w 0x148c677405d91ea 0x38ac0688da68367 0x195c20b8d26843b 0x31dc4128928866f) (w 0x2dc6a6442791ea 0x19cc6ba86ac8b0f 0x1cdc39981ff0546 0x126416381ad06d6)) (q (w 0x21946888839154a 0x248c71580d1124e 0x1ee4165465780ba 0x2edc35682cb8466) (w 0x19cc24c87370e66 0xeb47038657018a 0x2a9416383830cfe 0x249c4328d111072))) (q (q (w 0x1744918e2b01a2 0x22b42558d0e8caf 0x1cdc39982af05b2 0xa8c1e047b98e72) (w 0xb1c0d6836b03fe 0x249c02e89230f72 0x21947088e2b01a2 0x1ab416586a8904b)) (q (w 0x10844c487370e66 0x2ac154824b0cda 0x21445528825018a 0x381c39b88331072) (w 0xb1c1c1867f075a 0x219402e89230f72 0x384471580d1124e 0x892062c657123a))))) (q (q (q (q (w 0x371c4c1800b1aa2 0x154c2b0891f1256 0x2ac0fa82ab118a 0x152424984ab115a) (w 0x2a7406285ff0c02 0x388439c87330f72 0xdac71580d1124e 0x247402e892310ca)) (q (w 0x249c3398e110cae 0x249a02ece2b01a2 0x31671580d10ce6 0x87610e81fb1245) (w 0x1ce439b847d19ee 0xb1e71580d1124e 0x34449384990439 0x268c30d421d9c56))) (q (q (w 0x17043938889131e 0x2fec624892112ba 0x309c492871b0e3a 0xe241c6821111ba) (w 0x1cdc39983bb0716 0x38ac06889271c42 0x38441528213018a 0x185467e84268597)) (q (w 0xf0411d82250e36 0x2c944448a21054a 0xb2c38e89210b82 0x388470882a9016e) (w 0x38ac068892700ba 0x124c67d89b2884f 0x39ac09986a91b9a 0x288455284270c62)))) (q (q (q (w 0x170459288891122 0x34449387370e66 0xf0415280c500ba 0xb2c38e89211c56) (w 0xb2e7108e11153a 0x1804213c4ab1159 0x16e459288931426 0xb2c46e81f31246)) (q (w 0xaa4055871d1242 0x249c71087390e66 0x384402e8e2b01a2 0x1524614892a8597) (w 0x22b44628d0d0ac2 0x1cdc0f581f31246 0x17406889270e72 0xefc16c82af018a))) (q (q (w 0x249232bce2b1c22 0x1fbc3b08cfd0c6e 0x136c26c886f123e 0x24a44908c7702da) (w 0x388438d871d0c2a 0x17459288891442 0x18c471580d1124e 0x1ab435584050946)) (q (w 0x1ccc5928891154a 0xc14157805d0e6e 0x22b416a82cf0422 0xb2c32b88dd05b2) (w 0x38440688927018a 0x23747108c511c56 0xb2e47a82cb0cae 0x1ab400a82690f4d))))))) (q (q (q (q (q (q (w 0x2a9416384790cda 0x5d40b88a7d10a2 0x2c9460c88891122 0x1ce439b87330b82) (w 0x3444938e07005e 0x874062805d1c56 0x876165891d0852 0x248c2dc8e5b1649)) (q (w 0x248410e88dd03e6 0x388439c87330e3a 0x17471580d1124e 0x22b210ec2cb123a) (w 0x247424984ab1cea 0x19b468886010842 0x222444988511426 0x1ce439b8733164a))) (q (q (w 0x17471580d1124e 0x384410e824b018a 0x1d7a163ce210f26 0x7143f782cb824e) (w 0x32403281070216 0x275c3c281b9036e 0x128c2548b25112a 0x7cc62888dc80cb)) (q (w 0xb1c4918e2b1c42 0x1940b68e428193 0x34449387390192 0x7cc46e88f500ba) (w 0x7e446281fb115a 0x388471582c71246 0x136c1f6891e80cb 0x10a463b8627123a)))) (q (q (q (w 0x24a46248921124a 0x183c318871b0e3a 0x2a94335866d0d52 0x22244488a2110a2) (w 0x249c39b8733164a 0x92c062805d01a2 0x7cc46e88f5043a 0x388471582c71246)) (q (w 0x7cc46e8c5100ca 0x388471582c71246 0x1ce43998d0880bb 0x3165fe871080cb) (w 0x326592885d165d 0x2cba068caa5165d 0x347c3f7410b8bc6 0x716724800a836f))) (q (q (w 0x2ce210ec5c111b5 0xb1e2a18547081e 0x338a167c60d1201 0xf3c58f440f8aae) (w 0x128e15e88a888f3 0x12a639e888b17fd 0x2db2307c2d5184d 0xf5c47d4637833e)) (q (w 0x19fe4dd8c468caf 0x193c3878d790e29 0x354400546a9868a 0x14fc2d084888f27) (w 0xe041648c728f73 0x209639a87390e62 0x52441cc16b11cd 0x18444b4485d8392))))) (q (q (q (q (w 0x2544214896690cb 0x222e017891890df 0x318a41cc1811071 0x94448c48938d1e) (w 0x263e3a387669313 0xaa24d1c7471381 0x26ce002802504ca 0x27660bb818111b5)) (q (w 0x237a3b1c6910ec5 0x4a448f49df82da 0x2a1647a8a03918a 0x5223d9c7b31239) (w 0x224017829513ba 0x2a7e6fd879693bb 0x28d2565c4c10d79 0x1cea51ac40d082a))) (q (q (w 0x1202578c02f0e7e 0x2bf634b83d7012e 0xed2416c02f1059 0x193c6b84b1f8576) (w 0x141a08142965b 0x209c63b4b398012 0x2e7e28f86f29737 0x251a5e9c6df1995)) (q (w 0x2602455cb231156 0x288a5f3c74d0e92 0x288e1c085c10e86 0x150a1a4c3410691) (w 0x29c6744bfd81f2 0xf5c34a847e9833 0x1cfc24e888c9853 0x2896512859c911b)))) (q (q (q (w 0x30be0c080890391 0x2776349825113b9 0x1f8a618c08911f9 0xdf460b4c458b86) (w 0x21d668f887486fb 0x305e2e385c30fdd 0xc4618888750dd5 0x3112375c55d1771)) (q (w 0x8845f948758b8e 0xa54009821a9773 0x3a1c1e140138526 0x12c3d14bf38c52) (w 0x28b2025cb950cd6 0x1e7c0094c458842 0x29455840138eb2 0x2a6e04e8a9a814b))) (q (q (w 0x1802623cb070cd5 0x2c41544c498b72 0x316621b8d8098a3 0x318e04f84370919) (w 0x1c3a639c17d0ea1 0x160c3884c8f8c8e 0x331e10f8e6e996b 0x2b863968ae11421)) (q (w 0x332e72e827b1571 0x1a1c3398c4715e1 0x33de6b5879695e3 0x2262626c5ed1899) (w 0x5a40e948998c62 0x33ee1648de699f3 0x198e39686630b39 0x2d925bac24b16e9)))))) (q (q (q (q (q (w 0x12f42094d099872 0x1bbc19f87109a1b 0x1cfc2558c489a1f 0x34661578a109893) (w 0xbc0c085b9141d 0x29d268fc7410bda 0x1af2693c317062a 0x6da20cc41d0832)) (q (w 0x9457241b7893e 0x35060d4860c9a73 0x27b26a6c5bb1afd 0x1a3c4dd4d6b8ca2) (w 0x262c68e848c9aeb 0x187c20086449a3b 0x19e431d4d798c36 0x2a8422f83cc9b23))) (q (q (w 0xb9c5654da78d76 0x31ce0bc8c729b8f 0xaf40644dd58eb2 0x1a4c1288b169bcf) (w 0x23c3ae4b17805e 0x14746d34ded8126 0x37ee25e86bc9b4f 0x28b265ac3471969)) (q (w 0x208c2b24e138852 0x1a046694565878a 0x399a411c6bb0d7a 0x334e41184c5898a) (w 0x21cc185825106b1 0x1cb4395844b0a1a 0x1f6420187c714ae 0x28442878cf10fae)))) (q (q (q (w 0x16e41b9874f005e 0xd640758d208a1b 0x2fea690c02f06ba 0x1b4270dce550636) (w 0x3a0c6104e1f8c22 0x192426486bc9843 0x3896210848a8993 0x18445dd88530cdd)) (q (w 0x1a3415d8cae9c5f 0x38de04b81489c63 0x35d25aacb550e51 0x37b46d14d75805e) (w 0x1a642148b0c9b47 0x1e043d7835c961b 0x3443ee47af84a2 0x23be37088ee81a3))) (q (q (w 0x256271ec69112ad 0x17fc30085510936 0x313e62789809c7f 0x26ea720c693137d) (w 0x194c4934e4f8d26 0xae44564e558422 0x399e05b8dc89cb7 0x242a736c3cf0915)) (q (w 0xb0c1db4e6f96da 0x3a2602881bc9ceb 0x397274dc38111c5 0x334a74ec28504fa) (w 0x2dc1564cd385c2 0x382634c8e089d3f 0x25aa752c16d114d 0x32cc53a4ea78d0e))))) (q (q (q (q (w 0x17fc2a888be9d53 0x1a1c4aa4e3f9c7e 0x47c6a14eab8d22 0x350e71f85cb11e2) (w 0x38fe4928647124d 0x22ea20ec41d0071 0xd0e1a188b30932 0x254a756c4db18ed)) (q (w 0xca2757c6990d2e 0x193c316416182c2 0x35ce6b987109d63 0x253a759c73f12e5) (w 0x180c2dc8eb58936 0x16e433f4eb78bfe 0x194c17286bc8cff 0xb4415442e58982))) (q (q (w 0x3a4c47a42d184b2 0xc3e18788c49d27 0x4a475cc0970395 0x3af615d88969d77) (w 0x14ae407852b0b35 0x1dda4e8c9d11cad 0x279a098c1310eaa 0x14ac61d4777879e)) (q (w 0xed2295c9bf13b6 0x12644934e579cb6 0x308e611878c9d7f 0x2eda649c05f1925) (w 0x34425dbcd110bc6 0x22da6aec4991aba 0x11642664ec18b72 0x3b161c088ec9d87)))) (q (q (q (w 0x3b1e476816d12d5 0x14aa764c9d71b51 0x60461d452b8302 0x22b424d8d9c9d97) (w 0x3b3611c86b89b3b 0x1f92767c6470e29 0x1e3c6d44ed182f6 0x2a0c221859c9da7)) (q (w 0x3b562db8bbb0ece 0x3b5e00280070349 0x1c4276cc37d182d 0x60448c4e919d22) (w 0x36366c6890a9db7 0x229a76ece371231 0x1d3475e4edf86e2 0x1d5c3bf81829d7b))) (q (q (w 0x19cc4aa418381da 0x1ae41428ab88eaf 0x191642786448eff 0x2fe2427c4d70fc9) (w 0x16ec4704bf984a2 0x5fc217859e9dc3 0x3b8e3a08922885f 0x293a764cec9105d)) (q (w 0x22ca772c42902da 0x2412617c8fb185e 0x361c4b744a38946 0x1f9a773c93b11e2) (w 0x24ec478890902d6 0x3b267648c1e9dd3 0x303a6fbcdf71271 0x1f3c35d4eeb82d6)))))))) (q (q (q (q (q (q (q (w 0x3bb63f489208f9f 0x3b7648e8edd1241 0x3bbe465856112b1 0x126c45f85611149) (w 0x3bc62ff86011dde 0x53e4eb8775029d 0x3bce4658e0b16ed 0x23b277ac5cb11e1)) (q (w 0x16e47784ef78b96 0xfa61f486ba9df3 0x180477784991339 0x1cb24cec5fb0bfe) (w 0x382c61d47578eae 0x2e6277dce071c12 0x2702524cce31492 0xa0c1e04efd8932))) (q (q (w 0x3b047198eb68507 0x1512719cef11df2 0x11642ef4eb79aaa 0x1b603680e09dff) (w 0x22445b8181115d 0x1642780c1cb038e 0x64c2d84f038796 0x3ade1f68eb69e0b)) (q (w 0x302c65d8c591465 0x33f46aa89c7174a 0x320262cc3c307da 0x3c1e1f68c0b0a32) (w 0x2b32784c3ed0a89 0xfb44e64acd9376 0x3c363258ab89e17 0x2e5a787c20b05c6)))) (q (q (q (w 0x28cc35d8f1188aa 0x14ec5b54f1387da 0x18cc4e84b6b8056 0x25fc3f88b2093a3) (w 0x2c862558b2e92ff 0x3c565d08b9911cd 0xa5278bc6731135 0x172c08f4a05940a)) (q (w 0x23542a989609e33 0x3c76592896a9e37 0x3c7e249848f0685 0x3c86460855311c9) (w 0x2c364738b0d11c5 0x22aa791c0af03a5 0x1b3c70248ab8516 0xd6e017835a8d9f))) (q (q (w 0xd7a1aec02f06b9 0xbc1ac435f805e 0xeae01783aa86b3 0x30a23c0c02f0f01) (w 0x17c43b14c298bea 0x33ee3a68cfa8ec7 0x10ba6a6c5e71a99 0xbc4dd442f8be6)) (q (w 0x5be07c816e9e4b 0x1aa257ec5f515f9 0x17ac37546a9841a 0x1bae2f38c488bd7) (w 0x2ad23d7c02f0f5d 0xbc6784ab58742 0x102e28a840a9893 0x289242ec02f10b9))))) (q (q (q (q (w 0xf246b54a25805e 0x35763458d5c99e3 0x2f2a2fac5f51d75 0x4247084bcb805e) (w 0x27a63a789e88213 0x31322f6c5ed141d 0x1d0433f4a0f8e9e 0x31362fc8e088cff)) (q (w 0x206a67bc02f19ed 0xbc363481b8bce 0x35ae0178e628d8f 0x3902446c6911119) (w 0x17a46a14e098e82 0x41601781048bd3 0x17aa6a1c68f1c5d 0x17c473245eb8e8e))) (q (q (w 0x105620a8ce48be3 0x17d2672c74b1ab9 0xbc5fc45f58752 0x275639e89d497f3) (w 0x35624f4c02f13d1 0xe8c50745ef8bde 0x179e2f3867e941f 0x11f233fc3a91899)) (q (w 0x126c6144c4d8936 0xd61e480349ab3 0x25fe4c0897f12f1 0x26044b087f116a5) (w 0x9c6ec4d5d91aa 0x5dc2d74c7998f2 0x376613b82628b5f 0x19865418adf0cc1)))) (q (q (q (w 0x23fa32bc6571205 0x1c6c38c88f71b0e 0x38460948ba09b0f 0x16c2717c37b170d) (w 0xf5c4b44e418a2a 0x30a2731c53319c6 0x5dc6e04e65893a 0x25e434a89549d77)) (q (w 0xc69f4985930a 0x257c2ab88d29a7f 0x241470888ec9e4f 0x106401c4f2991aa) (w 0x2b2656486bc8833 0x234c4758e111205 0x24e24afc95f126e 0x3082794c9611e52))) (q (q (w 0x308655c8abf047e 0x23aa795c68f126d 0x1a3c4b44f2d8d1e 0x3cc648889729e5f) (w 0x3b0262dc3cf18b5 0x26b44744f338956 0x22166328884935b 0x378c75b823f18b1)) (q (w 0x361c46d423f99fa 0x31960b5835a98b3 0x236c47f85c11d75 0x24ca75bc90511ee) (w 0x2a2e46f892f1516 0x2d7a638c54918e1 0x2246d44f3587da 0x3cde49988df115e)))))) (q (q (q (q (q (w 0x10842148f35185d 0x17043e68a250f1e 0x9441bd8d8713b2 0x30be47b88db11fe) (w 0x27d43d080010435 0x9b418482290f2a 0x1e045fc835d0532 0x1e345138a3704a2)) (q (w 0x60c086930f12 0x254a114c07d1d0d 0x1a2449b4bf98d22 0x92c1ac4f359272) (w 0x3bce77988fa9e73 0x3cee4ec883911fd 0x39b279bcf3711ed 0x43c0b34f3d8926))) (q (q (w 0x3d062dd881a9e7f 0x20dc3f089a50d3d 0x1a74615469f907e 0x1a7634f86030d42) (w 0x1a9a34fcee11281 0x172449e469d8d3a 0xdbc3b045c99282 0x26fc638859a8d43)) (q (w 0x30ec09089db101e 0x255e1eb89568d4f 0x221e1d088871569 0x13fc1e4851504e5) (w 0x30ae259807a84e7 0x344a638c68f1289 0x2746744d1380be 0x387e26d8e1e9dc3)))) (q (q (q (w 0x338c299895712f5 0x9ce1398de892af 0x2d026f4c3331ce9 0x2e5c24483c708aa) (w 0x3d0e19a8b529ceb 0x122264ec6e11939 0x9a44fa4f4595f2 0x2fe63478bf89e8f)) (q (w 0x240a7a4ceb5116d 0x10cc2d84f4b8d1e 0x213e26f884e9e9b 0x150a631c4c118c5) (w 0x2d546e84f4f8a92 0xed43ec87dd14ae 0x1ce439883810ce6 0x2d223eec6110576))) (q (q (w 0x28241ae4b558866 0x37461c08d669413 0x1c6c184ff168d 0x31e60038c78968f) (w 0x33d26c1c19b1e45 0x1642474f5186e6 0x1e7452882109ea7 0x29463768be08f3b)) (q (w 0x12c40d484eb1651 0x26a476f88ae9eab 0x1b6c5944edf8766 0x13a45ed46db9656) (w 0x3d66154890a9eaf 0x3b7e39c87311dbd 0xf945a0845f1061 0xb840364f5b9cea))))) (q (q (q (q (w 0x205420d8d2880db 0x2e3c35d42e199fe 0x1f9c51481c29ebb 0x23ec471892f1c16) (w 0x168c73f8b9c9c17 0x3d8620883f69ebf 0x3d8e21b8bab0b61 0x6a2633c73918cd)) (q (w 0x13ac6054f6589d2 0x24727b3c1a9168a 0x37ba2fcc8f50bf2 0x1ca26f7c00901ee) (w 0x2b1639c8731158a 0x30827b4c4331689 0x246c3e5890b05b6 0x18440c78c6711ba))) (q (q (w 0x1c7400588c5124a 0x24a449586e102d2 0x3d8c2d8871d1232 0x14dc2fc808517ae) (w 0x2d0441886710d02 0x17e47b48a330912 0x15b42b8856f0a92 0x319c46247cb810a)) (q (w 0xd4414083c11236 0xa0a5ebc683050a 0x1d40fe835104fe 0x2d1423281bb01a6) (w 0x15bc7b4848d0b62 0x2f5c7b180850ae2 0x1f2c2b885490dc2 0x24ac042856f0bf2)))) (q (q (q (w 0x270a069c0850ade 0x18443708489079e 0x24dc49d89391ed2 0x24a42a4871d01a6) (w 0x15bc30a85f9047e 0x34b2069c0850f96 0x34e2fc80d30b52 0x6ee48f85f711e9)) (q (w 0x6a404240d381a6 0x34c0dd80850ace 0x26440e140d38bf2 0x28443eb88f516e6) (w 0x246439c873106e6 0x242c0fc891b1156 0x5a407b8ddf1afa 0x48424284830b62))) (q (q (w 0x2f3460585430a7e 0x2c7438e81a909d2 0x34c2fc860d097e 0x2482069c1bb010a) (w 0x34c0e1c8f50be6 0xa0e0ae814281a7 0x1e4a069c71901a5 0x17ce5198abd086a)) (q (w 0x242a069c0d30385 0x24ac46e89250fba 0x1ee22fbc9271252 0x2d0c2fc83cd07ca) (w 0x21406985d30ba2 0x1f2e51880848f73 0x6ec3dc80d30bf2 0x28cc2298abc81a7))))))) (q (q (q (q (q (q (w 0x1cc456b41bb9eb6 0x34e06981c28bf3 0x34a0d9c1b316b1 0x2b9c48c41c398d2) (w 0x7943e188ad0f73 0x21406981e71236 0x1ee448547dd80fa 0x79c48d81e5115a)) (q (w 0x2343dcc08501a6 0x79448e88ad1216 0x29024e1c08501a6 0x23144ae83811826) (w 0x76c39c892b11ba 0x21406981e71236 0x25ec6e888ea95cf 0x2d0e2a48ae692f7))) (q (q (w 0x1d925ebc0850ae2 0x24744568919093a 0x3b145204c13924e 0x246c0ed87390fe2) (w 0x308604280d303ce 0x3b7a634c71d1825 0x76c6108b05134e 0x34c0f3891b03ca)) (q (w 0xdc43d74d2d810a 0x22b44858919011a 0x2f5a6e8c91d11ba 0x237a5ebcb610e32) (w 0x319e47788c118ce 0x377e06981e70109 0x2d445eb860d0109 0x2d443064bd7810a)))) (q (q (q (w 0x2f5e5eb8b609eb7 0x232a575c2c915d5 0x2f5c5b34f638aae 0x123403e87b897af) (w 0x22b471689268f73 0x2f5c0dd892111ba 0x78418781e503b6 0x246a7b5c08501a6)) (q (w 0x3dae7b58f6d9bbe 0x1ce40f0830f1719 0x1f847b7c0d3010a 0xe0459288951ee3) (w 0x1c6c59d87b89ee7 0x152439c8c2d08aa 0x34c0f3891b061e 0x3dac3068b450ae2))) (q (q (w 0x2e9a616c08517ae 0x3c2c6aa81d10db2 0x93c13a4d5587da 0x18ec33d82bf00ce) (w 0xe0445d893912f2 0x2c145b4896880cf 0x295c4d2870700ce 0x1f643ed86e70dd2)) (q (w 0x1cc41c08f6f1482 0x79c48d81e50e72 0x2802033c08501a6 0x23b445388eb0592) (w 0x152438d8d5500ce 0xc3c0f281db0ace 0x15c406981e71236 0x30b40428b450882))))) (q (q (q (q (w 0x2147b5860d17ae 0x1484773891680cf 0x19c45a083ed0e36 0x26043e38a570e5a) (w 0x3dbc71687d70fb2 0x23c445f85c10702 0x2f5c398806712de 0x246c18781e503b6)) (q (w 0x18342b880d303ce 0x25b2033c0851ed6 0x1b8445e87f11c5a 0x18cc2fc427591de) (w 0xe0476288eb0ce6 0x9d639c827519ea 0x18542d981bb047e 0x246c18781e503b6))) (q (q (w 0x21406981e103ce 0x7840338ae68377 0x18342a4808501a6 0x19c5eb80850376) (w 0x4fc69940679256 0x170413a41bb81a6 0x229a13ac8ed12d6 0x17e639c88bd1d32)) (q (w 0x34c042813f0db5 0x19c7ad80848db7 0x2f3c29b81c28dcf 0x2147b48b330912) (w 0x19e373806717ae 0x18345a886e7947a 0x1421e46e9810a 0x25b638c86e6922f)))) (q (q (q (w 0x18c43838f711105 0x1ba42a487311a52 0x7840f3891b061e 0x1c12441c08501a6) (w 0x3b7c3ed89a512ba 0x1c7463388831842 0xc3c0f281db0e62 0x29140e181e71236)) (q (w 0x25b4033858d0a2a 0x1b9c5eb8b5103c2 0x1ba42a4808501a6 0x25ec38e8d2c8387) (w 0x152439c81c305c2 0xc3c374806703b6 0x34c0f081e71236 0x2143738bd712da))) (q (q (w 0x74459540679256 0x34c5b083e5091e 0x70e51e8067010a 0x15b41f585a30a7d) (w 0xb2406442e1810a 0xfae2fc88be8193 0x79438e8f5f1825 0xb840698ddf1236)) (q (w 0x70c042856d0c1a 0xe0447742e180ce 0x17e6398872d0e4e 0x3a62170c2e116cd) (w 0x76c39c88dd12ba 0x1832373c08501a6 0x7442a085a18b42 0x70c0698489091e)))))) (q (q (q (q (q (w 0xb841f280850ada 0x1c640e1454180ce 0x239457588ea8adb 0x246c0ed83811d8a) (w 0x229c04280d303ce 0x246c0f281db0702 0x1ba604280d303ce 0x2c922fcc6730bf1)) (q (w 0x17e447887058702 0x1f6c52b89a51aba 0x32f448a83b70fb2 0x1ce439883e70a42) (w 0x76c2a082e100ce 0x79c48d830f03ca 0x21406981e10b66 0x220e2d384888bf3))) (q (q (w 0xb840338b9d0822 0x139c53b40678386 0x1b8431a87f1134a 0x1ba41d98cf50fb6) (w 0x246c18787390e62 0x21406981e103ce 0x23c47b989808387 0x23142fc80670386)) (q (w 0x7840ed85410b66 0x21406981e71236 0x2d0c30640678ada 0x34c0f0856d00ce) (w 0xe045624067810a 0xb8659289268387 0x33d2273cbe316cd 0x1c54386832b0dbe)))) (q (q (q (w 0x15b638c8b608a83 0x13ac3888a070db9 0x1f7424645f98dda 0x76c2fc85e519da) (w 0x17cc30981bb01a6 0x181c033856d1392 0x33020ddc71b010a 0x17e6069856d87de)) (q (w 0x28f20ddc1bb1479 0x2140dd863597c6 0x1f9c48c41bb80ce 0x1c640dd46e991ba) (w 0x1f7667582b28377 0x24744568cfb124d 0x249c24e882491df 0x337448e88dd115a))) (q (q (w 0x246c0f281db16a2 0x181c0f38cdb0c62 0x19c5b0808501a6 0x191c66c48258376) (w 0x19c41284e6922b 0x33b421e44e7810a 0x21459d8aaf104b 0x1aea4b6c06701a6)) (q (w 0xd2c338820f1586 0x1b7c52b87110e5a 0xe045c68cf50fb2 0x78403387390e62) (w 0x34c0f3891b03ca 0x237404286070b66 0x34c66d865303b6 0x21430381bb00ce))))) (q (q (q (q (w 0xe0415c8a1a92f7 0x1c4446e88ad0dbe 0x25b44bd832b1216 0x7940ed87390e62) (w 0x79c27385b31236 0x214303806701a6 0x25b42f981b292db 0x139c0dd85f91766)) (q (w 0x28f403380850c0e 0x19542d383368367 0x6ec66d8b510c9a 0x174c2e88d2f0c0e) (w 0x19c27380850366 0x21403386350367 0xcde11c8a7a8377 0x17ce65886470c52))) (q (q (w 0x2d5459d871d0f71 0x6cc30684e701a6 0x19e0dd808500ce 0x124c16480d11351) (w 0x78404240d180ce 0x13ac60241b381a6 0x1c520ddc56f183a 0x2fb432386f10696)) (q (w 0x148c36e44e797ea 0x9d44c046358a2e 0x2145b084bf097a 0x3441f5427580ce) (w 0x2d8425f830f04ea 0xfae0a68067010a 0x3d9a32ac1e71235 0x1ee604280670962)))) (q (q (q (w 0x3460a6830f01a1 0x12fc25e8927115a 0x246c033808516c2 0x25b604280d303ce) (w 0xc3c31982c918e9 0x236446988a511aa 0x1ce43988f550276 0x12f424980d30e6a)) (q (w 0x1ee40338085097e 0x214069896d0caa 0x170445348d596c2 0x9d41f580d1116e) (w 0x2d8425f80d303b6 0x5341878067010a 0x12f446a8615047e 0x346033808516c2))) (q (q (w 0x21406981e11189 0x3466ef891b01a2 0x19c5b084bd124d 0x34448f4275810a) (w 0xabc63a40d19476 0x1c4449886310656 0x18547838df50c4e 0x1cc41f687b90f26)) (q (w 0x124c06987350e72 0x19c6ef891b0bf2 0x344042856f16c2 0x97c5df427584ea) (w 0x1c7c2fb800b07d7 0x12c436d85f90df6 0x29440ed8ddf1236 0x1464069854303a2))))))))) (q (q (q (q (q (q (q (q (w 0x12f425b827516b2 0x344042856f0352 0x28ec48f806716c2 0x1d44083815281a3) (w 0xc141048087046e 0x1f8c531847b0e06 0x29f44d2877b0422 0x1f6c169867b0ac6)) (q (w 0x70c52085cf0fae 0xe047b782a91616 0x23744e1895d0dce 0xf448e892b118a) (w 0x16c4210843b00be 0xf3c09081cd03a2 0x1c6429f85430e3a 0x130c5b2850309d2))) (q (q (w 0x124c39a87390e62 0x19c304860b03b6 0x34c0f0830f01a2 0x7944568927010a) (w 0x14fa083c08501a6 0x41c7b64153881a 0x70e0f28c12820f 0x1c7434d808501a6)) (q (w 0x2a083c10701a2 0x41c7b64237804e 0x9d63e58066820f 0x14fc24181cd0b61) (w 0xf345a284e90a86 0x21425b84b101a6 0x41c13ac27500ce 0x28d420a410781a2)))) (q (q (q (w 0x11ee042806716a2 0x33b426784e70799 0x30142a181cd0b62 0x377c0d9827500ce) (w 0x34c2b7847b03ca 0x9d463441b3810a 0x34c0f28ddf1236 0x10540d984e916ca)) (q (w 0x1c64042861500ce 0x322083c10701a2 0x41c5b340c98702 0x22b43b28918820f) (w 0x249c03384930367 0x21408384bf097a 0x214069865500ce 0x19c38e80d080cf))) (q (q (w 0x21605a81d280cf 0xab46e840d18282 0x2e7435d8133055e 0x1c6c60985450e36) (w 0x179402d8be91236 0x150c27b85170356 0x7940f381cf039a 0x34e0b4871b03b6)) (q (w 0x10a412883731449 0xae445988b7115e 0x19c15782a91216 0x22b404687ae820f) (w 0xdec46e41ab923a 0x370449342758356 0x133e485847b91ba 0x8da069c60901a5))))) (q (q (q (q (w 0x150c2a281d309ee 0x3ce211bc0d315a6 0x139e194806105de 0x179408d846108a6) (w 0x1ec27345638012 0x158c1e585250872 0x139e74382d30422 0x1822b1c4530871)) (q (w 0x139c174827f04ee 0x1cb433886bb0486 0x1f5c3ec87c714ae 0x2a1c67a83b30dbe) (w 0x2e742b185b306e6 0xe5c304830f1232 0x139e1a6871b1c6a 0x1ec485827f0551))) (q (q (w 0x18408384610356 0x158c2d9835d0496 0x5dc46e407b86e6 0x1f1c03d81ab9242) (w 0x2f9c1b983b30fae 0x237c716893880f7 0x1ec230c933115e 0x38d448d830f09ce)) (q (w 0x7840f2871b03a2 0x26ac3c0407b83ce 0x24641b983af0fae 0xabc35d8b2289cf) (w 0x2fa448d830f09ce 0x1f4485890f0bca 0x150c0e98a6b0a2e 0x18240f2871b00f6)))) (q (q (q (w 0x237203dc1e703c2 0x1f5c51089211afe 0xebe0338373075e 0x1aec19582af1232) (w 0x134c36a8be90e22 0x30cc0dd8bdb0bca 0x1ec30485ad0b66 0x1c6c71a80d3046e)) (q (w 0x1d0c1d944e783ce 0xd743e387d70bef 0x18e03181b88bf3 0x79438d84e71825) (w 0x1e14031806089cf 0x17c4512882f0496 0x24f40bb837b0852 0x139c496894111c2))) (q (q (w 0x34c2b1871b0b66 0x18e03381e7046e 0xdcc3a182510f59 0x251a230c4610d26) (w 0x24b44a088e11d76 0x2fd419588ab08c2 0x242c36a83f70e22 0x74405685430a8a)) (q (w 0x1c6c2d9806300fa 0x79c2d681e5000a 0x18e069823700f6 0x2a0c03dc59b1e39) (w 0x18a069c06714ae 0x4cc6e6406383b6 0x118609e81fc846f 0x20e41e082af04e9)))))) (q (q (q (q (q (w 0x30bc31a8ad913fa 0xfdc3108bc90dba 0x38842d6802b0a7a 0x2d0213ac0670e36) (w 0x1b642f2862f17d2 0x139e2d6853f0a2e 0x2e74485827508c1 0xc3c7a842758c12)) (q (w 0x16cc13a82e71236 0x4dc36f871b1c42 0x188429e86dd0016 0x18245ce85ad07ee) (w 0x1aec48c802b1792 0x188431a85e517d2 0x16b40158bc907ee 0x18245ce823709ce))) (q (q (w 0x2a13ac71b00c6 0x17945f48b411952 0x16b42a184f70a2e 0x55e0ab86ba88c3) (w 0x9d43e480bd01ae 0x18c27384610056 0x18245ce82370e36 0x21741d888f884eb)) (q (w 0x1ed44d5878f0fae 0x385a1d8c0670f02 0x246471083b1075e 0xb745f781fc875f) (w 0xefc1d7890b05a6 0x1aec38882af0656 0x2f6c5f484d30daa 0x6ec61986530bca)))) (q (q (q (w 0x1c6c2d98b9d04ea 0x9d630485ad00c6 0x20e43c4810511b9 0x19c54488f51e2a) (w 0x1be410782650552 0x1b7431a8ad913fa 0x18942a181211792 0x3a0400583f709ee)) (q (w 0x16cc14587c91b9a 0x41638d80630b5a 0x23d41d7c83908f5 0x18c2d981051216) (w 0x8c43cc410584ea 0x8b46cd82691022 0xecc395850909ca 0xd6c1ae83b181de))) (q (q (w 0x289c52b80d30fae 0x20e442e87891322 0x1b041b98be711ea 0x19c38d89191c42) (w 0x9c011854488c3 0x246c0fd80bd09cb 0x2464082807d08c2 0x18c38d85b30a52)) (q (w 0xebc75b410584ea 0x150411b87c91216 0x56a1d7c3731c42 0x24f40adc6730e7e) (w 0x19c4a388e11282 0x238c2f888e689cf 0x289c541835d06f6 0x19c41c8f150f12))))) (q (q (q (q (w 0x236c0ad89048ac7 0x56e03388ff11f6 0xaa4090824b0ac5 0x1c5427b83bf0a86) (w 0x1f2474082370016 0x56c41c84cf0e36 0x8de38d83af09ce 0xd7406983b106b5)) (q (w 0x295c51383730e86 0x21743c489910fae 0xebe033815b1072 0x139405e81fb09ce) (w 0x1b04294823700fa 0x41448c871b1c42 0x1c6c03185b304ea 0x8b41258106820b))) (q (q (w 0x264451387d706ba 0x303c45641078f12 0x16cc0838237923a 0x23d441c871b1c42) (w 0x69c2f2427586e6 0x17e428b83b18496 0x9d40fb830f1afa 0x38841b988f51072)) (q (w 0x98213ac0090e36 0x69c35d827705b6 0x35f428b85e517d2 0x9de004860903f2) (w 0x1c6c13b82751235 0x295c3eb8ae084eb 0x23d442e87891322 0x9de03383730e86)))) (q (q (q (w 0x151416d81331d05 0x7e40fd81430182 0x246a060c009000a 0x9d403e80c104ee) (w 0x3063048b9d0b66 0x1b542a282830e21 0x9d66198bdb07ee 0x16b413a80c11231)) (q (w 0x1438d80630c12 0x22b2060c1050012 0x1f6213ac91d0116 0x35f41d984d301a6) (w 0x118413a81f7061e 0x3884294837317ce 0x9de0ad88390e36 0x2a0c069859b15f5))) (q (q (w 0x222403d40d380ce 0xd743e687c7101e 0x22c453407b80ce 0x217403d837b11c6) (w 0x69c12580d30f12 0x35f426985170bca 0x9dc48d81f903f6 0x20e4004871b0b66)) (q (w 0x35f20d3c06702b6 0x1e240fc80d309a6 0x1f4230885d1236 0x14a40ad8839034e) (w 0x69e03380090b66 0x134c09989cf00f5 0x242c09085430a8a 0x20e40838d151e2a))))))) (q (q (q (q (q (q (w 0x41e033837302b6 0x134c28b83b100f5 0x150408381f71afa 0x16cc2948373075e) (w 0x2438d8e210d82 0x1ee0ad8839034e 0x21747418d151215 0x1c340998789077e)) (q (w 0x1b542a280d30e22 0x7ec6be814309a6 0x20e4004800503f2 0x1ea069c06702b6) (w 0x34c27383af00fa 0x388436085b30a52 0x30448c81a70e36 0x1ee031871b020a))) (q (q (w 0x23d2060c80d0be1 0x8c3e4890b1e02 0x50c4eb80051d02 0x2a1c5fc84f70f2e) (w 0x194465e853f0242 0x2e742ed8411042a 0x18240f981ed03e2 0x1c6c0318e2100f6)) (q (w 0x304c48d406380ce 0x1ec0f981f10e36 0x6042cd406380c6 0x1ee5cc882700ce) (w 0xb4c43983050421 0x3124485855f0ab6 0x1aec67a82af0a1a 0x110422c845f0656)))) (q (q (q (w 0x145c36a85df0e22 0x15041cf86531cfe 0x232c1b98c9f12b2 0x16cc4a8894f127a) (w 0x19c01780630d82 0x284c719892281a7 0x416033822d0fbe 0xecc15787cf0fb1)) (q (w 0x246c1b9830f020a 0x246a082ce79005e 0x20bc083c7e1045a 0x248403384290b32) (w 0x177c22f86bb055e 0x19445ed84d30a2e 0x16cc5ce81051866 0x7640ea80d303ae))) (q (q (w 0x3bfa069c0630bc2 0x75c0698035806a 0x1d8a069c0630bc2 0x10a453e8a2118fe) (w 0x604353410580ce 0x248c033802f11ea 0x16cc48e89210d22 0x56e03180d31cf2)) (q (w 0x28842148a2d11e9 0x19c4918ef11066 0x21fc38841a79242 0x39fc28b86d50bbe) (w 0x8565ce80631866 0x247410a8a8d034d 0x17842d9815b03d6 0xd6031803501a6))))) (q (q (q (q (w 0x178401a81ef02b5 0x108c3b2403580c6 0x34e4a189731172 0xd0c082c10517ed) (w 0x1d92069c06701a6 0x22dc4b589410686 0x24740eb80d312ce 0xd42f085b31cf2)) (q (w 0x39c4fa40d380c6 0xd6c11882c1060e 0x1da411683b31732 0x1d5c44a87e113ae) (w 0x253c49e818106e6 0x39e401788fb12aa 0x28b45158b2482b7 0x259c437890106e6))) (q (q (w 0x4120d3c94312e6 0xbc670410580ce 0x248475f8104842b 0x69c73c86c102b6) (w 0x18c01a85b301a6 0x1d04082892081a7 0x1f45ba890a82b7 0x22e40a48e370cda)) (q (w 0x20ac52789d7160e 0x19cc5168181105e 0x25cc4b3886f1202 0xd0a0d3ceab005e) (w 0x17842d9810503de 0x25ac24c815a820b 0x69c3a085b3020a 0x17842d981d9123a)))) (q (q (q (w 0xd6031803501a6 0x2462031c71b1231 0x181c01ac71b006a 0x7642f040d39246) (w 0x17fc083883e820b 0x19c3a085490b66 0x177c22c8da7055e 0x34c01a851d0bf6)) (q (w 0x152401789be820f 0x16cc0838eab00ce 0x41e0698741006a 0x41c06985fb0209) (w 0x23d47098920820b 0x15242ff88331442 0x1d0448e80670b66 0x18c01a80d3020a))) (q (q (w 0x1f9c514885c806b 0x18e0338839012e 0x24f2069c6ef17e9 0x1a444a741058d22) (w 0x283c52b8cb6820f 0x56e0338bbb137e 0x21da062c32b0189 0x7bc45641a788b2)) (q (w 0xa0e033876a84ef 0x19a41ca83cf1635 0x29f44288aa50ec6 0x19cc24c88891122) (w 0x2412160c429164a 0x19cc4b9435b8ce6 0xec62148b94875f 0x117e0338bad1459)))))) (q (q (q (q (q (w 0x11864a7807b11f5 0x1322267c69112a1 0xcbc3ac44c985ba 0x143618783b689cf) (w 0x2a022a0c38111e1 0xe8458f45638a2e 0x177e6d488dc8b5b 0x237c47b8b9b1e6d)) (q (w 0x31dc47d45f99266 0x1664214862191c6 0x36a447d462580ce 0x1274064463591c6) (w 0x1a9e50c85ac8cab 0x35f236ac49b1811 0x82c78646db97fa 0x10404381828dcf))) (q (q (w 0x288423e85990be2 0x126c300883314fa 0x21e03384290d22 0x2dea0c1c0670da9) (w 0x156426a46d58442 0x1514269883c89ab 0x3ac237cc0670a86 0x8843174731843e)) (q (w 0xec4482473587e6 0x1a9e3538b248e73 0x147628b851d17b5 0x22ba3abc7411d65) (w 0x19c5bf47658116 0x10a470e85988ed7 0x1474734477b80ce 0x256228ec03517b6)))) (q (q (q (w 0x1a444ac47ad964e 0x176c1bb8cba8f5f 0x11dc2358bde86ef 0x11cc300447780ce) (w 0x28844eb88330392 0x19c23b859d105e 0x11de03389b088e7 0x72a0e3c067038d)) (q (w 0x19c29741cb80ce 0x180e03386028a5f 0x7222ffc0670bfd 0x19c2ce41c980ce) (w 0x166e033859a8b3b 0x18022ccc0670b31 0x19c2fe460180ce 0x14ce03385328bfb))) (q (q (w 0x14c229ac0670a69 0x19c2cf453180ce 0x1ee603389ee8b3f 0x11fa23ec06708f9) (w 0x19c240447f80ce 0x1e4603387908903 0x26623d8c0670f61 0x19c4df47cb80ce)) (q (w 0x1f9e0338a688f9f 0x2df2406c06713c1 0x19c5d0483d80ce 0x217603389ba90a3) (w 0x26f2439c0671885 0x19c3cb487780ce 0x21fe033889c8f2f 0x276a448c0671775))))) (q (q (q (q (w 0x19c39d489d80ce 0x22be0338bb08e77 0x2f2a46ac0671921 0x19c61d490f80ce) (w 0x1b1e03386c69263 0x30f24aac0671835 0x19c646496d80ce 0xe7e033839e92f7)) (q (w 0x33224ccc0671821 0x19c61249a980ce 0x26c60338f249357 0x32ba1f0c06707c1) (w 0x19c4e049bb80ce 0x26fe0338e14937b 0x31aa4e0c0671afd 0x19c4e249c380ce))) (q (q (w 0x273e0338ce6938b 0x35aa4edc0671805 0x19c4f449e180ce 0x1d9e033876693d3) (w 0x1eca4dac0671369 0x19c44d47b380ce 0x12a603384a89137 0x2892416c0671059)) (q (w 0x19c44649ef80ce 0x268e03389a2911b 0x2bc24c7c067131d 0x19c33149f580ce) (w 0x27f60338b168cc7 0x38c2500c0671ae9 0x19c44b4a0780ce 0x28660338d42912f)))) (q (q (q (w 0x382250dc0671c9d 0x19c54f4a2580ce 0x14ae033852a9457 0x33da51ac0671da9) (w 0x19c77c4a3b80ce 0x2676033899c947b 0x3af20a7c067029d 0x19c5024a4180ce)) (q (w 0x29160338f16940b 0x398a527c0671515 0x19c6264a5180ce 0x29de0338f1494d3) (w 0x3c02540c0671e51 0x19c4af4a8780ce 0x2a260338e1092bf 0x38ca545c0671c1d))) (q (q (w 0x19c5664a9f80ce 0x2b360338efa958b 0x198256cc0671779 0x19c64e466180ce) (w 0x221e033888695c3 0x255a2e4c0670b91 0x19c77e495780ce 0x1a76033869c95cf)) (q (w 0x292a4e8c06713a1 0x19c7654a4b80ce 0x19e0338eb895d7 0x2272578ced31139) (w 0x115462a4afb901e 0x2c1625e86bb17ba 0x89258bcb510a39 0x194c6b84b1b804a)))))))) (q (q (q (q (q (q (q (w 0x2c8e19f8d02963f 0x194c1a28d7b163d 0x1d0c48d4b27841a 0x2cce40f85329657) (w 0x15bc25e8b5519fd 0x2d0e0e388f49683 0x275c5b0c1cb11e9 0x8441c582fc96cf)) (q (w 0x238217ec3c1062e 0x361c586431783b6 0x19c44858a870bf2 0x1ccc58286bb02ae) (w 0x2c62582c71b0e32 0x7cc58282df077a 0x39cc5b2865303f6 0x1da44eb80f50e1e))) (q (q (w 0x14c440e8b071042 0x1b746db81e7150a 0x247c2a485830c26 0x2c162b7857f0e32) (w 0x2c3630583bf0d79 0x2c165828b198e16 0x31625b4c2db1215 0x2dd638d8719150e)) (q (w 0xb6c6938b8b14e9 0x1da45ba890b16f7 0x2a14298882113ae 0x182c0fd81f303ce) (w 0x2c1458c870f0ca6 0x15bc2a48733123e 0xa141cd4b058b06 0xbf41e086bb05f6)))) (q (q (q (w 0x123c68a42fb8e36 0x14cc1e7878100fa 0x1e2c3c68a47146e 0xbf453b88f485fb) (w 0x242c17d82af1232 0x7cc0f38a8516f6 0x1c3c329860b03f6 0x247c26986dd1632)) (q (w 0x15bc2a48613160a 0xbee38d87190b06 0xbec3238b0d191d 0xb8c59542fb9656) (w 0x27b435b86810422 0x1c243778b651692 0xb7c41142fb85f6 0x34e06982109047))) (q (q (w 0x2d8a17dc2fb1cc1 0xa0438687150dde 0x1bbe6788bc50ca2 0x248448e8a83183d) (w 0x2c160e3878911ba 0x1832586c73311ea 0x30258cc2fb0af2 0x236c3b189d90b82)) (q (w 0x23ec32b88ff11ee 0x1ccc41c8b048183 0x20e43b28a4e9073 0x247c060891d0e5e) (w 0x7cc54287190e36 0x6ec61c8cb503ce 0x132c24983c9163a 0xbec2bc86ed1632))))) (q (q (q (q (w 0x3612060c9291656 0x187403e8e850426 0x1cbc40288471852 0x202a0ddc3d70926) (w 0xbee1cc8bdd000a 0x24da30ec17713dd 0x1bba38cc8eb06f6 0x2462263c929098e)) (q (w 0x2a1417d8b0d0356 0x8420d5cc330e36 0x24a45958d0f163e 0x69c0f985e485f7) (w 0x1c4437682fb05be 0xbee49480c11656 0x145c30986db0db9 0x6ac2f28c330dda))) (q (q (w 0x131c0f381f30c12 0xb7c0d382fb068e 0x84406089291656 0x24a45958d0f163e) (w 0x181c26380c116a2 0x201423e40c18182 0x1cbc0e5878d123a 0x2d9c40441ab8e66)) (q (w 0xf5c40e853485f7 0x9445c341bb8376 0x23ac48184c7926e 0xbec614461391a6) (w 0xefc305871485f7 0xf5c3d846db8d6a 0xbf448e878112be 0x7cc48c8a851a2a)))) (q (q (q (w 0x15242b7891f03ce 0x33747ad42fd8e66 0x7e438e82fd0dbb 0x1b0436d82e7055e) (w 0x2d0436e42fd8182 0x30436086db05fa 0x240c38c84c685fb 0x382c17d88d311d6)) (q (w 0x3d5c399891f150a 0x7cc0fd84931a2a 0x398458e860d03ce 0x2d9c41042fb96a2) (w 0x184c39983d70a66 0x3454542836b1c16 0x1c2c0f381f30782 0x2d0448f89ed03f6))) (q (q (w 0xbec2a485790ade 0x1c742f982fd19e2 0x304360861503f2 0x2c7217dc7331216) (w 0x34345a082fd96a2 0x2f415544c799e2 0x24ba309c2251d06 0x238c47d88cb1c5e)) (q (w 0x240c5c388ea8db7 0x6ec4698719126e 0x13a4542891f0db6 0xacc31882890496) (w 0x134c28c870d178e 0x68c21d80770b62 0x2c8c1088613000a 0x79c0f981fb0796)))))) (q (q (q (q (q (w 0x1c745a88e610c1a 0x30436081f9164e 0xbec16d84c719e2 0xb6c30581568347) (w 0x26cc5b288228377 0x68c2bc81bb044a 0x3043608b270e3a 0x35f20d1c2fb05b6)) (q (w 0x13a42a181e71bde 0x2fc45a889ed1692 0x131c0d1864713fe 0x185417d82db19e2) (w 0x68e06086c103f2 0x2fc40ddc0091af9 0x79c30a8221017a 0x393428c82a50552))) (q (q (w 0x2d245918bf519be 0x1af422d89ed0996 0x191c3548e5d1a1a 0x96438f42fb99e2) (w 0x26cc6258ea88877 0x89401282a90876 0x3aa217dca7b05f6 0x10ec1088265067e)) (q (w 0x29ec17d8e83054a 0xa9469c82a885f7 0x30436082fa8877 0x13c71344c78346) (w 0xe2c14480770012 0x132c261871f041e 0x1b040f981a30d76 0x136c310404f8182)))) (q (q (q (w 0x256a03bc94d129e 0x11f421489691852 0x2a0c40280770513 0x23d40e587890f1a) (w 0x2d3c28c8c05150a 0x1ac43058e85178e 0x1ccc3978493097a 0x7e40d180c10d82)) (q (w 0x307c472462183ce 0x2bf2312c62509b6 0x23d448f89250852 0x2a0c40280771242) (w 0x2a145b087890f1a 0x158c64046db8e66 0xfdc68a86db17c6 0x6ec21e45638d82))) (q (q (w 0x6ee247848d07f2 0x2ca405d805502b1 0x1c7c28b81bb0732 0x1b042b18b1d1a5e) (w 0x7e448581a30182 0x3b5c713871e8377 0x1af438581bb000e 0xf040f381fb0c42)) (q (w 0x32c40278681050a 0x83c10581f30c2a 0x33c40d180c10d82 0x1832027c4c71216) (w 0x380c10845639ae6 0x1ea310c6c1164e 0x14d236dc1290b82 0x8742cd46dd950a))))) (q (q (q (q (w 0x275c54181c9043b 0x276436e88211032 0x1b7639984db0bf2 0x239c47f80631265) (w 0x2a4c36d40638dba 0x234c4b4893711d6 0x1b04031865707ae 0x4a423040639a2a)) (q (w 0x232c49785c109b6 0x18c471894f11f6 0x131a031c621123e 0x1886485846185b6) (w 0x7e40f981e700c6 0x2482031c1a303f6 0x2e644ef46db8346 0x317c31346dd838e))) (q (q (w 0x14d42a483cf17ea 0x1e2c56f8a4719c6 0x191c54286dd0f12 0x7e447a85290e66) (w 0x30426d81e703e6 0xf5c63b88ea8ddb 0x1bbe26d852900ee 0x2d7c2d984210b31)) (q (w 0x15241e786ef163a 0x2a0c5238ce30a6a 0x1bb436e87890f16 0x68c47a873309b6) (w 0x2a140f381f30182 0x7e40f385290db6 0x36e2385c91f0ddb 0x2428e8b4d14ea)))) (q (q (q (w 0x2d9473087dd000e 0x1c44323851909fe 0x7ec0fc81e70e2a 0x179238cc56f19ba) (w 0x24722f2ce61034e 0x1d96397880508fe 0x17e44ec81490439 0x34543b2878d1056)) (q (w 0x2c7424984c71216 0xefc2f2851717c6 0x150c1e784d30e32 0x1ccc385856f0a8a) (w 0x68c0fd81f303ce 0x2d0a10ec0c10d82 0x1c842cd45e58e66 0x1e245138a8306ba))) (q (q (w 0x17e412589d90bca 0x131c625890b009e 0x2f8c38687110d6a 0x140427f85170a32) (w 0x1ccc269860501f6 0x68c0fd81f303ce 0x87409080c10d82 0x17e630a8cb08bcb)) (q (w 0x14fc5938cdd07ee 0x247c06086c1179a 0x1bb41458e8f0dda 0x12321fbc5e50c42) (w 0x50c00480bb104a 0x7e40f38bcd08c2 0x68c2f2821d03f6 0x1bb448f83f7097a))))))) (q (q (q (w 0x68c49086ed1d1e 0x185417d85f2843b 0x15bc3238715077e 0x150c0b78d7c85f7) (w 0x79c38c8e030ac6 0x6ea0b7c56f03f2 0xeec1f481a71c9a 0x2c740b7833f077e)) (q (w 0x79c25e89c908c2 0x2c9c0fd81f903e6 0x87417d856f19ba 0x5be0d180c10d82) (w 0x236c47d85c10ef5 0x6ee214891c834f 0x1e342ef41ab8356 0x4842a283cf0eca))) (q (w 0x242c68a81a70356 0x2f8c1df8493098e 0x301428e84d30e32 0x1cbc17d86db02de) (w 0x7ec0f981e70e66 0x3043608cdd0346 0x16f8ade 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,5821333837407952465225612857171982),(1,220453289410566),(7,1188999232510689289),(9,50180588158495484168964535844237295656),(15,109962371203209),(16,109412682498185),(23,516155),(24,1049437680969285774),(25,933978),(26,1094496220117393614),(37,60149858993932109143391506798454603816),(39,616566985646655282973555114113),(46,1294399),(49,338961285112139076742887232058228900634739),(50,12987016787981905682449),(51,10551893428620440625174),(52,981886983818403975),(54,72845455256518530608226440),(59,856720401538786439463030382670),(61,3394610782212584628246),(64,13208386731213306257446),(66,932332544376094855),(67,2596388617443686692412723164315665),(76,23575750664013640577925126),(82,1040445877024596103),(96,1121528813466951794),(97,117658348617879),(98,114857140314786373384503353),(99,9150454358653925695640),(100,4169378535808904175633),(104,968387730009702535),(105,75264598474125007253766312),(126,1777775),(130,113262583472192),(131,119860592762970),(132,846779546699415615),(133,194071386259504),(143,7600761199081552486428),(146,12953313296),(152,3172948079714691530758),(153,15637995687),(158,118207768879242),(162,13577312604388663763017),(164,1288079525166702606),(167,8782503735888970096005641551355918),(169,972895731106586825),(170,106113543315537),(171,8892267494516890919078),(172,6936818043812565958807),(173,2596448044005959998411279717335071),(176,73752481730198266766049433),(183,9187564039927041106049),(193,316945899096179477577526927377),(194,87421711769734),(209,9187564039927309541505),(212,123709286916303),(213,62264439379995968198066190),(217,837748703112069185),(218,8523413690482456576143),(219,279803768429039432424491483185),(221,13825171531),(225,8855450578558924349505),(226,792729751819272330),(227,1288063580369010710),(228,1288063580369010702),(229,1288063580368977934),(260,222104838832168),(266,1441222253865295928),(270,9187564039925564653697),(276,128104850071567),(278,175926223003696),(279,7302553858654636839461814853500998),(283,10552465430854100049946),(287,74962330121229603585056975),(288,118209916428351),(290,1121515067826962569),(311,47189460052425859839010432891090083866),(313,599232500292500697545736077446),(314,113259361591311),(315,12953296912),(321,38689795606209990949986364),(323,1085463728604979342),(324,827013467521006111746291261454),(337,12416393279),(345,1121530462130905240),(347,8486470663288824971407),(352,571962454362970396241179566140),(355,995413729243398294),(357,15089576277628300705802),(358,33851841631294956146851856),(359,8117540284311528013854),(360,842269349196734606),(368,208923316158524),(370,1121528812259319953),(382,8892344073855182692552),(383,1044962122311000233),(391,136349642924089),(392,297140974715081595626671513649),(395,1013415479945461788),(411,136905372278951),(413,14462787817083144306712),(417,1080977169931051089),(420,136901614207129),(422,136352328261784),(424,136351858401432),(428,1414163272303001642),(429,131951999426590),(430,1414163272302936090),(431,1414162721943142426),(442,569518312424582741825109966982),(443,73148535495878545707294877),(446,224854490456104),(451,4949432886693967323635782427803794),(457,106115557032093),(458,1657386792259428431),(459,105565801365660),(460,569519219266552935536223912070),(463,75264524642039040540418107),(466,4219253764885110406635521900691482),(467,792729752087707787),(469,1801475039548522526),(471,131956428611680),(472,1630365194092503119),(476,968382784086392978),(481,9150666051479267508390),(482,216059672625224),(495,25995004526041467670028294),(496,846849518089030855946956030024),(500,72846488427326089177825432),(501,8486344543253510054022),(517,8855450582408893153424),(519,103367622207080622914215958),(521,1121528813870252208),(522,136905439715529),(524,8892123369431062618246),(526,1049431081818857606),(529,8265069165717538734161),(530,1794162),(531,79172421296209),(534,1711504205560905788),(535,1558295504352436235),(541,1049465168827113642),(550,1116980128896524377),(559,316941969902793790643788800031),(560,9187564039925564563585),(564,152227352245898735853383168925775504158504809707254201441722163272),(569,2596423281275980905121596775325722),(571,38690090862204860565749816),(572,1040455769877454919),(573,8855139767503949258778),(574,12322920481182758551566),(575,12322920481182758518798),(576,12322920480632667160590),(579,227808473316528056540720521230),(593,8855148803289835233310),(596,4464630040274173149244),(598,33853465102418673280843848),(602,65894168840374084862853258),(605,116562259992721),(610,132505379938449),(612,1085494517279613073),(615,123159127646304),(618,2454453841690544221455374980022290),(622,936862533691826311),(626,118761685377159),(627,14315218372491477352488),(633,120410953375858),(646,96723215838848410381172784),(647,3579078221850571399216),(649,8523413693231168536710),(656,936862535235526815),(661,2596420805395902334365445023817759),(663,1540279456911474758),(664,1540279456911474710),(665,1540279456911376406),(666,1540278906820018198),(672,1116978477548445757),(690,36271058496239748084465688),(694,972895730904850567),(698,119311441690777),(701,123709622419609),(702,1035945575462789271),(704,132505110650929),(706,136903761952921),(707,1040445326933483655),(709,1117015867454570648),(711,1927601120164192287),(716,1558296054712647754),(717,1558296054712647706),(718,1558296054712582170),(719,1558295504352788506),(720,8302021240249109840075),(722,133055739748507),(725,132505044328590),(726,11806492730053185994799),(727,38689205305894383349358621),(738,846818694760842776950768074774),(740,104580127104928642834628634),(747,121510733349021),(749,123709890822301),(751,10552240221735673389070),(752,123160135155868),(753,3023201),(755,4280140074392048091196),(756,871584748658485019621448228951),(757,1585333595798102089),(758,316941969902744236751350611990),(759,34760233285634986286137366),(760,1558296054712623130),(761,1121528813870399662),(762,10551929466763308425241),(763,1441187619047702584),(764,9187568552323835084968),(766,12987084341976316444752),(767,1585337444088905816),(768,1585337444088905808),(769,1585337444088873040),(770,119861331779735),(775,1040437628540108969),(777,569514684245027216106227630214),(782,27808651491857247890653213),(786,57493451763431847471913946717910327327),(794,708163967980821409511898595342),(795,8080516174183870578843),(797,36573880323514957748928556),(798,13355938159206903439402),(800,1819487788052316189),(801,7627077366491404415415201427030088),(802,297139463225581012236298698758),(810,4169378535259148361745),(811,8486430102296889712670),(816,126035239583788745976668242),(817,940939006663066538414115741722),(831,576504186167091222),(846,316949224232501751111798472760),(847,8043645193034236928064),(848,15089729419809256800296),(851,4722875440209435525167),(852,1121529363625943209),(867,940939013525417476616874319901),(871,11678195775),(874,1040428282691068039),(878,86445058993852979754557462),(883,132506654736553),(884,1414232548045086746),(885,1585329197751689233),(887,470989015545533022415231947125150030815263),(891,134706416476340),(892,4381532833944430458716821853388814),(898,1711429986982305821),(905,1121523865060548665),(920,1121523314097250473),(922,1040455773166362759),(924,109416641823901944197537822),(925,233105055924286),(936,213856219643910),(937,8486466158039661658246),(938,216055242899462),(939,16107962497),(940,213308745809960),(941,220457719136328),(942,222652312666118),(943,224851335921670),(944,224853617901608),(945,1504252308690165830),(946,15680660275100226469902),(947,4722861932161144586302),(948,3547451),(949,38689684925745548692537370),(951,3350797),(952,13614057440757258764296),(953,3514641),(954,3547409),(955,12618469225971206258775),(956,869297544769167533),(958,8043492070650799120522),(959,132506721951920),(960,1360119526280519694),(961,3514653),(962,3547421),(963,1085466478122492076),(967,3514655),(968,4722861912915596984334),(969,8523368657784717525126),(970,216057524879400),(971,237503102435390),(972,220455571390504),(973,3187015),(974,7121253956603356496011),(975,3186983),(977,17531343052985563827470346),(979,17531121683048928624328710),(980,3350827),(981,218258695880776),(982,1117025762320228430),(983,136353267253359),(985,12323352843240465891342),(987,3547439),(988,8356652372350208401395432087339056),(989,3186995),(992,3350835),(993,716152614698401838),(995,3383611),(996,837765749099577482),(997,495431697299800093),(999,4722861932161144651838),(1000,7859263338288086687922),(1001,3285329),(1002,136355079839911),(1008,3547457),(1009,222656742391880),(1010,3099395317538511470598),(1011,29319845722916825541869616),(1012,495449291432329278),(1013,842269349062525062),(1014,1013428677374484683),(1015,224306009833544),(1016,1090003059340124272),(1018,30830486416546749686562822),(1019,21269879222946439962345228523874533407),(1020,3187019),(1021,181972664418344),(1023,9187577554024525258919),(1026,3481935),(1027,3514703),(1030,1585329197751664657),(1031,3514715),(1034,9150670554527931392200),(1035,3383639),(1037,316947410253454002462005059606),(1039,3514711),(1043,2842911),(1046,4722861911817964634138),(1048,9150670554527931400392),(1053,968387731083485319),(1054,4464630040273904713784),(1056,968383331963191431),(1057,127008760782983),(1058,3449191),(1059,3481959),(1060,1121528813870399654),(1063,34759827421229969580310534),(1064,1288061931101593622),(1065,3416427),(1066,119857237205085),(1067,136353804386393),(1068,96718788228421268221132829),(1070,227057741971518),(1071,72846045570359781437407376),(1072,96217938935951),(1073,8523206506205483950226),(1074,1035947768780972122),(1076,3383667),(1077,287236849790274271574143680582),(1078,3449203),(1079,1008926177123631179),(1080,284755528844466903999616098330),(1081,4722888950459702665245),(1082,222657614946376),(1083,38690090862212007122681912),(1086,16643956851),(1087,230906032668734),(1089,995415928132460742),(1090,4237642502641024141854741353080864573997088808),(1091,4722861914566542352401),(1093,1523775),(1094,508950192763306001),(1096,228707009413182),(1097,34760602274561305340469327),(1099,4722861914566945112112),(1100,132502963200105),(1101,4722888960906808229950),(1102,235304079179838),(1103,132504104632497),(1104,316947410474810426097557692478),(1105,8486488679886492393677),(1109,1080969473349263407),(1111,35063091961364546388115530),(1118,1089950282781990928),(1126,1117015867252736089),(1128,1117015863091470423),(1130,1012735901500022914025269682194),(1143,13577884615420161097793),(1145,747772005199160333164104368142),(1158,131951999442974),(1159,4722861911267604774938),(1160,8264925050529462878257),(1161,131956831797359),(1162,75264524642109967430238414),(1163,119860459298951),(1176,4722861912915597017110),(1188,8929206021953145167936),(1194,4722852921662146830365),(1195,846824135369716858559388114966),(1198,16644980853),(1201,1085473625417834557),(1202,7896134288640320413774),(1206,12322888955985366491143),(1210,7932816108707785031814),(1213,12322920488329584156742),(1215,111834788989416825252872242),(1217,1121502422705234089),(1218,131956832059503),(1219,14832836817),(1220,12482633771),(1221,113813011112078),(1222,747749031476021552104815714321),(1223,4464607515129210863678),(1224,3383583),(1225,2629919),(1226,9150621011629736509529),(1227,113259361722383),(1228,6774859662702258768415709498835023),(1229,10589007594799875194928),(1230,871584749913088801013112774748),(1231,932357836364963985),(1232,136349643186265),(1233,4464607515128942428222),(1234,3449209),(1235,3088705),(1236,486442091439153181),(1237,616566985867583820107105157180),(1238,9150593952648576835612),(1239,284753715345052500267926495246),(1240,227057741971515),(1242,4464634545523806371902),(1243,83022926962826),(1244,2892063),(1245,60477502087216),(1246,4722861932160876150846),(1247,495431697098489898),(1248,12765561280206010277917),(1249,62129386946622),(1250,4722884453456339779622),(1251,9150666051479267770566),(1252,972895730972352647),(1253,1040449725315334286),(1254,977397681265098894),(1255,38689906390267671071047742),(1256,2596448044913134028016010284892207),(1257,954876934080757899),(1258,36574249204355436173115448),(1259,3547423),(1260,711654509138894875),(1261,4464634540575601393744),(1262,3357573160184586690577),(1264,4722861914566743687197),(1265,12482781247),(1266,16108011631),(1267,12618090910408166268998),(1268,29319845686888028321480733),(1269,38689205292383034577305622),(1272,8043712770668483002454),(1273,1013423728900579470),(1274,62128984121386),(1275,284757342233196325944452268046),(1276,936862535705477259),(1277,1085481323408703627),(1278,576493741612089391),(1280,227057741914171),(1281,117657944973335),(1282,272365548764086810580443414542),(1283,62126769528879),(1284,1445688469694529562),(1285,3121505),(1286,87420771614766),(1287,4058720581118111186975),(1288,11806492703664571375664),(1289,3514721),(1290,2892097),(1291,14020102016151365050397),(1292,4722884453456608215082),(1293,227057741578287),(1294,120407060603014),(1295,102814874558598),(1296,3383643),(1297,4280054497751045759005),(1298,436899747295903791),(1299,3416379),(1300,2580767),(1301,38689684790613918022451238),(1302,12765561280205473407007),(1303,3099395317540793450536),(1304,1013431426891784399),(1305,1040449725382910154),(1306,38689684948263546493845530),(1307,3481903),(1308,932332543839166598),(1309,4722861911817964568602),(1310,871584748658467005222938746971),(1311,13872528070710058090552),(1312,4169459592355658563631),(1313,31131758528153741401669642),(1314,4722888962556209889342),(1315,3449175),(1316,34759975017706603835285526),(1317,26599578080276728162500630),(1318,3088727),(1320,846820508149126327687409426454),(1321,136354475982937),(1322,2892119),(1323,3416445),(1324,1121530462063755417),(1325,7121294495597676847276),(1326,842269348727054478),(1327,932341891634380959),(1328,842260551895761030),(1329,213310893555784),(1330,1080977173152391232),(1331,102815008776326),(1332,100949364658410351719751694),(1333,788217356300238987),(1334,842269348257251467),(1335,1532018),(1336,842260551560183942),(1337,932341340804694166),(1338,1085473625686343855),(1339,10552519480646496935958),(1340,842272648134213766),(1341,136905372336297),(1342,3383631),(1343,2892111),(1344,708174245916458614943049252976),(1345,3416411),(1346,117658348617751),(1347,708167595791243862386629926934),(1348,10551929455767118389273),(1349,1585337444088872989),(1350,16644833409),(1351,842259997576028190),(1352,62871780463815627174445190),(1354,113260301770782),(1355,864793938631483456),(1356,1089957978155278366),(1357,842269899086766219),(1358,932347939015483531),(1359,871584749101432061770966499425),(1360,132505715417264),(1361,72543814295617704243101838),(1362,3481969),(1363,16107552879),(1364,123159933321309),(1365,8892371093803075444872),(1366,1080987070167130256),(1367,968388282986913931),(1368,1040445877024571527),(1369,284757342233196325944452268058),(1370,11806492703664302841873),(1371,8043712772873949134986),(1372,132506721845420),(1373,1085469226834428073),(1374,8523377664984039940300),(1375,9150670554525783654568),(1376,968388282986643591),(1377,7084382987553988771984),(1378,38690090835187110823575608),(1379,986406530055766216),(1380,72846267097939996992471174),(1381,1085495067438088337),(1382,4178636939805184104245474617450518),(1383,1035947225669755014),(1384,968361341193633926),(1385,118208171532426),(1386,113812742193233),(1387,38690090862210908685041720),(1388,4722861932160876003357),(1389,1918659564040838266886),(1390,1116979576859156510),(1392,38690090857701260938379324),(1393,91277957943856334436089870),(1394,128108541042822),(1395,38689795687278083180191806),(1396,117657945956491),(1397,38689684921226004602806294),(1398,936862532081139847),(1399,1666398390298755122),(1400,38689684921226002723741710),(1401,316932297389292601654705995802),(1402,8892199940523017183388),(1403,1116994973847191595),(1404,132505379938511),(1405,190773858254910),(1407,87421509361679),(1408,3121467),(1409,13023977843318680387640),(1411,3481963),(1412,103915594293390),(1413,96218677321870),(1415,1103514963975757970),(1416,74962293182684565748416680),(1417,134706416214162),(1418,87421443301514),(1419,69521536658088626178605256),(1421,126455112851599),(1422,1085491220020134095),(1424,1657386791789264913),(1425,1121515068766822581),(1426,208914793332796),(1427,1121529364297031849),(1429,1572993),(1430,1121523315305357481),(1431,202317723467824),(1432,1040449725315760270),(1433,1932092624492609558),(1434,864776894657568827),(1435,118211594215559),(1436,9187311814154826997899),(1437,936862535503962271),(1438,968388282987135177),(1439,8855301946026721869968),(1442,123709622509772),(1443,8929206034605582499975),(1444,136904298930380),(1445,133053592002706),(1446,121510196502728),(1447,1121529363693240532),(1448,123709890977992),(1449,113643749955257344492765209),(1450,9187491979034602627275),(1451,136903694680169),(1452,9187577558973267247304),(1453,1914090322020352042),(1454,932356186829086879),(1455,1085491219147604166),(1456,1288116359007485966),(1458,132506252378321),(1460,132504104607790),(1461,119310837670039),(1462,792729753094414482),(1463,136905573990569),(1464,79167991570447),(1465,95667175546895),(1467,10551929457416385806361),(1468,7626978365443625745080110658600985),(1472,4722780864068645937214),(1473,4058720595413238890558),(1474,127007620407462),(1476,1121520016703504534),(1478,1441187619047669789),(1479,15906611372),(1480,7505387856700236711194163241508891),(1481,1085497268139204777),(1482,199019188731978),(1483,981899081869263046),(1484,1288079525166702614),(1486,132506722214096),(1487,136355885498585),(1489,56826413405907541311045770),(1490,1117024664621293736),(1491,1040449725517127830),(1492,1558298803491651610),(1493,114363102093451),(1495,38689205310399632647012378),(1497,9187568539678377894089),(1498,1040455772025503878),(1499,4169450606599229636687),(1500,1040455772629491847),(1503,1035924132972314758),(1504,1855553423006335036),(1505,38689611138754958726750256),(1508,98416425255046),(1510,118761685926023),(1511,114363102478471),(1512,932356186828890247),(1513,136901546647641),(1514,132506722107596),(1516,136904768421977),(1517,8486475169637500305608),(1518,8486466158589753508040),(1520,75264635363109005894017224),(1521,1121520017039089872),(1522,29319808793404828972982298),(1525,6936818044362321772691),(1528,8560329705974331457736),(1529,74962256293718159898493070),(1530,1121530463808970968),(1532,15436726383),(1533,75264561576132708304060583),(1535,1711434386572542012),(1536,1842020078430904330),(1538,75264118786712700272099528),(1539,29319845736435321072132110),(1541,1040450275608510671),(1542,1121528814205984976),(1543,10551893428619366842385),(1546,123623216985053249499414538),(1547,224306882388040),(1548,1085463728873529489),(1550,9187573055923462799573),(1551,1558295504151109661),(1553,86745150432799751211188272),(1555,1040428282691272873),(1556,12322888959833724805134),(1557,72845492303143909704466573),(1560,7895918079570966880271),(1562,7084401001952498221200),(1563,12175256455500821782571),(1564,9187573055923462873301),(1567,58337570675922776699854991),(1568,15975456864323064266808),(1570,12766061180315008196639),(1571,1914090322020548650),(1573,136902151184556),(1575,9150521906047507890285),(1576,932341891634380939),(1577,316949224306266196763780513840),(1579,36574249204342790111494173),(1581,118761684787223),(1582,36574249204355434696605725),(1584,33853797224871843798024232),(1585,1085487920612253835),(1586,11584825526706189361181),(1590,13577380161132323209296),(1591,75264524642109967228846280),(1592,126456723005504),(1593,1751932692720738310),(1596,8929206034601757237383),(1597,972895731106177177),(1598,1711438234930520156),(1600,8929206035155875692742),(1601,1085494518957547718),(1602,1085494518957662409),(1603,1121523315976626377),(1604,132506990485703),(1605,1085495067505336465),(1607,1121530463808970936),(1609,130305953980587),(1610,116008611299462),(1611,986374640459923590),(1612,916177787583101432530488442964),(1613,1630363544825077837),(1616,11879637135),(1617,1711434386572714076),(1618,127008761258150),(1619,8892371089404827590823),(1620,1040450275608019079),(1621,15200693613227263066160),(1622,968358042658750598),(1625,106115557187752),(1628,1089990971021205705),(1630,132506655137993),(1631,118761684885527),(1633,1884271),(1634,66499000730108219589451930),(1635,1121523315976298665),(1637,9187564043776405405867),(1638,133055068405939),(1639,9187523510829668040878),(1640,12618090908207934595091),(1641,1121528812594897041),(1642,136903762043084),(1643,1121523315976560841),(1644,8560329705974532849870),(1645,1121529363693281496),(1646,1121529364297220297),(1647,1121523865061171353),(1649,12618090910408166268950),(1650,4169432588352093806640),(1652,1085463728873414798),(1653,134706416484541),(1655,75264561576132710451806408),(1657,132506990280785),(1660,87421241901083),(1662,1044962122311327951),(1663,8486479672687237652682),(1664,13208386731213306257478),(1666,134704336044232),(1667,113809252556943),(1668,9187573055923462873297),(1669,716156463526068362),(1670,9187564043226247192752),(1671,1121529912375124149),(1672,1585329197751697487),(1673,114363102224523),(1674,927828394320977935),(1675,64383048328715367900954771),(1676,11806713414681264357435),(1677,487302628425351566322527176500861863526471),(1678,72543814313632103021019278),(1679,3579078221850168516630),(1680,777460801270952862130324717608),(1681,13208765033582005379170),(1682,121510599155912),(1683,1085473625216540847),(1684,132506722107595),(1685,9187564043225576104141),(1687,1121528812595175628),(1688,1085485721589465289),(1690,1085495067505270953),(1691,1117015867454570701),(1693,8043748804420351656137),(1694,113812742193227),(1695,2140056527769685803014),(1696,1013430876934668495),(1698,132505111461993),(1699,7261699391402596966824423400988770),(1700,544759813907237043329574289551),(1701,108202919603130170362896454),(1702,12765583798204147130397),(1703,1089990971155439762),(1704,1040450275608486035),(1705,1040449725315375251),(1707,134702590951592),(1708,100949106403997718168084494),(1709,1842022280406908934),(1711,9187568546825404866761),(1712,1630362445313171503),(1713,911162559004888583535002779696),(1714,986402131471908998),(1715,36574249190831991229481016),(1716,27808651550416138681237526),(1718,1121528813870399686),(1719,1121523865262686420),(1720,1121523865061171369),(1723,716150962343518254),(1724,7302553858654636839461814853238822),(1726,7969961829221736317074),(1728,116009685147786),(1729,986402128519151755),(1730,96768164479022),(1732,1687663),(1733,120410147479663),(1734,13825851503),(1735,968387729405624455),(1736,36574027906485192577417260),(1737,932356186829086859),(1738,103916399558813),(1739,1842004685268148230),(1740,1441218405574623285),(1741,14020966698481915248693),(1742,43524908584347951105007663),(1743,1013428677374443677),(1744,11806492703664504217625),(1745,19646963250823612227272719),(1746,10469515325),(1747,1085489020795486384),(1748,10551947471814895312910),(1749,1040448076048335047),(1750,113809185431598),(1751,1966191),(1752,986375739837407374),(1753,1085463729074946190),(1754,113811198722191),(1757,1425519),(1758,12987007780782584037456),(1759,10469744731),(1761,896312544523829383),(1762,79172421034033),(1763,1085495067438227601),(1764,1040428282691043463),(1765,1085481323207401670),(1766,972895730300936330),(1767,9150670557827942441133),(1769,130870278536229392593797134),(1770,17833574498879822037737478),(1771,788217356300238983),(1772,97318457401482),(1773,594278926414552330732674613387),(1774,67707557569739948162424879),(1776,8043712770123626700938),(1777,1040455773166624934),(1778,1711438234930085933),(1779,4169378535808568778769),(1780,96718788480624496822525969),(1781,18438037404183536125165574),(1782,1823983689688825871),(1783,66499000698578074529357971),(1784,1040449725651321031),(1785,87421309050966),(1786,8523413693780991524998),(1787,8855274904080005603375),(1788,1878064824006098994),(1789,1085495068646301872),(1790,1794106),(1791,136903762042976),(1792,977399330801049742),(1793,1085473625619234989),(1794,12886327359),(1795,10603716655),(1798,8264843959344266731547),(1804,12953264224),(1805,75264561576132708304052391),(1807,13651108585133172252722),(1808,12483543103),(1809,106114751766574),(1810,936862535235256395),(1811,6936818043812565958802),(1812,10603733055),(1813,12886196287),(1818,12886425663),(1820,842260551761551502),(1821,1040455770549117063),(1822,133054732320879),(1823,136904834941030),(1824,8117553800061904306330),(1825,1531994),(1826,29319808788895179749859342),(1827,127558852501670),(1828,96768768532615),(1829,85768417288283),(1830,130304208887976),(1832,968370137823658119),(1833,132503232192687),(1834,1121524412400894064),(1835,96719378807960052919926831),(1836,34760011924705551143452694),(1837,79169199677487),(1838,1121528814205984944),(1839,38689684921235901549887502),(1840,1085491220020134100),(1842,100949475365900790123339790),(1843,1040445325188653191),(1844,4908912642396202648349303235002568),(1845,131957033476281),(1846,936862535503691847),(1847,792727003308638254),(1848,65894353330339971014918343),(1850,74962293182698311858643142),(1851,1013423729169260689),(1853,8892375602350840471697),(1854,136349643120727),(1856,118761685573767),(1857,96768768655499),(1859,128104850071694),(1860,66497856824778177679360139),(1861,842269899086880907),(1862,131955220553809),(1864,9187451438390478045365),(1865,113260301246479),(1866,11806353092076257116216),(1867,4722776354421503148046),(1869,927827290380312637),(1870,1121528813870096557),(1871,932341341542989959),(1872,1121523863249158325),(1873,64987400652645378418655366),(1874,5756032719373581115408),(1875,131956025974874),(1877,16107815023),(1878,12765664862997775114269),(1879,126457662529583),(1882,8043708210992957235217),(1888,981863890114289680),(1889,8265136755452319170704),(1890,1080949679992610877),(1891,8855419025868774957083),(1892,3357663239872641736718),(1894,1085497268139008167),(1895,1121528813870317752),(1896,225330477396380492665574211590),(1899,981871590655615111),(1900,3579087224651779645480),(1901,102260688543771),(1902,10552519508142810587167),(1904,1085463728873414795),(1905,1835137),(1906,34155512067353146827186193),(1908,94909827262565352731508783),(1909,86441110967265246671249425),(1910,981845198416576574),(1911,9150512885652569923662),(1913,5801279234161443803774831741747262),(1914,1116978477548707933),(1915,1080949679992873053),(1921,9150593986187239162008),(1922,8117553796212875042955),(1924,1040450275608486038),(1927,132506654875817),(1928,8744738590020196720838),(1929,72846304009446391815987376),(1932,7600761199081552584785),(1933,8855401009271242760281),(1935,8855328947281171587153),(1936,7895909108658951888924),(1937,932332544376094859),(1939,8486466127797655748697),(1941,126456320352314),(1942,126454307086364),(1943,126458467835994),(1944,8855446057364291846193),(1945,8043428996612623147089),(1946,1080990366889271354),(1949,981871590654828571),(1950,932356183070220359),(1951,65288783476244755810246792),(1952,316947410253449497213042663446),(1953,113643749955257344492838937),(1954,1085484072322023622),(1955,34456304550111119189278738),(1956,8043708236831950323793),(1957,126454441304094),(1958,8117553796213210980506),(1959,118211594076249),(1961,936862535571259531),(1964,96768432914478),(1966,1085489020191244460),(1968,1049465170840576134),(1969,7600743172038122463310),(1970,8302021239699354034383)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2521993 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e2454186251241 0x21aa0d3c7330396 0x2a3c48186571532 0x16cc0d3c1a711fa) (w 0x1b04397843f08ca 0x242c68a891d0dbe 0x1acc1e6848f00ea 0x2c8c1fc86310d6a)) (q (w 0x7cc66e87150e22 0x5bc0fc8a850346 0x1b0459382110782 0x2ec10e8e030182) (w 0xbee0f381fb0012 0x1acc247843f08c9 0x23942e0862487ef 0x2a0c5238a5112b6))) (q (q (w 0x1ccc0e587890f16 0x23fc4498902887f 0x2474338843f11fa 0x123c35b843f9a2a) (w 0x181c5a48acf07ee 0x68c17d85490c16 0x242c0b781f9150a 0x380c03a80c10782)) (q (w 0x2405d81f3043a 0x2c9c2fc81e703f6 0x10fa03ac0c10d82 0x242c54286b71522) (w 0x2ee56785490182 0x1c241948a9100c5 0x182c567811b0176 0x68c0fd81f30af2)))) (q (q (q (w 0x5bc59385f900ea 0x30436081e703f2 0x34540d3891c80c7 0x1cbc3068a910b66) (w 0x1ad436f890b0d82 0x1c5438883f90c62 0x7cc2fc806319ba 0x79c54281a303f6)) (q (w 0x1b04593816f03f2 0x18e10e83c10182 0x18c0028ed71745 0x380c0d181f303ce) (w 0x2a642f74063843a 0x1d636088ff1206 0x1e2c5238ce31241 0x1ccc48f80750396))) (q (q (w 0x292c75288b68177 0x1d639980750112 0x1d208dcc311169 0x46c68a848f079e) (w 0x152430580bb00fa 0x84418d8c8f0e22 0x7ec0f9806305de 0x7e40f38a850346)) (q (w 0x874701890b02de 0x32cc06086c1164e 0x87406086c1164e 0x30a4377896880c7) (w 0x247454188050eca 0x1ccc0e587890f1a 0x6ac47e407591ea 0x33cc542807512b6))))) (q (q (q (q (w 0x393472e83e91a2a 0x13c10840758182 0xd1419f83bf00ea 0x7ec0f9890b00c6) (w 0x79c0fc816f0346 0x1cfc493404f88c2 0x1d604581ca80c7 0x31e205dc4331465)) (q (w 0x316c23f40c18046 0x3b3c19086f68237 0x17541bb416f97ea 0x156c2af87ee8347) (w 0x6ae190834a834f 0x87632383371c8d 0xbee0a489930429 0x341219bc09f091d))) (q (q (w 0xdde38a87110ca2 0x18021fbc09708fd 0xbb221fc4950b6e 0x5ac0e440db81b6) (w 0x1196091875e88c3 0x131e4c888330c05 0x3b628380ed0fc9 0x37aa149c22b0525)) (q (w 0x39402380170456 0x72c0e48297052a 0x147618689d70f6e 0xa0660682810825) (w 0xed2009c2930025 0xa4e3f083b70a3a 0x36ca28ec9d70f2d 0x295c448455b815a)))) (q (q (q (w 0xe9e00483a68ac7 0x243a2bcc3a11481 0x29fc23f45e584a2 0x16b22f7c4990c06) (w 0x1a342bc45ad8702 0x1a3415e898c8af3 0x21c22fcc1bf1c0e 0x205c29846078aa6)) (q (w 0x27604e82d08c43 0x182312cab70921 0x2d4a32bc48d1856 0x103e20786e1149a) (w 0x16e44a185c1062d 0x180453f8a68862f 0x88453846db8936 0x1bbe52e81d28ddb))) (q (q (w 0x2974385c02d0c49 0x1c8625e82808e33 0x1daa268c0df09a1 0x207c4f3476589b6) (w 0x1ec626d859e8ef7 0x167a3eec2d71215 0x211c680480b904e 0x22e44ee8900903b)) (q (w 0x2096156890a9047 0x33fa413c16914e5 0x2e5c66a8acf122e 0x21ae40785f09073) (w 0x2492438c30f1235 0x243e36588938c22 0x27dc559807d19f1 0x257e3068922922f)))))) (q (q (q (q (q (w 0x13e24c6ce531215 0x39ec48549b39cd2 0x604405814893bb 0x27b642e8caa93bf) (w 0x24624f7c0890391 0x136c2cd47818f02 0x27fe514835c93ef 0x24ca514c4db0a69)) (q (w 0x189236eca770dba 0x10343134933800a 0x207c29a4a4197e2 0x29366fc88909497) (w 0x16f42cf842f1da1 0xf641e88a830b7e 0x10a43fb88911702 0x130435d43d989b6))) (q (q (w 0x293e62087968fef 0x17fa52ecb5b0e75 0x2dc38c4a778b72 0x10a434881828e33) (w 0x29fe32586bc8307 0xfd2549c31d1d41 0x6ac38a43f5804e 0xcfc1e041ab8e1a)) (q (w 0x2ace583873a9533 0x19cc39f885d1781 0xaa458d82a495bf 0x2c162dc8d1095fb) (w 0x123424784331b55 0x12ac3004b0d8976 0x2c6e1108e9e9633 0x18aa58fc2c91641)))) (q (q (q (w 0x2c8615586bd090a 0xfd2594c23318c1 0x29fc155862b081a 0xaaa1fac64b043e) (w 0x18ae05c8de10faa 0x123a3eac8071139 0x2a42474a7f9942 0x1a442148a5c9683)) (q (w 0x2d0e32e859c94bb 0x2c0c5454b538e5a 0x2d8e19e8a7496b7 0x248c52985cb15c1) (w 0x2a3446e89291256 0x23be477891a96cf 0x167a2e4c9490b91 0x248448e84db0852))) (q (q (w 0x158e2b1872c9293 0x23d44568eeb11b9 0x2dd60f381fb03e6 0xa5c14c82511bed) (w 0x141402287e48533 0x28d44e08a2d01d2 0x1e3c0e48011101e 0x100c0b58931113a)) (q (w 0x2b6a3f2c7670f9e 0xd740218011049e 0x22743c789310392 0x27060178891144e) (w 0x152e2a5854f0fdd 0x2dee0fc81e11c55 0x2de63eb887916f1 0x1d9a136c26d1651))))) (q (q (q (q (w 0x21ca594c7410b96 0x2ccc44e48738dc2 0x2df634a83d71667 0x158a573c68b15cd) (w 0x1b8444d4b7f86e6 0xafc16184e6970f 0x298a1d9c3b50766 0x2c5a5c5c4a1094e)) (q (w 0xda58bcbe30ade 0x8ec06a801d02c6 0x1c5420f862d091e 0x762bf864d07ce) (w 0xde0df8e2910b1 0x224206ac429122d 0x227220fcb2b1c56 0x2acc337457f8d0e))) (q (q (w 0x245e4f389208c5b 0x2cc435a805f0551 0x2ace0568aaf19fa 0x309a5cdc0450ea1) (w 0xdb41044ba185ae 0x12ac61181c89747 0x2245024bad8112 0x2eee4c38da69763)) (q (w 0x22925dec61112e1 0xaec5974bc18aa6 0x24141ad86aa978b 0x28a61eb8a28978f) (w 0x2a8a5e5c3a11235 0xab25ebc48f0c16 0x22725efc0af04be 0x25ca5f3cb2b1796)))) (q (q (q (w 0x146427f4be99e36 0x2fbe6a7871117db 0xd0e1a1842312e5 0xfe2211c9311201) (w 0x216c5e34bf78a76 0x21fa5e3c85d0f22 0x178c3004bfd934a 0x2fa424c89649807)) (q (w 0x304609481ca9813 0x60a28ec51d0291 0x2cac6364c138b72 0x30862dc852a9837) (w 0x2ba2611cd090501 0x3096015825f1d46 0x2cba0e2ca9d0389 0x1c740aa8aa91806))) (q (q (w 0xf04157889f124e 0x300e0f3892303b2 0x246439982f906c2 0x5546f34c29805e) (w 0x32cc59389271857 0x172c0f188ad06d6 0x79c49181d911ba 0xda46ec83c0985b)) (q (w 0x2f2c614871b185a 0x30a6004802f1232 0x30a4084c3bb0211 0xeee5e5802f1232) (w 0xf046018dd917d5 0x2401789190e66 0x30a65708a6e9807 0x1584601836b0b96))))))) (q (q (q (q (q (q (w 0x231439983bb1256 0x23740f389230d9e 0xbc48c810903b2 0xeee4858bcb11ea) (w 0x172c0f18c2b1159 0x79c49181d911ba 0x24ac2268c289807 0x172c601892714f6)) (q (w 0x1ccc1b58cb3077a 0x76446e81e71246 0x30a601789191796 0x30ae399856115c1) (w 0x33545fb86b513f1 0xda24fcc7110e1e 0x1bc418d8af91a26 0x378c615892b13f2))) (q (q (w 0x1c6c11189290c2a 0x249c2d5889f05c6 0x248c36788c51806 0x30a41e080af03ce) (w 0xbc48c81091e46 0x3c8c36781471796 0x42c0324bf78016 0x22b40f3892302aa)) (q (w 0xc6c1b4406583c6 0x113424987111a26 0x1ccc54586010a92 0xbc48c85cb1e46) (w 0x205458989f88217 0x16ac689848d06d2 0x1bc44fc41558e36 0x276c6c8872693f3)))) (q (q (q (w 0x27e4495844d12ba 0x5542498af90a06 0x2494085883514ae 0x1c6c11186151bc6) (w 0x249c2d5889f05c6 0x2fdc1c1838500ca 0x1ccc61483c1055e 0x3c8c0a380af0212)) (q (w 0x237400585cb0d9e 0x2f2c0f3892303b2 0x24741dd802f1232 0x24a2032c8f51216) (w 0x1c7438d89211e82 0x4840a0891f0aa6 0x1ccc03280b503a6 0x1b3c462802f1232))) (q (q (w 0x23740f38923123a 0x23d44858bcb03b2 0x24a4303891e80cb 0xbc48c871b1b1e) (w 0x79c49181d911ba 0x73c0e689211796 0x1940b48a67033a 0x1b3c48c891d118a)) (q (w 0x19647a802f1216 0x206c5d78121104d 0x426399855309b6 0x37c65c8ab31bb5) (w 0x30945578bbf16ba 0x4fc00581c504be 0x247c41d8a6714e6 0xa2c506814d0212))))) (q (q (q (q (w 0x17ec38d86151252 0x19438e89210b72 0xbc48c88f5123a 0x4ec41d8a708213) (w 0x29b438c8a668217 0xbb20aac71d14e6 0x2c4c76783691612 0x97c3888bbf1616)) (q (w 0x2c5409c815f038a 0x23741c0810b16ce 0x7740ea8e391236 0x42446281df0546) (w 0x1c6c1458a0d0bf6 0x246448e8155039a 0x42647a8065005e 0x124c25e80c9124d))) (q (q (w 0x39646f9800a8193 0x137421083cf184a 0x17040648b3b0a42 0x76c48d88ad11ba) (w 0x248c5bd81e703ca 0x24840aa81210212 0x283438d871d1252 0x23d40178919123a)) (q (w 0x2b3a032c0650516 0x6fc02e40c98a76 0x1144247406580ca 0x2aa459241098922) (w 0x23940448c108217 0x71646d88a71182 0x221a151c16b1761 0x2cbc48242e38d2e)))) (q (q (q (w 0xfbc21984908707 0x15442ff4385816e 0x113632986bc8777 0x2caa19bc3371521) (w 0x12dc00e404f809e 0x13763a08a8a803b 0x852033c3a900cd 0x1a641fb42158e86)) (q (w 0x156e12d855a87ef 0x29da303c74b1631 0xbc23047198e82 0x209e722806488c3) (w 0x16b2243c48700c9 0xbc42c45ad8e9a 0x1d263a48de88e9b 0x19242cc73d10e5))) (q (q (w 0xea45024873980e 0x28161d48a8693f3 0x37ba53bc02f15d5 0x19431a4a8781f6) (w 0x11de3a384768c6b 0xa0a22fc74f08bd 0x1cfc35342838e7e 0x103e39e840e8d4f)) (q (w 0xbea2f7c68b0bdd 0x4042a142fb8e86 0x2a461d187ca9517 0xcda575c02f16fd) (w 0xbc2954337800a 0x1cfe39f8a448a57 0x2b82522c74115b1 0x1d144e84ad98e7a)))))) (q (q (q (q (q (w 0xe861d08e568e8b 0xfd24e8c74716b5 0x1d3c34e43f585ae 0x601780008d3b) (w 0xf62239c72f08e5 0x1d3c0ad43d98d22 0x1cbe15e8bac82b7 0x1f92149c3a30525)) (q (w 0x2a4246474f805e 0x2cac1da47e5897e 0xa2c36743b5875a 0x32601580c88d9f) (w 0x17ba31ec6910c79 0x3e454545ef8e96 0x2b8639e8b869517 0x2b7a575c74315d5))) (q (q (w 0x1a1c39f4adf8d0e 0x2b9e3a58ae68e7f 0x7123a2c68d0e89 0x19477941c59c0e) (w 0x11ce39b84729633 0x1cba0adc3a302b5 0x16e416043a38e96 0x21e0c180868583)) (q (w 0x22415c899b0391 0x1d2e3238ab88e5f 0x375a142c2850d09 0x297c485499b8272) (w 0x154423b4b5b855e 0x2dfe4c38a3296cf 0x379236bc6d70a7d 0x158456c437986f2)))) (q (q (q (w 0x5dc4744b878b96 0x23c460f896e975b 0x1a0634086ba975f 0x25a2577c4db15dd) (w 0x256c45b896b1cca 0x26a633989a892d3 0x2ca47904bb18932 0x3a743a54bf7937a)) (q (w 0x26f478c87ce8e97 0x154c2dc88ce9807 0x1c62603c6030c02 0x16e44914b039606) (w 0x1c603881bc9823 0x309646383351275 0x88e11182390dcd 0x30a63258ecd0c51))) (q (q (w 0x309e17f8243184d 0x242a615ca210b31 0x2405e42d185a2 0xebc52e4c2d800e) (w 0x1d5e3ab896712a2 0x1d3a617c49b0ecd 0x276451d474f8b76 0x30ce20684cc9863)) (q (w 0x227261dc78f0391 0x22a24cec99d1426 0x30f647c89050592 0x2472263c4c70391) (w 0x15745174c4195ce 0x4de09b81029887 0x31261b9838111bd 0x14ba626c5b9129d))))) (q (q (q (q (w 0xdcc5e14c5587ae 0x190618686409787 0x316607081e90041 0x179262dc4bd1a25) (w 0x57c53945e58d26 0x251c24c893c98bf 0x113616b844c98c3 0x17fc3018497182d)) (q (w 0x9be201826e98cf 0xf9457c8f531a61 0x1cb4580835c8807 0x222454186629603) (w 0x276442e88911862 0x18c43388ad693b3 0x22b256bc6bd0d76 0x30c649388dd1dca))) (q (q (w 0x251c4a28d631295 0x9047154c699656 0x31b657d85f098d7 0x246a63ac42908f9) (w 0x2bea63bcb2b13da 0x172659585c9020a 0x8de44e878f046d 0x248257dc2511475)) (q (w 0x3d0c4674c799db6 0x2cac4ad894112de 0x24f42fa88c89657 0x32362a4871898ff) (w 0x28cc24780590f25 0x346c30c40599392 0x272606181028f27 0x26f408f85bb1e91)))) (q (q (q (w 0x1b0466e4c918f9e 0x110c2258668993b 0x8d4115861a8897 0x397422d84128457) (w 0x10243b886ae993f 0x282401b4407880e 0x1d0444d403786e2 0x1dc630889368813)) (q (w 0x24ca504c5511379 0x2e41568bbf005a 0x328640384809267 0x22aa05bc0b71215) (w 0x1072655c4bf097a 0x2cc6e442498492 0x32be24d89bc883b 0xa4a658c6311a45))) (q (q (w 0x2e5265ac2b90112 0x23aa65bc973177a 0x2bbc45f4cbb8702 0x387c47f4aef916e) (w 0x2244824cc19206 0x114c5e748bb9176 0x32d665a87969993 0x25ca664c4591991)) (q (w 0x2dda670c935140e 0x264c5cc4ce798e6 0x8c5764ced842a 0x22c4406894695db) (w 0x2c41f548b19286 0x10d47a24cf1800a 0x33d629f83770a32 0x2ae40028ae51d05)))))))) (q (q (q (q (q (q (q (w 0x29ec57e827904ca 0x18267bca7505b6 0x2eac21a806f1a26 0x1a94575406f813e) (w 0x27b2352c9bb0ece 0x2cfa575c2bb0d1a 0x1a444714b3f841a 0x210c1108bf29757)) (q (w 0x18a412383c299f3 0xccc37f88848787 0x270c48246ff865e 0xc1c07389c0910b) (w 0x293c41689310586 0x1d0c1b9802f1376 0x285650a82148e87 0x2abc7438ab31749))) (q (q (w 0x2abe0a08cfd1bea 0xf3420686d71909 0x335460e8bf517aa 0x29fa206c647193e) (w 0xfb467e8de30d6a 0x29fe08483cc8daf 0x30763298d350e29 0x29fa0a9c15317b5)) (q (w 0xc3c62e4a7f87da 0x191c4958e7d18bb 0x19423388dd11de 0x216a642c91b0c62) (w 0x321421485c11856 0x30ae03284db11ba 0x2fc2642ca6f1c69 0x1854233891f1856)))) (q (q (q (w 0x32f45bd8c850d82 0x249c03e88731246 0x170405388ad0caa 0x19402e8e0511ba) (w 0x317449546559236 0x195437c85490ade 0x22b4439892316f6 0x321439b807d014e)) (q (w 0x381421488dd0b82 0x1956032891b00ba 0x381432a86ed0ddd 0x144a32ac05d1c6a) (w 0xab4015825f15a2 0xc3c62948738c5e 0x2dac0d54c2b9256 0x37fa62ec62718a7))) (q (q (w 0x188c71f853f0582 0xabc6158bef18ba 0x4fc09d800b1d16 0x1cdc399859318d6) (w 0x23741c085c10c2e 0x744439821f0442 0x321436086150caa 0x1942338e351236)) (q (w 0x10b2160ce0500ba 0x249c5108d6d1112 0x35a41418599079e 0x484160891f09b6) (w 0xe0430a84290caa 0x321436088dd0b82 0x21a141c91b00ca 0x75c49188ad0b72))))) (q (q (q (q (w 0x194399802f03b6 0xa0c0d6c1ad00ba 0x121c57f8d688507 0x21141d8822e8583) (w 0x2004401884d10a6 0x15542ab84810fc6 0x1cdc0e980d500fa 0xb042de85bf0c22)) (q (w 0x19421483d709b6 0xf5c72c40d580ba 0xee41eb891e8583 0x1bbc109802d0c3e) (w 0x224c2f8882b108e 0x249403287371252 0x6b446e85c10506 0x73c533819502d2))) (q (q (w 0x22ba216c71b00ba 0x1be4269856f12ba 0x231406a891f056e 0x22b4413892316f6) (w 0x10a40e9807d014e 0x10b438d89291126 0x249403284670e6e 0x23742e0805d0506)) (q (w 0x141f540d5835a 0x247a1f5c05d03a2 0x1c6c49482c115a6 0x35409083eb0852) (w 0x19449288dd0b82 0x278c0d6828300ba 0x3565e5890b1236 0x119c39b808d0f65)))) (q (q (q (w 0x126c300883314fa 0x2aa403281e3115a 0x248c399859303b2 0x242c06a805d03ce) (w 0x10ac0ba8be4835b 0x49402e417580ca 0x21c453412581aa 0x5c400183aa8507)) (q (w 0x1d8c63a85f1002a 0xeb40df80650e6e 0x78c14181750516 0x20cc5108a7d005e) (w 0x2aa4032849b0c02 0x164c02e81e703b2 0x3540d681250e66 0x35402e81e71246))) (q (q (w 0x189c2428c328007 0x2bf406c871b0c2a 0x116c10582591b66 0x35635c86bd1572) (w 0x2f461680551c4d 0xa946d981df004a 0x9610782590716 0x1566598b630421)) (q (w 0x36a4453808711d1 0x275c47a82290c6a 0x1547878bf90f2e 0xd4c0ef81eb1552) (w 0x2a34012859301aa 0x35401280550ca6 0xd1c7018054804b 0x2b74330412594f6)))))) (q (q (q (q (q (w 0x5c638d8a8f120e 0x237452989d11255 0x5740b28f091246 0x9643bc843b0656) (w 0x4940f580d50c62 0x3cb40b68b4282eb 0x2a0c52b889d0e5a 0x2aa400187890f1e)) (q (w 0xdac47a85df0b26 0x91c7438a7500fa 0x2a340ba80551e1e 0x77c0f58025024a) (w 0x2db2012c0d50006 0x2c0a092c18d06ce 0x399c46541758ac2 0x5d4452800b0306))) (q (q (w 0x38f20c1c5b91256 0x21744d287af147e 0xc51e8833106e 0x247c2a48d50835b) (w 0x235c3708b6708ee 0x1892114c5b902ea 0xa0e6f183ed0542 0x60c0d682291255)) (q (w 0x230a0c1ca8d1246 0x60c480890902ea 0x1c6c092836904be 0xd441a78abf1a4e) (w 0xe3453a832b048e 0x9406a863103fe 0x1c6c0d64125951a 0x3c3c6598a750656)))) (q (q (q (w 0x60c5fc885c8307 0x248c0018a3d1066 0x2a340928e8b0c56 0x942c980d50c62) (w 0x29d412c8c4a804b 0x29ec3238cb315fa 0x2ff2012c0d5004a 0x1b8477787030d22)) (q (w 0x2c46b89d10452 0x24ac00181751182 0x2afc36a871b1246 0x7bc3188c4b151a) (w 0xcac01281f51536 0x10ea092c0d5048e 0x49412c83510c8e 0x49606a802503ea))) (q (q (w 0x1aec5fc86710ac5 0x3a1c54680d90156 0xdac6598f0f0ca6 0x7bc554812514ea) (w 0xc2c980d5004a 0x25442678c6c804b 0x4963a08bf681ab 0x31ca0bacd1f1245)) (q (w 0xbc0e581c70106 0x305c2f584308107 0x60e3fe85b90b8e 0x13720d6cda11ba9) (w 0x1d543b642298aa2 0x16d424b87ee8583 0x10fc0d387cf137a 0x27b21d5c89d1426))))) (q (q (q (q (w 0x167a1d6c2b50662 0x203c0bd893101d2 0x1e0c13743eb913a 0x22745228b29149e) (w 0xa1c42f426f8b96 0xb5c590442b8556 0x92216c64b043e 0xa6c55c402585b6)) (q (w 0x121e378852688ef 0x14b446a897b0a95 0x191c52044dd825a 0x17c31245558502) (w 0x11940d345638922 0x18d63238cca88cb 0x21d43f185590f9d 0xafc25384a10412))) (q (q (w 0x21743eb8d990e92 0xaac099848e8cab 0x189a36ac6bd0cc3 0x1c6e2098647090a) (w 0x233a152c2a51215 0xbc463871d0006 0x1aec3f08d188e67 0x5dc2ce8671105e)) (q (w 0x1cde1b985c112aa 0x242a3a0c37b0951 0x1b8456f476d8f92 0x1dfc0638ab88f07) (w 0xae445240c785b6 0x398427581528eff 0x100a400cb1d0c1a 0x2cec0fe44038792)))) (q (q (q (w 0xfb402c480385b6 0x1a443ea876280b3 0x1f5616489ba8ec7 0x3161b980c50429) (w 0x1d21d8c6110761 0x2b2a413c08b0236 0x6ac468482b85ba 0x16dc531485f8a92)) (q (w 0x224c36645b78b6a 0x22be26d8920914f 0x180a461c7cf1245 0x155c4b747478e8e) (w 0x14cc29a84db119e 0x246412882a28aaf 0x222c48588dd115a 0x1cf639e892a8547))) (q (q (w 0x246215bc2b703a5 0xf3c71248d59c86 0x1c7e360871e91af 0x2240b589ff08c1) (w 0x241e25e848c8113 0x39d24aec6d90c29 0x274632c84110972 0xf3251ec6311b8d)) (q (w 0x28fe6878b2319ba 0x3b8a546c2e70fed 0x13e39e8063009e 0x2e92031c02b0c49) (w 0x1cf6313848f0d6a 0x2a3e0278e5f12dd 0x19a45c08723139d 0x10a4001873b160e))))))) (q (q (q (q (q (q (w 0x352c3b14723809e 0x1e9c3d283db0f56 0x2114214862d04ae 0x22721edc04f10fe) (w 0x127462747639876 0x25bc5478a5d0926 0x2e7c194449d809e 0xa0406947a582ca)) (q (w 0x2a0c52b8b5281a7 0x25c3b147a7809e 0x242a3b1c04f0d32 0xf644b547ab889a) (w 0x2a3e027805d120a 0x288a309c6131215 0x1b844e74a2389b6 0x226a54dc04f09b6))) (q (q (w 0x16fe02785bf0cfa 0x19f621b85d71e09 0x1bca44dc5c11241 0x1b0430a46f38d82) (w 0x1b6636c89288c2b 0xeda369c6d31251 0x1b0418043b7809e 0x13fe36084fe8603)) (q (w 0x17fa301c04f0c05 0x13c38345ff809e 0x1c0602787008e0f 0x24a2381c04f0e05) (w 0x13bc49444eb89d6 0x13e636084f889df 0x140227ec6c109f9 0x13dc49445018d82)))) (q (q (q (w 0x1ab602786ac89ef 0x1cb2393c04f0e4d 0x13c355472d809e 0x1ca602787288d57) (w 0x17f2300c04f0c01 0x13c39545fd809e 0xc0e36083028e57 0x1aba37ac6c10de9)) (q (w 0x13c50846af809e 0x1e4602787909423 0x27aa55fc6c1161d 0x1b045a749eb809e) (w 0x1f3e02787ce9597 0x24a257fc6c11901 0x13c42e4b039872 0x21de027887690bb))) (q (q (w 0x1e5a321c04f0c85 0x13c43f4797809e 0x2246027889090ff 0x1cea44ec04f1139) (w 0x13c5c0473b809e 0x24c60278930961f 0x2552363c04f0d8d 0x1b0420a4955809e)) (q (w 0x2c863608cb8882b 0x22825a1c6c11abd 0x13c4d848a1809e 0x2d3e3608bb29363) (w 0x33ba4dec04f1379 0x1b046754b538d82 0x2db63608cda96cf 0x3a5a2d2c6c10b49))))) (q (q (q (q (w 0x13c4e24b7b809e 0x2e063608bfa938b 0x22f24e7c04f139d 0x13c4f048bd8d82) (w 0x1d9e027876693c3 0x1fc22f6c04f0bd9 0x1b0435447f18d82 0x20b6027882c8d53)) (q (w 0x27f2331c04f0cc5 0x13c50049fd809e 0x225e02788969403 0x28625cfc6c11c35) (w 0x13c50d4a19809e 0x28ae0278a2a9437 0x2ad2295c04f0a55 0x13c33f4ab5809e))) (q (q (w 0x28d60278a348cff 0x206a51dc04f1475 0x13c2f4481b809e 0x8fe360823e8bd3) (w 0x2a7a2d7c04f0b5d 0x1b044bf4a9f809e 0x2b160278ac492ff 0x2b3250bc04f142d)) (q (w 0x13c4434acd809e 0x255e3608956910f 0x30253bc04f14ed 0x1b045a340c18d82) (w 0x9ce3608272968f 0x143201ac0351251 0x1b045a5450d809e 0x1dae027876a9697)))) (q (q (q (w 0x1eb2043c04f010d 0x1b0459347ad8d82 0x5be360816e964f 0xa4a21fc04f087d) (w 0x13c3b24293809e 0x27b602789ec8ecb 0x2c4a4d9c6c11365 0x1b0437b4b138d82)) (q (w 0x270602789c08def 0xe823a6c04f0e99 0x13c1d943a1809e 0x2df60278b7c8767) (w 0x2bc21ecc04f07b1 0x13c3164af1809e 0x29760278a5c8c5b 0xeea3a7c04f0e9d))) (q (q (w 0x13c21143bb809e 0x2cce0278b328847 0x301a5d2c04f1841 0x1b045f74bb3809e) (w 0x2f9661189289797 0x353a5e3c04f178d 0x13c6014bef8d82 0x29360278a4c97ef)) (q (w 0x2fb2397c04f0e5d 0x13c1bc4bed8d82 0x131e02784c686f3 0x32425fdc04f1825) (w 0x13c11b4bfd809e 0x172636085c8846f 0x293a4cec04f1339 0x13c56b4a4f809e)))))) (q (q (q (q (q (w 0x2f0e0278bc295af 0x17924ecc04f13b1 0x13c63e45e5809e 0x2c060278b009807) (w 0x319a28ec04f0a39 0x13c2034c07809e 0xeb602783ac880f 0x2bea609c04f1969)) (q (w 0x13c06a4afb809e 0x2bae0278aea81ab 0x1a92171c04f05c5 0x13c61746a5809e) (w 0x1b6e02786da9843 0xeaa611c04f1855 0x13c0b843ab809e 0x6b602781ac82e3))) (q (q (w 0x24a2615c6c11999 0x13c657440d881a 0x9be027826e985f 0xda2bfc04f0afd) (w 0x13c1f54037809e 0x2bce0278af287d7 0x68a32ac04f0ca9 0x13c50441a38d82)) (q (w 0x1cde02787369413 0x312400c8011251 0x13c46140c5809e 0x1b0636087a4809f) (w 0x250a069c0d31251 0x1d2c53a47a599c2 0xb41dc474b85b6 0x230e0a080070dde)))) (q (q (q (w 0x13fa494c0031241 0x18c4477440b8816 0x30e600189669867 0x18f2461c0b31185) (w 0x82c55d463d8c22 0x30ee01281069577 0x79c38e80251241 0x26744378cb6989f)) (q (w 0x26764f2873b160e 0x230c5398cf115a1 0x2aa4494899c95a3 0x7646278ad10e3a) (w 0x24a24ceca6f03be 0x1d9c4914c5d8e3a 0x1c745548c5d18cf 0x267411f8eab0686))) (q (q (w 0x7640f18a6f0c2a 0x319a4cec1e7189e 0x1c744948aa91d56 0x79c0f1834303b2) (w 0x2c8c3ce4c6b989e 0xfb40058a7f1546 0x18540f18c870d52 0x29bc56881e7027e)) (q (w 0x267463580b914e6 0x22723cec8c3189e 0x1a4400185c110d6 0x6544618a608007) (w 0x37fa3cec79d10d7 0x237237cc6f90db6 0x76c6df499d83b6 0x1f437c8c111242))))) (q (q (q (q (w 0x10a434880a7115a 0x21ac0e9828b141a 0x24a45bd46f99242 0xa2c506807d1aee) (w 0xe045274a619242 0x7840ed830f11ba 0x1a4437c8a611246 0xa2c506879d1236)) (q (w 0x1c74494886b03a6 0x1be6461800b027e 0x217444b88331161 0x295c4d582e09163) (w 0xed42dc87d91846 0x4ec48d89211246 0x2b45df8a6f14da 0x1e7449488c304be))) (q (q (w 0x1be474582af0e3a 0x2c9471f81aa85c3 0x1f644958a570ade 0x23741da8c570b82) (w 0x76c494891b1242 0x2c2c536813b05c2 0xabc38e879d14de 0x230c5df86171d16)) (q (w 0xb8637c80ad04be 0x1e740ed8da51235 0x21c48e49ab85c2 0x75c59f88ad1566) (w 0x248c1c085b911ba 0x1e741a9891b1242 0x2b45df8e8b0e3a 0x389c53786151186)))) (q (q (q (w 0x2443582e106d6 0x21e4d586f904be 0x17041bd866306b9 0x124c30040ad82ee) (w 0x198e0c38a6a85c3 0x2cc4005805f14bd 0x1a4449746f98172 0x21ae18789ec8f3b)) (q (w 0x61c49086c711b9 0x16c74441878336 0x230e66a8bf48d8f 0x26ae39d8611188d) (w 0x254e5fc806512a6 0x2c1c52e88650cd5 0x92c33889290e76 0x33dc57a8b1090cb))) (q (q (w 0x38841208e3503b2 0x3a0c5728ab894c3 0x1ca2535c00505b6 0x25144df83730d8a) (w 0x19ac308877114d6 0x217439d8889160e 0x16c41e584fd14c2 0x1a14341800900b6)) (q (w 0x1c741328261171e 0x9ec125867110ca 0x92c4a98bf91926 0x26cc5ed46c58ce2) (w 0x16c41e584fc90cb 0x2413d8b8f0d0a 0x44c0de495380b6 0x258e195896294c3))))))))) (q (q (q (q (q (q (q (q (w 0x29fe424829b0c69 0xdcc42e88890e51 0x278c48e89190d22 0x11de23b862893c7) (w 0x278e49586e113c5 0x246c38189630e51 0x2694444887d1256 0x258e6c4887f10ba)) (q (w 0x24d4399836b170d 0x79c0ef8a7511be 0x90471a893b03b2 0x278c4b1802f1c42) (w 0x254c53f84770c62 0x324c338871f0d06 0x9ec13086c50c2a 0x98608c81bc8483))) (q (q (w 0x21ba399ca5d1239 0x316454f8d1503b6 0x183246fc1bd022a 0x150439649538ae2) (w 0x2174444891b15c2 0x1506554890b0d26 0x15044a9834d070d 0x127445f43878de6)) (q (w 0x18342a48ac512b2 0x237c4388a9f10de 0xe1c0de811518b2 0x19b444e8a130e3a) (w 0x242c349873b160e 0x25645d78908822b 0x18340f38549158a 0x1b1c0708a9f10de)))) (q (q (q (w 0xcac19e831f0042 0x2c1c33681150782 0x227439d880f1426 0x24a4726890b0d26) (w 0x144c318864b0d66 0x17cc1118bb50c52 0x1b1430a824b0ce2 0x14402d8009000a)) (q (w 0xd941b1871d00ae 0x116c1e58b8f04be 0x9ec12086830d0a 0x284c54f85c48043) (w 0x7f2028c8cd103e 0x1c1a02bc0e103a6 0xa8449585131e9e 0xca407a80f100ae))) (q (q (w 0xd941a6803b10e2 0xd9c1b18a611c76 0x1eb45d78adc8077 0x2aa4437840915c2) (w 0x183202bc89d101e 0xa8428941158d82 0x15c0438e390483 0x19b401d810f022a)) (q (w 0x21fc39d89a5160e 0xf1c38e824b0ce2 0x29fc1e586f308b6 0x2c530863106ca) (w 0x192c72686b31c76 0x1b1430a826308ee 0x2e3c34284630d06 0x84132836706c6))))) (q (q (q (q (w 0x2b5a01dcd8904f6 0x1ebc37088e30b82 0x1c0a02bc691020e 0x29744b741158dc2) (w 0x21fc4d2811512b2 0xec1e0832b00ae 0x116c38e824b0ce2 0x2c530863114fe)) (q (w 0x192c72686b31c76 0x1b1430a826308ee 0x2e3c34284630d06 0x84132836706c6) (w 0x99438e892904f6 0x1cca010c27b0042 0x92c0108a6f1116 0x8421289210ce2))) (q (q (w 0x27c440e873a8043 0xf3c23380651e5e 0x23ac6d489028077 0x1cec4eb88471a02) (w 0x295c39640578f2e 0x36a463887890702 0x15c7968f4b004a 0x2f8c7268a611552)) (q (w 0x119c0328671089a 0x1f41e78463171e 0x2e41b183670016 0x2f3c1fc85290076) (w 0xa7455c8631078e 0x1c745378263091a 0x3d142598d1304ca 0x9ec34283cb08aa)))) (q (q (q (w 0x1e9c3c443878042 0x17040b68da90702 0x15c7968f4b18e2 0x152407e8ac480af) (w 0x3c4086854310e2 0xf0402b81bd01ea 0xe1c4e8892b048e 0x1941fc85290076)) (q (w 0x118c1e38b8f08ce 0x1f41e58f45079e 0x1c741b38bcf0016 0x2e4132836314de) (w 0x123414e8ab90c62 0x12cc689826308aa 0xee13d80210d0a 0x279c2a4855112bd))) (q (q (w 0x1b842e0872680af 0x295c523805711ca 0x15e2ef87890f16 0x1c041148549059d) (w 0x17040b8887b106a 0x15c56e88db11fa 0x3934530892114de 0xa0c53f86e71256)) (q (w 0x2ae430a86310076 0x1c7453783630172 0x1f414e800b06ce 0x2f3c1328263079e) (w 0x118c6898f45091a 0x1a141e584b308aa 0x19413d8671171e 0x279a010c02108ce)))))) (q (q (q (q (q (w 0x271449b403b94aa 0x9ec010868280af 0x240c3088d608043 0x25dc6a688f082e3) (w 0x91e31980808453 0x6da131c07d15a9 0x317448c41b7894a 0x1f8c3204283805e)) (q (w 0x1e0c31f85cf0b9a 0x2ae2167c2351806 0xb3c49382db1c06 0x222438086310656) (w 0x21f441e885d10f2 0xa0c46e80fd0a92 0x15c449142cf9256 0x152441e8a45061e))) (q (q (w 0x24ac14188dd01fa 0x3f42a48a44870f 0x116e1c3891a8813 0x102446e42cf859e) (w 0x15bc49184098506 0x248a167c2cf08c7 0x15243e7449d948a 0x15062e5828301fa)) (q (w 0x23d45b98af11c85 0x23d22e2c1fb03ce 0x171422d45cd83ce 0x237407e84091246) (w 0xb3e23182cf0506 0x1024491856f070d 0x224c125862c870f 0x12341f78421177e)))) (q (q (q (w 0x1f45b989cb0212 0x247442884610242 0x182c0f38b7511ea 0x2d1444e878f03f6) (w 0x246414188dd01fa 0xb3e1c3891b059e 0x249a1c3c3c71e05 0x1504491445b95ce)) (q (w 0x1d02167c8dd059e 0x7e454244638b96 0x30cc313454183ce 0x2df45ba8925181a) (w 0x15245aa8451123a 0xf4448e44519692 0x9540068b5d109e 0x1ba41ae800b1216))) (q (q (w 0x16c40b48187032e 0x24641bd84d3079e 0x1154228418791ba 0x214447a81e5030e) (w 0x174c30a871d1232 0x216c46e8b490882 0x203c3c7885d1112 0x248429887970ed2)) (q (w 0xf3c44e881f19c6 0x247c14185491666 0x152424e80fd059e 0x61e07e828311ba) (w 0x237407e85490939 0xf46059890a832f 0x249444982191af1 0x130c209879f1096))))) (q (q (q (q (w 0xcb449387590f2a 0xb2416182b9057e 0x246c3e58b8d055e 0x23740f288ad03ce) (w 0x21fc422885d0fae 0x2314542812b0df6 0x61c0cb8b490b06 0xa0c07e82cf123e)) (q (w 0x7840f388708257 0x4ac495883d030f 0x65e2a480fd0506 0x19c449384c30d7d) (w 0x2a4439482af0d46 0x246a10cc6310702 0x8662bd821903f2 0x23740cb88f5150a))) (q (q (w 0x217443c87011112 0x4ac49582cf10fa 0x65e2a480fd0506 0x20f420481871245) (w 0x152407e82831256 0x2a2446a44518256 0x338c3c788dd118a 0x207c2048923032e)) (q (w 0x152407e8283113a 0x114447a82cf123e 0x248c22888f50432 0x24ac43e87010812) (w 0x217443c88890256 0x3f42a488dd0506 0x21c20cbc1ed0257 0x1bec41e819703e6)))) (q (q (q (w 0x17409580fd0a92 0x5a47a6891c832f 0x7c44568b7700ea 0x338c298892109a6) (w 0x231444e878f103e 0x160c48f8a030bba 0x65c495856f1692 0x4ac07e854900ba)) (q (w 0x291c43f419791ea 0x76c0cb421999c6 0x21c441e41978256 0xb3e07e85491256) (w 0x724204c0450f61 0xff42db875102fe 0x4b409789a30f9e 0x2274407878f0432))) (q (q (w 0x1276001891c88a3 0x27d2261c16d0005 0x65c537457b9312 0x23d45428a768b8b) (w 0x2a1403e87908b9f 0x19410c8a6e8ba7 0x2a142e7891908ce 0x17da2e7c857123e)) (q (w 0x177e48d887106e6 0x177a2e7c1db0b9d 0x246442e87d703e6 0x18fe38e846700ca) (w 0x293a2e7c5cf1242 0x2c72320c91906e6 0x194320464b832e 0xb244f6468388ce))))))) (q (q (q (q (q (q (w 0x171458e89270d0b 0x17162338065115a 0x176c2ee84b71a75 0x246c43886830b8a) (w 0x7c42e7863f03e6 0x2a142078a6e8b8b 0x24844628d3b123e 0x2884622898a881f)) (q (w 0x177c17d87d700fa 0x76c47a840f1232 0x17742ea84b71242 0x19449585b30bb6) (w 0xbee438891b08ce 0x103e0908f091509 0x173e07e8b1d1b5d 0x17142e781f305f5))) (q (q (w 0x1716616814285f7 0x12a2e7c1f31c55 0xed41bf88930ce6 0x1f541db8331065a) (w 0x23144568c130592 0x7cc0f681f11236 0x217439d87d7160e 0x1a240ed85cf11ea)) (q (w 0x1aba025c925124e 0x27b442d832b16ae 0x209a198c85d10d6 0x201c31fc60d0926) (w 0x1e4444e8a850f1e 0x2c7448e82750d2a 0x1eca341c8ad11ea 0x241a045c4670116)))) (q (q (q (w 0x22c48e8d310ba6 0x22e44e880711ea 0x136c48f8d3b0871 0x10e649084210b32) (w 0x19a448e867b07b5 0x247c4498d310896 0x16640bf84db09b2 0x249451683eb0b3a)) (q (w 0x1cec583889d101e 0x1f42a689ae87b7 0x34c448384ad123e 0xf6c22181bb08ce) (w 0x304c40784390116 0x1a6c47a85fb113a 0x24841fd88c5115a 0x17742ea86090d1e))) (q (q (w 0x246c34185b30bb6 0x76c2e781f303da 0x12c0f88925032e 0x2a140d1863e8097) (w 0x7c4456807503da 0x2474025819711ea 0x173c44e88070f1e 0xb24198408b83b6)) (q (w 0x173c0f9891b03da 0x22b4249819703b6 0x22c25e8927097e 0x7b400e82fa8347) (w 0x7602581971b3e 0x209a025c08b0346 0x23ba045c99114fa 0x12a0d1c6310c8e))))) (q (q (q (q (w 0x12f400e43319b12 0x760258daf0662 0x12e3ec8a570e51 0xcc63a181810065) (w 0x76c47a81f31236 0x36bc0f888ad003a 0x2a143c843db9232 0x7c413a85cf03da)) (q (w 0xd221cc1db11ea 0x2c0c40040358baa 0xd62b780351cc2 0x247401a86910871) (w 0x6aa01ac3db003a 0x7b46cf8c1d0ca2 0x10e407e83308873 0xd40f984bd1236))) (q (q (w 0x23d40f888ad07b6 0xd648c801d03b6 0xd417dc1ed05f5 0x5240f882748663) (w 0xcc448c81db11ea 0x248400e84248663 0x7b42ef43318662 0x173c19889910fae)) (q (w 0x7cc48c803503b6 0x1aaa01ac01d14de 0xcc6339885d10b6 0x320a1edc5b90ecd) (w 0x8a44b744399912 0x110e12d8c508453 0x112e105825915f9 0x1802256cbad12cd)))) (q (q (q (w 0xedc26cc7df1426 0x16222a6c94b12ee 0x246c4928a3303d6 0x26243398a071356) (w 0x242c1e583c701fa 0x4ac38e8919032e 0x28cc69b45cf8866 0x16c22e9c4b30be6)) (q (w 0x228c29b867d192e 0x3d145e786150ba6 0xf2c2ec84330966 0x174e0cb812b078e) (w 0x24ac43e8d450e01 0x21fc4d2854919aa 0x1c744c445d581fa 0x175467f84211432))) (q (q (w 0x174e14585d3124a 0x1f8c2eec84d0c85 0x170c4d28701080a 0x1f3c43f89bd0892) (w 0x185c2f9892b10fa 0x65c49180fd0a92 0x26f22efc615124e 0x177c2e9863f8926)) (q (w 0x248c07e8549124e 0x18fa2e9c28b032e 0x65c49180fd0a92 0x2ddc1aa8ade8c7f) (w 0x2e5433688f50d86 0x63c2d8842103ae 0x185c05283e10016 0x207c3c7863f0ce6)))))) (q (q (q (q (q (w 0x22b444888530afe 0x1294531879b0956 0x247c4de84490b86 0x19f42c288c519aa) (w 0xf3428a871d1232 0x248c3e785b30256 0x19407e8549032e 0x954218457f88ce)) (q (w 0x249444989ab0cd2 0x164c38e89190afe 0x1fe444888530ce6 0x11242e184a514c6) (w 0x1942a489bd0f9e 0x3f40cb892308ce 0x26ac61b866884ab 0x15fe03289251126))) (q (q (w 0x298c49387f90ce6 0xf241fd8cd71a5e 0x298a1fdc615123a 0xf541ee88f519ce) (w 0x224c6a386190172 0x2f5431886471c7e 0x174c38e890b1232 0x24741fd8255124e)) (q (w 0x21144de84490c7e 0x1e3c448885310fe 0x231466a891f113a 0x24843e785c30b0a) (w 0x15240cb89230fd2 0x224c117425581fa 0x2114117c92507ae 0x125c24c891f10fe)))) (q (q (q (w 0x248c07e8549137a 0xcac63b43dd832e 0x104c64782af05ce 0x18fc1e6851f07ba) (w 0x12644938cd50df6 0x1f8c426849b115a 0x11242e18255092e 0x248c2a489bd0f9e)) (q (w 0x3b62173c0fd032e 0x242c48d83b5075a 0x104c2648c8b055e 0x106c117885d0fae) (w 0x22b43f1884d05ce 0x126424d8497124e 0x112431f85c304aa 0x248c2a489bd0f9e))) (q (q (w 0x3f443f8845032e 0x231466a891f0df6 0x14444e7422f8b0a 0xf5430c425589ae) (w 0xde417a42e7880a 0x1c0418384df0c76 0x20f43df89cf0d9a 0x95417387e310fa)) (q (w 0x1f3c22489251126 0x65c4918549137a 0x21fc4368845134a 0x24ac07e889114ae) (w 0x3b64186833884ab 0x1f1442686430f06 0x1c0420282350fc6 0x15242e1887d107a))))) (q (q (q (q (w 0x11240cb892301fa 0x136c1f042359256 0x21d443e85dc85cf 0xf564d283399256) (w 0x33f411a814d0b15 0x21f438086310c2a 0x26f43e7891d0c2e 0x26940cb89230a92)) (q (w 0x8bc49580fd10fe 0x1e6c17343dd80ca 0xbc6fe42e78b6e 0x248449487e887c3) (w 0x248c07e854907f7 0x1754493441b832e 0xb3c0f788ad0956 0x8bc31f812b0aea))) (q (q (w 0x15240cb8923137a 0xf7412a42cf81fa 0x162c0f488ad0936 0x26f409582cf123e) (w 0x3f40cb89230a92 0x8be20d83e1045e 0x65c1c381e90255 0x184411a4255845e)) (q (w 0x204464c8387029a 0x269438084050eb6 0x21b422089bd1256 0x21f43e785c310fe) (w 0x3f42a489230fd2 0x65c1178d370a52 0x8bc0cb83870d9e 0x173c62042359216)))) (q (q (q (w 0x124c3f48921045e 0x65c4918549137a 0x177c44942cf81fa 0x11a449243dd859e) (w 0x211411a86fb0bbe 0x2244429887f10da 0x204443a884d07ba 0x174c48e84970eb6)) (q (w 0x1fa4490890b059e 0x15243e785c3137a 0x11040cb892301fa 0x162211ac283045e) (w 0x246402e81d5010e 0xf1c0cb812b005e 0x17611a822f0796 0x38fa167c71d1dd9))) (q (q (w 0x327a1eec631072a 0x152416743e185ba 0x1740cb892301fa 0x249c1f088ac859f) (w 0xf8648e84990936 0x26f424d81e91159 0x365a20dc0fd0a92 0x14cc0e487ef025e)) (q (w 0xf3c03e85c3094e 0x267c244848d115a 0x4ac20d891d0866 0x246447a82350882) (w 0xf2c1e38589059e 0x21fc52387cf045e 0x26f4249889d0f1e 0x248c2a4805d123e)))))))) (q (q (q (q (q (q (q (w 0x1ec2234c0fd032e 0x640968a631736 0x14742da818107fa 0x11a449089170432) (w 0x22444de8a471506 0x152448f87cf10fe 0x11040cb892301fa 0x246447a805d045e)) (q (w 0x1b243164469859e 0x10c022835f0b3e 0x22445418a270302 0x2e2c04c40458a3a) (w 0x1143af87510756 0x29dc2da81270246 0x23143e789bd0a3a 0xb3c48c84690aee))) (q (q (w 0x248c145805d11ea 0x8d42a480fd032e 0x124c05d83e08133 0x2443af8c068177) (w 0x341c28123123a 0x5a450e81c9038e 0x23d411a822f0256 0x24842348577118a)) (q (w 0x65c49185490132 0x22743c7885d1066 0x3821afc05d01fa 0x334c13282a7003e) (w 0x249c03980a305ba 0x24746178ae7115a 0xf2c1e38005070a 0x55a00fc9bd0926)))) (q (q (q (w 0x28e22682dd044a 0x2b9c48e8433133d 0x1222051c0a3124e 0x126c48e8433198a) (w 0xd7c00f80a3115a 0x17644de84930176 0x11a42bb80991242 0x248c09580fd0a92)) (q (w 0x17411a822f032e 0x14dc6a4401f859e 0xe14244848d143a 0x106c48e815f0866) (w 0xe1c69b82350256 0x124c3e785b3045e 0x152402e801f137a 0x26607e81971246))) (q (q (w 0x124c12a848d04e9 0x23d428e807d137a 0x26449082cf1232 0x17400f81971246) (w 0x1d42051c0fd0a92 0x22b42108b8b07d6 0x16d400882550146 0x248428e8a77008a)) (q (w 0x7c3e789bd0132 0x152447a82cf1232 0x1740cb892301fa 0x75c61788ac803f) (w 0x3f42a4883b123a 0x8d400f805d1246 0x1482022c12b032e 0x35dc48e81d30a76))))) (q (q (q (q (w 0x22b44de8c2f0926 0x248c07e854903ae 0x65c11a805d0516 0x4ac00f8045030a) (w 0x1140ea8588808b 0xf2c1e381970256 0x13e2022c01f045e 0x24a4633405d8a2a)) (q (w 0x1d5a04ccaa90686 0x3aac3b340a39872 0x3865fe89228177 0x2ec6048eab0f9d) (w 0x247422d89228177 0x279c23785fc8257 0x20a45108a471066 0x11d401d8dbc832f))) (q (q (w 0x136c0cb859908d6 0x65e28b84f88077 0xee2dc803b0fd1 0x8be26785510f5d) (w 0x8d605982210559 0x254212ace4b0ec9 0x2f0445c42a792ca 0x3b3c6ab8bf4859f)) (q (w 0x248a1afc2d705a6 0x6aa05dcaa90176 0x2e42894385808a 0x1e1c75543ab97e6) (w 0x299c1f88de087c3 0x1f84286441b833a 0x1fac29a8e391042 0x25bc1e783f109b6)))) (q (q (q (w 0x106c0e981211bc2 0x14cc3438be88837 0xed444b87d7102e 0x3b143438330889b) (w 0x7940eb891b089a 0xabc233806505da 0x252c38e841a8663 0x74c09083310c8e)) (q (w 0x90c1e781951c72 0x18bc00582af0c62 0x2f7c15682ab0c52 0x2ee423380650172) (w 0x87c1c242438c2a 0xcc631180b91c72 0x2ba462f815d0e29 0xcc40058a6d0332))) (q (q (w 0x18545dc86231256 0x37c59f42438486 0xcc62908e8b0d6a 0xc4198871d0c49) (w 0x2e430a82430c4e 0xcc61e586f28487 0x1c741b1843d0652 0x18a435a80311676)) (q (w 0x185405c82ab17e6 0x207c6d7889c8063 0x18ac35c83cf0aae 0x19438e80211bc2) (w 0xc414d838588ce 0x48437d8e39069a 0x3c400480071792 0xc605c819503a6)))))) (q (q (q (q (q (w 0xf3c490885713a9 0x2c2c154871d0e7a 0x38e443886150062 0x247c12186fb0172) (w 0x106e30a8bb88063 0x1cf421a8483194d 0x75430a82ed0cae 0x6645858ae903ba)) (q (w 0x1fac5ef8e8b14da 0x1bec018841b0016 0xc648f80b90486 0x90e53681df15d1) (w 0x247c1e08c4b0709 0x36bc59943858486 0x113439f8be8889b 0xefc10883290dbe))) (q (q (w 0xf3c1c282d505b6 0x119c03283630ac6 0x2f240908e39123e 0x2aa40ca81d301e2) (w 0x2c0f381d90e3a 0x2e401882430836 0xaa41de8368870b 0x6540e98bc9070a)) (q (w 0xc4121841b0016 0x21cc37740318172 0x51a121c6150442 0xa6c53881cd17d6) (w 0x77c16a85130422 0xc452d82430c2a 0x76449481248487 0x79c1a1871d0146)))) (q (q (q (w 0x78c75582a90496 0x25ba1c2c03103be 0x220461c87071036 0x14455480e10656) (w 0x18c438e8a751876 0x78c4668ab91966 0x18d402a81e703b2 0x8845388121070a)) (q (w 0x90c15582a9043e 0xda2028c91f0062 0x1b9c1088d270482 0x2cc01881cf0c2a) (w 0x3c3c659405585b6 0x18541d5405580aa 0x84405986a9043e 0x156028838900aa))) (q (q (w 0xda4070c3150781 0xa8414f8211039e 0x2cc30a8513043e 0x146018805100aa) (w 0x293202ac1d50131 0x1854289409989b6 0xda20e7c0b30062 0xbe4430424194f2)) (q (w 0xa840598a6706d2 0x2a940d18a928167 0x1c744948eab0e76 0x68e18e8325191e) (w 0x2caa121cdbf0951 0x12a41218aa903c2 0x24a443f89a50dc2 0xa7e2e08baa8487))))) (q (q (q (q (w 0x222451081bb0b31 0x41c26d829f17fe 0x68c495824306d6 0x2cc1b58d950e3a) (w 0x73c10f891f0422 0x2ce0288031014e 0x68e4388e390015 0x25020ddc3630551)) (q (w 0x238425485c10e3a 0x41a0e7c8971296 0x2ffc14f82438e3a 0x1ebc1da87d914ae) (w 0x6ec15781cf020a 0xc462e836b071e 0xabc1f088b08377 0x87c30a82ab07ea))) (q (q (w 0x75c0ea8211119a 0xdac0dd839d03b6 0x293a0ddcc5d0062 0xaac74582210346) (w 0x317448d8897055e 0x24aa0e7c0311b12 0x267214fc9a50e06 0x2ecc08284cf0702)) (q (w 0x124c14f883710fe 0x2fc4318865b0d76 0x8436f86f30792 0xd341b483290536) (w 0x38e417c871d01e2 0x29c40d18a670016 0x83430a8c5d123e 0x8bc40d41a38442)))) (q (q (q (w 0x248a117c107099e 0x8bc42e88330bd2 0x7540f081dd1552 0x29b4574871d0242) (w 0x68e62e891f0346 0x18ba117ce391a15 0x233414fcb33079e 0x185462e891f045e)) (q (w 0xa7a117c2ad04be 0x8bc0f0891f10ae 0x2522117c61518ba 0x2a0c0e98169033a) (w 0x484117429f9122 0x68c62e891f053e 0x14d423c8702845f 0x1f5c3ed8817134a))) (q (q (w 0x2c54438429f876e 0xa7c26d8242870b 0x1a4474d42438c2a 0xe140908242853f) (w 0x1b8414f818903a6 0xabc11787af020a 0x68c15682ab04be 0xbfa082cc5d123e)) (q (w 0x73c08282111d0e 0x2cc01881bb0c2a 0x67405d410580a2 0x7740eb81e503a6) (w 0x144c31782ed0056 0x317401882ab1092 0x2c3a05dc615198e 0x24f454b8941062e))))))) (q (q (q (w 0x29743928b0e8347 0x3a6c0ed82a68377 0x248426d82190376 0x6ee090891f0346) (w 0x6ec0f081dd00a9 0xd040af8ece80ab 0x1bb438e81bb00aa 0x92c120405598ba)) (q (w 0x1561108a6700aa 0x7740af8ecf05d9 0x57e7458ae90682 0x6ee63789151939) (w 0x9c428583ff145d 0x864394872b0a6a 0xf34220892109b6 0x224452b887f148e))) (q (q (w 0x8c438886df0de2 0x68c44b8a4f0656 0x86449041a3860a 0x1520e7c1210a92) (w 0x1934565405586d6 0x73c02a81a30792 0x1bb4090815f0e3a 0x185466382110176)) (w 0x1560188c5d123e 0x185402a81bb1d55 0x2cc0288031020a 0x319216))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,710612040699212945765163065358),(1,50033080901658),(7,1188999232510689289),(9,50180588158495484353449991529799450666),(14,15100780659),(15,14563917939),(16,1941675),(18,8892339555959957741659),(23,516155),(24,69823362131476081516896302),(25,933978),(26,1843357),(27,19647221536763092773609498),(29,34760196392146838867271742),(34,1777779),(37,176479401771068),(39,1008866795845255230),(43,69520097334589041714610214),(44,1040450275608494287),(46,981904030141407347),(49,8043712744282888683655),(50,639039),(51,1288072927291629590),(52,981886983818403975),(54,72845455256518530608226440),(55,936862535705043083),(56,66497856833785376934101137),(58,10551893428619366809617),(59,856720401538786439463030382670),(61,3394610782212584628246),(64,13208386731213306257446),(65,14352854951277132693521),(66,932332544376094855),(67,118210050777247),(68,18136064221712409658892305),(69,8377170021388932617682910504542225),(76,35063092015407191892148274),(78,842269349196734603),(81,8855446081557708406826),(82,1040445877024596103),(86,14021083914119762370589),(91,113809051148334),(96,981902925864427635),(97,117658348617879),(98,114859759901112006355722299),(99,9150670555626436157592),(100,126458401448087),(104,968387730009702535),(105,75264524642104469267742834),(106,67707446389373749988671514),(109,72543260780689007853240461),(112,869298094323687600),(118,28110587807869520008265734),(126,1777775),(131,119860592762970),(132,113813212414094),(133,14020534422193027555388),(138,1693419988063158328),(141,827009236169488605247933964302),(143,7600761199081552486428),(146,64683287418141281236942910),(149,1080987069696376894),(152,3172948079714691530758),(153,15637995687),(155,64987511238522682488291475),(158,118207768879242),(162,13577312604388663763017),(164,1288079525166702606),(167,8782503735888970096005641551355918),(169,8486475169637500330190),(170,932347938948243606),(171,8892267494516890919078),(172,6936818043812565958807),(173,36574064763938494388600863),(176,73752481730198266766049433),(183,9187564043225643245683),(184,896338107506932260831465168926),(186,8264551216572394627094),(193,123323420653508954811883530),(194,87421711769734),(195,136354542641209),(203,995415378779332723),(211,1837521980254421017),(212,123709286916303),(213,9187523502581048737944),(214,6490532023206920968054153402327046),(217,837748703112069185),(218,8523413690482456576143),(219,34155733450810477121011761),(221,75264524642109967228846195),(225,8855450578558924349505),(226,708166385832460672309781717020),(227,1288063580369010710),(228,1288063580369010702),(229,1288063580368977934),(260,222104838832168),(266,175926223003704),(268,34760676007492755315474454),(270,1121528813870080169),(273,1085494515467608198),(276,856729468851422472749632340027),(277,13208364209366475677737),(278,175926223003696),(282,1040427732599824519),(283,7600707137191977148442),(287,74962256293718162583183475),(290,1121515067826962569),(291,108203325485551235785089062),(292,128102769434758),(298,386272052933073161770873896986),(304,66498779238556251163148428),(305,113812741693455),(310,33853797224871844402069553),(311,272376127492265300983070040090),(313,569518312461471699435135221875),(314,113259361591311),(315,12953296912),(320,1121528813870252205),(321,63),(322,15906472125),(323,1085463728604979342),(324,827013467521006111746291261454),(329,130870278549740191475818510),(332,6125881967742025220367553468350478),(337,56221470781658621637165087),(338,96768433111086),(339,8265105228602035347534),(345,1121530462130905240),(347,69521167673662054769836182),(352,145686498721798),(355,995413729243398294),(357,15089576277628300705802),(358,33851841631294956146851856),(359,8264825971336050040848),(360,842268247806033966),(368,193528073035868),(369,463906499505545233),(370,1121528812259319953),(371,56826829549478661405584010258208637000),(381,136354543034525),(382,8892344073855182692552),(384,98968060182643),(385,102266595065971),(391,136349642924089),(392,297140974715081595626671513649),(408,136355885195379),(411,7674777888649368551563),(412,7626800063993263472034110709104712),(413,14462787817083144306712),(417,1080987069696835665),(420,136901614207129),(422,136352328261784),(424,136351858401432),(428,1414163272303001642),(429,131951999426590),(430,1414163272302936090),(431,9187564043225642967215),(442,569518312424582741825109966982),(443,9187564034978970435768),(444,208914994389037),(446,224854490456104),(449,13577884589027586605086),(451,1117015867454496920),(457,106115557032093),(458,1657386792259428431),(459,105565801365660),(460,569519219266552935536223912070),(463,75264524642039040540418107),(464,1441231049958326319),(465,2292184664665857618760822073540625),(466,4219253764885110406635521900691482),(467,96768768565387),(470,4058576464279895351321),(471,131956428611680),(472,13355960685452182904911),(473,117277610963797497260507153),(474,1441187619047702576),(475,1441187619047669808),(476,968382784086392978),(477,1585333595798208599),(481,9150666051479267647654),(482,216059672625224),(488,87420772081710),(490,8539508496157588641111737016975432),(492,4243161012353345503263),(493,495449291432263742),(494,13577925162657395777615),(495,25995004526041467670028294),(500,72846488427326089177825432),(501,4058693564468283301907),(507,12322785372643577421855),(509,119854150197336),(513,1085485721589457035),(515,279807697622416117655392100366),(516,104576326557677773400432651),(517,594279228978066643760893263987),(518,9187564043225575850098),(519,8523368653383382794263),(521,1121528813870252208),(522,136903225057395),(524,8892123369431062618246),(526,1040428282691182727),(527,228711304773742),(529,67705675564995265731706902),(530,1794162),(531,79172421296209),(533,72846045561347634380341390),(534,8892371099300633370793),(535,1558295504352436235),(540,1085497268072366281),(541,1049465168827113642),(543,1585320401255915597),(545,932341891634405515),(549,1035930730445004973),(550,8854833519981247315990),(552,20106906185727400971381936971800100895),(559,240188176272918688670088126495),(560,1288061931101593614),(561,36574249289928775217668125),(562,240187269024894923367306575878),(569,33551270577037458050113562),(571,72846340961487379489980587),(573,8855139767503949258778),(574,12322920481182758551566),(575,12322920481182758518798),(576,12322920480632667160590),(579,75263749811297729922900116),(590,113255804805146),(593,8855148803289835233310),(596,4464630040274173149244),(598,8265123215508995792923),(602,65894168840374084862853258),(605,116562259992721),(609,50033080918045),(610,132505379938449),(611,29319698112933787498397710),(616,8855446076609772716209),(618,2454453841690544221455374980022290),(620,176478126571600),(622,55497500129265117808062694696736251927),(626,118761685377159),(627,14315218372491477352488),(629,118211795902578),(631,120410819158130),(633,120410953375858),(635,118211661160562),(636,981902380739747955),(638,963886882650996851),(639,981901281160478835),(640,981902380672106611),(646,11807033183448947212336),(647,3579078221850571399216),(649,8523413693231168536710),(654,4058693557871012208654),(656,936862535235526815),(661,33249039122133801293537311),(663,1540279456911474758),(664,1540279456911474710),(665,1540279456911376406),(666,1540278906820018198),(672,123709421002775),(677,1837521980254511180),(678,5030592236876081089957114149273648),(682,75264524642109967228846253),(683,846825948315481241548315213846),(685,1085463729074856075),(689,981898531509198990),(690,36271058496239748084465688),(694,972895730904850567),(698,119311441690777),(700,62126769537071),(701,837731659675033647),(702,1035945575462789271),(703,7343049386465310918883807809093708),(704,132505110650929),(707,1040445326933483655),(711,1927601120164192287),(716,1558296054712647754),(717,1558296054712647706),(718,1558296054712582170),(719,1558295504352788506),(720,8302021240249109840075),(722,121510196109427),(725,132505044328590),(726,1441214007527989277),(727,3579078226249758760989),(735,4280153592337755906110),(738,62265509565910860868739206),(740,539804123892203639353182240794),(742,15101075486),(747,121510733349021),(749,123709890822301),(752,123160135155868),(753,3023201),(754,32438948847642),(755,4280140074392048091196),(756,106394622638975222121504855),(757,1585333595798102089),(758,29319845686886377174810646),(759,4169401058206027399182),(760,1558296054712623130),(761,1121528813870399662),(762,10551929466763308425241),(763,1441187619047702584),(764,11142342353119804121105),(767,193520556802136),(768,193520556802128),(769,193520556769360),(770,119861331779735),(771,1585329197751697425),(775,1040437628540108969),(777,569514684244995685410338291758),(778,1859699),(782,27808651491857247890653213),(784,1860035030454779926),(786,981898531508961418),(790,495449840047079466),(794,1121528813869990059),(795,8080516174183870578843),(797,36573880323514957748928556),(798,13355960679953819361322),(800,837730008193024056),(802,297139463225581012236298698758),(805,1085491220020060275),(810,299614738546134606435651559441),(811,40047192331988312521137636160897663115),(816,8597119600882410184846),(817,788217356501565579),(830,8080619774019407945867),(831,43433863667734),(832,1085481873164337325),(834,4169459592355658530833),(846,36574175444400737622671416),(847,8043645193034236928064),(848,15089729419809256800296),(850,34156213124709236039204923),(851,508957339790311471),(852,1121523313761656947),(854,13577312605488510795824),(855,13577312605488242360368),(873,16443531378),(874,8892267506061763010702),(875,8892371099301170503857),(876,15235440754),(877,33249039122127203351011342),(878,86446239720617420114878486),(883,132506654736553),(884,1414232548045086746),(885,1585329197751689233),(889,136355885252723),(890,136355884990579),(891,134704335847539),(892,571993285550394749589646360710),(895,517290344662091368881662396618496023207993),(896,1693419988130267224),(897,1693419988130267192),(898,1711429986982305821),(899,1693419987324829752),(901,8043712753078981705863),(905,1121523865060548665),(908,193520556793944),(909,75264524642109966758838415),(911,14631256179),(912,9187564043226247192749),(913,4243246586794384965711),(916,208914994790460),(917,208914994659388),(918,208914457788476),(919,19647332235244682319446033),(920,1121523314097250473),(922,1040455773166362759),(923,72845454887184323333021725),(924,109416641823901944197537822),(925,28455059518),(926,614088083290492036487918715022),(929,4058576462629554044945),(930,36574175471417937138941999),(931,1585333595798175824),(932,11806461178467313852433),(933,9187564043224099520687),(934,1441187618846343197),(935,4058720595411695034397),(936,213856219643910),(937,8486466158039661658246),(938,216055242899462),(940,213308745809960),(942,222652312666118),(943,224851335921670),(944,224853617901608),(945,355818458577100826),(946,34760676011998004210286618),(947,495449291499372606),(948,3547451),(949,4058698077415101939738),(950,837760799686606894),(951,3350797),(952,1035930176594927674),(953,3514641),(954,3547409),(955,12618469225971206258775),(956,869297544769167533),(957,15827824379233628250182),(958,8043492070650799120522),(959,5608458752491461664792),(960,1360189345268883470),(961,544998784414236732),(962,3547421),(967,3514655),(968,495430045951770638),(969,59485184133954048623355368225202864200),(970,216057524879400),(971,28991930430),(972,220455571390504),(974,113262180819002),(977,17531343052985563827470346),(978,8855446067262715068463),(979,15385084507616046448666),(980,3350827),(981,1121528812326428718),(987,3547439),(988,8356652372350208401395432087339056),(989,3186995),(992,3350835),(993,716152614698401838),(995,3383611),(996,837765749099577482),(997,495431697299800093),(999,495449291499438142),(1000,7859263338288086687922),(1001,3285329),(1002,508967235394953233),(1006,132503030800430),(1008,3547457),(1010,1013423729169129617),(1011,29319845722916825541869616),(1012,495449291432329278),(1013,842269349062525062),(1014,1013428677374484683),(1015,224306009833544),(1016,1080930438875078768),(1018,30830486416546749686562822),(1019,1085497266461343889),(1021,181972664418344),(1023,9187577554024525258919),(1025,4888575760105759737261835827740816),(1026,3481935),(1027,3514703),(1029,1292583126337929242),(1030,1585329197751664657),(1031,3514715),(1034,9150670554527931392200),(1035,3383639),(1039,3514711),(1041,554644895482819829831525859375),(1042,93469629595694),(1043,55501070128021962864207786376295604241),(1045,1085495067438080145),(1046,495428948319420442),(1048,9150670554527931400392),(1052,75264118755188602257924300),(1054,4464630040273904713784),(1056,968383331963191431),(1057,127008760782983),(1058,3449191),(1059,3481959),(1060,1121528813870399654),(1063,34759827421229969580310534),(1064,1288061931101593622),(1065,3416427),(1066,119857237205085),(1067,136353804386393),(1068,4464630029828141572125),(1070,27716862014),(1071,70125962543777011645227095),(1072,96217938935951),(1073,8523206506205483950226),(1074,569518312498405754068088193139),(1076,3383667),(1077,9150269668180800028720),(1078,3449203),(1079,1008926177123631179),(1080,136352327991353),(1082,222657614946376),(1083,4464634543873532084280),(1086,16643956851),(1087,28186624062),(1089,995415928132460742),(1090,8855148781301683175454),(1091,495431696897138705),(1094,508950192763306001),(1096,27918188606),(1097,15435980899),(1099,495431697299898416),(1100,132502963200105),(1101,14630494237),(1102,28723494974),(1103,132504104632497),(1104,34760417753075723381891134),(1107,1666458313749848114),(1109,1080969473349263407),(1111,119854485659731),(1117,8855148803294063091727),(1118,648584874647511056),(1121,9187577559523090161868),(1126,1117015867252736089),(1128,1117015863091470423),(1131,936862531476611143),(1145,747772005199160333164104368142),(1155,1085491219147604110),(1158,131951999442974),(1159,1666458313749848146),(1160,8264925050529462878257),(1161,131956831797359),(1162,75264524642109967430238414),(1163,12618554794363924963398),(1172,1785919),(1176,495430045951803414),(1177,8486484172436359430303),(1188,12766128796983192379418),(1194,486438792501616669),(1195,846820507706404471567714803734),(1198,1859795),(1204,6774919088359793276237139554197518),(1206,12322888955985366491143),(1210,7932816108707785031814),(1213,12322920488329584156742),(1215,111834788980404120722473010),(1217,1121502422705234089),(1218,131956832059503),(1219,14832836817),(1220,12482633771),(1221,113813011112078),(1222,132503232192558),(1223,4464607515129210863678),(1224,3383583),(1225,2629919),(1226,9150621011629736509529),(1227,113259361722383),(1228,6774859662702258768415709498835023),(1229,788217356300263559),(1232,136349643186265),(1233,4464607515128942428222),(1234,3449209),(1235,3088705),(1236,508960089576005661),(1237,4243246592292748247082),(1238,9150593952648576835612),(1240,27716862011),(1241,569518312498392242719450267763),(1242,4464634545523806371902),(1243,83022926962826),(1244,2892063),(1245,60477502087216),(1246,495449291230937150),(1247,495431697098489898),(1248,272364944707027889786091421714),(1249,62129386946622),(1250,517970586694565926),(1251,9150666051479267770566),(1252,529901811987425069342819254419),(1253,1040449725315334286),(1254,977397681265098894),(1255,4280162599537480450110),(1256,74962293196215708481609896),(1257,954876934080757899),(1259,3547423),(1260,391236204579843214819696541755),(1261,4464634540575601393744),(1262,8892375602350840225838),(1263,3357676757270472679438),(1264,495431697098473501),(1266,16108011631),(1267,12618090910408166268998),(1268,29319845686888028321480733),(1269,3579064714900986707990),(1270,495431697299865648),(1271,10551816859179364335633),(1273,1013423728900579470),(1275,12765664863547799822362),(1276,33247231138525652732559374),(1277,1085481323408703627),(1278,32989308665903),(1279,1292566082363932698),(1280,27716804667),(1281,117657944973335),(1282,86446239720610822038478870),(1283,62126769528879),(1284,4464607515128875319358),(1285,3121505),(1286,87420771614766),(1287,4058720581118111186975),(1288,1441187618913476656),(1289,3514721),(1290,194068164862008),(1291,1711427238203187229),(1293,27716468783),(1294,120407060603014),(1295,102814874558598),(1296,3383643),(1297,35063091929836598472204317),(1298,436899747295903791),(1300,103367400792108542871592982),(1301,4058562945784431853606),(1303,3099395317540793450536),(1304,1013431426891784399),(1305,1040449725382910154),(1306,4058720595412903247898),(1307,3481903),(1308,932332543839166598),(1309,495428948319354906),(1310,1085481322602963049),(1311,9187564034978500583605),(1312,8560329705974331482318),(1313,31131758528153741401669642),(1314,495449291230789661),(1315,3449175),(1316,34759975017706603835285526),(1317,1932092074401251350),(1319,495431697299898424),(1320,846820508149126327687409426454),(1321,136354475982937),(1323,3416445),(1324,1121530462063755417),(1326,486438792837185578),(1327,932341891634380959),(1328,66497856869814173953056908),(1329,213310893555784),(1330,1080977173152391232),(1331,102815008776326),(1332,100949364658410351719751694),(1333,8892366577556916633739),(1334,842269348257251467),(1335,1532018),(1337,932341340804694166),(1338,1085473625686343855),(1339,495445990749495318),(1341,136905372336297),(1342,3383631),(1343,9187564043226314039467),(1344,708174245916458614943049252976),(1345,3416411),(1346,117658348617751),(1347,8117553794013985955987),(1349,118761685672083),(1350,1085497266461483153),(1351,72543592668925858406916175),(1354,113260301770782),(1356,1121502422705283248),(1357,36574249289929326919868478),(1358,932347939015483531),(1359,106394622693045905977901153),(1360,132505715417264),(1363,16107552879),(1364,123159933321309),(1365,8892371093803075444872),(1366,1080987070167130256),(1367,5030609578316005951336709367120011),(1368,1040445877024571527),(1370,1441187618644942865),(1371,8043712772873949134986),(1372,132506721845420),(1373,132503567728809),(1374,8523377664984039940300),(1375,1103499570611110003),(1376,968388282986643591),(1377,7084382987553988771984),(1378,4464607518977232977976),(1379,986406530055766216),(1380,72846267097939996992471174),(1381,1121523865061326963),(1382,510087517066062502825445023766),(1383,1035947225669755014),(1385,118208171532426),(1388,4464630033127347781692),(1389,1918659564040838266886),(1390,1116979576859156510),(1391,63779258220604),(1392,4464630040275247136830),(1393,91277957943856334436089870),(1394,128108541042822),(1395,508960090113040446),(1396,117657945956491),(1397,508942496181977135),(1398,114363102060679),(1399,916150590515426508145647042576),(1400,4058693557869133144078),(1401,19647332235251280530194458),(1402,8892199940523017183388),(1403,1116994973847191595),(1404,132505379938511),(1405,495428948319395866),(1406,1035924683063902376),(1407,8043753311868605218931),(1408,3984911084076289835034),(1409,9187564043226247241842),(1410,1585329197751689295),(1411,3481963),(1412,103915594293390),(1413,96218677321870),(1414,8523382166934332252302),(1415,414381199000723518),(1417,134702188085363),(1419,75264118786712700137881800),(1420,708163969013848120577982390350),(1421,1040445325121503367),(1422,1085491220020134095),(1423,1657386791789404177),(1424,981902930294153331),(1426,208914793332796),(1427,1121528811319795827),(1428,495449290693918749),(1430,1121523315305357481),(1431,202317723467824),(1432,1040449725315760270),(1433,4058680060816763895830),(1434,864776894657568827),(1435,118211594215559),(1436,9187311814154826997899),(1437,936862535503962271),(1438,968388282987135177),(1439,1080969475833340048),(1440,936862535235395729),(1441,9187519000082476769395),(1443,8043748803866770071667),(1444,136904298930380),(1445,103915862507635),(1446,121510196502728),(1447,9187460451637516640371),(1448,123709890977992),(1449,75264487744112722489966707),(1452,9187577558973267247304),(1453,932338592024764462),(1454,932356186829086879),(1455,1085491219147604166),(1456,1288116359007485966),(1457,8892199941622327533721),(1458,132506252378321),(1459,134704403030131),(1460,132504104607790),(1461,119310837670039),(1462,1121523865396904051),(1463,136905573990569),(1464,79167991570447),(1465,95667175546895),(1466,10552551026186196074555),(1468,1020135437826175646525613916185),(1470,3800425643785434152982),(1471,8523391176882903441610),(1472,75264487744095128156168307),(1473,4058720595413238890558),(1474,127007620407462),(1476,1121520016703504534),(1478,1441187619047669789),(1480,7505387856700236711194163241508891),(1481,1085497268139204777),(1482,199019188731978),(1483,981899081869263046),(1484,1288079525166702614),(1486,132506722214096),(1487,75264487744095128089059443),(1488,1085494515534741673),(1489,14905261979072161218600),(1490,33249039117628000965189663),(1491,1040449725517127830),(1492,1558298803491651610),(1496,508960089508896797),(1497,12987489696179685089360),(1498,1040455772025503878),(1499,4169450606599229636687),(1500,1040455772629491847),(1501,132505983983792),(1502,1035951067315855456),(1503,1035924132972314758),(1505,486439341653450800),(1506,1657386790648553519),(1507,594258975485609414469410275342),(1508,98416425255046),(1509,9187460449436949430387),(1510,118761685926023),(1512,932356186828890247),(1513,136901546647641),(1514,132506722107596),(1515,8855414550312466382990),(1516,136904768421977),(1517,8486475169637500305608),(1518,8486466158589753508040),(1520,75264635363109005894017224),(1521,1121520017039089872),(1522,9187564043226246914162),(1523,235308374147119),(1526,1103501769634365555),(1527,981904029939548275),(1528,8560329705974331457736),(1529,74962256293718159898493070),(1530,1121530463808970968),(1531,62265435742883225868632126),(1532,15436726383),(1533,436899196935856145),(1536,1842020078430904330),(1537,208914994831452),(1538,75264118786712700272099528),(1539,1837662168523931727),(1541,1040450275608510671),(1543,10551893428619366842385),(1545,4058576464279895269393),(1546,123623216985053249499414538),(1547,224306882388040),(1548,1085463728873529489),(1549,13577668391508474921040),(1550,1121528812863619241),(1551,1558295504151109661),(1552,4058720595962793279505),(1554,9150422813657874776121),(1555,1040455770481967273),(1556,1085497268072366249),(1557,116010557792371),(1558,927828394523099279),(1559,4058720593763770023953),(1560,72541305209597127284998175),(1562,7084401001952498221200),(1566,8855301933380122583070),(1567,58337570675922776699854991),(1569,299610809242086470557005873192),(1572,102265050898493),(1573,136902151184556),(1574,981897974974750798),(1576,932341891634380939),(1577,616564264862611905650470617239),(1578,12618036865563303231567),(1579,36574249204342790111494173),(1580,515043206896254627164032450700),(1581,1085491219147350155),(1584,8855365002463449587776),(1585,1085487920612253835),(1586,11584825526706189361181),(1587,1008866795845189694),(1588,7464540824947335808532202278879280),(1591,75264524642109967228846280),(1592,126456723005504),(1593,1751932692720738310),(1594,12322920487230139654158),(1596,119859249930267),(1597,972895731106177177),(1599,708163969235181989925675720735),(1603,1121523315976626377),(1605,1085495067505336465),(1606,193528609906779),(1607,1121530463808970936),(1610,116008611299462),(1613,1630363544825077837),(1614,1121528812863561843),(1615,1121528813870227632),(1616,15827801854637481967630),(1617,1711434386572714076),(1618,127008761258150),(1620,1040450275608019079),(1621,8301976199303757439023),(1622,968358042658750598),(1624,13208918204898006065250),(1625,106115557187752),(1629,1035913683047817277),(1630,132506655137993),(1631,118761684885527),(1632,916145150349301292709144051742),(1633,1884271),(1635,1121523315976298665),(1636,121509928083591),(1639,9187523510829668040878),(1640,12618090908207934595091),(1641,1121528812594897041),(1642,136903762043084),(1643,1121523315976560841),(1644,8560329705974532849870),(1647,1121523865061171353),(1650,4169432588352093806640),(1652,1085463728873414798),(1654,3357600187830268846102),(1656,1035941726299480203),(1657,132506990280785),(1658,5050926654774266365506549070626955),(1660,9150666051479267565703),(1662,1044962122311327951),(1667,113809252556943),(1670,9187564043226247192752),(1672,1585329197751697487),(1673,114363102224523),(1674,927828394320977935),(1675,64383048328715367900954771),(1678,72543814313632103021019278),(1679,3579078221850168516630),(1680,777460801270952862130324717608),(1682,121510599155912),(1683,1085473625216540847),(1684,132506722107595),(1685,9187564043225576104141),(1688,1085485721589465289),(1694,113812742193227),(1695,2140056527769685803014),(1696,1013430876934668495),(1705,1040449725315375251),(1708,100949106403997718168084494),(1709,1842022280406908934),(1714,986402131471908998),(1715,36574249190831991229481016),(1716,27808651550416138681237526),(1719,1121523865262686420),(1720,1121523865061171369),(1726,7969961829221736317074),(1728,116009685147786),(1729,986402128519151755),(1730,96768164479022),(1732,1687663),(1733,120410147479663),(1734,13825851503),(1737,932356186829086859),(1738,103916399558813),(1739,1842004685268148230),(1740,1441218405574623285),(1741,14020966698481915248693),(1742,43524908584347951105007663),(1743,1013428677374443677),(1745,19646963250823612227272719),(1748,10551947471814895312910),(1749,1040448076048335047),(1750,113809185431598),(1751,1966191),(1752,986375739837407374),(1753,1085463729074946190),(1754,113811198722191),(1757,1425519),(1761,896312544523829383),(1762,79172421034033),(1765,1085481323207401670),(1766,972895730300936330),(1767,9150670557827942441133),(1769,130870278536229392593797134),(1772,97318457401482),(1774,67707557569739948162424879),(1776,8043712770123626700938),(1777,1040455773166624934),(1782,1823983689688825871),(1784,1040449725651321031),(1786,8523413693780991524998),(1789,1085495068646301872),(1792,977399330801049742),(1793,1085473625619234989),(1798,8264843959344266731547),(1804,12953264224),(1809,106114751766574),(1811,6936818043812565958802),(1820,842260551761551502),(1821,1040455770549117063),(1823,136904834941030),(1824,8117553800061904306330),(1827,127558852501670),(1828,96768768532615),(1832,968370137823658119),(1834,1121524412400894064),(1837,79169199677487),(1838,1121528814205984944),(1840,1085491220020134100),(1845,131957033476281),(1846,936862535503691847),(1847,792727003308638254),(1848,65894353330339971014918343),(1851,1013423729169260689),(1856,118761685573767),(1857,96768768655499),(1862,131955220553809),(1864,9187451438390478045365),(1865,113260301246479),(1866,11806353092076257116216),(1869,927827290380312637),(1870,1121528813870096557),(1871,932341341542989959),(1875,131956025974874),(1877,16107815023),(1878,12765664862997775114269),(1879,126457662529583),(1882,8043708210992957235217),(1888,981863890114289680),(1889,8265136755452319170704),(1891,8855419025868774957083),(1892,3357663239872641736718),(1895,1121528813870317752),(1902,10552519508142810587167),(1904,1085463728873414795),(1908,94909827262565352731508783),(1914,1116978477548707933),(1915,1080949679992873053),(1924,1040450275608486038),(1927,132506654875817),(1928,8744738590020196720838),(1929,72846304009446391815987376),(1933,8855401009271242760281),(1935,8855328947281171587153),(1937,932332544376094859),(1939,8486466127797655748697),(1941,126456320352314),(1942,126454307086364),(1944,8855446057364291846193),(1945,8043428996612623147089),(1946,1080990366889271354),(1949,981871590654828571),(1950,932356183070220359),(1951,65288783476244755810246792),(1954,1085484072322023622),(1955,34456304550111119189278738),(1964,96768432914478),(1966,1085489020191244460),(1968,1049465170840576134),(1969,7600743172038122463310),(1970,8302021239699354034383)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2521993 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x27da028cc491669 0x222406240558b82 0xb6c20940b38fc2 0x2c9452b88908177) (w 0x19cc4d541058d0e 0x68e05789b682bf 0x73e20189d31e89 0x8be04f84bb0915)) (q (w 0x9065cc81811015 0xf32121c68f12e1 0x42430a8b8509de 0xa7e011862f15da) (w 0x1943c8807d0921 0x292c44e42ff88ce 0xd0625f8b70862f 0x8c01585a90921))) (q (q (w 0x252a1c2c0fb0296 0xe821cec9431412 0x36ec50d839d0fae 0x312449643ab9216) (w 0x12ac480405180a2 0xf864548905110a 0x12421facb730f21 0xac0028403887a)) (q (w 0x13ec1e5814b0046 0x18021c2c0fb070a 0x36d220dc8b91d82 0xbfc47a445b81f6) (w 0x4846c08de313ca 0x13a47a284f30c2a 0x23d2234c3850a7a 0x8bc6c98aa707ea)))) (q (q (q (w 0x119c0328f4508d2 0xe14274853d0242 0xc2c0758d3e88d3 0x273c3688b910082) (w 0x224c00687911262 0x214c43f886d0016 0x119c03289e51122 0x108407d84d30242)) (q (w 0x11a421b8d811bc6 0x3ae1c284f30c2a 0x3ac57c8aed0015 0x11a421b84e901f6) (w 0x2462075c8f5070a 0x3142185c9210482 0x37d436b80b10ac6 0x108418544698c2a))) (q (q (w 0x11a41138cf11b26 0x37d411344699b9a 0x84459c8a5888d7 0x33c410f809d047e) (w 0x1084185802908d6 0x11a4556809f0922 0x37340148143172e 0x2fb447a84d30242)) (q (w 0x2bfc1e5861501f6 0x3ac1c285390a7a 0x2c42b182ac813b 0x28140f486dc88d3) (w 0x22743c7846700ca 0x50c234890b0d26 0x4842338065000a 0x3ac29e80fb11ea))))) (q (q (q (q (w 0x2a234c385013a 0x11a421e846b97a2 0x14f457f83cb01f6 0x11a61c280eb0a72) (w 0xf2c21e80fb08d5 0xe1429c853d15fe 0x1664490446b81d6 0x11be44e880f1552)) (q (w 0x124423380650842 0x119c032879100fa 0x11d40f48b7288eb 0x50c48586930f22) (w 0x11a4235800519e2 0x19430a809d1bc6 0x3ec269812108ce 0x23d41c280eb0a7a))) (q (q (w 0x2482234ca6f013b 0x1ee269891900f6 0x208a235c0eb1241 0x242c2dc89731222) (w 0x11d612084211b26 0x90423a8421045d 0x73c269846b1232 0x274234807b09d6)) (q (w 0xe1429e80eb11ea 0x8c312407b8242 0x3ac29e80fb0016 0x123a03dc38500f6) (w 0x14f422d86251eca 0x122a04ec07b070a 0x3ae27481a90b42 0x122c117c7ed0879)))) (q (q (q (w 0xfd655383f48483 0x241425187451211 0x2cc45ac83f51206 0x12f42588519087a) (w 0x124c25b84bf0352 0x19448580eb0482 0x48404e89b708ce 0xe1429e853901f6)) (q (w 0xd40fe409d80f6 0x23d41a087908483 0x119c032890b154e 0x14f40908337097a) (w 0xd061c2807b013a 0x8fc47a8cf10615 0x146430a815d14b2 0x10840d484bd09d6))) (q (q (w 0x2c46c980eb091e 0x27400281430682 0xe1429c853d00f6 0x1ee07d84d30242) (w 0x6a404384e90e3d 0x1c743e4409d80f6 0x7840a38ae90052 0x274280807b0172)) (q (w 0x216c634409d81f6 0x51c574806281d7 0x27427584ef03c2 0x6a403d80fb0172) (w 0x744574840280c7 0x13ac03d84b103c2 0x51c01581a909de 0x13ac03d80fb03c2)))))) (q (q (q (q (q (w 0x2174075409d8352 0x51c6fa8b5910d6 0x2a9c07d846700ca 0x21ac63440eb8c2a) (w 0xac014829f16b2 0x217442d80fb0a02 0x119c032807b0282 0x124c0f08aa701d6)) (q (w 0x32ac28c84bd096e 0x1ec0d4851503ce 0x18e04e80631216 0x27607d81e1028d) (w 0x1ec29e81d1091d 0x2bb404e40eb80c6 0x18e031807b01d6 0x13ec04ec4fd0849))) (q (q (w 0x251c4d4892c81d7 0x248a14fc8e11286 0x16e42cc430b80c6 0x2ad45ad4341901e) (w 0x22b41a087df076e 0x17c24789210982 0x14f400580af086e 0x134c23380650282)) (q (w 0xd06210807b01f6 0x124c30186211065 0x247c0a3855315da 0x134c09088c50682) (w 0x10f21a0c30b01f6 0xac08483858b52 0x3ec0a38ae9016a 0x33d400543f580f6)))) (q (q (q (w 0x50429c853d0e22 0xd04195887107ea 0xd0648d807b01f6 0x100e03d81411929) (w 0x116e2698b831241 0x116a234cbbf1215 0x116e233806513ca 0x37d420b84d10df1)) (q (w 0x1644ae841799fa 0x50403180fb08b6 0x1baa22dc07b0a72 0x116a235cb2f0bc6) (w 0x10842018437086a 0xe12185c3410616 0x13ea1a0c30b15d2 0xd041c2c3cb0866))) (q (q (w 0x3592185c0fb0616 0xd0603d814101f6 0x181a114c2291275 0x22b449088dd0b76) (w 0x100e5098923124e 0xebc0ec895511d1 0x259c5698935039e 0x14f457f8a6f00c6)) (q (w 0x1d9a0e7c07b0a72 0x124c57c841713ca 0x1940e88109091e 0x50403180fb08ce) (w 0x764554853d00f6 0x108403186d9039e 0xd0429c853d15fe 0x73e03d830b07ea))))) (q (q (q (q (w 0x33f45578647082d 0x50403180fb00b2 0x105e03d80af0a72 0x1a4c233806508dd) (w 0x76420b8bbf1216 0x10f430a80af00be 0xd040e783cb09d6 0xc2c210806309a6)) (q (w 0x73e1fa807b0282 0x225c2cc81b10b3d 0x23a45f382b9101e 0x6c64a189671172) (w 0x2aa42cc871112dd 0x207c40785310aa2 0x242c34981b117ce 0x10842338065177e))) (q (q (w 0x10f402f80af123e 0x2aa424987668617 0xc5c0d883cf172e 0x189a0d8c46700ca) (w 0x297c55686b50db2 0x6c41e7890b172e 0x134c2338065062e 0x35a45ea8ea68363)) (q (w 0x1cf41e784830266 0x134c3888aa90db2 0x2bc58582ad0842 0x146421e805f14be) (w 0x57418581b11b76 0x4840ef81dd03aa 0x4e4210806309a6 0x14642808605123e)))) (q (q (q (w 0xe1421e805f09f6 0x3ec03d81cf0276 0x3ec0e781391aca 0x8c5da405f80f6) (w 0x36ec18b40238922 0x119c0328023079e 0x247c30a84d30242 0x156c21682108047)) (q (w 0x5741cb8aad0fa2 0x2c0ea81df03ba 0x8c5dc8b3b028e 0x17c031807b09fa) (w 0x1c7421283030c2a 0x2d746fa402381f6 0x1ec01181410a7a 0x8e212861500be))) (q (q (w 0x12444c5853d0af9 0x247a0d8c07b0172 0x4841e7853d0a6a 0x68c24841cf89a6) (w 0x227440f81cf0347 0x8c0d8890b0d26 0x1ec07d846700ca 0x16e4300402380be)) (q (w 0x6c65fa8ea712e6 0x24d42568aa90b35 0x15444f542ad92ce 0x7545378229055a) (w 0x2cec24986870362 0x119c03283171b76 0x18c03d84d30242 0x247c1e7860500be))))))) (q (q (q (q (q (q (w 0xfe428c8501028e 0x3ec01184fb0792 0x2064541802b0a7a 0x8e0e788171066) (w 0x17c01180fb0345 0x12ac235402380f6 0x14ec2b589cc80bf 0x248468f891880c7)) (q (w 0x17e2032c8f51246 0x1ee4568927051a 0x3ee00281eb0285 0x1a020d1ca9f1245) (w 0x265c6e941b185be 0x24720e7ceaf0f2e 0x24a449189210076 0x89201dc91f119a))) (q (q (w 0xc42114ca7b0c6a 0x41452788970a22 0x2b3a156c68715be 0x6bc035430b8a6e) (w 0x1dcc3c780cd0392 0x19d43f7876f113a 0x101c28586ad0cee 0xb04007406b857a)) (q (w 0x724067801701ca 0x1dd40a782970396 0x1ac43387b713ae 0x3e15e880d0c02) (w 0x3e007885d1065 0xfc3da87730199 0x36ec12989f90bf2 0x3a01fc2bd0516)))) (q (q (q (w 0xfc1458dbb0752 0x11542ba400f80fa 0xfe02c8a330d76 0x16660580231e11) (w 0x336695806b99aa 0xaaa0a7c68f1139 0x152406241af85ae 0xc4664680c48583)) (q (w 0x1621a0c37118c9 0x159c4e6438596fe 0x39c21d4c3ed00b2 0x5fc0e443f58a6e) (w 0x48c165417f8122 0x101e30a8a6e8597 0x24fa0d7c21f035d 0x264c1db44178b92))) (q (q (w 0xad43b0445b8392 0x2840e9446b8562 0x11be2768d168143 0xb1a23ac5610f9d) (w 0x27fc36e42c7958e 0xbe1a9802f1e76 0x1f5223cc9ff038d 0x25cc4b889350d12)) (q (w 0x248a241c9431172 0x2312245cdaf0fd2 0x25c14944a78aa6 0x4844e544ad8f2e) (w 0x5ec00a87f48963 0x24c418b854f0082 0x5626d82190f22 0x18e430c83ff0e01))))) (q (q (q (q (w 0x5ee30089228083 0xb3a10cc1d50bd1 0xa0c0928bf70936 0x13262a88746859f) (w 0x180a267c2830f2d 0xdec56c44d18aa6 0x165c53444d78b96 0xa0c44e88071842)) (q (w 0x13be55b8b3089bf 0x13ee02c8577047d 0x28442fb82311a41 0x144614187e10ed2) (w 0x28dc5718da31455 0x27aa28fc2830e76 0x85229cc9611e36 0xa5a26cc5b909b2))) (q (q (w 0xa0c14a42978506 0xede14183b6852b 0x71a1dac2830769 0xa0c0e541c78506) (w 0x72614181c88397 0x1ee229dc2830bed 0xa0c3c8454f8506 0x158614187ca8ab7)) (q (w 0x1f9a2b3c2830f9d 0xa0c5c1456b8506 0x15f61418b8c8aef 0x1fa22c2c2831079) (w 0xa0c42e45898506 0x165e14188768b17 0x21fa2cdc28318ad 0xa0c448459f8506)))) (q (q (q (w 0x16a6141889c8b43 0x2c3a2dbc2830e75 0xa0c60a45c98506 0x174e14189308b9f) (w 0x22822eac283181d 0xa0c6cd45d98506 0x177e1418d988bbb 0x26f22f1c2831acd)) (q (w 0xa0c4e145e98506 0x17f614189c48bef 0x1d9a302c283139d 0xa0c2f646078506) (w 0x18861418e948bdb 0x12a2315c2831369 0xa0c44644a98506 0x18fe14189a28c73))) (q (q (w 0x225a321c283131d 0xa0c50d464d8506 0x19d61418a248cb7 0x28d22f3c2830bcd) (w 0xa0c56246778506 0x1a0e1418a448d03 0x1a72351c28315cd 0xa0c286469d8506)) (q (w 0x1aae141876a8a1b 0x1d92359c2830db9 0xa0c00946bf8506 0x1d614180748027) (w 0xa62360c28313d9 0xa0c5bc42998506 0x1b161418ae08d87 0xeca363c2830e91)))))) (q (q (q (q (q (w 0xa0c5be43b38506 0xe8e14183a28d93 0x2bc21ecc28307b1 0xa0c56f46cf8506) (w 0x18b6141862c8db3 0x2dd236ec28314b9 0xa0c59446ed8506 0x108e14184228ddf)) (q (w 0x2e9237cc2831665 0xa0c76447278506 0x49614181248e67 0x2fda39dc283178d) (w 0xa0c397473d8506 0x131e14184c68e5f 0x8da39fc2831861 0xa0c52742378506))) (q (q (w 0x1d1614189d88e83 0x36a228ec2830a39 0xa0c1d647478506 0x1d261418c12875b) (w 0x2baa06ac28301a9 0xa0c35247578506 0x1d6e14189ee8d4b 0x9ba3b2c283185d)) (q (w 0xa0c1f5426f8506 0x13e141804e87d7 0x2bca2dfc2830b7d 0xa0c32a47678506) (w 0x1d8e14187628cab 0x28223b5c2831535 0xa0c413476f8506 0x1e0e14187828eeb)))) (q (q (q (w 0xe72226c2830899 0xa0c435439d8506 0xf8614183e08f0f 0x2d820e7c283039d) (w 0xa0c23147918506 0x22e141808a88c7 0x9520afc28302bd 0xa0c18b42558506)) (q (w 0xeae14183aa862f 0x15323cbc28318cd 0xa0c1ed454d8506 0x416141810487b7) (w 0x2b8a3cdc2831355 0xa0c02b479f8506 0x4ae141812a80af 0x1902228c28308a1))) (q (q (w 0xa0c15646418506 0x53e141814e855b 0x105a0bfc28302fd 0xa0c34244178506) (w 0x116e141845a8d0b 0x11e223ac28308e9 0xa0c24544798506 0x12b614184ac8917)) (q (w 0x5204cc2830131 0x1f5c29d40158506 0x3ee00480fa8507 0x1e6a3d6c69118e9) (w 0x1a240af479b8d1e 0x91e343824682bf 0x1c8a111c223044d 0x6fc56642278d22))))) (q (q (q (q (w 0x1645f78ba68d13 0xed41aa82948e47 0x1e3c3f087b70392 0x24d23d7cbe7099e) (w 0x108e48084231c1a 0x1d4a3d8c16b1475 0xa623d9c437000a 0x89214cc07d013e)) (q (w 0x193448d47b58416 0x1402d8bbe8f73 0x16e05884371662 0x31c479689e90485) (w 0xcac2a684a91e56 0x148c2928b6d0652 0x1441cb85b3130e 0x13a4108867d0b62))) (q (q (w 0x2be416b86b514d6 0xc0c24684931316 0x96c67884250012 0x10dc598805b177e) (w 0xc0e15780b1000a 0x162c42d8b2f124d 0x1234249830313ca 0xabc05884371662)) (q (w 0x6a427485b08607 0x2c4246898b16a2 0x16cc3cb4397886e 0x123424984e90b62) (w 0x3a0c0998ab913ca 0x145df825b1b26 0x2cc402d83970606 0x1882292c0b1086e)))) (q (q (q (w 0x144241891b10e2 0xe6c08e83c102ce 0x4764f284cf0fc2 0xdcc1cdcdc50c99) (w 0x279402b89271236 0x180c2fe899480af 0x47402b892303d6 0x11642d880230616)) (q (w 0x284c29283cd0976 0x2ae45c089e50b52 0x4cc11e823b041a 0xc0c7418213044a) (w 0x10945df825b072e 0x262c004800500b6 0x12342498d93079e 0x2c421b8b3119e2))) (q (q (w 0x246c0d9892680af 0x23744d4892280b7 0x318c101411d9232 0xabc02887b91b5e) (w 0x6840c9819b074e 0x1443dc8daf120e 0xabc0d08193086e 0xe0a0d9c0b1074e)) (q (w 0x36bc2c585d310b6 0x181c08e8ef6841b 0x2a140fc89231b5e 0xabc0d982db041a) (w 0x64c0d0819b074e 0x2c4246849302d2 0x16c20cdc057086e 0x245568d1d01d6)))))))) (q (q (q (q (q (q (q (w 0x10dc05881b3891a 0x14e2106c19b00ae 0x7d454281250d0e 0x248c10681e303de) (w 0x12342498d93079e 0x83602b80b1086e 0x20844eb86871501 0x7cc26983170a6a)) (q (w 0x7e40f385b1150a 0xf3c4c5820d16a2 0x10dc0cd871d1b26 0x83602b891f0162) (w 0x110c11dc1331571 0x364c10682db1d06 0x8ec741420d886e 0x1f841db891a8477))) (q (q (w 0xc0e529852e847b 0x21c2185c91f1042 0xc2c11e832b02ce 0x134c011851502de) (w 0x11dc32b867d0232 0x84411d82af0d6a 0x109430a8d93079e 0x6bc01c848d15f2)) (q (w 0x144c580570ea6 0x66c631820d120e 0x110a08cc0b1086e 0x18208cc11905a6) (w 0x36a0d7c25b04fe 0x2c40d780611616 0x8f64c38e4081b7 0x2fcc32780df05d9)))) (q (q (q (w 0x6bc06d829b0c52 0x15c0028753091a 0x66c21b84250c2a 0x36e08c820d0162) (w 0x75c542885f0899 0x1d020d7c91f03d2 0x3740b3425b9b5e 0x3760a58201022e)) (q (w 0x1c5406e81dd061d 0x14414f825b0656 0x39dc25d823d035e 0x1c742468493079e) (w 0x364c0998119041a 0x247418863043e 0xaa400280570ea6 0x2c421b819b01b6))) (q (q (w 0x1c74106811900b6 0x10dc058848d0926 0x1834249805a80af 0x17442d885150e3a) (w 0x123206dc437120e 0x36e21b80db0352 0x16a06ec4370365 0x10dc24684930e3a)) (q (w 0x1ecc76783aa822f 0x81c09d815d123e 0x124c06d80571b06 0x1442468af9047a) (w 0x45c38e898b0bae 0x181c2114119886e 0xeaa0a5c1210d26 0xb1c48f87b317ea))))) (q (q (q (q (w 0x148c02881190296 0x15c48585b30bae 0x12cc249898b01b6 0x123457c823d0e3a) (w 0x22fa08cc437022e 0xe7443c8887022a 0x59c1958dbb0cb6 0x5bc3188249040a)) (q (w 0x360c48f87b30c52 0x16c4011851b09d2 0x8f411186150232 0x12342498af9084a) (w 0x242c21b8005022e 0x1fc206dc0db00ae 0x260208acadd0bf2 0x45656e81150bf2))) (q (q (w 0x45608a88bd117d 0x134c5428317123d 0x2a9c2d881f909d2 0x15c4838b510352) (w 0xf3c246898b01b6 0x243a08bc4370922 0x21b4030824b022a 0x167c5a9845d0f6e)) (q (w 0x1a4c57c83cd099e 0x242c59884e91c02 0x10dc4c5848d00ae 0xc0a030c4d3084a) (w 0x247c26985a9103e 0x1ecc11e816f1b76 0x2403080dd01d6 0x12441e7848d00ae)))) (q (q (q (w 0x18608b8425086e 0x16c42d98dbb0f2d 0x124c02b811700c2 0x1e5a030c437091a) (w 0x8c2d885b30d26 0x124c0308d8303ce 0x242c21b80db091a 0x124c303406180ae)) (q (w 0x16c42d9848d0f4a 0x1f9401181e30e3a 0x2a9c48584371b06 0x36e02b806118c6) (w 0xebc4748a171269 0x124c2c588890c0e 0x19f42d98b51091a 0x2a9c21b871d0b62))) (q (q (w 0x37602b806118c6 0x1c4431883471835 0x1dbc77b8ef5199e 0x162c42d86150c0e) (w 0x2a140f48923154e 0x207c48f87b30a6a 0x16a411e851909d2 0x12341e784930976)) (q (w 0x318c55384370922 0x134c06d805700c2 0x12fc24640db81ba 0x1b42030c061086e) (w 0x18406d40dd9126 0x18621284371316 0x276004809d0cf9 0xbfa06dc51509f9)))))) (q (q (q (q (q (w 0x1e0445584a30a82 0x2a9c27484cf0f6e 0x242c24284bd0352 0x2bc04f807d00ae) (w 0x10dc38e85b100c2 0x183429b80da81d7 0x16c421280eb066e 0x2bc02b84370012)) (q (w 0x150445540db80c2 0x1edc5ce87910f02 0x16a426784110f1e 0x242c38e86931106) (w 0x2d4404f807d00ae 0x18405780db1462 0x36c5a88a31167a 0x152402740db886e))) (q (q (w 0x1d7c3fe857e809f 0x3943cf8693002e 0x24640b8855b0392 0x168442985a90f1e) (w 0x39634984cf0f6e 0x27c14c807b0945 0x39203dc693015e 0x1aec1e686710882)) (q (w 0xabc03d8af91a62 0x1a4c26787b70f02 0x13a438e86151bea 0xf4002859308ce) (w 0x2bc03e80571216 0x39621b842500c2 0x72c338817111ed 0x150c24281210d76)))) (q (q (q (w 0xabc03d8bbb0a7e 0x1e3c3db88530f02 0x1a4c2d484cf0b42 0x39438e85b1070a) (w 0x15c4858437084a 0x39603080af00fa 0x3ba2075c4851591 0x19f42d98b6d0d8a)) (q (w 0x372c3b480af0b62 0x1ac43388f45047a 0x1415780eb0912 0x1f43c0807b086e) (w 0x109434984cf0f6e 0x242c030871d01ca 0x2ef4365411580ae 0x6f477486e10ede))) (q (q (w 0x2afc2d1851b0e1a 0x1ac4142811509a6 0x36c057804d0012 0x27ec2cf886d0ed2) (w 0x12242498f45047a 0x1e04157807b01d6 0x109434984cf0f6e 0x15c485807d123e)) (q (w 0x1403080e50e3a 0x2aec57a4115886e 0xd1c0928922822f 0x1a4c08b865906ee) (w 0xacc4688530822f 0x45c0de81eb150a 0x134c55f85a30a36 0x1a4c2d4881f0e3a))))) (q (q (q (q (w 0x5ea08bc91f084a 0x246c08b85b10b66 0x45435c88ad0572 0x12244fd823d0926) (w 0x1ec0758f451b96 0x284c3db8781055e 0x1434985a9099e 0x15c48584370012)) (q (w 0x2bc026809f00fa 0x39438e80db00c2 0x36ec15188f280f7 0x8441c9826081d7) (w 0x30d40de411585be 0x19f404e851b022a 0x13404f80570bae 0x133a026c0e500c2))) (q (q (w 0x1346dd80eb0f6e 0x1f461486bb055e 0xf9c38e80af013e 0x15c03d8bb5090a) (w 0x1842128615000a 0x249c255800e809b 0x18c41f08923115a 0x1edc14c82130c52)) (q (w 0x27c4858aa7099e 0x60c362400f815e 0x262449585cf0cda 0x16a4509878f1246) (w 0x1c0204ec5a110a6 0x240456e89090aa2 0x36ec2c58879013a 0x18a402686310ce2)))) (q (q (q (w 0x1ec00782230be6 0x1438e84250c2a 0x1f402b890b007a 0x247c06d8061015e) (w 0x2dcc0e4400f81ca 0x1ba2026c5a90f1e 0x133c3b4819302d2 0x242c349800f0342)) (q (w 0xdec51d400f80ae 0x262446e89191b76 0x11c429940579216 0x1ee09081ca80c3) (w 0x1b0424b831304d9 0x1dbc2cb8681141e 0x20442385b6813b 0xdfc1998758813f))) (q (q (w 0x1f5c2ef864d0d82 0x17d446340db8b16 0x40a072c92f11ee 0x19cc5db40eb80ba) (w 0x9943da87c8822b 0x4661388510822f 0x4961c0826f0c99 0x1a541eb8ca10b51)) (q (w 0x57664f88c28297 0x442708d5b0fdd 0x174c35586770b3a 0x16a4407816d0d9e) (w 0x11f4222860682df 0x5c62d48807092a 0x1620c1c6df0e51 0x151a031c9cb00c6))))))) (q (q (q (q (q (q (w 0x16c20c9c54517de 0x22aa0c7c4f5031e 0x242a0cdc2af0d76 0x1f8426741af9832) (w 0x806770890a8367 0x133a102c2dd1215 0x83634682bb0526 0x1405283f10969)) (q (w 0x174c65f86aa814b 0x96012890a847b 0x92627a813f0a85 0x1474084e50f91) (w 0x29fc38d82a884b7 0x8a4063426d85b6 0xaa42b183ef0266 0x892063c2db0556))) (q (q (w 0x4ce7408ae51ae2 0x11e02380490c59 0x242a137c2d31215 0x1cc4485425984b2) (w 0x24842ec892484ff 0xdcc2f14285923a 0x4e1b780128533 0x242a14fca150e31)) (q (w 0x269438342a399f2 0x205c24986c2858f 0x207c03042dd93d6 0x1862f485a90ab6) (w 0x1dea16fc9b90bfd 0x72217fc58f08a2 0xff41734303808e 0x159c2f4881f13ce)))) (q (q (q (w 0x36cc48542e78b52 0x724024814a8617 0x125c62a884f0122 0x275c523880512f6) (w 0x16dc2b385e9025e 0x1a5436484cf0b3e 0x191c415404987ae 0xc4e2c588328297)) (q (w 0x152a17fc55105fd 0xb9c00a86771802 0xdde347897c866f 0x112a1c1c0491239) (w 0x226404f42d385a6 0xe5e12582130f36 0x23fc113c4db044d 0x24821cec8fd0c22))) (q (q (w 0x3ab446e43a787b2 0x72a1d5c0351242 0xd446e43d993ae 0x14721f8c85907c3) (w 0x246463c83370812 0x247c2d4880f1246 0x4ae529812a866f 0x247c49082551245)) (q (w 0x24643a788dc84ab 0xab21fec9211246 0xdc43a042ad86e6 0x159c79989268813) (w 0x23745d889268847 0x249a21bc91d1232 0xab648d8919055a 0x11061dd8a0b0e59))))) (q (q (q (q (w 0x1d603a89d7099d 0x1672221c6510bb5 0x1d32225c60708da 0x16e4225444d866a) (w 0x112e2d4878f0392 0x86a228cc791246 0xad400b87550f42 0x10a41f58750802f)) (q (w 0x16a43c7817f14c6 0x107c54184508437 0x1cda228c921037e 0x10a445688dd0996) (w 0x60448d8743006a 0x114649084511232 0x114222cc5b908e5 0x116449144518d22))) (q (q (w 0x11b603e84b088b3 0x1472238c04500b1 0x11b648c8a7708da 0x247c19bc3ab066d) (w 0x107c541891d08da 0x11b62288617037e 0x124c52387770911 0x277c263878b0842)) (q (w 0x11ce26d81810292 0x16223bc4511239 0xe94247448381fa 0x1b1c1b78ba2874b) (w 0x1f843a8875d0766 0x1324456883f00fe 0x1f41d284930982 0x248c096812f08e6)))) (q (q (q (w 0x136c0c08a531492 0x247c48d84db07e2 0x247448c892b0906 0x1efa1b7c45108da) (w 0x52217bc2f71bda 0x4f45d340018002 0x108403e89df09a6 0x28cc2478387086a)) (q (w 0x5261f68059157a 0x21c45d3812119d9 0x12cc57c857509d6 0x116a0a4c0590292) (w 0x3c4c03e8871055e 0x52425e83a90ae2 0x246448d818100b2 0x20d20a4c47706de))) (q (q (w 0x1c9c2dc87190f4e 0xdbe0c08a531246 0x2c021c3c91b06e6 0x1cdc3a2865d0cce) (w 0xdcc01a88dd0b82 0xe1c48d8181037e 0xe960a48919123e 0x24641d284bd070d)) (q (w 0x52623b8149123e 0x18c411689a70e01 0x1b8435d86b7055e 0x8b42c08700870f) (w 0x225444787e1134a 0xdcc1c386710e52 0x52449043878dc2 0x153a1d2c9270293)))))) (q (q (q (q (q (w 0x247a1d9c2c90956 0x15242a883f180b2 0x294c34e892288a3 0x147403e806288b7) (w 0x24ac2f5821a88db 0x1a8c33b8d110a16 0x20cc28e80950302 0x2464491868b0b16)) (q (w 0x86e490891d074a 0xd446e867312a9 0x248448e89190852 0x50a10dc3a50436) (w 0x272c03184ef0012 0x11b2052c0ab014a 0x22e2236c30f1b5e 0x242c05286870d0a))) (q (q (w 0x152423687570d3a 0x2960df805907da 0x4b43f786a11381 0x29dc33b85b5094a) (w 0xccc6d7852b0ede 0x116c0c08923065e 0xe9449580a5123e 0x29648c821b0292)) (q (w 0xea403e86870a39 0xdc409689c08753 0xd46d788dd14ee 0x11b60c0832f0666) (w 0x36bc204c40911b9 0x247c2368473806a 0x2941d2892b0752 0x248410d81491232)))) (q (q (q (w 0x171c30040a59236 0x69c6034149892a 0x86e0a4832d0ec2 0x275c40385490ee9) (w 0xe9626785a90bd2 0x139a1d4c6fd0dfd 0xad4158809d18e6 0x1843b187af025e)) (q (w 0x2762a880970d32 0x20cc6cb81490a95 0x1842c585d3012a 0x1a8c04e446d8ab6) (w 0x154456c409d8aa2 0xe9624d83a488ef 0x177c1bc83330599 0x5a242c6e1042a))) (q (q (w 0x1e7c3b1817d02f2 0xe9424280970cfe 0x1edc2c588890fae 0x246449189bb099e) (w 0x1a6c30b891d1256 0x1dbc24d8484802f 0x162c44487d7013a 0x24ac48c89231376)) (q (w 0x1a6c00b891f123a 0xea410a40178c2e 0x17ac68886a30a16 0x222442d88330fae) (w 0x248c48e89270b16 0x362400b892b1232 0x1fbc2ac8c06802f 0x246a04ec1490bd6))))) (q (q (q (q (w 0x10143804017802e 0x154437083a98672 0x1a6c30b876f0776 0x247c2c588791066) (w 0x5c495892308e2 0x140c0db822c890b 0x1dbc2c587d7161a 0x2ac106890a8913)) (q (w 0xcbc456848900fa 0x162c493845b0766 0x247c48c892b1246 0x18540528485047e) (w 0x10041ea4485802e 0x13244f589db106e 0x1b8434d83870926 0xb5c37343d58aa2))) (q (q (w 0x7a41c384b90072 0x4341ea812102ce 0x11400786170016 0x135c46e837308ee) (w 0x248c6dd8bb90aa2 0x11c448f832b061e 0x24ac05284851232 0xa62086c615002e)) (q (w 0x247c08689230aa2 0x5c495891908e2 0x5e48d84851b5e 0x5e00b84250149) (w 0x15ac41f865f0231 0x4361b983bb0882 0x72c34481f11a29 0x4662d4878f037e)))) (q (q (q (w 0x237423081f704e9 0x1d043c78919061e 0x1446c480170b52 0x2942128017003a) (w 0xc1c07389c0803b 0x5ac1a0885105af 0x1d0432688dd0462 0x1da42d4878f00a2)) (q (w 0x7448d4341899e 0x32f45a8864a803b 0x7600e8017014a 0x246401a8daf0681) (w 0x294212801d002e 0x3544b340179236 0x2961b887b0803b 0x3562dd83710c39))) (q (q (w 0xf7a048c0910391 0x190c281855d1936 0x124c25d85e90ede 0x60422543d588ce) (w 0x1c0a220c5a9101e 0x22242ac855d0dfe 0x162c315885b10f2 0x24dc79a86330dc2)) (q (w 0x12ba225c93b1272 0x1b1430386790caa 0x1f4c43a809d01b6 0x1ef43df87c10f76) (w 0x10436680ef05ea 0x21e4422886d0bbe 0x167c34d87e11426 0x1b840a786050b16))))))))) (q (q (q (q (q (q (q (q (w 0x1dc4795844b099e 0x19aa06dc93b126e 0x147a225c24f0cf6 0x5f40bc82f11486) (w 0x242c57b8afb13fa 0x24940208a2e88e3 0xcbc19983791126 0x222442285c70b86)) (q (w 0x167c0ad874110f2 0x330c37083730b16 0x36e00b80db1256 0x326c23bc507145d) (w 0x177c02083790462 0x211442987410952 0x18143eb88791112 0x167c20f83731376))) (q (q (w 0x25c412186e11402 0x36c5de893512ee 0x19aa06dc017037e 0x722121c24f04e2) (w 0x48c0d6875d00fe 0x1d641668083024e 0x12c29d40838412 0xcb4041404b8ce2)) (q (w 0x7b41a040838462 0xa2c04188d9024f 0x1f5c429824308e2 0x184420f87410f1e) (w 0xdcc4dd814f1402 0x6fc4be893b06ee 0x20e34d80db002e 0x1ef4394867b0f31)))) (q (q (q (w 0xccc0f682f500a2 0x326c3624051984a 0xdfc282863b0cf2 0x1443a085850e06) (w 0x214c2ef86cd01de 0x1f5c43c888910da 0x162c2cf841f0c0a 0x1b8449b8f2b0ee2)) (q (w 0xcd409388c480a3 0x20c02883730e82 0x330c0df801701b6 0x10423b4051802e) (w 0x19cc4bc86110c0a 0xcbc394844f04e2 0x21e444488450462 0x167c4dd87410952))) (q (q (w 0x24641b986e10b16 0x279400b80511256 0x14648d801700a2 0x20b407382f11381) (w 0x109463c40838ba6 0x39c021813081b7 0x8544168a3b066a 0x724008891906e6)) (q (w 0x1f5c3c78c790ba6 0x24ac294858b0b52 0x28ec0968f468087 0xccc63c85d3105a) (w 0x24641b989bb042a 0x247c2c587d70bbe 0x10e028892b0086 0x12f42d58815120d))))) (q (q (q (q (w 0x16242a4823c824f 0x1094021414f8b72 0x5c661404380a2 0x25ba00bc91b0086) (w 0x2b0a021c97d1452 0x24542098ecf06be 0x1463238a410aaa 0x72a069cc1d01a5)) (q (w 0x5f46cb82cb012a 0x8543188712812b 0x6b61b985f70db2 0x20fc4eb811b0395) (w 0x1aea08dc83314fa 0x152405942098042 0x2ea422f882f1442 0x60448e84290b72))) (q (q (w 0x248c00b89211232 0x335437b85428167 0x16c20aecc9f02ba 0x275c03d42438b66) (w 0x11fc2a488090a86 0x6da03dc4990bde 0x27a0dbc5c30dca 0x15a45ed424f8c62)) (q (w 0x15cc64e427189d2 0xcbe4ff81c885eb 0x3972024c54b0091 0xdcc19586df0096) (w 0x1147678bf506be 0x12c30a85f28097 0xb32199c919002e 0x8ac6698e55060a)))) (q (q (q (w 0x224c56589bb0896 0x24940228641115a 0xa2c2cf88450d36 0x3d840138c58866b) (w 0x2b2c2a280730ca6 0x22b4262804511ba 0x19fc157816b0242 0xcd448584ad0ec6)) (q (w 0x9c41e68919074a 0x1d7a013c91d05ea 0x33440978d970122 0xf5c0a4846d0a96) (w 0x162c41989250706 0x24742d4881f0f1e 0x214c013891f1232 0x5c0df8333083e))) (q (q (w 0x69c19d40278166 0x3a340d640918f2a 0x1f5c48c8045124e 0x9e00b80270b16) (w 0x9d20a4c4250165 0x1e3c376427183f6 0xcce48e89190b52 0xcd645681f51189)) (q (w 0x248448e84411231 0x22b219dc3331246 0x3a3424d86471916 0x37c21a0c91d0926) (w 0xdde2a1854509d2 0x22b423181ef11b9 0xde6495891d074a 0x294c1dd869b0671)))))) (q (q (q (q (q (w 0x185c1bc891f0256 0x20cc2f588791232 0x247419989230b16 0x22c456412b9256) (w 0xe54741885b05b2 0x35bc3188e3f0c46 0xf746b7408b8c2e 0x242c1fb8a7d10b6)) (q (w 0xf3c27a800b0116 0xddc2a285430796 0xd0448e86171952 0x17a440384dc8117) (w 0x22c48f85a90c0e 0x11448e833b0242 0xccc491812b0682 0x5ac2e585ec8673))) (q (q (w 0xe0e22b81bc86f3 0x2c078818f150e 0x28741c985d701f6 0x96c643837911ba) (w 0xd0448c81bf0c2a 0x50a07dc045165a 0x1fcc0a683e3001a 0x14fc1e2856509ea)) (q (w 0x11f41e783ff088a 0x180c402850b07ee 0x19c08d878d0c02 0x22c07d890b1d26) (w 0xcec30b81bf0a52 0xd0437d8045123a 0xce419989230256 0x1d42a98334801b)))) (q (q (q (w 0xce4006891f00c2 0x109448e83331246 0x98c2f4400d8676 0xcdc49040618ab6) (w 0x19e48f85a9101e 0x213c0fa807f1159 0x149c36f8701080a 0xf3429784f10222)) (q (w 0x2c21983cf07ce 0x1f4558848d091e 0x1d6249800f008a 0x1184045c1eb11b9) (w 0xeec2d9844900ea 0x7e44918a530ede 0x6fc097840f00ce 0x21e441984670c2e))) (q (q (w 0x207c3c789191362 0x11402c891f0b52 0x18203ac92b001a 0x294c030c6f9079e) (w 0x214446e80351246 0x16a43c7891900ea 0x340228059123e 0x23740b5805680eb)) (q (w 0x188c78f40fb9232 0x3ec0fa87c9023a 0x248c00786171c7e 0x7ac46e846100fa) (w 0x337c03381f91d9e 0x185c0df840f068e 0x16a43c7891908ce 0x11403a800d00b2))))) (q (q (q (q (w 0x23142a9806080cf 0x237401a892303d6 0x16a43c7806710a2 0x24640228059123e) (w 0x1c9c4904061801a 0x2b446e40679232 0x19c49182fb00eb 0x203c3b484251242)) (q (w 0x162c2d484cf1112 0x247c48c8061001a 0x161c6c9800a80cf 0x277c00084211216) (w 0x248403e84d309ee 0xfb421289cb174e 0x3430b812100ce 0x174a000c91900c2))) (q (q (w 0x6030800101b6 0x248a033c0610849 0x19c49081f90e4e 0x24640df891f150a) (w 0x131c683842680cf 0x1f427b8923124e 0x15242b78c791a56 0x109403589cb174e)) (q (w 0x34090806700b2 0x2482000c00100c2 0x2464000842514ee 0x1f41ec400180c2) (w 0x22c542400d907e 0x1860df81cb08c2 0x1af4318887d0e01 0x269441986030926)))) (q (q (q (w 0xb6c030878b1322 0x24ac0008daf1b76 0x20da030c5fb14a6 0x1324318832b058e) (w 0x9e424986b914ea 0xaa436a826504f6 0x19e6d78dbb05b6 0x24ac529806100fa)) (q (w 0x17ec48f800f0002 0x36bc65e82fc80c3 0x4030892301fa 0x42418919084a) (w 0x1846c4800080c3 0x22e7b1895880c3 0xb7a056cdaf0001 0x3ee2fd86b31552))) (q (q (w 0x145457c803f0b21 0xfe02c8aa1174e 0x71a088cdbb0001 0x23744eb81eb081e) (w 0xdbc38c837b107e 0x3f4529892118f2 0x17ec0308001037e 0x31a08ec919123e)) (q (w 0x124c0f58603001a 0xfc0908f1301f6 0x1642a48dbb05b6 0x18400080ad023a) (w 0x3634000400d8bf6 0x248463c8458818f 0x1842fd8001123a 0x3c445af400d801a))))))) (q (q (q (q (q (q (w 0x37ec0ab86bb0c46 0x2b416d8923097a 0x362400680610222 0x9b42f9400d8002) (w 0x18600680ad0c2a 0x3642e240c7818e 0x6ec39a8cd506ee 0x185464f86351b66)) (q (w 0xb6c05d83471896 0x2b40df80c70e96 0x18638f8061001a 0x34342498a8500c9) (w 0xb6c05d8425068e 0x6fc0668dbb0e96 0x3405680610002 0x2a145f2817480cb))) (q (q (w 0x1034249879d020e 0x2ec21283471896 0x1946dd874b05b6 0x40068061015a) (w 0x11140764001837e 0x224c2bd8926801b 0x18648584250002 0x19cc23d83a304ed)) (q (w 0x242c00089e50b72 0x18463c89211246 0x134c1214061924e 0xd5421086d1164a) (w 0x224c0af8b9506ae 0x249c2128169124a 0x167c436858b1112 0x44f285a110a6)))) (q (q (q (w 0x12446e18bbe80cb 0x9d40f78436815b 0x2e541258421015a 0x184491889302be) (w 0x16844298927124a 0x109403e800113ca 0x16a43c780650392 0x247a030c00113ca)) (q (w 0x1c9c2dc8549047a 0x248463c89230916 0x18600089e500c2 0x1b44366850909c5) (w 0x2b6223843080cb 0x5c43b28095034d 0x1e3c456891d04ea 0x2b431640958b52))) (q (q (w 0x204c03283570f36 0x21b409482cb0ffa 0x5e40be81810b3e 0xb469e862c80cb) (w 0xaa415581170496 0x3c032855b00fa 0x7ac462809508ce 0xb6c0b58c7911ba)) (q (w 0x444989251986 0x100429683de80cb 0x2042f48503088e 0x2be43cd862d0bfa) (w 0x1b5412582130926 0x4413a82a90556 0x174c0e485d500fa 0x167c3c7884500ca))))) (q (q (q (q (w 0x249444988ad0b52 0x18416d80011986 0x196661814e8023 0x19454281eb07f9) (w 0x10944908cc3037e 0x330c06d85d30002 0x33a2008c0010022 0x118403e8287072e)) (q (w 0x16a43c781ef11ba 0xb6c0008cc3124a 0x130405586d480cb 0x7bc21283fc812b) (w 0x44032809517f2 0x46030800105b6 0x2047498a3d16e5 0x36ec48581bf0f3e))) (q (q (w 0x124232813080cb 0x1ff4218867f180e 0x6040be81791b2e 0x1e6c22389b11066) (w 0x1260008251124a 0x1d8c0268a8d1239 0x1edc03282170092 0x133c3168671108a)) (q (w 0x36ec449879b0b3e 0x4492890b04a2 0x722026c0db0093 0x1e3c073830905ee) (w 0x16a42f28afb0ba6 0x242c6dd8049009a 0x246449180610022 0x12653a890a8023)))) (q (q (q (w 0x24aa026c0350021 0x1141098133048e 0x2a1403e84250f92 0x249c46e885108c2) (w 0x6fc00781f9124a 0x167c42285a90f1e 0x2464008800113ca 0x9c42304061809a)) (q (w 0x2464026806111ba 0x44f285a90f1e 0x17e445640618022 0x1edc0fd89271312) (w 0x400889e5099e 0x10ea030c0611216 0x55c6fd86d50542 0x4425e800105b6))) (q (q (w 0x23745b9846080cb 0x1e3c0fd81f31232 0x1840328dbb0b52 0x2fe419940618022) (w 0x186008800100c2 0x222448c80751241 0x133c2c5880f0ed2 0x13400089e50b52)) (q (w 0x9d428e407580c2 0x222040c9191242 0x2374456898906f6 0x1d4032890b1232) (w 0x13600881fb009a 0x7ec0268bf90101 0x6008800100c2 0x1072008c2bd00bd)))))) (q (q (q (q (q (w 0x1644ca404d85b6 0x172c50b405f8a92 0x1a0c5e9872a80c3 0x162c44485cb06f6) (w 0x242c05c842a80cb 0x1cf416782a680eb 0x22616d8a5e8103 0x242c16d80b90da9)) (q (w 0x2b616c890a8157 0x2fa05dc2211215 0xa2c17440bf8516 0x33612f890a818f) (w 0x242a07dc28b1225 0x29c485410785aa 0x446150890a814f 0x242a058c0b11215))) (q (q (w 0xa7448540b98172 0x4a610f890a823b 0xbaa095c29b1215 0x2a7448541318516) (w 0x5361458ac28267 0x242a0a7cb091215 0x373c48541579bc2 0x5d61458bb482e3)) (q (w 0x242a0bcc28b1be9 0x2184485417d987e 0x69e4c1890a831f 0x242a0ddc7791215) (w 0x29cc48541bf9b6a 0x87e724890a838f 0x242a110c5211215 0x349c485423d8c6e)))) (q (q (q (w 0x94674f890a8487 0x242a12dcd931215 0xa2c2f9425f94da 0x9b6663890a84c7) (w 0x242a138c7351215 0x2d8c48542798876 0xa1e57e890a84f7 0x242a14dc28b1bb1)) (q (w 0x2c6c485429d9742 0x5560aa890a8543 0x88a153c99b1215 0x309c48542238516) (w 0xaae216890a8553 0x242a15ece3b1215 0x33c448542c79266 0xb3e728890a8597))) (q (q (w 0x242a16ac6611215 0x1fac48542d99006 0xb7e5f9890a85b7 0x242a174c35f1215) (w 0xb4c48542eb9772 0xbde53f890a85a7 0x242a11ac2351215 0x198c4854087810e)) (q (w 0x15e145805685f7 0x242a11dc23b1215 0xa2c798414b8296 0xbf6307890a8517) (w 0x242a08bc1171215 0x2244854095812a 0x12e025890a8113 0x2a026c04d1215))))) (q (q (q (q (w 0x154c48f82490ada 0x237400786830a92 0x23d40ef88c503b2 0x249a124c9230002) (w 0x41402b84930156 0x248c2e5837b0dde 0x2374124892102ee 0x246400088f503b2)) (q (w 0x15242a983f080af 0x158c6c580668157 0x8a4311892b0922 0x13448f80210d72) (w 0x283403a808916d2 0x330c34980590156 0x119c02b80fd1b5e 0x77c46281d91246))) (q (q (w 0x2372026c00111ea 0x126c6c481d90dde 0x78c456804d123a 0x1734491800111ea) (w 0x92c5ad40018002 0x31841ed8940809b 0x16e4160858880af 0x19e2c588890fae)) (q (w 0x166403e83cf1a79 0x205c51081cb0a6a 0x1d641f883313ae 0x284c3eb88890621) (w 0x252044c7cd0f8e 0x1a40424095840a 0x110c0d5406995da 0x154417340ab83fa)))) (q (q (q (w 0x72e57482fa81fb 0x15a0fec4c11681 0xe7a02bc94314ca 0x448d42298b72) (w 0x24f41d889408493 0x72a160c945128e 0x42403541cb83aa 0xbac005406b87da)) (q (w 0x42605c800f1b62 0x133c4eb807f0605 0x1c9417086ba80ff 0xa1c125879b0ce2) (w 0x14ec36082af14f6 0xb862c588330fae 0xbee3d58209050d 0xc0e000801711e9))) (q (q (w 0x279449085b90d49 0x246c48c89271246 0xf5411043118002 0x1864456801b079e) (w 0x224c1d982470c66 0x249c491892b124a 0x21142c580011236 0x27942d088530b3e)) (q (w 0x109418842218606 0x42449042218442 0x294c22d82e7061e 0x24ac47a8daf123e) (w 0x8fc48d89271246 0x400b84670c2a 0x2482173c2210c2e 0x24ac22884250916)))))))) (q (q (q (q (q (q (w 0x88611082e71246 0xab208bc11708d1 0x92c69042e78df6 0x6b40db86d8861f) (w 0x1f5c1b989bb0d4a 0x248c4938daf0b16 0x448d8919008a 0x12ac02d41ad8442)) (q (w 0x16e4938001115a 0x8840d6800105cd 0x6de1ba8624835b 0x246c3dc82c50105) (w 0x1bec15689190002 0x249c47a801702d6 0x6b401a88dd06e2 0x36bc48c80011236))) (q (q (w 0x246c0c384728107 0x6b404189190002 0x22b425f82d48443 0xcac15782c90e2a) (w 0x249c02284730c9a 0x6b401a88dd06e2 0x36bc48c80011236 0x88611080830172)) (q (w 0x1704580804d1785 0x1094490867302ee 0x23741b880830442 0x246c48c8927006a) (w 0x1fea026c1ad0002 0xd6433c843105e2 0x20e225879b0cde 0x29ec041824b050d)))) (q (q (q (w 0x1d0c11882af0302 0x1da4429822d06e6 0x168403f87d70c82 0x246c4498a01099e) (w 0x5c66189251232 0x36c3a1407f8002 0x119c04a88ad00fe 0x2464000891b009a)) (q (w 0x75446e407f9986 0x246c320846310e2 0x23d466189190002 0x2372041c92b00fe) (w 0x248c01a81870e9a 0x23d4000891b0106 0x246450087d700fe 0x84c1274083924a))) (q (q (w 0x3c195876d0e2a 0x114041871f0c82 0x330c49280011236 0x20e03f88f50172) (w 0x26ec13282af0475 0x2464000891b02e2 0x330c03340db9986 0x448d89191242)) (q (w 0x2e42b1802101b6 0x23d40418425058e 0x45a033c04d00fe 0x12f401a8c5b00d2) (w 0x109416380671246 0x1fc47a80b90106 0xb7429a4067809a 0x55c0e383cf0242))))) (q (q (q (q (w 0x7540e58185118a 0x248426d85af11ba 0x424438829880d3 0x247c4918a5300d2) (w 0xbac495804500b2 0x2464025801711ea 0x19c000804d1236 0x169c38f40698c2a)) (q (w 0x2e40348907163a 0x114025801711ea 0x2464000891b009a 0x8a4019406980ce) (w 0x246448d804d0067 0x23d400b806900ce 0x160c16c407f8002 0xd46fd80d31a52))) (q (q (w 0x52c03f8923097a 0x447a80171c7e 0x19c30b804d0d36 0x18c48f401780d2) (w 0xa7c2c48871021a 0x246c49184510b72 0x18e49589190002 0x241c46e84210e6d)) (q (w 0x18a03fc4bd006a 0x248403f89230452 0x1a400b80b9084a 0x448d891900ce) (w 0x33547484017809a 0x1184460404d85ea 0x19e24988d680c7 0x754456887105c5)))) (q (q (q (w 0x1a6000891b03ae 0x11341d081dd1189 0x246c03488dd06e2 0x1f5c49589190002) (w 0xc0c00b86970b16 0xdb40094069924a 0x133c2bc87570f6e 0x124c1c340138576)) (q (w 0x185c00985e9124e 0x114448c80011236 0x5c349892b00d2 0x114421283fa8027) (w 0x4c00b86931256 0x5c491898900d2 0x1a4c0c387408027 0x246401a88dd06e2))) (q (q (w 0xc0c00b80011236 0x12dc24740138026 0x281c48d4069938e 0x5c49380011232) (w 0x26ec15787f680ff 0x1e6c3388749115a 0xd72041c9250d26 0x248463c85b90112)) (q (w 0x246c041842506e6 0x262400989190002 0x18541314083802e 0x20c019c03301b7) (w 0x2464000891b002e 0xcb456d40838026 0xad4049808f0246 0xcbc23c80370562)))))) (q (q (q (q (w 0x7dc46289890ece 0xdc40b5872f115a 0x20c491803511ba 0x246c48c88f500fe) (w 0x36aa01bc0170002 0x20e25d848f00de 0x2372084cd290919 0x1fdc33881d700c2)) (q (w 0x222415782b9115a 0x249434b858b1376 0x246c48c89230066 0x1fc01b80170002) (w 0x79472d40338026 0x237434b83710c9a 0x448d8919124a 0xcc01b8035002e))) (q (q (w 0x18406d801680c3 0x2122086c07f0026 0x31c64782390da6 0x104c08681e5029a) (w 0x18403f84bd0e42 0x4c00b80010066 0x3aac0134013806e 0x448d88f51246)) (q (w 0x52447a40178026 0x5c00980011236 0x16c0eb8436802f 0x5e49180170026) (w 0xce4a7808b12ad 0xf5c0218f2714a1 0xb5a01bc5570066 0x174c4168741058a)))) (q (q (q (w 0x23740b5837113c2 0x249c01a8eab11ea 0x4c000891b1232 0x70c48d4043802e) (w 0x10c00b80130002 0x17d404b8062802f 0x248c01384248087 0x9e00980010166)) (q (w 0x9c02dc01317f1 0x175416640618492 0x275c1348231060e 0x2943a0864d105a) (w 0x23740b58371099e 0x1a6c0098919123a 0x9240f68063802e 0x246a03fc05b00c2))) (q (w 0x4c7578001004e 0x1cbc0fb88ac8117 0x246446e837102d6 0x1fc045824903da) (w 0x18401a806280ff 0x19445b640638492 0x117 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1581242),(1,50033080901658),(6,28110587803365920380895238),(7,14698537099),(8,508960090314104849),(9,1695930),(10,2332749482059772360813155394510870),(11,1966266),(14,8265123242996786757658),(15,14563917939),(16,1941675),(17,14161666199),(18,8892339555959957053486),(19,1008908578494881823),(23,539789615453954977121853235222),(24,69823362131476081516896302),(25,56829527426905171310089983228375580694),(26,1843357),(27,56829527426905171605481103130450649110),(29,74961665939354411047518323),(31,614091105789585084339478462614),(32,931039112868096019909816631369),(33,708148856186404542790066626591),(34,1777779),(35,60479716417547),(36,1085473625686343726),(37,75264524642048934333079598),(38,75264524570040276549542003),(39,123159865835612),(40,616566985868164851538708660368),(42,12765664862997775097882),(43,8855446081557709193280),(44,127008090284239),(45,15436562543),(46,981904030141407347),(47,74961665925839760250421337),(48,126458871103519),(49,1035930176258949151),(50,9187307271518442446877),(51,932323193627697223),(52,614090803558139193378997846158),(53,1121523315238363278),(54,72845455256518530608226440),(55,936862535705043083),(56,66497856833785376934101137),(58,874048233041254316101479948310),(59,856720401538786439463030382670),(61,4361238033757822125566206207582222),(63,126456320696351),(64,4543789651820224096652556570992727),(65,8523350638984000815243),(66,932332544376094855),(67,118210050646062),(68,95212095210100502362071099),(69,9187564037728085024883),(72,8275520253219045012641243352891432),(74,132505043869742),(76,4280162599537010729010),(78,1837662170134618191),(79,517974437267300390),(80,716157013214765191),(81,8855446081557708406826),(83,87420906364974),(85,41377109986659805396516221345856684176),(86,106114751537198),(88,113809051181102),(91,113809051148334),(92,113810124955694),(93,127004801294382),(95,7600707155339020124207),(96,981902925864427635),(97,117658348617879),(98,114859759901112006355722299),(99,7084346956007787855919),(100,126458401448087),(102,102815813951534),(104,968387730009702535),(105,9187564043225643221106),(106,29319808766378283138105373),(109,1121528813869490223),(110,1666458313682468914),(112,869298094323687600),(114,708163969013848118374596821039),(117,4422102624257213091369524367876211),(118,28110587807869520008265734),(125,131956831281199),(126,299616250183119063824875577422),(130,7584055356),(131,106114751733806),(132,1085495067505451150),(133,14020534422193027555388),(136,94019452526638),(138,508963939007823951),(140,68009678249611266397298710),(141,874050957662333055694100750350),(142,97318255845422),(143,7600761199081552486428),(146,495449289687015450),(147,9150670554529072275598),(148,127004935774254),(149,97318256042030),(152,8855234387083904811055),(153,932347939015188526),(155,64987511238522682488291475),(158,118207768879242),(162,13577312604388663763017),(167,103915459821614),(169,8486475169637500330190),(170,932347937874427950),(171,8043712770122552786990),(172,6936818043812565958807),(173,36574064763938494388600863),(174,616566985868115293249096302707),(175,63229502742570),(176,73752481730198266766049433),(183,2332749480548430618852482160517149),(186,1040455772025176111),(188,8523413693780991197231),(189,193529079627856),(190,58337570675911231357968430),(191,1288079526508879883),(193,208923651833916),(194,87421711769734),(195,136354542641209),(199,87420973473838),(201,8043748798918967836787),(203,995415378779332723),(205,8707800057076181770287),(209,106394622720074104435835024),(211,1121502422705184814),(212,123709286916303),(213,9187523502581048737944),(215,1085460979356147758),(216,1085481873164476589),(217,2629742),(218,8523413690482456576143),(219,69521278372141444151459974),(221,869297544769151022),(223,113809252540462),(226,708166385832460672309781717020),(227,932332544376094766),(228,157232243359758),(231,8486430094597690875946),(254,1085481322938622097),(256,1085460978416574510),(258,132503030603822),(260,132505111232683),(262,508942495175139342),(266,175926223003704),(268,871584748658498535369206407255),(269,871539107022911697247392825369),(270,1121528813870080169),(271,96767157788718),(273,132502359425071),(275,517967839324987471),(277,13208364209366475677737),(279,8302016736649281101962),(282,1040424983082360878),(283,927820695457751066),(286,8080516174183534911534),(287,74962256293718162583183475),(288,1013415479879073936),(289,1085473625216540718),(290,1121515067826962569),(291,13208413755560453529638),(292,1523776),(296,932338592495231022),(298,67707889642691461030723610),(300,102815948431406),(301,932356186828791854),(303,842260551560159278),(304,66498779238556251163148428),(305,1121528813870399535),(310,1121523315976249390),(311,132503030833198),(312,1040455773166034990),(313,569518312461471699435135221875),(314,113259361591311),(315,12953296912),(316,1049465168827072558),(317,8892199941622327353390),(319,1121523314097201198),(320,1121528813870252205),(321,226503757889592),(322,8486484171882576412759),(323,1035924682728341550),(324,827013467521006111746291261454),(325,8855446040868395819055),(329,130870278549740191475818510),(330,11142328842871013457934),(331,11142328842871013425166),(333,97318255804463),(334,1085494515199189038),(336,1040445324785672238),(337,9150666051479267237934),(338,96768433111086),(339,716157013416009774),(340,1040455770146414638),(341,8892371099300633321518),(345,1121530462130905240),(347,69521167673662054769836182),(350,1040455770548789294),(352,896341132478276368665192325184),(357,1035941726299185198),(359,968361341394935854),(360,842268247806033966),(361,1085493966584258606),(365,842267148361449518),(367,74962256293718159294316590),(368,41377109999007165344039633389552599086),(370,1121528812259319953),(372,9187564043225642967086),(373,1040455772629164078),(378,1121528812796452979),(379,9187564043226314006574),(381,9187564042675350274094),(382,1040437628204556334),(383,299616250183096542527935225887),(384,98968060182643),(385,16644522142),(389,1085462629361762350),(391,777478030456135235256707285032),(393,2891886),(395,495443793270063126),(408,136355885195379),(417,1080987069696835665),(420,136901614207129),(422,136352328261784),(424,136351858401432),(429,131951999426590),(446,224854490456104),(449,66498484158208914511577236),(450,1040453024387555530),(460,569519219266552935536223912070),(461,648580476130828348),(462,65894353087092807665573918),(464,1441231049958326319),(467,981847946524483615),(468,511825888371419580332691601131236343087185),(469,12766160328777653739551),(470,495431696293109785),(471,131956428611680),(472,13355960685452182904911),(474,175926223011888),(475,175926222979120),(476,968382784086392978),(477,1585333595798208599),(481,9150666051479267647654),(488,87420772081710),(493,60479649833040),(496,1843228),(500,72846488427326089177825432),(501,495445991756128275),(506,65894464010804413272228039),(513,15828387402313297526928),(515,1859771),(516,702622019371884600),(517,594279228978066643760893263987),(521,1121528813870252208),(522,136903225057395),(523,65894353303307921782210586),(524,8892123369431062618246),(525,12987516754064487088144),(527,228711304773742),(529,72543592605872713838035025),(530,1794162),(535,1558295504352436235),(540,1085497268072366281),(543,1585320401255915597),(560,1288061931101593614),(564,1035921382314131502),(565,1842007985212497967),(567,64987621918987124745617555),(570,544996034561671193),(576,12322920480632667160590),(579,75263749811297729922900116),(581,131956428464216),(590,113255804805146),(595,83569393999959),(596,544998784213155900),(598,4058639516324013137951),(609,50033080918045),(615,3539054),(616,1585320400987488281),(618,2454453841690544221455374980022290),(620,3579078221850571399224),(623,33249039117623600569524238),(633,120410953375858),(636,981902380739747955),(637,72544072590571531473723507),(639,981901281160478835),(640,981902380672106611),(646,1441288230401482800),(647,3579078221850571399216),(649,8523413693231168536710),(664,1540279456911474710),(672,123709421002775),(677,1837521980254511180),(683,846825948315481241548315213846),(685,60475220082702),(688,60477501997085),(689,981898531509198990),(691,60479649841240),(693,3579082729848245289008),(699,495449291432280138),(702,175926222979101),(706,544998784213123128),(708,60479649833048),(709,3383406),(716,1558296054712647754),(717,4464630029827000631325),(719,3440750),(720,3407982),(722,121510196109427),(724,3506286),(725,132505044328590),(726,1441214007527989277),(731,3473518),(735,522479686564667469),(740,50583642456143),(743,15090724729618677481482),(749,123709890822301),(750,1711543786435780661),(751,175929981149237),(752,123160135155868),(755,522478036424810556),(756,60479649808464),(757,1585333595798102089),(760,1558296054712623130),(762,10551929466763308425241),(766,63228831383590),(767,193520556802136),(768,193520556802128),(770,522480786076352594),(771,60479649841232),(777,569514684244995685410338291758),(778,1859699),(786,981898531508961418),(796,62127708962833),(798,13355960679953819361322),(799,544996034561638480),(800,102261963890744),(801,544996034561671248),(802,297139463225581012236298698758),(806,60477502095408),(826,53332488683567),(832,544996035031400504),(847,8043645193034236928064),(851,508957339790311471),(852,1121523313761656947),(853,495446542653210650),(854,13577312605488510795824),(855,13577312605488242360368),(863,4243246583495850123290),(864,60477502062640),(866,544998784213287004),(867,1441218405574451217),(871,495445988870430734),(875,8892371099301170503857),(876,7785553980),(877,33249039122127203351011342),(878,59379735453738),(883,132506654736553),(885,1585329197751689233),(889,136355885252723),(890,136355884990579),(891,134704335847539),(898,1711429986982305821),(901,8043712753078981705863),(908,193520556793944),(909,75264524642109966758838415),(913,69823509831548701609443443),(916,208914994790460),(917,208914994659388),(918,208914457788476),(921,409870998880624654),(924,109416641823901944197537822),(925,72541378843458179537485838),(926,7600761199082425032792),(927,8855139796093399326751),(928,60477502095416),(931,1288079523287638030),(932,495431696293027857),(941,1288055334031802385),(943,224851335921670),(945,43433863667738),(949,4464630040274576040023),(951,544996034561630288),(953,3514641),(958,8043492070650799120522),(959,5608458752491461664792),(961,66528171925564),(962,3547421),(963,1116976277854101552),(967,3514655),(969,59485184133954048623355368225202864200),(977,17531343052985563827470346),(980,3350827),(981,1121528812326428718),(982,1504252308690165774),(983,475402222943967896215258128398),(987,3547439),(993,716152614698401838),(1006,132503030800430),(1008,3547457),(1015,224306009833544),(1023,9187577554024525258919),(1026,3481935),(1027,3514703),(1031,3514715),(1039,3514711),(1042,93469629595694),(1048,9150670554527931400392),(1052,75264118755188602257924300),(1056,968383331963191431),(1057,127008760782983),(1058,3449191),(1059,3481959),(1065,3416427),(1066,119857237205085),(1067,136353804386393),(1074,569518312498405754068088193139),(1076,3383667),(1078,3449203),(1079,1008926177123631179),(1080,136352327991353),(1086,16643956851),(1091,495431696897138705),(1097,15435980899),(1101,14630494237),(1103,132504104632497),(1107,1666458313749848114),(1111,119854485659731),(1117,8855148803294063091727),(1126,1117015867252736089),(1158,131951999442974),(1163,12618554794363924963398),(1188,12766128796983192379418),(1204,6774919088359793276237139554197518),(1206,12322888955985366491143),(1210,7932816108707785031814),(1215,111834788980404120722473010),(1218,131956832059503),(1220,12482633771),(1222,132503232192558),(1224,3383583),(1228,6774859662702258768415709498835023),(1232,136349643186265),(1238,9150593952648576835612),(1240,27716862011),(1241,569518312498392242719450267763),(1245,60477502087216),(1247,495431697098489898),(1251,9150666051479267770566),(1252,529901811987425069342819254419),(1254,977397681265098894),(1256,74962293196215708481609896),(1259,3547423),(1262,8892375602350840225838),(1266,16108011631),(1273,1013423728900579470),(1277,1085481323408703627),(1281,117657944973335),(1286,87420771614766),(1289,3514721),(1295,102814874558598),(1296,3383643),(1297,35063091929836598472204317),(1300,103367400792108542871592982),(1307,3481903),(1308,932332543839166598),(1309,495428948319354906),(1311,9187564034978500583605),(1313,31131758528153741401669642),(1320,846820508149126327687409426454),(1321,136354475982937),(1323,3416445),(1328,66497856869814173953056908),(1331,102815008776326),(1335,1532018),(1341,136905372336297),(1345,3416411),(1346,117658348617751),(1349,118761685672083),(1351,72543592668925858406916175),(1354,113260301770782),(1356,1121502422705283248),(1359,106394622693045905977901153),(1364,123159933321309),(1365,8892371093803075444872),(1372,132506721845420),(1376,968388282986643591),(1381,1121523865061326963),(1385,118208171532426),(1388,4464630033127347781692),(1390,1116979576859156510),(1396,117657945956491),(1399,916150590515426508145647042576),(1404,132505379938511),(1407,8043753311868605218931),(1409,9187564043226247241842),(1410,1585329197751689295),(1411,3481963),(1417,134702188085363),(1419,75264118786712700137881800),(1420,708163969013848120577982390350),(1422,1085491220020134095),(1423,1657386791789404177),(1424,981902930294153331),(1427,1121528811319795827),(1431,202317723467824),(1435,118211594215559),(1439,1080969475833340048),(1441,9187519000082476769395),(1443,8043748803866770071667),(1444,136904298930380),(1445,103915862507635),(1446,121510196502728),(1447,9187460451637516640371),(1448,123709890977992),(1458,132506252378321),(1459,134704403030131),(1460,132504104607790),(1461,119310837670039),(1462,1121523865396904051),(1463,136905573990569),(1464,79167991570447),(1476,1121520016703504534),(1481,1085497268139204777),(1482,199019188731978),(1483,981899081869263046),(1486,132506722214096),(1487,75264487744095128089059443),(1491,1040449725517127830),(1497,12987489696179685089360),(1501,132505983983792),(1502,1035951067315855456),(1506,1657386790648553519),(1508,98416425255046),(1509,9187460449436949430387),(1510,118761685926023),(1515,8855414550312466382990),(1516,136904768421977),(1517,8486475169637500305608),(1518,8486466158589753508040),(1520,75264635363109005894017224),(1521,1121520017039089872),(1523,235308374147119),(1526,1103501769634365555),(1527,981904029939548275),(1528,8560329705974331457736),(1532,15436726383),(1533,436899196935856145),(1537,208914994831452),(1538,75264118786712700272099528),(1547,224306882388040),(1550,1121528812863619241),(1551,1558295504151109661),(1557,116010557792371),(1558,927828394523099279),(1566,8855301933380122583070),(1569,299610809242086470557005873192),(1573,136902151184556),(1574,981897974974750798),(1577,616564264862611905650470617239),(1591,75264524642109967228846280),(1597,972895731106177177),(1599,708163969235181989925675720735),(1613,1630363544825077837),(1614,1121528812863561843),(1617,1711434386572714076),(1618,127008761258150),(1622,968358042658750598),(1624,13208918204898006065250),(1625,106115557187752),(1629,1035913683047817277),(1630,132506655137993),(1632,916145150349301292709144051742),(1633,1884271),(1636,121509928083591),(1642,136903762043084),(1643,1121523315976560841),(1644,8560329705974532849870),(1650,4169432588352093806640),(1657,132506990280785),(1673,114363102224523),(1682,121510599155912),(1684,132506722107595),(1695,2140056527769685803014),(1696,1013430876934668495),(1705,1040449725315375251),(1708,100949106403997718168084494),(1726,7969961829221736317074),(1730,96768164479022),(1732,1687663),(1738,103916399558813),(1742,43524908584347951105007663),(1743,1013428677374443677),(1750,113809185431598),(1751,1966191),(1762,79172421034033),(1766,972895730300936330),(1774,67707557569739948162424879),(1777,1040455773166624934),(1792,977399330801049742),(1793,1085473625619234989),(1804,12953264224),(1809,106114751766574),(1811,6936818043812565958802),(1820,842260551761551502),(1827,127558852501670),(1834,1121524412400894064),(1837,79169199677487),(1840,1085491220020134100),(1845,131957033476281),(1846,936862535503691847),(1847,792727003308638254),(1862,131955220553809),(1865,113260301246479),(1869,927827290380312637),(1870,1121528813870096557),(1877,16107815023),(1879,126457662529583),(1882,8043708210992957235217),(1888,981863890114289680),(1889,8265136755452319170704),(1891,8855419025868774957083),(1895,1121528813870317752),(1902,10552519508142810587167),(1927,132506654875817),(1929,72846304009446391815987376),(1937,932332544376094859),(1939,8486466127797655748697),(1950,932356183070220359),(1951,65288783476244755810246792),(1964,96768432914478),(1966,1085489020191244460)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2521993 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2c5a031c05b00c5 0x13a45b28e610116 0x22e2b780170026 0x2f9c3c780131db9) (w 0x18c0098eaf0002 0x29404584f2814b 0xc0c08c81211712 0x18400980631d5e)) (q (w 0x4c0008c7e8117 0x1ebc0f8877e814b 0x1e3c04b80430bea 0x7c4459404397ce) (w 0x3940218b190e92 0x45f3878f014a 0x4c75780610026 0x22c48f807f00c6))) (q (q (w 0x854158821a8087 0x10c47a40619376 0x246402582488087 0x3624013404b802e) (w 0xa0a013c0130492 0x118476789910656 0x3a4c46e804506e2 0x448d8919006a)) (q (w 0xc0c02580170026 0x902031c0270086 0x160c323800113ba 0x5c5818b6501a6) (w 0xdcc017407f8606 0xd454284251312 0x1fc000891b1232 0x2d94069856f0b06)))) (q (q (q (w 0xc0c01380631606 0x9e47a80170086 0x21c41b88d890e81 0x7740eb88dd1232) (w 0x92401380130002 0x177c2e18c42805f 0x1f8416182bf0b8e 0x133c4dd863f0c86)) (q (w 0x24ac456849b1b12 0x4c48c8923123a 0x1722017c249005e 0x21c4204404389b6) (w 0x448d8919006a 0xbe017802703c2 0xbc031c0131b11 0x29441eb8f26805f))) (q (q (w 0x26fa019c0330aae 0x326c3f7875f05e6 0xf423488930496 0x266409f800b0f86) (w 0x2314268855f123e 0x181c4b6850b03aa 0x75c456849b0bd2 0x2474000891b030a)) (q (w 0x20cc49280450026 0x2c1c40289191362 0x154c142403d8b6e 0x2f2c195864080ff) (w 0x247c1678bcd0316 0x75c456849b09a2 0xf400381d5118a 0x247402289b11066))))) (q (q (q (q (w 0x448d89191246 0x234a01ec04b0026 0x22e46588a51ab2 0x232c4678a2911a5) (w 0x9c01a803c812f 0xbc025805b005e 0x2960ea8026807b 0x29446283ad00c1)) (q (w 0x246c2c587d71066 0xd449189190002 0xf4009891d0d32 0x6c1e9800c807b) (w 0x1b2c30c866f018a 0x28ec0b988930c36 0x1b7c31882790496 0x2c1c43687110e2a))) (q (q (w 0xcac3eb8889108e 0x162c2db859f055e 0x16c492864d0e82 0x11446e804b06e2) (w 0x448d8919123a 0x3601e802f0026 0xdc43a0832b00c9 0xbc48c803d11ba)) (q (w 0x246c009800d1d5e 0x794491401b8002 0x193415c88ad0036 0x246c48c88dd06e2) (w 0x3abc01e80270002 0x1d0200dc013001a 0xdc434c8ecf0656 0x246448e804511ba)))) (q (q (q (w 0x5c00980011236 0x6c006803d005e 0xa00dc425001b 0xe01a88dd02ee) (w 0x8c415f830f1eb1 0x1364287807d055e 0x75c456849b0db6 0x10a42dc83730112)) (q (w 0x246c006802f004e 0x4c48e89190002 0x6c490892300c6 0x9c0eb8d9c801b) (w 0x247448c80011236 0x6c49089230026 0x32c456400d801a 0x6bc1da81b90c02))) (q (q (w 0x26243f087851066 0x3544178a210496 0x16ec0bb84290be2 0x23741b8801b1242) (w 0x9c00b8923001a 0x247448c80011236 0xc48e40018026 0x246400d89210026)) (q (w 0xe1a980018002 0x2492006c71d0001 0xe0448d401382be 0x6e0098926802f) (w 0x4e493824b0025 0x2013c2f90001 0xe3c000402f8712 0x12e0d08000807b)))))) (q (q (q (q (q (w 0x202dc19f0001 0x6640004061833a 0x1960c8800080c7 0x2044c1890001) (w 0x65400040a586ce 0x3161c680008167 0x2065c18d0001 0xc12b40d386d2)) (q (w 0x396537800081ab 0x2086c3630001 0x334000411784b2 0x4661c58000819b) (w 0x2091c3650001 0x974000414986c2 0x5361c880008297 0x20afca670001))) (q (q (w 0x32cc00041338266 0x5c61dc800082d7 0x20b9ce390001 0x389c000415982b2) (w 0x606723800082ef 0x20bec17d0001 0xc3d141858376 0x62e11e80008313)) (q (w 0x20c6c2d10001 0x380c0004191943e 0x66612f8000832b 0x20cec21d0001) (w 0x554000419f9b2a 0x96012800082ab 0x34fa0d0c2cb0001 0xb6c00040038006)))) (q (q (q (w 0x6be1698000835b 0x2043c0870001 0x101c00040318062 0x246c1cd89268003) (w 0x39c07480dc8373 0x224c43e86ca81bb 0x37345f78b3681cf 0x1c0608d85005a)) (q (w 0x3a63c189268183 0x2a7a0ddc2471249 0x34a0e1c1eb03de 0x36b424641cb86d6) (w 0x3a341ed8920842b 0x28e12580a28437 0x2494490863d1239 0x124c10a88ac843b))) (q (q (w 0x2e541ed86eb0842 0x2c1c2c588331126 0x249c49089e50b6e 0x86a10ac0e5001a) (w 0x248c0068215130a 0x62633d8188842b 0x8860d782791571 0x1fbc3f086c706f9)) (q (w 0x246c2ae855902b6 0x16e41ed84a1099e 0x22b466180250b12 0x25447a892b1242) (w 0x122012c00d042a 0x2da453d8c4b02d6 0xdfc1be80908093 0x124c17d82af0c9a))))) (q (q (q (q (w 0xf6c250822b0bba 0x246c17085890b72 0x24944908893115a 0x16dc3f08889108e) (w 0x3404a84cf0b16 0x6bc01280490df6 0x248c0728cc3042a 0x9ac3d480d4804b)) (q (w 0x8740bf809d0bce 0x2484495891d10fa 0x162c41984cf13ae 0x23d45fc85b7160e) (w 0x1352048c025001a 0x16241f585770aa2 0x2474214843f0bd6 0x162c419892b1242))) (q (q (w 0x3404888f517f2 0x622048c923004a 0x16e411586690bba 0x874170842902fe) (w 0x2494449891d1236 0x133c4eb87e11242 0x2c1c423858b1112 0x1240728bf90b6e)) (q (w 0x24449188f5035e 0x960128215001a 0x123a048cdad0319 0x184406ac1091962) (w 0x10bc0e085ce8213 0x1b420adc6bf0a96 0x10bc2cc80030cca 0x295c096812f0bba)))) (q (q (q (w 0x1d43f08a2110d2 0x136c41f8833106a 0x4b62dd86be80eb 0x55c0db802b02a9) (w 0x34097c0b90342 0x39a0bfc025010e 0x247c0c4c92109b6 0x21c5fc859f10da)) (q (w 0x394012800d02fe 0x4be043812e82ff 0x23940e0c5bb0be1 0x238a10ac95b129a) (w 0x6da096c94f025a 0x6840e381570056 0x3cfa0abc0870172 0x4741a482110832))) (q (q (w 0x158448d41b7835a 0x1eac0db8221055e 0x124c1a1811f035e 0x1cf455485490c0e) (w 0x29c04581df03aa 0x201c0bf81d300fa 0x55c5fc807f0b52 0x94043891f001a)) (q (w 0x6b43e184688117 0x22c0908097026a 0x16a440f891f00fe 0x340ab8bf9010e) (w 0x25a045c0e5004a 0x484072809780fe 0x207c1e882a703a6 0x55c5fc85a90116))))))) (q (q (q (q (q (q (w 0x340128087123e 0x5560e681548117 0x25a0bfc0250116 0x22da04bc1210272) (w 0x4e624d88cf03ba 0x1fc55486070d7e 0x5a4006891f025a 0x5fc5fc808b0112)) (q (w 0x248c0728025010e 0x22e3678920804b 0x6a46a08b4d0919 0x155a0bfc4ed1c02) (w 0x8220d4c91f150a 0x4c25e8127023a 0x11bc37941b7804a 0xcac1b580270652))) (q (q (w 0x1934108813d021e 0xabc3ee850d076e 0x162c3eb80cd022e 0x736125821c827b) (w 0x6dc5fc85b7160e 0x38418041b7801a 0x22c46e40e19696 0x22c12389028117)) (q (w 0xa94109892703e6 0x944f285b7108e 0x2a104c46900fa 0x684234820902fa) (w 0x8a638582508413 0x8260d08209016e 0x3d6408382251049 0x1f40f9808a820f)))) (q (q (q (w 0xca083c107044b 0x7e40b8891f150a 0x1c4128029005a 0x82447a8107044a) (w 0x16a440f81b71256 0xa6006802513ca 0x14340f6856111b9 0x6ec10982a5055e)) (q (w 0x34c177897f1236 0x24ac01280e906d6 0x16dc423858b0fae 0x6dc4f2859f10da) (w 0x2da411040298052 0x2e7400f8b1c805b 0x1b3a019c4bd13a2 0x248401a88dd04ea))) (q (q (w 0x1f740198bf911ea 0x6dc0148221040a 0xed2014c00d004a 0x246c01a88dd0702) (w 0x23fc1ad86dc820f 0x5b41f0417191f6 0x16a43c781c91242 0x237460f891c82db)) (q (w 0x940dbc921006a 0xa601480e48377 0xa205bc0b71581 0x3a44954209814a) (w 0x11a2109c36b01d3 0x1e4a112c1a10452 0x16fc020876b0b7a 0x23fc30886331946))))) (q (q (q (q (w 0x7244818add120a 0x21e4444878f108e 0x27942c585a90b6e 0x89403e892b08ce) (w 0x8843ee80328453 0xa40b480250452 0x6ea014c00d0412 0xa45fc85a9101e)) (q (w 0xa607288f5001a 0xce15781b3020d 0x92c08b80490035 0x4640bb41b38052) (w 0x240c1ce88fa8377 0x4141b581a68413 0x236c0be85c1050e 0x22c47f81bf120a))) (q (q (w 0xb44f2822500fa 0x2e7c069417d83e6 0x3d6441283bd077e 0x22e0f9808b00fa) (w 0x23ec47f86110e71 0x5f404581a79206 0xb44f285b7160e 0x94014800d0366)) (q (w 0x16a440781b6805b 0xb601680e48117 0x247a0bec1af0091 0x2e2447f88db00aa) (w 0x1df403e80ff0392 0x6840f98225034a 0x203c3c78169004a 0xb40d989e50b52)))) (q (q (q (w 0x69a016c00d0052 0x16dc583802d0116 0x5f4006802513ca 0x23d2016c0e50052) (w 0x4c112807d02da 0x3fe00689e5004a 0x5f659089b302a5 0x54c0be851917c1)) (q (w 0x2bfa0a9c56f1642 0x2f8c1e48b6d0822 0x54e2b78153162e 0x3fc0beca83036d) (w 0xb44f2841f004a 0x3fc0a98209001a 0x3fe0068029004a 0x48c087817f026d))) (q (q (w 0x4de08e8211035a 0x3d4069831d02cd 0x145c27f8a8b0422 0x9409b8cad0a86) (w 0x1df45c441378342 0xe417d81370b4a 0x2f8c05b80ab1b3e 0x34016856f169e)) (q (w 0x1eac04a81a1035e 0x3fc0148025097a 0x2f74664843c8073 0x12f464e8b1d0732) (w 0xa40d0800d003e 0xe601c80ff004a 0x9e430980cd0181 0x14643868b6f0d6a)))))) (q (q (q (q (q (w 0x2c5c60288650996 0x107a055c56f193a 0xb401c8bf902fa 0x2ac1048025001a) (w 0x94014800d01fe 0x300c76340298072 0xa601480e4805b 0x61c160857d11b9)) (q (w 0x133c3f0812f03b6 0x79c4f285b7160e 0xe60128029001a 0x1d0403e82891d35) (w 0x201c090891b03a6 0x1832055cbf90b52 0x1e1c24982af1eba 0x61c01b891b0156))) (q (q (w 0x247c0f381e103b6 0x2fe42d4881f035e 0x1e1a01bc087025e 0xabc5b4841703c2) (w 0x2fe40b480a50442 0xa12055c087025e 0xe405580370a92 0x3448f8025025e)) (q (w 0xde0728029010e 0xe6014800d02ad 0x2ae0438ae90331 0x74c0058033043d) (w 0x79c055803917f2 0x7840c780250052 0x11a2019c029004a 0x2fe42db8b07039a)))) (q (q (q (w 0x3a6c1d889688157 0x1f40ed81b91976 0xcc00389270156 0x201c0f281e70582) (w 0x2fe42db8b070b52 0xa40438039001a 0x1932012c0e5004a 0xabc08e80270396)) (q (w 0x6bc3d582fb0422 0x124c1448a0c816f 0x2ac03e891b016e 0x3940248033000e) (w 0x16a44038025035e 0x21c01c8bf9001a 0xa2012c0370052 0x2372019c02502aa))) (q (q (w 0x2240198921093a 0xa4012816900c2 0xa657788b4804b 0xce02d804b0015) (w 0x8440d4833d0781 0xb7c1e781290256 0x185411f81170ac6 0x4741e183c0806f)) (q (w 0x16a201bc0370222 0x294c48b40399b5e 0x1262d4881f123e 0xf3c2b181110c5d) (w 0x36bc30a823f0092 0x24aa055c025001a 0x207c01b836b0f06 0x346d786150b52))))) (q (q (q (q (w 0x3a201bc927004a 0xdc01a88dd002e 0x5c200bc0e50156 0x28a01bc00d036e) (w 0x5c755800d0436 0x16a4407824b006e 0x39200bc0171d56 0x5e00b80d30426)) (q (w 0x108c3b740378246 0xe2051cdaf0aa2 0x1a41e781a9103e 0x2b4051892303f2) (w 0x3400580e10162 0x247c49582a3002e 0xe60128615047e 0x6141a880a31c31))) (q (q (w 0xe401382110122 0x1854495823f123e 0xdc006802505fa 0x70c5544039802e) (w 0x1a649183430c02 0x2a3a055c01f1af9 0x247c03b80290c72 0x7e40f9840b0156)) (q (w 0x38415780ad00d2 0x16a4509880f05de 0xa6755859f10da 0xd440fc81f500d1) (w 0xa40138211030a 0xe475585a91426 0x9417e8017001a 0xb242cd4029806e)))) (q (q (q (w 0x237448d8921115a 0x1240fb81a88073 0xf3c6d785a9103e 0x2cfc04183c9138e) (w 0x2c18081330162 0x12630a8025047e 0x248c49380350071 0x9c10880910146)) (q (w 0x247c00682a90092 0x94150892b047e 0x18540148037002e 0x3aac10d8922802f) (w 0xa404588f48053 0x7c2a140299d56 0x5c0068028806f 0x65c4e4401781ca))) (q (q (w 0x10f403c8261070a 0x2541f484b315f2 0x340668117004a 0x362430340298042) (w 0x132c0f789231552 0x11740de40398926 0x1260ff84cd1d86 0x16a440f88570a61)) (q (w 0x134c2a08d89123e 0x182430585271b9a 0x3614311804916ca 0x6b40148039185a) (w 0x3401086bb057a 0x90c3248321063e 0x5ac55c83c104f6 0x947878b690422)))))))) (q (q (q (q (q (q (q (w 0x18540668117002e 0x248c2e58ad88053 0xe649588dd14a6 0xfb46f181110ac5) (w 0x361431185628093 0x1a408881b480d3 0x1de08b8ab90d76 0x39842c6816502c1)) (q (w 0x114c3798a610406 0x123421e84570796 0x47409581810d6a 0x43421c804900ee) (w 0xa4066800d0042 0x45c1558211012a 0x5c30a82eb035a 0xbac0d68027004a))) (q (q (w 0x5c01282ab0422 0x1b9a03bc615022e 0xe9c48e408b8fba 0x1e2051c91f012b) (w 0xd3453083290662 0x44c0f881ed0bb6 0x4f467983da80f3 0x6b46c489211246)) (q (w 0x246c30a802504e2 0x84401480cd00f2 0x3408b80770116 0x5c0108439021a) (w 0x18540128271035a 0x248426188dc8053 0xa403cc8f5123a 0x23d2014c00d00ee)))) (q (q (q (w 0xa4045c91f012a 0xa60918077001a 0x1de012801f00b1 0xa7403b819f00f1) (w 0x21f451140ab804a 0x3448d892111ba 0x67c060c8f5016f 0x340b580ab123e)) (q (w 0x9400b829d01a6 0x6c41e640ab8052 0x30b42938aab15f2 0x7ac0fa81650bc2) (w 0x1bd41a7816303f2 0x3408080f30422 0x5ac1218f590782 0x5c14e8b6901c2))) (q (q (w 0xfa070c029004a 0x3c4c09984bd1792 0xfe01282710dae 0x150c05e8bbb00e1) (w 0x56400480f30616 0xc046158211131a 0x22b2038c025053a 0x2474490892317f6)) (q (w 0x2c47a80350402 0x9c40a48071004e 0x94014800d007e 0x1e400b86150156) (w 0x2ac0068615007e 0x16e403a4017802e 0x294c49182ff0e32 0xd448f891b1242))))) (q (q (q (q (w 0x247c06088f51256 0x2b7454a80988053 0x247c014809511fe 0xbbc070800d002e) (w 0x1afa00bc0e50156 0xa648688ff0b82 0x8da01fca8300a9 0x5a02ac8f51b12)) (q (w 0xa840054071814a 0x12c151800a80eb 0x185400b802500b6 0x32c03280748097) (w 0x19cc2e086c480b7 0x23744938daf1242 0x5c012892b00b6 0x1e202dc04b00e2))) (q (q (w 0x247c13880758322 0x5c0b480251292 0x16a4407804b0c2a 0xca025c05b1d56) (w 0x237202dc0250542 0x7243c48921007e 0x1f46a988f5123e 0x5a47ac8e6f0322)) (q (w 0x1c402d80250542 0x2dc48f403f802e 0x236c2cd88f88157 0x1b5c0c880ab11fe) (w 0x16c01f82af16d2 0x12c00b82a11256 0xfe30a802500e2 0x5a40c5820500a9)))) (q (q (q (w 0xfc038804b002e 0x2c13880a28097 0x23d403c80cb00ca 0x9430a803f0096) (w 0x1c5200bc0e5002e 0x3ac0d5403f803e 0xfc1a4831f0186 0x43454c802700d2)) (q (w 0x12408b826d0422 0x18540128017001a 0x40c37884f8807f 0x156a025c0270652) (w 0x30f439d40559b5e 0x12a02dc055121a 0x4845428349021e 0x36b4314863100b6))) (q (q (w 0x12401f807d0222 0x8440868a99001a 0x45c012861504da 0x3d4194403f802e) (w 0x9c2a285470e12 0x12c08980788093 0x9b410886270092 0x43400681170c2a)) (q (w 0x40a024c025002e 0x1c541938cd90a6e 0x9c02486230e1e 0x5c30a826d0422) (w 0x5c2024c117004a 0x19648f805b812a 0x92c313870915fe 0x844378803f001a)))))) (q (q (q (q (q (w 0x45c012861504da 0x2dac38a4069802e 0x3c419480690c46 0x84408680270092) (w 0x45c012861504da 0x1512024c03f002e 0x2b2a034c6271cd6 0x13b4034862307ea)) (q (w 0x3732034cb430206 0x314a038c6271cd6 0x247c03480710c46 0x1241a4831f00b6) (w 0x3401380cd0496 0x9b4108810d1532 0x5c08b80250c2a 0x45448e4049807e))) (q (q (w 0x29842d989271246 0x9b410881f100e6 0x45c01280170c2a 0x2374399891c80b7) (w 0x248a034c8f51242 0x13b4493891d00f6 0x7c402d83cd11ea 0xf3c03e80bd00d2)) (q (w 0x18bc6c285130c62 0x3aac0248629194a 0x334006810d007e 0xfe0128615035a) (w 0x30c0f581e9167d 0x10f2024c1130096 0x40c24681970706 0xd2459f80c301be)))) (q (q (q (w 0x9c0898049067e 0xb2024c10d001a 0x245c2a487110dbe 0x162c12a881f1112) (w 0x34554891f0b52 0x158446d402d9b5e 0x246c6d786c08097 0x23d4016832b067e)) (q (w 0x45c30a826d0422 0x124c117848c805b 0x216c48b86af0a92 0x36bc2d4858b103e) (w 0x34024802d124e 0x9b410881ad019a 0x18a431882af022e 0x1854095862f079e))) (q (q (w 0x47400b806b123e 0x3392016c025007e 0x248448e89230b72 0xbb2024c2af124e) (w 0x12403c81f103e6 0x18a4318802d001a 0x1854136803f0256 0xb608b8025002e)) (q (w 0xbac138800d00c9 0xb430a824b004a 0xfe6d78254805b 0x50a016c0a50059) (w 0x2a024c72309f6 0x5dc108814f0162 0x9401680010552 0x14c692826080b7))))) (q (q (q (q (w 0x1c44311825b139a 0x34c58983150e1e 0x466b82a9033e 0x2f5a029c0b1104a) (w 0x2c4c38787110c46 0xbc19f80ad01a6 0x15242b54065904a 0xdac19189230a4e)) (q (w 0xc6400f852680d3 0x2aa448d806901a6 0x1ffa034c6f10bc2 0x1bc403489f31692) (w 0x19417680830796 0x2c4157882500a6 0x16c107800b0266 0x415480490a02))) (q (q (w 0x340168025002e 0x5646158ba680a7 0x9fc108814d01a6 0x1f402a405b87da) (w 0x23d47118a851eb2 0x2c7c456405583d6 0x216c49389231236 0x154032cdaf0b16)) (q (w 0xaa410880350122 0x9400b805b0c2a 0xd1c0ff4055805a 0x245a02dc065030a) (w 0x1b0440f832b17b2 0xf3c3118daf0b52 0x16a034c8250c4a 0x185415482110122)))) (q (q (q (w 0x16e0128017005a 0x23d4035cdaf02d9 0x12a038cf5900fa 0x1a403e806b121a) (w 0x1c41578e231236 0x84403b891f00b6 0x5c02a86150552 0x24006802d004a)) (q (w 0x7c388404b80a6 0x34c18e832500ab 0x5c029804b004e 0xdc045404b805a) (w 0x53406981591856 0x9430a82a90422 0xde025800d005a 0x1cfc399807d0319))) (q (q (w 0x84449088dd123a 0xdc30a82a911ea 0x12c006802d004a 0xc6c18a8054806f) (w 0xdc00b803d01a6 0x340258079005a 0x12201ec191006f 0xa446d40499aa6)) (q (w 0x16a4407803f0756 0xf4024891f1b5e 0x5a401286150066 0xcc03a4029806e) (w 0x210a014c0370052 0xa405d88250002 0x60728025005a 0x5740ac80f71cdd))))))) (q (q (q (q (q (q (w 0xc2c20a871b18de 0x8441408e9d04de 0x39430a82f7033a 0x7c1744029804a) (w 0x191c014820f1572 0x9400b800101ca 0xd3a00bc1d90003 0x53c0ac401f83be)) (q (w 0x2a016c0b9038e 0x18c0128117046a 0x248a019c0010166 0x3aac0f381df0102) (w 0xb448f801703c6 0xc410781170066 0x5e0128001010e 0x7543568bb3075d))) (q (q (w 0xd0c493841b0592 0x216c2d48a1303ae 0x247c02b8eab0b16 0x63201bc00d010e) (w 0x1c14474403d814e 0xd0c554860712e6 0x22240068057006e 0x41a01bceab0b16)) (q (w 0xdc493891b1b8a 0xb4755858b0fae 0x5c10781170066 0x40438031007a) (w 0x65200bc0e5004a 0xa41058001003e 0xe200fc017041e 0x248201bc36b029a)))) (q (q (q (w 0xdc06982ef0132 0x1a0201bc91f0dc2 0x21c45f8863110ae 0x185401b8cbd03c2) (w 0x83c016800d1b12 0x21c01881171256 0x83c0198029003e 0x404380250062)) (q (w 0x229a000c0e5002e 0x84c06982ef10fa 0x3ec2cf886d0026 0xeac66040178002) (w 0x5ba00fcb89123e 0x19cc60186e3028a 0x249c2c5888910b6 0x23d4490892311ba))) (q (q (w 0x7bc0fd8aa9124a 0x172012c00d01f6 0xa637b8b6f0ade 0x2d3c36c86df17c1) (w 0x412016c0c302a6 0xb45c481c51136 0x84408581f90052 0x4641b5858b1112)) (q (w 0x3ec2d4878f018a 0x25ac3a388ec8053 0x31401489051176 0xa607d85a90f1e) (w 0x248c4568011124d 0x16a2008c0351242 0x7c07d802d8806 0x16a42cf886d101e))))) (q (q (q (q (w 0xbbc615801101f6 0x9401480d302b2 0x40098017001a 0x1f40338e928023) (w 0x2f145ca82910bfa 0x246c449801b041a 0x216c20f8853124a 0x249c47a80fb0b16)) (q (w 0xa4a008c0110002 0x3b2009c291051a 0xc242548729089e 0x17f200bc0ef0006) (w 0x11c00b82170032 0x16a43c7855b0392 0x167c43686cd1112 0x21e42db88470082))) (q (q (w 0x305c25440178b16 0xc3af89230612 0x24c0478e93024e 0x104077801700fa) (w 0x224c495887d0d9a 0x21b449288f501ce 0x16dc2cf8879108e 0x4400086930b16)) (q (w 0x19c41b581828007 0xd145c983c10e2e 0x34490401f913e 0x1814184872b0b2a) (w 0x99c52186e50d9a 0x167c436858b1112 0xa4c48d40258d2e 0x395453d801f055e)))) (q (q (q (w 0x191200fc69b0422 0xa5c00c84010466 0x6634b85fd013e 0x11c00c8025003d) (w 0x1a6c2ad81c901ba 0x1e3c26780450df6 0x28dc2c588890b52 0x1a5c2cf886d0b6e)) (q (w 0x42200fc893124a 0x1f47498b710982 0x16dc423801f004b 0xc49288f50d2e) (w 0x21f2001c0110002 0xc6c18a86cd0e22 0x6c12580d305de 0x3ec2cf886d005e))) (q (q (w 0x17f2008c893008a 0x4c24984211cda 0x3a4c00d8bc5172a 0x4448d820d00fa) (w 0x249447a89271126 0x16dc267885b160e 0xc00080fb0b16 0x16dc51b82948023)) (q (w 0x7e0178a988027 0x94c12680dd1485 0x28dc00982970ab6 0x1a4c2cf886d0b6e) (w 0x16dc42380248053 0xac4521402591ea 0x1bec00f80191236 0x66157869b060a)))))) (q (q (q (q (q (w 0x24ac073887d002d 0xa406e80470032 0xc14012855b0392 0x16dc51b85a90f1e) (w 0x2494349859f10da 0x4008889311ea 0x3cf430f40038006 0xa4414786ad0842)) (q (w 0x249c00d8673172a 0x167c422858b10b6 0x224c34985a110a6 0x352008c07d124a) (w 0x247403e80110982 0x1d6c3b181c9115a 0x211444988f5124a 0x1a4c267859f13ae))) (q (q (w 0xe000800302d2 0x248c746811b1609 0x1ccc48f88dd006a 0x249c0068921012a) (w 0x448e8699008a 0x12b42ef846a8023 0x5e34c84cf0fc2 0x248403c84df04ed)) (q (w 0x27400b891b001a 0x23d43b1892b1d26 0x185413185a91426 0x6da00bc91d0d32) (w 0x203c00b8923001a 0x3a4c34c80110b52 0x23d40018001123a 0x5424f815a8023)))) (q (q (q (w 0xf6c24585b909b6 0x185c491800d1242 0x203c3c7846711ea 0x247c493868d0b52) (w 0x156a00ac04500b2 0x7ec0fc8b711406 0xd446e85ad1236 0x1a3426787e1002a)) (q (w 0x16447a8001124e 0x5602280030022 0x294c3b783a90775 0x21f4495891f1246) (w 0x2c745a883aa802f 0x21e44078017197a 0x1a4c2c585a91066 0x247c00a869b01b6))) (q (q (w 0x11447a801100b2 0xe00080030c2e 0x25ba008c4c100d9 0x64a00ac9770e32) (w 0x2ba40e9401987e6 0x2c00dc1dd0136 0x172c1c086a6804b 0x248c48d88dd124e)) (q (w 0xa6001800103ae 0xc00080bf12e9 0xa60148064805f 0x2d4015800d0c49) (w 0x2d1a002c005010a 0x1a7c35f402b8282 0x5ca018c9431282 0xce00481dd017e))))) (q (q (q (q (w 0x87201ac2630001 0x34a01bc5a110a6 0x2f2c159834b062a 0x124c5ed8c1d17da) (w 0xbd42b386070a92 0x1eb40a888ce8073 0x23444380cf0bd2 0x75c76082b90936)) (q (w 0x201c3b98c4d10aa 0xdc12580390b52 0x9cc09d89231236 0xc0008615006a) (w 0x66a01bc00d0052 0xe042b0872d0ce2 0x2aa43038493023e 0x2eca01cc58b1112))) (q (q (w 0xf646588a50936 0x1fc01fc03903aa 0x247c48d85a91426 0x10600d861500a2) (w 0x25444b38bbd044d 0x6c30a80510082 0x3401b891f0016 0x6e01480030002)) (q (w 0xbd4554804f10c9 0x104c15b84f509da 0x2fc06b81d701b2 0xde004813f03a6) (w 0x248c020c07f1189 0x3430a8035123e 0x400d8033006e 0x232200dc0290006)))) (q (q (q (w 0x26b42be894b08ea 0x2a7c0eb8aa90ace 0x1f842d48a1310e2 0x17244a04037899e) (w 0x31ec01c84d3127a 0x2aa42b381dd0a92 0xc000803703aa 0xde491801b001a)) (q (w 0x62201cc2230a25 0x247c01c859f10da 0x40068615006e 0x86200dc01b0052) (w 0xde48f803b03ba 0x1c0a088410325 0xfc48d4007801a 0x284c03f80970142))) (q (q (w 0xa401a85a9103e 0x1c48f800d0c2a 0xfe001801b0002 0x1c01f8313006d) (w 0x248c00d8003001a 0xde5d989228037 0x844026831f090d 0x20c417282450022)) (q (w 0x3c03785e1079a 0x32429e813f0016 0x13040fe81d307ca 0xc0eb80a903ba) (w 0x3e000861502f2 0x344c10884b30099 0x2c4c32980d30296 0xcac1b587110e2a))))))))) (q (q (q (q (q (q (w 0x22b415c88870c9a 0x18540bc80c90016 0x46001813f0002 0x14fc66a89fb15a5) (w 0xa4007891b0022 0x4600d80230006 0x22e44528ec108e9 0x21c448d8887117e)) (q (w 0x3c006813b0022 0x6c01480010006 0x34c0228a8a8023 0x1934009836b0496) (w 0x1f4005891b1cb6 0x3c0088f2303a6 0xa400d80030002 0xc5c00688ae801f))) (q (q (w 0x247c00181fd079e 0x37742b040118242 0x124c300894311d2 0x7541fc8aa9091e) (w 0x7442d48a130b56 0x9f40694023828e 0x194c35d829b018e 0x2e5c5ee8d2908aa)) (q (w 0x20e464e403f87f2 0x12601f8047878e 0x4d407c80370926 0x401a80230012) (w 0x247c2d48a130c2a 0x34014800f0022 0x5a008c0030036 0x162c43c8a130d36)))) (q (q (q (w 0x3c2d480110052 0x5c30b8022802f 0x34014800f0002 0x5200bc0030036) (w 0x4d446688710b0a 0xc0068011002e 0x4600785a91426 0x2e5c0a480f30705)) (q (w 0xfe45ee8399007e 0x81c01b8493008e 0x185401a891f0002 0x124c0bd40158052) (w 0x32ec1298a42802f 0x4c14b8267061a 0x66c10886c10c9a 0x2e5c69484550ca6))) (q (q (w 0x1241fc8bdd004e 0x7545548017008e 0x401a891b002a 0x16a450986150052) (w 0x3403e84cf0f6e 0x74c054800b01c6 0x6c00780111e46 0xa6c35d40158006)) (q (w 0x290c07e40178042 0x9ac12989211256 0x4c14b8923061a 0x246c1d08e5b0d82) (w 0x3400580e3002a 0x3c8c0e9807d0152 0x133c3f087b70022 0xc000800f123e))))) (q (q (q (q (w 0xc002801b08ce 0x18400c40058036 0x494473400f8166 0x4655486bf12ce) (w 0x2482007c141001d 0x248c48e88dd0382 0x2240b485a9101e 0x4e001800500c2)) (q (w 0x1afc09685530271 0x7430085ff042a 0x562d48a13101e 0x66001815f0009) (w 0x6405a83ef0c49 0xc002806100c6 0x4401840138026 0x1840448169123e))) (q (q (w 0x1a4c0098003000a 0x7c10840058002 0x4e35480118262 0x664b9828b165d) (w 0x6ea009c14b0025 0x4c008801b841e 0x2a7c00c40118d52 0x16a42c58a1310b6)) (q (w 0x78c1a1802f0022 0x77c0008693001a 0x1202008c0050006 0x254445c886f011a) (w 0x201c50981e3153e 0xd41e7800d0b52 0x1a4c30a801102ea 0x1400181df0002)))) (q (q (q (w 0x4e0f180028023 0x7640164021800a 0x43498021001a 0x7a010c0050006) (w 0x52c10881cf055e 0x1145ed401f8496 0x6c108833f1796 0x2c9c006800b003e)) (q (w 0x4401081e305ea 0x460008003000a 0x78c008800d0345 0x434985a91426) (w 0x46002800303be 0x4fc0e981e3017d 0xc00080110012 0x86c00c4011800a))) (q (q (w 0x162c42d80250686 0xe400040198d26 0x77c01e401f8c2a 0x4c00f892300fe) (w 0x20cc001800d0032 0x1a4c008891f0b16 0x102009c0050002 0xec491821b006a)) (q (w 0x247c0098033001a 0x430a86930022 0x1c00140118006 0x10c4b340078022) (w 0x20400689511552 0x78c0ef81d90d26 0xc0008007123e 0xc0af8007800a)))))) (q (q (q (q (w 0x22b43558eb48023 0x1524757854309a6 0x2aa400e86750c0e 0x3c0a08eaf03c6) (w 0x2240b480050002 0x44001800700c2 0x2aa43498014801f 0x5a40308089001e)) (q (w 0x1e0018001000e 0x28fa007c6930059 0x2bc108848d086a 0x124c0058d130036) (w 0x3442b386070a92 0x1a4c4918b270006 0x400681d91552 0x140108003000e))) (q (q (w 0x124c51c81088017 0x21142b3860700be 0x2c49186930b3e 0x340ec8aa90042) (w 0x1c0ef80d10002 0xaca005c003000a 0x5c27680d316ce 0x268400485431516)) (q (w 0x159c30385490926 0x2aa400789230d26 0x78c00581d9027e 0xc00081df001a) (w 0xac0af4009800a 0x1c001800900c2 0x1a4c2538566800f 0x76442a4009923e)))) (q (w 0x77c00689230012 0xc00280070002 0x22b415c8106800b 0x1a4c26787e11236) (w 0x4002800303ca 0x140f380028003 0xe50002 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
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
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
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
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1981 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3193 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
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
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h27 h59 h80 h91 h95 h117 h125 h126 h128
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u61 := (R u125 Z3124 125)
  have u63 := Z3230
  have u127 := Z3231
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3983 u27 27) u91 91)
  have u81 := (R (R Z3984 u27 27) u91 91)
  have u33 := (R (R Z4036 u27 27) u91 91)
  have u97 := (R (R Z4037 u27 27) u91 91)
  have u50 := (R (R Z4042 u27 27) u91 91)
  have u114 := (R (R Z4043 u27 27) u91 91)
  have u53 := (R (R (R Z4045 u27 27) u91 91) u117 117)
  have u62 := (R (R (R Z4049 u27 27) u91 91) u126 126)
  have good : Claims4 f s2521993 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3682,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u80 Z826 80),(R u34 Z1802 34),(R Z2459 u16 16)⟩,⟨⟨Z304,Z3863,Z304,Z304⟩,(R u82 Z1115 82),Z1984,Z2795⟩,⟨⟨(R u65 Z452 65),Z3972,(R u65 Z452 65),(R u65 Z452 65)⟩,(R (R Z1285 u81 81) u91 91),(R Z2116 u97 97),(R Z3092 u59 59)⟩,⟨⟨Z634,Z4163,Z634,Z634⟩,(R u62 Z1516 62),Z2267,Z3452⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3724,(R u65 Z118 65),(R u65 Z118 65)⟩,Z962,Z1852,Z2623⟩,⟨⟨Z331,Z3885,Z331,Z331⟩,Z1167,Z2026,Z2869⟩,⟨⟨Z512,(R (R Z4040 u27 27) u91 91),Z512,Z512⟩,(R u82 Z1329 82),(R u98 Z2158 98),(R u62 Z3193 62)⟩,⟨Z664,(R u63 Z1562 63),Z2307,Z3500⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3784,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z1007 82),Z1905,Z2665⟩,⟨⟨Z350,Z3918,Z350,Z350⟩,Z1197,Z2047,Z2912⟩,⟨⟨Z556,Z4069,Z556,Z556⟩,Z1436,(R Z2218 u111 111),(R u63 (R u62 Z3267 62) 63)⟩,⟨Z735,(R (R Z1654 u95 95) u128 128),(R u62 Z2339 62),Z3561⟩⟩,⟨⟨⟨Z244,Z3829,Z244,Z244⟩,(R (R Z1071 u81 81) u117 117),(R u98 Z1949 98),(R u53 Z2706 53)⟩,⟨⟨Z402,Z3946,Z402,Z402⟩,Z1224,Z2083,(R u62 Z2966 62)⟩,⟨⟨(R u80 Z604 80),Z4120,(R u80 Z604 80),(R u80 Z604 80)⟩,(R u125 Z1480 125),Z2242,Z3328⟩,⟨(R u80 Z810 80),(R Z1769 u33 33),(R Z2378 u126 126),Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3688,(R u65 Z28 65),(R u65 Z28 65)⟩,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u34 Z1814 34),(R u80 Z2476 80)⟩,⟨⟨Z308,Z3873,Z308,Z308⟩,Z1126,(R (R Z2005 u111 111) u119 119),(R u63 Z2811 63)⟩,⟨⟨Z471,Z3979,Z471,Z471⟩,(R u18 Z1293 18),(R u34 Z2125 34),Z3111⟩,⟨Z647,Z1527,Z2271,Z3462⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3737,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 Z971 18),(R u53 Z1866 53),(R (R Z2642 u119 119) u123 123)⟩,⟨⟨Z335,Z3897,Z335,Z335⟩,(R (R Z1179 u95 95) u119 119),Z2030,Z2880⟩,⟨⟨Z519,(R (R Z4047 u27 27) u91 91),Z519,Z519⟩,Z1337,Z2170,(R u62 (R Z3199 u61 61) 62)⟩,⟨Z668,(R u63 Z1573 63),(R u125 Z2319 125),Z3525⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3792,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z1012 82),(R u34 Z1916 34),Z2679⟩,⟨⟨Z357,Z3925,Z357,Z357⟩,Z1202,Z2056,Z2932⟩,⟨⟨(R Z563 u91 91),Z4076,(R Z563 u91 91),(R Z563 u91 91)⟩,Z1440,Z2223,(R u63 Z3271 63)⟩,⟨(R Z748 u16 16),(R u98 Z1736 98),Z2344,Z3591⟩⟩,⟨⟨⟨Z262,Z3833,Z262,Z262⟩,(R u18 Z1077 18),Z1959,(R (R u53 Z2721 53) u61 61)⟩,⟨⟨(R u1 Z421 1),Z3952,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1229,Z2091,(R u62 Z2978 62)⟩,⟨⟨Z618,Z4127,Z618,Z618⟩,(R Z1494 u95 95),Z2252,Z3339⟩,⟨(R u80 Z814 80),Z1779,(R u63 Z2388 63),Z3635⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3703,(R u1 Z99 1),(R u1 Z99 1)⟩,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u98 Z1828 98),(R u53 Z2499 53)⟩,⟨⟨Z315,Z3877,Z315,Z315⟩,Z1141,(R (R Z2010 u111 111) u119 119),(R u63 (R u53 Z2820 53) 63)⟩,⟨⟨Z489,Z4025,Z489,Z489⟩,(R u18 Z1303 18),(R u34 Z2134 34),(R (R Z3120 u123 123) u128 128)⟩,⟨Z652,Z1534,Z2275,Z3467⟩⟩,⟨⟨⟨Z158,Z3756,Z158,Z158⟩,(R u18 Z981 18),(R Z1874 u33 33),Z2647⟩,⟨⟨Z342,Z3903,Z342,Z342⟩,Z1184,Z2039,Z2897⟩,⟨⟨(R Z536 u27 27),Z4054,(R Z536 u27 27),(R Z536 u27 27)⟩,Z1411,(R Z2193 u59 59),(R u63 Z3235 63)⟩,⟨Z681,Z1628,(R Z2324 u111 111),Z3539⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3801,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u53 Z1038 53),(R u98 Z1932 98),Z2690⟩,⟨⟨(R Z379 u16 16),Z3931,(R Z379 u16 16),(R Z379 u16 16)⟩,Z1211,Z2063,(R (R Z2938 u59 59) u61 61)⟩,⟨⟨Z585,Z4105,Z585,Z585⟩,(R Z1445 u91 91),Z2229,Z3317⟩,⟨(R u80 Z755 80),Z1751,Z2356,Z3601⟩⟩,⟨⟨⟨Z287,Z3847,Z287,Z287⟩,(R u18 Z1089 18),Z1965,Z2753⟩,⟨⟨(R u65 Z434 65),Z3959,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1242,Z2097,Z3007⟩,⟨⟨Z625,Z4135,Z625,Z625⟩,Z1503,Z2256,Z3385⟩,⟨(R u80 Z818 80),Z1791,(R u63 Z2396 63),Z3642⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3718,(R u1 Z103 1),(R u1 Z103 1)⟩,(R (R Z938 u17 17) u27 27),(R u98 Z1838 98),(R Z2615 u59 59)⟩,⟨⟨Z323,Z3881,Z323,Z323⟩,Z1155,Z2019,(R u63 Z2826 63)⟩,⟨⟨Z504,(R (R Z4034 u27 27) u91 91),Z504,Z504⟩,(R u82 Z1322 82),(R u98 Z2151 98),(R u127 (R u125 Z3162 125) 127)⟩,⟨Z658,(R Z1550 u126 126),(R Z2297 u61 61),Z3493⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3761,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u82 Z997 82),(R (R Z1899 u97 97) u117 117),Z2655⟩,⟨⟨Z346,Z3909,Z346,Z346⟩,Z1190,Z2043,(R (R Z2907 u119 119) u128 128)⟩,⟨⟨Z543,Z4061,Z543,Z543⟩,(R Z1415 u27 27),Z2200,(R u63 Z3246 63)⟩,⟨(R Z695 u16 16),(R Z1632 u16 16),(R u62 Z2332 62),Z3546⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3823,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1051,(R u98 Z1942 98),(R Z2697 u114 114)⟩,⟨⟨(R u80 Z388 80),Z3938,(R u80 Z388 80),(R u80 Z388 80)⟩,Z1216,Z2070,(R u125 Z2955 125)⟩,⟨⟨(R Z590 u16 16),Z4112,(R Z590 u16 16),(R Z590 u16 16)⟩,(R Z1469 u61 61),Z2235,Z3323⟩,⟨(R u80 Z806 80),Z1764,Z2364,Z3615⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3858,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u82 Z1107 82),Z1979,(R u62 (R u53 Z2761 53) 62)⟩,⟨⟨(R u65 Z446 65),Z3966,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1267,(R Z2111 u97 97),(R (R Z3017 u114 114) u126 126)⟩,⟨⟨Z630,Z4154,Z630,Z630⟩,(R u62 Z1509 62),Z2261,Z3427⟩,⟨(R u80 Z822 80),(R Z1796 u97 97),(R u63 Z2402 63),Z3661⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z3683,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,(R u80 Z827 80),(R u34 Z1810 34),(R Z2460 u16 16)⟩,⟨⟨Z305,Z3864,Z305,Z305⟩,(R u82 Z1119 82),Z1985,(R (R (R Z2801 u114 114) u117 117) u126 126)⟩,⟨⟨Z455,Z3975,Z455,Z455⟩,(R (R Z1287 u81 81) u91 91),Z2117,(R Z3093 u59 59)⟩,⟨⟨Z639,Z4165,Z639,Z639⟩,(R u62 Z1519 62),Z2268,Z3456⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3726,(R u65 Z125 65),(R u65 Z125 65)⟩,(R (R Z964 u81 81) u91 91),Z1854,Z2630⟩,⟨⟨Z332,Z3886,Z332,Z332⟩,(R Z1176 u95 95),Z2027,Z2872⟩,⟨⟨Z513,(R (R Z4041 u27 27) u91 91),Z513,Z513⟩,(R u82 Z1331 82),(R u98 Z2160 98),(R u62 Z3194 62)⟩,⟨Z665,(R u63 Z1563 63),(R u125 Z2308 125),Z3517⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3786,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z1009 82),(R u34 Z1906 34),(R Z2670 u50 50)⟩,⟨⟨Z351,Z3919,Z351,Z351⟩,Z1199,Z2051,Z2920⟩,⟨⟨(R Z559 u91 91),Z4070,(R Z559 u91 91),(R Z559 u91 91)⟩,Z1437,(R (R Z2219 u111 111) u123 123),(R u63 (R u62 Z3268 62) 63)⟩,⟨(R Z745 u16 16),(R u34 Z1720 34),(R u62 Z2341 62),Z3582⟩⟩,⟨⟨⟨Z247,Z3830,Z247,Z247⟩,(R (R Z1072 u81 81) u117 117),(R u98 Z1950 98),(R u53 Z2710 53)⟩,⟨⟨Z406,Z3949,Z406,Z406⟩,Z1226,(R Z2086 u33 33),(R u62 Z2971 62)⟩,⟨⟨(R u80 Z608 80),Z4121,(R u80 Z608 80),(R u80 Z608 80)⟩,(R u125 Z1482 125),Z2243,Z3333⟩,⟨(R u80 Z811 80),(R Z1770 u33 33),(R Z2379 u126 126),Z3620⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z3690,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,(R u82 Z906 82),Z1824,(R u80 Z2479 80)⟩,⟨⟨Z309,Z3874,Z309,Z309⟩,Z1129,(R Z2006 u111 111),(R u63 Z2814 63)⟩,⟨⟨Z472,(R (R Z4017 u27 27) u91 91),Z472,Z472⟩,(R u18 Z1297 18),(R u34 Z2128 34),Z3117⟩,⟨Z648,Z1528,Z2272,Z3463⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3738,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 Z972 18),Z1867,(R Z2643 u119 119)⟩,⟨⟨Z336,Z3900,Z336,Z336⟩,(R (R Z1180 u95 95) u119 119),Z2031,Z2881⟩,⟨⟨Z521,(R (R Z4048 u27 27) u91 91),Z521,Z521⟩,Z1394,Z2174,(R u62 (R Z3200 u61 61) 62)⟩,⟨Z669,(R Z1574 u27 27),Z2320,Z3528⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3794,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1023,(R u34 Z1917 34),Z2680⟩,⟨⟨Z369,Z3928,Z369,Z369⟩,Z1203,Z2057,(R (R Z2933 u59 59) u61 61)⟩,⟨⟨(R Z564 u91 91),Z4077,(R Z564 u91 91),(R Z564 u91 91)⟩,(R Z1441 u91 91),Z2224,(R u63 Z3272 63)⟩,⟨(R Z749 u16 16),(R u98 Z1739 98),(R u62 Z2345 62),Z3594⟩⟩,⟨⟨⟨(R Z272 u2 2),Z3835,(R Z272 u2 2),(R Z272 u2 2)⟩,(R u18 Z1081 18),Z1961,(R (R u53 Z2722 53) u61 61)⟩,⟨⟨(R u1 Z423 1),Z3955,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1231,Z2093,(R Z2989 u50 50)⟩,⟨⟨Z621,Z4129,Z621,Z621⟩,Z1500,Z2253,Z3341⟩,⟨(R u80 Z815 80),Z1780,(R u63 Z2390 63),Z3637⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3706,(R u1 Z100 1),(R u1 Z100 1)⟩,Z917,(R u98 Z1829 98),(R (R (R (R Z2537 u81 81) u97 97) u114 114) u117 117)⟩,⟨⟨Z317,Z3878,Z317,Z317⟩,Z1151,Z2011,(R u63 (R u53 Z2821 53) 63)⟩,⟨⟨Z491,Z4028,Z491,Z491⟩,(R u18 Z1306 18),Z2140,(R Z3121 u123 123)⟩,⟨Z653,Z1538,Z2276,Z3488⟩⟩,⟨⟨⟨Z159,Z3758,Z159,Z159⟩,(R u18 Z983 18),Z1880,Z2652⟩,⟨⟨Z343,Z3906,Z343,Z343⟩,Z1185,Z2040,Z2898⟩,⟨⟨(R Z538 u27 27),Z4055,(R Z538 u27 27),(R Z538 u27 27)⟩,Z1412,(R Z2195 u59 59),(R u63 Z3236 63)⟩,⟨(R Z692 u16 16),(R Z1629 u16 16),Z2329,Z3540⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3803,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u53 Z1039 53),(R u98 Z1936 98),Z2691⟩,⟨⟨(R u80 Z381 80),Z3934,(R u80 Z381 80),(R u80 Z381 80)⟩,Z1212,Z2064,(R u125 Z2943 125)⟩,⟨⟨(R Z586 u16 16),Z4108,(R Z586 u16 16),(R Z586 u16 16)⟩,Z1447,Z2230,Z3318⟩,⟨(R (R Z776 u95 95) u111 111),Z1752,Z2357,Z3610⟩⟩,⟨⟨⟨Z288,Z3848,Z288,Z288⟩,(R u18 Z1094 18),Z1968,(R u62 (R u53 Z2755 53) 62)⟩,⟨⟨(R u65 Z440 65),Z3963,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1254,Z2102,(R (R Z3012 u114 114) u126 126)⟩,⟨⟨Z626,Z4137,Z626,Z626⟩,(R u62 Z1504 62),Z2257,Z3397⟩,⟨(R u80 Z819 80),Z1792,(R u63 Z2398 63),Z3644⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z3719,(R u1 Z104 1),(R u1 Z104 1)⟩,(R (R Z941 u17 17) u27 27),(R u98 Z1839 98),(R Z2616 u59 59)⟩,⟨⟨Z328,Z3882,Z328,Z328⟩,Z1156,Z2020,Z2859⟩,⟨⟨(R Z507 u66 66),(R (R Z4035 u27 27) u91 91),(R Z507 u66 66),(R Z507 u66 66)⟩,(R u82 Z1323 82),(R u98 Z2152 98),(R u127 (R u125 Z3163 125) 127)⟩,⟨Z659,(R Z1551 u126 126),(R Z2299 u61 61),Z3495⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3762,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 Z998 82),(R (R Z1901 u97 97) u117 117),Z2656⟩,⟨⟨Z347,Z3914,Z347,Z347⟩,Z1191,Z2044,(R (R Z2909 u119 119) u128 128)⟩,⟨⟨Z545,Z4063,Z545,Z545⟩,(R Z1418 u27 27),Z2205,(R u63 (R (R Z3247 u59 59) u61 61) 63)⟩,⟨(R u80 Z699 80),(R u80 Z1644 80),Z2333,Z3553⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3826,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1052,(R u98 Z1943 98),(R Z2699 u114 114)⟩,⟨⟨Z395,Z3940,Z395,Z395⟩,Z1217,Z2076,(R u125 Z2956 125)⟩,⟨⟨(R Z591 u16 16),Z4114,(R Z591 u16 16),(R Z591 u16 16)⟩,(R Z1470 u61 61),Z2236,Z3324⟩,⟨(R u80 Z807 80),Z1765,Z2368,Z3616⟩⟩,⟨⟨⟨(R Z299 u66 66),Z3859,(R Z299 u66 66),(R Z299 u66 66)⟩,(R u82 Z1109 82),Z1981,(R u62 (R u53 Z2762 53) 62)⟩,⟨⟨(R u65 Z447 65),Z3969,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1271,(R Z2112 u97 97),Z3071⟩,⟨⟨Z631,Z4155,Z631,Z631⟩,(R u62 Z1510 62),Z2262,Z3434⟩,⟨(R u80 Z823 80),Z1799,Z2435,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3684,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u80 Z828 80),(R u34 Z1811 34),(R Z2461 u16 16)⟩,⟨⟨Z306,Z3866,Z306,Z306⟩,(R u82 Z1120 82),Z1991,(R (R (R Z2804 u114 114) u117 117) u126 126)⟩,⟨⟨Z459,Z3977,Z459,Z459⟩,Z1288,(R u34 Z2119 34),(R Z3094 u59 59)⟩,⟨Z645,(R u62 Z1520 62),Z2269,Z3458⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3733,(R u65 Z126 65),(R u65 Z126 65)⟩,(R (R Z967 u81 81) u91 91),(R u53 Z1855 53),Z2636⟩,⟨⟨Z333,Z3895,Z333,Z333⟩,(R (R Z1177 u95 95) u119 119),Z2028,Z2875⟩,⟨⟨Z516,(R (R Z4044 u27 27) u91 91),Z516,Z516⟩,(R u82 Z1332 82),(R u98 Z2161 98),(R u62 Z3197 62)⟩,⟨Z666,(R u63 Z1568 63),Z2309,Z3521⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3787,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z1010 82),(R u34 Z1910 34),(R Z2673 u50 50)⟩,⟨⟨Z353,(R (R Z3923 u27 27) u91 91),Z353,Z353⟩,Z1200,Z2053,Z2921⟩,⟨⟨(R Z561 u91 91),Z4073,(R Z561 u91 91),(R Z561 u91 91)⟩,Z1438,(R (R Z2221 u111 111) u123 123),(R u63 Z3269 63)⟩,⟨(R Z746 u16 16),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2342,Z3586⟩⟩,⟨⟨⟨Z249,Z3831,Z249,Z249⟩,(R (R Z1074 u81 81) u117 117),Z1955,(R u53 Z2712 53)⟩,⟨⟨(R u1 Z417 1),Z3950,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1227,(R Z2088 u33 33),(R u62 Z2972 62)⟩,⟨⟨(R u80 Z610 80),Z4122,(R u80 Z610 80),(R u80 Z610 80)⟩,(R u125 Z1491 125),Z2247,Z3335⟩,⟨(R u80 Z812 80),Z1777,(R Z2380 u126 126),Z3632⟩⟩⟩,⟨⟨⟨⟨Z88,Z3692,Z88,Z88⟩,(R u82 Z907 82),(R u98 Z1826 98),(R (R Z2482 u111 111) u128 128)⟩,⟨⟨Z310,Z3875,Z310,Z310⟩,Z1130,(R (R Z2008 u111 111) u119 119),(R u63 Z2815 63)⟩,⟨⟨Z486,Z4018,Z486,Z486⟩,(R u18 Z1299 18),(R u34 Z2131 34),(R (R Z3118 u123 123) u128 128)⟩,⟨Z650,Z1529,Z2273,Z3464⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3739,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z973 18),(R u53 Z1868 53),(R (R Z2645 u119 119) u123 123)⟩,⟨⟨Z340,(R (R Z3901 u27 27) u91 91),Z340,Z340⟩,(R (R Z1181 u95 95) u119 119),Z2032,Z2883⟩,⟨⟨Z525,Z4050,Z525,Z525⟩,Z1406,Z2179,(R u62 (R Z3201 u61 61) 62)⟩,⟨Z671,Z1606,(R u125 Z2321 125),Z3536⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3799,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u53 Z1027 53),(R u34 Z1918 34),Z2681⟩,⟨⟨(R Z377 u16 16),Z3929,(R Z377 u16 16),(R Z377 u16 16)⟩,Z1205,Z2059,(R (R Z2934 u59 59) u61 61)⟩,⟨⟨Z565,Z4103,Z565,Z565⟩,(R Z1443 u91 91),Z2227,(R u63 Z3273 63)⟩,⟨(R u80 Z751 80),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u62 Z2348 62),Z3595⟩⟩,⟨⟨⟨Z276,Z3837,Z276,Z276⟩,(R u18 Z1087 18),Z1962,(R (R u53 Z2724 53) u61 61)⟩,⟨⟨(R u1 Z424 1),Z3957,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1234,Z2094,Z2994⟩,⟨⟨Z622,Z4130,Z622,Z622⟩,Z1501,Z2254,Z3352⟩,⟨(R u80 Z816 80),Z1789,(R u63 Z2392 63),Z3639⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3708,(R u1 Z101 1),(R u1 Z101 1)⟩,Z924,(R u98 Z1836 98),(R (R (R (R Z2539 u81 81) u97 97) u114 114) u117 117)⟩,⟨⟨Z318,Z3879,Z318,Z318⟩,Z1153,Z2013,(R u63 Z2823 63)⟩,⟨⟨Z497,Z4030,Z497,Z497⟩,(R u82 Z1316 82),(R u98 Z2145 98),(R (R Z3122 u123 123) u128 128)⟩,⟨Z656,Z1540,Z2283,Z3489⟩⟩,⟨⟨⟨(R Z165 u2 2),Z3759,(R Z165 u2 2),(R Z165 u2 2)⟩,(R u18 Z985 18),Z1882,Z2653⟩,⟨⟨Z344,Z3907,Z344,Z344⟩,Z1187,Z2041,Z2904⟩,⟨⟨Z539,Z4056,Z539,Z539⟩,Z1413,(R Z2196 u59 59),(R u63 Z3244 63)⟩,⟨(R Z693 u16 16),(R Z1630 u16 16),Z2330,Z3542⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3806,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u53 Z1043 53),(R u98 Z1937 98),Z2693⟩,⟨⟨(R u80 Z384 80),Z3936,(R u80 Z384 80),(R u80 Z384 80)⟩,Z1213,Z2065,(R u125 Z2944 125)⟩,⟨⟨(R Z587 u16 16),Z4110,(R Z587 u16 16),(R Z587 u16 16)⟩,Z1455,Z2232,Z3319⟩,⟨(R u80 Z804 80),Z1754,Z2359,Z3613⟩⟩,⟨⟨⟨(R Z294 u66 66),Z3849,(R Z294 u66 66),(R Z294 u66 66)⟩,Z1100,Z1970,(R u53 Z2756 53)⟩,⟨⟨(R u65 Z441 65),(R (R Z3964 u27 27) u91 91),(R u65 Z441 65),(R u65 Z441 65)⟩,(R (R Z1256 u17 17) u27 27),Z2103,(R (R Z3013 u114 114) u126 126)⟩,⟨⟨Z627,Z4138,Z627,Z627⟩,Z1506,Z2258,Z3399⟩,⟨(R u80 Z820 80),(R Z1794 u97 97),(R u63 Z2399 63),Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3721,(R u65 Z115 65),(R u65 Z115 65)⟩,Z949,(R u98 Z1841 98),(R Z2619 u59 59)⟩,⟨⟨Z329,Z3883,Z329,Z329⟩,Z1158,Z2021,Z2865⟩,⟨⟨(R Z510 u66 66),(R (R Z4038 u27 27) u91 91),(R Z510 u66 66),(R Z510 u66 66)⟩,(R u82 Z1325 82),(R u98 Z2154 98),(R u127 (R u125 Z3166 125) 127)⟩,⟨Z660,(R Z1552 u126 126),(R Z2300 u61 61),Z3496⟩⟩,⟨⟨⟨Z194,Z3763,Z194,Z194⟩,(R u82 Z999 82),(R (R Z1903 u97 97) u117 117),Z2657⟩,⟨⟨Z348,Z3915,Z348,Z348⟩,Z1192,Z2045,(R (R Z2910 u119 119) u128 128)⟩,⟨⟨Z547,Z4067,Z547,Z547⟩,Z1432,Z2211,(R u63 (R u62 Z3265 62) 63)⟩,⟨Z722,(R u80 Z1646 80),(R u62 Z2335 62),Z3559⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3827,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1057,(R u98 Z1944 98),(R u53 Z2703 53)⟩,⟨⟨(R u80 Z397 80),(R (R Z3944 u27 27) u91 91),(R u80 Z397 80),(R u80 Z397 80)⟩,Z1218,Z2077,(R Z2962 u123 123)⟩,⟨⟨(R u80 Z597 80),Z4115,(R u80 Z597 80),(R u80 Z597 80)⟩,(R Z1471 u61 61),Z2240,Z3325⟩,⟨(R u80 Z808 80),Z1766,Z2370,Z3617⟩⟩,⟨⟨⟨Z300,Z3860,Z300,Z300⟩,(R u82 Z1113 82),Z1982,(R u62 Z2767 62)⟩,⟨⟨(R u65 Z449 65),Z3970,(R u65 Z449 65),(R u65 Z449 65)⟩,(R (R Z1282 u81 81) u91 91),(R Z2114 u97 97),Z3087⟩,⟨⟨Z632,Z4156,Z632,Z632⟩,(R u62 Z1513 62),Z2265,Z3439⟩,⟨(R u80 Z824 80),(R u34 Z1800 34),Z2456,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3686,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u80 Z829 80),(R u34 Z1813 34),(R u80 Z2474 80)⟩,⟨⟨Z307,Z3868,Z307,Z307⟩,(R u82 Z1121 82),Z1997,(R u63 (R u53 Z2808 53) 63)⟩,⟨⟨Z460,Z3978,Z460,Z460⟩,(R u18 Z1290 18),(R u34 Z2122 34),(R Z3096 u59 59)⟩,⟨Z646,Z1521,Z2270,Z3460⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3735,(R u65 Z127 65),(R u65 Z127 65)⟩,(R (R Z969 u81 81) u91 91),(R u53 Z1860 53),(R (R Z2641 u119 119) u123 123)⟩,⟨⟨Z334,Z3896,Z334,Z334⟩,(R Z1178 u119 119),Z2029,Z2878⟩,⟨⟨Z517,(R (R Z4046 u27 27) u91 91),Z517,Z517⟩,(R u82 Z1334 82),Z2166,(R u62 (R Z3198 u61 61) 62)⟩,⟨Z667,(R u63 Z1569 63),(R u125 Z2310 125),Z3524⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3789,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1011 82),(R u34 Z1911 34),Z2678⟩,⟨⟨Z354,Z3924,Z354,Z354⟩,Z1201,Z2054,Z2922⟩,⟨⟨(R Z562 u91 91),Z4075,(R Z562 u91 91),(R Z562 u91 91)⟩,Z1439,(R (R Z2222 u111 111) u123 123),(R u63 Z3270 63)⟩,⟨(R Z747 u16 16),(R u98 Z1735 98),(R u62 Z2343 62),Z3589⟩⟩,⟨⟨⟨Z261,Z3832,Z261,Z261⟩,Z1076,Z1958,(R u53 Z2716 53)⟩,⟨⟨(R u1 Z420 1),Z3951,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1228,(R Z2089 u33 33),(R u62 Z2977 62)⟩,⟨⟨Z615,Z4124,Z615,Z615⟩,(R u125 Z1493 125),Z2250,Z3337⟩,⟨(R u80 Z813 80),Z1778,(R u63 Z2385 63),Z3633⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3697,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u82 Z910 82),(R u98 Z1827 98),Z2488⟩,⟨⟨Z314,Z3876,Z314,Z314⟩,Z1132,(R (R Z2009 u111 111) u119 119),(R u63 (R u53 Z2817 53) 63)⟩,⟨⟨Z488,Z4019,Z488,Z488⟩,(R u18 Z1302 18),(R u34 Z2132 34),(R (R Z3119 u123 123) u128 128)⟩,⟨Z651,Z1532,Z2274,Z3465⟩⟩,⟨⟨⟨Z146,Z3741,Z146,Z146⟩,(R u18 Z974 18),(R u53 Z1872 53),(R (R Z2646 u119 119) u123 123)⟩,⟨⟨Z341,Z3902,Z341,Z341⟩,Z1182,Z2034,Z2884⟩,⟨⟨Z530,Z4053,Z530,Z530⟩,Z1407,(R Z2191 u59 59),(R u63 Z3234 63)⟩,⟨Z680,(R Z1627 u16 16),(R u125 Z2322 125),Z3538⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3800,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u53 Z1032 53),(R u34 Z1922 34),Z2682⟩,⟨⟨(R Z378 u16 16),Z3930,(R Z378 u16 16),(R Z378 u16 16)⟩,Z1210,Z2060,(R (R Z2935 u59 59) u61 61)⟩,⟨⟨Z574,Z4104,Z574,Z574⟩,(R Z1444 u91 91),Z2228,(R u63 Z3274 63)⟩,⟨(R u80 Z752 80),Z1746,(R u62 Z2349 62),Z3596⟩⟩,⟨⟨⟨Z277,Z3840,Z277,Z277⟩,(R u18 Z1088 18),Z1964,(R (R u53 Z2726 53) u61 61)⟩,⟨⟨(R u1 Z426 1),Z3958,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1235,Z2096,Z2995⟩,⟨⟨Z624,Z4131,Z624,Z624⟩,Z1502,Z2255,Z3380⟩,⟨(R u80 Z817 80),Z1790,(R u63 Z2394 63),Z3641⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3716,(R u1 Z102 1),(R u1 Z102 1)⟩,Z936,(R u98 Z1837 98),Z2594⟩,⟨⟨Z320,Z3880,Z320,Z320⟩,Z1154,Z2016,(R u63 Z2824 63)⟩,⟨⟨Z501,Z4032,Z501,Z501⟩,(R u82 Z1319 82),(R u98 Z2148 98),(R Z3123 u128 128)⟩,⟨Z657,(R Z1549 u126 126),Z2285,Z3491⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3760,(R Z188 u66 66),(R Z188 u66 66)⟩,(R u18 Z986 18),Z1893,Z2654⟩,⟨⟨Z345,Z3908,Z345,Z345⟩,Z1188,Z2042,(R (R Z2906 u119 119) u128 128)⟩,⟨⟨Z542,Z4059,Z542,Z542⟩,Z1414,Z2198,(R u63 Z3245 63)⟩,⟨(R Z694 u16 16),(R Z1631 u16 16),Z2331,Z3543⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3808,(R u65 Z232 65),(R u65 Z232 65)⟩,(R Z1044 u17 17),(R u98 Z1938 98),(R Z2696 u114 114)⟩,⟨⟨(R u80 Z387 80),Z3937,(R u80 Z387 80),(R u80 Z387 80)⟩,Z1215,Z2067,Z2946⟩,⟨⟨(R Z588 u16 16),Z4111,(R Z588 u16 16),(R Z588 u16 16)⟩,Z1464,Z2233,Z3321⟩,⟨(R u80 Z805 80),Z1763,Z2362,Z3614⟩⟩,⟨⟨⟨(R Z295 u66 66),Z3854,(R Z295 u66 66),(R Z295 u66 66)⟩,(R u82 Z1103 82),Z1974,(R u53 Z2757 53)⟩,⟨⟨(R u65 Z443 65),Z3965,(R u65 Z443 65),(R u65 Z443 65)⟩,(R (R Z1259 u17 17) u27 27),Z2106,(R (R Z3016 u114 114) u126 126)⟩,⟨⟨Z628,Z4139,Z628,Z628⟩,(R u62 Z1507 62),Z2259,Z3424⟩,⟨(R u80 Z821 80),(R Z1795 u97 97),(R u63 Z2401 63),Z3654⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3722,(R u65 Z117 65),(R u65 Z117 65)⟩,Z950,Z1850,(R Z2620 u59 59)⟩,⟨⟨Z330,Z3884,Z330,Z330⟩,Z1161,Z2025,Z2866⟩,⟨⟨(R Z511 u66 66),(R (R Z4039 u27 27) u91 91),(R Z511 u66 66),(R Z511 u66 66)⟩,(R u82 Z1328 82),(R u98 Z2157 98),(R (R u125 (R Z3175 u117 117) 125) u126 126)⟩,⟨Z663,(R u63 Z1557 63),(R Z2302 u61 61),Z3498⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3764,(R u1 Z199 1),(R u1 Z199 1)⟩,(R u82 Z1000 82),(R (R Z1904 u97 97) u117 117),Z2664⟩,⟨⟨Z349,Z3916,Z349,Z349⟩,Z1196,Z2046,(R Z2911 u128 128)⟩,⟨⟨Z551,Z4068,Z551,Z551⟩,Z1433,(R (R Z2217 u111 111) u123 123),(R u63 (R u62 Z3266 62) 63)⟩,⟨Z724,(R u80 Z1649 80),(R u62 Z2337 62),Z3560⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3828,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1063,(R u98 Z1948 98),(R u53 Z2704 53)⟩,⟨⟨(R u80 Z399 80),Z3945,(R u80 Z399 80),(R u80 Z399 80)⟩,Z1223,Z2080,Z2965⟩,⟨⟨(R u80 Z598 80),Z4118,(R u80 Z598 80),(R u80 Z598 80)⟩,(R Z1473 u61 61),Z2241,Z3327⟩,⟨(R u80 Z809 80),(R Z1768 u33 33),(R Z2376 u126 126),Z3618⟩⟩,⟨⟨⟨Z302,Z3861,Z302,Z302⟩,(R u82 Z1114 82),Z1983,(R u62 Z2768 62)⟩,⟨⟨(R u65 Z450 65),Z3971,(R u65 Z450 65),(R u65 Z450 65)⟩,(R (R Z1283 u81 81) u91 91),(R Z2115 u97 97),Z3091⟩,⟨⟨Z633,Z4162,Z633,Z633⟩,(R u62 Z1515 62),Z2266,Z3445⟩,⟨(R u80 Z825 80),(R u34 Z1801 34),(R Z2458 u16 16),Z3680⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
