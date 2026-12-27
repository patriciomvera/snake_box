import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s2575936 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 1876131) (lf 90119) (lf 90119)) (lf 35736342732825) (lf 9298023808194401697964) (lf 68727597867061)) (node (node (lf 95117487743115) (lf 827459) (lf 95117487743115) (lf 95117487743115)) (lf 92370185240710) (lf 13758980235) (lf 3457297)) (node (lf 46731190542357) (lf 1466419) (lf 14094483606) (lf 3375457)) (node (lf 10537361555) (lf 94298575369917379513745432) (lf 123709823778976) (lf 10200924184))) (node (node (node (lf 1543626759) (lf 15033172014) (lf 1543626759) (lf 1543626759)) (lf 106113677910161) (lf 106115489988768) (lf 1693419988130267192)) (node (node (lf 43432789794823) (lf 835662) (lf 43432789794823) (lf 43432789794823)) (lf 15637749897) (lf 14832738445) (lf 3260709)) (node (lf 10268893331) (lf 8929043885775664726162) (lf 136904298930389) (lf 3244397)) (node (lf 51131384569877) (lf 136901614182553) (lf 1612345848116068390) (lf 10940022812))) (node (node (node (lf 84122371432583) (lf 12214648886) (lf 84122371432583) (lf 84122371432583)) (lf 8265006124671624773776) (lf 1679561) (lf 8389566557)) (node (node (lf 97316511015049) (lf 16644874360) (lf 97316511015049) (lf 97316511015049)) (lf 7315267629) (lf 123709085556881) (lf 3424567)) (node (lf 31337759301641) (lf 12685090997) (lf 1810525) (lf 3539321)) (node (lf 8117288054694580748428) (lf 102816351084699) (lf 1663147) (lf 10940039198))) (node (node (node (lf 5033287691) (lf 138550948364346) (lf 5033287691) (lf 5033287691)) (lf 1417385) (lf 7047028745) (lf 3162371)) (node (lf 1812127763) (lf 1450033) (lf 14564368595) (lf 3227973)) (node (lf 7969714099905612644488) (lf 101167352135830) (lf 139103322218701) (lf 102264245534736)) (node (lf 87971601793174) (lf 106115557187757) (lf 1657386792527724592) (lf 376867)))) (node (node (node (node (lf 1204359) (lf 1335408) (lf 1204359) (lf 1204359)) (lf 53330676293661) (lf 35738222010417) (lf 139104664576213)) (node (node (lf 112710479126669) (lf 1597542) (lf 112710479126669) (lf 112710479126669)) (lf 3825606697) (lf 6241787981) (lf 3522841)) (node (lf 117108525703317) (lf 63225878470707) (lf 66526963769417) (lf 3490145)) (node (lf 102815008776339) (lf 106115288719529) (lf 13060808269526108487714) (lf 10201096216))) (node (node (node (lf 9597689991) (lf 917550) (lf 9597689991) (lf 9597689991)) (lf 106113677893785) (lf 614467) (lf 136905641107641)) (node (node (lf 87420906365063) (lf 16912449614) (lf 87420906365063) (lf 87420906365063)) (lf 10994520700901422022666) (lf 1504246261309030414) (lf 3162411)) (node (lf 100615582834823) (lf 3825639475) (lf 123709622395033) (lf 3441009)) (node (lf 103914654638235) (lf 9150449853405299277976) (lf 62129454243913) (lf 105563585773596))) (node (node (node (lf 110511187370119) (lf 138550679928886) (lf 110511187370119) (lf 110511187370119)) (lf 352291) (lf 1876181) (lf 8389369917)) (node (node (lf 114910844559503) (lf 16241279078) (lf 114910844559503) (lf 114910844559503)) (lf 15906218155) (lf 1522279351784587282) (lf 3211577)) (node (lf 84628054252200188107210760) (lf 16443220149) (lf 12839492372788570325020) (lf 3244411)) (node (lf 8117414157133615890572) (lf 103366643761306) (lf 68727060930637) (lf 105563719991326))) (node (node (node (lf 10403029131) (lf 123158187999296) (lf 10403029131) (lf 10403029131)) (lf 1876141) (lf 13490512009) (lf 3260675)) (node (lf 10134659219) (lf 35737416622121) (lf 14832836821) (lf 3162443)) (node (lf 7969822190145161560200) (lf 1515577) (lf 139103053652125) (lf 9664315408)) (node (lf 1318945) (lf 139100906021045) (lf 7852679219) (lf 12482723875)))) (node (node (node (node (lf 1335435) (lf 16912449571) (lf 1335435) (lf 1335435)) (lf 53330676293649) (lf 1441187618644951072) (lf 9298276040563618513108)) (node (node (lf 1171471) (lf 16241942642) (lf 1171471) (lf 1171471)) (lf 12416524455) (lf 14027432139) (lf 3359007)) (node (lf 1237015) (lf 133602945179827) (lf 16711885013) (lf 3228003)) (node (lf 12550660251) (lf 136901614297257) (lf 893029) (lf 10201374744))) (node (node (node (lf 10134610055) (lf 102266795671606) (lf 10134610055) (lf 10134610055)) (lf 123708011454621) (lf 1663171) (lf 136904768684216)) (node (node (lf 86871016292486) (lf 133055940280416) (lf 86871016292486) (lf 86871016292486)) (lf 12550758539) (lf 62127843434573) (lf 3440943)) (node (lf 10671546515) (lf 7852204085) (lf 14832787611) (lf 3539313)) (node (lf 121506572230805) (lf 4094124059) (lf 128108407095464) (lf 123155772080156))) (node (node (node (lf 110512261177481) (lf 12482887738) (lf 110512261177481) (lf 110512261177481)) (lf 1400995) (lf 56630151012359) (lf 139104664395965)) (node (node (lf 6493974569610265067656) (lf 16643981424) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12684992653) (lf 1990867) (lf 3375425)) (node (lf 101715094462601) (lf 1396146674501828646) (lf 15101304989) (lf 3416479)) (node (lf 1288047087694594062) (lf 35738222026781) (lf 16980484269) (lf 123155906297886))) (node (node (node (lf 13624270987) (lf 12885819456) (lf 13624270987) (lf 13624270987)) (lf 30239724216359) (lf 15638143177) (lf 3350935)) (node (lf 10403111059) (lf 62125695688721) (lf 14832803989) (lf 3440975)) (node (lf 32437673631771) (lf 66524816023607) (lf 1585320401323098144) (lf 9664593936)) (node (lf 53328528793629) (lf 106115557138589) (lf 134156727894226) (lf 548899)))) (node (node (node (node (lf 873787397950750854) (lf 12885426222) (lf 873787397950750854) (lf 873787397950750854)) (lf 123705863954589) (lf 106115288670369) (lf 9298276040562678857908)) (node (node (lf 43433863553039) (lf 16913031292) (lf 43433863553039) (lf 43433863553039)) (lf 11879653513) (lf 14832771277) (lf 3522847)) (node (lf 30238650327059) (lf 133603213631667) (lf 15101272217) (lf 3359079)) (node (lf 1286173) (lf 136901614280857) (lf 1941733) (lf 133051108442136))) (node (node (node (lf 13355901063) (lf 12214452278) (lf 13355901063) (lf 13355901063)) (lf 123708011454609) (lf 11953940565911115726914) (lf 942139)) (node (node (lf 82209907429036952849072136) (lf 917605) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 4094009387) (lf 62127843434513) (lf 3277107)) (node (lf 12282224791) (lf 12416622771) (lf 120960373571738) (lf 3375481)) (node (lf 103914386137229) (lf 11584825526706189451290) (lf 15906660555) (lf 133051376877596))) (node (node (node (lf 1006739467) (lf 12483084346) (lf 1006739467) (lf 1006739467)) (lf 10773348927599370633250) (lf 1646665) (lf 139104597278908)) (node (node (lf 7674638256168252833928) (lf 138555109113976) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1360113478899417126) (lf 1744981) (lf 3506497)) (node (lf 119309428007061) (lf 101717107957927) (lf 14832738461) (lf 86871082516496)) (node (lf 88521357582479) (lf 35738221912093) (lf 62129722695761) (lf 10604118046))) (node (node (node (lf 15944059559947) (lf 639043) (lf 15944059559947) (lf 15944059559947)) (lf 56628003266567) (lf 1663051) (lf 3547567)) (node (lf 14161240211) (lf 106114751766673) (lf 14497235142) (lf 3293523)) (node (lf 87421711769739) (lf 66524816023605) (lf 123709890961569) (lf 85772107743256)) (node (lf 35736342749201) (lf 139101174472861) (lf 2007157) (lf 639011))))) (node (node (node (node (node (lf 155659) (lf 835619) (lf 155659) (lf 155659)) (lf 53328528777241) (lf 9298010295745849426076) (lf 112434676543674628493180980)) (node (node (lf 95118293049483) (lf 1597541) (lf 95118293049483) (lf 95118293049483)) (lf 1384489) (lf 1663115) (lf 3490065)) (node (lf 86321931657363) (lf 32439284441139) (lf 1777753) (lf 3408225)) (node (lf 102814874558603) (lf 106115288719541) (lf 123709555343520) (lf 100065759117336))) (node (node (node (lf 2617368583) (lf 827438) (lf 2617368583) (lf 2617368583)) (lf 123705863954577) (lf 106115221553312) (lf 1693419988130136120)) (node (node (lf 43433863536647) (lf 917582) (lf 43433863536647) (lf 43433863536647)) (lf 1400875) (lf 15906480269) (lf 3309861)) (node (lf 87421443301511) (lf 8929061900174174208146) (lf 123709622493337) (lf 3342701)) (node (lf 85837127663781805736280084) (lf 7084382990303170461848) (lf 1612345298024710182) (lf 10469359644))) (node (node (node (lf 92918464454791) (lf 12214730806) (lf 92918464454791) (lf 92918464454791)) (lf 8265006124671490523280) (lf 1745097) (lf 8389566525)) (node (node (lf 114908697059465) (lf 16912449637) (lf 114908697059465) (lf 114908697059465)) (lf 7315365933) (lf 123709085524113) (lf 3473719)) (node (lf 48929945346057) (lf 12416622741) (lf 53332555767837) (lf 3162491)) (node (lf 8117414157133615939732) (lf 846779546229620890) (lf 15235375275) (lf 10603577374))) (node (node (node (lf 2885902347) (lf 12885450816) (lf 2885902347) (lf 2885902347)) (lf 1482921) (lf 14027399367) (lf 3187075)) (node (lf 3422740499) (lf 35737416622125) (lf 14832804051) (lf 3293509)) (node (lf 7969822190145161576596) (lf 828762948696850582) (lf 123709890863261) (lf 105562780467216)) (node (lf 87971601793166) (lf 106115557187741) (lf 1657386792259289136) (lf 1335342)))) (node (node (node (node (lf 1335431) (lf 16241279011) (lf 1335431) (lf 1335431)) (lf 35736342700049) (lf 1441187618913452080) (lf 139104664576181)) (node (node (lf 112711552966797) (lf 917571) (lf 112711552966797) (lf 112711552966797)) (lf 3288670217) (lf 7315529805) (lf 3244315)) (node (lf 954862087250813074) (lf 63225610002451) (lf 53332287234073) (lf 3514795)) (node (lf 10671579283) (lf 106115288719513) (lf 1089996469384528034) (lf 13087473688))) (node (node (node (lf 10134560903) (lf 16241279022) (lf 10134560903) (lf 10134560903)) (lf 123705863938201) (lf 680003) (lf 136905574121688)) (node (node (lf 79174434898054) (lf 15369764960) (lf 79174434898054) (lf 79174434898054)) (lf 102815948431499) (lf 1504245711217672206) (lf 3244331)) (node (lf 10268893319) (lf 3557187605) (lf 136903761928345) (lf 3457393)) (node (lf 121506840682651) (lf 1531963) (lf 62129454243881) (lf 10469531676))) (node (node (node (lf 110512261111943) (lf 105565599039546) (lf 110512261111943) (lf 110512261111943)) (lf 417827) (lf 1026937276964864194) (lf 14020088509751603462204)) (node (node (lf 97316510998665) (lf 16643981414) (lf 97316510998665) (lf 97316510998665)) (lf 12685025453) (lf 1745107) (lf 3522875)) (node (lf 84122774184073) (lf 16443154581) (lf 15101305045) (lf 3277179)) (node (lf 1302559) (lf 846779546229620890) (lf 68727060930605) (lf 10603749406))) (node (node (node (lf 13624254603) (lf 12885729344) (lf 13624254603) (lf 13624254603)) (lf 1876149) (lf 14564335817) (lf 3285391)) (node (lf 10403094675) (lf 62125695688745) (lf 16443449557) (lf 3244363)) (node (lf 1269787) (lf 35737953558581) (lf 9298167940976408625308) (lf 123154966773776)) (node (lf 18144022470681) (lf 103916399599773) (lf 7718330419) (lf 12483584058)))) (node (node (node (node (lf 1597579) (lf 16912769148) (lf 1597579) (lf 1597579)) (lf 88521357631641) (lf 106115557171377) (lf 9298276040563618513076)) (node (node (lf 43431850270727) (lf 16643981379) (lf 43431850270727) (lf 43431850270727)) (lf 11342766217) (lf 14832738507) (lf 3440927)) (node (lf 17044108140563) (lf 102816485367955) (lf 14564368537) (lf 3260771)) (node (lf 12550627475) (lf 136901614297241) (lf 958565) (lf 15369175064))) (node (node (node (lf 11208351879) (lf 105565330604086) (lf 11208351879) (lf 11208351879)) (lf 106113677861009) (lf 1728707) (lf 1121530463204868280)) (node (node (lf 1187857) (lf 136354475212896) (lf 1187857) (lf 1187857)) (lf 837764100167843978) (lf 53331750412361) (lf 3457327)) (node (lf 12282159251) (lf 4094074901) (lf 14832722075) (lf 3309941)) (node (lf 103914386186381) (lf 3959840811) (lf 1941731) (lf 15369207836))) (node (node (node (lf 900812294115631238) (lf 123157785346106) (lf 900812294115631238) (lf 900812294115631238)) (lf 1466531) (lf 12027736542807803314182) (lf 139104127525053)) (node (node (lf 7674566190327676371080) (lf 16912449648) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 15906349229) (lf 1728659) (lf 3408193)) (node (lf 119309428007063) (lf 1396146674501828630) (lf 16980353237) (lf 3383707)) (node (lf 1288047087694561294) (lf 68723839311931) (lf 15906480301) (lf 10604027934))) (node (node (node (lf 11476885643) (lf 133053792796736) (lf 11476885643) (lf 11476885643)) (lf 56628003282983) (lf 14564270217) (lf 3449251)) (node (lf 12013723795) (lf 62126769446957) (lf 9003002018649834406036) (lf 3457359)) (node (lf 10404224881745549475850) (lf 31339772715033) (lf 1585320401323032608) (lf 133050571571216)) (node (lf 18144022437905) (lf 139101174472885) (lf 134156727894194) (lf 1597475)))) (node (node (node (node (lf 1105927) (lf 548910) (lf 1105927) (lf 1105927)) (lf 88521357598865) (lf 869298094524989600) (lf 2039929)) (node (node (lf 25840603750411) (lf 15033172046) (lf 25840603750411) (lf 25840603750411)) (lf 15637815465) (lf 15906513101) (lf 3178789)) (node (lf 30238650327047) (lf 133602945163411) (lf 16711885001) (lf 3424615)) (node (lf 33537051025421) (lf 106115288604825) (lf 2007269) (lf 136349643374616))) (node (node (node (lf 13356032135) (lf 123157516910646) (lf 13356032135) (lf 13356032135)) (lf 7084274890716363292816) (lf 1646787) (lf 207816020082746)) (node (node (lf 79724190736521) (lf 1876080) (lf 79724190736521) (lf 79724190736521)) (lf 3020251149) (lf 62128917192781) (lf 3309875)) (node (lf 12282159239) (lf 12685058227) (lf 14765670554) (lf 3424633)) (node (lf 121506572181645) (lf 103916399648939) (lf 15906463915) (lf 136349911810076))) (node (node (node (lf 1812045835) (lf 12483166266) (lf 1812045835) (lf 1812045835)) (lf 1384611) (lf 4899528713) (lf 139104060407996)) (node (lf 1204243) (lf 1360113478899417102) (lf 6241853525) (lf 3522881)) (node (lf 119309428072601) (lf 101717107957911) (lf 16980353181) (lf 10939924496)) (node (lf 87421577519247) (lf 68723839311901) (lf 62129722695729) (lf 133051511095326))) (node (node (node (lf 24740957921293) (lf 1597518) (lf 24740957921293) (lf 24740957921293)) (lf 88858040197222780681601030) (lf 43435877294091) (lf 3383707)) (node (lf 14161436819) (lf 106114751733905) (lf 118761350283414) (lf 3391829)) (node (lf 102815008792731) (lf 35737953443865) (lf 123709890896033) (lf 86871619387416)) (node (lf 53328528793617) (lf 139100905971869) (lf 66528306159701) (lf 1335374))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 1335398) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 35736342732817) (lf 9298023808193998979228) (lf 139104933028083)) (node (node (lf 112710479093899) (lf 1876163) (lf 112710479093899) (lf 112710479093899)) (lf 3825541159) (lf 1679437) (lf 3522833)) (node (lf 117108257235091) (lf 30240126951443) (lf 66526963769429) (lf 3440993)) (node (lf 10537361547) (lf 101717107974297) (lf 1013430876934635680) (lf 102264782405656))) (node (node (node (lf 4764852231) (lf 1876014) (lf 4764852231) (lf 4764852231)) (lf 123708011454623) (lf 1597507) (lf 1693419987324829752)) (node (node (lf 43433863667727) (lf 16241279054) (lf 43433863667727) (lf 43433863667727)) (lf 32438747504683) (lf 1504246261309063238) (lf 3326245)) (node (lf 100615985504407) (lf 8929061901273685835922) (lf 136903762026649) (lf 3285391)) (node (lf 85837127663781805736280076) (lf 9150449853405433594024) (lf 1908841) (lf 100066027552796))) (node (node (node (lf 110510650499207) (lf 133053121708086) (lf 110510650499207) (lf 110510650499207)) (lf 1335331) (lf 1876169) (lf 8389501021)) (node (node (lf 97317584773263) (lf 16913309820) (lf 97317584773263) (lf 97317584773263)) (lf 11879686315) (lf 123159329734856) (lf 3506487)) (node (lf 48932092846089) (lf 16443187381) (lf 53332555702301) (lf 3187075)) (node (lf 8117414157133615939724) (lf 103366643826858) (lf 129757540335786) (lf 100066161770526))) (node (node (node (lf 5033517067) (lf 13087801408) (lf 5033517067) (lf 5033517067)) (lf 1876137) (lf 14564270279) (lf 3195139)) (node (lf 3422773267) (lf 26941189365777) (lf 16443416787) (lf 3342661)) (node (lf 7969822186296669536392) (lf 101167352037526) (lf 139103322218653) (lf 9664225296)) (node (lf 87971601760398) (lf 139101174472891) (lf 1990771) (lf 12214255651)))) (node (node (node (node (lf 1597575) (lf 16241680498) (lf 1597575) (lf 1597575)) (lf 53328528744465) (lf 1441187618913452064) (lf 139104933028053)) (node (node (lf 918828891648401546) (lf 1597552) (lf 918828891648401546) (lf 918828891648401546)) (lf 7046897705) (lf 7315628109) (lf 3277083)) (node (lf 954862087519248530) (lf 92487031319405306755432466) (lf 66526963769369) (lf 3539297)) (node (lf 102815008776331) (lf 136902151184567) (lf 827491) (lf 10201186328))) (node (node (node (lf 11208302727) (lf 16643981358) (lf 11208302727) (lf 11208302727)) (lf 106113677893777) (lf 811075) (lf 136905574121656)) (node (node (lf 86871083442314) (lf 15033221216) (lf 86871083442314) (lf 86871083442314)) (lf 12550774955) (lf 1712209) (lf 3309867)) (node (lf 12282175639) (lf 7852171315) (lf 9150593986187708924056) (lf 3482023)) (node (lf 86322065875085) (lf 4094124083) (lf 136904835670185) (lf 13087506460))) (node (node (node (lf 92919001391241) (lf 12482797626) (lf 92919001391241) (lf 92919001391241)) (lf 811043) (lf 1630279) (lf 139104664527069)) (node (node (lf 114910844559501) (lf 16912449638) (lf 114910844559501) (lf 114910844559501)) (lf 11879686285) (lf 16309199059) (lf 3277117)) (node (lf 101715094462613) (lf 9002857885867424759956) (lf 15101305037) (lf 3342715)) (node (lf 17044242358287) (lf 102816283967642) (lf 13429788191944442740780) (lf 13087522846))) (node (node (node (lf 10403045515) (lf 15369502784) (lf 10403045515) (lf 10403045515)) (lf 1026919682631073954) (lf 15638077641) (lf 3293443)) (node (lf 12013707411) (lf 35737416622097) (lf 14564368533) (lf 3342667)) (node (lf 17044376608787) (lf 31339772813337) (lf 1843297) (lf 15369109520)) (node (lf 18144022470673) (lf 139100906021037) (lf 134706483716275) (lf 12885426211)))) (node (node (node (node (lf 1335443) (lf 12214255662) (lf 1335443) (lf 1335443)) (lf 88521357631633) (lf 106115557171361) (lf 9150688575524852891828)) (node (node (lf 25840603766799) (lf 16644595832) (lf 25840603766799) (lf 25840603766799)) (lf 15637749927) (lf 15906480331) (lf 3473695)) (node (lf 30238650343447) (lf 133603213615283) (lf 15101272265) (lf 3309923)) (node (lf 12550627467) (lf 106115288703129) (lf 1876195) (lf 10201382936))) (node (node (node (lf 13355835527) (lf 12214362166) (lf 13355835527) (lf 13355835527)) (lf 123705863905425) (lf 1859779) (lf 1024115)) (node (node (lf 82208726765350394861289480) (lf 138553498501216) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 1417261) (lf 62128917192783) (lf 3506479)) (node (lf 100615985488007) (lf 7852236853) (lf 14161633435) (lf 3342709)) (node (lf 103914654638229) (lf 3959840795) (lf 1941707) (lf 10469818396))) (node (node (node (lf 900812294652502150) (lf 12483076154) (lf 900812294652502150) (lf 900812294652502150)) (lf 1859747) (lf 13490512007) (lf 139104597410012)) (node (node (lf 7674638247921714299016) (lf 136355683172466) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 8707709976289488486540) (lf 16309182611) (lf 3440961)) (node (lf 119307817394325) (lf 1396146674501730326) (lf 14832803997) (lf 83572547584016)) (node (lf 1288046537603203086) (lf 68723570860061) (lf 139104127393965) (lf 15369224222))) (node (node (node (lf 13624369291) (lf 136352327729216) (lf 13624369291) (lf 13624369291)) (lf 30239724199943) (lf 15638012041) (lf 3482023)) (node (lf 14161207443) (lf 62126769446953) (lf 14564352199) (lf 3490127)) (node (lf 10404224882845061103626) (lf 66524279136281) (lf 1585320401054597152) (lf 136349106503696)) (node (lf 35736342749209) (lf 106115557073053) (lf 134156727763122) (lf 1335363)))) (node (node (node (node (lf 1006706695) (lf 1597486) (lf 1006706695) (lf 1006706695)) (lf 106113677910169) (lf 106115490054320) (lf 66527500640313)) (node (node (lf 43432789794827) (lf 827470) (lf 43432789794827) (lf 43432789794827)) (lf 12416524425) (lf 14027432077) (lf 3195173)) (node (lf 87421443301523) (lf 133603213598867) (lf 14564270233) (lf 3506535)) (node (lf 51129237069837) (lf 136902151184553) (lf 1612345848116297798) (lf 138548666662936))) (node (node (node (lf 7305658333200028598407) (lf 12214640694) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 8264866511433774596240) (lf 1679555) (lf 2072701)) (node (node (lf 97316511015053) (lf 16241279077) (lf 97316511015053) (lf 97316511015053)) (lf 7315234859) (lf 62128917192777) (lf 3424565)) (node (lf 6715326495144419672198) (lf 12148170901) (lf 14765605018) (lf 3449251)) (node (lf 121508719730837) (lf 103916399648923) (lf 1859787) (lf 138548935098396))) (node (node (node (lf 1812062219) (lf 133053390143546) (lf 1812062219) (lf 1812062219)) (lf 1417379) (lf 7047159881) (lf 1139544861982818492)) (node (lf 1812111379) (lf 1360113478899384334) (lf 7852499029) (lf 3547567)) (node (lf 119309428007049) (lf 100617327796375) (lf 139103322218709) (lf 9664053264)) (node (lf 720663361889681550) (lf 95509714816837451367415836) (lf 1657386792527921232) (lf 136350046027806))) (node (node (node (lf 42333143965709) (lf 15033172035) (lf 42333143965709) (lf 42333143965709)) (lf 100616656707719) (lf 1486229663507824650) (lf 3211529)) (node (lf 7748434236364146507923) (lf 105564995944616) (lf 14497235094) (lf 3244381)) (node (lf 10671595675) (lf 66524816023593) (lf 123709823844560) (lf 10200834072)) (node (lf 53330676293663) (lf 139100905906333) (lf 66528306159669) (lf 15033720928))))) (node (node (node (node (node (lf 1138823) (lf 917539) (lf 1138823) (lf 1138823)) (lf 53328528777233) (lf 1581121) (lf 136905641320629)) (node (node (lf 95118293082253) (lf 835651) (lf 95118293082253) (lf 95118293082253)) (lf 2751782921) (lf 6241755211) (lf 3424537)) (node (lf 99516339658901) (lf 32439284424723) (lf 53332287332377) (lf 3473761)) (node (lf 12550643867) (lf 136901614297269) (lf 1859683) (lf 105563317338136))) (node (node (node (lf 2617434119) (lf 835630) (lf 2617434119) (lf 2617434119)) (lf 88521223381137) (lf 581699) (lf 136905641238713)) (node (node (lf 87420906365067) (lf 16643981390) (lf 87420906365067) (lf 87420906365067)) (lf 32438747488267) (lf 1504246261309063182) (lf 3162407)) (node (lf 10671562903) (lf 1482805) (lf 136904298930377) (lf 3375473)) (node (lf 85837127663781805736230924) (lf 9150418326558640242840) (lf 66528037642343) (lf 102265050841116))) (node (node (node (lf 92919001325703) (lf 136351656640566) (lf 92919001325703) (lf 92919001325703)) (lf 319523) (lf 1745101) (lf 8389500989)) (node (node (lf 114909770817679) (lf 917606) (lf 114909770817679) (lf 114909770817679)) (lf 12684992683) (lf 114912656949392) (lf 3522871)) (node (lf 84628054252200188107210772) (lf 12685058197) (lf 68725987057693) (lf 3219847)) (node (lf 8117414155484147122316) (lf 103366643826842) (lf 1941613) (lf 102265185058846))) (node (node (node (lf 9597722763) (lf 12885540928) (lf 9597722763) (lf 9597722763)) (lf 1482925) (lf 15638012103) (lf 3227907)) (node (lf 5570256915) (lf 62125695688749) (lf 14295916693) (lf 3162439)) (node (lf 7969822190145161576584) (lf 100617260679318) (lf 139103053717661) (lf 13087408144)) (node (lf 87421510402190) (lf 103916399665309) (lf 7852679267) (lf 12215148598)))) (node (node (node (node (lf 1204363) (lf 16644333688) (lf 1204363) (lf 1204363)) (lf 53330676293657) (lf 1441187618913386528) (lf 139104933028021)) (node (node (lf 918828892453707914) (lf 16241279043) (lf 918828892453707914) (lf 918828892453707914)) (lf 11879653543) (lf 6241755149) (lf 3522845)) (node (lf 954862087519273109) (lf 102816619602099) (lf 15101272277) (lf 3162467)) (node (lf 10671579275) (lf 101717107875993) (lf 860261) (lf 123155503644696))) (node (node (node (lf 13355786375) (lf 16912449582) (lf 13355786375) (lf 13355786375)) (lf 123705863938193) (lf 1630403) (lf 136905573990584)) (node (node (lf 86871083442310) (lf 15033303136) (lf 86871083442310) (lf 86871083442310)) (lf 11611234443) (lf 53331750412365) (lf 3359023)) (node (lf 100615985488019) (lf 4094107701) (lf 14832787659) (lf 3506545)) (node (lf 103914386186389) (lf 4094124075) (lf 136355080077480) (lf 10469621788))) (node (node (node (lf 110511187435657) (lf 13087752250) (lf 110511187435657) (lf 110511187435657)) (lf 1368227) (lf 56630151028807) (lf 139104664527037)) (node (node (lf 114910844690577) (lf 16241279088) (lf 114910844690577) (lf 114910844690577)) (lf 15906250925) (lf 14295916691) (lf 3350935)) (node (lf 119307280507029) (lf 1499191) (lf 16980386013) (lf 3391869)) (node (lf 1288047087694594070) (lf 1548349) (lf 16980484301) (lf 10603839518))) (node (node (node (lf 11476787339) (lf 12885737536) (lf 11476787339) (lf 11476787339)) (lf 1368103) (lf 14027399305) (lf 3326211)) (node (lf 14161191059) (lf 62126769446959) (lf 16443482325) (lf 3359055)) (node (lf 17044376608779) (lf 35737953558553) (lf 1585320401323098192) (lf 9664512016)) (node (lf 35736342749213) (lf 139100906021021) (lf 134706483585203) (lf 12886237248)))) (node (node (node (node (lf 1597587) (lf 12482723886) (lf 1597587) (lf 1597587)) (lf 106113677910173) (lf 106115557105825) (lf 9298262528114529304756)) (node (node (lf 43432789811215) (lf 16912449603) (lf 43432789811215) (lf 43432789811215)) (lf 12416589993) (lf 13758980237) (lf 3490079)) (node (lf 30238247673863) (lf 102816619585683) (lf 16711950553) (lf 3342691)) (node (lf 6862900449933387776138) (lf 136902151184565) (lf 1908965) (lf 10201464856))) (node (node (node (lf 11208417415) (lf 13087719478) (lf 11208417415) (lf 11208417415)) (lf 123708011454617) (lf 696397) (lf 1024059)) (node (node (lf 82209907429036952849072140) (lf 835685) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 3288703019) (lf 53331750412305) (lf 3522863)) (node (lf 10671546503) (lf 93091568025198314593337364) (lf 14765670602) (lf 3252619)) (node (lf 121508719763613) (lf 3959775259) (lf 1941675) (lf 10469900316))) (node (node (node (lf 1138699) (lf 15369453626) (lf 1138699) (lf 1138699)) (lf 368681) (lf 109964519030918) (lf 139104597409980)) (node (node (lf 7674638256168252850312) (lf 138554706460786) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 26941189349415) (lf 16309182611) (lf 3473729)) (node (lf 101715094446217) (lf 1396146124410372118) (lf 16980353229) (lf 85771570872336)) (node (lf 88521357615255) (lf 35738221977629) (lf 1135037413527748780) (lf 10604036126))) (node (node (node (lf 13624500363) (lf 138551351017536) (lf 13624500363) (lf 13624500363)) (lf 56628540203047) (lf 8560262142083443769480) (lf 3514795)) (node (lf 12013756563) (lf 62126769446929) (lf 14564352151) (lf 3539279)) (node (lf 87421711769747) (lf 35737953542169) (lf 123709890961617) (lf 138548129792016)) (node (lf 53328528793625) (lf 139101174472877) (lf 133605831098546) (lf 1597603)))) (node (node (node (node (lf 2617319431) (lf 639022) (lf 2617319431) (lf 2617319431)) (lf 123705863954585) (lf 106115490054304) (lf 1693419988130267224)) (node (node (lf 25840603750407) (lf 1876046) (lf 25840603750407) (lf 25840603750407)) (lf 15637881001) (lf 15906611405) (lf 3227941)) (node (lf 100615582834835) (lf 6863008549520194945170) (lf 16711884953) (lf 3539303)) (node (lf 51131384569883) (lf 136902151184537) (lf 1612345848116297766) (lf 86871887822876))) (node (node (node (lf 9740205152083657170950) (lf 15369420854) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 8265006124671624773784) (lf 1745091) (lf 8389566573)) (node (node (lf 114908697059469) (lf 16242221170) (lf 114908697059469) (lf 114908697059469)) (lf 4094042157) (lf 62128917192721) (lf 3359031)) (node (lf 1253401) (lf 16443154611) (lf 14094516378) (lf 3506553)) (node (lf 6936696433977169445004) (lf 103916399583387) (lf 1859755) (lf 10603487262))) (node (node (node (lf 2885804043) (lf 136351925076026) (lf 2885804043) (lf 2885804043)) (lf 1482915) (lf 5973286921) (lf 1139544861982818492)) (node (lf 3422724115) (lf 1360112928808026126) (lf 102762974726248130400632852) (lf 3178821)) (node (lf 6789122479188201341064) (lf 101167352135846) (lf 123709890928797) (lf 100065222246416)) (node (lf 720663361889681550) (lf 106115557187765) (lf 1657386792527921200) (lf 138549069316126))) (node (node (node (lf 86321394720907) (lf 15033983072) (lf 86321394720907) (lf 86321394720907)) (lf 100066833784994) (lf 1679563) (lf 3326217)) (node (lf 29139004497941) (lf 97318323159184) (lf 14497136790) (lf 3318163)) (node (lf 102814874558611) (lf 66524816023577) (lf 123709823844512) (lf 10939990040)) (node (lf 18143888220177) (lf 7084401006900703232156) (lf 68727597867093) (lf 1335397))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x208246dc4d109f1 0x173246ec76b05e2 0xbdc40c48df8b22 0xbbc3b148e185e2) (w 0x1292470c8e10eba 0x10b42ce48e3896a 0x9342cf48e5884e 0x11ac22548e7848e)) (q (w 0x23ae47085e291d3 0x1c62476c09505b5 0x1d4c34847198ea6 0x73c478c6d111df) (w 0x23d639e86b091e7 0x169c45948f78e36 0x14343ca48f9915a 0x23f63a986d091f7))) (q (q (w 0x2344457850d0f2d 0x1b6e33c86da91ff 0x23ee46588fb1159 0x1a5c20886770db1) (w 0x240e0b583c69203 0x1b54482c73d0e75 0x1ca2484c621120f 0x14b2485c73b0e7a)) (q (w 0x1474225490d88d6 0x24463a986ae921f 0x244e39d873d0e09 0x245e31189158aea) (w 0x187a48cc1fd0ae9 0x23bc380491b8b4e 0x188a48fc1d3123b 0x1c0239dc6730e76)))) (q (q (q (w 0x1bfc35149218ea6 0x248e21c82590dc6 0x1aba492c29106c1 0xda41b048fd91fa) (w 0x24a62688536924f 0x1c9a495c49111d1 0x3dc2fb492d8ea6 0x1a6633c8698925f)) (q (w 0x1a7c390c7370e41 0x1c8437049318b9a 0x1a0a2e6c4390b9a 0x9dc16c46838e16) (w 0x24ce48887268e43 0x1a5249ac2ef0821 0x1eda49bc6b30e5a 0x4ac27f493987a2))) (q (q (w 0x23ae2d388ea9277 0x24f60fe81f90ed5 0x15d449fc61d0bc5 0x1b4438087270822) (w 0x94c18e80189283 0x251609c81e69287 0x18624a3c37106a1 0x11ac27f4949868a)) (q (w 0x24dc0e8494b88c6 0x7441e78902929b 0x19d43688695081a 0x19ee35786b30cf6) (w 0x1abe0fb811503a5 0x195a481c339063d 0x7924a7c2c70592 0x153c43b4951844a))))) (q (q (q (q (w 0xfe40e2495390d2 0x1604270892a92ab 0x255e29e853b0afe 0x74a4acc51f0c61) (w 0x2576207895b91e2 0x257e43b83e310c1 0x160a4b0c39504d9 0xfbc42549638a52)) (q (w 0xf1a4afc95f07f2 0x49c0f0496587de 0x25a609381e492cf 0x259a4b5c9670f85) (w 0x14740b0496d843e 0xfe43ef496f824e 0x1c2c38449718f92 0x15cc4bac6d912e7))) (q (q (w 0x1bce39686f292ef 0x1ad437ac70b0de9 0x19ce33986c092f3 0x624bdc91d0ae5) (w 0x213c3f58181030a 0x25dc207497d830e 0x204c44c801892ef 0x21943f7801892ff)) (q (w 0x1ff443f80188fdf 0x213c3f580188ffb 0x260616584028fd7 0x15fa4c1c41f0846) (w 0x157422549858a32 0xb3c21049878ac2 0x25824c4c3f70cb6 0x144c48749618736)))) (q (q (q (w 0x1ace33a86b2921f 0x259a4c5c6d705ba 0x5c0cb498d843a 0x200400c498f8026) (w 0x62c0c780189003 0x10c421985369323 0x26563a986be9327 0x1b424cbc9070c45)) (q (w 0x266e1aa8999932a 0xd54362c6770d89 0x166c32a499d8d2e 0x24b4348499f8b32) (w 0x268633986928d23 0x268e2f186790e61 0x1b1634b86c506ad 0x1f9e41b87e70031))) (q (q (w 0x112a4d2c6790d6d 0x1d443a749a78aae 0x26a633b86968e9f 0x9b24d5c51f0c5d) (w 0xdc445949ad852a 0x25824d7c83b10d2 0xf841f288c51026 0xb7433b86b49363)) (q (w 0x19ac35c46778d2e 0x10e2335c6a1061a 0x94c1e246978dbe 0x166c32b46b984a2) (w 0x1ae44b089b38b32 0x2314409826c8d73 0xe541cd86b91027 0x96433886a48d73)))))) (q (q (q (q (q (w 0x1a9608e81e08ce3 0x181431749618312 0x107416283c4936b 0x181c4d649b787c2) (w 0x93c31786310b36 0x26e62cd85f2935b 0xf941e349bb8b2a 0x26fe4888700937b)) (q (w 0x25d420749c185ba 0x27160c881e69387 0xd9a4e3c4d309f9 0x14024e4c24f04a6) (w 0x9624e5c42f0866 0x18142f949319262 0x273e4c5840e939b 0x1bba4e8c18b03c1))) (q (q (w 0x274e38087538ea6 0x181431549d58952 0x2766379869493af 0x23d436049db8952) (w 0x23d628b86308d83 0xd1c27881bd0219 0x1cf437849dd81d2 0x3ac0d7810c93bf)) (q (w 0x1f6c18c87c693c3 0x278e3ef86350c6e 0x27961e983d10f79 0x279e42c83d10f69) (w 0x27a63dc83d110b9 0x27ae3d183db105d 0x74a4f6c5a70b41 0x207400c49ef9202)))) (q (q (q (w 0x272400c49f18fc6 0x6c408649c99396 0x620d8c0eb09e2 0x4323fdc87b0ff6) (w 0x15640e049f3867a 0x16542cd85f093eb 0xb7449b81d293ef 0x144c26784fc93f3)) (q (w 0x27f6127828093f7 0x27fe2cb859b0c59 0x280608f831706c1 0x178c501c6750e55) (w 0x98413383a6940b 0x28261768410940f 0x782499c9330bbd 0x28360938a0b8426))) (q (q (w 0x283e13082670749 0x2846217843309f5 0x11da509c4cb0895 0xd042014a15853e) (w 0x4dc0988018942f 0xce41a083c69433 0x287610b81e09437 0x198250fc6c105bd)) (q (w 0x964002869b0e8a 0x17ee2fd86229443 0x432511c50d0c45 0x23f42074a2589da) (w 0x19840024a2785b6 0x62c3fe46618cc6 0xdbc1b8879a8cc7 0x9fe127827e9453))))) (q (q (q (q (w 0x14ea515c3711031 0x19e43654a2d8322 0x1b2e1ba86228cf3 0x168a511c3751445) (w 0x16542c545a384ee 0x4dc3fe458b84aa 0x12fc17885e2945f 0x28ce2d386249463)) (q (w 0x1b5a377c92d0ddd 0x104433ac72b0cea 0xdc43e4472b8bc2 0x1cc03781e2925b) (w 0x154e2a989a6946b 0x24cc16d49a78a6e 0x64c269853e9267 0x28e62758614946f))) (q (q (w 0x28ee206899906a5 0x5c487812109f5 0x28fe19f8658947b 0x1852520c1930a75) (w 0x290e32d86550692 0x196a522c2fb01a1 0x29261e78a478b8e 0x14fa525c4ef0cb5)) (q (w 0x1ba2526c4310866 0x8940f046e98e8a 0x29460c5897e949f 0x1dc2529c3e50cb1) (w 0xbbc52ac82905da 0x29564708a5494af 0x14fa52cc37510e9 0x1cf438d4a5b89a2)))) (q (q (q (w 0x249649289fc94bb 0x15f252fc54d0895 0x1ea2530c50f0a96 0xec28043d587aa) (w 0x13a42254a63806e 0x299e23284fc94cb 0x112a534c50f09fd 0x14d42804a6b89d6)) (q (w 0x143c28a844a94db 0x20ca538c4fd14df 0x29ce1b4837506ca 0x13f253ac2190b01) (w 0x149c2254a778a6a 0x29ee13083a894f3 0x185a53eca6f09fd 0x29fe3158631068a))) (q (q (w 0x18c2540c54b14bd 0x16c2541c3690b4a 0x2a16315862f053e 0x14fa543c29b0c61) (w 0x268c35b4a898906 0x268e14889fc8d6f 0x62545c92506cd 0x10823bfc78b0efe)) (q (w 0xbfc546c4230682 0x107a547c26304ce 0x240c18f8a918676 0xc0c1838a209527) (w 0x19441a486188607 0x20c1fa81be952b 0x13f4271857e8107 0x96e12d8018952f))))))) (q (q (q (q (q (q (w 0x108420f8297074d 0x18ac2cd8a7e874f 0x2a6e05381e29533 0xd9a54ec5870be5) (w 0x12642bf4a9f8632 0xda41af4aa18b06 0x2a9618c83cc9547 0x98c1c1828106bd)) (q (w 0x2a9e1f083c88503 0x2aa621182cb083d 0x2aae2c0846b0afd 0x18aa556c4eb0ca9) (w 0x88c0f14aaf8b5a 0x270c2b84ab1814e 0x2ace25f85749387 0x13f255ac70b0e5d))) (q (q (w 0x11fc29e4ab789a2 0x243c49d4ab98aae 0x2aee27785f09277 0x18aa55ec54f0cb1) (w 0x18ba55fc5ad0a36 0x1402560c62b053e 0x26642084a6794ce 0x19ae33582589333)) (q (w 0x233a561c32d0bd2 0x15c2562c63909a2 0x5ac2a081cf123a 0x2b1e2688a5b0a6e) (w 0x2b2629f84930a75 0x2b2e07b83bd032d 0x1602566c3190bed 0x13f2567c2390982)))) (q (q (q (w 0x26840e94ad18a2e 0xf6c2064ad386a6 0xcfc2f7861495ab 0x265e4cb840c95af) (w 0x15f42bf822f098d 0xf1a56cc4470886 0x8a420f4adb8322 0x14a4291844a95bb)) (q (w 0x14862908a7895bf 0x29e619f83490789 0x744570c91d0ae9 0x2b9604b84b715c7) (w 0x1892573c171039d 0x24562d3850d122a 0x1de2509c4311425 0x792574c75503da))) (q (q (w 0x2ad43844aeb8436 0x2bb60be81e2956b 0x2bbe31a84d11055 0x776053821b03b9) (w 0x2bc62ba89d30949 0x73a579c9a106a5 0x12d42ee4af595c2 0x2be61588aa495ef)) (q (w 0x108a57dc4b30ae9 0xa3c4fe4afd85f6 0x2c061fc841e95ff 0xd92581c1f70f01) (w 0x2b72582c27d071e 0x3543ae4b0787c6 0x1b9637284389613 0x1afa585c04102bd))))) (q (q (q (q (w 0x24740e746bf9242 0x246c48585dc9243 0x2c3641388290b4e 0x2c3e38686db15a9) (w 0x13f2363c6dd0d8d 0x2c32588c4f90072 0x15ba586c829096a 0x107a589c5dd156a)) (q (w 0x115c27c4b15846e 0xe41b24b179622 0xe443184b198076 0x2c7625a85e09637) (w 0x13f258fc5170af9 0xdc4fe4b218a06 0x14da591c35f06c2 0x1e0224ac49f092a))) (q (q (w 0x1d1436f4b25846a 0x167236fc4390e1e 0xa5c1b2470f8b4e 0x2ca61c4835e964f) (w 0x10e2595c0f506c1 0x181432a46e18dc2 0x2c0e58187c2965b 0x1f8c00c8a190242)) (q (w 0x4445634a19903a 0x115c4c885010f86 0x207458b85030fc6 0x45454f88148fc7) (w 0x6443e18ac70222 0x1f8c31b8a63102e 0x80c40e8b170a06 0x207458b851f0f02)))) (q (q (q (w 0x15642a987a3105e 0x112c564847f0a6e 0x2c5a3f1c825103a 0x20743f188210a2e) (w 0x11fc2a685368fc7 0x2b1e14a85b09323 0x13e4280812d0a59 0x10e63718438965f)) (q (w 0x1a8c2ce86ff089e 0xa242f882590b0e 0x178c2fc85ff0c02 0x1c74397891b0c4a) (w 0x172c384870b0e7e 0x12d42d38b130ade 0x1c2623f85368dc7 0x2c5c28186e30a82))) (q (q (w 0x1f8440d8821103e 0x112c24288271046 0x20b44148825103a 0xcfc30c44858fc6) (w 0xd92371c5f10bee 0x2644242470b94c6 0x1216412881d0896 0x10323f1c2251541)) (q (w 0x269a598c37f0402 0x112c242882f08fe 0xd82242c825103a 0x2cce18c812d0716) (w 0x187a59ac2c10b99 0x17e42b78b379226 0x2ce632d86570a82 0x143427e81210f01)))))) (q (q (q (q (q (w 0x274c2b94b3b8a06 0x25c59fc4a7167b 0x2d0623c84b703f6 0x14da4eac9d50ae9) (w 0x65429f4b4389d2 0x2d1e40e8b16968b 0x14da5a4c48509d6 0x13a42f88b4b8b7a)) (q (w 0x12165a38b49090a 0x20a2587cb0f0ae1 0x1c6a5a3c8270e1e 0x2d1c471871b93be) (w 0xf8c1e349df9052 0x19525a6c17b1693 0x1b40f24b4f930e 0x25c0e84b5183c2))) (q (q (w 0x2d5622684a896a7 0x7425abc36f0821 0x12124edc09713b6 0xe343174b5989a2) (w 0x162e21a858a96b7 0xc8a4f9c0ed13e5 0x166c308432384a6 0x18562cd86148c23)) (q (w 0xc8230bc59b0c2d 0x944159432184a6 0xc9612983248567 0x184a22bc42f08ad) (w 0x94c18f46138b36 0x25262cd8948863f 0x24aa30cc59b0c31 0x165c2d7492b8862)))) (q (q (q (w 0x16c62cb85b08b5f 0x240a2ebc5990bad 0x101c52a490384a6 0x28e62cd8a3894ab) (w 0x2a5256bc59b15ad 0x164c3014a9589de 0x114e21384528c07 0xaa223ec42908f9)) (q (w 0x92c18642a98492 0x9ee123827a861b 0x1622215c42b0991 0x4844fd44c9849a) (w 0x27ee0948b048b13 0x2a4a35cc9b10d71 0xdfc53949b184a6 0xa0612f828094e7))) (q (q (w 0x2b0a549c55f15b1 0x19b40024ac38b26 0x19be33780048cdb 0x12332c6650009) (w 0x19a400246678cce 0x19a634d8258800b 0x96234dc69d04b1 0x1a8412c469d8d3e)) (q (w 0x96635182588d3f 0x137a19bc6bd066d 0x1d2431d44df8df6 0x1a8e3a5863a8d43) (w 0x18ea35ec74d0c75 0x1d4426f463b8e86 0x1a1e39e868689bf 0x1a0219bc73d066d))))) (q (q (q (q (w 0x1b7434246818e5a 0x1a2636e86888d0b 0x1b9a347c6dd0d1d 0x1d1435346dd8e8a) (w 0x1aa63a286a88d4f 0x199231dc7450c75 0x1d1c34d46658e8e 0x1b9e39b87108d37)) (q (w 0x1a72333c7370ccd 0x1cdc370469d8e6e 0x1bee39287128dc3 0x1a7a002c7250009) (w 0x1bfc37c469f8e4a 0x19b637f866c8df3 0x19fa21cc6ff0871 0x1b3c337467f8d9e))) (q (q (w 0x93e12780188cdf 0x6212fc25f0031 0x91400c425584aa 0x9461288018848b) (w 0x62129c2530031 0x1fd400c425d84ba 0x1bfe3ff80188d9f 0x62388c7c10031)) (q (w 0x203400c4713900a 0x1cb640480188e4b 0x6239bc7a10031 0x1d6c00c473d901e) (w 0x2e005826c8033 0x9b2008c01104d9 0x1fdc1364015802a 0x163421684c884db)))) (q (q (q (w 0x163644288008993 0x2a523a1c4e515ad 0x10d412a47458b36 0x9163f9824484ab) (w 0x1bfa367c4250d9d 0x221413646ff9106 0x1c463e6871084db 0x1c92389c8890e25)) (q (w 0x223439647259122 0x1cde3d687368e5b 0x6239ec8950e79 0x92c56140198ece) (w 0x1d260fd8ae48e8f 0x27f23a5c35b1205 0xcc1b3474d805a 0x4400582528ea3))) (q (q (w 0x1e861e8840c8eb7 0x2a2a3e0c37f0821 0x17823f9c00901ea 0x19b435d47f58cea) (w 0x1ffe2718aba8fef 0x20062f984e50bed 0x12ac402c9d903a1 0x23844f5840e9013)) (q (w 0x203e1fa8420901b 0x42a441ca030bc1 0x7040e280e9068e 0x19bc38b40e983c2) (w 0x13041178580910b 0x1fd42074a958ac6 0x241e48386248feb 0x2c4f84abb8822)))))))) (q (q (q (q (q (q (q (w 0x74a561c011002a 0x20142534ad78d32 0x2a761808a9c900b 0x2b6618d812f06c1) (w 0xd7a572c3e50cb5 0x7b44ed4b05851e 0x24c22884a896bb 0x2d7e22684a48127)) (q (w 0x2074412854b0895 0xe5c1ce8ac296c3 0x2d7c27c4b63904a 0x2d9608884fe96bf) (w 0x7925b3c5c70bb9 0x3c44f84b698152 0x1d45b5c4fd1622 0x132c5b6c5370a76))) (q (q (w 0x2074412844b16df 0x2094225850f16c2 0x87c4b44b61903a 0x2dce17f841c96e3) (w 0x2dd651e812b13e1 0x248e2e585c91245 0x108c20f82cb05fd 0x2de6287857e96ef)) (q (w 0x178a5bdc60d0ca9 0x18c25bec4110cea 0xe2417f4b7f871a 0x1fce07d87f29703) (w 0x206447087c10f01 0x1f060f482310456 0x1f025c1c3490c29 0xe2c56e47c1845e)))) (q (q (q (w 0x2e1e01a8500970b 0x2e0e32a8b830cb5 0x270a561c8251585 0x942294b898412) (w 0x2e2e09384fc804b 0x2e362b385690895 0x2ab25c7c2a102cd 0x1032556cb8309d2)) (q (w 0x2cec4f84b91841e 0xe6c1ca8ac29727 0x2e5e09384fe972b 0x9625380250949) (w 0x180a5ccc12703bd 0x17c25cdc6250662 0x187a5cec4eb099a 0x182c2f94b9b9736))) (q (q (w 0xfcc17d8ac2973f 0x1d744c4841f0846 0x7a410482071032 0x1b8437e85489743) (w 0x2e961f880109747 0x12a4252806108f9 0x2e9e24b80d280c3 0x2e8440c8b950f01)) (q (w 0x2c0a5cac2090406 0x286650c81370256 0x17742f1848d1669 0x208c4148b038b4e) (w 0x13fa59ac82d1036 0x13445b64ba1889a 0x296c0c2856a96db 0x10344ba85709753))))) (q (q (q (q (w 0x11042218ba89757 0x2ea626884850906 0x13ea5d6c2c70565 0x2e543d14b7596ea) (w 0x2ebe0c28a5a972b 0x2a225d8c12d156d 0x18e440b8a89832a 0x2ed6241853c9767)) (q (w 0x27cc0b24bb7832a 0x2eee1f283c89773 0x1d145dec187078d 0x110422185f50ad6) (w 0x18dc40b84850632 0xf445c44bbf905e 0x2f061a486189713 0x11345e1c1110a01))) (q (q (w 0x2f1e5788af5178b 0x11e43d187c303e2 0x14dc0b581870322 0x2e542ba4bc98a76) (w 0x1cbc32c897307de 0x174458685dd0bf2 0x169c25a8b830b8e 0x132c4168829104e)) (q (w 0x205c41484b51792 0x20ac31a882f0c72 0x1c9c59a8572961b 0x129437987530e0e) (w 0x7c409584fb089a 0x209c3d187c313e2 0x61c0c8819308f2 0x20a425a853b0a6e)))) (q (q (q (w 0xcec1904b35976e 0xf345e4c3c9172b 0x2f3622a84fe9797 0x209440e85cf0896) (w 0x27c42818635105e 0x20ac31c8817176e 0x132c4f8812b1486 0x14343c08b3509a6)) (q (w 0x2c3428185090a0a 0x18e44178817176e 0x20b4412882b0c6a 0x4dc57a87c29487) (w 0x286441489f1096a 0x1194280811101e2 0x2c360b58503090a 0x196a59ac4b51051))) (q (q (w 0x1d45864bcf877a 0x13445b6853b0a6e 0x10dc5cd4a439486 0x19c4391873511be) (w 0x189416082890662 0x280c48285e31236 0x15bc58987070e0a 0x25ec0e744378b4e)) (q (w 0x1f0c0b881f10e47 0x13f43c08111024e 0x12d421b85030a1a 0x156c41387a31052) (w 0x18dc415882f09a2 0x15043f088230c72 0xf94515827a8e6b 0x11443348b390d4e)))))) (q (q (q (q (q (w 0x167c16085c70512 0x178c2ee8625168e 0x246c2d385e70bfa 0x20bc3f08823104e) (w 0x241441484b50c6a 0x1c1c38287191406 0x12d413dc56f0e02 0x20945ba42899052)) (q (w 0xb0422a8b928583 0xa24281850d0f02 0x150413d42899766 0x9ee41484b51056) (w 0xb060f481f112d5 0x1714158893b13e1 0x162c2d385dd0b8e 0x280c412881d104e))) (q (q (w 0x150416085730e0e 0x169c5b385c488a3 0x27c4413858b0562 0x1c1c501845108aa) (w 0x14343c082c10ae6 0x134c297853104f6 0x1e8c41484b50512 0x20bc2a985570ab6)) (q (w 0x209440e882b0c6a 0x290c39a88170a82 0x250c1e6427b905a 0xdd41a9428988aa) (w 0xb061808319102a 0x1e04228c3751229 0x13e4280851d1432 0x296c23c89df089a)))) (q (q (q (w 0x1b8c2b58587030e 0x2ea42208443104e 0x20945df8815090a 0x12d4268856d105a) (w 0x246c41345fd9052 0x241416085f50bf2 0x1e0438687050d8e 0x140c28e81110ade)) (q (w 0x12d42a084f90a02 0x1f8441184368583 0x10de4148827096a 0x654353c48314b5) (w 0x115421b8b3b13e2 0x17f431e85530582 0x9ec2f284d11052 0x290c2a08735102e))) (q (q (w 0x9ee4168825103a 0xb0615881830791 0x206221bc0f706c1 0x27ac59845fd901a) (w 0x8142fe47358f46 0x17f63ae87a31032 0x20642fe87351649 0x27740b445fd8f82)) (q (w 0x1f0a39ac41f02ce 0x1f060b5819116ba 0x20361f082ad0791 0x172625885c90bb9) (w 0x208e41786351055 0x14542318aef09f1 0x1454417858316b2 0x9ec410882316b2))))) (q (q (q (q (w 0x25ae0ca8b6a91bf 0x13e42c3844d168d 0x20b441284d10dc6 0x1b4438c897b8886) (w 0x145446f88290bfa 0x2084416882316b2 0x11e429e45fd84f6 0x1a4c52e897a93bb)) (q (w 0x134427e811103a6 0x8e43e1875d012e 0x145446f81e9044a 0x20842fe882316b2) (w 0x111c5c145fd84f6 0x2aac2c08b610936 0x9ec41085fd0a9e 0x237e2e78b829047))) (q (q (w 0x20845b084470bfa 0x5ac5a9497b84f6 0xcfc10f83c70f86 0xdfc55e87810c2a) (w 0x1a642078411079e 0x23842f087310db6 0x9ec410882d1032 0x277e3ae85fd03d2)) (q (w 0x20ac4ef8639102d 0x98c1a28b7293bf 0xf942e88abd0c2a 0x171c4ef8639102e) (w 0x110c411882b1706 0x15f42618829095a 0x20844bd85fd0a2a 0x20842fe854f04f6)))) (q (q (q (w 0xc641af482384f6 0x14545b6882292f7 0x9ec410882316b2 0x9ec41085fd0a9e) (w 0x15642aa844a84f7 0x115409b84fe8aab 0x17f62418a1313e2 0x18603086e90d2d)) (q (w 0x14f455c84d30bf9 0x10722fec8250a76 0x4c44f84823871a 0x78c01880a713bf) (w 0xce41914a1983c2 0x2f32515c36706ca 0xc8422581390a36 0xcec07d860d13e2))) (q (q (w 0x16d41e483cd0caa 0x14f4412881d0b82 0x64455c8bb70a76 0x277c27e4a4384f6) (w 0x2d524efcbb31622 0x2bbe0f384ff0122 0x1714586c6530791 0x2bbc09b89f10562)) (q (w 0x20bc4ef852f09a6 0x18e440b81910c6a 0x154c59a858b0a36 0x18d4417881d104a) (w 0x1d724efc7531056 0x15cc0f482071432 0x2cd43d189df0e02 0x64452185410ab6))))))) (q (q (q (q (q (q (w 0x18d431c882f102e 0x2084415827b0f86 0x146c288844a93bf 0x286603982b28a23) (w 0x149629585250895 0x23a2521c39f0845 0x2d7a474c4e90932 0x18ba592c4790a5e)) (q (w 0x173c2254b318c2e 0xe7c3184b398cb6 0x2e40a181d29677 0x2d1e0c0853a8287) (w 0x196a5aac3d3081d 0xe1c3164b5d87f2 0xfb432d4b5f8c1e 0xfa432c4b678ba2))) (q (q (w 0xefc2e24b738c1e 0x11fc55c85cf0cb6 0xf2407b832096eb 0x16dc3278b93878a) (w 0x25c068875c9767 0x256c2064bbf8122 0x23c11f8bbf03fa 0x2ecc32d83cf07de)) (q (w 0x20643c08815022a 0xe841c88297053a 0x16b4318836916c6 0x2b045db8b750896) (w 0x2d9c5b98ac316de 0x9ec0e58825103a 0x20bc31c88170b16 0x256e410882b0c6a)))) (q (q (q (w 0x2dbe2d285dd1051 0x24404b808f1611 0xb840e982ad0562 0x171c2f181110b8a) (w 0x11b45b7882909fe 0x2c262d2846708ea 0x8fc40a8bbf0d5d 0xe4414b829d0f02)) (q (w 0x2b0c5b1808f0742 0x19342e282ad0562 0x2c2431586310c1e 0x1a643a98a03164a) (w 0x15cc38687010e0e 0x156c59a87a303e2 0x256c2a085530aae 0x2084412881d0b16))) (q (q (w 0x18e440b89df0396 0x9ec4158635105e 0x256e2c58b749043 0x9ec412881d0a22) (w 0x277c28d855293bf 0x18e441788171042 0x9ec412881d0c6a 0x11b453f48219056)) (q (w 0x75c2fe49df8886 0x2b0e04b89ee8bfb 0x2d8c3e1881911c2 0x1d7408885fd06d2) (w 0x11b4261894b0c62 0x7a4414895b16c2 0x153c5b3857f0afa 0x18d431c882f102e))))) (q (q (q (q (w 0x145c410827b1056 0xd9a2fec27b1042 0xd2430b4821862e 0x17441fe865a9613) (w 0x2d860268166966b 0x2dbe2d882630c2d 0x12145dfc46709f1 0x135c2fb4bd189a2)) (q (w 0x2f562a98b2c97a7 0x73a5ebc2d30cb1 0x155c5964bd9822a 0x134424a851097b7) (w 0x2f7e18c83c697bb 0x2db42688bbf0aa5 0x1212412c825103a 0x17f413d84d10a36))) (q (q (w 0x181c18a85f4977f 0x14445ee8bda97c3 0x1b7e36f84c897b7 0x296c2fb85c30511) (w 0x121427c8b6b1286 0x2db42688ba91622 0x21c0684289903a 0x18dc1448816890b)) (q (w 0xa262fe8bbf105e 0x2efc30288250c55 0xa2613d82890bfa 0x8e440687c10eb9) (w 0xf8420e45c396c6 0x207618c8b228f83 0x17f45ac852717a1 0x296a412c27b0512)))) (q (q (q (w 0x1b443a98b2512d6 0x170c0f4881915aa 0x113423187a30b06 0x13445b688db0aa2) (w 0x170e1b48b590a4e 0x18c2182c305066d 0x2d6429388250b86 0x18dc40b827b0bfa)) (q (w 0x221219bc289105e 0x8c264805d02da 0x16842ce81d3039e 0x236c27e844d0222) (w 0x192c2ec85e509a2 0x1b4c47787190e9e 0x20644f58ad50da2 0x88c11c87a30f86))) (q (q (w 0x15f43ae81e90aa2 0xcdc25684b90b06 0x18c42fc8369104e 0x1f8440d88250c56) (w 0xa242fe8b590a4e 0x8e414882f04f6 0x149c011854116d9 0x9ec14485fd16b2)) (q (w 0xcde2a7857c8047 0x149c302862b08da 0xa2413d85fd16b2 0xa6c2d840238046) (w 0x110c3068a8484f7 0x16762e886568513 0x170e2a98b7b0895 0x14f22eccab50bc1)))))) (q (q (q (q (q (w 0x237c22545fd8aaa 0x1d763a1865c8da7 0x15c2082c10501f9 0xbd433847a39226) (w 0x8b420f42f385e6 0x205e1c6841e8fc3 0x2992412c4d10be1 0xbe435c48278926)) (q (w 0x1ae61f2841f0842 0x13f2414c19515f1 0x2a7a417c4d50266 0x13f2442c319124a) (w 0xcec18f48df89aa 0x249621c87329227 0x25ae2ee8ab50ae9 0x2d1a4f5c0c100a5))) (q (q (w 0x2cdc2ba4b2589ae 0x2d1e55a85e2966f 0x2e5a5acc4bf1566 0x4840b04b63921e) (w 0x2db609781e096d7 0x160a5bdc3f1037d 0x14bc27c4b9794de 0x1b4e4c386d29753)) (q (w 0x18ba011c023103d 0x4545694bbf8c1e 0x2f46305865895a7 0x2c225eec515130d) (w 0x2f8e317841f09de 0x185a5f2c2e10839 0x2fa63168be789d6 0x176625f85d91565)))) (q (q (q (w 0x15d25f5c3490c59 0x17fc4914bed968e 0x125c04645ff8c02 0xdc07a824e892f) (w 0x2fbe09b81e68c03 0x2fc633486a90551 0x20c25f9c1770fcd 0x13fa5fac6370322)) (q (w 0x151c5874bf78a32 0x2fe61bf8846961f 0x2fca5fdc07304a1 0xac41e64bf382f2) (w 0x2ffe31b883097fb 0x3006286837f1755 0x112a601c8fd05b5 0x14fa602c5630abe))) (q (q (w 0xcec1e64c078322 0x443f34c098792 0xf22605c83f002a 0x2c6054c0d830e) (w 0x303e1f783c89817 0x297a608c33b0cb1 0x3e429b4a5f89d2 0x243c3c14c138a7a)) (q (w 0x5ec10c81e2982b 0x306618a83c4982f 0x2e6a4e9c9d3094d 0x20fc6054925924a) (w 0x302e1cd84229737 0xe5420f4c1b85f6 0x203e17c880e983b 0x107a60fc31d078d))))) (q (q (q (q (w 0xfc45cd4c2187e2 0x169c55d4c2387ea 0xb3c32d4abb85de 0x241448d4c258596) (w 0x15bc58987050c7e 0x250c5e94b138b4e 0x108a4a1c8370fce 0x3dc1e24c278442)) (q (w 0x1c042b84c298792 0xe541cd8b9a9857 0xc3431b8602985b 0xcb619686bb0e66) (w 0x18d442983191161 0x147c3c746038c6e 0x1e7a35dc36f135e 0x154c29d4733840e))) (q (q (w 0x30be13782dc935f 0x29fe53f8b6f1509 0x13fa5b7c33f0641 0x94a300c4f90c02) (w 0xb72618c0f30062 0x13a429d46b78d6e 0xcec2024c338896 0x30de1ae83cc986b)) (q (w 0x94a4cdc99b0821 0xcfc18f4c3981e6 0x24ba61dc5f70be2 0x4c44e8492f89aa) (w 0x30fe2328456987b 0x134c620c50109fa 0x311626885f69887 0x13442f8833f0bed)))) (q (q (q (w 0x312615c8a20988f 0x30ca625c4d11875 0x56c1214c339592 0x266e1b7899a989b) (w 0x198a35dc6bb1075 0xf7c1904663831e 0x175a627c3c9079a 0xa5c20f4c51893e)) (q (w 0x4c40f04c5385fe 0xc241e6885098ab 0x4c43bf43098602 0x31660c781e298af) (w 0x98c148832306c1 0x1d8262dca2b13fa 0x27fc4604c5d85e2 0x2d5e1778b5698bf))) (q (q (w 0x13fa630c8fd05b1 0xd42631c47108ce 0x2d0a632c6d1132a 0x10541d14b438b7a) (w 0x319e3178ac10682 0x30fa328c6511611 0x2c2628084fd006a 0x11fc29e849f0b89)) (q (w 0x31ae16985d698d3 0x31b662d80331455 0x31be0be855b0a79 0x171c638c4ad0bc1) (w 0xd7c09a8c3898e7 0x9dc4564c7586ca 0x31e604881e698ef 0x28822eac5d50cb5))))))))) (q (q (q (q (q (q (q (q (w 0xc7a03cc07900f6 0x124c19d85c50776 0x1ee2e786550cae 0x195c29783bb0b89) (w 0x10cc2884c7b8caa 0x17cc2f880fb00f6 0x31ec18f407b8c0a 0x3ec03d826b0b32)) (q (w 0x1ee30285f30be2 0x1d6c2e883ed0cad 0x18ac48183390b2e 0x3ec03d862f1582) (w 0x18142f985f10866 0x276e25c89da80f7 0x1d62499c2ef1265 0x1da263dc099014a))) (q (q (w 0x31ee63d87cf012a 0x25aa63ec4b90bc5 0x31dc41d496b896a 0x274e4e9857498ef) (w 0x7ec3b14c7f896a 0x14f2640c8690f92 0x1eba641c47f0a9a 0x321642887cf02e2)) (q (w 0x216c3ec81710f6d 0x32262a38570990f 0x129a645c11513dd 0xbbc4334c8d896a) (w 0x324663583c8991f 0x324e43380a50f91 0x22fc008800b0e49 0x171c2a08ae4992b)))) (q (q (q (w 0x4400587ea992f 0x6441e64c9990ae 0x1a960c586a49937 0xf2264cc0151931) (w 0x443884c9d831a 0x1f5400a87d50016 0x195c2778614993f 0x4400a87ee9943)) (q (w 0x2522651c86d0016 0x792652c5f31002 0x188a653cb8b02b6 0x6343f746238f46) (w 0xd041e247a38312 0x17446508b669953 0x86c5b44ca187da 0x32b638c859e9957))) (q (q (w 0x1852657c3ed1725 0x1240b04a4b9496 0x2f5e5eb86549963 0x14ea659c0f706cd) (w 0xce46544cb589a6 0x292e52586129953 0x32de25b84bf1145 0x214c0c681890ff9)) (q (w 0x329e0928ca69973 0xea612185170751 0x72265dc17718a9 0x32f62b18581093a) (w 0x315265fc4d51881 0x4e44e44c558312 0xe5c1ce800a9983 0x29c05489c89987))))) (q (q (q (q (w 0x6441e44cc58272 0x332601a81e6998f 0xc841e34ccb89fe 0x30e405581e6999b) (w 0x332609b8cc8999f 0xf22666ca1b1999 0x33460c681e300de 0x30c60f18c31078d)) (q (w 0x30c2669c6050cad 0x1c452d4c3199a2 0x335604c875e99a3 0x11c0b38a2502bd) (w 0xf7c20f4a258246 0x336614c815e99af 0x108a66dcc550efd 0x8342ec4cdd873a))) (q (q (w 0x2c4409e4cdf8a1a 0x130c2254ce189fa 0x11c45634ce38982 0x18c2672c62d0c5e) (w 0x185c2758443158e 0x61429e4ce799ca 0x7c01f4ce98906 0x12d42b9401f88be)) (q (w 0x1f543e68a8088bf 0x33b62d385de99d7 0x13c0b04cef85de 0x30361f78c0c99e3) (w 0x1f6a679c3e50839 0x1d40cb4cf58c72 0x183c1f4865699ef 0x33ee2a9865899f3)))) (q (q (q (w 0x196267ec1870a75 0x150432d4cff87f6 0x340e31b87de9a03 0xe343e04d058f8e) (w 0x34261c6835e9a0f 0x108a685c50d0ef5 0x32cc5b64d0d8712 0x3ec1914cb3825e)) (q (w 0x17be19f85ef1a1f 0x131a688ca0318f9 0x112a689c443088e 0x14c42a684f908ce) (w 0x14e2530c57d14c2 0x2c5a240c54d0902 0xc8a68ac4f908ce 0x345e1b2835f01e6))) (q (q (w 0xd9268cc46f00a5 0x327a68dc28f025a 0x23268ec3f507e2 0x72432d80690946) (w 0xe5c64f4d1f8386 0x6244e44d21873a 0x348e09c8945031a 0x18c25ecc1eb17b1)) (q (w 0x107a692c4f908ce 0x34a61cf8d2787c6 0x1f42695c46900a5 0x24f649e87590422) (w 0x20e2696c90f02d1 0x34c64218d2f896a 0x34ce17c82fb1735 0x29ba4abc55112ad)))))) (q (q (q (q (q (w 0x14643c14d358a9a 0x34e608381689a6f 0x25da69dc0a51071 0x34e24bbc3d10412) (w 0x1f9a69ec5250732 0x194269fc11d0246 0x1ac24b465189de 0x2b1e2cb8ac6892f)) (q (w 0x3202616c38b1859 0x10c4413493d927a 0x7e143801e904f 0x34fa143c2291a51) (w 0x543ad4c81824a 0xcb62f4832c8eb7 0x1aea655c1231955 0x99c65046bb880e))) (q (q (w 0x349628d8d249943 0x1b8a49dc00d1275 0x112414446e393ee 0x33964ff8ce48513) (w 0x34f2512c2631449 0x16444914d2984d6 0x17fe2c885fe9247 0x30ca1d4c15b0751)) (q (w 0x1c0574c33949a 0x9b43ad40ad815a 0x1d6e2ab8b74815f 0x3002512c0091449) (w 0x155c4ad4b75841e 0x22d40f887bc92b7 0x326642b8c989803 0x200640086190be5)))) (q (q (q (w 0x65a5c3c031170d 0x107269ec0070012 0x107269fc38307e6 0x14845ad4d418706) (w 0xc8c00489fc9a87 0x351e01883649a8b 0x17c26a4c17716d9 0x9b41274d4b89ee)) (q (w 0x80c3d44d4d8022 0x1f4411c87589a9f 0x23626a8c4b50972 0x2db26a9c8cd0b4e) (w 0x78a21bc12f086e 0x131c2be4d5582f2 0x355e221844709c6 0x5f46acc12503c1))) (q (q (w 0x357610b8b009ab7 0x226a610c2171841 0x107a6afc76b0972 0x18b43ee4d619a3a) (w 0x2d6a6b1c5a50b4e 0x169c46a4d658a2e 0x5439e4d679192 0x35a6460800b0022)) (q (w 0x13f26b5c1391395 0x3c409e4d6d89ca 0x35c607883c69adf 0x32926b9c12d06c1) (w 0x153c32d4d758632 0x35e62b18a6e9aef 0x120c64185d70b89 0x2074147897a9af7))))) (q (q (q (q (w 0x4400a82549afb 0x2ba6bfc5950016 0x541274d81861e 0x1dcc25c88a49b07) (w 0x1a7e34f86cc9b0b 0x1882366c4ef14fd 0x2f942f04d878b4e 0x5d4002868c9b13)) (q (w 0x5d62688b10800b 0x1a360b7816d0cdd 0x327a6c5c1870a79 0x108c1f083df05f6) (w 0x81c3ac8d8d883e 0x363e10487c903d2 0xf341e483eb1b01 0x364e2c585c49b23))) (q (q (w 0x365617c82fb1b01 0xf126cbc13b06c9 0x4cc1b04d998632 0x25ec01b83609b37) (w 0x36041b04d9d8632 0x195a01bc03704fa 0x14c432c4d9f9496 0x119453247438e86)) (q (w 0x299627e85011396 0xf841568d991941 0xc041e783c49b43 0x351e0198d469b47) (w 0x369618c830f0c2d 0x1d626d3c3171b35 0x366c3884da985e2 0xe2464f827d0562)))) (q (q (q (w 0x36ae1f083df193e 0x1c426d6c5a70b3d 0x36ac1e680f1032a 0x327c13e838906c2) (w 0xe241af83e107be 0x36ae1f083df193e 0x278a5f4cbe916fd 0x1dea6d5cdab07ca)) (q (w 0x1e7c1018d8f0736 0xf841ef8c9f07c6 0x36be22688da9b1f 0x36c631885a50b42) (w 0x161c49185a90b3d 0xef40d18c4501fe 0x146c3bd8c3302d6 0x1f2c3ea84d10a3e))) (q (q (w 0x3fe3ed83cf0f7e 0x199c080836d0609 0x8cc355877b0d3a 0x31ec05182a91b1a) (w 0x1f2c16e82d900be 0x1f3c1d587d30f7e 0x68c073842a8147 0x1c5408086f909be)) (q (w 0x167c11984c90ef6 0xbc42ed8cdd0eb2 0x172c07f80a305c2 0x1c1438182830c7e) (w 0x140c386868f134a 0xf7c64f839d1b62 0x117c380871907c2 0x1f6c3e787c304ee))))))) (q (q (q (q (q (q (w 0x151c3ec8d8f0c6a 0xf3c3e883e30f3e 0x36ac3e283e50fbe 0x192c2fc8d628147) (w 0x36c428180a312d6 0xf841ef8c9f073a 0x1f0c13b86350fb6 0x1c0c3a787010e32)) (q (w 0x36ac3e287cf08be 0x151c3ec8d8f079e 0xf8c3cf83e50fbe 0x141436f40a38fa2) (w 0x2c4c2e4859f0a12 0x280c05187dd0b4e 0x117c38087070e32 0x1f0c3e78277096a))) (q (q (w 0x1f4c3e58d8f0c6a 0xf943ef87d10a8e 0x1f143ec83e30f3e 0x18c2051c7d71b56) (w 0x1cd2073c62d17ce 0x8dc211857f0532 0x4061f483c681ff 0x1de039807714b5)) (q (w 0x1dfa182c13718ad 0x102a215c12f026a 0x543bf44df9316 0x1e4c00587930022) (w 0x5400582508b53 0xe246bf88008b93 0x2c3fd45db871a 0x192e44f80150022)))) (q (q (q (w 0x1b7e45082771071 0x8f237cc8f705b9 0x1c0e63a83650252 0x18b238ac6391931) (w 0x18e43f5474f8c0a 0x10bc27c47bf8e4a 0xf941e247c38866 0x248e1f2865691ef)) (q (w 0x23225f3c0991149 0x363e42c8c758c72 0x36ae41886391089 0x4400a800b0ff9) (w 0x81c10187549b63 0x9dc08a87949b67 0x7cc0fb876a9b6b 0x36e600880189b6f))) (q (q (w 0x36c26ddc13903c9 0x26fc16d4db19156 0x36fe1f9841e9b7b 0x27e264ac0151929) (w 0x45404a8dc184ee 0x1e143b088590f8e 0xb6c4bc84a69b87 0x211c13b88ca92f3)) (q (w 0x2b24532853a9b8b 0x11c446d4dc789a2 0x11ac46d4dc988ce 0x29448f4dcb88c6) (w 0x8842104dcd88be 0x179e2f3859e9b9f 0x17e454e4dd18c42 0x297431089470b3e))))) (q (q (q (q (w 0x366254ec9050ce6 0xc40f04dd3855a 0x375e177840e9bab 0x37661b781f50819) (w 0x376e090812b04a1 0x27e26eec0a51135 0x18e44584ddf814a 0x378e31b88b49bc3)) (q (w 0x379645a86351161 0x30e23780c300a5 0x379e2cd85970c55 0x37a652b88e110e1) (w 0x1b8a17ec29705f9 0x37ae21a8433087e 0x37b61cc83a10c95 0x28662e2875b1431))) (q (q (w 0x258a6f7c2f90841 0x99c53d4963843e 0x37c604a81d094f7 0x2e426f9c22503c5) (w 0x30c40f04b9186fe 0x37d603889c89863 0xb6416e805f0551 0x2bee2848afa9bef)) (q (w 0x30c26fcc313078d 0x73a6fdc17b0432 0x12342e64dfd8222 0x37fe0bc8a9a8b9b) (w 0x160c2bf855f19c5 0x380e54a8adf1c03 0x2b72702c2f718f9 0x18ba703c3f1072a)))) (q (q (q (w 0x160a704c607072e 0x46c3304e0b99c6 0x15cc2e38d009c1b 0x1b6450189730bc2) (w 0x1640d24e0f8dae 0x69624d8ade80b3 0x722708cce30b09 0x148c6714e1389da)) (q (w 0x196270ac57f0b02 0xe5458a4e178c0a 0x302e10e8c0a962b 0xd5a70cc4b51229) (w 0x364a0e6c2df039a 0x4647064e1b8bae 0x387635982de9c1b 0xa9c13a82710605))) (q (q (w 0xe5c20f4271854a 0xa9e17585fe854b 0x16042c185630a41 0x17fe17082dc8ac7) (w 0x387e04f809b0cd9 0x2ab2710c0fb063d 0x153c2c0857f034a 0x388e4c3857e834b)) (q (w 0x2c8a712c93705b5 0xcfc6734e278622 0xd0432b4e2999ca 0x11c413d4e2b868a) (w 0x18ba13dc9b50e9e 0x2d7c30785b108e2 0x2e7e1888b9e96bf 0xcee19d834106bd)))))) (q (q (q (q (q (w 0x15fa5e9c31b17a5 0x8d470a4e2d8a42 0x38be1b8840c9c2b 0xc32718c3710f49) (w 0x247c2ba430d8fee 0xf3416384048fef 0x1a2c0b9491f878e 0x24dc16f41738cce)) (q (w 0xa8c49bc1d30d17 0x38d604a89f89c67 0xc3271bc8f103a1 0x30aa072c24b01ca) (w 0x1a7c1ee430d8a06 0x1a7e026816487bb 0x30ae04e80a102e5 0x38e622585ad0c61))) (q (q (w 0x1dc223ac47500a5 0x32de65b8769096a 0x38ee3e082c5154d 0x30d235fc6bf06a5) (w 0x34ec3e24e3d85a6 0x28a45fc87829a77 0x28a452c878697f3 0x38fe05281d294b3)) (q (w 0x172613680110b91 0x18ba720c5990cad 0x1c02721c60f0732 0xf6412c4cad995a) (w 0x24d4207837d06f2 0x27dc45f4e4585de 0x325645f8c949c8f 0x24d2441c8830d29)))) (q (q (q (w 0x392617784b51c1e 0xd7a58ec2ef1639 0x2ad422f4e4b849e 0x2ad457b4e4d963a) (w 0xbbc6494ab588be 0x12d45a3845e95ef 0x1edc1ed88d29c9f 0x117c4ba89349ca3)) (q (w 0xae414283dc9ca7 0x150c37242b9865e 0x1b044a34e558a8a 0x15042b94e5785be) (w 0x396e1b486309cb3 0x187a2d0c6f90b41 0xd922c9c5930b1e 0x104437cc26f06d2))) (q (q (w 0xab45c94e5d85ba 0x398615583c89cbf 0x342731c0870389 0x24d47284e65809a) (w 0x36040804e51881a 0x64c3fd4e678022 0x546dc4e69832a 0x18d43b94db98016)) (q (w 0x18dc42d4e6b8eee 0x2292737c8d31cdb 0xff47314e718c72 0x41c1fd81c29cc7) (w 0x392e1298e4a9ce7 0x2d8273ac29306c9 0x5fc3fe4b61871e 0x287c1ab4e778306))))) (q (q (q (q (w 0x39e603f80d2943f 0x57a6d2cda50c5d 0x117c4214e7b809a 0x39fe25080d29cfb) (w 0x3a0610482110ead 0x582741c11f0e21 0x117a742c4e909e2 0x1eea743c40f12ea)) (q (w 0xdc44534e319c62 0x4240b44e899072 0x2c00a87369d17 0xfec64c4e8d8022) (w 0x5e40ee4e8f87fa 0x3a462ad865a83bb 0x4400580150e59 0x1d36149874c9d27))) (q (q (w 0x59a74ac11106a9 0xa2471c4e759cea 0x3a5e18083569c73 0xf12303c6070c59) (w 0x7c43d44e979d2e 0x3a6e31c884a9d33 0x172274ec1830fdd 0x5c40e84e9f858a)) (q (w 0x3a8e17d8c989d43 0x216442d8d8710bd 0xfdc1f98d7e9d4b 0x7c40fd87569d4f) (w 0xfdc1f98d689d53 0x7446d487d89d57 0x36a64d2869905ba 0x2362756c2330841)))) (q (q (q (w 0x204a757c85f0c6e 0x1f7a758cc990c6e 0xa6c4ac4c019802 0x30761f98c1c9d67) (w 0x2ee60968bb91ae5 0x3ad6131826705fd 0x1cce75487330eb1 0x3ade42880a50f8d)) (q (w 0x346e2118d1b16ed 0x1da262ecc5d10b5 0x22a275cc8a305e2 0x3af64288ebb8c6e) (w 0x2b9a75fcde310a5 0x9dc70e4ec183e2 0x18dc46b4e1d8d2a 0x18d442e4ec38c72))) (q (q (w 0x1da2762cec310c2 0x306a763c7cf03f6 0x7b43d84ec98466 0x1d840b887569d97) (w 0x96a766cc8705e2 0x37ba767c4310906 0x83c4384ed187c2 0x7dc3c34ed38f2e)) (q (w 0x83c3bd4ed583fa 0xfec6514ed783fa 0x1d5417c85a887f7 0x1de276cc1fb03ee) (w 0x1e7a76dc1f703e2 0x3b7676d877b0406 0x229a749c8bb1d25 0x1f1a76fc78d0a1a)))))))) (q (q (q (q (q (q (q (w 0x143442f4ee199ea 0x3b962d38b589dc7 0x50e34c86850285 0x23da773c2f91b9d) (w 0x3bae6c08ee98b92 0x1db46dc4eed9366 0x1de410687569ddf 0x80c7464db39b66)) (q (w 0xfdc7734ef18b52 0x3bd62d3886e9de7 0x3bde3ce850d11b1 0x1f6a771cee30f09) (w 0x22fa77cc7df0c6a 0x18d464a4efb8c6a 0x204c6bf8d751dfb 0x8b466e4eff87c2))) (q (q (w 0x25ec5f44f0185f6 0xe24131828f0536 0x3b7c25a88fe9e07 0x3c162b685710ae6) (w 0x3c1e0fd820d0ef5 0x3c1c3ac81f70ea9 0x16a410187b29e13 0xcec68b4ef19de2)) (q (w 0x3c2e31b88768677 0x13c40854f0d9096 0x3732787c1bf038a 0x317c0574f118222) (w 0x3c5617c841a9e27 0xfc464a4f17845a 0x31ec65b87f69e33 0x1f861fc87e09e37)))) (q (q (q (w 0x3a9c4e6c0af1399 0x181470b8bd707e6 0xb3c748823c9e3b 0x3c7e20f841d05f2) (w 0x2c8a790c3e11ba5 0x3c429f4f239b2a 0x1546928f049e4b 0x12b447780d50e02)) (q (w 0x31040888723039e 0x34f417c808100da 0x15040d5823d032e 0x15b429f853702d6) (w 0x97409d870a80ab 0x2aa402a84310906 0xc6c26889f7015e 0x4fc0fb8b230622))) (q (q (w 0x140401d8c4080ab 0x2474782408186ca 0x14dc0b58541039e 0x29464241978a7e) (w 0x1b8a385c1d3039e 0x13bc29b491d973a 0x32942fa85bd1292 0x15545a58b9c9293)) (q (w 0x310469e84550a5a 0xd6c6e3850109fa 0x13444fb8deb1292 0x4fc02a838d0ada) (w 0x23bc18688da80ab 0x150469281cf08ae 0x296c29b819702d6 0x44409d81331d9e))))) (q (q (q (q (w 0xe24186c4d10102 0x7dc09f8055190b 0x18b428d85b080ab 0x22625adc38d16b6) (w 0x176a652c84f0c6e 0x3c5a793c383015e 0x17bc3164f1787ea 0xd841b28081052a)) (q (w 0x203e116880e9e53 0x20722edc3830bb5 0xc6479085db190a 0x4cc09d8254990b) (w 0x4fc64280549e57 0x5ac57a405583ee 0x3b8c31b8ef69e5b 0x3bf677e88129e5f))) (q (q (w 0x1dca5d2c3f51749 0x233a798c8a5096e 0x3ada799c8d30c6a 0xb7475dc0a51d76) (w 0x3cde0528c7e9e6b 0x3ce645286351151 0x1fcc515803b18b5 0x140c27e84ff1e77)) (q (w 0x3cfe02a8ec49e7b 0x23647a0c63511a9 0x1fde25a87f69e87 0x3d166c08d950f81) (w 0x3d141af89b71a99 0x3bee77d88c49a9b 0xf8c4d285ff0839 0x2ddc2ba823d0e1a)))) (q (q (q (w 0x17fe2b68c7b196e 0x3d127a3c6351025 0xf1a77dcb231df6 0x3ccc1f084b51e5a) (w 0xe0c1ad8f391dfa 0x3c6c08881f71df6 0x15479f81f70222 0x17fc17c87c09df7)) (q (w 0xd94187826f1dfa 0x5ac4064f2d9646 0x15d4386869903a2 0x3bf479980a5096a) (w 0x4fc79683831e72 0x3bec79f805503ee 0x110c2388b309df7 0x2c8c1878be90b62))) (q (q (w 0x3b3c70d4b31871a 0x98409d8e1b98d2 0xef418b8f2d8b16 0x208c1b28d090776) (w 0x9941318f0319ce 0x6547964f398712 0x65c219825b0562 0x44409d81331d9e)) (q (w 0xef470d4f2d9e72 0xa3c18b841d0776 0x3cb41b2836104fa 0x3bec2c5838904c2) (w 0x15409f81f71e7e 0x3bee7a08ef69c37 0x3cfc02a813f1662 0x14ea598ce1b0a1a)))))) (q (q (q (q (q (w 0x342432883bd09ca 0x18bc673841d0c2e 0x99413185031e06 0x14345988efb0712) (w 0x4fc02a8f3f1c36 0x2bc0058a8a80ab 0x2cc626880808c2f 0x44136800b1b05)) (q (w 0x14ec03a8c389b07 0x13444c98b23032e 0x4ec088830d1e3a 0x15c4186c541133e) (w 0x1f8438588ef0e02 0x3c7a70dc1111e36 0x352c4da4efb87ee 0x16f40cb4d4b8c0a))) (q (q (w 0x196a78ec4d1188a 0x3c72753cea70b66 0xd6c08881f7027e 0x7dc09f8e1b071a) (w 0xfdc2ce4e1b80aa 0x3c76562885a8b3b 0x14b2796ce1b1661 0x3ce627e850108ca)) (q (w 0x2cd279fc60519c9 0x185c2328d3d0aa6 0x310427e85011b8e 0x11964e584d113ee) (w 0x1541c483831c36 0xc346e64e1b9e5a 0x26d447f8edf061b 0x3cb608885030ada)))) (q (q (q (w 0x35a46e685d11a01 0xe2447f8edf1d56 0x15b47968383071a 0xa3c20e4d018222) (w 0x11926b4c35f1646 0x119659883830712 0x140c2868d01156d 0x1540fb813f1c36)) (q (w 0x2d6c19f83229a03 0x13dc5bf4b5b9646 0x3b3c68b8537052a 0x15c42a08b5b04c6) (w 0x1f8438588ef0e02 0x44409d81331e36 0x2043f98b5a9c37 0x28fa5adce1b1e52))) (q (q (w 0x35251fc32307e6 0x3b3c29e806d00d2 0x2c8c149828f049e 0x12b44c98a3f06be) (w 0x1c042b885750a82 0x3c6c3f0870b11de 0x386e088813b0266 0x177c75b86391acd)) (q (w 0x3c744d28a0305ba 0x15c42e3870d0e0e 0x35042a0865705c2 0x17bc1918a3f07e6) (w 0xd94040826f0fe6 0x28fe5ad8e1b06c2 0xfdc2e88a4b0b39 0x2d6e38a8c949497))))) (q (q (q (q (w 0xe0c1c683891496 0x241914e1b947e 0x345c14a89fd1646 0x3aae5bf862f0c1e) (w 0x3ca6771863911a9 0x1434794838d1d55 0x7dc09f8e1b0a06 0x1852680cd0100aa)) (q (w 0x9426b6ca391ada 0x10cc3f983891b3a 0x16fc5cf8acd0b92 0xf1c03989b31e42) (w 0x2e7e1f28d990632 0x17fa70dc0551a02 0xd946ca826f051e 0xa046a645ff86c2))) (q (q (w 0x4ec09982fb1b2a 0xa062ff81111e36 0xf944d9838d1046 0x353617d8f228bff) (w 0xf944d9828119e5 0xe0c1c48eea8503 0xf944d98ca10502 0x6ac40645ff8bfe)) (q (w 0x36546c0823d16ce 0x205c5bf829b1646 0xf944d9838d1046 0x3bae2a08bb69d57) (w 0x4ec0998dcd0e7a 0xa3c6c04f238222 0x26cc679836106ca 0xe2430b4f2987ca)))) (q (q (q (w 0x3c8c79483831e5b 0x3aac76f88ff1942 0x15b42ff85030a1a 0xf944d981f7027e) (w 0x15670d80551a02 0x3c0468e45ff9a0a 0x3c1c3ac822d102e 0xc4464f48ff9dba)) (q (w 0x171c5ea4d019646 0x1f3c3e687d512d6 0x26d46b1850308e2 0x1f6447f86050e9e) (w 0x4fc67a87d7071a 0x23fe2ff80550f8e 0x2c060f48b011db9 0x3b74783880f0eb1))) (q (q (w 0x167c16b83b89ac7 0xf3c18085e302d6 0x1c64501853f0b0e 0x17c432b85f50cf2) (w 0x1c3438087071d9e 0x171c099813b0bf2 0x25ac0408b370aea 0x34043e784d1096a)) (q (w 0x14343e3856d1df6 0x4fc2ff87d90b4e 0x15447f87dd0fae 0xb5e2ff813f1602) (w 0x1f6448a84b50f9d 0xe0c1c48c9f1ac6 0x1f7409f82d706d2 0x33d402a87d711fe))))))) (q (q (q (q (q (q (w 0x2fea16bc0550f8e 0xf1c1e2836101e2 0x1f3418c8d9d0146 0x15b42ffcef90773) (w 0x1f6a33cc05505ae 0x327c1f086351ba6 0x1f7c33c83830712 0x3aaa33cc2d700aa)) (q (w 0x1f343ea875b0a22 0x23fe2b683b90b16 0x169c5ac8d4d0eb1 0xb843ea88ff0fba) (w 0xf9420f81e919e6 0x4fc16b86790fb2 0x1f7247fc0550fae 0x23fc281850d1d56))) (q (q (w 0xb5c02a813f0ada 0x368464f48ff8cf2 0x23fc1c1838d0712 0x15602a82d70cf2) (w 0xb5e3c286370f39 0x93c684467980aa 0x381c6dc48ff802a 0x1db60fd8ea90eda)) (q (w 0x106a580c2cf05fd 0x3b3479a4bfb8806 0x1a641b281d104de 0x3c6c3868111134a) (w 0x100c4114d018aea 0x28c26b1c2610536 0x3ec62d4a318b4e 0x13fc27e83650076)))) (q (q (q (w 0x140c62dc12d1ae6 0x346e68d86789b73 0x2eba6e9c12d0101 0x8a468d4baf8906) (w 0x32dc6804d1b8cf2 0x340668d873318f6 0xd9470dc03b13f9 0x3aae281812d09fe)) (q (w 0xd9426682931771 0x140c755812d09fa 0x346e33c8d1b1a02 0x19e468d8db91a01) (w 0x108c17d8eb09a03 0x346e1198f171c0e 0x2aa417d8e270805 0x2fea6dcc41f0846))) (q (q (w 0x2fee131826105f6 0x19e41198d1b1b71 0x351468b4d1b9a02 0x381c57e8d459646) (w 0x2a446a24e278466 0x346c7138bfb1646 0x19e668086790466 0x2a4642c86371199)) (q (w 0xb5a33cc6791a09 0x19e602a86790716 0x1f8417088ed0ea9 0x1e625fdc3f9083a) (w 0x17bc29b4d018c72 0x196c1478b290b6a 0x3bec2ad82ff0cb2 0x2e143f0841d0ada))))) (q (q (q (q (w 0x2cd2594c67907f2 0xe0c1c485a90ab6 0x1541fc8b851652 0x4441864b298cf2) (w 0x3b6c33c878d1662 0x1543cb8b290ef6 0xc3602a87851a02 0x196c23285411e21)) (q (w 0x1dec76d85d10f1a 0x16a41fb87971652 0x15418683830712 0x1543c28d010cf2) (w 0x11960968b30861b 0x2d625c2c30d0716 0xbec7464b5985e2 0x2aa43d983f31a03))) (q (q (w 0x7c4754841f0846 0x140c51f4d1b83d2 0x2e14186838b18b6 0x2ca433c8d1b0cf2) (w 0x1f72186c30d0716 0x2e1467a46799462 0x1e62186c30d0f8e 0x1e746428a3f8c6a)) (q (w 0x16a2594c30d00aa 0x2e161c18389101e 0x1d545c28d270619 0x2ca40f481fb1db6) (w 0xc345998b2980aa 0x1c0c3598c2e9667 0x1d40e88e4b0d2a 0x364c0b58c7b0862)))) (q (q (q (w 0x20347a282e1059e 0x9a455487c1055a 0x2804583856d1dfa 0xe2c5998b23061e) (w 0x175a381c30d1652 0xeec1de85c518d2 0xd841b2828f083a 0x162c767812d04c2)) (q (w 0xc341c58a011666 0x1c0e594870313f6 0xb6a3e0c23315f9 0x1ecc746494d929a) (w 0x2e161f08f149667 0x1c0c1c58b070e65 0x3402617c30d1652 0x107c21183df07c2))) (q (q (w 0x7c46178b070f66 0x2ca41c5870303d2 0x6ac5dd4b29861a 0xbfc58082c515ca) (w 0xf9420f823d19e6 0x2dfc28182808357 0x2ca41f2841f03d2 0x3840b94281861a)) (q (w 0x7440e9827900c6 0x269434c82dd17f6 0xa043cd8a310e62 0x6ac14d87970f2a) (w 0x8f43aa8199012a 0x1542b6877d0f12 0x7a467982e10756 0xc3459483e5083e)))))) (q (q (q (q (q (w 0x2eec2988dd28357 0xbfc58082c515ca 0xc3459481ab19e6 0x9840968f2884f3) (w 0xc3413c81ab0503 0x2943c641ab9652 0xf1c151816b129a 0x6ac1198d9511ee)) (q (w 0x33cc20f82e103d2 0xc341f289b300aa 0x36842d441ab9652 0xe0c1c5838d0712) (w 0xc3402a8b290356 0x9e631a87de8357 0x1543bd838b0bfd 0xbfe0d5856d061a))) (q (q (w 0x17fe1c582331b19 0x2eec594c5331b25 0x327c58082c515ca 0xbfc67982811d6a) (w 0x1dec1c583b90bfe 0x15b402a830d0356 0x6ae09c8b3080ab 0x28d4159428180aa)) (q (w 0xa061408ec485ff 0x2da2186c0a718b1 0x33146dd43b9826a 0x28d66a389c88bff) (w 0x2722598c13900a9 0xe244fe83670636 0x371a5bfcb310502 0x27de268818f13ee)))) (q (q (q (w 0x2cc602a8b3116fe 0x5d479c8b431739 0x4d42b68b4389a2 0xe341c580551662) (w 0x27f465942818502 0x13445c34b318012 0x2fee0c58b6c96ff 0x792140c2811d89)) (q (w 0x30be09c8b3118da 0x31663ba8099114d 0x30a5f3cbe70ee5 0x49c18240c38052) (w 0x10ae092842a860b 0x292a62dc3ef1d1d 0x8546ff4a4b84ce 0x33d60798d70990b))) (q (q (w 0x3b5207fc39b01fd 0x11144ef4d019db2 0x346e2708d5693bf 0x9c22c8c5910b99) (w 0x89c70142718496 0x17f652685fc8b9b 0x2fa2181c24b0605 0x14cc1e44be9871a)) (q (w 0x339e4ff8ce69a4f 0x50a6abc9ff1c51 0x165c530414383e6 0x164e2c989248b2f) (w 0x2bb2492c21d12d1 0x11ac4ef4a61842e 0x2c3e1048b0e93bf 0x129a50cc5cf1431))))) (q (q (q (q (w 0x6440f04d71896e 0x175c24f853c9b1b 0x1bc038880d1b26 0x25146b58d47049e) (w 0xd941b083170322 0x6444064d478272 0x351c1c483831dfa 0x176a6a3c28100aa)) (q (w 0x351c18c83611e42 0xa0602a82810272 0x6439e8cdf0e59 0xb242e44d478efe) (w 0x36560578ee88593 0x217c3b082f11dc9 0x23226ddc85b10b2 0x1dcc46788d51462))) (q (q (w 0x15d438386391406 0x1e126ddcdbb196e 0x35026e9c761041a 0x34326ffc3f31d6a) (w 0xe0c6df4d0d85f6 0x389e2988a649c07 0x26cc6d08f2d1e51 0x7a46dd4da187ca)) (q (w 0x4e41108dff1b42 0x368479e828100aa 0x15409c82211bfe 0x2d0c6204da18502) (w 0x15b46d08b4389a2 0x368602a821d0272 0x343e1b08d0f0101 0xe2420a8e410c2d)))) (q (q (q (w 0x38ea30bcd6d1a1e 0x4e47948d0f8322 0x3c07b8cce9b77 0x35ac6dd83230012) (w 0x37fc09c838d06c2 0xe341b28f3f0442 0x15409c82811b42 0xb3c6628b808647)) (q (w 0x367c62a841f0842 0x10da5c0ce0307ca 0x7946178c6d0712 0x4e40f28b810272) (w 0x1b421b8a349703 0x28d609c81e103ca 0x7940368b7f1391 0x2cc6598813903c2))) (q (q (w 0xe3451a83891702 0x1541408323146a 0xa060c38b4880ab 0xc8e31b860310a6) (w 0x28e430a8d130af9 0x1d825c0c54f157a 0x1e12617c7730c72 0x36863cc8c6d8c72)) (q (w 0x14ec29b831b19ed 0xbc46884e298bee 0x390621985f09a23 0x335a746cc850ff9) (w 0xf847734e8f8706 0x3aae03680aa9d53 0x384e2af8e130afd 0x1dea766c1f30ead)))))))))) (q (q (q (q (q (q (w 0x7ac3de4ae995d2 0x7ac3db4ed98fbe 0xf7c64a4edb8fb2 0xfc420d4ee587c2) (w 0x2ba40f58ecc9dd3 0x2c00888fe9d9b 0xf7c781826d1e26 0xb2c1c689ff0c36)) (q (w 0x98c14d8be891ff 0x25447558a4e97d3 0x153c556857e9d57 0xb246c088f69df3) (w 0xb264d98d9f0ba2 0x246a77dc54f0b01 0x94a485cced1216 0x3b2c3e84f03862e))) (q (q (w 0x1e5a399c7330ed6 0x23744574ecb9db6 0x2ba76dc221044a 0xd941b0828f1a1e) (w 0x89409c8eb51156 0x5043124d0f8442 0x50c48281d30172 0x1cc439486990d0a)) (q (w 0x22940a0c4b918fa 0x1e643ed87731ace 0x1ddc0a088a89e0f 0x18d43ce8d530fbe) (w 0x18d446941419e0e 0x3c4631a88d89e0f 0x3ccc0a0c1411e85 0x379478ac23918f6)))) (q (q (q (w 0xb8402a81e91a1e 0x3c6e0f587b09a1f 0x62791c0551bc9 0x4ec5748d7b03e6) (w 0xeec1de831713c6 0x31ec1af83650282 0x3ccc77e8d0d051e 0x2aa41ef83e31e46)) (q (w 0xb846878a35083e 0x8946f249e38b16 0x7a478a8f229a1b 0x35ee1788e6a9a1f) (w 0x343c6f282391e66 0x1544f184231a1a 0x3436537857e93c7 0x1714218853308fe))) (q (q (w 0x9a416282cf101a 0x162c20c8de51dfa 0x278c1c4838300aa 0x39ae0c88a4e9a1f) (w 0x50277ec1391bca 0x8e463d8f331af6 0x50602a8de503d2 0x3bf40a08eff0841)) (q (w 0x278c1c183891a1e 0x51430f414180aa 0x1a1448280b90c42 0x12e463e87310e52) (w 0x5060a080228c3f 0x278e46382f10edd 0x25ec6cd8829049d 0x37ac79085db1b3a))))) (q (q (q (q (w 0x2cba0a0c1410632 0x2d92217c42f087e 0x3c8c01145db889a 0xa3c4fe803b17ee) (w 0x2cbe1c5812d06ca 0x28c01187031bc9 0x10740f4821d046e 0x35cc18c8b2f0846)) (q (w 0x35120a0c1410716 0x3ad4381cd17051e 0x343e0a08ec4965f 0x20434c81110e15) (w 0x317463e84d10e62 0x216c0f482390ec2 0x15442987c710a2 0x2a3c201470b8046))) (q (q (w 0x100e20f8db91552 0x216c42c85a70e15 0x343c0d584030c6e 0x344434a470b8282) (w 0x8e40e88d118eee 0x1f7c05288b502e2 0x6ac45481e900aa 0x1ef476284030046)) (q (w 0x1c2c4698d5310c2 0xa9c2ee44038282 0x239447386210bc6 0x2d4c45442a78b4e) (w 0x8e43ef877702e2 0x29c2385c1e9044a 0x13444a4899106b6 0x23966f5885710a6)))) (q (q (q (w 0x239e28a8dcb0b05 0x13444c88a6f162d 0x239631b88e49293 0x343c01180550806) (w 0x344438544038282 0x239c4a4470b8472 0x1ef445488b50e16 0x23144698d5310c2)) (q (w 0x8c6f580550806 0xc8a201c1411a1e 0x1cc2191c0550462 0x44463e81f315ae) (w 0xbec1b287610e17 0x1f1c75b85a7051e 0x21643c28c9910a2 0xbec6af4a7185c2))) (q (q (w 0x18dc5384d119b62 0x107c1f88a350046 0xec5fb4a718846 0xd9414789fd1b62) (w 0x29c47364bf7825a 0x108c55483f117ee 0x8c02a8323083e 0xd465e8a7c8647)) (q (w 0x35244a88eab0216 0x2392538c2310272 0x371a472c02300aa 0xc8a53ec11102d6) (w 0x504687840311ca 0xd9438587768647 0x2fdc14782fb0f3a 0xfc417080a51026)))))) (w 0x107c2118aa90fbe 0x15445a8231146a 0xe17 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,163425615864568328255403278342),(5,1026919682631073927),(8,1026919682631073931),(10,1026919682631073939),(12,657604719695413264),(15,1188999232510689289),(17,46),(18,100957333674368742474727496),(27,68915671629080378624761991),(42,106115153797167),(44,703177749821700552591606407179),(48,6774572421017909044438524787998786),(59,16308854923),(60,16616688715103144019930474951534026758),(61,1139547611231699126),(64,115461070446742),(65,58337054090517623562469515),(73,12322888955985366491143),(81,8265010643666361106462),(86,10604380303),(87,1026919683100868776),(97,114910240563337),(114,282270278373146871828672757766),(115,9298280542513306992820),(116,544757696257681158551681302668),(127,1013428676367556761),(128,1139513522210095258),(130,64383048328715367900954771),(160,1135043458492752055),(161,1072082975572320985181528924174),(185,163425615864559321056148537350),(186,16309223559),(203,614081735544247590632118542358),(210,626472622208469602206330650777),(213,133603012305055),(216,121508115734677),(230,6288294709540321106910483858055195),(238,5866771764703841624203),(290,80273610948643),(295,873790146729820294),(296,873792345753075846),(297,873796743799586950),(298,124804368777350),(300,14905419600110310195234),(301,873791246241448070),(302,873793445264703622),(303,873797843311214726),(310,107214464712872),(312,247607957310063223079140941863),(316,138549069242398),(317,1139547611231355057),(319,12215189671),(320,106115422896285),(323,1121502422637977753),(324,139104932790485),(338,1121502422705283232),(339,511845831598309714870363812961930837426223),(340,1342104577746755594),(345,102266125508746),(348,2515266397298923036788905084207132),(352,103366643654795),(356,5132063721130491542552068062871720),(363,138550948593688),(377,123616834470152191827386402),(382,105565532856492),(383,837764100167827615),(385,2028404386284037923462673126735878),(386,87421308977176),(388,6272586602631016144947),(390,87971601719435),(399,837769598330101906),(400,1089971177462849682),(401,9298276011972355924089),(402,1089973376620322962),(406,1819518576525467666),(411,139103322177744),(413,8929075414271926919334),(467,74960522106096258303393944),(468,537324012315302589081849135248),(476,824246703410520199),(490,7084252354570109820987),(494,2515266397298923014271456770277404),(509,76471642491624498616574016),(513,9298276011972356178041),(533,824246153117777944),(535,9150593982338612879543),(539,828762947488833683),(540,14942313105852063088706),(552,299615645461932312131952443417),(553,1468229558448218118),(555,13423403142),(559,12987016787981905813536),(562,133603012305049),(570,1049431081818857606),(574,181424519471114),(576,1013425378637856907),(578,53199119357155448965939336),(586,15906521293),(587,111611974123661),(612,23757471843),(623,19647258430254539801411598),(648,1121521666105114818),(656,9187505493132019597506),(658,9187505488733100589209),(681,1139536064882999490),(682,1026942224498704541),(689,75264044999732556069077149),(708,14295441555),(709,1982691),(710,125903880405126),(712,37480722217142522764345388),(713,62476231120297846563851675032787419202),(715,8597196167026025447579),(718,139104597057709),(720,31435871654537908059422734),(721,13208332681418425950255),(724,810742502202212376),(727,16644907176),(728,15638003880),(737,76473745632148872733720770),(740,1026919682631098536),(742,8412728714190879137937),(746,1139531665762648237),(747,138554371571884),(748,34156139337730741036646417),(749,14496096279),(755,13208395741161340067878),(759,134704335896755),(765,13872496542212319518776),(766,1026931779137937562),(767,824246703410528401),(768,972886384183664778),(769,1008906933858443360),(771,1121529913448792245),(776,1135043461982863572),(777,1135043461982863540),(778,1117027414004367540),(779,42041866003500986642781549227893072022),(780,1135043461982617780),(783,20106926475566760036046936175720669198),(785,36574286124867380446691360),(797,213863334035514),(805,98967590600782),(808,134706416558269),(816,14351864145614343323654),(817,1008893738108371040),(818,14499438098204019736582),(819,14647012050793696149510),(820,14315123789751604543522),(821,2312442300355490579888528234397714),(822,14942159955973048975366),(823,15089733908562725388294),(824,15089887040847405711394),(825,3449143),(826,3023169),(827,1292559484488826894),(828,7464540800160039567491540285898769),(829,750248187656341085507639566350),(831,3350793),(832,3481873),(833,3514641),(834,3547409),(835,3449113),(836,3547417),(837,1292558934397468686),(838,123615100178952994481725446),(839,3547421),(840,3023135),(843,14315123807345938333762),(844,3547423),(845,14499591230488700059682),(846,14647165183078376472610),(847,65288783422201560281809041),(848,217711624732730),(849,219910647988282),(850,87971601784979),(851,16308715659),(852,3186987),(855,10551974489564368805902),(857,3481903),(859,34155991687194967395319822),(860,76471679376098848704438396),(861,8265118726203019632697),(862,224308694499386),(863,1589801458478759958),(864,2548015),(866,1292563332980850710),(867,3547447),(869,13872496542762075086873),(870,623997044472097261801946415304),(871,80273610948675),(873,626472622208469602207538938050),(877,3547457),(878,3187015),(879,100060793004071),(880,14647165200672710262850),(881,9298276039463033012434),(882,15052993570294320398402),(883,3252579),(884,3187019),(887,3023183),(889,3481935),(890,3514703),(892,100615380738087),(893,3285347),(895,80273610948709),(897,8929061902373466046641),(900,14765670605),(901,41874596827895603374965202293929664559),(903,13208413754460270772294),(904,711649014735487006),(905,80273610948710),(906,837768498281513075),(908,3383655),(909,2941263),(912,11142297321521979711530),(913,29319845686869884500394006),(914,1089951383434608754),(917,34156139261156903524630560),(918,80273610948720),(921,1008893188419747873),(922,66801121396443998319747208),(923,702641815480746012),(925,1896081971361808440),(926,1116972981198831736),(929,9335169510015715664027),(930,136355885326525),(931,4316799350066922192914),(932,3579064710499651502097),(933,837771247530205330),(934,1368201),(935,1139547611231748280),(936,824256598411174023),(937,3383631),(941,139103389196475),(942,76473708738656327737770163),(950,477896845173195353846318374943),(959,684627416971264024),(976,11806208973589243494429),(977,7084391984856363483200),(991,1089973374204067974),(992,869295894494912657),(993,1769667),(1008,1139516820946133137),(1009,1013428677173059743),(1011,819735405792378934),(1013,837749804301860922),(1015,864771402066083904),(1017,14161469587),(1018,34156139261156903793066016),(1019,279803768576604355822398652430),(1021,80273610948686),(1022,1008886590141939808),(1023,133605831188693),(1024,9298276039463032750258),(1026,24181431311140196295327758),(1028,23879015370781403396653070),(1030,106115422855322),(1031,106114483200145),(1033,1135006073687965820),(1035,1121502422705299616),(1038,1094477526137757864),(1040,842273746773524627),(1041,1121502422705299632),(1042,16376553698),(1043,1026942225639629000),(1044,133603213631627),(1047,133605159788691),(1089,1292595222710714416),(1090,1094477526070378630),(1133,16309223622),(1134,1008885488952279089),(1135,133605159518355),(1136,105562780868657),(1137,12322934001327489499206),(1139,133605763915936),(1140,1026942225639678146),(1141,111228259602855062919766096),(1142,11142049619144025038865),(1143,3383583),(1144,2629919),(1145,1445673074652561430),(1146,136904768757944),(1147,1139516821147631786),(1148,1117015860474355808),(1149,1117015863091576921),(1150,2629935),(1151,76171513983568989845381297),(1152,1292568830941724704),(1153,837771247731761298),(1154,3449209),(1155,1445722007819452472),(1156,1445722008624889912),(1157,36574286196933771584536624),(1158,9150593986187708997784),(1159,1026940025743884441),(1160,3383599),(1161,851282596369686674),(1162,299615645461932312132019552281),(1163,36574286124865180886564896),(1164,12986944725439260139551),(1165,13872496542763753201752),(1166,9298276039463033053394),(1167,76169411027718040785748122),(1168,1589788262728417302),(1169,1139544861982597307),(1170,106113543643278),(1171,100617260548153),(1172,16309256394),(1173,1026940026280878283),(1174,7084261359569871495198),(1175,133605830647955),(1176,307042076661049923723839471650),(1177,34156139369243293977493518),(1178,11806425149669892284448),(1179,14206428078128464511811598),(1180,702623118883528763),(1181,1026932878515314823),(1182,1008911880251637793),(1183,111225640025567413313937456),(1184,1020099166546597742856454406176),(1185,73450582312183234219262006),(1186,100615985512590),(1187,11437526296992653131814),(1188,1094500068877729986),(1189,14027399318),(1190,14508844018487257410519054),(1191,139104596893867),(1192,1013416029701980302),(1193,995401079087431744),(1194,76472675527300427052957836),(1195,8412728714191080497306),(1196,136904768422041),(1197,139104462938299),(1198,19647258394216945615552526),(1199,851266649557827642),(1200,842261101920067731),(1201,1013424278857834649),(1202,1139513522008596634),(1203,87971601793177),(1204,87971601784974),(1205,34156139369260888915304480),(1206,123705729695897),(1207,7416311780993062305928),(1208,6973580914923319853086),(1209,3514721),(1210,2892097),(1211,29319845686888028321480733),(1212,24181431311148993462222862),(1213,1094477526137757862),(1214,86322065752122),(1215,1134987379708313724),(1216,9298010295745849467036),(1217,76169447916704787734986908),(1218,123709823385753),(1219,9335079445721964413122),(1220,1139531664957218976),(1221,1445681871819423758),(1222,106113543651481),(1223,878304192523108507),(1224,15101214925),(1225,1802435),(1226,3383607),(1227,36574286084320138514333728),(1228,1400655221998616608),(1229,19647073926779507122053142),(1230,1292563883072208918),(1231,16980418780),(1232,2547999),(1233,12416508038),(1234,3547439),(1235,9335079437474352136386),(1236,3514655),(1237,136905573728409),(1238,9187573042176412975271),(1239,9335079437474217869466),(1240,7121280982050149761170),(1241,16980418748),(1242,1139547611231617208),(1243,869297544769192109),(1244,133606032556210),(1245,16309330098),(1246,1139516821147631770),(1247,2892079),(1248,1589797059895279630),(1249,29319845722916825407553568),(1250,102815008735374),(1251,14496743571),(1252,824241204979908742),(1253,1597590),(1254,626472924476817994559859818664),(1255,19647258394225192422604814),(1256,87971601760403),(1257,29319698112943136232964110),(1258,29319698112943135964528654),(1259,1139547611231748312),(1260,2744607),(1261,34155069304946488477171729),(1262,14765211723),(1263,1135044011537080521),(1264,954867036932235413),(1265,79171682705455),(1266,1134992872366907451),(1267,837755299443515453),(1268,8929061886975671803965),(1269,7379494858986439647366),(1270,13208413754460270542886),(1271,19647110820264355939139598),(1272,80273610948654),(1273,116560246309013),(1274,7563885732483294199948),(1275,133601334313099),(1276,14508844000472858901004302),(1277,100616656593031),(1278,11275657350),(1279,16711983288),(1280,842274297670213779),(1281,3481969),(1282,1914091971019407408),(1283,1116994424628682904),(1284,11806208971939372072977),(1285,716158662750707862),(1286,87421711761561),(1287,1116998273120780461),(1288,14497112214),(1289,1026936727209074888),(1290,65289669010057027776749704),(1291,9298010295746184970396),(1292,9335070427526318096539),(1293,102816753819802),(1294,869282149794267286),(1295,16624574905800796888285198),(1296,2028404384168011861222355525255174),(1297,13872496542762679066649),(1298,55616823422433217888854151),(1299,19647258394225192691040270),(1300,1116976274834137143),(1301,8929061901822569136274),(1302,120960373448863),(1303,8264857500385557954656),(1304,111225640025575111036100625),(1305,13872496541113814548536),(1306,101167351988383),(1307,13557522579),(1308,1117027414004408500),(1309,19647258430258388293386262),(1310,8412661165696778182803),(1311,133051108532248),(1312,120960373448851),(1313,1121502421899804825),(1314,58336906516558436010918024),(1315,139102986403949),(1316,139102985756733),(1317,1139547061408506029),(1318,1597594),(1319,1013416029702013078),(1320,9297875170711779197052),(1321,1139544860908855483),(1322,9664208945),(1323,79169199677487),(1324,1116998270905163831),(1325,16309108890),(1326,3449191),(1327,8412728729038313029826),(1328,106113543676046),(1329,14094229639),(1330,1026942225169875094),(1331,14094508182),(1332,123709353934998),(1333,9039931536143424225474),(1334,111613719044246),(1335,1026944424662892738),(1336,2542591241991197036417249406239474681858162832),(1337,7084297404314104045593),(1338,1013430876397363357),(1339,118760880169110),(1340,134702725243050),(1341,1116998273120706712),(1342,133605963816983),(1343,76171514204266814009671880),(1344,1026944424931295426),(1345,136903694032953),(1346,1121530462936432840),(1347,1121515066820534441),(1348,14094393483),(1349,100617260548230),(1350,106115020226720),(1351,106115020095632),(1352,16912957542),(1353,123709555384477),(1354,123708816728209),(1355,1013428677709660310),(1356,9298280542513307254996),(1357,720663361889640587),(1358,8539496118570289373311757392994342),(1359,1094477526070509718),(1360,123709555318944),(1361,100617260679225),(1362,1094477526070542490),(1363,869297544030929050),(1364,106115221528736),(1365,123709823721632),(1366,9335169527061367455961),(1367,1121530462131003561),(1368,1013397337668722827),(1369,12987016787981636993041),(1370,34156139369260889183739936),(1371,16309223574),(1372,16980222106),(1373,299615645461891771489036132384),(1374,139104597319868),(1375,136905573867689),(1376,136905573990569),(1377,195614173317910347790000766993),(1378,14160887867),(1379,15638003879),(1380,14094540954),(1381,6973675491067398676618),(1382,1094498968359362743),(1383,1013430876196315281),(1384,136904298872982),(1385,16926990841650492131713038),(1386,11806479192865420607517),(1387,1950076232918024206),(1388,1094475876803010707),(1389,103366643826847),(1390,869298094524833945),(1391,8412728726838417309849),(1392,1292586425275514912),(1393,29319698112917294823981070),(1394,1139540462862344379),(1395,10551803340134145040406),(1396,5829873772406635765784),(1397,716156463458951310),(1398,87971601817742),(1399,100953275647418391828496463),(1400,29319698112943136233275424),(1401,1292563883072307222),(1402,29319698112917294823981078),(1403,7084261355171288047631),(1404,1094477526070411403),(1405,12987052816778052313120),(1406,869295894494970001),(1407,11879637126),(1408,130304007536784),(1409,500916249596007452038377671161135122415682),(1410,828762948696940713),(1411,869297544769020057),(1412,14094090383),(1413,55616491349509745386070151),(1414,9335119975917305544858),(1415,4612122915974116999197),(1416,14497235079),(1417,309521583996816496009782427728),(1418,1013416031648391321),(1419,118761350299842),(1420,109413756493959),(1421,1121523865061089449),(1422,111225344855148633803726895),(1423,136904298954960),(1424,14094090329),(1425,101167352135848),(1426,133605428011155),(1427,824256049930616982),(1428,1090000867028189339),(1429,950360688727310483),(1430,1139547611231781084),(1431,8929061902373466022032),(1432,1094475326040572063),(1433,810742502202245148),(1434,139102986281117),(1435,36574286156395326617550880),(1436,76472970796831386533118140),(1437,1121523865061171353),(1438,1508759207657734176),(1439,29319845686895725909377038),(1440,7489814993672769626129),(1441,1117026313284288662),(1442,115462278439051),(1443,1589832797848731696),(1444,869297544366366874),(1445,15235514578),(1446,869297544366383261),(1447,76473561164708137047490754),(1448,87971601760395),(1449,10551893412126692425745),(1450,11806479192865622065184),(1451,96718234826095207838384153),(1452,34155991763778151293124625),(1453,1089973376486047912),(1454,1139540462862344349),(1455,9335173998771600531624),(1456,65288746528717261354746001),(1457,8412634140800210690201),(1458,14497136663),(1459,139102986395821),(1460,720663361621205127),(1461,7969714099905478418568),(1462,824246703410593939),(1463,1103514961828012178),(1464,123705729687694),(1465,1139547609687875765),(1466,4464548965583463874585),(1467,869295894427861136),(1468,123709823819936),(1469,58337349238422802915295372),(1470,34155991687204313848217632),(1471,16308625543),(1472,76473708765680672737493136),(1473,9335169527061367455956),(1474,7121285486748886106257),(1475,14094033031),(1476,29319845722916825340444701),(1477,118761349963929),(1478,9335079443521531822237),(1479,70427898814747242860322966),(1480,11806461196059701379097),(1481,8929070911221921120426),(1482,1089975025887764626),(1483,8412728721890614984864),(1484,720663361889706126),(1485,819754099772031030),(1486,133605831155925),(1487,1139544309341053111),(1488,14496743495),(1489,307039356319737415769300418588),(1490,8412584596254762442891),(1491,62871706699349633019265160),(1492,121510532047046),(1493,29319845722916825407619104),(1494,103916332474506),(1495,16308740235),(1496,133605159788697),(1497,76473598085222827482857652),(1498,14765211787),(1499,14765482123),(1500,65289816507440175504367752),(1501,1139516821147566234),(1502,103366643826845),(1503,1139547609419415733),(1504,1135043461982617789),(1505,14094483479),(1506,14093443095),(1507,4259546203733792019200943212191770),(1508,73146911988722182323912850),(1509,8929066404872709161106),(1510,118760745910407),(1511,9335115471767922434203),(1512,1139544311153000629),(1513,133605830877331),(1514,76473745663678469782438082),(1515,139104597278893),(1516,10551785325185745502233),(1517,9335174031210213744834),(1518,9335079445721964552386),(1519,1094478076094898330),(1520,1121529911972421813),(1521,623997044361322215168565248160),(1522,106115490054193),(1523,1089950282311655439),(1524,76171514204247570341306537),(1525,1121523863249158325),(1526,34155991763778153507848224),(1527,87421510336647),(1528,247605539200120032794440384522),(1529,6715331001493094449206),(1530,819742553758736438),(1531,55617340021349170982101088),(1532,1116992773347090489),(1533,100616052662419),(1534,102816283836555),(1535,102266796220470),(1536,9298167906338033598497),(1537,1445681871819456526),(1538,8412728729037172129949),(1539,115462278439071),(1540,102816485294234),(1541,869291496448450713),(1542,139100771664029),(1543,1139513521471725722),(1544,1139544860908757171),(1545,14765605011),(1546,68916778523802841729384472),(1547,1013412731167154318),(1548,1094478076094881962),(1549,869287647553724561),(1550,1139516820744831129),(1551,1094478076094660755),(1552,869295895300268189),(1553,7121294492848293650486),(1554,139102986313901),(1555,869295894964723857),(1556,103366643761299),(1557,1602473784304346536324238242103311),(1558,869296444452053046),(1559,133053390389264),(1560,7158183480144327598234),(1561,1026940026146586778),(1562,9298023808193931870364),(1563,6899906535768877908119),(1564,873796744135131270),(1565,8966135548799832473746),(1566,10738720915),(1567,14564253830),(1568,14094090374),(1569,10067533958),(1570,16309305522),(1571,16309305525),(1572,16616688737389691836617105506075492358),(1573,1094498966748709010),(1574,67707852650140067815456912),(1575,73147133372170714242826386),(1576,138554371711148),(1577,7121289986500155670672),(1578,102815075917971),(1579,5866749245605387747352),(1580,1116971880478531599),(1581,1139514620849135674),(1582,837748699420827695),(1583,15369437304),(1584,1445681871819456550),(1585,15638012054),(1586,1445686270402904102),(1587,75264635255000071962632344),(1588,124258572648602),(1589,138554371571901),(1590,102264782872600),(1591,139101778206877),(1592,1657439569421631536),(1593,1657454969026912304),(1594,16241180731),(1595,1008906378531954727),(1596,87421510402063),(1597,86871082655759),(1598,13577312602188029493265),(1599,34155733468823776722681870),(1600,716156463526002742),(1601,15101173914),(1602,87421711687819),(1603,837756402579406875),(1604,12987070831177165439005),(1605,160949132097932079029763121166),(1606,12322934001327489499150),(1607,864753256096997423),(1608,9298226478424037605530),(1609,864777994169081871),(1610,1089970077414260850),(1611,1139516821147066461),(1612,837768498281513018),(1613,102816283967647),(1614,846779545692659851),(1615,810742502202261534),(1616,1139547061408456877),(1617,864790096045736000),(1618,16913031354),(1619,7748465777505060724878),(1620,102816753819818),(1621,87421443252359),(1622,1589827849979445286),(1623,76473487157030168680571050),(1624,65289410570967669760229511),(1625,824250002012627091),(1626,14765211795),(1627,9664471121),(1628,8264857502583775559738),(1629,87971601817747),(1630,8301958174457740894356),(1631,133600730308742),(1632,824246152782233734),(1633,9187505475537685807239),(1634,824246152782291087),(1635,103366643761311),(1636,109412078534791),(1637,972864941022429319),(1638,73146948904731627220058258),(1639,58639506901844915804782726),(1640,133600998711435),(1641,1139547611231781052),(1642,6715263404610951700495),(1643,869297544769216672),(1644,55617118610871343442477204),(1645,56523185741243413871771672),(1646,1121502421899878560),(1647,36574175493945280184918033),(1648,7969939295830436675730),(1649,8412728724089973784721),(1650,136905573728423),(1651,9298280542510085734567),(1652,14765236363),(1653,1013431425616298014),(1654,13577348635934797389872),(1655,111225640025577860217970735),(1656,65289410570967669760229521),(1657,1139516821147680944),(1658,103366643605651),(1659,7490215850328657715346),(1660,1139547610761617589),(1661,9335151504963860447420),(1662,120960373448861),(1663,1139544860908757149),(1664,54408192786748712834834463),(1665,138549068783646),(1666,138550948642846),(1667,9187347846252058771629),(1668,1121502422369714342),(1669,5829855740962542395422),(1670,8412728728487684751520),(1671,1135043461781135543),(1672,554655474912271867247554461777),(1673,14295900304),(1674,128107601871042),(1675,8929061902373466046630),(1676,941344690761965702),(1677,123709354041488),(1678,7121294485151041167390),(1679,626464157735231702525732356240),(1680,9187347845151808798750),(1681,842273746303697030),(1682,136903292166328),(1683,995407130697097386),(1684,616555801939071663091001532552),(1685,896308694488260742),(1686,564562320289099202343851950216),(1687,819717261098623030),(1688,100062068351030),(1689,7121262966551994310710),(1690,1026944424931434690),(1691,1013429225384230936),(1692,65288783476248604570755208),(1693,819741997224288271),(1694,837756402579759239),(1695,1139516820879220912),(1696,869298094457921712),(1697,616567892451844588970341572791),(1698,8929061902373466046632),(1699,5030413959608662720540103985078320),(1700,824246703410618515),(1701,9335174031210079256727),(1702,68915893003520612515586193),(1703,7084252339176946802713),(1704,58336611359628461123166238),(1705,1135043453861634153),(1706,720663362090942603),(1707,9298280542510085726375),(1708,824246703410593945),(1709,824246703410618521),(1710,1139516820946149533),(1711,1008885488952279121),(1712,58337459954917691727519774),(1713,5111783784686835339746356487331996),(1714,1121530462734917815),(1715,1117025756146180201),(1716,869298094525046962),(1717,13087727775),(1718,1117027414004105366),(1719,6715326496793754263686),(1720,12322861933837510909966),(1721,101167352135833),(1722,76171477315281164759933111),(1723,139104060448956),(1724,8412728729038312980637),(1726,1094477526137757873),(1727,124806650757288),(1728,8412557571359201657000),(1729,1026919682631073959),(1730,1089950282312196177),(1731,13872496542763753201720),(1732,111228296694536228559487056),(1733,120959836577949),(1734,102815075917974),(1735,16241868902),(1736,68915671624569631903293594),(1737,133056746307754),(1738,76472970675220451356410024),(1739,101167352037511),(1740,1094478076094898346),(1742,1094477526137757831),(1743,9335169527061367193780),(1744,133053390454808),(1745,102815746203699),(1746,623997043402050974995499638963),(1747,102816686727315),(1748,1072103831903888079218748375054),(1749,133053390700598),(1750,13208413754460270772262),(1751,16309223495),(1752,1008905284121591904),(1753,702645114417979425),(1754,5608057922228349820951),(1755,1008885483583037465),(1757,9334921798841802350751),(1758,1589797059895312398),(1759,1139516820946329760),(1760,255032272593907155633241767950),(1761,3772919421276118947909212031016992),(1762,1116992771199459367),(1763,133605964857494),(1764,16309362889),(1765,16309166281),(1766,279803768724178316658479456278),(1767,869298093987979409),(1768,931039112868091513011654033446),(1769,6862873421734660751393),(1770,720663361889624199),(1771,11806425149670160719904),(1772,11806208974138932191257),(1773,873792346222944394),(1774,1008859096243494927),(1775,23878056036510077672480790),(1776,133055940132923),(1777,138553498271803),(1779,16711983320),(1780,105562780344367),(1781,138555110088899),(1782,1121498023584800846),(1783,869298093786661009),(1784,10551749296938616569873),(1785,1013416029702013070),(1786,7490202335131057905798),(1787,91284893901607603404111910),(1788,846779546430816403),(1789,8301908634863651774621),(1790,1288112508703596570),(1791,1139516820879220880),(1792,68917073725751215135105169),(1793,1139516820879220896),(1794,13577312602188029632529),(1795,106115020071065),(1796,1121529912375124149),(1797,68917073725761113021481105),(1798,117570471175457090184601610),(1799,794833976715789493584905240608),(1800,564568668109027014758045581457),(1801,8301994203254759858316),(1802,8412728728487013326993),(1803,1139547611231649980),(1804,299615645461932311582263738393),(1805,13356040359),(1806,10588894999310626013198),(1807,122406174417886809864421391),(1808,950361788171845811),(1809,76472970819351583693226144),(1810,1292559484488859662),(1811,1026942224766820502),(1812,601707171519016290770159386780),(1813,139104060121269),(1814,75264044999739153810210976),(1815,11806461178467179749408),(1816,9150404801458388541468),(1817,51683312953622706023219214),(1818,14508844000472858901004305),(1819,1445673074652561422),(1820,626472923923361617059356541097),(1821,869297544769151130),(1822,9298226471827102130332),(1823,10551893420373096783894),(1824,134156727894211),(1825,1139547609419391129),(1826,67132504457827065467285634022837059613),(1827,15369650290),(1828,5131915129334377348525698933186592),(1829,7158165463545855164550),(1830,279807093454708262015361998880),(1831,34155991763780352463994912),(1832,96723363430780763346690080),(1833,279803768724178326555694850080),(1834,123314123386407213708361757),(1835,299601136580997818180438376462),(1836,1585388571379499040),(1837,136904768684089),(1838,6491118844266153468700924303376398),(1839,8929070911221921120429),(1840,846779545893945483),(1841,76472675437228434505547921),(1842,53198971783200660266270860),(1843,626466575550026989830371754123),(1844,102814740168782),(1845,1013416031581102230),(1847,16912957552),(1848,16240984123),(1849,76472675473257231524511897),(1850,65288783485260751829147798),(1851,8264983604474263158880),(1852,62870046285209169762017416),(1853,55616823422429918951276689),(1854,106392187177829944342790176),(1855,66800826302568819349110920),(1856,702640713217089569),(1857,55314186107630342338822174),(1858,8154420235271450837128),(1859,279803768724178326555963293728),(1860,1116992768381034553),(1861,65289853400915678606860424),(1862,67705712670180088998838368),(1863,869297544702107808),(1864,139104060145821),(1865,98967590600816),(1866,1396198901371297830),(1867,93698687838172068329078806),(1868,7084252339176946802719),(1869,105565599457344),(1870,58035339130936131205513280),(1871,1026919682966642856),(1872,10551803340134145040398),(1873,58337533795946528882434106),(1874,13873068538399537184824),(1875,1139535515060019368),(1876,869297544030838929),(1878,869298093987930257),(1879,138555109621880),(1880,1135009372759752872),(1881,1121497474164662425),(1882,12148154512),(1883,837756396002205711),(1884,79170072092719),(1885,9297996769544877891599),(1886,16912957518),(1887,138553499009120),(1888,10551974491763392094230),(1889,16913416251),(1890,16913416378),(1891,711647912471937057),(1892,106114214731921),(1893,711654513232969761),(1894,5829873772406635765791),(1895,111611772813446),(1896,869297544030847121),(1897,864774698855833633),(1898,864774697848676383),(1899,711652310518341665),(1900,9297870667660967288857),(1901,869283249439637553),(1902,711654513232846881),(1903,1116976276981882958),(1904,133053390503966),(1905,9150422813660022513722),(1906,8929093430319905046642),(1907,869298093786652817),(1908,7121271974300937879709),(1909,12550496349),(1910,626455997486016870419141066920),(1911,810742502202146832),(1912,54408008319310178454085665),(1913,1139516820207952017),(1914,864757656492777536),(1915,9298275989428407902297),(1916,9335169527061367496864),(1917,139103322112160),(1920,1121502421430018193),(1921,7158178974346951868550),(1922,12987624804168506245152),(1923,16912375920),(1924,711652313672720417),(1925,138551350526011),(1926,138551351525440),(1927,465519862336850895076083253388),(1928,138555109081203),(1929,6789212565475876470904),(1931,869295894763380881),(1932,73147133381172415805235314),(1933,8264843959342521901081),(1934,14161494128),(1935,626465366845590828681253863576),(1938,115462278144147),(1939,623995230455957841328267952296),(1940,76471679376112044857458838),(1941,124806851911818),(1943,9298276008121984622681),(1944,1089950282312065105),(1947,279803768576604378913216659487),(1948,9150593983438795243670),(1949,8929174500610688868502),(1951,1139547611231355047),(1955,1135006073687965811)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2575936,get4 s2575936 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2575936 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24143ef81430c49 0x384c398872914e2 0xb3425c809918fa 0x203c210877705c2) (w 0xe24793879d07ea 0x1c2c1b483830716 0x354c45488b50462 0x15419188c511a6)) (q (w 0x100c68780231bd6 0x1ee20a0c1411d5e 0x2a5a0a1c79903d6 0x13044e58ce314de) (w 0xb046a387fc8647 0x367c2e38b81047a 0x4ec0998d4d1bfe 0x10646dd8f29025a))) (q (q (w 0x292c1f289b305c2 0xe2477644038282 0x292c2018cf31a82 0xb22201c14107ca) (w 0x100c747841f0712 0x5045cf814107ca 0x100e6f088528593 0x15420c8b2f0472)) (q (w 0xe245ad470b8046 0x1c2c20e8d410e53 0x1c2e0a082c91496 0x1c2c7018729083d) (w 0x1c2e0a08a4b0592 0xbc42be873118e5 0x3c7427b8da91706 0x14f429b816b1a36)))) (q (q (q (w 0x31ec617854f1d9e 0x4cc13784030472 0xcec6a281390276 0x1540f484150c2e) (w 0xfcc16480231496 0x108a19dc1410e16 0xfcc19d87290e06 0xb240a08a4b0e16)) (q (w 0x185e2a78e288677 0x185a381cb051645 0x3444502461789a2 0x4b40e98f1f0d2a) (w 0x29426880810222 0x22bc44d87d111f2 0x185a385c2e100aa 0x1c2c1188abd0bda))) (q (q (w 0x107438183110356 0xb2401181e90282 0x17e430f41ab8676 0x1dac47c859d0132) (w 0x22cc44d878f1b62 0x8941108edb115e 0x4445a145ed83d2 0x18843a0869903a6)) (q (w 0x23e4052859d0bf2 0x22cc44d87d11b62 0x2bc2f9461f915e 0x167432b8d7f0b32) (w 0x153c75386168b3b 0xe242f6861f0462 0x6ac1b483830716 0xcec164802300aa))))) (q (q (q (q (w 0x2d0a0d5c1e90282 0x17b609c8225043a 0x1a46e5805101a9 0x3b3c52d89a700da) (w 0x4ec099823d0ffa 0x36c42688081025a 0x185a028c8ab10fe 0x17ce268854f1696)) (q (w 0x105c20a85ed00a2 0x6ac1fc83f307ee 0xcec164802300aa 0x261c2c040518282) (w 0x1a445a941ab8a2a 0x5c46db85e30ed6 0x1e3c68888f905f6 0x226c3e88db10f62))) (q (q (w 0x17cc1708853115e 0x1545fb841f07f2 0xcec51a84231552 0x8c0a080511c06) (w 0x7fc3ac45ed8592 0x185e7668ae90f3e 0x187c3c782f91b6d 0x338a30fc7d11b62)) (q (w 0x160459a8b0104da 0x187c2f985650cb6 0x10842ce859b0c12 0xe2c1b48e0300aa) (w 0x1442f683891662 0x50416480230676 0xfdc2f98db08717 0xe24598838b07f2)))) (q (q (q (w 0xcec0288e030bda 0xb240a0802300aa 0x50631c885880a3 0x216a164c6530a79) (w 0xe26467833b8c72 0x23541c5c63910bd 0x164e48285928b3b 0x106a2f6c3f71bdd)) (q (w 0x10cc21745f385f6 0x120c0cb442f8876 0x13ac79c461f89a2 0x20bc18d81330bea) (w 0x4cc4e3462189aa 0x1c2e1bf8aba8d23 0x1c4c3f7872d0efe 0x3b5476b87c88e53))) (q (q (w 0xa4e14989fc91cb 0xb7a502c20d0ec5 0x189251ac2d915ee 0x1b6c48289351dea) (w 0x29c62ba870d0e0a 0x2a5e425820f0f09 0x1fba574c18d15f1 0x4bc574842b041e)) (q (w 0x32ca215c8e5110a 0x3242574c4371346 0x120c1588d9318d2 0x2a2a57bc58b032a) (w 0x1ca2582c3170266 0x3bda597c02315ee 0x2c14597850d147e 0x2d444e44b2f80a2)))))) (q (q (q (q (q (w 0x7a44728b318272 0x2cbe0288b05165e 0x1dfa5a5c8290e51 0x8c5a5850d1052) (w 0x15b4597842b0c42 0x27945ba442b80a2 0x15043e3877b0f92 0x296c29b8197030a)) (q (w 0x2d0c24181110272 0x15b426886210e52 0x10ac0118ec500a2 0x23945748b30832f) (w 0x3cbc028819703d2 0x18d44bf41978856 0x268c410442b8e4a 0x2bdc21546219402))) (q (q (w 0x188608f86208857 0x270a215c1970856 0x392a320c6430c82 0x28066f582551aea) (w 0x65c215812d1109 0x270a574cec50857 0x216448586470c8a 0x1192320c6370c82)) (q (w 0x19044668abb06d2 0x1440118f0d05de 0x1196215819715d2 0x1e9c3e3897d1ab1) (w 0x1ef46ad87de8c83 0x8240fe86410c6e 0x10ac786846503d2 0x1cb2232c051032e)))) (q (q (q (w 0x11947374641990a 0x140c5d8442b8856 0x65e0cb8ae90856 0x399a215c1330fdd) (w 0x3732232c3c907da 0x1f2401188671dd6 0x4e409987ef0222 0x2bde5868d9295d3)) (q (w 0x22141588bb70906 0x1fbc0ca8ae90fde 0xfbc6184ae9960a 0x80c47287a90f46) (w 0x21943c38ae903d2 0x1d4c577886695d3 0x28c45ac87270a06 0x356410d8763097e))) (q (q (w 0x21bc2d387a3024a 0x11e42e38d92965f 0xac44338f3712d6 0x2c1443785a70fde) (w 0x2cbc3e4812d110a 0x6745d14b318046 0x74405b8573091e 0x1cbc34c868512e6)) (q (w 0x25425f8a310e62 0x218c01188e10ec6 0xe3c34f448f90d6 0x11941558e668d3f) (w 0x2d841138bb88557 0x132c155838f009a 0x13f43f78195091e 0x14142848621025a))))) (q (q (q (q (w 0x2cbc3e48b310a06 0x21bc43680230c7a 0xc5c160825288cb 0x1ea4247c3ef078e) (w 0x21946ac87c903e2 0x5fc74e472f83d2 0x1e8c3e481f10f52 0x2ba4232872f1463)) (q (w 0x74a232c19700a2 0x12d4052894111de 0x1dec3c6872f85de 0x2ba60888abb06fe) (w 0x2ba43eb872f1141 0xbbc77589c295d3 0x2cc615883c8965f 0x2282597cb2f079e))) (q (q (w 0x2cbc0114b43896a 0x2c143944b2f88ca 0x8c0288b2f0e53 0x2d2c0ca87289697) (w 0x3b7a394c02300a2 0x4e4397c77b0e5e 0x90a5a5c1110a1a 0x784053806f181e)) (q (w 0x1d4c4a04b5183ce 0x3b7c25a80a50952 0x14341778b510ef6 0x140c2b684ff089a) (w 0x2c143bf8b4b032a 0x65c02887290a1a 0x30c2394c4650046 0x2d2e1f7894182f6)))) (q (q (q (w 0x83c47287790f16 0x14439481e90412 0x289a394c465032e 0xf1c5a8c2a3079e) (w 0xc5c1284b61879a 0x392a5c0c3c9078e 0x188655d83690c42 0x25cc3108b430ae9)) (q (w 0x2e041e7840f0db2 0x11941778b2f149a 0x654310c7290046 0x15c426e8438965f) (w 0x1b44380891b1c8a 0x23bc25d84bd120a 0x10e60e78af50d26 0x1cdc21c81111391))) (q (q (w 0x1bfc12286cf0e22 0x64c0c881870e26 0x1194310816b165e 0x2bdc29e42458046) (w 0x13760f3807100de 0xe3c73a869f0481 0x16642418d928483 0x132c4f982410556)) (q (w 0xac41e68c0d09fa 0x144096888509ba 0x140c39481970ada 0x2c144e44241848a) (w 0x1ca41208245825a 0x9040ca82448483 0x1f3424742418e52 0x1ca40cb8d590f3e))))))) (q (q (q (q (q (q (w 0x9040fe820903d2 0x60c3cf424588ca 0x494741448f831a 0x6240bd873689bb) (w 0x1e7c0bf87108b33 0x7f4122848f0b32 0x90623282410412 0xf241e78eeb16e9)) (q (w 0x14443887970562 0x2ae448742458482 0x303462084cb1772 0xd9414980130562) (w 0x4b445d82ab071e 0x9161208197048a 0x1cb2232cc61081d 0x9161208245160a))) (q (q (w 0x18860ca81930e59 0x1fda120c241048a 0x1f2428688671926 0x1cba122c1110f0e) (w 0x91457481110a1a 0x44401180510272 0x279c2074245825a 0x1b6c50188eb10de)) (q (w 0x15042b9870d0e0e 0x238465b8c6f0a7a 0x1440f380a700e2 0x18e46e388728d3f) (w 0x18e443946ff90da 0x1bfe37f884a8e53 0x15042ad8b890f5d 0x12d442884830a7a)))) (q (q (q (w 0x1cbe2d382ef17da 0x3cea3fbce7110a1 0x238627e84ff09a2 0x1cbe011872f0a06) (w 0x15042ad89e71385 0x11e479b88a091d7 0xbbc475853d1387 0x13f42688c7493cf)) (q (w 0x21643eb89e70a06 0x91434f86ff0e5e 0x904011819700a2 0x356454d8754848b) (w 0x1bfe50287868d3f 0x1cbe0f48d591536 0x1ea44f3c55b1769 0x1cbe39787c903e2))) (q (q (w 0x83c34f89e70f3d 0x1cbc104821103fa 0x65c028824503d2 0x18e456c8872848b) (w 0x12d43c3891506d2 0x79c05588670436 0x1fbc4258b6d025e 0x4b44e3412f80a2)) (q (w 0x1a7e281850d0f0e 0x18e429f84d710e5 0x324c4338c7f08f2 0x212c011812f0d3e) (w 0x70a097c0510fde 0x13c5c68e6307f6 0xfee432886d009a 0x5404383fd037d))))) (q (q (q (q (w 0xfec0af8385071e 0x47c0f887a90206 0x2db4472893d0f92 0x21bc3f7812f03d2) (w 0x65c2b6805110da 0x57a097c2450482 0xfee0818385844e 0xd8e129824f06c5)) (q (w 0x227c31c8dc71149 0x12d43c6812d10a2 0xbbc55d8bed06fe 0x2d6a34fc0230b4e) (w 0x97412f812d1b8e 0x1a443bf858d04b6 0x1a7c281850d085e 0x140c417442f8ada))) (q (q (w 0x232426b853b11d6 0x10bc42c87130c72 0xbbc1228241032e 0x782217c023025e) (w 0x13763bf871109ba 0x2db4770855b1649 0x83c26e8b6d0f3e 0x10bc0f4820903fa)) (q (w 0x9040cb8245025e 0x91625a8866825f 0x387c36481130701 0x1a6412c869b03a2) (w 0x1c3419882eb05ce 0x2cdc5388bed15ea 0x21ac43182450aea 0x96643785a70fda)))) (q (q (q (w 0x140c2868bb10f0d 0x21cc0c787c904b2 0x5ac011834f0c72 0x91459b42599096) (w 0x18e443985f50bf2 0x3dc07880f91642 0x169c42582590fde 0x80c3c3425990de)) (q (w 0x5e40f287a9024a 0x1ea2198c06d03d2 0xcc43e481f1030a 0x3a643e4433184b2) (w 0x1fbc0c581810703 0x1de212cc2590662 0x1df43c4877b0872 0x4b455d837f0f22))) (q (q (w 0xa4c06a43318222 0xcc43b4836515fe 0x2fb41b484ad096a 0x5ac2d38abb16b2) (w 0x6140c7806905de 0x8c120825900da 0x2322149c12f00a2 0x23ac31c853709a2)) (q (w 0x1d4177829310b2 0x65c011824104b2 0x3682149c12f00a2 0x444096877b0c3e) (w 0x140c28688e10663 0x904097818f0526 0x3c4096877e8527 0x150c2c986d4885f)))))) (q (q (q (q (q (w 0x18e41e88b89081e 0x169c42888790f5e 0x156c4c983628873 0x12f421784390302) (w 0xda41bf84b50976 0x18f42d38abb17da 0x270c3eb436385de 0x1c4c475818b1826)) (q (w 0xd8e01182ef06c6 0x1efa21cc18b1981 0x10bc59080f909a2 0x96414983630a1a) (w 0x1440cb8241025e 0x5e409287788527 0x10be0c2879e86c7 0x10bc036836303c9))) (q (q (w 0x5f40c5873686c7 0x1c440c0879e885f 0x7f41078363085e 0x96414981e90412) (w 0x4be1208051025e 0x216c31c86a7119d 0x310212cc12f0482 0x1b445c883311e3a)) (q (w 0x228c05281d111de 0x6143ec87b707a2 0x8c12c816b031e 0x4bc42d805110e2) (w 0x47c6e342598482 0x1edc1e88b750f2e 0x135c29d85410ab6 0x1444388639119e)))) (q (q (q (w 0x47e396885b1176 0x265a149c5b90cb5 0x1edc2fc83d1124e 0x18e446781810bea) (w 0x3dc07880f91642 0x65c12c872d023e 0x90442d805110e2 0x3524320411f825e)) (q (w 0x7f43db87710fb2 0x47c0f482090422 0x47e028812f10e2 0x6fa097c4cd0be9) (w 0x18e44284197844e 0x8240fe879e8483 0x156c29d42598702 0xd8e0fe87108663))) (q (q (w 0xe0612c8a3102fe 0x32d21b1c3630fdd 0xbbc416442f8ab6 0x117c38686db081e) (w 0x2cc41e78bb70a82 0x1a9c2ce44bb914e 0x371c2ce44bb8976 0x12ec39e8133160a)) (q (w 0x47c43a88d11182 0x65439e44bb80a2 0x12f625d811f0326 0x2994088812d0c3d) (w 0x13444d385370882 0x230403a818f0fba 0x3e462044dd912a 0x236426e873d01e2))))) (q (q (q (q (w 0x12f442f859d0c6e 0x1cf225dc11f0976 0x1dd43ee8d49190a 0x82410881fd0f76) (w 0x47c43a84bb03d2 0x244069411f80a2 0x12f607d8b2a8977 0x304226ec19907fd)) (q (w 0x151c3d44543867e 0x63c21c458d90ee 0x164e75d8d048873 0x187e108820f0ea9) (w 0x28c40c682090b31 0x9640c183808b33 0x190610487368703 0x1d8a34dc7291095))) (q (q (w 0x1a7e74087a9040e 0x1b26663806f1289 0x1dea394c1331b8d 0x364a397c7d90e16) (w 0x2d3a2e9c2ad0ba6 0x2c6a3dfc4410b9e 0x1824097482d8b5a 0x20be2738160825f)) (q (w 0x79c29e84d31be9 0x10e609c84391882 0x310a263c9df098d 0x119c22b48c18266) (w 0x24d4177898a91c3 0x249e2698a4091d7 0x2ab22efc2ef0bbd 0x265e28b8a6f0936)))) (q (q (q (w 0x3400b813d1395 0x1b363668a849387 0x1d524f3c1911861 0x4dc5b44a05840a) (w 0x29bc26889909463 0x143c4cf86d314e3 0x8041058756955b 0x237e09888de95b3)) (q (w 0x2ed2502ca050ef1 0xb340474ae9831e 0x210a166c0d301ae 0x2bde41c875f1c0a) (w 0x385a57fc21f0afd 0x15fa582c60518ce 0x6343964b2b844a 0x118c27c41898312))) (q (q (w 0x2cc617b8760965f 0x108c2108a07142d 0x22ec446844a940f 0x10cc00b8c3a942f) (w 0x372c5404b37886a 0x42e077810a9687 0x4325a7c18d1561 0x2da60b081670686)) (q (w 0x286650c82c71b25 0x1e9a502cad91409 0x20ca5b6c7850402 0x37044194b8194b2) (w 0x2e263e48c9310de 0x2e7e01a803109fd 0x1d5a5d8c12d0475 0x2b0a3abc1f903de)))))))) (q (q (q (q (q (q (q (w 0x1d8417b811506de 0x8ac117884b0f0a 0x1f42561c1e90462 0x2ed6784878f1b6e) (w 0x1f223b6c76d1b61 0x2ee63d4878703d6 0x30825fbc1f50ef1 0xbec06c4c0f872e)) (q (w 0x308609b8c389823 0x2192598c2151661 0x4544794c4383ea 0x82c3b54c619bb2) (w 0x160a30fc61f0f1e 0x3cc3a54c678986 0x31ce1c98d728e97 0x3732542cde71509))) (q (q (w 0x337263ac1f7022a 0x2fda543c39d150e 0x8d42c14bf783de 0x115449d42358986) (w 0x1ec40f787d09923 0x2daa12cc25910d2 0x12d43ec4b6b8206 0x4ec5e64cb38f9e)) (q (w 0x187c37f8868979b 0x32d60f680188dff 0x34e2633c23918cd 0x21c2481c31f1206) (w 0x2fe420849399272 0x337617d8cdc9a1f 0x8143bf8b4f0ea9 0x2ac456c4b4f8402)))) (q (q (q (w 0x2d3c3bc8737091e 0x8043cf448f8396 0x2a45024ad98ef6 0x3154247813703ca) (w 0x2ee45fb8ad8891f 0x2d3e25c8b7c95b3 0x28325dcc73118f9 0x14642c14bf782f6)) (q (w 0xf8c10b89409a23 0x60c0bf82549a37 0x350608a8e3e9a73 0x2c5a54ec3711539) (w 0x210a271c4e309d2 0x117a6a3c8c704ee 0x5340df49bf937e 0x26764ce8e3e9a93))) (q (q (w 0x353626182230b05 0x7926acc2f7169d 0x1ada6adc1271612 0x1d8c6f484b90132) (w 0x4544ce4d7390e2 0x1e7c10287589af7 0x2bae0938aea9b37 0x367e3db8209115d)) (q (w 0x36de41d81fd0f89 0x35ea656c5871959 0x2a3c1d34db984ee 0x4541ba899c951f) (w 0x378626280d49b77 0x27326f2c29704f5 0x1cc6cc49cd9afe 0x23c46eb4df597be))))) (q (q (q (q (w 0x1f3c45181cf1bff 0xf3c4ae4e0390ce 0x366e3ab8d9a9c27 0x287a714c4351c81) (w 0x263c5264e4184ee 0x392e28b862e9c8b 0x1ee2733c09703a5 0x3045214e6d8b9a)) (q (w 0x874492816716ee 0x2dde1cf851f024e 0x1b922edc5db0951 0xe8a738c5070a16) (w 0x4c439243a3868a 0x85c6aa81e5026e 0x39d64ba85749aab 0x342740c54f163d))) (q (q (w 0x2942544e83847e 0x3a664ec8c8c9d1f 0x16c274ecb8d0391 0x383c2084ea798c6) (w 0x36460c38d909c1f 0x254712ce2503a5 0x38fc25a8ae09d57 0x9c1428c4895c3)) (q (w 0xb7416d80e100c6 0x1a644d281d303a2 0x18c3374c49865e 0xb7416d80e1004e) (w 0x23bc4888e3f03a2 0x1fcc6204ebb814a 0x8540f047f38012 0x31242074ecd82f6)))) (q (q (q (w 0x73a624c6db0822 0x376089814701ba 0x397237cc6f905b9 0x1c9272ec6db134a) (w 0x77465581e102ee 0x2a4053872483bb 0x8440ee87729db7 0x83c3cc82090f72)) (q (w 0x49c0f481fd0fb6 0x7f410787db0f32 0x3bae093879883bb 0x3bb66428773041a) (w 0x3bd6091811d0e49 0xfc40d98a451929 0x3b6c6aa4a4587ea 0x8343b981dd10e6))) (q (q (w 0x4c47768ef50f32 0x1ee41018eea9aab 0xbec64a4d559aaa 0x53408380d11e2e) (w 0xe5464a4eeb8296 0xbe417d81691ddb 0x34c06881c911d2 0x3bf644888bf1dd6)) (q (w 0xd3427587e10c21 0x34a40b48187064a 0x224417d8c95072a 0x6b40448087148a) (w 0xe6c77643258f72 0x21c192841b069b 0x4a40158a451dfa 0x3c40c287250062)))))) (q (q (q (q (q (w 0x1ee43b9879910e6 0x4ac0908724864b 0x3992308c7b900fe 0xfd41f88c9505f6) (w 0x1ee43088eeb037e 0x70447481688c23 0x34a61a68422948b 0xbec64a810716f5)) (q (w 0x3c5a05ecd29017a 0x2f404383f51a92 0x1dcc3dc83250c22 0x7dc0fd81f10f32) (w 0x21cc0f48d550fb6 0x252c22540bd83ba 0x55c06c8499064b 0x3c5c0e281bf09e2))) (q (q (w 0x22fc17c808707ea 0x2bf464a46119122 0x2dee308834d020e 0x57c0df804d1e31) (w 0x2dee308834d16f6 0x6e42f9c5f31929 0x3252694c34d020e 0x57c02680cb1dd2)) (q (w 0x18441a68b7b1a52 0x7ec0f887730f72 0x21cc0f481e10fb6 0x3252308c0bd03ba) (w 0xd340af804d1c0e 0x6bc08385f296f7 0x1c922f9c34d16f6 0x564068806d173e)))) (q (q (q (w 0x3625bdc1570206 0x13f2694c16111d2 0x14c46948d4982ba 0xfd478b8b7b0392) (w 0x22fc2f982f9010e 0x39ec64a45f39122 0x1dcc2f987b896f7 0x21cc0f481fb03e2)) (q (w 0x77630880bd03ba 0x81c3b9818b1db5 0x1f6c0f2817d0f72 0x2f40f4861103ba) (w 0x5dc76d81e483bb 0x1f6c3b987b903c2 0x1e640fb820d0406 0x2f60f480bd03ba))) (q (q (w 0x5de2bf8c671809 0x3b120eec0cd0391 0x29bc0bb45f399fa 0x7a444888bf152a) (w 0x16020bbc0bd1162 0x7a444888bf1af2 0x3a2308c0bd1162 0x29bc287849d02fa)) (q (w 0x1f6c05e88b103d2 0x1844474879903e6 0x5dc3b988bf1122 0x2f42a888b082ef) (w 0x22c40f481770afe 0x152c2bf4177817a 0x1dcc4488ce303d2 0x1e640bb87b903fe))))) (q (q (q (q (w 0x143c45f80bd1162 0x22c444888bf19c6 0x1ee40ff8773017a 0x3b92308c79902ee) (w 0x11cc618808f1822 0x297c0c8830d0a9a 0x224445f8ec51d52 0x1e643dc81ff0ee6)) (q (w 0x160c0bb81430fb6 0x7a405e88b10b02 0x160a0a1c63d0c22 0x7a444888bf0356) (w 0x2de20d5c0bd1162 0x22fc0d58ce30aba 0x2f445881e91122 0x5dc3dc81ff0ee6))) (q (q (w 0x50e0a188d70f32 0x5820bbca810b01 0x14640d5c57f0362 0x98413380c30c23) (w 0x25440a181e903c2 0x5da52fc0bd1162 0x224445f8a5f12c6 0x50c05e88b103d2)) (q (w 0x2ff20bbc143024e 0x49c0a14963831a 0x3fc061873494bf 0x27aa5fec57f0b06) (w 0x32541a3815f0052 0xa644f0815e9823 0x14a42918c1104c6 0x297c4a881e117fa)))) (q (q (q (w 0x5dc1a68423083e 0x50c05e88b103d2 0x50c28c80fe82ef 0x58a291c0bd1162) (w 0x148c64a83470a32 0x7a4211841f0596 0x148e0a180bd1162 0x32f43b981ed0f71)) (q (w 0xd340f4841305f2 0x22c444888bf15be 0x104e0a18159017a 0x7b43b98d291c29) (w 0x108416883f50f72 0x22fc0ac815d0826 0x2f445881e91122 0x148c1a681770fb6))) (q (q (w 0xfdc762415d8286 0x15443dc441387c2 0xbe43b981ed12a3 0x15fc209842113c3) (w 0x7a4291834d02ba 0x1f6c0a180bd1162 0x27843ed415d82ee 0x54c2bf834d02ee)) (q (w 0x2f445881e902ba 0x104c210415d8286 0x50c0f4834d02ba 0x104e1f98ec482bb) (w 0x1dcc17d8c951dca 0x5dc3ed87b903da 0x574211841f0596 0xfe4762417783d2))))))) (q (q (q (q (q (q (w 0x57420f8177160e 0x364a0a1c14303d2 0x8144a8415d8936 0x50c43980bd1162) (w 0x29c5b841778ee6 0x126e0bb80bd1162 0x148e77a89d10e49 0x7a40bb8cab0936)) (q (w 0x1f6c0f78e6c8937 0x22c444888bf0936 0x5dc0a18873017a 0x224445f8e1482ef) (w 0x5de0bb80bd1162 0x1ee40fc8a0d0fb5 0x21cc0bb8773040a 0x8143dc817d0286))) (q (q (w 0x5dc3b981f90fb6 0x3b6a0bbc14310e6 0x3534602449b81ea 0x8044a849d18afe) (w 0x50c43981770f32 0x7024a8c0bd1162 0xcc24f0c07f02f2 0x338c27085f302fa)) (q (w 0x1ee44e889510b02 0x82c10087db0ee6 0x21cc0bb879903ea 0x7a405e88b10286) (w 0x2f1a05ec891117e 0x229428788b1096a 0x5ac0be87db119e 0x22fc4d3833108f2)))) (q (q (q (w 0x110c28180bd1122 0x2320a1c4e10be6 0x3cc44bc4177842a 0x14f423c88a517ce) (w 0xa8c3b9882b05da 0x25041e488b1042a 0x346c439817b1bf6 0x126c0f149519122)) (q (w 0x126e0bd82151d9a 0x1b6c20782ed0045 0x1dcc79885750e1a 0x2b7c10c80e893a3) (w 0x126c24b89d11162 0xfbc2f9853d08fe 0x2f445f8951079e 0x346c439817b0a06))) (q (q (w 0x25420a1c1431122 0x70a0a1c14307d6 0x196a0bbc1c702ee 0x12d473a44978b6a) (w 0x22c446a8b910937 0x243c53785110f32 0x21cc2818891117e 0x233c24b83cf07f2)) (q (w 0x3b14637847f114a 0x14420a1c0bd0286 0x3cdc46745f388fe 0x1f6c28180bd1056) (w 0x229453788b108f2 0x50c44888bf08fe 0x27466c58ec492a3 0x233c52fc70b1191))))) (q (q (q (q (w 0x224445f890f0f32 0xae42074bc78a06 0x1acc36882dd0822 0x7444a6869511de) (w 0x362a15cc2ef014a 0x4545704bfd92a2 0x22c40288845114a 0x29bc28888cf0f32)) (q (w 0x196c41585cf121e 0x2f444888bf07f2 0x27440a187db0a06 0x2f1c46a414392a2) (w 0x2f1e44888bf0a22 0xacc5e385cf1b25 0x50c4398b351056 0x2f44a889d117fa))) (q (q (w 0x286432d414399d2 0x14f4265844b0b9e 0x22fc44885530a6e 0x12d42be88b092a3) (w 0x5ac29e49d1895a 0x2f46c982a3129a 0x1af250cc5c708f2 0x3aec16d81d1076e)) (q (w 0x1cc439389a50d32 0x202c4478a190bc2 0x275250cc4a7017a 0xf6c6eb49d5896a) (w 0x18ee31d8696978f 0x14425fec21d03c1 0xbc44764c118b9e 0x35560c8853c91db)))) (q (q (q (w 0xf323a8c7511515 0x129a6fdc31701e2 0xd0432c46ef8dde 0x39b601780d49ccb) (w 0x39d61d083990b91 0x2e5273dcca91725 0x2fe45c04ecd81e6 0x88c67185809703)) (q (w 0x1594117857e9dd3 0x88c6a68e229dd7 0x183c1a08abc9c47 0x159410c857e957b) (w 0x11e40b588049ddb 0x256277ec537135e 0xa8c1e24eff8742 0x2f5c29785c49e13))) (q (q (w 0xa7c32585d1129e 0x18142f8807b070e 0x226a03dc9b513ae 0x83c3e78941091e) (w 0x104408a83cf03d2 0x19cc36883550816 0xbbc16c86b11222 0x21ec151881f0dbe)) (q (w 0x1e3441c863910a2 0x1f3c0c88308853f 0x266c4ca811506a2 0x1ebc20582010da2) (w 0x303436f82ef079e 0x1e3414f881f1726 0x214467c83691bda 0x18c441c88a50c72)))))) (q (q (q (q (q (w 0x219c32585ad1636 0x21ec2e18cf91146 0x18e4428875b113e 0x171214fc07b114a) (w 0xab45b383ed1a4e 0x229431c8851053e 0x32a4325429f80f6 0x19342a98aaf0c5e)) (q (w 0xc262e8889f10f6 0x2dbc325882d0895 0xc2432c8b730c1a 0x227c43d83c51852) (w 0x266a184c5d10eb6 0x214240fc11503ea 0x1ec45286390612 0xfa4560864a8613))) (q (q (w 0x18e442883090c9e 0xa7c2e8807b114a 0x2a1203dc29f0b6e 0x162c4eb86051b92) (w 0x32a4317407b80f6 0x7d4630429f8c1e 0x20b674488668613 0x24c2542c2f70bc1)) (q (w 0xcbc1ec828500fa 0x103c16e80b70bc2 0x1a143938bc7126a 0x1bdc3a986db134a) (w 0xf8c1e4407d840a 0x18a41a283a4850b 0x240648081d09853 0x2faa630c1030381)))) (q (q (q (w 0xe5c3034beb8682 0x18ac1d186308c0f 0x24d40528c028747 0xbbc40f4c0385de) (w 0x3c5607d83209bdb 0x8d278cc4bf0ae5 0x38544c382358a52 0xb3c6698e7a8a53)) (q (w 0x12d42ba42c5858a 0x3c6464b85e09cf7 0x29e432b4c97897e 0x14943194f1f87d2) (w 0x19fe33f8e548c67 0xb7c03282e517e1 0xb9604c8d7105ba 0x15fa57bcaf71065))) (q (q (w 0x28cc4204bf19502 0xa5c74f4a33908e 0x3a726b8c421083e 0x288274ec04f0196) (w 0xa2c00e82bf0666 0x52420880dd028e 0x1454556401d83a6 0x14dc67b853a8293)) (q (w 0xafe75a841c8517 0x1032199ca81163d 0x23cc206401d803a 0x4cc09d872c91e7) (w 0x217c1b8884a9443 0x23541b88934955b 0x21a267bc84510e6 0xac45e44ed59daa))))) (q (q (q (q (w 0xbbc16c496392c6 0x205c47f84229793 0x153c76248ff871a 0x19d633a8b1c9e43) (w 0x3c844b9845f1161 0x3c8e2a08dd70db2 0x269420783af0e41 0xec45134f278db6)) (q (w 0x38dc2074f2d929a 0x3cb41d783b71c6f 0x37fa797c2ef014a 0xbbc79681d1075e) (w 0x1bbe37785e09e5b 0x31d25d3c491174d 0x2946464f338a82 0x2e8c24388a51056))) (q (q (w 0x223c57a87230a0e 0x1a54379863d117a 0x229279ac0bd039e 0x1e645b28f35096a) (w 0x112c22c84551922 0x66444888bf0996 0x22c40b588cf0b9e 0x375a79bc1430afe)) (q (w 0x156c6c546758cea 0x22c411888729e77 0x4444e88f351e5e 0x324427f88a50f32) (w 0x3cdc22c84551056 0x264c0cc84e50896 0x50c42e80bd117e 0x5ac63787db0a6e)))) (q (q (q (w 0x233c2e7855b0a7a 0x6a479b49d19b26 0x1f6c6c989d10cb2 0x304c392853d18de) (w 0xaca4e8c55b0a6e 0x27464e8855b166a 0x156c0a185351621 0x196c1fc88729827)) (q (w 0x156c41585b51e5e 0x233c452885d017a 0x115427f81370fb6 0x22fc60983311426) (w 0x274423f855b0286 0x1c940c0842e8287 0x89c67841438286 0x274654984c4885f))) (q (q (w 0x3684771837f122d 0x304e05280229527 0x11e442884b50dde 0x215c2ad8993134e) (w 0x1bbe42d85c705c2 0x13ac29d8b1112f9 0x264c59c44e589ca 0x139259cc8570ab6)) (q (w 0x132c29b44e58ab6 0x3cd6265833099e3 0x156c59c84e50cb1 0x362272c1430c72) (w 0x1d242628c2f0086 0x2144223856d0dde 0x1bbc53784028ddf 0x264c29a84f30a06))))))))) (q (q (q (q (q (q (q (q (w 0x5ac22388570ab6 0x3cd40be8ee112fa 0x6bc0d481b319e2 0x316c2ad864f1e6a) (w 0x131425d8c7e835f 0x1d24617804310b6 0x7f42b68851088e 0x12ec2818b108977)) (q (w 0x264c42b89a708f2 0x12ec77c84028977 0x6a40d98ee10996 0x257c0b5897d02fa) (w 0x6bc2e18c5b0c7a 0x111c42b855b1326 0x50c31c84e51e6a 0x11fc1598d928353))) (q (q (w 0xff40d4844b0b9e 0x215c2ad899309ca 0x364a0d4c1430c72 0x4ec28082b30a6a) (w 0x11546d083091062 0x5ac22088571922 0x18f415c885a835f 0xace42887e910aa)) (q (w 0x25f40be81af1dc1 0xf3c2ad81a9166a 0x50c31c863d12be 0xace1598022835f) (w 0x2aac20181fd0332 0x18f44af855b0352 0xaca15cc1430c72 0x257c0cc82b903d2)))) (q (q (q (w 0xace0a186390c7a 0x74a15cc5ad1dfd 0x28ec477830b1856 0x376408a836f0da2) (w 0x2c6a1fec1f50c72 0x36841fe88310a36 0x21345c185ad0572 0xff622186390fd2)) (q (w 0x3b8c5c889751231 0x1faa25dc59d1b42 0x134c22088571922 0x6641fe82b289cb) (w 0x18f44af83cf0352 0x18e42ad885118b6 0x4dc01e42b38286 0x11542888601173e))) (q (q (w 0x110442b87eb0096 0x3b842218b8309a6 0x316c0d783310566 0x264c0a186390352) (w 0x5f40bb404b8ab6 0x89c25a8a9282ef 0x71c0e1808d10a2 0x5dc77081fd0b3a)) (q (w 0x6be549859c811b 0x12e2ad804b0cb5 0x2bd461781110709 0x4ac0b241c78e92) (w 0x71c42842278a06 0x12d442841c78092 0x12411381c70567 0x7f4046816b12fa))))) (q (q (q (q (w 0x12622081771dc2 0x2162046c22b1555 0x3a744be82271216 0x106c0e18d1f05c2) (w 0x100c024884b0452 0x2cd442b8993011a 0x18e442d85c70ab6 0x12c32785f90286)) (q (w 0x18541a583450b3a 0x2142024c1a90886 0x20c4011811515c2 0x6ba046c1f700a2) (w 0x3b8c046884b0566 0x18e442d8da103ee 0x5dc77085f90286 0x12c32786150696))) (q (q (w 0x6a42208443166a 0x3a92046c0490ab6 0x104436a81af920a 0x30bc42582f706fe) (w 0x2aac11781e90462 0x1246d0808d0806 0x216c2ad81a90b3a 0x1262fc81430c72)) (q (w 0x21447708ac31061 0x2aac29082191636 0x110442b855b1326 0xbbc011408d8b5a) (w 0xda41ce884b1c1e 0x18e40fb885b0c62 0x100c25a8da10b5a 0x2cd43078b5b011a)))) (q (q (q (w 0x6a432780490ab6 0x50c31c804b10b6 0x21440d480490a36 0xcc2046c1430c72) (w 0x3b840be81770216 0x110c59a8441011a 0x12c327855b0352 0x2d6c15c80490c1e)) (q (w 0x6a459a80490c1e 0x110464840498ab6 0x42e42b897d011b 0x6a408584e50661) (w 0x2e8a085c1430c72 0x2dd425d85fb0912 0x18e442688551dc6 0xdfc20686d5120a))) (q (q (w 0x5de6d081f50b3a 0x30bc2be82f718e1 0x100c555822f0a2a 0x103436b8a0302ee) (w 0x66455f859d06fe 0x316c6d081f508b2 0x156c31e83cf12be 0x12c42d85c70352)) (q (w 0x42c02481430c72 0x126024855b0cb2 0x31ba085c2191555 0x12c0248ee10b6a) (w 0x357450d8d708093 0x5ec1f783c9042e 0x50e1f78e908097 0xbbc22f8c490e19)))))) (q (q (q (q (q (w 0xdbc6454177814a 0x312437b8a188353 0x22f4447880b014a 0x314c21041c7817a) (w 0x89e2ae857b19c6 0xace1b88999128d 0xd2e1f7817b0791 0xe1602a8eb50641)) (q (w 0xff620f83391ae1 0x12261b781f515a5 0xf140b582a31299 0x12c423e44bb96c2) (w 0x13ce0bf81be89cb 0x5ac1e78dff03a1 0x12ee1778b610976 0x15d422d867f003d))) (q (q (w 0xb7425480b90ae6 0x24443a9868112e6 0x12dc36886d70db2 0x116e1588c9c803f) (w 0x2f222bdc02f09fd 0x7722cecb5711fa 0x29425540cf819e 0x1bb4032847c83bb)) (q (w 0x3aec0ee84b11806 0x139627281dc8963 0x33e430785cf0c65 0xdbc1aa46158732) (w 0x2544c58a088c67 0x12c4747467f85da 0xbbc20886d10ea6 0x1bbe1dd865c8963)))) (q (q (q (w 0x1d0638f87411ba1 0xb8417680d90eed 0x110c2388da491fb 0xc3c18c80e70b62) (w 0x2c609c80b081cf 0x1fec02a83811b99 0x153c3fe89f10e5a 0x264c29f88990a82)) (q (w 0x10c421987250c6a 0x94c18c81110e22 0x2c60588d23062e 0x24663ec8c7d0eb1) (w 0x1f444a3c1f51da9 0x1e72472c8e50f1e 0x8bc716495f947e 0x17524bacc05152a))) (q (q (w 0x5722eac56107da 0xbbc3e4415d8922 0x4ec058497d8fb2 0x262e0ca83c88163) (w 0x262a4ccc4f71689 0x21da4c5c0b10562 0x228a4f8c8d305de 0x124c4cc4a19991e)) (q (w 0x4c328862f0a22 0xd6c4c58bb713fe 0x772058c3190162 0x1f5a1adce3f13b2) (w 0x357c4574493814a 0x18e4448498b996e 0x3a843ef4999909e 0x378a4ecc8610f7a))))) (q (q (q (q (w 0x345a51fc85307ee 0x108a549c28f1bca 0x2ed471a4ac385f2 0x2ce60e5876b11ba) (w 0x382a5b0cc7b13f1 0x12e42544b919bce 0xa4450d85c89857 0x205c1f288fe98a7)) (q (w 0x31c628b8a8691ff 0x22a430287bf1a85 0x21ec31c8637114a 0x1441c689ff10a2) (w 0x1efe01180551136 0x2d861128b610f9d 0x2d821a4c3491ac9 0x2d860f4889b1d72))) (q (q (w 0x181c6848471158d 0x1c0a563c3111c12 0xe0e69f830f0706 0x1c0e01180551135) (w 0x35a46be8be901cd 0xd925f4c38d1046 0xe346848c8b8162 0x32761c68d56991f)) (q (w 0xb3c71d8e270cb5 0xf947948cf30baa 0xe344ff80b1193a 0x1efc0288c8f0e06) (w 0xd840888b608bab 0xe34011856d0baa 0x9bc38188ff0472 0x17563df8051191e)))) (q (q (q (w 0xc644db85171359 0x1441c68c8f0baa 0x2a7a2eac7bf0e06 0x26e2381c03b0072) (w 0x2a941638c531afe 0x1efe1a082910632 0x94412a84331599 0x26b66cc8cf511ff)) (q (w 0x37ec07a85bf1599 0xd9c3df8bde936f 0x22123dfc31906c2 0x18024dbc009136e) (w 0x344089878d02b6 0x1f3c63d81ef039e 0x17c35581910cce 0x23bc4888bc91bee))) (q (q (w 0xb4416586d10f5e 0x137c20582b507d6 0x32a417783cf1afe 0x1fe445188671b32) (w 0x1c00d85bf10f2 0x268c3a68e1b0ea2 0xeac2ea84350046 0xd84148836904de)) (q (w 0x1efc0b5831906ce 0x44c2688acc8227 0x8a0adc1390227 0x193c2e2440b9c06) (w 0x60c56c840a8b7f 0x56c1e781110baa 0x1fec089812d02d6 0x2be447f415b936e))))))) (q (q (q (q (q (q (w 0x4ec4db815b154a 0x4ec4d6415b8226 0x44e089815b1bea 0x32ba0adc9091269) (w 0x8fc06c440b84ce 0x180605284ba8bab 0x33ea327cc651269 0x31223a6c4430c1a)) (q (w 0x322c1af4751814a 0x110c26589ae8ff3 0x112c2888bcc91ff 0x9f41c887f89213) (w 0x246c2d385e69347 0x32440228e828bcf 0x2e7c58884cb0896 0xbdc4418b529373))) (q (q (w 0xf1c78a853a9107 0x26b66fa89ac959b 0x2d4e10f854f0afd 0x8c3ab8a55139d) (w 0x2d8619882588eaf 0x2f7e17d839b0835 0x1d8a5dec3ef1779 0x366c3d487c903da)) (q (w 0x17c630285f098cb 0x2f7a4a3c13f128d 0x244604bdf8466 0x278610a89e09183) (w 0x6a23a6c4490e99 0x7e433f41a983ea 0x112622488fe8cff 0x345247fc7c3162d)))) (q (q (q (w 0x7a42474b178f86 0x138e22184e2891f 0x1852162c2cb0589 0x634364461584d6) (w 0x274622189d08d93 0x220a4b1c00f12c5 0x379c53f48838972 0x1b366f386cc94ff)) (q (w 0x7a0bbc1fd02ed 0x154c77e401f8132 0x1d3621f874c9917 0x232648c61b023d) (w 0x10fc271408d888a 0x138e1c38b5e888b 0x27420a4c5170291 0x7e444149d1888e))) (q (q (w 0x265e2bb89969107 0x5d200fc207003d 0xbb471b4b5f8a32 0x140c0ba4c9d812a) (w 0x32be28f81749953 0x33c61cd83950015 0x74a505c17d1415 0x24b43e24cfb9d32)) (q (w 0x2244878160925b 0x381c1148d709a2b 0x350e1ba86229a3f 0x2f426afc2310afd) (w 0x19dc0ea4bd187e6 0xf944d98d948cef 0x35a60338f0e9acb 0x98c028838d1525))))) (q (q (q (q (w 0x3c4c6c1835e9527 0x1441c6861b18be 0x345c3028e4a86bf 0x35f60288d3f071a) (w 0xa5614a85171635 0x35f61fb835f1afa 0x11c46a585b317a9 0xd9468b89b50e9e)) (q (w 0x1441c6861b18be 0x2f5628b80508e9f 0x345c3028e290e9d 0x1d3e0288c8f071a) (w 0x108c165834906bd 0x31c40288817071a 0x2b1c6b1434980a2 0x344c2368a7f0b62))) (q (q (w 0x205e028838d0c62 0x3b147228dc90665 0x317c5ea8631102e 0x894028838d0c36) (w 0xcce1a482310472 0x341c41183df06bd 0x2fa4028481780a2 0xa5440b4a7f8666)) (q (w 0xccc3fc8a7f082e 0xa56028838d0692 0x208c69f8cf31af9 0xcce0288295071a) (w 0x9ec54984e31a89 0x35da1a4c051071a 0xa3c307835f059e 0xd243fc83e519ca)))) (q (q (q (w 0x14414a838d0666 0x15479f8402852b 0x34fc14a80230e9e 0xcce028838d19e6) (w 0x2ca457243498692 0xd7c5dd8d99059e 0xf9414783831d3e 0x317c19983490ff2)) (q (w 0xb3e028838d0c36 0x2f4c1b085bd1e49 0x339c3fe831b097a 0xe34167826304fa) (w 0x140218dc29500a2 0x386c1ae80e70bde 0xe34672831b1646 0xb3c011805500a2))) (q (q (w 0x39c3018d0881cf 0x8c02a88b500a2 0x339a073c2cf052a 0xb3c4fe82631052) (w 0xe343fc80e7000e 0x15475f405180a2 0xb3c14a80510046 0x2940b8867680a3)) (q (w 0x1f7c110877680ab 0x214a073c0a50132 0x4cc12e4295952e 0x3c6c3c742cf8276) (w 0xdfc42f431b9dba 0xc742fb43338f0a 0xa3c593434989aa 0xd7649687dc851f)))))) (q (q (q (q (q (w 0x23421afcaad1061 0xe0e421887106e2 0x21c21c6c37f1229 0x21bc43a87871c32) (w 0x22ba20bc86910ce 0x12f63e8889b1806 0x13563eb872f0fb9 0x2cb22f7c4eb0c31)) (q (w 0x1d62301ce1705a6 0xfea30dc7d905ee 0x243c5b543fb8242 0x1cbe6ee87d08cef) (w 0x1e344538edf0e15 0x228a385c8a11146 0x38623a7c7d9014a 0x1474029481786ea))) (q (q (w 0x24561cc89aa9047 0x27943d383db10c1 0x27963058cfe9357 0x27b24fece070e65) (w 0x1fba38dc4a90e36 0xffa53fc18f0316 0xffe1a08b5b073a 0x9ac132826916b5)) (q (w 0x162c23f89509527 0x3b1444885110a36 0x33a402449519526 0x364a024cec50ab6) (w 0x120c29e80731822 0x196c5d68d92955b 0x1442563c47f0b9e 0x254431c884f1526)))) (q (q (q (w 0x155c5568ac69647 0x213c5498ec51646 0x2b1a4a8c9510c72 0x364c2ab8ab900e6) (w 0x1ce23f8ec50b9e 0x2ad405e8639152d 0x100c2a087f70712 0x2af42d286590b8e)) (q (w 0x18ac1a08e2b072e 0x183c4a88e43177e 0xffc3174a979d8a 0x170c306874d0ba2) (w 0x15f4236860d8896 0x25445498ec51e42 0x18be024899900e6 0x2544549860d1d89))) (q (q (w 0x1836024899900e6 0x253c5eb8ba91b25 0x253e76285d112a2 0x35cc7708c7b0ead) (w 0xfdc16881371372 0x196c12e83cf0596 0x2c5c753852f09a6 0x120c6a28dab04ee)) (q (w 0x1244cc8a931b26 0x17443fb8d8f0b4a 0x26e67628b5b0046 0x36ac63a81371dc1) (w 0x134c1678da104ba 0x266458b8ea71bb6 0xabc01187f70712 0x26e4163865b0a82))))) (q (q (q (q (w 0x2d6c2e8894f0c4e 0x100c30684670b5a 0x1cc4a88ec50c5e 0x82472942af952e) (w 0x3c8a233c7a71096 0x183605e887313d2 0x124306863908cd 0x3b142a784030a82)) (q (w 0x2641788dbc88cf 0x373c6178db31e32 0x36ac6d08c751dc2 0xda423380511676) (w 0xe2402489510c62 0x153c2018541055e 0x3a7c15187f71d8a 0xb1c32d80231526))) (q (q (w 0x3b1454b8b5b0ba2 0x1b0c37981dc858f 0x44409883551dc2 0x115412e84d309fa) (w 0x1cc2e18951089a 0x120c23c8a931332 0x17441638d930fee 0x2d6c762802304ee)) (q (w 0x18366c78dab152e 0x9741fb812b0745 0x13e429784d30cb6 0x26644a8860d09fe) (w 0xb1c6c98483055e 0x3b1454b8b5b0ba2 0x2f3412e43a386d2 0x170c4a883a30d22)))) (q (q (q (w 0x120c549899900e6 0x2d6c2e882c71b26 0x25443188ec5152e 0x119c01142c7855e) (w 0xe8e762865b0fee 0x3b140118e490fed 0x30bc17b872a88cf 0x100c2be84c3095a)) (q (w 0x18e45b6446788ce 0x119a306c049017a 0x25441c4865b0b8e 0xffc3a6844b06d2) (w 0x1cc762804904c2 0x1a6c3068a931332 0x119e16383a1073a 0x2544315864d0745))) (q (q (w 0xe741b482af0712 0x124163826107fe 0xabc31884671d8a 0x2ffc42442af92a2) (w 0xe2604c8022858f 0xe8e2a985951049 0xffe13185b117d5 0xabc3028e290745)) (q (w 0xabc6e489d68747 0x1daa1d1c3a30a36 0x1a7c3d88869040a 0x11c623889b488cf) (w 0x16c6461863710a9 0x3c2a306cdc9055d 0x189e16b8295041e 0x236a122c24510e1)))))))) (q (q (q (q (q (q (w 0xabc317c44d0a36 0x146c30686308c9b 0x21dc4f889768c1b 0xbc461387768d37) (w 0x269434c82dd13b2 0x7a4073845f0e1a 0x181c4c1469f8846 0xb742f180e70b4a)) (q (w 0x1c3438389a51406 0x38244c14607855e 0x117c2b781e90a06 0x9dc34f82e10c0e) (w 0x2a4434d8051058e 0x39bc25a82af0046 0x23142aa86370f7a 0x18342a086371132))) (q (q (w 0x181e1d18ebd1d7e 0x1aa461382e11bed 0x16c417286690ec2 0x1d4c38689a50fd2) (w 0x87416b42e58e02 0xb1c193836d1306 0xbac727469b80a2 0xb9c2f0469f8b56)) (q (w 0x1a7c17285cb8b96 0xb1c54882770d36 0x8c5e3884b00a2 0x1b6c3d38861096a) (w 0x117c3838a030e1a 0x24c002469b9cde 0x69c110805b0ec2 0xc9c19589830346)))) (q (q (q (w 0xd4407185cb05ca 0x2a4413b869f06aa 0x212c02882c70046 0x1fa425a869b15aa) (w 0x1b6c3d38861109a 0x1d4c38686c70d1e 0x117c3838a030e02 0x212a002c1cb1cde)) (q (w 0xf3c4d586471b12 0x280c43084b5000a 0x16737845f0e0e 0x3adc6e68a7d03a1) (w 0x1a6442b82af0046 0x3af475f845f0e1a 0x39bc002805b9a0a 0x97a002cebd1d7e))) (q (q (w 0x260c3528cab061a 0x212c16b87611a0a 0x824101820703e2 0x15543d3800503d2) (w 0x3afc303884f10ae 0x1630683a30a82 0xeb4181805905bd 0xd4408b83b3076a)) (q (w 0x9dc34f82b506aa 0xb1c01182d71026 0x1441cb839f073a 0x1a3c36387a110ee) (w 0x117c38686db134a 0xda431b88970b62 0x24e1cf82d680b3 0x164104820310ee))))) (q (q (q (q (w 0x3afc0028a911d7a 0x15042aa8a810f7a 0x18dc4628ca51cde 0x3b9c3bb40598746) (w 0x7dc10683f51a0a 0xe7c1ce82d71026 0x5345054117872e 0x137c04884848347)) (q (w 0x68c0df83cf0596 0x21c01182ef04ee 0x204c163817d009e 0xe4c1cc8d050eee) (w 0x189c0fe82110742 0x39bc0f4811710ee 0x8a08bcebf06d2 0xb961b481a79ca6))) (q (q (w 0x3414088817d1439 0xb5c13b8c7506aa 0x1441cf82c70046 0x1c3436382e510ee) (w 0x18dc737811708be 0x15ac5488ebf06d2 0x183422184410a82 0x45e1d18ebd00b2)) (q (w 0x7a40f68b910eed 0x11044628a6485cb 0xe8c297863700b2 0x1d2c2de85f68657) (w 0x16430682af0656 0x75c52d432b8a5e 0xabc2688a6511ce 0x45c2208637118a)))) (q (q (q (w 0xcae19583a300b2 0x21dc16b89ab0611 0x276c3bb8c67046a 0xcac682817105ca) (w 0x3af42218ca51cde 0x36bc31b85510f7a 0xe8c02c81170a4e 0xe2461542e5855e)) (q (w 0x1b446a687530eee 0x8047978e511a0a 0xe4c43b82d70046 0x36bc17282c700a2) (w 0x45c2a885270f7a 0xe8c73782af1d7a 0x16430683690c6e 0x1d4c31784a880b3))) (q (q (w 0x3af425a845f0e02 0x45e73782af0122 0x1b6c2088b3115d9 0x2984425845f0e1a) (w 0x15042aa811710a2 0x16442b8ca51cde 0x141b483a31d7e 0xd542688bc2822f)) (q (w 0xb1c0118a9104ee 0x12a4425844d00a2 0x1b6c363875315aa 0x12d422f870d0e02) (w 0xb9643082af1d7a 0x792195ce6f0122 0x2a4411082771d2a 0xb1c1c480230ec2)))))) (q (q (q (q (q (w 0x1b1c56a884b00a2 0xb9422f870d0db6 0x45c3d3832b1d7a 0x1644308e6f0a82) (w 0x141b483a31d7e 0x24e049884a822f 0x3ac2172c2090406 0xe7c1ce8dd3101e)) (q (w 0xcae17287a7072e 0xb2c3f580a70909 0x5840df8123023a 0x3ac402781a3010e) (w 0x14ac1d083990ec2 0xcac42586270422 0xb943d3855502fa 0x215c652811703d2))) (q (q (w 0x141d18ebf00b2 0x7f40fb8092822f 0x74453e81d2823b 0x47402d41a3855e) (w 0x3afc00281171a0a 0xe8c02c8e6f0a82 0x16e2c98022800b 0x215c02d81a31a09)) (q (w 0x30aa02dc3a300b2 0x370a08bcebd0c9a 0xe7c163802318ba 0x2b54425805118ce) (w 0x218402d88ef0da2 0x15443d3854d0a42 0x14540860d06d2 0x16442b83a3194a)))) (q (q (q (w 0x47647382ae80b7 0x894425807d022d 0x1e9c3f485b1023a 0x3af425c802305e2) (w 0x3af41c48d4d0ec2 0x39bc02d8d4d0ec2 0x2a042a685210aa2 0x215c1d18ca5000a)) (q (w 0x7fc049405b80b2 0x7a45c88761040a 0x14843d3860d00b6 0x15442a6854b1502) (w 0x329402c8857000a 0x12d442d40058746 0x9941348eb080b3 0xa40f2405b84d6))) (q (q (w 0x1dda049c1e90246 0x24a208bc7610c6e 0x329400282af0be6 0x9542fb405b80b6) (w 0x13f429d8c3901e2 0x24a42688b110906 0x14652805b023b 0x18dc3de405b855e)) (q (w 0x86c0b041a38f4e 0x144456042e58082 0x173c3028e29133e 0x14157805b165a) (w 0x2fac23883fe8657 0x267c19589cd0682 0x1402d86031c2e 0x1b6c6eb4005855e))))) (q (q (q (q (w 0x1dec1bf87dc80b7 0xcae6ce8884855f 0x153c1a8c1490afd 0xe4e0c389568713) (w 0x25d21cccce3172d 0x13ca1d0c5630986 0x274467143a38206 0x3bac5558a6a87ff)) (q (w 0x29bc1ff44438aca 0x1cda1ffca95172e 0x4c00b87cd196a 0x1eb41cc4471801a) (w 0x12162a78c248733 0x137e0b3834302c1 0x12161fb84850841 0x13ce02883f9074d))) (q (q (w 0x148641981f90ebd 0x149e3ec81ef0f6d 0x1782295c4b91509 0x153c5b3456385de) (w 0x172e1a28e648b63 0x25cc2f086450ae5 0x104436b86d91406 0x180e0048cbe8be7)) (q (w 0xf1c1e483151ae1 0x18361cb8cd68c0f 0x2da2c8c45d0b21 0x1a0c4b98f19033a) (w 0x144c27e419d897e 0x8243c344cd899a 0x1ec2313c7790f1e 0x5242be462f8402)))) (w 0x21a4432887712a6 0xc9b 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,2039994),(5,1026919682631073927),(8,1026919682631073931),(10,1026919682631073939),(12,657604719695413264),(14,239478555724302879372056982676053456799775627191435274),(15,53337301812014360908795231627752177681),(17,46),(18,100957333674368742474727496),(27,68915671629080378624761991),(36,16241868957),(37,9335079428127496331421),(40,1581239),(42,195612359634028520365793452054),(44,837722862441324602),(45,15975389310328519385120),(48,6774572421017909044438524787998786),(57,16242024634),(59,16308854923),(60,16616688715103144019930474951534026758),(61,1139547609419481166),(62,455997149047937053395895111328681188007950),(64,115461070446742),(65,58337054090517623562469515),(70,13490135175),(73,716156462586454049),(81,8265010643666361106462),(86,10604380303),(87,1026919683100868776),(88,1121499123834839191),(94,16241279009),(97,114910240563337),(103,66498631664601462463430801),(110,708186330525489717430808944659),(114,282270278373146871828672757766),(115,76169447804081804922970127),(116,544757696257681158551681302668),(127,1013428676367556761),(128,1139513522210095258),(130,64383048328715367900954771),(133,1013430875927601309),(137,133603213631566),(139,138550948528144),(142,133605428494530),(143,136351723864161),(151,139104530112690),(160,12483190886),(161,139104060137629),(164,1139534415548588226),(173,299616552525263421529146122272),(174,133054934393002),(185,163425615864559321056148537350),(186,16309223559),(187,18777373921610477701906416211834716191),(196,842260551895662704),(203,56825306493165181198278796),(206,8701433523733667265032464413892622),(209,138550948626460),(210,626472622208469602206330650777),(211,34155733486838174628380704),(212,2398324453952106733582),(213,557138306314228841378277933192),(215,15533275505033396830264),(216,121508115734677),(227,329429887464653593155921912945421123444767),(230,6288294709540321106910483858055195),(238,12322780866295170981919),(275,5132014198392018506226466976923820),(282,123708548259985),(288,12483190862),(290,105559626489920),(295,873790146729820294),(296,873792345753075846),(297,873796743799586950),(298,124804368777350),(300,1008911880251736097),(301,873791246241448070),(302,873793445264703622),(303,873797843311214726),(310,107214464712872),(312,247607957310063223079140941863),(316,138549069242398),(317,1139547611231355057),(319,12215189671),(320,106115422896285),(322,869297543829495962),(323,1121502422637977753),(324,139104932790485),(325,8117513250619136376978),(327,100617193595030),(329,1139535515060101308),(330,8265006138415116664865),(335,9335174016364055011498),(338,1121502422705283232),(339,511845831598309714870363812961930837426223),(340,1342104577746755594),(341,76472970648196653763477643),(343,9150296712868308394014),(345,36572404367797585294180384),(348,136902687924377),(351,869298094525030544),(352,103366643654795),(354,76473745411448850015985837),(355,138550948839478),(356,1139541011410165914),(358,515044717463179285298995609736),(359,873798944634888330),(363,138550948593688),(370,65287861012938631364616327),(377,123616834470152191827386402),(382,105565532856492),(383,837764100167827615),(385,2028404386284037923462673126735878),(386,87421308977176),(388,2398346975798534291481),(390,87971601719435),(397,8264852999535111446559),(399,837769598330101906),(400,1089971177462849682),(401,8412728722437417648273),(402,8412670175645214982294),(405,1094477526137757846),(406,1819518576525467666),(408,139102315061402),(409,9150422813657874776121),(411,139103322177744),(413,12483190896),(420,133605830910099),(421,1139513521471742109),(422,8929093428119875035250),(424,1139534415548399776),(429,23879015370789649801011222),(430,9150449851754554531870),(431,9150449853955188408377),(433,58034269170230913495998497),(448,58035339135439730027274273),(449,1116998272918880313),(450,599221316289652054704933052463),(452,139103321997472),(453,136351925076083),(454,299615645461932312132623532057),(457,8412728714192892461213),(460,564568667813825037793311727644),(464,75264044999724857205956753),(465,56826413324833400894414988),(467,74960522106096258303393944),(468,537324012315302589081849135248),(476,824246703410520199),(490,7084252354570109820987),(494,2515266397298923014271456770277404),(509,6789108968389117878408),(510,8412584595705744941216),(511,8412728714191080497297),(513,133055940870240),(517,9335142475223409205418),(521,1089977225380839605),(523,74961665822226726345179168),(533,7084373966058666639424),(535,65289410557456870878118033),(539,828762947488833683),(540,120958561280134),(545,5132056289260196125301374752891025),(546,1810645),(548,139102516691098),(552,299615645461932312131952443417),(553,1468229558448218118),(555,13423403142),(557,103366643671179),(559,12987016787981905813536),(562,19647258394225192691089440),(563,1008911880117420065),(568,878288799226003489),(570,1049431081818857606),(574,181424519471114),(576,1013425378637856907),(578,1139534413736288416),(580,2398324455051618361358),(583,68008977151764571309482017),(585,711624821519540239),(586,15906521293),(587,139102986526908),(589,11843318655411645177888),(600,18776947924152180361035603428751179807),(605,463043376060961994285355622414),(606,554644893711792767924701577248),(611,9298280542511763652752),(612,23757471843),(614,133604958216342),(618,614066017663629945114561085470),(622,7084401006900703232029),(623,7969808679346279465096),(625,1139547607204798632),(626,6775141882200729405055887107940362),(633,76473708544979550105477272),(648,1121521666105114818),(656,7084369458605110599711),(657,73145915760945114779795570),(658,9187505488733100589209),(659,711654510548230177),(660,9335079445720152088721),(661,13577312604387052888081),(673,139102986346675),(681,1139536064882999490),(682,1026942224498704541),(689,13577312604387119996975),(701,118757323251847),(708,14295441555),(709,1982691),(710,9298023790046486437952),(712,307042076845593945998249967660),(713,1135009371282333711),(715,8597196167026025447579),(716,58035339139943329654644769),(718,279794095952418220234122723353),(720,31435871654537908059422734),(721,13208332681418425950255),(724,810742502202212376),(727,16644907176),(728,139103321940141),(735,9335156007464110366890),(737,76473745632148872733720770),(740,1026919682631098536),(741,139102986379445),(742,8412728714190879137937),(745,1089983823323029677),(746,37222603098597377640277620367771664520),(747,138554371571884),(748,34156139337730741036646417),(749,12323397862743259406350),(751,13577312604388730609711),(755,931039112868091517959456620582),(758,1139516820207960209),(759,1135043461982658740),(760,1139547611231699154),(761,309519165554777856006695551008),(765,13872496542212319518776),(766,1026931779137937562),(767,824246703410528401),(768,463043376061025054576750100511),(769,16308682899),(771,73450656126184428645122202),(774,1121502422638174368),(776,68008718901850589315121288),(777,1135043461982863540),(778,76473745614115781385560217),(779,711654513233231905),(780,1135043461982617780),(781,711647910324215838),(783,1008889889078911009),(784,102814740168816),(785,36574286124867380446691360),(787,8265006121922442043416),(791,8264843959344669401113),(793,11437274089914821189654),(797,307043587818360484003345612858),(800,47153494035810483368894497),(805,98967590600782),(806,936854283931615296),(807,279794095989347741577211330592),(808,134706416558269),(816,14351864145614343323654),(817,1008893738108371040),(818,14499438098204019736582),(819,14647012050793696149510),(820,14315123789751604543522),(821,2312442300355490579888528234397714),(822,14942159955973048975366),(823,15089733908562725388294),(824,15089887040847405711394),(825,3449143),(826,279807093454649707523289243680),(827,564562320288991114303527608456),(828,7464540800160039567491540285898769),(829,750248187656341085507639566350),(831,2398328957002448101393),(832,3481873),(834,3547409),(835,3449113),(836,3547417),(837,1292558934397468686),(838,123615100178952994481725446),(840,14497013907),(843,14315123807345938333762),(844,3547423),(846,14647165183078376472610),(848,217711624732730),(849,219910647988282),(850,87971601784979),(851,16308715659),(852,3186987),(855,10551974489564368805902),(857,3481903),(859,34155991687194967395319822),(860,76471679376098848704438396),(861,8265118726203019632697),(862,224308694499386),(863,1589801458478759958),(864,2548015),(866,1292563332980850710),(867,3547447),(868,846779546565075083),(869,13872496542762075086873),(870,9298280542512569057480),(871,80273610948675),(873,626472622208469602207538938050),(877,3547457),(878,3187015),(879,100060793004071),(880,14647165200672710262850),(881,9298276039463033012434),(882,15052993570294320398402),(883,3252579),(884,3187019),(887,76473561164703736450670763),(889,3481935),(890,3514703),(892,91280651564806763794784270),(893,3285347),(895,1008911879848984609),(897,1094484123408851079),(900,14765670605),(901,74959009063197465706356768),(903,13208413754460270772294),(904,711649014735487006),(905,80273610948710),(906,837768498281513075),(908,3383655),(909,299615645461855750389538013198),(912,11142297321521979711530),(913,29319845686869884500394006),(914,1089951383434608754),(916,1094500066058780819),(918,80273610948720),(919,1008893184392421391),(921,1008893188419747873),(922,66801121396443998319747208),(923,702641815480746012),(925,1896081971361808440),(926,1116972981198831736),(928,130568453148416927244681254),(929,9335169510015715664027),(930,136355885326525),(931,4316799350066922192914),(932,3579064710499651502097),(934,139104932765884),(935,86868935172111),(936,71946493708433412669367604883407241247),(937,3383631),(939,47153419920030729842712590),(941,139103389196475),(942,76473708738656327737770163),(950,4543737650481146651058823999266847),(959,684627416971264024),(976,11806208973589243494429),(977,7084391984856363483200),(991,1094477526070411414),(992,869295894494912657),(993,1769667),(1008,1139516820946133137),(1009,1013428677173059743),(1011,819735405792378934),(1013,837749804301860922),(1015,864771402066083904),(1017,12282151059),(1018,34156139261156903793066016),(1020,1121499123901980838),(1021,80273610948686),(1022,1008886590141939808),(1023,133605831188693),(1024,9298276039463032750258),(1026,24181431311140196295327758),(1028,23879015370781403396653070),(1030,106115422855322),(1031,106114483200145),(1033,1135006073687965820),(1035,299615645461932311582196629529),(1038,1094477526137757864),(1039,2398324453952576544793),(1040,842273746773524627),(1041,8006643616849647968390),(1042,16376553698),(1043,1026942225639629000),(1044,133603213631627),(1046,1116998272918601785),(1047,65289853522512868277403784),(1089,34156139256653302219358225),(1120,1499283),(1133,16309223622),(1134,1008885488952279089),(1135,133605159592083),(1136,15637995654),(1137,12322934001327489499206),(1138,1008911880251703329),(1139,133605763915936),(1140,1026942225639678146),(1141,34154552733070276633559054),(1142,11142342353119804121105),(1143,3383583),(1144,2629919),(1145,19647258430245742634549270),(1146,136904768757944),(1147,1139516821147631786),(1148,1117015860474355808),(1149,1117015863091576921),(1150,5111682251538762150512594428239919),(1151,14497235144),(1152,19647110820264355939172366),(1153,4381461043096104420541146531512456),(1154,3449209),(1155,1445722007819452472),(1156,75264044941183561890193543),(1157,36574286196933771584536624),(1158,9150593986187708997784),(1159,1026940025743884441),(1160,3383599),(1161,851282596369686674),(1162,136905573703833),(1163,36574286124865180886564896),(1164,111227005224248702539268126),(1165,13872496542763753201752),(1166,9298276039463033053394),(1167,76169411027718040785748122),(1168,1589788262728417302),(1169,1139544861982597307),(1170,106113543643278),(1171,14765482131),(1172,16309256394),(1173,1026940026280878283),(1174,7084369466306188484638),(1175,133605830647955),(1176,307042076661049923723839471650),(1177,34156139369243293977493518),(1178,11806425149669892284448),(1179,14206428078128464511811598),(1180,864776897878794299),(1181,1026932878515314823),(1182,1008911880251637793),(1183,111225640025567413313937456),(1184,7158183480144327598237),(1185,73450582312183234219262006),(1186,100615985512590),(1187,1008911871862104089),(1188,1094500068877729986),(1189,14027399318),(1190,14508844018487257410519054),(1193,995401079087431744),(1194,76472675527300427052957836),(1195,8412728714191080497306),(1196,136904768422041),(1197,139104462938299),(1198,19647258394216945615552526),(1199,138554706690072),(1200,842261101920067731),(1201,8929066404871970963595),(1202,1139513522008596634),(1203,87971601793177),(1204,87971601784974),(1205,34156139369260888915304480),(1206,123705729695897),(1207,7416311780993062305928),(1208,6973580914923319853086),(1209,3514721),(1212,24181431311148993462222862),(1213,1094477526137757862),(1214,864777993162448926),(1215,1134987379708313724),(1216,9298010295745849467036),(1218,123709823385753),(1219,9335079445721964413122),(1220,1139531664957218976),(1221,15033565265),(1222,106113543651481),(1223,878304192523108507),(1224,15101214925),(1225,1802435),(1226,3383607),(1227,76473487341701395386081474),(1228,16241942714),(1229,19647073926779507122053142),(1230,195611453197918226425913270294),(1231,16980418780),(1232,2547999),(1233,1121499123834757255),(1234,3547439),(1235,9335079437474352136386),(1236,3514655),(1237,1135009371148263485),(1238,8965964399369407094918),(1239,9335079437474217869466),(1240,7121280982050149761170),(1241,16980418748),(1243,133603213631635),(1245,16309330098),(1246,1139516821147631770),(1247,11179235868758369755168),(1248,1589797059895279630),(1249,107214598815896),(1250,102815008735374),(1251,14496743571),(1252,824241204979908742),(1253,1597590),(1255,19647258394225192422604814),(1257,29319698112943136232964110),(1258,34155733468823776454246414),(1262,14765211723),(1263,1135044011537080521),(1264,8117283551094550700171),(1265,79171682705455),(1266,1139544311152943261),(1267,873801694353555615),(1268,8929061886975671803965),(1269,7379494858986439647366),(1270,13208413754460270542886),(1271,19647110820264355939139598),(1272,1135012667535532079),(1273,116560246309013),(1274,7563885732483294199948),(1275,133601334313099),(1276,14508844000472858901004302),(1277,100616656593031),(1278,67706967156870089911959585),(1279,16711983288),(1280,623996742166607659126263726214),(1281,3481969),(1282,702645114417717281),(1283,5111781296717240300404234865836184),(1284,11806208971939372072977),(1285,87421711753366),(1286,87421711761561),(1287,1116998273120780461),(1288,14497112214),(1289,1026936727209074888),(1290,65289669010057027776749704),(1291,116561924391024),(1292,105558351159343),(1293,102816753819802),(1295,16624574905800796888285198),(1296,100615448510576),(1297,13872496542762679066649),(1298,55616823422433217888854151),(1299,19647258394225192691040270),(1300,1116976274834137143),(1301,8929061901822569136274),(1302,120960373448863),(1303,8264857500385557954656),(1304,87971601719431),(1305,113648177448552962854420534),(1306,91280983642259673844105254),(1307,13557522579),(1308,1117027414004408500),(1309,19647258430258388293386262),(1310,8412661165696778182803),(1311,8265010643666294120544),(1312,120960373448851),(1313,1121502421899804825),(1314,310372248648528833011484091986929035346056),(1315,139102986403949),(1316,139102985756733),(1317,1139547061408506029),(1318,1597594),(1319,1013416029702013078),(1320,9297875170711779197052),(1321,1139544860908855483),(1322,9664208945),(1323,79169199677487),(1324,1116998270905163831),(1325,16309108890),(1326,3449191),(1327,4908642740031766524151854727954457),(1328,106113543676046),(1329,14094229639),(1330,1026942225169875094),(1331,14094508182),(1332,123709353934998),(1333,9039931536143424225474),(1334,111613719044246),(1335,1026944424662892738),(1336,1094500068877869250),(1337,7084297404314104045593),(1338,1013430876397363357),(1339,118760880169110),(1340,134702725243050),(1341,1116998273120706712),(1343,864778550032515136),(1344,1026944424931295426),(1345,136903694032953),(1347,1121515067424448672),(1348,14094393483),(1349,100617260548230),(1350,106115020226720),(1351,74960522106096256961151120),(1352,16912957542),(1353,16242221242),(1354,123708816728209),(1356,9298280542513307254996),(1357,720663361889640587),(1358,1042418959786412277015595376678),(1359,1094477526070509718),(1360,123709555318944),(1361,100617260679225),(1362,1094477526070542490),(1363,869297544030929050),(1364,106115221528736),(1365,123709823721632),(1367,1121530462131003561),(1368,1013397337668722827),(1369,12987016787981636993041),(1370,34156139369260889183739936),(1371,16309223574),(1372,16980222106),(1373,299615645461891771489036132384),(1375,136905573867689),(1376,136905573990569),(1377,869295894763405457),(1378,14160887867),(1380,14094540954),(1381,6973675491067398676618),(1382,73148129500857043770572954),(1383,1013430876196315281),(1384,136904298872982),(1385,16926990841650492131713038),(1386,11806479192865420607517),(1387,1950076232918024206),(1388,864778000343957537),(1389,103366643826847),(1390,869298094524833945),(1391,8412728726838417309849),(1392,279803768576604364068803043350),(1393,29319698112917294823981070),(1394,1139540462862344379),(1395,10551803340134145040406),(1396,14765252747),(1397,87421443252366),(1398,87971601817742),(1399,100953275647418391828496463),(1400,29319698112943136233275424),(1401,1292563883072307222),(1402,29319698112917294823981078),(1403,13577668429443907780662),(1404,1094477526070411403),(1405,12987052816778052313120),(1406,869295894494970001),(1407,1013430876934234265),(1408,130304007536784),(1409,500916249596007452038377671161135122415682),(1410,626472924476781960265416843416),(1411,869297544769020057),(1412,14094090383),(1413,55616491349509745386070151),(1414,9335119975917305544858),(1415,4612122915974116999197),(1416,14497235079),(1417,309521583996816496009782427728),(1418,1013416031648391321),(1419,15638134994),(1420,109413756493959),(1421,1121523865061089449),(1422,111225344855148633803726895),(1423,136904298954960),(1424,14094090329),(1426,133605428011155),(1429,1013430876934512799),(1430,1139547611231781084),(1431,118761350373577),(1433,810742502202245148),(1434,139102986281117),(1435,133603750527158),(1436,4543636128515415833226467571130390),(1437,1121523865061171353),(1438,1508759207657734176),(1439,29319845686895725909377038),(1440,7489814993672769626129),(1441,8966144564247773454530),(1442,115462278439051),(1443,1589832797848731696),(1444,869297544366366874),(1445,9334926302439818911901),(1446,869297544366383261),(1447,279805883864684250897179738129),(1448,57128054056024804384047118),(1449,1139534415279677593),(1450,11806479192865622065184),(1451,96718234826095207838384153),(1452,34155991763778151293124625),(1453,1089973376486047912),(1454,1139540462862344349),(1455,133605763522695),(1456,76472823177831802647822369),(1457,8412634140800210690201),(1458,14497136663),(1459,139102986395821),(1460,534854175943384603354314457224),(1461,7969714102104837218440),(1463,1103514961828012178),(1464,123705729687694),(1465,1139547609687875765),(1466,4464548965583463874585),(1467,1121502421362925721),(1468,123709823819936),(1469,40212879281571180919325734689263722610),(1470,34155991687204313848217632),(1471,16308625543),(1472,1116998272919207993),(1473,9335169527061367455956),(1474,7121285486748886106257),(1475,14094033031),(1476,475423987039837875248516300822),(1477,118761349963929),(1478,9335079443521531822237),(1479,70427898814747242860322966),(1481,8929070911221921120426),(1482,1089975025887764626),(1483,8412728721890614984864),(1484,720663361889706126),(1485,819754099772031030),(1486,133605831155925),(1487,14496686215),(1488,14496743495),(1489,307039356319737415769300418588),(1490,8412584596254762442891),(1491,7564079388915934544008),(1493,29319845722916825407619104),(1495,16308740235),(1496,58035191574999589977251984),(1497,76473598085222827482857652),(1498,1008893188151312417),(1499,14765482123),(1500,15938495843622852100113),(1501,1139516821147566234),(1502,139100771729565),(1503,1139547609419415733),(1504,1135043461982617789),(1505,14094483479),(1506,14093443095),(1507,96718677764131256539545629),(1508,11142342363015744405542),(1509,8929066404872709161106),(1510,118760746180743),(1511,9335115471767922434203),(1512,1139544311153041589),(1516,10551785325185745502233),(1517,9335174031210213744834),(1518,9335079445721964552386),(1519,869298093518168209),(1520,1121529911972421813),(1521,623997044361322215168565248160),(1522,106115490054193),(1523,1089950282311655439),(1526,34155991763778153507848224),(1527,87421510336647),(1528,8412728726288393060512),(1529,6715331001493094449206),(1530,819742553758736438),(1531,102815008792729),(1532,1116992773347090489),(1533,100616052662419),(1534,869282149592932502),(1536,9298167906338033598497),(1537,279798327561762288056119066655),(1538,8412728729037172129949),(1539,115462278439071),(1540,102816485294234),(1541,869291496448450713),(1542,139100771664029),(1543,1121502422235340957),(1545,5301854223),(1546,68916778523802841729384472),(1547,1013412731167154318),(1548,1094478076094881962),(1549,869287647553724561),(1550,1139516820744831129),(1551,1094478076094660755),(1552,873796744672108682),(1553,7121294492848293650486),(1555,869295894964723857),(1556,9039881982802352586920),(1558,869296444452053046),(1560,7158183480144327598234),(1561,1026940026146586778),(1562,9298023808193931870364),(1563,6899906535768877908119),(1564,873796744135131270),(1565,8966135548799832473746),(1566,10738720915),(1567,14564253830),(1568,14094090374),(1569,878307482668359705),(1570,16309305522),(1571,16309305525),(1572,71946493676246668789299004826024402958),(1573,1094498966748709010),(1574,67707852650140067815456912),(1575,73147133372170714242826386),(1576,138554371711148),(1577,68915671633577930871070874),(1578,102815075917971),(1579,5866749245605387747352),(1580,1116971880478531599),(1581,1139514620849135674),(1582,837748699420827695),(1584,66496823744058005826723980),(1585,15638012054),(1586,864778000343892001),(1587,1013428676904624273),(1588,124258572648602),(1589,138554371571901),(1590,102264782872600),(1591,139101778206877),(1593,136901480038553),(1594,279803768724178321057532600345),(1595,1008906378531954727),(1596,87421510402063),(1597,86871082655759),(1598,13577312602188029493265),(1599,34155733468823776722681870),(1600,716156463526002742),(1601,15101173914),(1602,87421711687819),(1603,837756402579406875),(1604,12987070831177165439005),(1605,42041460276082867009977037173379293198),(1606,12322934001327489499150),(1608,100614307520609),(1609,864777994169081871),(1610,1089970077414260850),(1611,61151627840742612990354422816785563665),(1612,837768498281513018),(1613,102816283967647),(1614,19647258389713345988214801),(1615,810742502202261534),(1616,1139547061408456877),(1617,864790096045736000),(1618,16913031354),(1619,7748465777505060724878),(1620,16308559961),(1621,87421443252359),(1622,1589895470011703334),(1623,136905506365575),(1624,65289410570967669760229511),(1625,86867928817694),(1627,9664471121),(1628,8264857502583775559738),(1629,87971601817747),(1630,8301958174457740894356),(1632,824246152782233734),(1633,9187505475537685807239),(1634,824246152782291087),(1635,103366643761311),(1636,109412078534791),(1637,972864941022429319),(1638,73146948904731627220058258),(1639,58639506901844915804782726),(1640,133600998711435),(1641,1139547611231781052),(1642,6715263404610951700495),(1643,869297544769216672),(1644,55617118610871343442477204),(1645,56523185741243413871771672),(1646,1121502421430042769),(1647,36574175493945280184918033),(1648,7969939295830436675730),(1649,8412728724089973784721),(1652,14765236363),(1653,1013431425616298014),(1654,13577348635934797389872),(1655,111225640025577860217970735),(1656,8412584594056007590023),(1657,1139516821147680944),(1658,103366643605651),(1659,6490985164575116540406651842584608),(1660,1139547610761617589),(1661,279803768244540444497489870862),(1662,120960373448861),(1664,54408192786748712834834463),(1665,138549068783646),(1666,138550948642846),(1669,5829855740962542395422),(1670,8412728728487684751520),(1671,96723215973969593341706272),(1672,123709018079385),(1673,14295900304),(1674,37886933063521479356941617020387041416),(1676,941344690761965702),(1677,873804443132616861),(1678,7121294485151041167390),(1679,8412584595705207955609),(1680,9187347845151808798750),(1681,842273746303697030),(1682,136903292166328),(1683,995407130697097386),(1684,310374242490502703344517289643383903584392),(1685,896308694488260742),(1686,564562320289099202343851950216),(1687,819717261098623030),(1688,100062068351030),(1689,7121262966551994310710),(1690,1026944424931434690),(1691,1013429225384230936),(1692,1022419930287661190),(1693,819741997224288271),(1694,837756402579759239),(1696,86441110935733452277014553),(1697,299616551934913580619228512281),(1699,100063074705447),(1700,945857636842258569),(1702,1013428676904345745),(1703,7084252339176946802713),(1704,58336611359628461123166238),(1705,1135043453861634153),(1706,120959836577951),(1707,9298280542510085726375),(1708,34155991682700714220716049),(1709,115459459637401),(1710,1139516820946149533),(1711,1013430876934512797),(1712,58337459954917691727519774),(1714,9334921798841533825192),(1715,1117025756146180201),(1716,3813538712263482532463274011779211),(1717,13087727775),(1718,1117027414004105366),(1719,6715326496793754263686),(1720,8412584595705812050080),(1721,58033752472213224987942950),(1722,76171477315281164759933111),(1723,139104060448956),(1724,8412728729038312980637),(1725,195611453197918226425913270297),(1727,124806650757288),(1728,8412557571359201657000),(1730,1089950282312196177),(1731,13872496542763753201720),(1733,120959836577949),(1734,102815075917974),(1736,8412557571358597644445),(1737,133056746307754),(1739,101167352037511),(1740,1094478076094898346),(1742,1094477526137757831),(1743,1008892085954682913),(1744,133053390454808),(1745,102815746203699),(1747,102816686727315),(1748,1072103831903888079218748375054),(1749,133053390700598),(1750,13208413754460270772262),(1752,1008905284121591904),(1753,702645114417979425),(1754,5608057922228349820951),(1755,8264961087019841667105),(1756,255039526444008785631066185753),(1757,299605367821352953635194265625),(1759,1139516820946329760),(1760,255032272593907155633241767950),(1762,1116992771199459367),(1763,133605964857494),(1765,16309166281),(1766,279803768724178316658479456278),(1767,869298093987979409),(1770,720663361889624199),(1771,11806425149670160719904),(1772,11806208974138932191257),(1775,23878056036510077672480790),(1776,554658800196141051985079140488),(1779,16711983320),(1780,105562780344367),(1781,138555110088899),(1782,34154552728566677006180377),(1783,869298093786661009),(1784,10551749296938616569873),(1785,1013416029702013070),(1786,1094478076094898315),(1788,846779546430816403),(1790,1288112508703596570),(1792,68917073725751215135105169),(1794,13577312602188029632529),(1795,106115020071065),(1798,117570471175457090184601610),(1800,564568668109027014758045581457),(1801,57124143269711187126960142),(1802,8412728728487013326993),(1803,1139547611231649980),(1804,299615645461932311582263738393),(1806,10588894999310626013198),(1807,122406174417886809864421391),(1808,950361788171845811),(1809,76472970819351583290286225),(1810,14508844018487257410486286),(1815,11806461178467179749408),(1816,9150404801458388541468),(1817,51683312953622706023219214),(1820,626472923923361617059356541097),(1822,9298226471827102130332),(1823,10551893420373096783894),(1824,31131869222130632009891854),(1825,1139547609419391129),(1826,107214867251356),(1827,15369650290),(1830,279807093454708262015361998880),(1831,34155991763780352463994912),(1832,96723363430780763346690080),(1833,279803768724178326555694850080),(1834,123314123386407213708361757),(1835,299601136580997818180438376462),(1836,1585388571379499040),(1837,136904768684089),(1838,1072111387911702669827462397966),(1839,8929070911221921120429),(1840,846779545893945483),(1841,76472675437228434505547921),(1843,10551893412126692392977),(1844,102814740168782),(1845,1013416031581102230),(1846,62871485216815312027091079),(1847,16912957552),(1848,123314123386405014953541657),(1849,76472675473257231524511897),(1850,9187505471138766872729),(1851,8264983604474263158880),(1852,62870046285209169762017416),(1853,12987016787981637378080),(1854,106392187177829944342790176),(1855,66800826302568819349110920),(1856,139104932864208),(1858,8154420235271450837128),(1859,279803768724178326555963293728),(1860,1116992768381034553),(1861,65289853400915678606860424),(1862,67705712670180088998838368),(1864,139104060145821),(1865,98967590600816),(1867,93698687838172068329078806),(1869,105565599457344),(1871,1026919682966642856),(1872,10551803340134145040398),(1873,58337533795946528882434106),(1875,15637741718),(1876,869297544030838929),(1877,14508844018487257410486289),(1878,869298093987930257),(1879,138555109621880),(1880,1135009372759752872),(1881,1121497474164662425),(1882,12148154512),(1883,837756396002205711),(1885,8377647825138995449960361045000223),(1886,16912957518),(1887,138553499009120),(1888,10551974491763392094230),(1889,16913416251),(1890,16913416378),(1891,711647912471937057),(1892,106114214731921),(1893,711654513232969761),(1894,1089975025887764631),(1895,111611772813446),(1896,869297544030847121),(1897,864774698855833633),(1899,711652310518341665),(1900,9297870667660967288857),(1901,8928940284290255675506),(1902,711654513232846881),(1904,133053390503966),(1905,9150422813660022513722),(1906,8929093430319905046642),(1907,869298093786652817),(1908,68917073743775511530954897),(1909,1139534415279661201),(1910,1139534415279677597),(1911,810742502202146832),(1912,54408008319310178454085665),(1913,1139516820207952017),(1914,8928940288138948984946),(1915,9298275989428407902297),(1917,139103322112160),(1920,1121502421430018193),(1921,7158178974346951868550),(1922,12987624804168506245152),(1923,16912375920),(1924,103366643826731),(1925,138551350526011),(1926,138551351525440),(1928,138555109081203),(1930,1089987120515678387),(1931,869295894763380881),(1932,12987016787981905428497),(1934,14161494128),(1935,1139540460647653546),(1936,133056008265914),(1939,1072087206259336866963938205728),(1941,124806851911818),(1942,279794096099992167325771186190),(1943,34155069282443334821085215),(1944,1089950282312065105),(1945,547203653097566359689537773593),(1948,9150593983438795243670),(1949,139101778436253),(1955,1135006073687965811)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2575936 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x251c28682450ae9 0x387c19646838ada 0x3741a98a230bf6 0x1a2436389050d5e) (w 0x1a0c38687050d32 0x218c4a381150046 0x1e1c286856d0fda 0x3765c0883310ea)) (q (w 0x314a196cc0514e9 0x47c4a945fb855a 0x360431e8553157e 0xf340db8651186a) (w 0x21944368d550d92 0xcc09c81e10f7e 0x1fba0dbc94500e2 0xea46c98b9f00e2))) (q (q (w 0xab41e48d9105a6 0xea6187886d1b02 0x337c12185c70285 0x112c4a5864d0ada) (w 0x2ae422488711bd2 0x21d43c3863510ee 0x21b41d48391071e 0x1efc43981e110ca)) (q (w 0x1d8c011836506ce 0x251409c8821198a 0x116c1698d928287 0x25140378071036e) (w 0x6de0a181390f7e 0x369c18b85fb0799 0x50c01981b70fde 0x33420a1c94510da)))) (q (q (q (w 0xc15441b780da 0xea6334866b0d52 0x306222dc2351501 0xa8423a45fb87be) (w 0x11d629087c48543 0x1486054812303bd 0x19360be8dd515d9 0x1dcc341c0951891)) (q (w 0x1a0a347c88f0fb6 0x13840b0468385da 0xb5424f81c489c3 0x139c27042d58116) (w 0x1a6e1778bec89c3 0x1a7e6f383230b05 0x21b4354c1ef0f65 0x160c2bf832319d6))) (q (q (w 0x146463281e9046a 0x1f52191c25915b2 0xc8a354c86d0d52 0xc8e0288ad9025a) (w 0x1b0e3f781ef0e6d 0x1cda364c23517e1 0xf244d5472b861a 0x2474588474b879e)) (q (w 0x126e24d89348fab 0x30ec41287450791 0x17d23fbc4d10a76 0x23fa410c9130e8a) (w 0xfd400a4857965e 0x85c65d488587e2 0x23165a38572842f 0xffa489c3ef1b31))))) (q (q (q (q (w 0xf8472f43ff845e 0x2476028834d072a 0x4dc4a3c18d0e49 0x1c924a7c1e503c6) (w 0x39ac0ed803112c6 0x1441128c55129e 0x253e1128c3083b7 0x253c2a08f191161)) (q (w 0x11e45ca89730a7a 0xb6c4bc80090d6a 0x36145f38ccf05e2 0x20ac46788910ee6) (w 0x2f4028819112c6 0x3b340f0494f914a 0x25460c880511862 0x253c00482a3189d))) (q (q (w 0x1440c88963199e 0x253e44889510442 0x9d403c8681016d 0x27e41b9836d0d2a) (w 0x1e6408a8ad31c7e 0x202c11882370f72 0x14442288bd111e 0x2d0203cc1e9012a)) (q (w 0x22c429d853f0a82 0xbc44528d8500f2 0x36c3ed83011056 0x253c3b980fb01ee) (w 0x347c1424079919e 0x7cc3dc879907c6 0x232206dc8bf03da 0x19cc1ab895184ee)))) (q (q (q (w 0x45471f89758d26 0x108a4bbc051108a 0x11cc02989838532 0xd32029c15f02c6) (w 0x25dc3cc8053101a 0x1dcc03c88a501b6 0x253c3ed83011056 0x3b407980f70012)) (q (w 0x8cc768834c80a7 0x1e45c28b7a80f3 0x2f471f40798466 0x4544ba8115114a) (w 0x3b402980790f32 0x211441580f30626 0x253c3ed830100a2 0x1e605288a480a7))) (q (q (w 0x1445e582a31c4a 0x107c0f4841d05c2 0x1f6c422882b022a 0xc8419c8b95129e) (w 0x1ad206dc05100a6 0xbc4476894d033a 0xa8c467819d812a 0x8a43b987b91796)) (q (w 0x2f43ed80510466 0x1e6458a88b1083e 0x2e544a7882b01b6 0x14402983210672) (w 0x4544ba8bd881b7 0x15ca406c051108a 0xe1445849759e62 0x20343cc8b150466)))))) (q (q (q (q (q (w 0x1f6c180882b083e 0xc8419c8b95129e 0x1ee40b5805100a6 0x2bca06dc0db030e) (w 0xe1608a8bd906ea 0xc8419c80db0839 0x14e0288053172a 0xd3420f87c11dc9)) (q (w 0x37c206dc2331da2 0x347c1e147c183da 0x9dc35b43c387c6 0x36144648d6705e2) (w 0x1dcc0288845119e 0x20ac06d8773012a 0x32ac4a381e2929f 0x4324a3c9611db6))) (q (q (w 0x57c77284ed057e 0x251c48e8a2502ce 0x3bd40f2802902f6 0x25844c6818d0e4a) (w 0x253c3ed810d843a 0x107c7598ee4857f 0x247615f839f1486 0x251e17889c11e31)) (q (w 0x151c4648277119e 0x14442283e511ae 0x253e3ed809503da 0x253c4678f090339) (w 0x7b448e82371162 0x1ee43b9810d0fb6 0x20ac15f828701b6 0xca41d440db80a6)))) (q (q (q (w 0xd5c1aa82e705d6 0x22f440589f9126e 0x25440e986930ce6 0xeac0288845022a) (w 0x76c3ed410d8f32 0x67606d882b021a 0xd4c17380df0e8d 0x1a2436382db028e)) (q (w 0x151c3868623134a 0x235c15182831912 0x1ee44de83cd1dca 0x14345a6819115b6) (w 0x23541ba819d1162 0x14c1d58051108a 0x36c08687db0f32 0xbec61340df9056))) (q (q (w 0x151c13b89470ee6 0x3b9446b88c9073a 0x64456d87b9137a 0x1f6c0288845169a) (w 0x76c458419d821a 0x1f6c02980df033a 0x20ac06d88cf021a 0x18fc49188d681bf)) (q (w 0x176448b85c70bf2 0x8843b982f1097e 0x23541ba850d1b1a 0x4440ed88b1033a) (w 0x211408687db01be 0x36c3cc805300a2 0x35c2029c82b119e 0x2f402940db854a))))) (q (q (q (q (w 0x78c1108be680a7 0x14c41580910322 0x4361a181be81bf 0x14c06f80790fb5) (w 0x45402a40539056 0x8943b987db05e2 0x15602888450472 0x24143128d67119d)) (q (w 0x14341ba85750e0a 0x88410e8f310f32 0x235405e8051108a 0xb2203cc053000a) (w 0x3b3c3928d93031e 0x107c1f98b5b144a 0x292c02486a5069a 0x232206fcec5000a))) (q (q (w 0x1e6446780bd102e 0x292c03c82ff01be 0x2114762800511aa 0x232203cc05300a2) (w 0x39ec22f85051606 0x1c0457d88cf096a 0x3a8434a88ef1406 0x1402488d50f72)) (q (w 0x217445e888f0c6e 0x1e43ed80a5017a 0x69203cc82b00a6 0x22fc11b8ec5000a) (w 0x1cc68640df9122 0x22c445f88911e42 0x20320cec05300f2 0x223c02a88ed04e2)))) (q (q (q (w 0x1dcc0288845117a 0x3a8434a86b302e2 0x1ee405e82250fb6 0x233c11c8be70462) (w 0x22c406f8799033a 0x14c42e882b00f2 0x297c4154053914a 0x14340298873041e)) (q (w 0x1af202ac799119e 0x191c16180798ce2 0xdec1bb88a51c9a 0x22f440589351bae) (w 0x14c439820f1056 0x141d586db119e 0x233c22f88a481bf 0x1e6410780df0e1a))) (q (q (w 0x15446a805310e6 0x1f6c01b843881bf 0x192446b81c716ce 0xbbc4528541117e) (w 0x1fe4415805310e6 0xaf403c419d800a 0x67423286750c8a 0xdec1bb87f904de)) (q (w 0x83c45e880b06d2 0x21cc17780050756 0x229425a882b00a6 0x32542818b1a80f3) (w 0x25cc5b98b671cf6 0x2df436c88d70b4a 0x21cc17789350be6 0x1e425a882b00a6))))))) (q (q (q (q (q (q (w 0x15040298873041e 0x1e646788a5000a 0x1234283850b0c75 0x12d458e8e7b0be6) (w 0xbbc10788bd111e 0x2294415805310e6 0x1b5c36c8a0312e6 0x21141b788cf16ae)) (q (w 0x37c00283ab00f2 0x83c415805511aa 0x15602988730f32 0x364c2e38563119d) (w 0xb6c25382a308f2 0x1b5c48887531406 0x21cc1768a090da2 0x23d203cc82b00a6))) (q (q (w 0x233c13786b70b4a 0x37e41580050ff2 0xdbc1bf884511aa 0x22945f3807906d2) (w 0x20ac17680551162 0x21cc3cc87730416 0x3614467407980a6 0x320c537407980f2)) (q (w 0x744226816b16ca 0x202c0528e3f0962 0x23bc44888bf111e 0x20ac46789350da2) (w 0x21cc02a88b1017a 0x28c439241db80a6 0x1f6c111830d187a 0x154458807903b6)))) (q (q (q (w 0x12b474041db914a 0xbbc25d80df1aae 0x22943fc88cf014a 0xda405e882b000a) (w 0xdfc46a80551162 0x1e640ed836f108a 0x1c9206fc05310e6 0x88c21b83b9061a)) (q (w 0xdbc42280df0fb6 0x22c403c81db06d2 0x14c439879900aa 0xaec01f80b480ab) (w 0x1aac33e82a904ae 0x3840b786670cca 0x257464e8757004e 0x9e177809511da))) (q (q (w 0x9c3ed819112d9 0x1b4436b89110d02 0x1ee43b98bc707b6 0x2a042a88459046a) (w 0x224445f888f1016 0x233c05e8055027e 0x235c415805310e6 0x2e201fcec31d8a)) (q (w 0x2444340802708c2 0xf6c2f186d10dae 0x1ee404a8731178e 0x8ac25687db0d1e) (w 0x15fc2be8773043e 0x235c761803f1c2a 0x4fc45e888f1016 0x224402a8519017a))))) (q (q (q (q (w 0x21cc46782ef117e 0x2292013c82b00a6 0x15f43ed84ad038e 0x9c31e854f16a6) (w 0x21cc41588cf05de 0x9e02a851900a6 0x5dc2a08547038d 0x22f4447880b096a)) (q (w 0x21cc17780271162 0xfe452882b00a6 0x1bdc2a089dd1919 0x2294052875102ee) (w 0xfc3dc8049030e 0x22c445e888f1016 0x21cc1778027017a 0x5a201fc82b00a6))) (q (q (w 0xfc46740798376 0x11e42a08b3e807f 0x14da05ac53f0a76 0x23bc23c87011cb2) (w 0x2d40b581d1100a 0x32ac1868522816b 0xfc3ed80550436 0x1ee4109894081bf)) (q (w 0xf3c1e983db10ba 0x15402988731122 0x21720bbc03f0fb6 0x1f6c02a863717ee) (w 0x25cc4ba41c7807e 0x1dcc176840f0db2 0x21cc05e882b01be 0x1ee42a3817700a6)))) (q (q (q (w 0x5de01388b1038e 0x11745d1801f1149 0x178c559848d09b6 0x233c25f87f51e32) (w 0x1b5c36c8a0312e6 0x37c3b982ed081e 0x4fc41588bd111e 0x9c05e88b100aa)) (q (w 0x71e0bb805310e6 0x178c26d82c30b21 0x1cc478c8ab30ac6 0x76e25f82ed0e1a) (w 0x15430e895911a9 0x76c36d8a0906d2 0x22c40bb81c7119e 0x21cc01380bd111e))) (q (q (w 0x37c3b9882b00a6 0x123449842138b4a 0x202c10985d90586 0xa3419782ed117a) (w 0x233c0ed86db1412 0x223c4588177038e 0x14c4398027017a 0x84e06f87731056)) (q (w 0x1af41d5804913d1 0x280c2b182c30ce2 0xa3410985730e0e 0xcbc25f88bd1016) (w 0x233c0ed86db1412 0x2f444788b102ee 0x20ac0298873004e 0x84e0e380df0ee6)))))) (q (q (q (q (q (w 0x33dc0928be71cb9 0xfc3ed80bd00aa 0x14c439877305da 0x2b3202ac6db1056) (w 0x674002860f0322 0x23142a080550cb2 0x1b6c50483690426 0x223c46784bf03b6)) (q (w 0x1f6c01380bd1162 0x235c0e383cf007e 0x37c3b982ed02ee 0x9e415805310e6) (w 0x196a01fc48b1261 0x423e40538b76 0x1b743748453004a 0x1514581869700c2))) (q (q (w 0x15d42b98afb0a0a 0x1b643a98a0312e6 0x625a86d10dae 0x176a012c5190af9) (w 0x50a02ace67012e 0x10aa030c0510f46 0x78a05ec0510276 0x1e2c53840df9ad2)) (q (w 0x1b4c4af41258f26 0x1454092878b0f26 0x322a092c5170a1e 0x2405541778996) (w 0xc14059819103ce 0x6765cf877e8167 0x4940c881e70166 0x28c466d40b3860a)))) (q (q (q (w 0x2ce05987550446 0x4e40e3ca5b1795 0x78c0f0807100de 0x76e059818d001e) (w 0x71c72e86f715dd 0x764037878d0972 0x1e1c177809100e2 0x7660f4818d001e)) (q (w 0x129a109c00f038d 0x1e3425c809900fa 0x1e443be821308f2 0x1de43cb878705de) (w 0x8640ec8d230562 0x634558875503b6 0x4943c080b3000e 0x1a9c6d040b38f2e))) (q (q (w 0x1bda0ecc18f0166 0x78457781e91cba 0x237c0ce41db8272 0x76405981251b42) (w 0x6760ec830503ce 0x1dfc0ba8639004d 0xc143c284fd01f2 0x67409280b303b2)) (q (w 0x2b642b2857e8167 0x153c08e419d83d2 0x3684092878b05ae 0x1b446eb802283b3) (w 0x44456c81cf11de 0x1e5c0928ab70aa2 0x257c059877b0f0e 0x86e1ad80228427))))) (q (q (q (q (w 0x113408884790f1a 0x2b6446d8ab714b6 0x4940b580b30ef6 0x84e109895f0aa2) (w 0x84c1ed85510ef1 0x84e2a787870f3a 0x304c3c5879302ed 0x1e4c67184c30f1a)) (q (w 0x12b40ce877b0f16 0x2cc09282130afa 0x1cc4341802282ef 0x291a11ac2f70bc2) (w 0x8ec256823507de 0x6742be857f0eaa 0x1e443c4877d02ee 0x84c059877b0f0e))) (q (q (w 0x2ce092879703b2 0x5de3c5811d12bd 0x2ce09282130166 0x25c25c82f10d6d) (w 0x1e343c082770b4e 0x2cc02887830f2a 0x2fc20cec79b0f2e 0x1e2c3c9823918ce)) (q (w 0x257a109c0b3024a 0x15fc3c587931686 0x6743bd82250b06 0x2cc09282130eaa) (w 0xf942428226846b 0x8942bf8583046a 0x84c3aa819d0ef6 0x2cc092878b0f26)))) (q (q (q (w 0x121414f8d64833b 0x36e1f280db150e 0x294c5828b731765 0x36c2a7805115ca) (w 0x67405981250f26 0x33d2109c95f01b7 0x2adc6708d25082a 0x1e2c3c98a8109a2)) (q (w 0x8940ce8051024a 0x16a2109c2130166 0x2f8c26383971da2 0x160c5508a871686) (w 0x4943c587930426 0x5dc06d819d0166 0x36e0ec812501b6 0x32145188cbb0efd))) (q (q (w 0x3b5c2038627024b 0x5de0f4861f0f1e 0x9a0cec55b12a9 0xbec68041d9988a) (w 0x108432c8213868a 0x7a42ad83f90fc2 0x107c1098420844f 0x13ac670421383d2)) (q (w 0x1dea11ac4d1164a 0x1e1c0f481250426 0x184a11dc78f02ee 0x16a47808bc1046a) (w 0x14411d83f507e2 0x7a4092877b044e 0x8d63c781770f0e 0x1d141f88f010b51)))))))) (q (q (q (q (q (q (q (w 0x1dec11a821307ea 0x5dc3c381e9024a 0xc544d842138f1e 0x134453285f501e6) (w 0x15644af80510f26 0x1e1c113895e846b 0x26c211dc78f02ee 0x134459285f519fa)) (q (w 0x89c02882350476 0x84c3c781250ef6 0x84e0bb878703d2 0x7a47808d010841) (w 0x1dec0288213074e 0x5dc3c381e9024a 0xf8c16b42138f1e 0x4943bd82270426))) (q (q (w 0x1e3c0bb878703d2 0x67452d895e824b 0x5f43bf806700e2 0x2ed43268c3d14c2) (w 0x7a40bb8787024a 0x28c461e877e824b 0x49476e8db3061a 0x325a092c78f03d2)) (q (w 0x1e3a0cec7270e02 0x25c41c421381b6 0x1bdc25442278ebe 0x1dd40fd88b2846b) (w 0x16dc53c423b8fba 0x1445298ae51766 0x9c60288a8e84af 0x1a4c15186731d2d)))) (q (q (q (w 0xa1e13b81d3126e 0x234c46682f11b81 0x2c240f3429f812a 0xaee08a80da854b) (w 0x9a15fc54f0a75 0x372c01342c98bee 0xd362a7899285ff 0xdde17881f31d55)) (q (w 0x10cc21d851711fd 0xe765678a6e86f7 0xea64ff85111c71 0x173c1e9c511177d) (w 0x10ae4008026882b 0x14441c8d3319a9 0x10e63018026886f 0x1f0c229c5190d91))) (q (q (w 0x1aa40f4851908bb 0x118612c8ad918ca 0x1d520bbc1770f0d 0x1dea242c75903ea) (w 0x1216242820b03f2 0x9241258247143d 0x26417d87608497 0xf941fb88511932)) (q (w 0x14449283a68917 0x3592246c48b0122 0x12c663d82f905f6 0x3adc04c82210ec1) (w 0x3a7c66344c390a2 0xea42ab8256898f 0x1dc440b8c5904f6 0x1d543b7876b0ece))))) (q (q (q (q (w 0xa8c663427b8132 0x228c0ce891105b2 0x9ec44d86df0ed2 0x88410e8225098e) (w 0x7a421b82e100a2 0x26cc26184b10832 0x3b9c751419d8916 0x214475b80990ec2)) (q (w 0x123463d427b8916 0xa5c6b28ed1058a 0x122c0ce827b083e 0x644758419d80a2) (w 0xbe4110809103c6 0x2947778c9f05f6 0xeac0ce864b0132 0x107c1ef8412833b))) (q (q (w 0x21ea13dc221072e 0x12162c7cd014a 0x105467c42d98c1a 0x9e41cbc39704d6) (w 0xf7e16286390986 0x22a41cbc3970009 0xb641ef80a50c6a 0x3ad4013827b058a)) (q (w 0x169c363874084f7 0xdd436f88a106aa 0x1f3c453878d022a 0xb6602880271146) (w 0x1f743bd88170fad 0x34ec16c80a50fb2 0x1f7216cc72f00a2 0x8cc16c43df9a16)))) (q (q (q (w 0x9ec0f482210472 0x1344013427b9d6a 0xc46188802685b3 0x9a18ac315004d) (w 0x17d401344138c16 0xc862f28320882b 0x9a20cc605004d 0x135c01344378c12)) (q (w 0xc6618c80268917 0x9a18ec31d004d 0x17942c5448d94b6 0x131e2f28a388963) (w 0x9a268c5e51531 0x2be401344d78dc6 0x142e59680268a0f 0x2e0a291ca9f004d))) (q (q (w 0x1ffc01345378bca 0x158e46d80268a8b 0x256a2bacbdb004d 0x17944ef458b8bca) (w 0x176640e80268b23 0x9a2f9c5e50da5 0x312c01345f5973a 0x180e62380268bef)) (q (w 0x9a302c5e51455 0x17946274609904a 0x184e4a180268c17 0x9a30ec5e50ca1) (w 0x1794666461f983e 0x18ee2f28ca08c4f 0x9a31fcd75004d 0x3674013417582ea)))))) (q (q (q (q (q (w 0x191e6cc80268c8b 0x9a324c97b004d 0x37ac013464b99a6 0x19965f080268ca3) (w 0x9a33ecc3b004d 0x371c013407780ee 0x1a3e2f28d928d03 0x9a0d2c5e50349)) (q (w 0x17946b646979c2e 0x1aa62f28a4a8d4f 0x9a364c5e51d89 0x239c01346d39292) (w 0x1b8e4fb80268dbb 0x9a201c5e50805 0x1794770412f825e 0x1c9650080268dd3))) (q (q (w 0x9a3a2c5e5132d 0x17942e947298e52 0x1d1e49780268ba7 0x9a3aac929004d) (w 0x17945ca47579bea 0x1dce54e80268ed3 0x9a3bacb37004d 0x1794366477991be)) (q (w 0x1df655280268d9b 0x9a3c0c5e51725 0x17945b745f18be2 0x1e662f28f208f23) (w 0x9a3dcc5e512c5 0x1efc01341138226 0x1f6e4d680268f7f 0x2f2a0aec5e502b9)))) (q (q (q (w 0x32bc01347f58bca 0x20062f2895e8fff 0x9a405c9b7004d 0x1c0c013480d9376) (w 0x102e2f2840a8e07 0x9a039c5e500e5 0x2f44013411d823a 0x20964f28026903b)) (q (w 0x36aa303c607004d 0x1794024482b8bca 0x211665480268093 0x9a42ecbaf004d) (w 0xcac01343498692 0x21ce2f28a928657 0x9a447c5e51331 0x17ec01348919226))) (q (q (w 0x208641080268bf7 0x9a0dbc1b7004d 0x20a401348a596be 0x22c655b80269053) (w 0x3c52266c4cd004d 0x1f5401348bd8bca 0x1fde3fb80268fab 0x9a45fcb7f004d)) (q (w 0x179412b40279686 0x9ee2f2827a84af 0x216a22dc45b1c29 0x242c42145e59272) (w 0x13d4239803c918b 0x22d227acf390a5a 0xd1c087452d9dee 0x3f40aa84ed036a))))) (q (q (q (q (w 0xc7430f848b09fa 0x75207ec13118aa 0x8dc15d410f8d8a 0x6d613184e282ab) (w 0x2bc2271ca311d19 0x18d442444ed896a 0x20dc28885570c3f 0x2e040d346c5907e)) (q (w 0x2f9472741a79066 0x210451985a706d2 0x210c41c81a707ca 0x1c1448285530a3a) (w 0x211c28185410ae2 0x20dc41f8bdd1076 0x20cc35c875e834f 0x80c10482070f06))) (q (q (w 0x2f7441d81a703d2 0x187c41b883f0c7a 0x14420d3c7a50d8a 0x187c41f88370b16) (w 0x1d7c56788328d8b 0x187a464c1ff0402 0x20fc28a850f0be6 0x231230fc6c5106e)) (q (w 0x171c1a28cf305c2 0x294c57285f9098e 0x211c28186351092 0x169c6978bec898f) (w 0x20cc104884305de 0x210430f883b098e 0x69c01186c5108e 0x17ca0d3c7a50a06)))) (q (q (q (w 0x131e22384410a2e 0x1f9a0d3c1a71055 0x187e65586a5061a 0x1a963e287830ebe) (w 0x522362c5290ebd 0x21240d388370aca 0x127407448c58c6a 0x160428780e98896)) (q (w 0x8640be85510216 0x31fc0fb8c14919f 0x362c052884308f2 0x156c01188390f8a) (w 0x61c4248ab91696 0x20dc41f80490c6a 0x231441d81a70a06 0x235e2ad87a491ab))) (q (q (w 0x153c3e2883b03e2 0x13ec0778b6891b7 0x1574231846f12de 0x49c4748eed130e) (w 0x23a423184fe81df 0x118e093883f106e 0xa7406189251065 0x13c4742820902c6)) (q (w 0x118c5c6844b0f4a 0x236c09380ef1076 0x20fc41b88e903d2 0x80c41d40ef8932) (w 0x20fc5c689870f4a 0x32143f34463906e 0x1e9427dca31042e 0x80c3e288330ebe))))))) (q (q (q (q (q (q (w 0x7a40fb820f041a 0x1f145ee8d4c91b7 0x1e940ff81eb0ebe 0x118c46d883b0aca) (w 0x118e41b883f0f06 0x309c20f83f31a65 0x20ea46dcef3185a 0x82410286c58d8a)) (q (w 0x1b1246fc837107e 0x20dc41f81f103da 0x20ec2b08b968d8b 0x236c3af80ef040e) (w 0x237c41986c50f8a 0x118c0f48837107e 0x1fc64040ef91ae 0x30b20efc1df01a6))) (q (q (w 0x20cc1fc841f166a 0x14a407781e91b6e 0x1f9a231c837107e 0x29c0548bf318c2) (w 0x2fca05fcb99017e 0x2fe05f88d79956 0x57c32c82971851 0x6b40d98c8105ca)) (q (w 0x34c0ef807f17e6 0x2fe05f88db01ae 0x1f9c0818d150381 0x29c0548c8117e6) (w 0x2fe41b883f017e 0x2fcc7318e731735 0x118c05f8041009a 0x1f1205fc0ef03d2)))) (q (q (q (w 0x237c362883311b6 0x2fe0f480bf0f4a 0x1f1441d839d1c45 0x8040f582031066) (w 0x3bc41b883f0f4a 0x19620d9c0bf0f06 0x35746e78d33068a 0x233c77542e587f2)) (q (w 0xb94419820f1076 0x1e0c0778837107e 0x1962172c1b3017e 0x20cc54a83f90886) (w 0x1f140fb81f51076 0x2fc3c181b305ca 0x3bc0f48837107e 0x2b7c0ac8cbc817f))) (q (q (w 0x1e0c41d857f083e 0x11d40f981fb07f2 0x7a441b883f0f8a 0x6ce05f875f01de) (w 0x18a41a2815909e5 0xfe46af8659197a 0x1e0c4c48c2c85cb 0x834172883a873b)) (q (w 0x1d7c07781e9073a 0xb960d98d5d017e 0x2aac6af8a6b0cb1 0x8341ce444387f2) (w 0x357417284431076 0x3bc0f48837107e 0xb960d980bf0ebe 0x20ec3c185191dd9))))) (q (q (q (q (w 0xb9441982110416 0x6ce05f875f0366 0x1f1441d851915fd 0x7fc0f682070f06) (w 0x2fc3af81b30f4a 0x232469b40bf81de 0x14642c240ef8fc6 0x7b43c1875f0982)) (q (w 0x7a407787c503d6 0x7c435240ef8f4a 0x6ce41d8203040e 0x3be3d281e901de) (w 0x3ba2108c1e90c3d 0x1e0c101883b16f2 0x7a441b883f0422 0x2b7c57f42e58f4a))) (q (q (w 0x7fc10387831076 0x20dc41f82e50ebe 0x1d7a077c0ef0f4a 0x7b43c1883b1c2a) (w 0x3bc3e281eb03e2 0x3be3d28837107e 0x6ce3d281e90365 0x20fc54085151a99)) (q (w 0xb960d980ef106e 0x1d7c0ff8b710f05 0xe763d281b305ca 0x1d7c0ff8d110f05) (w 0x7a43d281b305ca 0x49c0d589668887 0x3fc0618735072a 0x1e0c1ce844311d2)))) (q (q (q (w 0x20fc172875f03fe 0x1e9407781e9106e 0x20fc22940c38366 0x1d7c077c1e9106e) (w 0x6cc0f5878303da 0x30e06187c50f4a 0x8043c1883708b5 0x82441d82050ebe)) (q (w 0x20fc3d280c31066 0x2b7c03c85848187 0x20dc41f8d2c80f3 0x36dc41941ab83d2) (w 0x41c0d68d3303be 0x35c04480790356 0x7a441b883f01a6 0x14846db41ab8186))) (q (q (w 0x40c20d87e71066 0x1fc0f481b9035a 0x20fc69681b38186 0x33424e81e9106e) (w 0x2b7c7458ce2819b 0x20dc41f849d019a 0x34ca066c0c303d2 0x278464041b987e2)) (q (w 0x33c0dc88331b6e 0x20fc0b4815f11d2 0x33e06181e9106e 0x36dc46b81e91731) (w 0x33c0838d331066 0x6ac06680d10b9a 0x30c0f48837107e 0x29c05487e6819f)))))) (q (q (q (q (q (w 0x36dc21188328357 0x33c06481030356 0x20dc0f480c30b9a 0xc43f340c9907e) (w 0x77e03680f10373 0x3340648a4502be 0x30c0f48837107e 0xfec3f340c9819e)) (q (w 0x7a40af80310186 0x235424640cd819e 0x5a4066807100da 0x1232066c0cf03d2) (w 0x816038806d0c6a 0x2fc42480310fce 0x33c06180cd0206 0x20cc28c8db685cb))) (q (q (w 0x1e40d9439d9a66 0x20dc41f80d90112 0x33406480c303d2 0x6ac1728167073a) (w 0x33c06681070206 0x72203cc0c303d2 0xe6c6998c231a52 0x7a441b883f072a)) (q (w 0x3260ac81530186 0x6aa066c2fd01a1 0x283c6db80cd1976 0x243c04480c91066) (w 0x20dc41f85190a3e 0x32603c80c303d2 0x33e14b83411735 0x40c0d685210fcd)))) (q (q (q (w 0x3240f48c8102c2 0x38420d6c0c300fe 0x1f9a0d9c1090376 0x58403f812b0242) (w 0x20fc41b80c30366 0x20cc0d68db703d2 0x1e40618087185a 0x6e406841ad8192)) (q (w 0x2e6c20082970306 0x7040e480f10682 0x20fc1d0855f141e 0x30c05f81e9106e) (w 0x36dc6428c808367 0x6b406184070366 0x6fa0d9c079029a 0x34cc61180d103be))) (q (q (w 0x30c0f483950736 0x33c06c41b9829a 0xe846718197141e 0x32043f38db701e2) (w 0x30c0f48837107e 0x6e441981b3029a 0xc41028079035a 0x332067c0bf1092)) (q (w 0x48c5f981970596 0x3440698ce31b6e 0x6e441981b3019e 0x7a441b883f029a) (w 0x3360d680790186 0x34c67181e51b6d 0x4240d68837107e 0x3240f480cd02c2))))) (q (q (q (q (w 0xa5c06c40cf8186 0x36dc1d08ce3074a 0x20fc20380cf0356 0x137c0d68079106e) (w 0x3340b081030212 0x33e06180c903d2 0x20cc6998b9f01a1 0x3340d684df019e)) (q (w 0xc92091c0c903d2 0x1f9c037806d05aa 0x308c06c80d10246 0x20cc1cd8c2d1a66) (w 0x137c0848103019e 0x3240d680cd02c2 0x7a441b883f00f2 0x49c34040798186))) (q (q (w 0x308c31a88331b6e 0x30c05f8849107e 0x1f9c03782d48193 0x6fc08481030896) (w 0x30c0f48837107e 0x3240cb40cd8192 0x30c0668b9b020e 0x308c6a4841a8193)) (q (w 0x1f9c41980f101f2 0x3245f9806d1b6e 0x10402780c303d2 0x1e405d80c1009a) (w 0x30c41b883f0b9a 0x36dc5f98b988177 0x30c0f48c231066 0x2ec03c804d0082)))) (q (q (q (w 0x155406140bb81de 0x20dc03c804f107e 0x55c699841a8183 0x32606181e9020e) (w 0x21c0658c2d0835 0x20cc06480c10392 0x3bc05d82111b6e 0x1e606181e900f2)) (q (w 0x78205dc17912cd 0x2fc42481e917ea 0x30c0f480bb1902 0x2fe2a8857e8177) (w 0x7ec41d80c183d2 0x1d7c06180bb0f8a 0x7ec41d851900f2 0x1e43af80bb0f8a))) (q (q (w 0x20dc41f83fe80f3 0x1f12064c0c30177 0x1e0c3af81f3119e 0x20fc41b80c300f2) (w 0x30406140c98192 0x13ec3e240c18192 0x8340fb88330ebe 0x7a4060883b041e)) (q (w 0x1e603c87830186 0x3802060c17d12ad 0x11fc3aa40c3845e 0x20dc41f8a6f0193) (w 0x2fa065c551118a 0x86406040cd8432 0x33606580cc8183 0x156477875300a9))))))))) (q (q (q (q (q (q (q (q (w 0xe9c32d85cf15bd 0x159411883f91abe 0x3be2a88984819f 0x1b4205fc0cb017d) (w 0x1e40658d0f00aa 0xbdc11580cd0f8a 0x12e405f82311066 0x2ec3af88431072)) (q (w 0x10445418af68197 0x145c02a86d10e4e 0x3343e280790196 0x2fc118883305ee) (w 0x1d7c42188390972 0x11fc6c540558176 0x16ac13986b68177 0xf8c30340bf85d6))) (q (q (w 0x82442940cb845a 0x1e2a066c84b0f4e 0x48e43287ad0402 0x34009836310fd) (w 0x5e600b867682af 0x65e1ca839b0021 0x6ae3fe81f10e6d 0x6b63fe81fb0031)) (q (w 0x1ff20d9c51d11c9 0xd0c00841b98256 0x6ee210841f052e 0x77e3c981eb0f65) (w 0x77c06d81eb0731 0x185c18d855d0ac2 0x77e2ad81cb03d2 0x32ec6428a310fdd)))) (q (q (q (w 0x8460988a2e840b 0x21a210cc20f0c5d 0x8660bb82191a9e 0x1cda116cedd0fa1) (w 0x8be1868a31187a 0x156c2a7822d03d2 0x1ff2118c20303be 0x9ce518830d187a)) (q (w 0x153c11681e90462 0x153c09281df0ab6 0x1e3c0ff87b083bf 0x153c0ef8db30ed6) (w 0x2e1c65c41df8ab6 0x18e40938bfd124a 0x77c0938bfd0a62 0x24c14c88228463))) (q (q (w 0x2ff40d8815f02c6 0x1ccc23381e9024e 0x3bbc1038b328363 0x108c1f981b0840f) (w 0x119c0ef81e9083e 0xe5435482068363 0x8c40d8839b073e 0x6c60ef84670e66)) (q (w 0x6c2103c5191715 0x18f435c41b18a9e 0x8c40f884028463 0x18e43d342cb83d2) (w 0x1ba40f482310596 0x7a42a782590462 0x50a165c1b103be 0x15e412141438322))))) (q (q (q (q (w 0x31bc29e84ff1276 0xa8c55c897908f2 0x21b431a87f510ee 0x24445f819103c2) (w 0x20646f480350062 0x219c05487630972 0x1fd40db40358286 0x1fbc03087a300de)) (q (w 0xafc5b04035806a 0x161c2fc86088287 0x1134420870f1236 0x3cc41041b78ac6) (w 0x171c20a89230cae 0x169c48d896b0bf2 0x210451988391702 0x299442181b7121e))) (q (q (w 0x20dc41f855705b2 0x1c1448287010e32 0x211c03c85410ae2 0x1d1c0798680836f) (w 0x210a16ac5f703b2 0x2f3c56442e5896a 0x29bc26b854d092a 0x17d40ec82d90a2e)) (q (w 0xef424b8754864b 0x20fc16a853b03b2 0x2484644434185b2 0x5ac3e283411092) (w 0x33f429d8a2d0f4a 0xb64280811100f2 0x158c192883b0a06 0xd0641b883f05aa)))) (q (q (q (w 0x14440ba8a890fcd 0xc7416c88371592 0xd0e41f82d503b2 0x34c06a8d33047d) (w 0x244280802f044e 0x1e40e781d10222 0x1c040c888ef0f8a 0x5d43ff85030ae2)) (q (w 0x15ac30984990942 0xd0c0b58187032a 0x180c16c807909ae 0x15042b6883f05aa) (w 0x1a646fe42278a8a 0x15c42ab870d14ca 0x140c192883b044e 0x64430987c502ea))) (q (q (w 0xb6441b8079032a 0x89e2a0883f05aa 0x20ec0ba8503036d 0x15141a184d70a9e) (w 0x1dc3fb439985b2 0xc741a183990fce 0xd0e41f82d503b2 0x89e1a1816b044d)) (q (w 0xb9641d82e515e1 0x5d428183251072 0x11e40ca844d0c26 0x89c3aa853b0682) (w 0x20fc41b807905aa 0x2b84421422785b2 0x1e40888839102a 0xb6451687c50a06)))))) (q (q (q (q (q (w 0x20fc0648a6f1076 0x2022192c175106e 0x113441c88151a76 0x28b43e283250a02) (w 0x5ac3aa847900f2 0xb92192c2d90a76 0x113422a88390da6 0x20fc41b80790a02)) (q (w 0x140c3aa847905b2 0x39ec42142e582ea 0x20ec0ba85031072 0x1c04004828b00aa) (w 0x4dc3e281cf11de 0xb940888079064a 0xb9616c853b02d6 0x3c42808c3f1161))) (q (q (w 0x14ec03a82e50fce 0x205203ac2d90eaa 0x11344ea82e59a76 0x1c8c5e1883900f2) (w 0x5ac16381910f8a 0xb642a98827091a 0x34d441d84b50a82 0x20e441b883f00ea)) (q (w 0x15aa192c0790a06 0x20ec2748199036e 0x146c28188371a6a 0x20fc03a83250882) (w 0x21245898840836f 0x15040db87a50ab6 0x20dc69a883b096a 0x20fc03a85031072)))) (q (q (q (w 0x210c192851b108e 0x153c73e883a836f 0x23bc38086371092 0x20c43e287a515ce) (w 0x1f9c544818f10ba 0x1d42a0807901e2 0x20e4458811102ea 0x205203ac2d9036e)) (q (w 0x95409887c506b6 0x1d424684790906 0x11340ba822700f2 0x6dc45881110ac6) (w 0xcbc1ee40759072 0x375c34d82c3051a 0x1b6c25a8b1d126a 0x39ec3838a030e1a))) (q (q (w 0x294c4938790836f 0x20540db88330502 0x212441c855b1086 0x140c41586390c6a) (w 0x66403c87e5107a 0x69e462883b034e 0x70c19e80ed0641 0x19043f740ed878e)) (q (w 0x11e023815e836f 0x62e0c5818f0fd5 0x89e4d583d510ed 0xaa2146c54f133d) (w 0x12b42ee42bd857a 0xcbe2a88cfc864b 0xa3419ecf470c11 0x9ac132859b0b2a))))) (q (q (q (q (w 0x165419e428d84d2 0x9ac132833d8b36 0x824743434184d2 0xf3c62d85410f66) (w 0x99465189b3133e 0xa34455826904d6 0x1c844d28740851b 0xa3444f43438b4e)) (q (w 0x328c1d5802305de 0x22ec134826b04ca 0x21cc304428d8682 0xa362cd8595051a) (w 0x9ac4068e211c8d 0xe662a0845e8683 0x359402887150681 0xa34132826b04d2))) (q (q (w 0x9ac1348265067a 0x9a61f1842084cb 0x9ae4c785511325 0xa36132834d0a51) (w 0x212a19ec3630ff9 0x1dda113c2271356 0xd063ce88d306ee 0x10521b1c1ad0e21)) (q (w 0x52c08386191206 0x52e0e281bf09e2 0x243c042822913e9 0x53c0c282650026) (w 0x2160288007027a 0x4f40a882291305 0x2e920a7c051000e 0x53c56e81c584ca)))) (q (q (q (w 0x144003813d02a2 0x5a40418196829f 0x1c09e8229029e 0x20e132808500a2) (w 0x52a0a7c2291551 0xa14198806b1676 0x14416c848d00ee 0xa04024406b8452)) (q (w 0x4414d806b0642 0x8a40a6841b020e 0x2140a7826500a2 0x1c09e8083029a) (w 0x6f4674400780a2 0x1e0c28083000e 0x972035c26507fd 0x3382041c12b0f86))) (q (q (w 0x112a042c2650a22 0x994495414b84ca 0x53e132890e829b 0x28f20a8c2650aa5) (w 0x99449d416984ca 0x8a61328a6e837b 0x5214dc2651425 0x994008401584ca)) (q (w 0x2e132800a8023 0x14421bbc2650b85 0x9942ba439d84ca 0xef613288e88743) (w 0x17ca1eac2650aa9 0x99429243f384ca 0x10061328b6287ff 0x30ca057c265015d))))))) (q (q (q (q (q (q (w 0x9944d3444384ca 0x114e13289ae8897 0x209a231c26519c5 0x994661447584ca) (w 0x125e1328d80892b 0x299201bc265006d 0x99434044c184ca 0x69613281a489d3)) (q (w 0x1b4a278c2650b91 0x9942fe44fb84ca 0xaae13282aa8a23 0x1ca2290c2650e89) (w 0x9945ee452584ca 0x154e1328a808a8b 0x30122aac2651af1 0x99473a455d84ca))) (q (q (w 0x15961328d288abf 0x38522bac2651dd1 0x9946c8457984ca 0x12e132804a8b2b) (w 0x14a22cdc265172d 0x99474f452984ca 0x170e1328cf08b57 0xe4a2e4c2651211)) (q (w 0x9941e1439384ca 0x173613288848787 0xff2196c2650659 0x99422d43fd84ca) (w 0x1176132845c88b7 0xf4a013c265004d 0x99426343d384ca 0x3a613280e8898f)))) (q (q (q (w 0x30a2eec265119d 0x99406040c384ca 0x33e13280ce8183 0x5e2065c2650195) (w 0x9940cb417984ca 0x6ee13281ba832f 0x34d216ac26505a9 0xc044de426584ca)) (q (w 0x17f62fc8a228be7 0x99c1c380370ff1 0xf540c081c2870f 0x10b421385a28c0f) (w 0x186608884e88c27 0x1e243d5820116ad 0x21f43b28aeb182e 0x238c04880990f96))) (q (q (w 0x269437a82dd03ba 0x184c38f871d0db6 0x109c443887904ee 0x206c43182ef0852) (w 0x88c77d461f9116 0x18be256876510fa 0x221a021c0430015 0x19063788a5d0c26)) (q (w 0x24443e81911be5 0x77425588e30f96 0x10a4213864110f2 0x187e40d861f1116) (w 0x225c3e580990c5d 0x77425588e3094a 0x184c38e86f50c6e 0x206c2148427110e))))) (q (q (q (q (w 0x21e430f884d1116 0x12d41048b3c894b 0x156c43e87ab11c6 0x10a421385410a9e) (w 0xc345fd86ce8413 0x1d943e582230772 0x178c43c84b903ba 0x1c7438c86f50e4e)) (q (w 0x10a4213870f0b4e 0x218c1778887085a 0x206c252883500a2 0x1f2c230835a8773) (w 0x44409c855110f2 0xb6428b8ad1023a 0x10a421383b91126 0x129441a8051084a))) (q (q (w 0x1eaa309c88b1036 0x21743e5884d1d82 0x1b3c08881391052 0xb64309887d1882) (w 0x187e25288351182 0x140c3c4820f09d9 0x10a421381750ffe 0x129441a805110c6)) (q (w 0x13b6445861310fa 0x238c37b86990c3d 0x222c214861310fa 0x221a276c4ed084e) (w 0x297427688930e1e 0x10a421388e30de2 0x222c309887d085a 0x514208442d90f2)))) (q (q (q (w 0x14443182f70172 0x1a1436d84a5106a 0x10a421384ab0dee 0x1d9425b8af11116) (w 0x2443c481e9042a 0x109c4a28a0d03c2 0x129441a81390852 0x2e643e887902fa)) (q (w 0x238c25a807d0ec9 0x222c0488cc514ae 0x64418b89451036 0x109c31c8879109a) (w 0x218c3f888810852 0x129441a842d00a2 0x1f643e80b90f56 0x326c08083ed09e1))) (q (q (w 0x213444b819115b6 0xa4421686390c6a 0x4e403e836106ce 0x206a03ec4a5106a) (w 0x109c088887906b6 0x1f43e581fd0852 0x129441a805110c6 0xbbc44540b990fa)) (q (w 0x2940ee86f71cba 0x10a421388791036 0x218c03e87cb03fa 0x21f4252883500a2) (w 0x1724367407d8172 0x224c5db81490512 0x218c21283b90412 0x162c460887900a2)))))) (q (q (q (q (q (w 0x20d431a889700fa 0x10b431c884d094a 0xf9c6fc407d9116 0x13ac2b3865c8173) (w 0x5164d1800a8203 0x18fc13e8f2b0a45 0x82632281450016 0x7d4551811111e5)) (q (w 0x10cc3bf824f1392 0x1fbc39282c918e6 0x5fc0b58d390e22 0xc64028817b0306) (w 0xf3c1f383eb0412 0x8260c186471122 0x2002148c03908ad 0x14f445a87df1e66))) (q (q (w 0x11fc64181370256 0x132c269814b12fe 0x22a427c86351132 0x3c1c28186350522) (w 0x7dc45a42918046 0xa8c1a0893718ce 0x2946f688770c16 0x4dc09587df1002)) (q (w 0x18d442486c912fe 0x3b621dcc1111e0e 0x11e445a835b065e 0x20043ef8c75089a) (w 0x4c42a084f90a7e 0xee449384d30242 0x140c08882911152 0x1b2401182771e0e)))) (q (q (q (w 0xa4631a8849119a 0xb7a1adc5031995 0x22d42a08c01137e 0x320c29e85110546) (w 0x11540a5847f18d2 0xd6c3ef80a509fe 0x132c78385031132 0x12c401182771642)) (q (w 0x22a431a8849119a 0xa4459084d312fe 0x1045b442918c6a 0x1f043ce81e90eee) (w 0xd6e3de8bd903a2 0x128c27f8b9f1cd9 0xbc42e2815d0eee 0xb7c16e82a305c2))) (q (q (w 0x111c1ad86950d66 0x233413b84b10a06 0x11540a542f18c6a 0xbc427e84ff0996) (w 0x29478385031132 0x29dc01186351152 0x64c0c3816b0a06 0x18d436481910fbe)) (q (w 0x169472d8d5285e3 0x3b6452e859f133a 0x43c40086930bd6 0xbc4088812b03aa) (w 0x25fc3ef88a9014a 0x5ac0c381930322 0x3c1c01182770522 0x212446685030d92))))) (q (q (q (q (w 0xdbc4ce42918c6a 0x6543fa42f183ea 0xa4400782b1084b 0x31ac2e242918d92) (w 0xac42418c690792 0x5141c7852c884f 0x11fc64185d30016 0x132c58c814b1436)) (q (w 0x4ec5e68b1109fe 0x18d444c842712fe 0xa4434886c90962 0x27c4480438f8a06) (w 0x8c58c80a506d2 0x1f7c0f7813b09fe 0x6540c887bd12fe 0x22a41c7816b030e))) (q (q (w 0xa44028869110ee 0xa4631a86c90a06 0x21dc4f886f91ca1 0x23bc35986d100a2) (w 0x8c05281d10d2a 0x25fc3ef81ef0276 0x64c0ca81910f7a 0x21dc364816b030e)) (q (w 0xe3e31a88a900a2 0xdfc1e680b11e21 0x4b44bf88010562 0x18d402888770276) (w 0x1b241b48da7071e 0xab401b82508853 0x27c44e7442d8562 0x9bc02888770e96)))) (q (q (q (w 0x369c2148365085a 0xe3c31a889906d2 0x12c421344578d92 0x115c2ca827d12fe) (w 0x369c2148365085a 0x1b2431a889906d2 0x2eac45a4427871e 0xb042a08551079e)) (q (w 0xb060288877176e 0x17247888abb1e0d 0x2334028887708fe 0x109c16088c112fe) (w 0x1b2431a88990522 0x3c4419a86228853 0x172420682e907ba 0x1c3436d8e5d05c6))) (q (q (w 0x15642a888b50ae2 0x204444c86390a82 0x66402888771186 0xb04460897f0276) (w 0x18d43648291084e 0x111429d41998996 0x66429e42c18996 0xe3c16084290a7e)) (q (w 0xf2471e868e8333 0x300c78343358d92 0x247c19a83dd8546 0x14443b86c91436) (w 0xcd2214c6351152 0x10a41b08365085a 0x1b2402886351132 0x1441ee88768853)))))))) (q (q (q (q (q (w 0x18d445480a5084e 0x11cc47e8a2687bb 0x8a414d823f0552 0x13fc28081bd0d5a) (w 0x5bc22684ad0cda 0x38fc0ee84a701c2 0x1b44477875303a2 0x30d420682b505a2)) (q (w 0xf741e683c90e96 0x4ec214847908fe 0x226431c80090036 0x14443b86c91022) (w 0x1ef421381cb071e 0x18d445480a50332 0x23044bf40e180fa 0x120c19a83cc83bb))) (q (q (w 0x66407081dd0562 0x2941c786c900a2 0x1612070c6351152 0xcbc2a884cb08c6) (w 0x1e743bb88b50a32 0xc8c0fa81f903fa 0x1b240e580e103d2 0x18d402888771132)) (q (w 0x1ddc25c81da81c3 0x88c78389f10452 0x14443b88991906 0x24409c81e11152) (w 0x18d407087df128a 0x4fc00f41db871e 0x1ddc12182ed1412 0x22a402888771186)))) (q (q (q (w 0x1f445a87bd03d2 0x7c4608cc4803f 0x7a4213819903b6 0x4e44a281e10122) (w 0xe3c31a80e10fbe 0x1304493401f8046 0x30243fa80f3117a 0x11fc00f86c9079a)) (q (w 0x35044788dd881c3 0x31fc783413f83ea 0x8c45a8c01014a 0xa4444c8b110452) (w 0x1f7c454847f08f2 0x64429a897f0c6a 0x1b2407081870326 0x1b2a070c6350906))) (q (q (w 0x66634985e9120a 0x38451b801f0849 0x368c24441db8d92 0x1e0209fc0a5027e) (w 0x21dc2eb826707c2 0x4dc01187df027e 0x23427f88011152 0x2c44265814b08aa)) (q (w 0x212444c81db12fe 0x28dc3478635003e 0xe1209fc6c901c2 0x1ef43ef8bd90332) (w 0x18d40b581870322 0x3c443fa81998d92 0x4fc0a7839d1002 0x7c42482911132))))) (q (q (q (q (w 0x1b240708a370c6a 0x12d46098ae2827f 0x1f7c0b588b51802 0x664012879c83b7) (w 0x22a40ed8b1f1e22 0x3c1c05d853d1aaa 0x2124148815d093e 0x3843478635003e)) (q (w 0x1afa012c13f0d92 0x38631185710bd2 0x4fe1ba811503ee 0x13fc40081990771) (w 0x132c0a58455011a 0x7c42482911622 0x18d444c82510046 0x76e01286c90562))) (q (q (w 0x7dc27b81e10fbd 0x66440b853f03d2 0x8a40a788b51002 0x28dc148889903b6) (w 0x233413b88a91e0e 0x7c42486c90046 0x300414341998c6a 0x61c1df8597014a)) (q (w 0x44409b83b90fbe 0x52c268859118c6 0x3c441ce8b110996 0x233445482770332) (w 0x944011801f1092 0xac431a8899146e 0x22d20ccc0250d92 0x18045708877159e)))) (q (q (q (w 0x4ac1a088011db2 0x8c15182910222 0xac444c8a3704a2 0x1f7c0cc80250d92) (w 0x23320edcf070c6a 0x2940ed835b1c3a 0x8c151801f1092 0xac444c8a3704a2)) (q (w 0x66422380250d92 0xf0429886350fbe 0x22a4588816b030e 0xac444c8a3704a2) (w 0x355431a80250d92 0x1b320edc6c90a7a 0x76e0cc81db0882 0x108a0eec20f0b39))) (q (q (w 0x1c8416f82e101ce 0x2ec3de426784ee 0x39ec2b782030a82 0x125413386b512e6) (w 0x233413b81dd10ee 0x200478388a9096a 0x76c28b851f116a 0xa8c00f88490522)) (w 0x28dc1288023055a 0x1b2415886351132 0xedc199004a 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,53337788649276247558649674893585809437),(2,2039994),(3,7121154867514808877195),(5,98967590600839),(8,98967590600843),(10,98967590600851),(12,657604719695413264),(14,239478555724302879372056982676053456799775627191435274),(15,16912932979),(17,46),(18,16912826483),(19,1013431426220572786),(26,58035339139938382456430656),(27,6899911046515666509959),(31,307042076661072441721976324130),(33,810742500658585735),(35,55616823422429918951276679),(36,12483534963),(37,1139516821147476125),(40,1581239),(41,1139531665628430507),(42,123707273224246),(44,837722862441324602),(45,15975389310328519385120),(48,842273746303631424),(53,123708078530705),(57,13758840947),(58,12214747190),(59,11476754546),(60,12214255649),(61,1139547609419481166),(62,67),(64,115461070446742),(65,7969772646700835553418),(66,616557615696794525398805446802),(70,13490135175),(73,716156462586454049),(81,8265010643666361106462),(86,10604380303),(87,98968060395688),(88,1121499123834839191),(89,123707944271896),(90,63472184558449734371762190),(92,842272646657949843),(93,120960037904541),(94,100615448510528),(95,4169428075403597389838),(96,123708078547101),(97,1013428676434567313),(100,14765629554),(101,7121285471904203939954),(102,8265006138415385100321),(103,626472621581127163719884112029),(109,15100739608),(110,614076294640189571752417296415),(111,3813538712263556332951467646402699),(112,2454456317570733481672721473732630),(114,282270278373146871828672757766),(115,76169447804081804922970127),(116,36558070272440550529311621302948413592),(118,544750443698991235197847158899),(119,123705796829337),(126,842260551828660338),(127,1013428676367556761),(128,9335115470120399896733),(130,64383048328715367900954771),(133,1013430875927601309),(134,56826339632434347766923404),(135,16624574865262352122691598),(137,102816619053134),(139,138550948528144),(142,120960776159346),(143,136351723864161),(145,878307490923741217),(146,123155503128600),(151,139102516559986),(159,299616249703458676961934827545),(160,12483190886),(161,9334998362782501650465),(162,9187320822455069933703),(164,1139534415548588226),(165,116561924391106),(166,119311240405195),(167,119310703411353),(168,139103053611202),(170,8301904116411758010391),(171,8265019652512937033761),(173,299616552525263421529146122272),(174,114912723812467),(180,945868085222645907),(185,163425615864559321056148537350),(186,14496620658),(187,1008911879848075288),(188,7526992244335807979656),(196,842260551895662704),(197,837756952268292154),(203,869296444452053131),(204,138552156962931),(206,477901379087848868263737286671),(209,138550948626460),(210,76473708689102434762694771),(211,119309226369078),(212,2398324453952106733582),(213,67705601940171652054917151),(214,67705232996282978609143839),(215,15533275505033396830264),(216,9335047882586253582369),(217,8265118736654823309345),(218,139104932520117),(219,58034195383254618657792033),(220,8264830478787793731680),(221,7121289983750571204747),(222,112163474841735),(226,869298643206905995),(227,7453326878975945031826),(230,6288294709540321106910483858055195),(236,15168061554),(237,138555176861811),(239,139103053217825),(258,7084270387666558787648),(259,123709152288921),(260,6899906535768206827634),(264,1008893737839968352),(265,10201333784),(267,106113543676051),(268,1008911880117485601),(269,2914918868503589281814),(275,1135012671697158205),(276,123709622419650),(278,8264852999535111446558),(279,720663362023858204),(280,9334921798840191492241),(282,1945599024791339022),(285,9150593953747551846433),(288,12483190862),(290,105559626489920),(293,247723820377620494),(295,873790146729820294),(296,873792345753075846),(297,873796743799586950),(298,124804368777350),(299,1139531664957333619),(300,1008911880251736097),(301,873791246241448070),(302,873793445264703622),(303,873797843311214726),(306,123709890961602),(308,869297544232173725),(309,1013417131025612955),(310,107214464712872),(312,9150454358652851781776),(313,1008894288132710496),(316,138549069242398),(317,58337349314986192985776143),(319,12215189671),(320,106115422896285),(322,869297543829495962),(323,3813556026193075980536481566605326),(324,139104932790485),(325,8117513250619136376978),(326,139103321661585),(327,100617193595030),(328,16912375897),(329,1139535515060101308),(330,8265006138415116664865),(335,623959258529593246938378190865),(336,128102769434758),(338,115459392487574),(339,511845831598309714870363812961930837426223),(340,1342104577746755594),(341,9334894775043940892811),(343,9150296712868308394014),(345,36572404367797585294180384),(348,136902687924377),(349,1013393482733314071),(350,1342132616232787978),(351,139103322128538),(352,1745050),(354,107212987293711),(355,138550948839478),(356,124258908258418),(357,9335047883686570516513),(358,515044717463179285298995609736),(359,873798944634888330),(362,124257297678450),(363,138550948593688),(364,1728626),(370,100066161770511),(376,195614173281012359341489201174),(377,123616834470152191827386402),(382,105565532856492),(383,14027399282),(385,2028404386284037923462673126735878),(386,87421308977176),(388,2398346975798534291481),(390,87971601719435),(392,100617462112370),(394,102816485367922),(396,102816619585650),(397,8264852999535111446559),(398,102816350888050),(399,837769598330101906),(400,819754100241612915),(401,100615918420001),(402,1657439569421631592),(405,842274297670189170),(406,8301971691855974490269),(407,123709152518301),(408,139102315061402),(409,9150422813657874776121),(411,139103322177744),(413,12483190896),(414,67706930159792552986853409),(417,20106906193156853304402915175497547814),(420,124257364500594),(421,1139513521471742109),(422,16980385987),(424,1139534415548399776),(430,9150449851754554531870),(431,9150449853955188408377),(433,67705675727151245697269793),(443,9335174027360312295618),(445,16711950531),(448,58035339135439730027274273),(449,1116998272918880313),(450,36572035410387666330664985),(451,1121499123834855559),(452,139103321997472),(453,136351925076083),(454,299615645461932312132623532057),(457,1013416581336924317),(459,1139547607943094453),(460,12987503185538090393632),(462,136903761952962),(464,1139547609486606450),(465,56826413324833400894414988),(467,74960522106096258303393944),(468,9335174009767455031465),(478,121510599205058),(481,7121285483449277431961),(489,9335174009767455031477),(490,121509458231453),(495,9150296712870456139806),(505,76473708689112333052035187),(509,6789108968389117878408),(510,869298094189404320),(511,1121515617918664857),(512,918843188655153305),(513,123157785501792),(517,9334894774494520754291),(521,139104664068210),(522,134154512908402),(523,74961665822226726345179168),(524,139104933027954),(533,9298276030114096889970),(534,58639802162356030572650642),(535,65289410557456870878118033),(539,139104664330354),(540,10067533938),(545,119311106113690),(546,1810645),(548,139102516691098),(549,1139526168003281090),(552,299615645461932312131952443417),(553,1139526167869014170),(557,123708078497937),(558,1013428674152833169),(559,12987016787981905813536),(560,105563720744993),(561,1013426478418247825),(562,19647258394225192691089440),(563,1008911880117420065),(568,878288799226003489),(570,121510599155912),(574,181424519471114),(576,1013425378637856907),(578,711652313672458273),(581,14161174642),(582,13557252210),(583,68008977151764571309482017),(585,711624821519540239),(586,1121502422503882887),(587,842273747646120104),(589,279803768576604373966018437152),(600,1859699),(605,463043376060961994285355622414),(606,554644893711792767924701577248),(608,121510129402006),(609,7121280970497156571151),(611,9335065930523961999475),(612,23757471843),(614,117108257243250),(618,614066017663629945114561085470),(619,9298276030116244635762),(622,7084401006900703232029),(623,7969808679346279465096),(624,7859263322892843270280),(625,67705749572681483053834336),(626,6775141882200729405055887107940362),(628,10335993970),(632,98967590625448),(633,76473708544979550105477272),(634,5030592244435261996764069798985863),(637,123708481486962),(643,842273745968128114),(645,1139547610761887858),(656,9335065930524230434931),(657,842273746773524594),(658,100615649910898),(659,711654510548230177),(660,1139534413803233425),(661,13577312604387052888081),(667,9335169523761758765171),(673,139102986346675),(674,1139534415615697090),(681,123709890822338),(682,1013431426757443741),(686,1013431425616593053),(687,1121498023584948377),(689,14497136754),(690,36723858606824665919647665611294736520),(698,8302025741648572702865),(700,1013430875457790097),(701,118757323251847),(708,14295441555),(709,139101979762803),(710,9298023790046486437952),(713,1135009371282333711),(716,58035339139943329654644769),(717,1013424279059447968),(720,31435871654537908059422734),(721,13208332681418425950255),(724,810742502202212376),(725,98967926169768),(727,16644907176),(728,139103321940141),(735,9335156007464110366890),(737,869296444452053127),(740,9187433423991565901959),(741,139102986379445),(742,869298643206906003),(746,37222603098597377640277620367771664520),(748,842274297670336626),(749,12323397862743259406350),(750,8302012220951737114776),(751,13577312604388730609711),(754,864793393506418749),(755,931039112868091517959456620582),(758,1139516820207960209),(759,1135043461982658740),(760,1139547610090717298),(761,1139516821147435059),(762,124259378307186),(763,1017915782582124658),(765,869297544567799922),(766,13873054991865252077593),(767,824246703410528401),(768,463043376061025054576750100511),(769,15168086130),(770,6863013045421294633075),(771,60453449164196759454515347),(772,16376414322),(773,58337570698438026057629811),(774,1121502422638174368),(776,68008718901850589315121288),(778,76473745614115781385560217),(779,711654513233231905),(780,10335698967),(781,711647910324215838),(782,134705007009907),(784,102814740168816),(785,36574286124867380446691360),(787,56826413437437135541125235),(793,11437274089914821189654),(797,1139547057717354611),(802,842274297670066290),(803,846779546565165170),(804,842274297670320242),(805,1139547610761625714),(806,87971601817735),(807,279794095989347741577211330592),(808,138555109695602),(816,14351864145614343323654),(817,1008893738108371040),(818,1121511768487010418),(819,14647012050793696149510),(820,14315123789751604543522),(821,2312442300355490579888528234397714),(822,14942159955973048975366),(823,15089733908562725388294),(824,15089887040847405711394),(825,3449143),(826,279807093454649707523289243680),(828,7464540800160039567491540285898769),(829,750248187656341085507639566350),(830,8338874179505261527154),(831,2398328957002448101393),(833,8782530966338704681682979587874833),(834,3547409),(835,3449113),(836,3547417),(837,1292558934397468686),(838,123615100178952994481725446),(839,129755929460851),(840,14497013907),(843,1139547609687883890),(844,3547423),(846,14647165183078376472610),(847,9187491977381509513361),(848,217711624732730),(849,219910647988282),(851,1117027409843110003),(852,1139547058120007795),(855,10551974489564368805902),(857,3481903),(859,34155991687194967395319822),(861,8265118726203019632697),(862,224308694499386),(864,2548015),(865,58034195383254618657267743),(867,3547447),(868,16912957555),(869,13872496542762075086873),(877,3547457),(878,123708548317298),(879,100060793004071),(880,14647165200672710262850),(881,87421241876594),(882,15052993570294320398402),(883,3252579),(884,102265185525790),(887,76473561164703736450670763),(889,3481935),(893,3285347),(895,1008911879848984609),(897,896319142465953906),(900,14765670605),(901,74959009063197465706356768),(904,711649014735487006),(905,80273610948710),(906,837768498281513075),(908,3383655),(909,299615645461855750389538013198),(912,11142297321521979711530),(913,29319845686869884500394006),(917,48362899551842422576168988),(918,80273610948720),(919,1008893184392421391),(921,1008893188419747873),(923,702641815480746012),(925,1896081971361808440),(926,1116972981198831736),(928,130568453148416927244681254),(929,9335169510015715664027),(932,3579064710499651502097),(934,139104932765884),(935,86868935172111),(936,71946493708433412669367604883407241247),(937,3383631),(938,14765604978),(939,846779546564911218),(941,139103389196475),(942,76473708738656327737770163),(948,851280397144834163),(950,4543737650481146651058823999266847),(953,1042382087290659613793833115686),(954,107214867447922),(956,118757927313522),(958,842273747041992818),(960,6936818044912748806259),(972,123709890707571),(976,11806208973589243494429),(988,6899902026121064046707),(991,842273745968218226),(993,1769667),(1002,9298276030116109803634),(1005,6936818045460558168178),(1008,1139516820946133137),(1011,819735405792378934),(1013,837749804301860922),(1015,864771402066083904),(1017,12282151059),(1018,6899902032168378056819),(1021,80273610948686),(1022,1008886590141939808),(1023,136899466420338),(1026,24181431311140196295327758),(1028,23879015370781403396653070),(1029,102816619323506),(1031,106114483200145),(1033,1135006073687965820),(1035,299615645461932311582196629529),(1038,1139531664957284466),(1039,2398324453952576544793),(1040,614085060385566118166249226354),(1042,1139531664151781490),(1044,102816619257970),(1045,102266796138550),(1046,1116998272918601785),(1047,65289853522512868277403784),(1058,9060630617),(1067,14497235153),(1070,10537230450),(1089,34156139256653302219358225),(1095,13087752307),(1106,123705326887026),(1112,14496743538),(1118,950359589014364275),(1119,9597673586),(1120,1499283),(1134,1008885488952279089),(1136,15637995654),(1138,1008911880251703329),(1141,34154552733070276633559054),(1142,11142342353119804121105),(1143,3383583),(1145,19647258430245742634549270),(1147,1139516821147631786),(1148,1117015860474355808),(1149,1117015863091576921),(1152,19647110820264355939172366),(1154,3449209),(1155,1445722007819452472),(1158,9150593986187708997784),(1160,3383599),(1162,136905573703833),(1164,111227005224248702539268126),(1169,1139544861982597307),(1171,14765482131),(1174,7084369466306188484638),(1177,34156139369243293977493518),(1178,11806425149669892284448),(1179,14206428078128464511811598),(1182,1008911880251637793),(1183,111225640025567413313937456),(1186,100615985512590),(1189,14027399318),(1190,14508844018487257410519054),(1193,995401079087431744),(1202,1139513522008596634),(1203,87971601793177),(1204,87971601784974),(1208,6973580914923319853086),(1209,3514721),(1214,864777993162448926),(1215,1134987379708313724),(1216,9298010295745849467036),(1217,869295894494969993),(1221,15033565265),(1222,106113543651481),(1224,15101214925),(1225,1802435),(1226,3383607),(1229,19647073926779507122053142),(1230,195611453197918226425913270294),(1232,2547999),(1233,1121499123834757255),(1234,3547439),(1236,3514655),(1240,7121280982050149761170),(1246,1139516821147631770),(1249,107214598815896),(1250,102815008735374),(1251,14496743571),(1252,824241204979908742),(1253,1597590),(1255,19647258394225192422604814),(1257,29319698112943136232964110),(1265,79171682705455),(1267,873801694353555615),(1269,7379494858986439647366),(1270,13208413754460270542886),(1271,19647110820264355939139598),(1272,1135012667535532079),(1273,116560246309013),(1276,14508844000472858901004302),(1277,100616656593031),(1278,67706967156870089911959585),(1281,3481969),(1282,702645114417717281),(1283,5111781296717240300404234865836184),(1285,87421711753366),(1288,14497112214),(1290,65289669010057027776749704),(1291,116561924391024),(1292,105558351159343),(1293,102816753819802),(1296,100615448510576),(1298,55616823422433217888854151),(1299,19647258394225192691040270),(1300,1116976274834137143),(1302,120960373448863),(1304,87971601719431),(1306,91280983642259673844105254),(1307,13557522579),(1309,19647258430258388293386262),(1311,8265010643666294120544),(1312,120960373448851),(1316,139102985756733),(1318,1597594),(1319,1013416029702013078),(1320,9297875170711779197052),(1322,9664208945),(1324,1116998270905163831),(1326,3449191),(1328,106113543676046),(1329,14094229639),(1331,14094508182),(1332,123709353934998),(1334,111613719044246),(1337,7084297404314104045593),(1341,1116998273120706712),(1343,864778550032515136),(1348,14094393483),(1349,100617260548230),(1350,106115020226720),(1352,16912957542),(1354,123708816728209),(1357,720663361889640587),(1363,869297544030929050),(1367,1121530462131003561),(1370,34156139369260889183739936),(1372,16980222106),(1373,299615645461891771489036132384),(1376,136905573990569),(1377,869295894763405457),(1378,14160887867),(1380,14094540954),(1381,6973675491067398676618),(1383,1013430876196315281),(1386,11806479192865420607517),(1387,1950076232918024206),(1388,864778000343957537),(1392,279803768576604364068803043350),(1393,29319698112917294823981070),(1396,14765252747),(1400,29319698112943136233275424),(1402,29319698112917294823981078),(1406,869295894494970001),(1408,130304007536784),(1409,500916249596007452038377671161135122415682),(1411,869297544769020057),(1412,14094090383),(1413,55616491349509745386070151),(1414,9335119975917305544858),(1415,4612122915974116999197),(1416,14497235079),(1419,15638134994),(1420,109413756493959),(1421,1121523865061089449),(1422,111225344855148633803726895),(1429,1013430876934512799),(1433,810742502202245148),(1436,4543636128515415833226467571130390),(1437,1121523865061171353),(1442,115462278439051),(1444,869297544366366874),(1447,279805883864684250897179738129),(1448,57128054056024804384047118),(1450,11806479192865622065184),(1451,96718234826095207838384153),(1452,34155991763778151293124625),(1454,1139540462862344349),(1459,139102986395821),(1460,534854175943384603354314457224),(1461,7969714102104837218440),(1464,123705729687694),(1465,1139547609687875765),(1466,4464548965583463874585),(1467,1121502421362925721),(1472,1116998272919207993),(1475,14094033031),(1476,475423987039837875248516300822),(1477,118761349963929),(1479,70427898814747242860322966),(1485,819754099772031030),(1487,14496686215),(1488,14496743495),(1491,7564079388915934544008),(1496,58035191574999589977251984),(1498,1008893188151312417),(1499,14765482123),(1500,15938495843622852100113),(1501,1139516821147566234),(1502,139100771729565),(1506,14093443095),(1507,96718677764131256539545629),(1508,11142342363015744405542),(1510,118760746180743),(1516,10551785325185745502233),(1519,869298093518168209),(1526,34155991763778153507848224),(1527,87421510336647),(1531,102815008792729),(1532,1116992773347090489),(1533,100616052662419),(1536,9298167906338033598497),(1537,279798327561762288056119066655),(1539,115462278439071),(1540,102816485294234),(1541,869291496448450713),(1542,139100771664029),(1543,1121502422235340957),(1545,5301854223),(1549,869287647553724561),(1550,1139516820744831129),(1552,873796744672108682),(1563,6899906535768877908119),(1564,873796744135131270),(1566,10738720915),(1568,14094090374),(1569,878307482668359705),(1572,71946493676246668789299004826024402958),(1574,67707852650140067815456912),(1576,138554371711148),(1578,102815075917971),(1579,5866749245605387747352),(1582,837748699420827695),(1585,15638012054),(1586,864778000343892001),(1587,1013428676904624273),(1590,102264782872600),(1594,279803768724178321057532600345),(1595,1008906378531954727),(1596,87421510402063),(1597,86871082655759),(1598,13577312602188029493265),(1601,15101173914),(1603,837756402579406875),(1604,12987070831177165439005),(1606,12322934001327489499150),(1608,100614307520609),(1609,864777994169081871),(1612,837768498281513018),(1613,102816283967647),(1615,810742502202261534),(1617,864790096045736000),(1618,16913031354),(1619,7748465777505060724878),(1621,87421443252359),(1622,1589895470011703334),(1624,65289410570967669760229511),(1625,86867928817694),(1627,9664471121),(1628,8264857502583775559738),(1629,87971601817747),(1632,824246152782233734),(1635,103366643761311),(1636,109412078534791),(1643,869297544769216672),(1644,55617118610871343442477204),(1646,1121502421430042769),(1648,7969939295830436675730),(1653,1013431425616298014),(1654,13577348635934797389872),(1655,111225640025577860217970735),(1657,1139516821147680944),(1660,1139547610761617589),(1661,279803768244540444497489870862),(1662,120960373448861),(1665,138549068783646),(1666,138550948642846),(1673,14295900304),(1676,941344690761965702),(1677,873804443132616861),(1678,7121294485151041167390),(1680,9187347845151808798750),(1683,995407130697097386),(1685,896308694488260742),(1688,100062068351030),(1693,819741997224288271),(1694,837756402579759239),(1696,86441110935733452277014553),(1697,299616551934913580619228512281),(1699,100063074705447),(1704,58336611359628461123166238),(1706,120959836577951),(1708,34155991682700714220716049),(1709,115459459637401),(1710,1139516820946149533),(1711,1013430876934512797),(1712,58337459954917691727519774),(1714,9334921798841533825192),(1717,13087727775),(1719,6715326496793754263686),(1721,58033752472213224987942950),(1723,139104060448956),(1725,195611453197918226425913270297),(1727,124806650757288),(1731,13872496542763753201720),(1733,120959836577949),(1739,101167352037511),(1743,1008892085954682913),(1748,1072103831903888079218748375054),(1750,13208413754460270772262),(1752,1008905284121591904),(1753,702645114417979425),(1754,5608057922228349820951),(1756,255039526444008785631066185753),(1757,299605367821352953635194265625),(1759,1139516820946329760),(1762,1116992771199459367),(1766,279803768724178316658479456278),(1771,11806425149670160719904),(1775,23878056036510077672480790),(1776,554658800196141051985079140488),(1780,105562780344367),(1782,34154552728566677006180377),(1783,869298093786661009),(1785,1013416029702013070),(1794,13577312602188029632529),(1795,106115020071065),(1798,117570471175457090184601610),(1801,57124143269711187126960142),(1804,299615645461932311582263738393),(1810,14508844018487257410486286),(1815,11806461178467179749408),(1816,9150404801458388541468),(1817,51683312953622706023219214),(1823,10551893420373096783894),(1824,31131869222130632009891854),(1825,1139547609419391129),(1826,107214867251356),(1830,279807093454708262015361998880),(1833,279803768724178326555694850080),(1834,123314123386407213708361757),(1835,299601136580997818180438376462),(1838,1072111387911702669827462397966),(1840,846779545893945483),(1844,102814740168782),(1847,16912957552),(1848,123314123386405014953541657),(1851,8264983604474263158880),(1852,62870046285209169762017416),(1853,12987016787981637378080),(1855,66800826302568819349110920),(1860,1116992768381034553),(1864,139104060145821),(1865,98967590600816),(1869,105565599457344),(1875,15637741718),(1876,869297544030838929),(1878,869298093987930257),(1879,138555109621880),(1880,1135009372759752872),(1882,12148154512),(1883,837756396002205711),(1885,8377647825138995449960361045000223),(1886,16912957518),(1887,138553499009120),(1891,711647912471937057),(1892,106114214731921),(1893,711654513232969761),(1896,869297544030847121),(1897,864774698855833633),(1900,9297870667660967288857),(1902,711654513232846881),(1905,9150422813660022513722),(1912,54408008319310178454085665),(1913,1139516820207952017),(1920,1121502421430018193),(1921,7158178974346951868550),(1922,12987624804168506245152),(1923,16912375920),(1925,138551350526011),(1926,138551351525440),(1928,138555109081203),(1931,869295894763380881),(1934,14161494128),(1935,1139540460647653546),(1939,1072087206259336866963938205728),(1942,279794096099992167325771186190),(1943,34155069282443334821085215),(1948,9150593983438795243670),(1949,139101778436253)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2575936 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x297448285e71e0d 0x3c4431a8291119a 0x23320eec6b103b6 0x21240ee826784ee) (w 0x77631a8023003e 0x8c00f82671091 0x28c43ef429b8c6a 0x26405280e70eee)) (q (w 0x77414d82df1152 0x28dc12880230546 0x1b2415886351132 0x17a472b40e7804a) (w 0x22d40f480910c46 0x320c0f081e70a82 0xa440c88d55026e 0x28dc12880230546))) (q (q (w 0x9436482b11132 0x39c43b83710332 0x3c4431a801f1092 0x17a439d419983b6) (w 0xdc416f8e570d62 0x2940cc87de83bb 0x7c424829103ba 0x3c4401280230546)) (q (w 0x18d4073887703b6 0x6660c88bee81cf 0x4dc0edc0a903cd 0x39a148c19103bb) (w 0x7c424802304ce 0x7e31a88a90c6a 0x7e00f85c10049 0x100c06680011269)))) (q (q (q (w 0x2154002838b0c6a 0x1f474d86390f4e 0x1d8465582230666 0x130c19d80991d36) (w 0x12400280230482 0x18e44e28c790316 0x1302012c09103ca 0x3adc01140998a5e)) (q (w 0x94133c63901cf 0x115405287108537 0xe741bb84ff00f6 0x249c78f86550d4e) (w 0x8c2e085b504ae 0xa6c012801f0132 0x359215ac47f0862 0x35411f82fb04f6))) (q (q (w 0x23c0488c7b059a 0xb4624986de84f7 0xbb638580a509a9 0x6f4486823f0599) (w 0x52c265844a859b 0xe7431d827a866b 0x115402284770452 0x344a58c63011a)) (q (w 0x342c5833518f6 0xad479d8023004a 0x1fea19ac01f0536 0x8c19a8711014a) (w 0x9414d82b5146e 0xbb405283de8537 0x9443fa42b58e16 0x4fa176c191149a))))) (q (q (q (q (w 0x1504201813f8a1a 0xafc41587c718da 0x4cc09881210a76 0xe2c3f584d301e2) (w 0xcd600f8639000a 0x28dc1a0c5c10799 0xb143fd8e691872 0xd021adc1cb014a)) (q (w 0xd060c98a3701e6 0xd043888cc105d9 0xa6c19a802306b6 0xcd62f98a3485db) (w 0x1f643eb827706ae 0x1b7c19a81cc86b7 0xd6c05287231146 0x15cc38689a50d8e))) (q (q (w 0xb2c397827b095a 0x3cec29e85410a9e 0x1fd415182ad0b82 0x4ac01580090222) (w 0x4ec09b80231a76 0x7c2c5829b05da 0x9ec1de8ce0839b 0x196c19ac54f0a62)) (q (w 0x2415685b7077e 0xac09b813b001a 0xa6c17680230256 0x7340c3801f0b16) (w 0xcd60c3833486b7 0x11ac17e86310569 0x8fc26280d108da 0x31ec048872f04f6)))) (q (q (q (w 0x9ee56c8c93011e 0x13e42be84cb08c5 0xcd412b827b0292 0x7340c3835b0816) (w 0x34004801f0b16 0x31ec095802b0276 0xbb401c81370046 0x150c19040398536)) (q (w 0x173c23f868e839b 0x9ee231857c84af 0x1a34337830b0709 0x395409f42b580fa) (w 0x52413d413f80fa 0xad409f88530a9e 0x2740a5876108b2 0x1e9c2248ab9012e))) (q (q (w 0x20ac3e38c6d0482 0x1fa442a80491a7a 0x4ac01c80050716 0x3400d813b026e) (w 0x7c31c829b05da 0x100c77180e08037 0x1e640ef882b06ea 0x25140888c6d0a82)) (q (w 0x63c012812715d2 0x18e4002838b04ce 0x9600d8091003e 0x2edc01ccb0d0d1d) (w 0x120c01282b1032a 0x310200dc01f0036 0x9607988bd0012 0x1fec05a84b5142d)))))) (q (q (q (q (q (w 0x10cc21f843d0f9a 0x1a3a048c00d0876 0x17441678b1914da 0x3860ca801f0816) (w 0x38209fc08d0295 0x133c08240e1855a 0x85465d85fe820b 0x1d8c0f987c8842b)) (q (w 0x1e2a133c4850f0e 0x55a13dc7cd1886 0x2b3c1144157802e 0x22d403587768537) (w 0x1f7c76c81f703e6 0x16f42fb42b59132 0x1b742a98755145a 0xb640f48899187a))) (q (q (w 0x29c4bf42cf856a 0x21dc5308217117e 0x83410787bd0eee 0xad416788b50406) (w 0x8a2053c34f003e 0x85e16c811d1322 0x143440b8b591029 0xe1c0a242cf8b4e)) (q (w 0xbb62dd8536828b 0x271a185c3ed0791 0x73a19ac1210a3e 0x1a3a1adc3531342) (w 0x2d9c15685d10a66 0xdde4d183870016 0x30da1c3c5bb0ddd 0xe3e19d81950562)))) (q (q (q (w 0x2174145854f115d 0x147378f1d023e 0x288409d838f1052 0x23ca099c1390266) (w 0x21741bf85e5190e 0x1f640fa800511a2 0x5ac479438f90e2 0x192428383cf06d2)) (q (w 0x2884088838f0eae 0x21c409c87d903ea 0x7d6096879700a2 0x120c5db82b10071) (w 0xe6783833b032a 0x288401c813303e9 0x2a2c16c8a628267 0x7d609983190a46))) (q (q (w 0x1bf453d84dd0a91 0xf3c370836516ea 0x2bc432e84b3095e 0x1e5c76985b90622) (w 0x13642fa84eb025e 0x11e423f814b029e 0x112c226803b115e 0x3104281815109f6)) (q (w 0x18dc4588a670a02 0x216c7378f1d11a2 0x223445c81f5000a 0x4cc451805110e2) (w 0xc8c404412f80fa 0x1f6467e816b08f2 0x544229844b089a 0x2c245338501138a))))) (q (q (q (q (w 0x17520fac8a3111a 0x32dc04783118522 0xbf410789d3181a 0x11cc3cb88af070e) (w 0x14543538a7b0a06 0x17244a58bcd011a 0x21c423c847f0296 0x3c1c09988a300a2)) (q (w 0xe44468f030036 0xc8e097833b061e 0x14f456583770e85 0x3c0c1918f3b1aaa) (w 0x7d42658039111a 0x4cc783833b0036 0xc4452a41f5825e 0x1c3417e808f1cba))) (q (q (w 0x146c782847314f6 0x367c4a58bcd011a 0x156c0a88557115e 0x21c444685410a9e) (w 0x7d417ec02300a2 0x6c783813306ca 0xcec01c888d1e06 0x38418541f5825e)) (q (w 0x9f41ac80af085a 0xc5c781830f03ea 0xcec01c8f07111a 0x172416640e1825e) (w 0xb7c3b882a304ae 0x1f64293867b0cfe 0x132c27f89c50292 0x298c01d803305fa)))) (q (q (q (w 0x144438888d005a 0x2ef401180390036 0xda41b3826f1e0e 0x4bc19d80e106c2) (w 0x2304127402d8266 0xe40708367005a 0xb64468133025e 0x249c55c83410131)) (q (w 0x2a243968193146e 0x194c34740399e0e 0x6545db84830796 0xe4269872d0562) (w 0xb6454440399e0e 0xf347658e328077 0x1d3c17888711692 0x1f643cb80231a8e))) (q (q (w 0x44409880f10242 0xec39688a30872 0xe601688430072 0x58a01dc11505e1) (w 0x14641158b6b053a 0x64c19d40998206 0x3c6078843881c3 0x116c3b840e181c2)) (q (w 0x3b2c0f881ed115e 0x1492097c7b70fb2 0x7dc311413381c2 0x99446888af06ea) (w 0x7b62a085030a36 0x22ba0fac21b0fb1 0x1f6409781f70aa2 0x228c22681f50457))))))) (q (q (q (q (q (q (w 0x13bc0a581ed09f2 0x1f643cb84150bf2 0x444098812101e6 0x11e4564801709d2) (w 0x122c070853b0a7e 0x3ce19d81331086 0x30e456484c10a75 0x384004800f002e)) (q (w 0xcbc45740e181f6 0x3ee3ec812f03fa 0xe607080090071 0x3ca070c1210981) (w 0x15842c040398072 0x48427e40f38b36 0x7d603e86668267 0x19ba127c07d0cd9))) (q (q (w 0x1f458142cd80fa 0xbf603e86e085e3 0x1982185c07d0dc9 0x1f4706430f80fa) (w 0xc0e03e83028623 0x5ca18bc07d1ca9 0x1f4072417380fa 0xc8e03e8c4881cb)) (q (w 0x3aea1a0c07d1ce1 0x1f400e435980fa 0xd9603e8750803b 0x21bbc07d0d05) (w 0x8243be400180fa 0x82601c872c80fb 0x82431080770799 0x11146f9856a870f)))) (q (q (q (w 0x14ec5648bbb00e2 0x1cb416c8077168a 0x223401c8d1b0312 0x53c07f8e928313) (w 0x2eec55384450ad6 0x1dc29d8ac9027a 0xc7400382d90c42 0x6241c38209062a)) (q (w 0x13a207fc051111a 0x3fe07f81898c42 0x1d54104c4991cfd 0x1d243b88233174e) (w 0x2234452814f115e 0x228c0ba8503117e 0xc5616c8501005e 0xe8432c84371e71))) (q (q (w 0x15c4469854107ca 0xb64446856d1912 0xc7607f81750a06 0x1c0418e84fb115d) (w 0xc543cb8bd911de 0x144421888d14ce 0x13ea18ac0ff05b2 0x5d4446831d8a2a)) (q (w 0x17f4468438781fe 0x15041f283a10cb2 0x22bc644857111a6 0x23bc4828701070e) (w 0x4ac0e787970d26 0x4bc28183150222 0x210c44687b702ea 0x72c0b580ff00a2))))) (q (q (q (q (w 0x6443ec412f830e 0x4dc527412f825e 0x1b1c1808352862b 0x15c42fc870d082a) (w 0x2344115837503da 0x2143cb87d9115e 0x4dc2a0847504ca 0x2b2428181110256)) (q (w 0x5d429f84e90a76 0x3fc004812f05b2 0x3fe44680511086 0x74357805d039d) (w 0x1c3436d86990d12 0x210c3cb85711452 0x4ec0958541010a 0x13a429d8ac90222))) (q (q (w 0xb6444688071172 0x72c0ba85030072 0x6842b8401d83fa 0x23bc3438701028e) (w 0x4541848bd90d26 0xd9a042c1fd06de 0x112a097c3190276 0x2c3c469814788fe)) (q (w 0x2343ff814f0706 0x61c3db80850f2e 0x21c4446801d02d6 0x5d428188af01fe) (w 0xb64531812f1086 0x740cc87d8803b 0xdbc51d401d917e 0x1e5c7698301079e)))) (q (q (q (w 0x21c40938c9b198e 0x62408888af01fe 0x1cb403b877d1086 0x21600e86210072) (w 0x13e4097c44d0435 0x1f6407d813d029e 0x11e43be88a3010a 0x14fc564811100ee)) (q (w 0x7431081890e5a 0xb6407f8871111a 0x86c451401d8072 0x11e413284f9089a) (w 0x7bc446853f0a76 0xb6400e832f0f6e 0x5d203bc0ff10e2 0x223403b8621063a))) (q (q (w 0x1cb203bc111003a 0x1dc3ec81371512 0x22c203bc03905b2 0x7403b8085863a) (w 0x72c18d401d911a 0x1e007800680ef 0x26c203bc0770459 0x16641c040fb80a2)) (q (w 0x62602883a681ff 0x6920ccc0510c15 0x9940a441a1869a 0x6960288a068293) (w 0x1e7a06fc00f01bd 0x7b63e487df178e 0x1f643ac86790fad 0x34140fd8ebe8437)))))) (q (q (q (q (q (w 0xb6429d422b822e 0xc261a482d4845b 0x25fc28c81811801 0x1e740368b8709fa) (w 0x13a40368a51056a 0x2e9a18dc8bf05b2 0x1d544bf831d8082 0x7ec1ea81810eee)) (q (w 0x53c28c88b51802 0xc6c27488b114ce 0x1f7c0f4889905b2 0xc6e00f82b50f3a) (w 0xc6432287db06c1 0xcbe18786688633 0xd4e3b881fb0fb1 0x7f642581fd0f8d))) (q (q (w 0x2941b0c4b50169 0x1f0c28c813c86cf 0xf04526413d9396 0x94421982550592) (w 0x153c04887fc8703 0x61c44c82c50596 0x18d46038a4d1326 0x94401184310866)) (q (w 0xd3443f40918702 0x18dc44c85f1023e 0x1fac21982550eea 0x2461288091111e) (w 0x3912135c26b1499 0x1e121c0c9930ab6 0xe1e42f8ee31a86 0x6e21c7c1111c25)))) (q (q (q (w 0x10426f41b98242 0x61c07643a78256 0xad44b881df0092 0x7dc20381e90c6a) (w 0x13ca076c0511dba 0x3b740f4855b104a 0x61c06542b581da 0x15b45da82b51a0a)) (q (w 0x32e0fb80ed1dba 0x14fc16a807104a9 0x5f4530864d1a36 0x3b661e82d900a2) (w 0x3b46d98a310e55 0x80c0f48c3d0ca2 0x8bc6d942b58196 0x32c10181e9045f))) (q (q (w 0x12c3ba80ec8773 0x1440f482b50772 0x172c279404b8196 0xad60f481df1aba) (w 0x8bc02580cb003e 0x12e10181e90196 0x32e5da880f1a41 0x3b740658f011ac1)) (q (w 0xeac00240cb976a 0x3aa43068ef0845f 0xee60f48cdd0f4e 0x13c464c817b0509) (w 0x80c1dc8c0f101e 0x80e0f4804b19ba 0x80a1dcc3ab0091 0x12101c04b045e))))) (q (q (q (q (w 0x32ec07683210502 0x80c6d98767181e 0x12c106805103d2 0x7a40fb804b0196) (w 0xce420a404b8ada 0x12c09240cb868a 0x32ec271404b8ada 0x19c08680de81db)) (q (w 0x35740f081e30422 0x7a40be8ebf07f2 0x84403782850096 0x7a40be81e103c6) (w 0x2a6c3fe40678096 0x28c41d58c551972 0x7fc139876a81bf 0x84c0f480670f62))) (q (q (w 0x18e416a40678096 0x30f40c58255021b 0x7a4518805103d2 0x95408687ea824b) (w 0x1440928a4f0262 0x4360f48a3100ce 0x293c092ca4d1841 0x7de04881911936)) (q (w 0x7a40868a3118aa 0x4360f4830d00ce 0x1602101c5511abd 0x1d52106c59b0a9a) (w 0x5340d18211898e 0x83468982290aee 0x9c0d881a2845f 0x7a4106822f1656)))) (q (q (q (w 0x1dda106c10d00ce 0x160c01381b10c6a 0x2602117c1e91656 0x69613881a51d6a) (w 0x1514079814d0421 0x143c28b8229034a 0x7a410681ff045e 0x12c109810d00ce)) (q (w 0x1d9c0ff87ac81e7 0x434025821301e6 0xad431a889881e7 0x10cc3e185170cfa) (w 0x7a465d8051086a 0x1774101410d80ce 0x3ce03380f3021a 0x4363bb81ff0f79))) (q (q (w 0x6960c8831503ed 0x1bc03881990919 0x31540c881e3034a 0x19e0f4806701e6) (w 0x1d9a079c6350219 0xb52086c7cd03e6 0xfe42ad87550526 0x1441d583b91d7e)) (q (w 0x66413488528333 0x4f20d2c04b03d2 0x694035800d002e 0x1aa09ec06700a2) (w 0x6fa0d2c0511386 0x6ee1f8807f0376 0x39dc0dd80b90ff9 0x2e617c82fb1b62)))))))) (q (q (q (q (q (q (q (w 0x61c31387e1003d 0xd520f9c00900a2 0x22b463b87210d82 0x2e40f985fb0546) (w 0x14430688b306ea 0xfc43e8811505c2 0x84c01181a51b62 0x214a05cc2f905f6)) (q (w 0x4f40d280b90332 0x12c028807903d2 0x33ac56740b980ce 0x4f63e685150452) (w 0x4f42bf8c6719d5 0x66628a8c66827b 0x1eb42a9829b0afd 0x6640f4813d03d6))) (q (q (w 0x12c10980b900ee 0x154430b407780ce 0x2e60338077176a 0x14406785211039) (w 0x7c27d40cf8a2e 0x33c00f8754827b 0x15fc2c082290922 0x185c5da810d0172)) (q (w 0x12c109806700ee 0x9c2bf404b83d2 0x7a033c5190b06 0x3bc23880670a9e) (w 0x7a402585190afe 0x7a4025851908ba 0x3c5c703826c80ef 0x2bf44e587c302a6)))) (q (q (q (w 0x2e64e587c302a6 0x33e095800704b5 0x4360f48c1b0095 0x54e1f883f51025) (w 0x54c6bf863505a9 0x1441fc83f107ea 0x9a40258ead021a 0x2bc1e2415383d2)) (q (w 0x2c2a0d2c2f90b56 0x60c0dd41eb8256 0xe5408381eb04be 0x4340f480b9034a) (w 0x696025815305f2 0x5fc00a83130785 0xbe4086804b034a 0x13c30341a582a6))) (q (q (w 0x6fa0ddc10707f6 0x6ec12f807f030a 0x6161ca810703d6 0x1440ddc04905a9) (w 0x2e40d281851afe 0xbe408681e90096 0xfc475840b982a6 0xbe405c83e307f2)) (q (w 0x36c205cc10d02a6 0x4365998c9f03e2 0x54e5b4882f09f9 0x7a45ef8def0219) (w 0x61605c80770096 0x4342f68ed11a09 0x1dc02581e90736 0x7a456141a58172))))) (q (q (q (q (w 0x2bf464f41eb834a 0x6960d281eb03d2 0x7ae03b8a3f0309 0x7ac086cec90219) (w 0x7ae05c80770096 0x4340f883f70345 0x1dc05c804b03d6 0x4320d2c1a5030a)) (q (w 0x2e402581a507c2 0x3412086c18500ee 0x36fc0d18ebf03e2 0xe5403b80b903d2) (w 0xe5466b804b021a 0x2e602581e9021a 0x436025807713fa 0x4c00b81ad0f99))) (q (q (w 0x11c0054185801a 0xd8a023c12b0b86 0x1ccc0258121000e 0x34720d2c0770172) (w 0x1ccc1fa839b0eda 0x53c2bd8160835b 0x7ae09580470116 0xe6c0af82990835)) (q (w 0x5e4695816883e3 0x3e40f880150116 0x1a40f581a506c6 0x12c0f481c30392) (w 0x1dc05c81850e66 0xe6c4c14069821a 0x2e439980690b9a 0x22e0f4804b00ee)))) (q (q (q (w 0xd8c0e281971305 0x1a41fa80470116 0x43403b80b90e66 0x57a045c1e90096) (w 0x11c0d2808b035a 0x12c0f4806907ea 0x43403b80b90e66 0x14740958cb0808f)) (q (w 0x58423484fe80d3 0xf5428e8069034a 0x614399804b03d2 0x11e02380770172) (w 0x46005801106c5 0x22d43bb81fb0fbd 0xe7c0678b8e80d3 0xa82045c51f1676))) (q (q (w 0x33e0b384ff005e 0x4406780070105 0x147c1cf8b3b0116 0x40c086818503d2) (w 0x2e4399804b008e 0x4ac0d2400780ee 0x18f411540118096 0x1dc05c8733160e)) (q (w 0x7ec10d40838096 0xf54064408b8ede 0x1ccc0a5863d003e 0xa9c04540c9830a) (w 0x1d4c4828a5d0e4e 0x31ec76384a90de2 0x113406484591316 0x1c11d810909fe)))))) (q (q (q (q (q (w 0xd4c0ac83690022 0x12c02380830046 0x22e03b80b90e66 0x22b447c8c770b41) (w 0x1c01188dd012a 0x22bc3b587d100a2 0x2e404584ff089a 0x11c041815900ee)) (q (w 0x1402003c0110096 0x11e226801185b2 0x10841cd8b011d21 0x1ccc1fc81e9083e) (w 0x1dc05c800700d2 0x22fc05540078096 0x26340f4896900da 0x3362034c0070096))) (q (q (w 0x3ac00a8c0b0736 0x2c6ae8a2480ef 0x25a403680ab0b86 0x2c0432f4083931a) (w 0xfdc5bb84210d4e 0x22e093808304c2 0x14c40d885690981 0x3074093898d0116)) (q (w 0x1a40f4804b000e 0xc7c31c81d880d3 0x3bcc03b82550fd6 0x30740348a310462) (w 0x25a4036812700a2 0x12c003898d03d2 0x95412981d880d3 0x1de03680770117)))) (q (q (q (w 0x25612a82530855 0x25a205cc8bf12d1 0x49c4e5898d00ee 0x7a402580070172) (w 0x147c2f7841480ef 0x97424580f70ef2 0x25a403680b900ee 0x272c034898d03d2)) (q (w 0x1b60258007024e 0x57c28e809313d5 0x2a3420f834702c6 0x1c09381e912d2) (w 0x1b4025839504c6 0x282a003c069003e 0x1c0548467026e 0x78401486110097))) (q (q (w 0x12a034c1e9026e 0x7a403484df0a32 0x342025c029026e 0x792034c0d7093a) (w 0x12e09b81e90096 0x7a400f81df06a1 0x2a400386ff001a 0x4dc0f481e50096)) (q (w 0x1de0f48a3080db 0x1b403b80850dfd 0x3400381370096 0x8a454a82668097) (w 0x11840ba800d0a32 0x53a036c04b000e 0x1b4472893d063a 0x3400381e90eaa))))) (q (q (q (q (w 0x1b645f81750096 0x1b42aa81b307a9 0x34003846102ea 0x2341ea406d8096) (w 0x3400388e504b2 0x9942c140778096 0x1de00681e900ee 0x24e03b81e90b01)) (q (w 0x1c02580bb04b1 0x1b4006814f0092 0x24c472825900ee 0x2852036c0070096) (w 0x21c0a5800b08aa 0x34a03bc00d0112 0x59c0848077173e 0x10403683a702c2))) (q (q (w 0x239412c893d0256 0x12c00381e90126 0x1de0fe885280db 0x24e56c806b04cd) (w 0x319428c855d0afd 0x1c0f48267127a 0x1b4237804b001a 0x239453484628153)) (q (w 0xbc01580a90082 0x1b4025800d000e 0x3400380928057 0x7a4077802f8096) (w 0xbc095851902a6 0xbe015800903d2 0xa5c2d5815d02e9 0x52c03483a702ce)))) (q (q (q (w 0x5840848b9f011a 0x964472802b0256 0x1c49e806d001a 0xae025802f03d2) (w 0xef4289814d1b15 0xac12c806d001a 0x1c025802f11ca 0x1a4024875480d3)) (q (w 0xac1de8513029a 0x1b401788e504b2 0xae003800d0096 0x134c0c081430635) (w 0x964472800f0242 0x17742bf400f800e 0xbe2a885390862 0x152c013846301e5))) (q (q (w 0x36c0f4857f0b06 0x1fba025c0070246 0x9942ba8481140a 0xac025850f0452) (w 0xbc09182bf187a 0x1c0f481e1024e 0x80410380b2805f 0x63c0be8a7f0e6e)) (q (w 0x30f40158007005e 0x18e40c5402f83d2 0x12e01782d90056 0x1cdc100830503c1) (w 0x1a60f48c3d0056 0x1a44b3830d1409 0xc343b1406983d2 0x1fbc4b380db03fe))))))) (q (q (q (q (q (q (w 0xac00380690f52 0xcb2034c1e9187a 0x259c2a8810b01d2 0x10cc265804b00d2) (w 0x198a017c1e9005e 0x52a025c17d036e 0x315a034c9cb14ce 0x1d9c4e582070416)) (q (w 0x1c219801310ca 0x97c1d2406d8056 0x133c0b1804d0bfe 0x118c5c584e709c2) (w 0x7a434f802b000e 0x160c09385191422 0x1aa054c1e90a32 0x7bc3e340b38026))) (q (q (w 0x26468c40b98f4e 0xac0f4812116d6 0x7e43f740998a32 0x24a064c7110032) (w 0x1c472809384f6 0x3460908438819f 0x29a069c02f019d 0x18dc11680790ab6)) (q (w 0xa540be82150092 0x34c0bb86ff0432 0x12a053c007019e 0x7a461e84e90dc6) (w 0x29c093802b000e 0x12431c80cc8097 0xbe01780070096 0x11843e185510239)))) (q (q (q (w 0x29c28c802f000e 0x18e405c8e9a8097 0x217419e40a78092 0x12c03b8637001e) (w 0x1c01780a708c2 0x1c473c400f8056 0xf5419e804f05fe 0x8b42468ac901c2)) (q (w 0xac0f4818705b2 0x55c49e825911ca 0x6fa017c00f000e 0x3982025c10707ce) (w 0xfac1d1833d0306 0x3c01581e9010e 0x1c49e825911ca 0x21e1e4800e80ef))) (q (q (w 0xbc04383ef003d 0x3c00382590306 0x1592017c00f0562 0x5402683fb052e) (w 0x484081804b0382 0x7a4017833d02fe 0x964472800f0056 0x1dc0038157127a)) (q (w 0x541898104805f 0x40c217804d0296 0x53c0bc817f0242 0xbc03f8089067a) (w 0x96449e815700ee 0xac00381e911ca 0x118c2c14015801e 0x14643e181e90b12))))) (q (q (q (q (w 0x1c4406186c2805f 0xac00387c3005e 0x160a017c0150a32 0xbc63280c90132) (w 0xac00381e90a32 0x540038093002a 0x118400a80b3005f 0xe4c632404b800e)) (q (w 0xbc00980150096 0x5600381e9001e 0x78409c8c55038d 0x1bc00a81e9001e) (w 0x7a40c681e300e2 0x16a2017c00f002a 0x96c12e820b16e2 0x1b400c80ab04be))) (q (q (w 0x3c00a8c550fde 0x66015800703d2 0x8b2025c0a90029 0x5ec1a5801f0aa2) (w 0x24400c804b091e 0xac003802f0fde 0x3c00a81e918aa 0x37c07f81e08033)) (q (w 0x7a410c8467024e 0x3c00a802b000e 0x83c102402b8032 0x2fdc0bb86ff01da) (w 0x3c00a80190056 0x326a003c1e9000e 0x97c04a400f824a 0x6612a81ba802b)))) (q (q (q (w 0x13f2015c2f108bd 0xaaa017c4d30262 0x3743e4404b832a 0x91c16f404d90d2) (w 0xb3438b406d8492 0x1414185406f8992 0x1c340508ad680e3 0x5b422f8311061e)) (q (w 0xc5a03bc19f02de 0x1fe3918af50a12 0x2b8c23d850900e1 0x1fc188809d100a) (w 0xbd4179866900ee 0x38bc20883d907ae 0x4440b584e880e3 0x1fe08d81d280ef))) (q (q (w 0x21e1238bc9100d 0x1e5a044c3810ca1 0x8c1778a55051a 0x1adc13786048127) (w 0x240948eb705de 0x169c0e58c910046 0x214425a838d0f0a 0x1c204cc85b10b2)) (q (w 0x404c883106be 0x214425a80490f4e 0x1fa442a838b0c7a 0x1b24201863910b6) (w 0x178c161803e80e3 0xde41be840919da 0x171c192403f8b4e 0xccc0ad80228133)))))) (q (q (q (q (q (w 0x50419d85a70c72 0x1b243cc86590bf2 0x66c34280b6813b 0x31f444180970e62) (w 0x14a43b084b905ee 0xf3c32d85c7013a 0x214402487a70f32 0x169c31c888f0d92)) (q (w 0x15f204bc1410676 0x17e428186550132 0x24145018d870c4a 0x169c20686d50dae) (w 0x1d841bb8bb88133 0xdfc29480230126 0x169c04b80990666 0x21543f488510676))) (q (q (w 0x5043cc86c9111e 0x3a6c038838b0c72 0x25e2ad822c80e3 0xcc43d8409d8f76) (w 0x8a053c2d9057e 0x4ec64840a99e5e 0x7d40508cfa8167 0x5b4350885110b6)) (q (w 0x11e442987a702de 0x123415f83310222 0x1fa40b582d909d2 0x13a205bc07110c2) (w 0x30e0b580b98166 0x2760b8816b0139 0x29a064c9070819 0x5c40b5809d0186)))) (q (q (q (w 0x234c0548ebc813b 0x2dc038809d014f 0x2a630c8a3a813b 0x2a2061ce310f4a) (w 0x25c46c82c706e2 0xed41d8809d0186 0x1c40b580b702e2 0x280c4b9802a812f)) (q (w 0x1b5c36c85050a12 0x12d42d38e2f0192 0x24d43b986d48057 0x1e54294876e813b) (w 0xeb41ad40a9915a 0x153c10b40b791e6 0x16e408080688187 0x112c1e7828b08fe))) (q (q (w 0x299c0788e2f02a2 0x1d416a84e91162 0xa2a064c38105b2 0xd84429854f00d6) (w 0x1a545018e050ec2 0x169c07381cb03a2 0x22416c88c110b6 0x214442c885f0396)) (q (w 0x2340a38068819f 0x1c2c08f80b3099a 0x3cbc796872f114e 0xb6401680c30046) (w 0x33c0e580890396 0x2022034c071012e 0xf54226875508f2 0x2cc69e8a670a02))))) (q (q (q (q (w 0xb640e58c910172 0x1a405388608173 0x23441b088b280d3 0x214c1b0885a814f) (w 0xdc40648111016e 0x74447786d1014e 0x32603a82d90396 0x33e28185410239)) (q (w 0x53a069ce7b08be 0x304c06440d7828e 0x25c0e583810186 0x1e32064c07100d2) (w 0x4544588a6701ae 0xdc442880b70222 0x72c1c082d900ea 0x1a404b80c9114e))) (q (q (w 0x1b6c3d040c980e2 0x15c40d1870d01af 0x11fc3aa85410ab2 0x140c28c814f116a) (w 0x44408a879d1162 0x22644248371016e 0x1a4064886111b2 0x1faa034c071012e)) (q (w 0x1234460813b0906 0x2e204bc16b09d2 0x217c0e5808901ce 0x89c19988f2816f) (w 0x13042a88111025a 0x2dc75f82171322 0x72c044863d05b2 0x1c4034809710a2)))) (q (q (q (w 0x62044c0690c6e 0x2dd200cc12b01a2 0x6416b83870c86 0x217c31e88530ad6) (w 0x158a00cc5411062 0xb0400c8265025e 0x44423c848310a2 0x13a4246822d1592)) (q (w 0x213c038806905b2 0x6ba00cc16b0112 0x73c47986930c86 0x22400c835f00d2) (w 0x1d542ac87a68033 0x53c429847f161e 0x22c43c285030a32 0x1c400c8111022a))) (q (q (w 0xd7c418884f00d2 0x6603486370112 0xb641b08c930045 0x219c43880710396) (w 0x1a600c88690032 0x1c478588650185 0x1c00c80691096 0xc8a034c0050033)) (q (w 0x2142036c9a500da 0x28403f405980b2 0x1a642ed81d280e3 0x1fe38087530e1a) (w 0xbf2044c3ff0f19 0x1bcc37584a9089e 0x74c67d869508fa 0x289c5248932812f))))))))) (q (q (q (q (q (q (q (q (w 0x2c5c31540a185de 0x2de16c84190742 0x8e42bf8c670aa5 0x7541d9868a8173) (w 0x156c5ae40c9821e 0xbac173830281bb 0x222406988a081bf 0x1c82073c70101c3)) (q (w 0x93403740df81be 0x3a6028807480df 0x390447780e7118d 0x156c3d740e783a6) (w 0x8b407380a50b26 0xed40b8816b0396 0x39e31c83b700ee 0x39c456872f1c81))) (q (q (w 0x72c1da83b700ee 0x3743ce40778c72 0x1d5438485b9029e 0x310206ec2d907aa) (w 0x22c453380dd1a7a 0x14430c82d505b2 0x4444e581150396 0x1b7a06ec6370c72)) (q (w 0x37a073cd4701a6 0x1d3c1d988a1113a 0xd5c052809f0136 0x18e40e580e70192) (w 0x1a5435986930ce6 0x1dd40e788ef0e02 0x1ba06fc0230c72 0x167c04f809b060e)))) (q (q (q (w 0x31dc47c80c906ae 0x37c31c88ad115e 0x73c349867314ba 0x8c028807701ba) (w 0x14431c8075000a 0xca40724077800e 0x9dc04f835706aa 0x13c5b4405d80ba)) (q (w 0x132c62e814b0466 0xd8435b814f09a6 0x6c428805900e6 0x169c429884f0092) (w 0x9dc002885f10b6 0x1e1408888590046 0x1dc0288831022a 0x3adc023871a80e7))) (q (q (w 0x444039885100b2 0x1442f88530396 0x20c4011827710b6 0x11e03b885900a2) (w 0x1b1c0e7805d03a5 0x19404b405d8d32 0x24dc67d84db090e 0x16475b8dcd15c2)) (q (w 0x21540e5804710a2 0x8c13b885b10a6 0x1dc42c80511062 0x1e640134047800e) (w 0x55428c85830afe 0x20c442780470576 0x116c3c2402780a2 0x9dc6ef8dbb18ba))))) (q (q (q (q (w 0x217c01388510046 0x213c42c8831000a 0x212013c04700a2 0x11c08881cb04d6) (w 0x8c14f811680e7 0x18dc27d80c30332 0x9ac013863900e6 0x14403a81cb008e)) (q (w 0x9e00380270c72 0x3b2404140478dd2 0x205c6368c1d0e2a 0x50419d838b0d52) (w 0x100c02380050482 0x134c09940738d92 0x34c65682d480ef 0x169c011808384ee))) (q (q (w 0x1f643eb87cf00a2 0x1f7204dc027012f 0x1cc3e8809b000a 0x49c0c4409b804e) (w 0x155c26088210826 0x16f407d8755082a 0x14416a82d9187a 0x26a064cebd013f)) (q (w 0x356a06ec073013e 0x2a4440b82d705b2 0x32406e8eaf1cde 0x3afa064c09b00e6) (w 0x26c03980c9013e 0x9c6824073800a 0x27e4b980d28137 0x3a403980511055)))) (q (q (q (w 0x223c164407380e6 0x5c219843501f6 0x205c0a040c980e6 0x90419d838b18da) (w 0x324023821d000a 0xdb433840dd8806 0x1f3404b87dc81bf 0x299a04bc0dd004e)) (q (w 0x16f429f844b03ae 0x14416a82d90eea 0x374064809701cb 0x9c6828097800a) (w 0x3abc22882d681cf 0x12fc08b40e99522 0x8741108e6f01d2 0x1404b80c901ce))) (q (q (w 0x9c07287d0812f 0x37406480971d7e 0x1f3402380c2812f 0xd341c44047804e) (w 0x11e04b8047044a 0x894064c6dd09f5 0x25c02386c90136 0x1402386c90ca2)) (q (w 0x25e0038096808f 0x210c03c82cf1081 0x1d7c41c821d0f06 0x1e441b80730442) (w 0x25c41d80270f8a 0x14423407380a2 0x1ce04b805100e6 0x322023c007008d)))))) (q (q (q (q (q (w 0x20c431c8225106e 0x11c03980270f8a 0x1c73d402780a2 0x169c312873f12e6) (w 0xf442ad879e808f 0x140c003802b023a 0x1f6437487cf008e 0x1f443e687d30f8e)) (q (w 0xd743e487d70fba 0x18f41a780270032 0xae01380191a0a 0x3a6a039c44d13d9) (w 0x24d40114079804e 0x1243d380cd0002 0x2154429885b10a2 0x18e403c8371004e))) (q (q (w 0x212a04bc38b0c7a 0x9c1a7835f013a 0x26e13b885f0b4e 0x21c443385a70105) (w 0x9c432886f10d2 0xecc3274083869e 0xbbc13b809b0e42 0x26e49a86d11222)) (q (w 0x24d436c897301c2 0x1c7a04ec023012e 0x5f42d187b701ae 0x299c2c38443089a) (w 0xb540ba81370a02 0x1cb442d834f158a 0x32646383710072 0x3240c784830919)))) (q (q (q (w 0x20c1b8802b013a 0x22ba015c023012e 0xdc401588ad0136 0x1c01180970106) (w 0x3c9c38680d28057 0x232c453889510be 0x9c43a88d105de 0x8c01588b3000e)) (q (w 0x9c786402b812e 0x8a04bc02b0107 0x1b247378a910136 0x1c015809706e2) (w 0x168a015c02b1d5e 0x265438c8355178a 0x186c5a7409784ee 0xf443cf806b0eb2))) (q (q (w 0x1f343ec85a70132 0x1ba4061406b8a9e 0x643e6802b1a0a 0x3a6c0614099804e) (w 0x1d842d38d588137 0x27642c885b10a2 0x26e01388650135 0x38c42d806f1b59)) (q (w 0xd541d9802100be 0x9dc39082b305ba 0x1b4438c89951222 0x1d02010c3710822) (w 0x17e2d389350db6 0x2234061406f8676 0x9dc037802105de 0x30a010c09b06e2))))) (q (q (q (q (w 0x8c01088890282 0x44404240218056 0x1b444ca835500df 0x9dc06082271c5e) (w 0x2a4404183710046 0x9c01086c9194a 0x8600380990056 0xac1c580c31d5d)) (q (w 0x328a010c021112a 0x14010402b8752 0x9c03487c68043 0x25cc1cc850a8107) (w 0x375c33a86d90b8e 0x15042e38e4c8133 0x2641e786970c96 0x1f243e887d90f9e))) (q (q (w 0x26e03487c48133 0x1d4060c0211055 0x9c04d40c98042 0x1c04069409b8042) (w 0x20e31c8082819b 0x21a464982d906c1 0x9c43887c910ce 0x2fb206bc0830046)) (q (w 0x1f7408f85a7108a 0x1f5c3ec87cf096a 0x2d5404f86d881bb 0xbbc06e80990fbe) (w 0x1f343e787d90fa2 0x26c06b80690f8e 0x1a601380230106 0x1cc449a893f1cf5)))) (q (q (q (w 0x1e9c72e80010e1a 0x90400d885500b2 0xe2c31c80490c6a 0x4e4011807905de) (w 0x8d2024c0c100d2 0x1402440599cba 0x1d2024c4030676 0xda404040798042)) (q (w 0x219c42282d9008e 0x9c43a802710de 0x1c2a023c11f0272 0x329c28183690936) (w 0xb6445888bf0102 0x1e4023811f0272 0x1401180690092 0x840168842808f))) (q (q (w 0xda455d4047808e 0xb6445880810a06 0x20ec457802710d2 0x8c45680490042) (w 0x1a409c80471166 0x1402380211076 0xccc10f81a08043 0x217c31a809d10c2)) (q (w 0xebc02d40478042 0x31ec48c80a10e62 0x153c03582af0a52 0x1f6468185a705de) (w 0x1f5c3e387c90f9e 0x8401380190fba 0x21ea00cc0050046 0x213c44687cd1e5e))))))) (q (q (q (q (q (q (w 0x8c013801910ca 0x18dc4a982168033 0x15b4013884b0c72 0x88c5fd85fe804f) (w 0x12601080c90032 0x9c0248639008d 0x212013c0210032 0x6401080270272)) (q (w 0x646b580050192 0x16942ef40058192 0x1600380048033 0x12010cc910ff9) (w 0x7400240278756 0xcc42dd875c803b 0xfbc79d8bbd0ab6 0x12023c005030e))) (q (q (w 0xfa400240498626 0x1a6156800480b7 0x12035c2b10009 0x64c0024079832a) (w 0x20e0c380048103 0x1204cc1910009 0xf2c002409b8792 0x27e1e38004813b)) (q (w 0x12050c3ef0009 0x9c15440c1879a 0x35e1f280048193 0x1206ec3e10009) (w 0xfb400240e18776 0x396291800481c7 0x1a82073cbb70009 0x9c35140e9804e)))) (q (q (q (w 0x3b601386bc81d7 0x12077c5d90009 0x2d9c00240f18eb6 0x3de5b9800481e7) (w 0x1207cca410009 0x33cc00240fb9776 0x406313800481ff 0x12081c63b0009)) (q (w 0x3034002410599f2 0x42650d8004820f 0x12085c4970009 0xdc002410d9512) (w 0x43e3238004806f 0x1208bc6490009 0x1994002411b9246 0x28e05180048243))) (q (q (w 0x5ca091c8f70009 0x349c0024125804e 0x4be6c58004825b 0x12099c77d0009) (w 0x279c00241418f02 0x51e78f80048287 0x120a6c7b90009 0x301c0024153924e)) (q (w 0x44e089800482ab 0x12058c0b10009 0x1f6c00241578f7e 0x56e3fa800482b3) (w 0x120aec0270cd5 0x12ec002415f8c2a 0x58e300800482c3 0x120b3cd650009))))) (q (q (q (q (w 0x102c00241698e06 0x5ce2d8800482e3 0x120bbc3490009 0x26f400241798656) (w 0x5f6414800482f7 0x12030c0610009 0x674002417f9812 0x60e64d80048303)) (q (w 0x120c2c6450009 0x9c15e4187850e 0x6362c580048317 0x120c7c2310009) (w 0x2ec00240fd81fa 0xd601a80048177 0x120c8cf030009 0x1f40024145828a))) (q (q (w 0x64e51b800480fb 0x120cac2910009 0x202c00241979e76 0x66e18c80048333) (w 0x120cec9650009 0x3c002404b8096 0x3e013805c800b 0x2840cb855b00a5)) (q (w 0x180c3ea8094804f 0x1cf2029c2d90612 0x9c08340218042 0x153c176853c80bb) (w 0xc8419c841c812b 0xf6c20741978ed2 0x20cc02a87a51092 0x44428b88b0833f)))) (q (q (q (w 0x20403c87128343 0x1c6038832e8347 0xb2c56c857918c9 0x38bc468419d833a) (w 0x2ba0d2c84310e2 0x2be060817102fe 0x5ec012c0250641 0x16b4221417f803e)) (q (w 0x3e430e862d1582 0x6760ce825881f3 0x1c2a0d6c08d0121 0x2e0402684bd1ca6) (w 0x15040a88193035a 0x67403585c10a7a 0x8c15180e10142 0x153c2e0853c809b))) (q (q (w 0x6c16f404d809a 0x351c0d286d11222 0x384050819d009a 0x1361518023079e) (w 0x5fc0268025013d 0xb6c39082d0804b 0x7a026c2ef1792 0x2e844f64025804a)) (q (w 0x1ac43c38a5d029e 0x24dc51a8111022a 0x21d44198c9304ee 0x28601187c910de) (w 0x29445e82bf014d 0xf3c4168371013a 0x24443688dd7126a 0x1cc401f40e1809a)))))) (q (q (q (q (q (w 0x34ec1b28c03144e 0x20f442088471072 0xbbc31e80e10fca 0x24b413b8342807f) (w 0xfc3eb87c50fba 0x5fc12b80a105de 0x69201fc0250046 0x26c48883cf0da2)) (q (w 0xfc6a3874f05be 0xfe012802302fe 0x21a422684b50e35 0x444146814f09fe) (w 0x9dc6bd899d0f0e 0x2012070c0231066 0x302032c06500c6 0xa344348361117a))) (q (q (w 0x169c6b980e11702 0x20cc649886704ee 0x95c3e4886f10ea 0x306012802302fe) (w 0x1ab4054818b0a55 0x280c45b824f0002 0x9d408c8063024a 0x240436b86df04ee)) (q (w 0xdc449a88eb13de 0xbbc0d482490c7a 0xf3c0a040018046 0xbbc0008dc5139e) (w 0xfc012801b0046 0xcdc41d40a98182 0x1cc42f184ad1a62 0x211c69d83230b4e)))) (q (q (q (w 0x2a441e8841034e 0x304177803f0492 0x9dc02f403f8046 0x1f5c3e287dd125a) (w 0x8c0bf80c1007e 0xfc01c815a807f 0xf3c04d4025804a 0x7c0038024807f)) (q (w 0x17e2af83a8804b 0x324c49b81150f0e 0x9415180691946 0x21bc13b87c91572) (w 0x2a6011817f1066 0x52c07182b91945 0x4543c384490136 0xaa060c8331572))) (q (q (w 0xd5c180809d01c6 0x267434983690ce6 0x2a443380c11c7e 0x1f24437883304ee) (w 0x2ae4012817f0046 0x2761b483a88057 0x2a648886d1126a 0x8c1778ab90e42)) (q (w 0x5b40b780708183 0x289c4a6836b07b2 0x29460187b51352 0x13445080270d6a) (w 0xa0c0608803116e 0x94151806909e2 0x9e011802b05de 0x8c038c03f139d))))) (q (q (q (q (w 0x294044807a8183 0xbbc55c8ded0182 0xcd40ad407b8046 0x9dc05281a90f2a) (w 0x5fc013807b0dbe 0x8c01582ef004a 0x20e404e8c02804f 0x9415180691736)) (q (w 0x9c011802b1572 0xbbc01f8a2680f7 0x1394254403f8046 0xd6427f86ed089a) (w 0x2404368811100c6 0x18e177893513de 0x1f9401183a906d2 0xd9437b803f015e))) (q (q (w 0x69c03d88391a76 0x9401387e5107a 0x8c01582ef1572 0x1c840548c9e804f) (w 0x2ae401282a300d2 0x1f143eb802b05de 0x1c201fc023004e 0xfc00d802305de)) (q (w 0x9c3eb87c504ee 0x1e5a013c0230056 0x3a4c451803b00be 0x210c3ec802500d2) (w 0x2ae40bf88711a8e 0xe40ad80270046 0x96003801f004e 0x18ac1aa81111d4d)))) (q (q (q (w 0x98c1e9839d06d2 0x16940af40278c1e 0x1cc42ef87950057 0x21bc2e3806d0352) (w 0x22dc0118397020a 0x31401e403f918e 0x3ad422a80450222 0x10740a580911c4a)) (q (w 0x1241fe82a300d6 0x5ec07d81090892 0x11655c805b0046 0x1b44488800105b5) (w 0x1144378371126a 0x98c13f803f1196 0x2282024c8c70046 0x1f5c0248023014a))) (q (q (w 0x17e08480fe8093 0xb8446382ef10de 0x12601188cd0092 0x390c27f807310e9) (w 0x1c64388787029e 0x6b2039c263015d 0x1ac04a80a709a6 0xf4c3cd8e8900e6)) (q (w 0x1c4208836906e2 0x297436884490296 0x1ac44888111022a 0x2ae416e89f9008a) (w 0x6c0118277003e 0x46a038c26304fe 0x1f7419f8ced0b8e 0x1ce3ec839702f6)))))))) (q (q (q (q (q (w 0x4140af85c70031 0x23ac5ab835d0ef6 0x1b4439380730f92 0x8c13b82dd1222) (w 0x1c43ef801b0fb2 0x6601286350092 0x31d455a802b0f0d 0x171c2a0895310ce)) (q (w 0xae011810501ee 0x194294824510d1 0x28407080c914b2 0x1aac015887510ce) (w 0x21ac17582e70d3a 0x2ae419388710fda 0x8c170805f1bd2 0xec48a87968057))) (q (q (w 0x8c13b860f1146 0xf4063847680cb 0x137c02b872d08aa 0x444188851d009e) (w 0x228c01d899d0f2e 0x16bc1c184490296 0x22e401c866900ca 0xbbc17482e3100e)) (q (w 0x98c13f83270056 0x37a455c804904ee 0xae01182e100be 0x17c01580a51431) (w 0x8c0128635003e 0x25f2015c01905c2 0xb8401587df00be 0x18d401280230032)))) (q (q (q (w 0xae00d80448033 0x171c2a78b1d1075 0x20ea01ec10501ee 0x178c2e38d311aee) (w 0xf442385a719de 0x1cc4421805b1072 0x20cc01ec83d00da 0x18d442480230056)) (q (w 0xbbc02f88328057 0x210c172802b05c2 0x6442087c51092 0x94131827f0c6a) (w 0x63a00cc0070046 0x2e447d40258466 0xe142f486cb0a06 0x48a015c0250f2a))) (q (q (w 0xb7c17082a3032e 0x14c432d404585ba 0xe740a08b110b6e 0x51a024c0d7072e) (w 0xa8c2f081410b8e 0x278c3b7894d0972 0x1ed40248dc50056 0x351c13b86df0346)) (q (w 0x241450186b3008a 0x3c40e886930d2a 0x12c401180d70036 0xae040808302d6) (w 0x232a027c1bd14b1 0xbbc0008321007e 0x22844378163009a 0xac0408023118e))))) (q (q (q (q (w 0x3782000c019003e 0x53c020808d173e 0x1cb401d87970126 0x28646f482e110e2) (w 0x16fc557403b8046 0x52c0a0800b0a6a 0xe7414480271622 0x2e0b884b101e2)) (q (w 0x27b4070844d009d 0xbbc3f7800b10ea 0xa8c0b8808f0076 0xb7416f8de91432) (w 0x2974359800104ee 0x74434986950ce6 0x1e401580f10036 0x12c401180830102))) (q (q (w 0x600f801902d6 0x107c1708d510bc5 0x169c3a0836901fe 0x1243ee400b81ae) (w 0x269439387cf0016 0x1c4402287d91222 0x6c040807901e2 0x9dc00f80190962)) (q (w 0x2e01180010fae 0x1d343bd80f1027d 0x273c1ae836f079e 0x1f24177827711d6) (w 0x1c443ec801b0046 0x1f5c005808100f2 0x7c00c84b10002 0x7342988b108003)))) (q (q (q (w 0x211a005c0810246 0x12543c1883b1c32 0x3fc01280b906d2 0xb6c47682e10ebe) (w 0x1acc00582a300d2 0x6c41c81d10d2a 0x1f9c01181a702d6 0x582005c0790102)) (q (w 0xbbc420803d0642 0x20cc00d80231086 0x1f1442180810016 0x6400f80011082) (w 0x92404387ec8003 0x120c035868e8017 0x33ec24383408033 0x1e92012cc7515c2))) (q (q (w 0x151c23c8541025e 0x1c3437b8c8d08be 0xae2a080e6804f 0x314201dc047020d) (w 0x1ac00c809b05a6 0x1fba01ec0e700f2 0x1fc2e4845f0056 0x63405a839d0996)) (q (w 0x219c6498869048a 0x8c460805110e2 0x2c6c025402b8002 0x13fc2e488e11392) (w 0x5841ce80b10512 0x230400d802d031a 0x4015803f8046 0x2b803e))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,873798393872146464),(2,765699358163394698),(3,33),(5,166039141081123),(7,1072090532207275337998464704534),(8,13288783986),(10,76171477094560799264915570),(12,15838830707),(13,942095),(14,934000),(15,2064499),(16,9150593967491581558918),(17,46),(18,4549505844747412921712925267519395789426311182),(19,8762451596734922765575694093385742),(21,75263897286140884850835487),(22,1499248),(23,14496817299),(26,7084265876919166050368),(27,828762948294205575),(28,1204336),(29,16980574365),(30,16912572531),(31,626472922668834352322478080031),(33,810742500658585735),(40,1581239),(41,76171477238702378572660850),(42,123707273224246),(44,30409132963114783496673342188215861262),(46,2072733),(48,100615985348672),(49,3724518470896581667238654296684520930397118478),(51,1013416579524927602),(52,1417387),(53,1400971),(55,123708078178327),(58,12214747190),(59,14496768147),(60,1269899),(62,100616723734642),(64,1269907),(65,1286299),(66,123708078473330),(69,873778601320824946),(70,13490135175),(72,94018043199622),(75,124829338971646061747560495),(76,1302683),(77,12617859226),(79,12617924762),(81,1008912432087941150),(86,10604380303),(89,100615448371297),(91,139104932610162),(93,14765629597),(94,100615448510528),(95,4169428075403597389838),(97,139103321997426),(100,163830185680906),(101,115461137539186),(102,124526517270479890738176032),(103,106660279066713),(104,10268860530),(105,106392629976260453117583392),(107,16980123837),(109,15100739608),(110,12953559213),(111,1012665177384107977171185975321),(113,16980091053),(114,100616455241842),(115,1802379),(116,26576126066),(117,26844561522),(118,27381432434),(119,101167352053874),(121,16980345005),(124,616557615143347160044151136371),(126,87421510377586),(128,6936809037711749038195),(129,139104865329267),(133,100617327837352),(134,1720459),(135,103366375325810),(137,12281856078),(139,101167352037490),(141,139104597409985),(142,120960776159346),(143,136351723864161),(144,136903292002418),(150,121509659508906),(153,100616723710066),(158,138553566232770),(161,106665245671583),(162,136901479989383),(164,139103322185922),(165,116561924391106),(166,819742553691742323),(167,119310703411353),(169,1802387),(170,14094516383),(171,100615649935474),(172,846777345394131058),(173,819748601005752435),(174,282280554021248159845097685010),(176,53801368229771473083162638),(179,1139516820677820584),(180,109413688991858),(185,16980385965),(186,14496620658),(187,15167807602),(188,101167351906418),(189,139101174382746),(190,12282060914),(192,58337312421504096437395471),(193,11946770591),(194,101167351783538),(195,465496586640511594948123082766),(196,9150454358654194024600),(198,16980222067),(200,873798945037435014),(202,10671497351),(204,12282126450),(205,103366442541170),(207,792357795771178721930381754400),(208,136904298086423),(213,67705601940171652054917151),(218,139104932520117),(220,1008890439305085024),(237,716157013214765191),(238,87421510361223),(246,6490995052982603582574829605486622),(260,8154384206473894936712),(265,10201333784),(276,123709622419650),(278,14765211762),(293,247723820377620494),(296,873792345753075846),(316,138549069242398),(327,100617193595030),(338,115459392487574),(343,9150296712868308394014),(349,1013393482733314071),(354,107212987293711),(364,1728626),(400,819754100241612915),(410,16711360659),(422,16980385987),(428,1022662088029581465168818470943),(432,63472774930821286742712334),(435,63472774930821287749353503),(445,16711950531),(455,57127316186261854995341326),(462,136903761952962),(495,9150296712870456139806),(505,76473708689112333052035187),(512,918843188655153305),(521,139104664068210),(523,74961665822226726345179168),(545,119311106113690),(548,139102516691098),(549,1139526168003281090),(561,1013426478418247825),(562,19647258394225192691089440),(582,13557252210),(589,279803768576604373966018437152),(612,23757471843),(619,9298276030116244635762),(628,10335993970),(634,5030592244435261996764069798985863),(637,123708481486962),(710,9298023790046486437952),(721,13208332681418425950255),(772,16376414322),(793,11437274089914821189654),(825,3449143),(839,129755929460851),(840,14497013907),(844,3547423),(846,14647165183078376472610),(857,3481903),(861,8265118726203019632697),(877,3547457),(879,100060793004071),(883,3252579),(893,3285347),(900,14765670605),(901,74959009063197465706356768),(904,711649014735487006),(918,80273610948720),(919,1008893184392421391),(948,851280397144834163),(1015,864771402066083904),(1017,12282151059),(1021,80273610948686),(1022,1008886590141939808),(1023,136899466420338),(1035,299615645461932311582196629529),(1039,2398324453952576544793),(1067,14497235153),(1106,123705326887026),(1112,14496743538),(1119,9597673586),(1120,1499283),(1138,1008911880251703329),(1141,34154552733070276633559054),(1143,3383583),(1148,1117015860474355808),(1152,19647110820264355939172366),(1158,9150593986187708997784),(1160,3383599),(1178,11806425149669892284448),(1179,14206428078128464511811598),(1189,14027399318),(1209,3514721),(1226,3383607),(1229,19647073926779507122053142),(1230,195611453197918226425913270294),(1234,3547439),(1252,824241204979908742),(1271,19647110820264355939139598),(1272,1135012667535532079),(1273,116560246309013),(1277,100616656593031),(1292,105558351159343),(1337,7084297404314104045593),(1372,16980222106),(1380,14094540954),(1386,11806479192865420607517),(1436,4543636128515415833226467571130390),(1448,57128054056024804384047118),(1472,1116998272919207993),(1475,14094033031),(1476,475423987039837875248516300822),(1487,14496686215),(1496,58035191574999589977251984),(1510,118760746180743),(1527,87421510336647),(1532,1116992773347090489),(1537,279798327561762288056119066655),(1566,10738720915),(1574,67707852650140067815456912),(1594,279803768724178321057532600345),(1595,1008906378531954727),(1597,86871082655759),(1601,15101173914),(1608,100614307520609),(1609,864777994169081871),(1615,810742502202261534),(1625,86867928817694),(1632,824246152782233734),(1636,109412078534791),(1648,7969939295830436675730),(1693,819741997224288271),(1696,86441110935733452277014553),(1699,100063074705447),(1719,6715326496793754263686),(1725,195611453197918226425913270297),(1731,13872496542763753201720),(1739,101167352037511),(1748,1072103831903888079218748375054),(1754,5608057922228349820951),(1756,255039526444008785631066185753),(1766,279803768724178316658479456278),(1775,23878056036510077672480790),(1780,105562780344367),(1782,34154552728566677006180377),(1823,10551893420373096783894),(1833,279803768724178326555694850080),(1838,1072111387911702669827462397966),(1853,12987016787981637378080),(1882,12148154512)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2575936 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x1e1c1b4803714e5 0x132c0a5808d082e 0x21a464880b306c2 0xde028886710ea) (w 0x243427a80d90159 0x5ac12380630892 0xa7448088eb1806 0x365c11f86f706d2)) (q (w 0x9f44fd8e5d051e 0x144010808f0276 0x8c177803b1182 0x64329809a808b) (w 0x6603580e700f2 0x1144fd870b1135 0x63401b81610216 0x64010801b0206))) (q (q (w 0x401580231182 0xae00f8001005a 0x14401f80190fdd 0x7c0b981451182) (w 0x118c5d8894a805b 0x15fc42b84cb07e6 0xec0a4854f0afa 0xac016803780a2)) (q (w 0x1a3a015c01f0002 0x38c2e880f3025a 0x140c27f402d80d2 0x164386844d1cf6) (w 0x6c388813b1cba 0x1443e482ef1182 0x3d407c809e807f 0x6441c880810fe6)))) (q (q (q (w 0xb40a28c9f0e22 0xfa016c019036a 0x1f3c01180010032 0x9e40158cb30fb2) (w 0xb401b403f8056 0xac01f87d10002 0x21a2000c02b04f2 0x2015c051023e)) (q (w 0x9440ad4001800e 0x6541ce802f005b 0x2722017c0010132 0xbc09c81db0fe6) (w 0x2aa017c0010132 0xc60f181e10062 0x10040f38cc90155 0xbc0188243024e))) (q (q (w 0x26402e8ab90032 0x2d4404f402f8002 0x4c40f340318306 0x40a680ab005a) (w 0xbe017801e806f 0xb6000814d0059 0x409884d30549 0xd45f7403f805a)) (q (w 0x59201ac00910e2 0x53c3b489f30202 0x112401880290486 0x79c0f0803b1572) (w 0x4dc0ee801f0036 0x37a400480010046 0xfc01a802303ba 0x404c8001005e))))) (q (q (q (q (w 0xa403080008053 0x640c88030806b 0x4011801f0036 0xe400c872c8037) (w 0x18d400d82ef13e2 0x6601a80290046 0x2e7c6cb803b1899 0x76c0f08033003e)) (q (w 0x400c813503ce 0x404c8029005e 0x18cc3c64019800e 0x88461e401b8dbe) (w 0x1440168001006e 0x3ad419040298032 0x35c0bd8101083a 0x240ee801f00a2))) (q (q (w 0x26400c80010052 0x330401640098002 0x66000815301ce 0x4e4348803d1391) (w 0x8a400c854f007e 0x660048c830002 0x3324641822909fd 0x640048001026e)) (q (w 0x2dc000c0010132 0x1f5c1ac88a08013 0x3b437384c9012e 0x8c16c807501d2) (w 0x1b44488800b0002 0x7420b82ef126a 0x245c0863d0002 0x21ba005c02311ca)))) (q (q (q (w 0x1f2441988671b72 0x350436f8dec8033 0xa600080c2803f 0x643c3400b8016) (w 0x34ec052801a8033 0xbbc36889ef132a 0xda40c2401b926a 0x126a015c02b082e)) (q (w 0x4ca016c7d107be 0x300c48082a302d6 0x4089802d014a 0xe3a016c02305de) (w 0xabc0bc819b014a 0x8c177802d06d2 0xac00e80010226 0x55a015c00111ca))) (q (q (w 0x38fc0e8811102d6 0x29400081130046 0xb600081130046 0x2c00080c30055) (w 0xdbc41c40098012 0x9c424400b8f1a 0x2944758db518ee 0x20e2013c9350db6)) (q (w 0x23bc013878d003e 0x7e00d89350da2 0x7c3e780d30fa1 0x6449a86d912e6) (w 0x7447280230012 0x20c116401f8002 0x1e1c63a85410b1a 0x1f24434883310ce)))))) (q (q (q (q (q (w 0x9e000801d0046 0x377c47780cd18ed 0xae00080231c7e 0xb6445883610d75) (w 0xbbc000802b0222 0x400e8023014a 0xdbc3e2402f8016 0x9c01780318ef6)) (q (w 0x7e4728009003e 0x1aac0ae80030191 0xadc339869d06ae 0x9dc5c48693126e) (w 0xdcc15d836d1a82 0x1e1c649886f0032 0x1fb4435883310ce 0xe01180010f92))) (q (q (w 0x212402a8ad50f49 0x646a3899c8033 0x38fc00d88ef0da2 0x6415d80748033) (w 0x207a00cc0010046 0x1e3441c86df1432 0xc01180090032 0xbbc3ec4019803e)) (q (w 0x9dc03780231336 0x643bd87c50fae 0x7c00180230002 0x6e1b780da8033) (w 0x6c0cf82ef1085 0x8c71f88ef0da2 0x245fc80010342 0x7c00180190016)))) (q (q (q (w 0x7c00180190062 0x34c00e4003800e 0x21a401688ef0e02 0xc00081130f92) (w 0xa8c03e400b91ca 0x984137840505be 0x3bc08b819b04c6 0x56200cc0230002)) (q (w 0xb7c13780e50276 0x10341e7810f0546 0x1acc368801906d2 0x294016869511de) (w 0x6601180010226 0x7472980cf0935 0x1f4400081130046 0x1f415184648037))) (q (q (w 0xf3c3ec840505de 0x66c131826104de 0x6c1b480ef022e 0x4472800b0032) (w 0x2e00480030046 0x40be80bd0109 0x2f3200dc0030016 0x230409e87110a2a)) (q (w 0x6c00c800102fa 0x1c001800b0012 0x4dc04880048007 0xb6407e84e9021a) (w 0x400180058132 0x2600080048007 0x35c0c480cb083d 0x22841b388ac8017))))) (q (q (q (q (w 0x229a00cc0230fae 0x182200dc7dd1af6 0x1e6a00fc11b0b66 0x25c39c8d870036) (w 0xbe40b3401b84ee 0x6c1b4841d05f6 0x6400f85f90826 0x1bec264800b047a)) (q (w 0x8c01d82d901d6 0x2dc00e80d70c7a 0x14403a80030002 0x2e01480010006) (w 0x35bc24685bd02ed 0x144458817519c2 0x6e00082d90006 0xb8406e804301a9))) (q (q (w 0x1ff416e8187170e 0x15c4359872f1672 0x3c0e7870d0d2a 0x9dc0008003022a) (w 0x60416e401f8046 0x8f417082fb05f2 0x1822013c41f083a 0xda431480970b0e)) (q (w 0x1c3438089a5004e 0x1f3c05187d101a6 0x7400c82770242 0xe7438485590046) (w 0x416c80030036 0x84c1b3878c804f 0x1504013801f005b 0x128424c816b0102)))) (q (q (q (w 0x146c1ce84430e12 0x43400c801b0a06 0x7401182d90242 0xb9c06f401f8002) (w 0x35ec012824b017e 0x8c25a80a50056 0x7c03a4025822a 0x7e000800300a2)) (q (w 0x169c47c8025114d 0x3c38f859f0b1e 0x8c13b8001022a 0x640298587005a) (w 0x2c02882d9021a 0x4001801d0046 0x205c3e8400b803e 0x1dec3e787d70fba))) (q (q (w 0x7c000801d0016 0xc028800100ea 0x13ec28a801a8007 0x400280030002) (w 0x37343fd4003800e 0x4440dc85410e22 0x2e2ac80ba800b 0xb6419a810d0115)) (q (w 0x3e00080030ffe 0x22c40ba80050239 0xb6408680030046 0x15c439740058002) (w 0x1a644b981ed03a2 0x168c38f871d0db6 0x161c0958501089a 0x15040b58053002a))))))) (q (q (q (q (w 0x2c3848ac90896 0x140c0a7851d08fe 0x3440868019000a 0xc00082d9003a) (w 0x403a8023001e 0x5a409480108017 0x2c0be81990042 0x2e0018001001e)) (q (w 0x140a785570e11 0x416c801d01a2 0xa400540118006 0x1dc08680148037) (w 0x4452851905b2 0x3c005801b0006 0x42005c009000e 0x8740a14011800e))) (q (q (w 0x2c06b80030022 0x53c10487088023 0x5400288bf0082 0xb64068810d003a) (w 0x8cc0088001000e 0x6e00780030016 0x11346d4871f0b45 0x4ac564850102d6)) (q (w 0x5413b814f0b0e 0x43400c800500a6 0x1d416c80d1003a 0x440018001000e) (w 0x3c011801b18f6 0x16004800b00a2 0x4002823700cd 0x10d4000c00b0006)))) (q (q (w 0x1600680008007 0x2003c4330001 0x4c0004009887e 0x3600b80008017) (w 0xd82007c4310001 0x14fc041887f0356 0x2c0068005000e 0x1cb443d800f0002)) (q (w 0x34002800b0002 0x18d41bd84d6800b 0x1c000834d1132 0xb1400280090006) (w 0x55401180010f9a 0xf000e 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.H4 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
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
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1856 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2090 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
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
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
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
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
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
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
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
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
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
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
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
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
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
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h55 h61 h95 h107 h109 h117 h123 h128
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u45 := (R u109 Z2276 109)
  have u53 := (R u117 Z2700 117)
  have u125 := (R u61 Z3124 61)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u59 := (R u63 (R u61 Z3237 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u120 := (R u127 (R u119 (R u117 Z2834 117) 119) 127)
  have u115 := (R u127 (R u119 (R u117 Z2843 117) 119) 127)
  have u103 := (R u127 (R u119 (R u117 Z2846 117) 119) 127)
  have u87 := (R u127 (R u119 (R u117 Z2847 117) 119) 127)
  have good : Claims4 f s2575936 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4004,(R u1 Z8 1),(R u1 Z8 1)⟩,Z789,Z1548,Z2978⟩,⟨⟨Z276,Z4087,Z276,Z276⟩,(R (R Z966 u87 87) u115 115),(R u109 Z1887 109),Z3395⟩,⟨Z472,Z1235,(R (R (R u107 Z2222 107) u111 111) u123 123),Z3758⟩,⟨(R u109 Z651 109),Z1415,(R (R Z2485 u111 111) u128 128),(R Z3922 u87 87)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4025 u87 87),(R u1 Z99 1),(R u1 Z99 1)⟩,Z811,(R (R Z1656 u95 95) u128 128),(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z318,(R (R Z4108 u103 103) u115 115),Z318,Z318⟩,(R u82 Z1012 82),(R u98 Z1949 98),Z3493⟩,⟨(R u107 Z542 107),Z1285,Z2261,Z3813⟩,⟨Z690,Z1440,(R (R Z2619 u55 55) u59 59),Z3942⟩⟩,⟨⟨⟨Z172,(R Z4044 u115 115),Z172,Z172⟩,Z827,(R u98 Z1735 98),(R u61 Z3183 61)⟩,⟨⟨Z385,Z4150,Z385,Z385⟩,(R u18 Z1089 18),Z2052,Z3575⟩,⟨Z573,(R u82 Z1325 82),Z2329,Z3864⟩,⟨Z719,Z1490,(R u119 (R u117 Z2742 117) 119),Z3962⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4064,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z906 82),(R u34 Z1815 34),Z3317⟩,⟨(R u1 Z417 1),Z1182,(R u98 Z2145 98),Z3635⟩,⟨Z613,(R (R Z1390 u95 95) u123 123),Z2369,Z3902⟩,⟨(R (R Z773 u95 95) u111 111),Z1528,(R (R Z2883 u55 55) u64 64),(R Z3981 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4010 u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,Z793,Z1617,Z2997⟩,⟨⟨Z288,(R Z4092 u115 115),Z288,Z288⟩,(R u18 Z981 18),(R u34 Z1916 34),Z3439⟩,⟨Z498,Z1248,Z2240,Z3762⟩,⟨Z656,Z1425,(R Z2513 u53 53),Z3926⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4030 u87 87) u120 120),(R u65 Z115 65),(R u65 Z115 65)⟩,Z815,(R u34 (R u1 Z1666 1) 34),Z3113⟩,⟨⟨Z331,(R Z4113 u103 103),Z331,Z331⟩,(R Z1048 u53 53),(R (R Z1983 u47 47) u55 55),Z3517⟩,⟨Z546,(R u18 Z1290 18),Z2267,Z3828⟩,⟨Z700,Z1446,Z2653,Z3946⟩⟩,⟨⟨⟨Z176,Z4049,Z176,Z176⟩,(R u18 (R u1 Z836 1) 18),(R u98 Z1742 98),(R u61 Z3187 61)⟩,⟨⟨Z389,(R Z4155 u115 115),Z389,Z389⟩,(R u82 Z1109 82),(R (R Z2090 u43 43) u45 45),Z3582⟩,⟨Z590,(R u82 Z1332 82),(R Z2354 u45 45),Z3869⟩,⟨Z723,(R (R Z1497 u95 95) u125 125),Z2767,Z3966⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4070,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u82 Z912 82),(R u98 Z1829 98),Z3323⟩,⟨(R u65 Z434 65),Z1187,(R u98 Z2154 98),Z3661⟩,⟨Z617,Z1394,Z2375,(R Z3906 u103 103)⟩,⟨Z777,Z1533,(R u61 Z2919 61),Z3985⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4015,(R u65 Z29 65),(R u65 Z29 65)⟩,Z797,(R (R Z1631 u31 31) u64 64),Z3012⟩,⟨⟨Z300,Z4098,Z300,Z300⟩,(R u82 Z998 82),(R u98 Z1932 98),Z3460⟩,⟨Z512,Z1265,(R u107 Z2252 107),Z3769⟩,⟨(R u109 Z660 109),Z1429,(R u34 (R u18 Z2560 18) 34),Z3932⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4034,(R u65 Z125 65),(R u65 Z125 65)⟩,Z819,(R u98 (R u65 Z1692 65) 98),(R (R Z3122 u123 123) u128 128)⟩,⟨⟨(R (R Z352 u87 87) u103 103),Z4138,(R (R Z352 u87 87) u103 103),(R (R Z352 u87 87) u103 103)⟩,(R u117 Z1069 117),Z2014,Z3539⟩,⟨(R u107 Z551 107),(R u18 Z1303 18),(R u109 Z2309 109),Z3832⟩,⟨Z704,(R u61 Z1457 61),(R (R Z2696 u115 115) u120 120),Z3952⟩⟩,⟨⟨⟨Z186,(R Z4053 u103 103),Z186,Z186⟩,(R u82 (R u65 Z862 65) 82),Z1765,Z3222⟩,⟨⟨Z400,(R Z4163 u120 120),Z400,Z400⟩,(R u82 Z1119 82),(R u109 (R u107 Z2102 107) 109),Z3614⟩,⟨Z599,(R (R Z1363 u31 31) u59 59),(R u109 Z2359 109),Z3875⟩,⟨(R (R Z748 u31 31) u47 47),Z1503,(R u117 Z2788 117),Z3972⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4075 u120 120),(R u65 Z233 65),(R u65 Z233 65)⟩,Z922,(R u98 Z1839 98),Z3328⟩,⟨(R u65 Z443 65),Z1192,(R u98 Z2161 98),Z3683⟩,⟨Z621,Z1401,(R (R Z2458 u47 47) u64 64),(R Z3914 u120 120)⟩,⟨Z781,Z1538,(R (R Z2959 u123 123) u125 125),Z3989⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),(R Z4019 u87 87),(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z807,Z1649,Z3017⟩,⟨⟨Z310,Z4102,Z310,Z310⟩,(R u82 Z1008 82),(R u98 Z1942 98),Z3467⟩,⟨Z524,Z1274,(R u107 Z2256 107),Z3784⟩,⟨Z671,Z1436,(R u98 (R u82 Z2586 82) 98),Z3937⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4038 u103 103),(R u65 Z129 65),(R u65 Z129 65)⟩,Z823,(R u34 (R Z1729 u2 2) 34),(R u63 (R u61 Z3137 61) 63)⟩,⟨⟨Z378,(R Z4145 u120 120),Z378,Z378⟩,(R u18 Z1081 18),Z2021,Z3559⟩,⟨(R u107 Z557 107),(R u82 Z1316 82),(R (R u109 Z2324 109) u111 111),Z3858⟩,⟨Z714,(R Z1468 u31 31),(R u117 Z2732 117),Z3958⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4059 u115 115),(R u1 Z195 1),(R u1 Z195 1)⟩,(R u18 (R Z900 u2 2) 18),Z1799,(R (R Z3226 u125 125) u128 128)⟩,⟨⟨Z405,Z4167,Z405,Z405⟩,(R (R Z1151 u31 31) u55 55),Z2117,Z3618⟩,⟨Z607,Z1369,(R u109 Z2364 109),Z3897⟩,⟨Z755,Z1514,Z2871,(R Z3977 u120 120)⟩⟩,⟨⟨⟨Z249,(R Z4079 u103 103),Z249,Z249⟩,Z936,Z1852,Z3339⟩,⟨(R u65 Z450 65),Z1222,(R (R (R u107 Z2217 107) u111 111) u123 123),Z3704⟩,⟨Z646,Z1407,Z2474,Z3918⟩,⟨Z785,Z1542,Z2965,(R Z3993 u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4005 u115 115),(R u1 Z12 1),(R u1 Z12 1)⟩,Z790,Z1551,Z2990⟩,⟨⟨Z281,Z4089,Z281,Z281⟩,Z970,(R u117 (R u109 Z1898 109) 117),Z3397⟩,⟨Z486,Z1236,Z2223,Z3759⟩,⟨Z652,Z1421,(R (R Z2486 u111 111) u128 128),Z3923⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4026 u87 87),(R u1 Z100 1),(R u1 Z100 1)⟩,Z812,(R (R Z1657 u95 95) u128 128),(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z319,(R (R Z4110 u103 103) u120 120),Z319,Z319⟩,Z1023,(R u98 Z1950 98),Z3495⟩,⟨Z543,Z1286,Z2262,Z3817⟩,⟨Z694,Z1441,(R (R Z2620 u55 55) u59 59),(R Z3943 u87 87)⟩⟩,⟨⟨⟨Z173,(R Z4046 u120 120),Z173,Z173⟩,Z829,(R u98 Z1736 98),(R u61 Z3184 61)⟩,⟨⟨Z386,Z4151,Z386,Z386⟩,(R u18 Z1094 18),Z2055,Z3577⟩,⟨Z574,(R u82 Z1328 82),Z2342,Z3865⟩,⟨Z720,(R Z1494 u95 95),(R u117 Z2745 117),(R Z3963 u87 87)⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4065,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z907 82),(R u98 Z1826 98),Z3318⟩,⟨(R u1 Z420 1),Z1184,(R u98 Z2148 98),Z3639⟩,⟨Z614,(R Z1391 u123 123),Z2370,Z3903⟩,⟨(R (R Z774 u95 95) u111 111),Z1529,(R (R Z2884 u55 55) u64 64),(R Z3982 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4011,(R u65 Z26 65),(R u65 Z26 65)⟩,Z794,(R (R Z1628 u31 31) u64 64),Z2998⟩,⟨⟨Z293,(R Z4095 u120 120),Z293,Z293⟩,(R u18 Z982 18),(R u34 Z1917 34),Z3445⟩,⟨(R Z509 u66 66),Z1251,Z2241,Z3763⟩,⟨(R u109 Z657 109),Z1426,(R Z2538 u115 115),Z3927⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4031 u87 87),(R u65 Z116 65),(R u65 Z116 65)⟩,Z816,(R u34 (R u1 Z1668 1) 34),(R (R Z3118 u123 123) u128 128)⟩,⟨⟨(R (R Z349 u87 87) u103 103),Z4134,(R (R Z349 u87 87) u103 103),(R (R Z349 u87 87) u103 103)⟩,Z1057,(R (R Z1984 u47 47) u55 55),Z3521⟩,⟨(R u107 Z547 107),(R u18 Z1296 18),Z2269,Z3829⟩,⟨Z701,Z1447,Z2654,Z3947⟩⟩,⟨⟨⟨Z177,Z4050,Z177,Z177⟩,(R u18 (R u1 Z838 1) 18),(R u98 (R Z1745 u66 66) 98),(R Z3203 u64 64)⟩,⟨⟨Z391,(R Z4156 u115 115),Z391,Z391⟩,(R u82 Z1113 82),(R u109 (R u107 Z2091 107) 109),Z3596⟩,⟨Z593,(R u82 Z1334 82),(R u109 Z2356 109),Z3870⟩,⟨Z724,(R Z1498 u125 125),Z2768,Z3967⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4071,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u82 Z914 82),(R u98 Z1836 98),Z3324⟩,⟨(R u65 Z437 65),Z1189,(R u98 Z2157 98),Z3665⟩,⟨Z618,Z1395,Z2381,Z3909⟩,⟨Z778,Z1534,(R u61 Z2930 61),Z3986⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4016,(R u65 Z30 65),(R u65 Z30 65)⟩,Z804,Z1643,Z3013⟩,⟨⟨Z307,Z4099,Z307,Z307⟩,(R u82 Z999 82),(R u98 Z1936 98),Z3463⟩,⟨Z513,Z1267,(R u107 Z2253 107),Z3771⟩,⟨(R u109 Z663 109),Z1430,(R u34 (R u18 Z2561 18) 34),Z3933⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4035,(R u65 Z126 65),(R u65 Z126 65)⟩,Z820,(R u98 (R u65 Z1694 65) 98),(R Z3123 u128 128)⟩,⟨⟨Z353,Z4139,Z353,Z353⟩,(R Z1070 u87 87),Z2016,Z3540⟩,⟨(R u107 Z554 107),(R u18 Z1305 18),(R u109 Z2311 109),Z3848⟩,⟨Z705,(R u61 Z1465 61),(R u119 (R u117 Z2727 117) 119),Z3954⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4056,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u82 (R u65 Z864 65) 82),(R Z1770 u43 43),Z3223⟩,⟨⟨Z401,(R Z4164 u120 120),Z401,Z401⟩,(R u82 Z1120 82),(R u109 (R u107 Z2103 107) 109),Z3615⟩,⟨Z601,(R (R Z1364 u31 31) u59 59),(R u109 Z2361 109),Z3881⟩,⟨(R (R Z749 u31 31) u47 47),Z1504,(R u117 Z2789 117),Z3973⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4076,(R u65 Z237 65),(R u65 Z237 65)⟩,Z924,(R u98 Z1840 98),Z3333⟩,⟨(R u65 Z446 65),Z1197,Z2166,Z3684⟩,⟨(R Z643 u45 45),Z1402,(R (R Z2459 u47 47) u64 64),Z3915⟩,⟨Z782,Z1539,(R (R Z2960 u123 123) u125 125),Z3990⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z4020 u87 87),Z88,Z88⟩,Z808,(R Z1653 u95 95),Z3071⟩,⟨⟨Z314,(R Z4105 u103 103),Z314,Z314⟩,(R u82 Z1009 82),(R u98 Z1943 98),Z3488⟩,⟨Z529,Z1277,(R u107 Z2257 107),Z3787⟩,⟨Z679,Z1437,(R u98 (R u82 Z2587 82) 98),Z3938⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4041,(R u65 Z130 65),(R u65 Z130 65)⟩,Z824,(R u98 Z1730 98),(R u61 (R (R Z3149 u45 45) u53 53) 61)⟩,⟨⟨Z380,(R Z4146 u120 120),Z380,Z380⟩,(R u18 Z1082 18),Z2025,Z3560⟩,⟨(R u107 Z558 107),(R u82 Z1319 82),(R (R (R u109 Z2325 109) u111 111) u125 125),Z3860⟩,⟨Z715,Z1478,(R u117 Z2736 117),Z3959⟩⟩,⟨⟨⟨(R u1 Z199 1),(R Z4061 u120 120),(R u1 Z199 1),(R u1 Z199 1)⟩,(R u82 Z901 82),(R u34 Z1803 34),(R (R Z3227 u125 125) u128 128)⟩,⟨Z406,(R (R Z1153 u31 31) u55 55),(R u34 Z2128 34),Z3619⟩,⟨Z610,Z1370,(R u109 Z2365 109),Z3899⟩,⟨Z761,Z1516,Z2872,Z3978⟩⟩,⟨⟨⟨Z261,(R Z4080 u103 103),Z261,Z261⟩,Z938,Z1856,Z3341⟩,⟨(R u65 Z452 65),Z1225,(R (R u107 Z2218 107) u111 111),Z3708⟩,⟨Z647,Z1411,Z2476,Z3919⟩,⟨Z786,Z1545,Z2968,(R Z3994 u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z4006 u115 115),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z791,Z1552,Z2992⟩,⟨⟨Z282,Z4090,Z282,Z282⟩,(R u18 Z972 18),Z1905,Z3399⟩,⟨Z489,Z1238,Z2235,Z3760⟩,⟨(R u109 Z653 109),Z1423,(R Z2487 u128 128),Z3924⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4027 u87 87),(R u1 Z101 1),(R u1 Z101 1)⟩,Z813,Z1659,(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z320,(R Z4111 u103 103),Z320,Z320⟩,Z1025,(R (R Z1979 u47 47) u55 55),Z3496⟩,⟨Z544,Z1287,Z2265,Z3823⟩,⟨Z695,Z1442,Z2647,Z3944⟩⟩,⟨⟨⟨Z174,Z4047,Z174,Z174⟩,Z830,(R u98 Z1737 98),(R u61 Z3185 61)⟩,⟨⟨Z387,Z4152,Z387,Z387⟩,(R u82 Z1103 82),(R (R Z2058 u103 103) u120 120),Z3578⟩,⟨Z585,(R u82 Z1329 82),Z2344,Z3866⟩,⟨Z721,(R (R Z1495 u95 95) u125 125),(R (R u117 Z2751 117) u125 125),Z3964⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4066,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u82 Z909 82),(R u98 Z1827 98),Z3319⟩,⟨(R u1 Z423 1),Z1185,(R u98 Z2151 98),Z3641⟩,⟨Z615,(R (R Z1392 u95 95) u123 123),Z2371,Z3904⟩,⟨(R (R Z775 u95 95) u111 111),Z1530,Z2912,Z3983⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4012,(R u65 Z27 65),(R u65 Z27 65)⟩,Z795,(R (R Z1629 u31 31) u64 64),Z3003⟩,⟨⟨(R Z296 u66 66),(R Z4096 u120 120),(R Z296 u66 66),(R Z296 u66 66)⟩,(R u18 Z985 18),(R u34 Z1922 34),Z3446⟩,⟨(R Z510 u66 66),Z1260,Z2242,Z3764⟩,⟨Z658,Z1427,(R u34 (R u18 Z2551 18) 34),(R Z3928 u103 103)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4032 u87 87),(R u65 Z117 65),(R u65 Z117 65)⟩,Z817,(R u34 (R u1 Z1669 1) 34),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨(R (R Z350 u87 87) u103 103),(R Z4135 u115 115),(R (R Z350 u87 87) u103 103),(R (R Z350 u87 87) u103 103)⟩,(R u117 Z1058 117),Z2011,Z3524⟩,⟨(R u107 Z548 107),(R u18 Z1297 18),Z2275,Z3830⟩,⟨Z702,(R u61 Z1454 61),Z2693,Z3948⟩⟩,⟨⟨⟨Z184,Z4051,Z184,Z184⟩,(R u18 (R u1 Z840 1) 18),Z1746,Z3220⟩,⟨⟨Z395,(R Z4157 u115 115),Z395,Z395⟩,(R u82 Z1114 82),(R u107 Z2093 107),Z3602⟩,⟨Z594,Z1337,(R u109 Z2357 109),Z3872⟩,⟨Z735,(R (R Z1499 u95 95) u125 125),(R Z2778 u53 53),Z3968⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4072,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 (R Z916 u66 66) 82),(R u98 Z1837 98),Z3325⟩,⟨(R u65 Z440 65),Z1190,(R u98 Z2158 98),Z3670⟩,⟨Z619,Z1397,Z2435,Z3911⟩,⟨Z779,Z1535,Z2947,Z3987⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4017 u87 87),(R u65 Z31 65),(R u65 Z31 65)⟩,Z805,Z1644,Z3015⟩,⟨⟨Z308,Z4100,Z308,Z308⟩,(R u82 Z1000 82),(R u98 Z1937 98),Z3464⟩,⟨Z518,Z1268,(R u107 Z2254 107),Z3773⟩,⟨(R u109 Z664 109),Z1432,(R u98 (R u82 Z2577 82) 98),(R Z3934 u115 115)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4036,(R u65 Z127 65),(R u65 Z127 65)⟩,Z821,(R u98 (R u65 Z1695 65) 98),(R u63 (R u61 Z3125 61) 63)⟩,⟨⟨Z374,Z4140,Z374,Z374⟩,Z1076,Z2019,Z3542⟩,⟨Z555,(R u18 Z1306 18),(R u109 Z2320 109),Z3849⟩,⟨Z709,(R u61 Z1466 61),(R u119 (R u117 Z2729 117) 119),(R Z3955 u115 115)⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4057,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 (R u65 Z866 65) 82),(R u107 Z1781 107),(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z402,Z4165,Z402,Z402⟩,Z1126,(R u107 Z2106 107),Z3616⟩,⟨Z604,(R (R Z1366 u31 31) u59 59),(R u109 Z2362 109),Z3895⟩,⟨(R (R Z750 u31 31) u47 47),Z1510,Z2799,Z3974⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4077,(R u65 Z238 65),(R u65 Z238 65)⟩,Z934,(R u98 Z1841 98),Z3335⟩,⟨(R u65 Z447 65),Z1200,(R u107 Z2198 107),Z3686⟩,⟨(R Z644 u45 45),Z1404,(R (R Z2460 u47 47) u64 64),Z3916⟩,⟨Z783,Z1540,(R (R Z2961 u123 123) u125 125),Z3991⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R Z4021 u87 87),(R u1 Z89 1),(R u1 Z89 1)⟩,Z809,(R (R Z1654 u95 95) u128 128),Z3091⟩,⟨⟨Z315,(R Z4106 u103 103),Z315,Z315⟩,(R u82 Z1010 82),(R u98 Z1944 98),Z3489⟩,⟨Z539,Z1280,(R u107 Z2258 107),Z3791⟩,⟨Z680,Z1438,(R (R Z2615 u55 55) u59 59),Z3939⟩⟩,⟨⟨⟨Z139,Z4042,Z139,Z139⟩,Z825,(R u98 Z1731 98),Z3177⟩,⟨⟨Z382,Z4147,Z382,Z382⟩,(R u18 Z1083 18),Z2028,Z3566⟩,⟨Z559,(R u82 Z1322 82),(R (R (R u109 Z2326 109) u111 111) u125 125),Z3861⟩,⟨Z716,Z1479,(R u119 (R u117 Z2738 117) 119),Z3960⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4062,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z902 82),(R u34 Z1813 34),(R Z3228 u125 125)⟩,⟨(R u1 Z411 1),(R (R Z1154 u31 31) u55 55),(R u34 Z2134 34),Z3620⟩,⟨Z611,Z1381,Z2367,(R Z3900 u87 87)⟩,⟨(R Z771 u95 95),Z1525,(R (R Z2880 u55 55) u64 64),Z3979⟩⟩,⟨⟨⟨Z262,Z4085,Z262,Z262⟩,Z951,(R (R Z1877 u45 45) u53 53),Z3352⟩,⟨Z455,(R (R Z1230 u87 87) u120 120),(R (R (R u107 Z2219 107) u111 111) u123 123),Z3745⟩,⟨(R u109 Z648 109),Z1412,(R (R Z2482 u111 111) u128 128),Z3920⟩,⟨Z787,Z1546,Z2969,Z4000⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z4009 u120 120),(R u65 Z24 65),(R u65 Z24 65)⟩,Z792,Z1606,Z2995⟩,⟨⟨Z287,(R Z4091 u115 115),Z287,Z287⟩,(R u18 Z973 18),(R u34 Z1910 34),Z3434⟩,⟨Z497,Z1247,Z2236,Z3761⟩,⟨(R u109 Z654 109),Z1424,Z2488,Z3925⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4028 u87 87) u115 115),(R u1 Z102 1),(R u1 Z102 1)⟩,Z814,(R u34 (R u1 Z1663 1) 34),Z3112⟩,⟨⟨Z328,(R Z4112 u103 103),Z328,Z328⟩,Z1037,(R (R Z1982 u47 47) u55 55),Z3498⟩,⟨(R u107 Z545 107),Z1288,Z2266,Z3826⟩,⟨Z697,Z1444,Z2652,Z3945⟩⟩,⟨⟨⟨Z175,Z4048,Z175,Z175⟩,(R u18 (R u1 Z833 1) 18),(R u98 Z1739 98),(R u61 Z3186 61)⟩,⟨⟨Z388,(R (R Z4154 u115 115) u120 120),Z388,Z388⟩,(R u82 Z1107 82),(R (R Z2060 u103 103) u120 120),Z3579⟩,⟨Z588,(R u82 Z1331 82),Z2345,Z3868⟩,⟨Z722,(R (R Z1496 u95 95) u125 125),Z2753,Z3965⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4067 u103 103),(R u65 Z221 65),(R u65 Z221 65)⟩,(R u82 Z910 82),(R u98 Z1828 98),Z3321⟩,⟨(R u1 Z424 1),Z1186,(R u98 Z2152 98),Z3642⟩,⟨Z616,(R (R Z1393 u95 95) u123 123),Z2374,Z3905⟩,⟨(R (R Z776 u95 95) u111 111),Z1532,(R u61 Z2917 61),Z3984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4014,(R u65 Z28 65),(R u65 Z28 65)⟩,Z796,(R (R Z1630 u31 31) u64 64),Z3004⟩,⟨⟨(R Z298 u66 66),Z4097,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u82 Z997 82),(R u34 Z1923 34),Z3458⟩,⟨(R Z511 u66 66),Z1262,(R u107 Z2250 107),Z3765⟩,⟨(R u109 Z659 109),Z1428,(R u34 (R u18 Z2557 18) 34),Z3931⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4033 u87 87),(R u65 Z118 65),(R u65 Z118 65)⟩,Z818,(R u98 (R u65 Z1689 65) 98),(R (R Z3120 u123 123) u128 128)⟩,⟨⟨(R (R Z351 u87 87) u103 103),(R Z4137 u120 120),(R (R Z351 u87 87) u103 103),(R (R Z351 u87 87) u103 103)⟩,(R u117 Z1059 117),Z2013,Z3536⟩,⟨Z550,(R u18 Z1299 18),(R u109 Z2307 109),Z3831⟩,⟨Z703,(R u61 Z1456 61),(R (R Z2695 u115 115) u120 120),(R Z3949 u103 103)⟩⟩,⟨⟨⟨Z185,Z4052,Z185,Z185⟩,(R u82 (R u65 Z859 65) 82),Z1752,Z3221⟩,⟨⟨Z399,(R Z4162 u120 120),Z399,Z399⟩,(R u82 Z1115 82),(R u107 Z2094 107),Z3613⟩,⟨Z595,Z1341,(R u109 Z2358 109),Z3874⟩,⟨(R (R Z747 u31 31) u47 47),Z1500,(R u117 Z2787 117),(R Z3969 u103 103)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4073 u115 115),(R u65 Z232 65),(R u65 Z232 65)⟩,Z917,(R u98 Z1838 98),Z3327⟩,⟨(R u65 Z441 65),Z1191,(R u98 Z2160 98),Z3680⟩,⟨Z620,Z1400,(R (R Z2456 u47 47) u64 64),(R Z3912 u115 115)⟩,⟨Z780,Z1536,Z2948,Z3988⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4018 u87 87),(R u65 Z32 65),(R u65 Z32 65)⟩,Z806,Z1646,Z3016⟩,⟨⟨Z309,Z4101,Z309,Z309⟩,(R u82 Z1007 82),(R u98 Z1938 98),Z3465⟩,⟨Z520,Z1273,(R u107 Z2255 107),Z3774⟩,⟨Z665,Z1433,(R u98 (R u82 Z2583 82) 98),(R Z3936 u120 120)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4037,(R u65 Z128 65),(R u65 Z128 65)⟩,Z822,(R u34 Z1723 34),(R u63 (R u61 Z3128 61) 63)⟩,⟨⟨Z377,(R Z4141 u115 115),Z377,Z377⟩,(R u18 Z1077 18),Z2020,Z3543⟩,⟨(R u107 Z556 107),Z1311,(R (R (R u109 Z2323 109) u111 111) u125 125),Z3854⟩,⟨Z713,(R u61 Z1467 61),(R u119 (R u117 Z2730 117) 119),(R Z3957 u120 120)⟩⟩,⟨⟨⟨Z194,Z4058,Z194,Z194⟩,(R u18 Z890 18),(R (R Z1795 u103 103) u115 115),(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z404,Z4166,Z404,Z404⟩,Z1130,(R u109 Z2109 109),Z3617⟩,⟨Z605,(R (R Z1367 u31 31) u59 59),(R u109 Z2363 109),Z3896⟩,⟨Z751,Z1512,(R Z2805 u120 120),(R Z3975 u115 115)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4078,(R u65 Z239 65),(R u65 Z239 65)⟩,Z935,Z1850,Z3337⟩,⟨(R u65 Z449 65),Z1202,(R u107 Z2200 107),Z3688⟩,⟨Z645,Z1406,Z2472,Z3917⟩,⟨Z784,Z1541,(R (R Z2964 u123 123) u125 125),Z3992⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R (R Z4022 u87 87) u103 103),(R u1 Z91 1),(R u1 Z91 1)⟩,Z810,(R (R Z1655 u95 95) u128 128),(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z317,(R Z4107 u103 103),Z317,Z317⟩,(R u82 Z1011 82),(R u98 Z1948 98),Z3491⟩,⟨Z541,Z1282,(R u107 Z2259 107),Z3792⟩,⟨Z681,Z1439,(R (R Z2616 u55 55) u59 59),Z3940⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4043,(R Z165 u2 2),(R Z165 u2 2)⟩,Z826,(R u98 Z1732 98),(R u61 Z3182 61)⟩,⟨⟨Z383,Z4148,Z383,Z383⟩,(R u18 Z1087 18),Z2031,Z3572⟩,⟨Z565,(R u82 Z1323 82),(R (R (R u109 Z2328 109) u111 111) u125 125),Z3863⟩,⟨Z718,Z1481,(R u119 (R u117 Z2739 117) 119),Z3961⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4063,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z903 82),(R u34 Z1814 34),(R Z3229 u128 128)⟩,⟨(R u1 Z414 1),(R (R Z1155 u31 31) u55 55),Z2140,Z3632⟩,⟨Z612,(R (R Z1389 u95 95) u123 123),Z2368,Z3901⟩,⟨(R Z772 u111 111),Z1527,(R (R Z2881 u55 55) u64 64),Z3980⟩⟩,⟨⟨⟨Z275,Z4086,Z275,Z275⟩,(R (R Z965 u87 87) u115 115),(R u117 (R u109 Z1886 109) 117),Z3359⟩,⟨Z471,(R (R Z1231 u87 87) u120 120),(R (R (R u107 Z2221 107) u111 111) u123 123),Z3756⟩,⟨Z650,Z1413,(R (R Z2484 u111 111) u128 128),Z3921⟩,⟨Z788,Z1547,Z2977,Z4003⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
