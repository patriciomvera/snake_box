import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2577049 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 16107307024) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 18143888220177) (lf 1441187618644951072) (lf 127008761233574)) (node (node (lf 95118293049483) (lf 12885426211) (lf 95118293049483) (lf 95118293049483)) (lf 1342096881098178570) (lf 6241787981) (lf 136905641320661)) (node (node (lf 86321931657363) (lf 16107651130) (lf 86321931657363) (lf 86321931657363)) (lf 63225610018867) (lf 14832836821) (lf 3522841)) (node (node (lf 32437673615379) (lf 1917029) (lf 32437673615379) (lf 32437673615379)) (lf 106115288719513) (lf 53332555817045) (lf 3440987))) (node (node (node (lf 4765048839) (lf 15436283928) (lf 4765048839) (lf 4765048839)) (lf 1368227) (lf 1859779) (lf 130307900334251)) (node (node (lf 87420906365067) (lf 1966115) (lf 87420906365067) (lf 87420906365067)) (lf 4094042157) (lf 663623) (lf 136905574121688)) (node (node (lf 30238650327047) (lf 138551351017536) (lf 30238650327047) (lf 30238650327047)) (lf 3825639475) (lf 118761685926086) (lf 3162407)) (node (node (lf 120407194820747) (lf 16644915320) (lf 120407194820747) (lf 120407194820747)) (lf 9150449853405433495704) (lf 139103053766861) (lf 3342691))) (node (node (node (lf 110511187370119) (lf 15369207836) (lf 110511187370119) (lf 110511187370119)) (lf 1026919682631073954) (lf 127008023060679) (lf 132507057856721)) (node (node (lf 97316511015049) (lf 1876142) (lf 97316511015049) (lf 97316511015049)) (lf 96218744414351) (lf 123709085524113) (lf 2072701)) (node (node (lf 100615985488007) (lf 16643981379) (lf 100615985488007) (lf 100615985488007)) (lf 11437233557518980268054) (lf 66526963769417) (lf 3277113)) (node (lf 103914386137229) (lf 35738222026781) (lf 1585320401323098192) (lf 3342709))) (node (node (node (lf 9597722763) (lf 119857371365406) (lf 9597722763) (lf 9597722763)) (lf 7046766631) (lf 15638077641) (lf 134706483716307)) (node (node (lf 5570256915) (lf 15436529718) (lf 5570256915) (lf 5570256915)) (lf 106114751783057) (lf 133605361377491) (lf 3260675)) (node (node (lf 101715094462601) (lf 15369715802) (lf 101715094462601) (lf 101715094462601)) (lf 35737953558569) (lf 123709622395033) (lf 3227973)) (node (lf 87421510402190) (lf 106115557138589) (lf 827491) (lf 3383707)))) (node (node (node (node (lf 1597575) (lf 85772107743256) (lf 1597575) (lf 1597575)) (lf 53328528777233) (lf 12953551032) (lf 136905372803303)) (node (node (lf 112711552868493) (lf 1597603) (lf 112711552868493) (lf 112711552868493)) (lf 102816082649227) (lf 7315496973) (lf 136905641074869)) (node (node (lf 117108525703317) (lf 12885450816) (lf 117108525703317) (lf 117108525703317)) (lf 92487031301390908245950482) (lf 14832803989) (lf 3359007)) (node (node (lf 50031738707987) (lf 16242221170) (lf 50031738707987) (lf 50031738707987)) (lf 136901614297241) (lf 68725718605909) (lf 3318163))) (node (node (node (lf 10134610055) (lf 136349643374616) (lf 10134610055) (lf 10134610055)) (lf 368681) (lf 1679555) (lf 1062978719843958954)) (node (node (lf 96217938927759) (lf 16644333688) (lf 96217938927759) (lf 96217938927759)) (lf 11879686315) (lf 614415) (lf 1121530463204868280)) (node (node (lf 87421443301523) (lf 14631329882) (lf 87421443301523) (lf 87421443301523)) (lf 93091568025198314593337364) (lf 118761685827734) (lf 3309867)) (node (node (lf 8043618171440365453450) (lf 16913399932) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 1414163272303001626) (lf 139103322218701) (lf 3178861))) (node (node (node (lf 110512261243017) (lf 133051376877596) (lf 110512261243017) (lf 110512261243017)) (lf 96218610196615) (lf 1035937878814244998) (lf 132506990739632)) (node (node (lf 114910844559501) (lf 16241770610) (lf 114910844559501) (lf 114910844559501)) (lf 96768768655502) (lf 1008921229187940496) (lf 1711436585126035516)) (node (node (lf 6715326495144419672198) (lf 119861129461846) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 1396146124410372118) (lf 136903762043093) (lf 3440955)) (node (lf 990878240020267148) (lf 68723570860077) (lf 123709890961617) (lf 3424633))) (node (node (node (lf 10403045515) (lf 15436333086) (lf 10403045515) (lf 10403045515)) (lf 11879653543) (lf 15638012041) (lf 1099011914909499570)) (node (node (lf 12013707411) (lf 136351656640566) (lf 12013707411) (lf 12013707411)) (lf 132504104607917) (lf 8929188018558074372242) (lf 3416479)) (node (node (lf 119309428007061) (lf 133055537627226) (lf 119309428007061) (lf 119309428007061)) (lf 66524279136281) (lf 9150562459341049888920) (lf 3424585)) (node (lf 10671538318) (lf 139101174472861) (lf 1876195) (lf 10939924496)))) (node (node (node (node (lf 1335443) (lf 100065759117336) (lf 1335443) (lf 1335443)) (lf 53330676293657) (lf 1597507) (lf 136904835915945)) (node (node (lf 1171471) (lf 14631067738) (lf 1171471) (lf 1171471)) (lf 8633913991695816810658) (lf 14832771277) (lf 9298276040562678857908)) (node (node (lf 1237015) (lf 123158187999296) (lf 1237015) (lf 1237015)) (lf 102816485367955) (lf 1540279456911474758) (lf 3490079)) (node (node (lf 102815008792731) (lf 16913309820) (lf 102815008792731) (lf 102815008792731)) (lf 106115288604825) (lf 68725987057741) (lf 3490145))) (node (node (node (lf 13355901063) (lf 11678220316) (lf 13355901063) (lf 13355901063)) (lf 1417379) (lf 1876169) (lf 139104396091627)) (node (node (lf 783705509597364358) (lf 12483674170) (lf 783705509597364358) (lf 783705509597364358)) (lf 12685025453) (lf 6510223437) (lf 2072763)) (node (node (lf 100615985504407) (lf 1884227) (lf 100615985504407) (lf 100615985504407)) (lf 16443154611) (lf 66526426882133) (lf 3277107)) (node (lf 51129505521691) (lf 103916399583387) (lf 139103053652125) (lf 3285391))) (node (node (node (lf 1006739467) (lf 10940039198) (lf 1006739467) (lf 1006739467)) (lf 127005875364007) (lf 7047094345) (lf 1085497268139327664)) (node (node (lf 936845489248256136) (lf 105565330604086) (lf 936845489248256136) (lf 936845489248256136)) (lf 35737416572945) (lf 63227757764691) (lf 16980484285)) (node (node (lf 1253401) (lf 15436791894) (lf 1253401) (lf 1253401)) (lf 101167352135846) (lf 123709622509721) (lf 3375425)) (node (lf 990895282651824268) (lf 68723839311901) (lf 15101264080) (lf 3187075))) (node (node (node (lf 13624369291) (lf 136350046027806) (lf 13624369291) (lf 13624369291)) (lf 12416589993) (lf 6107521035) (lf 66528306159669)) (node (node (lf 14161207443) (lf 13087752250) (lf 14161207443) (lf 14161207443)) (lf 132503030800529) (lf 7852433491) (lf 3383707)) (node (node (lf 972878684850667656) (lf 15369764960) (lf 972878684850667656) (lf 972878684850667656)) (lf 66524816023593) (lf 51133398278171) (lf 3162451)) (node (lf 35736342749213) (lf 9298023808194401697948) (lf 128108608643271) (lf 105562780467216)))) (node (node (node (node (lf 2617368583) (lf 117657945423896) (lf 2617368583) (lf 2617368583)) (lf 319523) (lf 811075) (lf 8855486620552901755048)) (node (node (lf 1140973575) (lf 1884195) (lf 1140973575) (lf 1140973575)) (lf 3288703019) (lf 14832738445) (lf 1693419988130267192)) (node (node (lf 30238247673863) (lf 15705047104) (lf 30238247673863) (lf 30238247673863)) (lf 8929043885775664726162) (lf 119311441748167) (lf 3195173)) (node (node (lf 120409073885339) (lf 16644882552) (lf 120409073885339) (lf 120409073885339)) (lf 7084382990303170461848) (lf 123709890977997) (lf 3195235))) (node (node (node (lf 40134926016521) (lf 13087506460) (lf 40134926016521) (lf 40134926016521)) (lf 1876137) (lf 1026937276964864194) (lf 139104396091565)) (node (node (lf 82209907429036952849072136) (lf 14362722390) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 15906349229) (lf 132506252353741) (lf 1925339)) (node (node (lf 118209782161559) (lf 1966147) (lf 118209782161559) (lf 118209782161559)) (lf 12685058197) (lf 66526426882121) (lf 3424567)) (node (lf 103914386186389) (lf 846779546229620890) (lf 9298154428528259072156) (lf 3424627))) (node (node (node (lf 5033287691) (lf 105563719991326) (lf 5033287691) (lf 5033287691)) (lf 8486322021408760414342) (lf 14564270279) (lf 1666395641519816754)) (node (node (lf 1812127763) (lf 119858981978166) (lf 1812127763) (lf 1812127763)) (lf 132503030849709) (lf 102157552558725185994768402) (lf 1139544861982818492)) (node (node (lf 84628054252196339615170568) (lf 136353804124246) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 1515577) (lf 136904298930389) (lf 3522881)) (node (lf 1288047087694594062) (lf 139101174472891) (lf 133606435250403) (lf 3416479))) (node (node (node (lf 42333143965709) (lf 12214255651) (lf 42333143965709) (lf 42333143965709)) (lf 15637881001) (lf 1053962173196812426) (lf 68727597867061)) (node (node (lf 7748434236364146507923) (lf 12483076154) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 8855234388183685070992) (lf 14564368595) (lf 3277077)) (node (node (lf 50029859676187) (lf 133055940280416) (lf 50029859676187) (lf 50029859676187)) (lf 106115288719541) (lf 1558295504352788506) (lf 3490135)) (node (lf 53328528793625) (lf 35738222010417) (lf 127558852821190) (lf 123154966773776))))) (node (node (node (node (node (lf 1138823) (lf 133050571571216) (lf 1138823) (lf 1138823)) (lf 35736342732825) (lf 106115557171377) (lf 1908841)) (node (node (lf 112710479093899) (lf 12886237248) (lf 112710479093899) (lf 112710479093899)) (lf 102816082665643) (lf 7315529805) (lf 136905641320629)) (node (node (lf 117108257235091) (lf 133053390143546) (lf 117108257235091) (lf 117108257235091)) (lf 32439284424723) (lf 16443449557) (lf 3391773)) (node (node (lf 32437673615371) (lf 1917157) (lf 32437673615371) (lf 32437673615371)) (lf 136902151184567) (lf 53332555817037) (lf 3490139))) (node (node (node (lf 9597689991) (lf 15704719384) (lf 9597689991) (lf 9597689991)) (lf 1400995) (lf 630857) (lf 15906726059)) (node (node (lf 96216999387275) (lf 1966243) (lf 96216999387275) (lf 96216999387275)) (lf 7315267629) (lf 5436399631) (lf 136905574121656)) (node (node (lf 47832447049751) (lf 14362001475) (lf 47832447049751) (lf 47832447049751)) (lf 4094074931) (lf 972895731106496662) (lf 3211559)) (node (node (lf 120409073901723) (lf 16913350780) (lf 120409073901723) (lf 120409073901723)) (lf 9150449853405299277976) (lf 139103053766813) (lf 3211625))) (node (node (node (lf 92919001391241) (lf 15436316700) (lf 92919001391241) (lf 92919001391241)) (lf 1368103) (lf 118210990497927) (lf 132507057856689)) (node (node (lf 114908697059465) (lf 1884334) (lf 114908697059465) (lf 114908697059465)) (lf 96768768688294) (lf 132505178546321) (lf 1711436585663037532)) (node (node (lf 118208171532423) (lf 16644595832) (lf 118208171532423) (lf 118208171532423)) (lf 1396146674501828646) (lf 66526963769369) (lf 3326265)) (node (lf 121506572181645) (lf 68723839311931) (lf 1585320401323098144) (lf 3252619))) (node (node (node (lf 10403029131) (lf 123155906297886) (lf 10403029131) (lf 10403029131)) (lf 3825606697) (lf 14027399305) (lf 134706483585203)) (node (node (lf 5570453523) (lf 15704965174) (lf 5570453523) (lf 5570453523)) (lf 132504104607919) (lf 120410953375891) (lf 3293443)) (node (node (lf 119309428007063) (lf 15436824666) (lf 119309428007063) (lf 119309428007063)) (lf 35737953558553) (lf 136904298930329) (lf 3260741)) (node (lf 87421510402190) (lf 139101174472885) (lf 860261) (lf 83572547584016)))) (node (node (node (node (lf 1204363) (lf 86871619387416) (lf 1204363) (lf 1204363)) (lf 53330676293661) (lf 12953551024) (lf 132506789404873)) (node (node (lf 112711552966797) (lf 14362001443) (lf 112711552966797) (lf 112711552966797)) (lf 129205167055019) (lf 14027432139) (lf 9298276040563618513108)) (node (node (lf 117110136348821) (lf 13087801408) (lf 117110136348821) (lf 117110136348821)) (lf 102816619602099) (lf 16443416725) (lf 3408159)) (node (node (lf 50031738707979) (lf 16643981413) (lf 50031738707979) (lf 50031738707979)) (lf 106115288703129) (lf 68725718605901) (lf 3375457))) (node (node (node (lf 11208351879) (lf 138548666662936) (lf 11208351879) (lf 11208351879)) (lf 434221) (lf 1745091) (lf 1941613)) (node (node (lf 96217938911371) (lf 16912449571) (lf 96217938911371) (lf 96217938911371)) (lf 12684992683) (lf 581647) (lf 2072819)) (node (node (lf 100615582834835) (lf 15033172035) (lf 100615582834835) (lf 100615582834835)) (lf 12416622771) (lf 118211594469526) (lf 3326251)) (node (node (lf 8043618172539877081226) (lf 136355683172466) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 1414163272302936090) (lf 123709890863261) (lf 3244397))) (node (node (node (lf 900812294115631238) (lf 136349911810076) (lf 900812294115631238) (lf 900812294115631238)) (lf 127005338443943) (lf 5436416071) (lf 1085497268139327664)) (node (node (lf 792713258540826760) (lf 16644423800) (lf 792713258540826760) (lf 792713258540826760)) (lf 96218677297294) (lf 1080978823225868432) (lf 16980549869)) (node (node (lf 7895918115861830975622) (lf 123159664394326) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 101717107957911) (lf 119311441764505) (lf 3506491)) (node (lf 990895282651873428) (lf 68723570860061) (lf 123709823844560) (lf 3449251))) (node (node (node (lf 11476787339) (lf 15704768542) (lf 11476787339) (lf 11476787339)) (lf 12416524455) (lf 8560262142083443769480) (lf 2007157)) (node (node (lf 14161191059) (lf 138550679928886) (lf 14161191059) (lf 14161191059)) (lf 132503030833297) (lf 8929206032956583854226) (lf 3449251)) (node (node (lf 828746454143238280) (lf 136354072559706) (lf 828746454143238280) (lf 828746454143238280)) (lf 35737953542169) (lf 9150593986187708924056) (lf 3359055)) (node (lf 87421510402190) (lf 139100905971869) (lf 1908965) (lf 11678122000)))) (node (node (node (node (lf 1597587) (lf 102264782405656) (lf 1597587) (lf 1597587)) (lf 53330676293649) (lf 581699) (lf 136905372803273)) (node (node (lf 17043571204107) (lf 15033172003) (lf 17043571204107) (lf 17043571204107)) (lf 8633859947400709554314) (lf 15906513101) (lf 2039929)) (node (node (lf 47830433718291) (lf 12885729344) (lf 47830433718291) (lf 47830433718291)) (lf 102816619585683) (lf 1540279456911474710) (lf 3522847)) (node (node (lf 120407194837147) (lf 1917158) (lf 120407194837147) (lf 120407194837147)) (lf 136902151184553) (lf 68725987057693) (lf 3514795))) (node (node (node (lf 13356032135) (lf 100066027552796) (lf 13356032135) (lf 13356032135)) (lf 1482915) (lf 1745101) (lf 132507057873101)) (node (node (lf 783713206178758790) (lf 12886327360) (lf 783713206178758790) (lf 783713206178758790)) (lf 11879686285) (lf 6510223433) (lf 1990891)) (node (node (lf 118208171548823) (lf 1884355) (lf 118208171548823) (lf 118208171548823)) (lf 12685090997) (lf 53332287348809) (lf 3391797)) (node (lf 85837127663781805736280084) (lf 12685107371) (lf 9298167940976811344076) (lf 3482023))) (node (node (node (lf 1812045835) (lf 11678236702) (lf 1812045835) (lf 1812045835)) (lf 127005338427527) (lf 7047159881) (lf 1990771)) (node (node (lf 936845489248239752) (lf 12214362166) (lf 936845489248239752) (lf 936845489248239752)) (lf 1369121227708629008) (lf 63228026200147) (lf 16980353213)) (node (node (lf 48932092911641) (lf 15705227350) (lf 48932092911641) (lf 48932092911641)) (lf 101167352135830) (lf 136903762043081) (lf 3408193)) (node (lf 1302559) (lf 106115557187765) (lf 123709823844560) (lf 3219847))) (node (node (node (lf 13624500363) (lf 138549069316126) (lf 13624500363) (lf 13624500363)) (lf 11879653513) (lf 120410282221707) (lf 68727329415253)) (node (node (lf 12013756563) (lf 117660227125306) (lf 12013756563) (lf 12013756563)) (lf 132504104607889) (lf 6241853525) (lf 3522833)) (node (node (lf 972878684850651272) (lf 15436873824) (lf 972878684850651272) (lf 972878684850651272)) (lf 66524816023577) (lf 1558296054712647754) (lf 3359063)) (node (lf 53328528793629) (lf 9298023808194401632412) (lf 128108608643239) (lf 13087408144)))) (node (node (node (node (lf 4764852231) (lf 119856968712216) (lf 4764852231) (lf 4764852231)) (lf 352291) (lf 1630403) (lf 9150634525732254580904)) (node (node (lf 2080514063) (lf 1884323) (lf 2080514063) (lf 2080514063)) (lf 4094009387) (lf 15906480269) (lf 1693419988130136120)) (node (node (lf 47832447000599) (lf 16107700288) (lf 47832447000599) (lf 47832447000599)) (lf 8929061900174174208146) (lf 119311441748119) (lf 3227941)) (node (node (lf 102815008776339) (lf 16913318012) (lf 102815008776339) (lf 102815008776339)) (lf 9150449853405433594024) (lf 139103322218715) (lf 3228003))) (node (node (node (lf 40134926082057) (lf 117658213859356) (lf 40134926082057) (lf 40134926082057)) (lf 1482925) (lf 1630279) (lf 132507057627309)) (node (node (lf 79724190736521) (lf 14631157850) (lf 79724190736521) (lf 79724190736521)) (lf 8707709976289488486540) (lf 123709085556881) (lf 1925307)) (node (node (lf 100615985488019) (lf 1966275) (lf 100615985488019) (lf 100615985488019)) (lf 16443220149) (lf 66526426882073) (lf 3506487)) (node (lf 121506572230805) (lf 1548349) (lf 1843297) (lf 3506547))) (node (node (node (lf 2885902347) (lf 10603749406) (lf 2885902347) (lf 2885902347)) (lf 1384489) (lf 15638012103) (lf 1666395641519685682)) (node (node (lf 3422740499) (lf 123157516910646) (lf 3422740499) (lf 3422740499)) (lf 106114751783081) (lf 120410953392339) (lf 3162371)) (node (node (lf 84122774184073) (lf 138552827412566) (lf 84122774184073) (lf 84122774184073)) (lf 35737953558581) (lf 123709622493337) (lf 3547567)) (node (lf 1288047087694561294) (lf 103916399665309) (lf 8634112179769926238370) (lf 3441021))) (node (node (node (lf 86321394720907) (lf 12215148598) (lf 86321394720907) (lf 86321394720907)) (lf 15637749897) (lf 1679437) (lf 112434528969722038816768052)) (node (node (lf 1220629) (lf 15369453626) (lf 1220629) (lf 1220629)) (lf 8855301943827363070096) (lf 14832804051) (lf 3211543)) (node (node (lf 32437539397651) (lf 136354475212896) (lf 32437539397651) (lf 32437539397651)) (lf 101717107974297) (lf 121510733439131) (lf 3539287)) (node (lf 35736342749201) (lf 1441187618913452080) (lf 127558852821158) (lf 15369109520))))) (node (node (node (node (node (lf 1204359) (lf 136349106503696) (lf 1204359) (lf 1204359)) (lf 53328528777241) (lf 106115490054320) (lf 66527500509225)) (node (node (lf 95118293082253) (lf 1597475) (lf 95118293082253) (lf 95118293082253)) (lf 96218878664843) (lf 5436448781) (lf 139104933028053)) (node (node (lf 99516339626131) (lf 136351925076026) (lf 99516339626131) (lf 99516339626131)) (lf 63225878470707) (lf 14564368533) (lf 3490077)) (node (node (lf 50029859659787) (lf 1966181) (lf 50029859659787) (lf 50029859659787)) (lf 101717107875993) (lf 68725987057755) (lf 3539291))) (node (node (node (lf 10134560903) (lf 16107372568) (lf 10134560903) (lf 10134560903)) (lf 1466531) (lf 11953940565911115726914) (lf 130307900137643)) (node (node (lf 87420906365063) (lf 16241279011) (lf 87420906365063) (lf 87420906365063)) (lf 7315365933) (lf 663567) (lf 136905573990584)) (node (node (lf 47832446984199) (lf 14362894422) (lf 47832446984199) (lf 47832446984199)) (lf 4094107701) (lf 118761685926038) (lf 3309863)) (node (node (lf 8043618172539944263826) (lf 16242311282) (lf 8043618172539944263826) (lf 8043618172539944263826)) (lf 1531963) (lf 139103322218709) (lf 3309929))) (node (node (node (lf 110511187435657) (lf 15704752156) (lf 110511187435657) (lf 110511187435657)) (lf 1324080283297005574) (lf 127008023044231) (lf 132506789224625)) (node (node (lf 114910844559503) (lf 1917102) (lf 114910844559503) (lf 114910844559503)) (lf 792729753094504590) (lf 132506252353681) (lf 1711436585663037500)) (node (node (lf 118209782210711) (lf 16912449603) (lf 118209782210711) (lf 118209782210711)) (lf 1396146674501828630) (lf 66526426767385) (lf 3359035)) (node (lf 121508719730837) (lf 33539064504349) (lf 1585320401323032608) (lf 3375481))) (node (node (node (lf 11476770955) (lf 10604027934) (lf 11476770955) (lf 11476770955)) (lf 7046832169) (lf 15638143177) (lf 16309182643)) (node (node (lf 10134659219) (lf 16107618358) (lf 10134659219) (lf 10134659219)) (lf 132503030849681) (lf 133605092909203) (lf 3326211)) (node (node (lf 101715094446217) (lf 15705260122) (lf 101715094446217) (lf 101715094446217)) (lf 66524816023607) (lf 136903761928345) (lf 3293509)) (node (lf 10671571094) (lf 106115557073053) (lf 893029) (lf 85771570872336)))) (node (node (node (node (lf 1335435) (lf 10939990040) (lf 1335435) (lf 1335435)) (lf 35736342700049) (lf 12953518256) (lf 132506789404841)) (node (node (lf 918828891648401546) (lf 14362632278) (lf 918828891648401546) (lf 918828891648401546)) (lf 129204361715851) (lf 14832738507) (lf 9150688575524852891828)) (node (node (lf 954862087250813074) (lf 117660629778496) (lf 954862087250813074) (lf 954862087250813074)) (lf 100617462112403) (lf 1761367) (lf 3440927)) (node (node (lf 87421711769747) (lf 16644874360) (lf 87421711769747) (lf 87421711769747)) (lf 136902151184565) (lf 68725718605853) (lf 3408225))) (node (node (node (lf 13355835527) (lf 86871887822876) (lf 13355835527) (lf 13355835527)) (lf 10773348927599370633250) (lf 1679561) (lf 68726792233005)) (node (node (lf 96217938911367) (lf 16912769148) (lf 96217938911367) (lf 96217938911367)) (lf 11611234445) (lf 1504246260973486094) (lf 2072811)) (node (node (lf 118207768879251) (lf 15033983072) (lf 118207768879251) (lf 118207768879251)) (lf 12685058227) (lf 1777753) (lf 3211569)) (node (node (lf 1286173) (lf 138554706460786) (lf 1286173) (lf 1286173)) (lf 1414162721943142426) (lf 139103322218653) (lf 3309933))) (node (node (node (lf 900812294652502150) (lf 138548935098396) (lf 900812294652502150) (lf 900812294652502150)) (lf 127005875314855) (lf 4899528713) (lf 132506990543024)) (node (node (lf 936828446616682632) (lf 16912859260) (lf 936828446616682632) (lf 936828446616682632)) (lf 1450033) (lf 1728595) (lf 16980549853)) (node (node (lf 7896026202252887867526) (lf 14362124374) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 101717107859607) (lf 123709622509769) (lf 3522875)) (node (lf 990895282651873420) (lf 68723839311925) (lf 15101296856) (lf 3506553))) (node (node (node (lf 13624270987) (lf 16107421726) (lf 13624270987) (lf 13624270987)) (lf 11342766217) (lf 1663051) (lf 68727597867123)) (node (node (lf 10403111059) (lf 105565599039546) (lf 10403111059) (lf 10403111059)) (lf 106114751733905) (lf 1744981) (lf 3514795)) (node (node (lf 972861642219094152) (lf 138553095848026) (lf 972861642219094152) (lf 972861642219094152)) (lf 66524816023605) (lf 1794139) (lf 3457359)) (node (lf 18144022470681) (lf 139100905906333) (lf 1941733) (lf 100065222246416)))) (node (node (node (node (lf 873787397950750854) (lf 105563317338136) (lf 873787397950750854) (lf 873787397950750854)) (lf 87045020344130017658339344) (lf 614467) (lf 136905372803241)) (node (node (lf 1140973579) (lf 15033720928) (lf 1140973579) (lf 1140973579)) (lf 8633913990596238000266) (lf 14027432077) (lf 66528305946681)) (node (node (lf 30238650343447) (lf 15369502784) (lf 30238650343447) (lf 30238650343447)) (lf 133602945163411) (lf 1540279456911376406) (lf 3244321)) (node (node (lf 102814874558611) (lf 1966310) (lf 102814874558611) (lf 102814874558611)) (lf 136902151184537) (lf 105180088500219139439820828) (lf 3539297))) (node (node (node (lf 13745036271623) (lf 102265050841116) (lf 13745036271623) (lf 13745036271623)) (lf 1417385) (lf 1876173) (lf 132507057873069)) (node (node (lf 1187857) (lf 1425475) (lf 1187857) (lf 1187857)) (lf 15906250925) (lf 5436416017) (lf 1990875)) (node (node (lf 100615582834823) (lf 1916995) (lf 100615582834823) (lf 100615582834823)) (lf 12416622741) (lf 66526963769431) (lf 3359031)) (node (lf 85837127663781805736280076) (lf 12550824107) (lf 9298167940976811344028) (lf 3359091))) (node (node (node (lf 2885787659) (lf 100066161770526) (lf 2885787659) (lf 2885787659)) (lf 127005875298439) (lf 99135754527527676485877768) (lf 64329148424243)) (node (node (lf 1204243) (lf 13087719478) (lf 1204243) (lf 1204243)) (lf 106114751783085) (lf 63228026216531) (lf 139104664527037)) (node (node (lf 84628054144109948558278664) (lf 16107880534) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 101167352037526) (lf 119311441666201) (lf 3440961)) (node (lf 18144022454287) (lf 106115557187757) (lf 1859683) (lf 3375485))) (node (node (node (lf 7453250302387237781643) (lf 1425443) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 15637815465) (lf 981896882577490058) (lf 68727329415221)) (node (node (lf 14161240211) (lf 119859250413626) (lf 14161240211) (lf 14161240211)) (lf 7084346957107568115856) (lf 7852466261) (lf 3195157)) (node (node (lf 1269787) (lf 15705309280) (lf 1269787) (lf 1269787)) (lf 66524279021593) (lf 1558296054712647706) (lf 3408215)) (node (lf 18144022437905) (lf 9298010295745849426076) (lf 128108608413863) (lf 117657408552976)))) (node (node (node (node (lf 2617434119) (lf 123155503644696) (lf 2617434119) (lf 2617434119)) (lf 417827) (lf 1663171) (lf 9150666052578913616040)) (node (node (lf 2080497675) (lf 1916963) (lf 2080497675) (lf 2080497675)) (lf 3020251149) (lf 8707854109071898132620) (lf 1693419987324829752)) (node (node (lf 30238650327059) (lf 133053792796736) (lf 30238650327059) (lf 30238650327059)) (lf 8929061901273685835922) (lf 119311441649815) (lf 3309861)) (node (node (lf 120407194820755) (lf 1966314) (lf 120407194820755) (lf 120407194820755)) (lf 9150449853405433594008) (lf 123709890977949) (lf 3260771))) (node (node (node (lf 84122371432583) (lf 119857237147676) (lf 84122371432583) (lf 84122371432583)) (lf 1876141) (lf 5839069255) (lf 9298240007368016167084)) (node (node (lf 97316511015053) (lf 15033811040) (lf 97316511015053) (lf 97316511015053)) (lf 97318524510375) (lf 132505178579089) (lf 1794235)) (node (node (lf 118208171532435) (lf 16241279043) (lf 118208171532435) (lf 118208171532435)) (lf 9002857885867424759956) (lf 66526963769429) (lf 3522871)) (node (lf 103914386186381) (lf 35738222026805) (lf 53332555800609) (lf 3539315))) (node (node (node (lf 5033385995) (lf 13087522846) (lf 5033385995) (lf 5033385995)) (lf 3288670247) (lf 13490512009) (lf 1666395090623021106)) (node (node (lf 5570224147) (lf 12214640694) (lf 5570224147) (lf 5570224147)) (lf 97318524493969) (lf 133605092925651) (lf 3187075)) (node (node (lf 101715094462613) (lf 123159932829786) (lf 101715094462613) (lf 101715094462613)) (lf 31339772813337) (lf 136903762026649) (lf 3178821)) (node (lf 1288046537603203086) (lf 103916399599773) (lf 8929260084949279064226) (lf 3506557))) (node (node (node (lf 95117487743115) (lf 12482723875) (lf 95117487743115) (lf 95117487743115)) (lf 8560118009301034123400) (lf 5436448843) (lf 112434676557187076642734132)) (node (node (lf 29139004497941) (lf 15436562490) (lf 29139004497941) (lf 29139004497941)) (lf 1466419) (lf 16443416787) (lf 3424537)) (node (node (lf 32437539397643) (lf 138553498501216) (lf 32437539397643) (lf 32437539397643)) (lf 136901614297269) (lf 990912328639266970) (lf 3359067)) (node (lf 53328528793617) (lf 1441187618913452064) (lf 1044962122311188646) (lf 15436218384))))) (node (node (node (node (node (lf 1335431) (lf 138548129792016) (lf 1335431) (lf 1335431)) (lf 35736342732817) (lf 106115490054320) (lf 1621353596925313064)) (node (node (lf 112710479126669) (lf 1335363) (lf 112710479126669) (lf 112710479126669)) (lf 129204361732267) (lf 7315628109) (lf 139104933028021)) (node (node (lf 99516339658901) (lf 138550948364346) (lf 99516339658901) (lf 99516339658901)) (lf 92484965266054652776169490) (lf 16443482325) (lf 3522845)) (node (node (lf 50031738740763) (lf 1966309) (lf 50031738740763) (lf 50031738740763)) (lf 136901614297257) (lf 53332555816989) (lf 3244381))) (node (node (node (lf 11208302727) (lf 133051108442136) (lf 11208302727) (lf 11208302727)) (lf 1859747) (lf 1646787) (lf 15772442795)) (node (node (lf 96216999387271) (lf 16241680498) (lf 96216999387271) (lf 96216999387271)) (lf 7315234829) (lf 614471) (lf 136904768684216)) (node (node (lf 84023517546404981246148614) (lf 14630469699) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 7852204085) (lf 972895731106496662) (lf 3244331)) (node (node (lf 8043618172539944263818) (lf 16644964472) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 1414163272303001642) (lf 123709890928797) (lf 3342697))) (node (node (node (lf 110512261177481) (lf 16107405340) (lf 110512261177481) (lf 110512261177481)) (lf 100617059377319) (lf 963880284776317062) (lf 132506990739664)) (node (node (lf 97316510998665) (lf 1966254) (lf 97316510998665) (lf 97316510998665)) (lf 96768768688270) (lf 1080987069898653896) (lf 1711436585662906428)) (node (node (lf 118209782145159) (lf 16913031292) (lf 118209782145159) (lf 118209782145159)) (lf 1396146674501730326) (lf 123709622509781) (lf 3391803)) (node (lf 846763051944411276) (lf 68723570860085) (lf 1585320401054597152) (lf 3408249))) (node (node (node (lf 13624254603) (lf 15369224222) (lf 13624254603) (lf 13624254603)) (lf 7046897705) (lf 14564270217) (lf 133605898215603)) (node (node (lf 10403094675) (lf 133053121708086) (lf 10403094675) (lf 10403094675)) (lf 106114751766673) (lf 8043744303020015894674) (lf 3350935)) (node (node (lf 119307280490633) (lf 16107913306) (lf 119307280490633) (lf 119307280490633)) (lf 66524279136297) (lf 9150593986187843240136) (lf 3342661)) (node (lf 10671571086) (lf 139101174472877) (lf 958565) (lf 86871082516496)))) (node (node (node (node (lf 1597579) (lf 11678187544) (lf 1597579) (lf 1597579)) (lf 53328528744465) (lf 106115490054320) (lf 136904835915977)) (node (node (lf 918828892453707914) (lf 14630469667) (lf 918828892453707914) (lf 918828892453707914)) (lf 6862972516324592599178) (lf 15906480331) (lf 9298262528114529304756)) (node (node (lf 954862087519248530) (lf 119859653066816) (lf 954862087519248530) (lf 954862087519248530)) (lf 133602945179827) (lf 48934106587159) (lf 3473695)) (node (node (lf 87421711769739) (lf 16912449637) (lf 87421711769739) (lf 87421711769739)) (lf 136901614280857) (lf 68725987057749) (lf 3440993))) (node (node (node (lf 11208417415) (lf 10940022812) (lf 11208417415) (lf 11208417415)) (lf 1384611) (lf 1745097) (lf 1639370194458083372)) (node (node (lf 711647915559436422) (lf 12215238710) (lf 711647915559436422) (lf 711647915559436422)) (lf 15906218155) (lf 1712209) (lf 2072795)) (node (node (lf 87421443301511) (lf 1876163) (lf 87421443301511) (lf 87421443301511)) (lf 12148170901) (lf 53332287348821) (lf 3162419)) (node (node (lf 33537319477275) (lf 138555109113976) (lf 33537319477275) (lf 33537319477275)) (lf 12685107379) (lf 139103053717661) (lf 3342701))) (node (node (node (lf 1138699) (lf 10603487262) (lf 1138699) (lf 1138699)) (lf 100617059360903) (lf 5973352521) (lf 132506722107568)) (node (node (lf 936845489248256140) (lf 102266795671606) (lf 936845489248256140) (lf 936845489248256140)) (lf 35737416605713) (lf 50033618231379) (lf 16980484317)) (node (node (lf 7896026205551422750854) (lf 15369683030) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 100617327796375) (lf 136904298930391) (lf 3350935)) (node (lf 8117414155484147122316) (lf 68723839311917) (lf 15101296848) (lf 3539321))) (node (node (node (lf 11476885643) (lf 133051511095326) (lf 11476885643) (lf 11476885643)) (lf 15637749927) (lf 6107537483) (lf 66528306159701)) (node (node (lf 12013723795) (lf 12482797626) (lf 12013723795) (lf 12013723795)) (lf 132504104607913) (lf 6241820755) (lf 3547567)) (node (node (lf 972878684850667668) (lf 15033213024) (lf 972878684850667668) (lf 972878684850667668)) (lf 35737953443865) (lf 51133398278219) (lf 3490127)) (node (lf 18144022470673) (lf 9298023808194401697964) (lf 2007269) (lf 102264245534736)))) (node (node (node (node (lf 1543626759) (lf 13087473688) (lf 1543626759) (lf 1543626759)) (lf 1335331) (lf 680003) (lf 132506789159081)) (node (node (lf 17043571204103) (lf 1876131) (lf 17043571204103) (lf 17043571204103)) (lf 1417261) (lf 15906611405) (lf 1693419988130267224)) (node (node (lf 47830836387863) (lf 15436611648) (lf 47830836387863) (lf 47830836387863)) (lf 6863008549520194945170) (lf 1540278906820018198) (lf 3178789)) (node (node (lf 102814874558603) (lf 16242229362) (lf 102814874558603) (lf 102814874558603)) (lf 136901614182553) (lf 123709890978005) (lf 3162467))) (node (node (node (lf 40133852274697) (lf 105563585773596) (lf 40133852274697) (lf 40133852274697)) (lf 1482921) (lf 1876181) (lf 139104396091597)) (node (node (lf 82209907429036952849072140) (lf 1597614) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 12684992653) (lf 6510223377) (lf 1990843)) (node (node (lf 118207768879239) (lf 1917123) (lf 118207768879239) (lf 118207768879239)) (lf 16443187381) (lf 53332287348761) (lf 3408183)) (node (lf 86322065875085) (lf 12550758555) (lf 9298167940976811278492) (lf 3391859))) (node (node (node (lf 1812062219) (lf 102265185058846) (lf 1812062219) (lf 1812062219)) (lf 6715398561535624495238) (lf 14027399367) (lf 1666395641519816786)) (node (node (lf 1543675923) (lf 117659958689846) (lf 1543675923) (lf 1543675923)) (lf 97318524526737) (lf 63228026183699) (lf 139104664395965)) (node (node (lf 84628054252200188107210772) (lf 133055269191766) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 100617260679318) (lf 136903762043033) (lf 3506497)) (node (lf 1288047087694594070) (lf 106115557187741) (lf 1594329250314862626) (lf 3391869))) (node (node (node (lf 15944059559947) (lf 1425571) (lf 15944059559947) (lf 15944059559947)) (lf 12416524425) (lf 1053954476615417994) (lf 68727597867093)) (node (node (lf 14161436819) (lf 123157785346106) (lf 14161436819) (lf 14161436819)) (lf 8855301943827497320616) (lf 7852433429) (lf 3227925)) (node (node (lf 32437673631771) (lf 16107962464) (lf 32437673631771) (lf 32437673631771)) (lf 94300641436780481642561560) (lf 1558296054712582170) (lf 3424599)) (node (lf 35736342749209) (lf 1581121) (lf 127008828350631) (lf 119856431841296)))) (node (node (node (node (lf 4764917767) (lf 15369175064) (lf 4764917767) (lf 4764917767)) (lf 811043) (lf 1728707) (lf 15906726115)) (node (node (lf 2080497671) (lf 1917091) (lf 2080497671) (lf 2080497671)) (lf 7315234859) (lf 663627) (lf 136904835801273)) (node (node (lf 47832446984211) (lf 136352327729216) (lf 47832446984211) (lf 47832446984211)) (lf 1482805) (lf 118211661586583) (lf 3326245)) (node (node (lf 102815008776331) (lf 16242262130) (lf 102815008776331) (lf 102815008776331)) (lf 9150418326558640242840) (lf 139103053766869) (lf 3309923))) (node (node (node (lf 92919001325703) (lf 123155772080156) (lf 92919001325703) (lf 92919001325703)) (lf 1876149) (lf 5839052807) (lf 9298226494919463764140)) (node (node (lf 114908697059469) (lf 1425509) (lf 114908697059469) (lf 114908697059469)) (lf 97318524477583) (lf 132506252353737) (lf 1135040162709586106)) (node (node (lf 118209782145171) (lf 16241942642) (lf 118209782145171) (lf 118209782145171)) (lf 1499191) (lf 66526426865689) (lf 3211577)) (node (lf 121508719730843) (lf 35738222026797) (lf 53332287299617) (lf 3309941))) (node (node (node (lf 5033517067) (lf 117658348077086) (lf 5033517067) (lf 5033517067)) (lf 3825541159) (lf 14564335817) (lf 16443662547)) (node (node (lf 3422773267) (lf 15369420854) (lf 3422773267) (lf 3422773267)) (lf 132503030849705) (lf 118211795902611) (lf 3195139)) (node (node (lf 119307280507029) (lf 14630559834) (lf 119307280507029) (lf 119307280507029)) (lf 66524279136309) (lf 136904298930377) (lf 3195205)) (node (lf 87421577519247) (lf 139100906021021) (lf 8929278099347788546210) (lf 3539325))) (node (node (node (lf 112709673787531) (lf 12483584058) (lf 112709673787531) (lf 112709673787531)) (lf 1400875) (lf 7315497035) (lf 139104933028083)) (node (node (lf 10182981059645553156114) (lf 15704997946) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 32439284441139) (lf 14295916693) (lf 3490073)) (node (node (lf 50031738724379) (lf 1884389) (lf 50031738724379) (lf 50031738724379)) (lf 106115288719529) (lf 1810525) (lf 3391835)) (node (lf 53330676293663) (lf 1441187618913386528) (lf 127558852591782) (lf 15704653840))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1c224d8c45f0871 0x26d63a889b38fc2 0x150c41049b783ae 0x26ee0c381d69373) (w 0x10043acc6ef0eb1 0x26644dc8972937b 0x100437687569373 0x1f2c3e449bf8e22)) (q (w 0x1a644e1c7551383 0x61c47b49c58802 0x27262aa8438938f 0x1f244e5c7cb0f1d) (w 0x273e34d85c7139b 0x1e2a4e8c1ff0b8d 0x1f843e249d39366 0x1bac3e4869a93ab))) (q (q (w 0x27663f0878a93af 0x1e2c3a2c7e10e89 0x27564ea873493b7 0x18724eec35906a5) (w 0x122c4d849df84de 0x1c4e377871293c3 0x211a4f1c28b0595 0x211a4f2c9670b0e)) (q (w 0x61c0ec49e78782 0x7fc0fd87f893d3 0x1cbe3e8872e93d7 0xc2611683090e2e) (w 0xd0a4f6c14503d5 0x17d430d49ef86ca 0xf0c1fd49f188b6 0x27d619b869093e7)))) (q (q (q (w 0x27de32784930c91 0x14a2013c0270099 0x11224fcc45708be 0xcac18b49fb88ae) (w 0x27fe3a2875093fb 0xf0c1fe8a01874e 0x18c43234a0383fe 0x1bde3e186f6940b)) (q (w 0x10943c387c30ec1 0x9442fd45958b2a 0x281e2ab86a68f0f 0x28261ff89b503b5) (w 0x1742505c38b0481 0x1f643c64a0d8ac2 0x4cc0f44a0f8fae 0x284e09981e49423))) (q (q (w 0x5250ac8531172 0x2ac50bc925111a 0x1544099816c9433 0x21ec05580149437) (w 0x1f5250ec8af11aa 0x15540b646f18de2 0x1e4c3c84a1f8266 0x1714510c7570f23)) (q (w 0x1db63d9876c9447 0x26341ca85630d51 0x1032354c5eb0bde 0x12fc2e847b385de) (w 0x1dbe3c9876e944b 0x1c2239cc6eb0e71 0x274c2e247098de2 0x1f5c3ec8752944f))))) (q (q (q (q (w 0x1df2515c3ff1453 0x28b63c5877d8fc2 0x1d1a517c6ed0e95 0x28ce3858a318fb2) (w 0x52517ca2f0f05 0x1f52448c9291122 0x288c1ff4a358efa 0x22b44a38014946f)) (q (w 0x242c44180149473 0x225449680149107 0x23c443f8014912b 0x28ee0c6818f10ff) (w 0x102420682b107e9 0x16a42d28438947b 0x282e1c88a0a947f 0xb0a4e4c54b1391))) (q (q (w 0x13842904a4184a2 0x69c00581a49487 0x69e44b8014834b 0x1f8439a48978872) (w 0x291e4e1869a948b 0xd1c524ca450ea1 0x2936376873a9497 0x1c34527c7cb0eed)) (q (w 0x1dca529c51514a3 0x29563e287738fc2 0x5252bc7390e19 0x5aa43dc8d510f6) (w 0xb1a52cc3810262 0xb542054a5b850a 0x256252fc3e714bb 0x298648688d706ca)))) (q (q (q (w 0x10e2531c25106ad 0x14d44744a658b42 0x1e2a533c8db11ae 0x1f643eb4a698ee6) (w 0x1bb637687108faf 0x25ea388c5570d49 0x29ae46d891106ca 0x8b439f87d30e31)) (q (w 0xf4c16d82408e7f 0x23cc4a7888d1172 0xb541204a6d8562 0x253c446824094df) (w 0x29c63ae8424911b 0x22b64c888ad0481 0x29ce1c583910d62 0x1b9e11686e70e3d))) (q (q (w 0x79238fc0ab03cd 0x29de0cd8a758252 0x29ba53cc8ed1106 0x28841ff4a6f85b6) (w 0x884112835694f7 0x29fe05581ea94fb 0x2a0620d841f0a55 0x1cda541c2e3080d)) (q (w 0x2a1e1d48a859462 0x6740f24a898692 0x1dae3f0876a9517 0x1dfa546c4bf147d) (w 0x2a463ba8a8f8fb2 0x15d237ac7d30de9 0xb8c4d44a9389aa 0x2a344724a95919a)))))) (q (q (q (q (q (w 0x2a3646a88df11d6 0x254233fc67f0d41 0x17fa54bc9550c12 0x231a54cc24b0c1a) (w 0x90254dc8c30c12 0x1a94353833b04ea 0xba42054a9d8562 0xd42550c3e7153f)) (q (w 0x2a74551c221044a 0x103434985630d52 0x43a54ec3810812 0x71619c8509038a) (w 0x712552c32d06a1 0x5c42e681c581ca 0x2a945374aa782e6 0x43a537caa304a2))) (q (q (w 0x141419c80e70372 0x4c452c8aa703ca 0x17fa52cc3810812 0x9441654aa384a2) (w 0xf0c1e0884c954b 0x21241e08902954f 0x243c26a891c9553 0x268a555c6bd0d6e)) (q (w 0x1802556c84507a2 0x76a557c41b0842 0x22dc00a4ab1937e 0x29f400a4ab390ee) (w 0x6ec0874a7d9502 0xb1a0ddc0e70a12 0xb644fb4ab58512 0x16c41f681ce956f)))) (q (q (q (w 0x2aee26f85249573 0x118430d4abd8a96 0x210a55fc64d0c92 0x2b0647e886902ee) (w 0x2b0e2f585ef0d45 0x2b1622f84650c9d 0x2b1e45c85351195 0x20fc4be858d12b9)) (q (w 0xe8411b839c9593 0x8d411d839e873b 0x1d1e3a383a68743 0x1ed23dcc7cb0f71) (w 0x124c31f47e18fc2 0x8e413c864f0c92 0x8d411d839a9597 0x2b3e13882f4959b))) (q (q (w 0x1b1a568ca2907f9 0x1f6439b4ad39452 0x1ed256bc7b715ab 0x9e423546f18de2) (w 0x1ed619983f488d7 0x1f2436386eb0fb5 0x50c09e80148dd7 0x2b662f6863e8f93)) (q (w 0x1b0c56dc7d70f8d 0x1d441fe4add8d32 0x2b864ff83a895bf 0x1f4436d4ae387fa) (w 0x8b4000871715cb 0x2ba6301869895cf 0x1a6a337c66f0d35 0x19b44384aeb8a86))))) (q (q (q (q (w 0x1ede3ec87b695db 0x43a577c0c102d5 0x119c0254af18a0a 0x26841b2891895e7) (w 0x2bb6576887295eb 0x1b6e36e86db0001 0x196a36ec9d70fb5 0x2a141a449d78cda)) (q (w 0x67444a4af7874e 0xd1c4ea869c95f3 0xb24154829495f7 0x88c1654afd8596) (w 0x2bf657e8aff8442 0x2c061b183651051 0x233a581c9ff0755 0x1bbc3a64b0586c6))) (q (q (w 0x1d361b48aea8ddf 0x177611385e90bb9 0x1002575c7450fa9 0x273434e4b0786ca) (w 0x2c2e14582c69613 0x2162542ca850685 0xd944a14b0d86ca 0xc1432e4b0f9216)) (q (w 0x29962cf8a649623 0xb1a589c5030d19 0xb1a58ac2ab0562 0xbc12c4b1784d2) (w 0x2c6616382cb04d2 0x2c6e57e806f0595 0x101a58ec3050751 0xbb40654b1f86fe)))) (q (q (q (w 0x2c8e30586469643 0x1dc2592c62b0c8d 0x1a723b8c75d0fa2 0x119c0694b278c06) (w 0x2cae1b4891e9653 0x20da596c5990871 0x1bc0f34b2f8796 0x2cce28084389663)) (q (w 0x2cd624889f90a4a 0x1cdc13f86e90e8d 0x151c2a684388dd3 0xda41aa88d08e8f) (w 0x3d40d44b3786b2 0x157c21c4b398a4a 0x2b5656a877e9677 0x10e259ec2350745))) (q (q (w 0xcdc3474b3f89f6 0x2cb25a0c6a10d4e 0x14ec34d4b438b2e 0x1a9413c8618968b) (w 0x9d43534b478d42 0x2d2e14682ca9693 0x203640b880d0029 0x10345a6c3330815)) (q (w 0x4572875c969f 0xcb42044ae5884a 0x71a5a8c9fd062e 0x17325a9c08107ca) (w 0x525aac52509f6 0x9c41cf422f845e 0x10e25abc40b0812 0x17bc5a04b59897e))))))) (q (q (q (q (q (q (w 0x2840f34b5b8d42 0x174424885cc96bb 0x10b4219856916bf 0x79c07681e896c3) (w 0x1034158840896c7 0x173c22f85cc96cb 0x176e2f485da96cf 0x11e11c80470871)) (q (w 0x170a5b4c459088d 0x10cc2db4a7b94f6 0x274c2e145b58b6a 0x2dae08b81d68b6f) (w 0xd4a5b6c5f70bb9 0x1f643854b6f861a 0x2dce25d85ce96e3 0xc142ba8ad50689))) (q (q (w 0x11c45724ad589aa 0x115c2ff4b7588de 0x28cc1d54b7788c2 0x2dee2a7852496f3) (w 0x2df61a28a5703b5 0xff25bfc3d107f9 0x13143f64a47948e 0x2e06108820d11b6)) (q (w 0x192231fc4970c7d 0x18243274b8385de 0x145453485c6970b 0x1dfe5b8877e970f) (w 0x2dc60c385771376 0x2e262b0855b0871 0xb345c5c6030c9d 0x2cea5c7c69d171b)))) (q (q (q (w 0x12e45ac4b3b8ab2 0x191c15a863e96b3 0xa141204b918c9e 0x2e4e129824b002a) (w 0x2b14324863b0871 0x10e42498628972b 0x171a4f0c45f13c2 0x12dc0ec8b9793a6)) (q (w 0x5dc0eb4b998136 0x1f8c0f788089737 0x33c011804c973b 0x16142bb4b9f81a6) (w 0x2c5e58b82ca9743 0x28b62ba8a2d0b85 0x1e0c32b87930f75 0x2e9613b804a9747))) (q (q (w 0x7825d3c19303cd 0x29343bc4ba98142 0xd125d5c345149b 0x2eb60eb8a5794ae) (w 0x1dde3bb89cb0b85 0x272e2898a5103b5 0x17ea529ca5303ad 0x171a5d7c24d0c1a)) (q (w 0xbb42064bb18966 0x2ed61f484089767 0x10925dbc3d70811 0x58406547678ece) (w 0x1cd64ec87349773 0x17124ecca290d91 0x1e4c3bc4bbb895e 0x282e505840c8ef3))))) (q (q (q (q (w 0x2dfa5dec4490a41 0x1cf25dfc7950eb2 0xf2c418473d8eb6 0x148401885249783) (w 0x2f161ac86989787 0x10325e3c3cb0751 0x1cf41a44bc984f2 0x2ef65e18bbc9797)) (q (w 0x274e2e289d303b1 0x2d1a5e6c3870d4d 0x153c2e54b478a9e 0x2f4609181d6979f) (w 0x10943cb87d10eb9 0x2f4e13883548ebb 0x1fac40782f31415 0x7fc0fe81f91166))) (q (q (w 0xd4a505c8c110ee 0x9ac3534bd581e2 0x17ea5ebc6110bf6 0x1d842124bd9849a) (w 0x17ec01984468ec3 0x2f763018bdb8bf2 0x277e2fc89df0c01 0x2ef25efc6090d41)) (q (w 0x9bc30c4be18a9e 0x2f8e0c385768c33 0x148429581390ad5 0x1d963b2842497cb) (w 0x525f3c9cd0d2d 0x1f240f4818d014a 0x214c41887eb031e 0x7fc1058213142a)))) (q (q (q (w 0x1f2628688b710ee 0x1faa3b8c7710849 0x7fc0fe88b305e6 0x1e0e3c9878290ef) (w 0x170a5f4c1230689 0x270c1fe4bbf977e 0x2fb61dd840697d7 0x2fbe2e785010ba1)) (q (w 0x171a5f8c6030d2d 0x2bac3634bf3895e 0x2fde304864697eb 0x2fe60f2806903d1) (w 0x291a5fdc1eb10a5 0x26c0ec4bfd86e6 0x177621085dc97ff 0x2db2013c26d004d))) (q (q (w 0x89c2ed426d8836 0xc6e112831a8bb7 0x1a2a12bc22104ad 0x107c273468b8bde) (w 0x1a362f7868c89cf 0x177a347c5ef0d1d 0x106c22345df844e 0xc661128318888f)) (q (w 0xa3a275c41f09d5 0x88c148428f8446 0xa5611182948523 0x11d2149c2230525) (w 0x107c2744475883a 0x966110825889d3 0x27c218ec2250639 0x106c22449f18bd6)))))) (q (q (q (q (q (w 0xc5e11283168893 0x1a424fac5ef13e9 0x107423b46918bde 0x11e620e847888ef) (w 0x18f230ec5eb0c39 0x17ac30d463d8bda 0x27f611289fc8c37 0x2da2589c5ef1625)) (q (w 0x86c1404b698836 0x181e2f186068503 0x19ea33ec5e70cf9 0x874183467b8bce) (w 0x18be2f2862e860f 0x91226cc41709b1 0x87c2eb42458432 0x2af60968abc8baf))) (q (q (w 0x2d2a55cc08b1571 0x106c4fd4b4b8156 0x2bfe57f8b1893f7 0xc2258cc22516a1) (w 0x100c5374309843a 0x2cd65408b3494df 0x173259bc373166d 0x88c5c94b518b4e)) (q (w 0x2dd620a8b7496db 0x2371c6e30001 0x1b7c00046e58dca 0x637080008dbf) (w 0x8b2370c7170459 0x1c6c11647178e32 0x8b638e822c8e33 0x1092194c7330651)))) (q (q (q (w 0x1d8c212471b8ebe 0x11563b48454884b 0xca2381c7d90e05 0x1f2c37e43298fb2) (w 0x11563e584548dfb 0x1c1237fc7930dfd 0x1d6c37947058f26 0x1c063ad87008de7)) (q (w 0x1e5a383c75b0e0d 0x1f44390471d8fa2 0x1cce3e987988e43 0x1c5a36fc7d30dbd) (w 0x1f4c38d47178fa6 0x1d6e3e1879a8e37 0x1d8238cc7c30e31 0x1ec43ce475f8f86))) (q (q (w 0x63d880008ec3 0x1b8a212c7b10849 0x1e243b246e38f12 0x1cae3a7872a8ec7) (w 0x1b923a1c74f0e85 0x88400a46e58e9e 0x8ce11980148443 0x52113c2270029)) (q (w 0x88c00a4217842e 0x89611280148447 0x52118c2310029 0x214400a474f910e) (w 0x1da644d80148ecb 0x523c4c8a70029 0x20bc00a47939146 0x1e6645480148f2f))))) (q (q (q (q (w 0x523cdc89f0029 0x1c12040158fd2 0x360068240800f 0x902008c0110481) (w 0x10642eb42419112 0x24bc0d345d78bc2 0x176e21085da834f 0x27c22efc5e90bbd)) (q (w 0x1084113479d84de 0x85e4428216844f 0x9023a7c4110e9d 0x21743b24241925e) (w 0x1da649987688ecb 0x1e4a3c4c93f0f11 0x20e43cb47939276 0x1e664a187988f2f))) (q (q (w 0x523cdc9370f35 0x7f45cc40158fe6 0x14e429887628f63 0x1f2e0bf8bc68f87) (w 0x27f23e8c145115d 0xb422447d38696 0x3400382248fb3 0x20be1e083fc8fd3)) (q (w 0x1b1a428c4970c99 0x22162bf85ab1782 0x144a443c75907fd 0x76a444c69b14aa) (w 0x5e45e8489b8136 0x228e0ba81e6913f 0x191c32782b515b1 0x22a63408bde914f)))) (q (q (q (w 0x2b923e8c7d110a5 0x7224f8c43f087a 0x2e4e0c781e700c2 0x1b225ccc3e50815) (w 0x27641ff47098e12 0x2f1e2ea8bdc9783 0x4325eec0f109cd 0x7240e680e50672)) (q (w 0x1b943d04c0183ca 0x30162d58b729807 0x180c20089c30d39 0x301e3268647059a) (w 0x3400880071565 0xe441c582e91567 0x302646084090816 0x10ec30182430bfd))) (q (q (w 0x303600281a89817 0x2772607c6091721 0xb345e049dd85fa 0x1824323864f0c56) (w 0x2fb61ac8bec9783 0x22a2608c4450a55 0x1acc4624c138ab2 0x305e26b8b74982b)) (q (w 0x15d260cc5750aee 0x46c4444c1b946a 0x30763bf85749113 0xb34364862b0c99) (w 0x231c5ef88c2983f 0x5fc60d86c69843 0x1aec4624c1b8796 0x135460d88b11847)))))))) (q (q (q (q (q (q (q (w 0x169c418857f1172 0x232c33685971176 0x16944668c151192 0x309645b88c10872) (w 0x12a418281dd0fa1 0x1bbc3be85770f96 0x1b1c3ef87d50e26 0x19b445883cb02fe)) (q (w 0x30942928c230222 0x20c427d85010afe 0x232c2cb88bb0b4e 0x16944668c151192) (w 0x308445b88c10872 0x230421c85010a0e 0x19542ba47d1916e 0x2eb232ac6c70f96))) (q (q (w 0x28ac3634c21860a 0x28ae336858d07a2 0x882612c11b0a25 0xda44444c278056) (w 0x1bae375869a9113 0x2f1e32b8bc70d2d 0x30a631787630f59 0x1e8c3034c2b854a)) (q (w 0x175a617c717185b 0x16345694c039806 0x132c2e54ad396fe 0x30ce05281e89863) (w 0x2f2261ac1f516d5 0x1ab44624bc984ea 0x173261cc8cd186f 0x1ae446247d18fa2)))) (q (q (q (w 0x306a45dc8bb1877 0x4440f44c1b8b1a 0x1ab433688cc987b 0x230c5e3c8c5178e) (w 0x1dd43b987b70f8a 0x27045e34c3f916e 0x5d42bc87810f72 0x230c4298b7503ca)) (q (w 0x10f408881170226 0x22dc2888513087e 0x22e426a8875117e 0x14b446584ed187e) (w 0x22e426a855b101e 0x230421c87d10a8e 0x44e60a88c9116e 0x103420482b105f1))) (q (q (w 0x2f1e1dd840889db 0x291a089c1131175 0x102a61fc3730786 0x1f42620c2e907aa) (w 0x22dc46084390ab2 0x19ac35241138226 0x5fc32a47d186b2 0x16342ba46558b1a)) (q (w 0x12e44634c4382f2 0x311e5af8112988b 0x7225d1cba30ae5 0x14aa624c1e502be) (w 0x180c3234c4b805a 0x31363c089c10d2e 0x1d8a622cc450b9d 0x175c2b9879f0b12))))) (q (q (q (q (w 0x144432b84a7087a 0x1a5c3e287730fc2 0x18cc62686470c06 0x313e26a866d08f6) (w 0x22c434b8adb1109 0x231432386bb0c06 0x19b424b8491118e 0x23244658113188a)) (q (w 0x311c61c852d182a 0x2ace4608ab2910b 0x1444622c4a10b81 0x1e045478a4f0f1a) (w 0x17045348510988f 0x311c2b9849f094e 0x180c12185fa988f 0x314e26a8c4698a3))) (q (q (w 0x10e262ac1330a49 0x7a262bc5af0b62 0x1f6609985290fb2 0x13aa62cc2eb1565) (w 0x316e294852101e2 0x192420786031789 0x21de0ff88771166 0xeec3e48c091165)) (q (w 0xa9431747c98d8e 0x30625e2c6c30d8e 0x18ba604c1d9002e 0x182c2fc4c198f56) (w 0x2c9262fc44118bb 0x2c9634b86c30c06 0x214a630c6ad1199 0x195c2668c551416)))) (q (q (q (w 0x10ec0ea84ac9417 0x133462a852110a6 0x1d8c2378ba10ae6 0x22fc50585d70f3e) (w 0x7563c1876f116a 0x18d436187d50fc2 0x20c23b7c8c50c56 0x7cc43b88b307ca)) (q (w 0x1d742eb487783fe 0x13342b9865708de 0x75443b885318aa 0x1f543ed87e11382) (w 0x1dbc3c188b5117e 0x75633687c90cda 0x19b40ea87dd0f91 0x5d4266857483ab))) (q (q (w 0x1d764298a1518aa 0x1dbe0c38c091375 0x1dbe3b786bb1161 0x1df443a88bf0eba) (w 0x17143ca878b0e26 0x1dba0eac8c503aa 0x1f7c3ea87130efa 0x133462a8853178a)) (q (w 0x1eac3cf85d71746 0x127c258875f0ec6 0x21d445a88bf0b7e 0x19b40ea852d118a) (w 0x150429688c71872 0x203c563853d0a6a 0x102a0eac8cb0a86 0x1d761f485bf85e6)))))) (q (q (q (q (q (w 0x134c133871b1859 0x27042b986970d36 0x1dbe3ea87db0efa 0x31343af84d30ae5) (w 0x1b0c5e2862b0f56 0x127c25984b10ede 0x2f123afc66d095e 0x1e9c3d786070846)) (q (w 0xa9413383250dce 0x1b0c36386970d36 0x1e343c787d71382 0x30e4336875f0b82) (w 0x232c43a88b5117e 0x19620eac1d5118e 0x161461c42678bae 0x11042fc41d583aa))) (q (q (w 0x116c22b86468847 0x193423086488ebf 0x75460a88c88edf 0x1e9e179864e83ab) (w 0x22ea23bc48f08ed 0x38c26c41d583aa 0x32247c6590cae 0xbcc20644d987c2)) (q (w 0x21de0a38c108f93 0x1b1c465ca0f0b85 0xff451085c29417 0x1d8c3d68bc4942b) (w 0x123e3b8848e958f 0x17ea3b8c04304f9 0x1a425d1c60108b6 0x12bc3234c098676)))) (q (q (q (w 0x30b622285289823 0x281261cca2703ad 0xd4a626c45f08ca 0x2d642e74c6381e6) (w 0x187c22c85f898cb 0x182c5ac86470ba2 0x221421788c3118e 0x230445b8c3b0d7e)) (q (w 0x308c60a81d5117a 0x5c40e2817283ab 0x151c2e641c58812 0x316a611cc65110b) (w 0x316a61dc42f08ae 0x229a633c42f0882 0x2c92634c42d0c16 0x752592c7d71382))) (q (q (w 0x39408741d5986e 0x1a8a61bc17102e6 0xff436383590cd6 0x1e543c687590fae) (w 0x2f065e084af0b8a 0x1c9e38c87270501 0x1b225e0c6091781 0x164c1e585c5141e)) (q (w 0x17e4019825698d7 0xcac18d4c6d8bf6 0x954637c35706aa 0x316426442558282) (w 0x3166324864704e2 0x10e2638c6130871 0x108a639c5530a92 0x14bc2e044238c1e))))) (q (q (q (q (w 0x11645ed4c758b1e 0x157421c4c778bf2 0xe54206455d8aca 0x31ee2838b4098f3) (w 0x26c263ec60917be 0x2d024d8c5010922 0x191a63fc42f0c26 0xf0c1fe4c818c66)) (q (w 0x32161e183fe9907 0x321e343837d0d45 0x322621784611681 0x31641cb86351565) (w 0x31fc5a086a70d12 0x230c463860917be 0x18245a04c8b9182 0x322c46188c70866))) (q (q (w 0x14dc40781d51182 0x22ec466858518a6 0x1a92466c8bd1192 0xcec3474c8b86fa) (w 0x18d45eb8ab2991b 0x1a242198c590c3e 0x18245ef8b410d4e 0x22e463388c71182)) (q (w 0x22ec2b681d5119a 0x1a9a466c6ad1186 0x18c430a864904e2 0x2d0430488c298b3) (w 0x230463f81130866 0x44a5a0c1d5119a 0x231a089c42f0866 0x2a6c0ea4b419682)))) (q (q (q (w 0x231c5ac8a04991f 0x23340898b41191e 0x233646288b71182 0x4440bf80ff02a9) (w 0xdc0f588b10cea 0x1d9c37c86bb178a 0x1b9400088530f5e 0x24404c80950136)) (q (w 0x11ec43a88b5117e 0x231445b88c118e6 0x22e42ab880f041e 0x22ec2c2852d18a6) (w 0x5d446681d51192 0x11340298ae48003 0x2e425680b7006a 0x15cc26984d70002))) (q (q (w 0x21d445a88bf1742 0x22dc4608c7308f6 0x22e42ab880f041e 0x1bcc0ea88c918a6) (w 0x1df43b587950e02 0x17043c687d70f16 0x233429688bb0b0a 0x14e2698c168003)) (q (w 0x22c4035818717f5 0x1aec28e82a9051e 0x230445b85f913c2 0x37c5ba409582ea) (w 0x14c32b865d0ce6 0x2642ea80948133 0xd401b80530aea 0x1f8400084a90172))))))) (q (q (q (q (q (q (w 0x1e2c10786f30efa 0xb342e087eb0f2a 0x191c32484af097a 0x21d445f88c50c66) (w 0x230463988c70c12 0x155c4078549116e 0x16142968c531172 0x23340ea88c91176)) (q (w 0xd61e18a7a8003 0x22f4462800118c1 0x2d6464040019186 0x2cec08988c7006f) (w 0x75400088b71182 0x64628c8f119a 0x1b1a029c6831915 0xf0c5e0409595a2))) (q (q (w 0x231435980008133 0x2de248864c8003 0x195205cc5d90845 0x18cc21c41138796) (w 0x75634486a482ab 0xa3e16987170e59 0x1932169c4fd0871 0x113631a842385d6)) (q (w 0x1e3a32ac5371849 0x19d62e1878d164a 0x170a379c66d0d8d 0x48c0ed46f9939a) (w 0xc8619083088e5b 0x19ea3b5c3830811 0x149233dc7630f7e 0x14923dfc4e5027e)))) (q (q (q (w 0x26f43ca47eb89ca 0x10b4219856690eb 0x22de09189ba9163 0x22ee364862b0c95) (w 0xc5a45fc4650acd 0xae42054317865a 0x230e174864d1183 0x2cfa462c60d1705)) (q (w 0x183c35048cd891a 0x273629a85c6937b 0x13aa4f0c0c10095 0x1de43dd4ad189f2) (w 0x18441cb86a6964b 0x2fee26a85129683 0x144260bc18d03c5 0x19b4523451189aa))) (q (q (w 0x45c26a89ca984b 0x318609d81e49397 0xeaa645c3e1038d 0x141c21c4c8f945e) (w 0x173c2af8a3e9923 0x26c4e5455f8ba2 0x324e08a8b7c9397 0x325621c84970c8d)) (q (w 0x2a2264bc11b15a9 0x18242fc4c99860a 0x10242838c8c9937 0x140c3474c8d8d4a) (w 0x327e09881e8993b 0x882650c17f0ae9 0xd2078c02f01e2 0x21d42e340358b0a))))) (q (q (q (q (w 0x328e0c6887a90eb 0x2efa652c5510a51 0x164c53d4bbf8b26 0xdcc4744ca787a2) (w 0x32ae09988109953 0x3212656c06f0445 0x88a657c5851446 0x150c6554cb1805e)) (q (w 0x299e2dd88e914ce 0x1b22655c2e10591 0x9fc1634cb38796 0x32de25b85c4996b) (w 0x3212651c18f1945 0xdcc50a4cb993b2 0x60c3724a158a86 0xf341fe4cbb8302))) (q (q (w 0xc9c3634cbd86da 0x33061e683fd197f 0x330e1e18b031909 0x33162d585a70871) (w 0x237c008800d10f5 0x332630f8646998f 0x1fb2665c66d0cad 0x33242fc4ccd896e)) (q (w 0x238c47288e108b2 0x2362664c46508be 0x161433a4ccf8d72 0x161c51646758cda) (w 0x331e0038cc699a3 0x2cec01b860911c1 0x32046394cd38ab2 0x314c47088d70c12)))) (q (q (q (w 0x161429688df11aa 0x16146294c8191b6 0x335e46d88d719ab 0x8443f687a711a1) (w 0x235c4e48811041e 0x270434b860319aa 0x161433a86c30fb6 0x19b429688df11aa)) (q (w 0x1e9e2e788da8ceb 0x10e447585010cea 0x235431586330c62 0x239c4718cc911be) (w 0x15fc2c287a68ceb 0xec07f81588f4f 0x1c64088811306ea 0xc8c2958ac7060e))) (q (q (w 0x196426684d709a6 0x1cbc37b85d70cae 0x2f143d487ab0e3a 0x1d1c2a8847b1022) (w 0x21e446988df11aa 0x1b0c152852d11ba 0x333201dc66d0d8e 0x236c46885c105e6)) (q (w 0x1e9c363803b0786 0x1df43f087d70f22 0x1f1c3e687010dde 0x180c34b87cf0f8a) (w 0x19d433686470c9a 0x1ab447588e70a5a 0xee47186bb119e 0xec474854f1901)))))) (q (q (q (q (q (w 0x238c35688eb11ce 0x1ab466a88ea8077 0x56466988da82b3 0x238c29688df11aa) (w 0x56601d88d711ce 0x1b8c0c584a70af1 0x7c2eb80db0f3e 0x144428986570cb6)) (q (w 0x1f143b9877d0fc2 0x19b432386030d2e 0x13540ac88e90cea 0x23ac467803b11ae) (w 0x21e446986ad0d76 0x333c47388e30a5a 0x239447186b311c6 0xee05382c8803f))) (q (q (w 0x15d40acc17503c9 0x133462388d70a36 0xc8e29688db0b0a 0x1d21bac1870f61) (w 0x328c50e887b051a 0x20cc2958143027a 0xc8c629811311ae 0x1e34377877d0fae)) (q (w 0x16142e087950f16 0x1acc4738495095e 0x1ae446c837510aa 0x236c24586bb119e) (w 0x239425e87ed0972 0x1d6457852d003e 0x1d4191c6ad11d5 0x11ee1e186f280eb)))) (q (q (q (w 0x103433acb4d073d 0x17e430f86488def 0x2e244e48cd68e03 0x1cbe29688df11aa) (w 0x22bc47282e30ded 0x23445c08c3e8def 0x14b4474866d0dee 0x132237bc81111ca)) (q (w 0x18242ac870105ca 0x236454c872f0dee 0x1ae447588cf11ce 0x7c35686bb0d66) (w 0x10e445788e511c2 0x235446f8cc900ea 0x1d63368bf0803f 0xb1a380c2e5058d))) (q (q (w 0x7c47147a785b2 0x1ea62c285c0803f 0x2cb2563c5010b9d 0xdc59d4b2d8a02) (w 0x32141914b4d8ab2 0x84c2e387950eb2 0x1aec3f688d1119e 0x12bc25e82cd05c6)) (q (w 0x14b43198bf70c92 0x18245a688db115e 0x237c47188e511c2 0xb941644b8191aa) (w 0xb2a5f8c4c9178b 0xcc5f88bf70c42 0x31cc2238bdb005a 0x23543048b4d1702))))) (q (q (q (q (w 0x238c00f8cc911be 0x2e0645788e511c2 0x1d6464286bb119d 0x12dc10985c70f2a) (w 0xb8c17288d10fda 0x23ac3278bf1859a 0x2394471852d140a 0x92c2fd4a05915e)) (q (w 0x187c39786f7187f 0x192446788e711b2 0x238435d86b30d72 0x1ab44758b81115e) (w 0x132417288e311ca 0x22bc4728cc9140a 0x1bdc473472f8b76 0x2da446789c90d66))) (q (q (w 0xb2416180a70516 0x23ac5c088af003e 0x238c46a88df0d5a 0x23ac5f885bb0992) (w 0x238c4578cc90d5a 0x183400f85f50a5a 0x281647288e10e5e 0x281416186230c99)) (q (w 0x23ac3978bf10bea 0x238c00f852d0d5a 0x1cbe45788e511c2 0x238c47286330c99) (w 0xc8e5f88322940b 0x238c47288af140a 0x1ea43368be696d3 0x1ab435988eb11ce)))) (q (q (q (w 0x192435c860311b2 0x2da419184af11d2 0x22bc5c0872f0c66 0xc8e29688e311ca) (w 0x204459b820d1849 0x1fb42a8851d0786 0xb9446b85f511a2 0x2814627803705c6)) (q (w 0x237c46a84330972 0x7c29688dd11a6 0x2e0447488af11c2 0x23ac472832311b6) (w 0x239c35d88cf0d5a 0x238c35c88d90d66 0xb7c37b8ac68e5f 0x111c01680330592))) (q (q (w 0x1cbc21c87471712 0x1acc47588cf11ce 0x237c46a86ad0d76 0x22bc471801f1992) (w 0x239419188db1702 0xc8e0c881e6803f 0x331a37bc4f917b9 0xe44206472f91be)) (q (w 0x1022502c2ed11bb 0x2cde1f08ac78716 0x10225b4c2e71731 0xf843974b8187c2) (w 0x39c0e84bdd87ca 0x9bc12c4be7839a 0x7a4016852897e3 0x313e12582c2988f))))))))) (q (q (q (q (q (q (q (q (w 0x232629c2b10c99 0x32060e481cb056e 0x331e1c583910e5d 0x20b2664c17903b1) (w 0x31ec3504ccd8412 0x1484078852898f7 0x180c1218afa999f 0x2afa57dc5f90c02)) (q (w 0x1322669c23505b2 0x2c0c1ff4cd78916 0x292e525840099b3 0x2252568cad10a51) (w 0x3bc1124cdb8286 0x337e09e8a8a99bb 0x14ac29284590891 0xd52671c4e319c3))) (q (q (w 0x8841654ce584a2 0xd8c5254ce78446 0x50c09e88909497 0x1804137825699d3) (w 0x1ed42054ceb8bf2 0x33be0a181e899db 0x33c61e0820707fd 0xea257cc1a115f1)) (q (w 0x4f40f24a85950a 0x206409e880c99e7 0x33de568852a99eb 0x263267cc3050cb5) (w 0xc141a14cfb9586 0x1f463e886c699fb 0x33fe015802d0c01 0x340626f85010a49)))) (q (q (q (w 0x340e0a0813b142d 0x3416001800b0299 0xd541a8814119b9 0x2b6e56d86c49a0f) (w 0x1baa684c6090bf5 0x2e2a375c66d0a86 0x2b140aa4b8b895e 0x342e15d800c82ab)) (q (w 0x1fc2686c1230a25 0x343e488885903fa 0x343a688c5930b85 0x2df2689c0d313d6) (w 0x1b8c3944d158246 0x200c170891c9a2f 0x3400387889a33 0xb540034d1b9312))) (q (q (w 0xaac14a4d1d85b6 0x1c43f4d1f8586 0x7a2690c8fb001a 0x34960978d23815a) (w 0xb0a693c19d14e9 0x3400382230442 0x1e443dd4d298482 0xb0c0348c269a57)) (q (w 0x446904c27858e 0xee435b83189a43 0x34a60088d289a5b 0x15ee2bd84fb09d5) (w 0x219c003800d0ec9 0x1a62697c8670022 0x444414adb95b6 0x34c648a8007001a))))) (q (q (q (q (w 0x220a699c2d9184d 0x124c56c4d35815a 0x7aa69bc6490c9e 0x8ca69cc1290336) (w 0x34d269dc0ab015a 0x2b41114d358156 0xb6416182c9050a 0x1be637c869a9a7b)) (q (w 0x34fe0cd819f1105 0x17ea6a0cba3088d 0x9ac1614d438bb2 0x13ec2734d4584e2) (w 0x106020816c89cf 0x2bf26a3c0f306ad 0x334a6a4c2cb050e 0x161c4264d4b8c72))) (q (q (w 0x66c44a4d4d8b0a 0x203a6a7c8f7033e 0x13226a8c831040a 0x150c40d4d538866) (w 0x18c43244d5592d6 0x2b413582589aaf 0x33ca6acc2c70586 0x10bc2654d5b831a)) (q (w 0x66c6794d5d8b72 0x2a4055801499e7 0x2b40f54d5f815a 0xd5a6b1c1431ac3) (w 0x12dc2e34d65849e 0x35a62c28a2c9acf 0x51405080a514f9 0x20f42c9896c9ad7)))) (q (q (q (w 0x12dc4024d4d9a9a 0x35be33689689adb 0x16e267bc6b719ed 0x34b26b8c5cd16be) (w 0x2fea6b9c3b901de 0x125404747778eee 0x5aa6bac0cb01a2 0x4bc01f817115e2)) (q (w 0x35de1db82ca95e3 0x35126bcc27302d5 0x12640464d7b8766 0x16e26bec1c70396) (w 0x2b226bfc42d085e 0x35fc5b34ac99a9a 0x36061c9840c9a9b 0xb0c6c1c28b1a6d))) (q (q (w 0x14945e181489b0b 0x362612982c89b0f 0x92401d4d8b99fe 0x29c05187648493) (w 0x1adc2ef85fa9b1b 0x130421c4d8f8d76 0xbc1644d918976 0x365666e8d938052)) (q (w 0x365e16f82d91a5d 0x366631486b30bb9 0x1a8c35284650c31 0x354e2178d528c33) (w 0xa526cdc2bd06a1 0x8d46a282c900d6 0x5b26cec27104d6 0x2d646344d9f808a)))))) (q (q (q (q (q (w 0x103a634c42f084e 0x1922207c26b04d2 0x2d642e54da18c12 0x214e6cb88529b47) (w 0x1a1c36c83330d45 0x3696356886a9b2f 0x35c26d3c4c30871 0x11226d4c5cd0a0e)) (q (w 0x36ae2758c5b000a 0x1a7c13c84650c39 0x36be2c288609b5b 0x22226d8c6110bf5) (w 0x8ec1f948898a76 0xfb436c43f187e2 0xcc66743f398ae 0x14d429d881c9b67))) (q (q (w 0x20a429b897a9b6b 0x150c40c4db79b6a 0x150c4054db99296 0xb6c1bf840c9b77) (w 0x4ec6a38c609b7b 0x17342308c909a8f 0xc6a648c5d116be 0x198e198866301ee)) (q (w 0x36fe21784330995 0x37060ce81a10441 0x36de6db8db912b1 0x285a6e1c33106a1) (w 0x11cc2be4dc594fa 0x116c5de44738b32 0x14dc411445b8a42 0x14dc4bc4dc792ea)))) (q (q (q (w 0x1ac1614dc9904e 0xd44077831a9b97 0x94455f4dcd86aa 0x8d415582b90586) (w 0x374622485289b9f 0x34ba6e9c4630095 0xb226eac3e507c2 0x2e245124dcb9b96)) (q (w 0xba46974dd7885a 0xe346974dd985de 0x1acc4374ddb8726 0x1a8c28181549bbb) (w 0xd420aac6a71a6e 0x19726efcdcd075e 0x378626a8bfb164a 0x34da6f1c13d19cd))) (q (q (w 0xe542044de58c2a 0x37a60558ab49bcf 0x17a42ed824b1a51 0x37b61ca8bb69bd7) (w 0x218a6f7c45d0095 0x27ae4f587e70426 0x37c617782e90e5d 0x37ce17382ed0e5d)) (q (w 0x5ca6fac7470ba1 0x19ac19e4df7820e 0xea436380fb05fa 0x1c0c51887d70366) (w 0x82c51b4df98796 0xe3c6fb4a378782 0x15345964df78aba 0x4a4097887a965b))))) (q (q (q (q (w 0x177e21085de9bf7 0x1bda078c41f01e1 0x3d42bd451b8a36 0x18fe2f6863e8af7) (w 0x331a37bc1451a05 0x27ac6874cc78702 0x340e6da8db893d7 0x37ea466c41f1199)) (q (w 0x443f44d0f8262 0x36d60978c328fd3 0x1e9a6a5c23d1a95 0x51c6b24db9850e) (w 0x30ee22f8c3a9acb 0x95263fc43118fd 0x179c33d4255800a 0x344e0e98d128cf7))) (q (q (w 0x1862648c5eb1921 0x82c65346199586 0xfce11e83f2994f 0x3792578c23715e1) (w 0x8fc6fb4de5846a 0x2e5611e8b949bef 0x33da3f4c2410fd1 0x8f46694cf78d7a)) (q (w 0x2bc60028af099a7 0x213250ac2111429 0x34826fdc97d03e6 0xa46254d2191f6) (w 0x37f61278c6e9897 0x35f26ffc3d10129 0x2c1f08105031a 0x30360018c0c9afb)))) (q (q (q (w 0x2fc2700c3a1080d 0x170a701c0330bea 0xf8c2034e058f22 0x12dc4034e0786f2) (w 0x382e25b87e49c13 0xb0c6e582af0529 0x34a41bc84069c1b 0x384601480ae9c1f)) (q (w 0x2dba709c42d15b1 0x122c23a4b6f8276 0x17ac2f686488917 0x19ac26686689c2b) (w 0x386601483549c2f 0x318230dce130c35 0x94430c4e13831a 0x4ec18a83568c33))) (q (q (w 0x387610288369c37 0x177a70fc06f184d 0x2e8c30e4e218c4e 0x2dbc0084e238bf6) (w 0x4ec6318c6096df 0x38960c781e698c7 0x28d43794e278156 0x38ae1f18d2e9c53)) (q (w 0x10bc21984fb1861 0x38b609881e49863 0x38be683824f0441 0x38c609d814119cd) (w 0x7a2719c33b0d45 0x41c0e84e358152 0x38e66ea84089c6f 0x339a71dc3cb0de5))))))) (q (q (q (q (q (q (w 0x34740068e3d8022 0x38fe16a82db0482 0x347400680110ed1 0x245c1bc82db05aa) (w 0x443cc4e4192fe 0x390e4c68007001a 0x256a6a0cd410c01 0x3502722c9570cda)) (q (w 0x13f42924e478bbe 0xb246e58e109c93 0x392e14382c29c23 0x1b1a726c3bb1505) (w 0x132727cc43146a 0xf4c6944e5188d2 0xbbc58f4e5387aa 0x395609c8352963f))) (q (q (w 0x89a72bc5ab0e8d 0x17a4003800d0022 0x396e18587e89cb3 0x1a3a72ec0110441) (w 0x19b44d24e5f89fa 0x16344b54e619352 0x16344b44e639096 0x13f419e4e659092)) (q (w 0x19b44744e6789fe 0x17403b81b49cd3 0x1de034876480bb 0x14ac54084591665) (w 0x14ec5fd4e6b8a4a 0x38660158e189cdb 0xb2a592cb250cb5 0xa403b4e6f849e)))) (q (q (q (w 0x39c609c880a80ef 0xd4a30dc61b1a6d 0x9441a84e73827e 0x1bc637886f29ceb) (w 0x21aa73bc2db189d 0x39ee4378e798d66 0x32763518c9d0d4d 0x712308c3930c22)) (q (w 0x39f620685cd04e6 0x1a8a73fc28b1ced 0x9446a04e818726 0xd12741c5df04aa) (w 0xe1c72c4e85860a 0x28a43794e8786fa 0x50c67a4a2987fe 0x444064e898a1a))) (q (q (w 0x207c003881f001a 0x34003879a9d17 0x88a746c9830022 0xd42747c011000e) (w 0x5dc41e4e91861a 0x3a5654180009d27 0x3a3274bc60918d9 0x3a541f183e70d5a)) (q (w 0x19643dc870c9d33 0x3a5436a8b829d37 0x18547408e990c2a 0x61c74946d59d32) (w 0x3a4e51f85cc9d03 0x34a274cc6ad126d 0x2acc1718e9d9c2a 0x1b541c9838d1567))))) (q (q (q (q (w 0x2400787688dab 0x90c13f82c29d3f 0x2459f8bc29d43 0x1b5655086d4967f) (w 0x2f0e09181151031 0x2252751c4910991 0x3a960068011000e 0x3a9e10482050fc5)) (q (w 0x7440e580630119 0x3aae17180009d53 0x36ca756c5431045 0x26826d9c0030012) (w 0x61c4164ead9d5a 0x5e441a4eaf82fe 0x215c08b88f29d63 0x45c46b4eb39026))) (q (q (w 0x275acbc31022 0x3aac2054eb79c1a 0x3aee36886489d73 0x7e43fc4ebd8806) (w 0x3400a4ebf83ea 0x3a964b88ea49d83 0x3400880070ed1 0x3af475c4ec392fe)) (q (w 0x3ae475d84069d73 0x346e0088d1a9d73 0x290a75cceab1d71 0xd1a521c45708be) (w 0x140c4fa4ebb8246 0x3b1601481e49d7b 0xff2763c1111cd5 0xa02764c36303ee)))) (q (q (q (w 0x3b2e1d383a900b6 0x72c0e380870b65 0x3b3e22986069d9b 0x1b1a67cc4d519f1) (w 0x1f5c1d4865b0ae2 0x18ba2b8ca310f6e 0x3b46140872b0f5e 0x158c3528c910d4d)) (q (w 0x118c061804a9923 0x794073816d1da7 0x1a8276ac12903d2 0x342a76bc5ef0bd6) (w 0x2462685c06b00c2 0x36a276cc9a313e6 0x27ca366c5cd0d9a 0x9c417b49d993b2))) (q (q (w 0x36a6170840a85ef 0x393e1e8858d1c9d 0x1c0276dcdcb1a0d 0xb9c2054edd8152) (w 0x2cf611d8b3c9dbf 0x3082647cc8f0aed 0x254a610c8d71d6a 0x1eb43174ee18d5a)) (q (w 0x3b8e2c787628f5b 0x3494772c18f142d 0x3b9677281e69dcf 0x1d9a193c3270cf5) (w 0x2ec2774c5910b1e 0x16447714bb18a82 0x3bae3298dcc9dc7 0x3bb62fc845717b5)))))) (q (q (q (q (q (w 0x111a777c0a90645 0x8a41224ef188ae 0xc1467e801d1d96 0x3bce3a28a451d0a) (w 0x1b9a77ac01d0489 0x285a77bc36706be 0x1ec0e34ef9832a 0x3bf60c68a749df7)) (q (w 0x79a77fc11103ad 0xa341634f018152 0x180467f84469e07 0x28c55a4cff9746) (w 0x34ae6958658956b 0x2d72782c5931075 0x1f842474f07831e 0x14f42a085850b22))) (q (q (w 0xff461280950ea2 0x3c260c186da891f 0x1a92785c6090d45 0x92c6d84f0d8ac6) (w 0x306638c8c189b63 0x3c3e6d082af1a6d 0x3bca788c4c50c9d 0x16c37187250e52)) (q (w 0x17342d38d909de7 0x2e2478ac5d11e27 0x1fd441d8f17980a 0x7fc0fd81f11296) (w 0x254a78cc925129e 0x3c6475a4f1b8d66 0x1ce43a88e8507fa 0x3c7646b87490e8a)))) (q (q (q (w 0x3c660fb8f191031 0x254c0c386b91291 0xc141e18f1d0752 0x243442f88d712ae) (w 0x25446d089549e3b 0x24416682c70c46 0x1bb43a889e907fe 0x61c1d4874b0e8a)) (q (w 0x3c641e186b91292 0x255c182885f12a6 0x23cc78d8f1d14c2 0x3bca78ec8d7121a) (w 0xea41d380d9003a 0x29143a28e8519fa 0x3bce18283fd0ea2 0x20ea78fcbc112a9))) (q (q (w 0x83410388191dfa 0x2b405587f5142e 0x1bc50b4f218152 0x3c9669288189e47) (w 0x3c8a60bc129182d 0x3c8e07682c71b26 0x81c40c8ee71075 0x7a40f380ed041a)) (q (w 0x248c7794ee79e42 0x222e4ab83c31116 0x25242c28f1f12a1 0x1ae44a94ef38786) (w 0x32444a58ef31e3f 0x29841b18819124a 0x235c486888b06b2 0xd8c7928a169117))))) (q (q (q (q (w 0x1ce41658e8500de 0xea454487490486 0x79c088817501da 0xc144458f2103d2) (w 0xf0c78e8f1b12ae 0x222e47988d7121a 0x2232530cc1316b1 0x24465a4ef387ca)) (q (w 0x223265ac1d90756 0x102c20683e50722 0x2441644f1d966e 0x3c9e12182c29e4b) (w 0x32d638986ef1969 0x1ed2794c49f0b89 0x102c78e840d162a 0x3cb617189549e57))) (q (q (w 0x3cbe75a80911e55 0x2cdc16d82d51119 0x1cac1404f319e3a 0x26ec79789e88e57) (w 0x61c1d4874b0dda 0x23cc46b83050d82 0x9fc1218af69e5f 0x3bca57bc2c70592)) (q (w 0x3c7c4a44ef387c2 0x217c7968f2f1e3f 0xd642044f2f92ae 0x3c7c79881871842) (w 0x3cbc1dd83cb1076 0x3086479895710be 0x1ed41a182ab1e4d 0x3c7e205840d06b2)))) (q (q (q (w 0x30864458f1b1841 0xeac793ca3303b9 0x206459b883a9e5f 0x1fd444681f503de) (w 0x3cce16d82e105aa 0x20ec78f8177150d 0x102c1dd88f30d82 0x35143748e84950f)) (q (w 0x2a1c7988ef31d6a 0x235c78d8957060a 0xd6420583bb11e6 0x308442f8f33081a) (w 0xe3435246e99116 0x3cb44454a878d06 0x90c0888a889843 0x2e061c68b809e5b))) (q (q (w 0x3cce446828712a5 0xe7c15c8da11ab1 0x3cce4aa888d1e66 0x285c2b88d271291) (w 0x2b405587371c8a 0x31e47958f1f12b2 0x255c18286c11e3a 0x3c7620583bb11e6)) (q (w 0x193c3108ef10bf9 0x9ac6a28279118a 0x25444a989551e66 0x30f457b4f1f815a) (w 0x2d3c78e83bb1e3e 0x255c182840b081a 0x222c47988d71e36 0x1fd2374cc210dd2)))))))) (q (q (q (q (q (q (q (w 0x36442e8488b8152 0x2bde09086da91af 0x7a43fa82e51e45 0x30867908ee703ce) (w 0x35c00b844f15c9 0x1b1c242805109ee 0x7640eb85c30b8a 0x1e443ea81b50366)) (q (w 0x1d2c3a287050dda 0xf2c0bb85930752 0x61c2c28c3880a3 0x6ce15582c681af) (w 0x2ba2242c60d1aad 0xacc0e344f78cd6 0x11a4231864e9873 0x355e5c485cc987b))) (q (q (w 0x328278ec101029d 0x13c433e4f1f8b0e 0x1ba4770895a89e3 0x1ba616683fe8cfb) (w 0x2862750cea1074d 0x28660f281e70252 0x156663285590b99 0x3b9660b8d251dc9)) (q (w 0x2864055818d142d 0x74250ccd251dca 0x36440648ee58a0a 0x3642791c5cd0b9e) (w 0x3cae2e685cf0ab6 0xc14750cea119f9 0x1d443a28b1c9e67 0x2eee5dd864c9e6b)))) (q (q (q (w 0x223279bca311639 0x12bc5fb4f3987ce 0x14b436289d10c56 0x2a5c78586a70cd6) (w 0x2f7a79dc95112aa 0x1b144e8866b0a5a 0x3684327862b095e 0x3cf64a88955152e)) (q (w 0x55435385031729 0x255454b8da11e16 0x2e564a88925129e 0x193456284970871) (w 0x3c260c08f08958b 0x289257bc11d15ed 0x2cec2e84f3f9676 0x17442d58b3a9e83))) (q (q (w 0x19f445c4f438b9e 0x1964278865c8cfb 0x3ce2278c7c10bae 0x2ddc59147c187c6) (w 0x13c63d084f09647 0x173a79cc6310c99 0x3ad442f4f45898a 0x2b162808ac49e8f)) (q (w 0x3c327a4c52d0b95 0x3c8464f4f4b872a 0x1e7c2eb4f219032 0x309424785411dc6) (w 0x252247c1ff012a 0xf0c4a58a151e42 0x3092771c67d11e6 0x252c40c8db70422))))) (q (q (q (q (w 0x28647824f2192b2 0x123c42f894b1dc6 0x23cc4a583c312ae 0x3c8445c8923129a) (w 0xf0c78d89571c8a 0x123e4ac88f312b6 0x254c09a85d91a81 0x19f44a8825119ca)) (q (w 0x25641b9881906b2 0x25424a6c48f1172 0x22e433e813119ca 0x1f7c1668cb49dc7) (w 0x16140c386f31452 0x391a514c1ff0786 0x94467281350d72 0x23cc514894912a2))) (q (q (w 0x19f44a5895712b2 0x3b8c42f4a299172 0xdcc40c894d1452 0x256c4ac848f06b2) (w 0x254c2ec8786891f 0x22324a6c951152e 0x31c2514c37d070e 0x18ee326864f0c76)) (q (w 0x18ec54bc4bd1b4d 0xe9c06f832098e3 0x63c71743218756 0x1f5c3c88f3a996b) (w 0xffc51487530eae 0xf0c4a582cd05b2 0x19f424788f312b6 0x1f5c3c88f3c9b4f)))) (q (q (q (w 0xf0c4a587530eae 0xff41ac8b949c8f 0x256c1e18da71c8e 0x2e5645c848f11e6) (w 0x38bc5a5825112a1 0xb6416f8a2916de 0x19f42478925129e 0x1dbc66b8d989b4f)) (q (w 0x18d476e8da10c9a 0x3c0c7174cd7850e 0x91c4468b6f1a76 0x369c66b8a291db6) (w 0x19f42478925129e 0x22e45ca885f12a6 0x24413f8aa496df 0x335e04280ce972b))) (q (q (w 0x33941a88dcb1b29 0x2dbc4aa4d9584a2 0x32d40f04b6f921a 0x22e409880a9182e) (w 0x20ec40c87f50712 0x82c108821310be 0x24942478b6f03fe 0x123e4a5890d0cfa)) (q (w 0x61c4f48b950755 0x372c14a82c296df 0x123e770848e972b 0x2f6265ac12b142d) (w 0x130c3274bd984f2 0x1594353460b8c16 0xd422b2c3890c1e 0x1bda6d3c32d0666)))))) (q (q (q (q (q (w 0xbf442f83571696 0x944479857116de 0x1d144d987530cfa 0xd646ca45718ea2) (w 0xf0c64283fd059a 0x39142b889489c8f 0x256c35986b912ae 0x2544723895312b2)) (q (w 0x23cc4ad83c3124a 0x15c645c867d121a 0x34f24a6c67d129a 0x28a4223885f000a) (w 0x1d1463f86a716de 0x25245a68aa31366 0x391c35c86090ea2 0x24944a7895104a2))) (q (q (w 0x23cc4ad83c3091e 0x253433e8571121a 0x1ab44a988b912aa 0x1b423a448f92a6) (w 0x15c61238dcc88eb 0x217a4a6cb3b0b99 0x3d0a4accf191842 0x22e2514c5a716b2)) (q (w 0x2554486848f12b2 0x2566103883a891f 0x21320aac1550c91 0x30864248b6f8cda) (w 0x25aa722c36507f9 0x2682723c9af0b0a 0xf743974edb8a6a 0x135432d4ee187b6)))) (q (q (q (w 0x3c160488a089dc7 0x171a78dc4b7139d 0x1452251c5150946 0x1c4c3b9872d0956) (w 0x2790c7950f16 0xb2400042838506 0x3cf661380009e77 0x30a27a6c2c30001)) (q (w 0x295c5e84c298bca 0x1940e74a578246 0x3d462c286c69e9f 0x264a7a9c4a50b8d) (w 0x3d5e4ce8f558c12 0x3d6615c82b11b41 0x10f429984b3170d 0x3d7625b88009eb7))) (q (q (w 0x32dc2e185351009 0x212c70589cc996f 0x26bc70489cc9c17 0x32de65b8e0b0b26) (w 0x2705c4d51885 0x2f6c4bf4f5f848e 0x17a421885eb125e 0x2c046548810925f)) (q (w 0x2c0459588149953 0x3ad408d880a9657 0x347474f618a1a 0x161c2db4e8f8482) (w 0x18c43ff45b7913e 0x262468d46319002 0x20141b287ec913f 0x185e30b864e9a37))))) (q (q (q (q (w 0x1ce039862508ed 0x1fda23bc22106a1 0x21ca312c8070b0a 0xf444d44daf9b5e) (w 0x5e44b34f63908e 0x9346e64f65908e 0x179c2f186969ecf 0x3dae30486a69ed3)) (q (w 0x3db64a4812311b1 0x1b0c36384831855 0x108420d85f88907 0x3aee5248eba9857) (w 0x335a5e5cbcb0ef5 0x65c77c4cd785d6 0x3dbe02180ca9df3 0x3b0600380111d81))) (q (q (w 0x3dc600180050355 0x7227b9c187119d 0x89423b4f75810e 0x30463018c1088ef) (w 0x1084004841b19d5 0x49e37d81269eef 0x1bee10582130fc9 0x266a7bcc12b0ec9)) (q (w 0x14240b64f7b8b0a 0x4c3b44f7d8a02 0x2940f04f7f801e 0xf6c6974f81825e) (w 0x26c40e44f8387ba 0x1cbc1b28e429f0b 0x3e2608481729f0f 0x3400380110f2d)))) (q (q (q (w 0x2ea60c78ba89f17 0x3400380110f25 0xc1426a865c9f1b 0x192415c8d369f1f) (w 0x268c2c289649f23 0x3e563418f0a9f27 0x6260c4818b0dc5 0x2a1239fc73f06ed)) (q (w 0x1a0c3514f9785fa 0x3e6e0f988369f33 0x2fda7cec587106d 0xae43244f9f8c6e) (w 0x3e8e0cb88829f43 0x20d2154c2a91d1d 0x1b544d04fa583e6 0x1f927d3c9a3133a))) (q (q (w 0x21ca7d4c1f303fa 0xf4c5634dfb9bf6 0x3eb61f18ac69f57 0x33367d48ccd0fcd) (w 0x16da7d7c1ef107d 0xf5476f45b783e6 0x2094108891a9f63 0x7fc0fc88149f67)) (q (w 0x7fc108880a9f6b 0x3400388909f6f 0x7cc4044fb98022 0x8144164fbb83f2) (w 0x3e327ddcfbb1016 0x25847dc4f8d930e 0x3ef62a189049f73 0x12dc40285430fc5))))))) (q (q (q (q (q (q (w 0x1fd27dfc5c30b8a 0x3b027e0c819041e 0x83c3f24fc38ff6 0x3e2a753cea71012) (w 0x3b7a7e2ce8b040a 0x150c4d74fc787ce 0x3ef44094fc99056 0x3f2e2c9884a9f7b)) (q (w 0x171c2e185851c11 0x3efc2c28fc89f9b 0xb9c1798f8c9f9f 0x3f2e7e589ae9fa3) (w 0x36027e7cfcf1f99 0x83c4054fd385da 0x7e43f14fd583fa 0x1eca7eacfd50fce))) (q (q (w 0x14dc41047b386fe 0x209410288469faf 0x3a2c10288409fb3 0x369c6e64fc59f8a) (w 0x734284810c9fb7 0x33ec3f44fdd838e 0x3f8617384049fbf 0x26ea7f1c3e1113d)) (q (w 0x359a7f2cbfb14a2 0x3efc7e786251aaa 0x30e61f28c388c4b 0x25b26b3c3e51fc1) (w 0x16ca7e7c907030e 0xf9426c4fe18922 0x3f9e25b880289b3 0x377a7b3c2371ecd)))) (q (q (q (w 0xbbc2038237049a 0x1c72e4fe986fe 0x15aa72ec00d0482 0x3fae292852b08b2) (w 0x39265898e490d19 0xbbc7f6c60d1a6d 0x19ac36c4fef846a 0x1fec59b8ec09fe3)) (q (w 0xbe2760c1fd1f52 0x5e447a42f9856a 0x395433285249f53 0xbb47c54ff38272) (w 0x2e6c4dd883c9feb 0x93413a85fa9fef 0x3e2e4208f8a84eb 0x10341e983d51fe9))) (q (q (w 0x2ede5db88410812 0x3fd6412853712a9 0x23ca6e3cdc712a5 0x20ea7fcc8130a6e) (w 0x79a7fdc8090a6e 0x30ca7fec0a10342 0x5140f44fff8282 0x3e842054d6b9ad6)) (q (w 0x6746304fa185d2 0x33c231804ca003 0x44c4b550038196 0x401e3c58624a00b) (w 0x79254fc3e5153d 0x9ec7285009831e 0x3b4e0118ed29ca3 0x3a2203bc1df00ed))))) (q (q (q (q (w 0xcfc7b041df8266 0x3d861768fd09d13 0xda634c43118d1 0x8ec6be4037886a) (w 0x375e2138dd69afb 0x39f2308c2370c21 0x385455f4e7d8722 0x32262188c88957f)) (q (w 0x3b52618c4f91861 0x179460c4ed5800a 0x1460f980509833 0x31c231dc23d0c75) (w 0x38540aa4c71847a 0x1de076807682ab 0x375a01bc429006d 0x117c6444dd78862))) (q (q (w 0x27661e189d89913 0x31c2562ce151589 0x82c5df4c7185d6 0x50409d8222977f) (w 0x24f428889229fa3 0xb456844138826 0xabc74749239896 0x33460bf8cd095a3)) (q (w 0x204a805c6390c99 0xe9a806c7ef041e 0x1ab44ce500f853e 0x17445f78568a023) (w 0x404e5b084cb0ad3 0x405647a858d1069 0x405e2d38ee50b99 0x1f9280cc6bb1339)))) (q (q (q (w 0x2e74405501b83ea 0x21b40f68846973b 0x407e5c485d0a03b 0x3cac2cb85991b22) (w 0x408e1f08404a043 0x406e5ce81ed2035 0x1734812c55b18c9 0x40a65fd8962a04f)) (q (w 0x2ca62e88b29173d 0x208a5cfc2211a81 0x258a815c9530a76 0x377a816c84302fe) (w 0x9447114ddf848e 0x23cc29a88f6a05f 0x254429d882091e7 0x40ce8178000a063))) (q (q (w 0x36561288aaf1b29 0x2b040ec50358002 0x186e30d8abea06f 0x308261ecc3d0095) (w 0x35bc36486c50b1a 0x26c3fe4c218d8a 0x264a81bd0371adf 0x2f2471150398d76)) (q (w 0x94455785df1b1e 0x2f2646390390d76 0x1022720c3f71c81 0x17a472c8a6f06f2) (w 0x29be16a82db205e 0x33343fc8faf10c5 0x3ebe5378994999b 0xfd41558a411329)))))) (q (q (q (q (q (w 0x3ebe7d78b4f0816 0x390420483e11f19 0x29bc16a82db1f5e 0xf941bf8f8c9c83) (w 0x39045a7840b081a 0x231e4638bc91f5e 0x2f262e88dd302e5 0x41718b4f1d39)) (q (w 0x373c0004e418f66 0x390411e82e90816 0x1acc4c948c7918e 0x25f429a895a9d3b) (w 0x3ebe2c285c292b7 0xf9452e503b92ce 0x102c6e58d1e94bb 0x3a745378d1f84a2))) (q (q (w 0x231c35b80010d66 0x186c1378b9494df 0x2304669503d9a6e 0x1adc00082e3207a) (w 0x23064638a6f0d66 0x1adc00082e31a3d 0x231c53786b31182 0x231e80e88249183)) (q (w 0x2f92537c1ed107d 0x258a5f2c41b0856 0x26c4034d1f8b0a 0x9fc1d5501d90e6) (w 0x8dc2b8503d858e 0x40fe52e80008ae3 0x41061e581770751 0x2a046c8874716a9)))) (q (q (q (w 0x163471d4b558976 0xe061c0840c9c77 0x165c2cc8c690871 0x404446050438d72) (w 0xb8c6a58e0ea08b 0x8043f34b1f963e 0x2e7680d8b9d105a 0x25da707c27f074d)) (q (w 0x406e4d389550a6a 0x1032823c8f31209 0x1ab44c9504985b6 0x2c7c1bf8ddea097) (w 0x385470386ab1a52 0x265400082e31a96 0x2a846944b1f9182 0x17ac00082e31c0e))) (q (q (w 0x41143558eb91fd2 0x101258fc8c1163e 0x107c5f24ddf85da 0x34ec7124be5884e) (w 0x3fa61238dca9c0f 0x3c0a822c3151ce5 0xab48014f038146 0x2162826c2c7055b)) (q (w 0x1fc2827cfb51f6e 0x84c6af5051841e 0x84440650539a6a 0x23b41088812a0ab) (w 0x4c482981e8a0af 0x416e09c8dc4a0b3 0x232e2c288cb1ea1 0x41761ab80f718dd))))) (q (q (q (q (w 0x7cc41b81951f45 0x32d269fcd3f10b2 0x4c47bc4cb58272 0x3e8e82888149ef3) (w 0x79282fce2d16ba 0x3de640687651ef2 0x20dc09882051029 0x4186034818f03d2)) (q (w 0x123a7cdcf9b10b1 0x418e29685350a4a 0x29f60ce86f714f9 0x32d60768cb51019) (w 0x41960c781311011 0x202c7de89bb1aa9 0x32833c1110272 0x416c40650698086))) (q (q (w 0x8cc0a883a2a0b7 0x416e82d8477045e 0x243a5f2c50d17ca 0x7fc4164f9d9f3a) (w 0x21a27cdcf9b0416 0x3de2835c91703fe 0x2bcc0b54f798422 0x7fc3b24af382de)) (q (w 0x416482a506d9106 0x1bbc81e50559106 0x416605589eca07b 0x91c19a81690745) (w 0x41143df835701f2 0x411609f831509ca 0x3af633486ab1d79 0x13ac21784f91ba1)))) (q (q (q (w 0x87410f865c9ba3 0x41c60518700a0df 0x265a839c2890001 0x514833507597f6) (w 0x37466e88ce0a0cf 0x21a447e83750ff9 0x1dcc83a811114fe 0x123c29a8fcd0f16)) (q (w 0x1c4c6b781daa0eb 0x26e47e688690f2a 0x41646e881110272 0xa34356907120ea) (w 0x16ec58f80011326 0x3f360059039132a 0xc84393c21b0e4d 0x32f47b483710546))) (q (q (w 0x1f5c4e083fd0d92 0xd41e187590dde 0x245c3ca878d0f1e 0x14d44d185850b86) (w 0xb7c7f44321867e 0x3f3674e8fcc997b 0x3fa633683c31195 0x3fa451c50759336)) (q (w 0x3fa6441887f0f12 0x23f429a9075122d 0x265c81c8b1f091e 0x266a83ac9930d5a) (w 0x1e343eb891708f6 0x2c7c7bd88fd0b86 0x11ee81c904b132e 0x161433683c30129)))))))))) (q (q (q (q (q (q (w 0xd6458f89171336 0xb643eb88ba9ef7 0xdec1fe889f0ea6 0x209c4fd85850786) (w 0x2c7c7bd891d135a 0x14b42948543132a 0x3b0a45dc359027e 0x22ec6a589b906f6)) (q (w 0x39cc123879d11fa 0x418c29480f720ba 0x2f9409f847b0a5a 0x40e42dd8b1f20ea) (w 0x11ee4ca80011f9a 0x28b245dc3731689 0xf0c0c588cb1c2e 0x176c4d183211f26))) (q (q (w 0xc5448b86b30ca6 0x1aac58f848f0ed2 0x40e47e6847b11fa 0xc868228be48317) (w 0xc8424785350315 0x2c7c7e6800108f6 0x1b620c5d0390b76 0xc8618d8331065a)) (q (w 0x91e16f82470585 0x282a0c5c18b12c5 0x12dc3f7447b8cda 0x27ee07b8bd49373) (w 0x62e0c586b91325 0x401a505c2cd1909 0x374483381391366 0x385e7f4889097ab)))) (q (q (q (w 0x266a6b4c4d51ad1 0xb3447e8917006a 0x1a44b18001058e 0x2c7c81c818b00de) (w 0x48388bd49ef7 0x3dec29a8543091e 0x62c58f800b00de 0x24825ead039132a)) (q (w 0xc226b4c91d1ad2 0xea41d583710532 0x1e543ac86ef07fa 0x170c23d85e70cf2) (w 0xd41e185851196 0x5d447e8d691336 0xcfc4b1848f01aa 0x2c7c81c8bd51c2e))) (q (q (w 0x3d40768ce10316 0x2c7c81c8bd51c2e 0x3d45f240d58316 0x150c2478cb520c6) (w 0x2c7c5ea80d50a6a 0x35681c818b0b76 0x3520c5c3cb08f5 0x35682589930d72)) (q (w 0xc2628681a114f9 0x2ef206ace9d01a9 0x8443f148cb8a02 0x4c45ae8a7d8426) (w 0x3de44414bd5a0be 0x74c63081e517aa 0x82c108906497ab 0x2f96034906103d2))))) (q (q (q (q (w 0x41aa65ac20b0f2d 0x2f5658f80d517aa 0x1bec41b82090fe1 0x6340f480a91ad3) (w 0x41ac5f2905501da 0x406a8b1f17aa 0x219c0ff891481ab 0xff44ee83a897ab)) (q (w 0x2bf24eec7570e96 0x1af435c8c6f0052 0x2f9600280030d6a 0x248a70bcb0319e1) (w 0x81c3cb4923800a 0x38fc52d800c9d3b 0x2d1e3408b469ef3 0x1482671c13f19c5))) (q (q (w 0xe8a7bdc41f0836 0x89423b83570262 0x3f36119822f0442 0x191a7f4cc890995) (w 0x1932803c5eb0bda 0x106c4ef50458c7e 0x89c0d38fcd084e 0x3d9e5ec8f66a0ab)) (q (w 0x2c7282fc3bb1639 0x3a247a350618796 0x26344a184389d13 0x3a127a3c54f0a9a) (w 0xdcc603506593aa 0x41d610387e2a0cf 0x38d2619c1431865 0x8343f250778266)))) (q (q (q (w 0x4f43f550798406 0x41d683a88088fd7 0x41ee400820d1049 0x41f6110822f1c45) (w 0x41fe1e8866d0129 0x23a840c4430a45 0x420e06680d10566 0x1032842c20d0029)) (q (w 0x27f4334508784d6 0x1a0634084dd0d4a 0x8fc11c83991585 0x31de3048c7693fb) (w 0x1732844c2691bc9 0x90c67e508b8aa2 0x22a426e8be0a11b 0x141c3344be18a9e))) (q (q (w 0x67c3c9508f89f6 0x5340f450918336 0x50c6234b6396c6 0x102c1d087b4988f) (w 0x24ec21c5093881a 0xbfc1945095930e 0xcd408740fd81fa 0x2194c16d02e2)) (q (w 0x2a9400050978596 0x6a409e8d00a133 0x50c3cd4d019ae2 0x42760168896a137) (w 0x426c4fc852903d2 0x124468085a7031a 0x233c3e58832a13f 0x1d141a08a8d11b2)))))) (q (q (q (q (q (w 0xbf42008751148a 0xb2c0068243067a 0x1bc0058d33162e 0xfdc0c783f100d2) (w 0xb1c00043418002 0x41d2850c2cd151b 0x42841a09075a0f2 0x1a4037818f098a)) (q (w 0xd0665483f7073a 0xfea850c6b31339 0x20d2570caa715c2 0x4282851c8130406) (w 0x142408881450682 0x1b340f48a11086e 0x427c0c780691ae2 0x174435b86b30d56))) (q (q (w 0x220c1cf84088683 0x5140a1822f0466 0x14a284fc1e91422 0x427c03b89f9213a) (w 0x34042d3818d037e 0x3e5a03bc49103a6 0x23441f8833d0796 0x23b441b8921073a)) (q (w 0xb2c171800d0486 0x5d46998c27162e 0x1a4037818f0016 0x2cac46841bf8002) (w 0x34ce755840c93f3 0x26740df835913f2 0x284421b8509028a 0x1a46b886cd03d2)))) (q (q (q (w 0x1aac1a08077031e 0x1de2e886b70d66 0x115c350865f0a41 0x51434041bf88c2) (w 0x2c59a85210be2 0x13ec5f08b470d42 0x331421c86cd1a02 0x124403b8ed7037e)) (q (w 0x1de35b86ab0ba2 0x1e6a0dfc13d2135 0x14a40f584e5005a 0x6fe35981bf0a4a) (w 0xd0666e8227211d 0x264a0dfc077037d 0x1d1456f4461981e 0x1c7c60a46818756))) (q (q (w 0x203bc077037e 0x380c66741bf8e3e 0x2b7e706864c8d9b 0x2cd601680290a51) (w 0x28c41d583cb1089 0x2d1e7408ff70e16 0xd5a5f0cdcb0001 0x149429486650f3a)) (q (w 0x30560a3879a8f3b 0x37143328db306ad 0x1acc2868c150a4a 0x17dc84747bf8f7e) (w 0x1acc66e80af15fa 0x30f40b94c158d6e 0xff41668359189e 0x372a61ecaa7190a))))) (q (q (q (w 0x2c64171908f0bee 0x9fc3a88c3d1232 0x361c7fb8b471366 0x1acc0008c150016) (w 0x2d7c21b8b3f0a12 0x1adc2928111177a 0x14846bf8e79098a 0x17443558d7109f6)) (q (w 0x7c43f24c1580ee 0x3e8472c4c3d83f6 0x423c5e485f10716 0x30f448c8b191cfa) (w 0x39e460a8b9d025a 0x142403b86b70d66 0x2ef45af8437167e 0x131427d85210a4a))) (w 0x1aac6b88d7f0ba2 0x428435586b31346 0x1633 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,174),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(15,14564114486),(19,109962371203209),(26,309514329630174497402702397472),(27,8892389116998885998797),(29,792729752825897095),(32,7969898747490334834823),(35,7822338328240803946633),(40,2535548817783202240660741470543901),(41,1121529912375042229),(46,703177750375228977241928114187),(57,15906463915),(58,13873000950870357991512),(59,601706869324490920552125972639),(74,37783211921949166198521888),(76,5050916748228279694518374927654944),(91,1085497267401105584),(92,9187573052624927908041),(106,9150620989088540336225),(107,309514329630138465305336471574),(120,116009685147786),(126,8458052024947925037261734990290969),(137,940939013525403965817992208413),(147,118477903405421912725274630),(170,623997044324478254521815269548),(172,10671538203),(196,122407096840672632358789126),(197,2535600816706162261670368614023197),(210,981886983952629915),(211,125903880405126),(217,851277098341736590),(221,121508115734677),(223,10671571083),(226,8154433764214355206280),(234,1121515068766748853),(239,968361341193633816),(267,80273610948643),(272,873790146729820294),(273,873792345753075846),(274,873796743799586950),(275,124804368777350),(278,14905419600110310195234),(279,873791246241448070),(280,873793445264703622),(281,873797843311214726),(288,107214464712872),(290,161630893957126),(291,1085468127255675049),(292,792729753027223687),(298,8929264565456209174663),(299,819750800968704134),(300,1035927981128999046),(307,1666526483470770226),(310,133056142303399),(314,1040455771018895529),(320,163830185680906),(321,12550774955),(327,30225064172449968842620944),(328,1053944579064430763),(329,1053937981860438154),(330,1053944578930204810),(340,1026919682966642856),(342,435807186179695350994978324614),(361,9039931532844889342146),(379,8855301948225745174700),(380,8855504605810728960144),(387,11289668611578937106450),(388,8080642278820653785222),(395,851282596369686674),(396,1089971177462849682),(397,1089973376486105234),(398,1089973376620322962),(400,76473487377727441545355410),(401,102815008792718),(403,297140974714950986839901093945),(404,65289816381322892860866696),(416,601705660103415278613782675590),(442,3579078226248215027729),(448,106115154444441),(462,1116998273120780440),(464,1116994424628682904),(504,1135012671898730652),(505,76473561164692741804105885),(519,106115489931431),(521,12618662935181008764995),(529,1085497266528428177),(530,14794739153262386675778),(547,117661167575174),(548,126457260597382),(550,1085496716772614289),(554,127243279833567804797796360),(557,8597218685024632193218),(560,76171514199766513722564816),(565,65289669010057027776749704),(569,8302021236950171861131),(570,119860459298959),(571,7158165463545855164550),(572,128657491845258),(573,309521584070576447957808676896),(577,7707625169459994638185018889404482),(578,9335137998015349260457),(581,119860794843274),(583,117660630597718),(593,871613154393549479221185921039),(620,8412584596254762442891),(627,995415378779332754),(628,1089988771796639890),(629,1089990970819895442),(630,8855306451275415355536),(632,123324084749819053097779250),(635,1693488165703065656),(648,12618090910408166268998),(653,119861331779735),(684,9187564041576979857602),(686,9187505488733100589209),(687,9335174022963675136194),(690,1121523314298642585),(692,9150598488137800417432),(696,8929061902373466005673),(701,133055739748507),(714,2028478672963555933725056765018140),(730,1135030266232520860),(731,29319808829440772280672285),(735,132504104698001),(747,2900067),(749,15705358563),(750,16242229475),(751,16242262243),(771,197919140020264),(773,1085494517279621265),(776,9298280542513239957673),(779,1085481872895901865),(780,75264635363083714307678375),(781,623996742093032377854448730280),(782,1117024664621220008),(786,871585959134110364018242494496),(791,200118431744044),(792,139104126894096),(797,75264524556531677361733805),(798,1135039063399415980),(799,1135037413930541228),(810,12618009843415447429145),(817,134704335896755),(823,13872496542212319518776),(826,74960522092585459152912536),(829,297140974714950986839901093940),(830,117660227911766),(831,1139547611231748312),(832,19647258443769736394440730),(837,1135043461982863572),(838,1117027414004367540),(839,1135041812513849524),(840,1135043461982617780),(852,1031448022679232632),(870,70427898954372576680665226),(874,139104932995265),(877,14351864145614343323654),(878,1715937986266988600),(879,14499438098204019736582),(880,14315123789751604543522),(881,14942159955973048975366),(882,15089733908562725388294),(883,15089887040847405711394),(884,1441249191900184608),(885,309521584070576447955929595929),(886,3514655),(887,3547451),(888,13688047119174080364604),(889,14020088512500852293692),(890,3219733),(891,824246153117778006),(892,36574286124867380446691360),(893,702640713217089569),(894,3449113),(895,3514649),(896,1085463728873414798),(897,3416349),(898,3514653),(899,3547421),(900,1292601819780579388),(904,1121530462063755417),(905,3547423),(907,14499591230488700059682),(908,14647165183078376472610),(909,14499591248083033849922),(910,3187043),(911,96217939001483),(912,3186983),(915,3689583026114675408906),(917,224853081022474),(918,10551929453568162258958),(919,819754099772031030),(921,3219811),(922,2892087),(924,3449143),(926,3547447),(927,2434136759790973803798492227059736),(929,3350841),(930,3383611),(931,8412728726839155589314),(934,13872496542762679066649),(935,80273610948675),(940,3547457),(941,3252579),(942,1139543209829179537),(943,132506990485703),(944,3285347),(945,14942313105852063088706),(946,711649014735487006),(947,15052993570294320398402),(948,126453636219014),(949,136902151209143),(950,3481935),(951,132506990485680),(952,70124486732194071539032209),(953,3383639),(955,284755528881373903497283764246),(956,3514711),(958,3383643),(959,2842911),(961,3514715),(963,1044962122311065775),(964,1089951383434608754),(968,3514721),(969,131951194357894),(971,702641815480746012),(972,1116972981198831736),(973,128652659474566),(974,74962366983184306536898710),(979,1085463729074946190),(980,12987070831177367224400),(982,222108664299564),(984,436897544447148049),(985,132504104657065),(986,9298010295746184970396),(987,3416435),(988,3449203),(991,1094493471136735370),(992,9335016377732847435862),(993,122408203798455938494070850),(996,132504104665233),(997,11585118278274758623261),(1000,114857140314784724117061689),(1001,837771247530205330),(1003,3416445),(1004,8486475169636828831897),(1008,3383667),(1012,1026919683100868776),(1013,1094493471136538771),(1030,684627416971264024),(1047,11806208973589243494429),(1064,1085489020191482032),(1065,1085466478122352670),(1082,29319698112935438443741216),(1083,1040449725516931207),(1085,819735405792378934),(1087,837749804301860922),(1089,864771402066083904),(1090,123709823836373),(1091,1950094376806252576),(1092,4464634531228745654297),(1093,7895994680903249608720),(1094,963869287847886934),(1096,981864992377716826),(1098,1008886590141939808),(1099,64080595611984007657504902),(1101,1288047087694561297),(1103,1089970077414260850),(1105,10671472667),(1107,9298244509318241714380),(1108,9187573055923462799573),(1110,1135006073687965820),(1112,1117015867454570701),(1115,86441553801713007995387935),(1117,13872496542762008059929),(1119,9150634522432981614804),(1120,138555109679287),(1121,132505111371949),(1122,1085497268072095913),(1123,1080950782457741345),(1125,69521389057112789134934210),(1126,1026942225236975816),(1131,8412728726289198366865),(1134,106114684625049),(1145,8265105217604838694970),(1169,8929206034601757237383),(1175,1876182),(1190,9187505493132220924098),(1196,7895909072372920229905),(1197,9298167937122211668057),(1240,1026942225639678146),(1241,3383583),(1242,2629919),(1243,1445673074652561430),(1244,837748702038335546),(1245,10551947470165694996502),(1246,1121530463137759433),(1247,1292568830941724704),(1248,3449209),(1249,3088705),(1250,36574286156377732283760672),(1251,8264979067335235330075),(1252,8412692696941886718105),(1253,284753715345052483775252078609),(1254,12987052816778589241376),(1255,36574286124865180886564896),(1256,12986944725439260139551),(1257,29319845686869884500393998),(1258,3088695),(1259,13651153631026661179442),(1260,37782916774043986778587184),(1261,2892091),(1262,1059731987518848873676346228762),(1263,74962256293719262832951494),(1264,7379494858986439647366),(1265,1058448728514674830),(1266,1080983767806124125),(1267,1080949676838461499),(1268,10551947470165694996494),(1269,1008911880251637793),(1270,968374535870169230),(1271,11437526296992653131814),(1272,2028456387322249135360833805762570),(1273,11806479192865622130736),(1274,1135043461982617785),(1275,132506722082992),(1276,9150449851754151936057),(1277,116010826260627),(1278,1121522214183026840),(1279,2629947),(1280,1445688469694595114),(1281,309514328670813196232205615135),(1282,106114214731921),(1283,1121523864993988761),(1284,19647258394216945615552526),(1285,11806713413031996907552),(1286,123709018415257),(1287,3121505),(1288,118208171548814),(1289,118208171557017),(1290,4464548965583463874585),(1291,963850593868234838),(1292,7895994680904189681750),(1293,8302003194510626160776),(1294,6715330995444975190070),(1295,7933005262641651941512),(1296,2892097),(1297,1445708812874547232),(1298,132506252411081),(1299,1292586425543950368),(1300,75264524628598619060584605),(1301,309521584070549411513952895005),(1302,29319845736440270149648410),(1303,2842939),(1304,3416379),(1305,2580767),(1306,3121499),(1307,29319845686888028321480733),(1308,1134987379708313724),(1309,6862904954082770862138),(1310,9298028310144627409052),(1311,9335079445721964413122),(1312,1040432131049119914),(1313,1094495120404390089),(1314,3383607),(1315,36574286084320138514333728),(1316,2629943),(1317,19647073926779507122053142),(1318,2810167),(1319,3449175),(1320,2810143),(1321,26599578080260235488083990),(1322,3088727),(1323,26296202859679909463449626),(1324,8301904128513366237320),(1325,792729753295634571),(1326,106114617548957),(1327,139101174358189),(1328,616567590700032066023480500418),(1329,1040432131183337622),(1330,9335079443522806939842),(1331,74960116147105199498666038),(1332,2892119),(1333,9150593972441799458873),(1334,7896075762191498395706),(1335,8264843959342521901081),(1336,14315123807345938333762),(1337,7121285487298574753916),(1338,87421510426771),(1339,102815008759955),(1340,58034306095244258306424890),(1341,29319845722916825407553568),(1342,684626314707607585),(1343,788217356300238987),(1344,14430003350),(1345,1085473625686343855),(1346,18136064262251954405949466),(1347,1121529912375124149),(1348,18136064257745605194104854),(1349,120407194779795),(1350,11812552846),(1351,3416411),(1352,2842967),(1353,12765664863547799822362),(1354,138551418560636),(1355,8892357580805304238225),(1356,1085494517078286505),(1357,16712016046),(1358,1121520015226888345),(1359,132504104575133),(1360,139104395731117),(1361,1044962120432017583),(1362,1040432130981970062),(1363,1134992872366907451),(1364,8929061886975671803965),(1365,864793938631483456),(1366,1135035759427330109),(1367,15503745190),(1368,19647110820264355939139598),(1369,1085473625149374632),(1370,842269899086766219),(1371,1085495067303862445),(1372,9334975834338937225364),(1373,972895731307430035),(1374,118211795427475),(1375,9150670557827942449320),(1376,1035930179481075739),(1377,16711983288),(1378,8892326058356624605360),(1379,106115490029721),(1380,1135030266030686301),(1381,76171219020309195453202601),(1382,1116998273120780461),(1383,7084382987553988771984),(1384,1067478468093370536),(1385,309520072027714081350872203293),(1386,2332704912893443004169322554933270),(1387,3039543),(1388,1135037413930401964),(1389,37783396497499936803749944),(1390,37783396497499936804012088),(1391,72846414644858892733243558),(1392,623968930305139101836910133274),(1393,19647258443769736931311642),(1394,2028448957264014187361744988487686),(1395,2028404384168011861222355525255174),(1396,1693481561117065272),(1397,3121467),(1398,9298275992726473170974),(1399,55617118538808251510825103),(1400,6789163014883785252999),(1401,55616786497414924738887814),(1402,1117021363333701687),(1403,117570471175457090184601610),(1404,8265127720761850642528),(1405,571996609764109550677930729494),(1406,8633913992245169733770),(1407,8486322025257252348046),(1408,1116976274834137143),(1409,1445688469694529562),(1410,6863008486290155315225),(1411,11806461178466844147744),(1412,1589837195895308344),(1413,1058448728581857422),(1414,7084261359569871495198),(1415,1116999922856960055),(1416,13651108582383788974135),(1417,1117027414004408500),(1418,103915594293390),(1419,96218677321870),(1420,40379864461363033056567426810243153979),(1421,8633913992245169840270),(1422,11585073225236054728730),(1423,16644579511),(1424,7121204400513036157064),(1425,1085497268072161446),(1426,1544798451580682290),(1427,1693481561116835896),(1428,68009751991583457846370444),(1429,1116998270905163831),(1430,68917073748282960992985282),(1431,7084252354570109820987),(1432,94018915647627),(1433,8412710712439907877058),(1434,118761685377159),(1435,106115020071065),(1436,539807147055622696829560471690),(1437,9187505493132019597506),(1438,1116998273120706712),(1439,68916926151810173283926151),(1440,1121523315305160857),(1441,8412728729038447247554),(1442,13872496542762007986201),(1443,4746623636264338221727947927314454),(1444,1121515066820534441),(1445,1058442130840871051),(1446,616566986015765833424005963970),(1447,12953493680),(1448,123709555384477),(1449,7121222421509420777611),(1450,8412728725739240865937),(1451,9150454358654328406168),(1452,8892357587952331268290),(1453,9298280542513307254996),(1454,87421510361227),(1455,15101264077),(1456,1117016417008984216),(1457,7896026206101245640838),(1458,12953518253),(1459,15101296841),(1460,106114483200145),(1461,10551929440923711389721),(1462,571997214079711165617330774162),(1463,9297861641219789971484),(1464,27808651491856696322809878),(1465,123709823754385),(1466,247615514018863101733507317766),(1467,127007620407462),(1468,1292566082363932698),(1469,1121520016703504534),(1470,16926990841650492131688462),(1471,11806479192865420607517),(1472,136902151151773),(1473,1085497268139204777),(1474,1121528813870252208),(1475,29319698144468883111936022),(1476,8412728726838417309849),(1477,132502963167313),(1478,132505110650929),(1479,113647919311233919278841905),(1480,76171219020335037466517712),(1481,990879339733221515),(1482,8633913992795529773222),(1483,1292586425275514912),(1484,106114684657821),(1485,10551803340134145040406),(1486,711654513233231905),(1487,69823804974943134240817286),(1488,12765709902292852490266),(1489,127008761258150),(1490,900821639964467334),(1491,120407194837134),(1492,716158662482206859),(1493,1544765462205054998),(1494,16926990841650492131721238),(1495,1085494518957400233),(1496,1585333595798052896),(1497,106115221495953),(1498,139101174431901),(1499,869297544768921628),(1500,55919313100224310939861132),(1501,106394364519677170971017248),(1502,8486475169637500256450),(1503,4612122915974116999197),(1504,5050916748228279694518374927663136),(1505,963853886832238615),(1506,1085463728604979342),(1507,12953518141),(1508,557138306461838821665126088838),(1509,1544764912113598486),(1510,1121523865061089449),(1511,1121520017039089872),(1512,10551929453568162258970),(1513,824256049930616982),(1514,1031429878388105249),(1515,1121523315976634537),(1516,1040455771153162409),(1517,8560329705974331408578),(1518,7121294492848293650486),(1519,1121530463808970968),(1520,11812520075),(1521,12765561280205473407007),(1522,986388935453491335),(1523,990895282651816076),(1524,11437373169657520209951),(1525,1697892797673570336),(1526,106114683740217),(1527,15101239504),(1528,1049465169229701254),(1529,1585381974309797920),(1530,1418702609883824188),(1531,1121528814205984976),(1532,10671538315),(1533,12618090910408166268950),(1534,36574286084320138514137113),(1535,1288047087694594065),(1536,66498742214450520209424524),(1537,3652752582862803386374),(1538,123708816728209),(1539,596758433233301074223644999712),(1540,1135043461982617789),(1541,127000640020519),(1542,981886983818403975),(1543,623997044324487282064988283088),(1544,132506989699153),(1545,9187573055923462873301),(1547,716158662683549838),(1548,4021732510230617849890),(1549,4612208486017445355549),(1550,1292583676697788442),(1551,114856845130850747745271857),(1552,7707939644315490162489976549113916),(1553,8892357587952868188354),(1554,309521584070535900715876286496),(1555,7158129430352400441490),(1556,4021768552223655608364),(1557,15571148995),(1558,1040450275608019079),(1559,31737992437986521172475938),(1560,1080987619922960528),(1561,118208171483271),(1562,10551929440373620023313),(1563,65289816507438526236926088),(1564,7121240444704224657556),(1565,1089990971021205705),(1566,702640711069343775),(1567,1044962122311000233),(1568,132504104689837),(1569,12765709898993713274909),(1570,1585320401323098183),(1571,118761685508231),(1572,66498926681891257304948876),(1573,118211594018951),(1574,1139543212648243401),(1575,1040428282691272873),(1576,127008760471591),(1577,1085497266528559277),(1578,972895731106177177),(1579,9335079443521531822237),(1580,9335174030111171870889),(1581,8929206035155875692742),(1582,1085494518957547718),(1583,1085494518957662409),(1584,100615985512595),(1585,101167351980179),(1586,8892357587952868163778),(1587,8929264583050610270409),(1588,9298244509318174744777),(1589,37782916796570231252451357),(1590,8560329705972183711912),(1591,8929061901822569136274),(1592,9187564032778806075537),(1593,9187505488733838868674),(1594,12987070831177098764368),(1595,75264524642109967430238402),(1596,136902151110809),(1597,76171514204269013838307544),(1598,623997044361412295409798979800),(1599,9298280542513911234761),(1600,66498447057536491931697290),(1601,11806479192865622130720),(1602,11806479192865622065184),(1603,1139547610493149365),(1604,1135044011537080521),(1605,7121258450306439741580),(1606,76171514204262965718819000),(1607,27808651491857247890653210),(1608,1121520015294005401),(1609,16926990841650492131713038),(1610,596757225045801650684908077250),(1611,2332704912893443004169322554933273),(1612,34758831188952051053969430),(1613,1121528813870399686),(1614,9298280542513306992820),(1615,100615985504398),(1616,12765561280206010277917),(1617,6715331001493094449206),(1618,1013428126947156118),(1619,4612122915974116933661),(1620,1116992773347090489),(1621,869290946491195534),(1622,873792346357121158),(1623,309514329630138468605683433504),(1624,7158106907954941935754),(1625,14020088505352482938909),(1626,47153494035810483368894497),(1627,871585959133831136440144814112),(1628,309517654212968340240143351840),(1629,123615100291544634567647238),(1630,1085468127255666827),(1631,14020088496554242416693),(1632,114859759342597481028821024),(1633,37781330205425513064038426),(1634,8412728729037172129949),(1635,869296444452053046),(1636,10551947455322220896270),(1637,13651153631026661310546),(1638,1008893188419747873),(1639,7969961822627082592394),(1640,29319808829438023770046493),(1641,9150670557827942441133),(1642,4612203985716957085783),(1643,8892267487368790024334),(1644,19647258443765338347929626),(1645,67707778714526292569571424),(1646,873796744135131270),(1647,120410952949907),(1648,1035946125889290374),(1649,8486488680434569994374),(1650,1040432681274695830),(1651,7158124910807975280774),(1652,8043748777478558138458),(1653,8523413684433464967302),(1654,76169447916705337222463644),(1655,118208171458695),(1656,11806208973588706598929),(1657,118210050646163),(1658,48060409819999336426815512),(1659,968382784086392978),(1660,111829918476942290041921591),(1661,15369437304),(1662,11437499272096421175334),(1663,1040455773099180175),(1665,1008923974476701785),(1666,963870386017198219),(1667,7158165463547197513866),(1668,1121528813870399654),(1669,584376614251204040031361687691),(1670,12617969311018801094687),(1671,716156463526002742),(1672,12987070831177165439005),(1673,554660008826812758685718421535),(1674,26296202859679909463449614),(1675,11031450212346624032774),(1676,8929021365024385925136),(1677,9150404794861318774800),(1678,8412584591307564245127),(1679,1035947769452044381),(1680,837768498281513018),(1681,96217938968711),(1682,96217938993287),(1683,120407194804371),(1684,8412526042313250930856),(1685,1589834447854518322),(1686,56826413423925238221193362),(1687,810742502202261534),(1688,864790096045736000),(1689,16174817464),(1690,7084337941660231131200),(1691,9298244509318241452204),(1692,842260551761551502),(1693,7158151948349799022735),(1694,72844938756707060769087634),(1695,58035339121917383789772833),(1696,1040455773099180166),(1697,1094503917638443174),(1698,101716571013289),(1699,100616455315603),(1700,6862977020473640075402),(1701,9335169526511208620205),(1702,1135030815786868892),(1703,8264857502583775559738),(1704,783712107270774817),(1705,123159598211216),(1706,9150566928848098377817),(1707,8412728728487684751513),(1708,69520060742900351029821599),(1709,118208171581587),(1710,623994323503451316510686150800),(1711,788217355763310608),(1712,788217356300238983),(1713,968370137823658119),(1714,968374537145409671),(1715,869295894763380881),(1716,864776900026572833),(1717,968374535870103697),(1718,1116971880478941265),(1719,126453501124623),(1720,9298172442927037055132),(1721,56826413423925238221193367),(1722,53199082445646305766228104),(1723,842269348727054478),(1724,6789199049178161004692),(1725,851283146326794409),(1726,7121258451406152687760),(1727,1135028616763613340),(1728,136902151110825),(1729,623994626140594960057253593259),(1730,623994626140594960057253593254),(1731,65289927304997658451706002),(1732,1040428282691043463),(1733,1040455770549117063),(1734,6457072074813548388382),(1735,1044962120163614886),(1736,8412728724089973784721),(1737,96768768532615),(1738,1040432681274704047),(1739,9335174027362191507637),(1740,1062978720112394410),(1741,6789226075725338370219),(1742,1053944579802652841),(1743,7969898747490334834833),(1744,1121528814205984944),(1745,72846193360509896266252482),(1746,16979836958),(1747,103916131229862),(1748,106115489980561),(1749,599232500292505206097327055048),(1750,131957033476281),(1751,9298140884736309698590),(1752,1121523315976298665),(1753,118761685573767),(1754,87421443252359),(1755,1117015867252736089),(1756,1085496714558021774),(1757,5829855740962542395422),(1758,106115154436265),(1759,131955691233424),(1760,8080547694432385982598),(1761,1103483076057931942),(1763,1053965472469549145),(1764,8929233021562488823895),(1765,96768768655499),(1766,8929061902373466046630),(1767,614091105678746976315996758189),(1768,73148498570861897797746822),(1769,941344690761965702),(1770,7121294485151041167390),(1771,132506252288153),(1772,8892199937224012447774),(1773,9187347845151808798750),(1774,129203220398110),(1775,869298094524932241),(1776,34760233285634986286137366),(1777,532372856252041408883350126726),(1778,9298280541963685331113),(1779,136902151209113),(1780,842269899086880907),(1781,70730536080009972552138919),(1782,1121502422637977753),(1783,896308694488260742),(1784,8892199938323725557814),(1785,7121262966551994310710),(1786,8412728725739174199490),(1787,75263159416390583672053896),(1788,69289822828910869351608530264234631194),(1789,9298167906338033598497),(1790,73146875099735434166681735),(1791,37783211921949165929889821),(1792,74960522106096258035064984),(1793,128106460790951),(1794,1932097572630626336),(1795,58639580760881554332467339),(1796,1134986279256858705),(1797,104576695600647841765384221),(1798,8744810635517526139046),(1799,1414224295265525810),(1800,6494042135150621548688),(1801,100615985537171),(1802,16175112368),(1803,160950341171325651746038169617),(1804,101167351849095),(1805,1094475325906346131),(1806,7084252339176946802713),(1807,7158129430351393734795),(1808,16242204843),(1809,9150666051479267508390),(1810,87421711663243),(1811,96217939026059),(1812,12802603403636021887036),(1813,76471679385112646035685406),(1814,100615985512601),(1815,58639691477383589835980938),(1816,58639654547857848767987850),(1817,1121523863249158325),(1818,96217938968721),(1819,8117414168678488023180),(1820,7121271967152904314910),(1821,114852565094406981922807837),(1822,4624869764775942602002249773301894),(1823,8412584591307564245134),(1824,132504104657068),(1825,1116991675178483832),(1826,11806461178467179749408),(1827,9298276025712023183453),(1828,9150688575523980214422),(1829,1058442681200779430),(1830,1085473625417834557),(1831,37783211917454912755327005),(1832,128103306305670),(1833,68915893012529460567990440),(1834,968375087236792473),(1835,68917073748281861346967709),(1836,124806650757288),(1837,8412557571359201657000),(1838,1026919682631073959),(1839,1135041812513841332),(1840,1135040163111444597),(1841,9150566931049000927325),(1842,8929206002164486258781),(1843,7859263338288086687922),(1844,9150404784419448447030),(1845,8412710711340798935190),(1846,103367622207080622914215958),(1847,824254950485901447),(1848,7932924197298468274200),(1849,968375087236792467),(1850,1040432681274720431),(1851,1040437628540108969),(1852,16308748318),(1853,10604134430),(1854,1013428676367556761),(1855,8671010152272834715817),(1856,981870484633411611),(1857,599233709697931143498830307487),(1858,11437499272096421175318),(1859,1121521114201645228),(1860,7896026205551489114135),(1861,810742502202212376),(1862,128654941454504),(1863,1026919682631098536),(1864,828762948898177171),(1865,9335079445721628868802),(1866,132504104698040),(1867,75264524642109965081100456),(1868,2072771),(1869,1292596872448065586),(1870,47153494035810481221148689),(1871,15436636306),(1872,52178486817342868605389232924977979442),(1873,1008927826593251472),(1874,1008905284121591904),(1875,702645114417979425),(1876,66498447197157976588845200),(1877,16174817457),(1878,1117021360649674841),(1879,711654509138894875),(1880,6862891406993494630427),(1881,7896044219949998620695),(1882,963870386016215063),(1883,1067481767030948006),(1884,139104396050625),(1885,11843201539279130247199),(1886,74962366951659658565591218),(1887,1008885483583037465),(1888,477896845173195353846318374943),(1889,126455918198952),(1890,87421510344839),(1891,8412710711340798935063),(1892,11806208974138932191257),(1893,11585897383967863488556),(1894,5111721883152100232445456947511441),(1895,197919140159528),(1896,490934143778381834),(1897,114910240563337),(1898,7969934784534295027859),(1899,16711983320),(1900,96723363782131353471352880),(1901,1117021356958621783),(1902,1085463728873529489),(1903,106115489964177),(1904,6973711533059362496566),(1905,13651113095329869389874),(1906,8117544790661948219532),(1907,64683988425928083304095761),(1908,123315045737123898500644930),(1909,6863017558368784269427),(1910,8560329705974331482306),(1911,842269348257308817),(1912,117661771554950),(1913,7896075762190894997590),(1914,161630893957143),(1915,123617129618052973334986786),(1916,7896048723000072126550),(1917,6936682921528617214091),(1918,87421711753363),(1919,1288112508703596570),(1920,96217939001489),(1921,1058442681200550027),(1922,43221496398194943306489878),(1923,87421711687819),(1924,117570471193471488694116358),(1925,1121530463808970936),(1926,1121530462734844057),(1927,623997044324487282614945054891),(1928,1085495068646047889),(1929,68917073725759463754014865),(1930,8412728726287990104209),(1931,8412728714190879137937),(1932,963817603619627039),(1933,36574286124865179275755537),(1934,529893348768813499840763961478),(1935,12765583798204147130397),(1936,106690950599791403847639062),(1937,564568668108927922370963021969),(1938,96768768655375),(1939,1418650926796947470),(1940,1585320401322991648),(1941,8412728728487013326993),(1942,50478224155869445255217178),(1943,18136064199188363872485390),(1944,7896075754493575372886),(1945,6369444191570174390306302847287351),(1946,11843327642267988451354),(1947,15385102504420222361626),(1948,1139543212648169648),(1949,11812520078),(1950,873795096142897298),(1951,75264524628598617919791298),(1952,9187505493131415617730),(1953,9187505493131415535773),(1954,132506252443793),(1955,8302012232500166361208),(1956,123709823778905),(1957,1121530462734917785),(1958,11812552870),(1959,66497856824778177679360139),(1960,14020088509750865256508),(1961,1585320401054203919),(1962,136905372811497),(1963,16712024297),(1964,1121528813870096557),(1965,436896997509955606),(1966,131951059804241),(1967,12282306727),(1968,106114953126033),(1969,1135039057962213437),(1970,1080983767805583387),(1971,8929264587446643253417),(1972,206716307021912),(1973,1121528813870317752),(1974,8043744286519219970071),(1975,6494015106405159256204),(1976,981886983952621703),(1977,6863008500583537827867),(1978,8117490716677812420753),(1979,127006680727726),(1980,68915892971990466314748043),(1981,14497276099),(1982,995412625906122888),(1983,15436636294),(1984,716157013416091783),(1985,6973711525362110013470),(1986,564566249851460306447029665932),(1987,74960116241692341310070841),(1988,7969952807728763314312),(1989,810742502202245148),(1990,131953476337832),(1991,111829881506892948957519927),(1992,9298244509318241558704),(1993,1135035763588341853),(1994,9187573055923462537397),(1996,1121529913448792245),(1997,864778000343506977),(1998,8043645193034236928064),(1999,9335174030110903369933),(2000,132506721984685),(2001,7084234350619175419937),(2002,6862891410292029530143),(2003,128655813476472),(2004,8043618117555973234715),(2005,106115422920857),(2006,139101174407321),(2007,12987070831177367224352),(2008,106115422855313),(2009,1080969473886527521),(2010,864774697848676383),(2011,711652310518341665),(2012,981883686357368922),(2013,711654513232846881),(2014,9150422813660022513722),(2015,106394622395774242019573792),(2016,7895891089862395871265),(2017,810742502202146832),(2018,54408008319310178454085665),(2019,139101174341777),(2020,9298275989428407902297),(2021,9298275991627162722397),(2022,614076899472173896322188918918),(2023,9298140900131283918875),(2024,7158160953350030549130),(2025,136902151053457),(2026,711652313672720417),(2027,1035911483689214039),(2028,1080949682677227553),(2029,8929075414271926919334),(2030,56826155056903920744022156),(2031,6789212565475876470904),(2032,9298167940976811344081),(2033,73147133381172415805235314),(2034,284753715345052498618726211606),(2035,1089950282312065105),(2036,76171514204273410609610896),(2037,74961665925842512922214550),(2038,76171219020334484220641449),(2039,9298244509318174482601),(2040,1139540462862303349),(2041,8966090515552203628697),(2042,1080981568514433113),(2043,86446239585456102966550550),(2044,7896044216647773003834),(2045,7895909108658951888924),(2046,120407194738827),(2047,100615985438855),(2048,120408805466259),(2049,53198934853679317580349574),(2050,63145348291007673556275872826944610333),(2051,16175112400),(2052,87421711728779),(2053,1139543210835968173),(2054,6862873421734660751393),(2055,11585046203638290464813),(2056,2072816),(2057,74962256266689966742110352),(2058,8043618171438351753274),(2059,1013427026764472460),(2060,1966267),(2061,1117024664017354841),(2062,1134993977180651535),(2063,8412728721890614984857),(2064,8412728727937257513105),(2065,869295895300407453),(2066,72846193360509896333213849),(2067,8892357587952868016281),(2068,103371644061172647422779414),(2069,1053959970750406745),(2070,1035947771532107803),(2071,74962256293718160435437736),(2072,1035945572240924761),(2073,9150666051479267631272),(2074,127005942538416),(2075,708171222568765808352493305887),(2076,1884347),(2077,106394327545096192712704032),(2078,130872714015405558066536474),(2079,12953428125),(2080,11585118260681968443421),(2081,623994626103886146435678953666),(2082,76171219020328988810018988),(2083,9150593984536695742522),(2084,106115221545129),(2085,2072806),(2086,435807790716392134604403884166),(2087,864778000075071521),(2088,7084198295981418356761),(2089,58034896418080613427060769),(2090,5030631862747021704386161987895430),(2091,7084387477404552478753),(2092,7932924206644854997131),(2093,5030569954562493603929949803167830),(2094,8929174493463661822102),(2095,11585406521845049909274),(2096,94905289043713214034190362),(2097,63475689917244338323857497),(2098,13909362977973501091862),(2099,596758433233301074223644803097),(2100,68915413320603656676008073),(2101,1035933478015475745),(2102,58034269170230913495998497),(2103,203417369329699),(2104,1085463728873414795),(2105,12550758539),(2106,702645114417717281),(2107,968370137823649937),(2108,702640711069343769),(2109,1080947483116838945),(2110,614090803558139176332473483398),(2111,309521584070553915114117136413),(2112,7969961829224621981831),(2113,62871669594184056575180936),(2114,44131105699797613446176793),(2115,106114684625063),(2116,9298280541963685273767),(2117,123709823836313),(2118,11437733490063571353655),(2119,1094498969097773234),(2120,1080966725577695366),(2121,623996740321928747607938793624),(2122,131955624083656),(2123,11409866894),(2124,127005875323022),(2128,1990896),(2129,6862891440529069260833)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577049,get4 s2577049 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577049 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb8c60acc851231 0x9441618751059a 0x2d1c00089b304fe 0x1adc47f8e791fee) (w 0x13145ce89a30d66 0x4e44ce86b30d56 0x149408888ff1632 0x17446b884fb177a)) (q (w 0x1adc35986ab1afe 0x260c5ac407780ee 0x1dc2d386b30ba2 0x15d203bc6b3133a) (w 0x26ec3bf8b19830e 0x208c1e18a14968f 0x28564ba89191342 0x2cd42244d018d66))) (q (q (w 0x27b60a289ed0a52 0x1e6a6e2cd531fc1 0x7942728b35031e 0x1acc0998c5503d2) (w 0x1f5460f89f29f2f 0x285260fc3c30ea2 0x16d42bf8f979f2e 0x3f8603b86ab0d66)) (q (w 0x381c0f480f115f9 0x3c611d82f51a76 0xd5c0c78db30441 0xe6217ac14513da) (w 0x193407882f50fb2 0x197c2d986a5092e 0x116c27284fb0cca 0x3f8460786150c26)))) (q (q (q (w 0x2e4403b85b50d6e 0x3c635986ab200e 0x2a7c31f8eab0c99 0x1dc2da80f105eb) (w 0x3e5a078c6b30d56 0xbcc82246658d66 0x13943cd47d9953e 0x1f643328c0f08b6)) (q (w 0x401c5c880f11e0e 0x1dc2da86b30afe 0xd02078cc470d56 0x13ec7838525027a) (w 0x3c424885b31aa6 0x1aac03b85b5188e 0x3c635586b31346 0x4e47f983890f39))) (q (q (w 0x2ffc4d98c1e8683 0x26843ff818706ca 0x259443588e31232 0x3714803857f08c2) (w 0xd04680466593d6 0x1e7616c80008683 0x3427d863b8c76 0x303c30a805308b6)) (q (w 0x15fc33287bf0682 0x37148038b9101e2 0x199635986ab00ee 0x3f5440e8ebf10c5) (w 0x311e7608ea4983f 0x37142da82f50cc9 0x268c35986ab00ee 0x33217ac6b30d56))))) (q (q (q (q (w 0x3dc40d580691ca2 0xe6419a83331d9a 0x197c2d986a50932 0x185422d84e509f6) (w 0x1adc2bf8a15181e 0x1dc07882f50b6a 0x1acc35590071722 0xb9436682c28933)) (q (w 0x1a0413f800120e2 0x24644d083c306ca 0x39e44b2818711c6 0xe3c74646658d66) (w 0x13ec32f8c710d4a 0x1994607861508b6 0x1acc8038b910932 0x126635582f501e2))) (q (q (w 0x39e44b280d712e9 0x16cc27d85250222 0x1acc24c84af0922 0x126603b86ab01e2) (w 0x197e4ba81ff1231 0x39e2332c1ff121d 0x2340c6b30cbe 0x125c32686cd85ca)) (q (w 0x3c434084989a03 0x13ec63840f180ee 0x1854029845b001a 0x15fc3df8341181e) (w 0x1acc35590071722 0xd0603b82f501e2 0x2ef409c8bdf1429 0x16cc27d85070a4a)))) (q (q (q (w 0x3c41a084910986 0x1dc35986ab0afe 0x423c44b40f185ea 0x343b787e90922) (w 0x1f6400880071cb2 0x2d3c31f8d3704f2 0xbcc5b487c91c2a 0x268a1a0c6b30d56)) (q (w 0x1acc17a834101e2 0x1de35580770b6a 0x4282078c2130ffd 0x1994430407780ee) (w 0xd0632f886a85eb 0x1adc359807711fd 0x208c24b906680ef 0x153c2a887471342))) (q (q (w 0x25d44c189190b92 0x126603b852d0d66 0x130e16687591909 0x211224cc4992141) (w 0x331448c88230406 0x17242a8854d200e 0x1acc4ba80770d66 0x1266359899d0932)) (q (w 0x199643081f11079 0x20dc40a81ed10b1 0x1f660fb88088f7f 0x172444bceab1589) (w 0x1acc4ba849900ee 0x305224cc6b3133a 0x28562e187950eb2 0x260ac52d0afe)))))) (q (q (q (q (q (w 0x7a40f2818d20a6 0x8444114dc58266 0x11842b54e079232 0x10b42da8c151b8a) (w 0x16ec2d98491086a 0x2b1416689a30a02 0x16ec2d984910d66 0x1aac24c80770a02)) (q (w 0x2852230c6b3133a 0xb342dd86b30d02 0x15fc56289a30a5a 0x16ec2d984910d66) (w 0x1aac24c80770a02 0x1186359899d08c2 0x14042d98491112d 0x1acc4ce86ab0b76))) (q (q (w 0x23fc23080770932 0x2bea03bc6b70d66 0x7dc485446186d2 0x1acc49b80768933) (w 0x15ae5128cc480ef 0x1fe2078c0f112e9 0x1a0653e881d041a 0x257244bc2ef1b01)) (q (w 0x124442842f585ea 0x2f742df87ec90a3 0x2a7c5c08ea4942b 0x18545e64a7d912e) (w 0x305626085d0979b 0x3952077c0ef0fa5 0x2d246c047d38712 0x7c43ec4b498726)))) (q (q (q (w 0x371605488a28fb3 0x4122728c2db1b01 0x297472c8ebf8722 0x17ac6364ecd966e) (w 0x25d27b8c5e90472 0x2840664e079c0e 0x20fc0f888629f2f 0x182a7cdcf9b1222)) (q (w 0x4b40b64fe185ca 0x81c3fb4ff38202 0x1a047d18910a08b 0x41260f780149f47) (w 0x28fa847cda9183d 0x279c48d509b8a9a 0x4276654840093cf 0x211284fc5bf183d))) (q (q (w 0x80c41650a19942 0x1efe3df87d91016 0x1f664228c4310d5 0x303a7f6c2351fd9) (w 0x94c01d4c0fa00e 0x42962a885d08077 0x429e22282530c01 0x232a854c2890445)) (q (w 0x7ec5ff48cb89f6 0x42b60ae81c6a157 0x42be41682070fcd 0x25da858c2e51e05) (w 0x1eaa859c8470416 0x7fc438475b8eb6 0x7fc42a47ab92f6 0x146c1a950b591b6))))) (q (q (q (q (w 0x30f661e90ae8a37 0x36aa857c5d1098a 0x232e03b8bbd1196 0x36ae71d8aeb0f95) (w 0x42de6628e5718cd 0x2bae1d48aeb0de5 0x274e254849f13a5 0x76485cc4a50b89)) (q (w 0x1df4389878b2177 0x274e4e985770f0a 0xd5c6b2813f0445 0xd6417e8ae2a17b) (w 0x2b8e1288ce506ae 0x232a737c0291cdd 0x2e0444f48cb9686 0x75244bc897153e))) (q (q (w 0x3a2442a41d5871a 0x146c3344e899d6a 0x3ad61e58a888a37 0x145a466c8cd0a41) (w 0xf2c47e4a5194a2 0xac12c50bf9086 0x43065178ca08057 0xe4e1c9838d1a51)) (q (w 0x3ac60eb89bb1d61 0x31e2491c0291245 0x28440b884ed0182 0x13b61ca85570266) (w 0x2f7c7b583371cbd 0x431603d81c8a187 0x42da863c59b1875 0xcdc1cc50b78b3a)))) (q (q (q (w 0x1aec8448d8e8733 0x12e47cf50898c12 0x27a44da8c829f3f 0xdf46e186a4a193) (w 0x350414385dea197 0x433616b803b0586 0x39ca867cac50ba1 0x4fc55d4e73861a)) (q (w 0x1a9430982d29577 0x160c2e242d38d4e 0x9c42b846138962 0x434e3c885c6a1a3) (w 0x370e1be8dc31e15 0x52e001800b0295 0x38627780e115c9 0x314a277c2b90399))) (q (q (w 0xe143b84ae58c72 0x2f7a126c24d0c1a 0xad45c246858d0a 0x18d46d042b597ee) (w 0x7940c687888ee3 0x43565d48db518a7 0x435e05280a10f11 0x200a86cca970199)) (q (w 0x82c424821321aa 0x7fc4378211104e 0x56c08490d8a1ab 0x4bc7838788a1b3) (w 0x212440190d50252 0x82c109886f104e 0x232286ac1ff0422 0x1e2286dce250156))))))) (q (q (q (q (q (q (w 0x269286ec12f0252 0x2c8444f50df8b7e 0x6f61f283e1037a 0x1e240f3802521be) (w 0x200c86a891d21ae 0x436c86e8827041e 0x79c05488c89643 0x83c4018b2101da)) (q (w 0x2c8686d90dd104e 0x26941798bb90f91 0x437405081e700c6 0x81410488271006) (w 0x435448e8b211092 0x32c0b0840c9643 0x2ee6401891d1a32 0x32c6b382ed113d))) (q (q (w 0x34660ad815d020e 0x1ec0348bb91191 0x227a5dcc803104e 0xbb40b990db8716) (w 0x32c0e889b105ce 0x24fc4c48d19019a 0x15b45db81aaa1bf 0x140c5da868a976f)) (q (w 0x25a40cc831d067a 0xe2c6fb8173176e 0x6f449f82ed113e 0x21240db8087010a) (w 0x2ede1c890da8333 0x437c0428199080a 0xa409a8025037a 0x24740768bb90f12)))) (q (q (q (w 0x964248803104e 0x2140cccbb70819 0x6f417088c8837b 0xbb47b741bd9092) (w 0x71c1f283e1113e 0x6f642481bd1a32 0x2ee60e489b102e5 0xbb444f81071915)) (q (w 0x359a05ec199017a 0x2f404283e5215a 0x200c4248025037a 0x7e40fe81f3104e) (w 0x435448e8b2110de 0x41c5d9889e804b 0x3f8a05ecb69176e 0x2f40b581c70086))) (q (q (w 0x227a05ecb69176e 0x41c0e081999bbe 0x408c44f41bd976e 0x6f40b58043018e) (w 0x21245b48bb7017a 0x21bc0fe81f31006 0x9486a891d03ca 0x10c59b889e817b)) (q (w 0x662063cbb702d6 0x2edc06381b9020e 0x7cc401884916d2 0x9486a891d03fa) (w 0x2b446440c7817a 0x7a4034818d0f12 0x200c71a88c88333 0x21bc0cc88490412))))) (q (q (q (q (w 0x2f601280bd018e 0x7940c690d703d1 0x81443788031092 0x2f441381f9041e) (w 0x3240e84025804a 0x131456285ce817b 0x262478a89a505e6 0x31e0128979127e)) (q (w 0x9ac00080ad0591 0x227c3c482ef081a 0x3aa464083e1031a 0x31945b085051726) (w 0x2a7c49f89891846 0x944bc89a5112e 0x31c40181f510de 0xbbc56240c7904e))) (q (q (w 0x6f617188c88333 0x17240cc889f169e 0x24fc4d28a9f018e 0x2692063c02512f2) (w 0x262406385cd0ad6 0x31e0128979127e 0x66444f82b71651 0x3d142df8b4f0ba2)) (q (w 0x200c4d282f3098a 0x209c06388490402 0x31e0128979127e 0x2e2424b81bd0c99) (w 0x24fc4c485d10b9e 0x666063802512f2 0x6f60b7812f1791 0x232444bc0ab0f4d)))) (q (q (q (w 0x3b4c0b64b21a1ba 0x102c1558b2103d2 0x39f40de8bb705d2 0x142442481ef10de) (w 0x200c2ad85cd198a 0x375c0cc84c516b2 0x944bc893f1312 0x6ec0b640c7818e)) (q (w 0x31c4d241998b9a 0x6ee2b08c14818f 0x21246628dd71349 0x25e449f8989040e) (w 0x200c063891d004a 0x193417288c8837b 0x13142e88b89092e 0x24fc4c481bd134a))) (q (q (w 0x387a0dec02512f2 0x26247954b218016 0x6f40128979127e 0x21bc24a8c489727) (w 0x200c103884903f6 0x24fc4c48b891726 0x944bc81bd0b9a 0x25e42e780c7123a)) (q (w 0x23220dec1bd004a 0x6340c787891a4a 0x21bc1038849037a 0x24745c9880303f6) (w 0x364c3c441bd818e 0x21bc71a8f0101da 0x209c106880303ee 0x31c48e82cd037a)))))) (q (q (q (q (q (w 0xfac7914b939192 0x2c0c4f94c498b5a 0x227c62489ad0786 0xb2c6a482dd04fe) (w 0x239c0178d9306c6 0x38c448181750f12 0x38d47778f0101da 0x26245c980010152)) (q (w 0x200c1018849127e 0x209c0fb886f041a 0x25e4063891d037a 0x1ec7cb49f3804a) (w 0x33142e4846713e6 0x200c10188491e2a 0x209c0fb886f041a 0x25e4063891d037a))) (q (q (w 0x2c0e4c4893f004a 0x2e4e03d818f0391 0x173c6c8850513e6 0x200c4248f151606) (w 0x7dc106820310de 0x31c48e81bd104e 0x24fc4c4802512f2 0x31e1458b16804b)) (q (w 0x20520deca9d1181 0x51c44148c183ea 0x19b452a8b4493e7 0x9443004a559cda) (w 0x2c0e6bb81ea953b 0x220a624c66d1689 0x772645c143027a 0xb7c0004d1994a2)))) (q (q (q (w 0x35de3bc85109acf 0x15e26efc4d50af1 0x2d345ef477f8efe 0x1c71e4df78c12) (w 0x36e66dc8e1f801a 0x38c631c82ab0db1 0x234271ec6091855 0xeaa791c8150236)) (q (w 0x27e27b7c2a5053e 0x36442e749f99952 0x3e5e1828a849953 0x3a4a7f1c0ed1105) (w 0x43c0b65023982a 0x43562d685cca15b 0x3a4a86bcf7b1249 0x30ac5ed4e93944a))) (q (q (w 0x5286dc60917b7 0x3c7286fc00f0026 0x9f40b98171005e 0xbc41cb8043140e) (w 0x177a13ec615179a 0x185433f8bd718b2 0x61c3bf89e8872f 0x3fdc75888f4979b)) (q (w 0x3ac61438e8e98b3 0x217a78ec3d71b51 0x222e0f882071116 0xf4c1ed89591219) (w 0x2434563881892b3 0x342563c2070402 0x217a7fbc0a7007a 0x36a44868f191432))))) (q (q (q (q (w 0x37a453b82229433 0x7c4445885f0e02 0x36a44868a191076 0x28661728ff7124a) (w 0x217c38083b103cd 0x394a1d8c1f11116 0xa2c56c470191ba 0x9bc06982c30936)) (q (w 0xf6c1ef888d0086 0x1c0448683b11076 0x19344a78a190572 0x19f2137c2e50c9e) (w 0x16fa1c0c48f0702 0x7821d8c2e50e02 0x37a460b82c91962 0x217c0c88edd0152))) (q (q (w 0x243410581ff1076 0x9bc262894b0762 0xb944a789250702 0x20ec777885e84df) (w 0x360a1c0c20303ee 0xf642068d4504f2 0x24342df8e5307aa 0x2064172894f0702)) (q (w 0xe0c6e7426f84de 0x19f42df840d1c82 0x253c172826f091e 0x2137c9550002) (w 0x82441d83819e62 0x3f043fa8213121a 0x19f21d8c26f1296 0x8c0c8848f14b2)))) (q (q (q (w 0xec409781e903ca 0x7ec1c0890c87bf 0x9bc3fa83df10be 0x217c69288b88703) (w 0x1fd41c0883b03de 0x3b14191438184de 0x1dac58f43df8322 0x217c1ef867d1117)) (q (w 0x20ec106890d03ea 0x1fd41c088190402 0xdfc70c494b84de 0x1bdc0f4894b1de6) (w 0x20ec42f83df0cfa 0x83410081f5121a 0x1fd400183811032 0x1ecc4aa437f84de))) (q (q (w 0x8040de88188703 0xe0477987c11076 0x222c1d8826f0fea 0x6446b981e4837b) (w 0x8040fa883b10be 0xe541c688190552 0x19f413787f5129e 0x102c2048271037a)) (q (w 0x285c0cf8d2c8703 0xec633e837f14ee 0xee461c80e91a59 0x217c0f7883b1df2) (w 0x2d5c44682a90762 0xdfc13787f5129e 0x102413881bd0cfa 0x5321c0c3810816)))))))) (q (q (q (q (q (q (q (w 0x3be442f81e51afa 0x2b1c40c883b03ea 0x1fd420483810716 0x6f433e837f04de) (w 0x206453688dc829b 0xf5441d888d0402 0xe940a683d712b2 0x9bc3fa81bd0cfa)) (q (w 0x375c6629026829b 0x217c77388b8837b 0x1fd40a6890d03f6 0xa40b6414d84de) (w 0xdfe05f8f8484df 0x7221c0c60d0c9d 0x142408743b18202 0x10bc22f90ac821f))) (q (q (w 0xf7e1998e3287ab 0x111a37bc38d1f31 0xe6435347b3805a 0xac16143998d42) (w 0x3dc18c402b858e 0x3cac0dd8a3e8f83 0x20662c385768feb 0x30ba445c7b30591)) (q (w 0x115c3d9426584ca 0x92c1c082c90bfa 0x1aec33e45fd8c1a 0x180c4e2467d92a6) (w 0x22363268647059a 0x3442398c7610e61 0x2ddc3d947619612 0x34a46f58a990592)))) (q (q (q (w 0x22e61c58a828f67 0x252e1ee83db1a51 0x3434742869519f1 0x293c3c2873d0246) (w 0x253e26a87810f72 0x1d9a4accb430b99 0x2fea4e2c52f0a66 0x285e29b85c714d2)) (q (w 0x206250cc3c11c2d 0x2c5c12c481982fe 0x19b460d4a598596 0x2b1e0568cee94db) (w 0x232a60bc4bf1685 0xbea5e7cbcf0a9e 0x30be6e582cb0146 0x1e4a4dbc9b707f9))) (q (q (w 0x323a09fc13f028e 0x19944874c398786 0x268c2c688448ccb 0x24141b288ec991f) (w 0x21bc012872c9963 0x61c4804d2d91ce 0x3ed44884d7d92ce 0x8d431c8abe9b07)) (q (w 0x373e5199040957f 0x3a126f4c2df189d 0x385e28a8deb949a 0x5dc7934e338236) (w 0x29246414e41a082 0x15747b54ec59d0a 0xd8c1b288271356 0x3b9e49f898906b2))))) (q (q (q (q (w 0x23a777c1230a2d 0x3440698ef380c2 0x2d465a884c69df3 0x324a539ca730811) (w 0x2cca78cc36303ee 0x2cce0b5816f08ce 0x3ee2245c06d0915 0x2b12793c38506f6)) (q (w 0xb643f44ac59362 0xc2c12382c31e63 0xd3c5578f7e8617 0xb2a7bfc313044a) (w 0x2c942894f85876a 0x25cc0fc8820964b 0x7dc6c14f9990d2 0x360e827881d10c6))) (q (q (w 0x38641a78f850001 0x25327bfcf7f0696 0xc2a4a6ccc5180a 0xd2c56180010512) (w 0x25da144c34f1efe 0xa2480c434b9fea 0x246c7b183fe8513 0x36be6d78862869f)) (q (w 0x25da7bfcbd512e1 0x1f48014f5d9eba 0x354445e4f858006 0x3ed62fd897e9aa3) (w 0x261c7e0c2e31c29 0x41061718f8c9fef 0x34a2827c77712cd 0x274a7fbc2e11fee)))) (q (q (q (w 0x19b477150ad830e 0x438e143899ca1c3 0x235a872c2e70819 0x298415a48d79dae) (w 0xdf47ca4a61847a 0x1a0c28d80529f2b 0x1032029c37d061e 0x38f449d451b85c2)) (q (w 0x43a608d8514a1cf 0x373c5cd50eb8a6e 0xde46d384089b9f 0xa26144835486f3) (w 0x170a2fec2df0bf9 0xa241a850ed8a6a 0x185630a864e8513 0x1012568c5ed15a1))) (q (q (w 0x1fc2877c2ed0722 0x30f441b885903de 0xde2198036a1e3 0x338a7a3c5471e8d) (w 0xbc41264ce3800a 0x2c860078b20849b 0x298244bc285112d 0x3dec6674a619c7a)) (q (w 0x37de71e8df6999f 0x29ca844c6b12111 0x38545624a7387ae 0x3e1611a8f84958b) (w 0x2ef25c8d0071721 0x3b5c63d4bbd9ef6 0x116e7bd845a98f7 0x2f92803c59b2085)))))) (q (q (q (q (q (w 0xf1407e4be5849e 0xf166158eec81fb 0xb4a70fc2411c3d 0x178c13242d3883e) (w 0xf5623183d484cb 0x2d42070c41701c1 0x8d48264b51885e 0x232e7bd88ca9ddb)) (q (w 0x1924821c5f30c51 0x18d43d3806d1b32 0x366616c82870586 0x422206ac69301a9) (w 0xd7407e504d9c7a 0xd7671e8c7681fb 0x3bb25a8c43316a1 0xe2c00342d785ae))) (q (q (w 0x18240aa4c778722 0x3bb60c981e482ab 0x2152844c5350df1 0xb347924b0d961a) (w 0x43ce1b486f89e4b 0x102a330c6610a41 0x26ba87ac2d5162a 0x1847ee50f79cc6)) (q (w 0x200c61a88269fbb 0x43844384c3590de 0x36f400050e190c2 0x3ea67408fa89b7b) (w 0x33ec7ef8e5d06a1 0x33ee58f83830d26 0xcec1ef86191535 0x10341588cfb06f2)))) (q (q (q (w 0x36f458f876b0706 0x1866128800086f3 0x10320aacf5902a9 0xe0c699476b85c6) (w 0x5521bccb1f06f2 0x415c47b41559c7a 0x3eec537881c8707 0x41ac75f8f9894df)) (q (w 0x2c247d74a9b92e6 0x206c08a88d89613 0x33ee04281ce963f 0x6ac0d2806303a1) (w 0x204c1b98904834b 0x180401785269b7b 0xa1c015402f888a 0x9a61348bd28a4f))) (q (q (w 0xb0a5e9c0690355 0x2c0574f998556 0x1eac48f4fdf800a 0x415e58688708f57) (w 0x269a658ccb1119d 0x239448d90f986ca 0x140e2818690a1f7 0x3e2348c3651905)) (q (w 0xf4448340f9825a 0x72a553caa7106a 0xb7c79841a5834a 0x307c59b8ccc9e63) (w 0x32e61e18cb8a1fb 0x220a399c7330f45 0xeb287fc1a1033a 0x13541828579145e))))) (q (q (q (q (w 0x440e17e8a62a203 0x194c2ea85dd0cba 0x441e35689a8a20b 0x30da732ce651359) (w 0x26c464a40498092 0xde433e4c378a02 0x81c3fc448f891e 0x32566b4883f1222)) (q (w 0x35a6097802303d1 0x1852884cebf13d5 0xa34617461585be 0x171c2598ee8985f) (w 0xa64393510b8b86 0x44361d483a700b6 0x443e405837310e1 0xd641a98e55028a))) (q (q (w 0x39c60a28e709cab 0xd9c092811f15cd 0x44268848c1e95cf 0x1652888c6bb10d5) (w 0x13044a64595890e 0x94c165494d9e86 0x37d43a38f12a227 0x1b3c5c84f13980a)) (q (w 0x1dc35f4b918c8e 0x20b43df8b7ea22b 0x30dc63e511790b2 0x39e443691198c12) (w 0x446e433885d147e 0x21644058373222d 0x4e46728000a22f 0x175c3988306a23b)))) (q (q (q (w 0x29b42ba865701be 0x21c443084d521c2 0x37c88e885e81bf 0x1df419f835906da) (w 0x21c437987d50fc2 0x37e1bc885907a2 0xb3461e8f1110d9 0x1a641fd83fd0c06)) (q (w 0x1d644e0911701be 0x2bb437987df0fb6 0x20b41bc885907a2 0x446c73d887110e6) (w 0x21745a18a3f198a 0x36aa06fc57f10ce 0x444442b4307860a 0x20b406f8855060e))) (q (q (w 0x21bc5a18861198a 0x21b473c911910e2 0x219c42e8a3f10e6 0x180c3158adc81bf) (w 0x22221e8c64f0c9a 0x37c434473189aa 0x217e1c48f0c81bf 0x217456ed0490f2d)) (q (w 0x30f6004800f0026 0xe445c48049147d 0x16942d682370472 0x2c1c4d040498b52) (w 0x4042583c91911c6 0xd944714f0d8f3a 0x41261e088449e23 0x43860b8833502d9))))))) (q (q (q (q (q (q (w 0x20d288bc0a30001 0x28fa88dc1791d5e 0x28fa88ec90b122a 0x447e2d688411072) (w 0x448647d88f1147d 0x23d2891ca5f0001 0x902740ce812236 0x7bc422511b940a)) (q (w 0x3bcc06851258ffe 0xbb40238ef89de7 0x307660e81d6808f 0x277cc28b0001) (w 0x1e0c4ee512794c6 0x20e40f8890aa253 0xb7c3d9864ea257 0x264c000860d187e))) (q (q (w 0x23d9c235046e 0xbbc1c0512d85b6 0x3a145f68b1ca25f 0x1c3439c870b1462) (w 0xde41f48b5697db 0x1ece3d9899ca263 0x44ce40d8363121d 0x206a7b9cf7311b1)) (q (w 0x2524487896b1176 0x25260f888469177 0x3326664872d1065 0x319a4a4c94910d9) (w 0x388430051358e8e 0x145425089d0a26f 0x26cc3c5870d149e 0x2fec5488ca093a3)))) (q (q (q (w 0x1fd44bd4a9189aa 0x81c1058829100a 0x44e64c689430406 0x44ee4bd82131009) (w 0x31fa89eceab1709 0x124c5c24c7f8ca6 0x82c40a513f9b42 0x20fa8a0c809103a)) (q (w 0x2fd41d551438406 0x451666285ce97eb 0x3b7469281291959 0x2d72656ce351e02) (w 0x29e64768a791a7e 0x2d760f2818d1105 0x246c40081fb10d9 0x1fc40de88c09a7f))) (q (q (w 0x6f2460c9151216 0x7ec3f187f30ff6 0x2c62460c8c103ee 0x33e28a3c4d5129e) (w 0x2b46c451498cda 0x43419c81cc9b13 0x15e2086c00b00f6 0x453626a914b830e)) (q (w 0x396a8a7c4f902d9 0x17ac1aa835704f2 0x320c4da89ba86ab 0x37f60028dfca2a3) (w 0x20ac4398fcf16d5 0xaec24b81cca2a7 0x13fc8a7408b8116 0x2ff66818bfca29f))))) (q (q (q (q (w 0x2454681c1f11081 0x17442e68b5501be 0x1efc2a890f10376 0x340c43351559f36) (w 0x7c43cb4d03922a 0x6ec4ac51579106 0x456609c8ce492b3 0x456e266849f0ae5)) (q (w 0x388e2fd82791c45 0x9ee234827b0c39 0x1d4428787e113ad 0x4d46fe44699d8a) (w 0x45761ac8ad48a1f 0x457e0c7818d0f31 0x52510ca211905 0x4f40a181df041e))) (q (q (w 0x115c3308c5ea2c3 0x10e405c88a70872 0x31cc4548bdf0cfe 0x182471e8e15227e) (w 0x397472c8d088173 0x19fe2a785d08cc3 0x2a47838de303d1 0xf841f28010914f)) (q (w 0x31bc1da83569bc7 0x44dc6a080050062 0x3f5c4b943579c42 0xc458182549faf) (w 0x94454e8d41005a 0x4bc60681e0805b 0x29746905137815a 0xb248438258a2c7)))) (q (q (q (w 0x141bc82e10152 0x421e08881ea84b3 0x102a8b2cc411a6d 0x150c58447018e02) (w 0x310413c8d289613 0x459470a840d169e 0x1d828b3c6c122cb 0x25c784476186d2)) (q (w 0x391a04bc1db03ae 0xe2c6944f098d5a 0x308c60b8df4a2d3 0x3c1c6ad8788a2d7) (w 0x1a744d5516d9866 0x2b40558788a2df 0x45ce139840ca2e3 0x2cea8bac3691355))) (q (q (w 0x71a8bbc5cd16e6 0x37242e35179866a 0x375c5a19026a2f7 0x166479f8b42a2fb) (w 0x433c2e745998ab2 0x433e0e181729e7f 0x349471390dd18a5 0xb8c8b34c539192)) (q (w 0x45fe44d886ea2cf 0xd1a8c0c6bb133d 0x76c437518386d2 0x298c0888fd1230b) (w 0x26cc3a283a705fa 0x24413f83fd0ea2 0xb241618dcb06b2 0x177449f82511b2a)))))) (q (q (q (q (q (w 0x43748c251879192 0xb8c4d251858222 0x15403c8ed0a313 0x1560da86c9053a) (w 0x45d41a340798fae 0x1e54315873d1b42 0xa764d685c518d6 0x150c614822b0cf5)) (q (w 0x1b2425984b109ea 0x1f542e28d110d8e 0x43a2115c5930f16 0x36c68b44b38a76) (w 0xeac1d48f6f0502 0xa061c7833c81b7 0xb341718cc31239 0x102c48e44f59192))) (q (q (w 0x28c41d583bb0786 0x1644193467b8e16 0xff436285350a66 0x1f542e385c518ea) (w 0x1d2c3a287910ea2 0xc9e49e83c30756 0xeac6db90d30e95 0x10341dd8393176e)) (q (w 0x255c193891d0816 0x3f9c63588491ab6 0x2a48b8898912f2 0x19ec0ec886f1192) (w 0x308c44543278122 0x15fc1358a9916ce 0x18ac31a86c9113e 0x10345a7893f1312)))) (q (q (q (w 0x180c8b7467b9192 0xd6433d86491b42 0x26944cb84f5081a 0x1f543a489c1133e) (w 0x5b233dc3ab0e8a 0x14246cc8091230a 0x227c6dc8ed3073e 0x18ac32688c516b2)) (q (w 0x26242bf8c7d0d92 0x2d3c1bc86c1127e 0x13d42e688c9081a 0x19ec29689a5132e) (w 0x1d1437687d5133e 0x102a33dc3ab0e96 0x19ec445c3bb2312 0x44fc4d5467b9192))) (q (q (w 0x36544738ee706ca 0xff41ac89a5132e 0xb341d587450ea2 0x24745dbccc30786) (w 0x232233dc8c90cf6 0x1ae44b44bb7976e 0x1714661c58518eb 0xc9a688c9791fce)) (q (w 0x9ac46282c90c56 0x19ec4c48a9f1bc6 0x232427a840d0816 0x164c15c8bba864f) (w 0x1e24193884907ea 0x2d3c6888f030076 0x26944cb84f50816 0xeac3a5899f0f22))))) (q (q (q (q (w 0x25e436083a51192 0x222c5db891d0cf6 0xc9e4648bb7123a 0x26b427ac6ad133d) (w 0xe241a94327864e 0x222e35d890286a7 0x240a5dbc2e51349 0x19ec4814bbb864e)) (q (w 0x19ee464827f0516 0x3392688c32b14c5 0x45b44ab4d178262 0x240a6e4cc531b92) (w 0x434e01286bb1906 0x182478750e986ca 0x93c12880d49e1f 0x23245db8fe6a2db))) (q (q (w 0x45be35689ac976f 0x13d44d68caf18e9 0x2edc4d282e3123a 0xb3401288c9133e) (w 0x255a5dbd1811206 0x2c2463a5175a2f6 0x180c30489ab06d2 0x7928bdc9ad004a)) (q (w 0x1cf41a391858222 0x17146e48fe6a313 0x330c2dd80250b86 0x102a661c99f0f2a) (w 0xda448e89ab02aa 0x330c8c4835906c6 0x2edc12186ad135a 0x265c4d2899f104e)))) (q (q (q (w 0x462631085fc9b93 0x10346f182791706 0x45ba8c5c40b1ab6 0x330e4cf87591986) (w 0xd8c66190d322dd 0x372c3c4918b123a 0x23244c48dc90586 0x26944cf8827176e)) (q (w 0x2f6444f4cc3932e 0x298c1e1832b230e 0x1ab41438fd1135a 0x365448e82c31b96) (w 0x232449f837904a2 0x265c4cf8bb7004a 0x4f47f391749b93 0x372c16487890152))) (q (q (w 0x29143c883470486 0x7943a887570222 0x944648363105e 0x21244138bb70b76) (w 0x1e266e488e71986 0xc9c63ac17f18e9 0x9446482c304fe 0x330c424899f176e)) (q (w 0x227a661cdc911ce 0x1ab48bd8fa1169e 0x1e2448e8cc30496 0x267c4138bb71192) (w 0x37244738997134a 0x1e246c98d608f13 0x1723c4cbb71192 0x1e545d080db0e0e))))))))) (q (q (q (q (q (q (q (q (w 0x17143a2877d0232 0xf2c1158c6b053a 0x26b442489691cca 0x200c7f3818d033a) (w 0x3b7461382430d5a 0x5d4193827f0586 0x22946e488e70f12 0x94464893f127a)) (q (w 0x26944cf8827176e 0x1764cf888b132e 0x1e543c6870700f1 0x26b473283cb0b8a) (w 0x9fc61386ad033a 0x200c4cf8fe7064e 0x5d459090dd1c6a 0x2edc01288c9127e))) (q (q (w 0x240c02e8c531092 0x29d48b84079a302 0x79206dc8c9058e 0x232406d828d21ba) (w 0x267c03c805d176e 0x2c2c13f8bba80bb 0x61c4454079858e 0x1ae44b4858513a6)) (q (w 0x21bc01286ad135a 0x232202ec99f00ba 0x172a03cc02500f2 0xd94603852d119a) (w 0x190c4d5899f0c52 0x326c15e88e70c8a 0x317c3008a9d0bf2 0xb8c48e80251312)))) (q (q (q (w 0x23244ab805d12f2 0x316c27d8c2281b7 0x25e449f89890a42 0x419c4d5422b80ba) (w 0x1d1c2a788270972 0x1ae4115852d0aa2 0x24fc4c485df0c3e 0x36c02e8979004a)) (q (w 0x23244ab82e3123a 0x239c8ac882681b7 0xd64464836506e6 0x26ac2a78f6a8457) (w 0x1744bc83590456 0x37dc19b8f6a8457 0x5148bf429d8a9e 0x944648a630222))) (q (q (w 0x399402a8a188f13 0x6f450d88491d5e 0xcd41958789073a 0x1744bc893f1312) (w 0x1f5c38187511366 0x9411584010ea6 0x26b448e83c312d2 0x39940bf8df88f13)) (q (w 0x26b4012884907e2 0x308a445c90312d2 0xa743c4888b198a 0x1ab435c86bb1206) (w 0x8ac200899f0ea6 0x36c22084450096 0xb9448e889f1006 0x262417182df05b2))))) (q (q (q (q (w 0x25e401288c9127e 0x2694166895700ba 0x24fc611895681b7 0x8ae02e89791312) (w 0x2d3c3ac90e91239 0x18d4610889f0fbe 0x9b431488e70c56 0xb0c627848b04a2)) (q (w 0xf2c2e8867b00f2 0x460448186bf02fe 0x331427d88490a42 0x25a463384391356) (w 0x401c4288ac518fa 0x9449f89890456 0x255c464805d12f2 0x36e27a89ad01b6))) (q (q (w 0x10348498d7b073d 0x8ae1bc840b169e 0x410a06dc0db1349 0x228c193426d8916) (w 0x1106481802504fe 0x33148a284b91901 0x187c0f28b2301ca 0x2b48b88d41031a)) (q (w 0x143449f89890152 0x22dc4378e27134a 0x1aec48186b912d2 0x25e406d802511ce) (w 0xb2a222c8c900ba 0x21bc12184450882 0x26cc52288b7068e 0x46c1b183fd0ea2)))) (q (q (q (w 0xfc44b481bd104e 0x262447386ad0d72 0x1744bc8025127e 0x240c4d280db1192) (w 0x110648e83bb0d76 0xfbc0de8f591679 0x1ab47ed8da707e2 0x24fc4c4844104a2)) (q (w 0x1744bc89a51192 0x462446244418d76 0xf8444f840d1a8a 0xb8c06d850d153e) (w 0x122e4d288c90882 0x1aec1fa8485113d 0x2694464844105c6 0x1ae413644858916))) (q (q (w 0x2c5416186490c9a 0x2d3c24282870c6a 0x2694464844105c6 0x18a435c847484db) (w 0x192432685f30972 0x4445458e648883 0x34b41a386c922e2 0x1d4c4d98a450fae)) (q (w 0x18cc77383fd0ea2 0x24447384410c56 0xb0c163824304a2 0x26b41e580db004a) (w 0x102c48e88491206 0x25e44d286bb0d5a 0x11d6464826d00ba 0x26b423a8c750cf5)))))) (q (q (q (q (q (w 0x1744bc80250d5a 0x11d642486bb1206 0x39940bf8055064d 0x1ab44d686b912d2) (w 0xffc3a987030fae 0xb9448e88031552 0x212423a82cd05c6 0x240c4d280251192)) (q (w 0x11fc76844758d76 0x32e42bb829f00be 0x121664287510efa 0x3194219808d202d) (w 0x30d471384850afe 0x25e44c481bd064e 0xb9416c893f00ba 0x247464287511366))) (q (q (w 0x9416688c905c6 0xafc09d8444864f 0x21bc0f381e522e2 0x26cc1938175030e) (w 0xb8c48e8c850ea2 0x240c06d8025059a 0x26b435d847504da 0x25a446489a50d5a)) (q (w 0x2b142b540258d72 0x1e422082c281b7 0x3aa40ba82870c6a 0x10cc28284c50396) (w 0x36c63285cf0b9a 0x2694464893f1312 0x11d4136805d12f2 0x964cb899f004a)))) (q (q (q (w 0x3f8a02ec59d0b99 0x369c8bc407980d2 0x9b60308e7504a2 0x34c4193c2d91235) (w 0x1f5c089883704da 0x7743858a31151e 0x1ae4490890f030e 0x216435980250d5a)) (q (w 0x1aec4768d351106 0x24473a8d450222 0x2a9403c82510586 0x246a136c37914c6) (w 0x4ec057844585ca 0x2a94161826d0016 0x9b6531837904a2 0x94485e86b306ad))) (q (q (w 0xde4136828d1216 0x111622287f084db 0x12ac3f881f503b5 0x1dcc48d851505ca) (w 0x1a743e787c50e26 0x180c743891f0a76 0x180442c8815121a 0x4d46b28d490bfe)) (q (w 0x364c01881410052 0x4441ac826d0006 0x9441bc8a631cea 0xd5c737426d8d76) (w 0x1aec1288c6f1106 0x189c6a2447586f2 0xc346e683a317b2 0x9b435d825106f2))))) (q (q (q (q (w 0x52c23a448b82a2 0x9440e9848b18de 0x52e34981510d76 0x111c22b864b1235) (w 0x9e46a286211546 0xcac1d18bd904d2 0x9545a58cdd1a0e 0x242c349814b10b2)) (q (w 0xde435d826d04a2 0x3cc448d414b82a2 0x34c414382c304d3 0x24541868dcd070e) (w 0x247c35d826d04a2 0x246a1d1c3790296 0x247c1d1831b1b86 0x1aec13682510296))) (q (q (w 0xc34134414b86f2 0xde4459826d122a 0x39040e3883684d3 0x24403c80611242) (w 0xa3442c8aa50d5a 0xcb419781110262 0x9a418d8c6f044a 0xbf447682511216)) (q (w 0x52c40a850f04da 0x1e61bc88b30d76 0xb0c19583851d61 0x52c40a80791b2a) (w 0x22cc1368251122a 0x3dc292407986f2 0x373418d80ef1b5a 0x18a2077c23b05b2)))) (q (q (q (w 0x8cc617806d0c86 0x429c07787e9061a 0xde448a890b0f0e 0x1acc868826d04a2) (w 0x3a6a036caa50d76 0x247c49081db0cda 0x370c35687f103ea 0x4e461780a3102a)) (q (w 0x386442c811119ba 0xc341958d3b18de 0x94448a890b0fd2 0x1acc012826d05fa) (w 0xc9c04883790d76 0xde4552806d0baa 0x1b635d86b321a2 0xaa418689f318dd))) (q (q (w 0x2454868806d051a 0x9b435d825106f2 0x189c5ec406d8d66 0xb0c19582870fd2) (w 0x1acc03c806d1b2a 0x22cc128891504da 0x1b61bc891906f2 0xa54118812b1679)) (q (w 0xc3c798407986f2 0x79a077ce751b2a 0x6bc379414b9fba 0x2d6441241af8362) (w 0x208a0d8c817103e 0x1aec4094269806e 0xb8c40a83c304db 0x18ac32680011046))))))) (q (q (q (q (q (q (w 0x1a5c3e387d70d86 0x1d1c29682690c06 0x151c0d8881f102e 0x205c61141b1904a) (w 0x6c43794269903e 0x19b434b87c70fae 0x2d0c4158077004a 0x180c134857f147e)) (q (w 0x1d1c2a6852d006e 0x153c414881f102e 0x1ad40124037904a 0x9a61dd8ff08363) (w 0x34da01bc0371045 0xde41718f911c02 0xc6e01b85d0861b 0x2e6a193c2fd1ce9))) (q (q (w 0x1c4c0368e71040e 0x38ec18387df1022 0x1494411826d0222 0x308c2d384fb1012) (w 0x2d6401b88211052 0x13143f1881f102e 0x9b641580250636 0x9b463e80370b99)) (q (w 0x9b601b8821103e 0x31b433088971b0d 0x34245eb8337069a 0x14943048f6b17be) (w 0x206c35c88228637 0x1acc411426d84da 0x1ab4411426d84da 0x9b6412826d065b)))) (q (q (q (w 0xcbe03b8a431685 0x320a1a6c3591b29 0x361a1d1c3c30fa2 0x431c265447589d6) (w 0x3a82245c4911fd2 0x13d6182873d0dde 0x20346c982e51049 0x3c0405481e901da)) (q (w 0x88a2b5c80f1c4e 0x20322ffc18f031a 0x161461c464b831a 0x16042c18a708cf7) (w 0xfdc2b591408d6b 0x15ae340881d1f6e 0x3c1c6198d5b1019 0x1f462df88248f13))) (q (q (w 0x1bc40782e1184d 0x205c40680a103ce 0x2a440748039866 0x3eec401813d03d2) (w 0x200e40e856b102a 0x3f4c5b48b811d15 0xf5609783d4904f 0x2126412811b11c9)) (q (w 0x135440d853b12d5 0x413a428c5150a2e 0x21be4bb884913ca 0x222e749909b1845) (w 0x375c7498a3f2049 0x232c1979118913f 0x92452d0d71dae 0x45413646b78d6e))))) (q (q (q (q (w 0x198e33185249193 0x235c6c885631651 0x235e5f681d6919b 0x2ef2355c6ab0049) (w 0x107c21388e78a9e 0x243635980249207 0x2f0a48ac2ef11b9 0x2fec33e48c99192)) (q (w 0x1c7a48ec52d0a9e 0x1aec4d0493d8342 0x47437284f0927f 0x256403b8f2a92af) (w 0x340c81049598aa2 0x24624b4c7bf21e2 0xc1c48f46b38d66 0xb940368b8511a2))) (q (q (w 0x1fd449089171166 0x45f448784c51216 0x1efc8788d031216 0x9448d88371f36) (w 0x435c4ac46b38d66 0x25e64a4891a92b3 0x5ca4acc50d12b1 0x9ee13d861d04f2)) (q (w 0x21746eb80df1e55 0x42bc6808b888c3b 0x340c73c912b1e56 0x3e6c4bc84c50f7e) (w 0xb944594989a1e2 0x17445c484970c9a 0x242c4bc84c51e56 0x3e6c3df90f11a06)))) (q (q (q (w 0x48c79049799312 0x265e25485769313 0x267e08d856b1e45 0x38e24d2c56b1029) (w 0x3f4c41381f91bb6 0x16ec7dd8c1f207e 0x26ae7608d2e904f 0x144a4d6c2e118f1)) (q (w 0x1acc47649f38a5a 0x286614380008d67 0x1f8a50dc03b0001 0x202a3f1c7e703ee) (w 0x1f8e3f1820d03f6 0x393a521c4a71a31 0x1b448b4a8b89aa 0xea258ac3791553))) (q (q (w 0x266a594c1870786 0xd6c8864b9b8d5a 0x2e1a5dbc263060a 0x27440ed84ab094a) (w 0x392a5c3c1170a6e 0x289c44d4bbb85b2 0x36ec4384a27896e 0x13862708024977b)) (q (w 0x92187c30f0049 0x19a401246838d06 0x17662ec80248cd3 0x1a32345c6530d15) (w 0x194c347468d8ca6 0x177e32985de8d1f 0xc62333c6670049 0x194c27543198ca6)))))) (q (q (q (q (q (w 0x137626e802489d7 0x92274c65309d1 0x194c35f44e589ca 0xc76329831c8d7f) (w 0x177218ac3150049 0x194c58945dd8ca6 0x2d6e3298b5a9627 0x925e1c65318b5)) (q (w 0x304c01248a99152 0x2f663298c7c97af 0x952609c65318cd 0x194c64442558ca6) (w 0x30be3298c3a9843 0x31ba61ac6531919 0x194c63d4c398ca6 0x15ee329857a9877))) (q (q (w 0x3882627c6531cc1 0x194c7414c538ca6 0x1846329861098b7 0x104a633c6531c91) (w 0x194c2b844138ca6 0x31be75e80248ae3 0x248a63ac6531fd1 0x194c82e49238ca6)) (q (w 0x31f63298dd098f7 0x3d9a190c6530641 0x1dc0124c898ca6 0x1fae3f5802480ef) (w 0x4342646c6532185 0x2a1c0124cb98ca6 0x330e32990cc950f 0x9266ec6531cbd)))) (q (q (q (w 0x1bdc0124d019a86 0x340e7ca80248def 0x9264ec6531939 0x14c0124a6194c2) (w 0x341e329913480a7 0x37f268cc6532231 0x194c0164d2d8ca6 0x143e329850e805b)) (q (w 0x923e0c6530f81 0x194c1ab40b98172 0x350e70d802486af 0x926b0c653216d) (w 0x194c23a40ef81de 0xcbe197802488eb 0x92245c6530915 0x25e4012465392b2))) (q (q (w 0x256668d87f0804b 0x24024bcc29907fd 0x155c3314d1b93ce 0xe2438887d30272) (w 0x1c4610890508cc7 0x1b5417181551505 0x2c0c0198cf682ab 0x13aa019c143000a)) (q (w 0x2b401947d39862 0x10dc7338e5c8067 0xb8c8b2443789d6 0x2b2e11a8aca9607) (w 0x1e6a618cfc912f9 0x66c0cf8d7b8d76 0xcc6bd4d878066 0x364e1b2907e8067))))) (q (q (q (q (w 0x2d6a019ccf30065 0x1c7a26fc52509be 0x1f2a6c3c0331b0e 0x3ebc4884da7a182) (w 0x1d2c48f879116f6 0x14943e583070a5a 0x243407a8837060a 0x1ae448781e5031a)) (q (w 0x322c6c388ed1242 0x36ec69a81e89b77 0x2ac0f44dbb9916 0x373635c890e9b93) (w 0x389c0ba8eb5106d 0xc146e481110e3e 0x90c6c388ed1242 0x24644868dbb1696))) (q (q (w 0x2ac1468a589b77 0x15441364a598006 0x20dc64a85250402 0x34d43f88d5b01ea) (w 0x34d60f281e90152 0x205441b82010889 0x4cc713871f1642 0x11166dd8d351916)) (q (w 0x221269ac26d2281 0x3341828d91065e 0x2c5c166804d15c2 0x1bc5908d4d02ea) (w 0x2a47fe8f0100c6 0x21043cb8839107e 0x80c83c83630422 0x4f46c390a31a6a)))) (q (q (q (w 0x3d1a442c1430266 0x10a47bd852d15f6 0x5444a88a70836 0x89c1b1820d0422) (w 0x50c4428e2703be 0x2032442c111027a 0x83444a82fb037a 0x69c118822f184e)) (q (w 0x356c2ff8d5f20a6 0x69e05680ab0152 0x149407a8e9d1abd 0x325483c826d0aa2) (w 0x2a405580ad034e 0x221454081e503d2 0xbee5e08900834f 0x170c166903d0f29))) (q (q (w 0x155c409488594f6 0x14b45df83631962 0x133462a8812914f 0x28b65df8a2d06c6) (w 0x28b450882fb1f79 0x241c41a88f5114e 0x111455381a711ee 0x2a1217dcac91b0e)) (q (w 0x250a453c3052092 0x28b6210846121ce 0x73c2308c9b1095 0x268c3558ac50bbe) (w 0x339c1468065133a 0x14740ab80fb145a 0xb1c0f58d630a5a 0x326c1ce843680cb)))))))) (q (q (q (q (q (q (q (w 0x42c42240fb8a42 0xe743658439067a 0x380c18d864913ee 0x38545b680fb0a3e) (w 0x1aac18e8c130bbe 0xa34142899d1346 0xeec0328f7b19ce 0xb1c1fe8c83105e)) (q (w 0x291416686ff0ea2 0x421c1a38a4b0e76 0xd8c0a88d8703d6 0x19612582431ac6) (w 0x3dec088852d1459 0x2ac110841b1502 0x882032cd6300ca 0x3ee6b18a8114fe))) (q (q (w 0x23fc482829d1b71 0xbec41a8a2b1202 0x33f447d890711ea 0xff41218751148a) (w 0x2a9c1658b17059a 0x6840c7806f1642 0x361c0d3871f02ea 0xa1619f80ab001e)) (q (w 0x33f414ec6ad11fd 0xbee2008751148a 0x1abc47f80651045 0xb1c53f828d0266) (w 0x361c17d82cd1642 0xa1419f80ab0016 0x1ab445340658486 0x389c09981752146)))) (q (q (q (w 0x361c03281e903ce 0x19612182850156 0xa163a88a451d09 0x194165806f0e3d) (w 0x2a9c37440658156 0x209217dc18f1642 0x4cc28e89f91ed6 0xd8c0f48359067e)) (q (w 0xfdc05580650bf2 0xc6c30488248637 0x429c1b189f9101a 0x5141fb8133027a) (w 0x28e40d38ec48637 0x19443f879b0d5a 0x4f408890a70636 0x3d3a032cd8707ee))) (q (q (w 0x9441ab431b80de 0x372c5f88d36863b 0x10de001837905c6 0x2b642be843309d1) (w 0xabc31186af0c7e 0x264a274c06f0016 0x194471451f8c46 0x1b2e2ef8a7f20b2)) (q (w 0x27bc18f812112ad 0x2f141218b6d0692 0x1ce43dc90ab0c62 0xeb43a587490dda) (w 0x9fc2f68305133a 0x24dc44e89350a3e 0x1b04035804f0016 0x1ac447f82af0522))))) (q (q (q (q (w 0x432c81746318c46 0x30e428e8ad10c86 0x1e1c54e8c890592 0x1ac00585df04a2) (w 0x147631182af0522 0x61c28e863111c5 0x1bc28f86cb10d6 0x1ac447f82af0522)) (q (w 0x61c31846e98c46 0x1ba418e88e311fe 0xabc35882910a3e 0x1c7c43546318c46) (w 0x1ac4148806f0c62 0x4232318c623055e 0x2a0c39c8dcb06b2 0xeb44ce874905c6))) (q (q (w 0xc1438f886b030e 0x18c4036891911c6 0x1ac4368829111fe 0x259428f82af04fe) (w 0x1afa318c06f0c46 0x18c6311863120e6 0x1b4612890bd0639 0x2ab4374c105039d)) (q (w 0x459c48c836515b6 0x2b446c5866d0446 0x180c30686431342 0x177c31585fb1a12) (w 0x18f431f83b3076e 0x1ac456c849b1346 0xa541da86d111c6 0x24dc31882af0526)))) (q (q (q (w 0x246237fc6230a3e 0xd641b288a79506 0x1b0c3ed89c10d32 0x180c33686e9191e) (w 0x3c3c69b8ad11342 0xaf412582530442 0x126c36888e30dfe 0x18fc56c863d1346)) (q (w 0x1ac41db83b3076a 0x259431882950526 0x24dc28f82af0c56 0xd6472642938c46) (w 0x1bbc67e83a70937 0x26844eb87bd0e7a 0xb8c6e58f0f0486 0x18c618289a304fe))) (q (q (w 0x268441185571919 0x1ee43a889d71d92 0xe9c43587490e8a 0x18c448c83c30d96) (w 0x147426688e3060a 0x268c03784e90afa 0xa4447f863f0c7a 0xa4c35e86af052a)) (q (w 0x1cc157862304fe 0xaf478740738a3e 0x190c2fd42939a12 0x42c0e742bd9c1a) (w 0xff40f380248217 0x323c36487df0eb2 0xcd418d8919154e 0x367456883330c7e)))))) (q (q (q (q (q (w 0x1bc03582910d56 0x1cc35b82af052a 0x21120e7c62b0c46 0x42843be87d51966) (w 0x372c2f98669099a 0xb8c45c830d191e 0x18ac47f81cf086e 0x2b6421989f50c7a)) (q (w 0x18fc19a831b0656 0x2b4419982950d56 0x188c15782911b3a 0x1aac4d180730d6e) (w 0x188c4b280730c46 0x366a0e7c0730362 0x3bc568861b061e 0xa4414a85ed197a))) (q (q (w 0x188c355863d0d6e 0x188c4b2430f855e 0x229a18dc0730362 0x161436483bb0786) (w 0x1a7429685cb12ea 0x18ac30188ff1346 0x1adc31e863f0522 0xabc3558ad90926)) (q (w 0xc6c03981cf0c46 0x23fa274c7d50f8a 0x34dc16682e31db2 0x1adc148875109d2) (w 0xabc31186ab0c7a 0x45144ba44e980e6 0x24644ec8585191e 0x18ac2f682cd05c6)))) (q (q (q (w 0xa54007863d0522 0xabc56c8493085a 0x1aac4d186b711fe 0x246228ec62300e6) (w 0x208c1dd83c31172 0x21ac0c381150756 0x2db41a3811114fe 0x268c28e8dcb0486)) (q (w 0x29143a288e311fe 0xa4413f85ed09d2 0x1bc005800f0c7a 0x1aac1578623052a) (w 0x1cc0e7830f0d6e 0x73e31189930636 0x13343648a352141 0x268c1f08669191e))) (q (q (w 0x372c56885f311fe 0x44bc32783171812 0x2a0c1dd843705c6 0x18ac47183651232) (w 0xa54005863d0522 0xabc56c84930866 0xc3c35b86ab0c46 0x259403981cf06b2)) (q (w 0x268431180730362 0x176c02941cf8c46 0xd6428e40539a06 0x2b443418f0f1e16) (w 0x2b6424982910c2a 0x1aac157863d039e 0x264c31180730d6e 0x1cc0d889650c46))))) (q (q (q (q (w 0x29a428840738c46 0x2f9c0d581cc839f 0x1ab43588b948523 0xabe108856a852b) (w 0x21aa187cc331129 0x22c218bc84503e6 0x3ff443d431b8b52 0x20443f68db51a4e)) (q (w 0x1654362443790aa 0x3002274c66d0de6 0x147e21c851d892a 0x1414682837f1901) (w 0x79428f84330a8e 0x16745b385cf03ce 0x2f74205437f8326 0x141610888d11fa6))) (q (q (w 0x92c16e80a90591 0x16565b48cc685bb 0xca22f9c50b0d19 0x118c50f852301d6) (w 0x435451f85a508ae 0x343a075c1331362 0x1ec68743299e0e 0x328a291c1e3019a)) (q (w 0x3d1447246159b6a 0x1ab4471461b91b6 0x18f600f8b5e8c63 0x2a45a790f51c3d) (w 0x18fe0008a0505c2 0x22ba341c7c911c9 0x22406786cb8152 0x1a0c1c58cc71be6)))) (q (q (q (w 0x1fb40f988550113 0x236c10288110412 0x2392341c8330c7a 0x8243f68683152e) (w 0x237c219863d11b6 0x239231ec83311aa 0x3b74457468385e6 0x102c66382ab11ca)) (q (w 0x2392368c683081a 0x186a37fc2b90c9a 0x20cc3688811040a 0x20446ab88da8c37) (w 0x186c3f682010412 0x18f441988d511be 0x236c79587ec8c37 0x7b40f981ef1022))) (q (q (w 0x235446f861b10aa 0x7cc21b461b9066 0x236c2da82050412 0x10de419861b0c62) (w 0x407c2dac4c511c9 0x222368c8df11aa 0x10dc30d86d10922 0x237c2da8f408113)) (q (w 0x1b4631e843711aa 0x18c42dc85b517dd 0x229e31e84370c36 0x2d0c2cb84c1008d) (w 0x1b441d0839f114e 0x235446f840d169e 0x18f404484370c36 0x37c447240898d06))))))) (q (q (q (w 0xe8416388ae8743 0x39f402581c50716 0x4bc46a88df1362 0x343c0d08d7f00de) (w 0x1fb4100881103d2 0x18c421b81e70112 0x17421d0c8330c36 0x10dc1d0863d803e)) (q (w 0x18f631e84368743 0x3df4094812f1439 0x3b4c318856d1ae2 0x18f44d883a11cfa) (w 0x80440888df11aa 0x186c21b80890fda 0x45f447243a19066 0x235421b83a111b2))) (q (q (w 0x1fb4100881111be 0x1742044c8330112 0x16d43f643a18b6a 0x11348b4456d83de) (w 0x239400087c905e6 0x237c2b68a0511c6 0x7b440881ef0fda 0x22442a8833086e)) (w 0x113 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,174),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(15,14564114486),(18,864778000343646241),(19,109962371203209),(21,8486322025807343861928),(22,69823804974937088873193587),(23,8523413694331284504711),(25,968376735967207562),(26,309514329630174497402702397472),(27,1013429227599626264),(29,1040428282691068039),(32,7969898747490334834823),(35,4300385880692871854407159949525137),(36,76472860120860647828562073),(40,2535548817783202240660741470543901),(41,75264524655616365983866994),(42,63144090313623758366330402801736433681),(46,123709756735645),(50,4685796232327512740683547532599351),(54,15503646784),(57,1941675),(58,13873000950870357991512),(59,121510666362994),(60,41210814433556603670356409465697288326),(68,869294794110058529),(69,61964385023750113577902234),(74,37783211921949166198521888),(75,7890565457472423925014783756255249),(76,5050916748228279694518374927654944),(91,1085497267401105584),(92,9187564043225575850098),(94,66498631664601462463430801),(99,1058448728514699406),(106,1035928528602734689),(107,309514329630138465305336471574),(109,72846193360510444545376413),(111,1013431425616298014),(112,2028471242300489109506482273075206),(117,5132014198392018533256311145226393),(119,72846304054465343981478002),(120,1053965467771215905),(124,64987511238522682488291475),(125,64986219916900675764797586),(126,126034796605192810220724249),(133,66498779238556251163148428),(134,544757696146978173362172469387),(135,995394484165582994),(137,940939013525403965817992208413),(147,118477903405421912725274630),(159,1080982120351064202),(165,465519862299957406928664150155),(166,14362001441),(170,9187564043224099520687),(172,10671538203),(196,122407096840672632358789126),(197,2535600816706162261670368614023197),(204,68010047157495888950247560),(210,544759510679549846363074363538),(211,5111739213405217934749683654516769),(215,114852565094406978030247963),(216,1794162),(217,851277098341736590),(221,123708548259985),(222,8892357587951122882713),(223,10671571083),(226,8154433764214355206280),(231,13023919280029776404550),(234,1121515068766822581),(239,968361341193633816),(267,80273610948643),(272,873790146729820294),(273,873792345753075846),(274,873796743799586950),(275,124804368777350),(277,76171477090073694795169944),(278,14905419600110310195234),(279,873791246241448070),(280,873793445264703622),(281,873797843311214726),(288,107214464712872),(290,161630893957126),(291,1085468127255675049),(292,792729753027223687),(294,8892371075658583056529),(298,8523233532200489115763),(299,819750800968704134),(300,8486371564852415193233),(306,3874140543242767532066),(307,1666526483470770226),(308,1139540462861721661),(310,123709487775768),(311,7969682571958972121223),(314,1040455771018895529),(317,74962256302719863272710292),(318,616566985314505793359047762065),(320,75264635128894884081246356),(321,12550774955),(322,11843327641718031310870),(324,1121499123901980838),(327,30225064172449968842620944),(328,544759510679549846363074297994),(329,623997044324487282064853688491),(330,1139507474493440166),(334,16980066362),(340,1026919682966642856),(342,435807186179695350994978324614),(343,1008889885924794401),(346,1121528813870252205),(350,596758736424482141547269578918),(361,75264524628593670587252920),(363,6457139632106493821062),(366,1040427732532715665),(378,8265123235304366096417),(379,8855301948225745174700),(380,8855504605810728960144),(381,6490995051169842055985286768762912),(387,37783396492986988307603485),(388,8080642278820653785222),(389,596756014607177867081553363110),(390,623996742093032378955101233304),(391,67707778714523543723393120),(394,100617327632498),(395,1053929184693067809),(396,819754100241612915),(397,9335169515515220246733),(398,8523359632991129526387),(400,76473265944722270825103475),(401,102815008792718),(403,1040432681274695731),(404,5866771764703908732982),(406,16979787800),(407,68917073748280761432686706),(416,1053965470993203233),(421,1080987070233772121),(422,1040432131049119801),(423,96723363809152957745070112),(425,1121496924475826326),(426,8597025012095827361942),(427,8523359632990861049971),(430,9187564043226314383574),(442,3579078226248215027729),(444,1581239),(447,4624946528846954662411009099276440),(448,1085494517749383337),(449,8265006138415116664865),(457,75264044855604722401665196),(459,9335174030110903435433),(460,75264192533143952200892568),(462,1116998273120780440),(464,1013428675629162550),(465,7708108006276379231926934898696224),(472,8117274542246364078220),(482,1044962122311319761),(488,596749969571990183645884940344),(490,517519691585268614672229220487),(495,136904768463029),(504,1135012671898730652),(505,76473561164692741804105885),(519,106115489931431),(521,12618536779965616816195),(529,1085497266528428177),(530,14794739153262386675778),(544,4888645093211510583189242364878991),(546,76170259600460679507083319),(547,117661167575174),(548,126457260597382),(554,127243279833567804797796360),(557,1049465171511795922),(560,571996609764109550677863374870),(564,3579439765654531617179110517549393493321203744),(565,65289669010057027776749704),(569,8302021236950171861131),(570,4422100148680620480214831994126451),(571,7158165463545855164550),(572,128657491845258),(573,309521584070576447957808676896),(577,7707625169459994638185018889404482),(578,2535529008929148051665152995754010),(581,616566683415326501548720259187),(583,14362820694),(588,878307482668359705),(589,1085473624812920889),(593,871613154393549479221185921039),(601,12618117929805699014681),(609,15975677573690355572768),(620,8412584596254762442891),(622,118211795902578),(623,623997043992364815143595565171),(624,120410953375858),(626,118211661160562),(627,995415378779332754),(628,4237311749011185027091816076414821594164592668),(629,981901281160478835),(630,616566683046265496742223143065),(631,8744747577974642131084),(632,123324084749819053097779250),(634,1072109273214080734491128037431),(635,1693488165703065656),(641,1135043461982658740),(642,5050770654682094807741033244532761),(647,6863013050369298194547),(648,12618090910408166268998),(653,106115221545105),(654,544757698065669244457789374616),(655,37887460534932656155899285778122096792),(657,4219134909948060905287810949382198),(659,71032878224385271357874344),(684,9187564041576979857602),(686,9187505488733100589209),(687,9335174022963675136194),(690,1121523314298642585),(692,9150598488137800417432),(693,1008889883777048600),(696,6863017558368448749683),(701,121510196109427),(714,7121276464704882090038),(716,9187564041576979849410),(731,29319808829440772280672285),(735,132504104698001),(747,2900067),(748,129208120270962),(749,15705358563),(750,15436898419),(751,15705333875),(761,1117027409843101811),(766,8892371099301103132841),(767,7158106903557298151558),(771,197919140020264),(773,1085494517279621265),(776,9298280536463375671411),(777,1585320401255899168),(778,55011991564231431003709494),(779,1085481872895901865),(780,15503646887),(782,72846193360475807177383966),(786,871585959134110364018242494496),(791,200118431744044),(792,16980033590),(797,9187564032779745771693),(799,1026926828584116369),(805,48060594305462168882036760),(809,68917073725762759537336434),(810,12618009843415447429145),(815,1053965470992179231),(816,75264524642111064458494120),(817,1121514517198987417),(818,8043645194137707954209),(819,124808731189362),(820,1099002567986659442),(823,13872496542212319518776),(826,74960522092585459152912536),(829,309514329630111447007919161370),(830,14362787926),(831,136904298914000),(832,1008889889078911009),(833,869294795520090166),(834,9335174030110903435477),(837,1135043461982617715),(838,1117027411990839411),(839,1135041810500321395),(840,96718677800160054364004384),(852,1031448022679232632),(853,2072690),(857,7084387480707046834209),(858,117269494288334069109948482),(859,1532018),(863,1135035763589070963),(869,819742553087795254),(870,16174686353),(874,139104932995265),(877,14351864145614343323654),(878,1715937986266988600),(879,14499438098204019736582),(880,14315123789751604543522),(881,14942159955973048975366),(882,15089733908562725388294),(883,15089887040847405711394),(884,66497856869814173953056908),(885,309521584070576447955929595929),(886,3514655),(887,3547451),(888,13688047119174080364604),(889,14020088512500852293692),(890,3219733),(891,1121523863517569138),(892,36574286124867380446691360),(893,702640713217089569),(894,3449113),(895,7674696815060117200950),(896,8412584595155787833497),(897,3416349),(898,3514653),(899,3547421),(900,1292601819780579388),(904,864770299802165273),(905,3547423),(907,14499591230488700059682),(908,14647165183078376472610),(909,14499591248083033849922),(910,3187043),(911,96217939001483),(912,3186983),(915,3689583026114675408906),(917,224853081022474),(918,10551929453568162258958),(919,819754099772031030),(920,36574286205931623916429337),(921,2957667),(922,2892087),(924,3449143),(926,3547447),(927,2434136759790973803798492227059736),(929,3350841),(930,3383611),(931,8412728726839155589314),(934,13872496542762679066649),(935,80273610948675),(940,3547457),(941,2990435),(942,1139543209829179537),(943,132506990485703),(944,2535600813381616239697596120277017),(945,14942313105852063088706),(946,711649014735487006),(947,15052993570294320398402),(948,126453636219014),(949,132504104665263),(950,3481935),(951,132506990485680),(952,9187564045425672847533),(953,3383639),(955,284755528881373903497283764246),(956,3514711),(958,3383643),(959,1292583126337929242),(961,3514715),(963,1044962122311065775),(964,7932816110357723619352),(968,3514721),(969,131951194357894),(971,702641815480746012),(972,1116972981198831736),(973,128652659474566),(974,16174686381),(979,1085463729074946190),(980,12987070831177367224400),(981,9150593972440189042721),(982,222108664299564),(984,436897544447148049),(985,128658163024041),(986,9298010295746184970396),(987,3416435),(988,3449203),(991,864778000343957537),(992,950359589014364275),(993,122408203798455938494070850),(996,132504104665233),(997,11585118278274758623261),(1000,869298092377251864),(1001,72543851193611646823170163),(1003,3416445),(1004,104580717184546431103098962),(1008,3383667),(1009,711652313672458273),(1012,1026919683100868776),(1013,972895727683526770),(1018,9335079445720152088721),(1025,67707778701016043375304728),(1030,684627416971264024),(1036,12765583798203610259485),(1043,9187347830307059146785),(1047,11806208973589243494429),(1060,1080963976328306711),(1064,846825948315481241548315213846),(1065,1085466478122352670),(1071,1121530462734835865),(1079,39881383673095563170576202844731007008),(1082,29319698112935438443741216),(1083,1040449725516931207),(1085,819735405792378934),(1087,837749804301860922),(1089,864771402066083904),(1090,29079742750146929419105613692732178458),(1091,1950094376806252576),(1092,4464634531228745654297),(1093,9335137994166656229570),(1094,596758433233301089616807788576),(1096,981864992377716826),(1098,1008886590141939808),(1099,1085463729074856075),(1101,1288047087694561297),(1103,9335137994166656057497),(1105,10671472667),(1106,41875732783971268429745876967517388886),(1108,9187564043225643262066),(1110,1135006073687965820),(1115,86441553801713007995387935),(1117,931005870987166365753912754266),(1119,9150634522432981614804),(1120,72846082531392026856136735),(1121,132505111371949),(1122,1085497268072095913),(1123,1080950782457741345),(1124,1013393482733314071),(1125,69521647356570215791648968),(1126,5050884559977079715573459506569356),(1131,3914940843157395123115444261830678),(1134,106114684625049),(1139,9187514500331140169928),(1145,8265105217604838694970),(1153,1121522766153703619),(1158,1925234),(1162,132504104542361),(1166,846826250805483333048840445974),(1169,981902925864427635),(1175,1876182),(1182,120408268595339),(1183,16644530296),(1188,1080950782457028641),(1189,68915745429563624255717533),(1190,9187505493130475708561),(1191,859166961513258265664530341919),(1196,9150449851753615007760),(1197,9298167937122211668057),(1204,68010157901031067291451425),(1212,11806208974138261200928),(1220,13023797680638599102495),(1227,1558296054712188943),(1231,554655172754491303161277718551),(1234,1008911879848075288),(1237,3914950763908924189811467533164577),(1238,1121502421832638609),(1240,1026942225639678146),(1241,3383583),(1242,2629919),(1243,19647258430245742634549270),(1244,837748702038335546),(1245,10551947470165694996502),(1246,1121530463137759433),(1247,1292568830941724704),(1248,3449209),(1249,3088705),(1250,123314123386405015691821122),(1251,8264979067335235330075),(1252,8412692696941886718105),(1253,284753715345052483775252078609),(1254,12987052816778589241376),(1255,36574286124865180886564896),(1256,86744006622064543264923670),(1257,3579082731495297900570),(1258,3088695),(1259,13651153631026661179442),(1261,2892091),(1262,1059731987518848873676346228762),(1263,74962256293719262832951494),(1264,7379494858986439647366),(1265,1058448728514674830),(1266,1080983767806124125),(1267,1080969474154668091),(1268,10551947470165694996494),(1269,1008911880251637793),(1270,69521204589664903401562266),(1271,11437526296992653131814),(1272,2028456387322249135360833805762570),(1273,1540350375411466262),(1276,1116998272919207993),(1277,116010826260627),(1278,1121522214183026840),(1279,2629947),(1280,1445688469694595114),(1281,309514328670813196232205615135),(1282,106114214731921),(1283,1121523864993988761),(1284,19647258394216945615552526),(1285,11806713413031996907552),(1286,123709018415257),(1287,3121505),(1288,118208171548814),(1289,118208171557017),(1290,72844901894741361357668368),(1291,284755528844462396549617623062),(1292,15772000427),(1293,127005405356167),(1296,13023964301730452537376),(1297,1445708812874547232),(1298,132506252411081),(1299,3579082699059637698577),(1300,75264524628598619060584605),(1301,309521584070549411513952895005),(1302,69822771871648333361782806),(1303,2842939),(1304,3416379),(1305,2580767),(1307,29319845686888028321480733),(1308,1134987379708313724),(1309,6862904954082770862138),(1310,9298028310144627409052),(1311,9335079445721964413122),(1312,1040432131049119914),(1313,26297162180433289144352782),(1314,3383607),(1315,36574286084320138514333728),(1316,2629943),(1318,2810167),(1319,3449175),(1320,1292580927314640918),(1321,26599578080260235488083990),(1322,309521584070549423609117614102),(1323,26296202859679909463449626),(1324,8671005642625087955083),(1325,792729753295634571),(1326,106114617548957),(1327,139101174358189),(1328,9187564043226246914162),(1329,1040432131183337622),(1330,9335079443522806939842),(1331,74960116147105199498666038),(1333,9150593972441799458873),(1334,37783396492986989851140125),(1335,8264852999535111446559),(1336,14315123807345938333762),(1337,7121285480150742540412),(1338,87421510426771),(1339,102815008759955),(1340,3894616355080376231901912547934241),(1342,9187564039375808602208),(1344,14430003350),(1347,1121515067424546930),(1348,18136064257745605194104854),(1349,309520072913274905323253260317),(1350,11812552846),(1351,3416411),(1352,284754017687192385712879280150),(1353,12765664863547799822362),(1354,138551418560636),(1355,8892357580805304238225),(1356,1085494517078286505),(1357,8486511176441534857249),(1358,1040455772025577647),(1359,132504104575133),(1360,139104395731117),(1361,1044962120432017583),(1362,1040432130981970062),(1363,1135009371148263485),(1364,12886401088),(1365,864793938631483456),(1366,1135035759427330109),(1367,15503745190),(1368,19647110820264355939139598),(1369,1085473625149374632),(1370,842269899086766219),(1371,1085495067303862445),(1372,9334975834338937225364),(1373,972895731307700371),(1374,118211795427475),(1375,9335169526511208628397),(1376,1035930179481075739),(1377,16711983288),(1378,1085489020795371696),(1379,118209245339783),(1380,1135030266030686301),(1381,9298244509315087335593),(1382,1116998273120780461),(1383,7084382987553988771984),(1384,130304208887976),(1385,309520072027714081350872203293),(1386,2332704912893443004169322554933270),(1387,3039543),(1389,37783396497499936803749944),(1390,47153494062834282639138847),(1391,72846414644858892733243558),(1393,4685689757393953241241532473016346),(1394,1139543210836074669),(1395,164713282704414588596787910232872816140298),(1396,1693481561117065272),(1397,309521584070553912365539541018),(1398,9298275992726473170974),(1399,55617118538808251510825103),(1400,6789163014883785252999),(1401,55616786497414924738887814),(1402,1117021363333701687),(1403,117570471175457090184601610),(1404,8265127720761850642528),(1405,571996609764109550677930729494),(1406,8633913992245169733770),(1407,8486322025257252348046),(1408,1116976274834137143),(1409,9298244509315624296623),(1410,6863008486290155315225),(1411,96723216208178772049264672),(1412,309521583664748077784295014425),(1413,1058448728581857422),(1414,7084369466306188484638),(1415,1116999922856960055),(1416,13651108582383788974135),(1417,1117027412326383731),(1418,1499200),(1420,12765561280206010277919),(1421,8633913992245169840270),(1422,11585073225236054728730),(1423,8043600154838469697559),(1424,96768768565387),(1425,1085497268072161446),(1426,35063091916325800731099158),(1427,1693481561116835896),(1428,94905288935630121780789279),(1429,1116998270905163831),(1430,68917073748282960992985282),(1431,7084252354570109820987),(1432,94018915647627),(1433,564567458592812495182448738452),(1434,118761685377159),(1435,106115020071065),(1436,539807147055622696829560471690),(1437,9187505493132019597506),(1438,1116998273120706712),(1439,68916926151810173283926151),(1440,1121523315305160857),(1441,8412728729038447247554),(1442,13872496542762007986201),(1443,27808651527885493341773846),(1444,136903694753961),(1445,1058442130840871051),(1446,616566986015765833424005963970),(1447,12953493680),(1448,1080982672120619165),(1449,7121222421509420777611),(1450,8412728725739240865937),(1451,9150454358654328406168),(1452,8892357587952331268290),(1453,9298280537014675341427),(1454,58034306113265254154682432),(1455,15101264077),(1456,1117016417008984216),(1457,7896026206101245640838),(1458,12953518253),(1459,15101296841),(1460,106114483200145),(1461,10551929440923711389721),(1462,571997214079711165617330774162),(1463,9297861641219789971484),(1464,27808651491856696322809878),(1465,123709823754385),(1466,247615514018863101733507317766),(1467,127007620407462),(1468,1292566082363932698),(1469,1121520016703504534),(1470,16926990841650492131688462),(1471,11806479192865420607517),(1472,136902151151773),(1473,1085497268139204777),(1474,1121528813870252208),(1475,3579060199203509887001),(1476,8412728726838417309849),(1477,132502963167313),(1478,132505110650929),(1479,113647919311233919278841905),(1480,1085496168627806416),(1481,8117283551094550700171),(1482,8633913992795529773222),(1483,1292586425275514912),(1484,106114684657821),(1485,15772467324),(1486,711654513233231905),(1487,69823804974943134240817286),(1488,12765709902292852490266),(1489,127008761258150),(1490,900821639964467334),(1491,120407194837134),(1492,716158662482206859),(1493,1544765462205054998),(1494,16926990841650492131721238),(1495,1085494518957400233),(1496,1585333595798052896),(1497,106115221495953),(1498,139101174431901),(1499,6368961371981203987926392372650033),(1500,37887237383853617200278203406392328328),(1501,1085496714558021798),(1502,9150296712870456139806),(1504,5050916748228279694518374927663136),(1505,8043753311868605218931),(1506,1085463728604979342),(1507,12953518141),(1508,557138306461838821665126088838),(1509,1544764912113598486),(1510,27506087995559712257204238),(1511,616563661211475943816483635394),(1512,10551929453568162258970),(1513,8043618172539877081231),(1514,1031429878388105249),(1515,9187564043226247241842),(1516,623997044324473769616368926835),(1517,1044962122311319752),(1518,7121294492848293650486),(1519,1121530463808970968),(1520,11812520075),(1521,12765561280205473407007),(1522,120408805597319),(1523,990895282651816076),(1524,11437373169657520209951),(1525,1697892797673570336),(1526,710635919714376543991970873366),(1527,15101239504),(1529,1585381974309797920),(1530,37783211921946417352228890),(1531,1121528814205984976),(1532,10671538315),(1533,12618090910408166268950),(1534,4543789635498434097596882393235481),(1535,1288047087694594065),(1536,66498742214450520209424524),(1537,3652752582862803386374),(1538,123708816728209),(1539,596758433233301074223644999712),(1541,127000640020519),(1542,981886983818403975),(1543,76171514199766513923891408),(1544,132506989699153),(1545,8523377665534265466995),(1546,123709555286161),(1547,72846193360510446223368386),(1548,4021732510230617849890),(1549,4612208486017445355549),(1550,27808651527870649867649046),(1551,1008893188151312417),(1552,1135044009322422387),(1553,8892357587952868188354),(1554,309521584070535900715876286496),(1556,4021768552223655608364),(1557,15571148995),(1558,1040450275608019079),(1559,981902930294153331),(1560,9298276029012705771609),(1561,118208171483271),(1562,76171514109684623221391475),(1563,72846340947973834647601346),(1564,6863013045421294633075),(1565,9298280537015010918515),(1566,878288799226003489),(1567,1044962122311000233),(1568,132504104689837),(1569,12765709898993713274909),(1570,1585320401323098183),(1571,4543737650481146651058823999266847),(1572,113643639274792352479641625),(1573,118211594018951),(1574,1139543212648243401),(1575,1135039055613829235),(1576,127008760471591),(1577,15235113075),(1578,972895731106177177),(1579,9335079443521531822237),(1580,86446239720617418101612566),(1581,579425761747684947183067717747),(1582,1085494518957547718),(1583,1085494518957662409),(1584,100615985512595),(1585,101167351980179),(1586,8892357587952868163778),(1587,9150688560678224183411),(1588,9298244509318174744777),(1589,37782916796570231252451357),(1590,8560329705972183711912),(1591,74961739721824905826025586),(1592,9187564032778806075537),(1593,9187505488733838868674),(1594,76171514195249168588603507),(1595,8412584594056007590023),(1596,136902151110809),(1597,7785363769252576936051),(1598,69521278376613707965841523),(1599,9298280541962477576307),(1600,66498447057536491931697290),(1601,11806479192865622130720),(1602,11806479192865622065184),(1603,1139547610493149365),(1605,7932964730244871307328),(1606,76171514199764863649734771),(1607,1135035759427559515),(1608,1121520015294005401),(1609,16926990841650492131713038),(1610,1008911880117420065),(1611,2332704912893443004169322554933273),(1612,34758831188952051053969430),(1613,1121528813870399686),(1614,9298280537012527595635),(1615,100615985504398),(1616,12765561280206010277917),(1617,6715331001493094449206),(1618,1013428126947156118),(1619,4612122915974116933661),(1620,8412728728488221622417),(1621,869290946491195534),(1622,8892204438073652748433),(1623,309514329630138468605683433504),(1624,9150449853955188408377),(1625,14020088505352482938909),(1626,47153494035810483368894497),(1627,871585959133831136440144814112),(1628,6863013051470286495859),(1629,123615100291544634567647238),(1631,14020088496554242416693),(1632,114859759342597481028821024),(1633,69823362077433436214272115),(1634,8412728729037172129949),(1635,869296444452053046),(1636,708156714351824009264122552334),(1637,13651153631026661310546),(1638,1008893188419747873),(1639,972895730300936330),(1640,29319808829438023770046493),(1641,9150670557827942441133),(1642,4612203985716957085783),(1643,8892267487368790024334),(1644,19647258443765338347929626),(1645,67707778714526292569571424),(1646,1135041810433212531),(1647,120410952949907),(1648,1035946125889290374),(1649,1035948325248360595),(1650,1040432681274695830),(1651,7158124910807975280774),(1652,8043748777478558138458),(1653,8523413684433464967302),(1654,76169447916705337222463644),(1655,118208171458695),(1656,11806208973588706598929),(1657,118210050646163),(1658,48060409819999336426815512),(1659,968382784086392978),(1660,111829918476942290041921591),(1661,66497856833785376934101137),(1662,11437499272096421175334),(1663,1040455773099180175),(1664,1058473471284396146),(1665,9187564043223428407410),(1666,963870386017198219),(1667,4685801187111571103462281050603635),(1668,1121528813870399654),(1669,584376614251204040031361687691),(1670,12617969311018801094687),(1671,716156463526002742),(1672,8523229028602338467990),(1673,554660008826812758685718421535),(1674,26296202859679909463449614),(1675,8523224525002308313241),(1676,5111783787106089120697293175537779),(1677,1080969476168712253),(1678,8412584591307564245127),(1679,1035947769452044381),(1680,837768498281513018),(1681,96217938968711),(1682,96217938993287),(1683,120407194804371),(1684,8412526042313250930856),(1685,1589834447854518322),(1686,6863013050369096867955),(1687,810742502202261534),(1688,864790096045736000),(1689,16174817464),(1691,9298244509318241452204),(1692,842260551761551502),(1693,7158151948349799022735),(1694,72844938756707060769087634),(1695,1080969474289565729),(1696,1040455773099180166),(1697,824250001945419890),(1698,101716571013289),(1699,100616455315603),(1700,6862977020473640075402),(1701,9335169526511208620205),(1702,1135030815786868892),(1703,8264857502583775559738),(1704,1008901984512835617),(1705,123159598211216),(1706,9150566928848098377817),(1708,69520060742900351029821599),(1709,118208171581587),(1710,623994323503451316510686150800),(1711,788217355763310608),(1712,571997215223593967763821142131),(1714,968374537145409671),(1715,16174686377),(1716,87421443186823),(1717,968374535870103697),(1718,1116971880478941265),(1719,126453501124623),(1721,56826413423925238221193367),(1722,53199082445646305766228104),(1723,15827824379233628250182),(1724,6789199049178161004692),(1725,102814136221830),(1726,1080983769818849307),(1728,136902151110825),(1729,1008911880251703329),(1730,623994626140594960057253593254),(1731,118210050777247),(1732,1040428282691182727),(1734,6457072074813548388382),(1735,1044962120163614886),(1736,8412728724089973784721),(1737,309521584070553915114050027549),(1738,1040432681274704047),(1739,9335174027362191507637),(1740,1085496714558021771),(1742,1053944579802652841),(1743,7969898747490334834833),(1744,1121528814205984944),(1745,72846193360509896266252482),(1746,16979836958),(1747,37782326473739374294351901),(1748,106115489980561),(1749,37783396492986988307562525),(1750,131957033476281),(1751,9298167939323516395550),(1752,1121523315976298665),(1753,118761685573767),(1754,87421443252359),(1755,1117015867252736089),(1756,596758131740044746872449204366),(1757,623986766646973886522026549280),(1758,9150422813657874776121),(1759,131955691233424),(1760,8080547694432385982598),(1761,9187564043223428407462),(1762,96217938927643),(1763,1053965472469549145),(1765,96768768655499),(1766,129205501902912),(1767,37781108803955435071840278),(1769,941344690761965702),(1770,7121294485151041167390),(1771,132506252288153),(1772,8892199937224012447774),(1773,9187347845151808798750),(1774,129203220398110),(1775,12765664862997775466522),(1776,34760233285634986286137366),(1777,8412584596254762442899),(1778,9298280541963685331113),(1779,136902151209113),(1780,1085494515534741673),(1781,12654984380961251581974),(1782,1121502422637977753),(1783,896308694488260742),(1785,7121262966551994310710),(1786,8412728725739174199490),(1787,75264635367615354703216865),(1789,9298167906338033598497),(1791,37783211921949165929889821),(1793,128106460790951),(1794,1932097572630626336),(1795,1053965470993154081),(1796,1134986279256858705),(1797,104576695600647841765384221),(1799,1414224295265525810),(1800,6494042135150621548688),(1801,100615985537171),(1802,16175112368),(1803,284752808613717738307371589654),(1806,7084252339176946802713),(1807,8412526041763293757582),(1809,9150666051479267647654),(1810,87421711663243),(1811,96217939026059),(1812,12802603403636021887036),(1813,76471679385112646035685406),(1814,100615985512601),(1815,58639691477383589835980938),(1816,9335151512112028033195),(1817,284752808613717738307371589657),(1818,96217938968721),(1819,8117414168678488023180),(1821,114852565094406981922807837),(1822,136905372786883),(1823,8412584591307564245134),(1825,1116991675178483832),(1826,11806461178467179749408),(1827,9298276025712023183453),(1831,37783211917454912755327005),(1832,136902151102633),(1833,68915893012529460567990440),(1834,74961333740315296645193758),(1835,68917073748281861346967709),(1836,124806650757288),(1837,8412557571359201657000),(1838,1026919682631073959),(1841,9150566931049000927325),(1844,9150404784419448447030),(1845,8412710711340798935190),(1846,103367622207080622914215958),(1849,968375087236817043),(1850,1040432681274720431),(1851,1040437628540108969),(1853,10604134430),(1854,1013428676367556761),(1855,8671010152272834715817),(1856,8043618172539943247899),(1858,11437499272096421175318),(1859,1121521114201645228),(1860,963870386419859479),(1861,810742502202212376),(1862,128654941454504),(1863,1026919682631098536),(1864,828762948898177171),(1865,9335137994166656237762),(1866,132504104698040),(1867,75264524642109965081100456),(1868,2072771),(1871,15436636306),(1873,1008927826593251472),(1874,1008905284121591904),(1875,702645114417979425),(1877,16174817457),(1878,1117021360649674841),(1881,7896044219949998620695),(1882,309502843506551433487194472470),(1883,1067481767030948006),(1884,139104396050625),(1885,11843201539279130247199),(1887,106114617516185),(1889,126455918198952),(1890,309519768837001462063827255318),(1891,8412710711340798935063),(1893,11585897383967863488556),(1894,1022423230030520473),(1895,197919140159528),(1897,114910240563337),(1898,7969934784534295027859),(1899,16711983320),(1901,1117021356958621783),(1902,1085463728873529489),(1903,106115489964177),(1904,6973711533059362496566),(1905,13651113095329869389874),(1906,8117544790661948219532),(1908,123315045737123898500644930),(1909,6863017558368784269427),(1910,120407194837142),(1911,12617964804669589348383),(1912,117661771554950),(1913,515044718053547159299254493320),(1914,161630893957143),(1915,123617129618052973334986786),(1916,15772115115),(1917,6936682921528617214091),(1918,87421711753363),(1919,1288112508703596570),(1920,96217939001489),(1921,1058442681200550027),(1922,43221496398194943306489878),(1923,87421711687819),(1924,9150643526327190954077),(1925,1121530463808970936),(1926,16979992749),(1927,76171514199766513923522731),(1928,1053942376483528761),(1929,8412728725738234290321),(1930,8412728726287990104209),(1931,8412728714190879137937),(1932,2398324455051618361358),(1933,36574286124865179275755537),(1934,869297544165040273),(1935,12765583798204147130397),(1937,7084369463005371957271),(1938,96218407903247),(1939,8043613682685285965914),(1940,1585320401322991648),(1942,50478224155869445255217178),(1943,18136064199188363872485390),(1944,8892357563211104788655),(1945,6369444191570174390306302847287351),(1946,11843327642267988451354),(1947,15385102504420222361626),(1948,1139543212648169648),(1949,11812520078),(1950,873795096142897298),(1951,1085491219214647472),(1953,9187505493131415535773),(1954,132506252443793),(1955,1013429227600052344),(1956,123709823778905),(1957,1121530462734917785),(1958,11812552870),(1960,14020088509750865256508),(1961,1585320401054203919),(1962,136905372811497),(1963,16712024297),(1964,1121528813870096557),(1965,436896997509955606),(1966,131956428898385),(1967,12282306727),(1968,106114953126033),(1969,1135039057962213437),(1970,1080983767805583387),(1972,206716307021912),(1973,1121528813870317752),(1974,8043744286519219970071),(1975,1414190210337841178),(1976,127008962429102),(1977,8043618185727237677083),(1978,8117490716677812420753),(1979,127006680727726),(1980,68915892971990466314748043),(1981,14497276099),(1982,995412625906122888),(1983,1031447472856350753),(1984,716157013416091783),(1985,6973711525362110013470),(1986,6494033120253912924299),(1987,74960116241692341310070841),(1988,7969952807728763314312),(1989,810742502202245148),(1990,131953476337832),(1991,111829881506892948957519927),(1992,9298244509318241558704),(1993,1135035763588341853),(1995,34758831188952601950732314),(1996,851277098341736614),(1997,1008911880251736097),(1998,8043645193034236928064),(1999,9335174030110903509197),(2000,132506721984685),(2001,1008911879848984609),(2002,6862891410292029530143),(2003,128655813476472),(2004,8043618171432042995739),(2005,106115422920857),(2006,139101174407321),(2007,12987070831177367224352),(2008,106115422855313),(2009,1080969473886527521),(2010,127558718603430),(2012,981883686357368922),(2013,711654513232846881),(2014,9150422813660022513722),(2015,106394622395774242019573792),(2016,132506520658095),(2017,810742502202146832),(2018,54408008319310178454085665),(2019,139101174341777),(2020,9298275989428407902297),(2021,9298275991627162722397),(2022,614076899472173896322188918918),(2023,9298140900131283918875),(2025,136902151053457),(2026,711652313672720417),(2027,1035951069798801495),(2028,1080949682677227553),(2031,86871284777103),(2032,1085494517279613073),(2034,284753715345052498618726211606),(2037,74961665925842512922214550),(2038,9298244509318174343337),(2039,9298244509318174482601),(2041,7969961800084342595720),(2042,1080981568514433113),(2043,7121253956603625144465),(2044,7896044216647773003834),(2045,7895909108658951888924),(2046,120407194738827),(2047,100615985438855),(2048,120408805466259),(2049,53198934853679317580349574),(2050,63145348291007673556275872826944610333),(2051,72846304054487886520344770),(2052,87421711728779),(2053,1139543210835968173),(2054,6862873421734660751393),(2055,11585046203638290464813),(2056,2072816),(2057,74962256266689966742110352),(2058,8043618171438351753274),(2060,1966267),(2061,1117024664017354841),(2062,1134993977180651535),(2063,8412728721890614984857),(2064,8412728727937257513105),(2065,9335079445721628819601),(2067,8892357587952868016281),(2068,103371644061172647422779414),(2069,1053959970750406745),(2070,1035947771532107803),(2072,1035945572240924761),(2073,9150666051479267631272),(2074,127005942538416),(2075,708171222568765808352493305887),(2076,1884347),(2077,106394327545096192712704032),(2079,12953428125),(2080,7121253957703338131624),(2082,8043428983966091452445),(2083,9150593984536695742522),(2085,2072806),(2086,1121528813870080169),(2089,58034896418080613427060769),(2090,5030631862747021704386161987895430),(2091,9150449851754554531870),(2093,5030569954562493603929949803167830),(2095,11585406521845049909274),(2096,94905289043713214034190362),(2097,63475689917244338323857497),(2098,13909362977973501091862),(2100,68915413320603656676008073),(2101,1035933478015475745),(2102,58034269170230913495998497),(2103,203417369329699),(2104,1085463728873414795),(2105,12550758539),(2106,702645114417717281),(2107,968370137823649937),(2108,702640711069343769),(2109,1080947483116838945),(2110,614090803558139176332473483398),(2112,7969961829224621981831),(2113,62871669594184056575180936),(2114,44131105699797613446176793),(2116,36574286124867380379582496),(2117,123709823836313),(2119,67706967188404633487999009),(2120,1080966725577695366),(2121,623996740321928747607938793624),(2122,131955624083656),(2123,11409866894),(2124,127005875323022),(2125,76472970819354333613318338),(2126,96723215973969593341706272),(2127,72846045642424522435133473),(2129,6862891440529069260833),(2130,123709488234649),(2131,1040455773166362759),(2132,7158178969948368552070),(2133,1288065229636452369),(2134,3579082731497109848095),(2136,1085496714557792395),(2137,1080987066340745249),(2138,8264961087019841667105),(2140,1585320401322639375),(2141,106396024100597272775221274),(2142,532372856547274895651708911754),(2143,1035930179346604093),(2146,8117274542246028517515),(2148,309512515282083774287235506190),(2149,1121515066753458342),(2151,66801121355896757796577416),(2154,139103322177693),(2155,14497112150),(2156,40047618242778414478615080542409965708),(2157,9187564043226314358984),(2159,107212048482320),(2160,972877035583225992),(2161,131953140801707),(2162,106115221528721),(2163,16711999683),(2165,12618009843414642122777),(2166,12987052816778924843040),(2167,869298093518168209),(2168,864778000343892001),(2169,299616551934913580619228512281),(2170,106114617548942),(2171,9298276025714439290973),(2172,1117024653345759287),(2173,1117024661869609017),(2174,8265010639266368323617),(2175,8080538682834816122944),(2176,284753715308100463677694885914),(2177,1040432130981806131),(2178,111834013960417611940257874),(2179,16108052604),(2180,8264929567876005888033),(2181,1010265462141132823407404531744),(2183,9150296712868308394014),(2184,12550651934),(2185,1040427732599685255),(2186,9298212976973085073594),(2187,9731956875),(2189,7195099482442398113937),(2190,9335065932722649694272),(2191,1139534415615557660),(2192,9335065932722649645114),(2193,16980123821),(2194,1053928084375609375),(2195,127005875388566),(2196,859185701154617269142688104474),(2197,878307490922766367),(2198,12953460905),(2200,9335169500119573962904),(2201,8043645190834743615543),(2203,65893320146010066409169031),(2204,9335169459979681013789),(2205,9150593946049359388705),(2206,1121528813870252225),(2207,1121528813870227632),(2209,8264843959344669401113),(2210,8412728721890346549405),(2211,299616249518986732075724759071),(2212,916113412467674390415538610231),(2213,12765556771658043711519),(2214,104576326557677776622018591),(2215,959382729375531144),(2216,309512515282083774287235506198),(2217,5801393134317497642352485331558432),(2218,7932964729695451136033),(2219,58034195383254618657267743),(2221,1558361475721683025),(2222,3752530530693246216296961308573718),(2223,9150301219222755262584),(2224,64985629549024475609833505),(2225,58337533795945429102469178),(2227,8892384591956231446653),(2229,72846193360509346443264194),(2230,824254950284402785),(2233,106115221495945),(2235,9187505493132220842129),(2236,6936809037162194616460),(2238,8892357587952800907417),(2241,11437526291493953937430),(2242,10671570967)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577049 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x81c3f6801f0741 0x224468820b11b6 0x433c2e940899066 0x1a0c46843a19712) (w 0x10de0b58d0f216a 0x37cc29190b511a1 0xe8421b8107036e 0x334068808700f6)) (q (w 0x10de04488d511be 0x21ec4688f812169 0x7040db8101080a 0x23420e0c08900f6) (w 0x5ac68790b5081a 0x324044807b0382 0x2e247c48d908193 0x235446f84950192))) (q (q (w 0xf846f940c98112 0x42d45c98d0e889b 0x26c405e844d11a2 0x235446f817302d6) (w 0x18540f340bd8112 0x41c6f988d1216a 0x3240658f17017a 0x22446a88df086e)) (q (w 0x284052887a817b 0x10145028bdc886f 0x40421b90b511a2 0x22478b80bd018a) (w 0x21ea062c8df11aa 0x1a4076844d8052 0x3145dc816b0a47 0x22446a88df0192)))) (q (q (q (w 0x7c0b940c5817a 0x15b678b90b48193 0x235446f8df311a2 0xe840e045b58112) (w 0x235446f80d3010e 0x31606480c50112 0x31404481070b69 0x2f40648101086e)) (q (w 0x2a5c17b40bd8112 0x1cba062c0cb019a 0x21ea064c2710666 0x5b408081b71f02) (w 0x22403d801f1a1e 0x21466388d10ada 0x2f404488d511be 0x65c22680ca836f))) (q (q (w 0xccc39783ef04e2 0x2b340e481d101da 0x235446f894d0b4e 0xfba0e0c0890c62) (w 0xca485a42f78562 0x6dc04483f70382 0x71a0e0c0bd02ba 0x37cc5ee80cb0a46)) (q (w 0x574044838b0722 0x2b3406480d28653 0x3b44a68d91038e 0x237c687887b216a) (w 0x7040ae808911aa 0x2f40db832911a2 0x32405188ae8193 0xac406240c98052))))) (q (q (q (q (w 0x4bc6518e27038e 0x3346c890b51a1e 0x23440e080c90196 0x235446f815d0652) (w 0x3160db80bd0112 0x3346c881e92169 0x4240db88d511be 0x22400f80c502da)) (q (w 0xe6c13880d28193 0x10dc85a894d1b22 0x235446f83f70192 0x42487081b7017a) (w 0x7c062816d0202 0x165405e40c58112 0x2f604480c511a2 0x10e443d806b0115))) (q (q (w 0x237c0e381090202 0x1ae37f808911aa 0xf8446886cb2169 0x1ac3978107038e) (w 0x1654202406b8112 0x328c85a88d117ba 0xf4022808900d6 0x2ec06080c30086)) (q (w 0x235446f8f17017a 0x235478b406b8112 0x79a045c8df0112 0x2f7446890b51946) (w 0x2f4021803d0112 0x343a05dc08b00d6 0x328c0f1815b1df6 0x1ac05e803d0112)))) (q (q (q (w 0x1a0c202406b8176 0x1ac85a88d102c2 0x30605e80bb0116 0x234400f859502dd) (w 0x304045806b216a 0x37cc20240c18112 0x304044810702ca 0x2ec03590b511a2)) (q (w 0x22ba035c0bd0116 0x2242048bdd1d7e 0x744159840a8117 0x2240458cc707ca) (w 0x236c0de88e48117 0x2f646882130177 0x22446a88df0116 0x2f2045c06b0fda))) (q (q (w 0x1fb404488d511be 0x2a7c66340bd80d6 0x6f4264846302e6 0x2f4035808911ca) (w 0x124446f88d51362 0x16ac80f40bd8116 0x30e71388ae8183 0x30446d81fd10aa)) (q (w 0x2354044808b017a 0x31603587ed11be 0x7a4011801f02d9 0x3bf40628d0f10f6) (w 0x30446d81fd10aa 0x235446f808b017a 0x8e03587ed0112 0x40443d8d25115d)))))) (q (q (q (q (q (w 0x22406180890046 0x21540fe80ba8047 0x1fb446a88df0046 0x2392011c08900d6) (w 0x17342e88cc5097e 0x224035c8d511be 0x3404470408b803e 0x239413586311596)) (q (w 0x2d5c5ee840d04f2 0x83c3f68df30a0a 0x236c10888d10112 0x2ee01188110116) (w 0x161446c86b91595 0xd6447280bb0dd6 0x103447483bb17ba 0x1fb46f9850516ae))) (q (q (w 0x236c108820f11a2 0x22431888eb0116 0x3c5205dc0231022 0x8443f688db003e) (w 0x22446a88df041a 0x239205ec0231022 0x22c46d820f142a 0x204404480bd11a2)) (q (w 0x8e05d82370046 0x1b12035c01f00d5 0x1da044c7530fae 0x2434471408b8b3a) (w 0x25942c388448177 0x18e43ce876e817b 0x30e25785c08183 0x3a12062c0131d3d)))) (q (q (q (w 0x259447f8cf915ae 0xe6c33e816f0222 0x32611a833f0476 0x1de43e28bfb1175) (w 0x267c742873b148a 0x19f406483831b6e 0x3a4c55086af067e 0x12f4211415b847a)) (q (w 0x1a3421c83f3192a 0x2a8431c823d0476 0x247c89c884a82cb 0x70676e8000836f) (w 0xfcc194cc951f36 0x594284850b1c62 0x2a8431c815b0182 0x7020adc23d1d26))) (q (q (w 0x2a415643a19c62 0x334c6568edd0076 0x32547cd82eb0002 0x2a8431c823507e6) (w 0x56c335823d1d26 0x2e4436c40c18182 0xfcc1f6846508be 0x56e11d8b130c72)) (q (w 0xc6c21c84651721 0xab611e89b10a02 0x3e6a18dcb59117d 0xe865508c950742) (w 0x2e2448c90790659 0xc6c21983a1098a 0x1b64158864915ca 0x304589815b055a))))) (q (q (q (q (w 0x2a8431c823d0476 0x30674c86b10d5a 0xab61f682ab0651 0x1aaa18dd13b123d) (w 0x81c86f40c18182 0x10e488e911f0012 0xf9c15643298b52 0x13141038014855b)) (q (w 0x3c009890b1072 0xab4445864d0012 0x8f41f683e70562 0x447c36c42ad8c72) (w 0x8f474c888a8743 0x1d7c5e143ef8182 0x7421f9c5af18ae 0x56c1f986d90be6))) (q (q (w 0xbac1598c950d5a 0x18e4355823d0476 0x8c46858f8487e7 0x8d411d8c55027a) (w 0x2f9c0d24423847a 0x354c2118f9b010a 0x142c27e8c67005e 0x10de11d86d91626)) (q (w 0x3e6c01784230a49 0x16bc56284fb192a 0x2afc2ef8165086e 0x1ac480586ad0ede) (w 0xbe31c86ab07e6 0x41b415781331501 0x3c009892d1216 0x2a84017c02f0012)))) (q (q (q (w 0x1abc06082ad07de 0x8f4445802e8183 0x6dc5d4831a805f 0x1aac7ce8a9082cb) (w 0x2d45d48a79042a 0x32540e981511542 0x2b9c38a9009121e 0x244c48488810e32)) (q (w 0xd941b3835f0a6a 0xa5c118804f02ca 0x2c3c017867d1656 0x2a840608a6b0d5e) (w 0x32b4000402f867e 0x3045958b0f009f 0x2ccc0e541659542 0x3254080818d1572))) (q (q (w 0x2cac1ac823d02ca 0x59655080c1161e 0x29ac4ac82131165 0xcfc5508b2b1a4a) (w 0x5940178db50182 0xbe0608aa11656 0x28403e8b310575 0x245a03ec63905d6)) (q (w 0x2040e68c571646 0x256464a8213031e 0x8c444b825700fa 0x8d4017812f0252) (w 0x2c3c5958639047a 0xcfc55080c114d6 0x1f63568918805f 0x304535905703fe))))))) (q (q (q (q (q (q (w 0x227c017833f1542 0x8f45508b2b161e 0x32b4459402f8182 0x32547cd83650103) (w 0xfb411e889f036e 0x3041f38b0f1656 0x82c47b402f805e 0x205a060c8ed106a)) (q (w 0x59648588390406 0x1e743568da11325 0x3a5a0dbc02f0c72 0x264c11a8da105b2) (w 0xcfc35685df039b 0x2bea10ac6390d56 0x16b406285671d8e 0x10a44a18b0f0db2))) (q (q (w 0x109c20f841b0856 0x8ec296815b1626 0x1ab42ef8639047a 0x31610a83ed1542) (w 0x315a0adc75f18b9 0x177c0ad823d1d32 0x21aa14bc6390d5a 0x1bb44dd800100ca)) (q (w 0x24641b28e850e76 0x259447f81110bbe 0x411c4e742ad8a4a 0x22340de84af11ee) (w 0xaee4768cb11026 0x14d42e38c110d2d 0x1f843e287bb0f22 0x29ac064881c87df)))) (q (q (q (w 0x33e41f790d5067e 0x8f419f87310576 0x2a8435886af036e 0x10ac33586ad018a) (w 0x85411d868d0a16 0x18e41f682970db2 0x1ab435789650a1a 0x324156867c8193)) (q (w 0x1ac40db86af067e 0x13f40628aa10d5a 0x1b6410a823b0d1a 0x268431c83ed052e) (w 0x2062c2150d5a 0x1aac10a80c51a96 0x23cc2db8856818b 0x19f441a88f511ee))) (q (q (w 0x1a744d040c9867e 0xf0479a42158f9e 0x246447f817f105e 0x2bd414bc965108a) (w 0x2a8406281b70d5e 0x73435686ab0d62 0x18e435686ab0bbe 0x2fac34c40c5867e)) (q (w 0x3df20e6c365036f 0xab6284816f174a 0xd0a15dc62d0d91 0x27aa1f6c3451dea) (w 0xf8c2df43efa1fa 0x3c836892c87e7 0x56c4c944238012 0x8fc211842b98ae))))) (q (q (q (q (w 0x1ab435585df0d9e 0xfbc36985bf1f36 0x10dc009842a886f 0xfbc2ef85bf1f36) (w 0x1aac35686cf0da6 0x214069442b847e 0xbc430b443785d6 0x11421584370022)) (q (w 0x3dfc6c18c57152e 0x11362d7801313d6 0x2ccc1c583910021 0x17ac75c445f8026) (w 0x4040e380ed08be 0xbc3ae8c1f011a 0xde436a83e90c62 0x113600585b1089a))) (q (q (w 0x25c443381f31081 0x10e402280d288cb 0x1aaa25ec2f3152e 0x1ac441a8505a28e) (w 0x1b54425812d1076 0x148c081845e8a47 0x23c25e859f107a 0x148e00580130afe)) (q (w 0x2de1798637016d 0x53435885050191 0x25744bd845f025a 0x12f40f981030b3e) (w 0x4c2bf8a6f0a46 0x333405b808f08ca 0x18c436a802f0016 0x36942268f9b06f2)))) (q (q (q (w 0x31dc01e81728193 0xe2c1c8800c8207 0x5cc1f19068889b 0x40c3b2844d080a) (w 0x3bca081c5010a12 0x2a5c21c84bd008a 0x21744318fbb0206 0x2dc17984650192)) (q (w 0x18c436a802f199a 0x1032081cf9b06f2 0x7cc3cb445f889a 0xa46ba4505912a) (w 0x2401e84bd1efa 0x29bc22f808f0a0a 0x2dc318802f0206 0x11941bc86d505e6))) (q (q (w 0x2de0648f9b199a 0x40e44a81fd0029 0x31dc00382ef0809 0x2340e381070206) (w 0x168c06481ab0b7e 0x2dc53983e90b62 0x18c436a802f0d82 0x113420441ab86f2)) (q (w 0x2dc1f481ab08cb 0xde431886d5005e 0x2dc1f4909e8357 0x245a0d5c1ab097b) (w 0x1b340ff89eb0c16 0x10ac752452393d6 0x2dc022843705e2 0x5b401488948857)))))) (q (q (q (q (q (w 0x344c06881c300f6 0x148c6c180450856 0x108c21c89eb152e 0x2dc2d785b10192) (w 0x313432f442b8356 0x6ac21184390856 0x2dc2d885af0192 0x10e4626886a8357)) (q (w 0x2dc2d7885d0b62 0x9bc059442b8356 0x3440e1807b1b1a 0x11421586cd01a6) (w 0x3244f58d83152e 0x16c40d5885d0872 0x3762022c0b70b5e 0x31dc3b240d1966e))) (q (q (w 0xbc068845f080a 0x1b541f484bd0c62 0x3240d5804506f2 0x3ae45ea402f816e) (w 0xbe01785eb12e2 0x34ba022cda90001 0x103c12b40b79d7e 0x346017886c8193)) (q (w 0x212a064c3790191 0x34e41e8835228e 0x7b44098a911035 0x30542af852d01a6) (w 0x23245ce84270982 0x53453783790c62 0x34e0e987bf0d62 0x447c51f81ed102d)))) (q (q (q (w 0x29bc2cd857f01a6 0x7b442040d383a6 0x36446fa41ab903e 0x34c13681ed1072) (w 0x29bc2d285a90356 0x2069c1d3173a 0x360c1f481aba11e 0x34e0e980d30b5a)) (q (w 0xfa42058eab1049 0x83c3ff4257934a 0x16fc17186ad117a 0x16b412b83e90816) (w 0x2fec1ac8baa84df 0x259c1a58bb5060a 0x23da207c6b11202 0x46c207442ba01a))) (q (q (w 0x103e0a683790c62 0x16b42d1825704de 0x9be7f0800084af 0x10e4340897312ee) (w 0x10de49689711222 0x10da22fc0a90001 0x16bc2d88257055e 0x95e12b807d0b5a)) (q (w 0x356c7838c331105 0x360c4d289110e22 0x11221bc2570b5a 0x458444a44bd87d2) (w 0x157e67781e90a47 0x157c7358c4b0a45 0x356c27585b10b5a 0x95c25e85a30b5e))))) (q (q (q (q (w 0x207c10787fa8a47 0x45e40a5456792e2 0x148c0c78e2500c2 0x356c5da84bd0ace) (w 0x3441f482570b5a 0x2030c5ad01a6 0x4f466d40d19c4e 0x3446ad830e8297)) (q (w 0x10dc3408211061f 0x95c0308d83134a 0x8448a140618b5a 0x95c70e891084af) (w 0x34148414257934a 0xfa60008e350152 0x10de40f82031081 0x79a25ec0a91061))) (q (q (w 0x148e84180cd00c6 0x2a425e8203101d 0x408c2338d910a46 0x95c0b287bf086e) (w 0x1f421b8a3f20ea 0x59412b85a50b52 0x1d1c1f4443780c2 0x28fc8118d9108ce)) (q (w 0x169421b837900c2 0x54c54843e98b52 0x54e0bf811b192e 0x412c7b886d31b51) (w 0xfa2233c43706f2 0x206a1f4c4671d32 0x119e3fb883d0402 0x53435881530fdd)))) (q (q (q (w 0x12f610083790c62 0x1fcc25e888b1001 0x10dc2bf82010ff6 0x12f6030859b08ce) (w 0x20e4420888b108d 0x1a8a291c4bd00c2 0x102442586d70c1e 0x26f22b3c35906d2)) (q (w 0x3b8c425852d0cd6 0x1de43db8e6d17f6 0x159c742873b0e6e 0x46c41a83052096) (w 0x447c291814d0d62 0x10dc1bc8631097a 0x1842cd83e908ce 0x54c42b432d865a))) (q (q (w 0x13046fa814d0d62 0x202c4308b9d105a 0xcb406f885d10ce 0x34c2bf859b0b52) (w 0x10dc1bc863100c2 0xcb67dd886282a7 0x3f621f4c3f31fb1 0xfa47e28047152e)) (q (w 0x10b410288391082 0x10dc0308fc7085e 0x7a40548d5087e7 0x9dc2064467827a) (w 0xfa47e282ed0196 0x1e5c05081e700c6 0x8147e38c3308ce 0x32e1ac840c80c7)))))))) (q (q (q (q (q (q (q (w 0x1cf47e28e8505da 0x20d45fd877b07d2 0x5343588ffb0236 0xfcc532883d00c6) (w 0x18c410288411072 0x54c1968fc706f2 0x18e21b80d300c2 0x18c1f4c6ad12e9)) (q (w 0x1bbc82f406382a6 0x32840bf87850fa2 0x36dc06143f389aa 0xbb46c080470f22) (w 0xf8c58e8fc50e96 0x11e1bc86310776 0x11c0ba8f011aa1 0x206c2cf85a10fa2))) (q (q (w 0x534358881307e6 0x205c40e88091006 0x18c42bf8fc700c6 0x1840a9832d06f2) (w 0x20fa023c43701a6 0x3a9c3fc881d0402 0x11e0308153008e 0x1867e182091f15)) (q (w 0x184031cebf0001 0x11c20483e707c6 0x1fba061cc9507d2 0x182069c8350412) (w 0x30c1c8838b2246 0x30e0238c9507d2 0x448c0008ebf2081 0x102a0a9c0471f5a)))) (q (q (q (w 0x3e2a0a9c1530da6 0xbb66988fc3040e 0x1eca1f1cb4b0001 0x7921f4c2390d5a) (w 0xfa21f9c1290332 0xca4506842701d6 0x169402382ed0472 0x4042075c1530186)) (q (w 0x54c11f83291bae 0x11c06180eb0b4a 0x8ec1f9823081d7 0xf5600283d487d3) (w 0x3c3400080ab14b5 0x283423183d507d2 0x8f419484270ac2 0x11c0a980eb0476))) (q (q (w 0x43c2075c0c30b4a 0x34820a9c0eb2246 0x390c6978fb9228e 0x1ac40e283950716) (w 0x118c8258d07029a 0x16a42cd857f0862 0x18c40238c3d0092 0x54c07590f106f2)) (q (w 0x1fea0a9c0c30b92 0x447c51f80df03de 0x10c40a9901e838b 0x16a40758c3d038a) (w 0x4252061c0470186 0x5342a885d1098a 0x25843588d21228e 0x1fd411f823d0d52))))) (q (q (q (q (w 0x16a42d2857f0092 0x44741bc86310b36 0x11c0dd911f03e2 0x3ae262893a8093) (w 0x53435891472241 0x17442b185511286 0x18c4024892901d6 0x37c0f8911d06f2)) (q (w 0x15fc2cd81bb223e 0x2172024c0c3008e 0x2400780130a0a 0x211c0f9897681d7) (w 0x297c75f8e2a82a7 0x54c43641c59b52 0xbe024802f02a7 0xca640282071095))) (q (q (w 0x320a1eac7131dfd 0xb9489f43e986b2 0x2b4829889487e7 0x3dac48044378156) (w 0xc141ac8cb111fa 0x2f6a233c349068e 0x225ec4310bd6 0x38fc00044c185c2)) (q (w 0x148e33688888a0b 0x201c70482090b89 0x1543f6456192fa 0xf2c58e83ab0046) (w 0x1bbc3c587d50ac2 0x5fc3c2877d0e0e 0xde442384d51942 0x1e2c62285108ac3)))) (q (q (q (w 0x14463c0877d149e 0x127c25381cf0f51 0x73e26a85110ae6 0x26a22b3c6f12291) (w 0x14d466a456d99aa 0x1c1298d3c8b2b 0x177a2cfc0050012 0x32d444145a193c6)) (q (w 0x225410988828b47 0x14442ba45a5802a 0x47c601451189aa 0x1ee428b8f8f024a) (w 0x1d2423884a70ef2 0x13541d691010e96 0x3344423411f860a 0x3cd467841259202))) (q (q (w 0xfe01f816a8a2f 0x7c5fd83051795 0x17a425e45a98a5a 0x16be76d8974897b) (w 0x444a0f0c0a903c1 0xcdc33045b5815a 0xb7c16c8f6b17be 0x23c216802685b3)) (q (w 0xb2416b90031aea 0x135432a40278076 0xb5e1cb8398811f 0x3a322dbce4712f5) (w 0x1e6a2e0c99d05be 0xc443cd45c98336 0x182e219868a8be7 0x2672307c2e32031)))))) (q (q (q (q (q (w 0x183c5858b031616 0xb8c205460f8d62 0x394c73f8fee8c2b 0x18561718e150c2a) (w 0x18547c68e7f1339 0x177a1e9c6b107a6 0xafc20546158d76 0xf4c05686151a82)) (q (w 0x18546a043d38c1e 0x19b4574460f815a 0x17242f983b88c2f 0xb0405580ad0d76) (w 0xcec785899c8b93 0x3c4434c45f38666 0x323c37987db1382 0x25947c8866d0c06))) (q (q (w 0xeec48c899d1346 0x1af435d85f3127e 0x12f472e85c91296 0x183c1258251057e) (w 0x259215fc3d30d62 0x170416444bd8d7a 0x3a32063c0c70496 0x12f2063c0c70d76)) (q (w 0x34da25ec65709aa 0x180c3ac83fb059a 0x26843628adb0fbe 0x16ba2e4c9a3133a) (w 0x19b434d852d0b9a 0x1d6c31745f39342 0xfec25e82a30bae 0x1f3c3e287590fc2)))) (q (q (q (w 0x19b42bf84870be6 0x14e413244bd9342 0xfec34d86990546 0x1f7c3ed87591382) (w 0x2bd42e484bd0de6 0x246433688e3113a 0x31c18f89a11346 0x2ab2063c6bb0cfa)) (q (w 0x31c35d89190646 0x31e35883d3057e 0xc8e86d835d18fd 0x31c35d85df133a) (w 0x1684016435d8d62 0x415f835d04a2 0xb1c2ff8026857f 0x2a416e803b1e06))) (q (q (w 0x68443f402785c2 0xb7c6d0419d833a 0x3cc1408d211202 0x158c233428181ce) (w 0x7a412180c10222 0x21fc0558b4b05f6 0x19ac482862b0502 0x2a9c36386f30d92)) (q (w 0x405446788ed07e2 0x241c35c8d251476 0xb8c48042818d5a 0xa0475f8d21169e) (w 0x1e0c3ee87590e7a 0x28ec80a85750f0a 0x1ae447a890709aa 0xa0669281750d5a))))) (q (q (q (q (w 0x1a941dd8b1d003d 0x212a17dc3950812 0xbec47489af20c2 0x2b247a590f685f7) (w 0x14b410485c286bb 0x3d2c35287f712ba 0x25ac41e838b135a 0x1e441ae8a931f72)) (q (w 0x3afc17d874b0f06 0x102419d8a3c85f7 0xe2c1ca8e4286bb 0xbee75f82fb06ba) (w 0x22b47c583071f71 0x15821aec38b198e 0x4442d48bc91592 0xf4e0008ebf15e6))) (q (q (w 0x90c1e98c9911b1 0x44407681a91696 0x28f41dd833915e6 0xd7428d84090ed6) (w 0x5d435686b905f6 0xbee0008ebf1a4a 0x63c77e8241173d 0x3afc17d8b371d9a)) (q (w 0x123c00082811a4a 0x2cbc4904281857e 0xb8c5c242fb954e 0x268489e899c86bb) (w 0x666769819887a7 0xf0c1e083a11321 0x17b42f784310776 0xfc648689828743)))) (q (q (q (w 0x17a400087871d85 0x8f411f82390bd6 0x12f63c3800088cf 0x24341d081871f2d) (w 0x15864b086bb11f6 0x8fc1ac8ac31f0d 0x3b5a2d0c23d0472 0x260a2e4c9fd0ac6)) (q (w 0x8e469885a10ac2 0x119c46f823d047e 0x17ac2f48fb48ac3 0x15862b082430bdf) (w 0x260a2f9c55118a9 0x8fc69881a70d5a 0x25fc63688df047a 0x8e423385e90bd6))) (q (q (w 0x183e497856110ce 0xe8467e8a491c89 0x237c1f880c711f6 0x8f411f8d310b42) (w 0x158443385c9131a 0x25fc63685ef0486 0x8e423385e90bd6 0x291467e40c78c1e)) (q (w 0x260c7228751121a 0x31c6c388fb0742 0x25fc1218c6d0c1e 0x26342b088670bde) (w 0x119c46f85a10b92 0x8e469885eb0bd2 0x1702063c23d047e 0x44c38e150d72))))))) (q (q (q (q (q (q (w 0x31e063823d047e 0x385411cc6cd0991 0x17ac21a84310c8e 0x34b2063c0c70bda) (w 0x31c4c3423d828e 0x31e00089871f82 0x1dfa11fd06d1129 0x7221d0c9bb030e)) (q (w 0x246a033c06700e2 0x256c4d7407183fe 0xbec55388ec87e3 0x40e081876485f7) (w 0x10c642b81f91025 0x19a2033c0671f35 0x141221ac90d0bb6 0x31c034840d166e))) (q (q (w 0xf94031800c88cf 0x272404181c707c2 0x58c23380c7001e 0xc0a4814f02be) (w 0x45cc0b9414f86f2 0x5240b0917282bf 0x13620b1c3790006 0x13ac03b4467818e)) (q (w 0x58c23384088993 0xde4001814902c2 0x5cc5a9844c82c3 0xde4001814902c2) (w 0x320b0c0c7029e 0x5742028b65225a 0xc0a48161020e 0x5220aec0c706f2)))) (q (q (q (w 0x119c1bc800300c6 0x11340af406382ba 0x31c1f284670372 0xb1c16a846482bb) (w 0x1bc0ae8001018e 0x5240a7806300d2 0x3c4a031c3790006 0x2974694414f818e)) (q (w 0x3dec118415d818e 0x19b41f8415f826e 0x10e20b0c6990d3a 0x31c51f4163818e) (w 0xfc606389c882e7 0x2db221cc0c70e8d 0x31c4ef4465818e 0x13660638b5888cf))) (q (q (w 0x2e22282c0c71675 0x31c0084561818e 0x36063800c8023 0x2f62003c0c7000d) (w 0x31c63945a1818e 0x17a60638c228b93 0x15722f5c0c718c9 0x31c5a6455d818e)) (q (w 0x17be0638c568bdb 0x3472307c0c70fd1 0x31c6c8461b818e 0x18f60638da28c5b) (w 0x38fa32ac0c71a51 0x31c72d465f818e 0x1a060638e528cd3 0x2cfa341c0c71cd5))))) (q (q (q (q (w 0x31c7a1468b818e 0x1a8e0638f168d1b 0x2d52354c0c71d1d 0x31c80346cb818e) (w 0x1b460638f788d9f 0x2d0a369c0c72135 0x31c72b46d7818e 0x1bc60638cc48dd7)) (q (w 0x37da37fc0c71b71 0x31c54b4711818e 0x1c660638e1e8e2b 0xe4a3a3c0c721b1) (w 0x31c8114393818e 0x1d760638ca88eb7 0x3a4a3afc0c71195 0x31c169476f818e))) (q (q (w 0x1dfe063894a85a7 0x37d20dec0c70379 0x31c3fa4781818e 0xaa606382a88f67) (w 0x305a3e8c0c7179d 0x31c72e47e9818e 0xc2e063830a8feb 0x30da3fdc0c718ed)) (q (w 0x31c4a64809818e 0x207e0638f30901f 0x1c02418c0c71a31 0x31c3304701818e) (w 0x20ee0638de28cc3 0x45f2420c0c72289 0x31c2cc4867818e 0x2206063916a8b33)))) (q (q (q (w 0x1562444c0c722ed 0x31c8134559818e 0x222e063888a913f 0x194a453c0c72041) (w 0x31c6b04653818e 0x1876063861c915b 0x233206dc0c701b5 0x31c19748af818e)) (q (w 0x3be06380ee865f 0x147a458c0c71451 0x31c1bf451f818e 0x18fe063863e86ff) (w 0x113245cc0c71e29 0x31c596444d818e 0x167e063859e917b 0x17aa063c0c705b1))) (q (q (w 0x10a4219842d0de2 0x22fe08d918285b3 0x2d3c2068d9d0ca9 0x2c0a466ca9f1197) (w 0xf66171840b07b2 0x2de52e8b37016d 0x332a46fc2e310d9 0x232a479c4170832)) (q (w 0x3afc0ae48fb94ba 0x242659b82e302bb 0x1952489c6b91269 0x1dc41c9492f966e) (w 0x2c424a5c2e302aa 0x452a20cc4170832 0x24d24a6c417082a 0x14b42094957921a)))))) (q (q (q (q (q (w 0x161449585e90b9a 0x251449385730afe 0x1de43c186ad0d72 0x104420a84190f76) (w 0x10464ab8935082e 0x24d420886bb11dd 0x228c42d44119272 0x105c20a894d0af2)) (q (w 0xb7e16f82c88827 0x76a20ac6ad1269 0x1d6438984011e4a 0x106635d8934882f) (w 0x2ac0568d470e9d 0x234c4a6841310b6 0x1eec3c188b50822 0x249a209c95711e6))) (q (q (w 0x22d412884131226 0x2512209c41111a6 0x10644778413082a 0x3272209c9411262) (w 0x2eec3048dc31d0e 0x105449a89391a12 0x234c128841312ae 0x104649888b50822)) (q (w 0x104e04e818503b1 0xb7a20ac6150d6d 0x3c1c44142df8496 0x53a20cce131ffe) (w 0xdec35445738852 0x1d3e85587fc8c2b 0x240242dc9bf03b1 0x19c413248a3a032)))) (q (q (q (w 0x28e245ac69d0d36 0x2469c143027a 0x13ec34148ef99ce 0xaac35445b38b66) (w 0x149e11a852691e7 0x2489cb7903ad 0x7d442c49279ca2 0x24ae3f188150fe2)) (q (w 0x126642e8499102d 0x1fca211c0130845 0x205e496890b0426 0x2489c1871225) (w 0x2c14409493185ba 0x1e543ac80350802 0x2dcc21c40359f5e 0x24e6101882e926b))) (q (q (w 0x24a0d0a70001 0x3f5c4a849459cea 0x2e146a98b5a929b 0x14de29b85c692a3) (w 0x1ea20c5c5930315 0x1ad224fcba1093e 0x27c23d4c41315ee 0x3a4477549578822)) (q (w 0x7fc351897692b3 0x246c436893b1a7e 0x3fcc13b816e92c3 0x246a13bc1010aa2) (w 0x1c240ec497185c2 0x26a443689491ec6 0x33042448c188e13 0x3d8c4508709036a))))) (q (q (q (q (w 0x98c38587d70e06 0xd3c42389a916fe 0x21b40ec89b30ea2 0xd3c38482a307ee) (w 0xfdc0ec89b30ea2 0x1b8c3d6426390da 0x5c23f8059054e 0x15dc0da86c901ba)) (q (w 0x1c0c3eb81d71886 0x1d443a989b30efa 0x200206ec4110b1a 0x7cc0f78977114e) (w 0xd3e423886d118e 0x289a384c90d1339 0x2b8c4ca47ad83fa 0x260e35c899c92ff))) (q (q (w 0x269a4c3c1f71049 0x7dc762498d989e 0x20ea4c8c363022a 0x26da4cfc4091d7e) (w 0x4b434149b186b2 0x26fe8938994937b 0x2142c285105d 0x3cc4df49c99c6a)) (q (w 0x26a24ecc12914ea 0x259c2c689dfa022 0x29d40c688471306 0x13546d3910693e3) (w 0x25524fac30512ce 0x267448689f50be6 0x14848890101ea 0x29d40c688471306)))) (q (q (q (w 0x27d64f889d911ca 0x14b480d839502dd 0x27dc288870893ef 0x25dc0ba89670a1a) (w 0x8240c589a68a23 0x200429685571352 0x471a85250d5a 0x14444aa8709133a)) (q (w 0x240407a80e70252 0x211c4c180052122 0x25dc4f88a75031a 0x3ca440c451193ea) (w 0x2c743a587830f22 0x346c85987091033 0x27d44bb85111236 0x211c4ec88e513e2))) (q (q (w 0x5d4848818d1202 0x260c4b3800514ea 0x27661288d428a23 0x259c7d9840f0ad9) (w 0x3fd42dd8955104a 0x1f84882802c881f 0x285c3c581111092 0x47808f5d0a6e)) (q (w 0x16ec26a8825132a 0x1c24288840f12aa 0x103e0c6898312ce 0x2d844d485ad1901) (w 0x20944aa86930a46 0x31d4248851c8a47 0x269c34686ad1b7e 0x26740f280e50a46))))))))) (q (q (q (q (q (q (q (q (w 0x3184472800b0026 0x13542078977031a 0x1c244aa898312ce 0x3c0400040e58a22) (w 0x3960c680e5081f 0x147620780ed1391 0x3182189c313137d 0xd2c092886f0336)) (q (w 0x259c4aa84d512ee 0x209440082011306 0x2c2092c8470a22 0x346c0bf899515c6) (w 0x246c0f583131202 0x2c00283790276 0x2004100898312ce 0x14744238511104a))) (q (q (w 0xd8c142419b81ca 0x1de44f985cc83d7 0x3a1464b873b0afe 0x15fc2e6431389aa) (w 0x1e0c48e85750697 0xeec58e874b0ef2 0xd641b48409134e 0x5fc0f5891b0626)) (q (w 0x135447288010402 0x66c42488a303d7 0x394423851d024a 0x1444412870912aa) (w 0x7aa0cdc98312ce 0x23920f5c33f0236 0x424448081eb137e 0x4940cd80ed01e6)))) (q (q (q (w 0x255407288470a3a 0x20944c18967000a 0x3182072c7090a22 0x39409e89bf01e6) (w 0x66e18389a8824b 0x3d45bd89a70d5a 0x259c6ad81e5108e 0x267409e87091306)) (q (w 0x39400580331202 0x7ae000812511ca 0x5d440c83cb220d 0x79442389e51fb2) (w 0x14444c189671ab6 0x24044ce813d0e12 0x2394072800b0066 0x7ac4bb8001024a))) (q (q (w 0x16145118c828067 0x4961b1893881cb 0x1cb20f5c32f0b99 0x264a189ce45136a) (w 0x4fc4bf4511921a 0x35f41bc891b0016 0x24044c1803310da 0x35f44bf80008a3b)) (q (w 0xf0c4c1803310da 0x148e1bc891b1202 0xdac3a889790e4d 0x20944d9805f06de) (w 0x75c48989b70742 0x135429181110256 0x1c244c2851d12aa 0x21b46be83c30002))))) (q (q (q (q (w 0xde448d89010066 0x277c80c898312ce 0x4ae00986a280bf 0x17c0fb88251a7e) (w 0xde448d803310da 0xdae3db8cf880bf 0x48c6be809b03b9 0xf5c87d869a86df)) (q (w 0x65435881cb189e 0x1dcc38987c506de 0x16ac26a8d0d0ef6 0x158c2b08955134e) (w 0x259c009852d0aa2 0x2394019886d1306 0x2004080870900be 0x267c000436f8256))) (q (q (w 0x2d1c56a8d3f06b2 0x1c2426a812b0afe 0x17c472812312ce 0x21b480c8d7d1202) (w 0xdbc2e689830066 0x10b423187808a3b 0x4b47f982770096 0x4ac1b7851d12aa)) (q (w 0x2402095c013000a 0x324c4ce83050d76 0x153c4d383690136 0x22b44ca436f83ea) (w 0x1c24009836f0b9a 0x2094400805f11ca 0xdbe019886d0256 0x23242bf8b471145)))) (q (q (q (w 0x20040fa805f11ca 0xcc436812b104a 0x1c241b7895509aa 0x272a216c98312ce) (w 0x255421685cd0a5a 0x259c40081f506de 0x4ac41287091306 0x35f21b7c03310da)) (q (w 0x10b64368b6b2032 0x3244ca8dad1b1d 0x35f41eb8f1d0812 0x21b44c18013000a) (w 0x12a46ef40c98066 0x7dc48d80c903ba 0x1dd43898a8f085a 0x23242968bfb0ef6))) (q (q (w 0x23941b7803310da 0x1c24095882500be 0x4c45c898312ce 0x53c4aa405f86de) (w 0x17e009836f00be 0x40444d481131145 0x2a3c518884712ce 0x3d940eb870b0fae)) (q (w 0xcc436898300be 0x269c18389008193 0x417089ad0e02 0x246c40087b31352) (w 0x3244a488c703de 0x17c42389670026 0x3264c1803310da 0x4442a886cb0ba1)))))) (q (q (q (q (q (w 0x32409189551192 0x441a095c03310da 0x2a3c29284cd1886 0x7bc5ff899d0e16) (w 0x211c4b3812b1002 0x4444c1805f1eca 0x232409189550aa2 0x326019886d0192)) (q (w 0x2b8c1ac89fb19c1 0x98c06e80011906 0x21b47b288a1000a 0x246c7b180331292) (w 0x259c4d4858d06f2 0x2c09f88471306 0x239402f90191202 0x217c4d3412b8192))) (q (q (w 0x45c3358c4f104a 0x255426a8c1d1c9e 0x259c4d4858d0256 0x260c4368f65108e) (w 0x23941bc891b1292 0x4044019805f0192 0xb54293405f8e12 0x2ec420887a88193)) (q (w 0x4fe09685248257 0x1b8a131c4110f85 0x1044372436f8822 0x10962088424885b) (w 0x29c228ec4110ec5 0x10443b345238822 0x1586208871a8a4f 0x1b7a2b6c4110db5)))) (q (q (q (w 0x104465d46db8822 0x1b8e2088c288dbf 0x142372c4111dd1 0x104457b40518822) (w 0x120e20884828e37 0x27120c4c4110311 0x104488547638822 0x25e20880968ecf)) (q (w 0x13a235ac4110d69 0x104408f44e98822 0x15440f585d0823f 0x10460e98a6e83d7) (w 0x3a023d4c1ad1f51 0x2c03147c383a6 0xcb6208832c80c7 0x139a157c5bb055d))) (q (q (w 0xde420c44118992 0x13261bc8b568833 0x2d8a273c9030fa1 0x22c42ac47d186f2) (w 0x228e0fc8b8690df 0x3f32458c37920c5 0xde482a491d86f2 0x25561bc90929273)) (q (w 0x23064f588c121e1 0x25e60918a5117a1 0x5ba4bfc5930129 0x13e427f914f174a) (w 0x372c7018d3689f3 0x23fc34889a089ff 0x267e4d188e31232 0x22b6c56d0a45))))) (q (q (q (q (w 0x199c43b49b5814e 0x9446e145db8bb6 0x67c0c782fa8ccf 0x2ac552899a90ef) (w 0x145c40349bf80de 0x2a54172892110ee 0x2c8448682cd1352 0x21340cf890702ea)) (q (w 0x268c4df88eb031e 0x382410988748a2f 0x31c4a84875816a 0xb9456f48778c12) (w 0x29c5e2495184a2 0xa435d8d2c814f 0x2b0466c4029921a 0x24324dfc91711fa))) (q (q (w 0xa44f180051872 0xd5c47e49c5849e 0x1ae44b549cb849e 0x312435c915293cb) (w 0x27c435c881a93e3 0x123c08889bb13ca 0x21c4624887293cb 0x279624789e51016)) (q (w 0xd5c865852d2051 0x279465c8be50e32 0x1d544d987731382 0xc6a484010ea2) (w 0xb24166848f1396 0x4440a08147026a 0xa44f182cb138a 0x280464249e5849e)))) (q (q (q (w 0xbf41ab899b0786 0x27941ac827f06a2 0x27140a382cb1396 0xa44f182c9059a) (w 0x51e1bc8aa9049e 0x2f1458a898710d9 0x5041bc81471256 0x93c01489c5026a)) (q (w 0xea2014c90d0d5a 0x209202dc3a700b6 0x7fc0fb89770d46 0x21b449d89491a7e) (w 0x292420041359236 0x93e79a83fe828f 0x133433d8b7b12ed 0x12a4216857909e2))) (q (q (w 0x76400b83050826 0xa640eb811d0222 0x1ee43c189671142 0x2f442478e450e92) (w 0xd6c1fb833f21f6 0x1bb43a2875107fa 0x24041278b1d0e96 0x24c38d40179afa)) (q (w 0xd6c00b86e1051e 0x7640eb83fd06c2 0x1d2c3a286ed0ea2 0x22844c28b1d049e) (w 0x1b2200bcd7d1202 0x2082049c3c91ede 0x19520ebc7fd041e 0x188461f424f969e))))))) (q (q (q (q (q (q (w 0xe7c13c8e77118a 0x2084171840d169e 0xe7a14cc0011046 0x10345a7864f04f2) (w 0x2b47ea435185c6 0x2d3c7e142498492 0x200412582e3153e 0x16ec7d18ea703ae)) (q (w 0x79a1abc20f02a2 0x245c485803b0bfe 0xd6e05482c7169e 0x3ecc48582dd0dfd) (w 0x8440a88919122e 0x1f244ca42dd8152 0x438a1b0c26b0496 0xb741b08655153e))) (q (q (w 0x2a410882c706b6 0xb944b842dd86ae 0x211401381e686b7 0xb7441c88371086) (w 0x844102815106b6 0xb22013c3570152 0x3bc216ec0a906b6 0x9246af8a991ab6)) (q (w 0xd445a782c90caa 0x20045dd894b05c6 0x3a9c1bc87ff03ae 0x16ec01382dd1f46) (w 0x9e108820f02a2 0x16fc41d86231189 0x3634436886910d6 0x75e17082c90586)))) (q (q (q (w 0x21a42df824b1ba9 0x307c19681d710da 0x5442dd80271b06 0x3a2a013c00103f2) (w 0xb7c1718a9f169e 0x75e0008821104a 0xb1c1258287125d 0x2cdc32f41f98592)) (q (w 0x2674484899503f2 0x75e0eb80011212 0x2b40fccefd0f25 0x83e00089090156) (w 0x208c410894b0531 0x75c10788250002 0x2002124c379004e 0x20fec86d03fa))) (q (q (w 0x307c0fe82879212 0x26aa124c5bb0492 0x307c54f8b37122a 0xf847e142dd8b76) (w 0x1ae43fb435787ca 0x24341828dab06b7 0x1f9440287ff100e 0x13d400043619542)) (q (w 0x19b434c87cf07ff 0x212c4268845121a 0x34c1dd83610412 0x3e84620840b0c06) (w 0xe540308aa105d2 0xde401183590716 0x34cc1248ea7122a 0x211a1b0c80100c3))))) (q (q (q (q (w 0x92403083610412 0x349477e801480c3 0x464a89eb1c4e 0x16ec0308027134a) (w 0xd866928b5c8493 0x32544f588b31c4e 0x220c71388b289e3 0x84c278812f0252)) (q (w 0x26944f58c950492 0x4be01385bb00c2 0x20648580811235 0x4124c1291c69) (w 0x24346e2811e89e3 0x94444888d511e2 0x339c492827f0516 0x41dc76e8bc5174e))) (q (q (w 0x1e5c10b80010152 0x47c8588000823f 0xea08fc9a509e2 0x82c08f800105ca) (w 0x16ec01389a50102 0x389c3c9411f825e 0x412490b31a4a 0x26940978081023e)) (q (w 0x21b2040c5bb004e 0x3c0c836407180e2 0x4097807105ca 0x1c4172803b0102) (w 0x47e040812f0002 0x85e47681ff10ad 0x92643981ff1241 0x2f7c13e86890cc1)))) (q (q (q (w 0xa2e1458cea84fb 0x1dda278c90d0f35 0x1ae449445bf8b0a 0x1ab44a18a392292) (w 0x1cdc3db893721ce 0x48c0f4885c8c47 0x90c31183490222 0x1802311c223060a)) (q (w 0x88c11386230836 0x188e43f887b09e2 0x88c31182c1155d 0x275434b4623867e) (w 0x3dec088852d0692 0x250c51c866d1502 0x90c3c98e3d0d5a 0x30ac300879b0c06))) (q (q (w 0xc146758623091e 0x21fc20d8227067e 0x28bc54946238446 0x2a74000464f8756) (w 0x89c31188d50cf7 0x13c627882230836 0x89c111841b0cf5 0x89c145879a8c47)) (q (w 0x188c27882230836 0x3dec2a881488447 0x14d45cb41499502 0x9065a782408517) (w 0x1a72111c2230ed1 0x1cf43e288bf18a2 0x10ec28a877b0ee6 0x46c35c85df08c2)))))) (q (q (q (q (q (w 0x1af447f446186d2 0x19b44d144f19d0a 0x13c452287c50d36 0x8aa278c6af06d2) (w 0x26746c382e3119a 0x454349815110d6 0x118433e86af09e2 0x4c111422b86f2)) (q (w 0x13c685e8d6508c3 0x2f7a311ca0f0b89 0x2eb2344d13f0b92 0x347c4cd46c9822a) (w 0x259c2c289a88f73 0x20ee1b486c88fcb 0x20ea450cd1119c9 0x1ee44e9483b860a))) (q (q (w 0x3912459c9630d5a 0x4aa462cb1d13fe 0x22ac4c786ed0f22 0x15042b6412b8b0a) (w 0x171423e805909a6 0x7645f18f1f0b86 0x161c37687830f22 0xd64121834288fb)) (q (w 0xeec13f84070586 0x1cec3a58b1d075a 0x43cc4094407860a 0x76a2b6c9051f7a) (w 0x171429184a50e36 0x129637687910c26 0x1f3420082650d31 0xe02252c4a50eae)))) (q (q (q (w 0x2a8c00042f185e2 0x243c0c388ec8c27 0x27c36d8126924b 0x27e20989e91376) (w 0x49e09b803d21c1 0x1bca209cfa510ad 0xa64412492f8b0a 0x25c628d80008533)) (q (w 0x9c41383790531 0x16ec4018ea68533 0x200c3c480609007 0x207214cc0270532) (w 0x2b4000478984da 0x63c44a855f1007 0x157e14c830f1ab6 0x157c0f280d10295))) (q (q (w 0x3c0c4ba455f8532 0x8043fc800105c2 0xa643c4855f107e 0x209c0a589c8904f) (w 0x157c41f82010ff2 0x24d20a5c2990f12 0x30022afc75b0da6 0x211a369c5470dd6)) (q (w 0x435a3fcc8010402 0x10a6214850d1e8e 0x2a040888a2d1265 0x8c20d8f7b0a5a) (w 0x209e14c878906f2 0xb6449acac70f25 0x261e7138d5b0872 0x17442d384d91269))))) (q (q (q (q (w 0x356c71389870b9a 0x3084452848a8b4f 0xb8c3fc48a58a1a 0xcbc02388a512aa) (w 0x46c388270b4e 0x17342e882990f12 0xd443fc40478296 0x1e241bc85a70a9e)) (q (w 0x441380470532 0x12e43fc432f8296 0x169c0238439065e 0x40a582990f12) (w 0x6cc3da4047904e 0xb84054814f0abe 0x209c023851b1b52 0x11e0a580011b0e))) (q (q (w 0x1a8429085f50585 0x30543af850709f6 0xadc2a788af1112 0xfd44aa82350556) (w 0x146c6d4833305c2 0x3614463414b829e 0x7b47c5827904d6 0x1e240a591111f62)) (q (w 0xccc17080470532 0x52e0a7851b1b52 0x52a0d9c1730b99 0x35141cf414b8abe) (w 0x4c21482230d26 0xccc0a58009001e 0x52e1bc851b1b52 0x7b642e81f50fe5)))) (q (q (q (w 0x244797818706b5 0xb0c5ca82c904fe 0xf5c3f783bb14ba 0xd5c16d840d04d6) (w 0x102c1718800856f 0x8c0fa8115056e 0x2e7414c878906f2 0x102a15bc0470296)) (q (w 0x36c2f4432f91be 0xcbc6ea82db10da 0x52c5ce81ed056e 0x52e02382990f12) (w 0x175c22987330c0d 0x1f1432c86990d36 0x3a1439b8a450f6e 0x25f4486866d060a))) (q (q (w 0x3f4c4bd913106d2 0x23dc3c4823704b6 0x1f220f6c9750d76 0x25dc1bc8a7d0cea) (w 0x218c170811503da 0x8c0a58c1f065a 0x11c14c878906f2 0x304c4ca40478002)) (q (w 0x16740de86f10116 0x15447bd85510b9a 0x17445af8d5c8117 0x22c2a885cd0092) (w 0x22c61e834f008e 0x113456e414b808e 0x39f434589bd1792 0x375c06f8b5f1882)))))))) (q (q (q (q (q (q (w 0x30f426c850909f6 0x15442e685d10116 0x366400041ed808e 0x26f45e48add089a) (w 0x1245af91150d16 0x7b426c850909f6 0x22c61e85d10fd2 0x17340a58dd701be)) (q (w 0x7ac02385511cfa 0x52e023808b187a 0x31b411082e11569 0x7b61bc84151b1e) (w 0xb843da8f0302bd 0x1744365851b1b52 0x7b400091150aa2 0x1a2c3af88a71cfa))) (q (q (w 0x3d2c13d8abd16be 0x173431685090a0e 0x6ec2a885d1098a 0x13142e680491276) (w 0x15440a586530ba2 0x2da488d4049808e 0x52c02486a3166e 0x28140234049808e)) (q (w 0x57e14f8c188297 0x102c1f0815d0001 0x3a920aec4c1008e 0x6ee7c58d2f03e6) (w 0x12402390ef1dbe 0x243418b41ed82ba 0xa66799800084f7 0x9ec37983ff0fbd)))) (q (q (q (w 0x3ec46fd84130b26 0x100c0dd88711f8e 0x8c1ac8391072a 0x7b41dd804706f2) (w 0x574416804910c6 0x34ba15bd0e504f7 0x9ee13d82b71766 0x1240ae814b0375)) (q (w 0x6ee18b89748297 0x36641618e03199d 0x1c542a583790002 0x11c0dd864d0c92) (w 0xae415582e701d6 0x7b40a5815d0092 0x5740f9884681d7 0x3ac4bb80eb04f6))) (q (q (w 0xe2c3e440eb8092 0x5740a9804701d6 0x2cdc02340eb8092 0x52e02480eb199a) (w 0x4dc3fd803f000d 0x54e8848af2807f 0x11c09680630205 0x18e02480eb199a)) (q (w 0xf941c88c471ba9 0x54c023415d999a 0x54e031804901d6 0xe440b582730809) (w 0x155409b80408377 0x155422e85288083 0xe440a9800083db 0x3ac02381ed0096))))) (q (q (q (q (w 0x574205415380c6 0x52c031815302d6 0x576023804901d6 0x333417482dd1d49) (w 0xe440ae897703db 0x11c031815302d6 0x7f402480eb0296 0x5ac1c8815d03da)) (q (w 0x3ac023806302a6 0x2031c14b0092 0x102c031814b0c36 0x11c031803f07ca) (w 0x52c02480eb199a 0x18e296869a807f 0x40a0a9c2ef03d9 0x2374081c007001a))) (q (q (w 0x11c01f810102a6 0x52c02480eb199a 0x33340a581531732 0x18201fc04901d6) (w 0xfc024897701d6 0x23741c88d78807f 0x2bc2024c0e70022 0x2c43fd8007176a)) (q (w 0x3ae5098a1100d2 0x102c63382f90db1 0x8d41f38aa109da 0x1a0a075c13301d6) (w 0x3ac2bd80c30b62 0xfc7d681331426 0x6a2075c6ab008e 0x297c024820f0d5e)))) (q (q (q (w 0x1a409980eb1b0e 0xfc7d68a131422 0xfc09989c9008e 0x4cc4e440eb808e) (w 0x54e4018a108297 0x57620481b915e5 0x1a402480611129 0x52c0f58a131422)) (q (w 0xfc0a981331502 0x3e642054049808e 0x10d42fb80b105aa 0x14ac2ab850318de) (w 0x139407987eb147a 0x1241188cf31dfa 0x2844034814b02a6 0x4cc54080eb1426))) (q (q (w 0x2782024c047007e 0x5bc0b585551ad2 0x28445a784090672 0xe2c11b803f0266) (w 0x1260248153808e 0x3bf407383f50375 0x4cc11a822f19e6 0x6ee5098a1100d2)) (q (w 0xfd40f5cd870001 0x5740dc8aee83db 0x284454081bb03da 0x4cc204840d0562) (w 0x34c6a7415d9426 0x41dc16182431f2e 0xeec20182ab0002 0x44679835902ea)))))) (q (q (q (q (w 0x1240a9815d0722 0x3d42f983790046 0x3ac0238efd1426 0xb5405841b9807e) (w 0x440dc840b1dbe 0xe445098a1100d2 0xfc075815302ba 0x35ec0d440b1808e)) (q (w 0x164c84588948373 0xc141e58aeb0afe 0x1e5c0dc81a3033a 0x6f43e9419d82ea) (w 0x3bb4540814f0be6 0x3d8403041b98266 0x102c0ce81b9112a 0x5741ca87991472))) (q (q (w 0x8c075804902a6 0x284403480b106f2 0x676023803f1426 0x225429686dd1ea1) (w 0x6e609985f30a4a 0x13ac21789c909f1 0x1a409988910372 0x64c3da41b98cda)) (q (w 0x6741dd81b90346 0x2c451c87990462 0x5741ac83951502 0x284c50880690266) (w 0x1240758047007e 0xfc508880302a6 0x200c0f4403f808e 0x20da024c143008f)))) (q (q (q (w 0x2c683a87f10402 0x3ae21c85731255 0x50e04389b50199 0x58c003844308d5) (w 0x54e0048087010a 0x57601e8b350199 0xfc0ae85d113d5 0x17446c1415d8092)) (q (w 0x12401f815d033b 0x12401f819c82bb 0x1bc40e18040833b 0x54a020c0090ba6) (w 0x49c0b8816d0212 0x4dc02089eb007a 0x12401f815d033a 0x1042e88f9a8083))) (q (q (w 0x25ca020c049007e 0x85c47b4127a0d6 0x27ac01e814282a7 0xfc2a883f11f36) (w 0x50e02080490012 0x360c020800901d5 0x12401f81430f7e 0x154437885cc8083)) (q (w 0xfc49589eb21e2 0x10423180490012 0x360c0a787be81d7 0x2401f80eb007a) (w 0x3d8092 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,174),(3,98967590600839),(6,98967590600843),(8,98967590600851),(10,657604719695413264),(11,4868318102952822983531370966679583),(15,14564114486),(17,12214255649),(18,864778000343646241),(19,6509830169),(20,129204898619527),(21,8486322025807343861928),(22,69823804974937088873193587),(23,9335047883686570516513),(25,16107430035),(26,30908242676918713102727459530913218592),(27,1013429227599626264),(29,1040428282691068039),(30,118206695006241),(31,14429986849),(32,118211459735585),(34,12953550993),(35,10671538311),(36,14429708423),(39,1085474173495746705),(40,309515236545769524621889232925),(41,75264524655616365983866994),(42,63144090313623758366330402801736433681),(45,1414163272303001611),(46,123709756735645),(47,16107970707),(48,106112536551457),(49,1693472765024043064),(50,4685796232327512740683547532599351),(51,554663636010172039685301428257),(53,123707273224246),(54,15503646784),(56,1080969474289180705),(57,1941675),(58,13873000950870357991512),(59,121510666362994),(60,41210814433556603670356409465697288326),(62,16980115520),(64,8671010151721199214625),(68,1445724207648178236),(69,123709487816857),(71,103367400765086945107173401),(73,114859537981668596111482906),(74,37783211921949166198521888),(75,963203790936997240536834424849),(76,5050916748228279694518374927654944),(79,47521746761528195163645904610094415890),(83,1085463728604979335),(88,7084252369418885275673),(91,7121231429258632699934),(92,9187564043225575850098),(93,12214747190),(94,1053962170041901149),(96,8265006138415385100321),(97,9335047882586253582369),(98,139104395567159),(99,9187564043225642967215),(100,8671005648672871801005),(101,12953452601),(104,10671595659),(105,6862891436133170233377),(106,1035928528602734689),(107,309514329630138465305336471574),(109,8892344074953217671325),(110,53337808857393428150824410414122745871),(111,1013431425616298014),(112,2028471242300489109506482273075206),(114,309514329630138468605683499040),(119,8892371076209278574706),(120,1053965467771215905),(124,64987511238522682488291475),(125,64986219916900675764797586),(126,126034796605192810220724249),(129,554651545608169674432371097633),(133,66498779238556251163148428),(134,544757696146978173362172469387),(135,995394484165582994),(137,940939013525403965817992208413),(143,8671010151720326799393),(146,11806208973589176360985),(147,1035951072483721249),(149,71284962740797043295105425112717058071),(151,9664471073),(154,131954281529377),(159,972895731106128019),(163,1400655221998616608),(164,68010010331576579684188294),(165,118208171548817),(166,14362001441),(167,1013428126678753425),(169,8265006138415519318049),(170,9187564043224099520687),(172,10671538203),(173,1085497268072366281),(175,4021732510230550741026),(176,7626810007714493832351594782195768),(177,116561924391106),(178,878307490923741217),(185,1139534415615557826),(196,14942272559708702466054),(197,309521584070576445756839034909),(204,4564077014091612789087757596278927),(205,623994319813638566126239014941),(210,544759510679549846363074363538),(211,5111739213405217934749683654516769),(213,8265010643114659086369),(215,114852565094406978030247963),(216,1794162),(217,1139534415280013506),(219,36574286156377732552261664),(220,19915357355187736560218307517436674985500227371064),(222,1085491218274820249),(223,10671571083),(224,132502560956561),(226,76471679322054553664364574),(230,36574286156377732552253472),(231,37783175050993862403883095),(234,1121515068766822581),(235,106113409335320),(239,968361341193633816),(240,788217356300238993),(245,14429937823),(252,8855153314043268251782),(263,869282149794259087),(266,15939103901042480971832),(272,873790146729820294),(273,94018043199622),(274,873796743799586950),(275,124804368777350),(277,38884604655603307153002679172822655001),(278,14905419600110310195234),(279,873791246241448070),(280,873793445264703622),(281,873797843311214726),(284,8892339564757191819441),(286,7932937721842857205875),(287,67706930159792552986853409),(288,878308042021896360),(290,161630893957126),(291,1085468127255675049),(292,9298023791147810037793),(294,8892371075658583056529),(295,869291496851210408),(298,8523233532200489115763),(299,1008911880117485601),(300,8486371564852415193233),(305,14942407690241203429452),(306,3874140543242767532066),(307,1666526483470770226),(308,1139540462861721661),(310,123709487775768),(311,132506654941329),(314,1040455771018895529),(315,68010010214469245141696659),(318,41377110001513574599895724425747832977),(320,39050758142697021502745977113048981619),(321,12550774955),(322,284745856257174233466464870422),(323,132504104444057),(324,1121499123901980838),(325,10588976087196347531296),(327,30225064172449968842620944),(328,544759510679549846363074297994),(329,623997044324487282064853688491),(330,1139507474493440166),(331,4746623647146921537925900705128480),(332,777520042916010807289908232247),(334,16980066362),(340,98967926169768),(342,547234787217611050929297162374),(343,83569393803297),(346,1121528813870252205),(349,14020088496555383291949),(350,596758736424482141547269578918),(351,8523359635189951357043),(361,9187564034978970435768),(363,5132066196709777698117437411999896),(364,132506252320925),(367,1085494515534733454),(374,58035080944080241179099169),(376,1085494517749325969),(378,8265123235304366096417),(379,9298023808194401697969),(381,1135012671697158205),(387,37783396492986988307603485),(388,8080642278820653785222),(389,72844680538322124993282214),(390,623996742093032378955101233304),(391,8265109706363475468384),(393,299607786041985620508739362830),(394,100617327632498),(395,1053929184693067809),(396,819754100241612915),(397,9150593972439249518625),(398,8523359632991129526387),(400,76473265944722270825103475),(401,76171514199764864320847987),(403,1040432681274695731),(404,9150287701274698194977),(406,1008893188419813409),(416,1053965470993203233),(421,15101263965),(422,1040432131049119801),(425,1121496924475826326),(426,8597025012095827361942),(430,9187564043225106227375),(432,475421871456965930291498664000),(437,126034796857414182844719159),(439,1823976541990764550),(442,3579078226248215027729),(444,1581239),(447,557139214373805751035806064792),(448,1085494517749383337),(449,8265006138415116664865),(457,9187347845152077373612),(459,9335174030110903435433),(460,75264192533143952200892568),(462,1116998273120780440),(464,27506087995559712257204246),(465,7708108006276379231926934898696224),(472,8117274542246364078220),(482,1044962122311319761),(488,596749969571990183645884940344),(489,1053969320357929080),(490,1950141653927059482),(492,1085496166010282159),(495,136904768463029),(497,129203757637771),(500,11806749441829015871520),(502,11438305414780385902632),(503,1008905832937685025),(505,9187564043224904753297),(511,130872713745144500380434487),(515,1059735010793124028277760385050),(519,10671571089),(520,995415378645115026),(521,6862900449929494741025),(522,1859771),(523,1072108970650359255324858507286),(524,824246153520488512),(529,1008913531800895521),(530,1805998431794724936),(533,8264979098125117898785),(534,1841990940500246534),(536,6862900447730471485473),(539,67706930236360894014677025),(540,1013429227600052418),(544,4888645093211510583189242364878991),(546,76170259600460679507083319),(547,117661167575174),(548,126457260597382),(554,127243279833567804797796360),(557,1049465171511795922),(559,10671497359),(560,107213860454534),(562,69822624230189585816412306),(563,9150666051479267770566),(564,3579439765654531617179110517549393493321203744),(569,8302021236950171861131),(570,4422100148680620480214831994126451),(571,7158165463545855164550),(572,128657491845258),(573,309521584070576447957808676896),(574,321026965525019457111936381779941646952060755439140870),(577,940872213068847001731569688648),(578,2535529008929148051665152995754010),(581,616566683415326501548720259187),(583,14362820694),(588,878307491057958945),(589,1085473624812920889),(591,106398237835989660226748442),(593,871613154393549479221185921039),(594,49782338622447730383257815596877647070623374105906727938785796106),(601,12618117929805699014681),(606,127558852821175),(608,12953460881),(609,15975677573690355572768),(612,1116998823077904536),(620,1085491219483205826),(622,118211795902578),(623,623997043992364815143595565171),(624,120410953375858),(627,9187514500331140153544),(628,517249969361716922252418954640481151582236),(629,981901281160478835),(631,8744747577974642131084),(632,64986515114354248252702858),(634,1072109273214080734491128037431),(635,1693488165703065656),(639,5111763977948659571476252773941387),(642,1121520016837673154),(647,6863013050369298194547),(648,1884274),(651,9297947230505981272188),(654,1824012830304206920),(655,4462655062553778140784560132276376),(657,1747451636638908488),(659,1837523629186318408),(667,12986944724889504055321),(684,1121528813467697346),(686,1121515617918664857),(688,1769969634775760968),(690,1121523314298642585),(691,2535600816705977789725482202652727),(692,9150598488137800417432),(693,1008889883777048600),(694,5030498141343689653481935330533408),(696,6863017558368448749683),(701,121510196109427),(714,4612231017210728636503),(716,1121528813467689154),(719,72846303838287613058605191),(720,76171514199764863985320051),(721,58034195383254618657792033),(722,67706930105748257946779681),(723,8302003213753556131997),(724,537320987417808517285672173590),(727,1117021365481447511),(729,76170591772482038731997334),(730,1040427732599824519),(731,9298276029017134923869),(735,309519770017737215563647942678),(736,1053941280730898604),(740,1121515618656944322),(747,2900067),(748,129208120270962),(749,70730536237639808068935794),(750,15436898419),(751,15705333875),(756,1085491220020125890),(757,1085491220020101314),(758,75264524660127665011499202),(759,1139532215182966941),(761,1013428127752511641),(766,8892371099301103132841),(767,7158106903557298151558),(771,197919140020264),(773,1135043461982560371),(775,98968060395688),(776,9298280536463375671411),(777,127558852591799),(778,6826119560573819879577),(779,13873000950870357991480),(780,15503646887),(781,869293696008708231),(782,8892344040315849678878),(785,1715924790516776992),(786,871585959134110364018242494496),(790,1013426478418247825),(791,200118431744044),(792,16980033590),(797,9187564032779745771693),(798,8892344074404938547394),(799,106113543643281),(805,48060594305462168882036760),(807,284754017687187867269845041178),(810,810744701695393960),(815,869293696008708238),(816,9187564043223227007144),(817,1121514517198987417),(818,8043645194137707954209),(819,9187564043223428407471),(820,842273747646120104),(823,13872496542212319518776),(829,127008761233591),(830,14362787926),(831,136904298914000),(832,7121294495597609738408),(834,9335174030110903435477),(836,75264635367613154605940912),(838,1121520016233611421),(839,1135041810500321395),(840,96718677800160054364004384),(852,98967590625448),(853,2072690),(857,7084387480707046834209),(858,14315123814493904920648),(859,1532018),(863,1135035763589070963),(868,16926990841650492131721241),(870,16174686353),(871,8892371098751817441474),(872,7121253956603356496011),(873,4564079491785596557573017956450444),(874,139104932995265),(875,1013431426891710658),(877,1769933346462318598),(879,15089702383366206349318),(880,14315123789751604543522),(881,490938543972614188),(882,15053106169082507141192),(883,15089887040847405711394),(884,66497856869814173953056908),(885,8302030247998388715677),(886,3514655),(887,3547451),(888,1013431425616593053),(889,14020088512500852293692),(890,3219733),(891,1121523863517569138),(892,36574286124867380446691360),(893,702640713217089569),(894,3449113),(895,72846451475293346767110286),(896,869297544232296601),(897,3416349),(898,3514653),(899,3547421),(900,1966194),(904,9187577559523358728417),(905,3547423),(906,1085484072456175761),(907,14499591230488700059682),(908,810744151738220686),(909,14351814606019314769930),(910,3187043),(911,96217939001483),(912,3186983),(915,3689583026114675408906),(917,224853081022474),(918,10551929453568162258958),(919,819754099772031030),(920,36574286205931623916429337),(922,2892087),(924,3449143),(926,3547447),(927,2434136759790973803798492227059736),(929,3350841),(930,3383611),(931,4888541082671279103404165731303564),(934,13872496542762679066649),(935,10552573517245358268442),(940,3547457),(941,1139534415279964305),(942,1013430876666085521),(943,8486515705333084250312),(944,2535600813381616239697596120277017),(945,15052993577442018517068),(946,711649014735487006),(947,123323420671525002857349152),(948,126453636219014),(949,132504104665263),(950,3481935),(951,1139543211977146562),(952,9187564045425672847533),(953,3383639),(955,284755528881373903497283764246),(956,3514711),(958,3383643),(959,6973711529761297465501),(960,1013428127618662594),(961,3514715),(963,1044962122311065775),(964,118207701319704),(968,3514721),(969,131951194357894),(971,702641815480746012),(972,1116972981198831736),(973,128652659474566),(974,16174686381),(979,1085463729074946190),(980,981886975428763675),(981,9150593972440189042721),(982,436899743470370833),(984,436897544447148049),(985,1139534413803233425),(986,9298010295746184970396),(987,3416435),(988,1135033564565086301),(991,864778000343957537),(992,950359589014364275),(993,981886983817388059),(996,132504104665233),(997,11585118278274758623261),(1000,7896075745697146716294),(1003,3416445),(1004,104580717184546431103098962),(1008,3383667),(1009,711652313672458273),(1010,1135039062123225181),(1018,98967590600871),(1025,10671480967),(1028,8892375600152152965314),(1030,684627416971264024),(1031,1121520015293784209),(1035,1008913531800780833),(1036,19109620060948192389804584231946657818),(1039,1085466478256726191),(1047,11806208973589243494429),(1048,623997044324473765766668763251),(1053,299616248301339463385859964953),(1056,1013424278791012509),(1060,1080963976328306711),(1064,846825948315481241548315213846),(1065,1085466478122352670),(1069,19647110820264355939172366),(1071,1121530462734835865),(1075,1085491219952844953),(1079,1121528813467484317),(1082,623959260079304414858322509841),(1083,5111783787106089102680144208855155),(1085,819735405792378934),(1087,837749804301860922),(1088,8892344073855115559106),(1089,864771402066083904),(1090,29079742750146929419105613692732178458),(1091,1950094376806252576),(1093,1139543211977138370),(1094,596758433233301089616807788576),(1096,981864992377716826),(1098,1008886590141939808),(1099,1085463729074856075),(1101,1288047087694561297),(1103,1085491220019953817),(1104,1040432131384664214),(1105,436896996973076505),(1107,1013430325701976209),(1108,9187564043225643262066),(1110,69823768112991732306780275),(1112,63475468542804654927126617),(1113,71032878386471417636184090),(1114,7626485627222399406598216510439458),(1115,86441553801713007995387935),(1116,1013428676434567313),(1117,931005870987166365753912754266),(1118,8302030249098034733250),(1119,11437526309087280939033),(1120,8892195421527541555231),(1121,132505111371949),(1122,299616248522722925113529073690),(1124,1013393482733314071),(1125,8633945523490546639020),(1126,72846414577304898322686109),(1129,9298127374490807648380),(1131,3914940843157395123115444261830678),(1139,9187514500331140169928),(1143,873778601589293190),(1145,103915929821352),(1149,8633945523490546639005),(1153,1121522766153703619),(1156,1085473624813707417),(1158,1925234),(1161,27505276271257128777539606),(1162,132504104542361),(1166,74960558977053760920043654),(1169,981902925864427635),(1170,8043645209524696244251),(1171,16711688361),(1173,864778000075456545),(1175,114852565094406982325723196),(1176,127004935708817),(1180,614090803557945502307043065990),(1182,120408268595339),(1183,16644530296),(1184,127008761372807),(1186,127005942538418),(1188,1080950782457028641),(1189,9187564045425672986799),(1190,1035951073960067161),(1191,859166961513258265664530341919),(1192,596757829619333361351267836049),(1194,76171477090079192420417688),(1195,247614305093047990154204168202),(1196,6863017558367844589683),(1197,9298167937122211668057),(1200,8855301933380995850273),(1204,68010157901031067291451425),(1208,12953518225),(1212,26297162157928485549760538),(1215,309520072249075010235386822685),(1217,1966299),(1220,13023797680638599102495),(1222,1135043461646295155),(1224,37783174906860529969782809),(1227,1558296054712188943),(1231,792357796619918106011788296224),(1234,1008911879848075288),(1238,1121502421832638609),(1240,55915217504139753480732694),(1241,3383583),(1243,19647258430245742634549270),(1244,837748702038335546),(1245,10551947470165694996502),(1247,4665429634035850269335508341833760),(1248,3449209),(1249,3088705),(1251,8264979067335235330075),(1252,10671538321),(1254,12987052816778589241376),(1255,36574286124865180886564896),(1256,86744006622064543264923670),(1257,3579082731495297900570),(1259,13651153631026661179442),(1260,8523220017003560591474),(1261,2892091),(1262,1059731987518848873676346228762),(1263,1966204),(1267,1080969474154668091),(1268,10551947470165694996494),(1269,1008911880251637793),(1270,69521204589664903401562266),(1271,11437526296992653131814),(1276,1116998272919207993),(1277,116010826260627),(1279,2629947),(1281,309514328670813196232205615135),(1282,106114214731921),(1283,1121523864993988761),(1284,19647258394216945615552526),(1285,11806713413031996907552),(1288,118208171548814),(1289,118208171557017),(1291,284755528844462396549617623062),(1292,15772000427),(1293,127005405356167),(1296,13023964301730452537376),(1298,132506252411081),(1301,309521584070549411513952895005),(1304,3416379),(1305,2580767),(1307,29319845686888028321480733),(1308,1134987379708313724),(1309,6862904954082770862138),(1312,1040432131049119914),(1313,26297162180433289144352782),(1314,3383607),(1315,36574286084320138514333728),(1318,2810167),(1319,3449175),(1321,26599578080260235488083990),(1322,309521584070549423609117614102),(1323,26296202859679909463449626),(1324,8671005642625087955083),(1326,106114617548957),(1328,9187564043226246914162),(1329,1040432131183337622),(1331,74960116147105199498666038),(1333,9150593972441799458873),(1334,37783396492986989851140125),(1338,87421510426771),(1339,102815008759955),(1344,14430003350),(1347,1121515067424546930),(1348,18136064257745605194104854),(1349,309520072913274905323253260317),(1350,11812552846),(1351,3416411),(1353,12765664863547799822362),(1354,138551418560636),(1356,1085494517078286505),(1357,8486511176441534857249),(1359,132504104575133),(1360,139104395731117),(1362,1040432130981970062),(1363,1135009371148263485),(1365,864793938631483456),(1366,1135035759427330109),(1367,15503745190),(1368,19647110820264355939139598),(1369,1085473625149374632),(1371,1085495067303862445),(1373,972895731307700371),(1374,118211795427475),(1376,1035930179481075739),(1378,1085489020795371696),(1379,118209245339783),(1380,1135030266030686301),(1383,7084382987553988771984),(1384,130304208887976),(1385,309520072027714081350872203293),(1386,2332704912893443004169322554933270),(1389,37783396497499936803749944),(1393,4685689757393953241241532473016346),(1397,309521584070553912365539541018),(1398,9298275992726473170974),(1402,1117021363333701687),(1404,8265127720761850642528),(1406,8633913992245169733770),(1407,8486322025257252348046),(1408,1116976274834137143),(1411,96723216208178772049264672),(1412,309521583664748077784295014425),(1414,7084369466306188484638),(1415,1116999922856960055),(1420,12765561280206010277919),(1421,8633913992245169840270),(1422,11585073225236054728730),(1423,8043600154838469697559),(1424,96768768565387),(1426,35063091916325800731099158),(1427,1693481561116835896),(1428,94905288935630121780789279),(1434,118761685377159),(1435,106115020071065),(1436,539807147055622696829560471690),(1438,1116998273120706712),(1440,1121523315305160857),(1442,13872496542762007986201),(1443,27808651527885493341773846),(1444,136903694753961),(1445,1058442130840871051),(1447,12953493680),(1448,1080982672120619165),(1453,9298280537014675341427),(1455,15101264077),(1456,1117016417008984216),(1459,15101296841),(1460,106114483200145),(1463,9297861641219789971484),(1464,27808651491856696322809878),(1466,247615514018863101733507317766),(1467,127007620407462),(1470,16926990841650492131688462),(1472,136902151151773),(1473,1085497268139204777),(1474,1121528813870252208),(1477,132502963167313),(1478,132505110650929),(1479,113647919311233919278841905),(1482,8633913992795529773222),(1485,15772467324),(1489,127008761258150),(1494,16926990841650492131721238),(1495,1085494518957400233),(1496,1585333595798052896),(1498,139101174431901),(1499,6368961371981203987926392372650033),(1501,1085496714558021798),(1502,9150296712870456139806),(1504,5050916748228279694518374927663136),(1506,1085463728604979342),(1507,12953518141),(1510,27506087995559712257204238),(1512,10551929453568162258970),(1513,8043618172539877081231),(1515,9187564043226247241842),(1517,1044962122311319752),(1519,1121530463808970968),(1520,11812520075),(1522,120408805597319),(1524,11437373169657520209951),(1526,710635919714376543991970873366),(1527,15101239504),(1529,1585381974309797920),(1530,37783211921946417352228890),(1531,1121528814205984976),(1532,10671538315),(1533,12618090910408166268950),(1534,4543789635498434097596882393235481),(1538,123708816728209),(1539,596758433233301074223644999712),(1541,127000640020519),(1542,981886983818403975),(1543,76171514199766513923891408),(1545,8523377665534265466995),(1548,4021732510230617849890),(1549,4612208486017445355549),(1550,27808651527870649867649046),(1552,1135044009322422387),(1554,309521584070535900715876286496),(1557,15571148995),(1558,1040450275608019079),(1559,981902930294153331),(1560,9298276029012705771609),(1561,118208171483271),(1562,76171514109684623221391475),(1564,6863013045421294633075),(1565,9298280537015010918515),(1567,1044962122311000233),(1572,113643639274792352479641625),(1577,15235113075),(1578,972895731106177177),(1580,86446239720617418101612566),(1581,579425761747684947183067717747),(1583,1085494518957662409),(1585,101167351980179),(1587,9150688560678224183411),(1588,9298244509318174744777),(1589,37782916796570231252451357),(1592,9187564032778806075537),(1596,136902151110809),(1597,7785363769252576936051),(1598,69521278376613707965841523),(1599,9298280541962477576307),(1601,11806479192865622130720),(1602,11806479192865622065184),(1603,1139547610493149365),(1605,7932964730244871307328),(1606,76171514199764863649734771),(1607,1135035759427559515),(1608,1121520015294005401),(1610,1008911880117420065),(1613,1121528813870399686),(1614,9298280537012527595635),(1615,100615985504398),(1616,12765561280206010277917),(1618,1013428126947156118),(1619,4612122915974116933661),(1621,869290946491195534),(1622,8892204438073652748433),(1623,309514329630138468605683433504),(1624,9150449853955188408377),(1625,14020088505352482938909),(1627,871585959133831136440144814112),(1631,14020088496554242416693),(1633,69823362077433436214272115),(1636,708156714351824009264122552334),(1642,4612203985716957085783),(1643,8892267487368790024334),(1646,1135041810433212531),(1647,120410952949907),(1648,1035946125889290374),(1649,1035948325248360595),(1650,1040432681274695830),(1652,8043748777478558138458),(1654,76169447916705337222463644),(1655,118208171458695),(1658,48060409819999336426815512),(1659,968382784086392978),(1660,111829918476942290041921591),(1661,66497856833785376934101137),(1662,11437499272096421175334),(1663,1040455773099180175),(1665,9187564043223428407410),(1666,963870386017198219),(1668,1121528813870399654),(1670,12617969311018801094687),(1674,26296202859679909463449614),(1675,8523224525002308313241),(1681,96217938968711),(1682,96217938993287),(1683,120407194804371),(1685,1589834447854518322),(1686,6863013050369096867955),(1688,864790096045736000),(1691,9298244509318241452204),(1692,842260551761551502),(1693,7158151948349799022735),(1694,72844938756707060769087634),(1695,1080969474289565729),(1696,1040455773099180166),(1699,100616455315603),(1702,1135030815786868892),(1705,123159598211216),(1706,9150566928848098377817),(1708,69520060742900351029821599),(1709,118208171581587),(1711,788217355763310608),(1715,16174686377),(1717,968374535870103697),(1718,1116971880478941265),(1719,126453501124623),(1721,56826413423925238221193367),(1723,15827824379233628250182),(1729,1008911880251703329),(1732,1040428282691182727),(1734,6457072074813548388382),(1735,1044962120163614886),(1737,309521584070553915114050027549),(1738,1040432681274704047),(1739,9335174027362191507637),(1743,7969898747490334834833),(1744,1121528814205984944),(1747,37782326473739374294351901),(1749,37783396492986988307562525),(1751,9298167939323516395550),(1752,1121523315976298665),(1753,118761685573767),(1755,1117015867252736089),(1757,623986766646973886522026549280),(1758,9150422813657874776121),(1760,8080547694432385982598),(1763,1053965472469549145),(1765,96768768655499),(1766,129205501902912),(1767,37781108803955435071840278),(1769,941344690761965702),(1771,132506252288153),(1773,9187347845151808798750),(1774,129203220398110),(1776,34760233285634986286137366),(1778,9298280541963685331113),(1779,136902151209113),(1780,1085494515534741673),(1781,12654984380961251581974),(1782,1121502422637977753),(1783,896308694488260742),(1791,37783211921949165929889821),(1794,1932097572630626336),(1795,1053965470993154081),(1796,1134986279256858705),(1797,104576695600647841765384221),(1799,1414224295265525810),(1800,6494042135150621548688),(1801,100615985537171),(1803,284752808613717738307371589654),(1809,9150666051479267647654),(1811,96217939026059),(1812,12802603403636021887036),(1814,100615985512601),(1815,58639691477383589835980938),(1817,284752808613717738307371589657),(1818,96217938968721),(1819,8117414168678488023180),(1821,114852565094406981922807837),(1822,136905372786883),(1826,11806461178467179749408),(1834,74961333740315296645193758),(1836,124806650757288),(1841,9150566931049000927325),(1844,9150404784419448447030),(1846,103367622207080622914215958),(1849,968375087236817043),(1850,1040432681274720431),(1851,1040437628540108969),(1853,10604134430),(1858,11437499272096421175318),(1860,963870386419859479),(1862,128654941454504),(1864,828762948898177171),(1866,132504104698040),(1867,75264524642109965081100456),(1873,1008927826593251472),(1877,16174817457),(1878,1117021360649674841),(1881,7896044219949998620695),(1882,309502843506551433487194472470),(1883,1067481767030948006),(1885,11843201539279130247199),(1887,106114617516185),(1890,309519768837001462063827255318),(1893,11585897383967863488556),(1895,197919140159528),(1898,7969934784534295027859),(1904,6973711533059362496566),(1905,13651113095329869389874),(1906,8117544790661948219532),(1909,6863017558368784269427),(1910,120407194837142),(1911,12617964804669589348383),(1915,123617129618052973334986786),(1916,15772115115),(1918,87421711753363),(1920,96217939001489),(1921,1058442681200550027),(1922,43221496398194943306489878),(1923,87421711687819),(1924,9150643526327190954077),(1925,1121530463808970936),(1927,76171514199766513923522731),(1932,2398324455051618361358),(1933,36574286124865179275755537),(1937,7084369463005371957271),(1939,8043613682685285965914),(1942,50478224155869445255217178),(1947,15385102504420222361626),(1948,1139543212648169648),(1949,11812520078),(1950,873795096142897298),(1951,1085491219214647472),(1954,132506252443793),(1956,123709823778905),(1958,11812552870),(1960,14020088509750865256508),(1961,1585320401054203919),(1962,136905372811497),(1963,16712024297),(1964,1121528813870096557),(1965,436896997509955606),(1966,131956428898385),(1967,12282306727),(1972,206716307021912),(1973,1121528813870317752),(1974,8043744286519219970071),(1977,8043618185727237677083),(1978,8117490716677812420753),(1979,127006680727726),(1981,14497276099),(1984,716157013416091783),(1985,6973711525362110013470),(1990,131953476337832),(1991,111829881506892948957519927),(1993,1135035763588341853),(1995,34758831188952601950732314),(1997,1008911880251736097),(1999,9335174030110903509197),(2000,132506721984685),(2001,1008911879848984609),(2003,128655813476472),(2005,106115422920857),(2006,139101174407321),(2007,12987070831177367224352),(2014,9150422813660022513722),(2015,106394622395774242019573792),(2020,9298275989428407902297),(2021,9298275991627162722397),(2023,9298140900131283918875),(2031,86871284777103),(2032,1085494517279613073),(2034,284753715345052498618726211606),(2037,74961665925842512922214550),(2038,9298244509318174343337),(2039,9298244509318174482601),(2041,7969961800084342595720),(2043,7121253956603625144465),(2044,7896044216647773003834),(2046,120407194738827),(2047,100615985438855),(2048,120408805466259),(2050,63145348291007673556275872826944610333),(2052,87421711728779),(2055,11585046203638290464813),(2056,2072816),(2057,74962256266689966742110352),(2058,8043618171438351753274),(2062,1134993977180651535),(2069,1053959970750406745),(2070,1035947771532107803),(2072,1035945572240924761),(2073,9150666051479267631272),(2074,127005942538416),(2075,708171222568765808352493305887),(2076,1884347),(2077,106394327545096192712704032),(2079,12953428125),(2082,8043428983966091452445),(2083,9150593984536695742522),(2085,2072806),(2086,1121528813870080169),(2091,9150449851754554531870),(2093,5030569954562493603929949803167830),(2098,13909362977973501091862),(2103,203417369329699),(2104,1085463728873414795),(2105,12550758539),(2106,702645114417717281),(2109,1080947483116838945),(2110,614090803558139176332473483398),(2112,7969961829224621981831),(2114,44131105699797613446176793),(2116,36574286124867380379582496),(2123,11409866894),(2124,127005875323022),(2126,96723215973969593341706272),(2129,6862891440529069260833),(2130,123709488234649),(2132,7158178969948368552070),(2134,3579082731497109848095),(2140,1585320401322639375),(2141,106396024100597272775221274),(2143,1035930179346604093),(2146,8117274542246028517515),(2148,309512515282083774287235506190),(2154,139103322177693),(2155,14497112150),(2157,9187564043226314358984),(2160,972877035583225992),(2163,16711999683),(2165,12618009843414642122777),(2166,12987052816778924843040),(2167,869298093518168209),(2168,864778000343892001),(2170,106114617548942),(2172,1117024653345759287),(2175,8080538682834816122944),(2177,1040432130981806131),(2183,9150296712868308394014),(2187,9731956875),(2193,16980123821),(2194,1053928084375609375),(2195,127005875388566),(2196,859185701154617269142688104474),(2197,878307490922766367),(2201,8043645190834743615543),(2203,65893320146010066409169031),(2207,1121528813870227632),(2211,299616249518986732075724759071),(2212,916113412467674390415538610231),(2214,104576326557677776622018591),(2216,309512515282083774287235506198),(2218,7932964729695451136033),(2219,58034195383254618657267743),(2221,1558361475721683025),(2222,3752530530693246216296961308573718),(2223,9150301219222755262584),(2225,58337533795945429102469178),(2227,8892384591956231446653),(2230,824254950284402785),(2242,10671570967)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577049 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1efc075c14f1255 0x124004803f0287 0xb2c13882a882bb 0x104484041718592) (w 0x4242e6859d0de2 0x4dc0b68009000a 0x67601e815d0aa2 0x5b40ce810f0b99)) (q (w 0x57409b855121c2 0x4d2002c03d000a 0x5b4084810f8e2a 0x3e6c6c1803d026e) (w 0xfc024800513d6 0x43a01ec0410012 0x27ac01e810f8a96 0x12402080051b06))) (q (q (w 0xd02002c03f0012 0x25f201ec03f0d72 0x154402e40418492 0x1d940fb826d00bb) (w 0x4de002803f1106 0x176075805d0079 0xf401f8137001e 0x43c400788a681d7)) (q (w 0x1d9209bc03f0f7e 0xfc075813722ae 0x25a2075c03d000a 0x4c02e8013007e) (w 0xf601f803d01d6 0x15f420e837f0b99 0x41d448d405d8b3a 0x17442cb88810c5a)))) (q (q (q (w 0xfc0b285cd16be 0x11cc83a888281d7 0x151c21c88bd0eba 0x59466f800501d6) (w 0x794099814500ba 0x77c4e4405d807e 0x1e5c1038203002a 0x1740d0819321fe)) (q (w 0x17666f8005007e 0x6842bd85e90f25 0x138420f8cdf000a 0x77c0f240eb80ba) (w 0x337c00287970406 0x284c7fe9074826f 0x3ff43f84137826e 0x220c509826d0402))) (q (q (w 0x1401f8137106e 0x147c420413799be 0x576509859d16ce 0x4da0b2c1331dd9) (w 0x107c26d80eb02ba 0x77c776405d80ba 0xfc44a88830422 0xf402e8cdf000a)) (q (w 0x5947fe8fa281d7 0xf402e803f01d6 0x2842d1889481d7 0x95c64a813303c6) (w 0x337c002803f01d6 0x2be2075c03d00ba 0x3ac0d081930b46 0xfc01e8cdf00ba))))) (q (q (q (q (w 0x272464a403d800a 0x17601f82570266 0xabc64540eb861e 0x3ac4e4803f0266) (w 0x132075c05d1e0e 0x13606680cf04e6 0xfc0028d5b0b49 0xfc7d181332012)) (q (w 0x1bc202ec05d01d6 0x10e42e68077185e 0x17cc1068cf481d7 0x3c48587f31502) (w 0x1401f850d083e 0x576058826c826f 0x15440c780830da5 0x20c84288828107))) (q (q (w 0x356c2e98551006e 0x20e002803f0b56 0xfc2a880b1006d 0x57601f815c82cb) (w 0x1e020b2c1650ba1 0x20e09b81650106 0x154450981991421 0x8bc106826d03be)) (q (w 0xfc44180150466 0x3446ad8137000a 0x3d42f940838106 0x28440f280690352) (w 0xf4041815d0266 0x7043c9408380ba 0x1409e81378446 0x2bfa0aec0831392)))) (q (q (q (w 0x3c0422281a700de 0x8c050803f1c6a 0x35ac25d84390eb6 0x574000800f0016) (w 0x1320b2c05d0106 0x17442a6843900fe 0x2840078005214a 0x174041815d02ca)) (q (w 0x1fe007814e80bb 0x1fc041c9490d65 0x1fe262805d007e 0x131402e803f0105) (w 0x203c55d905a8107 0xfc286862d0872 0x3dea050c4bb000a 0xfc05084990aa2))) (q (q (w 0x53c00981488143 0x1fc04180a1000a 0x9dc6e9407f80ba 0x1544002812d1fe6) (w 0x540fd88828107 0x6f469f40158eca 0x140418015001e 0x17403f892b21e2)) (q (w 0xec4275407f807e 0x2862198491092a 0x2aec08490c5047d 0x1405081630b66) (w 0x360c09c89eb1f36 0x1bc84c4149807e 0x52407a823f17a6 0xf43608341121a)))))) (q (q (q (q (q (w 0x115c00284490836 0x146401f805d00fe 0x526356834080df 0x17403f806f0082) (w 0x43c292406f807e 0x27ac6c1813900de 0x106c02e803f00fe 0x27ac0878d8280df)) (q (w 0x57601f841b021f 0x1f545948daf0de5 0x196c3de87e10dde 0x243426683050cda) (w 0x2ca20b2c3c30a4a 0x47c39b88631462 0x24341b283051d0a 0x360c0b28111025a))) (q (q (w 0x8c01e82f502a6 0x59601f805d0082 0x58c263863504f9 0xbdc6d0416d8926) (w 0x4245a88337034a 0x2d6c5038c3b0d42 0x1fc7cd8d83007a 0x2582084c05d007e)) (q (w 0x4b448681090c12 0x5740b287ab02da 0x115c002844900de 0x360c7cd89eb0836) (w 0x42602e807f007e 0x10cc05080f509d5 0x14944868c8d098e 0x360c0b287ab0212)))) (q (q (q (w 0x115c00284491f36 0xfc01e806f02ba 0x1fc1a0805d00fe 0x25da037c05d007e) (w 0xfc0a4407180e2 0x1be037805d00fe 0x43a038c03f00e1 0x28601f805d00fe)) (q (w 0x90c53583bb1f2d 0xb143568c8d034a 0xb9401184dd09f6 0x2a943a381870e2a) (w 0x14a4290886312ee 0x408f828d0146 0x54c6c181270682 0x284037803d05ea))) (q (q (w 0x1411f807b0846 0x17403f89eb1f36 0x4b42944109807e 0x360c03780a10212) (w 0xfc02e807f0846 0x27ac38a891a80df 0xfc037807f0846 0xfc48b40a180ba)) (q (w 0x244408f83408213 0x2462087c05d007e 0x2af40874149823e 0x17401f8d830212) (w 0x1be03f806f0142 0x72203fc25f0e7d 0x12640a140a1821a 0x17401f8d830213))))) (q (q (q (q (w 0x43403790a4821b 0x43602e803f024e 0x14940b180f51ee9 0x43e0968101157a) (w 0xd0431485f109bd 0x33c0598a630736 0xccc00882f70556 0x10c07a80f7038e)) (q (w 0x3fcc292852902de 0x2c086806f000a 0x17401f8101025a 0x4d41728ac48087) (w 0x10c059c001007e 0x21c24b848d00ee 0xf437885ef02c6 0x10e55e801300ba))) (q (q (w 0xd0207bc5551b3d 0x18cc1a0415d921a 0x1020b2c03f00e2 0xb9479c865100ea) (w 0x2c743a480711382 0x11e40008a630046 0x1eac0ae8165093a 0x5d407983bb02a6)) (q (w 0x74429685510aae 0x10c043810f0392 0xf401f80f702c6 0x2c009806f00ba) (w 0x4040868abd025a 0x32946f78ff28087 0x10c4f5855104ee 0x4b402e8005007e)))) (q (q (q (w 0x17401f812d22aa 0x1c603785d08087 0x25da03ad0710001 0x3de28690d71062) (w 0x401180a31549 0x2bac5fa830504fe 0x61c07b87ab0cda 0x8fc17a89eb03fe)) (q (w 0xf0c2bf80050086 0x304c2f7804102a6 0x143486b803d00ee 0x1740388f9b021a) (w 0x47c4354041807e 0x434021804110c6 0x10601f805d00e2 0x10c02081491221))) (q (q (w 0x106086803f00e2 0x28e02e803f0269 0x335c3268bd309dd 0x1b3406740f785d6) (w 0x32067c1c917a6 0x3dc067810705e2 0x8fc03d806f0146 0x27ac7cd80050086)) (q (w 0x10401f805d00e2 0x8fa01ec10d007a 0x27ac0028043222e 0xfc02e803d0aa2) (w 0x1ec033849c8083 0x59405989eb1f36 0x1ec02080cd02ce 0x27ac211823f02c6))))))) (q (q (q (q (q (q (w 0x15442a585551f36 0x1401f8043007a 0x28201ec06f00ba 0x1b44fc404180d2) (w 0x17c3c9404386e6 0xb64026804100bf 0x151c2a686eb010e 0x1efc49580710872)) (q (w 0x1bc01e8d830932 0xf6002803f00ba 0xfc01e86bb0681 0x136895885c8083) (w 0x435c55e862d0ba1 0x455a02ec5510a1a 0x435c02e87651172 0x1544002803f0a1a))) (q (q (w 0x20c2e8405d8082 0x154402e90f1002a 0x4240208005007e 0x50a002c041007e) (w 0x14007804102a2 0x42941364015807e 0x4d202ec041002a 0xfc020805d098a)) (q (w 0x2d7c35e80ea80bb 0x17487885510ba2 0x3c020801504da 0x7ac01f803d000a) (w 0x3ac3c04005807a 0x356c7838136802b 0x2814746403d9866 0x1e6c22f8d38807f)))) (q (q (q (w 0x1060c88f811e0e 0x1e6a02ec1e10001 0x17602e81291e0e 0x1740c7818d0f35) (w 0x2bf4129899280bb 0x17400180a50002 0x3c410588450082 0x16ec48c83411c0e)) (q (w 0xf941f0803e8083 0xbcc4ce403f8082 0x176020803f080a 0x1741c58b691d19) (w 0xfe020803f21de 0x4bc01f80271045 0x1764d68000807f 0x8143ff863f1045))) (q (q (w 0xfc42283170412 0x314746403f8082 0x24541bc88e31f5a 0xd641e584f48083) (w 0x1dac1718795108a 0x40d885c71212 0xde4471803f096e 0x1b42033c63f0ffe)) (q (w 0x44dc1c5879b0156 0x448a89090ed6 0xeaa033c3a500ce 0xf2c0bf805580aa) (w 0x1f5c0008909108a 0x1e543c687070dde 0x349c4b28f931f5e 0x18fc3ff803f00ce))))) (q (q (q (q (w 0x1064ce80411346 0x1a945a4833b1d19 0x3d43cd40678812 0x31545098c2d00d2) (w 0x19a037ca110266 0xe5463c84090562 0x254c29a89a100e3 0x1044c9852d00de)) (q (w 0x1be77b86988083 0x47d5861b0e01 0x6fa03dc04111fe 0x1ec53b879b033e) (w 0x1c2020c04111fe 0x11f44b240718aae 0x268c090811d0d5e 0x5dc028840711ae))) (q (q (w 0x21141ec88ff060a 0x267400082e31212 0x238c01f8981113a 0x2684020886b06f2) (w 0x242405e407180e2 0x61c4ce89d30002 0x21ac01f81b112ca 0x1adc47f80710082)) (q (w 0x1aac7c9407180e2 0xfc4b2818713a6 0x267203dc04110d6 0x23fc35889a322ce) (w 0x211203dc00100f6 0x14d40bc89a11bda 0x1ac47c98777183a 0xde44718123007e)))) (q (q (q (w 0x1ec26a804110d6 0x20e038895312ca 0x161c1ac8bb51089 0x61c5a38a571f26) (w 0x135404188ff060a 0x48c01f896500f6 0xde4471807112a6 0x1abc03dc04110d6)) (q (w 0x43b41e3807e8107 0x1e2c58e80930692 0x26cc51887d70e72 0x2f4452b870b0e1a) (w 0x109203fc3050246 0x1cfc3a083c90576 0xc9465f40a186ee 0x14bc29980a18142))) (q (q (w 0xd2487685c304be 0x1f5c39c878b1d0a 0xc14385870d1366 0x19cc2978b248147) (w 0xfc7ad40a589a2 0x238c03889530246 0x2ce020886b06f2 0x1f74066c7912171)) (q (w 0x336066873a819f 0x2cc050825f0692 0x544051872d019e 0x20c4d180a507ee) (w 0x254c09188ff060a 0x238c020886b00e2 0x22744c0803f06f2 0xd2400c836e8143)))))) (q (q (q (q (q (w 0x1e541e4873d045a 0x43b41b3835f0de6 0x28c39680cf0142 0x54403f81810306) (w 0xc1404189a307ee 0x1c44a9812311fe 0xde4471804110d6 0x1fe44e8981007e)) (q (w 0x1cb403f80cd17d1 0xfc4c0889d0146 0x20c4d1815107ee 0x238c09188ff060a) (w 0x254c020886b06f2 0x1743ff407f80e2 0x22742998523012e 0x254c091803f1302))) (q (q (w 0x21ac1bc88e300e2 0x6c070405d8082 0x343400dc5c70896 0x345402b81231c2e) (w 0x1cec3c8877914ae 0x268202bc30517d2 0x15c02ec53500ba 0x22745f4873b0dda)) (q (w 0xc14052803f1302 0xde4471812311fe 0x1c44a9804110d6 0x20c4d1807f0b22) (w 0x1c402e895280af 0xc7c32f840680bb 0x641bb80010dbe 0x1bb439c834904be)))) (q (q (q (w 0x1d8c3a1805d0e1a 0xfdc4c0889d0a6a 0x23fc18280a502a2 0x21ac1bc88e30246) (w 0x164403889530082 0x15c04189a300fe 0x1e2c251405d8122 0xfc38689b3149e)) (q (w 0x1b6c3918244812f 0x1cec1a4825f0032 0x343400d85148033 0x60c00c87790f22) (w 0x17404b8bd10302 0x1c44a98123007e 0x260444e804110d6 0xde447188ff060a))) (q (q (w 0x20c4d1807f0b22 0x112c2e3401980ae 0x164437287630a2a 0x268452e80668037) (w 0x1454000852d0a6a 0x1c44a981230042 0x104435837911c6 0xf241e386e68043)) (q (w 0x6c01086df163a 0x293c3c5834904be 0x1c344d98a310e72 0xd6400c872d0e16) (w 0x144422807f00ae 0x23fc18280831346 0x48c01f8981113a 0xde4471807112a6))))) (q (q (q (q (w 0x1ec35e804110d6 0x149200cc07b0362 0x2bf200dc4e3027a 0xe0018db3166a) (w 0xb8c43b8b691a6d 0x21144ce89931eae 0x260444e886b00a2 0x23fc18286af1346)) (q (w 0x1af41bc88e30362 0x6441185431342 0x1e6a010c52d0b76 0xc010801b127a) (w 0x16ec2968dc70d7a 0x1e4429b40038032 0x3d5c7d08d368037 0x86357899d05c6))) (q (q (w 0xc0d8822b1325 0x6441180211342 0x22fa001c37911c6 0x2f412185c30e6a) (w 0x1ac406288cd172a 0x180c584402185c6 0xda401089a3061a 0xc4ce89650d26)) (q (w 0x238c00c882312a6 0x2112010c03f06f2 0x18ac47f88cd18d6 0xf4c6d09167095e) (w 0xb8c01089a11f4e 0x8601f8993133a 0xc344d086030ec1 0x101c35580b91346)))) (q (q (q (w 0x2f40bf85c30f22 0x208c1bc88e3108a 0x23fc17189650032 0x2674010899307b2) (w 0xf6447d8003007e 0xaa010c99d05c6 0x2e4543864915a2 0x37941ec86bf1eaa)) (q (w 0x26841bc82e30daa 0x371c4118543133a 0xc010852d0032 0x1cf41a240038b76) (w 0xe00180008033 0x1d443e28b8f160d 0x863498003007e 0x23fc67e82610c0d))) (q (q (w 0x268c28e87a50d62 0x171c33684510902 0x1e4434d869d0cde 0x1d543ab8a451382) (w 0xae01f89810ea2 0x10616682431d6d 0x29143c88bf30041 0xfb2010c03f0e76)) (q (w 0x97402bc6e10e42 0x2274182805d99fa 0xcfc4ce80211302 0x1ac447f4067863e) (w 0x1af44cf406780ce 0xa8403380719f26 0xac58389191c8a 0xc01f8693067e)))))))) (q (q (q (q (q (q (q (w 0x3a34062807080cf 0xfc4ce86930056 0x19e033833f0006 0x2c1c16683811325) (w 0xc01f8693067e 0x10467e88fe80e3 0x19b44d186d90d62 0x1c425789cf0cd6)) (q (w 0x26742bf802100ce 0xeec349833f160e 0x246401f802b1c8a 0x329c4ae40218006) (w 0xae41e890f12da 0x1061d084a712f1 0x19e4b584d5030e 0x301a038c90d1341))) (q (q (w 0xf0c612407b895e 0x20e6f58bfa80ff 0x3a14250801b0e75 0x28847d7401b9c66) (w 0x2861668400812f 0x27444c48f5303b5 0x23d42df89068147 0x13542c28b46814b)) (q (w 0x33612183468167 0x258a067cde90cc1 0x2075c99b19aa 0x140477240f19482) (w 0x2146388f591152 0x29605288f681ef 0x3e32080c7a70001 0xde406441098cc2)))) (q (q (q (w 0x4364e3895c8193 0x33fa087c3f9176d 0x307208fce590fea 0x3354483412d82f2) (w 0x4de24788f5208e 0x20ca0a1c1231fc9 0x52603588d91c16 0x212c73181230259)) (q (w 0x12ac777416591d2 0x1de43c18cc90292 0x195c3de87bb0e26 0x52626a81650cda) (w 0x405413181431065 0x2a4a0b3c58b0b1a 0x175c3cf81671c52 0x5243e182fb0bc2))) (q (q (w 0x24120a4c4d502ca 0x20ca033c12300ce 0xf0c53688c500d6 0x40e008810282cb) (w 0x3392003c0071a81 0xe2468b416782e2 0x1e418a8a6282db 0x12dc145889a80f3)) (q (w 0x5e67b4898a82df 0x59a0c8cae30001 0xd320b3c2511142 0xf0c58e4199859a) (w 0x67648f88e9135e 0x23240cfc9470379 0x68e0888ae28343 0x206a0d2c2690d31))))) (q (q (q (q (w 0x74c33281f7037a 0x31620d3c90f1252 0x183a0ddc7c30346 0x13c4629832b175e) (w 0xb947818d950586 0x30e20dfc2511776 0x4440e1c1671fbe 0x9440e987ef0f5a)) (q (w 0x4dc4838585037e 0x72647b88ff0d5a 0x208c32e81392205 0x12b42a1848f0ade) (w 0x12dc1ba809b02de 0x1db438587b70002 0x148c38e85d70e1e 0x26ec4d9878b1762))) (q (q (w 0x274c2c189810b02 0xaac148416f830e 0x2fc1618dcb052a 0x9444a882e5178a) (w 0x31ec45840bf8d5a 0xdd40b7811103bf 0x15fc05e80bf0ffe 0x268430089d30876)) (q (w 0x74c35685df12ea 0x40e4818704a2 0x25ec2db89d2817f 0x256c09c81de82df) (w 0x25f4403862506ea 0xc9a0efc18702de 0x28c48a88b2906b2 0x256a0f0c9bb0e16)))) (q (q (q (w 0xefc17e88b509e2 0x9fc1fe8401075a 0x3c0c6ca82c306b2 0x22ac0ef8bb105ca) (w 0x1d443c581e112fa 0x1c344d98a311382 0x94403689bb0e16 0x7240c380bf02de)) (q (w 0x2d414741df8002 0x22ac4c7825b10b6 0x183c04883591fbe 0x30e41e183bf077a) (w 0x298c450816719ca 0x2eec0ef811115c6 0x61c128806d03a6 0x2d605f80010392))) (q (q (w 0x77e4ba8f9313a5 0x7240c380bf016a 0x14f425240b58002 0xf341e781850a82) (w 0x161404a89d30df2 0x32c414e89070cda 0x21f44768905119e 0x274a05fc8f711f2)) (q (w 0x6164bd89a11e12 0x1c6c266809d1799 0x15045ba86b50a4a 0x474090848f0a5a) (w 0x2eb452b80210222 0x274c18283650b02 0x25d444e898111c6 0x61403e81870d5a)))))) (q (q (q (q (q (w 0x8605a80bf030e 0x1d5c39d805d0801 0x2eb41df83bd0256 0x23ac1828365118a) (w 0x274c2c288ab131e 0xf0c462405d830e 0x1744be88db00fb 0x16144e9405d830e)) (q (w 0x1744888921013b 0x2fc0c3802102de 0x330c30a4021816a 0x9441268d950586) (w 0x12a4521405d85ca 0x8c091894f0af2 0x1eac26a818700ba 0x5344608d8302a6))) (q (q (w 0x40e98021000a 0x26c1328ab08043 0x1a6434d87ef08a6 0x105c24787cf037e) (w 0x19b443e825114aa 0x3f7a05ac3cf079a 0x3acc0b38c39037e 0x226a05fc2510222)) (q (w 0x6fc3a887ef1366 0x295405a848f07fa 0x74c4098dbd017e 0x6646ff40b5920a) (w 0x6f441a90151456 0x1ab4483866d016a 0x944557890511fe 0x2fe0d289b6816b)))) (q (q (q (w 0x39d47758e910641 0x1f3c05f411d84a2 0x319c36c40bf882e 0x2b8c4508d410776) (w 0xd6405f81111a5a 0xaf43018173023a 0x177c4d087871746 0x2fe1288aaf0d5a)) (q (w 0x61c1e181a303c1 0x6f417d83a8823b 0xdcc73a882b05fa 0x4ae1288aaf06b2) (w 0x372c18e81bf015d 0x5be12882c90586 0x216c3858a310255 0xb34172901d13d2))) (q (q (w 0xa408e89af02de 0x2d40c380bf0d7e 0x8400081d300da 0x1a6c3d18ece816b) (w 0xb444e087170d32 0x2ac43868301059e 0x1fbc04d889b1e32 0x2324398848f029e)) (q (w 0x23e447881bd1026 0x40546c940bf90fa 0x241c33680bf106a 0x23fc4678cb10d5a) (w 0x2d401088ed120a 0x4ae35689a0817f 0x20ec14b81bd1045 0x1ab449b88e315ea))))) (q (q (q (q (w 0x398c4cb412b8256 0x1bb43c181bd13d2 0x6744c8874b1052 0x250c48f88e9135e) (w 0x1c4c04f4173830e 0x59471d84d70fbe 0x21e447588330292 0x61c1b9836500d6)) (q (w 0x20cc06e90c8813f 0x23141fe887911d6 0x6820a4c18705f6 0xc144628bad0786) (w 0x61c04f814900d6 0x6f441b409f82e6 0x248441d8307102a 0x5cc04f890b11a2))) (q (q (w 0x2d405f81870256 0x451c43d409f8042 0x4c478894300ba 0x15a42bf8009001e) (w 0xb947f085cf1e7e 0x140a688c1098a 0x40e98021013e 0x23fc08e89a28043)) (q (w 0x403686ab121a 0x8448688fe813f 0x2fe01086aa816b 0x4ae46d809d11d5) (w 0x61c05f890d03bd 0x211205ac021016a 0x432446480dd037a 0x268c4cf83c322a2)))) (q (q (q (w 0x238c57a81870d56 0x246447f889d126e 0x8404f80b5121a 0x243403c8222813f) (w 0x372c01d82c3155e 0xee172825101de 0x31a449b8bef02c5 0x57448682d9098a)) (q (w 0x27c46080250d56 0x3092010c1d30042 0x25ac40d8d5506e6 0x282404882ca80f3) (w 0x8941668111051a 0x39d46ca8ce512b2 0x9444948f270a1e 0x13a40d681ba813f))) (q (q (w 0x151429f89b30fae 0x320c52387510ea6 0x27c40d807906e6 0x2eec4b6866d0786) (w 0x23d44af82510d5a 0x1b94274407992d6 0x13cc3eb87a90dbe 0x1d4c09088c508a6)) (q (w 0xf0c0e68a47012a 0x25b433686911d8a 0x1e446c83650d5a 0x25ac47a895f111e) (w 0x74c0d382f480f3 0x27c03c890c813f 0x4010890f12ca 0x1e608e80008043))))))) (q (q (q (q (q (q (w 0x180c64289c30d2d 0x19b43268647059a 0x32145c68696813f 0x1f7c3ed87591382) (w 0xf0c04f862b0d8a 0x84480409f8cda 0x2d403c89de816b 0x1f44ef40b58042)) (q (w 0x2d4480818711ca 0x259c01089a70042 0x74c09a40b58042 0xdaa05ac0b50042) (w 0x22dc52b870b0d2a 0x2d448d40bf8286 0x8438440b58042 0x59c0004021816a))) (q (q (w 0x37612881c2816b 0x47625885910b89 0x1b920a1c6b90041 0x4842a085e3085a) (w 0x2540c181810436 0x280c7628c25039a 0x4861e1866d00fa 0x20a4c50f0001)) (q (w 0x3d14460405d80ba 0x43b44d3415d83a6 0x163c15186e282cb 0x1bcc362811d1762) (w 0x1d643eb8791190a 0xf0c3e787c70f9a 0x4e424741678cda 0xdcc29a8ce51046)))) (q (q (q (w 0x59c34c869706b2 0x19b42ef87870c06 0x23fc4d086af1346 0x4844d141678002) (w 0x238c18283650d5e 0x26844ba88ff02ce 0x74c1a081430042 0x14f43b341218286)) (q (w 0x47608e8bb10a4e 0x4860a181211231 0x59e128895908ed 0x8201dc03b0001) (w 0x1362090c1210362 0x172c86b852509b6 0x5ce28685510272 0x5cc1368043036d))) (q (q (w 0x180c36b83c30cda 0x2abc5d189a31a82 0x9443578be50f0e 0x26744d088ff0002) (w 0x50c2ef81210042 0x840d881431232 0x167402686d68087 0x26740e9815d18d2)) (q (w 0x50c010804d8d5e 0x1b5a021c0430242 0x842cd8c69126e 0x820aec1430242) (w 0x5dc42241738d5e 0x268447f88e3118a 0x10c0a1817305f6 0x23fc76289a282e7))))) (q (q (q (q (w 0x6f44fc88c90d5e 0x484010817300d6 0x1f20b9c0430286 0x251c2be818182ea) (w 0x23c4357894311aa 0x5740b9841f083a 0x50c4ce80430042 0x50c48c80210362)) (q (w 0x840a18121009a 0x10e69680008043 0x23f2026c0212095 0x1c8429141218042) (w 0x238411e80d482bb 0x11ec1b28535091e 0x26643368001012a 0x5ce47e899b0786))) (q (q (w 0x25cc0b986b90f71 0x2662026c04d0042 0x1344c941838042 0x844c9404d8042) (w 0x210c0de8820830b 0x6860108b9a8333 0x6120ccc9330331 0x2241fe41858342)) (q (w 0x20820d0c62b0113 0x14b41a541a386e6 0x19b40d1807f012a 0x3d2404f41a38786) (w 0x26fc10d815e834b 0x1f5c36286c7090e 0xf0c3368c850ea6 0x40da0afc37106da)))) (q (q (q (w 0x17420d3c71303a6 0x196204fc09f0a5a 0xa8c60c821d043e 0x1f7c36286c7090e) (w 0x27c26281a70f7a 0xf0c33681d302be 0x8402681850242 0x27e0c1837106da)) (q (w 0x57e0a881ad0331 0x69456084c50e9d 0x2543a8857f1366 0x68c0af809f1906) (w 0x60c33681210786 0x614026802103a6 0x120a026c021132a 0x27e2e285c3089e))) (q (q (w 0x245a090c44f0dc5 0x1b12026c021009a 0x14420c1c5e70bca 0x2652026c04d0042) (w 0x6160fb81f10332 0x25ca0cfc19f1055 0x13401081ff030a 0x3daa010c021122e)) (q (w 0x18cc2e48877159e 0x38f415a8b8517ee 0x201c7e787b0809b 0x321c74b418592fa) (w 0x2e14178866105ca 0x1a120d1c609056a 0x68c38a83c50a92 0x1e1a0d1ce3d0c12)))))) (q (q (q (q (q (w 0x39ca0d2c6ad0bbe 0x154c2d041a786fa 0x337429241b79062 0x6ee89f86890b92) (w 0x15c20dfc55318fd 0x177c0d141c3870e 0x18e439741a38d5a 0x31c1cc838f1b42)) (q (w 0x182400f83971ed6 0x19ac0d08da08393 0x2f7c06383c306b2 0x68600f88eb1ed6) (w 0x78635382d308b5 0x143460990d70365 0x5427d85b88367 0x44429285cd16be))) (q (q (w 0x520f1c50d21ae 0x435c0f18c5916be 0x562a781b30a1a 0x9fc1d383bb0815) (w 0x24439b82c71462 0xb8c0658d151d0a 0x238c18281230002 0x1ae41bc899d11fe)) (q (w 0x175c69540cb891e 0x1b1208ec7a1023a 0x28c43eb83c9201e 0x76c5be870b1dee) (w 0x1e843db82668367 0xc140ed81b30e16 0x76e35c80028367 0x17a20f6c8ad0bd1)))) (q (q (q (w 0x1ae44ba89370d9e 0x6c406581db1306 0x25b4336896a8197 0x41943a641db8cb2) (w 0x206c4b6866d06d2 0x1ab409541f192d6 0xde447188d91ee6 0x1f944e9412b8b76)) (q (w 0x61c4ce86ad03e7 0x7de48080cb12ce 0x20aa0f8cb1f03e1 0x4543c18791093e) (w 0x7c40c388d7080e 0x3814203411586f2 0x45448487c31592 0x27208ac2e30b76))) (q (q (w 0x16ec6aa8c31030e 0x1bb43c890ba83e3 0x24243e18ac9080e 0xc356811503e2) (w 0xb8c065812b0b76 0x1f0a08ac00103ee 0x19b44e9856d1212 0x23fc35689070b0a)) (q (w 0x7dc08a890511ea 0x45606580010256 0x45608a890d0005 0x119a095c3350811) (w 0x7c621084270836 0x61c18280bf00cd 0xdc41d89a6817f 0xde45685cd0116))))) (q (q (q (q (w 0x22e0f185511191 0x211c0458dcf1351 0x123c35681f1006e 0x26741828187017e) (w 0xde447280cb12ce 0xde480811512ee 0x24244be8307107d 0x20ec000881d0d5a)) (q (w 0x2574086897512f6 0x454065837911b6 0x1dbc475410d806e 0x20cc46a84d514da) (w 0x14920f1c37900d6 0x38ec26687df07aa 0x123c35688eb14da 0x3dcc035883303c6))) (q (q (w 0x238c00f88e911b2 0x43401b80cb06f2 0x2d3c16f86fe83c7 0x25b433681b30122) (w 0x259400086ad05c6 0x2fc494888f12be 0xdc065812300ce 0x53c3fb406783c6)) (q (w 0x373c0d9883d0136 0x1ab44b6808b0cda 0x223c4af896b12ca 0x93a04dc3051252) (w 0xb8c48a86bf1542 0x268441d80010f12 0x123c04d8187022a 0xdc08681e300ce)))) (q (q (q (w 0x22c46b40bf8196 0x2fc00082e30d5a 0x19c247809b030e 0xdc065810d03c6) (w 0x1f0c80a8c1c80cf 0x135439888131212 0xde446788f50246 0x180c037409b8cda)) (q (w 0xa9431786490f5e 0x1b0c363847f0c56 0x2a3c3eb89c10aee 0x405462c870b0e1a) (w 0x123c04581ed0f86 0x1ab4483866d0136 0x23dc47f800105c6 0x21f448288f5119e))) (q (q (w 0xdc03388f111f2 0xde08a80cb06f2 0x1b8a033c90d12e9 0x294c659806f8a72) (w 0x133c23784a7108a 0x1f5c3ec8b710126 0x22dc3858a31151e 0x26e0c381d30246)) (q (w 0x1de03b89370bd1 0x23ec647809b091e 0x417186ab1346 0x1c44b288ff11c6) (w 0xdc3848067121a 0xde1bc80cb022a 0x267435681f312ed 0x10204dc967030e))))))))) (q (q (q (q (q (q (q (q (w 0x1060c384d50246 0x379c1658fdf08e9 0xeec13f824303aa 0x2c741d683490212) (w 0x28c439c82e105aa 0x22c385870d17da 0x104247854f002a 0x74c0c383050136)) (q (w 0xde4472898312ce 0x267400086ad0c22 0xe4a00ac901006e 0x40aa82e31f42) (w 0xdc00a809b8c12 0x19a05fc709002b 0x25947448a6101ae 0x2e425788ff1346))) (q (q (w 0x252c0d883950726 0x40aa82e306ba 0xdc00a80bf0daa 0x369a00ac1d306f2) (w 0xfbc08140378b1a 0x103416d82e105aa 0x3afc7fb810280cf 0x1c9a05fca5d166e)) (q (w 0x16412f83250536 0x3a1458e83ad229a 0x1cf43778a8f03ba 0x1dec3ba85e10e26) (w 0x14b42d48bfb1bc2 0xc14002814d0246 0x2fea02cc1870046 0xd643bc8ad50b7a)))) (q (q (q (w 0x140a68067080e 0x74c0c383790046 0x5341bc80230246 0x1841708967000a) (w 0x260c000890112ee 0x2d9c2654061802a 0x451c4d340cb8b9e 0x259c02c85cd0afe)) (q (w 0x8c002814d1306 0x35e00a806106f2 0x17342bf915d1869 0x1ab44b3818700b2) (w 0x48c4ce80d70d72 0x140a683790046 0x458a030c061002a 0x204c41a8ebf166e))) (q (q (w 0x240206bc1f503de 0x584425406180c2 0x3e847ac83e50c06 0x9fc73b8655018a) (w 0x28c458e83a702ee 0x3a1427a87370f9e 0x102c5a783590776 0xc1400082e300ce)) (q (w 0xde4011812303a6 0x18400a8005029a 0x10c405f80008207 0x74c08188f70826) (w 0x110442240bf802a 0xb1c32a83e50572 0x5dc13f8e770586 0x1cdc5188b1d074e))))) (q (q (q (q (w 0x10341dd83591d0a 0x4171840b169e 0xde40118123060a 0x18400a8005029a) (w 0x13143f74103817e 0x417180d71e7e 0x18405f810311e2 0xfc4ba4061802a)) (q (w 0x2fe0308708807f 0x18400a890d007d 0x230c262912481af 0x23ec206840b0f6a) (w 0x5400086ab05c6 0x243405f80d700c2 0xc4ba401580c2 0x18600a89948007))) (q (q (w 0x1ae40c3801512c5 0x1f246b740bf8006 0x1ce467e8359002a 0x9fc12183ad0e92) (w 0x76404882c70592 0xb8c18284070dda 0xc48680bf00c2 0x11ec24d86f8817f)) (q (w 0xde405f88e081af 0x195205fc001002a 0xb8c0648b4f1536 0x54001800103a6) (w 0x23f205fc0bf00c2 0x2fe05f8103802a 0x123c00a804112c5 0x61c17188d68083)))) (q (q (q (w 0x5404589630002 0x40c4708041017e 0x1ae400a86ad06f2 0x33b2020c90d00c2) (w 0x3242e6840d01b6 0x258c000805905c6 0x18435c86ad11fa 0xde40208015017e)) (q (w 0x264c00a8933121a 0xb8c4aa4015802a 0x166298806e8083 0x32cc24482a70241) (w 0x1f540da85c30b8a 0x1d1426987050f22 0x40b43e58da70e96 0x161447e8843217e))) (q (q (w 0x3154247406192c6 0x22e00a886880df 0x32417183930819 0x2a60548caa817f) (w 0x35643da8d5b0445 0xb8c563840d0816 0x22c0008a590192 0x159a081c6ad06f2)) (q (w 0x2fc20589990776 0x258c3dc800105c6 0x123c35688fd1336 0x26544b980bf8206) (w 0x5443641038d72 0x45629a818a821b 0x3d740d48a1703ad 0x348c05481e70222)))))) (q (q (q (q (q (w 0x259c3c98253015a 0x248c67740ad8002 0x5d475a85168243 0x1c7c0888243108e) (w 0x1e4c5fc8b4b1c4e 0x240418280010066 0x1ae4356886d0242 0x40ec4d44155802a)) (q (w 0x5960b285b70a6a 0x1f844b3898d19f1 0x123c09b81650f16 0x55635c86ad02aa) (w 0x197c544838d178d 0x44412181751642 0x2fe45a5871f0156 0xc1400080330f26))) (q (q (w 0x5443681211202 0x2ac87a828082cb 0x2b45fc8d050e3e 0x59424780010066) (w 0x541bc886d02aa 0x2b64bb81030d72 0x5561828f8f03b5 0x20b406b89091779)) (q (w 0x21c457683070002 0x215c43988611b5e 0x2c8459c4165802a 0x284c09989090a5a) (w 0x42b682e301ae 0x241c48285850cda 0xf2c575417791ea 0x356c0ba8ac9107a)))) (q (q (q (w 0x25b4674889103ca 0xeec40c418b92d6 0x2a540ba884d0816 0x234c51c81e51ab6) (w 0x8c41198ab28367 0x1cac08e41b5845e 0x5e44258b6f08e2 0x1f2c1d685770126)) (q (w 0x1bbc3be87d71382 0x1e543c5878d0f1e 0x2b2418281b30b86 0x5d407a85250a5a) (w 0x6d46ad813d03ca 0x10208ec3050316 0x2fe409980011c4e 0x5940908177023a))) (q (q (w 0x47635c80ad0d5a 0x32da090c2e31b11 0x17f41cf8909195a 0x1e543de81550baa) (w 0x102c1ac83bb09ea 0x4171840d169e 0x59408e848f026e 0x2b435686b906f2)) (q (w 0x356c247411d8206 0x389c40e88950e62 0x20fc00081211212 0x25f44bd866d060e) (w 0x47443188f712ba 0x1ae405686ad0136 0x4fa056c103002a 0x2b4001410389c6))))) (q (q (q (q (w 0x417188ca815b 0xb8c6ac840c823b 0x23cc205413386f2 0x4de1718133169e) (w 0x2b600180ad1219 0x6e209ec37911ca 0x7940f489151daa 0x150c53383d11022)) (q (w 0x35c1ac83bb091e 0x39a4206840b0b2a 0x26c171812111d2 0x5442a88e10002) (w 0xde446c8585003e 0x24341bc88db0d72 0x2b409e86ad11d6 0xde405688e306f2))) (q (q (w 0x1fd206bc93b015b 0x2abc1718a99169e 0x18d435c80bf1eee 0x106c21083790c52) (w 0x3c111892d083a 0x35c05680130012 0x243400140bf8006 0xda400d40bf817e)) (q (w 0x35e4a580008037 0x25b209ec0611335 0x6a047c82b011e 0x6e41589af0236) (w 0x4fe4d084b31045 0x5964829005135d 0x153c33f848b0b99 0x21143e5896482ef)))) (q (q (q (w 0x30343e841799346 0x1cc5c1418b83ce 0x4cc09b840d04f2 0x2894378413385c6) (w 0x37a09bc5e90dd6 0x21bc2ac85991a9a 0x4ce09980008367 0x89c83e41b98116)) (q (w 0x75e129800083ab 0x2055c0ab0001 0x92c00041d98582 0x77655b800083b7) (w 0x20f1c4650001 0x349400041ef9532 0x7d669e800083e7 0x20fbc6550001))) (q (q (w 0x38bc00041fb9abe 0x80669d800083fb 0x2102c6810001 0x91c000420998b6) (w 0x85e78180008417 0x210dcdb10001 0x1bfc000421d89e2 0x89e38c80008447)) (q (w 0x2115c3930001 0x1dfc000422d912e 0x8fe6f48000846f 0x2122cc3f0001) (w 0xc2c0004247a1ea 0x92e6c680008493 0x2127c81f0001 0xb4000425184b2))))))) (q (q (q (q (q (q (w 0x94e5e28000805b 0x2077c0ef0001 0x45b400042599776 0x976854800084b7) (w 0x207dc0fb0001 0x221400041c5838a 0x31e063800084bf 0x2032c0650001)) (q (w 0x1704000426387e6 0x9a615e800084cf 0x2136c2930001 0x296400042719b76) (w 0x9de2cf800084e7 0x213cc5b50001 0x2334000427b886e 0xa3658d80008517))) (q (q (w 0x2147c3d90001 0x2dc0004291972a 0xa4e4ec8000816f 0x214ac4ff0001) (w 0x199c000429b90ee 0x5b60b68000853b 0x2150c3610001 0x29c000417182e2)) (q (w 0xa8e4508000814f 0x2014c0290001 0x169c00040c98192 0x33e0678000854b) (w 0x2020c0410001 0x37400041a5834a 0x70e0e1800081bb 0x20b7c16f0001)))) (q (q (q (w 0x384400040a98152 0x59e0b38000854f 0x211ec23d0001 0x68400041c98392) (w 0x19e03380008343 0x2090c1210001 0x3c2304001927a 0x140a642a98012)) (q (w 0x9ac1f08226829b 0x117c02289710352 0x32420782510152 0x1ae4097837904e6) (w 0xc04580bf12e6 0x6bc2c98aea8117 0xffc41688730fbe 0x202c1dd80b7038a))) (q (q (w 0x4bc01384c1008a 0xf940d54045860a 0x21c41ca8ddb065a 0x218c0338359008a) (w 0x243405f801510ae 0x2d3c12387f4808b 0x24c4260845f0152 0x3bf4068887e80cf)) (q (w 0x23dc21580d303e6 0xffc3e7869a8153 0x349c1ac83bb1b6e 0x4840da840d0816) (w 0x1400089771d56 0x25f4336892d0152 0x4bc4bd890d0d5a 0x2fc045804500ce))))) (q (q (q (q (w 0x7cc1438792816f 0x20fc40e80d11dfa 0x2dc4ae83070e62 0x25ec356897d0cda) (w 0x2a4486814d025e 0x2fc022808b00ce 0x25dc033812e8153 0x2fc02280a901ae)) (q (w 0x5443540458116 0x40fc08f82268117 0xa054c9271702 0x39640034003808a) (w 0x17547c785d8800f 0x8c46a80ac808b 0x22fa001c3790006 0xe5464840ad9816))) (q (q (w 0x12d401c8454816f 0x255c37180590c0a 0x133c238846f1832 0x328465980930aee) (w 0x1ffc18182ff02fe 0x25944d18179108a 0xe64c0889d1342 0x8b45628ed50461)) (q (w 0x48408e8eab1186 0x10202cc003113e 0x1982049c11d153e 0x2fe3048a610dee) (w 0xf8c1e5817f1e59 0xa943c9884717f2 0x26a418280330092 0xa040f340c992ce)))) (q (q (q (w 0x34e81f8379041e 0xeec0e3812b0991 0x15fc2ba86c702ea 0x34c5b080cb011a) (w 0x1f54423903f01a2 0x1eec3f080370f06 0x32433e8ee309aa 0x26a44c6896700ce)) (q (w 0x265400183790d72 0x24041829011021a 0x2ac02f40c9933a 0x5dc054818b1006) (w 0x1c2400186b900ce 0x26740018995016e 0x19e08687090192 0x37c3e780630b99))) (q (q (w 0xd641dd84bf07fe 0x3aac206840b1e7e 0x5442b80670006 0x5443886ad15da) (w 0x18e00a808b1cf6 0x22e031813300cd 0x96450c86350881 0x6f448a87b50446)) (q (w 0x3aac5a7840b081a 0x111c0f740a98006 0x2a4020839f03da 0x10345a78f3f097e) (w 0xc1bc8eab0242 0x19c04586ad0153 0x164020408b80c6 0x47414582352246)))))) (q (q (q (q (q (w 0x19c04589931d56 0x22e486804180c6 0x1aac7f780590125 0x18c020808b1326) (w 0x20c42ac404180ce 0x31a47f780bf00b3 0x1040dc86d501ae 0x902020c00300ce)) (q (w 0x7c475581ef207e 0x251c49483071072 0x106c356890d0d72 0x326c3c940639286) (w 0x23c4499893700c6 0x2420d800f0026 0x2384007c0410842 0x3c472401386f2))) (q (q (w 0x1dbc054404186f2 0x2354486801f0082 0x4c001801510aa 0x3c471800f06f2) (w 0x26c472400386f2 0xde400780130006 0x2542b3814c8007 0x21cc1e188611b5e)) (q (w 0xc0108868801f 0x5600189168027 0x2732020c27b11dd 0x102031c53500f6) (w 0x13c0f986fb1dfa 0x382033c2110ad6 0x16442a08899003a 0x3b1467e805b13ae)))) (q (q (q (w 0xc140b9807d00fe 0x1f843a28a4506ca 0x1d4c3eb81830ea2 0x1ff203dc3c30d22) (w 0x2432045c4b7007a 0x5447e8b9b00f6 0x205a03dc9730d5a 0x19e03382a90382)) (q (w 0xcfc00a809384e6 0x1ec4ca80130006 0x26e77e8c9480f7 0x24b40f9804f112a) (w 0x266403d89728153 0x1734017802480f7 0x90c84b402fa1aa 0xa840948882816f))) (q (q (w 0xa7c39340bf83e6 0x6f4791867c8193 0x1e8a065c90b026e 0x38c30380ff0dea) (w 0x55c13086770cf2 0x1a74289843d068a 0x12cc08d88bf168a 0xcfc33e88212062)) (q (w 0x34c499813681a7 0x29143b989c10dfa 0x266c34887510eaa 0x34e1b281ad02be) (w 0x258c816858d00a9 0x210c02788670ffa 0x3f413080c880ab 0x16c1d38089039a))))) (q (q (q (q (w 0xd94182866d19fa 0x60c3a88745148a 0x243472287530fae 0x1d1442180551042) (w 0x1d4c3eb87030ea2 0x34c4cd89331c8a 0x5447e80d3154e 0x1ec00986ad132a)) (q (w 0x326001891a80ab 0x34e7a286cd01b5 0x13c0cc82070ff9 0x34c42140d782a2) (w 0x208410682030ffa 0x1544ca801501ae 0x2664499807b0026 0x179c2f0865880ab))) (q (q (w 0x24ac60287be80f7 0x34e01785630a0a 0x34c01785630931 0x1fbc51d840e805f) (w 0xe0c060821303e6 0x30600188f711da 0x403a069c3630d91 0x2ca206bc6e30e8a)) (q (w 0x29206dc8b71466 0x19f44098ff90236 0x62052c8f7067e 0x20ac3bd83630236) (w 0x61c4594019811e 0x23f44b9886912c6 0x23e00181270d72 0x37e1b1811b1d89)))) (q (q (q (w 0x38e0f98efd0ed1 0x37c072808b0cf9 0x184071882106c6 0x25cc48b89631336) (w 0x1ae435688fd060a 0xcfc04782730006 0x25cc049891680c3 0xcfc001808f00c2)) (q (w 0xa62030c90d132a 0x19143a88a450e8a 0x13f41ac86a107fa 0x239c31e84b905a6) (w 0x153c0df875f09ce 0x662045c6ad1206 0x1ae44b184d5006e 0xf0c045867d01be))) (q (q (w 0x23f418286ad1336 0x265402a833f002a 0x21ba045c90d00c2 0x135401b88431266) (w 0x23f44cd8963060a 0x22c35c814d0d5a 0x243402a899500c2 0x1540a1886c80ab)) (q (w 0x34405f40618006 0x3446ad81d48117 0x5fc462408f8092 0x23e0f8808e8127) (w 0x211c4b3819b134d 0x1ae43568901011e 0x7e2047c05500c2 0x39b205fc0d103e6)))))))) (q (q (q (q (q (w 0x209442480e39bd6 0xcfc4d38967017e 0x279c049884681fb 0x43e407e89a712ce) (w 0x184480891b0d72 0xcfc047867d0006 0xe9c4ff83fa811f 0x425c79d827f059a)) (q (w 0x21c4576800e8127 0x3f60408976801f 0x15404780610006 0x20c08889c881ff) (w 0x16b45b3852d2026 0x1cc4412410da1aa 0x1ae44b3810d131a 0x6a2086c9a7017e))) (q (q (w 0x27242078d0501da 0x211a08ec00520ea 0x1ab44c689a91836 0x43435c896709aa) (w 0x240448d89a706ca 0x14001806101fe 0x3a030c08f029a 0x21c458686ad0d72)) (q (w 0x21ca007c859067e 0x35a047c07f0d5a 0x1d442798545090e 0xf0c03f8089012a) (w 0x1ab44398aed0d22 0xc1443881bd1016 0xfb41148eca81af 0x3fe1b787250e52)))) (q (q (q (w 0x29143a289ef003a 0x23143a8817d02f6 0x20b41e0882f050a 0xc14427887101ae) (w 0x1314137856881af 0x43c2086c0050fc6 0x35c08681bd0c3a 0x2c3442b8859001e)) (q (w 0x1540a1833f10e2 0x28ea007c0610006 0x3c6a06bca1303e6 0xf43f780d71f7a) (w 0xcfc658890511ee 0x103c4dc40d78006 0x273c2c288f50326 0x35c33e90472112))) (q (q (w 0xcfc658890511ee 0x25fc41a40d78006 0x241c33680d705f6 0x24144768cb10d5a) (w 0x35e001833f11ee 0x19b484485851b99 0x1ab413889210cfa 0x22c4fc410d867e)) (q (w 0x22e48f833f021a 0x9c449081150cf9 0x244404588370d5a 0x35c001833f123e) (w 0x60451c408b801e 0x34450980491ab6 0xb4439e80568093 0x189443a8795059e))))) (q (q (q (q (w 0x3f24403898f1156 0x15c33889ce80af 0x15e1b28fc91c12 0x1a443ab87910c49) (w 0x12418286b900ae 0x16c07089d680af 0x4643a287e1090e 0x1d4404480950a8a)) (q (w 0xf0c03e807f1d8a 0x25bc4be86910cda 0x12402b881d1126 0x1261b28305007a) (w 0x3440f98efd1471 0x14d403f801b00af 0x11a403f401b86ca 0x19f400d897d0d22))) (q (q (w 0xc1419f86ad0092 0x36407f401b86ca 0x3a1402d8219003a 0x1d44522874519fa) (w 0xbec00ece45118a 0xc1b2801b0d5a 0x22c00780d7060a 0x1d140ac819c8037)) (q (w 0x320c76287510222 0x1e62024c9af067e 0x3440f9915f14ea 0x12635680491602) (w 0xa642e286cd1ad9 0x1d5c52287450f22 0x43a02dcc830ea2 0x12dc51b85c513b6)))) (q (q (w 0x16c580804f100a 0xf0435689af1f96 0x262c4bd80491096 0xc06b808b0036) (w 0x244200dc00f00c2 0x286c2ff40498102 0x3e8c36681c1081e 0x34402480670152)) (w 0x325402782568093 0xc00d804900b7 0x6e007806100aa 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,14698143883),(1,1581242),(2,1761313),(3,8523359631341660733606),(6,98967590600843),(7,74962071659622245216444471),(8,98967590600851),(9,136354878406814),(10,15436562496),(11,4868318102952822983531370966679583),(12,41875103808889698946974033923531006002),(13,74962071794734633963118647),(14,2454456307898146202530581471182880),(15,14564114486),(16,136352328269855),(17,12214255649),(18,864778000343646241),(19,6509830169),(20,15772082311),(21,623989487689375270816709279792),(22,8523413693229624975475),(23,9335174021312192692257),(25,16107430035),(26,30908242676918713102727459530913218592),(27,4612095891077415190557),(28,315064315452293750643310997000612718344440428366356535),(29,74962293187184317621739634),(30,118208171581585),(31,15705309217),(32,554655777586367549588611579937),(33,837770146072289395),(34,916146661986501892092209881143),(35,10671538311),(38,343046002966317392799873628664602429620339),(39,1085474173495746705),(40,309515236545769524621889232925),(41,75264524655616365983866994),(42,129208052826167),(43,1134994527809118332),(44,623997044324473767965692018803),(45,72846045646930321152901153),(46,72846303991414397428965491),(47,131956495958150),(48,9150666053675605975095),(49,7140004938915411448747889822990368),(50,571996610391470020608471343159),(53,123707273224246),(54,15503646784),(55,7969939298029527048278),(56,16643981426),(57,1941675),(58,132502560841867),(59,8892384609550498193522),(60,571983611118188938019704406047),(61,203417369485362),(62,309521584070432314625576140826),(63,309521584070535900715809177632),(65,284753715345052498620337020950),(68,37783211994006760236449824),(71,39049277296515530101771986563810721822),(73,50175660682091009350762546),(75,309514329630174497402702463008),(76,5050916748228279694518374927654944),(77,67706930164300001508982817),(78,4612122917621169643546),(79,7708187196958503626809042023383072),(80,1441249191900151840),(81,240186967199421528212232200214),(82,41875225666782609493293474889108742176),(83,132502292406407),(85,10671480971),(86,767592644287603506904402681881),(88,7084252369418885275673),(89,2535585955985303265378411156332566),(90,127005875159182),(91,11409670183),(92,9187564043225575850098),(93,12214747190),(94,1053962170041901149),(95,131952066928793),(96,1008908581783158817),(97,9335047882586253582369),(98,139104395567159),(99,1121528813870317745),(100,16107651136),(101,72846082531405771624153111),(102,1396207697464320022),(103,9187564043223227007146),(104,10671595659),(105,19647073935783407774810137),(106,1035928528602734689),(109,2535526531840143661293822783258655),(110,69822329095785858087387251),(111,309519769648685224554079191065),(113,2454456315757160154205651422355478),(114,309514329630138468605683499040),(117,76170813119843491595878487),(119,1085494516138827890),(120,127005875372202),(123,616566985868020713807355715698),(124,64987511238522682488291475),(125,7932852140254388469906),(126,72544220187047066082730017),(128,132502762373262),(129,986407080079597715),(132,1121523312889266344),(133,66498779238556251163148428),(135,777461104978174314382530895921),(137,940939013525403965817992208413),(138,309521584070576445207083221021),(142,539798078894368881055778742305),(146,11806208973589176360985),(147,1035951072483721249),(150,27808651527870649867673622),(151,9664471073),(154,131954281529377),(155,1085491219684409501),(158,5111736738431612282178641194270752),(159,103372308216037235902431287),(163,1400655221998616608),(164,837770146273615987),(165,118208171548817),(166,704545),(167,1013428126678753425),(169,8265006138415519318049),(170,7505115550092362003010017387044919),(173,1085497268072366281),(174,1328616871293452360),(176,7626810007714493832351594782195768),(177,116561924391106),(178,63145348291008883589319002928257589277),(179,571986937915114554884334076019),(182,1121523313090486425),(183,596758131850675669518641053811),(184,101716906524814),(185,5111781307899803830054944424599584),(194,623989487689348242624156991519),(196,14942272559708702466054),(200,571983612040409045366091284506),(204,1085493969133207576),(206,6369300612286909530330409959120922),(207,9298244504365405536280),(208,5111783787106088913445938946031648),(209,9335174030110902853747),(210,1139538264577204339),(211,1121514516997644435),(216,1794162),(217,76171514199761563638022174),(219,623997044324473765767675396211),(221,41875732783973081597015271591294189683),(222,1085491218274820249),(223,9298280541962410467443),(224,132502560956561),(225,1121498574078943347),(228,76473745654668519332560950),(231,37783175050993862403883095),(235,15503515783),(236,11476983951),(237,15503532199),(238,132506722082989),(239,623992510225402294126451613722),(240,75264524637600870110429368),(241,8523269559349046206610),(245,14429937823),(247,132506654916777),(249,10671562887),(250,8892204436974610931858),(251,98967859069096),(253,87420973473808),(254,7158165463546727645322),(256,873797844183695503),(258,869298644482130088),(260,70730683807090447654051955),(261,132503433461929),(266,15939103901042480971832),(267,129204428611723),(269,136904701657257),(270,7932924208294927843466),(272,873790146729820294),(274,873796743799586950),(277,1121502422503915692),(278,132502762283147),(279,873791246241448070),(280,873793445264703622),(281,873797843311214726),(283,851283145722757277),(284,8892339564757191819441),(286,968376186748067955),(287,132506654687401),(290,127558852821161),(292,8892172917275649982630),(293,711649015205322782),(294,8892371075658583056529),(295,132503232209073),(297,132502292406414),(298,8523233532200489115763),(299,1008911880117485601),(300,132506923147430),(301,100616522113121),(302,873801143523885190),(303,2880342351894699334834249099640858),(305,1121528813870227601),(306,3874140543242767532066),(307,128654941495468),(308,72846525442441667669344422),(310,76171514199766513923932331),(311,132506654941329),(312,76170259600451877038645280),(314,1040455771018895529),(315,8892371074009248555143),(316,127005002817671),(317,8265006123571307733025),(318,41377110001513574599895724425747832977),(321,12550774955),(324,1121499123901980838),(326,1053944578527420558),(327,132506856202427),(328,1053944579198648486),(329,1040432129908039794),(330,623994626214435982846222237835),(331,4746623647146921537925900705128480),(332,777520042916010807289908232247),(333,623997044324473767417009537139),(334,1121528813870047413),(337,127005875413142),(339,792724804486750352),(340,1597611),(342,547234787217611050929297162374),(346,1121528813870252205),(351,8523359635189951357043),(363,5132066196709777698117437411999896),(374,58035080944080241179099169),(381,1135012671697158205),(387,37783396492986988307603485),(388,8080642278820653785222),(393,299607786041985620508739362830),(396,819754100241612915),(397,9150593972439249518625),(401,76171514199764864320847987),(404,9150287701274698194977),(425,1121496924475826326),(426,8597025012095827361942),(444,1581239),(447,557139214373805751035806064792),(462,1116998273120780440),(464,27506087995559712257204246),(465,7708108006276379231926934898696224),(482,1044962122311319761),(495,136904768463029),(497,129203757637771),(500,11806749441829015871520),(502,11438305414780385902632),(503,1008905832937685025),(511,130872713745144500380434487),(519,10671571089),(522,1859771),(524,824246153520488512),(547,117661167575174),(548,126457260597382),(559,10671497359),(571,7158165463545855164550),(578,2535529008929148051665152995754010),(583,14362820694),(606,127558852821175),(609,15975677573690355572768),(620,1085491219483205826),(627,9187514500331140153544),(635,1693488165703065656),(642,1121520016837673154),(648,1884274),(684,1121528813467697346),(686,1121515617918664857),(688,1769969634775760968),(690,1121523314298642585),(720,76171514199764863985320051),(727,1117021365481447511),(740,1121515618656944322),(747,2900067),(748,129208120270962),(749,70730536237639808068935794),(750,15436898419),(751,15705333875),(756,1085491220020125890),(757,1085491220020101314),(758,75264524660127665011499202),(759,1139532215182966941),(761,1013428127752511641),(767,7158106903557298151558),(771,197919140020264),(773,1135043461982560371),(775,98968060395688),(777,127558852591799),(779,13873000950870357991480),(780,15503646887),(782,8892344040315849678878),(785,1715924790516776992),(792,16980033590),(797,9187564032779745771693),(805,48060594305462168882036760),(807,284754017687187867269845041178),(816,9187564043223227007144),(817,1121514517198987417),(820,842273747646120104),(823,13872496542212319518776),(829,127008761233591),(830,14362787926),(838,1121520016233611421),(839,1135041810500321395),(840,96718677800160054364004384),(852,98967590625448),(853,2072690),(859,1532018),(863,1135035763589070963),(870,16174686353),(871,8892371098751817441474),(874,139104932995265),(881,490938543972614188),(884,66497856869814173953056908),(887,3547451),(888,1013431425616593053),(889,14020088512500852293692),(892,36574286124867380446691360),(900,1966194),(904,9187577559523358728417),(920,36574286205931623916429337),(926,3547447),(930,3383611),(940,3547457),(951,1139543211977146562),(952,9187564045425672847533),(953,3383639),(956,3514711),(958,3383643),(961,3514715),(968,3514721),(969,131951194357894),(971,702641815480746012),(972,1116972981198831736),(974,16174686381),(985,1139534413803233425),(987,3416435),(988,1135033564565086301),(992,950359589014364275),(997,11585118278274758623261),(1003,3416445),(1008,3383667),(1010,1135039062123225181),(1018,98967590600871),(1025,10671480967),(1028,8892375600152152965314),(1030,684627416971264024),(1031,1121520015293784209),(1047,11806208973589243494429),(1048,623997044324473765766668763251),(1064,846825948315481241548315213846),(1065,1085466478122352670),(1069,19647110820264355939172366),(1071,1121530462734835865),(1075,1085491219952844953),(1079,1121528813467484317),(1082,623959260079304414858322509841),(1089,864771402066083904),(1091,1950094376806252576),(1093,1139543211977138370),(1094,596758433233301089616807788576),(1098,1008886590141939808),(1105,436896996973076505),(1117,931005870987166365753912754266),(1120,8892195421527541555231),(1124,1013393482733314071),(1129,9298127374490807648380),(1143,873778601589293190),(1158,1925234),(1161,27505276271257128777539606),(1166,74960558977053760920043654),(1170,8043645209524696244251),(1173,864778000075456545),(1175,114852565094406982325723196),(1180,614090803557945502307043065990),(1183,16644530296),(1184,127008761372807),(1186,127005942538418),(1190,1035951073960067161),(1224,37783174906860529969782809),(1234,1008911879848075288),(1240,55915217504139753480732694),(1248,3449209),(1254,12987052816778589241376),(1255,36574286124865180886564896),(1257,3579082731495297900570),(1262,1059731987518848873676346228762),(1269,1008911880251637793),(1270,69521204589664903401562266),(1271,11437526296992653131814),(1276,1116998272919207993),(1277,116010826260627),(1283,1121523864993988761),(1285,11806713413031996907552),(1288,118208171548814),(1293,127005405356167),(1301,309521584070549411513952895005),(1304,3416379),(1309,6862904954082770862138),(1314,3383607),(1318,2810167),(1322,309521584070549423609117614102),(1334,37783396492986989851140125),(1339,102815008759955),(1344,14430003350),(1349,309520072913274905323253260317),(1350,11812552846),(1365,864793938631483456),(1366,1135035759427330109),(1368,19647110820264355939139598),(1373,972895731307700371),(1378,1085489020795371696),(1380,1135030266030686301),(1385,309520072027714081350872203293),(1389,37783396497499936803749944),(1398,9298275992726473170974),(1408,1116976274834137143),(1415,1116999922856960055),(1420,12765561280206010277919),(1422,11585073225236054728730),(1427,1693481561116835896),(1428,94905288935630121780789279),(1438,1116998273120706712),(1440,1121523315305160857),(1443,27808651527885493341773846),(1453,9298280537014675341427),(1455,15101264077),(1456,1117016417008984216),(1467,127007620407462),(1470,16926990841650492131688462),(1474,1121528813870252208),(1477,132502963167313),(1495,1085494518957400233),(1502,9150296712870456139806),(1504,5050916748228279694518374927663136),(1515,9187564043226247241842),(1517,1044962122311319752),(1519,1121530463808970968),(1520,11812520075),(1531,1121528814205984976),(1534,4543789635498434097596882393235481),(1543,76171514199766513923891408),(1552,1135044009322422387),(1554,309521584070535900715876286496),(1557,15571148995),(1564,6863013045421294633075),(1565,9298280537015010918515),(1572,113643639274792352479641625),(1578,972895731106177177),(1583,1085494518957662409),(1585,101167351980179),(1588,9298244509318174744777),(1597,7785363769252576936051),(1598,69521278376613707965841523),(1599,9298280541962477576307),(1601,11806479192865622130720),(1606,76171514199764863649734771),(1607,1135035759427559515),(1608,1121520015294005401),(1610,1008911880117420065),(1614,9298280537012527595635),(1615,100615985504398),(1616,12765561280206010277917),(1623,309514329630138468605683433504),(1642,4612203985716957085783),(1648,1035946125889290374),(1649,1035948325248360595),(1659,968382784086392978),(1661,66497856833785376934101137),(1662,11437499272096421175334),(1663,1040455773099180175),(1665,9187564043223428407410),(1668,1121528813870399654),(1688,864790096045736000),(1691,9298244509318241452204),(1696,1040455773099180166),(1699,100616455315603),(1705,123159598211216),(1709,118208171581587),(1715,16174686377),(1721,56826413423925238221193367),(1723,15827824379233628250182),(1729,1008911880251703329),(1735,1044962120163614886),(1737,309521584070553915114050027549),(1739,9335174027362191507637),(1744,1121528814205984944),(1749,37783396492986988307562525),(1760,8080547694432385982598),(1766,129205501902912),(1771,132506252288153),(1774,129203220398110),(1778,9298280541963685331113),(1791,37783211921949165929889821),(1799,1414224295265525810),(1801,100615985537171),(1809,9150666051479267647654),(1814,100615985512601),(1817,284752808613717738307371589657),(1819,8117414168678488023180),(1822,136905372786883),(1826,11806461178467179749408),(1834,74961333740315296645193758),(1836,124806650757288),(1844,9150404784419448447030),(1853,10604134430),(1858,11437499272096421175318),(1862,128654941454504),(1866,132504104698040),(1873,1008927826593251472),(1877,16174817457),(1878,1117021360649674841),(1885,11843201539279130247199),(1890,309519768837001462063827255318),(1904,6973711533059362496566),(1910,120407194837142),(1916,15772115115),(1922,43221496398194943306489878),(1923,87421711687819),(1925,1121530463808970936),(1927,76171514199766513923522731),(1937,7084369463005371957271),(1947,15385102504420222361626),(1949,11812520078),(1950,873795096142897298),(1951,1085491219214647472),(1954,132506252443793),(1958,11812552870),(1960,14020088509750865256508),(1964,1121528813870096557),(1966,131956428898385),(1967,12282306727),(1973,1121528813870317752),(1974,8043744286519219970071),(1985,6973711525362110013470),(1997,1008911880251736097),(1999,9335174030110903509197),(2001,1008911879848984609),(2007,12987070831177367224352),(2015,106394622395774242019573792),(2023,9298140900131283918875),(2031,86871284777103),(2034,284753715345052498618726211606),(2037,74961665925842512922214550),(2038,9298244509318174343337),(2047,100615985438855),(2048,120408805466259),(2052,87421711728779),(2058,8043618171438351753274),(2069,1053959970750406745),(2073,9150666051479267631272),(2074,127005942538416),(2076,1884347),(2082,8043428983966091452445),(2086,1121528813870080169),(2091,9150449851754554531870),(2098,13909362977973501091862),(2103,203417369329699),(2105,12550758539),(2106,702645114417717281),(2109,1080947483116838945),(2123,11409866894),(2124,127005875323022),(2126,96723215973969593341706272),(2129,6862891440529069260833),(2134,3579082731497109848095),(2154,139103322177693),(2157,9187564043226314358984),(2163,16711999683),(2165,12618009843414642122777),(2168,864778000343892001),(2183,9150296712868308394014),(2195,127005875388566),(2196,859185701154617269142688104474),(2201,8043645190834743615543),(2207,1121528813870227632),(2212,916113412467674390415538610231),(2216,309512515282083774287235506198),(2221,1558361475721683025),(2223,9150301219222755262584),(2242,10671570967)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2577049 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x19f4336873111e9 0x4dc48388130d72 0x18419f86ad037a 0x4052024c9050036) (w 0x1ab44838d930d72 0x24144768049106a 0x295448740678006 0x247c0658921102a)) (q (w 0x46c071408193f2 0x4612045c19f12da 0x22c03e8ec502ea 0x26bc06f882880fb) (w 0x1ae433e808100fa 0x1ab40de813713f2 0x4194624407d867e 0x219c4fc88151e46))) (q (q (w 0x9c4183867d121e 0x25619f88371242 0xbec04a83650039 0x19c03e83050d5a) (w 0xc030800f0036 0x1f5c35c8164803b 0x1d443a987450efa 0x212c35683c107fa)) (q (w 0x19c00e891f00fa 0xc030800f0036 0x13542f9867c812b 0x219c4b58037099a) (w 0x1ab44d780951602 0x1f400e891f1096 0xc19f8067060a 0x7600d800f00c2)))) (q (q (q (w 0x20d402782070fdd 0xc47680492146 0x12600e800f00c2 0x1ab40de86b90101) (w 0x24841838dcc80cf 0xcfc48f8067106e 0x11c3254067829a 0x344088811b03ca)) (q (w 0x19b48a488ba80fb 0x20619f89f90116 0x25ac3cf843f0311 0x2040ce821f0bae) (w 0x1edc3e2885102aa 0x1cdc52287791462 0x1ae403e8e850e76 0x20619f81bd13f2))) (q (q (w 0x22e4268207100d 0xfea04ad0451079 0x2a63ac83ff059a 0x3d14137859702c5) (w 0x1483a811d16c2 0x452405487bc8197 0xca4045809506ca 0xbec0658867009e)) (q (w 0x12435680670102 0x6c00e8005029a 0xc02a833f001e 0x180c56d400f80c2) (w 0x18ac615866d0786 0x250c3568629128e 0xaa4587890b11e2 0x1540078421083a))))) (q (q (q (q (w 0xd1a007c90d0006 0x308411c401b949a 0x396200ecbf71b42 0x2d047b58bdf066e) (w 0x48c05188130a5a 0x23dc42b81531146 0x3c02a800311da 0x18606081528093)) (q (w 0x42b200cc01912f9 0x259c4bb886d0fca 0x211a033c6ad1202 0x20606f8825017e) (w 0x90c3a88a450685 0x20941b1809307fa 0x43a045c14b08be 0x32bc3ca86ef130a))) (q (q (w 0x22c7ae85c501ca 0x25dc4d487e50786 0x22e182827112ce 0x13544d480370101) (w 0x22c33e891b12ce 0xc4808067060a 0x21b2033c6ad067e 0x3f4064897703fe)) (q (w 0x1ae402a800300ce 0x2f7c28581ca8103 0x38f40db85c902c6 0x155c01a408b837e) (w 0x44fc5ad82cd0a5a 0xeec304808b0866 0xc2c28bc105f6 0x19f40248322806b)))) (q (q (q (w 0x215c4e98175006a 0x2040078055067e 0x23dc2c2800311da 0x1ae447a86ad120e) (w 0x250431382788093 0x2f0417d80351476 0x23b448388f70b0a 0x14b414d40358006)) (q (w 0x19f40528cd5009e 0x241c47a8049006a 0x1ae4356833f11ee 0x15400780811c7a) (w 0x243c492809c806b 0xc42c89111242 0xa6c13e8b5a8093 0x98c0c2408b8c12))) (q (q (w 0x20ac045852d0aba 0x3f3c4e980d31592 0x38f4439897d12da 0xd418280550102) (w 0x3c35686b90092 0x19f47b680a28127 0x206c045852d0aae 0x223c0288991107a)) (q (w 0xcfc4af886112ba 0x161404c4051860a 0x1d441f48a06812b 0x36c3a2881d0cfa) (w 0x2544318b291322 0xcfc024809300a2 0x20430486b90d5a 0xd4182800f00aa)))))) (q (q (q (q (q (w 0x14b40638da08093 0x19f41918cd50c3e 0x24444908271121e 0x85c4694051867e) (w 0x31c646829b0a4a 0xb3443a88068127 0x20ac89f826306c6 0x24c29685570b92)) (q (w 0x221a049c97d1c7a 0x36843de82fb059a 0x6430f804500ae 0x25b4049867d0646) (w 0x14401a8305067e 0x1ab435c80810092 0x660018055001e 0x171c89980a90f29))) (q (q (w 0xa6c257852d0aae 0x38da02bc03d009a 0x33c24a809387be 0x189c40d8bf7003a) (w 0x19f419180df0c3e 0x2542bf8ac900ae 0xf0c304833f0132 0x52c2ab829a80af)) (q (w 0xf7c24a86e8813b 0x33c02685c90402 0x9fc36680c7212e 0xa64121883f02ea) (w 0xd0c0898b1d074e 0x1f7c3a88a450e8a 0xd8c05483fd0f0a 0x38f40db809d103a)))) (q (q (q (w 0x1361e183050c12 0x1146d084c30f79 0x13433e83230c3e 0x14400c805712ba) (w 0xcfc00180350092 0x20435c86ad00aa 0x15740454019801e 0x27ac6c18f9b04c6)) (q (w 0x24c64a40359c7a 0x308475184951f46 0x2fdc00e81c1019e 0xc8c01a861f0c4e) (w 0x1ab40018019000a 0x3c02a80810c12 0x2d041c786608033 0x7671e855d1ed6))) (q (q (w 0x742ab843316b5 0x1ae403340358c12 0x1143ce8770808b 0x11600c8055001e) (w 0x3c2a024c00300c1 0x7443478b5b02d2 0x20c47d18c951aa6 0x3d6461082eb0566)) (q (w 0x38f430482b50ee2 0x6411d80450102 0x1ab402a800f0006 0x21b41e180168033) (w 0x32435689011352 0x439c02a40178d72 0x153c33e4045801e 0x308426580df16be))))) (q (q (q (q (w 0x2fc346880f104a 0xe8a026c9a9067e 0x1d443ea867d0a9e 0x1f2c01b874509aa) (w 0x26a402688470b1a 0x2404182833f12ce 0x5c06480450d72 0x5e00780190d5a)) (q (w 0x3684084861f0435 0x3dac19b80c70ee2 0x38f400c85ed0e22 0x15400780170c12) (w 0x1160018134802f 0x203c83d404d802e 0x2402f4051817e 0xdc42380d100a2))) (q (q (w 0x1ae44b389a909aa 0x1344808305029a 0x3c3568019002e 0x30ec2ac40098192) (w 0x2471e86090bda 0x15400786ad0032 0x155c0814009921a 0x208c0928844801f)) (q (w 0xc0108aec802f 0x9ec04d8fa28033 0x244ce403788be 0x444066828c809b) (w 0x156004899280a3 0xdc0f4805103cd 0x1a72028c0090006 0x40ac411813f015a)))) (q (q (q (w 0x211202bc33f0cfa 0x211a02fc7ff040e 0x2462030c8250406 0x23fa033c0030012) (w 0x8443540818012 0x3a32045c0090006 0x3445088201045e 0x2a0435782971ab6)) (q (w 0x314001894100ca 0xd9400485df009a 0x8545c589cc8127 0x33f439d873d0f22) (w 0x13406282910486 0x19c1b280810012 0x12040ae83ec8137 0x170c4e6826108a2))) (q (q (w 0x8544f7807b0cde 0x29143f089c10f22 0x1d443aa87570eb2 0x16bc04d82cd0802) (w 0x2044ba8365060a 0x193204dc00900ce 0x1ba40468637092a 0xf42f78233031a)) (q (w 0xff41dd80172012 0x33f40fb8a450ea2 0x314148824303b6 0x2a040268c5f1282) (w 0x5e00485df00ca 0x17ec1f584f70db1 0x90c2bf80bd04d2 0x27043c889ef1f7e))))))) (q (q (q (q (q (q (w 0x1d443aa8757148a 0xb343668267213a 0x19f404986af002e 0xcfc1b289750136) (w 0x177c033804d018a 0x22c04083050012 0xfc00489a100aa 0x1d4405040178012)) (q (w 0x19f403e8082807b 0xdfc445852d12ca 0x24dc19f81bd21aa 0x24001829680fb) (w 0xd9403e86af06ca 0x5c0458009009a 0x244d080670102 0x156c06185ea8107))) (q (q (w 0xd9403e80cb0f66 0x24dc4d089930ede 0x20400b808b0106 0x1340338009067e) (w 0xd6478540178d56 0x1984121868719fa 0x3142ef821b0bf6 0x6c875407d8c12)) (q (w 0x6e47b88130236 0x38cc39d8d771035 0x172433e801b00fa 0x1abc4048d970c6e) (w 0x14b422c8359071e 0x19843438bdf1e16 0x17e412282430876 0x2419f85df0bf6)))) (q (q (q (w 0x5c30490e7018a 0x6e02a86ab009a 0x3e7c282801d05ad 0x6c02a90e70c12) (w 0x134062833f0006 0x21740d94017802e 0x2c3c027831a8037 0x7602883651602)) (q (w 0x14626286cd1e7d 0x7203ec1bd21e1 0x17ea00ec04d0006 0x33f412189a10c2e) (w 0x1d443aa8a451382 0x242ef80551906 0x20c1b289a08107 0x2400b89a30012))) (q (q (w 0x2052041c08100ce 0x2444013812f009e 0x268a013c90b10b2 0x3cda049c009002e) (w 0xdc0f3873702ea 0x24c1e1886b003a 0x240418049004e 0x760018021009a)) (q (w 0x394296915b18a9 0x6c44b285851f5e 0x25c0d88964804f 0x1e440138ead006f) (w 0x1a443a887570efa 0x9e4ba89a106ca 0x26842d78365006d 0x22c013867d12ea))))) (q (q (q (q (w 0xcfc03380810126 0x2401f801d0012 0x1340d88076803b 0x323c01c40278012) (w 0x5c02681bd009e 0x2594040801d126e 0x19f402b87d70012 0x1dcc3be89c1004e)) (q (w 0x1d4c3aa8a450e8a 0x26841b286910ea2 0x22c0d880670126 0x2419f80830102) (w 0x208a013c01d00aa 0x17c0de87ff041a 0xc02680511232 0x9c004801d126e))) (q (q (w 0x21428581d0803b 0x2f7c14d8b5b1eb2 0x9e3048557006a 0xa6c3cb81e300e9) (w 0x155c0078027071e 0xc8c0eb8823140e 0x439c2ef89911a12 0x13402a801d0c12)) (q (w 0x246443580171346 0x6c400488ff0006 0x2644b2857f0b26 0x24644ba88ff012a) (w 0x13400480031346 0x3e00e8055002e 0x75c6e0806503c9 0x6c42ef8d090646)))) (q (q (q (w 0x25d447f809512ca 0xc00789a31232 0x7487380170012 0x2401f804d00aa) (w 0x31a48738058801f 0x136460785ce804f 0x439c007802717ae 0x13400b8055003a)) (q (w 0x2aec0b140098012 0x20fa007c1bf0b92 0x5e7d188951e0e 0x21b200ec3891921) (w 0x239201ac0030042 0x1ae44b340378012 0x2404436899500f2 0x1ab401b80c91352))) (q (q (w 0xc2407d4039933a 0x186463e814519c6 0x12611e81451872 0xb43c983e30bbd) (w 0x1244ca861904aa 0xe601c80370066 0x449c40180ab0449 0xe4384404d816a)) (q (w 0x15667180488073 0x11a021c1410085 0x34448e80478282 0xf8c4ce40579c26) (w 0xcc02681411272 0x265401a80370c32 0xd602280388067 0x327c631806908ed)))))) (q (q (q (q (q (w 0x5a01bc3891c5a 0x6b470984190422 0x3ffc01b89a504ae 0x63c1c481fc802f) (w 0x32547d18e131c5a 0x240118003002e 0xdc030891a802f 0x8c0018fff101e)) (q (w 0xcc01a80170012 0x41ec48d40458072 0xd400b801d0006 0x11400480230066) (w 0x2c440a401d8072 0x24ec00e4033a0ea 0x35412d80a6803b 0x2442a8871006b))) (q (q (w 0x8400e81bd10c6 0x3a40e340398006 0x874125808501e6 0x2f841bd86a90556) (w 0x40d47a6805d1e76 0x934438825b0d9a 0x24001802110aa 0xe40de8863003a)) (q (w 0x39ec00e80030042 0xa4201cc0030042 0x218c59e8bbd011e 0x1b3481a86190076) (w 0x443c42b887100a2 0xc010885510b2 0xe4009801d0012 0x8942ed89408073)))) (q (q (q (w 0x214c7ef8ddd17c2 0xa8c05a912701ba 0x215430c801d0272 0x282c43940458012) (w 0x3743568759054e 0x273473d886b0f2a 0x218c25b8045091e 0x216442b8871037a)) (q (w 0x186400e80390fce 0x24001802110aa 0x37435540458026 0x320c1668873054e) (w 0xc42c88570802 0x16600488550c32 0x1b8c3d182290c0d 0x2242c585450ac2))) (q (q (w 0x1bcc03f85890d32 0x21cc00c88610786 0x21c443586ad0d72 0x8442c886510ae) (w 0x1f5c4e08e7b0006 0x16400cc7530eaa 0x2164022910f1016 0xc01080130072)) (q (w 0xd430e88628073 0x21841668a2a806b 0x1ab435c816f10e6 0x7473d886b0292) (w 0x20b4009885910e2 0xc01088550072 0x6441740138012 0x215c009910f1016))))) (q (q (q (q (w 0x8401c882d10b2 0x1f44f540138006 0x21c400e80350033 0x24001802110aa) (w 0x14449540358026 0xe600e80031b06 0x6400e805d0075 0x215400e8039006a)) (q (w 0x1400480030042 0x2447040138026 0x4448948b188033 0x2cc1e184d5030e) (w 0x266c4b187b9091e 0x243435686b90cc6 0x264c47e89730032 0x2a2c2474021802a))) (q (q (w 0x1ae4331866b12c6 0x2434356885f1336 0x544c981990032 0x54400e80130042) (w 0x258c3dc90ac8043 0x23f44b986ad0d72 0x4444d840359326 0x12e4294818703c2)) (q (w 0xf0c273844912c6 0x1ab44cd8c7f0d72 0x23f400c890d0052 0x4c00e854f1326) (w 0x172a01cc015006a 0x15fc35386290c82 0x2d1c296835908da 0x3f948a8827f0742)))) (q (q (q (w 0xf0c4b1891309aa 0x45c2ee899b0d72 0x23f4410890d0d5a 0x4c01c848f1326) (w 0x5401a8021003a 0x96472c401590d2 0x18640e188ff0043 0x2446784bd053a)) (q (w 0x234201ac01d0c12 0xe6004800300da 0x2400181a50391 0x177a01dc01d0c12) (w 0xa7430c81c30042 0xe401d81a1097a 0x743048009006a 0xd600a80130043))) (q (q (w 0x359c00f829d0cc1 0x74004879d018e 0x238c78780f08077 0x2e1405c83c50bb2) (w 0x182400486ab0076 0x540098035003a 0x23040288126802b 0x21a400e8003002a)) (q (w 0x6e017801a806b 0xf7c083808703a1 0x3dac64e88310aba 0x360c7cd83890aca) (w 0x2400a80230006 0x7401a81a30c12 0x17b42d0402f8026 0xc8c2ef802f0ab2)))))))) (q (q (q (q (q (q (q (w 0x182400a80050346 0xbe00e80350026 0xc4f588c10035 0x934330401b803a) (w 0x360c0938d0301ee 0x6c017802510de 0xc00980150046 0x25ca009c01d0012)) (q (w 0x56564891702e6 0x210a00dc5ff081d 0x26644b9899b022a 0x154776848f11fa) (w 0x2252012c0190262 0x7cc709915f01aa 0x5409890091c5a 0x5600c8003004a))) (q (q (w 0x20841e1866d17f9 0x245c47e89991336 0x5400c80550006 0x25cc3dc8172802b) (w 0xc3568015122e 0x238a00ac9930026 0x122012c0090d72 0xb62ef802d1a8e)) (q (w 0x4c01286190d72 0x5fc12f402f802a 0x20cc2a183c10b0e 0x236c47488d91022) (w 0x6c1298619119e 0x117c02786cd1436 0x4c00e80090382 0x188c7a8401b8072)))) (q (q (q (w 0xd673483c30b0a 0x12dc01a863111d5 0x233c46d87ed11b2 0x3fac22340358012) (w 0x18843288d5316ee 0x7bc3068385175e 0x31ec008824f0416 0x247409d82a3224e)) (q (w 0x7412c83e302ce 0xb430c801304aa 0xbc00d80350c32 0x5600a80130072) (w 0x6e0018039122d 0xdcc29d8c251335 0x208424786ad0782 0x1544c988fd1086))) (q (q (w 0x9402b801d10ce 0xb600d8013002a 0x1ae436785e90411 0x9400e8015005a) (w 0x1ae44d040258026 0xab42e64025804a 0x375c79f84d90ab6 0x15c035402d8262)) (q (w 0xbe00a80130012 0x133426a806f13f1 0x39a42c68a6d1bfe 0x238c41986ad11d6) (w 0xc467801f11b2 0x123a00fc01b0012 0x37fc17e84d51caa 0x19b42c68dab14da))))) (q (q (q (q (w 0x258c42186ad1336 0x37fa01ac99311fa 0x59c336858d06b2 0x20d435683e3120e) (w 0x95400d88ff11ea 0x82a01dc6190026 0x4417e87451c1e 0xff415191270ea2)) (q (w 0x59c48e83590276 0x1ab412c83e305f6 0xec30c82550006 0x7c0e9801b006a) (w 0x74012802f0026 0x1afc44582088077 0x74c00f80350076 0x4c012801d002a))) (q (q (w 0x1e6200ac02f0036 0x18640c883e30276 0x25ac1e0817f0052 0x241447489a11332) (w 0x6c01780151096 0x5601280130012 0x7ec0de820d1019 0x34447780411106)) (q (w 0x11c00e80031c26 0x7e00980090046 0x1e5c477820703f5 0x602380012002) (w 0x4c00e800300b5 0xdec0b54025803e 0x6a4176804b01ce 0xb4055879d1ace)))) (q (q (q (w 0x4c47168dd7193e 0x4012805120ea 0xc023801f0036 0x540118013003a) (w 0x1a7c0ee40018012 0x3c4f689fb0022 0x6fc67081a7031a 0x1ab40e181450092)) (q (w 0x8400c80431326 0x400e886f002e 0x25340e7400f8026 0x258c01b800f091e) (w 0x1ae402187b91336 0x25cc00c89930d5a 0x7443780170042 0x62007c0010026))) (q (q (w 0x5600480230042 0x264c35686b90279 0x5c098835305fa 0x541c48c9102da) (w 0x25cc0098001001e 0x541c48c9102da 0x79200bc0130002 0x5140248ce101ea)) (q (w 0x1ae407540198086 0x123c4c9894d0d5a 0x4c00a85bb0032 0x664b980170002) (w 0x2aec00884d90c75 0x74024854f034e 0x400980150386 0x4ec05582208023)))))) (q (q (q (q (q (w 0xb344ee8f4d151a 0x328413f84850f06 0x13542c6817f0c9e 0x1ab435c899b12c6) (w 0x210c47e89930782 0x3c00a80430036 0x4424780130002 0x14401940118032)) (q (w 0x7400180190022 0x7d2007c017001e 0xa7400280071a8e 0x70c00780210c32) (w 0x4009801d002a 0x243400189188003 0x1e0008510800b 0x3e00480010175))) (q (q (w 0x25a008c0010361 0x268c47f81311d5a 0x1341ac896512ea 0x3bc149806d121a) (w 0x7400380010d56 0x560088013001e 0x3a00bc039000d 0x2c9a00cc01300ae)) (q (w 0x123c4e086130a76 0x5143aa84471046 0x1c41fe81410262 0x3bc1498359009a) (w 0x5c00a890d18d2 0x4355801905f6 0x4c007801d000e 0x5601280038006)))) (q (q (q (w 0x2434028805f0009 0x740008003002a 0x7d408440038032 0x3bc1498619070e) (w 0x24340088053000e 0x7400180010026 0x19ec4994001801e 0x2446a841b0842)) (q (w 0xe35e80018002 0x2002c3110001 0x1aec000400787b6 0x3e77c80008013) (w 0x2008c1970001 0x6540004013876e 0x5e3588000802b 0x200cc3b90001))) (q (q (w 0xecc000401b8d6e 0x7e1418000803b 0x2010d0730001 0xebc0004023876a) (w 0xa61ee8000804b 0x2016ca770001 0x33dc000402f9556 0xd66b980008067)) (q (w 0x201bcd8f0001 0x81400040398cd2 0x10620a80008077 0x2021cf830001) (w 0x8dc0004045a09a 0x1267708000808f 0x2025c2890001 0xd54000404d8492))))) (q (q (q (q (w 0x14e49f8000809f 0x202ac25d0001 0xafc000405783d6 0x16e147800080b3) (w 0x12a000d0390001 0x216a02ec3871ebe 0xec74a405f86ca 0xee7558de50456)) (q (w 0x18600880150465 0x764354837d0095 0x24aa032c05d003e 0xea028c05100fa) (w 0x1c3fa403b8daa 0x244ce40678052 0x3c037c05b00d3 0x1d675d83fc80e3))) (q (q (w 0x1bca03bcd671fd9 0x1f5c4b289a3191e 0x1e648c8e450ea6 0x25d44b2892f1345) (w 0x246472287530fae 0xcf4305808c80fb 0x6f4378839d0dd2 0x238a03fc105029e)) (q (w 0x2064d0807d80fa 0x992041c00f1345 0x1334200869920de 0x3e43ac87e11382) (w 0x3ab43ca878b0f1e 0x16144e785410b8a 0x2234257897512ca 0x1aa418f866d079e)))) (q (q (q (w 0x15400f801700ee 0x3c2ef80011282 0x246404083650106 0x74039815b00fe) (w 0x1dc35481050042 0xc4a08055003e 0x403485df002e 0x238a02ac00f00e2)) (q (w 0x1544d0407f801e 0x1e202ac00f00fe 0x20648c807f955a 0x1c400b800300aa) (w 0x3c47189a1001e 0x1e44031897480ab 0x24641b281610f9a 0x1364046810a80c7))) (q (q (w 0x19b448c888d0972 0x1bc44fc8f451346 0x18c4714083837a 0x238a031c67d0106) (w 0x2684031891900fe 0x56c02a8bdb0c06 0x1aa40018073003a 0x1a4000801700ee)) (q (w 0x3c2ef8021003e 0xfa00ec02300e2 0x74011c05b00a2 0x425a00ec069001e) (w 0x1c0a7800d015e 0x238a006c02900ce 0xeec03e800d00f2 0x26842ef80011282))))))) (q (q (q (q (q (w 0x36000823f00b6 0xb3484b8f051a61 0x19c02180070246 0xeec0248029008e) (w 0xbc2c6812c800f 0xc4908837121e 0x1d404880b68053 0x48c01483650626)) (q (w 0x20cc7348a8a8053 0xa446888eb11b2 0x2b4c41640298006 0x415c430887315da) (w 0xa44d0402f90b2 0x3433e8007005e 0x6400183bb00b6 0x4034823f002e))) (q (q (w 0x1ba003c009003a 0x2b1467d400d8012 0x3a40808525015e 0x183c12780350016) (w 0x411f83190f82 0xcc0888b7c8017 0xa654682950122 0x1be403d853d013d)) (q (w 0x19b43f087d70f22 0x1d443a987570b0a 0x10044ba89651346 0x238c1b28029059a) (w 0x51c48c402f9232 0x23240148345059a 0xa60de806b13f2 0x21ac014802f1341)))) (q (q (q (w 0x2c11d80050466 0x250401282fd002e 0x400e800d0006 0x1a400485df000e) (w 0x238c03f89a0800b 0x5c002800b9232 0x16004800d0006 0x244522803d1519)) (q (w 0x48c1b28b7d068a 0x268448c886b11c6 0xbf400680050cfa 0x8c004801d000e) (w 0x1600d80690012 0x2bc47740078026 0x5402d8080801b 0x1402988e31e7a))) (q (q (w 0xc0048069000e 0x17c4714013802e 0x425c48c809100a6 0x54008800d03ae) (w 0x3aac366886b0016 0xc00b8013059a 0x5d400080690012 0x27aa005c007000a)) (q (w 0x2402d400d80a2 0x1b3400a8f3c8023 0x44028800d1f36 0x1c002800b00d2) (w 0x9d481a40058036 0x10430c90331c46 0x3502003c001000a 0xe40278031043a))))) (q (q (q (q (w 0x177c5d785fb0cf6 0x1864007801f0042 0x2e0008005000e 0x2bb432286431119) (w 0xd640208ab10bf6 0x449c4a2800d0222 0x24402982cd0d9a 0x2c84c8f4d009a)) (q (w 0x5c30c806d06f2 0x6c0008005000e 0xd40768f3c800b 0x1e7461090db0376) (w 0x11433082b51eb2 0x5c00d85df04da 0x3c2a003c0010012 0x21aa005c3310656))) (q (q (w 0x9c01583ef03be 0x2c00c817500c2 0xb3406386cd0a5a 0x8ec1ef8d370076) (w 0xdc13681d7000e 0x182400485df0006 0x1400b80690036 0x1e74330400b8002)) (q (w 0x5c40328f4d00d2 0x186402e804b06fa 0x1600080050016 0x19b4398802d1045) (w 0xc47189a312ca 0x14c00b867d0012 0x1c13b823100ae 0x16411d8235045a)))) (q (w 0x1a400280570002 0x177c67f40038036 0x16400f90990012 0xc30c800500ae) (w 0x24da000c01b0002 0x10012 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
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
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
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
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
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
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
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
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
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
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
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
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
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
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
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
  intro h39 h55 h59 h80 h95 h125 h128
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u119 := (R u55 Z2806 55)
  have u61 := (R u125 Z3124 125)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u56 := (R u63 (R u55 (R u39 Z2814 39) 55) 63)
  have u53 := (R u63 (R u55 (R u39 Z2820 39) 55) 63)
  have u51 := (R u63 (R u55 (R u39 Z2823 39) 55) 63)
  have u23 := (R u63 (R u55 (R u39 Z2826 39) 55) 63)
  have good : Claims4 f s2577049 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z3914 u56 56),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z788,(R (R Z1631 u31 31) u64 64),(R (R Z2646 u119 119) u123 123)⟩,⟨⟨Z281,Z3987,Z281,Z281⟩,(R (R Z1046 u23 23) u53 53),(R u34 Z1916 34),Z2994⟩,⟨⟨Z486,(R Z4061 u56 56),Z486,Z486⟩,Z1239,(R u98 Z2154 98),Z3439⟩,⟨⟨Z630,(R Z4143 u53 53),Z630,Z630⟩,Z1426,Z2330,Z3737⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z3934 u51 51),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 (R u65 Z859 65) 82),(R u98 (R u65 Z1695 65) 98),Z2733⟩,⟨⟨Z328,(R Z4009 u56 56),Z328,Z328⟩,(R u18 Z1087 18),(R u55 (R u39 Z1964 39) 55),(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z529,Z4078,Z529,Z529⟩,(R u18 Z1290 18),(R (R Z2217 u111 111) u123 123),Z3498⟩,⟨⟨Z659,(R Z4160 u53 53),Z659,Z659⟩,Z1445,Z2363,Z3774⟩⟩,⟨⟨⟨Z176,Z3954,Z176,Z176⟩,(R u82 (R Z916 u66 66) 82),Z1780,Z2897⟩,⟨⟨Z385,(R Z4027 u23 23),Z385,Z385⟩,Z1167,Z2055,Z3177⟩,⟨⟨Z555,Z4099,Z555,Z555⟩,(R Z1362 u31 31),Z2240,Z3585⟩,⟨Z714,Z1503,(R (R Z2456 u47 47) u64 64),Z3849⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3971,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u18 Z974 18),(R u98 Z1837 98),Z2946⟩,⟨⟨(R u1 Z424 1),(R Z4044 u51 51),(R u1 Z424 1),(R u1 Z424 1)⟩,Z1216,Z2102,Z3323⟩,⟨⟨Z599,Z4126,Z599,Z599⟩,Z1399,Z2267,Z3635⟩,⟨(R (R Z771 u80 80) u95 95),Z1538,(R u34 (R u18 Z2551 18) 34),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3918,(R u65 Z27 65),(R u65 Z27 65)⟩,Z792,(R (R (R Z1655 u80 80) u95 95) u128 128),Z2678⟩,⟨⟨Z289,Z3992,Z289,Z289⟩,Z1063,(R u34 Z1924 34),Z3007⟩,⟨⟨Z498,Z4065,Z498,Z498⟩,Z1259,(R u98 Z2161 98),Z3460⟩,⟨⟨Z637,Z4148,Z637,Z637⟩,Z1430,Z2335,Z3756⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3938,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u18 Z890 18),(R u98 Z1731 98),(R Z2749 u119 119)⟩,⟨⟨Z334,Z4014,Z334,Z334⟩,(R u82 Z1103 82),(R u55 (R u39 Z1974 39) 55),(R Z3123 u128 128)⟩,⟨⟨Z539,Z4084,Z539,Z539⟩,Z1311,(R (R Z2221 u111 111) u123 123),Z3524⟩,⟨⟨Z669,(R Z4164 u56 56),Z669,Z669⟩,(R (R Z1470 u31 31) u61 61),Z2369,Z3810⟩⟩,⟨⟨⟨Z187,Z3958,Z187,Z187⟩,Z949,(R Z1795 u103 103),(R (R Z2907 u119 119) u128 128)⟩,⟨⟨Z395,(R Z4031 u23 23),Z395,Z395⟩,(R (R Z1180 u95 95) u119 119),(R Z2059 u103 103),(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z559,Z4114,Z559,Z559⟩,(R (R Z1367 u31 31) u59 59),Z2252,Z3593⟩,⟨(R Z719 u80 80),Z1509,Z2472,Z3860⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z3975 u51 51),(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 Z997 82),(R u98 Z1841 98),(R Z2962 u123 123)⟩,⟨⟨(R u65 Z440 65),Z4048,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1223,Z2114,Z3331⟩,⟨⟨Z607,Z4130,Z607,Z607⟩,Z1404,Z2273,Z3654⟩,⟨(R (R (R Z775 u80 80) u95 95) u111 111),Z1542,(R u98 (R u82 Z2577 82) 98),Z3899⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3923,(R u65 Z31 65),(R u65 Z31 65)⟩,Z796,Z1659,Z2682⟩,⟨⟨Z300,Z3998,Z300,Z300⟩,Z1071,(R u98 Z1942 98),Z3017⟩,⟨⟨Z512,Z4070,Z512,Z512⟩,Z1267,(R (R Z2191 u47 47) u59 59),Z3465⟩,⟨⟨Z647,Z4152,Z647,Z647⟩,Z1437,Z2343,Z3762⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3943 u23 23),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z902 82),(R u98 Z1737 98),Z2781⟩,⟨⟨(R Z349 u103 103),(R Z4018 u23 23),(R Z349 u103 103),(R Z349 u103 103)⟩,(R u82 Z1113 82),(R u39 Z2013 39),(R u127 (R u125 Z3154 125) 127)⟩,⟨⟨Z544,(R Z4091 u51 51),Z544,Z544⟩,(R u82 Z1323 82),Z2226,Z3559⟩,⟨Z675,Z1481,Z2375,Z3823⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3962,(R u1 Z195 1),(R u1 Z195 1)⟩,Z961,(R u34 Z1811 34),(R Z2911 u128 128)⟩,⟨⟨(R Z404 u80 80),Z4035,(R Z404 u80 80),(R Z404 u80 80)⟩,Z1199,Z2067,(R u125 Z3212 125)⟩,⟨⟨Z565,(R Z4118 u51 51),Z565,Z565⟩,(R (R Z1389 u95 95) u123 123),Z2256,Z3614⟩,⟨(R Z723 u80 80),Z1516,(R (R (R Z2486 u80 80) u111 111) u128 128),Z3866⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3979,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z1007 82),(R u39 Z1867 39),Z2969⟩,⟨⟨(R u65 Z447 65),Z4052,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1227,(R u34 Z2125 34),Z3341⟩,⟨⟨(R Z616 u80 80),Z4134,(R Z616 u80 80),(R Z616 u80 80)⟩,Z1412,Z2283,Z3697⟩,⟨Z780,Z1549,Z2623,Z3903⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3929,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 (R u1 Z833 1) 18),(R u34 (R u1 Z1669 1) 34),Z2696⟩,⟨⟨(R u39 Z307 39),(R Z4005 u51 51),(R u39 Z307 39),(R u39 Z307 39)⟩,(R u18 Z1077 18),(R u98 Z1949 98),(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z520,(R Z4074 u53 53),Z520,Z520⟩,Z1285,Z2198,Z3489⟩,⟨⟨Z654,(R Z4156 u51 51),Z654,Z654⟩,Z1441,Z2357,Z3767⟩⟩,⟨⟨⟨Z160,Z3948,Z160,Z160⟩,(R u82 Z909 82),(R u98 (R Z1745 u66 66) 98),Z2794⟩,⟨⟨Z378,(R Z4023 u23 23),Z378,Z378⟩,(R u82 Z1120 82),Z2051,(R u127 (R u125 Z3164 125) 127)⟩,⟨⟨Z548,(R Z4095 u56 56),Z548,Z548⟩,(R u82 Z1331 82),Z2231,Z3575⟩,⟨Z703,(R Z1494 u95 95),Z2380,Z3837⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3966,(R u1 Z207 1),(R u1 Z207 1)⟩,Z967,(R u98 Z1827 98),(R (R Z2934 u59 59) u61 61)⟩,⟨⟨(R u1 Z417 1),Z4040,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1212,Z2086,(R Z3229 u128 128)⟩,⟨⟨Z589,Z4122,Z589,Z589⟩,Z1394,Z2261,Z3619⟩,⟨(R (R Z748 u31 31) u47 47),Z1530,Z2525,Z3875⟩⟩,⟨⟨⟨Z262,Z3983,Z262,Z262⟩,(R u82 Z1011 82),(R Z1904 u103 103),Z2978⟩,⟨⟨Z455,Z4057,Z455,Z455⟩,Z1231,(R u98 Z2145 98),Z3417⟩,⟨⟨Z622,Z4138,Z622,Z622⟩,Z1421,(R (R Z2302 u47 47) u61 61),Z3722⟩,⟨Z784,Z1617,(R (R Z2641 u119 119) u123 123),Z3909⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3915,(R u65 Z24 65),(R u65 Z24 65)⟩,Z789,Z1643,Z2647⟩,⟨⟨Z282,Z3988,Z282,Z282⟩,Z1051,(R u34 Z1917 34),Z2995⟩,⟨⟨Z489,Z4062,Z489,Z489⟩,Z1247,(R u98 Z2157 98),Z3452⟩,⟨⟨Z632,(R Z4144 u53 53),Z632,Z632⟩,Z1427,Z2331,Z3739⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z3935 u53 53),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 (R u65 Z862 65) 82),(R u34 Z1719 34),(R u125 Z2735 125)⟩,⟨⟨Z329,(R Z4010 u56 56),Z329,Z329⟩,(R u18 Z1089 18),(R u39 Z1965 39),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z531,Z4081,Z531,Z531⟩,(R u18 Z1293 18),(R Z2218 u111 111),Z3500⟩,⟨⟨Z660,(R Z4161 u53 53),Z660,Z660⟩,Z1446,Z2365,Z3794⟩⟩,⟨⟨⟨Z184,(R Z3955 u51 51),Z184,Z184⟩,Z917,Z1781,Z2898⟩,⟨⟨Z386,(R (R Z4028 u23 23) u51 51),Z386,Z386⟩,(R (R Z1177 u95 95) u119 119),Z2056,(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z556,Z4100,Z556,Z556⟩,(R (R Z1363 u31 31) u59 59),Z2242,Z3587⟩,⟨Z715,Z1504,(R (R Z2458 u47 47) u64 64),Z3854⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3972,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u18 Z981 18),(R u98 Z1838 98),Z2948⟩,⟨⟨(R u1 Z426 1),(R Z4045 u53 53),(R u1 Z426 1),(R u1 Z426 1)⟩,Z1217,Z2103,Z3325⟩,⟨⟨Z601,(R Z4127 u51 51),Z601,Z601⟩,Z1400,Z2268,Z3637⟩,⟨(R (R Z772 u80 80) u111 111),Z1539,(R u34 (R u18 Z2557 18) 34),Z3895⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3919,(R u65 Z28 65),(R u65 Z28 65)⟩,Z793,(R (R (R Z1656 u80 80) u95 95) u128 128),Z2679⟩,⟨⟨Z293,Z3995,Z293,Z293⟩,Z1064,(R u98 Z1932 98),Z3012⟩,⟨⟨Z504,Z4066,Z504,Z504⟩,Z1262,(R u98 Z2163 98),Z3462⟩,⟨⟨Z638,Z4149,Z638,Z638⟩,Z1432,Z2337,Z3758⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3939,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u18 Z894 18),(R u98 Z1732 98),Z2753⟩,⟨⟨Z340,Z4015,Z340,Z340⟩,(R u82 Z1107 82),(R u55 (R u39 Z1977 39) 55),(R u127 (R u125 Z3151 125) 127)⟩,⟨⟨Z541,Z4085,Z541,Z541⟩,(R u82 Z1316 82),(R (R Z2222 u111 111) u123 123),Z3525⟩,⟨⟨Z670,Z4165,Z670,Z670⟩,(R (R Z1471 u31 31) u61 61),Z2370,Z3813⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3959,(R Z190 u66 66),(R Z190 u66 66)⟩,Z950,(R u34 Z1800 34),(R Z2908 u119 119)⟩,⟨⟨(R Z400 u80 80),(R Z4032 u23 23),(R Z400 u80 80),(R Z400 u80 80)⟩,(R (R Z1181 u95 95) u119 119),(R Z2060 u103 103),(R u125 Z3208 125)⟩,⟨⟨Z560,Z4115,Z560,Z560⟩,Z1370,Z2253,Z3595⟩,⟨(R Z720 u80 80),Z1510,(R (R Z2482 u111 111) u128 128),Z3861⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z3976 u53 53),(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z998 82),Z1850,Z2965⟩,⟨⟨(R u65 Z441 65),Z4049,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1224,Z2115,Z3333⟩,⟨⟨(R Z612 u80 80),Z4131,(R Z612 u80 80),(R Z612 u80 80)⟩,Z1406,Z2275,Z3680⟩,⟨(R (R Z776 u95 95) u111 111),Z1545,(R u98 (R u82 Z2583 82) 98),(R Z3900 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3924,(R u65 Z32 65),(R u65 Z32 65)⟩,Z797,(R u34 (R u1 Z1663 1) 34),Z2690⟩,⟨⟨Z302,Z3999,Z302,Z302⟩,Z1072,(R u98 Z1943 98),Z3071⟩,⟨⟨Z516,Z4071,Z516,Z516⟩,Z1273,(R (R Z2193 u47 47) u59 59),Z3467⟩,⟨⟨Z648,(R (R Z4153 u51 51) u53 53),Z648,Z648⟩,Z1438,Z2345,Z3763⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3944,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z903 82),(R u98 Z1739 98),Z2782⟩,⟨⟨(R Z352 u103 103),(R Z4019 u23 23),(R Z352 u103 103),(R Z352 u103 103)⟩,(R u82 Z1114 82),(R u39 Z2016 39),(R u127 (R u125 Z3161 125) 127)⟩,⟨⟨Z545,(R Z4092 u51 51),Z545,Z545⟩,(R u82 Z1325 82),Z2228,Z3564⟩,⟨Z694,(R u125 Z1482 125),Z2376,Z3830⟩⟩,⟨⟨⟨(R u1 Z199 1),(R Z3963 u23 23),(R u1 Z199 1),(R u1 Z199 1)⟩,Z962,(R u34 Z1813 34),Z2912⟩,⟨⟨(R Z405 u80 80),Z4036,(R Z405 u80 80),(R Z405 u80 80)⟩,(R (R Z1205 u23 23) u56 56),Z2070,(R u125 Z3213 125)⟩,⟨⟨Z584,(R Z4119 u53 53),Z584,Z584⟩,(R (R Z1390 u95 95) u123 123),Z2257,Z3615⟩,⟨Z724,Z1527,(R (R Z2487 u80 80) u128 128),Z3868⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3980,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z1008 82),Z1887,Z2971⟩,⟨⟨(R u65 Z449 65),Z4054,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1228,(R u34 Z2128 34),Z3399⟩,⟨⟨(R Z617 u80 80),(R Z4135 u51 51),(R Z617 u80 80),(R Z617 u80 80)⟩,Z1413,(R (R Z2297 u47 47) u61 61),Z3716⟩,⟨Z781,Z1550,Z2624,Z3905⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3930,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u18 (R u1 Z836 1) 18),(R u98 (R u65 Z1689 65) 98),Z2697⟩,⟨⟨(R u39 Z309 39),(R Z4006 u51 51),(R u39 Z309 39),(R u39 Z309 39)⟩,(R u18 Z1081 18),(R u98 Z1950 98),(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z522,(R Z4075 u56 56),Z522,Z522⟩,Z1286,Z2200,Z3491⟩,⟨⟨Z656,(R Z4157 u51 51),Z656,Z656⟩,Z1442,Z2358,Z3769⟩⟩,⟨⟨⟨Z161,Z3950,Z161,Z161⟩,(R u82 Z910 82),Z1746,Z2795⟩,⟨⟨Z380,(R Z4024 u23 23),Z380,Z380⟩,Z1126,Z2052,(R u127 (R u125 Z3165 125) 127)⟩,⟨⟨Z550,(R Z4096 u56 56),Z550,Z550⟩,(R u82 Z1332 82),Z2233,Z3578⟩,⟨Z704,Z1500,Z2435,Z3840⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3967,(R u1 Z211 1),(R u1 Z211 1)⟩,Z970,(R u98 Z1828 98),(R (R Z2935 u59 59) u61 61)⟩,⟨⟨(R u1 Z420 1),Z4041,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1213,Z2091,Z3317⟩,⟨⟨Z593,Z4123,Z593,Z593⟩,Z1395,Z2262,Z3620⟩,⟨(R (R Z749 u31 31) u47 47),Z1532,Z2537,Z3876⟩⟩,⟨⟨⟨Z275,Z3984,Z275,Z275⟩,(R u82 Z1012 82),Z1905,Z2989⟩,⟨⟨Z459,Z4058,Z459,Z459⟩,Z1234,(R u98 Z2148 98),Z3424⟩,⟨⟨Z624,Z4139,Z624,Z624⟩,Z1423,Z2309,Z3724⟩,⟨Z785,(R (R Z1628 u31 31) u64 64),(R (R Z2642 u119 119) u123 123),Z3911⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3916,(R u65 Z25 65),(R u65 Z25 65)⟩,Z790,(R (R Z1653 u80 80) u95 95),Z2667⟩,⟨⟨Z287,Z3990,Z287,Z287⟩,Z1052,(R u34 Z1918 34),Z3003⟩,⟨⟨Z491,Z4063,Z491,Z491⟩,Z1248,(R u98 Z2158 98),Z3456⟩,⟨⟨Z633,(R Z4145 u56 56),Z633,Z633⟩,Z1428,Z2332,Z3741⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z3936 u56 56),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u82 (R u65 Z864 65) 82),(R u34 (R Z1729 u2 2) 34),Z2736⟩,⟨⟨Z331,Z4011,Z331,Z331⟩,(R u18 Z1094 18),(R u55 (R u39 Z1968 39) 55),(R (R Z3120 u123 123) u128 128)⟩,⟨⟨Z532,Z4082,Z532,Z532⟩,(R u18 Z1299 18),(R (R Z2219 u111 111) u123 123),Z3505⟩,⟨⟨Z667,(R Z4162 u56 56),Z667,Z667⟩,Z1447,Z2367,Z3799⟩⟩,⟨⟨⟨Z185,(R Z3956 u53 53),Z185,Z185⟩,(R (R Z940 u23 23) u51 51),Z1792,Z2904⟩,⟨⟨Z389,(R (R Z4029 u23 23) u53 53),Z389,Z389⟩,(R Z1178 u119 119),Z2057,(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z557,Z4101,Z557,Z557⟩,(R (R Z1364 u31 31) u59 59),Z2243,Z3589⟩,⟨Z716,Z1506,(R (R Z2459 u47 47) u64 64),Z3858⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3973,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u18 Z983 18),(R u98 Z1839 98),(R u125 Z2957 125)⟩,⟨⟨(R u65 Z434 65),(R Z4046 u56 56),(R u65 Z434 65),(R u65 Z434 65)⟩,Z1218,Z2106,Z3327⟩,⟨⟨Z605,(R Z4128 u53 53),Z605,Z605⟩,Z1401,Z2269,Z3639⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),Z1540,(R u34 (R u18 Z2560 18) 34),Z3896⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3921,(R u65 Z29 65),(R u65 Z29 65)⟩,Z794,(R (R (R Z1657 u80 80) u95 95) u128 128),Z2680⟩,⟨⟨(R Z296 u66 66),Z3996,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1065,(R u98 Z1936 98),Z3015⟩,⟨⟨(R Z509 u66 66),Z4068,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1264,Z2170,Z3463⟩,⟨⟨Z645,Z4150,Z645,Z645⟩,Z1433,Z2339,Z3759⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3940,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u18 (R Z900 u2 2) 18),(R u98 Z1735 98),Z2773⟩,⟨⟨Z343,Z4016,Z343,Z343⟩,(R u82 Z1108 82),(R (R u39 Z1980 39) u47 47),(R u127 (R u125 Z3152 125) 127)⟩,⟨⟨Z542,Z4086,Z542,Z542⟩,(R u82 Z1319 82),Z2223,Z3546⟩,⟨⟨Z671,Z4166,Z671,Z671⟩,(R (R Z1473 u31 31) u61 61),Z2371,Z3816⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3960,(R Z191 u66 66),(R Z191 u66 66)⟩,Z952,(R u34 Z1803 34),(R (R Z2909 u119 119) u128 128)⟩,⟨⟨(R Z401 u80 80),(R Z4033 u23 23),(R Z401 u80 80),(R Z401 u80 80)⟩,Z1182,Z2064,(R u125 Z3209 125)⟩,⟨⟨Z562,Z4116,Z562,Z562⟩,Z1375,Z2254,Z3596⟩,⟨(R Z721 u80 80),Z1513,(R (R (R Z2484 u80 80) u111 111) u128 128),Z3863⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z3977 u56 56),(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z999 82),Z1852,Z2966⟩,⟨⟨(R u65 Z443 65),Z4050,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1225,Z2117,Z3337⟩,⟨⟨(R Z613 u80 80),Z4132,(R Z613 u80 80),(R Z613 u80 80)⟩,Z1407,Z2276,Z3684⟩,⟨Z778,Z1546,(R u98 (R u82 Z2586 82) 98),Z3901⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3925,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z798,(R u34 (R u1 Z1666 1) 34),Z2691⟩,⟨⟨(R u39 Z304 39),Z4000,(R u39 Z304 39),(R u39 Z304 39)⟩,Z1074,(R u98 Z1944 98),Z3087⟩,⟨⟨Z518,Z4072,Z518,Z518⟩,Z1277,(R (R Z2195 u47 47) u59 59),Z3471⟩,⟨⟨Z650,(R (R Z4154 u51 51) u56 56),Z650,Z650⟩,Z1439,Z2351,Z3764⟩⟩,⟨⟨⟨Z146,Z3945,Z146,Z146⟩,(R u82 Z906 82),(R u98 Z1740 98),Z2783⟩,⟨⟨Z353,(R Z4020 u23 23),Z353,Z353⟩,(R u82 Z1115 82),(R u39 Z2018 39),(R u127 (R u125 Z3162 125) 127)⟩,⟨⟨Z546,(R Z4093 u53 53),Z546,Z546⟩,(R u82 Z1328 82),Z2229,Z3572⟩,⟨Z695,(R u125 Z1491 125),Z2378,Z3833⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3964,(R u1 Z200 1),(R u1 Z200 1)⟩,Z963,Z1824,Z2922⟩,⟨⟨Z406,Z4037,Z406,Z406⟩,Z1210,Z2076,Z3221⟩,⟨⟨Z587,(R Z4120 u56 56),Z587,Z587⟩,(R (R Z1392 u95 95) u123 123),Z2258,Z3616⟩,⟨Z726,Z1528,Z2488,Z3873⟩⟩,⟨⟨⟨Z244,(R Z3981 u23 23),Z244,Z244⟩,(R u82 Z1009 82),(R Z1900 u103 103),Z2972⟩,⟨⟨(R u65 Z450 65),Z4055,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1229,(R u34 Z2131 34),Z3413⟩,⟨⟨Z618,(R Z4136 u53 53),Z618,Z618⟩,Z1414,(R (R Z2299 u47 47) u61 61),Z3718⟩,⟨Z782,Z1551,Z2630,Z3907⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3931,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 (R u1 Z838 1) 18),(R u98 (R u65 Z1692 65) 98),Z2699⟩,⟨⟨(R u39 Z315 39),(R Z4007 u53 53),(R u39 Z315 39),(R u39 Z315 39)⟩,(R u18 Z1082 18),Z1955,(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z524,Z4076,Z524,Z524⟩,Z1287,Z2205,Z3495⟩,⟨⟨Z657,(R (R Z4158 u53 53) u56 56),Z657,Z657⟩,Z1443,Z2359,Z3771⟩⟩,⟨⟨⟨Z172,Z3951,Z172,Z172⟩,(R u82 Z912 82),(R u39 Z1751 39),Z2801⟩,⟨⟨Z382,(R Z4025 u23 23),Z382,Z382⟩,Z1156,Z2053,(R u127 (R u125 Z3166 125) 127)⟩,⟨⟨Z551,Z4097,Z551,Z551⟩,Z1337,Z2235,Z3579⟩,⟨Z705,Z1501,Z2448,Z3841⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3968,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u18 Z971 18),(R u98 Z1829 98),(R (R Z2938 u59 59) u61 61)⟩,⟨⟨(R u1 Z421 1),Z4042,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1214,Z2093,Z3318⟩,⟨⟨Z594,Z4124,Z594,Z594⟩,Z1397,Z2265,Z3632⟩,⟨(R (R Z750 u31 31) u47 47),Z1534,Z2538,Z3878⟩⟩,⟨⟨⟨Z276,Z3985,Z276,Z276⟩,Z1021,(R u34 Z1906 34),Z2991⟩,⟨⟨Z471,(R Z4059 u51 51),Z471,Z471⟩,Z1235,(R u98 Z2151 98),Z3434⟩,⟨⟨Z626,Z4140,Z626,Z626⟩,Z1424,(R Z2324 u111 111),Z3733⟩,⟨Z786,(R (R Z1629 u31 31) u64 64),(R Z2643 u119 119),(R Z3912 u51 51)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3917,(R u65 Z26 65),(R u65 Z26 65)⟩,Z791,(R (R Z1654 u95 95) u128 128),(R (R Z2670 u51 51) u56 56)⟩,⟨⟨Z288,Z3991,Z288,Z288⟩,Z1053,(R u34 Z1922 34),Z3004⟩,⟨⟨Z497,Z4064,Z497,Z497⟩,Z1256,(R u98 Z2160 98),Z3458⟩,⟨⟨Z634,(R Z4146 u56 56),Z634,Z634⟩,Z1429,Z2333,Z3745⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3937,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 (R u65 Z866 65) 82),(R u98 Z1730 98),(R u125 Z2744 125)⟩,⟨⟨Z332,Z4012,Z332,Z332⟩,(R u18 Z1095 18),(R u55 (R u39 Z1970 39) 55),(R (R Z3122 u123 123) u128 128)⟩,⟨⟨Z536,Z4083,Z536,Z536⟩,(R u18 Z1303 18),(R Z2220 u123 123),Z3521⟩,⟨⟨Z668,(R Z4163 u56 56),Z668,Z668⟩,(R (R Z1469 u31 31) u61 61),Z2368,Z3800⟩⟩,⟨⟨⟨Z186,(R Z3957 u56 56),Z186,Z186⟩,Z948,(R Z1794 u103 103),(R (R Z2906 u119 119) u128 128)⟩,⟨⟨Z391,(R (R Z4030 u23 23) u56 56),Z391,Z391⟩,(R (R Z1179 u95 95) u119 119),(R Z2058 u103 103),(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z558,Z4102,Z558,Z558⟩,(R (R Z1366 u31 31) u59 59),Z2250,Z3591⟩,⟨(R Z718 u80 80),Z1507,(R (R Z2460 u47 47) u64 64),Z3859⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3974,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u18 Z985 18),(R u98 Z1840 98),Z2958⟩,⟨⟨(R u65 Z437 65),Z4047,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1222,Z2112,Z3328⟩,⟨⟨Z606,(R Z4129 u56 56),Z606,Z606⟩,Z1403,Z2270,Z3641⟩,⟨(R (R (R Z774 u80 80) u95 95) u111 111),Z1541,(R u34 (R u18 Z2561 18) 34),Z3897⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z3922 u23 23),(R u65 Z30 65),(R u65 Z30 65)⟩,Z795,(R (R Z1658 u80 80) u128 128),Z2681⟩,⟨⟨(R Z298 u66 66),Z3997,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1070,(R u98 Z1937 98),Z3016⟩,⟨⟨(R Z510 u66 66),Z4069,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1265,Z2174,Z3464⟩,⟨⟨Z646,Z4151,Z646,Z646⟩,Z1436,Z2341,Z3760⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3942,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z901 82),(R u98 Z1736 98),(R (R Z2776 u53 53) u56 56)⟩,⟨⟨(R Z348 u103 103),(R Z4017 u23 23),(R Z348 u103 103),(R Z348 u103 103)⟩,(R u82 Z1109 82),Z2011,(R u127 (R u125 Z3153 125) 127)⟩,⟨⟨Z543,Z4090,Z543,Z543⟩,(R u82 Z1322 82),Z2224,Z3553⟩,⟨⟨Z674,Z4167,Z674,Z674⟩,(R u125 Z1480 125),Z2374,Z3817⟩⟩,⟨⟨⟨Z194,Z3961,Z194,Z194⟩,Z960,(R u34 Z1810 34),(R (R Z2910 u119 119) u128 128)⟩,⟨⟨(R Z403 u80 80),Z4034,(R Z403 u80 80),(R Z403 u80 80)⟩,Z1196,Z2065,(R u125 Z3211 125)⟩,⟨⟨Z564,Z4117,Z564,Z564⟩,Z1381,Z2255,Z3613⟩,⟨Z722,Z1515,(R (R (R Z2485 u80 80) u111 111) u128 128),Z3864⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3978,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1000 82),(R u39 Z1854 39),Z2968⟩,⟨⟨(R u65 Z446 65),Z4051,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1226,(R u34 Z2122 34),Z3339⟩,⟨⟨(R Z614 u80 80),Z4133,(R Z614 u80 80),(R Z614 u80 80)⟩,Z1411,Z2281,Z3686⟩,⟨Z779,Z1548,(R u98 (R u82 Z2587 82) 98),Z3902⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3927,(R u1 Z99 1),(R u1 Z99 1)⟩,Z830,(R u34 (R u1 Z1668 1) 34),Z2692⟩,⟨⟨Z305,Z4004,Z305,Z305⟩,Z1076,(R u98 Z1948 98),(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z519,(R Z4073 u51 51),Z519,Z519⟩,Z1282,(R (R Z2196 u47 47) u59 59),Z3488⟩,⟨⟨Z652,(R Z4155 u51 51),Z652,Z652⟩,Z1440,Z2356,Z3765⟩⟩,⟨⟨⟨Z159,Z3946,Z159,Z159⟩,(R u82 Z907 82),(R u98 Z1742 98),Z2793⟩,⟨⟨Z377,(R Z4021 u23 23),Z377,Z377⟩,(R u82 Z1119 82),(R u39 Z2020 39),(R u127 (R u125 Z3163 125) 127)⟩,⟨⟨Z547,(R Z4094 u53 53),Z547,Z547⟩,(R u82 Z1329 82),Z2230,Z3574⟩,⟨Z702,(R u125 Z1493 125),Z2379,Z3835⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3965,(R u1 Z205 1),(R u1 Z205 1)⟩,Z964,(R u98 Z1826 98),(R (R Z2933 u59 59) u61 61)⟩,⟨⟨(R u1 Z408 1),Z4039,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1211,Z2083,Z3222⟩,⟨⟨Z588,Z4121,Z588,Z588⟩,(R (R Z1393 u95 95) u123 123),Z2259,Z3618⟩,⟨(R (R Z747 u31 31) u47 47),Z1529,(R (R Z2511 u51 51) u53 53),Z3874⟩⟩,⟨⟨⟨Z249,(R Z3982 u23 23),Z249,Z249⟩,(R u82 Z1010 82),(R Z1901 u103 103),Z2977⟩,⟨⟨(R u65 Z452 65),Z4056,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1230,(R u34 Z2137 34),Z3415⟩,⟨⟨Z621,(R Z4137 u56 56),Z621,Z621⟩,Z1420,(R (R Z2300 u47 47) u61 61),Z3719⟩,⟨Z783,Z1606,Z2636,Z3908⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3933,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u18 (R u1 Z840 1) 18),(R u98 (R u65 Z1694 65) 98),(R u125 Z2731 125)⟩,⟨⟨(R u39 Z318 39),(R Z4008 u53 53),(R u39 Z318 39),(R u39 Z318 39)⟩,(R u18 Z1083 18),(R u55 (R u39 Z1961 39) 55),Z3117⟩,⟨⟨Z528,Z4077,Z528,Z528⟩,Z1288,Z2211,Z3496⟩,⟨⟨Z658,(R Z4159 u53 53),Z658,Z658⟩,Z1444,Z2361,Z3773⟩⟩,⟨⟨⟨Z175,Z3952,Z175,Z175⟩,(R u82 Z914 82),(R u39 Z1764 39),Z2804⟩,⟨⟨Z383,(R Z4026 u23 23),Z383,Z383⟩,Z1161,Z2054,(R u125 Z3175 125)⟩,⟨⟨Z554,Z4098,Z554,Z554⟩,Z1341,Z2239,Z3582⟩,⟨Z707,Z1502,Z2453,Z3848⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3970,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u18 Z972 18),(R u98 Z1836 98),(R u125 Z2944 125)⟩,⟨⟨(R u1 Z423 1),Z4043,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1215,Z2094,Z3319⟩,⟨⟨Z595,Z4125,Z595,Z595⟩,Z1398,Z2266,Z3633⟩,⟨Z761,Z1536,Z2539,Z3879⟩⟩,⟨⟨⟨Z277,Z3986,Z277,Z277⟩,Z1023,(R u34 Z1911 34),Z2992⟩,⟨⟨(R Z484 u2 2),(R Z4060 u53 53),(R Z484 u2 2),(R Z484 u2 2)⟩,Z1236,(R u98 Z2152 98),Z3437⟩,⟨⟨Z628,(R Z4142 u51 51),Z628,Z628⟩,Z1425,Z2329,Z3735⟩,⟨Z787,(R (R Z1630 u31 31) u64 64),(R (R Z2645 u119 119) u123 123),(R Z3913 u53 53)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
