import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2156505 : Store4 := (node (node (node (node (node (node (lf 141841429446674) (lf 15704342595) (lf 141841429446674) (lf 141841429446674)) (lf 864788446778294416) (lf 122610110881991) (lf 3375385)) (node (lf 99516339626131) (lf 11511056563710483300376) (lf 68725987057741) (lf 3359055)) (node (lf 88521223397525) (lf 12953452704) (lf 1071986469458690218) (lf 3539325)) (node (lf 3825541159) (lf 15906513101) (lf 16443580633) (lf 14362632278))) (node (node (node (lf 110511187370119) (lf 14630649946) (lf 110511187370119) (lf 110511187370119)) (lf 133603213615283) (lf 53332287348761) (lf 3195173)) (node (lf 100615582834823) (lf 103366643761306) (lf 1135028616360984732) (lf 3359067)) (node (lf 19193348118) (lf 125358554317000) (lf 130307900154029) (lf 14630912090)) (node (lf 96218878664843) (lf 62128917192777) (lf 2072701) (lf 12483674170))) (node (node (node (lf 918828891648401546) (lf 16913309820) (lf 918828891648401546) (lf 918828891648401546)) (lf 3825639445) (lf 51133398212635) (lf 3359031)) (node (lf 84122774184073) (lf 68723839311901) (lf 958565) (lf 3211625)) (node (lf 335907) (lf 14564270279) (lf 64329148555347) (lf 10201333784)) (node (lf 4094042157) (lf 133605092909203) (lf 1139544861982818492) (lf 119858981978166))) (node (node (lf 5570256915) (lf 11437512781245968695334) (lf 122610245066907) (lf 3408193)) (node (lf 6107389979) (lf 139101174472861) (lf 1621353596925313064) (lf 3391859)) (node (lf 1026919682631073954) (lf 128656552321162) (lf 2007157) (lf 10469810204)) (node (lf 96768768688294) (lf 16443416787) (lf 3195139) (lf 12483166266)))) (node (node (node (node (lf 1204363) (lf 119861129461846) (lf 1204363) (lf 1204363)) (lf 63225878454323) (lf 122609976631447) (lf 3244315)) (node (lf 954862087519248530) (lf 67624059232283) (lf 105181121517887267174711324) (lf 3490127)) (node (lf 121506572230805) (lf 680003) (lf 1941613) (lf 3441023)) (node (lf 7046897705) (lf 5436432455) (lf 16376463576) (lf 1335392))) (node (node (node (lf 900812294652502150) (lf 1876064) (lf 900812294652502150) (lf 900812294652502150)) (lf 133602945163411) (lf 14564384981) (lf 3326245)) (node (lf 118209782145159) (lf 35738222026797) (lf 12987084341976316444752) (lf 3539291)) (node (lf 106113677861009) (lf 14430052551) (lf 1135037413527748780) (lf 1179760)) (node (lf 102816082649227) (lf 63228026200147) (lf 114852675792889672658419804) (lf 14631157850))) (node (node (node (lf 792721505079361672) (lf 16241279088) (lf 792721505079361672) (lf 792721505079361672)) (lf 12685058227) (lf 12765696388745191374922) (lf 3178809)) (node (lf 7969714099905612644488) (lf 106115557187757) (lf 2007269) (lf 3391851)) (node (lf 827437) (lf 15638143177) (lf 111830139851395719213367378) (lf 10201464856)) (node (lf 12684992683) (lf 1089990970819895442) (lf 1007735) (lf 128655075131446))) (node (node (lf 14161191059) (lf 100617327796375) (lf 999920078253801626) (lf 3522881)) (node (lf 102814874558603) (lf 9298023808193998979228) (lf 1925227) (lf 3277173)) (node (lf 96218610196615) (lf 6241755211) (lf 13724936101521842143284) (lf 138548935098396)) (node (lf 130853629149350) (lf 16443416725) (lf 3326211) (lf 117660629778496)))) (node (node (node (node (lf 11208302727) (lf 128657222615126) (lf 11208302727) (lf 11208302727)) (lf 63225878437907) (lf 8191327264458147414166) (lf 3522845)) (node (lf 5838675991) (lf 11585104750433446281242) (lf 121510733389981) (lf 3342675)) (node (lf 121508719763613) (lf 827465) (lf 68726792478797) (lf 10201727000)) (node (lf 15637815465) (lf 183623811153990) (lf 8389615707) (lf 15704809578))) (node (node (node (lf 13624369291) (lf 16912449632) (lf 13624369291) (lf 13624369291)) (lf 8929043885775664726162) (lf 14564384921) (lf 3244331)) (node (lf 1253401) (lf 68723570860085) (lf 1859683) (lf 3408225)) (node (lf 319523) (lf 117661167575174) (lf 13577380161132188991568) (lf 10200834072)) (node (lf 6862972516324592599178) (lf 102157552558725185994768402) (lf 139104664527069) (lf 15704899690))) (node (node (lf 936845490254913672) (lf 16443220149) (lf 12765696388194831515674) (lf 3359035)) (node (lf 972865490711117960) (lf 139100906021045) (lf 16040927431) (lf 3244397)) (node (lf 1417379) (lf 6107537483) (lf 111830139851395168316571698) (lf 11678220316)) (node (lf 11879686285) (lf 7852433491) (lf 8658067569) (lf 105565599039546))) (node (node (lf 12013756563) (lf 100617260679318) (lf 53332555817045) (lf 3227973)) (node (lf 120409073868939) (lf 11806492703664571351088) (lf 13355992207901063921706) (lf 3449251)) (node (lf 11342766215) (lf 5436448781) (lf 139104664576213) (lf 12215148598)) (node (lf 1369155862660481064) (lf 65426915254295) (lf 3514795) (lf 15369502784)))) (node (node (node (node (lf 13356032135) (lf 14630518874) (lf 13356032135) (lf 13356032135)) (lf 102816619602099) (lf 999917328870719638) (lf 3473695)) (node (lf 5838921751) (lf 103916399583387) (lf 1135028616763703500) (lf 3490135)) (node (lf 8117414157133615939724) (lf 1745097) (lf 68726792233005) (lf 12214992950)) (node (lf 58827831877675) (lf 6510223433) (lf 8255332411) (lf 16241680498))) (node (node (node (lf 95118293082253) (lf 1876080) (lf 95118293082253) (lf 95118293082253)) (lf 3825639475) (lf 1794139) (lf 3211569)) (node (lf 10330573011789929414664) (lf 35738221977629) (lf 1089999767986790562) (lf 3539297)) (node (lf 1368227) (lf 7047028807) (lf 1990771) (lf 102264782405656)) (node (lf 3288703019) (lf 133605092925651) (lf 139104597410012) (lf 102266795671606))) (node (node (lf 1812111379) (lf 65424767508531) (lf 121510733439179) (lf 3522875)) (node (lf 6107144219) (lf 106115557138589) (lf 127558517047462) (lf 3457393)) (node (lf 1876137) (lf 129207314784459) (lf 134156727894226) (lf 10469531676)) (node (lf 15906218125) (lf 7852499029) (lf 8657969217) (lf 12483035194))) (node (node (lf 29138736029715) (lf 35737953558553) (lf 68725718605909) (lf 3211591)) (node (lf 51131384569883) (lf 106115557105825) (lf 130307900334251) (lf 3391869)) (node (lf 12282290311) (lf 14832738507) (lf 9298262528114529304756) (lf 12886237248)) (node (lf 97318524493969) (lf 12618104419557713690646) (lf 3326217) (lf 138551351017536))))) (node (node (node (node (node (lf 1138823) (lf 917571) (lf 1138823) (lf 1138823)) (lf 1466419) (lf 122610110881943) (lf 3424537)) (node (lf 99516339658901) (lf 1531963) (lf 53332555702301) (lf 3408207)) (node (lf 121506840682651) (lf 106115489988768) (lf 1071986469458493610) (lf 3359103)) (node (lf 3825606697) (lf 15906611405) (lf 16376463576) (lf 14630469667))) (node (node (node (lf 92919001391241) (lf 133055537627226) (lf 92919001391241) (lf 92919001391241)) (lf 133602810945683) (lf 53332287332377) (lf 3227941)) (node (lf 118207768879239) (lf 102816283967642) (lf 14967070935) (lf 3391835)) (node (lf 88521223381137) (lf 1630279) (lf 139104127393965) (lf 1179744)) (node (lf 129204361732267) (lf 14027423944) (lf 68727329366109) (lf 12886327360))) (node (node (node (lf 918828892453707914) (lf 15704391786) (lf 918828892453707914) (lf 918828892453707914)) (lf 7852204085) (lf 67626206978075) (lf 3424567)) (node (lf 119307280507029) (lf 68723570745373) (lf 1876195) (lf 3309929)) (node (lf 368675) (lf 15638012103) (lf 65428660183123) (lf 10201374744)) (node (lf 3288702989) (lf 133605361344659) (lf 1139544861982818492) (lf 12214599734))) (node (node (lf 5570453523) (lf 11437512781245968695318) (lf 122610245001371) (lf 3440961)) (node (lf 10404369013426366930962) (lf 139100905971869) (lf 1908937) (lf 3424627)) (node (lf 1368103) (lf 128657491845258) (lf 68727329415253) (lf 128653330300956)) (node (lf 1071953480082866342) (lf 14832836821) (lf 3227907) (lf 133053390143546)))) (node (node (node (node (lf 1335435) (lf 14362083414) (lf 1335435) (lf 1335435)) (lf 32439284424723) (lf 118211661586583) (lf 3326235)) (node (lf 1237015) (lf 67623924949019) (lf 139103053766869) (lf 3539279)) (node (lf 103914386186381) (lf 811075) (lf 68727060930667) (lf 3473791)) (node (lf 11879653543) (lf 663627) (lf 1900760) (lf 827427))) (node (node (node (lf 10403029131) (lf 15704342624) (lf 10403029131) (lf 10403029131)) (lf 133603213598867) (lf 119311441764505) (lf 3211559)) (node (lf 819738705199775878) (lf 35738222026781) (lf 1585337444088905816) (lf 3244381)) (node (lf 88521156264080) (lf 118210990497927) (lf 1958123) (lf 16241524850)) (node (lf 129205167055019) (lf 63228026216531) (lf 114852675792889672658419772) (lf 1425504))) (node (node (node (lf 936836693155217544) (lf 16912449648) (lf 936836693155217544) (lf 936836693155217544)) (lf 12148170901) (lf 12765561280206010400794) (lf 3211577)) (node (lf 972865490711134356) (lf 106115557187741) (lf 16040927459) (lf 3457387)) (node (lf 827445) (lf 14564270217) (lf 111830139851395719213367346) (lf 133051108442136)) (node (lf 11611234445) (lf 1744981) (lf 210015311839350) (lf 12214730806))) (node (node (lf 10403111059) (lf 12282380454) (lf 990912328639266970) (lf 3547567)) (node (lf 120407060603019) (lf 1581121) (lf 59930565173323) (lf 3309941)) (node (lf 11745435815) (lf 7315497035) (lf 16980549875) (lf 1425443)) (node (lf 1450033) (lf 1761367) (lf 3350935) (lf 119859653066816)))) (node (node (node (node (lf 13355786375) (lf 14362214486) (lf 13355786375) (lf 13355786375)) (lf 92484965266054652776169490) (lf 999917878962176150) (lf 3359007)) (node (lf 47832447000599) (lf 11585104750433446215706) (lf 139103053766813) (lf 3359063)) (node (lf 6936696433977169445004) (lf 827469) (lf 68726792478765) (lf 10470162460)) (node (lf 15637749897) (lf 1712209) (lf 8389615675) (lf 917539))) (node (node (node (lf 13624500363) (lf 15704342629) (lf 13624500363) (lf 13624500363)) (lf 8929061900174174208146) (lf 14564368537) (lf 3309867)) (node (lf 31337759301653) (lf 33539064438813) (lf 13060772240729089523746) (lf 3473761)) (node (lf 352291) (lf 1646665) (lf 13577380161132188991536) (lf 10939990040)) (node (lf 8633859947400709554314) (lf 102158438002440724053245970) (lf 139104664527037) (lf 1425520))) (node (node (lf 7674638256168252833928) (lf 16443154581) (lf 122610379350227) (lf 3391803)) (node (lf 1269787) (lf 103916399599773) (lf 15637995687) (lf 3285391)) (node (lf 1482915) (lf 7181279307) (lf 134706483716307) (lf 100066027552796)) (node (lf 15906250925) (lf 6241853525) (lf 8658067553) (lf 12482797626))) (node (node (lf 14161240211) (lf 35737953558581) (lf 53332555817037) (lf 3260741)) (node (lf 981870491076804746) (lf 1441222253865304120) (lf 13355992207901063725098) (lf 3187075)) (node (lf 100617059360903) (lf 7315628109) (lf 139104664576181) (lf 12482723875)) (node (lf 106114751783085) (lf 65426781003847) (lf 3547567) (lf 128655746220096)))) (node (node (node (node (lf 145140367032329) (lf 14630559834) (lf 145140367032329) (lf 145140367032329)) (lf 100617462112403) (lf 1777753) (lf 3490079)) (node (lf 10256777044238889312274) (lf 102816351084699) (lf 995415378645057692) (lf 3539287)) (node (lf 8117414155484147122316) (lf 1745101) (lf 110016824868412175078228012) (lf 12483428410)) (node (lf 1342104577746755618) (lf 7583965257) (lf 8255266907) (lf 16912449571))) (node (node (node (lf 112710479126669) (lf 16241279077) (lf 112710479126669) (lf 112710479126669)) (lf 4094074931) (lf 51133398278219) (lf 3162419)) (node (lf 10330573028832560988180) (lf 68723839311925) (lf 827491) (lf 3162467)) (node (lf 1400995) (lf 4899528713) (lf 65428794531939) (lf 105563317338136)) (node (lf 4094009387) (lf 133605361361107) (lf 139104597409980) (lf 105565330604086))) (node (node (lf 3422740499) (lf 65424767508503) (lf 121510733439131) (lf 3277117)) (node (lf 50031738724379) (lf 139101174472885) (lf 130857454583974) (lf 3482023)) (node (lf 1482925) (lf 120410282221707) (lf 134156727894194) (lf 117658213859356)) (node (lf 8707709976289488486540) (lf 7852433429) (lf 8657838145) (lf 12483076154))) (node (node (lf 10182981059645284720658) (lf 31339772715033) (lf 68725718605853) (lf 3342663)) (node (lf 10478164998020038606868) (lf 12953551024) (lf 131407411962027) (lf 3416479)) (node (lf 6715398561535624495238) (lf 15906480331) (lf 7986896983) (lf 548899)) (node (lf 106114751783057) (lf 12618104419007622332438) (lf 3178773) (lf 14362001475))))) (node (node (node (node (node (lf 1204359) (lf 16241279043) (lf 1204359) (lf 1204359)) (lf 32439284441139) (lf 119311441649815) (lf 3490073)) (node (lf 117108525703317) (lf 33539064487963) (lf 68725987057693) (lf 3440975)) (node (lf 86322065875085) (lf 581699) (lf 1062978719843958954) (lf 3383707)) (node (lf 3288670217) (lf 15906480269) (lf 1999080) (lf 14631067738))) (node (node (node (lf 110511187435657) (lf 138553095848026) (lf 110511187435657) (lf 110511187435657)) (lf 102816619585683) (lf 53332287234073) (lf 3260709)) (node (lf 118209782161559) (lf 1548349) (lf 14967062742) (lf 3473755)) (node (lf 106113677893785) (lf 5839069255) (lf 1135037413930598572) (lf 1179749)) (node (lf 102815948431499) (lf 1728595) (lf 68727329366077) (lf 1425475))) (node (node (node (lf 97317584773257) (lf 133056611369066) (lf 97317584773257) (lf 97317584773257)) (lf 4094074901) (lf 50033349713947) (lf 3506487)) (node (lf 119307817394327) (lf 95509714816837451367415836) (lf 1908965) (lf 3342697)) (node (lf 434211) (lf 14564335817) (lf 65428660052019) (lf 15369175064)) (node (lf 7315267629) (lf 981902380739747986) (lf 1056891) (lf 12214640694))) (node (node (lf 10403094675) (lf 11437512781245968597014) (lf 999920078253867210) (lf 3473729)) (node (lf 102814874558611) (lf 139100905906333) (lf 1908905) (lf 3506547)) (node (lf 161630893957154) (lf 1679437) (lf 68727329415221) (lf 10469900316)) (node (lf 130853696299178) (lf 16443449557) (lf 3260675) (lf 138550948364346)))) (node (node (node (node (lf 1335443) (lf 14362124374) (lf 1335443) (lf 1335443)) (lf 63225878470707) (lf 122609976533143) (lf 3391773)) (node (lf 1677910035) (lf 11584825526706189451290) (lf 121510733455517) (lf 3162451)) (node (lf 121506572230797) (lf 598083) (lf 62129722712141) (lf 3506559)) (node (lf 11342766217) (lf 663623) (lf 8389615731) (lf 1876131))) (node (node (node (lf 11476770955) (lf 917600) (lf 11476770955) (lf 11476770955)) (lf 6863008549520194945170) (lf 14564384969) (lf 3309863)) (node (lf 963853893275631750) (lf 68723839311931) (lf 1585337444088905808) (lf 3318163)) (node (lf 105563922071704) (lf 13490512007) (lf 16040943791) (lf 16912613500)) (node (lf 129204361715851) (lf 63227757748243) (lf 114852675792889672658288700) (lf 1425509))) (node (node (node (lf 936845489248239752) (lf 138554706460786) (lf 936845489248239752) (lf 936845489248239752)) (lf 16443154611) (lf 12765696388745191374874) (lf 3277113)) (node (lf 972861642219094152) (lf 139101174472891) (lf 15638225095) (lf 3506539)) (node (lf 10773348927599370633250) (lf 15638012041) (lf 111830139851395719213236274) (lf 138548666662936)) (node (lf 15906218155) (lf 5973385299) (lf 1958111) (lf 133053121708086))) (node (node (lf 12013723795) (lf 12282380438) (lf 999919527894007962) (lf 3178821)) (node (lf 120409073885339) (lf 35738222010417) (lf 59930565173291) (lf 3342709)) (node (lf 100616656707719) (lf 6241787981) (lf 16443662549) (lf 1425571)) (node (lf 62126769446957) (lf 48934106587159) (lf 3449251) (lf 12885688384)))) (node (node (node (node (lf 11208417415) (lf 133055269191766) (lf 11208417415) (lf 11208417415)) (lf 92487031301390908245950482) (lf 972895731106496662) (lf 3408159)) (node (lf 3691175955) (lf 11585104749883086422042) (lf 139103053717661) (lf 3424599)) (node (lf 8117288054694580748428) (lf 11953940565911115726914) (lf 68727060930637) (lf 1179683)) (node (lf 1044931881915957384) (lf 6510223437) (lf 8255332459) (lf 1335408))) (node (node (node (lf 86321394720907) (lf 15705350250) (lf 86321394720907) (lf 86321394720907)) (lf 8929061901273685835922) (lf 14564270233) (lf 3326251)) (node (lf 48932092846103) (lf 68723570860077) (lf 13060808269526108487714) (lf 3490145)) (node (lf 417827) (lf 5436416071) (lf 13577380161132188794928) (lf 11678187544)) (node (lf 8633913990596238000266) (lf 102158438020455122562727954) (lf 139104664395965) (lf 16241770610))) (node (node (lf 1204243) (lf 1098981675319574676) (lf 122610379350219) (lf 3473723)) (node (lf 1946378259) (lf 139100906021037) (lf 130857454813382) (lf 3375473)) (node (lf 1417385) (lf 7181393995) (lf 134706483716275) (lf 102265050841116)) (node (lf 12684992653) (lf 7852466261) (lf 8658067521) (lf 117660227125306))) (node (node (lf 14161436819) (lf 31339772813337) (lf 68725987057755) (lf 3293509)) (node (lf 981886983751221386) (lf 1441222253865304112) (lf 13355992207350703931434) (lf 3219847)) (node (lf 12282355879) (lf 7315496973) (lf 16980549845) (lf 12483584058)) (node (lf 97318524526737) (lf 12618104419557713788998) (lf 3383707) (lf 12885819456)))) (node (node (node (node (lf 84122371432583) (lf 15369715802) (lf 84122371432583) (lf 84122371432583)) (lf 133602945179827) (lf 53332287348821) (lf 3522847)) (node (lf 100615582834835) (lf 103366643826858) (lf 1135028616763703452) (lf 3211609)) (node (lf 8117414157133615890572) (lf 1876173) (lf 139104127639757) (lf 12886081600)) (node (lf 1342130966025822242) (lf 7584096337) (lf 8255266875) (lf 16912769148))) (node (node (node (lf 112711552868493) (lf 16242221170) (lf 112711552868493) (lf 112711552868493)) (lf 7852171315) (lf 67626206978131) (lf 3277107)) (node (lf 10330573028832560988168) (lf 35738221912093) (lf 860261) (lf 3309923)) (node (lf 1466531) (lf 5973352521) (lf 65428794531923) (lf 117657945423896)) (node (lf 3020251149) (lf 133605361377491) (lf 139104597278908) (lf 12214362166))) (node (node (lf 5570224147) (lf 65424633258007) (lf 121510733373595) (lf 3350935)) (node (lf 3959644179) (lf 106115557073053) (lf 130857051930790) (lf 3506545)) (node (lf 1876141) (lf 129207314768011) (lf 134156727763122) (lf 119857237147676)) (node (lf 97318524510375) (lf 14564368595) (lf 3162371) (lf 15369453626))) (node (node (lf 10182981059645553156114) (lf 35737953542169) (lf 68725987057749) (lf 3162443)) (node (lf 10478164998020038606860) (lf 12953551008) (lf 129207851638955) (lf 3473789)) (node (lf 1384489) (lf 13758980237) (lf 7986896951) (lf 1335363)) (node (lf 106114751766673) (lf 122610110882003) (lf 3277077) (lf 14630469699))))) (node (node (node (node (node (lf 1335431) (lf 16912449603) (lf 1335431) (lf 1335431)) (lf 63225610018867) (lf 122609976631495) (lf 3522841)) (node (lf 954862087250813074) (lf 33539064422427) (lf 68725718556701) (lf 3457359)) (node (lf 103914386186389) (lf 614467) (lf 1071985919098699946) (lf 3408255)) (node (lf 7046832169) (lf 8707854109071898132620) (lf 1999064) (lf 786467))) (node (node (node (lf 900812294115631238) (lf 827488) (lf 900812294115631238) (lf 900812294115631238)) (lf 133603213631667) (lf 12691760790363645214744) (lf 3309861)) (node (lf 118209782145171) (lf 35738222026805) (lf 53332555800657) (lf 3490139)) (node (lf 106113677893777) (lf 1468220762355195970) (lf 1067481769849749676) (lf 15704653930)) (node (lf 129205167038635) (lf 63227757764691) (lf 68727329235005) (lf 14362722390))) (node (node (node (lf 114910844690577) (lf 138554169589866) (lf 114910844690577) (lf 114910844690577)) (lf 7852236853) (lf 67626072694811) (lf 3522871)) (node (lf 720660063086346376) (lf 106115557187765) (lf 1941733) (lf 3359083)) (node (lf 827433) (lf 15638077641) (lf 67627683307571) (lf 128653061865496)) (node (lf 11879686315) (lf 1089988771796639890) (lf 1056887) (lf 15369420854))) (node (node (lf 12013707411) (lf 11437512780695877238806) (lf 999920078253867162) (lf 3506497)) (node (lf 120407060603027) (lf 7084401006900703232156) (lf 15638012073) (lf 3539315)) (node (lf 100617059377319) (lf 5436448843) (lf 13724904574675183108148) (lf 133051376877596)) (node (lf 130853696299174) (lf 16443482325) (lf 3293443) (lf 12885450816)))) (node (node (node (node (lf 89070240874630) (lf 15369683030) (lf 89070240874630) (lf 89070240874630)) (lf 63225610002451) (lf 999917878962176198) (lf 3490077)) (node (lf 3691192343) (lf 11585104750433446281258) (lf 139103053766861) (lf 3277139)) (node (lf 121508719730843) (lf 696393) (lf 62129722712109) (lf 3539327)) (node (lf 15637749927) (lf 614471) (lf 8389615723) (lf 15704342563))) (node (node (node (lf 11476885643) (lf 16241279072) (lf 11476885643) (lf 11476885643)) (lf 8929061901273753084066) (lf 119311441666201) (lf 3162411)) (node (lf 963870385950048390) (lf 33539064504349) (lf 1585337444088873040) (lf 3375457)) (node (lf 105563922071696) (lf 14430036103) (lf 1958063) (lf 85772107743256)) (node (lf 129205167022219) (lf 63228026183699) (lf 114852675792889672121417788) (lf 1876142))) (node (node (lf 936845490254913676) (lf 12685058197) (lf 12765696388745191309338) (lf 3326265)) (node (lf 972865490711134344) (lf 103916399665309) (lf 15638225063) (lf 3539307)) (node (lf 1384611) (lf 1663051) (lf 111830139842387969061830706) (lf 10469269532)) (node (lf 12685025453) (lf 6241820755) (lf 1949918) (lf 138550679928886))) (node (node (lf 14161207443) (lf 12282282134) (lf 1810525) (lf 3195205)) (node (lf 120409073868947) (lf 1441187618913452080) (lf 13355992207901063921738) (lf 3252619)) (node (lf 12282306727) (lf 7315529805) (lf 16443662517) (lf 12214255651)) (node (lf 62126769446953) (lf 48934106488855) (lf 3482023) (lf 12885729344)))) (node (node (node (node (lf 13355901063) (lf 138552827412566) (lf 13355901063) (lf 13355901063)) (lf 92487031319405306755432466) (lf 999917878962077846) (lf 3440927)) (node (lf 5838659603) (lf 103916399648939) (lf 139103053652125) (lf 3473751)) (node (lf 8117414157133615939732) (lf 1679561) (lf 68727060930605) (lf 1425552)) (node (lf 1400875) (lf 7583965261) (lf 8255332443) (lf 16241279011))) (node (node (node (lf 112709673787531) (lf 917605) (lf 112709673787531) (lf 112709673787531)) (lf 1482805) (lf 977398781112287384) (lf 3178801)) (node (lf 10330428896601853558792) (lf 68723570860061) (lf 16309379299) (lf 3514795)) (node (lf 811043) (lf 5973286983) (lf 13577380161131920359472) (lf 100065759117336)) (node (lf 1417261) (lf 120410953392339) (lf 139104127525053) (lf 16912859260))) (node (node (lf 1543675923) (lf 1499191) (lf 122610379350171) (lf 3506491)) (node (lf 3959660571) (lf 139100906021021) (lf 130857454813350) (lf 3408241)) (node (lf 1482921) (lf 12175328519691929477186) (lf 134706483585203) (lf 105563585773596)) (node (lf 15906349229) (lf 5973385237) (lf 8657969249) (lf 119859250413626))) (node (node (lf 7748434236364146507923) (lf 35737953558569) (lf 53332555816989) (lf 3342661)) (node (lf 1286173) (lf 1441222253865271344) (lf 130307900334283) (lf 3375485)) (node (lf 11745419399) (lf 14027432139) (lf 16980549813) (lf 12885426211)) (node (lf 106114751783081) (lf 12618104419557713788950) (lf 3211529) (lf 133053792796736)))) (node (node (node (node (lf 92919001325703) (lf 128657491050586) (lf 92919001325703) (lf 92919001325703)) (lf 102816485367955) (lf 53332287348809) (lf 3178789)) (node (lf 118207768879251) (lf 103366643826842) (lf 1135028616763637916) (lf 3293529)) (node (lf 221207) (lf 1876181) (lf 139104127639725) (lf 14362476630)) (node (lf 102816082665643) (lf 62128917192781) (lf 8255135803) (lf 12215238710))) (node (node (node (lf 112711552966797) (lf 16912449637) (lf 112711552966797) (lf 112711552966797)) (lf 4094107701) (lf 51133398278171) (lf 3309875)) (node (lf 88520954929301) (lf 68723839311917) (lf 893029) (lf 3342691)) (node (lf 1859747) (lf 7047159881) (lf 65428794531891) (lf 119856968712216)) (node (lf 7315234859) (lf 120410953375891) (lf 139104060407996) (lf 117659958689846))) (node (node (lf 3422773267) (lf 11437233557518980268054) (lf 122610245066955) (lf 3375425)) (node (lf 6107127827) (lf 139101174472877) (lf 1908841) (lf 3539313)) (node (lf 1876149) (lf 119860459298954) (lf 133605831098546) (lf 10469769244)) (node (lf 131403519221931) (lf 14832804051) (lf 3187075) (lf 128655343566906))) (node (node (lf 86321931657363) (lf 35737953443865) (lf 53332555767837) (lf 3244363)) (node (lf 10478164998020038557708) (lf 106115489988768) (lf 1071986469458690250) (lf 3506557)) (node (lf 3288670247) (lf 14832771277) (lf 7986667575) (lf 14362001443)) (node (lf 106114751733905) (lf 119311441748167) (lf 3211543) (lf 786499))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc82427c39d0721 0x1c143094851868a 0x197a429c65f0c27 0x17cc33448558e0a) (w 0x215e069829e8cd3 0xc8242cc4b709a9 0x184c357442f885e 0x17d438185ca90b7)) (q (w 0x217e38286ae90bb 0x172c35787050e05 0x1942431c4af10c3 0xddc42846518e0a) (w 0x219638286d486ef 0x17cc30e48678e06 0x19c437786d08c3b 0x7a228dc3150a36))) (q (q (w 0x89c13646d18356 0x21ae0b9826e90d3 0x34c150486d8142 0x21c638685ca90df) (w 0x9b2439c2ab0ec9 0x16743eb48758116 0x8ac00748778b36 0x1bcc31d4879827a)) (q (w 0x8560a682150c3e 0xa2178c2ad05e1 0x142c41040118022 0x215e15288568c77) (w 0x21ee0e481cd0b75 0x135a43ec6510cbd 0x10c42c5487f82ea 0x220e2b5855c9103)))) (q (q (q (w 0x221637c86fb0d61 0x1ad2443c781001d 0x222e33388898d6e 0x1b6c343488d895a) (w 0x1a2635b86888d0f 0x12b2447c5ed0c85 0x1c14350489190b6 0x1f9244ac6af1127)) (q (w 0x194a44bc7d70b22 0x226630a86538df6 0x1faa44dc5d51061 0x3a44ec8190bb6) (w 0x224c37b47858f0a 0x22863ce800e913f 0x3a3bcc779001d 0x1dd400747898f12))) (q (q (w 0xc542f586768eeb 0x1c242e548a38c52 0x10ae215842e8e13 0x3a217c3bd081d) (w 0x19023c6c3210f1a 0x229632f86418e0a 0x80c14848a784ca 0x131c26485b89153)) (q (w 0x1a5637886949157 0x22be1fc88ad8c2e 0x185a349c7050d25 0x15fc3dd48b1911e) (w 0x1dc400748b38fd2 0x22d60d081e48ee3 0x1f3a45bc1f305fd 0x5d413848b98afe))))) (q (q (q (q (w 0x22f624783209177 0x1be245fc6930d5d 0x17c430d48c18df6 0x186e21885868be3) (w 0x53432586f50c41 0x230e0f981608c97 0x2316420879d0f6e 0x1eda463c58d0b59)) (q (w 0x582462c8c503ee 0xc523c0c80f0f02 0x13242dd48c98cda 0x1e740b048cb898e) (w 0x17ac314479d9082 0x90433b85eb829a 0x15ac2c34629862a 0x230e0fb88c2919b))) (q (q (w 0xb2417d81c70539 0x2346264855a919f 0xbc14e48d38986 0x222c17a48d5853e) (w 0x23660d581e291af 0x1fda46dc1ab0a05 0x156a46ec7e90af6 0x12dc28048df8ad6)) (q (w 0x238e0ba81e691c3 0x1abc472c7050d01 0x23a637d86a291cf 0x160a475c4b70abd) (w 0x4f413548ed8ad6 0x92413548ef8272 0x1f7c2cf881e91e3 0x23c4461487790ee)))) (q (q (q (w 0x136a461c8ef02ea 0x7a2477c1750a5e 0xaac3b448f382ea 0x215438148f5855a) (w 0x1f8a42ac5cb05ea 0x7a247bc7670556 0x3a47cc5cd0352 0x92c04448fb8eda)) (q (w 0x23fe248811491fb 0x24063af80d91031 0x240e26184c90ab1 0x1c32482c1a903c9) (w 0x86414e470d8d6e 0x13242c24907858e 0x8941364909898a 0x17bc36c490b813a))) (q (q (w 0xc428184b8921b 0x20c423d8818921f 0x75c28149118ebe 0x1c1436349138392) (w 0x1b8e37886e2922b 0xa7a016c02d0091 0x10ac2084917844a 0x2466101829c8823)) (q (w 0x246e179887d0521 0x187c48ec6f30bb9 0x1b8248fc14d0002 0x177400046e18df6) (w 0x1b1c27845dd8bbe 0x230436b45df8bea 0x24860e381b48d8f 0x196243ec87d0525)))))) (q (q (q (q (q (w 0x194437b45f38be6 0xbc01885068cb3 0x1a0643286809247 0x17be36c85ef0cc9) (w 0x1b662b082a50b79 0x98a432c48b1179 0x119a45ec2f3114a 0x1b6c365492581de)) (q (w 0x195627a86550d97 0x1b6e2df82510b71 0x249e0e481cf03c9 0x1b22494c20d0521) (w 0x14242df46c98df6 0x17cc147492b854a 0x17b43218260925b 0x190e379868c8bdb))) (q (q (w 0x1bcc33e468d8cda 0x24be16685bc8cfb 0x11b2498c50b0b5d 0x142c29a4933877a) (w 0x24de15b8756926b 0x160a49cc3e30641 0xd2c190493b8ac2 0x924173434b87ca)) (q (w 0x24ee26f893a927b 0x162a49fc4df0b15 0x1b2c27949418322 0x1cce399800e9287) (w 0x17d62fa86f70b5d 0xc54000891d0cd9 0x814105891e923b 0x53e0a7800e8417)))) (q (q (q (w 0xa8a4a2c22704e1 0xb241504947844e 0x228e451814c9293 0x252e18081cf05f9) (w 0xa424a6c3e50b71 0x176c3fc494f8be6 0xd0419849518ba6 0x235e46b84aa92a7)) (q (w 0x127624e831b093d 0x156224fc6b70db9 0x171445e495587ce 0x108425548bd8b92) (w 0x10b42c149578b8a 0x14ac470495989ce 0x48445683f691c3 0x7ec0f2495b8b92))) (q (q (w 0x48442d84aa92bb 0x11b41bc846692bf 0x258e048812092c3 0x9b24b2c2270abd) (w 0x1bec30a49678436 0x218643084aa92d3 0x172c22488e90e0d 0x25b62e9847512d7)) (q (w 0xa4a4b7c3511239 0x35c4b189719132 0x25d60eb85b892e7 0x119c232803106c1) (w 0x175416082f292ef 0x11242fa86a092f3 0x163c28584ee8beb 0x22fe45f84ae8d43))))) (q (q (q (q (w 0x384090497b87f2 0x25fe09282fc92fb 0x113c4be89690d45 0x36422746a381c2) (w 0x5824b4c59b06aa 0x5dc0b5800f0342 0x934128829c9303 0x216e42d84ae9307)) (q (w 0x113a4c2c0d70241 0x12aa4c3c59108ea 0x262e2268989912a 0x156a24fc49f0d69) (w 0x239c1c846b5844e 0x22c4131498d895e 0x263e15187a09163 0x14c242dc85b0241))) (q (q (w 0x22bc0904991873a 0x264e0ff8300915f 0x1d424cac39d0f65 0x1c3434c49978236) (w 0x12aa386c3f90b96 0x1c1c2e549998d62 0x267624288609337 0x1d424cfc56d0ab1)) (q (w 0x11d443049a185ae 0x2696165897e9347 0x1c1e37c86fb0e0d 0x19dc18a49a78b96) (w 0x26a606981208cef 0x268a4d5c4b7133d 0x1abc25649a38b22 0x1c0c42f84a8935b)))) (q (q (q (w 0x1a6635b869890bf 0x21e24d7c0990e19 0x240d849b1835e 0x17cc38749b3845a) (w 0x26de2e58295136b 0x26e635c866912f1 0x1c3c323c66b0c8d 0x104a4ddc5cb04c6)) (q (w 0x16aa4dec40f002e 0x12a2383c5cb0e0e 0x270629889bf893e 0x213c4e1c6810a61) (w 0x106c2c549c5873a 0x27261ce8534938f 0x26ca4e5c39d1381 0x135c00c816f1362))) (q (q (w 0x9340b084e509aa 0x14ac2ac855f0a0e 0xc841bd8521096e 0x26c63d7876d1356) (w 0xfd24d9c8950959 0x48245fc39d117e 0x219c2e549cd8132 0x1aec379866c90cf)) (q (w 0x14ac2e7466d862a 0x2746272858a939f 0x15bc190852102c1 0x27442c389d387c2) (w 0x240d8850693ab 0xc841e2837b0a42 0x135426f89ca93af 0x1bc43449cb880e))))))) (q (q (q (q (q (q (w 0x14ac25b83c513ae 0x275c1ee89d493af 0x272c3d3857f0f3e 0x1ebc3b6843908ea) (w 0x14ac25b89b10a12 0x13940b784d693af 0x15bc10e855a93b3 0x1e7c4ec816113b7)) (q (w 0x1e9c190857f0a42 0x1ebc3b683bd0776 0x276629584b71362 0x15ac19083dd0b0d) (w 0x106c4ea49dd8a3a 0x1edc3d589d713ab 0x273c4ec87a913ba 0x1ecc4d887af0eda))) (q (q (w 0x1be437d899893af 0x164423a85a90df3 0x19c633883149333 0x1edc28485611331) (w 0x26663d789b113ba 0xd3c4ecc9890891 0xc6c29481cd0a0e 0x156c03a89cb078a)) (q (w 0x12dc1d285091332 0x10e44e787b30a56 0x27743db84750b22 0x98a4ccc7af1362) (w 0x27544cc49cb8132 0x1eac3b687af1362 0x92c12489969333 0x274c0b084850ab6)))) (q (q (q (w 0x135426f84e51382 0xe9428488bf0646 0x27743db852b096e 0xe743b687af1362) (w 0x1eac290838513aa 0xeec22987a70642 0x26643d48461077a 0x1ebc3b689d7139e)) (q (w 0x16a245fc7b31362 0xcc24cbc5310d8e 0x266626a84d70032 0x27743db85d10f65) (w 0x22fe4d887af117e 0x16e24d8c0e10f41 0x1c144d649d38ad6 0x1644381c5cb0e06))) (q (q (w 0x8742ae470588ea 0x38422749ad8ade 0x19d633a831493ab 0x172a28dc1c50a35) (w 0x239c256485f90be 0x3644d087a093af 0x1a3418a49a181c2 0x1a9e35b86a68d1b)) (q (w 0x172a4eec0f108d9 0x26e425549b5936a 0x13fc019835e9373 0x26d414849df8a02) (w 0x11d42dc87b6936b 0xb2c14f49e188de 0xa5c0e481b093c7 0xa3c32c85ac93cb))))) (q (q (q (q (w 0xbec3d087a3055a 0x13940b081c7034e 0x15840cb87af0eda 0x5ea32cc24d0406) (w 0x100400789d10452 0x135426b89990032 0x1edc23a85910cb2 0xcc4f285590b7e)) (q (w 0x1eac3b688e10abe 0xc841ac87a906f2 0x12dc27f87af1356 0x14ac2e7852b117e) (w 0x174c2b587b68cb3 0x12dc2ac86590f56 0x9b400a826a8cb3 0x460c680108edb))) (q (q (w 0x8ca0c6c06711f9 0x4e40bd4233827a 0x15e6264857882f7 0x8c225cc13f0971) (w 0x4ec0d84231827a 0x6d609d81b48363 0x8d20d9c13b0365 0x4f41174235827a)) (q (w 0x8b609e822c845f 0x14a2293c4c70a4d 0x131c2924529898e 0x23f625189328a4b) (w 0x24821a5c4c90695 0x4cc0ce49218276 0x24ce2ed84ae833b 0xd5a193c305064d)))) (q (q (q (w 0x12f42704357860e 0x15a6260856889c3 0x85a2b3c4c10acd 0x4d41094217826a) (w 0xed618483b48427 0xeca1d8c3090761 0x4cc0cd43b38612 0x4c609881648337)) (q (w 0x12ca0b2c1370969 0x4d410a44b3826e 0x12d62c8896c842b 0x27124b6c13b1301) (w 0x167c35149818bae 0x243e09f890e8d47 0x17d24b7c30712dd 0x176c46b45f58b22))) (q (q (w 0x27062eb89c091af 0x24d7c57f135d 0x17a400045e78bce 0x17862f080008bd3) (w 0x22f1c5e30001 0x187c0a640018bca 0x187e310814c8bcb 0x532310c6230299)) (q (w 0x189c0a646238c4a 0x18963378314829b 0x172a18ac6730629 0x1c2c2e546278e1e) (w 0x183637d860c8b97 0x1812301c6f10c05 0x1adc30746058d6e 0x181e33586068c1f)))))) (q (q (q (q (q (w 0x1aea308c66b0c21 0x1bcc317466b8de6 0x178637a85e08c5f 0x189230fc6f50c3d) (w 0x1bbc2f146258dea 0x188637786208bc7 0x2337c6ef0ce1 0x1b4c31140018da6)) (q (w 0xc5636983148c47 0x179a338c6ad0d3d 0x1ab433a45e78d5a 0x17e632e85f88ce7) (w 0x18d2305c65d0c15 0x197432746358cba 0x17a632e85e88c9f 0x3a09cc139001d))) (q (q (w 0x4fc007415382a6 0x4ee09d800e827f 0x3a09ec13d001d 0x1df4007415182a2) (w 0x19d63cc800e8cbb 0x3a34fc795001d 0x1c0b0400f8f22 0x2e0058160800f)) (q (w 0x592006c00d02c1 0xc2c25941618616 0x58625d816082cb 0x12e20b2c4bb02c9) (w 0x175417844b38986 0x12e6017890e85e3 0x1c12356c5d31345 0x194c14846b78ba6)))) (q (q (q (w 0x1b4e30e897c8d77 0x1bbe00580070279 0x6ca378c2ab05e5 0x7240d946f3805e) (w 0x197a37ac2a3053e 0x219c29a46fb90ba 0xa1e14384f28e17 0x185231fc5e70c7d)) (q (w 0xf7c4aa46bb8d76 0x156c1f0855e8e1f 0x1e4636585ca8efb 0x1e563d887b30d42) (w 0x1e662de81d70a4d 0x2472487c2bf0bd5 0x17bc17a4955864a 0x11ec4b449a3855a))) (q (q (w 0x27964868534938b 0x1afa4f3c0750789 0x16ba4f4c1610bd2 0x1bec17b49eb854a) (w 0x3400388fa93db 0xe942ae49ef8016 0x9aa4f9c20313e3 0x27de2c289f5899e)) (q (w 0x1c2a4fcc2cd0b7d 0x2a447d470b8a16 0xcbc20c49fb814e 0x21c42f8812093fb) (w 0x28061d7896e93ff 0x17d628583550be9 0xe42501c6fb05e5 0x16f2340c5310d02))))) (q (q (q (q (w 0xb5c2de43e187c2 0x281e0e68528940b 0x24c1fb4a098a0e 0x16e428485309417) (w 0x283e1018874941b 0x23ea508c6730d85 0x284e20989bd00d6 0x119c035803111f5)) (q (w 0x285620989bd08ca 0x142c38343b7876e 0x219e4338530942f 0x16e250cc50b0a61) (w 0x286e2ba87998f32 0x119250ec5750b71 0x15842c34a1f869e 0xbdc2f785369443))) (q (q (w 0x36423d844c8bdf 0x464032808688f7 0x1ebc4f74a23823a 0x1a3634683b293df) (w 0x12a24b5c35512d5 0x22241fa84490712 0x266c438869511d2 0xc9c42743898e12)) (q (w 0x289e44484a8944b 0xe2242fc39d10bd 0x17a433d43898756 0x165c2248a25075e) (w 0x125424b8320944b 0x26843a885bf092b 0x11224d0c7af01b2 0x14ac1d284ff069e)))) (q (q (q (w 0x2532514c659096e 0x2684227494d87c6 0x12a435788931457 0x28be28585a8945b) (w 0x105c207806f0791 0x28ce126829e9463 0x135251ac3a50899 0xc9c1c84a378652)) (q (w 0x216629588589473 0x1124277806113d1 0x1abc4498915089e 0x28e24f4c3550952) (w 0x1a3c33c83b3061e 0x112403080010bc2 0x1abc4728893089e 0x12dc27f46798952))) (q (q (w 0x156251ec52b1477 0x156a51fc5710772 0xda41c84a418ae6 0x1741da4a4386da) (w 0x1a42522c3f507f2 0xfe402e83b50bd2 0xc52523c32507ea 0xe9434786590666)) (q (w 0x1e943d683f5148a 0xeec32c4a498f6a 0x27ba525c7af0642 0x1aac2444a4d85b2) (w 0x3ac47d44898cde 0x128c2328469077e 0x293e16c800a8d57 0x12a1abc3570721)))))))) (q (q (q (q (q (q (q (w 0x1cd4091842b06fa 0x17a420c808d0026 0xe6433b81210116 0x1e943d687af0726) (w 0x1d4423e84810ed6 0x284c38b84af090a 0x34c01880e711f6 0x11bc1de846508ce)) (q (w 0x4e24287510946 0x23ea215c0a913f9 0xdcc28d4a51877e 0x13ba28dc5310a6e) (w 0x2852529c37306d2 0x1b1250ac4a3077a 0xd645254a558bd6 0x296637c85ac94af))) (q (q (w 0xca442c8349081d 0x7240d84a5b8cb2 0x213c4328a1e94bb 0x128c20783230652) (w 0x3c41ae846a94bf 0x137c27c84d494c3 0x14242db85310542 0x2996316813094c7)) (q (w 0x22fc0e683170a51 0x14ac25b8a3b0a0e 0x5e419684dc94cf 0x14ac25b822911f6) (w 0x13741a184d6865b 0x29ae16682a094d3 0x235a536c5e714c9 0x12142554a6f8556)))) (q (q (q (w 0x28ec1bc89de94e3 0xcbc20b4a73896e 0xa84124823094eb 0x22440904a778546) (w 0x29ee07482a094f3 0x1cc1e34a7d835e 0xc8c26a4a7f88d2 0x14c4540c4b109be)) (q (w 0x294e1cb8a531486 0xa82541c2ad10a9 0x14542984a85834e 0xca45184397872e) (w 0xd842344a318632 0x2a26113826a950f 0x1382545c5eb0dd9 0x2a3e29a8a8d830e))) (q (q (w 0x2a46248848d0641 0x13fc2838383140d 0x1884318819c940f 0xd5c33e88c89527) (w 0x284650884e08cfb 0x61c19f847d0902 0x14c429a84ad095e 0x172c438890d1112)) (q (w 0x12b444285ae952b 0x5ea54bc485056e 0x6626b84d50032 0x1d4254cc41b095d) (w 0x66c1998a971522 0x13c4362863109c2 0x159429d85eb0c42 0x16a42d781870382))))) (q (q (q (q (w 0x1ebc28585310a6a 0x1abc48a876b0f5a 0x1ac446086b3121a 0x161a2b2c46f095a) (w 0x26542564a9b8836 0x21c4444846f153b 0x5e4107879e953f 0x1541d688fb0aa2)) (q (w 0x232433585dd02ca 0x10b421483208cd7 0x28de2718a369543 0x19aa53ac0a914e9) (w 0x138c1cb83210796 0x1ebc26a84dd09be 0x15ec3b587a50f5a 0x80c108898e8797))) (q (q (w 0x19ae2bd83ad0aa2 0x263e28a8a8f072d 0x2a3e23e841d0951 0x1774361898f1191) (w 0x12c427e866b0bce 0x213c19183250796 0xd3c231835906ba 0x13a43b587a50f5a)) (q (w 0xe7425187a70a56 0x13fc2848a948797 0x1522335c7a50f5a 0x12b44ff85a307da) (w 0x222438486e3095e 0x2434298857b10e2 0xfb649f857b0b96 0x11ac1d28a210a91)))) (q (q (q (w 0x19ac25883ed01a6 0x24344448a8f0796 0x172c43886e30d0e 0x1eac3d9839d0e12) (w 0x1e9c2bd852b0f6e 0x1ed43d489cf0946 0x13541a089988797 0x10d4219832087db)) (q (w 0x34c048885a8b47 0xf74219846b0e6a 0x2224257466b8836 0x2a8e1ce8862931f) (w 0x15ec1e5841b0f66 0x1ed44e784a30f4e 0x21421e5c7ab0f52 0x162a552c3e306fe))) (q (q (w 0x35c1494aa789c6 0x1ecc1ce87029553 0x1e9c2bd8a9e9557 0x1ed41e589cf0946) (w 0x11921e5c7a90f56 0x244c2df4a7f94fe 0x24fc28d4aad8a3e 0x12b425783d3083e)) (q (w 0x146e2d087a50f5a 0x22244e784a30f4e 0x13a42e58871121a 0x273a557c7b3073a) (w 0x15ec3d38ab18946 0x2abe3da8aaf1567 0x2acc55ac41b1545 0x1eac3da8aaf0f66)))))) (q (q (q (q (q (w 0x2a521e5c3cb0f52 0x103a557c7a50f5a 0xc84191835b14a2 0xd3c26f84e31302) (w 0x1ebc1db86ab0b16 0xab41794a518946 0x2ade0c38a109567 0x2ae62988535067e)) (q (w 0x12b42428a510ea1 0x128c2be879f14ea 0xe74557857b0f4e 0x14c2528c7b50f6e) (w 0x1acc4868abb927e 0x29463d9839d14a2 0xefc55ec0e708cd 0x128c355835b11f6))) (q (q (w 0x1ecc2858a508d57 0xab417a4a518f6e 0xffc50f898c957f 0x287e251841b0646) (w 0x16a4560c5610b09 0x5e43558751090a 0x2a8426f8a1f09b2 0x23043d3879f0a62)) (q (w 0x1ac42bd857d121a 0x1ebc2578a950d66 0x106c3db87a50f5a 0x29443d9850b073a) (w 0x1edc3d884b30f6a 0x29461e587ab0f52 0x213c3d083ef1309 0x29fc4f7834f05aa)))) (q (q (q (w 0x16fc24485750aee 0x14c4284850d0b72 0x1e943d684df09ca 0xf4c1ce87a90b42) (w 0x1ec42c587a7083e 0x25c2f44a958f56 0x27bc16a87a1130a 0x16fc24486770aee)) (q (w 0x1eb4284850d0b72 0xf4c2d0876b0f4a 0x14d45298ab69587 0x17344e88ac30a62) (w 0x1eb43d3841f152a 0x1a242f886d50f4a 0xf4c4cd86c910e2 0x1ecc1ce84af095a))) (q (q (w 0x1ec442e86af14a2 0x1e82529c7ab0796 0xb9416a87511552 0xa942a489ef09da) (w 0x16e42df85610aee 0x137c27285310a12 0x294c52f83a50b16 0x1a2442e86d50f5e)) (q (w 0x194c38486e310e2 0x29443d9839d1336 0x1ed43d483cb0f62 0xd6c50944ed8f56) (w 0x284e251846508ce 0x8e4108c211123d 0x19a42f982f30522 0x153c104821094a7))))) (q (q (q (q (w 0x846287884f09d6 0x29409680290091 0x1b9c1088323082e 0x7bc06b8a530d16) (w 0xb543d187170f42 0xa944f782df03aa 0x16e42df85610aee 0x14dc284850f03d6)) (q (w 0x1dac3d287ad0a62 0xa63a887ab073a 0x22c20b84d10b9d 0x1b7c3d0861d130a) (w 0xd6c234802901e2 0x284c1d283bf11f6 0x139419086ab0ea2 0xedc3d784df09c6))) (q (q (w 0x1ecc2c584a314ea 0x15ec2be87a70f3e 0xf2c3d887b509da 0x2a62014c7a914a2) (w 0x160450640a5873a 0x15dc2c241d589be 0xbd40f78a528423 0xb543d187a101ae)) (q (w 0x148c2df82a505be 0x1d4410889ef036e 0x13640bc816f0d56 0x1e7c5508a1f03aa) (w 0x24342bd857d0f4e 0x1abc359866910ba 0x1ecc1ce80a50d72 0x1dac3d287ad0f5e)))) (q (q (q (w 0x1ea43da8a510052 0xa61e584b30f56 0x1ecc2b2850b155d 0x1edc3d887b5132a) (w 0x1e9c5508aa6814b 0x21942478a9f0af6 0x1ebc1e58029014a 0xa63d587a90f6a)) (q (w 0x29628f82d50b7d 0xede2bb82d10b79 0xedc1e5c9d113dd 0x2a9c43244d1814a) (w 0x8c2268c7af09a2 0x13ae14e82a100e2 0x16643d084d10f51 0x16343db85950f62))) (q (q (w 0x21ba268c7b50052 0x2442c2885b0b66 0x19ac19084350e6a 0x1ebc28e84f709f2) (w 0x2944f784e50836 0x10c02644ed876e 0xd641ae83770696 0x264136879e8697)) (q (w 0xe941e383f700de 0x140c14c829708d6 0xbd40f587170696 0x1ae435786690d26) (w 0xb3416b87a31266 0x16e42df894d054a 0x1ecc1f6839d09da 0x106c3d7852b09ca))))))) (q (q (q (q (q (q (w 0x1e9c1db80a513de 0xdde048897a8697 0x140a1a5cab10695 0x298c4f78455034e) (w 0x1e7c108816f139e 0x14ac26d816304ce 0x24341fb89a90a8e 0x24430e86470d26)) (q (w 0x1e9c35c86af0d66 0x10b425487b30e6a 0x26541a084350692 0x106c1a5846f10ca) (w 0x1edc3d087b109a2 0x17242c685990b2a 0x1ed43d787ab0052 0x18bc0cd40298f52))) (q (q (w 0x1b8c2a4434b8bca 0xe7425644d18e12 0x13de48b88fa89db 0x5942a8805f12dd) (w 0xeac2bd85970ed6 0x1eb41a886730d7a 0x1a9c371844d0f4a 0x10744388709096a)) (q (w 0x15ec1d58389083e 0x11d427487b50b2e 0xd463d580290f6e 0x24342d4893b0a61) (w 0xe2635888c10d66 0x29c1528a7d11f5 0x14f420a88c70152 0x1e842be879f074a)))) (q (q (q (w 0x36407083230ea2 0x165c224844f109e 0x1abc44988e508ea 0x105225ac6b11182) (w 0x484226808b074a 0xb3c10c829e8a8f 0x1e840d389ef0a9f 0x34c06c80e10ea2)) (q (w 0x140c27f84cd0a8e 0x162c27284b5069e 0x187444983890a12 0x165c25686b90d5e) (w 0x15f43cf85cd08ea 0xa43d9839d0e0a 0x15e225ac7b50f6e 0x12d43d3456584a2))) (q (q (w 0xd463d589cf06a2 0x12d628f82e50b7d 0x1ecc1ce84e90a35 0x15ec42e86af0daa) (w 0x1eac3da80290b2e 0x15dc1e5451b86a2 0x11dc3a884b50b0e 0x142455d43cb88de)) (q (w 0x289422285468d57 0x1af62cb83330652 0xd3c27f84cd0b15 0x1af44d08547089e) (w 0x1874295876b0f4a 0x1abc44988e50d72 0x12b4359890d0d56 0x146c3d383cb0b2e))))) (q (q (q (q (w 0x1eac1ce87b50052 0x27ba266c3510f66 0x1e842818211034e 0x2684070834f09c6) (w 0x2744266844d0892 0x1acc449890d0d56 0xe741e584ad0d5e 0xa42cb852b0f66)) (q (w 0xd461a887ab0f6a 0x265a1e5c9a30a6d 0x1e541ce850b0a82 0x11d44b583550f66) (w 0x1ec43da80290b2e 0x245435044cd89be 0x14c44cb86d50a76 0x13343d9839d0a16))) (q (q (w 0xd543da859709be 0x133601484750f62 0x142c28dc3890959 0x165c3d9853b873a) (w 0xa423a87b10f6a 0x15061a887ab0f6e 0x151e17182e513dd 0x11bc23b87510b7e)) (q (w 0xeac19b8a248d57 0x1424355896b10be 0x1ecc1ce884f0a62 0xd543b587a509ca) (w 0x1b5426f85410f56 0x21c4353868910ba 0xa42cb83510f62 0x3840cd46ab8f6a)))) (q (q (q (w 0x34c15089b08d7b 0x13cc2a1819708a2 0x1b54449891509de 0xd542cb85090a62) (w 0x1ecc1ce87b50f62 0x11dc3a885470b7e 0x1b9e27284df08de 0xcdc47288931449)) (q (w 0x260429889c10daa 0x28aa382c39d06aa 0x1b9c38285091366 0x15ec27187b3073a) (w 0x1dac3d284df0d56 0x1ec41aa87b50b2e 0x15043d5802906a2 0x173451b43518b16))) (q (q (w 0x148c2df45419462 0x1b9e1d48a008d57 0x165c382c85f0f65 0x11d41a8841b0f6a) (w 0x8fc03e47958052 0x22c06c80bd0172 0x47c17680bc90df 0x231c15282fb0f46)) (q (w 0xe44512853d0676 0x1dac3d289870892 0x1ae4303857b0b2e 0x2304357889311ca) (w 0x11d41ce84a90d62 0x133c137491783d6 0x273c20184ff1277 0x243429b8917069e)))))) (q (q (q (q (q (w 0x12a44e086b30a12 0x133429587b3073a 0xa423a841b09be 0x10c439a857d0f3e) (w 0x1ed43ca857b0f4e 0xcec43744cd86a2 0x106446385fd1192 0xea41d780010bba)) (q (w 0x112419183a50a7a 0x224c4608391130e 0x1abc358860711ca 0x1e943d684a90d72) (w 0x1e9c23a85970ed6 0x29f427b433b8af6 0x1d443d088c7054a 0x36407080d30a7a))) (q (q (w 0x261c22484b302f2 0x173420084d509b6 0x15ec3d385970676 0x224c3da857d0f3e) (w 0x12a435888c10d5e 0x18c219dc41b08ea 0x145c0ce84f78bc6 0x151422285a9052a)) (q (w 0x1dac3d2853d075e 0x235a222c3550b2e 0x384226486f855a 0xd544e787b0922f) (w 0x5bc10c89ee929b 0x69c4fd826f04da 0x14244f5496b835e 0x140a4b7c5030542)))) (q (q (q (w 0x16a43d0850912d6 0x1e9c2cb853d088a 0xd3c2be879f0af6 0x11161aa87b10a56) (w 0x3843d0896b12dd 0x1eca3d0c52b01a6 0x1ec43d0844d088a 0x230419d834f06aa)) (q (w 0x1abc35885f31126 0x13344ca84a90d72 0x2a8421883650e6a 0x15ec2be87a70f3e) (w 0x165c3d784750f2a 0xd4420d87b50052 0x13d431986bc8677 0x11241d785430bce))) (q (q (w 0x1abc4498915089e 0x1e944e084a90a1e 0x11161ce85970ed6 0x14c4266c98f0db9) (w 0x151c2e185090a1f 0x111423784770ea2 0x1ecc1ce89cf0f62 0xa426f858109ca)) (q (w 0x1eac19d87b70836 0x11422a1c3510f6a 0x22c4498419074a 0x263442d86af0646) (w 0x26843d9839d095e 0x106c01485970a3a 0x1ebc550833b0f6e 0x1ed42bd87a7085a))))) (q (q (q (q (w 0xce451246bd86a2 0x1abc47288930722 0x1dac3d284a9088a 0xc8c4c644458af6) (w 0x1cd62a3816f09b2 0x5bc26c840504dd 0x1cd42df852313de 0x106c23784770ea2)) (q (w 0x1cd610887af1542 0x106c39a84450f65 0x15ec3d3857d0f3e 0x1af43d884b3132a) (w 0xcec3db80290a86 0x11161a887b50f56 0x75423783831459 0xe7425786b3121a))) (q (q (w 0x1ebc550841b0f66 0x12d43a84543885a 0x113a35ec46f08ee 0x1af42558735912a) (w 0x5bc28e89ef1342 0x84426a84db0966 0x11142e684010a86 0x1edc20d80290b2e)) (q (w 0x15f43cf87ab0676 0x1e9c21687af1542 0x11161a887b50af6 0x1322a1c029129a) (w 0x2ab40e381cb154a 0x136c008816f13de 0x100c38b893b0422 0x13fc28185430802)))) (q (q (q (w 0xd543d8852b0a3a 0x10b42188445069e 0x15f43d3879f1542 0xa43da87af0af6) (w 0x1eac19d87b706a2 0xa42cb8ab48023 0xa63d983510f6a 0x13520e5c01712a5)) (q (w 0x44014433b8802 0x1ac425440118f56 0x28a43d988e9073a 0xd6451e4029917e) (w 0xfb41ff865886a3 0x216425b852b0682 0x28a41ce89b287ff 0x172427187b3117e))) (q (q (w 0x161a222c7b708ea 0x111400845438ade 0xd3c4eb884e888b 0xe7442c8a670646) (w 0x4423a84450f66 0x295c53344458f6e 0x128c52d46bd89c6 0xf0c2af4795877a)) (q (w 0xd7447d832d0f43 0x135c4cc817914ce 0x15fc3cf84b70a56 0x1ea435e87950f4e) (w 0xcb600887ab088a 0xd2445f89e10051 0x15ac1ff841b0b92 0x22fc53989d28053))))))))) (q (q (q (q (q (q (q (q (w 0x160c222c52b09c6 0x15ac3d584390052 0x1e5643289d28053 0x21624a6c7af117e) (w 0x160a4b5c3410692 0x25344b5896f89c6 0xcb42b580290f52 0x265433c40298022)) (q (w 0xcb62e4876b0f4a 0x19e61ce850b1381 0x11d41ce850b13d1 0x1dac3d287b70f66) (w 0x17243d580110a72 0x261e20d80290f62 0x11dc2de85470ea1 0xcb4272854788de))) (q (q (w 0xd5429c83eb0b0a 0x442b5841b0f62 0x213c1f98448865b 0x12a435788e51126) (w 0x1ecc2a3839d0b92 0xcb43d3858509ca 0x4420d89870ad6 0xa43d883550f56)) (q (w 0x1ecc23a853a865b 0x23343db87b10b92 0xa43d58011065a 0x159c18784e0865b) (w 0x188c30f86e90d82 0x16bc0c382470382 0x243446085350b52 0x19e425486b30d62)))) (q (q (q (w 0x91e29c839d0a16 0x11921f9c08f0241 0x274a29dc38306f6 0x106c1234679891e) (w 0x17243b587ad0f66 0xa43d887b70022 0x14244e042478f56 0x21943d989d3073a)) (q (w 0x106c3d784df0692 0x91c2b586e98b0a 0x4419687a90f56 0x216c0458418848f) (w 0x119c069841b143e 0x261e1de89950946 0x23ec33580a1086d 0xd3c23580eb1276))) (q (q (w 0x156411484b10d42 0xd243d387ab0aba 0x19b40b0466b8b02 0x1a0435083250cdb) (w 0x5e413746818a16 0x263e47d893b8142 0x1e8c4bf82dd1499 0x19ac1ee84371266)) (q (w 0x1b5436e89151112 0x137c1a484e50a62 0x1e9c2bf879f0836 0x11bc2428751130e) (w 0x4419687a9048e 0x1ec428587ab073a 0x263c21b466b8052 0x119c18b80eb01ce))))) (q (q (q (q (w 0x11aa4bbc56d12ee 0xc5c00480e706c2 0x4524c7c437015a 0xc8447d803f01d6) (w 0x10d404e80c3018a 0x5bc0bc89ef131e 0xfb42aa826d04d6 0x16142b689770b9a)) (q (w 0x15fc3cf87af135a 0x12143a889870f4e 0xcb43d4824708de 0x19ac3d580110052) (w 0xc8421a80ac92ef 0x23ec075846906b6 0x1734136826b02f2 0x16142a9855707da))) (q (q (w 0x1ebc4bb83dd0786 0x261c3d3857f0f3e 0x91c23784850ea2 0x1eac008832d0f52) (w 0xd6e3db87b30cd6 0xef4251853b1541 0xe7426681d48a77 0x7562c2841b0f66)) (q (w 0x91c237835b0ad6 0x146a123c0110f56 0x142c1ce8a1508de 0x1ec42e487b30f6e) (w 0x137c510899686b7 0x19ae3d9850b073a 0x9ac00b855509b9 0x23ec0bc858704de)))) (q (q (q (w 0x11ac2e680eb01ce 0x1a041a7846f08ca 0x19ac24284810ea2 0x4429c87a50f5a) (w 0x222454786d5122a 0x137c28585310dba 0x23ea340c7b3073a 0x9b247dc0eb0eda)) (q (w 0x46c08c8087017e 0x155c2d582a511f6 0x1d4401f85870ac2 0x19ac4f7846f090a) (w 0x1b5c46084e50a86 0x138c1dd83210786 0x137c28585310f5e 0x4434087b3073a))) (q (q (w 0x19ae113829e817f 0x15fc3cf80bf0b15 0x1edc008835b0f4e 0x91c46685c90f62) (w 0x44014832d0f52 0x11d438240298f56 0x106c01487ab0b22 0x91e1ff8010817f)) (q (w 0x1abc2f8801310c1 0x1ec42c7885d10e2 0x1eac1de842d0cb2 0x2fc3d4841b0052) (w 0xd4452540138022 0x2862196c7a9117e 0x1b543d98351873a 0xcb43d8858f10ba)))))) (q (q (q (q (q (w 0xa43d584df0692 0x1572196c011017e 0x91a1adc56f0442 0x291c55b4247865a) (w 0x217c54785350902 0x1abc1ce850b06a2 0x21c434c885d0daa 0x1ec43d9832d8b1e)) (q (w 0x2fc00987a7048e 0x1dac3d287ad0f6e 0xa43d580110a72 0x11141ff40138836) (w 0x2fe21c80110026 0x1ea44a6834907fd 0x2fe0088013017e 0x13943d9854710bd))) (q (q (w 0x15ac20d80290f56 0x1ec42cd80110026 0x4c2b58585017e 0x14ec33c40bf8022) (w 0x1ba43d542479542 0x1ea400880130ad6 0x11bc0ea40bf817e 0x4c2b587ab017e)) (q (w 0xa455540138022 0x1edc3d584750b22 0x1abc54e87aa817f 0x1ea20eac02910ba) (w 0xc8c42c43ff8d7a 0xd4435e87b0888b 0x217436a87b70f56 0x4405f87a90052)))) (q (q (q (w 0x19ba29dc7b309be 0xd5c524867f083e 0x1e943d684e9088a 0x2ae419643578a72) (w 0xe741ab87b10a16 0x14e43b587a50f5a 0x1a64344885d0daa 0x120423e802910e2)) (q (w 0x28543d387ab0f6e 0x2fc3d481d508de 0x1ecc29d80130022 0x163c1ff87b08053) (w 0x2fc014858b0f6e 0x126a014c0110026 0x15ac4e985bb05ae 0x4c4668028817f))) (q (q (w 0x279c2ad40118022 0xb2417d40138ab2 0x7560bf88a28053 0xcb60f8861f0c71) (w 0x15242a8823d0ad1 0xd5e2108a0a847b 0xc821ffca1b0641 0xa7a29dc865143a)) (q (w 0x1526126854784a2 0x126a31cca9108d1 0x7bc2f546598632 0x8e410a466f83da) (w 0x137c0f58532842b 0x19fe2c2867985f6 0x159a340c12705f9 0x48235ec6730dd6))))) (q (q (q (q (w 0x159a223c3f7088e 0xee44cf46d79516 0x1c1611582a28dd3 0x2af2109c63d0425) (w 0xf741e447518786 0x1b9634c86e48ed7 0x16123d6c3810641 0x127c29b47af89ca)) (q (w 0x21661d583f68f63 0xa7a1fac3ab07e9 0x15dc2c3485f90f2 0x23ee2bb85bc917f) (w 0x1eae3d585d70f65 0x423d9c5f30525 0x7ac17d40118f56 0x16141f285788f57))) (q (q (w 0x25de1288584929b 0x16b24c3c19709e1 0x1bc09c498f9442 0x5dc0f3406f802a) (w 0x1f3c16b8752932b 0x1f224d0c47508ee 0x11d443749a38b36 0x26a60d482a090df)) (q (w 0x70c1b883d70c51 0x18a607e80fb0306 0x235a4d8c4851371 0xa8a4d9c2c1090a) (w 0x223455f49b98356 0x12dc283488d88ea 0x275e0cb81e49383 0x17a2498c58f1261)))) (q (q (q (w 0x90c2d649e181ba 0x27524f3c2bb05e6 0x225422549d58b3e 0x9f4179444b895a) (w 0x92415149e9854e 0x2c3b849eb8542 0xa824f7c7c7001a 0x11dc4c549fb81da)) (q (w 0x27be00389ee9317 0x28061f283dd0ab1 0xa82505c2d70b7d 0x12dc5004a0d8356) (w 0x28561ee83c49427 0x7a250cc2490b79 0x135a490c1e71242 0x88414e4a1b82d6))) (q (q (w 0x14041bd835e943b 0x164c5414a1f8a0e 0x27be3e389ee9443 0x45a512c22b053d) (w 0x176c4384a2981ca 0x2060408a289457 0x19608c80650239 0x282651d84b71411)) (q (w 0x284c1f683490641 0x156a514c4b70a56 0x78a516c2210ade 0xb1c4f74a3182d6) (w 0x1c414e4a3b8592 0x15ec42c4a478542 0x9e4218874090b3 0x292e43284669493))))))) (q (q (q (q (q (q (w 0x119a526c24d0461 0xbd2528c32107c6 0x229c17b487d90fa 0x294e036813c914f) (w 0x157c2ac824d0459 0x296e1de855e94af 0xef42ac824d0abd 0x297c116855e94bf)) (q (w 0x2a842c34a5f877a 0x299e0d48a7694c7 0x9ba528c96114a1 0xa7c3ea4a7582ea) (w 0x7a253ec2a5055a 0x229a541c13b0272 0x63c0bd48a784f2 0x1f0a0bdc4d509ba))) (q (q (w 0xca41904a499492 0x26fe4df89349517 0x16f42dd83830935 0x158420d8582951f) (w 0xc2c25d891e8b07 0xd241a18416952b 0x15962da8564882f 0x1064209832914a1)) (q (w 0xf1c1ef84688653 0xf84525441993ba 0xa3a18cc3190916 0x1ad21f0c2050562) (w 0xa5c116448b8ad6 0x16ec1bc82490a0a 0x141235ac51d0b72 0x16e42dd8459052e)))) (q (q (q (w 0xc841a4858488b3 0x156c2ac80750d6a 0x2fa282ca010ad6 0x57c263822d08b2) (w 0x1d435a8a010a0a 0x161c2b5855b0ab2 0xdec28340bf8ad6 0xe74287422d8a02)) (q (w 0x15fc1fb44598bae 0xb043af45058132 0xc4a9817a8a1f 0x35c3b241b18362) (w 0x35c3af46b58fc2 0x277635a84590fb2 0x202c2c985d1135d 0x294641687d91062))) (q (q (w 0x204c28288ad1399 0x137c4ee8a5108b2 0x1f2c22c87c2915b 0x137419188ad14a3) (w 0x6c40d6813d02ee 0x924110824b0236 0x148426f84e50dde 0xfb42638509070a)) (q (w 0x114c51e8a090a0e 0xff4009845f08c2 0xe9405f89cf0a56 0x106c2ad855900ea) (w 0x26420d8c5871402 0x24b431345218bae 0x66a456c593055a 0x7ec3fb492d89ee))))) (q (q (q (q (w 0x1c33a49918e56 0x1a504c83d0016 0x282254cc1f703e6 0x1bba54ec1f703e6) (w 0x1dd254fc1f703e6 0x1dd63ee800b000e 0x78a552c52f03c9 0x2c003813b0272)) (q (w 0x1dd600687749553 0xf22554c00d1551 0x1de21e4c45b07be 0x1fc4003800b001a) (w 0x5cc050827088b7 0xa8c0e4829e9557 0x2ad603a846c955f 0x135a55bca690661))) (q (q (w 0xb542754ab9896e 0x2af61c185269577 0x149a561c5bd0b76 0x68c4904ac5839a) (w 0x147c2804ac783d2 0x67c49382a09593 0x11d423b87689597 0x2b3e1aa8390959b)) (q (w 0x20d439381f50ddd 0x11b44b0836095a3 0x2b562968a1e95a7 0x209256bc52b09b5) (w 0x2b36566875d090a 0xbf256cc56b0b75 0x6ac55e4adb858e 0xa7255ec5bd0b76)))) (q (q (q (w 0x6ac56a4add85a2 0x1b4629686d095ab 0x24424f8c56113e1 0x1cc2ae4911959a) (w 0x5a40f34acd944a 0xe041a383a295bf 0x2b8600a81e68747 0xdfc571c8650935)) (q (w 0xa7a1bfc3e7092a 0x9341288983005e 0x27ee16b89fa95cb 0x16fa573c2cd05f5) (w 0x16ea1bfc5bb06fe 0x113a574c57705a2 0x3b42334aeb86aa 0x1744285886695db))) (q (q (w 0x2bbe17185bc90cf 0x16fa578c4e509ad 0xc407a4af388de 0x254444d87ec8063) (w 0x176c13c89ec81eb 0x155c03a82329137 0x9341354951849a 0x20ac210874695eb)) (q (w 0x1d2c210882e95ef 0x7cc16f82fa95f3 0x9ac036823295f7 0x14b42e74afd84de) (w 0x2c060d681e495ff 0xac581c3850081 0xae08b811d0b7e 0x644582c18f03cd)))))) (q (q (q (q (q (w 0x103c1a1858a960f 0x130c0b58aa89613 0xa840d48a529617 0x14bc2e74b0d853e) (w 0xc141928a10961f 0x15cc5774a11897a 0xd241a084da95df 0x2c4604180d08683)) (q (w 0x2c4e18b831b086d 0xf222b2c3e70ac9 0x128c21743c980e6 0x236e29688da885f) (w 0x24d255fc5d5157d 0xb3c04049358ba2 0x1bbe00686ee8103 0x24c21f0c59307c1))) (q (q (w 0x14bc51849318ba2 0x12e626184b89463 0x15021abc57f06ad 0x15ec1fa4541885a) (w 0x2a5609b8a9487eb 0x2c02276c5d709d9 0x176c1794b018a5a 0x2c262168b08962b)) (q (w 0x1af2346c3090d19 0x175c1a846bd8982 0xdde210837686a3 0xc62496c1331259) (w 0x17444cb4319863e 0x2a5e2c98a96932f 0x279a1e5c5d10795 0x17444df49e78baa)))) (q (q (q (w 0x2c5e2ed8860937f 0x11ea1c4c5d10711 0x17441cb447b8b22 0x2b361158acc872f) (w 0x29ca533c00914cd 0x174c54b4a738a56 0x22362ed888c952f 0x22b2510c5d51441)) (q (w 0x163c43348ad8baa 0x2c66251832890cf 0x17923bac7dd0ee9 0x2c6e2ee82bd04fe) (w 0x119a479c52f11e5 0xb6c17d4b1d88de 0x2c860b181e6963f 0xc744efc4c713bd))) (q (q (w 0x142c2784b238986 0x2c9e01781e4964b 0x9aa52aca5509c1 0x2cae10e8b2982ea) (w 0x14a6280822d0a51 0x2c596c00d1505 0x2a660f981f71532 0x202a55bcab709b9)) (q (w 0x2cbe417881910b2 0x13d2598c35508a1 0xe140214b3386aa 0xb241638aa88087) (w 0x2cde035829e966b 0x241c379c6f3053d 0x173a59cc2c702b6 0x73414e4b3b8946))))) (q (q (q (q (w 0xb0e161814c967b 0x4fa59fc19f03c9 0x130c003800b001a 0x2d0e10c86ee9683) (w 0xa25a2c00d0271 0x188c32d402983e6 0x2d1e0fb82fa8cb7 0x2ad60778ab5053d)) (q (w 0x142428588db0f91 0x6ac29681e49693 0x2d361de89bc9697 0x11a25a7c0d50bd1) (w 0x1b1c49a4b5181da 0xb4c5a146c79262 0x140a5a9c2a30542 0x2d5e1a78b558a56))) (q (q (w 0x9b25acc2270539 0x2d6e1138a89002a 0x5b45aecb4304d9 0xf8c2c34b5f802a) (w 0xd142c54b618aea 0x1b942a64b63868e 0x2d960b981e88dcb 0x14025b3c9270539)) (q (w 0x9b25b4c52903a6 0xe9458e4b6b814e 0x9bc0b78b42963b 0x5bc55b4b6d84da) (w 0x11344f885ac96df 0x25364a6858a93e3 0x25325b8c1f71461 0x6ac5b8494d89ca)))) (q (q (q (w 0x2dce106826296e3 0x1cca5bac2d1053d 0x1c3a2800b001a 0x25d42de47338e8a) (w 0x1534370899a8e8b 0x25d62e689948a9b 0x340058007001d 0x59c1374b77906a)) (q (w 0x2dee0cf8a4696f3 0x2df600680070275 0x1d725bfc21b04d5 0x15ac2c24b8181ae) (w 0x2e161aa88189707 0x1a8a5c0c0e11701 0xb3414e4b8786aa 0x2e2e0cb81e29713))) (q (q (w 0x1f7a5c6c07515a5 0x1cf25c7c5990b2a 0x1e225c8c099011e 0x2e4e005800d000e) (w 0x6d600181b503c9 0x1f525cac0d90ea9 0x1efa5cbc7390122 0x2e465c887370122)) (q (w 0x2822414c8291725 0xef41944a09801a 0xd2421743298946 0x26413243438686) (w 0x2e6606b83f29727 0x2d62564c1a71591 0x9e41794b9b834e 0x2e7e0ce828e973b)))))))) (q (q (q (q (q (q (q (w 0x9445728b370271 0x934135826d002a 0x2e862e8882c95cb 0x8344564ba39062) (w 0x2cbe34c8b2e974b 0x2e9e25180991015 0x20243ad84930b79 0x15fc40a4ba9902e)) (q (w 0x35c4da4bab8afa 0x2ebe0fd82fe975b 0x6ca5d8c2270ab9 0xbfa27dc52f09f6) (w 0x6ac0f241fd83fa 0x243e15d890e9767 0x13ca4fdc1ab13f5 0x19bc3764bb5832e))) (q (q (w 0x7d40fc8780976f 0x11f412186bc9773 0x24c42d582f30902 0x19da5ddc50b0b1e) (w 0x159a5dec48108fa 0x2bf25dbc243176e 0x19bc35f4bbf8a72 0x2f0e10f829e9783)) (q (w 0xe84298833f095d 0x137400b8ab6978b 0x2f260728886978f 0x1c2a5e5c4b71755) (w 0x19ec193470b8b1e 0x12143ad43278bd2 0xa941658931179b 0x204425b855a979f)))) (q (q (q (w 0x2bc60b58af097a3 0x1e045e9c52d096e 0x68c5e8856f17ab 0x2eac5d24bd19022) (w 0x1fa43df8bd1102a 0x1ecc3134ba5832e 0x1bdc5e28bba8f67 0x245433488890daa)) (q (w 0x142c27886cf0d9a 0x65c3fd88130baa 0x164c2ad84b11016 0x1f545d287e9055a) (w 0x285c4094bbb8a72 0x1fa415685d50b26 0x2eec3ea8ba50ac2 0x5845e082f0942f))) (q (q (w 0xa3c1f084f104b2 0x1bdc33485f3122a 0x204c28585ab0e02 0x20345dd8561142e) (w 0x17542c987bf0efe 0x2e940cb87e9055a 0x22b2178c5390faa 0x2eac10687d5032e)) (q (w 0x1fa43df82f1102a 0x158438342f18faa 0x238425b85090362 0x1fa415685d50b26) (w 0x25ac55343e19022 0x2f2c116877d0642 0x14b43df880f07c2 0x164c50143e19022))))) (q (q (q (q (w 0x2eac3f482ad0baa 0x18c45cf4a178f7e 0x17cc51081b90c42 0x1dfc4068627115a) (w 0x188615685d50b26 0x1fa450b827704e6 0x1efc40a820d1756 0x160c49943e187c2)) (q (w 0xd441ce85ab09be 0x160e2ea88130a16 0x199c460890d1112 0x202c17986610cca) (w 0x18c615685930baa 0x11625d2c0d308d5 0x16142c384df0836 0x7b452a85209777))) (q (q (w 0x243444482f5178a 0x1c0437e86ff0cd2 0x142c5dd85610b56 0x1dfc406880b1026) (w 0x9dc15685d50b26 0x1fa43df863104e6 0x1a3c1d843e187c2 0x152c2a886230ac6)) (q (w 0x1b840cc80dd01c2 0x164c4cd88ad136a 0x2a52318c2ad0baa 0x26d4318819901ba) (w 0x164c3bf880d115a 0x66610682ad0baa 0xbc63ea82f107c1 0x65c1f0c1eb03c9)))) (q (q (q (w 0x2572318c8ad1442 0x23a44f848ad832e 0x275c149495d9182 0x2eee16c897e93e3) (w 0xc025e0c1fb0e3d 0x49c1804bc5824a 0x79a5ebc71f17a3 0xb743c08bd982d6)) (q (w 0x2f6e17d85cd05b2 0x1f5406b875b1782 0x1abc2764bdd85e2 0x1c7c094830097bf) (w 0x1af25f0c1211722 0x16b41b7833d07b6 0x12ac2d784ad01f6 0x8145ed875b090a))) (q (q (w 0x194c46086af0522 0x2f8430a86130c1a 0x202c2e98bdd1782 0x164c3df87fb161e) (w 0x2f6e3ea82f10a72 0xbc45ebcbc117ad 0x2f6c3ea82b70eb6 0x27c62f989f097b7)) (q (w 0x2eec0fb81f30f01 0x58c0f04bc5978a 0x2f140cb8b9104ce 0x191c2f9875b051e) (w 0x174c4da862701ae 0x8345d585931016 0x1f545e087bf102a 0x2f865e082fa97bb)))))) (q (q (q (q (q (w 0xbc45ed8bdd054a 0x2f6e242870285e3 0x2f7628488e11021 0x160c4088bcb16d1) (w 0x2f2e313852f0b42 0x97c14781631715 0x197c32086510a5e 0x19a45e587be97c7)) (q (w 0x199448686611182 0xa3c0cb86671112 0x7ac17a865f0ca2 0x80c2c982ad0baa) (w 0x2f2e40587d505e2 0x160c29a819717b9 0x23044868889051e 0x198433286670ca2))) (q (q (w 0x17542c982f50cbe 0xa3a5eec39d055a 0x164c32f865113ae 0x160c5cf49d7855a) (w 0x194c460890d0d5e 0x164c30a86190c26 0x3742ee4583855a 0x18bc2c18121173f)) (q (w 0xbcc139825b0bca 0x2f740f681ef13ae 0x20343fd86311026 0x175410187bf0efe) (w 0x2f2c178852f055a 0x160e40587e90faa 0x9dc13981990c41 0x160c40a8bab142e)))) (q (q (q (w 0x1fa417882030f7e 0xcf448e41998faa 0x16b41b883db00ae 0x3ec09084ab095a) (w 0x17c444486f701fa 0xa4432b86510c1e 0x164c15b80d7090a 0x7ec5e840578ba6)) (q (w 0x38423a8a7887b7 0x2f5c3ad45838ba6 0x1f54178820300ae 0x6643fd880d0efe) (w 0xb943c041999016 0x20c12a42f185c6 0x18862b585bc84ab 0x205c17881911705))) (q (q (w 0x12b42848af28c5f 0x243444486318a6a 0x168a332c6650cce 0x161c56c85bd0706) (w 0x205c407862f0ad6 0x28d42ae49d78332 0x28d65828b82942f 0x66440b82f10a5e)) (q (w 0x188440b4af393ae 0x285a5e5c199160b 0x79250bc61511d2 0x28d4297878110f6) (w 0x2b642d8852f04aa 0x205c4eb8af31796 0xe7449942558332 0x22c06689d78836))))) (q (q (q (q (w 0x199c3098889130a 0x11417a880b0cbe 0x93c40982010bb2 0xaac0e782e702ae) (w 0x7ac3ea875b0fd2 0xe841eb891c946b 0x19941cf88d7012a 0x20343fd880b130a)) (q (w 0x3ec32f86130efe 0xbd4330860d01ae 0x188423782ab0bb2 0x1efc51a86659026) (w 0x1d6c3f48199102e 0x28d60f587d504aa 0x261404589d70195 0x222432f86131016))) (q (q (w 0xaac2ec82f50cce 0x73c173824f1026 0x9543ad8a3503d6 0x7ac33287d50fd2) (w 0x1fa40cc88170f7e 0x93e3ea82550eb6 0x2e0c12ac4cf03cd 0x66440b852f11be)) (q (w 0x275e4f886268ccb 0x19924f8c0950bb9 0x18bc310424f849e 0x184c4be88090926) (w 0x202c2ed82f70cbe 0x1efc0f58279102e 0x197c30983f28c5f 0xaac06b82ef0ccb)))) (q (q (q (w 0x9e40f5862f0eb6 0x2c1c5c1462f8f7e 0x66440b82f10a5e 0x38450b897c946b) (w 0x11bc24988090b3e 0x1f5451a856b0b7a 0x93c5c88199102e 0x2e644298b14942f)) (q (w 0x28d615582791016 0x1d6a579c5d91025 0x93c39e8a17146a 0x93e3f487bf0faa) (w 0x125250bc4e51705 0x215251ac5bd086a 0x2eac3f4880b0bb6 0x7ac3df88150b32))) (q (q (w 0x15a61e885689797 0x1c7a5ebc9f112f9 0x16fc0e9878103f2 0x17945eb8ba90aee) (w 0x17c433482f704ee 0x202c2ed8a2b0c4e 0x205c3bf880d0ff6 0x1efc40a85991756)) (q (w 0xaa415281eb01ee 0x28ae5e587e9054e 0x28c25d4c9d10f01 0x194c1478bcb832e) (w 0x8342cc8bab1336 0x16f25eecaf3102a 0x2a525eecbdd05e2 0x374147854b0372))))))) (q (q (q (q (q (q (w 0x194c370827704e6 0x266c42a8a03136a 0x8342cc8bab0fd2 0x2bcc2b087bf102a) (w 0x205c3f48a2b17ba 0x28ae3ea87bf0332 0xe7426f89c710c5 0x243428488130a42)) (q (w 0x16fc40585990b96 0xa943df8bab102a 0x1fa40cc881715e6 0x2a561278a2b0faa) (w 0x2eb25eec1cd0b7d 0x205410685991756 0x2eb63f482ab0f7e 0x1fa454a875b15e6))) (q (q (w 0xbc254ac7d5049e 0x28ac2b585bd142e 0x24f2178c199102e 0x15ac4e985bd03ae) (w 0x205c178875b175a 0x2bcc3ea8199152a 0x48c58142f18fd2 0x93408b811b0b86)) (q (w 0x24038806702b6 0x2c0a11ac235045e 0x45c08d812303b2 0x295c004807100ce) (w 0x16f42df855512a2 0xa94155875b046a 0x205c3ea8a9505e2 0x205211ac7e90332)))) (q (q (q (w 0x1f54101820d049e 0x18bc5d5424f8f7e 0xbbc32f864104c6 0x1cf413c8b9103d6) (w 0x2f8c5ce42ef8f7e 0x1efc5c88279117a 0xbbe1778af30e7a 0x1fa417782a51609)) (q (w 0x1f540cc824f046a 0x166457989ba85df 0x9e417788151756 0x1f5411a873d1722) (w 0x8d612787e90f7e 0x2541e683671239 0x275422684ab095a 0x1a9c177c88912fa))) (q (q (w 0x176c14886570be2 0xccc405859f01c2 0x1fec24984951012 0x11bc3bf880f101a) (w 0x67404a84f685e3 0x3f42ce81bd130a 0x19443068291051a 0x35c32f86610c26)) (q (w 0x1ae42cf894e837b 0x202c24784ab1012 0x15ac2c3841b0b46 0x2612146c46f101e) (w 0x70c2f284f793e2 0x195c30785f101fa 0xa3440a85990522 0xbd4179827704e6))))) (q (q (q (q (w 0x1efc3bf880d0ff6 0x2bcc06b846f0fd2 0x1fec178875b037a 0x11bc3f487bf0efe) (w 0x184c44982ee837b 0x3842cf865f0cce 0x12ac1d484268387 0x184c47486af089a)) (q (w 0x233440a8bd70c2a 0x10d42f2814d0ce2 0x1dfc40687fb04ee 0x167c19980b10f7e) (w 0xa363f485db01c2 0x2f5c2f281ef1025 0xbbe3bf880d0ff6 0x19cc31983550339))) (q (q (w 0x12ac25683cd06ce 0x1abc14a89d5089a 0x1854309865311d2 0x70c14682f705de) (w 0x202c2cf80e10bb6 0x124c24a88090666 0xaa415582a70eb6 0x203c40687fb037a)) (q (w 0x11bc3f487bf0efe 0xaa41e681d4837b 0xd9c226825f0956 0x1abc5ce89e905ee) (w 0x70c53c88e9111e 0x176c30a86170c26 0x167c070897d0d46 0x125440483331016)))) (q (q (q (w 0x203c40687fb0926 0x70e13c846f0efe 0x35c5cc88bd0d75 0x9e40e1875b0556) (w 0x8d40de873d1722 0x205c3df87d5049e 0x24a20dec7e90332 0x96414841c38b32)) (q (w 0x142429041d585e6 0x93e2cc8814846b 0x7cc3c082db11f5 0x2f4c40a425983ee) (w 0xa362ce85991022 0x35c40585d713ad 0x2eaa177c5cd0faa 0x2c3c14682ef142e))) (q (q (w 0xb7c17087810eb6 0x204c3df82a505b6 0x1f540cc881704b2 0x205c12c82fb037a) (w 0x232212cc1bd0332 0xf5c27b8371067a 0x3ec07e84ab095a 0x35c30785f11112)) (q (w 0x70c50b881481fb 0x1d6c06b80fd0cae 0xb6c16f82e10f02 0x1dfc40687fb054a) (w 0x204c2eb846f0f7e 0x205c0de82591016 0x29e207ec7d50332 0x3f417d4199873a)))))) (q (q (q (w 0x3f63d381bd1782 0x17920dec3ed13a1 0x15a42a84259973e 0x1bb40b2828d8a96) (w 0x2fe25b80be85df 0xbba178c8650b79 0x12cc26c42ef8d7e 0x3844ae437195ae)) (q (w 0x384454859308ea 0xd544ea43a98b26 0x189434e842687af 0x71c0e98502884f) (w 0xa3c02f821489ef 0x65c47942158526 0x5d41358203051e 0x176c17a865f0ca2))) (w 0x205c15685931016 0x238a2a8c0fd0faa 0x3f43d3855103d6 0x5518fd2))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220456510832658),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,1053922586415644778),(8,174),(9,9003105606939157643476),(12,8781695138456325701800),(20,106115422871725),(21,626464157735231702525732356240),(22,6494024117452704669832),(24,981896331680506002),(33,1067447680156934282),(43,309515236545801054768156917789),(50,8117414157133615882380),(55,116009685147786),(64,8117409665079062012051),(82,1139539913106481325),(95,139104530292918),(122,16913006721),(126,117660227911766),(152,19730333735),(156,91819019944070),(157,94018043199622),(158,98416089710726),(159,124804368777350),(166,14905419600110310195234),(167,92918531571846),(168,95117554827398),(169,99515601338502),(176,23757471843),(178,23757406307),(189,8781668101465398689926),(198,116560246309013),(204,4722875442960026255382),(205,163831125213227),(206,163834346438699),(216,1099011915513610422),(217,1053937981860438154),(218,71939720181063231424790663),(222,1071984269831356585),(225,11585073225236054728730),(229,119311374540951),(234,53175488824961708225838854920083005466),(254,869298093786661009),(261,247607957310063223078939590690),(264,16980443317),(265,14757656497436332810258),(266,427414925892076731037272061131940495179816),(267,11289920815357093109778),(278,1071985919098724522),(279,1089973376620331187),(280,1089971177462849682),(281,1089973376486105234),(282,1657454962584387681),(286,7545972485668694524207276902482002),(291,9335147001365508333783),(295,1089988765822926907),(298,1071984819653968047),(300,247607957310049708431498297371),(323,896305464665092210984210620443),(326,7545972485668694524207276902219826),(353,1000293334364073782189368819741),(375,8276139231400154659469378485387314),(376,9335151504965135564988),(394,14794739153262386675778),(396,9335052420825128337562),(403,3173164278888305803282),(404,8966144560948835467414),(406,33853612532238480413360162),(413,8781695138459077517527),(416,130856447975590),(417,1094502817254269129),(421,30225285546889652440727586),(424,13577366650333239771233),(427,12618009843415447429145),(429,133604757168309),(440,133056477839526),(443,38689980096166527024807961),(447,9335115476167445512380),(452,874050954341973183765798420560),(459,1657393389933232205),(465,15906709713),(468,8458542304514384256673518287552571),(472,12470404365078758055954),(473,12470512451469814947858),(474,12470512453668838203410),(475,139102986395829),(484,133055739748507),(485,37783101295536166142435376),(491,1558304301117038651),(493,106114617417873),(496,130853629149233),(502,1071984269831381206),(505,157233853972505),(506,12618090910408166268998),(511,9335106468968929001672),(520,564567761230167837053526679702),(523,1049460773398061206),(524,4908892835657731691631724427624587),(531,247614909629780805311978291224),(533,999917328870596743),(535,1094495120471548102),(546,133606435258439),(547,846837429605733070939257233430),(549,316941969902793787345656692762),(556,508966138500882520),(557,864790096045736000),(573,1558314196654506013),(580,2515266406971510306941989988876316),(581,1139544311555645623),(586,1139536064882999453),(590,138553297944732),(591,3023201),(601,16242262243),(602,1139539913106366621),(604,8929296118144344219787),(614,1661898637754171472),(616,38690127764710654143643730),(624,197919140020264),(629,8929070911221921120426),(630,193521630584924),(635,1071985917487882413),(637,1076485117055426698),(642,1540279456911474743),(647,702630267789516861),(653,4381317424822251246400265324822608),(656,1657386792527921249),(658,138554371817644),(659,130307833036972),(660,9298230999068712468650),(669,9335115476168116633800),(672,1089995369269092553),(673,16309223605),(675,1103484725191131290),(676,134702725243034),(678,38690127764710654143512626),(679,842273747780214938),(680,9298230987521558790230),(690,134706416558269),(691,1675403390463148084),(700,1135041812513849524),(705,4612122917624391098390),(721,125358889861273),(741,233105056022646),(750,213859441066002),(751,15237560103419438186538),(752,216058464321554),(753,218257487577106),(754,14315123789751604543522),(755,222655534088210),(756,224854557343762),(757,15089887040847405711394),(758,15532689965609489154086),(759,38689795660247138023440432),(760,3514655),(761,3547451),(762,316950433158366403938015133756),(764,3350793),(769,3449113),(770,3514649),(771,3547417),(773,3350811),(774,3416349),(775,3514653),(776,3547421),(777,3383583),(781,16376324249),(782,3547423),(783,14499591230488700059682),(784,139104530170044),(785,14794739135668052885538),(787,237503102533750),(788,25942769225122153660684405521167855167062856146970),(792,7464798320402966266646008768888880),(794,3350827),(796,68916963058801972490772634),(797,981853445559246938),(799,168779464327186),(800,3383607),(801,3187027),(803,3547447),(805,11548112178695171801122),(807,3350841),(808,3383611),(809,3416379),(810,11621998264422006079530),(812,995415378108162204),(813,11695686131284848214050),(814,80273610948675),(818,176475307458585),(820,3547457),(821,1094478076094898330),(822,34458075653734221088358466),(823,123616834470152191827386402),(825,14942313105852063088706),(826,1089951383434608754),(827,15052993570294320398402),(828,111229772456582323490398316),(830,55497419007053436558229601451265015874),(831,111230178284951945100533868),(832,106115489833105),(835,3481935),(836,3514703),(838,282280555275775397087943393298),(841,3383639),(842,3449175),(844,3514711),(847,80273610948720),(848,13356005721448725102666),(851,3514715),(853,1139531665762648237),(854,563014831117656152),(858,102265051283483),(859,563014831117656144),(862,35365286459720864111280180),(867,37783101309053563100954672),(868,3416427),(869,3481963),(872,129205167055014),(873,238050374803478),(875,289712427268365146958739079202),(876,139102985822269),(877,139104060407989),(880,3416435),(881,3449203),(882,103669890568996972283969586),(883,34760307072608531540148258),(884,133605831139541),(887,1026919683100868776),(888,11806492703664504242205),(889,70729097265498520043225259),(890,8633918497494601515146),(892,1715941833282650200),(893,176480207192182),(897,4722915986901880766544),(898,1094477525197996179),(899,38690238463190594489253948),(900,230906032767094),(901,38690238445173446596493360),(902,38690127764695259101577238),(903,133605831188693),(921,810742502202212376),(922,13023950805777125031962),(930,139104597278893),(936,8966117539901095518355),(949,1089990971155439762),(950,12282380423),(952,819735405792378934),(954,837768498281513018),(956,864771402066083904),(958,133605831123122),(960,963869287847886934),(962,981864992377716826),(964,80273610948704),(966,7822338331537795268742),(968,199569951375478),(970,9335147005764158841032),(972,1139544861848600780),(974,1135006073687965820),(976,1094498968963268755),(981,12953550897),(982,1067478470241165512),(983,1999017),(984,13023977838920633810992),(985,38690127764679864059510810),(1044,98967590600800),(1063,1504264404458881094),(1064,1026940026280878284),(1065,2629919),(1066,4722915986899733020720),(1067,102816283074587),(1068,12618090910408166268950),(1069,4722803380417380696086),(1070,227057742069878),(1071,8965964399367460831366),(1072,4722915986901880766552),(1073,4722915986901880733776),(1074,1139536064883155144),(1075,4612217505313006092368),(1076,133603213631638),(1077,100617059221639),(1078,100617059246215),(1079,37782510941183410327478320),(1080,235304079278198),(1081,702623118883528763),(1082,12282380311),(1083,128657491705979),(1084,1094477525801844870),(1085,139104596893867),(1086,316949524692902574562702868506),(1087,1071984269831102639),(1088,15571017881),(1089,139104530088114),(1090,3121505),(1091,963850593868234838),(1092,3514721),(1093,2892097),(1094,37782510941179012280967216),(1095,3449143),(1096,1292603468309823568),(1097,3383643),(1098,2892123),(1099,1135026965348048954),(1100,2580767),(1101,36876591366732486956941337),(1102,119859653386330),(1103,3121499),(1104,1134987379708313724),(1105,2028448957264014187371642338213922),(1106,2629943),(1107,316948315767060435887406129174),(1108,11585361489697134043162),(1109,16980418780),(1110,1071962825931497515),(1111,4353827965996116426774),(1112,10588962553855329320982),(1113,963875885588340800),(1114,1071953480082890891),(1115,869298093920985248),(1116,1135007169977966679),(1117,100617260753046),(1118,37176867300126197023129622),(1119,16980312245),(1120,3416445),(1121,8412584596255769239727),(1122,1135013221050491004),(1123,114852675792886374056296508),(1124,14315123807345938333762),(1125,16980418748),(1126,16980533464),(1127,106115422896301),(1128,133606032556210),(1129,16309330098),(1130,103366643826827),(1131,3579082729848245289008),(1132,8781708627814328426662),(1133,1062978718233223343),(1134,1089988770453708864),(1135,139104530219186),(1136,133606502391978),(1137,130854166069423),(1138,3383631),(1139,2892111),(1140,3416411),(1141,133606435078322),(1142,139104530268376),(1143,127556637876399),(1144,103916131229862),(1145,12282355882),(1146,1134992872366907451),(1147,8929061886975671803965),(1148,1004405532986228875),(1149,139102986404021),(1150,1094495120404332698),(1151,66196252509633430609363084),(1152,119857237196827),(1153,16309330130),(1154,1071959527463968907),(1155,869297544702107818),(1156,229),(1157,102816619372691),(1158,3481969),(1159,123617277192009961460531234),(1160,138553096110173),(1161,1071985917487980717),(1162,3383659),(1163,12765696388745191374907),(1164,103366643761203),(1165,316949524692902574563239804954),(1166,30226244885683271100547090),(1167,30225580694794831592177682),(1168,8781704123664878059658),(1169,1071985919098314891),(1170,8191345281055680061587),(1171,130854568714413),(1173,139102985756733),(1174,297269464196800530),(1175,1139544860908855483),(1176,14020088508102268911676),(1177,1585320401054597185),(1178,13577366650333239574576),(1179,7084252354570109820987),(1180,1026942225639637192),(1181,12282175623),(1183,1769577),(1184,14496964777),(1185,15680281961188467228714),(1186,1094477526070509718),(1187,1094477526070542490),(1188,869297544030929050),(1189,12953428128),(1190,138554706919593),(1192,134704335896755),(1193,119311374540934),(1194,247614305093047990156351782930),(1195,12987061823978179584025),(1196,134154848641193),(1197,4538295406734017249302),(1198,69290938346567771455082516362423664666),(1199,4722803382616940822550),(1200,999919527894032538),(1201,157236001456153),(1202,1094498968359362743),(1203,100617461874835),(1204,1558304301117038621),(1205,133606435135689),(1206,8412526041763226640530),(1207,16376332489),(1208,10588980570453130428442),(1209,36875447501963431344578585),(1210,122607359090823),(1211,15570804917),(1212,1441220604597829661),(1213,316948316947800696835816341526),(1214,157236270161942),(1215,106115489833113),(1216,4169450606599229489222),(1217,134702725243050),(1218,157234122432534),(1219,13356212891979453653090),(1220,1562819445952053336),(1221,316949525873633822813762854938),(1222,4722803380417381089350),(1223,114855922433359094091579452),(1224,1089968428347703360),(1225,106114214789265),(1226,130853696299143),(1227,309521886338996906153726410832),(1228,1071984269831356616),(1229,228707009511542),(1230,38690238463190593214021661),(1231,133605831123154),(1232,57128644878783260614418486),(1233,1053942376617959478),(1234,106115422724249),(1235,209465556025462),(1236,846779546028163211),(1237,133606435102930),(1238,133604757135541),(1239,4722915970408535081015),(1240,38690238350584107707596829),(1241,4612122915974116933661),(1242,38690127764679864059576346),(1243,38690127764679313699717146),(1244,1058448728716075162),(1245,38690127764677664767885334),(1246,999917878962176135),(1247,309519165923789313520106602544),(1248,1094505567106973866),(1249,12359895052267358584912),(1250,1558314197728321565),(1251,1900633),(1252,13577380161132188934192),(1253,11437512798288466075698),(1254,157236001693722),(1255,1925342),(1256,1769641),(1257,139104530301148),(1258,1558296054712582203),(1260,316949525873638328063060754506),(1261,133605830877365),(1262,6862891416342430941211),(1263,8781708650907428405452),(1264,1842008535437951003),(1265,869297544366366874),(1266,15680308985535077679152),(1267,114859759342613975515275317),(1268,11806492703664504217625),(1269,102816485294234),(1270,4722915986899732987952),(1271,819754099772031030),(1272,1751936542622105623),(1273,134156726722611),(1274,128108339847346),(1275,134155653800114),(1276,1139540462862344379),(1277,9335110967618539217053),(1278,999917328870326407),(1279,576527830431776790),(1280,133605831155925),(1281,4722915986899733020728),(1282,1139544860908806301),(1283,9298230999068712870090),(1284,8929251051358054056050),(1285,1139540462862295197),(1286,1058449279075868826),(1287,12281339927),(1288,3874208114831176294440),(1289,133606435135701),(1290,981904030141407378),(1291,16980533417),(1292,1139544860908757171),(1293,1071984269831037097),(1294,1094478076094881962),(1295,8781708649257623699594),(1296,563014828969910320),(1297,544757697290793403921059741836),(1298,1094478076094660755),(1299,15827882929327587393616),(1300,8966176091094164095180),(1302,133605830910133),(1303,940873120095352198418110701660),(1304,96768768688297),(1305,1103485275349622938),(1306,76473561128673290231193753),(1307,130857052070089),(1308,12323893262000872570952),(1309,7121294495598012334134),(1310,133606502392010),(1311,1139544311555875029),(1312,1139544311555596466),(1313,183624683593798),(1314,6937420967582946143708508993519686),(1315,103366643761299),(1316,8006855301971831169081),(1317,76472970805842434749694106),(1318,1103514961828012178),(1319,68915893012521213693763723),(1320,819714512789372982),(1321,98416425255046),(1322,31737992437986521172475938),(1323,8966135548799832473746),(1324,316950433490448332410279624764),(1325,1094498968963571890),(1326,851282595832750218),(1327,73450582456316567458594962),(1328,8670960626972128403595),(1329,134155721171148),(1330,27112308775),(1331,8929066404873044705419),(1332,130857051955366),(1333,1139516821147566234),(1334,297259568256532498),(1335,29319845722916825340444701),(1336,12987084357369814777885),(1337,1094504467595501786),(1338,12282355862),(1339,8929066404872709161106),(1340,4722803382616403951638),(1341,846779545692643467),(1342,64684099083895969310842941),(1343,73148203431966121018425546),(1344,130848930947143),(1345,1071952928380633222),(1346,1058449279075852442),(1347,70730351792736861997449354),(1348,133603213631654),(1349,1026938926769209543),(1350,197919140020273),(1351,9335151499467107565724),(1352,1026942225773822109),(1353,32040223802813787805122594),(1355,4612172460518827057181),(1356,8781677105915740168367),(1357,1998937),(1358,73147133340642768407642226),(1359,68915892971992665942253714),(1360,125358889951436),(1361,4722915986902954549336),(1362,11812593834),(1363,1769673),(1364,71939498793112749145948328),(1365,824256600088977543),(1366,9335124487215729164461),(1367,102816283992218),(1368,15772377303),(1369,11806492736650255753272),(1370,8191340768108727459987),(1371,1071980970490773638),(1372,1094505567107219622),(1373,76473487157030168680571050),(1374,76473560948512811589664939),(1375,1441220604597854256),(1376,1900661),(1377,1139544861848338604),(1378,130307833036971),(1379,8781487944835316105354),(1380,9335124487216131694765),(1381,1071959527396843674),(1382,1099011912359174291),(1383,1504261105521393734),(1384,579410346652172238706258886762),(1385,8634076146023963771018),(1386,8670987648018593210506),(1388,139104530301116),(1389,106115422920864),(1390,1139513522210095274),(1391,1071953480082858119),(1392,1071953480082710663),(1393,76472970801334986428973212),(1394,134702725259445),(1395,139101174456496),(1396,139104060137653),(1397,12765696396991595765786),(1398,8191345281055680061597),(1399,1139544311152943261),(1400,130857051742377),(1402,134702456807590),(1403,1053925882802675799),(1404,1089954680358510679),(1405,139101174358189),(1406,1089973376687440038),(1407,15772401839),(1408,129204428857483),(1411,130857521504425),(1412,122060220809417),(1413,71939461899624601726845095),(1414,6936818041062713122950),(1415,1818799),(1416,7969808679346547925128),(1417,119311374590104),(1418,1441205211435073592),(1419,4501537032073648996417),(1420,8412701704141543784598),(1421,16616688747295932750557157881045786642),(1422,999919524135018579),(1423,139101174407344),(1424,130853696299047),(1425,130857656164570),(1426,109412398910643651826434090),(1427,1071953480082743435),(1428,12282380463),(1429,133602945179823),(1430,589328374113175135754445209734),(1431,129666223359703027364331542),(1432,12765696396991528583194),(1433,13355992207350704070698),(1434,589328374592853540312551121064),(1435,846779546229465235),(1436,70729281732942006387622062),(1437,15973703895),(1438,1067456478330634413),(1439,1071959527463968941),(1440,124806650757288),(1441,8412557571359201657000),(1442,68915413320611904489603206),(1443,106115489980585),(1444,500184299868763656465291255862),(1445,129205167063215),(1446,8966117539351138852999),(1447,1842008533760188443),(1448,8191345281055143190685),(1449,68915671624569631903293594),(1450,129758144315562),(1451,129758144053323),(1452,1094478076094898346),(1453,133603213631623),(1454,8412557571358731862166),(1455,8412557571358731853959),(1456,16980353237),(1457,1712329),(1458,1071957328373563527),(1459,8781492450084345192618),(1460,9298230999068712509610),(1461,118209782366355),(1462,1026923531660001430),(1463,8781668110261558780038),(1464,1058452027854938281),(1465,93696104969681552993083414),(1466,1139513522210095258),(1467,1053941280395296874),(1468,100617059377302),(1469,846779546028318867),(1470,8412526040113959207050),(1471,100617462005907),(1472,119857236893723),(1473,16980533480),(1474,119853948862539),(1475,481935743770910742),(1476,1139516821147631786),(1477,1071953480082833451),(1478,70730351788211268782022794),(1479,128655343706227),(1480,117659959230487),(1481,11437512798288466075686),(1482,837755298705260571),(1483,963872585039691799),(1484,1288061932712206361),(1485,8966176069101918019757),(1486,11806492703664571342873),(1487,1751936542890541083),(1488,8658067552),(1489,16912490592),(1490,990912328639266843),(1491,1004423119869763607),(1492,972895179337203798),(1493,133055269232695),(1495,869298093920878737),(1496,1099011913835569335),(1497,1071985916481241263),(1498,13356212891979453653066),(1499,2373324208112046637570628149190690),(1500,7896017208799139078230),(1501,106115020071065),(1502,123315045737123898500644930),(1503,837770148085809267),(1504,963876435009069142),(1505,846779546430816403),(1506,7896075754493575372886),(1507,1071980970490773655),(1508,64684431138816591129526358),(1509,96768768679979),(1510,7895909093815544946774),(1511,63142670713340669229180433065040420950),(1512,106114684526737),(1513,133606434791593),(1514,73450914475172653901906006),(1516,130853696299177),(1517,38690238463190593213956125),(1518,1139531664621674667),(1519,226506979418204),(1520,963876435747266646)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2156505,get4 s2156505 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2156505 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15462a8852f0f4d 0xde42b4cb0106bd 0x2b644e981cf08aa 0x2f5428f81a30a06) (w 0x2b8a2e1c5cf1656 0x16f428e8b61092a 0x15dc12484e30b76 0x2ca42e18afd0422)) (q (w 0x170e07e880f02ea 0x1c7a312c41b127d 0x2f1a317cb2b1772 0x29d4471862f0966) (w 0x3f43d385c302ea 0x9406645518aa2 0x12dc10e8a408b87 0x19c61ce84ae8c5f))) (q (q (w 0x14da34ec41b13a1 0x10d42c546a3873a 0x14bc2a846bb89c6 0x24a649f85368aa3) (w 0x2bf22a8c5510f4d 0x164440f493d82ce 0x1634411494f8b1e 0x18fe31f821693af)) (q (w 0x29ea515c17303cd 0xe743944a418352 0xa8c0e482e894f7 0x182407142e9853e) (w 0x73415045e38bc6 0x16444ae460983ae 0x38c305869092bb 0xfea071c061076a)))) (q (q (q (w 0x42305c3050612 0x79c0084a958356 0x18fa56bc1eb02c6 0x4202fc13500be) (w 0x22c44e6463f833e 0x15fc38c48b18132 0xb1632d82c495c7 0x4221ec43d12b5)) (q (w 0x16442d6465b94ea 0x12dc116495b88ea 0x2bce0fa81e4845b 0x275a580c0f10949) (w 0x79400849d78b22 0x163c2c688449607 0x2eb61ce8848960b 0x425dcc39d1095))) (q (q (w 0x9cc2f24bd5924e 0x2f8e565801097af 0x25ea5f2ca950545 0x2f9e192841f0732) (w 0x24725f4c8e91335 0x21825f5c395083a 0xe645f54bed8836 0x175c4254beb812e)) (q (w 0x12143964bef8ba6 0xd340134bf18e26 0x20942cb884c869b 0x3644af49d793ae) (w 0x2fce2c7882a92bf 0x136a5fac58107d9 0x163c3e74bf789ca 0x2fee094872297f3))))) (q (q (q (q (w 0x2ff613c80931179 0x16141f18349086d 0x139c1904bff8b0e 0x300e0cf8af29803) (w 0x532602c39d0e91 0x59c0f34c0784fe 0x2c5be4c0983f2 0x302e2b5801296fb)) (q (w 0x3036006800b01e5 0x303e2cb859b1089 0x304616a82d11051 0x257a59ec2d51679) (w 0x10fc1fb495f88ee 0x21c443089ff0d32 0x304e2cd882a887f 0xa723d7c7af0ddd))) (q (q (w 0x115c14f46f38de6 0x20f45044c158b7e 0x2a1616a8a849413 0x1fd234ec69d095d) (w 0x20b22edc5db0bae 0x305e2ed87ed0bb2 0x189629b8625095d 0x2c60cc13904d5)) (q (w 0xe743fa4c1b800e 0xc7c24d88aa983b 0x165441a431f863a 0x13b424f8520983f) (w 0xe743d884ec893f 0x1cb423a87208f63 0x308e1f4818c9843 0x30963b282c11095)))) (q (q (q (w 0xa8a519c2cf1465 0x2052613c6ef16fa 0x30341514c298b1a 0x11fc33b4c0d96fa) (w 0x167c4ff4c2b8906 0x164c4124c2d81c2 0x30c60b78afc985f 0x30ce35784ed0fc1)) (q (w 0x30d640480990f81 0x30de14e8b3d16f9 0x161a61cc56f0f39 0x110c21e4a339466) (w 0x110e15e85e4887b 0x1abc30e8693088d 0x10f425544478d72 0xd9c227443d888e))) (q (q (w 0x11cc4cd870311d2 0x207c2ca882286cf 0x6941504447981e 0x2f260748bc89877) (w 0x46261ec3930095 0x140794c3f8072 0x69c28040f38006 0x2dd2304c5cd0c12)) (q (w 0x3032620c00b1686 0xe4c0294c0d8dde 0x30ee1698c3a9887 0x309a622c90f1779) (w 0x1bba623c2d105aa 0x164c3f04c49849a 0xb9461f4c4b9096 0x313e4e88b40989b)))))) (q (q (q (q (q (w 0x1aae17284970d55 0x306260dc6ef1835 0x167c6174c19827a 0x26e2ff809a985f) (w 0x184c329865f03a9 0xb9456c41d58c2a 0x10c446645ff8a3e 0x314e12185aa98a3)) (q (w 0x69c28f835f0a05 0x315625185cd0d56 0x315e2be820d1369 0x113250fc5cd143d) (w 0x210a373c44f0dce 0x211a62cc84b0b1e 0x316e4a788250b36 0x3176421859b1041))) (q (q (w 0x13b262fc221053d 0xb3c3c0488b9116 0x22e645c881698c3 0x2c003800d0d3d) (w 0x20dc40188a298c7 0x11d440f48a38f26 0x74c0244c65908e 0x31a60eb850098cf)) (q (w 0xa02564c5cd1591 0x11bc235464b8c96 0x15bc2c24c6b869e 0x31be1d3891c98db) (w 0x16fa638c5550b09 0x118c1514c7388aa 0x31de23b896898eb 0x2df263cc89f0b51)))) (q (q (q (w 0x15f433a4c7b838e 0x27bc003800b001a 0x31fe1db84ea98fb 0x2e3c3f1859d1089) (w 0x20542ca8810971f 0x320e2ca88469903 0x32164cd88e918ed 0x321e16f82db1681)) (q (w 0x2b0a644c41b1199 0x3052645c15b05b6 0x156a60ac8cb186e 0x1f7a61bc24904a2) (w 0x163c3f24c8d8b26 0x16743e44c8f8b3a 0x128c3c04c918f72 0x1b7c49a4c0d981a))) (q (q (w 0x32565c18afc9927 0x315a60dc00d1835 0x30bc44b4c578b32 0x1dd42c9879c912f) (w 0x16642c9884c985f 0x1f942c687e2992f 0x4a44c94c97992e 0x56c2b98ac29327)) (q (w 0x326e5ff85bc9933 0x32762cb859f0fc5 0x32743eb85991045 0x1cfc2cb874a993b) (w 0x173419d89d0993f 0x10fc210843c8677 0x1e1221ec4210122 0x10fe006800b000e))))) (q (q (q (q (w 0x32560b784e51929 0x2baa41cc83918c5 0x207421f4aeb8b36 0x318e20d88be887f) (w 0x28f2650cb7d1711 0x205a51ec9c1039a 0x2f3648884a3179a 0x328e42584850ec9)) (q (w 0x32963a68421102d 0x2f42653c9091835 0x5bc5444bd183fe 0x2e600d80b89953) (w 0x7f2655c9090ddd 0x323c64641fd824e 0xb7416c843e991b 0x1a061708680995b))) (q (q (w 0x1f82657c6ef11bd 0x2132658c8430b3a 0x211a582cb051906 0x30c2641cc8f191a) (w 0x74408d4c3182ae 0x7f20e8c2dd05f6 0x38441241fd85ba 0x38438d4c8d8fca)) (q (w 0x29c054813e991f 0x293e16e8a4e9967 0xe7c1d084230ced 0x2ce610c8b38996b) (w 0x2d124a6c1571299 0x254a5a2c00b000e 0x1f5a65bc017080a 0x2744b34cb981b2)))) (q (q (q (w 0x26144be875c92cf 0x93e12787d49977 0x32f60b7819109ad 0x205a65fc58d0f39) (w 0x10844094cc18b1a 0x24c44104cc38e92 0x2bde57b8810998b 0x1f5639c84210fa9)) (q (w 0x331e39784210eb5 0x7640214cc9890a 0x2d362518b4c8087 0x30ea4e0c52b1381) (w 0x14ac51e4c3b81d2 0x21fe297887e947b 0xcea515c5cd1455 0x1b459b433b89ca))) (q (q (w 0x2e4e2bf8b92966f 0x238a5b9c57d16e5 0x17340f34ccb8a5e 0x272e2bf89ca999b) (w 0x295262acc3b18a9 0x4cc1a54a55897a 0x2c2e2978b0a8697 0x26c2105c1350415)) (q (w 0x165c37349b18ba6 0x333e25b85588dcf 0x1ec24adc5d312b5 0x15fc45847b18bae) (w 0x32560ab8c949163 0xea2385c5d10e15 0xc6c54343a98ba6 0x2a1e56983c707be))))))) (q (q (q (q (q (q (w 0x3282668c1cd16f9 0x36c4c54ca18dde 0x334e285882a9317 0x335639585990e35) (w 0x335e3a585990e71 0x282266cc0911309 0x20a266dc2c9058e 0x182c3fd42d985b2)) (q (w 0x3376112813c8c17 0x1d92109c0010425 0x140266fc74919b2 0x337c3f04ce18a5a) (w 0xb7445b4cdf9026 0x338e2c6884a916f 0x792672c1970525 0x55c49e4ce78346))) (q (q (w 0x33a60f982fa927b 0xa42675c3bd08c9 0x33be15b8ced81ae 0x33c63ba85991411) (w 0x33ce3ec8599105d 0xc0267ac5990fc1 0x16744154cf783ee 0x22545754cf98fb2)) (q (w 0x33ee06d847709da 0x2d0c13581dd0539 0x11d437c895a99fb 0xa8416a8c408df3) (w 0x34062cd87ea99ff 0x69667f81a51881 0xa8414f82250275 0x307e60f883c9883)))) (q (q (q (w 0x1572626c1231899 0x48c08943b98772 0x1fcc2ca87f699ff 0x1fcc59887ea9a07) (w 0x314e62982f29663 0x3223d0c2290f41 0x2420c4d05825e 0x26a462044198066)) (q (w 0x310420c82a09353 0x28661268a188833 0x1d5a614cc29102d 0x157a620c7f9090a) (w 0x1262683c07100e6 0xf741904d098e1e 0x31be1d68c6e9a17 0x343632982ad0751))) (q (q (w 0xa8a687c0a70651 0x15c41dc4d118352 0x2a6445a800a8773 0x22d61df89248ae3) (w 0x2e2a492c08f0e8d 0x22c4fe4b8b83d6 0x345616089309a27 0x205a217ca8b085d)) (q (w 0x1d6c40888131a2a 0x21e03480869517 0x345e26184c709fd 0x34664238aeb1049) (w 0x1134662ccc5103d 0x346e46088e91a32 0x130434781830c45 0xecc55f89e70372))))) (q (q (q (q (w 0xece17985ad07a2 0x23c5c34d1d80c6 0x275444f89309a3f 0x20644158b85055a) (w 0xe2244fc7ed105a 0x42690c4ed0a16 0x1b2c39184f3115a 0x2e1428589d50d4a)) (q (w 0x22b641688191056 0x21bc3fa839d137d 0xf4428986d690df 0x16bc0c18793106e) (w 0x279c559893112b6 0x142c14343d1855a 0x21bc1e887f51262 0x19a457583550892))) (q (q (w 0x1abc48a88930d72 0xf4625586b11182 0x21be3f582ad1989 0x21bc1ce8a270dfd) (w 0x1741d94a279042 0x25f448b82ad0526 0xf443c787f301c2 0x18742f988931182)) (q (w 0x1ae435786b10cd2 0x208202eca270956 0xa1c57543b387ae 0xa1e48a889306aa) (w 0x49c53d87ab1269 0x446359890d0222 0x277a1ebc6651739 0x22a44ae46658986)))) (q (q (q (w 0x12dc1c18d088f57 0x19443d548a994e6 0x2b3a328c65f0cc2 0x1bdc20788e50646) (w 0xe742fa8931074a 0x17d619f8a54881f 0x346c1498d1d0521 0x13b435c86b10be6)) (q (w 0x13b44428283112e 0x1a361cc868c8cc3 0x224c4448449095a 0x1b5a3d5c65f0cce) (w 0x2acc55f89e70306 0xd541e883d50f56 0x16bc2d685110a26 0xf341ca868c87ab))) (q (q (w 0x224c4448449095a 0xf441ea86f70dfe 0x61c2fa43d186aa 0x1b5449a84a906a2) (w 0x142c143839d0d5e 0x1ddc3fa87f30fda 0x61e15682b1056a 0xf442f9805b0521)) (q (w 0x3434354861512fa 0x1e4c41b83b301c2 0x103c143c7f50a72 0x194433042b187d6) (w 0x1e3c42187f301c2 0xece14188970a72 0x2b3c2778a8106a1 0x1bf44728915121a)))))) (q (q (q (q (q (w 0x24c4285839d0dee 0x173414383d186aa 0x61c44f83b30562 0x225c23783eb1152) (w 0x31e457541878506 0x17543fa42878a16 0x420c3c1870ba2 0x2bac39342b1961e)) (q (w 0x12b4357889301c2 0xece09388ad14f6 0xf565bb82871071 0x3841ea82dd05f9) (w 0x161c2b0856f0766 0x127445482b10b9a 0xa0c44b846f13a2 0x174c5d04187830e))) (q (q (w 0x13b20c3c18705bb 0x348440f43d59112 0xa0c44b846f1152 0x61c4108819073a) (w 0x103e4498bde830f 0x20c407088a91a32 0x11bc0c388251096 0x17602e889e830f)) (q (w 0xbfa288ccd31059 0x44415289bf03d6 0x23044108cc5073a 0x44640f84ab0d62) (w 0x2d0217fc39d1041 0x4945dd88b719ee 0x14e407a805c8beb 0x22b202ec283112e)))) (q (q (q (w 0xd5435040f58b9a 0xa0c44b83b28ca3 0x210c68f87ca8767 0xa9417e46618e92) (w 0x1ae435885f30752 0xecc330839d0952 0xa0c44b80f50b9a 0x44440c40f58cb6)) (q (w 0x127420180f508de 0xfac237841b00ba 0xb740c382b10862 0x26244ea405d9152) (w 0x2094423835508de 0x20c4454841b17de 0x135202ec18700ba 0x130c2628903080e))) (q (q (w 0x28fc24d40f58b9a 0x44653984b70706 0x245a0c3c3170cb1 0x148441042dd8b3e) (w 0xece466805c8753 0x12a62cf80e10521 0x1fd232cc127175d 0xff4587466190e6)) (q (w 0x4414882030aba 0x36c57586a90be6 0x21dc2b5882b0ebe 0x176c255468d8506) (w 0x12a44f9844c8bb7 0x224c35c85f301c2 0x21dc20d85db0d5e 0x2a3c152868d0506))))) (q (q (q (q (w 0x1741d9856b07c6 0x1ebc44144a988de 0xb7c0088b0f07fa 0x126c18e84a91916) (w 0x1742b583e3151e 0x332c008449b8766 0x2c5413c87c10953 0x12ac0f586b90cd2)) (q (w 0x11bc3f5889d11ae 0xf8c54782a50836 0x10c439f805d0ad6 0x176e1d9849b1032) (w 0x322c16f8a17087d 0xf8c547849b0bb6 0x126e02e856b0766 0x126c2edc9090929))) (q (q (w 0x126e1d9842d00ba 0x1a3624d811100b9 0x1994354c52d0021 0x126c3468497092a) (w 0x17602e83b3085a 0xece3b48969108d 0x126e110819f0ddd 0xa7a332ca4110bd)) (q (w 0x251224dc2a10936 0x4fa346c1790152 0x290433286fd81ca 0x1eae1ce88428dff) (w 0x66a1eac3d50d99 0x13cc0b086bf0c6a 0x142c15f83d50d42 0x1f843ec835507a2)))) (q (q (q (w 0x14bc3ef87e50fa2 0x7a40cf8b408337 0xcbc0bb84db09ca 0x313a366c52f0c6b) (w 0xd6c36686ff05a6 0x1ebe27688428d9b 0x154e36685530b0d 0x1bfa366c19f03d1)) (q (w 0x2fda31ac52f0c6a 0x18d237fc52f02d6 0xd6c37f8b4105a6 0x2c3c2a983fd0802) (w 0x154e23785390336 0x14bc197817709b9 0x39409d829c8c6b 0x396520866510f2))) (q (q (w 0x309c332c52f15e1 0x18d4072810f05a6 0x1c3c5168499063a 0x14e4237819b0aa6) (w 0x43e24e8c5b00ba 0x1bf20cdc3d50ca1 0x43c00843d581d2 0x12662888830821f)) (q (w 0x2a2a9c5570b0d 0x137c24f45579876 0x394197817709b6 0x12c44c340e58a5e) (w 0x5ac332891503c6 0x1b1c21f86f703d6 0xa9416782d3198a 0x207c285852f01ca)))))))) (q (q (q (q (q (q (q (w 0x20643d48821073a 0x11bc08788250fae 0x39662d849d00ba 0xf4415286590e35) (w 0x1f843ec80110a5e 0xbf2087c7df0fca 0x2d1c07a849b0206 0x44197c2cb161e)) (q (w 0x1ea2087c46f021e 0x39408787d7065e 0x39662d849d00ba 0x43e1c1837911b5) (w 0x161a197cbef1745 0x22a407246c787ce 0x31dc4498c3281cb 0x1f643eb846f0eaa))) (q (q (w 0x1ea6550896e8dfb 0x15ac37e8497092a 0x1743ef87dd01ca 0x217e07280bf0dfb) (w 0x1cfa1f0c3e105ed 0x1f02439c7470b36 0xf8c36348859346 0x22765a08cae8d8f)) (q (w 0xb4416a8a171819 0x15ac1f586c7151e 0x39442f82b1063e 0x1b1e1fe8882863f) (w 0x12542b584970f51 0x217c18f82d71196 0xbc5ac431f81ca 0x44437e47a98cd6)))) (q (q (q (w 0x150c3ba411181ca 0x17fc24a8aa112b2 0x4443ee856b092e 0x176072805d0dfa) (w 0xb4416a8ca91681 0x122c346813f0f52 0x1742b58bb10782 0x2d7202ec0e5063e)) (q (w 0x9a40f440e596f2 0x17545f489c48223 0x122e2eb8848863f 0x17fe090897d1729) (w 0x208a346c19f0f01 0x14bc06c86fd9676 0x23c1ce801114f2 0x4a441787670e96))) (q (q (w 0x1dd65d585c7024e 0x1ed242fc25118f9 0x7cc42f489f8a5e 0x95c4e8830105fa) (w 0x217e5d584310b0e 0x4442f81290e55 0x3e4090485f907a 0x96c334861d05ea)) (q (w 0x14dc3d885ef0dbe 0x1bf2454c39d0b8e 0xb042d646fd88ee 0x1772456c5c90b8e) (w 0x9cc09085e501aa 0x67c0ed490384b6 0xbcc15288f703b7 0xc8463e803d1206))))) (q (q (q (q (w 0x22b442685750aee 0x243446085310a12 0x1acc35886690c3a 0x7bc37e84ed0d72) (w 0xe7445481eb03da 0x1cac0918767105e 0x1e5c402883b107a 0x217c3fb889f0b8e)) (q (w 0x161c2b0884913a2 0x10c42c584e309be 0x75237ec2571756 0x246a0eac5c90b8e) (w 0x7544c2825d04b6 0x171c3b388f701ae 0x1ed20eac7e30b92 0x224448146fd8dfa))) (q (q (w 0x224613b85c7090a 0x186c12983e90af1 0x1bf45d584310196 0x222c42443e98b42) (w 0x2c322bcc5c705e6 0xab43b387e301d2 0x2c32456c2a50582 0xd439548f7859e)) (q (w 0x27c33a86fd0226 0x240e5d583e90146 0x9c54880350229 0x240c128858909c6) (w 0x23dc3f185831046 0x27c33a808b107a 0x441ce83e90146 0x2c4404181571092)))) (q (q (q (w 0x16265d584310dfa 0x3ac53c84751045 0x22c2e3858901a6 0xfa4051809f0cea) (w 0x16265d58849073a 0x1acc28b81ed13c9 0x12142bc84ed1122 0x171c3cb88051076)) (q (w 0x23044c74517873a 0x17242e384ed0d62 0x19d44248011115a 0x1fdc1f480a3013e) (w 0x15e65d5843110be 0x1240fa81f918f9 0x1cac01a81150182 0x11bc23a882301d6))) (q (q (w 0x145c3b385890af2 0x19d44248011115a 0x20f41f4809f0146 0x1bf442f87f71756) (w 0x2a9a051c82f04ae 0x2aea060cbab0862 0x31f40ea83e9833e 0x1fdc41e8011117e)) (q (w 0x213412b89d110be 0x12545d584310146 0x20f4051884d0182 0xb9416a81d48183) (w 0x16fc2dc825118fa 0x1fdc0eac257107a 0x21344e880c110be 0x145e5d584310146)))))) (q (q (q (q (q (w 0x145c291851f07fd 0x274445f8c7d0182 0x10c412b80a3109a 0x75228bc83d1756) (w 0x145c51b84b30a3e 0x30442f87f7113e 0x21344e888bf18fa 0x2eac21882570146)) (q (w 0x1e405b40a3907a 0x17e433785e90036 0x24cc21184250cee 0x198c33386031112) (w 0x7bc1ce8279011e 0x108c212867680f3 0x91402c891e8183 0x12bc35c86070176))) (q (q (w 0x75604785c710b6 0x1d9c35589d118f9 0x243c11b82b9109a 0x75420d80c10cde) (w 0x7b40f78079173a 0x1e5c402883b107a 0x28c3a582790b8e 0xd94417839d04ae)) (q (w 0x22244e389328a2f 0x17bc33384df0af3 0x9e42e3851705ee 0x20bc1ce80a30e96) (w 0x171c49f85ee8a2f 0x199463e4589873a 0x13ac0d5819f0966 0xa9411b82a70fc6)))) (q (q (q (w 0x1e40608b9d0cde 0x162400885c70f2e 0x2eac41e85171542 0x28c3a58279105e) (w 0x1e641d880504ae 0x2eac41e8aa113a1 0x2ef428a851a8ccf 0x14562e485c7121e)) (q (w 0x243451c836b0a41 0xe7435786b311ca 0xdcc4e18a3886d7 0x13841b584ed06d2) (w 0xe742e3867b0d8a 0x31f41f487e286d3 0x199c28a884d054e 0xe7400885c7173a))) (q (q (w 0x7bc1b4866f046e 0x2a842c487970afe 0x20bc4248bab107a 0x95c051874b04f2) (w 0x2da1b5c83b100a 0x4842f4801b00b2 0x197c33186130c06 0x1e41b485f906d6)) (q (w 0x23c2bf8797084a 0x145c550858903de 0x9e44178bab107a 0x212440280a30e96) (w 0x1ae43348b9c8037 0x7bc00d84af03aa 0x145c550858903da 0x20ec41e8849073a))))) (q (q (q (q (w 0x2eac2e38797100a 0x20bc051874b04f2 0x444c883008037 0x2c3c3da40798fee) (w 0x11dc41184a30147 0x49c3ba882f0ece 0x6c3fb88491756 0x6e395801b00f2)) (q (w 0xaec56b805f04bd 0x2e7455982f70242 0x171c334861d0c8e 0x12a203cc279011e) (w 0x161a0eac2f503d6 0x68c259436995ea 0x7d44ca81e3156e 0x86c5b5436b8a5e))) (q (q (w 0x12b41b9853487d3 0xdce1cf86af0daa 0x12b228ac93f0a65 0x332a28bc39508e6) (w 0x6c3e680111322 0x162607881a48a37 0x17e600d8ccb0f99 0x11bc1e585c11099)) (q (w 0x9343f187b1073a 0x2d0c42484f911e2 0x71c26f84b3000e 0x2d9447786ff09ba) (w 0x5d41358a53002e 0x6c3e6883d0a5e 0x20bc28d85f903d6 0x12cc0d688f28797)))) (q (q (q (w 0x1f342978175156e 0xda228dc0030036 0x8cc25984dd080a 0x9ac47981a9035a) (w 0x146c004852f02ea 0x29d400d87cd0796 0x17a200dc01b0f9a 0x3b45a943cb811a)) (q (w 0xc00480ac880b 0xe141c1811c8a37 0x170621b8321018a 0x17e61e780611239) (w 0x2ef42f5890f18a5 0x6e00d87b48c07 0x482331c18914a9 0x16604680bb00b2))) (q (q (w 0x2a82333c3591541 0x6e42f5467b8a3a 0x1bf6245885a8d8b 0x1bf23bac46f11f5) (w 0x5fc487485f98c6 0x9ba448c2f705e6 0x6ac0b3826b0222 0x6ac47941118a5a)) (q (w 0x28245a18adc913f 0x115c1af48ad907a 0x2a1446d810f0972 0x173428f80a51592) (w 0x6ac08888ac91ef 0x2d945b7411191ee 0x128c25985cd115a 0x16fa456c111088e))))))) (q (q (q (q (q (q (w 0x79415081d308ae 0x111c2e688ad05aa 0x32f45a148ad8222 0x173441e81dd04d6) (w 0x444456819f0966 0x8944ba813a83bb 0x3bc5ba48f78352 0x59c0b98a090cea)) (q (w 0x67c0ee88f7199a 0x44445684470352 0x44444f8b048223 0x13dc0e78c728223) (w 0x26420eec5cd0a3e 0x11bc249876714de 0x24cc4c844f783d6 0xe7429a86dd1112))) (q (q (w 0x13dc36d88490a12 0x24f40ee8a0918c6 0x325c4178ccb03d6 0x4443f18b8f193a) (w 0x1ac15141118b8a 0x2d9405644f7844a 0x89414d8a86915b 0x240e0ba8a8891ef)) (q (w 0x1372487c0a90ef1 0x89409c49178a5e 0x246e137826d02e6 0x22c249fc17509b9) (w 0x1e024a2c20d01ae 0xd7a4acc551076e 0x1c596435f86f2 0x8343f0495d8016)))) (q (q (q (w 0x25d616b862092df 0x17fe65d85ff0fad 0x273a453c08f114d 0x59c666497d88aa) (w 0x268e0d18af29313 0x26fe2e68a9903cd 0x258a116c5cd0459 0x19a430e82f310ae)) (q (w 0x270e34c83fa90af 0x277e12882490ab9 0x27962e681a318d1 0xa45a38cfd05f5) (w 0xfca4f9c15f058e 0x72c2c543f381b2 0x2f245e141cb84de 0x250c2e54887910e))) (q (q (w 0x15445e287a69287 0x1240f08716944f 0x184c32f82f503d6 0x31c04580150242) (w 0x305c3f48781003e 0xb3c08382990216 0x34c15282cb05a6 0x11d4255410b9792)) (q (w 0xac01d85a283c3 0x7842378817023a 0x34420d880b0956 0x42c0768809101e) (w 0x1abc5e4801f02aa 0x34c04581210c26 0xae51389a5182e 0xae01580c313a1))))) (q (q (q (q (w 0x305c20d81e11015 0x184c06780c38d5e 0x2f2400f80ed1012 0x16ba14cc02b144e) (w 0x53415f82f5038a 0x19a446085e713ce 0x78423a86b90d62 0x254067841b1016)) (q (w 0x305c3f482990242 0x34c3fd877f101a 0x2f2400f817d0f7e 0x3b440485910056) (w 0xd143d64299944e 0x4242df871f0096 0x31c0678085020a 0xac4d28299102e))) (q (q (w 0x42c5e4880f003e 0x319c3c0401f944e 0x14a015c083020a 0x1e040e9852310a2) (w 0x14e4078083020a 0x14c06384350b81 0x203c51a880f07ca 0x31a029cbc9003a)) (q (w 0x184c090808b0056 0x34c02988170186 0x7c08580ed1012 0x14e5138bc9003a) (w 0x34214cc01d00a1 0x7400f80530056 0x29e2015ca271792 0x33c029c08b187a)))) (q (q (q (w 0x4242df881708ea 0x3b440480d3020a 0x740688bc9003a 0x4342df43459792) (w 0xe4c061804b102e 0x22c090885b0c26 0x42c076880901a6 0x202c5138bc9003a)) (q (w 0x12e20d802b182e 0xbdc4f882770bc9 0x1ae415d81210cd2 0x30c0f088d70c26) (w 0x16fc0db881708ea 0x31c04181090f02 0x20341a2841b0096 0x202406987fb0efe))) (q (q (w 0x7c3df810b01da 0x202c5138bc9003a 0x30e01587e9182e 0x4143c081db0f4d) (w 0x31a082c1eb0106 0x4145e4801d0096 0x42c00f802b0186 0x16fc40b404b944e)) (q (w 0x12453c810d08ea 0x32414c808b0726 0x30c0f581050096 0x20240698c170056) (w 0x7400f810b01da 0xae4058a271792 0xac0fe8bbb0f01 0xb4c630401f803e)))))) (q (q (q (q (q (w 0x12e03f81148057 0x1e9a061c6711015 0x5a40ca40c983f2 0x1fc190814f068e) (w 0x203c00880d1010a 0x12401a803b0b46 0x48c40780c900a2 0x11bc5f640498046)) (q (w 0x45c5d58c811622 0xac3df880f0936 0x126c118808301fa 0x202c4078a0d053e) (w 0xac0918baf182e 0x7400280fd0092 0x1a32028c123003e 0x14452082a1110e))) (q (q (w 0x1240158123003e 0x1f2200fc7a701fa 0x2b62024c8110afe 0x1424285881705aa) (w 0x1824516878080a3 0x21640884b717a6 0x11dc40b89750eb5 0x29f2064c46f08ea)) (q (w 0x22e41f680d30aaa 0x2e0c2c585850242 0x187417b82f504b6 0x1ec435c84df0cd2) (w 0x4429785c709da 0x204c40587bf1756 0x4262bc86dc820b 0x2f3449a80ed0109)))) (q (q (q (w 0x14d428489d31172 0x20241ce846f0b8e 0x2eac07e8b0f0192 0x3b424d40858f7e) (w 0xbd445482a50eb6 0x42433484df09ca 0x204c1ce80850dbe 0x202c08280c91012)) (q (w 0x3f400885c7101e 0x126a042c7bf1756 0x96c152812101a6 0x19a430e82f705ea) (w 0x2ba43c040c98b8e 0x14242858051102e 0x67c0f981e480a3 0x1e040b589be820b))) (q (q (w 0x203c587852f020a 0xe7426685348213 0x204c285880b0217 0x27445c1841b1172) (w 0x5a63df8bab0b8e 0x204c40580510215 0x1efc5d5841b0b8e 0x42e2c5816901fa)) (q (w 0x5a616382c90f01 0x150c03984611429 0x2c3c084849b06b6 0x13940088169101e) (w 0x3f43df8bab0216 0xc82085c0850fd2 0x1e0427181a7045a 0x14ac4e7880f0032))))) (q (q (q (q (w 0x2143f48a2d0212 0x12dc0d8856d01fa 0x1efc5d5810b1022 0x6427281bc8033) (w 0x42c40884b70a56 0x79a00cc7bf1756 0x21629786651616 0x7ac0ab81550022)) (q (w 0x23540a9410b8032 0x15bc1108977159a 0x76e601878082d3 0x7ac38f899502d2) (w 0x2eac085852f0032 0x28b20b4c0fd0f7e 0x1efc5d5816904aa 0x14bc00c81eb01fa))) (q (q (w 0x3f4297871f03b6 0x13c200cc0110216 0x205c2c785d10f22 0x6414e8ac3032e) (w 0x12c4110856f02b6 0x28b425b881100a2 0x78a085c0fd02ae 0x4436581eb130e)) (q (w 0x205c2c785cb10aa 0x305c3f484cb099e 0xa94163897705a2 0x12dc40880510216) (w 0x3f40ab8a2d0962 0x121c36b410b8032 0x25e454585ab04e6 0x215433486f703de)))) (q (q (q (w 0x205c2c7862710ba 0x1440db82d50eb6 0x1dfc40687810056 0xae40882a50a72) (w 0x1b2c0f58bcb09e1 0x163c28585cb10aa 0x1445c1881680a3 0xac27286650962)) (q (w 0x1fa460b82a51022 0x2794294402b8212 0xac25b80bf0356 0x643df852f161e) (w 0x1c1a015c10b01fa 0x4262c7850b0ba2 0x2b0a015c02b0f4d 0x163c0b4c8170ad6))) (q (q (w 0xd2c27841db9022 0x142c02882bb057e 0x172c365801102fa 0x20440ed84b102d2) (w 0x20340088bd30cca 0x305c3f481550506 0x146015801901fa 0x14417d81ff0e3d)) (q (w 0x168c5ff402b8056 0x7d438f4051919a 0x1e9c297819f03ca 0x3f4085802b0f02) (w 0x5ac29781e88057 0x5a656b82648217 0x1df403984610789 0x88461b829f0abe))))))))) (q (q (q (q (q (q (q (q (w 0x76e0e98b4a80e7 0x8c20ffccb50959 0x14b41f0425580ea 0x106c06142998356) (w 0xaee01588148187 0xafe28e835911b5 0x13aa1a2caa70a75 0xd142c388bf0b66)) (q (w 0x20240d582bf0b46 0x203c42e85971902 0x14e460b87a70032 0x1fa43df82790e7a) (w 0x320442e434781fa 0xd1c614885c8697 0xd1e29c8c170032 0x27442c389830f01))) (q (q (w 0x1404267858a878b 0x13ac0e781d703c6 0x6ac29683c502b6 0x14521e2c0fd0f4e) (w 0x161c2b085ab05da 0x305c1e288110a16 0xd1c37b86d50fd2 0xaec29c8c29102e)) (q (w 0xd1c3578c170186 0x27444ac43c58576 0x148428485bf05aa 0xe742578427067e) (w 0x3f4237847f0906 0x30c36a87fb101a 0xaec1a386af078a 0x305c3f487bf04f2)))) (q (q (q (w 0xd1c357880b09da 0x1c7a1a3c75b0576 0x9e439e8347003e 0x24621a3c7e90f7e) (w 0x19041a582610356 0x1c2411d85ec84c3 0x7040f78c81058a 0x197c17982f70532)) (q (w 0x203407b82d704c2 0x8ee2d082830efe 0x27c2162c477089d 0x223c13287fb0efe) (w 0x7bc64085e50e12 0xbdc14c81c10572 0x1dfc406865f05e6 0x14e41a3823b0eb6))) (q (q (w 0x1e9c60b87e90576 0x8ee07e87bf0032 0x62e0f2818b0da1 0x14b416a82d10f02) (w 0x8ec1a582610356 0x3f43d380190f7e 0xd1c15d8539182e 0x98637d82988477)) (q (w 0x1c7c132801f1721 0x189c4bc86470eb6 0x30a4130834b0cbe 0x14e41a3823b102e) (w 0x1efc60b87e90576 0x8ee07e87a70032 0x1e02130c129175d 0x2b9c56181f70aee))))) (q (q (q (q (w 0x2f821a3c029059a 0x20441a38817179e 0x641a586f71016 0x14e411d80fd0f4e) (w 0xf162eb880a868f 0x79215dc2bb068e 0xaec29681ab1782 0x8ee11d80fd0f4e)) (q (w 0x1e9a15dcb0115fd 0x8ec0b180fd0da2 0xbf4094871e868f 0x32041e289ff1722) (w 0x34c1a380190056 0x9345a38b7c87cb 0x135a213c19f1586 0x205c285852f0cf2))) (q (q (w 0xf141a586d5084e 0xa7c150802b0966 0x1e9c00c880f07ca 0x204411d816301fa) (w 0x2f3c40543c5868e 0xd1c40882cd102e 0x644d380fd078a 0xb3440b858f0ba2)) (q (w 0xd1c40880fd078a 0x205c2428a8a868f 0x30c5d443c58eb6 0x202c1e282d505a2) (w 0x9e439e871f003e 0x1efc07e82a505e6 0x1abc32f84e90fd2 0xf961a38c170dee)))) (q (q (q (w 0x1e9c275819f1751 0xd1c60b80c301fa 0x56c2bb8ac28187 0xac27480c3089f) (w 0x7fe0ff8b168187 0x121e1d08425095d 0x30e1f286af0185 0x7b40ff84870c05)) (q (w 0x9e444d889103de 0x142c38f801f0e7a 0x20340618817078a 0x643df87fb0efe) (w 0xd1c3f48c170476 0x1bdc357865f09d2 0xac640401f9016 0xd2a00fc4e9003e))) (q (q (w 0x64274801f0056 0x3f200cc347182e 0x204411d81630da2 0x16ea00cc7a70032) (w 0x21c200fc2d11306 0xd544a1402b8d12 0x6440940c38b36 0xb4c1678aa88033)) (q (w 0x7fe4d385ae81fb 0x8ee3fb85970fd5 0xd1e20e841f0ced 0xb121a5c5d317b5) (w 0x166442e42c581b6 0x704122891e878b 0xbdc02c80bb030a 0x164c0ff40bb817a)))))) (q (q (q (q (q (w 0x12dc50f40bd855a 0xb4416a883883ff 0x2ee05d82f2848b 0xfac53a8175178d) (w 0xf9629789030966 0x29e05380a90d3d 0x29d405383e51025 0x13dc5b2869e87cb)) (q (w 0xf9453a852d0356 0x121e60b899a87cb 0xf94265c8f9161d 0x1e4427a43e582ea) (w 0xfd461a83f8899b 0x1d744ea875487eb 0x208407087e089e3 0x15f410689b68a03))) (q (q (w 0x14a62e48b248a2b 0xed229dc89919dd 0x15e61fc83fb079a 0x2f42d583d90acd) (w 0x2f642e86f7055a 0x27c414882a70bc9 0x2e7c5eb42a7823e 0x82c15389ff1376)) (q (w 0xbac60b86270be6 0xbdc15482770417 0x305c42e865f05ea 0x122c41742a785d6) (w 0x164606b87668acf 0x2e3a2e0c4e719e1 0x8406645ed939e 0x28242cb843e8c07)))) (q (q (q (w 0x6ac296818a887f 0x32741db89d68317 0x25744798aba8cf3 0x20f44eb818b0cf2) (w 0x327422381ab0a5a 0x142429a88488cf3 0x19e633c80108d1b 0x20ba346c5c50d19)) (q (w 0x2d2c00846d7975a 0x111c64e81eb0dbb 0x1acc486868c8df7 0x11bc41785c5095a) (w 0x3272346c6fb0cf2 0x1a3236ec4470dba 0x20bc275801f175a 0x327411d89d7059a))) (q (q (w 0x241c54e87b4803f 0xb3436e8a47003e 0x2a544eb8c9d0476 0x1a3200fcc9d088e) (w 0x222c17a468d873a 0x1714417801f0df6 0x7e424867908de 0x338446d84b906bd)) (q (w 0x212434681ab0a5a 0x4400f82a5141a 0x19e44178447193a 0x43402980c6803f) (w 0x17140c380250246 0x165c40c846f01a6 0x22c0cc4053803e 0x208406985c5019a))))) (q (q (q (q (w 0xc841f1881908de 0x2074506824b00a6 0x7d421f8a19021e 0x14b45d9872103f2) (w 0xa744eb801f0b2e 0x33664e84470356 0x74065861b015d 0xc841f180cd008a)) (q (w 0x260c125810f00a6 0x7d421f8b431432 0xa74523872103f2 0x14b440e8bb3141a) (w 0x111c00f85970356 0x28c2022cc9d13ae 0x62c21f40538356 0x111c02282d105aa))) (q (q (w 0x2eca022cc9d13ae 0x3274223852d03d6 0x5d445387c0819b 0x17242e286d102c6) (w 0x3274223801f0b2e 0x3360668045193e 0x286408181fb0255 0x291c54f8adb14d6)) (q (w 0xb345d98b89103a 0x33411d81ab0a5a 0x111c4eb8c9d008a 0x7e008801f0b2e) (w 0x31ea022c6e507ed 0x28ac5b284b3197a 0x9a410c82270da2 0x4448485cd19ba)))) (q (q (q (w 0x43622e8b54819b 0x1a544308b1d07ed 0x16343a541998e12 0x15ec00d42198e9a) (w 0x440668b0e8477 0xd7e2f48346819b 0x132a1f1ccc31059 0x33600880cd04d2)) (q (w 0x173455b840d09b9 0x1fd461282f4887f 0x243432f853308bb 0x1fb225cc6190c26) (w 0x29ec39144cb8a1e 0x165e0ba88f88a1f 0x9ba26bc4c509ad 0x24245b64679819a))) (q (q (w 0x4236ec0cd0d1b 0xa400845978b2e 0x1bee0d58ce08dcb 0x306a36ec6e50db9) (w 0x54a372c9f302ce 0xb1c59c81af166e 0x24243728c1b120e 0x233c136876d02de)) (q (w 0x17236ec6dd04d6 0x4a372c5cd1676 0x4e387855908a6 0xf8a383c1f71311) (w 0x7cc665470f873a 0x1c7e24984b48e2f 0x1c1c41482491651 0x7ec391475b8e2e))))))) (q (q (q (q (q (q (w 0xbf23adc75b05f6 0xda23b6c3011186 0x3160ba8a75018a 0x1ae42f982950e35) (w 0x46c53d80d3095e 0x106c21b831b0082 0x325c2c38bff09c6 0x137427c85bb065e)) (q (w 0x5c490819711de 0x1b74056851b115a 0x57c461875b0e2e 0x92c126820316fe) (w 0x3140958b29043a 0x173466581fb14ea 0x100c1b4404182ea 0x29d40ba8041015b))) (q (q (w 0x306a020c15f0eda 0x10438b89090e0e 0x3160d180108083 0x4438c852f1805) (w 0x100e0ba801086d3 0x7b40088ccb0f95 0xce429844f983d6 0x24c1fc451b866a)) (q (w 0x2cd417d47078842 0x12861f384a08e2f 0x261211dc23b0e19 0x283c4da453b8a76) (w 0x19e4135470d93fe 0x13dc0e48b368cf3 0x1db65a088d08eb7 0x1dfe5ac8b370275)))) (q (q (q (w 0x162a138c17904e1 0x17341908aa1082e 0x11a41bd85be882f 0x105a3c8c5cd091e) (w 0xc47b40cd819a 0xc643c880cd0832 0xa7c2238b05183e 0x3362e682a10cd6)) (q (w 0x2aea18cc5a30c05 0x2b14293841782b6 0x180e25986648833 0xb345358427053d) (w 0x29345a38c14884f 0x109c06980ef10be 0x173460f81051586 0xb34424882f073a))) (q (q (w 0x1b743e68099160a 0xac42518c81171e 0x2e4a213c011088e 0x2b5c03085dd17ae) (w 0x1abc32386930a0a 0x171425786fd0d72 0x26441d88050f2e 0x300c3328a088cd7)) (q (w 0x318c3958b8f0966 0x7bc0f6866b160a 0x340c00881110f9a 0x1734424839d084e) (w 0xac441784a31902 0x7e4590466b888e 0x113c50482670dbb 0x34c3958acb00be))))) (q (q (q (q (w 0xbd44e68273054a 0x19a430e864705ee 0xa0c58285c90b8a 0x340c2e68805171e) (w 0x4443e68099084e 0xac42518c810022 0x1892213c66b088e 0x19ac21386b90dbe)) (q (w 0x1714424882f073a 0x107c508867c884f 0x12bc29b83d30906 0x1a2c2e2839d09da) (w 0x1d8c41586df0d72 0x2e3c6078b0505ae 0x109c2ca88011066 0x20ac1ce86308c4b))) (q (q (w 0x2c142e288430c4a 0x1b7c35c84270b2a 0x109c2ca8b7702fa 0x18c623787ae8c4b) (w 0x16fc28489c91085 0x171416a882b0c62 0x109c2ca8b8f160a 0x113a318c6df0d72)) (q (w 0x2c14318862505a2 0x3346044625971e 0x178c2ee84428c63 0x5f4318823100aa) (w 0xa8414f819f16ee 0x20cc1418c0f01a6 0x109c2ca88010f1e 0x16220becb8f054a)))) (q (q (q (w 0x22c137891b02ce 0x5f44e681210f92 0xa9411f844f0e4e 0x187417b82f50022) (w 0x111c2e286250cd2 0x109c2ca8b8f183e 0x7ec5734167960a 0x44221c72702fb)) (q (w 0x2e3c58284270b2a 0x109c2ca81670fe6 0x184c357869c82cf 0x67c5bb882b0b8a) (w 0x109c2ca8b8f09d6 0x22f22c4cb05089e 0x17742f282730572 0x80c11880550bc6))) (q (q (w 0x16244e680d3053e 0x2b9c68181ef03da 0x20cc5c78283181e 0x7ac42188010f1e) (w 0x264582844f02ce 0x4421385950f92 0x59e0b381eb0952 0x2c3a0f7c16f0cf1)) (q (w 0x180c5bb44a98946 0x109c2ca82d105aa 0x16260088b05171e 0x2f62312c9d116ed) (w 0x19ae0fc86318a5e 0x3c40778271001d 0x109c2ca8589053e 0x19e2138c447171e)))))) (q (q (q (q (q (w 0x3c40078271002a 0x1654223829f01de 0x565c78589084e 0x173a0b6c16d0cf1) (w 0x5e433c40cd819a 0x33233ecb8f04e3 0x89433e800f01e2 0x16545c78447002a)) (q (w 0x106400ac589084e 0x2e3c58285890b7e 0x13400e812c819b 0x77c2e7401d809e) (w 0xa743798727003a 0x293406685230702 0x2c142df85bd0086 0x3c17580150b12))) (q (q (w 0x165407680ef01e2 0x762238b8f084e 0x1d1c00c832b0821 0x1f24045808f0132) (w 0x10c3d58a788087 0x123c43283c9009b 0x5407780f1001e 0x11bc5c780d3183e)) (q (w 0x2c14223801d1056 0x762e284270b2a 0xa7c0cf8a4d1585 0x5400e80050542) (w 0x445828b8f0b12 0x106452685ba819b 0x2e3400741df853e 0x3340088a67053e)))) (q (q (q (w 0x16542c48015003a 0x762238b8f084e 0x33614f825508cd 0x3340788b470365) (w 0x27e427581cd19a2 0x93422186f2819b 0x111c49780cd02b6 0x542c48c1f160a)) (q (w 0x109c2ca801d0fe6 0x7ec53d40cd971e 0x1fcc2c486f315ce 0xf240218a79003a) (w 0x3c4007848f10ca 0x11bc60f801501de 0x2c14066882b171e 0x17142138595088e))) (q (q (w 0x2934645404381a6 0x545c780ef0086 0x111c582801d0fe6 0x760ad84270b2a) (w 0x7414f821f03bd 0x123c5c780150b12 0x765828447019a 0x8c400483611569)) (q (w 0x111c066848f053e 0x162400e8015160a 0x134007401d971e 0x34c07780f10792) (w 0x123c432882b003a 0x171400a80cd08de 0x2e3c60f8b05088e 0x59a00ac4270b2a))))) (q (q (q (q (w 0x32042c48843073a 0x111c00a882b0946 0x1bca00ac4270b2a 0x760ad80151206) (w 0x7600e840311e1 0x724021cca916ed 0x3a026c01d002a 0x251c07880ef16b6)) (q (w 0x10a026c015009a 0x540268c5b05aa 0x1dfc136401d803a 0x5400e87a916b6) (w 0x10e3d4877e803b 0x5d427b875b0365 0x540378965027e 0x1be0d48010809b))) (q (q (w 0x2d6c1368a89009a 0x5bc00540cd802a 0x316c40e82d105aa 0x134066894701e2) (w 0x2d6c544826d0086 0x7600e859b002a 0x2df2021c4c719a1 0x16743f9404d8eda)) (q (w 0xef444140cd8fa2 0x2e0c4fa88de82cf 0x7600e8c83002a 0x20620d9cb290021) (w 0x163c5bb41cd9826 0x22820efc8c503ee 0x33aa12ac00f0b1e 0x15ac2ac432b8946)))) (q (q (q (w 0xf262958ab88703 0x4a201c4a31169 0x164c67740138dca 0x10662e98a708823) (w 0x2652213c5d51565 0x174c0f044438a5e 0xb162cf82c483c3 0x19c2223c57f0e0d)) (q (w 0x14bc50d44c78bae 0x16262e986f889ef 0xdca2cac59b1665 0x76c37d43738bae) (w 0x14ee2c9853a83b7 0x262a1bfc8cb06fd 0x174c52c459d8b3e 0x4ce0998a928bab))) (q (q (w 0x17ba2e9c5d31339 0x166c14345ef8bb2 0x7562ec81d4850f 0xfd22ecc3090bf1) (w 0xc2463743f587d6 0x117660b845c8bf3 0xbd21e8c59b07a1 0x162a338c2eb182e)) (q (w 0x5bc13784d9196e 0x175c55144d989ca 0xa1e2e882868cfb 0xc621fac57b07e9) (w 0x11d41e843198142 0x128c1de89fc87a3 0x273409080190116 0x2d322e8c01d002a)))))))) (q (q (q (q (q (q (q (w 0x110c008469d8862 0x197c17a86f383d6 0x1f2416085d10c26 0x17143f988470ec6) (w 0x95407680d3003a 0x316c64180f101de 0x3bc37982548df3 0x1bce62d8c8301e2)) (q (w 0xc3c19c833f1489 0xd1c418430f89c2 0x99c10b80630a0a 0x14dc25c836f0262) (w 0x14e42e48c59061e 0x201c21c8283002a 0x243430b8695111e 0x18f42f580990c32))) (q (q (w 0x1b0431586230d1e 0xbd415e82b90c3e 0x316c64180ed0ed2 0xbdc13b879b107e) (w 0x1fe4309865f0b8a 0x1a7400c86f30b1e 0x1be42c787cf0ba2 0x3c40778255003a)) (q (w 0x5462d80d31906 0x9e437982f680c7 0x1fe42e280630e9a 0x1f3c2e886130cbe) (w 0x95400e86f90b1e 0x34c64180f101de 0x106c263406398b6 0xd6c5a089d118b2)))) (q (q (q (w 0x85e00a8c830abe 0xaf62c584e50f39 0xe94282841b0a86 0x185c34a88cf042e) (w 0x9542e886130d5e 0x320c06980f101de 0x20c4031801518b6 0x106c2a18624842f)) (q (w 0x174430b86950a0a 0x20aa187c01501a6 0x274462c841b098e 0xe942af835b1682) (w 0x184c35788cf061e 0x3c407782550ba2 0x163c62d80d31906 0x18e0318015042e))) (q (q (w 0x212a10bcbf90f91 0x11fc5a786770742 0x1e6c40389e30ed2 0x1eda187c36d107e) (w 0x17c1338ad70a5e 0xe863fc82f504e6 0x171425584af061e 0xa0c00a85390b92)) (q (w 0xa944e688070132 0x7410b8063053e 0x1a4c35788311906 0x163c04c85c907ee) (w 0x11fe323801d042e 0x2d3c1908365068d 0x162c3b4879d09ce 0x210440389e3058e))))) (q (q (q (q (w 0xa7c0e4883f0f36 0xe8425cc41b0546 0x201c04c82830a72 0x20c414f82a5139a) (w 0x17242e2864708fe 0x541dd83a50b1e 0x7410b806318b6 0x72415e43a19906)) (q (w 0x106c2a182a3053e 0x163c1d0869b0a0a 0x85c0318015074a 0x20c215ecc83003a) (w 0x12ba1d0c7f90972 0x1abc41884ab061e 0x1fe41d083f70d26 0x17242e282bd05e6))) (q (q (w 0xe944e6858f0132 0xa9462d80150776 0x7410b8063053e 0x110c12a42bd9906) (w 0x1cb2187cc830dea 0x187415e43a183f2 0x30e42c342bd8cd2 0x1414191841b0dfe)) (q (w 0x11fe0e4809907f6 0xd6c5a083a10109 0x21664180150abe 0xe9415e869b08fd) (w 0x172400186f5010a 0xa7c0e48847002a 0x7410b80630546 0x1bc12a40859906)))) (q (q (q (w 0x316c64180150786 0x1bfc4a9858a80df 0xd6c5a084e50022 0x724042806f0abe) (w 0xfac641829f0546 0x5400e821700c6 0x18b413b813080df 0x17c2f388bd04ce)) (q (w 0x184c32089cd01aa 0xc3c0f582f50cbe 0xb3c2ae87630786 0x17242e2823704a2) (w 0x2641418c5b0a72 0xa7c15288010f1e 0x85c03182a30352 0x1fcc0088c83003a))) (q (q (w 0x21600a806f0b1e 0xaf60b581f903cd 0x20d4297808516fa 0x18c151829f0392) (w 0x44641801d042e 0x216037858f0e4e 0xb1c5be81df0c61 0xa7c15181c9010a)) (q (w 0x1bc2c788350022 0x7410b8c8300c6 0x1be2548c5a80c7 0x42042caa1085d) (w 0x74031801900de 0x1be5f9883080c7 0x77e46f84fb0b9d 0x32c210bcd010fe5)))))) (q (q (q (q (q (w 0x1a4c3578cf9098e 0x322404c85c907ee 0x32442b5855d074a 0xc3e031801d002a) (w 0xe8616a82d11681 0x11fe03188cd0029 0x34225cc0f11a21 0x404044412f825e)) (q (w 0x16f41c18ad88113 0x139427183a10642 0xf745c181018ad6 0x5446f847f11a6) (w 0x54441830f00c6 0xe842de430f80c6 0x272c15c805e88ff 0x187432382f3139a))) (q (q (w 0x10c2df44fb8cd2 0x17ae0f581e68ba3 0x166e3b1859b0eb9 0xc3c00c816700c5) (w 0x85a0b3c015003a 0x171415282cd07ae 0x125c547461990ee 0x10c443986190c42)) (q (w 0x15ac08088ed1542 0x59c43b888511be 0x6446980630772 0xee600a801d061e) (w 0x64031805d0c41 0x186600a801d061e 0x47c13286dd0e41 0xa8c02688850b92)))) (q (q (q (w 0xb5416880d30022 0x7406c85cd002a 0x21dc30c82d70b36 0x197c32083b900c6) (w 0x9e46288872809b 0x22141878019002a 0x18641668217003a 0xbca187c06310ee)) (q (w 0xa942e2830f009a 0x21dc30c82cd042e 0xa8c0d481df00c6 0x21dc30c82d50022) (w 0xee4069801500c6 0x339c008404d82ce 0x74113887680c7 0xb344658ca0803b))) (q (q (w 0x77e5c08cb882cf 0x2a5a151cafb0021 0xee61ce830f8a16 0x1060088041161d) (w 0x218c652834b198d 0x20c42c987d88c33 0x188e5f888608c3f 0x1f22312c4211319)) (q (w 0x18ae4b4895f124a 0x7ec0f3816b0e2d 0x17fc39080110fd6 0x1cfc3e0808f00f2) (w 0x1874315881d0ffa 0x12ac35788930d72 0x1fac1608cc480f3 0x18c625186b11182))))) (q (q (q (q (w 0x26c4059c0b301f5 0x257c3a387f30582 0x104318896901b2 0x14e44a7886100f2) (w 0x1ae430884a30b9a 0x1e625586af1126 0xe940eb89df16ed 0x274c31080111812)) (q (w 0x3641d98727089a 0x1abc44985cd12d2 0x2e0c26f83a88767 0xecc41289d30a12) (w 0x243437284a3003a 0x24bc3f543a98d66 0x23c15285ff173a 0x209439f87c10c42))) (q (q (w 0x128c03c83a90c56 0x1ae430e86690dca 0x1e625586af1126 0x165427781bf1259) (w 0x37c1d285590962 0xd5457589d513b2 0x1d643b1875d0b36 0x245444984a300f2)) (q (w 0x1bba03cc4ab0d5e 0x74c5b481bf9432 0x5ac0d688e1154a 0x156c31a8917027a) (w 0x333c25b83c1080e 0x17342518b230dca 0x1cfc04787c08753 0x166e6468d188767)))) (q (q (q (w 0x1052315c125116d 0x154a20ac5590b02 0x173426a841507fa 0x154e11582270156) (w 0x162c26988f90021 0x154e43c85530802 0x4ba2c0c0271a09 0x155c6018c23004e)) (q (w 0x1bbc00880290b9a 0xe7423a8996804f 0x1e14450869f0a16 0x220426f8027001e) (w 0x15641c0856118b6 0x173451b822b0946 0xcec37781db0862 0x9e2a9801101ea))) (q (q (w 0x155c601818d0b01 0x9c2048879020a 0xcec51b84310dde 0x4407a86e90b9a) (w 0x64451840278aa6 0x300c391412f89ee 0x440d4812f0dde 0x9c3c480f50b9a)) (q (w 0x18d400840278456 0x300c0084027804e 0x212c1ce84ad1842 0xe4c1b18386831b) (w 0x142422588d5007e 0x16a43fa82a5184a 0x63423a835112b6 0x114444986af0dee))))))) (q (q (w 0x34c26f85cd06aa 0x20820c6c04d155e 0x137c0c6882506a2 0x210c207844c831b) (w 0x34c0c6881f18ca 0xf820c6c04d155e 0xda412d8011033e 0x18744498b310242)) (q (w 0x63436f86d50cd2 0x28dc46f8321119e 0x156c2b080f50dca 0x101c26a8aaf01a6) (w 0x128c2af83a50b9a 0xedc5c7009a 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,220456510832658),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,1053922586415644778),(8,174),(9,1099011914909606109),(10,16242262139),(12,14362787926),(13,16241320050),(14,1094503366942711931),(15,16242131067),(19,73450582474330966035169459),(20,106115422871725),(21,184176788586614),(22,6494024117452704669832),(24,981896331680506002),(32,1581239),(33,130304208887976),(34,2474746160557867057792241581309974),(36,1053959972763656298),(37,66496823744058005826723980),(38,15704932475),(40,76473561196233334170763468),(41,1058448728581857449),(43,309515236545801054768156917789),(44,10552798666439797186579),(46,133605495619799),(47,4206154918270511505435),(49,130857655730349),(50,8117414157133615882380),(55,138554169581664),(57,8966135555948537143477),(60,332155970161843940657424101853957735546968),(64,8117409665079062012051),(66,8966144560948835942604),(67,954879131560116373),(68,7822230223706865705106),(77,14462634693044667080722),(81,16242163826),(82,1139539913106481325),(83,968374535333167216),(86,8228216231411806683287),(89,703177749821813142582290751511),(92,693326214350858757607002390548),(93,3568508561318233504763846649992711457483202582),(94,61811698261949741916629679596775104564),(95,139104530292918),(96,123314123386405014953541657),(97,4722897967006484226090),(98,15772000427),(100,71949394461949440630149061548700000304),(102,1053947878404218944),(113,34457706651298201522634779),(114,8412557571358933221526),(121,119857237680263),(122,133606032531671),(126,589328374445270574476238848157),(128,76473524257709190880592059),(130,1071962826737049773),(132,4612217506962676211772),(133,11745444009),(134,8707921670214073532571),(135,1058467422225785007),(136,8929228535009385603186),(151,124256559382697),(152,19730333735),(153,3911160132179417456680),(156,91819019944070),(157,94018043199622),(158,98416089710726),(159,124804368777350),(166,14905419600110310195234),(167,92918531571846),(168,95117554827398),(169,99515601338502),(176,23757471843),(178,23757406307),(179,9334921798841533825192),(180,93700532201768392832983062),(182,102816619503751),(189,8781668101465398689926),(190,1139516821147607185),(195,121510666248348),(197,129205167055017),(198,18481332439604454754468811718296311701396710601525655245693010),(204,36890519112058837416565315246712610838),(205,37783101309056862776950875),(206,163834346438699),(210,76472970648196653763477643),(216,1099011915513610422),(217,1499314),(218,71939720181063231424790663),(222,1071984269831356585),(223,9335079442970366541992),(225,11585073225236054728730),(229,1044952774650290342),(230,128657491189856),(232,8117436682278578372756),(234,1441252493656334396),(237,2709859083472123100742176081851551868561317985),(238,9335110969819709972653),(239,981886983817371675),(240,1585335794821455960),(247,12550856873),(254,106114483200145),(255,8966176088345451774090),(261,20273120507661155490335252005913952290),(264,16980443317),(265,19949416089176902293798930),(266,427414925892076731037272061131940495179816),(267,1053962172458033216),(268,1135040157205880856),(278,1094503917034250410),(279,1089973376620331187),(280,1089971177462849682),(281,1089973376486105234),(282,1657454962584387681),(285,73144735002655473604804630),(286,7545972485668694524207276902482002),(290,1139514622124294256),(291,9335147001365508333783),(295,1089988770051088470),(298,9298212935736029659259),(300,247607957310049708431498297371),(304,869298093920821393),(312,12550856839),(323,37783212016547850265255962),(326,7545972485668694524207276902219826),(332,96722736381154323641933880),(337,16980123821),(339,2474746155720355894816314942160930),(344,222),(349,8670933587779829063819),(350,130853629141137),(351,9335110967619747274927),(353,1000293334364073782189368819741),(354,12765583798203610259485),(364,7121294487350735511648),(366,1558296054712647739),(372,76169411027718040785748122),(375,8276139231400154659469378485387314),(376,9335151504965135564988),(383,119853277724753),(391,37783101309056311880015901),(394,14794739153262386675778),(396,68916298894940077139591303),(399,37783433399994732849405981),(403,3173164278888305803282),(404,8966144560948835467414),(405,1094495670428688586),(406,33853612532238480413360162),(407,2064513),(413,124259780976809),(416,130856447975590),(417,1094502817254269129),(418,9335115476168116732108),(419,123314123386405015691821122),(421,4612235522459623358493),(422,1049431081818857606),(424,13577366650333239771233),(427,12618009843415447429145),(429,133604757168309),(431,247617327592114009811064209426),(435,38690127764700207172395034),(437,8929187998214558892177),(440,133056477839526),(441,1855545175393804336),(443,38689980096166527024807961),(447,1139540462124204220),(452,874050954341973183765798420560),(459,1657393389933232205),(464,1139535512979595432),(465,15906709713),(468,9003105611887295520943),(472,12470404365078758055954),(473,981884784526180375),(474,12470512453668838203410),(475,139102986395829),(476,4612194984015662899229),(482,1860057022767980603),(484,133606435258534),(485,1842008533760155671),(488,71935698462054451558178876),(490,1022419930287661190),(491,4722659249834464329753),(493,106114617417873),(497,117657945636953),(498,102816619552880),(500,118209782390931),(502,1071984269831381206),(505,1288079524898250777),(506,103371201177185291808202822),(511,9335106468968929001672),(513,990912328974688403),(514,68916852234211894783967389),(520,1414199006430904349),(522,73450840742258798394654870),(523,9335142475223409205418),(524,1585335794821431325),(531,1441220604597854264),(533,999917328870596743),(535,73450656243293413999018188),(542,4722897960958096498713),(543,1017936122473537670),(545,11812593799),(546,133606435258439),(547,12618009843414642122777),(551,139103925928117),(556,508966138500882520),(557,864790096045736000),(558,11807051219843796566064),(573,1558314196654506013),(575,9335151504415446753448),(579,228711304478838),(580,2515266406971510306941989988876316),(581,133049564938337),(586,1139536064882999453),(588,138554169466976),(589,73450656103665879947215002),(590,138553297944732),(591,508966138500882524),(592,1135041811104497820),(596,14698602671),(601,16242262243),(602,1139539913106366621),(604,986391134678147211),(611,193521630584920),(613,864776898751496253),(614,38690127764705705200271402),(616,38690127764710654143643730),(619,130857253486758),(620,15168102569),(624,197919140020264),(629,8929070911221921120426),(630,193521630584924),(632,104580127014836859749089308),(636,35737752182829),(637,71947061702564464563639126842424090653),(640,119859250593819),(642,1540279456911474743),(647,1179729),(648,128651249950816),(650,38690127751168515153149978),(651,1585337444088897613),(653,13577380161132188737607),(656,1657386792527921249),(658,138554371817644),(659,130307833036972),(660,109412398897132852944322602),(669,562982392370012182),(672,1089995369269092553),(673,16309223605),(675,1103484725191131290),(676,134702725243034),(678,38690127764710654143512626),(679,842273747780214938),(680,117660630597718),(683,8412557569709195894923),(690,134706416558269),(691,16241401970),(692,8670951611526066602159),(696,71939498851661743324987531),(700,6937420967582946143707958096347154),(705,4612122917624391098390),(708,4612208489316584456252),(712,1089956879381520411),(714,1630361895557619754),(715,122608097353867),(717,104581381609640745281486940),(718,38689205305894383349358621),(721,125358889861273),(736,73148609174749205484634235),(737,7969898747490334834833),(741,233105056022646),(744,9335043396581228634280),(745,4612235522459623424029),(746,37783433390982036103823420),(748,30226576958603994689978395),(749,139103053611165),(750,213859441066002),(751,15237560103419438186538),(752,216058464321554),(753,27203266172774358056132626),(754,14315123789751604543522),(755,222655534088210),(756,224854557343762),(757,130853629116465),(758,133055806652539),(759,4169432579004432842800),(760,3514655),(761,3547451),(762,1022423230030520473),(764,34760307054594133097775138),(767,1288149352678916118),(769,133056611868841),(770,3514649),(771,3547417),(772,8670987650767372263578),(773,1540348728224276502),(774,3416349),(775,3514653),(776,3547421),(777,3383583),(780,5111697105610750441289140098834512),(781,16376324249),(782,3547423),(783,138550948356192),(784,139104530170044),(785,623968933220035450145755373656),(786,38689205287875586256584729),(787,237503102533750),(788,25942769225122153660684405521167855167062856146970),(789,869290946961055897),(791,1139544312159592629),(794,124259243778183),(796,68916963058801972490772634),(797,981853445559246938),(799,12550774955),(800,3383607),(801,3187027),(803,3547447),(805,247607352773352924822072737816),(807,3350841),(808,13356005721448725102683),(809,3416379),(810,11621998264422006079530),(812,869298093920854161),(813,1499286),(814,80273610948675),(816,864776897878794299),(817,3874140545991747928098),(818,15168037033),(819,8670996655769617359051),(820,3547457),(821,11745435793),(822,34458075653734221088358466),(823,123616834470152191827386402),(824,175926223011888),(825,14942313105852063088706),(826,1089951383434608754),(827,15052993570294320398402),(828,12550856870),(829,9335119983616638787799),(830,549504033309335640),(831,111230178284951945100533868),(832,139101174210705),(835,3481935),(836,3514703),(838,102816619528342),(842,3449175),(844,3514711),(847,80273610948720),(848,13356005721448725102666),(849,13577380161131920498736),(851,3514715),(852,1958123),(853,139101979648157),(854,563014831117656152),(858,102265051283483),(859,563014831117656144),(861,1646745),(862,35365286459720864111280180),(866,123616354638624696568184866),(867,9335146998616595030194),(868,3416427),(869,3481963),(870,1071959527396843686),(872,129205167055014),(873,238050374803478),(875,16241279057),(876,139102985822269),(877,139104060407989),(880,3416435),(881,3449203),(882,133605629862103),(883,856689267492560266759206354970),(884,133605831139541),(887,1026919683100868776),(888,11806492703664504242205),(890,8633918497494601515146),(894,73144218381231418582974486),(895,13288988841),(897,4722915986901880766544),(898,1094477525197996179),(900,230906032767094),(901,4612217505313005895728),(902,55313079163356184140275738),(903,963853889651286097),(907,71939498851665591682850984),(911,1139539913039257757),(921,810742502202212376),(922,13023950805777125031962),(930,139104597278893),(936,8966117539901095518355),(949,1089990971155439762),(952,819735405792378934),(954,139100838862941),(956,864771402066083904),(958,133605831123122),(960,963869287847886934),(964,80273610948704),(966,7822338331537795268742),(970,9335147005764158841032),(972,1139544861848600780),(974,1135006073687965820),(976,1094498968963309715),(984,508963939007823920),(985,38690127764679864059510810),(1002,7896044216647773003834),(1044,98967590600800),(1052,98967590600816),(1063,1504264404458881094),(1065,2629919),(1066,4722915986899733020720),(1067,1072112597870823700802581233689),(1068,12618090910408166268950),(1069,4722803380417380696086),(1070,227057742069878),(1072,4722915986901880766552),(1073,4722915986901880733776),(1074,1139536064883155144),(1075,4612217505313006092368),(1076,133603213631638),(1077,100617059221639),(1078,100617059246215),(1079,940905160060981640721525850171),(1080,235304079278198),(1081,1053962169773678616),(1082,12282380311),(1083,128657491705979),(1084,1094477525801844870),(1085,139104596893867),(1086,316949524692902574562702868506),(1087,127558516924591),(1088,15571017881),(1089,139104530088114),(1090,1053962171786944566),(1092,3514721),(1094,37782510941179012280967216),(1095,3449143),(1097,3383643),(1098,2892123),(1099,138553096355963),(1101,36876591366732486956941337),(1102,9335147001362890719400),(1103,129205167120559),(1105,33853022344527157685223464),(1106,2629943),(1109,16980418780),(1111,4353827965996116426774),(1112,391843957598208026),(1113,963875885588340800),(1115,869290946961080477),(1116,1135024766056366199),(1117,100617260753046),(1118,37176867300126197023129622),(1119,16980312245),(1120,3416445),(1123,114852675792886374056296508),(1124,14315123807345938333762),(1125,16980418748),(1126,16980533464),(1127,106115422896301),(1132,8781708627814328426662),(1133,1062978718233223343),(1134,1089988770453708864),(1135,139104530219186),(1136,133606502391978),(1137,130854166069423),(1138,3383631),(1139,2892111),(1140,3416411),(1141,133606435078322),(1142,139104530268376),(1145,12282355882),(1146,1134992872366907451),(1149,139102986404021),(1150,1094495120404332698),(1151,66196252509633430609363084),(1152,119857237196827),(1153,133603213631663),(1154,1071959527463968907),(1156,229),(1157,102816619372691),(1158,3481969),(1159,64986847178252377344000064),(1160,138553096110173),(1161,1071985917487980717),(1162,3383659),(1166,30226244885683271100547090),(1167,30225580694794831592177682),(1168,8781704123664878059658),(1169,1071985919098314891),(1171,130854568714413),(1172,13577776486146070151216),(1173,139102985756733),(1175,1139544860908855483),(1176,14020088508102268911676),(1177,1585320401054597185),(1178,13577366650333239574576),(1179,7084252354570109820987),(1180,1026942225639637192),(1181,12282175623),(1182,1089973376687399081),(1183,1071980969417171119),(1184,14496964777),(1186,4243142982560129671197),(1187,1094477526070542490),(1188,869297544030929050),(1189,12953428128),(1190,16913416361),(1192,134704335896755),(1194,247614305093047990156351782930),(1195,12987061823978179584025),(1196,76472675621893612420530262),(1198,8781677098768579002536),(1199,4722803382067185033238),(1200,999919527894032538),(1201,157236001456153),(1202,1094498968359362743),(1203,100617461899411),(1204,1558304301117038621),(1205,133606435135689),(1206,8412526041763226640530),(1207,837732760126152755),(1208,10588980570453130428442),(1209,36875447501963431344578585),(1211,15570804917),(1212,1441220604597829661),(1213,316948316947800696835816341526),(1214,129207449116875),(1215,106115489833113),(1216,4169450606599229489222),(1217,134702725243050),(1218,157234122432534),(1220,1004403334030155945),(1222,4722803380417381089350),(1223,114855922433359094091579452),(1224,1089968428347703360),(1225,106114214731921),(1228,1071984269831356616),(1229,228707009511542),(1231,133605831123154),(1232,57128644878783260614418486),(1233,1071985915675910289),(1234,106115422724249),(1236,6936818045462168944774),(1237,133606435102930),(1238,133604757135541),(1239,4722915970408535081015),(1240,4612122915974116999197),(1241,4612122915974116933661),(1242,38690127764679864059576346),(1243,38690127764679313699717146),(1244,1058448728716075162),(1245,38690127764677664767885334),(1246,999917878962176135),(1248,133606435012778),(1249,15827837887833084313622),(1250,1558314197728321565),(1251,1900633),(1253,1396163716999209010),(1254,157236001693722),(1255,1925342),(1256,1769641),(1257,139104530301148),(1260,316949525873638328063060754506),(1261,133605830877365),(1262,6862891416342430941211),(1263,133604757184693),(1264,1842008535437951003),(1267,114859759342613975515275317),(1268,11806492703664504217625),(1269,102816485294234),(1270,4722915986899732987952),(1271,819754099772031030),(1272,1751936542622105623),(1275,134155653800114),(1276,1139540462862344379),(1277,9335110967618539217053),(1279,576527830431776790),(1280,133605831155925),(1281,4722915986899733020728),(1282,1139544860908806301),(1283,9298230999068712870090),(1284,1089970077414260850),(1285,1139540462862295197),(1286,1058449279075868826),(1289,133606435135701),(1291,16980533417),(1292,139102986346675),(1294,1094478076094881962),(1296,563014828969910320),(1297,544757697290793403921059741836),(1298,1094478076094660755),(1300,8966176091094164095180),(1302,133605830910133),(1303,940873120095352198418110701660),(1305,972880335997214874),(1307,130857052070089),(1309,7121294495598012334134),(1310,133606435012781),(1312,846779546028187787),(1313,183624683593798),(1315,103366643761299),(1316,8006855301971831169081),(1317,76472970805842434749694106),(1319,8412584596254762442891),(1320,819714512789372982),(1321,98416425255046),(1323,8966135548799832473746),(1325,1094498968963571890),(1326,851282595832750218),(1327,73450582456316567458594962),(1328,8670960626972128403595),(1329,134155721171148),(1330,27112308775),(1331,8929066404873044705419),(1332,130857051955366),(1334,297259568256532498),(1338,12282355862),(1339,8929066404872709161106),(1340,4722803382616403951638),(1341,9664471121),(1343,73148203431966121018425546),(1345,1071952928380633222),(1346,1139539910891774106),(1350,197919140020273),(1351,9335151499467107565724),(1352,1026942225773822109),(1356,8781677105915740168367),(1357,1998937),(1360,125358889951436),(1363,1769673),(1364,71939498793112749145948328),(1365,824256600088977543),(1366,9335124487215729164461),(1367,102816283992218),(1368,15772377303),(1371,1071980970490773638),(1374,76473560948512811589664939),(1375,1441220604597854256),(1376,1900661),(1377,1139544861848338604),(1378,130307833036971),(1379,8781487944835316105354),(1381,1071959527396843674),(1383,1504261105521393734),(1384,579410346652172238706258886762),(1385,8634076146023963771018),(1386,8670987648018593210506),(1387,15972311079),(1389,106115422920864),(1391,1071953480082858119),(1392,1071953480082710663),(1393,100065222778967),(1394,134702725259445),(1395,139101174456496),(1397,1558304301117038618),(1398,8191345281055680061597),(1399,1139544311152943261),(1403,1053959970750283865),(1404,1089954680358510679),(1405,139101174358189),(1406,1089973376687440038),(1409,15973351594),(1411,130857521504425),(1412,122060220809417),(1414,6936818041062713122950),(1415,1818799),(1417,119311374590104),(1418,1441205211435073592),(1420,8412701704141543784598),(1421,16616688747295932750557157881045786642),(1423,139101174407344),(1427,1071953480082743435),(1428,12282380463),(1429,133602945179823),(1431,129666223359703027364331542),(1434,589328374592853540312551121064),(1437,15973703895),(1438,1139541010403442861),(1439,1071959527463968941),(1440,124806650757288),(1441,8412557571359201657000),(1442,1026919682631073959),(1443,106115489980585),(1444,500184299868763656465291255862),(1445,129205167063215),(1447,1842008533760188443),(1448,8191345281055143190685),(1450,129758144315562),(1451,129758144053323),(1453,133603213631623),(1455,8412557571358731853959),(1456,16980353237),(1457,1712329),(1458,1071957328373563527),(1459,8781492450084345192618),(1460,9298230999068712509610),(1461,118209782366355),(1464,1058452027854938281),(1465,11437499272096421175318),(1466,1139513522210095258),(1467,1053941280395296874),(1468,100617059377302),(1469,846779546028318867),(1470,1026919682631098536),(1473,16980533480),(1474,119853948862539),(1475,481935743770910742),(1477,1071952929722081323),(1480,117659959230487),(1481,1396163716999208998),(1483,963872585039691799),(1484,1288061932712206361),(1485,8966176069101918019757),(1486,11806492703664571342873),(1487,1751936542890541083),(1490,990912328639266843),(1491,1004423119869763607),(1498,13356212891979453653066),(1499,2373324208112046637570628149190690),(1500,138546787393617),(1501,106115020071065),(1502,123315045737123898500644930),(1503,837770148085809267),(1505,846779546430816403),(1512,106114214764689),(1513,133606434791593),(1514,15973458093),(1516,130853696299177),(1518,1139531664621674667),(1519,226506979418204),(1521,130854434480282),(1522,129205167079578),(1523,4722897960957827948566),(1524,190773858353270),(1525,247617327592114012559843278871),(1527,16912490593),(1528,1134992877668802653),(1530,1103512765757858006),(1533,106113677860960),(1534,37177678979385637403508761),(1535,134155251400856),(1536,1049464071731642537),(1537,1071959527396843665),(1538,83569393934360),(1539,1000285777286411091199117246489),(1540,1071957328373555345),(1541,9335147000265929572564),(1544,1139514622124294240),(1546,626465065573366618506594238632),(1547,1572993),(1548,100615112966278),(1550,105559626489920),(1552,1135026962529263709),(1557,123314123386407213708361757),(1558,576525629596852246),(1559,9297996781647895527547),(1560,133053390708905),(1567,66497856833787026402918545),(1568,9298023790046486437952),(1569,6493974569610130817105),(1570,20771215915288153484462613428554760226),(1571,9335079425928473149594),(1572,1103507265045233832),(1573,138550948356208),(1574,76472675437226785036771473),(1578,76473229064760865743806621),(1579,4722884429816101527578),(1581,138554170359931),(1582,128657491189872),(1583,1094478076094881946),(1585,16980025433),(1586,9298212975316300472413),(1589,986403777450582091),(1590,16309354677),(1592,133606233890995),(1594,8228234256805835194538),(1595,1558304301452582941),(1597,1026919682966642856),(1598,73148424621736776397291639),(1599,76473487305652255388516522),(1601,138554170097787),(1602,38690127764705705133301789),(1603,1139535513248047272),(1604,16980533337),(1605,1139544861848379573),(1606,1135026965348057115),(1607,102264245805083),(1609,15938549891768062181424),(1610,139100704661673),(1611,138554706968699),(1612,1139544312092524725),(1613,1139544860506161304),(1617,1134992875521319005),(1618,9298122867041077305433),(1619,100617394946216),(1621,98968060395688),(1622,8043649714780571410522),(1625,1022435325195247754),(1627,14564253847),(1630,1071980968410489001),(1631,9297969755651815989363),(1632,1135024762096869462),(1633,963853890657984601),(1635,7895909108658951888924),(1636,64683287418149527574257753),(1637,12282364079),(1639,134156727967954),(1642,133053390389371),(1643,1089973374606598168),(1644,1288077326143430681),(1645,8929093430319905046642),(1646,842273747645841542),(1647,10552501482747172421744),(1648,1062978719843737770),(1649,138546720432240),(1650,11585325460900115079194),(1651,1071985915743035565),(1652,106115489980589),(1654,11585104750433446281245),(1656,8929061900173704495227),(1657,133053390217312),(1658,102262836715632),(1659,106114617516192),(1660,128655343706208),(1661,4169446099150908645405),(1663,56825306493165181198278796),(1667,133605830647955),(1669,1026940026213728456),(1670,126039482375448200147902523),(1671,73450656243292862095245459),(1673,999917328870203415),(1674,114852565058373786924490781),(1675,130857656164554),(1679,3948017612971301068825)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2156505 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x96e16a8b3d0b7d 0x76c42e86d50319 0x28dc1908561009a 0xe942ad88cf01ea) (w 0x101c26a8bef0946 0x1b9412d85cd0abe 0x248c0d381fe831b 0x2ed414e41db8b9a)) (q (w 0x244435282d30d96 0x20ac1aa828708a2 0x2064418882d0a22 0x9b40c6436398b6) (w 0x34c12d81db06c6 0x13740c78b45155e 0x1024203856109aa 0x9c2af855b074a))) (q (q (w 0x1ba437284a30b9a 0x2234390402781ea 0x29ec38d871d0e5a 0x7940f581f5031b) (w 0x2d14001817b0ae2 0x54426e84d5031e 0x9b446f863512da 0x13540c78b450812)) (q (w 0xf0420384dd01ea 0x173425180270abe 0x314116417b8022 0x19441cd866c818b) (w 0x1a9448686cb0a62 0x2e14143845108f2 0x38406285111056 0x20643ec8831105a)))) (q (q (q (w 0xd940bd88270ffe 0x237c1908897065e 0x1ba42518539146e 0x156c2b083a5004e) (w 0x13540c78b4509be 0x157c20384dd01ea 0xff42c340c58b9a 0x9c062895102f7)) (q (w 0x1374206826e83b7 0x134c2c5422d8b9a 0x105426a425b8802 0x8b4134825b050f) (w 0x8b60ed80c50b9a 0x249a134c5cd050d 0x68c0ff42878b9a 0x442e6892083ff))) (q (q (w 0xd8c0ff801086c7 0xcec377826904b6 0x8b452b800900da 0x3d401380c503b6) (w 0x239c27640278946 0x24840d081e8818b 0x1b3400840f58b9a 0x20ac24c80c28343)) (q (w 0x17a0edc32f1032 0x75c37741ff8472 0x8b646f862113a6 0x12b211ccc210e05) (w 0x96e1aa8c210e6a 0x20843f580c91925 0x8e412d88250f82 0x89c1158ad1182e))))) (q (q (q (q (w 0x1c8c53d8c5b03d6 0x12dc5a081f50986 0x128c2e68b3f020a 0x9c2aa847f1682) (w 0x4415080d30dca 0x3260138b410c7e 0x2f5203cca9b00f1 0x9c5a080c90b9a)) (q (w 0x440cf8b668193 0x9c5a080c90b9a 0x2d041438ce88193 0x347c38d4239804e) (w 0x9a638c87110e4e 0x8e400842879842 0x18840eb89d28473 0x1b940138b4103af))) (q (q (w 0x1fcc070825a8677 0x21dc60b87d10fd6 0x323412d884686c7 0x6343914369904a) (w 0x96a0c6c1eb03ea 0x34343ef425b991e 0x12b4358836304b6 0x21dc60b872108ea)) (q (w 0x29ec43b8c1706d2 0x1954149425b8e46 0xab407081e5032e 0x1f6441587ed06aa) (w 0xa4e43b88191062 0x13c40698123187d 0xd8e4e28aeb06aa 0xd8c3ef8d0d0fe5)))) (q (q (q (w 0x12b435786b11126 0x21ba1b1cc1708ea 0x305c25686b11182 0x464593813e86d3) (w 0x196091803900ca 0x166c1b183690fad 0x305c25686af1126 0x15c12e831e86c7)) (q (w 0x210c3fa8765170e 0x1f2c40188370f26 0xbfc5dc839d0fc2 0x96c43b829306c6) (w 0x110c0328911031a 0x17340c684b104b6 0x8e4008833b0dca 0x128c0138b410192))) (q (q (w 0x78c267888080cb 0xcec0c680650392 0x9c5a084a30b9a 0x12dc00882390192) (w 0x12dc12d4065804e 0x8e406480270946 0x66e23a819a83c7 0x177a12dc2ad07ad)) (q (w 0x160c32f881f0c76 0xab413c808f162a 0x1d1c1e8873e84bb 0x1f041e887c8863f) (w 0xe74156831f04ba 0x1f5c0cd87de84bb 0x1cec04785828337 0x66c12e87bb0fd6)))))) (q (q (q (q (q (w 0x1b4c367419b873a 0x211c3a68595011e 0x97641287cf0fca 0x210c0478475170d) (w 0x1f843e587491042 0x65c149825d0336 0x8e425885cd03ca 0x12dc064889700ca)) (q (w 0x128c0f18b4103ea 0x1b940eb8011004e 0x75a032c0271682 0x7d438d419b8dca) (w 0x420f1c5cd00c6 0x19a40ea425d91c6 0x5d40c681e68527 0x128c2e6819b0022))) (q (q (w 0x2d04064823900ca 0x173456f4027804e 0x10042c5406583f2 0x4401384e50dfe) (w 0x3260c58010804f 0x22fa0c6c56b125d 0x9c3728a190d8e 0x5ee0bd855c8337)) (q (w 0x1fb211cc0270ade 0x1c8a12dcc1704b6 0x14ec18fc75f024e 0x1d04047825b05fa) (w 0x1f643e1861b01c2 0x80c110821d0492 0x15bc0cd88310472 0x8e601384a31032)))) (q (q (q (w 0x96e11c819b17dd 0x257c39681270ed1 0x277c3a682fd011e 0x1f3c20d83fd0862) (w 0x128c0cd8543104a 0xcee12d8239004e 0x9a21b1c56f004d 0x11d46678079024e)) (q (w 0xff44ef82fd06b6 0x96c19d83630a86 0x116212dc0270472 0x333c410881f0a16) (w 0x31b426f841b04b6 0xcec1b1854307fa 0x186c01384a30472 0x15bc30d425b86c6))) (q (q (w 0x27c03b4269804e 0x1e41fe8cce80ef 0x96c60b82390b0e 0x2444013856f04d2) (w 0x1f9203cc4a30336 0x66e47a87550582 0x11c292838714c5 0x47408d8b270062)) (q (w 0x128c2e68287006a 0x2bbc11c815f02b6 0x92c11086e500f2 0x9c12682230492) (w 0x229421340318022 0x20943eb827904be 0x1f043f5873f0766 0x54c0bb8920808f))))) (q (q (q (q (w 0x128c2e680470062 0x80c372807915de 0x441d482230442 0x186c013824d04b6) (w 0x2482023c027049a 0x58c11085cd0062 0x93400883a9008e 0x9c126861b004e)) (q (w 0x208417f85ee8063 0x1cfc26f827915ae 0x1f043f5861b0b0a 0x128c2e680470062) (w 0x9c126825b0472 0x11e1fe85428063 0x9c2b7803102f5 0x26b402380268063))) (q (q (w 0x316a013c0270062 0x161a018c01f13a6 0x188462d80310b66 0x7c02e801f18b6) (w 0xa945ce88728063 0x316c2e286210862 0x21dc0268227110a 0x1ae4334801f00ba)) (q (w 0x734018841b098e 0xc40c682168063 0x7c02e887718b6 0x8fc161403198ba) (w 0x13fc0218506808f 0x259c4368c1880bb 0x1ee42cc87cc80f3 0x5640ae8cf08237)))) (q (q (q (w 0x2644bd415382be 0x17242e28cf3073a 0x1bfc678417b8836 0x123c00886db155a) (w 0x14ac64b83590a3a 0x29920c6c01f002a 0x272c13385e704f6 0x1ae414580dd0c8e)) (q (w 0x168c66b84c70dfa 0x33cc04c839d031a 0x54c2e4817b0646 0x1f8c3cb88050836) (w 0x273c088801082f7 0x93c424817b0f9a 0x5ee00a801f1562 0xbc53f867b16a9))) (q (q (w 0xd74232846907ba 0x16fc52e8b54839b 0x123c0e683590a3a 0x85e0fd8b1e839b) (w 0x2ffc3dc8a191651 0x85c3e880bb04f2 0x78c38d895d0aee 0x1bfc334861d0c0e)) (q (w 0xc8c26386b90022 0x335c5cb839d06ee 0x17242e285a30fc2 0x106c0a98c97002a) (w 0x17343ed87d30ee6 0x128c127817b0b32 0x5ee00f85ed19e6 0x634198806519a9))))))) (q (q (q (q (q (q (w 0x4455686db19e2 0xc5c1ac851d091e 0x17b42e684a302f6 0x5ee64b8015003e) (w 0x1b6c0e489d119e1 0x147424785bf16aa 0x325c00a801f06b2 0x604098418d82f6)) (q (w 0x179c4e582670c5a 0x1ae414580dd0c8e 0x17242e284af0dfa 0x16643cb88050132) (w 0x147c2e083208263 0x162c2c383450aea 0x54c64b8015003e 0x5ec45f818d02f6))) (q (q (w 0x16643fb4153992e 0x10400c417b8fa2 0x2424432418d8aa2 0x20742cf87dc83c7) (w 0x21dc02080be8473 0x2fa127c15303c6 0x93c173425b8c5e 0x21dc12d8239092a)) (q (w 0x2382127c15303c6 0x78c43b824f10f6 0x93e2db81530ad6 0x93c54783df199d) (w 0x78c43b8239092a 0x61c11cc1530ad6 0x93e27188ec830f 0x15ac5c1834317fd)))) (q (q (q (w 0x61e0a981870472 0x8e40c38435049d 0x273c43b418782a6 0x1ce20c3c1870926) (w 0x320a11cc74d0b26 0x11140a9424f896e 0x14ac641425f9906 0x61e0c382698b9e)) (q (w 0x17340a9824f140d 0x61c44b84551906 0x78c2718b8284f7 0x15ac00984b710ee) (w 0x61e0a9818704f6 0x9ee25b89d100b9 0x57c0ac815d185d 0xd6451e815282bb))) (q (q (w 0x320c44b815d0b46 0x54c5e9801082bf 0x57e0af8c2f1906 0x6c2143c39d1895) (w 0xb0e6418153096e 0x320c16184b713b5 0x57e0af81530ade 0x6c62b789db0361)) (q (w 0x28a40af83eb1625 0xfac0ae8c8302a6 0x634333832a82bf 0x225c0c3815302be) (w 0x157a0afc15d1906 0x119c529806b027e 0xef44de835d0826 0x33a161c0270656))))) (q (q (q (q (w 0x8e2010c0210112 0x213c30f40898c4a 0x54a067c34f1896 0x222173cc83096e) (w 0x22630f834f0b8a 0x8618c80a10041 0x63430f82870111 0x54c0c3815f0586)) (q (w 0x97a044c8971906 0x8404480a189c6 0x295c190856f027a 0xb9c4cf85590abe) (w 0xd640a9815f02ba 0x61c2338c8306ba 0x12dc6834021912e 0x61c23380210113))) (q (q (w 0x8644b8c8302a6 0x1a1434a809107f5 0xb0c0c685c9019e 0x2841d2818702be) (w 0x54c01083bb0642 0x225c641815d06b2 0xeec19086bb0472 0xd640a9815d0042)) (q (w 0x162a010c8971906 0x68c61740cf82be 0x93c00881b119c2 0x139c62589810a12) (w 0x54c05080cf09be 0x28630f8c83069e 0x117c05089ab0641 0x320c0ae83590042)))) (q (q (q (w 0x9ea010c153112e 0x57c2e684b70362 0x33e0d8805c8143 0x320c01080a104d1) (w 0x96c026402182a6 0x139444e40a19432 0x61c45581d70142 0x845c181530042)) (q (w 0x285c44e402182a6 0x2864685855c8143 0x1df43c641538ae6 0x1bbc0038b41001a) (w 0x7a2006c1530016 0xe645de4153835a 0x17920aec4ab095e 0x60c2d789e7038a))) (q (q (w 0x18a20afc2f505e6 0x2fa45754187867a 0x7162e68b028347 0x1faa11cc2ab03a9) (w 0x42127c73f04f2 0x29da12dc5cd160e 0x30aa079c00501e6 0x97e2568933083e)) (q (w 0x9a600a82210099 0x9ee2f8802110e1 0xa1e2518027003d 0x2872161c2c718bd) (w 0x15ac02842e7858e 0xeac1d7832680a3 0x239444983910892 0x64c1a642f586aa)))))) (q (q (q (q (q (w 0x284c4b583208633 0x2d1456f8878864f 0x79c026801504d2 0xcae4828b4b1806) (w 0x7c4388863165d 0x7600e801e8677 0x173a1a1c58f10e1 0x22542244345804e)) (q (w 0xd8e297893e869b 0x20aa17cc2f91669 0x1bb405e41a38346 0x122c64240bd8cde) (w 0xda6411801f0036 0x2d2a12cc9e904b1 0xdde0d5852d16d2 0x4a417e899319b5))) (q (q (w 0xe6e04c88148703 0x19da1d4c4ed1091 0x218443184710732 0x21c444485170182) (w 0xed61e783b48757 0xd2c501860f030d 0x61e24288710ba6 0x1b5429a846f1255)) (q (w 0xf3e50687e28783 0x16120b0c1610999 0xd2a1e8c1ab1306 0x6ac4c143d7873a) (w 0x6c15687b287bf 0x1eca1f0c5670b26 0xff62b385930036 0xadc3b386590e55)))) (q (q (q (w 0xf843fb83fd054a 0xa0c01043e18f6a 0x21741e0870287fb 0x20bc1ce801b105e) (w 0xf8442683fd10fa 0x7ac3fb8c171092 0xf0417589908783 0xcfc11a43c18f6a)) (q (w 0xff6276882e846b 0x444143839b0f99 0x17a412f439b8f6a 0x208c2518815012e) (w 0x1e5c1ce870308ee 0x2174357883b100a 0x6c1758c170736 0x238c3e6425f905e))) (q (q (w 0x9ec1e087b5139a 0x20bc24585cd0036 0x8d433b427b8fc6 0xf4c23785e90b7e) (w 0x16c15283670e06 0x208c1ce867d0daa 0x21744ff89b70f66 0x9ec40a82870946)) (q (w 0x1f8c1f0884d1092 0x6c41d88050f2e 0x213211ac82f0916 0x11bc23a85091416) (w 0xda457580c30ece 0x122c00d84a31046 0x26407287cc84f7 0x23a4045827b102a))))) (q (q (q (q (w 0x54422899b13fe 0x65c11a81ab033e 0x122c3da801b107a 0x300c3954235905e) (w 0x22c04c87cd01ca 0x6c41e801513fe 0x20bc24585cd0f6a 0x26447987cc81cb)) (q (w 0x122c3da801b13fe 0x13aa13dc235105e 0x17343da815b124e 0xda61ef858686cf) (w 0x131c085841b1412 0x1abc1b388490f6a 0x4441cd81210c26 0x20bc3da80e504f6))) (q (q (w 0x281442640e5846a 0x260c35b846f0ece 0x28241ce84ed04be 0x7e44c88c031092) (w 0x208c35781c50e56 0xa1c251885d13fe 0x1ed400d80e5102a 0x8d4417848b0b9a)) (q (w 0x11bc0df826c81cb 0xa9c276884d0f9a 0x26440fa88491442 0x71439581eb03f2) (w 0x21744ff86af0116 0x20ec4028797050e 0x122c3da801b107a 0x3943f18235105e)))) (q (q (q (w 0x17a452183468217 0x27fc343809707de 0x131c27680210b96 0x6c41d88050f2e) (w 0xe6c09041bf8916 0x1ae4357861d10ba 0x8d6417848b0036 0x205411a81bf1091)) (q (w 0x39641780e50216 0x42e2e681e50f69 0x1ed441e832b0041 0x7b442441bf8b9a) (w 0x1f8c14288550416 0x1fdc41d88050f2e 0x6c24581230602 0x3f20f2c82f01ca))) (q (q (w 0x80c0f2829f02d6 0x20f4132826704ee 0x1ed40f3816301a6 0x6fc384888f0b9a) (w 0x39409183010fee 0x3f600d882f0916 0x4540128a911045 0x1f8c01a802d01c2)) (q (w 0x2824041854f00f2 0x20f407e87cd1812 0x39406985cd0f6a 0x39408f810b0246) (w 0x17c133402d8e56 0x65413980fd82c6 0x189c12d888f09f6 0x1f3404c832b0e12)))))))) (q (q (q (q (q (q (q (w 0x19401186751216 0x122c00d883d100a 0x20542e687b5120a 0x1fdc06c88230946) (w 0x39406b87e30702 0x3f40f3410b905e 0x2641958709111e 0x282411b80790f9a)) (q (w 0x128c48288150216 0x36406b88230fc6 0x2014395802d0ece 0x17343da801b107a) (w 0xb641780e50916 0xddc1e884cf0da1 0x543da8c63192e 0x26e41248a0c80f3))) (q (q (w 0x1e409887e301fb 0x7e44248a09073a 0xa1c3e688150e56 0x34c3da80150222) (w 0x24a203cc82f01ca 0x106c42e86d503d6 0x20bc245801b10c6 0x1b5c01680791092)) (q (w 0x1f8c2a78766805b 0xff2085cabf0582 0x1f34085884d0eea 0x226c4248a09054a) (w 0x1cac4c881f910aa 0x1e442e865f0d5e 0x122c3da801b03d6 0x1d2c41780e501a6)))) (q (q (q (w 0x318c4304079805a 0x42e417848b0036 0x23ec23783fd1091 0x122c42e86af054a) (w 0xf3a098c01b105e 0x34c3da80150512 0x3940988195854a 0x24407183f68263)) (q (w 0x1fdc40a82ad15f2 0x1d9c41186590946 0x1ed407c847508fa 0x1c2434a82a50e96) (w 0x654395801b0916 0x21341d4882f01ca 0x65442e86af0262 0x20bc072848b0036))) (q (q (w 0xdbc35e40e3805a 0x16b42d7833d0846 0x1d2c402870310c2 0x20bc245885d0dee) (w 0xe3411d40f98036 0x205457c809110c6 0x3e423a88230946 0x1d2c417848b0036)) (q (w 0x545a58c9681f3 0xb43da884d01f2 0x4c6071823700f2 0xb8c0dfc5910fc5) (w 0x1a043fb41e585a2 0xa2c3b38bfd0e56 0x205450687e301ae 0x5408882870f9a))))) (q (q (q (q (w 0x1d2c07280d30f6a 0x23ec237810a8223 0x38c09881e50222 0x1f32071c02d01ca) (w 0xbec3fb8b9d1312 0x6c088885d0cbe 0x1d2c417848b0f6a 0x38c5048079005a)) (q (w 0x226c13c81688217 0x1fdc4c487cd011e 0x654384888f05f6 0x17343da801b0216) (w 0x1d2c41780e50916 0x38c5048079005a 0x8410189b88217 0x9e450188bd002a))) (q (q (w 0x6c4c487cd011e 0x394069848b0f6a 0x1e4016874b105e 0x1e615280e31412) (w 0xb840df41118216 0x42c08887f7059a 0x9d4131410b81ca 0x1c2407c888f040a)) (q (w 0x122c00d87e3192e 0x23c085884d105e 0x52088c02d0e96 0x205457c88610192) (w 0x36424288230946 0xa9408882cb0ece 0x20bc072848b0036 0x42c42680e31412)))) (q (q (q (w 0x2d1c01680410f9a 0x3660718a090f6a 0x44600a8a0d192d 0x1f3404782791375) (w 0x6c14f89a90406 0x27a407c41318f6a 0x19409887e3055a 0x44442e872b0cbe)) (q (w 0x34c24587b50036 0xb43a5882f01ca 0x42c42680e31412 0x1fdc03c80d90fee) (w 0x249c3da402d81b2 0x392032c02d0b9a 0xe3c0b04079823e 0x278435f86910af2))) (q (q (w 0x18c0e28845032e 0x1e5c384869500f2 0x374245801b100a 0x38441184a3102a) (w 0x17340168b3f0fc6 0x6e41780e50f6a 0x6c00a871f0221 0x35c07087671046)) (q (w 0x17343da8b3f0fc6 0x19401680e501a6 0x6c0fa872a8037 0x30200dc7b5005a) (w 0x6c051402d8796 0x1960bb86d08037 0x27fc50182851375 0x19e203cc2eb182e)))))) (q (q (q (q (q (w 0x86c57e40a382ea 0x3060518b2902ea 0x14cc14785a50a95 0x1b542f986e105de) (w 0xf14313899b13c2 0x65c26f84b1136e 0x5c5b2837109ba 0x1fd40a981eb0ef2)) (q (w 0x8cc13782371996 0x1f9c3bb8c170182 0x1f44274852f02ea 0x5ec00d8b290406) (w 0x1e8c02088dd0146 0x74c47040178082 0x332c0c88c7b08b6 0x1043f883c9043a))) (q (q (w 0x9ba060cb2902ea 0x6b463d821b121e 0x1043f8893d11e6 0x30459480a302ea) (w 0x1e8c06080171996 0x160c3f540178082 0x1fe43f6846d073a 0x10fc65b840b117e)) (q (w 0x14bc0ba8041156e 0x12cc3fa808b06c6 0xc02087a3002e 0x31ec017803304de) (w 0x1f4461881e71242 0x5c29781750fe2 0x2b82017c0410f46 0x2d0c1378b0d197a)))) (q (q (q (w 0xbc0cf82970536 0x12cc29781750fe2 0x2ca402087a3002e 0x1e8c47980410f46) (w 0x10438e402f8082 0x7e4595845a8067 0xbc02087a303ea 0x1043d18ccb0066)) (q (w 0xce2f18120805f 0x263a015c02b159d 0x11cc46440c1855a 0x123404240d988e2) (w 0x296c00d40858922 0x3962eb874881c7 0x59c17385731579 0xb3457381f703e6))) (q (q (w 0xb3415d8a0c81f3 0x3cc22b89ce8217 0xa74523810b027a 0x2b0c50681ab0206) (w 0x3e41668041125e 0x15dc0fb816715b6 0x3ce57381f702ce 0x3e4079819f082d)) (q (w 0x175c3e140f38082 0x3943a040f98f96 0x1d2404987ca81cb 0x3ce07980108207) (w 0x6a085c4c91891 0x5c40a741118abe 0x1f842eb87d88263 0x1d942eb875e829f))))) (q (q (q (q (w 0x20e42eb882882c3 0xabc104829082cf 0xd2428e893882d3 0x15dc2c285bb0b7a) (w 0x6a0bdcc1705b6 0x2fc00d41959106 0x2d1c2278166817f 0xbec60b801103e6)) (q (w 0x2a8445f41bf982e 0x232c0bd88be83a7 0x305c5a38167037e 0x7cc673417b8022) (w 0x440df852d02f6 0x2c1c2c2417b982e 0xb6c16f831d1552 0x305c2da80110a5a))) (q (q (w 0x2d8460041bf82f6 0xb7c68b8aa90b0a 0x4429685b505b6 0x7960df817b182e) (w 0x25f40df85690021 0x2c1c2c541bf83ca 0x39400c843103cb 0x440208b99139a)) (q (w 0x10407c85f1182e 0x53c170816101ae 0x39660b817b059a 0x39432b81c3017d) (w 0x3e40a7816101ae 0x1040df88ab1552 0xb6c17082df054a 0x14b460b817b059a)))) (q (q (q (w 0x7dc0b340e58022 0xb6c16f801101ca 0x180a072cc1702f6 0x440b381590142) (w 0x305c0bd82db05be 0x52050c32f01ca 0x24002804d10f2 0x3e6382801a81cb)) (q (w 0x1f843fa866110a9 0x2fac4ff414f8142 0x566050870310c2 0x1eec04c8c1d14f1) (w 0x564066804d044e 0x2843f787e70eee 0xcac0fc845a82b3 0x9a4008871d1806))) (q (q (w 0x2d3c1a341618fe2 0x5843818861072a 0x1ddc0ac80d70fa2 0x56605087ef0fce) (w 0x47c5a78be71855 0xbc3dd41618142 0x1ddc0b089cd02cf 0x17c43f487ef0fce)) (q (w 0x1fd20bdc0a110e2 0x6fe30986af098e 0x32240df81611399 0x33402682270f76) (w 0x17340ac8c4102f6 0x1fbc3f387770eae 0x22ca066c0270fd2 0x3343f64159805e))))))) (q (q (q (q (q (q (w 0x5c066c02702b2 0x268c0f2845a802f 0x442a185cd0e3a 0x22ba0bdc0cd0836) (w 0x62c3e880d7088a 0x9c3f485cd160e 0x116c4d1871c837f 0x3f43e842058b9a)) (q (w 0x216a07ec0d301ae 0x6fc10280fd183a 0x2640bd80110142 0x56406680170f76) (w 0x9c3f487570fda 0x302c50088cc802f 0xfb2066c02718b6 0x22ac466822d09ca))) (q (q (w 0x9c2e6856b0026 0x13945f186ee81fb 0x161c2e683ed098a 0x334013855908c2) (w 0x5ee026802104d2 0x2b2c0bb80f104a9 0x440cf85cd03d2 0x8ac4e886ef037f)) (q (w 0x8413480cd01fa 0x2fd40bd84c9009a 0x33601385cd02f6 0x11fa07ec04d18e2) (w 0x2d040df84c310ca 0x9a407e84e509c6 0x3342aa80210456 0x148c02840fd809a)))) (q (q (q (w 0x2d041d0847f0b76 0x316c50b80270986 0x9a4066855501fa 0xc02066c04d0042) (w 0xc0207ec5cd1532 0x7d44ae417b83f6 0x6c20dfc5cd03f2 0xef400d41b1896e)) (q (w 0x81610e801a83f3 0x6a10dc2210035 0x15bc00d421d8446 0x88e2b9801a8443) (w 0x6a115c55b0035 0x157400d422d8ab2 0x8d625b801a8467 0x12ca12ac8790035))) (q (q (w 0x155400d425f8a72 0x9a605082f684c7 0x12ba118c5390461 0x28425542758142) (w 0xa262b5801a84f7 0xf1a145c3bb0035 0xf0c00d428f8a72 0xa7605085348537)) (q (w 0x16ba157c0a10a61 0x28429942bb8142 0xb7e05085aa85a3 0x16b2173c0a10959) (w 0x89c00d42ef8142 0x8be29c822e844f 0x6a17bc56d0035 0x28417942298452))))) (q (q (q (q (w 0xc76050853685e7 0x6a197c0a1118d 0x284430433d91fa 0xd9e4b2801a86c7) (w 0x26ea1b7c0a11319 0x274c00d43718142 0xe6e050885a8703 0x26ba1d0c9ad0035)) (q (w 0x28442e43a98142 0xef605086268777 0x266a1e0c0a10e11 0x28443843c38142) (w 0xf3e05085ca878f 0x6a1e8c0a113fd 0x150c00d4247848e 0xfb629c854087c3))) (q (q (w 0x6a1fec0a113d1 0x297c00d44078ea2 0x102e05088628813 0x299a206ca2d0035) (w 0x14e42b2440f8a72 0x1116512801a882b 0x1c0a224c0a109a1 0x28453c444b8142)) (q (w 0x113e5ad801a889b 0x6a22dc5391299 0xd6c00d44659706 0x11a63ca801a86b7) (w 0x2e7223cc0a11369 0x2e6c00d447f8142 0xca6194801a8917 0x6a246c0a110a9)))) (q (q (q (w 0x233400d44958c42 0x12b64ed801a8957 0x1eca257c9c10035 0x2845f344b38142) (w 0x10f6050843c896f 0x31f2261c53909d5 0x28f400d44c58a72 0x13460508c568993)) (q (w 0x1672269cc990035 0x14e449e44e78142 0x13c63d0801a89d7 0x276227bc0a11859) (w 0x343c00d44ff8142 0x1446683801a8a0f 0x6a24dc49b0035 0x28428b442f885e))) (q (q (w 0x148e4a3801a8a2f 0x6a292c0a113d9 0x23b400d45319816 0xdae29c836a8a67) (w 0x6a29ac0a10de1 0x240c00d407380e6 0x150629c8c7e8a6f 0x2ea28ac0a10a29)) (q (w 0xf2400d40bb8142 0x150e05088568793 0x13322a8cc6d0035 0x28406144cd8142) (w 0x154e4ef801a8187 0xf1214cc0a10531 0x28433f43c58142 0x66605081988aab)))))) (q (q (q (q (q (w 0x8ee29c80a10475 0x13ea009c0130035 0x28438644fb8142 0x146e050851a8ab3) (w 0x6a2adc0a10c31 0x21a400d41018202 0x157e29c876a8abb 0x5200fc539003d)) (q (w 0x14e410c40158a72 0x159605086228433 0x105a2a6c0a10a99 0x267c00d44178a72) (w 0x75e0eb801a8acf 0x6a2b4c89d0035 0x14e408d456b95de 0x15b60508a028237))) (q (q (w 0x6a2b7c0a1145d 0x2840ae4027804e 0x15c629c85ec82bb 0x6a0e6c5390399) (w 0x284351400d801a 0x57e050815e8ae7 0x6a067c0cf0035 0xb0c00d405180a2)) (q (w 0x226044801a8587 0x6a193c3270035 0x2840d14345868a 0xeae05083aa8347) (w 0x2f212cc0a104b1 0x2840c340bd8142 0xd0e0508342830f 0xcee05085390675)))) (q (q (q (w 0xaa29cc8eb0035 0x284060402b8142 0x216042801a8143 0x6a060ca170035) (w 0x33400d4017802e 0x6e0d8801a819b 0x17343778b4109ad 0x135e33087e08363)) (q (w 0x23fa2c0c4350b85 0xce456745838246 0x1abc24f88e505ea 0x1f243e782e70a16) (w 0x1dbc3e187c10f96 0xbd600a857d0f7a 0x15b219cc1f915a5 0x30c3e4449f84f2))) (q (q (w 0x16461ce836e8b1f 0x1f643dc857d0cf9 0x15842aa45938fc2 0x34542b782a50f76) (w 0x273c3e4850b1262 0x1f3c251858d0f96 0x2304359890d093a 0x11bc3a9827b0d62)) (q (w 0x1f2224ec7c30836 0x9ec357889312d2 0x43c00845558836 0x127424787c10aaa) (w 0x1f1c2378aa10f86 0x106c33e410f8ea6 0x27bc0cf8416893b 0xedc2e784010dfe))))) (q (q (q (q (w 0x100c3e044178a5e 0x2414221847b0ee2 0x1754357853d1126 0x26cc242841903d6) (w 0x14bc20b87cf0582 0x43c3a9841b093a 0x130a201c7cb0f86 0x27e41db8b470086)) (q (w 0x7ec17d4043859a 0x27ba095cadb0256 0x116c51d812b020a 0x100c3dd80430a5e) (w 0x1f3a021c431021e 0x7c2c68015057e 0x443e38aa10086 0x11dc25487c08087))) (q (q (w 0x2cc4c2410f8ea6 0x187430882f301ae 0x43c13d86b90cd2 0xaac20d84310e6e) (w 0x1f0c02187b90ea6 0x19f43e540b38022 0x46c095c41b021f 0xac2201c7c30086)) (q (w 0x33ec3e0447b8946 0x1ee43e487cb08f6 0x11ee3a987c30086 0x7ec10b80631551) (w 0x2c3c20086ff0e32 0x2d5a10bc52b0f8e 0x224c14a82c5032e 0x9ec35c86af0be6)))) (q (q (q (w 0x36c27384770a8a 0x1f0425181cc81b7 0x106c28e821701b6 0x1eec021811b0f72) (w 0x2a843a987c30166 0x2ce23d84030f8e 0x17542f9853f0821 0xadc20c84850d72)) (q (w 0x106c20180b30f9e 0x10c08d87b90ea6 0x131c3e540438f86 0x14c00840b38836) (w 0x24ac14e405383d6 0x1f2c1ce80530ce2 0x1eec1db80a513de 0x24343dc801501e6))) (q (q (w 0x1acc33483c50776 0x15ec05986b90d5e 0x14e23780430032 0x2832059c7c70b45) (w 0x258c06480d3188e 0x1f1c15f80b30e6e 0x15ec1b1811b002a 0x1ae430e80430032)) (q (w 0x44029841b04f6 0x2cc00f83628167 0x642bd841b00a6 0x1f0a029c7c30086) (w 0x16343a9841b0ba6 0x642bd80530f9e 0x1a541e040438086 0x42029c57b10b2))))))))) (q (q (q (q (q (q (q (q (w 0x163400a87cf13f6 0x10c2b880b3803e 0x1a4550828e81b7 0x1f1c08c811706fa) (w 0x1a61ee804301da 0x645c8857b0331 0x4541be8aa0839b 0xf7403482cf010e)) (q (w 0x3b43e38b5115da 0x10b454840698086 0x106c3e381cd00d2 0x10c07680db0f86) (w 0x12a043c43100d3 0x124431c828f06fa 0x168c21a843312c2 0x1f1c0768069010e))) (q (q (w 0x177406c404b8086 0x1eec4998363066a 0x1ef43b787c5134a 0x1abc3e180430836) (w 0x25c34c83f50776 0x642bd8053078e 0x1a621887c10836 0x288a043c57b0879)) (q (w 0x125c2df83b7070a 0x1f1c16b8aa10852 0x1cdc04380190086 0x7363e1804b0f82) (w 0x3a40908d130ee1 0x1c6401d811901a6 0x187402180810abe 0x1f3c55081e10d72)))) (q (q (q (w 0x1f0c20d804b0f82 0x116c4f740818f8e 0x10c0408a23007e 0x73421487c71542) (w 0x1f0439b80870032 0x4201fc7c30096 0x13fc3e5834f1692 0xa942c482bb0a7a)) (q (w 0x78435888c108ea 0xbd446d80108103 0xe0c1bc87cb073a 0x1ab45508081007e) (w 0x640e687cf08ea 0x1f040348737010e 0x1f0c20d87c70096 0x8d4009403f81b6))) (q (q (w 0x1a630e83bc8097 0xb42043c23506ed 0x146415d40db8daa 0x736271853281d3) (w 0xca210bc2db1051 0x1024071851100da 0x15ec550801881c7 0x4ac3e1428f8f8e)) (q (w 0x1f0a147c28f0257 0x2cc08d410f821e 0x46e021828f0167 0x4aa059c0b30085) (w 0x4ae05980190af6 0x2b54506806507a9 0x137c1a887ca80cb 0x1943e4825f09aa))))) (q (q (q (q (w 0x2043598a41121a 0x1f042e686ad03c2 0x1f3c24b841680cb 0x106c251840100ca) (w 0x2cc08d87c30086 0x10dc58780658f3e 0x1e7c08d831b062e 0x20409187188103)) (q (w 0x19409540438086 0x1dc201fc043007e 0xeaa021c0e701d6 0x1f1427b808d0bd2) (w 0xa42032c7bd0ede 0x16442a2851b1256 0x224c35c85f308a2 0x131c359890d0d5e))) (q (q (w 0x140c1528ce48103 0xd543e4851d0b7e 0x3643e78081069e 0x1ef43e2846f08ea) (w 0x131c35c85f30f72 0xa540dd819c8103 0xb7457585450522 0x17742f386330102)) (q (w 0x1abc04685f31126 0xe74263839b0d72 0x3843de876f0f96 0x10c439b80650a5e) (w 0x2cc01f87b90256 0x1e7c20d87c30236 0x137c56082de807f 0x1acc48683510a16)))) (q (q (q (w 0x4aa032c6b11182 0xfc3e0879f0952 0x206583895c807f 0x45c12580670461) (w 0x924117408d853e 0x20a422c88388167 0x137c272841b0a12 0x16142c385b90e8a)) (q (w 0x6b412f40eb97fe 0x164a08dca83156e 0x1fe2095c7d90faa 0xf0a0cec19b126e) (w 0x78649881ad9182 0x21aa029c01f00a5 0x35c26840a98152 0x9261dd8bde8463))) (q (q (w 0xf1a125c34d05cd 0x66c3e8428f9386 0x10c4057419b833a 0x2be02080030156) (w 0x293a0cec1930b16 0xc642c542919212 0x6741488113006a 0x10400180ab024a)) (q (w 0x2ac09280d1015e 0xd605780410006 0x2a089c1251295 0x49418181131282) (w 0x2ac01a8083015e 0x2e48480410006 0x2c05789d10521 0x3440c9858a8017)))))) (q (q (q (q (q (w 0x25fc0928291020e 0xc05580af0016 0x242419040038082 0x1e48480068017) (w 0x91a01ac90907fd 0x242454840ab9212 0x41e48485a2815f 0x2c62089c9091495)) (q (w 0x24245a141939212 0x91e4848b5e833b 0xca2148c90908d1 0x242462342b79212) (w 0xb6e4848b7c858b 0x69216ec9090989 0x242428341a59212 0xc0e484849a85bf))) (q (q (w 0x10ba18cc9090aad 0x2424178431b9212 0xc86484895c85e3 0x31ea194c9090809) (w 0x242438b434d9212 0xde64848b4486ab 0x15a2080c9090201 0x2424006437d9212)) (q (w 0x1464848050801b 0xbe2193c909064d 0x242419542f99212 0x21648480848657) (w 0x3f20dfc909037d 0x24240e940fd9212 0x38e48480e283a7 0x85a040c9090101)))) (q (q (q (w 0x2bec18082fd03ee 0xbf40fb82d8842f 0x6216cc8b70602 0x15f42bf852f068a) (w 0x1f0c36a83bb0707 0x2062037c06f0082 0x8c43ec43c59676 0x20a426f82c70aa2)) (q (w 0x7cc152875f05a2 0xbf416c81eb03ee 0x1f0c24c806f0602 0x1be10b882d0082) (w 0x97c17d866505f1 0x5ac41441f380de 0x273406982c303ce 0x173c08280270032))) (q (q (w 0x20c41a185f103e6 0x7ce41580410f86 0x7ac0fd850f0e15 0x20c4415882d03e6) (w 0x7de0138b0e83e7 0x1c8a10bc0410705 0x1f0c10b81f302fa 0x35c18f417d8082)) (q (w 0x642bf809907a2 0x1f6467c80410f86 0xf120f9c06f02fa 0x1d0210bc7d909ee) (w 0x1f0c10b808f17f6 0x15f41a242178082 0x1f0c0be81f3042e 0x1be297806f0082))))) (q (q (q (q (w 0x65c09789eb1051 0x4be35084f30962 0x1841e6833f1239 0xe2c14783f910ce) (w 0x300c097838f06a6 0x209c3ff87870a5e 0xf4406983c70d32 0x12642bf80990e46)) (q (w 0x20ac24386c91062 0x1252030c57f00de 0x2e92097c2d70926 0xa440f183a506f6) (w 0x106c21a81070a0a 0xf4413c84ab0e82 0x184097875f09f6 0x1ffc1e383bd0d32))) (q (q (w 0x15fc141806f0fda 0x6441687c30132 0x12341ec8bb680c3 0x4be08481e10ada) (w 0x40429880610021 0x1f6406b83d080c3 0x642bf809900c2 0x12ac3a08a490866)) (q (w 0x1fb43e1827908ca 0x14d4429898480c3 0x91c33c417d8132 0x182a0f9c15b03c3) (w 0x1fea10bc7fb0132 0x8c62be857f004e 0x11fc4b182851395 0x39c08b424784f2)))) (q (q (q (w 0x8c42e74285815e 0x1ffc062884e8463 0x316183830508de 0x1a1c147c84f0ffd) (w 0xc1c18282170d2e 0xa1c4e742179006 0x21a10bc015042e 0x95c01082c3817e)) (q (w 0x3342e742d18f4a 0x1e94297821705a2 0xc141474217878e 0x85c3448803060e) (w 0x85c2978230842f 0x21d430542178f4a 0xc1442786850d2a 0x89c10b87bd060e))) (q (q (w 0x8c63ff82170f7a 0x213c3438021079d 0x8c43ff8307060a 0x142406283808463) (w 0xc2c35084ef100e 0x1ffc42786830d92 0x159a062c305060e 0x5e4534800b0516)) (q (w 0x1741ac835d0cba 0x8d427884d9095a 0x172406288010a56 0x200c10b87bd0462) (w 0x19741ae805c818b 0x14ac11a84f109b2 0x7e41d080270856 0x12aa0bcc2170f7a))))))) (q (q (q (q (q (q (w 0x200435088070156 0x1b24062830b02f2 0xc1c3ff884f0d06 0x92a055c3051006) (w 0x201a062c309060e 0x31420d84750956 0xc143ff839d06de 0x7440187fd060e)) (q (w 0x1aa405582170f7a 0x173a062c345003b 0x314252401d803a 0x33b200ec01d0156) (w 0x2e2c18e40ab8556 0x239436486d509ea 0x200c427839d0d06 0x1ffc1858307060a))) (q (q (w 0x21fc26f852f02ea 0x1ef400e84e904be 0x200a062c7a5042e 0xc1c1828179909e) (w 0x19a42f5826883f3 0xc1434581788463 0x15ca0bcc7ff060e 0x9a411b88030cc6)) (q (w 0x7ac1a686710552 0x1b440f387d309d6 0x1f9c186877b11e6 0x5e433480c51002) (w 0x14bc0fc88e50daa 0x1043ff87a502ea 0x31600e82170f7a 0x16643e9889f0029)))) (q (q (q (w 0x85c3de801d018a 0x3cc3f6401d8f4a 0x26c43a940c59062 0x5e62bf88b90f86) (w 0x1ee43a983f11309 0x184c1de857f02f2 0x5c179865f0cd2 0x2020bcc18d0336)) (q (w 0x79c0e383c90036 0x5620f4c5cd03d2 0x5660b3857d004e 0x17a20b3c01d0795) (w 0xeac0b3812101be 0x1fb43bb87ef0e76 0x7e600e83bd0c3a 0x85e0e289eb037d))) (q (q (w 0xf42125c2cf1785 0x1292147c741011e 0xefc0c942d1804e 0x5dc54142d780da) (w 0x2d520bbc52d0da2 0x5400f851d06b2 0x2b2c4f5832085f3 0x62e29681ab0316)) (q (w 0xfda17ec9710241 0x7fc5c943018bb2 0x187432389cd04ce 0x13941e441ff803a) (w 0xc1e2e688d8860b 0x17340b781cb09b5 0x394641416f89ca 0x20dc622884a8397))))) (q (q (q (q (w 0x1c6418e82770f26 0x1494246858b09be 0xf3c486850f0896 0x2a9c0054309803a) (w 0x12ac2bd83bc8617 0x9d4173841b17e2 0x1c8c251818d0a1e 0x1c941af430d8042)) (q (w 0x744c280970e2a 0xb9c38984830e36 0x1c8c251818d04ea 0x1c8c53d830d0c3a) (w 0x1c7410180aa861b 0x22c38c804104da 0x1c4c06b8985139a 0x18742f980210e36))) (q (q (w 0x128c0c6830d0d72 0x9b621082748157 0xff4338827f0d89 0x15fc1de430d8a6a) (w 0xc344b9431f8c3a 0x1f2c020802f09ae 0xe743c988371856 0x1abc13d865f0732)) (q (w 0x634010831f0c26 0xe743f0801d0946 0x1d941ce84a319be 0xc361ce8749073a) (w 0x2ec15485e7180d 0xbc0ea80dd07fa 0x1d3c3a980910736 0x128c0c687610eaa)))) (q (q (q (w 0x1ae4303861d0cd2 0xba18fc01d04ea 0xae458d42398472 0xbc0ea80d50176) (w 0x1dcc5cb87b90736 0x19a418f8cd90fb6 0x128c0c6857f0c0e 0x7413a86b90c3a)) (q (w 0x1cbc11c87368573 0x19f42bf82b90e72 0x1ae4334861d19be 0x128c0c6830d04ea) (w 0x15fc20542398042 0x5ee094817a8573 0x7ac186c1970389 0xaac06b848d0966))) (q (q (w 0xc7e4f880d88557 0x173456a8923081d 0x36419b802a867f 0x19e2015c01d094e) (w 0x25520c7c58b031e 0x34c0c54343803a 0x12ba1a9c9cd068b 0x4421aec9cf08c6)) (q (w 0x5c434f82550536 0x8d420682db060a 0x5c601081af034e 0x2940d3851f0219) (w 0x4360b681f3000e 0x33720b6c1a70985 0x22ec00841af8b2e 0x15b2182c7cb03e7)))))) (q (q (q (q (q (w 0x247a1afc7f509ae 0x53c10481b90306 0x1e4c23c84b306be 0x33d426b87e1106e) (w 0x224026414f803a 0x1f2a026c07119ea 0xf441558099005e 0xbc2bf8304805f)) (q (w 0xac42518813009a 0x3bc07387e10eca 0xbe069806b00e2 0x1360cb88f30021) (w 0xab4026887505f9 0xa6c11481951096 0x172425188130af6 0x1c602087f50fc2))) (q (q (w 0x11b4044c23506c1 0x2414d84f112c2 0x29c0c940e7805e 0x15ec053c813077e) (w 0x243e5807101ce 0x25840444071805e 0xa6c25180e3067a 0x95c2bf857d1026)) (q (w 0x1c6017800900e2 0x19c417981830429 0xbba044c6690be6 0x1b3c38084f518d6) (w 0x20e40db804d0112 0x212c15680e702de 0x158414482211086 0x1fd411984b1046a)))) (q (q (q (w 0x10411482df09e2 0x1724017883704ae 0x101a026c29b0fc2 0x15fc40984a3010a) (w 0x1f2a026c04d0f96 0x2162be857b014e 0x2403886b5009a 0x24042404d805e)) (q (w 0xf9437a4071805e 0x204c2518338810b 0x8d404287cb0afe 0x1c412a829b0222) (w 0x1340178009000a 0x2c216831a809b 0xadc036823307ce 0xa6c017846712c2))) (q (q (w 0x40c661819880db 0x1b4409802f009a 0x9406840718042 0x12842c340a78246) (w 0x29a028c10700a2 0x119c02880af00fe 0xa6c0178961020e 0x20b4038872900da)) (q (w 0x15840d682ee80a3 0x8a43fa8233055a 0x212c14d804d0082 0x11bc0ca87e11896) (w 0x144114802f08ce 0x95429c40518536 0x2414d8051000a 0xa6c017800915a6))))) (q (q (q (q (w 0x13f427a884280a3 0xbbc237846b069e 0xeec1e786f70d96 0x72a036c1970962) (w 0x654425806d02e2 0xa9408880f9009a 0x8cc2b0802f088a 0xa6c002800904aa)) (q (w 0x11bc1c5844a80db 0x65c266834f08d6 0x444258882d005e 0x1c6421804d0536) (w 0xab4008817b0fe9 0xd8c177872907c6 0xeec37b882d0946 0x143c0fa81c4814f))) (q (q (w 0xd0c37f83911072 0xd8418b83310022 0x120423e846b069e 0x65442580a708de) (w 0x15400480050442 0x204c01788370f26 0x1b43f0882d0946 0xf1c34482330ac2)) (q (w 0x1c414d8051009a 0x1c614d8111046a 0x223c1338163156d 0x98c40980990782) (w 0x14425185cd009a 0x8a43e580050406 0x82c3fa40a780e2 0x13940d881b703a2)))) (q (q (q (w 0x58c0c08349015e 0x99c2c385850eca 0xdc42f8888f130a 0x1e4c05383c70782) (w 0x1f84026802f106e 0x19c10e820300da 0x1c411487cb0132 0x7402884a31026)) (q (w 0x9b2028c06d0042 0x1a643a48447071a 0xcac67a406d9112 0x7ac008872906e2) (w 0x1734028804d04d2 0x272c320865f0132 0x1ca2038c4a31026 0x1fd4036801102f6))) (q (q (w 0x20b44e5864500e2 0x2ca036c4a31026 0x7ec58382fb06aa 0x1c600882570e52) (w 0x39467181ab05f1 0x13946018838814f 0x87c05382b90a1e 0x128c41680111026)) (q (w 0x33fa053c0510b9a 0x212c02b87650076 0x2cc15c82f10a1e 0x41c05387e119ea) (w 0x1c43fa82790e92 0x161c2c2841b0692 0x20dc3c9825700da 0x19c1018051005e)))))))) (q (q (q (q (q (q (w 0x20b425188130b9a 0xe342054057803a 0x2441f1806d8476 0x1c641688130e92) (w 0x17340048175158d 0x15c32d87ca814f 0x15e002800914a6 0x140048a5314e9)) (q (w 0x14ec3b240e38022 0x39a07cc12301cf 0x3e40638025050a 0x2452980670406) (w 0x160408940c7800a 0x1ca404c80c71096 0x245298067005e 0x1f2c3f08075000a))) (q (q (w 0x204c07180510166 0x20b41f1827a80cf 0xeec357846708de 0x33d403a804d005e) (w 0x2ce02b806700a2 0x2ca063c02f05ad 0x24529802f0326 0x2b4a059c075000a)) (q (w 0xbc03a8009139e 0x2f94072405780ae 0x15c072c02f01c7 0xb1412d858481cf) (w 0xec08340f9853e 0x1fc091811501a2 0x92c41c80710046 0x102c2378ca30a1e)))) (q (q (q (w 0x128c028804d06c6 0x2a6c017882d155e 0x39c02b802f01f2 0x2411280848047) (w 0x34635a814e810b 0x144059824d045d 0x97c332810a81cf 0x15c0088a0d16f6)) (q (w 0xbc14f802f00a2 0x10741b2867681f3 0x1b42f18361169e 0x2644e684b708d6) (w 0x8c409882d082a 0x26e43e58ad30946 0xf1c2f8801107ca 0x20dc3c980550012))) (q (q (w 0xa0c028804d0872 0x38c00e802f01f2 0xbc5f24023805e 0xb2416982e881c7) (w 0x6e4279410382b6 0x60c196838f0a26 0x1fd43b2845d12f2 0x20e411b82c7059e)) (q (w 0x1e4c122884b0206 0xeec32f80f9106e 0xfec42183cf0d96 0x38c04287cb0132) (w 0x8c1df8813074a 0xbc07283c70d32 0x19ac3944023809a 0x1ca2011c0230022))))) (q (q (q (q (w 0x10542338011042e 0x8c03a8057052e 0x8e028802f01f2 0x445bc80a70215) (w 0x2cc002800914a6 0x1c2002c02301ce 0x134063800500ce 0x16028802319ea)) (q (w 0x60402bc01d14d9 0x223c03ac26700cf 0x1e4c02a83c106e2 0x1f84106804d19ea) (w 0x204c04c80510046 0x1f2c04e81f2810b 0x33d40268071010a 0x21600280510046))) (q (q (w 0x29e042800516d5 0x1d9458480af08cd 0xf1c2f887491732 0xa9413040b38f96) (w 0x34423c87290022 0x2cc03b807f0d6a 0x15405387cb041a 0x33d43f0804d005e)) (q (w 0xefc00280510046 0x1d45b94005810a 0x29c3e5820d0132 0x128c40983c1111e) (w 0x1343c98055000a 0x1440118cf50fc2 0x8e00e831e800b 0x179a000c01d0001)))) (q (q (q (w 0x742f4402f803a 0x14600e8488809b 0x19ca03ac01d0629 0x744644077803a) (w 0x21600e867680ff 0x1782053c01d0bb9 0x7435e40b3803a 0x34600e89e0818f)) (q (w 0x2ef2071c01d169d 0x744f840e5803a 0x3e600e8b9e81cf 0x17a081c01d1855) (w 0x742f1405f803a 0x45600e820a8227 0xa9a05dc01d0175 0x741a3414f803a))) (q (q (w 0x57600e815c82e3 0x9620c9c01d0755 0x741094195803a 0x61e00e81868333) (w 0x362019c01d0065 0x7401640d9803a 0x7600e8160805b 0x77a013c02700e5)) (q (w 0x24001407381ee 0x2629689a28007 0x54a029c43900a5 0x15ec03640f78a5a) (w 0x54e571801880db 0x1d4c3e7830f0f85 0xfe20b0c7c90f72 0x13e433841b1871a)))))) (q (q (q (q (q (w 0x2ec13f81950552 0x1ae4334861d0c0e 0x2445dc89330736 0x20fc12b874d194a) (w 0x1fe4141818d0f36 0x46c10241b98082 0x332c0d9809d069a 0x5d40b7893b14ea)) (q (w 0x4425185cd11e6 0x4540f6884a8367 0x1fe403c814f04ee 0x1f943cd883f02f6) (w 0x8440b87cf0132 0x1b41da41cb9172 0x1d34652835704f6 0x37406886910396))) (q (q (w 0xf4439686991112 0x22e4418879b078e 0x1f9440b87cf0132 0x4425184390042) (w 0x72e00a80cc80db 0x161c085c10b0a8d 0x34c3968c030f3a 0x32fa0e8c5cd07a2)) (q (w 0x161c267898306d6 0x1cb40d589d10b16 0x27440e88377010e 0x205c3e780990022) (w 0x27440e881cb1172 0x22e400888170132 0x131c42541d18f9e 0x205c1a986130d5e)))) (q (q (q (w 0x212a0efc8310946 0x106c0ef81cb0cfa 0x22e4036801103a2 0x1b641884a30f9e) (w 0x1f94051c0a30021 0x128c03681b30372 0x290c0b8406d9062 0x1dc36141b9809a)) (q (w 0xa740c4850d09c2 0x29c06c4189863a 0x77e05385e483a3 0x61e16081870919) (w 0x1f2a0f6c3950895 0x125c0e941f392de 0xd20e9c2e311f6 0xc1a01ac25f146e))) (q (q (w 0xa82104c33f099e 0x29d20e3c1c7039e 0x32ca0e7c175087e 0x5d412f8a7501ee) (w 0xc6207bc4a305a2 0x1340c9420b8a9e 0xf4406f804c8427 0x1dbc3e2819302ce)) (q (w 0x1c9438a8212842b 0x7e406f83db043b 0x854047827907a2 0x196210fc0b10022) (w 0x443908bd1195a 0x2c410f87c1049e 0xd54573845a843f 0x93c008872103f6))))) (q (w 0x2c41d987c10bfe 0x84a112c3c70be2 0xf443b0874f01be 0x89410a808f07e6) (w 0xf1c2f885cd043e 0x427 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,26910933010),(1,106113409409163),(2,14698045552),(3,98967590600839),(4,129204361732241),(5,14228750536),(6,626464158805286995980201558130),(7,1053922586415644778),(8,174),(9,1099002568859426930),(10,15704481907),(11,1004408280489803840),(12,14362787926),(13,15772065906),(14,292184075995927343501597188123),(15,14630740083),(16,1523835),(17,247617327739705974599488651287),(19,1017936123883069554),(20,106115422871725),(21,7869877019253693489555238676029529),(22,30226724559578179580403735),(23,27179368466),(24,128657491943547),(25,86441516777606725675171858),(26,76473339794767654560563315),(31,119309226369078),(32,1581239),(33,8080493645739030790198),(34,2474746160557867057792241581309974),(35,1000293334364073784938147889181),(36,1053959972763656298),(37,1099007516661751922),(38,27447803922),(40,307039356319764441765379637276),(41,517963990832963606),(43,21992850079762),(44,10552798666439797186579),(46,8781708649256550039720),(47,513442246847520795),(48,5132029043697412681074171173085213),(49,130857655730349),(50,106692315816510736183337020),(51,31338698915858),(52,19261243510),(54,138553432170620),(55,128655813894240),(56,7895891077769177489520),(57,119859249913883),(58,1805998431794724936),(59,1824012830304206920),(60,36876591222614000413368342),(63,1747451636638908488),(64,1071984816499843244),(66,1837523629186318408),(67,1135036311264419954),(68,71946940008110771625614325107799719978),(70,544750443698991235197847158899),(77,14462634693044667080722),(80,114855922419846643928539195),(81,1532087),(82,1139539913106481325),(83,26105626642),(84,118209782341767),(85,1004423125910388880),(86,8228216231411806683287),(87,121510733349021),(89,26374062098),(92,693326214350858757607002390548),(93,53174921293819927686116572735226454038),(94,1393962652311646776645571499875551694484283426),(95,139103992987762),(96,16979927154),(97,531484136839012394),(98,963873132916768832),(99,4317051569790144544820),(100,15772115113),(102,128657826734194),(103,8781708649256549941362),(104,224854087581723),(108,14315123814493904920648),(109,1855545176132223024),(113,224852409819163),(114,15053106169082507141192),(115,213858702868503),(116,114852565098897936226943021),(117,1139544860506095768),(121,139102583791803),(122,8634080631479300628646),(123,1022439725389504687),(124,213858971303963),(126,1004408831856730272),(128,9335101964819008807026),(129,15052993577442286829597),(130,1071962826737049773),(131,14564294809),(132,4612217506962676211772),(133,9039746868765344989338),(134,76473229046731073802952839),(135,819722210310291510),(136,124258908258418),(137,3320675160739683721234),(138,2474746155720318974304369997316130),(141,589324142688321026116717428851),(149,64684394357916784053346362),(151,20771662180299263844568569487640985634),(152,92919940923530),(153,3911160132179417456680),(156,91819019944070),(157,94018043199622),(158,98416089710726),(159,124804368777350),(166,14905419600110310195234),(167,302093036586952999793013948450),(168,95117554827398),(169,117659959165047),(172,122608432373824),(174,15054128499942016950360),(175,64475265903537216046558040005999558690),(176,623992508823287650677504475190),(178,23757406307),(179,224852409786391),(180,94905178363248771642662938),(182,71031328720404376762818675),(183,122609909293225),(184,15052993577442018517068),(187,1058448728514510986),(188,41875205374462836435467258815308513336),(189,106114617385105),(190,3210026235240592629789),(195,2535603293493045900111684625997850),(196,7464206540935148613807142005579824),(197,129205167055002),(198,14362820694),(199,118759806656681),(201,123314935137725899072036889),(202,6490618680823613094436898171215897),(204,2140065535520911147026),(205,1135012671697158205),(206,842273747646120104),(208,130854434480294),(209,70726661984487330613518362),(210,9334894775043940892811),(214,25569476726),(215,1004405533523206278),(216,12618104419557713780758),(217,122610244837529),(218,71939720181063231424790663),(220,6774572424947397618574029507280914),(222,1071984269831356585),(223,1004401684829823121),(225,11585073225236054728730),(226,14966718634),(227,102816216883354),(229,15705301115),(230,139102718074994),(231,1017936123614584966),(232,30226724577600826977304594),(233,139102650802333),(234,1441252493656334396),(235,139102986281074),(237,9298212975317105770538),(238,9335110969819709972653),(239,3689583026114474033170),(240,102816619528327),(241,139103053766856),(242,130856380653737),(244,1058468519723974770),(246,549504032235552845),(247,12550856873),(249,837769593967476787),(251,14429839474),(252,7084234338525957021760),(254,106114483200145),(255,1072091741539067443486182916118),(258,100617462112370),(260,4766943204322107603040618587480179),(261,6899906534668695191691),(264,16980443317),(265,4523517138482077259847690093010969),(266,55010626329497701030739993),(267,8228090126223455502481),(268,1134990677236408344),(269,102816485367922),(270,43525831043158723870793746),(272,16443154546),(273,139104664068210),(275,102816619585650),(277,134155586650226),(278,134155586912370),(280,15975952320762193911864),(282,15772442738),(284,67405694955175164072697944),(285,4501523516326628868118),(286,7545972485668694524207276902482002),(291,792375327445592968764011765785),(292,549504033309335644),(293,842272646657949843),(295,8043645190834743615543),(301,15638192297),(302,15973408944),(303,15705333875),(308,175926222979120),(310,1585320400987488281),(312,12550856839),(314,193520556769360),(323,14967038075),(324,16980549746),(325,120410819158130),(326,7545972485668694524207276902219826),(327,5608359702439871832090),(328,1139540462795292786),(329,1950159251549200444),(332,11806974655902626881592),(333,120410684416114),(334,1657386792527724592),(337,16980123821),(341,8227797360904547819549),(343,1657386792527921232),(344,222),(348,4501442451533336281143),(349,14020088513050138345532),(350,130853629141137),(351,9335110967619747274927),(353,1058448728984510578),(354,1139514622124294298),(360,14967062642),(364,869290946088640608),(365,98967590625448),(366,6715425585332478730355),(371,193520556802128),(375,14020088513050675216444),(377,175926223011896),(378,623992510003879251054084980816),(379,16443416690),(383,119853277724753),(384,465525886089252889339074024550478100258838),(385,6936818041063652671602),(388,41875063318352938888203073790985904176),(389,14497251532),(390,14966718507),(398,1657386792259289136),(400,1071955679106138280),(403,129207180558450),(404,8080516178031825715357),(407,14020088509752073224252),(413,65894352906948821564129302),(416,130856447975590),(417,30226355602178709735620626),(418,129205167054875),(421,4612235522459623358493),(422,98967926169768),(424,13577366650333239771233),(425,10552596058890377551927),(426,8781519476629978865832),(429,115461271756914),(430,1058466320365084786),(433,549504032235552856),(435,1017928977057505394),(436,1058464672238706863),(440,4501537009531177287702),(441,1855545175393804336),(443,1135036313881764015),(444,98967590600871),(446,1139509673315336306),(447,1139540462124204220),(452,874050954341973183765798420560),(459,1657393389933232205),(461,436897547735482390),(464,115461003321458),(465,15906709713),(468,549487538889867319),(472,12470404365078758055954),(473,981884784526180375),(475,139102986395829),(476,4612194984015662899229),(477,27716960374),(478,28992028790),(480,28186722422),(481,27918286966),(483,28723593334),(488,67078128353302),(491,4612235522460697239581),(495,1103511113872875695),(496,14496997490),(497,117657945636953),(500,118209782390931),(502,1017933376983212147),(510,1441187618846318617),(517,549504032235520080),(524,1585335794821431325),(531,1441220604597854264),(545,11812593799),(548,4501537042520553046098),(549,549504032235552848),(550,436899746758737942),(551,102816619225202),(557,16912818291),(572,4501537011730468978714),(581,8670816494190054449266),(582,549504030087807024),(588,138554169466976),(591,4501537014479315197977),(597,16980312178),(598,124257096343666),(602,1139539913106366621),(603,531478088182734870),(604,986391134678147211),(609,6936818044912748806259),(611,193521630584920),(612,129206173671538),(613,864776898751496253),(617,1139539361203134578),(630,193521630584924),(635,64877293428758),(640,119859250593819),(642,1540279456911474743),(647,1179729),(650,4501523500381562552346),(651,193520556793933),(656,1657386792527921249),(657,842273747041992818),(658,549504030087774256),(659,130307833036972),(660,109412398897132852944322602),(667,102816619552882),(672,76472675504797274000932979),(673,130873119857255742324539417),(676,134702725243034),(678,4501537042520552914994),(680,15570739314),(681,115461405974642),(684,6752057835007448145946),(685,623986463087249806428874743888),(686,102816619348082),(690,76168082668458059856879704),(691,124259109847154),(693,1139531664151781490),(697,1657386792259428400),(700,6937420967582946143707958096347154),(705,542279700448223087761007190156),(711,70728875593782772762066986),(744,9335043396581228634280),(748,30226576958603994689978395),(749,139103053611165),(760,3514655),(761,3547451),(762,1022423230030520473),(764,34760307054594133097775138),(770,3514649),(771,3547417),(772,8670987650767372263578),(774,3416349),(776,3547421),(777,3383583),(781,16376324249),(782,3547423),(789,869290946961055897),(799,12550774955),(801,3187027),(803,3547447),(805,247607352773352924822072737816),(807,3350841),(809,3416379),(820,3547457),(828,12550856870),(830,549504033309335640),(836,3514703),(838,102816619528342),(842,3449175),(844,3514711),(851,3514715),(853,139101979648157),(858,102265051283483),(859,563014831117656144),(876,139102985822269),(877,139104060407989),(880,3416435),(881,3449203),(883,856689267492560266759206354970),(895,13288988841),(901,4612217505313005895728),(903,963853889651286097),(921,810742502202212376),(960,963869287847886934),(964,80273610948704),(972,1139544861848600780),(984,508963939007823920),(1002,7896044216647773003834),(1044,98967590600800),(1052,98967590600816),(1075,4612217505313006092368),(1083,128657491705979),(1088,15571017881),(1092,3514721),(1095,3449143),(1105,33853022344527157685223464),(1112,391843957598208026),(1113,963875885588340800),(1119,16980312245),(1120,3416445),(1140,3416411),(1145,12282355882),(1152,119857237196827),(1158,3481969),(1160,138553096110173),(1161,1071985917487980717),(1162,3383659),(1171,130854568714413),(1178,13577366650333239574576),(1181,12282175623),(1186,4243142982560129671197),(1188,869297544030929050),(1189,12953428128),(1195,12987061823978179584025),(1196,76472675621893612420530262),(1201,157236001456153),(1211,15570804917),(1212,1441220604597829661),(1218,157234122432534),(1228,1071984269831356616),(1232,57128644878783260614418486),(1234,106115422724249),(1236,6936818045462168944774),(1240,4612122915974116999197),(1241,4612122915974116933661),(1246,999917878962176135),(1251,1900633),(1253,1396163716999209010),(1254,157236001693722),(1256,1769641),(1262,6862891416342430941211),(1269,102816485294234),(1271,819754099772031030),(1275,134155653800114),(1286,1058449279075868826),(1296,563014828969910320),(1305,972880335997214874),(1315,103366643761299),(1316,8006855301971831169081),(1320,819714512789372982),(1328,8670960626972128403595),(1338,12282355862),(1346,1139539910891774106),(1350,197919140020273),(1363,1769673),(1365,824256600088977543),(1367,102816283992218),(1371,1071980970490773638),(1378,130307833036971),(1381,1071959527396843674),(1387,15972311079),(1389,106115422920864),(1393,100065222778967),(1394,134702725259445),(1395,139101174456496),(1403,1053959970750283865),(1411,130857521504425),(1415,1818799),(1417,119311374590104),(1439,1071959527463968941),(1440,124806650757288),(1445,129205167063215),(1450,129758144315562),(1457,1712329),(1464,1058452027854938281),(1465,11437499272096421175318),(1466,1139513522210095258),(1467,1053941280395296874),(1468,100617059377302),(1480,117659959230487),(1481,1396163716999208998),(1491,1004423119869763607),(1501,106115020071065),(1503,837770148085809267),(1516,130853696299177),(1518,1139531664621674667),(1521,130854434480282),(1535,134155251400856),(1537,1071959527396843665),(1538,83569393934360),(1540,1071957328373555345),(1544,1139514622124294240),(1546,626465065573366618506594238632),(1548,100615112966278),(1550,105559626489920),(1569,6493974569610130817105),(1574,76472675437226785036771473),(1578,76473229064760865743806621),(1581,138554170359931),(1586,9298212975316300472413),(1594,8228234256805835194538),(1595,1558304301452582941),(1603,1139535513248047272),(1605,1139544861848379573),(1610,139100704661673),(1613,1139544860506161304),(1618,9298122867041077305433),(1619,100617394946216),(1621,98968060395688),(1632,1135024762096869462),(1635,7895909108658951888924),(1636,64683287418149527574257753),(1637,12282364079),(1646,842273747645841542),(1659,106114617516192)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2156505 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x8c410e81fb03f1 0xdc40b1820f03ce 0x854008808f04ca 0x23e1de86470162) (w 0x79c11881fb0fd5 0x994008872102c6 0x84c04783b30f82 0xef432380b10b9a)) (q (w 0x61403e80b6811f 0x37407c81950bf6 0x26a43eb807307fa 0x108c15281c102e6) (w 0x2ec13482f30462 0x1043f587831036 0x109407240b781a6 0xaa4412815f02ba))) (q (q (w 0xa1c3ae811303a6 0x206c37b86af0cbe 0x128c3c1804d014e 0x1cc0d4821682bb) (w 0x329c1f4813902ba 0x206c017814d036e 0x1c8460480d30f06 0xf4405b827f04fa)) (q (w 0x197c30083c70be2 0x1fac2e683bd0776 0x23c00881730082 0x1ce25182d1050e) (w 0x4e43ae820b0fad 0x1cc02a80d501ba 0x30241e880d302e6 0x23c2e680110e42)))) (q (q (q (w 0x15625182d1050e 0x19e413780ad177d 0xb44143808f00aa 0x131c41040558946) (w 0x209445f85d080e7 0xa942378481038a 0x9a4179844b03d6 0x106c01680b5072a)) (q (w 0x22c0088b7900e6 0x206c3c187eb00aa 0x1041dd86af0cbe 0x128c1688287011e) (w 0xf4406f80a6805b 0x13b4451405582ce 0x5040a2828d08ea 0x15409a81370286))) (q (q (w 0x64c03b807f0dd6 0x1abc28b83c10dc6 0x1ce21284230776 0x7c2056c4f70331) (w 0x2d405382690c6e 0x152c22483af015a 0x51c0a5878b0a42 0x12f425d84bf0292)) (q (w 0x1b5432f80730982 0x95c1e086e30776 0x1fc3c9805480e7 0x11c41cc88370326) (w 0x1cc1b184c704ea 0x104016851703f2 0xb441dd86af011e 0xb605882870946))))) (q (q (q (q (w 0x173425a86ab0069 0x325201ac4a305a2 0x2a40e7407383de 0x2a6008808f81ee) (w 0x109c17a8b4b0f71 0x9a40f5857d0b42 0x27bc0e481c4815b 0x2d65b188bf06fe)) (q (w 0x1f3c19782ed0159 0xc740f58011016a 0x158426f84e50746 0x243446085870b16) (w 0x1ae435986b10cd2 0xe742be803f05ce 0xd44e882dc815b 0x11dc3e78753117e))) (q (q (w 0x1f2c056846f08ea 0xb42be80a9007e 0x1ee2056c4a305a2 0x230400880a10412) (w 0x1ec417a86b103d6 0xfc3e7847505ce 0x2d626f839d0afa 0x1c640f5803d009d)) (q (w 0x1d4c09684770f62 0x15d44f7800b0d56 0x138c27280b5117e 0x2b42c3858b09be) (w 0x2c414382eb0f96 0xb42be80a9007e 0x27ba01ec4a305a2 0xcba027c8bf0546)))) (q (q (q (w 0x7ac46082fb054a 0x11d417387b10d62 0x137c1ce804f0f9e 0x161c2c587cb0ac2) (w 0x564027c03f13a2 0xb42be80a9007a 0x1f0201ec4a305a2 0xb42be803d0152)) (q (w 0x1b9a016c4a305a2 0x162a011c3d10046 0x1d1c25a88bf0102 0xf4407380110056) (w 0x11bc39887430b9a 0xf623b872f0836 0x11041c8833703a1 0x1d3401e80ad81be))) (q (q (w 0x301435b844b0816 0x1cc42be83c70d12 0xf639b873f0e86 0x8340a78ad704cd) (w 0x20205bc3bd0c8e 0x220430d8b070216 0x2dc3eb80df9596 0x47c390817b0fd6)) (q (w 0x442e680d3015a 0xb4401680a9007a 0x1a24205844b0946 0x42073c287078e) (w 0x244206fc5cd01be 0x94c45f80cb0246 0x1734440861b0102 0x300c040c0110946)))))) (q (q (q (q (q (w 0x2a401e85cd0022 0x106c22582d1005a 0x32e25182870816 0x169c2b085bd1049) (w 0x8340e1854d054a 0x1c841d880cb0fae 0x17cc25182d107d6 0x112c1e9846f077a)) (q (w 0xf4404a808b0816 0x8f2065c691050e 0xcdc1c8843b02ca 0x32c35b80d90056) (w 0x13405386bf0dda 0xb4407383d1012a 0x1b8c1e386890946 0x102c22583d30782))) (q (q (w 0x14242c7402b850e 0x15042df81970356 0x26a04ac46f1342 0x1b642a6409b8166) (w 0x26c02d83af08f2 0x1f3c1e880950f72 0xac3e086b7015a 0xb4401680a90022)) (q (w 0x1a2420583eb0946 0xa1c225846f078e 0x152c2b0861a8057 0x128c1688135026e) (w 0x1484451405b850e 0x5240a3814b0622 0xac25e84bf0626 0x1b5437183d300b6)))) (q (q (q (w 0xeec1e0844b0816 0xa1c01680a9007a 0x27ba015c4a305a2 0x1f3c3a988bf006a) (w 0x1f04237847508ee 0xb442be803f13a2 0x243e4405b8946 0x1ee204acc770e32)) (q (w 0x1b9c12f80e118aa 0xd42ed833307da 0x22fc4f780950ea6 0x27443e2876f0022) (w 0x23a42be87c1007e 0xac02d82e70d62 0xd605484a305a2 0x13c3e580b50f75))) (q (q (w 0x1f0401f80350b16 0xa1c054802b0afa 0x1f2a015c4a305a2 0xd6015839d0152) (w 0xf1c35383990045 0x37c28040238afa 0x20dc3c9802301a6 0xe7401680a9007a)) (q (w 0x128c16880350056 0xc3428a4023850e 0xac01182fe805b 0x7ec3f640238946) (w 0x7ac008814f0e46 0x209c3c3857d005a 0x23c3e1402b81c2 0xa1c40c87d90056))))) (q (q (q (q (w 0x4401184a305a2 0xb62e6825c8057 0x68c23786db03b5 0x65c41580c30a12) (w 0xd63e1857d1032 0xd4069824b1201 0x110c0b587891052 0x79c5a5819f0352)) (q (w 0xb400885cd038a 0x8c14384a305a2 0xf7c0d1402d8056 0x149452480810c36) (w 0x7ec0fa81bf0fda 0x2064090808b0e46 0x4401681eb0056 0x1f0c2be83c70be2))) (q (q (w 0x128c16880230152 0x9341a64035850e 0xa8414f861b0322 0x1fb424682a51102) (w 0xd40698901134a 0xb40f5802b050e 0x8c05487c30afa 0x1492015c4a305a2)) (q (w 0x1c8c0fd87ed04f2 0x1f0c2be802b0e82 0xb40f580110152 0xa1c25182d10046) (w 0xae0c0864a8047 0x1c9a016c0f318b5 0xf845bb894b0252 0x12401ac43113a2)))) (q (q (q (w 0xf602087c90afa 0xbec0f585731085 0x211c242832f054a 0x1bdc36a84df0ac2) (w 0xfe00a803d0776 0x2b9c26181910699 0x1d8c01f88bf059a 0x162c30d8041134a)) (q (w 0x1d8a01fc0350862 0x27c4c2800f0006 0xe9420989bd0116 0xfc3ef820d0a9a) (w 0xd400a83c70be2 0x1f24218861b0ac2 0xe011803d0082 0x204404c84f7103d))) (q (q (w 0xf402087c90006 0x31941248842801f 0xf400787df01e6 0xb443b400f8006) (w 0x3e001800f005b 0x99c11f81bb0055 0x194c44781c3052a 0x273445886150c2e)) (q (w 0x2c417588330f1e 0xc4088099007a 0x1f243ef820d002a 0xe1429340358082) (w 0xb8408c85bf03b2 0x34c06b8763024a 0xaa01ac7df006a 0x70c0b482670566))))))) (q (q (q (q (q (q (w 0x185430b8653111e 0x1d8c06b8985128a 0x20cc3c780350926 0x26401e80b105d6) (w 0x5400780031022 0x1043e487df041a 0xad40748074801f 0xae140864b0c9a)) (q (w 0x8fc01ac24305dd 0x1074022402b8056 0x12da01fc3a70ac6 0xc4088099007a) (w 0xef2022c0410f92 0xac0c082670c8e 0xbac05881ad008a 0x8340078847007e))) (q (q (w 0x204404c80150fbe 0x1043e4803d0006 0x8341b8878f1066 0x1f2404c80150fbe) (w 0xf400188110082 0x1e3c06881708057 0xfe00188111066 0x11613a83350bb1)) (q (w 0x1043e4803f1399 0x1f7c03480031022 0xac240803d002a 0x9d201fc00f108e) (w 0x1a5435783f9071a 0xfe2027c6170c26 0x1a644448505008a 0xfc02789cd078e)))) (q (q (q (w 0xc4088099007a 0x1f24419878f002a 0x211c01584810082 0xcd413a400f801e) (w 0x1204072817107f2 0xfe4d2800e8057 0xa04120823f01f5 0x26445882670302)) (q (w 0x185c44786150c1a 0x83c0264045939a 0xbac3c7864f008a 0x11602087c90162) (w 0x5c2027c39f1085 0x1214226804f008a 0x1abc01f87630832 0xf441989cd0c26))) (q (q (w 0x1043e488110132 0xc00780f3108e 0xa040238034807f 0x2644e582670302) (w 0x26940718762806b 0x11601f800f0f1e 0x11e00a803d06c5 0xa9407f83750575)) (q (w 0x80c103829f00f6 0xbc2fd8649006a 0x184432388c1014e 0x13c17386b90d62) (w 0x354023841d02e2 0x1e3c02289a50ec6 0x1043e482eb1066 0x54408803d0162))))) (q (q (q (q (w 0xc00780f3108e 0x232017c03f01a6 0x12143b181250596 0xfc069802f08de) (w 0x10400780f3108e 0x5ec39340038006 0x19f4421400f8022 0x2bdc02481cb005f)) (q (w 0x2c3c2518041001e 0xb6018802c806b 0x362017c035005e 0xe740c9844b00aa) (w 0xb440f88330f1e 0x3c3a38843084a 0x122007c035005e 0x1f24007857d03ee))) (q (q (w 0x1abc20c400f8082 0x3e0078010805b 0x1f0c3ec857f00f1 0x8c387402f8fda) (w 0x7c22540318e82 0x1d04011873d0af6 0x840d38b54806b 0xd422a83c70396)) (q (w 0x11bc2d882e71112 0xc439e857b0e82 0xaba01ec0230512 0xeec36a829d151a) (w 0xb9436185bf0a12 0x11dc239872f00ee 0x1d0c39f801f006a 0x15ec3a0841f083a)))) (q (q (q (w 0x8c14480310e7a 0x2940104035807a 0x774031403f8396 0x712023c5cd008b) (w 0xdcc2df81eb158a 0x1cbc02882e50d56 0x132027c3bb0e86 0x74090404d812e)) (q (w 0x11c0278103009a 0xfc1e3844b0be2 0xc401e80350872 0x107c20e87310e86) (w 0x1d0465282890af6 0x8c1f180230e7a 0xc601184a4803b 0x271a01ac70f0895))) (q (q (w 0x7401ec73304b6 0x1d040118ca50aee 0x39200ec41b0b0e 0xab4050855901a2) (w 0x1cc43a180410e76 0x168410c83bb0dee 0x11e011873d0af6 0x2dcc13380dd00cd)) (q (w 0x1cdc5c8820d139a 0xf1c2f88731008e 0x168410c83bd0c8e 0x11e011873d0af6) (w 0x5ba027cae50b0d 0x86401a40518046 0x1cf400e85a10af6 0xca201ac0230e82)))))) (q (q (q (q (q (w 0xd4242872f0c7e 0x1f5402780510e66 0x107c00e8031008e 0x8c3a0841b0e7a) (w 0x38c1ca8084806b 0xf202accc70ab6 0x4456580551466 0xd439b89cd01a6)) (q (w 0xf1c2f880470faa 0x1cc43a1841b0b9a 0x15ec3a0841f083a 0x168410c80230e7a) (w 0xa4c1f14035803a 0xf615682e70d72 0x197c30980d10241 0xf407283e303aa))) (q (q (w 0x1cc43a183f10e1e 0x8c39e8741083e 0x74020873b055a 0x1343218578807b) (w 0x1204072807f0686 0x1a6437b80dd0142 0xf41e383bb0ab2 0x106c020873b055a)) (q (w 0x107c20e87310e86 0x10e400e873d0e82 0x8c01080350062 0x7b4042403d8e72) (w 0x15fc1e880d101ca 0x1ce401e87371722 0x107439887430042 0x7439e8741083e)))) (q (q (q (w 0x3324226403d8046 0x1ccc55780d301da 0x1cf41f889d10e1e 0xf84018801d0e82) (w 0xd411380230836 0x334489848a808f 0x118c0768cc7030e 0x8c2e68aaf01a6)) (q (w 0x63c399404d844e 0xf8439d8047009a 0x1cc43a1841b0082 0xd4018801d0e82) (w 0x21c57b4047807a 0xf8c38788670022 0xd400e85a10e82 0x11c39b857f007a))) (q (q (w 0x4200ec0230e7a 0xd607682d30606 0x764e384df0039 0x8c0c6804f0031) (w 0x11e07881a4807b 0x542026c10d1509 0x6bc55780ef01e2 0x1e04018827100ab)) (q (w 0x63420d803d031e 0x8c00e84210032 0xb945ee81c4807b 0x22fc2498829037e) (w 0x28840f58cca80b7 0x44391805b00da 0x843ec82ab0ebe 0x16e02087ed0836))))) (q (q (q (q (w 0x15400881730341 0xc402d804f1052 0x202c2bd841b0b9a 0x150a027c023007a) (w 0x8c40580c504f2 0x49c16c405b8f86 0x2dc391875f0fda 0x1f6414780d70022)) (q (w 0x209c3c385cd0042 0x8c40580930af6 0xdc4101805a80cf 0x9e44058093077a) (w 0x16e3e18023018a 0x72c45f816d1051 0x106c4188c1100b6 0x16e011880b0af6))) (q (q (w 0x1fb451984cb093d 0xd4c565806f1052 0xa3c00885f101a6 0x19c02d858d078e) (w 0x106c2e6804f0f86 0xf4405857b003a 0x13e20d89d10046 0xb4202ac44f00a9)) (q (w 0x5d407a405b809e 0x1c8c008800900d3 0x13c20d83e11052 0x49c07e4075807a) (w 0x1c8c12387ed07c2 0x17c432f86470ebe 0xeec1de80d70022 0x202c2bf828f078e)))) (q (q (q (w 0x1de3ec80210046 0x1dc3e189d100e9 0xf400e804f0836 0xf440698be280eb) (w 0x184c1a940778b9a 0x9e44bc865f0022 0x1fb41ae894880f3 0x1dc06681a700f2)) (q (w 0x1f0c2bf80350ebe 0x12ac414806d00aa 0xf4405801d0122 0x16c027807507c2) (w 0x106c4e8841b0046 0xf62a48586803b 0x102c1e386990361 0x441628a0c809f))) (q (q (w 0xd4c008405581a6 0xe7402a839a80b7 0x5bc0c6801d1026 0x156011880b0032) (w 0x15ec0c680a30031 0x1a3400c40758046 0x11bc4ac4079831a 0x1540e5836300ee)) (q (w 0x63400c801d00e6 0x72a02ac0231016 0x204c66e867d009a 0x11c0ad82d5182a) (w 0x6400e807300f2 0xc4011880b031a 0x13603a80550116 0x3304405867d00e1)))))))) (q (q (q (q (q (q (q (w 0x1d400e8023009a 0xcd41b68300809b 0x8ec1e883630d32 0x206c19d8819078e) (w 0x156029801f0f06 0x17dc13f807d0171 0xc9415583fd0bfa 0x1f6400080b30176)) (q (w 0x13c3c388270fda 0x197c1fb83ad074e 0x8ec30285f10d32 0x24401083c70776) (w 0x600e8075009a 0x1a3460c806b16e9 0x1cc0f08ca7033a 0xfc22b8a8480d7))) (q (q (w 0x11c035403f8396 0x1ae01f804780e6 0x42038c077008d 0x1ac0384073868a) (w 0x7401180550002 0x1ae026809100ea 0x24403a802300a9 0x73a02ac01d009a)) (q (w 0x1dc0c581e104be 0x16341e880d30022 0x1ac02a806d0002 0x156026809100ea) (w 0x18142f8865f0175 0x1f041e383bb049e 0x7c3c1881b0fd6 0x1f0c13c80ba80d7)))) (q (q (q (w 0x1e1c41380c500e3 0x13c30285f10cbe 0x1e604883c70776 0x131c23783b71071) (w 0x1cc4b1407b92ae 0x136c002813080e7 0xfc2e6807b09ca 0x184c357801d098e)) (q (w 0x11bc53081cb00e6 0xfe44ab83a50646 0x184c34a86af07ee 0x24400e80730c2e) (w 0x15dc5ff40058396 0x20a203dc023076e 0xfc03d80050192 0x8c2d080790396))) (q (q (w 0x14c02a806b0002 0x7403a804d0122 0x209c03887ec8003 0x18142f8865f0f0e) (w 0x16341e383bb009e 0x154035800100da 0x1d4026809100a6 0x14dc0084001803a)) (q (w 0x40118019031a 0x114c1a4800c800b 0xf841d082111626 0x75a006c02306fa) (w 0x144006804d97fe 0x27da006c0230512 0x329c11084ad040a 0xc9c2b3830a80a7))))) (q (q (q (q (w 0x132402ac35908be 0x1dcc089406b846a 0x1874303842700b2 0x9b41cd86b90cd2) (w 0x4202cc9b10122 0x14c000806b00d2 0x146018800100a2 0x1a6011816f00a5)) (q (w 0x3c4088844f027d 0x1a455780ef08c2 0x40188051044e 0x8e4249879880a3) (w 0x1a605f8289003a 0x1a403d80c113dd 0xb442558b130f86 0x142bf80510046))) (q (q (w 0x8c144804d0002 0x194263404d8002 0x1ee4156801d0f96 0x1b43e188b30b92) (w 0x142bf82d1009a 0x8c000801b0092 0x138c4bb406980a2 0x1184145800b053e)) (q (w 0xf841ad821b1626 0xb4401180690017 0x5ac00840698002 0x162c17b84370682) (w 0x139401185cd0b0a 0x9fc13e813280e3 0x1ae403280590112 0xab43e584c7073a)))) (q (q (q (w 0x1f142e4801d0f72 0x27bc0db84390f86 0xb44026806d00e2 0x1a400080231166) (w 0x13602880050afe 0x34c0cf81c70389 0x1f2c1ce839b0022 0x1a403889ef009a)) (q (w 0x742bf80510f86 0x13600280910002 0x8c14482d51935 0x19600082d080b3) (w 0x1fb43e18279005d 0xbe0488021009e 0xe94027835b1051 0x1a61e3869907ee))) (q (q (w 0x172005c0230015 0x32ac16d80cd18ea 0x742e680691682 0x58c0ff40758016) (w 0xc8c02784db0f86 0xef434c84e507f2 0x1e600e85cd078e 0x173427282350379)) (q (w 0x1e4066807b8046 0xa0c048800100ea 0x1340288065005e 0x1da03cc01d000a) (w 0xb43a9407d8122 0x7403980350c26 0xa64008402d82aa 0x184c00b865f04f2)))))) (q (q (q (q (q (w 0x3340aa8073006a 0x164036802d006b 0xbc03c807d019a 0x14026805100ca) (w 0x1f0a016c001003a 0x1e403e802d006a 0x1340288065005e 0x600e8001000a)) (q (w 0x16118816304c9 0x1ec11a805500b9 0xfc036402d8b9a 0x15842de402f8b1a) (w 0x138c2a58c8703c6 0x137426d84b109ca 0x191c106826702c6 0x4ac08783230dc2))) (q (q (w 0x8411d83c3077a 0x15ec00e85cd01e6 0xd601180410032 0x16345c8801d009d) (w 0x8c02080190af6 0x1c8c0fd8354807f 0xfc3e1801100ce 0x173401a806d08b6)) (q (w 0x402080231722 0x322c07540358062 0x40208289017e 0x142c528403f8046) (w 0x6c26f87cb001e 0x42007c0410aa2 0x742e68239020a 0x1c44f781fd0002)))) (q (q (q (w 0x742bf800f0e32 0x402080230032 0x6400e804f00da 0x402080231722) (w 0x3e0188035007e 0x7a4004801b06f1 0x44391806f0dfe 0x3c3e183a90646)) (q (w 0x1040118019003a 0x1822007c0350002 0x8d403a81a706ba 0x1724066802100f6) (w 0x640188035001e 0x402080231722 0x187402d87368003 0x86435c802f008e))) (q (q (w 0x19f426381cb0042 0x1d0400e80310e92 0x4011873d0af6 0x13a01ac2d1001f) (w 0xfe39b8b910afe 0x8c39e801d00a6 0x840ad81570002 0x2cfc39c400b8016)) (q (w 0x24d415681eb0022 0x1acc334890d03aa 0x1d241ce84c70d72 0x1ac3a3800d0e9a) (w 0x8c2e6816f00a6 0x3c39d8741003a 0x1822006c001006a 0x8d4067873308c6))))) (q (q (q (q (w 0x1734066802100f6 0x3401f40478002 0x11c011873d003a 0xd400087410016) (w 0x11c027400d801e 0x1cf439b857f003a 0x2c02080231722 0x1d0401a800f001a)) (q (w 0x27408d40018002 0x1734479893b14ea 0x440ba80010046 0x22fc02283208017) (w 0xe5c03f400d8b9a 0x1dbc3dc87cb01f2 0x2bc08b400f8f8a 0x804246819b0246))) (q (q (w 0xf5c019401d83d6 0x4d4106820f03e6 0x740f3816304ce 0x161c1288253001e) (w 0x1734190858b09be 0x17c41dd86d50002 0x10e41de8647078e 0x642bd83d101a6)) (q (w 0xc2200ec06d0046 0x74004806303d6 0x15ec2e6800d154e 0x264e880230032) (w 0x34068802b00d9 0x1ddc3f787d109da 0xeec35780090fea 0xf444e883c70d32)))) (q (q (q (w 0x2601180190af6 0x13b43a9846f1899 0x1ee438c87cb0556 0x34c1dd86af0002) (w 0x1f6c0ef400d87a2 0x9dc09a820d041e 0x345c9826704e6 0xc840db80f502c6)) (q (w 0xef432385cd117e 0x3601180190af6 0x8340f983510fbd 0x137c0b1800f04ce) (w 0x2a9c00e899901ea 0x1b542e6800d00da 0x27441de86470776 0x15ec004825f07a2))) (q (q (w 0x15a006c0230032 0x2dcc133818902fe 0x1f443fa820d01ba 0x1fbc60e87f30f76) (w 0xeec36a800d0eee 0x15ec1e883bd0c8e 0x2600480230032 0x3601e8acb0641)) (q (w 0x17341e880d30012 0x274401180190af6 0x1f2c0dc84ec8013 0x26404b87c50ede) (w 0x107420f800907de 0xf1c34483bb0d5e 0x106c01180190af6 0x300c01e88288013))))))) (q (q (q (q (q (q (w 0x2dc06987230fb2 0x209c3e18099139a 0x129400487ed0f0e 0xf1c2f880110b9a) (w 0x8c00580190af6 0x32004c41b13a2 0xd94083800d8b9a 0x2dc37f85f90fb2)) (q (w 0x209c3e18323064a 0xfdc06987ed0f0e 0x17341e8804f0476 0xf1c34c80010022) (w 0x8c00580190af6 0x264087400f8012 0x2c00c857b001e 0xc82004c0090046))) (q (q (w 0xafc08389d106d2 0x842c6802f00da 0x1734004801f0396 0x32004c0010022) (w 0xf1c2f8812101a6 0x2e2e6809903ca 0x2aa006c3a90836 0x3e004800102f6)) (q (w 0x1e0038379156d 0x18ac09285f519ee 0x401185cd1776 0x291c0788176803b) (w 0x2dc45a082c713d6 0x3cc1bb81ab020a 0x1734018801d001e 0x2200fc0090046)))) (q (q (q (w 0xd2c3b240298052 0x4a40f5850f0e16 0x41638adb05f6 0x2402080190af6) (w 0x1734003402b8046 0xac22d80078046 0x3c079802900da 0x97c0118031003a)) (q (w 0x40378003002a 0xe008801f0012 0xc0ba820504d5 0x1632380048013) (w 0xb8c111804b09a5 0x12007c0030ad6 0x41c0e640058b9a 0x40eb86ab0bb6))) (q (q (w 0x15fc09740158006 0x20b4418882b055a 0x1fb43c388270f86 0xa6156812e803f) (w 0xae28781530815 0x27742bf809907a1 0xbe26f802114a2 0x26cc246857f0ea5)) (q (w 0xae40b087ca8067 0x4f401b83870726 0x8ac009845f0536 0x79c0da84cf045a) (w 0x66c036803303d6 0x161401785090522 0x88420d8435020e 0x24010801b07c2))))) (q (q (q (q (w 0x63400885cd02b6 0x5c00080ab0046 0x1a009c0310006 0x123c08340079682) (w 0xc00084ab03ae 0x1f241dc87ca805f 0x452019c7b90ea6 0xf5c09a805f0ec2)) (q (w 0x273456b86b504ce 0x17c400185cd0132 0x15fc1de8647078e 0x9dc2468023031a) (w 0x5e4019857f04e6 0x332c017819b00da 0x6dc0fa8021005a 0x6340088013000e))) (q (q (w 0xc00b80ab0046 0x173415e40138062 0x18400f40338022 0x1f0c010801b02fa) (w 0x8c0c680110012 0x1d7c3ec8003002e 0xc405580330026 0x332c017801e802f)) (q (w 0x20a40fa8021005a 0xcc00987d9002e 0xc400880030156 0x154a009c023031a) (w 0xec2c1811d08c2 0x41c057802b0246 0x841f0841b086a 0x4c04180310046)))) (q (q (q (w 0xc00080110012 0x1b405e80da802f 0x20b424c83bb09be 0x6c1108585001e) (w 0x1f643e1857f0042 0x5c3f68787104e 0x4400182370012 0x4c011818d0062)) (q (w 0xc40d980008013 0x31c0848726801f 0x60c17682731146 0x441848099000a) (w 0x143c2258481077a 0x1c74018806d0006 0x1c6420d841d083e 0x8c0c681530056))) (q (q (w 0x540168021036e 0x1c0098003001e 0xe22002c0310012 0x11bc24882e7020e) (w 0x249c08c40178002 0x142c1ce80170037 0x15fc02487cb0086 0x48c00880230b9a)) (q (w 0x5e01880390002 0x1ee43e480290f95 0xa63dd87c50ede 0x2bc17380251885) (w 0x6a012c12308de 0x942e689cd01a6 0xf1c2f888890052 0xe40fa8443002e)))))) (q (q (q (q (w 0x8c0c680050246 0x4008802d0042 0xc007801500da 0xc400480070026) (w 0x1f64001801e800b 0xb40078015000a 0xc00480070042 0x4c011818d0062)) (q (w 0x106c1d48718800b 0x5bc37f89d10646 0x4400280330042 0x148a002c023031a) (w 0x4fc09d836708c2 0x2742ae40078006 0x89c25c8aab000e 0xc400080110006))) (q (q (w 0x4400182c2800f 0x2c0084009800e 0x33401180070032 0x13a005c0030012) (w 0x1c64007c00b0836 0x8c003801915c6 0xc0028009019a 0x442e68c028027)) (q (w 0xf844e889ee802b 0x14a403640178006 0x9c10d8b750962 0x6fc5ec401b8006) (w 0x65c00d801f93de 0x1abc0698915042e 0x1f2c1ce84c70736 0x12400a80170836)))) (q (q (q (w 0xc400885cd0afe 0x2401180070032 0x13c20d80168037 0x8c0038019002a) (w 0x6c0018009019a 0x64009801b001e 0x240668023000e 0x1c62007c003000a)) (q (w 0xd4403640138132 0x8842c284df0202 0x243400f8003004e 0x10cc3e584c70d66) (w 0x4c00a80170836 0x173400780990f92 0x6401880010022 0x140048023000e))) (q (q (w 0xc8c37f8068801f 0x2c00680770836 0x3c3e18ba70afe 0x440018009019a) (w 0x1400380190062 0x2c3a940058046 0x2b8c2b2834b0836 0xb0c036806f019a)) (q (w 0x5ec055850f01e6 0x40088003003a 0x1402080190062 0x2b10046) (w 0x0 0x0 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z885 := (m.upC 17 0 [16, 19] (by decide))
  have Z886 := (m.upC 17 0 [16, 21] (by decide))
  have Z887 := (m.upC 17 0 [16, 25] (by decide))
  have Z893 := (m.upC 17 0 [19, 49] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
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
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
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
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1721 := (m.upC 33 0 [35, 49] (by decide))
  have Z1724 := (m.upC 33 0 [37, 49] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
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
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2937 := (m.lowC 56 0 [57, 60, 48, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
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
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h7 h15 h16 h31 h39 h55 h79 h92 h95 h97 h103 h112 h115 h120 h124 h125 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u8 := (R u39 (R u15 (R u7 Z309 7) 15) 39)
  have u5 := (R u39 (R u15 (R u7 Z315 7) 15) 39)
  have u3 := (R u39 (R u15 (R u7 Z318 7) 15) 39)
  have u23 := (R u39 (R u15 (R u7 Z320 7) 15) 39)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u51 := (R u115 Z2594 115)
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u63 (R u39 (R u15 Z2402 15) 39) 63)
  have u123 := (R u127 (R u124 (R u115 Z3049 115) 124) 127)
  have good : Claims4 f s2156505 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z4093,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R Z1234 u120 120),Z2201,Z3432⟩,⟨Z491,(R Z1420 u60 60),Z2343,Z3680⟩,⟨Z698,(R (R (R Z1657 u92 92) u95 95) u128 128),(R Z2748 u125 125),Z3879⟩,⟨(R u18 Z972 18),(R u98 Z1943 98),(R u124 Z3111 124),Z3996⟩⟩,⟨⟨⟨Z176,(R Z4129 u120 120),Z176,Z176⟩,Z1268,Z2230,Z3489⟩,⟨Z546,(R (R Z1497 u95 95) u125 125),(R Z2381 u112 112),Z3733⟩,⟨(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2789,(R Z3908 u8 8)⟩,⟨Z1052,Z2028,Z3177,(R Z4018 u23 23)⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4152,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u18 Z1302 18),Z2285,Z3572⟩,⟨Z593,Z1516,(R u34 (R u18 Z2561 18) 34),Z3794⟩,⟨(R u18 Z885 18),(R u98 Z1827 98),Z2920,(R Z3931 u112 112)⟩,⟨(R u18 Z1087 18),Z2106,(R Z3228 u125 125),Z4040⟩⟩,⟨⟨(R u1 Z424 1),(R Z1363 u31 31),Z2315,Z3615⟩,⟨(R u15 Z634 15),Z1542,(R (R Z2671 u51 51) u60 60),Z3835⟩,⟨(R u82 (R Z916 u66 66) 82),(R (R Z1901 u97 97) u103 103),Z2965,Z3953⟩,⟨(R (R Z1176 u71 71) u95 95),(R u98 Z2151 98),Z3319,(R Z4061 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4114,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1242,Z2209,Z3445⟩,⟨(R Z510 u66 66),Z1457,Z2354,Z3686⟩,⟨Z704,(R u34 (R u1 Z1668 1) 34),Z2753,Z3883⟩,⟨(R u18 Z985 18),(R u39 Z1959 39),(R u124 (R (R Z3121 u92 92) u123 123) 124),(R Z4000 u112 112)⟩⟩,⟨⟨⟨(R Z191 u66 66),(R Z4134 u112 112),(R Z191 u66 66),(R Z191 u66 66)⟩,Z1277,(R u124 Z2252 124),Z3496⟩,⟨Z558,Z1502,(R Z2456 u47 47),Z3741⟩,⟨Z820,(R u115 Z1780 115),(R Z2805 u120 120),(R (R Z3914 u8 8) u120 120)⟩,⟨Z1063,Z2070,Z3198,(R Z4024 u23 23)⟩⟩,⟨⟨⟨(R Z400 u71 71),(R Z4162 u120 120),(R Z400 u71 71),(R Z400 u71 71)⟩,(R u82 Z1319 82),(R Z2297 u47 47),Z3581⟩,⟨Z613,Z1528,(R u98 (R u82 Z2587 82) 98),Z3803⟩,⟨(R u18 Z896 18),(R u98 Z1839 98),Z2933,(R Z3936 u120 120)⟩,⟨(R u82 Z1107 82),(R Z2115 u97 97),(R u63 Z3237 63),Z4045⟩⟩,⟨⟨(R u65 Z441 65),Z1381,(R Z2326 u125 125),Z3619⟩,⟨Z652,Z1552,Z2700,Z3847⟩,⟨Z949,(R u34 Z1910 34),(R Z2991 u60 60),Z3960⟩,⟨(R (R Z1181 u71 71) u95 95),(R u98 Z2163 98),Z3327,Z4068⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4119,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1254,Z2218,Z3458⟩,⟨(R u15 Z519 15),(R Z1470 u31 31),Z2364,Z3706⟩,⟨Z713,(R u34 Z1721 34),Z2761,(R Z3895 u8 8)⟩,⟨(R u82 Z1009 82),(R (R (R u39 Z1979 39) u47 47) u55 55),(R u63 Z3127 63),Z4008⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4140 u112 112),(R u65 Z238 65),(R u65 Z238 65)⟩,Z1285,(R u124 Z2259 124),Z3521⟩,⟨Z565,Z1507,Z2488,Z3759⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R Z1794 u97 97) u103 103),(R Z2880 u55 55),Z3920⟩,⟨Z1070,Z2086,Z3220,(R Z4029 u23 23)⟩⟩,⟨⟨(R Z404 u71 71),(R u82 Z1332 82),(R Z2302 u47 47),Z3589⟩,⟨(R Z617 u92 92),Z1533,(R u115 Z2626 115),Z3813⟩,⟨(R u82 Z902 82),(R u39 Z1854 39),Z2938,(R Z3943 u23 23)⟩,⟨(R u82 Z1114 82),(R u34 Z2125 34),(R u63 Z3266 63),Z4050⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z1393 u95 95) u123 123),Z2330,Z3635⟩,⟨Z664,(R Z1628 u31 31),(R Z2722 u55 55),Z3861⟩,⟨(R u115 Z953 115),(R u34 Z1918 34),Z2997,Z3984⟩,⟨(R (R Z1205 u8 8) u23 23),Z2180,Z3337,Z4072⟩⟩⟩,⟨⟨⟨⟨(R u65 Z130 65),(R Z4124 u112 112),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1262,(R Z2222 u123 123),Z3464⟩,⟨(R u15 Z531 15),Z1481,(R Z2376 u112 112),Z3722⟩,⟨Z721,(R u98 Z1736 98),Z2773,(R Z3901 u8 8)⟩,⟨Z1032,(R u39 Z2016 39),(R u63 Z3137 63),Z4012⟩⟩,⟨⟨⟨Z287,(R Z4146 u120 120),Z287,Z287⟩,(R u18 Z1290 18),Z2276,Z3546⟩,⟨(R Z587 u16 16),Z1512,(R Z2539 u97 97),Z3764⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1802 34),Z2912,Z3924⟩,⟨(R u18 Z1077 18),Z2093,(R (R Z3224 u125 125) u128 128),Z4034⟩⟩,⟨⟨(R u1 Z411 1),Z1345,Z2307,Z3596⟩,⟨(R u15 Z622 15),Z1538,(R (R u115 Z2644 115) u123 123),Z3829⟩,⟨(R u82 Z909 82),Z1886,(R (R Z2959 u123 123) u125 125),Z3947⟩,⟨(R u82 Z1121 82),(R u34 Z2134 34),(R u63 Z3273 63),(R Z4056 u112 112)⟩⟩,⟨⟨Z462,Z1400,Z2335,Z3644⟩,⟨Z681,Z1646,Z2733,Z3874⟩,⟨(R u115 Z963 115),(R u98 Z1936 98),Z3016,Z3988⟩,⟨Z1214,(R Z2195 u47 47),Z3359,Z4078⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z4095 u120 120),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1235,Z2203,Z3434⟩,⟨Z497,Z1447,Z2344,Z3682⟩,⟨Z701,(R (R Z1658 u92 92) u128 128),(R Z2750 u125 125),Z3880⟩,⟨(R u18 Z981 18),(R u98 Z1948 98),(R (R u124 (R Z3118 u123 123) 124) u128 128),Z3997⟩⟩,⟨⟨⟨Z184,Z4130,Z184,Z184⟩,Z1271,Z2236,Z3491⟩,⟨Z547,(R (R Z1499 u95 95) u125 125),(R u127 Z2420 127),Z3735⟩,⟨Z814,Z1746,Z2799,(R (R Z3909 u8 8) u112 112)⟩,⟨Z1053,(R (R (R Z2058 u103 103) u112 112) u120 120),Z3194,(R Z4019 u23 23)⟩⟩,⟨⟨⟨(R Z298 u66 66),(R Z4158 u120 120),(R Z298 u66 66),(R Z298 u66 66)⟩,(R u18 Z1303 18),Z2286,Z3575⟩,⟨Z595,Z1520,(R u98 (R u82 Z2577 82) 98),Z3799⟩,⟨(R u18 Z886 18),(R u98 Z1828 98),Z2926,Z3932⟩,⟨(R u18 Z1088 18),Z2109,(R Z3229 u128 128),(R Z4041 u112 112)⟩⟩,⟨⟨(R u1 Z426 1),(R Z1364 u31 31),Z2317,Z3616⟩,⟨(R Z643 u5 5),Z1545,(R u124 (R u115 Z2681 115) 124),Z3837⟩,⟨Z917,(R (R Z1904 u97 97) u103 103),Z2971,Z3956⟩,⟨(R Z1177 u95 95),(R u98 Z2154 98),Z3321,Z4062⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4115 u112 112),(R u65 Z29 65),(R u65 Z29 65)⟩,Z1247,Z2211,Z3449⟩,⟨Z512,Z1466,Z2361,Z3688⟩,⟨Z705,(R u34 (R u1 Z1669 1) 34),Z2755,Z3884⟩,⟨(R u82 Z997 82),(R u39 (R u7 Z1962 7) 39),(R (R u124 (R (R Z3122 u92 92) u123 123) 124) u128 128),Z4001⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4136 u112 112),(R u65 Z225 65),(R u65 Z225 65)⟩,Z1280,Z2253,Z3500⟩,⟨(R Z559 u79 79),Z1503,(R (R Z2458 u16 16) u47 47),Z3745⟩,⟨(R (R Z825 u79 79) u112 112),Z1781,(R u127 (R u115 Z2843 115) 127),(R Z3915 u8 8)⟩,⟨Z1064,Z2076,Z3199,(R (R Z4025 u23 23) u112 112)⟩⟩,⟨⟨⟨(R Z401 u71 71),(R Z4164 u120 120),(R Z401 u71 71),(R Z401 u71 71)⟩,(R u82 Z1322 82),(R Z2298 u47 47),Z3582⟩,⟨(R Z614 u92 92),Z1529,(R u115 Z2621 115),Z3806⟩,⟨(R u18 Z898 18),(R u98 Z1840 98),Z2934,Z3937⟩,⟨(R u82 Z1108 82),Z2117,(R u63 (R (R (R Z3247 u31 31) u47 47) u55 55) 63),(R Z4046 u120 120)⟩⟩,⟨⟨(R u65 Z443 65),(R (R (R Z1389 u92 92) u95 95) u123 123),(R Z2327 u125 125),Z3620⟩,⟨Z653,Z1606,Z2706,Z3848⟩,⟨(R u115 Z950 115),(R u34 Z1911 34),(R u124 Z2992 124),(R Z3981 u23 23)⟩,⟨Z1182,Z2170,Z3328,Z4069⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),(R Z4120 u120 120),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1256,(R Z2219 u123 123),Z3460⟩,⟨Z522,(R Z1471 u31 31),Z2365,Z3716⟩,⟨Z718,(R u34 Z1724 34),Z2762,(R Z3896 u8 8)⟩,⟨(R u82 Z1012 82),Z2011,(R u63 Z3128 63),(R Z4009 u120 120)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4143,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1286,(R u124 Z2265 124),Z3524⟩,⟨Z568,Z1508,(R Z2511 u51 51),Z3761⟩,⟨(R u18 (R u1 Z836 1) 18),Z1799,(R Z2881 u55 55),Z3921⟩,⟨Z1072,Z2088,Z3221,(R (R Z4030 u23 23) u120 120)⟩⟩,⟨⟨Z405,(R u82 Z1334 82),Z2303,Z3591⟩,⟨Z618,Z1534,(R u115 Z2630 115),Z3823⟩,⟨(R u82 Z903 82),(R u39 Z1855 39),Z2946,Z3944⟩,⟨(R u82 Z1115 82),(R u34 Z2128 34),(R u63 Z3267 63),Z4051⟩⟩,⟨⟨(R u65 Z450 65),Z1395,Z2331,Z3637⟩,⟨(R Z666 u79 79),(R (R Z1629 u16 16) u31 31),(R Z2724 u55 55),Z3866⟩,⟨Z960,(R u34 Z1922 34),Z2998,Z3985⟩,⟨Z1210,Z2184,Z3339,Z4074⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z4125,(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,Z1264,Z2223,Z3465⟩,⟨(R Z536 u3 3),Z1490,(R Z2377 u112 112),Z3724⟩,⟨Z722,(R u98 Z1739 98),Z2778,(R Z3902 u8 8)⟩,⟨(R (R Z1044 u5 5) u23 23),(R u39 Z2017 39),(R u63 Z3138 63),Z4015⟩⟩,⟨⟨⟨Z288,Z4147,Z288,Z288⟩,(R u18 Z1293 18),Z2281,Z3553⟩,⟨(R Z588 u16 16),Z1513,(R u34 (R u18 Z2551 18) 34),Z3765⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1803 34),Z2914,Z3925⟩,⟨(R u18 Z1081 18),Z2096,(R (R Z3225 u125 125) u128 128),Z4035⟩⟩,⟨⟨(R u1 Z420 1),Z1351,Z2309,Z3602⟩,⟨Z628,Z1539,(R (R u115 Z2645 115) u123 123),Z3830⟩,⟨(R u82 Z910 82),Z1887,(R (R Z2960 u123 123) u125 125),Z3950⟩,⟨Z1126,(R u34 Z2137 34),(R u63 Z3274 63),Z4057⟩⟩,⟨⟨(R Z483 u2 2),Z1402,Z2339,Z3651⟩,⟨(R Z694 u16 16),(R (R (R Z1654 u92 92) u95 95) u128 128),Z2739,Z3875⟩,⟨Z964,(R u98 Z1937 98),(R u63 Z3030 63),Z3989⟩,⟨Z1216,(R Z2196 u47 47),Z3412,Z4081⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4097,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1236,Z2205,Z3437⟩,⟨Z498,Z1453,Z2345,Z3683⟩,⟨Z702,(R u34 (R u1 Z1663 1) 34),(R Z2751 u125 125),Z3881⟩,⟨(R u18 Z982 18),(R u98 Z1950 98),(R (R u124 (R (R Z3119 u92 92) u123 123) 124) u128 128),Z3998⟩⟩,⟨⟨⟨Z185,Z4132,Z185,Z185⟩,Z1273,Z2241,Z3493⟩,⟨Z548,Z1500,(R (R (R Z2430 u79 79) u103 103) u112 112),Z3738⟩,⟨Z815,(R u39 Z1751 39),(R Z2801 u120 120),(R Z3910 u8 8)⟩,⟨Z1057,Z2064,Z3195,(R Z4020 u23 23)⟩⟩,⟨⟨⟨Z396,Z4159,Z396,Z396⟩,(R u18 Z1305 18),Z2294,Z3578⟩,⟨Z598,Z1525,(R u98 (R u82 Z2583 82) 98),Z3800⟩,⟨(R u18 Z887 18),(R u98 Z1836 98),Z2928,Z3933⟩,⟨(R u18 Z1089 18),(R Z2112 u97 97),(R u63 Z3232 63),Z4042⟩⟩,⟨⟨(R u65 Z437 65),(R Z1366 u31 31),(R Z2323 u125 125),Z3617⟩,⟨Z650,Z1546,(R u124 (R u115 Z2682 115) 124),Z3840⟩,⟨(R (R (R Z940 u3 3) u23 23) u51 51),Z1905,Z2972,(R Z3957 u120 120)⟩,⟨(R (R Z1179 u71 71) u95 95),(R u98 Z2157 98),Z3323,Z4064⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4116,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1248,Z2214,Z3452⟩,⟨(R u15 Z513 15),(R Z1468 u31 31),Z2362,Z3697⟩,⟨Z706,(R u34 Z1714 34),Z2756,Z3885⟩,⟨(R u82 Z999 82),(R u39 (R u7 Z1965 7) 39),(R u63 Z3125 63),Z4004⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z4137 u112 112) u120 120),(R u65 Z226 65),(R u65 Z226 65)⟩,Z1282,(R u124 Z2257 124),Z3505⟩,⟨(R Z560 u79 79),Z1504,(R (R Z2459 u16 16) u47 47),Z3756⟩,⟨(R (R Z826 u79 79) u112 112),(R u115 Z1782 115),(R u127 Z2847 127),(R Z3917 u8 8)⟩,⟨Z1065,Z2080,Z3200,(R Z4026 u23 23)⟩⟩,⟨⟨⟨(R Z402 u71 71),Z4166,(R Z402 u71 71),(R Z402 u71 71)⟩,(R u82 Z1323 82),(R Z2299 u47 47),Z3585⟩,⟨(R Z615 u92 92),Z1530,(R u115 Z2623 115),Z3808⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1841 98),Z2935,Z3939⟩,⟨(R u82 Z1109 82),(R u34 Z2119 34),(R u127 Z3260 127),Z4047⟩⟩,⟨⟨(R u65 Z446 65),(R (R (R Z1390 u92 92) u95 95) u123 123),(R Z2328 u125 125),Z3632⟩,⟨Z654,Z1617,Z2707,Z3849⟩,⟨Z951,(R u34 Z1916 34),(R u124 Z2994 124),(R Z3982 u23 23)⟩,⟨Z1197,Z2174,Z3333,(R Z4070 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z128 65),Z4121,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1259,(R Z2220 u123 123),Z3462⟩,⟨(R u15 Z524 15),(R Z1473 u31 31),Z2374,Z3719⟩,⟨Z719,(R u34 (R Z1729 u2 2) 34),Z2767,(R Z3898 u8 8)⟩,⟨(R Z1021 u92 92),(R u39 Z2013 39),(R u63 Z3135 63),(R Z4010 u120 120)⟩⟩,⟨⟨⟨Z275,Z4144,Z275,Z275⟩,Z1287,(R u124 Z2269 124),Z3525⟩,⟨Z575,Z1509,(R Z2512 u51 51),Z3762⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1800 34),(R Z2883 u55 55),(R Z3922 u23 23)⟩,⟨Z1074,Z2089,Z3222,(R Z4031 u23 23)⟩⟩,⟨⟨Z406,(R Z1337 u92 92),Z2304,Z3594⟩,⟨(R u15 Z619 15),Z1535,(R (R u115 Z2641 115) u123 123),Z3826⟩,⟨(R u82 Z906 82),(R u39 Z1866 39),Z2947,Z3945⟩,⟨(R u82 Z1119 82),(R u34 Z2131 34),(R u63 Z3268 63),Z4054⟩⟩,⟨⟨(R u65 Z452 65),Z1397,Z2332,Z3639⟩,⟨(R Z670 u79 79),(R (R Z1630 u16 16) u31 31),(R Z2726 u55 55),Z3868⟩,⟨(R u115 Z961 115),(R u34 Z1924 34),(R u124 Z3003 124),Z3986⟩,⟨Z1211,(R Z2191 u47 47),Z3341,(R Z4075 u120 120)⟩⟩⟩,⟨⟨⟨⟨Z172,Z4126,Z172,Z172⟩,Z1265,Z2224,Z3467⟩,⟨Z541,(R (R Z1495 u95 95) u125 125),(R Z2378 u112 112),Z3726⟩,⟨Z723,(R u98 Z1740 98),Z2787,(R Z3903 u8 8)⟩,⟨(R (R Z1046 u5 5) u23 23),(R u39 Z2019 39),(R u63 Z3139 63),Z4016⟩⟩,⟨⟨⟨Z289,Z4148,Z289,Z289⟩,(R u18 Z1297 18),Z2282,Z3559⟩,⟨(R Z590 u16 16),Z1514,(R u34 (R u18 Z2557 18) 34),Z3773⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1810 34),Z2915,Z3929⟩,⟨(R u18 Z1082 18),Z2102,(R (R Z3226 u125 125) u128 128),Z4036⟩⟩,⟨⟨(R u1 Z421 1),Z1357,Z2311,Z3613⟩,⟨(R u15 Z630 15),Z1540,(R (R u115 Z2646 115) u123 123),Z3831⟩,⟨(R u82 Z912 82),Z1898,(R (R Z2961 u123 123) u125 125),Z3951⟩,⟨Z1156,(R u98 Z2145 98),Z3317,Z4058⟩⟩,⟨⟨(R Z484 u2 2),Z1406,Z2341,Z3661⟩,⟨(R Z695 u16 16),(R (R (R Z1655 u92 92) u95 95) u128 128),Z2745,Z3877⟩,⟨Z970,(R u98 Z1938 98),(R u63 Z3031 63),Z3991⟩,⟨Z1222,Z2197,Z3417,Z4083⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4101,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1239,Z2207,Z3439⟩,⟨(R Z509 u66 66),Z1455,Z2348,Z3684⟩,⟨Z703,(R u34 (R u1 Z1666 1) 34),(R Z2752 u125 125),Z3882⟩,⟨(R u18 Z983 18),Z1955,(R (R u124 (R (R Z3120 u92 92) u123 123) 124) u128 128),(R Z3999 u112 112)⟩⟩,⟨⟨⟨(R Z190 u66 66),(R Z4133 u112 112),(R Z190 u66 66),(R Z190 u66 66)⟩,Z1274,(R Z2247 u60 60),Z3495⟩,⟨Z554,Z1501,Z2446,Z3739⟩,⟨Z817,(R (R Z1770 u3 3) u51 51),(R Z2802 u120 120),(R Z3913 u8 8)⟩,⟨Z1058,Z2067,Z3196,(R Z4023 u23 23)⟩⟩,⟨⟨⟨Z399,Z4161,Z399,Z399⟩,(R u18 Z1306 18),Z2295,Z3579⟩,⟨(R Z612 u92 92),Z1527,(R u98 (R u82 Z2586 82) 98),Z3801⟩,⟨(R u18 Z893 18),(R u98 Z1837 98),Z2931,Z3935⟩,⟨(R u82 Z1103 82),(R Z2114 u97 97),(R u63 Z3233 63),Z4043⟩⟩,⟨⟨(R u65 Z440 65),(R Z1367 u31 31),(R Z2325 u125 125),Z3618⟩,⟨Z651,Z1547,(R u124 Z2693 124),Z3841⟩,⟨Z948,(R u34 Z1906 34),(R Z2989 u60 60),Z3958⟩,⟨(R (R Z1180 u71 71) u95 95),(R u98 Z2160 98),Z3325,Z4065⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4117,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1251,(R Z2217 u123 123),Z3456⟩,⟨(R u15 Z518 15),(R Z1469 u31 31),Z2363,Z3703⟩,⟨Z707,(R u34 Z1720 34),Z2757,Z3886⟩,⟨(R u82 Z1000 82),(R u39 (R u7 Z1971 7) 39),(R u63 Z3126 63),Z4007⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4138 u112 112),(R u65 Z237 65),(R u65 Z237 65)⟩,Z1283,Z2258,Z3517⟩,⟨(R Z564 u79 79),Z1506,(R (R Z2460 u16 16) u47 47),Z3758⟩,⟨(R (R Z827 u79 79) u112 112),(R u115 Z1792 115),(R u127 (R u115 Z2850 115) 127),Z3918⟩,⟨Z1069,Z2083,Z3201,(R Z4027 u23 23)⟩⟩,⟨⟨(R Z403 u71 71),(R u82 Z1331 82),(R Z2300 u47 47),Z3587⟩,⟨(R Z616 u92 92),Z1532,(R u115 Z2624 115),Z3809⟩,⟨(R u82 Z901 82),Z1852,Z2937,Z3941⟩,⟨(R u82 Z1113 82),(R u34 Z2122 34),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),Z4049⟩⟩,⟨⟨(R u65 Z447 65),(R (R (R Z1392 u92 92) u95 95) u123 123),Z2329,Z3633⟩,⟨Z663,(R (R Z1627 u16 16) u31 31),(R Z2721 u55 55),Z3854⟩,⟨(R u115 Z952 115),(R u34 Z1917 34),(R u124 Z2995 124),Z3983⟩,⟨Z1200,Z2179,Z3335,Z4071⟩⟩⟩,⟨⟨⟨⟨(R u65 Z129 65),Z4123,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1260,(R Z2221 u123 123),Z3463⟩,⟨(R u15 Z525 15),Z1478,Z2375,Z3721⟩,⟨Z720,(R u98 Z1735 98),Z2768,(R (R Z3900 u8 8) u23 23)⟩,⟨Z1023,(R u39 Z2014 39),(R u63 Z3136 63),Z4011⟩⟩,⟨⟨⟨Z277,(R Z4145 u120 120),Z277,Z277⟩,Z1288,(R Z2271 u112 112),Z3545⟩,⟨(R Z586 u16 16),Z1510,(R u115 Z2525 115),Z3763⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1801 34),(R Z2884 u55 55),Z3923⟩,⟨Z1076,Z2091,Z3223,(R Z4033 u23 23)⟩⟩,⟨⟨(R u1 Z408 1),Z1341,Z2306,Z3595⟩,⟨(R u15 Z621 15),Z1536,(R (R u115 Z2642 115) u123 123),Z3827⟩,⟨(R u82 Z907 82),(R Z1877 u5 5),Z2948,Z3946⟩,⟨(R u82 Z1120 82),(R u34 Z2132 34),(R u63 Z3272 63),Z4055⟩⟩,⟨⟨Z455,Z1399,Z2333,Z3641⟩,⟨Z671,(R (R Z1631 u16 16) u31 31),Z2732,Z3873⟩,⟨(R u115 Z962 115),(R u98 Z1932 98),(R u124 Z3004 124),Z3987⟩,⟨Z1213,(R Z2193 u47 47),Z3352,Z4076⟩⟩⟩,⟨⟨⟨⟨Z175,Z4128,Z175,Z175⟩,Z1267,Z2228,Z3488⟩,⟨Z542,(R (R Z1496 u95 95) u125 125),(R Z2379 u112 112),Z3730⟩,⟨(R u15 (R u7 Z735 7) 15),(R u98 Z1742 98),Z2788,(R Z3907 u8 8)⟩,⟨Z1051,Z2025,(R u63 Z3140 63),(R Z4017 u23 23)⟩⟩,⟨⟨⟨Z293,Z4151,Z293,Z293⟩,(R u18 Z1299 18),Z2283,Z3560⟩,⟨Z592,Z1515,(R u34 (R u18 Z2560 18) 34),Z3774⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1813 34),Z2916,Z3930⟩,⟨(R u18 Z1083 18),Z2103,(R (R Z3227 u125 125) u128 128),Z4039⟩⟩,⟨⟨(R u1 Z423 1),(R Z1362 u31 31),Z2313,Z3614⟩,⟨(R u15 Z631 15),Z1541,Z2647,Z3832⟩,⟨(R u82 Z914 82),(R (R Z1900 u97 97) u103 103),(R (R Z2964 u123 123) u125 125),(R Z3952 u112 112)⟩,⟨Z1159,(R u98 Z2148 98),Z3318,Z4060⟩⟩,⟨⟨Z486,Z1411,Z2342,Z3665⟩,⟨(R Z697 u16 16),(R (R Z1656 u95 95) u128 128),(R Z2747 u125 125),Z3878⟩,⟨(R u18 Z971 18),(R u98 Z1942 98),(R u63 Z3037 63),Z3995⟩,⟨Z1225,Z2198,Z3424,(R Z4085 u112 112)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
