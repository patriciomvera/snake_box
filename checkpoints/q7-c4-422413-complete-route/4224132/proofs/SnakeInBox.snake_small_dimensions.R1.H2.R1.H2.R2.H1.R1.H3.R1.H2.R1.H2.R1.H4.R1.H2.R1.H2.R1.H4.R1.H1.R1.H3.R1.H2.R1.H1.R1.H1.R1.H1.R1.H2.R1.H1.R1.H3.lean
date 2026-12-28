import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2548191 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 105563585773596) (lf 155655) (lf 155655)) (lf 127005338427527) (lf 5436465227) (lf 134706483585203)) (node (node (lf 43431850270727) (lf 131953610063926) (lf 43431850270727) (lf 43431850270727)) (lf 106114751783057) (lf 16443416725) (lf 2023647)) (node (node (lf 17044108140563) (lf 16912449632) (lf 17044108140563) (lf 17044108140563)) (lf 136352328261814) (lf 68725987057755) (lf 3522871)) (node (lf 33537319477275) (lf 1679561) (lf 66528037642313) (lf 3482023))) (node (node (node (lf 4765048839) (lf 12885426206) (lf 4765048839) (lf 4765048839)) (lf 1433771) (lf 62128917192781) (lf 139104933028083)) (node (node (lf 44533509398541) (lf 12885450816) (lf 44533509398541) (lf 44533509398541)) (lf 133603213631667) (lf 9076770979996205891734) (lf 3178765)) (node (lf 118209782145159) (lf 103366643761306) (lf 139103053766861) (lf 3178821)) (node (lf 8117414157133615939724) (lf 117661167575174) (lf 129757540335786) (lf 3187075))) (node (node (node (lf 84122371432583) (lf 639011) (lf 84122371432583) (lf 84122371432583)) (lf 1941693) (lf 102157552558725185994768402) (lf 16577781943)) (node (node (lf 7674638256168252850312) (lf 16107044931) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 31339772796951) (lf 136903762043093) (lf 3359007)) (node (lf 7969714099905612644488) (lf 106115557187741) (lf 1585320401323098192) (lf 3359063)) (node (lf 53328528793625) (lf 15638077641) (lf 925775) (lf 105562780467216))) (node (node (node (lf 13624254603) (lf 11677728814) (lf 13624254603) (lf 13624254603)) (lf 792729753094504590) (lf 6241820755) (lf 2072701)) (node (node (lf 14161191059) (lf 126458199326806) (lf 14161191059) (lf 14161191059)) (lf 35737953558581) (lf 122610379350219) (lf 3244331)) (node (lf 50029859659787) (lf 106115557171377) (lf 6913024071) (lf 3490145)) (node (lf 105563922071704) (lf 7315497035) (lf 132507057660081) (lf 102264782405656)))) (node (node (node (node (lf 1204359) (lf 119857237147676) (lf 1204359) (lf 1204359)) (lf 126456052375686) (lf 5302214727) (lf 1099011914909499570)) (node (node (lf 25840603750411) (lf 105565599039546) (lf 25840603750411) (lf 25840603750411)) (lf 16174817457) (lf 1540279456911474758) (lf 3195139)) (node (node (lf 47832447000599) (lf 16643981413) (lf 47832447000599) (lf 47832447000599)) (lf 33539064487963) (lf 68725718605853) (lf 3506491)) (node (lf 51131384569883) (lf 1630279) (lf 132506789404873) (lf 3506547))) (node (node (node (lf 10134610055) (lf 14630469662) (lf 10134610055) (lf 10134610055)) (lf 102816082649227) (lf 62128917192721) (lf 138555110105330)) (node (node (lf 82209907429036952849072136) (lf 12885688384) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 133053390700723) (lf 53332287348821) (lf 3457297)) (node (lf 84628054252200188107210760) (lf 35738222026805) (lf 139103053652125) (lf 3293509)) (node (lf 17044242358287) (lf 4899528713) (lf 1639371844329701452) (lf 3416479))) (node (node (node (lf 1138699) (lf 15435874339) (lf 1138699) (lf 1138699)) (lf 26941189349391) (lf 118211795902611) (lf 1693419988130267224)) (node (node (lf 1812111379) (lf 14362001486) (lf 1812111379) (lf 1812111379)) (lf 1396146674501730326) (lf 136903762043033) (lf 3490079)) (node (lf 7969822190145161560200) (lf 139100906021021) (lf 1859683) (lf 3539287)) (node (lf 53328528777241) (lf 15638012041) (lf 647215) (lf 119856431841296))) (node (node (node (lf 11476885643) (lf 133052584837166) (lf 11476885643) (lf 11476885643)) (lf 1450033) (lf 5973385237) (lf 1711436585662906428)) (node (node (lf 12013756563) (lf 138552827412566) (lf 12013756563) (lf 12013756563)) (lf 66524816023607) (lf 122610245066955) (lf 3522863)) (node (lf 120407060603027) (lf 869298094524989600) (lf 128108608643239) (lf 3309923)) (node (lf 352291) (lf 7315628109) (lf 1085497268139327664) (lf 117657945423896)))) (node (node (node (node (lf 1006706695) (lf 131951865233436) (lf 1006706695) (lf 1006706695)) (lf 3288670217) (lf 1712209) (lf 66528306159701)) (node (node (lf 43433863667727) (lf 119859250413626) (lf 43433863667727) (lf 43433863667727)) (lf 63225878454323) (lf 119311441748167) (lf 3326211)) (node (node (lf 47830836371463) (lf 136354877866086) (lf 47830836371463) (lf 47830836371463)) (lf 1414163272302936090) (lf 53332555702301) (lf 3350935)) (node (lf 85837127663781805736280076) (lf 47833655336967) (lf 136355080093896) (lf 3252619))) (node (node (node (lf 13355901063) (lf 16107044894) (lf 13355901063) (lf 13355901063)) (lf 1450155) (lf 114912656949392) (lf 16712130803)) (node (node (lf 97317584773257) (lf 133053792796736) (lf 97317584773257) (lf 97317584773257)) (lf 4094074931) (lf 53332287348761) (lf 3375385)) (node (lf 119307817394327) (lf 68723570860061) (lf 1135028616763637916) (lf 3457353)) (node (lf 1288046537603203086) (lf 7047159881) (lf 16980484301) (lf 3383707))) (node (node (node (lf 1812062219) (lf 16912449571) (lf 1812062219) (lf 1812062219)) (lf 3288719375) (lf 120410953375891) (lf 136905775456473)) (node (node (lf 3422740499) (lf 15435874382) (lf 3422740499) (lf 3422740499)) (lf 135802102669491) (lf 977398781112287384) (lf 3227941)) (node (lf 32437673631771) (lf 16980091037) (lf 827491) (lf 3440987)) (node (lf 53328528744465) (lf 50033081278475) (lf 7584194641) (lf 131951059927056))) (node (node (node (lf 1207006483456303114) (lf 105565330604086) (lf 1207006483456303114) (lf 1207006483456303114)) (lf 35737416572945) (lf 14832804051) (lf 139104664395965)) (node (node (lf 46731190542357) (lf 131956025983066) (lf 46731190542357) (lf 46731190542357)) (lf 66524816023605) (lf 8191345281055680184474) (lf 3162419)) (node (lf 120409073868947) (lf 106115221553312) (lf 135805190037671) (lf 3309929)) (node (lf 1315106070263562274) (lf 14832738507) (lf 64329148424243) (lf 131951596797976)))) (node (node (node (node (lf 2617368583) (lf 286750) (lf 2617368583) (lf 2617368583)) (lf 1400875) (lf 44535523123217) (lf 68727597867093)) (node (node (lf 79174434898054) (lf 131953878499386) (lf 79174434898054) (lf 79174434898054)) (lf 92484965266054652776169490) (lf 122609976631447) (lf 3547567)) (node (node (lf 100615582834823) (lf 138554572243056) (lf 100615582834823) (lf 100615582834823)) (lf 103916399583387) (lf 105180088500219139439820828) (lf 3473729)) (node (lf 121508719763613) (lf 127008023060679) (lf 15235375275) (lf 3449251))) (node (node (node (lf 22541129293831) (lf 11677319203) (lf 22541129293831) (lf 22541129293831)) (lf 1548465) (lf 63228026200147) (lf 16577880295)) (node (node (lf 6493974569610265067656) (lf 14362001475) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 4094074901) (lf 53332287332377) (lf 3375389)) (node (lf 119307280490633) (lf 68723570810909) (lf 53332555800657) (lf 3440975)) (node (lf 35736342749213) (lf 14027399367) (lf 16980517101) (lf 9663963152))) (node (node (node (lf 5033385995) (lf 11677491246) (lf 5033385995) (lf 5033385995)) (lf 11142049619144025096206) (lf 1089988771796639890) (lf 1121531563521933496)) (node (node (lf 5570453523) (lf 16912449614) (lf 5570453523) (lf 5570453523)) (lf 1107986675685277846) (lf 1558296054712647754) (lf 3162407)) (node (lf 50031738724379) (lf 1441187618913452080) (lf 1892455) (lf 3318163)) (node (lf 106113677893785) (lf 14698504331) (lf 7583965233) (lf 85772107743256))) (node (node (node (lf 1171471) (lf 119858981978166) (lf 1171471) (lf 1171471)) (lf 11216124826914795094032) (lf 16443449557) (lf 139104597278908)) (node (node (lf 117108525703317) (lf 15435874400) (lf 117108525703317) (lf 117108525703317)) (lf 136902151184567) (lf 999919527894007962) (lf 3359031)) (node (lf 981886983818403986) (lf 680003) (lf 1108013067185733798) (lf 3309933)) (node (lf 56628540203047) (lf 14027432077) (lf 1666395090623021106) (lf 10469269532))))) (node (node (node (node (node (lf 155659) (lf 10469531676) (lf 155659) (lf 155659)) (lf 127005875298439) (lf 5436465223) (lf 1108019665061036242)) (node (node (lf 25840603766799) (lf 133053121708086) (lf 25840603766799) (lf 25840603766799)) (lf 132504104607919) (lf 1761367) (lf 2015454)) (node (node (lf 17044108140551) (lf 15435874405) (lf 17044108140551) (lf 17044108140551)) (lf 136351858475160) (lf 53332555816989) (lf 3359035)) (node (lf 51129505521691) (lf 1745097) (lf 66528037642281) (lf 3359091))) (node (node (node (lf 9597689991) (lf 548894) (lf 9597689991) (lf 9597689991)) (lf 12550758539) (lf 53331750395921) (lf 136905641320661)) (node (node (lf 44533509398537) (lf 12885540928) (lf 44533509398537) (lf 44533509398537)) (lf 133602945163411) (lf 9076798002144061472918) (lf 3244301)) (node (lf 1253401) (lf 846779546229620890) (lf 121510733389981) (lf 3195205)) (node (lf 8117414155484147122316) (lf 126457260597382) (lf 15168258218) (lf 3219847))) (node (node (node (lf 110511187435657) (lf 14362001443) (lf 110511187435657) (lf 110511187435657)) (lf 1941645) (lf 102158438020455122562727954) (lf 16577650871)) (node (node (lf 7674638256168252833928) (lf 16241279043) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 11437233557518980268054) (lf 119311441764505) (lf 3408159)) (node (lf 7969822190145161576596) (lf 139101174472891) (lf 1585320401323098144) (lf 3408215)) (node (lf 35736342749201) (lf 14027399305) (lf 925743) (lf 9664225296))) (node (node (node (lf 10403045515) (lf 11677769774) (lf 10403045515) (lf 10403045515)) (lf 96768768688270) (lf 7852433491) (lf 68727329235005)) (node (node (lf 10403111059) (lf 131955757547606) (lf 10403111059) (lf 10403111059)) (lf 66524279136309) (lf 122610379350171) (lf 3309867)) (node (lf 50031738740763) (lf 106115557171361) (lf 6912794663) (lf 3514795)) (node (lf 105563922071696) (lf 6241787981) (lf 132506789224625) (lf 105563317338136)))) (node (node (node (node (lf 1204363) (lf 10469769244) (lf 1204363) (lf 1204363)) (lf 3288670247) (lf 5302214671) (lf 1108019114164240562)) (node (node (lf 43432789794827) (lf 12482797626) (lf 43432789794827) (lf 43432789794827)) (lf 16174686353) (lf 1540279456911474710) (lf 3227907)) (node (node (lf 30238650327059) (lf 16912449637) (lf 30238650327059) (lf 30238650327059)) (lf 32439015923739) (lf 68725987057749) (lf 3522875)) (node (lf 51131384569869) (lf 47834058006599) (lf 136904835915977) (lf 3539315))) (node (node (node (lf 11208351879) (lf 786462) (lf 11208351879) (lf 11208351879)) (lf 12550791339) (lf 132505178579089) (lf 136355885498580)) (node (node (lf 88520417992841) (lf 12885729344) (lf 88520417992841) (lf 88520417992841)) (lf 133053122240658) (lf 66526426882133) (lf 3522833)) (node (lf 88520954929301) (lf 35738222026781) (lf 1135028616763703500) (lf 3342661)) (node (lf 1288047087694594070) (lf 5973352521) (lf 16980517101) (lf 3441021))) (node (node (node (lf 1006739467) (lf 16107044899) (lf 1006739467) (lf 1006739467)) (lf 3288719403) (lf 133605361361107) (lf 1693419988130267192)) (node (node (lf 3422724115) (lf 14630469710) (lf 3422724115) (lf 3422724115)) (lf 1396146124410372118) (lf 136903762026649) (lf 3522847)) (node (lf 1269787) (lf 12953559197) (lf 13060754226330580041762) (lf 3293529)) (node (lf 35736342732817) (lf 8560262142083443769480) (lf 1648379043114500142) (lf 9664462864))) (node (node (node (lf 13624369291) (lf 136351119769646) (lf 13624369291) (lf 13624369291)) (lf 35737416622121) (lf 6241820693) (lf 1711436585126035516)) (node (node (lf 14161240211) (lf 14630518874) (lf 14161240211) (lf 14161240211)) (lf 66524279136297) (lf 122610245066907) (lf 3178801)) (node (lf 102814874558603) (lf 106115490054320) (lf 135805324288199) (lf 3342691)) (node (lf 417827) (lf 6241755149) (lf 132506990543024) (lf 119856968712216)))) (node (node (node (node (lf 2617319431) (lf 133051376877596) (lf 2617319431) (lf 2617319431)) (lf 7046832169) (lf 53331750412365) (lf 66528306159669)) (node (node (lf 81605370723237347941498886) (lf 12483035194) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 63225878470707) (lf 122610110881991) (lf 3350935)) (node (node (lf 47832447049751) (lf 138553901154406) (lf 47832447049751) (lf 47832447049751)) (lf 1414162721943142426) (lf 68725987057693) (lf 3375425)) (node (lf 88521223397525) (lf 56630687948871) (lf 136355549880520) (lf 3375481))) (node (node (node (lf 13356032135) (lf 16241279006) (lf 13356032135) (lf 13356032135)) (lf 1548459) (lf 1728595) (lf 16712130791)) (node (node (lf 114909770817673) (lf 136352327729216) (lf 114909770817673) (lf 114909770817673)) (lf 7852171315) (lf 66526426882121) (lf 3490073)) (node (lf 119307280507017) (lf 35738221977629) (lf 1135028616360984732) (lf 3162443)) (node (lf 1318945) (lf 5973286921) (lf 2072813) (lf 83572547584016))) (node (node (node (lf 2885804043) (lf 100067235512366) (lf 2885804043) (lf 2885804043)) (lf 3154468903) (lf 133605092909203) (lf 136905641238745)) (node (node (lf 5570224147) (lf 16107044942) (lf 5570224147) (lf 5570224147)) (lf 100617327796375) (lf 1794139) (lf 3260709)) (node (lf 50029859676187) (lf 1581121) (lf 860261) (lf 3490139)) (node (lf 53330676293657) (lf 12175202411205714526218) (lf 7584194609) (lf 133050571571216))) (node (node (node (lf 86321394720907) (lf 12214362166) (lf 86321394720907) (lf 86321394720907)) (lf 62126769446953) (lf 16443416787) (lf 139104127525053)) (node (node (lf 10182981059645284720658) (lf 136354072559706) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 66524816023593) (lf 999920078253867162) (lf 3277107)) (node (lf 120409073868939) (lf 869298094524989600) (lf 1108013067185963206) (lf 3342697)) (node (lf 1368103) (lf 15906480331) (lf 1666395641519816786) (lf 136349643374616)))) (node (node (node (node (lf 4764852231) (lf 11677319198) (lf 4764852231) (lf 4764852231)) (lf 1342097980609806346) (lf 62128917192783) (lf 68727597867061)) (node (node (lf 95667109314694) (lf 133053390143546) (lf 95667109314694) (lf 95667109314694)) (lf 92487031301390908245950482) (lf 9076798002144061571270) (lf 3383707)) (node (node (lf 118207768879239) (lf 136355683172466) (lf 118207768879239) (lf 118207768879239)) (lf 102816351084699) (lf 105181121517887267174711324) (lf 3506497)) (node (lf 6936696433977169445004) (lf 118210990497927) (lf 15839543498) (lf 3473785))) (node (node (node (lf 40133852274697) (lf 12214255651) (lf 40133852274697) (lf 40133852274697)) (lf 1450125) (lf 63228026216531) (lf 16577880279)) (node (node (lf 7674566190327676371080) (lf 14630469699) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 7852236853) (lf 66526963769417) (lf 3391773)) (node (lf 119309428072601) (lf 11658630518499585720348) (lf 53332555800609) (lf 3162451)) (node (lf 53328528793629) (lf 14564270279) (lf 16175177933) (lf 95667175669776))) (node (node (node (lf 5033517067) (lf 11677581358) (lf 5033517067) (lf 5033517067)) (lf 97318524510375) (lf 1089990970819895442) (lf 1121531563521802424)) (node (node (lf 10134659219) (lf 119861129461846) (lf 10134659219) (lf 10134659219)) (lf 1107986675685179542) (lf 1558296054712647706) (lf 3211559)) (node (lf 32437673615379) (lf 1441187618913452064) (lf 7047274595) (lf 3375457)) (node (lf 106113677893777) (lf 119860459298954) (lf 62129722499121) (lf 10200793112))) (node (node (node (lf 17043571204107) (lf 12214599734) (lf 17043571204107) (lf 17043571204107)) (lf 12953460911) (lf 14564368533) (lf 139104060407996)) (node (node (lf 116558434312338) (lf 16107044960) (lf 116558434312338) (lf 116558434312338)) (lf 136901614297241) (lf 1810525) (lf 3408183)) (node (lf 981886983818403978) (lf 811075) (lf 1108012517094375590) (lf 3342701)) (node (lf 88859811084653856798556166) (lf 15906611405) (lf 135806129692883) (lf 95667980976156))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 10469621788) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 100067236438150) (lf 44535523106831) (lf 1108019665061036210)) (node (node (lf 43432789811215) (lf 136351656640566) (lf 43432789811215) (lf 43432789811215)) (lf 132503030849681) (lf 48934106587159) (lf 3162371)) (node (node (lf 30238650343447) (lf 16107044965) (lf 30238650343447) (lf 30238650343447)) (lf 136352328261784) (lf 68725718605909) (lf 3391803)) (node (lf 51129237069845) (lf 1745101) (lf 108807456308923179341512744) (lf 3391859))) (node (node (node (lf 11208302727) (lf 639006) (lf 11208302727) (lf 11208302727)) (lf 1532075) (lf 62128917192777) (lf 139104664576213)) (node (node (lf 82209907356971112272592904) (lf 117660629778496) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 133603213598867) (lf 9076798001593970114710) (lf 3211535)) (node (lf 31338296188951) (lf 102816283967642) (lf 139103053766813) (lf 3227973)) (node (lf 8117414157133615890572) (lf 1646665) (lf 1941613) (lf 3375485))) (node (node (node (lf 109960827576454) (lf 14630469667) (lf 109960827576454) (lf 109960827576454)) (lf 1062952877965000844) (lf 120410953392339) (lf 2039929)) (node (node (lf 1204243) (lf 16643981379) (lf 1204243) (lf 1204243)) (lf 1396146674501828646) (lf 136903762043081) (lf 3440927)) (node (lf 7969822186296669536392) (lf 12685107357) (lf 1585320401323032608) (lf 3424599)) (node (lf 53328528793617) (lf 15638143177) (lf 843855) (lf 9664315408))) (node (node (node (lf 11476787339) (lf 126455514972206) (lf 11476787339) (lf 11476787339)) (lf 96768768655502) (lf 6241853525) (lf 1711436585663037532)) (node (node (lf 12013723795) (lf 133055269191766) (lf 12013723795) (lf 12013723795)) (lf 35737953558569) (lf 121510733439179) (lf 3326251)) (node (lf 85232590957988797898440714) (lf 106115557105825) (lf 135805324288227) (lf 3539297)) (node (lf 105563922038928) (lf 7315529805) (lf 132506990739664) (lf 10201096216)))) (node (node (node (node (lf 9799024774) (lf 10469810204) (lf 9799024774) (lf 9799024774)) (lf 3825541159) (lf 5302181903) (lf 2007157)) (node (node (lf 25840603750407) (lf 12482887738) (lf 25840603750407) (lf 25840603750407)) (lf 132504104607889) (lf 1540279456911376406) (lf 3260675)) (node (node (lf 47830836371475) (lf 131956831289446) (lf 47830836371475) (lf 47830836371475)) (lf 1414163272303001642) (lf 53332555767837) (lf 3244349)) (node (lf 85835946946058649289785356) (lf 43435608825863) (lf 136905372803273) (lf 3309941))) (node (node (node (lf 13355835527) (lf 827422) (lf 13355835527) (lf 13355835527)) (lf 11745452171) (lf 132505178546321) (lf 138554908754132)) (node (node (lf 97317584773263) (lf 126456722931776) (lf 97317584773263) (lf 97317584773263)) (lf 133053390676114) (lf 53332287348809) (lf 3178773)) (node (lf 84122774184073) (lf 68723839311931) (lf 995415378645057692) (lf 3211591)) (node (lf 1288047087694594062) (lf 7047094345) (lf 16175177933) (lf 3506557))) (node (node (node (lf 1812045835) (lf 16241279011) (lf 1812045835) (lf 1812045835)) (lf 26941189316623) (lf 120410819158163) (lf 1693419988130136120)) (node (node (lf 5570207763) (lf 786510) (lf 5570207763) (lf 5570207763)) (lf 101717107957927) (lf 136903761928345) (lf 3178789)) (node (lf 17044376608787) (lf 16980123837) (lf 16309346531) (lf 3359067)) (node (lf 53328528777233) (lf 1663051) (lf 1974385) (lf 9664503824))) (node (node (node (lf 13624500363) (lf 138550143057966) (lf 13624500363) (lf 13624500363)) (lf 35737416622097) (lf 7852433429) (lf 14020088509751603462204)) (node (node (lf 14161436819) (lf 14630559834) (lf 14161436819) (lf 14161436819)) (lf 66524279136281) (lf 122610245001371) (lf 3211569)) (node (lf 120407060603019) (lf 106115490054304) (lf 135805324288167) (lf 3211625)) (node (lf 811043) (lf 7315496973) (lf 132506722107568) (lf 10201333784)))) (node (node (node (node (lf 4764803079) (lf 136349911810076) (lf 4764803079) (lf 4764803079)) (lf 3825541129) (lf 44535523155985) (lf 68727329415253)) (node (node (lf 96216999387275) (lf 12483076154) (lf 96216999387275) (lf 96216999387275)) (lf 63225610002451) (lf 135804250415303) (lf 3449251)) (node (node (lf 100615582834835) (lf 133057014022256) (lf 100615582834835) (lf 100615582834835)) (lf 103916399648939) (lf 68725718556701) (lf 3408193)) (node (lf 103914654638235) (lf 47834057990151) (lf 15906660555) (lf 3408249))) (node (node (node (lf 1122313) (lf 16643981342) (lf 1122313) (lf 1122313)) (lf 1400973) (lf 50033618231379) (lf 16712130775)) (node (node (lf 114910844559497) (lf 138551351017536) (lf 114910844559497) (lf 114910844559497)) (lf 4094107701) (lf 66526426882073) (lf 3522841)) (node (lf 101715631349909) (lf 68723839311925) (lf 14967070935) (lf 3342667)) (node (lf 18144022470681) (lf 7047028745) (lf 1941709) (lf 85771570872336))) (node (node (node (lf 5033287691) (lf 102266258800686) (lf 5033287691) (lf 5033287691)) (lf 3154468879) (lf 133605361344659) (lf 136905641238713)) (node (node (lf 3422773267) (lf 16241279054) (lf 3422773267) (lf 3422773267)) (lf 828762948696850582) (lf 51133398212635) (lf 3309861)) (node (lf 32437539397651) (lf 35738222010417) (lf 893029) (lf 3539291)) (node (lf 53330676293649) (lf 14698520779) (lf 7584161873) (lf 136349106503696))) (node (node (node (lf 10537279629) (lf 12214452278) (lf 10537279629) (lf 10537279629)) (lf 62125695639569) (lf 14295916693) (lf 139104597410012)) (node (node (lf 10182981059645553156114) (lf 138553095848026) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 66524816023577) (lf 999920078253801626) (lf 3309875)) (node (lf 837755303000948874) (lf 581699) (lf 1108013067185963174) (lf 3178861)) (node (lf 30239724216359) (lf 14832771277) (lf 1666395641519816754) (lf 138548666662936)))) (node (node (node (node (lf 2617434119) (lf 12214255646) (lf 2617434119) (lf 2617434119)) (lf 12550791339) (lf 53331750412305) (lf 112434528969722038816768052)) (node (node (lf 1187857) (lf 136351925076026) (lf 1187857) (lf 1187857)) (lf 92487031319405306755432466) (lf 8191327264458147414166) (lf 3211529)) (node (node (lf 118209782161559) (lf 138554706460786) (lf 118209782161559) (lf 118209782161559)) (lf 103366643826858) (lf 139103053766869) (lf 3522881)) (node (lf 8117288054694580748428) (lf 127007083520135) (lf 15839543466) (lf 3506553))) (node (node (node (lf 9740205152083120300038) (lf 12482723875) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 1941681) (lf 63227757748243) (lf 16577880247)) (node (node (lf 7674638247921714299016) (lf 786499) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 7852171285) (lf 66526963769369) (lf 3490077)) (node (lf 119309428007049) (lf 11658900734477227950108) (lf 53332555735073) (lf 3277139)) (node (lf 18144022437905) (lf 15638012103) (lf 16980484301) (lf 100065222246416))) (node (node (node (lf 10403029131) (lf 117659421818926) (lf 10403029131) (lf 10403029131)) (lf 97318524477583) (lf 1744981) (lf 9187586568371679461560)) (node (node (lf 10403094675) (lf 14362083414) (lf 10403094675) (lf 10403094675)) (lf 1107986125593821334) (lf 1558296054712582170) (lf 3309863)) (node (lf 50029859659795) (lf 1441187618913386528) (lf 7047274567) (lf 3408225)) (node (lf 106113677861009) (lf 1679437) (lf 62129454063665) (lf 95667712540696))) (node (node (node (lf 43431850270731) (lf 12214640694) (lf 43431850270731) (lf 43431850270731)) (lf 11879702673) (lf 16443482325) (lf 1139544861982818492)) (node (node (lf 116558702747794) (lf 16241279072) (lf 116558702747794) (lf 116558702747794)) (lf 136902151184537) (lf 53332555817045) (lf 3424567)) (node (lf 981886983751221386) (lf 630857) (lf 1908841) (lf 3285391)) (node (lf 100617059360903) (lf 14832738445) (lf 135806129692851) (lf 100066027552796))))) (node (node (node (node (node (lf 1138823) (lf 117658213859356) (lf 1138823) (lf 1138823)) (lf 126455515504774) (lf 5436465167) (lf 1108019665060905138)) (node (node (lf 43433863553039) (lf 138550679928886) (lf 43433863553039) (lf 43433863553039)) (lf 12953460881) (lf 47834326425623) (lf 3187075)) (node (node (lf 47830836387863) (lf 16241279077) (lf 47830836387863) (lf 47830836387863)) (lf 1531963) (lf 68725718605901) (lf 3440955)) (node (lf 51129237069837) (lf 14228750536) (lf 136905372803303) (lf 3424627))) (node (node (node (lf 13355786375) (lf 14362001438) (lf 13355786375) (lf 13355786375)) (lf 1400971) (lf 53331750363153) (lf 139104933028053)) (node (node (lf 82209907429036952849072140) (lf 119859653066816) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 102266796662930) (lf 1777753) (lf 3244303)) (node (lf 84628054252200188107210772) (lf 1548349) (lf 139103053717661) (lf 3260741)) (node (lf 18144022421519) (lf 5436416071) (lf 68727060930637) (lf 3391869))) (node (node (node (lf 109961364447366) (lf 786467) (lf 109961364447366) (lf 109961364447366)) (lf 1433647) (lf 133605092925651) (lf 66528305946681)) (node (node (lf 1543675923) (lf 16912449603) (lf 1543675923) (lf 1543675923)) (lf 1396146674501828630) (lf 119311441666201) (lf 3473695)) (node (lf 7969822190145161576584) (lf 16980091067) (lf 1585320401054597152) (lf 3490135)) (node (lf 53330676293663) (lf 14564270217) (lf 843823) (lf 117657408552976))) (node (node (node (lf 13624270987) (lf 131953073193006) (lf 13624270987) (lf 13624270987)) (lf 96218677297294) (lf 7852466261) (lf 1711436585663037500)) (node (node (lf 14161207443) (lf 136353804124246) (lf 14161207443) (lf 14161207443)) (lf 35737953558553) (lf 121510733373595) (lf 3359023)) (node (lf 102814874558611) (lf 106115288670369) (lf 128108608643271) (lf 3162467)) (node (lf 319523) (lf 5436448781) (lf 132506990739632) (lf 10201186328)))) (node (node (node (node (lf 1105927) (lf 126454307012636) (lf 1105927) (lf 1105927)) (lf 3825606697) (lf 12322785372643846045710) (lf 68727597867123)) (node (node (lf 43432789794823) (lf 117660227125306) (lf 43432789794823) (lf 43432789794823)) (lf 1466419) (lf 1540278906820018198) (lf 3293443)) (node (node (lf 30238650327047) (lf 133056342933606) (lf 30238650327047) (lf 30238650327047)) (lf 1414163272303001626) (lf 68725987057741) (lf 3277117)) (node (lf 85837127663781805736280084) (lf 56630687899719) (lf 131957033582792) (lf 3342709))) (node (node (node (lf 11208417415) (lf 15435874334) (lf 11208417415) (lf 11208417415)) (lf 12550758539) (lf 131955422757064) (lf 138555110105300)) (node (node (lf 114909770817679) (lf 131954281152576) (lf 114909770817679) (lf 114909770817679)) (lf 3825639475) (lf 66526963769431) (lf 3277077)) (node (lf 88520954929289) (lf 33539064504349) (lf 1135028616763703452) (lf 3342663)) (node (lf 1288047087694561294) (lf 5436416009) (lf 1974509) (lf 3539325))) (node (node (node (lf 2885787659) (lf 16643981347) (lf 2885787659) (lf 2885787659)) (lf 3288719399) (lf 133605361377491) (lf 1693419987324829752)) (node (node (lf 1812127763) (lf 827470) (lf 1812127763) (lf 1812127763)) (lf 101717107957911) (lf 1117012018962530504) (lf 3195173)) (node (lf 17044376608779) (lf 139101174472861) (lf 16242229475) (lf 3391835)) (node (lf 53330676293661) (lf 50033081294923) (lf 7584194665) (lf 126453501706256))) (node (node (node (lf 1207006482650996746) (lf 102266795671606) (lf 1207006482650996746) (lf 1207006482650996746)) (lf 62126769446959) (lf 14564368595) (lf 139104664527069)) (node (node (lf 7748434236364146507923) (lf 126458467762266) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 35737953542169) (lf 999920078253867210) (lf 3244337)) (node (lf 120409073885339) (lf 106115489988768) (lf 128108608413863) (lf 3228009)) (node (lf 434217) (lf 14027432139) (lf 1990771) (lf 126454038577176)))) (node (node (node (node (lf 1543626759) (lf 138548935098396) (lf 1543626759) (lf 1543626759)) (lf 7046897705) (lf 53331750412361) (lf 68727329415221)) (node (node (lf 96216999387271) (lf 126456320278586) (lf 96216999387271) (lf 96216999387271)) (lf 63225878437907) (lf 122609976631495) (lf 3514795)) (node (node (lf 118207768879251) (lf 136355548954736) (lf 118207768879251) (lf 118207768879251)) (lf 103916399648923) (lf 68725718491165) (lf 3440961)) (node (lf 121506840682651) (lf 98531217785703672605851654) (lf 15906463915) (lf 3424633))) (node (node (node (lf 13745036271623) (lf 16912449566) (lf 13745036271623) (lf 13745036271623)) (lf 1941675) (lf 63227757764691) (lf 16712130743)) (node (node (lf 114910844690577) (lf 639043) (lf 114910844690577) (lf 114910844690577)) (lf 3825639445) (lf 66526963769429) (lf 3244315)) (node (lf 119307817394325) (lf 68723839311901) (lf 14967062742) (lf 3359055)) (node (lf 18144022470673) (lf 99135754527527676485877768) (lf 139104396091597) (lf 9663922192))) (node (node (node (lf 2885902347) (lf 105564793733166) (lf 2885902347) (lf 2885902347)) (lf 3154436111) (lf 981902380739747986) (lf 1121531563521933528)) (node (node (lf 5570256915) (lf 16643981390) (lf 5570256915) (lf 5570256915)) (lf 1107986675685277862) (lf 50033349713947) (lf 3326245)) (node (lf 32437539397643) (lf 11806208974138999439392) (lf 958565) (lf 3244381)) (node (lf 88521223381137) (lf 13758980235) (lf 7584161841) (lf 138548129792016))) (node (node (node (lf 112710479126669) (lf 117659958689846) (lf 112710479126669) (lf 112710479126669)) (lf 62126769446929) (lf 14832836821) (lf 139104597409980)) (node (node (lf 86321931657363) (lf 827488) (lf 86321931657363) (lf 86321931657363)) (lf 106115288719513) (lf 990912328639266970) (lf 3326259)) (node (lf 981870491076804746) (lf 614467) (lf 1044962122311188646) (lf 3244397)) (node (lf 30239724199943) (lf 15906513101) (lf 1666395641519685682) (lf 10469228572)))) (node (node (node (node (lf 4764917767) (lf 12482723870) (lf 4764917767) (lf 4764917767)) (lf 11745452171) (lf 62127843434513) (lf 112434676557187076642734132)) (node (node (lf 44533509398543) (lf 138550948364346) (lf 44533509398543) (lf 44533509398543)) (lf 102816619585683) (lf 9076798002144061571222) (lf 3260681)) (node (node (lf 118209782145171) (lf 138555109113976) (lf 118209782145171) (lf 118209782145171)) (lf 103366643826842) (lf 121510733455517) (lf 3547567)) (node (lf 8117414157133615939732) (lf 127008023044231) (lf 15839346858) (lf 3539321))) (node (node (node (lf 9740205152083657170950) (lf 12885426211) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 1548429) (lf 63228026183699) (lf 16577781975)) (node (node (lf 7674638256168252850316) (lf 15435874371) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1499191) (lf 103972048106303450790821912) (lf 3522845)) (node (lf 6789122479188201341064) (lf 12953559227) (lf 53332287299617) (lf 3342675)) (node (lf 35736342749209) (lf 14564335817) (lf 925799) (lf 102264245534736))) (node (node (node (lf 11476770955) (lf 119858445107246) (lf 11476770955) (lf 11476770955)) (lf 96768768688294) (lf 5973385299) (lf 1121531562716496056)) (node (node (lf 12013707411) (lf 14362124374) (lf 12013707411) (lf 12013707411)) (lf 1515577) (lf 1558295504352788506) (lf 3326247)) (node (lf 32437673615371) (lf 1441187618644951072) (lf 7047274535) (lf 3440993)) (node (lf 88521156264080) (lf 5436448843) (lf 132507057856689) (lf 100065759117336))) (node (node (node (lf 17043571204103) (lf 126456051843126) (lf 17043571204103) (lf 17043571204103)) (lf 16174686383) (lf 14832803989) (lf 1139544861982818492)) (node (node (lf 1237015) (lf 16643981408) (lf 1237015) (lf 1237015)) (lf 105565532897432) (lf 53332555817037) (lf 3506487)) (node (lf 1286173) (lf 11953940565911115726914) (lf 66528037642343) (lf 3309935)) (node (lf 127005875364007) (lf 8707854109071898132620) (lf 134706483716275) (lf 102265050841116))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24862df85c111a1 0x1b02491c3bf070d 0x249638986c18f62 0x12f43f749278356) (w 0x24ae492835c9253 0x245c47d84bd0fe1 0x24be0b181aa925b 0xd7c38ec6990e39)) (q (w 0x244449488f89263 0xd7c34b871a9253 0x52c18f49338d92 0x24de3cc8796926b) (w 0x24ee32589398e2e 0x58c449493d86be 0x25062a68572927f 0x1b9a4a1c4c7070d))) (q (q (w 0x1e643af46e78f62 0x151c4a3c797128b 0x151a4a5c64d1293 0x1b043ad494d838e) (w 0x1e4a4a8c1af129f 0x1ec43ad49538f62 0x1c0e3d8870292ab 0x255e41884290f6d)) (q (w 0xb624a9c9530df1 0xfbc491495985be 0x25764a3864c92b7 0x99a365c6990d95) (w 0x7f416d495f8456 0x52c19049618232 0x23c4281881092c7 0x259e195881092cb)))) (q (q (q (w 0x25a640d822b103d 0x128a4b5c0ff05b1 0x58c0d6496d8236 0x1f2a4b8c1c712df) (w 0x324b9c1c70386 0x1e843784975854a 0x7c414d86cd0de3 0x25e617482c492ef)) (q (w 0x167a4bdc32d06b1 0x16bc4bec26300ce 0x24d24bfc22104fe 0x4140d74935864e) (w 0x8dc33b49818382 0x1c0c38949838466 0xcb41ad830d130b 0x16ac2f24987838e))) (q (q (w 0x1d5c3c887249313 0x15d228cc51906fe 0x132432f498b83fe 0x263e3108606931b) (w 0x26461ae8925035d 0x264e357877d0e4d 0x26563d387a90eb9 0x1e924cbc63f0d05)) (q (w 0x1d8c3b049998d36 0x15144cdc71b0ec3 0x1a5634a86fc933b 0x253c2a246fd8592) (w 0x1e9c3d48714933f 0x324d1c35d1343 0x1d324d2c16902da 0x269e3ad874d8f62))))) (q (q (q (q (w 0x1c124d4c6970e11 0x26ae36187058f52 0x22424d4c9a90ea5 0x5ac00649ad934a) (w 0x26b64d689af82ce 0xd724d8c74d0f49 0x264c07949b3933a 0x1a4c395499386fe)) (q (w 0x26de36b837f136b 0xd3433d823d06dd 0x250e26189429373 0x126a4ddc1ff04bd) (w 0xd724dec44f0c76 0x2c0bc49bf9336 0x1ec437c417982f6 0x27064a982c882f7))) (q (q (w 0x1c4a4e1c9390c99 0x190c16c49c582f6 0x2726147830e938f 0x1d124e5c6970dfd) (w 0x273e36289cd8f32 0x1ec43a049d1891a 0x1b124e9c7930e83 0x272c16549d58d2a)) (q (w 0x1a6437449d78d92 0x276610f82628dd3 0x276e1a6827b06dd 0x229443b82e911cd) (w 0x277e0ff82dc93bb 0x22124f0c521070d 0x278e43d8877095e 0x1e9a4f2c7410eb5)))) (q (q (q (w 0xbf40a447a78f52 0x1a5e34b86c893cf 0x21ec45482e911fd 0x27a613d886c8d93) (w 0x20924f5c72106fd 0x16124f6c8310b82 0x228a4f7c5c30b8e 0x1b5a4f8c8af0b82)) (q (w 0x1cac349c1f10d26 0x1a0a36bc37f056e 0x18c13349f38c7a 0x27de310865a93eb) (w 0xcfc1b582310639 0x27ee1a1831e93f3 0x21844fec2290019 0x2806228849e93ff))) (q (q (w 0x167a501c22b04bd 0xa0c1b54a058456 0x282638286fa940f 0x1672505c6210c09) (w 0x1ec439b4a0d8a9a 0x283e3d4874e8e6f 0x2462508c54d0c15 0x136a509c9130b0e)) (q (w 0x188432b4a158876 0x161c4704a178c62 0x161c4334a1991c6 0xa241b74a1b90ca) (w 0x6ba50fc34d143b 0x206c42e8a2193a2 0x28960ff82669447 0x289e41785c51049)))))) (q (q (q (q (q (w 0x28a6196832b102d 0x28ae44b832b101d 0x215c516c5c91145 0x28c649981ae945f) (w 0x28ce513858713d9 0x27d611489f50641 0x28d646485c511c1 0x28de405815311d5)) (q (w 0x28e62618449093d 0x17ac2f383c10b21 0x20bc0a8880e9477 0xa7c16c4a3d912e) (w 0xf142f64a3f822a 0x1ac2cf4a41877e 0x2174257886a9487 0x240428488ea948b))) (q (q (w 0x9042cf4a479016 0x9b41af4a498466 0x1e1e3cc87869497 0x17e02f80650171) (w 0x1c4c3d8c7b10f05 0x293e4d0835a949b 0x1e14528c7a90df5 0x26664cc878294a7)) (q (w 0x295631f863b121d 0x2954470863911c9 0x295e3d3879494ab 0xc3a52cc21d04c5) (w 0x29761ad8a5b930a 0x1b3452fc7a10d09 0x192a530c1f1000a 0x18443264a638afa)))) (q (q (q (w 0x299625e864c8c23 0x1e12533c60f1069 0x1ec43c947858f52 0x1a6c3c185f494d3) (w 0x18fc473469b851e 0x18d447047839222 0x20da3c1c7830c66 0x1a140024a6794ce)) (q (w 0x183c2fb46858d0e 0xb244a9864e8d0f 0xb9c17487f294d7 0x29be4c2831094db) (w 0x29c642982e910ad 0x19aa34cc6990e15 0x18d446b470b8b4a 0xbb45324a739192))) (q (q (w 0x29d638187a494cb 0xc944494a77861e 0x168a53cc28f0526 0x29f60348a7b80d6) (w 0x10c253bca770cd1 0x29fe2f385eb0782 0x2a0603280670b45 0x1672541c2e906bd)) (q (w 0x8641334a858b56 0xcc1324a8783e6 0x2a2e50482c49513 0x2082546c5ab0ce9) (w 0xa4c2fc4a8f85d2 0x18cc318854e9523 0x18f4320854e9527 0x278628e89e0952b))))) (q (q (q (q (w 0x127254bc9c5058d 0x19e254cc943022e 0x5c42794a9b8c1a 0x8cc11c8262953b) (w 0x2a86149830e953f 0x1792551c5890bc9 0x11f433d4aa58b4a 0x1cee3d0873a954f)) (q (w 0x1e843994aa98e42 0x2aae30788d88e67 0x22ca556c57d0c9d 0x113c27c4aaf85da) (w 0x2ace19888009563 0xe1a4e0c9c10c95 0x16442f24ab588ee 0x2946528874e8b23))) (q (q (w 0x195a55bc471070d 0x12d43264ab98c5a 0x2af614783249577 0x1c8255fc58f0cad) (w 0x1c861bf800514be 0xdb252fc6710c5d 0xa841924ac18606 0x2b1619f83209587)) (q (w 0x19ea4dbc9b703e1 0x11e433a4ac7864e 0x2b2e1dd83a09593 0x14c24dfc9bf0a85) (w 0x151a297c52f070a 0x89419245318852 0x127a567c2a1159b 0x25b2568c44f0c76)))) (q (q (q (w 0x11f4301496d9286 0x2b5622584f315a7 0x127a4fbc63113ed 0x1ef256bc4a50776) (w 0x26da56cc8530106 0xbc4179846d07da 0x63c0c886690cd6 0x1c4c35c87a506b6)) (q (w 0x2b6e4a785428d73 0xfc42794add8356 0x41c0d54adf89f2 0x2b8e3d486c295c3) (w 0x70c18789ab0359 0x29441634ae5865a 0x294621d829309b6 0xf3e1e783d10e41))) (q (q (w 0x6e419b81530d71 0xf041dc857887a3 0x2b9e12086748d73 0x2ba616389d5035d) (w 0xd6a575c33706b5 0x161c2f649c39386 0x12344f2854695db 0x2bc60ec836c95df)) (q (w 0x24bc3a7cae30e9d 0x1962571c16309ba 0x15f42f64af38c66 0xbd41af864f04d2) (w 0x87e10f800c95eb 0x253c2a34af78402 0x107457dc1ad15f3 0x5440d54afd810a))))))) (q (q (q (q (q (q (w 0x41c25889d095ff 0x11141ed4b0195c2 0x140426e4b03870e 0x136c4d38542960b) (w 0x1a443888734934f 0x18ba39ac00507a6 0x17044334b078b66 0x2c2e2e288649613)) (q (w 0x272c3a34b0d90b6 0x2c3e19383209397 0x6ac588c9d5058d 0x1d144a285429627) (w 0x122c4e781ae8e8b 0x2d605a813e928b 0x6aa58acaf90355 0x2c5e08989d193a2))) (q (q (w 0x151a58cc22f1585 0x1d742a14b1b882e 0x2c7e11b85a2963b 0x1fea590c3a30941) (w 0x1cac1bf4b238692 0x150c4aa86f88e57 0x268433546f9858e 0x2c96208854492ab)) (q (w 0x1504593c9950cc9 0x1d1e3b187469653 0x2182595c3a30935 0x1c745754b2d948a) (w 0x7741b84b2f8eca 0x1c0638f87009663 0x2cce24d8031093d 0x150a59ac2df0c95)))) (q (q (q (w 0x16bc4334b2f965e 0x197a59bc85b0b82 0x2ccc5954b39894e 0x15144a781ac9657) (w 0x2cf60e3881a9677 0x215a59fc1130355 0x2d060d981c706de 0x2d0e3af89cd0915)) (q (w 0x2d162bd803105b9 0x2d1e43385c110b5 0xe82392c72506fd 0x15cc5a4c5750066) (w 0x2d362c985729697 0x19d25a7c5870cad 0x18343344b518c42 0x2d56306866496a7))) (q (q (w 0xdfa5abc16309b9 0x18bc30147298e52 0xdfc4da86de96b3 0x26d64a386488dbf) (w 0x1f725adc42b0bd5 0x129c25e849f022e 0x54c591885496bb 0x8c42f54b2382c6)) (q (w 0x2aa6554837e96bf 0x1eea5b0c4c11655 0x71c0e28857051a 0x1d4e3b1875296c7) (w 0x206a5b2c17309f1 0xd3442b4b67820e 0x2dae08982c696d3 0xf6a5b6c51d0ce9))))) (q (q (q (q (w 0x2dbe2ce859b00da 0x193c5b8c93906b5 0x2dd6193836a96e7 0x179a5bbc341063d) (w 0x15f43244b798afa 0x21ac5a58a4516f7 0x2dfe31c868296fb 0x2d042f584110a8d)) (q (w 0x1e5c3cc82310ebe 0x14d45228b7d1036 0x1b411983db16fe 0x21841c28623168e) (w 0x283431c86030c1a 0x2c3459b854d0b36 0x1e6653a86688f2f 0x215442b832d061a))) (q (q (w 0x1954118822506d6 0x2d1e147860d0432 0xcc00682a30409 0x2d1c2b98b818aea) (w 0x19ec4368b590a02 0x182c03682330c06 0xfc44308a0d0c72 0x1e5c1c383d510be)) (q (w 0x2c3459b854d0b36 0x2c362c385e48f2f 0xb5a5a3c0850359 0xf6a5c1c2d9005e) (w 0xbe432d4b8580d6 0x2e2606f80fc970f 0x297a558c5351561 0x18cc5a74a5f88fa)))) (q (q (q (w 0x86e0f4821a969f 0xf4a2c2c5530b09 0x155c30f43d386ee 0x18762ab861c8c3f) (w 0xa6a14ec1eb0539 0x7ac14c429b83d6 0x16a62aa85a88533 0x1102221c3790885)) (q (w 0x79c0fd444186f2 0xe5e1ba839683f7 0x27ba0f6c1ed0a95 0x45c51c454b8aa6) (w 0x25de0f5897693df 0xf3a39ac3770e69 0x1a3c00243cf86ee 0x1a4634880048d1f))) (q (q (w 0x12344c6890009 0x1a34002468b8d16 0x1a3636681f0800b 0x7c2366c6cf03e1) (w 0x1b4c0f846cf8da2 0x7c636a81f08da3 0xdfa369c72306fd 0x1cc41db437f8e4e)) (q (w 0x172e3bf85ca876f 0x1aa235dc7a90d75 0x1e041db46a98f02 0x1ace3b186b2876f) (w 0x1aaa35ec7630d79 0x1c7c35a46ab8e3e 0x1afe38f86be8d6b 0x1b6236ac7a10ecd)))))) (q (q (q (q (q (w 0x1e8c34446d98f42 0x1b363d186cc8d13 0x1dba369c7a30da5 0x1e44345471f8f22) (w 0x1b3e3c886ce8d17 0x1a7a391c7910e49 0x1df4002469f8efa 0x1b463be86d0800b)) (q (w 0x1d2a1bfc77d06fd 0x1d6434747258eb2 0x1c9e3ac87288d1f 0x1bda372c7110dc9) (w 0x1c4434846f78e22 0x15441bd81ec8d23 0x15460348a4283db 0x2c02388c1c515f9))) (q (q (w 0x12ac39347298382 0x80c15344ab8966 0x1d2e382830e8e63 0xd6a3acc2cf054d) (w 0xfec2f547638656 0x1dbe10382dc8ecf 0x1bd23bec74f0359 0x12ac0f8477f8d1e)) (q (w 0x1d2e3a586c28f03 0x1e4636289370c9d 0x2b4a3d0c153167d 0x11cc30547a388e2) (w 0x43434847a98c0a 0x137251cc1af0222 0x14240ac866b1362 0x188c5a749b18662)))) (q (q (q (w 0x2b4e1a5836e9487 0x115a57ec95506b9 0x9a41ae4b0181da 0xd7c49c864e9717) (w 0x1794134857d171b 0x10cc3034b8f8bd6 0x25625c9c28f1723 0x9a457e4959851e)) (q (w 0x161c2f285ed0b4a 0x2e561a1867a95fb 0x180a5bac2df16e9 0x1e9c3344b978c1a) (w 0x2e6e21f83ce9733 0x1b0a5cec4db09ba 0x1d3c26d4b999732 0x2e862d785ea973f))) (q (q (w 0x19a25d1c2931625 0x183c28483371346 0x2e96015800c9347 0x1a0a5d3c5ab16dd) (w 0x1c9c3bc4ba98c82 0x1db42c24bab8b52 0x17ca5d7c6cd175b 0x322b0c4890ac2)) (q (w 0x13bc27980e300d6 0x11145d8c49f1666 0x24dc3898af49767 0x325dac6c50d82) (w 0x2a6654c8bb78236 0x26da5dcc3e10e69 0x1e9c33345a78b4e 0x2ef619f836e9777))))) (q (q (q (q (w 0xb7c5754bbf8512 0x2f0e0a581aa9783 0x19d25e2c14b09e5 0x16bc2f34bc78c4e) (w 0x54c28484da9793 0x2f36147831e9797 0x6940d080dd01f5 0x2f3e01684a481f7)) (q (w 0x24dc324857d0bc9 0x18ac33a4bd18ea2 0x2f561f8859a97a7 0x26fa5ebc3510cf5) (w 0x100c2a04bd9839e 0x27343ae848917b7 0x12225eec751141e 0x1004204854113ca))) (q (q (w 0x2f5a5eecbdd09b2 0x17044338bdf8b56 0x2f8627d85030ff6 0x206a5f1c2170b09) (w 0xa2c3dd4be596c6 0x2f9e208841d0bd6 0x8e433d4be98a82 0x10ec5ee4beb8bce)) (q (w 0x149c294838697bb 0xd3c5f7c67b17db 0x6ec0e387fb10ae 0x2f9c2a24bf19036) (w 0x2fd62d58bf097e7 0x54c5918bef0ff5 0x2fe620581ac97ef 0x219c2d58bf709ba)))) (q (q (q (w 0x1d343b286cb0b82 0x2fd45f9881b0eb6 0x2f842e088670b56 0x21b4430885f10b6) (w 0x2b2623b8ac897c3 0xd6a5f9cb5f0b3d 0x18ac33b4bf583a6 0x71c42b834f17ef)) (q (w 0x2fee5e9852d1036 0x128c24d80e708b5 0xe041c18bfa97fb 0x2fee4368be10b56) (w 0x179c1b9857d1669 0xdce0e38b6310ae 0x2cd659e8a1d10ad 0x2e725ffc5a90cc9))) (q (q (w 0x16a25cec1ad002e 0x16242b94c018eee 0x30161cc863f1807 0x2a92603c63f0b21) (w 0x302632486650afa 0x206c5a38b2317ed 0x1794365842d0f76 0x15141c185890eca)) (q (w 0x16ac2698bfb17c2 0x171443285ef10da 0x17942c48be09647 0x21b42d58b230822) (w 0x21942e0886709a6 0xd2c3fd4b238b8a 0x71c0dd837310ae 0x16bc3d589371036)))))))) (q (q (q (q (q (q (q (w 0x15242fa43738c1e 0x19a41938b3497c3 0x24ba1b9c60f06e6 0x2c1259ac163173a) (w 0xf743934b9d97f2 0x15240f68b6f0ed2 0x52c18f828f0bea 0x206c59a8855173a)) (q (w 0x199433485a5064e 0x1b2c3a687b10f4e 0x15143b2875b0eba 0x20e442c886306e6) (w 0xdce30785c509a6 0x1fec5fcc345063d 0x52c0a98855051e 0x1ec40d68b350bea))) (q (q (w 0x1ebc3d286cb0e9a 0x1da40f6881b17fe 0x104c39187270eee 0x2164431853f080e) (w 0x103a29fc5c51072 0x10cc26b84a10712 0xa3c0d785f701fe 0x75c3dd831f010a)) (q (w 0x21540a581530ff6 0xc9c40d8b35173a 0x1d343d887a70cd2 0x1d6c3ae86cb0e6e) (w 0xdcc0d985450eca 0x218c591860f0a7e 0x129c2e088671072 0x291431f84b70976)))) (q (q (q (w 0x12f43ee85c510ca 0x474102437390d6 0x14fe146836e89af 0x215c3dd87fb069e) (w 0x6cc0e981d10392 0x85c3698bac966b 0x1364324864d0872 0x1e943d5874d126e)) (q (w 0x1c8c21c84d8973b 0x2ffc2d2877717a2 0x105c2098b9d0cca 0x183c2e284110802) (w 0x16141be8bfe973b 0xad434987730ef6 0x19a4324864d042e 0x1d743af87a7126e))) (q (q (w 0x183c5ce8bad8a82 0x20e442c88631646 0x17142e0886710d6 0x2f7c3fd437386e6) (w 0x13ec280850310da 0xdce2e0886706e6 0x3012591c3990ae5 0xee42f24b9d8a9a)) (q (w 0xf042f34bd1877a 0xfbc5af4bfb8bd6 0x15345afc59b16de 0x2cdc2e28865141a) (w 0x2c241b9886909a6 0x301614685ec86e7 0x302e31c854d16b1 0x180a606c54d0b35))))) (q (q (q (q (w 0x303e31d8625088e 0x15e2608c6391281 0x2d9c3ee4c138732 0xa2c2184b6795e2) (w 0xe1460ac5e50bce 0x19242be8bd30706 0x305e43586750c1a 0x122424680d30885)) (q (w 0x69e0d3881a81a7 0x16ac33d82331419 0x105c55480d29833 0x112c3cb4c1b8806) (w 0xe740064c1d870e 0x16245ac894108aa 0x1b41ea8c1d0706 0x306459b8a0d181a))) (q (q (w 0x1b627d86390a9a 0x2f9c2a381cf16d1 0x218c39187570a36 0x179a5b4c86d10b2) (w 0xd41db857d0472 0xe2c24680ff0282 0x151c0d98b350fba 0x2fc42a34035882e)) (q (w 0x1d8401a8b6907c6 0x1e4c3cd879d0e82 0x305c23c84810706 0x16ac33d867517a6) (w 0x291442e84fb10da 0x19245f1864c806b 0xd7c1608298876f 0x9a41468857065a)))) (q (q (q (w 0x1ec41ae85f50562 0x215c3cf87930e3a 0x1bd4146864903da 0x15f4134843d0ed2) (w 0x122424687270f76 0x107429e85e50bd6 0x218c2088403082e 0xb06307850f10b2)) (q (w 0x167c1188b411035 0x12340d3840e8a7b 0xc240d8881a834f 0x10342438b3d0676) (w 0xac429e83cd034e 0x151c2d48667064e 0x1e9c3b085f50be6 0x1e7436587370f62))) (q (q (w 0x7b43cf87930f2a 0x1c343bb8769076e 0x1b4c39187270eda 0x183c2e6885910c6) (w 0x2df41478be08613 0x2d9c538864105b2 0xb7c07f885d064e 0x21ac3078a450c9a)) (q (w 0x1bd614488568677 0x179c134833b06ba 0x1ec449b86490afa 0x1d943ad875f0e3a) (w 0x21ac3078a450a8e 0x167c119853c8677 0x10c407c80b48a7b 0x4942f285e70fba)))))) (q (q (q (q (q (w 0x1924326857d05be 0x69c1c38739126e 0x6cc29e83cd07aa 0xe2c24680ff0676) (w 0x21741608309074a 0x21a4307850f148a 0xd428987fb10d6 0x1714432885f00da)) (q (w 0xeda05ac5af06e6 0x151a092c6d30eda 0x17942f3841117ca 0x1d7c3c986490afa) (w 0x16bc05a89cd0e82 0x1b443480350c1e 0x17144328a4510d6 0x2f4a01ac37310be))) (q (q (w 0x142c43685ab1832 0x1714432803508ba 0x1d5c28d403589f6 0xd4584406d8e46) (w 0x17cc06c8440806b 0x2e743cb40b58bea 0xf542cd41a7889e 0x14d434142c18b5a)) (q (w 0x1714432863f0613 0x11e45d9433b90be 0x14d42d58a8d17a6 0xd41b9833a8a37) (w 0x1c361468370806b 0x2ec239cc57d1311 0x1d5e29a844f0c76 0x1ddc3ca87a717fd)))) (q (q (q (w 0x1e6e3078723024a 0x2ffc1db871f0eed 0x1d0c3a087a70f26 0x104c3cd84370912) (w 0x183c2e28403082e 0x1c7e2e2860f175a 0x305c3ce876117d1 0x218c38f886d0b56)) (q (w 0x219c435883910b2 0xd42e0885d0bde 0x2fec11c8bf68eef 0x21b42d5851d13c2) (w 0x20e442c88630e3e 0x21741b9885f10d6 0x17bc01a85c110ce 0x274c60d471f8eee))) (q (q (w 0x104c20b85c5024a 0x85c34987728eef 0x192432683b7056a 0x1d043d387930cd2) (w 0x302c21984890e86 0x100c2e2877708ba 0x16bc6064777882e 0xdcc42f868309d2)) (q (w 0x180c2e288650c72 0x216443187770c1a 0x18e442e886b1072 0x219c60c886d0a9a) (w 0x1c7c43480350b82 0x1dde1b985c510ca 0xad410b83a5175d 0x19a4324864d16fa))))) (q (q (q (q (w 0x2194435883910c6 0x30341ea8c1c8f37 0x18e44a08b370b12 0x1e6c2198b9694e3) (w 0x1d043d389370912 0x15043ad875d0ebe 0x217460c877710da 0x29c41c4854d0c72)) (q (w 0x1c7c43485c510ca 0x217c01a85c110ce 0x2cdc606477786e6 0x16ac5e8479b89ca) (w 0x1e6c6058797166b 0x153453887770f46 0x219c2e288650c72 0x217c38f88690b82))) (q (q (w 0x5b4299471f86e6 0xcec38f47779562 0x26542a1433b86e6 0x150a3cdc6690e3f) (w 0x29da538c35b1336 0x1fec42a83310526 0x13e40a5816d02e6 0x3408e83d910a6)) (q (w 0x129c5ae849f1666 0x183c25e87dd0a6a 0x2ffc4cc80b494ef 0x1da43bc873b03da) (w 0x15e259bc72713d6 0x16244b684a309ae 0xf741c384d78732 0x218c53b8445166e)))) (q (q (q (w 0x12bc25d84a710b2 0x1f7442f8535096e 0x156430785cd097a 0x2ffa53bc8690c7e) (w 0x2d23bcc7270ef2 0x29dc5854aa99552 0xe041c1877694ef 0x34227879707b2)) (q (w 0x18ec3ab8b5d1666 0xd43308a77089e 0x217c5228535094e 0xd6435833b06e6) (w 0x146c4f0852109ad 0x19ea26bc5350c7e 0x2a6424e451b8466 0x14d428d89e117a2))) (q (q (w 0x11142728bd28a37 0x16741ea83d90a36 0x16ac26b854f0b36 0x12f43ee8a45094e) (w 0xdcc42f886b0676 0x278226bc03510da 0x18ec3ab849b166a 0xd443684d7089e)) (q (w 0x217c5228535094e 0xd6584833b06e6 0x15d219dc6dd03f5 0xc821b9c57b077a) (w 0x2d0c2a144d78686 0x146e1958bd889cb 0x153460683f116dd 0x18fc1cf84a28eaf))))))) (q (q (q (q (q (q (w 0x21ae15583248eef 0x6aa522cbd10935 0xf144c44a77933e 0x16ac5228a99877e) (w 0x2cd60b58320948b 0x3ac22c4b37845e 0x52c4e44b3d89ea 0x115a5a0c4f30c0e)) (q (w 0xf425a1c3db0016 0x89419043d18a12 0x2ff25b3c33f16bb 0x2da61c1863f0732) (w 0x2df63d389371811 0x2e5e31e82a105ad 0x21945d6c5891311 0x36c07e4bb18b8a))) (q (q (w 0x219a06dc1470292 0x21825d8c5c11762 0x147c1c34035806a 0x18345794bb38a46) (w 0x1e9c1ad866905be 0x15143b2875d0e3a 0x86a57ecafd0822 0x2bf2370c6cf0dc2)) (q (w 0x16344c44afd8b0e 0x2f66208841b10ce 0x19aa5f0c2f906d5 0xcc45f1c545132a) (w 0xcc1024be58a26 0xb725f3c5750ae6 0x129c32d4be9855a 0x2fde16f835e97e3)))) (q (q (q (w 0x123a5fec6330d05 0xe1a604c43d021a 0x13041c34c178b1a 0x162c5914c19898a) (w 0x2ff401a4b238c66 0x30762d78c149837 0x161c55c8383070a 0xa4c42a4c1f8c66)) (q (w 0x308617c885316ce 0x307e01a8c1f1611 0x308e2b983bb1695 0x196442b871d17ed) (w 0x151c23c828d0eca 0x10441df895b0862 0x179c2f2826916c6 0x218401a83d50b2a))) (q (q (w 0x132c1c34bf7894e 0x41c3ee8c25899a 0x17945b185ad1446 0x1044201840715da) (w 0x288e2c384a710ba 0x52c0e081071629 0x11bc26584f70fba 0x18b45794b63894e)) (q (w 0x44c3ee885305f6 0x16bc29e4c27820e 0x14f627b814b162a 0x183442b8c210cb1) (w 0x1d7c2f985f9129a 0x122c3a189cd0f0a 0x309c29e843309d6 0x14d442e863316c6))))) (q (q (q (q (w 0x288c2c384a710d2 0x161c611854917ee 0x14d401a863310c2 0x217c60d8c1f1612) (w 0x2f1459f453d9036 0xbf41b84a238866 0x14f629e8b0a96c7 0x18cc5a7847d1571)) (q (w 0xfd44914bc58b0e 0x16bc2f2492388ee 0xd42c38bc51246 0xe0c2c68ab897ef) (w 0x2fde5fb8b0a9837 0x2c2260fc5ad0bc9 0x2faa29ec53d17ee 0x13ba5f5c5ab0b0e))) (q (q (w 0x292433d4b3d967a 0x2c22610c5b317ef 0x197a613c03517d6 0x309c5854c2985fa) (w 0xd7c37a4c278a7a 0x1bd616f8bfb04d2 0x195c32f866f1612 0xd44f0858b0c66)) (q (w 0x2ec64918bb08cdf 0x1c745d8866f1615 0x1fec0dd85450eca 0x13ec4f0852517b2) (w 0x217c01a853d184e 0xd6a29ec81b10c2 0x5a4279466f865a 0x2ec6196835c8ff7)))) (q (q (q (w 0x2f662d983470cf5 0xc7419080e90555 0x7040838aee984f 0x30b62be85729857) (w 0x18cc2c38c1b1839 0x17142e0886510ce 0x18cc2c38ab8983b 0x30744328867070a)) (q (w 0x307601a85c50b82 0xb6c239856f0941 0xbec08e865f0cb6 0x30c61a28b5c985f) (w 0x1bd25ebc5b317ad 0x215c0ea85451336 0x305421682890f76 0x13ec32f841107ea))) (q (q (w 0x2fac2c385e70bca 0xd431988610b56 0x1bd65858c1d1612 0x286e2e285c11435) (w 0x1c82584c0851035 0x29c01b83a9009a 0x10fc58480a9081e 0x218c58284d90872)) (q (w 0x30641ee883910b2 0x217426487dd03a2 0x1aac01a886917ba 0x1d6c3a687370eca) (w 0x129c29e85010a82 0x10e45cd404d8dea 0x256e4ad859a8753 0x17e430a80d5079d)))))) (q (q (q (q (q (w 0x256a1e7c3a90be6 0xea426d83cf0a92 0x102c05480370076 0x1aac3a687b1009a) (w 0x1eec3b2875b03a2 0x104421582690a82 0x218c2d685e50bce 0x170443385871072)) (q (w 0x13243ee84c11832 0x14042538bdd10ba 0x1bd401a88690a7a 0xee60f8c18806f) (w 0x2faa026ca1b0069 0x170443389891246 0x21b402686f5006a 0xde5858861006e))) (q (q (w 0xeec61184910f2d 0x19a21d4c9410a9a 0x89418e43cf949e 0x215429ec2a10923) (w 0x74c1e78327065a 0xbe417d88570fba 0x89c2d146f585be 0x182c22a84e9001a)) (q (w 0x18c432f8683059a 0x1f7622a860a8f2f 0x6aa41cc32d15f9 0xbec32d4855820a) (w 0x18c41d48b0a90c7 0xea60268035006e 0x150433284111549 0x256e280875b0f4a)))) (q (q (q (w 0x197c5f3860d0de9 0x2194433854d169e 0x140402685c50b82 0x218401a80370c62) (w 0x1e5a026c86d0752 0x2d2c2ba8be7073a 0x219c4a0854d034e 0x17142e08a1b10ca)) (q (w 0x1d405c41a78c62 0x1340d3885e8deb 0x1361d48035006e 0x2d4433b83490a59) (w 0x286c32b41a78c42 0xdc31883a90c42 0x19da01ac035009a 0x2c0430240378b72))) (q (q (w 0xcfc1b5404d8c06 0x1e5e2a68b228753 0xe5a432c5ad070d 0x1a4439a872f06fa) (w 0x136c00f8059019e 0xdf6245848909b2 0x1bb2397c20b136d 0xf4a376c2790d9a)) (q (w 0x19da1e9c9eb0e66 0xa2c2f547338b66 0x2f9a4a0c5af10cf 0xe1a50dc65f05f6) (w 0x28e2527c9e1178e 0x13d2552c1ad029e 0x7c1cb4b019766 0x1992584c48b0912))))) (q (q (q (q (w 0x2c2e30786490b9e 0x256a1bec43b06f9 0x2df43af495b96f6 0x2df62a18b238eba) (w 0x16ac54c8ac9099d 0x256e3c9895a9737 0x256c3a087b10ac1 0x2c2a2b0c43b0c1e)) (q (w 0x1d743af87a7126e 0x175c1af4b0b8a82 0x183c33445d78c9e 0x2fae4a38542978f) (w 0x14b260ac6d30e59 0x9cc3494c1d8706 0x199452b8648983f 0x183c58585d10baa))) (q (q (w 0x2c2e2f882c694af 0x2622611c113035d 0xabc4bb4c338822 0x1c9c3c6861c855f) (w 0x30de1f88ab4986b 0x30e615d84671869 0x180a61dc1731631 0x30e43324c3d8c46)) (q (w 0x2b241c34c398cd6 0x1d9254cc5ab1532 0xe1426749319262 0x44c4974ac98702) (w 0x31061528324987f 0xdf255bc3f1156d 0x150c3ad87410e9a 0x15342c38a1a9887)))) (q (q (q (w 0x12bc2a34a1b8d02 0x1fee22a87fa988b 0x151a623c46f08b5 0x1d1c3c449b5936a) (w 0x312e30685f69893 0x31361c285b717a5 0x1222627c43b0915 0x183c4e14c518876)) (q (w 0xd601a885a98a7 0x315633a89230cad 0x179262bc10515d1 0x179262cc38707f6) (w 0x316e2db86750ca6 0x196462ec4790c59 0x318631b868298bf 0x1992631c5130f35))) (q (q (w 0x56426d4c658e3e 0x31a631b865e98cf 0x325a6c54d1699 0x151a073c02f01ce) (w 0x8a419049319262 0xf9c23486d698d7 0x1b5e0c8818f041e 0x2cba636c1c71039)) (q (w 0x144c4df4b2f8a26 0xbd44424c6f866e 0x31ce115832498e3 0x2ec263ac0690019) (w 0x168a63bc501133a 0xcc43354c798a9a 0x31f610c826298f7 0x31fe34286ad01e5))))))))) (q (q (q (q (q (q (q (q (w 0x16062c085830b4d 0x27622c1c9551761 0xbd45384955812a 0x17244294a71897a) (w 0x320e2e488749903 0x1a42642c2850f79 0xd6a643c15b02be 0x1a32644c2f1066a)) (q (w 0x29bc5d84c8b84d6 0x5843474c8d865a 0x140c28d415d82ba 0xca4177835a8a37) (w 0x323e13581f085df 0x324643f85c510e9 0x178613185e10b39 0xc8428089ad0ff9))) (q (q (w 0x21bc5918327066e 0x1c745d8860f06ba 0x151c4c48765110e 0x7542f08875083a) (w 0xa1414187bd10e2 0x178643d826304d2 0x2c2428385051829 0x10ec3a6874106fa)) (q (w 0x1416280887a86fb 0x17044408989110e 0x21ea283c3c5077e 0x220c253850717ba) (w 0xeec2e2887f1822 0x10743de4507878a 0x290459182850a82 0x21ec2e48853094e)))) (q (q (q (w 0x22044c488870c1e 0x304444183bf0b82 0xf141dd85c510fe 0x30560b783209613) (w 0xc9c19b886f0ffa 0x21c40e98afd1072 0x141c141825b10f2 0x15e43ef88771482)) (q (w 0x22143198c25098a 0xeec1c0887b1612 0x172442985c510fe 0x17044408989110e) (w 0x2542283c3c5077e 0x20742a38107010a 0x21c43de81d3083a 0x21dc5208283050a))) (q (q (w 0x309426287df10f6 0x17044408381094e 0x4924a8c5c910a6 0x142c0ea841d1292) (w 0x21ec2e085c50a1e 0xa0c14288710f7a 0xe94253887d10e6 0x183c28385c910a6)) (q (w 0x26244438951110a 0x220c1df85c11102 0xeec2e2887f1822 0x170444085ed078a) (w 0x812092c3bf078a 0x21d2283c02b04ba 0x14045be4125824a 0x9042f549498c1e))))) (q (q (q (q (w 0x1ef4438828d06de 0x25460d981c5038e 0x30b2584c949103a 0x2df62f986490a92) (w 0x129c4428b0910f5 0x21dc2c3803a9613 0x129c2e28bdd10fe 0x2c2443d850110ea)) (q (w 0x11bc27b403b9106 0x1c441c3814b08ee 0x15cc3de85ad0b2a 0x2bb42c382850bca) (w 0x21ec3408125094e 0x214c2e2887f103a 0x1c42584c8750b92 0x16543de84f70296))) (q (q (w 0x17b42f28573050a 0x21fc40e887b0d02 0x21d42e488530b8a 0x21bc2cb8abc985b) (w 0x57c27b85eb0bea 0x28e40a5828503da 0x1cac0d687bd0daa 0x105c203841d13d6)) (q (w 0x1d842a185470a1e 0x1e4c3ce86cb0f62 0x30b42be86490f3e 0x183c22e847708de) (w 0x214c5848885099e 0x20742e285c912a2 0x14d443a887b10ee 0x20ec439803b10f2)))) (q (q (q (w 0x220c09284a710fa 0x14d45848b9a8077 0x214c3888c8492a3 0x21d440e85c902a6) (w 0x3134294887b0ffa 0x2a3255eca99094e 0x161c329854f17aa 0x254443c8abd0ca7)) (q (w 0x26242d58a990bd6 0x2a6201dc03b110e 0x194e4c485ab0ca6 0x19462f286510d05) (w 0x21dc2808bdd10e9 0x19442d68c1910f6 0x220c2538653110e 0x2f741be46518076))) (q (q (w 0x183c4ad85010ac2 0x1ef4602887086fb 0x250c3ef81d103a6 0x15f41d6837d10ee) (w 0x15043d589370c92 0x14044a48b230cca 0x129c43e883b10e6 0x16ac443887b0c1e)) (q (w 0xdf644185a50b5a 0xcb43de828d10e1 0xac43bc8299084e 0x17cc2fa843f0872) (w 0x1dd436a86f103da 0x21ec2a083e517fe 0x1d8428286650cd2 0x1e543ce87b10f4e)))))) (q (q (q (q (q (w 0x21cc30786490f26 0x220c2e684a710fa 0x15642f585e50afa 0x1944442837d0b22) (w 0x301c341443f824a 0xdf421f88871736 0xec0928651110a 0x13cc0a5831086fb)) (q (w 0x21bc23b846f065a 0xb0410c822b070e 0x21c434185650b3a 0x21fc09285eb0506) (w 0x10fe2e488530b8a 0x165c341856d04bd 0xe1c27d846f09de 0x16942d685df0cca))) (q (q (w 0x1e5434c87a7087e 0x129c30786490f3e 0x214c2e2887f024a 0x313221fc57d0b92) (w 0x1782282ca9913c2 0x165c2bb85070402 0x11dc23784ef0b2a 0x17b42f285ad070e)) (q (w 0x172443f8853087e 0xec44184a70b8a 0x21e43228505110e 0x2ff4442812506fa) (w 0xec43a85c510fe 0x11e423786028077 0x1534160838706fb 0x96c640443f8c72)))) (q (q (q (w 0x16b42f58a0d10ea 0x15342bd837d070e 0x49401d8c910c72 0x22042e088748077) (w 0x99201dc03b0a0b 0x1c4440e4507812e 0x129c27a85618296 0x17860b187108bbf)) (q (w 0x177c328c879103a 0x10ac3de8923094e 0x21bc2e0888110f6 0xec1fb83ef140a) (w 0x179a2efc5c910a6 0x194212dc57904b6 0x96c2c384cf0a6a 0x21bc2ef86810b3e))) (q (q (w 0xfbc3de887b140a 0x129c1c2842b07ee 0x171443f803b024a 0x172442985c11102) (w 0x1724110885284b7 0x1ff40b484f68bbf 0x2ca4280851310f2 0x25c441800d0c1e)) (q (w 0x98c2d2854d012a 0x10442ef859f0b46 0x214c14285c510fe 0x177e2e088810b92) (w 0x2214328c5871791 0x10c444382850bbe 0x248c2538a8d10f6 0x22042e2887f0076))))) (q (q (q (q (w 0x11e42e488530b82 0x49412d838708de 0x194e1968bc68bbf 0x2f923bac2850861) (w 0x5c43fe886f0376 0x804006881d02d2 0x179c2d285950aee 0x1ff22bbc28507b2)) (q (w 0x340d681690376 0x1e404b86cb103a 0x15b432482650f3e 0x221430785770afa) (w 0xa141ec868317fa 0x171443f84f30296 0x172442985c11102 0x1de63078b7a8aef))) (q (q (w 0x132c2cb88850bce 0x2b8403c87df04c6 0x2bba3d5c4a7035a 0x2df24a4c40d0352) (w 0x1f7c26588850c1e 0x6bc2078107090e 0x1ec449b87ab1292 0x1d6c3af86cb0e6e)) (q (w 0xa141e685470eca 0x21dc34085c910a6 0x10c42bb881d0a6a 0x11e4546888710f6) (w 0x171443f843f1106 0x11bc2ef85c11102 0x248c092825b070e 0x121e253803b0822)))) (q (q (q (w 0x21c43d5c34b033d 0x6cc0dd81c70ffa 0x15dc276881d090e 0x1044253887b0862) (w 0x220c2ef846f08f6 0x221c2e2887f087e 0x11e42e08881151a 0x248c092825b070e)) (q (w 0x1dd4131443f8076 0x10fc1ed822d00ce 0x2204429825b0bbe 0xec09285c10b92) (w 0x96e11583208077 0xdf221fc54f0b45 0xec43a437d8a9a 0x121e13f82628077))) (q (q (w 0x15021bec63906f9 0x27944a645778a02 0x1dd60838a208bbf 0x2ec4193867b110d) (w 0x151c3b2871d06ba 0x1ef4438886f03aa 0x10ac1348283140a 0x179c208892307de)) (q (w 0x214c25385ad161a 0x21fc2c3887b0b92 0x21d42e088810b8a 0x1044615881c9293) (w 0x1074615495190f6 0x17b414287bd103a 0x30643ef887712a2 0x161c43d8949184a))))))) (q (q (q (q (q (q (w 0x21fc01d8389094e 0x214c2e088810b8a 0xc824a4c8750b92 0xc9c437822b0ac2) (w 0x1d9438e835d1762 0x1ef420e81d50a8e 0x9a4141828510e2 0x262444385ed0ac3)) (q (w 0x214c2e08881094e 0x2a224a8c8750b92 0x1f7c4a183a1005a 0x220c307864d05ea) (w 0x21fc01d84a706fa 0xe1c4a488850b8a 0x17244298285024a 0x251c43a85c11102))) (q (q (w 0x2a3444384a7129a 0x22041c3847708f2 0x10c420888750b82 0x6cc1b7495b824a) (w 0x1d843338547064e 0x1e563ca879d0f4e 0xc9c2a389950ccd 0xb7c1b8836b0366)) (q (w 0x179c2d287950c9a 0x220c307895b10e2 0x171443f84a706fa 0x2a344438949110a) (w 0x10441c3847708f2 0x4944a88431050a 0x170444085c910a6 0x314a3cac81d10ea)))) (q (q (q (w 0x124c3414951865a 0x9940168acb0927 0x1e542b0856b0ade 0x11dc23c8a8d110e) (w 0xec09284a7070e 0x170444085c510fe 0x49643a85c910a6 0x49456484950925)) (q (w 0xee43d89490076 0x168c2ce83f307b5 0x124e1438ad2824b 0x12560d080dd0349) (w 0x158611c823d0cf5 0x2c7a2b5c41b10e9 0x1f723cacc0d0a9a 0xc72429c00d12ea))) (q (q (w 0x17aa4a4c32101d2 0x1d6c2a1495b8472 0x2a260a981ac9443 0x2af62fd84730c55) (w 0x13ca564c1cd0fed 0xa4c2fa4b0993c2 0x126c07384a29647 0x15f40f98a6a9653)) (q (w 0x28ea5bdc5730af6 0x29a42f94b7d84fe 0x2e6e1f7843094d3 0x2f761c3847709e5) (w 0x128a537ca6f06b9 0x3940064bff988e 0x30b6153860a980f 0x129424f83bb0745))))) (q (q (q (q (w 0x182a640c451188f 0x113c6164c85889e 0x3256114886a9927 0xb6a5eecadf17b9) (w 0x8142bd4c9783fe 0xcac0e5835c9933 0x2a2e545830e9937 0xa3c14983251119)) (q (w 0x327e2928804993b 0xe1a650c525100d 0xfec2964ca38732 0x17da652c6790cee) (w 0xa4c1624ca78526 0xf141de84a29953 0x1c4c0bd82c49957 0x1a2c351806e995b))) (q (q (w 0x19c6338862c995f 0x32c6015802d0af5 0x129424f839917b9 0x32ce1368bb097bb) (w 0x2d9422c847109e9 0x2196520886488b3 0x1a0a65ac56f040d 0xd1c33b4cb789d2)) (q (w 0x180c07682a70b66 0x32e631886210c0a 0x32ee2ce83f30b45 0x21e04380910f6d) (w 0x21c41280830f89 0x32f6089848a810f 0x22a441081c50f81 0x20940a88804997f)))) (q (q (q (w 0x5444084cc1911a 0x2332661c8991062 0x150a662c8fb0b82 0x17044404cc78a26) (w 0x332e2d7859c9993 0x168c5c2cb850641 0xe1c225859d0482 0x3b415382251976)) (q (w 0x333631886030c0a 0x132667c11315d1 0x2e12026c603196e 0x33341c1804d089e) (w 0x32ec2d1859d0482 0x180c07682a7044a 0x262026c6310c0a 0x18c5d24b8580c6))) (q (q (w 0x25245d2c26304be 0x333610e8cb78642 0x19ec33b847d0c55 0x334e11e859c99a3) (w 0xb7266ac27f1749 0x18ba66bc1fd0232 0x193266cc6050f52 0xdcc1d04beb97d6)) (q (w 0x33762a6857499b7 0x18aa66fc347184d 0x8841334aa7954e 0x338e2dc8b7c99c3) (w 0x339611085b30b39 0x339e10e8a9f0641 0x234a314caa70c51 0x205a553c41d0852)))))) (q (q (q (q (q (w 0x1faa674c5010a06 0x1ffa675c8f3097a 0x179a676c8930a06 0x18ec3414cef8b56) (w 0x33ce20e854699e3 0x23d267ac501134d 0x33de67488090a26 0x1f4a555caab11a9)) (q (w 0x19da67cc7d70c1e 0x1d146274cfb8c42 0x1c2e3d3870a8e8b 0x2e4267ec22b0249) (w 0x33dc5234b918c1a 0x32c41008264948f 0x25c04a800c99ff 0x340e0ea882a9a03))) (q (q (w 0x301c014802f04c9 0x1a0416d82d71a0b 0xfd44f0852c9a0f 0x260c684c47d17da) (w 0x342e11982370cf6 0x3332686c5af0b3d 0x206a687c241047a 0x80c0fe882f0b8e)) (q (w 0x344e1108cca9a23 0x163a68ac2a30a9e 0x345e32c865b078a 0x11e41c1858f0cbd) (w 0x13d268bcd170c5a 0x10c268cc3d902da 0x8f412f4d1b870a 0x106c2a24d1d846e)))) (q (q (q (w 0x348602181409a3f 0xdaa60ac3491829 0x342433d4d238686 0x161c2f34d098cee) (w 0x349e2e4881a9a4b 0x16e45fd882504fe 0x2e6c1fa8c209a53 0x2922610cd290862)) (q (w 0x1d34695c4dd079a 0x140c0ac85450eb6 0x1ac0ba4d2d839e 0x14d44f784ef1612) (w 0x12f441387db0c7e 0x28ec2be89b5095e 0x11cc30688350bce 0x20a4527851d0cea))) (q (q (w 0x20ac1c381cf1a5a 0x1fdc4108c210856 0xd4411c834d103e 0x10446948d09068e) (w 0xc9c01b451d8b72 0x308621683869613 0x1eda694c3c50b25 0x17244124d039a06)) (q (w 0xf141dd8c109a5b 0x9040d187f69a5f 0x20dc2d289b10486 0x2f7629a8bdc9363) (w 0x349e41282211a4d 0x115a4b4c5c912d1 0x3222bc3a10012 0x115a698c39f08a6))))) (q (q (q (q (w 0x3222bc38707aa 0x2d0e5a1845507b2 0x2d64699c5ab13d9 0xe0c1cc839d1686) (w 0x349c65d859d0c72 0x2f741d04d358a9a 0x34de00480e901ca 0xe7c5a58ccb0b25)) (q (w 0xf642258d37001a 0x32ec69a83870f52 0x34de31c854d1a4e 0x207c68782a117cd) (w 0x167466585931362 0x32ec1c387a90f46 0x180c24086390a9a 0x1ac1d08447181e))) (q (q (w 0x34dc41483db000e 0x349c65d8d35070e 0x26c62a68639079a 0x168c606c2371819) (w 0x26c62a689b11a4f 0xe041ce8b431a4d 0x2d0e4d886230a9a 0xe1c22b8c0d1975)) (q (w 0x188c2a68d311686 0x18e45c044579362 0xfcc58689ec9687 0xe1c65d8c0d07de) (w 0xfce2a689b10c46 0x15345a18d1313d9 0x115c30583f30b16 0xfce4d8854d0c72)))) (q (q (q (w 0x341ce8a331695 0x180c3028d3101da 0x26c42a6863907e6 0x89c66589ec873b) (w 0xe1a1cec54d073a 0x206a1f9c5ad0b12 0x34b440d44578b86 0x1cc6398800c9363)) (q (w 0x170c4184b4381da 0x1ea431785871703 0x206c1138b430c0a 0x15ec33082250442) (w 0xe74608854d0c72 0x241518c989687 0x1cc631c857b0e62 0x2e04606c51d0bd5))) (q (q (w 0x1cc43058b43106e 0x8c411082251036 0x153431c8227046e 0x34cc2ce4227873a) (w 0xa9a398c54d044e 0x115e22b81ff1a1e 0x164c1c1862f0c0a 0xe7460886390af6)) (q (w 0x89c2ce87311062 0x115c3d447318a9a 0x20c4398858b070e 0x18e41ce857b1822) (w 0x15341138cbb0b3a 0x115e2a682271996 0x1cc62a682271995 0x18e41c186231699)))))))) (q (q (q (q (q (q (q (w 0x2d642c583869037 0x3b430185b31036 0x16741ce8c110c72 0x115c2a682271976) (w 0x162c58344578e62 0x115c30287a9070e 0x3044113859d1976 0x89e31c854d073a)) (q (w 0x129c257865f1069 0x115e17c83a8873b 0x19fe5f683510cfd 0x1cc625784b50fd9) (w 0x1cc43f984b111fd 0x237425e87e88e63 0x180407682ac8f53 0x1cc43d488e69037))) (q (q (w 0x1f9c25888c88f53 0x26664cc8666960f 0x2cae24d83bd1655 0xab2032c06504bd) (w 0x2d0e16d82d701ca 0x9924bec22d12f9 0x89c419406580ca 0x196423c8864969b)) (q (w 0x18c430548658cbe 0x321631d8c849703 0x340a42ac1b510a9 0x71443d497392e6) (w 0x73c4d94d03903a 0xe1426849b38656 0x19c623e86709a4f 0x32fa4dec5351379)))) (q (q (q (w 0x18c4505497392e6 0x2db63128b6c9417 0x34325c3c637170d 0x18ec6494cbf8442) (w 0x30d62ab8c349927 0xf4a615c4b11855 0x286c5fe43d386ee 0x1dbe321876e9437)) (q (w 0x30ba637c1cf18dd 0x15542d34c2f8982 0x16062a985808b4f 0x30ba64ac00b1929) (w 0x74c5384c2f8c86 0x1a2c353809294e3 0x34c62fe862a8d4f 0x34d648081bb102d))) (q (q (w 0x2fa25e7c029179d 0x240ba4d3783fa 0xcdc1e74175800e 0x34ee27d84f29a73) (w 0x304431c854d1691 0xcc2b782089693 0x236420e87d69a7b 0x1ed420e88049a7f)) (q (w 0x350e20e88249a83 0x351603c81f304c9 0x10c26a3c3ef07b5 0xe8c25144319a4e) (w 0x35262a3882a9a4f 0x90411989bb16f9 0xb5431e82ac9a97 0xa8c10f4d4d85b6))))) (q (q (q (q (w 0x353e0348ba4843f 0x164e2ba83730b25 0x26da6a8c22104bd 0x107c46640f181e2) (w 0x190464b441f8f96 0x336e66d857a992f 0x23f44758c4f11b9 0x239430788e89aa7)) (q (w 0x30362dc8c0c9aab 0x2df2023c3c9008d 0xa2422b4d578b5e 0x271e08e89c688af) (w 0xda6acc5b90cf5 0xea26adc5b90c52 0x11cc3164d5d84f6 0x246430789149abf))) (q (q (w 0x358e04288749ac3 0x2212368c6d10e1d 0x1ac0bb470f8c1e 0x192a6b2c9490642) (w 0x113c301457f8afe 0x113c5994d678c76 0x153c2ce4d698c76 0x35b631e86069ad7)) (q (w 0x325b2c3d916c9 0x196a6b7ca3f12c2 0xd1459b4d7196a6 0x35d614282629ae7) (w 0x35aa6bbc3450641 0x35e6101823d0462 0xc926bdc2a10639 0xbc16c4d7d81c6)))) (q (q (q (w 0x2ad2017c2a1172e 0xeee24f84a50776 0xc725cbc5131055 0x139c6b24d7f864e) (w 0x360608c814489cf 0x360e015802905b5 0xf061e083bf0cbd 0x18b2624cc490bed)) (q (w 0x7f41334d858542 0x36260ff82d69b0f 0x19a26c5c4331a75 0x2f1a5c8c4db1722) (w 0x20ba6c6c543132a 0x5c45d24d8f8b7e 0x160425986489b23 0x42453544b38b4e))) (q (q (w 0xb1a2c0c2ed096a 0x26642fa4a6b8526 0x364e29a83a09333 0x26861ae89a1178d) (w 0x33fa573cae70cf1 0x12a44db4d958d02 0x15141f582150766 0x29c054835f129a)) (q (w 0x1b0435487130eb6 0x8744a440a98d8e 0xece29a88ca842b 0x2022363cd090bd5) (w 0x6b44b78d9782a2 0x366e2c38be69b33 0xd346cec28906d5 0x368621583869b3f)))))) (q (q (q (q (q (w 0x97a6cbc1631b2d 0x21da6d1c1f30432 0x33ba6d2c7e918ae 0x4143f44da78caa) (w 0x369c33b4da98226 0x16ac1a682891b3e 0x5640b187f69b4f 0x207c083888e9b57)) (q (w 0x41c43b4dad8fc2 0x1f2a6d4cda90fbe 0x15020dec1bd0382 0x7e44884daf897a) (w 0xeec2794db1910a 0x36ce29a844f15be 0xef61de83c51379 0xefe1dc83bf1379))) (q (q (w 0x21526dac1130591 0x44c4eb4db782a2 0x36ee08c8c069b73 0x14f26dec1b91055) (w 0x8e412f4dbf868e 0x370e1ea859e9b83 0x371617381bf06b5 0x23326e3c6811b11)) (q (w 0x372e4308dc98b92 0x28dc0d5874f1795 0xdb457881b31016 0x20c5184dcd91d6) (w 0x10ec6534dcf84da 0x23ec5038860994f 0x1e3a6e8c5bf0b8e 0xacc14d861d0dee)))) (q (q (q (w 0x150c3068bf08537 0x2c15346f78cd2 0x374e140836e97e3 0xdba6b6c2a11ad9) (w 0x7fc68e4dd5850e 0x58c04181ac9a3b 0x37660e388269baf 0x28d26edc8a511ba)) (q (w 0x142c3934ddd8ab2 0x2fd617a8bf49bbf 0xd626f0c3350d25 0x1caa1acc64f1272) (w 0x168a49cc50f0a16 0x17044644de387b2 0x2c6a6f3c8e31bcb 0x143c6ef4b1b8976))) (q (q (w 0x37a62e488c89bbf 0x46416d4deb90ba 0x17bc5a14ded8406 0x37be10581fa9687) (w 0x36ea6f8c01d03f5 0xb8c3494dbb87b2 0x3fc0d54df385d6 0x23946aa8b229beb)) (q (w 0x37e61108a0c9bef 0xe824ecca8113b1 0xe861b9857b1962 0x209a6fdc5010a89) (w 0x1a4449c4dfd838a 0x380628988069bff 0x2eaa701c0910359 0x1ec45544e05884e))))) (q (q (q (q (w 0x12dc25d85010a1e 0xd6c62983cf0e26 0x381e0af86849553 0x3002579c58715e5) (w 0x5444034c018d9e 0x382e1ef872a9c13 0x379a706c5c111c5 0x383e51a8a0d0b5e)) (q (w 0x740f68c870ed5 0x25e4535830f1bee 0x22e40bd87030f62 0xa4c19686611086) (w 0x174c5d54df791ca 0x199c23283b107d2 0x25ec326864b178e 0x37dc38987930f4a))) (q (q (w 0x22e447389dd1aaa 0x2294196866111be 0x17e26fbc87711ca 0x152439f84418882) (w 0x740858575190e 0xb14535830f03e6 0x1c4c0bd87030f62 0x2bf41ad850b0a02)) (q (w 0x161c149832d038e 0x239442188b911ba 0x370a708ca351bce 0x140461288db0b5a) (w 0x379c2c38afd0cbe 0x1fa446e832d038e 0x37dc70882df05ce 0x21dc4528a350ab2)))) (q (q (q (w 0x18cc6fb4dc3904e 0x383c6e18a350ab2 0x370e4478221104e 0xb2a6fbc1c711b9) (w 0x2dfc51a4e0f83e6 0x168a709c5371c23 0x11542748cdb15ee 0x1534141860b1b2a)) (q (w 0x232451a85c111c6 0x370c70886811c26 0x1e9c5078b9095ef 0xc4403c8c7c9723) (w 0x1e41324c7d835a 0x384e0ec8ad29c23 0x2143e381db15a5 0x1b2c34c8c7c9c2b))) (q (q (w 0x38661418de69c2f 0x185c1f280c71325 0x63c0d583ab0c2a 0x15142a186690cd6) (w 0x1d943d786bd0d2e 0x144c1878e170e12 0x48c709880702a2 0x201a30bc8df1172)) (q (w 0x264e57f89811c2a 0x1a541868da30595 0x264c36186c50e0a 0x185c3f48da91192) (w 0x386446e88770526 0x232230bc8e5111e 0xb7c3e38da5010a 0xdbc1b58e1303b6))))))) (q (q (q (q (q (q (w 0x223c43b88e50526 0xc9c19888071c32 0x384a30bc88f0c2e 0x1b9410d49939c32) (w 0x185c4134da58e56 0x1fa230bcdc315ee 0x6ec0e088071326 0x384e4d581b095ef)) (q (w 0x2bdc46e4e158622 0x185e6e188270c2e 0x238a6e1c4291bf5 0x37ee46485c104fe) (w 0x238c70dc54d1a25 0x38764648a350b82 0x36a41738a971b89 0xaa254bc8770fd2))) (q (q (w 0x1a1230bc6171c3a 0x8641304e1d821e 0x309452183869c3f 0x290e576842b085a) (w 0x5c710c3ab0e41 0xf9c025846d018e 0x6ac2a185450cd2 0x1e940c8818f035a)) (q (w 0x1c0c35e86970ec2 0x544289830f0e12 0x1c0c63e40178662 0x26741af4c7d8d82) (w 0x2fec5f64e238852 0x37e2712c5b90cf6 0x238c2df88e10b66 0x18345314df99c4a)))) (q (q (q (w 0x37ec1a88df894c7 0xdca713c61711d2 0x38340494e298a9a 0x24e123809d050a) (w 0x24c3e38b471191 0x43c02986890d4a 0x2bfc0d683110216 0xd7438986c10e06)) (q (w 0x54419588431172 0x201c452887704d2 0x24e44788271c4e 0x822352cbfb13c1) (w 0xfd42f54e0d8056 0x196c61285ab151a 0xb7c4ee86210c62 0xd6c63e87129c57))) (q (q (w 0xcac30b88e91c56 0x2294447880702a2 0x153450589dc9c57 0x16fc38988e106b6) (w 0x38ac47188a518fa 0x2294195861711d2 0x389c447880702a2 0x23a2049c093104e)) (q (w 0x299447345bf86a2 0x16fc33c860d0c42 0x24dc49788db0a4a 0xd7c38987170d82) (w 0x9a417388e911ba 0x1b0442a4a0b90ee 0xcac0a883570e26 0x209c1348a0b100e))))) (q (q (q (q (w 0x16fa1abc87705ce 0x185c4748df90c2e 0x1fa44138da906ae 0x223c30b88a50126) (w 0x1b043898dc486af 0x201c195815110aa 0x223c04987e906ae 0x24e41388a510ee)) (q (w 0x3021abc0791c3d 0x140c63345bf8086 0x31f61f387209417 0x1a3230fc4630c3d) (w 0x2f5c4744df98db2 0x38961a88e249c3f 0x2292713c6171c3d 0x17644714e2b9716))) (q (q (w 0x129c612894d0b6e 0x19ea716c65b11ba 0x98c1198e2f846e 0x19d2718c61711d2) (w 0x1e47184e2d9c5a 0x1c0c3898e2b035a 0xa4c18787090d2e 0xcac0a8887711ca)) (q (w 0x38ae44788a5100e 0x38c604988271c4e 0x38b2719cda30619 0xb7c4ee86210c62) (w 0x1d84389835b06ba 0x54418787090e06 0x223c71388071c56 0x209c452861711d2)))) (q (q (q (w 0x68a713ce31051e 0x3a406f8e2b8486 0x17fc2fe881b185a 0x201c15486790cf6) (w 0x38c471383270656 0x229430b88e9111e 0xa4c04988e49c4f 0x24e43b888f051e)) (q (w 0x201a54bca97104d 0x229454b832b1c3e 0x223c30b80931c4e 0x117c1ef8720952f) (w 0x42c08780551c3f 0x2d5c26d85430a8a 0x1d4c3b0892f12de 0x58c18787090d2e))) (q (q (w 0x2fb446d83a511ba 0x210c46f88b90a4a 0x296a713c4fb104e 0x12c3424a5b82a2) (w 0x2bfc0d6810b021e 0x1a5c0c8868d02a2 0xb8418787090d7a 0x237c45c835b05ca)) (q (w 0x13ec45288771086 0x389c4038a5b02a2 0x387a52dc82710ee 0x1514085810f00a6) (w 0xc4c5ab84db0a86 0x1d343b081ab035a 0x1c4c38d86c10e06 0x26a45ab4e1f82c6)))))) (q (q (q (q (q (w 0x1a1402980550626 0x6ac0d6810b021e 0x10e425f49a982c6 0x283c3ad84db0a86) (w 0x23944d486c30d82 0x1a340f8872513ee 0x277417482e5099a 0x210c46f88b905be)) (q (w 0x58c1d2812310ee 0x10b42df44bf914a 0x9cc3e388e303ae 0x26a403c868d04e2) (w 0x210c46f88b9035a 0x36922dfc26902c6 0x151402d845f07be 0xc4c5ab84db0a86))) (q (q (w 0x1b043828a0f0eb6 0x12fc1af85bf0d86 0xe9446e81631c3e 0x201c2928bed11b6) (w 0x22e452d832b0652 0x91c43b884311be 0x12fe27d8827114a 0xb0c2a1845f0e5d)) (q (w 0xbbc1af83df09b6 0x29dc50786950eb6 0x1b0c36286c11c3e 0x23740b1892f15c6) (w 0x14945f688db074a 0x13ec42188df1172 0x1d2c6db42c385ce 0xb0c403832b02a2)))) (q (q (q (w 0x2a5c25f87e91b52 0x23a443b888f0126 0x37dc41388a50c2e 0x2a32049c8a5104e) (w 0x188433c42c38c1a 0x1c4c3818aa0897f 0x1c96181836a8b7f 0x19ea397cb250bd5)) (q (w 0x1d2e30b88e90b66 0x26a63b286991541 0x24bc6db8ca111b5 0x1ea42a187650d96) (w 0x13ec43b87e91b52 0x2fec3634a5b91ba 0x23a2571c5b9152f 0x185c049874b069a))) (q (q (w 0x23243658b468e97 0x238c21485450eca 0xdbc0ee87c715c6 0x264c4038151069a) (w 0x386427d8af714b6 0x185c47480930e96 0x1d2e41388dd111e 0x23a43a58da71bcd)) (q (w 0x2c32049c0930c2e 0x253430bc5a50822 0x197c30684a70cce 0x23844718a1915e6) (w 0x18342538b4e8e97 0x16942088667129a 0x238c50c8d250bda 0x2194692499391c2))))) (q (q (w 0x1e0c47088e31432 0x24c6f54a5b8c8a 0x29041fd83868127 0x18345914af78bd6) (w 0xbac0fa82c4964b 0x32860ad8e0683eb 0x19a26d2c10b1c39 0x1b540f64db78a02)) (w 0xdf78d1a 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14794586003383372562438),(11,20771215915279992755492794126762762269),(23,9076892561791237152903),(26,1425454),(27,139104597450940),(29,14564114486),(35,128103306305670),(38,1121530463943147702),(47,6494024117452704669832),(50,96768768655499),(54,2515266406971510306941989988876316),(67,9664061455),(73,117660227911766),(84,214768032062890090241803503869556212477074084810858510),(90,916177787583101432530488442964),(105,846853145309220565352855535686),(109,65289816507427531120648328),(115,116009685147786),(120,16616891588724640790009755555990806549),(125,66498742345056558871937164),(146,124259445063818),(174,122407096840658888262115334),(186,102265051635847),(188,119859250954395),(189,3383607),(211,626472924476854018960980017339),(222,79167052046361),(246,23757373539),(248,1819509228529057826),(250,11437526291494759424041),(253,10847144907794660253702),(266,103366643802259),(269,163830319898634),(271,8965941876972687024262),(275,16309346334),(301,103366643802266),(332,11289668611578937106450),(333,36272091640008663909163026),(334,11289920815357093109778),(343,34458075464566542386397202),(352,132506319544525),(353,139104395952245),(375,11806208973589042167833),(388,16510574807),(413,14905428604010761609222),(427,792729752825061391),(428,36573843362462369485094960),(441,1108012517094400166),(446,133606166700245),(447,14794739153262386675778),(459,12027736546106405347334),(462,74357498024265559199899678),(464,9076838540038198575247),(468,106115422945456),(473,122609975640142),(475,931039717331005828323848421448),(477,74357129256082150528745622),(478,1094502817254269129),(479,1094495120404390089),(480,1121531561172869304),(487,37783211921949166198521888),(488,560806112327559904653583697038207839625245),(489,30226244894692669982834698),(505,1085497817962438868),(527,79172421288017),(536,8006850813222590808208),(543,133056343654570),(544,7505328435577908255056601729613842),(545,12470512453668838203410),(555,1121528811319943351),(556,4908892835657731691631724427624587),(579,132502896590990),(584,12617998514),(585,106113610784913),(586,8117414157133615882380),(597,122408203798455938494070850),(601,4192710258614144095408718211193115768867061794),(607,1139547611231649980),(619,1139516821147566234),(626,29319845722928921511723030),(627,66800641758581733673107611),(642,16107618358),(643,792729752825897095),(652,2028478672963555933725056765018140),(653,29319808829428677921341469),(654,139104395862046),(663,138553297944732),(664,12987016787981636993041),(670,133603280773303),(671,1085473625686147217),(677,1621353595046060072),(680,15838961803),(688,16980345009),(693,819717261098623030),(699,12987070831177367224400),(703,13872496542763753201720),(704,4464580488031405129753),(705,309517654212968340240143351840),(706,13282160193960348811304),(712,9150670557827942711496),(713,9150693078025170075814),(723,2535581007851665260734022372622370),(724,200118633341004),(735,11843327642267988451354),(741,1819515828954578990),(747,931027628072796158036596424736),(751,12654903332112488210463),(752,29319808829436374502596625),(776,13872496542212319518776),(779,1121528813869441105),(782,13724918087124272185396),(783,13724936103172250427444),(788,1117027414004564156),(808,136905372786864),(809,114852565094406981989965883),(823,11806479192865622130720),(824,134706416558269),(831,1139544861982654621),(834,14351864145614343323654),(835,13651153631026661179442),(836,14499438098204019736582),(837,14647012050793696149510),(838,1747451634491129890),(839,14942159955973048975366),(840,15089733908562725388294),(841,1842027226665910306),(842,3449143),(843,3514655),(844,3547451),(845,1860085060180271202),(847,3285257),(850,9335137998564434337968),(851,1582191371073917348503010435743750),(852,3481873),(853,3547409),(857,3514649),(858,3547417),(860,1108012515953549478),(861,3416349),(862,3514653),(863,3547421),(864,3383583),(867,9335137998563024797872),(868,1116998272918749241),(869,3547423),(870,1769969632627982370),(871,1787984031137464354),(872,1427696060947824674),(873,14499591248083033849922),(874,3187043),(875,212523165492200682788326650029407069528578917757329434),(876,3186983),(879,10884029409635961733186),(880,30225064158938620204695562),(882,3350827),(883,3383599),(884,3547439),(886,277328793864097632645758074896),(888,3186995),(890,6493974576207536177288),(891,63145469824532484641910563800802099232),(892,240188176162094098593387642902),(894,1896046233139855382),(896,3547447),(897,3383611),(898,3416379),(901,1878131345130750012),(902,1085473625417711761),(903,9150404784419448447030),(904,3579064710499651502097),(910,3547457),(911,1715924790516842528),(912,2028448957264014187361744988487686),(913,14647165200672710262850),(914,9150454358654328373400),(915,14942313105852063088706),(916,3579060201952221806617),(917,15052993570294320398402),(919,106394364519677170971017248),(920,136349643120727),(921,16980541628),(922,23576857725373137717116934),(923,3383631),(924,139104395853929),(925,3187027),(928,3383639),(930,284755528881373903497283764246),(931,3514711),(933,284381914371899402256603346821279683490935515866693663),(934,3383643),(935,2842911),(937,3514715),(939,1094504467327066330),(940,837771247530205330),(944,3514721),(945,11806208973589243494429),(947,1085489020191482032),(951,69521167552049472674644102),(954,26599578080260235488075790),(955,8523395679932774531207),(956,13873000950870357991512),(958,1562766664964194318),(959,11326598117525976858630),(960,2454419176951518759556780883509282),(961,135797739929686),(962,3416435),(963,3449203),(968,1292599620488855608),(970,16309346506),(971,1121529913381937353),(972,1418702609883824188),(973,37783211944482009621430304),(976,86441553801710807428620317),(977,1108019114164330709),(979,3416445),(980,136353804386393),(981,8117436675131752792212),(984,3383667),(1006,9076892583234062663827),(1021,8966117539901095518355),(1037,134704335896755),(1052,5050916748228279694518374927654944),(1065,74357904041853441945976966),(1066,10551785325185745502233),(1073,9187586568370605449369),(1074,75264709154592749119799472),(1075,132506990542993),(1077,8929066404872709161106),(1168,1884273),(1169,14832836817),(1170,2629919),(1171,1445673074652561430),(1172,1117019161626460249),(1173,1292568831210160160),(1174,1117024659184681049),(1175,10551947470165694996502),(1176,29319698112935438443741216),(1177,1292568830941724704),(1178,102816283074587),(1179,3449209),(1180,123315045737123898500644930),(1181,1445722008624889912),(1182,36574286156377732283760672),(1183,837722313356206107),(1184,16174940305),(1185,119311441690777),(1186,26599578134303431016497166),(1187,3088737),(1188,103366643761299),(1189,36574286124865180886564896),(1190,12986944725439260139551),(1191,2892063),(1192,309521584070535900715809177632),(1193,3088695),(1194,96768768483467),(1195,1080943081916342302),(1196,1107986123713880115),(1197,132506990543037),(1198,1589837196700614712),(1199,102816082608270),(1200,9076626847213594812551),(1201,103366643761179),(1202,8855419025868775497821),(1203,8855139778499468304443),(1204,94013546250270),(1205,1107986675685277719),(1206,74357129229054504644845703),(1207,10551947470165694996494),(1208,86441775180659589822799886),(1209,12886081569),(1210,1094477525801844870),(1211,34458075451054643992657938),(1212,11437526296992653131814),(1213,11806479192865622130736),(1214,129754184671371),(1215,16174669963),(1216,10551974489564368805902),(1217,16980541611),(1218,2629947),(1219,309514328670813196232205615135),(1220,139104396050640),(1221,9076843046387410460847),(1222,9187586561773468582041),(1223,9335174032860487762098),(1224,19647258394216945615552526),(1225,34714589156720683569165990278750855249898953474079),(1226,3121505),(1227,15503966423),(1228,37783212025555599678210098),(1229,2892097),(1230,1445708812874547232),(1231,1292586425543950368),(1232,309521584070553915114385702944),(1233,309521584070549411513952895005),(1234,120407060603014),(1235,29319845736440270149648410),(1236,13023919262985399754778),(1237,2580767),(1238,707150362641645626),(1239,102814874558598),(1240,1425438),(1241,29319845686888028321480733),(1242,36574286156395326617550880),(1243,247613398103517356856889901090),(1244,139102986444960),(1245,1040432131049119914),(1246,1094495120471548102),(1247,29319845722916825407553568),(1248,36574286156372784414244886),(1249,36574286084320138514333728),(1250,2629943),(1251,968375087236792473),(1252,1414228693312036890),(1253,2810167),(1254,3449175),(1255,2810143),(1256,26599578080260235488083990),(1257,3088727),(1258,2547999),(1259,1292563332980850710),(1260,124256626532491),(1261,139101174358176),(1262,9150548936445525671993),(1263,9076838516396282732694),(1264,139103053766856),(1265,1117010367546597430),(1266,2892119),(1267,75263602133733207933354120),(1268,1135013220848730158),(1269,14315123807345938333762),(1270,1966110),(1271,9076798001594171072659),(1272,16107700288),(1273,16309272759),(1274,846779546028261515),(1275,1139547611231617208),(1276,106115422945458),(1277,1139516821147631770),(1278,842269349062525062),(1279,6899852479376994861102),(1280,74357129247075501364920467),(1281,102816149790886),(1282,129755929600175),(1283,1085473625686343855),(1284,2580791),(1285,12765583798204147130397),(1286,133606502359210),(1287,3416411),(1288,1108019114499784882),(1289,9298280537558256320614),(1290,12765664863547799822362),(1291,1139547611231748312),(1292,9187528005075795230806),(1293,75264598474125007253782681),(1294,132504104698016),(1295,139104395731104),(1296,1855536378965327904),(1297,5801318858520820594658659476439071),(1298,1040432130981970062),(1299,1884190),(1300,1134992872366907451),(1301,8486340029205837258813),(1302,12885426223),(1303,12886327360),(1304,19647110820264355939139598),(1305,16712015902),(1306,15436791894),(1307,981870487116439579),(1308,8296213655892576140887563882840074),(1309,1117025214578606256),(1310,1035930179346415643),(1311,9076640358562769608851),(1312,132505715417264),(1313,75264598474125004569256081),(1314,76473634974199130816659657),(1315,138553096110173),(1316,1654973),(1317,11806208971939372072977),(1318,3039553),(1319,9335174027361318961352),(1320,2332704912893443004169322554933270),(1321,3039543),(1322,135797337276502),(1323,37783396492999085485949016),(1324,102816149790862),(1325,75263528306233309789995094),(1326,19647258443769736931311642),(1327,136355885326525),(1328,247607957051741242705001398278),(1329,1693488165703065656),(1330,13872496542762679066649),(1331,1135043453391888414),(1332,1697920838911410258),(1333,11437499272096421175318),(1334,1116976274834137143),(1335,19647258443765338347929626),(1336,4464548965583463874585),(1337,135797739798606),(1338,3121467),(1339,29319845686869884500394006),(1340,6272586602632224104499),(1341,124256223715467),(1342,15167873163),(1343,1085497266260017296),(1344,15167774859),(1345,11806461178466844147744),(1346,139104396001450),(1347,96216797241383),(1348,10551947455322220896270),(1349,18136064262251954405949466),(1350,139104597450972),(1351,864757652734271518),(1352,13651108582383788974135),(1353,16712130787),(1354,16577749175),(1355,1139543212715114672),(1356,139104395927756),(1357,139102986403957),(1358,8191345281055680061587),(1359,12685009038),(1360,11585073225236054728730),(1361,1085497268072218825),(1362,8296213655892576140887563882962958),(1363,131947905556497),(1364,11419330894642318083404831811721506229119512674336),(1365,1135040155125456974),(1366,1693481561116835896),(1367,9150449786876590481433),(1368,1094495120404332698),(1369,7084252354570109820987),(1370,121510599164104),(1371,121510196502728),(1372,76171514222288910174322900),(1373,13872496542762007986201),(1374,136356019740883),(1375,75264709168105197135397064),(1376,9150454358654328242328),(1377,1094477526070542490),(1378,106115422830746),(1379,139104060407869),(1380,702614870398582801),(1381,119311374540934),(1382,12550815898),(1383,133603213631642),(1384,8966117539351138853014),(1385,106114684551325),(1386,74357904041855093361516698),(1387,9076798001593970139286),(1388,6715398548333900587023),(1389,1292586425544015904),(1390,29319845722898681519357974),(1391,999919527894032538),(1392,10551929440923711389721),(1393,139104395690160),(1394,309504657042854804172140847118),(1395,16980541660),(1396,16926990841650492131688462),(1397,11806479192865420607517),(1398,1121528813870252208),(1399,29319698144468883111936022),(1400,869298094524833945),(1401,1121530463808970936),(1402,7626978365443625745080110658355225),(1403,8892326058356893155504),(1404,1292586425275514912),(1405,29319698112917294823981070),(1406,5050916748228279694518374927663136),(1407,10551803340134145040406),(1408,8191340768109532520602),(1409,7933050323380293140618),(1410,12765709902292852490266),(1411,963853889651286094),(1412,139104597450813),(1413,93696068076206599713513494),(1414,1121528814205984976),(1415,102815746965565),(1416,1292563883072307222),(1417,16926990841650492131721238),(1418,29319698112917294823981078),(1419,26599578080272879938953242),(1420,1094477526070411403),(1421,12987052816778052313120),(1422,1873550777474809888),(1423,15906652362),(1424,609136020532996765652469596294),(1425,13651113095330338922551),(1426,13651694059682269716535),(1427,1589839395724034140),(1428,74357129233564151586283658),(1429,74357535124988017478656210),(1430,1117010367009726510),(1431,37782510927659966457446429),(1432,869295894964674705),(1433,9076798002144061571207),(1434,846779545692643467),(1435,103366643654795),(1436,1121531562716233817),(1437,29319845686869884500393998),(1438,73148203431966121018425546),(1439,10551929453568162258970),(1440,52177188911508635928551162068634927163),(1441,9076635854963142344819),(1442,74357461319975881103687815),(1443,10551893412126692425745),(1444,1094502268303753416),(1445,9076843046387410714824),(1446,15503081502),(1447,1121530463808970968),(1448,1139547611231781084),(1449,1711502556964552764),(1450,1711502556964683868),(1451,12765561280205473407007),(1452,76171477328801312108347602),(1453,1085497266327126161),(1454,12617998490),(1455,1085497267736756395),(1456,616568496988527867829474181320),(1457,1121502421899804825),(1458,999919527893885067),(1459,12953542810),(1460,73148535482366097423524041),(1461,11437373169657520209951),(1462,1139544312226996437),(1463,129757540466892),(1464,1697892797673570336),(1465,36573843362462369485094944),(1466,106114683740217),(1467,869297544366366874),(1468,132506990280809),(1469,4990044759108075033841701747089430),(1470,1117025214578606255),(1471,16309346526),(1472,1121529913046352050),(1473,1107986675685277831),(1474,85221816000646),(1475,1121530462130938039),(1476,116560246309013),(1477,1441249191900184608),(1478,36573843362462369216593952),(1479,596758433233301074223644999712),(1480,8458373944670886119360754182750234),(1481,1108019665059864627),(1482,1139540462862344379),(1483,68725718106141),(1484,1292601820317450300),(1485,114912589840528),(1486,1094507216106086601),(1487,1292583676697788442),(1488,16174940336),(1489,284744042757759830836367278102),(1490,792729753094414482),(1491,1139543212044271820),(1492,15503966391),(1493,33853944789823832900304962),(1494,1139543212379734217),(1495,277330306866276256178634031138),(1496,11806479192865622065184),(1497,121510733349021),(1498,710650428004830577800832614425),(1499,968358042658816138),(1500,32946106614362808659296262),(1501,1878069771875745852),(1502,106115422879904),(1503,132504104689824),(1504,11806749441829015650333),(1505,1288114707726852118),(1506,76171514204273961841959128),(1507,14020088512500852293692),(1508,16175136944),(1509,12765709898993713274909),(1510,103366643630131),(1511,9076798001593969664135),(1512,132506990485703),(1513,9335169527061367455956),(1514,129757540491469),(1515,16980344989),(1516,16980345019),(1517,12986944727638820380743),(1518,74357461288468278045524118),(1519,139104395952285),(1520,1121502422705299632),(1521,37782916796576829731733536),(1522,37782916796570231252451357),(1523,9076843046387410452654),(1524,74357866968201516813566098),(1525,36574286124867380446691360),(1526,139103053611165),(1527,1139540461520126109),(1528,102266796662923),(1529,132506990543050),(1530,11806461196059701379097),(1531,139104060408010),(1532,102816283861146),(1533,132506990485680),(1534,16711999710),(1535,4990071992580751785762063203352722),(1536,33853944789819433242918946),(1537,9076883578784056942790),(1538,1085495067505336465),(1539,98416425255046),(1540,12618090908207934595091),(1541,9298276039463368556754),(1542,139104395591710),(1543,1139544311555875029),(1544,133606233923782),(1545,9076843046386672410790),(1546,1139531114798727325),(1547,1121528814004502732),(1548,136903762043084),(1549,76171514222288910778302665),(1550,995415378108162204),(1551,123616834470152191827386402),(1552,1085484072456257681),(1553,10551929453568162258958),(1554,136903761952921),(1555,1089974476467519658),(1556,9187586561773535764633),(1557,3579060207452397232153),(1558,74357904041848494076903570),(1559,9187518998433074962585),(1560,12550643866),(1561,139104396050513),(1562,297140974714950986839901093940),(1563,121510599155912),(1564,517249969341432039186687935647780430217282),(1565,1094495118525128843),(1566,9187586567821520969938),(1567,86441553801713007995387935),(1568,1094477525197996179),(1569,156546838408199490898281799097936335093792),(1570,12987052816778589241376),(1571,74357424408490929508499590),(1572,1544798451580682290),(1573,1666466560019677234),(1574,9335169527061703000269),(1575,12618090910408166268950),(1576,12618090910408166268998),(1577,309521584070535900715876286496),(1578,76473745677193667248193745),(1579,16926990841650492131713038),(1580,8892375600151817486536),(1581,76473745654662473696542925),(1582,138554908754137),(1583,76171514222288910174331064),(1584,16711925943),(1585,37783211944479808718897181),(1586,37783211994024354570240032),(1587,12765561280206010277917),(1588,1121523865061097655),(1589,846779546028163211),(1590,819708462857895969),(1591,4612122915974116933661),(1592,9150404751430072582169),(1593,102816284008602),(1594,94018647244934),(1595,309514329630138468605683433504),(1596,133606166577322),(1597,14020088505352482938909),(1598,16617053870286204615721217694883725318),(1599,1703885830509216127492984450138118),(1600,609136020754375711680917299334),(1601,12214255663),(1602,1094498968963571890),(1603,123615100291544634567647238),(1604,11806479223652350337056),(1605,117269494144196338226946082),(1606,37781330205425513064038426),(1607,122105197422654854925770786),(1608,15436529718),(1609,73450582456316567458594962),(1610,8929066404873044705419),(1611,1040432681274695830),(1612,74357461319984127709397126),(1613,11806208973588706598929),(1614,6272586602631016144947),(1615,1139532216457084956),(1616,117570471193471488694116358),(1617,1040449725651321031),(1618,9335151499467107565724),(1619,111829918476942290041921591),(1620,11437499272096421175334),(1621,9076847545038497456278),(1622,1445686270402904102),(1623,188186834501861113768557232134),(1624,1108012517093924999),(1625,96718677547955175890878481),(1626,1049448126262599814),(1627,846779546095444138),(1628,1139547611231699126),(1629,15168282794),(1630,12617969311018801094687),(1631,16174891183),(1632,102265051004955),(1633,1080966175620202523),(1634,1966176),(1635,12987070831177165439005),(1636,131953609793590),(1637,16175087786),(1638,103366643810479),(1639,26296202859679909463449614),(1640,1139547061408858300),(1641,15168053418),(1642,1085463728873496722),(1643,9076622340865188372615),(1644,9298276041113441419442),(1645,9076838540038198575238),(1646,1108019114567065766),(1647,1139543759182545066),(1648,11745411214),(1649,1139547061341700271),(1650,16980394159),(1651,102816082509966),(1652,1134992874514653275),(1653,9150566928848098377817),(1654,837755298839748666),(1655,139104396050608),(1656,16309272791),(1657,12986944725439192760337),(1658,37782510941183411468107802),(1659,1135026963334570077),(1660,9298248963432396005392),(1661,1139547611231781052),(1662,1017933375103950986),(1663,9076838540035648512135),(1664,96217066512527),(1665,100059182276625),(1666,806241102067851402),(1667,67404403669590202182320266),(1668,1139540462124204220),(1669,139102248304811),(1670,16174891178),(1671,15906332847),(1672,100616522227742),(1673,16175087791),(1674,8892366572059626954899),(1675,76171514222288910711308472),(1676,999920078253432971),(1677,117112015749264),(1678,130307631538351),(1679,12987016787981905813536),(1680,65289410570967669760229521),(1681,1139516821147680944),(1682,1121528814205984944),(1683,609136020754362200885390655622),(1684,136355549880537),(1685,1558349381093777434),(1686,385054),(1687,133606166700233),(1688,1117028513717321907),(1689,16980484126),(1690,1134992876326101023),(1691,609139646203506830684535799943),(1692,37783211921949165929889821),(1693,999919527893614685),(1694,128106460790951),(1695,1134986279256858705),(1696,702640713217220636),(1697,53331750010897),(1698,96768767614991),(1699,119860794843274),(1700,1585315452715008030),(1701,9150670531986265079983),(1702,6863017558367844614290),(1703,792729752087707787),(1704,11812593830),(1705,103372086783084842814472214),(1706,9298249001915302977622),(1707,136355616964783),(1708,139104395952316),(1709,1139547061408899260),(1710,106115422945455),(1711,138554908754131),(1712,9298249016208954138736),(1713,819684821075894287),(1714,8043694750228364476572),(1715,1099011914909573335),(1716,8966117539351138852999),(1717,133056746537130),(1718,1099011913835569335),(1719,74355837817346210112151690),(1720,940909694565930982537530409020),(1721,12550643851),(1722,1085463728873414798),(1723,102815746990234),(1724,1089971727017238663),(1725,1094478076094898346),(1726,842270998262898835),(1727,102816283967549),(1728,65288783485251954930679943),(1729,1107986675684991111),(1730,9298262511619103187123),(1731,824254950485901447),(1732,9076838516946374115503),(1733,999919524135018579),(1734,309521584070576447957808676896),(1735,15435964446),(1736,8080516174183870578843),(1737,1004423126850265222),(1738,8523413698176957669511),(1739,981870484633411611),(1740,86446239585456102966550542),(1741,75264709154589450182246574),(1742,132504104698040),(1743,139104395731128),(1744,1085484072456224913),(1745,96768767647783),(1746,117570471175457090184601610),(1747,139104932995265),(1748,963870386016215063),(1749,85768014356507),(1750,963872585039691799),(1751,12987052816778924785689),(1752,9150620988537844391975),(1753,9076892579385503334550),(1754,11437373169657520111647),(1755,14020088509750865256508),(1756,10588822941716789379103),(1757,8080588235626467500183),(1758,52780920479773),(1759,139104529899703),(1760,103915594268838),(1761,106390084321065885076029457),(1762,11806208974138932191257),(1763,8523400165938068603055),(1764,786479),(1765,1425504),(1766,36225377855713533313292509806850203670),(1767,19647110815760756311769105),(1768,869298094524391520),(1769,869298093920878737),(1770,106115489857681),(1771,86441553675605619815735313),(1772,963823652343128097),(1773,117660629778465),(1774,14362140758),(1775,122408351372412926619615298),(1776,123617277192009961460531234),(1777,124259512172683),(1778,14362222678),(1779,16107880534),(1780,14362001455),(1781,14362722390),(1782,9076838516946373910663),(1783,10847144909444330348550),(1784,10847144907794660253719),(1785,15089981642828732096546),(1786,1288112508703596570),(1787,3763586205428801142818),(1788,1328616869145673762),(1789,117659623874646),(1790,963823652342865937),(1791,20771215915288153484462596383238602758),(1792,7895909093815544946774),(1793,10551893420373096783898),(1794,2271899776764275837444953194643473),(1796,7895909072372517560347),(1797,123314123327853821684154434),(1798,126456052375695),(1799,1396207697397170198),(1800,96768768655375),(1801,1418650926796947470),(1802,18136064199188363872485390),(1803,1072109273213833035960054702106),(1805,133606837903535),(1808,16617155289764583561958757454873444358),(1809,279803768724115271212572344337),(1810,139104395591837),(1812,1108019114499711142),(1813,8744747586220979339412),(1815,139102986404011),(1817,94907170881825260075106343)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2548191,get4 s2548191 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2548191 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x193432583b10a95 0x32e22a5c7b10f26 0x187c2fc4cb98a9a 0x187e3c781ed0bea) (w 0x15343028a630ae9 0x1ae455145758c72 0x7b430985f48d73 0x1a3a703c76903e2)) (q (w 0xa9a70cc08d0112 0x1dac30f4e1d81da 0x387e2d585ea8c3f 0x2bda713cda9104d) (w 0x58c5c84af788ee 0x7fc2ba4e2d8a02 0x28922bac093146a 0x28d40ff854d0742))) (q (q (w 0x15d414789870432 0xd6c38b89370c7a 0x223c46e832d038e 0x37ac41388e70126) (w 0x18f466c457591d2 0x1da42ad81ec9c63 0x24dc6ef864b1c6b 0x314c55487170976)) (q (w 0x209c0e3835b079e 0x22e42ba88e51aaa 0x23a419688dd11be 0x336a2bac8e7111e) (w 0x325c08c8aa98a9a 0x24c31e8a3503fe 0x239c17a87e905be 0x385a71bc5751bd6)))) (q (q (q (w 0x2f1c4d087af04d2 0x71c196850102c6 0x24c5d48a349c2f 0x167c2d289989c73) (w 0xf6466d822d0a92 0x371c08c828f180e 0x236c51a81ff192e 0x24c71c8e170d02)) (q (w 0x2394447832d11ba 0x35544138deb11ce 0xb7c17a87e91c6e 0x15d647488e70aea) (w 0x26660b189c91c59 0x171450c854d1315 0x18dc4648a350b82 0x355604985751bd6))) (q (q (w 0x371e118823d0b3d 0x17ac2f685bb182d 0x10ae2158c208b77 0x35415745bb8b76) (w 0x264a157c311061a 0x1c6c3d387611bba 0x173419688dd0e2a 0xb7c6ee8a5a9327)) (q (w 0xcb413f899306b6 0x21742ba888f11d2 0x264e6f388270b9a 0x262a52dc075017d) (w 0x194682498b8afa 0x305e0ff8c9705ae 0x6842a784fb1071 0x52c0a888071996))))) (q (q (q (q (w 0x1f1c0f28083035a 0xa2c11882390476 0x35542ba809305f6 0x1c4c36088271326) (w 0x23a4196826906ba 0x20e645288dd111e 0x1d8441c85c70e95 0xd7438a871b0f4e)) (q (w 0x23a419688dd04d2 0x24c2ba8637111e 0x238c41388a51326 0x34942e388e08e97) (w 0x238c3a585750b5e 0x264c2e188a51326 0x23744528dd9114a 0x1d2e70d8a348aeb))) (q (q (w 0x24c6ad827f1a95 0x194683474b8e96 0x15d43a588e29073 0x151427d8ae68e97) (w 0xcac1ad871b0ec2 0x1954208867f100e 0x16e42f385eb17f6 0x195644782df04fe)) (q (w 0x236c2a782c1149d 0x29dc253850313ee 0x54416c80ff162a 0xd4400688071a2a) (w 0x10446838d0903fa 0x305c70f897d17f6 0x223c34185ab04fe 0x238c32a80930c6e)))) (q (q (q (w 0x229446e874b104e 0x15d642e8de50aea 0x2a8a32ac4fb1519 0x37a42ba474b885a) (w 0x162421685ec8aeb 0x2fbe3a58bee9327 0xbec2c584cd18d1 0x23746ec85749843)) (q (w 0x2444b74575914a 0x219643285e69a0b 0x40c1f6804f195d 0x644188866b0202) (w 0x1afc34c87a715fe 0xcc43b2875d0d96 0x124c2ba404f82a2 0x204c30788168207))) (q (q (w 0x22c44bc888287db 0x32be174835a8d7f 0x1ff2683c8b5110e 0x1dfc14e4d1585d2) (w 0x247c28088f28eff 0xd6c331864c9a97 0x940a24d558f26 0x377624185369bb3)) (q (w 0x33326f3c22b1aed 0x385e174835b064e 0x151c70dc41d11ad 0x20d461186c10eb6) (w 0x5bc29b4e2d910a 0x120c71ccde71c6f 0xb8417281f09c77 0x9c40544e3d86b6)))))) (q (q (q (q (q (w 0x377c71e83350d26 0x1d6c38985451272 0x78a71ecc230d82 0x9b45414e3b9c76) (w 0x308c6a185469507 0x1c4c38d86c10ec2 0x308c20e8af89a87 0x350c54188211146)) (q (w 0x39066418e3f810e 0x390441a80831c59 0xb8417289b69c5b 0x44c71e8a310846) (w 0x247c41a826d0106 0x2314484884f1166 0x12bc25684a913c6 0x120c71d80351c5a))) (q (q (w 0x10ec2fb4e2d8366 0x38f604288d69c77 0x379e0d6814b1bcd 0xb6c10c81f304b1) (w 0xc9c0a580ff0642 0x1b2c1ae81ad035e 0x1ba6340871d0dd2 0x264400f85c7072d)) (q (w 0x1924307866301a6 0x1b4c2be873d0e5a 0x27f46bb401f86fe 0x1a0451f883903fa) (w 0x22dc00f4e4182de 0x109c55385ed119e 0x143c2858411083a 0x1d943cf85430a8e)))) (q (q (q (w 0xd413686e90e92 0xd200fc4d31c82 0x20bc60b8e438b92 0x1a0400f88250b8a) (w 0x98c0fe89fc803f 0x1e4043803504ca 0x1a0451f8ddd003e 0x37747208a2e803f)) (q (w 0x9b4374401f803e 0x151c7208765006a 0x14dc46b841d010a 0x120c00f88b3106a) (w 0x20e60fe8838803f 0x8a4720c16b1aed 0x20e641c8e45801a 0x1ba43b28d3f0a8d))) (q (q (w 0xd4041826d1c8f 0x7c45a88371072 0x2cd200fc681147e 0x1a044b048398452) (w 0x1a0441c8d6e92c3 0x35e416d4b358472 0x35e6340802f0232 0x3224724c2f303e1)) (q (w 0x28e4360871306be 0x377c6bc800d0092 0x22ec42288f31272 0x9a43408a3f11da) (w 0x8c46bb4d798a02 0x151c2138d7902de 0x20c37487650a86 0xd4696803504d2))))) (q (q (q (q (w 0x391a6bcc01f166a 0x9a46bc88370106 0x28bc00f8b35006a 0xf4a00fc01f166a) (w 0x172446b405980b2 0x39126bcc035166b 0x39163408a3f12c2 0x38b400f84af1af2)) (q (w 0x150a6bcc1b303c6 0x198e326835b0cc6 0x1b0449b87130eb6 0x1e4c3314e2d8d8a) (w 0x1bfc0bd87610e26 0x308c6a28db48cc7 0x270c30d829c9a8b 0x1419386f318a6))) (q (q (w 0x6414780d5063e 0x36d4163814b00a2 0x1edc0898c23167e 0x1ef41748e2d0cc6) (w 0x1ee43e181b3060e 0x1625787c10fae 0x39143dd85c90f89 0x1f5400286f383c6)) (q (w 0x8d40d140059af2 0x35e61a287bb9aee 0x150c2a284af1c35 0x39160b78ddc9c37) (w 0x1409a81e31af2 0x150c0c4835a800b 0x1a5c3b08713167e 0x9e2723c6ff02f6)))) (q (q (q (w 0x3104377888314ae 0x1b3c2898c6f02e2 0x21f441d87fd001a 0x1b3e17482f105e6) (w 0xa3c62989750d7d 0x1afe1908325064e 0x1afc377c1710019 0x7cc29b86cf0cc6)) (q (w 0x98c12f8097012a 0x91c04e827d043a 0x1b3e0f9895e8d7f 0x1afe25784830d7d) (w 0x177413485ed1231 0x1c4c327835f0afa 0x1b143608411126e 0x151a2eec1ab162a))) (q (q (w 0x1d84611848d080a 0x1c4c38d86c10e82 0xc7c1938d0711b2 0xb1c14785dd0296) (w 0x20dc17481131c8e 0x1afc441c887102e 0x1e452c46bf895e 0x1b2c683cc231883)) (q (w 0x31bc2a182690eca 0x391e48f8513110a 0x3460380df0289 0x339c04b80950156) (w 0x1e9c3354e4b959a 0xd7448b87150b4e 0x213c4628269050a 0x391c2538e4a8b4f))))))) (q (q (q (q (q (q (w 0x1afc40a88351c97 0x39360d9800503ae 0x644727c3e7136d 0x1d6c2a28e4d0296) (w 0x341c36186c10d76 0x231417282e10b4e 0x144c442884f1212 0x12a4256891f066e)) (q (w 0x1afc40a88351c8e 0x169e0d9800503ae 0xa1448b8d1f11ad 0x1b040bd87611a8a) (w 0x169c57587130e36 0x205444288350a26 0x75c0d986bf123e 0x103445145a7800a))) (q (q (w 0x1b2c3a08c23091a 0x44c2a187650eb6 0x200443884af0a26 0x341e41088b51166) (w 0x444086814f0d1d 0x21d404881af035a 0xbc43b281f10d96 0x31bc597854304d6)) (q (w 0x20ec43987fd0a26 0x5926a2c4af10fa 0x6ba0b2c68b0d6e 0x38b43318db504ae) (w 0x3514331c2e90226 0xba4597468b895e 0x12bc345881d0fee 0x1ade1478acc8d17)))) (q (q (q (w 0x220a6a2c2c70296 0x3862441c4af0d16 0x1b2c6118b3f029a 0x150c1708765191e) (w 0x391e2898c6f165e 0x3936611809111ad 0x323c39383e50cd5 0xd742a28aeb05c2)) (q (w 0x1b043d387130eb6 0x12b42548e4d0d86 0x20d428983371c8e 0x213c48f8815110a) (w 0xd444188c51212 0x75c0d98d070b4e 0xc6c13145a7800a 0x6b407f807905b2))) (q (q (w 0x220e0a586810356 0x98a462c1730a6d 0x8a404a8e4d84fa 0x25843408a3f001a) (w 0x2f0e07f8bc29ca3 0xd4729c5c91009 0x36ec16d4e559ca2 0x28ec2f385690a6e)) (q (w 0x16bc1128ccb0b3e 0x2b3434082a1122a 0x1a3c6474dbb8906 0xa8442689071186) (w 0x23407f810d05b2 0x1a040d681ab0112 0x5cc017800c9caf 0x52c72b8ddd1066))))) (q (q (q (q (w 0x1b2c3d38bc71b76 0x9bc17887650eba 0x31bc597854304d2 0x28fc72a8513066e) (w 0x12bc72880350d02 0x36ee11b832098df 0xf6429b4e558482 0x395e11783211492)) (q (w 0xd472cc5c911b1 0x2362637cc6f1ca2 0x1d9436581ad0122 0x171c4884e5b8a86) (w 0x1a0408c82db0406 0x395e72b800c9cbb 0x1a0451f84831cba 0x75c6378e51006a))) (q (q (w 0x2e443614e5d8366 0x3fc0b981ab11e6 0xa8401782d9001a 0x2f272fc14b0d02) (w 0x18c02e87131716 0x29dc00686c10822 0x3fc09781190356 0x4be0a588350366)) (q (w 0x5dc10184ed087d 0x9440d6443f801a 0x1d5438e86cb06ba 0x5cc479843b1796) (w 0xb6416d831b087e 0x52c72f891b025e 0x20d428983371cba 0xd4637891f102a)))) (q (q (q (w 0x28fc0eb81b31ca2 0x156c6fb412f8d02 0x17d43248339042e 0x22c43078bc70c9a) (w 0x20fc455828f0542 0x1d743d3875b0f62 0x144c2a1875f126e 0xb645e18acc842f)) (q (w 0x1d943658681042e 0x200428984af0a86 0x208421fc8b3116a 0x75c0d985a7025e) (w 0xc9c5ae455b800a 0xa844098c530b4f 0xfb248dcb2f159a 0xd6c32683270a7a))) (q (q (w 0x1d943af871d126e 0x105c6ff453d85be 0x150c2a388050116 0x6b4088810d0a7a) (w 0xc0448d814b0356 0x200c40687f90fee 0x12bc16f8b2f1c5a 0x13ac5e588a68a7b)) (q (w 0x183c4588d6d0866 0x1d3449b864d0c1a 0x150c566875b0ebe 0x20046838513042e) (w 0x12bc16f853d1042 0x14f62d3835a842f 0x17aa2d3c7650e3a 0x2f0e145891b9caa)))))) (q (q (q (q (q (w 0x104446c841b1232 0x169e45a85a70a8e 0x7c470c8a5910d9 0xccc134821300f2) (w 0xd6c1af81ad0c9e 0x1d7c38e86cb126e 0x214448588c70eca 0x15f43c881ac9bff)) (q (w 0x1a4414585ed0116 0x105c20d872b1232 0x1434288841111b2 0x4346ff85430a8e) (w 0x169c0a585dd0222 0x22d44288817106e 0x12bc10b88c71216 0x219c48b421785be))) (q (q (w 0x104433585a50ba2 0x1c6c3d387610a8a 0x144c19b85a78e2a 0x22cc48f881515d6) (w 0x75c2ad82df042e 0x32f2002c1b3000a 0x18343a086070866 0xd6c4e188fd0e26)) (q (w 0x1a0418f832718a6 0x9c4530455b9056 0x32f41af8c8901ae 0x1a5c3a38713167e) (w 0x1bfc0bd807b00fe 0x156c14782c7199e 0x44c45e884711ee 0x257c596455b9056)))) (q (q (q (w 0x36d403c808303e6 0x1c4c360817b1846 0x120c18f832706b6 0x333c04288cc8ba3) (w 0x17442ad45dd9056 0x24042ee828f1056 0x21ec3648e3711fe 0xd22adc8a90906)) (q (w 0x233404285c91bce 0x177609a8d788ba3 0x1e9433383e90f01 0x336a3c0c7131912) (w 0xd447c896103fe 0x152446685c90b8a 0x1b0c3c287918bea 0x23f430785dd0ba2))) (q (q (w 0x6cc5fc828f0542 0x1f2c47f84830d02 0x1ba43c545d19056 0x10ec13680830bee) (w 0xa3c47e88610c1e 0x1a0416c802f12c2 0x24940d6402f8232 0x21840418a4b10cf)) (q (w 0x23ac01782df1c72 0x5ac0b3816f001a 0x20ac2ad85d10296 0x23fc45484830366) (w 0xbe00287cb1202 0x23e42d2822b1419 0x17242e2866b006a 0x1c5430787a711fa))))) (q (q (q (q (w 0x23fc3648aeb079e 0x78a2e8c8a9066e 0x351459f402f805e 0x2bac38986c102f6) (w 0x20ac43d86c90226 0x218648088a91016 0x1a0424187b10f21 0x23ec5bc86488f23)) (q (w 0x14542d284b30f02 0x19a433382f304d2 0x1e945758c8906ba 0x183c3c887130f26) (w 0x12ce14782a111fa 0x22f442388f7159a 0x2404454880b066e 0x192c2558e348a2b))) (q (q (w 0x183c62985170bea 0x1e9c49b88fd178e 0x1c5c14782a10f62 0x2bac56687130e2a) (w 0x22f447b851505be 0x2404454880b066e 0x2f1c5c888fc8a2b 0x5cc3d38a4711d6)) (q (w 0x4640d5800d0d86 0x52c48082d901fe 0x23dc2598681147e 0x202c19b88bd108e) (w 0x12c63f44b39202 0x6440c7861b0c32 0x1c5435d8337079e 0x335c01a404b95d6)))) (q (q (q (w 0x5c4466800d0b92 0x1a040258a4702e6 0x52c45e88470246 0x17da28bc80b1202) (w 0x23f43078c53090a 0x43428b828f0542 0x1ec40d581ad0222 0xb7c57587130d82)) (q (w 0x218428a814b0966 0x75c405882b066e 0x22a447f8901005e 0x1bda002c1b3000a) (w 0x1d6c36187a70d02 0xde4247402f8d82 0x8ac01a44b386ea 0x93413280348a2f))) (q (q (w 0x936134807903e6 0x7ae0f580d50efd 0x2eaa37bc0870a2d 0x15142ed877f87ca) (w 0x129c51045db8cda 0x9b45d280348f03 0x109c49c479184d2 0xd2510c5430a8e)) (q (w 0xf943324b2d84be 0x12a449c872b0a8a 0x12a430e8c7f895a 0x23b4349878f1442) (w 0x15544db478f8f92 0x12b42548c350cca 0x2c142a1854507be 0x834170878f0a02)))))))) (q (q (q (q (q (q (q (w 0xb2c16385ef03ce 0x1914248828f0556 0x1e9c507816f02ce 0x1b043ad86950d86) (w 0x2cfc36289cd0966 0xd7a3c7c1130296 0x6cc3c74d4584e2 0x2eaa3c7c19503ae)) (q (w 0x1e9c26d8665086a 0x108c2138429141e 0x14040d58a770d86 0x21fc2e380348853) (w 0x8c012857b04ce 0xaac2ff8681004e 0x3fc0a284910636 0xec32d860d0852))) (q (q (w 0x21cc3de800d10f2 0x64c0ca878f10fa 0x52c0b5816702de 0x140eb81b31862) (w 0x89c6c740238d02 0x89c62e40259062 0x28cc51386590cbe 0x25a4412478f8d02)) (q (w 0x363e519865892d3 0x8e011878f0009 0x1e3e0898b11167d 0x379e26d84850a85) (w 0x1b043a687610356 0x1e441af87130e36 0x1e3c3de88790a02 0x12440a5828f0636)))) (q (q (q (w 0x6cc0b3816f032a 0x379c16341959af2 0x1c6c0bd874d0ec2 0x1e44147835f0e26) (w 0x20a42808225063a 0xd140a5816702de 0x1edc40e83450f76 0x8c16f8135032a)) (q (w 0xcf2011c1d70366 0x170450941358da2 0x17142a384a70cbe 0x21461186c10eb6) (w 0x1a040d988d91a7e 0x20dc0eb87d7000a 0x39142ee8023110e 0x80c2e388ee8047))) (q (q (w 0x4644b082db006a 0x6563408a3f001a 0x108c4838c350851 0x10d421d8485095a) (w 0x136c2a1854506ee 0x283c3ad8335160a 0x191436186c1005e 0x9fc68b433d8a02)) (q (w 0x3fc01a8883192e 0x1a040d681ab0106 0x6521bbc2a10296 0xa840a582fb067a) (w 0x6cc37982fb06ee 0x464006419585f6 0x5ac0b7819505b2 0x1a0417d8a3f03ae))))) (q (q (q (q (w 0x196c09b8d78832b 0x35e209bc68105f6 0x4de09b8d8501f2 0x140ca833d97f2) (w 0x344416d41958046 0x28fc0b5800d0232 0xbec0ca833d0d02 0x244a0cac0050046)) (q (w 0xb6c01a82030b8e 0x5ac006811912c2 0x10a634082fb147e 0xcf22eec0831321) (w 0x1401181950852 0x6562da859e8047 0x17fc2d1433d984a 0x1a0419e865b0853))) (q (q (w 0x3a415584ed0636 0x120c46280e902ee 0x292219ec0050046 0x16d618e8ddd09da) (w 0x176a368c3371009 0x16d22edc66d0aaa 0x2eac5aa45b5844a 0x12a42e084130cb6)) (q (w 0x203440284a7095a 0x1d6c19b84b30a86 0x1b0401787a7139a 0x2cfc53b86c30d8a) (w 0x16d2336c6810226 0x83c727433d867a 0xd741ad8191056e 0x246215bc327031e)))) (q (q (q (w 0x2e942dd803504de 0xc74193835d0472 0x87413780348b6b 0x1724115886c8f23) (w 0x6ac2428bca8f77 0x2bac38986c10e9a 0x12163fe8879165e 0x30e410585d91801)) (q (w 0xf7c6da84b30ff2 0x202419a84ad160a 0xd7c1ad8543101a 0x2734389875b15d6) (w 0x1b0450787a70d2a 0x2cfc53b86c30d8a 0x21b652384850226 0x16ec18e87911021))) (q (q (w 0xd6c3118269064e 0x1c4c3038aeb06be 0x2cfc3c786c1051e 0x22c63e47918d02) (w 0x6b40c88545021a 0x1b0435d87610356 0x12a438987150e36 0x2cbc575800f095a)) (q (w 0x3443a8513066e 0x21f441d88730ffa 0x13ac0b887911107 0x19142f7886d02e6) (w 0x285440444eb8296 0x1b04507871315d6 0x12144368b3f0d86 0xc9c2484485948e)))))) (q (q (q (q (q (w 0x2cfc360871306b6 0x5cc0b888830556 0x52c32284eb090a 0x2464692891289d7) (w 0x8dc01a826f03f2 0x9a4193831d043a 0x1c4c6da835f06b6 0x1b14360828f0d2a)) (q (w 0x13ac4438b3f0f1e 0x140d9833d05be 0x7e601181e30296 0x363a113c227144d) (w 0xe742a1433d8d02 0x19a43d687611466 0x2e5c340833d0c1a 0xcf641b87f7066e))) (q (q (w 0xc07982bd079d 0xdfc35186af00de 0x6442a283e70e46 0x1c6c35d8761031e) (w 0x2bac25684a90e2a 0xcdc19e82df165e 0x20b441b87f7172e 0x78c04e81f91046)) (q (w 0x1409181b30296 0x1a4c63f40038046 0x1b0c3d386650aaa 0x150c253865b0c1a) (w 0x1be34086c10eb6 0x2b3414782cb03ce 0xb8434a89cd0966 0x2cfc24286c505ca)))) (q (q (q (w 0x3ce52381130c8a 0xd42e38a0d101d 0xbc6118079153e 0x7e619083270482) (w 0x1bc34a82e5058d 0x8940fc406f8d8a 0xb94170868c83f3 0x1a1432d860d079e)) (q (w 0xd4723808d094e 0x308c03c82bd99ce 0xbc47688451176 0xcdc0a7814d02a6) (w 0x3cc523868103f2 0x31fc1728de083f3 0x1d843d282c70cd2 0x1e2c3c487b10e02))) (q (q (w 0x196c30686b70bee 0x202421d8745094e 0x200c40687f91026 0x1a0415e433d8d02) (w 0xcdc0178c2300f2 0x23b442288bb057b 0xcf40a7814d02a6 0x291c07981f90226)) (q (w 0x7e6673803481e7 0x308c19ec0790122 0x44c19a806f073b 0x1be3fc8803051e) (w 0x2014037802f0739 0x210446782bc80df 0x339c01a8091116e 0x5340178c2300f2))))) (q (q (q (q (w 0x19b40378337029e 0x196c30685da80df 0x150c25384ad0952 0x1c4c3ad84b306ba) (w 0x1b1436087a7139a 0x167215ec6810d86 0x1bc566439d8482 0x22c0478164890b)) (q (w 0xd41428a4289d7 0x17042e4880f1022 0x101c2a345db8b8a 0xa142ca8d248cdb) (w 0x203c408803519b6 0x17142e085c903e6 0x201436286950596 0x2cfc2758c228b2b))) (q (q (w 0x31407684f70b2a 0x2b34155828f0012 0x44c34083070906 0x20143fc880309a6) (w 0x121428988050bb6 0x78c00181b301e6 0x2202079c0050046 0x17142e0887f15fa)) (q (w 0x1ff419b851310ea 0x140d980f3090b 0x1c4c29e40f38046 0xa3c08982c702f6) (w 0x15ac4a0888089d7 0x1c6c3b085450822 0x1ff4289853d95d6 0x3cc16f8acd09d6)))) (q (q (q (w 0xc01181b303c6 0x234457e88d281e7 0x289a2b5c5c70b86 0x1fdc19b89ed15fa) (w 0x17242b545958366 0x8c2ca80048ad7 0x144c3fb45db81e6 0x8c07985db0d47)) (q (w 0x90411c8d2481e7 0xc8448989190bb7 0x23643dd85c50b82 0x333c19e88d88d6f) (w 0x12b420b8aee8e47 0x3cc35b47918716 0x312a001c0050006 0x129c3a8865b0f0e))) (q (q (w 0x3ce21d89a709b6 0x1a040ff8d751a2d 0x344b08e429027 0x21b63408a3f100a) (w 0xc6c409856b0069 0x1e416c82db0542 0xbc0d581ad01fe 0x144c0a5868105f6)) (q (w 0x14dc0b9886d066e 0x390a436c2fb0906 0x14dc41281731ade 0x6cc24181e310da) (w 0x27f2436c68105f6 0x220e3408a3f12c2 0x120400680411b01 0xbec51f865b1b0a))))))) (q (q (q (q (q (q (w 0x220c72148c58d02 0xc9c19b8321100a 0x8a440982669107 0x25840068813812a) (w 0x6cc2b58907806a 0x285634082fb147e 0x172472b89610069 0x144c4028681147e)) (q (w 0x120c44181e3142a 0x21b64368acf05f6 0x31a42e385c31425 0x204c4d38035094e) (w 0x52c47a81770876 0xd2409c2a1123a 0x23144b084a71cb6 0x28fc4098173001a))) (q (q (w 0x20dc0a5868105f6 0xc7408c8c749027 0x220e3408a3f05b2 0x163c509c28b0b75) (w 0x317416d86590406 0x231408c84cd0996 0x204c5238173001a 0x1a0417d8a3f0542)) (q (w 0x117425682b69027 0x16d452385450a86 0x5cc35d87130eb6 0x6ac00686c30d82) (w 0x220c07f81190632 0xbec51f81b305b2 0x214448588c70d02 0x20dc0f1814b102e)))) (q (q (q (w 0x6cc0f1881310da 0x54c07942b790da 0xadc35b40f38d02 0x14011800310da) (w 0x8e11281948007 0x22bc61c85a517e5 0xf7c20884270876 0x136c2a18dc3079a)) (q (w 0x1e9c3ad84dd14ee 0x1b0c3608501141e 0x52c0b781ab114e 0x65645088ab0c8a) (w 0x1e40418ce710ad 0xade43882df199e 0x22bc2a385871671 0x17142e0875b115a))) (q (q (w 0x10740428c230d82 0x1a0414782b71146 0x1f044388113032a 0x28ba15bc8b51042) (w 0x65415b83250456 0x20843e088710226 0x6560d981d7116a 0x78a15bcce7145d)) (q (w 0x12b44db4319832a 0xce421a83df041a 0x2f2c26e82cb0a86 0x283c34a875b005e) (w 0x1b0c36286c105be 0x54c3d08a770f1e 0x22ba19cc1130a26 0x170451780971aea))))) (q (q (q (q (w 0xc6c0748173001a 0x2bc57644359146 0xadc45688af015a 0x2b645185c50b82) (w 0xa3c19c88a7086a 0x228441f88ab0366 0x2bb215bc8b51002 0x22b419cc8af050a)) (q (w 0x29dc2e285c10822 0x10d40a58c72886b 0x6cc15b88a3145e 0x44c45a88010a26) (w 0x65418c82b79042 0x656001800510e2 0x4dc0a58b9f06ed 0x6cc15088b10876))) (q (q (w 0x5ac6bc431985f6 0xb640958119001a 0x4ae34082fb147e 0x4ac45a85010631) (w 0x229c0b781368633 0x78c410812b0632 0xc3e08195000a 0x344b08a2e8257)) (q (w 0x4de34082fb147e 0x229c09b81730159 0xa3c15088b101e6 0x144c41082fb0366) (w 0x2b645a81d71002 0x6ac0348d7f005d 0x3fc08c814b001a 0x6cc05682d9159a)))) (q (q (q (w 0x208434082fb147e 0x22d40eb88010a26 0x1400181950256 0x1a634a8e0e8007) (w 0x15e4133802d1595 0x161c11581f30cbe 0xd447c88fb0596 0x17242e285c10d2a)) (q (w 0x308c57486c505be 0x120c14788cd010a 0x44c3e586810366 0x1772056c87b1056) (w 0xc9c28b80f384da 0x14dc0b78325063e 0x20ac0f18113015a 0x22a400281b30906))) (q (q (w 0x2b600187cb10f6 0x2e445e5843b11f9 0x35d2095c6c3141e 0xa1411585ed015e) (w 0x170447c88fb0b0e 0x4ac3d041378b8a 0x1a0452388eb146e 0x2332095c80b1202)) (q (w 0x4de6e48035026e 0x2b60018005015a 0x258400689ff1c81 0x28fc0018dc9006a) (w 0x2b4340800505f6 0x3724483419583c6 0x1a0417d8a3f0542 0x1e9c52386688633)))))) (q (q (q (q (q (w 0x34361860d02e6 0x4640a581ab0cb6 0xb6456680ff0262 0xbec51f81b30632) (w 0x202c19b882b0d02 0x65448088a903ae 0xe05680050006 0x161c36087811851)) (q (w 0x234446985131846 0x171c2e1880510ea 0x21c72c86810b92 0x1a43624005806a) (w 0xc841b2826280d3 0x4c603c8c22815b 0x6cc00282fd1ab9 0x97a002c1dd03b2))) (q (q (w 0x281c01a4195862a 0xcfc41289ed0b92 0x1617e80050633 0x1f143ad85131c35) (w 0x1724360880511b2 0x21c64183659846 0x150c25787d486ef 0x1bdc05644359c36)) (q (w 0x308c59f80790296 0x2b60d987650d96 0x16d640a8d411889 0x144c48f8d3f1889) (w 0x2b1221ac4350b6a 0x21d45a3814b0456 0x1d9405686cb0f7a 0x6cc1bb8035086a)))) (q (q (q (w 0x2b600281dd03b2 0x20c40128a571065 0x26c41418ccc804b 0x20d435184af004a) (w 0x140568837067e 0x106c3e8400583b2 0x2b12012caa70f8a 0x92056c3a90462)) (q (w 0x2b21bbc54508ae 0x9ec01a445785ee 0xc5c0d68be1010e 0x1d9436584570296) (w 0xdde0ee81b306ee 0x201422bcd5d1c85 0xbdc0ec83770a26 0xd44f489ba86ef))) (q (q (w 0x17142e487bb1226 0xbdc4fc837711b2 0xd21bbc003000a 0x23422dac0831aba) (w 0x1bde2e485dd8b8e 0x52c0564781806a 0x262a2dac5b5035a 0x19243e780350a92)) (q (w 0x12bc2e285c90bea 0x1f543e287d319f2 0x1b2c3d889370b6a 0x10d43b2875b0ebe) (w 0x16d6150828f0d02 0x52c01a89fd0649 0x1b2c0d781ab010e 0xb6407f84350eca))))) (q (q (q (q (w 0x54c56e47bb8d02 0xb6408c87ba8fa7 0x7640d983770b6a 0x1a0417b8a3f03ba) (w 0xbdc18c8003000a 0x23ea18cc003000a 0x65450343778b82 0x23320cac8fb0506)) (q (w 0x65401a45b58b8a 0xb2c0f985c90b82 0x21461186c50d2a 0x21ec08987cb119a) (w 0x7e20cac28f1056 0x333c0a58079010e 0xa3c0ca82df0f1e 0xc920cac87b1056))) (q (q (w 0x23ec11582831b22 0x23342e485c1006a 0x10cc50888f88f77 0x4ac1938dcd1ba2) (w 0x1eec08989010d02 0x10ec1938dcc9027 0x240408988eb0256 0x21ec40988fd0f76)) (q (w 0x77418c81951056 0x4ae0d9800303b2 0x65409583630921 0xc18c81dd0366) (w 0xbdc22b88cc8257 0xc18c812b06c7 0x6640cb8b5c8007 0xc6600181e30257)))) (q (q (q (w 0x1be222bc4230e41 0x247c08984af05d2 0xada37cc8b5110e 0x1be0eb81b300de) (w 0x6cc037848510e1 0x14bc27184fb03ae 0x1adc001831903ae 0xc640eb852f09c6)) (q (w 0x392c40a406f8006 0x341c29784e30d7e 0xc037831903ae 0x1a2c59a42b78366) (w 0x75c68382b7006a 0xa3c03786f90632 0x1be0d9800309f6 0x65c190830712d1))) (q (q (w 0x165215bc1e30332 0xc27d82b703ae 0x1bc15bc821106e 0x9a470b8034890b) (w 0x75c1af87b71c7e 0x2cbc3b287f70e3a 0x20d425782e90a86 0x20dc410881d090a)) (q (w 0xc27d81b300de 0x6640cb831e80df 0x14bc2718acc890b 0xc0378485890a) (w 0x333c19e88a280df 0x1ff219ec28f09d6 0xcf619e88710a7a 0x138c19e8723110d))))))))) (q (q (q (q (q (q (q (q (w 0xa3c18c81d70a5e 0xb7c00184fb0366 0xc66001848500de 0x347c20889411061) (w 0x209438d87610a8a 0x4ac0f187f715d6 0xb7c18c88371042 0xc27d81b300de)) (q (w 0xc6623e8d8480df 0x1bca19ec12b0005 0x75c03781b3003e 0x11dc0118532803f) (w 0xc6434082fb0cb6 0xcf429784e100de 0x4bc21f40238006 0xcf40f1806f0366))) (q (q (w 0x169c575412f8046 0x22cc48f8815066e 0x6cc09782df042e 0xc19e81e309f6) (w 0x8e00184850046 0x7c3fb412f856e 0x2f1c326833705be 0x1d743af87a7126e)) (q (w 0x20d453384af0a86 0x6cc1508833025e 0x208441b806f09f6 0xc24280030046) (w 0xbdc27180ac803f 0x7c0ec80050a5e 0x4dc0f140058006 0x1f2a00fc33d000a)))) (q (q (q (w 0x6cc430855b03ae 0x2cdc0064023800a 0x14bc271851480df 0x7c47f80230256) (w 0x7e00180050366 0xc7a011c3630329 0x14bc2718023067e 0x1400f81d903ba)) (q (w 0x232a001c1b30006 0x150c2a38501083a 0x11dc1e284d0800b 0x393200fc65b0cb2) (w 0x170c4694023843a 0x1f7a097c5c90257 0x1f8a09bca6d18e2 0x1f6a0caca6d155e))) (q (q (w 0xade2418da90212 0x30c218cc2251995 0x2440d7433d82de 0x2e0a21fc10706c7) (w 0x140c56d44858d02 0xb7c52544eb8f42 0x1456136871d0dd2 0x20c229ec5ab122d)) (q (w 0x1f4a2adc5c30b56 0x13ec5f545958a06 0x169e33b867b0c1a 0x58425b84bb08ad) (w 0x1d840d685430a8a 0x1c6c087810b0d82 0x20c5418dcf0e26 0x14941a48e2e88af))))) (q (q (q (q (w 0x33ba345c1e3182a 0x161c2d585e5016e 0x17242e3812f11a2 0x1ade4e78c22816f) (w 0xc7a35fc34716b9 0x1a2a374c67b09c6 0xc2418537016e 0xd1c6dd468b806a)) (q (w 0x170c2d588d28de7 0xd1c6ac46f98b92 0x1f5417487bc8e47 0x1eee37c80348f43) (w 0xba425783470b4d 0x6cc2e4887511ae 0x169e51780350f76 0xd6c19385ab0dd1))) (q (q (w 0x9bc36088fb0e26 0x2ba45188c23051e 0x21ec36480910226 0x169c41588a9119a) (w 0xc0d9868b1bba 0xf642cf426f806a 0xa843798cd08b4f 0x1bce1a386e9863e)) (q (w 0x138c3ddc6f90cf5 0xa8437c8cd08fa7 0xd1c01a87d3063e 0x9bc6ee868b0006) (w 0x1ba42718bd88007 0x18b4300849084df 0x11401384a108e6 0x196c4c681450792)))) (q (q (q (w 0x2edc34085370992 0x5ac0b381930a6e 0x1160f1816f068a 0x10c0a280dd01f9) (w 0x120407e41938706 0xcdc2b540dd81ba 0xf2646c88a3100a 0x25246b284290555)) (q (w 0x159c2504429863a 0x2cc05885eb0b1e 0x75c3408193028a 0x16740bb80eb022e) (w 0x10a4524824100d6 0x196c0eb80dd044a 0x1a0429b84c9131a 0xbc0d640b1808a))) (q (q (w 0x201c19b85130122 0x229446488e9104e 0x75c058853511ba 0xc0d9814b008a) (w 0x14043e44045806a 0x11461840b18fae 0x12045c4404583c6 0x3762e483c88167)) (q (w 0x64e0eb80350366 0x24419b8b991511 0x22a447588cd1016 0x18340c989011056) (w 0x14dc52384c90cb6 0x75c01a81b30d02 0xf2629a8de88327 0xd400180450326)))))) (q (q (q (q (q (w 0x199430b8544808b 0x2d3c3d387610c1a 0x234c38a871b11a2 0x14042e18a4b0b8e) (w 0xecc46c88a30f8a 0xd429b8e430327 0x10a429a8dea8853 0xd400181b31b92)) (q (w 0x4ee022813b05be 0x52c2088bc311c5 0x1d840d685451a3e 0x2bac389871b0d82) (w 0x209c40385130122 0x10a645288c911d2 0x2f4300c06302ed 0x14d452380dc8c2f))) (q (q (w 0x37601a81b30852 0x28dc048886715d5 0x22a4466880b0a6a 0x37446e89011056) (w 0x11416f813b03ae 0x11601a80030366 0x140406ec2e908ad 0x22dc42088cf0f8a)) (q (w 0x209443a88a311ae 0x37242e483b311b2 0x4ee1e481b30a6e 0x53c08784130e41) (w 0x6b40d78545029a 0x12dc25d86c10ec2 0x144c59787130e36 0x2774403809115d6)))) (q (q (q (w 0x21dc474882711ce 0x237c42188a51192 0x42c025414d9172 0x1b040d681ab011a) (w 0xba40a98aeb0e26 0x235c45b8841100a 0x236441288751146 0x14d452385c90766)) (q (w 0x291c2e8404b829a 0x2404466880b0a6a 0x4ec0eb804b11ba 0xc0d98123008a) (w 0x65c35f4045806a 0x12e1a486f90cf6 0x4ee02281e3006a 0x1f1406e84fb0f75))) (q (q (w 0x235c45b8841119e 0xecc41288751146 0x23441458d2481bb 0x5362e386f9025e) (w 0x1a9433d414f8b92 0x1444286872a8793 0x19ec3ab8cd08853 0x115e2e386f911a2)) (q (w 0x390c1a385d18a6a 0x4ec0a78deb0d17 0x1160018035008a 0x30bc07c8dd9040d) (w 0x1a0408e82db0992 0x12c6c2413b85f6 0x13240f1865b0276 0xbec00188c9138e))))) (q (q (q (q (w 0x390c01a8681008a 0xe0018dea8097 0x30bc2b7845b0941 0x2cc0a28041040e) (w 0x2634150865b05b6 0x14d44e384c9023a 0x28fc02581d70006 0x12e022868105f6)) (q (w 0x4ee150854d1c61 0x17cc19a80d90531 0x235430789a10bea 0x171c46881ed0276) (w 0x236446b82bf060e 0x108c4f586d50de2 0x142a284b70976 0x140428a87650f16))) (q (q (w 0xecc41288d904da 0x235c45b88cf0f8a 0xd42e480870a6a 0xd2002c0351b92) (w 0x141a485c90ba2 0x78c02580450366 0x1651780350006 0x9443d786cb1511)) (q (w 0x4ec46a89a3178e 0x236419b85c711a2 0x235c1d98825100a 0x172406cc535148e) (w 0x15be1a38456840f 0xd40d9868b040d 0x75c02280030096 0x3ca001ca2f000a)))) (q (q (q (w 0x2c32002c32d0226 0x156c418882f0a3a 0xd72022c5c30b8e 0x1c1438983110496) (w 0x2362025c6c30d82 0x21d444687c5000a 0x34b42ba85c9000b 0xc9c07942078366)) (q (w 0x21d43e2867b0226 0x147629285c90df2 0x15d40d9853703c6 0x81c022855b840e) (w 0x2f02022c003006a 0x6bc36082bd0e26 0x44c0488513066e 0x223440f889f0ffe))) (q (q (w 0x144c2b5420790de 0xaf62e488d9100a 0x6cc05b82071452 0xd46e481d7006a) (w 0x1160018575008a 0x20ac2578d431505 0x6cc04388350f6e 0x15d401a855b103a)) (q (w 0x2232022c0450006 0x12c57f40b78b92 0x201419588051982 0x320c08980b70b92) (w 0x75c69682078aea 0xc01a81b3008a 0x2dc01a4045945e 0x15ae02581ac8ab7))))))) (q (q (q (q (q (q (w 0xbc147896b15fd 0x16dc1ea8bf68ba3 0x132c612862d0a42 0x161c5798c691692) (w 0x171c09788d11842 0xd429b82fb0b92 0x5644024045808a 0xd4466844cb9196)) (q (w 0x1c0c12a83108b6f 0x94412a8c8c8d17 0xcb40b1804b12de 0x6b46438a208d7f) (w 0x1c6c08886c10ec2 0xcb465980f30e26 0x1eee2928bd68dd3 0x21c3e286e911b2))) (q (q (w 0x2dc29b81b303c6 0x12bc4678841116e 0x11401a85c911ae 0x29ba022c0030aea) (w 0x12c0d6825104aa 0x75c4028cc10656 0x2dc0d985c9008a 0x234a022c003006a)) (q (w 0x154c32447d39c3e 0x1146e448138aae 0x11651789b1006a 0x2e6a430c739115d) (w 0x16ac2cf8e1f17f6 0x23543c28b2290db 0x286c2a486c30c1a 0x23446cd8971169e)))) (q (q (q (w 0x171c09788750766 0x21c26486810b92 0x12840198cb49107 0x263432d82db1036) (w 0x220c08e82fb138e 0xce01a86810992 0x1be433d87570b6d 0x25c402588d9064e)) (q (w 0xecc46881630d7e 0x21c29a85c90b8e 0x6cc05b80330b6f 0x1140f18003006a) (w 0x236240dc0351b92 0x17241d986bf029a 0xd7412483109107 0x3882124c71b0e12))) (q (q (w 0x150c23480c707ce 0x63c0c8892f0a8a 0x92435e86970ec2 0x132c402832b0a06) (w 0x22dc42088cf0766 0x14d404680910112 0x63e2e483b2818f 0x2014025c32b0095)) (q (w 0x31e29a80c71b32 0x2dc0c781630b92 0x11400180350366 0xd46e4881b03ae) (w 0xe51780351a5a 0x19ea022c5870cbd 0x44c43c40b789f6 0xcf429b419191b6))))) (q (q (q (q (w 0x1c9c25485428493 0x7c421184270852 0xccc17280a90d26 0x1b040798dcf0eb6) (w 0x21d4611826d0226 0x233c04387c5100a 0x71c46488b71082 0x2532054c249006a)) (q (w 0x2d242538c5d1866 0x30842c38af30cbe 0x1a042e3812f11a2 0xd428a876505f6) (w 0x1be456340f3838e 0x2a94360871306ba 0x13ec4a684270852 0x235c70d8435095e))) (q (q (w 0x9b428a876501e6 0x233c04387c5100a 0x2a446488b71082 0x2a60e380350492) (w 0x36d2079c77f0cc9 0x28c4362824f0d2a 0x9260e381131846 0x387a199c9c51b69)) (q (w 0x89461343e78516 0xa2c52d44699972 0xcce199835e8997 0x93c37e4515838e) (w 0x71c0d78a310d8a 0xaf419b88d8849f 0xcf40a682bd900a 0x94412b85148d7b)))) (q (q (q (w 0x1af446b82e90492 0x14dc43a88c9038e 0x37b2124c0a9006a 0x88c19045158d02) (w 0x240bb46fd868e 0x11ec5c44177800e 0x4642428147027e 0xd1c137447b8082)) (q (w 0x11ec17d88d7042e 0x9be0b986ee842f 0x71c05486bd0a6d 0x1bf4637447b806a) (w 0x28fc006847b11ae 0xcf410b826f0d02 0x71c05482491192 0x236223dc5370006))) (q (q (w 0x235c25786f3165e 0x9bc23d82df05f6 0x232419e8805042e 0xc05482490a6e) (w 0x8d40cd40a9838e 0x270a10bc3450642 0x24e211ac2f10c36 0x390c05442499bc2)) (q (w 0x9be340898e8153 0xcf65fd8b9b0bd5 0x160e380050069 0x2f22122c3270489) (w 0x23442c3847b8516 0xd42e38005025e 0x21ba002c0a90aea 0x53428e448582c6)))))) (q (q (q (q (q (w 0x15d40e380350a6e 0x672002c0050152 0x163432f414d80ee 0x14763408c25070e) (w 0x1bda002ce430009 0x129c0978c690b0e 0xd404387c50dd2 0x233c42088b7038e)) (q (w 0x177235ec8d9111a 0x5b40b4800d0a2a 0x4ac01a45dd85f6 0x147c07c819c8257) (w 0xbec28e812a8dd3 0x8e42dd812a8a3b 0x1ba428e85230342 0x1af401a80750bba))) (q (q (w 0x2a42ba80030a6e 0x19ea001c00505f6 0x161a885290b7a 0xc095c7bb0a6d) (w 0x71c15e40039c86 0x6b215ec0350b92 0x223466088050096 0x21c025c1c70b92)) (q (w 0xc15e814f006a 0x198a001c0a9006a 0x21d446c88d7095e 0x15d401a81c70b92) (w 0x71c01a82070256 0xabc2f8830c8257 0x193c324848b06aa 0x1c1449b89cd1026)))) (q (q (q (w 0x71c0d786c30d8a 0x71c2b5414f895e 0x81c3458712840f 0x24e2157c1c706ba) (w 0x123404683a7190e 0x1c4c3a089bf1322 0xd7438d8761129a 0x392215ec32d038e)) (q (w 0xeb41ac451d85e2 0x1a3c64389390a3a 0x1d844a682bd0222 0xabc38d815f02b6) (w 0x12bc0e3835d137e 0xe4424642bd865a 0x53c3628585139a 0x1a3c3b68111035e))) (q (q (w 0x170c0e38c8f0d9a 0x94413584af0b8e 0x57c0ad82350496 0xcb415e8251040e) (w 0x53e25782bf038e 0xc9c1958c9f0cf5 0x13ec5eb8cc0846b 0x22340e389bf055e)) (q (w 0x12a125c0350b92 0x9a412883c906a2 0x236437c82350496 0x233c46b84af029e) (w 0x4bc44688b71082 0x14dc2ba80350b92 0xe05480030256 0x179c0c9823908d1))))) (q (q (q (q (w 0xb7c17d85af08f6 0x1a042648587131a 0x17242e388d1025e 0xf7c02c404b806a) (w 0x180c21984d909b6 0x183430788d50a9a 0x151425d84b701e6 0x22dc34085010a86)) (q (w 0x1e9c389874d119e 0x16638d87610e2a 0x183468487390c95 0x235c06e86770e96) (w 0x16446c86f9068e 0x4bc2e18717126e 0x235c2e388d10766 0x382c2a240a98b92))) (q (q (w 0x1d6c25d84b709ba 0x1b0c3608e2d141e 0x3784647815d035a 0x9ac0e38501066a) (w 0x1be468487d281bb 0x93c08780dd11b2 0x9a412887c51326 0xd6c1af8a4b064e)) (q (w 0x71c43a82e90152 0x22dc1d9812f0b86 0x171c46888cf1082 0x32054c5c911ae) (w 0xd7c16f8a3f0a2a 0x36446c8b3700b2 0x170c29a868108ae 0x235c2e388d10766)))) (q (q (q (w 0x236206cc0350b92 0xc9c1ae80590ade 0x170c29a81c701b2 0x235c2e388d10766) (w 0x17d206cc0350b92 0x3742a580010532 0x322c378860f06aa 0x37613586cd0eda)) (q (w 0xb7c3d2869b138d 0x7b406e835b0cd2 0x2354645860f0daa 0x4ec28080591912) (w 0x364128856f11b2 0x12c46b80a9057e 0x22dc42088cf11a2 0x17242e185c70766))) (q (q (w 0xc29a81c7006a 0x1c1d1404b860e 0xca02cc3db0942 0x172444688d71106) (w 0x12c00181c7006a 0x4bc37c8bee8067 0x94415740a991a2 0x16da06cc163040e)) (q (w 0x23640e385c70152 0xc9c32281c7018e 0xcb401a818f02c6 0x12c019855b0b92) (w 0x156a019c0350006 0xd40c7803301b2 0xe6e580030096 0x196a019c0730175)))))))) (q (q (q (q (q (w 0xf6c2cf404b9b0a 0x14d400282250b66 0x2a63ab867a800b 0xe82001c0031361) (w 0x2a446840c78d02 0x2a62e485c70df2 0x193a06cc5ad16b5 0x205206ec2e9095e)) (q (w 0xba446b40f39a2a 0x73c402412b90ea 0x241446089b68277 0x8fc0ce414f9096) (w 0x64e119859c831f 0x1a043018e1d0c09 0x166c1f8867a840f 0xb2a11acb6f0326))) (q (q (w 0x10cc27b423f851e 0xe0018a2e8497 0x64c127c4e10cf5 0xe3c60441938b36) (w 0x13f427f83d30e6a 0xa6621d84db09be 0x179a157c1bb1001 0x64c11a42bd8482)) (q (w 0x8d62e088ae8327 0x356a1acc1bb0ffd 0x5440d6438f869a 0x20946eb87c48723) (w 0x2440dd8d988743 0x224446588291012 0x22642bf889c87a7 0x267c5444457912e)))) (q (q (q (w 0x7143da44698a06 0x2a241e944f78376 0x147669a88368a2b 0x1eda2a5c1dd0e19) (w 0x207a27bc4f71592 0x22622b5c88d0122 0x8e41b6456f8b82 0x2bfa2bfc00306e2)) (q (w 0xcf452445b78376 0x1c2c2f5433d8b5e 0x145628a87fe8b77 0xd3446a8b250ced) (w 0x16ac0c985490a9a 0xf947024193911a 0x19ac2a2854308ce 0x236419885130cd2))) (q (q (w 0x1e143d3875b0326 0x23440d686c30d82 0x20944028cc10f8a 0x223445b88cf10ea) (w 0x17242e185c7025e 0x77404381d90366 0x372400180350afe 0x2fec6854193806a)) (q (w 0x7741b3886d1c3e 0x5a1b3c5ab143e 0x201446a81bb0526 0x22dc119834b141a) (w 0x24a1f2c8cf1082 0x21c1b284690766 0x6cc0ec81dd100a 0x17ac20883e506de))))) (q (q (q (w 0x236446882890b5e 0x171c4468875104a 0xbf41b380350b92 0xd46e480030326) (w 0xd9609780348327 0x7143e241938326 0x7641b74367904a 0x28ea234c34107cb)) (q (w 0x309c6b2857f98f2 0x16f619f82250b5e 0x16bc276857f184d 0x16f419f8b67044a) (w 0x11a623483a905fa 0x11a22bfc1ad1a59 0x4bc0c980030512 0x8e419e4193806a))) (w 0x11a60db880a867b 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,122608432824473),(2,9335056922223987368074),(11,20771215915279992755492794126762762269),(15,75264709168094750700929176),(17,102816082436238),(18,131951059804241),(23,5821668117791996939387748397580320),(25,62870046285209169762017416),(26,1425454),(27,139104597450940),(29,14564114486),(34,9187586566722344911032),(35,128103306305670),(37,5111783788616692920817081547940019),(38,1121530463943147702),(39,480499473145944359174848778923432426545168),(44,40878426364402150031720384583534444694),(47,6494024117452704669832),(50,96768768655499),(52,1292624905967648790),(54,2515266406971510306941989988876316),(55,846779544820138118),(67,9664061455),(73,117660227911766),(84,1139544311018782767),(86,106115422945434),(88,9298140877039728304144),(89,134702188167317),(90,916177787583101432530488442964),(91,139104060145757),(99,8523413698179507732623),(105,846853145309220565352855535686),(108,132504909906065),(109,65289816507427531120648328),(110,113643491624268673533354039),(115,116009685147786),(120,16616891588724640790009755555990806549),(121,9150404801458388541468),(125,66498742345056558871937164),(129,7896044221049846505558),(146,124259445063818),(149,1116992768381034553),(151,1966127),(152,10552181672741024563231),(154,307039355139028688265290203164),(155,1116992773347090489),(157,702614873418768417),(166,66498483964537087903039633),(167,72539681625894416395173928),(174,122407096840658888262115334),(178,1825580289944514897476308764278790),(186,102265051635847),(187,119857237680263),(188,119859250954395),(189,3383607),(199,8117418660733243310228),(200,8043744286519219970071),(201,122607761735833),(202,1116998270905163831),(211,626472924476854018960980017339),(222,79167052046361),(245,282270278373146871828672757766),(246,23757373539),(248,1819509228529057826),(250,11437526291494759424041),(252,102814673125422),(253,10847144907794660253702),(259,9003105606939492958390),(266,103366643802259),(267,842261101785858196),(269,163830319898634),(271,8965941876972687024262),(275,1990686),(282,131954280882240),(287,1396214294466838550),(290,1062946280492335165),(292,20771215915288153484462613428554760226),(293,990912328102002771),(294,3288653839),(295,9335115473419337556156),(301,103366643802266),(311,9335174031209878143154),(332,258939178936375123683495602908291778752929865773694982),(333,36272091640008663909163026),(334,11289920815357093109778),(343,7084252339176946802719),(347,819738700904062999),(350,132506721951920),(352,132506319544525),(353,139104395952245),(375,11806208973589042167833),(388,16510574807),(396,16175087803),(409,215421213946507966182341214239),(412,616563962704912443743230885952),(413,14905428604010761609222),(414,16174784656),(427,792729752825061391),(428,6862891410292029530143),(433,10551893420373096783894),(434,1966254),(435,79171347398689),(441,1108012517094400166),(443,16106913871),(446,133606166700245),(447,14794739153262386675778),(455,1139547061408899265),(456,10551803340134145040398),(459,12027736546106405347334),(462,15168151722),(464,86443509174609665346363424),(468,106115422945456),(473,122609975640142),(475,931039717331005828323848421448),(477,74357129256082150528745622),(478,1094502817254269129),(479,1094495120404390089),(480,1121531561172869304),(484,9335137998564299866288),(487,37783211921949166198521888),(488,560806112327559904653583697038207839625245),(489,86446239720617422464172079),(498,869298093987963033),(499,139104395853969),(502,9298248970029465772060),(505,1085497817962438868),(527,79172421288017),(532,123314123386407213708361757),(533,132505379938449),(536,8006850813222590808208),(538,871585959133831136440144814112),(543,86441406191725022686732313),(544,7505328435577908255056601729613842),(545,12470512453668838203410),(555,931005871798895159290219675704),(556,4908892835657731691631724427624587),(564,702614320642777105),(573,16175136913),(578,6863008500583537827867),(579,132502896590990),(584,12617998514),(585,106113610784913),(586,8117414157133615882380),(597,122408203798455938494070850),(601,188022327369750),(607,1139547611231649980),(613,8892267480221964443790),(619,1139516821147566234),(626,29319845722928921511723030),(627,66800641758581733673107611),(629,240187873930778806523334483997),(635,85771571437601),(642,16107618358),(643,792729752825897095),(650,47524322875165184820519540624801914894),(651,12550758446),(652,2028478672963555933725056765018140),(653,29319808829428677921341469),(654,138548935098401),(663,138553297944732),(664,12987016787981636993041),(670,1139547061072363632),(671,1085473625686147217),(677,1085473625417654417),(680,15838961803),(685,12483674170),(688,16980345009),(693,102258474082319),(695,131953878229050),(698,117660630597718),(699,12987070831177367224400),(703,1288055334098911246),(704,4464580488031405129753),(705,309517654212968340240143351840),(706,13282160193960348811304),(712,9150670557827942711496),(713,9150693078025170075814),(714,29319808829410534100279318),(723,129757070311563),(724,200118633341004),(730,843872),(731,10551974491763392094230),(733,126039408962314107372666940),(735,11843327642267988451354),(741,1819515828954578990),(744,186346393814499681735162989566560314140203801949495325),(747,931027628072796158036596424736),(749,136905372786877),(751,12654903332112488210463),(752,29319808829436374502596625),(768,981870491076804751),(776,13872496542212319518776),(779,4422080329850899015947756206391432),(782,13724918087124272185396),(783,1010270902270517682980363075634),(788,1117027414004564156),(808,136905372786864),(809,114852565094406981989965883),(810,139104597450845),(822,12986944725439192760335),(823,11806479192865622130720),(824,134706416558269),(831,1139544861982654621),(834,14351864145614343323654),(835,13651153631026661179442),(836,14499438098204019736582),(838,1747451634491129890),(839,14942159955973048975366),(840,15089733908562725388294),(841,1842027226665910306),(842,3449143),(843,3514655),(844,3547451),(847,3285257),(849,702630267856855070),(850,9335137998564434337968),(851,1582191371073917348503010435743750),(852,3481873),(853,3547409),(857,3514649),(858,3547417),(859,12654858277971051143182),(860,9076883581533171556518),(861,3416349),(863,37782289463144991374442527),(864,3383583),(867,9335137998563024797872),(868,1116998272918749241),(869,3547423),(870,1769969632627982370),(871,102816082411559),(872,702630266581557309),(873,14499591248083033849922),(874,3187043),(875,212523165492200682788326650029407069528578917757329434),(876,3186983),(879,10884029409635961733186),(880,30225064158938620204695562),(882,3350827),(883,3383599),(884,66196547657538609962229900),(886,277328793864097632645758074896),(887,986391133134340230),(888,3186995),(890,6493974576207536177288),(891,1884207),(892,16980484143),(894,139100771532939),(896,3547447),(897,3383611),(898,3416379),(903,9150404784419448447030),(904,3579064710499651502097),(910,3547457),(911,1715924790516842528),(912,2028448957264014187361744988487686),(913,139104395952315),(914,9150454358654328373400),(915,14942313105852063088706),(916,3579060201952221806617),(917,15052993570294320398402),(919,106394364519677170971017248),(920,136349643120727),(921,16980541628),(923,3383631),(925,3187027),(928,3383639),(930,284755528881373903497283764246),(931,3514711),(933,1085497268072161425),(934,3383643),(935,2842911),(937,3514715),(939,1094504467327066330),(940,837771247530205330),(944,3514721),(945,11806208973589243494429),(947,1085489020191482032),(951,69521167552049472674644102),(954,26599578080260235488075790),(955,8523395679932774531207),(956,13873000950870357991512),(958,1562766664964194318),(960,1884334),(961,135797739929686),(962,3416435),(963,3449203),(967,26296202859679909463449626),(968,3579060206902842753046),(970,16309346506),(971,1121529913381937353),(972,1418702609883824188),(973,37783211944482009621430304),(976,9150404794861318774800),(977,1108019114164330709),(979,3416445),(980,136353804386393),(981,8117436675131752792212),(984,3383667),(989,16980336797),(1006,9076892583234062663827),(1021,8966117539901095518355),(1033,206716307021912),(1052,846779546028187787),(1065,74357904041853441945976966),(1066,10551785325185745502233),(1072,9334989355580159500352),(1073,9187586568370605449369),(1074,9187586566722411757744),(1075,1445673074652561422),(1077,8929066404872709161106),(1165,1085481871956377754),(1168,1884273),(1169,14832836817),(1170,2629919),(1171,1445673074652561430),(1172,1117019161626460249),(1173,1292568831210160160),(1174,1117024659184681049),(1175,10551947470165694996502),(1176,29319698112935438443741216),(1177,1292568830941724704),(1178,102816283074587),(1179,3449209),(1180,123315045737123898500644930),(1181,1445722008624889912),(1182,36574286156377732283760672),(1183,837722313356206107),(1185,119311441690777),(1186,26599578134303431016497166),(1187,3088737),(1188,103366643761299),(1189,36574286124865180886564896),(1190,12986944725439260139551),(1191,2892063),(1192,309521584070535900715809177632),(1193,3088695),(1194,96768768483467),(1195,1080943081916342302),(1196,1107986123713880115),(1197,132506990543037),(1198,1589837196700614712),(1199,102816082608270),(1201,103366643761179),(1202,8855419025868775497821),(1203,8855139778499468304443),(1206,74357129229054504644845703),(1207,10551947470165694996494),(1209,12886081569),(1210,1094477525801844870),(1211,34458075451054643992657938),(1212,11437526296992653131814),(1213,11806479192865622130736),(1214,129754184671371),(1215,16174669963),(1216,10551974489564368805902),(1217,16980541611),(1218,2629947),(1219,309514328670813196232205615135),(1220,139104396050640),(1224,19647258394216945615552526),(1225,1085494517279621265),(1226,3121505),(1227,15503966423),(1228,69292378566044232683695664049798209567),(1229,2892097),(1230,1445708812874547232),(1231,1292586425543950368),(1233,309521584070549411513952895005),(1234,120407060603014),(1235,29319845736440270149648410),(1236,13023919262985399754778),(1237,2580767),(1238,707150362641645626),(1239,102814874558598),(1241,29319845686888028321480733),(1242,36574286156395326617550880),(1244,139102986444960),(1245,1040432131049119914),(1246,1094495120471548102),(1247,29319845722916825407553568),(1248,36574286156372784414244886),(1249,36574286084320138514333728),(1250,2629943),(1252,1414228693312036890),(1253,2810167),(1254,3449175),(1255,2810143),(1256,26599578080260235488083990),(1257,3088727),(1258,2547999),(1259,1292563332980850710),(1260,124256626532491),(1261,139101174358176),(1262,9150548936445525671993),(1263,9076838516396282732694),(1264,139103053766856),(1265,1117010367546597430),(1266,2892119),(1267,75263602133733207933354120),(1269,14315123807345938333762),(1270,1966110),(1271,9076798001594171072659),(1272,16107700288),(1273,16309272759),(1274,846779546028261515),(1275,1139547611231617208),(1276,106115422945458),(1277,1139516821147631770),(1280,74357129247075501364920467),(1281,102816149790886),(1282,129755929600175),(1283,1085473625686343855),(1284,2580791),(1285,12765583798204147130397),(1286,133606502359210),(1287,3416411),(1289,136905372631185),(1291,1139547611231748312),(1292,9187528005075795230806),(1294,132504104698016),(1295,139104395731104),(1297,5801318858520820594658659476439071),(1298,1040432130981970062),(1299,1884190),(1300,1134992872366907451),(1301,8486340029205837258813),(1302,12885426223),(1303,12886327360),(1304,19647110820264355939139598),(1305,16712015902),(1306,15436791894),(1307,981870487116439579),(1308,8296213655892576140887563882840074),(1309,1117025214578606256),(1310,1035930179346415643),(1312,132505715417264),(1314,76473634974199130816659657),(1315,138553096110173),(1316,1654973),(1317,11806208971939372072977),(1318,3039553),(1319,9335174027361318961352),(1320,2332704912893443004169322554933270),(1321,3039543),(1322,135797337276502),(1324,102816149790862),(1326,19647258443769736931311642),(1327,136355885326525),(1328,247607957051741242705001398278),(1329,1693488165703065656),(1330,13872496542762679066649),(1331,1135043453391888414),(1332,1697920838911410258),(1333,11437499272096421175318),(1335,19647258443765338347929626),(1336,4464548965583463874585),(1337,135797739798606),(1338,3121467),(1340,6272586602632224104499),(1341,124256223715467),(1342,15167873163),(1343,1085497266260017296),(1344,15167774859),(1345,96718529974000387191210001),(1346,139104396001450),(1347,96216797241383),(1348,10551947455322220896270),(1349,18136064262251954405949466),(1350,139104597450972),(1351,864757652734271518),(1352,13651108582383788974135),(1353,16712130787),(1354,16577749175),(1355,1139543212715114672),(1356,139104395927756),(1357,139102986403957),(1358,8191345281055680061587),(1359,12685009038),(1360,11585073225236054728730),(1361,1085497268072218825),(1362,8296213655892576140887563882962958),(1363,131947905556497),(1364,9076892585982506090630),(1365,1135040155125456974),(1366,1693481561116835896),(1368,1094495120404332698),(1369,7084252354570109820987),(1370,121510599164104),(1371,121510196502728),(1372,76171514222288910174322900),(1373,13872496542762007986201),(1374,136356019740883),(1375,75264709168105197135397064),(1376,9150454358654328242328),(1377,1094477526070542490),(1378,106115422830746),(1383,133603213631642),(1384,8966117539351138853014),(1385,106114684551325),(1386,74357904041855093361516698),(1387,9076798001593970139286),(1388,6715398548333900587023),(1389,1292586425544015904),(1391,999919527894032538),(1392,10551929440923711389721),(1393,139104395690160),(1394,309504657042854804172140847118),(1395,16980541660),(1396,16926990841650492131688462),(1397,11806479192865420607517),(1398,1121528813870252208),(1399,29319698144468883111936022),(1400,869298094524833945),(1401,1121530463808970936),(1402,7626978365443625745080110658355225),(1403,1085489020795486384),(1404,1292586425275514912),(1405,29319698112917294823981070),(1407,10551803340134145040406),(1408,8191340768109532520602),(1409,7933050323380293140618),(1410,12765709902292852490266),(1411,963853889651286094),(1412,139104597450813),(1413,93696068076206599713513494),(1414,1121528814205984976),(1415,102815746965565),(1416,1292563883072307222),(1417,16926990841650492131721238),(1418,29319698112917294823981078),(1419,26599578080272879938953242),(1420,1094477526070411403),(1421,12987052816778052313120),(1422,1873550777474809888),(1423,15906652362),(1424,609136020532996765652469596294),(1427,1589839395724034140),(1428,74357129233564151586283658),(1429,74357535124988017478656210),(1430,96768433111086),(1431,37782510927659966457446429),(1432,869295894964674705),(1433,9076798002144061571207),(1437,29319845686869884500393998),(1438,73148203431966121018425546),(1439,10551929453568162258970),(1440,52177188911508635928551162068634927163),(1441,9076635854963142344819),(1442,74357461319975881103687815),(1443,10551893412126692425745),(1444,1094502268303753416),(1445,9076843046387410714824),(1446,15503081502),(1447,1121530463808970968),(1448,1139547611231781084),(1449,1711502556964552764),(1451,12765561280205473407007),(1452,76171477328801312108347602),(1455,1085497267736756395),(1456,616568496988527867829474181320),(1457,1121502421899804825),(1458,999919527893885067),(1459,12953542810),(1460,73148535482366097423524041),(1461,11437373169657520209951),(1462,1139544312226996437),(1463,129757540466892),(1464,1697892797673570336),(1465,36573843362462369485094944),(1466,106114683740217),(1467,869297544366366874),(1468,132506990280809),(1469,4990044759108075033841701747089430),(1470,1117025214578606255),(1471,16309346526),(1472,1121529913046352050),(1474,85221816000646),(1475,1121530462130938039),(1477,1441249191900184608),(1478,36573843362462369216593952),(1479,596758433233301074223644999712),(1480,8458373944670886119360754182750234),(1481,1108019665059864627),(1482,1139540462862344379),(1483,68725718106141),(1485,114912589840528),(1486,1094507216106086601),(1487,1292583676697788442),(1488,16174940336),(1489,284744042757759830836367278102),(1490,792729753094414482),(1491,1139543212044271820),(1492,15503966391),(1493,33853944789823832900304962),(1494,1139543212379734217),(1495,277330306866276256178634031138),(1496,11806479192865622065184),(1497,121510733349021),(1498,710650428004830577800832614425),(1499,968358042658816138),(1500,32946106614362808659296262),(1501,1878069771875745852),(1502,106115422879904),(1503,132504104689824),(1506,76171514204273961841959128),(1507,14020088512500852293692),(1508,16175136944),(1510,103366643630131),(1511,9076798001593969664135),(1512,132506990485703),(1513,9335169527061367455956),(1514,129757540491469),(1515,16980344989),(1517,12986944727638820380743),(1518,74357461288468278045524118),(1519,139104395952285),(1520,1121502422705299632),(1521,37782916796576829731733536),(1522,37782916796570231252451357),(1523,9076843046387410452654),(1524,74357866968201516813566098),(1525,36574286124867380446691360),(1526,139103053611165),(1527,76473450484245341574242449),(1528,102266796662923),(1530,11806461196059701379097),(1533,132506990485680),(1534,16711999710),(1535,4990071992580751785762063203352722),(1536,33853944789819433242918946),(1537,9076883578784056942790),(1538,1085495067505336465),(1539,98416425255046),(1541,9298276039463368556754),(1542,139104395591710),(1543,1139544311555875029),(1544,133606233923782),(1545,9076843046386672410790),(1547,9076838516946374099119),(1548,136903762043084),(1549,76171514222288910778302665),(1550,995415378108162204),(1551,123616834470152191827386402),(1553,10551929453568162258958),(1554,136903761952921),(1555,1089974476467519658),(1557,3579060207452397232153),(1558,74357904041848494076903570),(1563,121510599155912),(1565,1094495118525128843),(1566,9187586567821520969938),(1567,86441553801713007995387935),(1568,102816149790735),(1569,156546838408199490898281799097936335093792),(1570,12987052816778589241376),(1571,74357424408490929508499590),(1572,1544798451580682290),(1574,9335169527061703000269),(1575,12618090910408166268950),(1576,12618090910408166268998),(1577,309521584070535900715876286496),(1578,76473745677193667248193745),(1579,16926990841650492131713038),(1580,8892375600151817486536),(1581,76473745654662473696542925),(1582,138554908754137),(1583,76171514222288910174331064),(1584,16711925943),(1585,37783211944479808718897181),(1586,37783211994024354570240032),(1587,12765561280206010277917),(1588,1121523865061097655),(1589,846779546028163211),(1590,819708462857895969),(1593,102816284008602),(1595,309514329630138468605683433504),(1596,133606166577322),(1597,14020088505352482938909),(1600,609136020754375711680917299334),(1601,12214255663),(1602,1094498968963571890),(1603,123615100291544634567647238),(1604,11806479223652350337056),(1606,37781330205425513064038426),(1607,122105197422654854925770786),(1608,15436529718),(1609,73450582456316567458594962),(1610,8929066404873044705419),(1611,1040432681274695830),(1612,74357461319984127709397126),(1613,11806208973588706598929),(1614,6272586602631016144947),(1616,117570471193471488694116358),(1617,1040449725651321031),(1618,9335151499467107565724),(1619,111829918476942290041921591),(1620,11437499272096421175334),(1621,9076847545038497456278),(1622,1445686270402904102),(1623,11806461178467179749408),(1624,1108012517093924999),(1627,846779546095444138),(1628,1139547611231740086),(1629,15168282794),(1630,12617969311018801094687),(1631,16174891183),(1632,102265051004955),(1633,1080966175620202523),(1634,1966176),(1635,12987070831177165439005),(1636,131953609793590),(1637,16175087786),(1638,103366643810479),(1639,26296202859679909463449614),(1640,1139547061408858300),(1641,15168053418),(1642,1085463728873496722),(1643,9076622340865188372615),(1644,9298276041113441419442),(1645,9076838540038198575238),(1646,1108019114567065766),(1647,1139543759182545066),(1648,11745411214),(1649,1139547061341700271),(1650,16980394159),(1651,102816082509966),(1652,1134992874514653275),(1653,9150566928848098377817),(1654,837755298839748666),(1655,139104396050608),(1656,16309272791),(1657,12986944725439192760337),(1658,37782510941183411468107802),(1659,1135026963334570077),(1661,1139547611231781052),(1662,1017933375103950986),(1663,9076838540035648512135),(1664,96217066512527),(1665,100059182276625),(1666,86441553765684210439553055),(1668,1139540462124204220),(1670,16174891178),(1671,15906332847),(1673,16175087791),(1676,999920078253432971),(1677,117112015749264),(1678,130307631538351),(1679,12987016787981905813536),(1680,65289410570967669760229521),(1681,1139516821147680944),(1682,1121528814205984944),(1683,609136020754362200885390655622),(1684,136355549880537),(1685,1558349381093777434),(1686,385054),(1687,133606166700233),(1688,1117028513717321907),(1689,16980484126),(1690,1134992876326101023),(1691,609139646203506830684535799943),(1692,37783211921949165929889821),(1693,999919527893614685),(1694,128106460790951),(1695,1134986279256858705),(1696,702640713217220636),(1698,11806208971938969419793),(1699,119860794843274),(1700,1585315452715008030),(1701,9298276025712023183453),(1702,6863017558367844614290),(1703,792729752087707787),(1704,11812593830),(1705,103372086783084842814472214),(1706,8357145076113027251948350610014240),(1707,136355616964783),(1709,1139547061408899260),(1711,138554908754131),(1712,9298249016208954138736),(1713,819684821075894287),(1714,8043694750228364476572),(1715,1099011914909573335),(1716,8966117539351138852999),(1717,133056746537130),(1718,1099011913835569335),(1720,940909694565930982537530409020),(1721,12550643851),(1722,1085463728873414798),(1723,102815746990234),(1725,1094478076094898346),(1726,842270998262898835),(1729,1107986675684991111),(1731,824254950485901447),(1732,9076838516946374115503),(1733,999919524135018579),(1734,309521584070576447957808676896),(1736,8080516174183870578843),(1737,1004423126850265222),(1738,8523413698176957669511),(1739,981870484633411611),(1742,132504104698040),(1743,139104395731128),(1744,1085484072456224913),(1745,96768767647783),(1746,117570471175457090184601610),(1747,139104932995265),(1748,963870386016215063),(1749,85768014356507),(1750,963872585039691799),(1751,12987052816778924785689),(1752,9150620988537844391975),(1753,9076892579385503334550),(1754,11437373169657520111647),(1755,14020088509750865256508),(1756,10588822941716789379103),(1758,52780920479773),(1759,139104529899703),(1760,103915594268838),(1762,11806208974138932191257),(1763,1654961),(1764,786479),(1765,1425504),(1767,19647110815760756311769105),(1769,869298093920878737),(1770,106115489857681),(1771,86441553675605619815735313),(1773,117660629778465),(1775,122408351372412926619615298),(1776,123617277192009961460531234),(1777,124259512172683),(1778,14362222678),(1781,14362722390),(1783,10847144909444330348550),(1784,10847144907794660253719),(1785,15089981642828732096546),(1786,1288112508703596570),(1787,3763586205428801142818),(1788,1328616869145673762),(1789,117659623874646),(1790,963823652342865937),(1792,7895909093815544946774),(1793,10551893420373096783898),(1795,8195009592078595286579741532160034),(1796,7895909072372517560347),(1798,126456052375695),(1800,96768768655375),(1801,1418650926796947470),(1802,18136064199188363872485390),(1807,139104395854000),(1809,279803768724115271212572344337),(1810,139104395591837),(1811,963870386016665623),(1812,1108019114499711142),(1813,8744747586220979339412),(1817,94907170881825260075106343),(1821,13651113095329869389874),(1822,1116958680366063631),(1825,1425487),(1830,96218677125262),(1833,10469367836),(1834,15906332826)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2548191 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x64c17b854b0679 0x367401a812f0006 0xe001819305ee 0x4ba0c9ce09111d) (w 0x13aa001c0350006 0xcfc6ea42f78376 0x5c19885d0867b 0x2304408889909d7)) (q (w 0x1a0448c884b120a 0x211445d84ea8b7b 0x224440488f511da 0x7043f144eb8d02) (w 0x74c3ed45d1838e 0x34143ed41d3838e 0x17763f387eb0fc2 0x7140e082870f65))) (q (q (w 0x7040dd87d88cc7 0x1f6c0e487f68d17 0x106c57c468b8d16 0x64e0c98e028d37) (w 0x1af63f384bd11ad 0xa246ad83c90151 0x4bc37c8da7069a 0xf260ed8dd48153)) (q (w 0x1bce47981631139 0x1eca385c4bd1139 0x1af420e87d5097a 0x28ba386c5430a8a) (w 0x1eda054c2470152 0xf2405847358792 0x134c2a38543083a 0x1ce628088d88163)))) (q (q (q (w 0xe84360875b0a86 0x1db62e4888d0792 0x1dfe3fa84bd123d 0x1db43e9c5c90d79) (w 0x1db617c82470006 0x145640f856b0a29 0x23644208dd7009d 0x17241bc8805104a)) (q (w 0x177428a8dab134e 0xc2a187650d96 0x13e2698a47048e 0x1f4a2eec70b0fc1) (w 0x13e02782470006 0x2322385c2f90eda 0x1db62e483b38766 0x41c1e48087035d))) (q (q (w 0x1b2c2e488250fce 0xa245d047d38eca 0x151c20883c9004a 0x91c001876d0fa6) (w 0x14d4675476d8e16 0x64c41347d38f52 0x64e1d983d30a6a 0x291c29a8e0111d1)) (q (w 0x1d94365819287a7 0x2b821e9c3d30a86 0x209440dc7e71982 0x1d9436585c910db) (w 0x91c00187d307a6 0x220e289881487a7 0x2316402851311b1 0x23f62a188c78b92))))) (q (q (q (q (w 0x1c2c3e9876d07a6 0x1c2e17c82470006 0x7240e887350fed 0x6cc1b786630fb6) (w 0x91c001870b0393 0x150c2808d3e8cc7 0xa24097470b8a8e 0x1f2429a87c68e6b)) (q (w 0x33ca3b6c3b3083a 0x1cd41b547c98962 0x2042331c6630e6b 0x347a483c9190a26) (w 0x20dc41288310d46 0x13ae52384ea9283 0x1dfa4b0c0250a8d 0x246a386c70d0a02))) (q (q (w 0x10d429b816f0512 0xbe44b0876d0906 0x247a3b6c5470822 0xf2446348839106) (w 0xc3e985430eda 0x1cd417c8663048e 0x1c36386870a8edb 0x33a428080b111b1)) (q (w 0x11c30b40b18a86 0x8dc12181771292 0x104460285eb1caa 0x347c2a2892d050e) (w 0x2c41e486bd19d2 0xc3b684d30e1a 0x1cd417c8663048e 0x2d9c0a5857e808f)))) (q (q (q (w 0x198c02387650d96 0xeca058c3c9010e 0x6ac04887e7020e 0x52c69683c9835a) (w 0x1b2c123800316ce 0x15fe33180470eca 0x343230bca891ca5 0x13741e6812f044a)) (q (w 0x185c048880502a6 0x2c42bf8d2d19d2 0x1d943ad874d0d96 0xc0e48663008e) (w 0x23142a14047848e 0xc29a85c9160e 0x1cba058c4eb048e 0x2c441b89410d46))) (q (q (w 0x1f640a887e08163 0x34b41e4881b087e 0x2c43b286cb0326 0x8e41a582470006) (w 0x1a42058c0470482 0x1cac044808d01a2 0x12e44b780170b6e 0x22dc4468805005e)) (q (w 0x236446787e71082 0x25042de8d1f0842 0x151420883ab0bd6 0x33a412380030a86) (w 0x14546d58d2a805f 0x1d943ad86cb0e9a 0x2c42698ce9005e 0xc9c1a582390482)))))) (q (q (q (q (q (w 0x1f4c47e402f808e 0x13c123800307a6 0x11c017804f8696 0x13a017c047067e) (w 0x11c01782f9067e 0xbc1a5868a805f 0xbe02382470006 0x11e0e281d10fb5)) (q (w 0x11c3db81c10f65 0x13e25887ee808f 0x91c054802f145d 0x140456d892e805f) (w 0x171c5d488d08153 0x2a446540b18b92 0x76c29f40a9911a 0xd4c01780b08327))) (q (q (w 0x313c4e7892e8163 0x243c2808c428393 0x23bc4898849117e 0x6ac0488cc083a3) (w 0x76c08143c9835e 0x236435e80a88207 0xf4e1fa852a8153 0x32210c1db0925)) (q (w 0x232a249c11f0242 0x232a1d0c88d0742 0x6ac048856b02c6 0xd3439944b9835e) (w 0xd342d9862909d7 0x15ae0a988908a2b 0xcc46c6457f8ffe 0x350230bc5130b7b)))) (q (q (q (w 0x238a314cd3f0a26 0xdba331c7f10962 0x287215ec289057a 0x14d46b4470d8696) (w 0xade15f82b68e67 0xe3a081c1030ae9 0x18ec6d9438f9b4e 0x166b980048e6b)) (q (w 0x30023b6c5551755 0x70c6e745558aaa 0x206e31f8bdc8fa7 0xc8200bc1bb002d) (w 0x18e430144e789ce 0x190460b48c78a9a 0x16560dd859491fb 0x346a48dc1cf165d))) (q (q (w 0xb45ff492d8706 0x5bc5bb4941979e 0x25a60838afe92c3 0x2042168c2d10639) (w 0x37224b5c831036a 0xa7c00649718162 0x19040ff85929317 0x223c2578892931b)) (q (w 0x24342e288d2911f 0x26865d4898f9242 0xd414185af1475 0x26865d489711342) (w 0x23622dac5b511f1 0x144c1f649b18b8a 0x1f3a4dbc66b0cce 0x27a604289c78b8a))))) (q (q (q (q (w 0x13dc3e584691055 0x27f613d8ad288d3 0x1fbc4078969105d 0x23a24ffc8e1112e) (w 0x3522508c901095e 0x1e743658761035e 0x6d44054a158f3e 0x287632186829437)) (q (w 0xc4a510c50111dd 0x8841314a3f8436 0xc3c5c98c669487 0x13ba52bc7030e9a) (w 0x54418744ef889e 0x244a536c33114b7 0x25c401a49b19362 0xc9c10c830c92e3))) (q (q (w 0x10a403d869094ef 0x238c25788fa955f 0x223c44e4ac7922e 0x36ac6cb88289593) (w 0x2b361a68dd49597 0x245a569c1c50a61 0x47c5004adb8b82 0x2b760ff8d509403)) (q (w 0x17462e881d31041 0x1dba22cc3d908b1 0x20c23b7c29f023e 0x1c7c6db4afd838e) (w 0x3b45f4471f8a02 0x106c4514b2385ba 0x2cbe2818744964b 0x1be18f829f00dd)))) (q (q (q (w 0x139259ac98b063d 0x13e427a843309f6 0xabe157882089cb 0x12bc2ba8643093d) (w 0x38c0064b37894e 0x2d561168de29673 0x66a5adc4470c0d 0xa7c1924b5d83ae)) (q (w 0x24dc2eb4b778456 0x175e3b2875f0e3a 0x151c2ec85d51719 0x190c62345d78bae) (w 0x73c0e387f69707 0x71c41242af855e 0x14942794b899146 0x22b40e3882e971b))) (q (q (w 0x2e661a48b34905f 0x1f7631e82a30fb9 0x23525d0c1c71069 0x11bc6934bab8726) (w 0x332a237c45b0706 0x153c4c78bc1845e 0x17144654b199632 0x2546ba4bc391de)) (q (w 0x1dbe3b7800c9797 0x310c5cc8503101d 0x238448784af03a2 0x171c2e48849117e) (w 0x2e6658c80350ede 0x2e645eccb770019 0x217a5ccc9f31632 0x2f645cc88ef0b8e))))))) (q (q (q (q (q (q (w 0x2eac487485f9632 0x311a58ccc4f091a 0xbcc6a2446f88de 0x21040b182989733) (w 0xa662e2888d11aa 0x225c0e885e10f9d 0x2c6451381110532 0x1d043a689371026)) (q (w 0x12bc385875b0ebe 0x6ba0e8c0490aea 0x1d9405486cb13d2 0x1af2054c70b144e) (w 0x47405489290b8a 0x744321846f01fe 0x1e041168a851796 0x217c4c789a10a9e))) (q (q (w 0x171444640a98016 0x17143f341d1912e 0x2a64f980a88533 0x11be54282331ab5) (w 0x183c2f0c32d0e3d 0x1574324470b9226 0x1d7c3a0893718a2 0x183c28085430eb6)) (q (w 0x12bc44b889b113e 0x2aac2f088a29253 0x12bc2f0c5c511b2 0x217c4d085751252) (w 0x27a438588ac93d3 0x26842ba8929095e 0x171446a470b90be 0x1c2e385885f921e)))) (q (q (q (w 0x16ac2cd8c4d07b5 0x27a41f883da93d3 0x2a438585ab0b36 0x244a054c54f131e) (w 0x287405445e18bc2 0x1c2e2e288a28153 0x27cc05449e9915a 0x31ac59a40a99786)) (q (w 0x2ddc22c8bd8943b 0x28063218a0088b3 0x1162352c6730d49 0x2a43c086830c86) (w 0x169427d8c6488b3 0x24e258cc59b09ea 0x11341c383a50d26 0x233c45b8841001a))) (q (q (w 0x29a41db4b358b8a 0x377c3b4877103da 0x342268387074a 0x10cc59a88bf1206) (w 0xcb46c6860f0b9a 0xbc41798d3b03a2 0x7441968d8d18a6 0xb043078b1907b2)) (q (w 0x26c44f4854f10be 0x26844c780a908b2 0x28045aa800c874b 0xe9425384af0aea) (w 0x153c05489a10f02 0x2af454643a588b2 0x263c1d2868309e6 0xcac188485f8152))))) (q (q (q (q (w 0x29a64518cc1100a 0x22b45158a3d0621 0x8640e88a690b8a 0x150c3b28699150a) (w 0x12bc42f84fb0a4a 0xe9434186430aea 0x263c4d0854f08b2 0x2002054c9f30152)) (q (w 0x1dba1d2c8b50a26 0x33d222cca7d19fa 0x310c470476f8876 0x212445f88ef121e) (w 0x23d242fc5c70b92 0x169419384dd136e 0x168c2ce8949079a 0x1e9c42f80350456))) (q (q (w 0x150c3ad875d0e9a 0x52c006816719ee 0x2a2242fc54f14fa 0x8ac13186c100f2) (w 0x209c01a826907a2 0x237c40385c71346 0x238447288431172 0x12ec46d89af114a)) (q (w 0x116442f8a11095e 0xf46054854f1342 0xf4222cc4af1b19 0x153c0548a7d0dde) (w 0x153c53e80a887a3 0x22c43b788b49087 0xc3c17989768edf 0x1d9438e869906b6)))) (q (q (q (w 0x150c6c685570c36 0x178419685010e3e 0x3140a589290ede 0x3415f8bc30aea) (w 0x2a44d083d11086 0x3407580e31706 0x5f22f0c0a91086 0x178459c8b3701d6)) (q (w 0xf4405489a11086 0x20041d285bc8bc3 0x16f644488b1116a 0x20123b7c33718c5) (w 0x1dbe3b7880f0b8a 0x226c1798977002d 0x246c461884d1066 0x155c1f6861b0c1e))) (q (q (w 0x5a42de89b10ede 0x153c53e800d018a 0x15d4500800c85e7 0x29f417984a7095e) (w 0x268415f83d10bc2 0x153c237854f0152 0x3ac30540a9931e 0x27cc05442f381d2)) (q (w 0xf463d1852a8153 0x2684054870b105d 0xfb40e38a2687db 0x10c6d040a98152) (w 0x25402f86e9017e 0x17e1428bcb00e6 0xfb6382832d1331 0x1c241ad8959061d)))))) (q (q (q (q (q (w 0x244a045578e36 0x178611483248b7b 0x320230dc62516b5 0x2a7208fc643023e) (w 0x29342f9470b88a2 0xade15b8e268edf 0xf3a419c95314d5 0x38a2421c3370c1e)) (q (w 0x328c4de484d83e6 0x226e0ca887090bf 0xb601680290945 0x1ed2458c0850f69) (w 0x136a461c1c30372 0x2143eb48db82c6 0xf4e49683d291bf 0x11c3f681bd1055))) (q (q (w 0x23965c488cc808f 0x1f12494c1c7114d 0x250646688a303aa 0x2d5a494c9291051) (w 0x249a4acc96f0e9e 0x2e42493cdc5020a 0xe0c29549779392 0x24a447549a18702)) (q (w 0x15341fd83d09253 0x16ec3ae43d18eae 0x107463b854504d2 0xcb441588250f6e) (w 0x1a644e486068b77 0x14ac3d7847108fa 0x13ec2d283fb0cd6 0x1c5438189768cd7)))) (q (q (q (w 0x17ac1348bb10e26 0xf4c2dd81630cd6 0x2d1a1e9c32d09f6 0x35c22ddc41d133e) (w 0xfd43b3497785be 0x19ac3ae872e8ecf 0x58c27d832d07da 0x2f0c0e383d3050a)) (q (w 0x1bdc2da803513d2 0xf4e31d83d1144e 0x19ae1a581930f79 0x1cbe1fa83fb0b21) (w 0x2c43aecd570069 0xfc46e387668163 0x240728b209347 0xa9c5c380b0936f))) (q (q (w 0x11c423e8607136e 0xd414187670a56 0x18ec1e886f70b6a 0x2c618383d31342) (w 0x18ec1e885c51225 0x2c605883d391b2 0x2c431d83d1131d 0x244e31d83d08163)) (q (w 0x268647885c11195 0x26623acc0e50eb1 0x170448c49998e0a 0x2c724e4c8d9137b) (w 0x209447283ed87da 0x18ec27d88cd1146 0x289c41783ec9403 0x28044f485c50b6a))))) (q (q (q (q (w 0x2f0c253863b09f6 0x27f21f6c9130162 0xa0c3c0491383b2 0xf441f6898f15ee) (w 0xf4c058863b1246 0xe6e1cd896c8163 0xabc4548dbd1015 0xfb6142826487a7)) (q (w 0x2fea4b6c2851325 0x45c0a04a01850a 0x16ac5fd4a2b81ee 0xfec607852c949b) (w 0x3072534c7570a9a 0x106c4184a898702 0xbc43464abd904a 0x2c42d987569633))) (q (q (w 0x263c37b875c8eaf 0x16ac50047578eae 0x329455b8a488ebb 0x280623886211512) (w 0x28045f6858d131d 0x188432b8bfd1656 0x280605887570c76 0x9be24c875904dd)) (q (w 0x29241f88ab700b1 0x29a455f85ab19f6 0x16631d86211512 0x2fb42c6858b131d) (w 0x195c500826f00b2 0x18ec3ab862113ee 0xa9a02cc0b1060e 0x374c023426f936e)))) (q (q (q (w 0xa2452644998366 0x26de6d5830e8eb3 0x374a3acc75917d9 0x18842754a0183b6) (w 0x4ee09d88a2956f 0x1cbe5448a690e5d 0x263a4b3c967115d 0x2e4c26d4b1d992e)) (q (w 0x1d9434c8dab136e 0x295a4dbc75b0e9a 0xfc45244a5782b2 0x188423b852d194a) (w 0x2fb402c87570162 0x2c402c8757098a 0x2c636888d880b3 0x6660cb819904b5))) (q (q (w 0x207a283c2010a0d 0x1b464448893038e 0x15ee1cf82010af5 0xd6c1348327196d) (w 0xfec1f88a048eaf 0x2c866ab898e940b 0xa940cc8cd5042d 0x11c423f847d0c0e)) (q (w 0x18ec1158a050a56 0xf440e8852f0f02 0xf444c780590c76 0x1cbc2b741998c76) (w 0x85e02c8199111a 0x11c430d847704dd 0x2a2453482170a5a 0x15ba10bc1990c76)))))))) (q (q (q (q (q (q (q (w 0xa137c88d173a 0x10742ee87bf0eba 0x1c6c3b085450a86 0x224c526826906be) (w 0xb14426845687a3 0x9cc09a82b10576 0x1c0449b835f06b6 0x347c3b2875f0e3a)) (q (w 0x207c0e383d11132 0x85c0bf8bed19e2 0x18ec27d888905d2 0x223441e81990cc2) (w 0x224c44e886f112a 0x29a40e8413580b2 0x15ba10bc0590332 0x66409a82170eb2))) (q (q (w 0x74209ac059111a 0x66402c81351972 0xac65348198826b 0x72e3fb81cb0f6d) (w 0x16ac2c883471a11 0xd7a15dc1991512 0xaec4c743d18eae 0x233215dc2b1026a)) (q (w 0x73c47d413b8276 0x2e8447f44579022 0x14ae636887a88ff 0xaec09a800519e1) (w 0x9ec65b40058332 0x14be1a1822b0577 0x15be31083471949 0x11dc55f8347006d)))) (q (q (q (w 0x18ec1588a890ade 0x6640028621026a 0x149c2d981a68563 0x4d400282b10a52) (w 0x28c441240058332 0x16413741359146 0x16410b8bed03a2 0x36fc00240598332)) (q (w 0x72a002c0590332 0x2aac46b40599186 0xc3c53a8bc68333 0x102c2008b3a834f) (w 0x6b420385448397 0x1d543a686cb0eb6 0x29720e5c1cb09ba 0x325c16e82df051e))) (q (q (w 0xa4133421783fe 0x9be14f82d3001a 0xd2158c0291b0d 0xadc40e452784c6) (w 0x273c24742b79b52 0x21d466788248a53 0x3834131456f9192 0x2140d7459184be)) (q (w 0x8ac6b285a28bbb 0x16f601485bc8b47 0x354230dcd5f169d 0x219c64d472f84fa) (w 0x13fc2a2475782a2 0x14d408f47598826 0x1d760b78d76823f 0xd8a426c7610a8d))))) (q (q (q (q (w 0x35c390469b8d36 0x32439040d788c2 0x9040d0446b88d6 0x219e2dc895a8e43) (w 0x2bb2313c627169d 0x6aa461cb0d047a 0x32608081270192 0x4b407c842b0175)) (q (w 0x24542e088d48203 0x50449180c2825b 0x28161fb859e92b7 0x32f252ec00b1a9d) (w 0x8e41274a239446 0x35f2127c5b31b8e 0x153c53d4a69853e 0x29ee01788a894eb))) (q (q (w 0x14da555c60f1575 0x80c5a24abf82e2 0x14a40d842038d02 0x2cd65cd8a489657) (w 0xe241c9857911f1 0x5443c74b3b8d02 0x272c2464b458526 0x1d3e3a784de969f)) (q (w 0x121a431c63710c5 0xa4c44c44878442 0x4de09b889a96b7 0xd244dc2931515) (w 0x2c1ed4a8b92be 0x17440df88a887b7 0x1d8405b854496ef 0x9fc42d8a4b0e36)))) (q (q (q (w 0x10443e288cd1282 0x230c50985db1a4a 0xb7c31388a30b72 0x202a05bc633008a) (w 0x189e45488930ec6 0x27824a0c5ab1a11 0x195e32b86750b1a 0x284e37b8d1310b5)) (q (w 0x1512525c27f1999 0x4ec4468411136e 0x232c466834710ce 0x195c19384fb0cfe) (w 0x188467d8b510b1a 0x16ac549854f142e 0x2de05b8a13016e 0x15ca09dc1bf124d))) (q (q (w 0x228a2b9cb4b0772 0x41c24546578256 0xa4c43a467f896a 0x26de2a6898e924f) (w 0x2b8250bc2211c99 0x1b2c1ad8935037e 0x4d249ac1bf0e3a 0x97c08381bf04d2)) (q (w 0x7fc45187e700f2 0x209417c82fb144a 0xb3432f4b4b85be 0x2e0e340858b06e6) (w 0x17721cec2210739 0x21525c3c7d9020e 0xd045004b8982a6 0xa0c19f8cb69403)))))) (q (q (q (q (q (w 0x15a412f4b918456 0x2f222f1c5e31727 0x8ac13f825f0ad2 0x25c02080c09737) (w 0x201c0dd88dc9743 0x6cc19e8103104e 0x37f446e41039bb6 0x150a081c1030f8e)) (q (w 0x3dc0ce4bab8a02 0x87419f82ba9793 0x2c9e5938baa8577 0x28325e5c5db1495) (w 0x30944fb4bdd847a 0x2fce07682aa97d3 0x8c411e8cfb184d 0x2fe611583d097ef))) (q (q (w 0x2eba5ffc41b0a8d 0x344c4714baf8426 0x24ec5754c019bca 0x191408188a513ba) (w 0x30045cd854e9277 0x2e6e6f288e30126 0x1794134857d1279 0x3174022493d8bd6)) (q (w 0x2e6c6f54c0195e6 0xc5bf8a3a9737 0x292c1448d9f0606 0x24c1a18b9b0b72) (w 0x30166f288e31b4e 0x1f1c46e899d1505 0x24f427d84110856 0x239c4ee81030cf6)))) (q (q (q (w 0x33ec306862510ba 0xd1c2dc80371496 0x2e6c6f288e310ee 0x1f1e60288a50126) (w 0x153430283151995 0x17bc2e388e114aa 0x24c6f288e31736 0x2776115859090ef)) (q (w 0x3794471827f0b21 0x21dc525c0350456 0x15341ce4a838126 0x21dc01a8b9b1506) (w 0xd1449d880690ef 0x24c50c88e7067e 0x15f43e388e91bca 0x171c3e3c8770c1a))) (q (q (w 0xd413f89dc900f 0x3794471880710ef 0x1f1e3e385590126 0x171c470854d0631) (w 0x24c6f288e31736 0x201e66680348633 0x1f1e3e380930632 0xc6449dc27f0069)) (q (w 0x1f1e6f288e30f8e 0x238452a854d17cd 0x37ec3e38b9b0bde 0x171e6fd885d0b8e) (w 0x292a42ec54d0ae5 0x2172049c0930632 0x171c2f680930c72 0x37944718b9b0f8e))))) (q (q (q (q (w 0x29ac3238ca68127 0x1d543808113197a 0x10ec3a88787139a 0x12a4256872a8633) (w 0x1c4c3c98af48b8f 0x1f1e118836e8eab 0x298242ec5ab17a5 0x49c10880110572)) (q (w 0x6bc094835f0192 0xd6c1388b188573 0x109c4f549dd86ba 0x15340924a198846) (w 0x292e1938e14824b 0x1fc44578a010005 0x7040e387d11022 0x280647d81c50376))) (q (q (w 0x1d8a4efc64113bd 0x29d40064a558372 0x28740ff89491af6 0x25261a3822b03fa) (w 0x8cc1208a950b39 0x6b403c8a9e94c3 0xb7c57587130d82 0x20c40dc8a6105b2)) (q (w 0x252448c814b062e 0xd14408833f115e 0x25245618d6a9293 0x25260ff82410466) (w 0x29864a481fd1439 0x340b9816b0b45 0x153c0fe8a6101d2 0x8744a48d7b03fe)))) (q (q (q (w 0x168e4a4821d063a 0x28724a4c2291b82 0x2524003826700c6 0xb724a4c5a30452) (w 0x2d1a168c2d505a2 0xd7c38986c112c6 0xb7c12f8dc104d2 0x1f4441881c311a6)) (q (w 0x2c742d1895f012e 0x22bc4a4829f001a 0xb4216ac22b0576 0x8ac2d182d51b82) (w 0xae615c835a85a3 0x99c15880630019 0x18c54f42b185a2 0xc9415881fd001a))) (q (q (w 0x2642158c2d114d2 0x1f4445788310386 0x1e404a826904f6 0xb4c133825f04de) (w 0xb4407f83270562 0x99c031826e8563 0xc74190826f85a6 0xac611582d10562)) (q (w 0x2222168cc5f18d1 0x205216ac89d05d2 0x226216ec8b30372 0x15522d1c8f102c6) (w 0x18cc022455587d2 0xc7c52f84f2808b 0x18c434085fd0bf6 0x17ee2dc8a3a863f))))))) (q (q (q (q (q (q (w 0x337201ec2110079 0x272c53545fd8c72 0x258e0848949891a 0x54470949cb896a) (w 0x2a6405b4a5f94da 0x29ac4e2866e94c3 0x123c22f844294d3 0x1034246445f891a)) (q (w 0x29d60eb8d20891f 0x1802217ca8d085d 0x6fc62b460181d2 0xf1c55a41bf85ce) (w 0x50a09fc13f0286 0x66a055c1450156 0x14a4611414382ce 0x248c57b41458226))) (q (q (w 0xb4631b82d0878f 0x163c1c183c50095 0x12e150863705a2 0xb4c50e823900c9) (w 0xb4613f825e80cb 0x196031802900c9 0x122a1e2c7870be9 0xb4c4af458f9892)) (q (w 0xb3c31b898b1b06 0x1fb45bb882a943b 0x28747214a838ba2 0x2a5437b885a952b) (w 0x161c1b2485b943a 0x18dc50e885b0af2 0xc64c5803105a6 0x171a42dc4b10f65)))) (q (q (q (w 0xfbc5024a1d8d22 0x30042a78bc087df 0xf5c54c8044940b 0x2a142d5859f0a9e) (w 0xb3c01882a1045e 0xb3c31b82a1140a 0x198c47d422f8062 0x2816239845a87af)) (q (w 0xd401882d313e9 0x194512804a85a7 0xc4114822f059e 0xb4c18b86fc8097) (w 0x4bc01a804b0062 0x107c47d4031845e 0x2e44b9404b804a 0x8ac2ce40658366))) (q (q (w 0x8be0ff898e8453 0xb3e44c85c11119 0x245c169c5c111ad 0x2c8413d8adc883f) (w 0x17ac0578b348dfb 0xdc4117824117f6 0x8cc12f8a9f05f2 0x2be37e827b17c2)) (q (w 0x227c40b8391106d 0x10442f58abc845f 0x1bf62578cc685f3 0xbca057c0af12e1) (w 0x32c467049718a9a 0x13424fac1ff19b6 0x2bcc02284791482 0x12c4084848c89a3))))) (q (q (q (q (w 0x2a7e23e8532952b 0xc3c46d85f11b6d 0x1b0c3828a0f0f4e 0x236e280896f02c6) (w 0x1f8a018c03105b5 0x1c4c1ad88b31576 0x283e36286c1126e 0x150a1b9c20106e5)) (q (w 0xc416b4ab5895e 0x6dc3e040318c6e 0x16602c88011042 0x15ea0dbc53509dd) (w 0x369c05b44ef8c7e 0x15ee29a870a816f 0x3622385c12316ed 0x6d44b44abd8c82))) (q (q (w 0x25a62908c4c836b 0xe6a08fc009023d 0x284c4c7439b8702 0x2bae68782289427) (w 0x1b822ddc1c50b75 0x6e43ab46e183d2 0x1d5e2a98bae8373 0x9ba4e5c2ed1395)) (q (w 0x369c530426f8636 0x298611c8bf68637 0x35a4fac64113e9 0x75c02f40d786f2) (w 0x4060eb810080bf 0x17a054c6450151 0x190410b405f82da 0x85e49581ac82db)))) (q (q (q (w 0x308a495c4c90e65 0x2192579c16500a2 0xc7c30448658b0e 0x12bc5f5431f8c16) (w 0x17860b985e08c13 0x2ad2547ca8f1039 0x27144bc4af59336 0x2bde1348e10938b)) (q (w 0xd258cc1591015 0x1e40488b1d9486 0x15ae6cb856a966b 0x1ffa46fc8df106d) (w 0x13ec28984f5135a 0x286c3f649ad89a6 0x2bc40e4a1b8d16 0x2e6e0a981ca96ef))) (q (q (w 0x15341c382211975 0x98a3cbc6230f2e 0x8b45408a0d047a 0x153422984ef001a) (w 0x2c8401a44ef918e 0x2fc466c4b218b92 0x8845758ce5024a 0x2c842a68d13131a)) (q (w 0x172401a85350c76 0x13be3cb84ee931b 0x9fc2f58d470b3d 0x1e5e2d7822112fe) (w 0x26342778b21931e 0x13be2e480350a6a 0x1e5a26dc77d09b5 0x884092477d8a6a)))))) (q (q (q (q (q (w 0x4963be898f0a6a 0x8b45408cd304c5 0x1df44c7854d024a 0xfcc5af8cba824b) (w 0x125c2238c11070e 0x1bdc5ce854d0a6a 0xfce0928035025e 0x125e65d85ad16bd)) (q (w 0x188c28086bd164d 0x2e9c1c385a511b2 0x180c306849716de 0x7042a68b9d07e6) (w 0xd43f386f7025e 0x232c46681250006 0x14d431d822709de 0x5e402e81a4824b))) (q (q (w 0x63c0cf405d82fa 0x232c0b1888c82f3 0x8842c8418f904a 0x18e031817c87e7) (w 0x13be004800b0131 0x11a3beca011061 0x6841e9498d8006 0x11fc4594a018366)) (q (w 0x2c9e547883488ff 0x245a16ac2d510dd 0x2d7e44088af05d2 0x18ba5b7c497174d) (w 0x27f44c6447988f2 0x2d424c6c1b30842 0x19ba5a8c4bf0482 0x9dc3db4baf85d2)))) (q (q (q (w 0x250c5154bc19062 0x6f42ee87ca97c3 0x3be08b80ee837b 0x28a43ff8337113d) (w 0x17602e819e9453 0x244239cc7391195 0x160a5f3c8d70b8a 0x2c7c2cd4583865a)) (q (w 0xcb4149891c963f 0x179a48ec3110626 0x248c62c45978b2e 0x2bc0494bf188ee) (w 0x2c9445745758aea 0x2fde264849e964b 0x30062d98a4919f5 0xf6424f8b3909e5))) (q (q (w 0x4940db844f1666 0xc3402b86e0836f 0xeac36b46e1861e 0x12bc39985748757) (w 0xd2466646d7894e 0x14661f485189673 0x3332602c68b1055 0x3dc0a14c09867e)) (q (w 0x25c02086f48287 0x161c5f88bc48deb 0xc84300831c97e3 0x15fe6cb857e8c03) (w 0x6aa607c9cf0cfd 0xcac4514b9f973e 0x2442934c15900a 0x12d43aa452780f2))))) (q (q (q (q (w 0x29ac5ba8aa08eab 0x1b1434a86c30e0a 0x2bc1a78ac096eb 0x12162428878982f) (w 0x2eaa60ec9d50361 0x100c4a64c21894e 0x1d6c36289cd091a 0x178c2ce4c298d82)) (q (w 0x150a2f1c5e70bd6 0xd741ad85450756 0x1b0435d87130eb6 0x306a1d5c32b0d86) (w 0x1f1c1904c1b8bde 0x5ec585848a985f 0xfdc5764c318e82 0x6e444943f79a4a))) (q (q (w 0x30ce405882b1152 0x20aa24bc2c1092d 0x2a6261ac87b0f1e 0x1b3c4444a9992d2) (w 0x24bc16486cf80f2 0x30e636587011302 0x1e7c2a385d50c9d 0x21c409b8c390eca)) (q (w 0x170c01a87e31166 0x104443088b48b87 0x151c5d5864f0b86 0x12f461c87650f3e) (w 0x41438581371166 0x5922e1c7e310e2 0xb24535801900a2 0x1c044c081ab0192)))) (q (q (q (w 0x19343cf86cb0d6a 0x262445a860f198e 0x20fc45085470822 0x2186082870b097a) (w 0x26041648a6b0d9d 0x1b3e08286cb0e02 0x193c2be88611649 0x1b3c3b2879f0a8e)) (q (w 0x21c445984bd0b86 0x170e3f1870b026e 0x15f445a89891649 0x1e7c532864f0c1e) (w 0x11aa367c411097a 0x640448861875e 0x6ac09481270592 0x1b2c35a87011302))) (q (q (w 0x151c2a183e30d9e 0x12f441f88a11156 0xb22044c1050e16 0x1b2c380898104ae) (w 0x170c01a80890eca 0x21c445987e3020a 0x45c5db4089826e 0x1b3e3cc83108b87)) (q (w 0x14d4227863b179d 0x1e6651c85c68e17 0x28e62d58bd5174d 0x18843188be9003d) (w 0xdf46978386803f 0x25064a0898886fb 0x23844888c4511f1 0x20c40e388fa9313))))))))) (q (q (q (q (q (q (q (q (w 0x19bc492892e964b 0x2f3e0048d36976f 0xd7c1ad82690489 0x20442e08804848b) (w 0x2fa6639803497ab 0x269a2c9c2010b25 0x1c746aa4c39948e 0x2f3a621c7490e82)) (q (w 0x7b405a4c498232 0x174c2ec8be29897 0x17664cd866e8ba7 0x23e25f1c105125d) (w 0x18cc2c8404f809e 0x6ac03f8ca098b3 0xbb45884c5f835e 0x21a242ac10510aa))) (q (q (w 0x1232434c8d50b92 0x356a588c393095e 0xbb41644c6390ce 0x344c2b8868298cb) (w 0x29b44d5839098cf 0x16a4372877a94db 0x1a9454645a98436 0xbec31b82d88d4b)) (q (w 0x21a413f812c85b3 0x18de2d785e2825b 0x17141108915121e 0x4b443488d50b82) (w 0x1dee2018b14825b 0x15ca434c2211449 0x38aa2b9c8c30b0e 0x52c12d48d58902)))) (q (q (q (w 0x7f40ff80a8921f 0x31a62018b16922b 0x137402d83e10b51 0x2ec4389874d0b06) (w 0xf8639f845e80b7 0x8ac4f881ff05a1 0x371c12f445f815e 0x34512806703fe)) (q (w 0x26414282348b53 0x97c2d4800b1146 0x88405781ff144a 0x16a40148ce08b53) (w 0x87a014c1ff13be 0x7fc320825f19fe 0x87c1188bdc843f 0xab210fc0290a9a))) (q (q (w 0xa4512827d09de 0x3544118845f043e 0xa6057885703fe 0x6aa10fc1591001) (w 0x6045e342ad95e6 0x17043f841818306 0x18342278b408307 0x11c4303445f825a)) (q (w 0xa3c55e45a988fa 0xcb44bb866e90af 0x2af67198ca892ef 0x2bce14987010d32) (w 0x2d0627e84ff13d5 0x4b20e9c1d30fd9 0xdf40db4bdd990a 0xa6614c87ee836f))))) (q (q (q (q (w 0x1ef24ccc9990259 0x38f43ea4c6b9ac6 0x2bc1128cde98db 0x8c4310872498df) (w 0x31c61a180af1306 0x2bc1b78a611581 0x8f43924a618686 0xd0c0578b95097e)) (q (w 0x22143c78834897f 0x23fa392cc350c12 0x2b0641a87d5038a 0x1ef4326895316d5) (w 0x3072639c1c5095e 0x1f2c5b581130106 0x150260ecc7310f6 0x20ac4ab84af12ba))) (q (q (w 0x18343928ac1183a 0x13ec18e8677051e 0xb7c17e823d0296 0x30bc19e89b90f8e) (w 0x24c1b6836f177e 0x14bc05780350686 0x1b2c56c81ac86db 0x1c8c4ab879f0f1e)) (q (w 0x12bc27d894b0c9a 0x1242392cc350e4a 0xd0c0498725051e 0xdb40ee81b30a5e) (w 0x124605782fd05be 0x1f2c4158083199d 0x2e5427d860910f6 0x135c4fd8237051e)))) (q (q (q (w 0xd404984910296 0xdb40ee81b30a5e 0x13aa11bc0af05be 0x36c211bc2370c1a) (w 0x1b1434a8db516fe 0x1f540898083035e 0xbf411b8885106a 0xc637809305be)) (q (w 0x6cc29780af006a 0x1682041c36d03ba 0x2e5433b84e70bfe 0x27e46918231047a) (w 0xd0c1b681d90106 0x65c0ef408398de 0x29846918287097e 0x31bc0418c71158a))) (q (q (w 0x65c55b8302832f 0x20e0578c6f0106 0x65e3f881091101 0x8de1c9841d15dd) (w 0xd0e3f681091aa5 0x4b21b6cb7f0259 0x2dd40d544918c16 0x135e5c0812c897f)) (q (w 0xcbe1978291061d 0x308a273c1130125 0x1a0424e44eb93ae 0x54440a44a18942) (w 0x351c2b485e88a5f 0x245c524897d0452 0x8e4120825f0b82 0x1e5a114c8d70642)))))) (q (q (q (q (q (w 0xb4c48b82851b22 0x36e461142d38456 0x20d440d82dd11ce 0x7fc603888517e6) (w 0x97c50681f30056 0x9041a2822900ce 0x2f9c19f8a490472 0x8ac192828f0642)) (q (w 0x2b6a015cce700f2 0x97411588d705a2 0x8a60158317199a 0x70e45981c3042d) (w 0x70a10bc2d30055 0x13bc5d282690506 0x1e420f82170faa 0x8a418e83270296))) (q (q (w 0x70e01588350456 0x85e2a68d1313e1 0x1b2c3a0848f1845 0x8a608987650eb6) (w 0x104420e83e70f81 0x150c2a388af074a 0x97645182290b82 0x1f8c001821713d1)) (q (w 0x2294438825d0962 0x27a210bc1251152 0x85c12eca7b0052 0x223210bc82107a6) (w 0x172446c88cb0d7e 0x31c0348c2285a7 0x1a2a034c11300f2 0xa045b140c7931a)))) (q (q (q (w 0x8ec11c80fa85bb 0x58c196830e81f7 0xa4c17086e0862f 0x2c8401a43e7841e) (w 0x2bba2d0c5c9091f 0x30a40d7840d080e 0xb62305c1070962 0x16bc5be854f0546)) (q (w 0x182c3f781151a26 0x168408f8a350b6a 0x3405788ad131e 0x17142e4803503fa) (w 0x1c9613f8d508b43 0x172401a898f0b42 0x263c2e4803512fe 0x10744cf85dc8b43))) (q (q (w 0x255e506812c915b 0x25760cc873917d5 0xda4beca090625 0x23145f5499f8c1a) (w 0x113c09649d78332 0x18f631e812c889f 0x4b231dc63b0259 0x181409646318c62)) (q (w 0x180e301812c8c0b 0x4b2303c6070259 0x17bc315454d8a9a 0x18b62f7862c8c57) (w 0x4b24bac9750259 0x17bc15545ff8bfe 0x116e2f7845a8557 0x4b2310c6210259))))) (q (q (q (q (w 0x111c09646258c4a 0x112e225812c888f 0x4b222ac4550259 0x18e4096445388a6) (w 0xa86150812c8c73 0x4b2154c5ef0551 0xa9409646238c46 0xa8e151812c854b)) (q (w 0x153a4fccab10259 0x17bc55c454f8bde 0x282656a812c93f7 0x4b2506cb590259) (w 0x302c09649f393e6 0x2ac62f78bd294c3 0x4b255bcb9d0259 0x1e8c0964ab99822))) (q (q (w 0x2b065b6812c8f47 0x2da2562c5ef1789 0x17bc59e4ad58bde 0x2c862f78c4c95b3) (w 0x4b23fdc7fb0259 0x1340964b3d9926 0x2d662f78c94809b 0x19c2429c8530259)) (q (w 0x2d2409646718bde 0x1cce399812c9693 0x356a5b4cd670259 0x17bc6b04b6d8bde) (w 0x2e0667d812c96ff 0x4b25cac5ef19a1 0x30b40964b9d9ada 0xefe1df812c978b)))) (q (q (q (w 0x317239ac7350259 0xef40964bd38bde 0x27de4fb812c877b 0x4b25f9ccb90259) (w 0x89c0964c0b98f2 0x30462f78c26844f 0x4b2103c2070259 0x17bc28a47958f2a)) (q (w 0x231e463812c8a2b 0x4b21c7c5ef071d 0x17bc23747dd8fba 0x25a62f7896888df) (w 0x2c8a2dec5ef0b79 0xbcc0964b238bde 0x16002812c85e7 0x4b252bca570259))) (q (q (w 0x17bc0cc485f90be 0x186e2f7861a8333 0x2172561cac30259 0x17f4096485d8bde) (w 0x2b3e567812c8bfb 0x4b2435c5ef10d5 0xc7c096492b9256 0x28162f78a04863f)) (q (w 0x4b260ec5ef19bd 0x2d440964c27987a 0x3006600812c96a3 0x4b248ec5ef1239) (w 0x1b5c0964125824a 0x7e00f812c8daf 0x4b25f8c5ef17e1 0xdf4096497192e2))))))) (q (q (q (q (q (q (w 0x30b62f78c6286fb 0x31225e7c5ef179d 0x30ec0964c2f8bde 0x2b46568812c986b) (w 0x4b254cc5ef1531 0x2aa4096470b8e16 0x16a62d4812c9553 0xd0a0dbc1b70259)) (q (w 0x85c09643438bde 0x4b64db812c842f 0x275a4aec5ef12b9 0x1e843e045ef8bde) (w 0x26de4b388988f43 0x2aaa421c2e91085 0x279462849d7926e 0x12540be81a093cb))) (q (q (w 0x2b8421d8c0e82fb 0x2f1c28c8666892b 0x4e405d45198c1e 0x10fc2588af8981f) (w 0x20740dd887a887f 0x14ac210887095f3 0x2be43fe8d030f7a 0x2be62a68aea8a57)) (q (w 0xef61de83bf0bc9 0x26d432b841d0f41 0x24f23d0c4af0c12 0x15f43d088a90d92) (w 0x1e865518be70bca 0x36a49ec54d17cd 0x164304819503c6 0x1d842a6898881b7)))) (q (q (q (w 0x2334122871b0b8a 0x24f406d88a90d92 0x1e8420889230786 0x19dc30683bd0126) (w 0x8e411d830100b2 0x2fec14582890462 0x13ec2dc8ac1057e 0x2a1202cc9e10a4a)) (q (w 0x1644f08a4d0462 0x36e11c85fa80b3 0x255c2dc80590cf6 0x16e402c867b0466) (w 0x163462a85e880b3 0x2e042908239149e 0x6563188b510c42 0x2a1202cc5b900b2))) (q (q (w 0x172405b41e38a9e 0x179413f8923006a 0x16e44f0858d17f6 0x92e0a5824a848b) (w 0x19ec2ed823303c5 0x78e02c85b9048a 0x78c122c54f08dd 0x8cc2f143bd80b2)) (q (w 0x2db411c83bd0b72 0x283a1e1c05903c6 0x44c34183c90006 0xd441a38327181a) (w 0x179c119859d0aca 0xef42dc86a50c1a 0xd40f18b6d0472 0x24c02c838f0786))))) (q (q (q (q (w 0x14d424d43c9857e 0xd42e4865688df 0xf4c1e4458d857e 0x11cc1e1846f0b1a) (w 0x15942b386a5070e 0x2fec2f3859d1532 0xd4411c8233077a 0xe3c0f1896916da)) (q (w 0x2e5202cc5b900b2 0x287c4b941e3868e 0xa2c57143bd8366 0xd341e943bd877a) (w 0x28e21dec3bd06a2 0x2e0446183c38a9e 0x2f7c02c83510b72 0x16e41e18b808793))) (q (q (w 0x1c6a343c386a2 0x9fc35c8dc7040a 0xf0c692863317da 0x16e402c82bf0792) (w 0x2f44601400797be 0x1c1a88b6c840b 0xd44ab86f6800f 0x1c571827f0462)) (q (w 0x1b1a003c5b906a2 0xa242dc867b1512 0xbdc40f43c3869a 0x1ffc4488893111e) (w 0xf0a17bc2bf0126 0x2dba1e1c00700b2 0x189a1e4c54f00b2 0x87c453458d8d92)))) (q (q (q (w 0x2504544867a843f 0x17962dc85870bb6 0x19d427d85451125 0x24dc3b0864b0c1a) (w 0x22241ad87170e36 0x179c2be889d05aa 0x151458c88ea8d4b 0x1c6c38187611542)) (q (w 0x5644d446b98e26 0x189c45388010a8a 0x23ca35cc6b906b6 0x87c07982e902b2) (w 0x15143b286991542 0x13ec15f86b90d92 0x8e443384110d4a 0x17940f18b6d064e))) (q (q (w 0xf0c1e48059000e 0x3ce15f85b9077a 0x228c0accb710c95 0xf1210fc65711ae) (w 0x2a845d387070a92 0x104435282931596 0x2db4193823910ce 0x16e41de83c303c6)) (q (w 0x1c1e485e51642 0x2b9c30682bf00b2 0xba40ac40f381e6 0xf1c2e280b682b3) (w 0x8cc4ab43c596a2 0x3cc2dc85fb152e 0x30041ed82a6878f 0x387c1fa852d0b52)))))) (q (q (q (q (q (w 0xafc1e3863116a2 0xc1c079800700b2 0x11f44d1852c854f 0x8e41e3c67b0cee) (w 0x1c02c85b9054e 0x8e45bc8158854f 0x16e4391867b113a 0x231c06d43c9877a)) (q (w 0x14b43128471006e 0x1c02c83c91346 0xf1a06dc2a701e6 0x16e406d8889068e) (w 0xa9c1e1800700b2 0x8e41e2889681b7 0x2e041e4c5db068e 0x3cc2dc82a701b6))) (q (q (w 0xd6c208899c81b7 0x224c1e482d50bd6 0x8e41a385b91112 0x260c4ab85fa854f) (w 0x183401b85b90472 0x27da1e4c0f301b6 0x1c4c491862705be 0x23ac4058a571c3e)) (q (w 0x19d427d82a70472 0xdc1a386310b72 0x10443ad854487b7 0x203c477886714ae) (w 0x18c42ed83db078a 0x13ec11c82a70792 0x36c3068675006e 0xef402c85b9057e)))) (q (q (q (w 0xde07983c3000e 0x1c01b8327078d 0xb12003c5b900b2 0x124201bc2c71be2) (w 0x120405980fd01c2 0x113c52285048167 0x39439a40db93c2 0x18ec59e8bdd05e6)) (q (w 0x1ccc5b2800c81c3 0x113c0928adf1832 0x3ce0708bdd054a 0x2ec05e828703c1) (w 0x1e4252802718d6 0x14ac0d581ad01fe 0x150c3ad86c1103a 0xff4399892b094e))) (q (q (w 0x5cc299885307ea 0x2834079814b02de 0x38422781250a56 0x9e31d87a309f6) (w 0x1d941dd86cb1be9 0x21ec01385430a42 0x214c40e8733094e 0x49431d852b02e6)) (q (w 0x9e27d80e1089e 0x3cc506812501b5 0x2f631d844f0f46 0x9e05e814b004d) (w 0x5cc429803b0e65 0x18ec070802709e6 0x21fa013c44f024a 0x153464840bd8b8a))))) (q (q (q (q (w 0x18e42b94027804e 0x34c4e781ac81b7 0x321c348873b0116 0x434088872b13d6) (w 0xe1c5d6888681c3 0x1044070845d0a16 0x2ad458d854707c6 0x14ac439883b10fa)) (q (w 0xb04013809309a6 0x8141c340e18a9a 0xb0431c85ab1582 0xe0c5a440f38a9a) (w 0x3cc3248a0d0afa 0x122421988c70c1a 0x1d6c3af8741126e 0x36c44289e301c2))) (q (q (w 0x9c04986390a9a 0x21bc2e08881017a 0x3862d5819481b7 0x326206dc0db10f5) (w 0x112c5e280091a26 0x33241608589070e 0x21fc31c854d1572 0x24c06d83890726)) (q (w 0x1dc41db40db804e 0x21cc43e8ddf0e1e 0x17bc46b40fd910a 0x34fc0e68544832b) (w 0x31420e6c9010fae 0x1d344e6875b17b6 0x27942bb41e18ea2 0x78426c84010812)))) (q (q (q (w 0xa4c55e41e18876 0xa962ed8ae2840b 0xe1a0f0c50103c1 0x2332153c4cf07ee) (w 0x29ec01442f3960e 0xf1642d87ca8787 0xf1e2088aed0095 0x2904576892d054d)) (q (w 0x1d842a18342854f 0x352c47f43438e8e 0xf6e14584d08793 0xff61c1858b13f5) (w 0x10065148ab31169 0x175a225caf5195d 0x2f3a22ec2e9095e 0x274c32741218242))) (q (q (w 0x58c3a744818916 0x1ac0ce4489925e 0x284448f406180c2 0x1004514888880d7) (w 0x12962ef848a8803 0x133e43c848910dd 0x1860d9806107a5 0x192c327860f00d5)) (q (w 0x159414485e689b3 0x14841448a3a8a43 0x125e2d684971526 0x14861c283d515b1) (w 0x319224bc4970d05 0x183430341098212 0x49c43081288a5b 0xa0c4f6457787c6)))))))) (q (q (q (q (q (q (q (w 0xc2631a83088b53 0x1f922dcc9970105 0x71c0e088a11226 0x17961a28ccc8bbf) (w 0x121a2f7c4d30f2d 0x22e40a2848780f2 0x177c2f788bb0a6a 0x17be45e837906ea)) (q (w 0xa1457f8a591115 0x2143a487c30d96 0x44c0a284b300f2 0x2e6a2fdc37906ea) (w 0x22e429a88bb0a06 0x17bc40181bb0bf6 0x21622f7c8bd116e 0x17be45b85ef0b92))) (q (q (w 0x17ec45c8625932e 0x17ee45e88030376 0x2b8a33ac2830ca1 0xd7c6578269064e) (w 0xdec548467785d2 0x29641b6888b06f2 0x2143c287c3050a 0x12cc0a2874300f2)) (q (w 0x177c31288b90226 0xde41ba88bd0bf6 0x22da0a2c8b70bde 0x51442c83758b92) (w 0xe1c23e81b6828b 0x153455b82c116d2 0x51441141b78c7e 0x22fc2e288b6828b)))) (q (q (q (w 0x1a0a0a2c14506f3 0x23021bdc63b024a 0x51645b81450b82 0x1502259c54d1a25) (w 0x30844bb45df89f6 0x17ee1958a5a8bdf 0x18961ea8b0309e5 0xde4352c1ff0e49)) (q (w 0x514439837510b2 0x51645b85c11182 0x1b2c1af8af7035d 0x1e451843758e3a) (w 0x1bbc5ec437984d2 0x22a235cc1fd16aa 0xf82363c9010106 0x23c0f380d50d22))) (q (q (w 0x44c660840d0116 0x2cfc6118db516d6 0xa6a06ac145044e 0x34e457f80d10952) (w 0x1ff400b8cc70a26 0x20ec443886f10f6 0x51411380d510fa 0x1b040bd87410ec2)) (q (w 0xf4c1ad87130e36 0x3462ba8401042e 0x8041b781dd0131 0x97c131824107b2) (w 0x8842c889571816 0x2bc181800304f6 0x22c0b081ac81ab 0xa6e13e8526842f))))) (q (q (q (q (w 0xd6a1f0c1250a6d 0x6b2377c1ab124a 0xac444c47239266 0xd741378b0e8563) (w 0xb7c38982d705b6 0x9a40d687230d82 0x8ac4af825f00f2 0x19040ff82470052)) (q (w 0x16ac69281e284df 0x1934309875685af 0x16242bc46138c9e 0xe7c3bb80e71606) (w 0x1642073c63f1666 0x19d4141836f0466 0x2d8c0634591815e 0x2cd40d747338366))) (q (q (w 0xdac53b825e8e87 0x29ac16582df03e6 0x1b0c36287050d2a 0x170444082930e86) (w 0x25940e5474f815e 0x2d8c2d188f103b2 0x4142ba87f10612 0x2bc2e088810226)) (q (w 0x7cc11f84d68613 0x365458f8aa909d2 0x4b41f081250d2a 0xc243a1874f0d8a) (w 0x170447d88810e66 0x27b44c78307015e 0x98c1478068847f 0x24c274822109ae)))) (q (q (q (w 0x4b41f08125163e 0x13aa184c875131e 0x354413181f300f2 0x58c1d984eb8442) (w 0x21d41848293097e 0x8fe34080af047e 0x1812184c1d51c45 0x7cc2a685fd14c6)) (q (w 0x24dc16382c9051e 0x4941b645fd8d2a 0x167471580d08c0b 0x8841ce82df01be) (w 0xdcc32f8975001a 0x188c1c384d70b16 0xf5427084e909da 0x15343ca804d16aa))) (q (q (w 0x136092868117e6 0x181a027c04f11c1 0x153c15183870c46 0x7f40068a3b17f6) (w 0x1e5c1ea84e903fe 0x32fc689872504fe 0x3462d7868112fe 0x9a416f82a70cbd)) (q (w 0x19d42c38c330c4e 0x1a042e085b511f6 0x1c4c04280030a6a 0x224c0a88b470d82) (w 0x23343e5882b1016 0x2dd42a6839c824b 0x21ec2c68113140e 0x224c0a8857511fa)))))) (q (q (q (q (q (w 0x1b04389882b1016 0x16d446685c111f6 0x2d1406a43738a6a 0x1d8c313802910f6) (w 0x20ac123857505be 0x16d4001880b1126 0xa0c61944d78a6a 0x23ec26b837304d2)) (q (w 0x1c4c04280030b82 0x224c0a88b470d82 0x494466882b1016 0x2bea092c4690f96) (w 0x17144888a3d095e 0x330c38887d086e7 0x170456344d78b82 0x277226bc9ed09ae))) (q (q (w 0x21d40578029182a 0x44c086871d0d0a 0x2c543b2807f00f6 0x234c257853115f6) (w 0x223466087c511ae 0x263c26b88cf1082 0x11a429a857513da 0x12c0928003048e)) (q (w 0x24b4433407f828a 0x2a34079867b0c56 0xdcc26bc5cd0a7a 0x10742dd84fb1106) (w 0x20543ea8c6d02a2 0x14d42ba889d106a 0xdce03f812508d2 0x9a41418c9b1041)))) (q (q (q (w 0x25a453389b48a63 0x14f62f38a7f0afa 0x16942d58be5106d 0x1edc11385310a7a) (w 0x1fc001881f0fee 0x11a42a387650e3a 0x49429a8575095e 0x16be06887fc8b1b)) (q (w 0x16bc1c880d110dd 0x5b22d7c003010a 0x16ee01480ff0656 0x1f3c3de85b702a2) (w 0x8a42d787bf0f6a 0x1d9436585c50b1a 0xc12384690a8e 0xdcc09284af00fe))) (q (q (w 0x1ef22c6c5350aea 0x1f3c58b89d10b76 0x54412385c50806 0x350420e87bf0f6e) (w 0x15d41b984af0b1a 0x49400184690a6a 0xe445578ab486e7 0x30542ab86970ec2)) (q (w 0x43443a80af1146 0x1a0407f81130222 0x210446785350aea 0x3304402888d104a) (w 0xc9c187458d828a 0x183422186790be2 0x15641cb83b70002 0x1dc439e872d19c6))))) (q (q (q (q (w 0x1434393837f0da6 0x122c21a8ab509f6 0x1c1449b89cd0eb6 0x274436186c50d82) (w 0x108c213858d0356 0x1fc2e6800308d2 0x22342698825119e 0x12bc3e28cc1100a)) (q (w 0x15d4092837311ae 0x155a000c1450a6a 0x21d405788a3182a 0x2c543b080ff0226) (w 0x235c25780010a8e 0xdcc412888d1982 0x11a429a85750d02 0x17ec4514001824a))) (q (q (w 0x21d416c80af051e 0x1a642db8b3f01fe 0x2dc462407f8d96 0xdce2a38545094e) (w 0xacc43189270c39 0xcc433480170c1a 0x2dc39381cd0f1a 0x191425384a90a72)) (q (w 0x109c2118841119e 0x3092198c1450f8a 0x236427d80b718b6 0x10441988cc70a86) (w 0x32198c80506e6 0x97c131820109de 0x8842d9824f0b4e 0x151449088c506e7)))) (q (q (q (w 0x1ebc198804b11a6 0x2014660807f0eca 0x14d42ba8825111a 0x4092800308d2) (w 0xc1b9898e80ff 0x144c45886a28663 0x1704483437391be 0x11a402585450662)) (q (w 0xe5e13f86508663 0xe5c40745399362 0x155e2e285390a26 0x344a152c27f0549) (w 0xc5a882a50a9e 0xc27d85570002 0x494000807f0662 0x155e13f8e1e854b))) (q (q (w 0x31ec2d28b0d138d 0x10743df8557039a 0xa942a284111a82 0xc23487af0662) (w 0x73603f8001024a 0x2cfc07f82d918d5 0x5442db8391051e 0x1edc3dc87cd002e)) (q (w 0x350420e8d3f0f7e 0x1e642a342a5828a 0x1ffc3fc81ad02be 0x144c351850f101a) (w 0xa942a28373045e 0x49423485350aea 0x734365807f0002 0x1a7401f422f828a))))))) (q (q (q (q (q (w 0x29c05286890422 0xfac067815f0222 0x1b40428b470bba 0x20343ff87f90f6a) (w 0x1fc09184d30fee 0x19840e686ab0d96 0x12a42568545045e 0x15d409284690a8e)) (q (w 0x287201fc1450a6a 0x43404587b90f9a 0x16dc1c88b470222 0x2a92036c14502a2) (w 0x1efc41e85c7010a 0x1b60a2806d112a 0x20b440c82910d25 0x33c10d830c819f))) (q (q (w 0x62434880a50072 0x91c0aa8157030e 0x207c27d8b510006 0xe60a286e51032) (w 0x29641688190d25 0x9c4418838f1041 0x2dda052c0a504ea 0x326c0c588211542)) (q (w 0xe419780a5014e 0xe640f84fb16a2 0x1a440aa8297147d 0x1b9401c807d0102) (w 0x206441687b70b8e 0xfc288806d103e 0x151c2a284fb16a2 0x91c23485350aea)))) (q (q (q (w 0x1fc00081250006 0x1a6435586cb0e3a 0xe60a2822f039a 0xe420885570049) (w 0xe60928003045e 0xb643e0828f0bf5 0x2cfc07f8c6b015e 0x1ed40a885b70722)) (q (w 0x325a01fc7bf0f6e 0x21bc51e806d85f6 0x308c1c885c501fe 0x1f60428b470bba) (w 0xa9c576892d13f5 0x28cc113853119de 0xc29a868113da 0xc03e881f144e))) (q (q (w 0x1a6401f871d00fe 0x401c87650d96 0x14d42ba8469024a 0x3fc03687fc80fb) (w 0x177461185c5147a 0x1f43fb8085168e 0x1d943658699007e 0x494000807f0072)) (q (w 0x11a429a85750006 0xe65c387f68003 0x2142ee83911b59 0x9a416f84d0807f) (w 0x1b664d87631782 0x17244f685910069 0x17144ff806d1042 0x12c42a387650e3a))))) (q (q (q (q (w 0x20ac40f87db083a 0x15d44368039007e 0x40ef84690a6a 0x1f6258854680db) (w 0x20ac41287c90fb5 0xd433a88fa80ff 0x23ea040c5c90b82 0x9a413b82df09a2)) (q (w 0x2044548c330c4e 0x2142e2807d11f2 0x3c40c640a58aea 0x326c17780a104e2) (w 0x1c4c36186bb0656 0x16d2050c1450d82 0x54405088a90102 0x105442388f71126))) (q (q (w 0x1c4c052841d0832 0x198a040c6c10eb6 0x17040278035072e 0x10742a385c50b92) (w 0x1d6c03f80810fda 0x11a4000806d0d82 0x228a040c5350aea 0x109c46c80a11b4e)) (q (w 0x1f40128cc70846 0x233c420888d1982 0x2044668b070fce 0x423485350aea) (w 0x20603686c10eb6 0x202c6a0807d0fb1 0x1b4360875b0102 0x423485350aea)))) (q (q (q (w 0x22a417a862680db 0xa4c2968aba8103 0x21ec42a82ed051e 0x1c4c2198081015e) (w 0x5443608945142a 0x202c0de88ff010a 0x1a0403e88cd1126 0x1fc083806d0f52)) (q (w 0x14d42ba84690002 0x54420189d08103 0x41c46688931016 0x287c45140a58aea) (w 0x2234660886d0142 0x108c21388cf1082 0x29420e84351a82 0x15d403f80810096))) (w 0x1b43d481df08d2 0x3fc5350002 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,8228234247457905778832),(1,14966702233),(2,121510666362994),(3,16980516919),(11,2535548817783202240660741470543901),(15,76473745564587181741637746),(17,102816082436238),(18,131951059804241),(19,986406528108871734),(20,127005874454574),(21,1116995523670392952),(22,9076798002144061022343),(23,1004403328727646255),(24,1121499123901980838),(25,62870046285209169762017416),(26,1425454),(27,767611684168065468537604784168),(28,708148856186404542788254531601),(29,14564114486),(30,9740205157030922625030),(31,5801299041201850662087199849422865),(34,1121528813870317752),(35,10201727009),(37,16107307089),(38,338959623435152623695959336197176991563866),(39,1035945572240769113),(44,139104395943991),(45,170159794518617228824233075964402372706330),(46,544759510679549847462585991314),(47,72845861093901949281116299),(48,8117481728719608438817),(49,981886983751221391),(50,7084342435913606955041),(52,38386042755045811436402874698680238111),(53,1135043459901522009),(54,75263860505258124031164433),(55,6936818045460960985222),(62,12986944724889504055321),(63,871577193351862888692518690833),(65,139102583791803),(67,9664061455),(68,614076294640189571752417296415),(73,14362787926),(84,8486502173637977514081),(85,65288783350142316842197135),(86,106115422945434),(87,1581239),(88,1134992873239355453),(89,9076901590429089308786),(90,916177787583101432530488442964),(91,1139547611097399374),(94,126456051654710),(99,1004408829977042977),(100,708186330525489717430808944659),(104,132506117922991),(105,846853145309220565352855535686),(106,9150589483686317990002),(107,2028471242300489109506482273075206),(108,132504909906065),(109,542273958972736937284570701847),(110,113643491624268673533354039),(112,1139547611097423986),(115,4888632709881555368296136372732039),(119,64987511238522682488291475),(121,1139543212379824242),(125,8117522252870723018904),(126,4192877687674215211631825992392432482469347382),(128,596734554919356978718689050764),(129,14362001441),(132,11437526309087280939033),(143,1035948325248360595),(144,74356870844021537101635699),(149,1116992768381034553),(150,16107987058),(151,1966127),(152,10552181672741024563231),(154,58031317285805668635426830),(155,1116998272919207993),(157,2398346975798534291481),(159,66800678634040638034854036),(161,56826413324833400894414988),(162,67),(166,66498483964537087903039633),(167,72539681625894416395173928),(172,36574286156377732552253472),(174,122407096840658888262115334),(178,1825580289944514897476308764278790),(182,4685689757393953241241532473016346),(186,102265051635847),(187,119857237680263),(188,990879889489084564),(189,3383607),(190,544759510679549847462585925770),(192,114852565094406978030247963),(193,131951596527640),(199,119859250315291),(200,8043744286519219970071),(201,1085473625686122641),(202,5111781285532056648456095901614112),(203,8855256894083166822423),(204,1135043453391888462),(211,309521584070553912365539541018),(218,10551929455767118389273),(219,1085494518487900274),(220,19647221500728248306376718),(223,2398324455051618361358),(225,1116995523670302840),(228,284753715345052498618726211606),(229,29319845736435318991872026),(232,15436562490),(233,83567246057496),(240,37783175050993312446734415),(241,1139547061005803635),(245,282270278373146871828672757766),(246,23757373539),(248,1819509228529057826),(250,11437526291494759424041),(252,102814673125422),(253,10847144907794660253702),(257,8523413698177427456135),(258,6369444191570174390306302847287351),(259,9003029044094077157490),(266,103366643802259),(267,10551947481160811274251),(269,163830319898634),(271,614076294640027436117242904608),(275,933918),(276,106690950599804599530684447),(282,131954280882240),(283,255044967790932804960025493521),(287,41377089699289977631150826872516108310),(290,1139547061341700211),(292,20771215915288153484462613428554760226),(293,990912328101421083),(294,3288653839),(295,139103187984561),(301,103366643802266),(302,122608432898112),(311,69822365989283343435554842),(332,15436283928),(333,6457126117454890917903),(334,11289920815357093109778),(336,102816619585650),(337,100617327632498),(340,102266796662899),(341,100067571810419),(342,26125345419253054536899987026500122338348176130054),(343,105563586043937),(344,1080964527627829306),(347,117659959230487),(348,239478555724302879372056982676053456799775627191435274),(349,12953542831),(350,132506721984672),(352,132506319544525),(353,139104395952245),(359,16107651130),(360,132502896591014),(361,76170370253843043344187423),(362,9150449853955188408377),(363,9335137995813373214835),(366,9187347839653445312657),(377,117657945448526),(379,65894353213216138428104759),(380,1062946275592904734),(388,34155733486830477442940945),(395,94905288935630121780789279),(396,859166961513258265664530341919),(397,1139547611097301070),(399,68312389427989571186147442),(409,215421213946507966182341214239),(412,616563962704912443743230885952),(413,14905428604010761609222),(414,106115422748817),(417,71284273369143989987072704177043333152),(427,792729752825061391),(428,6862891410292029530143),(433,10551893420373096783894),(434,1966254),(435,79171347398689),(438,15503966322),(442,1072108970650359255324858507286),(443,16106913871),(444,53500243579517186164908054),(445,1761394),(446,127008157302898),(447,14794739153262386675778),(455,139104395731059),(456,10551803340134145040398),(459,136905372786863),(461,9076798001593365766279),(462,15168151727),(464,86446239720610824118984736),(466,9298023790046486437952),(468,106115422945456),(469,390660774542806199975480254115423709274138),(473,122601586999374),(475,931039717331005828323848421448),(477,74357129256082150528745622),(478,16980516897),(479,986406529921523826),(480,1121531561172869304),(481,1040454122355482688),(482,684626314170916880),(483,1121523312620601425),(484,1135043460169924701),(487,37783211921949166198521888),(488,96720965439677298989531168),(489,12886179873),(491,1080981568514555993),(493,75264524642103368145371281),(496,14967062642),(498,869298093987963033),(499,52174531559270023069093006316749070382),(502,1085463728604979342),(503,14027432106),(505,126456052449455),(507,1121528813870227632),(510,76171514222282861786505331),(512,1135012671697158205),(527,16644964472),(528,12953297041),(532,123314123386407213708361757),(533,132505379938449),(535,9335151500566417998024),(536,8006850813222590808208),(543,240186664709775253519741476889),(544,7505328435577908255056601729613842),(545,12470512453668838203410),(547,118211795902578),(549,299610809352780439751368302624),(551,120410953375858),(553,118211661160562),(554,120410684416114),(555,1080949679992610849),(556,309521584070576447957741568032),(557,981901281160478835),(558,36574175444400187866800160),(559,52177188857032322765828607333389271099),(564,10470162465),(565,16617236399593237087901235419493253126),(567,9076784491345179459782),(572,138555110105305),(573,16175136913),(575,136352327729185),(576,36573843362474465589395478),(578,8043618185727237677083),(579,16174669839),(580,27506087995559712257204246),(583,15436824622),(584,1108009767241400434),(585,118209782145162),(586,299616249482075199291347124249),(587,132506050994369),(588,869298093920813089),(592,972895731106496662),(594,240186967199498103152007438358),(597,122408203798455938494070850),(601,132506654728306),(604,86446239720557494717898774),(607,3914940843157395123115444261830678),(613,8892267480221964443790),(615,4422025862299828705672540457263126),(616,75264524642103368145567896),(619,626472622171589622110692180088),(620,931007081019790585770514645048),(621,27808651527870649867649038),(626,4503237210804313755287719671758870),(627,963870379506655255),(629,435807787543043191085790912534),(631,9866182799),(635,85771571437601),(642,16107618358),(643,1040428282691068039),(650,139104865493107),(651,12550758446),(652,4237311749011185027091816076414821594164592668),(653,29319808829428677921341469),(654,138548935098401),(656,8191345281055948644467),(659,792726998207422479),(660,1292580927314640918),(661,12214255649),(663,9150287688076464742427),(664,792354469454210721808793182225),(668,1135044011469693052),(670,22655962939688363732056845090858027577013432483870),(671,1085473625686147217),(677,1085473625417654417),(678,15504007282),(679,15436898419),(680,15838961803),(682,4132561616001103626274),(685,12483674170),(688,16980345009),(693,8043618171432042995739),(695,64684246315537051739750414),(697,9187586566722344992982),(698,14362820694),(699,209530010150096005081521412084636491548285924710367238),(701,990912328974688403),(703,981886983817388059),(704,4464580488031405129753),(705,37782916774043986778521632),(706,13282160193960348811304),(711,35063091916325800731099158),(713,74962477695182193261142151),(714,3579078226246335963158),(715,1085495067169652907),(720,1035928524911018015),(721,8855419042361449373723),(723,129757070311563),(724,106114751782942),(730,1884256),(731,10551974491763392094230),(732,1139537714217492667),(734,74357129242571347149774963),(735,11843327642267988451354),(737,118207768879242),(739,123314123386405015691821122),(741,1819515828954578990),(744,105563317608481),(745,37783101264017565484982304),(747,36574175444400737622622240),(748,13023964301730452537376),(749,136905372786877),(750,10551893412126692392977),(751,1585388571379564624),(752,986391134678147211),(753,8892393620045468917930),(754,102816149790877),(759,4237620758467613838740568924691081802153418784),(765,11584848044704326213661),(766,1042419870539137251443953033238),(767,134705409581170),(768,8043627195683057139855),(769,1108019663920054386),(770,15503908978),(771,1108019662846050418),(772,36574286124867380379582496),(773,29319661214943689786515481),(776,13872496542212319518776),(777,62476170258213150600719049684406378530),(779,309521584070576445756839034909),(781,76171514199764863649734771),(783,1010270902270517682980363075634),(784,139104933027954),(786,549711876443429936478341513354),(788,9297861653862831333457),(789,136355885252723),(790,138554908508275),(792,16712130674),(795,1085494515601891498),(796,16577781874),(797,16577650802),(798,16577388658),(808,136905372786864),(809,114852565094406981989965883),(810,139104597450845),(811,1116998272918601785),(817,8855401009271242760281),(821,8892199938322181046288),(822,12986944725439192760335),(823,11806479192865622130720),(824,134705007009907),(826,1121528813870129327),(827,96723400707105666021908512),(831,12618117929806504124441),(834,14351864145614343323654),(835,13651153631026661179442),(836,14499438098204019736582),(837,85772108308513),(838,1747451634491129890),(839,14942159955973048975366),(840,15089733908562725388294),(842,3449143),(843,3514655),(844,3547451),(845,279803768576604364068803043350),(847,3285257),(850,132506654793903),(851,1582191371073917348503010435743750),(852,3481873),(857,3514649),(858,3547417),(859,12654858277971051143182),(860,8338914712451731021991),(862,1116976276981882958),(863,37782289463144991374442527),(864,3383583),(867,963873132916768832),(868,1116998272918749241),(869,3547423),(870,1769969632627982370),(871,37783211921946417352228890),(872,105565598990369),(874,3187043),(875,66195551420748845068066905),(876,3186983),(879,10884029409635961733186),(880,777456570030584208179836862504),(883,3383599),(884,66196547657538609962229900),(886,277328793864097632645758074896),(887,19647258430245742634549270),(888,3186995),(889,9150566947541339070491),(890,53199193144131744341041287),(891,1884207),(892,16980484143),(894,106390084357094681826557981),(896,3547447),(897,3383611),(898,3416379),(901,986406525491798130),(902,132504104468637),(903,9150404784419448447030),(904,3579064710499651502097),(910,3547457),(911,37783211944481459865616416),(912,8744747570827816550540),(913,19647110820264355939172366),(914,16174669990),(915,14942313105852063088706),(916,3579060201952221806617),(917,15052993570294320398402),(919,11745411217),(920,136349643120727),(922,986406526230118514),(923,3383631),(924,1135026959375114318),(925,3187027),(928,3383639),(930,284755528881373903497283764246),(931,3514711),(933,1085497268072161425),(934,3383643),(937,3514715),(938,1020135437826175645975857856537),(939,33853797224871843798065186),(940,12986944727088460570656),(942,120409073991837),(944,3514721),(947,132505983885488),(950,4132561611054912176194),(951,1445719259778662482),(954,26599578080260235488075790),(955,8523395679932774531207),(956,13873000950870357991512),(957,240186966904300631986192728086),(958,1080986518665691169),(959,9298275989428407902297),(960,1884334),(961,135797739929686),(962,3416435),(963,3449203),(967,26296202859679909463449626),(968,3579060206902842753046),(971,16175022255),(973,37783211944482009621430304),(979,3416445),(980,136353804386393),(981,8117436675131752792212),(984,3383667),(989,16980336797),(995,106115489947808),(1001,2398328957001978265617),(1006,1017933924591100018),(1021,8191345281052122964082),(1027,103366643810350),(1033,206716307021912),(1037,8523382168583801094294),(1047,1035933474257379361),(1049,13909362977973501091862),(1052,846779546028187787),(1057,309521584070553915114050027549),(1062,1932097572362125344),(1065,74357276821012142955217010),(1066,36572035410387666330664985),(1067,1040432681274695731),(1070,9335169526510537834611),(1071,69823546729544850863652978),(1074,9187586566722344648880),(1076,127005875363982),(1077,6899902032168378056819),(1078,86445058993886516537311264),(1083,1085493966584332334),(1101,34758831188952601950732314),(1110,29319845682366284872990737),(1121,136905372786896),(1122,1134992874514653262),(1130,74055451198996003905839258),(1133,2535585955985303143781221217329166),(1135,1134986279256711183),(1138,12885540897),(1150,1040432681274704047),(1159,103366643802139),(1161,106114617417881),(1162,8191178623677325320289),(1165,4612122915974116999197),(1166,777502511240898437642916806682),(1169,14832836817),(1170,2629919),(1172,119859653066785),(1174,14295900304),(1175,10551947470165694996502),(1176,29319698112935438443741216),(1178,1072112597870639041122626953241),(1179,3449209),(1180,123315045737123898500644930),(1181,16174686254),(1183,837722313356206107),(1185,119311441690777),(1186,26599578134303431016497166),(1187,3088737),(1188,284752808613717738307371589654),(1189,36574286124865180886564896),(1190,12986944725439260139551),(1191,2892063),(1192,309521584070535900715809177632),(1193,3088695),(1194,96768768483467),(1196,27808651491856696322809870),(1197,4482848325663525781442146834940040),(1198,41875712444584986988392238206501191712),(1199,102816082608270),(1200,986394433817034909),(1201,284752808613717738307371589657),(1202,8855419025868775497821),(1203,8855301932278463569979),(1204,9335169526510470668403),(1205,1080949679992348697),(1206,1085494517279613073),(1207,10551947470165694996494),(1208,1108012512329228402),(1209,12886081569),(1210,842271545871089778),(1212,11437526296992653131814),(1213,11806479192865622130736),(1214,1400651923061030938),(1215,16174669963),(1216,10551974489564368805902),(1218,2629947),(1219,309514328670813196232205615135),(1221,842273747645841542),(1222,122608499793953),(1223,1966310),(1224,19647258394216945615552526),(1225,1085494517279621265),(1226,3121505),(1227,15503966423),(1228,8458373909005213131386417303740447),(1229,2892097),(1231,139104395690101),(1232,16107913306),(1234,120407060603014),(1235,29319845736440270149648410),(1237,2580767),(1238,4503237210805494513561964932472890),(1239,102814874558598),(1240,16913318012),(1241,29319845686888028321480733),(1242,36574286156395326617550880),(1243,8855301948774091194429),(1244,139102986444960),(1245,1040432131049119914),(1246,138554572243023),(1247,29319845722916825407553568),(1248,36574286156372784414244886),(1249,36574286084320138514333728),(1250,11843354666614263267366),(1252,16913399932),(1253,36574249186331140179812377),(1254,3449175),(1258,2547999),(1259,127244054745456930695086105),(1260,124256626532491),(1261,139101174358176),(1263,1040432131183337622),(1264,139103053766856),(1265,1117010367546597430),(1267,75263602133733207933354120),(1268,15436611648),(1269,14315123807345938333762),(1270,1966110),(1271,9076798001594171072659),(1272,16107700288),(1273,14899667058),(1274,1040455773099319471),(1276,986406529451376754),(1277,76171514222283411542409331),(1278,106114617442461),(1280,8117432186925086769185),(1281,102816149790886),(1282,1103501769634365555),(1283,1085473625686343855),(1284,74357276834540539056701554),(1285,12765583798204147130397),(1289,15436890190),(1291,11745239182),(1292,117269494288329120636485649),(1293,85772107784223),(1296,8486484127351483146333),(1297,56830298138663674387236916285111795743),(1298,1040432130981970062),(1299,1884190),(1301,65289927079803932852248712),(1302,12885426223),(1303,12886327360),(1304,19647110820264355939139598),(1306,15436791894),(1307,981870487116439579),(1313,11812593806),(1315,138553096110173),(1316,1654973),(1317,57123921881760154756759566),(1318,139104395796656),(1319,9335174027361318961352),(1320,2332704912893443004169322554933270),(1321,3039543),(1322,11806208973589243486237),(1324,102816149790862),(1326,96768768565387),(1327,37781108803954885181751310),(1328,9298276032865023705202),(1330,13872496542762679066649),(1331,1135043453391888414),(1332,309519768837001462063827255318),(1333,11437499272096421175318),(1334,37781108803955435071840270),(1335,19647258443765338347929626),(1336,4464548965583463874585),(1337,135797739798606),(1338,65289410557456870878118033),(1340,6272586602632224104499),(1342,15167873163),(1343,1085497266260017296),(1344,15167774859),(1345,12886147105),(1346,139104396001450),(1347,96216797241383),(1349,102815478431790),(1350,139104597450972),(1351,864791192133902366),(1353,16712130787),(1354,12618009843414642122777),(1356,9335169526510470766707),(1357,139102986403957),(1358,8191345281055680061587),(1359,1135041811104497820),(1360,11585073225236054728730),(1363,131947905556497),(1365,113643639274792352479641625),(1366,1693481561116835896),(1368,9335169523761758765171),(1370,12987052816778924843040),(1373,13872496542762007986201),(1375,1004420377198420115),(1377,842273747041992818),(1378,76171514199764863985320051),(1379,1117024663345430617),(1380,1117010367815032890),(1381,119857236893723),(1382,139101174235281),(1383,102816619380850),(1384,8191340775807120490610),(1385,12987016787981636984849),(1386,69823657419017042332819571),(1387,9076798001593970139286),(1389,136355548954703),(1390,127005875372207),(1391,999919527894032538),(1392,10551929440923711389721),(1393,139104395690160),(1394,309504657042854804172140847118),(1396,16926990841650492131688462),(1397,15168135343),(1399,29319698144468883111936022),(1400,869298094524833945),(1401,1072109273214080734491128037431),(1404,127006143799410),(1405,29319698112917294823981070),(1406,1080925489730166817),(1407,10551803340134145040406),(1408,8191340768109532520602),(1410,12765709902292852490266),(1412,139104597450813),(1413,93696068076206599713513494),(1414,1121528814205984976),(1416,103367622153040725921095702),(1417,16926990841650492131721238),(1418,29319698112917294823981078),(1419,26599578080272879938953242),(1421,12987052816778052313120),(1422,11812323374),(1423,1851594),(1425,74356723270068946821365875),(1426,131948912058401),(1427,1116998272918429726),(1428,74357129233564151586283658),(1429,26297162157915291007500302),(1430,96768433111086),(1431,284755528844466903997535723542),(1432,869295894964674705),(1435,4503214924862473048370571058618457),(1436,1139513521874526365),(1437,70125925533155687133732935),(1439,10551929453568162258970),(1440,117269494288334069109948482),(1441,9076635854963142344819),(1442,284752505349182113926925770781),(1445,616563961856321683957622693966),(1446,15503081502),(1447,1400667868462891030),(1449,1711502556964552764),(1450,124259512213643),(1451,12765561280205473407007),(1452,6899902034917157068915),(1453,8855274888140710928435),(1454,56825306493165181198278796),(1455,9150666030035837517881),(1456,616568496988527867829474181320),(1459,12953542810),(1461,11437373169657520209951),(1463,139104396001498),(1465,36573843362462369485094944),(1469,4990044759108075033841701747089430),(1470,1117025214578606255),(1471,9298239943588489093232),(1473,616563963369134864528970277043),(1474,85221816000646),(1476,10551947467966604615705),(1477,1441249191900184608),(1478,9335052420824926757018),(1479,596758433233301074223644999712),(1480,132504104689839),(1481,8597223194668955984042),(1483,68725718106141),(1484,11806461178465904492561),(1485,29319845736435318991872029),(1486,1098993770350174322),(1487,27808651527870649867649046),(1488,62870636662092568835793031),(1489,284744042757759830836367278102),(1490,792729753094414482),(1492,15503966391),(1493,12987070831177367224352),(1495,96718677800160054364004384),(1496,11806479192865622065184),(1497,121510733349021),(1498,710650428004830577800832614425),(1499,309512515282083774287235506198),(1500,32946106614362808659296262),(1501,1878069771875745852),(1502,106115422879904),(1503,132504104689824),(1505,15436824666),(1507,14020088512500852293692),(1508,66496823744058005826723980),(1509,1121528813870080175),(1510,103366643630131),(1513,138554908549235),(1514,16107405340),(1515,16980344989),(1519,139104395952285),(1520,64987289796530653948436616),(1521,86441553675610017862246425),(1523,16644882552),(1524,102816283836462),(1525,36574286124867380446691360),(1526,139103053611165),(1527,76473450484245341574242449),(1528,76171514199764863985188979),(1530,11806461196059701379097),(1531,75264709069012260095205526),(1532,11806758476516061282336),(1534,16711999710),(1535,12987016787981637378080),(1538,85772107784222),(1539,98416425255046),(1540,106115422879919),(1543,537328847096122236276697055372),(1544,846779546498056307),(1545,9076843046386672410790),(1546,864776895597092923),(1547,9335169500118231785624),(1548,136903762043084),(1549,76171514222288359344644211),(1550,1139513522277138547),(1551,123616834470152191827386402),(1553,10551929453568162258958),(1554,136903761952921),(1555,9187586558474799693938),(1556,710606902247952746125117874198),(1557,3579060207452397232153),(1558,1139547061341519987),(1559,74355800919350063542624371),(1560,1022573837773095336522956595222),(1562,986391135013396594),(1563,121510599155912),(1564,5111707009129035415831350914318362),(1567,86441553801713007995387935),(1568,102816149790735),(1569,849264650346164774728439889952),(1570,12987052816778589241376),(1571,74357424408490929508499590),(1573,7505368117057444026126415715549268),(1575,12618090910408166268950),(1577,309521584070535900715876286496),(1579,16926990841650492131713038),(1580,9187591037882687938730),(1583,7890565457472423925014783756255249),(1584,16711925943),(1587,1085494518688899239),(1588,217903744039531901117022855194),(1589,819734300642762767),(1590,1116971880478400527),(1601,12214255663),(1603,123615100291544634567647238),(1604,11806479223652350337056),(1606,37781330205425513064038426),(1607,122105197422654854925770786),(1608,15436529718),(1611,1040432681274695830),(1614,6272586602631016144947),(1616,117570471193471488694116358),(1617,1040449725651321031),(1619,111829918476942290041921591),(1620,11437499272096421175334),(1621,9076847545038497456278),(1622,1445686270402904102),(1623,11806461178467179749408),(1630,12617969311018801094687),(1631,16174891183),(1633,1080966175620202523),(1634,1966176),(1638,103366643810479),(1639,26296202859679909463449614),(1643,9076622340865188372615),(1645,9076838540038198575238),(1648,11745411214),(1650,16980394159),(1651,102816082509966),(1654,837755298839748666),(1655,139104396050608),(1657,12986944725439192760337),(1662,1017933375103950986),(1664,96217066512527),(1673,16175087791),(1676,999920078253432971),(1678,130307631538351),(1684,136355549880537),(1686,385054),(1688,1117028513717321907),(1689,16980484126),(1690,1134992876326101023),(1694,128106460790951),(1695,1134986279256858705),(1699,119860794843274),(1702,6863017558367844614290),(1704,11812593830),(1733,999919524135018579),(1734,309521584070576447957808676896),(1736,8080516174183870578843),(1737,1004423126850265222),(1745,96768767647783),(1746,117570471175457090184601610),(1747,139104932995265),(1751,12987052816778924785689),(1762,11806208974138932191257),(1763,1654961),(1764,786479),(1765,1425504),(1769,869298093920878737),(1770,106115489857681),(1775,122408351372412926619615298),(1776,123617277192009961460531234),(1783,10847144909444330348550),(1785,15089981642828732096546),(1787,3763586205428801142818),(1788,1328616869145673762),(1795,8195009592078595286579741532160034),(1807,139104395854000),(1810,139104395591837),(1821,13651113095329869389874),(1825,1425487)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2548191 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd42d585310a79 0x107441a85c9044e 0x185c4f688371056 0x207c41a882b044e) (w 0x1b2c4368039007e 0x11a42ba87650e3a 0x14d4000806d0f52 0x1fb467987e68073)) (q (w 0x1b43d4803900fe 0xe600084690a6a 0x1f5458882c3076d 0x2c5420b841b0aea) (w 0xcac5c583c6807f 0x369c2e287c10f9e 0x14343938771007e 0x1d6c2a184fb0c52))) (q (q (w 0x104c49b89cd0e26 0x1b14360804b082e 0x54408381b5162a 0x1efc3db87cd0f6a) (w 0x1f2c3e283c50f66 0x15d423480010072 0x2a5201cc1450a6a 0xfe36289cd0806)) (q (w 0x1b62a3822913d9 0x2d6203fc1dd05b9 0x339a040ccfd14fa 0x308c59f80790296) (w 0x18fc6558c128143 0x33e59288ae814b 0x3c61a282251821 0x25c2086c281115d)))) (q (q (q (w 0x6ec47d41258c72 0xd20aac8111062 0x26dc09d415793be 0xa0401c413b915e) (w 0x245c31984bf0d06 0x25ac082813b10aa 0x226414988111062 0x1fc00086828277)) (q (w 0x7744dc41878c66 0x12a0c4c03909c6 0x44c25f8b150502 0x6244cb88e3158e) (w 0x20c40aa818711f6 0x52c09d87f11132 0x246400b88fa8313 0x20c4482884b0312))) (q (q (w 0x5a444c82931022 0x2fda0c4c14502e2 0x238c5af87830a6a 0x1c4c59f8a55195e) (w 0x17ec38487030d2e 0x62445789b708ae 0x38c0a5813b0fe2 0x5a4408883101d6)) (q (w 0x5c444c82930ab2 0x3a407189df1102 0x4944c740e3931e 0xd42e488d28313) (w 0x2faa071c18901c6 0x245c47d82ed0382 0x62627d84a7098a 0x62e41881c111f5))))) (q (q (q (q (w 0xe1c0c4885f131d 0x1fc4303860d08fa 0x1cd408b80e51062 0x38c2798adf0c76) (w 0x8a4469418d88aa 0x13ec33185431062 0x238c22a80e309e6 0x234a0dac881031a)) (q (w 0x6f64188c23080e 0xbf400f8a9f0cb5 0x204466183ab115e 0x226427d89051096) (w 0x51461288fb0c62 0xbf433788ae803f 0x10c0a481cd85be 0x2ecc07b81d71232))) (q (q (w 0x1b04389801f171a 0x2b7c612889909e6 0x73200fc45501c6 0x246402181490e3a) (w 0x2ecc07b81d70eca 0x6f46618545171a 0x226427d801f167e 0x238c47d8831184a)) (q (w 0x38c56f84f3031a 0x22b4469401f88aa 0x44c00f87d10293 0x13ec47d81b51062) (w 0x238c22a80e309e6 0x279a00fc881031a 0x71c3e888af0086 0x23ec61280f7038a)))) (q (q (q (w 0x5540c58bb30fe2 0x2b7c00f81b31062 0x7e22a80e309e6 0x5220c5c28706e1) (w 0x13ec21087d1038a 0x44c22a80e309e6 0x63447d88e31062 0x2bfc4a78ab48293)) (q (w 0x23ec0a4881102aa 0x115407184f309f6 0x20c408989171132 0x24620a4c18d11c6) (w 0x112c4db832d171a 0x23ec0a488af038e 0x38c27984fb1062 0x634471889908aa))) (q (q (w 0x4b43ee4149922e 0x220400f8148831b 0x1664192401f831a 0x7c0048975063e) (w 0x2c071845509f2 0x38c096831e803f 0x1154004800b12ea 0x115409684908293)) (q (w 0x16720c6c01f0d02 0x88427081a30486 0x20441b28b1f073a 0x17fc3108919002e) (w 0x23ec07189051096 0x52444c801f1062 0x5140c680df051e 0x5c0968602802f)))))) (q (q (q (q (q (w 0x5e00f868108aa 0xbac0dac7730b09 0x19343248df30716 0x5ec3a38793091a) (w 0x18340f982cb0dfe 0x2434096820719b6 0x5c48b8ac70b8a 0xa3c15188810226)) (q (w 0x24144258009031a 0x14d447188d30d02 0x5e0a4801f1062 0xaa200fc9530c99) (w 0x2d7c00b80e3015a 0x67a056c2bf05be 0x55427d88af069a 0x308c2a0894d0366))) (q (q (w 0x19345bf840d0806 0x1d1c3b08793091a 0x2dac37f817b0d2e 0x38c48b8ac7015a) (w 0x234c06f828f002e 0x238c418811311f6 0x101403e40ad8a6a 0x1fc40638981152a)) (q (w 0x1d843a386971062 0x187c4c38898825b 0x7bc104855919ce 0x99410c86eb04f2) (w 0xd429386850d22 0x9a40288079011e 0x1e3c66783630bba 0x31400481c706be)))) (q (q (q (w 0x234c00b80e31096 0x1a5c08982bf11f6 0x1c4c37d87850dfe 0x238c4188b6b02f6) (w 0x1772062c1450a6a 0xc03f87d1038a 0x1a5c06288af025a 0x23ec4698b6b0dfe)) (q (w 0x14d447188310226 0x296415440c58c8a 0x308c3e880790502 0x4b608982bf0bba) (w 0x10dc1f186df03f5 0x151c10683950726 0xb2c2468cbd0a86 0x1b0434a89cd0eb6))) (q (q (w 0x24143c8812d0d8a 0x5141238113051e 0x5c3be82a8825b 0x238c0968e428293) (w 0x1cbc2b48068825b 0x1b4486804b0046 0x1fc400188e30b8a 0x20c409688af05ce)) (q (w 0x5c29a88d311f6 0xaa414780ad018a 0x196c32c84a70292 0xafc05680c505be) (w 0x8e340828f002e 0x71c471860b0fe1 0x13bc67040ad91f6 0x263c56e81ff04fa))))) (q (q (q (q (w 0x2bc45780ad0006 0x234c41880231102 0x5b44c740238a6a 0x22640aa89b71986) (w 0x1cba096c0af115e 0x5e4291813f059a 0x2c60380df03ae 0x263a06fc0e30012)) (q (w 0x4b406f84ef10d2 0xd94004800b180e 0x4b6154801681bf 0x36bc47d40df81be) (w 0xb1c20186ff0ec2 0x2ff448b82ed1396 0x22644c784f309f6 0x65c3f888e311a6))) (q (q (w 0x3b414780e31102 0x8c06f88e3002e 0x325c5fe83048293 0x2c60380af131e) (w 0x52401180df0012 0x206c08f414986ca 0x3b4004800b180e 0x206c4c7411f81c6)) (q (w 0x3b4004800b180e 0x5260718149031b 0xd920c6c0e30319 0x38c5b341978456) (w 0xb7c656835a833f 0x15a429984770cba 0x97c48b8c5903e6 0xa3c40882391086)))) (q (q (q (w 0x22bc48c888109f6 0x2bac078854f064e 0x22bc5928adf04b6 0xa7c54e801706ca) (w 0x3b40118149033e 0x65e0a4819701c6 0x16743418a93122d 0x8ac19386730896)) (q (w 0x22bc0e7836504b6 0x2e34041881111f6 0x220454e84fb032e 0x8c07180ed053e) (w 0x8e0c688e30292 0x245a0a4c5c917d1 0xd2c578418d96fe 0x67e08b83ba832f))) (q (q (w 0x311c23e86351a61 0x301c29a857b1036 0x6f607680090016 0x736071825b06c9) (w 0x526071814911a5 0x73e042829b0fa1 0x339c2fa854900d1 0x308c361898f0f0a)) (q (w 0x234c0978035039e 0x13cc3be88e31062 0x183433881bd1102 0x3b4011898b062a) (w 0x240e68149051e 0x8e00b80e30016 0x47c45780df0159 0x8c469812d015e))))))) (q (q (q (q (q (q (w 0x4bc0ab40699062 0x101c4c040df931e 0x2bc440806d007e 0x2b41eb81c1115e) (w 0x238c41888d30fe2 0x11341c340ad91f6 0x3b65d984f30a42 0xe0c2c587bb13f5)) (q (w 0x18cc00b80e301da 0x26ac2fd40ed931e 0x2ff4563411f8b6e 0x101c036412d931e) (w 0x44c61481c7035e 0x101c35b848c8293 0x44c03681578806 0x1f441408d5080db))) (q (q (w 0x524457806d038a 0x20c446981f3025a 0x4bc01a88fb11c6 0x100c2ef84f2825b) (w 0x6f6245848d0866 0x6f425380ed158d 0x1d1c3b085b71022 0x4b416586ff0d2e)) (q (w 0x234c07182930226 0x23ec47188311132 0x37a076c0170046 0x3b406fc881022a) (w 0x4ea076c069015a 0x6340c441159986 0x2ecc1cc849b098a 0x1fc44408115171a)))) (q (q (q (w 0x2b7c40d819f0926 0x4bc31f803509e6 0x2c0768451131e 0x20c4011801701c6) (w 0x1b44c688ae81db 0x238c41888d30292 0x456076853511f6 0x22b2096c68107f9)) (q (w 0x75c3e881f11bbe 0x24640968bb302f2 0x22bc0e389051096 0x1eec09dc14511f6) (w 0x65c45782e505c2 0x2b1c25680c505be 0x38c07b8115094e 0x263c05688fb11a6))) (q (q (w 0x5c01188990526 0x3b429a88e30226 0x61c56340c59062 0x55408f806d115e) (w 0xa4c08980c51022 0x238c418889911a6 0x14d4056800311f6 0x263c07680170046)) (q (w 0x14d4056806901be 0x2494611401781da 0x1e146534023995e 0x22642d18ba280d3) (w 0x37e22980ee818b 0x1a3a071c1450955 0x51434840ed828a 0x4560a2837e81df))))) (q (q (q (q (w 0x27aa0a4c1450e4d 0x5143954155828a 0x6260a28684830f 0x5720cbc1450d11) (w 0x514643415d828a 0x73e0a2876c839b 0x24e20efc1451bbd 0x5146d241ef828a)) (q (w 0x8460a28ca08413 0x592112c1450851 0x5140f54165828a 0x8be0a2846a83d7) (w 0x171a121c1450571 0x51450c4275828a 0xa460a286a684f3 0xab214bc14518bd))) (q (q (w 0x514124429f828a 0xa8e0a28b408493 0x15da152c1450a31 0x2bf44574145828a) (w 0xaa61838574854f 0x2b42156c17f0ad5 0x2bc1e142b98a6a 0xb3650d8c048587)) (q (w 0x22b216cc631184d 0x2bc33541c5838a 0xbae0dd8b9a85bb 0x10fa177c1c10c15) (w 0x2bc59b43158382 0xc9631c85fc863f 0xd0a195cc670e49 0x14a459f432f8906)))) (q (q (q (w 0x101424643318226 0x2ed43aa81af0e82 0xd0e2088107123e 0x23642e085391231) (w 0x24621a6c8d91c86 0x41c18a869b0686 0x23a401a80030fea 0xd0e48081c700d6)) (q (w 0x26c21adc5c111b1 0xd0c1ad89190d4a 0x236441b80af116a 0x1e7a1a1c535069a) (w 0x2dec06e856906ea 0x141c2f68d930afa 0x104469f828512da 0x23a4089806b0d02))) (q (q (w 0x240441b81c70a6a 0x247c1a1888705d2 0x30c419240dd869a 0x151c4a5875b0ebe) (w 0x71c17480dd064b 0xd34035891f1202 0x20dc1a188870226 0xc9206ec53511d2)) (q (w 0xc9647488870226 0x17ac0ee82410a7d 0x227a1adc4111a7e 0xc940a882df0752) (w 0x205c69a835b162a 0x221c08989011226 0xfb21adc28311d2 0x1e7c0f986cb0262)))))) (q (q (q (q (q (w 0x17b42be864f0b02 0xbb419284111a7e 0xa0c1ad87f50382 0x20dc47480dd116a) (w 0xd34035891f1202 0x3761a188870a6a 0x1fd44c0803f0629 0x240401a80030122)) (q (w 0x14744c688b4807f 0x4c64808837038e 0x308c46f82811661 0xbb436588b50fea) (w 0xc943b282df05d2 0x37448c841b17fe 0x236441b88e9007e 0xd34035891f1202))) (q (q (w 0x4c41a188870a6a 0x113c279403f9362 0x376176814480d7 0xa5418ac18902a9) (w 0x193214ac2c70c22 0x24c2192c2e91616 0x75604e8d3f03aa 0xc3a1a1c09707d9)) (q (w 0xd7202bc30d00ae 0x330c22b830f8b7e 0xd3644c88af136e 0xd6e17381050189) (w 0x1d842458d8b0a85 0xd96389871b0e82 0x3242468015053d 0x1acc34b87470252)))) (q (q (q (w 0xa7e0828b6b0dfe 0x4a4064801102c9 0x13fc11740c980a2 0x150c2a383af0022) (w 0x1acc3b08129024e 0xb1c58980510dfe 0x8be08281c118ae 0x151c00881610289)) (q (w 0x4a40d589810a86 0x70435986970ec2 0x17c44d34011820a 0x45414e816109fe) (w 0x1ab435786f10312 0x4c065846d01ea 0x7040948127076a 0xa540f540cb8566))) (q (q (w 0x58400c84ff075a 0x6ac4c085430a8e 0x1ac435a86c10eca 0x193c16482b30196) (w 0x443ce86ff14ca 0x12f40e08105045e 0xebc051803c8023 0x235c17687e6807b)) (q (w 0xa0c18183708147 0x436142810c8197 0xb344f6834b0325 0x7040918a83008e) (w 0xd42e483668247 0xd20c4c0471226 0x13da0c9c30d04a6 0x7ae4b981898312))))) (q (q (q (q (w 0xa9c14289550019 0x172401a81eb0b82 0xa9c142850711ca 0x23942e485c1006a) (w 0x71c45a422f83d6 0x1cc0064295906e 0x17440d980bf1742 0x2fe4b98d01055e)) (q (w 0x169a14ec9730856 0x17040c642af845a 0x2d6c440418d8332 0xc0e2e4893a8567) (w 0x17241b3c7970069 0xdce29a882513da 0x198432f8bd30cb1 0xdfe340853507c2))) (q (q (w 0xcb40b181cb1145 0xc9c1b58ccd059e 0x280a1c1c12f006a 0x290a1c5c0810ad2) (w 0xe2c16788db00f2 0xd447e837f0706 0xf843408865025e 0x123a1bfc3730a6a)) (q (w 0x14d41bf83838dee 0x23c443288ee86ff 0xdfc46585c10b8a 0x1121bfc5350d02) (w 0x168a1c5c3f71832 0x72c48c88111672 0x20121cac5c105d6 0x2f8c5c482cf1672)))) (q (q (q (w 0x150c3b286cb0fce 0xdcc25384c90076 0x14d44d0812f006a 0x8845c98ce48753) (w 0xe5446c83a90cbe 0x23f41bf83730d02 0xe2c4d0812f006a 0x2dbc4c7438b8a6a)) (q (w 0xdfc1c5854f1362 0xe0a1bfc53507c2 0x2c4a1c5c5350ca2 0x25641674395820a) (w 0x16cc2cf83cd183a 0x26ec13180791392 0xf841b983830442 0x4bc01a85351342))) (q (q (w 0x17942d143a98716 0x170417581cb1022 0x174c0a9872285d7 0xaec19388051146) (w 0x98c03c8ccd01e2 0x275465440f18442 0x21d407882cf12de 0x7cc03c82eb11a6)) (q (w 0x88412f89bb04c6 0xea409780351342 0xdfc16f83830716 0x3c61b9853507c2) (w 0x1ce44d885c51441 0x1ce41fb831a86ff 0xd9c2e4812f0dee 0x14044de87388637)))))))) (q (q (q (q (q (q (q (w 0x2f5c5ea43839342 0xc6c4d085030706 0x3c629a80f109f6 0x14d427d85610705) (w 0x137448782ce8637 0x15143ad874d16ae 0x9f46e38025079a 0x9609780350472)) (q (w 0xdcc29a89a10636 0x9fc078431b81e2 0x15446a3438b8636 0x8f46e388c30642) (w 0xd437b82310472 0xc6c07885350716 0x8c411c8320847b 0x14d4181818e8643))) (q (q (w 0x1b2c21583a08753 0x150c2d68765161a 0x14d425384c11832 0xb4c14488a28743) (w 0xe2c01a83a1016e 0xdcc29a83a90396 0x2de11e80f10636 0x72c451805b1919)) (q (w 0xd40b189b10506 0x153c37b81d116de 0x14d41f0823d016e 0x1734078826906e6) (w 0xc0c465405b8636 0x2f5c40240b78a6a 0x13ec29a85c90e72 0x2dc02d85031276)))) (q (q (q (w 0x23ea02dc0f10636 0x23342e085c906ce 0x16e29a805b016f 0x2da078c2ed0729) (w 0x2a1c18940b78a6a 0x31b4635829312f2 0x5ec38181ad00f2 0x1c4c1af423d8d82)) (q (w 0x8f64518657047a 0x22bc5af80850e45 0x9f411e85c10fa2 0x9a402d83e104f6) (w 0x14d413f89a102c6 0x1e4391423d86e6 0x2d0c11882df144a 0x8f416181ff04d2))) (q (q (w 0x9fc4c789a102c6 0xdcc29a83e10d02 0xc9c537423d860e 0x201412a808717de) (w 0xbd428d86f90e46 0x63c37b812f05a6 0x3c218dc3070b92 0xb0c43a80f18526)) (q (w 0xecc46b818f0636 0x172437b87e70d7a 0x9a411e80350006 0xdcc29a83e10906) (w 0x8f618380b700b6 0x387c128841115f5 0x21d401782d30636 0xecc46b818f01e2))))) (q (q (q (q (w 0x172409787e70d7a 0xc1c1f080350006 0x1e5c56e898e805f 0x120c02d80b7005e) (w 0xc6e29a8373047a 0x23bc5b7837f0395 0xd9e2e2854f131e 0x58c1c5c7971341)) (q (w 0x2a844c28cae872b 0x25941a783e48743 0x1e5c45787f10706 0xa8e10482a2869f) (w 0x1a5c3b082171636 0xea628088511216 0x1c244bc8da30625 0x212c15143ab8dfe))) (q (q (w 0x85c58d8ae3120a 0xeac34b87610752 0xba41d08b13064e 0x170414980f1069e) (w 0xbc1ca838b0396 0xdcc02d823d0906 0x85e05b853507c2 0x245a1a7c7971101)) (q (w 0x17041a782170f2e 0x8f4241802f0636 0x14d41b9805b016e 0x8644be8ca8842f) (w 0x1e4132826303e6 0x228c1d58697035a 0x21d414988d70cae 0x10e425d8314869f)))) (q (q (q (w 0x150c2a283df00aa 0x1d840d68b571416 0x15628186970ea6 0x97c16f81f30589) (w 0xc4c193821906d6 0xa4c37f87091542 0x1544898804858b 0x12fc087810b058a)) (q (w 0x21d407887e7069e 0xecc467884111ae 0xbc18d8395042e 0x14d41f08483047a) (w 0xbe05b805b06e6 0xdcc34b8c410359 0x228a10bc02f111a 0x3334193833f195e))) (q (q (w 0xbc446805b11ae 0x201210bc2170e36 0x120c1d981530bca 0x8f610e89ba82a7) (w 0xc562a789d919f9 0x54c10b8875047a 0x22341b9853507c2 0xdac4514153805e)) (q (w 0x1c7c16f82f5064e 0xb5c46c819912ba 0x4bc37b87e70d7a 0x22340a980350006) (w 0xf8424183b311ae 0xbc05b805b0a6a 0xd43cb82ea82a7 0x210c47a42178b92)))))) (q (q (q (q (q (w 0x85c43c8809114e 0x179419f8347148e 0xd46668a590386 0x16c1b9823d0b92) (w 0x54c2e48035016e 0xf8418a853507c2 0x54c2e480350a6a 0x101c10481ae842f)) (q (w 0x1d843ac854502aa 0x1d5c325423d8d2e 0x8f438d879d06be 0x85c3cb82ce847b) (w 0x14d40a985c9006a 0xc0c4464153805e 0x52c1904217859e 0x2dc01782170396))) (q (q (w 0x54a16bc15306e6 0x267c4ae42eb84fe 0x29c417a8beb064e 0xbac00187e70d7a) (w 0x235c05b853507c2 0xb5c05788a300b6 0xdcc05b8153004a 0x2f1c1a388d8804b)) (q (w 0x235c65787150f4e 0x228a18ac32710ea 0x4bc01a831504f6 0x4bc01a822b1822) (w 0xbc0a9821707c2 0xb5c012853500b6 0x172c2ac854e862b 0x108c0a482470102)))) (q (q (q (w 0x150c2a284bb096e 0x228c1af871b0ec2 0xa1414187c50cae 0x54c10b826907c2) (w 0x233c29a80b7005e 0x9402d82d711ae 0x42040c3150b9a 0x1af405181050b2a)) (q (w 0x21d404080030fce 0x233c42088d7004a 0x2dc02d837305ae 0xc0c4d04025805e) (w 0x54c012805b9196 0xbac01a40258a6a 0xd2460840818b92 0xe0c4b282b10456))) (q (q (w 0x17042e480350102 0xbc0a9821707c2 0x2060128535016e 0x96c608814b04dd) (w 0x1be401a898f0456 0xd2433d85ab0cf6 0x140c0408739100a 0x85c01284fb00b6)) (q (w 0xf8405b802f02a6 0x25ca012c3730a6a 0xa017c27d04f6 0x9f437a405b842a) (w 0x6cc1e98973001a 0x1f1c60840818006 0xf840d98081015e 0x16e02d80250a6a))))) (q (q (q (q (w 0x20e41e9833d08d1 0xc01281b300b6 0x6cc017836e80b7 0x54e2e082a68147) (w 0xc051827d12e5 0x1d9c0a94215804a 0x25cc03a83d282a7 0x85e01280030146)) (q (w 0xa9c4ef8ac50601 0x4fc25085c10746 0x2447283e11286 0x2fb45ae80e901d6) (w 0x85408b895b0086 0x85c0be897301ee 0x20429a81b300b6 0x2dc00180a307a6))) (q (q (w 0x85c0be8153004a 0xf4c47281b30a6a 0x16c05b80030146 0xe1a02dc215004a) (w 0xfd4021808181f2 0x2fc032819b1402 0x2c039809514ba 0xf4c4b9821500b6)) (q (w 0x2dc01281b30146 0xa1414e405b8006 0x2fe1ac881e80cb 0x7cc05f8acb1135) (w 0xb7c1a5823304be 0x6cc1938bbd06e2 0xc01780af0a56 0x17043cb82a6805f)))) (q (q (q (w 0xc02d802f11ca 0x2dc012853507c2 0x2a0c06380b6805f 0x11a012c025005e) (w 0x1812017c68b0842 0x11e012863f0b7a 0x331202dc28112a9 0xbc0d982cd0e1a)) (q (w 0x2de0d98dd4805f 0x1a6465482050325 0xa4c5e387af0e02 0x147405f851306f6) (w 0xd8441a8acd067a 0x14ac0d982df05fa 0x2dc193802f015e 0x31e21087f71056))) (q (q (w 0x31e06381b30315 0x16c28389ef0019 0x17242da80350c7e 0x16e1438025119a) (w 0x97c31f8d3d1651 0x171401a880f12fe 0x201405780250b92 0x10ac261805b0376)) (q (w 0x31c01785eb0bce 0x10841208233050e 0x6ec5ea405b816e 0x331402d80c70842) (w 0x37dc2fa405b80b6 0x244c6e540b783ea 0x62402d8469005e 0x1324016405b80b6))))))) (q (q (q (q (q (q (w 0x2e2063c0250c6a 0x390a05cc0c107f2 0x1dc05d88e5012e 0x1040d983d31286) (w 0x25e02d89731506 0x31c01686430601 0x25c0a380750176 0xf4c4b9811b0082)) (q (w 0x16c0d980251506 0x30641788f8812f 0x2a0a063c05b12e5 0x10602d80c70082) (w 0x51c32186350601 0x2a0c02081b30236 0x8c41f740c780b6 0xb41cd83870172))) (q (q (w 0x46c0a080f9018e 0x25c1e98a830082 0x6cc02d8973004a 0x1062e080ce805b) (w 0x130c21580b991ca 0x25c5418973005a 0x5a4278402d80b6 0x3204bc02508a2)) (q (w 0x9404b80c79a32 0x25e02d83d3005a 0x16241cc842b0795 0x10c2e085b511f6) (w 0x16c47289731506 0xa9c03280348237 0x25cc08d85c10b92 0x250c28f805b11ca)))) (q (q (q (w 0x25c5418bb30a46 0x29d2032c05b07a6 0x45c07b8bb31286 0x2a0c04b852300ca) (w 0x19602d897307a6 0x2f8204bc2951201 0x5e42918bb30086 0x6cc1ec800d01ee)) (q (w 0x25cc1e98a83005a 0xf4c03289a500b6 0x3722032c02d00b6 0x2f2422d411b8246) (w 0x4fe1c283f507f2 0x116c5028385085d 0x130c21580408283 0x16c47289731506))) (q (q (w 0x4fc075845a828f 0x54e0128996827f 0x5f61dc802d0746 0x226a020c05b0081) (w 0x1740f986c9064e 0x11c413081410c36 0x10b4142852b088e 0x289408081630856)) (q (w 0x128c24d882b11f6 0x18fc117822d012a 0x17142e480c1006a 0x2a0c0d980250b82) (w 0x239403289290da2 0x34039814702fa 0x16c4b983d3005a 0x112409f83868203))))) (q (q (q (q (w 0x128c24e80430c76 0x51c08081171456 0x1940d9802502fa 0x16c4b983d31506) (w 0x4fe11788a88203 0x30647285c50181 0x3ac0a6414180b6 0x3dc4f7849f070e)) (q (w 0x167a0a3c025022e 0x127c075819b0466 0x50431f81b3004a 0x33a075c0f7022e) (w 0x2ec2e0809b050a 0x23940d9813d0186 0x17d42a4859a8137 0x15f432487930f62))) (q (q (w 0x33c14284a70bd2 0x325c29582930b82 0x11fc04b860f11ca 0x26c061ce4300b6) (w 0x239400280eb0992 0x1b4403b83fb07e2 0xb402d8bed070e 0x45c005810100ca)) (q (w 0x940a0863f13de 0x26e2638a748017 0x2394075c5ad0081 0x1de404b414d80b6) (w 0x24dc1428e1f0bd2 0x14ac55087070082 0x5342e4803513be 0x1b4423f88e5024a)))) (q (q (q (w 0x13240a580e9064e 0x51c0ce81a5094e 0x26c1c3800b00ee 0x45c080805b0366) (w 0x940a0863f13de 0xf4c02d897301ee 0x2fc41bb400b80b6 0x14ac04a8a248083)) (q (w 0x17241498219006a 0x11fc30781a70d9e 0x25cc0e381630082 0xb4005800d1252) (w 0x1b4419684fb11ca 0x1456a8bed012e 0xf4c0a0802500ca 0x8bc415404180b6))) (q (q (w 0x16c0a0800b0082 0x50402d800b027e 0x26e02d80b88083 0x1c8205cc5c111c9) (w 0xa2c26585eb00c6 0x1cc08081b30136 0xf4c016800b001a 0x194020805b12e6)) (q (w 0x26e14280348083 0x28040d28063181d 0x18e4b983d30366 0x25cc099813d0185) (w 0x2394261838707f6 0xf4c2638bed186e 0x390a074c05b0992 0x1407480bb012a)))))) (q (q (q (q (q (w 0x4040d9806311ca 0x1cc03286d10282 0xf4c016800b001a 0x18e02d804112e6) (w 0x3404a8e4311c9 0x16c4b9802d0016 0x1cc03083fe80cb 0x30a030c97307a6)) (q (w 0x18140758061186e 0x4cc09c813d06a2 0x18c03280bb11ca 0x1b44006838700e6) (w 0x131c26483d312e6 0x6cc00580410986 0x504080802d00b6 0xca005c05b1506))) (q (q (w 0x3402183bf00ce 0x27e456f819f1766 0x940b7844f00d6 0xf4c541802d0366) (w 0x2c31d805b12e6 0x1cc00281a08067 0x1600581b302d6 0x25d40b380f701bd)) (q (w 0x2a0c005802d001a 0x12020c05b07a6 0x1044b98033068a 0x16005805b07a6) (w 0x88c03782ab0645 0xd140a1800d02d6 0x2c01681b300ea 0x16c4b983d31506)))) (q (q (q (w 0x17244724005800a 0x1854254858e8017 0x6c06b402d886e 0x252465e8547074e) (w 0x1e3c66780510226 0x2dac37f87610e8e 0xe9c2a340338526 0x143c0f78275091a)) (q (w 0x308c00c82ca8083 0x10e08986c102f6 0x1044028c76100f9 0x100c203877480b7) (w 0x2f32030c22900fa 0x2234402829f02de 0x21041738a691236 0x41c46681c109a6))) (q (q (w 0xb2a031c0251192 0x9429b40658526 0x1be15d803480cf 0xf5c01a8397009d) (w 0xbcc2e085c90b8a 0xcc2027c0250f52 0x10ec0b184890812 0xd2039c8f311ae)) (q (w 0x224410409586c6 0x8ac16840899152 0x28d42e4803503fe 0x238c03384d30766) (w 0x237445282f50bae 0x2bc01288e70aea 0x1b2c35a82428177 0x2c543b2815f0e3a))))) (q (q (q (q (w 0x16ac5c740c380fa 0x3a62088b8e81bf 0x22cc46b82ef1069 0x37e17a80de81d7) (w 0x183438e8b0917e9 0x104403e894b0eca 0x2bc07582f501be 0xf434f86ae81bf)) (q (w 0x123406680f5002a 0xd7c09381290916 0x1c7435a87410a16 0x1e4c5f5894b066a) (w 0x183c629891b0f3e 0xbd406f803f1556 0xd200ac0af01d6 0x20942e4803d81a2))) (q (q (w 0x175c0568015020e 0x19c075802505ea 0x56057804f0176 0x2cea066c0af04b9) (w 0x1e7c246864f0afa 0xd40ff83750e92 0x16d408382f50b92 0x5441588ff119a)) (q (w 0x5602780bb019a 0x30c0bd84110ea9 0x20f400840bb94d6 0x13540b18553099e) (w 0x1d1459784950902 0xf8c01940118876 0x1bfc3b0832f00fa 0x23b443c889114d6)))) (q (q (q (w 0x235a008c011108a 0xce442883500c2 0x21bc0a8877b0e51 0x281c1a5833f0ffa) (w 0x207428285c9006a 0xb7c176813710ea 0x540498033056e 0x223206fc04f004a)) (q (w 0x233c42088750176 0x13c2eb82ef015a 0x2ee01282b70126 0x3d643780611119) (w 0x252c3fe841d05b9 0xe3c01f870f0c2e 0x40643a850510e2 0x6c03e81450a85))) (q (q (w 0x2ba40af86b30ec2 0x3c446788410dfe 0x1844b18a6b0526 0xadc05d80f50202) (w 0x5404980670066 0x1f606f804f004a 0x19dc5c7805b0e35 0xc9c031405b8b56)) (q (w 0x21d402d803f18a6 0xcc2eb82ef015a 0x9400a809300ce 0xd2031c0df009e) (w 0x141443885c91722 0xa3c14f40bb90ea 0x20c0ca817f12c2 0x2ec03088411146))))))))) (q (q (q (q (q (q (q (q (w 0x13c03e830700c6 0x134c01280150126 0x1bfa031c0df00ce 0x258c535840300a2) (w 0xfc4eb871680a3 0x208202dc05b17f2 0x14440f805b1722 0x20944f685c9006a)) (q (w 0xcc06f8063103a 0x19c15b8093009e 0x2ba2028c015004a 0x16e4b18293081a) (w 0x1c4c5558bf90d8d 0x28436286c1126e 0x172401a805b1126 0x23fc43d88cd05da))) (q (q (w 0x24c15b80511056 0x56012804f002a 0x54017c02f1505 0x2eaa028c3e1002b) (w 0x10cc5ce405b8bb2 0x1e7c33f8abb0c1a 0xbd415089350e92 0x1534101885280c7)) (q (w 0x15d461a82a10d02 0x3ac473407d804a 0x9403e8a348107 0x1184231860880fb) (w 0x6c077873f0886 0x57c0ad867f091a 0x1d5457081af0e82 0x234c0618411176a)))) (q (q (q (w 0x18c4678841111a 0x175c03e810705de 0x334113808305ea 0x13c012805109a6) (w 0x23ea031c0af002a 0x23342e085c9007a 0xf60578a8300c6 0x2dba031c54d16f5)) (q (w 0x158c2c0407d8a9a 0x4c06e40838aba 0x1d6c09482c90a86 0x1d040af86b50e02) (w 0x2a5458b8c2b0e92 0x18e34080628027 0x2ee5fc89250141 0x171401a84b310fd))) (q (q (w 0x33643a85050b92 0xe24031808311a1 0x6142a1406385da 0x1ad43ad81270192) (w 0x4c3a487410d96 0xbb454a8b170eea 0x184467884100c6 0x13c1138033019a)) (q (w 0xadc2698093002a 0x4e01e802500a2 0xd2019c0a10129 0x17242a688fb1a26) (w 0x4c46685b50b82 0x1eca009c02f002a 0x17740ff807907da 0x16846148035035e))))) (q (q (q (q (w 0x13c2e085c90fe2 0x74c3f680250fd2 0x19b40d740158026 0x122a01ecc290452) (w 0x24dc34a89cd064a 0xf400a87de80a3 0x1f6c01287e9009e 0x560e987ed0fce)) (q (w 0x1fc41b1809b1c3d 0x1ecc208841b0d96 0x2c4411b8aef0e92 0x543f140618726) (w 0x325c72140158026 0xadc07f87db0b42 0x4c3f3802503a6 0x5400987e3060a))) (q (q (w 0x1c6c208884c802b 0x60a031c677171e 0x1843f7851501e6 0x13c03387db056e) (w 0x1fb405787e90fe6 0x1f9c0098025002a 0x305c16640618026 0x18600a80610366)) (q (w 0x1f6406581db0f65 0x172437e841d006a 0x1fcc03682290a8e 0x20e3ed80af0fbe) (w 0x1fb4041898d0599 0x943f480610fea 0x1f9c00a804f0026 0x2e0c1c340138026)))) (q (q (q (w 0x24b449180fa802b 0x1344022803903ca 0x4c01283db1186 0x1141e0843080c3) (w 0x9434088c307b6 0x2fe401a40458026 0xd41698a2e8107 0x3262198944812b)) (q (w 0x56c553801b0521 0x1e3c061896302be 0x228c46681bf05ce 0x170414988cf1082) (w 0x41c0568505059e 0xde467040c38aea 0x7fc5a18add05be 0x182065c6810586))) (q (q (w 0x91c06580c305fe 0x15d40838067009e 0x1f4c3e2404f804a 0x161c022847b05be) (w 0x172409780458026 0x41c0278035145e 0xc2027c0250aea 0xf42030c1ff1696)) (q (w 0x21d417380a1124a 0x8ac46488a300c2 0x945e580ad0b82 0x112027c04f0026) (w 0x172409788c9020e 0x940278035145e 0xbbc2a78a12808b 0x27a40128a350b6a)))))) (q (q (q (q (q (w 0x540264045808a 0x13a41be82d90922 0x1a042a68b1f07aa 0x4c00ac4d30c8a) (w 0x4bc2a68572809b 0x94340804d006a 0x13602280670026 0x1bdc01a80d1131d)) (q (w 0x1b0424381ae809f 0x13c43a8dc50e26 0x1bdc01a8107065a 0x16d417780e1007e) (w 0x263c0098025146a 0x21d417380ba80c3 0xd4030888d009e 0x16d44f486f705de))) (q (q (w 0x19c022804d146a 0xe5c01a4045804a 0x20944f6804d8b92 0x289a030c0450026) (w 0xfca022c061008a 0x2a0c022406184fe 0x2861448650808b 0x9ec11f82bb1119)) (q (w 0x4bc05680350b82 0xadc00980a113da 0x28602280af004a 0xfca056c27b07e5) (w 0x263c37b80350506 0xbc02280af0142 0x11605780ac805f 0xbc3f3804d0025)))) (q (q (q (w 0xa6401787e70306 0x8040064013805e 0xac4af817102e6 0xa6c635402b8386) (w 0xbe11581af0066 0xce0fd80ed0db9 0xf9a026c93f11d5 0x7fc39740a186aa)) (q (w 0x17040688898815b 0x2ee0098003111a 0x23242e0827f158d 0x30e0098003004a) (w 0x30c015c4af0055 0xac2061c0130006 0x78a065c5c104fe 0x2c43cd40cd9a3a))) (q (q (w 0x6343ae803f118a 0x32c13f821d019a 0x7fc50180c30586 0x14dc05d80130006) (w 0xabc04c40bb804a 0x2b746708d1d04fa 0x4c3408307185e 0xb4447d409983fe)) (q (w 0x233444985c10456 0xc0ff80990176 0x2ee01285370026 0x6bc08880ed03e1) (w 0x1d9438e86cb1732 0x1c442a3815b02be 0x21f463587bd083a 0x18da061c8751076))))) (q (q (q (q (w 0xc282827f0442 0x2222065c0bb0026 0x44c564888d007a 0x14438b8bf8819b) (w 0x44c01e88d70cae 0x123206ec0250126 0x1b1462289cd0806 0x22cc451802f0452)) (q (w 0x4c001802b01ba 0x24c06581130a6e 0xfa015c0250176 0x1c4c26b80a11762) (w 0x1b0c36084fb0e0a 0x1f546118ae9038a 0xa4c089824718da 0x235c2e089171212))) (q (q (w 0xa1427540dd895e 0x235c2e0891701ba 0x4c00184af1166 0x33414981130a6e) (w 0x9405d80930056 0x27c14840dd8196 0x56c0af835f188a 0x2c4c38b875f0036)) (q (w 0x195c2b780511292 0x44c01e884111ae 0x3112028c2930126 0x228c04fc22902ae) (w 0x33406e80511166 0x4c00182470056 0x2ec04980cb0226 0x24945fc402b804a)))) (q (q (q (w 0xbe0128093005e 0xfc0bd87130ced 0xbc4498a6914d6 0x233436485c111f6) (w 0x44c01588ff1152 0xc05d80930196 0xae01285370026 0xbec0ff80311685)) (q (w 0x2262017c0130d02 0xc644685c1072e 0x21aa028c3971101 0x304400b8239174a) (w 0x2ee2e0822b072e 0x8e46c88c9d09d5 0x94049822b1822 0x21d2065c0bb10ea))) (q (q (w 0x44c06540bb8176 0xbc04980310176 0x264001402f804a 0xc601285370026) (w 0x3e46e384ed0275 0xb9432d862d09d6 0xfc53482df05c2 0x22bc08f88110f76)) (q (w 0x4c2e08681072e 0xa4c01282a90226 0x129c2568051005e 0x1704012802f0552) (w 0x107419c87c08133 0xf411485470822 0x170404c80510226 0xf6012802f0552))))))) (q (q (q (q (q (q (w 0x138409680810345 0x371c12784ed07aa 0x14627582390476 0xa4c01282a90226) (w 0x47c40284a70026 0x9415481130526 0x2c5412584a48103 0x47c02888048133)) (q (w 0x9415481130526 0x32fc00140518026 0x2ee0098c2507aa 0xc3c38980430399) (w 0xcb41498c1f1762 0x29a401682e1030e 0x1dc1ff85b1007e 0x264208804b084a))) (q (q (w 0x233c1ea80bb11a6 0x13345d980811082 0x44c149811f100a 0x14461283dd0552) (w 0x4c00180250a6e 0xc401e88a310ea 0x14dc0098003005e 0x23ea016c02b004a)) (q (w 0xb446685c1072e 0xae00980030056 0x2ad4306865514cd 0x1c6c49b87610c9a) (w 0x3445938bf90e2e 0x209c41a84af1042 0x34cc031402d804a 0x9441384af13da)))) (q (q (q (w 0xfc19689c2805f 0x2c9c40e802f14ce 0x12bc016881f01a2 0x27b44138821106a) (w 0x27b44158397004a 0xc01285370056 0x1d4374402b8026 0x364006838702d2)) (q (w 0xb64b6805f0a0e 0xc0e382a7021a 0x170429b81b30026 0x25cc1e9802511ca) (w 0xa14016402f8056 0x170401788fb005b 0x4c00188e50a6e 0x25cc1e980250366))) (q (q (w 0xb44f6402f8056 0xf4c01281b30a6e 0xc017802b12e6 0x44c032402b8026) (w 0x4c6898002805b 0x263c015802f8a9e 0x78444f402b8056 0x15d4448888d1592)) (q (w 0xf608981c88063 0xfe08980731139 0x14fc12082210bc5 0x10e141801303ba) (w 0x21ec4f1838f1871 0xac05780930876 0x33b45cf4051804a 0x10ec0288113097e))))) (q (q (q (q (w 0x9401580af0126 0x12fc44840518afe 0x15fc02888790322 0xa0c0218c090002) (w 0x4c01289130cea 0xb3a028c02b015e 0xb7c5ea8505168a 0x414081dd06e2)) (q (w 0xac05780930026 0x244c009405f804a 0x18c15d805e80c7 0x146015805100ce) (w 0x4c489804308d1 0x4c48984688087 0x224c53c8a5e80bf 0x2f5403c84ed0376))) (q (q (w 0x88450b8a490262 0x19c5de8913159a 0x10c02f82811ba6 0x1440d9852b0226) (w 0xac05780930026 0x10e0098003004a 0x10c4c7402f805e 0x2e5c5f5402f805e)) (q (w 0x299c16f8837095e 0x1fc1b889db106a 0x1fdc000828103ba 0x24c033882b1226) (w 0xbc012802b015e 0x1502021c0130006 0x2e5c5e382f9132a 0x20d441b8241095e)))) (q (q (q (w 0xa0403f89db064e 0x244c3fb805f0146 0x24c02181b31056 0xbc012802b015e) (w 0x3332021c0130006 0xc021833f0b52 0xae017802b0026 0xbe43782f71139)) (q (w 0x151c1d3802101ad 0x1d842468cbd0592 0x310c287815f02f6 0x112c37787130e36) (w 0x10e174832d175e 0x3424880e50155 0xc0467280b308f2 0x2d542c984e9142e))) (q (q (w 0x2c7c4fa8d13040e 0xac01286810a9a 0x19c00980010006 0x4c001802b002a) (w 0x30c442405180ce 0x15d4438886f13c6 0x138446a862e80bf 0xe74672859d09da)) (q (w 0x2c7c11089f5040e 0xc01580250a9a 0x1f52031c0670026 0x19644e883515ca) (w 0xac00a806300a1 0x5603380130006 0x14608980db10e9 0x13a021c4af0085)))))) (q (q (q (q (q (w 0x184001404f802a 0x13c030c98f0026 0x2afc5674015802a 0xa842f08cd7001a) (w 0xc01580250d02 0x2be2012c0670026 0x13e00980030056 0x52031cdf9006d)) (q (w 0x94030404f809e 0xdc200ac04f002a 0x414081dd01aa 0x19c00980030056) (w 0x244c0014001802a 0x600080150026 0x403f89130071 0x5403380130006))) (q (q (w 0xc15d80148003 0x2422000c0010026 0x45d440039026 0x5600089f28027) (w 0x221448f832d1541 0x3fc0b640259166 0xe6591831e8057 0x13e47f83c90395)) (q (w 0x215a01cc11d0071 0x1c145db831705be 0x8f2030c92f0d86 0xcd40b084bb096e) (w 0x14041e781cb17d6 0xb54003889f0c1e 0x20f4444889d10de 0x17342ac8893112a)))) (q (q (q (w 0x2f7c00387fc80cf 0x1ce0e584fb0a06 0x58c039800710f5 0x18a039c01300ce) (w 0x1bfc1af8ca90416 0x2c4c19483a90e36 0x221c14982e90742 0x72c28088511216)) (q (w 0xe82031c1630b92 0x240443d8077865a 0x72a031c16300c6 0x22a445a807f8a02) (w 0x58c039804f00c6 0x13e2ac801300ce 0x137c20584091655 0x2b429581130632))) (q (q (w 0x1b4423f843b02c6 0x13c002810312e6 0x182027c5c9006a 0xae0b1832d0056) (w 0x18644980cd0ae9 0x19e43d807f110d 0x44c039c6050ae9 0xd402784b280ff)) (q (w 0x1c43c404f8b92 0x7340f782a48103 0xec423287a7055a 0xf3c38a810f0742) (w 0x29a419681591386 0x20447a860f175e 0x2114009887905d2 0x206479889111da))))) (q (q (q (q (w 0x21e403f804300e5 0x1f447588f5002a 0x229c47989290102 0x13c42288ed1122) (w 0x21d45d788d88087 0x13e451888d11ae 0x446b80390d79 0x1ce00086828073)) (q (w 0xa4c3c781530ae9 0x22340c788750cae 0x12bc01e40818086 0x20600980808133) (w 0xae35f802b0069 0x236203ec08100f9 0x2eda015c8a30056 0xac43a865700fe))) (q (q (w 0x10c451888d11b2 0x10c465807d0102 0x53a015c04311ca 0x1c4439184bb04e2) (w 0x11d402e4043810a 0x127c56a814708b6 0x1f600081d70c7e 0x130c2d8862b0cf9)) (q (w 0x10c3e8807d1286 0x72c27d84fd09fe 0x259c19480ff0aea 0x3143c787f1064e) (w 0x2d7c159835b0742 0xac56d81631102 0x156456d80630b82 0x1ec15140438056)))) (q (q (q (w 0x1f1413b87230612 0x3fc56a8bed00fa 0x15d446c84a70976 0x2c4c3f38327182a) (w 0xe8422e80770bae 0x21d432b829301e2 0x234c467884111ae 0x4c16781630086)) (q (w 0xac66280010056 0x33a021c02b1342 0x10a031c0430056 0x1a2021c0630172) (w 0x30fc3c786c30c8e 0x10c4f84063807a 0x41b6402b8056 0x1512015c02b0087))) (q (q (w 0x10aa034c4130a1e 0x75c03a84cb0dd2 0x2c6c0e681ee80eb 0x15143dc87cd0356) (w 0x23c04286c10ec2 0x2644389871b080e 0x2ac203dc32d1762 0x16ac6168525125a)) (q (w 0x1da400e80ec80fb 0x17cc18581ed04b2 0x56c27984330bee 0x6b44c8814b02be) (w 0x1c4c3d886e70d82 0x312a03fc00106ba 0x7343b5873f0082 0x23412a83110352)))))))) (q (q (q (q (w 0x19a427d850b00fe 0x1d043d887a70ec2 0x1c4c38a871b0e06 0x10619684d306ba) (w 0x199c3348c890aa9 0x1b0c36087a70e26 0x103c1e689ac80ff 0x1cdc3b083890a8a)) (q (w 0x1c4c38d87770946 0x18fc518835f01fe 0x251c32540818002 0xcd412487570a8a) (w 0x1dc2046c94b0976 0xf3c051c58503be 0x204138808d02b2 0x252c03084a70976))) (q (q (w 0xac2ac889f0c1e 0x21bc44e883d112a 0x223420e808505aa 0x21bc3df80591126) (w 0x20600985cd0056 0x29fa046c10f01d9 0xac4b485ab04fe 0x23344d988048157)) (q (w 0x24b442e85c909f6 0xd4616807d0822 0x16ac53f82690156 0x1f6040802b12d2) (w 0x29c03486a100e1 0x57c35487610412 0x1944c887190e36 0x10740dc832d1762)))) (q (q (q (w 0x1f54636891f0526 0x1512038c84f110a 0x1d840c380a707d6 0x12ec25b81cd0d52) (w 0x75408787190e36 0xba43918a3106be 0x214448587d71a7e 0x142c0e740a7910e)) (q (w 0x2f1c33380691636 0x1c5438d87a70ec2 0x29c196860f1762 0x1dc0d4807a814f) (w 0x1c40538c6b11be 0x1ee0ad808c80e3 0xcb42e5870300ae 0x1c4c149807714d2))) (q (q (w 0x13c43a865711b2 0x1564038884111ae 0x1a5c104829680e3 0x28417087090d1a) (w 0x3b4371408d84e2 0x261c08780a78436 0x56c04680ab94d2 0x247c149806502be)) (w 0x213c44287d518da 0x294c01b40659212 0x46c6dd1c0e 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,223),(1,206724829847640),(2,1761313),(3,16980516919),(5,12885286945),(8,163143958738434756716927394128416786034158370822496278),(9,1892535),(10,1499250),(11,131956093378672),(15,1400686012351053880),(17,299607786041985620508739362830),(18,6369300612286909530330409959120922),(19,986406528108871734),(20,127005874454574),(21,9150625511933514039327),(22,93695994163116321102151711),(23,74961444560395733250048058),(24,623996741244392054277911879738),(25,252553672137058329290067755014),(26,1425454),(27,767611684168065468537604784168),(28,41211057874465329066523900100022575182),(29,14564114486),(30,284753715345052498620269723679),(31,5030577379782221039558510847983647),(32,163886674865780898444636440510889179952540165744099359),(33,1892466),(34,15436619951),(35,1040451375119589511),(37,16107307089),(38,981886979790856219),(39,792357796619728951528634564640),(40,66195551632414177451302935),(42,321026965525019457111936381779941646952060755439140870),(43,1414163272303001611),(44,139104395943991),(45,309514329630174497402702463008),(46,544759510679549847462585991314),(47,337595668729141414862440561909021244915743),(48,614082944101285424735499583519),(49,20106906138682655983248190103999471642),(50,188591442604578100068548882371967736610387295557910559),(51,623976789282287359651270090778),(52,12987070831176561827872),(53,8191345281056015335538),(54,594240538555127000283929116703),(55,12953542702),(56,12656157506988349125906016689145319279601758893324677396299807),(57,246),(58,72845861012835506721005710),(59,309521584070432314625576140826),(61,1002749265506292325988241170442),(62,344406966280491758230499717477302037381151),(63,47688589949600865887421361940374765600),(64,337600155664656019985324084040561464705055),(65,11806758416042317692960),(67,9664061455),(68,9150449851754152353856),(70,549916411850402478222559125448992710000674),(73,14362787926),(74,76170370280931170084716575),(75,138551351017505),(76,2454456317570696583682623694700575),(77,132503030603822),(79,2454411749009051605876224420995094),(80,6368961371981203983421693099384878),(81,2535578530763325079263331691855912),(82,8523395679382079324310),(83,1697294128258161393670),(84,8486502173637977514081),(85,93546610413870727978087504683636722763487234643607562),(86,127005875363985),(87,1581239),(88,1134992873239355453),(90,916177787583101432530488442964),(91,4126059831970073725396718970026599521905401890),(94,126456051654710),(95,837755299107913761),(96,15436611617),(99,8191345281052122955910),(100,63774084003459423694667790),(105,846853145309220565352855535686),(107,2028471242300489109506482273075206),(113,14942407690241203429452),(115,4888632709881555368296136372732039),(116,596758430023418982762189094944),(118,1823976541990764550),(119,1841990940500246534),(120,299616248301339463385859964953),(121,1139543212379824242),(126,4192877687674215211631825992392432482469347382),(129,14362001441),(132,11437526309087280939033),(138,1805998431794724936),(141,3154386969),(144,74356870844021537101635699),(145,6509830169),(149,1116992768381034553),(151,1966127),(154,58031317285805668635426830),(164,1824012830304206920),(169,1892567),(170,1747451636638908488),(171,217903744039531901117022855190),(172,36574286156377732552253472),(174,14942272545964605792262),(178,222846737750257574251306500102),(186,102265051635847),(187,119857237680263),(188,990879889489084564),(189,3383607),(192,114852565094406978030247963),(195,1837523629186318408),(196,106112536551457),(198,1135043461646295155),(199,119859250315291),(203,1769933346462318598),(204,1135043453391888462),(211,309521584070553912365539541018),(218,15053047625036465766440),(219,1085494518487900274),(222,58492968948332319092419315865548873750),(225,1116995523670302840),(229,29319845736435318991872026),(230,15089702383366206349318),(231,504463087286976584),(232,15436562490),(239,14942425704640249831496),(245,9664471073),(246,23757373539),(247,15053106169082507141192),(252,102814673125422),(253,10847144907794660253702),(264,14351832620417824284678),(271,614076294640027436117242904608),(274,15052993577442286829597),(275,933918),(276,106690950599804599530684447),(279,1040437076837539873),(282,131954280882240),(290,1139547061341700211),(294,3288653839),(301,103366643802266),(316,14315123814493300858897),(328,193132550029904561722414415878),(338,517249969361716922252418954640481151582236),(339,1080969471202172961),(345,8855274924974552252467),(347,117659959230487),(348,986407080079573106),(350,132506721984672),(352,132506319544525),(354,1059735010793124028277760385050),(358,10470228001),(359,16107651130),(360,132502896591014),(362,9150449853955188408377),(391,284745856294081232413839851546),(395,94905288935630121780789279),(405,132506655113391),(409,215421213946507966182341214239),(413,14905428604010761609222),(414,106115422748817),(417,1085463728604979335),(422,594269254159215454343223762992),(427,792729752825061391),(434,6511203194343999572902320936321046),(435,569518308771631953293527474202),(438,15503966322),(447,1135033564565086301),(456,10551803340134145040398),(464,299616248522722925113529073690),(466,9298023790046486437952),(478,16980516897),(487,37783211921949166198521888),(489,12886179873),(512,1135012671697158205),(527,16644964472),(533,132505379938449),(544,7505328435577908255056601729613842),(549,299610809352780439751368302624),(551,120410953375858),(554,120410684416114),(556,309521584070576447957741568032),(558,36574175444400187866800160),(559,52177188857032322765828607333389271099),(564,10470162465),(567,9076784491345179459782),(575,136352327729185),(578,8043618185727237677083),(587,132506050994369),(588,869298093920813089),(604,86446239720557494717898774),(607,3914940843157395123115444261830678),(620,931007081019790585770514645048),(621,27808651527870649867649038),(626,4503237210804313755287719671758870),(627,963870379506655255),(642,16107618358),(643,1040428282691068039),(651,12550758446),(656,8191345281055948644467),(661,12214255649),(663,9150287688076464742427),(677,1085473625417654417),(678,15504007282),(679,15436898419),(685,12483674170),(698,14362820694),(703,981886983817388059),(705,37782916774043986778521632),(715,1085495067169652907),(720,1035928524911018015),(730,1884256),(731,10551974491763392094230),(732,1139537714217492667),(737,118207768879242),(741,1819515828954578990),(747,36574175444400737622622240),(749,136905372786877),(750,10551893412126692392977),(759,4237620758467613838740568924691081802153418784),(765,11584848044704326213661),(768,8043627195683057139855),(771,1108019662846050418),(777,62476170258213150600719049684406378530),(779,309521584070576445756839034909),(786,549711876443429936478341513354),(792,16712130674),(796,16577781874),(797,16577650802),(798,16577388658),(809,114852565094406981989965883),(811,1116998272918601785),(823,11806479192865622130720),(827,96723400707105666021908512),(835,13651153631026661179442),(838,1747451634491129890),(842,3449143),(843,3514655),(844,3547451),(860,8338914712451731021991),(864,3383583),(868,1116998272918749241),(869,3547423),(870,1769969632627982370),(872,105565598990369),(874,3187043),(875,66195551420748845068066905),(876,3186983),(880,777456570030584208179836862504),(886,277328793864097632645758074896),(887,19647258430245742634549270),(889,9150566947541339070491),(891,1884207),(894,106390084357094681826557981),(896,3547447),(897,3383611),(898,3416379),(901,986406525491798130),(902,132504104468637),(904,3579064710499651502097),(910,3547457),(913,19647110820264355939172366),(914,16174669990),(920,136349643120727),(922,986406526230118514),(923,3383631),(924,1135026959375114318),(925,3187027),(928,3383639),(931,3514711),(933,1085497268072161425),(937,3514715),(944,3514721),(951,1445719259778662482),(955,8523395679932774531207),(959,9298275989428407902297),(960,1884334),(962,3416435),(963,3449203),(967,26296202859679909463449626),(968,3579060206902842753046),(979,3416445),(981,8117436675131752792212),(984,3383667),(1021,8191345281052122964082),(1027,103366643810350),(1037,8523382168583801094294),(1049,13909362977973501091862),(1083,1085493966584332334),(1135,1134986279256711183),(1138,12885540897),(1161,106114617417881),(1162,8191178623677325320289),(1166,777502511240898437642916806682),(1179,3449209),(1181,16174686254),(1185,119311441690777),(1186,26599578134303431016497166),(1188,284752808613717738307371589654),(1192,309521584070535900715809177632),(1194,96768768483467),(1198,41875712444584986988392238206501191712),(1203,8855301932278463569979),(1204,9335169526510470668403),(1209,12886081569),(1212,11437526296992653131814),(1213,11806479192865622130736),(1219,309514328670813196232205615135),(1223,1966310),(1225,1085494517279621265),(1227,15503966423),(1228,8458373909005213131386417303740447),(1229,2892097),(1232,16107913306),(1234,120407060603014),(1237,2580767),(1239,102814874558598),(1240,16913318012),(1242,36574286156395326617550880),(1247,29319845722916825407553568),(1248,36574286156372784414244886),(1249,36574286084320138514333728),(1250,11843354666614263267366),(1253,36574249186331140179812377),(1254,3449175),(1261,139101174358176),(1264,139103053766856),(1265,1117010367546597430),(1268,15436611648),(1270,1966110),(1271,9076798001594171072659),(1272,16107700288),(1278,106114617442461),(1284,74357276834540539056701554),(1297,56830298138663674387236916285111795743),(1299,1884190),(1302,12885426223),(1303,12886327360),(1307,981870487116439579),(1315,138553096110173),(1317,57123921881760154756759566),(1318,139104395796656),(1319,9335174027361318961352),(1320,2332704912893443004169322554933270),(1328,9298276032865023705202),(1330,13872496542762679066649),(1331,1135043453391888414),(1332,309519768837001462063827255318),(1333,11437499272096421175318),(1334,37781108803955435071840270),(1337,135797739798606),(1342,15167873163),(1344,15167774859),(1345,12886147105),(1346,139104396001450),(1349,102815478431790),(1350,139104597450972),(1351,864791192133902366),(1356,9335169526510470766707),(1357,139102986403957),(1360,11585073225236054728730),(1366,1693481561116835896),(1370,12987052816778924843040),(1373,13872496542762007986201),(1377,842273747041992818),(1380,1117010367815032890),(1385,12987016787981636984849),(1386,69823657419017042332819571),(1387,9076798001593970139286),(1389,136355548954703),(1396,16926990841650492131688462),(1397,15168135343),(1401,1072109273214080734491128037431),(1408,8191340768109532520602),(1410,12765709902292852490266),(1417,16926990841650492131721238),(1418,29319698112917294823981078),(1419,26599578080272879938953242),(1421,12987052816778052313120),(1422,11812323374),(1427,1116998272918429726),(1430,96768433111086),(1439,10551929453568162258970),(1441,9076635854963142344819),(1442,284752505349182113926925770781),(1446,15503081502),(1447,1400667868462891030),(1449,1711502556964552764),(1455,9150666030035837517881),(1456,616568496988527867829474181320),(1461,11437373169657520209951),(1463,139104396001498),(1465,36573843362462369485094944),(1470,1117025214578606255),(1474,85221816000646),(1478,9335052420824926757018),(1488,62870636662092568835793031),(1495,96718677800160054364004384),(1496,11806479192865622065184),(1497,121510733349021),(1500,32946106614362808659296262),(1501,1878069771875745852),(1503,132504104689824),(1505,15436824666),(1507,14020088512500852293692),(1519,139104395952285),(1523,16644882552),(1534,16711999710),(1544,846779546498056307),(1546,864776895597092923),(1548,136903762043084),(1549,76171514222288359344644211),(1550,1139513522277138547),(1553,10551929453568162258958),(1567,86441553801713007995387935),(1570,12987052816778589241376),(1571,74357424408490929508499590),(1573,7505368117057444026126415715549268),(1575,12618090910408166268950),(1577,309521584070535900715876286496),(1584,16711925943),(1588,217903744039531901117022855194),(1589,819734300642762767),(1601,12214255663),(1604,11806479223652350337056),(1607,122105197422654854925770786),(1608,15436529718),(1617,1040449725651321031),(1620,11437499272096421175334),(1623,11806461178467179749408),(1633,1080966175620202523),(1634,1966176),(1639,26296202859679909463449614),(1648,11745411214),(1650,16980394159),(1655,139104396050608),(1662,1017933375103950986),(1676,999920078253432971),(1684,136355549880537),(1686,385054),(1702,6863017558367844614290),(1734,309521584070576447957808676896),(1736,8080516174183870578843),(1764,786479),(1769,869298093920878737),(1776,123617277192009961460531234),(1783,10847144909444330348550),(1785,15089981642828732096546),(1807,139104395854000),(1810,139104395591837),(1821,13651113095329869389874),(1825,1425487)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2548191 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x2ce24f84510019 0x57c38884a70eee 0x18fc04680ed0092 0x15d407f810b021e) (w 0xba41388ccf15d2 0x214448587d70526 0x2e60008559110e 0xe642288bb3018d)) (q (w 0x18fc2518777093e 0xbc462940bb8002 0x1ff405d805f13c6 0x1fc2ee839101fe) (w 0x20ec01d87bd04e2 0xcb400985cd0056 0x23201dc60f0102 0x84c1d881e903be))) (q (q (w 0x261c62983cf0aa6 0xec14982e902b2 0x156405c832d0c1e 0x173403880650056) (w 0xee009808100fa 0xba403b81a914d1 0x19401d8c6b11be 0x20403e85cd00e2)) (q (w 0x57c03d403b8026 0x236403b8a690b96 0xec42088750cae 0x17342ac807100ca) (w 0xee03e80810026 0x11941d887a70549 0xf3c0ac805f8e2a 0xa4c5d78a6d18a6)))) (q (q (q (w 0x1b24042832d0c1e 0x23343e5890110f6 0x102032c8f711fe 0x1f140cc88d904da) (w 0xec2e488cf1082 0x1564040807d00ca 0xee009802b09a6 0x5543b4873b1895)) (q (w 0x1a458d84b70292 0x1ec449b87610c9a 0x1c4c38b871b0906 0x134c2ac835f00c2) (w 0x224c44688950056 0x2e82020c89d0c1e 0x1144222800d0856 0x75c0b280491036))) (q (q (w 0x20f42698401066e 0x28a024c14b113e 0xf3c0ac84bb0426 0x1512032c60f18a6) (w 0x22c20380ef03de 0x2c6c3f08049035a 0x3fc085810f020a 0x24dc4e086c50ebe)) (q (w 0x1bb4109820b0c96 0x225404e85cd006a 0x227c19a8269107a 0x10403080650b92) (w 0x224c02c889f0c1e 0x223444e886f05aa 0x17340158559112a 0x2212020c03b0026))))) (q (q (q (q (w 0x278c4da404980b2 0x159c2b2846f10f6 0x33bc208857d19ca 0x172401a82851c3e) (w 0x52c02483a110ea 0x1834239832709e6 0x27841c38a8d0cf6 0x25a42d58a990e96)) (q (w 0xe3420740498002 0x3b40ef808f082e 0xf342fc81ed0ed2 0x13ec27984f50866) (w 0x105c0e740598002 0x19a42c1854508ce 0x1d840348059137e 0x56c39b87b10f4e))) (q (q (w 0x1c5438d814b02be 0xa4c5d8830f0e26 0xb843764059865a 0x57c0ad80ab041e) (w 0x1102030c0590526 0x1dac39f850b03da 0x101c08580ef0a8a 0x6ac59f808b011e)) (q (w 0x1a5c3b08787035a 0x18401287090e0e 0x247c427890909a6 0x235c2e488850526) (w 0x1da439e8c4a804b 0x3f40ef8115095e 0x2f1c0348b1b0a16 0x1ec43d389370ec2)))) (q (q (q (w 0x1c4c38a87170e36 0x1bb2030c60f10fa 0x32245d8866f041e 0x20ec443832d00c2) (w 0x186269855910fa 0x468c86251601 0x1c8c1ab891c80e3 0x2945d980710296)) (q (w 0x7cc07f8575102e 0x25e45358b6b0bf6 0xd7c389817b0e06 0x1ee00082e90526) (w 0x1c203ac07900e9 0x3fc25183991766 0x1dfc31f807515d2 0x2c6c30984d9094e))) (q (q (w 0x1bfc0bd87610f26 0x1bb4109820b1952 0x2742e685590652 0x242c42882e90526) (w 0x40a888170296 0x82c076808c80eb 0x5ec4bc8a6b003a 0x56c03a8caf0e26)) (q (w 0xba4149855902be 0x29a00ec90b10a2 0x1c140d6891d0116 0x32a437f86fb0d2e) (w 0x42c08786ed0416 0x741d08b130652 0x1734428890b00f6 0xa4c01a8285013a)))))) (q (q (q (q (q (w 0x3bc0f7401d85d2 0x7a408784bb0aa6 0x5641e7815f02b6 0x1dc4c38a6918a6) (w 0xba400e832d0c1e 0x942e480610526 0xec04e80410092 0x156401585cd0026)) (q (w 0x12ec28780d6803b 0xf3c0af810f0d0e 0x1dc53487b118a6 0x23643898293065a) (w 0x13c43a86570332 0x9400e88cf1082 0x12404e85cd0ab2 0xac009803b0082))) (q (q (w 0xf3c0a8805e803b 0x1dc5d78c5302b2 0x21ec364832d0c1e 0x7447b88ff1202) (w 0x4c01d80410092 0xb3c00ec02b09a6 0x129c5568578804b 0x15d43bb863f073e)) (q (w 0x8045358b6b01fe 0x3401a817b126e 0x346409787130e2e 0x5c1a6835f0a4a) (w 0x4bc6f7403b8002 0x17e43c5870112f2 0x3b43b586dd03da 0x10cc006800f039a)))) (q (q (q (w 0x330c5c685251a32 0x212c0a5815f02b6 0x15e2007c001002e 0x8041cf87771a52) (w 0x149468c863f001a 0xd44b3857501fe 0x17241d0878f1626 0x22045af803b001e)) (q (w 0x2b6c01580170566 0x4c2e080010ab2 0x2d0a007c025003a 0xe42ba403b85be) (w 0x175a01cc8d7095e 0x234c0ff80390076 0x1c201cc64111ae 0x1ddc0528525134a))) (q (q (w 0x17ec0f980ff100a 0x5ec3818ca914d6 0x2d201dc0010526 0xdc37d87851536) (w 0x1b5436c873b03da 0xca460a868d0a4a 0xd7c6578273064e 0x129c25b803b0e26)) (q (w 0xa4c22e85d70aea 0xd401c88750cae 0x233c42088d7025e 0x134c2ac800f11a6) (w 0x3e012801d0056 0x246402c832d00c9 0x212c482888116be 0x156400985c115b6))))) (q (q (q (q (w 0x3c012801d0056 0x1c542e78bba806f 0xd401c804f043e 0x66446c812f065a) (w 0x74007803711a6 0x3e00e8cc5004a 0x282408880c914c1 0x153431c814b0422)) (q (w 0x3c021401d8002 0x36342258886801f 0x31a458a4025895e 0x12bc08984e50296) (w 0xa443881530aea 0x22a4459802b145a 0xde000800f1146 0x250c2e180e70165))) (q (q (w 0x27a01cc0010c7e 0xe42ba84af0226 0x28b401488710112 0xac01b83d507b2) (w 0x3c45188a91166 0x55400e8b16806f 0x1a42858403080e 0x1e441148ab5188a)) (q (w 0x28b4014887100a2 0x6dc45a8575095e 0x20fc015803701e6 0x22a445988891156) (w 0x228c11a800f1146 0x194c04b400f801e 0x390a00ec4fb077a 0x3c4728973015a)))) (q (q (q (w 0x2341f480e2806f 0x84c5e386670c9a 0x1364196860f12f6 0x1e4c00e8bdf012e) (w 0x5ec47d87a70e26 0x2dac2e085c90df6 0xdc29586c90526 0x1b44081855911ca)) (q (w 0x211c00283d308fe 0xdb400781c711ee 0x1724014401d8002 0x1d043b081bc8053) (w 0x169433287a50f5a 0x28bc0b482850bd2 0xa42958113045e 0xa9c3078589085a))) (q (q (w 0x2ecc29285c1116a 0x22a4257897309f6 0x445180050206 0x5a407b81788053) (w 0x22a454181b3045e 0x7445983d30052 0x8ba014c02b001e 0x147c2928a6108aa)) (q (w 0xdc3fd822e806f 0x3c45483d30056 0x3e0008029003a 0x1d6c55a8df30449) (w 0x2c5c58a86c1074e 0x12bc0a88b450b6e 0x3c122401d8226 0xae00781d08053))))))) (q (q (q (q (q (q (w 0x405486430241 0xe6007898e806f 0x2f402740298052 0x12bc38e8575006e) (w 0xf3c6c687af05d2 0x183c37b8035178e 0x7444d8832d17ce 0x1f9c08c8d4c8077)) (q (w 0x12bc62982df05ea 0xdc00485750b42 0xd42da80a9122a 0x7444d8832d0dee) (w 0xba403240098002 0x240c424887f00b2 0x25e201bc32d0b8a 0x1c4c149855f02f6))) (q (q (w 0x13c4688875043e 0xec1bf8009006e 0x2f9c2da860f065a 0xa400781d11362) (w 0x2ee2004c0390b9a 0x2c14332810f00a6 0x1e940d581ad0626 0x1ec436586990ea6)) (q (w 0xa6280878b0f12 0x26007800913d1 0x431e891505b5 0xdc08c87e6806f) (w 0x338201bc2df05ea 0x195a01cc70b03fa 0xd201dc2e9017a 0x3c37b85ab16fa)))) (q (q (q (w 0x3c4d8800f131e 0x1260a583648083 0x14e00089150e49 0x14c4cc8715009d) (w 0x2404a832d0c76 0x2f0c0b181cb17ce 0x1984007837f0056 0xdc054404f8082)) (q (w 0x112c257887500b6 0xdfc0e5804f0aea 0x2545f3832d0012 0x2f0c0b180410cc2) (w 0x16d4000802b001e 0x13e007898f001e 0x34c622873b04f1 0x1c6c30c87410ec2))) (q (q (w 0x19bc4e1855d0e26 0x233c01b87c516e6 0xe42ba85a111a2 0x2a448a86d70686) (w 0x42da84d3065a 0x181c27d8b52806f 0xb1c0a5828f00d6 0x4227863b0dde)) (q (w 0x2ecc22f89c28073 0x2b5c6238175094e 0xe407f87350572 0xcb431d844f004e) (w 0x1e9c389870302f6 0x9e000866f0e2a 0x14425780490ddd 0xec33780270aea))))) (q (q (q (q (w 0x2f9c19685b5006e 0x240158041009e 0x3c3c08001001e 0x3c4f4800f131e) (w 0x3c0e385b48013 0x2600789e90012 0x61a013c00117f9 0x4630402b839a)) (q (w 0x42228b60806f 0x8340f380328073 0xee0ee89da8067 0x127c25184451945) (w 0xb2a020c0010c7e 0xa4c535815b0066 0xf8c0a4833a8067 0x150c21b83a70042))) (q (q (w 0x2514001848d0a8e 0xf8c01583128093 0x2ad412981f7074e 0x1d6c016848d0a8e) (w 0x10dc3828695139a 0x251436186c50d82 0x12bc14981131846 0x1a5c3a38a228057)) (q (w 0x264c1658bb30dfe 0xac0438257051a 0x44c14984af100a 0x210443a88d7003a) (w 0x2bc2e4812f119e 0xcac282401d8002 0x122015c001015e 0x27343ad802d041a)))) (q (q (q (w 0x1b1436089370d2a 0xa4c0898c2315d2 0x1bfc3b08ad28093 0x56c0af80330522) (w 0x6c5a782ca8067 0x66432440198032 0x12c2ea89370076 0x3c458a86c50fce)) (q (w 0x21044698033167e 0x12400c803500da 0x6608982930ab2 0x52c2b6859709c9) (w 0x1a0c25f826504c6 0x6e00081130506 0x1e400d8019083d 0x7401a85590092))) (q (q (w 0x244c29784be8033 0x235c2e089170506 0x44c00c8731095e 0x15d400e80350056) (w 0x44c0ab85468033 0x22344378ac90452 0x662ba80af0032 0x1b3200dc0af10f5)) (q (w 0x1b6c0cb8057056a 0x79c010820d03f6 0x2734001802d091a 0x10f438289370d2a) (w 0x251457486c30d8a 0xe14981131846 0x1f2c3f682df0a95 0x103404289cb1292)))))) (q (q (q (q (q (w 0xc46688ff198a 0x202a001cdc90226 0x12fc0a887311226 0xd40018cc50506) (w 0x15d400d81131b92 0x17c449b8aba8007 0x308c4a28ae90d8a 0x224a00dc2ed0226)) (q (w 0x265c2ac80190006 0x102001c0010086 0xbb400840199286 0x58c25789130fd6) (w 0xa0c25f86f30afe 0x2992008c113015e 0x7630782ed1066 0x2da010c1d90e19))) (q (q (w 0xa417187650e02 0x66446c895d0a86 0x235c42088cf0e72 0x42c00382931196) (w 0x21d4001818f0ab2 0x1724097888d015e 0x94c1654029806a 0x1b1438286950626)) (q (w 0x63c44684b90d86 0xa4c014802b8b92 0x172443a8003111a 0x172014c0af006a) (w 0x27bc07c84710696 0x127c0ec8497070e 0x95418940338002 0x15426d87090077)))) (q (q (q (w 0x10cc01988050a06 0xa42538ad5093e 0xac07f810b021e 0x3c42ba87e70c7e) (w 0x232c0c782930132 0x2234420887511ae 0xd42e4812f119e 0xa60008003015e)) (q (w 0x13ec2818bdf0ff9 0x21e424281cb00ce 0xae05788750a0a 0xf4019c9970ae9) (w 0x400189a10056 0xcc257803e807b 0x4001802b007a 0x44019403d859e))) (q (q (w 0xa401e80030056 0x389401740118002 0xa0c00889970062 0xc0578029007a) (w 0xfa008c0430002 0xcc0b1829300c6 0xc057887b11d6 0x4444980010022)) (q (w 0xe0008bfd0086 0x460d9827b06e1 0x2014014c1b313f9 0x255400680170b82) (w 0x6240dd82810a0e 0x4bc01a8003198a 0x294429d8c4e801b 0x4416282df0e8e))))) (q (q (q (q (w 0x2bc29580050206 0x2bc295811302c6 0xa044d080050206 0xd41678cc50312) (w 0x36001800d025e 0x5e07c81b30f55 0x1a5c382803b0361 0xda2015c6ff0df6)) (q (w 0xb7c12982571496 0xae0158a6b005a 0x14841c380170296 0xa3440289931766) (w 0x23343f381890376 0x40c08981b30236 0x2bc2958293000a 0xc00680350b92))) (q (q (w 0x6cc01540178002 0xa4c00281030226 0xa24015c0af0a56 0xc00681eb009a) (w 0xaa017c017006a 0x5c017828d031e 0xc00680350b92 0x15f426c8814802f)) (q (w 0x1c15e85db0696 0x1e7c3828aa102a2 0xc9c5358af30df6 0xa0c008836f05be) (w 0x14ac08981b3002e 0xc0028103015e 0xa42ad400d801a 0xc0068893017e)))) (q (q (q (w 0x114001c00106da 0x289c001c0030f02 0x5e00189ec801b 0x244c3ed82b70039) (w 0x185c2e487f7006a 0x209441a84af106e 0x15d400180af103e 0x5c003899717fa)) (q (w 0xc4158001001a 0x5c0018226802f 0x5e00180af103a 0x127a00ec00109e9) (w 0x458040298002 0x600085b88057 0xd2017c2810069 0x99c01a40318402))) (q (q (w 0xee67e80348067 0xd201ecd910069 0x374c01a403f8932 0x11612d80348083) (w 0xd2024c2d10069 0x70c01a404b95d6 0x13e5798034809b 0xd2028c7250069)) (q (w 0x244c01a405393b6 0x15e35c803480ab 0x40a008c0110069 0x144c0d34005800a) (w 0x1fdc41b87af0302 0xc9c02a8053009e 0x48c01780410fb6 0xbe14981b303d6)))))))) (q (q (q (q (q (q (w 0xbf4166834b007d 0x4416f802f106a 0x5c001881f1056 0xc696800d0086) (w 0xe00180af103a 0x360018009144d 0x4625780e91889 0x5e61f89ab062d)) (q (w 0x1d8438987a50bdd 0x2932017c7090e06 0x16ac5428a4f0462 0xe41c340358582) (w 0xe631a8c191836 0x308c016824d1761 0x1c0c34b86950e26 0x1b82016c7090e0e))) (q (q (w 0xb941968293119e 0x16201fca6905c2 0xfc2e289030142 0x1734016830d03d2) (w 0x24c0898a69065a 0xd44d882c10072 0x289c15f854f0526 0xc0e885b513d2)) (q (w 0xc060898f001a 0xd600189e8805b 0xc5c1b38a73005d 0xdfc4d88163002e) (w 0xd42da8a271786 0x3432281d10526 0x263c2a7802d16de 0x1ca00bc0030182)))) (q (q (q (w 0x1bdc00680170c62 0x5c00789ec802f 0x266c008402d8006 0x254441b85ab0cee) (w 0x54c0494011895e 0xafc41a8a8f0022 0x1e7a008c82b1042 0x299c196864d009e)) (q (w 0x12bc04d8007106e 0x20ac008800512e6 0x208415f8835151e 0xc00b800f103e) (w 0x3c4124005805a 0x142e48003002e 0x4627d83ce800b 0xc00780051699))) (q (q (w 0x1600b8027002e 0x2072007cde10369 0x1400180090026 0x146484003801a) (w 0xa002c003006e 0x145c001c005004e 0x261a08002800b 0xa006c31d0005)) (q (w 0xd1c00140178692 0xbe1a28002805b 0xa01acbbf0005 0x2a2c00140378076) (w 0xee19f80028073 0xa01ec03d0005 0x26bc001403f867a 0x13e56180028083))))) (q (q (q (q (w 0xa029cc110005 0x201c0014045808a 0x166041800280ab 0xa02dc06f0005) (w 0x1804001405d983a 0x12e025800280bf 0xa026c04d0005 0x4001406190ee)) (q (w 0x15e02b80028003 0x263a001c1f90005 0x153c02b406180c2 0x126002804f0092) (w 0x124027c93b0079 0x1264c78061000a 0xa02bca7d006d 0x153c01b80571502))) (q (q (w 0xe03080150092 0x1ca00ac2e900b1 0x8e459680378ae2 0xc002804b008a) (w 0x22a43ad86fc808b 0x8c36088b51002 0xe9422c40499846 0x3632025c8b51152)) (q (w 0x1ff44f1887b0a26 0x1bba02cc885110e 0x12c01282e9146e 0x24c02c8113148e) (w 0x1fdc28483ce804b 0x2c9c414883714ce 0x5c029404b9042 0xf411c8052802f)))) (q (q (q (w 0x5201ec005008a 0x141420f89f1138a 0x17c147803903e6 0xf4000802d001a) (w 0xc02280050082 0x560a980028003 0x1e4026804900b1 0x5401b80930066)) (q (w 0x15c193805b0096 0x1140028041007a 0xe2000c0010006 0x402f8015806e) (w 0x15c00280030082 0x27c2000c045007a 0x2428289ed0046 0x1e1471d4009864e))) (q (q (w 0x6b436189a1031a 0x24006828f13da 0x1340238093002e 0xc40bb803300f2) (w 0x52c001803d0002 0x112000c005008a 0x260028001009e 0xc9c02680250095)) (q (w 0x17402a8b1d0076 0x1400481530082 0x52006c003008a 0x15c006809b170a) (w 0x400180450012 0x2401880508013 0x14a000c0030002 0x1402d83d3005e)))))) (q (q (q (q (w 0x4c00180430002 0x600180270006 0xec400740038dee 0x1e4c657864b0c9a) (w 0xd7a002c2e90e26 0x183c00240098426 0x366418000800b 0x1e0008007025d)) (q (w 0x32007c12f0001 0x12d400d4007800e 0x201437e88cc802b 0x1b043f3875b0042) (w 0x54c0498c23002a 0x28b42e488d911ae 0x1c00780270002 0x9ac00240158006))) (q (q (w 0xd4c0d781350d82 0x192a00bc841119e 0x24dc38980050012 0x42002c6c50d82) (w 0xf54015801d0162 0x2646c80190702 0x323c219876f06bd 0xf3c25383350052)) (q (w 0x7b4466850112ba 0x24465815d0ed2 0x233c2ac80010c7e 0x235c0cc88d91082) (w 0x1427381ad0296 0x3fc082810f0fce 0x4ac0cc88d7002e 0x1724467884111b2)))) (q (q (q (w 0x15640008027002a 0x3c2e680070006 0xa002c0011a5a 0x195c1994009804e) (w 0xbb400f40119146 0xd200ac109096a 0x4400a87e703ba 0x95c12881530126)) (q (w 0x240cc88d7001e 0x21c00380030122 0x46968001000a 0x160018013001a) (w 0x1e0d9803f08d1 0x1a004ca2d0001 0x1400481b30e1a 0xd4c0054007801e))) (w 0x10c0028001000e 0x6 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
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
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1755 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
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
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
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
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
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
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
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
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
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
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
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
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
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
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h55 h59 h79 h86 h90 h95 h97 h103 h112 h117 h125 h128
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u86 (R u82 Z902 82) 86)
  have u84 := (R u86 (R u82 Z906 82) 86)
  have u114 := (R u86 (R u82 Z912 82) 86)
  have u22 := (R u86 Z1076 86)
  have u34 := Z1712
  have u98 := Z1713
  have u53 := (R u117 Z2700 117)
  have u119 := (R u55 Z2806 55)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u61 := (R u63 (R u55 Z3238 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2548191 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3946,(R u1 Z9 1),(R u1 Z9 1)⟩,Z962,(R u55 Z1961 55),Z2948⟩,⟨⟨Z307,Z4046,Z307,Z307⟩,Z1216,(R u98 Z2163 98),(R u127 Z3258 127)⟩,⟨⟨Z513,(R Z4140 u112 112),Z513,Z513⟩,(R (R Z1442 u84 84) u90 90),Z2332,Z3579⟩,⟨Z674,(R u98 Z1735 98),Z2664,Z3830⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z3966 u79 79),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u117 (R u86 Z1053 86) 117),Z2025,Z2992⟩,⟨⟨Z369,Z4065,Z369,Z369⟩,Z1274,Z2220,Z3372⟩,⟨Z558,(R (R Z1497 u95 95) u125 125),Z2363,Z3632⟩,⟨Z721,(R (R Z1794 u97 97) u103 103),(R (R u117 Z2751 117) u125 125),Z3866⟩⟩,⟨⟨⟨Z172,(R Z3993 u103 103),Z172,Z172⟩,(R u86 (R u82 Z1120 82) 86),Z2086,(R u127 Z3062 127)⟩,⟨⟨Z404,Z4095,Z404,Z404⟩,Z1344,Z2252,Z3460⟩,⟨Z613,Z1529,(R (R Z2456 u47 47) u64 64),Z3716⟩,⟨Z784,(R u98 Z1837 98),(R u63 (R u55 Z2814 55) 63),Z3903⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4025 u112 112),(R u65 Z227 65),(R u65 Z227 65)⟩,(R Z1178 u119 119),(R u34 Z2122 34),Z3177⟩,⟨⟨(R u65 Z441 65),Z4118,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1395,Z2304,Z3521⟩,⟨Z633,Z1643,(R u55 Z2606 55),Z3762⟩,⟨(R (R Z826 u79 79) u112 112),(R u34 Z1911 34),Z2901,Z3924⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3951,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R Z967 u81 81) u84 84),(R u55 Z1970 55),(R Z2963 u125 125)⟩,⟨⟨Z314,Z4050,Z314,Z314⟩,(R u86 Z1223 86),(R (R Z2191 u47 47) u59 59),Z3319⟩,⟨⟨Z522,Z4149,Z522,Z522⟩,Z1453,Z2339,Z3595⟩,⟨Z681,Z1746,Z2679,Z3840⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z3971 u79 79),(R u65 Z125 65),(R u65 Z125 65)⟩,Z1063,Z2031,(R (R Z3013 u90 90) u114 114)⟩,⟨⟨Z378,(R Z4070 u112 112),Z378,Z378⟩,(R (R Z1283 u81 81) u90 90),Z2224,Z3395⟩,⟨Z590,Z1501,Z2375,Z3639⟩,⟨Z735,(R u34 Z1803 34),(R (R Z2776 u22 22) u53 53),Z3875⟩⟩,⟨⟨⟨Z194,Z4005,Z194,Z194⟩,Z1132,Z2094,(R (R Z3092 u59 59) u64 64)⟩,⟨⟨(R u1 Z411 1),(R Z4103 u103 103),(R u1 Z411 1),(R u1 Z411 1)⟩,(R (R Z1366 u31 31) u59 59),Z2259,Z3465⟩,⟨Z617,Z1536,Z2488,Z3724⟩,⟨Z790,(R u98 Z1841 98),(R u63 (R u55 Z2826 55) 63),Z3908⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4031,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1182,(R u34 Z2132 34),(R (R Z3200 u61 61) u64 64)⟩,⟨⟨(R u65 Z449 65),Z4123,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1401,Z2313,Z3543⟩,⟨Z651,(R Z1653 u95 95),Z2624,Z3773⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1922 34),(R Z2908 u119 119),Z3929⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3957,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u18 Z982 18),Z2011,Z2968⟩,⟨⟨Z320,Z4055,Z320,Z320⟩,Z1242,Z2198,Z3327⟩,⟨⟨Z530,Z4156,Z530,Z530⟩,(R (R Z1471 u31 31) u61 61),Z2344,Z3613⟩,⟨Z695,Z1755,(R (R Z2697 u84 84) u114 114),Z3854⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3977 u79 79),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u86 (R u82 Z1103 82) 86),(R (R Z2059 u103 103) u112 112),(R u127 Z3045 127)⟩,⟨⟨Z396,Z4076,Z396,Z396⟩,(R u18 Z1293 18),Z2230,Z3432⟩,⟨Z598,Z1510,(R Z2379 u112 112),Z3656⟩,⟨(R (R Z750 u31 31) u47 47),(R u34 Z1813 34),(R u117 Z2787 117),Z3881⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4015,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u55 Z1139 55),Z2103,Z3105⟩,⟨⟨(R u1 Z420 1),(R Z4108 u103 103),(R u1 Z420 1),(R u1 Z420 1)⟩,Z1371,(R Z2271 u112 112),Z3491⟩,⟨Z621,(R u86 Z1546 86),(R u34 (R u18 Z2551 18) 34),Z3737⟩,⟨Z795,Z1867,(R u55 Z2862 55),Z3914⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u22 22),Z4035,(R (R Z272 u2 2) u22 22),(R (R Z272 u2 2) u22 22)⟩,Z1199,(R u98 Z2148 98),Z3222⟩,⟨⟨Z472,Z4129,Z472,Z472⟩,Z1407,Z2324,Z3553⟩,⟨Z663,(R (R Z1657 u95 95) u128 128),Z2635,Z3799⟩,⟨(R (R u18 (R Z900 u2 2) 18) u22 22),(R u98 Z1936 98),Z2922,Z3936⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R Z3961 u79 79),(R u1 Z100 1),(R u1 Z100 1)⟩,Z1023,Z2018,Z2977⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z4061,(R (R Z348 u79 79) u103 103),(R (R Z348 u79 79) u103 103)⟩,Z1256,Z2209,Z3339⟩,⟨⟨Z546,Z4164,Z546,Z546⟩,Z1481,Z2351,Z3617⟩,⟨Z713,Z1780,(R u117 Z2745 117),Z3861⟩⟩,⟨⟨⟨Z147,Z3981,Z147,Z147⟩,(R u86 (R u82 Z1113 82) 86),Z2070,(R u127 Z3055 127)⟩,⟨⟨Z400,Z4081,Z400,Z400⟩,(R u18 Z1305 18),Z2236,Z3451⟩,⟨Z606,Z1519,Z2446,Z3683⟩,⟨Z780,(R u98 Z1826 98),(R u86 Z2794 86),Z3898⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4020,(R u1 Z212 1),(R u1 Z212 1)⟩,(R Z1150 u31 31),(R Z2114 u97 97),(R Z3119 u128 128)⟩,⟨⟨(R u1 Z426 1),(R Z4113 u103 103),(R u1 Z426 1),(R u1 Z426 1)⟩,(R Z1390 u95 95),(R (R Z2297 u47 47) u61 61),Z3498⟩,⟨Z628,(R (R Z1628 u31 31) u64 64),Z2594,Z3756⟩,⟨Z815,(R u117 Z1898 117),(R u55 Z2869 55),Z3918⟩⟩,⟨⟨⟨Z300,Z4040,Z300,Z300⟩,(R Z1205 u22 22),(R u98 Z2157 98),(R (R Z3226 u125 125) u128 128)⟩,⟨⟨Z498,(R Z4135 u112 112),Z498,Z498⟩,Z1427,(R Z2328 u125 125),Z3572⟩,⟨(R Z667 u79 79),(R u34 (R u1 Z1668 1) 34),(R Z2645 u119 119),Z3816⟩,⟨Z935,(R u98 Z1944 98),(R (R Z2938 u59 59) u61 61),Z3941⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3947,(R u1 Z12 1),(R u1 Z12 1)⟩,Z963,(R u55 Z1964 55),(R Z2959 u125 125)⟩,⟨⟨Z308,Z4047,Z308,Z308⟩,Z1217,Z2170,(R (R u127 (R (R (R Z3263 u95 95) u119 119) u125 125) 127) u128 128)⟩,⟨⟨Z517,Z4141,Z517,Z517⟩,(R (R Z1444 u84 84) u90 90),Z2333,Z3589⟩,⟨Z675,(R u98 Z1736 98),Z2665,Z3833⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z3967 u79 79),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u86 Z1057 86),Z2026,Z2994⟩,⟨⟨Z372,(R Z4067 u103 103),Z372,Z372⟩,Z1277,Z2221,Z3375⟩,⟨Z565,(R Z1498 u125 125),Z2364,Z3633⟩,⟨Z722,(R (R Z1795 u97 97) u103 103),(R (R (R u117 Z2752 117) u119 119) u125 125),Z3868⟩⟩,⟨⟨⟨Z185,Z3995,Z185,Z185⟩,(R u86 (R u82 Z1121 82) 86),Z2089,(R u127 Z3063 127)⟩,⟨⟨Z405,Z4097,Z405,Z405⟩,(R Z1362 u31 31),Z2253,Z3462⟩,⟨Z614,Z1530,(R (R Z2458 u47 47) u64 64),Z3718⟩,⟨Z785,(R u98 Z1838 98),(R u63 (R u55 Z2815 55) 63),Z3904⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4026,(R u65 Z231 65),(R u65 Z231 65)⟩,(R (R Z1179 u95 95) u119 119),(R u34 Z2125 34),Z3196⟩,⟨⟨(R u65 Z443 65),Z4120,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1398,Z2306,Z3524⟩,⟨Z634,Z1644,(R u55 Z2613 55),Z3763⟩,⟨(R (R Z827 u79 79) u112 112),(R u34 Z1916 34),Z2904,Z3925⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z3952 u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 Z971 18),(R u55 Z1974 55),(R Z2964 u125 125)⟩,⟨⟨Z315,Z4051,Z315,Z315⟩,(R u86 Z1224 86),(R (R Z2193 u47 47) u59 59),Z3321⟩,⟨⟨Z524,Z4151,Z524,Z524⟩,Z1464,Z2341,Z3596⟩,⟨Z691,Z1751,Z2681,Z3841⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z3972 u79 79) u112 112),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u117 Z1064 117),Z2053,(R (R Z3015 u90 90) u114 114)⟩,⟨⟨Z384,Z4071,Z384,Z384⟩,(R (R Z1285 u81 81) u90 90),Z2226,Z3399⟩,⟨Z592,Z1503,(R Z2376 u112 112),Z3641⟩,⟨(R (R Z747 u31 31) u47 47),(R u34 Z1810 34),(R u117 Z2781 117),Z3876⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4009,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u55 Z1133 55),Z2096,(R (R Z3093 u59 59) u64 64)⟩,⟨⟨(R u1 Z414 1),(R Z4104 u103 103),(R u1 Z414 1),(R u1 Z414 1)⟩,(R (R Z1367 u31 31) u59 59),Z2265,Z3467⟩,⟨Z618,(R u86 Z1540 86),(R Z2511 u53 53),Z3730⟩,⟨Z791,Z1850,(R u55 (R Z2829 u53 53) 55),(R Z3909 u112 112)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4032,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1187,(R u34 Z2135 34),(R (R Z3201 u61 61) u64 64)⟩,⟨⟨(R u65 Z450 65),(R Z4124 u112 112),(R u65 Z450 65),(R u65 Z450 65)⟩,Z1403,Z2315,Z3545⟩,⟨Z652,(R (R Z1654 u95 95) u128 128),Z2628,Z3774⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1923 34),(R (R Z2909 u119 119) u128 128),Z3930⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3958,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u18 Z983 18),Z2013,Z2969⟩,⟨⟨Z323,(R Z4056 u112 112),Z323,Z323⟩,Z1248,Z2201,Z3328⟩,⟨⟨Z531,Z4157,Z531,Z531⟩,(R (R Z1473 u31 31) u61 61),Z2345,Z3614⟩,⟨Z698,Z1763,(R (R Z2699 u84 84) u114 114),Z3858⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3978 u79 79),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u86 (R u82 Z1107 82) 86),Z2064,(R u127 Z3049 127)⟩,⟨⟨Z397,Z4077,Z397,Z397⟩,(R u18 Z1297 18),Z2231,Z3437⟩,⟨Z600,Z1512,(R Z2381 u112 112),Z3661⟩,⟨Z777,(R u34 Z1814 34),(R u117 (R u86 Z2788 86) 117),Z3895⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4017,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u55 Z1142 55),Z2106,Z3111⟩,⟨⟨(R u1 Z421 1),(R Z4110 u103 103),(R u1 Z421 1),(R u1 Z421 1)⟩,Z1381,Z2276,Z3493⟩,⟨Z622,Z1606,(R u34 (R u18 Z2557 18) 34),Z3739⟩,⟨Z796,(R Z1875 u53 53),(R u55 Z2863 55),Z3915⟩⟩,⟨⟨⟨Z275,Z4036,Z275,Z275⟩,Z1200,(R u98 Z2151 98),Z3223⟩,⟨⟨(R Z483 u2 2),Z4131,(R Z483 u2 2),(R Z483 u2 2)⟩,Z1412,(R Z2325 u125 125),Z3559⟩,⟨Z664,(R Z1658 u128 128),(R Z2641 u119 119),Z3800⟩,⟨Z917,(R u98 Z1937 98),(R (R Z2933 u59 59) u61 61),Z3938⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R Z3963 u79 79),(R u1 Z101 1),(R u1 Z101 1)⟩,(R (R Z1046 u22 22) u53 53),Z2019,Z2978⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z4062,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,Z1259,Z2217,Z3341⟩,⟨⟨Z547,Z4165,Z547,Z547⟩,Z1490,Z2354,Z3618⟩,⟨Z718,Z1781,(R (R (R u117 Z2747 117) u119 119) u125 125),Z3862⟩⟩,⟨⟨⟨Z159,Z3983,Z159,Z159⟩,(R u86 (R u82 Z1114 82) 86),Z2076,(R u127 Z3056 127)⟩,⟨⟨Z401,Z4083,Z401,Z401⟩,(R u18 Z1306 18),Z2240,Z3452⟩,⟨Z610,(R Z1521 u22 22),Z2448,Z3697⟩,⟨Z781,(R u98 Z1827 98),(R u86 Z2795 86),Z3900⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4022 u103 103),(R u1 Z213 1),(R u1 Z213 1)⟩,Z1156,(R Z2115 u97 97),(R Z3120 u128 128)⟩,⟨⟨(R u65 Z434 65),Z4114,(R u65 Z434 65),(R u65 Z434 65)⟩,(R Z1392 u95 95),(R (R Z2299 u47 47) u61 61),Z3500⟩,⟨Z630,(R (R Z1629 u31 31) u64 64),(R u55 Z2595 55),Z3758⟩,⟨Z817,(R (R Z1900 u97 97) u103 103),Z2875,(R Z3919 u79 79)⟩⟩,⟨⟨⟨Z302,(R Z4041 u112 112),Z302,Z302⟩,(R u86 Z1210 86),(R u98 Z2158 98),(R (R Z3227 u125 125) u128 128)⟩,⟨⟨(R (R Z509 u66 66) u90 90),(R Z4137 u112 112),(R (R Z509 u66 66) u90 90),(R (R Z509 u66 66) u90 90)⟩,Z1430,Z2329,Z3574⟩,⟨(R Z668 u79 79),(R u34 (R u1 Z1669 1) 34),(R Z2646 u119 119),Z3817⟩,⟨Z940,(R u98 Z1948 98),Z2941,Z3943⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z3949 u103 103),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R (R Z964 u81 81) u84 84),Z1965,(R Z2960 u125 125)⟩,⟨⟨Z309,Z4048,Z309,Z309⟩,Z1218,Z2174,Z3317⟩,⟨⟨Z518,Z4145,Z518,Z518⟩,(R (R Z1446 u84 84) u90 90),Z2335,Z3591⟩,⟨Z678,(R u98 Z1739 98),Z2670,Z3835⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z3969 u79 79) u103 103),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u117 (R u86 Z1058 86) 117),Z2028,Z2997⟩,⟨⟨Z375,Z4068,Z375,Z375⟩,Z1280,Z2222,Z3384⟩,⟨Z571,(R (R Z1499 u95 95) u125 125),Z2365,Z3635⟩,⟨Z723,Z1799,Z2753,Z3873⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u84 84),Z3997,(R (R Z190 u66 66) u84 84),(R (R Z190 u66 66) u84 84)⟩,(R u86 Z1126 86),Z2091,Z3071⟩,⟨⟨Z406,Z4099,Z406,Z406⟩,(R (R Z1363 u31 31) u59 59),Z2257,Z3463⟩,⟨Z615,(R u86 Z1534 86),(R (R Z2459 u47 47) u64 64),Z3719⟩,⟨Z786,(R u98 Z1839 98),(R u63 (R u55 Z2823 55) 63),(R Z3906 u103 103)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4028,(R u65 Z232 65),(R u65 Z232 65)⟩,(R (R Z1180 u95 95) u119 119),(R u34 Z2128 34),(R (R Z3198 u61 61) u64 64)⟩,⟨⟨(R u65 Z446 65),Z4121,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1399,Z2307,Z3525⟩,⟨Z643,Z1646,Z2622,Z3764⟩,⟨(R (R Z828 u79 79) u112 112),(R u34 Z1917 34),(R (R Z2906 u119 119) u128 128),Z3926⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z3953,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,(R u18 Z972 18),(R u55 Z1977 55),Z2965⟩,⟨⟨Z317,(R Z4053 u103 103),Z317,Z317⟩,Z1228,(R (R Z2195 u47 47) u59 59),Z3323⟩,⟨⟨Z525,Z4154,Z525,Z525⟩,(R (R Z1469 u31 31) u61 61),Z2342,Z3601⟩,⟨Z692,Z1753,Z2690,Z3848⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3973 u79 79),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u117 Z1065 117),Z2056,(R (R Z3016 u90 90) u114 114)⟩,⟨⟨Z387,Z4073,Z387,Z387⟩,(R (R Z1286 u81 81) u90 90),Z2228,Z3412⟩,⟨Z593,Z1504,(R Z2377 u112 112),Z3644⟩,⟨(R (R Z748 u31 31) u47 47),(R u34 Z1811 34),(R u117 Z2782 117),Z3878⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4011,(R u1 Z199 1),(R u1 Z199 1)⟩,Z1135,Z2097,(R (R Z3094 u59 59) u64 64)⟩,⟨⟨(R u1 Z415 1),(R (R Z4105 u103 103) u112 112),(R u1 Z415 1),(R u1 Z415 1)⟩,Z1369,Z2269,Z3488⟩,⟨Z619,(R u86 Z1541 86),(R u117 Z2525 117),Z3733⟩,⟨Z792,Z1852,Z2859,Z3910⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4033,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1190,(R u34 Z2137 34),(R Z3203 u64 64)⟩,⟨⟨(R u65 Z452 65),Z4125,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1404,Z2317,Z3546⟩,⟨Z653,(R (R Z1655 u95 95) u128 128),Z2629,Z3794⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1924 34),(R (R Z2910 u119 119) u128 128),(R Z3931 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z3959,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u18 Z984 18),Z2015,Z2971⟩,⟨⟨Z329,Z4057,Z329,Z329⟩,Z1251,Z2204,Z3333⟩,⟨⟨Z541,Z4162,Z541,Z541⟩,Z1478,Z2348,Z3615⟩,⟨Z700,Z1764,(R u117 Z2732 117),Z3859⟩⟩,⟨⟨⟨Z141,(R Z3979 u79 79),Z141,Z141⟩,(R u86 (R u82 Z1108 82) 86),Z2065,(R u127 Z3050 127)⟩,⟨⟨Z398,Z4078,Z398,Z398⟩,(R u18 Z1299 18),Z2233,Z3439⟩,⟨Z603,Z1513,(R u127 Z2420 127),Z3670⟩,⟨Z778,(R u34 Z1815 34),(R u117 (R u86 Z2789 86) 117),Z3896⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4018,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u55 Z1145 55),Z2109,Z3112⟩,⟨⟨(R u1 Z423 1),(R Z4111 u103 103),(R u1 Z423 1),(R u1 Z423 1)⟩,(R Z1388 u95 95),Z2285,Z3495⟩,⟨Z624,Z1617,(R u34 (R u18 Z2560 18) 34),Z3741⟩,⟨Z797,(R u117 Z1886 117),(R u55 Z2865 55),Z3916⟩⟩,⟨⟨⟨(R u86 Z287 86),(R Z4038 u103 103),(R u86 Z287 86),(R u86 Z287 86)⟩,Z1201,(R u98 Z2152 98),(R (R Z3224 u125 125) u128 128)⟩,⟨⟨(R Z484 u2 2),Z4132,(R Z484 u2 2),(R Z484 u2 2)⟩,Z1413,(R Z2326 u125 125),Z3560⟩,⟨(R Z665 u79 79),(R u34 (R u1 Z1663 1) 34),(R Z2642 u119 119),Z3810⟩,⟨Z922,(R u98 Z1942 98),(R (R Z2934 u59 59) u61 61),Z3939⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R Z3964 u79 79),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u86 Z1051 86),Z2020,Z2989⟩,⟨⟨Z353,Z4063,Z353,Z353⟩,Z1260,Z2218,Z3352⟩,⟨⟨Z548,Z4166,Z548,Z548⟩,(R (R Z1495 u95 95) u125 125),Z2361,Z3619⟩,⟨Z719,Z1782,(R (R (R u117 Z2748 117) u119 119) u125 125),Z3863⟩⟩,⟨⟨⟨(R Z164 u2 2),Z3985,(R Z164 u2 2),(R Z164 u2 2)⟩,(R u86 (R u82 Z1115 82) 86),Z2080,(R u127 Z3057 127)⟩,⟨⟨Z402,(R Z4085 u112 112),Z402,Z402⟩,(R u18 Z1308 18),Z2242,Z3456⟩,⟨Z611,(R Z1525 u22 22),Z2450,Z3703⟩,⟨Z782,(R u98 Z1828 98),(R u86 Z2799 86),Z3901⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4023,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1161,Z2117,Z3121⟩,⟨⟨(R u65 Z437 65),(R Z4115 u112 112),(R u65 Z437 65),(R u65 Z437 65)⟩,(R Z1393 u95 95),(R (R Z2300 u47 47) u61 61),Z3505⟩,⟨Z631,(R (R Z1630 u31 31) u64 64),(R u55 Z2600 55),Z3759⟩,⟨Z820,Z1905,Z2878,Z3922⟩⟩,⟨⟨⟨Z304,Z4042,Z304,Z304⟩,(R u86 Z1211 86),(R u98 Z2160 98),(R Z3228 u125 125)⟩,⟨⟨(R (R Z510 u66 66) u90 90),(R Z4138 u112 112),(R (R Z510 u66 66) u90 90),(R (R Z510 u66 66) u90 90)⟩,Z1439,Z2330,Z3575⟩,⟨(R Z670 u79 79),(R u34 Z1719 34),Z2647,Z3823⟩,⟨Z960,(R u98 Z1949 98),Z2942,Z3944⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3950,(R u65 Z24 65),(R u65 Z24 65)⟩,(R (R Z966 u81 81) u84 84),(R u55 Z1968 55),(R Z2961 u125 125)⟩,⟨⟨Z310,Z4049,Z310,Z310⟩,(R u86 Z1222 86),Z2185,Z3318⟩,⟨⟨Z519,Z4147,Z519,Z519⟩,Z1447,Z2337,Z3593⟩,⟨Z680,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2678,Z3837⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3970 u79 79),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u117 (R u86 Z1059 86) 117),Z2029,Z3003⟩,⟨⟨Z377,Z4069,Z377,Z377⟩,(R (R Z1282 u81 81) u90 90),Z2223,Z3385⟩,⟨Z588,Z1500,Z2374,Z3637⟩,⟨Z729,(R u34 Z1800 34),Z2767,Z3874⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u84 84),(R Z3999 u112 112),(R (R Z191 u66 66) u84 84),(R (R Z191 u66 66) u84 84)⟩,Z1129,Z2093,Z3087⟩,⟨⟨(R u1 Z408 1),Z4101,(R u1 Z408 1),(R u1 Z408 1)⟩,(R (R Z1364 u31 31) u59 59),Z2258,Z3464⟩,⟨Z616,(R u86 Z1535 86),(R (R Z2460 u47 47) u64 64),Z3722⟩,⟨Z787,(R u98 Z1840 98),(R u63 (R u55 Z2824 55) 63),Z3907⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4030,(R u65 Z233 65),(R u65 Z233 65)⟩,(R (R Z1181 u95 95) u119 119),(R u34 Z2131 34),(R (R Z3199 u61 61) u64 64)⟩,⟨⟨(R u65 Z447 65),Z4122,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1400,Z2311,Z3536⟩,⟨Z650,Z1649,Z2623,Z3765⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1918 34),(R (R Z2907 u119 119) u128 128),(R Z3928 u103 103)⟩⟩⟩,⟨⟨⟨⟨Z88,Z3955,Z88,Z88⟩,(R u18 Z981 18),(R Z1980 u47 47),Z2966⟩,⟨⟨Z318,Z4054,Z318,Z318⟩,Z1235,(R (R Z2196 u47 47) u59 59),Z3325⟩,⟨⟨Z529,Z4155,Z529,Z529⟩,(R (R Z1470 u31 31) u61 61),Z2343,Z3602⟩,⟨Z694,Z1754,(R (R Z2696 u84 84) u114 114),Z3849⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3975 u79 79),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u117 Z1069 117),(R (R Z2058 u103 103) u112 112),(R (R Z3017 u90 90) u114 114)⟩,⟨⟨Z388,Z4075,Z388,Z388⟩,(R u18 Z1290 18),Z2229,Z3417⟩,⟨Z596,Z1506,(R Z2378 u112 112),Z3651⟩,⟨(R (R Z749 u31 31) u47 47),(R u34 Z1812 34),(R u117 (R u86 Z2783 86) 117),Z3879⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4013,(R u1 Z200 1),(R u1 Z200 1)⟩,(R u55 Z1136 55),Z2102,(R (R Z3096 u59 59) u64 64)⟩,⟨⟨(R u1 Z417 1),(R Z4106 u103 103),(R u1 Z417 1),(R u1 Z417 1)⟩,Z1370,(R Z2270 u112 112),Z3489⟩,⟨Z620,Z1542,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3735⟩,⟨Z793,Z1854,(R u55 Z2860 55),Z3912⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u22 22),Z4034,(R (R Z270 u2 2) u22 22),(R (R Z270 u2 2) u22 22)⟩,Z1191,(R u98 Z2145 98),Z3220⟩,⟨⟨Z455,Z4127,Z455,Z455⟩,Z1406,(R Z2323 u125 125),Z3547⟩,⟨Z654,(R (R Z1656 u95 95) u128 128),Z2630,Z3795⟩,⟨(R u18 Z891 18),(R u98 Z1932 98),Z2912,Z3934⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3960,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 Z985 18),Z2016,Z2972⟩,⟨⟨Z332,Z4059,Z332,Z332⟩,Z1254,Z2207,Z3337⟩,⟨⟨Z542,Z4163,Z542,Z542⟩,Z1479,Z2349,Z3616⟩,⟨Z701,Z1769,(R u117 Z2736 117),Z3860⟩⟩,⟨⟨⟨Z146,(R Z3980 u79 79),Z146,Z146⟩,(R u86 (R u82 Z1109 82) 86),Z2067,(R u127 Z3051 127)⟩,⟨⟨Z399,(R Z4079 u103 103),Z399,Z399⟩,(R u18 Z1302 18),Z2235,Z3445⟩,⟨Z604,Z1516,(R (R (R Z2430 u79 79) u103 103) u112 112),Z3680⟩,⟨Z779,Z1824,Z2793,(R Z3897 u79 79)⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4019,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u55 Z1148 55),(R Z2112 u97 97),(R Z3118 u128 128)⟩,⟨⟨(R u1 Z424 1),(R Z4112 u103 103),(R u1 Z424 1),(R u1 Z424 1)⟩,(R Z1389 u95 95),Z2294,Z3496⟩,⟨Z626,(R Z1627 u31 31),(R u34 (R u18 Z2561 18) 34),Z3745⟩,⟨Z814,(R u117 Z1888 117),(R u55 Z2866 55),Z3917⟩⟩,⟨⟨⟨Z288,Z4039,Z288,Z288⟩,Z1202,(R u98 Z2154 98),(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z486,(R Z4133 u112 112),Z486,Z486⟩,Z1426,(R Z2327 u125 125),Z3561⟩,⟨(R Z666 u79 79),(R u34 (R u1 Z1666 1) 34),(R Z2643 u119 119),Z3813⟩,⟨Z934,(R u98 Z1943 98),(R (R Z2935 u59 59) u61 61),(R Z3940 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),(R Z3965 u79 79),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u86 Z1052 86),Z2021,Z2991⟩,⟨⟨Z363,Z4064,Z363,Z363⟩,Z1273,Z2219,Z3355⟩,⟨⟨Z554,Z4167,Z554,Z554⟩,(R (R Z1496 u95 95) u125 125),Z2362,Z3620⟩,⟨Z720,Z1792,(R (R (R u117 Z2750 117) u119 119) u125 125),Z3864⟩⟩,⟨⟨⟨(R Z165 u2 2),Z3987,(R Z165 u2 2),(R Z165 u2 2)⟩,(R u86 (R u82 Z1119 82) 86),Z2083,(R u127 Z3061 127)⟩,⟨⟨Z403,Z4091,Z403,Z403⟩,Z1341,Z2247,Z3458⟩,⟨Z612,(R u86 Z1528 86),Z2453,Z3706⟩,⟨Z783,(R u98 Z1836 98),(R u63 (R u55 Z2811 55) 63),Z3902⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4024,(R u65 Z226 65),(R u65 Z226 65)⟩,(R (R Z1177 u95 95) u119 119),(R u34 Z2119 34),(R Z3122 u128 128)⟩,⟨⟨(R u65 Z440 65),Z4116,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1394,(R (R Z2302 u47 47) u61 61),Z3506⟩,⟨Z632,(R (R Z1631 u31 31) u64 64),(R u55 Z2601 55),Z3760⟩,⟨(R (R Z825 u79 79) u112 112),(R u34 Z1906 34),Z2898,Z3923⟩⟩,⟨⟨⟨Z305,Z4044,Z305,Z305⟩,(R u86 Z1212 86),(R u98 Z2161 98),(R Z3229 u128 128)⟩,⟨⟨Z512,(R Z4139 u112 112),Z512,Z512⟩,(R (R Z1441 u84 84) u90 90),Z2331,Z3578⟩,⟨Z671,(R u34 (R Z1729 u2 2) 34),Z2652,Z3824⟩,⟨Z961,Z1955,Z2947,Z3945⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
