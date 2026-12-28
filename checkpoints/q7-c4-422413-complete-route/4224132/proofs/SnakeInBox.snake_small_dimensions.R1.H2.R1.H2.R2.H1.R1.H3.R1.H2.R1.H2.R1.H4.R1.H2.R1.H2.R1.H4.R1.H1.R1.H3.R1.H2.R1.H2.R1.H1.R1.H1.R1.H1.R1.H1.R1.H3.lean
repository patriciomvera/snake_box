import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s1238583 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 136352327729216) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 129204227498123) (lf 122060220809366) (lf 1711436585662906428)) (node (lf 1237015) (lf 7852236853) (lf 123709890928797) (lf 3490135)) (node (lf 120407194820755) (lf 532535) (lf 1908841) (lf 13087408144)) (node (lf 123705863954585) (lf 1062970472298815628) (lf 1657386792527921232) (lf 15033720928))) (node (node (node (lf 91269532549255) (lf 131955757547606) (lf 91269532549255) (lf 91269532549255)) (lf 12684992683) (lf 136904298930391) (lf 3350935)) (node (lf 100615985488019) (lf 66524279136297) (lf 1826975) (lf 3162467)) (node (lf 85837127663781805736280076) (lf 106115221553312) (lf 8855486620552901755048) (lf 117657945423896)) (node (lf 811043) (lf 16174948553) (lf 1666395641519816754) (lf 1425509))) (node (node (node (lf 24740957921293) (lf 138553498501216) (lf 24740957921293) (lf 24740957921293)) (lf 1450033) (lf 51133398278219) (lf 3309861)) (node (lf 88520954929289) (lf 864792845495894168) (lf 1013431976714764448) (lf 3359091)) (node (lf 122606352326811) (lf 1876173) (lf 130857656139946) (lf 136349911810076)) (node (lf 100616656707719) (lf 133605361361107) (lf 68727597867093) (lf 15369420854))) (node (node (lf 12013707411) (lf 132504104607913) (lf 68725987057749) (lf 3547567)) (node (lf 32437539397651) (lf 68723839311901) (lf 1876195) (lf 3375485)) (node (lf 53328528793617) (lf 1044953874766045320) (lf 8855504637150434525356) (lf 128653464518686)) (node (lf 12416524455) (lf 16443449557) (lf 1693419988130136120) (lf 128655343566906)))) (node (node (node (node (lf 1597575) (lf 15033983072) (lf 1597575) (lf 1597575)) (lf 129205167022219) (lf 66526426882073) (lf 139104664395965)) (node (lf 30238247673863) (lf 3825655859) (lf 139103053652125) (lf 3440987)) (node (lf 120409073868947) (lf 450591) (lf 66527500754985) (lf 15369109520)) (node (lf 106113677893785) (lf 15973728464) (lf 132507192107241) (lf 16107462768))) (node (node (node (lf 900812294115631238) (lf 123159932829786) (lf 900812294115631238) (lf 900812294115631238)) (lf 15906250925) (lf 136904298930389) (lf 3547567)) (node (lf 118208171532423) (lf 66524816023593) (lf 1585320401323032608) (lf 3457383)) (node (lf 103914386186389) (lf 811075) (lf 59930565173291) (lf 86871887822876)) (node (lf 1859747) (lf 132506252353741) (lf 134706483585203) (lf 16107552880))) (node (node (node (lf 918820095555379338) (lf 16242221170) (lf 918820095555379338) (lf 918820095555379338)) (lf 11215908654132547092496) (lf 122610379350171) (lf 3211569)) (node (lf 119307817394325) (lf 11584825526706189451290) (lf 63229100089443) (lf 3309941)) (node (lf 999887088878043286) (lf 56630687883271) (lf 68727060930637) (lf 11678236702)) (node (lf 127005338427527) (lf 8929188018558074372242) (lf 139104933028083) (lf 133053121708086))) (node (node (lf 14161207443) (lf 92484965266054652776169490) (lf 68725987057693) (lf 3342661)) (node (lf 50031738724379) (lf 106115557187757) (lf 1892455) (lf 3473789)) (node (lf 53328528777233) (lf 12175328511995280900106) (lf 16175194343) (lf 138549069316126)) (node (lf 11879653513) (lf 16443416725) (lf 136905641107641) (lf 138550948364346)))) (node (node (node (node (lf 1335443) (lf 16107724912) (lf 1335443) (lf 1335443)) (lf 8633913990596238000266) (lf 66526963769417) (lf 139104060407996)) (node (lf 87421443301523) (lf 101717107859607) (lf 15101321431) (lf 3318163)) (node (lf 8043618172539944263818) (lf 11806208974138999439392) (lf 136905372803303) (lf 85772107743256)) (node (lf 123708011454617) (lf 62128917192781) (lf 1085498367919587536) (lf 12215238710))) (node (node (node (lf 5033287691) (lf 136354072559706) (lf 5033287691) (lf 5033287691)) (lf 97318524510375) (lf 123709622395033) (lf 3522841)) (node (lf 7896026202252887867526) (lf 106115288719513) (lf 123710025212113) (lf 3457387)) (node (lf 6936696433977169445004) (lf 696393) (lf 131407546245291) (lf 102265050841116)) (node (lf 1417385) (lf 1728595) (lf 134156727763122) (lf 102266795671606))) (node (node (node (lf 26939175837705) (lf 138553901154406) (lf 26939175837705) (lf 26939175837705)) (lf 106114751783081) (lf 999920078253867162) (lf 3522871)) (node (lf 6789122479188201341064) (lf 102816351084699) (lf 133606435250403) (lf 3408249)) (node (lf 1318945) (lf 4899528713) (lf 132507057873069) (lf 10603749406)) (node (lf 8486285992611741450374) (lf 6241853525) (lf 1135043461982863588) (lf 12482797626))) (node (node (lf 1220629) (lf 133603213598867) (lf 123709890977997) (lf 3162443)) (node (lf 87421711769739) (lf 139100906021037) (lf 1612345848116297766) (lf 83572547584016)) (node (lf 53330676293657) (lf 7315497035) (lf 1958123) (lf 12215148598)) (node (lf 15637749897) (lf 1540279456911474710) (lf 136905573990584) (lf 119859653066816)))) (node (node (node (node (lf 4764917767) (lf 123159664394326) (lf 4764917767) (lf 4764917767)) (lf 4094042157) (lf 123709622509781) (lf 3187075)) (node (lf 100615985504407) (lf 101167352037526) (lf 1827035) (lf 3473761)) (node (lf 51131384569877) (lf 106115288670369) (lf 136905372803241) (lf 100065759117336)) (node (lf 8265006124671490523280) (lf 62128917192721) (lf 1085497268139327664) (lf 1597614))) (node (node (node (lf 11476770955) (lf 128657893703776) (lf 11476770955) (lf 11476770955)) (lf 1071953480082866342) (lf 8265118743802991411352) (lf 3178789)) (node (lf 84628054144109948558278664) (lf 136901614297241) (lf 123709890961569) (lf 3441009)) (node (lf 1302559) (lf 1679561) (lf 1071986469458690218) (lf 119857237147676)) (node (lf 1368103) (lf 63228026216531) (lf 68727597867123) (lf 117659958689846))) (node (node (node (lf 7674638256168252833928) (lf 136355548954736) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 132504104607919) (lf 1810525) (lf 3162431)) (node (lf 7969822190145161560200) (lf 103366643761306) (lf 827491) (lf 3506553)) (node (lf 18144022437905) (lf 15638077641) (lf 139104396091565) (lf 123155906297886)) (node (lf 3825541159) (lf 14832804051) (lf 2039929) (lf 123157785346106))) (node (node (lf 10182981059645553156114) (lf 4094074931) (lf 139103053766861) (lf 3359063)) (node (lf 102814874558603) (lf 139101174472861) (lf 1071984270166999206) (lf 11678122000)) (node (lf 106113677910173) (lf 14832771277) (lf 1958063) (lf 12886237248)) (node (lf 96218878664843) (lf 122060287959250) (lf 68727329235005) (lf 126456722931776))))) (node (node (node (node (node (lf 1138823) (lf 138551351017536) (lf 1138823) (lf 1138823)) (lf 102816082649227) (lf 1777753) (lf 1711436585126035516)) (node (lf 30238247673875) (lf 7852171285) (lf 139103322218701) (lf 3539287)) (node (lf 102815008776331) (lf 532511) (lf 66528037642343) (lf 117657408552976)) (node (lf 106113677910161) (lf 15973728464) (lf 1657386792527921200) (lf 1876131))) (node (node (node (lf 13745036271623) (lf 133055269191766) (lf 13745036271623) (lf 13745036271623)) (lf 15906218155) (lf 123709622509721) (lf 3449251)) (node (lf 118208171532435) (lf 66524279136281) (lf 1843297) (lf 3342691)) (node (lf 85837127663781805736230924) (lf 581699) (lf 9150634525732254580904) (lf 123155503644696)) (node (lf 1368227) (lf 16175079633) (lf 1666395641519685682) (lf 1876142))) (node (node (node (lf 42333143965709) (lf 15436914790) (lf 42333143965709) (lf 42333143965709)) (lf 62125695672337) (lf 1558296054712647754) (lf 3326245)) (node (lf 101715631349911) (lf 1116994424628641944) (lf 1013431976714698912) (lf 3424627)) (node (lf 122606352326807) (lf 1876181) (lf 1941613) (lf 138548935098396)) (node (lf 127005875314855) (lf 133605361377491) (lf 68727597867061) (lf 126456051843126))) (node (node (lf 14161191059) (lf 132504104607889) (lf 53332555767837) (lf 3178821)) (node (lf 50029725442067) (lf 68723570810909) (lf 1908965) (lf 3391869)) (node (lf 53330676293663) (lf 58829979623499) (lf 9298226494919463764140) (lf 131951999451166)) (node (lf 11342766217) (lf 14564368533) (lf 1693419987324829752) (lf 131953878499386)))) (node (node (node (node (lf 1204363) (lf 1876163) (lf 1204363) (lf 1204363)) (lf 6862972516324592599178) (lf 66526963769429) (lf 139104597410012)) (node (lf 47830433718279) (lf 11437233557518980268054) (lf 8265136760400524181660) (lf 3473755)) (node (lf 120409073868939) (lf 1432179869768663070) (lf 66528037642313) (lf 133050571571216)) (node (lf 106113677893777) (lf 15973728464) (lf 132507192074449) (lf 16241680498))) (node (node (node (lf 900812294652559497) (lf 15369715802) (lf 900812294652559497) (lf 900812294652559497)) (lf 12684992653) (lf 123709622493337) (lf 3383707)) (node (lf 118209782210711) (lf 66524816023577) (lf 1585320401054597152) (lf 3342697)) (node (lf 121506572230805) (lf 1728707) (lf 1630362445917470794) (lf 10940022812)) (node (lf 10773348927599370633250) (lf 132506252353737) (lf 133605898215603) (lf 16241770610))) (node (node (node (lf 918828891648401546) (lf 16644874360) (lf 918828891648401546) (lf 918828891648401546)) (lf 106114751783085) (lf 121510733439131) (lf 3162419)) (node (lf 119309428007061) (lf 103916399648939) (lf 106993846205060452603936802) (lf 3342709)) (node (lf 122056529404058) (lf 12027664485213765386246) (lf 68727060930605) (lf 100066161770526)) (node (lf 127005875298439) (lf 8929206032956583854226) (lf 136905641320661) (lf 136351656640566))) (node (node (lf 12013756563) (lf 102816619585683) (lf 68725718556701) (lf 3162439)) (node (lf 50031738740763) (lf 106115557187741) (lf 57731273482311) (lf 3506557)) (node (lf 53330676293661) (lf 1679437) (lf 1974511) (lf 1425443)) (node (lf 15637815465) (lf 1761367) (lf 136904835801273) (lf 12885450816)))) (node (node (node (node (lf 1597587) (lf 16241942642) (lf 1597587) (lf 1597587)) (lf 8633913991695749628042) (lf 53332287234073) (lf 1958111)) (node (lf 100615582834835) (lf 100617327796375) (lf 1843423) (lf 3375457)) (node (lf 8043618171440365453450) (lf 106115557171377) (lf 132506789404841) (lf 86871619387416)) (node (lf 123708011454609) (lf 62127843418129) (lf 1085498367919587504) (lf 12483674170))) (node (node (node (lf 5033385995) (lf 138553095848026) (lf 5033385995) (lf 5033385995)) (lf 131403519221931) (lf 136904298930329) (lf 3277083)) (node (lf 7896026205551422750854) (lf 136902151184567) (lf 123710025212065) (lf 3285391)) (node (lf 8117414157133615939724) (lf 696397) (lf 130307900334251) (lf 105563585773596)) (node (lf 1876137) (lf 50033618231379) (lf 1099011914909499570) (lf 105565330604086))) (node (node (node (lf 44533509398541) (lf 136355146301546) (lf 44533509398541) (lf 44533509398541)) (lf 97318524493969) (lf 122060556427418) (lf 3522875)) (node (lf 7969822190145161576596) (lf 846779546229620890) (lf 8634112179769926238370) (lf 3424633)) (node (lf 18144022470681) (lf 5973352521) (lf 139104127639757) (lf 13087522846)) (node (lf 8486322021408760414342) (lf 7852499029) (lf 1117027414004498644) (lf 13087752250))) (node (node (lf 15944596496403) (lf 1089971177395601554) (lf 139103322218715) (lf 3244363)) (node (lf 102815008792731) (lf 139100906021021) (lf 1612345848116068390) (lf 85771570872336)) (node (lf 53330676293649) (lf 6241787981) (lf 16040943791) (lf 12482723875)) (node (lf 1400875) (lf 1540279456911376406) (lf 136904768684216) (lf 123158187999296)))) (node (node (node (node (lf 4765048839) (lf 15369683030) (lf 4765048839) (lf 4765048839)) (lf 7315267629) (lf 136903762043093) (lf 3260675)) (node (lf 118208171548823) (lf 100617260679318) (lf 14967070879) (lf 3490145)) (node (lf 85835946946058649289785356) (lf 106115490054320) (lf 132506789159081) (lf 102264782405656)) (node (lf 319523) (lf 15101206733) (lf 1990771) (lf 14362722390))) (node (node (node (lf 11476885643) (lf 131956428636256) (lf 11476885643) (lf 11476885643)) (lf 130853696299178) (lf 9150562459341049888920) (lf 3195173)) (node (lf 84628054252200188107210772) (lf 106115288604825) (lf 123709890896033) (lf 3457393)) (node (lf 2080595991) (lf 1745097) (lf 1071986469458690218) (lf 123155772080156)) (node (lf 10846928731713944436742) (lf 50033618214931) (lf 66528306159669) (lf 119858981978166))) (node (node (node (lf 1812127763) (lf 138554572243056) (lf 1812127763) (lf 1812127763)) (lf 106114751766673) (lf 68725987057755) (lf 3350935)) (node (lf 1269787) (lf 102816283967642) (lf 860261) (lf 3539321)) (node (lf 35736342749209) (lf 14027399305) (lf 132507057627309) (lf 10604027934)) (node (lf 3825606697) (lf 16443416787) (lf 66528306077785) (lf 12483076154))) (node (node (lf 117108257235091) (lf 7852171315) (lf 121510733389981) (lf 3408215)) (node (lf 120407060603019) (lf 1135011022429847708) (lf 127558852821158) (lf 100065222246416)) (node (lf 123705863954589) (lf 15906513101) (lf 1974385) (lf 1597603)) (node (lf 129204361732267) (lf 999917878962176150) (lf 68726792364093) (lf 128655746220096))))) (node (node (node (node (node (lf 1204359) (lf 14362894422) (lf 1204359) (lf 1204359)) (lf 129205167055019) (lf 66526963769431) (lf 139104664527069)) (node (lf 47830433718291) (lf 93091568025198314593337364) (lf 123709890863261) (lf 3359067)) (node (lf 120407194820747) (lf 483383) (lf 62129454243913) (lf 119856431841296)) (node (lf 123705863954577) (lf 1818832) (lf 1657386792527724592) (lf 15436374118))) (node (node (node (lf 22541666230281) (lf 136353804124246) (lf 22541666230281) (lf 22541666230281)) (lf 12685025453) (lf 136903762043081) (lf 3482023)) (node (lf 118209782145171) (lf 66524816023605) (lf 1585320401323098192) (lf 3359079)) (node (lf 103914654638235) (lf 614467) (lf 9150666052578913616040) (lf 15369175064)) (node (lf 1400995) (lf 15101206673) (lf 1666395090623021106) (lf 15436464230))) (node (node (node (lf 86321394720907) (lf 15705350250) (lf 86321394720907) (lf 86321394720907)) (lf 62125695639569) (lf 1558296054712647706) (lf 3211559)) (node (lf 119307817394327) (lf 1116998273120665752) (lf 1013431976446263456) (lf 3473779)) (node (lf 122606218076311) (lf 1026937276964864194) (lf 68727060930667) (lf 10603487262)) (node (lf 100617059360903) (lf 133605361344659) (lf 112434528969722038816768052) (lf 128655075131446))) (node (node (lf 10403111059) (lf 8855234388183685070992) (lf 68725987057741) (lf 3195205)) (node (lf 32437539397643) (lf 68723570745373) (lf 1941733) (lf 3416479)) (node (lf 18143888220177) (lf 58829040082955) (lf 9298240007367613317292) (lf 133051511095326)) (node (lf 15637749927) (lf 16443482325) (lf 136905641238745) (lf 133053390143546)))) (node (node (node (node (lf 1335435) (lf 15436636262) (lf 1335435) (lf 1335435)) (lf 8633913991695816810658) (lf 53332287332377) (lf 139104597409980)) (node (lf 47832447000599) (lf 101717107957927) (lf 9298154428528259072156) (lf 3490139)) (node (lf 8043492070650799079562) (lf 1581121) (lf 66528037642281) (lf 136349106503696)) (node (lf 123708011454621) (lf 1949918) (lf 132507192074417) (lf 16644333688))) (node (node (node (lf 1138699) (lf 128657491050586) (lf 1138699) (lf 1138699)) (lf 15906349229) (lf 136903762026649) (lf 3293461)) (node (lf 118209782145159) (lf 66524279021593) (lf 12986944727638820388896) (lf 3359083)) (node (lf 121508719763613) (lf 1859779) (lf 1630362445917470762) (lf 11678220316)) (node (lf 1384611) (lf 132505178546321) (lf 134156727894226) (lf 16644423800))) (node (node (node (lf 17043571204107) (lf 16913309820) (lf 17043571204107) (lf 17043571204107)) (lf 97318524526737) (lf 122610245066907) (lf 3309875)) (node (lf 119309428072601) (lf 103916399648923) (lf 106994141352965631956762658) (lf 3252619)) (node (lf 122056529404054) (lf 12027736542807803314182) (lf 139104396091627) (lf 102265185058846)) (node (lf 6715398561535624495238) (lf 7852433491) (lf 139104664576213) (lf 138550679928886))) (node (node (lf 14161240211) (lf 133603213631667) (lf 68725718491165) (lf 3211591)) (node (lf 85231410240267290920763402) (lf 139101174472891) (lf 57731273252903) (lf 3539325)) (node (lf 35736342700049) (lf 5436448843) (lf 16175194287) (lf 1425571)) (node (lf 12416524425) (lf 48934106587207) (lf 136905574121688) (lf 13087801408)))) (node (node (node (node (lf 873787397950750854) (lf 16644595832) (lf 873787397950750854) (lf 873787397950750854)) (lf 1417261) (lf 66526963769369) (lf 1949918)) (node (lf 118207768879251) (lf 101167352135846) (lf 15101321375) (lf 3408225)) (node (lf 8043618172539877081226) (lf 106115557171361) (lf 136904835915977) (lf 10939990040)) (node (lf 8264866511433774596240) (lf 62128917192777) (lf 1085498367919390896) (lf 12886327360))) (node (node (node (lf 5033517067) (lf 15369764960) (lf 5033517067) (lf 5033517067)) (lf 131403519221927) (lf 136903761928345) (lf 3522845)) (node (lf 1253401) (lf 101717107875993) (lf 123710025179297) (lf 3375473)) (node (lf 8117414155484147122316) (lf 11953940565911115726914) (lf 131407411962027) (lf 13087506460)) (node (lf 1876141) (lf 63227757764691) (lf 133605831098546) (lf 12214362166))) (node (node (node (lf 936845489248239752) (lf 138554169589866) (lf 936845489248239752) (lf 936845489248239752)) (lf 132503030849705) (lf 120960977617050) (lf 3244349)) (node (lf 7969822186296669536392) (lf 103366643826858) (lf 8929260084949279064226) (lf 3449251)) (node (lf 35736342749213) (lf 7047028745) (lf 139104127639725) (lf 117658348077086)) (node (lf 1384489) (lf 7852433429) (lf 1135041812513980628) (lf 117660227125306))) (node (node (lf 29139004497941) (lf 1089973376418857106) (lf 139103053766869) (lf 3342667)) (node (lf 120407194837147) (lf 106115557073053) (lf 131407143526567) (lf 86871082516496)) (node (lf 88521357631641) (lf 5436448781) (lf 1958119) (lf 12483584058)) (node (lf 10994520700901422022666) (lf 119311441748119) (lf 1121530463204868280) (lf 12885729344)))) (node (node (node (node (lf 10134560903) (lf 126458199326806) (lf 10134560903) (lf 10134560903)) (lf 7315365933) (lf 119311441764505) (lf 3293443)) (node (lf 100615582834823) (lf 1515577) (lf 1827031) (lf 3514795)) (node (lf 85837127537679366701088780) (lf 106115490054304) (lf 136904835670185) (lf 105563317338136)) (node (lf 352291) (lf 16174948557) (lf 64329148424243) (lf 14631157850))) (node (node (node (lf 93468824273035) (lf 133055940280416) (lf 93468824273035) (lf 93468824273035)) (lf 130853696299174) (lf 9150593986187708924056) (lf 3227941)) (node (lf 84628054252200188107210760) (lf 136902151184553) (lf 123709622460577) (lf 3482023)) (node (lf 10551681742394114621454) (lf 1876169) (lf 130857723322538) (lf 15369207836)) (node (lf 100617059377319) (lf 120410953392339) (lf 68727329415253) (lf 123157516910646))) (node (node (node (lf 10134659219) (lf 136355683172466) (lf 10134659219) (lf 10134659219)) (lf 132504104607917) (lf 53332555816989) (lf 3440961)) (node (lf 17044376608779) (lf 1548349) (lf 893029) (lf 3187075)) (node (lf 53328528793625) (lf 15638143177) (lf 9298240007368016167116) (lf 15369224222)) (node (lf 7046832169) (lf 14295916693) (lf 1693419988130267224) (lf 15369453626))) (node (node (lf 116558434312338) (lf 4094107701) (lf 139103053766813) (lf 3424599)) (node (lf 120409073885339) (lf 1135012671898615964) (lf 130857454854310) (lf 102264245534736)) (node (lf 88521357598865) (lf 15906611405) (lf 62129722695729) (lf 14362632278)) (node (lf 102815948431499) (lf 118761685926038) (lf 1711436585663037532) (lf 131954281152576))))) (node (node (node (node (node (lf 1335431) (lf 14631329882) (lf 1335431) (lf 1335431)) (lf 129204361715851) (lf 53332287348761) (lf 139104664527037)) (node (lf 47830836387863) (lf 1499191) (lf 139103053717661) (lf 3391835)) (node (lf 120409073901723) (lf 483359) (lf 66527500755017) (lf 123154966773776)) (node (lf 123708011454623) (lf 1949904) (lf 1657386792259289136) (lf 15704809578))) (node (node (node (lf 40133852274697) (lf 138552827412566) (lf 40133852274697) (lf 40133852274697)) (lf 11879686285) (lf 119311441666201) (lf 3514795)) (node (lf 100615985488007) (lf 66524279119897) (lf 1585320401323098144) (lf 3408231)) (node (lf 121506840682651) (lf 680003) (lf 1925227) (lf 136349643374616)) (node (lf 1466531) (lf 16174948497) (lf 134706483716275) (lf 15704899690))) (node (node (node (lf 774704907479523466) (lf 16108003440) (lf 774704907479523466) (lf 774704907479523466)) (lf 62126769446929) (lf 1558296054712582170) (lf 3162411)) (node (lf 119309428007063) (lf 1531963) (lf 1859683) (lf 3506547)) (node (lf 87971601793174) (lf 56630687899719) (lf 62129722712109) (lf 10940039198)) (node (lf 127005875364007) (lf 8043744303020015894674) (lf 112434676543674628493180980) (lf 131953610063926))) (node (node (lf 12013723795) (lf 1466419) (lf 53332555702301) (lf 3293509)) (node (lf 50029725442059) (lf 95507501207548606221221916) (lf 2007269) (lf 3441021)) (node (lf 53328528777241) (lf 58829979607051) (lf 16175194347) (lf 136350046027806)) (node (lf 12416589993) (lf 14832803989) (lf 136905641238713) (lf 136351925076026)))) (node (node (node (node (lf 1597579) (lf 15705071722) (lf 1597579) (lf 1597579)) (lf 8633859947400709554314) (lf 66526426865689) (lf 139104597278908)) (node (lf 47832447049751) (lf 101717107957911) (lf 15101321435) (lf 3539291)) (node (lf 8043618172539944263826) (lf 4362543153) (lf 108807751456828358694338600) (lf 138548129792016)) (node (lf 106113677861009) (lf 1712209) (lf 132506789224625) (lf 16912769148))) (node (node (node (lf 1812045835) (lf 131956025983066) (lf 1812045835) (lf 1812045835)) (lf 8707709976289488486540) (lf 136904298930377) (lf 3490073)) (node (lf 7895918115861830975622) (lf 106115288719529) (lf 123710025212121) (lf 3441003)) (node (lf 121508719730837) (lf 630857) (lf 1630362445917274154) (lf 100066027552796)) (node (lf 1417379) (lf 8855446076609772716176) (lf 134156727894194) (lf 16912859260))) (node (node (node (lf 1187857) (lf 133056342933606) (lf 1187857) (lf 1187857)) (lf 132503030849709) (lf 122060556427474) (lf 3391797)) (node (lf 119309428007049) (lf 103916399583387) (lf 106994141370980030466244642) (lf 3375481)) (node (lf 122056462254230) (lf 1646665) (lf 132507057873101) (lf 105563719991326)) (node (lf 8486322024707362447522) (lf 5704933397) (lf 139104933028053) (lf 105565599039546))) (node (node (lf 14161436819) (lf 133602945163411) (lf 123709890978005) (lf 3342663)) (node (lf 87421711769747) (lf 103916399599773) (lf 1612345848116297798) (lf 3383707)) (node (lf 53328528744465) (lf 6241755211) (lf 16040943847) (lf 12214255651)) (node (lf 15637881001) (lf 1540279456911474758) (lf 136905574121656) (lf 117660629778496)))) (node (node (node (node (lf 4764852231) (lf 16913031292) (lf 4764852231) (lf 4764852231)) (lf 4094009387) (lf 66526426767385) (lf 3162371)) (node (lf 87421443301511) (lf 101167352135830) (lf 14967070935) (lf 3440993)) (node (lf 1286173) (lf 106115557105825) (lf 136904835915945) (lf 11678187544)) (node (lf 8265006124671624741008) (lf 62127843385361) (lf 1085498367650955440) (lf 1425475))) (node (node (node (lf 10403029131) (lf 126458870415456) (lf 10403029131) (lf 10403029131)) (lf 96768768688294) (lf 9150593986187843240136) (lf 3522847)) (node (lf 48929945346069) (lf 136901614297257) (lf 123710025113761) (lf 3408241)) (node (lf 8117414157133615890572) (lf 1745091) (lf 130857723322594) (lf 117658213859356)) (node (lf 125355869667490) (lf 63227623530515) (lf 2007157) (lf 13087719478))) (node (node (node (lf 936845490254913676) (lf 133057014022256) (lf 936845490254913676) (lf 936845490254913676)) (lf 106114751783057) (lf 122060489244826) (lf 3277117)) (node (lf 7969822190145161576584) (lf 103366643826842) (lf 8929278099347788546210) (lf 3473785)) (node (lf 53328528793629) (lf 14564335817) (lf 130307900154029) (lf 119857371365406)) (node (lf 3288670247) (lf 14564368595) (lf 1135043461982748884) (lf 119859250413626))) (node (node (lf 46731190542357) (lf 3825639475) (lf 121510733455517) (lf 3457357)) (node (lf 102814874558611) (lf 139101174472877) (lf 130857454854370) (lf 10939924496)) (node (lf 88521357631633) (lf 100344827939109294114947084) (lf 16040911023) (lf 12885426211)) (node (lf 102816082665643) (lf 122610110881943) (lf 2072701) (lf 15369502784)))) (node (node (node (node (lf 11208417415) (lf 128657222615126) (lf 11208417415) (lf 11208417415)) (lf 11879686315) (lf 123709622509769) (lf 3326211)) (node (lf 118209782161559) (lf 66524816023607) (lf 14967038111) (lf 3539297)) (node (lf 85837127663781805736280084) (lf 106115489988768) (lf 9150666052579048063176) (lf 13087473688)) (node (lf 417827) (lf 15101206729) (lf 1666395641519816786) (lf 15033811040))) (node (node (node (lf 15944059559947) (lf 136354475212896) (lf 15944059559947) (lf 15944059559947)) (lf 130853629149350) (lf 1794139) (lf 3260709)) (node (lf 84628054252200188107194376) (lf 136902151184537) (lf 1013431976714764496) (lf 3506545)) (node (lf 88521357615255) (lf 1745101) (lf 129758144512170) (lf 131951865233436)) (node (lf 96218610196615) (lf 133605092925651) (lf 68727329415221) (lf 12214640694))) (node (node (node (lf 10403094675) (lf 138555109113976) (lf 10403094675) (lf 10403094675)) (lf 106114751733905) (lf 68725718605853) (lf 3522881)) (node (lf 50029859676187) (lf 68723570860061) (lf 958565) (lf 3219847)) (node (lf 35736342749201) (lf 15638012041) (lf 9298240007368016167084) (lf 126454441230366)) (node (lf 11879653543) (lf 14832836821) (lf 1693419988130267192) (lf 126456320278586))) (node (node (lf 116558702747794) (lf 7852204085) (lf 139103322218709) (lf 3473751)) (node (lf 102815008776339) (lf 532539) (lf 130857387704486) (lf 105562780467216)) (node (lf 106113677910169) (lf 15906480269) (lf 62129454063665) (lf 14631067738)) (node (lf 129205167038635) (lf 122060287959190) (lf 1711436585663037500) (lf 133053792796736))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1be4430c2470f29 0x21961c7838890c7 0x1a92433c8630b0d 0x140c41f46a58dde) (w 0x18a432f4869906e 0x21ae36a86d28cbf 0x21b636986d50d71 0x13da437c3570879)) (q (w 0x109c1a2487189a2 0x21ce1808790884f 0x1b4c43ac6d50d2d 0x178443cc4ab10ef) (w 0x21f628185dc90f7 0x21fe31186d30bc1 0x1aa2440c3990de9 0x79429246a98c4a))) (q (q (w 0x18de31486369107 0xa62442c205047d 0xb62443c09d038a 0x134429b488981b6) (w 0x223604b814c9117 0x223e1cc816f0955 0x22463d983090e9d 0x224e17f83010f61)) (q (w 0x1c1a433c50310cd 0x1e4a0afc16302be 0x9c400a489585fe 0x1b743254897834e) (w 0x2266055814e8c97 0x160a44dc35707fd 0x140c44ec5e310da 0x93c11d489f8a8a)))) (q (q (q (w 0x884111860c9143 0x12540c3814c9147 0x229e2478452914b 0x1a52454c1c709f1) (w 0x12a4455c6e30dca 0x22be04d814c915b 0x2016402877d0029 0x1a6a458c62b0dc1)) (q (w 0x10cc2fa48b38d3a 0x138c273884b057e 0x22de1308320916b 0x1a1245cc3050e99) (w 0x22ee34986858dde 0x1dfe403877f0029 0x52403c6850dc1 0x5240bc78f102e))) (q (q (w 0x523bcc7ed0ef2 0x523c0c7811012 0xbea3e9c7d30eea 0x202618e8321044a) (w 0x190c19a86210cd1 0x120c23f8344917b 0x22fe114831e8907 0x6da460c2f70c22)) (q (w 0x107421348c38576 0x109e0e38238883b 0x43e088800b021d 0xd12088c5790f29) (w 0x1e0c00a48c58736 0x231e195844e8f07 0x232627284e70c15 0x19f2465c473089d))))) (q (q (q (q (w 0x1bbc33c48cd8daa 0x182a468c6cf119f 0x234e1a285d306f6 0x235617f83070e9d) (w 0x235e3db87710029 0x346158809901a1 0xc7a0fcc1f90475 0x236e17b88d98496)) (q (w 0x1f2a23cc4790689 0x23763de87b9080a 0x1b8a46fc8cf0d25 0x7940db48e18dca) (w 0x189c34d84a891c7 0x239612881b68c4f 0x8943e087710f22 0x1df4472879a8ee3))) (q (q (w 0x52a472c2251036 0x92c0db48e78206 0x23a6426878f0f5e 0x1f74461824b0f25) (w 0x9443d747758eea 0x1df40db48e991d2 0x198c19a477d9036 0x1394273860c9037)) (q (w 0x21343c781b691d7 0x6ac31086428f1f 0x190e101823e8c43 0x7dc16a828d047d) (w 0x23be180874a91db 0x23c607f80910291 0x1852479c5c90be1 0x87c16a48f58922)))) (q (q (q (w 0x238a47bc2e90636 0x68c2f885f309ce 0xb5c01d82d491c7 0x68c0d3829a91f3) (w 0x40c07f877e91f7 0x81411c48fd820e 0x2406081814e91ff 0x14f2481c32b0801)) (q (w 0x12840a74905840a 0x24262bc8614920f 0x14e2485c2590635 0x124c30a490d89a2) (w 0x1a1e3728686921f 0x7ac0db49118cf6 0xa52489c2250be6 0x22d448981a3034e))) (q (q (w 0xc7419085d90866 0x1fa45ac2b10322 0x4be02e83e7025e 0x244e06c80d70982) (w 0x24563a483070f25 0xf8c02f812900fd 0x26406889130292 0xac40c8831d092a)) (q (w 0x71c2bb84fc81a3 0x244e0e3823e8253 0x5248bc5790715 0x15e43a9874d0c86) (w 0x1cb417087ae9233 0x1d2418187949237 0x13ce28184f2923b 0x5248fc6130c85)))))) (q (q (q (q (q (w 0x52490c76d0f32 0x1fa47dc90311f6 0x17e02f83e70256 0x4ae3b284c90ec1) (w 0x248e27084e70b59 0x742492c2030475 0xd6429141d18346 0x8f2493c5950b26)) (q (w 0x17ba494c1bd04a2 0xa5a495c4e309ce 0x24be049892d84d6 0x24c61ab835d0b2d) (w 0x135a312c6250d75 0x1eb235dc00f0a7a 0x20a2499c79b080a 0x24d639d884108be))) (q (q (w 0x24de110822d0a79 0x24e6272837b0ac9 0x1ab249dc5b90bc1 0x21b42f146ad8dde) (w 0x24fe0d882c2927b 0x1b0a4a0c3b108ad 0x3f40ca46c38daa 0x251637786c09287)) (q (w 0x1ad20e7c1e1039d 0x22c43604947928a 0x180431186e69163 0x13942b146238da6) (w 0x165c2c9839d0ac7 0x252e47086d09293 0x52a4a6c1f70475 0x1b7430b494f820e)))) (q (q (q (w 0x6ac000863912a3 0x255620a85e092a7 0x1b3a4abc5b90ecd 0x256e2d08959928a) (w 0x257631586c10b41 0x24abc9570ed1 0x1b9a30bc6190c2e 0x87c18d461990fe)) (q (w 0x84c107887f85d2 0x257e47086b68427 0x114a4b0c5b90b45 0xa7c3ca496388b2) (w 0x18a4329429f8f22 0x194e15189548c53 0xe224aac0a3029d 0x138426a49658742))) (q (q (w 0x11a42fe44d58352 0x12b443b85e292cf 0x25a628185e2895b 0x16024b5c2050475) (w 0x11d423c496d90ca 0x11e61f085d288eb 0x1ac2084c10908a1 0x89411d46b18d7a)) (q (w 0x77c11d496f8442 0x25ce1ed83c892e3 0x18424bac2af0635 0xcac22b497787ca) (w 0xe6428184ac92f3 0x25ee2db85e0895b 0x12fa338c6dd0ce1 0xbb4307497d8746))))) (q (q (q (q (w 0x26062a2860292ff 0xe324c1c5710719 0xf0c22b49858222 0x26262a28584930f) (w 0xe0a4c5c5750719 0x11c41a2498d8aea 0x264600f8400931f 0x148a4c9c03b0475)) (q (w 0x26562c8859503d6 0x107e20c841f0689 0xd124cbc3a30b29 0x25642d14999885e) (w 0x1b042cf499b8bc2 0x10242f0462b8c56 0x267611082368d83 0x17b24cfc4c90ff5))) (q (q (w 0x17ca4d0c5010b6e 0x7bc29049a38a02 0x17ca4d2c5ed0be2 0x81c11f49a783d6) (w 0x23161cf88c4840f 0x22fe49c822d117d 0x24e62b583a30705 0xa5c4d4c1e103a1)) (q (w 0x524d6c29b1357 0x198a38ac71f0e2a 0x198e19a800112a2 0x1dc03980270046) (w 0x1de0b280bb017a 0x1c7e2bb857309a5 0x254617682eb0919 0xd120d6c1ad0029)))) (q (q (q (w 0x9b414d43ab8756 0x13141bc84c0935f 0xce419f843b1363 0xf842b0860a9367) (w 0x9b416d49b5868a 0x26e617482d8936f 0x130245ec8bd0355 0x182a4ddc4c306ae)) (q (w 0xf5c22749bd87c2 0x134e27084d2937f 0x1afa4e0c3990955 0x7840db49c38d3a) (w 0xb6c14b829b03fe 0xf942d649c584da 0xe0e2b88382938f 0x17c24e4c4730c1d))) (q (q (w 0x1eba4e5c5ed03de 0x15bc48649cd8c1e 0x273e13685b4921b 0x2f24e8c1c709fd) (w 0x6da4e9c025055a 0x27564e5860b045a 0x164a4ebc5a90ba5 0x151429549d984c2)) (q (w 0x24e6249893893b7 0x27761f988df0955 0x198a4efc1890639 0x26621d9c3bb0766) (w 0xea41d549998852 0x105443c85e28753 0x127420043ab8a06 0x15e44b8823e90f3))))))) (q (q (q (q (q (q (w 0x111445d84a692e3 0x187c32d867493c3 0x53233ac00106d2 0x270c34d49e382fa) (w 0x279e13685ae93cb 0x27a628283950b01 0x150207ac0f50295 0x51a4f5c4d10c26)) (q (w 0x15440db49ed82fa 0x129a4f7c9cb134a 0xe1a33ec67d10ea 0xc243a44875871e) (w 0x270c2c049f18942 0x12ac3d4869b0a06 0x184c1c3838f074e 0x270e249879f0f4a))) (q (q (w 0x22fa4f9c9f10f21 0x1cb245fc31d05f2 0x5740b3874901e2 0xf6022803c93eb) (w 0x13e2022c209136d 0x15940e185138a26 0x16b410085cd036e 0x1e8c3b684d113d6)) (q (w 0x129a100c613067e 0x128448a49eb882a 0x7424fcc04513ef 0x55c39649fb83be) (w 0x27e64fc89f293fb 0x27fe2d8826d1229 0x16dc4ff4a018b96 0x1ebc375845b0bfa)))) (q (q (q (w 0xebc34d854d0d3a 0xcfc2a189c30956 0x1e7c24c879d0942 0xc724e1c38f0926) (w 0xac445f49ff85f2 0x1be43ca872d074e 0x5840b181570e2e 0x24cc4e1815113ea)) (q (w 0x1d243cf8a010f5a 0x184c2508493070e 0x27cc100849d13f2 0x22fe18287928403) (w 0x150444b82230415 0x165a105c6130b6a 0x14041c7829513f6 0x1774252829d0f52))) (q (q (w 0x1b4434a85e110fa 0x116c2fe86e30dca 0x1e724e1c7a50c26 0x24cc4e189f58932) (w 0x124c3cf49c38f5a 0x1ebc24e89c313f3 0x16c42db85cb0b9a 0x13444f8879104de)) (q (w 0x80400a85430416 0x1cb2100c76d0f32 0x116c22e87af05e6 0x270e22d89cd0417) (w 0x9b44e6c3090f21 0x12844f8c749122a 0x28062e589fb8b62 0xb6c08682eb1239))))) (q (q (q (q (w 0x273c136853305aa 0xa62501c0050006 0x2452502c1c1056a 0x11644e14a039406) (w 0x1d2450189cc9387 0xcd2501c4990942 0x27f425346698cd2 0x281e17c89de93fb)) (q (w 0x8064c18a030401 0x1594501c2230a81 0x1a0634e86809413 0x2472461c8c30641) (w 0x21b42c04a0b8302 0x1e943d4850310fa 0x19463308650941b 0x1e52507c0ad0801))) (q (q (w 0x1b543444a1190e6 0xdec1c14a138da6 0x1e8c3cc8201068a 0x285e2508748942b) (w 0xdec1c3c613070d 0x1e8c3cc8201068a 0x61c3ca4201942a 0x74250ac915112a)) (q (w 0x286614a8297003e 0x12a250dc499089d 0xf6c4d24a1d9176 0x28862b38614943f) (w 0x288e1be837b097d 0x28963c981070e91 0x287e1a28999143d 0xc243ca81870e91)))) (q (q (q (w 0x28a624e8982944f 0xc244e2c9c50f21 0x1d243d1876d122a 0x12841e3806900da) (w 0x260c10087990932 0x1e52515c33f1452 0x28b60a88163063e 0x28b44f088891229)) (q (w 0x15941148223045a 0x1d243d185f708b6 0x247417689149113 0x28be3d7860f145b) (w 0x269449984a11112 0xf5c1ed83d90f3a 0x28a451583450782 0x8041d887990f46))) (q (q (w 0x22264c189f91306 0x1be438b82631185 0x58c0b0815d0f2a 0x98e3d1876d02a2) (w 0x1a5c461c8cd07e1 0x2784253813b119b 0xabc14a413b84c6 0xf5c3b689ee9457)) (q (w 0x22242a7834507b6 0x27be10087a30f32 0xfc4040808f1389 0x1a4c3c986ef0cf2) (w 0x278425380db01d6 0x98c22d89ef1266 0x128424987490f3e 0x15444c183b10eda)))))) (q (q (q (q (q (w 0x15343d783c10f3a 0x153c1a283bf0f36 0x8043d187991112 0xd141bd898c811f) (w 0x98e19f8a0881d7 0x7842f94679878e 0x6da377c51709f2 0x155e1ed83450aae)) (q (w 0x183a444ca03036d 0xd141eb83d913aa 0x1be22a9c5530b92 0x129c1cc815100b2) (w 0x1b8c3728695094a 0x3aa02cc45b0bfa 0x98c04787990f46 0x23c2b784d10f46))) (q (q (w 0x1e8c3cc82010aa6 0x77c02c40eb8eda 0xdec1bf84f903c6 0xf6c2ab83450a2e) (w 0x15bc26885430b6e 0x8042a987af011e 0x1663b687a30f32 0x16bc037849d0cf1)) (q (w 0x23c2b784d100b2 0x154c21f80eb0f52 0x1db43d187990402 0x100c377888880b3) (w 0x23c2b784d100b2 0x3ac4fc876d0f46 0x17f202cc0eb13ea 0x13fa075c58112be)))) (q (q (q (w 0x1640f1c4f71106 0x23c2b784d10f46 0x98e28885ec80b3 0x4ea1bfc56f0c29) (w 0x1d243cf845b1266 0x98c1bf84a10926 0xf5c1ed879d0f36 0x1ebc1a283c1077e)) (q (w 0x1642a685510a9e 0x8041d887990f46 0x2ac2004059811e 0xc141848a24811f) (w 0x8062f482968277 0x1482131c471089d 0x24bc21c43bf83ca 0xa5400f88e3002a))) (q (q (w 0x7fc10482b3052e 0x1e4448a891d04da 0x124c3a4853d0612 0x1643cc876d0942) (w 0xf064c18a290c26 0x154e1f988df0949 0xcd22abc3990df1 0xaac38b46678cce)) (q (w 0x1b8e2eb85ac8cf3 0x1772377c1871361 0x175c2d8488390ee 0x2454184879104da) (w 0x1e8c2fb84a10e92 0x16c4165860c9113 0x116424489fc938b 0xbcc10589fc93ab))))) (q (q (q (q (w 0x1b5434b89d50c22 0x27142db85dd0da6 0x12843a4853d122a 0x22243d786130a06) (w 0x1eb43d487a51266 0xf044c189f9093a 0x1643d18799068a 0x26521e0c98313ea)) (q (w 0x87c0db4889873a 0x14f42c885950a32 0xd141e08567073a 0x1db43d180590f32) (w 0x1e641a280591112 0xe761e085670f46 0x115a1e0c69d0d19 0x28041ce45918216))) (q (q (w 0x644505468d9306 0x271604c814c9113 0x275648e80ab10e5 0x22524e6c9cd0e91) (w 0x260a4f7c91d020e 0x21d425249f593f6 0x21f436986d50d2e 0x1b4e22d87a50f52)) (q (w 0x27640ef8295053d 0x14042c9821f036e 0x1b642f085dd053a 0x14dc34d85a70d3a) (w 0x26541c784a50a7a 0x12643ce845b0da6 0x1ebc249879f1266 0x1db44fa85b70b9a)))) (q (q (q (w 0x1eb44c186130f46 0xa7e02c839d0d1a 0xa7a1cec2dd0635 0xb5a14fc983093a) (w 0x124c4be468d85d6 0x13442b785368d37 0x1b5602c829f0da7 0x1e523b6c1931239)) (q (w 0x4ec3c882b313de 0xa5c00f829490eb 0x2766250861492fb 0x243a4fac2b30be1) (w 0xcb426a49f98ae2 0x27ee030807e89ab 0x9d2269c1a909a5 0x68c0e64275834e))) (q (q (w 0xf1e19583c6839b 0x17522e9c4e70ba5 0x6a426b45d589ce 0x9ce0d3827289af) (w 0x8321e5c32b0795 0x694108420d834a 0x83e0d2820e8423 0x74a1e4c32b0791)) (q (w 0x139c2e841d38346 0x175e27385d68ba3 0x147a2b0c4e50ac1 0x138c290451f89c6) (w 0x149627185248a43 0x15722b2c4e50ac9 0x13942af455d89ca 0x148e27185228abf)))))))) (q (q (q (q (q (q (q (w 0x245a4c3c497130d 0x12744c649fd8942 0x73e0d181ce9403 0x11e24b9c32b12e5) (w 0x1284484447989ce 0x1c7e0d4871e9407 0x1bba4ebc4e713ad 0xc344ea46ef892a)) (q (w 0x27be18689ee93ab 0xda22e3c4df0b8d 0x136c2874369864a 0x137e26f85c489b7) (w 0x6ea0cfc19f04d1 0x6740fa419b8336 0x7d6191834c8377 0x1332134c3230695))) (q (q (w 0x684265434b8342 0x6860d084ce869b 0x532265c5791249 0x27450244cd8942) (w 0x84e0d28212899f 0x2462192c3250ce9 0x6a435d450f8e8e 0xc9e19383b28b8b)) (q (w 0x21d9c8c911a5 0x187c000461d8c3a 0x630d80008c3f 0x6aa30dc6390355) (w 0x18f40d546398c76 0x18f631f81aa8c77 0xa120d5c6410355 0x196418542858c9e)))) (q (q (q (w 0xcd633283348617 0xa121bbc67706ed 0x1af41bb42858dca 0x18be34e862e86ef) (w 0x18d2318c6610c61 0x1b7435046358cc2 0x190636e866a8c7f 0xc2a323c6dd0c8d)) (q (w 0x1b7c31c430b8dba 0xcd636f83348c73 0x231dc6cd0c75 0x1acc31e40018d66) (w 0x18b6348862c8c7b 0x199a30ec6910c39 0x196c30f464f8d22 0x68e0d180148c3f))) (q (q (w 0x520d4c1a90029 0x69c00a41a5834a 0x6be0d78014834f 0x5232cc7470029) (w 0x1e2c00a465b8f0a 0x19963c480148cc3 0x52333c72b0029 0x1e1c00a466b8f1a)) (q (w 0x5637b80148ceb 0x6da003c007036d 0x440db400d801a 0x6de3bd81b68023) (w 0xd321a5c3290695 0xca40d0434d8652 0xca626c834a8343 0x6821a5c4d90699))))) (q (q (q (q (w 0x202c3c141a189b2 0x136619684d2869b 0x1c7a26bc4e109ad 0xf6c4eb467789c2) (w 0x6a619681a88d23 0x81a0dbc80b036d 0x1d4c32c42078ae6 0x196e406865a8cb3)) (q (w 0x1992330c8130cc1 0x1cd433346659022 0x19ae40a866a8ccf 0x5233ac80f0ce9) (w 0xec2e240158e02 0x1e444398a268b8b 0x102444487168d3b 0x1e9c3d48545141a))) (q (q (w 0x9b450a46a1871e 0x15ac35046b38d3a 0x1ebc3d683f90f36 0x172c1f284bf0982) (w 0x16b42db83e10b9a 0x1aee4fc879909a6 0xf6c26086b30b5d 0x134c35d83d907ae)) (q (w 0x1e643d1834513f2 0x1aee15987908d67 0x1e4235ec3050f2a 0x1852366c3050156) (w 0x63439646b38d66 0x1c0d346dd88be 0xe6c1c246df801a 0x15ac30a46b38d66)))) (q (q (q (w 0x1bde1a988bc8dcb 0x141e28385091179 0x83a284c5e70635 0x1a44d647018076) (w 0x884107471f800a 0x1cd616d872b85ae 0x19323a3c00b00da 0x41c229464d8c3a)) (q (w 0x178446883f08ef7 0x1e164bf87ae8f07 0x16d23c3c3d9138d 0x1aca3c4c5af07b6) (w 0x15a430a46b38926 0x1e361fc879a8f17 0x1db2406c8c11369 0x1b74430476d830a))) (q (q (w 0x1ad437085850bfa 0x1ace4c586b28dbb 0xc7a407c0f10295 0x142c45e481385ea) (w 0x124c35948158a1a 0x218603783c68d67 0x2482468c95f0bfd 0x234e0068011000e)) (q (w 0xc7418f82bb04ba 0xec42d849198f46 0x271e050829692bf 0xbb4308426f84de) (w 0x28161d883f093af 0x282605280ad1241 0x1142505c1df0529 0x1cac4db4a258762)))))) (q (q (q (q (q (w 0x22c42fe472b84da 0x16e426485450b3e 0x28a64c187a6944f 0x1ea43d283b9144e) (w 0xf641ef84590f1a 0x11bc3ce847f0f5e 0x1eac3cc87a3068a 0x1eb41d184b10d66)) (q (w 0x1114509887c8963 0x1a9a509c3b90812 0x284c3c646a791c2 0x6443a4871701be) (w 0xf641ef8459030e 0x11bc3ce84810e5a 0x1ebc35987ab0b72 0x1e643d1834508fe))) (q (q (w 0x177a3c6c7a90f4a 0x1b9c43588890cf2 0x1e343ca891b0c02 0x12041ef8459098a) (w 0x1ebc35987ab0b72 0x1e643d1834508fe 0x124c3d287a90a06 0x1e3640384448cf3)) (q (w 0x150c1dc80df0bfa 0x12544ca879b0e92 0x16e43d186130922 0x201e35987ab0f5a) (w 0x2446222891107e1 0x26561dc8409010e 0x120439688070dc9 0x11bc3ce847f0f5e)))) (q (q (q (w 0xd143d6867908b2 0x11be25887990f46 0x11bc23fc4931315 0x1206046878288df) (w 0xd141f283df1349 0x11fc23787990f46 0x12c618486ba88df 0x234a237c93908dd)) (q (w 0x245233cc7a3057a 0x1af235dc7930d9a 0x247235ec793112a 0x1302366c18d02f6) (w 0x28449047838926 0x143445e4807814e 0x28c611185649427 0x1e0a519c5370a82))) (q (q (w 0xa7418d478388de 0x161c2f18a2d0482 0x117c31286cf0f5e 0xfc44ca867f119e) (w 0x61c3a4808701be 0x1cb444487170812 0x24f233fc3b90d9a 0x19fc3ca88670556)) (q (w 0xe942ba87a50a06 0x1ea435987ab0812 0x19fe1c788890e2e 0x1cb4517845f144d) (w 0x27540558795031a 0xfe41ff83b107b6 0x19fc3cd85750f4a 0x1acc3d584bf0c2a))))) (q (q (q (q (w 0x11bc3cc87a3068a 0x1e0c249869d0f52 0x19fe4fc87ad0f4e 0xfc234ec98d0f49) (w 0x15145064867811a 0x1e9c40687af0b72 0x18541c785710aea 0x11bc35987ab0986)) (q (w 0x1e643d184030f52 0xfc4040814c901b 0x24f62f086cf119e 0x182c11685711369) (w 0x24f42dc87af0c1e 0x20343ca891d0556 0x100c23784930c2a 0xee4215871707c2))) (q (q (w 0x1e8c1a284190f36 0x1eb435987ab0f32 0xa8c240480d8cfe 0x265422f87848903) (w 0x1e160c3874901be 0xb84311c6230bc1 0x1e92170c5b908be 0x19742b7886b12d2)) (q (w 0xb7411683110ac2 0xb843d7860f0c16 0x2474155818510c6 0x285430a87850f2a) (w 0x1ea4366872d02a2 0x1e6c38b880d096a 0x100c20c842b07c2 0x1e643d183450cfe)))) (q (q (q (w 0x1acc3d587ad08de 0xb8626487a6830b 0x13020c2c9390309 0xef42274419891e) (w 0x1976247844e8857 0x18542b885750d41 0x28b233fc48f0b72 0x19fc3d789c90ef6)) (q (w 0x10ac3cd865d07b6 0x1eac20c8a15097e 0x1e643d183450d66 0xd144df848f08de) (w 0x1eb423787990f46 0x10660c2879d091e 0xd1420c89bf0d35 0x123c23787990f46))) (q (q (w 0x24820c2c1850f3a 0x123c1c6441980ca 0x19761c784c28857 0x1eba33fc98b0f49) (w 0x152445e46a18b72 0x89413246cd8a96 0x16823bdc321063a 0xba418f478584ce)) (q (w 0x10a43c1480d84ba 0x1e643d18345030a 0x1b741dc862a8f07 0xfe426485b70f36) (w 0x15143d28a1f134a 0x18543d4838f0aea 0x1eac249869b097e 0xd14214846f0d66))))))) (q (q (q (q (q (q (w 0x1be40c287990f46 0x1e9c3ce87830eda 0x1a6c2b0462b93f2 0x173c305860f045a) (w 0x11bc4fc862b0f5e 0x1e643d183450852 0x287c227460b830a 0x123c30a869b0aea)) (q (w 0x614214846f0c16 0x6163cc87a3068a 0x1112214c5b70be1 0x182e06f846f88be) (w 0x277a315c06f0e3d 0x1e44175869b8562 0x4e4184891d122a 0x1c7e31880768dbb))) (q (q (w 0xc8411281e904c9 0x1e0e06882b1063a 0x89449ec7a311a5 0x1164105861092d3) (w 0x13442b781e2936b 0x26c1fd41e38f46 0x12241a249bf893e 0xf7c4de4487890e)) (q (w 0x161c0ed85de937b 0x15142fe49c98a1a 0x28361d883f893ab 0xffc1fc80690795) (w 0x289e1a585a0943f 0x21c204dc09b07fd 0x27c1ff48718ade 0x28d60ef893c945f)))) (q (q (q (w 0x1aaa51bc25f1279 0x22ac2534a398c42 0x16e44ea4a3b8c02 0x28f6085845293ab) (w 0x16411183390ac9 0x15bc268888b0a82 0x222e17682d88acb 0xb62466c8cd094d)) (q (w 0xf2251fc20901f2 0x98c520c45300da 0x98e247833f08e2 0x362238c06f0e8d) (w 0x4be18e80d7025e 0x1d1e17481ff05b1 0xa5250fc33b143d 0x17403f4a4384da))) (q (q (w 0x1e9202ec0d701b2 0x11a4254407f8ade 0x11ec23b834481b3 0x15041be8a3088ef) (w 0x16dc2f7447b8a6e 0x28c605483fe8a6f 0x180a522c2b30635 0xb7c25488ab9156)) (q (w 0x9d414d4a4788d2 0x292e05381cb1493 0xd12526c4030be1 0xd1220dc4250836) (w 0x17c2216c435085a 0x29042274a4f8baa 0x78414881cc9483 0x7361ff84fb003e))))) (q (q (q (q (w 0x29462aa82f10c21 0xb5416c806b04e5 0x186c32381ba94a7 0x295e135829a94ab) (w 0x18942fe89a10b01 0x268634a88e10d32 0x17ca506ca0d0889 0x61228bc517056e)) (q (w 0x189a52cc33b067e 0x198a313c6eb071e 0x9ac490402f805e 0x129c45d84468cc7) (w 0x80610085ae9177 0x296e13681ff05a9 0x136a52ec9e50951 0x113a198c4df0662))) (q (q (w 0x9b416b444f86fa 0x29862ac860c94bf 0x21862d688610b5d 0x2862531c2e90635) (w 0x18fc30d4a6584da 0x5e43a441a18342 0xcfc5204a678e5a 0x1e9223dca3308f6)) (q (w 0x7ac2904a339402 0x13de2ba84f694d3 0x7d2535c16f0e2d 0x187c192866f065e) (w 0x111400c803300b6 0xc961f883ef0886 0xda2197c6390c91 0x74230fc81b0ce2)))) (q (q (q (w 0x286a337c5190a22 0x219a338c3e507b6 0x5a42544867880e 0x27942c24a1b8732) (w 0x7d2537c4a914db 0x661f883ef0032 0x18020fac3b90649 0x21dc25343258b72)) (q (w 0xcd619a866c90ef 0x24f2336c25b146d 0xcec2454a7185ee 0x29d62b287a494e7) (w 0x188435586cb0661 0x16042c281dd0432 0xe3c4c643318502 0x29de159831c931b))) (q (q (w 0x259253cc3d70da9 0xa3c2d949658ad6 0x29ee130893c8b67 0x16c221bca79086d) (w 0x9c416d4a798b6e 0x29fe1eb83ca94fb 0x12aa540c49d0719 0xe5428588839106)) (q (w 0x206c32080189507 0x190634086c68033 0x1582340c5b70b45 0x27942c34a85867e) (w 0xfc2543c3991382 0x107404d4a898772 0xfbe1dc83ee8137 0x280220ec0a10291)))))) (q (q (q (q (q (w 0x124c1c24a8b918a 0xa52546ca59118a 0x14243064a8f84ce 0x14642c4858d14e2) (w 0x162612e8a7a8a13 0x1b221cdc39b1331 0x8a4306458d8c3a 0xc740f589688d93)) (q (w 0x29ee2f589698642 0x2a460bc82eb1229 0x22ae23488ab094d 0xc6c16e8a910e5a) (w 0x14843d381eb0a8a 0x5443d485750ae2 0x1e7c3d78a7b0c2a 0x29ee2f5835d0806))) (q (q (w 0x1eaa549ca631279 0x13a43d381f50da6 0x160c29085430a8a 0x1dac3cb824103d6) (w 0x1eaa0fac5010f52 0xa541dc86d393e2 0x2a4c39681e50c16 0x18940fa831b1522)) (q (w 0x1a4c34c88cf0d0a 0xc244e18791094e 0x1e6c3a489150f3a 0x54424e84a10932) (w 0x17ac2f28a7b12d2 0xd74201879f0f5e 0x1e9c0f187aa83eb 0x180c30085450b72)))) (q (q (q (w 0x11a4253869511c2 0x54416e8a910e5a 0x7ac0f783210636 0x1ea43d6851f0a4a) (w 0xd74201879f0f5e 0xf842ea41e383ea 0x23da28fc5ef03eb 0x1e422f5c91513e2)) (q (w 0x1d244f88309052a 0x29ee2a28a2892d3 0x270434c86250b0a 0x29b44e04a958732) (w 0x19b437c4a978732 0x151454dca971533 0x1ebc3d489830f4e 0x54418d82410806))) (q (q (w 0x9d254ec79f063a 0x1e4414a82990142 0x1e4c48a8305153f 0x238429b86009543) (w 0x1cb423484a70d2a 0xb743d781511522 0x1e9428286cc9547 0x18041bf85bf0b7a)) (q (w 0x189447087a70b0e 0x2a5c34c86950a8a 0x1cb42348169094e 0x2a8437c82eb0732) (w 0x24f40ea81df04be 0x2a8c1908241044a 0x1dac3cb87a10f56 0xb7420187af0f52))))) (q (q (q (q (w 0x2a862348a3a8a0b 0xb740a88a910e5a 0x11a40b48a3a9547 0x29c40789209477) (w 0xc143c8826f0532 0x28ec39682eb0f26 0x77c12f89690df2 0x2a8c1908225127a)) (q (w 0xb7428285ef0b6e 0x100c3cf87af153a 0x27a4334450583c6 0x106c27b836b0f4a) (w 0x1e5c3d087a30f32 0xa2c27684da86d7 0x2f44ee859d06a2 0xdac3cd808d10ce))) (q (q (w 0x1e643d584d70b7a 0x1a7c32886310bb2 0x17f42c08693119e 0x914234869511c2) (w 0x18943d385450b0a 0xe64201888f0d32 0x39c3ce428b8d56 0x1441e1861d023a)) (q (w 0x16b43cd80890106 0x134c43380bb017e 0x137c27483cd07aa 0x1b2c145859b0662) (w 0x91417186210356 0x15142c286030bfa 0x189447089830f4e 0x1a543188635119e)))) (q (q (q (w 0x11a434f86930d32 0x1be43968399111e 0x1e640a8818302f2 0x100c3b587970f42) (w 0x8542f4829d0bb2 0x1d2415f87170cf2 0x20e15987910612 0x96c37c816f1529)) (q (w 0x1c5c041831f0482 0x1af433c82bf05d2 0x1e7c3d787a90a0a 0x28d2041c1e30806) (w 0x175425089690bd6 0x39e2f783e10636 0x24f40ef84a112d1 0x2a8c2ea8321044a))) (q (q (w 0x16dc20187af01ce 0x27ca073c5ef07c2 0x1e7c04180e70566 0x1fc30a408383c6) (w 0x39e17288bc80ff 0xa2e0a882411535 0x1e7c18d831d14f6 0x77c54f43318806)) (q (w 0x1e4c48a893d060a 0x1e421b5c22505d6 0x29ac54b43cd938a 0x1e4414c86f90132) (w 0x24f418281df04be 0x9041758793122a 0xe3c34e43d5844a 0x18942c185850a06))))))))) (q (q (q (q (q (q (q (q (w 0x1cb423486030dd2 0x260c3d3854507aa 0xb7420183210482 0x134e53d860287ab) (w 0x11a4253869511c2 0xf540a88a910e5a 0x100c3cf833105ba 0xb9c30043318f5a)) (q (w 0x18f4366865708c2 0x21ac2f089c9054e 0x1a5434b862511c2 0xe644e083070d32) (w 0x5e437c87170e92 0x1e8408b818b0312 0x152c186876b0f2e 0xf560a885b91506))) (q (q (w 0x16841db8289033d 0x1a8c325834b0b3e 0xa2636686210c36 0x178417182df0a1a) (w 0x21ac30085dd10fa 0x1a5434b894511c2 0x1cb423484a70d26 0x1e842dc8a8307aa)) (q (w 0x15140a8876b0f2e 0x77c132434b8a96 0x62c0bc85eb12d2 0xab40c78716876f) (w 0xe541cc86cd0df2 0x178c2c385c30b82 0x21c43d2850310fa 0x1a6434b862510d6)))) (q (q (q (w 0xedc3968469094e 0x15143d3834b0f56 0xc7412081510516 0x1dac3cb87a10636) (w 0x1be21dbc4030f52 0x137e51d83d5946e 0x1eac1b585b90e5a 0x27da1b5c22505ba)) (q (w 0xb7426f44ed85d6 0xd3c36644df844a 0x127c0b48a97086e 0x77c12f89690df2) (w 0x170c2e0893d03aa 0x1dac3cb87a109be 0x1eb41b582250482 0x285a1b5c79f0806))) (q (q (w 0x22cc21bc4a702ae 0x1e9c2a286030dd6 0x13b4396846906d6 0xdae16e84030f3e) (w 0x16bc0dc84c709e1 0x128426fc9f112d2 0x1e9c43887a50a06 0x1a9447086030a8a)) (q (w 0x1eac25386930d2a 0x1cb42db85b908d2 0xc840a88a911546 0xcc41db82dd06d6) (w 0x1eb4201879f0f52 0x24f412d86f88663 0x1b7438b888f06d7 0x32c09b43b783ce))))) (q (q (q (q (w 0x223c252871708b2 0x96c11386f90732 0xc7c0f38403127a 0x178c281807e8197) (w 0x100c065869710d6 0x227c33f407f853a 0x100c03f80cb8f4e 0x1fe18f8241053a)) (q (w 0x1d2438b80c70299 0x22cc253815702ce 0x100c2f186d9018f 0xdfc06544ed853a) (w 0x13b428187a50197 0x90403f872d08d2 0x1fe14e8403063e 0x24f418282af0f21))) (q (q (w 0x141617582f50f26 0x13b22cec5b90c45 0x31c37544ed88d2 0xdfc3d385450c06) (w 0x11a427685030f4a 0x1fc16e85050e5a 0x7cc296407f8806 0x18fc16a87a70652)) (q (w 0x29ec30d89f106fe 0x16e42e182150f56 0x178c2f0893d0a1a 0x1e94356886b055e) (w 0xeac34986970f22 0x24541cc89c10612 0x62c0bc86f90e92 0xa74201876b0f42)))) (q (q (q (w 0x33438b831502a2 0xd940dd40c780fe 0xca44ed81bb8a5a 0x188431f86470cd2) (w 0x1e9c17282df0c36 0x1e94366837f0c06 0x142c2dc85c30b82 0x178c2f085030a1a)) (q (w 0x1a5c35688e110d6 0x11a425386930d2a 0x1fc0a880c70e5a 0x100c3b587970f42) (w 0xedc50b407f853a 0x178436c88b3018f 0xa7420187ab0b72 0xd9618f87a900fe))) (q (q (w 0x1e6c4f8895f0031 0x16141c8849d0942 0x16dc2e185c10d9a 0x1784281850d0a16) (w 0x233c312886b0bc6 0x1e8434986990d2e 0x31c00cc76b0f2e 0x1fc14e840306ca)) (q (w 0x31e18f82410f52 0x64435893b0f55 0x1cb423484370d2e 0x100c18f8241018e) (w 0x31e3d4807f053a 0xd96301857d0bc5 0x1eac470886b0032 0x10dc2ce86950d2e)))))) (q (q (q (q (q (w 0xb74282872d08d2 0x11943014391853a 0x1b3432b866905ce 0x170410a863d0c42) (w 0x24f4286850b0b86 0x21ac15785e30bc2 0x1a5434b879111c2 0x1d244e083070612)) (q (w 0x45c0c581790df2 0xc343b587970f42 0x652276c151053a 0x1924124804f0942) (w 0x6430182190c72 0x170c2e087ab0d9a 0x1784286850b0b72 0x1a5c470886b0bc6))) (q (q (w 0x1cb423484370d2a 0xe4406380cd09da 0x1eb4198829d00fe 0x1e5c3d081e30106) (w 0xc343d787a90ed6 0x1b3203fc4030f3e 0xa22041c5c30b82 0xb8c16f850d0a16)) (q (w 0x17842ee887d05ca 0x16e430089d50bfa 0x1a544708693128a 0x1c5a063c69710d6) (w 0x1b3415682a1079a 0x161c2c185e3072a 0x78e3b587970f42 0x1b3431f8277144d)))) (q (q (q (w 0x119428585451036 0x177443e85ff08c2 0x25142dc86010bc2 0x21ac34a88e10d26) (w 0x76c0f142778d2e 0x17f20f1c50d0bc6 0x178a144c5b90696 0x1e9a150c50d055a)) (q (w 0x10c1bb85650376 0x25a43d541bb8492 0x77c2fa87ad0b72 0xc84112893d03d6) (w 0x161a198c5b7063a 0x78a1bbc3950a16 0x17041bb80830942 0xcc42f887ad0b86))) (q (q (w 0x21ac30086030b6e 0x1a5434b862511c2 0x1dac3cb87a10d32 0xc7416e83210482) (w 0x12941cc83d483c7 0xc74190822503c6 0x3d624d80f483c7 0x1e7439682eb122a)) (q (w 0x1eb2198c45b08d2 0x18042ed85b70be2 0x1a5431288e10b0e 0x1be41cc84a90d32) (w 0x24f4396825f02ae 0x9043a4891505d6 0x78c16e8321044a 0x24f21bbc31d0662))))) (q (q (q (q (w 0xc741908225134e 0x127c45787168723 0xe443d68933082a 0xc7419881e306ee) (w 0xe641b541e38f52 0x14040f5858706d7 0x129c34c86250be6 0x10621bbc24102a2)) (q (w 0xb5c14b801f0412 0x27c44b487a705aa 0xa2414587ab0a8a 0xc243c883770f5a) (w 0x1a544708749122a 0xdde18d8151094e 0x1be41cc89a30b0d 0x1a6431283770306))) (q (q (w 0xc6c1208151094e 0x140c53a87aa8723 0x1e9c1c887ad0512 0xe6454b85870a8a) (w 0x9041bb81830df2 0x1a6431287a90636 0x544253869511c2 0x1ebc3cf807f03c6)) (q (w 0x70c26f87a486ef 0x75404189690a16 0x24541848a930f22 0x1dac3cb87a10e92) (w 0x3a422243918b6e 0x260c24d879d072b 0x178c1d882a30616 0x186c1a7850b0daa)))) (q (q (q (w 0x5fc38b82a10106 0x170c3d583910272 0x1e9c2f887ad0512 0x1cb42db85450a96) (w 0xc5c5488aa30c06 0x2384435837705ba 0x1a5434b86850d4a 0x1e5c3d084a70d26)) (q (w 0x54418687a90ed6 0x1ebc3cf807f03c6 0xdde203879a8513 0x63c30a8717093a) (w 0xe643d386f90ae2 0x18942c185870a8a 0xdac25443918d32 0x17cc28081eb0722))) (q (q (w 0x18021c8c24102a2 0x14342ed86cd05c6 0x189447085870b0a 0xe6425486990d2a) (w 0x277c0c7872d0df2 0x102c20884150e2e 0xc6c12083910f5a 0x5443b587970f42)) (q (w 0xf3621486008723 0x99c1c182e10b41 0x7944b482950f56 0x12742f985b70f4a) (w 0x1e6c3c889cb0a2e 0x245420383091526 0x63c0c187170e92 0x12a41c783990df2))))))) (q (q (q (q (q (q (w 0x1b8437589451166 0xc5c16e8151079a 0x20c30142e18722 0x75434a88e10c02) (w 0x24541cc8a930952 0x1c5c0c7817f0df2 0xb843d68411082a 0xa241c882dd062e)) (q (w 0x1ea43b587970f42 0x1e7c03f81e302a2 0xd2c14542898f5e 0x7ac2f987ad082a) (w 0x27c410f87ab04ca 0xc6c07e82d705b2 0x5e45488717122a 0x1e74396818b0312))) (q (q (w 0x78c144845b08d2 0x1fc3cf87af0f52 0x17b42d3853e83c7 0x140416a80ff04e6) (w 0x18943d385870e8e 0x223c54b86990a8a 0x1be40b787490732 0x96c10f87170612)) (q (w 0x19e415f87910452 0xa2612086bd0566 0x1e943d580190195 0x178c2f085030b72) (w 0x129200cc69710d6 0xa243d6801906d6 0xa7418f824103ce 0x1af417486788197)))) (q (q (q (w 0x238443583648513 0xa2e34a86970032 0xaec49e822b00ad 0x59c1c786f90e2e) (w 0xa2c25384a502d2 0x141439682890f5a 0xa7406582dd0626 0x21d4113813280af)) (q (w 0x3d43a440cb8cf2 0x32c3d68019076e 0x1e74396831f0482 0x116422d84690662) (w 0x15e14e87a900ae 0x36c43a8a0d0f39 0x3d62a287a70e8e 0x127c34989a10d0a))) (q (q (w 0xe640b7879b0952 0xc2437c84070e92 0xafc3c8825b0e2e 0x8ae35e82b30cf2) (w 0xc243a4849f115d 0x105438b82b10f22 0x1cb2170c7ad1266 0x116c234879d0196)) (q (w 0xa2418f822b08b2 0x15e3d4805705c2 0x278419c83b1053d 0x9cc3ce837f0092) (w 0x50408180ff045e 0x7fc16a80db10ea 0x150c2a287a70e8e 0x1af418a831902a2))))) (q (q (q (q (w 0x1d240bc81830cf2 0x268415987910612 0x60c37c83990952 0xacc3c883090e92) (w 0x3d44d0404982a2 0x124203879b093e 0xe6425486930d0a 0xc243a481830df2)) (q (w 0x19e415f87910e2e 0x1260a886bd0566 0x192432383290375 0x186c3d286a30cd2) (w 0x15fc2e086210c72 0x7742be85030a16 0xb8c2f185e10f56 0x21ac10c82df018e))) (q (q (w 0x1a5c00c872d0d5a 0xa2c27686930d32 0x1dac3cb87a1094e 0xa7418687af0f52) (w 0xac44e6401982a2 0x643d640cb82fe 0x78c02b87a90092 0x663d7879f00fe)) (q (w 0x13b43a484b10f59 0x64234872d02f2 0x1fc0f180570f52 0x299a00cc7af0f3e) (w 0x1243c884690612 0x6420a87ad0566 0x78c02b80cb0e2e 0x1fc3cf87af0f52)))) (q (q (q (w 0x7c03481a28033 0x90411d87908093 0x1fe10182d880af 0xb6a07ac5b10f91) (w 0x10543e541bb840a 0x142c28686cc83c7 0x16dc2dc80f48457 0x4400688d681eb)) (q (w 0x96411c42898f82 0xa7e22e89e08517 0x16b2144c0070511 0x1e42170c3e107ae) (w 0x13542a043299406 0xd2e1ef898e8663 0xa221b2c5b90f91 0xaec19042898f82))) (q (q (w 0x96c409436b84be 0xede13882d68723 0xa221e6c86b10f9 0x1ac16a43d585d2) (w 0x15dc1c6440b85b2 0x106615d82888823 0xae06781ed0055 0x19ca067c1690e51)) (q (w 0x150c2c241ed8c76 0xfe402483fe8853 0x1186111823a886f 0x11960d8824f124d) (w 0x129643e89590b3d 0x69a258ca7f07fd 0x1b420044df80ce 0x14161e185b489db)))))) (q (q (q (q (q (w 0x8fa285c56d0475 0xffa286c1a50346 0x52228bc87907ae 0x9d414b45658146) (w 0x16dc46885828afb 0x15fe2f985f10a02 0x9a22d3c92b1095 0x298a134c323066a)) (q (w 0xd741ff432384ba 0x272c18a82c0866b 0x18242ea42c18be2 0x176e4a085a48b7b) (w 0xb5c29886910c19 0x17542f745eb85b2 0x18f61e484568beb 0x201231fc5c90b59))) (q (q (w 0x114a323c0a70142 0x19262c883c907b2 0x2c6001800b0161 0xa6414a80a709bd) (w 0x195e4a585fe8ca3 0x2752339c3d90791 0xf942f846198c32 0x254a1cdc8c50736)) (q (w 0x47a33fc03f0082 0x1bfa071c0e300e6 0x1a763f9874f02c2 0x14fa351c5710a81) (w 0x154429c46ab83fe 0x7fc2a046cb8ace 0x117450e84468dab 0x1b4e09c86d28dbb)))) (q (q (q (w 0x212400680070cc1 0x94412580069027 0x94412586de9037 0x3400387d290e3) (w 0x22e43a548af8fba 0xac445f87909173 0x8dc2bb81d29277 0x250644681d38476)) (q (w 0x24ec15882bb0442 0x8e24a5c31f05d2 0x3400381a50346 0x80c0e94953836e) (w 0x184c167823a931f 0x25c18f888d028e 0x2686003875d02fe 0x263c0db81a503a5))) (q (q (w 0x74e14483091342 0x51e04880ff028d 0x74c008875d02fe 0x27820e9c2890612) (w 0x15e411d498f880a 0x27824d1c1f71343 0x268c0e949a78772 0x24f20e9c2bb0562)) (q (w 0x32c18f89a385d2 0x24ec065c2bb03a6 0xc2418387b083a7 0x8ec309894a9277) (w 0x5fc18f84190442 0x32c0e9893b1172 0x184c4a0494b8562 0x88449d88b90476))))) (q (q (q (q (w 0x24ec45c817f063e 0x272600888ae9283 0x252c18287dd1282 0xaec15880cb03a6) (w 0x106412587908197 0x21820e9c2b1060a 0x9cc27084e70686 0x127c24d82d70dbe)) (q (w 0x51c0a58419836e 0x6940d382d49283 0x128444641a78206 0x6dc0a38941034e) (w 0x4432c41478496 0x51c3ae881b001a 0xac412582890612 0x1dd418983190576))) (q (q (w 0x22920a3c0cb03a6 0x26fc49941a7812e 0x1a5c43585e10806 0x183425485b70d22) (w 0x644da839902d2 0x1cb416a81a70f3e 0x40c079879d1242 0x1eb44e682d9020e)) (q (w 0x1be420589190f52 0x24f410f822904b6 0xc4c0e98775028e 0xac414e80cb0632) (w 0xb62065c2bb057e 0x24ec45c41478206 0x74e0088952834f 0x23ba15fc75d129a)))) (q (q (q (w 0x74a3bac8910606 0xf641e5489192de 0x71411f43d98896 0x1c006865891df) (w 0x24663ae80110eba 0x250630683e50ba5 0x894476494b8c22 0x1d3415f89190e9a)) (q (w 0x254e4ad85de91db 0x9b43b2812b12ae 0x177a4adc76704ce 0x16bc3b249b58cae) (w 0xb744da85b712ae 0x1da42a2895b05aa 0x27a63b385030ec2 0x247446a857911d9))) (q (q (w 0x23b60658775056a 0x1c506c0110ef1 0x285e3fb81f70406 0x8a42d08539133d) (w 0x2514088823b09aa 0x13a428185df0d9e 0x1fdc20586df04ce 0xb5413687ff0fda)) (q (w 0x15dc11f499f942e 0xa744cfc99f0ff2 0xb5414682b91002 0x1f3c48e82b5142e) (w 0x23b4181877511aa 0x1b2411b4a1d8196 0xa3436f8a1d0b6e 0x1fb43fb82d50816)))))))) (q (q (q (q (q (q (q (w 0x24743ba82b5142e 0x235447683030f9e 0x345064a1d8196 0x2282506c7f7000e) (w 0x289e3fe88a18ada 0x1f3c50b82f1143a 0xc0c506891d11aa 0x32c3ba82b511da)) (q (w 0x22844cf87fc943b 0x9b414687ff0b72 0xae4400829d05aa 0x247446a87cf142e) (w 0x200c3ba82b5141a 0x23b418180cb143a 0x8e414682d2933f 0x151428189b4946b))) (q (q (w 0x20042dc8a27146f 0x175a513c3030ff2 0x1ffc533c5af0f12 0xa7429384d9144e) (w 0x2412293c3031006 0x149c3fd8a278ae6 0x149e18181c7051a 0x16dc2dc89e70ffd)) (q (w 0x1fec3fc87fd146e 0x15cc2bb856d0cee 0x89411685270472 0x2874401899f05ba) (w 0x1f3c4008a17141a 0xad447683030fda 0x235448e87750572 0x8e215ac0cb053a)))) (q (q (q (w 0x15b411e45278ada 0x267e07f814e91db 0x12543f784050fe5 0x3340a64a1d893e) (w 0x2842066c49f137e 0x29ae06582b51406 0x1fba53ac8770bc1 0x40c3bc4a7b880a)) (q (w 0x71c3ca4a7f81fe 0xc1453f87ce9507 0x2a0c50887b30392 0x2a0e04c814e8393) (w 0xe2254ac4a11315 0x241c15a4a9b8942 0x2a7e114853c953b 0x2a8e0f381e10471))) (q (q (w 0xbc42aa894114a1 0x250622e8a5c8aab 0x13c2528c9d90569 0x21ac4bd4aa58d4a) (w 0x263e1dc898e92f7 0x174a553c27305a9 0x15b42b0497792ee 0x183c306820f06fa)) (q (w 0x15b410748a39146 0xf9430882230ac2 0x294219fc8a3067e 0x28da065c0cb0222) (w 0x15b42324a518b72 0x7dc4b782d888cb 0x1174229879c9553 0x79c0064aab88b2))))) (q (q (q (q (w 0x80c309823b1552 0x1ec43e088d70296 0x25c04880c310e6 0xbfc15a8a9d0132) (w 0x8da048c0cb0602 0x1742061c1e703c2 0x11743a1487392ee 0x15e411f474388b6)) (q (w 0x12540c0814c92ef 0x117452e8586953b 0x1f5c281839902e6 0x1f8c3ef86fd0e62) (w 0x3fc07781010fce 0x25043eb410185fe 0x3c408285870e62 0x1f4c281839902e6))) (q (q (w 0x1f9c3f187df0dfa 0xad2080c10105fe 0x154449347d39406 0x2640664941836a) (w 0x9b44bd85b0819b 0xee425387ab0d2e 0xec4066879b1266 0x117415c87ad053a)) (q (w 0x1e7c0b589ef0f3a 0x1cb45358099153a 0x24415a889501e6 0x127c1ff40cd8196) (w 0x3344f084031266 0x2a743cf845d02d6 0x22543ce80f30e5a 0x36c06587d313de)))) (q (q (q (w 0x29ac04c82b90122 0x15e411e4091856a 0x127c27688fa8197 0x59c38b40cd8156) (w 0x59c39844ed8e5a 0x7244d647d38e36 0x16ba0e4c0ab112a 0x24240e4497b8cee)) (q (w 0x10f20e4c28d093e 0xe1444d83ff07ae 0x2976048849f0156 0x2972535c415053d) (w 0x2ac0e488a50566 0x72624f80ab0802 0x1c5a44ac8950f29 0x1eb43ce872d14d6))) (q (q (w 0x17042e1850694bb 0x17842f187e906c6 0x1a144358559088e 0x12b434986970fc6) (w 0x117410a822f094e 0x1f9c45787e1082a 0x1cc43eb87df0dfa 0x1f443ed87730e36)) (q (w 0x291a283c091053a 0x15641c487af071e 0x150c25687a90ad6 0x1e94117845d082a) (w 0x1e7439687170df2 0x260c283893d0f5a 0xc54452879f1316 0xacc15783190306)))))) (q (q (q (q (q (w 0x36c048829d112a 0x41401b80f10076 0x2c24f814d02a2 0x7244bb80ab019a) (w 0x148a066c0cd0076 0xea42cb40f1866a 0x1054074829e820b 0x1e7439687170f3e)) (q (w 0xe641d541c98f5a 0x127c0668898845f 0xcd42b48524819b 0x16ac27d84ff03de) (w 0x292c0e58a0f0536 0xcd600280ab093e 0x842283c0910589 0x225411b823d0ae6))) (q (q (w 0x6c415781e703c2 0xf0c20042118006 0xc24f814f0226 0xf0c0e445ab800a) (w 0x5e42d541c98762 0x2ac10885071492 0x8ba2d5c0cd000a 0x1e7c3d4822f82de)) (q (w 0x1eb438b86f90f4a 0x2ac2d584cc915f 0x10f44b288ae8b57 0x53445283d70306) (w 0x16ac0e28991086e 0x24414e83350a0e 0xc055849f1206 0xaa066c0cd0422)))) (q (q (q (w 0x861ff8021084a 0xacc015ca031129 0xc143d940cd819a 0x1cc2108c8930f9e) (w 0x1a7a19ac7d908ba 0xc1419445ab8e3e 0x22fa38fc0cd0653 0x1c7c06687b11406)) (q (w 0x1c7e0f0823c819b 0x159624f80ff0ac9 0x2552449c4b11321 0x25142ed48a581fe) (w 0x1a4c4b184a88bb7 0x1a2edc4c90bb6 0x2ac0a648bf857a 0x127c4cf4955893e))) (q (q (w 0x1e7c10589e092c7 0x54420184210f3a 0x26440a683b107fe 0x40c08380ff11f6) (w 0xb6c16a82c501b6 0x33424f81e1051a 0x280c50880ab0122 0x41c2588400858b)) (q (w 0x295c4d7849f1132 0x284405582c5019a 0x41c16c42c59406 0x23e24f808e8963) (w 0x280c50880ab12c5 0x15bc27e4963819a 0x2ac24f814e92cb 0x283e5018a111323))))) (q (q (q (q (w 0x80449e81ff09b1 0xffc1eb83cb0a0e 0x23ec14d81cb03c2 0x283c081810705a2) (w 0x2ac162808f12c6 0x280c066849f1422 0x18542ba81ce8403 0x127c07f81af0042)) (q (w 0xcac1fa81830566 0x33450182010cf2 0xfd40a780cd0206 0x28c1ff4021893e) (w 0x28c40d241cf893e 0x127c16c81fd039e 0x4fc1ff41cf8656 0x33424f8021039e))) (q (q (w 0x80418a8a030cf2 0x73e13982d68043 0x17a413981a90b59 0x10041fc80a30152) (w 0x127c16c82d703fa 0xacc33c83150042 0x28e0668a030402 0x84051813f10f1)) (q (w 0x248405484cc8043 0xc7c10f82d90206 0x280c33c82e90aca 0x860108201019a) (w 0x2ac47d81031131 0x1b9400c40a3893e 0x8045018187093e 0x8c2c685c6858b)))) (q (q (q (w 0x194c199828300e6 0x21ac03b80bb017a 0x129c34f86970c62 0x1cb43d68aab082a) (w 0x1dac38b87910df2 0x53c04087a10f2e 0xb142fb81cf0b36 0x248401681030f3e)) (q (w 0x127c048829d0146 0x5440108a03019a 0x61c18a818302f2 0x33424f88a50402) (w 0x72c29a84d88047 0x26bc30a82d514ce 0x11a441940a384da 0x1c2a141c7430e72))) (q (q (w 0x266a199c70f0b72 0x275a283c3b10806 0xb5424580070446 0x10f41368339067a) (w 0xffc00283d70796 0x2a424f82af0802 0xb642f5820e87af 0x10f61d88a5d01b6)) (q (w 0xfe41be83df0915 0x16dc21e860d0c1e 0x1eb420a845d14ea 0x1e7c3ce87170e5a) (w 0xa7430a83d7127e 0x84501849f0122 0x61c18a817902a2 0xb1401180030402))))))) (q (q (q (q (q (w 0x1a4445143d7819a 0xb5c30a84010bd6 0xb141eb81070962 0xc5401180030152) (w 0x8410080cd093e 0x2484054814c8043 0x1594501849f11ce 0x1362010c0cd0042)) (q (w 0x1672011c5670ad2 0x1ebc3d687ab08be 0x26c424642018e5a 0xee448842c58982) (w 0x100c48843d788be 0x3cc39682c508be 0x29643d7843f01b6 0x2444203879f087b))) (q (q (w 0x1cb43d7845f01b6 0x10bc162456581e6 0x203400c8a590d66 0xc7c0f382c3127a) (w 0xb1621f8a110122 0xb0c49e85c90d91 0x244162831f03ce 0x87c49e42c59422)) (q (w 0x9cc16a831f03ce 0x52c03280f3058a 0x253c3ce42c59422 0x172430642c5858a) (w 0x19c10f8418887f 0xc7c16b82d903ce 0x51650882c5028a 0x10fc162c56b0031)))) (q (q (q (w 0x284433c82230c2a 0x2884457441985b2 0x83c1bf8091053a 0x19c0e78419127e) (w 0x24405882d705b2 0x73e33e8a888163 0x61c0a1813f0161 0x8450881450306)) (q (w 0x2a9a0a2c14f0163 0xb6220cc8bf043e 0xb122c6c31f043e 0x1284058838d05da) (w 0x273450884a3099a 0x2544058814c858b 0x4ec35983391376 0x12543c88a591422))) (q (q (w 0x10643d640b1939a 0x24441768409063e 0x2c43d583b9087a 0x24438b808d0f46) (w 0x248406d80210f36 0x4ec3ce80ff0206 0x1e7c24a8a110f22 0x11e2162c9cd058a)) (q (w 0x125426080b10cf2 0x1e7c17688c10c1e 0x116422f845d0f5e 0x3cc3ce872d058a) (w 0x1e444e68a110276 0x2c40a589cc8163 0x2842058c9cd0942 0x12840a542c59346))))) (q (q (q (w 0x5344e64419939a 0x1acc1dc87aa887b 0x284400c87170aca 0x273420c81070f3a) (w 0xce424689ba8acb 0x284400c856514b2 0x273420c810701e6 0x20405480970f36)) (q (w 0xc8413089f3087a 0x40c07f89210162 0x106450882ed139a 0x2844058831d058a) (w 0x1582058ca03012f 0x1dc419042c586fa 0x6fc11e4419863a 0x1c6415a8418887b))) (q (w 0x171e21e89188acb 0xad615a83210ee9 0x9442f4c24b1231 0x25c38982b50bd7) (w 0xc242b242b58eea 0xad60588775056a 0x159646b83090cb1 0x19e648c83090511)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,125355869667463),(6,125355869667467),(8,125355869667475),(10,657604719695413264),(12,1135039062526664878),(16,14429921439),(17,16175194339),(21,12886425759),(23,16617053857906804222867419894030376966),(30,765698258651717771),(34,8966176068551893532811),(36,950366185211486346),(43,1071956778281254961),(44,1094505017351143598),(46,65289816507427531120648328),(47,14832328853),(59,3122240455364105195389349438561857214248787978),(63,846779546028163211),(65,20771641895413477735266988153133924386),(71,118211594346655),(72,1515673),(75,102816552435872),(77,68916963040788673090281625),(81,5111781311830141238188053259010183),(88,102816552321183),(97,101716571013289),(99,480499473734255572127530993747382554083357),(101,11812593830),(102,118209983750303),(103,5829873742162616893457),(104,8301904128513366237320),(108,12987070831176628568093),(113,703177750965524787600633831443),(115,170157800514327138535910292746713447022621),(117,37783212016548400826384464),(120,74961998034795331998515350),(122,63475320946320323218677814),(128,337599989490859273826873552690632532172848),(130,596759038582136557562832109744),(132,8191345281055680061587),(135,981886983952629915),(136,16040591424),(148,127558852468911),(149,8929278060856559296542),(151,66801121396443998319747208),(157,120408201453623),(162,549702203856146279192094564506),(163,846779545692659851),(175,1008885485730537503),(194,123708749971630),(205,1324087979945549830),(207,11289668611578937106450),(208,282282369181081190045405478946),(209,873790146729820294),(210,873792345753075846),(211,12483739806),(212,124804368777350),(213,14905419600110310195234),(214,873791246241448070),(215,873793445264703622),(219,13087637672),(221,1058448728716075162),(228,41210997049528204563895398736402538528),(230,574474002033427431583712223406),(231,284755528881373903497283764246),(232,1035923583082487942),(233,8781677096569555746984),(241,9150404769024406110233),(246,12212194965348715659298),(250,138554908754137),(252,1071953480082890891),(256,5111781311526138751685348838309944),(259,129204361674891),(261,6973711528656550731867),(262,1053944579064430763),(263,1053937981860438154),(264,12886425782),(265,8633945522390900760714),(277,20771641885508748347590385332159676450),(279,36574175471427282584936465),(305,1089994819580379341),(308,30226318708690562383929350),(311,1094475876803010707),(313,133053122240658),(314,133053390676114),(315,3936251688831021646868734085245998621891297314),(321,1135026963334570077),(322,126034796609696959604080660),(324,100067102228534),(325,8892402606353935581350),(335,29319808829438021958082586),(336,13872496541112807530521),(346,102816552321048),(351,71937986142083756227543070),(352,75264635255000071962632344),(354,1080994218402095276),(368,133605831155925),(389,1751935443311968286),(401,1085473625619234989),(402,14020088512500852293692),(403,2028466291749516060052333485178886),(404,12215115835),(407,11252964273515818975266),(408,1090001967479832746),(409,9298248963432396005392),(410,8264979100320718872634),(415,76473376688251951876759690),(421,68917073748282960992862402),(422,125903880405126),(434,8929043855535202279478),(436,1486246156249423882),(437,869287647553724561),(443,963865984279191577),(447,15772475614),(449,15772401872),(451,1827024),(456,869289846577012881),(458,12765561280206010277917),(461,75264044999739703901569208),(462,106115221553213),(468,8892357587952331268290),(469,299615645461932312132019552281),(473,626472622208433566263493066946),(475,1094478076094660755),(479,8855486620552901755047),(480,3514715),(483,981902380739747986),(484,1089988771796639890),(485,1089990970819895442),(486,15532703509397612847192),(490,7121294495598012334134),(491,309519769796362775326603034646),(492,1089992620019769490),(503,12618090910408166268998),(517,103366643761299),(520,15503966383),(524,869295895367385142),(525,9187505488733838868674),(526,8191178615430451511443),(527,8412728726839155589314),(531,8781690611216795689130),(532,1657454962584191024),(533,15973753051),(534,9187505488733100589209),(539,8191327264457073418378),(542,1071953480082858119),(543,1139547611231781052),(551,1067475172176052429),(560,1071987015254663341),(562,74962293209726508034547885),(567,12765709898993713258522),(568,1053958323832209555),(570,9335079443522806939842),(571,8412710713539151020189),(572,136355885498585),(573,5111766455643565956414766875107542),(575,1892577),(576,36574286084332234618626073),(577,9335079445721964413122),(579,9335079443521531822237),(594,299616552599090951114170499154),(598,2454451367624149555046293497446417),(600,986391685037899935),(613,102816149790859),(614,10738720918),(615,100616656593031),(617,114856144001453560861261884),(618,16242229475),(619,133056612294850),(620,15705358563),(621,13282196222757367775272),(623,873796744135131270),(630,783712107270774817),(633,13208413754460270542886),(635,15571149026),(642,1094498968963571890),(643,65592010785092072462811186),(644,76473745654672920130625710),(645,132502963740842),(646,8781523973630522900614),(647,52896629638821512430960670),(649,8892402627248079052966),(651,122060220833942),(655,9298280542513307263160),(656,1080992019110232232),(657,1117020816129196200),(658,1117024664621220008),(659,1085464278964977830),(667,136904768422005),(681,29319845722928921377816598),(682,9335169527061300076717),(683,783705507583762513),(686,1135039063399416012),(687,1135039063399415980),(688,1080994218401956012),(689,1135037413930401964),(690,819742003399049350),(702,8929061902373465800850),(703,616559428347343398083389521968),(708,132504104607918),(710,7121289991997780918426),(712,999919527893885067),(718,37783396492987540009615416),(723,15369437304),(725,3936217655110472940055403155513522409217073162),(729,73753441132041179422449815),(734,1103514964445528253),(738,73148793799839022436278411),(739,71937580309208885051318302),(744,138555110105330),(745,136355885498580),(746,138554908754132),(747,138555110105300),(749,36890519112054907854181691495660535840),(756,7121240445804474515486),(757,869292046606909470),(762,9298280542513307222200),(773,12765709898993713274909),(779,14351864145614343323654),(780,2535600817009057893946719201853496),(781,14315123789751604543522),(782,14942159955973048975366),(783,262473514573386303199385239562),(784,15089887040847405711394),(785,37783396497491139636985912),(786,3481969),(787,1715986363503575072),(788,3547451),(789,1035943925054292115),(790,3318037),(791,3514649),(792,3547417),(794,3547421),(795,3547423),(796,14499591230488700059682),(797,14647165183078376472610),(798,73148203427459772477292690),(799,1139547611231699154),(800,3039575),(801,1071959527396786315),(803,7896030709700805869654),(804,599230082477750442390086369419),(805,3186995),(806,11326598117525976858630),(807,14942313105852063088706),(808,7158165463547197513866),(809,13872496542762679066649),(811,1697925786780926012),(812,711649014735487006),(813,1035908187906162790),(814,1013431976714305617),(815,3547457),(816,1089951383434608754),(817,6899906540717149864070),(818,1080944184179867760),(819,702641815480746012),(820,15052993570294320398402),(821,1116972981198831736),(822,106114751774865),(823,9187564044322335940742),(824,16443465941),(825,1089992620221554834),(826,1053922586415644778),(827,131406874820783),(828,100067102228638),(831,16616688715103144019930474951534026758),(832,1666466560019677234),(834,3383643),(835,3416411),(838,869297544366366874),(840,136355885244595),(845,869298094457725081),(846,8265006123021417054241),(848,1135002771730112627),(849,15772434602),(850,3383655),(851,3121511),(852,3481959),(853,1062978719843836077),(854,3383659),(856,3481963),(857,133605763907758),(861,118209983660183),(862,136901681422510),(864,13872496542762007986201),(865,3449203),(868,1139544858761240749),(869,1085496717980573866),(870,20771479616325677961960456857401491490),(873,98417968562207),(874,1071985919098577069),(878,29319808793404826892607514),(879,8412589094357100200082),(881,76171477315282266889027794),(882,1974494),(887,1013428677173059743),(891,16617155289764583561958767352223170594),(896,1053937981860438171),(906,684627416971264024),(911,1071958427952341161),(917,73450877460088965743984778),(922,8633918497494601515146),(931,1058452027854921882),(950,123706736386193),(954,12886392990),(956,864771402066083904),(957,72542670448848202592682128),(958,117659288272982),(959,981864992377716826),(960,1008886590141939808),(961,4868335436231502411322187054260368),(962,1666430276203339874),(963,133605831188693),(964,133605831123122),(965,16175128798),(966,1715922041670615066),(967,138550009200764),(1001,6862891440531216744481),(1026,963850593868234838),(1027,824254399991963786),(1028,9298028310144627245212),(1030,1085473625619144864),(1031,999887088878067851),(1033,1089965679099134066),(1034,20106865608529699711243525526577840162),(1035,1134987379708313724),(1037,1026926829792256135),(1072,9003105606939157643476),(1073,864786795631353905),(1074,15973728337),(1075,12618009843415447429145),(1076,9150621011627119288416),(1077,3449209),(1078,3088753),(1079,9150593986187708997784),(1080,68915929924027608517173394),(1081,1117027414004564156),(1082,1121516716155060379),(1083,1697910392007360544),(1084,14430126230),(1085,36574286124865180886564896),(1086,13872496542763753201752),(1087,869297544769151147),(1088,5829819707767476854814),(1089,36574286156395326617550880),(1090,1071985916481233062),(1091,828762948495417479),(1092,123706736386201),(1093,1139516821147566234),(1094,999887088878035079),(1095,12987016787981636935697),(1096,8781677103716448460968),(1097,599230082440861446846909923463),(1098,12886425774),(1099,8965991420966902775942),(1100,999917327058460826),(1101,999917328803635350),(1102,36574175493949131160223792),(1103,309521583996834513706558095408),(1104,132502896615594),(1107,123709823869082),(1108,8781695141208057634991),(1109,37782916796574629366071325),(1110,1715924790516776992),(1111,614090803521236669991086063672),(1112,3121523),(1113,3514721),(1114,1121520015226888345),(1115,1085473625417785504),(1116,102266796490782),(1117,29319845736440269612777498),(1118,2028448957264014187371642338213922),(1119,9187505475537685807239),(1121,1896063827473743894),(1122,1026944424327389378),(1123,122060556427459),(1124,16980418780),(1125,1139534415682822354),(1126,29319845722928921511723030),(1127,3383639),(1128,1661896989761962044),(1129,125356003917992),(1130,12886196283),(1131,819735405792378934),(1132,869298093920985248),(1133,1139516820342284448),(1134,9150593984536427307062),(1135,2892119),(1136,3416445),(1137,1121515066820493479),(1138,963876435814391894),(1140,138551418560636),(1141,16980418748),(1142,132502963740838),(1143,1071957328373563527),(1144,8191196629828960985235),(1145,1139547611231617208),(1146,15973753047),(1147,869297544769192109),(1148,103366643826827),(1149,67103315912804819283296390),(1150,842260551895662682),(1151,8781708627814328426662),(1152,999901932284985483),(1153,122060220686486),(1154,1071986469458370735),(1155,10671571094),(1156,1818799),(1157,1085473625686343855),(1158,1094504467595583658),(1159,1949921),(1160,27808651554922487624187926),(1161,1071983717189542058),(1162,12483674270),(1163,14899871919),(1164,94569275572254),(1165,1135002774078496829),(1166,12886327454),(1167,1004405532986228875),(1168,95667310641286),(1169,16309330130),(1170,1071959527463968907),(1171,614091106047893552814687125672),(1172,1071962826468614313),(1173,16711983288),(1174,842274297670189203),(1175,842274297670213779),(1176,1085498366644265136),(1177,1117010367009792089),(1178,9298167939323382202461),(1179,130857655836845),(1180,1974497),(1181,12483739679),(1182,11678351528),(1184,614091106047889049211570069672),(1185,554663333188281714081323483280),(1186,3383667),(1187,3039601),(1188,76171219038350535755694252),(1189,1139547061408858300),(1190,1071959527463968941),(1191,999919526350160031),(1193,36574286205938771480215602),(1194,118209782218911),(1195,9298275992726473170974),(1196,3088755),(1197,343045836670722195707286127110155525357598),(1198,1860050425496748082),(1199,134156727500883),(1200,13651153631026661179442),(1202,129208187412646),(1203,14020088509751603503133),(1204,1094475876199088286),(1205,1071985916481241263),(1206,13577875617014919037032),(1207,130854568714413),(1208,11745444009),(1209,1103514963975757970),(1210,869298094457880745),(1211,11745444006),(1212,122060489121946),(1213,9003105614084372316335),(1214,101167352135815),(1215,1139544860908855483),(1216,14020088508102268911676),(1217,1925342),(1218,14899740736),(1219,133605361377434),(1220,13577366650333239574576),(1221,1892574),(1222,15503966289),(1223,299616249703458678613349761050),(1224,118209782210714),(1225,1071953480082743435),(1226,299616249518986732073845473305),(1227,1085498367919530160),(1228,9187505493132019597506),(1230,851277098341736614),(1231,999901932284985491),(1232,11812593834),(1233,869298644482113704),(1234,75264635363109006095352008),(1235,284755528881373903497283764250),(1236,1035929630799093894),(1237,69519986937908557633470598),(1238,8486326530506415587462),(1239,1094477526070509718),(1240,1013431976446238880),(1241,74961702850856956909060248),(1242,37783396497499936803749944),(1243,1094477526070542490),(1244,869297544030929050),(1245,1013431976714641568),(1246,139104060383445),(1247,972895731106177177),(1248,12987016787981636993041),(1249,9002853376764601409627),(1250,999899733328912537),(1251,828762948696793235),(1252,1026922981165957178),(1253,136905573990569),(1254,12215238814),(1255,1094498968359362743),(1256,1071983720075288751),(1257,693282995252667918627511648273),(1258,114852565094406983399596124),(1259,1139540462862344379),(1260,1949855),(1261,13356005721448725102666),(1262,29319698144468883111936022),(1263,869298094524833945),(1264,29319845736440270149648410),(1265,999886538719543441),(1266,3023201),(1267,1099011914909311159),(1268,2810231494007347251113360051500642484517011486),(1269,12987052816778924392473),(1270,716157013416132753),(1271,120408201453633),(1272,133602676687006),(1274,1121530462130938039),(1275,14966800558),(1276,1925345),(1277,116560246309013),(1278,13960077471),(1279,1139516820946157725),(1280,15503909072),(1281,1433759),(1282,1540347076943732758),(1283,1139516820946133145),(1284,968374536876777610),(1285,828762948696940713),(1286,105564660367424),(1288,12886393006),(1289,164715443065075300034506988143020549177378),(1290,123707541799073),(1291,7084391993653530525760),(1292,8486331036855090659496),(1293,12987016787981905403921),(1294,8228112635422210465856),(1295,8929224050653963935945),(1296,16175161566),(1297,1067476821644869837),(1298,999920078253408339),(1299,129758144192687),(1300,14899593322),(1301,869295345343209638),(1302,139100905914526),(1303,999917878961954969),(1305,118211460055142),(1306,4827679007647977050429494905880730),(1307,309521584107542001946609549368),(1308,13318999609771288756258),(1309,37783211944479808718872593),(1310,999920078253678731),(1311,1058449279075721355),(1312,8929224051753676882132),(1313,1094477526137757862),(1314,1121502422705299632),(1318,136905573728345),(1319,9298280542512233480376),(1320,309521584070648513799190446136),(1321,1089974476467519658),(1322,247605539200120032794440384522),(1323,842273746773524627),(1324,15101239470),(1325,8966176069101918019757),(1327,1094478076094898330),(1328,1139544862318100653),(1329,869297544769175725),(1330,73450729886136926427529384),(1331,1135043461848514738),(1332,1080992019110232241),(1334,1589832798117167152),(1335,34156139337732942207516704),(1336,1139516821281816744),(1337,8265136760399987286172),(1338,36574286124867380446691360),(1339,1121502422705299616),(1340,133604757094517),(1341,7896071221203106996288),(1342,1094477525197996179),(1343,7084391984856363483200),(1344,1949911),(1345,999899733261762713),(1346,1080994218402029740),(1347,34155991763778151360233489),(1348,12618090910408166268950),(1349,8523422706478341587138),(1350,125359426650286),(1351,101167352037427),(1352,869298643609591965),(1353,7121285486749087547560),(1354,1892511),(1355,34156139337730741036646417),(1356,106114751774736),(1357,15973613727),(1358,123705729687702),(1359,1071985915810128042),(1360,37783211944479808718897181),(1361,1071958427885191337),(1362,1860043827621675046)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1238583,get4 s1238583 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1238583 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x131233ec5731109 0x8142a0470b8806 0x1d0e2db895e8e73 0x1dc619c833b0919) (w 0x24d2419c5431209 0x1dc44dd42838506 0x1d6418487bc8ee3 0x1f1c1848762910b)) (q (w 0x2c418f87749147 0xf1430587ba914b 0x16c41e2c3090762 0x18043e485b7112e) (w 0x1a5434288e1064a 0x1420a84a70d26 0x54c16e800b0026 0xbb43e68469056a))) (q (q (w 0x229417583090e5e 0xc82460c0b10eea 0xd942f048e7857a 0x233c34386cf078a) (w 0xc241d883f10cf6 0x1eec247810886cb 0x1f22084c45908be 0x188c2ce80f504e2)) (q (w 0x21c20483650212 0x225c53341098612 0xd960058013000a 0x15cc3e48a510f89) (w 0x19dc45187c306ca 0x124430a856d0aee 0xc8414e81090f72 0x1cbc3e588c10f7a)))) (q (q (q (w 0xad404b83090f9a 0xbb417582dd0026 0x2294174867911ce 0x1d82084c0b10eea) (w 0x15cc451875f146e 0x1d7a1e2c56d0aee 0x25244518a3709f2 0x2a8c102876109ae)) (q (w 0x1da43b28957078a 0x7843a587670546 0x1c7c33c43c583de 0x2c4452877505d2) (w 0x19dc1b24897812e 0xad404b83c5112e 0x239c17682dd0026 0x1dd445282e90cf2))) (q (q (w 0x1dd419081090162 0x1b42d841098162 0x20cc3b04365876e 0x1834162860e876f) (w 0x20ce1288678858b 0x25c08488978496 0x1862084c0b10eea 0x1314261840308b2)) (q (w 0x1c7c16146198b72 0x1f1c2b68592914b 0x180c2f185430456 0x1a5434b88e110d6) (w 0x29d425385c10b86 0x1dbc3da841508d2 0x8144a4422b8f7e 0x1eea3dac5270ada))))) (q (q (q (q (w 0x1f1e22c845f114e 0x1dd418f871f07a9 0x1c2a460c0b1012e 0x21ac2c085e3071e) (w 0x260437486e70c4a 0x1f244bd82cd0f8e 0x140c2a285b70b72 0x15cc3e187c5146e)) (q (w 0x1edc46086130aee 0xbac39782dd053a 0x1ed445188e70f96 0xba41ea81e103de) (w 0x25c2fb8775063e 0x1f2c11587bd0162 0x1cbc47381ef02a6 0xc7c16e82eb07aa))) (q (q (w 0x1dd415a8097053a 0x1dd420c83090162 0xc7a115c3090162 0x1dd411587cd05da) (w 0x25c44b83090162 0xf1a115c0b10eea 0x2a5a20cc48f0922 0x25a385c41502de)) (q (w 0x1ed60588775112e 0x7dc10185c70349 0x30a2e3c23b0ea6 0x171c33b8a670596) (w 0xbb448c88e7078a 0xc7c19082dd05d2 0x42411587530f6a 0x25c15a80b10eea)))) (q (q (q (w 0x26241db8584812f 0x42600f823c8163 0xad612a824f1231 0xde424184750915) (w 0xafa1dbc3e5090e 0xf1611485730362 0x17bc2f8835d077d 0xcec1df85f28b8f)) (q (w 0x1ed62e385d507c2 0x76c13e83730ded 0x17fc2fe85810432 0x105c36643738b06) (w 0xa5237bc2ad054e 0x71c48f47c78462 0x239e28185829183 0x122a482c2ed0635))) (q (q (w 0xedc308491f86f2 0xad43a443b78c1a 0x24fe15e8904926b 0x1d524a8c3a9097d) (w 0x146448c495f87f2 0x25ee1d3819492c7 0x8f24cdc12b0ebd 0x27e43b049f3838e)) (q (w 0xe3c22f80eb0a8a 0x283e3b185010b6e 0xe8c50786710ead 0x1d4c46285cf0ed2) (w 0x3f422846718eba 0x167c22080ea941f 0x1d8409585450a56 0x283c3ab89830eca)))))) (q (q (q (q (q (w 0x1d3435a86ad128a 0x1d3c12382ff0b0e 0x1da43388729031a 0x1bd42e785cb07b6) (w 0x23141cd84c10ec6 0x1d4c24983a3074a 0x14042db838f0eba 0xe6e3af85e50bce)) (q (w 0x12021d2c2251231 0x192c30d44818812 0x18542bb89cc8b97 0x19a401380be8c97) (w 0x91418d8621053a 0x9445e46718482 0x28c61c38384804b 0x100c20285f30ecd))) (q (q (w 0x11a44568600948f 0x29261598a62915b 0x292e2b585750a41 0x34a499c9330f3d) (w 0x102438d40d38122 0x102438c4a518fce 0xe7c2624a5d8f96 0x15dc4d2439f892a)) (q (w 0x88411d85ed0b16 0x272c144824b063e 0x13041cf834507ca 0x1f0424a86ef098a) (w 0x894144439f8f6e 0xc7419081eb0b17 0x101c3dc80cd0be6 0x69c201839f0f7a)))) (q (q (q (w 0x26964848790873f 0xb1c0d387b9093e 0x61c3de8407060a 0x1e4417f87b3073e) (w 0xe7e18282c7034e 0x162a292c3590a49 0x61c18e832104a2 0x10543dc87bd019a)) (q (w 0x69c1cf87cb14ba 0xb1c3d987910e32 0x17ca066c30505fe 0xe94190439f8566) (w 0x10243b382b3063a 0x125424887130eaa 0xe9606683071212 0x3400881a30ca1))) (q (q (w 0x89440d8919036e 0xacc495831d0642 0x20d420285a68b17 0x101420487228f67) (w 0x1c9c203883e94bb 0x25544124a5d94ba 0x10543904a6b8ece 0x105438947219032)) (q (w 0x29ac39089550eb2 0xc1c1d2858b14ba 0xabc19043a5819a 0xe94535c2510b17) (w 0x280c46a43a5819a 0x9d21d2c3a5154f 0xefa2d4c5a900de 0x2aa625f895106b2))))) (q (q (q (q (w 0xd64290858f0a15 0x163e1d185968a17 0xec08981790229 0x209208ac06d0476) (w 0xacc390ca5d0e42 0xec089806b052e 0x4fc0a0823b07f6 0x4542018179030e)) (q (w 0x105415987668227 0x63409287590636 0x43e0898713021e 0x94448c81410c29) (w 0x3341d2810f0496 0x15e455382c7060e 0xfec2d48296821f 0x45647d88048227))) (q (q (w 0xefc285835f00a9 0x8dc2b68577037a 0xdc0ca82570476 0x29432c80fb0076) (w 0x125c2738113015a 0x1d54159839f13ea 0x10542038a030ece 0x280c38940378806)) (q (w 0xdc501875880ab 0x123c484403780aa 0xc1c163810f006e 0xde55383a5019a) (w 0x114a02ac57911e9 0x22c42ff40fb88e6 0xb7c2a2859f021f 0x1d8c07d876912ae)))) (q (q (q (w 0x15cc2b687610256 0xec430a83070eca 0x496208875e81f7 0xc1c24883c301f6) (w 0x12440c6872907f2 0x102420a87550eb2 0x2a9c1d284030ece 0x3ee1838713006e)) (q (w 0xc6a1dfc48f07f1 0x2aa42de8615046a 0xef42d48295038e 0x1d743a983bf0786) (w 0x123c1cf89f50566 0xef60e280ae846b 0x16a414b829500d2 0xb1c247823508ae))) (q (q (w 0x8d64fa82b3060e 0x101c3aa84971211 0x1c4c07d82350eb2 0x2a9c06683070806) (w 0x1a9c2784037806e 0xdc24d890881f7 0x8d626c85b4806f 0x9642b688911215)) (q (w 0xc6a1dfc92b0f6a 0xc6a285c24b05ee 0x15e454045a992de 0x101c3a9c7550d4f) (w 0xda2458c7130eb2 0x161c2a2824503da 0x15142bf41ed81d6 0x7b41a980530c3e))))))) (q (q (q (q (q (q (w 0x180437486250806 0x8b41cd859480a7 0x964485851105f6 0xf3c2bc80530ec6) (w 0x10c01f804100ea 0x48408f8395088e 0x1bb437086350d0a 0x17dc22f82df0c02)) (q (w 0x1d6c3a88745058e 0x16dc183872901d2 0xbdc485403f8a02 0x19c13a404192c6) (w 0x2462021c299052a 0x10c0de80538a16 0xe7c01f87690b92 0x1c4c0a8840313ea))) (q (q (w 0x64c37a818d0eae 0xb1c06680371162 0x280c18383a5154e 0xfe0de8918806f) (w 0x15cc30a41ed8086 0x102402a875486a7 0x1c4c01b80558ece 0xde1838a031162)) (q (w 0x1c4c01b82b300a9 0x3345538a031162 0x2ac44d4037860e 0xe7c3d684090f36) (w 0x1bbc262834506b2 0x100c0c38a59092a 0x44a02ac7a30f32 0x1af44fa80ab093e)))) (q (q (q (w 0x105420387ad0f36 0x245438b80550f3e 0x100c0668037112a 0x7a449e4037858e) (w 0x35c18e8321044a 0x22543c8817f0132 0x1fba02ac0910806 0x200450e84050136)) (q (w 0xa419c835f0be6 0x100c14c81bd038a 0x26e04c87ed0fee 0x26fc2f88a7b1001) (w 0x3544fd83dd07d2 0x100c0be81750136 0x7e2066c099052e 0x184c5068779049a))) (q (q (w 0x35c0a680610136 0x6f40e280cd01a6 0x1fcc04c8299052e 0x26e04884030422) (w 0x6dc3be87b310e1 0x2554069829700c2 0x92c12884030132 0xa24048817f0642)) (q (w 0x5fc190824b04a2 0xb1c02a809b0122 0x15601b830505fe 0x94412b835b0051) (w 0x2a72030c321025e 0x130204dc2110132 0x223404d84c500c2 0x1860c084950122))))) (q (q (q (q (w 0x3441a2835b0989 0x1e8c3c88a590dde 0x60403088950f32 0xb1c2018055092a) (w 0xc8202ac037060a 0x2440c880618bd6 0x18604880608137 0x10143aa849d07fd)) (q (w 0x1d641af839f0ece 0x18406084030136 0x22e417f874f122a 0xdc1838055058e) (w 0x6f40e28028819b 0x24406080cd0532 0x1d3c48a8061031e 0xb1c45c803705fe))) (q (q (w 0x1d52014c30700aa 0x27d43b3840507fa 0x3544fd83dd07d2 0x1652060c403052e) (w 0x11a411686010c4e 0x10416e876905f6 0x1ca412c856d1216 0x22b43b440418b6e)) (q (w 0x16dc16e89190a16 0x3342f4831a819b 0xc6c2e482fa819b 0x3340d8825103da) (w 0x27d402087630732 0x1d542028a470ece 0x1ca401480c1013e 0x5440c781890dea)))) (q (q (q (w 0x100c04d875900c2 0x1d3c45c80370122 0x15448a82ff060e 0xe6406c4029858e) (w 0x63c0c486f50e52 0x27c3aa403782a2 0x15617a89188083 0x1692030c2bd1231)) (q (w 0x26e1dc8a890c82 0x7ac060c1e50479 0x40c07f8114819b 0x2522068c0ab1132) (w 0x1b344da40d38a32 0x7dc51a40d78a06 0x36618d82af03a6 0x1c82089c0a11259))) (q (q (w 0x17b208ac4030be6 0x139c1a184e30872 0x80c26f4181867a 0x1d620fcc2d705b2) (w 0x57e0af86f502e6 0x19da108c32d09ad 0xcac0244289865a 0xc161f285bc8093)) (q (w 0xf62115c22b1275 0x2ac323433d80da 0x57e0af869c86b7 0xe2a1b4c18f06d5) (w 0x4436f436b893a 0xe6e24e8516872b 0x17121d2c57509fd 0x127450f43cf89c2)))))) (q (q (q (q (q (w 0xf7649186e287b3 0x14221c1c4990705 0x24ac2e343e58ada 0xff60d8894087d3) (w 0x1b32069c1b101a5 0x15c423d43ff89ba 0x20e26e808288f7 0xf621cac1b70729)) (q (w 0x9c41b243d9884a 0xd9624e891684e3 0xff2232c1b508c9 0x127c06843fd8ace) (w 0x11ee24c847a81a3 0x158201bc17f006d 0xcc32644d78446 0x16c045827b033e))) (q (q (w 0x16942cf84450886 0x22e26483b91512 0x244a26ec7dd1391 0x140c27745098aee) (w 0x15861dc829e8a2f 0xca61638329034d 0x118c233821d1179 0x384039811d0236)) (q (w 0xa407489a681c3 0x4761c789fc8237 0x138c11681d31279 0x15ac10ec5970b2a) (w 0xca4190831f055e 0x22cc2534463871e 0x16f636c846908cf 0x17161c7856b1535)))) (q (q (q (w 0x171e01482df1155 0x1a9427885af0255 0xcec2f185d70d9e 0xacc14685230ece) (w 0x136402a831b053a 0x6e40e381bd0ebe 0x24541948029047a 0x171c3948501058e)) (q (w 0x15618385430ed2 0x1544494875d03a5 0x118c0a8832900aa 0x24542b685950b2e) (w 0xc1c2e2838f058e 0x118e15781d280ab 0x158a2d7c99913e9 0x15b430a45638672))) (q (q (w 0x124c16389150bd3 0x171418380550eb2 0x17b60de81d280ab 0x165402a8559047a) (w 0x171448a875d0ada 0xe3c1948307058e 0x225408e88d480ab 0xaa02ac2c700aa)) (q (w 0x249a015c8d5058e 0x6d4111896f148a 0x8f40e389290476 0x178c3d645c58ada) (w 0x24f230fc29d0566 0x1ac13a4627855e 0xc7c17a862680d7 0x2762320c1790642))))) (q (q (q (q (w 0x140e846478ad6 0x13942c9427584ea 0x1714231464d89c6 0x15b43ae802b0652) (w 0x191c18382c7122a 0x88421384648cef 0x249a213c56d045a 0x1a762b681c7037a)) (q (w 0xb1c32388ed1229 0x12de25b86148d7b 0x1af2291c5630a45 0x19dc18d84270bda) (w 0xc1c3ae802b0652 0xb1c32389150ada 0x24542e281ec8ac7 0xacc1838647058e))) (q (q (w 0x7b601583290ac6 0x15b42cb85190439 0xc6c1638647122a 0xac19485630566) (w 0x19de2b684b68bdb 0x245428c85c51231 0x158c1838647058e 0x1da235ec02b0652)) (q (w 0x150c2db85c90bfe 0x238435e85930bde 0x19dc3ac84ab0d2a 0x54416e85ed03da) (w 0x158c15983210636 0xac32389150ada 0xa418382c700aa 0x23844c040558652)))) (q (q (q (w 0x3be077841c83db 0xa5a2b1c1c707d1 0x2242035c14f00d6 0x291416389151252) (w 0xca401582b30b4e 0xfa22f6c9d90bb2 0xfd405746778386 0x1e7422e811a8d7b)) (q (w 0x1cb43cf87ab0f36 0x340db81a28237 0x15dc0de83bf05ee 0x2844b984510236) (w 0xc1405380ab027e 0x184c163804300d6 0x176419482b30b4e 0x1ae0bc818702a2))) (q (q (w 0x1ac2e485790031 0xb8421c406b830e 0x158c14c80ab0086 0xb862f7835d0512) (w 0x2ac2a189bd0871 0x79431282990b02 0x223c1cc8a710d32 0x1c5c37c80190f3e)) (q (w 0x14041ae82e10f52 0x61c03589f50bde 0xa4163817f0306 0x2452035c3290566) (w 0x2914190806b0af2 0xca402a82c70566 0xbfc2f681110bda 0xb8622c865c80d7)))))))) (q (q (q (q (q (q (q (w 0xc7a182c5730a75 0x6f4015891912de 0xc1c19480cb0af2 0x9dc13f81a0877f) (w 0x68634b886b10fa 0x9de428850310bd 0x18521dfca03077d 0x14405c453b8936)) (q (w 0x187403980e1010a 0x178c13f821b0356 0x18c444185870b02 0x1a64312869f0c6a) (w 0x12ac34b886b0542 0x15e448740518052 0x117424c8756810b 0x62c39480b98716))) (q (q (w 0x2704253838f0dea 0x178c36c88b30956 0x140c0a88029060e 0xe3c05c40e18af2) (w 0x1b6445984ab094e 0x2e62bc8029060e 0x152c34981a11549 0x11a42e384a70a8a)) (q (w 0x686281802905be 0x18940c788810b0d 0xa840ed86990e26 0x2e423481a1094e) (w 0x1d143a881510052 0x38428183070eb6 0x16041a380828173 0x1a64352862509e6)))) (q (q (q (w 0x223c15688830d26 0x62437a87130732 0x1da405c87290316 0x1d64070829d00a6) (w 0x6e40158029010a 0x1d441df8151037a 0x1ac3b385030e8a 0xca406581c70ebe)) (q (w 0xc1c02a8a030ec6 0x14e1838a030ea6 0x6144dd845909a5 0x24401082dd1366) (w 0x12540c38321063e 0x238416389150056 0x1ea428185e30da2 0x1ac02987ad00aa))) (q (q (w 0xe3c1c140838052 0x2640a440b98f3a 0xac041801881c3 0x20e2fb805300aa) (w 0x17dc02a80190055 0x15d429d41a180a6 0x844d981850ee2 0x61c19086410122)) (q (w 0x20c3d281a1092a 0x245401583290bee 0x20e0358053058e 0xc8418f82f70c4d) (w 0x14c2ba87a48343 0x14c16389f683b7 0x86c0ed86148437 0x1c5c37c83990756))))) (q (q (q (q (w 0x28540bf81830f3e 0x20c3d781a102a2 0xb1c48a802b0652 0x14c3d680550f52) (w 0xd1c028408380d6 0x201c4ee802d0692 0x1e843b580290102 0x190439681510f2e)) (q (w 0x1be41cc817f0e2e 0x28543cf89150306 0xb1c194802b0342 0x1ea403587ad0a06) (w 0xb220edc05500a6 0xd1c294805101ca 0x99c27984f10692 0x76c14c82970372))) (q (q (w 0x5443cb87a10ed6 0xc6c16e86410e5a 0x1a7c3148083053a 0x140c2c086930d4a) (w 0x18941cc806b0f5a 0x60c37c888f0d32 0x24540bf87170052 0x28543cf80550f52)) (q (w 0xb1c194802b0342 0x7243d5405180a6 0x6e427884c90802 0x1443cd80ab0532) (w 0x5443208083053a 0x223c34986a50436 0x1c5c01481830df2 0x28543cf891502fe)))) (q (q (q (w 0xb1c194802b0342 0x1ea403587ad0a06 0x1e9a028c05500a6 0x15d43d280510ae2) (w 0x14610d861500a6 0x1ae00c81870641 0x1aa072c6450335 0x2454041829d00a2)) (q (w 0xb1c02a802b00a6 0xb1c54a89148057 0x14e0bc89fe80a3 0xc7202aca3909b5) (w 0x96c53880838c4e 0x187a0cdc18304be 0xbfc3ca83290052 0x23e047811a8343))) (q (q (w 0xbfc3ca85890055 0x21844fc84d88237 0x296435989bb0c12 0xc7414c86bb092a) (w 0x1e5402881df0086 0xca4015891505fe 0xd1c19341c9858e 0x1b742a983710692)) (q (w 0xe6422e89e1152e 0x1dac01582410052 0x3a402887a50f42 0x1acc0e4877083b7) (w 0x76c3cf8495030e 0xb43cd871702ca 0x194404086bb0132 0x77c37c80430532)))))) (q (q (q (q (q (w 0x1e743d4879904be 0x245417f87950236 0x1cb416383290056 0x1eb421f808e82cb) (w 0xec431285870a06 0x270422e89e10d32 0x28543cf80190732 0x8a418e86f902a2)) (q (w 0x59449e822504b6 0x904014872d01d2 0x46c3ce87a90f4a 0x245417f879500a2) (w 0x23e16383290056 0x3a60ef880f0ca1 0x641128495127a 0x23c0bc8053063a))) (q (q (w 0xbfc3ca811b0f32 0xb1c194802b122a 0x5961c78a30811f 0x68436b86250b0e) (w 0x23c15987ad0a06 0x1e5401582410652 0x1ea402887a505fe 0xacc457408f8236)) (q (w 0x1e54194829d0122 0x15f20d0c05105fe 0x77c0e88005014e 0x1eb42f785c90086) (w 0x18942c385010a06 0x1cb40b489c10d32 0x1be41cc81a100a6 0xa43cf80190336)))) (q (q (q (w 0x245401582410652 0x1e9417f8795058e 0x14e08d87a900a2 0x1acc1d984211481) (w 0x11cc26189bb0982 0x3a417d419b8f32 0x66c1128799127a 0x3a624d8187063a)) (q (w 0x11cc3d7889f1451 0x26cc3d681851376 0xa7404882b30042 0x14c0c38a5901d2) (w 0x46c3d4808f0936 0xac12083290052 0xbfc3ca82c7122a 0x22ea014c0510f4a))) (q (q (w 0x280c014405188ba 0xac2f5802880a7 0x2172014c8d5060e 0x1432015c84f0a06) (w 0x206c006808f8022 0x3a61258251036e 0x206c00680110cb5 0x1fe408dc2510496)) (q (w 0x44335419b9086 0x6864258007001a 0x7260f3824b0566 0x2a5a014c0530051) (w 0x127c48140538a8a 0x746004880506b6 0x209a0edc21109fd 0xa5a10dc8230b72))))) (q (q (q (q (w 0x96411e427f8042 0x15b44b542c98ada 0xb240f2894904b2 0x1934531890503a6) (w 0xa43a6856d04b2 0xb7e20a8a748593 0x228217fc94d00c1 0x21dc2f1432783ee)) (q (w 0x2442b688a48653 0xafc2b6871e868f 0xa43a6856d04b2 0xd6e1ed83fa8693) (w 0x432164c3490591 0x24a4008434980ca 0x96432680d905d2 0x6f426e40d98ada))) (q (q (w 0xa418a82f5052a 0x242c148823c8707 0x19c2b682590706 0x242a06cc06501b2) (w 0x9640de8291043a 0x6541d3823d0ada 0x24c2b6825901b2 0x3341ea40939272)) (q (w 0xb5a06cc56d1216 0x165c06c821d862a 0xb24184856d04b2 0x19c03283a3034e) (w 0x3d444143838126 0x34c28087cb11ba 0x1f3416d82051292 0x242c531890507aa)))) (q (q (q (w 0xe3c4bd8091012a 0x19c032856d04b2 0x1ef40d3815100d2 0xb2418480930706) (w 0x146446e88aa80d3 0x241416e83d50f9a 0x96404880951216 0x78c45540958f7a)) (q (w 0xb741ea87cd0a32 0x87412c890b120a 0x16542a180950e32 0xe0c3de80690b2e) (w 0x15b416483090e5e 0x544033806504b2 0x69c3468093034e 0x1a603380650126))) (q (q (w 0x8ac23182b3084d 0x9643268321063e 0x9642e240938ada 0x25449481d2812b) (w 0x25612c856d0c9a 0x2540d384cb11ad 0x15b412c810900d2 0x1a616480930612)) (q (w 0x180c2a180cd0b25 0x62439784690ada 0xb741ea89050f9a 0x6443de80911216) (w 0xb241848093034e 0x37c3dd409584b2 0x127408f8345089e 0x2374038806300f6))))))) (q (q (q (q (q (q (w 0x7c428d851901aa 0x100c1c785970b2a 0x18d445984a70952 0x4c04a86ed0dd6) (w 0x1a42b6864d0aca 0x62439784690996 0xb741ea89050f9a 0x6443de80911216)) (q (w 0xc240498151034e 0xf5421e82590592 0x15b412c80911216 0x18e1648309034e) (w 0x1a62b682590879 0x242c19388bf0585 0x964326806907aa 0x69c16483090ada))) (q (q (w 0xe8c0ca406980c6 0x19340084071874e 0x15940fb856d04b2 0x1a603481a70406) (w 0xbac48582bd068d 0x36203dc1a704b2 0x1ec038859703de 0x24c2b6825900d2)) (q (w 0x69c164830900c6 0x18e2b682590476 0x74a034c2e903a5 0x1c62b682590c9a) (w 0x9642e28063037a 0x9642b6823d00c6 0x1ee12e8a4880c7 0x1464049c51f073d)))) (q (q (q (w 0xe54130893f012b 0x1ec159892b04da 0x34e0318915139a 0x159c4e784710d79) (w 0xfdc21c40238046 0x165c30a8931096e 0xf8406285d50046 0x2414190839f0bde)) (q (w 0x1ec49e40238566 0x7c337802304c2 0xacc0698297052a 0x8e0318915139a) (w 0xb5a069c06505ad 0x37c4c740d98e02 0x1cb43cf879b01eb 0x78e3d587ad0f3a))) (q (q (w 0x29d414e85890635 0x1ebc4e184150b72 0x1c5c3d6879d0f3e 0x18c48a85d10f56) (w 0x15344a541ef8046 0x275a0f8c02303de 0x9844ba421d8a9a 0x299c27080070457)) (q (w 0x49c07b8921043a 0x9b416a82d703fe 0xbac0c48a3f03e2 0x18c48a8023139a) (w 0xabc14b40f782a2 0x82408680650022 0xeb402c42c983fe 0xe8402c4327832a))))) (q (q (q (q (w 0x29940f285930b2e 0xb5418b8315052a 0x299c27084d10592 0x245401189cd04da) (w 0x16607b856700c6 0xa62164c0630b11 0x25a40f143479412 0x1c4a1c1c9cd068e)) (q (w 0x255c5508415099e 0x1ca43ac8a430eca 0x7041c187690ece 0xa0c4e689151242) (w 0x101402087128707 0x1d944ab8aa1082a 0x1da43b387290eb2 0xe2e20a8aa08083))) (q (q (w 0x1ebc04f85b90e2e 0x1b4c3d6872d0f3e 0xa6414a804103c6 0xcc204fc283139a) (w 0x159c4e6809f0386 0xcc402c80448663 0x54401189cd0412 0x234c18d82dd01ee)) (q (w 0xb24326891514c6 0x164a198c0630ace 0x290c53e81e50a66 0xe0c1358a6700b2) (w 0x193453188d30662 0xb2418d82dd0ace 0x2734011815101ee 0x1021d0c063122a)))) (q (q (q (w 0xa0c4e680a503c6 0xe0c13583a1052e 0x298c16e88d30662 0x18c4e689150636) (w 0x159c164864d0046 0x1d1a020c0f702a2 0xabc0f788d300b2 0x27340208091062a)) (q (w 0xb243268063122a 0x247a020c1510ace 0x2440f885950b9a 0x28b42a6860d043a) (w 0xb2407b8041120a 0x5442b38063122a 0x1661e7810c8083 0x1d1c365840b121a))) (q (q (w 0x234c0ff83fd0aa2 0x8c4e68315055e 0xb243268063122a 0x3de020818d0ace) (w 0x6120f1c567132d 0x78c2a7858f0a36 0x193407b8a6311a6 0x24542b380410592)) (q (w 0xabc469404180c6 0x19340208321101a 0x18c4e689150ace 0x203431340418592) (w 0x18c4e689150642 0x189c4e640f78592 0x265436941e380c6 0x12fc24882d50f36)))))) (q (q (q (q (q (w 0x12340c2845f1262 0x88c2ac855b0f5e 0x1cb41d480df0b2a 0x1e640da818d14b2) (w 0x116c23341ef8f3a 0x15642f187af0db2 0x7c62cb85950a02 0x8762dc86d305a9)) (q (w 0x164c11185590f5e 0x1a5c43585e30a02 0x7c41c784ab10f6 0x5440f7879f082a) (w 0x1e743d68315053a 0x24542b580910e2e 0x3dc164802300c6 0x7f408641ef83c6))) (q (q (w 0x7c616b82d508e2 0x1d22198c26d14cd 0x16c20f7c1ef00c6 0x2a4a0f8c26d03e2) (w 0xb24031891503de 0x1e6c24e86e483df 0x1b84342860b0772 0xe0e22f85b90c02)) (q (w 0xe8653381c309b1 0x1eac36983a39486 0x1e743d7872d0706 0xe8a1c1c2af0f5a) (w 0x15ac4a443a384da 0xea60d883a783ca 0x1d543af84910f15 0x168c2d083b90256)))) (q (q (q (w 0x273404f829504ce 0x255c30086e1128a 0x1ca43ab845f0eca 0xe0c1d183a90ed2) (w 0xc6c48282dd1522 0x245402081ef055e 0xb240118063139a 0xf22020c0f702a2)) (q (w 0x2964228895107ea 0x1164234879f091e 0x16844a286e10c02 0xa64133826b059a) (w 0x1eac3cc82dd052a 0x1eac3d285b90992 0x1eb43d387af0e5a 0x24140208023139a))) (q (q (w 0xb2418d8a91122a 0x27e0d9806301ee 0x84404f85690a25 0x24545318905074e) (w 0x185204fc0630592 0x146c08241ef892e 0x6cc1318a59030a 0x2a82082c7990ace)) (q (w 0x16e4082879f1266 0x7bc3d6872d0f56 0x544011809f0ace 0xc6c54882dd0082) (w 0x245448287af01ee 0x6b204fc0630592 0xc9c16d892f0216 0x164c2cb84b70a66))))) (q (q (q (q (w 0x7040f28567065a 0x9b452183a314ce 0x10401189cd013e 0xc6c5488915120a) (w 0x24f403180f70592 0xb24031891514c6 0x15644398a60813f 0x6b624786e4820b)) (q (w 0x29e453a41ef8082 0x1cb43c58469089a 0x299c07e81ff09b2 0xa7413682d705aa) (w 0x24438b87ad082a 0xe3c2b5859484c7 0x98c3d585b910f6 0x54416489150f5e))) (q (q (w 0x3dc18a829d0082 0x1e7c20a89cd03c6 0x1c5c01187ad03de 0x98e04f809100c6) (w 0x1164164c5b714e9 0x98c3088a61064f 0x5440f7879f082a 0x78c07b8315053a)) (q (w 0x18c38b80230f5a 0x29d20f7c09f0122 0x1e7a131c41508d2 0x1cb42dc8263035a) (w 0xb543d780fd0da6 0x7bc11185591372 0x78c3a487ad0e2e 0x27c14e8091062a)))) (q (q (q (w 0x8c07b81510082 0x113a011c063122a 0x18e2478a230a0e 0x185403185710ab9) (w 0x100c2f04063891e 0x1b9c24883fb10d6 0x117c4ca85fd0f36 0xa3c031879d0796)) (q (w 0xb5420580db04ce 0x1d243d780231372 0x1cb448a82e914b2 0x88c2a1859b031a) (w 0x1e9a031c9cd0c4e 0x1b4447089d50d56 0x13543d285030bbe 0x1e6c24886150aea))) (q (q (w 0x166c22f80df132a 0x14fa04fc9150e92 0x185407bc56f09aa 0x7343d241ad83fe) (w 0x102428085030f36 0x21ac2f085df0806 0x105c50941cd8dce 0x920f1c5e10bbe)) (q (w 0x19c405f858306aa 0x189446284bf0806 0x78c36d86d70c62 0x11ac23682e30232) (w 0x7342fe85ff08b2 0x6b43d382110a8a 0x18c04f879d091e 0x1ebc01187a90b36))))))))) (q (q (q (q (q (q (q (q (w 0x1e5c3d0876b0f46 0xba410a8a590f32 0x1cb448a89cd0c4e 0x960c986f9031a) (w 0x14b420488c30d5d 0xf0c2a280810f36 0x7c43d389210146 0x7fc0fe84c70832)) (q (w 0x299c1d8806d03e6 0x1b4c2d882d705aa 0x63401280638f56 0x1d243d780230f52) (w 0xba42ec8a590bae 0x9648a89cd0c4e 0x28e30c838f1311 0x28c05fc53f0f4d))) (q (q (w 0x121420f40a3891e 0x1e6c09b849107f6 0x1e7404f83b90e5a 0x16841d884c70146) (w 0xa3c369807d0b46 0x1ea416a840b04ce 0x1e643d187490046 0x87c12080b514b2)) (q (w 0xba418f8229044e 0x25144e68627122a 0x27e36b86250d9e 0x61444d828f05a9) (w 0x1e6c24884c51362 0x27c2f084030812 0xba4012831f043e 0x27343d789150c4e)))) (q (q (q (w 0x100c46284c4804b 0x27e52c87990f46 0x229c21d810b068d 0x11643ce89bb0982) (w 0x1eac04f859d0402 0xbac49e81df1486 0xc8418e82dd044a 0x29643d789cd122a)) (q (w 0xa5a051c0b50bb2 0xd1c50481c10cc6 0x13406e813c826f 0x4dc3cd808700ee) (w 0x117c236879d147a 0xb74311893d08b2 0x18dc3cb87a10ed6 0x1362f086db0c62))) (q (q (w 0xffc2fe81190bfd 0x2ec1da835100ea 0x21c1f983f1017a 0xe4c2a4858481bb) (w 0xa64016808100ee 0x1eac06e879b068e 0x9940ea81df1486 0x1ea4026831b0482)) (q (w 0x1be43cb87a10ed6 0x1b3c46786db0c62 0x1b5c31286d111c2 0xb8c40a404d8bc2) (w 0x17fc2c1846b08da 0x27e43d340dd8bfa 0x90406e81198a8a 0x1894026821514c6))))) (q (q (q (q (w 0x178436886d711c2 0x8c3d489cd122a 0x1e5c3d0876b0e92 0xe3c2818a32809b) (w 0x1e9c2a289890b06 0x1e8c54540dd93f2 0x177c28187a50f32 0x296406e86b910d6)) (q (w 0x140427d40dd8f36 0x1e9c1088545136a 0x70c52186150ade 0x42c3ce41ad85ba) (w 0x99c30082db08be 0x1b44104828511c2 0x35c2ef87a700ea 0x6b43d28503146e))) (q (q (w 0x298c16e893d026e 0x37412082450636 0x102420b840f0f36 0x64c39686f9009a) (w 0x1ea448a80a3031a 0x1e843b587af0046 0x124c01289cd0f2e 0x1e742478a40804b)) (q (w 0x108c2ce820108b2 0x290c02e87ab0806 0xbac49e81df03d2 0xc8418e82dd044a) (w 0x176452c80911112 0xc7c12d8626809b 0x1be439682eb063a 0x940a8815902a6)))) (q (q (q (w 0x273448a804d0e2e 0x1482012c7490f5e 0x27d419c84b51316 0x9b42ea85ef0b5e) (w 0x29643cc87a311ee 0xacc174831d0362 0x7ac52185f4809b 0x13449e80a383be)) (q (w 0xf5a06bc2b314b2 0x37622b879d01be 0x9ac16680810792 0x12d414a82990f36) (w 0x27d40f284030842 0x29642ea87ab0bde 0x4de548872d0566 0x290c359842f11c5))) (q (q (w 0x2924190893d026e 0x35e15980d7148a 0x273448a89f90745 0x132407d85fe82a7) (w 0x103c13440fb8a8a 0x6c1b683970812 0x13bc295858110fa 0x1a94356862510d6)) (q (w 0x17fc37086e90dce 0x1e9c2a284c901f6 0x1ea43d2850313f2 0xb743d687a10f5e) (w 0x117c4ca41ad8f56 0x123c3cd879d01be 0x15d430a81cd8922 0x1c5c0a987ab035a)))))) (q (q (q (q (q (w 0x644396893d0df2 0x298c1908a910326 0x1eb4012829d0636 0x27343d7874901ae) (w 0x13f20d6c023122a 0x78e0ef81eb0aea 0x1620f7c225127a 0x15d430a84ff091e)) (q (w 0x15d447a879a80b3 0x42c3ce845f132a 0x36c02c81cb1242 0x26e4205826d0da6) (w 0x1eb43a4891511ee 0xc740c6872d139a 0x78c132821f0452 0x8c0f7831d0326))) (q (q (w 0x22240f7831c80b3 0x130a02cc0590e2e 0x161c22c838f0926 0x1b5c47086250c02) (w 0x174201887d0da2 0x222418e82dd05d6 0x161a02ec50314b2 0x2384312860105c2)) (q (w 0x27c43e86d10dae 0xc5c175872d039a 0x1e94281824105ba 0x9414e81ad00b2) (w 0x1ebc3a480d70f5a 0x8c3d48915139a 0x161c1cb83fe813f 0x39c2ff41cd8b06)))) (q (q (q (w 0x21ac43e86f7082e 0x73435b86b911c2 0xa9c281846b08da 0x21f420786f681cf) (w 0x1ae4470886b0bfa 0x4642c141cd8d6e 0x63439680e7039a 0x17438b809f063a)) (q (w 0x1e843b581d503d2 0x1e9428182410f2e 0x6b402c87ab0f52 0x35c3d68025053a) (w 0x8c48a89cd0e92 0x151405f405d8f5e 0xab407381cd0b06 0x6340c8872d0e2e))) (q (q (w 0x9943bd821f0452 0x1e843b584d500ba 0x1e9428182410f2e 0x9414e81ad00b2) (w 0x1ebc3a480d70f5a 0x8c3d48915139a 0x77c521405d809e 0x11044ea409f94ca)) (q (w 0x17454c40bf8b3e 0xa740d68059013e 0x245406b87ad004a 0x1d243d78023139a) (w 0xc7c1748626804b 0x64c33680598642 0x1eb410f821c80bb 0x35e15986270626))))) (q (q (q (q (w 0x290c3d685b90f55 0x35c3bd81df0146 0x134132405980b2 0xc642dc87ad0146) (w 0x13652c805d00b2 0xb5416b803b0091 0x1b4c52185b1052e 0xc6418b804d0f56)) (q (w 0x296402e80590b6e 0x290c33b8152809b 0x1eb2051c9cd122a 0x28c3d581370b72) (w 0x16dc18d8a63127a 0x13452c805d00b2 0x27343d78749004a 0x18a026c023122a))) (q (q (w 0x189c18a87ad0b72 0x64438b804d0566 0x16dc02e8059031a 0x1ebc3a48a59004a) (w 0x8c48a89cd0f52 0xc644a68462804b 0x166074831e809b 0x13402c831300d1)) (q (w 0xacc19884e10512 0xa24231404d855e 0x16e4426405989c2 0x204a02ec84b1092) (w 0x4433588170b72 0x18e02e8007001a 0x8dc051c28d05a9 0x92c17480d783ee)))) (q (q (q (w 0xabc159806301cf 0x9208cc025009a 0x72423140e781ce 0x118a09bc2b31096) (w 0x2fc4ed415381d2 0x1b44356894511c2 0x140c26485df0d9e 0x21344158843108a)) (q (w 0x260c0a988471092 0x464026829d0046 0x39c2bc81370926 0x440d4404d804a) (w 0x2fe2708007001a 0x944e8842b0099 0x15e415780e7017e 0x92c5314025804a))) (q (q (w 0x39e1ed85d4809b 0x46642d85b910ad 0x140c2d089470b05 0x85c52a41378992) (w 0x18ec32a82e682a7 0x1ca4184872e8353 0x184419831a835b 0x1c4c37a870b0ece)) (q (w 0x62c01188a3139a 0x1dd40c688850312 0x1ee20e6c1a7012e 0x1c6454b84070d4e) (w 0x22140e683090df6 0x6b40c58189031a 0x85410c854b05ca 0x69c04b8151139a))))))) (q (q (q (q (q (q (w 0xb743ba80231146 0x1bc1e1827283ab 0x125c07e8a0f05ae 0x116422d87b90f76) (w 0x54444784a9080e 0x1be1cc82dd012e 0x27541a785bf00a9 0x116423b85db0b46)) (q (w 0x115c22987c90762 0x26242c08245130e 0x81413387c50a8a 0x3f416c82d712f2) (w 0x1dbc04b8151092e 0x1561cc87c10f7e 0x17f412282810351 0x6a601485451312))) (q (q (w 0x15e02b8429144d 0x6a43e282050ae6 0x273402a87bb08b6 0xe643df876f05ba) (w 0x1a643128693128a 0x1c64037869511c2 0x22140c586fb0312 0x7540d68097031a)) (q (w 0x1dd418680231146 0x3f422a41e3834e 0x7be22c845b0f76 0x6a43e2820500ad) (w 0x15e41f883b103de 0x78c3dc8407010e 0x1a54467862511c2 0xe6403786930d32)))) (q (q (q (w 0x1dbc3df86fb0e32 0x228c18689cd0e96 0x6240c581d50046 0x1dd40d6818d110a) (w 0x2c202bc1a7012e 0x1d842b9896b0482 0x1a5431288e10352 0xc344e684a90d32)) (q (w 0x1d6c3a281d502a2 0x15c18486f50732 0x6b40c688850316 0x8c45181a7012e) (w 0x1843b3406f8eea 0xec418d87550902 0x9042298455092e 0x3f416c81f7039a))) (q (q (w 0x116c2fc85fb0eae 0xc24389806f08b2 0x6240c6888500ae 0x25c4e68775035a) (w 0x1eea02bc2dd034e 0x2732037c7570612 0x1bc24780b19212 0x6a6234888508be)) (q (w 0x16e43e541e380ae 0x255c3b241ef8f92 0x7be2fb81ef0612 0xaf40f8c2510635) (w 0x10bc325852083ff 0x25c2f885ef096a 0x27340ff8023034e 0x7dc52941ff8eea))))) (q (q (q (q (w 0x8064e681a70cf2 0x1f0a10bc0851399 0x177a10cc75f0612 0xcbc124421d8a06) (w 0x15cc11d424983ba 0x6fc33c4269840a 0x159411d823d03ee 0x15e40d384cb04e2)) (q (w 0xbfc18d41bf939a 0x27342bc81a70eea 0x16dc0df81ee84e3 0x1c4a0dfc2dd04e2) (w 0x22cc43580370ca6 0x6fc2fe86eb0dce 0x69c04b82710ece 0xb743ba80231146))) (q (q (w 0x1d2c10b888503c6 0xdc1cc8a6c837f 0x90412b81950dea 0x69c04b89cd037e) (w 0x45c3ba80231146 0x6fe10b888500ae 0x95c37d839914dd 0x24418d42718482)) (q (w 0x15c08b82dd032a 0x22140df830904e2 0x54401188a3042e 0x69c4e68775012e) (w 0x9242c0428183c6 0xa0402781650b0a 0x75418686990c4a 0x1efc3b7805705c6)))) (q (q (q (w 0x8c45181bf0612 0xdac3dc404f8eea 0x1bec0c78719080e 0x12a41c7839900af) (w 0x6fc184804f094e 0x228c0d3809702a2 0x22140f187750046 0x13e4e68579042e)) (q (w 0x5963b083090f89 0x6fe2a18545144e 0x228c4e681a7009e 0x2732027c7750046) (w 0x8c45181a7037e 0x225c4e641bf8eea 0x27342b9823b0eea 0x78e4d089cc83ab))) (q (q (w 0x1054201857f0f95 0xc2437d8719152e 0x6240c681cd110a 0x13c01188a302a2) (w 0xc6412b8241037e 0x25c18b89cd0496 0x9c20e6c775034e 0x243c442424988d2)) (q (w 0x228c0a883090492 0x25c2bc81bf0046 0x6b44e68775034e 0x6b2124c1e3039a) (w 0x6a60f181cd0352 0x862138c9171399 0x124c13842818256 0x16141c78399110a)))))) (q (q (q (q (q (w 0x6a44c086e90c4a 0x90412b82490dea 0x8c45189cd03c6 0x5940df804f0eea) (w 0x1d433f41a983aa 0x1ce090811f00e6 0x26d2090c3c30b59 0x7bc3b385030546)) (q (w 0x13c3ba80231146 0x15a0eac74b037e 0x129c1c783990af2 0x260437588b30952) (w 0x8c451809702a2 0x8140b2804f0eea 0x15e4e681a70352 0x101c22984970f71))) (q (q (w 0x78e37588b30956 0x10543e589cb0cf1 0x21c50241ef8806 0x189402a87b908aa) (w 0x1a6412188cf128a 0x7bc2558a970d26 0xe640f185ff0b6e 0x62407e86fb0e32)) (q (w 0x6b403782eb0316 0x15c22c846908b6 0x8c451809702a2 0x7dc0df804f0eea) (w 0x1d2c4e681a70352 0x15410b888480ab 0x1c4c044807280ab 0x22140c68191035a)))) (q (q (q (w 0x25c0a887750952 0x1d6c3a28751034e 0x141414040578612 0xb4404687550822) (w 0x64424784530e26 0x11a422f888500de 0x6a410280970eea 0x15418489cd034e)) (q (w 0x114a039c459098e 0x1d54037849701fa 0x1c4c442808d08b6 0x6b40f1c189031a) (w 0x91402b845900e6 0x1894459852d0b0a 0x1ba437586350d5a 0x228c04b86ed0dc2))) (q (q (w 0x6fc02787750046 0x6a4102816503e6 0x15418489cd034e 0x25c0f1877480af) (w 0x116402a8309034e 0x18416081fe80e7 0x136409081d50842 0x2343aa84110432)) (q (w 0x1bc0c8848f0e26 0x6b4234845f110a 0x26042ff85b700e6 0x1dd401188a3012e) (w 0x5940fb81bf009e 0x27340d381a9040a 0x2212039c0550612 0x1cc02b8399010a))))) (q (q (q (q (w 0x27343ba80231146 0x1bb431a811e80af 0x11a44558981016e 0x63c44281ad0e26) (w 0x15c37a81930316 0x8c451809702a2 0x5940df804f0eea 0x27340d381a9040a)) (q (w 0xba02bc0550612 0x22cc09184a906ea 0x2dc37686eb0c6a 0x2244c08413081a) (w 0x6b438984691156 0x64c0c5818f110a 0x8c451809702a2 0x5940df804f0eea))) (q (q (w 0x27340d381a9040a 0xc243ad87450ea2 0xbe02b805b00aa 0x6543aa84910161) (w 0xc2404b80b5011a 0x45c0d3802f00aa 0x64401b8884805f 0x8c45181a7012e)) (q (w 0xde02a83090eea 0x4319802f01d9 0xcc01b87130112 0x1bac35688b30a5e) (w 0x15c02d80730dc2 0x5940f981bf0052 0x27340d381a9040a 0x15418487450ea2)))) (q (q (q (w 0x25c10b81948003 0xbe08b81a7016a 0x101c1c783650ea9 0x64c44284a70952) (w 0x69c04b8151139a 0xe6425440338eea 0xbc0d6818d110a 0x25c0a880330dea)) (q (w 0x69c3ba80231146 0xc6a017c0550612 0x270420a876700c2 0x6340e686f5110a) (w 0x25c0a882eb0316 0x7dc3ba80231146 0xc240d389cd0352 0x9042bf403380aa))) (q (q (w 0xb3c45340578636 0x8c451806100ae 0x6a40fb81bf009e 0x69c02a8309139a) (w 0x16dc09040578eea 0x86426c8a3703aa 0x102415187550822 0x228c20180570ece)) (q (w 0x8140b2804f0046 0x15418489cd0352 0x16e24781a70eea 0x6ac121889f0249) (w 0x2f403a80270c9e 0x54415189d30176 0x1dd401188a3012e 0x69c0d4820502ca)))))))) (q (q (q (q (w 0x1d6c3a28751139a 0x600080550612 0x15c25e83811331 0x11c02d80010ece) (w 0x64c24788c70dea 0x117c235888500de 0xbc22c846908da 0x157c10180970c5e)) (q (w 0x69c0d4820503ee 0x17dc3ba8023139a 0x6b402a83090eba 0x1840ff40278066) (w 0xc244e681f70eea 0x123c22982cf00aa 0x862017c1a9034e 0xa8c2f184110a06))) (q (q (w 0x123c02d802f0ece 0x117c2db888500de 0x26042ff845908d2 0x6b401386d90dd6) (w 0x1dd401188a30066 0x8140b281bf009e 0xc244e681a70352 0x43b3402780aa)) (q (w 0x1bc247805b005e 0x64c0d686f508be 0x1541848097031a 0x14bc1b7869f0c62) (w 0x11640f986930d5a 0x6fc2ff83d30b6e 0x9c34a88e11302 0x69c0d4820502ca)))) (q (q (w 0x8c451804f139a 0x219c3aa40018eea 0x115422983b1092e 0x11a403781ad01fa) (w 0x1164000888508b6 0x1a5446788e11302 0x8c45180270d26 0x8140b2804f0eea)) (w 0xc244e681a70352 0x180aa 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,100066162352153),(3,125355869667463),(6,125355869667467),(8,125355869667475),(10,657604719695413264),(12,1135039062526664878),(16,14429921439),(17,16174817438),(18,76170628539852352141058206),(20,59),(21,9150675058121249792105),(27,1585367134996996221),(30,765698258651717771),(31,6752296555481694191646),(32,132505782460574),(33,1089973376754573478),(34,8966176068551893532811),(36,116009685147786),(38,869297544769167533),(39,100066162352189),(40,29319808829433623911571482),(41,309519165923789311318398599185),(42,100066162352182),(44,68613661539609205741576364),(46,1135043461781430389),(47,14832328853),(48,9187347845151808798750),(49,9298276038909652959349),(52,589328374592853540312551121064),(53,76171181942172913556111519),(56,1085473624813830312),(59,3122240455364105195389349438561857214248787978),(61,9187564022332975931565),(63,846779546028163211),(65,7121289989798824870048),(66,1843375),(69,2268352339660451890939053325606752926706107784534572679193),(71,589328374629683969818312654982),(72,1515673),(73,76171514204269011489194167),(74,623997044361412274516124950697),(75,12550848672),(77,34760233285634986286137366),(79,73450729886136926427553966),(81,6936818046562217574567),(92,129204293943377),(95,15235121320),(96,1071984816231407785),(97,101716571013289),(99,480499473734255572127530993747382554083357),(101,11812593830),(102,130857521504425),(103,5829873742162616893457),(104,7932942225441410826326),(105,846779546229465235),(107,56826413437437686773571757),(108,70729097265498520043225259),(110,302205637590203303947805937684946136309782),(112,8191178615430451511449),(113,703177750965524787600633831443),(114,1765440743427858438),(115,138554908754131),(116,1071982068593205423),(117,37783212016548400826384464),(119,8191178615430451536019),(120,74961998034795331998515350),(122,2454456317570733495200561242562589),(123,1090002517302796458),(125,2535588437306359771240771785031718),(128,337599989490859273826873552690632532172848),(130,9335169527061702738093),(132,1071953480082710663),(135,1670904189016703036),(136,16040591424),(137,842274297670262931),(138,8560298174177856389209),(140,9298249016208954138736),(141,8486529200736185999462),(142,11745353809),(144,1099011914909573335),(148,127558852468911),(149,8929278060856559296542),(151,66801121396443998319747208),(155,2454458798891753094050231674617904),(157,120408201453623),(162,549702203856146279192094564506),(163,846779545692659851),(169,247606446115881701447854997514),(175,1008911880251637793),(178,128655075557482),(192,1121522216330772632),(194,123708749971630),(205,1035925232819159104),(207,11289668611578937106450),(208,136350985945208),(209,873790146729820294),(210,873792345753075846),(211,12483739806),(212,100066967928957),(213,14905419600110310195234),(214,100066162606108),(215,873793445264703622),(219,13087637672),(221,1058448728716075162),(228,7121276479000144109688),(231,284755528881373903497283764246),(232,7195054434899507363926),(233,8781677096569555746984),(237,1090001967412732070),(246,15385147569556775731260),(248,869298094524981417),(250,138554908754137),(252,58639839069350577686372486),(256,1089974476131860638),(259,129204361674891),(261,6973711528656550731867),(262,1053944579064430763),(263,1053937981860438154),(264,16242262243),(265,8633945522390900760714),(269,9298249001915302977622),(270,13872496542763753201720),(277,1085473625686335657),(279,36574175471427282584936465),(282,1094503367748239538),(305,309521584107469916310260129817),(308,129205167063215),(311,1094475876803010707),(313,133053122240658),(314,73148498426726920123383975),(315,9298276032309361516649),(319,968374537145278614),(321,1135030266030686301),(324,16040878255),(325,8892402606353935581350),(335,29319808829438021958082586),(336,13872496541112807530521),(346,1085464828720693278),(351,71937986142083756227543070),(354,9335151511563211866284),(356,74051171000361621958098976),(367,36574286124867378299011097),(386,1062978719843737770),(389,1751935443311968286),(401,1085473625619234989),(402,14020088512500852293692),(403,74054860457265503704383520),(404,36573843403009611417452576),(408,9298276039463032807607),(409,9298248963432396005392),(410,8264979100320718872634),(414,133055739748507),(415,76473376688251951876759690),(420,8043492070650799120522),(421,68917073748282960992862402),(422,125903880405126),(425,15772401839),(429,9039904513996642492566),(436,106114214731921),(441,34714767393885933500583382057903757640672481845282),(443,963865984279191577),(447,15772475614),(451,1827024),(453,309521584107469918509283385369),(456,869289846577012881),(458,125356339462312),(461,14430150806),(462,106115221553213),(463,1121523865061171383),(464,623996742166819328310897877159),(465,623996742166819330510323900585),(466,15503999142),(469,299615645461932312132019552281),(475,76473265980763713637466300),(478,529893651627502740749302292626),(480,3514715),(482,71637525624150771287441438),(483,981902380739747986),(484,1089988771796639890),(485,1089990970819895442),(486,15532703509397612847192),(492,1121529362753708233),(494,9298276039463033012434),(498,9335174030111440445633),(500,9187577558973266985127),(503,12618090910408166268998),(517,103366643761299),(520,15503966383),(525,9187505488733838868674),(526,8191178615430451511443),(534,9187505488733100589209),(539,8191327264457073418378),(543,1139547611231781052),(560,1071987015254663341),(562,9150670557827942441133),(567,12765709898993713258522),(570,9335079443522806939842),(572,136355885498585),(573,76171255940846431783051478),(575,1892577),(577,9335079445721964413122),(579,9335079443521531822237),(594,299616552599090951114170499154),(598,2454451367624149555046293497446417),(600,986391685037899935),(613,102816149790859),(614,10738720918),(618,16242229475),(619,1080994218401956011),(620,15705358563),(622,102266125484090),(623,873796744135131270),(630,783712107270774817),(635,15571149026),(644,127005875364010),(645,1139516820946280621),(647,52896629638821512430960670),(651,13208413754460270772294),(655,9298280542513307263160),(656,1080992019110232232),(657,623996741945458426917663637672),(658,1117024664621293736),(659,1085464278964977830),(667,136904768422005),(682,9335169527061300076717),(683,783705507583762513),(688,284755528844466903997535723546),(689,75264635363083714307678375),(708,132504104607918),(709,869295345208991904),(710,7121289991997780918426),(712,999919527893885067),(723,15369437304),(724,8781519474980711424173),(725,3936217655110472940055403155513522409217073162),(729,73753441132041179422449815),(734,13909408034862643019805),(741,11326751249810657181730),(745,136355885498580),(746,138554908754132),(756,16175055023),(773,12765709898993713274909),(779,14351864145614343323654),(781,14315123789751604543522),(784,15089887040847405711394),(786,3481969),(787,869296445190422700),(789,1035943925054292115),(790,3318037),(792,3547417),(794,3547421),(795,3547423),(796,14499591230488700059682),(798,73148203427459772477292690),(799,1139547611231699154),(801,1071959527396786315),(803,1974431),(804,599230082477750442390086369419),(806,132507124932784),(807,14942313105852063088706),(808,7158165463547197513866),(811,1697925786780926012),(812,711649014735487006),(813,1035908187906162790),(815,3547457),(816,1089951383434608754),(817,6899906540717149864070),(818,1080944184179867760),(819,702641815480746012),(820,15052993570294320398402),(825,1089992620221554834),(826,1053922586415644778),(828,100067102228638),(830,129205167055014),(832,1666466560019677234),(834,3383643),(835,3416411),(840,136355885244595),(845,869298094457725081),(846,614091105974070521880817033383),(848,1135002771730112627),(849,15772434602),(850,3383655),(851,1761455),(852,3481959),(853,1062978719843836077),(854,3383659),(856,3481963),(864,13872496542762007986201),(865,3449203),(868,1139544858761240749),(873,98417968562207),(874,1071985919098577069),(882,1974494),(901,36574175493945280184918033),(906,684627416971264024),(912,1117015867252736089),(917,73450877460088965743984778),(922,8633918497494601515146),(924,1071985919098577071),(929,133602609111123),(931,1058452027854921882),(950,123706736386193),(952,76170628670473784838586524),(954,12886392990),(956,864771402066083904),(957,72542670448848202592682128),(958,117659288272982),(959,981864992377716826),(960,1008886590141939808),(961,4868335436231502411322187054260368),(962,1666430276203339874),(963,133605831188693),(964,133605831123122),(965,16175128798),(966,1715922041670615066),(967,138550009200764),(986,623997044361407791260415492263),(995,6789226075725338370219),(1001,6862891440531216744481),(1026,963850593868234838),(1027,824254399991963786),(1028,9298028310144627245212),(1030,1085473625619144864),(1031,999887088878067851),(1033,1089965679099134066),(1049,7121262964902592872606),(1073,864786795631353905),(1074,15973728337),(1076,9150621011627119288416),(1077,3449209),(1078,3088753),(1079,9150593986187708997784),(1080,68915929924027608517173394),(1081,1117027414004564156),(1082,1121516716155060379),(1084,14430126230),(1085,36574286124865180886564896),(1086,13872496542763753201752),(1087,869297544769151147),(1089,36574286156395326617550880),(1090,123157517418592),(1091,828762948495417479),(1092,123706736386201),(1093,1139516821147566234),(1097,599230082440861446846909923463),(1098,12886425774),(1101,999917328803635350),(1102,36574175493949131160223792),(1103,309521583996834513706558095408),(1104,132502896615594),(1105,131953610440816),(1108,8781695141208057634991),(1109,37782916796574629366071325),(1111,614090803521236669991086063672),(1113,3514721),(1114,1121520015226888345),(1115,1085473625417785504),(1120,8523400167587336020107),(1122,1026944424327389378),(1124,16980418780),(1125,1139534415682822354),(1126,29319845722928921511723030),(1127,3383639),(1128,1661896989761962044),(1132,869298093920985248),(1133,1139516820342284448),(1135,2892119),(1136,3416445),(1138,963876435814391894),(1139,13577348635934797389872),(1140,138551418560636),(1141,16980418748),(1143,1071957328373563527),(1144,8191196629828960985235),(1145,1139547611231617208),(1146,15973753047),(1147,869297544769192109),(1148,103366643826827),(1149,67103315912804819283296390),(1150,842260551895662682),(1151,8781708627814328426662),(1152,999901932284985483),(1153,122060220686486),(1154,1139516821147680944),(1155,10671571094),(1156,1818799),(1157,1085473625686343855),(1160,27808651554922487624187926),(1162,12483674270),(1164,94569275572254),(1165,1135002774078496829),(1166,12886327454),(1167,8265136760400524222620),(1168,95667310641286),(1170,1071959527463968907),(1171,614091106047893552814687125672),(1172,1071962826468614313),(1173,16711983288),(1175,842274297670213779),(1177,1117015867252916313),(1178,132503030710302),(1179,130857655836845),(1180,1974497),(1182,11678351528),(1185,554663333188281714081323483280),(1186,3383667),(1188,76171219038350535755694252),(1189,1139547061408858300),(1191,999919526350160031),(1193,36574286205938771480215602),(1195,9298275992726473170974),(1196,3088755),(1197,343045836670722195707286127110155525357598),(1198,1860050425496748082),(1199,8191327261705877766174),(1200,13651153631026661179442),(1202,129208187412646),(1203,14020088509751603503133),(1206,13577875617014919037032),(1207,130854568714413),(1208,11745444009),(1209,1103514963975757970),(1211,11745444006),(1212,122060489121946),(1214,101167352135815),(1215,1139544860908855483),(1217,1925342),(1218,14899740736),(1220,13577366650333239574576),(1221,1892574),(1222,15503966289),(1224,118209782210714),(1225,1071953480082743435),(1229,8929278100442668883998),(1230,851277098341736614),(1231,999901932284985491),(1233,869298644482113704),(1234,14899658806),(1235,284755528881373903497283764250),(1236,1035929630799093894),(1237,69519986937908557633470598),(1238,8486326530506415587462),(1239,1094477526070509718),(1241,74961702850856956909060248),(1243,1094477526070542490),(1244,869297544030929050),(1245,1013431976714641568),(1248,12987016787981636993041),(1250,999899733328912537),(1251,828762948696793235),(1254,12215238814),(1255,1094498968359362743),(1257,693282995252667918627511648273),(1258,114852565094406983399596124),(1259,1139540462862344379),(1260,1949855),(1263,869298094524833945),(1264,29319845736440270149648410),(1265,999886538719543441),(1266,3023201),(1267,1099011914909311159),(1268,2810231494007347251113360051500642484517011486),(1269,12987052816778924392473),(1270,716157013416132753),(1271,120408201453633),(1272,133602676687006),(1273,1071983717189550255),(1276,1925345),(1280,15503909072),(1281,1433759),(1283,1139516820946133145),(1284,968374536876777610),(1285,828762948696940713),(1286,105564660367424),(1288,12886393006),(1291,7084391993653530525760),(1292,8486331036855090659496),(1293,12987016787981905403921),(1296,16175161566),(1298,999920078253408339),(1299,129758144192687),(1300,14899593322),(1301,869295345343209638),(1302,139100905914526),(1303,999917878961954969),(1304,208),(1307,309521584107542001946609549368),(1309,37783211944479808718872593),(1310,999920078253678731),(1311,1058449279075721355),(1312,8929224051753676882132),(1313,1094477526137757862),(1314,1121502422705299632),(1316,9187347846252058771629),(1317,131407277523112),(1318,136905573728345),(1319,9298280542512233480376),(1320,9150422813659485626426),(1321,1089974476467519658),(1322,247605539200120032794440384522),(1323,842273746773524627),(1324,15101239470),(1325,8966176069101918019757),(1326,1117015863091470423),(1327,1094478076094898330),(1328,1139544862318100653),(1329,869297544769175725),(1330,73450729886136926427529384),(1331,1135043461848514738),(1332,1080992019110232241),(1333,869295345141883040),(1337,8265136760399987286172),(1338,36574286124867380446691360),(1339,1121502422705299616),(1342,1094477525197996179),(1343,7084391984856363483200),(1344,1949911),(1345,999899733261762713),(1346,1080994218402029740),(1347,34155991763778151360233489),(1348,12618090910408166268950),(1350,125359426650286),(1351,101167352037427),(1354,1892511),(1355,34156139337730741036646417),(1359,1071985915810128042),(1360,37783211944479808718897181),(1361,1071958427885191337)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1238583 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6b434a846903d9 0x6440c48037110a 0x15418480010e26 0x13c0d4820502ca) (w 0x273404b80231146 0x2462000c1a70eea 0xc7419082e904be 0x1d3c0a881690dea)) (q (w 0x221c32c402782d6 0xad411d402f925e 0xa4492874c8067 0x14f201bc56d056a) (w 0x97c1ca404781ee 0x31c253404f84b6 0x15e13682d480ab 0xa5a02dc18b063d))) (q (q (w 0x1be1368a43003e 0x7c0e08395052d 0x1d64f2898880e7 0xa43a683c5144d) (w 0x2c60de823e8113 0x196205ac1f712ed 0xa6414a80670212 0x2f611e891c816f)) (q (w 0x2f2076c1c50479 0x1d340fb8775007e 0xca205ec91d0052 0x11642598759082a) (w 0x5444a985b70c1e 0x18544a58229063e 0x1d7c28189e90256 0x1c4c14e821109fe)))) (q (q (q (w 0x1d9c01187630122 0x99c02b87650566 0x246417482d5051a 0x1d6207bc0290e9a) (w 0x102420a875511ea 0xf143a441098e26 0x25142d084c70a72 0x255c08485e10d9e)) (q (w 0xb5413380f70aaa 0xacc3b38091053a 0x246417480570eca 0x1d6207bc0290e9a) (w 0x7dc3a44109894e 0xa43a6891901ee 0x1a4419e860e81ef 0x48e25d8a30823f))) (q (q (w 0x3dc092c5790e91 0x42c237875681ef 0x1a1411b81c50cb2 0x1b42ff87290dc2) (w 0xbbc11280db0762 0x15c4db89cf05ba 0x151414480290e9a 0x15b43b185730ec2)) (q (w 0x69e2bc891c82cb 0x25bc48c41a981ee 0x6a60d480f7123a 0x7dc16a828d0169) (w 0x3dc48e80290e9a 0x102454440f78352 0x3de07b89188353 0x79c0f080bd0471))))) (q (q (q (q (w 0x15e407b82af123a 0x2f607b82af123a 0x25c18c80cb1399 0xa43a680bd0eea) (w 0x3dc0f082c281ef 0x273404881f700c2 0xa43a680bd0eea 0x1e1c22583c680c3)) (q (w 0x1724144860f0b5a 0x3da0d6c2c3057e 0x102c13981ad03c2 0x24403082d905aa) (w 0x25c18a8319139a 0x2f400087690eea 0x174a030c0290e9a 0x3de162894b150a))) (q (q (w 0x6b620a839910f5 0x2f44e686a700c1 0x2414285883280c3 0x1dd44e680010ed2) (w 0x2f603080290e9a 0x6fe004800f0cb1 0x7362e783df0be1 0x111425383ed12bd)) (q (w 0x1aa41e088b309de 0x4ac2d086c50d8e 0x14243a441d58eca 0xe1c0ea41e3817a) (w 0x17cc28081e30ebe 0x9c13380bd00ae 0x756014874d00c2 0x2514500899b0b41)))) (q (q (q (w 0x129c1dc86930eaa 0x11c0ea8403053e 0xde4013860d0b6e 0xd14394875706fa) (w 0x1d943ae848708ea 0x6fc06d82d504ce 0x15c19e84590816 0x734014874d05b2)) (q (w 0x25720eac061017a 0x129c02386930256 0x15c3b28061004e 0x1d3416a8267017a) (w 0x2782013c4590052 0xc741dc874f02e2 0x1ca423e81270eae 0x1c4c2db8605004e))) (q (q (w 0x109421a85ef0eaa 0x1d94030840306ba 0xb6406d80bd00ae 0x75422c80290e9a) (w 0x24740e280b483db 0x3e40938659063a 0x2f403080290e9a 0x1c4c04e80d4816b)) (q (w 0x19641fc8755080e 0x122c013810b0892 0x18141ca80b50e52 0x17c428e835f0b6e) (w 0x1d743af81ed0be6 0x17c02b833d0816 0xa43a682d905aa 0x128c03080bd039a)))))) (q (q (q (q (q (w 0x652013c1d50672 0xc745228127009e 0x17cc21a8129123a 0x128c0ea80270a2a) (w 0xb5405e80610eba 0x9e014874d05b2 0x10bc2f983591461 0x1d7401387590906)) (q (w 0x1d3420581bf00c2 0xdec51840278052 0xd641ab85f280bf 0x17c1a28a31016b) (w 0x102c0df80610eba 0x9c30785cf0c22 0x28b2013c0290e9a 0x17e05e80270a12))) (q (q (w 0x17cc06ac1eb046d 0xbc448c8a2d037a 0x2f4014874d004e 0x6f406a412980c2) (w 0x9c1788919145a 0x35605e80290e9a 0x7562108433015d 0x4ac04d84510ead)) (q (w 0x19f43aa89730c26 0x290c3b280ad047e 0x19c04080290e9a 0x2f414a82670532) (w 0x17bc304850f00c2 0x1d7c094840301aa 0xa5403382cd00be 0x28b448c81bd0532)))) (q (q (q (w 0xa43a6802705e2 0x147a013c0bd00c2 0x184014874d1486 0x175202fc027017a) (w 0x5944b740d584da 0x1da40fa891900ae 0x1d3405e80270b6e 0x1d240de85ef0052)) (q (w 0x17e03080bd00be 0x72c1f480231239 0x24d45344129838a 0x4a43a48509046e) (w 0xd742f280bd00c2 0xad4293412980be 0xa4094850e83db 0x15b401941ef8e92))) (q (q (w 0x18401b85628067 0x4a432c87490bca 0x17e0f780bd00be 0x2f4094c1c512ed) (w 0x24640b285d483df 0x17c429085b70676 0x2f403085770be6 0xb520b2c0270ed2)) (q (w 0x230429041ff92de 0x18540ff80d50676 0x196401380290e9a 0x17c019816503de) (w 0x18402f85f3017a 0x2464030805f0be2 0x9c05880bc804f 0xb6a013c7490af2))))) (q (q (q (q (w 0x9ac019c29700ca 0xa43a6802700bf 0xc92013c0bd00c2 0xa5a058c45f0f1a) (w 0x184019416580ca 0xa43a680bd04d6 0x9ac0b282d28067 0x2c61dc80b082cb)) (q (w 0x1d342bc81ff1231 0xa543a481bd0052 0x15020f7c061017a 0x25c41ca42178ae6) (w 0x1d340f7875d05e2 0x151409b42198052 0x1d7c12087610487 0x1d8c28482370cfa))) (q (q (w 0x1da4133876703da 0x9b43b2821912ae 0xa43a680bd03de 0x11943b141ed804e) (w 0x1b1435484f10a06 0x224116812b0b42 0x6f40e383950ebe 0x8644ab81ed0372)) (q (w 0x99c01387670eba 0x2f40f7826d0eca 0x2263a480290e9a 0x3ee2dc850301f5) (w 0x24742b688ef0179 0xdc48e41ed8046 0xcc0f686590046 0x140c0f6c763006f)))) (q (q (q (w 0xdca10cc0270ece 0x9262a289d507a2 0x9c607b82291295 0x21f41248769120a) (w 0x251431286cf0dc2 0x4ac2d089530d8a 0x1d6c3a287510ec2 0x1d94013876700c2)) (q (w 0x1d3405e808900ae 0x1d8c0f782670052 0x1d22124c219006e 0x1843ae890510e2) (w 0x922019c033037e 0x13a426a874f0d46 0x1d3405e808900ae 0x85c48e42498052))) (q (q (w 0x6c31c80e4842f 0x4dc27885170a8e 0xc3c15282a90d52 0x4ac2d089530d8a) (w 0x92418682170ec2 0xdc3b181ef04ce 0x1d1427484d50432 0x9c3b382870eb6)) (q (w 0x2f404480570eca 0x2f200dc0290e9a 0x78c3af40378a12 0xcc16a401b8036) (w 0x15c3b2801b12ae 0x1d3405e8089004e 0x3960d380338052 0x85c07282710475))))))) (q (q (q (q (q (q (w 0xcc48e803709aa 0x1d9400d89570af6 0x2f4044802700ae 0x6e0f680290e9a) (w 0xa5c00f80650cb1 0x1d3401d82d1052a 0x6c05e80610052 0xa540668394804f)) (q (w 0x9ac16b4033838a 0x1d740198659006f 0x7dc09280bd00c2 0xa43a6891d0406) (w 0x2f2019c0270036 0x9c014874d006e 0x12bc2018108806f 0x184430a85f308b2))) (q (q (w 0x14b42a185450ed2 0x1b1436386b11166 0x49400d81f300c2 0x22429b85a08113) (w 0x1d34102876100c2 0x2263b1801b0052 0x140c155827112b5 0x1bd40b680890ece)) (q (w 0xe5449a82530ec6 0x71414a823d04ce 0x1d7c09580370cb2 0xbc38980331152) (w 0x49405e80610eba 0x1d9410181f70e9e 0x1d3448e82050422 0x8f2017c01b0052)))) (q (q (q (w 0x148c4a44033837a 0x18401f8294806f 0xbc16581f7017a 0x6c014874d123a) (w 0xfe0e38294805f 0xa5c0e380490469 0x814017826d1486 0xa43a6891d0406)) (q (w 0xbe00d80bd00c2 0xa43a6802705ad 0x24640de8748804f 0x6c05e80270442) (w 0x9e05e8061052a 0xe540fb87470425 0xb4401780610eba 0xa43a680270036))) (q (q (w 0x1d7443880b68113 0x6fc017812500c2 0x9ac32c80890382 0xa43a680bd004e) (w 0x70c1ca40278e92 0x1d22017c2970532 0x1d3400d80270406 0x1d0c300401b8052)) (q (w 0x7d42f94027888a 0x7a409740618bde 0x2260c883210982 0x1c5205bc10f0b41) (w 0x1c392800d0022 0x1c33a40cd8e4a 0x3964228011001a 0x692084c1f70815))))) (q (q (q (q (w 0x299a087c011000e 0x49615982af017e 0x1e4a095c2610635 0x242c49e412f8052) (w 0x4ae18d825d0256 0x6942b5828b1279 0x5b600680070346 0x6dc2ec85a70022)) (q (w 0x17ba0d3c12b05ee 0x181c2f741bf8b92 0x984095856b0b26 0x5b2095c1a70a32) (w 0x13942ac8011036e 0xb520b6c12b057a 0xbb430641a785da 0xaf4038893c8383))) (q (q (w 0x179c53041e38256 0xbdc12e812b0b26 0x122a0f4c16d03c6 0x8040a2887502f2) (w 0x4bc2cc85cf06f2 0xf943068611063e 0xacc0f486130ada 0x97449c812b057a)) (q (w 0x5b40f182f7087e 0x1e0422e877e8257 0x1c3c0416d8cce 0x1bc20f1c00d0022) (w 0x1f520b4c16902ce 0x7a638d874d010e 0x5660ac815d0e0d 0x78a00ac00d0029)))) (q (q (q (w 0x1c32d41e3906a 0x7b6421800d0022 0xa520f7c0111025 0xc0c00d41f38566) (w 0x84e12b831e8403 0x85e16a828d0471 0xcb4195833707b9 0xba40fe80568433)) (q (w 0x7fe10181fe846b 0x12a20cfc5cb033d 0x59c550424988b6 0xa1650182008503) (w 0x17c2145c5110bdd 0x1e241e342a58866 0x1a1c01342a78b6a 0x25bc17d402791c2))) (q (q (w 0xa261448a668553 0x53a124c3990491 0x95c02d42b58102 0xaf62b9823c80b7) (w 0x13ea15fc5c90c1d 0x2712160c9650422 0x87c54f42c382a2 0xb86501875485a7)) (q (w 0x29a2173c69d0a4d 0x6fe47981bf06ba 0xa6a17fc5cf1481 0x44003800d0346) (w 0xbf2187c395036e 0xc5616b82db0442 0x1a02194c22305b1 0x100c34485f10d86)))))) (q (q (q (q (q (w 0x37c1dc89e1088a 0x2f418487cc865b 0x87c4dc40018002 0x101442c40bd94c6) (w 0xcbe25484a70732 0x31e23480c71435 0x17bc1ef835d0871 0x93411d43458be2)) (q (w 0x94c019424d83ee 0x6dc006810e8067 0xd1e178800c821f 0xd3e30982090a79) (w 0xb521a8c4a11239 0x21240f740d981b2 0xca6178832883df 0x183c16b869108a9))) (q (q (w 0xd5623e82f301fa 0x1c00681a30529 0x9b4194894a86af 0xca647582d7072a) (w 0xd041a1848b1191 0x6c417883288683 0x216c22d882e8653 0x1c3c22d87048687)) (q (w 0xd7e28885f286b3 0x28621b2c1fd05b1 0x14086436b872a 0xbbc1b2436d8006) (w 0x1c008801486cb 0xd5e1ca8356802b 0xb5447c897d0349 0xdce06a85f086df)))) (q (q (q (w 0x3400380110ccd 0x1c008866486eb 0x116c416437b801a 0x55c399437d90aa) (w 0xe0e10f810e8703 0x9841ca438783d6 0xe9e17688eb01ee 0x43a1d4c2f70209)) (q (w 0xeb616b82db05d2 0xece1ca8011054d 0x1f7c3f1821d0fcd 0x55c0b086f2843b) (w 0x126c24f83b2876b 0x441ab43b3817e 0x33c37a4357836e 0x77c14c40cf876a))) (q (q (w 0x5fc04b812e876b 0x8c00c43bf939a 0x63c16982648783 0xb4e309831d0636) (w 0xd5a1e1c3bf06a1 0x128402043c585ee 0xcb2020c3510932 0x69c13887ab04ce)) (q (w 0x1d24396879d00ae 0x87c0a884a1025e 0x8a4308845905a6 0x63c020831b04ca) (w 0x281c1a083c5063a 0xd441e182b10932 0x24ca020c49d0f36 0x99c3698561065a))))) (q (q (q (q (w 0x24bc1b780df08ba 0x1d24396879d145a 0x126424e812f0f32 0x281c0208369019e) (w 0x12841a883c30562 0xf043cf849d0f36 0x1c72020c3510942 0x1c4a067c16302ba)) (q (w 0x1dfa169c16302e2 0xcb6008800d000e 0xcb21a8c84706f5 0x10543f3432d9056) (w 0xe5408781a686d3 0x50c1da437b91d6 0xed6157831d0636 0x1bca00ac7090029))) (q (q (w 0x5a60b4871102de 0x1c6a1e1c49d0fa9 0x11a43a0436986d2 0x290c04943c590be) (w 0xf1e15781df03d6 0xf3e0b0816f0e25 0xf3c37a815d0de1 0xf3e15788b682bb)) (q (w 0xf460bc80f30b19 0x4c409983e700f9 0xf4e2d383948263 0x29f44e785350e55) (w 0x2bc005862b00ca 0x1bc30a82970386 0x296a0e1c26d1486 0xe5409243d585d2)))) (q (q (q (w 0xe460c5839087af 0x13621d0c3a11455 0xacc19883db89ea 0xf761368297135e) (w 0x28021efc0290fcd 0xdaa1f2c4f70a4a 0xdae159892b00f6 0x148419d835d149d)) (q (w 0x210a1f3c2b30126 0x6841ca806310fa 0xabc04a43ed86a2 0x166444d83b6812b) (w 0x26b21dbc55904ba 0xeda1fac395000e 0x3c448183f505ee 0x3c630a85690256))) (q (q (w 0xdb6093844b06d9 0xe12162c6c90589 0xe16001843710de 0x1f7c3f1822f0df9) (w 0xcd43eb43b78fce 0x11e41ad85d2866b 0xc7c1b681a486b7 0x77c1ca436d93ae)) (q (w 0x23ac48282970532 0xabc1fa43f785da 0x88c036836c87eb 0x15c4e782d7043e) (w 0x1b6176826d046a 0x10a1b6c22904c9 0x1c3213aca1904ea 0x13d4533418f831e)))))))) (q (q (q (q (q (q (q (w 0xff61368a430c2a 0xffe51e86730b21 0xfda1bac73d06e9 0xbb418e839f018a) (w 0xe6439f440d8562 0xedc38d440f8de6 0x8640d783d6876f 0x8661a682af0566)) (q (w 0x1f9c39885b904c5 0xa438d87e90fca 0xb7a1ebc0290fa6 0xb7e06681a100c6) (w 0xd9213fc0ab04fd 0xefc508436581f2 0xc2e014830a877f 0x46a0e8c00f03a1))) (q (q (w 0xfac068411b9086 0x104e2bb88a881a3 0xf42076c61301d9 0x4ac1d443d185ea) (w 0x5de0bb880e8753 0x222033c06701a5 0x15dc4f940898576 0xaee309823c81a7)) (q (w 0x249a04ac12b0129 0x67452a44198c9a 0x54e0ce8152883f 0x6b20b3c16704c5) (w 0x5144e6416f82de 0x24e1598092828b 0x22a0cec92b0f69 0x4c0e8408b8052)))) (q (q (q (w 0xb5427283948027 0x15144b341ad8a72 0xd443c7806306ea 0x2840d241d181ca) (w 0x89c1324263814e 0xbac0778131063e 0x3be15882af01e6 0x2ac083889301a1)) (q (w 0x108e111810e844f 0x5b440289a70cc1 0x40c06d84a311fa 0x1f8c54b86fc82db) (w 0x109e2818a86884b 0x233c34289450115 0x1f5c19a89eb0d26 0x1f943b987e70e36))) (q (q (w 0x1f843ea87d10fbe 0xcd625187210052 0xa6c153853507b5 0xb5c09f810701fe) (w 0x4fe176826d00ae 0x162a1edc21f041d 0xcf4200425f84be 0x2ac1ad860f1322)) (q (w 0xe1447d433d85da 0xb5c01d833f01fe 0xcf413689af00ae 0x4c05582ed0c2a) (w 0xfda009c17f07d6 0xcf617688eb07ea 0x1e2c19e81b101e1 0x167a078c2ed11d6))))) (q (q (q (q (w 0x21ac1f785dd09d6 0x1b8437388cf128a 0xabc482433d8772 0x4940e18a64867f) (w 0x18542b7826d07aa 0x88c1d3833e8387 0x23ac44582d70846 0x26a19fc2ed1296)) (q (w 0x1894473409b8992 0x1f5c22f873086b7 0xe9e01484dc870b 0xbd40d043d5855e) (w 0xfd617481a087df 0x2902214c2e903dd 0x68c0f9434b8696 0xf4c003800d0022))) (q (q (w 0x24ac2ec83c7036e 0x24a0dbc2250566 0x87c092409383d6 0x27a1e3c26d00ae) (w 0xba4092409f87fa 0x87c1bd412584da 0x10ae1768057063e 0x99c09b84fb0f49)) (q (w 0x1e9c2dc8545052a 0x7ac3d587a90f5a 0x90412888e903be 0x6209bc211055e) (w 0x2a3c05b44339212 0x16e42a284c90372 0x1ebc3d2843581f6 0x1eac3d487ad0f4e)))) (q (q (q (w 0xa541658236886f 0x63417d8437037a 0xc6c16e81b10866 0x4de4c582af026e) (w 0x10ce473886d10f9 0x2c221dc65710f9 0x2e42c340b181be 0x1b5c46786250352)) (q (w 0x140c043887d0d9e 0x1c5c3d287490812 0x16e4444837f030e 0x1ea400c87ad0f36) (w 0x90412888e90f56 0x116c0e740b9826e 0x640de82bc887b 0x1cb4058879c857b))) (q (q (w 0x23fa058c7ab0f5e 0x2c221fc1bd0ae6 0x1eb43cd874908f6 0x6340c382fb087e) (w 0x4dc0d884d5057a 0xabc05c831b05ba 0x1f6205cc13706fe 0xb7c0f14137866a)) (q (w 0xa409b42bd853a 0xb7e5018018826f 0xcb40e884050679 0x46c3be806303de) (w 0x92c1ca88350496 0xcf63e382d4866b 0xe6403a4335866a 0x2164429870d065e)))))) (q (q (q (q (q (w 0x1d641f882510be 0x1f5c3ea80f50fc9 0x6c19a87d90e62 0x95c14180750052) (w 0x3d618c81510482 0xa5a119c2330719 0x8cc0b28295077a 0x1a5c43583ed0467)) (q (w 0x210a197c721094e 0x213442488470486 0x90e133839500ba 0x904197837d0466) (w 0x15142dc84328467 0x20f441d8839106e 0x1c84119832f9082 0x15143f142338482))) (q (q (w 0xcd621287e10fd2 0x90419782330052 0x14c38642338e42 0x20fc42f885910a6) (w 0x3d40c487210466 0x904125831904ae 0x35c09b405382a2 0xa0c15e8151050e)) (q (w 0x213a07ac2b102a2 0x46425688510b72 0x33208cca750666 0x4de031835102de) (w 0x178c13b85b90055 0xe6434b887b10d6 0x4641ac83431382 0xee426484a48057)))) (q (q (q (w 0x20e441b88290b72 0x210440c883d1076 0x116c466402b8056 0x1c9c41883b9010e) (w 0x20fc412885f0ece 0x3d40c5802b10ba 0xc6c14e82b10e42 0x2e40a882df00a6)) (q (w 0x80c328402b8032 0x41c25889790462 0x5440ca8029066a 0x2112029c241065e) (w 0xb5c07ac3950486 0x14c014833501fa 0x9040a88721065e 0x742029c2570496))) (q (q (w 0xc6c125869511c2 0x2704387411993be 0x12ac207846910b6 0xc6c12b8119094e) (w 0xe64075411993be 0x1c0c2a2850308d2 0x208440f881d0e6e 0x464202821b104e)) (q (w 0x78c4ef831b04ae 0x14c00c831b0496 0xc6c01580b902a2 0x62452e40538032) (w 0x1d42a283c5152e 0x217c42c88530e1a 0x95c029883f104a 0x640a8831b0482))))) (q (q (q (q (w 0x4dc384810e80a7 0xf5c06b84b100eb 0x1d2075c29d032a 0xedc07e82d903ee) (w 0x1d614e80eb0052 0x1e3c066816706e9 0xf5c06b80eb80c6 0x1d40c582b1053a)) (q (w 0xb5203ac2b10632 0x254c3ec826703ee 0x16e443484c90052 0x20f441d8839106e) (w 0xa7403a81e31082 0x68406b83de80eb 0xac029831900ea 0x13fa015c0190172))) (q (q (w 0xac029c1c70aee 0x6b2015c0190422 0x1f6203ac573040a 0x1f8c3ef86fd084e) (w 0x10143ec40d78052 0xd4c01540fd8faa 0x9041ad402b8032 0x102443e831b0dae)) (q (w 0x1c5c2dc80250a8a 0x1e9c3d7879b0f4a 0x4663d587a90f5a 0x7141188165015d) (w 0x3d409bc295052e 0x9418d804d0482 0x6440c380b90232 0xe5409b40f58056)))) (q (q (q (w 0x94425831b009a 0x64405c811901ea 0x25b207ac02b030e 0x1b5c08cc5790c4a) (w 0x15142dc850310fa 0x1f943f187df14a2 0xa43f087d50fd2 0x64407a812f07be)) (q (w 0x15c436a40f58056 0x13403a413784ca 0x4de012831b026e 0x1d603a824b04d1) (w 0x233c544847b0fad 0x10242dc887d0d9e 0x1f943f187df03d2 0x1f9c38d87d50fd2))) (q (q (w 0xd4c097416589aa 0x135407a8137035b 0xac0c981870172 0x31c398402b9316) (w 0x1f443b987d90dfa 0x1fa43f287e30fb6 0x151445540f58052 0x1e3c2028aa0826f)) (q (w 0x78c1ba877d00c6 0x86e16e82eb05d2 0x1f643988405026d 0x1f843ea87e90fc6) (w 0xe9a09bc1510052 0x54410d813705ea 0x63c52e413785ba 0x1bac45988ab1436))))))) (q (q (q (q (q (q (w 0x5441e287410c06 0x15141f7885f107e 0x209442f885910a6 0x2a8209bc2dd026e) (w 0x1f6439884050b72 0x86c3ea87e90fca 0x1ce20c7c2dd0052 0x5440c7421b8ae6)) (q (w 0x5960148164831f 0xf7c0c7818902f2 0x104426a81370436 0x4de01580b90032) (w 0x1b9c435887d03d9 0x3342a284090bfe 0x1df4031878f06a2 0x63e16e82e901ca))) (q (q (w 0x151452885b90875 0x1fa43f287e30fbe 0x63c01487e10faa 0xfd41ef423385ba) (w 0x86c49e42338466 0x1354119816505d2 0x8ce4d1812e82cb 0x6440c3816501a6)) (q (w 0x2e40158317026e 0x186c15681668057 0x1e843b5879f0b72 0x2e617182e50f56) (w 0x1064326846103a5 0x8ac069c2590ada 0x28ec18580b8826f 0x1be438b872d0b72)))) (q (q (q (w 0x4dc3d587af0f3e 0xc3414381390306 0x5fc48583c082cb 0x5943d642438562) (w 0x4de1218179026e 0x8ac09b80d30781 0x34e01582430e42 0x4de01483d70fb1)) (q (w 0x34e015878b01a5 0x1c5c39685b90501 0x5963d587af0f3e 0x15b4326892900d1) (w 0x90c0b287ac8487 0xc5c16e802b0e42 0xf02132c0d305d6 0x99418b817f0486))) (q (q (w 0x1062069c0d30056 0x17a40974037806e 0x8a069c02b01a6 0xac0698243830e) (w 0x72407581e28057 0x92c128831d053a 0x86c0c783f481a7 0x135412880d304cb)) (q (w 0x78c07581a081a7 0xc84174829d055e 0xf32069c0d3063e 0x18c08d86e7080a) (w 0xd440f181d10342 0x134128821b11ca 0x34c1588321063a 0x76a069c01909aa))))) (q (q (q (q (w 0x3ae1bf81c70aee 0x1d41a8889f01c9 0x92c0cd872111d2 0xa740f381c90482) (w 0xbac18e831f0d36 0xc3407584d501a6 0xe9a069c0190056 0xf7a0e8c24b04a2)) (q (w 0x3d6390825701ea 0x3d415882fb0639 0xac409b40f58496 0x3d607a8321053a) (w 0xc7c19082f507a9 0x34c07a813783a2 0xc92069c02b0032 0x94470831d05ba))) (q (q (w 0x21f44a784590da2 0x16e420487711376 0x1e6c3d28717030a 0x1eac3d487ad0f5e) (w 0x3d601580d31366 0xd443be8409113d 0x66c07288e9019a 0xc7403a829d0392)) (q (w 0x92c1288241061a 0x3d4128826500eb 0x3d64c5802b09aa 0x10c43a4834b0161) (w 0x8cc12f80890f06 0x1e643d187ad14b2 0xac418e82dd01a6 0x234447340898056)))) (q (q (q (w 0x46c10d80e50a8a 0xd4416e824109aa 0x18c075822504a2 0x23a4044825107ea) (w 0xac418e822511ca 0x3ba044c02b01ea 0x79c49e802504b6 0x3ac26a80748163)) (q (w 0xbac18e869b0162 0x1d6069802b0112 0x684075821b031d 0xac4157862700b2) (w 0x1d418f832105d2 0x74409740598056 0x25ba044c05900eb 0x4bc1ea80b18af2))) (q (q (w 0x224190831f00b2 0x8cc04140598056 0xb9a038c3cf00e2 0xc7c097822d0442) (w 0x1c40da825d101a 0x2862015c02b00b2 0x70c01283a307fa 0x1661368889030e)) (q (w 0x20e18e83c7063d 0x20c092809f0641 0x9b4144801900b2 0x16f439840598c2a) (w 0xedc281818b0bc6 0x1fa43f187d90fbe 0x4ba041c7e702a2 0x16601580591212)))))) (q (q (q (q (q (w 0x2362044c3970c9d 0x1364198409f85ea 0xda075ca2101a7 0x3062b689490182) (w 0x15b4060846108c9 0x2884075812f04b2 0x1643c5802b00b2 0xd413e81528057)) (q (w 0x14b42ff85df03b2 0x238443584f10a56 0x1adc35c86a50d5a 0x13242dc85830d6a) (w 0x1eac3d385030a8a 0x1e843d687af0f4a 0x16616382410f52 0x92060c39d086d))) (q (q (w 0x16400c80c10042 0x299a012c9830056 0x260c069405989b2 0x7140684025804a) (w 0x34e05580210532 0x2da012c9090049 0x9d205bc5b90992 0x744060804303be)) (q (w 0x10d43ef4043804a 0xa43f287e30fc2 0xa43f440c185ba 0x3bc06083de81df) (w 0x10e02180250636 0x107a03ac02500e9 0x239c01ac1d7006a 0x1894278852b0a5a)))) (q (q (q (w 0x1b5c13c86a50d5a 0x85410e89530d9e 0x140c2a284c9146e 0x1f843ef84dd0b72) (w 0x1fa43f287e30fb6 0xabc14e80250052 0x10e01283df0086 0xe12060c1bd0195)) (q (w 0x17fc30185b70242 0x32c08c86e88197 0xb7406084dd05ea 0x10c26c81d10636) (w 0x1fa43f085450a06 0xac012812f0052 0x3be01487de8183 0x1ea2060c0250182))) (q (q (w 0x20a060c0c11212 0xfea041c7d906d2 0x1f5c30583b10b66 0x21ac2ef85b70242) (w 0x100c35a86b90d0a 0x140c14e889f11ce 0x11ac2fe40f58a8a 0xe4c04441198b82)) (q (w 0x37c1b184468113 0x105c09086690fae 0x177c2f185b70bf2 0x1ad435c868510d6) (w 0x6ac31080890b02 0x1f443ed854505c6 0x1d3407a82450ee6 0x1cc408c80cb030e))))) (q (q (q (q (w 0x20c0c9818d0dfa 0x1c6c2a28503053a 0xabc26e82150562 0xb7417a80ca8107) (w 0x13640158083063e 0x13742a280750086 0x10e01280c1055e 0x1bf412280890355)) (q (w 0x10543ec84c50326 0xe3c2e085c30806 0x160c2c085df0bc6 0x1ba4373862510d6) (w 0x137438d82150086 0x943ed87d10ee6 0x30415782b1053a 0x10e01485450a06))) (q (q (w 0x9402180290fc1 0x10c35387ae8087 0x10e01280ef0056 0x9402180290fc5) (w 0x10c48487ac8087 0xc6a012c025035a 0xf92021c2f50496 0x84427b83a503ca)) (q (w 0x1d6015802506fe 0x299c05f82350431 0xe841fe80ad014a 0xdfc30a826d07ba) (w 0x9403a8083825e 0x9601284110056 0x16e420a80b91475 0x1be43cf87170616)))) (q (q (q (w 0xa1c0bf872d0f56 0xf043d78139061a 0xf0203ac0250486 0x1d603a818d02f2) (w 0x1d40c981830781 0x1d4406807080eb 0x1c63d6812f004a 0x9403880eb025d)) (q (w 0x17a401580710106 0xd42964025804a 0x1a9435684f10a56 0x178c44e85bb0d9e) (w 0x1c5c133840912a6 0x108c14e82b1034e 0x6c410a8a630a86 0x3dc4a582710992))) (q (q (w 0xbb447582c70f4e 0x1ea428187ab0f42 0x943cd89830f5a 0x47c200402b8f4a) (w 0x298c21181a7051e 0x3dc4a582710362 0x15c417688eb067e 0xae012802b0c2a)) (q (w 0x1b40c38013027d 0x273c0d8832b0856 0xec4c184d9041e 0x1854136805705ae) (w 0x4e01282ed0056 0xbb4115810506f5 0x29c078813e8057 0xcac31581a500da))))))))) (q (q (q (q (q (q (q (q (w 0xb5c2da803b041e 0x9b402b842b09b2 0x8ac0158a210c2a 0x242401282ed0026) (w 0xae5058a188027 0x4e4848013025d 0x1df40d0840503c5 0x1b607e87e6806b)) (q (w 0x10aa009c98b0025 0xc7c18e8271055e 0x11a402a407185da 0x1d60b089c080ab) (w 0xcf2041c1f7021d 0xb4c3a74089872a 0xaac45740a5819e 0x2e638b84a30f2a))) (q (q (w 0x200c3ff80550e65 0x1fac3fa87770ffa 0x15448d816480ab 0x247425180b902ee) (w 0x1540a8814a80ab 0x156490891d0206 0x30625187210026 0x9ac00989c71239)) (q (w 0x3fc20e40c18182 0x1540508a568197 0x3044d48013123a 0x128c3908013112a) (w 0x3cc0b640c19212 0x444432888281d7 0x1ffc28185b901df 0x5c438a40f19006)))) (q (q (q (w 0x5440a5810314fe 0x54405280cb014a 0x1f3c0b8871a8197 0xb5c0fe82fc81eb) (w 0x9b40818177136e 0x2844d489ae81fb 0x247407e892104de 0x2e606080130172)) (q (w 0x26ba07ec26d0511 0x2e2082c26d1356 0x2e6060861501fa 0x2e400989091129) (w 0x9fc13580548173 0x4c38b891d082a 0x32c07740558172 0x1ffc20a85030b72))) (q (q (w 0x1c743fc87fd1006 0x154069801b0606 0x247202ac0b90026 0x9b407e89ad0156) (w 0x2e400980550c2a 0x1eaa02ac909025e 0x1dac3cb87a9018e 0x1be439687af0f42)) (q (w 0x40c0a489ed02ea 0x44c49040b9923a 0x247404c80910172 0x30607887f88173) (w 0x302063ca030035 0xa143fe40c1850a 0x240433240c18182 0xc0c00d80990226))))) (q (q (q (q (w 0x2e2065c0910ffa 0x30600980550182 0x1ccc10180f90079 0x57c18181570ef2) (w 0x128c49782c30036 0x4c05c80c10122 0x2404490403d80aa 0x247404c8091125e)) (q (w 0xc0c51787ee8173 0x101405c8a030036 0x154009803d0806 0x2e60be88f0807b) (w 0x3f408280991239 0x154009803d0c2a 0x91c06b403d825e 0x242401e40558dfa))) (q (q (w 0x3060098794807b 0xfc40818a250f39 0x34e04088070352 0x53c4f780ff01d5) (w 0x1164068879b01a6 0x1b6446788b313d6 0x5c415585e30d9e 0x1eac009891d0e2e)) (q (w 0x34e06087a50a06 0x35e4318a870df1 0x5f4490810301c1 0x35a05cc91d0172) (w 0x34c05c86f902e6 0x3043d285030026 0x2e406889328173 0x2e6009891d0946)))) (q (q (q (w 0x279c153860908a5 0x30602282d709b2 0x9fc05089210206 0x247405c826d020a) (w 0xb6205cc03d0026 0x11740e740d1868e 0xa14009898481a7 0x4741d540b98172)) (q (w 0xa43ef871b0556 0x15206bc3030036 0x128c06b809913c6 0x1f3c181801b112a) (w 0x15600980290172 0x278c37e82470201 0xda403680991322 0xc0c00d80290946))) (q (q (w 0x15416180f480db 0x1f3c181801b00da 0x15601480130172 0xa4c0cc8253046d) (w 0xb6c0a580d105e6 0x3c101810303f2 0x1b642380a10cca 0x1b4480899f0cc9)) (q (w 0xc0c3d4801b0196 0xa402a87fd0fc6 0xf601e84a30026 0x3202ac26d0181) (w 0x152036c0d103fa 0x9ac0d240558016 0x1d3a05cc2d905ae 0x9ac16d40c18702)))))) (q (q (q (q (q (w 0x58c39440cb840a 0x1eb2060c0c102d6 0xf63728909007a 0x954068c1bd0471) (w 0x2c32440d78ada 0x2e2070c9790172 0x79c041407f80fe 0x21e2041c23d047e)) (q (w 0x16002839b0796 0x43a05cc00b07fd 0x1a843d540eb84ba 0x3fc081866481df) (w 0x1c8c0ac875881e3 0x5543ac40f582ba 0x30606087f30e76 0x3d207ec33914e5))) (q (q (w 0x1cd2080c1510426 0xd9400641058016 0x3ae13080ea8223 0xc3c0de8aa30531) (w 0xa4c11f41138c26 0x1cc00880ae8233 0x24ac1ca829703e6 0x46159807b012a)) (q (w 0x2ba039c2ed036d 0x4a03dc0030016 0x32403e411b873e 0xe409a813307c6) (w 0x2e07c800b05b2 0x6ba012c8b50049 0xd9417781090252 0x20c14c403983ee)))) (q (q (q (w 0x6f4506407d8c26 0x1fb43fb803900fa 0x1dd448e80290f9e 0x7fc1a482da8193) (w 0x283430981f70072 0x1fb401487cf0526 0xe63ba891d037a 0x1a4c26489450b49)) (q (w 0x1ffc50d87fb0772 0x15c37f834f04ce 0x93411481ff0ffa 0x132c08988a112de) (w 0xa43e787f70406 0x1fbc3098775123a 0x324399845d093a 0x136449b810880af))) (q (q (w 0x1ffc1d889cf141a 0x21c20380d3053e 0x9ac14b80910e3a 0x30406f80570346) (w 0x1fe401c80c90e66 0x1fb40e281c7037a 0x24743a780290f9e 0x12743f786130eea)) (q (w 0x1d201cc7f30fe2 0x1ff437f83f111be 0x95412983b9080e 0xaec3ff8a170e3a) (w 0x137c1368119110e 0xa43e787ed051e 0x184c3ba891d0e9e 0x15e040849d0fde))))) (q (q (q (q (w 0x1f3c48e86130105 0x15c14a87f70052 0x24743ba807d0fe2 0x190c3fb80290f9e) (w 0x247401487cf0072 0x124c24c87f30c26 0x244201cc91d1212 0x280c01c4057949a)) (q (w 0xbf409684528073 0x9b426c8055054e 0x9ec0cf405594be 0x1d601485a50b3e) (w 0x1b0201cc0390f29 0x89c14c40838b72 0x2a407f849f00de 0x34003808e80df))) (q (q (w 0x83405c820e800f 0x23e1008038801b 0x6f415d40a98c8e 0x102404383f08183) (w 0x184c074823c810f 0x3a615781f08193 0x13407480890635 0x16e175805a8113)) (q (w 0x3e60fb824b0475 0x1ee43cd830905c1 0x4660c880408227 0x12fc30785cf1189) (w 0x47e2db816e823b 0x48614581f506bd 0xe0a092c57113b1 0x4a618f831d03ce)))) (q (q (q (w 0x101c25588df1511 0x120c25c8360825b 0xb9430d41338976 0x6f41a8413585c6) (w 0x204403f40b18162 0xd4203fc0b1038a 0x222084c1bd0212 0x424332803b0146)) (q (w 0x2c403f80f1011e 0x25da01dc847038a 0xba41a8407f8406 0x8944ce40a3855e) (w 0x241a058c03b06a2 0x23c05880c3059e 0x28e01d82990146 0x1f2058c03b12ed))) (q (q (w 0x53a03ec03b108e 0x2c414d807d05a2 0x74a03ec03b011e 0x4c30980e901f2) (w 0xa6c1358871148a 0x211c40880a300fa 0x98c047403b8076 0xec40880b10406)) (q (w 0x12426c89ce8077 0x80c1028a43038e 0xec49480068093 0x2c40fb88471022) (w 0x33c3f940078af2 0x29dc0db83208077 0x184c0e9407d8566 0x7dc17482168147))))))) (q (q (q (q (q (q (w 0x136309804d0496 0x184c02689290029 0x83c52482728163 0x30e16c82d707b6) (w 0xbcc16c81790251 0x8240a340cf81e6 0x108415280ae81e3 0xcec1ae83728213)) (q (w 0x4fe13680610a42 0x35c293824f0729 0x198c064808e828f 0x526135834d0526) (w 0x5260a489090cc5 0x52204ac09506d5 0x10e20a4c6631406 0x126407e41538926))) (q (q (w 0x135c0cb81310c22 0x54c19c842f0096 0x17cc2f7806107c2 0x7dc01981eb04aa) (w 0x23bc1c182cb05a2 0x9b433e80ed0192 0x274053829304d6 0x24ac3098149015a)) (q (w 0x49c3084033851e 0x24143bd836d032a 0x12e178812b017a 0x30c53b804f1285) (w 0x9ac13682ed120a 0x49e027832081db 0x1c8c3ac815b0075 0x54407a8127014a)))) (q (q (q (w 0x13c2ab812c8077 0x64482879d0f52 0x247424c8011014b 0x1e7c38b87ab0f36) (w 0xcc056808104da 0x27449584930076 0xce1478149014e 0x3d622981cd0c79)) (q (w 0x11e1a28605008d 0xb4402382ff0c1d 0x9b407680f5059a 0x18542bc801904d6) (w 0x29c13680111256 0x524056809d051e 0x524053808f0066 0x524053808e808f))) (q (q (w 0x8dc165831a81db 0x2943cd40f590e2 0x3d43cf87170f56 0x3b4008892b0076) (w 0x204135826d008e 0xa3c05380090526 0x11e0a480ad013a 0xe0c30881eb0265)) (q (w 0x185444580c30a62 0x35422f8056814b 0xee406f80a50f5e 0x74040879d021a) (w 0x1eac52c801b0066 0x1cb4056879b04da 0x29c0398a77031a 0x24023892b01ea))))) (q (q (q (q (w 0x9ac14782930292 0x24c23f813e803b 0xcc00e88cb04da 0x29641e4809d0022) (w 0x11c49580f5014e 0x9b414782930012 0x461358149015a 0x17c4396840301b9)) (q (w 0x1ebc06a82cd05d6 0xf2400889050636 0x6c52c87ab0f36 0x2b4053808104da) (w 0x11c49580f50066 0xa3c14981490012 0x524053808f04d6 0x4610181468013))) (q (q (w 0x2ba00ec12b011d 0x23a019c41b085a 0x9b400e8121012a 0x24147892b0022) (w 0x1e72008c6470526 0x1e6c3d387a50136 0xddc3cf401d8f56 0x126c07040478e2e)) (q (w 0x204133801c80af 0x2ac149800900fe 0x2a343cf401d84da 0x1e8c38b879b080e) (w 0x264055800f003a 0xe94149800900fe 0x7613682110526 0x11c0b8820b039d)))) (q (q (q (w 0x1ce38b879b0f3e 0x3c43d5879d13f2 0x6dc035407f8f2a 0x81c078807f1116) (w 0x204136801d0412 0x2ac0088293051e 0x7600481030132 0x2ac00e849b0171)) (q (w 0x2a00ec00904da 0x4242f8400b8912 0x39c1fc80ae80d7 0x124c03581d5116a) (w 0x3d400880030032 0x24007892b003a 0xa3c136826b0526 0x17cc525861480d7))) (q (q (w 0x1844062811901fa 0x4441b6810b032a 0xc74482892b00da 0x2c0ca406d85da) (w 0x7ac1cf840d0066 0x3c001806d0362 0xbb418e89051256 0x120c23983d88017)) (q (w 0x75445a811d015e 0x2414027800b0926 0x9b407a806b05da 0x3c001829304d6) (w 0x24ac00e80110012 0x740478003851e 0xadc28c80608013 0xa64017819c8017)))))) (q (q (q (q (q (w 0x9b41ca82b70016 0xae40c0400b8012 0x13b43cf400f9256 0xbe0a080bc8023) (w 0xce02683230031 0x22a030c04d0781 0x25fc3ce879b08b2 0x12744678685128a)) (q (w 0x254c36785b70932 0x105426485030bc6 0x1c5c3d487a70f4a 0x1e7c3b587ab0f2e) (w 0x84427f80410f5a 0xa7414682b30aaa 0x1341338613050e 0x252a035c26d0752))) (q (q (w 0x298c114804f0096 0x6d40d8826d00d6 0x12e026804105d2 0xee4041895912c1) (w 0x210439188291032 0x29d2035c83f107a 0x1ac27687ad01de 0x126c1e887210506)) (q (w 0xa741598061093e 0x10413682670066 0x5040384033809a 0x1861d485550652) (w 0x184159802f14ed 0x9b417480330096 0x1ea421987a4805f 0x2b408a82c10f5a)))) (q (q (q (w 0x16dc2e9833709be 0x24cc0e740338082 0x1eac504879d0f36 0xcc4bf84590f3e) (w 0x3dc1aa8543147e 0x20400181951296 0x9040ef81eb009e 0xec18e831b07ee)) (q (w 0xed4157822b0082 0xbb4475839501d2 0x20aa019c02f04da 0x1afc24b88b30492) (w 0x140c4418587006a 0x5402983991086 0x1384425805d106a 0x22412b8251000e))) (q (q (w 0xbc136801911d2 0x90418e81510066 0x96449e40358636 0xbc18d80350456) (w 0x1eb4077838a806b 0x1e7c38b80110e5a 0xcc13680410f5e 0x1a2008c2eb05ba)) (q (w 0x4412c80d70c9a 0x2da008c2cb0c26 0x150442180e50a8a 0x7bc05f83d300a6) (w 0x99c30983950f1e 0xec12880d08077 0x641368613000e 0xd416e82cb0022))))) (q (q (q (q (w 0xc12008c033005e 0x16842648845040a 0x189c2f086cf128a 0x139427c84151086) (w 0x68403180cd09c6 0xe540f780bf03c6 0xa7414682b1055e 0x9b413386130022)) (q (w 0x2a008c033005e 0x442ec82b30b4e 0xd5a008c02f0066 0x50c1e0402f837a) (w 0xbc14b807d0067 0x7cc2ec85a711ee 0x248201ac2b30022 0xbb401dc8f900ce))) (q (q (w 0xa5c4be802f006a 0xacc0f985a711ee 0xa5a01ac0110bb2 0xee008897d0076) (w 0xd5c0ef80330641 0x23dc017803b05da 0xbe0088297052a 0xdc07280fb108d)) (q (w 0x19402f80cb0462 0x7bc42681b90c26 0x6cc27384e113ce 0x52019c8431096) (w 0x20ac0ab88470492 0x42c3ae825904ae 0x80c16d81031326 0x1bac45980330346)))) (q (q (q (w 0xbac39e8469064a 0xa5c14a861305ba 0x279c0f7880b12fa 0x21340d988f709c2) (w 0xfc27384e50382 0xc6a019c84b0f46 0x20d43d18033067a 0xbe01a8011005e)) (q (w 0xce30982590c99 0x2c40b3805b0e79 0x210c0198847045e 0x18c42686270826) (w 0x20d439289e70382 0x6d427184e51096 0xa7401a84e109ce 0xce01782af0562))) (q (q (w 0x28c087831305a9 0x184201bc2af009a 0x1eb420a860d064e 0x5043cf87170782) (w 0xb54111812902a2 0xeb401b862705d2 0xa7415882af0066 0x460088035005e)) (q (w 0x2a02017c50b06ad 0xa7416440338c26 0x236c1d94035805e 0x1c8401a81510202) (w 0x21cc01782b10066 0x3a4306861108b2 0x944060402f91d6 0x74c18983568067)))))))) (q (q (q (q (q (q (w 0x12641a040358c26 0xbdc17c8033006a 0xcc01a402f805e 0x33201ac4e505ee) (w 0xac41a880150e16 0xd5c120825904ae 0x150c074861303a6 0x56017803509ca)) (q (w 0xbc00a824b08c1 0xc1c3b340158c26 0xbe00887e70942 0xac44044015802a) (w 0xaa4109403582a2 0x544309803502d2 0xd404f83a6806b 0xd6097815114d6))) (q (q (w 0xe9a01bc137025d 0xee008812f0066 0x4401784050785 0x6ac3168078807f) (w 0x2ec2e085c30776 0x7a4360808713a6 0x62414e86fd0e36 0x45c01b80430722)) (q (w 0x18c43b987db042a 0x1a5c43588cf0d3e 0x129c34983c307d6 0x4bc01a87e908b6) (w 0x4d401340378272 0x185c150831b051a 0xc43f1896f0192 0xfcc09e8023002e)))) (q (q (q (w 0x6d4309871b03d2 0x1dcc3e887db0496 0x5e06f813907d6 0x1f9400b82b10b51) (w 0x182c22383b90776 0x184c01b873101be 0x1a7c31b86950496 0xf0c34b886b119e)) (q (w 0xfc25386930d0a 0xd401d87e908b6 0x440978015005e 0xac40bf8320802f) (w 0x92c30985a8804f 0xa340fd80588063 0x184c064823b038e 0x20c3f2824b036a))) (q (q (w 0x9c38d8031053a 0x21ac1e180170e9a 0x116c01f84a70d2e 0x5401780350fd2) (w 0x44097803b0496 0x25bc52240158052 0x1f5a00bc24b0c26 0xa400880150932)) (q (w 0xa43ec4017802e 0x78a00bc011002e 0xd5a013c0170066 0x3e00b82b3001e) (w 0x5401984990659 0x3a00ac027002e 0x184c24e80151252 0x3c008812e801f))))) (q (q (q (q (w 0x61c3238018802b 0xa1c0148793012e 0x294a00bc3010072 0xc6c47985f3070e) (w 0x10543cd87ad0042 0x1c5c3d18403080e 0x25c0c3879f077e 0x9e014879305da)) (q (w 0x13244a2878501b1 0x294c3d28693043e 0xb142ba89c10b6e 0x54409586150f52) (w 0x1e4c17687a7012e 0x9c2017c7ab0052 0xbc1768a5301d6 0x60c37c84a10f46))) (q (q (w 0x9c04b81870f3e 0x1e4c17680210636 0x140c3d6402f8052 0x1ea43d281bf150e) (w 0xbc30a85890aea 0x1284010831b0482 0x1e7c0c186f902a2 0x1e4c1768097030e)) (q (w 0xb12017c0270052 0xbb42c487a9023e 0x16aa018c0290f26 0x144253836306ce) (w 0x36c083879d08ba 0xa8c0188905028a 0x1c5c3d087970ed6 0x60c37c8151077e)))) (q (q (q (w 0x61c3cf81790e5a 0x1e4c17687a7012e 0xc0401c80270052 0xec431f4031850e) (w 0x11642ba88cd09b2 0xc43d682bf0c2a 0x61c3cf81510942 0xa43c982ed012e)) (q (w 0xbc089808d004e 0x1c5c1808039024a 0x21fa018c287077e 0x4ec258800d028a) (w 0xc43d580d30f3a 0x9c0178113011a 0x1e7c092801705da 0x5440bc81870e5a))) (q (q (w 0xefc04b84a10e2e 0xc0401c80c70f26 0x3600d8029050e 0x41c308891f1461) (w 0x173c1fb814f0452 0xac2b882c50006 0xacc30a812b148a 0x4c17680cf1316)) (q (w 0xa43c984a10f46 0x3cc2b0872c8007 0x5e014879301b6 0x128416b828f029d) (w 0x41c00b879c804f 0x11c3cd8171004e 0x1e4c04880210e2e 0x8601c84a30052)))))) (q (q (q (w 0x1a4c3d48a1b0df1 0x11c34280a902fa 0x1e6c1dc8017088a 0x13340b5845d00de) (w 0x1e7440389210e5a 0x41c08180ff01e6 0xe4014879301b6 0x4b2013c4a30006)) (q (w 0x1c5c01e879d131a 0x26400e879b00ae 0x53c4c88081014e 0x9c0a582d702a2) (w 0xa43c984a10042 0x7625180030f56 0x8625082b500e5 0x82015c4a11505))) (q (q (w 0xe43d5802b1322 0xa43c984a30006 0x2e4403814e8043 0xa43c984a11322) (w 0x5a010c0210f3a 0x9fc048879b008e 0x41c16680270f3a 0xbcc396816b0042)) (w 0x128c0018039003a 0xe3d580290f26 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16912924830),(1,9335142473023848964193),(2,1089990971020722311),(3,1080966727188471920),(4,1121499123834839191),(5,76171514141193877023252652),(6,450590),(7,1008928925030998191),(8,1008928925031030967),(9,136354341593271),(10,123160269168823),(12,1135039062526664878),(13,1294366),(17,16174817438),(18,9298172445124516569241),(20,59),(28,1572928),(34,8966176068551893532811),(35,1008923975953350745),(36,73449143452635238231269527),(39,1026926829926490257),(42,22199165617247984138183521558271574475291791343755),(51,103366643605651),(58,61479127529774408629065690526653890578),(59,3122240455364105195389349438561857214248787978),(61,963857191877664907),(62,9298280515572252205216),(65,113643639274792352479641625),(66,1843375),(71,1573022),(72,1515673),(90,136903225057464),(92,8929224051203585302667),(100,1026943323540414630),(113,703177750965524787600633831443),(114,128654404550762),(124,1071962826737049773),(125,309521584070648513799190446118),(130,8633918497494601515155),(141,1044957173837734071),(145,15101304993),(206,76171514204273412018733223),(211,1139516821147631786),(221,1058448728716075162),(246,126455381295206),(249,1121502422369714342),(319,118209782366367),(339,8966135553199758000274),(394,9298023807094353002650),(402,14020088512500852293692),(438,8855504605810728960144),(439,58639839069355527435075730),(480,1135030264353112222),(499,623997044361407791258066673832),(500,9187577558973266985127),(506,9150454359204419666040),(507,76471679376112044857458838),(517,103366643761299),(532,8929093430319905046642),(542,309519770017737215563647942678),(618,16242229475),(620,15705358563),(792,3547417),(794,3547421),(815,3547457),(828,100067102228638),(834,3383643),(835,3416411),(852,3481959),(853,1062978719843836077),(865,3449203),(882,1974494),(950,123706736386193),(967,138550009200764),(1027,824254399991963786),(1077,3449209),(1080,68915929924027608517173394),(1122,1026944424327389378),(1136,3416445),(1154,1139516821147680944),(1156,1818799),(1162,12483674270),(1165,1135002774078496829),(1168,95667310641286),(1182,11678351528),(1217,1925342),(1221,1892574),(1234,14899658806),(1239,1094477526070509718),(1243,1094477526070542490),(1259,1139540462862344379),(1272,133602676687006),(1276,1925345),(1281,1433759),(1300,14899593322),(1304,208),(1324,15101239470),(1327,1094478076094898330),(1329,869297544769175725),(1339,1121502422705299616),(1345,999899733261762713),(1348,12618090910408166268950),(1350,125359426650286),(1354,1892511)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1238583 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (w 0x1e7c3d187991519 0x262c02a40038006 0x2844038045002f 0x884250814f0296) (w 0xbb4136827f136e 0xc014879314be 0x72c4c184d8803b 0x201c49089af0043)) (q (w 0x41c08180ff054e 0xc136827f003a 0xe25080290f26 0x26bc13f8021054d) (w 0x1d200ec4a104da 0x1e9c26484f103ba 0x38c18885430d56 0x24f448d82150c06))) (q (q (w 0x20c3d682b30072 0x2440f081b90e2e 0x1dac14b829b053a 0x1e843c880290f26) (w 0xee439687af08be 0x16942648a288043 0x1b0c370802104ce 0x197c31a86a910d6)) (q (w 0x1a3c34586890d0a 0x143cd83b9088a 0x5340a887af08be 0x13543d287ab0942) (w 0x2484079872d003a 0x3fc3ce8103100e 0x1e4c3c880db020e 0x6c54a801b0052)))) (q (q (q (w 0x1e7c023843c800b 0xa741f48294803b 0x1dc004856b0aea 0xdc42db87ad0712) (w 0x110c30083250c06 0x19ec318868711c2 0x1e4c3b58a890d06 0x2043d087970052)) (q (w 0x1e6452c88c50772 0xc52010c45f0f46 0x8420487ad0012 0x5ec37c872d1236) (w 0x2e43ce801d0eda 0x1ebc01487930b36 0x1e6c04080390e2e 0x544403802d0156))) (q (q (w 0x7625087910296 0x297c0228221002d 0x52c00e87ab136e 0x1e4c05080ab100e) (w 0x53c3c884a10052 0x61c00c40178942 0x1e4c009807d0dca 0x5a00ec4a10052)) (q (w 0xc002801d1506 0x3400d87910942 0x29dc176807c8007 0x6c5018002800b) (w 0x4c210811a8007 0x124c012807b03ca 0x8c00c8921127a 0x7c0018139011e))))) (q (q (q (q (w 0x2140078614801b 0xba400680178af2 0x23c0d3806505aa 0xb6c14980030272) (w 0x27e4082401b8526 0xa4c0118019001a 0x6c17482cf05da 0x360018139011e)) (q (w 0x10a407280fb07e9 0x1240ce878f03da 0x1c0e381bd0376 0xbb416782e9001a) (w 0x4e4047802305ba 0xa4414981b90006 0x19c1b740078036 0x1c18d82310f32))) (q (q (w 0x23c14982910036 0x52003c0030272 0x7cc006c0130926 0x560018139011e) (w 0x4e404780090019 0x1c00a40098006 0x242448a40078012 0x260018139000e)) (q (w 0x24540048493001d 0xc09c808f000e 0x2cc00f80c8800f 0x24241768067093a) (w 0x1e443d880010f82 0x23c1848029000e 0x2692003c0030272 0x1f0406440098612)))) (q (q (q (w 0xc6c0f08678801b 0x3e4176800d0462 0x1ec42bc808f0002 0x21c411d400d8052) (w 0x2400681a70816 0x1f043db82ed0af2 0xa43c887b10002 0xc09c808f0612)) (q (w 0x4e404780170003 0x124c00840098006 0x23c0008013001b 0x23a007c0030272) (w 0x40018139001a 0xde405a83ae801b 0x13c11489d71462 0x1e8c1e0890507ee))) (q (q (w 0x275a008c2b3052e 0x144c583e70246 0x6c4531836d0362 0xfdc00540138566) (w 0x34008876d0026 0xacc002829713e2 0x8c00487a3001e 0x4e40478001000e)) (q (w 0x5c48a40058006 0x4e40478001000a 0x6 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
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
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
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
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1862 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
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
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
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
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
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
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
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
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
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
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h23 h31 h71 h90 h95 h99 h101 h103 h123 h125 h128
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u31 Z3236 31) 63)
  have u61 := (R u63 (R u31 Z3240 31) 63)
  have u59 := (R u63 (R u31 Z3243 31) 63)
  have u55 := (R u63 (R u31 Z3245 31) 63)
  have u47 := (R u63 (R u31 Z3246 31) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s1238583 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4077,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1059,(R (R Z2222 u99 99) u123 123),(R (R Z3200 u61 61) u64 64)⟩,⟨Z512,(R u18 Z1306 18),Z2368,Z3722⟩,⟨Z657,(R u63 (R u31 Z1560 31) 63),Z2647,Z3905⟩,⟨Z810,(R Z1955 u101 101),(R (R Z2880 u55 55) u64 64),Z4000⟩⟩,⟨⟨⟨(R (R Z139 u71 71) u99 99),Z4120,(R (R Z139 u71 71) u99 99),(R (R Z139 u71 71) u99 99)⟩,(R u82 Z1107 82),Z2255,Z3328⟩,⟨Z550,Z1403,(R u127 (R u103 Z2428 103) 127),Z3765⟩,⟨Z695,(R (R Z1657 u95 95) u128 128),Z2696,Z3929⟩,⟨(R u18 (R u1 Z840 1) 18),(R u103 Z2043 103),(R (R Z2934 u59 59) u61 61),(R Z4026 u23 23)⟩⟩,⟨⟨⟨Z261,Z4140,Z261,Z261⟩,Z1182,Z2281,Z3495⟩,⟨Z596,(R Z1441 u90 90),(R Z2484 u128 128),Z3833⟩,⟨Z754,(R u98 Z1740 98),(R (R Z2752 u101 101) u125 125),Z3959⟩,⟨Z951,Z2096,Z2977,Z4043⟩⟩,⟨⟨(R u65 Z440 65),Z1226,Z2341,Z3620⟩,⟨Z624,Z1516,(R u98 (R u82 Z2577 82) 98),Z3873⟩,⟨Z786,(R Z1850 u99 99),Z2802,Z3976⟩,⟨(R u82 Z998 82),(R u98 Z2157 98),(R (R Z3094 u59 59) u64 64),Z4060⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4086,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1069,Z2233,Z3222⟩,⟨Z520,(R u31 Z1342 31),Z2375,Z3737⟩,⟨Z663,(R u63 (R u31 Z1572 31) 63),Z2656,Z3911⟩,⟨Z815,(R u103 (R (R Z2008 u71 71) u101 101) 103),Z2886,Z4010⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4124,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u82 Z1115 82),Z2261,Z3339⟩,⟨Z556,Z1412,(R (R Z2459 u47 47) u64 64),Z3789⟩,⟨Z703,(R u34 (R u1 Z1669 1) 34),Z2707,Z3940⟩,⟨(R u82 (R u65 Z866 65) 82),Z2051,Z2948,(R Z4030 u23 23)⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4148,(R Z295 u66 66),(R Z295 u66 66)⟩,(R Z1203 u23 23),Z2306,Z3546⟩,⟨Z604,(R Z1472 u61 61),Z2499,Z3848⟩,⟨(R Z773 u95 95),Z1766,Z2767,(R Z3963 u23 23)⟩,⟨Z962,Z2114,Z2992,Z4047⟩⟩,⟨⟨(R u65 Z447 65),Z1256,Z2345,Z3641⟩,⟨Z628,Z1528,Z2594,Z3877⟩,⟨Z792,(R Z1875 u39 39),(R u127 Z2837 127),Z3980⟩,⟨(R u82 Z1008 82),(R u98 Z2163 98),Z3113,Z4064⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4096,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1074,Z2240,(R (R Z3227 u125 125) u128 128)⟩,⟨Z539,Z1375,(R u127 Z2414 127),Z3756⟩,⟨Z668,(R Z1632 u64 64),Z2678,Z3918⟩,⟨Z822,Z2025,(R Z2906 u128 128),(R Z4017 u23 23)⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4131,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1156,Z2267,Z3439⟩,⟨Z562,Z1426,Z2463,Z3806⟩,⟨Z718,(R u34 Z1720 34),Z2730,Z3945⟩,⟨(R u82 Z906 82),Z2064,(R (R Z2961 u123 123) u125 125),Z4034⟩⟩,⟨⟨⟨Z365,Z4157,Z365,Z365⟩,Z1213,(R Z2325 u125 125),Z3579⟩,⟨Z612,Z1490,Z2525,Z3859⟩,⟨Z777,(R u34 Z1803 34),Z2783,Z3967⟩,⟨Z966,(R u34 Z2128 34),(R Z3013 u90 90),Z4051⟩⟩,⟨⟨Z459,Z1280,Z2357,Z3661⟩,⟨Z646,Z1535,(R (R Z2616 u55 55) u59 59),Z3895⟩,⟨Z796,(R u34 Z1911 34),(R u127 (R u103 Z2846 103) 127),Z3984⟩,⟨(R u82 Z1012 82),(R (R Z2193 u47 47) u59 59),(R (R Z3120 u123 123) u128 128),Z4069⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4115,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u18 Z1087 18),Z2250,Z3318⟩,⟨Z544,(R (R Z1392 u95 95) u123 123),(R u127 (R u103 Z2422 103) 127),Z3761⟩,⟨Z690,Z1649,Z2691,Z3923⟩,⟨Z829,Z2031,(R Z2911 u128 128),(R Z4021 u23 23)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4136,(R u65 Z226 65),(R u65 Z226 65)⟩,(R Z1177 u95 95),Z2271,Z3488⟩,⟨Z587,Z1430,Z2474,Z3828⟩,⟨Z724,(R u98 Z1735 98),(R Z2748 u125 125),Z3951⟩,⟨Z917,Z2076,Z2966,Z4039⟩⟩,⟨⟨⟨Z405,Z4163,Z405,Z405⟩,Z1217,Z2329,Z3606⟩,⟨Z617,(R (R Z1497 u95 95) u125 125),(R u34 (R u18 Z2551 18) 34),Z3863⟩,⟨Z782,(R u98 Z1837 98),Z2794,Z3972⟩,⟨(R u18 Z972 18),(R u98 Z2148 98),Z3071,Z4056⟩⟩,⟨⟨(R Z484 u2 2),(R u18 Z1293 18),Z2363,Z3716⟩,⟨Z652,Z1542,(R Z2642 u123 123),(R Z3900 u23 23)⟩,⟨Z806,(R u98 Z1942 98),(R u127 (R u103 Z2852 103) 127),Z3988⟩,⟨Z1052,(R (R Z2217 u99 99) u123 123),Z3196,Z4073⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4078,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1063,Z2223,(R (R Z3201 u61 61) u64 64)⟩,⟨Z515,(R u18 Z1308 18),Z2369,Z3724⟩,⟨Z658,(R u63 (R u31 Z1563 31) 63),Z2652,Z3907⟩,⟨Z811,(R u103 (R (R Z2005 u99 99) u101 101) 103),(R (R Z2881 u55 55) u64 64),Z4004⟩⟩,⟨⟨⟨Z146,Z4121,Z146,Z146⟩,(R u82 Z1109 82),Z2256,Z3333⟩,⟨Z551,Z1404,Z2435,Z3774⟩,⟨Z697,(R u34 (R u1 Z1663 1) 34),Z2697,Z3931⟩,⟨(R u82 (R u65 Z859 65) 82),(R u103 Z2045 103),(R (R Z2935 u59 59) u61 61),(R Z4027 u23 23)⟩⟩,⟨⟨⟨Z262,Z4142,Z262,Z262⟩,Z1198,(R (R Z2297 u47 47) u61 61),Z3496⟩,⟨Z597,(R Z1444 u90 90),(R Z2485 u128 128),Z3837⟩,⟨Z757,(R u98 Z1742 98),Z2753,Z3960⟩,⟨Z952,Z2102,Z2978,Z4044⟩⟩,⟨⟨(R u65 Z441 65),Z1228,Z2342,Z3632⟩,⟨Z625,Z1519,(R u98 (R u82 Z2583 82) 98),Z3874⟩,⟨Z787,Z1860,Z2804,Z3977⟩,⟨(R u82 Z999 82),(R u98 Z2158 98),(R (R Z3096 u59 59) u64 64),Z4061⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4090,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1070,Z2235,(R (R Z3224 u125 125) u128 128)⟩,⟨Z521,(R Z1365 u59 59),Z2377,Z3738⟩,⟨Z664,(R u31 (R Z1574 u23 23) 31),Z2664,Z3915⟩,⟨Z817,(R u103 (R (R Z2009 u71 71) u99 99) 103),Z2891,Z4012⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4126,(R Z193 u66 66),(R Z193 u66 66)⟩,(R u82 Z1119 82),Z2262,Z3341⟩,⟨Z557,Z1413,(R (R Z2460 u47 47) u64 64),Z3800⟩,⟨Z704,(R u98 (R u65 Z1694 65) 98),(R (R Z2721 u55 55) u61 61),Z3942⟩,⟨(R u18 (R Z900 u2 2) 18),Z2054,Z2958,(R Z4031 u23 23)⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4150,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1210,Z2309,Z3553⟩,⟨Z607,Z1478,Z2511,Z3849⟩,⟨(R (R Z774 u71 71) u95 95),(R Z1768 u39 39),Z2768,Z3964⟩,⟨Z963,Z2115,Z2994,Z4048⟩⟩,⟨⟨(R u65 Z449 65),Z1273,Z2348,Z3642⟩,⟨Z634,Z1529,Z2597,Z3878⟩,⟨Z793,Z1905,(R u127 (R u103 Z2840 103) 127),(R Z3981 u23 23)⟩,⟨(R u82 Z1009 82),Z2170,Z3117,Z4065⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4098,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1075,Z2241,(R u127 Z3260 127)⟩,⟨Z541,Z1381,(R u127 (R u103 Z2416 103) 127),Z3758⟩,⟨Z669,Z1643,Z2680,Z3919⟩,⟨Z823,Z2027,(R Z2907 u128 128),(R Z4018 u23 23)⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4132,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1159,Z2268,Z3446⟩,⟨Z564,Z1427,Z2465,Z3823⟩,⟨Z721,(R u34 Z1723 34),Z2733,Z3946⟩,⟨(R u82 Z909 82),Z2065,(R Z2962 u123 123),Z4035⟩⟩,⟨⟨⟨Z369,Z4160,Z369,Z369⟩,Z1214,(R (R Z2326 u101 101) u125 125),Z3596⟩,⟨Z614,(R Z1494 u95 95),Z2537,Z3860⟩,⟨Z778,(R u34 Z1810 34),Z2787,Z3968⟩,⟨Z967,(R u34 Z2134 34),(R Z3015 u90 90),Z4052⟩⟩,⟨⟨Z460,(R Z1285 u90 90),Z2358,Z3665⟩,⟨Z647,Z1536,(R (R Z2619 u55 55) u59 59),Z3896⟩,⟨Z797,(R u34 Z1916 34),(R u127 Z2847 127),Z3985⟩,⟨Z1023,(R (R Z2195 u47 47) u59 59),(R (R Z3122 u123 123) u128 128),Z4070⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4117,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u18 Z1089 18),Z2252,Z3323⟩,⟨Z545,(R (R Z1393 u95 95) u123 123),(R u127 Z2424 127),Z3762⟩,⟨Z692,(R (R Z1654 u95 95) u128 128),Z2692,Z3924⟩,⟨(R u18 (R u1 Z833 1) 18),(R u103 Z2039 103),Z2912,(R Z4023 u23 23)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4137,(R u65 Z237 65),(R u65 Z237 65)⟩,(R (R Z1179 u71 71) u95 95),Z2273,Z3489⟩,⟨Z588,Z1437,Z2476,Z3829⟩,⟨(R u31 Z736 31),(R u98 Z1736 98),(R Z2749 u101 101),Z3952⟩,⟨(R Z938 u23 23),Z2077,Z2969,Z4040⟩⟩,⟨⟨⟨(R u1 Z417 1),Z4164,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1222,Z2332,Z3613⟩,⟨Z618,(R (R Z1499 u95 95) u125 125),(R u34 (R u18 Z2557 18) 34),Z3864⟩,⟨Z783,(R u98 Z1838 98),Z2795,Z3973⟩,⟨(R u18 Z981 18),(R u98 Z2151 98),Z3085,Z4057⟩⟩,⟨⟨Z489,(R u18 Z1297 18),Z2364,Z3718⟩,⟨Z653,(R Z1551 u90 90),(R (R Z2644 u99 99) u123 123),Z3901⟩,⟨Z807,(R u98 Z1943 98),Z2859,Z3992⟩,⟨Z1053,(R Z2219 u123 123),Z3197,Z4074⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4082,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1064,Z2229,Z3220⟩,⟨Z516,Z1311,Z2370,Z3733⟩,⟨Z659,(R u63 (R u31 Z1566 31) 63),Z2653,Z3908⟩,⟨Z812,(R u103 (R (R (R Z2006 u71 71) u99 99) u101 101) 103),(R (R Z2883 u55 55) u64 64),Z4006⟩⟩,⟨⟨⟨Z158,Z4122,Z158,Z158⟩,(R u82 Z1113 82),Z2257,Z3335⟩,⟨Z554,Z1407,(R (R Z2456 u47 47) u64 64),Z3784⟩,⟨Z700,(R u34 (R u1 Z1666 1) 34),Z2699,Z3933⟩,⟨(R u82 (R u65 Z862 65) 82),(R u103 Z2046 103),(R (R Z2938 u59 59) u61 61),(R Z4028 u23 23)⟩⟩,⟨⟨⟨Z275,Z4144,Z275,Z275⟩,Z1201,(R (R Z2299 u47 47) u61 61),Z3500⟩,⟨Z598,(R Z1446 u90 90),(R Z2486 u128 128),Z3839⟩,⟨Z763,(R u98 (R Z1745 u66 66) 98),Z2755,Z3961⟩,⟨Z960,Z2109,Z2989,Z4045⟩⟩,⟨⟨(R u65 Z443 65),Z1231,Z2343,Z3633⟩,⟨Z626,Z1520,(R u98 (R u82 Z2586 82) 98),Z3875⟩,⟨Z788,Z1862,Z2805,Z3978⟩,⟨(R u82 Z1000 82),(R u98 Z2160 98),Z3111,Z4062⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4092,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1071,Z2236,(R (R Z3225 u125 125) u128 128)⟩,⟨Z522,Z1369,Z2380,Z3739⟩,⟨Z666,Z1606,Z2665,Z3916⟩,⟨Z819,(R u103 (R (R (R Z2010 u71 71) u99 99) u101 101) 103),Z2892,Z4014⟩⟩,⟨⟨⟨Z194,Z4128,Z194,Z194⟩,(R u82 Z1120 82),Z2265,Z3418⟩,⟨Z558,Z1414,(R Z2461 u64 64),Z3801⟩,⟨Z713,(R u98 (R u65 Z1695 65) 98),(R (R Z2722 u55 55) u61 61),(R Z3943 u23 23)⟩,⟨(R u82 Z901 82),Z2056,(R (R Z2959 u123 123) u125 125),(R Z4032 u23 23)⟩⟩,⟨⟨⟨Z302,Z4152,Z302,Z302⟩,Z1211,Z2315,Z3560⟩,⟨Z610,Z1479,Z2512,Z3854⟩,⟨(R (R Z775 u71 71) u95 95),(R Z1769 u39 39),Z2781,Z3965⟩,⟨Z964,(R u34 Z2125 34),Z2997,Z4049⟩⟩,⟨⟨(R u65 Z450 65),Z1274,Z2349,Z3644⟩,⟨Z639,Z1530,Z2604,Z3879⟩,⟨Z794,(R u34 Z1906 34),(R u127 Z2841 127),(R Z3982 u23 23)⟩,⟨(R u82 Z1010 82),Z2172,(R (R Z3118 u123 123) u128 128),Z4066⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4100,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z1076,Z2242,(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128)⟩,⟨Z542,(R (R Z1389 u95 95) u123 123),(R u127 Z2418 127),Z3759⟩,⟨Z670,Z1644,Z2681,Z3921⟩,⟨Z825,Z2028,(R Z2909 u128 128),(R Z4019 u23 23)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4134,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1162,Z2269,Z3458⟩,⟨Z565,Z1428,Z2468,Z3826⟩,⟨Z722,(R u34 (R Z1729 u2 2) 34),Z2739,Z3948⟩,⟨(R u82 Z912 82),Z2067,(R (R Z2964 u123 123) u125 125),Z4036⟩⟩,⟨⟨⟨(R Z402 u71 71),Z4161,(R Z402 u71 71),(R Z402 u71 71)⟩,Z1215,(R (R Z2327 u101 101) u125 125),Z3601⟩,⟨Z615,(R (R Z1495 u95 95) u125 125),Z2538,Z3861⟩,⟨Z780,(R u34 Z1815 34),Z2788,Z3970⟩,⟨Z970,(R u34 Z2137 34),(R Z3016 u90 90),Z4054⟩⟩,⟨⟨Z471,(R Z1286 u90 90),Z2361,Z3670⟩,⟨Z648,Z1540,Z2633,Z3897⟩,⟨Z804,(R u34 Z1918 34),(R u127 (R u103 Z2849 103) 127),Z3986⟩,⟨(R Z1044 u23 23),Z2200,(R Z3123 u128 128),Z4071⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z4118,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u18 Z1094 18),Z2253,Z3325⟩,⟨Z546,Z1394,(R u127 (R u103 Z2425 103) 127),Z3763⟩,⟨Z693,(R (R Z1655 u95 95) u128 128),Z2693,Z3925⟩,⟨(R u18 (R u1 Z836 1) 18),(R u103 Z2040 103),Z2922,(R Z4024 u23 23)⟩⟩,⟨⟨⟨(R (R Z244 u71 71) u101 101),Z4138,(R (R Z244 u71 71) u101 101),(R (R Z244 u71 71) u101 101)⟩,(R (R Z1180 u71 71) u95 95),Z2275,Z3491⟩,⟨Z590,Z1438,Z2479,Z3830⟩,⟨(R Z746 u47 47),(R u98 Z1737 98),(R (R Z2750 u101 101) u125 125),Z3954⟩,⟨Z948,Z2091,Z2971,Z4041⟩⟩,⟨⟨⟨(R u65 Z434 65),Z4165,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1223,Z2333,Z3616⟩,⟨Z620,Z1500,(R u34 (R u18 Z2560 18) 34),Z3866⟩,⟨Z784,(R u98 Z1839 98),Z2800,Z3974⟩,⟨(R u18 Z983 18),(R u98 Z2152 98),(R (R Z3092 u59 59) u64 64),Z4058⟩⟩,⟨⟨(R (R Z509 u66 66) u90 90),(R u18 Z1299 18),Z2365,Z3719⟩,⟨Z654,(R Z1552 u90 90),(R (R Z2645 u99 99) u123 123),Z3902⟩,⟨Z808,(R u98 Z1948 98),Z2872,Z3996⟩,⟨Z1057,(R (R Z2220 u99 99) u123 123),(R (R Z3198 u61 61) u64 64),Z4075⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4084,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1065,Z2230,Z3221⟩,⟨Z519,Z1341,Z2374,Z3735⟩,⟨Z660,(R u63 (R u31 Z1569 31) 63),Z2655,Z3909⟩,⟨Z813,(R u103 (R (R (R Z2007 u71 71) u99 99) u101 101) 103),(R (R Z2884 u55 55) u64 64),Z4008⟩⟩,⟨⟨⟨Z159,Z4123,Z159,Z159⟩,(R u82 Z1114 82),Z2258,Z3337⟩,⟨Z555,Z1410,(R (R Z2458 u47 47) u64 64),Z3786⟩,⟨Z701,(R u34 (R u1 Z1668 1) 34),Z2700,Z3938⟩,⟨(R u82 (R u65 Z864 65) 82),(R u103 Z2047 103),Z2947,(R Z4029 u23 23)⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4146,(R Z294 u66 66),(R Z294 u66 66)⟩,Z1202,(R (R Z2300 u47 47) u61 61),Z3517⟩,⟨Z601,Z1447,Z2488,Z3840⟩,⟨(R (R Z771 u71 71) u95 95),Z1754,Z2757,Z3962⟩,⟨Z961,Z2112,Z2990,Z4046⟩⟩,⟨⟨(R u65 Z446 65),Z1235,Z2344,Z3639⟩,⟨Z627,Z1521,(R u98 (R u82 Z2587 82) 98),Z3876⟩,⟨Z790,Z1872,(R u127 Z2834 127),Z3979⟩,⟨(R u82 Z1007 82),(R u98 Z2161 98),Z3112,Z4063⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4094,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1072,Z2239,(R (R Z3226 u125 125) u128 128)⟩,⟨Z531,Z1370,(R u127 Z2411 127),Z3741⟩,⟨Z667,(R u31 Z1611 31),Z2671,Z3917⟩,⟨Z820,Z2011,Z2904,Z4016⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4129,(R u1 Z199 1),(R u1 Z199 1)⟩,Z1126,Z2266,Z3437⟩,⟨Z560,Z1425,Z2462,Z3805⟩,⟨Z716,(R u34 Z1719 34),(R (R Z2724 u55 55) u61 61),Z3944⟩,⟨(R u82 Z902 82),Z2063,(R (R Z2960 u123 123) u125 125),(R Z4033 u23 23)⟩⟩,⟨⟨⟨Z353,Z4155,Z353,Z353⟩,Z1212,(R (R Z2323 u101 101) u125 125),Z3564⟩,⟨Z611,Z1481,Z2513,Z3858⟩,⟨(R (R Z776 u71 71) u95 95),Z1799,Z2782,Z3966⟩,⟨Z965,(R u34 Z2126 34),Z3003,Z4050⟩⟩,⟨⟨(R u65 Z452 65),Z1277,Z2356,Z3651⟩,⟨Z645,Z1534,(R (R Z2615 u55 55) u59 59),Z3881⟩,⟨Z795,(R u34 Z1910 34),(R u127 Z2843 127),Z3983⟩,⟨(R u82 Z1011 82),(R (R Z2191 u47 47) u59 59),(R (R Z3119 u123 123) u128 128),Z4068⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4102,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u18 Z1081 18),Z2243,Z3317⟩,⟨Z543,(R (R Z1390 u95 95) u123 123),(R u127 Z2420 127),Z3760⟩,⟨Z671,Z1646,Z2682,(R Z3922 u23 23)⟩,⟨Z828,Z2030,(R Z2910 u128 128),(R Z4020 u23 23)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4135,(R u65 Z225 65),(R u65 Z225 65)⟩,(R (R Z1176 u71 71) u95 95),Z2270,Z3467⟩,⟨Z569,Z1429,Z2470,Z3827⟩,⟨Z723,(R u98 Z1732 98),(R (R Z2747 u101 101) u125 125),Z3950⟩,⟨(R (R u82 (R Z916 u66 66) 82) u90 90),Z2074,Z2965,Z4037⟩⟩,⟨⟨⟨(R Z403 u71 71),Z4162,(R Z403 u71 71),(R Z403 u71 71)⟩,Z1216,(R (R Z2328 u101 101) u125 125),Z3602⟩,⟨Z616,(R (R Z1496 u95 95) u125 125),Z2539,Z3862⟩,⟨Z781,(R u98 Z1836 98),Z2789,Z3971⟩,⟨(R u18 Z971 18),(R u98 Z2145 98),(R Z3017 u90 90),Z4055⟩⟩,⟨⟨Z472,(R u18 Z1290 18),Z2362,Z3675⟩,⟨Z650,Z1541,(R (R Z2641 u99 99) u123 123),Z3899⟩,⟨Z805,Z1929,(R u127 Z2850 127),Z3987⟩,⟨Z1051,Z2203,Z3177,Z4072⟩⟩⟩,⟨⟨⟨⟨(R u65 Z128 65),Z4119,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1103 82),Z2254,Z3327⟩,⟨Z548,Z1401,(R u127 Z2427 127),Z3764⟩,⟨Z694,(R (R Z1656 u95 95) u128 128),Z2694,Z3927⟩,⟨(R u18 (R u1 Z838 1) 18),(R u103 Z2042 103),(R (R Z2933 u59 59) u61 61),(R Z4025 u23 23)⟩⟩,⟨⟨⟨Z249,Z4139,Z249,Z249⟩,(R (R Z1181 u71 71) u95 95),Z2276,Z3493⟩,⟨Z591,Z1439,(R Z2482 u128 128),Z3831⟩,⟨Z751,(R u98 Z1739 98),(R (R Z2751 u101 101) u125 125),Z3957⟩,⟨Z949,Z2093,Z2972,Z4042⟩⟩,⟨⟨⟨(R u65 Z437 65),Z4167,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1225,Z2339,Z3619⟩,⟨Z622,Z1510,(R u34 (R u18 Z2561 18) 34),Z3868⟩,⟨Z785,(R u98 Z1841 98),Z2801,Z3975⟩,⟨(R u82 Z997 82),(R u98 Z2154 98),(R (R Z3093 u59 59) u64 64),Z4059⟩⟩,⟨⟨(R (R Z510 u66 66) u90 90),(R u18 Z1303 18),Z2367,Z3721⟩,⟨Z656,(R u63 (R u31 Z1557 31) 63),(R (R Z2646 u99 99) u123 123),Z3903⟩,⟨Z809,(R u98 Z1950 98),Z2878,Z3998⟩,⟨Z1058,(R (R Z2221 u99 99) u123 123),(R (R Z3199 u61 61) u64 64),Z4076⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
