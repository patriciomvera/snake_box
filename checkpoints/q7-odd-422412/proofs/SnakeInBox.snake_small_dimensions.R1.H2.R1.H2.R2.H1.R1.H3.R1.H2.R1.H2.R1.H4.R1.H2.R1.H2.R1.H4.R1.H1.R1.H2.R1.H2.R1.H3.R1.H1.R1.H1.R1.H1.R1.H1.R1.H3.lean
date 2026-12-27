import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2571229 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 4228341807) (lf 136905372803273) (lf 3408249)) (node (lf 10134659219) (lf 7315529805) (lf 1085497268139327664) (lf 11677491246)) (node (lf 30239724216359) (lf 14832803989) (lf 139104060407996) (lf 138552827412566)) (node (lf 16174686353) (lf 138553297944788) (lf 3408207) (lf 16174686353))) (node (node (lf 13355835527) (lf 1745101) (lf 131407411962059) (lf 3506559)) (node (lf 1237127) (lf 12322848423038629232654) (lf 1099011914909499570) (lf 119858981978166)) (node (lf 7046832169) (lf 972895731106496662) (lf 3293443) (lf 15704342629)) (node (lf 4094074931) (lf 53332287299617) (lf 3440987) (lf 4094074931))) (node (node (lf 11476787339) (lf 5436416071) (lf 139104396091627) (lf 133050571571216)) (node (lf 118759605059720) (lf 63227757764691) (lf 136355885498580) (lf 128655343566906)) (node (lf 1941681) (lf 16711885001) (lf 3326245) (lf 138554572243056)) (node (lf 101167352037526) (lf 893029) (lf 3408231) (lf 101167352037526))) (node (node (lf 783705509597364358) (lf 58829979639883) (lf 1080995317913796782) (lf 16241279004)) (node (lf 33537319477275) (lf 981902380739747986) (lf 136905573990584) (lf 786510)) (node (lf 1071953480082866342) (lf 999920078253801626) (lf 3522875) (lf 1071953480082866342)) (node (lf 11584834534455803985946) (lf 1071984270166769830) (lf 3375473) (lf 11584834534455803985946)))) (node (node (node (lf 9799024774) (lf 1540280) (lf 1925227) (lf 3187075)) (node (lf 14161207443) (lf 15906480331) (lf 63228563054643) (lf 11677728814)) (node (lf 56628540203047) (lf 48934106587159) (lf 210015311609918) (lf 128657491050586)) (node (lf 63225878454323) (lf 6510338139) (lf 3162451) (lf 63225878454323))) (node (node (lf 9731907719) (lf 56630151028807) (lf 1071986469458690218) (lf 95667175669776)) (node (lf 14429905047) (lf 53331750412361) (lf 66528306159701) (lf 128655075131446)) (node (lf 58827831894059) (lf 53332287348821) (lf 3482023) (lf 16912449637)) (node (lf 7852236853) (lf 106390194929471083827036192) (lf 3375457) (lf 7852236853))) (node (node (lf 13624500363) (lf 7047094345) (lf 16980484331) (lf 11677319196)) (node (lf 32437539397643) (lf 50033618214931) (lf 66528306077785) (lf 138550948364346)) (node (lf 1062952877965000844) (lf 50033349713947) (lf 3440943) (lf 1062952877965000844)) (node (lf 66524279136297) (lf 57731273482279) (lf 3211625) (lf 66524279136297))) (node (node (lf 44533509529617) (lf 99740291233316286277107722) (lf 62129454063665) (lf 12482723875)) (node (lf 122056126677134) (lf 5973385299) (lf 68727329366109) (lf 16107044942)) (node (lf 1450033) (lf 53332555817037) (lf 3178821) (lf 1450033)) (node (lf 103366643761306) (lf 62129454243913) (lf 3482023) (lf 103366643761306)))) (node (node (node (lf 4764852231) (lf 581699) (lf 1630362445917470794) (lf 3416479)) (node (lf 14228299922) (lf 14832738445) (lf 1666395090623021106) (lf 131953073193006)) (node (lf 127005875364007) (lf 12617996333166656798742) (lf 8658067569) (lf 138553095848026)) (node (lf 63225610002451) (lf 6376087631) (lf 3359063) (lf 63225610002451))) (node (node (lf 1812062219) (lf 56630687883271) (lf 1941613) (lf 9664315408)) (node (lf 12282159239) (lf 62128917192781) (lf 68727597867061) (lf 138550679928886)) (node (lf 15772016811) (lf 66526963769417) (lf 3522823) (lf 136354877866086)) (node (lf 11437260579666835947558) (lf 106994141352965631956762658) (lf 3490145) (lf 11437260579666835947558))) (node (node (lf 43433863553039) (lf 13490512009) (lf 16175177933) (lf 639004)) (node (lf 50031738707979) (lf 102158438002440724053245970) (lf 13872528070710125068344) (lf 786499)) (node (lf 11142112670088899674150) (lf 12765570287405265141786) (lf 3244337) (lf 11142112670088899674150)) (node (lf 2039993) (lf 1612345848116068390) (lf 3457387) (lf 2039993))) (node (node (lf 936845489248256140) (lf 129207314768011) (lf 13577380161131920359472) (lf 786467)) (node (lf 122056126677134) (lf 7852499029) (lf 14020102025498824900668) (lf 119861129461846)) (node (lf 1369155862660448272) (lf 68725987057749) (lf 3293509) (lf 1369155862660448272)) (node (lf 68723570860085) (lf 66528037642313) (lf 3424627) (lf 68723570860085)))) (node (node (node (lf 79187223900077411688054791) (lf 630857) (lf 131407546245347) (lf 3383707)) (node (lf 1252030384766599174) (lf 44535523106831) (lf 133605898215603) (lf 102266795671606)) (node (lf 3288670247) (lf 119311441748119) (lf 8657969249) (lf 16107044960)) (node (lf 102266796662930) (lf 1827031) (lf 3490135) (lf 102266796662930))) (node (node (lf 5033385995) (lf 127008023044231) (lf 68727060930637) (lf 9664503824)) (node (lf 12416376969) (lf 131955422757064) (lf 136905641320661) (lf 119859250413626)) (node (lf 1450155) (lf 136903762043081) (lf 3178789) (lf 136355146301546)) (node (lf 101717107957927) (lf 16242229475) (lf 3260771) (lf 101717107957927))) (node (node (lf 9731956871) (lf 15638012041) (lf 16175194287) (lf 827420)) (node (lf 14698111115) (lf 133605361361107) (lf 136905641107641) (lf 16241279043)) (node (lf 97318524477583) (lf 122610245066955) (lf 3391803) (lf 97318524477583)) (node (lf 33539064422427) (lf 131407143526599) (lf 3260781) (lf 33539064422427))) (node (node (lf 5570224147) (lf 5436448843) (lf 1085498367919587536) (lf 16241279011)) (node (lf 417827) (lf 14295916693) (lf 139104664395965) (lf 128657222615126)) (node (lf 16174686383) (lf 68725987057693) (lf 3162443) (lf 16174686383)) (node (lf 16980091067) (lf 108807751488355205353373736) (lf 3309941) (lf 16980091067))))) (node (node (node (node (lf 1138823) (lf 4228309039) (lf 131957033582792) (lf 3424633)) (node (lf 10403094675) (lf 7315628109) (lf 1990771) (lf 11677581358)) (node (lf 56628003282983) (lf 16443416725) (lf 1056863) (lf 14630518874)) (node (lf 1466419) (lf 138553297944780) (lf 3440975) (lf 1466419))) (node (node (lf 11208417415) (lf 14228750536) (lf 131407411962027) (lf 3539327)) (node (lf 1499287) (lf 1712209) (lf 133605831098546) (lf 12214599734)) (node (lf 7046897705) (lf 999917878962077846) (lf 3326211) (lf 16107044965)) (node (lf 7852171315) (lf 106390194929471084095537232) (lf 3473755) (lf 7852171315))) (node (node (lf 13624270987) (lf 5973286983) (lf 132507057873101) (lf 136349106503696)) (node (lf 118759605043336) (lf 63228026200147) (lf 138554908754132) (lf 131953878499386)) (node (lf 1548429) (lf 1117012018962530504) (lf 3211559) (lf 136355683172466)) (node (lf 100617260679318) (lf 958565) (lf 3424615) (lf 100617260679318))) (node (node (lf 26940249612303) (lf 50033081278475) (lf 1974385) (lf 16643981340)) (node (lf 10403111055) (lf 1089988771796639890) (lf 136904768684216) (lf 827470)) (node (lf 1071953480082866318) (lf 999919527894007962) (lf 3277117) (lf 1071953480082866318)) (node (lf 11584834533905444192282) (lf 1071983720075411622) (lf 3408241) (lf 11584834533905444192282)))) (node (node (node (lf 1105927) (lf 1540272) (lf 59930565173323) (lf 3219847)) (node (lf 12013756563) (lf 14832771277) (lf 1666395641519816786) (lf 11677769774)) (node (lf 56628003266567) (lf 48934106488855) (lf 1958111) (lf 131956025983066)) (node (lf 63225475784723) (lf 6510338135) (lf 3277139) (lf 63225475784723))) (node (node (lf 13490004103) (lf 56630687948871) (lf 1071986469458493610) (lf 100065222246416)) (node (lf 12282159251) (lf 62128917192783) (lf 66528306159669) (lf 131953610063926)) (node (lf 58827026554891) (lf 53332287348809) (lf 3514795) (lf 128658296356966)) (node (lf 31339772796967) (lf 1859683) (lf 3408225) (lf 31339772796967))) (node (node (lf 1171471) (lf 14027399367) (lf 15906726093) (lf 12214255644)) (node (lf 50029725442059) (lf 63227757748243) (lf 66528306077753) (lf 639043)) (node (lf 1433647) (lf 12765570287955625001034) (lf 3457327) (lf 1433647)) (node (lf 1515703) (lf 57731273252903) (lf 3309929) (lf 1515703))) (node (node (lf 792713258540826760) (lf 129207314784459) (lf 13577380161132188991568) (lf 639011)) (node (lf 14899429526) (lf 6241820755) (lf 68727329366077) (lf 16241279054)) (node (lf 26941189333009) (lf 68725987057755) (lf 3195205) (lf 26941189333009)) (node (lf 102816283967642) (lf 62129454243881) (lf 3506545) (lf 102816283967642)))) (node (node (node (lf 2617434119) (lf 614467) (lf 1630362445917470762) (lf 3441021)) (node (lf 1237015) (lf 15906480269) (lf 134706483716307) (lf 133052584837166)) (node (lf 100067236438150) (lf 12617996332616565440534) (lf 8658067553) (lf 827488)) (node (lf 63225878437907) (lf 6376054863) (lf 3408215) (lf 63225878437907))) (node (node (lf 2885804043) (lf 98530627489893313900199942) (lf 68727060930667) (lf 117657408552976)) (node (lf 14429642887) (lf 62128917192777) (lf 112434676543674628493180980) (lf 12482797626)) (node (lf 15772115115) (lf 12691900403601495457864) (lf 3162391) (lf 138553901154406)) (node (lf 11437260579666835947542) (lf 106994141370980030466244642) (lf 3514795) (lf 11437260579666835947542))) (node (node (lf 43433863536651) (lf 14564335817) (lf 16980484301) (lf 14362001436)) (node (lf 12550627475) (lf 102158438020455122562727954) (lf 13872528070709319761976) (lf 15435874371)) (node (lf 11142112670088899674126) (lf 122610379350171) (lf 3408183) (lf 11142112670088899674126)) (node (lf 1531963) (lf 1612345298024710182) (lf 3506539) (lf 1531963))) (node (node (lf 936845489248239752) (lf 119860459298954) (lf 132507192107241) (lf 15435874339)) (node (lf 53328528777233) (lf 14564368595) (lf 14020102025498824769596) (lf 14362083414)) (node (lf 1450159) (lf 53332555767837) (lf 3342661) (lf 1450159)) (node (lf 68723570860061) (lf 66528037642281) (lf 3506547) (lf 68723570860061)))) (node (node (node (lf 9597689991) (lf 11953940565911115726914) (lf 131407546245323) (lf 3408255)) (node (lf 1252047976952643590) (lf 12322848423588720623686) (lf 134156727894226) (lf 12214362166)) (node (lf 3825541159) (lf 999917878962176198) (lf 3162371) (lf 16241279072)) (node (lf 133053122240658) (lf 53332555800657) (lf 3211609) (lf 133053122240658))) (node (node (lf 10403029131) (lf 117661167575174) (lf 13429734148749317144652) (lf 126453501706256)) (node (lf 14564139145) (lf 114912656949392) (lf 139104664576213) (lf 12483035194)) (node (lf 1548459) (lf 14564384969) (lf 3227941) (lf 138554169589866)) (node (lf 101717107957911) (lf 16242262243) (lf 3309923) (lf 101717107957911))) (node (node (lf 11745239183) (lf 1663051) (lf 16040943847) (lf 15435874332)) (node (lf 14698373275) (lf 133605361377491) (lf 136904835801273) (lf 16912449603)) (node (lf 131403519221903) (lf 120410684874907) (lf 3440955) (lf 131403519221903)) (node (lf 32439015923739) (lf 1071984270166999238) (lf 3309933) (lf 32439015923739))) (node (node (lf 3422773267) (lf 6241755211) (lf 1085498367919587504) (lf 16912449571)) (node (lf 811043) (lf 14832836821) (lf 139104597410012) (lf 131955757547606)) (node (lf 1450129) (lf 139103053766869) (lf 3244363) (lf 1450129)) (node (lf 16980091067) (lf 136905372803303) (lf 3342709) (lf 16980091067))))) (node (node (node (node (lf 1204359) (lf 12685090993) (lf 136355080093896) (lf 3449251)) (node (lf 10403111059) (lf 14027432139) (lf 64329148555347) (lf 117659421818926)) (node (lf 56628540153895) (lf 1761367) (lf 1056831) (lf 14630559834)) (node (lf 32439284441139) (lf 138553297895628) (lf 3457359) (lf 32439284441139))) (node (node (lf 13355901063) (lf 1630279) (lf 129207851638955) (lf 9663905808)) (node (lf 1761431) (lf 53331750412365) (lf 2007157) (lf 12214640694)) (node (lf 1400875) (lf 999917328870719638) (lf 3350935) (lf 16241279077)) (node (lf 4094107701) (lf 106390194929471084095537184) (lf 3490139) (lf 4094107701))) (node (node (lf 11476885643) (lf 7047028807) (lf 16175177963) (lf 138548129792016)) (node (lf 1269787) (lf 63227623530515) (lf 138555110105300) (lf 133053390143546)) (node (lf 1941693) (lf 1794139) (lf 3359023) (lf 138554706460786)) (node (lf 1515577) (lf 1892455) (lf 3457383) (lf 1515577))) (node (node (lf 44532435656719) (lf 58829174300683) (lf 62129722695761) (lf 16912449564)) (node (lf 14966546575) (lf 1089990970819895442) (lf 2072701) (lf 15435874382)) (node (lf 1071953480082833550) (lf 1810525) (lf 3350935) (lf 1071953480082833550)) (node (lf 103366643826858) (lf 1908841) (lf 3441009) (lf 103366643826858)))) (node (node (node (lf 1543626759) (lf 1507504) (lf 59930564976683) (lf 3375485)) (node (lf 14161240211) (lf 15906513101) (lf 1666395641519816754) (lf 126455514972206)) (node (lf 56628540137479) (lf 12617996333166656897094) (lf 1949918) (lf 133055537627226)) (node (lf 32439284424723) (lf 6510338127) (lf 3293523) (lf 32439284424723))) (node (node (lf 13490069641) (lf 47834057990151) (lf 1062978719843958954) (lf 102264245534736)) (node (lf 14429642899) (lf 53331750412305) (lf 68727329415221) (lf 133053121708086)) (node (lf 58827831861259) (lf 66526963769431) (lf 3547567) (lf 131956831289446)) (node (lf 34638441930775) (lf 63229100089443) (lf 3440993) (lf 34638441930775))) (node (node (lf 25839664226315) (lf 14564270279) (lf 139104396091597) (lf 12482723868)) (node (lf 50031738724379) (lf 63228026183699) (lf 13872528070710125199448) (lf 14362001475)) (node (lf 26941189349415) (lf 12765570287955625000986) (lf 3506479) (lf 26941189349415)) (node (lf 16711622839) (lf 1612345848116297798) (lf 3342697) (lf 16711622839))) (node (node (lf 936828446616682632) (lf 120410282221707) (lf 13577380161132188991536) (lf 14362001443)) (node (lf 14899429518) (lf 7852433491) (lf 68727329235005) (lf 16643981390)) (node (lf 62125695688745) (lf 53332555816989) (lf 3227973) (lf 62125695688745)) (node (lf 1548349) (lf 66527500755017) (lf 3539313) (lf 1548349)))) (node (node (node (lf 4764917767) (lf 680003) (lf 1630362445917274154) (lf 3473789)) (node (lf 47832446984211) (lf 44535523139655) (lf 134706483716275) (lf 136351119769646)) (node (lf 126455515504774) (lf 122610110882003) (lf 8658034801) (lf 15435874400)) (node (lf 133602945163411) (lf 14967070935) (lf 3424599) (lf 133602945163411))) (node (node (lf 5033287691) (lf 98531217821732469624815622) (lf 62129722712141) (lf 119856431841296)) (node (lf 14429905047) (lf 62128917192721) (lf 112434676557187076642734132) (lf 12482887738)) (node (lf 129205167055019) (lf 136903762043093) (lf 3277079) (lf 131957099724906)) (node (lf 11437260579666835849238) (lf 133606435250403) (lf 3539297) (lf 11437260579666835849238))) (node (node (lf 43433863536647) (lf 15638077641) (lf 16175194347) (lf 14630469660)) (node (lf 14698111123) (lf 120410953392339) (lf 136905641238745) (lf 15704342595)) (node (lf 11142112670088899641358) (lf 121510733439179) (lf 3424567) (lf 11142112670088899641358)) (node (lf 33539064487979) (lf 128108608643271) (lf 3178861) (lf 33539064487979))) (node (node (lf 1204243) (lf 128656552321162) (lf 132507192074417) (lf 15704342563)) (node (lf 319523) (lf 14832804051) (lf 14020102025498287898684) (lf 14362124374)) (node (lf 16174686383) (lf 68725987057741) (lf 3211591) (lf 16174686383)) (node (lf 1423205656064065564) (lf 108807456308923179341512744) (lf 3539315) (lf 1423205656064065564)))) (node (node (node (lf 10134610055) (lf 1679561) (lf 130307900334283) (lf 3441023)) (node (lf 1237139) (lf 12322848423588720623630) (lf 134156727894194) (lf 12214452278)) (node (lf 7046766631) (lf 8191327264458147414166) (lf 3187075) (lf 16643981408)) (node (lf 133053390676114) (lf 53332555735073) (lf 3359067) (lf 133053390676114))) (node (node (lf 13624254603) (lf 126457260597382) (lf 13429788191944845590604) (lf 128652524994576)) (node (lf 118757323341960) (lf 1728595) (lf 139104933028053) (lf 12483076154)) (node (lf 1941675) (lf 16711885015) (lf 3260709) (lf 133057014022256)) (node (lf 101167352135846) (lf 827491) (lf 3342691) (lf 101167352135846))) (node (node (lf 11745222795) (lf 50033081294923) (lf 16040943791) (lf 15704342556)) (node (lf 120409073868939) (lf 120410953375891) (lf 136905574121688) (lf 14362001486)) (node (lf 131403384938639) (lf 999920078253867210) (lf 3473723) (lf 131403384938639)) (node (lf 11584834534455804051498) (lf 1071984270166999206) (lf 3342701) (lf 11584834534455804051498))) (node (node (lf 5570256915) (lf 7315497035) (lf 1085498367919390896) (lf 100067235512366)) (node (lf 1315106070263562274) (lf 16443449557) (lf 139104597409980) (lf 133055269191766)) (node (lf 1974449) (lf 139103053766861) (lf 3293515) (lf 1974449)) (node (lf 2072765) (lf 132506789404873) (lf 3252619) (lf 2072765))))) (node (node (node (node (lf 1204363) (lf 12617973936) (lf 136355549880520) (lf 3506553)) (node (lf 12013723795) (lf 14832738507) (lf 64329148424243) (lf 119858445107246)) (node (lf 30239724199943) (lf 48934106587207) (lf 778303) (lf 126458467762266)) (node (lf 63225610018867) (lf 1826911) (lf 3490127) (lf 63225610018867))) (node (node (lf 13356032135) (lf 47834058006599) (lf 1071986469458690250) (lf 9663963152)) (node (lf 14429642887) (lf 62127843434573) (lf 68727597867123) (lf 126456051843126)) (node (lf 32438747488267) (lf 1777753) (lf 3449251) (lf 16643981413)) (node (lf 7852204085) (lf 106390194929471084095471648) (lf 3318163) (lf 7852204085))) (node (node (lf 13624369291) (lf 5973352521) (lf 139104127639757) (lf 286748)) (node (lf 32437539397651) (lf 63228026216531) (lf 2039929) (lf 136351925076026)) (node (lf 1941645) (lf 51133398278219) (lf 3408175) (lf 138555109113976)) (node (lf 66524279136309) (lf 57731273482311) (lf 3506535) (lf 66524279136309))) (node (node (lf 44533509398537) (lf 99740291179273090748661770) (lf 62129722695729) (lf 11677319203)) (node (lf 10335993998) (lf 1744981) (lf 70926889558125) (lf 15704342606)) (node (lf 1071952929991475342) (lf 53332555817045) (lf 3547567) (lf 1071952929991475342)) (node (lf 103366643826842) (lf 66528037642343) (lf 3457393) (lf 103366643826842)))) (node (node (node (lf 2617368583) (lf 12617973936) (lf 58830516477995) (lf 3391869)) (node (lf 14161436819) (lf 15906611405) (lf 1666395641519685682) (lf 128654538260526)) (node (lf 88858040197222780681601030) (lf 12617996333166656897046) (lf 8658067577) (lf 136354072559706)) (node (lf 63225878470707) (lf 6376087639) (lf 3342675) (lf 63225878470707))) (node (node (lf 1138699) (lf 56630151012359) (lf 1071985919098699946) (lf 9664225296)) (node (lf 118209782145171) (lf 62127843434513) (lf 68727597867093) (lf 136351656640566)) (node (lf 12550791339) (lf 66526963769429) (lf 3383707) (lf 133056342933606)) (node (lf 34638307581975) (lf 106993846205060452603936802) (lf 3473761) (lf 34638307581975))) (node (node (lf 25839664226311) (lf 15638012103) (lf 16980517101) (lf 548892)) (node (lf 50031738707987) (lf 102157552558725185994768402) (lf 13872528070710125199416) (lf 14630469699)) (node (lf 25841409253391) (lf 12765570287955624935450) (lf 3522863) (lf 25841409253391)) (node (lf 16711622839) (lf 1612345848116297766) (lf 3391851) (lf 16711622839))) (node (node (lf 7674638247921714299016) (lf 129206375243915) (lf 13577380161132188794928) (lf 14630469667)) (node (lf 14899396750) (lf 6241853525) (lf 14020102025498824900700) (lf 16912449614)) (node (lf 62125695688721) (lf 68725718605853) (lf 3260741) (lf 62125695688721)) (node (lf 33539064504349) (lf 66527500754985) (lf 3391859) (lf 33539064504349)))) (node (node (node (lf 4765048839) (lf 811075) (lf 1630361895557480490) (lf 3359103)) (node (lf 47832446984199) (lf 44535523139599) (lf 134706483585203) (lf 138550143057966)) (node (lf 126456052375686) (lf 119311441748167) (lf 8658034785) (lf 15704342624)) (node (lf 133603213598867) (lf 1827035) (lf 3473751) (lf 133603213598867))) (node (node (lf 2885902347) (lf 127008023060679) (lf 68726792478797) (lf 9664462864)) (node (lf 118209782145159) (lf 132505178579089) (lf 139104933028083) (lf 117660227125306)) (node (lf 129204361715851) (lf 14564384981) (lf 3293463) (lf 133056611369066)) (node (lf 11437260579116744491030) (lf 15705358563) (lf 3162467) (lf 11437260579116744491030))) (node (node (lf 9731956875) (lf 15638143177) (lf 16175194343) (lf 786460)) (node (lf 12550627467) (lf 133605092925651) (lf 136905641238713) (lf 16107044931)) (node (lf 11142112669538808283150) (lf 121510733439131) (lf 3522871) (lf 11142112669538808283150)) (node (lf 33539064487963) (lf 128108608643239) (lf 3244397) (lf 33539064487963))) (node (node (lf 1812127763) (lf 1679437) (lf 132507057856721) (lf 16107044899)) (node (lf 352291) (lf 16443416787) (lf 139104664527069) (lf 126458199326806)) (node (lf 11879702673) (lf 53332555702301) (lf 3342663) (lf 11879702673)) (node (lf 1548475) (lf 108807751456828358694338600) (lf 3277173) (lf 1548475)))) (node (node (node (lf 11208351879) (lf 1745097) (lf 130307900334251) (lf 3473791)) (node (lf 14429642899) (lf 12322848423588720590862) (lf 134156727763122) (lf 117659958689846)) (node (lf 3825606697) (lf 999917878962176150) (lf 3260675) (lf 16912449632)) (node (lf 3825639475) (lf 70925010280529) (lf 3391835) (lf 3825639475))) (node (node (lf 10403045515) (lf 1646665) (lf 13429788193594314358860) (lf 131951059927056)) (node (lf 118759605059732) (lf 50033618231379) (lf 138555110105330) (lf 126456320278586)) (node (lf 1548465) (lf 16711885013) (lf 3309861) (lf 136355548954736)) (node (lf 101167352135830) (lf 860261) (lf 3359079) (lf 101167352135830))) (node (node (lf 11745222791) (lf 58829174317131) (lf 16040911023) (lf 16107044892)) (node (lf 981886983751221386) (lf 133605092909203) (lf 136905574121656) (lf 14630469710)) (node (lf 792729753094504590) (lf 999920078253867162) (lf 3506491) (lf 792729753094504590)) (node (lf 11584834534455804051482) (lf 1044962122311188646) (lf 3285391) (lf 11584834534455804051482))) (node (node (lf 5570453523) (lf 6241787981) (lf 1085498367650955440) (lf 102266258800686)) (node (lf 1368103) (lf 16443482325) (lf 139104597278908) (lf 136353804124246)) (node (lf 16174686353) (lf 121510666338508) (lf 3359055) (lf 16174686353)) (node (lf 4228341815) (lf 136904835915977) (lf 3375481) (lf 4228341815))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d2631b816f0d11 0x1d2e155838d0535 0x16fa3a6c2530445 0x18142a4474f8c32) (w 0x1c541f3871c8ea3 0x1d5630286028ea7 0x179630186050bc9 0x88a3abc3b507b5)) (q (w 0x18642a247598676 0x1d761f384cc8eb7 0x1d7e29786170a11 0x13423b0c6190bfd) (w 0x16a2301c5270c06 0x186430b47638c32 0x1d9e28485a90ecb 0x1d3c2ff47698752))) (q (q (w 0x1dae1f3875d079a 0xf4c3b6c5290b89 0x1d963b285fe8edf 0x18642f047718a12) (w 0x175a3bac6170ee7 0x86c21e856d0bfa 0x1de608481508eef 0x197a3adc75b0bc1)) (q (w 0x14223bdc70b06da 0x29c191477d8c42 0xe241c586f08eff 0x1bcc1c787028f03) (w 0x4a40a947818f02 0x1e160cb80088f07 0x143c25881f109e1 0x5b41f9846c8f0f)))) (q (q (q (w 0x1dce3b985be8f13 0x11e23c5c0430855 0x18442d5478d8882 0x294077478f8c1e) (w 0x1e4e05280ea8f23 0xe643c947958d0a 0x1e6602e80088f2f 0x16cc2d8479b8cfa)) (q (w 0x1e7e2f485848f3b 0x16cc2c347a18c3e 0x15522a6c54d0b0f 0x18642ce47a38a4e) (w 0x157a3d3c5a90f4b 0x18442ac455f8a56 0x157e2af85a48f53 0x8323d5c7a50c19))) (q (q (w 0x15ca3d6c209027e 0x1ebe2a0821b0a4a 0x82a3d8c61d0a11 0x7f428087b38282) (w 0x1d6619b87588f6b 0x152a3dbc2db0635 0x1eee0aa87b98a52 0x1ef6370838b0db9)) (q (w 0x1ef41c683930de5 0x3ac3dfc0a50f7b 0x36400447c1870e 0x16523e2c0d50f87) (w 0x18642c847c78c0a 0x1f2e2f4861e8f93 0x5542a5c5090a96 0x153e296854e8f9b))))) (q (q (q (q (w 0x7f43e7c1730415 0x1f4e1be82228fa3 0x1a8c34f832d0d5d 0x1f5e3e485a88fab) (w 0xe9a3ecc6110c1d 0x1a62295c52b0b62 0x5cc33f47db83ee 0x86a3eec6990406)) (q (w 0x7f410547df8ad2 0x1f8e3ee86c90fc3 0x149607e85250a81 0x3aa2a0c05d01d9) (w 0x1f9e06987e5813a 0x7923f4c4b709c1 0x1fae0fb82070272 0x1fb606b80d30011))) (q (q (w 0x154a3f7c08b0011 0x12dc24e45538f52 0x1fce1da84288fe3 0xe9a3fac0d501d5) (w 0x18642bf47f78716 0x167a3fdc5a90ff3 0xfec3a0459f8c22 0x143c38e47fd8e66)) (q (w 0x146438e47ff8a26 0x1f4434448018a2a 0x1d442aa48038e3e 0x82a402c1550ea3) (w 0x20260fe880782fa 0x204180c3010121 0x202e16387068103 0xf9c1e8480d8e5e)))) (q (q (q (w 0xc060418300901f 0x1012408c3ad0e2d 0x204e23e847b04aa 0x1cfa310c5b30c41) (w 0x200640087190a2e 0xeea294c5290bcd 0x1a5240ac0470856 0x1c0a40bc685065a)) (q (w 0x206632b871f06de 0x206e09d81450855 0x20760f9812903c1 0x9d22f8c6050be1) (w 0x207e1af8363050e 0x208635081090e0d 0x22411c5ff09a5 0x209e0598825815a))) (q (q (w 0x4a40ab87510361 0x1c0a414c507031e 0x146a415c6e10722 0x429c882d8c12) (w 0x4ae095882f81fa 0x26a418c3e5099d 0xe3437345358a6a 0x18442f748338e2e)) (q (w 0x20d609481568bdf 0x241bc0ad01d5 0x2228dc51d0a36 0x184a28ec0b10156) (w 0x4e410346038c06 0x178e3ec85e28c27 0x2241cc4a7091d 0x18442a3483b81aa)))))) (q (q (q (q (q (w 0x4a434a45598ab2 0xe34375483d8d8e 0xe3434e483f8e36 0xe3438f48418d46) (w 0x36c1af48438dde 0xe241c686de908b 0x63c0f1482b9056 0x4240ab48478a0e)) (q (w 0x14b629685609093 0x3aa2b0c4a709e5 0x4241e9484b8126 0x63c0f586ba909b) (w 0x11c217484f8306 0x95415d4851808a 0x10ba429c47b08fa 0x10a242ac0410086))) (q (q (w 0x7b40ee48578882 0x216e17f837e90b3 0x217625281ed09fd 0x13ea2a9c5530361) (w 0xdec3e9485f8882 0xd8a430c35d0fa7 0x141c42448638f8a 0x219e04480ea90cb)) (q (w 0x21a63ac809f0639 0x1742414c1091051 0x4fc0b145d18bd2 0x130427d486b8276) (w 0x21be0c781de90db 0x173a438c1290829 0x29407845cf8c22 0x21d6218850090e7)))) (q (q (q (w 0x54a43bc52d03b9 0x15540d8475b8eb6 0x1b9243cc1830a4e 0x7a243dc715071a) (w 0x10c423c487d83f2 0x220617f850090ff 0x1622441c86510f5 0x22162b485898c12)) (q (w 0x11ba2bcc6090af1 0x10cc27a488782d2 0x1f263e485e09113 0x11ba445c2db06c5) (w 0x18142e1488d8866 0x8c0138324911f 0x224e17d82229123 0x11e23b0c7610afd))) (q (q (w 0x130c26e4895880a 0x22663088592912f 0x137244dc18303d5 0x174420a489d8806) (w 0x22860b4820c913f 0x86c000882d0ad1 0x117c22e83b68ad3 0x6140c6882e905b)) (q (w 0x6cc08e81071147 0x17842aa8471036a 0x15142a4852f0a4e 0x141c281812902a6) (w 0x13e627c84c48a07 0x3b2293c15b0415 0x1564423452f80ae 0x15563d780fc8a8b))))) (q (q (q (q (w 0x13ea2acc13f0411 0xe4c34247af85fa 0x14b40ef48a58d06 0x1bc40668652914f) (w 0x1a141c786869153 0x1a0c1c686889157 0x22be126823a915b 0xe061c082210705)) (q (w 0xc7a1c1c5b30bd5 0x1d643bf48b185b6 0x22ce17f849a8eff 0x2245ac2d906be) (w 0x22c45bc03f003e 0x22e628580eb01de 0x223f9c45b0fe5 0xd7a057c0af016e))) (q (q (w 0x134205bc363050e 0x129c3b2c5090eca 0x22f63b383a49177 0xd2c45fc59f0c35) (w 0x144c1b588c18a12 0x98c2b448c38712 0x51427d48c584ba 0xd740238274918f)) (q (w 0x125c26048c986be 0x1a84163869e9197 0x1042466c3970732 0xafc2b448cf8866) (w 0x50423c48d18592 0xdac1a748d388fe 0x122c2d985f291ab 0xe0c2d845f38b4a)))) (q (q (q (w 0x235e22484c48707 0x128c08981b909c6 0x93c17083dd0936 0x10a411d88af043e) (w 0x101a457c3b50a16 0x236e25c88d9888a 0xbcc0dc84e111b1 0x88c46d849b093a)) (q (w 0x23661cc82e08373 0xffc46c88d70935 0xf8c08981b9043e 0x6e61da850b07b6) (w 0x9bc0dc8399115d 0x142c217842904e2 0x8220dcc007076a 0x1fec14d426f9036))) (q (q (w 0x142c40d87b28ff7 0x22be1b686488f67 0x227246bc4410d2d 0x237619f88d9888a) (w 0x235c34848df8972 0x238628a850f11af 0x238e28c851311ad 0xea2472c2ab08d5)) (q (w 0xe5c34348e78552 0x72c08a81c091d3 0xecc1e648eb8146 0x238c34448ed8b76) (w 0x13440d6831091c7 0x1a14344822b102e 0x186c2c985090732 0x13c430786110c02))))))) (q (q (q (q (q (q (w 0x19f40cc81e903da 0x23844758695070e 0x12e425d86950d2e 0x126c251868d094a) (w 0x11c20e86830372 0x10c400387b30092 0x14243108598835b 0x126c1da88dc8373)) (q (w 0x107c0f545938972 0x231220fc7850946 0x12c14f82a10552 0xc44049809701ce) (w 0x18142f485950b0a 0xe1c284861d0c3e 0x1a0440b88e903fe 0x1a14173868b0cce))) (q (q (w 0x1a0c11586890d06 0x2403a841f0cfe 0x142220fc6850d1a 0x18440ff86218c36) (w 0x13bc3f6860f0cfe 0x1a1a3d9c38706d6 0x1a5c34487b30f8a 0x22c24f84a50976)) (q (w 0x242188399083e 0x10ba20fc593035a 0x237628587b3827a 0x2be057823d0641) (w 0x13440e281150379 0x13bc30786110c02 0x1a5440b88e906d6 0x12ec34b80af0d12)))) (q (q (q (w 0x127c25282fd0972 0x238c20f867d032a 0x2421888dd076a 0xe5c13940af835a) (w 0x2be0d68221015e 0x186a08ac36b1179 0x14240d6c60f0c22 0x86a20fc4ef037b)) (q (w 0x71405f45738ae6 0x183c308860109a2 0xc0c34b836b09de 0x180625282fd0976) (w 0xea41b582ab11ad 0x72c137461b874a 0xc42137c67d0a16 0x13bc049860f1132))) (q (q (w 0x12ec34b836b0c02 0x11143484601894a 0x16c444cc3a30556 0x235e1c3877d0b66) (w 0x16441e981af0621 0x16a42d986190b8e 0x22bc46b88990b62 0x126c1d583870456)) (q (w 0xe1c21886870c02 0xe5c34186850456 0x9be34a881704de 0x1a2244cc60d09e1) (w 0x1a3446f839904de 0xe5c110827284df 0x9be057800304de 0x236c1ed802707b9))))) (q (q (q (q (w 0x9ba46bc3b50936 0x142c05788d711c6 0x14243e585c4815f 0x9be34883e7079a) (w 0xc6a2e2c0b900d5 0x1d8c1d147cb866e 0x106428647638c2e 0x1dcc1e648dd8936)) (q (w 0xf9c155846b0ee7 0x16662d9859891bf 0x6b628481ad09e9 0xe44115860111b9) (w 0x1a1440b88eb8862 0x14b431148ef8d2a 0x23ce28481e311e3 0x1f2c2c988ef0d11))) (q (q (w 0x2bc3438683047a 0x164e05788630d1a 0x1a0a3e5c23d0635 0x218e25c869511d6) (w 0x1a34344841d0936 0x205c34448eb8d0e 0x107424d84b911d6 0x1fbc1af48eb8d0a)) (q (w 0xbfc3e588eb04e2 0x2bc24d84a305fa 0x11aa2c9c593083a 0x1a441f3875d0bca) (w 0x7e433f45e58d1a 0x1fbe33e850903fe 0x188c2abc5670aad 0xc7a475c5090366)))) (q (q (q (w 0xcdc477c31b004a 0x2bc431868891eb 0x23d434288dd0d1a 0x218e34380af0b26) (w 0x236247bc0590c51 0x164c47a88170972 0x218c3448327015e 0x218e0f981de8b27)) (q (w 0x2bc1ae82ff11b9 0xaac2f245938b26 0x106c28645e58d22 0xe8a2c9c0af0b26) (w 0x1a0a1c1c46b0706 0x6c05e48dd8556 0xc7a47ac0a101de 0xbf405788f9814a))) (q (q (w 0x2be2c983b50936 0xed446d823b07b5 0x155c0db48db88b6 0x235c05788da91f7) (w 0x164c1da849b08b6 0x164e28c8688815f 0x144c34448d78d22 0x2ba47ec69711b7)) (q (w 0x23bc3e540af91c6 0x5a403886288f97 0x1d72031c04b00c6 0xaac1c147718ee2) (w 0x238e288836b102e 0x2bc47fc44b0445 0x240619383a2815f 0x22723d3c7a7074d)))))) (q (q (q (q (q (w 0x112c11182f305ee 0x3143ca4903815e 0x179c2f485a3069a 0xaac471846b060a) (w 0x2bc15e84310d06 0x1a541f385190712 0x111c34b836b0d1a 0x168e34886891206)) (q (w 0x8ac23587c90619 0x179e34185190556 0x88c16b8685102e 0x240c34a83e70b46) (w 0x2bc15e84310d22 0x168e34483890d1a 0x13d41a680e10c91 0x16a430685a10c36))) (q (q (w 0x16442ca86190c0a 0x205c341822b061a 0xbdc34288d901c3 0x144c1b582d705e6) (w 0x110422186970446 0x2bc15e84310b46 0x168634483890d1a 0x1a5440b83e70bcd)) (q (w 0x11bc031829e8b47 0x16a42f085830752 0x16442ca86190c0a 0x18e155838b061a) (w 0x160e34382d911fd 0x19fa2d0c0af0b42 0x1dd428445e781b6 0x1dd61cc85a08c37)))) (q (q (q (w 0xbcc17b889d0b45 0x1dd4342844b0446 0x1a3405782bd0862 0x112e34885a1070e) (w 0x1a222d1c3e70799 0xbcc46c444b8896 0x112c221822305ee 0x10c41b580e1015e)) (q (w 0x1a1c2d08387057a 0x1a14220869705b2 0x112c221822305ae 0x386344868d015e) (w 0x38447088d90d29 0x110c11182f305ee 0x1432070c0af0896 0x1686070844b88b6))) (q (q (w 0x1dd627082f711fd 0xbd43e4c8c709fd 0x231e22384b70446 0x86a46cc1cf0cf9) (w 0x23741d1456d8ada 0x167430c85a911c7 0x4f4217825b0696 0x38422d83b5057a)) (q (w 0xdac2d083870d22 0x167605788c70d2e 0x167419381d10ee9 0x19222cec689015e) (w 0x16742c145a186f2 0x16ac4714583815e 0x13ba2cec60f0c22 0x8ea2f1c46b0bc6))))) (q (q (q (q (w 0x183e1ed83dd004e 0x1a0c155838307ca 0xe24348845b0862 0x2bc47f82d7102e) (w 0x22bc07083b50b06 0x1dd620383da8c23 0xa3414980630d05 0xb6434288170446)) (q (w 0x10c4308868705b6 0x89434880af057a 0xed422d85830eea 0x1372031c68901c2) (w 0x111403140e187f6 0x1a5446388fc80c7 0x18e057806311c2 0x13ea057c33d0f95))) (q (q (w 0x7fc2f3428d896e 0x2be1cc80ae8527 0x12c2c1c09301dd 0x164414f83110bcf) (w 0xe8c2d486190afe 0xc9c341822b0556 0x1a141c5868d0d22 0x231404a83128c23)) (q (w 0xecc1e9810d11a2 0x86c2b885a70b76 0x1d2c195832904c6 0x16542e185850746) (w 0x186430285e90b52 0xe2c30b861d0c3e 0x138a2cac2ab0456 0x231e0e887758806)))) (q (q (q (w 0x1b2308c36b0c22 0x12c31487c50052 0x16143fb829f01e6 0x187c30c85e90b52) (w 0xaac284838b0c2e 0xa2c32486830456 0xa4c1ae83650522 0x184434380b704d6)) (q (w 0x1a1434882230716 0x2bc344867d0d1a 0x1fba036c6910b26 0x22ac34486830b2a) (w 0x13f41b287d30d0e 0x1b434b84b7051a 0x1a2c33386810cfa 0x88c13b84090906))) (q (q (w 0x1a442c980af0d0a 0x23b2036c68d00c6 0x234429083e90b4e 0x98c164800d0002) (w 0x1d2c14f830d0622 0x18642e3857f0b22 0xe8c2d885a90b66 0xa46155822b0716)) (q (w 0xa4419381cf0ee9 0x1a2c33386810d06 0x164c13b84090906 0xdac342868d0d22) (w 0x6fc45c81c0839f 0x36428e850d039a 0x73c3438223016e 0x1a2403680af0446)))))))) (q (q (q (q (q (q (q (w 0x1a24148868280db 0xd943e983270d0e 0x1a5c25b828d113a 0x199c340806d039f) (w 0x1a3420484830d16 0x2bc342822304ee 0x1b603186910b26 0xdac1488327118d)) (q (w 0x1a2c33386810d12 0x1a0c34286910d1a 0x14761d583cc8527 0x9dc20484830525) (w 0x1a442c980af0446 0xc443eb83a28527 0x1b414988e88b2b 0x164c0578685039e))) (q (q (w 0x120c34586670d02 0x9dc34680630812 0x86a036c6910446 0x169c11480af8ae2) (w 0x3f41d5853f079a 0x12bc258811f0936 0x1d742698471094a 0x16cc30385c70bd6)) (q (w 0xf9c28a83a30b62 0x9ac1ae41cf8556 0x73c1b2836b0d0e 0x1a0c45687cb064e) (w 0x1a2c33386810d12 0x1a4411182770d1a 0x126a149c06d0d2a 0x73c3414593898a)))) (q (q (q (w 0x1a0440b860786d6 0x1a5413b868b0cce 0x1a24342838f0d1a 0xa4c03686910446) (w 0x229440b81ce8c23 0xd741b286890d06 0xa4c308868704d6 0x1a3434586670d02)) (q (w 0x1a54348822304ee 0x175421e429380da 0x16dc25286090bca 0x1a041d583b30936) (w 0x1024241868b0cce 0x13ea21ec6910a2a 0x18642d483a306ca 0xf343b585bf094a))) (q (q (w 0xe2434683e70a2a 0xc922f2c6910556 0x10f42f28225014a 0x1a2434187cb064e) (w 0x1a54111827700c6 0x1846149869700da 0x17923bac26b10c1 0x10f6341822b087a)) (q (w 0x9dc3468063102e 0x1dd434286870d2a 0x1a1c30886890d2e 0x88c14986970eea) (w 0x1a04303429380da 0x9dc346868b0cce 0x1a5a303c3870d2a 0x1a3440b8607087a))))) (q (q (q (q (w 0x1a1434a869104ee 0x1b414986890732 0xa4c47480630446 0xa4e15b847c80db) (w 0xf341e9811d07f1 0xc9c04f831e823b 0x10f63b1850887f3 0x1b4303c4550a19)) (q (w 0x19f426b81c08c23 0x3fc04981af0936 0xf341e883110756 0x16cc30c85c70b22) (w 0xf941c385b10b52 0x1d8e0c08628835f 0x11f40d783a3055a 0x1dd6115838708f2))) (q (q (w 0x6be0d7813908f5 0x74410681d10ab1 0xb2415f88c48ab3 0xa6c18683ed0026) (w 0x15fc2c883cd07a6 0x16a42d986190b8e 0x145c1d185950b62 0x205c45783ed8456)) (q (w 0x1a241d583990d0a 0xa8c1428683084e 0xe1c2ac8695112a 0x1a2c33386810c22) (w 0x1154111868d00c6 0xe5c286406d80da 0x1656442821a8b23 0x1b434383970c21)))) (q (q (q (w 0x16c619a87ca80db 0x97430c857f0e95 0xdac1d182910b52 0xc9c17d828d0d2e) (w 0x235c44e822b0556 0x1a0422a86830d22 0x1024241868b0cce 0x184625c868d00c6)) (q (w 0x14322d2c5b30b49 0x1a141a288ab0c22 0x16c603685b10d12 0x108444e82fb06b9) (w 0x3741b145b388aa 0x1846478850881bb 0x16c434385b30a19 0x16c603684b90936))) (q (q (w 0xcfc44e45b38732 0xa8c48047d78972 0xf341f2847909ba 0x186430285a90b86) (w 0xe8a2e1c6170c3a 0xe1c3ba82a3035e 0x6be341822b0a16 0xc9c302c1d109c1)) (q (w 0x170c28481af0c2f 0x126c1d586830456 0xdac346850b070e 0xa8c3fd83a2835f) (w 0x8ac28583870eea 0x8ac2e185090c2e 0x6bc215825b0d06 0x126c1d580630fae)))))) (q (q (q (q (q (w 0x142c1c3806d0972 0x1a342d986850b62 0x13f20d7c68906d6 0x170e34b85b383fa) (w 0x1b425c8063035e 0x12e446d85c2835f 0x170c0d788e88b87 0x6be03680630b62)) (q (w 0xa461b584390521 0x180414886070d21 0x1a1440b86830456 0x1a2c33386810f96) (w 0x6bc34a84090906 0x12ec34b82fd0d1a 0x9bc34645b180da 0x170e22a889484df))) (q (q (w 0x185e3a587610eb9 0xc440e28093017d 0x17a42ff859709a2 0xa6c2bf85850c32) (w 0x1a4422a88950546 0x1a1440b822b0c2e 0xd7412d86830f96 0x1a5403185b10d0e)) (q (w 0xbf4252868d035e 0x1a2403682ff0606 0xc0c3e588a48607 0xe0a181c06d05fa) (w 0xdac0e783838872 0xd7415583e70d0e 0x1a0422a84210d22 0x1a0c344868b0cce)))) (q (q (q (w 0xbec193849b0d1a 0xbec27d86970a1a 0x6bc34a806d00c6 0xa4446f457f8606) (w 0x1a2c3338681102e 0x1616342822b0d2a 0x1a222d8c1ff0cfd 0x1a3434884830b0a)) (q (w 0x1a2440b85e48b0b 0x1a5420485850d2e 0x8ac22a849b0756 0x161634686830d0a) (w 0x1a2440b82ab0745 0x1614343835d06ca 0xf342df86190b52 0x1a4434283e70456))) (q (q (w 0x115421086830f96 0x6bc34a868d00c6 0x15fc181849b0756 0x9ca181c8ad0a1a) (w 0x15fe21484270092 0x15c42d385db0875 0xaa415285718436 0x15fc14883ab07da)) (q (w 0x1a2c33386810d06 0xa461b583450812 0xe0a2c2c61103bd 0x73e1f381cf0556) (w 0x73c46f84e90ed5 0x145c34441cf8456 0x17941bd86868707 0x1a440e7869709f6))))) (q (q (q (q (w 0xe0c34586670d02 0x1a34115849b0756 0xdac27d8696839f 0x199c34083ed06ca) (w 0xa8c47483ed8d16 0x1a2440b81cf112a 0xe1c34a868d0d06 0x126c1d586850a16)) (q (w 0x6bc34a83830606 0x18020e7c06300da 0xb9c11084830522 0x8ac25d86970706) (w 0xe1c34688e90d06 0x73c34488170a16 0x1a541c183030d0a 0xe640d7806300da))) (q (q (w 0x6bc34a83830606 0x142445f834c80db 0x73e115829a835f 0xe8a148c22b0e95) (w 0x9ca181c64906f2 0x1fcc11080490b22 0x116c03183b5084e 0x22bc1d145bf80da)) (q (w 0x17a626b86128bcb 0x9c00481950225 0x164c2f483db07ba 0x12409d849b0a02) (w 0x88c14387f30946 0x18c1da84270b7e 0x3ba036c06d08b6 0x142c0cac0eb007e)))) (q (q (q (w 0x17a63d085088b7f 0x222a300c04704e5 0xbfc27c4611872a 0x184e28a875c89f3) (w 0x12ca1fac3bf07e9 0x84411a44b38786 0x9a61098268846b 0xfda133c21304cd)) (q (w 0xf0c25a43f7877e 0x43e07a810e896b 0x10ea21fc3c1087d 0x854169443b8782) (w 0xb3e10a82ce85a7 0x8ca168c21505a1 0x3ec1d842338422 0xebe07d83ae8763))) (q (q (w 0x1f6a1d9c0fb0765 0xe2446a46178396 0x187628a87888c33 0x1f8a3aec1cb0fb9) (w 0x3dc09547618396 0x1dae10988c48257 0x234208ac3890229 0x14840004775842a)) (q (w 0x148e29180008a43 0x62000c51f0001 0x14e407e40198a62 0x14c629d80fc8a3f) (w 0x3f229cc53d01f9 0x15ac10d40fd8a7e 0x86e2b7821a8a77 0x142229ec6230a11))))))) (q (q (q (q (q (q (w 0x159c00c45098c3e 0x14fe30485b68033 0x14ea299c6090a65 0x17f4298453b8c16) (w 0x159e2fe856c8a63 0x17622b5c5df0b71 0x177c000456d8bbe 0x14e62ef85388003)) (q (w 0x14da10dc5df0435 0x169c2be45378b4e 0x15f62d3858c8adf 0x2ba290c5a70a41) (w 0x159429140af8b4e 0xec610b83b08a47 0xeca1d7c217075d 0xef41d843b3842e))) (q (q (w 0xebe1de83ae8763 0x232a1d9c3bd0765 0x80440e456585ee 0x169e02288148b1b) (w 0x73a08ac5130229 0x167c2c041cf84c2 0x16de0ff88d88b03 0x6622dcc0cd10c5)) (q (w 0x33432445d98376 0x17f626b82068bbf 0x1dd2304c61b08dd 0xbd4459460b8062) (w 0x127417b84a28c3f 0x1e2622b850c8c47 0x1a4446785d10a11 0x51427f47a18d1e)))) (q (q (q (w 0x13d43d5834e8faf 0x1eae0f9836f019a 0x163a3edc08f05c1 0xaf424f47dd8a46) (w 0x1fbe00280de8fc7 0x1a3c34884330359 0x1fee1fd88d2835b 0x18223d5c4330f55)) (q (w 0x8e400446098866 0x82a40ec325102b 0xb343b5486183da 0x222e112829a910b) (w 0x822452c60d09e5 0x16dc33f48ab838a 0x16e4243834c8b6f 0x714103448789e6))) (q (q (w 0x8b4113876a8b73 0x22ce252848a915b 0x3ba45cc0af0b95 0x21400448bf80b2) (w 0x231e18f88ef118b 0xd7c04280470011 0x232e18f88ef06ba 0x29c00448cf85aa)) (q (w 0x1552434c86911a3 0x5a423845558872 0x134c0e284cb041a 0x17fc26685e10bfe) (w 0x235e062884a91ab 0x82a46cc1ed0411 0x237e0be88db83ee 0x11aa30dc61b08d5))))) (q (q (q (q (w 0x12f427d48e18866 0x23b612d835c91d3 0x161c189829b057a 0x23c63d8877d0f8e) (w 0x121a47fc4a50bc5 0xd2a243c36f019a 0x5a410545f38be6 0x240e01083249203)) (q (w 0x1792482c8af0d0d 0x1a44155877d0f3a 0xaf41cc831a8bcb 0x24261a58225120f) (w 0xa1c213490b8e96 0x1a1c2f28682921b 0x244602582a0921f 0x115c346822b01da))) (q (q (w 0xa8c06284790a16 0x113448283a3069e 0x18842cf868704c2 0x1a3c3be879d0b0e) (w 0xf141fa49058d06 0x14ec24d85c9076e 0xd2c12482a5057a 0xb9c25d88af0746)) (q (w 0xf9409189050446 0x1d542cf879d099a 0x1ec4310877d0eca 0x1a04345868f04c2) (w 0x118c34986870d06 0x241612d88c08493 0x1a3444a82a307d9 0x1a541d583b50926)))) (q (q (q (w 0xfb622a806d00c6 0xfb421388af1209 0x18c0368455057a 0x1a1c34186950492) (w 0x1042124c6850d26 0xeac2eb8905887e 0xaa4152849b0ace 0xd2c1d182bd057e)) (q (w 0x167c2e7879d115e 0x1a2c13086210efa 0x244e25284630d02 0xfb442f890d0afd) (w 0x244c347806308aa 0x1a0c3428249094a 0x92634986970d0e 0x126a1f6c1810901))) (q (q (w 0x104411183ab0976 0x18a41f68431089a 0xe8c15e82a3055a 0x13341f288af0696) (w 0x1d542cf85cf0f3a 0x9843d886210efa 0x244e09f847c921b 0x115c27d84fd0516)) (q (w 0x242414d4915889a 0xe8c2d487f90f4a 0x1e9415189128f4b 0x242627e87a588ae) (w 0xa94489c59505a1 0xd3c1d1807d0552 0x174c2d2879d0696 0x1a4a2e9c4310822)))))) (q (q (q (q (q (w 0xa2c42f490d921a 0x11541da8493112a 0x22543d28500922f 0x109c12d8285050e) (w 0xb5c11188af122e 0x1a3c031806d08aa 0x1e963498695121a 0x1a3c15e82610695)) (q (w 0x142c22a859f0f96 0x13ec14588950c42 0x1a0c457844d122a 0x9842e98908921b) (w 0x126c34783ab076e 0x88c17382d700da 0x1e9425288af121a 0x1a2c4878249060a))) (q (q (w 0x1a5c34386830d02 0x22bc34442498d26 0x1e9613088c08ba7 0xc341a582950745) (w 0x1df43e3859f0f3a 0x174c460c7b10c42 0x8d2484c685058e 0xaac14e874b0022)) (q (w 0x24361cc850c846b 0x10441d6868d08ae 0x10f2487c2610862 0x48c1fa443d8556) (w 0x12141fac765099a 0x24143d88755075a 0x14ec2b385c90bae 0x173c13087a50586)))) (q (q (q (w 0x60423e45c98c42 0x110448bc455120b 0x18a42e4868f1233 0xa8c15482a5055a) (w 0x1a2c3be879d0746 0x10f434886970d02 0x1d8c23e491b8d2a 0x246a48ec2a3055a)) (q (w 0x246e34186890ba6 0x92248fc2c71181 0x92634386891236 0x15de00885230aed) (w 0xa7411a82cd006e 0x1e9420a834f0e96 0x18842e7859f04c2 0x246e155877d0b0e))) (q (q (w 0x8d416680310aed 0xd2c1a7874b053a 0xe6447c42358556 0x122c47cc2bd0aef) (w 0x97405785bb075e 0x13241f3891b046a 0x199c340868b08d6 0x17c4197832d0662)) (q (w 0x161c310859f0f62 0xaac3af85e10efa 0x31402580e89237 0xaf4112834d053e) (w 0xe6405285770646 0x18842cf82ab1243 0x1e92491c77d0b0e 0x249634788f991f2))))) (q (q (q (q (w 0x24741d349278882 0xe861d089209253 0x1f2c34782bd0f49 0x24a4285845708aa) (w 0x248c34889270742 0x161c310859f0d06 0x1f821d0c77d0f3a 0xaac1f3847102d2)) (q (w 0x1a1c45783a09243 0x18c49243a1902e 0x109c12d834a924b 0xed422d82bd124f) (w 0xe8434b492980da 0x10f2124c6890492 0xe863488689064e 0xe82495c5250bb9))) (q (q (w 0xe863418689115e 0xb1c2e7890f0d09 0x110434787a50c42 0x245c347490f8d2e) (w 0xa9415685c90c52 0x1e741d182a30552 0x118c340868b0efa 0x1ebe17d87ae922f)) (q (w 0x1a54344890f122d 0xeac24d490f864e 0x98431085cf0822 0x88c25d82f3125b) (w 0x10c4031844d0d1e 0x11544948894925f 0x3a41128910912b 0xd3c15e80c5064a)))) (q (q (q (w 0x225434782610f4a 0xe8c1518399014a 0x1df42cf85870f3a 0xd0c49783270c42) (w 0x243c349892f0f5e 0xe8434b86830d12 0x1a2445786870492 0x235c18740e98d0e)) (q (w 0x1722124c2c706a2 0xe861d182a9054a 0x18c34984a7083d 0x47c26745c98862) (w 0xeba08fc3f308e2 0x69424684cf07ce 0x16ec08f80fd0342 0x13bc2798439015e))) (q (q (w 0x1f642948331065e 0x142421e85f10eaa 0xaac25387b10c42 0x1ec0e381b2823f) (w 0x43c3b580fd00ee 0x9bc1e7822f0232 0x16ec1f383b308e2 0x14ec057868d0a86)) (q (w 0xcbc12e8929069a 0x223c2cf85290662 0x142421e88c30aae 0xaac29e87b10c42) (w 0x1a4c03682bd0b92 0x199c1b58691023e 0x1a54347868b0d02 0x243e21984ee8b93))))))))) (q (q (q (q (q (q (q (q (w 0x1f641b584a7023e 0xd1407449118c42 0x1a0433386951222 0xc9c48d492f8d16) (w 0x89415e831a9237 0x24ce1bf886c9263 0x87434b8483068a 0x199c4888431043e)) (q (w 0x246c497868b0d02 0x22bc34a843d102e 0xc6c04482e49223 0x87c499491b8646) (w 0x1a5c0748441043a 0x13cc0f68806925f 0x120c4978933894e 0x24be34a86210fb2))) (q (q (w 0x1a4221dc43b09dd 0xf6a497c68f125e 0x24d611b845707fa 0xc9c40b88f9125d) (w 0x245a497c911068a 0x21fa48bc6970882 0x129c26684ef07ca 0x1f643d88755122e)) (q (w 0x1e741d182a30c42 0x3f248bc4550efa 0x133427981a50246 0xb0c25388bb015e) (w 0x245c34787a50742 0x24bc1d182a9054a 0x18843ce87550fb2 0x1a04345877d0f62)))) (q (q (q (w 0x244434886950cce 0x31415e834c8743 0x44a48bc5771223 0x604105492f8152) (w 0xe8645783a0926f 0x116c49cc23707b5 0xf941f3868d076a 0x23e4294868f08d6)) (q (w 0xc8a49dc2ab0a12 0x24ec492493d8732 0xc8a492c3270862 0x8941cc893f814a) (w 0x1a3c1d583b504de 0x2484346494191f2 0x25042bf845b1243 0x14a434780e9043a))) (q (q (w 0xc9c1a2850911f2 0x205c3488697124a 0x3a634a83a10d26 0x3f425881c7099d) (w 0xf3c2388119021e 0x1a3413783e7045e 0x1d5444786670d16 0x1a4428485290f62)) (q (w 0xed422d857e821f 0x150c2dd83b3021e 0x10c421c853b015e 0x1a3c2e4821d1276) (w 0xd14340868b11f2 0x205c1978331064e 0xaac34a83a10d26 0x15fa074c0e90d22))))) (q (q (q (q (w 0xed449a410f843a 0x9be03e82d08233 0x23e434784551219 0x92c23c4543864e) (w 0x150c07445c9849e 0x95423d40e9902e 0x464031454388fa 0x1864137834a8233)) (q (w 0x1d5e22d875684df 0x116c1da810f1251 0x3a421e410f868a 0xf940c0847e91f3) (w 0xecc14a83cd124b 0x18a42c585bb04de 0xa94156821b015e 0x13bc1d184af0546))) (q (q (w 0x223c2cf87d90f3a 0x8fc3d886210efa 0x46403186970d1a 0x1a2c20484550882) (w 0x10c418286930d02 0x13bc22686968233 0x10c417382ed0446 0x9bc19d857684df)) (q (w 0x1f415482a51226 0x1f643ce834f0746 0x18843be82bd0b3e 0x46434782610f4a) (w 0x46618286810d16 0x1e741d182a31129 0x464310877d0b3e 0xe84349869501d2)))) (q (q (q (w 0x150a173c8f90d22 0xab431484550302 0xb9c3be879d0746 0x3a447c86910232) (w 0xfb2173c6950742 0x18a417684cd07ca 0xaa415282ad1226 0xd3c1d1807d0546)) (q (w 0x1df43aa859f0f3a 0x9843d287b10c42 0xc1408c82e70d1e 0xe8434a86810d16) (w 0x46647c869101d2 0xa82173c3b50b25 0x1dac28d834f0062 0xecc18883d30026))) (q (q (w 0xa9405787df0b76 0x167c2c3879d0746 0x18843be87c7111e 0x230415f82c90f62) (w 0x2256346858b8456 0x18c10f823f05ce 0x1a0434584090882 0x1a441d086930cce)) (q (w 0x1a1446082bd11f2 0xa82494c0e90232 0x24ee1168311001a 0xdc15482a50eea) (w 0x1e741a784150746 0x1f1c2cf85cf0b0e 0x9843d886210efa 0x1a2c21889290d1e)))))) (q (q (q (q (q (w 0x46434288c10cce 0xed4346441581d2 0x87411f857f0b16 0x1a2c204845500da) (w 0x1a4c1a286670d02 0xec22c5c8c1057a 0x24a615084170456 0x24ec28d8031006e)) (q (w 0xa9405787df0b76 0x1e741a783a30552 0x1f1c2cf85cf0b0e 0x9843d886210efa) (w 0xafc20a858b0d1e 0x46434288c10592 0xe8433386810d16 0x3a647c869101d2))) (q (q (w 0x109a08cc4af09dd 0x105622d83a1876a 0x69e26981a70965 0x162e25d82d70935) (w 0x1d2a0d3c1a70999 0x3a21a3c30d068e 0x168434b40e9915e 0x9fc13d829a91f3)) (q (w 0x142c22a88c89283 0x11ec0bf82ba9287 0x8844a1894588f2 0x13341f2886d043e) (w 0x250e34a84fb094a 0xa8c15687630901 0xd400685228ec7 0xb4a4a3c29f0536)))) (q (q (q (w 0x2526186831100f2 0x1e416989470b1d 0x1d5a169c30d0622 0x23622c7c06307fa) (w 0x1044347494b838a 0x252411282950b1e 0x1f7c2dd85890762 0x1a0434582a9015e)) (q (w 0x163e34984310d1a 0x2536154822705a5 0xfd63d8875507e9 0x250c27d82f710d9) (w 0x16562ca894885ef 0x250e11182d900d9 0x1a5c4a7c3650f69 0x122c03f82ce92a3))) (q (q (w 0x1d644634953891a 0xd741af827104d6 0x9ac21348c7872a 0xbf446749558886) (w 0xe54220885f10da 0xa6c01a826892af 0x16844a84269853e 0x1e3622a878c92a3)) (q (w 0x88c00482370efd 0x25661ca826b04e2 0xeec22689350445 0x1dda4adc95710da) (w 0x1dde1f3846b0506 0xa0e141827b0821 0x232e1ca82db1195 0x7140f68181041d))))) (q (q (q (q (w 0x22ec253895d89e6 0x1a5c0bf87e092bf 0xe8c156862912be 0x18843be87d90f3a) (w 0x254421e86910d2a 0x258629285cc92bf 0x14924b1c26b1285 0x48c2e68965834a)) (q (w 0x1d941fa84f3099a 0x18843ec87b10eaa 0x12bc2c7890487eb 0x1a2c346845707ea) (w 0x1a1407486950cce 0x1f1c4af843d0d22 0xa8c31085cf0f62 0xab431482a50552))) (q (q (w 0x25443be879d0746 0x1f644ae876487eb 0x12bc2ca45cd8c42 0x1a2c1fa822b0b9a) (w 0x1a1407486950d02 0x1f1c4af843d0d22 0x18a415282a90f62 0x1df43ce83a3055a)) (q (w 0x249426643f592a2 0x241622b87b10eaa 0x1a441fa88090d2d 0x20721fac951087a) (w 0xd7c136808b104e 0x9b61ca88c906ba 0xeda40ec3950f11 0xb6c24d881d0c0e)))) (q (q (q (w 0x173425284a70d26 0xff43e945cd872a 0x233a40ec85f0f1a 0x24d43e9895b066e) (w 0x2414252881d0776 0x232219bc3950d2a 0x30217bc2f7089a 0x1f4c016833b014a)) (q (w 0xeb424582bd05ee 0x7141f2878d0d1e 0xe5434a8765099a 0x1a343d887550be2) (w 0x16ca17bc483066e 0xbde17b84a5089e 0x1ed419bc4f707d9 0xf943c683b70936))) (q (q (w 0x1ec43aa8905099a 0x8dc18d43ed85b6 0x9b448a87d30eb2 0x246424d849f076e) (w 0x1a4c16d83ed094a 0x18a42e6869705ee 0x1e741d182a3055a 0x1a5421e86910efa)) (q (w 0x1a1c1fa839512a2 0x1e3c1d2426d81d2 0x8dc49f42f789e6 0xfd6193857687db) (w 0x10ea27bc3950a19 0x24ca21dc0af0bb6 0x16ce34986210fb2 0x1b410e821f0709))))))) (q (q (q (q (q (q (w 0xb6c1fa438585b6 0x1a1c40b89510b66 0xfd634a826d01d2 0x1dfc191892f07c1) (w 0x1f4c1be823707fa 0x16ce22a839512ae 0xc722e6c13b0a01 0x17343e985c910d2)) (q (w 0xd5443645cd872a 0x9ac13885cd05aa 0x16cc1dc84270852 0x256a1aac4550882) (w 0xe5449a87d3119e 0x254c03f87dc8b67 0x1324086848b091a 0x19f41e683d3005e))) (q (q (w 0x23bc05482250012 0x1a041fc831f0636 0xcbc19683270cce 0x20ba03fc687072a) (w 0x240c88105005e 0xc8c05480a70cfa 0xf341e78225045e 0x122c24884c90956)) (q (w 0x1a2c03f82bd05ba 0xe5419386670d02 0x16cc34683ad0d0e 0xeec3d8888f0be2) (w 0xc9c34983550d1e 0x1a1c34a826d102e 0x1fe1fa869701d2 0x1fc054c2db0aed)))) (q (q (q (w 0x3a43438817064e 0x8dc3e9407f84da 0xd561ca831b118e 0x11ac11183e51271) (w 0x116c2138431088e 0x21b41f687d287eb 0x122c264846b0862 0xb544ac83f50756)) (q (w 0xc9c1aa82bd05ba 0x205c3498695072a 0x102408f86971242 0x1a1c33386810d16) (w 0x17c434a826d01d2 0x254428485290f62 0x1a4c03f86910556 0xd56253890e823f))) (q (q (w 0x8dc3a587d311d9 0xfb61ca831b044a 0x1f4c111845310d9 0xfb416a893f046e) (w 0x1a1c40b8395064e 0x1df42c3826d01d2 0x47c34783550d2e 0x1a4431087d90d26)) (q (w 0x248434a895100fe 0x47c34783550d2e 0x18843ec86950d26 0x1a444a885090a52) (w 0x205c19380a900fe 0x1fe13680e90d0e 0x22054c27106c1 0x1ecc1d040e9813a))))) (q (q (q (q (w 0x127208fc45b076a 0x93c1ee426d894a 0x36c1b0435587c6 0x87410f837e87db) (w 0xe84143857e87eb 0x8e419143a1876a 0x111e0cd81ea87f3 0x1e32229c5c90635)) (q (w 0x1104229825304ae 0x234171445388aa 0x22c0df45b386c2 0x1736443820a8b93) (w 0xc322edc467099d 0xaf4186477f8456 0x10cc0f685cc8f67 0x14a4348868f035a))) (q (q (w 0x20406141ad8a12 0x4cc0f440818182 0x10e423540c183ee 0x246a153c2a70187) (w 0x246a2e6c21f0496 0x234a3eec21f046e 0xd821fec45707fa 0xeac136427584ea)) (q (w 0x1fe03f868884db 0x19243ce8379074d 0x1e743fb481d8efa 0x221e1cb860690d3) (w 0x8ac47885e7053d 0x14243cf844b0d1a 0x1a2444386910556 0x1643e245e7872e)))) (q (q (q (w 0xc4c04980eb01de 0x18a42e5811d090a 0xa9415680af0876 0x1e74194832b074e) (w 0x22f43e3888f0fb2 0x8ac3d886210efa 0x1a2c231844b0d1a 0xe5c03f84c70d02)) (q (w 0x21a43be411d8812 0x47608e86910556 0x83221dc3970895 0x231e0e888698302) (w 0x234e07988cf8c52 0x47403f88ed8c92 0x476349869706ca 0x3b407780a10f89))) (q (q (w 0x8ac14f804b11e3 0x14243cf843b0d1a 0x179c08e86910556 0xfe208ec3970d12) (w 0xaac40e43f98166 0x10ee34b88870d22 0xd840758271104d 0x3cc47b45e7872e)) (q (w 0x1f14059864901de 0x10ee1cb843b0bce 0x1e541ab88ef0f89 0x221c348843d064e) (w 0x474342843b06ca 0x1f7a08ec3970d12 0x1df221dc2690af2 0x10043c6452b8a56)))))) (q (q (q (q (q (w 0x179e15182ab0d22 0x18a401681d10101 0x2061d180f3064e 0x1df43ce85e7074e) (w 0x1ed41b287d30c92 0x1a1c344807f023a 0x179e45c83f6823b 0x233a40ec1d10419)) (q (w 0xaac348807f055a 0x1df43ce85a1074e 0x1e3c27a48278d2e 0x1e3e1bc81f3074e) (w 0x3b400e805701d1 0x221e156862901d6 0x1a42413c8270d11 0x1fc45cc2ab11da))) (q (q (w 0x192446981ac919f 0x1a5c03f88cf0b42 0x234e025829e919f 0xa7c3e2804b01d9) (w 0xf741ed8225004e 0x1a44219846b07ca 0xe5c3cf852911da 0x1a24467882691db)) (q (w 0x9c0894827823a 0x70a467c3dd07b6 0x8ac34248f7833a 0x3fc01383d30646) (w 0x63c33e80b10386 0x1ed441340b18306 0x1fee22b87fa904f 0x241615182ab0d22)))) (q (q (q (w 0xe9c47684570359 0x1a3c284877d0f3a 0xd9403f890500fe 0x2c443141ad8d2e) (w 0x36c3e2867f0c92 0x221c19380b1818a 0x1a5c1cb83a7117a 0x18843d487b1111e)) (q (w 0x234a431c77d0f3a 0x221e3ca80ed0456 0x22e41d183270162 0x1ea43cf879d10c6) (w 0x1884284877d111e 0x6b434683ad0f62 0x1a3c1cb807f0d2e 0x74427140b186ca))) (q (q (w 0x10f4431c327035b 0xc9c27048d380fe 0xcdc26e48ed838a 0xc9c34886290802) (w 0x22f415182ab055a 0x1e7403f8365074e 0x22e404043378efa 0x19243be879d066e)) (q (w 0x209c1b280b10fa6 0x1a4c03f811d0776 0x88a040c6870d12 0x24e2058c339066a) (w 0xca41d1411d87fe 0x934307433586e2 0xcfc111433787b6 0xa2c3a643398682))))) (q (q (q (q (w 0x16cc1ae460f85f6 0x1d360e882088b67 0x179a413c17d0a85 0x22c0cd45e78242) (w 0x24660f2890f83d2 0xf94200846b0d21 0x248622d83b89237 0x122a492c25b0b65)) (q (w 0xf6a497c7b10be2 0x212c189493387ca 0x314225868d0456 0x1df42cc85a5069a) (w 0x1a4c040836b058e 0x221a425c6890d2e 0x181c34882ab122e 0x161c2d2844b0d1a))) (q (q (w 0x1a24040836b0efa 0x212e42586850d2e 0x8b415589470625 0x1ec070876b0d22) (w 0xebc2458491094a 0x15cc1638667078a 0x1a2c12e80af0b76 0xf941e849178d02)) (q (w 0x1dac252801309ba 0xc4c218807709de 0x1a341dc822b084e 0x17c412d834d122e) (w 0x161c2cc85a5111e 0x1df43d888c30c1a 0x247c19583290ebe 0x1fc333868b058e)))) (q (q (q (w 0x1a5c1b584090d26 0x212c28586890102 0x24d41cc8684926b 0xca448b484b9096) (w 0x247c1a6834b0656 0x16642d285f1115e 0xb1c3be87b10b0e 0x1024349808100fe)) (q (w 0xe6422549178d12 0x245e48b8685126b 0x1e322e9c5d30101 0xaac1e8869107ca) (w 0x1dac4a380130546 0xca403b825d0ae6 0xd341a583130656 0x1a2c163822b123e))) (q (q (w 0x16642c386670d02 0x1ec4447877d0b4a 0x11f2009c6930102 0x10a4142878d8272) (w 0x110422a84270afe 0x1a444918080923f 0x1a141a283b9123e 0x1a3404085d30026)) (q (w 0x4e344884b122e 0xaac21984850bc5 0x1e9413086910f42 0x1a3c349808106d6) (w 0xdc21b8568890b 0x105c208822f0452 0xfec34683ad079a 0x223c2e78619090a)))))))) (q (q (q (q (q (q (w 0x188416182cd0b4a 0x1a2c3d2877d0f62 0x1a4c03f86670d02 0x2041b5868f04c2) (w 0x115c3e5422987ca 0x10cc34889450a16 0x88425284ef0862 0x1a1444b84dd043e)) (q (w 0x1d7c15e82c70c1a 0x1a3c349807f0f4a 0x1a5c114808106d6 0x8d2114c0130d12) (w 0x1e9421e82c70486 0xfec348874b115e 0x1fc3338681078a 0x16942c3868904c2))) (q (q (w 0x204009868f0efa 0x241c3d242358d26 0x8941158685115e 0x8d434683ad079a) (w 0x1a3c34987b1111e 0xf9434480810026 0x11ac12285e6846b 0x1a44155874b08de)) (q (w 0x1a043458431089e 0x222a242c3c5098e 0x115c23c83db0546 0x1f74285811c87b7) (w 0x242c1ed8690823b 0x4741118277090a 0x169416382c30d0a 0x1df43d285e10b0e)))) (q (q (q (w 0xeec34983450ebe 0x204009868f04c2 0x137425e85d30d12 0x476114807f046a) (w 0x60c0ed81eb0cfd 0x49426e84a5091a 0x173c1a78417018a 0x1ec431085a50be2)) (q (w 0x47434683ad0efa 0x1a4c03f82350ba6 0x204009868f04c2 0x47616188848027) (w 0x17920f5c33d0d09 0xcf403f422987f6 0xc9c1248684846b 0x1df42d285990026))) (q (q (w 0x4c19e86930102 0x112c347424980fe 0x926040824904c2 0x1a4c04083991211) (w 0x9261248013064e 0x24c1edc0c501cd 0x92434444858096 0x174e163877e8493)) (q (w 0x1a343be859903d6 0x1a4c04083270492 0x174a009c01300fe 0xc5c03640818372) (w 0xed422d824d066e 0x93c19041eb8eae 0x93c18d424980da 0xc5e16d839500da))))) (q (q (q (q (w 0x47e1ff8963023d 0xa32190c3851195 0x116c1ff80630742 0x18c3e9828c870b) (w 0xff612983fc87ff 0xd722f1c3990f95 0xa322f2c28f0512 0x23e4344475786fa)) (q (w 0xe542f280b08eff 0x10cc47f45e585b6 0xfec1ea86910936 0xf9412787cb120a) (w 0xc6c1b286970d1e 0x1fec14582228f43 0xa9430547dd846e 0x24ec30c82a10552))) (q (q (w 0x169411582610746 0x1a3c2d485870b32 0x1b43af877d0d1a 0x199c345825707f6) (w 0x10f4348801300fe 0x8d434288c1057a 0x182e193868906d6 0x1b40f5823f1129)) (q (w 0x199c340868b0812 0x230415e80130906 0x24a23fdc3270d12 0x2bc01b80310b76) (w 0x186415482a50eea 0x16942e783a31276 0x18842d485870b32 0x1a3c130875f0efa)))) (q (q (q (w 0x230415f860b0ff6 0x1a2c1b582350d0a 0x4c24186670d02 0x9a2305c3270d12) (w 0x11542b786910556 0xeac1d984270b76 0x165c3cf876d079a 0x1054346822b061a)) (q (w 0x250c15e827704d6 0x120c204806d00c6 0xaac470456f8d0e 0x8ac3d9849a9097) (w 0xfec3d9c68d076e 0x17842cc884b0d22 0x15bc347875f0efa 0x1fc1f2825709aa))) (q (q (w 0x4c30583270d12 0xb4a26ac2350d0a 0x10f42c3859906e2 0x15be155822b0efa) (w 0xc3415e834100d9 0x1a3411581b9064e 0x1a14009807f03d6 0x179a442c4d5046a)) (q (w 0xcd42378375129a 0x10cc425856f087a 0x1d7c2f085a90556 0x15be3be85990b0e) (w 0xc322f3c3270605 0x10441b8829504de 0xa9423c84310b1e 0xcdc1d585e70546)))))) (q (q (q (q (q (w 0x120c346845707fa 0x1a3c34b8685064e 0xb4e19a82d284df 0x1fc34488b91179) (w 0xff41b8859487fb 0x8ac16982a9054a 0x173c2b7869104de 0x16a430685870b32)) (q (w 0x1a3c3af877d0c42 0x8d434284d5110a 0x1a0434586970c16 0x4c24184c70cce) (w 0x9be193868900fe 0x165c1d5876d0799 0x8ac047830d093a 0x1a3415e82f305c2))) (q (q (w 0xf9412b838500da 0xb4e34284b7064e 0x1fec2c38599068d 0x8ac19386890efa) (w 0xd1416981eb0d1a 0x1a14009807f04de 0x217c34842e1846a 0xb4c3fd82e106ca)) (q (w 0x4c137807f096e 0x8d61a282350d0a 0x8d4343834107fd 0x8d6009826f00fe) (w 0x1fc19382290d11 0x10f448a86908453 0x1fc25b83270d12 0x22bc169c01304de)))) (q (q (q (w 0x22bc3d242e18d12 0xb841db849b057a 0x1fc25b86890162 0x8d4347801304de) (w 0x115c43f892c85c3 0x10f415e82a30d22 0xc9c34487a50746 0x4c137807f096e)) (q (w 0x8d4347875f0b52 0x1ecc34488af0452 0x1df42cc82e10d0a 0x9bc03f84b7064e) (w 0x1d5a114c2350026 0xce2170c0b10bca 0x7a2169c07f05a6 0x1f5c146434781b6))) (q (q (w 0x9bc25b82d306ca 0xc32169c07f0026 0x8ac24d82bd0372 0x1a14169868d076e) (w 0x8d4114868705c2 0x4c193826f096e 0xa8c43f41b980fe 0x16a430683a309de)) (q (w 0x115c252875f06d6 0x10f434883fb01c2 0x1a241b581b900fe 0x1a3c218810e81c3) (w 0x1694155884b08d6 0x1d7c3be86910bc2 0x4c03f83e507f6 0xa6a114c68906d6))))) (q (q (q (q (w 0x1f448982a90486 0x1e9421b861905d2 0x10c4087868f04c2 0x169426e84a509de) (w 0x1d7c3be860d0b0e 0x4c24186810d16 0x1a241b581b900fe 0x126a070c22901c2)) (q (w 0x1a3c1db87a5057a 0x6ec475867c821f 0x9240c180930377 0x4c0e281b9093e) (w 0x4cc2ef867e846b 0x142c44342498856 0xd2c062825b0492 0x10c411a82bd069a))) (q (q (w 0xaac425891b0d1e 0x1a241b586910806 0x161c3af85e10d0a 0x384346877d0b4a) (w 0x6e427083e50d2e 0x96c124423580fe 0x18c15e834d0696 0x1004087845500da)) (q (w 0xdac03f8013046a 0x3843be85a50d12 0x5a410740638d2e 0x43e0f682ab08e2) (w 0x1b415e8493124d 0xaf42f1406d88aa 0x1004036868f0f4a 0x13cc218810f0d22)))) (q (q (q (w 0x18c25284d709de 0xdac0dc807f0026 0x18342f086850d12 0x3843be85a50ebe) (w 0x234c031c69707ca 0x38634b868906d6 0xdac0368455104d 0x90c489420f8026)) (q (w 0x1d8c1d1829b05d2 0x1e9421b861900fa 0x1a44107868f04c2 0x1294277843101c2) (w 0x161c2d2806309ba 0x1d7c3be85a90c1a 0x4c24186810d16 0x1a5c1b581b900fe))) (w 0x638d12 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(9,73146432130135150645723182),(12,130868802688602808906743815),(49,5111598061942986884599213598425134),(54,3858362436445569340239903374391917135562235950),(63,74959820859557094407782446),(64,2596433186609757704566984049025086),(84,8670969634721742667915),(87,14942313105852063088706),(88,136903762043084),(91,999919527894032538),(96,15772115098),(97,111225898334040836526440525),(110,8191340772507713495179),(116,10134569094),(126,1819509228529057826),(135,911179484224617602076444844093),(138,4612122917624927993888),(140,114852675792889122365603925),(142,2332724719933924086383570313297926),(143,616567590478680145987085123630),(149,2170465435547780508135207559380998),(202,14899396747),(211,7627107077052457967525339046019156),(214,16712007896),(215,38689094629935189986885658),(220,65590645757543718303809582),(221,251838696527413318071902765600281073139734),(222,209465555796030),(231,826976288808761382545797021775),(245,73450914556265487559671854),(269,14794739153262386675778),(276,38718451044695942243840723069639835694),(281,12027664488512367419398),(307,12175328513094859710474),(308,6775141880085588885621298107613254),(310,133602609111139),(314,70730351792736861997449354),(321,1630361895557636173),(326,1139547611231781084),(328,100949475365906288218857546),(329,8892402629995448893585),(339,111225898334040836526432333),(359,12470404365078758055954),(360,12470512451469814947858),(371,76171477315286115515269330),(379,2596457949339663019897467078934560),(384,14832328853),(385,7139839022309297652152505134088238),(395,601709892081766318493719183406),(400,623995230714329368995091038254),(410,871548477895258300936702566480),(411,8781695141208057913558),(412,16711885004),(419,120409141239978),(426,1071983720075436198),(448,16913244378),(449,95666169651246),(464,73451025254746528289628378),(471,194620672491619),(472,194621209362531),(473,194621209395299),(493,10067492891),(502,999920078253801659),(506,14832845001),(507,13282196222757367775272),(508,1040453574210543751),(522,1094504467595583690),(527,38690238436163497690366014),(541,3724368744495445259213762556098501381221564482),(542,316946805790553202896428195902),(543,1639378441600868428),(547,8929066404872709161106),(549,15772475614),(553,76473450479736795956920521),(578,1812127759),(579,4237612590691432268232205114605303443436822557),(601,13724936101522781667380),(602,13724936103172250435636),(635,15973703895),(636,136355885326525),(641,692768060512525927779841912780434819520305794049133101066),(644,233105055793214),(653,14351864145614343323654),(654,1612413468148555846),(655,1747451634491129890),(656,14942159955973048975366),(657,15089733908562725388294),(658,1842027226665910306),(659,131404257419407),(660,3481969),(661,38689205319407381120532512),(662,3547451),(663,122056126636171),(664,1787984031137464354),(665,3186967),(666,1801487131491844102),(667,3318039),(668,1805998429646946338),(669,14499591248083033849922),(670,237503102304318),(671,3187043),(672,122057535996043),(673,1085498367919333552),(674,91580374014819517065412634),(677,166584602312766),(678,2744623),(679,3547439),(681,11621728020403931463718),(682,20771479616325677961960456857401491490),(683,3547447),(684,249),(687,2842939),(688,114852675792889122835365948),(690,136355885244595),(691,14647165200672710262850),(692,2028448957264014187361744988487686),(693,3285347),(694,3285357),(696,277331515939669829996165791810),(697,15052993570294320398402),(699,14497276114),(700,3187019),(702,3318099),(703,8781713157805590659276),(704,2842959),(705,14899331095),(706,38689094494810157191938074),(707,3514703),(708,3187027),(709,1139544311555875029),(710,94905289007684416478355482),(712,1949915),(713,9298276039463033012434),(716,3514711),(718,7728028900814753372589206660644910),(719,3416411),(720,783695061149524014),(721,13208413754460270772294),(722,3514715),(723,8929296118144344219787),(728,837765192430837806),(729,73148203431966121018425546),(731,9187316319954550644782),(732,12617908281),(735,16040247435),(737,74962293209729256948105416),(738,6826088023829811150988),(740,828762947153215635),(742,73148203422957272563327177),(743,3416427),(744,3481963),(745,846785747288966696202599587919),(748,837771247530205330),(749,930969599633468180381940777009),(756,184176788357182),(759,3416435),(760,3449203),(761,287236849347507371761057022026),(766,1121531013027561648),(768,119860459298971),(769,14056995511447220584504),(770,16712106200),(771,16175161566),(772,316950433158366405036788400176),(775,14832836817),(776,1094495120404332698),(777,13872496542763753201752),(779,103916264439862),(780,12765709902292852490266),(781,38689795678274732618809406),(782,13577348635934796931113),(783,133605831188693),(784,228707009282110),(785,133605831123122),(932,783705507583754289),(933,12322934001327489499206),(934,2039996),(935,3383655),(936,2548015),(937,1117019159009239136),(938,3449209),(940,14564384972),(941,13613976375965979590670),(942,837771247395266618),(943,227057741840446),(944,837771243838496826),(946,38690090862203211029659704),(947,194072393007166),(948,38689205319405182097276960),(949,2028466290842674116885172300431366),(950,3481959),(951,1914086473058533414),(952,316949224343254281396377288766),(953,1661885444017373254),(954,2028466291749516060052333485178886),(955,33615965075103633936962293803352315611877976113218),(956,91277699689437103546294314),(957,1080983764853334109),(958,235304079048766),(959,138550142804014),(960,14631485535),(961,91277847263391892245962766),(962,1094477525801844870),(963,14020088512500382261301),(964,16175128798),(965,8781713157801831948427),(966,1085498367919390891),(967,2596457946921811380661609713369117),(968,14899929230),(969,14899929242),(970,999894785123336238),(971,1761434),(972,96217066496134),(973,6715272446999947296814),(974,3514721),(975,3481935),(976,1544941851312721632707822438010544921333630387426062622766),(977,3449143),(978,316944992291134308760995618878),(979,104879037654952797627088928),(980,3416379),(981,2596457948433337590067418693591069),(982,184),(983,139104060383445),(984,230906032537662),(986,2072796),(987,8966117539351138853062),(988,3481903),(989,15680011712221449338894),(990,1753183),(991,1237087),(992,1261663),(993,120406926311558),(994,14698111110),(995,3449175),(996,16980541660),(997,8486502191785355919560),(998,38689094494803559316766734),(999,1540271),(1000,2072751),(1001,139103053766856),(1002,1117010367546597430),(1004,3416445),(1005,981902380739748019),(1006,75264524642107218516934855),(1007,14315123807345938333762),(1008,2072752),(1009,134156727500883),(1010,14899429523),(1011,14899699859),(1012,1139547611231617208),(1013,12550865074),(1014,12550627462),(1015,981886983751155847),(1016,1139547611231699122),(1017,1094504467595583658),(1018,122060488753299),(1019,106390194929469984248299552),(1020,3383631),(1022,9298280537558256320614),(1023,16644055165),(1024,16644964481),(1025,8322285614),(1026,11474154063415671570446),(1027,1974460),(1028,2072817),(1029,8486484121853924925523),(1030,8929260079443331440723),(1031,13208413754460270542886),(1032,1053905541636317280),(1033,9150670558927857172656),(1034,1040449724778430602),(1035,9150548926544216793134),(1036,138553095618653),(1037,130857655943357),(1038,2039984),(1039,8634076146023963771018),(1040,8486484158686758821927),(1041,15200693644016407478328),(1042,118207634555014),(1044,2332742054721694172326636405776398),(1045,1785951),(1046,16040878255),(1047,247607957051741242705001398278),(1048,13873000952519625441336),(1049,15704342623),(1050,91277847263391892178780174),(1051,122060220350611),(1052,13651153631026661179442),(1053,120406926246022),(1054,9150422825756194070571),(1055,16241279071),(1056,12214591542),(1057,16912449631),(1058,999920078253867195),(1059,94904920018759747295854618),(1060,91277699689437103479144462),(1061,911162559152462534475478999119),(1062,13208332681418425950255),(1063,6272586602632224104499),(1064,1071985919098314891),(1065,8892402629995381784720),(1066,1071985919098216587),(1067,9335137999664885547178),(1068,11585406492707991732266),(1069,134705007247564),(1070,139102985822269),(1072,1441853),(1073,16712007769),(1074,91277699838055891182370830),(1075,122059951915155),(1076,16174743697),(1077,130854568714382),(1078,9335169527061367455956),(1079,94904919870141509616984090),(1080,13355929156954310008879),(1081,122060220350606),(1082,139102986403949),(1083,15975159623998677336106),(1084,15532964688485360787494),(1085,15435874399),(1086,139100771664026),(1088,1139545411738575036),(1089,91282385311050613408481294),(1092,114852675792884724251983932),(1094,111225898334040836727767088),(1095,3449191),(1096,999917328870465671),(1097,121510599164104),(1100,15200693646216236204092),(1101,102815746965555),(1102,9187577558973267247304),(1103,1914089222441615402),(1104,1507377),(1105,2028404386284037923460473700827142),(1106,15200693646216236073020),(1107,15975159623998677336090),(1108,981902372282785819),(1109,1540153),(1110,2028466291749552967052931537059858),(1111,783679667718283310),(1112,8966117539351138853014),(1113,1666466560019808338),(1114,8966135555399117086874),(1115,91819623989391),(1117,316950433453550339013697060920),(1118,38689205319407381657403424),(1119,122055858200711),(1121,4612122917624525439038),(1122,85222285721734),(1123,16712081553),(1124,8634076146574324023500),(1125,1094495670428696791),(1126,1004402780179947574),(1127,8781695141208057626798),(1128,118207634620554),(1130,124524082331787358938792016),(1131,14898389015),(1132,1507389),(1133,1532080),(1134,783688464079659054),(1135,1974459),(1137,7139839022308854930294736373350446),(1138,111225898279994892219064399),(1139,871548476862227118711013711904),(1140,1139547610761887957),(1141,38689094494807957900247062),(1142,136905572950073),(1143,999917878962176135),(1144,14899961998),(1145,38689094494809606832078874),(1146,122060287410311),(1147,8929061901822569136274),(1149,15975159621249294188566),(1150,138550143098926),(1152,1540145),(1153,8191322758105713991815),(1158,1949911),(1159,8929070911221921112234),(1160,12766097243746845032539),(1161,2312442308819152052944432278290450),(1164,1089974476467519658),(1166,596759038729467245395094134830),(1167,1139543212648317146),(1168,133056947904739),(1170,73148203431966121018425419),(1173,1643868843061608482),(1175,38689906390261073732845630),(1176,999917878961135687),(1177,1071983720075411561),(1178,15772475607),(1179,16174776465),(1181,846851935645522180025751257095),(1182,118761685827734),(1183,122060287959238),(1184,12322848430735546228806),(1185,73450914497703847856029742),(1187,67963555842068352477073370509482319890),(1188,6937420966373282454330931436748870),(1189,499769),(1191,2072669),(1193,916177787583101432530488442964),(1194,8892402629447102718157),(1200,1625854444552126498),(1202,15089887045796080451618)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2571229,get4 s2571229 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2571229 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xcac194825d015d 0x16ec15e830d0696 0x120c20483b30936 0x3c2b440e18756) (w 0xb2415482a50062 0x73c30c82a1057e 0x161c1b582610f4a 0x83e115877d0b4a)) (q (w 0x1a42036c40100d9 0x13cc218806d021e 0x38425284d709de 0xf341e8820f0d1e) (w 0x16642d2888f0456 0x1ec434685e10c1a 0xf94114875f0efa 0x4c33386810d16))) (q (q (w 0x1b6344836b00fe 0x1b40dc81ad00fd 0x138c0e688ce80db 0x1a5c036806281c3) (w 0x232c18b87a080c7 0x1a1a036c39505b6 0x4c0dc80630642 0x128c0c181ba821f)) (q (w 0x10cc34887dd076e 0x714277810f0d1e 0x137427184a50972 0xc6c18f809300da) (w 0x1fc46582db072a 0x1a1c34b81b90d12 0x1d7c306801300c6 0x8ac28e895480db)))) (q (q (q (w 0x100422a868d1286 0x1a32087c3e507f6 0x15ec134822b023e 0xa9c19a832b0ace) (w 0x43c34882ab087a 0x1fc340868b0812 0x18c34386970d12 0x1d7c2f085a90026)) (q (w 0x1ec4447877d0b0e 0x18e1f2806d0d0a 0x43e0dc860500fd 0xa6c48e8475040d) (w 0x13cc218840b03da 0x43c25284d709de 0xfec346822b079a 0x18c347884b0d22))) (q (q (w 0x1a5c344807f07ca 0x161c3af860d0bc2 0x1a143d8888f0efa 0x6e403f81ad00da) (w 0x12dc30240638efe 0x18c00981b900db 0x113c27e401380fe 0x126c3ed849c80c7)) (q (w 0x43e0f9848680ff 0x47e10f84bd1139 0x6e63ef857904cd 0x122c24881a30969) (w 0x6ee25e82228347 0x88a0e6c44909f9 0x15d2107c7d311d2 0x4141e742298a76))))) (q (q (q (q (w 0xa1c449423587de 0x99e0bd820a8493 0x9a63be85a5069d 0xc7a137c1c50361) (w 0x51410542a785be 0x382164c17d08fa 0x17e2169c50b07f6 0xcb41d442e1815e)) (q (w 0xc860968416862f 0x133219ac2f305c9 0xb1c18743858bfe 0xffe163830c87fb) (w 0x782205c0ab01d5 0x4c34144798abe 0x121e0fe82088027 0x140427f844d0375))) (q (q (w 0x11f20ddc40103fa 0x1a44200c44f02fa 0x124e28986970a32 0xa2c27e82ff0445) (w 0x95423b81bb03fa 0x11de0be847a84ab 0x1a542498255089e 0x1a5c28c86910a2e)) (q (w 0x13f2249c6890a26 0x11cc23a81fd0bfa 0x13ec30784dc88e7 0x1a5426c820c88eb) (w 0x173434244b98a2e 0xa2c2f98223058e 0x12e40fe850106ca 0x12dc25e8693075a)))) (q (q (q (w 0x113c2408475094a 0x1a3c130847302fa 0x124c22b84550d1a 0x144c34a86910d2e) (w 0x1a1c34485170a32 0x14b40f044758d06 0x11d623a80128973 0x12f60be844f0901)) (q (w 0xd0434a41bb8376 0x1a540dd87d30a2e 0x1a5c28c86910a2e 0xbcc46441bb8a26) (w 0xd0622684410446 0x19f42fa818f114d 0xeb40ce81bf0916 0x31415e82dd0632))) (q (q (w 0xd74346868f0cfe 0x129426c85b306c2 0x115434981ed03f2 0x140427d828508ae) (w 0x83c23b87af051a 0x94c30782550682 0x1a5434886970376 0x4c28b85190a26)) (q (w 0x12f20ddc68908ea 0x1a4434b840108e6 0x145c28c85130d2a 0x4a0dfc0130d12) (w 0x9540d6420f91fa 0x1a440df820f0376 0x6ee34480130a32 0x4c0dd83830d29)))))) (q (q (q (q (q (w 0x142c24980128377 0x50427e40138376 0x6fe26d87ac8377 0x6fc107c257080d) (w 0x137c17e84c2837f 0xde42ce84f284ab 0x141434984a70c92 0xc0a146c1ed0026)) (q (w 0xf9c23885eb0f3a 0x7ac341868d0556 0x5a41938505051a 0x11ba0f5c013041a) (w 0x1854294828d91ba 0x10cc324837909ea 0x8340b481eb0d1e 0x8240f680130a0a))) (q (q (w 0x7ae34886950d12 0x1414253860309e5 0x12bc2aa828c85bb 0x13441f983f10962) (w 0x16b4294875509a6 0x199c340868b0b5e 0x238a146c0130a0a 0xa34181c0130a0a)) (q (w 0x82c0b4864906f2 0xc6634881c5064e 0xa3427a846709a5 0x16ac2d687d90eaa) (w 0x19241bc83038606 0x714009850503da 0x156434a81eb0632 0x1a2434b8691037e)))) (q (q (q (w 0x12bc2aa41bf864e 0x3341a641eb8962 0x1a5414688e28633 0x1414105816903a2) (w 0x16da146c1c50026 0xc0c34a434183ee 0x141414681ed0682 0x1a442d081c50026)) (q (w 0x2f417c8090851b 0x24010801b063a 0x1e543f380ef01ae 0x7fc33f8399014a) (w 0x205c19681cb0cfa 0x4c14681d10d2a 0x6fc34486970f5a 0xc7c04680ea8037))) (q (q (w 0xa360f984f4837f 0xbe61f883f30aa9 0x18aa181c0f30d45 0x564089431d855a) (w 0xe5c3504159803e 0xbf4179849a8683 0x10060ba81628707 0x11361b0808d06b9)) (q (w 0x10bc214828904e5 0xb8617081a688e7 0x79223ac4c909dd 0xc7223bc1e90116) (w 0xc7633e869d00b6 0x1632249c2ab0d39 0x129430244bd819a 0x1ee03d812a8987))))) (q (q (q (q (w 0x2226ac18f0919 0x54a26cc087003a 0x4a43ad44e18a9e 0xa1415d44ef911a) (w 0x147605687f489f7 0x17c3de80091056 0x3c22aac38700ba 0x3ba2b7c0ad01aa)) (q (w 0x36400485758166 0x155441587bd0ade 0x15541c38873070e 0x21c00445558f7a) (w 0x15ee0cc84a28af3 0x3bc07680b30f85 0x1ef441583870ade 0x163e126823c8adf))) (q (q (w 0x128a2cac325063e 0xb6c2bd459785b6 0x16863e2882a8b3b 0x77a2d5c11307c5) (w 0x70c42045538aa6 0x21ec0ce88290387 0x14341068457038a 0x1a240b487490e32)) (q (w 0x1aec06a804b0aaa 0x20fc00f805901b6 0x1684010832505b6 0x15bc3e080e3070e) (w 0x70a0cec7bd1056 0x1ea40f188470306 0x4a40ce81530a8e 0x12c2aa86890a0e)))) (q (q (q (w 0x7c06d86bb018a 0x8419282db107e 0x1f0407183870b42 0x6763de882b0ade) (w 0x70e283854502a5 0x15160f987b51085 0x21ec3a4810902a9 0x141c22a845b0e32)) (q (w 0x109a2d7c5550d12 0xeac2d7842f027a 0x156c3dc85f10922 0x63c2a281df0aba) (w 0x67438b88f71082 0xd6c1ab82db107e 0x7c0108325057a 0x38c35d865700b2))) (q (q (w 0x31406d80d50b42 0x1ef42b7804b0f82 0x6764158507070e 0x4244328751036d) (w 0x2164104455b8a0e 0x140c2a381c50f52 0x1ba40b782b502a6 0x4a42ad887b08ae)) (q (w 0x19ac36586e30a0e 0x6741c685550d06 0x42440281b68a07 0x116c374887b02de) (w 0x63c281883308aa 0x10431884470d6a 0x2441f802f00ae 0x184405a88410d06))))))) (q (q (q (q (q (q (w 0x141c1b180890f7a 0x12c0ce838d0aaa 0x3ac00e80931056 0x209436e40b5870e) (w 0x3ac00e80b50086 0x6741c6838b070e 0x4243dd855c816b 0x1ba443d81df02de)) (q (w 0x141c22a845b0a8a 0xe3431885550d06 0x115c4414503833a 0x5bc2ae86e90f72) (w 0x20cc09481c3108e 0x20fc420818f0a06 0xc941ab82db11ee 0x16400f80210c62))) (q (q (w 0x1a0c2d086b50ca2 0xe2c2aa83870dba 0x314025819d071a 0x38c41580d501b6) (w 0xe1c28640b5816a 0xe1c07740b5816a 0x8dc11140b5816a 0x2d63df80b481c7)) (q (w 0x40e0858103105d 0x18b2085c28f06fd 0x63c247419d82de 0x8de092889a8387) (w 0x8a610882290465 0x8ce252832709b9 0x542281c5ef091d 0x63c0d845458a9e)))) (q (q (q (w 0x95c12783228a8f 0x156e02881548aab 0xc9418f80210b1d 0x7c01083e28abb) (w 0x163e15786e08adf 0x1b0a2d0c2b50e79 0xbd417145af88fa 0x16de08487148b67)) (q (w 0x11fa2e6c0a10011 0x77223fc2a307ca 0x177e0ff818503e2 0x14322f1c43309e1) (w 0x13f220dc41b06b2 0xa2421745e583f2 0x95c20142898852 0x16de2db86a28807))) (q (q (w 0x100e20181d109bd 0x112c18a839700fd 0x100e20183830936 0xd640cc8133085d) (w 0x181c22a831500fe 0x126c04783830806 0x11142144315893a 0x18040f4435988aa)) (q (w 0x10a40a2842f0807 0x4cc144822305b2 0x126c24e808f0332 0x126c20d807e85b3) (w 0x106c16d84028837 0x10a40a282d9043e 0x6640998289085e 0xb6624e849b011e))))) (q (q (q (q (w 0x5140f480d711a1 0x7dc0a4441b8332 0x116c44e85550836 0x23c0cc813306b2) (w 0xc5426e849d0936 0x10b20a4c2d90a16 0x4cc0a0813f0806 0x10b401e82728807)) (q (w 0xb6c2018149028e 0xb6422d889d043a 0x23c0cc813306b2 0x51e18a849d0936) (w 0xa820a4c2ab0539 0x100e374872d0456 0x23c0cc835b0181 0x106e28c88e486b7))) (q (q (w 0xd6c2168145068d 0x227410f814700fe 0x4cc1ac82d908b6 0x126c04783150332) (w 0x21dc29e4147893a 0xdb43d3834e85b3 0x190218ac5070a0a 0x2843cc435b82ee)) (q (w 0x3ba26fc0eb01da 0x179e050855580be 0x17ae35c81ff0d41 0x17ce26f85e70f85) (w 0x16c22fac0d50fc9 0x80433e45b18406 0x17e60e585b10c2e 0x58c0af845f022d)))) (q (q (q (w 0xabc23e86aa8bfb 0x160414e46018546 0x1aa22c0c507069e 0x160412d82611036) (w 0x12c0a2815d0c02 0xdbc066813b0bfa 0x1aac13087aa82bb 0x58422e84590d52)) (q (w 0x1ac434e862b02ba 0x141c28286170c96 0x179c2fe805b03fa 0x7dc2fc81cb0276) (w 0xabc2c0415d8416 0x116436086c304c2 0xabc2d7460188ba 0x22dc0b045af8546))) (q (q (w 0x17e4105460382c6 0x1fcc35445f991b6 0x33418a86ad04c2 0x17ac079811705ba) (w 0xe5c31581610faa 0xc7434e850b0732 0x2742fe80eb00b6 0xde4357814b000a)) (q (w 0x17c3cd43158d46 0xc5426f850b10d6 0x51409d81ed0296 0x5742f985ea862b) (w 0xc5409d86030a16 0x185c32587e10d62 0x74446d85f90416 0x57218ec1c50396)))))) (q (q (q (q (q (w 0x3542fe85eb01ca 0x1ac418a831d000a 0x185c3f0864b0276 0x82c2fc81d1038a) (w 0x45a0aec1cb11b6 0x9840b086c10896 0x18b415685810c02 0x12c02d80e50d6a)) (q (w 0x1406a85fd0bd6 0x17f2072c0c506f2 0x142c2f38009007e 0x22072c0e50c06) (w 0x21ac18ac05d00be 0x1b0218ec4df0a16 0x1fe43f9829d04c2 0x1fdc16e85a90d8a))) (q (q (w 0x3cc2d78117065a 0x18b40b086b70bd6 0x142c1cc83970d6a 0x17f4075804b00b6) (w 0x39418e8005013a 0x4ec0a2864d06f2 0x82c0f685070a0a 0x7fc35d87610d8e)) (q (w 0x71446d85f902ba 0x19f2072c1d10396 0x72c0ff820102e6 0x7fe0b980e482bb) (w 0x13441938577102d 0x12942b285ad0eaa 0xad407984fd074e 0x794344801b115e)))) (q (q (q (w 0x7a406d86870c92 0x1a4434a85070a0a 0x5040bd8629100e 0x8ac3b9401b8272) (w 0xc941f3869f08e2 0x112c1d584990d4e 0x96c13086a9085a 0x140435842dd8a0a)) (q (w 0xb7218ec36506de 0x10ac28580ef0042 0x160412d82610d52 0x1a74157820300a2) (w 0x2840f2819b063a 0x36c3f686a10c96 0x18ac23b81e9018a 0x50446f817b0d56))) (q (q (w 0x6c10186af0272 0x8140ae875d03fe 0x72c0e280e502d2 0x11dc301401b83a2) (w 0xbd417240e583d2 0xbfc260415d86ae 0x13120ffc50109fa 0x130216ec49d0c46)) (q (w 0x112421442ff9102 0x12fa18ec45d0262 0xad437442ff85fe 0xdb43324357855a) (w 0x1fb435d44bf86d6 0x1346416849c8983 0x137e35d836d0c99 0x45a282c44108f5))))) (q (q (q (q (w 0x141e0b1816100be 0x14942b2c5bd0761 0x16be130829a8b03 0x20da2f5c2df0b29) (w 0xf822f9c39901a6 0xde438845f988b6 0x7a2300c4bf0caa 0x180e06b80ed0082)) (q (w 0x181622a8457076d 0x182e34f82030d09 0x136607684d903cd 0x1a9a30ac4b709f9) (w 0x180c26c4629875a 0x19260fb820889b3 0x14431546678036 0x98c12e87748cfb))) (q (q (w 0x19fe25287e284c7 0x1c1cb8867103d 0x1a1e30088188d07 0xaea345c13106b1) (w 0xaac1d342bb8442 0x1a3e24a83b88d1b 0x11f424084570809 0x1a46130834e880b)) (q (w 0x186e28884330c35 0x104a107c4db041d 0x15340aa44db8252 0x1c7c28b87468d2b) (w 0x1dbc28446978ffe 0x3341344751875a 0x7dc0f442018402 0x1d5e130873a84d3)))) (q (q (q (w 0xc6e18d824f0f95 0x5cc3adc1fd040d 0x1d8622e850c8ebb 0xd2a3b1c01b0f59) (w 0x117c286439b8736 0xd9443a846e8edf 0xaac3af843d0bc2 0x124e24986aa8ee7)) (q (w 0x1eda0aec08d02b9 0x1444446477f872a 0x14761cc851c8f2b 0x22222b0c50f0ac1) (w 0xe3c1fe47998a22 0x1e6e05088be87fb 0x14123d0c3970be9 0xe440e7450588aa))) (q (q (w 0x174e1c885d2839f 0x244a346c5190d19 0x84c0dc47a7842a 0x2061c880808373) (w 0x1dc2341c0d50d05 0x143c45d47718a2a 0x1ebe1c9893a8f57 0xbe221ec5190879)) (q (w 0xf040f542f9877e 0x40e07a810283d7 0x1dca3d9c51511a9 0xe3c1ff4773871a) (w 0x5261c68148871f 0x10f21ffc38d0d19 0xe443d2443d871a 0xe8622d83a08d1b)))))))) (q (q (q (q (q (q (q (w 0x13ba3c7c5130f1d 0x14543bb44ef8a22 0x1dce28c87728eef 0x8ac1568051053d) (w 0x7448147a58716 0x1ee61d683ce8f6f 0x3c43ddc0030fdd 0x1bbc15686448f7b)) (q (w 0x189415686508f7f 0x1f5e11583d08f83 0x9ca3edc5bd0765 0xb1c36e47dd850a) (w 0x1bbc11587328fc7 0x8f611e83228fdf 0x1fd61ee8355080d 0x2ae05585c90815))) (q (q (w 0xfda205c4ab0a49 0x163c31b45c992c2 0x1cbc1f387428b1f 0x1fee06c80ec8fef) (w 0x129c380480580ba 0x98420b48178dfa 0x122e163848a9033 0x18e22782ff00c5)) (q (w 0x133a227c13d03c9 0x1174072482587ce 0xb6c24d4827826a 0x20ae16d88ee9053) (w 0x10b206ec27101b9 0x224a419c42b1242 0x93618f8325049a 0x7e00f801d0381)))) (q (q (q (w 0x10a20e0c14103fd 0x6f42b048378282 0x19fc27945618a1e 0x1694306834d0cff) (w 0x229241fc77d0ebe 0x63c0d948418ebe 0x11402486109087 0x1b94084869c808b)) (q (w 0x211e3b180128093 0x212e37082610e05 0x79242cc1d1090d 0x145c3b4485f83f2) (w 0x151e3b1854690cb 0x153414e48678212 0x151429e454d82a6 0x1abc08487308a8b))) (q (q (w 0x21d603e849090e7 0xb6c05b824d06bd 0x95c3bf424d872a 0x94c3bf424f849e) (w 0xf5418d424b8496 0x88c124861f0efe 0xd7c05b8611049e 0x20ba127c2db072a)) (q (w 0xce0aa81510066 0xc7a129c7630b09 0x6340db42578af2 0x15e63b1807707ab) (w 0x151a0e1c2c70385 0x17fc2ab84cf0792 0xf263b1875f0a7a 0x1e0c35481090e55))))) (q (q (q (q (w 0x10cc26d458582aa 0x21ee003819890ef 0xa7a43fc1770415 0xabc30448818456) (w 0x11e41a748838a22 0x1b7415586f288f3 0x221e1b880ae910b 0x30a26cc4d901d5)) (q (w 0xde432940c38562 0xdd41b885729113 0x223619888e69117 0x1602443c375110d) (w 0xe8a449c4a70962 0x149223ac88708ea 0x13c244ac1c9038e 0x135244bc46d0996))) (q (q (w 0x3b226ac6fd102e 0x15bc11d489b80b6 0x194a1aac35507c6 0xdac1d343e383e6) (w 0x7b444487988adf 0x2bc44381189113 0x178423580c30566 0xfc423a41198c1a)) (q (w 0x466306811908d2 0x14f2234c58912a5 0x12942f144758972 0x230c306867e8973) (w 0x222f1c36b0ebe 0x17c02e867f8f42 0x13d4206834e914b 0x1bec25c86f8914f)))) (q (q (q (w 0x12e622c845d09a2 0x82a457c0ff02c1 0x4ec45748b790d6 0x82c10681c50362) (w 0xad41bc852a915f 0x5dc31980b50de6 0x22e60bc86fb0a22 0x22a445dc8a501d9)) (q (w 0x1d8c45c48c1818a 0x6f425c48b98ca6 0x144415a856e837b 0x22a4343883e8973) (w 0x14342c883870de2 0x7b428782dd105a 0x1d8c40e820b0dfe 0x15be35b88b909ca))) (q (q (w 0x155c45287810a79 0x63c3b188b7115e 0x1bfc28786b70dfa 0x230412948af903a) (w 0x143c457850b016a 0x1bf40c7881d0dfe 0x15bc10581ed0d6e 0x23aa2b7c69f1172)) (q (w 0x1bec288825311ae 0x22be28580b508b2 0x194c45cc0f30de5 0x5dc319856f1183) (w 0x230646086329193 0x194c02d88b90c65 0x15be2b788c9116e 0x116437d85110379)))))) (q (q (q (q (q (w 0x7b43b1856f016a 0x15ba0dec8c90416 0x6f437e818f115e 0x82c10681ed038a) (w 0x1adc34f87631192 0x1e043ff8252837b 0x5cc3d0881d1152 0x7cc0de81830332)) (q (w 0x20c20dec6b70ca6 0x484267456f894a 0x1ffe1b683188f03 0x58a25ac2ed0969) (w 0x24c07348318096 0x22e606888f2915f 0x13fa437c76310dd 0x1f4438048c9896e))) (q (q (w 0xdb429541bd837a 0x15e412948cb8ec6 0x1d8c29e8557031a 0x72408081b08af3) (w 0x13c2469c51f11a3 0x18ca136c4db04da 0xecc1e748d582d6 0x41c08088a291bb)) (q (w 0x164445448e1824e 0x46407e48e388b6 0xe5c3c486fb0866 0x1b3447186f91152) (w 0x144c05a866d0dea 0x21840f041198de6 0x42408086f70232 0x1d8c0a9815702d2)))) (q (q (q (w 0xcc41d141198bbe 0x178c14b876b11cb 0x7742798183095e 0x1f643d4877d0f3a) (w 0xdac3b185130c42 0x239c0eb88d291cf 0x1bc402a80cf0a36 0xc407683970dba)) (q (w 0x19b437a86cd018a 0x1ea42ef853d0aae 0x1bcc28980b50c42 0x782469c04b0ec6) (w 0x46446988e787c6 0x1ea43be879d0ebe 0x2d429e854f0c42 0x4663b186f30a26))) (q (q (w 0x1bdc0498109036d 0xd2a469c44b01d6 0x147c12d858905a2 0x10c425784b10856) (w 0xdac06784f509e6 0x234c28583970de2 0x3140ed81d911a2 0x1694241866d0dea)) (q (w 0x155c31087d90efa 0x1bcc28980b50a7a 0x4a437c81250ec6 0x144c1b5883e85a3) (w 0x16446a88a291d3 0xfc06a80090016 0x1bd436680eb01de 0x23a437883970cda))))) (q (q (q (q (w 0x8340e281b50126 0x60c470815502d2 0x19b437a86cd04a6 0x2d429e85570a9e) (w 0x49c3b186f30a26 0x116c1da88368017 0x5a40aa81090dee 0x1a7c00581ed0416)) (q (w 0x144c05a853d0a9e 0x4943b187010de6 0x1a1435b81290df2 0xe5c478400b837a) (w 0x94c0c188e891ab 0x822474c5130ec6 0x7b40ea826f84de 0x53c46a86f111d2))) (q (q (w 0xb44005c00b0096 0x1d8c29e85570232 0x1adc0de86850d3e 0x1c043798513016a) (w 0x41c04d41198dfe 0x714299815111d6 0x82c104851f02d2 0x1ea42ef81dd03da)) (q (w 0x1d8c29e854f0c42 0x1bc41cb835e85a3 0x7642b0836506d6 0x1bd4062807d05a2) (w 0x14f42ab88d10cda 0x63c3798513016a 0xeba0ecc2bd0ec6 0x147c0e2853f0792)))) (q (q (q (w 0x4a40f681f10412 0x23440ec88f310de 0x17bc2ab84d5091e 0x63c310853d0f52) (w 0x1bfc08c86fd102e 0x1a7c3b1866d0dea 0x2d435b81bd0d0a 0x46638086f30a26)) (q (w 0x54409080111145 0x4241e783d302ae 0x10540a386f70756 0x13d412d84a50862) (w 0xdac06885e309e6 0x1a7c33686f50d9a 0x223c29e854f0fb2 0x1ea40ee81830f62))) (q (q (w 0x7663b185130c42 0x112c02588490ded 0x764378839701da 0x144c29e854f0d3e) (w 0x1bda0ecc0c50ec6 0x55c37d81090f12 0x3b4136804b0866 0x76437c88a9072e)) (q (w 0x1ea434f81dd0306 0x153c31087d90b9e 0x3143b185130a7a 0xc403b882e83b3) (w 0x54c47581070202 0x8240b481c502a2 0x7640f681d70416 0x19b437a86cd0bbe))))))) (q (q (q (q (q (q (w 0x153c31087a90d3e 0xc63b185130a7a 0x1be446983971151 0x314018812903b6) (w 0x2d429e85570d3e 0xc63b186f30a26 0x1d8c31087a911cd 0x14f42ab80310016)) (q (w 0x2d435b869f0ec6 0x46438086f30a26 0xb62005c1bd0d0a 0x22ba018c7630252) (w 0x4660aa81b70096 0x1bdc08488fb0a79 0xe5c075844b0126 0x1be43b180c51152))) (q (q (w 0x144c37e818f0062 0x2d412980b50de6 0x1bf40c786f30a26 0x1a7c35b800b07c6) (w 0x2e38081bd0d0a 0x7aa0ebc04b02a9 0x1d8c2a941d982da 0x148c3ed823483d7)) (q (w 0xeba136c18d1146 0x13ac23742d18a7e 0x1d7c2f885e1091a 0x1bea16cc5110f62) (w 0x12d424843c98a0a 0x14fc2fd83af091a 0xf721f1c51f0a4a 0x116c1da849d0ade)))) (q (q (q (w 0x148409388b8882b 0x12442548079059e 0x1d8c31085ef091a 0x7143ad44a98afa) (w 0x55c0b48485036a 0x1d8c25ac1e102a2 0xf222a9c10909ab 0xf440b483e507ce)) (q (w 0xf26006801502aa 0x1bec0aa81690a09 0xf4c1f283e70022 0x22542de83b3079e) (w 0x49c13683c9036a 0x1bd436686f90aa6 0x9b608487630cda 0xf463b181290969))) (q (q (w 0x49c0e383c9105d 0x77446881b1036e 0x1d8c33686f50d9a 0x63c13643c98212) (w 0x223c1e886f90792 0x15e43d4854f0aae 0x424310853d0f62 0x11243f9426d8ec6)) (q (w 0xf4437c84d5024a 0x155c31087a90a9e 0x9b437b87630a7a 0x5a43ad43c98a2e) (w 0x6dc0e2848502aa 0x194c06488a287a3 0x78433686f50d9a 0x19b437a86cd11c2))))) (q (q (q (q (w 0x12d608081070ec6 0x10c41f2846d0df5 0xed43f983dd10ae 0x4940a683dd88b6) (w 0x12d401881dd0df2 0x9b437b83c901fe 0x1d7c2f086210f52 0x151a1e4c5170ec6)) (q (w 0xf463b1818f07a2 0x3f41d784ab0919 0x31c329446d8b76 0xf44083846d0a42) (w 0xc40ee88d1024e 0xf2437e818f10de 0x1ea42f7854f0aae 0x1b3413686210a7a))) (q (q (w 0x1adc3b1866d0dea 0x2c0de86850d3e 0x1bcc37f8517016a 0xf2602588d484db) (w 0xcbc2b585f70965 0xf3c26784d30766 0x5f428243d18a2e 0x12ce1f283e70df6)) (q (w 0xf463aa888f07a1 0x26e2dd85370135 0x12d634280550db9 0x12d445180530db9) (w 0x19b437a86cd02ae 0x1a1434f86b70ec6 0x23c0cc44b5837a 0x2a26ac49b011f)))) (q (q (q (w 0x732136c26d10b2 0x22541e841cd83fa 0xf3c1d985bd030a 0x1024259888f0212) (w 0x120c272866d0dea 0xa3c17a837e87a3 0x129427f84fd0942 0x1bcc37f8517099e)) (q (w 0x154402681708943 0xf9c1f785311146 0x1b340da800d0942 0x4243b1866d0dea) (w 0xf240c281830dfe 0x5a41e883b70b72 0x1d8c0ea815702a2 0x1bcc37f83c503da))) (q (q (w 0x23720b8c1090eaa 0xf4624184090966 0x4a4479848502ad 0x22542de83d10df2) (w 0x223c0b881b1036e 0x14f43d8854f0aae 0x19b437a86ff0a2e 0x42437980b50ec6)) (q (w 0xedc26a87f082e3 0x5c425b86150892 0x9b40f6800b0d6e 0x6f4342869f078a) (w 0x155c455854682e3 0x1d8c37f85170a7a 0x1bf442c83d183da 0x1a7c35b810902e2)))))) (q (q (q (q (q (w 0x2d400581bd0d0a 0x12d20b8c26d0de6 0x127425284cf0242 0x60c3d88755076a) (w 0x153c0de868502a2 0x1e021f7c7630a7a 0xd427e88a3094a 0x128626d84170862)) (q (w 0x1be4250809b0761 0x16e40da800d07de 0x7540ab815102d2 0x19b437a86cd031a) (w 0x155c31085cf03da 0x14f42a787b10eaa 0x1bf43b186ff0a2e 0x9b40b886f707a2))) (q (q (w 0x6f434280b50de6 0x9bc00586b70d3e 0x155c13681ed0d3e 0x1bcc37f85170a7a) (w 0x176a006c763016a 0x13f421f8783094a 0x105c218827d006a 0x14fc2ee83b109b6)) (q (w 0x1be4451851f0a4a 0x6140ea81ab082a 0x19b437a86cd0306 0x1bdc0f684e50ec6) (w 0x120c080810701fe 0x133c233843e8137 0x13f429184a50bba 0x105c218827d0072)))) (q (q (q (w 0x194a0a8c4e509b6 0x15940a841858192 0x121403b87830a46 0x1d8c33686cd0366) (w 0x7d20a8c1ed030a 0x14e428d8563018e 0x5440c6c1c70a3e 0x23cc47186f9030a)) (q (w 0x139433686f50d9a 0x153c31085cf0dee 0x1ec43aa853d0aae 0x1be20a8c4830ec6) (w 0x494094814d07ba 0x173c37b809b02a2 0x1d5429e854f0c42 0x1d8c3af85e10f62))) (q (q (w 0x26e080810701fe 0x210c03b80010a69 0x14f42ab866d0d9a 0x6140c687630a2e) (w 0x19b437a86cd11e6 0x63c3b1851709ca 0x102c2de40018dfa 0x12a403c83af091e)) (q (w 0x1d8c31085ef08da 0x53445588ea829b 0x4a4093846d0a42 0x26c37e818f0002) (w 0x17bc00681070202 0x1b3437f85170c42 0x1adc3b1866d0dea 0x2c0de86850d3e))))) (q (q (q (q (w 0x9b40f686f3016a 0x6005885902e2 0x7d406480c70a41 0x3607e85390ac6) (w 0x26e29d859b0665 0x53609c81410855 0x12420a8c12903b9 0x14414e4171875a)) (q (w 0x636495843e830b 0x99a0d5c26110e1 0x10dc3ba41bd83fa 0x1d1c1b5870e83ab) (w 0xcb415686ec84db 0x1ce2199c3a5074e 0xc4a1e8c22b0ea2 0x21321eec211042a))) (q (q (w 0xcb432143ef8456 0xc5a199c333074a 0xc5a205c6630f82 0x102c1bc87470f7e) (w 0xaac31f43178666 0x1c62199c3570c62 0xdac42043578a22 0x232408586148817)) (q (w 0x105608487cc8217 0x7a221bc1fb089d 0x7ec09e87c906a6 0x113e09e890e83f7) (w 0x1216084822b0ea1 0xf463a183d10e61 0x2202247c5e90539 0x94a250c1090d2a)))) (q (q (q (w 0x33432844a98306 0xefc26644b38dbe 0x113c21b44b58786 0x1fa419f810a886f) (w 0x167c13c834e8217 0xcfe1b486210a56 0x198226ac32d0f55 0x13ec23e44ff86f2)) (q (w 0x63c12944fb8a86 0x14c61cb86de8a0b 0x9ca29ac33705a5 0x7a4217828901ae) (w 0x15141e981250756 0x1db428581090456 0x142c1aa442f8a12 0x11ce285847286ab))) (q (q (w 0xd3229bc2a911c9 0xa4a08ec34f023a 0x1f5a149c50b0886 0x11fc0e745398212) (w 0x79223fc50b0a72 0x142c23d813d089e 0x14ee11583d2889f 0x150e37384330dd1)) (q (w 0x153c2a282370231 0x1a3208cc53d0aae 0x1242183c5af060e 0x1dca2a8c18f058e) (w 0x154e387870b065a 0x1caa23dc14508f5 0x6d22b2c6a90a72 0x12722b7c0ff0126))))))))) (q (q (q (q (q (q (q (q (w 0x1482047c49b011e 0x142c29a40d181a2 0x125427e449b87f6 0xe7c2e9449d83ca) (w 0x171c2c38599039e 0xd421cfc3ad07de 0x16ac3ba80a107b6 0x8b4113804b00a6)) (q (w 0x1d2c0a48435044a 0x321edc2610a16 0xd4401888d10956 0xb1c0c781c31186) (w 0x14f42ab877d0b4a 0x342006c7b10be2 0x24cc20d40cf819e 0x142c3a583db044a))) (q (q (w 0x8cc0e140d184c2 0xaa43ba42338102 0xd2c0298055054a 0xa6a1a5c2a10536) (w 0x25c04a876b0736 0x204189832b0652 0x16942cc8587058e 0x107424e439b8efa)) (q (w 0xcdc07043db884a 0xcf416940e18a16 0xb042b442d38936 0x26429987de866f) (w 0xd443d7822700ee 0xd9c1b483fd071e 0x1a343e3859f0f3e 0x9843d886210a12)))) (q (q (q (w 0xf443764077858e 0x63c018409990e6 0x1ae4386870903da 0xf461cb83410412) (w 0x1c0a20ec1090f71 0x174c3954425872e 0x19cc006449b8dce 0x174c03b82610d7e)) (q (w 0x8443af85ff096a 0xcb41c783fd002a 0x1b92006c7b10f8e 0x3435a869d10ce) (w 0x1ec43e387a30936 0x5a423f400d865a 0x4a4084873d0a8a 0x1cbc37587370fee))) (q (q (w 0x134c00686c50d5a 0xe640008099065a 0x1ec4447875f0bfe 0x1c1a006c5090f3e) (w 0x43868709090a 0xe641cb85310682 0x10dc0ff400d801a 0x219a04cc1f900ef)) (q (w 0x1c6c38a86bb0f46 0x3600687b10d46 0x20040ffc1fd00c5 0x7140e88099001a) (w 0x8ca1c7c013090e 0x1b04373856507ca 0x121409486b48467 0x8340b485450466))))) (q (q (q (q (w 0x17c444783990016 0x8ce1e881090f62 0xeb420b82610681 0x1a6434e86a90252) (w 0x18842e78233086f 0x42445085448467 0x1b1435687370252 0x196a119c23308ff)) (q (w 0x1ccc0c7803103e6 0x1afc353872b0e5e 0x1276087865c8937 0x167c3d4875f0c1a) (w 0x1b0439d83d10c42 0x105c1a484908957 0x17c4094818f11e6 0xd2631085cf0f62))) (q (q (w 0x47420b807b0919 0x9840e384cb06d6 0x19a436386c9045e 0x167c2f883490d6a) (w 0x91410886210b9e 0xf3c09183bf0ea2 0x4243d8888f075a 0x173c21b84ab07a2)) (q (w 0x8cc006847f0c42 0x8ac1cd407b8936 0x8cc1cc86f88467 0x1c22119c6750e42) (w 0x1b9c1198349872e 0x95612a81ac8467 0x223c08487b90465 0xe6434f439b8f62)))) (q (q (q (w 0x1aa41d683cd0456 0x1ec4447839b0d3a 0x10de1cc86f68737 0x1c1a23fc68d058e) (w 0x196c1bc847f072e 0xe6c372872b0e66 0x14e41cc86fc8737 0x1cbc37587b1111e)) (q (w 0x9541f2839b0d5a 0x8cc395447f8026 0x4743f142338d52 0x4407b80c5069a) (w 0x5a420a85450232 0x18842cf8399041a 0x4243a884bf0212 0x14c424286f0823b))) (q (q (w 0x4741a6c399072e 0xefc0848751048a 0x12340c187ea823b 0x47435786b1094e) (w 0x17c41cd847f075a 0xe3c03d82330f62 0x2364279411d8026 0x1ccc32d84a706f2)) (q (w 0x1d7c306811d0e62 0x46208ec38f08fe 0x9841a780c51142 0x1c3208cc6210b3e) (w 0xde408c839b872e 0x1cdc3a286610212 0x474356872f0dd6 0x1ee1c7801300f6)))))) (q (q (q (q (q (w 0x1bfc20b82350255 0x8441d6848504c2 0x1bba08cc1090ea2 0x46436e86ed09aa) (w 0x5431085cf0732 0x61c0c881b50ea2 0xf3c1df87a30362 0xeb43d8888f0212)) (q (w 0x7140e88233069a 0x56009838f00f6 0xf941f3844f0d55 0x129c48c84cf0272) (w 0x5435786b10c2e 0x74400681d3071e 0x1d7c2ff807b038a 0xcb421b40158026))) (q (q (w 0x5439887330f56 0x1ec0e281d1071e 0x4660fb81e6802b 0x46406286910735) (w 0x6c40c1866106f2 0x1ec431087a30b3e 0x1bac39b87450212 0x3400a86ad0e5e)) (q (w 0x4c03d81c503a2 0xe64379400d871e 0x1a8c38d8715090a 0x4c00686e10e2e) (w 0x561cb8710801b 0x144c1cf83990e01 0x1d14377873b002a 0x5628986b10e66)))) (q (q (q (w 0x139c062884f0919 0x105c2088691024a 0x17bc212826106de 0x171c2e085a50b9e) (w 0x95432b83e5079e 0x1c5438f8109075a 0x1b8438b86a30e36 0x3434b81d1002a)) (q (w 0x1972006c013071e 0xe6400082c70ffe 0xd24310859f0d82 0x10c40f68500802b) (w 0x4a40c781ab03ba 0x1a341b2836d0c9a 0x4c1cc8001058e 0x1ee31085cf0f52))) (q (q (w 0x4a40c784b311e5 0xd1400a807b0d6a 0x1ffc325407b8026 0x167c03d8699119a) (w 0xd54073407b8c42 0x23cc07f8093018a 0x4a40c785471086 0xe5c1e886b9038a)) (q (w 0x1ec43d183bb0732 0x1ec00a800d0233 0x5603d83410026 0x1834360849d0e75) (w 0x18842cf87a90ebe 0x10fc2b6856280f7 0x70c0ee81a903ea 0x344094818f0356))))) (q (q (q (q (w 0xda433d87290d92 0x98434688c306da 0x17c43af85e10026 0x173c2cf87a90f62) (w 0xb1c284879f0c42 0x7b43a686ec81a3 0x63c0e181dd094e 0x34435a86ef0252)) (q (w 0x17c400983990016 0x2e31087a90f62 0x1ac413088cd1185 0xeec03d800b0d3a) (w 0xd22005c015001a 0x4c006800b0232 0x702005c00b0682 0x7e4105820903a2))) (q (q (w 0x82c09c81e8802b 0x82c09c891880f7 0x2e00581f701a3 0x69c06782bf06a1) (w 0x233c19683e50f5e 0xe6400088590e86 0x1b1433c86d90a16 0x17fc1dd84e504c2)) (q (w 0x167c3d887c70ebe 0x17dc2dd85090f3e 0x98420b83b10ad6 0x1cdc00986c50252) (w 0x4761e286210b9e 0x33c080805502ad 0x1d142ef86190a4a 0xec42dd85bd023a)))) (q (q (q (w 0x1ab41e28261082e 0x4a433c86d90e4a 0x1ea400987370d8a 0x153c31085cf0b3e) (w 0x1bac006839b0a7a 0x75427a411d8016 0x1d140f68227045a 0x1bf400a80d10696)) (q (w 0x1e7c1a780cb0732 0x1424346860d0b3e 0x9841b6875f0c42 0x1cdc33c87250026) (w 0x1bac08e839b0cc2 0x33432b400b8016 0x63c47981190197 0x1c5c00686bb0252))) (q (q (w 0x2c38d86a30026 0xb1c343868c8233 0x1c5c1cc86f3002a 0x46421283450e36) (w 0x1ce2005c00b0dc2 0x200208cc73b10b2 0xdb423c406380c6 0x1b1c331883d019a)) (q (w 0x744031411d90b2 0x145c08e81ed0412 0x1a5c3fe80e080c7 0x3862898519078a) (w 0x18c13088590dd9 0xeec28b839901c2 0x145c2898119001a 0x216438740638016))))))) (q (q (q (q (q (q (w 0x145c1cc839701c2 0xeec006800b00c6 0x1a5c169874080c7 0xd42070c5130a32) (w 0x195c06681e30abe 0x1c6c1cc86f3058e 0x109409486e104c2 0x1c6208cc71b031e)) (q (w 0x1c7c34b851105a6 0x1a8c08c86ba823b 0x18e00980630e2e 0x18c005801501c1) (w 0x472070c3bb001a 0x2c03180e1002a 0x1d92005c3bb001a 0x209439c400d865a))) (q (q (w 0x154a031c72b0e6a 0xcb439c86ed060e 0x5a41b283330746 0x7f410587b502f6) (w 0x1d7c28485a90f3e 0xe5c000880910b2 0x216440040e18732 0x38607081199012)) (q (w 0x12408486910e0d 0x1a44350411d8362 0x167c031811d0d3a 0x1ec431085ff0f46) (w 0x8c05e40638ebe 0x83c203811304b2 0x125403188cf0fea 0xd4c1808183094a)))) (q (q (q (w 0xd9442f85e5018a 0x1ed409c814104d2 0x82c0e281d111be 0x7e4009850b0412) (w 0x18540fd810a8047 0x8c0054063896e 0x7e4403402381c2 0x20040e880628217)) (q (w 0x3840fc80230216 0x5f440e40238016 0x198c25e870e80c7 0x38636387390e8e) (w 0x16a43d483a3065a 0x4343875f0c42 0xa8c085c399072e 0x5f4105814508fa))) (q (q (w 0x8c009850b00c6 0x4740318696823b 0x144c3a0411d8046 0xf841db41a78a32) (w 0xb404781130476 0x1cc25283e500b2 0x50c00684d300e2 0x142c105820d038a)) (q (w 0x5ec196875f0bfe 0x42c07082a30666 0x4c1cb86210f52 0x69c2ac80010016) (w 0x1b9a006c023023a 0x1cd2047c6b50f06 0x1caa085c6c30252 0x10341f283cb07c2))))) (q (q (q (q (w 0x894085846f08e2 0x54c07f829d053e 0x153c3cf8155011e 0x1d7c29e85090bc2) (w 0xe64006408f8a16 0x1922085c8df001b 0x1a34387411d83a2 0xcb418487390dda)) (q (w 0x1c043ca86f88357 0x1f5447581ab0df6 0x7140c186870746 0x4e4104833303ca) (w 0x16a42f081f702f6 0x236c0b4811d0ebe 0x340d38399072e 0x1092006c0230216))) (q (q (w 0x7b432b8475019a 0x1aec40e820b0d2e 0x4a4404817d0047 0x2004047410b8d76) (w 0x18dc2c7861500a2 0x5a40fe817b0282 0x23e38c86e10fc2 0x18dc2c7805109dd)) (q (w 0x8c0b4817b0dc2 0x42c38c808f0e3e 0x2c00986bb0252 0x123a005c00d0e2e) (w 0x21f402883531096 0x5ec09c86370b1e 0x8240e888010f6a 0x1f8440481f90e32)))) (q (q (q (w 0x220c31b40238dc2 0x7dc105816902f6 0x8c38f88df0e32 0x3438b86e10026) (w 0x72c3d6400b8016 0x1b0a005c00b001b 0x5bc3184023833a 0x1d8c005408f8dd2)) (q (w 0x111427d881a8017 0x2e4073410b8a16 0xed402b85a700d6 0x206c1ac881304e6) (w 0xa4c222813b0286 0x74428581810416 0x42c10540b9872e 0x1eb400580b902fa))) (q (q (w 0xa1401682b88173 0x23a2035c07100d6 0x1ad429886ef0966 0xfbc351410b8292) (w 0x100c08587150dc2 0x101c11d85f90772 0x15c0898273043a 0x4035804b00b2)) (q (w 0x206c12d814303da 0x51409d84290756 0x14243b6879f0a16 0xe5c105800b03fa) (w 0x20041cc87630026 0x1ae3d681d10172 0xcb433180f30c85 0x42e19983170746)))))) (q (q (q (q (q (w 0x1aec38182010cad 0x16a403581138216 0x7f4343825b0ebe 0xe5c000820b1036) (w 0x4c005850b0732 0x74405c88010ec6 0xa1c42d406b8f5a 0x44a08ec7b509fa)) (q (w 0x474343875f0b52 0x5040bd814d04b6 0x142c1cc83970002 0x20043b180130016) (w 0x1ac10281d10172 0x2e646f806b8f5a 0xffa089c64900d5 0x194c36e863301e6))) (q (q (w 0x42e3b3810b0df6 0x1a8c379842f0e29 0x1fcc343810b0dc2 0x5ec0a6847307b6) (w 0x35c48c81690282 0x7dc06081330416 0x20042858399072e 0x4c005811303a2)) (q (w 0x3405c806b0ec6 0x1ae0fb82668017 0x198a05cc22b0e59 0xde437740c186f2) (w 0xde432f410b8ca2 0x3043a341138e82 0x1b7c02886348183 0x53617882e0823b)))) (q (q (q (w 0x19020cec2ab0ed1 0x208a0d5c6eb055a 0xbfc0e641b18ebe 0x1ae20e0c1fd0892) (w 0xacc0a641cd89be 0x22f43b885ff0562 0x5361f3875f10ca 0xf9c15a816f08e1)) (q (w 0x78e219841e83ab 0x79e3df83790f81 0x220fac0570ff5 0x3bc01f80ab003e) (w 0x93200fc0a301d6 0x12641ef40a381b2 0x5f423d820a8157 0x190c02886ec83f7))) (q (q (w 0x2e1c3800a841f 0x77a113c3951055 0x1d8c0f041df8ec6 0x7763b181dc83c3) (w 0x2202116c7630f05 0xe442d742338726 0x8ee1c487fe846b 0x7d20ffc85903fd)) (q (w 0x144406141f5872e 0x9561c6888c8187 0x14da12cc3890971 0x14540ea42698a2e) (w 0xa4e1df85c883ab 0x15c215cc76309dd 0x3ec44942bf8782 0xb863b1847885a7))))) (q (q (q (q (w 0x1052178c0f911c1 0xf040c642ff8406 0xc1e3b188f2831b 0x228a184c7630b09) (w 0x144c205434181f2 0xd2e3b184748693 0x43a1a6c3930909 0xe2c18b410f8ec6)) (q (w 0xd461cc8790862f 0x9521a9c7631085 0xe3413442558a2e 0xd561c8869084d3) (w 0xb4a0a8c76302a1 0x144430442d38786 0xd261c4834886b3 0x12821a6c2030699))) (q (q (w 0xab414e43878406 0xaee10f82ba8713 0xb8c17a822104e9 0x4e41054221903e) (w 0xb8e0a5846084eb 0xe2e31680f30c99 0x18d438781d50e15 0x1ef42ca41d58e0e)) (q (w 0x10cc38b438d8aba 0xe4602886e0871f 0x160200fc1cb003d 0x21dc30e8787077a) (w 0xabc15c41cb8866 0xe4e1ee86cc8573 0x4441cdc45f0fe9 0x1adc19686ba8223)))) (q (q (q (w 0x1c7c1968700873f 0xf2e3a487188763 0x5e1e780170451 0x37a114c173040d) (w 0xae21e8c0eb0b7e 0xb6c1ae42b982de 0xf761ec832487b7 0x1c621f0c54f0459)) (q (w 0x100e39f86fb065a 0x1c3a205c39f0d8d 0xaac119440d86da 0x109602d80ee882b) (w 0xb9410f82f30479 0x3e407d8490843f 0x5c6163817081f3 0x128a10fc21f0b29))) (q (q (w 0xcda11ec08b011a 0x7141a942f38596 0x14415c43378126 0x10be06d84d88573) (w 0x109221bc0b3117d 0x2b41534449814a 0x2a606c80a8854f 0x3b2071c0e30efd)) (q (w 0x24405e444f90aa 0x2f6220857e8123 0xc8a220c0b50ebd 0xb82010c021003a) (w 0x98405a80cd03e6 0x1d8c254883e85c3 0x4a41704475816a 0x1efc0c2864485c3)))))))) (q (q (q (q (q (q (q (w 0x55a0c2c0b50dde 0x11e605a81090a96 0x11ee145828f0b85 0x11d60f980cd08e9) (w 0xfe223fc0870bb1 0xe3c38c43f98732 0x12162cf8354871f 0x2942ae891101d5)) (q (w 0x1c2a247c0b506a2 0xdfa24cc6df0556 0xe841da828f0b16 0x126e02583508743) (w 0x74c24ec0a507a1 0x1432250c50d054e 0xe64250449d893a 0xfd41d0847a8943))) (q (q (w 0xa3c0be840488f7 0x183c1fa837f0953 0x123a255c4a105f6 0x8f2247c6210b3e) (w 0xf4407582df07ba 0x74c1e8c0a50a1a 0x2d44008763091e 0xf761b284ab0732)) (q (w 0x127405282df0719 0xd9421e870b0f12 0x74c38183270ec6 0xe6425083dd0dbe) (w 0x18aa1c6c4a1067a 0x11221eec63b0212 0xaac39a44498732 0x1b9c2a18412891f)))) (q (q (q (w 0x98424744a18dde 0x123e05a82a1053e 0x1f2a1c7c38f0e3d 0x1aaa17ac2f505f6) (w 0x1c7a17dc72d0212 0x16520d3c1a706ae 0x27e2bd8005013e 0x1a342d8831506a1)) (q (w 0xedc04f82bd05be 0x1ae4360836507a2 0x1b1c28b86990d6a 0x27e1cc838d0d76) (w 0x27e04f88590701 0xd4218ac1bd0045 0x11c42f6854f03ae 0xf9c36182ab062a))) (q (q (w 0x16c423d81090d86 0xbd43b0837f108e 0x1aec36385170d6a 0xe041d086bf07ea) (w 0x27c1cc80b5071a 0xe0442c838d0d32 0x7e42938350813f 0x75e1c0809f0a1a)) (q (w 0x8e43db80ab10bd 0x5640048139080e 0xd443f3820b0c06 0xe0404f81f90f12) (w 0xdfc14584a88157 0x2ac28682f508c2 0x1792055c3f503ae 0x108c20c885f092a))))) (q (q (q (q (w 0x6be05a81ae82b3 0xa3c14381330859 0x2ac0ac858b06fe 0xe641c0809f0a1a) (w 0xa3c058806c8157 0x2ac25b809f0bca 0xe6400f406d8702 0x2d4186406d80da)) (q (w 0x2ae05a83a8813f 0xd3a0acc0b50749 0x2d41d341d7816a 0xa3e05a83a28517) (w 0xc4a17ac0b50621 0x2d4187430d816a 0xa7605a829c861f 0xa6a14fc0b5053d))) (q (q (w 0x2d4150429b816a 0xc4605a88bc8543 0x23aa189c0b50f55 0x2d43b24315816a) (w 0xd5e05a853c869f 0x18821bfc0b50f61 0x2d43be4381816a 0xe8605a8508871b)) (q (w 0xc1a1d1c0b5128d 0x2d44a44307816a 0x43e05a810e874b 0x1e3a1d3c0b51281) (w 0x2d421d43a9816a 0x4e05a801287a3 0x802203c0b50ed1 0x2d418c4201816a)))) (q (q (q (w 0x106605a861a8633 0x24ba211c0b50ea1 0x2d4295443b816a 0x12a605a877088f7) (w 0x107a255c0b50a99 0x2d4423441f816a 0x12e605a85608967 0x229a129c0b504a5)) (q (w 0x2d401844cb816a 0xd6605a83588063 0x232a16cc0b505b1 0x2d42a244d3816a) (w 0xbfe05a82fe89ab 0xcfa1c3c0b5070d 0x2d41a5433f816a 0x139e05a85048697))) (q (q (w 0x78a0a6c0b50299 0x2d41c441e3816a 0x6c605a81b08713 0xbda1c9c0b50725) (w 0x2d40ce42f7816a 0x6762d2838c816b 0x13be28988590e89 0x662279c59905e9)) (q (w 0xa2a27ac20703ee 0x100227dc2a506d2 0x1f42b4440188b2 0x15c004407d85d6) (w 0x1e74147450580b2 0x142628b832d071a 0x21a2074c0a101d1 0x1d0a290c1810b8a)))))) (q (q (q (q (q (w 0x1c440e82a30a12 0xec1b6876302f6 0x1bf40fa80ed0e1a 0x190405280e900ae) (w 0x3ac038c66101e6 0x5540ec82be81d3 0xbc41768269051a 0x153c306825d04c2)) (q (w 0xd2c12983490f3a 0x11040d782010d5a 0x7c0f9838d06ae 0x20743a286970e86) (w 0x1b64392817b037a 0xdb43b186930cf2 0x34c06a86c50e1a 0x190421285050dd6))) (q (q (w 0x3bc025866101e6 0x7e03880e9018a 0x1c6a038c7d90701 0xaac375401f803e) (w 0x766094830681d3 0x97628b84ef0e85 0x6ba044c089103d 0x50c0394269858e)) (q (w 0xa1c13942ed827e 0x13be098840084e7 0x7aa282c18f0d85 0x14425541eb831e) (w 0xc6e18d84dc8957 0xc2435f82ff0d31 0x149e163830c8a2f 0xa1621382850afd)))) (q (q (q (w 0x11d2213c5290741 0x1664186447586de 0x140e2818380861b 0x14ae035800d0001) (w 0x2302299c89f0741 0xdac0ac452b8a56 0x7dc0b980e48a6b 0x4be22f80e5825e)) (q (w 0x226229bc5d10741 0x14f621985110882 0x7dc0004545894a 0x153644283588a97) (w 0x82a2a9c60b1202 0x154c38084b70376 0x13d22a9c54b0df2 0x79423b883709ae))) (q (q (w 0x116c0998147119e 0x152c0008553076a 0x1be2097c001025e 0x222448041338a9a) (w 0x110430681330de6 0x1be409786ff0a2a 0x4ce00087010cce 0x1bc41c084850db9)) (q (w 0xd940a3c0c5068e 0x82c09c87b503d2 0x1bfc28a800103f2 0x4cc3b186f9025e) (w 0x4bc005844a825f 0x5140a088268267 0x4cc09a87f3068f 0x2097c001025e))))) (q (q (q (q (w 0x392099c50b01ca 0x192400040e58a16 0xad615a828a88b7 0x1a3c37c82730859) (w 0xd9442f85e5028e 0x145409781390282 0x10bc3da860309b2 0x2c37f80770416)) (q (w 0x7e422d860b03a2 0x240426a40778002 0x1c0428886850c16 0x21e40f2407780ee) (w 0x1b720a3c1550a92 0x5a4319814700a2 0x1a7c342820b00d6 0x116c00081c50c16))) (q (q (w 0x51c0928076828f 0x1bdc09780d080ef 0x1a1434f80770212 0x1de00081f70002) (w 0x75a068c2ab0155 0x1f3c03b412f86da 0x1c040388888828f 0x428c814703f2)) (q (w 0x1c637987630df2 0x1dc03881330ec1 0x5e422c850680e3 0x4ce2c3838c80ef) (w 0x1c437d88df0001 0x1c613085328003 0xd5a0a3c1d1040d 0xcac2b942078aae)))) (q (q (q (w 0x4cc0e742738652 0x144c1bc847a839f 0x4be066812e885b 0xe320b3c11702cd) (w 0x110222dc22b09e6 0x129c20f44778ec6 0x11ce1da8472883f 0x105a214c45d0851)) (q (w 0x63c18344178a6e 0x1216005801e860f 0x1bba078c00b01e1 0xd6226bc71f0292) (w 0x5c436e44d98556 0x1b7c37586e70dca 0x13d6408871489e7 0xc3a293c22b0a4d))) (q (q (w 0x211222dc45b101a 0x163c38c4533872e 0x4d421443338666 0x1b841708656826b) (w 0x1aec38187170e3e 0x12dc0dd42e18d0e 0x12de19681588853 0x1e6c29bc1f50011)) (q (w 0xe541ed45498f42 0xa9e1cc82a687b7 0x10ba1f6c39707d9 0x80c3bc442f872e) (w 0xad628c82b48a97 0x34229ac5130a69 0xd1c09a40d18a32 0xbde28982f6826b))))))) (q (q (q (q (w 0x1f20f1c51103c5 0x854179407d842a 0x11143c5840085e7 0x11e21a3c13108b2) (w 0x115405e44018406 0x107e287841e817b 0x205205ac5190169 0x28c126832501aa)) (q (w 0x1012051c2db072a 0x5cc45b40d588a2 0x18dc3a4855a88a3 0x11e623a865688ab) (w 0xea615584330751 0x1c7c35d84790e05 0x101c0f3831088f3 0x11cc43d82dc83cf))) (q (q (w 0x4440988135063a 0x10aa088c3b50d16 0xd1c0ba847d0fba 0x1e3209ac4450262) (w 0x5d61448443050a 0x1c42098c1310a0d 0xe3c03842858eae 0x69c38186e10e2e)) (q (w 0x1d0414284d680e3 0xba43d341a78dde 0x2f60ba80bc8513 0x13120bac0b50e7d) (w 0x5242c742fd85fa 0xdac3774149853a 0x8ac04f431d8dbe 0xd842d98362813f)))) (q (w 0x2e605c86e8868f 0x20d6c3390359 0xaac3614363801a 0xc7c462835e8857) (w 0xf6c16d88ef04e2 0x2718732 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14362787926),(5,1826990),(6,183),(9,11677450286),(10,16980525243),(11,487301631484064890391735115939970007236679),(12,130868802688602808906743815),(13,1515583),(15,133055806062625),(16,999917878961627271),(17,8855274904080005603375),(24,4722848401019082522671),(25,3367548648892281073138534093724600217981042694),(34,1094495120404078731),(36,1035927975088218151),(49,2040049),(53,1532049),(54,133605495619799),(56,76171182126839184606347306),(59,1085493966248730794),(61,12617998490),(62,2028471242300489109506482273075206),(63,9003105606939157643476),(64,316947410474810426097557692478),(68,70730351788197524685349002),(71,1080943080641011759),(72,972894077812097160),(76,1139547061408456886),(77,297135835857889432578000748610),(79,12618036865563303231567),(81,1094501717742641302),(84,1058467972988493963),(85,12987084341976047943712),(87,14942313105852063088706),(88,136903762043084),(90,4169401058206027333664),(91,999919527894032538),(92,1080990361923018823),(94,9335137999664885547226),(96,1135043453593067613),(97,13577366650333038387277),(101,52782665523227),(103,122407096840672632358789126),(104,12987016787981637378080),(106,9150670542433102135472),(110,8670969634171383144587),(112,777502516148493557006649458735),(113,73450766923757856256327884),(114,14966808751),(116,1089933789570539601),(120,95667847610510),(124,203417369329699),(126,1819509228529057826),(129,255045873673483133110011969546),(133,138544975421518),(135,7708172398800220013494626989596701),(136,74962366992199752666005679),(137,1135039055009685597),(138,4612122917624927993888),(140,2072705),(142,981863889644150799),(143,9335174029561080512725),(149,2170465435547780508135207559380998),(151,12765583798203610259485),(152,8781708651454231085231),(153,22482518078),(154,1085498367852363951),(163,16711647408),(164,12323073621712031006734),(166,1427416492866838577283415079489924183959781408),(168,11585037196439035723823),(172,12987084341976316444704),(174,133055739748507),(179,71939572589095693147291782),(184,111829881547431942942285874),(186,614090799462380969338409041952),(194,100954603745421208274419759),(198,37480832969660159670681634),(202,14899396747),(206,23287824446),(209,921139219441970303187357958226),(211,100954604177827253762097166),(213,1089950282312065105),(214,16712007884),(215,4722780864068645797914),(216,4722911475605067776056),(220,262473514573395310948597170186),(221,139104597016753),(222,2072721),(223,999917878961684627),(224,139104865894635),(225,111829918476942290041921591),(229,4237642543515028428393852329292736487647207458),(230,119859250438202),(231,316944992623171196288982704190),(234,7464540824947335925644485429248047),(235,1558296054712582170),(236,4722848400468722704410),(238,1414163272303001642),(239,1414163272303001626),(240,1414163272302936090),(241,4612208498113751253054),(243,76167639874528950880813088),(245,34758831188952601950732314),(250,14698029195),(253,16175186152),(255,16980525297),(256,38689020838445948128845853),(259,20871905342),(263,1116971880478531599),(269,14794739153262386675778),(271,599232500440088165882096926854),(272,599233709365912283561411625098),(275,1094495120471548039),(276,12617973935),(278,11142315338119512449038),(281,12322888959833724805134),(282,12322906976431257542726),(283,102814672379947),(285,12765583798204147130397),(286,133605830647955),(292,121510599155912),(293,1094495120404390089),(294,1094495120403939478),(295,1094502817254269082),(297,576493741612089370),(298,12987052816778052313120),(299,67103352950441142341681286),(300,106390084321065885076029457),(302,133049564938337),(305,2028466291749516073564784185065478),(307,1540241),(308,38689869393186286123597850),(310,9298276025712023183453),(311,11437828036518419513382),(312,8966176086696251818199),(313,123314123386405015691821122),(314,1540267),(321,1630361895557636173),(322,9298212975317508284491),(324,282280555386464868729455443986),(325,12987084341976316379168),(326,114852675792881974466011165),(327,12987084341976316444752),(328,100949475365906288218857546),(329,36271648864101102147403810),(333,1504246261309063238),(334,1504246261309063182),(335,1504246261309030414),(336,1504245711217672206),(339,133605160050835),(346,12987016787981905428497),(348,37783101309046414865981457),(349,14295900304),(351,33853944816845430664527938),(356,16175186128),(359,12470404365078758055954),(360,213862125977699),(361,4612231018310575874088),(364,2535585960821264766730413611040816),(366,1135043461848514738),(368,9298212975321669173295),(369,1080995317913796655),(371,76171477315286115515269330),(374,114361894051976),(376,247607957310063223079140941863),(377,2332724718724998253256490438705158),(378,1540279456911376406),(379,37783211944482009621430304),(380,2535600816102142132265419658395682),(381,8855473083357954695207),(382,138555110105305),(383,4722830383871055749134),(384,14832328853),(385,819684821210210321),(387,4722884429266077171738),(388,747786514375139103323181146126),(390,1932092074401251350),(391,1540279456911474710),(392,4722803382616941117472),(393,4612231017210124419128),(394,4722645736836559159318),(395,871585959133777084448523345952),(396,12765561280206010277917),(397,75264635318068610969821394),(398,1135026959375114318),(400,13355924648406880313355),(409,16107307089),(410,1089990971155439762),(411,11437814574651831443511),(412,16711885004),(415,38689205305888334693007386),(416,247607957310063223078670909446),(419,73148203427459771806204050),(420,4612208489316584243260),(421,576493741612023834),(422,316947410622438421332469669935),(423,4722911482202137542712),(424,1761422),(425,11437499272096421175318),(426,12765628834750780792858),(427,28992077886),(428,4612194984014522073136),(429,1089968428347703312),(433,1753174),(447,28186771518),(448,27918336062),(449,133605831155925),(450,15200693644017212915800),(451,255041945181199821217651351566),(452,12322861933837510909966),(453,837748702038147105),(454,28723642430),(455,1135039063197065312),(456,52779712389135),(457,188030850195478),(461,9150666051479267565734),(463,963872582959571002),(464,28455206974),(465,8296332496021207130562548075782162),(466,846853145309220565352855535686),(467,1504253408134668358),(468,309519165923789306371334471709),(471,194620672491619),(472,1135024762164027481),(473,194621209395299),(484,1794063),(485,1080959577744998449),(488,454634856505781752285016908601761049657410),(490,93694038682141518159069203),(493,1094495670428688586),(494,8486322008206566809616),(496,15975362285431414972430),(497,503638508511097502809358322312611524575266),(502,120960977551547),(503,108202661326189092844003375),(506,14832845001),(507,13282196222757367775272),(508,127008090284167),(510,12618090910408166268950),(511,12987016787981905813536),(512,4722830383870988599310),(513,1117024663345430617),(514,9150670557826466250928),(515,4722803380417380991008),(517,1117010367815032890),(518,9150566911255912357917),(522,100949475365906288218857486),(523,4722848421910810181674),(524,4612194984016132833342),(525,13577312604388730871887),(526,108203104088588605979025455),(527,4612231017211466842174),(529,38689869460746876463071270),(530,122057535963281),(531,24764219454),(532,1139547611231387825),(533,8855274878243026100282),(534,4612122911575868964893),(535,14698381499),(539,122060220276871),(541,4722888963654916128830),(542,4169401060405654708286),(543,1639378441600868428),(544,27717009470),(547,8929066404872709161106),(548,14429839505),(549,15772475614),(550,999920078253801619),(551,8781708649257892003979),(552,15973343374),(553,76473450479736795956920521),(554,6125718546961974683044042529693734),(557,56829405732447546522087118276326309910),(564,963229180482502800010052812884),(566,67133518578307852735244229908847984674),(570,8965694149300729634845),(571,3383424),(572,9298253507718315769952),(573,4722803382616404246560),(575,102266997989527),(578,133052584837153),(579,2072760),(581,13651113095330339184727),(583,827016490425324027076103684110),(585,1080963972637270070),(588,1080983763846643793),(589,1761295),(590,999918978473607314),(592,109417084915129649931599914),(596,4464634545523806371902),(597,198094285300995605387404460049),(601,1425454),(602,1693423836756484184),(603,106390195037559124419862560),(604,4612231017210392854588),(606,94905289007702009469853725),(607,138544975421531),(608,85221144526906),(609,16711876725),(613,63145347830456800377835441619514777626),(616,1099011915781652655),(617,4722803382066648186909),(618,4722645732437975711782),(620,37783101309056311812931632),(621,13355929156955920621615),(623,102260823253050),(624,15975159617400802197518),(627,4722884429816101527578),(631,132506923163790),(633,916148777717380262761916383282),(634,1053968764360220768),(635,15973703895),(636,136355885326525),(637,106390194929469433955590176),(639,1089939836951601245),(641,4722888963653842223154),(642,8855274888140710928435),(643,8781686107067412504746),(644,4464548965584940433470),(651,6125867125761287662362824324538382),(653,14351864145614343323654),(654,14698602643),(655,1747451634491129890),(656,1085450533056135308),(657,15089733908562725388294),(658,1842027226665910306),(659,103367400792108542871592982),(660,3481969),(661,14362001441),(662,3547451),(663,122056126636171),(664,14966014030),(665,120960977617083),(666,12987070831177367224352),(667,120406322323590),(668,108202698242195238399959087),(669,13208332681419566997542),(670,4612208498113751007292),(671,3187043),(672,122057535996043),(673,1080992561818869838),(674,9039467608200689729596),(675,11437499272096421175334),(676,14899962001),(677,11142297321521979711530),(679,3547439),(680,111829881506892948957519927),(682,122057535963271),(683,3547447),(684,249),(686,8486502191235264069775),(687,2842939),(691,14647165200672710262850),(692,2028448957264014187361744988487686),(695,11437733509854981980215),(697,15052993570294320398402),(698,122060220252295),(699,14497276114),(701,8966135548799832473746),(705,14899331095),(707,3514703),(708,3187027),(710,94905289007684416478355482),(712,1949915),(713,9298276039463033012434),(714,8486502191235264069766),(715,1094498968963571890),(716,3514711),(718,73450582456316567458594962),(719,3416411),(720,8929305058264664907793),(721,13208413754460270772294),(722,3514715),(731,1035927976296177703),(735,16040247435),(742,10134634634),(743,3416427),(744,3481963),(751,11585118260682304167978),(755,14899601543),(757,73450730043779953600913542),(759,3416435),(760,3449203),(761,14429937811),(762,14899962003),(766,6715407572583371096198),(768,138553095626845),(769,122058408681611),(770,16175194339),(771,16175161566),(776,1094495120404332698),(777,13872496542763753201752),(779,103916264439862),(783,133605831188693),(785,133605831123122),(788,8486321992267675230262),(819,1531967),(830,6715263404610951700495),(831,14697971846),(833,15705268371),(835,16913219677),(838,38689574245281106435366974),(843,16913465473),(932,783705507583754289),(933,12322934001327489499206),(935,3383655),(937,1117019159009239136),(938,3449209),(940,14564384972),(942,16980050095),(944,15772401839),(945,63),(949,2028466290842674116885172300431366),(950,3481959),(951,15503966383),(954,2028466291749516060052333485178886),(955,4103505916690493054526937070523963172245274690),(957,1080983764853334109),(959,1094495120471548102),(962,1094477525801844870),(964,16175128798),(969,14899929242),(970,13577366650333239574576),(971,1761434),(972,14020088508102268911676),(973,14899355783),(974,3514721),(975,3481935),(976,1794195),(977,3449143),(978,100949106403997718168330257),(980,3416379),(982,184),(985,15200662114420969373776),(986,2072796),(987,999917328870269063),(988,13208386729564038815782),(989,119859250946183),(993,120406926311558),(994,14698111110),(995,3449175),(997,8486502191785355919560),(1000,2072751),(1001,139103053766856),(1002,1117010367546597430),(1004,3416445),(1007,14315123807345938333762),(1008,2072752),(1010,14899429523),(1011,14899699859),(1014,12550627462),(1015,1135033558256771143),(1017,1094504467595583658),(1019,9150675058121249792105),(1020,3383631),(1025,8322285614),(1026,122060488958091),(1028,2072817),(1029,8486484121853924925523),(1031,13208413754460270542886),(1033,9150670558927857172656),(1036,13355924648408021327914),(1038,2039984),(1040,8486484158686758821927),(1042,113643749955257346237980728),(1044,1099011914909573335),(1046,16040878255),(1047,247607957051741242705001398278),(1048,1071953480082866191),(1049,1090000867967975594),(1050,91277847263391892178780174),(1052,13651153631026661179442),(1053,120406926246022),(1061,119853948862539),(1062,13208332681418425950255),(1064,1071985919098314891),(1065,8892402629995381784720),(1068,2072825),(1070,139102985822269),(1071,139100771729578),(1072,1441853),(1073,16712007769),(1077,130854568714382),(1078,9335169527061367455956),(1079,11585073225236054728730),(1081,9150620988537844391975),(1082,13651108582381641228307),(1083,109412398870107956040917039),(1087,12617900177),(1091,122408351372412926619615298),(1093,123315045737123898500644930),(1095,3449191),(1096,999917328870465671),(1098,15089981642828732096546),(1099,63145794043468081231188187460934246448),(1101,122057535996049),(1102,9187577558973267247304),(1106,14698274959),(1109,1540153),(1110,2028466291749552967052931537059858),(1112,8966117539351138853014),(1113,1666466560019808338),(1114,8966135555399117086874),(1117,122060488958106),(1121,4612122917624525439038),(1123,16712081553),(1131,14898389015),(1135,1974459),(1142,136905572950073),(1146,122060287410311),(1158,1949911),(1164,1089974476467519658),(1167,1139543212648317146),(1170,73148203431966121018425419),(1176,999917878961135687),(1178,15772475607),(1179,16174776465),(1182,118761685827734),(1183,122060287959238),(1189,499769),(1191,2072669),(1193,916177787583101432530488442964),(1202,15089887045796080451618)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2571229 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9ee13d821307a1 0x9ac3ac43d18536 0xc642af886e84d7 0x18ec1c386308633) (w 0x5bc1c344438c56 0x6741aa444580a2 0x11ce130829c833b 0x70a26bc1290695)) (q (w 0x17bc3d4886f10ba 0x1cd40b8872c8387 0x5c637d873d0e16 0x1c7200bc0170799) (w 0x1b20bac6ed02ea 0xe642f5450f8c22 0x14c2004511800a 0x2541ea4513824e))) (q (q (w 0x9e4140841087ab 0xa061da823c84f3 0xe64311838304ad 0xeb435f425785ae) (w 0x18a435442d78d82 0x146619684068707 0x141e28585070015 0xfba2a5c1290a95)) (q (w 0x10041bf840f111e 0x103e11581330542 0xe561ca82db0f6d 0x206401b822f0ad1) (w 0x9e412082cd0586 0x1a341d683550542 0x17443cf826108e6 0x8be1c685a50742)))) (q (q (q (w 0x90612982f10695 0x11c2129c36b0a11 0x122c37a4279884e 0xf0c1de87050e4a) (w 0xa3c232841e8587 0x13c2166c4410b52 0x67c23643c392ca 0x221c1e1843305f2)) (q (w 0x133409183f11116 0x193c32386590952 0x18342ff8371094e 0x14541bf85f10882) (w 0x3444a864a833f 0x67c198888b0787 0x67e32786470cb2 0xf0e32386590785))) (q (q (w 0xb3a213c3130cc5 0x192c41c81b300f2 0x14f4292800d0342 0x155c2f88953075e) (w 0x20941f9835706fe 0x162422085ff099e 0x222c44387df0b76 0x67c213832d0662)) (q (w 0x196425f837106ea 0x139428a864f0c8e 0x67e32b8663094e 0xfcc17c81a108d9) (w 0x129c28a84cf104a 0x10e42b980af0786 0xdfc25c841f0be2 0x145432786470cb2))))) (q (q (q (q (w 0x11042ff84a703c6 0x198c28a832f0662 0xe120d0c19f0cae 0x67c0d08441059a) (w 0x198c25385150cae 0x20a427c81e8833f 0xb6c1cc835f0af6 0x16a43fc829a8343)) (q (w 0x7a622483328367 0x17c05087bb01cd 0xb361cc85748537 0x5dc02d811702c9) (w 0x207208bc005001a 0x89449f42cf82e6 0x1c5c0ce86e085f3 0x3dc07d8412833b))) (q (q (w 0x34c00580ea81ef 0xdc6006819b010e 0x7dc1b8827503c9 0xdd612e871a86e3) (w 0xbc4120894b0629 0xd5c2a7815302aa 0x71412081b485e3 0x5a4105820d03da)) (q (w 0x9061ab855705e2 0x45419685590e85 0xa22178c71b0ec6 0x134c11d83110552) (w 0x13ec2d2872506da 0xa263b1838d0f3a 0xa2414b80790481 0xdb410084d30476)))) (q (q (q (w 0xe6400f8661019a 0x3435687250db2 0x1bf43b1838d0b4a 0xa260de81aa8403) (w 0xa2414bc4d30cc1 0x80424282f10e8a 0x1c341ba871b0dd6 0x8061b886c50d26)) (q (w 0xd943da84ff0e89 0x8041cb801f08f6 0x19fa144c76304ba 0x7d449b82ed0052) (w 0xa8c15581ab0e7a 0x1bac38d82010512 0x8ac19682f48053 0x2404280888403))) (q (q (w 0xa26155842c8113 0xa2178c3750695 0x7b40a3434b82e6 0x16820a3c2f10696) (w 0xbc6014835b02f2 0x9741cb82970e19 0xd6e38d86eb055a 0xd6c38d80f30cc1)) (q (w 0xdc602d845086b7 0x142c014835b0c82 0x7c12e829686b7 0x4940af429786b6) (w 0x1b140048147004e 0x31401483ed01b2 0x96c025844d06c2 0x1e7c112874b053e)))))) (q (q (q (q (q (w 0x1d8c23d83650742 0x1c341ad801f04ba 0xf1c20d4027852e 0x51e21a83a70506) (w 0x1c9436c82430135 0x364044409b85de 0x1d2c12d83610166 0x1bf401383230136)) (q (w 0x131c1b28407064e 0x117c39786eb028e 0xa414b870d0a1a 0xd6c00f847b0e6e) (w 0x17841d0879f0ba2 0x9e3b1825d0882 0x9c18289250521 0x117c397811f0dd6))) (q (q (w 0xe843cf80290a1a 0x11ec1b28407064e 0x9741ad801f0ec6 0x9e14b870d08c6) (w 0x96c1ae82d510d9 0x1d2a044c43106b6 0x1fdc20d808905f2 0xe843cf84410bc2)) (q (w 0x1c3423d8365064e 0x1d0c19686fd052e 0x7c12e8763080e 0x9c014876f06b6) (w 0x1982013c6eb06b6 0x1d8c0138745085a 0xa200fc35b003e 0x7e00f835b0ec2)))) (q (q (q (w 0xa422c835b0a19 0x7e1a5801f0e7a 0xa422c80e90e79 0x6ac0a28936804f) (w 0x1bac155873d08fa 0x7c15182f1004e 0xb14248401f8e36 0x175c28d85670316)) (q (w 0x119c21f818d0baa 0x91401a80110242 0x153c3dc815709aa 0x17bc1d0876d06ae) (w 0xeb420b827d0702 0xa60f984b8804f 0x7a01ac1330469 0x7e410540898b2e))) (q (q (w 0x212c255409b82e6 0x18dc38c86e10e92 0x3a600983330e2e 0x12ec1a188f50f09) (w 0x36c0f284fd07ea 0x9d40e881410602 0x824105860300f6 0x2c00a81f90f6a)) (q (w 0x111437040158136 0x1c5435186370e32 0x1a5a099c3330d12 0x128c00f41478ab2) (w 0x31c0f7882e82bf 0x62e09c885e818f 0x7720c6c429003d 0x12240af41ab8682))))) (q (q (q (q (w 0x1ba20afc2bd0756 0xc620eec63f00a2 0x51a0f7c0cd03e6 0x5ec33e41198232) (w 0x11120a3c00d0d3a 0x144400f4243855e 0x9760bb881c848b 0x1b0435a84d90d85)) (q (w 0x46413c427d8d92 0xa76456829c852f 0x1ad40bd80510c59 0x8f42bd418b8316) (w 0x125424b80ed002a 0x52c0c5800b06a2 0x18b20c5c04b001a 0x7f435a805104ce))) (q (q (w 0x24640c581ba858b 0x340fe82c504ea 0x6ee00585828317 0xb161ee80510091) (w 0x50400687f304de 0x7dc0f2818302f6 0x80c1bf87a30272 0xccc1ac41e58232)) (q (w 0x74c0c5864505ab 0x80c0be81dd02d2 0xbc60bd863d028e 0x6ac0ec80c70c49) (w 0x14b426a81010682 0xbc431683570252 0x189c31c862f0c7a 0x5a4028805300aa)))) (q (q (q (w 0x4640a3820302f6 0x764063865085e3 0x14b408083410356 0x1ad4094835709aa) (w 0x19ac37186cb0406 0x18c4026804f0dce 0xb5437740c78232 0x1b9c06381d30316)) (q (w 0x5f40ee816905e2 0x31e0a3820302f6 0x62e06381e5028d 0x62c316834104dd) (w 0xdfc13c87a307d6 0x5f40ee813f02d2 0x18e402a80530406 0x3416281470c5e))) (q (q (w 0x31c09c87f30c76 0x4640bd80510282 0x62e0bd817d0666 0x6ac28f82d105b1) (w 0x404084814f0bbe 0x80c1ab852d031e 0x24c07841d38232 0xcc03c850281e3)) (q (w 0x31427381f109d6 0x151c0db812301e2 0x189c025814b03a6 0x1e8c0c7862f0c72) (w 0x9e41ab854f06fe 0x11dc2f0846f0406 0xa1c0d640338232 0x191428081c11066))))))) (q (q (q (q (q (q (w 0xccc13c83e50066 0x62c00f89190c5a 0x34028805300aa 0x4fc09c814102d2) (w 0x51c101817d03ba 0x464063840902f6 0x70426383e28067 0x74c0d586ef034a)) (q (w 0x14b41998109029e 0xd5c0db811b0be2 0x1ad40c7835306fe 0x774006801f1232) (w 0x1b8c36584090406 0x18c4026804f0cd6 0x22ac0da404d8232 0x3402687f3058a))) (q (q (w 0x80c103404d8406 0x132027c119028e 0x5a40a5804f0376 0x4fc09c81410096) (w 0xcc063817d028e 0xb6c00f403382f6 0x13e24f801e809b 0xeea029c3b5003d)) (q (w 0x120c0cd40798906 0x3c624182e4818f 0x562055c1190155 0x464266411b8232) (w 0x51e16f801e8273 0x11aa0a7c11908dd 0x46414541598232 0x66e08c828e8317)))) (q (q (q (w 0x11c20cbc197003d 0x184400f41a58232 0x6ee24183b8835b 0x7a0e9c1190621) (w 0x164c00f41e5916a 0x81e08c83148407 0x1102137c2e7003d 0x4641a742798232)) (q (w 0xa2e08c8356850f 0xe02147c11906fd 0x4641c642d18232 0xb6e08c83a085b3) (w 0x7a16fc1190d19 0x46408742e58c3e 0xb9e3bf801e821f 0x20203fc07f003d))) (q (q (w 0x167400f40818232 0xbe608c840685e3 0x572180c483088d 0x464211415d8906) (w 0xc5608c843a8623 0x7a16ec2dd003d 0x89c00f431989a2 0xc8e414801e844f)) (q (w 0x7a1a0c11908f5 0x93c00f4045808a 0x92e125801e849f 0x20ca126c24d003d) (w 0x46426543438906 0xc608c80308697 0x13521a7c11909a5 0x46425a43578232))))) (q (q (q (q (w 0xbfe08c82fe86b7 0xc5a19fc119067d 0x4641a643178232 0xd7608c84e6869b) (w 0x7020a6c1190299 0x120c0ff41c18906 0x6c608c81b083ff 0x87a146c1190519)) (q (w 0x8f400f421f8906 0x1b6036801e847b 0x7a1b0c1190801 0x38c00f437587b6) (w 0x6be08c81ae81c7 0x11d2153c2a7003d 0x9a21bfc01f0232 0x120c11042698232))) (q (q (w 0xe0624189188443 0xc1a1c2c1190a2d 0x120c04c43078232 0xe3608c84168133) (w 0x73a1d0c11908ed 0x46425b41cf8232 0x464241845a876b 0xeee24184f28773)) (q (w 0x7a19ac4830669 0x11e400f40a38146 0x4640f343c38232 0xf1e08c850283cf) (w 0x5c21a3c483068d 0x9c400f41718906 0xf6e287801e84e3 0x762088c111003d)))) (q (q (q (w 0x46428941d98232 0xfae08c84d687c7 0x672140c281003d 0x464117419d8232) (w 0xfb608c840e845f 0x7a161c4830585 0x22c400f425784ae 0x90608c824087e7)) (q (w 0x7a0d0c1a1003d 0x46428c401f872a 0x9e08c8026872b 0x225a01ac1190069) (w 0x43c1e141198232 0x1f642cf87a90d76 0x1c7c381876305a2 0xb3602f82cc821f))) (q (q (w 0x20621fac40d0e39 0xd2c0f04401875a 0xd2e066836f03e6 0x59a1b7c2ad0681) (w 0x1174001805d026e 0x1c0c196870e826f 0x101e1f387b882cf 0x1b0435f841d0d31)) (q (w 0x1aec0e681d2881b 0x1aec05a86b4881f 0x63c0ec44138d86 0x10761cc831e882f) (w 0xa220fc0cd04d1 0x1e8429b402986f2 0xff43e3828e8847 0xc0e181862a87fb)))))) (q (q (q (q (q (w 0x2a213c64b037a 0xdfa1b8c50b06e2 0x82c35786170052 0x1ac43b1881d041a) (w 0x1e6c21186a1084e 0x1a8c079862b06e2 0x10a62d4819a8847 0xc0c0bd84230c95)) (q (w 0x2ec03943038c96 0x60c0274073841a 0x108e21884808177 0xd02216c36b0681) (w 0xbfa21cc6bb039a 0x3141ae443b80a2 0xbb40168404887f 0x152c38a402d827e))) (q (q (w 0x1b1c1cf840e827f 0xe541fa866285db 0x32c381439f8682 0x1016032822c8197) (w 0x10dc0fa851d0011 0x10c2e6440f8732 0xe5c1a380eb01da 0x31406583478f42)) (q (w 0x1c5a220c0150d76 0x24420b83390382 0x179c050802b0d12 0x1e841cb83470f8a) (w 0x1aec1bd87d306fa 0x1c0a015c441002a 0x1aec3b1802b083e 0x109c1b2852b002a)))) (q (q (q (w 0x1302015c657001a 0x29407583510f6e 0x105c38b40918732 0x13940e888030382) (w 0x3140ae8091090e 0xac1cc80a501d6 0x4aa015c00d084e 0x1af43608101020e)) (q (w 0xe4c0a981870322 0x12c1038353036a 0x3ac0768093014a 0x166414585570a9e) (w 0x3cc31e409185b2 0xe2c0c781d90cba 0x2c0b48091018a 0x70404c820b0966))) (q (q (w 0x74400d81fd0fa2 0x109c0158487038a 0x1294191401b801a 0x1a9c2d186130756) (w 0x1d6417380e3044a 0xdf402684530d56 0x16a43a787d306f6 0xd9408d85ad0eaa)) (q (w 0x932015c6af0606 0xbc4044823d010e 0x13405b8758810f 0x5fc03740918732) (w 0xaac15686ab0c56 0x1bc0d9818a80df 0x10c01e86a30606 0x2411282510d3a))))) (q (q (q (q (w 0x92c048822705ce 0x2dc111836504b6 0xe640f2835f035a 0x21c0448197009a) (w 0x134299403d876e 0x37401e4043810e 0x2c411380e30012 0x65c0268399016e)) (q (w 0x21a037c0870112 0xac01e409181b6 0x2244012832707be 0x9341278399044e) (w 0xb9403782030d46 0x1140d04025809a 0x65c03780250012 0x24417280870112))) (q (q (w 0x9ac1db40258086 0x1341cc83250472 0x29c1138375004a 0xdd41af80471076) (w 0x2ea015c04d0732 0x7cc17b81df094a 0x36c35883030d32 0x92432583db018a)) (q (w 0x14b41b2804d0fa6 0xac35180d10b6a 0xcec18183270d3a 0x181427b403d8d56) (w 0x1f0a01ec03d004a 0xedc21083db010a 0xb9c1f984f707b2 0x94015803d044e)))) (q (q (q (w 0x43c32b40258732 0xf615184288057 0x1a7437781ef0d69 0x10e16382df0ca2) (w 0x195431a80f306dd 0x1b02022c5310e06 0x1cec32e86a903de 0xdc402282c70086)) (q (w 0x1d8c343800b01ca 0xe5c1cc800d0002 0x142c09a800a8087 0xe2c1444045872e) (w 0x1b2432686b50d86 0xf1c19384c2808f 0x19940c7843d033e 0x107c32586510cbe))) (q (q (w 0xa22026c00d058e 0x1c4432a863501e6 0x11c026870b0a62 0x10c1b880450056) (w 0x4343800b01ca 0xe5c00687630732 0x10c3e8800a8087 0x11602d80e68087)) (q (w 0xdb430081c30c95 0xb44134836509be 0x136136871c808f 0xf1a037c00d0701) (w 0xb1c1ae826909da 0x1f641684091831e 0x1e7c16d40998f32 0x2de06b852e814f)))))))) (q (q (q (q (q (q (q (w 0x1d1a05dc30d05b1 0xdb415a40d78762 0x1aac31586a10c96 0x63c41c40dd8d46) (w 0x8740be80d481c7 0xa2c16284e081ab 0x11642c8410f86ae 0x5ac08381aa8237)) (q (w 0xfac0a988350192 0x46c009812900a2 0x153c296834b0e06 0x9e414585a50c1a) (w 0xadc370863705b2 0x1c4c368881d01aa 0x1a8c0f987630e2e 0x1e242db40c9801a))) (q (q (w 0x4c005812906ae 0x1c5c064816902f2 0x32600686570ec6 0xa2c2a7839102a5) (w 0x60400986370252 0x1d8c38b816902f2 0x2c28640d58d76 0x4c00685b708ae)) (q (w 0x21840f0411b8ec6 0x1c5c2c881290196 0x7b406283ea8197 0x18dc49b80ed0257) (w 0x12c28586e100a2 0x1c5c08d88350196 0xa2c296854f0026 0x32442940138ec6)))) (q (q (q (w 0x200c435814500b6 0x4c22c814b0416 0x212a009c0d50d76 0x16c0a480090f42) (w 0x161c025805d00be 0x1b843b1871705b2 0x5942b780e68193 0xa3c3d186a30192)) (q (w 0x151440140cb8ec6 0x11fc0f683530632 0x3bc106820b0126 0x1a8c0a584510a16) (w 0x1d8c14787a3001a 0x1c640b987170d76 0x1a1c0ce40d58026 0x199c04d80db0e06))) (q (q (w 0x32438c411b818a 0x46c00980d50193 0x32600980c881ab 0x161c0a486831095) (w 0x199c46f82d90e32 0x17c02d80090192 0x1b8438b804b00ba 0x81c11b807080bf)) (q (w 0x1a8c333809b11be 0x5cc0654071801a 0x24c03880130e32 0x3b4073850b072e) (w 0x17e00680d500be 0x1c602f81c50eb9 0x8240b481ed0231 0xb5204dc1c5041a))))) (q (q (q (q (w 0x4a064c16902ee 0x32410640cb91be 0x1c7c06587190ec6 0x1c5c02f81c500e2) (w 0xa5404b82f480bf 0xaa40d781d704c6 0xb642d28599073a 0x32614e829e80e3)) (q (w 0x84c25981290719 0x32e3598763042e 0x58c02582a10d95 0xb641c68587024a) (w 0x115c10b82130422 0x237c06581790ec6 0x49441882a08197 0x84416c838d0b0e))) (q (q (w 0x1b5206ac2170426 0x1b6a08cc0cb0896 0x1b4436780bd1186 0x14c3b18119072e) (w 0x1b5422b82150426 0x10c22540bd8196 0x2f606586d5017a 0x13bc02580a70541)) (q (w 0x29e36582110426 0xf4c065c76d05b5 0x84405386810212 0x29e05e86d3042e) (w 0xd4400585830725 0x161c10982a10096 0x4241e985c70b32 0x1b4c10882170d02)))) (q (q (q (w 0x29a05ec6cb017a 0x1d8c06a40a78ec6 0x116405386d502f2 0x1b42053c0bd0d96) (w 0x84c10885870e96 0x29e36580a70dae 0x29c05ec76305b1 0x2a61cb80a8814f)) (q (w 0x29e053800d0d35 0x23b206ac0150e3d 0xf1c10383fd094a 0xbe41b684988233) (w 0x95c137411b83a6 0x1e0298007028e 0x1f12029c8a506a1 0x4d61cb88bb0bce))) (q (q (w 0x19ca0a4c3970ec1 0x54e07a80fb0a76 0x32e3b180cb079d 0x1cd20aec00d0d55) (w 0x3220b1c6e908e6 0x3263b182d90b0e 0x5963d0877b0e31 0xc9c20181d1017d)) (q (w 0x5ae3b18268817f 0x46c13c80710851 0x1c8c33b8305017e 0x1c6432f80c50e16) (w 0x123a05fc7630dd2 0xa0416c82250b0e 0x2343858245064a 0x5f63b186e90f42)))))) (q (q (q (q (q (w 0x1cd410581410685 0x494097835504b6 0xd7418385a503da 0x1bec0be876305b2) (w 0x1c2c077804b017e 0x1b0c04180c5013a 0x197c3d080050fda 0x59400686ab0fca)) (q (w 0x1bea0a0c6e90e32 0x1c643bd8399017e 0x2743d0808302ba 0x12c06440838282) (w 0x5940cd832901ce 0x19dc03a82790b52 0x1bec3d0870b0e46 0xccc37487190732))) (q (q (w 0x2c04e8083008a 0x552022c7630282 0x1d8c0ab40838ec6 0x3263b181b6817f) (w 0x230a073c76303a5 0x1d8c18941418ec6 0x4563b1811482ab 0xa1a0abc763040d)) (q (w 0x1d8c21e415d8ec6 0x5f63b1828a82cb 0xb420bfc763051d 0x1d8c16d41878ec6) (w 0x64605385228317 0x86a0cbc0a70eed 0x29c057419f814e 0x68605387de815f)))) (q (q (q (w 0x146a0d6c0a70ae5 0x29c1d141b3814e 0x2063b18080836b 0x40a0dbc76305f1) (w 0x1d8c20c4103814e 0x70e3b183108383 0xd020e9c7630629 0x29c15f41d78ec6)) (q (w 0x786053888683bf 0xd5a0f2c76306b1 0x1d8c1a441ef8ec6 0x81e3b1833e8407) (w 0x532067c0a7019d 0x78a0a6c0a70ec6 0x1d8c0d841e38ec6 0x2d63b180b48363))) (q (q (w 0x14220d7c763035d 0x29c13942118ec6 0x8563b1838c8427 0xee20e7c763039d) (w 0x1d8c22a42178ec6 0x79e3b181e68437 0xf520bac76302e9 0x1d8c0ce421d8ec6)) (q (w 0x1d8c053822e833b 0x8963b183ec8447 0xa5a113c76304a5 0x1d8c120422f8ec6) (w 0x1d8c1444237814e 0x3a63b180e8847b 0x9e0538763004d 0x6aa120c76304f9))))) (q (q (q (q (w 0x1d8c01a40a7814e 0x6ae3b18394806b 0x43a124c763073d 0x1d8c014410f8ec6) (w 0x11e3b180468053 0xff205dc7630175 0x1d8c209424b8ec6 0x93e3b1842c849b)) (q (w 0x20d204cc7630131 0x1d8c17642518ec6 0x95e3b1843884a7 0x1c2048c7630121) (w 0x1d8c08c40718ec6 0x46e3b1811a8233 0x66212dc399086d 0x11740984199801a))) (q (q (w 0x195c14686ba8263 0x682131c38f0e3e 0x161c05e42698366 0xe9c10941a7834e) (w 0x84e04a830b036a 0x10d41fb80af0b95 0x48e0d2814f0246 0x147a135c2650641)) (q (w 0x3cc31841b38366 0xca43b5426d8ca2 0x9ce28286aa84df 0x55a13cc32f01cd) (w 0x9f60c7835d1296 0x1c5c00982b90e31 0x1e740cd42818d76 0xa260f080fc850f)))) (q (q (q (w 0x1c5c35d83e102f9 0x18400f806c8517 0x36c4168086851f 0xfc006806d051e) (w 0x24341cc879306a2 0x6c3da428f8f6a 0xb8200dc1bd051e 0xe841938073007a)) (q (w 0xa9c12280070d0e 0x50c004881d0a3a 0xfc133817b00d6 0x12cc1a8825b0f26) (w 0x1e0528399084a 0x1a1c0d7819b0e05 0xe842d483270666 0xf446f80de807b))) (q (q (w 0x1c00f8005018a 0x1edc15e8793007e 0x161cc83510042 0xa9c19e82fd009d) (w 0x1400481470116 0x6c3c98351007e 0xe8421440058732 0x18403982a30056)) (q (w 0x1302003c3270d0e 0x58407f81eb0716 0x1574003845f0892 0x7b4102813b0286) (w 0x7140628351007e 0xc0c00287ad0be6 0x234052831f001a 0x147400d83990f26))))))) (q (q (q (q (q (q (w 0x99c0b98060800f 0xd4401f80070416 0xfc00483990f26 0x1e1cc879306a2) (w 0xe64010832702a9 0x7cc1ae403d838a 0x31401e86c70cc6 0x3cc332403d8f5a)) (q (w 0x96c00d86450e3e 0x9d4037401b800e 0xe643c987bb03ee 0x1eb40e8803c809f) (w 0xd441cc879301b6 0x14003801b009e 0xc92002c00d0606 0x1e1cc893d066a))) (q (q (w 0x3c200dc1690709 0x2bc07e403d811a 0x562037c4af0186 0x1bc159821109d2) (w 0x17fc0e481c70272 0xcb41d081b10bc2 0x1ce258828880df 0x1b9a045c3970a91)) (q (w 0x1c241b6873502ca 0x1974079863d0116 0x3b4077803b0a42 0x1974079863d00ae) (w 0x2f403882868077 0x27407586e7018a 0x19d43cd803b0012 0x34354852b0e42)))) (q (q (q (w 0x22c384836d000a 0xee32e80f30c7a 0x1ce402bc17b1039 0x18f41b8803b065a) (w 0x14295865d01e6 0x1c241b681d70077 0x1f9c05b800880e3 0x77c14640b78f36)) (q (w 0x6f40dc873b0556 0x1b041b68721005e 0x22c3848371016e 0x15dc04b86f881e3) (w 0x12c259876b046e 0x27407784250dce 0xba4078800900ea 0x4bc11d8207057a))) (q (q (w 0xe8405e860d0b4a 0x1c8433a8071048e 0x1e6c00686a90076 0x2dc36080cd064e) (w 0x1974045870906e2 0x1c2432e836d01ce 0x1b9a038c03b0116 0x18f401d81b7055a)) (q (w 0xf94271403b80e2 0x74440e8169034a 0xfc046800880e3 0xd442bb87930042) (w 0x1ce419686f90732 0xee01d83270ab2 0x70a01fc25d0965 0x852007c00f0022))))) (q (q (q (q (w 0x462008c0370072 0x60c0af4037831e 0xe608483ef0192 0x1d61d285890341) (w 0x4c204ec7c702fd 0x63410540b782e6 0x3405b40f183fa 0x3f628582c8816f)) (q (w 0x9ea08cc1ed087d 0xffc15583290656 0x1af412682910456 0x4c636186bf0d6a) (w 0x4e637280b50e59 0x61c2f7827302e1 0x51e15981b68287 0x97c0da83e90359))) (q (q (w 0xaac1e682cb0582 0x8ac04f82170522 0x2f42cc858702a6 0x5561d6817f111e) (w 0x2ea0acc40b0499 0x744114415f85e6 0x141c09e813b1026 0x2c0bc800d0a16)) (q (w 0x5c6196814c827b 0x442037c3e700dd 0xaac0e741118086 0x1c3c39f87310e72) (w 0x131403f417b8dda 0x3f40fd82bb07ae 0x5843e880430732 0x5cc285820b0276)))) (q (q (q (w 0x26402240438016 0x7b40048043034e 0x1a1c105804b00ba 0x5cc228805f0076) (w 0xdc428581110fa2 0x5ea021c00b0536 0x2dc343802b0422 0x10c09e83330fa2)) (q (w 0xe641b1800b06e2 0x2c072800b059e 0x1aa41d486aa8017 0xae34e86990c96) (w 0x10e1ff83b50dd9 0x16f2005c3970015 0x1c9a02ec3b30322 0x24c411a407f86b6))) (q (q (w 0xed4021873e81cb 0xefc1e0841a8087 0x4460ed80c881fb 0x9c209ec19d0e05) (w 0x3441ff832706ca 0x804068872c82c3 0x9fc0cb40d1865a 0x93c36441738432)) (q (w 0x10ac35a41838d72 0x227415e88b2831b 0x19420c8c00b0f96 0x12620cbc6e70696) (w 0x12ca055c0ab0a6a 0x1ea40cb419d80be 0x1c5a0cbc7d90b3e 0x5cc0eb403b8076)))))) (q (q (q (q (q (w 0x3ec02e41738562 0x3ee198814680bb 0x51e43980d10091 0x446084811106c1) (w 0x1be002806f0a55 0xc60c481f10061 0x5ca0c4c06f0d91 0x1ad20b9c3a10bc2)) (q (w 0x69e35f86b90a4e 0x65c377409d813a 0xd940eb41978dbe 0x4c1e5813e835b) (w 0xcdc104413f8d76 0x54406281ed01d6 0x546005818f082e 0x1cca013c0271099))) (q (q (w 0x4241ee82fb04b2 0x82408c80ea835f 0x151c06481c50126 0xea064c00b031e) (w 0x82a08cc4b3027e 0x12c0b480ed0256 0x5f42a7825103de 0xffa095c00b0252)) (q (w 0x1ad4361813f929e 0x75a0d8c0bd0f3a 0x3f41e841b583d2 0xca415583ff0456) (w 0x179c00441b98656 0x71e00581c38f42 0x12cc024813f05f5 0x155c0d880c90292)))) (q (q (q (w 0x3405e817d0f3a 0x3ac2aa87c4827f 0x7140ab80930363 0x3242db84b30eba) (w 0x1aec0c7817d0aae 0x4fe005800d027e 0x3bc0f383270041 0x24010c0b304b6)) (q (w 0x55e005851d027e 0x2c0ab80d90f25 0x86005802082af 0x7d405483330359) (w 0x1ccc11e865a8153 0x324084804905f6 0x12cc0ab83630262 0xd14204800d0292))) (q (q (w 0x155c05e879d0b0e 0x12ca098c13f02fa 0x3406485b70292 0x4c435d817d0aae) (w 0x4fe00586068263 0x2c3b041318262 0x3ac04685948293 0x2c0278009015a)) (q (w 0x2c428844e809f 0x23405285be811b 0x6d2046c1bb009e 0x4c404641578c02) (w 0x6560058194811b 0x11c24c41ad814a 0x72600680c50492 0x24c0d381470191))))) (q (q (q (q (w 0x166400681c901d6 0x5f42ab80bd0f3a 0x208406441478016 0x5f42ab800d0d72) (w 0x3406280468393 0xdc0d340478392 0xb1c02380eb0126 0x52425981470392)) (q (w 0x2c1b180bd0b32 0x12ca01bc131011a 0x3406485b70ec2 0x1aec005817d0aae) (w 0x6b40274037806e 0x25c04a826e808f 0x69c15481150282 0x166435a81830d92))) (q (q (w 0x17c416380f9017a 0x42432d404f82fe 0xb1c02780c90476 0x17c425982c30392) (w 0x5fc05b85a50aae 0x11c1b180bd02fa 0x2ea027c1bb123e 0xb1c115809111ae)) (q (w 0x1c0c38a86e10e3e 0x11c1b1804f0d76 0x6ec0988037123e 0x2c0d840378016) (w 0x13e005844a808f 0x2c4024037806e 0x2c3cd8316811b 0x4c600585e6822b)))) (q (q (q (w 0xcb405580b50e81 0x136021831d009a 0x7ea055c60107fd 0x11c259414187f6) (w 0x1b1c20380a50212 0x220a3c6bf0d86 0x544259808d059a 0x5f42968557028e)) (q (w 0xdc01d817f111e 0x82c0ad80ee828f 0xd7413e81ed0126 0x11840468221018a) (w 0x1a0c0a381590a1a 0x11ca0a3c00b006e 0x1ae435a818d0936 0xd9c07d801682b7))) (q (q (w 0x1bb41d683e706d2 0x1b9437186df0dd2 0x87a00bc17f111e 0x6fa0d3c00b014a) (w 0x2d419381a7015a 0x22056c00b059a 0x2b616680ad008a 0x150404980c504f9)) (q (w 0x5c0568195832a 0x56c0a884b3036a 0x155c05e8587060a 0x2c01d817d0a5a) (w 0xeec0aa8138802f 0xb0c0bd818f065a 0x5c1b1814302b2 0x17c401d800d028e))))))))) (q (q (q (q (q (q (q (q (w 0x12ca00bc03702fe 0x2c18d40ad82a2 0xacc008807c828f 0x6dc073827704fa) (w 0x165419380b10126 0xb3425282bd028e 0x12cc086848d0922 0x63c0a880c9075a)) (q (w 0x1b94371866b0dd2 0x5f429685570d6a 0x46005817f0be2 0xaf41f281c10345) (w 0x1f6263814709ba 0x12940e980e512a5 0x67c2c485f700fa 0xa0c0c8823f0342))) (q (q (w 0x6341ff832705de 0x1af436182d7049a 0x17c405e879d0b0e 0xc140c385cf02fe) (w 0x1f44300407d8016 0x2f43ce83ff00a6 0x1140ca80088163 0x54425982cd0162)) (q (w 0x14b42ab801100fa 0xdc01d801702fa 0x4b40d940118016 0x1f4437784a1095a) (w 0x12cc24684910596 0x3241d68105021a 0x1b8c335818f02a2 0x14b42ab86b50dca)))) (q (q (q (w 0x173c0bf85f102fa 0x57a022c363030e 0x84c1d38265001e 0xa4420a83ff0656) (w 0x1b0c126818d0456 0x1e742c386bd0d7e 0x5fc4478153017a 0x12c1198122801f)) (q (w 0x31410680ed02d2 0x84c1a9827d038a 0x3f41ff82ef0656 0x1e742c380b50556) (w 0x17840be8557017a 0x50a03ec00b0742 0x544259807d026a 0xd8c0228153001e))) (q (q (w 0x3400b84c70022 0x5f429685570076 0x3e01b817f111e 0x4a443b802709b5) (w 0x1c5427a84b30b6e 0x1aec338871900be 0x223c01d800d0e26 0x3c0c385cf02fe)) (q (w 0xfe43e2400f806e 0x5640ad83270f26 0xe6a008c00b049a 0x54406484b301fe) (w 0x5f4296855700f2 0x2f42c3800f0022 0x1c2008c0370076 0x1b0c126818d064e))))) (q (q (q (q (w 0x12ca00bc3a10bc2 0x155c01d81510ede 0x5c005817d0a5a 0x3e00780370022) (w 0x3c35d805f0159 0xec0be85570a5a 0x11a40d0400f806e 0x75c17784c90506)) (q (w 0x173c0bf85f1036e 0x6042114011830e 0xab414a862d0822 0x21341f280110546) (w 0xd1402984b3081a 0x173c0bf888f001a 0xb5c35f86bd030e 0xc1405e879d04aa))) (q (q (w 0x5e00680768023 0xa8c14c801b0901 0x103442683e504ae 0x49421880170966) (w 0x1ae413084010822 0x153c01d800d0022 0x173c0bf888f02fa 0x1afc35a8013030e)) (q (w 0x1ae2008c6c705ae 0x2042598093008e 0xd8c205834d0402 0x1ad435f86c70022) (w 0x4c05e85990076 0x5c09d820a8023 0x6e259801782f2 0x155c01d801102a2)))) (q (q (q (w 0x1e4a008c17d0a5a 0x8600580210f8a 0x60c1b582990445 0x21341b180210d72) (w 0x1afc16b86c9069a 0x223c35e86690d6a 0x5fc00b84b310b2 0x4c00b84b302a2)) (q (w 0x5f42ab852d0022 0x2c3c440118076 0x2c3c480108043 0xd8a007c00f006e) (w 0xd8a008c1610372 0x9e272890d02e2 0xde0068137038d 0xdc026815706c5))) (q (q (w 0x1e74007845d004e 0x1ba437186e5017a 0x5cc0d040278dda 0xde07d814d065e) (w 0x30c0f08279015d 0xecc2dd853f006e 0x9c2598109079e 0x1ba437680fb07ce)) (q (w 0x102400786e50dc6 0x5fc44783a10bc2 0x2400f8574804f 0x7e00580a90bea) (w 0x7c01bc06d0f69 0xbac1f18268808b 0x6341528095012e 0x54c09c807f013e)))))) (q (q (q (q (q (w 0xcb40d5804301a2 0x223c1d085ff0b32 0x2f43ce825502fe 0x1d041bf865e808f) (w 0x11405586c30e16 0x12cc0238363003e 0x2f43ce800f0292 0x441fa401f804e)) (q (w 0x17842c38409069e 0x1e741ff82ab0742 0x1cc439f8663017a 0x3c013801f02ea) (w 0xccc1e5822e8023 0x2c38c840f0ec2 0x12cc09b81c2803f 0x1c5400f83630a72))) (q (q (w 0x200a00fc00b0dc2 0x7c01b83630a72 0x1b8438a800d09ca 0x9c00f83c2804f) (w 0x223c00887190ea6 0x46007800d02fe 0x4200fc37f0ca1 0xe405d40118ab2)) (q (w 0xf8c10e805d012e 0x1024084822b07de 0x5fc447817d0aae 0x2c2258010804f) (w 0x28a008c00b0c0e 0xe604383b7014a 0x10a022c169021d 0x2f43ce8047929e)))) (q (q (q (w 0x3c4006803906c6 0xd8a026c00f0022 0x2f43ce8037008e 0x11e00780f1009a) (w 0xf2c31b80510515 0x17c37081bd0966 0x1942023c011008e 0x150c377810b051a)) (q (w 0x302026c6b50dde 0xaac08940538356 0xe41b1804300a6 0xe843ce860d009a) (w 0x44023800d017a 0x18340264039801e 0x156401c40438742 0x1360cb86b48073))) (q (q (w 0xd2c32f4053830e 0x63424c806d8e82 0x169430081d707fe 0x5f429680bd0f3a) (w 0xec02983a10c1a 0xe602380110072 0x3b429680c50b19 0x2402c817d0cae)) (q (w 0x2c35d868303ea 0x12cc140863705c2 0xe402f86e10e3e 0xe6008803b008e) (w 0x4aa023c1090255 0x12600686b50092 0xd8c08a8537062d 0x2243ce855900a7))))) (q (q (q (q (w 0x1e240cc83b7017a 0xe400988090d06 0x17e005800f0022 0xc9c153800b0939) (w 0x198a038c60101ce 0x35c19681670696 0x39c2d2852d0c1a 0x2f40be83a104a6)) (q (w 0xec038860106c6 0x502038c0131012 0x12f432d407788ae 0x17c031807080f3) (w 0x3e00780110072 0x1a8c249894f03ad 0xe6006800f0023 0x1a74351823d0c95))) (q (q (w 0xe4358800d0d56 0x181c01cc00f001a 0x34008405f8016 0x984097864a8023) (w 0x202400840718d42 0xa43254011801e 0x762014c00d0d5e 0xc4081819310ea)) (q (w 0xe0c259826b0256 0x1a9403b80170d4e 0x173c0bf85f1001a 0x1ac401c8029030e) (w 0x1a7435186990022 0x34007805f0076 0xd8c01280368023 0x124c07886af0356)))) (q (q (q (w 0x1ac200bc00d0d46 0x3435180170056 0xdcc1bb8074802f 0x1f54325822b076a) (w 0x1a941a2802506c6 0x1e7412a85990d4e 0x21643578789017a 0x34351869d002e)) (q (w 0x2f42d280710016 0xec34e86a30d32 0x18c0294029801a 0x5c35180250d06) (w 0x2f43ce80110052 0x5e006800f00be 0x5c350834b0c95 0xe842d2852d0c1a))) (q (q (w 0xec34c80bd02fa 0x17c00880290d62 0x20a007c00d001e 0x196c028816f0212) (w 0x46328865f0c4a 0x1914312834b0c69 0x96005850c802f 0x3aa014c00b01dd)) (q (w 0x2c076402b8016 0xe600587e68063 0x226a029c00b0f35 0x2c3b7405f8016) (w 0x18e062816a8017 0x23c02e8127021d 0x203c29c80cb0462 0x8740bf888f07ce))))))) (q (q (q (q (q (q (w 0x1c60be85570212 0x17403380970031 0xf8c1f7823305fe 0x1ba405c81dd0c7e) (w 0x662ab8109043a 0x1c437682430c85 0x2f42c3817d0032 0x1cca00cc17f111e)) (q (w 0x1afc398880b01c6 0x1c60bb84b280cf 0x1fbc38882af0069 0x1c2a01ac6450dde) (w 0x10ea036c6c300da 0x8e35a862d0046 0x1d0203ac1090192 0x12c0184035806a))) (q (q (w 0x1b041aa8225018a 0x117425940778d72 0x1860a5806080fb 0x12ca02dc05b0965) (w 0x17f425940818262 0x2260a484b2810f 0x12ca047c7d10965 0x17c259409590fe)) (q (w 0x2e00584b280bf 0x12ca04fc14b0435 0x52c07440a3822e 0x2a60a58132814b) (w 0xf2a055c1370965 0x2dc25940ad8296 0x2c60a58118815f 0x12ca046c08d0965)))) (q (q (q (w 0x1429540b5826a 0x1a40328082816f 0x32408480668107 0x1b1c0c486c280cf) (w 0x2e635e86690d76 0x17e02f80a301bd 0xc401480850b99 0x28e05b82330096)) (q (w 0x8c2ab80c90031 0x66084800d02fa 0xe1a011c0f30ca1 0xa43f0804b02d2) (w 0x2dc13680090142 0x8c22140bb8f42 0x1f840258169070e 0x3405d80d90062))) (q (q (w 0x6f419980a9016e 0x2bc00780b7001a 0x2ee02980088047 0x30631d80f30cb5) (w 0x3c01187150116 0x2dc0de80188047 0xdb432d40c3801e 0x1c1c372832d02ca)) (q (w 0x30c38a87310e5a 0x3c05b80af0046 0x6405a40238812 0x102400780b70116) (w 0x5941bc865a8033 0x1cb439986e5065a 0x2dc00c87150e62 0x17a00cc023001e))))) (q (q (q (q (w 0x17e006807d0156 0x1bb4335806f0ddd 0x8da03ec6e30dd2 0x17404b80550222) (w 0x223c1f183ef077a 0x155c084821d02fe 0x1f4370405582fa 0x155c033805480bb)) (q (w 0x19e0bf85f102fa 0x2ac02f83330145 0x3405c805d00ce 0x6405e85870812) (w 0x17600780b70046 0x1b9402fc2ab044d 0x1cc439687070e66 0x8c00c805d0e2a))) (q (q (w 0x6609f800f016e 0x2dc35d80550dc1 0x20c1134023801e 0x5f42ab807480bb) (w 0x1d642c801880cf 0x1b0c35a83c90829 0x154136407d8d76 0x3403e80a900ce)) (q (w 0x2d405e85870812 0x4fc045800f016e 0x154060871480ab 0x24202ac00f0116) (w 0xebc39985bb019e 0x3242a88109020e 0xdac031802a80cf 0x19c04e86c90126)))) (q (q (q (w 0x155c0e482c701f2 0x18e0bf85f102fa 0x14e40cd83e510c5 0x1b2435a818d06d6) (w 0xe842d486bf0d72 0x1bba033c17f111e 0x196a00fc6df003e 0x9c399870706fe)) (q (w 0x18c09f8067003e 0x324011401f8812 0x3435d87150b6e 0x2240be85570812) (w 0x1d402a8089003e 0x6600780b70032 0x16c04380a10051 0x2200fc00d00e2))) (q (q (w 0x23400c86830102 0x25409d801e8047 0x1c1c037870a803f 0xd419982270cde) (w 0x5ec196807f003e 0xe842ff819d0076 0x23c00d80b70046 0x1b200fc00f0032)) (q (w 0xccc40e81690f2a 0x6c00f803f006a 0xe8430685e10076 0x61c2cf817d0a5a) (w 0x3c05b80190046 0x54435f401b811e 0x5f42968557069a 0x3c02380b8803f)))))) (q (q (q (q (q (w 0x8e00c803b0036 0x161c3d280470c59 0x1240608027817a 0x22c0be854f0162) (w 0xec00d800f016e 0x1441c440358032 0x9c383863b04c2 0x153c02481bd0162)) (q (w 0xd405e858702fa 0xec00d800f016e 0x17c383403f8032 0x1cb438a87310e66) (w 0xd400780b70046 0xdac03b4023807e 0x167c02386b90d92 0xb4c40c4055830e))) (q (q (w 0x4ac09482030202 0x1afc39887330e0e 0x4c49b81ed00aa 0x61c2e780490046) (w 0x6401d801b006a 0x8e01f800f016e 0x1ae4364805d0c59 0x153c08480470d8e)) (q (w 0xc2202dc0b702fa 0x18ec113806900ca 0x1afc39887330e0e 0xfc01180b100b6) (w 0x3401a817d0a9e 0xec00d800f016e 0x7c35a40238032 0x14b42ab80f102a2)))) (q (q (q (w 0x231c171401f82fa 0x6400d80230b22 0x1ccc03c8706806b 0x15435a403f8d7e) (w 0xd401f80470d76 0x8c00f817d0a5a 0x2dc00c803b0036 0x11440e401f801e)) (q (w 0x12401386bf0252 0x7c05880b7001a 0x3c011817d0a9e 0x6600c803b0036) (w 0x2c00c401b809e 0x7e03484048017 0x1e841c581f50175 0x3140e6816a8047))) (q (q (w 0x1ae412580930056 0x102c35d8023016e 0x5f42ab852d02a2 0x2c00d803b000a) (w 0x8c35d4027801e 0x5a4019822c8047 0x153c01187e10067 0x3c005803b02fa)) (q (w 0x73410840238036 0x2dc35d86c7031a 0xbc3ba830e806b 0x24c1df83f1086a) (w 0x53c196808501be 0x83c0188029034a 0x8b402581dd023a 0x29405b87e102d2))))) (q (q (q (q (w 0x3d408381bd0666 0x1f1c01a812b0252 0x5f40bf85e10a9e 0xec01080230742) (w 0x64007800b0036 0x26c039815c8043 0x1ecc219816d07e2 0x1b240c682410422)) (q (w 0x102c35d86c70d86 0x178400286690d7a 0xec01083a10c1a 0x3c05b800b0036) (w 0x8e00c859108ae 0x136c13583c1014d 0xb7410583ab03da 0x14b42a780430066))) (q (q (w 0x115c0c385cf02fa 0x6434181990b22 0x4040838129004e 0xec01080230256) (w 0x1c62014c00b0036 0xa438e871f0396 0x115c011812b01ea 0x6401383c50b22)) (q (w 0x173c1d0860d0bc2 0x6c01d8021030e 0x1e6436140238016 0x99c0a281ed005a) (w 0xdac11382a30716 0x1aec36386b90d92 0xec01083a10c1a 0x8c00780b70036)))) (q (q (q (w 0xd54066865e804f 0x844026849902ca 0xe843068263065a 0x38401381870b3e) (w 0x6c01d817d0a5a 0x1a1c005800f016e 0x11f2014c0230042 0x5c49b8181028a)) (q (w 0x4c10882a3003e 0x384343802908ae 0x14b42cf8023004e 0x5f40c3860d0a9e) (w 0x6405b80210742 0x3c005801b0076 0x153c019881c8027 0x15c1c5401782fa))) (q (q (w 0x5c00780130d76 0x2c00d803b0026 0x2c181800e8017 0x7740b1400b801a) (w 0x36c005400f8e16 0x5e069800a8027 0x2a00cc1f90015 0xe4005401b83ee)) (q (w 0x863f6800a803f 0x2a011c8df0015 0x217c005402780f6 0xb6035800a8053) (w 0x2a017c3810015 0xc040054033885e 0x5600a800a806b 0xf2005c0d50015)))))))) (q (q (q (q (q (w 0x8201cc41d023e 0x6c013403d8102 0x6bc2db4027807a 0x31c014403d9042) (w 0x182014c0bf024a 0x76018802b003a 0x5c0098239000d 0x2b43ca40078166)) (q (w 0x1c6404f86e08057 0x1a1c06e81d7007a 0x5f42a780bd0f3a 0xac005403d8666) (w 0x104018400b8e32 0x7c0068009006a 0x7402c80308013 0xe01380090006))) (q (q (w 0x2b408740098042 0xc9c017811b024a 0x4400c80b30072 0x96c05e879d01ba) (w 0x9c006817d0a9e 0x1c0dd8013123e 0x75200ec0030012 0x7e1d085e1069e)) (q (w 0x18dc2db80510051 0x4400e801f0dc2 0x5c48f833301ba 0x153c05e879d0376) (w 0x1c009802702fa 0x2412d800d0006 0x4409f803c8023 0xc0038013004e)))) (q (q (q (w 0x46004825b001a 0x5e0ff82e30049 0x4400b80230079 0x34013800704b6) (w 0x1e00480030026 0xccc0b581d70e05 0x434380530046 0x4c0048007002a)) (q (w 0x60068003018a 0x5ac32a80f30c69 0x5ac3814007816e 0x2dc0108053000e) (w 0x540098687018a 0x60008003000a 0xe37782850309 0x1cc439f82430dd9))) (q (q (w 0x40198036800f 0x2a000c019002a 0x3401e40098a52 0xca008c0270002) (w 0x75c09e40138036 0x40098687126a 0xb43cb80c50666 0x5601680130022)) (q (w 0x9c0c581d70011 0x400986870076 0x2600a802d0666 0xb4004804f0021) (w 0x6a414940098026 0x79419580f70242 0x26421981c103c6 0x2c10880030336))))) (q (q (w 0x1e742e78529001e 0x2f40c3818b0b0e 0x9c1e2804f0076 0xccc34380b7000a) (w 0x40048013005a 0x84400386428007 0xccc00180a90ab2 0xc0c0098687005a)) (w 0x340138009016e 0x230002 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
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
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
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
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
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
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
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
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h55 h59 h61 h76 h78 h79 h86 h95 h96 h97 h103 h112 h123 h125 h128
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := (R u79 Z724 79)
  have u80 := (R u96 (R u79 (R u76 Z809 76) 79) 96)
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u86 (R u82 Z902 82) 86)
  have u84 := (R u86 (R u82 Z906 82) 86)
  have u90 := (R u86 (R u82 Z910 82) 86)
  have u114 := (R u86 (R u82 Z912 82) 86)
  have u22 := (R u86 Z1076 86)
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2571229 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u63 Z1568 63),Z2690,Z3859⟩,⟨(R u65 Z434 65),(R u34 Z1917 34),(R Z2911 u128 128),Z4020⟩,⟨Z922,(R u98 Z2161 98),(R (R Z3227 u125 125) u128 128),Z4123⟩,⟨(R u96 Z1228 96),(R (R Z2378 u78 78) u112 112),Z3682,(R u96 Z1228 96)⟩⟩,⟨⟨(R u65 Z127 65),(R u98 Z1739 98),Z2738,Z3885⟩,⟨(R u79 (R u76 Z543 76) 79),(R Z1984 u55 55),(R Z2963 u125 125),Z4040⟩,⟨(R u18 Z983 18),(R Z2220 u123 123),Z3325,Z4143⟩,⟨(R u18 Z1293 18),Z2453,Z3737,(R u18 Z1293 18)⟩⟩,⟨⟨(R u65 Z232 65),(R u34 Z1800 34),Z2781,Z3915⟩,⟨(R (R u76 Z616 76) u80 80),Z2067,(R (R Z3015 u90 90) u114 114),Z4060⟩,⟨(R u86 (R u82 Z1115 82) 86),(R u76 Z2269 76),Z3496,Z4164⟩,⟨(R (R Z1392 u95 95) u123 123),(R u34 (R u18 Z2560 18) 34),Z3786,(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨(R Z349 u103 103),Z1866,(R Z2855 u103 103),(R Z3958 u78 78)⟩,⟨Z674,(R Z2112 u97 97),(R (R Z3120 u123 123) u128 128),(R (R Z4105 u103 103) u112 112)⟩,⟨(R Z1177 u95 95),(R Z2326 u125 125),Z3596,(R Z1177 u95 95)⟩,⟨(R Z1471 u61 61),(R Z2645 u123 123),Z3826,(R Z1471 u61 61)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R u96 (R (R Z1655 u80 80) u95 95) 96) u128 128),Z2700,Z3866⟩,⟨(R u65 Z447 65),(R u98 Z1937 98),Z2932,(R Z4025 u112 112)⟩,⟨Z935,Z2174,(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),Z4128⟩,⟨Z1242,(R u63 Z2385 63),Z3697,Z1242⟩⟩,⟨⟨(R u76 Z172 76),Z1752,(R Z2748 u125 125),Z3900⟩,⟨(R u76 Z548 76),Z2016,Z2968,Z4045⟩,⟨Z1038,Z2224,Z3335,Z4151⟩,⟨(R u18 Z1306 18),Z2460,Z3758,(R u18 Z1306 18)⟩⟩,⟨⟨(R u65 Z239 65),(R u34 Z1811 34),(R u86 Z2788 86),(R Z3943 u78 78)⟩,⟨Z626,Z2077,Z3085,Z4064⟩,⟨(R u86 Z1126 86),Z2294,Z3539,(R u86 Z1126 86)⟩,⟨Z1403,Z2598,Z3794,Z1403⟩⟩,⟨⟨Z373,Z1877,Z2878,Z3985⟩,⟨(R (R u79 Z772 79) u80 80),(R u34 Z2119 34),Z3194,(R Z4110 u103 103)⟩,⟨Z1182,Z2331,Z3632,Z1182⟩,⟨(R (R Z1497 u95 95) u125 125),Z2653,Z3830,(R (R Z1497 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u34 (R u1 Z1663 1) 34),(R (R Z2721 u55 55) u61 61),Z3875⟩,⟨(R (R (R Z510 u66 66) u78 78) u90 90),(R u98 Z1949 98),(R (R Z2938 u59 59) u61 61),Z4030⟩,⟨Z961,(R Z2195 u59 59),(R u63 Z3266 63),Z4132⟩,⟨Z1251,(R u63 Z2396 63),Z3716,Z1251⟩⟩,⟨⟨(R u1 Z205 1),Z1766,Z2753,(R Z3906 u103 103)⟩,⟨(R u79 Z555 79),Z2025,Z2978,Z4049⟩,⟨(R u86 Z1053 86),Z2240,Z3349,Z4156⟩,⟨(R Z1363 u59 59),Z2512,Z3762,(R Z1363 u59 59)⟩⟩,⟨⟨Z310,(R u98 Z1829 98),(R u86 Z2795 86),(R (R Z3949 u78 78) u103 103)⟩,⟨Z638,Z2088,(R Z3094 u59 59),(R Z4085 u112 112)⟩,⟨(R Z1151 u55 55),(R Z2302 u61 61),Z3547,(R Z1151 u55 55)⟩,⟨(R u96 (R u76 Z1439 76) 96),(R (R Z2619 u55 55) u59 59),Z3806,(R u96 (R u76 Z1439 76) 96)⟩⟩,⟨⟨(R Z403 u80 80),Z1898,(R Z2884 u55 55),(R Z3999 u112 112)⟩,⟨(R (R u79 Z776 79) u95 95),(R u34 Z2134 34),(R Z3199 u61 61),Z4114⟩,⟨(R (R Z1208 u22 22) u32 32),Z2341,Z3639,(R (R Z1208 u22 22) u32 32)⟩,⟨Z1507,Z2664,Z3837,Z1507⟩⟩⟩,⟨⟨⟨Z113,(R u34 Z1719 34),Z2727,Z3881⟩,⟨(R (R Z533 u12 12) u15 15),Z1965,Z2958,Z4034⟩,⟨(R u18 Z971 18),Z2200,(R u63 Z3272 63),(R Z4137 u112 112)⟩,⟨(R (R Z1282 u81 81) u90 90),(R u127 (R u79 Z2427 79) 127),Z3722,(R (R Z1282 u81 81) u90 90)⟩⟩,⟨⟨(R u1 Z212 1),Z1792,Z2767,Z3910⟩,⟨(R u76 Z599 76),(R (R Z2058 u103 103) u112 112),Z2994,Z4055⟩,⟨(R u86 (R u82 Z1103 82) 86),Z2257,Z3488,Z4160⟩,⟨Z1369,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3771,Z1369⟩⟩,⟨⟨(R u79 Z331 79),(R u98 Z1841 98),(R u127 Z2841 127),(R Z3953 u78 78)⟩,⟨(R u79 Z659 79),Z2096,Z3113,Z4097⟩,⟨Z1161,Z2313,Z3591,Z1161⟩,⟨Z1455,Z2632,Z3814,Z1455⟩⟩,⟨⟨(R u1 Z421 1),(R u34 Z1906 34),(R Z2906 u128 128),Z4011⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z2152 98),Z3222,Z4119⟩,⟨(R u96 Z1217 96),Z2345,Z3661,(R u96 Z1217 96)⟩,⟨(R u96 Z1530 96),Z2673,Z3848,(R u96 Z1530 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u63 Z1571 63),(R (R Z2696 u84 84) u114 114),Z3860⟩,⟨(R u65 Z437 65),(R u34 Z1922 34),Z2912,(R Z4022 u103 103)⟩,⟨Z924,(R u98 Z2163 98),(R u63 Z3235 63),(R Z4124 u112 112)⟩,⟨Z1235,(R (R Z2379 u78 78) u112 112),Z3683,Z1235⟩⟩,⟨⟨(R u65 Z128 65),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2739,Z3886⟩,⟨(R u79 (R u76 Z544 76) 79),Z2011,(R (R Z2964 u123 123) u125 125),(R Z4041 u112 112)⟩,⟨(R u18 Z985 18),(R Z2221 u123 123),Z3327,Z4145⟩,⟨(R u18 Z1297 18),Z2456,Z3738,(R u18 Z1297 18)⟩⟩,⟨⟨(R u65 Z233 65),(R u34 Z1801 34),Z2782,Z3916⟩,⟨(R (R u76 Z617 76) u80 80),Z2070,(R (R Z3016 u90 90) u114 114),Z4061⟩,⟨(R u86 (R u82 Z1119 82) 86),(R Z2270 u112 112),Z3500,Z4165⟩,⟨(R (R Z1393 u95 95) u123 123),(R u34 (R u18 Z2561 18) 34),Z3787,(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨Z361,Z1867,Z2859,(R Z3959 u78 78)⟩,⟨(R u79 Z761 79),(R Z2114 u97 97),(R (R Z3122 u123 123) u128 128),(R Z4106 u103 103)⟩,⟨(R Z1179 u95 95),(R Z2328 u125 125),Z3602,(R Z1179 u95 95)⟩,⟨(R Z1473 u61 61),(R Z2646 u123 123),Z3827,(R Z1473 u61 61)⟩⟩⟩,⟨⟨⟨Z88,(R (R u96 (R (R Z1656 u80 80) u95 95) 96) u128 128),Z2706,Z3868⟩,⟨(R u65 Z449 65),(R u98 Z1942 98),(R (R Z2933 u59 59) u61 61),Z4026⟩,⟨Z936,Z2179,(R u127 Z3260 127),Z4129⟩,⟨Z1245,(R u63 Z2388 63),Z3703,Z1245⟩⟩,⟨⟨(R u76 Z176 76),Z1763,(R Z2750 u125 125),Z3901⟩,⟨(R u79 Z550 79),Z2019,Z2969,Z4046⟩,⟨Z1039,Z2228,Z3337,Z4153⟩,⟨Z1343,Z2488,Z3759,Z1343⟩⟩,⟨⟨Z300,(R u98 Z1826 98),(R u86 Z2789 86),(R Z3944 u78 78)⟩,⟨Z627,Z2080,Z3086,(R Z4079 u103 103)⟩,⟨Z1129,(R Z2297 u61 61),Z3540,Z1129⟩,⟨(R u96 (R u76 Z1426 76) 96),Z2604,Z3799,(R u96 (R u76 Z1426 76) 96)⟩⟩,⟨⟨(R Z400 u80 80),Z1886,(R Z2880 u55 55),(R Z3993 u103 103)⟩,⟨(R (R (R u79 Z773 79) u80 80) u95 95),(R u34 Z2122 34),Z3195,(R Z4111 u103 103)⟩,⟨Z1188,Z2332,Z3633,Z1188⟩,⟨(R (R Z1499 u95 95) u125 125),Z2654,Z3831,(R (R Z1499 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u34 (R u1 Z1666 1) 34),(R (R Z2722 u55 55) u61 61),Z3876⟩,⟨Z512,(R u98 Z1950 98),Z2946,Z4031⟩,⟨(R (R Z964 u81 81) u84 84),(R Z2196 u59 59),(R u63 Z3267 63),(R Z4133 u112 112)⟩,⟨Z1254,(R u63 Z2399 63),Z3718,Z1254⟩⟩,⟨⟨(R u1 Z206 1),Z1768,Z2755,Z3907⟩,⟨(R u79 Z556 79),Z2028,Z2990,Z4051⟩,⟨(R u86 Z1058 86),(R Z2247 u12 12),Z3422,Z4157⟩,⟨(R Z1364 u59 59),Z2513,Z3763,(R Z1364 u59 59)⟩⟩,⟨⟨Z316,(R u98 Z1836 98),(R u86 Z2799 86),(R Z3950 u78 78)⟩,⟨(R u79 Z656 79),Z2089,(R Z3096 u59 59),Z4091⟩,⟨(R Z1153 u55 55),Z2306,Z3574,(R Z1153 u55 55)⟩,⟨Z1447,(R (R Z2620 u55 55) u59 59),Z3808,Z1447⟩⟩,⟨⟨(R Z405 u80 80),(R (R Z1900 u97 97) u103 103),Z2886,Z4005⟩,⟨Z792,(R u98 Z2145 98),(R Z3200 u61 61),(R Z4115 u112 112)⟩,⟨(R u96 (R u86 Z1210 86) 96),Z2342,Z3641,(R u96 (R u86 Z1210 86) 96)⟩,⟨Z1510,Z2665,Z3840,Z1510⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u34 (R Z1729 u2 2) 34),Z2729,Z3882⟩,⟨(R (R Z534 u12 12) u15 15),(R Z1979 u55 55),(R (R Z2959 u123 123) u125 125),Z4036⟩,⟨(R u18 Z972 18),(R Z2217 u123 123),Z3317,(R Z4138 u112 112)⟩,⟨(R (R Z1285 u81 81) u90 90),Z2446,Z3726,(R (R Z1285 u81 81) u90 90)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z1794 u97 97) u103 103),(R Z2776 u22 22),Z3912⟩,⟨(R u76 Z611 76),(R (R Z2059 u103 103) u112 112),Z2997,(R Z4056 u112 112)⟩,⟨(R u86 (R u82 Z1107 82) 86),(R u76 Z2258 76),Z3491,Z4161⟩,⟨Z1370,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3773,Z1370⟩⟩,⟨⟨(R u79 Z334 79),Z1852,(R u127 Z2843 127),(R Z3955 u78 78)⟩,⟨(R u79 Z660 79),Z2102,Z3117,Z4101⟩,⟨Z1165,Z2320,Z3593,Z1165⟩,⟨Z1464,(R Z2641 u123 123),Z3816,Z1464⟩⟩,⟨⟨(R u1 Z423 1),(R u34 Z1910 34),(R Z2907 u128 128),Z4015⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z2154 98),(R (R Z3224 u125 125) u128 128),Z4120⟩,⟨(R u96 (R u86 Z1222 86) 96),Z2361,Z3665,(R u96 (R u86 Z1222 86) 96)⟩,⟨(R u86 Z1535 86),Z2678,Z3849,(R u86 Z1535 86)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u96 Z1643 96),(R (R Z2697 u84 84) u114 114),Z3861⟩,⟨(R u65 Z443 65),(R u98 Z1932 98),Z2920,Z4023⟩,⟨Z926,Z2170,(R u63 Z3236 63),Z4125⟩,⟨Z1236,(R (R Z2381 u78 78) u112 112),Z3684,Z1236⟩⟩,⟨⟨(R u65 Z129 65),Z1746,Z2745,(R Z3896 u78 78)⟩,⟨(R u79 (R u76 Z545 76) 79),Z2013,Z2965,Z4042⟩,⟨Z1023,(R Z2222 u123 123),Z3328,Z4147⟩,⟨(R u18 Z1299 18),Z2458,Z3739,(R u18 Z1299 18)⟩⟩,⟨⟨(R u65 Z237 65),(R u34 Z1802 34),(R u86 Z2783 86),Z3917⟩,⟨Z618,Z2074,(R (R Z3017 u90 90) u114 114),Z4062⟩,⟨(R u86 (R u82 Z1120 82) 86),Z2276,Z3536,Z4166⟩,⟨Z1394,Z2594,Z3789,Z1394⟩⟩,⟨⟨Z362,Z1868,Z2871,(R Z3960 u78 78)⟩,⟨(R u79 Z765 79),(R Z2115 u97 97),Z3177,(R Z4108 u103 103)⟩,⟨(R Z1180 u95 95),Z2329,Z3613,(R Z1180 u95 95)⟩,⟨(R (R Z1495 u95 95) u125 125),Z2647,Z3828,(R (R Z1495 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128),Z2710,Z3873⟩,⟨(R u65 Z450 65),(R u98 Z1943 98),(R (R Z2934 u59 59) u61 61),Z4028⟩,⟨Z937,(R Z2191 u59 59),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),Z4130⟩,⟨Z1247,(R u63 Z2390 63),Z3704,Z1247⟩⟩,⟨⟨(R u76 Z185 76),Z1764,(R Z2751 u125 125),Z3902⟩,⟨(R u79 Z551 79),Z2020,Z2972,Z4047⟩,⟨Z1043,Z2229,Z3339,Z4154⟩,⟨Z1347,Z2499,Z3760,Z1347⟩⟩,⟨⟨Z303,(R u98 Z1827 98),Z2793,(R Z3945 u78 78)⟩,⟨Z628,Z2083,(R Z3092 u59 59),Z4081⟩,⟨Z1130,(R Z2299 u61 61),Z3542,Z1130⟩,⟨(R u96 Z1427 96),(R (R Z2615 u55 55) u59 59),Z3800,(R u96 Z1427 96)⟩⟩,⟨⟨(R Z401 u80 80),Z1887,(R Z2881 u55 55),Z3995⟩,⟨(R (R (R u79 Z774 79) u80 80) u95 95),(R u34 Z2125 34),Z3196,(R Z4112 u103 103)⟩,⟨Z1189,Z2333,Z3635,Z1189⟩,⟨Z1500,Z2655,Z3832,Z1500⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u34 (R u1 Z1668 1) 34),(R (R Z2724 u55 55) u61 61),Z3877⟩,⟨Z528,Z1959,Z2947,Z4032⟩,⟨(R (R Z966 u81 81) u84 84),Z2197,(R u63 Z3269 63),(R Z4135 u112 112)⟩,⟨Z1277,(R u127 Z2420 127),Z3719,Z1277⟩⟩,⟨⟨(R u1 Z207 1),Z1770,Z2756,Z3908⟩,⟨(R u79 Z557 79),Z2031,Z2991,(R Z4053 u103 103)⟩,⟨Z1064,Z2252,Z3427,Z4158⟩,⟨(R Z1366 u59 59),Z2525,Z3764,(R Z1366 u59 59)⟩⟩,⟨⟨Z319,(R u98 Z1837 98),(R u127 Z2834 127),(R Z3951 u78 78)⟩,⟨(R u79 Z657 79),Z2091,Z3111,Z4093⟩,⟨(R Z1154 u55 55),Z2307,Z3575,(R Z1154 u55 55)⟩,⟨Z1452,Z2623,Z3810,Z1452⟩⟩,⟨⟨Z406,(R (R Z1901 u97 97) u103 103),Z2892,Z4007⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z2148 98),(R Z3201 u61 61),Z4116⟩,⟨(R u86 Z1212 86),Z2343,Z3644,(R u86 Z1212 86)⟩,⟨(R (R Z1526 u22 22) u32 32),Z2670,Z3841,(R (R Z1526 u22 22) u32 32)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u98 Z1735 98),Z2732,Z3883⟩,⟨(R u79 (R u76 Z539 76) 79),(R Z1982 u55 55),(R (R Z2960 u123 123) u125 125),(R Z4038 u103 103)⟩,⟨(R u18 Z974 18),Z2218,Z3318,(R Z4139 u112 112)⟩,⟨(R (R Z1286 u81 81) u90 90),Z2450,Z3733,(R (R Z1286 u81 81) u90 90)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z1795 u97 97) u103 103),(R Z2778 u22 22),Z3913⟩,⟨(R (R u76 Z613 76) u80 80),Z2064,Z3003,Z4057⟩,⟨(R u86 (R u82 Z1109 82) 86),(R u76 Z2259 76),Z3493,Z4162⟩,⟨(R (R Z1389 u95 95) u123 123),(R u34 (R u18 Z2551 18) 34),Z3774,(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨(R u79 Z340 79),Z1854,(R u127 Z2847 127),(R Z3956 u78 78)⟩,⟨Z664,Z2103,(R (R Z3118 u123 123) u128 128),(R Z4103 u103 103)⟩,⟨Z1174,(R Z2323 u125 125),Z3594,Z1174⟩,⟨(R Z1469 u61 61),(R Z2642 u123 123),Z3817,(R Z1469 u61 61)⟩⟩,⟨⟨(R u1 Z424 1),(R u34 Z1911 34),(R Z2909 u128 128),Z4017⟩,⟨(R (R u18 (R Z900 u2 2) 18) u22 22),(R u98 Z2157 98),(R (R Z3225 u125 125) u128 128),Z4121⟩,⟨(R u96 (R u86 Z1223 86) 96),Z2363,Z3668,(R u96 (R u86 Z1223 86) 96)⟩,⟨(R u96 (R u86 Z1541 86) 96),Z2679,Z3854,(R u96 (R u86 Z1541 86) 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R u96 (R Z1654 u95 95) 96) u128 128),(R (R Z2699 u84 84) u114 114),Z3863⟩,⟨(R u65 Z446 65),(R u98 Z1936 98),Z2922,Z4024⟩,⟨Z934,Z2172,(R u63 Z3246 63),Z4127⟩,⟨Z1239,Z2382,Z3686,Z1239⟩⟩,⟨⟨(R u65 Z130 65),Z1751,(R Z2747 u125 125),Z3898⟩,⟨(R u76 Z547 76),Z2014,Z2966,Z4044⟩,⟨Z1037,Z2223,Z3333,Z4149⟩,⟨(R u18 Z1303 18),Z2459,Z3756,(R u18 Z1303 18)⟩⟩,⟨⟨(R u65 Z238 65),(R u34 Z1810 34),Z2787,(R Z3941 u78 78)⟩,⟨Z624,Z2076,Z3071,Z4063⟩,⟨(R u86 (R u82 Z1121 82) 86),Z2281,Z3538,Z4167⟩,⟨Z1398,Z2597,Z3791,Z1398⟩⟩,⟨⟨Z372,Z1875,Z2872,Z3981⟩,⟨(R (R (R u79 Z771 79) u80 80) u95 95),Z2117,Z3188,(R Z4109 u103 103)⟩,⟨(R Z1181 u95 95),Z2330,Z3620,(R Z1181 u95 95)⟩,⟨(R (R Z1496 u95 95) u125 125),Z2652,Z3829,(R (R Z1496 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R u96 (R Z1658 u80 80) 96) u128 128),Z2719,Z3874⟩,⟨(R u65 Z452 65),(R u98 Z1948 98),(R (R Z2935 u59 59) u61 61),Z4029⟩,⟨Z938,(R Z2193 u59 59),(R u63 Z3265 63),Z4131⟩,⟨Z1248,(R u63 Z2394 63),Z3706,Z1248⟩⟩,⟨⟨Z194,Z1765,(R Z2752 u125 125),Z3904⟩,⟨Z554,Z2021,Z2977,Z4048⟩,⟨(R u86 Z1051 86),Z2235,Z3341,Z4155⟩,⟨Z1358,Z2511,Z3761,Z1358⟩⟩,⟨⟨Z306,(R u98 Z1828 98),(R u86 Z2794 86),(R Z3947 u78 78)⟩,⟨Z637,Z2086,(R Z3093 u59 59),Z4083⟩,⟨Z1141,(R Z2300 u61 61),Z3543,Z1141⟩,⟨(R u76 Z1430 76),(R (R Z2616 u55 55) u59 59),Z3803,(R u76 Z1430 76)⟩⟩,⟨⟨Z402,Z1888,(R Z2883 u55 55),Z3997⟩,⟨(R (R (R u79 Z775 79) u80 80) u95 95),(R u34 Z2128 34),(R Z3198 u61 61),(R Z4113 u103 103)⟩,⟨Z1192,Z2339,Z3637,Z1192⟩,⟨Z1506,Z2656,Z3835,Z1506⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u34 (R u1 Z1669 1) 34),(R (R Z2726 u55 55) u61 61),Z3880⟩,⟨Z532,Z1962,Z2948,Z4033⟩,⟨(R (R Z967 u81 81) u84 84),Z2198,(R u63 Z3270 63),(R Z4136 u112 112)⟩,⟨Z1280,(R u127 (R u79 Z2424 79) 127),Z3721,Z1280⟩⟩,⟨⟨(R u1 Z211 1),Z1780,Z2761,(R Z3909 u112 112)⟩,⟨Z558,Z2053,Z2992,Z4054⟩,⟨Z1065,(R u76 Z2253 76),Z3428,Z4159⟩,⟨(R Z1367 u59 59),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3765,(R Z1367 u59 59)⟩⟩,⟨⟨(R u79 Z328 79),(R u98 Z1839 98),(R u127 Z2837 127),(R (R Z3952 u78 78) u112 112)⟩,⟨(R u79 Z658 79),Z2093,Z3112,Z4095⟩,⟨(R Z1155 u55 55),Z2309,Z3579,(R Z1155 u55 55)⟩,⟨Z1453,Z2624,Z3813,Z1453⟩⟩,⟨⟨(R u1 Z417 1),Z1905,Z2897,Z4009⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z2151 98),Z3220,Z4118⟩,⟨(R u96 Z1216 96),Z2344,Z3651,(R u96 Z1216 96)⟩,⟨(R u96 (R u86 Z1528 86) 96),Z2671,Z3847,(R u96 (R u86 Z1528 86) 96)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u98 Z1736 98),Z2733,Z3884⟩,⟨(R u76 Z542 76),(R Z1983 u55 55),(R (R Z2961 u123 123) u125 125),Z4039⟩,⟨(R u18 Z981 18),(R Z2219 u123 123),Z3323,(R Z4140 u112 112)⟩,⟨(R u18 Z1290 18),Z2452,Z3735,(R u18 Z1290 18)⟩⟩,⟨⟨(R u65 Z231 65),Z1799,(R Z2779 u22 22),Z3914⟩,⟨(R (R u76 Z614 76) u80 80),Z2065,(R (R Z3013 u90 90) u114 114),Z4059⟩,⟨(R u86 (R u82 Z1113 82) 86),(R u76 Z2265 76),Z3495,Z4163⟩,⟨(R (R Z1390 u95 95) u123 123),(R u34 (R u18 Z2557 18) 34),Z3784,(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨(R u79 Z343 79),Z1855,(R u127 Z2850 127),(R Z3957 u78 78)⟩,⟨(R Z669 u78 78),Z2106,(R (R Z3119 u123 123) u128 128),(R Z4104 u103 103)⟩,⟨(R Z1176 u95 95),(R Z2325 u125 125),Z3595,(R Z1176 u95 95)⟩,⟨(R Z1470 u61 61),(R Z2644 u123 123),Z3823,(R Z1470 u61 61)⟩⟩,⟨⟨(R u1 Z426 1),(R u34 Z1916 34),(R Z2910 u128 128),Z4018⟩,⟨Z917,(R u98 Z2160 98),(R (R Z3226 u125 125) u128 128),Z4122⟩,⟨(R u86 Z1224 86),(R (R Z2377 u78 78) u112 112),Z3680,(R u86 Z1224 86)⟩,⟨(R u63 Z1566 63),Z2681,Z3858,(R u63 Z1566 63)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
