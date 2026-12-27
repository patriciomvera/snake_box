import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2076594 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 16107044960) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 129204361715851) (lf 129206375243915) (lf 3375385)) (node (lf 9731956871) (lf 132504104607889) (lf 12617969311018801217558) (lf 3342697)) (node (lf 7969714099905612644488) (lf 106115288719541) (lf 16175145161) (lf 136349643374616)) (node (lf 319523) (lf 9298023808194401697948) (lf 112434528969722038816768052) (lf 128655075131446))) (node (node (node (lf 13355786375) (lf 133057014022256) (lf 13355786375) (lf 13355786375)) (lf 7315234829) (lf 15906513101) (lf 3244331)) (node (lf 114910844690577) (lf 133603213631667) (lf 50033349713947) (lf 3309941)) (node (lf 12550627475) (lf 7084382990303170461848) (lf 129758144512170) (lf 136349911810076)) (node (lf 1876137) (lf 106115490054304) (lf 991287) (lf 138550948364346))) (node (node (lf 900812294652502150) (lf 1360112928808026126) (lf 62128917192781) (lf 3375425)) (node (lf 12013756563) (lf 12148170901) (lf 121510263619740) (lf 10939924496)) (node (lf 8117414157133615939724) (lf 103366643761306) (lf 139104396091565) (lf 1876131)) (node (lf 12282355879) (lf 1745091) (lf 136905641107641) (lf 1597530))) (node (node (lf 15944059559947) (lf 62126769446929) (lf 6241820693) (lf 3359067)) (node (lf 10268893319) (lf 828762948696850582) (lf 958565) (lf 10200834072)) (node (lf 53330676293661) (lf 106115557187741) (lf 132506990739664) (lf 11677728814)) (node (lf 15637881001) (lf 7047159881) (lf 139104597409980) (lf 1876054)))) (node (node (node (node (lf 1597575) (lf 15705350250) (lf 1597575) (lf 1597575)) (lf 8633859947400709554314) (lf 1679437) (lf 3522845)) (node (lf 11745222791) (lf 8855301943827497320592) (lf 53332287348761) (lf 3506539)) (node (lf 1269787) (lf 106115288719513) (lf 136905372803273) (lf 100066027552796)) (node (lf 1368227) (lf 1581121) (lf 139104664576213) (lf 138550679928886))) (node (node (node (lf 11208417415) (lf 138554706460786) (lf 11208417415) (lf 11208417415)) (lf 15906218155) (lf 15906480269) (lf 3506479)) (node (lf 7674638256168252850312) (lf 8929061901273753084066) (lf 1558295504352788506) (lf 3449251)) (node (lf 51131384569869) (lf 1531963) (lf 68727060930667) (lf 12214255651)) (node (lf 1026919682631073954) (lf 581699) (lf 1684412238985347126) (lf 12885639232))) (node (node (lf 2885902347) (lf 96768768688294) (lf 132505178546321) (lf 3522881)) (node (lf 29139004497941) (lf 12685058197) (lf 1585320401323098192) (lf 105562780467216)) (node (lf 1319063) (lf 35738222026797) (lf 9298240007368016167084) (lf 16241680498)) (node (lf 1384489) (lf 1745101) (lf 136905573990584) (lf 15704342595))) (node (node (lf 95117487743115) (lf 106114751783081) (lf 16443416787) (lf 3490139)) (node (lf 12282159239) (lf 100617260679318) (lf 2007269) (lf 102264782405656)) (node (lf 53330676293649) (lf 103916399599773) (lf 1990771) (lf 133052584837166)) (node (lf 32438747504683) (lf 15638012103) (lf 3162371) (lf 16643981398)))) (node (node (node (node (lf 1335443) (lf 16242221170) (lf 1335443) (lf 1335443)) (lf 4094009387) (lf 7315529805) (lf 3260709)) (node (lf 44532435656719) (lf 63225878470707) (lf 66526963769369) (lf 3342701)) (node (lf 50031738707987) (lf 136901614297241) (lf 1630362445917470794) (lf 13087506460)) (node (lf 434217) (lf 1441187618913452064) (lf 139104933028021) (lf 12482953274))) (node (node (lf 40133852274697) (lf 12684992653) (lf 183623811121166) (lf 3211577)) (node (lf 5570256915) (lf 1482805) (lf 68725987057755) (lf 3391869)) (node (lf 121506840682651) (lf 1414163272302936090) (lf 110016824881924623227781164) (lf 12886237248)) (node (lf 10846928731713944436742) (lf 1630403) (lf 8121131065) (lf 128655746220096))) (node (node (lf 13624254603) (lf 1450033) (lf 50033618231379) (lf 3342661)) (node (lf 117108525703317) (lf 1499191) (lf 12986944727638820388896) (lf 9664413712)) (node (lf 1237135) (lf 68723570860061) (lf 1974385) (lf 16912769148)) (node (lf 7046897705) (lf 1630279) (lf 1711436585663037532) (lf 16241942642))) (node (node (lf 918828891648401546) (lf 132504104607919) (lf 16443482325) (lf 3408225)) (node (lf 48932092911641) (lf 35737953558553) (lf 127558517047462) (lf 10201251864)) (node (lf 10805780625) (lf 139101174472885) (lf 134706483716275) (lf 105565330604086)) (node (lf 102816082665643) (lf 14027399305) (lf 3326211) (lf 15704342618)))) (node (node (node (node (lf 2617368583) (lf 131957099724906) (lf 2617368583) (lf 2617368583)) (lf 3288702989) (lf 14832738507) (lf 3211559)) (node (lf 114908697059465) (lf 133602945179827) (lf 119311240331416) (lf 3457393)) (node (lf 10537361547) (lf 106115288604825) (lf 130307900334283) (lf 15369207836)) (node (lf 1417379) (lf 106115557171361) (lf 9298262528114529304756) (lf 128655343566906))) (node (node (lf 92919001391241) (lf 1433647) (lf 6510223433) (lf 3506491)) (node (lf 14161191059) (lf 4094107701) (lf 68725987057693) (lf 3539325)) (node (lf 121508719763613) (lf 102816351084699) (lf 139104127639757) (lf 1335382)) (node (lf 100616656707719) (lf 630857) (lf 66527500640313) (lf 138551351017536))) (node (node (lf 11476885643) (lf 62126769446959) (lf 133604958691475) (lf 3457359)) (node (lf 954862087519248530) (lf 101717107957927) (lf 8929278099347788546210) (lf 133050571571216)) (node (lf 35736342732825) (lf 68723839311901) (lf 1657386792259289136) (lf 11677491246)) (node (lf 15637749927) (lf 109964519030918) (lf 139104664527069) (lf 16913031292))) (node (node (lf 3154239499) (lf 132503030833297) (lf 5973401671) (lf 3514795)) (node (lf 119307817394327) (lf 35737953443865) (lf 66528037642313) (lf 15369175064)) (node (lf 106113677893785) (lf 139100905971869) (lf 134156727894194) (lf 12214550582)) (node (lf 129205167038635) (lf 1663051) (lf 3547567) (lf 16912449626))))) (node (node (node (node (node (lf 1138823) (lf 16241279072) (lf 1138823) (lf 1138823)) (lf 129205167022219) (lf 128656552321218) (lf 3244315)) (node (lf 96216999387271) (lf 7084346957107568115856) (lf 1777753) (lf 3359083)) (node (lf 7969822190145161576596) (lf 101717107974297) (lf 16175145129) (lf 138548666662936)) (node (lf 352291) (lf 9298023808194401632412) (lf 139104933028083) (lf 131953610063926))) (node (node (node (lf 10134610055) (lf 136355548954736) (lf 10134610055) (lf 10134610055)) (lf 11879686315) (lf 14027432077) (lf 3359023)) (node (lf 6493974569610265067656) (lf 133602945163411) (lf 1558296054712647754) (lf 3252619)) (node (lf 12550627467) (lf 9150449853405433594024) (lf 129758144315562) (lf 138548935098396)) (node (lf 1482925) (lf 106115489988768) (lf 942167) (lf 12885450816))) (node (node (lf 1138699) (lf 97318524510375) (lf 62128917192777) (lf 3408193)) (node (lf 14161240211) (lf 16443154611) (lf 53332555800609) (lf 95667175669776)) (node (lf 8117414155484147122316) (lf 102816283967642) (lf 132507057627309) (lf 15704809578)) (node (lf 11745419399) (lf 1679561) (lf 136904835801273) (lf 786499))) (node (node (lf 42333143965709) (lf 106114751783085) (lf 7852433429) (lf 3391835)) (node (lf 12282175639) (lf 101167352135846) (lf 1876195) (lf 10939990040)) (node (lf 35736342700049) (lf 139101174472891) (lf 132506990739632) (lf 15369355310)) (node (lf 15637749897) (lf 7047028745) (lf 139104597278908) (lf 15704342614)))) (node (node (node (node (lf 1204363) (lf 16107044965) (lf 1204363) (lf 1204363)) (lf 8633913990596238000266) (lf 6241755211) (lf 3178789)) (node (lf 783705509597364358) (lf 8855301943827497287824) (lf 48934106505241) (lf 3539307)) (node (lf 32437539397651) (lf 136902151184567) (lf 136905372803241) (lf 102265050841116)) (node (lf 1400995) (lf 35738221944865) (lf 139104664576181) (lf 105565599039546))) (node (node (node (lf 13355901063) (lf 138555109113976) (lf 13355901063) (lf 13355901063)) (lf 12685025453) (lf 5436432399) (lf 3522863)) (node (lf 7674638256168252833928) (lf 8929043885775664726162) (lf 1810525) (lf 3187075)) (node (lf 85837127663781805736280084) (lf 33539064422427) (lf 62129722712109) (lf 12215148598)) (node (lf 1368103) (lf 614467) (lf 2039929) (lf 12885688384))) (node (node (lf 9597722763) (lf 96768768688270) (lf 131955422757064) (lf 3547567)) (node (lf 86321931657363) (lf 16443220149) (lf 1585320401323098144) (lf 9664225296)) (node (lf 1319055) (lf 35738222026781) (lf 8855504637150434525356) (lf 16643981347)) (node (lf 3825541159) (lf 1876173) (lf 1121530463204868280) (lf 15705071722))) (node (node (lf 95118293049483) (lf 97318524493969) (lf 14832836821) (lf 3539291)) (node (lf 819738705199775878) (lf 1515577) (lf 15638225063) (lf 105563317338136)) (node (lf 10805813401) (lf 139100906021037) (lf 7852679267) (lf 136351119769646)) (node (lf 58827831894059) (lf 13490512009) (lf 3187075) (lf 16912449622)))) (node (node (node (node (lf 1597587) (lf 16643981413) (lf 1597587) (lf 1597587)) (lf 3020251149) (lf 5436448781) (lf 3309861)) (node (lf 82209907429036952849072140) (lf 92487031301390908245950482) (lf 136903762026649) (lf 3285391)) (node (lf 50031738707979) (lf 106115288703129) (lf 1630362445917470762) (lf 10469687324)) (node (lf 434221) (lf 1441187618913386528) (lf 136905641074869) (lf 12482986042))) (node (node (lf 84122371432583) (lf 15906349229) (lf 183623408467982) (lf 3359035)) (node (lf 10134659219) (lf 3825639475) (lf 53332555816989) (lf 3416479)) (node (lf 103914386186389) (lf 1414162721943142426) (lf 139104396091627) (lf 1335363)) (node (lf 100617059377319) (lf 1663171) (lf 8121032793) (lf 131954281152576))) (node (node (lf 10403045515) (lf 35737416622125) (lf 63228026216531) (lf 3293511)) (node (lf 117110136348821) (lf 3825655859) (lf 1859683) (lf 9664462864)) (node (lf 87971266216078) (lf 35738221977629) (lf 1657386792527921232) (lf 100067235512366)) (node (lf 11879653543) (lf 5839069255) (lf 1711436585663037500) (lf 16643981379))) (node (node (lf 1171471) (lf 132503030849681) (lf 14832803989) (lf 3440993)) (node (lf 84628054252200188107210772) (lf 66524816023607) (lf 15570878630) (lf 10201284632)) (node (lf 12953329817) (lf 106115557073053) (lf 134706483585203) (lf 12214362166)) (node (lf 96218878664843) (lf 15638143177) (lf 3350935) (lf 16107044954)))) (node (node (node (node (lf 4764852231) (lf 133056611369066) (lf 4764852231) (lf 4764852231)) (lf 7315267629) (lf 15906480331) (lf 3309863)) (node (lf 97316510998665) (lf 102816485367955) (lf 136354006204568) (lf 3482023)) (node (lf 12550643867) (lf 136902151184553) (lf 130307900334251) (lf 128653330300956)) (node (lf 1482915) (lf 106115557105825) (lf 9298276040562678857908) (lf 131953878499386))) (node (node (lf 110511187435657) (lf 1360113478899417126) (lf 7584096337) (lf 3522875)) (node (lf 10403111059) (lf 7852204085) (lf 139103053717661) (lf 3383707)) (node (lf 6936696433977169445004) (lf 846779546229620890) (lf 139104127639725) (lf 1335386)) (node (lf 12282306727) (lf 11953940565911115726914) (lf 13872496542763149099064) (lf 704579))) (node (node (lf 13624369291) (lf 62125695688721) (lf 116562394103954) (lf 3490127)) (node (lf 1237015) (lf 101717107957911) (lf 827491) (lf 136349106503696)) (node (lf 53328528777241) (lf 95509714830349899516968988) (lf 132507057856721) (lf 13087653934)) (node (lf 12416589993) (lf 1646665) (lf 139104664527037) (lf 737366))) (node (node (lf 3154239495) (lf 106114751733905) (lf 5839151175) (lf 3539297)) (node (lf 119307817394325) (lf 66524816023593) (lf 66528037642281) (lf 128653061865496)) (node (lf 106113677893777) (lf 139100905906333) (lf 134156727763122) (lf 12214599734)) (node (lf 129204227498123) (lf 6107537483) (lf 3293453) (lf 827488))))) (node (node (node (node (node (lf 1204359) (lf 16643981408) (lf 1204359) (lf 1204359)) (lf 6862972516324592599178) (lf 112163810721930) (lf 3375389)) (node (lf 11745239183) (lf 8855301943827497320616) (lf 48934106603545) (lf 3391851)) (node (lf 7969822190145161576584) (lf 136901614297269) (lf 16712016073) (lf 10940022812)) (node (lf 417827) (lf 9298010295745849426076) (lf 136905641320661) (lf 133053121708086))) (node (node (node (lf 11208351879) (lf 138554572243056) (lf 11208351879) (lf 11208351879)) (lf 12684992683) (lf 15906611405) (lf 3408175)) (node (lf 7674566190327676371080) (lf 133603213598867) (lf 1558296054712647706) (lf 3342711)) (node (lf 837755303000948874) (lf 9150418326558640242840) (lf 129207784521898) (lf 11677319203)) (node (lf 1876141) (lf 106115221553312) (lf 942135) (lf 13087801408))) (node (node (lf 1812062219) (lf 97318524477583) (lf 62128917192721) (lf 3473729)) (node (lf 14161436819) (lf 12685090997) (lf 53332555735073) (lf 100065222246416)) (node (lf 8117414157133615890572) (lf 1548349) (lf 139104127393965) (lf 16107462768)) (node (lf 12282290311) (lf 1745097) (lf 136905574121688) (lf 1597536))) (node (node (lf 9887797121271134789642) (lf 97318524526737) (lf 14564368595) (lf 3440987)) (node (lf 100615582834823) (lf 101167352135830) (lf 1908965) (lf 95667712540696)) (node (lf 53328528744465) (lf 103916399665309) (lf 132506990543024) (lf 128654538260526)) (node (lf 8560118009301034123400) (lf 14027399367) (lf 139104060407996) (lf 16107044950)))) (node (node (node (node (lf 1335435) (lf 16108003440) (lf 1335435) (lf 1335435)) (lf 8633913991695749628042) (lf 7315497035) (lf 3195173)) (node (lf 1187857) (lf 8855301943827363070096) (lf 66526426882073) (lf 3244397)) (node (lf 32437539397643) (lf 101717107875993) (lf 9150666052578913616040) (lf 105563585773596)) (node (lf 1466531) (lf 35737953509409) (lf 134706483601589) (lf 12482797626))) (node (node (lf 13356032135) (lf 11879686285) (lf 183623811153990) (lf 3162419)) (node (lf 3422724115) (lf 8929061900174174208146) (lf 53332555817045) (lf 3219847)) (node (lf 85837127663781805736280076) (lf 1414163272303001642) (lf 110016382146554406048989228) (lf 12483584058)) (node (lf 30239724216359) (lf 680003) (lf 8121131113) (lf 12885729344))) (node (node (lf 10403029131) (lf 96768768655502) (lf 114912656949392) (lf 3178821)) (node (lf 99516339626131) (lf 16443154581) (lf 1585320401323032608) (lf 13087408144)) (node (lf 1269911) (lf 68723839311931) (lf 9298226494919463764140) (lf 16644333688)) (node (lf 3825606697) (lf 1876181) (lf 136904768684216) (lf 16107044931))) (node (node (lf 95118293082253) (lf 132503030849705) (lf 16443449557) (lf 3318163)) (node (lf 1253401) (lf 35737953558581) (lf 15571108038) (lf 10201096216)) (node (lf 10805813393) (lf 139100906021021) (lf 64329148424243) (lf 138550143057966)) (node (lf 90068884478223274941366282) (lf 14564335817) (lf 3227907) (lf 786522)))) (node (node (node (node (lf 873787397950750854) (lf 16644874360) (lf 873787397950750854) (lf 873787397950750854)) (lf 7315234859) (lf 7315628109) (lf 3326245)) (node (lf 82209907429036952849072136) (lf 102816619602099) (lf 136903761928345) (lf 3375473)) (node (lf 10404224881745549475850) (lf 136902151184565) (lf 1630362445917274154) (lf 10469720092)) (node (lf 10773348927599370633250) (lf 1441187618644951072) (lf 9298276040563618513076) (lf 12483035194))) (node (node (lf 92918464454791) (lf 15906218125) (lf 1712209) (lf 3391803)) (node (lf 10403094675) (lf 3557187605) (lf 51133398294557) (lf 3473789)) (node (lf 121506572230805) (lf 103916399648939) (lf 132507057873101) (lf 1597603)) (node (lf 96218610196615) (lf 1728707) (lf 8121032761) (lf 133053792796736))) (node (node (lf 11476787339) (lf 35737416622121) (lf 50033618214931) (lf 3359055)) (node (lf 954848893111279762) (lf 3825655847) (lf 13060808269526108487714) (lf 15369109520)) (node (lf 1318945) (lf 68723839311925) (lf 1657386792527921200) (lf 102266258800686)) (node (lf 12416524455) (lf 5839052807) (lf 1711436585662906428) (lf 16644595832))) (node (node (lf 1140973575) (lf 106114751766673) (lf 16443416725) (lf 3473761)) (node (lf 84628054252200188107210760) (lf 35737953542169) (lf 15168225446) (lf 10201333784)) (node (lf 12953329809) (lf 139101174472877) (lf 133605898215603) (lf 13087719478)) (node (lf 129204361732267) (lf 14564270217) (lf 3482023) (lf 16241279066)))) (node (node (node (node (lf 9597689991) (lf 136355146301546) (lf 9597689991) (lf 9597689991)) (lf 4094009357) (lf 13758980237) (lf 3326247)) (node (lf 114910844559501) (lf 133603213615283) (lf 136354006106264) (lf 3506545)) (node (lf 102814874558611) (lf 136902151184537) (lf 130307900137643) (lf 131951865233436)) (node (lf 1417385) (lf 869298094524989600) (lf 991347) (lf 133053390143546))) (node (node (lf 110512261177481) (lf 1360113478899417102) (lf 6510223377) (lf 3277117)) (node (lf 12013723795) (lf 12416622771) (lf 139103053652125) (lf 83572547584016)) (node (lf 8117288054694580748428) (lf 103366643826858) (lf 130307900154029) (lf 786467)) (node (lf 11342766215) (lf 1646787) (lf 136905641238745) (lf 1597526))) (node (node (lf 13624500363) (lf 62126769446957) (lf 7852466261) (lf 3539279)) (node (lf 10268893331) (lf 101717107859607) (lf 860261) (lf 138548129792016)) (node (lf 35736342732817) (lf 106115557187765) (lf 132507057856689) (lf 11677646894)) (node (lf 11879653513) (lf 5973352521) (lf 139104664395965) (lf 786518))) (node (node (lf 9731956875) (lf 132504104607913) (lf 5839151127) (lf 3309923)) (node (lf 119309428072601) (lf 66524816023577) (lf 13282196222757233557544) (lf 131951596797976)) (node (lf 106113677861009) (lf 7084401006900703232156) (lf 133605831098546) (lf 12214640694)) (node (lf 102816082649227) (lf 7181393995) (lf 3490065) (lf 1876064))))) (node (node (node (node (node (lf 1335431) (lf 16912449632) (lf 1335431) (lf 1335431)) (lf 8633913991695816810658) (lf 128656485138570) (lf 3490077)) (node (lf 11745222795) (lf 8855234388183685070992) (lf 66526963769431) (lf 3457387)) (node (lf 7969822190145161560200) (lf 106115288719529) (lf 16712016041) (lf 95667980976156)) (node (lf 811043) (lf 9298023808193998979228) (lf 136905641320629) (lf 136351656640566))) (node (node (node (lf 13355835527) (lf 136355683172466) (lf 13355835527) (lf 13355835527)) (lf 11611234445) (lf 14832738445) (lf 3457327)) (node (lf 7674638256168252850316) (lf 6863008549520194945170) (lf 1558296054712582170) (lf 3424633)) (node (lf 1286173) (lf 9150449853405299277976) (lf 1941613) (lf 11678277678)) (node (lf 1876149) (lf 1597507) (lf 712759) (lf 12885606464))) (node (node (lf 2885804043) (lf 96218744414351) (lf 132505178579089) (lf 3506497)) (node (lf 7748434236364146507923) (lf 16443187381) (lf 53332287299617) (lf 102264245534736)) (node (lf 1319067) (lf 35738222026805) (lf 9298240007368016167116) (lf 16241279011)) (node (lf 6715398561535624495238) (lf 1876169) (lf 136905574121656) (lf 1876163))) (node (node (lf 86321394720907) (lf 132503030849709) (lf 14832804051) (lf 3473755)) (node (lf 12282159251) (lf 101167352037526) (lf 1941733) (lf 100065759117336)) (node (lf 53330676293657) (lf 139100906021045) (lf 132506722107568) (lf 131953073193006)) (node (lf 1400875) (lf 14564270279) (lf 1139544861982818492) (lf 16241279062)))) (node (node (node (node (lf 1597579) (lf 16241279077) (lf 1597579) (lf 1597579)) (lf 1417261) (lf 6241787981) (lf 3227941)) (node (lf 26940249612303) (lf 1466419) (lf 66526963769429) (lf 3309933)) (node (lf 50031738724379) (lf 136901614297257) (lf 1925227) (lf 10469531676)) (node (lf 1859747) (lf 1441187618913452080) (lf 139104933028053) (lf 13087752250))) (node (node (lf 7305658333200028598407) (lf 15906250925) (lf 183623811153934) (lf 3309875)) (node (lf 3422773267) (lf 8929061901273685835922) (lf 53332555817037) (lf 3375485)) (node (lf 88521223397525) (lf 1414163272303001626) (lf 110016824868412175078228012) (lf 12885426211)) (node (lf 30239724199943) (lf 811075) (lf 8121131097) (lf 15369502784))) (node (node (lf 11476770955) (lf 96218677297294) (lf 1728595) (lf 3293509)) (node (lf 99516339658901) (lf 9002857885867424759956) (lf 1585320401054597152) (lf 9664380944)) (node (lf 1269903) (lf 33539064504349) (lf 9298240007367613317292) (lf 16912449571)) (node (lf 3825541129) (lf 1026937276964864194) (lf 2072701) (lf 16107724912))) (node (node (lf 112710479126669) (lf 106114751783057) (lf 14564368533) (lf 3375457)) (node (lf 48932092846101) (lf 35737953558569) (lf 15571108006) (lf 13087473688)) (node (lf 12953329821) (lf 106115557138589) (lf 7718199347) (lf 102266795671606)) (node (lf 90068884532266470469812234) (lf 15638077641) (lf 3293443) (lf 1876058)))) (node (node (node (node (lf 1105927) (lf 16913309820) (lf 1105927) (lf 1105927)) (lf 4094042157) (lf 14027432139) (lf 3162407)) (node (lf 82209907429036952849055752) (lf 100617462112403) (lf 136354006204616) (lf 3408241)) (node (lf 10537361555) (lf 136901614280857) (lf 1630361895557480490) (lf 10469769244)) (node (lf 1384611) (lf 106115557171377) (lf 9150688575524852891828) (lf 15369453626))) (node (node (lf 92919001325703) (lf 8707709976289488486540) (lf 6510223437) (lf 3473723)) (node (lf 12013707411) (lf 7852171315) (lf 68725718605853) (lf 3506557)) (node (lf 121506572230797) (lf 103916399648923) (lf 132507057873069) (lf 704547)) (node (lf 11745435815) (lf 1859779) (lf 8120901689) (lf 136352327729216))) (node (node (lf 13624270987) (lf 35737416622097) (lf 63228026183699) (lf 3408207)) (node (lf 954862087250813074) (lf 3691405351) (lf 16309379299) (lf 131951059927056)) (node (lf 18143888220177) (lf 35738221912093) (lf 1657386792527724592) (lf 105564793733166)) (node (lf 11342766217) (lf 12027664485213765386246) (lf 1711436585126035516) (lf 16912449603))) (node (node (lf 3154255887) (lf 132504104607917) (lf 5973401683) (lf 3490145)) (node (lf 119307280507029) (lf 66524816023605) (lf 1908841) (lf 10201374744)) (node (lf 88521223381137) (lf 139101174472861) (lf 134156727894226) (lf 12214517814)) (node (lf 102815948431499) (lf 15638012041) (lf 3514795) (lf 16643981402)))) (node (node (node (node (lf 11208302727) (lf 138554169589866) (lf 11208302727) (lf 11208302727)) (lf 7315365933) (lf 14832771277) (lf 3162411)) (node (lf 114910844559497) (lf 102816619585683) (lf 51133398278171) (lf 3539313)) (node (lf 102814874558603) (lf 136901614182553) (lf 129758144512202) (lf 133051376877596)) (node (lf 1482921) (lf 106115490054320) (lf 991319) (lf 136351925076026))) (node (node (lf 900812294115631238) (lf 1360113478899384334) (lf 7583965201) (lf 3350935)) (node (lf 14161207443) (lf 12685058227) (lf 138553297895628) (lf 85771570872336)) (node (lf 8117414157133615939732) (lf 103366643826842) (lf 139104396091597) (lf 1335392)) (node (lf 100617059360903) (lf 1679555) (lf 136905641238713) (lf 737347))) (node (node (lf 7453250302387237781643) (lf 62126769446953) (lf 5973385237) (lf 3424599)) (node (lf 100615582834835) (lf 100617327796375) (lf 893029) (lf 85772107743256)) (node (lf 53328528777233) (lf 106115557187757) (lf 132506789224625) (lf 11677679662)) (node (lf 15637815465) (lf 5436416009) (lf 139104597410012) (lf 827478))) (node (node (lf 96216999387275) (lf 132503030800529) (lf 5839052823) (lf 3342691)) (node (lf 6789122479188201341064) (lf 94300641405253634983526424) (lf 16712081641) (lf 133051108442136)) (node (lf 864779649611399312) (lf 9298023808194401697964) (lf 2007157) (lf 15369420854)) (node (lf 129205167055019) (lf 6107521035) (lf 3522833) (lf 15704342624))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20b6369825b0ec1 0x1d5a297c4df0a5d 0x1b22417c25b04c2 0x20be41786c304b2) (w 0x2014418c43b0859 0xfb41e748339046 0x20de35d8640906b 0x208c40084910df9)) (q (w 0x19262fc86489073 0x42419f483b872a 0x1a9e35486a6907b 0x188a41fc4d709d9) (w 0x1aec31948418d76 0xb92421c66f0c67 0x188a422c2e903aa 0xbac1724623906e))) (q (q (w 0x212620b8834908f 0x17f2425c6bb0d29 0x7fc12745fd8cf2 0x213e0f38340909b) (w 0xe52428c8410d29 0xd2c38e485384b2 0xecc1db851e90ab 0x1dac2cf875c90af)) (q (w 0x167c2d3878690b3 0x1fa42d0877690b7 0x6ec3c1485d90b6 0x21860f5823c90bf) (w 0xe5426785b90ab1 0x16e6320866f0d2a 0x218e0c682a50029 0xa4c30586ab0c59)))) (q (q (q (w 0xd341c7462d832a 0x219e163859a90cb 0x148a434c01f0081 0x14dc435c24b00ae) (w 0xa9a436c1f504ce 0x8a42f0486f857a 0x14cc2b04871844a 0x21d60e084ee90e7)) (q (w 0x6a243bc5830af5 0x1acc33848798626 0x1ce400a487b8d62 0x19e433b487d8f7a) (w 0x1334440c64710ff 0x1962442c3931107 0x9f41d246598d36 0x196e33c865a910f))) (q (q (w 0x1acc32148898c52 0x22361c9888b8d62 0x19bc447c6bb0cc1 0x19a42fb86389123) (w 0x1f0439d80148bef 0x224e44786ae8e77 0x5244ac6710999 0x52398c7a50e62)) (q (w 0x5239fc73f0f8a 0xe12396c78f0e5a 0x225e1d083a50456 0x18541dd85f30ca1) (w 0x179411783a29133 0xc6443c489b86ea 0x22760e0824890f3 0x189a44fc8810725))))) (q (q (q (q (w 0x191411f86278bea 0x1d063a080149143 0xa3c19748a3879e 0x139c27485de914b) (w 0x197e354865e914f 0x1aa63f5859f1055 0x22a62ac85f90d3d 0x1e9c455c5a70ee1)) (q (w 0x1dd43958014915b 0x22be2fc862a8e57 0xdd4458c2630745 0x1ddc17987e89167) (w 0x169c3c442f38f4e 0x22de0e082e8916b 0x6a2358c6b30d61 0x1ab430648b983b2))) (q (q (w 0x201245dc1950c62 0x21e245ec7dd0b3e 0xd7c1b188170ea2 0x230613181a8917f) (w 0x1ce63f087390351 0xcf2461c64d0775 0x1782462c18b031a 0x21e4463c4e709d2)) (q (w 0x1d440d44879918a 0xc6443c8751902e 0x167c3cf48798626 0x17cc30a48c58f22) (w 0x160c2e445f3832a 0x23262ac87b28c2b 0xcf2460c2691181 0x232e1af839f0446)))) (q (q (q (w 0x173427485871171 0x15e245cc1890b92 0x233e27188cd89d2 0x234619f80590679) (w 0x8fc469c8410cdd 0x7fc29148d5899a 0x1e9c2d187b491af 0x236e2d3877a91b3)) (q (w 0x21ec26848dd8fba 0x23862c1857891bf 0xe4a471c4d70a41 0x1aec32a48a19142) (w 0x198a473c66f11cb 0x135c2be46638d66 0x23ae2c185c491d3 0x1592476c4ff0fc9))) (q (q (w 0x9dc1d148ef8a7e 0x6240c682e291e3 0x230415f82e291e7 0x1f82460c8f30382) (w 0x13ca479c8150b3e 0x70412748f58382 0xd341a5872291ef 0x1c7c1a5879c91f3)) (q (w 0xec41db84f491f7 0x22ee45d82fe91fb 0x23fe393875b0029 0x15da480c2c101b1) (w 0x92a481c4e309d2 0x9a4126490583fa 0xa5419e49078366 0x13a42e3490986ba)))))) (q (q (q (q (q (w 0xa7c172490b89ca 0x159a487c0df121b 0x1a62488c3ed07e6 0x12dc3f649138bea) (w 0x1a0a48ac717100e 0x7ac19846838d76 0x68c192491786a2 0x95c1ca4919833a)) (q (w 0x13c02a80a29237 0x158c210854c923b 0x247e0d081e10ace 0xe42490c1db0505) (w 0x1a0c35749239116 0x249e1628384924b 0xcfa494c4e70a99 0x17a2495c2bd058a))) (q (q (w 0x11bc06c492d8d56 0xfd61fa803e925f 0x188e11e86230725 0x17a62f585e90001) (w 0x174a2f5c6b10d2d 0x88c10546978afe 0x18d435986249263 0x24ce1c2839e8c6b)) (q (w 0x24d63cf81eb0ed5 0x18ea427c345109d 0x18cc35745f98bf2 0x16402d85248c77) (w 0x15941f7844c926f 0x15c29249398ac6 0x14cc290493b80aa 0x19564258654927b)))) (q (q (q (w 0x17d634c85f50c89 0x1a1a34cc5330bbd 0x24fe31b884b8d36 0x2506112822b0495) (w 0x93a4a1c1d30495 0xa44197494580b2 0x25260f58514928f 0x24fe28a893f0661)) (q (w 0x1582342c6b30d09 0x214411e46b38a02 0x252e293856090a3 0x178a4a6c4710bc9) (w 0xfa40f2494f8b1e 0x95c36b43eb87d6 0x8e412c89518ece 0x2546417895092a7))) (q (q (w 0x155a4aac5290bad 0xd4438649578a52 0x256e0d1828c92b3 0xba24aec22b06f9) (w 0x674193495f851e 0x258e23383ce92c3 0x17142e682c70b31 0xa2c0ce828892cb)) (q (w 0xa2e0ef85cc8513 0x18aa4b3c201049d 0x1b8c00a462b9152 0xb141d146e38dde) (w 0x24b432648a9874a 0x166a326c3bb0002 0x522eec5dd0596 0x76c1924197832e))))) (q (q (q (q (w 0x2592192c3a30742 0xba2496c5c509d2 0x13dc2e349698542 0x25b6150834292d7) (w 0x6524b7c35f0681 0x11b42ef48999132 0x1f6c087871292e3 0x68401e83ce92e7)) (q (w 0x25d61f383d8807b 0x133a4bbc89f0995 0x19e434e4979888a 0x7e40ea81a892f7) (w 0xd0c17282e9058a 0x15da4bec2a1067e 0x7842e4497f88e2 0xa842be49818b8a))) (q (q (w 0x261614b82e49307 0x261e1f783e509e5 0x6a24c4c2330bbd 0x26042ef82c50466) (w 0xd641c8498b8b92 0x1536212854c931b 0x14424c7c27d0ac5 0x13fc2b349918a52)) (q (w 0x26560bc83a09327 0x114622a84510c99 0x159c2b0822f0a99 0x1a1c34d866688ab) (w 0x15361fe85170946 0x6dc00a81f30351 0x150c1e746878386 0x129a34dc9110ac6)))) (q (q (q (w 0x250c12749978962 0x129444884ca9287 0x19de4bd86769333 0x155a4bdc2a10af1) (w 0x10ec266499b8876 0x159c2ed854e933b 0xa9c0ce81d30682 0x166a4cfc2c3038e)) (q (w 0x6a42e689a18a76 0xb0c4cf81bb05b2 0x116c27785770afa 0x25d41e283e907ca) (w 0x267e26b852107b2 0x6a44d1c5370a19 0x268a4d2c58d0b0a 0xa6416c81a90b92))) (q (q (w 0x26942bb857908ca 0x116a4d1c1d9079e 0x26840d449a78eb6 0x269c2bb857d0586) (w 0x71c4d183c50a0a 0x1c9c27684f503b2 0x267c26b875b0ec6 0x1494290840100b6)) (q (w 0x135c3ad87630e4e 0x1634153499f8016 0x267c2bb857d0406 0x2686005872709ae) (w 0x268e03e817102a5 0x133c4d3c8e70859 0x26ae21d85529353 0x6ec4d6c50309dd))))))) (q (q (q (q (q (q (w 0x16240d4854f135f 0x267c2bb81fb0b1a 0xf243b1872709ae 0x26c613d83a4933f) (w 0x26ce03e817502a5 0x26824dac3770741 0x8a4102499f933e 0x135c2be852510c6)) (q (w 0x2686393875b133e 0x5415185a10ea5 0x15f42c2876b0e4e 0x26843ad85190aee) (w 0xc341734519933e 0x26520dcc1b90ed7 0x19441dd499f86c2 0x26861bb89948ca3))) (q (q (w 0x6a42a781bd1359 0x26b601684ee837b 0x6f40ce89a509da 0x135c2bb858d0b12) (w 0x1d8c39385190792 0x14662b882e2837b 0xe442c6c88b0bad 0x1d544d2c34d02ce)) (q (w 0x26e621a84cc936f 0x218a4ddc87b0ba1 0x2c10249bd8406 0x19244c649bf854e) (w 0xcba4e0c4cb0cf6 0x19dc26449c386a2 0x9f41cf49c58aa6 0x13dc24185cc938f)))) (q (q (q (w 0x94405386c29393 0x23e039808f02aa 0x26fa361c30f0b99 0x13bc01681bb137a) (w 0x6a42cd850709da 0x15dc2be85250586 0x106c29c853d09ae 0x1d8c39381bd079e)) (q (w 0x224426641bd8eb6 0x26fe18886e4937b 0xb8a4e5c1db05cd 0x2fc17249cd860e) (w 0x13d401582e8939f 0x274e0ea85cc93a3 0x6a24eac50709de 0x11a42c383cf0a7a))) (q (q (w 0x275e26b89d50b92 0x14f400582050a49 0x14f61e7845b0836 0x14f405f80c312f9) (w 0x1b9229ec4d708b6 0xc441508757136e 0x275c2bc82eb0616 0x1d4c29e846508d2)) (q (w 0x1c9c258875d0b4e 0x6f4293875b0ec6 0x6ec277453d89ae 0x15e24dbc50712fb) (w 0x178a4ebc5870532 0xf3c23284671316 0x1d4a4c5c5390b06 0x1d824dfc489137e))))) (q (q (q (q (w 0x1d7c4c5876d0a7a 0x6f43ad87630e4e 0x19bc21d84c8837b 0x174229ec6610d76) (w 0xf6235dc5530bd6 0x262e27684ef005a 0x17120dec1bd10b1 0x160c2ef49d989fe)) (q (w 0x79c1fc852293b7 0x161c14c857a93bb 0xeee32783ba93bf 0x15dc2be82c30b35) (w 0x278622385648c9f 0x1982334c6790cd1 0x1742024661906e 0x1db241bc5210a3e))) (q (q (w 0x278e25584b10bbe 0x279608d8361067d 0x8124f3c4ab0991 0x10124f4c335044a) (w 0x133a4f5c05d0eb6 0xf244f549ed886a 0x6f426b851f11c6 0xcb431d85d493d7)) (q (w 0xe7c3aa8757069a 0x16fc0d4822303f2 0x79c3b187270a0e 0x262c161828f0afe) (w 0x17943b6864f0962 0x15f402e89e90aee 0x10643b0872711c6 0x1d6c4f583cf0ebe)))) (q (q (q (w 0x6f426b851f0ec6 0x1c9e27f85608c77 0xb8a4f5c2f10729 0x17224f7c2e50052) (w 0x75c43449f18616 0x240605b890090d3 0x71a156c18d0559 0xed422d41c78312)) (q (w 0x165e274859688b7 0x13622ccc4e90b31 0xec41ec44d9831e 0xaae0c682aa87b3) (w 0x81a102c18b0409 0x62c10542078316 0x8260c582088417 0xaba202c3b30809))) (q (q (w 0x13a42ca42af831a 0xaa60c682a88b2b 0x219a153c18d054d 0x13a42cd486789d2) (w 0x8360c5820c8b37 0x100a2a5c4e70a95 0xecc20344038766 0x21261d98848880f)) (q (w 0x153a286c4e50a19 0x139c2a3454f89ce 0x152627385488a8f 0x2542437c18d10dd) (w 0x62c49849518712 0x25d61d889749263 0x27a22eec4710bb9 0x60c0f649e9831a)))))) (q (q (q (q (q (w 0xf5e1d483d683db 0x13f20c1c18303dd 0x13842c041ef89ba 0xa4e0c2829289fb) (w 0x14b2298c4df0a61 0x6040d844df89be 0x61e0c384d48303 0x6e20d8c08712cd)) (q (w 0x22fc43c41b981ca 0x6160c2862c89ab 0x1a1a296c3971181 0xeb422845818316) (w 0x17be2f7800088a3 0x22f8c5f10001 0x182c0ca40018bda 0x182e30681948bdb))) (q (q (w 0x652306c60f0329 0x184c0ca460f8c22 0x16a635285a8832b 0x17fa303c6790c0d) (w 0x192c30445ff8c96 0x184635586168c13 0x182a309c6ab0c3d 0x1a8c000460b8d5a)) (q (w 0x1836351860c8003 0x17ea307c6930c1d 0x19b432945fb8cda 0x17be33685ee8c2f) (w 0x18721ddc66d0775 0x18fc2f8461d8c7e 0x6260c480148be3 0x520cdc19b0029)))) (q (q (q (w 0x62c00a418f831e 0x6360c680148317 0x520ccc1990029 0x1d2400a461f8e66) (w 0x18fe3a280148c5b 0x52325c7050029 0x1d0c00a46538e9a 0x5636080148cdb)) (q (w 0x6a2003c0070351 0x440d4400d801a 0x6a639a81a88023 0x61e26d83af030d) (w 0x136226dc7c70e81 0x13a42ee44d989c6 0x63e1db818e8bbb 0x6a230fc3a70c3d))) (q (q (w 0x1f4431641a98f8e 0x18fe3e7863e8c5b 0x194a325c7110c95 0x1f2c33646538faa) (w 0x5636680148cdb 0x195a33cc0c508b5 0x43c4e146878cc6 0x1a8e16d886e8d27)) (q (w 0x1a9600680070319 0x2262355c34b0721 0x16410446ad87ba 0xcfc11282088d83) (w 0x2c06187058686 0x1cd60d582e68e67 0x25fa3a0c11b027d 0x11a42be474388ce))))) (q (q (q (q (w 0x8bc49444698af2 0x152a3a2c5610ace 0xcfa3a4c5e30466 0x224c253474d8236) (w 0xd4425b810f0bae 0x1f2e2c289d88f8f 0xe4a43cc3730745 0x2fc22d458d8b1a)) (q (w 0x22fe0e282e69133 0x23060c385f10cfd 0x6124b3c1090281 0x1c47f497f839a) (w 0x15ea4e1c00d0022 0x1409249f3889e 0x27d607382e4824b 0x13ac17149f78546))) (q (q (w 0xc2c4fb49f98b8e 0x115627f845493f7 0x1f1e29483fd0f8d 0x1632423c28f108d) (w 0x15842b3852704a2 0x1ac42ea458d89fe 0x27fe34384a293fb 0x1a72500c6490721)) (q (w 0x15b42524a038cd2 0x10b22b6c5d50d26 0x4fa32ac5530caa 0x22342ea4a0581a2) (w 0x940c4488d86b2 0x137c1dd868e940f 0xe84115828689bf 0xd7c1d14a09874a)))) (q (q (q (w 0x14a42a94a0b84ee 0x1d263a485de941b 0x14dc2b14a0f8b1e 0x12dc087856c9423) (w 0xe542fa85588adb 0x285616585e49427 0x270a50bc4190a3d 0x5844bb47638ec6)) (q (w 0x1d8c1b887571387 0x1c1c28182510456 0x12f41a285610aca 0x14fc2ef85e1083e) (w 0x20c400d83d69433 0xf3a1ebc43b085e 0x179450dc4bb097a 0x147c1fc84a2943b))) (q (q (w 0x18ee31d84d7089e 0x1daa50fc1e711c5 0x11ac4b8476b8376 0x288613c876292e3) (w 0x1742511c1670721 0xb0c19f45d18a52 0xfa41f28560944b 0x15941f78562944f)) (q (w 0x28ae12883949453 0x2302516c4d70c9d 0x1444022801b0162 0x10b421784a70946) (w 0x19bc472888f0d06 0x147a00dc3fd0992 0x162c2bc48c189ae 0x6ec1734a2f8532)))))))) (q (q (q (q (q (q (q (w 0x103c205842c9463 0x103e14083a48817 0x132a340c5f30d01 0x28d62ea8a3390f6) (w 0x28de1c888810995 0xd3451cca010cf5 0x8a41e1854e9477 0x135c4608525037a)) (q (w 0x28fe2bf8578947b 0xfa627a83e909dd 0x270a520c3630681 0x106441b49c38696) (w 0x21ca521c4d71182 0xd02522c3ed07e6 0x29261018a47823e 0x153a399c0c50e65))) (q (q (w 0x292e292851f03f2 0x29361af81f90681 0x293e1e185010e89 0x28fa528c2a105c5) (w 0x2cc06c4a3f89a6 0xe4206cc105020e 0x168c3b44a5385d6 0xbac2bf85c694ab)) (q (w 0x192435883910baa 0x10d4266867b0ce2 0xe7a2c6c4ff0b1a 0x21ec2eb4a578616) (w 0x21ee25c8351099a 0x13bc276802d038d 0xb9c15e82ac94b3 0x3a40e28a5b85d2)))) (q (q (q (w 0x297e24185c894bb 0x1132530c2eb0729 0x158c2b081db1442 0x298e17585c69443) (w 0x262a532c509079d 0x2982533c4ed07ce 0x124c1e74a618c92 0xc741d24a69892a)) (q (w 0x2764238896494d7 0x107c41a4a6d89fe 0xc742e6483588d6 0x1d8c13b875694df) (w 0x28a412881db072a 0xd341c84a7185d6 0x29d61a6839294e7 0x29de2c883050b8d))) (q (q (w 0x29e629d836b0bc9 0x29ee2c883670bc5 0xcf41a080c10555 0x29fe27b84ec94fb) (w 0x1722540c29f05d1 0xa5419f4a83860a 0xb2c2cc4a8586ca 0x295652a875c950f)) (q (w 0x2a2629d837b0bc9 0x412545c5070d85 0x17dc2524a8d8072 0xde41bd8762951f) (w 0x2a4e2a285e49523 0x25da54ac4eb05cd 0x2a442f14a97869a 0x1c1e25584b30e0e))))) (q (q (q (q (w 0x25d22e1c5c31529 0x4240a94a918056 0x18ec29e8766952b 0x12c429ec1bd09fe) (w 0x2a663af83f30906 0x2a6e3ad84d714cd 0x2a6642c8a551532 0x10bc2ac808f0999)) (q (w 0x105c32c89130ce2 0x20dc3338663083a 0x6f431d843b07f2 0x13fc2828767147a) (w 0x1db4258875b09ae 0x161c541408f89ee 0x295404788588c77 0x20de49185d4811f))) (q (q (w 0x248e15081f90679 0x20dc1a2834d0eaa 0x1d5c3b186e502ce 0xbac185830f0622) (w 0x2a0e4ea8a58947b 0x15fc2c38a3d09ae 0x12c404785c50b9a 0x1db454c8a5510b2)) (q (w 0x14f2047c7610ebe 0x120c1f981bd13c6 0x276a29ec5831536 0x1d6c28281bd1486) (w 0x160c3b0853d0b8a 0x216452a808f0ebe 0x10ec29489c4811f 0x6f427f8766837b)))) (q (q (q (w 0x120c3b2885909ee 0x14a400d453d8962 0x163200dc4b10876 0x27cc25149c5869a) (w 0x19bc3aa888f0542 0x59c2c684cb069a 0xc2c18887570dca 0x12c442c8a550b8e)) (q (w 0x12641f68a4e947b 0x17042b882e501c6 0x1d4c1fe8a3d0b0a 0x6c3b38a670b4e) (w 0x1c942b487650906 0x216452a853d0eb2 0x1d84047876d0eba 0x2204267401b8eb6))) (q (q (w 0x1c9623d84a28a7b 0x19bc472888f1062 0x1c1c3adc43b0992 0x1c1e27f85070ece) (w 0x15043248a711441 0x132c3b3867b1432 0xc3c53b87630eb6 0x1b94185875702ce)) (q (w 0x120c38385c70622 0x29542c1876507fa 0x1d742d3875310b2 0x28663b0808f0036) (w 0x12ac4f182330bc5 0x29dc18787631432 0x169c3a987070b8e 0x120c00d85830eba)))))) (q (q (q (q (q (w 0xff43b0885914aa 0x133200dc08f0eca 0x11e432a49e38cee 0x1d9c21d85290eb6) (w 0x12c41fe84f709fe 0x129c150883c8cab 0xd141a6888f0eaa 0x59c26588370cde)) (q (w 0xc2c37287570912 0x17342bf82eb0622 0x12c442c8a550b8a 0x11dc4ff88308eab) (w 0x1d4c32a87548eb7 0x21643b6875d0b4e 0x280232ac76507fa 0x26fc3834755868a))) (q (q (w 0x17142e4875d0b4e 0xff400d86550b06 0x1d943b0885914aa 0x39445f401b811e) (w 0x1956150833e811f 0x283200dc01b0ebd 0xa742bd47078876 0x10d44a5475f8b0e)) (q (w 0x1d9e03680a28ecb 0x15e23b6c5410bc1 0xe7a41ec5770cf2 0xd442b6485986be) (w 0x22fe29a83ce8adb 0x8124a5c53f14d1 0x14ec2f049bf8452 0x14dc13c856493ff)))) (q (q (q (w 0x17341888a829403 0x283e50783ce941b 0x130250cc6770aad 0xacc0c24a21878a) (w 0x28f618583a08567 0x13f61dd86a109f9 0x129a350c4f709e5 0x119424c4a4f8cd2)) (q (w 0x29144b883ce94ab 0x20ec33d4a458a66 0x29c60ed85669077 0xe8a54cc2bf054d) (w 0x140c4c74a9b82de 0x2a761528342931f 0x135c54fc4ff1419 0x154c33b84ce9543))) (q (q (w 0x2a9624384ce9547 0x2a9e283831f0b99 0x171a554c1d3038d 0x152a555c507061e) (w 0x19dc2ac4aad8792 0x2ac62228979155f 0xcc2559c863067d 0xa3c17145f78bee)) (q (w 0x177c41a85c4956b 0x2ae62c585e2956f 0x178255dc31b0b99 0x11b42cc4abd845e) (w 0x25e2560c5c7157f 0x133a50cc4451432 0x135c2bc4aaf955e 0x2b1621d85589587))))) (q (q (q (q (w 0x2b12563c41d00e1 0x43c2524ac989ee 0x2b3627b85589597 0x2672567c1c30499) (w 0x12c454b4ad18972 0xbf441d84ce952f 0x2b5608b872a95a7 0x25da56bc4b91381)) (q (w 0x29d256cc3590972 0x149256dc4b11106 0xff42534add89ae 0x2b8621e84cc95bf) (w 0x2b8e130883b12f1 0xd0a56ac11915a9 0x17d44ab4ae58406 0x124417e8a3695cf))) (q (q (w 0xe4415d85d495d3 0x12cc4e142bb86aa 0xd1c17a839086ab 0x23be22388ee9387) (w 0x2bae12982550329 0x1caa576c2bf0685 0x2bbe3bf8011001a 0x2aa2578c2fb0be5)) (q (w 0x2bba554c025048a 0x134c53f4aef800e 0x11b4232857694ff 0x20e041824c95e7) (w 0xd0257ac2730495 0x95c56d4af783fe 0x135c5794af982d2 0x13ac2af824c95f7)))) (q (q (q (w 0x2bf6133824a8abf 0x178a57fc46508b5 0x24c41274b01857e 0x9cc1264931849a) (w 0x2c1625584ca9607 0x145a583c4651131 0x22442514b0987fa 0x1012586c4cb1617)) (q (w 0x2c3e29285210836 0x132c473c8e7085d 0x126c1e2849c9623 0x12763bf8aee8937) (w 0x9ec577c3190749 0x2c5618983a09627 0xcfa43cc27510f1 0xdbc1d04b17854a))) (q (q (w 0xdcc1b7849c9633 0x50405a81449637 0x2c7625c8708816b 0x2bec53383f3079d) (w 0x161c2bc4b1f89ae 0x5d41d24b21853a 0x2c960db82489647 0x2c9e1a080c10679)) (q (w 0x4f409f823100e1 0x245e08789169653 0x2cae18983190939 0x2552596c1ab047d) (w 0x8fa46fc44511be 0x7ac428462b8c56 0x105c226485192ae 0x8ac15f8386965f))))))) (q (q (q (q (q (q (w 0x2cce05e818c9663 0x15f42bb82c3054d 0x93c02c8930966b 0x9845738a74966f) (w 0x2ce60e082e695cf 0x2cee0c58189049d 0x71a59ec2290ac5 0x71e27684f503b2)) (q (w 0x145a59fc1670de5 0x18d41964b4189a6 0x14944df851e9687 0x2d161f984f2937f) (w 0x13425a0c6831681 0x1302268c9570cee 0x242c40a4b47884a 0x2d2e457823a9693))) (q (q (w 0x8fa4f5c25913d5 0xe641904b4d80ee 0xe662e48981058a 0x2d3e012802709e9) (w 0x21f25a8c911079d 0x3aa5a9c0e901ce 0x2ad25aac0030016 0x2ad611d832d0356)) (q (w 0x2cca5abc8af0bf2 0x2d6617382e301d2 0x22fa5adc4ff09dd 0x8dc00648bf9222) (w 0x2d7e284856096bb 0x2bcc5b0c5831079 0x14ec1b585e096c7 0x21bc15e84e50d4a)))) (q (q (q (w 0x2d8c2e489810b8a 0x15e42bb83b5018a 0x106c2924b638b06 0x10fc2ac441b8a42) (w 0x2a8e21d8aa296cb 0x133a5b3c43f0da5 0x1dea473c43b11ce 0x2bcc41e4b699546)) (q (w 0x2db60ed85c696d7 0x1f6a5b7c5370a41 0x10125b8c7790b4e 0x8cc292834100b6) (w 0x1a940fc841b0a42 0x17244378981057a 0x13941da8579018a 0x16e2bb8b6b0b8a))) (q (q (w 0x1ed25b5c43b085d 0x18b25b9c6d904de 0x2dd6408800d000e 0x2dde1348263000d) (w 0x2de6134826316e9 0x2dee13482630d49 0x1e5c00680070e59 0x129c343842e96fb)) (q (w 0x62c0c482488d0f 0x2dfe0d4800d000e 0x92c1248053140d 0x2df60088b7c940f) (w 0x2e0627483cd1079 0x7dc5c1c1230681 0x2e1e5938a06970b 0xd025bfc01116fd))))) (q (q (q (q (w 0x2e260f88b87970e 0x2e2e2f084710b2d 0x1c00680110e61 0x3941744b8d8f5e) (w 0x11a44334b8f837e 0x22439848678af2 0x2e4e21089289723 0x66a5cac5630ace)) (q (w 0x2e425cbc0870112 0x2240c54b91810e 0x99c124824d03e6 0x48409187309733) (w 0xd0c112833e9737 0x2e7e1f483d8973b 0x13ba5d0c4d709e9 0xb1419e4ba389ae))) (q (q (w 0x76c0ea8248974b 0x14ec5c58a78974f 0x119c22d4a7986d6 0x2ea62f1857b1717) (w 0x24c24a6c94d0b2d 0x14825d5c24f03ea 0x2ebe0fa8bad8a76 0x2ec60f889410681)) (q (w 0x16525d2c2bd1749 0x12cc3914595929a 0x48439f494d8962 0x15625d9c7950246) (w 0x10ec2674bb593c6 0x2ee61e4844c976f 0x158a5ddc8e5085d 0xff42164bbd8a66)))) (q (q (q (w 0x2f061fe842e977f 0x22404280870029 0x2f1621e84ce9787 0x253438a84b90ff1) (w 0x2f262c185e0978f 0x3fa5e5c0770d89 0x38401b8105125e 0x24be1ae83a0806f)) (q (w 0x6a25e6c4250a95 0x3740a94bcf84d2 0x7fc5874bd18242 0x2f562bf89f297a7) (w 0xe9248acbc71229 0x30c2bd4bc78636 0x2f342f14bd7962e 0x59450c4bcd8bc2))) (q (q (w 0x2d3c5674bd98922 0x2f760da808297b7 0x10841f7855b0895 0x2f7e20f84c08ab7) (w 0x21c45f0c4711436 0x2f8e11282290bca 0x2ee25f2c1f516dd 0x2f8c1244bb9878a)) (q (w 0x8a4117824897c7 0x93402a820a97cf 0x7540ce8ba717d3 0xec0804beb83b6) (w 0x2fbe1b1839e97db 0x28562998a150d31 0x2f862f08be10bc9 0x2a3a5f8c4ff0ac5)))))) (q (q (q (q (q (w 0xd9c2f04a8f821e 0x142c5384bf38b22 0x2fde18d85c697eb 0x178a5fcc449079d) (w 0x6441494bfb86f2 0x17bc30d862f0302 0xcb41988019015e 0x2104319823b047a)) (q (w 0x6460f5838f0c82 0x18cc11e80450661 0x64432082939082 0xa4a0c8c1eb071e) (w 0x7ac289429383d6 0x18be28384ee8c37 0xb925fec1e105cd 0x2ff42774bff90ce))) (q (q (w 0x300625585e497fb 0xe061c081a30705 0x179a1c1c30b10b1 0xb8a601ca1b06f6) (w 0xc2c2e64c058616 0x121c24686f4980f 0x1c042448804891b 0x1244378448d891a)) (q (w 0xc1c1d24c098fba 0x15cc06282ac9817 0x30243f445738586 0xff440f448d891a) (w 0x303616182e29813 0x303e3ff84890df5 0x304637f84891005 0x304e1318375073d)))) (q (q (q (w 0xab260ac0550491 0x305e17382e3017a 0x21aa60cc2251139 0x3054126486b8402) (w 0x306e2148070982b 0x2e542e3846d117d 0x76412648bf8b9a 0x142c5ca4c1d83be)) (q (w 0x2436073890c983f 0x1232482c0871209 0x2dfa610c4830b9a 0x1712611c4e3036e) (w 0x13a41e684e50932 0x7f45994c25878e 0xe82599c33f0682 0x1272613c31d06c2))) (q (q (w 0x2b12614c27d04ee 0x164c1e74c2b8d2a 0x9d413d849c985b 0x30c60678106985f) (w 0x22161a581611109 0x30c653483171861 0x30ce06e80e10e55 0xf0c61ac3c90931)) (q (w 0x13661db84d8986f 0x2caa028c051158d 0x5e46134ac78612 0x309e0718c329657) (w 0x29e2352c0110d49 0x240c3274a798346 0x240e0028a5c8c9f 0x2b6227ec4e109f9))))) (q (q (q (q (w 0x6946014a5d82c2 0xde0cf803695b3 0x30c2601c19d183d 0x69434d4c1f834e) (w 0x148402e84048d37 0x6a43524c318a3e 0x2f5e1528bd68d4b 0x2ba201bc005006d)) (q (w 0x1e5c5be4ae982ce 0x11a42cd857896fb 0x135c4d683d88b37 0xc09249ad907e) (w 0x246648c839e824b 0x1b72619c87f0995 0x10f435f4c39887a 0x3054114820a9877))) (q (q (w 0xc041cf4c3d8492 0x1cc2620cb7f187f 0x2612621c00f0026 0x105c202498581ce) (w 0x311e61a844c988b 0x30c2624c2bf05c9 0x1faa625c3cb09ce 0x21ee38987dd10f6)) (q (w 0x313618383010ec5 0x313e27284e70ac5 0xba2628c6b112a9 0x2e44629c0e70546) (w 0x2e340f9819898ab 0x310e62182990546 0x315e00681a90311 0x1c3262cc9710931)))) (q (q (q (w 0x1645034c5b82b6 0x13bc1f4850c940f 0x26164c2801098bb 0x20f262fc4b30da1) (w 0x1741024c618e86 0x812631c5210a3e 0x238c460805d0446 0x26d60b789b498cb)) (q (w 0x305a0f7c68103dd 0x5bc58c468183a6 0x2d640df81889633 0x39c0748b3a98cf) (w 0x31ae16585c698d3 0x31b62e382c305c9 0xa64637c1c105c5 0x148420d854e98e3))) (q (q (w 0x31d60088b3a98e7 0x9a40d48b77001a 0x443294b7784c6 0x205463bc007001a) (w 0x2e7e5cf84f498f3 0x21f250cc5291431 0x168c3ee4c7b8012 0x2e7a63fc80318fb)) (q (w 0xfdc0204c8189b2 0xd7c1ae8b7e87ef 0x3216009872c9907 0xcfa1c1c2770705) (w 0x1b0419f4c878176 0xd740d189090d83 0x322e28d85629913 0x2f7e2b2858917bd))))))))) (q (q (q (q (q (q (q (q (w 0x1792433c2a110cd 0x6ec5284c8d8a82 0x15042ca876c991f 0x324e4ba84f29923) (w 0x1c0068011031d 0xa543524c9589c6 0x32660088188992f 0x129a64dc26310b1)) (q (w 0x9a41cf4c9d87f2 0x1e02650c31b193f 0x328e293852911ae 0xedc1d983bf1495) (w 0x25542f58956994b 0xd041b48c968bd7 0x9ec64b4ca78686 0xa8419e4ca984ea))) (q (q (w 0xcee08e833a9957 0xa84528802905c9 0x133433b89568053 0x32be2ca85e0995b) (w 0xd7c0fc8cab14f1 0x32bc55685969963 0x11ac2e44597979a 0x21fc5db4aad8b1e)) (q (w 0xfbc1f685cc9967 0xa8414a859887df 0x32de05d82e4996b 0x165e2cb822f195d) (w 0x32e6639822f0a41 0x325a65dc1df18b9 0x32f617282e70376 0x175265fc1bb173d)))) (q (q (q (w 0x301a5eac4a517aa 0x2afc2e64ac19582 0xc6c2838cc18b8e 0x2e945d38c949987) (w 0x2fdc18a8c94974f 0xc3c64a4bf78b8e 0xd9c19f4cc5860a 0x332632d8432998f)) (q (w 0x332e07380e90dc5 0x1be400680110dc5 0x178a666c6f9000e 0x1c33649899312) (w 0x19b64048011001a 0x333e18681b305cd 0x62a593c1f1164d 0x166a668c011000e))) (q (q (w 0xc2c1838cd3992a 0x159c29f844c99ab 0x176c2b14cd78ac6 0x15742e34cd98b8e) (w 0x1dc1fe8b108abb 0x15762ae85e09623 0xe7a06ac0fb01a9 0xb8c61440fb8aba)) (q (w 0x30a627f8a588abb 0x6a40c485a50ab9 0x340038b7504ee 0x160c2c886a50022) (w 0x9dc4e380fb09d2 0x16945ba40fb873e 0x4464a86a511c2 0xdc41ba85ab1692))))) (q (q (q (q (w 0xb8c24e455d81f6 0x4400381890aba 0x16ac5a4800d0d4a 0x3ec1b883750352) (w 0x171c2ed898e8abb 0x3ee2ae80fb0a16 0x24fa2aec5830b8d 0x12cc588493f83d6)) (q (w 0x1c2c3ca87930d8e 0xff43f6498f8f32 0xc2c2d2849c938f 0x3400880070c5a) (w 0x325427386a511c2 0x3ec18d83150a82 0x336e1b1833c9623 0x325418582391851))) (q (q (w 0x337607d83150636 0x1d8c1388c4f16fd 0x3ec18d831519ba 0x33762d287768ec7) (w 0x9dc2b14cdf8fce 0xdd407d85e10b7e 0x1cfa3b1cb110ec6 0x2c460068011000e)) (q (w 0x33860af815b0d79 0x338e41385a50f0d 0x338c2ce85a10f09 0x200c2ce880499c7) (w 0x2f065e08780900b 0x2c42672c00d0029 0x234c11e4b118ffa 0x339e1b883a091a7)))) (q (q (q (w 0x10ba674c01116e9 0x263a444c23d1112 0x1c2c363815f087a 0x33ae0ba83a2931f) (w 0x8ea5d6c1f91759 0x9641c94ced83ce 0xcbc02481ec99df 0x8ec00d4049865a)) (q (w 0x6ac0f382510486 0x33c62838aba83db 0x22f42d185871005 0x5241d04cf38fba) (w 0x4ec03784be99eb 0x169c3f34cf7827e 0x15fc52f4cf98b4a 0xfc404c803e94bf))) (q (q (w 0x13a427285c48133 0x1540258b5c99f7 0x254c41787b28097 0x254e00582a6905f) (w 0x2d7619e82d90491 0xedc1da83c10c9d 0x33f6150857a8c9f 0x2416482890d18cd)) (q (w 0x2bd2486cc1516b1 0x9d41d14cff810a 0x25860d189609a03 0x2f9a2fbc5f7094d) (w 0xbdc0c84d038382 0xbde2ce85a1068e 0x341611a822f014d 0x8ec0ce81ab18b9)))))) (q (q (q (q (q (w 0x238c02e81e7040a 0x17611c84d71182 0x10d404880a70d9d 0x12ac0a0409182aa) (w 0x1fa42468ad29a0f 0x932569c6f10fba 0x3840a941b5836a 0x342e4728b6a9a13)) (q (w 0x2552023c0470305 0x19041a68a75098a 0x131634a89570d5e 0x3436132826b0e71) (w 0x8fa687c43b12ad 0x1f6a023c23b008e 0x344e2ea8d118962 0x7ba5a1cb430475))) (q (q (w 0x70465d4d1583a2 0xf944c54cbb90ea 0x640c04d1789da 0xcfa0c0c23b047a) (w 0xf84267429b8536 0x343a2a9c4430aa6 0x14ba687c6451226 0xd1c5784215842a)) (q (w 0x9641c988530692 0x13d40158b9e95e3 0x343e68783929a33 0xf3a048c0730121) (w 0x18440c04d1b87d2 0x8540c046118bda 0x19441dd861d0d1e 0x13ec27c848f082a)))) (q (q (q (w 0x15642ab84cf099a 0x1914323891310fe 0x105626b8cf8842b 0x1fa42ce84d70fcd) (w 0x15642d984ce89f3 0x1914323891310fe 0x16ce2938a1e89f7 0xf6230ec2010495)) (q (w 0x1a3e1f484f5169e 0x30ca50fc4b10999 0x175441b86b70b6e 0x16c42d78a36906f) (w 0x10542bc45af906e 0x13fc2e345b18fc6 0x18be0db862e906f 0x347639c8a3789ae))) (q (q (w 0x347e5f882291729 0x1ce2690c7e511da 0x13ba691c26d04ce 0x34964768d210486) (w 0x1f92024c6210091 0x18862c6864318a2 0x2d92628c58d0fc9 0x26746284d2784c2)) (q (w 0xe44323887f10ba 0x37408b815298a3 0x15f4234845a9a53 0x79c57a87e49a57) (w 0x92a696c5171322 0x21944aa82511a42 0x1a2c34186490d5e 0x1f8c1fe885d1a5a))))) (q (q (q (q (w 0x34a469584d309ae 0x1bc43678713010a 0x5540b3816902c2 0x12c41a685cf18a2) (w 0x122690c7db0fba 0x17e4358860d12aa 0x19ec338825d05a6 0x1f9421d899d15b6)) (q (w 0xd3439b87df0b1a 0x12617682ef0962 0xcb43f281e719fd 0x1a2c34185f9098a) (w 0x1f8c1fe8d2d05a6 0x34a469584d309ae 0xe343678713010a 0x1240aa816902c2))) (q (q (w 0x348417982f10de2 0x8e43bb87db0fba 0x33e43c887a7069a 0x297c2ea42f38eee) (w 0x1ac43318bd4871b 0x297e1b98738898b 0xe941b983190e71 0xc4c4ca4bd58746)) (q (w 0x5e45ea8d2186de 0x34b65f48b2497ab 0x13f2697ca6b10b9 0x175420883dd08c6) (w 0x132c2eb84cd0256 0x11142f544638972 0x9c413787e50d9e 0x2f1c52f4d3184a2)))) (q (q (q (w 0x2172699c3a31152 0x25044934d35862a 0x249e1d18bd5074a 0x348413482630e71) (w 0xdbc52f4d3797aa 0x1c4c69b86f094bf 0x12e469885b09a73 0x1c4c1a887770fba)) (q (w 0xe8416587911a42 0x98c39c81730626 0x29522d8c2f304d2 0x17242e3857b07e6) (w 0x295642e8587062a 0xbcc13482630e72 0xc542e445b18b62 0x111450f4d318b0e))) (q (q (w 0x34ee18a8b18943f 0x16c63bb85b119f1 0x2956454817314a9 0x25cc262843d1129) (w 0x1c4c1a884b90fb6 0x34f63ee86cf112b 0x217269fc17502de 0xe8c1d28a5f0636)) (q (w 0x25040428d3c9a83 0x29542e78d41070a 0x16c43c88d3f0746 0x29563bb8cf905e6) (w 0x214367815f0fb9 0x5545ea89270e26 0x2f560aa8d40924f 0x250469ec0850d9d))))))) (q (q (q (q (q (q (w 0x2f54389838502ae 0xe8c2e789270de2 0x29540aa85b11152 0x15c4276415785e6) (w 0x29a43e583ce85e7 0x264c22384490b63 0x1ddc0248c50924f 0x21743ed84b1069a)) (q (w 0x1e443ee87a70472 0x6f420a87e28093 0x2bfc27b88ed166a 0x21742e485c70906) (w 0xa9c43784b10586 0x1b3c0428d290fb6 0x59c0b487130de2 0x1e9c0ab877702c2))) (q (q (w 0x33e43ee804902aa 0xaf439c40498eee 0xe8c1d0826904c6 0x9a45e3885c837b) (w 0x55c0b781bd14be 0x98c6974a558092 0x5cc0de82bf070a 0x2f5602481570b9e)) (q (w 0x1abc09580c908c5 0x18e4319860710fe 0x1f6c4b986930193 0x1eec3ee84b90b42) (w 0xd440ab828f0eee 0x1bc42b487910e26 0x1f8a231ca5517aa 0x118c67c4a5591c6)))) (q (q (q (w 0x57c69c44638eee 0x1f7404286cf02ca 0xa9c05e80c102a6 0x118c0aa81bd057e) (w 0x1ce2024c1570092 0x2ef20abc37906f6 0x220c1ca41bd8a06 0x17945148a1a88c7)) (q (w 0x16843f448838a82 0x77c0ed855d0b43 0x30025eac7eb02ae 0x21fc2ab84cd0a4e) (w 0x300632286471226 0x31462f1858310b9 0x1faa2d0c5830b41 0x2172628c04918a2))) (q (q (w 0x123c3284d2f9792 0x3fc00f83f4891f 0x34e616282c90206 0x1ef43f0892710b9) (w 0x350627f855c9a7f 0x178a6a1c58313e5 0x30f22d0cbd50b42 0x2ae439c4bd59846)) (q (w 0x12cc5654ab982ae 0x351e2c887389a8b 0x14fc2858a690b99 0x150439c4d49863e) (w 0x35361bc82a69a97 0xc7c6a7c5070ab9 0x160c2f181571aa3 0x1243f58cdf10ba))))) (q (q (q (q (w 0x179c0bb8c1a99bf 0x68c161813f0286 0xaa400580c1016e 0x8d460d42a9855e) (w 0x2dc09f814302ee 0x15cc59a800b0182 0xaa42f185e50ae2 0x9941358ab88553)) (q (w 0x15ce2d087ea855f 0x10541bc837b17a9 0x160c47089db0bc6 0x1243f5877710ba) (w 0xa443f385730b43 0x1243bb8791051e 0x1ddc02485728523 0x55a2b9c77719f2))) (q (q (w 0x160c0f385e3164a 0x1fac3c8885d065a 0x18cc2b98cf90092 0x1bc417883910c82) (w 0x1e9c3bb829119be 0x15ce0b487dc8523 0x15cc36782af19f1 0x36e06d8152855f)) (q (w 0x34a42d08d4d0551 0x5542b986cf010a 0x1ddc3d38291055e 0x1f72154c0490fd6) (w 0xa4415486f102ce 0xa463bb8cf90f4e 0xd143bb8c5119f1 0x11bc0a242918522)))) (q (q (q (w 0xabe25988848553 0x20da2d0c5830bc5 0x276c119837d058a 0x1ddc42e8cf90b06) (w 0x2ae614880490fd6 0x17e41c882d3065d 0x2f564ce867b0c92 0x2ae460dc5a119f1)) (q (w 0x5845ea87e510ba 0x1f6c4b987dd0966 0x1e4414887130696 0x1e9c02487eb0eee) (w 0x15cc21e84628523 0x1b3c2c88a631573 0x99c13682730e72 0x20f2531c2510a12))) (q (q (w 0x17842a58cf9082a 0x9ac0ab87390b22 0x125430a4c5184ca 0xbac1788cf90de2) (w 0x298c62886cf1572 0x1f8425d8a1b097a 0x298e12884ab0f7a 0x10f43f282730d9d)) (q (w 0xd2c0b0888517aa 0x944531871312e6 0x17642e24a638956 0x176628489111452) (w 0x7bc5e485271355 0x85c12f8345068e 0x192448983950722 0x267433d867519f2)))))) (q (q (q (q (q (w 0x85e2d587370fbe 0xfbc036831f0e71 0xec05480a3183e 0x59c36786f1010a) (w 0x97e3de81550ae6 0x33e417585050ab9 0x17643f2825f042e 0x1f8450d84bd07b6)) (q (w 0x350a10bc4ab0f7a 0xcbc6a287e7051e 0x97e319888f128e 0x117c20982190d59) (w 0x133426582ef05da 0xe441c9812b025a 0x97c32086050cde 0x1c4c4b9834b02c2))) (q (q (w 0x1f7442e8a63042e 0x1e9c14884ab0fb6 0x1e4439b87df0f76 0x85e02487eb0eee) (w 0x8660f08bbd17d5 0x352a12fc9b90ac9 0x5cc57742918432 0xc6c6a78cf88827)) (q (w 0x117e1b883750e72 0x1243f5885d0eee 0x21743bb8c1b042e 0x1ce22ecc0490fd6) (w 0x25ac2ac460586ea 0x1ab40aa89e28d5b 0x11142c883150742 0x9bc13186cf0e72)))) (q (q (q (w 0x32843b187e504a2 0x52c438824a8d5b 0xc5439c8cf90b06 0x328435683a3073e) (w 0x176425587dd08be 0x1243f5821710ba 0xb5c19640498eee 0x1a6a22fc23b042f)) (q (w 0x20dc45f85cd08da 0x1f843f288ed17e2 0x149c34b45d98f7a 0x1f9234bc8e300b6) (w 0x111c393469b84b2 0x23b42e68a690a6a 0x1ab63de87e10fca 0x1ac422f85b30ba5))) (q (q (w 0x190432188410c66 0xf840f745b3869a 0x8ec2ac84c903d2 0x1adc457891310fe) (w 0xd342ea86b90d6a 0x1b3c356843b1a22 0xbbc17682d50de2 0x21940b3816905d6)) (q (w 0x1cdc3ef85b314ea 0x2a0a0f4ccf90b56 0x9642ec88ed0b82 0x16c2bf81e904a2) (w 0x1d743f58cf9082a 0x18cc22f41e98eee 0xb545a142ed9082 0xbb4320886505a6))))) (q (q (q (q (w 0x16c419042ef869a 0x159c21081a30892 0x1b3c5f88c03172a 0x95c2ec87e511da) (w 0x7ac177825104b2 0x217467c81e90fc6 0x1e443de87e10fba 0x1fac024875d0eee)) (q (w 0x135c34b41e98f4e 0x186c51f85d285df 0x117e5338cf087c3 0x9c0b7802b02a5) (w 0xfa427a897307b2 0xe822d8c10909ae 0x9dc52f8739062a 0x25543f28d3304fa))) (q (q (w 0x16ce3ed89730962 0x54a34bc16f12e5 0x2fc35bcd331552 0x15f4234845b12e6) (w 0x4243bb85b1082a 0x1abc12882ec90cb 0x1f8c4b985b31a66 0x1ada2d9c7770d2e)) (q (w 0xb0c1538973017a 0x16c420a886500b6 0x4243bb81e90f22 0x12ac0b28cac8b63) (w 0x1f940a086cf088a 0x1ce413b822d04ea 0xc5418e831b0de2 0xe8c1d0871304a2)))) (q (q (q (w 0x7ac2d9834506a2 0x42434b85b10fc6 0x7a4024875d0f22 0x8b642e87eb0fba) (w 0x2252064c4b90191 0xd44064832f051e 0x5cc36787130de2 0x1eec0aa817502de)) (q (w 0x12c42ea40c98ad2 0x16c2bf8d128b63 0x29622d9c777082a 0x2fc413e827717ee) (w 0x15fc29387e511da 0x34442ea85d712aa 0x18cc35785b30fc6 0x223c4cb45b38662))) (q (q (w 0x149435783f90fb6 0x7ac3f1841505de 0x1ddc3ae85b303ce 0x21fc50f87da85df) (w 0x1f8c0b289570d3a 0x1f9447186cf088a 0x9dc111822f04ea 0xc7418d86f10e72)) (q (w 0xe8c1d08251062a 0x8b406482ef068a 0x7a43f580490f22 0x32642e85ab0fba) (w 0x33e206dc07301b5 0x1f92064c7770192 0x149c128825917e2 0x1f8c0f585130476)))))))) (q (q (q (q (q (q (q (w 0xe3a0f4c4d309ae 0xf3a116c2ed0c82 0x2fc448884650a7e 0x94412c87e513b2) (w 0x10543f181eb045a 0xa3c16988e10af6 0xb4e2c187bd0fc2 0xbb63bb841516c5)) (q (w 0x1f944768a6713b1 0x212c11d81e904b2 0x7ac19686370c4e 0x1ef416982ed0fc6) (w 0x1bc20f4c5830eee 0x288c4ec8bf11296 0x94412c86410fca 0x7ac196822d0c66))) (q (q (w 0xb4c17682d50fc6 0x1ef43f0858303d2 0x1243ae87770f22 0x1ddc67c87dd0192) (w 0x8b626b8b6283d3 0x7a63d381e910b9 0x186c0b38c330d11 0x120c53487e30de2)) (q (w 0x20f42e284d309ae 0x12ec50d84bd0a0a 0x2f242d085270956 0x1f743de87e10b06) (w 0x1c4c1a28cf905a7 0x1e9c0f4885d0696 0x1243ae87770f22 0xdc430241e98192)))) (q (q (q (w 0xbbc2838bf685df 0x244264451386ea 0x21fc24182410996 0x1a2c34485c5115e) (w 0x186c11782350a0a 0x119c293854b079e 0x178c5e484ab084a 0x23842bd84d30a26)) (q (w 0x160c3b187bd0fc2 0x2f22048c7e303d6 0x134c289861b0a4e 0x1d0c50742418b06) (w 0x90441e83c50792 0xa3c19686371096 0x160c3b187bd0fc2 0x32411687e303d6))) (q (q (w 0x144e024875d0f22 0x90434585f9042d 0x7ac28988e10122 0x7a43bb822d0fc6) (w 0x1243ae80c90fba 0x1ddc67c885d0f22 0x5d45e382ee842f 0x94412d86cf19d6)) (q (w 0x144e3b187e50476 0x15dc0d180c5054d 0x178a2d9c54b11c2 0x9042d946058b12) (w 0x2f242d087e3084a 0x1d743c8822d0b06 0x1d8c10b83450092 0x90642e81e90192))))) (q (q (q (q (w 0x33e414782d70121 0x1f8c0f585128123 0x90434588af05da 0x2174064877719f2) (w 0x1e44024875d03d2 0x43408585ee85af 0x654307863d06b6 0xd3c54d8712821b)) (q (w 0xb5c0d781ad021a 0x83c11780910666 0x1a2c0f5854b0bf2 0x168412087e3084a) (w 0x1d8c67c82ed1792 0x1cdc3ef87bb10ba 0x1243ae87770f22 0xe243ee80c90b9e))) (q (q (w 0x12610b834503d2 0x346a048c5330ac9 0x932064c4d70b12 0x1b3c39c808504ca) (w 0x2ce42b982e9057a 0x38c66785af0382 0x1f6c2588ae90de2 0x1fa43c8834d0fba)) (q (w 0xff42fb410d8092 0x268c040887c835b 0xfe452741af82a6 0x46419789bf0c72) (w 0xa3c15181af0212 0x38c3c884f917fe 0x113c2a641e98092 0x32c5ff80c709a6)))) (q (q (q (w 0x4240d782178546 0x1f8c0f583fd0bee 0x5a438986cf03d2 0x38c2d7815502c2) (w 0x1f6c2588ae90de2 0x1f74024810d0eba 0x1fa43c887eb069a 0x7a62ce87e6821b)) (q (w 0x2e7a086c7e9021a 0x71443e424189ae 0x1fa216bc1af0232 0x1592176c7e70b3a) (w 0x10f429386cf04e6 0x13342eb87e5086a 0x21fc32186b1133a 0xc3c39c434f8c8e))) (q (q (w 0x8bc291435b860a 0x96468745138446 0x150c532454b869a 0x2fe22d7c5650ace) (w 0x183e2d785b3888e 0x97a31ecb2d05cd 0x191c4d2887f0a4e 0xd6c1c886f104ce)) (q (w 0x1f7402482eb0622 0x4343c887eb069a 0x137c0f5832c84bf 0x117427e8193056e) (w 0x1ac42eb85d50822 0x190432183dd0c66 0xd341c98adb152e 0x12c44e241938962)))))) (q (q (q (q (q (w 0x1e443f587dd0fb6 0x9e439c42b7821a 0x1dc36783dd84fe 0xaca208c2510c46) (w 0xace198832d015e 0x3fc13c846f0c1d 0x6e40198739020a 0x6bc14c811910fa)) (q (w 0xc4407189f705ca 0x5a438986f10d9e 0xadc0aa816102ce 0x4343ee87bd0fc2) (w 0x7cc39c42b78092 0x319c5e181b30496 0x98463889f7121a 0xe4453a82eb04a2))) (q (q (w 0x1e441a687bd069e 0x1f6c25882b70fca 0x11763f587dd0092 0x137e12c843b15b5) (w 0x1e443ed845d0eba 0xadc3f287eb0fba 0x117608c8c66856f 0x38c4fb82d705cd)) (q (w 0x1c4c37886cf0622 0x5540b0816702d2 0x12408687dd056e 0x319c0e081b0856f) (w 0x99c136835b130a 0x12408687bd0fc2 0x28a4597852285af 0x7d429b8cff0aca)))) (q (q (q (w 0x2e5c30e8c6689fb 0x24340d98739130a 0x1f8416b84fd06b6 0xb5e024810d0f7a) (w 0x26145cb8d2511ed 0x99c136835b0e72 0x12408687bd0fc2 0x13f615b84d90aa2)) (q (w 0x1fac3ee8d1104bd 0x154416b84fd0bb2 0x29a12fc75d021a 0x2140b6826500da) (w 0x13343678713086a 0x1ac443f8a1f0ada 0x190c3238633111e 0xbac1ad83910c82))) (q (q (w 0x4343c8834d0092 0x1f7425882b70fce 0xd3c1c942d78fd6 0x1f6c2588791069a) (w 0x24321a7c7eb0fba 0xd3c12884fd8382 0x1243de87db05ae 0x97e12f87e50eba)) (q (w 0x2fc216bc4f710e9 0x137c3f2434f8a6e 0x1f743ed84b1138a 0x1e4408687eb04be) (w 0x11740a9425f8f4e 0x117607180851a52 0x137e02483110d59 0x23b42b6ca670b99))))) (q (q (q (q (w 0xc443de84df09b2 0x1cc54a44df8092 0x2104319823f065e 0x1abc1c684c88bb3) (w 0xe3621d85d90cde 0x1d7426f834d04b2 0xb9c14781ab08ba 0xc440718d1105ca)) (q (w 0x5a438986f10d9e 0x97c0aa816102ce 0x1ef43f5810d056e 0x1f743d380490f22) (w 0x97e16285e0821b 0x9b410c42b78b16 0x99c0fa889c8433 0x97e163825e89bf))) (q (q (w 0x137e29984df0e72 0x159451481c117c5 0xb9423388988d2f 0x1a7614c858b0af6) (w 0x1ef46388d2309f9 0x10f456946ad83d2 0x9cc69186cf0606 0x1ade02487dd04a2)) (q (w 0xade15b81c11879 0x1a5a432ca2917c1 0x1f8415b87390522 0x12410c84df0f7a) (w 0x8663f486b703d2 0x8643f486ad0091 0x8663f2810d0f4e 0x21fc26684ab1311)))) (q (q (q (w 0x1c4c1a583910c8e 0x28a42df843515b2 0x348c14885630aca 0x1ef4175830506b6) (w 0x29da148c0490f22 0x1243f28d2311da 0x1ef427e8048856f 0x1f9410c8291056e)) (q (w 0x86608687a70fba 0x9441ca843b09f5 0xade3ee82eb0523 0x93404484f9173d) (w 0x1fa415b80490382 0x1fa414887dc856f 0x37c43e429185d6 0x15c41748b8f09bf))) (q (q (w 0x13644b082250bc2 0x92461e8c5d0416 0x1245f581c1182a 0x4343d382b70522) (w 0xa463ae82190aa2 0x1ef427e84f91975 0xade2a880490eba 0xe542da85b71561)) (q (w 0x3434367844509f6 0x94465d84d918e2 0x1fa42a887bd09fa 0x1e9c14882b70092) (w 0xa463ae82190fba 0x8ac20c886b0809 0x7d42918bc913b6 0x10ec60042b78a76))))))) (q (q (q (q (q (q (w 0x8ac34bc39509f7 0x7d40e0824904a2 0x1ab602482eb06b6 0x15742d083f31435) (w 0xadc68e46b78c2a 0x286c26042b798e2 0x178c29c8aad10d7 0x164415f85050bc2)) (q (w 0x31bc15b8c1714ee 0x1ef43f086ad0382 0x156215bc0490fba 0x111426c891305ae) (w 0xe543678bc90c8a 0x944686822f0456 0x136434742d78092 0x92461e82251792))) (q (q (w 0xd6c0e082d7049a 0xb5e02482eb060a 0x120c27b8ab10d9d 0x31c430a855d1a1a) (w 0x136468c46ad84a2 0x70459c84fd0d5a 0x86414882b705ae 0x1f7402487bd0eba)) (q (w 0x2b8210cc10d0f4e 0xade2f282918956 0xb5e39c822b1921 0x14cc12f81db18ca) (w 0x89427c893c8d5b 0x28a40de8be10e72 0x14cc12f86ad0122 0x1ab611c87bd0fc2)))) (q (q (q (w 0xc0c2f1848d1609 0x25f243ac2c7058a 0x33b4471489583c2 0x1ce462e853b0356) (w 0x7a402484d7112a 0x191c420887f10ea 0x1f9412c88530c82 0x1f7402482eb0d5a)) (q (w 0x135c51746ad8fd2 0xcc44ee84a690eb 0xe4c3208633111e 0x1f6c4b987130696) (w 0x12ac3de87e11436 0x251e22486b29133 0x434024887503d1 0x1ce41128be09297))) (q (q (w 0x238c04881bd1452 0x14cc3de87e118ca 0x124356868092fb 0x25f416b823912fa) (w 0x13ac60b42d78472 0x1ce45f08225127a 0x2445de81bd1452 0x14cc4a5897d05ae)) (q (w 0x8e402487bd0fc2 0x43410c86ad0fd2 0x10ec10a41bd8f4e 0x1f7c3dd86411082) (w 0x856287804905a2 0x17942f185390191 0xd141a587131436 0x6ec1f482150726))))) (q (q (q (q (w 0x1e443de87e10e72 0x21d426b82590b9e 0x110c24740c98092 0x16e42658af10882) (w 0x2104255887f0c82 0x89411d85e50c52 0x317447181ab03ce 0x135c064819d0a76)) (q (w 0x1e4439b87df0f76 0x7a43f282590fd2 0x4343d387dd037a 0x145a064c7e90432) (w 0x1a0c43f84cf0856 0x64432086470b6e 0x1eec1a283930c46 0x7ac02482d10e6e))) (q (q (w 0x16dc26541bd8f22 0x1a24324887f072a 0x149c255861b0d16 0x134c0de85e10bc6) (w 0x1243c8858b145e 0x1d9430d41bd8ad2 0x16dc341887f099e 0xe4c0c886410c8e)) (q (w 0x145c2068530842b 0x189434282d78c36 0x182c34886190302 0x134c10a83490be6) (w 0x72428181bb09de 0x1eec17b81bd0e72 0x1f7416887370fbe 0x1e440f587e90b9e)))) (q (q (q (w 0x6f62b485510092 0x190417d86330565 0x7260f583930322 0x85603b83fd1111) (w 0x1f6c13c84350d9e 0x1c4c50d88830d66 0x7241a2834b0bca 0x15a40de820f0a82)) (q (w 0x1cdc3f087df0f76 0x1fa402482d10f7a 0x1fa40f4879103d6 0xcc40858184837b) (w 0x212c16b410b865a 0x1c4c348810b0c6e 0x28bc1bc85f309a6 0xb4439b87df0562))) (q (q (w 0x1e440f585cf0092 0x1924529410b8ad2 0x186c01a868b03ca 0x149c4c383d909a6) (w 0x158c2b384ef09e6 0x159a0c2c5030376 0x258a158c5010892 0x15ec2f085e30a7e)) (q (w 0x1ce414c858b0216 0x1e443de87e1030a 0x42e15885510092 0x178c29f8589079d) (w 0xd2c3898a1b0bca 0xb5e3de87e1068a 0x1f6c4b984ab0359 0xdec1e785890bbe)))))) (q (q (q (q (q (w 0x15042b28be1088e 0x1ef43f082d70216 0x7a4158879103d6 0x95c12a82530d9e) (w 0x1f8c3f481bd04a2 0x14ac2da85548217 0x167448981c90322 0x6b612c83930c8a)) (q (w 0x149c2db8b050bc9 0x21fc320861b072a 0x189431488410d0a 0x19fc30c81870302) (w 0x15a40f585f30c16 0x60417d86968303 0xd1c1a4834504b2 0xb443f487e5035a))) (q (q (w 0x1f7c39b87910092 0x1f8c08581e90f76 0x1f743d387e90192 0x148a064c219021a) (w 0xd6c0f385cd1092 0x1f841a2822b0822 0x1334175883a8217 0x17945f084ab07de)) (q (w 0x2adc128858f0216 0x14cc4398bbd086a 0x13fc53b87bd0fc2 0x15a42d4410b8092) (w 0x2bc27785f109b2 0xcc419681ab0032 0x210431982930476 0x7ac1c986230c82)))) (q (q (q (w 0x15040c287388033 0x94412b8bf10d9e 0x1e4439b87bb0032 0x13fc53b85ab05a2) (w 0x262a057c7e30092 0x13b439c8541144e 0x1c4c16984d9136e 0x42c05783450696)) (q (w 0x1e443de84ff14ee 0x276a057c0490fba 0x25dc2aa84ab0a4e 0x18542ae848309ee) (w 0x14ec11288e28217 0x244c024810b06b6 0x42e1a283930c8a 0xa145458483176d))) (q (q (w 0xe4c323887f0472 0x2bc3f28259068a 0x1e9c3ee810d0432 0x1b3a0c0c0490192) (w 0xfac4bc84990072 0x13cc0f2848312e2 0x1f7428381bb1516 0x141444c85de830b)) (q (w 0x61439c8a770b22 0xe4c323887f0302 0x2bc3f28259068a 0x1e443d3810d0432) (w 0x60602480c906b6 0x149c2ed896b0aa9 0x244c024835b0302 0x9641a283930c8a))))) (q (q (q (q (w 0x43406480af0fca 0x1e420c0c7a70432 0x35143ed418592e6 0x1c4c0c2832f0ade) (w 0x42c3f3818106f6 0xe4c3208633111e 0x9643ee8791068a 0x1e9c06480af0fca)) (q (w 0x1f72085c10d0432 0xf9c279418189f6 0x14140dd8a8b030b 0x17942c888990e72) (w 0x6b63c880490bc2 0x29a40dd81850931 0x171c2e687390b1e 0xd6c3de87e114ee))) (q (q (w 0xf3c50d894e830b 0x6b429c81850a0a 0x6041c9834b0e26 0x1243c887bd0fc2) (w 0x96427d83928303 0x9641758696830b 0xcac64e8522835b 0x22bc447823b03ce)) (q (w 0x13cc33d866f0356 0x173424183e70996 0x14140c287db035a 0x14ec2f284ab1132) (w 0x1f743c8810b0302 0x32405787e504b2 0x42e10c87a7021a 0x19144898ac90031)))) (w 0x1eec1a280198726 0x1242d582d10e6e 0x6063c887e304b2 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14647012050793696149510),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(12,1434505631234118117660179405039203627886867259106095546400),(13,1425454),(20,1094477526137757831),(27,6789163015433541066887),(30,7822338328240803946633),(35,747805852612901954708832616486),(36,12483739734),(37,584376614251204040031361687691),(40,111611974123661),(45,9187577560622870315190),(46,6125901792013389058371239960510511),(65,792729752825897095),(71,101167351931015),(72,1139543212648169648),(76,941344690694856838),(87,626472924402841790107139563552),(90,8117414157133615882380),(100,1116998273187102752),(106,8006841779632104186002),(108,534854176828936409132123234440),(109,87971265175567),(125,1139547611097211064),(133,1058451478031286304),(134,138551351525462),(146,102265051635847),(171,1139514620849135702),(192,41376967920650315104897079682095505440),(193,10994736881380184383498),(195,23757471843),(196,873790146729820294),(197,873792345753075846),(198,873796743799586950),(199,124804368777350),(200,155186539079191546771280519075977541050402),(201,11419319741546961422224856298497859665496098856992),(202,14905419600110310195234),(203,873791246241448070),(204,873793445264703622),(205,873797843311214726),(212,107214464712872),(215,48362715070893085688995926),(216,129204361674891),(218,792729753027199111),(220,100616656593031),(227,1017922379652120710),(246,166038135464103),(247,297137347420929252496962289698),(258,837765199746654346),(259,1053944579064430763),(260,1053937981860438154),(261,1053944578930204810),(262,1053944579064422538),(266,32342123342427107184951313),(267,23021416411151208681252992533699498220631744012330),(268,864793388808257568),(278,1139547611231772854),(288,133606434717830),(303,139104060121269),(324,1080969475564880016),(325,1121515066820534441),(328,1585388571379105809),(333,846779546430816403),(339,837769598330101906),(340,66498926925102680015872140),(341,1089971177462849682),(342,1089973376486105234),(343,29319808793399880902377501),(344,132504641470609),(345,52174511276858908223245567086349860904),(347,106394807241541537069531153),(349,114859759342597481028821024),(361,5132066197312616961108416353755183),(374,16644980822),(375,1139516821281767510),(377,1103515514939424947),(402,74960522106096258303393944),(413,6936818042713054355603),(423,1121528814138425517),(426,29319808829428677921341469),(429,1121498024323154006),(448,1135012671898730652),(449,9187564022332975931565),(454,186340729793135262693592715342543495410779424565878822),(460,75264635255000071962632344),(477,14942313105852063088706),(491,100957333723917684694401096),(492,13423403142),(494,1085466478122246230),(496,63145672633752686771464434882573721647),(503,136903225057464),(506,977373487780929670),(507,1049431082355728518),(513,15705145547),(514,13691871370),(515,15705137290),(517,183624683593798),(519,1085473625417711761),(521,106114684625049),(522,15772442679),(525,129207784546474),(552,2028466291749516060052333485178886),(554,76171514199766513722564816),(557,14228807826),(558,480376352582726368486849978513),(559,9187523508078741299369),(561,29319845686888028120154144),(564,133605831123122),(582,16644243545),(589,16644776088),(590,819754099772031030),(610,1032515441575152628765896966170),(616,2535581007247682056356713288040480),(618,7121285487298574753916),(620,16242262243),(621,125903880405126),(623,6752197464743073595478),(636,136355214286934),(638,873799495061995695),(646,1117024664621220008),(649,129206173704365),(652,9039999095634050605222),(662,8412584596255769239727),(663,13429788191944845393964),(670,1445708812606111776),(675,1135039063399416012),(676,1135039063399415980),(677,309519165923789298674753200160),(678,3948044635120968810538),(679,1135039063399170220),(681,111234162421339913628229664),(685,15906709713),(686,1139547611231748280),(687,8892380107049778143374),(694,1121523865732268216),(697,47283362340881),(704,68915929865478613935382674),(710,616566981956874076480680198176),(714,9150688575525389566132),(715,626472622208523650349258932401),(716,1135041812513849524),(717,9298276039463032750258),(720,1139547611231649980),(727,616566985757421333402327842989),(728,14020088509750865256508),(729,8892357580805304238225),(737,9187528012229667905686),(744,14020088509751939129436),(748,8377031352457643317355490725716006),(750,136355885326525),(756,14351864145614343323654),(757,37783101309053563100954672),(758,14315123789751604543522),(759,14942159955973048975366),(761,15089887040847405711394),(762,3023169),(763,27808651491857247890653210),(764,3547451),(765,3318029),(766,3514641),(767,3547409),(770,1139544311153205436),(771,3514653),(772,3547421),(773,14499591230488700059682),(774,14647165183078376472610),(775,616566985757421325704538464401),(776,50180385215554181418736295569766285346),(777,3186987),(778,1139547611231617208),(779,3318087),(781,13355929156955920621615),(782,1058442681200525451),(783,80273610948675),(784,53340323960378410832303309963257151520),(785,19647258394225192691040270),(787,3481903),(789,34155991687194967395319822),(790,1089951383434608754),(791,136904365695145),(793,3383611),(794,2580783),(797,1121529912375042229),(798,91280688606964826207805454),(799,1080944184179867760),(804,3547457),(805,702641815480746012),(806,2028448957264014187361744988487686),(807,138555110088899),(808,15052993570294320398402),(809,1116972981198831736),(810,1094478076094898330),(812,3481935),(813,3514703),(815,3449175),(816,2842945),(817,3416411),(820,3514715),(822,1053941280395296874),(827,3023201),(828,14228807859),(833,3383659),(834,3416427),(835,3394610781114079592462),(839,15167963279),(841,11585118278274758623261),(844,1139544862318485724),(845,1080911193931391023),(846,9335146997514868547765),(848,13288915049),(849,837771247530205330),(850,1026919683100868776),(851,3449209),(852,16913465468),(853,11806208973589243494429),(856,3416445),(859,626472924476817976968210743453),(861,37783212016548400826384464),(864,70729097265498520043225259),(865,1121523865061089449),(881,684627416971264024),(898,8633918497494601515146),(899,13577366650333239771233),(914,12765561280206345945159),(915,136905372827856),(917,819735405792378934),(918,837749804301860922),(920,864771402066083904),(921,1053958323832209555),(922,101167351906343),(924,98967590600790),(925,80273610948698),(927,80273610948704),(928,8117414171977224265876),(929,133605831188693),(930,9298244509318241714380),(932,9335151511563212128460),(934,103366643826845),(936,1135006073687965820),(938,1950162546862784544),(941,279803768724232382947443425350),(943,1121529911972421813),(945,139104932995265),(947,53199119357155448965939336),(949,100616656593046),(950,1139544862318100653),(995,4612194984015260246045),(997,1121529914053034197),(1026,16644980832),(1046,783705507583754289),(1047,8855301942176215605295),(1048,1504264404458881094),(1049,12323542065895017365574),(1050,1026942225639678146),(1051,136905574195384),(1052,1117024659184681049),(1054,134156727894228),(1055,133606435258566),(1056,3383599),(1057,2892091),(1058,100617260703894),(1059,100615380738099),(1061,3481963),(1062,1058448728514674830),(1063,102814672461867),(1064,309519165923712734181814820878),(1065,11806425149669892284448),(1066,8855139778499468304443),(1067,15839617219),(1068,869297544769175725),(1069,16644489303),(1070,2031798),(1071,1080956830509563958),(1072,11142315338119512449038),(1073,8965991420966902775942),(1074,626470506366924338924667502768),(1075,76171477315281164759933111),(1076,109962371203209),(1077,76472970801334986428973250),(1078,1085496714558021771),(1079,837771247731761298),(1080,139104596893867),(1082,1139544312159592629),(1083,1139547611231568050),(1084,869289846577012881),(1085,76168082506308679511793696),(1086,80273610948694),(1087,3514721),(1088,2892097),(1089,626470506071623299811903905949),(1090,29319845686888028321480733),(1091,1085473625417785504),(1092,2951812344557387202574),(1093,3121473),(1094,37783211921949165393018909),(1095,3383643),(1096,2892123),(1097,3121499),(1098,124257230577833),(1099,76169447916704787734986908),(1101,1139531664957218976),(1102,100617126535338),(1103,1589806406616612896),(1104,19647258394225192422604814),(1105,64080595611984007657504902),(1106,1414228693312036890),(1107,16980418780),(1108,106115020226720),(1109,105565330792512),(1110,12886392896),(1111,3547439),(1112,869298093920985248),(1113,1139516820342284448),(1114,138550679928919),(1115,100617260753046),(1116,9187573042176412975271),(1117,2434136757675242939008448914014232),(1118,2031712),(1119,41875732783974895613087122125630079148),(1120,133606502392010),(1121,14315123807345938333762),(1122,16644522042),(1123,16980418748),(1124,111230030706449573086756912),(1125,869297544769192109),(1126,133606032556210),(1127,16309330098),(1128,103366643826827),(1129,1589797059895312398),(1130,240188175866910160218164035598),(1131,1062978718233223343),(1132,16241918016),(1133,12214599767),(1134,1491040),(1135,2535581007247682056356711945732113),(1136,1139547611231699122),(1137,133606502391978),(1138,3383631),(1139,4169401058205691543566),(1140,133606435078322),(1141,1139547611231748312),(1142,136904834941014),(1143,1139543210634641553),(1144,1085473625686253728),(1145,2031845),(1146,127556637876399),(1147,100617059385486),(1148,1134992872366907451),(1149,8929061886975671803965),(1150,1597606),(1151,783706608773414958),(1152,116560246309013),(1153,133053390708871),(1154,7158178974896976429231),(1155,869295345141883022),(1156,869297544702107818),(1157,16711983288),(1158,7158165463547868733606),(1159,842274297670213779),(1160,132505715417264),(1161,3481969),(1162,16912711773),(1163,94905289007702009469853725),(1164,74960522106096258035064984),(1165,11806208971939372072977),(1166,6494024117452704669832),(1167,76171219020309195453202601),(1168,7084382987553988771984),(1169,8966176069101918019757),(1170,3121515),(1171,616567590700018536529611923601),(1172,1135037413930401964),(1173,102816753819802),(1174,9298280542513307254996),(1175,869297544769216672),(1176,8633913992245169733770),(1177,623980117333645621126086623388),(1178,9150422825756194070571),(1179,129207784136843),(1180,1085497266260017296),(1181,129207784038539),(1182,1139543212648317098),(1183,32644945066126123295170586),(1184,103915594293390),(1185,96218677321870),(1186,788221204657979531),(1187,132506990485649),(1188,13355929156954310008879),(1190,1134992874514653275),(1192,1080959577744744497),(1193,837769598330101899),(1194,14020088508102268911676),(1195,13577366650333239574576),(1196,7084252354570109820987),(1197,8855301946026721869968),(1198,7084401006900703273116),(1199,100616455241779),(1200,1116998273120706712),(1202,76171514204269013838266580),(1203,8117414157133615824923),(1204,1094477526070509718),(1206,1094477526070542490),(1207,869297544030929050),(1209,85767678812187),(1210,14564253830),(1211,29319845722916825407553568),(1213,1099011914909311159),(1215,2312442300053332916468614301057042),(1216,136905573990569),(1217,1094498968359362743),(1218,8412544060559849750675),(1220,139104597278893),(1221,127558517063874),(1222,11806479192865420607517),(1223,579412159192202771585355431983),(1224,13356005721448725102666),(1225,136905372598448),(1226,869298094524833945),(1228,29319845736440270149648410),(1229,1657386792527863856),(1230,1585329197751697440),(1231,869297544769020057),(1232,1139516820946133145),(1233,693638465322098827),(1235,194069171617862),(1236,3579064711052293357600),(1237,1657386792527921249),(1238,133606435258568),(1239,132506319249577),(1240,869295894494970001),(1241,869279400545362059),(1242,139101174431901),(1243,136904365760681),(1245,1589839395724034140),(1246,1562802403186180128),(1247,8670987639222433071242),(1248,309514329667067985549920043037),(1249,11806208973589042167833),(1250,616566981956874076480680189984),(1251,7181434955),(1252,136901546549337),(1253,824256049930616982),(1254,869295345343209638),(1255,950360688727310483),(1256,1017914133046411399),(1257,1121523865060974759),(1258,136904366031017),(1259,1121529913046130869),(1260,136905574195416),(1261,1139547611231781084),(1263,1121529911972389045),(1264,1085497266327126161),(1266,106115422896285),(1267,1585388571379564624),(1268,851278747542053002),(1269,96718234826095207838384153),(1270,1585381974309797920),(1271,101167352135815),(1272,1121530462130938039),(1273,134156727500883),(1274,101167352135827),(1275,133603012305043),(1276,9187577551823354388658),(1277,1121529910831538323),(1278,1878069771875614780),(1279,1139544861915447469),(1280,1085496716772614289),(1281,3023195),(1282,66498779238544706291056793),(1283,7158129430351393734795),(1284,72542670448848202592682128),(1285,1085473625619144864),(1286,9187523508080217538713),(1287,5132066196407620016681475903127746),(1288,1085496718383251629),(1289,34155991687204313848217632),(1290,1139543212648267957),(1291,1062978719844114637),(1292,309519165923789311318398599185),(1293,9335079443521531822237),(1294,76473265980758765432438941),(1295,106390084321065885076029457),(1296,121509726724252),(1297,11806353092076122865689),(1298,1103485275349622938),(1300,132506990485680),(1301,1441249191900151840),(1302,76171477315286115313942738),(1303,1139544311555612853),(1304,101167352062102),(1305,1715924790516842528),(1306,37783211944482009621430304),(1307,1121529913650045097),(1308,1589806406616678432),(1309,13023964301730452537376),(1310,1121502422705299616),(1312,1139516821147566234),(1313,1094504467595501762),(1314,76473450479740094625972418),(1315,846779545692643467),(1316,1058449279075721355),(1317,76171182131347189529133243),(1318,1058452027854921882),(1320,1094477526137757862),(1322,1094504463232483414),(1323,1121502422705299632),(1324,1044959370579132584),(1325,8929061901822569136274),(1326,4612122915974116933661),(1327,869298643206905942),(1328,1950160347839463456),(1331,127558517203138),(1332,9187505488733100589209),(1333,1121502421899804825),(1334,76171514204273961640632536),(1335,1121523865061171353),(1336,1085495067505270953),(1337,11806479192865622130720),(1338,11806479192865622065184),(1339,1139547610493149365),(1340,9335169527061300076717),(1341,1139547609687875765),(1342,8929070911221921120426),(1343,13288415331),(1344,842273746773524627),(1346,842273747780214938),(1347,1135041812513849533),(1348,1139539913106366621),(1349,136903694672041),(1350,65288783422205408773849233),(1351,11621863147636018077725),(1352,14564253847),(1353,1139531665762648237),(1356,851282596369686674),(1358,1094477525197996179),(1359,9187564040476863873177),(1360,75264598474127206277038233),(1361,4169450606599229603872),(1362,12987052816778589241376),(1363,136903694557337),(1365,136905573720233),(1367,34155991763778153507848224),(1368,34155991763778151360233489),(1369,73449401725068866288173190),(1370,6369424386947692363657812164075562),(1373,1121523865061171369),(1374,1139544858761240749),(1375,1135041812513890484),(1376,623997044361371742119478616244),(1377,134156727967922),(1378,1657386792259428400),(1379,869296444452053046),(1381,12765561280206010277917),(1382,1657452763560935472),(1383,96768768458887),(1384,12987070839973862440989),(1386,819741454247182390),(1387,37782510927659966457446429),(1388,76473561164692741804105885),(1390,133606435012778),(1391,1558304301117038618),(1392,1585320401322639377),(1393,34155733468816078933327889),(1394,1058448728715903115),(1395,309519165923712737481087778833),(1396,4464548965583463874585),(1397,122105197422654854925770786),(1398,851283146058317978),(1399,869291496448458905),(1401,133605831155925),(1402,1085463728873414798),(1403,1058449279075868826),(1404,309514329630138468605683425297),(1405,133606435135701),(1406,1085463729074946190),(1407,14564352146),(1408,1139544860908757171),(1409,1085463728604979342),(1411,14564352151),(1412,1630361895557619754),(1413,1589821252104241226),(1414,29319845736440270149992480),(1415,129207784259722),(1416,98967590600800),(1417,869287647553724561),(1418,869298094323531929),(1419,1094478076094660755),(1420,106115221594269),(1421,7121294492848293650486),(1422,6715317473098133643318),(1423,8966176091094164013250),(1424,1121529913046163637),(1425,106115221553297),(1426,96768768688297),(1427,846779546028318867),(1428,544755278406032920444406988938),(1429,1121502422637977753),(1432,9298023808193931911324),(1433,58639839069350577686372486),(1434,8966135548799832473746),(1435,8633913992245169840270),(1436,101167352111254),(1437,7158124910807975280774),(1438,1085495065357689003),(1439,684600475714592801),(1440,1860111447855022122),(1442,119310502117542),(1443,130306960687260),(1444,15369437304),(1445,1950085030084952102),(1446,1360113478899384337),(1447,15167774855),(1448,72846193324476700395323568),(1449,100615448510550),(1450,100065759912075),(1451,1072111691360620170398830813226),(1452,873799495061913738),(1453,136905372745894),(1454,56826413437437686773571754),(1455,1121528814205796553),(1456,1139547611231699156),(1458,1657386792259026961),(1459,79172421288017),(1460,55010294243072226074476576),(1461,1504264404458881038),(1462,1121530463204548777),(1463,1085496717980573866),(1464,1491034),(1465,8929021365024385925136),(1466,8929034874177625145458),(1467,8412584591307564245134),(1468,73147133340642768407642226),(1469,564559297937638673671957897362),(1470,837768498281513018),(1471,8412526042313250930856),(1472,16309330146),(1473,103366643761291),(1474,103366643785867),(1475,7158183480145401471146),(1476,7158183480145401471149),(1477,14832787602),(1478,864790096045736000),(1480,864787345521631296),(1481,1135037413930442924),(1482,9298244509318241452204),(1483,873797845257437327),(1484,8892204438074592379026),(1485,864793943195304000),(1486,102816283992218),(1487,15167963270),(1488,133606434980006),(1489,133606435258534),(1490,102816753819818),(1491,8375664084311025746090),(1492,9335151513209392218258),(1493,6862977020473640075402),(1494,1139539913509134509),(1495,1139539913509036205),(1496,842269349196808334),(1497,85221144526906),(1498,34155991763780352531103776),(1499,1585329197751664672),(1500,14295900304),(1501,227054520451086),(1503,1504261105521393734),(1504,100953939833753197487767566),(1505,96217066496016),(1506,1585320401054203921),(1507,1121502421899878560),(1508,1139547611231781052),(1509,819734300642893839),(1510,9335151511563211866284),(1511,7195099482442733838508),(1512,842261101517365390),(1513,1058470169796796554),(1515,1099011912359174291),(1516,36574175493945280184918033),(1517,124256626532487),(1518,792729753027223687),(1519,626471715551056932226150563996),(1520,76473265980763713637466300),(1522,1085496717980590253),(1523,130303873360038),(1524,70729023428980979902275750),(1525,1053944579802652841),(1526,65289410570967669760229521),(1527,1139516821147680944),(1528,136905372827824),(1529,1139547610761617589),(1530,1121528812326559913),(1531,9187577554575019221164),(1533,1139544860908757149),(1534,1017914132442431638),(1535,76171477315281164491440278),(1536,794833976715789493584905240608),(1537,9298280541963685331113),(1538,1121502422369714342),(1539,1121523865061171383),(1540,1135035757280059467),(1541,869295345208991904),(1542,1103483076057931942),(1543,1053925882802675799),(1544,1089954680358510679),(1545,1139516820946280621),(1546,96768768655499),(1547,8929061902373466046630),(1548,851280946699559085),(1550,128104850071694),(1551,616555801939071663091001532552),(1552,127555698098265),(1553,8375632554165831827623),(1554,16711983256),(1555,84122774093878),(1556,9187564040474582171816),(1557,1855545175863730224),(1558,75264672202539662455619765),(1559,7121262966551994310710),(1560,129758144512204),(1562,119310770569368),(1563,14564303000),(1564,1134986279256858705),(1565,702640713217220636),(1566,8744810635517526139046),(1567,869298094457921712),(1568,564558995521729838427049132200),(1569,4929100957977402469016370397888576),(1570,14027415690),(1571,977396031527518352),(1572,851281496925184150),(1573,15772459234),(1574,7121276478999942758446),(1575,16175112368),(1577,133602945056915),(1578,73449327915567977048694848),(1579,68915413320611904489668742),(1580,1139540462661075096),(1581,7084252339176946802713),(1582,1117024664151195814),(1583,648571678896660496),(1584,134156727894237),(1585,8707921672960638042284),(1586,8966180598540001484974),(1587,7158165463547801387146),(1588,7158160955548516860042),(1589,1121523863249158325),(1590,9187523484988258820246),(1591,101167352135855),(1593,9298240006267967209642),(1594,4624869764775942602002249773301894),(1595,9150611980242568675448),(1596,1116991675178483832),(1597,107212182732886),(1598,942176),(1599,1982560),(1600,133056611795078),(1601,68915893012529460567990440),(1602,878304191180750906),(1603,846779546229465235),(1604,70729281732942006387622062),(1605,8892389116999019921579),(1606,1139543211641372845),(1607,1094477526137757865),(1608,76473708765689468830515373),(1609,127557912805510),(1610,124806650757288),(1611,8412557571359201657000),(1612,564559297457987292910505246854),(1613,869297544769167533),(1615,869298094524981417),(1617,500184299868763656465291255862),(1618,1135039063264878779),(1619,68915671624569631903293594),(1620,68915893003520062491336849),(1621,1094478076094898346),(1623,9335169527061367193780),(1624,76473708734137883092770989),(1625,1932106369059192864),(1626,9298262511619103187123),(1627,828762948696760467),(1628,9298240006267967250602),(1630,8412557571909225906326),(1631,124257096245382),(1632,9298280542513306992820),(1633,9298280542510689714345),(1634,1121521114201645228),(1635,1139513522210095258),(1636,235850210787342),(1637,824242304827080728),(1638,810742502202212376),(1639,824254950418882710),(1640,68915929865476964667949194),(1641,76171477315255875388407976),(1642,623995229164649726271867469996),(1643,9335137996364001443984),(1644,76473745654669068887064752),(1645,1139516821147631786),(1646,12214755414),(1648,684626314707345437),(1649,16644980918),(1650,564555065922452710034360025104),(1651,1139516820946329760),(1652,8929251051358054056050),(1653,106115489988753),(1655,11806425149670160719904),(1656,136903694753961),(1657,16443154528),(1658,106115490054295),(1659,623985859804967667872587481233),(1660,1982519),(1661,16711983320),(1662,1099011913835569335),(1663,132502896590993),(1664,869298093786661009),(1665,130304410247341),(1666,8744693534779314937998),(1667,6936696433977169379421),(1668,720660613043437703),(1669,1860048775021150222),(1670,810745251450986582),(1674,297137347420929255246278262818),(1675,127558517137602),(1679,76171514199766513990631595),(1680,106115020071065),(1681,1085466478122491990),(1683,1657386792259166225),(1684,720662262310920334),(1685,133605830836370),(1686,70729023428980979902259366),(1687,1139544312226742454),(1688,1121529912375124149),(1690,106115288711349),(1691,869290945887281238),(1692,467996044942069503757403734160),(1693,136902151151773),(1694,96216864702480),(1695,73451135691984149840797782),(1696,1139547611231822008),(1698,12765583798204147130397),(1699,9335174032305966874710),(1700,626472924403071551762119073945),(1703,1139547611231355049),(1704,1139547611231232153)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2076594,get4 s2076594 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2076594 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x190442086331569 0x1f8c0f582590726 0x616024835b0f22 0x120c2f385271545) (w 0x13dc28285c91436 0x26dc39c8a770b22 0xd2c38982d309b2 0x1ef43f0835b030a)) (q (w 0x12405787e50302 0x620c2c7910fba 0xbac2b6401984b2 0x8ec4208641072a) (w 0x9643de84ef0356 0x30aa0d6c0af0fca 0x305c0d5823b1082 0x13dc2828ad90b7e))) (q (q (w 0x1243ee87bd035a 0x68c05787e504b2 0x34520d6c79105a6 0x1a541ca85550aa6) (w 0x18a4420887f0c82 0x1a7c5308c16837b 0x6ac27784f70aaa 0x6b429381bd0476)) (q (w 0xd1c38982d309b2 0x68c10780190696 0x1f8c0f58181030a 0x2bc3f282590216) (w 0x1eec10c80c90b56 0xb443c887370fbe 0x4343d387dd0092 0x32c09981ae8033)))) (q (q (q (w 0x55c186803901fe 0x343412640af81c6 0x117443e8303037e 0x21469481530232) (w 0x318a064c0e30f7a 0x2254546410b89f2 0x1f9c5178b1f0e72 0x42c29c859d09f2)) (q (w 0x1fa402487bd0fc2 0x178452185948217 0x42c0d1853b1512 0x32405780e30f7a) (w 0x257c199410b8092 0x1cc0d581530212 0x55e0f588610476 0x55a0c0c9471439))) (q (q (w 0xf5a0abc8af0bf2 0x185c50d87e507b6 0x149c33e85e50302 0x145c28a859d030e) (w 0x1ef43f0865d0d16 0x286c50283ce830b 0x60415881090a7e 0x9641c587e50662)) (q (w 0x6142fc815704a2 0x42c3f181eb07fa 0x1e443de87e10fd2 0x3243ae80af01c6) (w 0x1bc40b486cf0fb6 0x5540b0871302ce 0x1732085c7dd0092 0x6161888505092a))))) (q (q (q (q (w 0x286c5448d470bc5 0x1ef43f081bb030a 0x55c34f41ad8092 0x23b429389ab04b2) (w 0x286c4c585e509ee 0x6b43f184d9030a 0x42c18886b705ce 0x38c05780c90eba)) (q (w 0x5a438986f10d9e 0x640aa816102ce 0x1243c887bd0fc2 0x6608687a70fba) (w 0x2be15f82c505c5 0x305a064c3fd1291 0x34e4170410b8366 0x158a0d6c2bf033e))) (q (q (w 0x340439c41bd917e 0x64180830714be 0x9ec52f41c98092 0x640e483a1074a) (w 0x95c03b823c8393 0x86612b897683d3 0x209a12ac7b50ed2 0xa84149c59f0b46)) (q (w 0x52442d82d385ca 0x20ac25887f685af 0xbde427823c85c3 0x19ec32488af0726) (w 0x329c0f88c9685f7 0xd1e0fe8a468657 0x1eda1c5c59f0fed 0x24544e043d78b3e)))) (q (q (q (w 0x1b740aa816b0d7e 0xfae2cf86da87d3 0x1c006818905d1 0x103664b81a90022) (w 0xf5a208c59f18f1 0x2b8433d86491236 0x24542088bb10036 0x5540a5816b028e)) (q (w 0x216c181830d05d6 0x121c1f4442b85ae 0xbac21586db0d92 0x8941c342d785ae) (w 0xd021f4c33f0686 0x1106119842b8452 0xb5e45e817105ad 0x110e2d1808f0c59))) (q (q (w 0x11761a0804f0285 0x1e12247c4d70835 0x6f227cc5a70b46 0x15fc4fe44fb8a16) (w 0x73412e88ba8a03 0x1ac44c683930576 0x267433d86710c92 0x1df42d5858d0f06)) (q (w 0x1c241ac84b90e52 0xb5c07681550b4e 0x12e438a42bb82d6 0x8ac5f84515929a) (w 0xaec45a452b8466 0xb9407c863a8577 0x3e618882a107d2 0x1c7a298c58d1041)))))) (q (q (q (q (q (w 0x15b61ac85538b46 0x1b64130889f143d 0x14542d187f50a62 0x51c07c856d02aa) (w 0x1fc0fe88f68a2b 0x14560b885148adb 0x51c07c85a31051 0xb5c0b582bb0a2a)) (q (w 0x236228ac8ab0577 0x3e446c456f8542 0xaec16b816b028e 0x9c4ba42bb8a2a) (w 0x16a615d88da8a2b 0xa842dbc5a31005 0x51c07c85b68b73 0xaec2d482d702d6))) (q (q (w 0x132c24386da81f3 0x30ec55242bb95c2 0x30e455242d78e42 0xaec16b84b91056) (w 0x16de27f87828b53 0x1b5a27dc27d09f5 0x25ba2dfc43d0876 0x32522f3c8590446)) (q (w 0x3e22f8cd2b191e 0x141c27940f982e6 0x18662d386c48c2f 0xaac2c2846f0b91) (w 0x89c0a180b701ae 0x10a428f46258346 0x50c104805100e2 0x16142b880d708ba)))) (q (q (q (w 0x146152829d0682 0x12640a183c300e1 0x17342e3846d01ae 0x171a33fc1fd183a) (w 0x1a9433f80510a0e 0xd04485829d054a 0x166424c85c880a3 0x50c03883c30792)) (q (w 0xaae155800b016e 0x171c03883f31869 0xb0c22e81430b92 0x189402882ab0582) (w 0xef453340518682 0x16144ea85bd0932 0x169c3c140718ae2 0x142c4178ab10557))) (q (q (w 0xe642e3848309ee 0x13e2160c01b02aa 0x1a944a182c100e2 0xcd430c814b1216) (w 0x52c028836506d2 0x22b2028c0f9028e 0x2f1433d86491236 0x169c37340718036)) (q (w 0x1c41ccc4890583 0x76c12680718c32 0xbac15e832103aa 0x11ac1f9849888bb) (w 0x85230cc5c90b8e 0x2dc43c08257087a 0x1a9210ac5a7115a 0x1af2312c1f1183a))))) (q (q (q (q (w 0x85436486c505e2 0x1734312801b00e2 0x109420c84990a3e 0x166425f85710786) (w 0x79c30c84710586 0x242c02881390682 0x51c0a5815508ba 0x994125405181f2)) (q (w 0x218a09cc1f100e3 0x11b455f8499077a 0x30740da85cd0b8e 0x4e448586a504d6) (w 0x8560e1824e836b 0x14642d816d00a1 0x1e0409c8a3716fd 0x1ac412c89550036))) (q (q (w 0x163433882510f06 0x12241ac84cb14ba 0x1b9c3c48709053a 0x169c45684f90efe) (w 0x24540a5817f02aa 0x14642d805101f2 0x6d222ec2791325 0x1a920dac2950ada)) (q (w 0x11b465a456d861e 0x166627f88370b9a 0x16644c982eb1455 0x133c21a843b1042) (w 0x189615086410cde 0x95c03b82f704a9 0x5b43fa86d90962 0x6c3128841028e)))) (q (q (q (w 0x168c41488d902aa 0x76c59c42558542 0x51c0a4824d0656 0x304412a81c10296) (w 0x309402882a10b46 0x2ec42b6425581f2 0x6d66128295036a 0x29741ac82590a61)) (q (w 0x6c60888290e3e 0x24540da85a311b2 0x9540bf814b028e 0x14415080f902aa) (w 0x9ac0d9824c82ff 0x9562ce8814836b 0x144150817f0525 0x6a40068cd080a3))) (q (q (w 0x164418b85c882ff 0x16845a38bc885ef 0x23844c08c948657 0x14fc2f245318b06) (w 0x1ed22b6ca1b079e 0x1896227845310ee 0x155233fc1d314b1 0x9fc35245f58bea)) (q (w 0xbac48d468184f2 0x208c299881c8d13 0xc34181840c8d2f 0xec40e346ad85ca) (w 0x1b0419e46b38012 0x142c13f85628d83 0x20ee4088ce88ecb 0x212664a817f0a41))))))) (q (q (q (q (q (q (w 0x1a92215c36b0855 0x213e273829d1aa2 0x13e242cc0770db1 0x13e2439c42b109e) (w 0x86244cc36b1792 0x1b1424e8aa70906 0xd1425588ad0b4e 0x8665f98bc913b6)) (q (w 0x13e244fcb4b0cf5 0x6c43988990432 0xe4c2ab87b28433 0x19ec33a86491226) (w 0x142c2df882f099e 0x260418f84830b8e 0x139c29385db02fe 0x2322439c3450036))) (q (q (w 0x244c2df882f0726 0x19d427b850b0c92 0x3f426585c70cf6 0x14c464a84ab0906) (w 0x5542c188e113b6 0xdac43984f90036 0xcfc6638343068a 0x51c07c81550432)) (q (w 0x16ba07ec8db02e2 0x1db4111858f10ca 0x8661b5842b0682 0x1d92298c36b1919) (w 0x12cc16b45af9a92 0x300442942bb8576 0x216a16bc2590876 0x9644cd40fd81fa)))) (q (q (q (w 0x15644e484ce90cb 0x1914323891310fe 0x21ce12c843b0726 0xb8a44cc5a31041) (w 0x1c00688ab8312 0x20bc44f84ce917f 0x120c24a8cd70b7e 0x6c0e981d90b9a)) (q (w 0x1332464c1ab0622 0x8642df882f113e 0x163c25584c1077e 0x325c21588710bca) (w 0x6c1a081e71192 0x8660d583111216 0xe4c11f80770d91 0x133c33d8649115e))) (q (q (w 0x125466b85bf105e 0x74c0ec85cd0906 0x8641a2836b0d4a 0xa54188890b0036) (w 0xb9417385b90356 0x5ac0a3814902e2 0x3f407c81550622 0xa842158cae8433)) (q (w 0xefe463833f0d4a 0xf2c1e684c1114d 0x10ae1b583be879b 0xb4c1868303081a) (w 0x5ac0a38149079a 0x3e610c80fd01f2 0x267207ec19d0855 0x2ed210cc8650cee))))) (q (q (q (q (w 0x12c436842d38876 0x11d4480442b8dba 0x1c741ac88248cef 0x26744408852913f) (w 0x23261b28a249103 0x6c2df882f08c5 0x12cc17d84cc88c7 0x5ac0a387130fb6)) (q (w 0x1b3c21e807704ae 0x6c07c81550f4e 0x130207cc0f90fba 0x14c42388565088e) (w 0xbee13c876d0a82 0x133207cc17101f1 0x6ac46a482f8956 0x173246ac2e70966))) (q (q (w 0x2526241894789fe 0x1ab464b830d1979 0x253e64b86ac9297 0x1c2c3cd83590b19) (w 0x169c3b7495f8f42 0x10f412b82ae92c7 0x169c3bc86c50e12 0x644b1801b02d6)) (q (w 0x3e400c88db01f2 0x25c615889ac92d7 0x25ae456817112d5 0x52438588d50f25) (w 0x1dc46ac15502d6 0x6c3638257087a 0x25e607c896b0622 0xd4c1ab81cb1175)))) (q (q (q (w 0x191c1c98395047e 0x21cc4af41cb8c52 0x1c2c3d084b906b2 0xd5e0b8897886a7) (w 0x1b6225cc311128d 0x20f245dc5a31a82 0x160c35b8493076e 0x23ea35bc90b0c2a)) (q (w 0x13dc558495f9a82 0x18542ae848312f3 0x13342ea8c3892fb 0x1724358887f0afe) (w 0xe4c24186430c8e 0x5ac48a88f912ee 0x24544e2498782aa 0x254412b86dd02d6))) (q (q (w 0xc440b88155130e 0x265e1bd8c8c930f 0xd2c35f897d0aa5 0xabc38e497d90e6) (w 0x1c762df897d0fe6 0x1b424afc5a312bd 0xcbc03b86bf021e 0x19044208633047e)) (q (w 0x257e38e895f0726 0x257c4a882571175 0xb9c17281ab051e 0x261c0aa816b0292) (w 0x644b583570622 0xd5e0b880f90036 0x18d611f8635065d 0x6ac147825700ee)))))) (q (q (q (q (q (w 0xb94369834b021e 0x5c438b87ed05ce 0xd5c3ca816b0292 0x25ac07c801b0622) (w 0x22ee0dd8c1686af 0x1a221aac48706a9 0x1dc33d88d50c92 0x1b1c15d8257087a)) (q (w 0x5540b581710f26 0x1afc1aa86d08577 0xabc39043558db6 0x10f42cf82af8fee) (w 0xd5c15d816b06aa 0x3e400d801912d6 0x5c41f542bb82e2 0x6400d82bb04ae))) (q (q (w 0xd5c45e835701f2 0xd560e985628577 0x10c41abc47b1a89 0x133433788e5111e) (w 0x1b24259843d00ee 0x5ac0b8870d0f52 0x1eac00c801b02aa 0x3e607c82bb0f16)) (q (w 0x28544ed88bb1091 0xb9a15dc5331512 0xe540d5868985d6 0x23440c748d5847e) (w 0x25ae15080291a56 0x160c30a8aff19f9 0xedc1d884ec92fb 0x266e14e86c0930f)))) (q (q (q (w 0x4ec2e4842714d1 0xc5c1b288c9027e 0xcc0514427819e 0x2c5c0fb82230316) (w 0x23261b4806d0682 0x1ef43f084270e72 0x1854249832a884f 0x12544d68abe934b)) (q (w 0x26ae27f88370b9a 0xa84014818f1a55 0x27060fb83409373 0x227a4e4c06d0281) (w 0x14824eec39110a6 0x24024f1c44103f2 0x240608280ff08de 0x1caa4fec3691381))) (q (q (w 0x2400780130b4e 0xcfc5248862940b 0x1c0088ce4943b 0xb9c00f8900944b) (w 0x30a2480c0e513de 0x30b42e44a27992a 0x28ae60f8a690076 0x28aa508c2791421)) (q (w 0x4ec67b806f0782 0x2fb2037c0cf062e 0x2d425e8a1b14d2 0x1b41bd81a50196) (w 0x27261bd89c89457 0x29a41e785090b99 0x1ace1db86b28a13 0xf3a517c0cf01fd))))) (q (q (q (q (w 0x29a42e4858f030a 0x2a4a51fc3111216 0x305a25ec37b097a 0x291e2e6861503b2) (w 0x4fa45fc6a5117d 0x22aa527c0cf06f2 0x124c4a348ab831a 0x294e188890b0c1e)) (q (w 0x294e52984ff0379 0x3212530c54117e1 0x19c0514a63801e 0x24d649a881c94cb) (w 0x2f2217dc88305f5 0x1b4a441c53b06f6 0x96412b8801124e 0x2a0e3e287fd04a2))) (q (q (w 0x32fa529c31114a5 0x7542774a8989ae 0x299c54f4a8d83c2 0x430181149527) (w 0x4ec07b8aa68003 0x60588000822b 0x2a9c03380f70275 0xd0446484270412)) (q (w 0x1ef45e8811b035e 0xd6431083928163 0x33e4058871302c2 0x21f2213c4b10fc6) (w 0x46c52481af01c2 0x190c280805a8c07 0xd641c98cf9082a 0x109c301871302c2)))) (q (q (q (w 0x12c42d380770d9e 0x1faa213c07317a2 0x1a92213c4270b4e 0x309c0fb8067022a) (w 0xcfc1a0815300de 0x1984251406f8236 0x29741ac84770726 0xff4037870902c2)) (q (w 0x4563c484b10efe 0x46c5248c2702a5 0x21fc4ce87828a03 0xe4c27c86471542) (w 0x58452e83590906 0x4543c085010e12 0x1e2403b84b10d8a 0x45603984270eee))) (q (q (w 0x454213c9630031 0x21745b880f90036 0x79c21e8888822b 0x2c41a086cf0c07) (w 0x342c3f240b18236 0xd641c9858d0c82 0xff4058871302c2 0x12c42d38cf90fc6)) (q (w 0x54c0708a1c8163 0x58444646218236 0x16c2bf86210e26 0x169c67c84150f7a) (w 0x23b2058c4b10162 0x1b3c2798169143e 0x218c0d78025004e 0x169c67c87bd162e)))))))) (q (q (q (q (q (q (q (w 0x15411e862910fe 0x54419f834103ce 0x1b12058c0b1029e 0x46c03783410c06) (w 0x11e4664406f8efe 0x1c240b08a5d0396 0x1df42d580ed00de 0xd64311406f8e52)) (q (w 0x2b7438481e702c2 0xfe41fe87810a02 0x2f02037c4f900de 0x20426b86c5087a) (w 0x13e458b872b169e 0x15411e86290cb6 0x1bc0a7834103ce 0x6c42e80b10eee))) (q (q (w 0x1be08a8b7101f2 0x1bc058c8b50fd5 0x156c2e2406f884e 0x213c2a28d0514d2) (w 0x231c2c18bc91752 0x5a435f411597a2 0x45423181cb82c2 0x269419582eb0782)) (q (w 0x213c3b684410236 0x160c07c8bd11752 0x4562d084ab1792 0x53c19f8441109d) (w 0x18b208acbc9022a 0x33e2231c0090026 0x146c6304501822a 0x2172301c5e10bc6)))) (q (q (q (w 0x45427c45018a02 0x109c42e85010eee 0x270465e406f80de 0x242c48784430246) (w 0x662221c0e30622 0x1ef465e808f170a 0x243c071896b0886 0x662221c3111216)) (q (w 0x23443608121038a 0xa843278969067e 0xbb614982ec8a03 0x34ac310c1c5031d) (w 0x25a419f88d10242 0x110c176877d8542 0x5841a9484f81c6 0x115414443538e16))) (q (q (w 0x12fc212841f0096 0x5040a989a301a2 0x22fc03581190276 0x1e5c4fb82990e5a) (w 0x38c17381bb05ca 0x1156188808f14c6 0xd4c22a85a30f39 0x6407c801b0622)) (q (w 0x213c462806f109e 0x1adc4d2445580de 0x231418885a30f3a 0x213c00c8455111b) (w 0x24ec0a9445580de 0x23c4fb872d0232 0x168c1a9879d09ae 0x223446280e30622))))) (q (q (q (q (w 0x1bc427801908aa 0x1aea037c0f90036 0x21921a9c5290876 0x161c2e444558d2a) (w 0x14d44f046bb862e 0x1e0c2d387e4909f 0xedc61448b584b2 0x34fc36748c9924e)) (q (w 0x13e24b1c5a719f2 0x258c3bb86c51192 0x94445a8c4f1806 0x33e43c148c984ae) (w 0x1b3c2d78c28934b 0x13644d284f90f7a 0x96446488c7022a 0x1e6a08ac01b04ae))) (q (q (w 0x94408a876f12c6 0x6c037825704b2 0x13fc4b8411590ba 0x9444b184f90d8a) (w 0x1dda2d7c8b504ae 0x94445a85af12c6 0xa7435245af84ae 0x140c61884690a6e)) (q (w 0xac41e789ad09ae 0x2172464c84f189e 0x45400d806f0b5e 0x1f943be8898822b) (w 0x16be07182590f36 0x38c188859905c9 0x25c6071877d05da 0x1b1c4628c4f14a5)))) (q (q (q (w 0x95c12889710f1e 0x6c03781150b5e 0x172423a81028f1f 0x14261888a690a12) (w 0xb9c0c48123035d 0x1ab418681b9053e 0x1ef436782fb129e 0xa4a0d7cc4f01c6)) (q (w 0x9443be81af0886 0x620d7c0e304ae 0x1e3c2d781af111a 0x3e400d806f022a) (w 0x45664a8b0e80df 0x4520d7c3650e71 0x41a08ac17f001a 0x17ac3c0429381a2))) (q (q (w 0x169c3c188e30876 0x17ac52a42fb89f2 0x1f943bb843b19f2 0xd14119822505f6) (w 0x17ac4d687808887 0x141c553843b092a 0x13e42d38783093a 0x12544d645af90ba)) (q (w 0x17ac3f18507154e 0x1ddc39c843b19f2 0x16be42e85af0fca 0x297438485a70e25) (w 0xc5c16585c90906 0x12c422185af06ca 0x2aa221c85d068a 0x26ac49484210852)))))) (q (q (q (q (q (w 0xc7c3b2803904fe 0x1c243628365093a 0xd941ee40ab8a56 0x169c4b187130d9e) (w 0x16340b081690156 0x2ae058885d068a 0x12c405588b50885 0x3e400d8b710162)) (q (w 0x3362055c42700de 0x192a1eec50b063e 0x110e00680070022 0x169c67c8d510e71) (w 0x12746a884f88b1b 0xd9c1b5858d0eee 0x1bc055842710ba 0x25444d1863e8157))) (q (q (w 0x154e2a98712884f 0x5844508259084d 0x32f42cc83690aa6 0xcdc0a98073004a) (w 0xb9c17281ab0542 0xd14188890f1216 0x48c0c4458d81c6 0x25a41f481c50242)) (q (w 0xda417682a10c9e 0x1634479894b0346 0x252a2c6c01b01c6 0xdb41b580e3079a) (w 0x2ac03780f90b1a 0x166608c89a28b1b 0x5840b4870b0d8e 0x1a94295879b10e6)))) (q (q (q (w 0xb943968c490376 0x1e744fb808f05ce 0x6446285a30622 0x2ac2c6879701c6) (w 0x1be00d806f068a 0x18fa055c52708a9 0x115600680070022 0x163618b831f144d)) (q (w 0x1ab64d584ff18d9 0x1cb640f84b10fe1 0xdfe1bf82310279 0x1d96290822518c5) (w 0x15dc2bc80c510dd 0x28a4238886a8f1f 0x249a238c5e10bca 0x169c27c86c50d66))) (q (q (w 0x14ac35246b3989e 0x38c18882e5057e 0xf761ee8c4f0d66 0x27dc2e18aff0aed) (w 0xc442c1855d0c2a 0x1e0c41085c381c6 0x118c35b832a8f2f 0x14fc51f83c1001e)) (q (w 0xf74359831117e2 0xcae2d185a70f2e 0x17dc1eec10f0e41 0x31a231c4ab0976) (w 0x194c068828f08b2 0x268c390832d0102 0x42408785f902a6 0x149c064893f0d16))))) (q (q (q (q (w 0x7ac2c484630bbe 0x12ec39040c787fa 0x3461a2834b0bc6 0x207434b8a430d31) (w 0x162406887f7018e 0x38c15888ef079e 0xbb43ea88230db6 0x167c195885d11e6)) (q (w 0x31e12b825904a2 0x13fc54f897509d9 0xbca068c4d91206 0x23c41b85cd12ea) (w 0xb9406882f389fe 0x26fa231c0e30622 0x1a5e1db800f0766 0x1a5c284853517e1))) (q (q (w 0x313c35980e308c6 0x112c210823688c7 0x3408c80a70702 0xa6403e8059009a) (w 0xb9431f842710be 0x27dc0c2808f05ce 0x1e0c41080e30622 0x169c2318951101a)) (q (w 0x95c12c82510b46 0x1bc1948019018e 0x194a1c0c0f90036 0x268c3908081042e) (w 0x17dc084810f02a6 0x38c3fb81eb07fa 0xa6429b8114842f 0x135c5ff8c31135e)))) (q (q (q (w 0x12c410b881d109e 0x208c36d80e3069a 0x1aa447982ed0fee 0x9442cf838110ba) (w 0x64063825704b2 0x3e400d806f0652 0x1634295876c818f 0x13e42db85830aba)) (q (w 0x3421c0c5510b4e 0x1b62213c3111a82 0xcac6328727088e 0x142429985510b46) (w 0xc4448584270d2e 0x286c15d432b81c6 0xcac046816912be 0x109c34b85090786))) (q (q (w 0xb9c17281ab051e 0xe0407183111216 0x2d0434a42bb8652 0x13dc2498559107a) (w 0xcae2c1855d0c2a 0x145c5e486830155 0x1e3c0c884d3068a 0x7ac1fe832b05d6)) (q (w 0x160c116843b0f02 0x13e43bc87290ee6 0x2ae2d185a70652 0x55c27b869f0ab1) (w 0xcae26c881b09da 0x21240b08a2b0aa5 0xd146248873055a 0x28fc29c82e51216))))))) (q (q (q (q (q (q (w 0xe0618882e70376 0x12ac50d88850aa5 0x28fc29c83810bca 0xc440c2890b0652) (w 0xf6419587d10876 0x1b6448181850876 0x15da195c0e30652 0x157430a8aff09d6)) (q (w 0xab21c0c58313ee 0x1c7407f80cf0196 0x6ec0468169007e 0xe04481832b030a) (w 0x38c18882e705ca 0xca415d87970156 0x20da055c5a30b4e 0x127418b82ad8b0e))) (q (q (w 0x1b14359827904fe 0x13e42d389c502d2 0x244c5668a588577 0x17542d786b5033a) (w 0x135c02d857f0b0e 0x1e0c21d85eb0f02 0x1de41a684b10576 0xaee2d380b109f2)) (q (w 0xc4407186ad01a1 0xc44172832905e6 0x12c41c640d181c6 0x20a43fa8821069a) (w 0x124c275883c85e7 0xf3a195c5c90b8e 0x1f6440f83818836 0x176411d834d03ce)))) (q (q (q (w 0x1a7c34a88af02ae 0x1664562863e871b 0x40c01f8677071a 0x13b427b85bd020a) (w 0x27dc19585710b0a 0x23c0dd83d905e6 0x6ac14780d1030a 0xc4448582e705ca)) (q (w 0x168c05582bb01c6 0xabc21a80a6807f 0x1f4034859904f2 0x50443f82908157) (w 0x1ac08c837b0c52 0x10f403b82af047e 0x22fc05586db02d2 0x6ac0dd82990ca6))) (q (q (w 0xb9c172808f13ee 0xaba055c0e30faa 0x1594238843506f6 0x15043ea827911de) (w 0xdec43f82b681a3 0x10f448d82af0c8e 0x150406886db02d2 0xbac186830318ee)) (q (w 0x149c10c40ab8156 0x5040b4804b0956 0xdec36d828902a6 0x22fc2cc806b0232) (w 0x27dc0dd82990ca6 0x1f5417382e5011e 0x28a025c82301c6 0x17840408033045e))))) (q (q (q (q (w 0x317415185710ca6 0x4ea068c0e305d2 0x71432981170196 0x1b6c036859901a2) (w 0x31dc1bd82d702d2 0x12c175830d0606 0x2ac411843b055e 0x38c2cf82ed11e6)) (q (w 0x64063803f10ba 0x3e400d806f0652 0x101420b8a008097 0x135c58789bf040a) (w 0x1b6c2cc8217103a 0x64c0b081690e42 0x204c3e983290aa2 0x1fdc258834d01c6))) (q (q (w 0x10644b385f68157 0x89c4f483f9080a 0x2ffc4df81e7040a 0x20742cc84d7161e) (w 0x2be415785eb0db6 0x12c405588230876 0x38c02586a9069a 0xfc42e82ed0fee)) (q (w 0x167c2d180f90036 0x31c03783290032 0x12e08985ee807f 0x1be28f84190bc9) (w 0x1ba055c4ff1525 0x170c401406f8eca 0x22f42d385a30ef6 0x1b4a063c03f0fba)))) (q (q (q (w 0x200427b85991a4e 0x1754055898b122a 0x15fc2b886950d5e 0x6340d5832b0bb2) (w 0x27dc04782e7051e 0xc440c28a8305ca 0x168c3bd880301c6 0x201c1a688bd0b4e)) (q (w 0x1f743e280f9018e 0x1782063c03f0ec2 0x79c293833d0ae2 0x134c26c85170a22) (w 0x3e601f88dc81a3 0x38c18885b905c9 0x3e445e87dd0f2a 0x12a01fc03f018e))) (q (q (w 0x1bc618404b8222 0x10dc21c845080df 0x10b4251807900f6 0xfc45640c78866) (w 0x159413c86c881f3 0x171a0c9c435087a 0x299c50642178b0e 0xabe655878a8523)) (q (w 0xcaa15bc03f11b1 0x38c17382b70b06 0x1c1a15dc0f90622 0x114c27b84a31406) (w 0x2ac3d987a70522 0xff43d287b509b2 0xfc3d584b10f62 0x1ecc27b835285af)))))) (q (q (q (q (q (w 0x15fc2b880ab0522 0x38c17282e70656 0x1eac25883110f4a 0xaec3dc82d70f52) (w 0xfc3d880f90f52 0x7ec2c283808157 0x2e7c39881150656 0x135c54489f713ae)) (q (w 0xc440478185056e 0xfc3d787a501f2 0x167c3d3408f8156 0x23c07cc7b70157) (w 0x15040c9403f807e 0x1ba047c43b0f66 0x21d45c68bad0a76 0x88c0bf406f89ae))) (q (q (w 0x32420c9c1df030b 0xd7c0bf429186ea 0x2df215bc33f0686 0x26541d2822b04f6) (w 0x165a15dc1791a42 0xc7418984d51922 0xd8c2e783a30742 0xbce27c8cdc85af)) (q (w 0xbce1798cf90f09 0xc3635280111a55 0xc4e1ba83711929 0xe842498507107a) (w 0xc7430a85830aba 0xf1406c432b82e6 0x74c27983d912ea 0xc4c01b81dd03be)))) (q (q (q (w 0x5cc1d083a506e2 0xfc195885c81b3 0x156436b431385e6 0x77c0e984ee8657) (w 0x31e21a9c319074a 0x1b021c0c37506e2 0x266c13e82770d4a 0xafc2bc438d84ee)) (q (w 0x9dc13e8a270b0e 0x109c1568c94884f 0x29ac1d0827d04ee 0xb2c2bc4427863a) (w 0x245c3fb4451857e 0x1e7c40e882b0e42 0xfc213885c88c7 0x14ac1cf442785e6))) (q (q (w 0x5cc213447184ee 0xa9c6954427807e 0x2c0458d2889ab 0x9ec26a808b800a) (w 0x29ac115890b061a 0x1356690831d0742 0xac07f813302a5 0x125427983d9004e)) (q (w 0x2a9c28381dd03a6 0x29ac11584d5192a 0xbcc690831d0742 0x2c7417d4133807e) (w 0x4cc02480b10b4e 0x1524103834504a2 0xc741d08a6b0456 0x4ce1898427007e))))) (q (q (q (q (w 0x81e22d8aff0525 0x2062099c13310b9 0x4ca149c79b03d6 0x1d12099c03f02e6) (w 0xf2c27282fb889a 0x32541864313878e 0x313c4548413061b 0x69c1ae838c8797)) (q (w 0xc3464a8b80871b 0xf2c13e838d084f 0x1a94669438d9416 0x11361ae8b148797) (w 0xe8c209835f084d 0x324c5374427889a 0xc3401b81df03a6 0x242c59583a106be))) (q (q (w 0x109e213844d063a 0x4cc179803f10ba 0x13562b88a668267 0x4ca284c69f12ad) (w 0x2c52099c03f02e6 0x1dc428453986e2 0x23722bcc6d316ce 0x38c17241338266)) (q (w 0xb9a2c6c32d051e 0x8ec0d5859981c6 0x7ac2c686370c4e 0xd1429c866d16fa) (w 0xe9412883a106ea 0x74c2cc45398612 0xc241d285390b1b 0x6a400888be8b5f)))) (q (q (q (w 0x162c34e85e28b73 0x23cc2dc45bd85da 0x16ba2dec5bd0b87 0xfc00d813302e6) (w 0x17660dd85b88b5f 0x17be0cf81a3050d 0x103a31fc82f0bc9 0x13ac228440f82fa)) (q (w 0x313c5ca85b9015e 0xb8c275859a8cef 0xc240b983a48d2f 0x1a7601f81330d33) (w 0xe6c0d6c0e30359 0x16bc20783130b72 0xc2434e827d04ee 0x20da1cdc03f0266))) (q (q (w 0x5cc1d0469d8586 0xfc09983090736 0x2d5c21d85088737 0x19b43a881eb101a) (w 0x2c4c69082bb0b72 0x9441d0822b068a 0xaee184817d074a 0xaec1c280e31891)) (q (w 0x5f41d083a50456 0xfc09983090036 0x282215dc39b0b5e 0xb9a284c3a50b1a) (w 0x5cc284458d83a6 0xe6c15d85098612 0x103215dc03f0266 0x282c16b827d0626))))))))) (q (q (q (q (q (q (q (q (w 0x38c1c6844d074a 0x4cc184840f02e6 0x136a16bc2bb007e 0xb9419b8ca91366) (w 0x14241d083a51202 0x267c487817301c6 0xaec16b83378612 0x2c4215dc03f0266)) (q (w 0xe94115827d035a 0xc2420781730742 0x15ac40141ad807e 0x1ae430d83e10ba6) (w 0x201c5ab85290d16 0x2c4429c8345057e 0x5f458982750742 0x1a6412881eb0612))) (q (q (w 0xfc28487ff0f2a 0x6c09981ad1002 0xaec0d683370576 0x452099c03f0266) (w 0x8ac4d08371079a 0x1d920d6c3a50742 0xaee08a8c9509ce 0x6b44d080d906a5)) (q (w 0x114206cc03f0266 0x6b602484f909ae 0x81c15388e909f1 0xaec58981dd0116) (w 0x4cc02481ad070a 0xfc1d283a10456 0x139c0bf408b81b2 0x36664a876518e6)))) (q (q (q (w 0x22e01f81730115 0x325408a84e718c5 0x77618e885c835b 0x312a045c03f0116) (w 0x113408ac115192a 0xd7c1d0420782e6 0x4cc103c173040e 0xfc0ee808b007e)) (q (w 0x124c2138a86854f 0x104c0ef8a6f0b8e 0x5cc18c83a106c6 0xfc04582a710ba) (w 0x5f60be8b128117 0xaea153c8d3099d 0xe84172822b057e 0xc240b980e3074a))) (q (q (w 0xcde26b82ec85af 0xfc04582d70265 0x22c1848133040e 0x9f42844133807e) (w 0xb8a103c17d0826 0x81c09942d78376 0x36201fc03f0116 0x162c5e6408b86e6)) (q (w 0xd7c68040d98346 0xdd41b885b88267 0x1bf40b387b2840f 0x160c30c85a086a7) (w 0xe6e1bc8b8c871b 0x9d413d830118f1 0xf860bd83a30742 0x4400680070e75))))) (q (q (q (q (w 0x141c2ae8c16881b 0x28c4103440f8376 0xe042cf82ee8827 0x1152177c413060e) (w 0x167c3804413901a 0x11562cf8822884f 0x72227cc2a105d9 0x167c39c45098b3e)) (q (w 0x5ec680453998f2 0x10363f7840c8ad7 0x15ac2a082771271 0x18fa2d7c377097a) (w 0x16bc31fc22f0b7e 0x124435e469986ee 0x132c266843d0db6 0xa4c35085588d5b))) (q (q (w 0x32ac1e883f90a26 0x17842ca8431085e 0x15ac2d7822f0b7e 0x19d4489866f11ca) (w 0x79c11f81ab06ee 0x19ec4578251047a 0x167c36746a18a72 0xddc2b586b38db6)) (q (w 0xc2c35080770a72 0xddc0b789b50746 0x96c29d805c8d6f 0x1b3c3f287e30fce) (w 0x1ae42898cea8d73 0xdd42ce859f0fc6 0x239421783fd07f2 0x1e7c1ab87e88d73)))) (q (q (q (w 0x10c444786b90e42 0x165c1d1435791ca 0x32c40a681470efa 0x22bc3378357077e) (w 0xd5e1ba86b70cf6 0x9dc6488bdf0bc9 0x1ae61ba85410eda 0xd5c36bc38b0fb5)) (q (w 0xd5e35b830b0d72 0x16fa38ec27519d5 0x1adc18583570d72 0x18f21abc3750e3a) (w 0xe841cf814904a2 0x22bc1ba83570c7b 0x168c5ba43578cf6 0x1cee39c830d0022))) (q (q (w 0xc2c1c685a30db1 0x1c7403b86cf07d6 0xf3439d837506ae 0xd5e11c803f0d6e) (w 0x1c740b786990745 0x16fc26743eb86ea 0x1ade24686b90d33 0xc2c07d863f14ad)) (q (w 0xdd438e83eb0d6e 0x1d8c18682ec81f7 0x10ec2558413114e 0x1ce424484cf0996) (w 0xfc1ab80fb199a 0x1d8c2de40fb8472 0x30fc1d081750bde 0x3ec0d1830106e2)))))) (q (q (q (q (q (w 0x5fc66d40fb8472 0x16321abc8c7192e 0xc1c1d0839f0292 0x16364b9832e87d7) (w 0x167c1ee45bd8f22 0xf7633d85f9065e 0xe2a31fca89131d 0xa3c2de863f07ba)) (q (w 0xe940e982e3182e 0x67c177814901d2 0xd1418389b50342 0x17e407d83eb06c6) (w 0x5d44d842ef8cf6 0x3ec18382ef0717 0x10f462f8c3a85df 0x26d417786ad099e))) (q (q (w 0xfc07d83070716 0xd8c0cf840f0472 0xbbe07d830707d6 0xbbc2418a470919) (w 0x67c18383eb06c6 0x3ee11c803f01f6 0xc2c35080770d65 0x59436742ef8602)) (q (w 0x279c44d463f8de2 0x2892350c2870b7e 0x33340b286ad8daa 0xc0417786a10b5e) (w 0x8e401f830b091a 0xbbe0aa83770746 0xc2c177850907c1 0xbbe07d815506ee)))) (q (q (q (w 0xddc177811b077d 0x1afa177c30b0602 0xefe67086df02ca 0xf86666815b0885) (w 0xf84221c3750e39 0xc0417783cd077e 0xbbe07d8239007e 0x26d41d083cd040d)) (q (w 0x81e07d815505de 0xc1c4da838b077d 0x8e401f80fb040e 0x1ec403788d881f7) (w 0x19bc472842f07fa 0x1ea403b843d099e 0x8e401f86eb0912 0x1ec2037c0fb0f4e))) (q (q (w 0x2f24293853b0192 0x19bc103c68311b2 0x2dc06b42ef899e 0x272409d833f0976) (w 0x1b4177878b0236 0x1ea45c68327011e 0x8e401f86eb0912 0xf5a284c16d0f4e)) (q (w 0x1e9c28485af860a 0x1be07d806f0d92 0x1bc1cdc37b0735 0x15bc19f406f81f6) (w 0xbbc43882ae8a13 0x2e34193808f0b06 0xfc375848911b2 0x3ec11c87a90f4e))))) (q (q (q (q (w 0x109422c84c0855f 0xaf42f18ba90af6 0x236415782c704be 0x1892157c0fb00de) (w 0x351419782ef851e 0xc9c1b5878b021e 0xabc1a282c5171a 0x19ec33785f9111e)) (q (w 0x1bc38684b30996 0xfc37584890f52 0x1be07d87a70472 0x51405a858f01ad) (w 0x46c28440b58bc6 0x132433782070f16 0x23c03680b50956 0x12243d48b8d064e))) (q (q (w 0x56c38681550f4e 0x1bac03781650d92 0x16bc07d8239007e 0x1c341cd80fb0f4e) (w 0x3ec375806f02b6 0xf5a037c239007e 0x2d63d388d9071a 0x129419782ef0f6d)) (q (w 0x43c2fc888f0b3e 0x1e2c33d866f0966 0xdec1b584cf0e1a 0x2362047c345011e) (w 0x12cc087899913e6 0xafc165870d0f16 0x23c5c6837906ce 0xe6c386408f8f4e)))) (q (q (q (w 0x1bc05a808f02b6 0xfc37584890f52 0x1be07d87a70472 0x3ec3d3830f07ad) (w 0x25f4207408f80de 0x23644fb859f0f6e 0x1bc047819f0f4e 0x27dc4b5406f81f6)) (q (w 0x2b7411488c0811f 0x3ee2d186fe816b 0x51638184890fd5 0x81e13a82810825) (w 0xabe36f8ad10df9 0x12243f289151339 0x20ea157c145055e 0x31e443382ef8b3a))) (q (q (w 0x5ec5e3438d992a 0x5ec1d2439b84f6 0x294456043d784f6 0xc1c0cf81d303be) (w 0x133421d883888b3 0xdcc2dc45098996 0xc2c48583a11632 0xc4c2dc456f82de)) (q (w 0xd841b982070576 0x5bc1d08b19074a 0x9dc29c42078aa2 0x104452f42bb8746) (w 0xaee0b782bb06e6 0xaea208c4f913c9 0x8e42b782070602 0x81c1838886840f))))))) (q (q (q (q (q (q (w 0x12c4268420782de 0x1d44206843b0cda 0xdcc209808b04a2 0xe8458c83a506c2) (w 0x237c40e408b82de 0x1f9215dc6db1046 0x167c2d686cf16ca 0x207215dc5d50576)) (q (w 0x1f8a206c82309a2 0x10342cf87e509a2 0x16fc128822f00ba 0xdcc2b588af0746) (w 0xbb4284830d0cf6 0x1b5c35484b111e6 0x8e401f848d02de 0x123404583010822))) (q (q (w 0x81c11c803f0ade 0x22e6498c0680bb 0x2a2415d81eb0e59 0x22c46286a9065a) (w 0x19c42fc89130d62 0xa3c34c867b0cea 0xb8c60b8c2101d2 0x9440e981df05ce)) (q (w 0xe2c1d2834506c2 0x1740cf830707d6 0x8e401f816f040e 0x17542bf883680bb) (w 0x1c543fc8351040f 0x132c33886b10f26 0x1a742dc42bb922a 0x295c0a4827705ca)))) (q (q (q (w 0x1036185890b0742 0x81e1a2830b040d 0xfe440f8add1051 0x129c56f845303ce) (w 0x1c8c0878acb0662 0xd1410387a10fd6 0x223c35882bb081a 0x19ec33786710bf2)) (q (w 0xc2c02e89150996 0x81c27f8c20840f 0x81e1858239007e 0x16e4172835d19e9) (w 0x242c1038383192e 0x6b418942078616 0x9dc17282990796 0xe841cf814902ea))) (q (q (w 0xf141e482fa835b 0x13ac33b845b0502 0x114416584d70af6 0x27dc0d182bf015e) (w 0xa3c2cf858c8577 0x5d434b8463131e 0x8941d2856311c6 0xaec1c2822b0466)) (q (w 0x17e417681ad068a 0x81c24684cb0cf6 0x17448a8239007e 0xd74271800c835b) (w 0x23c4dc88cb1a56 0x6b4047c9f70542 0xf2a0d6c20705da 0x10d443d42bb91e6))))) (q (q (q (q (w 0x158c2b3859f0a4e 0xba426b84eb08c6 0x1c4a17dc8c517fe 0x1a4c189c7210b3e) (w 0x1aa417d828f0dae 0x17e41d18149118a 0x123417684cb0cf6 0x17448a8239007e)) (q (w 0x245c3f1427784ee 0x231435486d70e26 0x238c17dc4630b3e 0x9dc11982250707) (w 0xaec265867b0bf2 0x245417681ad0602 0x8e401f848d00ba 0x51c19f4277840e))) (q (q (w 0x9dc1af8a0b0542 0xbb40d683010576 0x1dc36841ad840e 0x207c349871a840f) (w 0x2b0213bc98f03d6 0x9dc65c8c6509d6 0xa3c117823b040e 0x17bc14381ab03da)) (q (w 0x5d412882e705ca 0xe8452b863d0292 0x277a15dc30b0472 0x8fa206c63b15fe) (w 0x1fcc368820704b6 0x263c13b832c840f 0xa3c10388e304ef 0x5d417382e50356)))) (q (q (q (w 0x8cc11283a50292 0x27ec20685b90456 0x10461a2830b1216 0x8ec65c82d30525) (w 0x13ac1d2825103da 0x6ac2e3814909ee 0x245405782cb1892 0x9da0f6c30b00ba)) (q (w 0x5d41728207051e 0x13ac1d287650292 0x2b0411582330356 0x10440f685b9182e) (w 0x22bc2fc82bb068a 0x245411c84cb0cf6 0xc2c48581ad00ba 0x1dc2df832a83db))) (q (q (w 0x295c31e817504a2 0x1ac42ea83450742 0x19d433888af1226 0x13dc157857f0cf6) (w 0x120c610814513e2 0x245411c803f03da 0x7b618581ad00ba 0x5240a385e71979)) (q (w 0xd741af85b8840f 0x5d42f3828684ef 0x9dc1d08a57028e 0x8e4185890b03da) (w 0xa3c34941ed835a 0x5d403b82e50d7e 0xa1e1d0863d0292 0x19ec2fc83dd0b79)))))) (q (q (q (q (q (w 0x25cc2cf8462855f 0xa3c69584c509ae 0x27dc1438345055e 0x19ec2fc88af0ce2) (w 0xa1e36b86a9118a 0x135c2cd82d918b9 0xbb4143830105f6 0x7b4284867b0bf2)) (q (w 0xfc0d6805d122a 0x53428041ad8472 0x138c1af8923056e 0xa84433830119aa) (w 0x7b417681ad011e 0x81c5e3408f8472 0x6b618381a108b2 0xbb44fb82a10be1))) (q (q (w 0xc1c1f58385035a 0x174047819f033a 0x23e07d86f080bb 0x2614206855302b6) (w 0xe841d2822b070a 0xfc185890b0ade 0x3ee02e81550472 0x8ea0d6cb190b85)) (q (w 0x18dc21d86270526 0x123414382fb0992 0xefc140891504a2 0x135c05781ab007e) (w 0xe94115838508a2 0x8e402e81550742 0xe9411581ad05da 0x3ec02e81550742)))) (q (q (q (w 0x16741e58ce8835b 0x1bcc258870283db 0x1b6a103c42b02ca 0x18fc2cf870102ca) (w 0xfc29c871d0503 0x7b463c42878472 0x17e41c182ec83db 0x159421a84c90cf6)) (q (w 0xdcc1198225122a 0xfc2468c4f03da 0x1f920f6c2870472 0x132421d82af88aa) (w 0x238c17d863910fe 0x8cc11282ed122a 0xe5c0f6853906e6 0x12340d68301050e))) (q (q (w 0x17411c803f01f6 0x242c13b83a081f7 0x46c1a041ad8616 0xe3438e8223077e) (w 0x5541d083a30602 0x33340ad871883db 0xd841ae835f07c2 0xfc07d81ad03da)) (q (w 0x3ee02e81550472 0xb9c074808b0501 0xe2c1d281d303be 0x1740aa80fb060e) (w 0x305a02ec239007e 0x2614206408b815e 0x23642cf87b7060a 0x43407dcb8d0f5e))))) (q (q (q (q (w 0x1ec20d6c06f00ba 0x7b61fc83fd016a 0x7b4251847b018d 0x236433788e5111e) (w 0x12c43d6872f0996 0x10ec22e87b2818f 0x1c942164277886a 0x132433788e5111e)) (q (w 0x167c3db81ed04ee 0x31c0b286c911b2 0x4342588489035a 0x17437587b90f52) (w 0x43611c803f00de 0x1e9a0d6c11b1509 0x11cc06b40fb81f6 0x1440f6c13b0282))) (q (q (w 0xd0419f8227053e 0x1460d1811b06d2 0x12243dc80c70f51 0xfc3d380fb0dd6) (w 0x56c037805d0472 0x1e9c07d80510e1a 0x1bc02e86eb021a 0x2aaa028c239007e)) (q (w 0xc3c0dd89b70a32 0x1e9c46c859f0f6e 0x146037805d00a2 0x1a9202ec5930931) (w 0x9d41ce406f9692 0x96c50c40c782f6 0x43635288e081f7 0x25a213bc1a30521)))) (q (q (q (w 0x67c45d40238046 0x7260bd81c88503 0x315a063c373018d 0x31c0bd83a106de) (w 0x5ee0bd8878818f 0x1b62143c2ef18f1 0xa546444291887a 0x19bc21e8bba8577)) (q (w 0x6a40038c9885f7 0x2af45e6432b801a 0xe0e1ba89fe86df 0x295a1c6c5031729) (w 0x33321cec5ef0596 0x96c55843cb8532 0x6ec0ef84ee87bb 0x1bf424487e487c3))) (q (q (w 0x103660787e287d7 0x104637484890f21 0x10ae45581c516b1 0x15242a384211a09) (w 0x114e2d1862c88a3 0x1021f1c3e30c99 0x10605180a707e2 0x6621f8c37311e1)) (q (w 0x115607382dd11fa 0xfda22cc38900a1 0x7404c43f783c6 0x11760718cca8133) (w 0x6208fc11f13f9 0x3c63d41c98392 0x11ce0b58d2888c7 0x31b213bc76304ed)))))))) (q (q (q (q (q (q (w 0x2f464344d1860a 0x14060cf8cc289f3 0x7ba07ec1a301f9 0xc3c20741ef89ba) (w 0x11560748454881f 0x2b0226ec1a50c1d 0x1d8c27d45098616 0x34628780d089f7)) (q (w 0x118a0decc4f0379 0x67c20744638026 0x137613c84dc881f 0x13ea28cc16115ad) (w 0x10f421744fb8342 0x152644c87e48a8f 0x62a2b5c2df173d 0x5fa2b7c0e901ce))) (q (q (w 0x594374458d8452 0x163c24c45938d8e 0x17bc61f45ad8b9a 0x9ec60545af86e2) (w 0x170e1808ce68b7b 0x22f22bcc5790ffd 0xed42bb45f188b2 0x1896180892e8c1f)) (q (w 0x31fa313c35f0e39 0x77c284463d88b2 0x6245cf4509833e 0x6a4003800d0022) (w 0xe8c11183568c9b 0xd5e2e183631956 0x2e1a336c1c118b9 0x13f233bc1ff194a)))) (q (q (q (w 0x6c34bc1c111fa 0xa1e18382868d33 0x22c234ec4b10995 0x67c08546a186e6) (w 0x15e62bc87948217 0xc241d246b39002 0x1ae65f482488d6f 0x2b7a35fc2690749)) (q (w 0x43c259899d1122 0x165c18383568d8f 0x170c1b183a30742 0x200441686b286af) (w 0xb8c121833c8b2f 0x1b460f8817e8d67 0xb6460a824909b6 0x325c35942d9853e))) (q (q (w 0xa7c14a8b7a89b7 0x1ace0e082e309fa 0x187238cc1b31829 0x89c020461d80fe) (w 0x59436442278496 0x2e440b48bc28e37 0x1e2c0b386e88e3b 0x1c9665986468e47)) (q (w 0x1cb62588a330b61 0x188a397c43b177d 0xd0c19f81e7068a 0x48408d864a8c47) (w 0x16d432488528e77 0x9642678aaf0cf6 0x1c6c37545b58876 0x1d16259899c8e37))))) (q (q (q (q (w 0xfd608183f501fd 0x1c623a8c07f15e9 0x24f42cd471984da 0x63c0c5819b031a) (w 0x1df620c84048ec3 0x9b43c7c1b30491 0x31606289ce8f23 0x15f23cbc2c31601)) (q (w 0x1af23cfc0c10186 0x1cea35ec16902ce 0x1cee5cd812302c2 0x1b223d6c465079d) (w 0x72e0e5870d02be 0x18e41c88847065d 0x76c368432f8c8e 0xc9a368c24d049e))) (q (q (w 0x63445582e901c6 0x6360cd81970312 0x25523f8c6830a21 0x13fc533481b86b2) (w 0x1b14573876e905f 0xed40098b349073 0x14cc6184847876e 0x213e1a685f69093)) (q (w 0x2222201c4190805 0x1ee242fc3fd03d6 0x1c343d487b10f8e 0xd442fb470d8f66) (w 0x1ea23e3c3fd021e 0x22442644867967e 0x21be0f587c690d7 0x21ce1e183c5097d)))) (q (q (q (w 0x1dc17dc2fb0999 0x161c4ec4879887a 0x1bd40b186d290f7 0x9f45e341638d7a) (w 0x221628586c28d7b 0x144438383d114fd 0x23943418913177e 0x14a421d86af0d6a)) (q (w 0x1a8a35ac3fd12aa 0x224c56f40bd817a 0xa2c5e346a392aa 0x9a45e3428b8636) (w 0x221e29480c88e0f 0x264235fc3190d7d 0xd2c2fb488987fa 0x1c5c4e381eb021e))) (q (q (w 0x14cc514488d8ffe 0x224e1e18a209123 0x1eaa1c7c259071d 0x153238dc1630e36) (w 0x22343d5454d83d6 0x215642a87b2911b 0x132c264843b06a5 0x226627e801a86a7)) (q (w 0x21e2445c88b19dd 0x7c4352489b87fa 0x6741c648a1853a 0x22ae1a38ab2871b) (w 0x2b7c02280750001 0x2394447842f0946 0xff421e84cd0cde 0xd04450833e8003)))))) (q (q (q (q (q (w 0x1d60e18082808b 0x822041c8630e09 0x62a450c06700da 0x32ac32a8059023a) (w 0x185e0db86169163 0x218c08e818b0679 0xb5a1a3c3471156 0x255216bc2a1198a)) (q (w 0x47c006488b9116 0x59c17888809157 0x19bc34180d0916b 0x43664a810c81a3) (w 0x16632a80591955 0x53c48282d90685 0x9240df81b30496 0x1dc125801a85b3))) (q (q (w 0x142c55d48bb80e6 0x183e1db860e917f 0x276c2c1853f079e 0xa64037453f914e) (w 0xc6c18a8b7e91a7 0x23be0ff8adc91bf 0x15642ab821f03dd 0x1d563aa867a91e3)) (q (w 0x2262480c4b10fe9 0x33bc1c882eb04a2 0x30342e448998726 0x7d426c4905860a) (w 0x99403a8249173e 0xc3c13584fc921f 0x7043e8890f1076 0x8fa48bccf90f0a)))) (q (q (q (w 0x6ac0e0876910b2 0x1ed211fccf90f0a 0x33e43c2845904b2 0x12e460849239006) (w 0x241460b44b985da 0x10dc25784cc920b 0x7043598904886f 0x116400d87d11022)) (q (w 0x1e143da830b1006 0x25e42e3490599f2 0x305c51e82c302aa 0xb8c1288b730a5a) (w 0x20440e084fd0d66 0x200c22c801b0fa2 0x33e43c287b50616 0x1ace17689050906))) (q (q (w 0x9c4176830b09f9 0x116400d86b31042 0x33e43c287d10f6a 0x16445e646b39006) (w 0x33e459c87848f6b 0x7040d88c80920b 0x241407380e90c5a 0x245a482ccf90f0a)) (q (w 0x33e43c28905060a 0x245c57186d8922f 0x59c17587e71822 0x1acc40183110dfe) (w 0x245e4828cf90f0a 0x2082493c26714c1 0xc1441d8927122e 0x33e43c28905061e))))) (q (q (w 0x20ec22a82e8922f 0x1e14482830f060a 0x23da22ac1c119f2 0xc3c182883b03e6) (w 0x21c67c8785120a 0x133c60887e6924f 0xc4437f81670522 0x200c67c8785120a)) (w 0x214323887f0d66 0x125f 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,17780392065163276738257190911681462289),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(12,12886425686),(13,1425454),(17,8965959893569615552647),(20,1094477526137757831),(27,6789163015433541066887),(30,7822338328240803946633),(31,1425561),(32,435805674616520401644369838214),(34,73450656103665879947215002),(35,747805852612901954708832616486),(36,12483739734),(37,122407096840672632358789126),(40,100611824025647),(44,1094478076094898315),(45,9187577560622870315190),(46,9187582049926497345688),(55,6789212565475876470904),(56,788225053955334286),(58,96768768483463),(65,601709588411321238805166506118),(69,8929075414271926919334),(71,16241590296),(72,1139543212648169648),(76,114910240563337),(85,12885893184),(87,103916131229862),(88,16912924796),(90,133606435012781),(94,102266997989527),(98,116010826260627),(99,4624867290104531573915252033724550),(100,13355929156955450859567),(104,106697038655912803757285450),(106,8006841779632104186002),(108,9335147007963584495797),(109,87971265175567),(124,16644571200),(125,309519165923789311318331490321),(126,9335169496821240537242),(133,8929061902373466005673),(134,76473745663674068514472104),(138,129204697268392),(143,102815948316811),(146,102265051635847),(153,869297544030847121),(156,842269349196734606),(162,1134990677303369817),(171,1072111388281020389706378379311),(177,83572547919905),(189,106114483200145),(190,106114214731921),(191,1026919682631098536),(192,626470506366924330677927387281),(193,10994736881380184383498),(194,1026919682966642856),(195,23757471843),(196,873790146729820294),(197,873792345753075846),(198,74960559017599351705911430),(199,124804368777350),(200,155186539079191546771280519075977541050402),(201,1049464069583937707),(202,14905419600110310195234),(203,873791246241448070),(204,873793445264703622),(205,873797843311214726),(212,107214464712872),(214,102816619602077),(215,6973711527561804357718),(216,129204361674891),(218,824254950418817166),(220,100616656593031),(222,623997044324478254521815269548),(227,1017922379652120710),(228,102265118662742),(229,864776900026572833),(238,106115288711321),(244,1360122824748253201),(246,465519862336850895076083253388),(247,36271648728982117673140258),(258,837765199746654346),(259,9297843639464321851425),(260,1053937981860438154),(261,1053944578930204810),(262,1053944579064422538),(266,96218677100679),(267,1121529913448792245),(268,34156139337732941200875552),(275,3570137421548684402711922130141318),(278,1139547611231772854),(287,11142923383449278365744),(288,133606434717830),(298,16644874355),(303,139104060121269),(315,1139543762806513837),(320,1089973376754573481),(323,74962329909535129445236908),(324,1080969475564880016),(325,1121515067424448672),(328,1089950282312065105),(329,8855491099955487432747),(333,846779546430816403),(339,240186966941090545589257764878),(340,66498926925102680015872140),(341,131953610063959),(342,1121529914052772021),(343,16644964464),(344,132504641470609),(345,52174511276858908223245567086349860904),(347,68915893003518413156712602),(349,8633945524040772264110),(352,100065759387672),(361,4169432588352093552672),(363,75264598411050421000175785),(364,58639802157850782013448362),(368,1135043453593067613),(374,2031858),(375,1089970077414260857),(377,1982646),(379,1139547609419391129),(381,29319845686892974311612430),(390,1094500065857601704),(393,16644276252),(402,74960522106096258303393944),(405,1026919682631073959),(407,1059731987518848873676346228762),(411,16644923619),(413,6936818042713054355603),(419,73449401725068867697614982),(423,1121528814138425517),(425,106394327428017445808078936),(426,1085497268139008167),(427,626472622134709629916601049248),(429,1121498024323154006),(439,9335151511563211866289),(447,41875144472763757057525538908229812372),(448,9335169500120178032760),(449,1139544861915488429),(453,106115221495953),(454,1135039612953428137),(455,11806425149670160793647),(460,819738701575430231),(461,1121502421430018193),(462,616568195125877223662843969680),(477,14942313105852063088706),(479,702645114417979425),(485,73448995856158602634133528),(486,16980418716),(491,869295894494945425),(492,13423403142),(494,34155991763778151293124625),(496,124257096310953),(497,17448145893634284624544776541947633670),(500,76169411027718040785748122),(501,1080947480969617497),(503,136903225057464),(504,1085473624679514269),(506,455612715245090992391564951686),(507,128103306305670),(513,15705284811),(514,13691871370),(515,15705137290),(517,183624683593798),(518,128653061865561),(519,1139547607406141609),(520,837753100084912186),(521,1080962878159519856),(522,15772442679),(525,129207784546474),(531,136349643104280),(533,873799495061749898),(539,1585320401255899168),(544,130304678666394),(545,139101174341777),(550,869297544567718041),(552,76171182140358783877128334),(553,1089951383434608727),(554,75264561319398941637296242),(556,106115153797167),(557,14228807826),(558,100615448510488),(559,9187523508078741299369),(561,1597526),(564,133605831123122),(568,1121528811319918765),(569,86321931640974),(582,16644243545),(583,133606435037354),(589,16644776088),(590,819754099772031030),(604,73148904390206725550710871),(606,139101979648157),(610,1032515441575152628765896966170),(616,1121523862846480534),(618,9039999098385044357299),(620,16242262243),(621,4624854911611423452702424729747624),(622,9187564032778806075537),(623,6752197464743073595478),(636,103366643605651),(637,75264524475458637060735145),(638,873799495061995695),(640,1135044011536949417),(644,76171514204247570341306537),(646,1117024664621220008),(649,129206173704365),(650,14564253839),(652,4612122915974116999197),(661,136905372442797),(662,8412584596255769239727),(663,13429788191944845393964),(664,1139543211641364653),(668,136351522848936),(670,1445708812606111776),(671,76473745663681218024734920),(675,1504255606821888014),(676,16242311280),(677,309519165923789298674753200160),(678,32342381650910976496066607),(679,1135039063399170220),(681,16241623068),(685,15906709713),(686,1139547611231748280),(687,8892380107049778143374),(693,1017914133113397382),(694,626470506071704371203474423965),(695,873798944500670602),(697,47283362340881),(700,579412158749395354220035964975),(704,68915929865478613935382674),(710,1067478468093370536),(713,6862873421734660751393),(714,9150688575525389566132),(715,594281947880402488686642200623),(716,101167352037529),(717,9298276039463032750258),(720,1139547611231649980),(724,871585959133831136440144814112),(726,76473745672683468134744216),(727,76473413397076021429518480),(728,14020088509750865256508),(729,8892357580805304238225),(730,36574175444400737622548512),(731,1121524412534620214),(732,8412544060560386654376),(734,869295344739156113),(735,131951059804241),(737,1139516820879220896),(744,14020088509751939129436),(748,8412544060560386654375),(750,136355885326525),(755,869297544769151130),(756,14351864145614343323654),(757,37783101309053563100954672),(758,14315123789751604543522),(759,1080963428250927248),(760,136352395354159),(761,15089887040847405711394),(762,1445717610041507888),(763,27808651491857247890653210),(764,3547451),(765,3318029),(766,3514641),(767,3547409),(769,9335151513212546416811),(770,1139544311153205436),(771,3514653),(772,3547421),(773,14499591230488700059682),(774,14647165183078376472610),(775,16376553667),(776,50180385215554181418736295569766285346),(777,3186987),(778,1139547611231617208),(779,136902486646953),(780,1121530462466408600),(781,13355929156955920621615),(782,1058442681200550027),(783,80273610948675),(784,1022417731935420554),(785,463043377573595008880301309966),(786,869297544702107808),(787,106115422855313),(789,34155991687194967395319822),(790,1089951383434608754),(791,136904365695145),(793,3383611),(794,148570638214975554762364370958),(797,1121529912375042229),(798,133053860470831),(799,684626314707779617),(804,3547457),(805,702641815480746012),(806,1026944971935416488),(807,138555110088899),(808,15052993570294320398402),(809,1116972981198831736),(810,1094478076094898330),(812,3481935),(813,3514703),(815,3449175),(816,2842945),(817,3416411),(820,3514715),(822,9150666048727602815144),(827,76171182131326297667141807),(828,14228807859),(831,8560307163784455504039),(832,8892357563211104788625),(833,3383659),(834,3416427),(835,3394610781114079592462),(836,100616455241785),(839,15167963279),(841,11585118278274758623261),(843,101167352119471),(844,101167352119342),(845,1080911193931391023),(846,12987070831177367224352),(848,869290946961080477),(849,37783101309053563839152154),(850,1026919683100868776),(851,3449209),(852,16913465468),(853,11806208973589243494429),(854,810742502202146832),(856,3416445),(857,16241279040),(858,37783101309056312685584444),(859,869295345208918169),(860,8633913992795529773222),(861,1121529912375025817),(862,1121528811319795872),(863,869290946692645017),(864,8633923006042299809964),(865,1121523865061089449),(867,34156102444244243623182365),(872,68915671633582329186009230),(875,2031706),(881,684627416971264024),(898,8633918497494601515146),(899,1121502421832769696),(902,76171182126824894981734459),(908,1085468127255666827),(909,105563317993505),(910,7084337934513203847201),(913,7084387477404552478753),(914,1445717609303179296),(915,136905372827856),(917,819735405792378934),(918,37783211944481459865616416),(919,12322934006826255736902),(920,864771402066083904),(921,1053958323832209555),(922,101167351906343),(924,98967590600790),(925,7084391982655930638369),(927,80273610948704),(928,8117414171977224265876),(929,133605831188693),(930,12987016787981838319645),(932,9335151511563212128460),(934,103366643826845),(936,1085463728873414795),(938,1589874576673144864),(941,279803768724232382947443425350),(943,1121529911972421813),(944,614091710621479301175191879814),(945,139104932995265),(946,8707921672960839467182),(947,53199119357155448965939336),(949,100616656593046),(950,1139544862318100653),(958,14832722058),(967,824255500577489065),(968,1085468127255675049),(971,139102986346675),(975,133605830647955),(982,8412692694742863511746),(986,76473745650166568704188588),(995,37782879880570133010530333),(997,1121529914053034197),(1016,1860046026913366090),(1026,16644980832),(1037,114852565058373786924490781),(1046,783705507583754289),(1047,1121528813534781634),(1048,1504264404458881094),(1049,12323542065895017365574),(1050,1026942225639678146),(1051,136905574195384),(1052,30908242657111673064529238687224348704),(1053,1089970077414260850),(1054,134156727894228),(1055,133606435258566),(1056,3383599),(1057,2892091),(1058,100617260703894),(1059,133603750527158),(1060,1139543212648317132),(1061,3481963),(1062,1058448728514674830),(1063,309512818472836928721450778650),(1064,309519165923712734181814820878),(1065,11806425149669892284448),(1066,8855301932278463569979),(1067,15839617219),(1068,1089950282311655439),(1069,16644489303),(1070,2031798),(1071,32342123342433154566053902),(1072,11142315338119512449038),(1073,8965991420966902775942),(1074,13577312604388260847663),(1075,864774697849143329),(1076,109962371203209),(1077,1562802403186245712),(1078,1085496714558021771),(1079,37782879880570133010571293),(1080,139104596893867),(1081,16913244361),(1082,1139544312159592629),(1083,1139547611231568050),(1084,3579082722150455705617),(1085,1121529914053034165),(1086,80273610948694),(1087,3514721),(1088,34155733486830477442932768),(1089,9335174031210683146397),(1090,1121528812863414441),(1091,109412398870107955571154991),(1092,13356005721448725102683),(1093,309519165923766780676683456544),(1094,579413972580716017998425972783),(1095,3383643),(1096,1139543212648112304),(1097,14832705692),(1098,124257230577833),(1099,76169447916704787734986908),(1100,96721223730091791860858912),(1101,32342344757422826727931921),(1102,100617126535338),(1103,9298239962829606625341),(1104,8633859946850014077069),(1105,64080595611984007657504902),(1106,1414228693312036890),(1107,16980418780),(1108,106115020226720),(1109,8412557569709195894923),(1110,12886392896),(1111,3547439),(1112,73449401725068868234485894),(1113,1139516820342284448),(1114,34155733486830477375823897),(1115,100617260753046),(1116,9187573042176412975271),(1117,96768431890447),(1118,2031712),(1119,1121528812863496361),(1120,133606502392010),(1121,14315123807345938333762),(1122,16644522042),(1123,16980418748),(1124,73451135930684827978039441),(1125,869297544769192109),(1126,133606032556210),(1127,16309330098),(1128,103366643826827),(1129,73449032767664997121982584),(1130,6491118844266153468700924303376398),(1131,1062978718233223343),(1132,16241918016),(1133,12214599767),(1134,1491040),(1135,75264044855604722401665196),(1136,1139547611231699122),(1137,133606502391978),(1138,3383631),(1139,4169401058205691543566),(1140,133606435078322),(1141,1139547611231748312),(1142,136904834941014),(1143,1094503915624816815),(1144,61146921975057198405520127935715278882),(1145,2031845),(1146,127556637876399),(1147,100617059385486),(1148,1134992872366907451),(1149,8929061886975671803965),(1150,1597606),(1151,783706608773414958),(1152,1089939836951601245),(1153,133053390708871),(1154,133053256425586),(1155,869295345141883022),(1156,869297544702107818),(1157,16711983288),(1158,7158165463547868733606),(1159,1089967328702283921),(1160,132505715417264),(1161,3481969),(1162,16912711773),(1163,1139547611164172402),(1164,74960522106096258035064984),(1165,11806208971939372072977),(1166,6494024117452704669832),(1167,76171219020309195453202601),(1168,7084382987553988771984),(1169,1089933789570146351),(1170,3121515),(1171,1121529359867404402),(1172,1135037413930401964),(1173,102816753819802),(1174,9298280542513307254996),(1175,11843931224681399574642),(1176,8633913992245169733770),(1177,623980117333645621126086623388),(1178,9150639005139001606187),(1179,129207784136843),(1181,129207784038539),(1184,103915594293390),(1185,96218677321870),(1186,788221204657979531),(1187,136905372663992),(1188,136905372401753),(1190,1134992874514653275),(1191,68915671624570731414888598),(1192,1080959577744744497),(1193,837769598330101899),(1194,14020088508102268911676),(1196,7084252354570109820987),(1197,8855301946026721869968),(1198,7084401006900703273116),(1200,1116998273120706712),(1202,76171514204269013838266580),(1204,1094477526070509718),(1206,1094477526070542490),(1207,869297544030929050),(1210,14564253830),(1211,29319845722916825407553568),(1213,1099011914909311159),(1215,2312442300053332916468614301057042),(1216,136905573990569),(1217,1094498968359362743),(1219,1900739),(1220,139104597278893),(1221,127558517063874),(1222,11806479192865420607517),(1225,136905372598448),(1227,1139543211641249949),(1230,1585329197751697440),(1233,693638465322098827),(1235,194069171617862),(1236,3579064711052293357600),(1238,133606435258568),(1239,132506319249577),(1242,139101174431901),(1243,136904365760681),(1244,8965959894120512241802),(1245,1589839395724034140),(1246,1562802403186180128),(1247,8670987639222433071242),(1249,11806208973589042167833),(1250,616566981956874076480680189984),(1251,7181434955),(1252,76472675437228434505547921),(1253,824256049930616982),(1254,869295345343209638),(1256,1017914133046411399),(1257,1121523865060974759),(1258,136904366031017),(1259,1121529913046130869),(1260,136905574195416),(1261,1139547611231781084),(1262,792357796324418850233786949664),(1263,1121529911972389045),(1265,1058470169796780186),(1266,106115422896285),(1269,96718234826095207838384153),(1270,1585381974309797920),(1271,101167352135815),(1274,101167352135827),(1275,133603012305043),(1276,9187577551823354388658),(1282,13087719511),(1283,7158129430351393734795),(1284,72542670448848202592682128),(1287,5132066196407620016681475903127746),(1288,1085496718383227025),(1289,34155991687204313848217632),(1290,1139543212648267957),(1291,1062978719844114637),(1293,9335079443521531822237),(1297,11806353092076122865689),(1302,76171477315286115313942738),(1303,55617266144289887205113992),(1306,37783211944482009621430304),(1307,1121529913650045097),(1308,1589806406616678432),(1309,13023964301730452537376),(1310,1121502422705299616),(1312,1139516821147566234),(1314,76473450479740094625972418),(1317,76171182131347189529133243),(1318,1058452027854921882),(1319,76472675473257231524511897),(1320,1094477526137757862),(1323,1121502422705299632),(1324,1044959370579132584),(1325,8929061901822569136274),(1326,4612122915974116933661),(1330,53198639728292136364368008),(1331,127558517203138),(1332,9187505488733100589209),(1333,1121502421899804825),(1334,76171514204273961640632536),(1336,1085495067505270953),(1337,11806479192865622130720),(1338,11806479192865622065184),(1339,1139547610493149365),(1340,9335169527061300076717),(1341,1139547609687875765),(1342,8929070911221921120426),(1344,842273746773524627),(1348,1094503914349600902),(1349,136903694672041),(1350,15168118953),(1351,11621863147636018077725),(1352,14564253847),(1356,851282596369686674),(1358,1094477525197996179),(1361,4169450606599229603872),(1365,136905573720233),(1367,34155991763778153507848224),(1375,1135041812513890484),(1377,134156727967922),(1379,869296444452053046),(1381,12765561280206010277917),(1383,96768768458887),(1386,819741454247182390),(1388,76473561164692741804105885),(1391,1558304301117038618),(1394,1058448728715903115),(1396,4464548965583463874585),(1397,122105197422654854925770786),(1398,851283146058317978),(1399,869291496448458905),(1401,133605831155925),(1403,1058449279075868826),(1405,133606435135701),(1406,1085463729074946190),(1407,14564352146),(1409,1085463728604979342),(1411,14564352151),(1412,1630361895557619754),(1413,1589821252104241226),(1414,29319845736440270149992480),(1415,129207784259722),(1416,98967590600800),(1419,1094478076094660755),(1420,106115221594269),(1421,7121294492848293650486),(1423,8966176091094164013250),(1424,1121529913046163637),(1425,106115221553297),(1426,96768768688297),(1427,846779546028318867),(1428,544755278406032920444406988938),(1429,1121502422637977753),(1432,9298023808193931911324),(1433,58639839069350577686372486),(1435,8633913992245169840270),(1436,101167352111254),(1437,7158124910807975280774),(1438,1085495065357689003),(1442,119310502117542),(1444,15369437304),(1446,1360113478899384337),(1447,15167774855),(1448,72846193324476700395323568),(1449,100615448510550),(1450,100065759912075),(1452,873799495061913738),(1453,136905372745894),(1454,56826413437437686773571754),(1455,1121528814205796553),(1456,1139547611231699156),(1458,1657386792259026961),(1459,79172421288017),(1460,55010294243072226074476576),(1461,1504264404458881038),(1462,1121530463204548777),(1463,1085496717980573866),(1464,1491034),(1467,8412584591307564245134),(1468,73147133340642768407642226),(1471,8412526042313250930856),(1473,103366643761291),(1475,7158183480145401471146),(1476,7158183480145401471149),(1477,14832787602),(1478,864790096045736000),(1480,864787345521631296),(1481,1135037413930442924),(1482,9298244509318241452204),(1483,873797845257437327),(1484,8892204438074592379026),(1486,102816283992218),(1487,15167963270),(1488,133606434980006),(1489,133606435258534),(1490,102816753819818),(1491,8375664084311025746090),(1493,6862977020473640075402),(1494,1139539913509134509),(1495,1139539913509036205),(1496,842269349196808334),(1497,85221144526906),(1498,34155991763780352531103776),(1499,1585329197751664672),(1500,14295900304),(1503,1504261105521393734),(1505,96217066496016),(1507,1121502421899878560),(1508,1139547611231781052),(1509,819734300642893839),(1510,9335151511563211866284),(1511,7195099482442733838508),(1512,842261101517365390),(1513,1058470169796796554),(1515,1099011912359174291),(1516,36574175493945280184918033),(1517,124256626532487),(1518,792729753027223687),(1520,76473265980763713637466300),(1522,1085496717980590253),(1523,130303873360038),(1525,1053944579802652841),(1526,65289410570967669760229521),(1527,1139516821147680944),(1528,136905372827824),(1529,1139547610761617589),(1530,1121528812326559913),(1531,9187577554575019221164),(1533,1139544860908757149),(1534,1017914132442431638),(1535,76171477315281164491440278),(1536,794833976715789493584905240608),(1537,9298280541963685331113),(1538,1121502422369714342),(1539,1121523865061171383),(1540,1135035757280059467),(1542,1103483076057931942),(1543,1053925882802675799),(1544,1089954680358510679),(1545,1139516820946280621),(1546,96768768655499),(1548,851280946699559085),(1550,128104850071694),(1552,127555698098265),(1553,8375632554165831827623),(1554,16711983256),(1555,84122774093878),(1556,9187564040474582171816),(1559,7121262966551994310710),(1560,129758144512204),(1563,14564303000),(1566,8744810635517526139046),(1568,564558995521729838427049132200),(1569,4929100957977402469016370397888576),(1570,14027415690),(1571,977396031527518352),(1574,7121276478999942758446),(1575,16175112368),(1577,133602945056915),(1578,73449327915567977048694848),(1580,1139540462661075096),(1581,7084252339176946802713),(1582,1117024664151195814),(1584,134156727894237),(1587,7158165463547801387146),(1588,7158160955548516860042),(1589,1121523863249158325),(1591,101167352135855),(1594,4624869764775942602002249773301894),(1596,1116991675178483832),(1598,942176),(1599,1982560),(1601,68915893012529460567990440),(1605,8892389116999019921579),(1607,1094477526137757865),(1609,127557912805510),(1610,124806650757288),(1611,8412557571359201657000),(1613,869297544769167533),(1615,869298094524981417),(1617,500184299868763656465291255862),(1618,1135039063264878779),(1621,1094478076094898346),(1627,828762948696760467),(1628,9298240006267967250602),(1630,8412557571909225906326),(1631,124257096245382),(1632,9298280542513306992820),(1634,1121521114201645228),(1635,1139513522210095258),(1638,810742502202212376),(1639,824254950418882710),(1649,16644980918),(1653,106115489988753),(1655,11806425149670160719904),(1656,136903694753961),(1657,16443154528),(1659,623985859804967667872587481233),(1660,1982519),(1661,16711983320),(1662,1099011913835569335),(1663,132502896590993),(1665,130304410247341),(1667,6936696433977169379421),(1668,720660613043437703),(1675,127558517137602),(1679,76171514199766513990631595),(1680,106115020071065),(1681,1085466478122491990),(1683,1657386792259166225),(1685,133605830836370),(1686,70729023428980979902259366),(1687,1139544312226742454),(1688,1121529912375124149),(1690,106115288711349),(1691,869290945887281238),(1693,136902151151773),(1694,96216864702480),(1698,12765583798204147130397),(1703,1139547611231355049)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2076594 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x92219dc29f0675 0x7c419d862d004a 0x94438f879d068a 0xe544c68a730722) (w 0xc1441d82eb125e 0xc4437f8167061e 0x200c67c8785120a 0x249c48b88290d66)) (q (w 0x33e447b87848677 0xa3c22a433b8676 0x29cc3208633065a 0x79c0f8879d069a) (w 0x245c41489270676 0xc3c182883b05d6 0x241418886ff02ce 0x1acc4018cf90f0a))) (q (q (w 0x80c26c433b85da 0x1156187828107c2 0xa141828c0d106d 0x15bc17684551076) (w 0xe2467c87850fa2 0xa16111833b0d66 0x331414081490081 0x2e7c26c81fb0406)) (q (w 0xa1419d876910b2 0x15bc027805501d2 0x1e1407182ed0fa2 0x10ec153405599f2) (w 0x146c5f888211246 0x1da44018b9f09b2 0x15417681e70676 0x3a407187e71822)))) (q (q (q (w 0x15667c8785050a 0x251c158805d0b19 0x1b644108bf1106e 0x204412882571246) (w 0xbb419d87690d66 0x1c9c53b858c80bb 0x2404410882909fe 0x133c26584350876)) (q (w 0x17411d862910fe 0x1f9c1768c110376 0x1da4401881101c6 0xb740d581e70676) (w 0x15667c878500aa 0x1e140b380e30dfd 0x176359880319f2 0xae417c821f0c21))) (q (q (w 0x15602e80548503 0x22bc1ca82810725 0x2edc40142818c92 0xa061408864850b) (w 0xd143598b8311f5 0xc40328096854f 0xf7422281ef0772 0x25e16686188063)) (q (w 0x19c0f681410276 0x46401886d902da 0x6542fd82a7024e 0xbe41a282810422) (w 0xe541c982eb0572 0x19d432485ff1226 0x203c49182850cf6 0x1da435988030e8e))))) (q (q (q (q (w 0xbb402a805d0676 0x3a431680430dfe 0x1f9c608859f01ce 0xc667c878501c6) (w 0x50409d8305012d 0x103c41d404383da 0x4f441482c906da 0x14ac4bb84ab1202)) (q (w 0x5b40338043068a 0x1e1435988030232 0xbb43f38c1119f2 0x25dc25987f4812f) (w 0x1acc401871f054e 0x3a4316805500ba 0x38c3f38c1101ce 0x200a02accf90f0a))) (q (q (w 0x6ec14141278522 0xf9c5af84f3045e 0x11b424c891107da 0xe541758837128e) (w 0x49c267867b0c92 0xe244018055012e 0x18b402e833b0d66 0x1f9c60880e701d2)) (q (w 0xc441084ff01c6 0x15667c878505da 0xb7429985370379 0xf644c584f309b2) (w 0x2fc42b386d90892 0x13fc02a825104ae 0x3a417680311042 0x1acc67c87850fa2)))) (q (q (q (w 0x20ea018c33b0ed2 0x150453b84d9136e 0x15639384ff0a66 0x1f9a02ec58f13b1) (w 0x120c67c87850972 0x19ec324891a812f 0x16cc17584cf0db2 0x1544a3805d086a)) (q (w 0x1e143e8881105da 0x1da4359880319f2 0x264a02ac0970676 0x1d0202ec727045e) (w 0x29cc36c879d02da 0x133c33d86491236 0x14ac38f805d086a 0xbac23a883b0a32))) (q (q (w 0x276453684d112ca 0x204427f8947110a 0xcec3b486b31006 0x25c67c87850062) (w 0x15617680551052 0x1a22093c53d1235 0x19244578395047e 0x200c14884cf0cf6)) (q (w 0x25c67c87850062 0xcec3b486d904ae 0x331465e40978d66 0x20bc04b84d91422) (w 0x33e43c287d11022 0xbb427f80550062 0x20ec13c834e8423 0x25d426c84f30376)))))) (q (q (q (q (q (w 0x33e43c287d1105e 0x240c04b82ed09fe 0xbb427f84d10422 0xc467c878500aa) (w 0x7ac53a852e80ab 0x20a42d685e0812f 0x248c19480470a52 0x1cd4293833b0ed2)) (q (w 0xbfc07680970f3a 0xee430986910c62 0x17b42f9860b07b6 0xd1410f861111e2) (w 0x155c17582b903a2 0x22bc48983950726 0x13dc33d86750c92 0x1d1c4078aaf099e))) (q (q (w 0x1acc4018cf90f0a 0x15441089230062 0xc6413833b0ed2 0xc2023c1d103dd) (w 0x15441088030876 0x208435988030b6a 0xc619d876900aa 0xcec3f3803f1821)) (q (w 0x22bc46a40318062 0xfc37f40558c92 0x1acc19d803102ce 0x244408040319006) (w 0x4de09b80a4812f 0x2b920f7c08715f9 0x2c50342118246 0x19c08c813c843f)))) (q (q (q (w 0xa060ff8942847f 0x128a142c35919dd 0x250c00642918962 0x2602153c1fd1762) (w 0xb92158c4830afe 0x10f417d42dd861e 0xbfe0e084f485f7 0x2742028c0510f55)) (q (w 0xfbc24c433b838a 0x9b40ed803f0b9a 0x159a1a7c50b0ac6 0x178a1dcc50b16da) (w 0x16442e483dd858a 0x6453d873888ab 0x340038c7488eb 0x99c59e8afc8973))) (q (q (w 0xc7c18b817e89a3 0x14f65d28a7c8a33 0x16822c8c4ff130d 0x261c4c545ad86da) (w 0x14cc42b8be08b6b 0x147c20b8c308c17 0x18461338b88882f 0x18b618781b31219)) (q (w 0x13ba318c2591425 0x1a2662e868f183a 0x932038c1f500e1 0x32dc4dc469196ee) (w 0xafc2bd46b38542 0xc1c64f42bf8596 0x1b6426d839e8db3 0x69c1ae84db9936))))) (q (q (q (q (w 0x48c20a8bd28e3f 0x129a39ac7770032 0x198c1c980930252 0x197432b86490bfe) (w 0x1cd43f183fd085e 0x15cc3f2843f0212 0x6408d87130f4e 0x12d422b83e28253)) (q (w 0x12a45b2806100c6 0x1a540498095094e 0x195c47285ff0cc6 0x1f8c1fe842f0cba) (w 0x6fc4b4884d0fce 0x5c044812916a6 0x484091871310fa 0x1cdc3ef85730236))) (q (q (w 0x4243d380190f76 0x6c57b87e5087e 0x17b43098183047a 0xd1415c821d039e) (w 0xe4c1ca8093012a 0x1f7c32488af0bfe 0x154419487a70e6e 0x1f8c1ff8019087e)) (q (w 0xa14297406187fa 0x18342fd868d00ca 0x8841ca82b9032a 0x8f40f3852280c7) (w 0x744031809280cb 0x19041c983950bfa 0x1d7403286291082 0x2d942ab852711ae)))) (q (q (q (w 0x1cdc3ef80610d3e 0xfe400c843f0f4e 0xff43f183ff07f6 0x1732030c7a70ae6) (w 0x345a031c2e71522 0x17427f853709b2 0x1f943de82ed17e2 0x24e5778c8280cb)) (q (w 0x9bc00c86b70091 0x11640ad801b0de2 0x5540e487130092 0x189439c40958fba) (w 0x55404a81330b7a 0xd7469a83a08253 0x60e0948155012a 0x9ec5e3812910b9))) (q (q (w 0x25409981830e72 0x5843ee409582aa 0xa9a094c0950f4e 0x38443e8b3306ca) (w 0x46c042815308e6 0x1f740b386f1007e 0x643d381290e26 0x5543f087bd012a)) (q (w 0x1c4c69b803e812b 0x5a40af863f0f4e 0x25604a86cf0fba 0x4a62e082c70645) (w 0x159a099c369035d 0x2c9c43e41838a06 0x169c3c041af80fe 0xb1463541bf8fc6))))))) (q (q (q (q (q (q (w 0xe5416a823a8393 0x2f220e7c649115e 0x149c29487eb06d6 0x1a7415885b083a3) (w 0xd141b681330162 0x4ce42e80950092 0x267460084b10161 0xfc37889eb0876)) (q (w 0x1f7411c8777012a 0x7b2110c7e5043b 0x5b434088c91142 0x210411e80770d9e) (w 0x1bc417883950c82 0x1f843de8221007e 0xcfc14e8b170472 0xd040f381cf0cf6))) (q (q (w 0x2543bb804919f2 0x2fd419041ed8fb6 0x23b461084350443 0x87426584cd0fca) (w 0x1f7401f8b710966 0x73c33d81ed0e26 0xd0419f81e7053a 0x1ddc67c885d012a)) (q (w 0x73e11c83890092 0x308421a81c90441 0x132c26687e511da 0x4cc38984b3133a) (w 0x21743ee803f16e2 0x190c35882390712 0xd141c9864710fe 0x1d7c1104133812a)))) (q (q (q (w 0x13342278c21086a 0x223c43f84a50996 0x1f9447686410c8e 0x1bc417888b5072a) (w 0x2dc43ee84b3007e 0x73c084811b0e26 0x25402482390266 0xe243bb8cf910ba)) (q (w 0x132c17589488267 0x223c324866f072a 0xfe447741cf8cd6 0x7b656f84a70fc6) (w 0x28dc4f18b210e71 0x1fc4337421d89ae 0x345c29384cd09a6 0x348c4c98bf1086a))) (q (q (w 0xff4251844f0ebe 0x88627f80950f7a 0x884084821d0fc5 0x73e04a81cf03da) (w 0x12cc3f585ad0e25 0xcfa10ec4ab0962 0x4242e685c709aa 0xe4c0f682eb068a)) (q (w 0x13dc324888f072a 0x2674169867b0cde 0x2dc410e81cf0fca 0x6c42e80950f7a) (w 0x1ddc67c80490266 0xee424189ec8267 0x14c42c1847511d6 0x4cc3ee41cf812a))))) (q (q (q (q (w 0x1fac5f987388267 0x746293852903a2 0x7c41af8263170d 0x88618a821683db) (w 0x1a4211dc02707b1 0x6dc30b8cf10a2a 0x1f843de81ed0e72 0xa1618d838a847b)) (q (w 0x21e436786270e72 0x2dc43ee83fd043a 0x33e411e801b012a 0x876024885d0eee) (w 0xac621783fd0fb5 0x33e442e82210439 0x88609987a70eee 0xe82158c0770561))) (q (q (w 0x8f40228315028e 0xd741af87388573 0xb4c3f082b885a7 0xcfc09780d48573) (w 0xb3c1d0873308ca 0x1d7c2c3829d1a62 0x10fc15840d5862a 0x1ce400d86270d9e)) (q (w 0x143c16982b901aa 0x7442aa869511ca 0x88427b850711da 0x1243bb8cf910ba) (w 0xf3a06ac1330f4e 0x1ce428281f9091e 0x8f43f087bd14b2 0x12409987a71642)))) (q (q (q (w 0x1f8c26b805b0b0a 0x21743bb8cf901aa 0x74601f8498825f 0x135c097850708bd) (w 0x4cc3d380d50fc6 0x1ddc67c885d0f7a 0x135c53389d481ab 0x141c3bb8cf90f7a)) (q (w 0x300c34d412f90ba 0x94467888eb0f4e 0x8743d341338a0e 0x74448887e504b2) (w 0x4cc0df819f04a2 0x33e406a801b025e 0x73a110c85d0eee 0x1f941c685a10eaa))) (q (q (w 0x171c3d382eb04b2 0x161423587dd17ee 0x254099822115e6 0x944024877719f2) (w 0x2174283819d01aa 0x34f2097c12f0036 0x23ac60187e504c2 0x1e9c126802712ea)) (q (w 0x28dc3178c230c2e 0x674283812f047a 0x1ddc67c885d033e 0x4be06a82510092) (w 0x7245eb88d10335 0x1a8a099c587053a 0x4240df8b71096e 0x1c4c1f488e30162)))))) (q (q (q (q (q (w 0xda4119836b10c6 0x4e40d7807f068a 0x1d4099873903e2 0x9443de82610d9e) (w 0x4bc15c87a701aa 0x12442e877719f2 0x73e29586108267 0x1d7c43d846516a1)) (q (w 0x264c21081cf0e72 0x8863f087bd17e2 0x13ac11ec0850499 0x98436781331642) (w 0xae43d382210fca 0x21743bb8cf9025e 0xac606a82510092 0x21f4431879f07d1))) (q (q (w 0x1fc1b4836b09d6 0x7c409c81af0492 0x1b3c03a82b10e72 0x8843f282610266) (w 0x21743de82b90f4e 0x944024877719f2 0x1b3a03fc12f01aa 0x96412d87a70c4e)) (q (w 0x1fc00d80d50092 0x29a410e83208267 0xcf42b889d90b8e 0x10542c68543037e) (w 0x23b46148bf10a56 0x1ef439c81330fca 0x1ddc67c885d0fc2 0x4bc06a82510092)))) (q (q (q (w 0x724360413380fe 0x6be14e81a311da 0x1e9c1698315073d 0x2c8420a81af04b2) (w 0x4bc03f801b0266 0x217467c80d504a2 0x932024c7770092 0x8bc33b407f836e)) (q (w 0x185206ac233175a 0x2f2429e412f94d2 0x129a099c223045e 0x1d143ee41af8966) (w 0x1ed210ec0950fb6 0xf9411d42218346 0x6dc0c1824d09e2 0x2afc4a3423b8a06))) (q (q (w 0x30c22d425b906e 0x76c0c2426188ce 0x133a158c3a30742 0x43c0d742b98912) (w 0x1c240ad86e6835f 0xb4e26b8b0e859f 0x2c9216ac5a30fc9 0x320c62042f184da)) (q (w 0xe2e180871e862b 0x98c0f8835f16b9 0x5dc5f6438d9936 0x39607284de82ef) (w 0x2e0a1b6c36d0e99 0x4c409b43e38406 0x4de13386a48263 0x2d4c150829f08a5))))) (q (q (q (q (w 0xffe2d1803087f7 0x13dc2ac825911b1 0x114e2678c2107d6 0x2d6a1fdc0e907f5) (w 0x115e16f82a109b2 0x148c2008a45128d 0x3c22b82030a66 0x96c16d890b07f6)) (q (w 0x96e16d82a1052a 0x222a1f5c3eb1001 0x1e9c3f5871306b2 0x2e7a200c8ed0fc6) (w 0x100222bc4d90006 0xa8422b4401812a 0x114a22bc3fb05be 0x191c489887f0876))) (q (q (w 0x2543ee8cef0c8a 0xf8c1a2801b07fe 0x1ba229c54911b2 0x114c5268a410a02) (w 0x16ac22b82030362 0xb7c16d82950542 0xfec09180e304b6 0x209412c87b884b7)) (q (w 0x16fc5b3880085b7 0xc034804087f7 0x115e27284ee88a7 0xffc2a9821d00c9) (w 0x5544ee864710fe 0x148c02b852b02a6 0x7dc1a08441023e 0x222c3f240578246)))) (q (q (q (w 0xffc3f587e30a56 0x1f40204065868a 0x876001815502c6 0xbac17384eb1981) (w 0x87403289e300ae 0xb6401f801b00a2 0xd0448a82311662 0xa540ce81f7023e)) (q (w 0xa84091800f04b6 0x1a941878cbc80af 0x3092032c25b052a 0x15a08fc90b0622) (w 0x47c03281f712de 0x51c2f340578246 0x71422c873e83ef 0x96c02b82e70036))) (q (q (w 0x15e1c6829f0616 0x6c10ec4591009 0x116402b88048463 0x15e1c682a10036) (w 0x29e407e814706ad 0x7dc51e40fd84ee 0xd7c02b80fd0616 0xa8410e40578542)) (q (w 0x136c12a8b7881fb 0xa7c15080fd0036 0x1ba07ec39f052a 0x1e3a0fbc83b0b3a) (w 0xa5415081f704d2 0xa8407e83350462 0x7fc29040fd80ae 0xa8414380fc83ef)))))))) (q (q (q (q (q (q (q (w 0x19207ec057052a 0x3f42d5830b1692 0x6cc2dc405780ae 0x164465240658716) (w 0xaec10184f90336 0x1942dc890906ba 0x6ec18585ab1692 0x301446582e513de)) (q (w 0x23fa07ec30b00ae 0x234427c873f08b2 0x19407e83630337 0x2d2446582e513de) (w 0x15c2d5830b180a 0x27bc0cd82e481fb 0xd742ec419b80ae 0xb8c46580650336))) (q (q (w 0x25ec177406580ae 0x69c27484e30337 0x19446588150342 0x2052032c0fd00ae) (w 0x138c27481a50336 0x194183830101fa 0x5fc1cb833c81fb 0xc1c180838d062a)) (q (w 0x2c4422c8c4c8337 0xac20d0c3070602 0x6841af833d028e 0xc0407e82b70336) (w 0x15e032830700ae 0x178412f82c318dd 0x3f660985b880cb 0x14e445b81491165)))) (q (q (q (w 0x16ec27b84ef0ae2 0x132c33981c10d4e 0x66e07e82eb0afe 0x66c0aa88b30619) (w 0x165407e8309091a 0x17842f284ab00ca 0x2432032c8c70db2 0x3f613481b3060e)) (q (w 0x92448688570415 0x9a40d98307182a 0x2dfc1cb85b88337 0xdc40cd83cd0343) (w 0x15c032837506ee 0x42c307890c80cb 0x68413481b3060e 0x139c1ba85db06e2))) (q (q (w 0x1ab45ec8ccc8343 0x9c413783090826 0x80e5bf85b904a2 0xc042e1814905cd) (w 0x139c101821d8382 0x1940d086d90a4e 0x1960328d0300ae 0x52c101c1c10d21)) (q (w 0x68c03288b3102a 0x9560a48b388463 0x87463c42778602 0x87611880650db2) (w 0x8741c081a10335 0x19603280570462 0xc1c085864f1219 0x80a085c2690366))))) (q (q (q (q (w 0xe8a0cdc1a50346 0x66a0d0c2631832 0xfaa0cdc1a10296 0x14b41d041a18876) (w 0xc043fe8203874a 0x66c3e280fd1622 0x3f4588830104aa 0x80a07ec19b0f8a)) (q (w 0x69e0d3830104ee 0x66c185811f0b71 0x42c29c411f834e 0x3f40cd805700ca) (w 0x5441734065834e 0xc2c08f81b3120e 0x5bc1c2406580ca 0x3f6185839f00ae))) (q (q (w 0x27342e3857107c1 0x42e0e981df0a12 0x16ac5a485b901fa 0x42c5e340fd8616) (w 0x16ac5a485b901fa 0x15c2dc840f0616 0x3f618585ab1692 0x18d2085c2751645)) (q (w 0x1c5c173810f0356 0x20b40b7814900ee 0x1fb40858a090da6 0x20043ca819d0616) (w 0x47e02b80650036 0x179420c858f0981 0x1ffc40385130706 0x1c5c03b885f06a2)))) (q (q (q (w 0xd140b787ed16ce 0x9d4369822f04a2 0x6c1a283a114ae 0x15c3ca80fd0616) (w 0x28220b7c80100ca 0xa3c172810b0292 0xc2c032816f023e 0xc2c23880fd033a)) (q (w 0x19400d845901fa 0x1942f8801a81fb 0x6a08fc0fd0217 0x1c5a0b7c06508b2) (w 0x1fb43ff880710de 0x2c6422c89150f2a 0x19400d811f0602 0xa6431e419b80ae))) (q (q (w 0x66c2e1814905ca 0x47c18080650036 0x201418088368293 0x66e08f816f19e6) (w 0x33cc0cd82991585 0x5260a4811f02de 0xc820b7c30f191d 0x16143e588370926)) (q (w 0x66e0ce81a309ba 0x5fa0d3c43f0861 0x3252101c1d51256 0x33140dd84eb042e) (w 0x87618282ac842f 0x2e7c0018b4f1755 0x16443e742318382 0x16dc2ae81bc84ab)))))) (q (q (q (q (q (w 0x6f612a84fd0f06 0x6f43c387d509f9 0x83c12e82530036 0x244424c41bd84a2) (w 0x94e41b894708da 0x320c0f888df073d 0x234c04542558496 0x5d413d8275147a)) (q (w 0x301418585ab1646 0x9762c1836e8117 0x301413ac25b05cd 0xac4b442778616) (w 0x94011402d805a 0x9664a88cc8047 0xa844b682250406 0x260a101c2c503aa))) (q (q (w 0x8960c5818f076a 0x1952143ccab09f2 0xa8417282e90406 0x8ee136823a8407) (w 0x159a13ac27505c5 0x139c2c642958a16 0x96012817e853f 0x2dba156c61b1031)) (q (w 0x3c10f42b783f2 0x7be0f981ee801f 0xa1a10fc16d047d 0x12dc3e3423f80b2) (w 0x35606a81f6850f 0x114a0e7c591039d 0x261c53341f7833a 0xb0e18d84fa8577)))) (q (q (q (w 0x12e216cc9871a2d 0x8ac09942ef8352 0x66e2c8819a8267 0x89a153c123054d) (w 0x22343f64227833a 0x35615b80d48603 0x26da15bc19d0585 0x21c15342c385ae)) (q (w 0x89e1328226854f 0x2e4a16bc4b10d69 0x66e5f889930336 0x3252183c72510a5) (w 0x2f22184c36b06ce 0xc241e785e3084a 0xc562c185070a0a 0x1c5a19ac3090bc5))) (q (q (w 0x5d42e14351821e 0x25041d143578b5e 0x424683438184c6 0x2d321c1c4a90946) (w 0xd5a1c2c6d3105a 0xd5e08580fd00ca 0x1f14085830b16b1 0x3f21c5c01b08b2)) (q (w 0x1cfc4fa810b052e 0x6c22c838b038a 0x2f3a14bc10b0616 0x19414b438b84c6) (w 0x9dc045810a852f 0x17bc07e408b8216 0x3f2045c08b0216 0x42c0458a57015e))))) (q (q (q (q (w 0x20fc55f406580ca 0x171c60383d1073a 0x18ac32d84f70862 0x15e41c280770c52) (w 0xc2c41686d316ce 0x201c40081ab0216 0x1940e0801b08b2 0x5d451e408b86ae)) (q (w 0xc2c2e3811f0596 0x275c63f40fd8216 0x1940e0801b08b2 0x13ac0ba88970216) (w 0x6ec04580c701fa 0x2d2414b800b0006 0x194085830b0b56 0x15e0a4805706ae))) (q (q (w 0x26a2032c0bd0af5 0x12c4379408b8912 0x133c2668489028a 0x31e3918794817b) (w 0x1a9207ec93b0501 0x3f45e9410b8f2e 0x2f9411d811481fb 0xb4c4a9859a823f)) (q (w 0x19b40fa80d5175e 0x35626b811f022a 0x99c2b28c450a45 0x52629b81f510da) (w 0x5d649d8cb90495 0x105c2b281930ac1 0x4fa0c9c41b0a6a 0x5e4350413f86fe)))) (q (q (q (w 0x140c1aa84ee82f3 0x9de01f83268357 0xa0602b88b705ca 0xa5e214841d0a3d) (w 0x272a0bac175161d 0x7cc127430b83a6 0x30243fc43559262 0x276c11986a486af)) (q (w 0x21221bfc8e10b42 0xac419e41938326 0x10d402e435f86be 0xe360f58b08870b) (w 0xe5e2d0823313b5 0xe762178b6b16cd 0x2f721d2c2650c39 0x308c69643cd84d6))) (q (q (w 0x20aa20bc269033a 0x93220dc5870b16 0x1e8200ec01f003a 0x107647c870b06b2) (w 0x4da214c58b17f5 0xa7c292413784da 0x15c024442f8a3e 0x57436940198032)) (q (w 0x5760e587170f56 0x72e26b89d5085d 0x16a14ac26d0529 0x10bc02dc58713ae) (w 0x30c06088768863 0x183c3d6857a8183 0x228a21fc58b0f2e 0x325400881a908d2))))))) (q (q (q (q (q (q (w 0x10fc00686a5000e 0xf2e1e586fe8353 0x10fe02c82091955 0xcf2220c58307fd) (w 0xd9c14e80d90c06 0xd9e2bd83fe81b3 0x62229c5831301 0x26bc42e44598b46)) (q (w 0xbb413a801888bf 0xb1c1ee446587fe 0x2b415a897e87bb 0x4ac1c883930426) (w 0x2b63048649025a 0x1b6a096cccf129d 0xad6390821382da 0xcfc1a0829d0561))) (q (q (w 0x2fc421089928563 0x33ec162810c867f 0xb162d0861508a6 0x2ee15180bb116d) (w 0x93410580890ec1 0x3e5cc8249001e 0x2e5c45b894518d1 0x3c13685390532)) (q (w 0x167c3ea82ed1732 0x2ec42e81c10032 0x1e7a007c2ed10ba 0xfc38040bb89ae) (w 0x18cc32086ab02b2 0xd2c05d89350662 0x45c4fb831305d6 0x1edc462810905da)))) (q (q (q (w 0x217402b80190b3e 0x55401f804088cf 0x95c32086db0d56 0xcc40c8863304a2) (w 0x14c02683130696 0x7140c482eb0232 0xb4417482e503aa 0x231408482ed0ad2)) (q (w 0x15c3db87d50fa6 0x119c00d885d0e96 0x642cf8935103a 0x117c4cb810a809b) (w 0x134c25582e10e42 0xff45848adf035e 0x167c47986d7117a 0x19a431b884b0032))) (q (q (w 0x231414783330c72 0x207449a814d009a 0x3c00c859f0212 0xba414c8276809b) (w 0x1d8421580e9038a 0x13426b893708be 0x15c176800f08ce 0x217400c859f0faa)) (q (w 0x10ac44a8c5c801f 0x3172007c85d001e 0xb4007404d97fa 0x2ec32981c509ea) (w 0xbb442e84d7126e 0x12ec302400f8faa 0x1bd40b086ea805b 0x56438b40538dbe))))) (q (q (q (q (w 0x42e1cb82c48177 0x6262998a171091 0x4be2c1812f0c31 0x19c06b82c90281) (w 0x27409d40d78016 0xd340c8409d8142 0x9de12c8aae8143 0x34ac06180bf0405)) (q (w 0x1c22061c2a11306 0x168c38942c58b4e 0xcce0cf895a8663 0x6a22fc5370a45) (w 0x71402644678c62 0x13bc0f08c5c809b 0x2a642ee857a88d3 0xb442d3804888e3))) (q (q (w 0x46408b8652891f 0xa9c0fe8aec894b 0x108446044a79666 0xcac64a8b5a8843) (w 0x142c53885cc896b 0xab634182ac896f 0x612032c0650b95 0x22449844b9857a)) (q (w 0xc2c25c44bb831e 0x2c3225ccc6705d2 0xa6469544c18912 0x12e612184b889ab) (w 0x224070812502a5 0x24e04983a2824b 0x136415e81370cd9 0x76c0738c5305d2)))) (q (q (q (w 0x9140438b590ca6 0x123c3c388f70112 0x1e1a26dc8150faa 0x79c26d848f113a) (w 0x1244093448f926a 0x182a093c16705fa 0x76435c42fd9122 0xc441724491833a)) (q (w 0xbc42818c8a89b7 0x13fc16c423b8476 0x9b411d42f180ba 0x137e15e88b68477) (w 0x347a273c0e31671 0x70454044e989fe 0x24617e809089e3 0x31bc19e822b174d))) (q (q (w 0x23da17ec1c10492 0x22dc07380571722 0x2fc47488d889f3 0x22dc27c82010e62) (w 0x2e8446c40bf80ae 0x15c45b80bf0056 0x15c46c402b8382 0x2f6c0f08c42817f)) (q (w 0x70402b86970492 0x2e3411788e289f3 0xa6427c81df030a 0x15c3d78ba309ae) (w 0x1d5c05f802b0382 0x15c62a402b80ae 0x1a5c14c813689f3 0x70427c413798de)))))) (q (q (q (q (q (w 0x13ee02b80bf0eae 0x195c3428b090f51 0x134c47a83d1034e 0x1ecc14683e103be) (w 0x79c364802b0f62 0x13ec12688f70446 0x69e02b87570382 0x9b45c6821d01f1)) (q (w 0x93447b8223034e 0x1d5c05f81c109f6 0x15bc4b441a780ae 0x1cc02b87a51262) (w 0x2ae02b80aa89f7 0x2fc45b830b1885 0x1d5c0e0824d11ee 0x87414644fd80ae))) (q (q (w 0x192146c057171a 0x31bc2b8857512ea 0xf840ef81db0c2e 0x13f405587b7051a) (w 0xac27d800303fa 0x93447b8223017e 0x1d5c0e081a700e6 0xc1407c402b80ae)) (q (w 0x9ac5c6829918de 0x2fc02b875704ca 0x13e405f402b8056 0x1d5c01581c1049a) (w 0x70413a402b80ae 0x2ae29380c880cb 0x2fe2ad855f1861 0x2fe05f8c8b0b69)))) (q (q (q (w 0x2fc10583651665 0x1b8c666811702a6 0x111c3778075036e 0x1124434891d0ece) (w 0x33fc13980851606 0x58c1c4815500a6 0x2a400f83f6817f 0x9cc58180bf0ace)) (q (w 0x2fe0b1808502aa 0x54c07cc0e70581 0x19c0d3c6e3022e 0x93405480a7003e) (w 0x1bc41c4815500a6 0x21ca105c163010a 0x33409d813d06f2 0x23dc5aa40cd822e))) (q (q (w 0x334371811902a6 0x21404d801f10d2 0x90c132826b199a 0xe240d38052803f) (w 0x58c04286f102aa 0x7c05280670386 0x2141c4815500a6 0xb0200fc20b02c6)) (q (w 0x1bbc37c814d0972 0x7c127820b0de2 0x140018163010a 0x54c22e82c08137) (w 0x1bc40aa80030136 0x1bc204dc163010a 0x45c0c540cd8582 0x10c213413d8232))))) (q (q (q (q (w 0x117407380af009e 0x26c09e8153019a 0x9ac666801f049e 0x14c377820b04ca) (w 0x21437881550712 0x2f3425f401f82c6 0x50406982cd083e 0x19c0d880af013a)) (q (w 0x6d40208ccd0382 0x14c37180eb00ce 0x89c00f80bf0712 0x5340b1808502aa) (w 0x10407c86f08083 0x46408b86e28083 0x14c0aa804102a6 0x1060b180850712))) (q (q (w 0x169422584210061 0x12e401786e707ca 0x93c1268931013e 0x1404286ef0df2) (w 0x46c0e18003188a 0xe240aa805302a6 0x7c05f8163010a 0x3a4160401f8082)) (q (w 0x1bc4020801f0087 0x10602186f0803f 0x1a2a021c5a70de1 0x7ac12c851702ae) (w 0x134c37d86fd07fa 0x13cc27a8ba109fe 0xba452d82bd064e 0xd402186e705ce)))) (q (q (q (w 0x7c3728867005e 0x54c08d80c7000a 0x58c04081550082 0xbe37a838900a6) (w 0x97437d80a10e05 0x9e4111822b05a6 0xc3c1e5876704a2 0x1b9c17382e905d6)) (q (w 0x168c2cf85a70e02 0x1bc437686e107fe 0x1b94017802102aa 0x46c0638003003e) (w 0x2040aa804102a6 0x861c4805302c6 0x1bc401081c50581 0x7ac16986fa8043))) (q (q (w 0x32e40fb402f83ce 0x1a1c0f3802f00e6 0x12c41a6843b0bee 0x220c17887030dfa) (w 0x10c4063830d07f2 0x135c54480c313ae 0x5540b180530df2 0xffc00f86e510ce)) (q (w 0x169c373859f0e02 0x1bd437883890042 0xd6258884e805f 0xd1442580ab0bc1) (w 0xff456f85f70cce 0x10a4186404183d6 0x103c02084ab072e 0x7ac01a87030b06))))))))) (q (q (q (q (q (q (q (q (w 0x1b9402986f9018e 0x167c38083ff003e 0xff437885a70dce 0x1bd4433802f0df6) (w 0x22ac04140358712 0xd408d816f035a 0x169c38086e7005e 0x1bbc37c83ff0b3e)) (q (w 0x8400f86f100a6 0x2e74186402f8712 0xb040d682a102de 0x1bc421386f10df2) (w 0x1bc402983ff0212 0x230a01ac02f0712 0x109a020c4ad095e 0x1c02021c3f90862))) (q (q (w 0x19bc1a9859f09fe 0x32fc02184a3111e 0x1bec26b883f038e 0xf4437286f10a9a) (w 0x19f40c3804108f6 0xf4c1ea804b0bd2 0x1bc437b86ed0dc2 0x1062b481130222)) (q (w 0xc32021c9a70991 0x277c02e899304fe 0x167c2d387010dce 0x10c21a843b0dfa) (w 0x1be422784a1093e 0x10e378838910ce 0x197c21980db0901 0x128c33386650cb2)))) (q (q (q (w 0x54c16f8b548097 0x26fc005807d1a56 0xff437d824109ae 0x103c373404f87f2) (w 0x167c2d3830d0e02 0x12c438189c90852 0x104021804b0956 0x23c02786f10df2)) (q (w 0x5541c488670212 0x198c23b84a28083 0x11e421640438cae 0x10426384c30086) (w 0xd4063808f009e 0x58c029802f0212 0x7c378886702aa 0x7e1c486f50042))) (q (q (w 0x35a010c0d7043d 0xbe08c821f08de 0x1d4a01ac05705e5 0x1b143bd87791136) (w 0x160c48c40418f02 0xd8c02b88710446 0xe8c09983248097 0x68c1b180570742)) (q (w 0x14e02b81dc809f 0x14c5f7822f1a5d 0x14e01a836300ae 0x12c027814712dd) (w 0x2f32025c03500a6 0xd8c02b8583045a 0xd4025c7630096 0x1dba01ac05710ba))))) (q (q (q (q (w 0x1242d381bf03d6 0x1dbc1438708809f 0x23e2be803080a7 0xc204dc41b0061) (w 0x19fc277409d84ba 0x28643b8030813f 0x2ae02b8c2f1795 0x12d205fca9d0061)) (q (w 0xaa066c05d10f6 0x146456802b80a2 0xaea069c1f502e9 0x229c085837f0a0e) (w 0xc8206bc58318c2 0x15145c4812f007e 0xc2419a85e1045e 0x12c27183b7192a))) (q (q (w 0x9a418e806e8097 0xe2c0f6406f8b56 0x252049c1a50126 0x36e01f82a10582) (w 0x3a615082c50129 0x3a408d83610561 0x56c01f8c2502aa 0x7c37540db81b6)) (q (w 0x3a40b3805081d3 0x36e01f80db01d7 0x1b241e681390619 0x1c740b381650e62) (w 0xcaa07cc0e9054e 0x1a445bb8381178e 0x2240b286e2822f 0x3e408b82a71786)))) (q (q (q (w 0x192a07cc155184a 0x1c7404480871656 0x29ac049806e822f 0x46c684886280df) (w 0x1ebc0ae87a5054e 0x2340b4815f022e 0xa7415280f900de 0xce410a409382aa)) (q (w 0x45e0aa80e102a6 0x2ccc3d281610e21 0x4ce0ae8139070e 0x1fbc40482d71019) (w 0x7f43a88345102e 0x28144318347054e 0x5209cc2a1053a 0x4cc09c86d5054e))) (q (q (w 0x1c7408b873b02a6 0x3e403780950126 0x55414e80db054a 0x40c0f18c92802b) (w 0x146412380cb01fe 0x3745ce83e9004a 0x140908a9d17a2 0xda012c8cf02aa)) (q (w 0x1b440a981850236 0x70c070824d049e 0x94695871d031e 0x544678155054e) (w 0x2141b2815c804b 0x55457f8bd117ae 0x942c3875f0d76 0xd7c35f830c804b)))))) (q (q (q (q (q (w 0x233c0aa8025089a 0x2f1c12a4025802a 0x27941df808504de 0x233c01280eb02aa) (w 0xfc0754025802a 0xd74142830c806f 0x27941df86270d82 0x9401b803f119e)) (q (w 0x16c40584015802a 0x15fc33886b116e2 0xfec1a285c70992 0x120c1d081df040e) (w 0xa2c18d8bc70736 0x9602b81550d7a 0x2c43c180ab10a1 0x94402b85a7037e))) (q (q (w 0xdcc2c983fb0746 0x94186817b07e2 0x55461280951a76 0xde00a801b007e) (w 0x2dc4058804f00a5 0x15c01b85a7037e 0x3ac00a801b012a 0x941864037807e)) (q (w 0x30940aa8d3b0d42 0x942d382ce804b 0xdc04a80eb00ae 0x1de44a685ea804b) (w 0x1b141a28b1b088a 0x9c413783a10f06 0x1afc0df80b104a2 0x55402b8a6b063a)))) (q (q (q (w 0x66a027c0950b4e 0xd3416b878304e6 0x2c43b787790d8a 0x2542d38015037e) (w 0x94027805102d2 0xc44273404f806e 0x9401b804f00a7 0x9ac13282ee804b)) (q (w 0x13e386878a806f 0x15c037c5a30091 0x6406180488127 0x36e47180308157) (w 0xc202dc4d700b5 0xa7401840eb8532 0x40e2c3803081f3 0xc208bc58b0061))) (q (q (w 0x15ec01841338aee 0x4f626b80308273 0xc20a3c56909b1 0x160c01841578ae2) (w 0x5d62c4803082df 0xc20bdc2a10061 0xa8c01841878b0a 0x69645c80308337)) (q (w 0xc20d3c5691259 0x277c01841b192d2 0x7de516803083bb 0xc2103c7cb0061) (w 0x1d0c018420b93ee 0x91e41e80308487 0xc212ac63b0061 0x2bec018425d95e6))))) (q (q (q (q (w 0x9ce2b4859484e3 0xc2143c59b0061 0xa4018428d935a 0xa6665580308053) (w 0xc214eca510061 0x193c01842a19792 0xa9667e80308547 0xc2158c55d0061)) (q (w 0x168401842bb8ebe 0xb3630a8030858b 0xc2167c8750061 0x34ac01842f393ae) (w 0xcd62628030864b 0xc2116c22d0061 0x28dc018434797fe 0xbb62b482ec86bb))) (q (q (w 0xc21afca890061 0xc3401840b5816a 0xd8e3cf8030861b 0xc21b9c56919c5) (w 0x22c4018405980b2 0x116022803086ff 0xc21c3c8470061 0xb0c01840838106)) (q (w 0xe2e4b680308587 0xc21dfcb610061 0x23ac01843cb8c1e 0xf8629f803087ab) (w 0xc21f2c569121d 0xb4c01843e98d66 0xfc632a803085a7 0xc215fc2bf0061)))) (q (q (q (w 0x85c018421d843a 0xfde6308030842f 0xc21ffc5691981 0x8940184315862a) (w 0x80e1018030844b 0xc211fc23f0061 0x8c01841bd837a 0x103e2b484648047)) (q (w 0xc21cbc3970061 0x36401840c18182 0x436086803081b3 0xc20e5c1cb0061) (w 0x354018441b8852 0x108621f803081ab 0xc2214c4530061 0xb401841a98352))) (q (q (w 0x4be0978030805b 0xc2218c4d50061 0x11c4018443f963e 0x42e0858030888b) (w 0xc2061c0c30061 0x4dc018444798a6 0x9061208030826f 0xc2224cd4f0061)) (q (w 0x1aec01840cd819a 0x35e06b803088a7 0xc2025c04b0061 0x940184015802a) (w 0x2ae0558030804b 0x115a018c05b0061 0x1e5202dc6a5192a 0x18cc43f832d0b52))))))) (q (q (q (q (q (q (w 0x10741c886410c8e 0x58c1e188731652 0x79c0a5801907b2 0xc145d5801082c7) (w 0x2c1738a81061e 0x31f422340e781ce 0x67448f42e78382 0x1b742a388068787)) (q (w 0x2a3c34943d986ae 0x8040a38b9e88af 0xc47b81c108bb 0x1abc2e94465810e) (w 0x11c65b485b688df 0x2c4400fc167003d 0x10ec4d44481971a 0x1e0439787828943))) (q (q (w 0x12744598322895f 0xe6c58d8cea8647 0x8f21cdc1670ee2 0x1dea11ec1b704d6) (w 0x217225cc70902b6 0xe8c61784c39a76 0x1dc4362870906ee 0x5540b3816502b6)) (q (w 0x30ba1d1c6e70ef6 0x2b1c59183a106e2 0x57c3bd43718886 0xe8c0aa83710d8a) (w 0x5860b0877a898b 0x13160b084c50ee1 0xc7418c8323007d 0x5a43b889b51a42)))) (q (q (q (w 0x1c243bd83a302aa 0x19c6134319898a 0x29609880a502a6 0xdc2cf82f70f0d) (w 0x54c61380670146 0x5da098c0850efe 0x20d40988135029a 0x12401f8085014a)) (q (w 0x1dfc3ba8a1b0076 0x131438483190d8a 0x127201dc1550746 0xe456a89c9149e) (w 0x299461340a58066 0x2145278153006e 0xdc3b3849c8263 0xf7451741358efe))) (q (q (w 0x2b540a683cd026a 0x29401f80850262 0x2963bf803b02aa 0x1c240b083710ee1) (w 0x1b9a052c155014a 0x178a098c0a50972 0x26d46758c2f058e 0x59c3bd413586ee)) (q (w 0x1b9c01d81350ee2 0x1b1201dc131014a 0xbba01dc03b0632 0x9bc04288a90702) (w 0x1b14052c03f02fa 0x1dec0ad815f0dce 0x4c638481550efe 0x1c2409881610ee1))))) (q (q (q (q (w 0x8ac20f80a68263 0xb2c0c3849d079e 0x1dd43bf8139088a 0x1afc24e41359532) (w 0x4c40aa8d210d42 0x4ec2d1813482b7 0x19c25388731716 0x2b5439589a3043e)) (q (w 0x1240aa87750efe 0x1b1404284730076 0x56c3b8877b02d2 0xee09880cf007e) (w 0x4a415e8aff06cd 0xcc07080ff0202 0x1240aa80cf0076 0x5a4362808508e6))) (q (q (w 0xfc0ad87710ef6 0x160412540338262 0x1dfc0198037049a 0x1b1404284730eea) (w 0x56c3b8877b02d2 0x1caa019c131007e 0xf344a1826b123a 0x21423980330072)) (q (w 0x56c3b881690d8a 0x4c40aa877b007e 0xee0ef84f28067 0x1b14617839b10b9) (w 0x1dec0b3877102ca 0x19e09880330dce 0x19a067c44f0265 0x59c3b881310986)))) (q (q (q (w 0xce3bd80330dce 0x1fda033c3510fd9 0x252070c721021e 0x14141ea40ff8b46) (w 0x4a61f38b448203 0x1eaa05dc1670175 0x2ee07480bb18b6 0x17d205cc0b9011d)) (q (w 0x1cfa098ccef04b2 0x4d604380890e3a 0x4ee1e384e50b69 0x149c5888aa30825) (w 0x262427b85070906 0x18642e385c90bbe 0x264c0a382d882b7 0x51a048c4ff0122))) (q (q (w 0x934124868f03ea 0x24429584b482bf 0x9cc2f04091989e 0x7040af8b7e82c3) (w 0xef4286898682cb 0x2c940ff814682ef 0xdca0bec1db151a 0x23da0fac303062e)) (q (w 0x53c03788b70672 0x16a0ffc03f029a 0x1bc0e0889d0456 0xfc0be83430682) (w 0x5fa02dc1ff03ea 0x7c40bfcc950276 0xfc0be81f500b6 0x7e4622845e80b7)))))) (q (q (q (q (q (w 0xbc4295814707c6 0x168c37841f580ba 0x16e22c805b03f3 0x2e6208ac23b0229) (w 0x1400480070386 0xfc273806e800b 0x2e7a004c05b03f2 0x2240438245031e)) (q (w 0x23f422e8b3a80b7 0x4ee271813a8387 0xf3a0ffc0890429 0x85624b8591067e) (w 0x69a004c0ed0011 0x264c1828bb90122 0x246545894709fe 0xba2076c13b02c9))) (q (q (w 0x227460a82bd0ade 0x58a0b2c1c10d2e 0x2dc47a837d02c2 0x146c0f0817d051e) (w 0x2dfc422818d028e 0x2240a7868f02ca 0x23f40af82eb0ade 0x1a5c44e8c15049a)) (q (w 0xac004813b0382 0x214c3ae40898126 0x173416382eb01da 0x1f9469384f70b8a) (w 0x57e3678a8b0122 0x2243f481270eb9 0x19d4324891302be 0x12cc21e84cd0cf6)))) (q (q (q (w 0x1f6c3ee86f10d9e 0x1bc01585a30e26 0x22604980090e36 0x57e34b817d01d9) (w 0x1f9432e80610739 0x1fa412d809100aa 0x1dc12b81270c46 0x6b421e815f0eba)) (q (w 0x1bc400c86cf0236 0x2438d87db0fba 0x156049802b0112 0x70407688fd02c9) (w 0x1bc2d180548113 0x10d44c983fa80ab 0x264c5dc82148123 0xc3c04440ed9222))) (q (q (w 0x1842a340898d2e 0x1d743ed86cf00ee 0x19bc47285a30fca 0x244241871b099e) (w 0x126c076808912a2 0xac09d80550012 0x15663e809300de 0x248414181d3081d)) (q (w 0x12400c82ed03ea 0x15404982390512 0x13c402d40618b46 0xa9c20786d116a6) (w 0x4ec02480190382 0x24c19980610036 0x2d6203bc5a300aa 0x2260e088fd08ca))))) (q (q (q (q (w 0x2bc45b88d10add 0x7040448c97174a 0x1ef402480191a46 0x1dc13682670b46) (w 0x15409d80610036 0x251c18284b480ab 0x120c21a81a100ba 0x46c4e4847480c3)) (q (w 0x12c419887eb02da 0x1de00c84ab0966 0x32f416f821116a5 0x64037813b081e) (w 0x331c20081c88113 0x53403b86c1035a 0x2240dd82df0656 0x24c1ad840f197a))) (q (q (w 0x8e403780550276 0x22600c87dd0fb6 0x17341ff83db18b1 0xbd429384f7008e) (w 0x10ec10c8bb505d6 0x1dc3f282591102 0x68c0ce820f03ea 0x1f7404a80190112)) (q (w 0xbb42d587370fb6 0x2402a806f0056 0x9e412940778126 0xc14662864c8113) (w 0x1da048c13b061e 0xc0e140778b46 0x4ec073809118ce 0x70412783e511fa)))) (q (q (q (w 0x24e02a808500de 0x8045ac8c6909bd 0xbbc049866d028e 0x23f41f28b03049e) (w 0x4ec0e08085047a 0x7e202ac06f00aa 0x154004801b00ee 0x10744ac87b88013)) (q (w 0x1de293855480ab 0x1e2a049cb0b0999 0x1baa02ac055083a 0x103420881450a96) (w 0xf3a057c3eb0912 0x4ec0fb40e78276 0x4609d801081db 0x1a006c13b0019))) (q (q (w 0x4ec50740078276 0x51e09d8834824f 0x286a0afc13b14d1 0x4ec0c041618276) (w 0x59609d85b882c7 0x1120bec13b0619 0x4ec45540458276 0x63609d85b28303)) (q (w 0x6120d0c13b054d 0x4ec19541858276 0x6b609d8314834f 0x432096c13b0259) (w 0x4ec2b6410d8276 0x6a609d81a88387 0x4ba0c9c13b0325 0x4ec21f412f8276)))))))) (q (q (q (q (q (q (w 0x7d609d84b48393 0x4da01bc13b006d 0x4ec06641378276 0x29609d80a4819b) (w 0x182002c13b0009 0x29c38d40618276 0x21841ca807302aa 0x1a2c12c8649115e)) (q (w 0x150411a861b1002 0x33143d5801b045e 0x169c3bd805711ea 0xefc07384d307ce) (w 0x11ac0a3815f0fba 0x1f1415885c505d6 0x109429387ff02de 0x6a053c2c50542))) (q (q (w 0x2ec61e834b0262 0x1e5402b83110f56 0x13ac46d87170a4e 0x39c3ee812f0486) (w 0x1414400809d02c2 0x1f1405384f709fe 0xb1415084250f2a 0x29e2d387ba813b)) (q (w 0xa42097c4350199 0x1eea098c3ad0756 0x12c44de413b8b3e 0x10d43e1871b0262) (w 0xc440fa80cd09ba 0xf544a388850fae 0xe9c27f821d040e 0x1efc053877300ae)))) (q (q (q (w 0xeb41d5809283ef 0x1c006861e8127 0x1c3c20d89970022 0x12ac25884b30fae) (w 0x1b2c0b48093000f 0x1e8c1d3818d0f86 0x1efc053877300ae 0x1c3df4011886a)) (q (w 0x132424387ba800f 0x1c251888f0cde 0x1e3df83ad0756 0xe2c3ac81eb0f19) (w 0x145c08481e70f22 0x195c33186850952 0xebc1d583a9177e 0x1efc0538773075a))) (q (q (w 0x4ec3e940938f92 0xd1a0f5c1f70277 0x19e414341f781d6 0x1c9c0768b0703ee) (w 0x9c44d785350022 0x1dcc1d3813d0392 0x11ba008c1eb014e 0xd3430d857f0d06)) (q (w 0xa543c688370eb2 0x149c0fa82c3061e 0xebc10e872700ba 0x29c3b980570f46) (w 0x4ec00887c90fae 0x4c4258886a8023 0x1f5c00884350f86 0x460f584830f7e))))) (q (q (q (q (w 0x7ac1388093000d 0x26a2003c7c3086a 0x1c0c686cb02d2 0xe9c1d583a90fa6) (w 0x29c3b980570f46 0x1f0c0f584350906 0xac4662825c800f 0x1c27f83e1072e)) (q (w 0x1dcc1d3814707da 0x1e00881eb014e 0x17408681db0561 0x4ec27f821d1326) (w 0x29c3b98011000e 0x4612e8246800f 0x1f0c21d801f0115 0x15c3d183ab0752))) (q (q (w 0x1c3e680a70ee6 0x38c26d408b8dda 0x1dcc3dd817b0116 0x54a049c13b014e) (w 0x1eec045816b01c6 0x12a46a281090e1e 0x1f0c41886570cc6 0x1e341d683ab0752)) (q (w 0x1c3e687bf0126 0x5f2003c0a70ee6 0xfc3e98ccf072e 0x167c0b580e3149e) (w 0x29c3b987bb0116 0x1c3c08484a30956 0x1f5c1d684a9021e 0x24c3c687c30262)))) (q (q (q (w 0x10cc32b86630f7e 0xeac1d4800700e6 0x1c2d187ba800f 0xd8c05c8142800f) (w 0x62c14b87650336 0xecc202877d0a3a 0x22e06189bf161e 0x1592049c3650535)) (q (w 0x3bc26540a7831a 0xcbc303887f0256 0x15c3db80e10696 0x55c17140b98e42) (w 0xc3c4db81bb1556 0x1fb2076cb7101c3 0x169c01940ef90ce 0x43e04a8057021b))) (q (q (w 0x80c52584150065 0x10140aa813f0106 0x2dc16e810c8107 0x2540cf84bf0106) (w 0x65c0a781510176 0xf4054808100fa 0x1c6c1f68155186e 0xf608781d11222)) (q (w 0xac4040c30f0219 0x7441f98095007a 0x171a01ec1d1077a 0x11b404a85070102) (w 0x2a2c3bd403d807a 0x254028801f0b4e 0x74201ec10f007a 0x17342e381870252)))))) (q (q (q (q (q (w 0xf40e981db03be 0xfbc0c38498807b 0x75c0ea80a90b8e 0x9ac0428c1d049a) (w 0xf408781550e36 0x30744e9824c8103 0x20438d826b010a 0x93201ec10f007a)) (q (w 0x414059803f026a 0x17340f181df020e 0x5540ce828b034a 0x300a040c03d063e) (w 0x112c1db838701fa 0x28c158842302be 0x21460e81b50152 0xfc24a831f0072))) (q (q (w 0xe601e808102aa 0x1f143d281690d99 0x204316810c8103 0xfc38380950072) (w 0xc2a01cc03d02aa 0x9446d408181c6 0x2041ae8083812a 0xfc01c81df0562)) (q (w 0x41201cc03d063e 0x9340f181510296 0xc7c0ce81a50b9a 0x2061ae803e807b) (w 0x1242051c1b30b31 0xf2c12381df035a 0x10a40b782b10926 0x744ba40a9863e)))) (q (q (q (w 0x141c0db861703ca 0x7601f831f007a 0x297436287290001 0x169c02881bf0962) (w 0x24c419488db0162 0x185c4ba8003004e 0x173400384830092 0x74c134826b03be)) (q (w 0x204054801d04a2 0xc7c01c80ed0146 0x18c2794001807e 0x76283830f0376) (w 0x244415b83c10931 0x722013c27d117e 0x67461b854f10ae 0x8b46788001004e))) (q (q (w 0x169c020403d80ae 0xa140248039122a 0x27a020c057007a 0x1b040ef85c702ae) (w 0x6740208361073e 0x10601e831b00ae 0x9a4383814b00fd 0x105c31740418082)) (q (w 0x165c4034063833e 0x1e0c24180fa80ff 0x2c40df8cf10d8a 0x18c00d807f0b4e) (w 0x18e01380570092 0x18c13d83d71265 0xe40ce819f0082 0x10601e831b0002))))) (q (q (w 0x5bc61b86190e91 0x9c01e80410852 0x142013c0010636 0x10d446e84cf1472) (w 0xb1409383450772 0xe4094849908d6 0x10a461b8483004e 0xc3c175816f0796)) (w 0x9e000844903aa 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,136900540309618),(2,1085466477988216967),(3,67),(4,115),(6,98967590600843),(7,136355213697144),(8,134155586969714),(10,76171514168215470156292129),(12,1523798),(13,1425454),(14,16711606441),(15,83569393803297),(16,544757696257672149703024844939),(17,842273745229897842),(18,9298280538107340922913),(19,1139547610627252338),(20,842274297670066290),(21,12886401088),(22,1139527816330846322),(23,66498926686394856798036107),(24,136904969724018),(25,12214255649),(26,16980123835),(27,810745251450986638),(28,136900539990049),(29,108863530803366),(31,1425561),(33,12359732910584870133834),(34,6936818041063652671602),(35,36271648728984866989113378),(36,1491030),(37,5132066197616287397210596090118258),(38,9150666048727602610311),(39,76171182126824896995754048),(40,1572928),(41,136901480013977),(42,1135012671697158205),(43,1581239),(44,846779546564911218),(45,97318524305551),(46,136905372598445),(48,75262384536029950613594193),(50,1121499123901980847),(51,85768349900827),(55,1491059),(56,1058442131310518414),(58,96768768483463),(59,1657454962584387632),(65,9298280538111904464929),(68,9187564017384233828497),(69,581900129525228999384742543474),(71,124258908258418),(72,136901614297260),(73,842272646657949843),(74,704545),(75,596747853951963501626255376520),(76,114910240563337),(77,1103481422830567538),(78,76473745623119682037760096),(80,1139547609016713330),(82,106113610752145),(83,8892393609601316421777),(85,15167537238),(86,4828266520858411948027147656697672910753734682),(87,343044507442738791097504042909011120873504),(88,16912924796),(90,129206173671538),(92,337590517240401852159060156529838947303449),(93,105563586494497),(94,106394769969700992501547040),(95,842266599142613106),(96,1139547605325471858),(97,124257364795506),(98,116010826260627),(99,864793393237540897),(100,13355929156955450859567),(102,9187564034978768814194),(103,134155586125907),(104,106697038655912803757285450),(105,9298240006267967234221),(106,9150643505440161595506),(107,1139547610090471538),(108,9335151511560057692274),(109,129758144053362),(112,136901479964786),(114,824242854582894678),(115,116561924391106),(116,105563317084184),(117,100617462112370),(118,136900539990106),(119,105563317551137),(124,102816485367922),(127,942113),(128,1139547609419554930),(129,136905640812658),(133,1139547609688113266),(134,12214525985),(138,1085496714893582508),(139,139104664068210),(143,1085496717980631215),(146,6862977013326143496327),(150,6899906538517992513686),(151,9187564034976084017233),(153,134155586912370),(155,1085468677548400754),(156,134154512908402),(158,15772442738),(162,1134990677303369817),(164,132506923163821),(173,626472924513765502813063020576),(174,105563586428961),(175,1121515617918664857),(176,1139532215182966941),(177,76473450484225000609128593),(178,828762948831117480),(183,139104933027954),(186,139104664330354),(187,136355549569192),(188,869290946961055897),(189,102816619585650),(190,98967590600818),(191,98967590625448),(192,842272097640358027),(193,132505111232681),(194,98967926169768),(195,136905641074802),(196,1139543212648317149),(197,873792345753075846),(199,124804368777350),(200,155186539079191546771280519075977541050402),(201,1139543212648317108),(202,14905419600110310195234),(204,873793445264703622),(205,100617327632498),(208,102816418226315),(211,98967590600871),(212,626464158805286995980201558130),(213,132506990690473),(215,12765583798203610259485),(216,842273746773524594),(220,100616656593031),(222,55615015434296727601291309),(223,15704965226),(225,76473450376141908490027165),(227,1017922379652120710),(228,1058465223135477874),(229,9187537013380602036338),(231,1121528810917191853),(238,1121511768218574962),(244,1360122824748253201),(246,873804443132747949),(247,132502896615563),(252,10201489432),(255,11745443975),(258,837765199746654346),(259,1121528812863660146),(260,1053937981860438154),(261,101167351881842),(262,1053944579064422538),(265,1116981228810993680),(267,9187500966439627841650),(272,9335174029561348718773),(274,56524034345510701504708722),(275,52896887902249042893193350),(278,1139547610694467698),(280,1017915782649471149),(285,132506923163817),(286,11745435793),(287,6936818045460558168178),(288,129203757432946),(289,124259646742642),(291,134155586928754),(298,1121515066753458290),(302,124259378307186),(303,139104060121269),(304,14832787611),(314,1121499123901980838),(315,279805884528870633537433624608),(320,9150409318259739656342),(326,129208187158642),(329,8855491099955487432747),(332,846779546565165170),(334,842274297670320242),(335,130304208887976),(336,1139547610761625714),(337,138555109695602),(338,1098993770350174322),(340,66498926925102680015872140),(341,131953610063959),(342,1022611016632481673851699683375),(343,16644964464),(344,1139547610493157490),(345,52174511276858908223245567086349860904),(346,1116981226327212048),(348,12986944724889504055321),(349,1121511768487010418),(351,115461405974642),(352,100065759387672),(354,1139547609687883890),(358,1139547609419415666),(359,1139539910623404146),(361,129204025901170),(362,16107069552),(363,4612194984015663161404),(365,9298239982621621100591),(368,1135043453593067613),(371,100617059197024),(374,2031731),(376,136905372745901),(377,1121520564311597170),(381,3579082722149448949774),(382,8375664083211715469482),(383,124258102993071),(384,70729244699794435790561327),(387,34155733468816078933450784),(388,1139535512979595432),(393,16644276252),(402,124256760512626),(409,1080969475833340048),(410,1032495794575179479632694444058),(411,16644923619),(413,124257096319111),(415,136905372573872),(423,9187564045974153863337),(425,106394327428017445808078936),(426,8633913992245639692430),(427,138554169589835),(431,1058446529088503922),(438,139100771729565),(439,9335151511563211866289),(447,58639839069354975934070898),(449,856711332602670283501880361034),(450,136905372311633),(451,107214867447922),(454,13355924648408021164079),(455,11806425149670160793647),(459,1139547609687761010),(460,819738701575430231),(466,1058442131310518411),(477,14942313105852063088706),(479,1139547610090733682),(481,9298244509315087335593),(485,16376160370),(490,1139547610493419634),(492,12323560076996602986510),(494,139102986379445),(500,6899911046514525421682),(501,131951596798041),(503,136903225057464),(504,846779546565034098),(506,455612715245090992391564951686),(507,134155587002482),(509,16107307089),(513,15705284811),(515,15705137290),(517,183624683593798),(518,128653061865561),(520,837753100084912186),(525,1139531664151781490),(528,70729097265501268822294642),(531,136349643104280),(532,1139547609419292786),(533,873799495061749898),(535,1058470170803470504),(536,1017914133247574130),(539,1585320401255899168),(544,139104933027927),(545,139101174341777),(547,100616455217266),(550,869297544567718041),(552,76171182140358783877128334),(553,1121515066619011186),(554,1139547609688113333),(555,37782326473739374294351901),(557,14228807826),(561,1597526),(563,52592442585815373532561440),(564,1117024664151335078),(568,616564566208213217819733966880),(569,86321931640974),(576,7084360466806670032929),(582,16644243545),(583,1117021362931564587),(590,819754099772031030),(592,4169401058205691854880),(594,1116979029653635192),(599,827016490425706836343770366006),(603,1121528812863619241),(605,70730536107031019956355210),(606,139101979648157),(608,240188176272914189469111025689),(616,1085495065290580110),(622,9187564032778806075537),(627,101167352111257),(628,9298280541963685331115),(661,136905372442797),(678,32342381650910976496066607),(693,1017914133113397382),(695,873798944500670602),(712,16712081603),(744,14020088509751939129436),(756,14351864145614343323654),(761,15089887040847405711394),(764,3547451),(780,1121530462466408600),(784,1022417731935420554),(793,3383611),(804,3547457),(808,15052993570294320398402),(809,1116972981198831736),(816,2842945),(833,3383659),(836,1117024664151253158),(843,101167352119471),(844,101167352119342),(846,12987070831177367224352),(852,16913465468),(853,11806208973589243494429),(856,3416445),(860,8633913992795529773222),(863,869290946692645017),(865,1121523865061089449),(867,34156102444244243623182365),(875,2031706),(881,684627416971264024),(898,8633918497494601515146),(908,1085468127255666827),(909,105563317993505),(917,819735405792378934),(918,37783211944481459865616416),(924,98967590600790),(934,103366643826845),(941,279803768724232382947443425350),(945,139104932995265),(946,8707921672960839467182),(949,100616656593046),(950,1139544862318100653),(968,1085468127255675049),(1037,114852565058373786924490781),(1049,12323542065895017365574),(1051,136905574195384),(1052,30908242657111673064529238687224348704),(1056,3383599),(1057,2892091),(1065,11806425149669892284448),(1066,8855301932278463569979),(1069,16644489303),(1070,2031798),(1080,139104596893867),(1081,16913244361),(1084,3579082722150455705617),(1087,3514721),(1091,109412398870107955571154991),(1092,13356005721448725102683),(1095,3383643),(1097,14832705692),(1100,96721223730091791860858912),(1102,100617126535338),(1103,9298239962829606625341),(1106,1414228693312036890),(1110,12886392896),(1115,100617260753046),(1117,96768431890447),(1118,2031712),(1121,14315123807345938333762),(1122,16644522042),(1133,12214599767),(1134,1491040),(1138,3383631),(1139,4169401058205691543566),(1146,127556637876399),(1150,1597606),(1161,3481969),(1162,16912711773),(1170,3121515),(1172,1135037413930401964),(1173,102816753819802),(1176,8633913992245169733770),(1178,9150639005139001606187),(1181,129207784038539),(1184,103915594293390),(1187,136905372663992),(1194,14020088508102268911676),(1198,7084401006900703273116),(1200,1116998273120706712),(1211,29319845722916825407553568),(1216,136905573990569),(1219,1900739),(1220,139104597278893),(1227,1139543211641249949),(1233,693638465322098827),(1236,3579064711052293357600),(1245,1589839395724034140),(1247,8670987639222433071242),(1249,11806208973589042167833),(1250,616566981956874076480680189984),(1251,7181434955),(1258,136904366031017),(1260,136905574195416),(1276,9187577551823354388658),(1290,1139543212648267957),(1297,11806353092076122865689),(1306,37783211944482009621430304),(1309,13023964301730452537376),(1324,1044959370579132584),(1333,1121502421899804825),(1337,11806479192865622130720),(1338,11806479192865622065184),(1367,34155991763778153507848224),(1381,12765561280206010277917),(1383,96768768458887),(1388,76473561164692741804105885),(1396,4464548965583463874585),(1397,122105197422654854925770786),(1407,14564352146),(1411,14564352151),(1412,1630361895557619754),(1414,29319845736440270149992480),(1416,98967590600800),(1435,8633913992245169840270),(1455,1121528814205796553),(1464,1491034),(1477,14832787602),(1482,9298244509318241452204),(1484,8892204438074592379026),(1486,102816283992218),(1497,85221144526906),(1499,1585329197751664672),(1500,14295900304),(1503,1504261105521393734),(1505,96217066496016),(1523,130303873360038),(1525,1053944579802652841),(1528,136905372827824),(1543,1053925882802675799),(1546,96768768655499),(1560,129758144512204),(1563,14564303000),(1571,977396031527518352),(1591,101167352135855),(1596,1116991675178483832),(1613,869297544769167533),(1617,500184299868763656465291255862),(1631,124257096245382),(1634,1121521114201645228),(1638,810742502202212376),(1639,824254950418882710),(1655,11806425149670160719904),(1659,623985859804967667872587481233),(1680,106115020071065)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2076594 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x9a01ec25d077d 0x5bc61b83cb0392 0x722013c0010852 0x17041e58001186e) (w 0x169c257877a8083 0x1041e184f307a2 0x9c02480ed11ca 0x1060ed81d503c2)) (q (w 0x169c058869d0ef5 0x10433780638092 0x3b401c80270906 0x1e0c1f68b5e8083) (w 0x15fc0c385d10932 0x7242e389290f02 0x1a7433886b10a0e 0x1dec3ba87890962))) (q (q (w 0x169c61b8483033a 0xe407680490082 0x7600e80270002 0x10625889bb0d39) (w 0x2c203fc13d13a9 0x6fa040c02701c2 0x169c3c1852900fe 0x26042bf84890082)) (q (w 0x10602482c10092 0xd3c05e85271375 0x12c402084b7086a 0x1244c081870afe) (w 0x4013801d01c2 0x236c07680810072 0x1aaa000c0e10092 0x1e42f4401d82b2)))) (q (q (q (w 0x19ba013c00700f6 0xd4c269813d055a 0xb42558527077e 0x168c15782c50542) (w 0x1f941a68855104a 0x227a01cc3450712 0x82411482a10236 0xfc40618299027a)) (q (w 0x169c157878300b2 0x1e6c1a287e50b46 0xfac11c80390083 0x1a0c58440399002) (w 0x1ee0c48a1480f3 0x12ac258810b0f11 0x169c0df83fd0086 0x2efa021c0490906))) (q (q (w 0x6fc23c84af025e 0x10c02484830b4e 0x10e037885d0002 0xc408f80d302f9) (w 0x1fe000822d027a 0x236c037885d0086 0xe6446e40438092 0x2dc40248043007e)) (q (w 0x1be20480e68087 0x250402f84030281 0x1ac043816b0232 0x5f202fc03f03e6) (w 0x1ae1bf836506d2 0x202c15988430d39 0x6c6778293015e 0x9440e681bd0d2e))))) (q (q (q (q (w 0xb445398a7505d6 0x2061a6832900ae 0x21fc26580610179 0x16ac4e280810c8e) (w 0x14401284b10002 0x123c159408180ae 0x17e416885cf0102 0x175427080190b3e)) (q (w 0x1ac42eb821b039a 0xe441c984b10ce2 0xac00f867b0c92 0x20dc3cd408180ae) (w 0xf2c44c8081118a 0x17541c8857f05d6 0x15c015801f0962 0x19c4358867b0c92))) (q (q (w 0x10d402e879a8103 0x7745df84a102fa 0xff4251844f08f6 0x1e6420888c50002) (w 0x12c400c8081069a 0x239402b802b003e 0x102040c66f111e 0x13a40f8801b10a6)) (q (w 0xe541288329198a 0x8c567404185d6 0xc4c4b0837f0842 0xbac1ca82510082) (w 0x16414c83f107d2 0x15c2e7834506b2 0xaba011c0c3076e 0x2e742758217172a)))) (q (q (q (w 0xbac1288109053a 0xe441c983351132 0x5ec06183b70046 0x19ec33886490102) (w 0xac00f84b10b9e 0x4030402380ae 0x8c26684cb091a 0x12c402b802b003e)) (q (w 0x1b0c0ec8274803f 0x1ec0c94023861e 0xe440e682b28083 0x16632485f90726) (w 0xaac03dc1c1088d 0x20601f82d50fca 0x230a04fc0070775 0x1c32840a3800e))) (q (q (w 0x2be00385e88153 0xaa003c0070321 0x2403f402b80ae 0x2ce08b80d880ff) (w 0x6fc05888390f05 0x2de02485a7115a 0x77418280c515fd 0x15bc45b40bd84aa)) (q (w 0xb92062c2fd03fa 0x34e0bd8029047e 0x245410b8ae91055 0xd140358b9d0e06) (w 0x34c0dd814d01c6 0x1f6414e802905ca 0x30c02b87b902f6 0x18840d84029900e)))))) (q (q (q (q (q (w 0x1ae0918121029a 0xa43548cc5173a 0x8da014c17b0186 0x9941d2806908a2) (w 0x33a034c1f303de 0x25c07340cf8afe 0x4e00980dd0196 0x83204bc3870315)) (q (w 0x16943ba82ff137e 0x62c1d983b1031e 0x83405a82048197 0x63c065809705fe) (w 0x25e0c583b30762 0x25c11285a308c5 0x7640d340cb8316 0x71c4c384f503e2))) (q (q (w 0x3e404740d38762 0x25c2d283b501a6 0x32c395818f0316 0x22741b5895c812f) (w 0x15c4388ad90bc2 0x1a62065c1c117ce 0x221a069c25115d6 0x4e206cc955124a)) (q (w 0x296206ec2c7057a 0x76c0c240e1827a 0x82076c24d049e 0xde400640218232) (w 0x74c01d400d86f6 0x3e602b81be8077 0x3ee13c827f02f9 0x51437884410919)))) (q (q (q (w 0x262466640fd8dea 0xfaa082c98108aa 0x141403080cb08ce 0x13dc4c086ef13b2) (w 0x331418282eb0b8a 0x51408281f907ee 0x123407e85c90dea 0x15c37580e90906)) (q (w 0xa62030c6f10582 0xaea07ec305053e 0x3f4025892b04c2 0x4161fb83090bc2) (w 0x72c1f583f90eb5 0x1bac23c89c5003e 0x1234241805704aa 0x1bd437984b10de2))) (q (q (w 0x18602181f900c2 0x48c0d881c50dc5 0x5f45ce8121029a 0x4241825502f6) (w 0x184208848d03f2 0xb02030c0430dea 0x184074810780ae 0x5bc08240618de2)) (q (w 0x1ac0614109859a 0x8c12a8739173a 0x122400c804902f6 0x24241848d00c2) (w 0x32c2a6801a8047 0x11dc09e8505181e 0x95401187dd0f8a 0x134c255848307aa))))) (q (q (q (q (w 0x12341cb816f07ee 0x1e543f6806b8012 0x424182551622 0x43e011848d0012) (w 0x115c33580ad00b1 0x1c5c03389151596 0x201c1a687ed0ff6 0x61c037809e80b3)) (q (w 0x17342e481950a0a 0x19e17582f905ea 0xfe44e380b50819 0x6c0b6822680df) (w 0x2bc01383fb002e 0x10d403980a3019a 0x10cc20581130222 0x1bc25184a9085a))) (q (q (w 0x29cc32088e5111e 0x11e423b805900ce 0x122c3e287fb0e7a 0xb443ca87ed090a) (w 0x120c12a8b11041e 0x1f7402b87ab0002 0x201c24680610012 0x1f7446d8023021e)) (q (w 0x7140d840178046 0xca4013cbb3029a 0x120c12a8b11173a 0x24000801702f6) (w 0x42a00bc023091a 0x5c46d40598212 0xd5200bc0230fba 0x1a425d40678382)))) (q (q (q (w 0x7044a0823100e2 0x1a604682e71786 0x223c1c182330ec9 0xbc4400838f0c82) (w 0x1372038c01b027a 0x1c12c83eb040e 0x1a400d8071181e 0x1ac403806f069a)) (q (w 0x1f743e2873d08ee 0x1e5403080f102aa 0x1c6c03687ab05a2 0x1fb400084810176) (w 0x1234004848304aa 0x434011801700ae 0x18601180170fba 0x2ec240811b1739))) (q (q (w 0x43402b825502f6 0x1234241800100c2 0x5c01187dd0012 0x8e21386f0802f) (w 0x2ba4265834501a1 0xff41b687130966 0xcdc00f87e30fd6 0x15c3d387e9002e)) (q (w 0x2ac3ed801902f6 0x7ec06d406185da 0x9041af81a70a76 0xe4a035c003059e) (w 0x27c2f98aeb0692 0x10dc21c84ad0152 0x190433782b90996 0xc92037c2f505f2))))))) (q (q (q (q (q (q (w 0x134c03e81530ad6 0x7a458486db056a 0x24d403788410d06 0x20743a588130036) (w 0x10ac0018721094a 0x1f63ea82eb0416 0x5fc25083d10075 0x93c41180eb06aa)) (q (w 0x4dc34b8c6f010e 0x1f54105842b0382 0x1bc44781ae8077 0xff401d801b00fa) (w 0xbac3a58813103a 0x21e4109815280df 0xb7c00d83f90172 0xc940e0842f05c2))) (q (q (w 0x9041af806b0862 0x1bc19b800f1276 0xbac105842b0006 0x167c3ea88c50dae) (w 0x194c0cd8280801f 0xb4c2b7804d06be 0xcdc03582cf0082 0x2e2c20d40418faa)) (q (w 0x25845f58c7901ba 0x15c00b807b0076 0x34c230809e8077 0xe5407984cb086e) (w 0x1904300866f1386 0x1b6c2938162809b 0x210434181e90192 0xb40e183db009a)))) (q (q (q (w 0xb63a588130faa 0x32fc32084d300f1 0xc1a2800d1446 0x1f54105802d0856) (w 0x27a001c3071046 0x10dc575846107be 0x3cc07a82b90996 0x180433789c3072a)) (q (w 0x6ac193400d8c82 0x2c2429384d304be 0xc00686830192 0x6c49a83071046) (w 0x204c02b80170076 0xe40e83fd0e96 0x360d786610039 0x1b6c63c80fb0305))) (q (q (w 0x10d421e841b132e 0x13044d488230956 0x6c23e847f060e 0x34390803b0006) (w 0x167c020881d07fa 0x14400788c50dae 0x5c176806100ae 0x20ac51d869c8007)) (q (w 0x2314028800f0006 0xbb400b859f0dae 0x29a001c06100ae 0x26c0ba852701f6) (w 0x1a0c15288330a22 0x1b6c227847b11ca 0x132c43c8b0d0cde 0xa41b687210966))))) (q (q (q (q (w 0x207400f801b07fa 0x167c36b8337018a 0x134c1db817b002e 0xbb403080030186) (w 0x1ec21880d48007 0x4f4344823b027a 0xc45e400d8382 0xa341e282468007)) (q (w 0x134c1c6400f827a 0x7647a84ed0036 0xc01581671179 0x2f4001c02310ba) (w 0x2840608afe8047 0x3ac4fc402d80b2 0x2440b2810305e6 0x1cc033801a8077))) (q (q (w 0x251c1f78c468083 0x136001805d0112 0x221c26982310035 0x7c01687ea80c3) (w 0xec0bd813d173a 0x643ed80ab0fba 0xb600180010092 0xf7422784ab1619)) (q (w 0x30dc0d4406781ba 0xac416686190a0a 0x40c0d1801700ce 0x20dc25740678006) (w 0x2394227847b01ba 0x18c258866f161a 0x1dec1fe80670162 0x40c00b85a7037e)))) (q (q (q (w 0x4033c0030062 0x2401680030046 0x1ae004802316e2 0x227400d88530071) (w 0xe541a282510eda 0xbac33d86490722 0x21c425586190996 0xc00b816f072e)) (q (w 0xf4c17a804680df 0x10ec2508307155e 0x11e3a7882505b6 0x12842bf80390e59) (w 0x2c34227847b0266 0xfe400d80470962 0x2d4061823105e2 0xc2d58017027a))) (q (q (w 0x7201cc20f0012 0x26a433783d10d06 0x13fc02e84350572 0x239a03cc003002e) (w 0x1e441280470082 0xa440f83570f42 0x5c0378039003e 0x5f4107802d0b56)) (q (w 0xc004800100d6 0x227400d402980a2 0x2741bd822b0602 0x1864082813d0f2a) (w 0xe5c06b88710956 0xe6001800102de 0x10625180cf0ba9 0xf2427b80771861)))))) (q (q (q (q (q (w 0x3e09e8247001e 0xcb4045828f0675 0x149c06d81e703f6 0x2454007857f0ba6) (w 0x223c35889130082 0x190432186450c66 0x20041a682591132 0xbc41fc87950036)) (q (w 0x4f405a80c30462 0x72007c8070f8a 0x2394341842d07a2 0x761fe8a730c82) (w 0x3f419e822317e1 0xbac00e879502f6 0x174026852b086a 0x222200ec00309fe))) (q (q (w 0x2264320868300c2 0x11e3e28795069a 0xca40bd80271739 0x1ffc00e8801008e) (w 0xa401c8807001e 0x24000806b02fa 0x56a007c0510006 0x9da00ec00302de)) (q (w 0x1fc00d80e109ee 0x2c32013c003002e 0x12bc1fe802988f6 0x2c42588027037e) (w 0x10ec33788e5003a 0x1dec0268783176e 0x169c028800f0642 0x1ac0be802d002e)))) (q (q (q (w 0x3e00180090002 0x22743f983070035 0xe541a282510eda 0xbac33d86490722) (w 0x21c425586190996 0xc00b816f072e 0x3f45f8401d8fda 0xe5453982510f26)) (q (w 0xbac15c867b0c92 0x174026852b086a 0x1fb401680030002 0x1e4c0bd874c805b) (w 0xd141ac834d0e2a 0x2edc33d86491132 0x743fc802d0fe6 0x2dc43f687c1002e))) (q (q (w 0x1ac0be800f0f52 0x3e00480030002 0x10200ec06f0055 0x3a016c88f0d62) (w 0x11ac154404181fe 0x1b426e852b040e 0x90c20c80e6808f 0x61c010406190e6)) (q (w 0xc10585c90856 0x190401686428043 0x84017842a805b 0x229404740218416) (w 0xb42278633093e 0xbac1c780710c82 0x6c1a680610042 0x30c11883f9018e))))) (q (q (q (q (w 0x1b4015813d016a 0x3bc05e8039100e 0xec3e280471002 0x55438d80bb0002) (w 0x36400d402d8006 0x5540638069069a 0xbe403802b0e36 0x31408d81810e09)) (q (w 0x1a030c17b0186 0x12ac12c802105d6 0x1a4017834d0036 0xb43ff8061018e) (w 0xe440380471002 0xec0b3873d0f8a 0x554168802b017a 0x1c6c001800101de))) (q (q (w 0x104086800f0176 0xbea003c00f012a 0x12ac1b783fd1176 0x21c41ba80f90d8a) (w 0x5bc1168443072e 0x3e02b80090ec6 0xfe43c180290941 0x5c09e80b505e2)) (q (w 0x6e02485a70006 0x11ec2578385177d 0x6c07c83fd161a 0x18c258866f11ca) (w 0x1dec24e800f0162 0x5c5b885a700ce 0x2400080570092 0x12408680070006)))) (q (q (q (w 0x7e4003c00700ae 0x1bc40118066801f 0x3c00086f301d2 0x1c0a00dc0070006) (w 0xc8400f8021803a 0x5f4178804d027a 0x1bcc07486f50036 0xc0078001000e)) (q (w 0x1c0c1a686e8803f 0x4f400e88990186 0x10ec37586ef004e 0x3c000801b02fa) (w 0x2edc33d86490006 0x1bd400f86fd01d2 0x8200ec017000e 0x169c58686e70962))) (q (q (w 0x1bec1fe8bbf08f6 0x5f433788e5003a 0x1bf400d843b176e 0x1bd43788017003e) (w 0x400386f301d2 0x1bc40838003001e 0x3940964003800e 0x24a003c0030032)) (q (w 0xc44032400f823a 0x1e0038048802f 0x70418180eb05c5 0x20da00dc0090006) (w 0x2400183170206 0x1e4406f8096803b 0xc66781b90e32 0x5840af8100803f)))))))) (q (q (q (q (q (w 0x240018397097a 0x34840bc817c8043 0x5f2011c0090006 0x7c03d88fd1732) (w 0x7e00481c10036 0x64001803f10b6 0xa60a48114804f 0xc01f801b10b5)) (q (w 0x16c076402b8032 0x1ec23484bb182a 0xc00681c109ce 0x17c0cc400d8012) (w 0xdc0be847300ea 0xfc004823d010a 0x3442d402d8006 0xc01f80270056))) (q (q (w 0x25dc027400d8032 0x20c48a805511b6 0x3dc15f822119ee 0x2cdc00589a308b6) (w 0xccc0b880851262 0x4427586b904a2 0x7402184930b8e 0x114c08183170062)) (q (w 0xfc00481a30036 0x4600680190006 0x28d433788e507b1 0x245402a88dd0996) (w 0x2764009857f02ba 0x2142a0815f1772 0x26419f80730296 0x13442b180430332)))) (q (q (q (w 0x1644002805d04ce 0x13fc00f802903de 0x440be8003007e 0x16004800d0002) (w 0x1dbc38486c70f05 0x169c5b881bf0066 0x4f401088930196 0x5bc06b83970796)) (q (w 0x5f400c8003007e 0x2400680010022 0xb5c3c14013800a 0x169c5b881bf0162) (w 0x14c03f801900aa 0x140068003007e 0xfec05b40218026 0x4c0128021005a))) (q (q (w 0x1fc00483870022 0x34001803f00a6 0xfc02988db000a 0x1600680190006) (w 0xafc1648b0707e9 0xe84131817d08a6 0xc740118a6b024a 0x40028173014a)) (q (w 0xc01f8009001a 0xfc00f885c800b 0x6c42e400d8006 0x2fa008c003007e) (w 0x7c40ff81990242 0x684004817702fa 0xc071876a8027 0x4c0ce800710b6))))) (q (q (q (w 0xfc00680110342 0xf2003c0050006 0x402c816f0096 0x328c238400d8012) (w 0x13dc2d380b1080e 0x171c00a800b0102 0xc5c00e80b315fe 0x2415d84530206)) (q (w 0x1400b807f0092 0x206a005c003007e 0x19c438487830d62 0x169c02881bf0162) (w 0x73c48a80150996 0x1fc005817d001a 0x12400480010086 0x1401f8007002e))) (q (q (w 0x2bfc229400b8006 0x2400182bb001e 0xda408d8044801b 0x4005800d02fa) (w 0xc01f8009000e 0x1e45e8001800a 0xfc003801711b9 0x600080050006)) (q (w 0x326c0f6831d0545 0x1e01a80090006 0x5cc35f844d02f9 0x240028001000e) (w 0x3007e 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1.H4 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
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
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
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
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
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
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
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
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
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
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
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
  intro h39 h59 h79 h95 h111 h115 h125 h128
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u47 := (R u111 Z2382 111)
  have u51 := (R u115 Z2594 115)
  have u123 := (R u59 Z3018 59)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u119 := (R u127 (R u111 Z3260 111) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u112 := (R u127 (R u111 (R u79 Z2418 79) 111) 127)
  have u109 := (R u127 (R u111 (R u79 Z2424 79) 111) 127)
  have u107 := (R u127 (R u111 (R u79 Z2427 79) 111) 127)
  have good : Claims4 f s2076594 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z4137 u112 112),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1065,Z1888,Z3432⟩,⟨(R u79 Z331 79),Z1228,(R Z2192 u47 47),Z3800⟩,⟨Z613,Z1421,(R u115 Z2679 115),Z3938⟩,⟨(R u18 (R u1 Z833 1) 18),Z1549,Z2989,Z4045⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4162,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u18 Z1095 18),(R u98 Z1943 98),Z3521⟩,⟨Z399,Z1274,Z2294,Z3848⟩,⟨(R u79 Z656 79),Z1441,(R (R Z2748 u119 119) u125 125),Z3959⟩,⟨(R u82 Z909 82),(R (R Z1655 u95 95) u128 128),(R u63 (R u59 Z3025 59) 63),Z4064⟩⟩,⟨⟨(R Z191 u66 66),(R (R Z1155 u31 31) u55 55),Z2025,Z3614⟩,⟨(R u65 Z449 65),(R u82 Z1322 82),(R (R Z2377 u109 109) u112 112),Z3899⟩,⟨Z721,(R (R Z1497 u95 95) u125 125),Z2794,Z4004⟩,⟨(R u115 Z961 115),(R u98 Z1732 98),Z3113,(R Z4084 u109 109)⟩⟩,⟨⟨Z249,Z1202,(R u34 Z2135 34),Z3733⟩,⟨(R u79 Z543 79),(R Z1388 u95 95),(R u34 (R u18 Z2561 18) 34),Z3920⟩,⟨Z793,Z1529,(R (R Z2906 u119 119) u128 128),(R Z4025 u112 112)⟩,⟨(R u82 Z1011 82),(R u34 Z1813 34),(R (R Z3225 u125 125) u128 128),(R Z4117 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4144,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1072,Z1905,Z3458⟩,⟨(R u79 Z343 79),Z1232,Z2230,Z3808⟩,⟨Z618,Z1426,Z2690,Z3944⟩,⟨(R u82 (R u65 Z859 65) 82),Z1606,Z2997,Z4049⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4166,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1109 82),(R u98 Z1950 98),Z3542⟩,⟨Z404,Z1283,(R (R Z2302 u47 47) u61 61),Z3861⟩,⟨Z691,Z1447,Z2755,Z3983⟩,⟨(R u82 (R Z916 u66 66) 82),(R u34 (R u1 Z1663 1) 34),(R u59 (R Z3042 u51 51) 59),(R Z4069 u109 109)⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z1177 u95 95) u119 119),Z2056,Z3619⟩,⟨Z471,(R u82 Z1331 82),(R (R Z2456 u47 47) u64 64),Z3903⟩,⟨(R u111 (R u79 Z757 79) 111),Z1502,Z2801,Z4012⟩,⟨Z970,(R u98 Z1739 98),(R (R Z3120 u123 123) u128 128),Z4093⟩⟩,⟨⟨Z276,Z1213,(R u98 Z2151 98),Z3739⟩,⟨(R u79 Z555 79),(R (R Z1393 u95 95) u123 123),(R u98 (R u82 Z2587 82) 98),Z3924⟩,⟨Z797,Z1534,Z2912,Z4031⟩,⟨Z1025,(R u98 Z1828 98),Z3317,(R Z4122 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4148,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u18 Z1081 18),(R u34 Z1917 34),Z3493⟩,⟨Z362,Z1248,Z2242,Z3817⟩,⟨Z637,Z1430,(R (R Z2721 u55 55) u61 61),Z3948⟩,⟨(R u18 Z891 18),(R (R Z1629 u31 31) u64 64),Z3004,(R Z4054 u107 107)⟩⟩,⟨⟨Z159,(R u82 Z1119 82),(R (R (R u39 Z1983 39) u47 47) u55 55),Z3582⟩,⟨(R u1 Z424 1),Z1288,Z2332,Z3874⟩,⟨Z701,(R (R Z1471 u31 31) u61 61),Z2779,Z3988⟩,⟨(R Z941 u51 51),(R u98 (R u65 Z1689 65) 98),(R u59 Z3075 59),Z4074⟩⟩,⟨⟨(R u65 Z227 65),Z1182,Z2065,Z3641⟩,⟨Z498,Z1341,(R Z2461 u64 64),(R Z3908 u109 109)⟩,⟨(R u111 (R u79 Z768 79) 111),Z1510,Z2859,Z4016⟩,⟨(R u18 Z985 18),Z1746,(R (R Z3198 u61 61) u64 64),Z4098⟩⟩,⟨⟨(R Z296 u66 66),Z1217,(R u98 Z2160 98),Z3759⟩,⟨Z584,Z1400,(R (R u115 Z2643 115) u119 119),(R Z3929 u107 107)⟩,⟨(R u79 Z808 79),Z1539,Z2947,Z4035⟩,⟨Z1051,(R u98 Z1838 98),Z3327,(R Z4128 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4158,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 Z1088 18),(R u98 Z1936 98),Z3500⟩,⟨Z386,Z1265,(R (R Z2271 u107 107) u112 112),Z3829⟩,⟨(R u79 Z646 79),Z1437,Z2732,Z3954⟩,⟨(R u82 Z902 82),Z1644,Z3016,Z4060⟩⟩,⟨⟨Z184,Z1129,(R u39 Z2016 39),Z3595⟩,⟨(R u65 Z441 65),(R u18 Z1299 18),Z2345,Z3879⟩,⟨Z713,Z1490,Z2787,(R Z3996 u107 107)⟩,⟨Z951,(R u34 Z1719 34),Z3091,Z4078⟩⟩,⟨⟨(R u65 Z237 65),Z1191,Z2100,Z3684⟩,⟨(R Z510 u66 66),Z1369,Z2539,Z3915⟩,⟨Z789,Z1516,(R (R Z2884 u55 55) u64 64),Z4020⟩,⟨(R u82 Z1000 82),(R (R Z1794 u103 103) u107 107),Z3220,Z4102⟩⟩,⟨⟨(R u39 Z316 39),Z1224,(R u59 Z2178 59),Z3763⟩,⟨Z598,Z1411,Z2664,Z3933⟩,⟨Z815,Z1545,(R (R Z2960 u123 123) u125 125),(R Z4040 u109 109)⟩,⟨Z1058,Z1852,Z3339,(R Z4132 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z4138 u112 112),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1069,(R (R Z1899 u103 103) u109 109),Z3445⟩,⟨Z332,Z1229,Z2223,Z3801⟩,⟨Z614,Z1423,(R u115 Z2680 115),Z3939⟩,⟨(R u18 (R u1 Z836 1) 18),Z1550,Z2992,Z4046⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4163,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z1103 82),(R u98 Z1944 98),Z3536⟩,⟨Z400,Z1277,(R (R Z2297 u47 47) u61 61),Z3854⟩,⟨(R u79 Z658 79),Z1442,(R (R Z2750 u119 119) u125 125),Z3960⟩,⟨(R u82 Z910 82),(R (R Z1656 u95 95) u128 128),(R u63 (R u59 Z3030 59) 63),Z4065⟩⟩,⟨⟨Z194,Z1156,Z2028,Z3615⟩,⟨(R u65 Z450 65),(R u82 Z1323 82),Z2448,Z3900⟩,⟨Z722,(R (R Z1499 u95 95) u125 125),Z2795,Z4008⟩,⟨(R u115 Z962 115),(R u98 Z1735 98),Z3117,(R Z4085 u112 112)⟩⟩,⟨⟨Z262,Z1210,(R u34 Z2137 34),Z3735⟩,⟨(R u79 Z544 79),(R (R Z1389 u95 95) u123 123),(R u98 (R u82 Z2577 82) 98),Z3921⟩,⟨Z794,Z1530,(R (R Z2907 u119 119) u128 128),Z4027⟩,⟨(R u82 Z1012 82),(R u34 Z1815 34),(R (R Z3226 u125 125) u128 128),(R Z4119 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4145,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1074,(R u34 Z1910 34),Z3488⟩,⟨(R Z349 u103 103),Z1233,Z2232,Z3809⟩,⟨Z624,Z1427,Z2691,Z3945⟩,⟨(R u82 (R u65 Z862 65) 82),Z1620,Z2998,Z4050⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4167,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1113 82),(R u39 Z1962 39),Z3543⟩,⟨Z405,Z1285,Z2329,Z3866⟩,⟨Z694,Z1455,Z2757,Z3984⟩,⟨Z917,(R u34 (R u1 Z1666 1) 34),Z3071,(R Z4070 u112 112)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z1179 u95 95) u119 119),(R (R Z2058 u103 103) u112 112),Z3620⟩,⟨Z486,(R u82 Z1332 82),(R (R Z2458 u47 47) u64 64),Z3904⟩,⟨(R u111 (R u79 Z759 79) 111),Z1503,Z2802,Z4013⟩,⟨(R u18 Z972 18),(R u98 Z1740 98),(R Z3121 u123 123),Z4094⟩⟩,⟨⟨Z281,Z1214,(R u98 Z2154 98),Z3741⟩,⟨(R Z562 u107 107),Z1394,(R u115 Z2624 115),Z3925⟩,⟨(R u79 Z804 79),Z1535,(R u59 Z2914 59),Z4032⟩,⟨Z1038,(R u98 Z1829 98),Z3318,(R Z4123 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4149,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u18 Z1082 18),(R u34 Z1918 34),Z3495⟩,⟨Z377,Z1259,Z2265,Z3823⟩,⟨Z638,Z1432,(R (R Z2722 u55 55) u61 61),(R Z3950 u107 107)⟩,⟨(R u18 Z894 18),(R (R Z1630 u31 31) u64 64),Z3007,(R Z4055 u109 109)⟩⟩,⟨⟨Z172,(R u82 Z1120 82),(R (R (R u39 Z1984 39) u47 47) u55 55),Z3589⟩,⟨(R u65 Z434 65),(R u18 Z1290 18),Z2333,Z3875⟩,⟨Z703,(R (R Z1473 u31 31) u61 61),Z2781,Z3991⟩,⟨Z948,(R u98 (R u65 Z1692 65) 98),(R u59 Z3079 59),Z4075⟩⟩,⟨⟨(R u65 Z231 65),Z1184,Z2076,Z3649⟩,⟨Z504,(R u59 Z1345 59),Z2488,(R Z3909 u112 112)⟩,⟨(R (R u79 Z771 79) u95 95),Z1512,(R (R Z2880 u55 55) u64 64),Z4017⟩,⟨(R u82 Z997 82),(R u39 Z1751 39),(R (R Z3199 u61 61) u64 64),Z4099⟩⟩,⟨⟨Z300,Z1218,(R u98 Z2161 98),Z3760⟩,⟨Z588,Z1401,(R (R (R u115 Z2645 115) u119 119) u123 123),(R Z3930 u109 109)⟩,⟨(R u79 Z809 79),Z1540,Z2948,Z4036⟩,⟨Z1052,(R u98 Z1839 98),Z3328,(R Z4129 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4159,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u18 Z1089 18),(R u98 Z1937 98),Z3505⟩,⟨Z391,Z1267,(R (R Z2272 u107 107) u112 112),Z3830⟩,⟨(R u79 Z647 79),Z1438,Z2733,Z3956⟩,⟨(R u82 Z903 82),Z1646,Z3017,Z4061⟩⟩,⟨⟨Z185,(R (R Z1151 u31 31) u55 55),(R u39 Z2019 39),Z3596⟩,⟨(R u65 Z443 65),(R u18 Z1303 18),Z2374,Z3881⟩,⟨Z718,(R Z1494 u95 95),Z2788,(R Z3998 u109 109)⟩,⟨(R u115 Z952 115),(R u34 (R Z1729 u2 2) 34),(R Z3097 u64 64),(R Z4081 u107 107)⟩⟩,⟨⟨(R u65 Z238 65),Z1192,(R (R Z2112 u107 107) u109 109),Z3686⟩,⟨Z512,Z1370,(R u34 (R u18 Z2551 18) 34),Z3916⟩,⟨Z790,Z1526,Z2897,Z4021⟩,⟨(R u82 Z1007 82),Z1799,Z3221,(R (R Z4114 u107 107) u109 109)⟩⟩,⟨⟨(R u39 Z319 39),Z1225,(R u59 Z2184 59),Z3764⟩,⟨Z604,Z1412,Z2665,Z3935⟩,⟨Z817,Z1546,(R (R Z2961 u123 123) u125 125),(R Z4041 u112 112)⟩,⟨Z1059,(R u39 Z1854 39),Z3378,(R Z4133 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R Z4139 u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1070,(R (R Z1900 u103 103) u109 109),Z3451⟩,⟨(R u79 Z334 79),Z1230,Z2227,Z3803⟩,⟨Z616,Z1424,(R u115 Z2681 115),Z3942⟩,⟨(R u18 (R u1 Z838 1) 18),Z1551,Z2994,Z4047⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4164,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z1107 82),(R u98 Z1948 98),Z3538⟩,⟨Z401,Z1280,(R (R Z2299 u47 47) u61 61),Z3857⟩,⟨(R Z669 u109 109),Z1444,(R (R Z2752 u119 119) u125 125),Z3981⟩,⟨(R u82 Z912 82),(R (R Z1657 u95 95) u128 128),(R u63 (R u59 Z3031 59) 63),Z4066⟩⟩,⟨⟨(R u1 Z205 1),Z1161,Z2031,Z3617⟩,⟨(R u65 Z452 65),(R u82 Z1325 82),Z2450,Z3901⟩,⟨Z723,Z1500,Z2799,Z4010⟩,⟨(R u115 Z963 115),(R u98 Z1736 98),(R (R Z3118 u123 123) u128 128),(R Z4086 u112 112)⟩⟩,⟨⟨(R Z272 u2 2),Z1211,(R u98 Z2145 98),Z3737⟩,⟨Z546,(R (R Z1390 u95 95) u123 123),(R u98 (R u82 Z2583 82) 98),Z3922⟩,⟨Z795,Z1532,(R (R Z2909 u119 119) u128 128),Z4029⟩,⟨Z1021,(R u98 Z1826 98),(R (R Z3227 u125 125) u128 128),(R Z4120 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4146,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1075,(R u34 Z1911 34),Z3489⟩,⟨Z353,Z1234,Z2233,Z3813⟩,⟨Z626,Z1428,Z2699,Z3946⟩,⟨(R u82 (R u65 Z864 65) 82),Z1623,Z3001,Z4051⟩⟩,⟨⟨(R u65 Z130 65),(R u82 Z1114 82),(R (R (R u39 Z1979 39) u47 47) u55 55),Z3553⟩,⟨(R u1 Z414 1),Z1286,Z2330,Z3868⟩,⟨Z695,(R (R Z1469 u31 31) u61 61),Z2776,Z3986⟩,⟨Z922,(R u34 (R u1 Z1668 1) 34),(R u59 Z3073 59),Z4071⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z1180 u95 95) u119 119),(R (R Z2059 u103 103) u112 112),Z3632⟩,⟨Z491,(R u82 Z1334 82),(R (R Z2459 u47 47) u64 64),Z3905⟩,⟨(R u111 (R u79 Z763 79) 111),Z1504,Z2804,Z4014⟩,⟨(R u18 Z981 18),(R u98 Z1742 98),(R (R Z3122 u123 123) u128 128),Z4095⟩⟩,⟨⟨Z287,Z1215,(R u98 Z2157 98),Z3756⟩,⟨Z565,Z1395,(R (R (R u115 Z2641 115) u119 119) u123 123),Z3926⟩,⟨(R u79 Z805 79),Z1536,Z2922,Z4033⟩,⟨Z1046,(R u98 Z1836 98),Z3321,(R (R Z4124 u109 109) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4150,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u18 Z1083 18),(R u34 Z1922 34),Z3496⟩,⟨Z378,Z1262,Z2269,Z3826⟩,⟨(R Z639 u15 15),Z1433,(R (R Z2724 u55 55) u61 61),(R Z3951 u109 109)⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R Z1631 u31 31) u64 64),Z3013,(R Z4056 u112 112)⟩⟩,⟨⟨Z173,(R u82 Z1121 82),Z2011,Z3591⟩,⟨(R u65 Z437 65),(R u18 Z1296 18),Z2336,Z3877⟩,⟨Z704,Z1478,Z2782,Z3992⟩,⟨Z949,(R u98 (R u65 Z1694 65) 98),(R u59 Z3080 59),Z4076⟩⟩,⟨⟨(R u65 Z232 65),Z1187,Z2077,Z3680⟩,⟨(R Z507 u66 66),(R u59 Z1350 59),(R Z2512 u51 51),Z3911⟩,⟨Z777,Z1513,(R (R Z2881 u55 55) u64 64),Z4018⟩,⟨(R u82 Z998 82),(R u39 Z1764 39),(R (R Z3200 u61 61) u64 64),Z4100⟩⟩,⟨⟨(R u39 Z307 39),Z1222,(R u98 Z2163 98),Z3761⟩,⟨Z590,Z1406,(R (R (R u115 Z2646 115) u119 119) u123 123),(R Z3931 u112 112)⟩,⟨(R u79 Z811 79),Z1541,Z2958,Z4037⟩,⟨Z1053,(R u98 Z1840 98),Z3335,(R Z4130 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4160,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u18 Z1093 18),(R u98 Z1938 98),Z3506⟩,⟨Z395,Z1268,(R (R Z2274 u107 107) u112 112),Z3831⟩,⟨Z650,Z1439,Z2736,Z3957⟩,⟨(R u82 Z906 82),(R Z1653 u95 95),(R u63 (R u59 Z3019 59) 63),Z4062⟩⟩,⟨⟨Z186,(R (R Z1153 u31 31) u55 55),(R u39 Z2020 39),Z3602⟩,⟨(R u65 Z446 65),(R u82 Z1316 82),Z2375,Z3895⟩,⟨Z719,(R (R Z1495 u95 95) u125 125),Z2789,(R Z3999 u112 112)⟩,⟨(R u115 Z953 115),(R u98 Z1730 98),Z3111,(R Z4082 u107 107)⟩⟩,⟨⟨(R u65 Z239 65),Z1197,(R u34 Z2131 34),Z3688⟩,⟨(R u79 Z539 79),Z1375,(R u34 (R u18 Z2557 18) 34),Z3917⟩,⟨Z791,Z1527,Z2898,(R Z4023 u107 107)⟩,⟨(R u82 Z1008 82),(R u34 Z1810 34),Z3222,(R (R Z4115 u107 107) u112 112)⟩⟩,⟨⟨(R u79 Z328 79),Z1226,(R u59 Z2186 59),Z3773⟩,⟨Z610,Z1413,(R Z2671 u51 51),Z3936⟩,⟨Z820,Z1547,(R (R Z2964 u123 123) u125 125),Z4042⟩,⟨Z1063,(R u39 Z1866 39),Z3397,(R Z4134 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),(R Z4140 u112 112),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1071,(R (R Z1904 u103 103) u109 109),Z3456⟩,⟨(R u79 Z340 79),Z1231,Z2229,Z3806⟩,⟨Z617,Z1425,(R u115 Z2682 115),Z3943⟩,⟨(R u18 (R u1 Z840 1) 18),Z1552,Z2995,Z4048⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4165,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z1108 82),(R u98 Z1949 98),Z3540⟩,⟨Z403,Z1282,(R (R Z2300 u47 47) u61 61),Z3860⟩,⟨Z671,Z1446,Z2753,Z3982⟩,⟨(R u82 Z914 82),Z1659,(R u63 (R u59 Z3037 59) 63),(R Z4068 u107 107)⟩⟩,⟨⟨(R u1 Z206 1),Z1167,Z2053,Z3618⟩,⟨Z455,(R u82 Z1329 82),Z2453,Z3902⟩,⟨(R u111 (R u79 Z754 79) 111),Z1501,Z2800,Z4011⟩,⟨Z964,(R u98 Z1737 98),(R (R Z3119 u123 123) u128 128),Z4090⟩⟩,⟨⟨Z275,Z1212,(R u98 Z2148 98),Z3738⟩,⟨(R u79 Z550 79),(R (R Z1392 u95 95) u123 123),(R u98 (R u82 Z2586 82) 98),Z3923⟩,⟨Z796,Z1533,(R (R Z2910 u119 119) u128 128),Z4030⟩,⟨Z1023,(R u98 Z1827 98),(R Z3229 u128 128),(R Z4121 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4147,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1076,(R u34 Z1916 34),Z3491⟩,⟨Z361,Z1235,Z2235,Z3816⟩,⟨Z628,Z1429,Z2700,Z3947⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R Z1628 u31 31) u64 64),Z3003,Z4052⟩⟩,⟨⟨Z139,(R u82 Z1115 82),(R (R (R u39 Z1982 39) u47 47) u55 55),Z3560⟩,⟨(R u1 Z423 1),Z1287,Z2331,Z3873⟩,⟨Z698,(R (R Z1470 u31 31) u61 61),Z2778,Z3987⟩,⟨Z934,(R u34 (R u1 Z1669 1) 34),(R u59 Z3074 59),Z4072⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z1181 u95 95) u119 119),Z2064,Z3639⟩,⟨Z497,Z1337,(R (R Z2460 u47 47) u64 64),(R Z3907 u107 107)⟩,⟨(R u111 (R u79 Z765 79) 111),Z1506,Z2805,Z4015⟩,⟨(R u18 Z984 18),(R u98 (R Z1745 u66 66) 98),Z3177,Z4096⟩⟩,⟨⟨Z288,Z1216,(R u98 Z2158 98),Z3758⟩,⟨Z581,Z1399,(R (R (R u115 Z2642 115) u119 119) u123 123),Z3927⟩,⟨(R u79 Z806 79),Z1538,(R u59 Z2928 59),Z4034⟩,⟨Z1048,(R u98 Z1837 98),Z3325,(R Z4126 u109 109)⟩⟩⟩,⟨⟨⟨⟨Z88,Z4152,Z88,Z88⟩,(R u18 Z1087 18),(R u98 Z1932 98),Z3498⟩,⟨Z379,Z1264,(R (R Z2270 u107 107) u112 112),Z3827⟩,⟨(R u79 Z645 79),Z1436,(R (R Z2726 u55 55) u61 61),(R Z3952 u112 112)⟩,⟨(R u82 Z901 82),Z1643,Z3015,Z4058⟩⟩,⟨⟨Z175,Z1126,(R u39 Z2013 39),Z3594⟩,⟨(R u65 Z440 65),(R u18 Z1297 18),Z2339,Z3878⟩,⟨Z706,Z1479,Z2783,(R Z3995 u107 107)⟩,⟨(R u115 Z950 115),(R u98 (R u65 Z1695 65) 98),(R u59 Z3081 59),Z4077⟩⟩,⟨⟨(R u65 Z233 65),Z1190,Z2083,Z3682⟩,⟨(R Z509 u66 66),(R u59 Z1356 59),(R u115 Z2525 115),Z3914⟩,⟨Z788,Z1514,(R (R Z2883 u55 55) u64 64),Z4019⟩,⟨(R u82 Z999 82),(R Z1770 u51 51),(R (R Z3201 u61 61) u64 64),Z4101⟩⟩,⟨⟨(R u39 Z310 39),Z1223,(R u59 Z2173 59),Z3762⟩,⟨Z595,Z1407,Z2647,Z3932⟩,⟨Z814,Z1542,(R (R Z2959 u123 123) u125 125),(R Z4039 u107 107)⟩,⟨Z1057,(R u98 Z1841 98),Z3337,(R Z4131 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4161,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u18 Z1094 18),(R u98 Z1942 98),Z3517⟩,⟨Z398,Z1273,Z2283,Z3832⟩,⟨Z652,Z1440,(R (R Z2747 u119 119) u125 125),Z3958⟩,⟨(R u82 Z907 82),(R (R Z1654 u95 95) u128 128),(R u63 (R u59 Z3024 59) 63),Z4063⟩⟩,⟨⟨(R Z190 u66 66),(R (R Z1154 u31 31) u55 55),(R u39 Z2021 39),Z3613⟩,⟨(R u65 Z447 65),(R u82 Z1319 82),(R (R Z2376 u109 109) u112 112),Z3896⟩,⟨Z720,(R (R Z1496 u95 95) u125 125),Z2793,(R Z4000 u112 112)⟩,⟨Z960,(R u98 Z1731 98),Z3112,(R Z4083 u109 109)⟩⟩,⟨⟨Z244,Z1200,(R u34 Z2132 34),Z3719⟩,⟨Z541,Z1381,(R u34 (R u18 Z2560 18) 34),Z3918⟩,⟨Z792,Z1528,Z2904,(R Z4024 u109 109)⟩,⟨(R u82 Z1009 82),(R u34 Z1812 34),(R (R Z3224 u125 125) u128 128),(R Z4116 u107 107)⟩⟩,⟨⟨Z329,Z1227,(R u59 Z2190 59),Z3774⟩,⟨Z612,Z1418,(R u115 Z2678 115),Z3937⟩,⟨(R Z829 u112 112),Z1548,Z2965,Z4043⟩,⟨Z1064,(R u39 Z1867 39),Z3399,(R Z4136 u112 112)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
