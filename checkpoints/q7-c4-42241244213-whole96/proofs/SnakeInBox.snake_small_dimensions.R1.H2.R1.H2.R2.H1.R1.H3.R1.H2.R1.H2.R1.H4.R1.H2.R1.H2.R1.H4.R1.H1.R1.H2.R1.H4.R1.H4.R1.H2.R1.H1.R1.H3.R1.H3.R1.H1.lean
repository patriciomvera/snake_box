import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1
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
private def s2575931 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 11342766217) (lf 123709085573265) (lf 3293509)) (node (lf 936845489248239752) (lf 132503030833297) (lf 6241869907) (lf 105563317338136)) (node (lf 119309428007061) (lf 9150449853405433594024) (lf 132506789404841) (lf 131953073193006)) (node (lf 35736342732817) (lf 127007486173319) (lf 942187) (lf 16241279066))) (node (node (lf 13355901063) (lf 129204227498123) (lf 14564368595) (lf 3473761)) (node (lf 86321931657363) (lf 6863008549520194945170) (lf 123709890863261) (lf 105563585773596)) (node (lf 102814874558611) (lf 106115557187765) (lf 68727060930605) (lf 133053390143546)) (node (lf 123708011454623) (lf 15638012041) (lf 1974465) (lf 136355146301546))) (node (node (lf 614411) (lf 11879686285) (lf 119311441748119) (lf 3539313)) (node (lf 47832447049751) (lf 1499191) (lf 1859683) (lf 117658348077086)) (node (lf 121508719763613) (lf 12953559225) (lf 16174948529) (lf 737347)) (node (lf 1859747) (lf 14027432139) (lf 3244315) (lf 1859747))) (node (node (lf 3154255883) (lf 35737416622097) (lf 66526963769369) (lf 105562780467216)) (node (lf 118209782145159) (lf 66524816023607) (lf 1612345298024710182) (lf 13825761358)) (node (lf 10738720918) (lf 1745091) (lf 1693419988130267224) (lf 126457662455886)) (node (lf 96218610196615) (lf 13960339654) (lf 3522863) (lf 96218610196615)))) (node (node (node (lf 1597575) (lf 15637815465) (lf 132505178579089) (lf 3457359)) (node (lf 1812111379) (lf 8855301943827363070096) (lf 6107586587) (lf 10201284632)) (node (lf 7969714099905612644488) (lf 103366643826858) (lf 8855486620552901755048) (lf 113261912113206)) (node (lf 53328528744465) (lf 8486466154191170060422) (lf 876603) (lf 126458870415456))) (node (node (lf 92918464454791) (lf 129205167022219) (lf 14832836821) (lf 3342691)) (node (lf 117110136316053) (lf 4094074901) (lf 121510263619740) (lf 123155772080156)) (node (lf 711654513434574986) (lf 103916399599773) (lf 1080994218402152652) (lf 117660629778496)) (node (lf 106113677893777) (lf 99740291233316286277107722) (lf 3187075) (lf 16241361010))) (node (node (lf 11476885643) (lf 15906218125) (lf 972895731106496662) (lf 3424633)) (node (lf 87421443301511) (lf 1396146124410372118) (lf 8929260084949279064226) (lf 126454441230366)) (node (lf 121508719730829) (lf 12953526433) (lf 133605898215603) (lf 15436636262)) (node (lf 1482915) (lf 14832771277) (lf 3490079) (lf 1482915))) (node (node (lf 3154370571) (lf 62126769446953) (lf 123709622509769) (lf 123154966773776)) (node (lf 7896026202252887867526) (lf 66524816023577) (lf 127558852821190) (lf 15033720928)) (node (lf 18144022470673) (lf 1745101) (lf 16712114409) (lf 13825441870)) (node (lf 127004935774343) (lf 53331750412361) (lf 3424567) (lf 127004935774343)))) (node (node (node (lf 1335443) (lf 8560118009301034123400) (lf 8855446076609772716176) (lf 3473751)) (node (lf 14161191059) (lf 133602945179827) (lf 53332555817037) (lf 128653061865496)) (node (lf 7969822190145161560200) (lf 1548349) (lf 130307900137643) (lf 136351656640566)) (node (lf 88521357631633) (lf 14027399367) (lf 8389501021) (lf 15033401440))) (node (node (lf 92919001391241) (lf 7315234859) (lf 14832803989) (lf 3506535)) (node (lf 17044108140563) (lf 16443154611) (lf 1585320401323032608) (lf 10469998620)) (node (lf 1286173) (lf 864795044787683484) (lf 1657386792527921232) (lf 126456722931776)) (node (lf 8265006124671490523280) (lf 129206509461643) (lf 3326211) (lf 8265006124671490523280))) (node (node (lf 86321394720907) (lf 97318524510375) (lf 1777753) (lf 3416479)) (node (lf 118207768879239) (lf 101167352135846) (lf 1876195) (lf 136350046027806)) (node (lf 8117414157133615939724) (lf 811075) (lf 133605831098546) (lf 16644595832)) (node (lf 1482925) (lf 14832738445) (lf 3260709) (lf 1482925))) (node (node (lf 5301985311) (lf 132503030849709) (lf 119311441666201) (lf 133050571571216)) (node (lf 84628054252200188107210772) (lf 106115288719529) (lf 1908841) (lf 16107044899)) (node (lf 35736342749209) (lf 56630687948871) (lf 16712016089) (lf 136353804124246)) (node (lf 127005875298439) (lf 62128917192721) (lf 3350935) (lf 127005875298439)))) (node (node (node (lf 10134560903) (lf 96218878664843) (lf 133604958691475) (lf 3391835)) (node (lf 12013756563) (lf 102816619585683) (lf 68725987057749) (lf 10201563160)) (node (lf 85232590957988797898440714) (lf 68723839311925) (lf 129758144315562) (lf 12482986042)) (node (lf 106113677910169) (lf 14564335817) (lf 2040049) (lf 1015909))) (node (node (lf 900812294652502150) (lf 12684992683) (lf 1540279456911474710) (lf 3441009)) (node (lf 30238247673863) (lf 12685058197) (lf 15101272273) (lf 102265185058846)) (node (lf 103914386186381) (lf 1441187618913452080) (lf 132507057856721) (lf 136352327729216)) (node (lf 811043) (lf 1053955576127045770) (lf 3514795) (lf 811043))) (node (node (lf 112710479126669) (lf 11812593830) (lf 53332287348761) (lf 86871082516496)) (node (lf 118209782145171) (lf 1515577) (lf 1892455) (lf 12885426211)) (node (lf 1288047087694594070) (lf 1859779) (lf 136905641320629) (lf 13825163342)) (node (lf 1368103) (lf 5302214727) (lf 3244331) (lf 1368103))) (node (node (lf 114910844559497) (lf 106114751783057) (lf 123709622395033) (lf 86871619387416)) (node (lf 119307280507029) (lf 136901614297257) (lf 66527500754985) (lf 1015843)) (node (lf 53330676293663) (lf 127008023060679) (lf 1024115) (lf 1876058)) (node (lf 8486322024707295297670) (lf 123709085573321) (lf 3506497) (lf 8486322024707295297670))))) (node (node (node (node (lf 1138823) (lf 15637749927) (lf 132505178595473) (lf 3342661)) (node (lf 936845490254913676) (lf 106114751733905) (lf 6241869899) (lf 13087473688)) (node (lf 119309428072601) (lf 9150449853405299277976) (lf 136904835915977) (lf 11677958190)) (node (lf 53328528777233) (lf 127008023044231) (lf 942171) (lf 16643981402))) (node (node (lf 13356032135) (lf 102816082649227) (lf 14832804051) (lf 3490145)) (node (lf 99516071190675) (lf 3825639475) (lf 123160135106764) (lf 13087506460)) (node (lf 102814874558603) (lf 106115557187757) (lf 132507057873101) (lf 12483264570)) (node (lf 88521223381137) (lf 8560262142083443769480) (lf 1843393) (lf 15704490090))) (node (node (lf 10403029131) (lf 15906250925) (lf 119311441649815) (lf 3309941)) (node (lf 87421443301523) (lf 1396146674501828646) (lf 106994141370980030466244642) (lf 10603937822)) (node (lf 103914386137229) (lf 12953559217) (lf 1085497268139327664) (lf 1597530)) (node (lf 10773348927599370633250) (lf 14832738507) (lf 3359007) (lf 10773348927599370633250))) (node (node (lf 3154370577) (lf 62126769446959) (lf 123709622509781) (lf 13087408144)) (node (lf 6715326495144419672198) (lf 66524279136281) (lf 128108608643239) (lf 14362632278)) (node (lf 10671571094) (lf 1679561) (lf 1693419988130267192) (lf 128656685744206)) (node (lf 127005338443943) (lf 13893189830) (lf 3277107) (lf 127005338443943)))) (node (node (node (lf 1204363) (lf 12416524425) (lf 123709085524113) (lf 3359063)) (node (lf 3422773267) (lf 1466419) (lf 12765561280206010400794) (lf 123155503644696)) (node (lf 7969822190145161576596) (lf 103366643826842) (lf 9150634525732254580904) (lf 117659958689846)) (node (lf 53330676293657) (lf 5436416071) (lf 745531) (lf 128657893703776))) (node (node (lf 110510650499207) (lf 6862972516324592599178) (lf 16443449557) (lf 3359079)) (node (lf 954862087250813074) (lf 12416622771) (lf 1843297) (lf 15369207836)) (node (lf 837756402579759250) (lf 106115557138589) (lf 1080994218402152620) (lf 12885639232)) (node (lf 123705863938193) (lf 129206509478091) (lf 3227907) (lf 16644014200))) (node (node (lf 13624369291) (lf 8707709976289488486540) (lf 118761685926038) (lf 3449251)) (node (lf 100615985504407) (lf 101717107957927) (lf 827491) (lf 128653464518686)) (node (lf 6936696433977169445004) (lf 12953460897) (lf 134156727894226) (lf 15705071722)) (node (lf 1417385) (lf 15906513101) (lf 3522847) (lf 1417385))) (node (node (lf 5301854219) (lf 62126769446929) (lf 136904298930391) (lf 126453501706256)) (node (lf 7896026205551489900678) (lf 106115288719541) (lf 127558852821158) (lf 1876131)) (node (lf 35736342749213) (lf 1876173) (lf 16712114393) (lf 14362034262)) (node (lf 100617059360903) (lf 62128917192783) (lf 3473719) (lf 100617059360903)))) (node (node (node (lf 1597587) (lf 1400875) (lf 1728595) (lf 3490135)) (node (lf 10403111059) (lf 102816485367955) (lf 68725987057755) (lf 131951596797976)) (node (lf 1269787) (lf 35738222026781) (lf 129207851638955) (lf 12214829110)) (node (lf 106113677910173) (lf 14564270279) (lf 8389500989) (lf 15705350250))) (node (node (lf 110511187435657) (lf 4094042157) (lf 16443416725) (lf 3539303)) (node (lf 30238247673875) (lf 12685090997) (lf 1585320401054597152) (lf 10940039198)) (node (lf 88521223397525) (lf 864795044787617948) (lf 1657386792527921200) (lf 128655746220096)) (node (lf 319523) (lf 1053955576194228418) (lf 3350935) (lf 319523))) (node (node (lf 95118293049483) (lf 96768768688294) (lf 53332287348821) (lf 3383707)) (node (lf 118209782161559) (lf 101167352135830) (lf 1908965) (lf 10604216350)) (node (lf 8117414155484147122316) (lf 1630403) (lf 2007157) (lf 1015875)) (node (lf 1876141) (lf 15906480269) (lf 3309861) (lf 1876141))) (node (node (lf 1187857) (lf 106114751783081) (lf 136903762043033) (lf 136349106503696)) (node (lf 84628054252200188107210760) (lf 106115288719513) (lf 66528037642343) (lf 16107462768)) (node (lf 53328528793625) (lf 118211393167559) (lf 16712016057) (lf 14362312790)) (node (lf 6715398561535624495238) (lf 123709085573325) (lf 3375425) (lf 6715398561535624495238)))) (node (node (node (lf 11208302727) (lf 129204361732267) (lf 133605092909203) (lf 3318163)) (node (lf 14161240211) (lf 133603213631667) (lf 68725987057741) (lf 86871887822876)) (node (lf 87421711769747) (lf 35738221912093) (lf 129207784521898) (lf 123157785346106)) (node (lf 123705863954585) (lf 15638077641) (lf 2040033) (lf 1876092))) (node (node (lf 1138699) (lf 11611234445) (lf 1540279456911376406) (lf 3457393)) (node (lf 47832447000599) (lf 16443220149) (lf 15101272225) (lf 105563719991326)) (node (lf 121506572230797) (lf 1441187618913452064) (lf 16175177905) (lf 12885917760)) (node (lf 1368227) (lf 1679437) (lf 3547567) (lf 1368227))) (node (node (lf 112711552966797) (lf 11745444006) (lf 66526426882073) (lf 10939924496)) (node (lf 100615985488007) (lf 35737953558581) (lf 1612345848116297798) (lf 12886237248)) (node (lf 88521357615255) (lf 11953940565911115726914) (lf 134706483601589) (lf 123159127523406)) (node (lf 56628540153895) (lf 1504246261309063238) (lf 3359023) (lf 56628540153895))) (node (node (lf 114910844690577) (lf 132504104607919) (lf 136903761928345) (lf 10939990040)) (node (lf 101715094462601) (lf 136901614297241) (lf 108807751488355205353373736) (lf 1335420)) (node (lf 18143888220177) (lf 118210990497927) (lf 1024107) (lf 15435874394)) (node (lf 3288670217) (lf 132505178595529) (lf 3522881) (lf 3288670217))))) (node (node (node (node (lf 1204359) (lf 12416589993) (lf 132506252353741) (lf 3162443)) (node (lf 936845490254913672) (lf 8855301943827497320616) (lf 6241869851) (lf 113259898847256)) (node (lf 119309428007049) (lf 1531963) (lf 136904835915945) (lf 105565330604086)) (node (lf 53330676293661) (lf 7896134315035445444742) (lf 942139) (lf 1015898))) (node (node (lf 891803995751907463) (lf 129205167055019) (lf 16443416787) (lf 3514795)) (node (lf 99516339658901) (lf 4094074931) (lf 123160135106716) (lf 113260167282716)) (node (lf 102815008776339) (lf 106115557187741) (lf 132507057873069) (lf 13087801408)) (node (lf 106113677893785) (lf 1663051) (lf 136355549806784) (lf 136355548954736))) (node (node (lf 11476770955) (lf 12684992653) (lf 118211661586583) (lf 3252619)) (node (lf 100615582834835) (lf 1396146674501828630) (lf 133606435250403) (lf 123155906297886)) (node (lf 121506572181645) (lf 12953559201) (lf 1990771) (lf 15033983072)) (node (lf 1384611) (lf 15906480331) (lf 3440927) (lf 1384611))) (node (node (lf 5301854225) (lf 62125695688721) (lf 136903762043093) (lf 113259361976336)) (node (lf 7895918115861830975622) (lf 35737953542169) (lf 128108608413863) (lf 737315)) (node (lf 1318945) (lf 1745097) (lf 1693419988130136120) (lf 131955220676686)) (node (lf 100616656707719) (lf 1712209) (lf 3309875) (lf 100616656707719)))) (node (node (node (lf 1335435) (lf 15637881001) (lf 132505178546321) (lf 3408215)) (node (lf 5570256915) (lf 92487031319405306755432466) (lf 1810525) (lf 15369175064)) (node (lf 7969822186296669536392) (lf 103366643761306) (lf 9150666052578913616040) (lf 12214550582)) (node (lf 53330676293649) (lf 7047028807) (lf 8389566557) (lf 131956428636256))) (node (node (lf 92919001325703) (lf 8633859947400709554314) (lf 14564368533) (lf 3424615)) (node (lf 954862087519248530) (lf 12685058227) (lf 1585320401323098192) (lf 131951865233436)) (node (lf 837756402579759242) (lf 106115557073053) (lf 1080994217999302828) (lf 123158187999296)) (node (lf 106113677861009) (lf 113813212455051) (lf 3285391) (lf 106113677861009))) (node (node (lf 13624500363) (lf 1433647) (lf 118761685827734) (lf 3539321)) (node (lf 118208171548823) (lf 101717107859607) (lf 860261) (lf 131951999451166)) (node (lf 8117288054694580748428) (lf 869298094524989600) (lf 134156727894194) (lf 16107724912)) (node (lf 1482921) (lf 14027432077) (lf 3178789) (lf 1482921))) (node (node (lf 3154370567) (lf 106114751783085) (lf 123709622509721) (lf 128652524994576)) (node (lf 7896026205551422750854) (lf 101717107974297) (lf 127558852591782) (lf 15436374118)) (node (lf 53328528793629) (lf 1026937276964864194) (lf 16712114361) (lf 123159664394326)) (node (lf 127005875364007) (lf 53331750412305) (lf 3506487) (lf 127005875364007)))) (node (node (node (lf 873787397950750854) (lf 90068884532266470469812234) (lf 133605092925651) (lf 3539287)) (node (lf 12013723795) (lf 133603213615283) (lf 53332555816989) (lf 133051108442136)) (node (lf 50029859676187) (lf 68723839311931) (lf 129758144512202) (lf 105565599039546)) (node (lf 123705863954589) (lf 15638012103) (lf 8389369917) (lf 16107044965))) (node (node (lf 110512261243017) (lf 7315365933) (lf 1761367) (lf 3342697)) (node (lf 30238650343447) (lf 12416622741) (lf 15101305041) (lf 95668115193886)) (node (lf 103914654638235) (lf 864795044384964764) (lf 1657386792527724592) (lf 131954281152576)) (node (lf 352291) (lf 927853687049044106) (lf 3449251) (lf 352291))) (node (node (lf 112710479093899) (lf 96768768688294) (lf 53332287348809) (lf 83572547584016)) (node (lf 100615985488019) (lf 101167352037526) (lf 1941733) (lf 12215148598)) (node (lf 8117414157133615890572) (lf 1663171) (lf 112434676543674628493180980) (lf 1597564)) (node (lf 1876149) (lf 8707854109071898132620) (lf 3326245) (lf 1876149))) (node (node (lf 97316510998665) (lf 97318524493969) (lf 123709622493337) (lf 9664692240)) (node (lf 84122774184073) (lf 136902151184567) (lf 62129454243881) (lf 16241680498)) (node (lf 35736342749201) (lf 127007486189767) (lf 16711884985) (lf 15033172058)) (node (lf 8486285992611741450374) (lf 132505178595533) (lf 3440961) (lf 8486285992611741450374)))) (node (node (node (lf 13355786375) (lf 102815948431499) (lf 963886882651390098) (lf 3375457)) (node (lf 14161436819) (lf 133602945163411) (lf 68725987057693) (lf 10940022812)) (node (lf 87421711769739) (lf 68723839311917) (lf 1941613) (lf 15369453626)) (node (lf 106113677910161) (lf 15638143177) (lf 2040001) (lf 15436054630))) (node (node (lf 221195) (lf 15906218155) (lf 1540278906820018198) (lf 3482023)) (node (lf 30238650327059) (lf 16443154581) (lf 15101206689) (lf 13087522846)) (node (lf 121508719730843) (lf 1441187618913386528) (lf 16175145169) (lf 13826023502)) (node (lf 1400995) (lf 6241755211) (lf 3424537) (lf 1400995))) (node (node (lf 918828891648401546) (lf 1450033) (lf 66526963769429) (lf 95667175669776)) (node (lf 118208171532423) (lf 35737953558569) (lf 1612345848116297766) (lf 1597603)) (node (lf 87971601793174) (lf 1646787) (lf 1117027413064843444) (lf 13825253454)) (node (lf 56628540203047) (lf 114912858300615) (lf 3440943) (lf 56628540203047))) (node (node (lf 792721505079361672) (lf 132503030849681) (lf 9150593986187843240136) (lf 100065759117336)) (node (lf 119307817394325) (lf 106115288703129) (lf 136905372803303) (lf 105564793733166)) (node (lf 35736342732825) (lf 127008023109831) (lf 1024091) (lf 15704342618)) (node (lf 11879653543) (lf 114912858284177) (lf 3547567) (lf 11879653543))))) (node (node (node (node (lf 1335431) (lf 11879653513) (lf 123709085556881) (lf 3359055)) (node (lf 7674638256168252833928) (lf 8855234388183685070992) (lf 6107586635) (lf 117657945423896)) (node (lf 6789122479188201341064) (lf 102816351084699) (lf 9150666052579048063176) (lf 13087719478)) (node (lf 35736342700049) (lf 8486430125394151096454) (lf 876635) (lf 15369764960))) (node (node (lf 84122371432583) (lf 129204361715851) (lf 14295916693) (lf 3539297)) (node (lf 117108525703317) (lf 7852171315) (lf 123160135041180) (lf 10469720092)) (node (lf 102815008776331) (lf 103916399665309) (lf 130307900154029) (lf 113262583201856)) (node (lf 123705863938201) (lf 58829979639883) (lf 3162371) (lf 16107143280))) (node (node (lf 13624254603) (lf 15906349229) (lf 118761685926086) (lf 3375481)) (node (lf 118207768879251) (lf 1396146674501730326) (lf 8634112179769926238370) (lf 15369224222)) (node (lf 121508719730837) (lf 12953526449) (lf 134706483716307) (lf 1876163)) (node (lf 1417379) (lf 13758980237) (lf 3473695) (lf 1417379))) (node (node (lf 5301985297) (lf 35737416572945) (lf 119311441764505) (lf 9664413712)) (node (lf 7896026205551489900690) (lf 35737953443865) (lf 127008828350631) (lf 1335386)) (node (lf 18144022470681) (lf 1876169) (lf 1693419987324829752) (lf 136353267253326)) (node (lf 127005875314855) (lf 53331750412365) (lf 3359031) (lf 127005875314855)))) (node (node (node (lf 1597579) (lf 15637749897) (lf 132506252353681) (lf 3424599)) (node (lf 10403094675) (lf 102816619602099) (lf 53332555817045) (lf 126454038577176)) (node (lf 7969822190145161576584) (lf 102816283967642) (lf 1925227) (lf 123157516910646)) (node (lf 88521357631641) (lf 7047159881) (lf 8389566525) (lf 136354475212896))) (node (node (lf 110511187370119) (lf 4094009387) (lf 16443482325) (lf 3457383)) (node (lf 1237015) (lf 12148170901) (lf 1585320401323098144) (lf 136349911810076)) (node (lf 837756402512576650) (lf 864795044787683500) (lf 1974385) (lf 15369502784)) (node (lf 123705863905425) (lf 129206375243915) (lf 3293443) (lf 123705863905425))) (node (node (lf 909820593553113227) (lf 1360113478899417126) (lf 118211594469526) (lf 3187075)) (node (lf 100615582834823) (lf 100617327796375) (lf 893029) (lf 133051511095326)) (node (lf 8117414157133615939732) (lf 614467) (lf 134156727763122) (lf 16241942642)) (node (lf 1876137) (lf 15906611405) (lf 3227941) (lf 1876137))) (node (node (lf 5301854215) (lf 97318524526737) (lf 136903762043081) (lf 131951059927056)) (node (lf 1253401) (lf 136901614297269) (lf 127008761233574) (lf 15704809578)) (node (lf 18144022437905) (lf 1630279) (lf 136905641107641) (lf 131955757547606)) (node (lf 127005338427527) (lf 62128917192781) (lf 3522871) (lf 127005338427527)))) (node (node (node (lf 73735) (lf 102816082665643) (lf 118211795902611) (lf 3359067)) (node (lf 14161207443) (lf 133602810945683) (lf 68725718605853) (lf 136349643374616)) (node (lf 50031738740763) (lf 68723570860061) (lf 129758144512170) (lf 13087752250)) (node (lf 88521357598865) (lf 13490512009) (lf 68727329366077) (lf 16242221170))) (node (node (lf 900812294115631238) (lf 11879686315) (lf 1540279456911474758) (lf 3375473)) (node (lf 47830836387863) (lf 16443187381) (lf 15101304993) (lf 100066161770526)) (node (lf 103914386186389) (lf 1581121) (lf 1657386792259289136) (lf 133053792796736)) (node (lf 417827) (lf 1053954476615417994) (lf 3482023) (lf 417827))) (node (node (lf 95118293082253) (lf 11812593834) (lf 66526963769431) (lf 85771570872336)) (node (lf 118208171532435) (lf 100617260679318) (lf 2007269) (lf 12483584058)) (node (lf 1302559) (lf 1728707) (lf 136905641320661) (lf 117661569302606)) (node (lf 1026919682631073954) (lf 1695823) (lf 3162411) (lf 1026919682631073954))) (node (node (lf 114908697043081) (lf 132503030849705) (lf 136903762026649) (lf 85772107743256)) (node (lf 101715094462613) (lf 101717107875993) (lf 66527500755017) (lf 16644333688)) (node (lf 53328528793617) (lf 113812943986823) (lf 1121530463204868280) (lf 827482)) (node (lf 8486322021408760414342) (lf 114912858316945) (lf 3473729) (lf 8486322021408760414342)))) (node (node (node (lf 11208417415) (lf 129205167038635) (lf 1744981) (lf 3440993)) (node (lf 7748434236364146507923) (lf 133603213598867) (lf 123709890928797) (lf 102265050841116)) (node (lf 102815008792731) (lf 68723839311901) (lf 68727060930637) (lf 128655343566906)) (node (lf 123705863954577) (lf 14564270217) (lf 1974497) (lf 133056611369066))) (node (node (lf 352267) (lf 12685025453) (lf 119311441748167) (lf 3506545)) (node (lf 30238650327047) (lf 9002857885867424759956) (lf 1013430876934635680) (lf 113260301500446)) (node (lf 103914654638221) (lf 1441187618644951072) (lf 132506789224625) (lf 14362894422)) (node (lf 1466531) (lf 7315628109) (lf 3522841) (lf 1466531))) (node (node (lf 918828892453707914) (lf 35737416622121) (lf 66526963769417) (lf 102264245534736)) (node (lf 118209782210711) (lf 35737953558553) (lf 1612345848116068390) (lf 13825064995)) (node (lf 10738720922) (lf 1679555) (lf 2039929) (lf 15369617486)) (node (lf 100617059377319) (lf 13960339658) (lf 3506479) (lf 100617059377319))) (node (node (lf 936836693155217544) (lf 106114751766673) (lf 9150593986187708924056) (lf 102264782405656)) (node (lf 101715094446217) (lf 106115288604825) (lf 132506789404873) (lf 11677679662)) (node (lf 53328528777241) (lf 118211393151111) (lf 1024059) (lf 16107044954)) (node (lf 12416524455) (lf 132506252353743) (lf 3178821) (lf 12416524455))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x996132826b0df9 0x99432e82630cc1 0x19761f583da84cb 0xf7a3d6c39906d9) (w 0xe441ef47af87ca 0x99429b47b187c6 0x19ae031866a8f67 0x17cc3dac6530c55)) (q (w 0x170e32985c28f6f 0x1eee0ac87b98be6 0x1ef6316864b0bb9 0x1efe3c484f30f1d) (w 0x5623e0c6530be5 0xfdc1ef4117822e 0x17ee2dd85fa8f87 0x192c32447c5867e))) (q (q (w 0x13a23e4c5f50f8f 0xe6c1f047cb898a 0x1f3e238836c8f9b 0x187a3e8c6530bb5) (w 0x12cc324c6490c96 0x1f560bc84b28fa7 0x18723ebc4f30ac1 0x194c32347d98b86)) (q (w 0x1f76329861c8fb7 0x1f5c26d87b50c8d 0x186c2e947d789e6 0x1f7e1ad81c30c02) (w 0x1b22317c5b70c5d 0x1f042ed466b8cd6 0x1f063ed85e68bb7 0x1eb23edc2030a19)))) (q (q (q (w 0x1f8e1f087e18782 0xdb23f2c3c107c1 0xb4a1fbc3f707fa 0x172a1fec0c5053a) (w 0x89412d47e78b76 0x1fae14d82d28fd3 0xc223f6c3e507c1 0x98c19f47ef8536)) (q (w 0x1dfc24a86ac8fe3 0x45e06081168fe7 0x1fd60b0809302bd 0x1ad635a82250d71) (w 0x5823fbc58b0ee9 0x34422647f98192 0x161c2c487188ff7 0x1f8e3f183e28b13))) (q (q (w 0x79c276820d05a1 0x1ece27987b28ffb 0x1ffe0bc81750cd1 0x20060df829f0029) (w 0x582401c40107c1 0x37c0b14805833e 0x202617082c2900f 0xe2405c2b70ab9)) (q (w 0xe64226480d8036 0x9c412b480f8722 0xaac15048118436 0x20561a481609027) (w 0x13aa0d0c1a102c1 0x3340b0481783da 0x1cfc37180149033 0x206e16c81108dc7))))) (q (q (q (q (w 0x17e440ec6250c45 0x1822410c4b1103f 0x16d42f446098c7a 0x17a63ec84b08b6b) (w 0x1c8a30bc6530c2d 0x5231ec7190afa 0x48c373c7430dce 0x523a1c7190242)) (q (w 0x52411c6fb0eaa 0x5236dc7250db6 0x52374c6e90e8a 0x1f3a36bc7170dae) (w 0x2c095471788ce 0xfcc1b6412b825a 0xdb43758014825b 0x179e32985e687e7))) (q (q (w 0x17ca375c7c90ac9 0x1f3e16387458bce 0x172416385b90bd9 0x183e325860e904b) (w 0x20a621d88278b8a 0x1712415c6530c15 0x1b5400a482d8b6a 0x16ec2f046d58e0e)) (q (w 0x17860f682d68b77 0x1722383c82b0c39 0x49c0af45b98b72 0xa342d685e28b93) (w 0x17fc1ad45ad8ba2 0x1e6c37d81d68ba3 0x70c2d985d48bc7 0xc24165825a8b67)))) (q (q (q (w 0x30c0ae45d5842e 0x135c2a645ff824a 0xc2c02483088df7 0x20be40f833c8f37) (w 0x20c60dd81bf05ad 0x20ce09381250dcd 0x58a41ac22504a9 0xd5c2274837824e)) (q (w 0x89428c483986a6 0x20f606f81609077 0x96241fc4c50a2d 0x194c303484183da) (w 0x186632886188c0f 0xf82328c4c50aa1 0xdcc1f0484386fa 0xe261a98388908b))) (q (q (w 0x162438f858b0ef9 0x1c7e0f6825a8b13 0xc4e18a83130d61 0xc561a9835909dd) (w 0x20c641c88310029 0x1b8639e86e10029 0x1cf626884d70a95 0x112a423c22304ad)) (q (w 0x7d220bc467082e 0xa3c18441f58376 0xa6416948498642 0x16dc31d484b818a) (w 0x1e4424b8774909b 0x91c28c44978d52 0xf2c296484f8472 0xda4208485189aa)))))) (q (q (q (q (q (w 0xe041f0485386ca 0x215e1bf83e090ab 0x2166066818f02b9 0x216e0e581d10601) (w 0x1dea012c37f0049 0xe8a42ec70d03ba 0x191c2b343a3841a 0xaac159830a90bf)) (q (w 0x173432785a690c3 0x1592431c1c30002 0xe7c01b486588c2 0x16a42d38000873f) (w 0x16a61c883888b4f 0xf820c9c19302bd 0x1f042b348678042 0x16a41ef47c1858e))) (q (q (w 0xb8434b45a987c6 0x134187486985be 0xfee1fd836c90d7 0x58a432c2e310c9) (w 0x3540b1486d815e 0x21c60ee84e090df 0x13260e084d10991 0x21ce024804b0a35)) (q (w 0x17da43ac2e1067d 0x89412b45b78b6e 0x7f4103802490ef 0x16de2db863a804b) (w 0x57a31dc2e10d75 0x1d1416248798092 0x112243ec33b10f7 0x11260098717018e)))) (q (q (q (w 0x8e443fc23f04ad 0x220e0fe82569103 0x1812442c1dd0585 0x98433746058c9e) (w 0x93413187018e02 0x1c061328700910f 0x1ce2444c4bd07c1 0xdcc226488b85c6)) (q (w 0x18b2447c469111b 0xdf41f1462d8c96 0xc5e18b86a09123 0x113a43cc87904ad) (w 0xdb2449c01f0046 0x12412b48958852 0x2266011844c912f 0x113244dc1d10511))) (q (q (w 0x11a41b6489d88c6 0xdfc227489f88c6 0x228e0e583029143 0xf7a452c42306d9) (w 0x154c2b148a78096 0x4b61fc812c9153 0x7d2455c35307c5 0x22be16988ad83fe)) (q (w 0x19ec00a48b185ae 0xd54455467b8d06 0x22ce15d855c9157 0x22d6029832d0295) (w 0x15320e2c1c50029 0xa6c16b48b78982 0x22ee16c82d09173 0xc3245ec29b061d))))) (q (q (q (q (w 0x67c0af48bf8646 0x131e26884c69183 0x129a417c82f095d 0x18fa252c4a506d2) (w 0x1c5c3fd44a78c4a 0x1fee217854a8c7f 0x10e22d6c5ad0385 0x1c02413c159104e)) (q (w 0x12ba380c25d04ae 0x562461c1590fb2 0xa6c2a848c5816e 0x232627384c8918f) (w 0x232e1cd839109d9 0xcea466c31f0675 0xe5c01c46eb8dd6 0x1c1c25948cf803a))) (q (q (w 0xdb2469c43b11a3 0xc2223ac47908ea 0x12ca23cc2b10576 0x1f4c2b347d98fb2) (w 0x113a3e9c4f308c2 0x220c12d48d586fa 0x235e2d183349107 0x188a46cc19702c1)) (q (w 0xa6c2a644a7894e 0x236e08f815e8c47 0x33446c48dd8322 0x238641682c491bf) (w 0x182c0ac84890871 0x18742fe86530b96 0x1f640ac44898c4e 0x14c61f585308b97)))) (q (q (q (w 0x182e060882902b1 0x12ca329c2291179 0xbdc16a47d987d2 0x15f4381482983ca) (w 0x2a6054810c8e07 0x41a301c60306b5 0x8c27548e3804e 0x1c0e38186fe91cb)) (q (w 0x2002309c6250c25 0x66c07446258452 0x189c2fd88cc91cf 0x23a60b2815e919b) (w 0x112a2f7c5fd0bdd 0x12fa475c4470042 0x233425748ed835e 0x23ac1c38446919b))) (q (q (w 0x23c61f5853491df 0xb4c479c01f03e9 0x73447948f585a2 0x562479c2d105a6) (w 0x186c32148f78182 0x15561ad85550c02 0xb4226dc4f309b5 0x25c169464385e2)) (q (w 0x14140f384ea91f3 0x1564148854c91f7 0x13a43ed84ee91fb 0x23fe15d830a8fb7) (w 0x112a480c3b107bd 0xeac1ef49038ad6 0x241e1b6812d120b 0x153a284c2030a11))))))) (q (q (q (q (q (q (w 0x12b2484c5590522 0x11fa485c43b0e0e 0x2436223844f01a6 0x15721adc60106b5) (w 0x18062a585510562 0x23ba487c6490ac1 0x1341da491188c6 0x582489c5170a2a)) (q (w 0x1f2419d49158196 0x1f7431549178ace 0x1f76192830a8c57 0x111a32ec3710cb9) (w 0xb7c19f491986fa 0x13261ac84c89237 0x2322406c2011019 0x70426348c986a6))) (q (q (w 0x7ce0dd81f2898f 0x10720fcc1bb03f1 0xd4c1c2441d86ae 0x8ae0de822a870b) (w 0xed2116c1bd0459 0x6ec0fb43b586aa 0xe1e1a9838683ef 0x202a150c1bf0541)) (q (w 0x135c2ae480b89ae 0xede1aa83b68abb 0xee21d9c3550765 0xd543f043b986aa) (w 0x141e26985068fc3 0x14b2286c4d30a19 0x1354294452d89aa 0x14ae26a852a8a53)))) (q (q (q (w 0x204a285c4d30a15 0x10bc4594813837e 0xea61a783a89167 0x13ea10ac1b50429) (w 0x6dc14644fb899a 0x130e0dc84c2851b 0x20a220bc0c7082d 0xcdc3804829819e)) (q (w 0x16be2d780008e03 0x22d8c5b10001 0x17340e140018b56 0x17362e781c28b57) (w 0x16f20e1c5d30385 0x17f42df45bd8c96 0x173e32785d68b7f 0x1732000c6450001))) (q (q (w 0x186c2d745cd8c8a 0xd6e30d835a8b5f 0x522d8c5f10b61 0x72400a41bb8376) (w 0x7060e080148393 0x520dec1bd0029 0x71c00a41bf837e 0x174e3598014838f)) (q (w 0x522ebc6ed0029 0x1bcc00a45f18dea 0x186e34e80148bfb 0x52322c6f70029) (w 0x196c00a464b8dde 0x1e00381d6802b 0x75a006c00d03ad 0x1b740eb40118022))))) (q (q (q (q (w 0x132c1a884c283af 0x130e1ac84c686a3 0x702263c4d71165 0x1d1c0eb41c186b2) (w 0x132e35e85d283af 0x17c22e9c7490bad 0x1d342fe45d78e9e 0x17f6351861a8be3)) (q (w 0x192a30dc7510c89 0x198c00a46458e96 0x6fc1c1841c802b 0x6c0fa464b813a) (w 0x3400381be8c9f 0x198e024822c8cb7 0xc3c18582390459 0x16de2db85348d3b))) (q (q (w 0x16bc2f246b3867a 0x179621187fa8b5f 0x1b762a684250aa1 0x5822d9c31d0b65) (w 0x4740af46ed8042 0x36c06a81c08ddf 0x1bd604e841c8de7 0xb5237bc55d0a9d)) (q (w 0x1e6c116474783e2 0x1d2e06e81608e93 0x1d3619f87c90acd 0xb4a3a7c28b116d) (w 0xcea3a8c29d01aa 0x8f429647c98bf6 0x2ec21c47fb8a36 0x22de06d81609167)))) (q (q (q (w 0x1f7a48ec19b1031 0x2aa28fc5210a3e 0x247e0aa8151011e 0xcea21bc707086d) (w 0x131430049218316 0x249626285149247 0x1132493c3790899 0xcac006492981a6)) (q (w 0xf6c02083a89257 0xea61e3807e8083 0xcec496c81f095d 0x13bc1ca84ea925f) (w 0x157440588f29263 0x24ce15d855c91e7 0x131449283c31225 0x24d61c1844c9227))) (q (q (w 0x56249bc37b0899 0x48c18645e98bd2 0xb4a49dc2291273 0x87c296493d8132) (w 0x1e6a49fc51b0a2a 0xa6c16849418536 0x10430285d09287 0x13a401181f28083)) (q (w 0x10843f0460589d6 0x251629185148fc3 0x1196237846506d9 0xdb2237c50309d1) (w 0x1eb223bc47b08ee 0xb5a23dc4290792 0x59403f47ad8532 0xa6c10f8308928f)))))) (q (q (q (q (q (w 0x1f2618887c89293 0xc2a3a3c0cf0e8d 0x15c03e494b8536 0x152c37a854c929b) (w 0x253e14d88f48deb 0x8aa4a8c37d09d1 0x11644594953847a 0x25161d589449167)) (q (w 0x1372324c649095d 0x22520edc4f903b6 0x36422544f98786 0x155c2a548958836) (w 0x1f0a4abc41512ab 0xfd41fd47c38756 0xfee3e2862687eb 0x11f61b1836908f9))) (q (q (w 0xf8c3e2c04b02bd 0x210c20a83f492b3 0xab415048439232 0x2576453815e92b7) (w 0xc3a4afc0c911b1 0x100c1f04961853e 0x22961e188a492c7 0x24623f6c36f0fd9)) (q (w 0x25961be844d012e 0x259e274839d0fb5 0x11ba487c90f0965 0xf2c1b6446f86ea) (w 0x25ae1bb83e092d3 0xc2a4b6c4a70a6d 0x3540ae496f9002 0x25ce1b9844692e3)))) (q (q (q (w 0x1f6a4bac3c700b9 0x74429647db898a 0x25c0dd49778aba 0x3740b14979803e) (w 0x25f61bf844c92f7 0x1c344bfc57d0e25 0x146429d82569303 0x2616236844c9307)) (q (w 0x20ba466c49d1199 0x1c424c3c31f093a 0x894187471185d2 0x262e262851a9313) (w 0x1c224c6c229061d 0xba4497498f80e2 0x127c1b6492f88c2 0xab418749918942))) (q (q (w 0x152a4cac30d1327 0x1c3a215c42b0842 0x9f412b49978b3e 0x266e262842a9333) (w 0x96a4cec4210839 0x89c4cfc88303ee 0x1c1e38387d49343 0x13aa3eac02304b5)) (q (w 0x6540af41e383c6 0x20ac42f4195823e 0x268e1e083b690bf 0xed24d2c2950611) (w 0x146c4d3c517078a 0x1ede3db84dc9353 0x233a4d5c29f0615 0x26b603f8083040e))))) (q (q (q (q (w 0x1d3613184f30e99 0x26be0a8808f02a9 0x1fee49284c50ff5 0x26c614a85590a99) (w 0x26ce18680990611 0x1f8a4dac1830d35 0x25e4226443f887e 0x7643e049b7888e)) (q (w 0x26e627484ef09e2 0x26ee11f82ad0669 0x6fa3e7c7cf067d 0xac415049bd812a) (w 0xb4a4dfc5510a96 0x268c1f049c185f6 0x1f8422649a387c6 0x22841f187e187c2))) (q (q (w 0xd2c12b48a186fe 0x112c1c983869387 0x97412b4387889e 0x96a4e3c33f138b) (w 0x22824e4c1bd0376 0xb7c3e749cb81ba 0x37406b86e68f9f 0x13bc10181f2939b)) (q (w 0x62c34449cf89d2 0x274e1a3807c93a3 0x9843c684030cd1 0x254c28a49d584c6) (w 0x35c0ae49538a36 0x1a1c06b867a93af 0x276e1be84ee93b3 0x273a4eec36f09c1)))) (q (q (q (w 0x173c2d549df86fa 0x173e13187ce8b57 0x246a4f0c3c90821 0x1f8446a491b84c6) (w 0x10fa3f0c37d1122 0x176c127443f8842 0x17cc2f382c28bb7 0x278e123852c91ab)) (q (w 0x3a24f2c02109dd 0xc2a4f3c0030016 0x36c4de49e9868a 0x1e224f5c2d505a2) (w 0x25c2a749ed83ba 0x13f627e84ea93df 0x354169809902c5 0x27ce1c9838893e3))) (q (q (w 0x1baa4fac40107bd 0xc1c16b49f78aa6 0xf1428d49f984b6 0x1c432c49fb8a2e) (w 0x18c33249fd80ce 0x2044fec9fd0d7e 0x280603886c493ff 0x21a4f6c9ed0e1d)) (q (w 0x5dc3304a0380b2 0x145a502c72d0d76 0x27f43814a078a4a 0x282e13187269413) (w 0x27ec28b89e30619 0x1c9c03886ba93c7 0x3400385d6941b 0x9b400345d78f2e)))))))) (q (q (q (q (q (q (q (w 0x9b432d4a0f84e6 0x1c36b4a1184e6 0x952509c71d001a 0x3400381bd0376) (w 0x445094a1583ae 0x285e093830c9427 0x96a50ac0111429 0x342654a1983d6)) (q (w 0x1b1c00886c7000e 0x3400886da8d8f 0xb5a50dc72f000e 0x202a50ec1eb019e) (w 0xb5a50fc54d0dba 0x19242b24a218132 0x49409386da9447 0x289e440830c944b))) (q (q (w 0x13ba514c9310709 0xdc43944a2b898a 0x131427547298e62 0x28be1598308945b) (w 0x28c610281ff04a9 0x422519c4230839 0x85c5134a35805e 0x28be1558a2e944f)) (q (w 0x28de1f683f10ec9 0x28e624984950d61 0x1c6c09381250dd1 0x28f60cd81609477) (w 0x28fe3c184610d11 0xe1a520c11b13ad 0x4944eb43878836 0x290e0f582d693af)))) (q (q (q (w 0x28e4353849d0f09 0x199c03387589473 0x2141e6805e948b 0x8944d44a4780fa) (w 0x2926112851a9353 0x12a2525c01f0fd1 0x125a526c36306ca 0x23ac07144979472)) (q (w 0x7841294a4f8896 0x102c1b64a5184ea 0x21fc1844407880e 0x21fe024830a8817) (w 0x14ca529c3eb0961 0xcc0844a5589e6 0x1b3c2c186c294af 0x1036206836c8d9f))) (q (q (w 0xe761ce83930f95 0x2966369857d0d85 0x86c52dc50d0c09 0x1420e4a5d8396) (w 0x287c1694a5f870a 0x1ae42bf86d294c3 0x299616a82a094c7 0xdb2533c3690769)) (q (w 0xcca27fc52309fe 0x1432198c33103a2 0x116c34543338736 0x11643c7439b88ae) (w 0x1a1a1cdc39b0d2e 0x25c23b6c76d08c2 0x1dc2510c0d51442 0x1e8a3b6c39b0eda))))) (q (q (q (q (w 0x11643ab43a7874e 0x20c437147718d0a 0x20c611382568dc7 0x103e1ff840f13f9) (w 0x29a6104820304b1 0x29ae1b183b70f61 0x1b82536c37111a5 0x26f2537c1bb1156)) (q (w 0x29c6185830d0446 0x1b12539c397006d 0x1ffe3ff8659031a 0x44253ac04700bd) (w 0xd5c4bc4a77814a 0x25d6023897492f3 0x2812284c4d30a11 0xd5427c47ff8ffe))) (q (q (w 0x22961ab88a489f3 0x290a32dc0110cb5 0xd5c3254a0581c2 0x13fe26a84fe8c97) (w 0x180231fc0090c7d 0xd5c21f46018e7a 0x1cf60c28986887f 0x3aa28fc4cf0a3d)) (q (w 0xed2073c0e7000a 0x3ae28a8517009a 0x24ba32dc1d70cb5 0x6b4073492f8316) (w 0x12c1db419d833a 0x1e440b686b0930f 0x1c7638e8a129487 0x284e36e855d0a99)))) (q (q (q (w 0x1f2c26288e50709 0x1da41f68674870b 0xbc41758a1491cb 0x137e1b884de942b) (w 0x1e7253cc4d501d5 0xe2253dc76906e2 0x16a2535c9a314d6 0x5fc3504a7d809a)) (q (w 0x13ac498850c94ff 0x1e7427987aa9503 0x35449e89709507 0x27ac0f581ba927b) (w 0x35406d89c893d7 0x145c4fd852c950b 0x3400889c8950f 0x9cc0eb8a0f1513))) (q (q (w 0x28a42774a0f84da 0xc1d885a89453 0x29b61f68a6c9517 0x159a546c27b10ed) (w 0x24c09446498c92 0x2a46049830a951f 0xc840e887491091 0x2a4e06982d28e93)) (q (w 0x130a54ac29b143d 0x250c54bca1303ce 0x128444f4a998536 0x253c0fe89429537) (w 0x28562688a14953b 0x1c00680110381 0xa3c32d4a9f89a2 0x2a8e00881ba9543)))))) (q (q (q (q (q (w 0x24fa552c1d7001a 0x24fe1ac835506be 0xb4a553c093061d 0x2aa614d8943003e) (w 0x7c0f28aa105a5 0x2a1c12185169543 0x2ab61048a809557 0xb42557c0d905a5)) (q (w 0x1341ef4ab183da 0x2ad627984dc9567 0x1f0255bc3710d7d 0x1f06171845b0176) (w 0x28c65178a31153d 0x2ae617782f9153d 0xdb247fc8ff0c45 0x3744ec4845908a))) (q (q (w 0x36c33d49d9886a 0x4433d4abb81aa 0x1a34003868d001a 0x3400386448d1b) (w 0x26ca3c9c7930022 0x1c0de4abd842e 0x2a7c5094abf8022 0x2b0e17a82f11583)) (q (w 0x4400680070dc1 0x77438446e18ebe 0x1ef426e475f8ec2 0x7de0fb82588f7b) (w 0x1a1e06080b50d0d 0x3400880070dd1 0x17f40c18014958b 0x60c0bf8654958f)))) (q (q (q (w 0x53c021805c9593 0x2dc385405d82aa 0x2b12343c6870cfa 0x442eb470b8f0e) (w 0x199c03186c28baf 0x2b1606082c68f0f 0x1e42565c9bd0895 0x1e42566c78b0af6)) (q (w 0x1dd2567c7750afa 0x8944414ad18afa 0x1ede3db833895a7 0x202426e85530e9d) (w 0x1f1c2da862d0ac6 0x2a542b686228e9f 0xbac4a48ac295ab 0x28043ad4ad78682))) (q (q (w 0x2b66131833c9403 0x2aaa56dc0bb0f9d 0x58a29dc5170a76 0x20541694add81b6) (w 0x2aac12b481581b6 0xa744f782d295bf 0x27be4de89ee95c3 0x128a571c3d30a59)) (q (w 0x2b960a7814b00b2 0x1cd2573c0c302c1 0xa12132c88704ca 0x2c1504887840a) (w 0x1fc103828495d3 0xb2c12a4aeb8106 0xd8430042558612 0x1fba165c35906ae))))) (q (q (q (q (w 0x153a576c323043a 0x21ec48d4aef8536 0x254225487b85be 0x228a579c09d15e3) (w 0x90c04148a383a2 0x15f43b54af58492 0xba44904af78ee6 0xc6618c85b29243)) (q (w 0x16ce127803f0429 0x126624d84990c05 0x284c4bc822908f1 0xa6c46387eb1286) (w 0x1f6257cca950c46 0x7b4556445f88be 0x102a3ecc841102e 0x165c299440b8446))) (q (q (w 0x7b43f445638ac6 0x14d42c884b08b2f 0x17e440e85f7109a 0x229c43583de902f) (w 0x64e08f819290d7 0x2ab629183ab0a31 0x267c00180231345 0x1b7420e4afb84b6)) (q (w 0x7644044afd8aa2 0x2fe05f85a695ff 0x169e3d889e107bd 0x13ea3e9c3eb0fa5) (w 0xe3626e84e1071a 0xe3205fc0bd017d 0x6403e438d86a2 0x1b0634386c089f7)))) (q (q (q (w 0x28a24f0c1651229 0x86c28c4a29898a 0x8dc12185189603 0x1026204840c9607) (w 0xab615682b305a1 0x1df2206c2ed14ed 0x1caa3bec57b0afa 0x1e02582c73b0afa)) (q (w 0x16bc14647818af2 0x1eac2498782851b 0x21d613088748b5f 0xcd249cc2231271) (w 0x2c1e185830f0472 0x600085c10231 0x1c0a08cc0710ed1 0x22c14645c184b2))) (q (q (w 0x99c19f408b836e 0x238447b41b785ba 0x120441342678182 0x12062938518851b) (w 0x1e02293c26f04ad 0x15e43cf47818afa 0x87c240479f8af6 0x2c26031867491c3)) (q (w 0x28dc33283eb0cdd 0x1e142c187a8946f 0x45446147818f02 0x230e2bd878a822b) (w 0x1d62585c0710ecd 0x12bc259849307da 0x2c3e4c786b6961b 0x1c4643487110cf9))))))) (q (q (q (q (q (q (w 0x21a6434888b0d01 0x10d434380bb0cf1 0x2c462be87589117 0x1b4a589c0710d09) (w 0x3455f4b1580e2 0x340944abf83ae 0x125408a4b178022 0x175e3cb85d6822b)) (q (w 0x1d8e3ac85870ec5 0x23c23cbc0710d99 0x6ec16848f184c6 0x23c42538a529633) (w 0x23c21980ac894f 0x19d424986668867 0x1ab418f87a691e3 0x294c40f87f09637))) (q (q (w 0x196c55f830e963b 0x2c862bf8784963f 0x2c8e3b580c10e19 0x14ca592c7451589) (w 0x12141464b27909a 0x2ca602c807e851b 0x2c960bc8b25067d 0x16362ca858d0dd5)) (q (w 0xa36244828d095d 0x122600180050251 0x165619d87f11635 0x196a58dc3190931) (w 0x1409742b18562 0xcc03f4b2b8006 0x2cbe02c814c965b 0x2c62598c0a5020d)))) (q (q (q (w 0x162c5904b19837e 0xbb41488a929643 0x87c292824a9667 0x63432b4b3580ae) (w 0x3142654b37830a 0x2cee0f881c09673 0x77426f4b3d8986 0x1e142c387a289bf)) (q (w 0xa54185477d8efa 0x1e9c2be877e967f 0xca419386c69683 0x2d1603386749687) (w 0xb843b34b478ed2 0x442fe4b498e12 0x1f7a5a5c00d000e 0x1f7e3bb86e50e82))) (q (q (w 0x1a82327c2010c9d 0x48c36d4b4d82da 0x8de11b8abe969f 0x1b0a2c0c5810f45) (w 0x4457e47a380e2 0x5dc32b4b518cb6 0x1e5c3b24b5382da 0x2d560f98a808f2f)) (q (w 0x1b4a5abc65b15f9 0x15ec3694a439486 0x26d432c4b598d96 0x2c8431e49b596a6) (w 0x1c742bf85e28c7b 0x16142bf87a88e3b 0x1c8c2bc872096b7 0x194369472196b6))))) (q (q (q (q (w 0x2d762be866696b7 0x19d25afc57d0ef5 0x5a43544b5d96ba 0x2d8e0318b5c96c3) (w 0x2d960bc81730d01 0x2d9e0bc818b0cf1 0x2da6344858b0cfd 0x2dc146c4590519)) (q (w 0x4454f8b56816f 0x3400386e696af 0x9fc3464b6b8022 0x2db60bb81730caa) (w 0x2dbe0b9816d0ced 0x2dc634284610ecd 0x19525b5c77916d5 0x2dc41f6867308c2))) (q (q (w 0x195a339c4af0962 0x2b2656486770312 0x2d2e346817f1695 0x2dc634c84610f55) (w 0x12cc257849311c9 0x19cc2498b7096e7 0x1a6422c877296eb 0x2dce5ba8b7296ef)) (q (w 0x175a5bac0710eb1 0x5fc35645d78af2 0x5fc35546ad8d26 0x1c9a355cb4b0d1a) (w 0x9fc1a64b4b80e2 0x25325bdc1a916f3 0x131457c4b7d84fe 0x2e06191894896ff)))) (q (q (q (w 0x46608c857d16e9 0xa6c5bf8ad711e9 0x18f4126859d0efa 0x1e7c2c087a895af) (w 0x1e7e56b87808b03 0x1ea60b980b716e9 0x1e0c27987af121d 0x1ea43bd85530efe)) (q (w 0x25844f780b70a26 0x284c54c800b0126 0x16740f380e50596 0x1fac4a18aa90b42) (w 0x10d40b980ef0536 0x1e7c17881cd08b2 0x14623cfc7810c7a 0x28fc58647a990a2))) (q (q (w 0x19cc5b988f10f0a 0x1ebe1968b7a8ce7 0xf8c42984450ded 0x11fa37bc3b11202) (w 0x2a5c321485186d2 0xbac5614643839a 0x1f437b8a36921f 0x44c02184970bd2)) (q (w 0x7341008345064a 0x23d454e879b0ca6 0x2be45578b7f0382 0xb4c0578af70b3a) (w 0x2e0448789431552 0x1bde14d84ab0b42 0x2a5e06c80e10381 0x7c4227841b0dc5)))))) (q (q (q (q (q (w 0x2bb454b88b909ce 0x167450984c3153e 0xa6c37b874915ee 0xbc42ce8a98955f) (w 0xa6c37b8749155e 0x1e7c0b9824d0c7a 0x175e2eb85e28f3f 0x1d22495c32d1255)) (q (w 0x21fc0e44aaf851e 0x212614788490642 0x175a269c4d309d1 0x6a41a645d7851e) (w 0x1e7c3c041a9864a 0x21fe1be844c8f3f 0x2a8a561c2290a35 0x2a8e00681d7000e))) (q (q (w 0x22443f1c3550fc5 0x1e7c52c4ad786fa 0x25242618a948f3f 0x694495834c95f3) (w 0x1f8e3f183e2961b 0x197e33a857f0cbd 0x1e0a0fac02303e9 0x16745b9c7ab0afa)) (q (w 0xc2c090867a96eb 0x2dee14d8aa90f36 0x2dec34ac5790d29 0x2dee3cf863d064a) (w 0x2dfc348c57b0d21 0x1a645ba855f0c7a 0x1e7c34c86950f3e 0x137431584ae9703)))) (q (q (q (w 0x284c37b84c10736 0x253c0ec81cd0c86 0x1a54255829b1286 0x13cc5bd8677093a) (w 0x2e0434785a10d26 0x2dd42af863d049a 0x1a521cdc79f0d32 0xc8c5c0868f95f2)) (q (w 0xe6c17582f10d1a 0x1a645ba855f0c7a 0x13ec45c439b8f3e 0x1a3433d805703e2) (w 0x190c091812116da 0xa6c5bf830b155e 0xc940bb865502ca 0x1a642af869516de))) (q (q (w 0xbc4347868c89f7 0xc9427d8b7b05d6 0x93434c839b16de 0x2dd42af863d0f3e) (w 0x284c5768a9e85d7 0xb2c32187490376 0xbc614d8b7f1286 0xe6e10e8123117d)) (q (w 0x157c42582f10f01 0xbac1798747049a 0x28da27dc63d16ea 0xd142e58a8b00fa) (w 0x1e6c22b81130086 0x2c640578af70ca6 0xb2c54986430402 0x250c5548a9d0fd6))))) (q (q (q (q (w 0x212c2af829b129e 0xd32346c5a105e6 0x2c62347c325034a 0x1a5649f8a870452) (w 0xbac27d868d0f01 0x1a36126863d16ea 0x212c0e588290d29 0x1bde1918b788d2b)) (q (w 0x194c5a9804300f9 0x2a7426182010d1e 0x21241788a13129e 0x2aa4165884b0376) (w 0x594179829b1286 0x19d42bc86708e8f 0xbac346874702ee 0x93431e8b750abe))) (q (q (w 0x1bdc2eb88f48af3 0x175e126863d02ca 0x16842eb86950b01 0x1d1c2bc84fb0992) (w 0x157c17582f30d1a 0x296431e824d16ea 0x1a4c22c876e85d7 0x14a41e58af485e7)) (q (w 0x15f437344fb8a56 0x12c2d445299046 0x15e61e189868a57 0x10ca124c24915c5) (w 0x9341324433857a 0x175e06689d884cb 0x222a338c0cb1575 0x644377468d8582)))) (q (q (q (w 0x1a5604a8a908d27 0x27ba377c28f11fd 0xa0459a46f7800a 0x1d1e0e68a988503) (w 0x152a0fbc1cb03ed 0x66440c4749898a 0x1bde00986f68edf 0x452140c3290501)) (q (w 0x614466411582da 0xb4c0ad89e88f3f 0x6f21a4c3490536 0x58c424c0db01aa) (w 0x18f41a487809117 0x194c321434985d6 0xbc458c894f024e 0x1d44554829b0596))) (q (q (w 0xbac12687810b3a 0x20540de42f18c7a 0x2bb40af87ef024a 0xa6c48782cb0646) (w 0xd2417882f50f02 0x1dfa175c63d05d6 0x8f455f42f194aa 0xbd62bf871a847b)) (q (w 0x1b221a4c2eb159d 0x168c1a4457f956e 0x190e1ab854a8693 0x2a1a3a8c6930dd1) (w 0x77c41a4815848e 0x233614c81be906b 0x23d61918225150d 0x26d43348b610d89))))))))) (q (q (q (q (q (q (q (q (w 0x1e4422b877291ff 0xd4c1b0890c927f 0x261e0ef8252921b 0x1e0a17ac2f50f21) (w 0x12543c142f185e2 0xd261a48702892b 0xd2c4dac8770b01 0x894555834c8697)) (q (w 0x13241a5858111ea 0x2afa1a5c5a10692 0xd1c4da4581842e 0x2c621a5c3490696) (w 0x23d6185879b0126 0x23d419083231581 0x1fac4a18aa903be 0x243a191c2cb0536))) (q (q (w 0xa6c191834115f2 0xd741ab890c8647 0xd24191834a91eb 0xa641478a108647) (w 0xd2e0f682d11082 0xd0450a821704a9 0x1f64268834b068e 0x168419181ed062a)) (q (w 0x240212ac63d0692 0x1a6218ac3b10f52 0x2daa191c6890afa 0x6f454343498afa) (w 0x1d36174874c8697 0x1ea65b28b670d75 0x19fa3ecc1890cc1 0x284a33fc7150316)))) (q (q (q (w 0x194c486c4c30dde 0x22bc45c490f8536 0x6444b849b58536 0x24f44568a2092e3) (w 0xa6406c88b0927b 0x212c45687ac93b3 0x34c37149e9818a 0x243c09186a093df)) (q (w 0x285635d86db02da 0x132c34d8123121d 0x285650a818502f2 0xb2c0e08a951631) (w 0x12ac12a85a49443 0x1eb645787ac946f 0x1caa455c8ab1391 0x2d3a2c1c7370b06))) (q (q (w 0x1aec0b686a10242 0x48c34d48af944a 0x32c59c49c9824e 0x49408f85fc94ab) (w 0x176e2ed833c9523 0x2a6638a858b0e55 0x1b9a3ecc7d90d01 0x41a36bc6d70b16)) (q (w 0x2bda54ec0a10346 0x2abe22884570896 0x1a84065817f0d01 0x2ade0b2811d02c2) (w 0x19ea55dcb4d0d75 0x19ea52ac09314aa 0x68c0a549ef93de 0x72407783029583))))) (q (q (q (q (w 0x23d44f78b19038a 0x5e434d48f5886a 0x2aee55d89ef830a 0x4740c2818b0ced) (w 0x41a08ec9e1156e 0x5821cfc10b073e 0x5e426549e18126 0x2aec4578121156f)) (q (w 0x2ade55b86da95c7 0x54a576c1791531 0xa643d64af5855e 0x27664ec88f48f5b) (w 0xa6c18782251219 0x89c29d8830921b 0x7240df8a12966b 0x15f44114b398382))) (q (q (w 0x261e13b8986969b 0xb6417483fd0d11 0x1b4c1468698969f 0x276442489e90ee6) (w 0x95448788230eaa 0xa6c187857d0956 0x18f448689b5015e 0x28fc4fb428d8f02)) (q (w 0x1b9c4f48b4f0dee 0xc4448689b5121e 0x1e0431e829b0616 0xa3612a828d0e56) (w 0x1c9a47cc09d11f1 0x11e450947298e52 0x26c20e88f50092 0xa6c46386230dba)))) (q (q (q (w 0x1e0414684ab04aa 0x154223cc5890986 0x253a47ac0990136 0x213c19a81cd145e) (w 0x12c02481230f36 0x95431e829b1442 0x1e6e3c08479051a 0x1e6c04987ad0c79)) (q (w 0x1244c1479b851a 0x204454f47ad8096 0xb5c2a782b703be 0x24c04d88f505a6) (w 0xb2c3d68b390132 0x11e451b828d0f36 0x62c32a428d8f02 0x5e42c14479831a))) (q (q (w 0x95414688e90d9e 0x1e6e2be873a8d9f 0x22bc09381851521 0x62c52a81609023) (w 0x55c0b288af8db6 0x243e0b289e1023a 0x253e3678255051a 0x260e55d812315c5)) (q (w 0x954367894f0e42 0x27a450a4721851a 0x2bb4531494f8f52 0x27a6201890093c3) (w 0x954474894f13c1 0x22ba390c721051a 0x9540ab811d127a 0x260c4f0411d82ca)))))) (q (q (q (q (q (w 0x47412a828d115f 0x1cda08ec28d0e42 0x128a2c2c7150b0a 0x88c2c447218bca) (w 0x1ffc13e89991062 0x150a39bc4ab04aa 0x128c1b183c90a16 0xcbc02b8247029a)) (q (w 0x10640ef82ed15ca 0xa7404f82d705a6 0x31405086cf121a 0x2aec13e8737156e) (w 0x95447487a90ffe 0x47414681650956 0x60c330411d946e 0x22ba197cb370d42))) (q (q (w 0xa3412a811d121e 0xa361b78962823b 0x2aa2285c11d16e5 0x5c43424543952a) (w 0x96c10285808d9f 0x158c19c458184b2 0x1ed42fd86370c8e 0x109c08445638c66)) (q (w 0xd5c1a984468e6f 0xb5c06583029063 0x7140dd81bf1632 0x134c4b348af8392) (w 0x26dc0e089da89a7 0x14ca486c37d12ca 0xdbc3eb453384c6 0x1a3634686c08faf)))) (q (q (q (w 0x1952235c46b1061 0x61c32b46c18302 0x1b0433b490f82fa 0xd2e0e3834a8d83) (w 0x24f60dd81c51501 0x267a1a5c1c10695 0xedc1f1494f8446 0xe461c8844692c7)) (q (w 0x14624b2c1271181 0xad405642498492 0x1b024b3c109021e 0x21a438246c1921e) (w 0x5d40b5865693c3 0x1e2c0bc87328caf 0x1b0c0bc872a8f17 0x1e2e3c586ca942b))) (q (q (w 0x28de361816b0d4d 0x1a8434081670d75 0x29560b8867682cf 0x26e24e8c9d10e55) (w 0x5c439249b985c6 0xf3c2f284a8956f 0x29e22f2c913098a 0x1943304a7989a2)) (q (w 0xd8c1b284a295c7 0x58406e81bc95cb 0x1a2c0c3866895db 0x28543ba447988f2) (w 0x13141e787209633 0x67c41e47219226 0x7542688a12907b 0x2cde17d8a929227))))) (q (q (q (q (w 0x1dfa52ac16b14a9 0x19925a7c75907d6 0x199639386bf02ea 0x1b1231fc37b0c7d) (w 0x2aec39686a902d6 0x26fc04a855096a7 0x20940ac40958896 0x2840638108904b)) (q (w 0x24de070893696c3 0x1f6623c87d90e59 0x24c4226801f139d 0x1b225b5c4c506f2) (w 0x204c53b4b6d89b6 0x11ac25148138542 0xd7e1af83610596 0x11ae311829b11e5))) (q (q (w 0x60433d89650ca9 0x230448748f382fa 0x23cc33b85fd1392 0x17f64eb874b02ae) (w 0x295433c817d0d35 0x12dc252416782ce 0x243e211891091e7 0x226645c88991369)) (q (w 0x275c28c822915d9 0x244625483cf0786 0x167c4708aeb13f9 0x23cc38183d10792) (w 0xf3c1e1863d1076 0x12942f2890f0952 0x18f4488877d149a 0x12943be85e5121e)))) (q (q (q (w 0x1cea1e8c8f3149a 0xf422f2c6b102d6 0x196a1e8c4a50b46 0x293a252c295042e) (w 0x24e44b748f395e2 0xc34252830a921f 0x7c407088b8894b 0x12409081bc9223)) (q (w 0x2a224b2c7ef1296 0x47c42c496f800e 0x7024e4c7a310b3 0xca454f4a558242) (w 0xe0c0f784ee9513 0x4840de830895d7 0x243e49c890f1002 0x1a140c5892d1235))) (q (q (w 0x1d6c39387650e12 0x24b60918a549237 0x1a3a52ac11f12f5 0x1c437f4aed85fe) (w 0x2dbe11181bc95e3 0x28144b2813d061e 0x15244d44a058536 0x243c49c830911d6)) (q (w 0xd4088490f844a 0x28c4502854911e6 0x278c4b0830f153e 0x4f419381470652) (w 0xdb425b88db121e 0x12842cf8a79113e 0x1df411283d1093e 0xf3c1e1883a806b))))))) (q (q (q (q (q (q (w 0x108c21488ee827b 0x4f4214c4a3028f 0x1df401a8ae50e42 0xb843a7449f8c7a) (w 0x1c40ca86d2896f 0x18f4381857d0ed2 0x2c523a7c3d1093e 0x23bc20d8b3914aa)) (q (w 0x216458a48f38ed2 0x15f43b488f308fe 0xf3c1e185190452 0x18f41e881470946) (w 0x1c8424f870315ca 0x1ef224fc77d0e9e 0x2ccc54f47bd8982 0x226445c847f03ca))) (q (q (w 0x146411489d9152e 0x11ac1e783c311c2 0x1c8457281470946 0x10bc577446b8efa) (w 0x50434a447f8846 0x29540af8163037a 0x5e43694141823e 0xb7c58e489994a6)) (q (w 0x207444c48f38316 0x93c34c85df10b2 0x1c4c13181dd11e6 0x1da439d879d0f22) (w 0x1464109857d1682 0x18f409e87030b32 0xf3c24f83d1091a 0x1c840a384a30786)))) (q (q (q (w 0x16743a78ae50efa 0x2a5c3f54899893e 0x18f447082291572 0xf3c1e185150a32) (w 0x2b9424f81470946 0x22643be874f0e42 0xce42c982f0893f 0x13cc25b85f50c72)) (q (w 0x1dfc3bd81dd04c6 0xd42cf8b6b0dfe 0x1df41e88a9b1322 0x1e1459087190ef2) (w 0x1e0c386872b05c2 0x5043d142f1893e 0x4f428c86ff0452 0x51c25183cf0786))) (q (q (w 0xf441788ae50e42 0x2c8438c87590efa 0x4f45784141893e 0x1c8436181470946) (w 0x5042d1819315ca 0x1c643ac877d07a2 0x1e8a0a0c49f1642 0xf4401a86ff032a)) (q (w 0x127c59087190eb2 0x23cc4e48688806b 0x16643bf41478e56 0x4f437f814705e3) (w 0x1dd42148719091a 0xf4401a8ae50e42 0x1c3459087590efa 0x50201ac141093e))))) (q (q (q (q (w 0x1b9a01ac0350b3a 0x225449b87430ca6 0x1c643bc8a9b1322 0x7642ec85b28283) (w 0x14844a185cd0b76 0xb6417382e50c4e 0x98c58e8a53094e 0x2cdc34489d105e2)) (q (w 0x143c246872b08d6 0xa6c3c286e50eee 0x4f437f87590eea 0x11fc1e881410946) (w 0x1df45908719006a 0x4f437f82eb093e 0x11fc0a087750946 0x1df424f8719006a))) (q (q (w 0x1cca01acb2107a2 0x196209ec72b0b0e 0xd20a0c69b0302 0x195c0a0403586be) (w 0x51e12b87028283 0x1ada172c3590c85 0x2d42173c6870d1a 0x1c0a175c6f50ab2)) (q (w 0x14e407542f180e2 0x18c381435f880a 0x101658b8b1e87a3 0x532214c7c90c4d) (w 0x207c259446b80a2 0x12c41df853488ff 0xefe1f7861d0c6e 0x12c21f7c0e112f9)))) (q (q (q (w 0x392246c3e70922 0x56224fc0030016 0x22605880f10112 0x2c6084847b010d) (w 0x1c0a251c1271319 0xf841da44a795a6 0x14860e6850c8a33 0x10b415780fd0155)) (q (w 0xc2c022815302a2 0x3f6091800b061a 0xf820a9c31f15b1 0x89412d85171192) (w 0xa6614c8aa6855f 0x267a072ca1901c9 0x289c006442d844a 0xb4a2c9c2231106))) (q (q (w 0x35c36d45cd85f2 0x26ec12b45d981ba 0x8b40018a7c8c6f 0x190e38889e08c73) (w 0x3aa343c8310e7d 0x1f3a346c5150782 0x1e7234dc0b502e2 0x8944e346f596be)) (q (w 0x1c465a487268dff 0x149a29ac26b0a69 0x5c446245278436 0x1c8643b87028e33) (w 0x2cba39fc6ff0e05 0x9c4a344a18942 0x1d3e24984ae8e87 0x21da3d1c3250619)))))) (q (q (q (q (q (w 0x98c34d47c98486 0x22661f884b08fd7 0x12ca152c2a50b59 0x207444c45ad87d6) (w 0xc2c3318308918b 0x232626d87308cc7 0x5c11982a910c5 0xcfc04480f103f6)) (q (w 0xe4c27c401781e6 0x952078c3df07c2 0x5c19d40f38b3a 0x7ee3dd833a802f) (w 0x7b44bc84c3118d 0x8ce11182251286 0xcc53b88610c79 0x42c155809e84ab))) (q (q (w 0x3ec4de82be8553 0x1d2415783310552 0xedc0e484170712 0x1caa154c3e1003a) (w 0xec43be42ab946e 0xcc61d5877c855f 0x89423a8a2f0215 0x7244b743938f86)) (q (w 0x218e0b0895f0186 0x11d2470c475097d 0x2cb44c843318662 0x23c1c9413b8276) (w 0x4ec094812b151e 0x27d425f857912de 0x27d41988401114e 0x4a619889f4811f)))) (q (q (q (w 0x10bc21882a900fd 0x29342548a75114a 0x9544c8413b8786 0x14b43be89010276) (w 0x4a425f83c312de 0x9f420089f5011e 0x23e13c827504de 0x9bc04787c510c5)) (q (w 0x17a047c9f504ea 0x1fc1bb82411322 0x17e200802707c2 0x105c1c487490f01) (w 0xedc452836d085e 0x221a094c4bf0786 0x28403f81110482 0x23c0948a4d0066))) (q (q (w 0x167c02f834b0b46 0xcc425f83c3076e 0xabc20083e10802 0x2d94396405f93ea) (w 0x4a6131824e811f 0xea209dc3990821 0xbc08642558782 0x9f60d18a56805f)) (q (w 0x1d32154c47f1241 0x4840a5433188b6 0xe4e1148a1686ef 0x1fa1ccc4b10ee9) (w 0xa3c169402b8056 0x98c2e0428f85da 0x9c432d43a984ba 0x1b140b8808e84e3))))) (q (q (q (q (w 0x1e02047c7a90d16 0xbcc3c643c18536 0x1e9c131873a85e7 0x11fe50587648787) (w 0x29622bccb110ed1 0x48c24b474d8232 0x218e43989e28f8b 0xbaa452c2250a2d)) (q (w 0x25c47c880b0b9a 0x231c57e86dd09ae 0x2afa175c29b0c46 0x10ea2e6c1ff10c2) (w 0x248622c890f8176 0x241a49bc2251385 0x14aa483c12d12d6 0x110c4f949398006))) (q (q (w 0x1f963f283e2928f 0x14220fac1f507c1 0x102c45844e589ca 0x2a4c06982f7001a) (w 0x210c08e86971666 0xa6c48988951442 0x15ec3d045098596 0x28841fe8ad5098a)) (q (w 0x115c5b943fd8f56 0x1664228850915ee 0x1a0423c88d28a13 0xab4057800d05ee) (w 0x139c57b88b91286 0xf8c44886dd06de 0x1341f2840307ea 0xa6c4898ab30472)))) (q (q (q (w 0x11e64a085990596 0x139c45c80af1215 0xf8c36e8af706de 0x12c1f283f51122) (w 0x11e418788a70f8a 0x1664165829b1226 0xc0c51183fc88f3 0x79c16c8553056e)) (q (w 0xb4c51c8abb15de 0x24b4092809b05ae 0x288414d809311ea 0x1a045b389f68127) (w 0x250c06286f705b2 0xa6c0f685e110de 0xbaa3d0c94b0622 0x10d43d0869d098a))) (q (q (w 0x22f44a582390536 0x106c06c844e85d7 0xff434b40d986fa 0x24c06c8af705d6) (w 0x14242cc84791442 0x175206cc5990a16 0x22c438582eb9102 0x2ccc54980d305ee)) (q (w 0xbac55243fd8536 0xb4c4da828f03fe 0x166414d891305ae 0x8741118638851f) (w 0x1ba429588bd0ca6 0x1a2c1fe828f018a 0x211c1e8421d81b2 0x21ac20185410cd2)))))))) (q (q (q (q (q (q (q (w 0x31406586e90d8a 0x131446140c58536 0x1a2c10e80c514c2 0x166414d80d90f22) (w 0xc441f282a8818b 0x62c14d894110d6 0x173416b40d988c2 0x154c10ec6f715c2)) (q (w 0x252c11c83110dd6 0x3645108093117a 0xa6c489846105d2 0xa6c10e40938316) (w 0x3664a588bd0472 0x24e2cc809316e5 0x2c1210ec57b0e65 0x24e56780c50126))) (q (q (w 0x316577809b01b1 0x166456780930a15 0x13b429e88548127 0x1fba06cc1f10702) (w 0x27bc28988291686 0x100c45b83df16ce 0x1ffa147c17902ca 0x62c14786550ff2)) (q (w 0x582147c165031a 0x19843ff81890ce2 0x286a154c1650006 0x2aec41482ed0502) (w 0xa3c15488b70f52 0x22e2140caa902ca 0x1fba147c0230042 0x144c154c4b30852)))) (q (q (q (w 0x1db41f083e307ca 0x2aa416c80cf01c2 0x115c15442eb851e 0xf8c1f28af70a26) (w 0x7940f581f51142 0xa0458282eb05ae 0xb6414d891316e6 0x150c06c84c31552)) (q (w 0x2b3c049828f0b32 0x24e079859f0af2 0x13b446585730a19 0x130c56a40d98ffa) (w 0x1692154caa90503 0xc3c54783291572 0xaa457e85130fde 0x36c1f083e301b2))) (q (q (w 0xc14d801f01c2 0xbae1478aa9000a 0x185c40e848b0731 0x165420985f30bf2) (w 0x5845828aef02ca 0x169424484970ada 0x28bc0898a9f0652 0xb6428987ef061e)) (q (w 0x7ac38181e51552 0x2b5414d82d7074a 0x7d41f182a907ca 0xb5c0f281eb03e2) (w 0xa3c554829b05d6 0x794544848883eb 0xbae14d82d702c2 0x2d0403187b30da1))))) (q (q (q (q (w 0xce42fb884d16ba 0x19ac582870304ca 0x33c06d80e50e06 0xc3c517831105d6) (w 0xa6c26285130fde 0x39655482d9000a 0x39415481f101b1 0xf9425e84b907de)) (q (w 0xa6c1f083e31006 0x7d456a859b051e 0x104c41340d99552 0xadc4308aef0226) (w 0x15cc3b3830308b6 0x2b5426187fd09da 0x1d5c45c80af0536 0x1a14079872702e2))) (q (q (w 0x1d84198876681cb 0x8e437087fd05f2 0x44c45e894b10c2 0x1fc42f985c30e32) (w 0x5c407287e90e06 0x36c34287570d7e 0xa6c45c80cf01c2 0x1d9455482d9051e)) (q (w 0x4a2070c0f30e4e 0xadc10986230f7a 0x13043db40e5945e 0x1b8457c8ad50622) (w 0xb643b384f301ca 0x3cc39382630ec2 0x252419486a481cb 0x26dc3b487710f3e)))) (q (q (q (w 0x15d417d875b0dc2 0xc072859b05de 0x2aa416c828f0012 0x7940ec87270eca) (w 0x3840f881eb0e06 0xa0404980f301b2 0x2aa406c80e103e2 0x1a5206cc09301e6)) (q (w 0x1c0a070c2990472 0x39656c833d138a 0x188a0f8c6cf0d7d 0x235a0fac56d1572) (w 0x224424f85a5032a 0x25041568ad50986 0xe22140c94303ea 0x34c54f850d09d6))) (q (q (w 0x1ec40fa828105ee 0x8e4114804d07c6 0x34e4a082ad1286 0x213c52c86570279) (w 0x4f65a988d70802 0x7d62e1815914b1 0x44c58287f10be6 0x96c3818127015e)) (q (w 0x250c16c829b061e 0xcec3dd86cc8503 0x12c09e8b050502 0xc3c0898123024e) (w 0x250c15682d901a6 0xa6c43589410622 0x1fcc25840d3815e 0x100438189d515b2)))))) (q (q (q (q (q (w 0xcf412e8701112e 0x18742f9804907ca 0x2d4c2008140827b 0xa040fa813c8503) (w 0x48c08989410622 0xa6c4358b05024e 0x1114463413d815e 0x7d61f185a90986)) (q (w 0x153437784d71549 0xf8c0fa81e709ce 0x22f43298239009a 0x250414d80d3027a) (w 0x173454f86fa81a7 0x7fc14d88bd0472 0x102c456413d8566 0xf8c56a84e7153e))) (q (q (w 0x7fc159813d0096 0x250406982d705a6 0x139c4b140d38536 0x151c44089b50ca2) (w 0xb5c0ff82b7153e 0x3142b6880b06d2 0xa6c16984d10382 0x139c4d141f581a6)) (q (w 0x7d455e8949136a 0x70406282b7153e 0xb4c0ff80d309a2 0xb4c56a829b05ae) (w 0xd5c46341f58536 0x1fbc34a81bd0382 0x2b544bc89428503 0x144c2d442a9918e)))) (q (q (q (w 0x8cc0f3822d055b 0x2a7c14c8a971286 0x70406282bb01c2 0x7d414082a909a2) (w 0x131415642eb81a6 0xbac1668581045a 0x31414c80e10576 0xaa42688a970382)) (q (w 0x15e406981f50502 0x24e04980f301b2 0xb4c16b813d1295 0xfdc1f040c58536) (w 0x36608985e881a7 0x12ba070c8d50fe1 0xf04168413d88ae 0x7960f282f903eb))) (q (q (w 0x7ea116c9410501 0xa06361872b0556 0xd3211ec4d50479 0x198214cc28305fe) (w 0x50435086bb02d2 0x5a62bd87928283 0x281a154c1271521 0x6b414c42ad843e)) (q (w 0x46e08d89708533 0x26da0d5c1ab0941 0xd8c31f42cd9062 0x17e0d7805e85a3) (w 0x23ba175c7c91149 0x5942fe43039062 0x75e0eb896e8663 0x164a05bc173016d))))) (q (q (q (q (w 0x244834339824e 0xfbe01089468733 0xb4208ec55f0239 0xffc1af42d186ce) (w 0xbfc17e800686bf 0xff6263854e86cf 0x49441985870c89 0x10a622b8a228817)) (q (w 0x202223cc63b0d6d 0x4cc086449f8e8a 0xc56b82cc8267 0x12864ef89db06fa) (w 0x131e3d8896907bd 0x1a221cac39509c9 0x12c422c8b770926 0x1c6a26ac4350966))) (q (q (w 0x14b407544e58cfe 0x1a2405a870c89db 0x4ac02181548a13 0x2ba4115412b825e) (w 0x106c14f85508457 0xe9e1d387848a57 0x28222a0c2a30115 0x31c54e454384e6)) (q (w 0x15b638b8b608abf 0x1acc2fc85911189 0x250a2bac26b067a 0x16060ef8835040a) (w 0x1f4a2c3c4930ed1 0xc7c391459185c6 0x2172189c3130d3e 0x164e37a81dd12fe)))) (q (q (q (w 0x1d62095c12b029d 0x9dc13845878b0e 0x9de0c888b684e3 0x8f628a823d0a35) (w 0x20c04081a3119d 0x4940118a6e8b53 0x60433445cd8fd2 0x60619786a90e5a)) (q (w 0x43a197c4370959 0xd3c02041338266 0x1392020c3db077a 0x2a645b4818b0fee) (w 0x12cc1f48498869f 0xba436843bd895e 0xb4c54980df0cf2 0xa543c043e985b2))) (q (q (w 0xdde0508376852b 0x42221bc0271299 0x1c9215ac10f056a 0x199a0b5c6a302d6) (w 0x2db224cc72b02ea 0x139636686d10afe 0x1fba0f8c1f10e4d 0xcfa122c2450476)) (q (w 0x141c3457f902e 0x1054233844a870f 0xe7416689308bab 0x2b2a2f4c4c506f2) (w 0x10541b086dd0856 0x1a2c0c2868086c3 0x5f4354442b8cee 0x18e640089888bfb))))))) (q (q (q (q (q (q (w 0x18ee20083ff04c9 0x269231fc321167d 0x5d436643218642 0x134a322c7350cde) (w 0xdb2274c4e90ae2 0x5421cec99b073a 0x14405582b98572 0x24c3c040ab8016)) (q (w 0x1b0a329c3d70ae3 0x15f42f144998932 0x15d61f885748caf 0x542333c6530c79) (w 0x92e02d824b079e 0x24e3c080930c79 0x3121e7c8830e05 0x231c57e809b012e))) (q (q (w 0x207409e429b8536 0x18cc27046318c62 0x19be001894e8cd7 0x24013805f0109) (w 0x15f435346718802 0x98c0a346778d62 0x65c0af467f84ba 0x1a5e0e6889a8d2b)) (q (w 0xc15489950671 0x1fa43be469d8446 0x1a8600f89e48d3f 0x836275820d1501) (w 0x83e1d0820f0a19 0xcea1d0c40310cd 0x13ae31385fb0b1e 0x24458388610215)))) (q (q (q (w 0x28c58346a38136 0x58a04fc6a3013e 0x145a051c1eb13f2 0xbac5434517902a) (w 0xff64ad83fc85d7 0x29c419c82231325 0x1b0e2b587488d4b 0x13f65518a9f09f9)) (q (w 0xdf44a8853f07c1 0x277c00f88a08a7f 0xe4418146cd93b6 0xe462688ad68607) (w 0x1b3e150895b15e9 0x1b86195832d0021 0x1322377c29115f9 0x9ec5078adf0642))) (q (q (w 0x1e3a264c22510ee 0x1bde387868b0f82 0xbaa37dc96d0961 0x212416b42eb844a) (w 0x1c0606d80a285af 0x243a385c2e3058d 0x1fb4259471b88b6 0x170c307861d0876)) (q (w 0x1d242c144b38b8a 0x9641028abf056e 0x86c11386db012e 0x3cc0f6872f0e3e) (w 0x161210dcab10bc2 0x178410d80211456 0x86e2cb81ed01e6 0x1bf407985970b09))))) (q (q (q (q (w 0x90c41f458381e6 0x210410482371436 0x3cc3978a2d0522 0x1bf42c1821b03da) (w 0x1a62104c77d01e6 0x108c2a7421b8d22 0x292c3814243885e 0x161651587808b07)) (q (w 0x165e24784910ba1 0xd3a2f0c1650e95 0x1a2c5b3816511b6 0x211219bc3370856) (w 0xd54524442b87ee 0x13cc37b435586b2 0x1e3c4f687890f1a 0x183e05a832286b3))) (q (q (w 0x1e02158c4d70561 0x19443be44d78aa2 0xe1c3c045518f02 0x1b7449989aa870f) (w 0xa7e14f88f50a9a 0xaaa348c59b16a5 0xaae52c85e50afa 0x247a19bc3370d01)) (q (w 0x1952120c241047e 0x19e232ac65902e2 0x195632a818702ea 0x2a7a32cc8c90e69) (w 0x156c3a446f7864e 0x20fc3c046fd9246 0xa4614887808e3f 0x1e0214bc2970f01)))) (q (q (q (w 0x156c3c045598ab2 0x15362a687808ab7 0x1e022a5c54b0f01 0x13143c0454f8a9e) (w 0x1c964008780898b 0x1e022a4c5490f01 0x10543c045478a8e 0x106620c8780882b)) (q (w 0x1e0220dc41b0f01 0xa743c045578aae 0x18063008780853b 0x1e02312c6250f01) (w 0x24243c047279172 0x1d1649187808e5f 0x1e023a4c7cb0f01 0x255c3c046dd8dba))) (q (q (w 0x1e2649287808ecb 0x1e023c9c7db0f01 0x1fec3c047a19336 0x1ec64d887808f53) (w 0x1e023d9c9ab0f01 0x2a543c047b7943e 0x1ef650987808f77 0x1e021c2c3850f01)) (q (w 0x188c3c047c59552 0x1f263f787808c47 0x1e023a3c7470f01 0x2bbc3c042cb8596) (w 0x1f4e4df87808f97 0x1e023edc9490f01 0x23f43c047ed95aa 0x1fde57e87808fdf)))))) (q (q (q (q (q (w 0x1e023fdc98b0f01 0x2ccc3c047fd94c2 0x20264da87809003 0x1e0240acb390f01) (w 0xd43c048179442 0x209e4888780806b 0x1e0204ac0950f01 0x25943c048299282)) (q (w 0x129625287809067 0x1e0225bc4b70f01 0x2d5c3c04835917a 0xb961728780907f) (w 0x1e02328c6510f01 0x28b43c042338466 0x210e4a587809083 0x1e02062c0c50f01))) (q (q (w 0x15143c0422d845a 0xa3e14787808a8b 0x1e02422c9550f01 0x9143c0452b8a56) (w 0x16062c08780848b 0x1e022f4c5e90f01 0xc843c0463f8c7e 0x1bbe37787808643)) (q (w 0x1e021cec39d0f01 0x18e43c043fd87fa 0xd861b087808c73 0x1e022eac5d50f01) (w 0x1b0c3c0429b8536 0x212651487808d87 0x1e02121c2430f01 0x1bf43c0429f853e)))) (q (q (q (w 0x21341c785368dfb 0xcf435985f70a3e 0x28e06e80a2871f 0xc444d485490611) (w 0x2b3c582882f0efa 0x974128807b07c2 0xc1c2a6425182ca 0x94443b82570986)) (q (w 0x1144239856b0362 0x7bc01182cd1126 0xc2cd84970d3e 0x3740b0897b14aa) (w 0x271c1708b7283df 0x12bc31385fb044a 0x594567877d160a 0x1144051898103de))) (q (q (w 0xb3406e81610976 0x12ec24b80030046 0x29540018023059a 0x1e3a051c0dd02c2) (w 0x28c34f41ef892a 0x28c49b877c8147 0xbaa051c0dd02c2 0x49c12b81c104f6)) (q (w 0x18e2128c225024a 0x26541aa84d10672 0xbaa128c22504a2 0x9460518251151a) (w 0xc3213dcb710f21 0xb2c1a287b316de 0xce62ce815f0146 0x28c09382510815))))) (q (q (q (q (w 0x26a420542518672 0x49c05181c11156 0xd5431c4339824a 0xd1619c80a30efa) (w 0x2b4c5138a9f1669 0xeca1aac223132a 0x13441b582890a7e 0x1a74423899f1106)) (q (w 0x28c403835504a2 0x13c19486930262 0xce40af830d027e 0x94431b83450446) (w 0xd14111830d061e 0xc4d0404f8672 0x4c648e83228147 0x4be4d7812f02a1))) (q (q (w 0x214209fc74b0ea1 0x50c03e425186c6 0x26604c854e8287 0x238219cc2b30601) (w 0xcc4c8805900ee 0xd16175860480ef 0x1aba032c0650e21 0x4c2b641ef83de)) (q (w 0xbf417f800c86ab 0x1ba40bb801486d7 0x102e0b288da8767 0x2904349874b0db5) (w 0x12ee0c585fc892b 0xcdc25d8a7f0e59 0x13460bd86a88977 0x147e353816d0ee9)))) (q (q (q (w 0x1a0429fc4f30f81 0x1cd439c87050e62 0x98c59385f68a93 0x29a40eb456b95b2) (w 0x23940c184b08adb 0x41a0c1c7910cea 0x1dc43ad402d805a 0x16be2d7878e8bef)) (q (w 0x1cea2fec2e10675 0x1c0a18bc313062e 0x8c410a404f809e 0x74c0e78656842b) (w 0xcc20e7c77903aa 0xfc429a41d3832a 0xcc642f843883ab 0x532210c4210fc5))) (q (q (w 0x11aa023c0470096 0x1004476446b8346 0x18de49f87aa8a6b 0xc4e18b83130e29) (w 0x18f45ae8a4b07a1 0xf8c1b483b714b2 0x107407680210006 0x12c218bc667012e)) (q (w 0x10e21e8c66911e2 0x1cac22b86398e0e 0x44232bc7830eea 0x45416c86b10346) (w 0x2a0c3d586370662 0x206c19841158afa 0x195c22b84f3033a 0x2bc08a877b0f06)))))))))) (q (q (q (q (q (q (w 0x4565678b4115ee 0x13c40d184970df5 0x2c9416c85770222 0x1c8c525870303ba) (w 0x1cec0bc83a90b16 0x7c2be879d0e26 0x1bea0cec59d0032 0x15dc1c784f11636)) (q (w 0x15fc16c82db05ba 0x1cac31c83a908aa 0x1ddc3868785142a 0x2d040ce87410dca) (w 0x219c1f2801f015e 0x296408a8acf0b3a 0xf8c1f283b70b0a 0xc57b841310ce))) (q (q (w 0xda400c8021003e 0x10742128427083e 0x267451985350742 0x25c07680e7062e) (w 0xd5c06940e78cce 0x73c0738415088a 0xec41fa834a81a7 0xd5c06883e307c2)) (q (w 0x39c20a8445012e 0x15f458440e7839e 0x1c0c08aca590f0e 0x292c31e40d381a6) (w 0x199c07380e301a6 0x6940a640d3812e 0x6761d984ca81cf 0xd2a069c0d30ef9)))) (q (q (q (w 0xa843de41a38b3e 0x268c34b8513044a 0x8412c825b07c6 0xc5e04b88ab12f2) (w 0x96c15084e70f79 0x21e402489390d2e 0x57c18b812712b2 0x25c2d1859b097a)) (q (w 0x105406983ff0802 0xc5e0e78357025a 0x164c0bd87cf0a91 0x1e4c33b832316ba) (w 0xd2c3fc8021032a 0x26042cd877d0b92 0x105457b863d097a 0x10041fc8097015e))) (q (q (w 0x4b42d1863b07fe 0xc5c38180d306ae 0x11144ac417b839e 0x7240e087bc862f) (w 0xe3e04b8357137a 0xf840af844511cd 0x166c433838f114e 0x199c0bd80d3012e)) (q (w 0x5ec568879102f7 0x10e41f288d0871f 0x2bdc074876d10ce 0x5ec04b8413015e) (w 0xe3c2cc83a18cce 0xfd65a689cc8753 0x1df41d883a901ba 0x173a1d4c0d3012e))))) (q (q (q (q (w 0x1b542e9870303ba 0x176448685d71156 0x25c1ab80af0be2 0x110406980dd0cce) (w 0x1f3a157c3a9055e 0x73c21043a983ba 0xffe1b4841c87f3 0x22cc5bb857d0d11)) (q (w 0x260430e882b0872 0x841f083e509aa 0xe3c1578af701d2 0x199c04b8413015e) (w 0xcc61718330855f 0x1a2c3c6878f0f7e 0x16741d0876d0e1e 0x2bdc0bd8413015e))) (q (q (w 0xabc2c285a10cce 0x199c0748021003e 0x279c1ff83b7012e 0xfd2074c667012e) (w 0x3a406e877d0762 0x20fa074c0d3012e 0xec40e381c50392 0x334064809706ae)) (q (w 0x1df40e780d301d2 0x181429c87a881d3 0x240456182a1039a 0x1e240de82270dba) (w 0xabe1b487fb098a 0x10741b283890efa 0x25c1ab84450042 0x3a41f180e90cce)))) (q (q (q (w 0xe3e04b852881d3 0x25e427784c5076d 0xe3c01087e507c6 0xede45983228743) (w 0x125c42988dd0c79 0x1db443484ad0b42 0x137416c84f10aee 0x17bc317861d058e)) (q (w 0xedc30a86111056 0xf9437a81dd159e 0x151c12d841d0e06 0x104c26084c30a26) (w 0xcc21dbc3e307f2 0xcc63bf878309e6 0xfd6162828b0fed 0x18f408f81ef0915))) (q (q (w 0x44c19883f505c6 0x183430c86150bde 0x16743b686f50872 0x13420f7c3230806) (w 0x18f45ae811f0312 0x5940af832303de 0x12ec46e834e8313 0x2bc0c481ef8fb2)) (q (w 0x3a44c0817b0826 0xe943338af70192 0xedc04b80d301ba 0x219c1f18af70742) (w 0xe3c01080dd0192 0x34c04b80af12f2 0x326333898102f6 0x594333831713cd)))))) (q (q (q (q (w 0x37606980c901d2 0x16220bdc16512b1 0xe241ee82af0b92 0xd5c20e836502f6) (w 0x3240018165012e 0x3a406980dd019a 0x34c064895d0cce 0x252064c0e902ca)) (q (w 0x19bc4cf82270986 0x32400180f31232 0x110c23387e281a7 0x34e06980dd839e) (w 0x111a074c0c912e5 0xff40a5417b8192 0x39e0d280f301ce 0x152c300842f02a1))) (q (q (w 0x24ec18684c3008a 0x153a0c4c3250246 0x3d4052855d1026 0x5460a8814b0862) (w 0x14e02980450629 0x2c3420880fb1299 0xc540e58b030902 0x73c0d288a70092)) (q (w 0x3d4108800c855f 0xcac42783410686 0x14c157815101ce 0x141c0c480950986) (w 0x24640fc81a50b3a 0x3cc074800301a6 0x14e0e785a30192 0x14a069c0450491)))) (q (q (w 0xc07680e30b42 0x1e8c04a405381e6 0xec4261804d0096 0x3b4064891900a6) (w 0x3b406e80f30006 0x14e079800301c6 0x4ac4ad89330a9d 0x69409180f3006a)) (q (w 0x18f204ac46708e6 0x6940a580dd864a 0x73c007871700aa 0x3b422080f9012a) (w 0x14c079800301c6 0xab 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1825580289944514897476308764278790),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(11,239478555724302879372056982676053456799775627191435274),(18,7933032294136094572679),(21,7674750846158937096327),(22,55616823422429918951276679),(23,65289410679054060817121415),(26,14832820430),(32,55497419007054343473973257905663180870),(35,8117481711128026448011),(39,118210050646062),(41,62569032319924574599921803),(42,65591346868961147536687243),(46,544755279439118145865691332752),(47,68917073685218819629588625),(50,74961001739456565005770769),(59,4624946521289065194346043797512329),(68,708186330525489717430808944659),(69,282270278373146871828672757766),(71,1008911880251703329),(73,1499214),(76,134154512720019),(79,35893050571880007484490012111953641619),(81,1058472368484507787),(84,65289853400927223210492040),(85,4462655047742850250367179798225035),(88,310374242490502703344517289643383903584392),(91,436899197472727065),(95,117570471175457090184601610),(98,102816619380886),(100,14161666199),(105,1080993116742328459),(108,46849454592792328503812118),(110,12953559197),(112,279794095989347741577211330592),(114,11806681881237535555616),(116,972895730905194647),(117,1062978719843991756),(120,1026942225639669967),(121,1581239),(126,8117544776917985763467),(138,10604380207),(139,86441553801713007995387935),(140,13824811039),(141,824246153520504977),(142,1035928528602734689),(148,11142342363015744405542),(149,544750443661998666759114227858),(150,8412728724089973891266),(151,544750443661998666759114162314),(152,123709487833112),(153,65288783368159464466333832),(157,8855446081008154804368),(158,12987052816778924843040),(159,554662123266328911722218397792),(160,864778000343892001),(161,57128238951367436309504136),(163,11812552750),(169,96718677764131256539545629),(179,864778000343957537),(180,1053941280395296893),(181,878307490922766367),(189,972895730905170071),(192,1008911880117420065),(193,106393737195253085651042333),(201,106115422740637),(202,123707608785053),(206,67705675727151245697269793),(208,123708011438230),(209,8670983131222074540166),(212,7121285486749087408273),(213,8301958157414907936913),(219,11806208971389213605905),(221,873790146729820294),(222,873792345753075846),(223,873796743799586950),(224,124804368777350),(225,14905419600110310195234),(226,873791246241448070),(227,873793445264703622),(228,873797843311214726),(231,229),(233,68010010295535137878188065),(234,13577312604388260847633),(235,1026919682832433320),(237,13208413748962376736809),(241,1044962122311000233),(242,1121499123834757255),(247,1008911880318812193),(248,7600923336368410181665),(249,819750800968704134),(250,102816686727334),(251,8486322025807343886470),(253,19647258430245742634549270),(260,127005874454574),(262,9150666051479267647654),(263,136355549880457),(266,10994750418568285085706),(269,15704719384),(270,128655746375744),(277,56221766037669437796352171),(278,846779546565009542),(281,6899911046515867869335),(283,1026919682966642856),(286,1058470170803470504),(288,544757696995631995089851752600),(289,14832804018),(290,102816619536525),(293,507612242114560930430376452250),(296,1117015867454496920),(298,923349534779777160),(306,1080969473349263407),(307,26296202859679909463449626),(312,8892357563211104788655),(315,824246153520488583),(317,1117015863091757145),(318,65289410557456870878118033),(320,475416733411250311366615187478),(326,132505043869767),(327,109413957820551),(328,12282405043),(330,12550840499),(331,12148170899),(332,869298093518168209),(333,124259176767671),(334,12282388627),(335,136354609979539),(336,837769598330101906),(338,2312442301262406305528384630046738),(340,842260551895662620),(341,105563720744993),(342,1085496717980688557),(344,134702188298408),(346,7969808679346279465096),(348,66497598520821549844570252),(357,2031811),(358,972895730300936330),(360,118210990121095),(363,58639654561375245726638218),(370,1999043),(371,963870386419859479),(373,1080993118353318063),(376,11677589535),(377,8855446079355061403737),(378,15033909344),(385,8486475169637500330190),(393,105565599793213),(394,8855495615104014434443),(396,123617277192009961460531234),(400,106115422920874),(401,1245208),(407,29319845722928921512116294),(409,1117024664621293736),(411,1008911879848075288),(412,9150449855604658192552),(418,594282251809214597388112937128),(420,98967590600829),(421,8855495607955443761286),(424,194621209395299),(426,564565645203929936007949082760),(428,5030631862445970836595770831593519),(429,14942313105852063088706),(431,8892389117548709028049),(432,1017931727581036678),(435,8412584594056007590023),(437,8412584594056007590027),(443,56826413324833400894414988),(450,8671014676764995207368),(451,1035946125620854931),(454,59822521789457141373682874577469112358),(456,8523418198480667705551),(457,1058449279075737739),(458,131957033328807),(460,8670996659067816632455),(461,869297544030822539),(462,8671010171516301705410),(463,455612715245090992391564951686),(465,65289669010057027776749704),(467,128651182596171),(468,255035295166715121084143968278),(473,67705232996282978609143839),(474,113263389532298),(476,128656686538890),(478,8276094665860160089353458796740640),(479,15200626076826045120544),(480,12550856883),(481,1080969472007086127),(487,11409891374),(488,12987516713378261499920),(500,74961333740315296645193758),(503,126458401448087),(505,64080595611984007657504902),(507,8412670175645416308881),(509,1589806406348177440),(514,68915671611059932532818076),(515,8412728724089973784721),(516,8892357580805304238225),(517,102815008792609),(518,65288746582760457151651976),(519,1085491219281461295),(522,14430150867),(523,118211795427475),(524,14295916691),(525,14430134419),(526,117661972979858),(532,36574286124867380379582496),(533,68916704772862492213264529),(534,8671005645374336917638),(537,134700644655253),(539,53199119357155449502834823),(543,1026940026482221263),(548,68916704763853643288092819),(559,12987052816778052313120),(562,9187505488733838868674),(565,66496713050082214595928203),(567,1121523315976560841),(570,8412728726838417309849),(571,9187505488733100589209),(572,7084369466306188484638),(573,1026942225639678146),(574,1117015867454570701),(575,8855365002462174257199),(576,1058458625931321514),(580,86871888846983),(582,12986944727088460570656),(586,64986847074673984699244608),(587,15033663581),(588,864777999538143265),(591,11843354666614263267366),(592,571997215260460432665081200814),(593,1058448728715944075),(594,8412562077157583814810),(595,129205167005742),(601,86748064946293707244830742),(603,127243907094936548807204902),(605,1008911880117485601),(609,15705358563),(610,15772475619),(611,8744783628215493673154),(612,8671005667915063582895),(613,711649014735487006),(617,9150666051479267909830),(619,15168323762),(621,13208413754460270772294),(623,108202698242195238399959087),(626,7261716728910819167369514036420638),(628,1080990919330308294),(629,13023964330318157512736),(630,8855495625551656878252),(636,1026942225639629000),(637,1080994218401595537),(638,75264524642111064458494120),(639,72846525446946367144100034),(644,819738701105192983),(645,1117019163707097185),(646,1117024664621220008),(651,1080993118353334442),(652,936860886303817866),(655,1008892084478025759),(656,1117024664621220021),(659,129204361732241),(660,9799024774),(661,124259243876499),(662,131957301805228),(664,13577312604388730871887),(665,13577312604388730609711),(666,8302025743848468324497),(669,129207784317098),(671,36574175471421784959795225),(672,282270278373169389826809610246),(673,7600927850414539522192),(674,115),(677,16376414418),(678,16376414386),(679,16376283314),(680,15503868082),(682,2515308503280075497729613917339700),(683,16712114389),(684,16712114357),(685,16443416757),(687,64986551913254707258335368),(689,888878731603387024313852297264),(693,34156139369243294849949728),(694,1049464069583921324),(696,12550856782),(698,37783101264002722077868049),(700,1687630),(704,1058448729051619497),(705,1058448726903808046),(706,129208120033446),(707,113256207982670),(710,37783396393906147640672288),(712,299615645461932311582196629529),(713,126456051392551),(714,96722920708922994317451296),(715,117269494288334069109948482),(723,8855446083207043825808),(724,62871485216827957417484428),(725,11031603344631304355874),(726,12987016787981637378080),(727,136354475212893),(728,15089733908562725388294),(729,747805852612901954708832616486),(730,3449143),(731,1445717610041311280),(732,3514655),(733,3547439),(734,3449113),(735,3547417),(736,11812519982),(737,3383583),(740,102815075917963),(741,29319698112917294823981078),(742,581891969423525057927769571406),(744,14315123807345938333762),(746,118211795427478),(749,19647258394225192691089440),(752,118208171401249),(753,98967590600828),(754,864776898683871263),(755,3383607),(756,1058472920455127178),(759,3547447),(763,8265105228602035347534),(765,3547457),(766,11806461178467179749408),(767,842261101920067731),(768,136354610184402),(769,15052993570294320398402),(770,8560329705972183711912),(771,3383631),(772,3481935),(773,26599578080272879938953242),(775,83566574952471),(777,3514711),(779,3383643),(781,1116972981198831736),(785,134155586724023),(786,8670843515787550220422),(789,2941281),(790,3449191),(791,3481959),(792,13245307233810858565664),(795,1117015867252506713),(798,186),(799,106115422920858),(801,1116998272919207993),(802,8855301933380123099169),(804,36573843403009611417452576),(805,8523350641186648252554),(807,126455515504777),(808,129208120131762),(809,13893066935),(810,711652313672458273),(812,886437612163876186140134916160),(813,1026919683100868776),(814,100949475365906288218857546),(815,12483428368),(817,8633923006042299809964),(818,7600923336367873310753),(819,1695927),(821,1945611670450126886),(823,1035930730847658123),(824,68917073685200126321238151),(825,106394622638973023098249248),(827,1277980),(829,684627416971264024),(831,93466072195121),(835,14497112150),(838,1062978719844016334),(839,7121285486749087408281),(840,1121501870935998497),(841,87421711687819),(842,87421510426769),(843,1080969475833340048),(845,2398324453952576544793),(848,127008760848519),(849,35893435950044598006276804925927374995),(850,4624869766891562727773359695814790),(853,54408008319310178454085665),(854,8855139800492855271457),(858,8670739917045080899614),(864,702645114417717281),(865,1121525515335442642),(867,810742502202261534),(870,69823878815974173573562542),(871,544749839051600474697813344396),(875,102264380407942),(877,864771402066083904),(878,15168348338),(880,8412584596254762442899),(881,6752183951195412414550),(883,80273610948698),(884,1008886590141939808),(885,36574286084320138514333728),(886,109412145684615),(887,1017931175812309138),(889,1022417731398590602),(890,1884262),(891,8375673092609590755485),(893,34155991763780352531103776),(894,9150643533481265217717),(895,96722736381154319414001696),(896,842273747377578119),(897,1425454),(901,11437526291493953937430),(904,9150512907648506642489),(907,8412692696941886718105),(908,10551929459065653248025),(909,12618117929805699014681),(910,102266662387880),(911,129758144553130),(912,129205167063086),(914,873801144060690566),(915,102816619479190),(916,8486466157489234174016),(919,136903292018869),(923,65289853522512868277403784),(926,4612122915974116933661),(927,96722736381093845670412320),(929,7674534665130150518817),(930,9150643533481265234130),(931,9150639005689429024937),(932,129208187412678),(933,118208238706823),(934,13825720367),(935,12987070831177367224352),(943,8486430115490425069607),(945,15705161806),(946,136904366022869),(950,1117015867252736089),(951,118210453299353),(958,234),(964,129758144553162),(965,8634085138376321482785),(969,74962256311735310744092870),(971,1080977170870698031),(973,12885647424),(975,4612122915974116999197),(976,129208120189141),(980,1080993118689001674),(982,1085496714557874315),(983,869295894763380881),(984,136904365793461),(986,3383655),(987,136354609963186),(988,2629919),(989,1117016964952694967),(990,136354609922226),(993,129206509478033),(994,102816686727303),(995,3449209),(996,103366643867818),(997,134154512982199),(998,128106997817542),(999,19647073926779507122053142),(1000,3383599),(1001,1017928976990388370),(1002,109413152407687),(1003,60148524160373325248086104),(1004,1008911879848984609),(1005,1058449279075934381),(1006,869297544366366874),(1007,27203930336646697224339496),(1008,1040456872678252694),(1009,1026940026280861894),(1010,13893214406),(1011,3547423),(1012,129205167055014),(1013,34154552728566677006180377),(1014,124257364811959),(1015,136904365760693),(1016,11806425149669892284448),(1017,1080949679992873053),(1018,10738720915),(1019,124259176693906),(1020,87971601784967),(1021,129208120066218),(1022,1117016964684202134),(1023,1008911880251637793),(1024,118209782390937),(1025,123708951281809),(1026,123705729663121),(1027,118209782210714),(1028,8486344547653704138886),(1029,136355885252793),(1030,109962371203209),(1031,118211527385238),(1032,58035339139943329654644769),(1034,1116999370014802054),(1035,9150427334305368850566),(1036,118208238706841),(1038,3514721),(1039,2892097),(1040,1445708812874547232),(1041,80273610948732),(1042,16926990787607296603275286),(1043,1040449723973427335),(1044,103366643867787),(1045,3383639),(1046,2547999),(1048,14497276099),(1049,7158183480145871085702),(1050,102816619511962),(1051,102815008735371),(1052,14430003350),(1053,1062978718233223343),(1054,1013428125940572305),(1055,1026938374865649832),(1056,129208187412646),(1057,103366643867802),(1058,136904366006482),(1060,8671010163818981802118),(1061,842274297670213779),(1062,3481969),(1065,1080987070167130256),(1066,127007553347719),(1067,118211460325511),(1068,968376734893449369),(1069,1116998273120780461),(1071,1544801199621603384),(1072,102816753819802),(1073,8855495625550381531275),(1074,13872496542762679066649),(1075,114363102060679),(1078,10671570967),(1080,13208332681418425950255),(1081,129207784136843),(1082,96718529974000387191210001),(1083,129205167063215),(1085,279794095952431733781381193750),(1086,19647258430258388293386262),(1087,1040450275608486038),(1088,12685009069),(1090,11437445227251558137903),(1091,8855301948225745174700),(1092,123708951281825),(1093,7158160953350030573706),(1094,972895730905194646),(1095,1013428127551529110),(1099,96768768565387),(1100,12987016787981905428497),(1102,1013428127954157718),(1103,8412728726839155589314),(1104,1026938926433222791),(1105,1116998273120706712),(1107,114363102093451),(1108,1693488158186733624),(1109,932341339932147846),(1111,614076899472173896322188918918),(1114,58337054090517623562469515),(1117,100617260679225),(1119,869297544030929050),(1120,123705729695889),(1126,7158178974346951868550),(1132,87421443293329),(1133,102815075917981),(1134,102815008792721),(1135,118208171548817),(1137,55616491349509745386070151),(1140,10671570977),(1141,118761685926023),(1145,279803768724178326555627741209),(1147,10551929453568162258970),(1148,116010826260627),(1149,1121523315976364201),(1151,1008893188419747873),(1152,129206576603275),(1153,1121531011819782294),(1154,129206576603341),(1162,100616052662425),(1163,36573843362462369485094944),(1164,1040450275608510671),(1165,39881383643388025501506792008601681967),(1168,12618009843414642122777),(1171,1040450275608436886),(1172,972895730301067417),(1173,8412584596254762442891),(1174,1022419930287661190),(1175,4464548965583463874585),(1177,136355885252797),(1178,1040450275608019079),(1181,1058449279075721355),(1182,614090803558139176332473483398),(1186,1085496717980852429),(1190,6494033124652764766344),(1193,8670987639222433071242),(1197,851282596369686674),(1199,87421443252359),(1203,534854175943384603354314457224),(1210,111611974123661),(1211,9150688574425945243852),(1215,12214558774),(1216,1490998),(1217,58035339135439730027274273),(1218,1013428126947156118),(1219,1085468127255675049),(1223,927841582420713503),(1224,8412728729037172129949),(1226,102816485294234),(1227,132503365746742),(1228,132502896590993),(1230,119311374639250),(1231,1035927981598785670),(1233,128656753606794),(1235,8670987641422597144714),(1236,8670987641421523443850),(1238,7674741838960152158348),(1239,8117414157133615882380),(1241,103366643761299),(1244,571996609764109550677863374870),(1248,1121496924475826326),(1251,11806704430571753766944),(1253,1026938926433296519),(1255,8523413684433464967302),(1257,7121276466353612619912),(1259,968376734960574611),(1262,1612398074918617126),(1265,8855495625550381531290),(1267,963870386017198219),(1268,1085496716705276043),(1269,58639691477383589835980938),(1272,101167351980179),(1277,129207784546474),(1278,113260302041135),(1279,62871743471239490652143663),(1280,1008919576832639023),(1281,62871706577752443885592712),(1283,1085496717980573866),(1284,113261375897744),(1286,927847086958313519),(1288,564559297937638673671957897362),(1294,824256600088977543),(1297,36574286124867380446691360),(1298,7084391984856363483200),(1299,102816082665626),(1303,102816753819818),(1304,8375664084311025746090),(1305,121510397894802),(1306,65289410570967669760229511),(1308,10469777501),(1309,8264857502583775559738),(1310,123705729687702),(1311,1116976276981891161),(1312,968361891486474387),(1313,1008893188419584033),(1314,113259362074671),(1315,53199082463666751790989448),(1319,65289927304997658451706002),(1320,788223404620783751),(1321,12987016787981905813536),(1324,1294366),(1325,614090803558139179633424580776),(1326,5030631863957386563715866889134251),(1327,7896161342680993431751),(1329,12483543070),(1330,56221839824645732097507474),(1331,117111814447242),(1333,8634112172072002207878),(1334,255044967790932804960025493521),(1337,896308694488260742),(1339,65288783476248604570755208),(1341,1035941172315086919),(1344,9150666051479267508390),(1345,1117019159747502185),(1346,7158160955549053804682),(1349,1058472370632253579),(1350,1085496715766096047),(1351,711654513434615946),(1357,68917073748281861346967709),(1359,124806650757288),(1360,68915671629080378624761991),(1361,1026919682631073959),(1365,1080993118353236138),(1366,1085496716705767594),(1367,945838393240854617),(1370,13208413754460270772262),(1371,878307482668359705),(1372,1121521114201645228),(1375,1026919682631098536),(1376,56825306493165181198278796),(1377,1058470170803527819),(1378,11437373169657520111647),(1379,47153494062834282639663137),(1380,702645114417979425),(1382,15705309280),(1383,1835104),(1384,15033409632),(1385,129205167055017),(1387,8523422702080295076047),(1388,11806425149670160719904),(1389,26296534901072137126412313),(1390,100615985512583),(1393,864770298594459679),(1394,15034196169),(1395,87971601784979),(1397,1040455773166362759),(1398,7121285482350571135129),(1401,118761685672083),(1403,1753174),(1405,8634112168222034092202),(1407,11437733493362508881970),(1408,1062978718233125037),(1410,1572928),(1411,7084391996402779259034),(1413,1117005965338992671),(1415,927841589400092719),(1416,13825450062),(1417,927825089276403736),(1420,1008911880251195425),(1422,279803768724178326555694850080),(1424,59),(1425,963870381855465495),(1426,240186664156269352916145717279),(1428,7674768860558251925640),(1429,102265185853575),(1430,7674750846159474008204),(1432,55617266144289887205113992),(1434,129207784300683),(1435,1121514516997619865),(1437,8523418179785748267146),(1438,8634098644228005576842),(1440,1966192),(1442,79173159346223),(1443,113259362353199),(1445,927847080649941023),(1447,1080977166776877137),(1449,1008911880251736097),(1450,614090803558139169737283010694),(1452,15704768542),(1453,86869740740625),(1454,1179664),(1456,65289927079803932852248712),(1457,9664061471),(1463,7158178969948368552070),(1464,1116976278793887833),(1465,2031736),(1467,963853891463290969),(1470,7121222423158889521288)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2575931,get4 s2575931 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2575931 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x81c02989fd0b81 0xc07180310402 0x73c495409581e6 0x69401a814e81cf) (w 0x38c076809501ce 0x25602980f30006 0x25408888b506d5 0x3cc00180e3034a)) (q (w 0x282204ac1cf00aa 0x6941a6826d0f5e 0x3414c854281f3 0x14c0d2834d01f2) (w 0x38c04a80a501ee 0x3740e780f30006 0x81c1298a08812b 0xdac08880310402))) (q (q (w 0x69419680e7026e 0xd32073c1cf0092 0x69417f82990a86 0xdc572812a81f3) (w 0x342d18a77014a 0xc12b826d06d6 0x3e450481cf034a 0x48c024805301ce)) (q (w 0xc0718055012a 0xd4095411181e6 0x10c0d2807f01ea 0x15404a812301ce) (w 0xc07680e300a6 0x29dc00640ed81e6 0x6941a687af00f2 0x3ec4e940f5839e)))) (q (q (q (w 0x10c0d280ed01ea 0x15404a80e701f2 0x3cc00180e300a6 0x73c1b640538222) (w 0x2560e7871680ab 0x4b2073c1cf0891 0x73c44f40ed839e 0x3e60e787e281eb)) (q (w 0x1d1207dc1cf08e9 0x73c0084111839e 0x360e7800c8023 0x1192003c1cf000d) (w 0x73c23d412d839e 0x6260e7847682a3 0x22820d2c1cf0f25 0x73c4e541f9839e))) (q (q (w 0x9260e787e08423 0x2842157c1cf0cb5 0x73c21f430d839e 0xcc60e78406862f) (w 0x2a821a1c1cf09f1 0x73c55f434f839e 0xe260e78ad686db 0x2a6a1c7c1cf0949)) (q (w 0x73c4c843a1839e 0xede0e78408874b 0x75a058c1cf0161 0x73c41f41d7839e) (w 0xfd60e7840487bb 0x17a078c1cf01e1 0x73c11b405f839e 0xfde0e783f6846f))))) (q (q (q (q (w 0x12821fcc1cf1545 0x73c1cc43fd839e 0xffe0e784c68733 0x9c21b3c1cf06cd) (w 0x73c1ce4271839e 0x10160e786cc873b 0x1b82203c1cf09f9 0x73c3384409839e)) (q (w 0x10860e786a4883f 0x1bf2212c1cf0991 0x73c03b442f839e 0xd560e7835480ef) (w 0x10aa1b5c1cf06d5 0x73c2b6442b839e 0x10c605d870a839f 0x15ec36586b50641))) (q (q (w 0x1b1c35c824d0da6 0x7d221fc27304da 0x11060e882ef069e 0x110e48c80c910fd) (w 0x15f43a94449825a 0x13c445444658e82 0xdf43f2812c88eb 0x1314202412d8886)) (q (w 0x11de2928b0086fb 0x11dc28d8987153d 0x11ee51887ba88ef 0x110622081e506d9) (w 0x12861b2841d0221 0x166c27481a5059a 0xc2c284c50b3e 0x14643d444a5800a)))) (q (q (q (w 0x2cd4286833306c6 0x1d24101859f0b36 0x129426289cf0b0a 0x131e20c8844895b) (w 0xf84076835f0666 0xd7e10181bb076a 0x166c0d283650221 0x152c26b82b1140e)) (q (w 0x16143a48203098a 0x166c50381a48563 0xd9420a86ef07f2 0x16143a48203098a) (w 0x1532264c4ad0562 0x113428182cf12ee 0x132420e805509fe 0x1c7c4fd839d0562))) (q (q (w 0x12b43a48585098a 0x1ea2158c00b001e 0x1b7427f850d06c6 0x1e2411e82910fde) (w 0x131400782b1009a 0x12b42c287490406 0xa6c1af89528563 0x1434166835d06c6)) (q (w 0x1d2410184c509a6 0x161425681ed094a 0x7b62cd859f0562 0x2c20e859b0221) (w 0x1541ba8379076a 0xd4c26289fb0ff6 0xec41c242b183da 0x2a0428680230376)))))) (q (q (q (q (q (w 0xd4c262852d0396 0x106420a859f06bb 0x7b44fd87fb0e3e 0x166c26282b106ca) (w 0xb3c1a287d286bf 0x72c2258a810a1a 0x1c7c2cf852d06ba 0xd4c4fd839d0ff6)) (q (w 0xac436e836503da 0xd161af859b098a 0x2aac12b81cb14b5 0xd1414e859f0a5a) (w 0x1b741b289fb0e3e 0x72e2cd84c50562 0xd4c1ba83ab00a9 0xe0c20d81c884af))) (q (q (w 0x4443258a5f0f7a 0x95c07583630b36 0x1340f68353098a 0x78a12bc1cb0f12) (w 0x2974115836d039e 0x68c2cd829d052e 0x3ac2cf83810c4a 0x95c1b283690dba)) (q (w 0xd4c2628789009a 0x1ea2075c1cb03da 0x14441b481cf8b3e 0x18120f1c1cb01d6) (w 0x8ae26281cd0522 0x8ac11e81e70541 0x2992115c4c51082 0xe54286820d039a)))) (q (q (q (w 0x296a106c4c50456 0x8343de87fd039a 0x106c0de8b350452 0x44452f84450706) (w 0x131402a85230b36 0x3ac28881ed06a6 0x73a106c1e30396 0x72c075851106c6)) (q (w 0x73c1ff820c839f 0x72c075851103c6 0xe3a075c1ed06a6 0x161c48d41cb8dee) (w 0x78e0f28006839f 0x1c0c03e865313f9 0x1c23d82050416 0x7ea0f1c7c503c6))) (q (q (w 0x1b8c0b888bb015e 0xd5c21a867b0376 0x205c26b87f7166e 0x44c49684cb0db6) (w 0x3cc08f81230242 0xc9c19481e30782 0x1f2418881350272 0x1c643ab4135823e)) (q (w 0x9bc12941398d0a 0x87c1a781bc83c7 0xcc425f41e58452 0x7ee3338b4683db) (w 0x75a106c5a30e75 0x8945698a27132a 0x94e20d81bc847b 0x150212bc40310ad))))) (q (q (q (q (w 0x23dc1648ac5007a 0xa5e23287e70bde 0x1aea14ec5051081 0x1954340866102de) (w 0x1af455b868282df 0x6341fd88988563 0x12442478554831b 0x28e40c1434588ca)) (q (w 0x1e420c1c6b10956 0x5fc0be820d841a 0x102c31e434f8d62 0x5cc0b8820c86a7) (w 0xd3c1a983578da6 0x9dc3498822869f 0x11d42a6411b8236 0x7643be84c51082))) (q (q (w 0x1f1c16282c70516 0xe7449342778b6a 0x94a1aec83900aa 0x94e41c844b126a) (w 0x20742b085af095d 0xd7e2ee85df0f8e 0x974040826116b9 0x2b3c582835f049e)) (q (w 0x1e243468165078e 0x16842a982bd020e 0x6942a687b70a46 0xdb43d8829504a2) (w 0x2bac381863d043e 0xe2422880030bd2 0x7643a484f10f42 0x84c2c281e90036)))) (q (q (q (w 0x20e449a839d13f6 0x7a61c180eb098a 0x2c20d83610221 0x14841154111898a) (w 0x7345aa422b8542 0xf14113822b0f7a 0x10541ae836313f6 0x4441a584c50fa6)) (q (w 0x112a115c1e91072 0x20e41ce835d082a 0xf14561822a84a3 0x131441c85230696) (w 0x8ae0f4811104a2 0x1c0c11588070e99 0x89c3c483cb1202 0x4440de8049009a))) (q (q (w 0x9444fd81e91072 0x1fbc0064049898a 0x27fa026c4c511f6 0xa740fe820102c6) (w 0x4462628873001a 0xc4c506856b0f2d 0x13c40b186cf0d22 0x16742ac86050a9a)) (q (w 0xf2c0268111039a 0x1454381851d0a46 0x8841148249006a 0x21cc02283af044e) (w 0x131412889fb0016 0x106c36140458092 0x12402281bd04a6 0x9444fd81e91072))))))) (q (q (q (q (q (q (w 0x48459d4045898a 0x20a4421829b0e4e 0x6643fc4049819e 0xa2c2a9854c809b) (w 0x4461dd8054819f 0x7f647b81130479 0x886162882d02b1 0x1612113c3f71201)) (q (w 0x7a60f4801f0706 0x69c5b0820b0215 0x278a0d3c0a108da 0x8a43fd84c50096) (w 0x82e11488628097 0x112115c19b15cd 0x1ab425740d781ae 0x9263c682f30fe6))) (q (q (w 0x20a128c1dd0861 0x100402f808500ee 0xdc1cb898480bf 0x69e0638b61034e) (w 0xd12129c6a30895 0x1594257874f054e 0x170c1c587c70c3a 0x182c2e582670b8a)) (q (w 0x112a14ec0c111ee 0x11942d842a1818e 0xb16232835a857b 0x180a179c4650ba1) (w 0x119405f431388ca 0x62328000817f 0x5a045c4650115 0x11941de401788ca)))) (q (q (q (w 0xd76232859686b7 0x15c21afc1270841 0x4d441a436185e2 0x14e0058052826b) (w 0x28ca1c1c8111305 0x7441204389806a 0xe2e07988ae8483 0xd7a1cac5cd0479)) (q (w 0x5dc17a435f8006 0x2cc217ac65f14c6 0xa0c13f85e306ce 0x1cec013805900fa) (w 0x290c0bb81790cea 0xebe36981650f22 0x5d41d281ed0ce9 0x11b42d1873b0bca))) (q (q (w 0x5943aa83570d32 0x7b61b483630da6 0x208c0188409135d 0x1cec0b283af00fa) (w 0x1640b9869902f2 0x1b4c3c881770cea 0x59404183c91486 0x1e440bb867500b2)) (q (w 0x7b41d7ca430da6 0xed413c82f0876b 0x1cec0bb86750ed2 0x1b4c0f6879102f2) (w 0x42c078815484f3 0x178c19582fd014a 0x1cec0b2828304fe 0xda43aa83f7075e))))) (q (q (q (q (w 0x1a64521817900b2 0x1e440bb867502e6 0x7b613c86d303da 0x24402a837b1045) (w 0x208a13cc755014e 0x42402a801d082e 0x9e6225827904fa 0x2540b28a43089a)) (q (w 0xbc62d1875503da 0x5e43c882791309 0x594178873b0bca 0xd5c34c80950da6) (w 0x8320f6c75503da 0x7b433a817502ee 0x1c42b841ed8da6 0x166c3a3420d8e46))) (q (q (w 0x79419483270bc6 0x7d43e2884b1066 0x12213cc1350eaa 0x8e42618833104e) (w 0xbdc3de85e3043e 0x4d413c82fb05da 0x5e415586990f22 0xf040ab875502e2)) (q (w 0x1c0a024c0f30e76 0x1c8c5178225041a 0xbc643b836084f3 0x9e42f187db047e) (w 0x9e6391872703fe 0x3cc451895f03f5 0x49441181eb0e06 0x1c9c1e084a3018a)))) (q (q (q (w 0x122c1ec84e083f7 0x18743b486170f6a 0x153c25784130cce 0x178c17682b716e2) (w 0x47c3c2849703f6 0x13143ce82790da6 0x7643dd84c10782 0x314089872703fe)) (q (w 0x11ea0fdc4ab0e46 0x1c0c11283091102 0x1df439183c1041a 0x5840cf8b44841b) (w 0x208c0f585710e06 0x3140fd81250f22 0x1b4c25186f30e4e 0xf043dd877d041a))) (q (q (w 0x125c25841fb8e46 0x1f41f2819f0f22 0x1c0c3278b450102 0x36c3b488770e4e) (w 0x128c09288230cce 0x20609a88350782 0x207404082f10da5 0x8fc19d871f0bf2)) (q (w 0x87c3ed8311048e 0x20612280f30e76 0xf043e2822d05a5 0x97443b877c841b) (w 0x5642e185f3067a 0x8cc18888350226 0xf04169820d015e 0x8ce1b080f30e76)))))) (q (q (q (q (q (w 0xbe42f180810ef9 0x8cc16c81fb05de 0x15bc2264233860a 0x2cf414786230536) (w 0x31409381251046 0x20411986d30e4e 0x7ec17c82ef0bc6 0x2c1a040c2d9060a)) (q (w 0x8b44118329024e 0xf0407980d501b6 0xbbc17c85e30102 0x8cc369830503f6) (w 0x1eac51c892e8103 0x46c46087910b32 0x176c03383c30cea 0xc3c10982230e06))) (q (q (w 0x32c18881270d32 0xb4c10681d91046 0x2044f881f50f8a 0xf0411986d30ae2) (w 0x208a040c0f30e76 0x5944f887c50b92 0x46e04080490da6 0x1a640ca818b0f21)) (q (w 0x31443080cb160e 0x1b4c079873b0782 0x46e08d80810092 0x36c34c8a3d0f21) (w 0x1ac4411817d030a 0x46c08f8127024a 0x1cec04080490da6 0xbc088404981e6)))) (q (q (q (w 0x70c2ab8433058a 0x13c416c82db0aee 0x14dc19f833d046a 0x1e9c13583f103aa) (w 0x115422986370b32 0x1be43aa879908a2 0x2060db84350f22 0x2ec3b98b7714d9)) (q (w 0x208a088c7730d32 0x17fc0af87f9024e 0x136431e879d0222 0x10b40ad80808237) (w 0xcbc2fd884d047a 0x121c31386210c7a 0x1e141d38183092e 0x136403984ab07ae))) (q (q (w 0x1c0c0c783710582 0xfb40cc873b00ce 0x44408d837107b6 0x60a040c77307da) (w 0xf5c04086070c3a 0x44408d818f00e6 0x124389407396b6 0x822039c63d00e6)) (q (w 0x1fa431e408180e2 0x30c46c411183d6 0x1b4c0bc873a8237 0x20c423680e28307) (w 0x4c29441859072 0xb8c05a8220832b 0x117c05f835c836f 0x1be43cc881d00d6))))) (q (q (q (q (w 0x149c38141c38926 0x7ee22e82f283ab 0x826137826d0ffd 0x84e06880270569) (w 0x1a9a110c17314b1 0xd3c31e857d0326 0x886191822102fe 0x57a09fca41027d)) (q (w 0x8ce3a583051476 0x1722110c221159d 0x168c110423582ca 0x91626286048443) (w 0x10d434384730595 0x34402981c4848f 0x9b40a1810684db 0xa6401882ff0abe))) (q (q (w 0x59411082470506 0x16440783f28063 0x1f4042836b06ce 0x29c07f80f7129a) (w 0x71a07bc34d0256 0x4142254143886e 0x4bc56080b10136 0x31c050801100ae)) (q (w 0x1642d440b18016 0x108c1c4805507ee 0x4ac225844d04fa 0x4140a88a02825f) (w 0x416095812f012a 0x5141c483f7010d 0x40407f844b01ee 0xbf40588105014e)))) (q (q (q (w 0x14c36b4087869a 0xbf4058808701a2 0x5941108247069a 0x16743de40878062) (w 0x10244ad80b1953e 0x3cc043832b065a 0xabc3db40878062 0xe6c0a140f7953e)) (q (w 0xbf407b805706ee 0x21c347859d064a 0xc40b28221048e 0x3de06888e2810f) (w 0x1e44d780f10069 0x31c2af810b00ea 0x229c01a4075814a 0x42c0a5815502a2))) (q (q (w 0x1d40e4805300a2 0x1d617e80a501ee 0x91c03a82af0161 0x9fc01881650442) (w 0xcac38e4075810e 0x21c13f8075064a 0x1cdc22540318062 0x15f428f407592ce)) (q (w 0x29642d180311486 0x7342d082868063 0xbf4195834d03a2 0x8842d1803111fe) (w 0xecc35e407982ca 0x4e004800f0026 0x7341cf80c70391 0xe2400e844e810f)))))))) (q (q (q (q (q (q (q (w 0x1406881f9020e 0xe7c02980868163 0x21e05282fd039a 0x15ec56681770cd9) (w 0xd34182883b087e 0x25d4068800303da 0x2c402e815507a6 0x4c17e8079010e)) (q (w 0x5940e88221014a 0x168c01888ff0656 0x21c058814f1656 0x59417e80a50656) (w 0xc400988ff0442 0xb4003405d8b46 0x672016c0d106ce 0x23fc11080c700a6))) (q (q (w 0x1132029c5a30062 0x2540848079803a 0xb6068802d00b6 0xbfc08382070699) (w 0xd5453980e6810f 0x26c043801100b6 0x10c0168053033a 0x8840b2814f02aa)) (q (w 0x168c018801311fe 0xc447f80dd00ba 0x34451a40118b46 0x1a3c31e402d88e2) (w 0x2b9401b82ff040e 0x168c01888ff0442 0x169c01a40438022 0x42423883430b42)))) (q (q (q (w 0x8840b280530086 0x10e00885a30062 0xdfc226815110ad 0x4c008803501a2) (w 0x88402185a30062 0x1c006819c8023 0x88406880528087 0x81c57682f480a7)) (q (w 0x43c2268397006e 0x23fc110816500a6 0x43c03c85a30062 0xde029822102ca) (w 0x16e018837f13f9 0x3e44fe40798e06 0x1c0c01b80a700f2 0xcb40b2834d0412))) (q (q (w 0x17400880a10086 0x8842d1803111fe 0x21e1cd82f480f3 0x10c03c819d11fe) (w 0x23fc00880a100ba 0x1e62d180310442 0x2c62d1803105e9 0x6741d685a701f9)) (q (w 0xc9447f89fd004a 0x4405080b10d1e 0x25402985a111fe 0xc40098221006e) (w 0x2c2012c0790b46 0x9438182730d1e 0xc447f822100f2 0x16c22640258b46))))) (q (q (q (q (w 0x88400880250202 0x21c0ce403780a6 0x10c12c8703006e 0x88400880a105fe) (w 0xc42d1805d11fe 0x15201bc025068e 0x225c10c83790496 0x8c0ce81f303ee)) (q (w 0x5941a3844d006e 0x14c053801301e6 0xbfc02181010682 0x88400880a1004a) (w 0x168c018805d11fe 0x4e20d80988023 0x59411088190021 0x2141e6807c8023))) (q (q (w 0x2459480f4804b 0xae40d5403182de 0xdec1d1403780b2 0x16402b8055000e) (w 0xb441d240438012 0x5943a187ff097e 0x14e2f080090022 0x5bc25f802b0749)) (q (w 0x440b28053011e 0xd2015c5e10012 0x59404784bf10ae 0xb201ac5e10022) (w 0x2425f83a5028a 0x4240538042805b 0x1ffc0138213021e 0xac01a80d1005a)))) (q (q (q (w 0xae2f0801102ca 0x504068802700e9 0x440b2802b02ce 0x2ca2015c5e1000a) (w 0x2545a987ff004e 0x24008816508da 0xaa016c02b0bc2 0x59c0b2808f0062)) (q (w 0xc62f08011005a 0x1fa41dc84fb07a9 0xa1400380371656 0xa440680830482) (w 0x1642cf88570062 0x118c23480f50742 0xb4047816702de 0xc00881650056))) (q (q (w 0x1ffa014c5e10012 0x1784008816f130a 0xcc2015c019003a 0xac013808f113a) (w 0x24008801d0032 0x23aa00cc0290bc2 0x5bc1988463082a 0xa42f080090022)) (q (w 0x96c1028236803b 0x8c504802b84b2 0x3b415a810f130a 0x34408480a70662) (w 0xa400c816508da 0x1d42f0801d0012 0x59400e80d108da 0x7b200ec019000a)))))) (q (q (q (q (q (w 0x8dc240878b0af6 0x940158205110e 0x113402a82550046 0x42405383b705a2) (w 0xc0b28213021e 0x2d4c00c80290012 0x7404780d10ffe 0x169200cc0110bc2)) (q (w 0x1ffc23383b708e6 0x178400e808f0032 0x6601480090022 0xf7a00ec1830f21) (w 0x81c01c402587ee 0x4c2014c07f0106 0xae36d8015030e 0x1b4a016c9990e05))) (q (q (w 0x5d436d40318bca 0x111a00ac4cb002a 0x3a44474035882a 0x12fc34383a5006f) (w 0x5bc3ff814108da 0xe60088165086a 0x532014c0590051 0x1f0c21540438156)) (q (w 0x2c642be801c80a7 0x15202bc011003b 0x20c403b405b86e6 0x6140e4405d88da) (w 0x16402e8355081a 0x15c236801902ca 0xddc41881c880b3 0x640b2832700b2)))) (q (q (q (w 0x16602b846d0c7a 0x94a02ec16b0d79 0x1740e480c70526 0x64008816500b2) (w 0x16602b846d0c7a 0x42404f80330749 0x26c04e8091097e 0x31c20b844b0662)) (q (w 0x1a1c31e801102ca 0x5a2019c46d086a 0xcc0e388230346 0x11b400c84350d0e) (w 0x71202cc05900ae 0x10d402c86870066 0xce02b846d0032 0xcc0a081a70029))) (q (q (w 0x64008816508da 0x106c225401580ae 0x12fc0a489ac8067 0xc2c0198097088e) (w 0x59431e812115e6 0x540b3816f00ae 0x154418140598022 0xcc04b80590802)) (q (w 0x54008816f15e6 0x5c436d403380ae 0x12e401440598996 0x164019846901ea) (w 0xac40b3816f0646 0x640088165002a 0xe84021401580ae 0xa6028800f08c6))))) (q (q (q (q (w 0x12fc0a684270661 0xe9401b83888067 0x12d44d640338066 0x1440148033088e) (w 0x18f40b2800b0246 0x59c00a800f02de 0xde02b801101de 0x1004181808103e1)) (q (w 0xcc5278037097e 0x5bc09180510052 0x18f40b280ef02ce 0x54005800f00ae) (w 0xcc2005c0110d76 0x3c23584bf014e 0x12d459683a48053 0x59409180510052))) (q (q (w 0x11b400a800f0c7a 0xc8c155802980ae 0x1992019c0110016 0x4401986bb15c6) (w 0x15ec0698732806f 0x12d40538047029a 0x1cec01b803901da 0xcc0a0859f0246)) (q (w 0x440b2800b0646 0x5400780570c7a 0x562be84988017 0x5d419180290ce9) (w 0x4401886d306ae 0x5600880150016 0xa4191817114b1 0x44155800b002a)))) (q (q (q (w 0x5631e82350017 0x18f400589d70055 0xa600c801102ca 0x1b6c0e988df0015) (w 0x64008816513ae 0x54014800b0c7a 0x8cc1c1815c802b 0x440b284bb019a)) (q (w 0x5431e800b0032 0x4fc0c584948033 0x6442c83370fb2 0x4431e800b002a) (w 0x1a4c36b400b82ca 0x23740c8874b1482 0x113418b844e8023 0x1e1439e8774802b))) (q (q (w 0x1c0a00cc6a70e56 0x289c3814029842e 0xc60fe87028057 0x1c0a019c9c70e05) (w 0x10943814037951a 0x1bfc3dc81fc8073 0x8f438140438e06 0x72c194838e808f)) (q (w 0x1c4c08b872280a3 0x15e38981fd0f0a 0x1d9a02cc2e10539 0x18a202eca53027a) (w 0xb0a03ac351057a 0x1cea03bc2d90516 0x1e65ae857d02ea 0x18dc3c880590e25))))))) (q (q (q (q (q (q (w 0x15202cc7ab0f32 0x126c258407f8f86 0x9dc2fa408187ce 0x4f402e87a48107) (w 0x1334267853080bb 0xc4c22e835a810f 0x1bc2040c08108be 0x632048c1b30252)) (q (w 0x1cc33a409784d6 0x26625b85f480e7 0x5600a85d500b5 0x15202cc05915ed) (w 0xaba02dc095111a 0xb4c16a829103be 0xb74134833e813b 0x28623e839c813f))) (q (q (w 0x29e1f187d5133d 0x277203ac1b900e9 0x175402940ab83ba 0xb1c151808a80a7) (w 0xf40ee806d0592 0x2540bd805a807b 0x56202dc05506e6 0x22e3f385ef007a)) (q (w 0x1dec3c18ab50efd 0x1fd405188aa812b 0xdc404380408163 0x115422983eb14a6) (w 0x21e35081608083 0x1c0a069c1c11279 0x89438140e783be 0x3b60f5870281d3)))) (q (q (q (w 0x1c0a077c1e10e05 0x88c38140f184b6 0x3de13a870281eb 0x181207cc8810e05) (w 0x9344e740fd849a 0x406186870281ff 0x1c0a082ca510e05 0x287438141099352)) (q (w 0x45e3f487028217 0x1c0a095c9eb0e05 0x28c4381412f950a 0x4fe12688088263) (w 0x1c0a0a0c7ad0e05 0x934331414383ae 0x52612683fc828b 0x1c0a0a5c2710e05))) (q (q (w 0x1604381414d872a 0x5461268404829f 0x1c0a0aacafb0e05 0xd7c381415d8cde) (w 0x5a6175870282cf 0x1c0a0b5c7010e05 0x28c381417796de 0x5ee45587028147)) (q (w 0x1c0a0c1c24d06f9 0x144381418588ee 0x61e0f1870280a3 0x1c0a0c6c42d0e05) (w 0x934122405780ae 0x44608887028323 0x1c0a04ec09d0e05 0x29c38140b18162))))) (q (q (q (q (w 0x240078194814f 0x3e0058af68013 0x59456487f9158d 0x1c6c22d885e832b) (w 0x5434c419d86e2 0x69e0cb89e68347 0x16920d5c9a70ff5 0x33c2b241b381d6)) (q (w 0x187c2f787c70586 0x13c442040cf8c4e 0x80407e41b983b2 0x3f6262820f1082) (w 0xad442d81ff07f1 0xe440a441cb821e 0x526224844306d2 0x4320e6c37500a9))) (q (q (w 0x6fc2a6410d8312 0x1ba20c4c2e50382 0x1cc3ce411d823a 0x6360c6863c80e7) (w 0x18f2023c0470c79 0xc9c31e41bf852a 0x74e10f863c83a3 0x18f20ebc2290c79)) (q (w 0x1c9431e40e981d2 0x49e093863c83bf 0x18f20f0c3070c79 0x47c31e41238246) (w 0x496092863c823f 0x18f2090c1210c79 0xc3c31e41e38612 0x7b61e0863c83d7)))) (q (q (q (w 0x18f2014c0290c79 0xca431e40f581ea 0x7ce393863c83e3 0x18f20fbc93b0c79) (w 0x1ec431e41fd9366 0x8065908a3a83ff 0x18f2102ca250c79 0x42431e4207917e)) (q (w 0x45e08b863c8213 0x18f2015c02b0c79 0x1f2431e42098c46 0x7d60fa863c841f) (w 0x18f2109cb210b65 0x1fb431e42178f96 0x4c6098863c8433 0x18f2000cb210001))) (q (q (w 0x4fc31e41a98352 0x87e41b863c827f 0x18f2110c2a90c79 0x236c31e4223925a) (w 0x64e0c9863c844b 0x18f2114cac30c79 0xfd431e4233906a 0x8de251863c846b)) (q (w 0x18f211ec7dd0c79 0x51431e4037806e 0x906390863c828b 0x18f2122c4a70c79) (w 0xe4c31e42478e7e 0x316062863c8497 0x18f2116c22d0c79 0xa3c31e424d855a)))))) (q (q (q (q (q (w 0x956295863c84a7 0x18f20a6c14d0c79 0x18fc31e414f829e 0x96e190863c84b3) (w 0x18f20aec15d0c79 0x5a431e416782ce 0xe601c863c82d3 0x18f20b5c16b0c79)) (q (w 0x160c31e42698536 0x9b614f863c84d7 0x18f2137c9950c79 0x5dc31e42718706) (w 0x856590821482ef 0x18f2027c04f0c79 0x233431e42738b92 0x9de220863c84eb))) (q (q (w 0x18f2028c0510c79 0x79431e4135826a 0x9e6590829683cb 0x18f2018c0310c79) (w 0x82c31e404b8096 0x126024863c8417 0x18f2106c20d0c79 0x10c31e427d8736)) (q (w 0xf6590803c8087 0x22a142cb210549 0xf3c0a1408b9642 0x7d2015c26f0056) (w 0x1aea073c2f901ce 0x1f9c19e870511ee 0xb43ff426f8bf6 0x1da201bc037005b)))) (q (q (q (w 0x186a039c79100e6 0x7e40c6411d823a 0x169401c877c850f 0xa464398108851f) (w 0x1374149c1d9022d 0x2a3c1358222852b 0xa6e0118116852f 0xd2c04d89030025)) (q (w 0x4e074802b03f2 0xefc19e831d0fbd 0x12cc33f845508a6 0x170c16e82db0be6) (w 0x2c8c39588f70086 0x44c074870d0f0a 0x1144099429d95ee 0x45c25984890036))) (q (q (w 0x30402182d9031a 0x1c4c02b873b0646 0x2bdc14e857d016e 0xa5c5a08a590026) (w 0x57407481690056 0x4e3be828f0b3a 0x113202bc113008d 0x183c2e541338536)) (q (w 0xd2a14dc45108e6 0x5a414b83870266 0x15c023829b0146 0x2d043b483eb0537) (w 0x15f45a7829a853b 0xa3c0098981053a 0x1d6402085ac8537 0x294c241865c8083))))) (q (q (q (q (w 0x1bd4020857d0ed2 0x2134304861d1682 0x2bdc01885c70b86 0x143c00989810536) (w 0x10602b81588027 0x4e52c80130ef9 0x4c147859d0039 0x542844013959e)) (q (w 0x2bdc2e18041015e 0xb8412380430be6 0x2ab438680390e56 0x2d40d1401d81d2) (w 0x17cc2e18041015e 0x16439d82e1048e 0x15f438980390e76 0x1514015801d0226))) (q (q (w 0x3a45b98013155a 0xdc009859914b2 0x12ba00ec0e90026 0x12340e180bf03f6) (w 0x2074020806b08be 0x91c2f985f90b86 0x1da43d5873b05c2 0x1c4c37c87850f32)) (q (w 0x11442c684ae8057 0xe1c01d86e70266 0x20405780bd057a 0x170c40e804100de) (w 0x10c2f985f915ee 0x1ddc39582e1048e 0x1c343ac87830dca 0xe452c802b0afa)))) (q (q (q (w 0x4c2cc8acf003a 0x4c0748039005a 0x3c42f38afe8027 0xcc0f185f30516) (w 0x4c3be401d85c2 0x202c53381848027 0x26c16982170566 0x16940a08815151e)) (q (w 0x83c09a83d70912 0x3a404981ed0466 0xae3be801301e6 0xa6014827702ed) (w 0x17ec2be80e50e55 0xc4424b8a530c4e 0x3a410781350092 0x16645a0809301e6))) (q (q (w 0xb6009802b0efa 0xb43ba857d0091 0x88c028402d8026 0x23c5a982690216) (w 0x39c0f6802d0016 0x4e00980f30056 0x5744d186ed14d5 0x17ec019402b809e)) (q (w 0x4f4582862705c2 0xe456780e916e6 0x2604023811f092e 0x1df4009804f15ee) (w 0xce1388200805b 0x2c201bc15f0ff2 0x632015c02b04d6 0x5843be803b84d6))))))))) (q (q (q (q (q (q (q (q (w 0xb6009802d02ca 0x142a015c02b02c1 0x5ac08e404395ba 0x10e0218127024a) (w 0x1df4023816b0401 0xb601680130086 0x11c4d1802114d5 0x86027815d02c6)) (q (w 0x78a021c0470ef9 0x3e401785ef00ee 0x6c434b80ad0c4e 0x4ec42984b10512) (w 0x7641f2807b0822 0x91412083e10fca 0x125c074814d022e 0x26042cc859d0efa))) (q (q (w 0xf5c015817b02b6 0x494093811f005a 0x15d2017c0130086 0x1465ae8073063e) (w 0x1444af8adb0645 0x19dc12e811703b2 0x16741a58147160a 0x1df45a0898101d2)) (q (w 0x49c092802f0b32 0x2bdc0168043023e 0xbe5678013009e 0x1aaa028c01311d2) (w 0x4143fc801f030e 0x7fc3fb81e103be 0x6540b0803b0986 0xb40178165009e)))) (q (q (q (w 0x1440928127023e 0x4ba00fcacf0026 0x4c00f816302ce 0xee07a888a805f) (w 0x51a028c9f10255 0xbbc10783dd047e 0x49c09280510052 0x7c073804f005e)) (q (w 0x167c009c013005a 0x9e40378710803f 0xa606085ef158a 0x51a016c0e90ef9) (w 0x3ec054402f8a76 0xe640a183390756 0xe407c82e70036 0x6341e780a7022e))) (q (q (w 0x3a40098041050e 0x5740218169052e 0x2d0427982948083 0x1042e2862d0dea) (w 0x1060b484c116e6 0x1a0425c84bd021d 0x40418083e1003a 0x3bc00d8981036e)) (q (w 0xa2c0df80f10046 0x9040fe81e30696 0x2dcc08980130082 0x10c0b4829701d2) (w 0x4c2cf8a5902ba 0x3dc157401d8efa 0x1ca432c404183aa 0x9bc319833d0e72))))) (q (q (q (q (w 0x13cc2b1405195ee 0x139423c86bb0da6 0x209202bc6c90da2 0x2964321860f0526) (w 0x9ac099898108da 0x44c00985a3031a 0x1945ae40598086 0xa2c0df804104ce)) (q (w 0x17cc028831103c6 0x2bdc07480310b86 0x9044c08a5904ba 0xa4426080590072) (w 0x7600e80430226 0x7200dc01b022d 0x763be80130b3e 0x200c25c81cb02dd))) (q (q (w 0x3c400d802307c2 0xa5c2d182ab0446 0x4c0ae801f02d2 0x11c074801d02ca) (w 0x41c07b816e803f 0x4dc0f88131153e 0x15a011c16503a2 0x1304007864500f2)) (q (w 0x1040a584990522 0x97401181e3037e 0x88c135801b028e 0x7c14885a30556) (w 0x7400980e9008e 0x1fdc0f081548037 0x166c00d877c803b 0x7e0af801b8026)))) (q (q (q (w 0x8e1eb814d1111 0x49401184c30039 0x4c0ae802b0042 0x1e6a00ec01b009e) (w 0x18bc2f98095048e 0xa2c16185eb0bce 0x3a414480f903c6 0x167c08b81d9048a)) (q (w 0x20140d08a3d0c86 0x13040e0814704d6 0x26040238109024a 0x6c00980e90146) (w 0xf7200ec77d003a 0x860e381c9038a 0x7e00e8165003d 0x4240e0826b02c1))) (q (q (w 0x49c092802b0efa 0x6c00e8165003e 0x199c00dc0130b36 0x200411f8234803b) (w 0x83c08882230482 0x74148814f01d2 0x39200fc01b008e 0x1e0c26d86330bf6)) (q (w 0x1bd42be83710e56 0xc4404980f315ee 0xa02011c049041e 0x15f4395878305d2) (w 0xc8c098809d015e 0x8c120801f047e 0x166c15583110092 0xa442608223041e)))))) (q (q (q (q (q (w 0x4c08880f31682 0x44c00e80e90036 0x1df4009859f008e 0x7607681ba8027) (w 0x7e009803b0035 0xb3c078402383d6 0x7c0118275043e 0x7e009801b15ba)) (q (w 0x49400e81e105ad 0x6c009801f024e 0x49c092801d01e2 0x4e009801b003e) (w 0xba00dc49f0bf9 0xb43be8013098a 0x7620088568027 0x7e38988850f39))) (q (q (w 0x84a011ca0d0025 0x852015c22f0b56 0xf42016c2310b56 0xf841f2840f0806) (w 0xac56c402f8026 0xae131809f0252 0x4a4015802d0b6d 0x24436c402d84c6)) (q (w 0x1c40094031836a 0xbe40f381f48073 0x106105834a8077 0x133426785330f29) (w 0x11e1d882288087 0x13e0b181a702bd 0x19ea028c1bd03d5 0x49c110820502fa)))) (q (q (q (w 0x219c4024057824a 0x95407140598802 0x2c3a032c4c5008a 0xdbc21d86150052) (w 0x296442480ff03b2 0x2bdc2a28013098a 0x1960f480648053 0x1ae038875f0fd5)) (q (w 0x2037c0390125 0x2dc09c80890f3e 0x1b7c34285f70ed2 0x1c450085c30b7a) (w 0x17cc2fa806900da 0x63cb8af70fe2 0xe434282df0e11 0x4c5a5800100ef))) (q (q (w 0x1664047806514b2 0x23c0008b4a80f3 0x1c28083848003 0x934300842f06ca) (w 0x5c342407b898a 0x1f9c2df875d0dbe 0x185403480710bf6 0x8c03d84130872)) (q (w 0x190c3b680290002 0x2964009808f00f2 0x603282e715ee 0x200bc0830fe1) (w 0x1ac384400181d6 0x283452c80710d0a 0xa65a080130002 0x1dc33c82df0d6d))))) (q (q (q (q (w 0x18d4432838c80d7 0xcec18c858f0c52 0x97c319864d0be6 0xb1c34d808b0bce) (w 0x1d7c3b08769016a 0x1b7c3ad86850e12 0x143c2a280390eba 0x1ac52c852f0026)) (q (w 0x4506808f0052 0x167c23f40298026 0x1a14384875f0d36 0xa401180130072) (w 0x101a000ca590002 0xaec4998517140e 0x7d410681e503ce 0x82410c86dd11f2))) (q (q (w 0x8e0f684c50ca2 0x4014c06f14b1 0xe601c87628003 0x45ac406b8002) (w 0x7a4020400180d6 0x1062cc84c501ae 0x191c16381b90acd 0x248430a882b0bde)) (q (w 0x116426289b906de 0xc8c3e7898080d7 0x2c05780718b26 0x23cc4c0407784c6) (w 0x47c24b8323159e 0x1e40b1800080f3 0x2d04582801300ee 0x1062bc80010082)))) (q (q (q (w 0xe1203bc18b066d 0x13b41b683630a0a 0x6ac26281ff03a6 0x1c203dc4c50096) (w 0x2c1403b801304c6 0x2d04000886d159e 0x1d6c2fb81ce80e3 0x1c403c8b4080ef)) (q (w 0x4020807b00ee 0x1df42d28013160a 0x21f2038c5990083 0x8dc125828b0622) (w 0x1140f480af102a 0x125a03bc00b01ae 0x2d7425780118022 0x1f3c2f68261103a))) (q (q (w 0xd1203cc00b058e 0x24bc48b82a709ee 0xa1200dc6eb0036 0x17bc3da801f03b6) (w 0x12bc18d86270c3a 0x58c08f8a390cee 0x2c2a280130982 0x7e37c87991302)) (q (w 0x33c25780110ce5 0x2bc059801b003e 0x1e643c2827b00f2 0x26042a2800b0f56) (w 0xc8c00985930dea 0x24bc2c78a228023 0x15f43c18a3f0b1a 0x1dc00583230022))))))) (q (q (q (q (q (q (w 0x190c3be8acf1302 0x460008b0500e2 0xabc28084a10709 0x93413687f7037e) (w 0xdc4588401b898a 0x17b4309843b14f6 0x1bd419180bb058e 0x2bdc32180130b26)) (q (w 0x1c4008801b0eda 0x463be89810082 0x164c191826315b5 0x166c008401f9682) (w 0x13742be8a828083 0x2e401f8075012a 0x1bd43e7824f0166 0x17cc3e887b50b26))) (q (q (w 0x143c5a082630fe2 0x167c2a2801301d6 0x190c0088b050646 0x13cc0ce403f8082) (w 0x1bd42be87590f06 0xc8c007834f1682 0x167c00840718c86 0x4401f80eb00e2)) (q (w 0x463be89810082 0xb6424b8b1d15a1 0x2d0406282d3023e 0x24c0f6801301be) (w 0x294c568403f8092 0x16542fc881d0492 0xb4c08f82d9092e 0x24c0f68013018a)))) (q (q (q (w 0x2c14008803f0092 0x26742bb40418002 0x3427185590e5e 0x9a455c803b03ea) (w 0x8cc26182390b4a 0x8b43798127046e 0x9a402080db01aa 0x7b45828001007e)) (q (w 0x3600081ef0022 0x114401dc79f15a1 0x47c1298677059a 0xfa40f980c5027e) (w 0x7b40ab801301be 0xec33b403f8092 0x314169811f05b2 0xfc3b682690de6))) (q (q (w 0x7b411b80230b32 0x2c14000877d0092 0x2912006c011001a 0x4c41e80238afa) (w 0x5840cf80228077 0x8dc01d82690de6 0x1df4024801303da 0x600680110002)) (q (w 0x1a0439680b70e55 0x14fa006caf70d76 0x1cd4398873903ba 0x2008c6810e0a) (w 0x1b7403f403b825a 0x2d045ae887b0516 0xfe191801300c6 0x19f438680b70e1d))))) (q (q (q (q (w 0x3ac237800d007e 0xb9c57b8a59098a 0x41eb80930076 0x1a6a006c5990efa) (w 0x4c19182630b26 0xf5c049803b9302 0x345828b410002 0xea4364400d94b2)) (q (w 0x98c01d86790d6e 0xfe00982e71682 0x1df2006c5990019 0xf5c04980130306) (w 0x3fc36e81cc8083 0xf5c049801303be 0x6fc10182ae80e3 0xe043fb87490b0a))) (q (q (w 0x2514038c071000a 0x131402381b3049a 0x34020877d0002 0x2ac01740418002) (w 0x18cc40a82550982 0x22c4f482570c4e 0x151400986f516ba 0x2604017c01300c6)) (q (w 0x104582803b1682 0x41eb8093001a 0x1424307897e8077 0x41eb80930076) (w 0x23403a403b8efa 0xf841b7843d10e2 0x1b403486150c66 0x2d7404588250806)))) (q (q (q (w 0xf5c04986f50b26 0x1a600980630a8a 0x19f438680b7132d 0x104287803f00d2) (w 0x190c01d82e715ee 0x41eb8093001a 0x3652c877d160a 0x23c39d80eb0439)) (q (w 0x167c008403b801a 0x24c00780130076 0x23c2cd800107ae 0x5c41914011801a) (w 0x3652c8011001a 0x7642a685691081 0x98c43d87cf0516 0xc8c05d84c50026))) (q (q (w 0x1df457b85991682 0x26040098149160a 0x4600083d70126 0x161429e82030665) (w 0x205442a83810e92 0xee262804704da 0x4600080110efa 0x21b411b81250695)) (q (w 0x3843e782110516 0x164c13182df15ee 0x4c5a08323003e 0xf5c04989810022) (w 0x7e5828001001a 0x205201fc77d0b32 0x2bc0b18127024a 0x2b3c5b9846100f2)))))) (q (q (q (q (q (w 0x84419185930b3e 0xfc321800d0026 0x2c141eb80930022 0x1c6a020c01f0002) (w 0x9843098b5d051a 0x2ec12887cf0bda 0x1bd4191859316e6 0xfc009804115ee)) (q (w 0x41eb80930022 0x24c4c0801f160a 0x463be800107ae 0x89402b80590d81) (w 0x7bc582816502be 0x6000800d0022 0x4c171806b1401 0xb9c5858b13131e))) (q (q (w 0x296403285a315ee 0x407980130b3a 0x462ce8000801b 0x1b1200fc1190025) (w 0x1afc36486d10b22 0x2d04006801f0cf2 0x260400880010b42 0x42d1800101e6)) (q (w 0xfe2d18000801b 0x345ac800d0071 0x1d243e681a4801b 0x9b43fb81df0702) (w 0x4c0c184c50096 0xe62ce85a101e6 0x3400080418efa 0x159c045864c801b)))) (q (q (q (w 0x13cc1718461016a 0x2b3c37a8b730646 0x2d0400680110026 0x168c2a280010b42) (w 0x3cc4c08a590002 0x2ec035400d8002 0x2dcc1918acf05c6 0x9b406981e915ee)) (q (w 0x42d084c50096 0xb8c230864880af 0xc8c24b8acf09e6 0x16845a086f516e6) (w 0x4402b80010326 0x3601f877d001a 0x2602008c9010695 0x3600080f3001a))) (q (q (w 0x86a02bc74d0025 0x1665ac8acd02e6 0xd6452c81730645 0x3cc00780130072) (w 0x34000859d0b42 0x168c006805900ae 0x9b41a540398002 0x1314025859d010e)) (q (w 0x400681650b42 0x5fc19140598072 0x16742d0867706b2 0xe40c9800f0026) (w 0x16400080f3001a 0x10a2000c77d007e 0x362c684af09d6 0x179c007c03d11ed))))) (q (q (q (q (w 0x3042a280130b86 0x127441081528073 0x3622b800c807b 0x13140f482550695) (w 0x1d242b9810c807f 0x3242138381004e 0x155c26388450312 0x18c5ae87c300aa)) (q (w 0x1ec23780010026 0x2964262804b007e 0xdbc045866a80ab 0x1d9401a80af0982) (w 0x2d743e1805b002a 0x4c2c986f500c6 0x260400084730a8a 0x3a01ac05500ae))) (q (q (w 0x17742ef85b50b72 0x3e06085450026 0x17cc00780310055 0x2c9402182db0072) (w 0x2d0404582630c82 0x151456785930dea 0x2bdc4c080c10026 0x1542878b05006a)) (q (w 0x60c08c400f94b2 0xb8400b40318026 0x2bdc060801316e6 0x3c52c8b050062) (w 0x4f200bcb411302 0x13cc04c4031890a 0xb843f885930dea 0x2604582801316e6)))) (q (q (q (w 0xa400780171682 0x1c200bc599001f 0x7c0a88945008e 0x3c00984c5049a) (w 0x2bc0298b5c8053 0x4009802f00c6 0x5c014800f1302 0xc43c2400f803e)) (q (w 0x22c412800d0c4e 0x151400980c105c2 0x164c5b986f51302 0x2bdc5828013159e) (w 0x296400b8029001e 0xa82007ca5900de 0x4200bc0010836 0x11b400b8401003a))) (q (q (w 0x167c0098b630002 0x12a2008c00f003e 0x3ec29a824300be 0x2a2c20f890503be) (w 0x3ac00081af0802 0x3c00f801316c6 0x2b3a007ca590022 0x29640078b0502f2)) (q (w 0x402f8b5c8023 0x445828175003e 0x296400782ab02ca 0x9b43fb400f8efa) (w 0x2b9c043834a8023 0x5e02584c50002 0x16ec42081d90055 0x1e6437c84f10bf6)))))))) (q (q (q (q (q (q (w 0xf437d862705b6 0x19dc24b8899012e 0xfc400982630a1e 0x5c0cb8b5d031e) (w 0x26045678b051682 0x1df400780010b32 0x6c0668044803b 0x3c000803b0b4a)) (q (w 0x7e40f88748037 0x6e00e801b0ef9 0xda00ec18f0449 0x4007801b02ca) (w 0xa611281808037 0x82015c6950001 0x740004021824e 0x7ac06181bc803b))) (q (q (w 0xbe0ef800102c6 0xb616d85bb0059 0x257c08d82730695 0xc60078001032e) (w 0x1be404b80610059 0x2d7431384cd09ea 0x1bec01e86f50b26 0xfc424b86770962)) (q (w 0x143c00e8acf16ba 0x4c00d803104ca 0x2d040078981160a 0x63c3fc802e803b) (w 0x1df2016c001023e 0xcc015401d803a 0x3c000801d12be 0x3c00e81650052)))) (q (q (q (w 0xa646f8000803b 0x8402781df00a1 0x46c4af80290043 0x15e2015c00f0002) (w 0xbe0098b5d00ce 0x4940e040318056 0x540b18945024e 0x5600080cd0422)) (q (w 0x15f409e801f0e25 0x115c0168019092e 0x2d745b98acf04c2 0x2c142cc802b0026) (w 0x7400a8a8b15ee 0x1df400780310036 0x541a98180802b 0xcd200ac00f0056))) (q (q (w 0x7240f581e3023e 0x9cc0ef81bd038e 0x540cd822b0ff2 0x1daa00ac001001e) (w 0x15f43ba8783001a 0x40c4948049160a 0x257c51e89150302 0x49416c838b04a6)) (q (w 0xb4c4e08127023e 0x540f680cb018a 0x212006c001001e 0xbfc1a381910666) (w 0x3f400081ad021e 0x3407980130b42 0x562ce800c801f 0x66103823b00f9))))) (q (q (q (q (w 0x1c14181a9148d 0x6b4001802706ce 0x3a001c001001a 0xfc40a80a10d42) (w 0x1314025859d04da 0x1e3be800d0b42 0x174279862b09bd 0x2b3c2bc86f516e6)) (q (w 0x2bdc00a8981000e 0x4c0798b410052 0x3402b8193092e 0x15c3b78000800f) (w 0x8c039400f801a 0x1c007877d002e 0x3400080570332 0x257c01040078026))) (q (q (w 0x340cc8ae701e6 0x1c017800b0002 0x1e00685a100ae 0x1f5a007c00d0082) (w 0x13042278aaf0aa6 0x106c12a80c70a9e 0x5e00081df102a 0xc5410380af01b1)) (q (w 0x24040eb85d507ca 0x1bd45b98017044e 0x1c006800114b2 0x125c5a0800f002a) (w 0x6e06881f8802f 0x1c00d8017159d 0x8f200bc77d0002 0x6c0ef88150242)))) (q (q (q (w 0x374003800103ee 0xabc11e401d801a 0x34091827d04b2 0x7c00d8814803f) (w 0xa6400e84c304aa 0x34000801701ba 0x5e0078015000e 0x2d04279863109b9)) (q (w 0x4c37a859316e6 0x54007800d01e6 0x1df200dc01715ee 0x4400381df008e) (w 0x9fc00c401d802a 0x7401384890006 0x6c2608011037e 0x2b3c00081ad092e))) (q (q (w 0x460068015002e 0x8f40f181210379 0x5600680dd03be 0x144c08383ef07c5) (w 0x29453b87f7028a 0xc1b381bf04b6 0x54002802716fa 0x4406e8299003e)) (q (w 0x1c009800f002e 0xe000800d035a 0x19dc567816d14b1 0x156c012400f8006) (w 0x1fdc0a28513057e 0xd9c0df825b014a 0x140138b7d07ba 0x37414c801f002a)))))) (q (q (w 0x6b4001800b001e 0x1c00680010026 0xc08a80128007 0x208a001c00d0b42) (w 0x71c0e281c90692 0x6640268ae704e6 0x168c00680010006 0x9001a)) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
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
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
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
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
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
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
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
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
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
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2293 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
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
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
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
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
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
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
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
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h7 h59 h61 h95 h109 h126 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u125 := (R u61 Z3124 61)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u55 := (R u63 (R u61 Z3238 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2575931 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u82 Z999 82),Z2046,Z3639⟩,⟨(R Z402 u71 71),Z1224,(R u61 Z2282 61),Z3925⟩,⟨Z607,Z1442,Z2680,Z4030⟩,⟨Z791,Z1791,(R u63 (R u61 Z3135 61) 63),(R Z4130 u109 109)⟩⟩,⟨⟨(R u65 Z129 65),Z1059,(R u98 Z2145 98),Z3761⟩,⟨Z486,Z1282,Z2370,Z3946⟩,⟨Z650,Z1527,Z2768,Z4062⟩,⟨Z813,(R u98 Z1841 98),(R u128 (R u127 Z3299 127) 128),Z4160⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R u82 Z1114 82),Z2200,Z3832⟩,⟨Z531,Z1341,Z2488,Z3970⟩,⟨Z713,(R u128 Z1645 128),(R u128 Z2905 128),(R Z4083 u109 109)⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1932 98),Z3445,(R u82 (R u65 Z866 65) 82)⟩⟩,⟨⟨(R u7 Z303 7),Z1190,Z2242,Z3903⟩,⟨Z558,Z1401,(R (R Z2620 u55 55) u59 59),Z3994⟩,⟨(R (R (R Z775 u71 71) u95 95) u111 111),(R u98 Z1732 98),(R (R Z3092 u59 59) u64 64),Z4108⟩,⟨Z949,(R (R (R Z2009 u71 71) u111 111) u119 119),Z3543,Z949⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u82 Z1009 82),Z2053,Z3684⟩,⟨(R u1 Z411 1),Z1234,(R u61 Z2295 61),(R Z3930 u109 109)⟩,⟨Z613,(R (R Z1495 u95 95) u125 125),Z2696,Z4038⟩,⟨Z795,Z1796,(R u63 (R u61 Z3139 61) 63),Z4135⟩⟩,⟨⟨Z173,Z1069,(R u98 Z2154 98),Z3774⟩,⟨Z501,(R u18 Z1305 18),(R (R Z2380 u109 109) u126 126),Z3952⟩,⟨(R Z666 u109 109),Z1534,(R Z2800 u126 126),Z4068⟩,⟨Z817,Z1877,Z3318,(R Z4166 u126 126)⟩⟩,⟨⟨(R u65 Z237 65),(R u82 Z1121 82),(R Z2218 u111 111),Z3860⟩,⟨Z543,(R (R Z1367 u31 31) u59 59),Z2538,Z3975⟩,⟨Z717,(R u128 Z1651 128),Z2958,Z4092⟩,⟨(R u82 Z903 82),(R u98 Z1942 98),Z3465,(R u82 Z903 82)⟩⟩,⟨⟨(R u7 Z314 7),Z1200,Z2254,Z3909⟩,⟨Z562,Z1413,(R (R Z2641 u119 119) u123 123),Z4000⟩,⟨Z779,(R u98 Z1739 98),(R u128 Z3108 128),(R Z4113 u126 126)⟩,⟨Z953,Z2016,Z3575,Z953⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1021,Z2063,Z3721⟩,⟨(R u65 Z441 65),Z1265,Z2331,Z3935⟩,⟨Z617,Z1500,Z2736,Z4048⟩,⟨Z805,(R u98 Z1826 98),(R u61 Z3185 61),(R Z4140 u126 126)⟩⟩,⟨⟨Z184,(R u18 Z1083 18),(R u98 Z2161 98),Z3791⟩,⟨Z513,(R u82 Z1323 82),(R (R Z2459 u47 47) u64 64),(R Z3960 u126 126)⟩,⟨Z671,(R Z1549 u126 126),(R (R Z2880 u55 55) u64 64),Z4073⟩,⟨Z829,Z1894,Z3327,Z829⟩⟩,⟨⟨Z275,Z1156,Z2223,Z3875⟩,⟨Z547,(R (R Z1389 u95 95) u123 123),(R u98 (R u82 Z2577 82) 98),Z3979⟩,⟨Z721,(R u34 (R u1 Z1669 1) 34),(R (R Z2964 u123 123) u125 125),Z4100⟩,⟨(R u82 Z910 82),(R u98 Z1949 98),Z3493,(R u82 Z910 82)⟩⟩,⟨⟨(R u7 Z320 7),Z1212,Z2258,Z3915⟩,⟨Z588,Z1425,Z2647,Z4009⟩,⟨Z783,Z1763,(R u128 Z3114 128),Z4122⟩,⟨Z963,Z2031,Z3613,Z963⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1052,Z2100,Z3735⟩,⟨(R u65 Z449 65),Z1273,Z2341,(R Z3939 u126 126)⟩,⟨Z643,Z1513,(R (R Z2750 u119 119) u125 125),(R Z4055 u109 109)⟩,⟨Z809,(R u98 Z1836 98),(R u128 (R u127 Z3295 127) 128),(R Z4151 u126 126)⟩⟩,⟨⟨(R Z191 u66 66),(R u82 Z1107 82),(R (R Z2193 u47 47) u59 59),Z3828⟩,⟨Z520,(R u82 Z1331 82),(R u128 Z2478 128),Z3965⟩,⟨Z705,(R (R Z1628 u31 31) u64 64),Z2897,Z4077⟩,⟨(R u18 (R u1 Z840 1) 18),(R Z1904 u109 109),Z3337,(R u18 (R u1 Z840 1) 18)⟩⟩,⟨⟨Z288,(R (R (R Z1180 u71 71) u95 95) u119 119),Z2230,Z3897⟩,⟨Z554,Z1394,Z2594,Z3987⟩,⟨(R (R Z747 u31 31) u47 47),(R u98 (R u65 Z1695 65) 98),Z2995,(R Z4104 u109 109)⟩,⟨Z917,(R u7 Z1971 7),Z3521,Z917⟩⟩,⟨⟨Z398,Z1216,Z2267,Z3919⟩,⟨Z595,Z1429,Z2656,(R Z4015 u126 126)⟩,⟨Z787,Z1780,(R u63 (R u61 Z3125 61) 63),(R Z4126 u109 109)⟩,⟨Z969,Z2042,Z3618,Z969⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u82 Z1000 82),Z2047,Z3641⟩,⟨(R Z403 u71 71),Z1225,(R u61 Z2284 61),Z3927⟩,⟨Z610,Z1446,Z2681,(R Z4033 u126 126)⟩,⟨Z792,Z1792,(R u63 (R u61 Z3136 61) 63),(R Z4131 u109 109)⟩⟩,⟨⟨(R u65 Z130 65),Z1063,(R u98 Z2148 98),Z3762⟩,⟨Z488,(R u18 Z1290 18),(R (R Z2376 u109 109) u126 126),Z3948⟩,⟨Z652,Z1528,Z2782,(R Z4064 u126 126)⟩,⟨Z814,Z1850,(R u128 (R u127 Z3300 127) 128),(R Z4161 u126 126)⟩⟩,⟨⟨(R u65 Z225 65),(R u82 Z1115 82),Z2205,Z3848⟩,⟨Z539,(R (R Z1363 u31 31) u59 59),Z2513,(R Z3971 u109 109)⟩,⟨Z714,(R u128 Z1647 128),(R Z2908 u119 119),(R Z4084 u109 109)⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1936 98),Z3460,(R u18 (R Z900 u2 2) 18)⟩⟩,⟨⟨(R u7 Z308 7),Z1191,Z2250,Z3905⟩,⟨Z559,Z1404,Z2624,Z3996⟩,⟨(R (R (R Z776 u71 71) u95 95) u111 111),(R u98 Z1735 98),(R (R Z3093 u59 59) u64 64),Z4109⟩,⟨Z950,(R (R (R Z2010 u71 71) u111 111) u119 119),Z3559,Z950⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u82 Z1010 82),Z2055,Z3716⟩,⟨(R u1 Z423 1),Z1235,(R Z2298 u47 47),Z3931⟩,⟨Z614,(R (R Z1496 u95 95) u125 125),Z2697,Z4039⟩,⟨Z796,(R u34 Z1800 34),(R u63 (R u61 Z3140 61) 63),Z4136⟩⟩,⟨⟨Z174,Z1070,(R u98 Z2157 98),Z3784⟩,⟨(R Z509 u66 66),(R u82 Z1316 82),Z2435,Z3954⟩,⟨(R Z667 u109 109),Z1538,(R Z2801 u126 126),(R Z4069 u109 109)⟩,⟨Z818,Z1881,Z3321,(R Z4167 u126 126)⟩⟩,⟨⟨(R u65 Z238 65),Z1126,(R (R Z2219 u111 111) u123 123),Z3861⟩,⟨Z544,Z1369,(R u34 (R u18 Z2551 18) 34),Z3976⟩,⟨Z718,(R u128 Z1652 128),(R (R Z2959 u123 123) u125 125),Z4094⟩,⟨(R u82 Z906 82),(R u98 Z1943 98),Z3467,(R u82 Z906 82)⟩⟩,⟨⟨(R u7 Z315 7),Z1202,Z2255,Z3912⟩,⟨Z563,Z1421,(R (R Z2642 u119 119) u123 123),Z4004⟩,⟨Z780,(R u98 Z1740 98),(R u128 Z3109 128),(R Z4114 u109 109)⟩,⟨Z960,Z2019,Z3577,Z960⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1023,Z2064,Z3722⟩,⟨(R u65 Z443 65),Z1267,Z2332,Z3936⟩,⟨Z618,Z1503,Z2745,(R Z4049 u126 126)⟩,⟨Z806,(R u98 Z1827 98),(R u61 Z3186 61),Z4144⟩⟩,⟨⟨Z185,(R u18 Z1087 18),(R u98 Z2163 98),Z3792⟩,⟨Z515,(R u82 Z1325 82),(R (R Z2460 u47 47) u64 64),Z3962⟩,⟨Z698,(R Z1550 u126 126),(R (R Z2881 u55 55) u64 64),Z4074⟩,⟨(R u18 (R u1 Z833 1) 18),(R Z1899 u109 109),Z3328,(R u18 (R u1 Z833 1) 18)⟩⟩,⟨⟨Z281,(R (R Z1176 u71 71) u95 95),Z2224,Z3881⟩,⟨Z548,(R (R Z1390 u95 95) u123 123),(R u98 (R u82 Z2583 82) 98),(R Z3980 u126 126)⟩,⟨Z722,(R u98 (R u65 Z1689 65) 98),Z2965,(R Z4101 u126 126)⟩,⟨(R u82 Z912 82),(R u98 Z1950 98),Z3495,(R u82 Z912 82)⟩⟩,⟨⟨Z353,Z1213,Z2259,Z3916⟩,⟨Z590,Z1426,Z2652,Z4010⟩,⟨Z784,Z1777,(R u128 Z3115 128),(R Z4123 u126 126)⟩,⟨Z964,Z2039,Z3614,Z964⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1053,Z2106,Z3756⟩,⟨(R u65 Z450 65),Z1274,Z2343,Z3940⟩,⟨Z645,Z1514,(R (R Z2752 u119 119) u125 125),Z4056⟩,⟨Z810,(R u98 Z1837 98),(R u128 (R u127 Z3296 127) 128),(R Z4152 u126 126)⟩⟩,⟨⟨Z194,(R u82 Z1108 82),(R (R Z2195 u47 47) u59 59),Z3829⟩,⟨Z522,(R u82 Z1332 82),(R u128 Z2480 128),Z3966⟩,⟨Z706,(R (R Z1629 u31 31) u64 64),(R u128 Z2900 128),(R Z4078 u126 126)⟩,⟨(R u82 (R u65 Z859 65) 82),Z1905,Z3339,(R u82 (R u65 Z859 65) 82)⟩⟩,⟨⟨Z293,(R (R (R Z1181 u71 71) u95 95) u119 119),Z2233,Z3899⟩,⟨Z555,Z1395,(R (R Z2615 u55 55) u59 59),Z3988⟩,⟨Z751,(R u34 (R Z1729 u2 2) 34),Z3001,Z4105⟩,⟨Z926,(R (R Z1979 u47 47) u55 55),Z3536,Z926⟩⟩,⟨⟨Z399,Z1217,Z2269,Z3921⟩,⟨Z599,Z1430,Z2673,(R Z4016 u126 126)⟩,⟨Z788,Z1781,(R u63 (R u61 Z3126 61) 63),(R Z4127 u109 109)⟩,⟨(R u18 Z982 18),Z2043,Z3619,(R u18 Z982 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u82 Z1007 82),Z2051,Z3661⟩,⟨(R Z404 u71 71),Z1230,(R u61 Z2286 61),Z3928⟩,⟨Z611,Z1447,Z2682,Z4035⟩,⟨Z793,Z1794,(R u63 (R u61 Z3137 61) 63),(R (R Z4132 u109 109) u126 126)⟩⟩,⟨⟨(R Z139 u71 71),Z1064,(R u98 Z2151 98),Z3763⟩,⟨Z497,(R u18 Z1293 18),(R (R Z2378 u109 109) u126 126),Z3949⟩,⟨Z656,Z1529,Z2783,Z4066⟩,⟨Z815,Z1852,(R u128 (R Z3316 u126 126) 128),Z4163⟩⟩,⟨⟨(R u65 Z226 65),(R u82 Z1119 82),Z2211,Z3854⟩,⟨Z541,(R (R Z1364 u31 31) u59 59),Z2525,Z3972⟩,⟨Z715,(R u128 Z1648 128),Z2912,Z4086⟩,⟨(R u82 Z901 82),(R u98 Z1937 98),Z3463,(R u82 Z901 82)⟩⟩,⟨⟨(R u7 Z309 7),Z1192,Z2252,Z3906⟩,⟨Z560,Z1406,Z2630,(R Z3997 u109 109)⟩,⟨Z777,(R u98 Z1736 98),(R (R Z3094 u59 59) u64 64),Z4110⟩,⟨Z951,Z2011,Z3560,Z951⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u82 Z1011 82),Z2056,Z3718⟩,⟨(R u1 Z424 1),Z1260,Z2329,Z3933⟩,⟨Z615,(R (R Z1497 u95 95) u125 125),Z2699,(R Z4040 u109 109)⟩,⟨Z797,(R u34 Z1802 34),(R u61 Z3183 61),Z4137⟩⟩,⟨⟨Z175,Z1072,(R u98 Z2158 98),Z3787⟩,⟨(R Z510 u66 66),(R u82 Z1319 82),(R (R Z2456 u47 47) u64 64),Z3957⟩,⟨(R Z668 u109 109),Z1540,(R Z2805 u126 126),Z4070⟩,⟨Z820,Z1882,Z3324,Z820⟩⟩,⟨⟨(R u65 Z239 65),Z1129,(R (R Z2221 u111 111) u123 123),Z3864⟩,⟨Z545,Z1375,(R u34 (R u18 Z2557 18) 34),Z3977⟩,⟨Z719,(R Z1653 u95 95),(R (R Z2960 u123 123) u125 125),Z4096⟩,⟨(R u82 Z907 82),(R u98 Z1944 98),Z3488,(R u82 Z907 82)⟩⟩,⟨⟨(R u7 Z317 7),Z1210,Z2256,Z3913⟩,⟨Z564,Z1423,(R (R Z2645 u119 119) u123 123),Z4006⟩,⟨Z781,(R u98 (R Z1745 u66 66) 98),(R u128 Z3110 128),Z4115⟩,⟨Z961,Z2020,Z3578,Z961⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1048,Z2093,Z3724⟩,⟨(R u65 Z446 65),Z1268,Z2333,Z3937⟩,⟨Z622,Z1504,(R (R Z2747 u119 119) u125 125),Z4050⟩,⟨Z807,(R u98 Z1828 98),(R u61 Z3187 61),Z4145⟩⟩,⟨⟨Z187,(R u18 Z1094 18),Z2170,Z3800⟩,⟨Z518,(R u82 Z1328 82),(R u128 Z2475 128),Z3963⟩,⟨Z700,(R Z1552 u126 126),(R (R Z2883 u55 55) u64 64),Z4075⟩,⟨(R u18 (R u1 Z836 1) 18),(R Z1900 u109 109),Z3333,(R u18 (R u1 Z836 1) 18)⟩⟩,⟨⟨Z282,(R (R Z1177 u95 95) u119 119),Z2228,Z3895⟩,⟨Z550,(R (R Z1392 u95 95) u123 123),(R u98 (R u82 Z2586 82) 98),Z3984⟩,⟨Z723,(R u98 (R u65 Z1692 65) 98),Z2990,(R Z4102 u126 126)⟩,⟨(R u82 Z914 82),Z1955,Z3496,(R u82 Z914 82)⟩⟩,⟨⟨Z391,Z1214,Z2262,(R Z3917 u126 126)⟩,⟨Z593,Z1427,Z2654,Z4012⟩,⟨Z785,Z1778,(R u128 Z3116 128),(R Z4124 u109 109)⟩,⟨Z966,Z2040,Z3616,Z966⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1057,(R Z2112 u109 109),Z3758⟩,⟨(R u65 Z452 65),Z1277,Z2345,Z3942⟩,⟨Z646,Z1515,Z2753,Z4058⟩,⟨Z811,(R u98 Z1839 98),(R u128 (R u127 Z3297 127) 128),(R Z4157 u126 126)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R u82 Z1109 82),(R (R Z2196 u47 47) u59 59),Z3830⟩,⟨Z524,(R u82 Z1334 82),(R u128 Z2481 128),Z3968⟩,⟨Z707,(R (R Z1630 u31 31) u64 64),(R u128 Z2902 128),Z4080⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1910 34),Z3434,(R u82 (R u65 Z862 65) 82)⟩⟩,⟨⟨(R Z296 u66 66),Z1182,Z2235,Z3900⟩,⟨Z556,Z1399,(R (R Z2616 u55 55) u59 59),Z3992⟩,⟨(R (R Z773 u95 95) u111 111),(R u98 Z1730 98),(R Z3017 u126 126),Z4106⟩,⟨Z935,Z1985,Z3539,Z935⟩⟩,⟨⟨(R Z400 u71 71),Z1218,Z2270,Z3923⟩,⟨Z604,Z1432,Z2678,Z4019⟩,⟨Z789,Z1789,(R u63 (R u61 Z3127 61) 63),(R Z4128 u109 109)⟩,⟨(R u82 Z997 82),Z2044,Z3620,(R u82 Z997 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u82 Z1008 82),Z2052,Z3680⟩,⟨Z405,Z1231,(R u61 Z2293 61),Z3929⟩,⟨Z612,Z1490,Z2694,Z4037⟩,⟨Z794,Z1795,(R u63 (R u61 Z3138 61) 63),Z4134⟩⟩,⟨⟨Z172,Z1065,(R u98 Z2152 98),Z3764⟩,⟨Z498,(R u18 Z1297 18),(R (R Z2379 u109 109) u126 126),(R Z3951 u109 109)⟩,⟨Z658,Z1532,Z2789,Z4067⟩,⟨Z816,Z1866,Z3317,(R Z4164 u126 126)⟩⟩,⟨⟨(R u65 Z227 65),(R u82 Z1120 82),(R (R Z2217 u111 111) u123 123),Z3858⟩,⟨Z542,(R (R Z1366 u31 31) u59 59),Z2537,Z3974⟩,⟨Z716,(R u128 Z1650 128),Z2946,Z4090⟩,⟨(R u82 Z902 82),(R u98 Z1938 98),Z3464,(R u82 Z902 82)⟩⟩,⟨⟨(R u7 Z310 7),Z1199,Z2253,(R Z3908 u109 109)⟩,⟨Z561,Z1411,Z2636,(R Z3998 u109 109)⟩,⟨Z778,(R u98 Z1737 98),(R (R Z3096 u59 59) u64 64),Z4112⟩,⟨Z952,Z2013,Z3572,Z952⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u82 Z1012 82),Z2057,Z3719⟩,⟨(R u65 Z437 65),Z1262,Z2330,Z3934⟩,⟨Z616,(R (R Z1499 u95 95) u125 125),Z2700,Z4041⟩,⟨Z804,(R u34 Z1813 34),(R u61 Z3184 61),Z4139⟩⟩,⟨⟨Z176,(R u18 Z1081 18),(R u98 Z2160 98),Z3789⟩,⟨Z512,(R u82 Z1322 82),(R (R Z2458 u47 47) u64 64),Z3959⟩,⟨(R Z670 u109 109),(R Z1548 u126 126),Z2859,Z4072⟩,⟨Z821,Z1888,Z3325,Z821⟩⟩,⟨⟨(R Z244 u71 71),(R (R Z1151 u31 31) u55 55),(R (R Z2222 u111 111) u123 123),Z3866⟩,⟨Z546,Z1381,(R u34 (R u18 Z2560 18) 34),Z3978⟩,⟨Z720,(R u34 (R u1 Z1666 1) 34),(R (R Z2961 u123 123) u125 125),Z4098⟩,⟨(R u82 Z909 82),(R u98 Z1948 98),Z3491,(R u82 Z909 82)⟩⟩,⟨⟨(R u7 Z318 7),Z1211,Z2257,Z3914⟩,⟨Z565,Z1424,(R (R Z2646 u119 119) u123 123),Z4008⟩,⟨Z782,Z1746,Z3113,Z4120⟩,⟨Z962,Z2025,Z3579,Z962⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z1051,Z2094,Z3733⟩,⟨(R u65 Z447 65),Z1271,Z2339,Z3938⟩,⟨Z634,Z1510,(R (R Z2748 u119 119) u125 125),Z4052⟩,⟨Z808,(R u98 Z1829 98),Z3195,Z4148⟩⟩,⟨⟨(R Z190 u66 66),(R u82 Z1103 82),(R (R Z2191 u47 47) u59 59),Z3826⟩,⟨Z519,(R u82 Z1329 82),(R u128 Z2477 128),Z3964⟩,⟨Z703,Z1606,(R (R Z2884 u55 55) u64 64),Z4076⟩,⟨(R u18 (R u1 Z838 1) 18),(R Z1903 u109 109),Z3335,(R u18 (R u1 Z838 1) 18)⟩⟩,⟨⟨Z287,(R (R (R Z1179 u71 71) u95 95) u119 119),Z2229,Z3896⟩,⟨Z551,(R (R Z1393 u95 95) u123 123),(R u98 (R u82 Z2587 82) 98),Z3986⟩,⟨Z724,(R u98 (R u65 Z1694 65) 98),Z2994,Z4103⟩,⟨(R u82 (R Z916 u66 66) 82),Z1958,Z3517,(R u82 (R Z916 u66 66) 82)⟩⟩,⟨⟨Z392,Z1215,Z2265,Z3918⟩,⟨Z594,Z1428,Z2655,Z4014⟩,⟨Z786,Z1779,(R Z3121 u123 123),(R Z4125 u109 109)⟩,⟨Z967,Z2041,Z3617,Z967⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1058,Z2117,Z3760⟩,⟨Z455,Z1280,Z2368,Z3945⟩,⟨Z647,Z1516,Z2767,Z4060⟩,⟨Z812,(R u98 Z1840 98),(R u128 (R u127 Z3298 127) 128),Z4159⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R u82 Z1113 82),Z2198,Z3831⟩,⟨Z529,Z1337,(R Z2483 u111 111),Z3969⟩,⟨Z711,(R (R Z1631 u31 31) u64 64),Z2904,Z4082⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1922 34),Z3439,(R u82 (R u65 Z864 65) 82)⟩⟩,⟨⟨(R Z298 u66 66),Z1187,Z2240,Z3902⟩,⟨Z557,Z1400,(R (R Z2619 u55 55) u59 59),Z3993⟩,⟨(R (R (R Z774 u71 71) u95 95) u111 111),(R u98 Z1731 98),Z3071,Z4107⟩,⟨Z948,(R (R (R Z2008 u71 71) u111 111) u119 119),Z3542,Z948⟩⟩,⟨⟨(R Z401 u71 71),Z1222,Z2275,Z3924⟩,⟨Z605,Z1437,Z2679,(R Z4024 u109 109)⟩,⟨Z790,Z1790,(R u63 (R u61 Z3128 61) 63),(R Z4129 u109 109)⟩,⟨(R u82 Z998 82),Z2045,Z3632,(R u82 Z998 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
