import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1_H3_R1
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
private def s2539082 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 1015904) (lf 90119) (lf 90119)) (lf 35737416622125) (lf 118761685926038) (lf 3424585)) (node (lf 1728667) (lf 35737953443865) (lf 860261) (lf 3342711)) (node (lf 1288047087694561294) (lf 127008023109831) (lf 1657386792259289136) (lf 10469998620)) (node (lf 3288670217) (lf 113813078204559) (lf 3326229) (lf 117660227125306))) (node (node (node (lf 1812062219) (lf 133056611369066) (lf 1812062219) (lf 1812062219)) (lf 63225878454323) (lf 50033349713947) (lf 3473751)) (node (lf 12282224791) (lf 102816283967642) (lf 128108608643271) (lf 102264245534736)) (node (lf 35736342749201) (lf 15638012103) (lf 133605831098546) (lf 133051511095326)) (node (lf 58827831877675) (lf 101553310987325458780586000) (lf 3227941) (lf 15435874368))) (node (node (lf 43432789794827) (lf 7852171315) (lf 53332555816989) (lf 3162467)) (node (lf 50029859659787) (lf 35738222010417) (lf 59930565173291) (lf 11677319192)) (node (lf 319523) (lf 129207314784459) (lf 2007257) (lf 100067235512366)) (node (lf 3288703019) (lf 14698602707) (lf 3506479) (lf 119860592590926))) (node (node (lf 82209907429036952849055752) (lf 3825655831) (lf 1585320401323098192) (lf 3342701)) (node (lf 85837127663781805736280084) (lf 11953940565911115726914) (lf 68727060930667) (lf 10469269532)) (node (lf 30239724216359) (lf 15906480331) (lf 3195139) (lf 12214337590)) (node (lf 15906218125) (lf 16443449557) (lf 3408193) (lf 133055269191766)))) (node (node (node (node (lf 1006706695) (lf 15705350250) (lf 1006706695) (lf 1006706695)) (lf 62125695688721) (lf 1777753) (lf 3293515)) (node (lf 1243039680132513813) (lf 33539064422427) (lf 1908965) (lf 3375485)) (node (lf 87971601793174) (lf 1646665) (lf 7852679219) (lf 102265185058846)) (node (lf 11879653543) (lf 113813011087502) (lf 3277083) (lf 15369453626))) (node (node (node (lf 5033385995) (lf 16241361010) (lf 5033385995) (lf 5033385995)) (lf 12282405043) (lf 1558295504352788506) (lf 3391835)) (node (lf 48932092846103) (lf 35738222026781) (lf 127558852821158) (lf 117657408552976)) (node (lf 53328528777241) (lf 15638012041) (lf 13724904574675183108148) (lf 12482723875)) (node (lf 58827831861259) (lf 114912791199888) (lf 3162407) (lf 1015872))) (node (node (lf 96217938927759) (lf 4094074901) (lf 53332555767837) (lf 3359079)) (node (lf 10671595675) (lf 1441187618913452064) (lf 1630362445917470762) (lf 548888)) (node (lf 434211) (lf 128657491853515) (lf 1908953) (lf 113261375242286)) (node (lf 3288702989) (lf 6241820755) (lf 3309875) (lf 126457662455886))) (node (node (lf 7674638247921714299016) (lf 11437233557518980268054) (lf 12986944727638820388896) (lf 3441009)) (node (lf 103914654638221) (lf 1876173) (lf 68726792478765) (lf 10469507100)) (node (lf 100617059377319) (lf 14027432077) (lf 3326211) (lf 119858981978166)) (node (lf 26941189316623) (lf 5973401683) (lf 3522881) (lf 15369715802)))) (node (node (node (node (lf 2617434119) (lf 16242221170) (lf 2617434119) (lf 2617434119)) (lf 91882494582086001678942224) (lf 53332287332377) (lf 3457359)) (node (lf 30238650343447) (lf 1414162721943142426) (lf 7047274595) (lf 3506557)) (node (lf 1318945) (lf 5973352521) (lf 7718199347) (lf 117658348077086)) (node (lf 12416589993) (lf 53331750412361) (lf 3490077) (lf 133053390143546))) (node (node (lf 95118293082253) (lf 16308936883) (lf 990912328639266970) (lf 3318163)) (node (lf 84628054252200188107210760) (lf 68723570860061) (lf 62129454243913) (lf 126453501706256)) (node (lf 35736342700049) (lf 58829979639883) (lf 942183) (lf 14362001443)) (node (lf 102816082665643) (lf 63228026200147) (lf 3162411) (lf 786499))) (node (node (lf 95668115996815) (lf 16443154611) (lf 121510733455517) (lf 3342697)) (node (lf 14698127515) (lf 614467) (lf 130307900334251) (lf 786456)) (node (lf 1417385) (lf 6241755211) (lf 134155989614776) (lf 11677769774)) (node (lf 11879686315) (lf 7852466261) (lf 3391803) (lf 13825441870))) (node (node (lf 1237141) (lf 101167352135830) (lf 106994141352965631956762658) (lf 3539313)) (node (lf 8117414157133615939724) (lf 43435608825863) (lf 110016824868412175078228012) (lf 119857237147676)) (node (lf 100067236446375) (lf 8707854109071898132620) (lf 3547567) (lf 126456051843126)) (node (lf 1360112928808026126) (lf 5839151127) (lf 3227973) (lf 133055537627226)))) (node (node (node (node (lf 9740205152083120300038) (lf 15435956326) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 97318457376912) (lf 14564384969) (lf 3162451)) (node (lf 30238650327047) (lf 846779546229620890) (lf 6913024071) (lf 85771570872336)) (node (lf 53328528793629) (lf 7047028745) (lf 133605898215603) (lf 15369224222)) (node (lf 8560118009301034123400) (lf 62127843434513) (lf 3490079) (lf 14362001472))) (node (node (lf 25840603766799) (lf 16308986035) (lf 1810525) (lf 3473761)) (node (lf 50029859676187) (lf 95509714816837451367415836) (lf 15638257865) (lf 9664692240)) (node (lf 88521357631633) (lf 99740291179273090748661770) (lf 843831) (lf 15704342563)) (node (lf 102266259734699) (lf 133605092925651) (lf 3326251) (lf 917571))) (node (node (lf 1187857) (lf 16443220149) (lf 121510666272924) (lf 3506539)) (node (lf 120409073901723) (lf 630851) (lf 1062978719843958954) (lf 917528)) (node (lf 1876141) (lf 5436448781) (lf 1711436585662906428) (lf 11677859886)) (node (lf 12685025453) (lf 14564368595) (lf 3277117) (lf 15369683030))) (node (node (lf 1269911) (lf 35737953558581) (lf 133056343867619) (lf 3162487)) (node (lf 18144022454287) (lf 98531217821732469624815622) (lf 62129454063665) (lf 126454307012636)) (node (lf 3288670247) (lf 1504246261309063238) (lf 3195149) (lf 12214829110)) (node (lf 96768768688270) (lf 119311441748119) (lf 3162439) (lf 15435874400))))) (node (node (node (node (node (lf 286727) (lf 15435874405) (lf 286727) (lf 286727)) (lf 35737416622121) (lf 972895731106496662) (lf 3162443)) (node (lf 1728691) (lf 12416639157) (lf 893029) (lf 3449251)) (node (lf 88521357615255) (lf 117661570236615) (lf 1990771) (lf 10603487262)) (node (lf 7046832169) (lf 114363102478534) (lf 3211543) (lf 119859250413626))) (node (node (node (lf 2885804043) (lf 15704490090) (lf 2885804043) (lf 2885804043)) (lf 11289920813158069854242) (lf 1558296054712647754) (lf 3539287)) (node (lf 14429708439) (lf 1548349) (lf 128108608643239) (lf 9664200720)) (node (lf 53328528793617) (lf 13490512009) (lf 2007157) (lf 10604216350)) (node (lf 32438747488267) (lf 114912858316945) (lf 3260709) (lf 15704342592))) (node (node (lf 25840603750407) (lf 4094107701) (lf 68725718605909) (lf 3195235)) (node (lf 50031738740763) (lf 35738221944865) (lf 59930564976683) (lf 12214255640)) (node (lf 352291) (lf 129207314800843) (lf 2007225) (lf 102266258800686)) (node (lf 4094009387) (lf 16309215443) (lf 3522863) (lf 13825212494))) (node (node (lf 88520417992841) (lf 3691405351) (lf 1585320401323098144) (lf 3285391)) (node (lf 85837127663781805736280076) (lf 1679561) (lf 62129722712141) (lf 95667980976156)) (node (lf 56628003282983) (lf 13758980237) (lf 3227907) (lf 12214362166)) (node (lf 8707709976289488486540) (lf 14564368533) (lf 3440961) (lf 14362312790)))) (node (node (node (node (lf 1543626759) (lf 917605) (lf 1543626759) (lf 1543626759)) (lf 62126769446957) (lf 53332287348821) (lf 3342667)) (node (lf 116560313417877) (lf 1414163272303001642) (lf 1941733) (lf 3391869)) (node (lf 87971601793166) (lf 5973286983) (lf 64329148424243) (lf 10603724830)) (node (lf 12416524455) (lf 1712209) (lf 3293467) (lf 126456320278586))) (node (node (lf 5033517067) (lf 133602945179827) (lf 121510733439179) (lf 3473755)) (node (lf 84626873552489231146975240) (lf 68723839311931) (lf 127558852591782) (lf 119856431841296)) (node (lf 35736342732817) (lf 1663051) (lf 16443662549) (lf 524323)) (node (lf 90067113590792198824411146) (lf 114912791167120) (lf 3211559) (lf 13825065027))) (node (node (lf 113810124972175) (lf 7852236853) (lf 68725987057741) (lf 3178857)) (node (lf 102815008792731) (lf 1441187618913386528) (lf 1630362445917274154) (lf 13825064984)) (node (lf 368681) (lf 128657491869899) (lf 1908921) (lf 117659421818926)) (node (lf 7315267629) (lf 7852433491) (lf 3359031) (lf 128656685744206))) (node (node (lf 7674638256168252850316) (lf 101717107957911) (lf 1859683) (lf 3457393)) (node (lf 121508719763613) (lf 125358554317000) (lf 68727060930637) (lf 10469531676)) (node (lf 127005338443943) (lf 15906611405) (lf 3350935) (lf 12214599734)) (node (lf 1360113478899417126) (lf 5973401671) (lf 3547567) (lf 126458467762266)))) (node (node (node (node (lf 4764917767) (lf 1015909) (lf 4764917767) (lf 4764917767)) (lf 97318524526737) (lf 53332287234073) (lf 3490127)) (node (lf 47830836387863) (lf 103916399648923) (lf 57731273482279) (lf 3539325)) (node (lf 18144022470681) (lf 7047094345) (lf 134706483716307) (lf 119857371365406)) (node (lf 11879653513) (lf 62127843434569) (lf 3359007) (lf 12483264570))) (node (node (lf 112710479126669) (lf 12550856883) (lf 120960977617050) (lf 3375457)) (node (lf 84628054252200188107194376) (lf 68723839311925) (lf 62129454243881) (lf 128652524994576)) (node (lf 53328528744465) (lf 50033081278475) (lf 942167) (lf 14630469667)) (node (lf 129204361732267) (lf 63228026216531) (lf 3195179) (lf 1876035))) (node (node (lf 113260302041231) (lf 12685090997) (lf 121510733389981) (lf 3359083)) (node (lf 120409073885339) (lf 680003) (lf 129207851638955) (lf 827416)) (node (lf 1482921) (lf 7315497035) (lf 68726792364093) (lf 15369355310)) (node (lf 12684992683) (lf 5973385237) (lf 3473723) (lf 119861129461846))) (node (node (lf 1269909) (lf 101167352037526) (lf 106994141370980030466244642) (lf 3277173)) (node (lf 8117414155484147122316) (lf 56630687948871) (lf 130307900154029) (lf 10469769244)) (node (lf 126455515512999) (lf 1695823) (lf 3383707) (lf 128655075131446)) (node (lf 97318524477583) (lf 5839052823) (lf 3260741) (lf 14630748250)))) (node (node (node (node (lf 13423149193) (lf 133056342933606) (lf 13423149193) (lf 13423149193)) (lf 97318323159184) (lf 119311374647496) (lf 3277139)) (node (lf 47830836371463) (lf 103366643826858) (lf 6913024039) (lf 86871082516496)) (node (lf 18144022437905) (lf 99135754527527676485877768) (lf 134156727894226) (lf 126454441230366)) (node (lf 1400875) (lf 62128917192781) (lf 3522847) (lf 14630469696))) (node (node (lf 43432789811215) (lf 1482805) (lf 53332555817045) (lf 3490145)) (node (lf 32437539397643) (lf 103916399665309) (lf 15638257833) (lf 10469212184)) (node (lf 10805821596) (lf 99740291233316286277107722) (lf 712759) (lf 917539)) (node (lf 128654538801323) (lf 133605361361107) (lf 3359023) (lf 16241279043))) (node (node (lf 26940249612303) (lf 1499191) (lf 121510263619740) (lf 3539307)) (node (lf 14698373275) (lf 696387) (lf 129758144315562) (lf 16241279000)) (node (lf 1876149) (lf 7315628109) (lf 1711436585126035516) (lf 133052584837166)) (node (lf 11879686285) (lf 14832804051) (lf 3326269) (lf 126458199326806))) (node (node (lf 1466519) (lf 35737953558569) (lf 133056612303075) (lf 3211639)) (node (lf 17044242358287) (lf 118211393167559) (lf 1657386792527921232) (lf 128653330300956)) (node (lf 3825541159) (lf 1504246261309063182) (lf 3457297) (lf 12482773050)) (node (lf 96768768655502) (lf 119311441649815) (lf 3211591) (lf 15704342624))))) (node (node (node (node (node (lf 548871) (lf 15436914790) (lf 548871) (lf 548871)) (lf 35737416622097) (lf 118761685827734) (lf 3195211)) (node (lf 945853788618670228) (lf 12416639145) (lf 958565) (lf 3187075)) (node (lf 87421577519247) (lf 126457663258823) (lf 7852679267) (lf 95668115193886)) (node (lf 7046897705) (lf 114363102478478) (lf 3424537) (lf 12483035194))) (node (node (node (lf 5033287691) (lf 16241279088) (lf 5033287691) (lf 5033287691)) (lf 11289920815357093109794) (lf 1558296054712647706) (lf 3211609)) (node (lf 14429905047) (lf 35738222026805) (lf 127008828350631) (lf 9664225296)) (node (lf 53330676293663) (lf 14564335817) (lf 68727329415253) (lf 11677319203)) (node (lf 58827831894059) (lf 114912858284177) (lf 3309861) (lf 917568))) (node (node (lf 43432789794823) (lf 3825639445) (lf 68725718605853) (lf 3309923)) (node (lf 50031738707979) (lf 35737953509409) (lf 58830516477995) (lf 12482723864)) (node (lf 417827) (lf 119860593524939) (lf 16443580601) (lf 11677466670)) (node (lf 7315234859) (lf 16309248211) (lf 3211569) (lf 13825253454))) (node (node (lf 6493974569610265067656) (lf 3691405335) (lf 1585320401323032608) (lf 3375473)) (node (lf 121508719730843) (lf 1745097) (lf 62129722712109) (lf 100066027552796)) (node (lf 56628540203047) (lf 14832771277) (lf 3260675) (lf 113261912113206)) (node (lf 1433647) (lf 16443482325) (lf 3473729) (lf 14630518874)))) (node (node (node (node (lf 2617368583) (lf 1876080) (lf 2617368583) (lf 2617368583)) (lf 62126769446953) (lf 53332287348809) (lf 3359055)) (node (lf 1237015) (lf 1414163272303001626) (lf 2007269) (lf 3416479)) (node (lf 87971601760398) (lf 7047028807) (lf 7718330451) (lf 10603749406)) (node (lf 11342766217) (lf 53331750412365) (lf 3375389) (lf 128655343566906))) (node (node (lf 1155085) (lf 12550840499) (lf 121510733373595) (lf 3490139)) (node (lf 84628054144109948558278664) (lf 68723570860085) (lf 127008761233574) (lf 9664462864)) (node (lf 53328528777233) (lf 50033081294923) (lf 16443662517) (lf 548899)) (node (lf 90068884478223274941366282) (lf 1728595) (lf 3309863) (lf 14362001475))) (node (node (lf 113811198713999) (lf 12416622771) (lf 53332555702301) (lf 3211625)) (node (lf 120407194837147) (lf 1441187618644951072) (lf 1630361895557480490) (lf 14362001432)) (node (lf 434217) (lf 1679437) (lf 1777849) (lf 119858445107246)) (node (lf 7315365933) (lf 5704933397) (lf 3522871) (lf 13825343566))) (node (node (lf 7674638256168252850312) (lf 101717107859607) (lf 63229100089443) (lf 3482023)) (node (lf 6936696433977169445004) (lf 1630279) (lf 68727060930605) (lf 113260167282716)) (node (lf 127005875314855) (lf 14832738445) (lf 3482023) (lf 12214640694)) (node (lf 1360113478899417102) (lf 5973401623) (lf 3178821) (lf 128657491050586)))) (node (node (node (node (lf 79187223900077411688054791) (lf 1876092) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 97318524493969) (lf 12691760790363645214744) (lf 3539279)) (node (lf 47830433718279) (lf 103916399583387) (lf 7047274567) (lf 3383707)) (node (lf 18144022470673) (lf 7047159881) (lf 134706483716275) (lf 10603986974)) (node (lf 15637815465) (lf 62128917192783) (lf 3408159) (lf 548928))) (node (node (lf 112161730035853) (lf 133603213631667) (lf 120960977551514) (lf 3408225)) (node (lf 1269787) (lf 68723839311917) (lf 62129453998121) (lf 9664593936)) (node (lf 53330676293657) (lf 58829174300683) (lf 942135) (lf 786467)) (node (lf 129205167038635) (lf 12470512451469814947906) (lf 3244331) (lf 15435874371))) (node (node (lf 113261375783055) (lf 16443187381) (lf 121510666338508) (lf 3391851)) (node (lf 12550660251) (lf 811075) (lf 129758144512202) (lf 15435874328)) (node (lf 1876137) (lf 6241787981) (lf 1711436585663037532) (lf 126455514972206)) (node (lf 11611234445) (lf 6241820693) (lf 3506491) (lf 14362083414))) (node (node (lf 1466517) (lf 100617260679318) (lf 133606435250403) (lf 3309941)) (node (lf 8117414157133615890572) (lf 47834057990151) (lf 130307430383788) (lf 10469810204)) (node (lf 126456052383911) (lf 44535523139599) (lf 3424519) (lf 12214730806)) (node (lf 96218744414351) (lf 12617969311018801217558) (lf 3293509) (lf 827488)))) (node (node (node (node (lf 1006739467) (lf 15436054630) (lf 1006739467) (lf 1006739467)) (lf 1466419) (lf 1794139) (lf 3342675)) (node (lf 47832447049751) (lf 103366643826842) (lf 6912794663) (lf 95667175669776)) (node (lf 35736342749209) (lf 14027399367) (lf 134156727894194) (lf 128653464518686)) (node (lf 32438747504683) (lf 62128917192777) (lf 3178789) (lf 786496))) (node (node (lf 43433863553039) (lf 3825639475) (lf 53332555817037) (lf 3514795)) (node (lf 50031738724379) (lf 103916399599773) (lf 1049465172316979368) (lf 10603446296)) (node (lf 10805821584) (lf 120410416455883) (lf 1684408939645157430) (lf 16241279011)) (node (lf 128655344107691) (lf 16309199059) (lf 3408175) (lf 1015875))) (node (node (lf 82209907429036952849072140) (lf 3825655859) (lf 53332555800657) (lf 3244397)) (node (lf 1286173) (lf 630857) (lf 129207784521898) (lf 1015832)) (node (lf 125356406571176) (lf 14027432139) (lf 3162371) (lf 11677958190)) (node (lf 15906250925) (lf 16443416787) (lf 3350935) (lf 128657222615126))) (node (node (lf 1728663) (lf 35737953558553) (lf 1876069) (lf 3252619)) (node (lf 1288047087694594070) (lf 127007486189767) (lf 1657386792527921200) (lf 10469900316)) (node (lf 7046766631) (lf 1504246261309030414) (lf 3522833) (lf 12482797626)) (node (lf 96218677297294) (lf 118211661586583) (lf 3260743) (lf 917600))))) (node (node (node (node (node (lf 1161964990027087878) (lf 15704342629) (lf 1161964990027087878) (lf 1161964990027087878)) (lf 62126769446959) (lf 118211594469526) (lf 3244363)) (node (lf 46732801155093) (lf 1531963) (lf 1876195) (lf 3219847)) (node (lf 720663361889681550) (lf 126458200129735) (lf 7852679251) (lf 100066161770526)) (node (lf 7046766601) (lf 114363102445710) (lf 3522841) (lf 12483076154))) (node (node (node (lf 2885902347) (lf 1015920) (lf 2885902347) (lf 2885902347)) (lf 102816619602099) (lf 1558296054712582170) (lf 3359067)) (node (lf 118209782210711) (lf 35738222026797) (lf 127558852821190) (lf 113259361976336)) (node (lf 35736342732825) (lf 15638143177) (lf 68727329415221) (lf 12214255651)) (node (lf 58827026554891) (lf 114912791199944) (lf 3326245) (lf 16241279040))) (node (node (lf 43433863667727) (lf 7852204085) (lf 68725987057749) (lf 3342691)) (node (lf 10404369013426366930954) (lf 1441187618913452080) (lf 1630362445917470794) (lf 524312)) (node (lf 811043) (lf 128656686547147) (lf 16443449529) (lf 11677491246)) (node (lf 4094042157) (lf 5973385299) (lf 3162419) (lf 15369617486))) (node (node (lf 7674566190327676371080) (lf 3691307031) (lf 1585320401054597152) (lf 3408241)) (node (lf 103914654638229) (lf 1745101) (lf 68726792478797) (lf 102265050841116)) (node (lf 88859811120682653817520134) (lf 15906513101) (lf 3293443) (lf 117659958689846)) (node (lf 26941189349391) (lf 1761367) (lf 3506497) (lf 14630559834)))) (node (node (node (node (lf 4764852231) (lf 16241279077) (lf 4764852231) (lf 4764852231)) (lf 62126769446929) (lf 53332287348761) (lf 3408207)) (node (lf 17044108140551) (lf 1414163272302936090) (lf 1892455) (lf 3473789)) (node (lf 87421510402190) (lf 4899528713) (lf 7718330419) (lf 113260301500446)) (node (lf 15637749927) (lf 62127843434573) (lf 3391773) (lf 12483166266))) (node (node (lf 9887797121271134789642) (lf 133603213615283) (lf 120960977617098) (lf 3539291)) (node (lf 84628054252200188107210772) (lf 68723570860077) (lf 1908841) (lf 9664503824)) (node (lf 53330676293661) (lf 58829174317131) (lf 1103514964915290292) (lf 13825064995)) (node (lf 90068884532266470469812234) (lf 50033618231379) (lf 3326247) (lf 14630469699))) (node (node (lf 113811198828687) (lf 12685058227) (lf 68725987057693) (lf 3309929)) (node (lf 12550643867) (lf 581699) (lf 130307900334283) (lf 14630469656)) (node (lf 10773348927599370633250) (lf 5436448843) (lf 15638143161) (lf 11677728814)) (node (lf 7315234829) (lf 6241853525) (lf 3359035) (lf 133054732320846))) (node (node (lf 7674638256168252833928) (lf 101167352135846) (lf 106993846205060452603936802) (lf 3506545)) (node (lf 8117288054694580748428) (lf 47834058006599) (lf 110016382146554406048989228) (lf 117658213859356)) (node (lf 127005875364007) (lf 15906480269) (lf 3514795) (lf 15369420854)) (node (lf 1360113478899384334) (lf 5839151175) (lf 3195205) (lf 14630649946)))) (node (node (node (node (lf 40133852209159) (lf 128658296356966) (lf 40133852209159) (lf 40133852209159)) (lf 97318457409680) (lf 14564384981) (lf 3342673)) (node (lf 47832447000599) (lf 102816351084699) (lf 7047274535) (lf 9663873040)) (node (lf 35736342749213) (lf 5973286921) (lf 134706483585203) (lf 10604027934)) (node (lf 15637749897) (lf 53331750412305) (lf 3473695) (lf 13825065024))) (node (node (lf 1171471) (lf 16308953267) (lf 120410617757850) (lf 3440993)) (node (lf 32437673631771) (lf 68723839311901) (lf 13282128667113555558440) (lf 133050571571216)) (node (lf 53330676293649) (lf 99739700883462732043010058) (lf 843863) (lf 15435874339)) (node (lf 129205167055019) (lf 120410953392339) (lf 3309867) (lf 15704342595))) (node (node (lf 113261375897743) (lf 12685058197) (lf 121510666338460) (lf 3457387)) (node (lf 14698143899) (lf 598083) (lf 129758144512170) (lf 15704342552)) (node (lf 1482925) (lf 7315529805) (lf 1711436585663037500) (lf 128654538260526)) (node (lf 15906218155) (lf 7852433429) (lf 3522875) (lf 14362124374))) (node (node (lf 1728661) (lf 1515577) (lf 128658297356515) (lf 3342709)) (node (lf 1302559) (lf 98530627489893313900199942) (lf 62129722499121) (lf 15369207836)) (node (lf 1384489) (lf 43435743043599) (lf 3211529) (lf 133053121708086)) (node (lf 96768768688294) (lf 119311441748167) (lf 3342661) (lf 1876064)))) (node (node (node (node (lf 5033271307) (lf 15704391786) (lf 5033271307) (lf 5033271307)) (lf 32439284441139) (lf 51133398212635) (lf 3359063)) (node (lf 10256777044238889312262) (lf 103366643761306) (lf 13208337187768711561254) (lf 100065222246416)) (node (lf 53328528793625) (lf 14564270279) (lf 134156727763122) (lf 10604118046)) (node (lf 58827026571307) (lf 62128917192721) (lf 3195173) (lf 1876032))) (node (node (lf 25840603750411) (lf 4094074931) (lf 68725987057755) (lf 3539297)) (node (lf 32437673615371) (lf 103915929829532) (lf 1925227) (lf 286744)) (node (lf 10805805200) (lf 129206509478091) (lf 2007273) (lf 1015843)) (node (lf 1417261) (lf 133605361377491) (lf 3457327) (lf 117661569302606))) (node (node (lf 82209907429036952849072136) (lf 3825655847) (lf 53332555735073) (lf 3309933)) (node (lf 51131384569883) (lf 696393) (lf 1941613) (lf 86871887822876)) (node (lf 1368103) (lf 14832738507) (lf 3187075) (lf 102266795671606)) (node (lf 15906349229) (lf 14832836821) (lf 3375425) (lf 14362214486))) (node (node (lf 1466523) (lf 35737953542169) (lf 827491) (lf 3277175)) (node (lf 1288047087694594062) (lf 127008023060679) (lf 1657386792527724592) (lf 133051376877596)) (node (lf 3825606697) (lf 1504245711217672206) (lf 3277077) (lf 113262180548666)) (node (lf 1450033) (lf 118761685926086) (lf 3342663) (lf 16241279072))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13c2415c3bf07fd 0x83c3a2482d8906 0x81c351482f8412 0xde2417c82f0d3a) (w 0xc941754831872a 0xe2418e83849067 0x20de01c81ec906b 0x164a324c6950c91)) (q (w 0x20e62ef85938d2a 0x1a542ef483b81fa 0x20fe41c82ca907b 0xa72420c0c301f9) (w 0xe8c1c2484380f2 0x17a62b885e8908b 0x15bc2f34847859a 0x1e12424c599059a))) (q (q (w 0x11d4253484b8186 0x213e34a85ba909b 0x1e2a428c12508cd 0x18ca429c7eb0186) (w 0x215e08088558b26 0x1ac22e7c6950b9d 0x1a6a42cc819073e 0x9c242dc71f073e)) (q (w 0x20f42dd485d8316 0x21861a1842e90bf 0x20ca431c27704e1 0x219e1c3886586ba) (w 0xbaa434c6950cc9 0xc1a435c3a3074a 0x166a436c389106a 0x19f432e459b8ae2)))) (q (q (q (w 0x13c617084f10be2 0x7aa437c1b703f9 0x8d4138416582ca 0x10bc28984d490e3) (w 0x21d6427866490e7 0x1bf243bc2070599 0x165a43cc7ef0882 0x1bf243dc5bf0cda)) (q (w 0x24c367487d8552 0x43403c810a90ff 0x220e04682709103 0x119a442c5370f15) (w 0x10ca443c39f0266 0x30c07f488981ae 0xe22446c1251117 0x6940f6486790ce))) (q (q (w 0x49409086ac911f 0x167434285c69123 0x43a2e3c14f0446 0xaac1634893814e) (w 0xc741928404912b 0xc9643d80fe863b 0x225e08f80910201 0x1bea44cc5cf0bbd)) (q (w 0x226e37886ed0686 0x22762b685bf03dd 0x219244fc1010b2e 0x5bc25443d987b2) (w 0xb2c41c81009143 0x1a2c34686349147 0x1d92453c465114b 0x1a22454c741009e))))) (q (q (q (q (w 0x18f431d48ab8ae6 0x1194457c5e7115b 0x184633686109163 0x1704309c63d0c25) (w 0x22d60f7837d1167 0x178245bc85508c9 0x189a45cc68b0d1a 0x22f631988bb8d2a)) (q (w 0x174245fc56f0ba9 0x230e2ca88c18d1a 0x1e0a45fc8bf0c59 0x1a22462c0cf01a2) (w 0x15ac2fb48c79176 0xe0a464c5a705c2 0x22bc16548cb8602 0x1d3402787c0919b))) (q (q (w 0x16fe2b685be919f 0x7ba44ec89d0bc9 0x172a2ddc5730b76 0x87414645cb8d2a) (w 0x187e34a861e91a3 0x234e28085710ce1 0x23563cc853b0ec1 0x235e383853b0e21)) (q (w 0x1de246cc5710b85 0x5bc13a48db8a76 0x237e30f863291bb 0x1662470c68d0d15) (w 0x1f640ae456f8ade 0x238e2f682e08b33 0x169a472c81502b9 0x17dc2b5c14f0ad6)))) (q (q (q (w 0x1472122c2e1048a 0x239e24385a7891a 0x7bc474c84f0c65 0x23b61e0840091d7) (w 0x43a477c1b709b5 0x14cc3d348f1809e 0x14ec3b548f38f32 0x22ae455860c91eb)) (q (w 0xb2a47bc47509ad 0x35c08448f9913a 0x183247ec0a111f7 0x240631988ff8d2a) (w 0x2416232890386fa 0x1482483c68d0c51 0xbec1c3490988ea 0x243630885969217))) (q (q (w 0x12aa487c10106fa 0x5bc0fe491182de 0xaac15487009227 0x1bfc1548790922b) (w 0x1b8c15b875c922f 0x246e42481009233 0x2476243848d0a35 0xcfc0d984f309b1)) (q (w 0x14dc29887e089b3 0x24862b6866a923f 0x11143f249238a02 0x136a492c6f31002) (w 0x194a493c1d303be 0x227416646958d2a 0x24ae1ae83489253 0x194a496c3870712)))))) (q (q (q (q (q (w 0x24be26484fd10d2 0xd1a498c83d0ca5 0x24ce219843706be 0x8cc14e4935809e) (w 0x24e645c82c8926f 0x42249dc6950d11 0x94c14e493d8192 0x2264146493f849a)) (q (w 0x4d436649418592 0x2516342855c9287 0x251e0a780070b3a 0xa724a4c19f034e) (w 0x6940f8494b8546 0x253e13e86cc929b 0x25460f6885f0595 0x15762af855d000d))) (q (q (w 0x157e2b986530991 0x7aa329c8e10ccd 0x6f24a9c5d30b7e 0x1a342de41bd83a2) (w 0xf6c22d45d18ba2 0x255e44c828e92ab 0x175a4acc27d0ebd 0x121c23c45718ae2)) (q (w 0x175e2e7868888f3 0x66c4adc4df09ad 0x21a4306495d8aae 0x15b62b685e48c1b) (w 0x19aa434c1b703f1 0xdc0f6456d8ada 0x257e13e86d08cd7 0x195a4b0c0db0865)))) (q (q (q (w 0x7640fc46578cda 0x6240fc496383a6 0x259e0d284ca92cb 0x7b232ac68d0ca9) (w 0x1a1430c487590ea 0x1a1430146198bda 0xb8419b85ed0c07 0xc8c190819892d3)) (q (w 0x1d6410286b492d7 0x25be0f2820712db 0x156a4b6c82f12d9 0x874138497189c2) (w 0x100418f830492e7 0xefc21b4975880e 0x25e627084fe92ef 0xe2242ec85d02e5))) (q (q (w 0xac4374497b8602 0x25fe1ef82ea92fb 0xc761b2831d0802 0x43a4c0c04f0709) (w 0xf64202498381ae 0x26160d2877a87b3 0x85a4c3c3db05d5 0x13fa10bc21902a2)) (q (w 0x13c1c4421990ea 0x170e46985c29313 0x9d2469c18b02e5 0x1a242ad498b90ba) (w 0x25142f645738ae6 0x251a4a2c2e1000e 0x8d413a498d843e 0x264611a82a0931f))))) (q (q (q (q (w 0x11da464c8c9029d 0xc7c1814477890e 0x233646684629327 0x115e22b82e708b1) (w 0x19ba22cc39f08cd 0xefc20049958c7a 0x26661f2851a932f 0x1a7a4cdc3bb0866)) (q (w 0xd7c219499d8072 0x24c07e499f886e 0x268e11a85209343 0x16524d2c4a508f1) (w 0xccc4a249a78d1a 0x230c14749a9865a 0x26b61a3842e9357 0x189a4d7c2b70591))) (q (q (w 0x11822b9c4230ae6 0x26c61ca837b1202 0x6a4d9c4e1098d 0xfb423143238646) (w 0x1d841558778936b 0x18a64d38628936f 0x269e06184271082 0x109a1d7c3af1289)) (q (w 0xa6a4dcc3310172 0x119a4ddc25104b2 0x26fe07f89bd90aa 0x22024e0c0b701f9) (w 0xedc1a249c38272 0x6c03749c585d6 0x27261808406938f 0x7f24e5c43f084d)))) (q (q (q (w 0x22f4231496592ca 0x18ea4e7c425139b 0xcf4422463b932a 0x274611a851c932b) (w 0x274e23282c30ab5 0x2756258839d09f5 0x1c1402580cb0215 0x1d324ebc111024a)) (q (w 0x47c36049d9877e 0x2776480837893b7 0x14e43aa49df88ce 0x278e4de80fc93c3) (w 0x13ea4f0c9e10e81 0x14e43a049e5872a 0x27a629b874a93cf 0x1c124f5c63508c5))) (q (q (w 0x17dc17049ed93b6 0x27be09a86c08bef 0x14ac28d49f18e8a 0x12f24fac47513e7) (w 0x9ac2a884f502a2 0x14ac20b851f0802 0x156a4fbc75305ce 0x4d416489f99172)) (q (w 0x27dc4f049fb8556 0x13fa4fbc75513d2 0x103c36049d393a6 0x27fe2eb855a93fb) (w 0x1002500c85501f9 0x17a44d74a0380f6 0x17ac2e64a058c7e 0x27f64fe874a8b9b))))))) (q (q (q (q (q (q (w 0xa32502ca0508c5 0x18ec2304a078562 0xa6c3a14a0989f6 0x27de4fa89f69417) (w 0x1a72506c30507fd 0x16c08881ff00d6 0x12c382405b806e 0xc1c1c14a0f8d3a)) (q (w 0x284e42a80fe9423 0x9c250ac23713c1 0x10042a38a17814a 0x286628f8a11014a) (w 0x9bc417818d00dd 0x7fc296815d050a 0xe5423284ff0222 0x199c4f38a190e92))) (q (q (w 0x1554345868d0c6a 0x137c50a851f0a46 0xdbc279836706c2 0x1d7421f87550eb2) (w 0x28563a989f705d6 0x1d3a50cc39509fd 0x5cc1374a15942a 0x2854217874c82e7)) (q (w 0x27dc175836b06c2 0x8e40dc4a158ea6 0x11d429084dd1437 0xbac1b084f3142a) (w 0x28424fbc75313ee 0x27fc1454a158786 0x1d0c0cd87450556 0x87428c823509ba)))) (q (q (q (w 0x11924ffc9f709be 0x1f41384a1d917a 0x282a510c543143f 0x1192505c2a30556) (w 0x1a2c346863513de 0x14742688a0b0ab6 0xe544ff87451442 0x10fc4f08a150e92)) (q (w 0x27dc26f83670eba 0xee44f4468b8eb2 0x1d4c34589e185d6 0x1a2e3a7875513ee) (w 0x1d4c345836113c1 0x27a2345c75513ee 0x27dc345874d077e 0x1a142f6468b8eaa))) (q (q (w 0x27da2f6c2e10c82 0x145c51046418786 0x27fe041851c93c3 0x1d2c29d874113c2) (w 0x1a2c23a89f70c82 0x12ec0b684a88c83 0x14b4115851c8d17 0x17c62f882e093c3)) (q (w 0x27de27d86530aa9 0x100250ac303094d 0x294511c51f0a82 0x28963aa89e7046e) (w 0x279a4f6c0a313d9 0x29420349e7814a 0x28a60618290944f 0x28963aa8a2513d1))))) (q (q (q (q (w 0x147a515c5230ab1 0x109a516c52d0456 0x17d41704a2f8186 0x28c6235851a8beb) (w 0x283a519c52d0a3d 0x1192507c125026e 0xec51ac37b1202 0x28e61cb8123146f)) (q (w 0x119a30cc61905c1 0x18f43164a3b9206 0x189e41e86268c5b 0xd1426a483d8592) (w 0x28fe0af826e947b 0x2892520c30107fd 0x280c50a49f593ea 0x148428d85410a7e))) (q (q (w 0x29162eb85589487 0x27d4175833f1485 0x289423a84d50ea6 0xec07f49f58c82) (w 0x290e176837c944b 0x6a523c27d0599 0x12342974a49831a 0x12f624484bc8a5f)) (q (w 0x6b227ac48b09e9 0xb3c17c41ad8286 0xcee168833a85f3 0xcda19cc2d10671) (w 0x50c0d7433785a2 0x12de24084b6835f 0x892294c4850a51 0x5141114225828a)))) (q (q (q (w 0x13be24184ee8447 0x6aa1dac2d30769 0x5040b341ab8286 0xbde16782f682cf) (w 0x11ba238c14708e1 0x51c239446f828e 0x11ce0a285c6828f 0x26a22e3c1431291)) (q (w 0xb4c1d7494985a2 0x159e2b38006875f 0x1a2b4c569000d 0x158c00345618ac2) (w 0x1e2b280068ac7 0x53a00ac5750029 0x167c0a745658b3a 0x16762d0814e8aeb))) (q (q (w 0x53a2cfc5a3029d 0x17bc170414f8b4a 0xb862f982e08b43 0x14f218dc6010635) (w 0x19ec29e45a38cfe 0x17be340853c8b4b 0x163a29ec6790a79 0x1a0c2c2458f8d1a)) (q (w 0x5634180148b0b 0x15ea18dc6830635 0x18f42c8457b8cda 0x15f62f5857c8b23) (w 0x17e22c3c5eb0b0d 0x1a142d445eb8d0a 0x16c634285b08b53 0x190a29ec6850a79)))))) (q (q (q (q (q (w 0x1a1c2bc45f38d0e 0x16ce34385b28af3 0x15822fcc6870c09 0x1a1c2ba45618d0e) (w 0x168634385a08aeb 0x16722b1c67d0ac5 0x19f42f8459d8cfa 0x17f633185fc8be3)) (q (w 0x167a003c663000d 0x198c170459f8cc6 0x162e318858a85c3 0x159a300c6310c11) (w 0x18c42fa45678c62 0x16062ee85808beb 0x16e22d7c5dd0b5d 0x17742ed45b98bba))) (q (q (w 0x15a62ee85688bb7 0x11ba238c2d508e1 0xb540a3446f85aa 0x11c623f8470828f) (w 0x51a237c47f08dd 0x121c23d414788fe 0x1776483860e88f7 0x155a302c0bd140d)) (q (w 0xb222ebc28d0bae 0x1f44c546098552 0xa740e981ba8c63 0x190e040863d8542) (w 0x13fa331c2890995 0x1722336c2cb0ada 0x19ee11186798ace 0x284233ec15f04e5)))) (q (q (q (w 0xf6c4cc467f867a 0x14741ee85208d03 0x1a1648680fe8d07 0x2d4085468786fe) (w 0x266631484288d1b 0x15a24d4c19b1415 0x15aa503c1010136 0x24641654a0b856a)) (q (w 0x231c2134a4b905e 0xac422280bd0ab6 0xbd41778944949b 0xaac2b682ca85df) (w 0x26e622289b885eb 0x26ca518c3ad1461 0x11ac2904a4f8cae 0x11c42b4864694a3))) (q (q (w 0x2956151855a94a7 0x40252bc3ad0a3d 0x57c2554a598b36 0x1a141bd4a5b895e) (w 0x297601d83990d0b 0x294610e83ad14a1 0x297e11b80a104e1 0x1d0a530c21d10c5)) (q (w 0xb2437182ab01a6 0x23842ac4a63935e 0x17762ee842294cb 0x1092533c2ed06f1) (w 0x22ac1bc4a69918e 0x22ae27083310aaa 0x15ce27083310ae5 0x1092535c5330e95))))) (q (q (q (q (w 0x14c43aa46298c52 0x2f4534855894db 0x18441bf4a698562 0x29c641c82c894df) (w 0x3f43824a7381fa 0x299e53383fe94eb 0x137453bc1d709e9 0x101253dc4d514f3)) (q (w 0x8744414a7d811a 0x29fe2fa864e9107 0x73427785f50cbd 0x197e1a1843489df) (w 0x10ca540c0790801 0xedc541c40100f2 0x29a62228a68876f 0x232627684eb1191))) (q (q (w 0x13ea542c8e10aad 0x29143024a8789c2 0x2a2622285110a0e 0x10d2545c5710c09) (w 0x10ba546c32b016a 0xd0c53d4a8f8656 0x2a461d6840094f7 0x2a4e166856d0a01)) (q (w 0x2a5605c84450849 0x3c2318c0830c61 0x572039c0f500e6 0x4bc46640f18ea6) (w 0x186630c83b481eb 0x2a5e1d683310845 0x118254cc00f05f1 0xcac2114a9b915a)))) (q (q (q (w 0x27d423a83ad09aa 0x2a7e2f48614953b 0x1552550c1350591 0xeb41ff4aa389c2) (w 0x20c42118aa585da 0x101403e83fe954f 0x2aae1d684249553 0xbfc2534aad816a)) (q (w 0x2ac61718a3c955f 0x2a661bd8a9906f1 0x107423a8ab11539 0x840078a529563) (w 0xde41bd8427098e 0x18cc47f88bb0d2a 0x2a62529c33108c2 0x186c2fd83b505be))) (q (q (w 0x8400780070ac2 0xde41bd84270846 0x118431988ff1176 0x2ad623a84d49567) (w 0xd561aa835106f1 0xcea55bc3c1085d 0x961be8379004a 0x1942541c3bf1505)) (q (w 0x22942314ab98ad6 0x118a55ec5591577 0xc9c1ff4abf915e 0x2b064fa82ff109a) (w 0x2b0e01b832b06f5 0x19040eb82e309e9 0x2b1623a8ab509ba 0x2b1e25683210951)))))))) (q (q (q (q (q (q (q (w 0x3d2564c0d30539 0xd7c51e40f58552 0x3f2565c475156a 0x20421a4acd916e) (w 0x2b4603f8270959f 0x2d44684ad380f2 0x190a56ac4330a3e 0x292c3a246438106)) (q (w 0x1a7437187450256 0x292e27584fa8257 0x2345484ad7871e 0x2b6e11a826e95b3) (w 0x3f256ccad90849 0x15ac33b46298c52 0x2b7e13b82c895bb 0x2b86229845105d5))) (q (q (w 0x135426e836b14ed 0x2b8e299875a94ef 0x2b962ce85b50359 0x1b8c06683c10865) (w 0x224a573c465089e 0x1d0406b84351586 0x2b9c31988ff0a6a 0x1d6c3ac83950e0a)) (q (w 0x27b40844ac38eba 0x2b0c06b811115cf 0xf042034ac38e0a 0x224c01b837d05da) (w 0x14d43a080d7014e 0xe54232863311fe 0x10e4382875b0eb2 0x1d3c571874b1586)))) (q (q (q (w 0x1d2c57387049587 0x27c45614ae78222 0x180c4714ac38e9e 0x2b0c3a64603804a) (w 0x29fe53f84b69587 0x2ba623288a50ab5 0x12a2575c44f0562 0xe543ac4aed82e2)) (q (w 0x2bac57086e295df 0xcd425b81ab0612 0x26cc26486510b6a 0x149c282856b0b3a) (w 0x15542ad8183038e 0x1d4c27084fb09fe 0x18cc34a87250ea2 0x18d447086391242))) (q (q (w 0x1012578c43908ca 0x290a579c2ff0832 0x290e0878405006e 0x2bd620c841705d5) (w 0x2aba57bc4b9094d 0xf041ff4aaf8972 0x1d4c1a082eb05fe 0x1d2c3a683b7156e)) (q (w 0x2bd41a08ab6876f 0x1d4c299874b076e 0x11821dbc74d0eb6 0x285255bc4470816) (w 0x29b257cc4a7063e 0x20ca1dbc75b076e 0x299a419c3df06ca 0x10da533c32b0856))))) (q (q (q (q (w 0x1d2c53383c11502 0x119431988ff0a66 0xe5421c875b13b6 0x15c0354afb8eb2) (w 0x4ac48c82cb03fe 0x1b0408f87450276 0x17a457a836d08a6 0x1184299863f0e96)) (q (w 0x1d4c57d84091066 0x10e407b875b06e6 0xedc3a78759072a 0x10ba02bc74d1586) (w 0xaac164412b959e 0xc540c18a7e876f 0x10ca57dc4fb09fe 0x2bfe1e08afd81a2))) (q (q (w 0x1b8c48c844f15d1 0x1d2c3a2812515fe 0x1d641ca84e10a66 0xb2a574c75d0eb6) (w 0x2a3c4ef4b018556 0x2a3e20482ed07ee 0x1d3c3a68ae90ead 0x16b2574c0571586)) (q (w 0x2bc43ac4b038ace 0x1d6c2478aef13b6 0x1d6c536875d0eae 0x1d3c3a6805715d2) (w 0x1fc14f40579586 0x20bc58049db8536 0x16c40d54ac38e8a 0x12bc2534ae98aca)))) (q (q (q (w 0x10045568a4295e3 0x2d449b4aad814e 0x156c28382a3084a 0x14d43a0875d0aaa) (w 0x2b6656c80fc960b 0x10841ff82ed1061 0x8cc13a4b07875a 0x1294585c0a51613)) (q (w 0x2aa458284df09aa 0x108c19580c30e86 0x2ab43828ad9160e 0x14c429a87550e82) (w 0x166c47f88bb11c2 0x119431f86330c6a 0x1d643a2839513de 0x10fc3ad8ae30e96))) (q (q (w 0x2b8e3a780570eba 0x2ab647f88bb1559 0x1402582c8bf0849 0x1a544d942f585ea) (w 0x27dc3328505160f 0x1d641ca84e109f6 0x1d5c198875b095e 0x131a4fbc057087e)) (q (w 0x183c32a8b0d8a0a 0x129c17688ab1062 0x14c41ca84e10eaa 0x1d7421f89f70eb2) (w 0x1d5c198847b0eb6 0x22ae3a7805715c6 0x2224a4c3b11291 0x3e405880ad0486)))))) (q (q (q (q (q (w 0x23405387050172 0x2340538a74815b 0x128e251827281f3 0x15fc471830f0159) (w 0x1c2ae84070ab2 0x841d685070762 0x272c21182ed001e 0x22ec470837906f6)) (q (w 0x18cc31a858711fe 0x1d1c3a884610c7e 0x14cc3a5843f0e4a 0x10243ad85350e82) (w 0xbc425a831a815b 0x158c2f8859d002e 0x13b415681ad0b6a 0x10842aa85590522))) (q (q (w 0x1d4428383b10a22 0xccc19887250e8e 0xbc615588cc802f 0x2b9c09c8745105e) (w 0x1b8c38280a70212 0x109405a80bd0186 0xd3429a8741002e 0x1d2c360875315ea)) (q (w 0x15c431b875b0a66 0x238431988bb0c7e 0x15c21f84610c6a 0x135200bc8ab0812) (w 0x137c1398407094a 0x141c210855501f2 0x1d04299874b075a 0x3c2187c32b0a6a)))) (q (q (q (w 0x9cc138816d044e 0x295218dc1b5014a 0xc6c26d829f09be 0x1d0c1878425016a) (w 0x1d643a28017026a 0x22ec31f859b0a9a 0x118431a88e10c66 0xcc43ab832b0812)) (q (w 0x14d43a08aef015a 0x2bd41a686c1087e 0x1d4c3ad85330e96 0x109a00bc0571156) (w 0x153c2514057917a 0x1d3c00b875c815b 0x27d200bc75b14da 0x11d418f8af907ee))) (q (q (w 0x22ec211430f909a 0x118426a86330656 0x1d6413883950a32 0x1d04204843f0a9a) (w 0xfe41d686410a72 0x14dc3a5841913ea 0x5c2a4830f0eaa 0x10644fa89d906e6)) (q (w 0xc3c3aa85370e96 0xc3e00b83730a92 0xdec280805b08c9 0xd7430889210c6a) (w 0x28f4315890706c6 0x190454e83950656 0x11d425c8759158a 0x1d7421f841d06e6))))) (q (q (q (q (w 0x8d450b405b895e 0x1c1456c80c30e86 0x18cc2cd88bb155a 0xe544f784650c7e) (w 0x5c2a587590e8a 0x1d043ae843f061e 0x5c02d87550a72 0x5c02d875513d2)) (q (w 0xec649c855880b7 0x108611a81b50535 0x128e15182ab0e86 0x3c436081350762) (w 0x158e13b82850e8a 0x2941518adf04e1 0x30c3a18235053a 0x2ab43828ad9016a))) (q (q (w 0x2ac22bfc8bb002e 0x1d5442682ff0c82 0x22ec2bf87410a72 0x18fc31985e90b36) (w 0x5c1b989ef08ca 0x18e433289d28aff 0x184447f84df11c2 0xb8c4188a3d0c1e)) (q (w 0x2b141768a150656 0x14dc3aa884d08ea 0x1d141ca857f0e96 0x107421f805b0eb2) (w 0x1d74187801706e6 0x10044f3875480b7 0x14822bfc3bf1582 0x22ae11b8637878a)))) (q (q (q (w 0x14dc3a0875508ea 0x1d342bf874b0a76 0x1d3c3ae830f00b6 0x1384504405b802e) (w 0x2bbc559430f872a 0x5c28187250e8e 0x124458386329273 0x274e1ca830f08c2)) (q (w 0x20f24ecc13505e1 0x274c3ac483d8556 0x1d5c19883e71272 0x294a49cc43f0812) (w 0x1d6421f839509c2 0x1d7449c874b0a6e 0x5c28187250e8e 0x102402d87570e9e))) (q (q (w 0x20c41f784229273 0x118431988ff1176 0x22ec55343ef872a 0x279e31989d391fe) (w 0x1d141ca89ef08ca 0x10fc3ab83310eb2 0x177441849e98eba 0x1d641f783eb07d2)) (q (w 0x1d7421f89e90e96 0x1d3c49c87570662 0xb7c25b43ef80b6 0x193424785dd8a52) (w 0x167c2ba84770ce6 0x148c12581c70a36 0x13fc2aa855b0306 0x18e431a892111c2))))))) (q (q (q (q (q (q (w 0xe54270830f08c2 0xd8421749398a06 0x24e43ac49e986d6 0x10243ab87250ea2) (w 0x27de3ae8017077e 0xc3e257830f0eb1 0x24643a182351591 0x26a42ad4a098556)) (q (w 0x18d434a88e10992 0x24e423085190c66 0x1d14235839509c2 0x1d741878af90eb2) (w 0x1d5c1b987250ea2 0x14dc3aa8409002e 0xfbc3a689f70e96 0x101a187c74f00b6))) (q (q (w 0x102454789e3011a 0x47c5778433016a 0x10cc36080cd0e0a 0x17b423849a9877e) (w 0x27de45686588bdb 0x294e17182e70835 0x4d42334a55935a 0xdcc1e28a5494eb)) (q (w 0x10e422786e31352 0x16c1f7874d061e 0xc3e3ae80170e9e 0x299c4d4ca8112ed) (w 0x27bc232863311fe 0x10e41df83950e8a 0xd9417549ef9506 0x27be4f7875894ab)))) (q (q (q (w 0x1b043a2840f14e9 0x13ec33788ad14cf 0x12bc3ac839509c2 0x2a0611a829c94eb) (w 0x298c15182ab0e86 0x18fc09a85e90592 0x9dc53386c10e8a 0x1e41384a63802e)) (q (w 0xb8c50a851514cf 0x2a3e1b989ad0866 0x2484418832f15f5 0x1a3c20583eb11fe) (w 0x10e42aa89390d12 0x1c943a38751151e 0x14dc3aa853b0e82 0x1d5c27083950e96))) (q (q (w 0x298c2a883c50a46 0x14ec3a08a75072a 0x1d7400b89ef0e96 0x1d3418787590eae) (w 0x5e3a7805b07de 0x147a02dc395150d 0x146a187c52d045e 0x8d40b9432f93fe)) (q (w 0xfbe23a8aae82e7 0x12c49cc1390215 0x2f438286e313df 0x4aa531c0b50186) (w 0x232c5364a7594ee 0x2a3e3a98af5067e 0x432553c301094d 0x1c1434e804b13da))))) (q (q (q (q (w 0x27b6088811f0266 0x1d245358aa714d9 0xc6c3a14aad802e 0x1b0441784db13b2) (w 0x2a3c19f83a306ce 0x1d543a0847b15ea 0x14c429a8aad0e96 0x5c3a487530a66)) (q (w 0xc6e3a284090eb6 0x1d624ecc33f05d5 0x15242a6875d0636 0x27b4360431b8e9e) (w 0x27b60eb81b88d83 0x84610885750b89 0x29b42e2c3011551 0x1d6c18d80170e92))) (q (q (w 0x1c144e1869c8637 0x4bc09281370dc6 0x9dc2a849c3941e 0x1d6c18d8a6a941f) (w 0x29b61a18a748637 0x10d253ac63b09fd 0x1b043a54a8f95c2 0xbee17d8aa8955b)) (q (w 0x2ac61a18acf10c1 0x2ace105820d0ad5 0x2a72560c09d0201 0x11ca320c3ef0c82) (w 0x10644fa4a9d847a 0x158a2bfc57f077e 0x8d405282710506 0x1d742ac82ab0e86)))) (q (q (q (w 0x63c1fc85508ac7 0x5cc28f827104de 0x3e44b943f9846a 0x2b0c53182ab051a) (w 0x5c3a483f90e86 0x1d142b8859b0bd2 0xb2425180f081f3 0x3e413b8283050a)) (q (w 0x1d143a085630a46 0x1d3432087550a72 0xc6c3ae874f0afe 0x18cc45d863f0bd2) (w 0x1d3c360863511c2 0x3c600b87490eb2 0x108c1d682370a41 0x2b1419583430e9a))) (q (q (w 0x14ec3aa874108ea 0x1d24078874b0a6e 0x18cc45d831b002e 0x3e6195838481e3) (w 0xbaa1fcc9c30e89 0xfe423144a3877a 0x5c3a4874f01e2 0x26cc518842281e3)) (q (w 0x194433b85dc87f3 0x13fc0c181c70ad6 0x1d322b1c24b09f6 0xcac57a83f9067a) (w 0x158c1c588cb0b8a 0x1c943a88753091e 0x18cc34a88bb0a06 0x148c2ad86391242)))))) (q (q (q (q (q (w 0x138431a88e10aaa 0x11dc1e1851a8aff 0x23842aa85230afe 0x15fe3ab84e10c6a) (w 0x1f4252898f0e85 0x1c1428f851d1116 0xe1401b804b046e 0xfe61fc832b0706)) (q (w 0xfe43a68a090e89 0x1d041c5839f0d3a 0x14dc29d87550ac6 0x1c943a8857f0e96) (w 0x166c28180170e92 0x18cc34a88bb0c7e 0x155429186391242 0x18d4470855b0546))) (q (q (w 0xfe63ae875709c2 0xaac48c89d70e85 0x158c1cf869d0e8a 0x140c3928751091e) (w 0x18d4470855b0aaa 0x1d7431c892109c2 0x1d5429b8aac8ac7 0x5c3a483f90ac6)) (q (w 0x19d429443f98eae 0x27c423145638bea 0xc6c3a780f107f2 0xd7c4bf40f18eb2) (w 0x1d242e289fc87f3 0x14a200bc409002e 0xf442b1457f95ba 0x294200424b8496)))) (q (q (q (w 0x27ca320c3c30bbb 0x92c2aa46758772 0x21744c7424b8ab6 0x19043a5469d846a) (w 0x102429c85370e82 0x36c21b46c18eaa 0x5c3604725878a 0x5e078831b0e9e)) (q (w 0xe0a078c33f1089 0xf0c200431b867e 0xb8c19f8a108d83 0x1d26515832e8e87) (w 0x147a3a8c8470c7d 0x8e415047538a46 0x1d5e1af89868eab 0x1d6627d863b08cd))) (q (q (w 0x10c620383810861 0x2bfa19bc337098d 0x1d3422786e30872 0x1d3c00b875d087e) (w 0x1332422c75b14d6 0xf1421948478352 0x1b8c21c891981a2 0x1d7421f874d089e)) (q (w 0x5e422874f002e 0x1b8e04080791391 0x251a3a7c2fd15ed 0x6240b841a98352) (w 0x21161b382ea8ebb 0x11644b9c63b0a01 0x8e414e4987873e 0x275e05081089387))))) (q (q (q (q (w 0x9ba4f8c8bf051d 0x29d422c49f5843a 0x25cc23349fd873e 0x28460cd84c89413) (w 0x1b0a515c0bd0849 0x4d43614a31881e 0x29ae484877694c7 0x1da419887730a66)) (q (w 0xbcc1958771086e 0x18cc47f837d06f6 0xe543ba42f388ce 0x1b0c20782f314eb) (w 0x1f4051807b0ece 0xdc082804b0eca 0xa7c3af410594c6 0x1de2556c2a305e7))) (q (q (w 0x2b164668ac3887e 0x2b12178c43f05e1 0x29d43b249b7936e 0xd641e9824494eb) (w 0x38c070817f0392 0x138426d87728393 0x2c04556424589be 0x66c0f643d38596)) (q (w 0xf4e2f488d907a6 0x119a556c2090ee9 0x18fc562c37d07d6 0x32c3724ac98c2a) (w 0x2c04165875f056e 0x2b3e5318ac90bd2 0x18fc3ba8a3108b1 0x298c556803707a6)))) (q (q (q (w 0x109256cc7790ed6 0x23342ef88bb07d2 0x1d7c15484410596 0x35c06a86e50ed2) (w 0x298c56c80b50192 0x2b3a56ccaad0ed6 0x1dd43b58779072a 0x2b761038774959f)) (q (w 0x113c5024acf959e 0xaa40cd82f2940b 0x236416581ed0546 0x103c233863f0bd2) (w 0x42409c86c30dca 0x81c5318105072a 0x12c3b28acf0eea 0x1dac56c869f006e))) (q (q (w 0xadc22788cc820b 0x138455a877285e7 0x1dd410789fd09be 0x14cc19587710eee) (w 0x18cc47f837b0a6e 0x1dac1cb8a6308ce 0xadc3724acf8ef2 0x2b3c518876a95b3)) (q (w 0x12434f88a9006e 0x1dca082c1050e82 0x4143b04a31836e 0xaac14e875e820b) (w 0x3543af4acf8546 0x17a43b08b0107a6 0xdc55684590c7e 0x3243724aad8eea))))))))) (q (q (q (q (q (q (q (q (w 0x2b7e088812d0212 0x4143b380a3155a 0x113c56e88cc955b 0x4e43728761056e) (w 0x1ddc3a9855895bb 0x273c31a8a8911c2 0x1d7c22782b108c6 0x35404086e50ed2)) (q (w 0x2d406480d700fe 0x1d823a9cadd0212 0x2ab434f875314c6 0x1de408287670146) (w 0x298e29887708ea7 0x1ddc0f280550b8a 0x28c20484010786 0x2ab63a981050ece))) (q (q (w 0xe541e9863f08c9 0x11043ba8779040e 0x12c09c87650dca 0x1da40888761155a) (w 0x100404083c10212 0x28c01b87530812 0xf4e3b581050ece 0x101c22082ed1209)) (q (w 0x35c04086e50ed2 0x22a41cb80370192 0x4143b380a315be 0xf4c3a080490d3e) (w 0x10241768a3a8ea7 0xa82482c401080e 0x83c3ba4aad836e 0x2ab43af89b715bb)))) (q (q (q (w 0x290c19884090ee6 0x1d8431988ff06f6 0x241404183c10ed2 0x12434f839715be) (w 0x28c3a980371152 0x4143b383d30e82 0x1d4c56184648ea7 0x2b7c48283c10ed2)) (q (w 0x1a7c4548037072e 0xf4c3a080a30092 0x4163b581050ece 0x4321e9cb010ec1) (w 0x16602c8105027e 0x1d4e21f88b11601 0x1d7c56e88a98ef2 0x32c3b587610ed2))) (q (q (w 0x4340888059019a 0x11d426e4059820a 0x290e220876a936f 0x7e256ec2b10ab5) (w 0x81c3a0828f0336 0x7fc05a85710eea 0x4e4372875f0552 0x41403c810d0ec2)) (q (w 0x113c3bc4adf8d3e 0x113c2ad4ae388ca 0x1dac3ba877909ee 0x4e4372875f0552) (w 0x41403c810d0ec2 0x2b8c56f86930d3e 0x44406a8adf0c7e 0x43409c86e50ed6))))) (q (q (q (q (w 0x2b7e34f810500f2 0x102420784010ecd 0x1da43af8a4301ea 0x1dac06b80d50102) (w 0x4e437286c30ec2 0x1a7c0828079021a 0x28c412240f595be 0x1dd2122c74109c2)) (q (w 0x16407a4a31873e 0x220408180f51462 0x2c0202cc76b020a 0x22243b440f593f2) (w 0x1f43b58439087e 0x40e0828059021e 0x14dc2998a6b0ee1 0x1f403d80a30ece))) (q (q (w 0x1d8402c8ace9103 0x1b0c207876693f3 0x22040874a318146 0x1dca440c10500b2) (w 0x1ec4fc888112e2 0x40c231863511c2 0x4440878a310ef2 0x1dac08280590216)) (q (w 0x15b44bc40598eea 0x41605f85688207 0x1562440c2b30591 0x27e615982c9048e) (w 0x28c610082030ac9 0x290e15589571601 0x159a535c04d03f1 0x9fc1644acf8182)))) (q (q (q (w 0x80c0a74adf854a 0x93c1504ae38402 0x1dbc0ae4ae7853e 0x1d760f9875c95df) (w 0x1b0a578c46b15e1 0x6dc14f4af78126 0x30c02b846095f3 0x2bee28189a480af)) (q (w 0x6f60fd81bd03f9 0x2bfe23388a50aad 0xe1a583c16b0951 0x22f42114b0f809e) (w 0xd841a24b1188c6 0x2c5626e8b1389ae 0xc8a480c90106f5 0x1ae033806b0326))) (q (q (w 0x1bc0cb8329138d 0x2ad423a8a788327 0xca611c8636832f 0x18de117852d0a39) (w 0x118a4e3c16b03ed 0x2e407f4a798c66 0x2c6617e82ea962f 0x7ba58dc15f03dd)) (q (w 0x69443a45c38b86 0xf7c219487592f2 0x28c4c14b1d85d6 0x2c7e4ab82ca9307) (w 0x2c860ec824f057d 0x10dc21a83db14a9 0x24ae495838694ab 0xf641c349899312)))))) (q (q (q (q (q (w 0x23ee05188fa87b3 0x1482591c3c112e9 0x70c4a34b25877e 0x2c764cf8b1c964f) (w 0x40e10781031601 0x5c2594c16f04e5 0x2cae25384ad031e 0x1daa596c1350d9d)) (q (w 0x1744145495f92be 0x13744f684d48ba3 0x2cbe051810893db 0xbaa598c3010959) (w 0xc045954b3385fe 0x25e431d8468966b 0x2cde10486a088d3 0x121c2448aa71009))) (q (q (w 0x2cee1038a469673 0xc044bd83d91391 0x217e42f81ea87b3 0x101259ec3010955) (w 0x13d259fc3270642 0xbfc58e4b4183be 0x254258ec4070802 0x1f40874b438546)) (q (w 0x2840874b4581ae 0x3e61c580f8968f 0x147a335c19b0cd5 0xd8426e4b4980fa) (w 0x14dc3d04b4b89ae 0x1d825a7c799169b 0x2d4e3d08b518a72 0x2d563b285390f91)))) (q (q (q (w 0x2d5e3b585390ff1 0x20625acc3990a01 0x1d625adc7750a72 0x24042334759872a) (w 0x1bca5aec3951203 0x48c3514b5f856e 0x1d9a091c79d0e16 0x2d8e29b8b618a72)) (q (w 0x2d8c3ed853b0ee1 0x1c4c06a810896c7 0x2d9608886cf023e 0x47c39180cb0211) (w 0x10fc22086dd0e02 0x1184233811116ca 0x2dc3764b65872a 0x1bf25b3c77f0e1e))) (q (q (w 0x2da63c7871f016e 0x246a5b5c44f08c5 0x14ec3e94b6d8122 0x236c3f14b6f8ed2) (w 0x2dc629b881891b7 0x20745b9c5390ef1 0x1c1c29c871a96eb 0x2de61ca837a96ef)) (q (w 0x1f7a5bdc2070f2d 0x2d0414f4b7196e2 0x1c2a5a0cb4b09ae 0x276a5bec797008e) (w 0x18341bd4b7f8362 0x572306c33112f2 0x6c40ae4b818e32 0x5725c2c79f1707))))) (q (q (q (q (w 0x20c21b4b878f3e 0x2e2e56383029713 0xa6a5c6c4750951 0x1fc13a4b8f84a6) (w 0x7f40d981bc9723 0x2e3e1268b8e9727 0x2e561cb839f0f99 0x2e5e21f84410e01)) (q (w 0x11c25ccc8ff06f5 0xde25cdc56b0c8e 0xcc41bd4b9d8662 0x2e860648b2e973f) (w 0x2cba5d1c3c312e9 0x24d44c14b2f81aa 0x24d60db80d90782 0x108c1768a6f0c55))) (q (q (w 0x17142a78aa694df 0x2e9e57080f2974b 0x1fca5d4c055021d 0x2e5e5cb86f1089e) (w 0x12a25d5c07b0539 0x6dc58a4bad895e 0x295e2918a56962b 0x147a492cb971249)) (q (w 0x1c725d7c9c30102 0xb8c1d54bb189c2 0xe5423243a98752 0x2c1605e8b048757) (w 0x2ece383827d0d79 0x1c845dac5350e0d 0x2ee609a86bc976f 0x1c1a5ddc5370e21)))) (q (q (q (w 0x14c438d4bbd8a76 0x2f061988426977f 0x88a5e1c0d30865 0x16b42e48167029a) (w 0x7b4145800d0ace 0x177c42785cf03d6 0xa3a111c1a5058e 0x213c2e781ed0042)) (q (w 0xb1c11185df0b5b 0x6942d64223834a 0x2f160d284c88b5b 0x1af25e3c43f0e25) (w 0x27b25e4c6df0252 0x14b411c8b8102d6 0x2f2e23a851b0a42 0x270c10381111685))) (q (q (w 0x27b4382806f0102 0x5ac0c6803700a2 0xdbc1c2870b0312 0x1c7c55a84a906ce) (w 0xbac5c0833f0976 0x11d438c852b0a5a 0x66c17e847513fe 0x2ad419f84a286cf)) (q (w 0xbf438c836703ae 0xd9c5a584a286cf 0xd9e17e84750e32 0x2e04251c4bb0951) (w 0x2ad427987059796 0x14ac29682eb067e 0x11d438c83670a36 0xa8c079436785fa))))))) (q (q (q (q (q (q (w 0x65c1e2834489e7 0xf0c181836705c6 0x75c382419786ce 0x286a382c475156a) (w 0x2e0425d84a902d6 0x2a2c30a49ff88ea 0x1c5407988310dbe 0x1c3c176807f00ea)) (q (w 0x74c0da8709043a 0xd8c389871f13fe 0x1c14195834106be 0xd9c38c82eb1696) (w 0x11d4290852d0a56 0x1c4411b8bbc86cf 0x65c290836705fe 0x9ca0cbc72308ea))) (q (q (w 0x65c19743678a96 0x14b4197419788ea 0x9c4595470588ea 0x2e040d985170a8a) (w 0x1f4426818f0e0a 0x147423a8197095a 0x2caa28bc4750106 0x145c2904545846e)) (q (w 0x1c145c081b30a8a 0x213423a84ad031e 0x12e4175418f832e 0x20c28d852b0a2f) (w 0x2d2c0cb884d0e32 0x145a2a2c475031e 0x63c5a585450d06 0x1c6423a8197109a)))) (q (q (q (w 0x65e1a18384831f 0x9ba28bc04d0709 0x1c16139854580f6 0x27fe0508b9113ad) (w 0x1b5a50dc3311045 0x1ffa545c7fb081e 0x1c825c0c6db081e 0x2ef638d8b91831e)) (q (w 0x224a04bc0970d79 0xd2441a4bcb81aa 0x10cc492434985c6 0x140b34bcd8872) (w 0x192c32685a90b42 0x16240817d096e 0x224434d81370e29 0x2f3e0cd84da9123))) (q (q (w 0x1d9a5e8c0470ec9 0xe542334af795ee 0x48e448812297a7 0x158a30cc2d30c31) (w 0x4bc1794563890a 0x19fe171867e85e7 0xbea448c4831191 0x8e45d742fb8832)) (q (w 0x2a261588a889193 0x5724c4c04f1311 0xc0c4264baf8f12 0x2f5e1988a4c97ab) (w 0x9c25ecc3ad12e9 0x23844b84bdb849e 0x3244eb4bdd8c6a 0x28411b827497bf))))) (q (q (q (q (w 0x2f8e27084c897c3 0x2624183c349060d 0x262609486e88693 0x12da0dcc1b909ad) (w 0xe643e14ab99572 0x2d2c27a4be58d5a 0x2e2c2564be789ae 0x2b460508ad09717)) (q (w 0x27f25f4c0a111e2 0xcc42144beb89c2 0x2fbe19884cc97db 0x1a25f8c1b303ed) (w 0x62456d4bf3809a 0x121c0ae4bf582e6 0x2fe6113815c97ef 0x1f3a1eec3dd0a5d))) (q (q (w 0xa72297c6b70732 0x146a5fdc0db1712 0x2f741d54bfd877e 0x2ffe047856897bb) (w 0x25e2600c0d30869 0x2fe2329c9710ca6 0x300e150829f057a 0x17da602c2350535)) (q (w 0xc7c4bf4c079566 0xa624bfc401080e 0x135a14cc23314ce 0x89c1374c0983ba) (w 0x30360b7826e9817 0x9c4139816d17f1 0x109452b8558981f 0x3046299871094af)))) (q (q (q (w 0x304e390818f0e39 0x2fda60ac0a71651 0x40260bc283050a 0x1f1c0ae4c1987e6) (w 0x298e53187769837 0x1bc260ec5310fd5 0x307e07f888b016e 0x1f92610c5310f15)) (q (w 0xdf2611c7c30662 0x14c440b449d893a 0x309e29a8aee984b 0x1f3a614c19b03ed) (w 0x14e440d4c2b807a 0x1b32531ca630a6a 0x1f6a616c09d0122 0x14e436a4c2f8a72))) (q (q (w 0x30ce29c87ea9863 0x30d629885350ee1 0x1daa61bc5350ed1 0x2e43734c398a6a) (w 0x1c2404987809877 0x30b457b4c3d8d8a 0x7b443d888a95ef 0x30fe3fb815c985b)) (q (w 0x572474c8e903d9 0x22cc1bd4c41900a 0xcac26548b383da 0x311601c8c2c9887) (w 0x10ca623c5330f7d 0x31261df899f12fe 0xc8619083271055 0xf94193c07b0a3d)))))) (q (q (q (q (q (w 0x267c624832105d6 0x215a190c3bf0866 0xdfa625c3ab008e 0x8c5934c4d808e) (w 0x268a627c1ef03d6 0x1c941e282a109a6 0x150c4e84c5181b6 0x31562a1851e98a7)) (q (w 0xb2a62bc19b03d5 0x4743684c59840e 0x9f408e82c898b7 0x15ac276855698bb) (w 0x51c28e86470a46 0x9c0d64c5f88d6 0x9c2630c28b051a 0x2d22631c2371692))) (q (q (w 0xdbc27a4b4980f6 0x125c0be84b698cb 0x31a602387c298cf 0x1e72635c047113d) (w 0xe448d4c6d98b6 0x14ec3f04c6f840a 0x20bc3d24c718a6a 0x22543d14c7392de)) (q (w 0x13845e24c759046 0x31e611a851e98ef 0x109a63dc0831405 0x126c4a94c7d93e2) (w 0x8d43c082ab0516 0x288428e4953843a 0x1f8c23589530a42 0x254e3cc87df040e)))) (q (q (q (w 0x66c26284dd0fb9 0x2d82262c32b08d6 0x29ea262c4c512a6 0xe2c1ca87bf0cfe) (w 0xd0c3df467f8fbe 0x111c2fa495389aa 0x29ee1a187d29443 0x276a505c2b31415)) (q (w 0xa8c1558781036e 0x2eae5d5810896c3 0xe6c5254c7f8196 0x2f9c0ef89da9497) (w 0x310a640c1b709ae 0x7e41c28c438336 0x2acc33b4c83809a 0x1c4463f86ee990b))) (q (q (w 0xa8c0888125025e 0x15b4163c2c7059a 0xb1c3c04c7f89fa 0x10fc3a442c7912a) (w 0x1244280867f0fa6 0x11ac15585310fc2 0x1f8c3cc87d5091e 0x178447087dd0fbe)) (q (w 0x6ba3a4c5e51242 0x13b40f58c878046 0x140427f849303de 0xeb44d187668927) (w 0x1f4c21f84230a72 0x191c2dc84930cfe 0x247c28184c5028e 0x1d243c08c810e96))))) (q (q (q (q (w 0x179442788bb1242 0x1f54247846b0bbe 0x124e3ee87df0fc6 0x1f8c262c9431601) (w 0x1d264e58a7a8cff 0x268c644c07d10e1 0x14e448f87671917 0xb1c13b867f0f02)) (q (w 0x1e643ea846b0926 0x944a944938fc6 0x10fc26f84f70fa6 0x9042ac867f8aae) (w 0x18042dc8ab318c2 0x126452586450c8e 0x238449081470922 0x17942e788ff0a62))) (q (q (w 0x1cc43eb85df0bc2 0x1e045b0820b0faa 0x124c103874b1902 0x11ac3ee87990fbe) (w 0x19fc4fc49538fc6 0x248430886891496 0x91c63085d30b9e 0x18042dc8ab3047a)) (q (w 0x12640a386450c8e 0x254c16485310922 0x2d8464089430f02 0x124c103820b0e96) (w 0x11ac39887d70fba 0x1f7c3f187990faa 0x2c0422f8970828f 0x25e434485df0556)))) (q (q (q (w 0x8542cc445f8cca 0x1e02249cc830426 0x9dc4a18b011916 0x13f433885e9058e) (w 0x11ac29c84910ece 0x1f8c27087990faa 0x51c23687e10fbe 0x111c12385628933)) (q (w 0x25c42ab82c90896 0x111c2fb460189c2 0xe2c641467f8896 0x16c27d89538f7e) (w 0x177c2f286951242 0x32142944c8b89c2 0x11942ab8447048e 0x19bc33388ad11c2))) (q (q (w 0x1a546414c8589f6 0xe5430087bf0d12 0xb24642838b073a 0x138439887d70f5a) (w 0x83c3548c8b1286 0x18060ff82070e96 0x320e4d18c531911 0x1d9c30082ab0f02)) (q (w 0x1f8424c85390922 0x1f54235814708da 0x51e3ef87e30f32 0xa2c0df819b17cd) (w 0x321c0f7446d98c2 0x112c510449983d6 0x16640d984d69443 0x5dc643c4df190b)))))))) (q (q (q (q (q (q (q (w 0x148c2968c5f0aae 0x1f842d2851d043e 0x1f7c236821d0a1e 0x1f7423587310fae) (w 0x11bc32385b90be6 0x23842ef85cf028e 0xa2a10fc74b0bc2 0x11ac287850512ba)) (q (w 0x178447085df0b9e 0x57c62b84d688db 0x14fc2ab84a909be 0x11b43f0832f0a46) (w 0x178442788e1043e 0x1f743ed846b0bbe 0x7aa236c781028e 0x11b426245d18ba2))) (q (q (w 0x11b63ea87810556 0x6d40af84a30b31 0x137c27684d70932 0x16e43ee87db08d6) (w 0xa1c0a3846f0c8e 0xe7451044c58fbe 0xa04366495d89fe 0xb2c15982b50ad6)) (q (w 0x250c39887d7058e 0xa0c1138a3e98bf 0x155c27684c50932 0x16e429a85050ece) (w 0xa1c0a3846f0c8e 0x1f74640874b0fbe 0x25742ad422788d6 0x89c3f08637098a)))) (q (q (q (w 0x1eb43ef8c810e96 0x19143ee846b0fae 0x302a113c14708de 0x12a43b384c50a96) (w 0x5f40af816118fe 0x1d2c2b5849902f6 0x1f7c64082b3056a 0x213c4708921044e)) (q (w 0x317c2ef85e10bca 0x1f5c3ea846d050e 0x1f743ed846b0e62 0x51c23786470b72) (w 0x3204103874a82c3 0x81c3ef42278fbe 0x87e0b082ab043e 0x1d9c236c16f0e09))) (q (q (w 0xb2413b8279098b 0x81c559874b1286 0x1cc43eb87d50fbe 0xaac10f895d8fb6) (w 0x191c0b082270f02 0x51c23587dd08de 0xe740c28ab882c3 0x1f5c163897909fa)) (q (w 0x119210fc4e10e62 0x59a113c3ab12a6 0x11be0f581ed001a 0x254e067822d0539) (w 0x111c282839d0bd9 0x25c42ab89790896 0x17842f288e11242 0x1eb44a18a3f8596))))) (q (q (q (q (w 0x58427081470fae 0x141418a85ec9817 0x155c233844b088e 0x238445684f912e2) (w 0x1eb42f085e71916 0x7fc27081470fae 0x14141238b9a8bdb 0x13ec18a8466848f)) (q (w 0x257433f4b9b873a 0x248445682271736 0x1a2434786910d2a 0x17b416482470aae) (w 0x82c107820d0d52 0x1f544a18c0b03fe 0x51c39887d70f5a 0x89e0b087df09c2))) (q (q (w 0x17ba2f6c7810556 0x3428782630ad2 0x16b444781eb0516 0x1f5422f884f0b9e) (w 0xaac0a387310f5a 0x1d2c0b081a5040e 0x143e3ef87810bda 0x124c3b3863718e1)) (q (w 0x12bc3df86a91142 0x13f41c58395073e 0x179434a892112f2 0x51c3ed846b0bbe) (w 0x1d9a249c7d509c2 0x91c3f0827b13a2 0x1cc43eb85230a0a 0xa7a123c14708d6)))) (q (q (q (w 0x1f4c06984351886 0x91c2aa8439087e 0x1994333869511c2 0x124c123c2c7043e) (w 0xacc15b82b50dde 0x51c3ea8c0b0546 0x143c0b087df09c2 0x2fe42a5826e8927)) (q (w 0x1d9c34588a102de 0x6c432384710a6a 0xa8c15989db1566 0x1f643eb8493044e) (w 0x51c3ed846b0e62 0x28fa113c50f0fbe 0x66c4ed449389c2 0x2e6c55c817d03d6))) (q (q (w 0x213c49088ad09fa 0x1f5c2ef85e50bce 0x91c27081470e62 0xacc15b82b50dde) (w 0x1f544a184930546 0x13840a387d70f5a 0x1d2c103850f02c2 0x51e3f187df044e)) (q (w 0x1e620b0caf70e21 0x32c4f74147828e 0x91e2a58704844f 0x143e450849382de) (w 0x14b413781690b31 0xa2c10e851d0a86 0xcba2f6c19b0366 0x135c26f85570a46)))))) (q (q (q (q (q (w 0x143c3ed891f0bda 0x177c2f085cf11c2 0x32045b087810596 0x25763ea89430fc6) (w 0x112c223839512d1 0x27540158969887e 0x26cc264897112f2 0x179434a88e11242)) (q (w 0xaac580845f0bc2 0x320c48f49d589c2 0x143c3ed89d50f02 0x1f8c4a1895d0fba) (w 0x51c3eb87ad0faa 0x5ac642495d8f32 0x14b42ab84a909be 0x1f6c19785230a7e))) (q (q (w 0x1784470853918e2 0x1f8c3b38b610596 0x25a229fc7d51286 0x25a64b889791736) (w 0x238449088ad0056 0x17942f389b30992 0x117c58086950bc2 0x51c3eb87ad0556)) (q (w 0x117e3f184e10faa 0x238449088ad12d1 0xb2c2f085e50bce 0x8e414d496989c2) (w 0xac0cd89690546 0x1f5c3d689b30992 0x1e042708943028e 0xad455c49d598e2)))) (q (q (q (w 0x2e6c27e827b04f2 0x22b433282c70596 0x196c32c86950bd2 0x1cc43eb848f13aa) (w 0x117c61784e11286 0x1f8c4a1853f0fba 0xa7229fc7670faa 0x257429f49d5819e)) (q (w 0x29ec3df453f8f32 0x2d1c38880470186 0x290c4a880b5006e 0x141c30c495d8556) (w 0x10fc21185590796 0xe543df83430fa6 0x22ec19587d7073a 0x27be2f088e10bbe))) (q (q (w 0x12bc24b84a90fb5 0xf1c4a24a3f82be 0x1f4c4e584230042 0x1efc2a9834308c6) (w 0x14041ce839513de 0x7ac0f6800d147e 0x213c45d8921115a 0x1eb42ef85e50bce)) (q (w 0x66c27587310fae 0x137c26a832b09ae 0x57c56d891e94f7 0x96c42781eb08de) (w 0x104c208889096c3 0x16a45b0863308c6 0x154c36682810aca 0xb1c16582770566))))) (q (q (q (q (w 0x66c4ae878114f6 0x137c27684d709aa 0x1d2c39887d70f5a 0x158a448c7d51286) (w 0xacc2aa83cb0a0e 0xcac4f7843f0846 0xdc0cb84dd0fa6 0x7ac0f787bf0336)) (q (w 0x28fc1c5839b072a 0x22b427e84ff1736 0x213c45d88e11242 0x177c2f085e50bce) (w 0x272c3e9495d8f5a 0x2d0419580b501a6 0x2d82605c7d509ba 0x7ac0bd85650b52))) (q (q (w 0x213c45d8c0b0336 0x302e13b87310fae 0x17d42aa83d108c5 0x6141cd814f1442) (w 0x1a245cd84fd09fe 0x1bbc60586330cca 0xacc15b82b50f02 0x257416382cb1602)) (q (w 0x1eb43ea89431122 0x1e643a587310fae 0x250c53d48918a7e 0x66c0f5825f058e) (w 0x213c3ea84df09ae 0x57c62b8be692bb 0x29ee57684a902a2 0x19c42f489430595)))) (q (q (q (w 0x257453d84af09fa 0x1f6c3ea874b109e 0xb1a4aec7670a72 0x1d9c4ae85df129e) (w 0x8e44ea494f8faa 0x1e043778c7112bb 0x253c15182ab056e 0x197a4a7c7670fba)) (q (w 0x22444a7465f81a6 0x224629f87990fba 0x25a44a7c2a313b5 0x1324015819b13ab) (w 0x51c3eb87ad1366 0x250c22f878109c2 0x66c6024a7b8faa 0x28fc55c81eb123e))) (q (q (w 0x61415182b3056a 0xb1c16584fd1736 0x17a446c88ad0cca 0x29ec32d86590d2a) (w 0x1f544a1845f0f02 0x1e6427087310fae 0x28fe448853f0e96 0x66c4eac94313a9)) (q (w 0x31dc264802b0f02 0x51c3eb87ad1366 0xad41654a7b89c2 0xb1c13c8943043e) (w 0x196c34a85e90cca 0x1d9c29c87d514f6 0x1d2c3cc8891147e 0x16a423742c78a7e))))))) (q (q (q (q (q (q (w 0x1f8a448c5650a7f 0x23407e42c7858e 0x2c2403c8aac947f 0x134c1c24a7b8466) (w 0xe7c354804d1226 0x197c3774c0b8716 0x10e421f844f0fa6 0xe1c02686a88cbf)) (q (w 0x2aa617c38b073e 0x61c13a8089011a 0x105410e8221030a 0x16043128c61096e) (w 0x19fc2d085b70c9e 0xc5422784471442 0x119c23284eb09da 0x161415582f509fe))) (q (q (w 0x22b42f289210bc6 0x1efa044cb010bce 0x1e02055c3951816 0x250c055808914f6) (w 0x247c23c816f0faa 0x173c3eb87ad0fc2 0x305a044c74b0fba 0x136c2a880ab8366)) (q (w 0x180c3df834310e6 0x13ac2048439088e 0x12bc258849509be 0x13fc23384650fa6) (w 0x1f5c3d6875305ea 0x22b42f289210fb6 0x1f544a18b010bce 0x1aa2110c7dd08ea)))) (q (q (q (w 0xe7c4f787bf0a2e 0x145e1c5839b072a 0x250c1558b010442 0x1efa110c7dd0faa) (w 0x10fc223865f0c06 0x1194258849509d6 0x1f5c3d6850109fe 0x22b428b85818fba)) (q (w 0xb2c2f285e71242 0x1e040db8c050546 0x1f6c3ea89430442 0x1f7447f808908ea) (w 0x11d43ed40898e96 0x1efa110c53918e2 0x136c19d83431532 0x181c2f5819b0346))) (q (q (w 0x142f888e303d6 0x137c2758315088e 0x13fc23384650fa6 0x1f5c3d6875305ea) (w 0x24843ee88ff109e 0x2c042f388ad0bca 0x9d20d1c7d51286 0x23405a87d31712)) (q (w 0x1c4408080ff1116 0xe0c01b804b134a 0x27bc3df86a9070a 0xe2c1cd8395073e) (w 0x164c1558b010346 0x250c48f87670112 0x68e3ee82210faa 0x288400285b70931))))) (q (q (q (q (w 0x13ac2768315088e 0x140427f846708ca 0x17942f38921115a 0x1efc18580248677) (w 0x10fc225865f0cfe 0x1f5c3d6846708ca 0x6ba28bc60b0fba 0x12645b081670002)) (q (w 0x16742b285b50b52 0x18e44908501030a 0xacc15a82770a2e 0xcec62f82cb059a) (w 0x213c39887d70f5a 0x1f544a1876711fe 0xdc4a8433b8f02 0x27bc26d83850336))) (q (q (w 0xe543df839b0716 0x19ac1c245178faa 0x2d43a4460b89b6 0x19ae19584d3053e) (w 0x213c28b82a30c16 0x1efc1c589431176 0x7ba28bc7d5072a 0xe142928037000a)) (q (w 0x137c26784fd0aaa 0x179447089210a2e 0x247c110884f0bc2 0x197c1ce839b0716) (w 0x1f843ea83950f7e 0x182c26889da899f 0x133c16582a30cd6 0xcec1c583950f7e)))) (q (q (q (w 0x1f544a181a30f02 0x22445d884f123e 0x68e3ee82210ece 0x1efc19dc34309b5) (w 0x111c0f586030336 0x12c424a84df09d6 0x13fc23287d3092e 0x1f5c3d6875305ea)) (q (w 0x24843ee88ff109e 0x2c042f388ad0bca 0x8dc0468274899f 0x7bc388815f0202) (w 0x1aa41c280370096 0xe541cf89ef0f7e 0x2c04267838b0736 0x22442785930556))) (q (q (w 0x1f544a187db0ece 0x1f7411081a308ea 0x24844568580899f 0x21c2268c5e50bce) (w 0xb3415182771086 0x19aa28bc2350596 0x137c30589ef0546 0x1efc32f84630496)) (q (w 0xe2c1cd839d072a 0x179c26888e1115a 0x133c3c085170bc2 0x11d43ed87d51286) (w 0x1eb404481a30a06 0x22ec47f884f0fae 0x1f8c3ee82210ece 0x2582044c2c70f32)))))) (q (q (q (w 0x250c3ea41a3878a 0x1f5222fc78108be 0x13240cd802b13aa 0x1f5c3d689b309c2) (w 0x22422f87e3028e 0x1192015c7990d2a 0x1b32044c4ff0aa6 0x1eb462f85f70822)) (q (w 0x1efc32f84630fae 0x2241cd839d072a 0x250c58082cb0f02 0x1e643ee87d50fc6) (w 0xac33286330bbe 0xacc15a821e8113 0x1f543f189430596 0x11dc24786650bbe))) (q (w 0xb1c0158089097e 0x124085402b8f32 0x87e1ad84f08113 0x2b1c256804d0605) (w 0x2c783f6 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,31738066279019207557824551),(3,1805979736741068806),(10,127242025229758921382625287),(11,1425454),(18,827043686533867342118183862342),(21,117655328178224),(43,240188176272918691969226989599),(44,12215115830),(45,111225787599529900205940815),(53,7674741838959682371724),(57,990895282853224588),(68,788217906391629969),(75,711616573571579927),(85,8670992133476010287275),(86,8597223194671707512982),(120,1058459725644046478),(122,309517654212968340240143351840),(124,113808983597131),(129,309519165923712737481087778833),(130,123615100291544634567647238),(145,10604380193),(149,14765744330),(163,14362107990),(167,14905419600110310195234),(176,963870386419318807),(178,11142297321521979711530),(179,10847144912192706764806),(185,73450729886136926427529384),(199,1094503917570736158),(201,8597119583838905966732),(203,1058466322915647630),(209,133605428519099),(212,17780452848009533727299891914971824134),(213,10994520702001000833034),(214,10994736874783114616842),(215,10994736881380184383498),(220,8707921672960638042284),(222,1053944579131490446),(228,212523165492200682788326650029407069528578917757329434),(264,2271877479334687806636249575604240),(267,11879694480),(268,34156139261147557071765518),(271,2515288693821595332952751874785324),(272,1058470721363820599),(273,1271288134118283426971757827006145081196797986),(274,1378164162030895155),(275,932347937874485393),(290,500184299868538469886584078382),(291,15637864614),(293,63140865383266934065693321275441217602),(332,846779546632380586),(355,69823804974933240582553745),(368,14794739153262386675778),(375,2028456387322359838346025126608906),(376,309514329630174497402702397472),(377,4612122915974116933661),(378,309519165813032273038830600224),(379,12027664488512367419398),(380,12027736550504451858438),(381,14430101705),(387,70730646931632093518160014),(391,133604757168309),(397,1058460275534569670),(398,8412710711340798976150),(400,8966167083895043580058),(401,13356040329),(402,1364608281359892494),(403,134156727763095),(404,133605831172283),(407,16376553698),(411,7343049349592778218679346689310730),(412,12175328513094859710474),(413,1062978719374237866),(420,579425459663930110099156361358),(426,1504253408134668358),(435,128105386918038),(468,14027440272),(469,12987016787981905813536),(471,2028466291749516060052333485178886),(472,37783211921949166198521888),(474,1522279351986061395),(475,11806479192865622130720),(489,96720780746995556891885600),(492,8523422700980246069390),(494,134706416476340),(503,1094503917571203273),(508,1026942225639629000),(528,8966176069101918019757),(536,544759813907237043329574289551),(555,14832844956),(556,12987016787981636993041),(564,2535581007247682056356713288040480),(566,127005942538415),(567,747804643539490373091471999016),(568,194621209362531),(569,34458075451054643992690728),(571,15705358563),(572,16242229475),(573,16242262243),(585,128108608282799),(588,747805852612901954708832616486),(590,12322888955985366671374),(593,127008760996006),(603,1621353597059530792),(606,128108541313192),(610,8523359633540884643894),(620,8670987641972487217325),(631,2271899778577775247328590166507581),(633,8117274542246028476477),(634,15906472108),(647,127008761110703),(660,1675403390463148084),(663,8929151952371149840465),(670,1751962934055714870),(671,963208628226785770182269026344),(674,101167352037527),(686,1751936541212622854),(687,1860046026913366058),(688,1769950939722104838),(689,35365286459720864111280180),(690,14315123789751604543522),(691,1823994135250550790),(692,1842008533760032774),(693,15089887040847405711394),(694,3023169),(695,3514655),(696,3547451),(697,309519165923766794971811274812),(698,14499591230488700059682),(700,3219725),(701,3481873),(702,3547409),(703,289712427268365146958739079202),(706,3449113),(707,3547417),(709,3318043),(711,3416349),(712,3514653),(713,3383583),(716,963869287847886934),(717,3547423),(718,14647165183078376472610),(719,14794739135668052885538),(720,14499591248083033849922),(721,1801502529956790326),(722,1765473732937826358),(723,133606032556210),(724,3186983),(726,124825538748690652589318155),(727,3350823),(728,3186987),(729,3219755),(732,3350827),(733,1860013037537509390),(735,3481903),(737,34155991687194967395319822),(738,127008090284239),(739,264949393987766175309473579014),(741,3383607),(742,3547447),(743,3383611),(744,18136064235226508149735462),(747,37783211994004011390222362),(749,3350845),(750,118761685926071),(756,3547457),(757,3187015),(758,427435032919996547369821147523202693955643),(759,1837531326975754294),(760,14647165200672710262850),(761,3219811),(762,14942313105852063088706),(763,15052993570294320398402),(764,3219787),(766,3285319),(768,291302477584231965642934744574133545697329),(769,454634856505781752285016908601761049657410),(770,11585118278274758623261),(772,11806208973589243494429),(774,309519165923762285324668370958),(776,3481935),(777,3514703),(780,34458075595187426402336840),(783,3383639),(787,2842945),(788,27808651527870649867649046),(790,3514715),(792,126457998663854),(795,133605830910133),(797,3023201),(798,1053945129088696474),(800,133605160050871),(801,128657021952174),(804,3383655),(809,37783101309053563100954672),(810,3416427),(811,3481963),(817,109411771653769707727052827),(822,34156139261156903793066016),(826,133605831139541),(828,1382641371768242182),(829,282270278225572919239466106886),(830,101167351906343),(831,123315045737123898500644930),(832,133605831188693),(833,133605831123122),(834,24181431311140196295327758),(835,23879015370781403396653070),(837,127008761110697),(838,87971601694747),(842,3383659),(846,8966153550553756844182),(864,133605160050838),(881,127008023109787),(898,12349530278),(914,133605361270971),(929,8671005660219488985293),(935,127008761307337),(936,1589806406348177440),(937,309514329630138468605683433504),(938,133603213525146),(939,1026942225236975816),(940,34156139369260888915304480),(942,100067437764751),(1045,1094495120471548102),(1046,13429788191944845393964),(1047,95667176218673),(1048,12322934001327489499206),(1049,125359158403281),(1050,113813011112078),(1051,11142049619144025038865),(1052,2629919),(1053,1445673074652561430),(1054,12802603372845937917984),(1055,1292568831210160160),(1056,10551947470165694996502),(1057,103366643826839),(1058,1067478470241165512),(1059,13355924648406880313355),(1060,1292568830941724704),(1061,837722313356206107),(1062,1094503917638443206),(1063,3383599),(1064,12986944725439260139551),(1065,8486484160886587252763),(1066,2892063),(1067,1589788262728384526),(1068,1035907085978312785),(1069,711647912471961630),(1070,8486326530506415726742),(1071,1445681871819456550),(1072,1058466873409683663),(1073,100617260548153),(1074,1026940026280878283),(1075,8412692695292820635790),(1076,1058448728581857422),(1077,1026937277300465809),(1078,1035945575932575886),(1079,1058448728514674830),(1080,1094477526137757846),(1082,309519165923712734181814820878),(1083,11806425149669892284448),(1084,981870488190722141),(1085,2482463),(1086,702623118883528763),(1087,981834202628743191),(1088,11806479192865420779552),(1089,101167351095319),(1090,126456320155706),(1091,12987016787981636935697),(1092,120960977617055),(1093,10551947470165694996494),(1094,86441775180659589822799886),(1095,11142315338119512449038),(1096,411078048925814595148352666896638757109794),(1097,968374535870169230),(1098,11806479192865622130736),(1099,10551974489564368805902),(1100,2629947),(1101,7490080713748104462364),(1102,1445681871819423758),(1103,14508844000472858901004302),(1104,1044962122311065775),(1105,19647258394216945615552526),(1106,3121505),(1107,1715924790516776992),(1108,3691638735738239548982752413351968),(1109,133605831172279),(1110,3514721),(1111,2892097),(1112,1445708812874547232),(1113,24181431311148993462222862),(1114,24181431293134594952708110),(1115,1292586425543950368),(1116,3121473),(1117,3383643),(1118,2892123),(1119,2842939),(1120,3416379),(1121,2580767),(1122,86322065391674),(1123,3121499),(1124,134156727582907),(1125,1040449725382910154),(1126,29319845722916825407553568),(1127,8043496567099238236206),(1128,1414228693312036890),(1129,126456253759655),(1130,14362787904),(1131,117659959279646),(1132,3547439),(1133,14362787964),(1134,1040432131183337622),(1135,2892119),(1136,3416445),(1137,14315123807345938333762),(1138,98967590600828),(1139,16309330098),(1140,1589797059895312398),(1141,1589797059895279630),(1142,120411020517526),(1143,1062978718233223343),(1144,932341340804694166),(1145,16242098240),(1146,12214599767),(1147,1094504467595583658),(1148,19647258394225192422604814),(1149,120410952958111),(1150,120408805474463),(1151,3383631),(1152,29319698112943136232964110),(1153,1589814654229069838),(1154,532377691032703401500782886926),(1155,3416411),(1156,1094503917571162290),(1157,968388282987126926),(1158,2744607),(1159,24181431293125797785813006),(1160,1044962120432017583),(1161,1040432130981970062),(1162,85766269542459),(1163,8929061886975671803965),(1164,133605428519069),(1165,19647110820264355939139598),(1166,16309330130),(1167,16242098279),(1168,3481969),(1169,1914091971019407408),(1170,14631010397),(1171,129206173802669),(1172,19647110820272602746191886),(1173,8634058125027915120782),(1174,1053962173465280654),(1175,34156139382775536758947882),(1176,2974017),(1177,1053962723422486682),(1178,8080642281020750913695),(1179,103366643867802),(1180,716158662750642318),(1181,3121515),(1182,87971601817750),(1183,102816753819802),(1184,19647258443769736931311642),(1185,963823652343128097),(1186,247613398103517356855681695750),(1187,247607957051759260403119505414),(1188,2332724719933924086383570313297926),(1189,102816283836477),(1190,11142315338119445266446),(1191,12550750269),(1192,19647258394225192691040270),(1193,103366643851421),(1194,121510196510876),(1195,1445688469694529562),(1196,6863008486290155315225),(1197,129207784259693),(1198,133603280773277),(1199,100062001111097),(1200,120960977617083),(1201,103915594293390),(1202,96218677321870),(1203,13355929156954310008879),(1204,1393950400318465135298120220238428231199621130),(1205,7416487435123968778406),(1206,95667175825457),(1207,79169199677487),(1208,14020088508102268911676),(1209,1589832797848731696),(1210,1035946125889749142),(1211,1094495120404332698),(1212,13577366650333239574576),(1213,1040449725315760270),(1214,702630265642000443),(1215,8412710711340798935190),(1216,936862535503962271),(1217,120410952949902),(1218,837728358858350635),(1219,34155991763778151360233489),(1220,702614872478982169),(1221,1035928531555958934),(1222,16616688732438838669006218255830958086),(1223,1094477526070509718),(1224,1094477526070542490),(1225,119311374598343),(1226,986402131606118542),(1227,1094495120471548054),(1228,1292583126337929242),(1229,1094498968963555482),(1230,6715263390866586460175),(1231,120410617782426),(1232,10551929440923711389721),(1233,1094498968359362743),(1235,27808651491856696322809878),(1236,8966104026902922150090),(1237,1292566082363932698),(1238,8634067138824709456076),(1239,11806479192865420607517),(1240,34155733486843123370377230),(1241,13356005721448725102666),(1242,12986944727638752886807),(1243,1094503917571096746),(1244,104576695564619044209549341),(1245,134702725243050),(1246,1292586425275514912),(1247,29319698112917294823981070),(1248,10551803340134145040406),(1249,133603280773274),(1250,68916704768358342830153928),(1251,1040428282691272873),(1252,1040449725517127830),(1253,12765709902292852490266),(1254,1562802403186245664),(1255,29319845736440270149648410),(1256,1099011914909311159),(1257,8377170021389043374715695199281226),(1259,100616052662426),(1260,8670996651920655474888),(1261,12617998506),(1262,1589814654229102662),(1263,29319698112943136233275424),(1264,133605830877365),(1265,29319698112917294823981078),(1266,13577312604388730871887),(1267,7160225445169943149278860122120266),(1268,130306826453197),(1269,1873550777474809888),(1270,1058470170803519662),(1272,1562782060006162458),(1273,133605831123154),(1274,101167352037427),(1275,2974049),(1276,114859759342597481028821024),(1277,309517654397557380915957006361),(1278,34156139337730741036646417),(1279,100616455323807),(1280,1589788262728417302),(1281,118761685926067),(1282,37782510927659966457446429),(1283,8296213655892576140887563882840074),(1284,34155991763778153507848224),(1285,123617277192009961460531234),(1286,8486475169637500305608),(1287,134155989614649),(1288,1630397080600928354),(1289,1589788262728417294),(1290,8560329705974331457736),(1291,118209849516210),(1292,13577312604388260962352),(1293,1053910488633172043),(1294,1562802403186180128),(1295,116010826260658),(1296,122408351372412926619615298),(1297,1094492921045336214),(1298,10551893412126692425745),(1299,118211594469559),(1300,11584965138294637936671),(1301,12765561280206010277917),(1302,133604757135541),(1303,12765561280205473407007),(1304,117269494144196338226946082),(1305,133604757119154),(1306,29319845686895725909377038),(1307,240188175867049786649616834577),(1308,3579082724901046706193),(1309,29319698112943135964528654),(1310,8707921672962785788108),(1311,1288112508703596570),(1312,1040450275608510671),(1313,37781330205425513064038426),(1314,1418702609883824188),(1315,11806208971389683367961),(1316,13423141001),(1317,13577366650333038387277),(1318,4612172457219889520669),(1319,15680295474736128606282),(1320,133597307232307),(1321,14564376781),(1322,8412701700842472407194),(1323,7708172377343631389729685710012442),(1324,1950076232918024206),(1325,127006881423399),(1326,34155069322960886986653713),(1327,133603012305055),(1328,100615380738099),(1329,16242229430),(1330,1878069771875614780),(1331,101167352135835),(1332,4612208486017445355549),(1333,932341891634380945),(1334,129207784661199),(1335,60147454136610015368790030),(1336,1292568831210225696),(1337,19647258430245742634549270),(1338,927841585306673206),(1339,129207784677578),(1340,1855536378965327904),(1342,118761685827607),(1343,259998239548057189669654773800),(1344,1094478076094898330),(1345,1094495670428696791),(1346,1878069771875745852),(1347,13577366650333239771216),(1348,4612203982417885093917),(1349,128649974718551),(1350,120960976511003),(1351,8412701696994047139994),(1352,118761685434451),(1353,34155991687204313848217632),(1354,12765709898993713274909),(1355,12766097217358431739983),(1356,827042477460455760500823244872),(1357,1932097572630626384),(1358,34458075464566542386429992),(1359,2744641),(1360,11806353092076122865689),(1361,14020088509751939129436),(1362,118761684885575),(1363,1044962122311327951),(1364,14497276102),(1365,1558361475721682970),(1366,1058448728716075162),(1367,127008761372873),(1368,129207382008015),(1369,123616834470152191827386402),(1370,1094504467595583690),(1371,12987070831177098764368),(1372,259998239548003133278107533346),(1373,1715924790516842528),(1374,37783211944482009621430304),(1375,1445708812874612768),(1376,10551929453568162258958),(1377,819708464737247286),(1378,871610736541905742518072639502),(1380,130567567578587403869487118),(1381,73450951463264434129682638),(1382,29319845686869884500394006),(1383,122407096840658888262115334),(1384,101167351980187),(1385,12349530267),(1386,777500098112323837167787278395),(1387,13577366650333038239821),(1388,6715317473095985897526),(1389,1094477526137757862),(1390,14020088505352482938909),(1391,11806208973589042167833),(1392,1026942225773822109),(1393,122105197422654854925770786),(1394,2150183021712667094620374800023562),(1395,102816485294234),(1396,2028384577127457100133599765872650),(1397,37782916796570231252451357),(1398,8560329705972183711912),(1399,819754099772031030),(1400,127006881423459),(1401,127008023060630),(1402,125358889951436),(1403,117659958239255),(1404,1058449279075868826),(1405,124807925784691),(1406,120960977617053),(1407,309520072655047510439846445088),(1408,11806479192865622065184),(1409,1328598176239796230),(1410,11621863147636018077725),(1411,1044962122311000233),(1412,102816619479190),(1413,118210050842790),(1414,13355969693751284949066),(1415,936862535235526815),(1416,29319845736440270149992480),(1417,8670987648019868508330),(1418,8670987648019868377263),(1419,10551947455322220896270),(1420,8523422699330979070151),(1421,1360178899908419598),(1422,69823878784448976383066262),(1423,19647258443765338347929626),(1424,103915862761628),(1425,1035948325248549014),(1426,1094498968963571890),(1427,2028404386888390116774549011906566),(1428,1040432681274695830),(1429,1040455772025569454),(1430,981838051121045537),(1431,118210050654367),(1432,1040455773166624934),(1433,8523422700980582056135),(1434,8523413693780991590574),(1435,6862837375892594237487),(1436,125908511481958),(1437,96718234826095207838384153),(1438,1044962121573064870),(1439,128107534688406),(1440,1058470169796755610),(1441,57124143269719434202447886),(1442,120410684514446),(1443,100615985512590),(1444,16376553623),(1445,129207784546474),(1446,15435751488),(1447,15436791872),(1448,12214657088),(1449,15436529728),(1450,126457663111246),(1451,15436529760),(1452,13577312602188029493265),(1453,15436529776),(1454,34155733468823776722681870),(1455,702630267789516861),(1457,15436791990),(1458,871575681013834596459400069199),(1459,7600896314770914394139),(1460,837756402579406875),(1461,12987070831177165439005),(1462,160949132097932079029763121166),(1463,119861130215514),(1464,15436791920),(1465,12214829159),(1466,15436529788),(1467,126456052301854),(1468,12322934001327489499150),(1469,927803650880184367),(1470,927828388952268815),(1471,103366643802285),(1472,133048558100567),(1473,8412557569709665771688),(1474,6899893027719043416128),(1475,98967590600768),(1477,1040455773099507878),(1478,1094503917638443174),(1479,102816753819818),(1480,1058472916629209118),(1481,837765749569536142),(1482,113256207884305),(1483,119857237205085),(1484,1860030631871332366),(1485,111234162421339913628229664),(1486,12322906976431257542726),(1487,12322906976431257542670),(1488,118208238706845),(1489,1094501167718318230),(1490,1040455773166624953),(1491,564566853982301698837080866956),(1492,7600842272125008134288),(1493,846779545021571226),(1494,127008760971369),(1495,837768498281513018),(1496,8633787863964255625246),(1497,819741997962567710),(1498,100066162270238),(1499,133053122068510),(1500,711622071800832030),(1501,117658348216350),(1502,1058432781501906974),(1503,126454441336862),(1504,12765628834750780792858),(1505,990912328639144093),(1506,13355929156955920621615),(1507,8043492053604476100638),(1508,711654509541335070),(1509,968376736504078478),(1510,115459191160925),(1511,129758144315435),(1512,7600878243190485016591),(1513,12987016787981637378080),(1514,73450914556265487358607560),(1515,37782916841612276182507549),(1516,1035946125620854867),(1517,851281496925184150),(1518,309519165923789313519502458912),(1519,100616052662429),(1520,133602945056927),(1521,13356005721448725102634),(1522,927820695659610193),(1523,129207784276138),(1524,932346290217803935),(1525,309519165923789311318398599185),(1526,12765628834200420999194),(1527,13355924648408021327914),(1528,1058442681200779430),(1529,62871780364736984255660168),(1530,73450729886136926427553966),(1531,124806650757288),(1532,8412557571359201657000),(1533,120410080772283),(1534,1099011914909573335),(1535,123615100178952994213257226),(1536,990912328102273181),(1537,68915671624569631903293594),(1538,1094478076094898346),(1539,18777373889419200718953653516160606242),(1540,1058470169125691562),(1542,1040432681274720431),(1543,69823878640316744065187990),(1544,117658348314654),(1545,1040418382992457758),(1546,8523364137141049614495),(1547,124806986391724),(1548,10551929462364255281166),(1549,927840490828922958),(1550,126458467868762),(1551,86446239585456102966550542),(1552,126456320385082),(1553,981897975645864011),(1554,128658296430698),(1555,819754099772031091),(1556,96768768655403),(1557,8929151935873978343439),(1558,225322920576877649162462814222),(1559,529900906031006659969305722961),(1560,15435489304),(1561,126458467663927),(1562,15436529779),(1563,119858982183002),(1564,12214755424),(1565,6862891406993494630427),(1566,963872585442344983),(1567,98967590600800),(1568,1035926881885814886),(1570,225322920576877649162462814225),(1571,117661569540174),(1572,8966144560948835467414),(1573,279803768724178316658479456278),(1574,12322780866295170981919),(1575,411077715929231053555777641852316439298054),(1576,8966176086144348250290),(1577,1094498966815842487),(1578,133604757151922),(1580,11806425149670160719904),(1581,52780920479775),(1582,11806208974138932191257),(1584,777516413555760094553181634604),(1585,134156727550135),(1586,15906209933),(1587,197919140020263),(1588,927794302950825999),(1589,23878056036510077672480790),(1590,6442721311),(1591,19647110815760756311769105),(1592,16242098231),(1593,95667175694383),(1594,11806970107764993884208),(1595,109412398870107956040917039),(1596,1099011913835569335),(1597,14497276083),(1598,27808651491857247890653210),(1600,129207784399023),(1601,133605830910135),(1603,581900130668954163450116677718)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2539082,get4 s2539082 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2539082 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x148c2968c870aad 0x5bc3b38c71065e 0x23843f182c702d6 0x305c4fa445f8bc2) (w 0x7dc0cd81b30516 0x117c110876702de 0x1bba22fc5df0b9e 0x10fc22787d31232)) (q (w 0x13dc23244cf8872 0x1a2426784d18ab6 0x31842ea85cf115a 0x97413c859d0b6a) (w 0xb1c0b7876718e2 0x82c0ff87310fae 0x250c10786a9041a 0xaac103874b0faa))) (q (q (w 0x88426244f18fc6 0x117c164827709e2 0x1f7410786a903fe 0x81c3a587d51286) (w 0x1f8c3cc82ab0056 0x137c267855a88bf 0x173c47085ed09ae 0x1f8c3ea85df0bc2)) (q (w 0x8dc50f8520898b 0x250c26282c904ee 0x13163f182ab0faa 0x2ae0fb80ab0e09) (w 0x179c47088ad09a1 0x148c63144d18bc2 0xbb424f44f18ab2 0x11943df84f9185e)))) (q (q (q (w 0x1a4432488ad0756 0xb2413b84f10d12 0x2ac0af84cf09a2 0x14e448f8767098a) (w 0x51c155845f0fb6 0x250c3f187dd03fe 0xac103874b0faa 0x2d450940ab8f32)) (q (w 0xe54267875508ca 0x5bc3df871108f2 0x1d9c01b804d0092 0x6dc11081f703f2) (w 0x250c05587811902 0x1d2c0ff87d50fc6 0xac10786a9040e 0x29fa055c7dd0f32))) (q (q (w 0x22b422584471736 0x17942f384d11242 0xaac29a82c90c02 0x1f8c3b3894309c2) (w 0x123c163816f0faa 0x8340ff87d70f5a 0x83c35482070e96 0x51e05587990056)) (q (w 0xaac16484cf09a1 0x8863ea87e31286 0xac0a387db123e 0x14a457f41478f32) (w 0xb7e33b82df062a 0x18045598ab909f2 0x1d9c270853504f2 0xb1c0b787d50fc6))))) (q (q (q (q (w 0x7fc39887d7091e 0x81c3a5820d0416 0xb04055820f0d52 0x117e3cc802b058a) (w 0x13e426788a712e1 0x14c43ea87e30c02 0xb1422f87db123e 0x1e6401581470582)) (q (w 0x88401541478156 0x12fc0a3847b0f32 0xb7c55c42218156 0x11b43b382791566) (w 0xb14270860109f2 0x1f543f182770582 0x11dc281848f0442 0x1cc43eb814708f6))) (q (q (w 0x81c3a5820d0416 0x2ac25f87990056 0x6c40408754828f 0x18dc11c85990a42) (w 0x5ac0b7876718e2 0x320c3b34221858e 0x8843ed8539123e 0xa7406786ee8443)) (q (w 0x229a160c2a3056e 0xb04300897109f2 0x1f543f18943099e 0x88423d82390a06) (w 0x81c3a5820f0d52 0x12fc01581ff0f32 0xae0a387810156 0xbe2055c43f08c9)))) (q (q (q (w 0x17820a3c5690bfe 0x2a342664221950a 0xb062e78695051e 0x1572015c02b0fbd) (w 0x5ac25142c5817e 0x260216fc475058f 0x83c5ac445f8716 0x13160ff81f88947)) (q (w 0x133e2ad84c3084d 0x1346470890714ad 0x2aa278c6330755 0xc444a240ab873e) (w 0xd6400e83d70016 0x3f423184650ab2 0x1a2407180e101fe 0x173c2c8856f115a))) (q (q (w 0x2dc227828d0baa 0x10fc566401d8562 0xe6c60343598186 0x145e2208a2a89f3) (w 0xa320d4c1a10351 0xa2a2c0c2c904ba 0x213c2e781eb04c6 0x97412f85d084c7)) (q (w 0xaac13185df112a 0x164621f855884c7 0x1666021803f0acd 0x13fc27e8313096d) (w 0x7b22e8c1c7039a 0x30c26845ed90f6 0x17fe06188d1087e 0x1052170c2e10b45)))))) (q (q (q (q (q (w 0x136a20ac5a10c4a 0x132a0eec1d103ba 0x69427085ad12d2 0x81c16585df0d2a) (w 0x69414545ad8556 0x182e54e828a8c03 0x2282312c08d1081 0x1514594465f895e)) (q (w 0x2104441828c8a8b 0xb2c2ef85930b9e 0xe54280466b8186 0x93c129826e8cef) (w 0x1aa6023888a849f 0x259a3a4c44509a1 0x5a4382474b8662 0x1efe24884fc8ecf))) (q (q (w 0x7b23ebc49703dd 0x19e41124873807a 0xaec15e8aee8cf3 0x215e42b84669107) (w 0xafa453c2ed0955 0x250e14e82a103a6 0x7c24b3c39b0ac5 0x5a4b4c10110f6)) (q (w 0x57c0f4898183f6 0x19e20f4c1ff006e 0x102453c4679828a 0x118c1f88a00934b) (w 0xfb431449d5939e 0xdf24eac9d507d2 0x18cc2cd88ff1832 0xfac48749ef8c7e)))) (q (q (q (w 0x243e4f7846707da 0x1ad24f7c2b70dd9 0x27d65ca86a7072a 0x2b3a500c4bb0955) (w 0x14ec3ba4a138086 0x295e29d86c29457 0x6c453cc21303f1 0x29fe5e8870694f7)) (q (w 0x25a542c15f114d 0x40204bc3e715ee 0x2b1e0498a8d808e 0x2bbe10a816903f5) (w 0x13f24ecc9d909a9 0x24744084aff8ada 0x2e26408815c96c3 0x1a8a50cc2071431))) (q (q (w 0xeaa5cac797007a 0x27925e8ca190c76 0xeaa603c3ab0c76 0x272a4b9c39512e6) (w 0x10fc3554c0b8662 0x2f1c3914c198d72 0x1bf415b8826978f 0x1bf405c87ee985f)) (q (w 0xeac45788769887 0x113422485f698af 0x317e21c84648893 0x2752630c59b162d) (w 0x14cc37f49d58186 0x57c13b827298ff 0x321e0f782cd190b 0x13ba644c16d15b5))))) (q (q (q (q (w 0x13be2aa855906ae 0x30ba645c2b30cf1 0x2752646c2c910ee 0xa419c4c8f887e) (w 0x97c1308c6a8673 0x177c13385ba9923 0x27e2c1809e8b77 0x164c46085df0b01)) (q (w 0xcc40d745818b2a 0x189e31384228b07 0x2ef629c85351779 0x252621389490849) (w 0x324e3e584e10f99 0x206a64ac53b0ddd 0x1f6e48f87db0a66 0x1fb263fcc7f0ddd))) (q (q (w 0x28a264bc823087e 0x231c2aa4a29834a 0x326e0e8815c9933 0x18ba64ec0b701fd) (w 0x2e452e4c6198c2 0x22dc58b4a5d8662 0x69440f4c9f8882 0x31844dc4ca18f1e)) (q (w 0x1dfc023870898c3 0x2cde59b878e9947 0x6e2652cbbd0e0d 0x137c10c4ca78916) (w 0x1a244b842198336 0x1b6409a87a49953 0x49408f86c69957 0x2ee60928bb8995b)))) (q (q (q (w 0x1aea618cc310d85 0x2f265e4811f0232 0x1f3a657c80d02b9 0x572658c7c90a62) (w 0x14c43d04cb38fd2 0x26dc0eb8ab4996b 0x1bb422787d0996f 0x209c22786fc9973)) (q (w 0x1b7420787e29977 0x1f4c29b87ea997b 0x1f8c29b881c8fa7 0x1f0401e86aa997f) (w 0x330e64987d09983 0x331636c81290df9 0x331e3e88c930ab5 0x101a664c079086d))) (q (q (w 0x30c3f94ccb894a 0x2d44f14ccd8f26 0x2d760238b5c999f 0x33463c981a51045) (w 0x215e023839510ad 0x2094669c5311031 0x18cc1cb8b9899ab 0x335e18084049733)) (q (w 0x219a66cc5311039 0xfec4c94cdb8602 0x1b9c05c878287f7 0x23fc24e81ee9327) (w 0x1276338866511b2 0x25e25acc20916b2 0x8244c34cdd873e 0x270442086f0930f))))))) (q (q (q (q (q (q (w 0x5b40ca84a89383 0xc9619281ec8953 0x1f7266fc6f702b9 0x1f7a670c8170a6e) (w 0x1bf2671c6d9081e 0x1fba672c699073e 0x2a2c3ee4ce792e2 0x1be429b86ee99d3)) (q (w 0x1b14207878099d7 0x33b62708aea8f03 0x33be35d840f0ddd 0x152582cb050c09) (w 0x29c084810d0dc6 0x30ae61586b680ab 0x31ca0f0c1e118c9 0x12241904c6583ca))) (q (q (w 0x254e15d89528643 0x210a04bc25b012d 0x8e4628484380f6 0x2f6e1298bda98a3) (w 0x2ba255cc4811571 0x120c10f4ae98286 0x31be0908c6e843f 0x7208ac11514b9)) (q (w 0x52c2e8401d8232 0x5160a2898c8ba3 0x28124c6c4750a35 0x46464f4a05825e) (w 0x31ce1cb837a94bb 0x25d20ebc1d702b9 0x1fea64fc2710106 0x8243594cf189c2)))) (q (q (q (w 0x1bf2679c1a51942 0x21d267ac71f0226 0x11b400b48758732 0x33e621f846299ef) (w 0x1bca67accf50db1 0xbb453e41138226 0x33ee1cf8c1894fb 0x21d267ec3b91419)) (q (w 0xefc21748758412 0xac405b828c99ff 0x2a462048a909a03 0x11cc23f84831789) (w 0x7c40e3823f02f2 0x6944478a29051e 0x165c46086550b7e 0x2f020bcc0c30b2a))) (q (q (w 0x2f422083ab117a 0x11c0bc86a8847f 0x28a61198a1688ff 0x23b25e2c237142d) (w 0x2ee438548ed814a 0x4cc3514d03995a 0x1b407480689a0b 0x1dec09a86c480d3)) (q (w 0x341e09c89d681d3 0x342611980a51315 0x1642685c8ad17a5 0x9d255dc43f1576) (w 0xe545ce4d0d8106 0x8cc42e8b089a1f 0x3446024813e90bb 0xa8414e819b1685))))) (q (q (q (q (w 0x217e42f82ca9687 0x1b1a689c56d10ed 0xd0c4f64d059a0a 0x345e11982a09a2b) (w 0x34663cb81250e1d 0x346e3d081250e35 0x22d624a84971169 0x34460848d11021d)) (q (w 0x148250fc083143d 0x1a5a68ec07f0102 0x115268fc137026a 0x4943cf4d218d02) (w 0xaac2ff4d238e32 0x2946244d259182 0xb24530828c9a4f 0x1b2a530c5e70baa))) (q (q (w 0x6445c14d29823a 0x329a695c1fb03fa 0x1482653c48702b2 0x10ba696c2370786) (w 0x2945914d2f87ee 0x34c62b8828e9647 0x227643b82071139 0x13f24b0c3c112c1)) (q (w 0x34043bf4d33840e 0x30a2680c70f0dda 0x25c0b04c2983fe 0x58626081ea812f) (w 0x26b2260c03d10e9 0x1b0243ac2e70776 0x4c436c4d358146 0x83c3294d378d6a)))) (q (q (q (w 0x1b40ed80349a73 0xadc4b8403580ce 0x2cce599882a80db 0x1adc41081030f21) (w 0x34f610786a09a77 0x5a69fc0b50519 0x2f043f94d419226 0x1e2a6a1c8230fa2)) (q (w 0x1fb26a2c75f0a72 0x6944594ce799ce 0x10946734d478662 0x352647089071a86) (w 0x121430d817f0b3d 0xed458089f90382 0x186e16485590796 0x1e5c3d484e117ad))) (q (q (w 0x1e94374879b0f46 0x352e04886dc97af 0x1e826a6c0c30849 0xc142024d4f8a72) (w 0x30cc3b44d51814e 0x354e0d282629867 0x35563b98539102d 0x1e8a68ccd190f85)) (q (w 0x34e26abc7fb024a 0x1fec35682ab17ca 0x11ca69cc79d0ffa 0x5fc105823d04c2) (w 0x2c041648841051a 0x1a4c2f4859b0ae2 0x1e5c06182ab198e 0x1c3c3e287cd0f82)))))) (q (q (q (q (q (w 0x28bc46389709ab3 0x1fec61187150556 0x356e3ce87fd0fca 0x1b726abcd570e39) (w 0x357e3918d5d823e 0xeda6b0c8bb1781 0xac463e4d639172 0x35961988c7d817a)) (q (w 0x2d4a6b3c1350d95 0x1e6a6b4cc31026a 0x359c2314b2d965a 0xaac6638691115a) (w 0xe542344d678f2e 0x15fa6b5c2f10f4a 0x1cec40583cb09d2 0x25c42c8855b02fe))) (q (q (w 0xf2e15589f9076e 0x1e944b884e10cc5 0xcc42118d6b0796 0x22ec31f85e91782) (w 0x18d447086330d2a 0xaac67343cb88c6 0x2a6c3484d6b8f36 0x1fbc6b583951537)) (q (w 0x291e1078a469adb 0x35663e88d191ab1 0xaac30dc61b051d 0x1ce43d180c31a9a) (w 0x22ec47083cb0e3a 0x18cc31a85e90ae2 0x25c26b7c4630c7e 0x49438f83951536)))) (q (q (q (w 0xe5402b4a9b8556 0xcc454d87a50e16 0x15e6b68d6f1aae 0x2f02542ca8503dd) (w 0x1a5445d83310cc6 0x3174048883a8cc7 0x2a6e46884d09077 0x355e17182e508a9)) (q (w 0x35be34f85390d61 0x18042668a510845 0x22ec2e78331034a 0x2e642324a518d2a) (w 0x35c61cb803d1733 0x347c36881310d59 0xedc2b8860a9a3f 0xdac6904d738bd2))) (q (q (w 0x147a565cacb08ea 0xf6c1f2857111a2 0xdac2ad84550d26 0x2a6a468c43909be) (w 0x2a6e2ef85e10b9e 0x1aa2690c277076d 0x35d600b85df0b26 0x22661468899076d)) (q (w 0x27c606189f11a99 0x1ff26bbc5390ed1 0xbb45ce4d799956 0xeb434483ff11fe) (w 0x15ce1ca857312e2 0x1a226bdc6350755 0x2ae26bec97114a2 0x186c6a44d7f862a))))) (q (q (q (q (w 0xeac31f86350ae2 0x186230dc3ab114a 0x108c2328d498722 0x177c2f388bb115a) (w 0x27e40bf857e9b03 0xf446c083b71602 0x139c27483310796 0x35221e8c55b0ab2)) (q (w 0x11941e3c3c7071a 0x1a4445d88ad0846 0xcc41e583d10d12 0x16c0c18d7e87a3) (w 0x18cc332897908c2 0x1e742708663072a 0x1cac3cb87a50f46 0x60e15582ad055e))) (q (q (w 0x202c38f812507a1 0x15cc3d285030e76 0x2a6c30d42ad87ce 0x1e8c38e80c3024a) (w 0xabe2818739103e 0x131c02d82ed15e1 0x23fc34a8921173a 0x13841ca86890d1e)) (q (w 0xaba02dc33112e2 0x356c6ac82ad855a 0x123c56581831a6a 0xf46281843907ce) (w 0x139e2708c991781 0x1b2a2b9c20f0d61 0xedc42084630152 0x349454d85950c6a)))) (q (q (q (w 0x1c3c68c82ab0186 0x186e21c87c30f2e 0xab61f382ad1ab5 0x1d4c31f820d1ae5) (w 0x1d4c10583950756 0x1c545de83951a06 0x66c4f8871f0e2e 0x11541b5835f09b6)) (q (w 0xab450683ad07b6 0x355c1e885030872 0x2f02156cd350c36 0x27c2331c971118e) (w 0x28341d68757179e 0x30c4688663055e 0x1e7c3d2870b0f3a 0xf4421c83e7055a))) (q (q (w 0xab669a861b1aae 0x22ec3198cad0755 0x1e7450683ad1a9a 0xab415587a50e16) (w 0xf446ab8d350c36 0x34c434942ad8872 0xf4646085fe855f 0x2ec438f45ff8b2a)) (q (w 0x1a3e02380168c37 0x1a444568b2d0755 0x10e43f28acb1ad6 0x1ce615687ef0f82) (w 0x8341058bcf0c15 0x238458083b71ad6 0x18d429c85e90ae2 0x1fbc3f384650c7e)))))))) (q (q (q (q (q (q (q (w 0xdac596879b0556 0x28341ed875708aa 0x1fac3f485030872 0x1f941ca8d570e72) (w 0xab615687ef0f82 0x1ce640e8d5116e5 0x18cc1d58d351abd 0x2b2c411833113a6)) (q (w 0x209c3f984391002 0xeaa463c2ad0fa2 0x353445d86331aba 0x28341d687390e46) (w 0x10e44638d571002 0xab43e888270fe6 0x15e02b8d5a855b 0x1ff239ccd670f85))) (q (q (w 0x35f43fd48c799e2 0x32a465548d18ffa 0x274e28183cb14a2 0x1e8c10381350ea5) (w 0x274c40f86d7072a 0x1f92468c18311a2 0x12434649d39ada 0x34e43fd86630272)) (q (w 0x16c655468d8ffa 0x9f455049f18796 0x118431f85e90f46 0x27c440f86d7072a) (w 0x153460a80590d1a 0x274c0c188d1002e 0x123c565873900ae 0x1024281843907ce)))) (q (q (q (w 0x27aa0c1c2ad08ae 0x23463878d191a4a 0x87421188bf0c01 0x148c28d851d075a) (w 0xcc452886890ab2 0x14763ce87fb0556 0x1474155868d002d 0x34b46b4451d8f3a)) (q (w 0xf2c6968d548c03 0x102428184390c02 0x1ce422b851d08ee 0xab4204818308ee) (w 0x10e439c89d30872 0x1e5a1e5c2ad0812 0x15c3e187c111a2 0x140c21c83e70796))) (q (q (w 0x16202bc2ad0812 0x15342a0853918c6 0x97430543cb8ff2 0x5fc0e58bcf0516) (w 0x15c447083b70ab6 0x18fc31a84850bd2 0xaac23188cd157a 0x4445ef8d688a3b)) (q (w 0x180620484390a3a 0x1a362a6854118c5 0x14e43b080a71745 0x140c1e586010f42) (w 0xd7c0c1805708ae 0xab41ef845506d6 0xedc13b8bc48797 0x47441d8a9b0ed6))))) (q (q (q (q (w 0x1c5436882ab0186 0x180621c87e50f3a 0x10241af836b0a39 0x2345ec451d8872) (w 0x1e6c38588411a9a 0x18cc2cd88bb0a3a 0x180468184630c7e 0x10e40c180570796)) (q (w 0xf7c22a84090a06 0x13843a54057855a 0xf2e2bc864c8307 0x14763e083950fdd) (w 0x26ca2bcc19b1889 0x1aa438a46018662 0x273451747398fca 0xf341da474b824a))) (q (q (w 0x23430e827d015e 0x224c20385690ef2 0x20c401b82ed001e 0x1c8c1d688271362) (w 0x2d406280c30846 0xf9c4118d430662 0x1f443de873f0a06 0x23fc31f85870fe6)) (q (w 0x4d423186331176 0x31621c84090dba 0x207429c868d0ef1 0x20043d480c51596) (w 0x2bb202bc057055a 0x31624381550912 0xab63e085170dd9 0x1c521e6c9e70755)))) (q (q (q (w 0x2f243ce86f3022e 0x100403d8520917f 0x1e7462d871491a3 0xe5438f49b19a06) (w 0x34143ce49cd8e1e 0x22ec27849d39a3e 0x21f643e87a489e3 0x32aa4f3c911002d)) (q (w 0x2a5c28d49eb872a 0x27c623b8d5516aa 0x1dd24f7c9ef0fa1 0x3162517c6d904fa) (w 0x8bc5c14a519172 0x28de1cb8a36845f 0x8be14f822f0539 0x118a54bc2390c79))) (q (q (w 0x18cc211837b078e 0x165c2c989070c22 0xeb453743c78b2a 0x2a02537c401080a) (w 0x3a43c24a9b819e 0x18ac32b860095e3 0x2e0e1ca881e96e7 0x19941d582c312f1)) (q (w 0xe5432c8695115a 0x9c6b086648587 0x16e455981ab12f2 0x26cc26584710c8e) (w 0xe5415a82b30586 0x1e14198805b09c2 0x1e1c3c9877b0f1e 0x123c394877f0f1a)))))) (q (q (q (q (q (w 0x30457441ab83ca 0x3f426482790416 0x166c34a82c90596 0x1a4c34481770bd2) (w 0xa8c15e8cc717ee 0xc3c200808d12ba 0x1f2c3e2846b03ca 0x191e3e687d11926)) (q (w 0xa84344819b0abd 0x257415180e5198e 0x346438786470a32 0x1e5c3e58c930eca) (w 0x6ac69a846b0fa2 0x25c228cc4390a06 0x1fec3fe86011276 0xf1c080455f9002))) (q (q (w 0x1ad410a81fb006e 0xf34405871f146e 0x15421e3c50307ce 0x164401b85231a56) (w 0x18d42cd88e10202 0x1c7440f83ab0c7e 0x121c1e383311046 0xaf45fb855f1a06)) (q (w 0x257425284a10546 0xc3c20083ff011a 0x146469a846b0872 0x10e428181ab0786) (w 0x150411c851e861f 0x140c0d583c3061e 0x150c56d430f8872 0xf0c1878c7902de)))) (q (q (q (w 0xc3e21c85030356 0x1f443e58c930991 0xf360b58a00878f 0xaf428cc2c702b9) (w 0x18dc22a82e912ba 0x10e40d5830f0d02 0x6ae22b80570a06 0x4d4174cabf1675)) (q (w 0x1e5c3e687650d96 0xcc45c1430f8f86 0x20022afc37f06fa 0x3a45e84647918e) (w 0x1e3c3c2801709c2 0x1dfc3c687930ef6 0x1a06528897081d3 0x231e21c895d01d1))) (q (q (w 0x3a446380e5152d 0x11c5b640e58872 0x257c38a86d1040e 0x3a63ce876b0ffa) (w 0x1b64463c0911519 0x3a249dc7750e3e 0x1e7438a86d1023a 0x15c0d580e481d3)) (q (w 0x11ac50840e588ae 0x5ac163869503ee 0x194c659868903fe 0xa8c15d82bd19ce) (w 0xe543f684e112ba 0x2cb45e841ab8fde 0x13843f281ab0e9a 0x1e0c3cd87ed0fde))))) (q (q (q (q (w 0x10e407287c10fe6 0x1d7a072c45700ae 0x11dc3c58d2d0a72 0x25740758b2e8357) (w 0x2d5c3198b648ca7 0x146c4f8807d1176 0x1d523a6c40908ee 0x1a2434a84cb0336)) (q (w 0x148c2738555016a 0xcc45ad84e10e9a 0x346a3a6cd5516ea 0x2e7427d8465092a) (w 0xe5449086110c66 0x2d6c31588bb09c2 0x2d5c6aa83310846 0x1d345068b75075a))) (q (q (w 0x6ac5aa8d570ca6 0x10e422b80e500ae 0x6ac23b8d2c8357 0x34b46bb41ab81ca) (w 0x39423b81ab0fd6 0x6ae4a782c881cb 0x12561b5835f11dd 0xf6e1ed83df1419)) (q (w 0x289202bc0571a89 0x2b2c02b44fb8242 0x3ac421405781ca 0x3ae065810b021e) (w 0x2d5a085c0cb0ea9 0x22b459781110756 0x3ac01b81ed0b82 0x10e4103810b0336)))) (q (q (q (w 0x3ae5ad8b53002e 0x315a085c04711d1 0x2832329c13504fa 0x42c1d5474d8786) (w 0x3a41038bb9194a 0xc3c0758b5b16a6 0x5c21c874d0812 0x15c24a84db0336)) (q (w 0x11541af836b08ae 0x355c0728acb07b6 0x81c65181ec80af 0x3a6346864081cb) (w 0x83c48d405780ae 0x1c1a085c03b01d7 0x4bc3fe430f80b2 0x29413a43db8dfa))) (q (q (w 0x9dc10e894088ab 0x115e0b78b2904ea 0x1c1a346c1f9002d 0x31f204bcaf7012e) (w 0x14b40ae474d888a 0x14ec3b248e9865e 0x1be4158878a9283 0x3f44208c3a929f)) (q (w 0x27c601d810092bf 0x140427f81cd1571 0x284619e88ca9403 0xe8c51bcaf50b89) (w 0x2440754a519196 0x2c3c0268bb70d6e 0x9f4412847b1656 0x1b6c19f8037026a))))))) (q (q (q (q (q (q (w 0x2bd43ff8cdb10ca 0x31c41808811082e 0x298c2e2825b14c6 0x21963d38c7104b6) (w 0x8245048a5b03dd 0x225c390804f0eb6 0x221c31f88d90b36 0xe8c41286b70266)) (q (w 0x102457a87ff0db6 0x232c1c583011022 0x298c432897b006e 0x31c42e28c7104b6) (w 0x246a099c25b14c6 0x324410388770b76 0x15621d1c047040e 0x29f41be45bb856e))) (q (q (w 0x296e21f87f090cb 0x29f601d820f1145 0x17da565c0810211 0xd44574c4110826) (w 0x317423383ab1416 0x18442ef863306f6 0x246c2cb8593041a 0x9f41ca80910202)) (q (w 0x282c1aa8ae886a3 0x18cc62e84670756 0x5721aac3950bbe 0x1e4433c8a7b0476) (w 0xd542e58269028a 0x8340f481fb02d6 0x298c40881ff0416 0x42c35b83a3002e)))) (q (q (q (w 0x10401b809104fa 0x1e9c6818351008a 0x1b6c3ff88251052 0x1f3c40787bb0e7a) (w 0x42e12d8bb70266 0x23bc3c8810515d1 0x25e426f83531042 0x1cf43dd880f09fe)) (q (w 0x3f423386710656 0x179c2f48593115a 0x9a20a2c2cd0bbe 0x173462e83b71916) (w 0x7a408586150bd2 0xe540488377028a 0x1041d1801704fa 0x1e9c6818351008a))) (q (q (w 0x1b6c3ff88251052 0x1f3c40787bb0e7a 0x42e12d8bb70266 0xacc0f4867904d1) (w 0x173462e83b7059a 0x51613e80910bd2 0x112c2d085fb1531 0x119c1d584110826)) (q (w 0x42c0a286150c7e 0xe541a88041008a 0x209441487a71a06 0x1eec4078bb70ffe) (w 0x14ec29c825b0e7a 0x42e36d81330f9e 0x33454c832b0869 0x168437f87f10bf6))))) (q (q (q (q (w 0x10e4227844b087e 0x119c1d584110826 0x14e43dd880f0c7e 0xe5408586db0a76) (w 0x1ada0a2c1330f9e 0x1bfc10780cb1272 0xedc4d782cd0f22 0x7a608586db04fa)) (q (w 0x5142f483518f4e 0x5163ff8829006e 0x17a401b83511051 0x245a0a2c1450c2a) (w 0x7e447d89350272 0x5c35b81ff0092 0x2cec1648a47059a 0x1e9c13e810b18e2))) (q (q (w 0xbb455443518db6 0x22b42338c710812 0x177c47f837d0bce 0x51409987cf06a2) (w 0xe543ff43518ffe 0x10ec10f43558f9e 0xeac1868331039e 0xdec27f805d0156)) (q (w 0x24842bd88ad06fa 0x17942f38a9311fe 0x9f4523820f0bbe 0x17a402481e886ef) (w 0xeac62b863f002e 0xddc35b8829087e 0x9f41a887f10ffe 0x1b6c3e787bb0f4e)))) (q (q (q (w 0x514099810b06aa 0x1e9c09a87fe8267 0x4ce41286db0266 0x3164164827719ed) (w 0x2e2c0d9847a828b 0x11b20f4c21303ee 0x5bc0f48b89050a 0x1b6a0f4c1330eee)) (q (w 0x83c13b8a930262 0x1d6c61585c28263 0x4c41398b2902be 0x1adc0998777041e) (w 0x30ac0f741318a5e 0x1ddc0af816f0eb6 0x229c1be43518266 0xd443e78c2b06ab))) (q (q (w 0x23fc49084a3095e 0x1f3c2ef85e5109e 0xdde35b820f0a5e 0x152251c15f10bd) (w 0x40202ac9ff02de 0x8a450b452f90ca 0x173610387a68af7 0x13fa33ccb810fc1)) (q (w 0x18cc332846506b6 0xf64318435b8736 0xdc0f288110802 0x1ddc39080470f9e) (w 0x1ddc3f080a50266 0x282c41448a78266 0x21dc62c85f70502 0x1eec40785df06b6)))))) (q (q (q (q (q (w 0x23ee3ff87a70e7a 0x1794633839b1245 0x1574166864b11c6 0x7b404780a9004e) (w 0x229c08081ef01fe 0x1b6c47d8593109e 0x102439e87bb101e 0x1c843d381251702)) (q (w 0x11c1be48a78ffe 0xe3421e84649247 0x229e45388249273 0x9c4200825107b9) (w 0x22b453042518aa2 0x27fe155882887bb 0x1ddc23680a50fb5 0xe7c69d4a638266))) (q (q (w 0x2bd402684d90d6e 0x20444148c7b193e 0x1e9c092882508f2 0x8a45c48a290ffe) (w 0x5a423687db04e2 0x4cc3bb8a6304e6 0x1ddc64f87da95ef 0x2fcc35b4b0f8266)) (q (w 0x1ffc23384590716 0x245c5d387f0965b 0x15c4148828b0186 0x10641918b2d0c7e) (w 0x2c3c20084070812 0x7e44b1819b03aa 0x1d43c88b8915ee 0x28a450f807f0452)))) (q (q (q (w 0x1e9c3ff8811024a 0x8741398169104a 0x11b43ed8a6304e2 0x327a191c1330eee) (w 0x298c191872117d2 0x4cc3bb846d0fb6 0x1f6c56888928647 0x1ddc1398b2903e6)) (q (w 0x4cc3bb80a10266 0x15ec3ed41f38646 0x4cc3bb8a631652 0x12bc204825095ef) (w 0x2484456850108ce 0x3b2587c5e50bce 0x1fc03a8917027a 0xe7c58782cb1452))) (q (q (w 0x84c0ec81db0d6e 0x1f6c4128af71712 0x9cc594827102d2 0x7cc390812514c6) (w 0x1e9c3ff832303fe 0x7a203ac1330eee 0x1ddc03a8283009a 0x12f20edc7db0266)) (q (w 0x23b452d41e9967e 0x228427087db13f6 0x6cc3c8847b1042 0x9dc3d387ff0362) (w 0x1b6c14282831712 0x152c2a681330eee 0x7ce414882500ea 0x1adc3e7821314d5))))) (q (q (q (q (w 0xc8e21f80ab0756 0x244c22c81db0d6d 0x4d43f087db1702 0x1ffc09987770db6) (w 0x23b40f988250f4e 0x179c45683230fe2 0x2e2413b8791076e 0x1b6c09a82850506)) (q (w 0x1e9c3ff81330eee 0x20a441280750a9a 0x34c60141db83e6 0x65c02686b6897b) (w 0xe2c1cf88210f9e 0x113c23289710756 0x1fc425e86ff056e 0x179c47088ad0646))) (q (q (w 0x7cc0ed81ab0bc2 0x1b6c09a88251052 0x9dc14182851712 0x1e9c3ff881100ea) (w 0x1d9a03ac1330eee 0x17b408041ab8322 0x7ce09a86da83b7 0x1c82191c7a70ffe)) (q (w 0x17b609987770142 0x73448bc599029d 0x90c50484ff030a 0x53c14086da93f7) (w 0x296e2cc864f0ba2 0xb3416581010486 0x18e42f4859b1242 0x1cf43dd880f0c7e)))) (q (q (q (w 0xc8c2f685cd0f4e 0x298e03a875b011a 0xe1a1e4c3c91289 0x7aa535c7cf05da) (w 0x53c1448af782f6 0x193433f85d10572 0x15842b485990bb2 0xb2c12180df000e)) (q (w 0x17a446c8921059a 0x29ac1fa86230c42 0xdc021803f0792 0x1eec40780fd0202) (w 0x215c2e687a70e7a 0x118c03a875b011a 0x298c233839b073a 0x1ffc19185ed1702))) (q (q (w 0x1eec4078a5a8513 0x165c49085ed0e7a 0x177c16582cd0486 0x1d6c2e682890b26) (w 0xf263d3832300ea 0x112441681a50571 0x176432e84fd1442 0x167455c814f0ad6)) (q (w 0x76c0bd81c30b3e 0xb2c12183c9113e 0x164c49085df059a 0xe741cd82890b2e) (w 0x203c531846708c6 0x1e9c3ff873d0f76 0x17b45c08323011a 0xa2603a875b0b9a))))))))) (q (q (q (q (q (q (q (q (w 0xb3416589fb0201 0x18e42f4859b1242 0xa241c584670c7e 0x247c5c088250b9a) (w 0x1cf43dd880f0fc2 0x1d43ad87a70ffe 0xa262f68323011a 0xa2409980a50eed)) (q (w 0x104c20888a68513 0xc8e03a875b0ffe 0x67c27287bf0991 0xb8620882e08793) (w 0x9c008817b164d 0x40407f81ef03da 0x1396121859b11b2 0x1cf43dd880f128d))) (q (q (w 0x18861e089c88bdb 0x17dc224843b018d 0x1e00385690b12 0x7b400880270ad1) (w 0x213c54680ff03de 0x1b6a008c0470b26 0x18c44ba43238646 0x162609c81088893)) (q (w 0x188e0d28b011059 0x22443c8865d05ba 0x734607859d1572 0xb2c13b8243030a) (w 0x18fc2f488d9059a 0x204422c898713fa 0x4cc3bb873d101e 0x173414487a70ffe)))) (q (q (q (w 0x123c03a875b104a 0x2e0466b87e08cbb 0x1974416c4090f7f 0xb403048a78512) (w 0x28040cd831903c6 0x90c0c282a31122 0x15f449082cd0596 0x18e426f85e911b2)) (q (w 0x11644c389fd0c7e 0x20b4030c1bf073e 0x4cc39e880f114e 0x20942e682890ffe) (w 0x85c35b848f0eb6 0x28020f1c0750f4e 0xc540c2884f0cca 0x1cf4139813106a2))) (q (q (w 0x123c14481330eee 0xb2c166824304ee 0x1adc1cf81e306ee 0x1d6c41285cd0ffe) (w 0x1972098c7a700ea 0x1adc10b813100c2 0x1ffc099873d101e 0x1d6c41285cd0f4e)) (q (w 0x20a2030c48f00ea 0x1734143849909c2 0x1e4433e80750eb6 0xb742d886610c46) (w 0x224450085650ad6 0x9dc1218185039a 0x248416682cb09fe 0x18fc31c85e911b2))))) (q (q (q (q (w 0x1cf44078a0908ce 0x1e9c3ff81330eee 0x1d6c41285cd0512 0x61455c413180ea) (w 0x85e119827083c7 0x4cc3bb828904ee 0x4cc14c877685bb 0x2541ea89448533)) (q (w 0x1f8436d80b10166 0x7ac01b802307b2 0x20440c3817d03de 0xa2439e87bb101e) (w 0x1f3c1cd839d0b9a 0x16142478131072a 0x179c45684630bc6 0x1d43ad882510ee))) (q (q (w 0x20a204ac7ff0f4e 0x1cf404a8ab90566 0x20942478131073a 0x20a20c3c7ff0f4e) (w 0x14fc32543518aa6 0x2540c384b70386 0x22b4231835109fa 0x4cc16e88770bce)) (q (w 0x1d43ad85cd0f4e 0x1ffc2478131073a 0x66c14c4095904a 0x9dc139815f03d6) (w 0x25433885e9059a 0x1d6c2e682890f4e 0x1ddc151882500ea 0x6fc55c40958266)))) (q (q (q (w 0x90c27e8c0f030a 0x118c166835104ee 0x213c45685df0cca 0x1cf440880950b82) (w 0xa243d381330eee 0xe7403a875b0b9a 0x20943ff848f0262 0x61657b8890812b)) (q (w 0x1e9c04a89ff0f21 0xbc419d87f0812b 0x1e9c3ff84df1052 0x20840cd88250b9a) (w 0x61e03a875b034a 0x65c3f882f11051 0x2ae40be81ef006e 0x694410818709fa))) (q (q (w 0x1d6c2e687a70e7a 0x1f3c1ce838b00ea 0x20943ff8131072a 0x84006867a8533) (w 0xa3c145885f12a2 0x4cc39e87bb0532 0x177c2e7884f0b9a 0x1e9c62c85e51242)) (q (w 0xa6603a875b104a 0x11bc010800d1605 0x36147885f12a2 0x168421d8ab10fe1) (w 0x208427e84b70c9a 0x53400681a5030e 0x1cf43dd880f0532 0x1f3c1cd839d0266)))))) (q (q (q (q (q (w 0x233421c8131072a 0x173c42785cd0ffe 0x31642f289210bbe 0x1d43ad88250f4e) (w 0x52c0ce800c8263 0x4cc39e87bb0262 0x177c2e7884f0b9a 0x1d6c41287a718b2)) (q (w 0x57c584400d80ea 0x1e9c2e6828910be 0x1ddc03a875b104a 0x20c15041318266) (w 0x1bfc3f880d31786 0x66c41482f3087e 0x10e400687910262 0x1e9c3ff8095119a))) (q (q (w 0x1d43ad88250b9a 0x57c494400d891e 0x2f441a98a98812b 0xb8447d844d11fe) (w 0x1bfc36d84130822 0x10042fe8acb0272 0x1eec40783e70b46 0x18424782890f4e)) (q (w 0x1d6c2e683230812 0x1ffc1ca800d00ea 0x3433c8133104a 0x1843df87ce80c3) (w 0x36144800d0812 0x1024030c6310801 0x1d414481330eee 0x1f6a098c00d0fb6)))) (q (q (q (w 0x1ddc144800d00c2 0x23aa030c0750266 0x221c4c38039092e 0xb3427282ca8297) (w 0xf2448b41878bd2 0x16f442786550cca 0x206c39e87bb101e 0x1d6c41285cd001a)) (q (w 0x1e9c140827f00ea 0xa04139815f189e 0xb34165827704fe 0x1ddc39e87bb101e) (w 0x10c14487a70266 0x52c35b80f11042 0x173440d81310db6 0x1ffc03a875b104a))) (q (q (w 0xdc408806115ea 0x245a0cec00d0fb6 0x1eec407827f0502 0x1d43ad87a70e7a) (w 0x6404380b28533 0x15a40a785770bee 0xfc02185990ac2 0x127c0b084fc8033)) (q (w 0x17ec259816305ee 0xe7414c85610032 0x248445683c908ce 0x213c32486950b0a) (w 0x177c2f185e50bce 0x1adc0788821033a 0x203c0a58043007e 0x17343ff873d0f76))))) (q (q (q (q (w 0x14dc03a875b104a 0x1b6c09883731036 0x20440308af5069a 0x6601b800d0fb6) (w 0x1bfc22080d70fe1 0x118c22c86b70272 0x21e09888250ffe 0x17a4166827715a1)) (q (w 0x224c08680870c7e 0x1ddc01b80190e42 0x173414487a70266 0x1f6c03a875b104a) (w 0x23646434019801a 0x21c08640b38bd2 0x343ed804b1126 0x2cc31f84590d6e))) (q (q (w 0x1d6c14485cd0032 0x4cc3bb87a700ea 0x21e3ff88250262 0xd440a5c49709f9) (w 0x16fc2ef81ef0596 0x1e9c07f85970b26 0x1d43ad88250b9a 0x17b20b0c00d1036)) (q (w 0x227c15c808f017e 0x15ac0af85d90cfe 0xa0406f82730b3e 0xb34165827704fe) (w 0x1b6c39e87bb101e 0x196c1e48467073a 0x3c441081611036 0x1adc408806115ea)))) (q (q (q (w 0x1c8400687db08b2 0x4c431f8463010e 0x173405986710ffe 0x1d43ad8289104a) (w 0x6409987770f4e 0x23c0d3800681bf 0x213c08081ed111e 0x58406f85df0b26)) (q (w 0x1eec40780f11042 0x2bd41a686db0e7a 0x343ed881100c2 0x119c1ce84630ce2) (w 0x2cc31f84590d6e 0x1d6c14485cd0032 0x4cc3bb87a700ea 0x1c843ff88250262))) (q (q (w 0x30c0b04007810e 0x1fc21887910fe2 0x1c4c5863110ba 0x118c21c80870e42) (w 0x64059863f0ce2 0x1e9c3ff81330eee 0x1d6c41285cd0512 0x4c400687db00ea)) (q (w 0x6631f8466800f 0x343ed80070891 0xa2403a81330eee 0x1e3ff87a703e6) (w 0xb22006c1b712c9 0x11c343406184fa 0x21e1ca8a3a80eb 0x29da06fc2b718b1))))))) (q (q (q (q (q (q (w 0x82441b41318856 0x5860c386708267 0xa820b1c43f0845 0x24ca0cec23300f2) (w 0x26e20f9c0db00fa 0x10fc3ce428996e6 0xb7615189708533 0x2e62170c28504e1)) (q (w 0x5bc25642f7872e 0xcee0f780168647 0x222a1a8c27d0db1 0x43a1a9c0c31332) (w 0x14c4620437780fe 0x27044af87828793 0x10ae08e883a87ab 0x13fa218c2071525))) (q (q (w 0x6cc53c444d841e 0x126629b87c888df 0x3f224fc11d1341 0xd0c21b44e587e2) (w 0x154e1988a388a7f 0x15de3ee853b0ee5 0x2364166825f03d5 0xc4c55c45858bd2)) (q (w 0x17362c980fe8b63 0x7f40ca803706a9 0xeaa1aac16b138e 0xcf458c45d9887e) (w 0x178e4358385070e 0x109a2f6c39f08c9 0x83c66e44418882 0x17f60dd829a8bf7)))) (q (q (q (w 0xaa311c03701fd 0x40438346318a66 0x7c46798b368c93 0x14ec015464b83de) (w 0x102c20685f68cbb 0x19e620784668cc3 0x251a220c0bd0881 0x60400481c70492)) (q (w 0x40405882cd015e 0xe1c18f83f88013 0x45c30440af870a 0x5bc6028cd48163) (w 0x32bc12982708303 0x71e0b4880d17f2 0x164c07f803712c5 0x9c413b89af0bbe))) (q (q (w 0xa4c06a871f022e 0x1bf43d28827016a 0x3352124c1c7057a 0x71c0e982491322) (w 0x6c40c041c782de 0xa0c10b4181838e 0x2c240b48181195e 0x2600482c88303)) (q (w 0x29c20e3c0a10301 0xa1465742178546 0x47453942498506 0xa8438f82a3016a) (w 0x9dc04681c70536 0x9240d8818104d6 0x268a0e3c6d90f4a 0x2b6c0b7807d08ee))))) (q (q (q (q (w 0x6040ce8249836e 0x14cc3ef41c7838e 0x20940c080a504d7 0x30c3c74181838e) (w 0x81c0f541c78fde 0x19f629880068cf7 0x286235bc3ad0851 0x190c49946db8ada)) (q (w 0x1b6c62c464381b6 0x1c860cd88b28db7 0x2c5239ec27d16d9 0x85402689c708f2) (w 0x26023adc00d036e 0x1f423bbc1ff040e 0x10da3c8c80116f2 0x28923ddc43512aa))) (q (q (w 0x29f23dfc20f107e 0xe645ac47cf8242 0x1fe408f86d48fc3 0x215467c46d58e36) (w 0x1ffe29980068fe3 0x203e16588b90b21 0xaa408c20712f1 0x14cc3cc481b8ffe)) (q (w 0x209667187fc9043 0x20a641382070f51 0x1c52416cb7b0f99 0x24346264837978e) (w 0x81c407483b951a 0x1c5438587230e26 0x2d7c3ce485d8e3e 0x229e69187f6910f)))) (q (q (q (w 0x22ce4fa8be50ff9 0x1a1245cc1b709ad 0x10fc2a948eb8662 0x2e42728a9491f7) (w 0x186a272c8bb0b26 0x23842ad84e5031e 0x11143ff85df0bc2 0x2a0411a8a66831f)) (q (w 0x9dc58082a30dce 0x1bf4646820718b2 0x66c57184a2921b 0x1664151824f0476) (w 0x8d454089431322 0x26841ea8101016a 0x24c48685df0b26 0x1b8437586f50dbe))) (q (q (w 0x22fc37286bb0dd2 0x93e20e87ff0a76 0x1c2c38d82b7031d 0x63e29b85df09ca) (w 0xf9c46b81450e3d 0x1cec0a287268947 0x121429486730b3e 0x27e42ad81cf07ae)) (q (w 0x1a2407180e10b76 0x128c05c84e50b1a 0x5fc22285330a76 0x12164d782b70596) (w 0x156c0e783d70afd 0x38c07085bb13f2 0x2e4272858d0d12 0x121439b871b1006)))))) (q (q (q (q (q (w 0xadc4d782cb02fe 0x2e622285370a66 0xcac4e8874d0ef5 0x23dc55a84750336) (w 0x1e8c27087a481c3 0x156426f852301c2 0x1e92070c4450ab6 0x11d429187a31546)) (q (w 0x2a040408d1d0a3e 0xa8c158877b046a 0x1e84272868901c2 0x63c05c87610e16) (w 0x14dc3ff853b088a 0x1e5c47d879c8173 0x38e23a832e81c3 0x2df4079874f0ead))) (q (q (w 0xeb41a9808100ee 0x63e195870b0f3e 0x18b407e83f10851 0x87414885d50ade) (w 0x1dec061818f0a42 0x6d40ea81d3002e 0xcac385819b0366 0x1a2c3cf815d196e)) (q (w 0x14ec3b0847513c2 0x63e3ff85370f42 0x1e5c1768075002d 0x12e43a7884d1142) (w 0x1dec29580c305d6 0x2d2c0ef842101c6 0x32dc195818f09ae 0x11d434589e102ba)))) (q (q (q (w 0x1e7c29d87610ffe 0x1d629b87a10e16 0x5e6061817901fd 0x30120c7cc8f0f39) (w 0xa0c0ae8b85057a 0x1e7c0b78adb050a 0x77e54d87fe839f 0x2e1a197c2851911)) (q (w 0x77a1ebc5fd0576 0xcbc1eb81df857a 0x63c3bd8235039e 0x1d8438587a100ea) (w 0x14dc3ff853b0dd2 0xaf454d40758172 0x73e03c88dc831f 0x250c0e7824f002d))) (q (q (w 0x8d40ab80b903be 0x63c67541578ffe 0x2e40ab87ff07ce 0x1384303833882af) (w 0x92c2f88423084a 0xe6c1ce840b07d2 0x1a4c23284630756 0x1d8c299862f0c7e)) (q (w 0x63e21f853b0eda 0x90c0a782810d85 0x5c43b8c590b32 0x3f408080b5045e) (w 0x1dd40c785e90b36 0x6fc0ac81510ffe 0x1db439387630e0e 0x1d405c86e5057a))))) (q (q (q (q (w 0x77e29d81570ed6 0x159400b8203030d 0x23842ae822f13f2 0xa405a80fb0bd2) (w 0x2c444e7863f0c6a 0xfb404d83f1136a 0x1d43b5843f03be 0x6fc0ac81510ffe)) (q (w 0x1db439387630e0e 0x14ec0ab86e5057a 0xc4c0f1409b8172 0x1384408815789fa) (w 0x16d40b38001035e 0x5ec2ba859d0b56 0x31640ed889f0566 0x165c490820710ee))) (q (q (w 0x5ee08085930bbe 0x270a0efc6370a31 0x2d431a88e105ba 0x166c08080ff136a) (w 0x1ffc3b5843f031e 0x11d43b987750a76 0xf9c5b187ff03be 0x228a117c53b0ede)) (q (w 0x81c04b817b056a 0xf9c39387070a6e 0x5c3ba853b0eda 0x8be29d8707045e) (w 0x17a416582a312b9 0x7fc0cd8be30cb6 0x11ac0fd81fd0ee6 0x1ffc0ef816b001a)))) (q (q (q (w 0x2d8c3ba80370ede 0x22420efc53b07ce 0xb2c15982b50b8e 0x1daa127c5e911b2) (w 0x1dcc0c7c24f031e 0x1d8c29b87ff171a 0x1dd4103876d0e4e 0xb761f38b630a76)) (q (w 0x1c9c3b18537031d 0x63e103853b0eda 0xbac0f0836b09e5 0x276442f80cf00ee) (w 0x1d3c0cd85210d06 0x15dc23a8be70472 0x1d9416e815f031e 0x5c0238043040e))) (q (q (w 0x5dc25d877503be 0x1dbc1f38b630ffe 0x67c2d841778a76 0x19c4264881109fa) (w 0x14dc29d824f0cb6 0x25720c7c20709c2 0x1b9411781771106 0x5de3ff853b0e0e)) (q (w 0x5bc0efcc1715b5 0xb8447441e188ee 0x27444d1848d00fa 0x33c675422f846a) (w 0xf9c0f08475155a 0x31e20f0c7ff046a 0x1a4435807d0a56 0x1ac43e4818d1536)))))))) (q (q (q (q (q (q (w 0x2b6c0b9827117ea 0x1c6c60b8039008e 0x14dc1f3847519d6 0xdc24387ff046a) (w 0x81c15d86fc80d3 0x57c0b6885f02ba 0x28b20c6c19b0546 0x5b40ae8bdb00fa)) (q (w 0x1a42fe847703be 0x1ffc11a81e1002e 0x177c4864069890e 0x4040b78593002e) (w 0x33c0468ceb0dbe 0x1ffc11a83e704e2 0x1ffc1178069182e 0x7863ff822f03be))) (q (q (w 0x93e0c5893f02b9 0x5c4b4818d0e35 0x93c1388249011a 0x26440cd81df02be) (w 0x121c03481e11502 0x26c0bb8235045e 0x1d405c85370ffe 0x2fdc2968c6280d3)) (q (w 0x9ba04dcc1702da 0x2e604d8c17046e 0x5de29d826f0ebd 0x14ec3af82370ffd) (w 0x8c264417782ee 0x161c34a81010012 0x18fc31985e90b36 0x1ca421f878108c6)))) (q (q (q (w 0x2636287870efa 0x30f413b84e10f0a 0x1ffc23a878d02ee 0x14dc3c5870908d6) (w 0x1e3c1f3807500d2 0xa040c7417780d2 0xf9c362800904fe 0x13843c3877d0e52)) (q (w 0x14ec0bd80430f0a 0x5c3c387290a6e 0x11ac38483e7187a 0x1e2c3ff84750f1a) (w 0x5dc0b7878f0a6e 0x1d43ff80b9037e 0x14dc3c5853b0ebe 0x256c3c6400980d2))) (q (q (w 0x18e4490846909fe 0x3ec4e740b988c6 0xe6c1ce83af07ea 0x10c01f819b0172) (w 0x61c30f82cd030a 0x18cc15985e911b2 0x10fc23188cd0c7e 0xbb43c3877d0e52)) (q (w 0x228400b8207094e 0x1d7c29b878b0f1e 0x1c243c287810a76 0x152c45040b987ce) (w 0x14ec3af85370f16 0x14ec3af816f0a8a 0x2eba0bbc5370f16 0x1e2c05c868b037e))))) (q (q (q (q (w 0x14ec3af89e10a6e 0x58427e40b98ffe 0x1ca438482071946 0x259a0b0c7870efa) (w 0x11942aa840b081a 0xacc3c2843f19f2 0x17a445688e1028a 0x13f4338866f0cce)) (q (w 0x1e2c29d875f0a66 0x1e3c103877d0a6e 0xbac29580e2831b 0x13843c68cb7067e) (w 0x5dc00b40e38f12 0x12bc3c780e3031a 0x2e425d8baf0972 0x1d7c4f085370f16))) (q (q (w 0x2e2a071c7ff0a76 0xcac65b417782de 0x18541f9878d189a 0x5840c3817b09c2) (w 0x5dc00b82071946 0x2ebc0df80e30efe 0x278405c84af0976 0x1df43c380090f1e)) (q (w 0x1d7c3c587090e52 0x1ffc29d83e700d2 0x1fe2004c0750a6e 0x14dc38d8537191e) (w 0x1a629b87d3103a 0x2e61c4835d070d 0x38e6a6850b0b21 0x230448388e1051a)))) (q (q (q (w 0x10fc44580c30b2a 0x5ee0468acc82c3 0x63618083c3144d 0x2d24631824f04e9) (w 0x2a044c881d3046a 0x306a0c7cc790102 0x63a0dfc1d3050a 0x7863e381df8a86)) (q (w 0x8be0ce81d31085 0x217c0508d290e1d 0x66c1248017040e 0x1e5c3e682a3033a) (w 0x8d40f0827102be 0x8d40f082711086 0x94c0df819c83c3 0x7844c78adb1086))) (q (q (w 0x93c5fb85a6837f 0x62c11a899103a6 0x121c0ef41e184a6 0x9c4629823504e2) (w 0x1f44d141df846a 0x21745dc871484a7 0x32b463642dd8e16 0x17042b782dd0202)) (q (w 0x134c436803703e2 0x5b400b81bb18a2 0x23456d824902be 0x148c05080a50546) (w 0x8bc5fb819d0336 0x94c243818f04b2 0x63c2a181df1086 0x6fc0ef8253090e)))))) (q (q (q (q (q (w 0x9d40f08a80831f 0x9ba0ddc23504e2 0x122c0eb41bf8466 0xefc665847683af) (w 0x81c65041df964a 0x42e29a810a83c3 0x3592129c0c91a0d 0x47439e4259888a)) (q (w 0xb760a18ae484df 0x1f82197c04f0691 0x2942244339807a 0x16e21f805a8693) (w 0xe4102883f01fd 0xe262048bd2870f 0xe121d7c0d71891 0x4021ebc835108a))) (q (q (w 0xe5467643f1811a 0x11a63c089fc8893 0x113c21a88c50dcd 0x1fe2242c41d0872) (w 0x2eec38d44a38a62 0x13ce034888489cb 0x1b42285c40f13bd 0x2232089cbc90226)) (q (w 0x28f228cc2ab0bfe 0x2443b4452989ea 0x6544e345458d9e 0x29ec00b4575960e) (w 0x13c627884248aff 0x1a8c35c87530d55 0x1d4c38545878d42 0x163638987090e46)))) (q (q (q (w 0x3fa2cec0c317d9 0x14822d3cc1f1326 0x1fca2d5c3c30472 0x209c3c885b19436) (w 0x9841db45b58fa2 0x1ab44fa85868bab 0x17f6155842a8b0f 0x1c2c38f820f0d35)) (q (w 0x1c522c6c58d0bff 0x10fc3e8461f98d2 0x1c7c02387cc8ccf 0x1b8601b88968ce7) (w 0x1e4a39ec5fd0f39 0x1d3648a86e7056e 0x330a333c6670f81 0x1d5e28084fd072a))) (q (q (w 0x137207ac2ab01e9 0x2f7a0ebc4d503ae 0x4b437481230222 0x2de2096c79d0d46) (w 0x81c00b4781806e 0x118c4f584608f23 0x4c6098851a8fc3 0x20d63d283950f2d)) (q (w 0xeec1f2807f0a3d 0x121c57082eb0f76 0x26a23ddc34314ee 0x1eec1b28743077e) (w 0x1d0e1a18a7708ea 0x19fa3ddc3950f1d 0x20fe23184670722 0x156c4fc81cb0ac9))))) (q (q (w 0x211616582c902fe 0x238432a8b0d0aad 0x2a0c1a08af490bb 0xa3410e8b2508ee) (w 0x201467f8433016a 0x1ec624486d877e 0x147c10e828d016a 0x21b421c85590a46)) (w 0x23844608805077e 0x10db 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,31738066279019207557824551),(3,1982578),(4,5829734127279257632800),(6,1058448728514699406),(8,8377647825138995449960361045000223),(10,127242025229758921382625287),(11,1425454),(12,1945608371244236832),(14,2535548817783202240660741470543901),(18,827043686533867342118183862342),(21,1753174),(26,62871669612204502599975048),(42,8523364136589750165648),(43,1094496220117393614),(44,12215115830),(45,571966081251154743316013768764),(48,11806208974138932199449),(52,69521278372114502424944672),(53,7674741838959682371724),(54,114852565058373786924490781),(57,990895282853224588),(58,5829734127279257681952),(67,34155733468823776454246414),(68,788217906391629969),(74,50475051297868320851886094),(75,117659959279639),(77,8966158076143616753831),(79,14462634693044667080710),(85,106390084321065885076029457),(86,8597223194671707512982),(87,8412710712440176369806),(88,11806208973589243486237),(89,1072111387911702669827462397966),(92,113813212414094),(98,127008962429102),(111,96718677764131256539545629),(112,62264291878107022088200209),(113,517286689366230118061172669833153459150879),(114,6125797787819870336855373083172906),(116,16309215415),(117,279794095989244148338743451662),(120,1058459725644046478),(122,37782916774043986778521632),(124,113808983597131),(129,309519165923712737481087778833),(130,123615100291544634567647238),(133,16241639479),(137,86871887847455),(138,34156102417216046910119953),(145,10604380193),(149,14765744330),(150,100614978142241),(152,9003105611887496896731),(153,11142342353119804121105),(162,96722588789153246367678496),(163,252565762575990229080561762310),(165,13577312604388663361575),(167,14905419600110310195234),(171,61146779985817221875004616944688398370),(176,2535585955985303143781221217329166),(177,12765709902292852555850),(178,11142297321521979711530),(179,10847144912192706764806),(185,73450729886136926427529384),(187,8523413693231168676015),(188,2312459641489936854962547059843086),(189,45640528773177699329105946),(192,102816619552880),(193,896306371543924372040243961903),(194,411078048925822023393198867443441444667426),(195,71946493676246668789299004826024402958),(198,1094501717474140343),(199,133603213631566),(201,8597119583838905966732),(203,1058466322915647630),(206,102816619511959),(209,133605428519099),(212,2170465435548038785070237630087174),(213,100617193644201),(214,10994736874783114616842),(215,10994736881380184383498),(220,8707921672960638042284),(221,1094477526070411414),(222,1053944579131490446),(223,102816686727334),(227,981886980864598043),(228,212523165492200682788326650029407069528578917757329434),(231,1040432131183337627),(235,1058470170803470504),(237,14508844018487257410486286),(238,129206173704365),(239,73450877604221746274427030),(240,8633913931764177690667),(241,31738066224965565326655522),(244,1049465171444301974),(249,1053962723153895575),(264,2271877479334687806636249575604240),(267,1292637001266692128),(268,71635164107590728847581198),(271,307042076882487431396084695084),(272,1445724207648178236),(273,1271288134118283426971757827006145081196797986),(274,1378164162030895155),(275,932347937874485393),(279,102816619536535),(287,279806791223248854758038175773),(290,500184299868538469886584078382),(291,15637864614),(292,73449143452635238231269527),(293,63140865383266934065693321275441217602),(295,8412557572458243481754),(296,73148572348830995663216790),(297,100615985537169),(300,37782879876059936313393181),(305,37781330205429361757511722),(309,14362239088),(311,2398324453952106733582),(324,309519165923793816569373777949),(332,68725718605888),(342,856720401243413320762238025787),(343,1715904447336759322),(352,1022604971449958754996294475818),(353,7362824205291480153206371719323709),(354,117570471193471488694116358),(355,127008761045161),(366,262473513392659557448776220682),(367,1094503917570875561),(368,100617260703894),(372,2292152473388800892537029227970585),(375,2028456387322359838346025126608906),(376,309514329630174497402702397472),(377,4612122915974116933661),(378,309519165813032273038830600224),(379,29319845682389374684241934),(380,12027736550504451858438),(381,14430101705),(387,70730646931632093518160014),(391,12214255646),(397,1058460275534569670),(398,8412710711340798976150),(400,1094502817254269082),(401,1040455772025577647),(402,14508844018487257410519054),(403,134156727763095),(404,133605831172283),(407,70730646931632093517963423),(411,7343049349592778218679346689310730),(412,4169432591649756012561),(413,1360182748199043086),(420,1035946125621125294),(424,61577013698615),(425,27506087995559712257204238),(426,100953829121806994521063503),(428,309514329630138465305336471574),(429,15200626076826045120544),(435,128105386918038),(443,98416962224270),(451,19647258389713345988214801),(452,12987485171139580911648),(465,34155069282441135797829663),(468,14027440272),(469,12987016787981905813536),(471,8966144560948835508374),(472,37783211921949166198521888),(474,1522279351986061395),(475,11806479192865622130720),(483,13356496664934795034666),(484,1035926881885814899),(485,2957581),(486,127006881996969),(488,1032515439619671655611281924127),(489,96720780746995556891885600),(490,86446239720617418101612566),(491,8744783628215493673102),(492,8523422700980246069390),(493,85769423691809),(494,874040981626041832441477595162),(503,1094503917571203273),(504,1288112508703596558),(508,1026942225639629000),(509,119310837670039),(522,247614909629780805311978291224),(528,8966176069101918019757),(533,2398346975798534291481),(536,34155991687204313848209440),(544,12765583798203610259485),(548,309519165923789306371334471709),(550,13577312604387119996945),(554,118209782366374),(555,4685689757393953241241532473016346),(556,12987016787981636993041),(559,932356185285451857),(564,4340896203032210969901222611648529),(566,127005942538415),(567,1058442131310518414),(568,194621209362531),(569,34458075451054643992690728),(571,15705358563),(572,16242229475),(573,16242262243),(575,2312459641490674747247342876098591),(578,66196141946244982651985978),(585,128108608282799),(586,1058467422225785007),(588,126457662333006),(590,111527207249060129654824974),(591,10551929459065653248025),(593,15435980896),(596,1040455771018895529),(603,1621353597059530792),(606,68916852234211894783967389),(608,37783101309046414865981457),(610,96218677100593),(615,7708172341677700124820318760296474),(616,1032515441575152628765896966170),(620,8670987641972487217325),(626,126458199785502),(627,309520072839559989372977274906),(631,517249969260297448407461202620828797698114),(632,279803768724232379098615513114),(633,69521278372129900352692256),(634,15906472108),(636,153824247165813226898073070772647151149090),(637,10551893430268634284049),(645,240186664709775268365698596889),(647,127008761110703),(651,12765583798204147130397),(652,601676641603635984366515249166),(654,981897974974726225),(660,8670987648019868516524),(663,6775032974612055878588697816588302),(670,1751962934055714870),(671,1058466323049865370),(674,981884780364947479),(681,32342344757422828875407377),(686,1751936541212622854),(687,100953939450947229094297614),(688,1769950939722104838),(689,35365286459720864111280180),(690,14315123789751604543522),(691,1823994135250550790),(692,1842008533760032774),(693,15089887040847405711394),(694,3023169),(695,3514655),(696,3547451),(697,8486150854381987700785),(698,1040455770481967273),(699,128657223237738),(700,423402998674928286149736914961),(701,118209849516213),(702,3547409),(703,842268247806033966),(704,86742825904327642453377050),(705,737839769391406242160554893322),(706,130868618297737561342558240),(707,65894058065304357106352144),(708,716158662750683281),(709,3318043),(710,539798078008857579082884579358),(711,3416349),(712,14020088509750865256508),(713,3383583),(716,14942159963120948469775),(717,3547423),(718,104576031409769848825667615),(719,14794739135668052885538),(720,14499591248083033849922),(721,1801502529956790326),(722,1765473732937826358),(723,86446239720617418101612558),(724,3186983),(725,133605831139515),(726,20771479611373918284407259527203119136),(727,3350823),(728,1053962167894270027),(729,3219755),(730,12323479003411378044942),(732,3350827),(733,14020088509750529499165),(735,3481903),(737,34155991687194967395319822),(738,127008090284239),(739,264949393987766175309473579014),(741,3383607),(742,1860004240370647054),(743,3383611),(744,13578424996245335941165),(746,96718677547955176427749399),(747,37783211994004011390222362),(748,106390084321065885076414496),(749,3350845),(750,118761685926071),(753,69823878784447326914224270),(756,3547457),(757,3187015),(758,12987016787981905428497),(759,1837531326975754294),(760,14647165200672710262850),(761,3219811),(762,14942313105852063088706),(763,15052993570294320398402),(764,3219787),(765,111225787599529899735916561),(766,37781330205429360616488985),(767,86871082672158),(768,109412398870107956041179215),(769,454634856505781752285016908601761049657410),(770,11585118278274758623261),(772,11806208973589243494429),(773,52174511276858908223245567086349860904),(774,309519165923762285324668370958),(776,3481935),(777,3514703),(780,34458075595187426402336840),(781,1053929182612791326),(783,927828391099752463),(784,1040451924875927702),(785,1288108110657085466),(786,10552217703737335218207),(787,1445706064028385354),(788,27808651527870649867649046),(790,3514715),(792,1753203),(795,133605830910133),(797,3023201),(798,1053945129088696474),(800,133605160050871),(801,1053962723153895598),(803,15704367200),(804,86444911428887246354432014),(805,91282533294879697443012622),(809,279803768724178326555627741209),(810,3416427),(811,3481963),(814,1753143),(815,1040455771018879081),(816,123314123386405015691821122),(817,309519165923766794971609792538),(819,981897974974750798),(821,3732416480631746550397719739105311),(822,34156139261156903793066016),(825,927828392173494287),(826,133605831139541),(827,13577312602189237706800),(828,12986944724889504055321),(829,11142342363015744405542),(830,1982567),(831,123315045737123898500644930),(832,309519165923766780676683456544),(833,133605831123122),(834,24181431311140196295327758),(835,23879015370781403396653070),(837,127008761110697),(838,96768432914478),(839,95662813470735),(842,3383659),(846,8966153550553756844182),(852,86441553765684210439553055),(859,1558361475654434842),(864,133605160050838),(874,126454441230369),(877,279807093454649707523289243680),(880,10552181678238582693913),(881,127008023109787),(898,12349530278),(912,51684530623402246461054990),(914,133605361270971),(924,708167594758010030823435526176),(926,37782473903561930608689177),(929,73450914506719294521991368),(932,1032515441575152628214060523546),(933,240188176272918688670088126495),(934,102265050898493),(935,127008761307337),(936,1589806406348177440),(937,309514329630138468605683433504),(938,133603213525146),(939,111229809408576032768532528),(940,34156139369260888915304480),(941,73148683038287243408384145),(942,100067437764751),(947,101167352111273),(955,747675611052908593),(960,12323069118113611636810),(968,95665095450673),(989,837722862441324602),(991,279798327561780294207553093649),(999,34155069282443883503075345),(1001,126458468679770),(1003,11142306355109513519118),(1005,16242229462),(1008,1585320401323098191),(1016,10588994101595125514272),(1023,1982551),(1031,309520072249192106574746091552),(1032,111225787599529898595065903),(1037,1982678),(1040,14362239040),(1042,14362214489),(1044,8321900591),(1045,1094495120471548102),(1046,113254932553775),(1047,95667176218673),(1048,12322934001327489499206),(1049,125359158403281),(1050,113256207884352),(1051,119857371389982),(1052,2629919),(1053,23879015370789649801011222),(1054,12802603372845937917984),(1055,8276094665860160089353458796740640),(1056,10551947470165694996502),(1057,12617998487),(1058,64475265903537215234865257122017591328),(1059,13355924648406880313355),(1060,1292568830941724704),(1061,837722313356206107),(1062,1094503917638443206),(1063,3383599),(1064,12986944725439260139551),(1065,8486484160886587252763),(1066,2892063),(1067,279803768576604364068803043350),(1068,1035907085978312785),(1069,711647912471961630),(1070,126035128898816856807784508),(1071,19647258394225192691089440),(1072,1058466873409683663),(1073,100617260548153),(1074,100953275899579284265820174),(1075,8412692695292820635790),(1076,1058448728581857422),(1077,1026937277300465809),(1078,8458366513103154531687713296842811),(1079,1058448728514674830),(1080,1094477526137757846),(1081,11142189231282564972561),(1082,8966171583096624423118),(1083,11806425149669892284448),(1084,981870488190722141),(1085,2482463),(1086,85769423659067),(1087,981834202628743191),(1088,11806479192865420779552),(1089,6973711533059362496566),(1091,85770296361021),(1092,120960977617055),(1093,10551947470165694996494),(1094,86441775180659589822799886),(1095,11142315338119512449038),(1097,968374535870169230),(1098,11806479192865622130736),(1099,10551974489564368805902),(1100,309504657079788838461712367642),(1101,7490080713748104462364),(1102,34154552733070276633559054),(1103,14508844000472858901004302),(1104,1044962122311065775),(1105,19647258394216945615552526),(1106,3121505),(1107,15369224225),(1108,3691638735738239548982752413351968),(1109,133605831172279),(1110,3514721),(1111,2892097),(1112,1445708812874547232),(1113,13825605713),(1114,31738103154494604124217358),(1115,1292586425543950368),(1116,1062978719843836079),(1117,3383643),(1118,2892123),(1119,10604478497),(1120,3416379),(1121,2580767),(1123,86441110935733452277014553),(1124,134156727582907),(1125,1040449725382910154),(1126,29319845722916825407553568),(1127,8043496567099238236206),(1128,1094498968762245330),(1129,126456253759655),(1130,14362787904),(1131,117659959279646),(1132,3547439),(1133,14362787964),(1134,1040432131183337622),(1135,2892119),(1136,3416445),(1137,14315123807345938333762),(1138,98967590600828),(1139,16309330098),(1140,1094500068944609448),(1141,264946674421302465400494309390),(1142,120411020517559),(1143,1062978718233223343),(1144,932341340804694166),(1145,16242098240),(1146,12214599767),(1147,1094504467595583658),(1148,19647258394225192422604814),(1150,120408805474463),(1151,3383631),(1152,29319698112943136232964110),(1153,1589814654229069838),(1154,532377691032703401500782886926),(1155,3416411),(1156,1094503917571162290),(1157,968388282987126926),(1159,29319661219454985995280398),(1160,1044962120432017583),(1161,1040432130981970062),(1162,85766269542459),(1164,133605428519069),(1165,19647110820264355939139598),(1166,16309330130),(1168,3481969),(1169,12322785372643577421855),(1170,14631010397),(1171,129206173802669),(1172,19647110820272602746191886),(1173,8634058125027915120782),(1174,1053962173465280654),(1175,34156139382775536758947882),(1176,2974017),(1177,1053962723422486682),(1178,8080642281020750913695),(1179,103366643867802),(1180,12986944727088460570656),(1181,86444911428919135345958944),(1182,87971601817750),(1183,102816753819802),(1184,113261912186958),(1185,842272098311438490),(1188,57491443542417847953778846112267059206),(1189,102816283836477),(1190,11142315338119445266446),(1191,8486340029207381065789),(1192,19647258394225192691040270),(1193,12550840477),(1195,1445688469694529562),(1196,6863008486290155315225),(1198,133603280773277),(1200,120960977658043),(1201,103915594293390),(1202,96218677321870),(1204,14206428078128464511811598),(1205,7416487435123968778406),(1206,95667175825457),(1207,79169199677487),(1208,14020088508102268911676),(1209,34155991763780352463994912),(1210,1035946125889749142),(1211,1094495120404332698),(1212,13577366650333239574576),(1213,1040449725315760270),(1214,702630265642000443),(1215,8412710711340798935190),(1216,96768164479022),(1217,120410952949902),(1218,837728358858350635),(1219,34155991763778151293124625),(1220,702614872478982169),(1221,1035928531555958934),(1222,1099011915513651410),(1223,1094477526070509718),(1224,1094477526070542490),(1226,986402131606118542),(1227,1094495120471548054),(1228,1292583126337929242),(1229,1094498968963555482),(1230,6715263390866586460175),(1231,120410617782426),(1234,1855602349998571552),(1235,27808651491856696322809878),(1237,1292566082363932698),(1238,8634067138824709456076),(1239,11806479192865420607517),(1240,1294369),(1241,13356005721448725102666),(1243,1094503917571096746),(1245,134702725243050),(1246,1292586425275514912),(1247,29319698112917294823981070),(1249,133603280773274),(1250,68916704768358342830153928),(1251,1040428282691272873),(1252,1040449725517127830),(1253,12765709902292852490266),(1254,927828391167139870),(1256,1099011914909311159),(1257,1179681),(1258,29319845736439718850330655),(1259,100616052662426),(1261,12617998506),(1262,1589814654229102662),(1263,29319698112943136233275424),(1264,133605830877365),(1265,29319698112917294823981078),(1266,13577312604388730871887),(1267,1044962120432017454),(1268,130306826453197),(1270,1058470170803519662),(1271,927827290380312637),(1272,10551893412126692392977),(1273,133605831123154),(1274,113259362132049),(1275,2974049),(1276,114859759342597481028821024),(1278,34156139337730741036646417),(1281,118761685926067),(1282,4612122915974116999197),(1283,8296213655892576140887563882840074),(1284,34155991763778153507848224),(1285,123617277192009961460531234),(1286,8486475169637500305608),(1287,134155989614649),(1288,8523382168583667310797),(1289,1002758937318736161087940681743),(1290,8560329705974331457736),(1291,118209849516210),(1292,111225344855148633803726895),(1294,1562802403186180128),(1295,14161477815),(1296,122408351372412926619615298),(1297,1094492921045336214),(1300,118210050850999),(1301,12214730839),(1302,133604757135541),(1303,100063074852921),(1304,117269494144196338226946082),(1305,133604757119154),(1306,29319845686895725909377038),(1307,1040456872678252748),(1309,29319698112943135964528654),(1311,1288112508703596570),(1312,1040450275608510671),(1313,37781330205425513064038426),(1314,1418702609883824188),(1315,96718234826095206831693841),(1316,13423141001),(1317,13577366650333038387277),(1318,4612172457219889520669),(1319,15680295474736128606282),(1320,8523422700980246495377),(1321,14564376781),(1322,8412701700842472407194),(1323,12214525976),(1324,1950076232918024206),(1326,3579078221848289452046),(1327,133603012305055),(1328,1059731987518848873676346228762),(1330,1878069771875614780),(1332,4612208486017445355549),(1334,129207784661199),(1335,534855082268526168386226962446),(1337,19647258430245742634549270),(1338,927841585306673206),(1343,7600878300365559554063),(1344,1094478076094898330),(1345,1094495670428696791),(1346,91282459710525253729247246),(1347,13577366650333239771216),(1348,4612203982417885093917),(1349,128649974718551),(1350,10551893420373096783894),(1351,8412701696994047139994),(1352,118207567044691),(1354,12765709898993713274909),(1355,1094503364862263450),(1357,1094478076094898333),(1358,34458075464566542386429992),(1359,2744641),(1360,11806353092076122865689),(1361,14020088509751939129436),(1362,118761684885575),(1363,1044962122311327951),(1364,14497276102),(1365,1558361475721682970),(1366,1058448728716075162),(1367,127008761372873),(1369,123616834470152191827386402),(1371,12987070831177098764368),(1372,31738066224962816010682402),(1373,37783211944481459865616416),(1374,37783211944482009621430304),(1375,1445708812874612768),(1376,10551929453568162258958),(1377,819708464737247286),(1378,871610736541905742518072639502),(1379,86441406191725022686732313),(1380,130567567578587403869487118),(1382,29319845686869884500394006),(1383,122407096840658888262115334),(1384,101167351980187),(1385,12349530267),(1386,777500098112323837167787278395),(1387,13577366650333038239821),(1388,6715317473095985897526),(1389,1094477526137757862),(1390,14020088505352482938909),(1391,11806208973589042167833),(1392,1026942225773822109),(1393,122105197422654854925770786),(1395,102816485294234),(1396,123314123386405014953541657),(1397,37782916796570231252451357),(1398,8560329705972183711912),(1399,824254950418817166),(1400,12482723873),(1401,127008023060630),(1402,125358889951436),(1404,1058449279075868826),(1405,124807925784691),(1406,120960977617053),(1407,1445717610041507888),(1408,11806479192865622065184),(1410,37782326473739374294351901),(1412,102816619479190),(1413,118210050842790),(1416,29319845736440270149992480),(1417,8670987648019868508330),(1419,10551947455322220896270),(1421,1360178899908419598),(1422,69823878784448976383066262),(1423,19647258443765338347929626),(1424,103915862761628),(1425,1035948325248549047),(1426,1094498968963571890),(1428,1040432681274695830),(1429,1040455772025569454),(1431,118210050654367),(1432,1040455773166624934),(1433,601708682971479263127449272524),(1434,8523413693780991590574),(1436,125908511481958),(1437,96718234826095207838384153),(1438,1044962121573064870),(1440,1058470169796755610),(1441,463043377573595008880301309966),(1442,120410684514446),(1443,100615985512590),(1444,16376553623),(1445,129207784546474),(1446,15435751488),(1447,15436791872),(1448,12214657088),(1449,15436529728),(1450,126457663111246),(1451,15436529760),(1453,15436529776),(1454,279803768576604378913216659487),(1456,15369650290),(1457,15436791990),(1459,7600896314770914394139),(1460,837756402579406875),(1461,12987070831177165439005),(1463,119861130215514),(1464,15436791920),(1466,15436529788),(1467,126456052301854),(1468,12322934001327489499150),(1470,927828388952268815),(1471,103366643802285),(1475,98967590600768),(1477,1040455773099507878),(1478,1094503917638443174),(1479,102816753819818),(1480,1058472916629209118),(1481,837765749569536142),(1482,927820692370874383),(1483,119857237205085),(1485,111234162421339913628229664),(1486,12322906976431257542726),(1487,12322906976431257542670),(1488,118208238706845),(1489,1094501167718318230),(1490,1040455773166624953),(1492,7600842272125008134288),(1493,846779545021571226),(1494,127008760971369),(1497,819741997962567710),(1498,100066162270238),(1500,86867928686625),(1503,126454441336862),(1504,12765628834750780792858),(1505,990912328639144093),(1506,133605092688055),(1509,968376736504078478),(1510,115459191160925),(1512,279807093454708262015361998880),(1513,12987016787981637378080),(1514,73450914556265487358607560),(1515,8634058124475004092475),(1518,309519165923789313519502458912),(1519,100616052662429),(1520,133602945056927),(1521,13356005721448725102634),(1524,932346290217803935),(1525,309519165923789311318398599185),(1527,13355924648408021327914),(1528,1058442681200779430),(1531,124806650757288),(1533,120410080772283),(1534,1099011914909573335),(1535,123615100178952994213257226),(1536,990912328102273181),(1537,68915671624569631903293594),(1538,1094478076094898346),(1539,34156139369260889183739936),(1540,1058470169125691562),(1541,104576695564622343550132250),(1542,1040432681274720431),(1544,117658348314654),(1545,1040418382992457758),(1546,8523364137141049614495),(1547,124806986391724),(1548,981863890114289680),(1550,126458467868762),(1552,126456320385082),(1553,981897975645864011),(1554,128658296430698),(1555,819754099772031091),(1556,96218407903275),(1558,225322920576877649162462814222),(1559,85769423691837),(1560,15436529688),(1561,126458468417626),(1562,15436529779),(1563,119858982183002),(1564,12214755424),(1566,963872585442344983),(1567,98967590600800),(1568,1035926881885814886),(1569,981870488190181403),(1571,117661569540174),(1572,8966144560948835467414),(1573,279803768724178316658479456278),(1574,12322780866295170981919),(1577,1094498966815842487),(1578,133604757151922),(1579,279803768724178326555694850080),(1580,11806425149670160719904),(1582,11806208974138932191257),(1583,1585388571379499040),(1584,309517351944682983435171766286),(1586,9664077871),(1587,197919140020263),(1589,23878056036510077672480790),(1591,2398328957001978265617),(1592,16242098231),(1593,12322861933837510909966),(1594,11806970107764993884208),(1595,109412398870107956040917039),(1597,14497276083),(1599,133055269535772),(1600,129207784399023),(1601,133605830910135),(1602,100615380738087),(1606,11806618804453869215776),(1607,37782510941182860168790047),(1608,23878388113937700028153887),(1609,1053955570891857998),(1610,117658213605404),(1611,1053962166686457949),(1613,1026919682966642856),(1614,10551803340134145040398),(1616,1053944574902657067),(1617,7600896314764337471503),(1618,129204831371294),(1619,129207985717422),(1621,7516987425),(1623,98967590600816),(1624,133056343687246),(1626,15435980864),(1628,927827291655610446),(1629,85769423954013),(1630,117656066465881),(1631,15436791932),(1632,8043708236831480209423),(1633,128656685768782),(1634,85769423953953),(1635,14020579451587936239676),(1636,120410617757847),(1638,981886981669904411),(1639,46849454574777929994330134),(1640,1053944575707963435),(1641,15435980912),(1644,15436054643),(1645,69823878775441777262977166),(1647,810742502202245148),(1648,128658297241706),(1649,117655261159513),(1650,702640713217220636),(1652,128657222615129),(1653,126458199769116),(1654,309519165923789306921090285597),(1655,963856088674541596),(1658,86871888494625),(1659,127005942538286),(1660,12987070831177367224352),(1661,8043428996612623147089),(1662,73450730016758360065032392),(1663,1094495670428688586),(1664,777488611213829415970521333810),(1668,1035946124346056878),(1669,15827815375332908326944),(1670,116010759012502),(1671,100949475383920686996774982),(1672,788217356434489494),(1673,13614206068893428342816),(1674,8670987648569691291822),(1675,102816619511962),(1677,1035914782559707169),(1678,16309305499),(1680,11806749441829015871520),(1683,8966144560948835704986),(1685,68915671633582329186009230),(1687,8117553800062038524103),(1689,13577312604388730609711),(1690,133605160050847),(1691,79172353925153),(1694,6862837375893064073265),(1695,1414215499172503602),(1696,1040432130646196270),(1698,126456320933946),(1699,264946674421302480245042307086),(1701,68173412163607),(1702,12765561280206010277919),(1703,15435563063),(1705,37782879758955350617096239),(1706,128658296979562),(1713,14056981969858187427872),(1716,126456051802145),(1717,114856586921469712085499963),(1719,126456052187152),(1720,29319845682389375690997777),(1722,97022716900882642953830431),(1724,917537),(1725,15348200029416728420384)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2539082 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa2c01381c105b9 0xc440e44885851a 0xc460cd8bee8393 0x1482157c2af0ab5) (w 0x8dc1e1818d08ee 0x1a7c08a87729123 0xaa08ac7750dca 0x9f43cd48c58a6e)) (q (w 0x4843df48fb8d9e 0x1c7c08b86fc8243 0x11361cc844c822f 0xa7a3dfc20709fd) (w 0x72423143118622 0x18cc16582c908ca 0x16542c9858f0bbe 0x25dc02b41c98552))) (q (q (w 0xd3c1ab84c680af 0x73e11b81ce86af 0x2c2263c4751a39 0x5122c7c2a912ae) (w 0x245e231890d915e 0x2256166889515e1 0x1aec368812f0d8d 0x2516522828e923f)) (q (w 0x93a4a3c5350ec1 0x14345f7424f836a 0xcc448386550846 0x7c414c87970b7a) (w 0x1e8c23d87a9174a 0x7d44698017049e 0x66c5148b0b02be 0x140c4a380370f3e)))) (q (q (q (w 0x29c5844299821e 0x8cc12782a091a7 0x93e3cf88d31452 0x1e6c49a82330c79) (w 0x1e9c1278d170532 0x3122127c0a70376 0x235214cc79f0146 0x2d3c3d3c4751156)) (q (w 0x2ab214cc0d70532 0x1e9c3d048d38472 0x31223d3c3e70a6e 0x11d4592807b098e) (w 0x24d63d387990f3e 0xefc29f8b2316a1 0x24d43d087a70f32 0x1ea41588abc928f))) (q (q (w 0x218445f84390f3a 0x265c4ba85230812 0x1fc03c877b0a3e 0x251c06886e901b6) (w 0x1e9c3cc83bf0532 0x2945a84299926a 0x151c5e247a78f42 0x1d841e182370a3e)) (q (w 0x1e9c20087a10a72 0xecc0a345478786 0x2f04211800f0042 0x23fc45d8b9f06f2) (w 0x86426e400f8662 0x1524253402189aa 0xece06184288433 0x13763d28c6512f1))))) (q (q (q (q (w 0x1e9e1028039030d 0x1be201ac13b0069 0x206a09dc81d056e 0x1c7a40dc373031e) (w 0x27b249ac6b50072 0x16b440e4947867e 0x1ed440187f90f16 0x13ce279802a92ab)) (q (w 0x20e61db88391081 0x1e7435184590f49 0x256e1038a0892af 0x257e03e80790a7d) (w 0x1d344b3cb7f002d 0x264e1648c8d0546 0x26cc23588ab0ffd 0x10e4095832b1136))) (q (q (w 0x2f4c67c84630de2 0x177c2f38695115a 0x1bf437487011326 0x1aec6778cdf026a) (w 0x1ba413b8283050a 0x19f437c49a187ce 0xafc51687fe9347 0x28a411788430dde)) (q (w 0x8be119827100fa 0x285c677891719d5 0x1ba43a686fd0de6 0x102448b46ef845e) (w 0x31fc33e8c7b0df2 0x1bf437986ef046e 0x8be11786e90e9a 0x8bc08889d7117d)))) (q (q (q (w 0x8be5698a1f179a 0x5a33ec135123d 0x9841ea44c5898a 0xf442f08595076e) (w 0x1bcc37885350dfe 0xaac143822f0dca 0x1aea1eac6e90e02 0xaac11786e50856)) (q (w 0x3252377c6e90e02 0xf7c1f285510642 0x2d4219899f08b6 0x8bc37283c50dde) (w 0x3dc08543d587aa 0xf561ea822f0dca 0x2d408780a31929 0x177c2e7828f07bf))) (q (q (w 0x66c35d827d0592 0x5c34c804903f2 0x1bf40ff8207041e 0x1c04155822f0dca) (w 0x1bbe1ea86df0dd2 0x7e40cd83df1485 0x1ba4380822f0dca 0xf0c1188a3287bf)) (q (w 0x14ec29a802b0dfe 0x85466f87ff8dca 0x8bc02483df0426 0x26dc1b08af487bf) (w 0x1bfc37c88f71a6a 0x14e437d819b0056 0x16b4131853b0a6a 0x1b9437586f50dee)))))) (q (q (q (q (q (w 0xcac3c0889a86c3 0x10e4444812b168a 0x17ec05585ed0de2 0xd8400b83df0d32) (w 0x23fc11786fd0de6 0x22b42f289210bbe 0x1ba43808b010bce 0x19f41ea86df0dde)) (q (w 0x2afa1b0c6e90de6 0x33bc03e82c9179a 0x2eac59781090546 0x1bcc374867d01aa) (w 0x8bc64a86e487ab 0x2d0c041890487bf 0x5c3768207072a 0x43c68880370096))) (q (q (w 0xf5409f83df0146 0x1b9437e86bb04fa 0x1ba433e80d5045e 0xf7e1b086e70de6) (w 0x42c3ff82391285 0x1b9c11786ef8dca 0xaa1b0c3df06c2 0x20429d810b1446)) (q (w 0xf7c1b0807f00f2 0x1a32085c22f0dca 0x1bca117c1ff040e 0x1bb21b0c6e90cfa) (w 0x22b41d5846508be 0x1bf437989930bce 0x19f408582770dd2 0xf521efc6e90de6)))) (q (q (q (w 0x62c6958049027e 0x42c13b86f719be 0x117e06a893e87ab 0xf7e08583df07aa) (w 0x1a3608582830ffd 0x238437ac9710df5 0x2dfc2f082a3124e 0x1ba438086fd1326)) (q (w 0xf7c45f810b04ee 0x1bfc29a86e487bf 0xafc66f88c9050a 0x42c2a1868d07be) (w 0xafc49386f487bf 0x7b40cd89db0546 0x11941c58385006e 0x179c42788e1115a))) (q (q (w 0x21dc37685df0bc2 0x9dc38086f318ae 0x5c37482070216 0x1bcc33e86fd07be) (w 0x2cf4677468d8dd2 0x594231815f0df2 0x1bb442788ad0cf6 0x2cec32985df0bce)) (q (w 0x66c37286bb026a 0x81c3468b8f0506 0x1bf437983df002e 0x596085854b0dd2) (w 0xdc02681ed002d 0x13dc26d83850336 0x137c376838b19ca 0x156c1d584650df6))))) (q (q (q (q (w 0x213c47088ad12e2 0xb242ef85e10bce 0x9dc38086fd0de6 0x594374874d0216) (w 0x59637486f30cfa 0x59421c812b172d 0x100463f41658de6 0x1fc03c80810a3e)) (q (w 0xf7e085854d0a86 0x24fc4a182330ddd 0x43a1efc10b07be 0x1a6227bc0d900f6) (w 0x1bb444d804b0bf6 0x13dc195803716f2 0x272c37880d91286 0x179447f88bb1242))) (q (q (w 0x1c0437e86f30bbe 0x13de0b2832b0dd2 0x32344c983d5002d 0x42c13b86e909ee) (w 0x42c1ef845f07be 0x31ec63886e487ab 0x250c2a682330472 0xd841ea80b5127e)) (q (w 0x2d2436043618216 0x14d401586ff07ab 0x42c2a685430a76 0x2aa467743df8dca) (w 0x1bf44188bd305da 0x4d40b2832b0a9a 0x179c45685df11fe 0x9dc37986bb1542)))) (q (q (q (w 0x1ba41b0874d0216 0xd8629886f882cb 0xac07485c51345 0xf7c0b286ed1342) (w 0x42e085854d0de6 0x59643b88af17a5 0x26321efc04b07b1 0x319c0f7445f8a82)) (q (w 0x160227bc2090a02 0x98444c45438556 0xaac2a1884104ca 0x152e05c82ea84cb) (w 0x30c22c0c09113c5 0x18d2329c25b0252 0x1a364a7867d90da 0x1a66290807b1745))) (q (q (w 0x1b06172841719f9 0x1182030c2ab00c1 0x33fc21c84530d1a 0x102457a8341103a) (w 0x14e43e48395100a 0xefc34c847716b6 0xac29a8007050e 0x2772230c25b0a76)) (q (w 0x1b5402b83ab0656 0xb8c22d8d3501a2 0x2a0c50682ed0872 0x1f241ca84611056) (w 0x14ec01583bf16b6 0x1fe429a800704b6 0x257c23b44618a72 0xefc4cb88d10d1b))))))) (q (q (q (q (q (q (w 0x194c33e8b6a8d33 0x33fc57086f9129e 0x106457a833d103a 0xa1c23086990812) (w 0x1c29d802b100a 0x118629c87f90a6a 0x19d423b874310c1 0x118417284170d82)) (q (w 0x1c29d802b077e 0x1843d044618a6a 0x96c6b487f880c3 0x18461846538a72) (w 0x2102030c63f0bd2 0xf442a185e10baa 0x1c38d8d1b0186 0x96c2308c330a6a))) (q (q (w 0x14e440e87a10556 0x14ec1ea802a8cfb 0x210234cc535000e 0x18423146c18122) (w 0x10fc34c84090ca6 0x96c2308c330ff2 0x19f2030c539103a 0x14ec01587f91a6a)) (q (w 0x150429a80070a72 0x28c4e4406180c2 0x6945f783c688c3 0x1f2c01e86b2878f) (w 0x1aea1e3ccc1078e 0x23ec13e828d017a 0x17a42b882c904ba 0x2f5c23189150c7e)))) (q (q (q (w 0x11d42048653924a 0x19f60308535000e 0xeba230c3c308c1 0xaa34cc4870146) (w 0x31d2359c53b0146 0xf1c325888f04be 0x18cc2f488d90d2a 0x22cc63284670c7e)) (q (w 0x11ac2048589050e 0x1a6433e80c908ea 0xac359806108c2 0xf1e29a80070a76) (w 0x1b2c3cb8a470d4d 0x17a447f837d0f9a 0x22cc233863f0c66 0x5c0de80370092))) (q (q (w 0x101c17684a5078e 0x11d423086b30786 0x1841438535000e 0xf1e29d802b0812) (w 0xb34413820f0d71 0x40c34b4589876e 0x9f436c86dd0dae 0x2e743cd464b8b12)) (q (w 0x1e7c3d18797075e 0x260c0648652875f 0x272422f8409021e 0xac1e180610146) (w 0x19f629a80070a76 0x17a447f864b075d 0x22cc233863f0c66 0x2724176867d0092))))) (q (q (q (q (w 0xf0c051840708be 0x10240308535000e 0x336a1d7c53b0056 0x86233ecb39009e) (w 0x24f21fbc45f07ee 0x194c09c8b2b07f6 0xf1c12d840900c2 0x28c58e4653875e)) (q (w 0x1a5e1df80d7123a 0xebc59a83f70ca5 0x1c1e380610d2e 0x96c29d802b0a6a) (w 0x1ea426e87a28ca7 0x17a449083f70c96 0x22cc233863f0c72 0xebc00b8b350ca6))) (q (q (w 0x18429a8007078e 0x96c29d802b0812 0x17a459d879c875f 0x20040c183c78cb6) (w 0x1ff400b8b350f86 0x1a5c3f287fb0da2 0xebc29a800700c2 0x192e12d853b0056)) (q (w 0x12409c80a30219 0x1ab4081879c8ca7 0x1bcc32986a79166 0x308c4008647149a) (w 0x1a5c3f2864b0cfa 0x18429a80070a72 0xac3fd87fd082e 0x1ff2325c3af0a76)))) (q (q (q (w 0x20043fd84610d4e 0xac29a800700c2 0x1bcc32983af0a76 0x1ff440084e1149a) (w 0x1f943fd84611846 0x1c030864b0d32 0x14ec01583af0a6a 0x6941e384cc8ca7)) (q (w 0x1a646118653002e 0x1fec325846b08c2 0x1ff40308535000e 0x14ec01583af0da2) (w 0xebc23a83f6875f 0x14d4003853b0056 0x2ce42a543af80c2 0xebc69a43c78602))) (q (q (w 0x14ec0158535000e 0xcac21c8a3487ef 0x10ba2a5c4370866 0x164c195863318be) (w 0x152c05a80ff0d0a 0x192e0db89ba8a97 0x2ba2329c24d11b9 0x5bc584467d8ad2)) (q (w 0x6540c484aa8d2f 0x93e06a824e8313 0x5bc22a890911e5 0x8dc353c8dd00fa) (w 0x1aee114815c8d67 0x6ac353879f1812 0x1a9c3cf86ba8dab 0x12842a784028d77)))))) (q (q (q (q (q (w 0x1024043879c8807 0x15417684010222 0x100c02987971222 0x1e9403d80831392) (w 0x1b5435d82130e0a 0x1a9c0b78913006e 0x8a464d40558356 0x1a9c3cf81ab00aa)) (q (w 0x6cc142815c80ab 0x15423681f7049a 0x1e7c35386b311e6 0x143a02ac74502de) (w 0x8a63a2805508f6 0x100e280839f0f39 0x1d423588ab0f35 0x143e0cd87a917c6))) (q (q (w 0x1d41c084370f35 0x100c25787a91222 0x5bc28781f703fe 0x22443cc81cf0f46) (w 0x165432a807d00aa 0x46c08085971242 0x8dc46e808d0d8e 0x1d14027870b0452)) (q (w 0x2f8402940758f4a 0x8a43a2816f00ea 0x10245f540758d46 0x1e7409685510f52) (w 0x64460685150d46 0x1e9410d84a9032a 0x74411480550f46 0x1d40fd81ff1226)))) (q (q (q (w 0x24fa03ac74502de 0x2b6c4c78d2b00f2 0x15401b879f037a 0x1d140b780750452) (w 0x8ac1418c0c80eb 0x1d141098215170e 0x22fa08dc0750452 0x166c080811101da)) (q (w 0x1ea427084c90cb6 0x305c0e981d50f4a 0xdc0cd846d0f46 0x1540e78be10e16) (w 0x11ac46e8071011a 0x8a411b84551716 0x5bc0fd804d03ee 0x1d63a280750236))) (q (q (w 0x223a076c0bd0dd1 0x6f400b411b98ca 0x65610e8c0c825b 0x27c20e7c2ab0db9) (w 0x1b320e8c03b10ca 0x10f447141d58a76 0x2e840ea42138876 0x2ee40888bdf0d86)) (q (w 0x2cca0eac6d1123e 0x86e229845115ea 0x1b1a114cb25000d 0xf44003440383aa) (w 0x1a7c01d876487a3 0x1156290800688a3 0x135426b832b0e41 0x13563aa80068953))))) (q (q (q (q (w 0x331a26bcba3000d 0xcc440f450f93de 0x30c155828c8a2b 0x1a9e47b80068a43) (w 0x1a1dfc3bf000d 0x8c4003422b8456 0x14b629680068463 0x1a28dc51b000d)) (q (w 0x11d4003451f8a3e 0x8e611c800688eb 0x1a23dc50308f5 0xee400345138a26) (w 0xeee1dd80068773 0x1a1dec3bd000d 0xf0c00343c5878a 0x8d611a80068787))) (q (q (w 0x1a295c52b000d 0x25dc0034237846e 0x11e628184788d67 0x1a35dc99b000d) (w 0x28b400346cd931e 0x1bb642680068dab 0x1a377ca5f000d 0x19d400346838d06)) (q (w 0xfbe1f780068ceb 0x1a378c82b000d 0x190400346f595aa 0x5ce0b980068c83) (w 0x1a37cc725000d 0x18dc00346ff9232 0xca619480068c6f 0x1a380c9c3000d)))) (q (q (q (w 0x2f5400347219192 0x1d0e5fe80068e4b 0x1a3a2c9d1000d 0x2b6c0034755980a) (w 0x1e7e43880068f03 0x1a210c421000d 0xc8400347ff932e 0x20ae62480068643)) (q (w 0x1a426cc53000d 0x1344003486593c2 0x21b64db800689a3 0x1a0d1c1a3000d) (w 0x140c3ed42df85be 0x21c62818cb08fb7 0x1a444c8ab000d 0x347400348999a4e))) (q (q (w 0x22ae4ae80069137 0x1a457c8d1000d 0x33fc003487590ea 0x232654d8006917f) (w 0x1a468cb33000d 0x2a5c00348f39a6a 0x23ee4c8800691ef 0x1a128c50304a1)) (q (w 0x23a4003491598aa 0x140e281875a91d3 0x1a3adc909000d 0x2e3400342498492) (w 0x245e54080069213 0x1a0c7c18f000d 0x1d24003409b8136 0x6ee0dd80068e93)))))))) (q (q (q (q (q (q (q (w 0x1a0efc1df000d 0x63400348e791ce 0x24664f98006831b 0x1a48eca83000d) (w 0x2244003405780ae 0x16ae2d580069123 0x1a098c131000d 0x1464003469d8d3a)) (q (w 0x131e26380068a33 0x1a230c461000d 0xc9c00342998532 0xf561ea8006864f) (w 0x1a469c8d3000d 0x1a6400340e981d2 0x247e64180068d33 0x1a22fc45f000d))) (q (q (w 0x151c003492797c2 0x1e10d80068a8f 0x1e3a10dc82f0675 0x69433d433b90fa) (w 0x20be3c187ef0fda 0x28459484a30ddd 0x2841bb827490fb 0x1f5444884d686ef)) (q (w 0x4fc29b853108de 0x284086810f0192 0x2b44141815d0ff2 0xddc0b78169021e) (w 0x1f521bbc0a10fee 0x1fe429b853109ae 0x1f542a68400927b 0x237449380830a66)))) (q (q (q (w 0x13c050893d02de 0xf621bbc37710fa 0xc345ce47d5809e 0x18cc60388ff001e) (w 0x1dcc3bc846509c2 0x1dac3b287690eea 0x14c429a87630e4e 0x21f61df8932801f)) (q (w 0xf8c07382570115 0x1c041e18401010a 0x2160518b2f0472 0xa82045c0d50a6a) (w 0x1641198b0903ea 0x35404580a3021e 0x35c1e08b1c81cf 0xf8e093810a84af))) (q (q (w 0x1e8c3cb82590dd1 0x1e6c4178016927b 0x13fa417c15f02de 0xe7427c415782ae) (w 0x75609a81d489f3 0x1d7a49fcb87187e 0x343c3b249438a6a 0x1d824a7c7730eea)) (q (w 0x125406fc01701be 0x1dcc0368760892b 0x2bd43bc8775092a 0x238431f85e90ede) (w 0x1b0c09484630c6a 0x1dac20484390dca 0x125626f855680db 0x22ec54a89610ed1))))) (q (q (q (q (w 0x2dac55e86330a0e 0x10243bc82b7089e 0x1c1c089806d0dca 0x1b63b0876b01ce) (w 0x18fc2f480df0ee9 0x1dac094877916d6 0x1b437284090d86 0x25c405d82dc80db)) (q (w 0xa2c14682070416 0x14243ba857111c2 0x5fc31f86350a4e 0x28141798b6b157a) (w 0x10243b6812f089e 0x1b43af86e50552 0x18c43b0876b0ef2 0x3bc1b18af480db))) (q (q (w 0x1dbc6008bc300ee 0x2b8205dc06d01a6 0x1dbc31880bb0832 0x25b43b040bb80da) (w 0x3c228805d11de 0xcc465869f1166 0xb41b1836f06d2 0x30d421f806d00e6)) (q (w 0x2bd467c863f0afa 0x47c20487790ede 0x1da436185330056 0x912016c76b0176) (w 0x2c443ba832b18b2 0x2aec2ad87610a0e 0x18fc2f4843f0546 0x1ce67c863511c2)))) (q (q (q (w 0x1a7c0af81930955 0x4cc0f882ed03fe 0x66c023892303da 0x3c47784db002e) (w 0x232c3ba8765072a 0x20cc1b5835f06da 0x23fc57a8073005a 0x18fc3198c3511b2)) (q (w 0xac3bc843f19f2 0x1da4361811f0a66 0x1dac204876f0176 0x47c187400f8e0e) (w 0x2b1c20789bc805b 0x2ee10e851e80e7 0xb6361802d0ed5 0x41a06fc88315f1))) (q (q (w 0x23fc0e841078192 0x11d464041138b26 0x3b6076879a8253 0x100c1f189890f39) (w 0x31641038afe8327 0x226c03d882a83a3 0x9163b782298452 0xdc53f81bd0e81)) (q (w 0xd043b281df0d0e 0xc7c1f082eb067a 0x101c3ff851f05da 0x35c03c807f0e0e) (w 0x10cc19580b50346 0xefc3b7802d117e 0xa3429180ba8347 0xb43af82b1157a)))))) (q (q (q (q (q (w 0x15c05a86f90ef2 0xefc57083f90dca 0x2f4c31f85710872 0x1d943b781a30ed6) (w 0x1dd420c802d0812 0x23405186488177 0x18fc2cd842d1056 0xb43b7876b08c6)) (q (w 0xdc0d184390812 0x3fc06b870685bb 0xdc16e86b3016a 0x18fc2cd8833015e) (w 0xb43b7876b08c6 0x2ec0d184390812 0xefc520868c815f 0x2ee05787ff048a))) (q (q (w 0xb7605780790ffd 0x118c1d5841109dd 0xc7e319868908ca 0xc7c47f88310ee9) (w 0xb43b1876d0ef2 0x12fc17681a30872 0x11d418283090eca 0x1b0c19580bb0de2)) (q (w 0x1ec28f8523048a 0x2bc3ff82dd0d66 0x1dd216ec76b077e 0x156434888ad0756) (w 0x2ec3b28439005a 0x2b8437282b10ed6 0x91423b82ff0ef2 0x68c3b780af0de2)))) (q (q (q (w 0x87400e830e860b 0x1d7c18285230a3e 0xefc3b187270eda 0x1de43b58ae10dca) (w 0x1bc4122847705fe 0xb740d1876f015e 0x2bc3ff82dd03e6 0x2bd401540af8176)) (q (w 0x294c05dc76f0a66 0x7ce59a8c348347 0x7cc180831b08f5 0x7ce61a82e710d6) (w 0x91647f8a8506f9 0x282425781710955 0xb41ca81ff0312 0x256c25784aa82e3))) (q (q (w 0x4e403287611492 0xdcc016803714fe 0x81c3b04065872a 0x194255815f03de) (w 0x23643a082e302e2 0xda40168bd30c7e 0x29fc09c810680cb 0xbb41fd837d006e)) (q (w 0x1b41d4854900ca 0xdcc61a87410176 0x2f4c31988ff072a 0x102401687750ed6) (w 0x19c52484aa80cb 0x2924037406780d6 0x21c17684ab0eba 0x61a033c067006e))))) (q (q (q (q (w 0x1d843838a7f040e 0xcc2a480670272 0xb8c3b187270eda 0xb45e9863f06e6) (w 0xf2c27b40678812 0xc64276801f005e 0xf402e805f18e6 0x1a7c4c3820913fa)) (q (w 0x23fc490806500ce 0x18cc31c88d90afa 0x10241ca8bd30c7e 0x1dac03680dd005a) (w 0x1de43a080bb069a 0x2cf200fcc350eea 0x18fc25788d91636 0x1a7c22c89870412))) (q (q (w 0x102466d81f3006e 0xb9c3b5876f005a 0xac61a87410176 0x1d92017c7750a66) (w 0x2fea00fc02f003e 0x277c3b4832b1106 0x12bc25382ed129e 0x11ec16384e10eb2)) (q (w 0x18cc47f83950ee6 0xb43b2877517a6 0xd5406780de805f 0x18cc47f802f036e) (w 0x30d43ba839517a6 0xbe3bc802d0eca 0xbc0268cdb1869 0x1dbc204841b027a)))) (q (q (q (w 0xb9c171876b00da 0x3e007801f0176 0xa3414881c30359 0x2b0c6a68bc10a22) (w 0x15c445d85670b6e 0x1dd45e9863f0c66 0x336c3b280450082 0xb43b18727006e)) (q (w 0x30d406182e70ede 0x1c1c007875f0346 0x10243b580bb03ca 0x13466d402f803e) (w 0xe541cf87650d3e 0x30d401789bf0eea 0x1dbc01684090186 0x7c05d82e70ed6))) (q (q (w 0x68c007875f0e0e 0xe2c5088a74805f 0x17e01683d280bb 0xd04284849506e1) (w 0x1963b68773110a 0x217410c832b1a5d 0x19425f84e108f6 0x834107869f0066)) (q (w 0x17c3b08adf0556 0x114c36181e50ef2 0x18d4470857100da 0x119c31f85e90eea) (w 0x2ec00f81a300ba 0x30d43b58409005a 0x3c3af802f0ed2 0xd740688a54801f))))))) (q (q (q (q (q (q (w 0x1b4171876f001e 0x3e01787690176 0x25f43d4401f80b2 0x7140d7402f8e9a) (w 0x11c5e5871880bb 0x22e400b84a9006e 0xf2202fc48b090e 0x121c29a876f1142)) (q (w 0x56c0ac81550912 0x239c0418b6080cb 0x56c0aa893e80cf 0x194033406b82b2) (w 0x1bda036cca700cf 0x4bc453876f17be 0x81c2d68d530222 0x1b44048067002e))) (q (q (w 0x1ecc23e878911ca 0x5640ad8155170e 0x2042033c80d0fee 0x9dc47288770ada) (w 0x2e1c244848d0aa2 0x20340ac815b02aa 0x2484408881480db 0x1b42048bd30c72)) (q (w 0xe5402f880900d6 0x1f644028aa70f8e 0x121c3a285330a62 0x19c3fb8489091a) (w 0x56c0aa8b87040e 0x2f4202fc80d02b2 0x2012035c43f09c2 0x17c3b78539018a)))) (q (q (q (w 0x22ac37b405f802e 0x239402d82a3056e 0x1d0c55387e90f8e 0x14ec29c87d9100a) (w 0x19440487450ede 0x1234243805f1172 0x5545c3848b0912 0x20343fb815902b6)) (q (w 0x1dc079405f80ce 0x19e42d858c80cb 0x1b642080c31331 0xbe017874d0ef5) (w 0x1be3568c1908c9 0x1e4a05dc5350ef1 0x3512062c7f300da 0x14ec02c40dd80c2))) (q (q (w 0x41e29a805881bf 0x1e943bd8ced0f51 0x4f6374879d0f46 0x55623388df07e9) (w 0xe7c4bc863b0155 0x30cc6b78b7502b3 0x56e5ab8b5b1aaa 0x1da43af83590ef1)) (q (w 0x5c6383802d0ed6 0xc720c4c05f05d5 0x17c4e241a380be 0x71602f8866835b) (w 0x2bd20aec05f02b9 0x17c41941f380be 0xb7602f8ae08523 0x2c72175c05f07b1))))) (q (q (q (q (w 0x17c1fc430580be 0xc6e02f8c028633 0x20aa18ec05f12fd 0x17c66d431f80be) (w 0xd7602f8a8e86ab 0x23421afc05f1131 0x17c528436380be 0xdae02f88e886d3)) (q (w 0x326a1b6c05f0979 0x17c435436f80be 0xea602f83d686e3 0xf7a1e4c05f0bc5) (w 0x17c00343cb80be 0xf4e02f8a36800f 0x95a1ebc05f0fa9 0x17c114425780be))) (q (q (w 0x8a650582c880bf 0x19541ecc9b30f79 0xf7e16a82d10b7a 0x13f413384970009) (w 0x1a542cd86650202 0x1ef427089b30cb6 0xb5416883df03de 0x99e16d82d705b2)) (q (w 0xeca1efc53b0f59 0x58a1d9c2d305a2 0x1b220b1c2d305a2 0x5ec0d143e1826a) (w 0x68e29c87b482f7 0x1e5438681250f61 0xfd60888b2f07c7 0xb340cf82b302ad)))) (q (q (q (w 0x17a42c286650596 0x26cc270865b0d2a 0x81c39682d505a2 0xfd43de85390f72) (w 0xfd629d87ad0f2a 0x11d429d85ab0f59 0xfd429a81a30f6e 0x354c3de41a38e8e)) (q (w 0x1d1c10381a30efa 0x66c5a543f58f72 0x1ef433a82630312 0xfd43db83ef08ea) (w 0x37429a8795040e 0x1df43a387b904b6 0x2cd20d1c3df0346 0x11d410c426388ea))) (q (q (w 0x1eac3db85c50602 0x184432b88311366 0xb3c3de81630c56 0x14d43dc82d505a2) (w 0x14e43da853b0f5a 0xfbe23a805e87bf 0x1714026899503e5 0x20c42fd87ab0d4a)) (q (w 0x196434a86130cca 0x1e541f787b71366 0xb3c1ef87af0f7a 0x14d43dc82d505a2) (w 0x14e43da853b0f5a 0x22220d1c7b10346 0x68c3b183df88ea 0x17a41f0814487eb)))))) (q (q (q (q (q (w 0xb4415589b30cb6 0x68c3b1879505aa 0xfd43db87bd0f72 0x68c3b1818f0efa) (w 0x1eb429b87b50f62 0x195416a83d887c3 0xb443d888310c1e 0xeec48c43f9859e)) (q (w 0xfe41ef87b687f7 0x1eb429b87b507c2 0xf863dc81a30ec6 0xfe60d18b230ec5) (w 0xf821ecc3d90f6d 0xf621fcc37307f2 0x195416a83f907ea 0xb443d888310c1e))) (q (q (w 0x5ea1ecc2cf0f72 0x26920bdc4390716 0xdc07f86410b26 0x1c34092817b032e) (w 0x14fc21c80b501ae 0x68c3b1879510c2 0x1eac1f083bf0f62 0xf643d5889107b2)) (q (w 0x5ee0d1876307c2 0x65e0b1843f1439 0x1ec41ca81d50a15 0x1ee43ca82d1059e) (w 0x7540cb43d98d92 0x63c3d887bd072a 0x1ee40bd87af0f2a 0x2e4a0cbc1a30ec6)))) (q (q (q (w 0x21940eb815d0702 0x5bc23a82df0646 0x1c341f1835283ab 0xb440de8927006e) (w 0x1df40bd87af05a6 0x5bc0d18763032e 0x65c0ea81a30ec6 0x14dc3da81a30ec6)) (q (w 0x13843de41d58f5a 0x19940f5800509fa 0x133432d869511b2 0xb6416a82d1034a) (w 0x65c3be82db05ae 0x1ee40d18795040e 0x62411b868283d7 0x1d3c34581d7067e))) (q (q (w 0x7ac3db847510ca 0x14dc3da81d50e8e 0x1eac0d187630f5a 0x7560d1876301d2) (w 0x18ac30888310f61 0x1ebc16882cf0766 0x7540cb877d02f6 0xf643d641978f72)) (q (w 0x241c21480b51126 0xb3c3d888310c1e 0x5ec3d782d305a2 0x65c38687b903aa) (w 0x1ef20cbc1a30ec6 0x183c48387b102c6 0x7540cb803706fe 0xb44167817b0f5e))))) (q (q (q (q (w 0x10fc1e087ae82f7 0x277c20484010f7a 0x4e4352839705ee 0x224c08480370222) (w 0x1d8c05382d1059e 0x1ee20cbc0c90346 0x1ed42e2840908b2 0x814059863f0a62)) (q (w 0x65c3d5804f0e8e 0x224c01b817b0f2a 0x42409c86a50222 0x68c3b180a70192) (w 0x65e29987ac8213 0x4263d8817b0212 0x2f2a0eac53302f5 0x81c30a80b3006e))) (q (q (w 0x1e5416882cf1062 0x1d1c0d18763014e 0x5120f5c7b901ce 0xaa43dc8831153e) (w 0xb3c3d581eb0efa 0x1ed40ea87ad05a2 0x424375812f0a62 0x1ec40d187630f2a)) (q (w 0x20c4e442a982f6 0x5ec29887b50552 0x1d8c0ea87ad014e 0x81449442a98346) (w 0xf2c3a380370d4a 0x9dc3ca88dd05d6 0x29c13a815f04e2 0x1ed216cc1a30ec6)))) (q (q (q (w 0x5ec16c82db8a62 0x1e5409781ea85b3 0x1ee20f5c1d50f5a 0x177c47f82f79062) (w 0x1eac0f5877d0c12 0xaa4138827705b2 0xb3c0ea87ad014e 0x424375812f05a2)) (q (w 0x1ec40d187630f2a 0x4be16d817a8213 0x23401b82eb032d 0xb4c168806d06a6) (w 0x424386812502f6 0x1b609787b10f2a 0x5ec29986210f59 0x7ae03687af025e))) (q (q (w 0x14cc1c588cb0f59 0x218405a8439159a 0x7ac046807d0a7e 0x424386812502f6) (w 0xd0c09787b10f2a 0x1b63be806d0f5e 0x6b61a081ad0865 0x7ae579835d05ba)) (q (w 0x2d405b87af0dd6 0x23434383530f5a 0x1eac41d80470a66 0xb44167877d00da) (w 0x1c34092817b05a6 0x4bc3d887950212 0x2cc10387b880db 0xb3c62680470c2a))))))))) (q (q (q (q (q (q (q (q (w 0x424386812505a2 0x68c3b187b10f2a 0x171414888ca816f 0x1d8c21a82919036) (w 0x1eac06d83430346 0xaa6036812f016e 0x1024588843f0f79 0x49416982d10b8a)) (q (w 0x1ec43ca81090e1a 0x1eac0cb87af025e 0x2de0bd82a9016e 0x166c2e28a8d0f55) (w 0x14cc31784090f5a 0xb4421f81631622 0x1c34092817b05a6 0x4bc3d887950212))) (q (q (w 0x20ea0b1c0b7011a 0x1c3409282d1059e 0x65e3d887950212 0x21820b1c1630f79) (w 0x58c3d783430522 0x2340cb87ab00fa 0x68c3b1806d016e 0x2943d6406d825e)) (q (w 0x68c3b180b783aa 0x494103826682c7 0x1ec43ca81090e1a 0xbac01b81978f72) (w 0x1eb2133c12f0f6e 0x1b40b1826703aa 0x1eac023819682c7 0x1c3403687b702c6)))) (q (q (q (w 0x30a4280406d8212 0x23fc32a8665099a 0x1eac41883950c1e 0x14cc3d683010f72) (w 0x1ec416a82d1059e 0x2284257832302de 0x1d8c0bd84bf08f6 0x4bc03687470346)) (q (w 0x2cf405280ac82c7 0x5bc056cb310b8a 0x65c17b87aa832f 0xb3c30a85330f5a) (w 0x1d8c3d8817b05a2 0x4bc03687470346 0xb4416782f6832f 0x1ee40f1867683ab))) (q (q (w 0xb2c15382cd0476 0x1df40d581ff06de 0xdc489886f03f6 0x1c3409282d70e5a) (w 0x58c3db848f0f2a 0x23fc33281970bd2 0x1d1c097816f03aa 0x1d8c08487b100da)) (q (w 0x7fc5f841ab8346 0x93414282cd02ba 0x23446e8b2904ee 0x1c3409281ab0202) (w 0x5bc3d887950212 0x1b43a381a30ec6 0x17a40b187b7025e 0x1eb2084c1970b36))))) (q (q (q (q (w 0x5ec2998d0d1392 0x4bc036874702de 0x4243d581a30ec6 0x1b60d18763016e) (w 0x2de02080c101fd 0x1ea2084c06d17fd 0xdcc25f81a5127a 0xc340148146825f)) (q (w 0x215c04389bf0026 0x1b41ca804716ba 0x51e42480fe8053 0x58e1e080a50609) (w 0x340ba417b8692 0x26ac07e417590de 0xb344ac86c4832f 0x33e431f85e905e2))) (q (q (w 0x4dc3a885ec8347 0x75605286208357 0x28406482531751 0x99e0938608849b) (w 0x117a148c3c30801 0x22148c2910786 0x245c61788270196 0x1f7c299853b0eea)) (q (w 0x3f2154c78f0546 0xb3e03681011426 0xbba168c6151589 0x24ac4bd42d380da) (w 0x18cc67c882685ab 0x1c7c44b82d78b26 0x2e423080371362 0x7cc20487fd0602)))) (q (q (q (w 0x24ea16cc7750db2 0x102438f812505ae 0xb6c06a808485b7 0x1e943fe87ef002e) (w 0xaf40da89da810b 0xa14141815c85b7 0x14a177c1b51452 0x5a17bc00d0a06)) (q (w 0x142428f432391ba 0x741588abd0a46 0xd040958439104e 0x1cec200840903e6) (w 0x20403f80791016 0x1ff408c80db0f1e 0x35c38f80d10dfa 0x14cc26342b180da))) (q (q (w 0xac615887df16e2 0x2b7c147817f0351 0x17a42b880b10596 0x32ec23141a980da) (w 0xcec0d4863f0693 0x202c39d808f0f4a 0x46406d878f016a 0x35c38f80d10dfa)) (q (w 0x164c31983488353 0x100420481a901fa 0x20403c80b5103e 0x1c7c06886fd0232) (w 0x133208cc2b101ae 0x4643fe41a99942 0x1e9419d842a8233 0x163c13081968563)))))) (q (q (q (q (q (w 0x2d429a84c71942 0xcec37e878f0e3e 0x35c3d2811701b6 0x218c2c7434981a2) (w 0x1e405a84c71942 0x1bf43c7871f00fe 0x34406b87a501b6 0xd2600b83490eea)) (q (w 0x14cc3ef81190db1 0x7944c541198692 0xd4e03f80790693 0x1ad41a184fb0f99) (w 0xdc0fc846f03ba 0x6cc2ef8593193a 0x9540c5815d0162 0x1e94138827504ee))) (q (q (w 0x2c41a980168163 0x2d444484770a3e 0x1c7c040807f00f2 0x45c37e80db0f1e) (w 0x14c406880d70f4a 0x1b62058cb5b1032 0x46446e87750562 0x36c03f8079016a)) (q (w 0x35c06880b10e3e 0x244465080168163 0xbf425c82ab128a 0xf942918189104e) (w 0x147c23a83470872 0x22244cf84370866 0x1e3c05883c5046e 0x58c3ef41178f4a)))) (q (q (q (w 0x1dd408b85330233 0xf4c1a341178162 0x17c359899f08ea 0x14d43ef83c502c7) (w 0x45e05881170a76 0x2dc45ad8cd306bd 0x6a400b418b8162 0x12e434489110d2a)) (q (w 0xb74195855905fa 0x1bfc21b89330872 0x11d440f852308d6 0x209c155818b1112) (w 0x2c41e282370a3e 0x182a0d4c78f0f4a 0x15c416582c902fe 0x1c37f41dd8bd2))) (q (q (w 0x6a43ba853b0fbe 0x4643ba41f98316 0x7e408cc5350a66 0x62c058811716d2) (w 0x2c408c411781ee 0x60431e41198316 0x21f44cf83d283f3 0x7e43ba853b0fbe)) (q (w 0x8e41e2845508ea 0x7e60c580b10232 0x14ec1d788f30fbd 0x1bbc11b891484ab) (w 0x1e3c1e282550eea 0x4640fc81170e3e 0x23f40d48cf4822f 0x46408b811103f2))))) (q (q (q (q (w 0x14ec0b187de822f 0x4641e281170eea 0x1f82058c0b10316 0x249a08bc7fd104a) (w 0x28c148411982de 0x21e4662846282c7 0x6a609c80888317 0x7e621f88b1076d)) (q (w 0x334a13ac5350ee9 0x9dc04a42b187ae 0x34dc4b68037012b 0xf2c1758a1f1a1a) (w 0xac400b8cd31392 0x2e8213ac2750f4a 0x3a45ad42b18222 0x9d613a83c31392))) (q (q (w 0x209417842eb96e2 0x94c088896d0ffa 0x1e9405887ef17be 0x111426885e0868f) (w 0xd1c37e80bd04ce 0x46441382770556 0x1e9429986ef046e 0x1f7c05887ef0db2)) (q (w 0x1f7c51582eb04ea 0x20940c5426784ea 0x28451542758ffa 0x99e13380a30fbe) (w 0x952175c53504a9 0x14ec29a87df0562 0x28408c84d684ab 0x5bc68689048563)))) (q (q (q (w 0x93401b82b119a6 0x28406487cd1126 0x1ff408882550eea 0xac613381391166) (w 0x17a413b896d0599 0x14cc31f86ef0232 0xac43ef8b710cf2 0x44409c87fd1166)) (q (w 0x1dd43d282670db2 0x9543ba8bdf04aa 0x62c548851684ab 0x1bf43f787fd04ea) (w 0x49c530862d115a 0x1b6405087a50676 0x95437e80bd050e 0xbaa05ec0b10fde))) (q (q (w 0x2f43ba87fd198a 0x22c3c740bd84aa 0xa8c49b408b817a 0x49e05e878f01aa) (w 0x29bc2dc83330b05 0x62c49c840915d2 0x179c42788ad03e2 0x1f3409382c90bbe)) (q (w 0x804129804b10f2 0x9dc0af892918ca 0x1dd45148b0b049e 0x5c08880370116) (w 0x28c0738b2f021e 0x1b6405887ef1016 0x1ff405e878f01aa 0x14cc0dd408b80da))))))) (q (q (q (q (q (q (w 0x2f43c780d50142 0x1f7c515808b0fbe 0x71c2fe408b8116 0x28ac3ef40bd8f1e) (w 0x49e6068016821f 0x1f7c41282d7093d 0x1e9409286d901d2 0x22c38f80b10fde)) (q (w 0x43e087818b8ffa 0x1864483834f084d 0x3f43148acd0b2a 0x47c2088413087e) (w 0x100404686d9104e 0x1c7c3f7880b0812 0xf0c1f387fd0116 0x3f2087c0b1021e))) (q (q (w 0x1b6408f809105ae 0x1fbc0c58775021e 0x1ff4045871f0162 0x62e03685c6821f) (w 0x281a12ac06d0ad1 0x1b42f8426780da 0xb5e03685f48563 0x17da175c06d11c5)) (q (w 0x1b42d0433380da 0xd1e036855c8677 0x92a1a7c06d0ac1 0x1b42b1424b80da) (w 0xd7e036860286a7 0x4121bfc06d159d 0x1b4111410580da 0xe060368a208447)))) (q (q (q (w 0x16b21d9c06d0cfd 0x1b400e43d780da 0xf660368598803b 0x87a162c06d0589) (w 0x1b40c3421f80da 0xf860368ae8830f 0x1052008c06d0021 0x1b433043e380da)) (q (w 0xfd603684f887cb 0x7221fcc06d107d 0x1b43d341c980da 0x84e03682128807) (w 0x2d6a036c06d0cf9 0x74c04d4415831e 0x9dc14e82a1037e 0xaa426882c9016a))) (q (q (w 0x1dd411a891f0f4a 0xa1c3ef8b710a76 0x18d431f85e9087e 0x14f204dc82719f2) (w 0x202c42282c906a2 0x1e940dfc3e70e76 0xc420e9c48f0546 0xb642e242a98d2a)) (q (w 0x232406782a90f9a 0x74c3d281bf185e 0x10fc2478475103e 0x34245ad41bf88d6) (w 0x18fc2f485ab037e 0x33e431a88e10c66 0x1b6204dc09b104e 0x1c7c20b83550dc2))))) (q (q (q (q (w 0x14ec3ef80e70b8a 0x209c67c863f0b36 0x2d6c04d81810eea 0x8420dfc09b0302) (w 0xb2c16484e902fe 0x154c4fc82a30ab6 0x39c38f87a50e02 0x2f0405a853b0fbe)) (q (w 0x1f345ad8129103e 0x7940c08775037e 0x17a445d88e10136 0x33e431f86330c6a) (w 0x1cec4058827087e 0x1ad406580888137 0x49409b83db0e3e 0x4de04d81110f4a))) (q (q (w 0x148c21f894b0761 0x280c13e851f104e 0x1b6465587a50eea 0x14520e9c0cf037f) (w 0x23ec00b883b05de 0x33c0e98181031e 0xffc20082ed011a 0x338a0e9c71f1956)) (q (w 0x33c47d42118786 0x25a415f819b0553 0x54c0a8808d1086 0x1e040b9869d02be) (w 0x4740c0801704ee 0x85c54642ef8f4a 0x173210bc08d1086 0xb240dd85df016a)))) (q (q (q (w 0xdcc20a4217842e 0x1ff4108809a8623 0x2c43f784011af2 0xd44204809a86a3) (w 0x2c43f787fd1af2 0x2c416c87ee86a3 0xc442e28373031e 0x84403c81be85b3)) (q (w 0x1fbc3fe809b06a2 0x1ff20dfcd790162 0x1fbc0df8409026e 0x2c404241378162) (w 0x21609b82d90f9a 0x1c7c0e98c43021d 0x1ff46bc809b0422 0x22c05887ef010a))) (q (q (w 0x167c24785a2810b 0x5fc100827f05de 0xa8c08e88a3042e 0x5c36c871f0ce6) (w 0x96c0c080a71086 0x23416c87cd010a 0x1cec40587a506a2 0x96c06e408587ce)) (q (w 0x1ce08f80728137 0x1e32034c0690055 0x1dec3c787930d02 0x1ab41c3871481bb) (w 0x40c34f411d8f3a 0x1dcc3b0875f0ef2 0x17b434f411f8eea 0x2d8a09bc7750ed6)))))) (q (q (q (q (q (w 0x10ca0dfcc3500be 0x81443941d3877e 0x127445a8500840b 0x2d0c05a81468423) (w 0x1ea411a82771052 0x85e3c9818f008e 0x2340af8829113d 0x11c10b879f0f02)) (q (w 0x23ea10bc793031e 0x1a3c0c742d981aa 0x1c8c07f803710d2 0xb242ef859305b2) (w 0x23ec15181d9016a 0xb663d481b50842 0x85e1438217002d 0xbbe11a884304e1))) (q (q (w 0x8d413882490339 0x16c435b419d842e 0x1f8c0ef89750fe6 0x24c45d86cd11ba) (w 0xb2453985df011a 0xa6c47d82a3016a 0x239436e81b105b2 0x67413b8283050a)) (q (w 0x85c3d4823506e6 0x3540dd419d831e 0x1c8c050819d0e46 0x4d4400419d833a) (w 0x4d60ce87a90dba 0x2a720cec2d70c9d 0x211a0bfc17f0382 0x9c14641c1866a)))) (q (q (q (w 0xf8467c40278516 0x85e4c287a283bf 0x4963bd81250e11 0x152a11ac21d09a1) (w 0x22dc4454249872a 0x28c12b428b887e 0x90c18a81e284af 0x18cc16582cd17a6)) (q (w 0x194c59442d98bbe 0x176c0a482b88623 0x10fc21e83e100da 0x17ac1754149811e) (w 0xdf41bd82f9065a 0x524232863311fe 0x2a416682c90416 0x2dc4458101011e))) (q (q (w 0x104c20885e90b36 0x27920a4c39514ba 0x83410584b7043e 0x13fc0e682d8843f) (w 0x177c10f82cb0a02 0x3fc17c85930006 0x10fc20f85eb0c9a 0x24e423282eb0676)) (q (w 0x19c41be837b173e 0x10440a486150c7e 0x2522001c3950826 0x156a0a4c465117a) (w 0x282c0a788a30396 0x23842c985df13f2 0x5a0e5c1010b2a 0x61c31f41cd88de))))) (q (q (q (q (w 0x157c28e837c843f 0x1e6c061877a8573 0x27e1a7809e85f3 0x8c6118852d0a3d) (w 0x1e12196c47515d9 0x6441b74125824a 0xe120c8c1fb03fa 0x81c6a941fb86e2)) (q (w 0xd3e295851e866b 0x13400b43518772 0x26c45d0819286ab 0x4e45d043878222) (w 0x102417684048273 0xf0405184008763 0x104629a869887b7 0x5a0d8c1b1002d))) (q (q (w 0xf3400b400d801a 0x105615382ca879b 0x18cc56f856b07f1 0x164c10082030bbe) (w 0x24c0238ac71146 0x4a400b441b8556 0x1cec405841a8253 0x106e04988570f1e)) (q (w 0x108607b8c8f0011 0x88a213c4af12b5 0x212c3f2442984ee 0x10b45218800885b) (w 0x1fb464b89d4886b 0x50c0a081f0886f 0x11660c88b2888a7 0x1dd222fc2e30605)))) (q (q (q (w 0x1d7c37287730892 0x18cc16844498eca 0x27c401d85930b36 0xe5e29d869f072e) (w 0xfce1f683f31475 0x14ec3b28451072e 0x7c40f081ee872f 0x5bc188845883c3)) (q (w 0x23422cc03708a3 0x1e14605878c88fb 0x12260468456890f 0x20e429082770329) (w 0x122442085951182 0xaa0cac0c30556 0x276046809d0522 0x11f64f1847d137d))) (q (q (w 0x1142244c0a508a1 0x177c01b85930c4a 0x122e06182cd028e 0x1402246c5c50055) (w 0x17ba16cc39505b2 0xa9416c8ab307ca 0x24842ef8145054e 0x278c2cb8593087a)) (q (w 0x96c2478841159a 0x5a24ac3950186 0xcc423f868508b2 0x256a22cc0c304b6) (w 0xb5223fc39d096a 0x5bc0de42d5809a 0xe342258464893b 0x127e1f083f8871b)))))))) (q (q (q (q (q (q (w 0x129e1c6827f0ad6 0xb620d6c1ad06b9 0x18545bc42d98cca 0x81c01081870656) (w 0x1ca43c380f71946 0x105416c4021872a 0x1fc29f42d98bbe 0x10560b788dd1a1a)) (q (w 0x12a623a84c70d75 0xe0e17e83a50705 0x72a1d2c3fd1a19 0x102c22e83e505ae) (w 0x150c07e41cb87da 0xff624e801685af 0xefc2a580371946 0x61a205c77f01ee))) (q (q (w 0x117600b8047040e 0x40224ec207163d 0x19ec39d40998132 0x1341e444b58282) (w 0xb143f38564809b 0x83c0d544bd8186 0x238407185208357 0x177c2f085cf1176)) (q (w 0x88416440e38556 0xdc448581888443 0x11bc577815c86e3 0xed412a861c899b) (w 0x13460cd822e876b 0xeac20484391239 0x83423944e997a6 0x1484580823d0416)))) (q (q (q (w 0x16542c988c10bbe 0x2c02239c8391082 0x148414783b702fe 0x16542c988c10bbe) (w 0x33e20bfc0c30556 0x241c31984251522 0x109621f85950b26 0x5720e4c1c901fd)) (q (w 0x9c4139822b02d2 0xd6407c89a682d3 0x114c0c340f9887e 0xaac090422b91b2) (w 0x10b435688010ffa 0x29d2090c7850f86 0xd1c10944ed8a6a 0xc02080450292))) (q (q (w 0x6cc0ae40038826 0x65434781608293 0xe54413878f0556 0xaac071814489df) (w 0x1f343bf87d10cce 0x13be28e84ef09ef 0xaac0ca8d750289 0x1f0c3f288010ffa)) (q (w 0xf8436244f98f0a 0x1e1c2808ad71566 0x83416644fb8e52 0xc540f18ab909fb) (w 0xad4394848f09f6 0xa0c0a441e3828a 0x7fc3c6846d03ee 0x12bc25d8501150e))))) (q (q (q (q (w 0xdc043414982de 0x52448882ed0912 0x23844fc845d03c6 0x18e431a85e91242) (w 0x1e3c21f84650c7e 0x1e1c39487830f26 0xa2c0ca868e8293 0x11763f7882703c7)) (q (w 0x1cfc23e80030db9 0xf9c24781951026 0x1cfc16c40038186 0x81c35487530b26) (w 0xe2478003002e 0x41408480450201 0x28fc22b40bf817e 0x1ccc36783e1017e))) (q (q (w 0xc341d940bf8fce 0x81c008892305ea 0x11941c680bf002e 0x164c47f88ad10a2) (w 0xaac0a285df0bce 0xc39987e70fe6 0x1f02001c14908ba 0xc31840bf89ee)) (q (w 0xe27c84ef017e 0x18cc20088bb1555 0xac232808d003e 0x323c21f83590a6a) (w 0x9e425e40bf8186 0x2ec05f8c368293 0xc61c84ed1286 0x2ee3dd877e8007)))) (q (q (q (w 0x65400b86730a31 0x178205fc0f7104e 0x1f44155814507a2 0x147405d80bf072a) (w 0x25cc32f8016861b 0x1e3455980e508ea 0x18044fc82b5035e 0x1a544708145016e)) (q (w 0x11c42f488d90b36 0x16cc31f86330c6a 0x16942f784650be6 0x1dfc3c7843f0012) (w 0x3dc3c387290f26 0x84a072c25b091e 0x2b3436e88130826 0x30c046835913c6))) (q (q (w 0x11640f18822835f 0x123c29e81af0522 0x1d4a0d7c3e704b6 0x1a3a0cac1950f22) (w 0xac1f683f308fa 0x204c39f81af092a 0x2fc06181950fa2 0x2a1c01240bf81ca)) (q (w 0x17e419d830b062a 0xbac16280fc804b 0xb4420683ed008a 0xe3422380250b4a) (w 0x2484456885108ca 0x179c2f4859311fe 0xaac0a285df0bca 0x1f9c3e087f30fde)))))) (q (q (q (q (w 0xc3405f87830e66 0xc247825b09f2 0x98441e89ca804b 0x150c446884106ea) (w 0x2fe0618395104e 0x2741308d63198d 0xaac06185431082 0x2ec05f86670fa2)) (q (w 0x13f205fca750a3a 0x174442240e584f6 0xdfc1a3864f029e 0x11404c419593f2) (w 0x121c04e8acc8133 0x2dc0728099032a 0x166c45d892111c2 0x18cc31c86350bd2))) (q (q (w 0x1d7c21f84650c7e 0x1ca43c9877f0f1e 0x1dca072c48f0f0e 0x10fc331802b0522) (w 0x1dd404682ab191e 0x3dc0b887790eca 0x9841ac41718186 0xf0c457419583f2)) (q (w 0x2a941bc41af88ea 0x18440d785b1018a 0x21044f185970812 0x6546a581950186) (w 0x6543e8819511b6 0x31605f80e502e2 0xa4403d83c308a9 0x22946b540e588ea)))) (q (q (w 0x54334417188ca 0xc2c18b8b9b008a 0x9e412f83e3097a 0x5615583b718ba) (w 0x2645cd81050665 0x177c2f285931242 0x52200ac851002a 0x17a42cd83b70132)) (q (w 0x111c16b80150c7e 0x83410581710896 0x3943f684e10cda 0xaac3f787e70e66) (w 0x1da42a283e70f06 0x3143e087f316de 0xe0128003017e 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,571994192207910965523119341599),(2,31738066279019207557824551),(3,8523391177982414659698),(4,5829734127279257632800),(6,1058448728111824942),(7,977381185301667894),(8,1022662088029581465168818470943),(11,1425454),(12,1945608371244236832),(14,309515236545769524621889232925),(15,119309226369078),(16,2620645210318438446953048970153113181942448159),(18,571994192207911012802119335967),(19,1414163272303001611),(20,153825078034754829045910159355506726273055),(21,1753174),(22,12214255649),(23,12483526717),(26,62871669603197303345234056),(38,8523382166934332498065),(42,1058472918306521134),(43,8154429267762761384050),(44,12215115830),(45,571966081251154743316013768764),(46,10994750418568285085706),(47,124259512541298),(48,15435522103),(50,8117517755318208249996),(51,65893320069440622446247966),(52,8486484176283508367392),(53,2535581007247682051848164851703840),(54,247617327592064447122667290630),(55,12987489691780497276944),(57,29319661219454987001913369),(58,127005874454574),(66,118210050277488),(67,34155733468823776454246414),(68,788217906391629969),(69,1302640),(74,55918980662457585532928014),(75,117659959279639),(77,15436562487),(78,8671010108833265868823),(79,25993897523210070901473286),(85,106390084321065885076029457),(86,1040449725315604646),(87,986406528108871734),(88,1794160),(89,1072111387911702669827462397966),(91,10551947481160811274251),(92,113813212414094),(93,927843784329928762),(94,539798076791228337436114542617),(110,70729023050615381633130528),(111,12215115863),(112,62264291878107022088200209),(113,6510963002542203947807878729392159),(114,129208120172658),(115,118210050777247),(116,14429905010),(117,279794095989244148338743451662),(118,981870484969185307),(120,1058459725644046478),(122,37782916774043986778521632),(124,4198810400709563766922617561538582),(129,309519165923712737481087778833),(130,15089702383366206349318),(131,12215115891),(132,15089589791725851959306),(133,1277980),(135,7651328026),(137,1022603762376443580140264611857),(138,579410950266383153657041829919),(139,1585384724095533135),(140,1040432130981879922),(141,11142481997694742421518),(142,47757882969449633482539034),(143,70729023455985529061294112),(144,65894058065304360327847967),(145,10604380193),(146,102265185058849),(147,1040432681274720302),(148,1058472918575366190),(149,14765744330),(150,1053944578527313966),(151,47152054978073312753049647),(152,9003069578142340046962),(153,11142342353119804121105),(154,102816619135090),(155,12987327562194717425696),(156,118208171581585),(157,1035913683047817277),(158,8633913981794037268512),(162,96722588789153246367678496),(163,19647110820264355939172366),(165,13577312604388663361575),(167,14905419600110310195234),(170,240186967199498103152342990870),(171,7464206541237453734074509424951330),(172,309519165923789312967666040849),(173,70730646931614497103020064),(174,12081004712),(176,2535585955985303143781221217329166),(177,1058472920454783090),(178,279803768576604373966018437152),(179,10847144912192706764806),(180,6789226074075735179378),(185,69520134538887693346340978),(186,8671005645374336917646),(187,8523413693231168676015),(188,2312459641489936854962547059843086),(189,8080642291466648273050),(191,47688589932264868859384327930470727711),(192,102816619552880),(193,896306371543924372040243961903),(194,411078048925822023393198867443441444667426),(195,8782530966035846037480816169443342),(196,14228750536),(197,32342455257719094366240774),(198,1040449725315604594),(199,102816619053134),(200,833264898855452814),(201,1277985),(203,18136064199188913963876374),(206,1625854446699905096),(209,3772978834236021518457662347804704),(212,788217356501598353),(213,4169401060404111015953),(214,581898317464849825274986209434),(216,102815948431406),(220,8707921672960638042284),(221,842273745968218226),(222,1053944579131490446),(223,126459005591734),(224,13355924648407215857675),(226,977397681265098894),(227,981886980864598043),(228,136129065523966911064279942117222217105422),(229,93545240256118402016631196309026825131542653748633614),(230,1058441029919817774),(231,35738222026776),(232,34156139369243294849949728),(233,990912328974418034),(234,1040451924875927735),(235,1058470170803470504),(237,14508844018487257410486286),(238,71946777714161043026866710741162213408),(239,8276094665860160089355107862577177),(240,91282533294836266733715470),(244,1049465171444301974),(245,581901642010853765502330945686),(249,14564384972),(252,309514329630138468605683499040),(253,954876934013198478),(258,11142189240628413808657),(264,34155954793723862473629710),(267,1053944571681431595),(268,127008761389254),(269,11142617126028152455182),(271,7159938197743712403565036066562062),(272,37783211994006760236449824),(273,155186539809358292502740654338078587346978),(274,1378164162030895155),(275,932347937874485393),(276,8296297847301297351307029624668192),(277,1072086299564922611997035716622),(279,765690009562390577),(280,14094344306),(282,1032479775902142136430881038362),(283,12282388594),(284,12550824050),(287,279806791223248854758038175773),(290,8377382952218088548518203918508046),(291,15637864614),(292,542281209981927381692559122446),(293,7707625168855826912316079257256008),(294,927842140230508701),(295,968376736504078400),(296,70125667499463421895819379),(297,100615985537169),(298,224852409663494),(299,127008291610783),(300,37782879876059936313393181),(305,71032915266509249380204658),(306,309512515282083773737479692314),(307,1012721393541430119660534218762),(309,14362239088),(311,2398324453952106733582),(314,1585386929964417136),(324,309519165923793816569373777949),(325,309514329630138465305336471566),(328,1058472920454709362),(332,129207314038848),(340,842273747042017394),(342,856720401243413320762238025787),(343,37782916774041237999403034),(344,1787984033285242952),(348,827014676446789690431554240526),(352,1022604971449958754996294475818),(353,7362824205291480153206371719323709),(355,127008761045161),(359,1002817873374779577945752330262),(360,1069686582993754852333218693134),(361,247614305093061503704348508170),(362,579425761895389517357621043345),(364,68457533947777467473525530541443792928),(365,129205167038621),(366,121510733349021),(367,1058472917770510450),(368,100617260703894),(372,2292152473388800892537029227970585),(375,846779546632380530),(376,309514329630174497402702397472),(377,4612122915974116933661),(378,309519165813032273038830600224),(379,581897712522198554209873543283),(380,981886977643372571),(381,14430101705),(386,8523382168583801094294),(387,70730646931632093518160014),(391,12214255646),(392,1040432131384664214),(396,121510599155912),(397,6899906535768945041562),(398,995413729243398294),(399,986406526230118514),(400,1049459124130234482),(401,1040432131183132718),(402,14508844018487257410519054),(403,134154512687218),(404,124259512311922),(406,71032952232041246404968562),(407,70730646931632093517963423),(409,1837523629186318408),(410,37783101309038718284652591),(411,7343049349592778218679346689310730),(412,4169432591649756012561),(420,1035928531555762223),(423,117112082677874),(424,118211795632242),(425,4317051569790144544820),(426,113809185431598),(427,1630361895557537869),(428,309514329630138465305336471574),(429,15200626076826045120544),(430,986399382491603098),(431,55497419007053436558229603100800909382),(432,126454307119132),(433,69823546729544850863652978),(435,128105386918038),(436,1040449725315760273),(437,124256358039666),(438,8080516178031825715357),(439,98967926169768),(440,7933054828629254611086),(443,100617059295328),(447,14942272545964605792262),(448,14942425704640249831496),(449,1040445326933696657),(451,1761313),(452,12987485171139580911648),(454,12987070831176561827872),(459,510086307623468329112218894367),(465,34155069282441135797829663),(466,968389931717550246),(468,1067469673812541582),(469,12987016787981905813536),(471,977368534273679392),(472,118207567044679),(473,15053106169082507141192),(474,34457559077345610235461638),(475,11806479192865622130720),(476,118211795902578),(477,120410819158130),(478,14295916658),(479,120410953375858),(481,14430134386),(482,14698569842),(483,69823399137573463825432678),(484,8523382166934332252302),(485,8523364149783822516369),(486,127006881947694),(488,1032479775902164654429017956383),(489,127008023109836),(490,134154915864690),(491,2535581007247792759326507889188896),(492,1823983689890258959),(493,120411020517535),(494,874040981626041832441477595162),(495,1058472920723415154),(496,15052993577442018426905),(498,15052993577442018517068),(503,1058472920723677298),(504,1288112508703596558),(505,29319661219454985995214862),(506,2292159902540046377447467346436130),(507,87415134281760),(508,1010265462141132823407404638240),(509,124259512524914),(510,8634116660276856209454),(513,1072086299564918101250582765585),(517,21377037480157966069467499021357386679830914007071),(520,1022437526366052407),(522,71032915284523647956803734),(525,253190852144223991425442542907465159401497),(528,4612122917624860639263),(530,710642567847198789508945674266),(531,576914214040456032428866527264),(532,251827895190904785020087485457190065922082),(533,2398346975798534291481),(534,981886979790856219),(536,34155991687204313848209440),(538,4422025836307296327102214801981471),(539,579421828753873606565806997535),(544,12765583798203610259485),(548,4746593934772442385430269997269024),(550,13577312604387052888081),(552,1040432130981806222),(553,166029410197518),(554,124258908258418),(559,117661570277575),(560,1040449725315407986),(564,4340896203032210969901222611648529),(566,127005942538415),(567,1058442131310518414),(568,194621209362531),(569,170160127251569067508832755631975263625238),(570,129208120270962),(571,15705358563),(572,15436898419),(573,15705333875),(575,279803768576577352367650185248),(578,66196141946244982651985978),(580,1040449723704926350),(581,38385170492553433296406812990801969183),(582,127008090218582),(585,128108608282799),(588,126457662333006),(590,279794096136939706915794190362),(591,8276094665860160089348510792810521),(593,15435980896),(595,3925101312742167678799194081404364583195639833),(596,1058472920723660914),(602,1360122824748253219),(603,1621353597059530792),(608,37783101309046414865981457),(610,93468018221102),(611,129208119681138),(614,8670793972343089799310),(615,7708172341677700124820318760296474),(616,639573273856057387),(618,102815746965618),(619,1035946125620854898),(620,8670987641972487217325),(622,111226488629847895086465071),(626,126458199785502),(627,309520072839559989372977274906),(628,871575984278145038657843224608),(632,279803768724232379098615513114),(633,8486484176285388226592),(634,15906472108),(647,114856586867443558987186241),(649,134705409843314),(652,309519467786282299260091490318),(653,134155586912370),(654,981897974974726225),(655,134154512908402),(656,94905288935630121780789279),(660,8670987648019868516524),(661,16443416690),(663,6775032974612055878588697816588302),(671,1058466323049865370),(674,981884780364947479),(675,126458266533952),(677,542281209391555010140188172302),(693,15089887040847405711394),(695,3514655),(696,3547451),(697,8486150854381987700785),(698,1040455770481967273),(699,128657223237738),(700,423402998674928286149736914961),(701,118209849516213),(703,842268247806033966),(704,240186966941122062539573903385),(706,130868618297737561342558240),(707,65894058065304357106352144),(708,11806564761258542170144),(709,3318043),(712,14020088509750865256508),(713,3383583),(717,3547423),(718,104576031409769848825667615),(723,86446239720617418101612558),(724,3186983),(725,124259243876466),(727,3350823),(730,12323479003411378044942),(733,14020088509750529499165),(735,3481903),(737,34155991687194967395319822),(738,127008090284239),(741,3383607),(743,3383611),(746,96718677547955176427749399),(747,37783211994004011390222362),(748,106390084321065885076414496),(750,118761685926071),(756,3547457),(759,1837531326975754294),(765,111225787599529899735916561),(767,86871082672158),(768,109412398870107956041179215),(770,11585118278274758623261),(773,52174511276858908223245567086349860904),(774,309519165923762285324668370958),(776,3481935),(781,1053929182612791326),(783,927828391099752463),(784,1040451924875927702),(785,1288108110657085466),(787,1445706064028385354),(790,3514715),(792,1753203),(795,124257364779122),(797,3023201),(800,118761685704818),(801,1053962723153895598),(803,15704367200),(805,1103511113872875695),(810,3416427),(814,1753143),(817,309519165923766794971609792538),(819,981897974974750798),(821,3732416480631746550397719739105311),(822,34156139261156903793066016),(825,927828392173494287),(828,12986944724889504055321),(829,11142342363015744405542),(832,309519165923766780676683456544),(837,127008761110697),(842,3383659),(843,1040434330542137494),(851,1062978720179241074),(857,986406529451376754),(864,86441553675610017862246425),(870,842273746773524594),(874,115461003321458),(877,279807093454649707523289243680),(881,127008023109787),(886,1058473471284658290),(887,101167351980146),(888,986407080079966322),(890,777500097263769101223275757627),(892,120410080764018),(895,120960977182834),(896,103366643630194),(898,12349530278),(912,134153036587122),(914,71032952232058840738758770),(924,708167594758010030823435526176),(926,37782473903561930608689177),(932,1032495794575179479080858001434),(933,240188176272918688670088126495),(935,127008761307337),(937,309514329630138468605683433504),(938,846779546565165170),(939,111229809408576032768532528),(940,34156139369260888915304480),(941,1058472920119394418),(947,101167352111273),(955,747675611052908593),(960,842274297670320242),(991,13577312604387119996975),(999,34155069282443883503075345),(1001,126458468679770),(1003,11142306355109513519118),(1005,15436791923),(1008,1585320401323098191),(1016,10588994101595125514272),(1023,986407080079573106),(1031,309520072249192106574746091552),(1032,111225787599529898595065903),(1040,14362239040),(1042,14362214489),(1046,113254932553775),(1047,747786514412194790885234630746),(1050,113256207884352),(1051,119857371389982),(1052,309512515282083774287235506198),(1056,10551947470165694996502),(1057,12617998487),(1062,1017916332539568242),(1063,3383599),(1064,12986944725439260139551),(1065,8486484160886587252763),(1066,2892063),(1068,1035907085978312785),(1071,19647258394225192691089440),(1074,124257096343666),(1078,1058472919582457970),(1080,126457662562382),(1082,8634067138824910782578),(1083,11806425149669892284448),(1085,2482463),(1086,8634062633025789968498),(1087,981834202628743191),(1088,11806479192865420779552),(1091,85770296361021),(1092,124259512279154),(1093,10551947470165694996494),(1095,11142315338119512449038),(1096,1053960524197716082),(1097,968374535870169230),(1098,11806753945428643217456),(1101,15167873138),(1102,34154552733070276633559054),(1103,14508844000472858901004302),(1104,1044962122311065775),(1105,19647258394216945615552526),(1108,3691638735738239548982752413351968),(1109,103366643654770),(1110,3514721),(1113,13825605713),(1117,3383643),(1119,990912328974811250),(1120,3416379),(1121,2580767),(1122,1753191),(1123,86441110935733452277014553),(1125,1040449725382910154),(1126,29319845722916825407553568),(1127,8043496567099238236206),(1129,1058448728514576498),(1130,14362787904),(1131,117659959279646),(1132,3547439),(1133,14362787964),(1136,3416445),(1141,264946674421302465400494309390),(1142,120411020517559),(1144,932341340804694166),(1146,12214599767),(1147,1053945128820097138),(1148,19647258394225192422604814),(1149,842273747041992818),(1151,3383631),(1152,29319698112943136232964110),(1153,1589814654229069838),(1156,1058473471284396146),(1158,106696226800973937059004448),(1159,29319661219454985995280398),(1160,1044962120432017583),(1162,115461137514610),(1164,124259109847154),(1165,19647110820264355939139598),(1166,990912329042026610),(1167,124257364795506),(1168,3481969),(1169,12322785372643577421855),(1170,14631010397),(1171,100616455315570),(1172,19647110820272602746191886),(1174,1053962173465280654),(1175,34156139382775536758947882),(1176,2974017),(1177,1053962723422486682),(1178,711647913478316047),(1184,113261912186958),(1187,8670987641972487307438),(1190,11142315338119445266446),(1192,19647258394225192691040270),(1193,12550840477),(1194,569508637291333108608163766304),(1195,1585346239577718816),(1197,279805884528870633537433624608),(1199,129207314800791),(1200,120960977658043),(1201,103915594293390),(1202,96218677321870),(1203,103366643785774),(1205,7416487435123968778406),(1207,79169199677487),(1208,14020088508102268911676),(1210,1035946125889749142),(1212,13577366650333239574576),(1216,96768164479022),(1230,6715263390866586460175),(1231,120410617782426),(1238,8634067138824709456076),(1239,11806479192865420607517),(1240,1294369),(1241,13356005721448725102666),(1247,29319698112917294823981070),(1251,1040428282691272873),(1252,1040449725517127830),(1254,927828391167139870),(1257,1179681),(1258,29319845736439718850330655),(1261,12617998506),(1265,29319698112917294823981078),(1267,1044962120432017454),(1268,130306826453197),(1270,1058470170803519662),(1274,113259362132049),(1275,2974049),(1278,34156139337730741036646417),(1281,118761685926067),(1285,123617277192009961460531234),(1287,134155989614649),(1288,8523382168583667310797),(1290,8560329705974331457736),(1292,111225344855148633803726895),(1294,1562802403186180128),(1295,14161477815),(1300,118210050850999),(1301,12214730839),(1303,100063074852921),(1304,117269494144196338226946082),(1313,37781330205425513064038426),(1317,13577366650333038387277),(1319,15680295474736128606282),(1323,12214525976),(1324,1950076232918024206),(1328,1059731987518848873676346228762),(1330,1878069771875614780),(1332,4612208486017445355549),(1334,129207784661199),(1337,19647258430245742634549270),(1338,927841585306673206),(1343,7600878300365559554063),(1347,13577366650333239771216),(1348,4612203982417885093917),(1349,128649974718551),(1350,10551893420373096783894),(1358,34458075464566542386429992),(1361,14020088509751939129436),(1363,1044962122311327951),(1364,14497276102),(1366,1058448728716075162),(1367,127008761372873),(1369,123616834470152191827386402),(1371,12987070831177098764368),(1376,10551929453568162258958),(1377,819708464737247286),(1380,130567567578587403869487118),(1388,6715317473095985897526),(1390,14020088505352482938909),(1393,122105197422654854925770786),(1395,102816485294234),(1397,37782916796570231252451357),(1399,824254950418817166),(1401,127008023060630),(1404,1058449279075868826),(1405,124807925784691),(1406,120960977617053),(1408,11806479192865622065184),(1410,37782326473739374294351901),(1412,102816619479190),(1417,8670987648019868508330),(1419,10551947455322220896270),(1423,19647258443765338347929626),(1424,103915862761628),(1425,1035948325248549047),(1429,1040455772025569454),(1432,1040455773166624934),(1437,96718234826095207838384153),(1440,1058470169796755610),(1443,100615985512590),(1446,15435751488),(1447,15436791872),(1449,15436529728),(1450,126457663111246),(1451,15436529760),(1453,15436529776),(1457,15436791990),(1459,7600896314770914394139),(1460,837756402579406875),(1463,119861130215514),(1464,15436791920),(1466,15436529788),(1467,126456052301854),(1468,12322934001327489499150),(1470,927828388952268815),(1479,102816753819818),(1480,1058472916629209118),(1482,927820692370874383),(1483,119857237205085),(1485,111234162421339913628229664),(1486,12322906976431257542726),(1487,12322906976431257542670),(1490,1040455773166624953),(1494,127008760971369),(1497,819741997962567710),(1498,100066162270238),(1503,126454441336862),(1504,12765628834750780792858),(1512,279807093454708262015361998880),(1513,12987016787981637378080),(1518,309519165923789313519502458912),(1519,100616052662429),(1524,932346290217803935),(1531,124806650757288),(1544,117658348314654),(1545,1040418382992457758),(1546,8523364137141049614495),(1550,126458467868762),(1552,126456320385082),(1554,128658296430698),(1555,819754099772031091),(1558,225322920576877649162462814222),(1560,15436529688),(1561,126458468417626),(1562,15436529779),(1566,963872585442344983),(1567,98967590600800),(1568,1035926881885814886),(1571,117661569540174),(1573,279803768724178316658479456278),(1579,279803768724178326555694850080),(1580,11806425149670160719904),(1584,309517351944682983435171766286),(1586,9664077871),(1587,197919140020263),(1589,23878056036510077672480790),(1591,2398328957001978265617),(1595,109412398870107956040917039),(1597,14497276083),(1600,129207784399023),(1602,100615380738087),(1606,11806618804453869215776),(1608,23878388113937700028153887),(1609,1053955570891857998),(1611,1053962166686457949),(1614,10551803340134145040398),(1616,1053944574902657067),(1617,7600896314764337471503),(1618,129204831371294),(1623,98967590600816),(1626,15435980864),(1628,927827291655610446),(1629,85769423954013),(1630,117656066465881),(1631,15436791932),(1633,128656685768782),(1635,14020579451587936239676),(1636,120410617757847),(1638,981886981669904411),(1639,46849454574777929994330134),(1640,1053944575707963435),(1641,15435980912),(1644,15436054643),(1648,128658297241706),(1652,128657222615129),(1653,126458199769116),(1654,309519165923789306921090285597),(1659,127005942538286),(1660,12987070831177367224352),(1661,8043428996612623147089),(1664,777488611213829415970521333810),(1668,1035946124346056878),(1669,15827815375332908326944),(1670,116010759012502),(1673,13614206068893428342816),(1674,8670987648569691291822),(1680,11806749441829015871520),(1689,13577312604388730609711),(1694,6862837375893064073265),(1695,1414215499172503602),(1696,1040432130646196270),(1698,126456320933946),(1699,264946674421302480245042307086),(1703,15435563063),(1705,37782879758955350617096239),(1706,128658296979562),(1720,29319845682389375690997777),(1725,15348200029416728420384)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2539082 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10b440082650ed5 0x9400187850fca 0x56141857a8007 0x135a012c08d07b9) (w 0x941ac4099814a 0x10fc66983950756 0x30840618cd90556 0xc60e800310e2)) (q (w 0x18fc2cd852e804b 0x13ca05fc63311fe 0x9400180f70132 0x30fc1418168804b) (w 0x5c01b846f15de 0x2340bf87391116 0x14c4400812108e6 0x1e1412d80f70ffa))) (q (q (w 0x1f0c3fa80030ff2 0x2a72062c0250fca 0x23043358521041a 0x65c2ca82770342) (w 0xaac12d88411072 0x1141da859c8243 0x298444580b70c5a 0x110c090808d02fe)) (q (w 0x96c40082ab0cc6 0x1f0c1f387f50e6a 0x128c3fe88c50fca 0x1fe421680c50ff6) (w 0x9600180250f0a 0x2de01280031869 0xaac21f83d11af5 0x35145aa8b5b16ea)))) (q (q (q (w 0x9400180b71866 0x96001802516ae 0x121205bc34103e5 0xf0412440c58656) (w 0x5a0a4c78f0243 0x52401b8ca30912 0x526012877f01ee 0x81c40881870ce1)) (q (w 0x5260a4863082e3 0x5a0bfc3ef0815 0x1dfc23a802102ee 0x5de1e282488043) (w 0x5dc0cac0370379 0x5fc010877f02de 0x5c20bbc78f0176 0x1e4c0bb80171946))) (q (q (w 0x5240bf80210f1a 0x1e1c394878f0176 0x1bf2010c02501ee 0x24320a4cb690392) (w 0x10e416e83ab005e 0x204c115867082e3 0x11c10382f50a02 0x5fe249801682ef)) (q (w 0x12bc058839502ee 0x6861ca80b0832f 0x12241d280370a95 0x4820d7c16f1222) (w 0x2c40d78017008e 0x9401081970342 0x10e416e81488243 0x526405873b01ee))))) (q (q (q (q (w 0x18c20cbc3a50959 0x2dc09541218242 0x142468040b791da 0x68621c82dd0ab2) (w 0x6b605a81ad16cd 0x5c1d9839d12b5 0x95404f806d0ab2 0x234005850908a2)) (q (w 0x3f414680370046 0x6840d680ff051e 0x3dc25784b91496 0xf9c39787c504b6) (w 0x23842ef85cf0b26 0x5142f289210bc2 0x1542005c7d10556 0x2bcc29184ab04da))) (q (q (w 0x6842ac841905fe 0x2c05b87d10872 0x177c2f085cf11c2 0x3dc3e882ab028a) (w 0x149c1fa400b8f9a 0x155c5438757088e 0x238449084af198e 0x5c2f085e51142)) (q (w 0xaac1eb84e1028a 0x2c23d87cb0fa2 0x18c439787cd0f8a 0x2e01080250242) (w 0xb8c172841906c5 0xdc02383fc8047 0xfbc1df80b10492 0x124c1818910813f)))) (q (q (q (w 0x5260b881488243 0xe440e5841b0db1 0x8040ee863f05a2 0x328415589510406) (w 0x11c39d880b104e 0x2b220b8c34d002e 0x81c0bb84810456 0x6240b881a1872a)) (q (w 0x5c023814910ea 0xf7c015825b0242 0x94010800b013e 0xe5448183aa8243) (w 0x5bc21c81950162 0x5241e289ac8293 0x12e4171891105da 0xe340e584628293))) (q (q (w 0x8040ee863f05a2 0x328415589510406 0x11c39d880b104e 0xe541f98c4a82e3) (w 0x182a0b8c04702e2 0x70416482671186 0x774160865b0bbe 0x1914101820108e2)) (q (w 0xecc155838112a2 0x202c40f88271942 0x5c421c80470e76 0x52400b80470342) (w 0x96c1ef81210612 0x2c04f802b091e 0xcda04fc0250042 0x181c1208471004e)))))) (q (q (q (q (q (w 0xe0415883530c8a 0x155c5cd844b088e 0x238449088ad198e 0x17942f385cf0d2a) (w 0x324c0a285df0bc2 0x1f143e687d10556 0x2c1ef809f0f96 0x9420e848f0042)) (q (w 0x8614287668017 0x9e0058b230049 0xaa04fc00b0fb6 0x1e2c090c5370132) (w 0xa0c03e81688293 0x1f6266846f0daa 0x87429180b50bad 0x5c622a851b0866))) (q (q (w 0x41416983e502a9 0x416020804501f6 0x2acc460823d0519 0x3f453983e50b2a) (w 0x342c530415593c6 0x4140aa808d07da 0x111c2258171075a 0x13845ee866d0872)) (q (w 0xaac03e8477102e 0xdc01d86b1197e 0xe544018737121e 0x9c0158b710a6e) (w 0x9404f800b0292 0xee17686f0804f 0x11c487839516e1 0x9c00b80990056)))) (q (q (q (w 0x1f22013c09f0016 0x2c04f80270242 0x11b42a688ec8017 0x7ac3fd4027804a) (w 0x223c04680b50de6 0x81c54680ff193a 0x213c01380170c3e 0xaac0a285df0b26)) (q (w 0x9407b87fd1002 0x18c400587c30f0a 0x1bd2013c00b0946 0x155c21c8523078a) (w 0x17842e788e112e2 0x191c15581450bbe 0xf7c3fd87fd1002 0x231404c807d8f0a))) (q (q (w 0x2c013807d0ff2 0x11e40df400b804a 0x83c08982d8804f 0x7f42698cc880fb) (w 0x10041ff803715f6 0x1dd41e0847b0492 0x1204fc765003e 0x13ac1d58315088e)) (q (w 0x1b6c05f802911f2 0xf9c0238177040e 0xe9c01a41138556 0x10cc4cf801b05ba) (w 0x924200803700f2 0x2abc16380f70782 0x1a7c0898017013e 0x1de43ba8a7500fa))))) (q (q (q (q (w 0x1d943af8727003e 0x14d4005848f004a 0x2c01280270c62 0xd8c03c899e8037) (w 0xefc3ff83270a56 0x267c0488cce804f 0x10240f986c5006b 0x2bc1df80bb004e)) (q (w 0x267c05a842a80fb 0x7cc01a86dc813f 0xd61df80270812 0x2d42f485d513c5) (w 0x7cc5e9899f0c7e 0xe5401a80270812 0x34fa01ac3bf0162 0x1a4c12e899f0ae2))) (q (q (w 0x14ac2ab822106c6 0xefc3ff83270a46 0x27c36540bb8556 0xaac64980bb03e6) (w 0x11d403e80350fa2 0x941df80af00be 0x55201ac01b0016 0x3dc21980b5012e)) (q (w 0x154203ec7270eda 0x18fc25785e91a42 0x5541f68bd30eb2 0x1f41d68513020a) (w 0x19b421c84470896 0x11d42bb84e117ba 0x1de415587270eda 0xac487875f0eea)))) (q (q (q (w 0x18d203ec76514ea 0x4c41d5852314ca 0x131c219409f8872 0xaac3ba809f078a) (w 0x285204fc75f0ef2 0x1d641d984af0612 0x4140aa83ed04aa 0x111c2258171075a)) (q (w 0x13845ee866d0872 0x1c9c3b6809f0aee 0x1d7c3ba87790556 0xac4878041008a) (w 0x772020c76514ea 0x19b431f820b09a2 0x15dc20484e117a6 0xdc020847500fa))) (q (q (w 0x29d43b6802b121e 0x1d943ba87790556 0xd4015853b0ebe 0xd600d800b004a) (w 0x2c12020c0af16c5 0x11653484450a12 0x1f62338cf90a39 0x1de421f84f10ee9)) (q (w 0x105c1e3409f875a 0x18c2082c48f0b8a 0x4c600f81138b8a 0x151452c41498a6a) (w 0x26fc23380c30c7e 0x5c61c3865c82ab 0x2ac40e4177805a 0x1e4c055878e832b))))))) (q (q (q (q (q (q (w 0x22fa055c7830d42 0x686508833d06ca 0x1e0c350820902b1 0x6be6858658835b) (w 0xce4104803d0fad 0x6fe17d8104837b 0x706270844f15b9 0x5a0d9c1b3002d)) (q (w 0x79402841b7836e 0x7260fb801680a3 0x5a0b7c16f002d 0x7d400b40498092) (w 0x13e02780168397 0x5a0b5c16b002d 0x136400b41dd842a 0x7ae4b1801683c7))) (q (q (w 0x5ca0fac965002d 0x7944f6417383ca 0x7f60f28b2a83ef 0x5a104c9c7002d) (w 0x2fa400b420b91e2 0x84e1978016841b 0x5a10ac8a1002d 0x7940dc423d982a)) (q (w 0x90616f80168373 0x345212ec1e51a11 0xb1c00b425f83ca 0x9960f288f684c3) (w 0x5a044c089002d 0x2ab400b426795f2 0x6060c0801684db 0x5a13cc1e50c85)))) (q (q (q (w 0x192c00b427b8aea 0xac64698016851b 0x251a160cc81002d 0x1a5c00b42c583ca) (w 0x86e0f2821a858f 0x5a168c377002d 0x79413140e781ce 0x5ee0f2817a84c7)) (q (w 0x9320bac175002d 0xbdc00b424d83ca 0x46608c801685a7 0x5a0d4c1a9002d) (w 0xc4400b41918322 0x7960f2832c85af 0x5a16fc4cd002d 0x105400b40218042))) (q (q (w 0x5a60b4801685d7 0x5a16ac2d5002d 0x122c00b404d809a 0xbd61c3802a802f) (w 0x7dc0fe845f0689 0x1024207848c83fb 0xbee50e8bc085ef 0x1ac2022ca890089)) (q (w 0xdc07c43098272 0x4e4351430b8a32 0xc46589886c861b 0x1dec3c2801b0e11) (w 0xc9e25083fe862f 0xc5a196c0d70415 0x19c38a4125824a 0xcbe26f815680cf))))) (q (q (q (q (w 0x197219bc3bd1231 0xd54351426384c6 0x1e6c1ac80f9073e 0x3e63ce87a90f4a) (w 0xcdc1b581e30311 0x78e23a874f0482 0x26c29a825b04c6 0x1dec01a87848483)) (q (w 0x1e6c1f788d484c7 0x1e743d4883506b2 0x14d41f7865c8673 0x96c19c80030136) (w 0x304c1208263013a 0xe04d8535097e 0x14d400181630cb9 0xb140c440038136))) (q (q (w 0x13d40dc409d866e 0x1d3c04e81e28373 0x26c4001424188ea 0x131c04489d2858b) (w 0x44429a809b058a 0x5440dc40898006 0xd040c484b903ca 0x6e623a84a903ee)) (q (w 0x2240dc847503f9 0x26c00183870482 0x274a001c53504b6 0x50c25a40898092) (w 0x138415a815683cb 0x1a8c1cf84dc82af 0x34f413741f78f4a 0x714362803706aa)))) (q (q (q (w 0x98c2e28301082e 0x14ec015878f0ef6 0x6fa0e2c25b1a8a 0x3340e941fd809e) (w 0x113c3c186e7058b 0x16e5ee805b0872 0x9f433885e91129 0x1a84362820f089a)) (q (w 0x1dfc02d802f0272 0x1e140e2870903fa 0x1e4c270877b0a6a 0xac001878d0f1e) (w 0x16e12d8d450a76 0x68420481a30f05 0x14ec01583d30b8a 0x14d412d809b04c6))) (q (q (w 0x16c3c98785040e 0x1e0a0d1c77b0f1e 0xbc21c843f058a 0x11843bf86db17a2) (w 0x1c2429d8d450056 0x1e143c984e10346 0xc3c6853504b6 0x16e02d878f0ef6)) (q (w 0xf41cc84c306f5 0x16a0d1c205089a 0x3340d4405b82e2 0x1b1c04880f8819b) (w 0x1b1a07cc3d30342 0x74c20480b50b02 0xbea003c007004e 0x1c3cd82f9087e)))))) (q (q (q (q (q (w 0x3e43cb8835027a 0x26c1fb88d50e16 0x1e8c02d853504b6 0x9e3ce87a90006) (w 0x9c07cc38711a9 0x2154360402784b6 0x1024363879b19f2 0x6a61e985c50342)) (q (w 0x4f4003828b0f35 0x3dc0d4883516fa 0x1e74013809b11aa 0x14d402d80030f52) (w 0xc3409e400784b6 0x11843cb88350982 0x26c46a80070e16 0x1e9402d853504b6))) (q (q (w 0x1e743d480030f46 0x1e12d80f9004e 0x24401b80eb0d71 0x68405c82d504fa) (w 0xd41e983010dba 0x1d2a013c0030e46 0x33ec46586ab0656 0xdc0aa838b073e)) (q (w 0x68405c82d50812 0xd41e983010b8a 0x26c00385350006 0x16c12d853b0056) (w 0x68416a806681d7 0x14d400183d30602 0xfdc29d802b0136 0x6bc4d940f780b6)))) (q (q (q (w 0x11ac05d832b0812 0x10e441b805f117e 0x186c07b870f17ba 0x9c15580eb1826) (w 0x26c00385350006 0x14ec015805b07ee 0x2f60d080bc804f 0x1c7c01a83d30db2)) (q (w 0x14ec0158027104e 0x16c29a809b07ee 0x10b439e4027800e 0x14d41e986d10342) (w 0x1cf2075c80100b6 0x7cc368899f016a 0x3ac01283bf0176 0xac1fb80610e2a))) (q (q (w 0x9c323880111ea 0xc02d853504b6 0xdc1374027800e 0xc0436e87230172) (w 0x319a030c46107a6 0xc541e7867b033a 0x2f4c1d584e3109e 0x1f443ab8a1905b2)) (q (w 0x161431f867100c2 0x208c39f881319a2 0x123c001805b0a6a 0x9c00382070136) (w 0x1fb205cc53b0056 0x1b5c38e81a10d82 0xd7a05dc46107a6 0xc542238c970076))))) (q (q (q (q (w 0xeac1c683af0ea6 0x1d5c609839517a6 0x22b405d80350f96 0x201c2c988ff1242) (w 0x354c2ef85e50bce 0x14ec01580b91602 0x1c02d8535040e 0xee04d8003004e)) (q (w 0xf4c36c80bd0e3d 0x209c003853508c2 0x1fbc208805e8173 0x1c7c09c86fd04b2) (w 0xac05c87cd006a 0x32846a9896f0a76 0x26c01d8827103e 0x9c003805b0a6a))) (q (q (w 0xcd4400403b8006 0x9c01d87fd0ff6 0x5c4003805b0006 0x1e2ef85888007) (w 0x82a013c2dd0dfd 0xc02c403b8192 0x2c040d984c480b7 0x584071815d006e)) (q (w 0x1fac155843f002a 0x1e2c3d0881d0e36 0x29b401084f30a62 0x26e2518c3508f2) (w 0x83414182df027d 0x2e6050810d0076 0x26e04d804f186a 0x7ec1c581030d61)))) (q (q (q (w 0x105c0f9833d070a 0x134407a40bb91da 0x1fac429843f055e 0x207415584e10176) (w 0x40a05dc7a10f16 0x2ec1aa86b110b2 0x1e8440e87f90e36 0x334c3ed85310f16)) (q (w 0x26e61a809b184a 0x42a05dc0a10659 0x20743f5803b008a 0x1f6c29880a70f16) (w 0xee61a809b0176 0xedc67c80a90d85 0xc2c1e885e10c6a 0xec5b180af0ed2))) (q (q (w 0x1de415587070ed6 0x26e00187610ebe 0x2f63f685fb0d55 0x257c1e2891504e1) (w 0x11dc44440eb846e 0x3a427940eb81d6 0x26e01d809b01d6 0x26a075c89109e5)) (q (w 0x13c05c40f580b6 0x2e407482128173 0xec04d80f50176 0x26e0718b008077) (w 0x18c205cc1490075 0x33da05dc47b1662 0x35044c0836f0506 0x2722071c16f0042)))))))) (q (q (q (q (q (q (q (w 0x246c0468c3d1a1a 0x1e3c38486a1041e 0x2b60b780ac81eb 0x21fa07bc95f05d5) (w 0x7240ff891b002e 0x1d40b7815d0366 0xac07b8067006e 0x9dc14180f5015a)) (q (w 0x38c01b835519ee 0x2e40b7802100ea 0x2e40b780bb0076 0x7f431840178076) (w 0x174a00bc03b002e 0x10bc37a832b149e 0x87400e86e505ba 0xeec1fd851f08d6))) (q (q (w 0x1db439382e50a56 0x1a7c1cf811e803b 0x132056c0030eea 0xac2108769003a) (w 0xaac0568355037e 0x1dd43af87610ef2 0x5c0f187730ed6 0xc18780030076)) (q (w 0x13841078468803b 0x1e343c987850d42 0xf1448a8126809b 0x243c140b9846e) (w 0x78c09640bb8f26 0x5c01d801d02de 0x4042c9800681eb 0x49c1918277011a)))) (q (q (q (w 0xdc1aa8067046e 0xac03a80bb01ea 0x7400b80b9031a 0x13c09640078076) (w 0x740b781e3000e 0x432003c03b002e 0x4444d880890142 0x1e0018007005a)) (q (w 0x24b200bc3870fb5 0xef41a7401d860e 0x224c03f83488077 0x8dc1a4404f814e) (w 0x12c08d40678142 0xf1448a407f806e 0xbd2044c2370dde 0xf443b440b98a66))) (q (q (w 0x2c045b185e1015e 0x1d7c61a87790556 0x1dd41038707005a 0x3d600380030ec2) (w 0xc07a81310481 0xf5c001877881eb 0x1d7c3b080f50ee6 0xc3ba802d0eda)) (q (w 0x3d6001876b000e 0x1fac40e843f0135 0x97c6698531040e 0x2efc251800708f2) (w 0xaa04dcc21196a 0x3d43c5853701d2 0x127414c40f78136 0x116c4f484db0336))))) (q (q (q (q (w 0x14fc05a80d1005e 0x2c411b83c50076 0xee00383430256 0x1902068c54700d1) (w 0x26c01d806903e6 0x136a07cc0f701ea 0x3c41d486b90af2 0x7ba086c33f05ce)) (q (w 0x136c2df84df0296 0x222c0cd86710b2e 0x43401b8c2d0456 0x1c8c40e88130fe6) (w 0x4ca086c207067e 0xea435584db0336 0x46e19f82e701e2 0x125c26d84df03a1))) (q (q (w 0xdc4a888f90336 0xcfc1e887eb0236 0x177c42785e10556 0x190208dc2071602) (w 0x46c38982f10812 0x434103806901ea 0xdc0784069800e 0x1f94216888b023a)) (q (w 0x177c2c980690e2a 0x81c08682ab1602 0x3d401d800701a2 0x1a607c809b01ee) (w 0x146401b80f11269 0x1c7c3fe88270fde 0xec06880f900d2 0x3d4003809b01ee)))) (q (q (q (w 0xcfc1b480508077 0x14cc01583d3037e 0x272034c03b000e 0x1a404dc4750e9e) (w 0xee4d880070076 0x334c612853112a9 0x1a601d8007196a 0xec23b888901e9)) (q (w 0x22b44ab409d80d2 0x125c24d892e81a3 0x118a07bc2070cf6 0x18cc344835b0496) (w 0x1a404e80ea81f3 0x1c8a034c0f50076 0x1c5438e809d87ae 0x1c2438b870b0e3e))) (q (q (w 0x3fc43d894c81d7 0x2cc401b82f902be 0x11ec41081bf03aa 0x4363d1877b000e) (w 0x2a8c37484390dfd 0x31dc34a86890382 0x11ac28f87a90a46 0x46e11b8889078a)) (q (w 0x6fc01584210f51 0x46c3cd8179006e 0x1e943d1879d021a 0xec07a80030ef6) (w 0x55a086c069000e 0xcc079411b8486 0x118c15180510872 0x10b40a283d300ee)))))) (q (q (q (q (q (w 0x18844e481c70b4e 0x3fc08080b5011a 0x213c2b788ad0bbe 0x57c01b81e10b82) (w 0x171459881050812 0x11ec299874f0056 0xec034810d000e 0x314551405181ea)) (q (w 0x1de32d86931366 0x100c01b83c90d41 0x148c29580770456 0xf14235851f0f26) (w 0x1c10382371112 0xaa03bc7870e52 0x1e1403b80bb031a 0x1a401d80f50f1a))) (q (q (w 0x1bea03bc10d00a2 0x156421c844f0dfe 0xaac58085e111c2 0x73a05dc7fb1046) (w 0x24e0ed89510126 0x1abc35c83d70d59 0x24c01b80390792 0x148c29580bb034a)) (q (w 0x8dc1e2802b0a3e 0x24e0038207031a 0x30c66687e707ad 0x30e21b87fa8177) (w 0x10ec1f2847f0665 0x275412a814f087a 0xfc1ec82a5054e 0x1cfc40987f30086)))) (q (q (q (w 0x2ec5218325163e 0xac06181a5086a 0x81c03b8093031a 0x1a4003803b01ea) (w 0x43a034c051021a 0x14403480b1038e 0x26c4003803b01d6 0x216420480188077)) (q (w 0xdc0258c7b0166 0x81c053804f0692 0x334c3ed87f90f42 0x30d401d80070a62) (w 0x13e12986e88033 0xea028c3c30461 0x1c033805b80b6 0x7da00cc0190076))) (q (q (w 0x1e8c3d481c1009e 0xec003877b0f4a 0x640a48240809f 0x24a406885c080cf) (w 0x22c0af82770436 0xdc6328d0d143e 0x6fc1e589c90812 0x14cc01585c5014e)) (q (w 0x19c01d8019000e 0x19e00c80070136 0x372034c0a71391 0x1a240274077805e) (w 0xbc147404f8cca 0x1fc5a380b50192 0x85c027884f0b9e 0xec003877b0f46))))) (q (q (q (q (w 0x2d1c025804c809f 0x16c04580d703aa 0x12e01d801900ce 0x1e0c129843f00ed) (w 0x1e4c3c6804b035a 0x13c01d808b000e 0x222025c06700b6 0xec0ea802b0a66)) (q (w 0x11ec5d28a1e809b 0x33e2034c89100d2 0x20bc0d28cd119d2 0x179c42788ad0cf6) (w 0x9dc0af88770bbe 0x13429986ef124e 0x22c003804f0096 0x19c02d80690056))) (q (q (w 0x1bba025c03b0032 0x81c29982ab0852 0x1cd43ce87fb1002 0x1a4015804b0f0a) (w 0x123c033805b0116 0xec00380030032 0x4445ef8192800f 0xb6001802d0033)) (q (w 0x1daa003c03b000e 0xc3b087070036 0x15465a401b800e 0x5fc4f3403b8036) (w 0xdc47f837d05da 0x1c6c0a280e30bbe 0x1c8c1ca82ab0a62 0x2c387871f0e2a)))) (q (q (q (w 0xec00d8007062e 0x9401a80408077 0xc3b087070ed6 0x1c0904025800e) (w 0xec01280550f42 0x1c04c84e4806b 0x94003800b1722 0x208201ac0350076)) (q (w 0xa2c3cd854b0782 0x1e7441a8b7d0f52 0xd4092870b0f2e 0x10e405b403b800e) (w 0x179c38988ad0756 0x1c8c6088b010ea6 0x1c7c38a8395040e 0x6c01d800b0e1e))) (q (q (w 0xee0038035024a 0x1e6c020c3bf0491 0x243c01587a90516 0x1e5c3ce883516fa) (w 0xd43bd87a50e16 0x13a2025c03b000e 0x1d4c2f38713115a 0x81c39184e51602)) (q (w 0x1c7c38a8b91072a 0x12c00587090e1e 0x1c01a803b004a 0xee03a8cb4806b) (w 0x1e5c17c88eb0f35 0xa43ac404b800e 0xa420488ec8053 0x208402587a909c2))))))) (q (q (q (q (q (q (w 0xec5be890f0a62 0x1e5c3ce87a3106a 0x6c39587a50e16 0x1772026c007006a) (w 0x153c608816f032e 0x14c438d821519ee 0xd4026800b08f6 0x1c7404e801b000e)) (q (w 0x2c38b871f0e2a 0xd400d8317009a 0x1d404c401b800e 0xac003800b009b) (w 0x2c03a87a10a6e 0x13e00d8025000e 0x1b7c21c86ff106d 0x1c8c1558ced17ba))) (q (q (w 0x1c7c38a871d072a 0x13c384870b0e1e 0x13e00d8007006a 0x243c02580410055) (w 0x1e743d1883516fa 0xd400587a50f2e 0x13c00d8025000e 0x2e01a804f01d6)) (q (w 0x6e001803b0ec1 0x1de405681390891 0x9600580070006 0xd600180590015) (w 0x9dc0fc83db0fd5 0xee40e80a704a2 0x17a41db8277143d 0xec2048bd30c7e)))) (q (q (q (w 0x21c4298878b103a 0x6c003897503d2 0xd400580a70042 0x1f443a988ce8077) (w 0x72404381ff0efe 0x101c0d9840905da 0xdc0ae82570802 0x5bc07182d71a1a)) (q (w 0x8400d80070076 0xee01a800b014e 0x22cc02480e310e1 0x2c003803b072a) (w 0xb6201dc631006a 0xd8447f82530ae6 0x10611f8737173a 0xdc02083b11201))) (q (q (w 0x1fac19880811126 0x30943c580a712ea 0x12445988710a62 0x25d459180811126) (w 0x29c003803b0036 0x100200dc0350016 0x8f410a81970a9e 0x2c053801b02de)) (q (w 0x18c401d847b006a 0x1daa00dc00b0116 0x2c00d800305a2 0x11412686e88037) (w 0x1a8a01dc0070ef6 0x10609e84c104a6 0x1ea401d82570f35 0xd4005801b0f42))))) (q (q (q (q (w 0x35c0bd403b8a62 0xd4005801b000e 0xeb4156877e8097 0x22ec45684010756) (w 0x23342ef85e70812 0x1c492802f18b2 0x12c126804f840e 0x1c00d80a70076)) (q (w 0xee318800b006a 0xee01d808b0015 0x3434219899f0639 0x200415588f902be) (w 0x1e1406b8893006e 0xc3b580a70f3a 0x1bcc02288008097 0x1e14025824d0fca))) (q (q (w 0x2c001876b000e 0xec3fe879d040e 0x13200dc6310036 0x6c0018761000e) (w 0x1d8403a87a1118a 0x3a401a403b8006 0x1240e640458036 0x83c13b86b102d2)) (q (w 0x2243f5875303f2 0x32fc3c587c9072a 0x1c015803b0a6e 0x2c00d8045006a) (w 0x33ac06686b08093 0x13841ca8aeb0206 0x338465f878b0f92 0xac01d80070a6e)))) (q (q (q (w 0x12e024800b008a 0x1f24155843f17b9 0x338465f87d30f16 0x1c024804b0a6e) (w 0x284022802b0076 0xd408c80350016 0x1da201ac01b0016 0x29d405782071152)) (q (w 0x1c00187610ebe 0x29c1df89748077 0x8d43024045800e 0x94c37480ed005e) (w 0x23642b881bd0d46 0x10fc1d5863f0c6a 0x1e84022879b0f52 0x1c005877b0f2e))) (q (q (w 0xbe00d80350076 0x1dfc3e087530fa1 0x6543f54049800e 0xf405982110c7e) (w 0x94c45985870092 0xbc1038045009e 0x6c005803b014e 0x2d3c017c007006a)) (q (w 0x11600384988077 0x2adc20683eb06bd 0x179c27588ad17a6 0xaac58088ff0db6) (w 0x200c1eb875305b2 0x14dc65f878b0e6e 0xec1038045072a 0xbe01a802f0056)))))) (q (q (q (q (q (w 0xee05380d7063d 0x94c6328b951a8d 0xec3cd8045825e 0x20d405382910f46) (w 0xc3bd87970ec2 0x58c0124049800e 0x96005801b005e 0x12e3e583d70fa1)) (q (w 0x136003877f0f8a 0x16d405587530179 0x2cc30a863f0ce2 0x13c1298587007a) (w 0xec148804d072a 0x1241038025014e 0xbc00380350016 0x1043d440258036))) (q (q (w 0x6c00583df0f46 0x1e5c3bd802f006a 0x1c41a80030ec2 0x1e5c022877a8077) (w 0xf60018761000e 0x22ec12984410dd1 0xeac6b886330d46 0x1ea40eb843f0656)) (q (w 0x1e8c23a868b10ca 0xbc01a801b007a 0x1c41a87970ef6 0xf600580030ec2) (w 0xee01e803b0f35 0x1d4c3b981b90ed1 0x1db453a877907ae 0x6c00380030ebe)))) (q (q (q (w 0xd401d8207005e 0xcac1f48626807b 0x199c0eb82f11602 0x1a2c43287c10fa2) (w 0x1f14025847507be 0x6c01780070efe 0xec10380250056 0x1bba020c03d006a)) (q (w 0x1e0c21f8c5704ee 0x1b12022c79307be 0x204433788ad0cf2 0xe543c980450f1a) (w 0x23640f282d8808b 0x126103861511fe 0xbb41f584270dd9 0x21940eb832b06f2))) (q (q (w 0x12e1ca84750d16 0x57c5808cd10cf5 0x18fc13985e911b2 0x1360b28bd304ee) (w 0x32f454586d307ad 0x284005404f881e 0x12c0274055807a 0x123c00580450092)) (q (w 0xac01d803d0082 0x6c01a802f004a 0x1240258055009a 0x81c01e8041008a) (w 0x123c012802b0076 0x6c0058035005e 0x1fe2012c00b0116 0x1dac0748025118a))))) (q (q (q (q (w 0xbe00d8003004a 0x943b581190015 0xd6017801b0006 0x217a01dc2ab1001) (w 0x69401d8223190a 0x1dac39a83df0ff6 0x66c589403b891e 0x242201ec20710be)) (q (w 0x75c01e815f06ce 0x2004432868b0556 0x24c40c1403d88ea 0x1fec40082071602) (w 0x6c01d87e5007a 0x1dac00387c30f0a 0xd4103802f0006 0x284012879d0ffa))) (q (q (w 0xc00580250ed6 0xc01689b10007 0x1e1c6849e8007 0xb02005c2870005) (w 0xa00dc00308f2 0xc00d80db0562 0x9611680028037 0xa016c2bb0005)) (q (w 0x6dc001402f836a 0xee11c8002806b 0xa01ec0db0005 0x364001404181a6) (w 0x12614b8002808b 0xa025c2930005 0x354001404d8196 0x1560678002809f)))) (q (q (q (w 0xa02dc29b0005 0xa740014067853e 0x1d6150800280d3 0x31a03bc00b0449) (w 0x6c4001407f8016 0x24e1198002810f 0xa04cc2bd0005 0x1b34001409b852a)) (q (w 0x2ae0b98002813b 0xa056c6f90005 0x276c00140b189aa 0x2ee5a08002816f) (w 0xa05ec6370005 0x1c8400140c38652 0x31e5848002818b 0xa064cb8f0005))) (q (q (w 0x1d5400140cb8636 0x33e3c08002819b 0xa068c9670005 0x254c00140d3909a) (w 0x35e2bf800281ab 0xa06cc25d0005 0x22ac00140db9452 0x38e132800281bb)) (q (w 0xa074c8fb0005 0x9b400140eb84ce 0x3ce1b6800281db 0xa07ac1810005) (w 0x9e4001400d801a 0x2600580088207 0xa082c9610005 0x6ec001410d831e))))))))) (q (q (q (q (q (q (q (q (w 0x4464218002821f 0xa08ec5ab0005 0xb04001411f851a 0x49648f80028243) (w 0xa093c24f0005 0x2b9c001412b858e 0x2e005805c825b 0xa02ec7010005)) (q (w 0x39c001412f844e 0x4a6094800281cf 0xa098c2a90005 0xb6c001413382ea) (w 0x4fe1698002827b 0xa09ac1350005 0xbbc0014085810a 0x5160fa815c8007))) (q (q (w 0x30d400d847700bd 0x543ed405f96c6 0x11dc043888902ba 0x6e02f80210036) (w 0x24c00d803d00e9 0x188c099401b80be 0x2d8c5ba8c33084a 0x2c403c80b5194a)) (q (w 0x17e61a801b006a 0x17c23b811d16c5 0x17e5ab89b1186a 0x35a00ec3550039) (w 0x83c0ac413386aa 0x5462081330d62 0x30943f5881d0f42 0x48401087db0a62)))) (q (q (q (w 0x48a0a4c0f508f2 0x1c1200ec387003a 0x21c0e5815d0506 0x740a441238042) (w 0x6c02f84790242 0x1434211401d8946 0xb0c31986011176 0xcc421f8bdd0756)) (q (w 0x30943f5881d0f42 0x6c07a853110e2 0x17c23c8121003a 0x8ba00bc0170946) (w 0x3fc165801d806e 0x166c3a487130f36 0xeac31f86350bd2 0x42c05a82a3124a))) (q (q (w 0x3b40668131026a 0x3d411b810d006a 0x52e23b81248293 0x17c00b801b0292) (w 0xb2c00e8b168293 0xa8c3a485e10b2a 0x4c409a810b016a 0x8dc01a80ed019a)) (q (w 0x1f943ce814b01ea 0x5c00d81490e2a 0x3b200bc9b100be 0x39c5b1401b8126) (w 0x2640ae401d802e 0x1f6c092402d805a 0x74073801b08ee 0x5e00b804f002e))))) (q (q (q (q (w 0x6e01a83c11265 0x1e6a00ec3c51265 0x1e8c3d486a301c2 0x774029800c80bf) (w 0x204203400d8412 0x2aa431840e180f2 0xd423d80170432 0x3d4180863081eb)) (q (w 0x6c31840f5802e 0x2f743b5401b81ea 0x1dd43b987790eca 0x6c49285350293) (w 0x35403482a301ea 0x11ec130815d004a 0x6e0438017006a 0x6a012c50509cd))) (q (q (w 0x14d4007401b8172 0x2043188401001f 0x18c200dc01b00f2 0x1d403d8083060a) (w 0x1a6a01ac01b002e 0x1c5438e871302b2 0x1a638f87230bfe 0x18c400b800f0b89)) (q (w 0x4f409f815c801f 0x19c04c8c2680eb 0x5c03a847b04f6 0x19e00780350036) (w 0x72457d84070c61 0x3ac041807b1642 0x19c00d812101da 0x318401b80d680eb)))) (q (q (q (w 0x1da43728765022a 0x2ed461387730ef2 0x11ec13d807b8a6a 0x6c00b806700ea) (w 0x6c096800f006a 0x5c3718630801f 0x3843184035801e 0x2fdc0ec81c915f6)) (q (w 0x5c09080b7001a 0x3600d800f006a 0x11ec13d805500f5 0xf401a8017001a) (w 0xc9a006c01b001e 0x1dac0158551013e 0x14cc00f87690eca 0x48408f80c90a6a))) (q (q (w 0x941444067816a 0x1da43728765088a 0x2ed43ba87730ef2 0x3402a80670a6a) (w 0x3c05a8035007a 0x512006c01b002e 0x32007c13306aa 0x7744c0400d8172)) (q (w 0x245b7401b86aa 0xac013800991b6 0x341e682fd0602 0x18c0774025802e) (w 0x77401981991302 0x1f3c456806e804f 0x19b41658cc30bce 0x1a4459805f0eee)))))) (q (q (q (q (q (w 0x234038802700a6 0x150429584010312 0xf0c17f851f122a 0x5ac1e6808500ae) (w 0x522013c0170976 0xa8c29d8b6f1586 0xd2c013802b11ea 0xa8c15f8025003a)) (q (w 0x34094805d0076 0x7600b808702ba 0x1a429d83970ed5 0x14ec0a440259166) (w 0x3400e80b0804f 0x18cc29d8136803b 0x249404b80fd0b26 0x374015803d00d2))) (q (q (w 0x26c05a83010036 0xf34006812902d6 0x7744b5401b802e 0x10040158303004a) (w 0x31401e89150a82 0x26c09480790102 0x5c0b583cd0092 0x21c0ae800d0036)) (q (w 0x15415f401b803a 0x372012c03b00b6 0x16ec46a40338132 0x3fc2ca88e111b6) (w 0x147c49280690a46 0x7ac01b8081007a 0x42c05a81290096 0x5c371800d0066)))) (q (q (q (w 0x34007802501a2 0x16a007c01b003a 0x382012c2bf0076 0x5c0e4889b094a) (w 0xd60ec80d08067 0x249415180270055 0xd401e80b70066 0x5c0948055004a)) (q (w 0x34007801b003a 0x24015400f82ee 0x8c402883c50013 0x364d8800d001e) (w 0x3b407580cb1641 0x11ec1238214801f 0x3a401081c9001e 0x1c1414181910246))) (q (q (w 0x3e006801702de 0x3400780790255 0x39c318400d802e 0x37c015400f801a) (w 0x46200dc00d01ce 0x5c006801b001e 0x50c25a872a801b 0x12bc4278244801f)) (q (w 0x81c43b84310bbe 0x20d403986c6802f 0x760c581f08037 0x92429983c10055) (w 0x19b2010c7750eca 0x1daa012c207056e 0x2fc2ec40218042 0x14cc015876b14ea))))) (q (q (q (q (w 0x7c3ba80210ed2 0x3453f87650ef2 0x7c08985350e0e 0x2ea00fcc350a6a) (w 0x100401784a50102 0xb842a6815d080a 0x29406380db002a 0x5b438240158126)) (q (w 0x5400f4021850a 0x25406d40158c62 0x362013c0a5018e 0x1f6c00f800d002a) (w 0x4143cd4015802a 0x2fc1d585d90872 0x20d427080290812 0x1ea439587a30f3a))) (q (q (w 0xa61f38047091e 0x12bc456838904a1 0x227c2e185c1011a 0x9dc382815f03de) (w 0x81c0238395002e 0x23e408d889c802f 0x282c1104033840e 0x1c14292865104ee)) (q (w 0x57c0028c6702fa 0x34cc1c9838f0066 0x200411586710f7e 0x1cd43fa86470ff6) (w 0x96c0148207002e 0x5e3188047091e 0x1429284470aa9 0x1efc5cd80330736)))) (q (q (q (w 0x18fc33886930eae 0x1b403e40058456 0x1efc1cd86cb0206 0x10c01f863f0ce2) (w 0x1f143e18cc3000a 0x1e5c41687cb04b6 0xa6247872f0fa2 0x21dc01ac27701b5)) (q (w 0x343cb80290bd2 0x3400f8017188e 0x13840024017802a 0x1cdc401881d0ff2) (w 0x96c0238c250a62 0x5c65a8871040e 0x1600a800d003e 0x202c1fc83e10db1))) (q (q (w 0xc403240178ffa 0x10e465d8afd005a 0x8ec2938caf0ab2 0x3fc05a80170ad6) (w 0x202c16485df0b26 0x80463280210e76 0x1a4c00687a50406 0x209c3fe863f071a)) (q (w 0x1ff41c680168053 0x149c2c887ee802f 0x5c505856b0052 0x1cec405863f0d26) (w 0x80c10087fd104e 0x7c2014c00d0f4a 0x1fc0cd800102ce 0x612d841d01e6))))))) (q (q (q (q (q (q (w 0x1fbc15c801306fd 0x16a431988ff0002 0x2b8c51880170b16 0x40407f82b31416) (w 0x166c4d782c9191a 0x202c01485e911b2 0x1ff441387cd0e76 0x1e941018021091e)) (q (w 0x1b62000c035001a 0xb2c1668a0b0502 0x18fc00b80110bbe 0x202c00680010456) (w 0x1e9441387cd0e76 0x14339826b19a6 0x600a800d003e 0x162cd83f10165))) (q (q (w 0x3cc43b819b0309 0xad436f85e911b2 0x9433888370566 0x13844088bd10db6) (w 0x1c544e680210e46 0x1c3c38b870304b6 0x1c2c10380150e3a 0x34000871f003e)) (q (w 0x60008bbf091e 0x76c151819b00b5 0x4e04680931146 0x80410184a70451) (w 0x5e2ef8633000e 0x4240b381a703e1 0x72010c08f0b5e 0x80c51885a902ce)))) (q (q (q (w 0x7413f8880803b 0x84003863f0bd2 0x164c546808f0406 0x5c4278047002e) (w 0x120c699880a803b 0x153c06d40218902 0x1e84012c5c5154e 0x32014c5311042)) (q (w 0x2eb46994027804e 0x1cc401984e102be 0x19c401387e30fba 0x14cc0068207000a) (w 0x1623d80290a62 0x14cc00280250fbd 0x6fc015400588f6 0x542998005006e))) (q (q (w 0x32002c01f0002 0x143ed801f01b2 0x5423d8024800b 0x146088001003e) (w 0x605c8005177e 0x16020838306b9 0x208200ac1070001 0xdc13b889d024e)) (q (w 0x31c5a3827102be 0x34049808b0142 0x402780150002 0x2d408740018172) (w 0x3454680ff011a 0x340238001021a 0x1e5a00ac001021a 0x29fa00dc79d0036))))) (q (q (q (q (w 0xac103891b0a76 0x164c00b401f812e 0x209c3ba8ac11236 0x1f3436c880b0e76) (w 0xac00f86730ffa 0xcbc353401f812e 0x66c0e182431242 0x76c45185970282)) (q (w 0x40238a8d18d6 0x960068207091e 0x9e365827d0ec9 0x7c0138025145d) (w 0xac5c8800d0036 0x26c400080e5012e 0x30c40088006803f 0x81c5aa8b7516ae))) (q (q (w 0x21dc2f388ad0bbe 0x2484007802116ee 0x21dc2ef85e5109e 0x26c4006801f16a6) (w 0x842003c001010a 0x32445ab877114ea 0x40428207008e 0x2d4c5d98027001a)) (q (w 0x2d8c4d8801f000e 0x34c50f4007803e 0x411b84750eb6 0x13a42ec879a801f) (w 0x18cc29b8799010a 0x1e743d080150b26 0x409a810d0e16 0x464d88007001e)))) (q (q (q (w 0xafc0f8819b0261 0xc0a9815102be 0x3400080ab019e 0x57c088809c803f) (w 0xa8c066819b03e2 0x177c00f82770592 0x542cb85930b7e 0x34000810d008e)) (q (w 0x59438f401f801e 0x34000810d081e 0x20dc204891c8043 0x21462b81650872) (w 0x43400680210e22 0x8638a86bd0002 0x81c098819b10bd 0x57c151871f057e))) (q (q (w 0x33c001815302a2 0x7c01082770156 0x3400089b10022 0x1e6a003c007001e) (w 0x2e7c17684090de2 0x4006892308ce 0x1e7446a8011906a 0x18445be80070f46)) (q (w 0x231c2c986330b2e 0x1b1c3cb87610e16 0x1da200fc9b1001a 0x1dac0578a750c1a) (w 0x81c1d187730ef2 0x340238001010a 0x199c125807c8043 0x2e6c05a839b10fa)))))) (q (q (q (q (q (w 0x248445680fd12f2 0x17942f3859311c2 0x330c59d85df0bc2 0x40068085105a) (w 0x1f0c3e2801f1362 0x24400387cb0fa2 0x1c01087650d96 0x129a010c01f1362)) (q (w 0x76c3198281033e 0x40400e85931236 0x29fc3b286c30ed6 0x15dc29d87270eda) (w 0x84015809711b6 0x26c40068007091e 0x845b1401d803e 0x344c50c401d803a))) (q (q (w 0x4006861b010a 0x26c400387230043 0x1c1c13e87150e1e 0x235c00e86bd003e) (w 0x57c067401d803a 0x81c43b81ef04ee 0x1e8a00fc001001a 0x11c003879d0022)) (q (w 0x1844000810d001a 0x542c986330b2e 0x212008c01d1362 0x340238011003e) (w 0x165c2df8001021a 0x26c400a85930bbe 0x6c3cc4011803a 0x43a00dc011001a)))) (q (q (q (w 0x5c65d80130082 0x1ff4405811700fa 0x18cc09a86d9104a 0x6c00f801108a6) (w 0x165c2df85930bbe 0x40868047002a 0x46006801d1362 0x1b6c13b82a30005)) (q (w 0x3430d80850042 0x4d438a8001021a 0x18ec5e940038002 0x103c30d871f1432) (w 0x1c2c38a80030e22 0x26c409a80110d7a 0x740868007001a 0x40b140038002))) (q (q (w 0x21f2008cd4f000f 0x79c4bc4013808a 0x1a544908b790996 0x1764319863911fe) (w 0x1384009879b0662 0x404288350f52 0x1e8c1c3800d0f2e 0x1e743b080030022)) (q (w 0x64c02680e28023 0x235200ac001001a 0x49c00140118022 0x404440178022) (w 0x440078b4c8037 0x18044fb87e0801f 0x4943cd846b087e 0x3c3d181350036))))) (q (q (q (q (w 0x1e5c00180010f4a 0x5c3cc840f0022 0x135a007c6c70f3a 0x28c0008003000e) (w 0x11d406140078006 0x460038b630002 0x57417184bb0e49 0x11d405e802f0a52)) (q (w 0x445b184750622 0x315a003c001000e 0x10e418c852b141e 0x74c190899f0312) (w 0x1141df86b30046 0x461c38001001a 0x22b409c81a300dd 0x2e5c42788ff1242))) (q (q (w 0x177c2f285e7192e 0xe541c3887718ae 0x138450586da802f 0x1db43b987790bde) (w 0x3413e82810e4e 0x4042838707ce 0x1b5c03586ce803b 0x4400b801d0dba)) (q (w 0x40428387001a 0x1140e94011891e 0x221c3408439124a 0x24840d186ad0272) (w 0x177c2f2884f11fe 0x1dac3fd88011676 0xe1c00680110da2 0x3c0038001010a)))) (q (q (q (w 0x32e428740118006 0x24844bc89f50272 0x2cec2f085e511c2 0x1b2c3b287d10f96) (w 0x1c00180110f86 0x40428207070e 0x30c2008c00d001e 0x2d5c5aa801704fa)) (q (w 0x21400880590026 0x1c006800f0006 0x25e43bc40118002 0x18e413e89210ee6) (w 0x81c207867902ca 0x23d44a08a57072a 0x4401580151456 0x1c006800f0006))) (q (q (w 0x46184813a800f 0x4e003801b0005 0x1bcc3f288870e91 0x24942f08c57002b) (w 0x2d40268277059a 0x2140878271040e 0x43411b800d014e 0x5200bc001026a)) (q (w 0x179c45682750756 0x9dc4928c8d0bc2 0x43c13880b5009a 0x4d40868237001a) (w 0x1c00980170002 0xc0508003001e 0x1c0018019000e 0xdcc0868b528007)))))))) (q (q (q (q (q (w 0x3e0008003000f 0x1ea404887f10201 0x1b1c3b0879d0f36 0x87c67c40138e16) (w 0x1b4c35f86cf002b 0x34030826f0da2 0xdc00083d30342 0x5e2e28409037e)) (q (w 0x1da43b580150ef1 0x3400b87270eda 0xf4c0d08373021a 0x10240df80370002) (w 0xba438a40158b8a 0x5435e8707106e 0xdc2048013040e 0x6fc2e280850342))) (q (q (w 0xdcc086800d07a6 0x29b2009c0010006 0x18ec428401588ea 0x1a5407c40179022) (w 0x11ac37f89b30872 0xcac00b839d0186 0x27f4372869f000a 0x81c17b84e105e6)) (q (w 0x1dd43b587730ef2 0x43432e876d0d86 0x34000801506e6 0x43400988d511ae) (w 0x24000800306e6 0xc1b9810d0026 0xd0c05640058002 0x4e00180098002)))) (q (q (q (w 0x11dc5b180010239 0xc1b9810d0026 0x3a009c0050002 0x280c1a8400f800a) (w 0x3c40f983710772 0x31bc01b86b1002b 0x3429c827d04de 0x41b9810d1862)) (q (w 0x1a7c01b8014802f 0x4340068c6f1236 0x77a00cc00106e6 0x164c505863f06b6) (w 0x81c08088a3030e 0xdc00a899c8037 0x41b9810d001a 0x5400d876a802b))) (q (q (w 0x1c9c3b680190502 0x2dd46188c33002e 0x81c0008373021a 0x2c0f64017801a) (w 0xdfc4278d330b6e 0x51c2ef84970182 0x2e10382cd113a 0x2c0548cf90ed5)) (q (w 0x540c3863f0ce2 0x244393876d0ee2 0x15145ba8c31011e 0x4c1b9810d002e) (w 0x2141038003097e 0x34002800f0002 0xc1b9810d194a 0x53403b400b8002))))) (q (q (q (w 0xc4c63384b704d2 0x25e469985c90c9e 0x164c2e58921059e 0x2cec39b85df0bca) (w 0x4048853904fa 0x56270800d040e 0x26cc159841f0d01 0x67c24884b3029e)) (q (w 0x3f416780f71a66 0x164c42786951242 0x5e27085df0bca 0x1dac0a783d90035) (w 0xb2c140827f056a 0x341038017059a 0x133a00bc76d0e4e 0x3ec15983a1088e))) (q (w 0x62c30b83330072 0x12cc08483571252 0x69c2588491092e 0x248407b89791a66) (w 0x213c45d869511c2 0xb342ef85e10bca 0x6604784e1040e 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,115),(1,206),(2,15503441952),(3,126457729663040),(4,15772377295),(5,129207045963808),(6,46),(7,10603724832),(8,69521167443921292860301328),(9,14698135584),(10,38217840459823578806558265476731101209),(11,2029537973027263088444163037120864862827913238),(12,766332336846614670054615017560104653398076828650815299607),(34,14698143899),(44,12215115830),(66,14429339760),(113,128653196148783),(123,747749939867752461023859564586),(134,12281856078),(151,113810125070481),(172,309519165923789312967666040849),(173,70730646931614497103020064),(187,1490977),(197,32342455257719094366240774),(213,4169401060404111015953),(490,134154915864690),(560,1040449725315407986),(810,3416427),(814,1753143),(832,309519165923766780676683456544),(1031,309520072249192106574746091552),(1063,3383599),(1126,29319845722916825407553568),(1240,1294369),(1388,6715317473095985897526),(1451,15436529760),(1453,15436529776),(1457,15436791990),(1466,15436529788),(1467,126456052301854),(1560,15436529688),(1561,126458468417626),(1689,13577312604388730609711),(1703,15435563063),(1706,128658296979562)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2539082 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (w 0x199426484911a65 0x3dc2de884f0caa 0x64140827f0316 0x1db43b88017011e) (w 0x30cc27080150e4e 0x4346aa8b751862 0x34000800306e6 0x2d8c042800b16ee)) (q (w 0xc1b9810d001e 0x26c400980050002 0x164230865c800b 0xc1b9810d000a) (w 0x10241ea400b8002 0x4440788cd0a46 0x10fc13e82070356 0x30c429c8b5716b6))) (q (q (w 0x246198b6316ea 0x43400680591a9e 0x2c002800306e6 0x400340098002) (w 0x38a003c0030016 0x24000800d008a 0x44340400f800a 0x2d8c5ab8159087e)) (q (w 0x30cc0048d5516ea 0x4345ad8207001e 0x4001800506e6 0x14e400680070016) (w 0x4bc56c86808023 0x2dd45ab815b087e 0x3c61980091aaa 0xdcc0868b5b040e)))) (q (w 0x2c0008003000a 0x5dc008800d000e 0x40018373021a 0x0) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1_H3_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z887 := (m.upC 17 0 [16, 25] (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1716 := (m.upC 33 0 [32, 41] (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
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
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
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
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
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
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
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
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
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
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h59 h69 h73 h76 h95 h97 h124 h128
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u73 (R u65 Z25 65) 73)
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u9 := (R u73 Z406 73)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u123 := (R u59 Z3018 59)
  have u60 := (R u124 Z3071 124)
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
  have u126 := (R u128 (R u127 (R u124 Z3291 124) 127) 128)
  have u120 := (R u128 (R u127 (R u124 Z3295 124) 127) 128)
  have u112 := (R u128 (R u127 (R u124 Z3296 124) 127) 128)
  have u96 := (R u128 (R u127 (R u124 Z3297 124) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2539082 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4140 u112 112) u126 126),(R u1 Z8 1),(R u1 Z8 1)⟩,Z1184,(R (R Z2219 u111 111) u123 123),Z3654⟩,⟨(R u73 (R u65 Z450 65) 73),Z1411,(R u34 (R u18 Z2557 18) 34),Z3857⟩,⟨(R (R Z749 u31 31) u47 47),Z1789,(R (R Z2884 u55 55) u64 64),(R Z3960 u126 126)⟩,⟨(R u18 Z982 18),Z1997,Z3420,Z4054⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4159,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1242,Z2294,Z3721⟩,⟨(R u73 Z550 73),(R (R Z1499 u95 95) u125 125),Z2623,Z3902⟩,⟨Z785,(R u98 Z1828 98),(R (R Z2964 u123 123) u125 125),Z3978⟩,⟨Z1032,Z2033,Z3491,(R Z4073 u96 96)⟩⟩,⟨⟨Z315,(R u18 Z1297 18),Z2333,Z3765⟩,⟨Z633,Z1617,Z2707,(R Z3922 u76 76)⟩,⟨(R u18 (R u1 Z833 1) 18),Z1886,(R u128 (R u124 Z3109 124) 128),Z4017⟩,⟨(R u18 Z1077 18),(R u73 Z2103 73),Z3542,Z4104⟩⟩,⟨⟨Z379,(R u59 Z1351 59),(R (R Z2456 u47 47) u64 64),Z3817⟩,⟨Z694,(R u34 (R Z1729 u2 2) 34),Z2755,Z3941⟩,⟨Z922,(R u98 Z1937 98),Z3319,(R Z4035 u96 96)⟩,⟨(R u82 Z1121 82),(R u98 Z2157 98),Z3615,Z4121⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4144,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1192,Z2223,Z3668⟩,⟨(R (R Z484 u2 2) u9 9),Z1455,(R u98 (R u82 Z2583 82) 98),Z3873⟩,⟨(R (R Z773 u95 95) u111 111),Z1799,(R u59 Z2916 59),Z3965⟩,⟨(R u82 Z997 82),(R (R Z2010 u111 111) u119 119),Z3446,Z4058⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z4166 u126 126),(R u1 Z212 1),(R u1 Z212 1)⟩,(R u73 Z1264 73),(R (R Z2302 u47 47) u61 61),Z3735⟩,⟨Z575,Z1503,(R (R Z2642 u119 119) u123 123),Z3907⟩,⟨Z790,(R u98 Z1841 98),(R Z2989 u60 60),Z3985⟩,⟨Z1043,(R (R Z2061 u112 112) u120 120),Z3498,(R (R Z4078 u96 96) u126 126)⟩⟩,⟨⟨Z334,(R u18 Z1305 18),Z2342,Z3784⟩,⟨(R u73 Z645 73),(R (R Z1629 u31 31) u64 64),(R (R Z2722 u55 55) u61 61),(R Z3926 u76 76)⟩,⟨(R u18 Z887 18),(R (R Z1903 u69 69) u97 97),(R u128 (R u124 Z3114 124) 128),Z4022⟩,⟨(R u18 Z1088 18),(R u34 Z2122 34),Z3560,Z4108⟩⟩,⟨⟨Z402,(R Z1362 u31 31),(R Z2461 u64 64),Z3828⟩,⟨Z711,(R u98 Z1740 98),Z2762,(R Z3946 u96 96)⟩,⟨Z948,(R u98 Z1944 98),Z3327,Z4040⟩,⟨Z1135,(R u59 Z2173 59),Z3619,Z4126⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4148,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1205,Z2236,Z3684⟩,⟨Z518,(R (R Z1473 u31 31) u61 61),(R u59 Z2596 59),Z3878⟩,⟨Z777,(R u34 Z1810 34),(R u59 Z2928 59),Z3970⟩,⟨(R u82 Z1007 82),Z2016,Z3456,Z4062⟩⟩,⟨⟨Z287,(R u73 Z1271 73),(R Z2324 u111 111),Z3756⟩,⟨Z590,Z1510,Z2653,Z3912⟩,⟨Z794,Z1866,(R u63 (R u59 Z3029 59) 63),Z3995⟩,⟨Z1051,Z2070,Z3517,(R Z4085 u112 112)⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),(R u82 Z1323 82),Z2362,Z3800⟩,⟨(R u73 Z651 73),(R u34 (R u1 Z1666 1) 34),Z2733,(R (R Z3931 u76 76) u112 112)⟩,⟨(R u82 Z906 82),(R u34 Z1910 34),(R u124 (R Z3121 u123 123) 124),Z4026⟩,⟨(R u82 Z1103 82),(R u34 Z2131 34),Z3591,(R Z4113 u126 126)⟩⟩,⟨⟨(R u73 (R u65 Z434 65) 73),(R (R Z1390 u95 95) u123 123),Z2512,Z3832⟩,⟨Z721,Z1753,Z2778,Z3951⟩,⟨(R (R Z964 u67 67) u81 81),Z1955,Z3339,Z4044⟩,⟨(R (R Z1155 u31 31) u55 55),(R u59 Z2186 59),Z3635,Z4130⟩⟩⟩,⟨⟨⟨⟨(R Z164 u2 2),(R Z4154 u120 120),(R Z164 u2 2),(R Z164 u2 2)⟩,(R (R Z1233 u96 96) u120 120),(R u124 Z2257 124),Z3697⟩,⟨Z529,(R Z1494 u95 95),(R u59 Z2608 59),Z3896⟩,⟨Z781,(R u34 Z1815 34),Z2958,Z3974⟩,⟨Z1021,Z2021,Z3465,(R Z4068 u96 96)⟩⟩,⟨⟨Z308,(R u73 Z1280 73),Z2329,Z3761⟩,⟨Z622,Z1525,(R u124 Z2681 124),(R Z3917 u126 126)⟩,⟨Z805,Z1875,(R u63 (R u59 Z3036 59) 63),Z4007⟩,⟨(R (R Z1070 u69 69) u81 81),Z2093,Z3525,(R Z4095 u120 120)⟩⟩,⟨⟨Z353,(R u82 Z1332 82),(R (R Z2379 u112 112) u126 126),Z3808⟩,⟨Z660,(R u34 Z1715 34),(R Z2749 u119 119),(R (R Z3936 u76 76) u120 120)⟩,⟨(R u82 Z912 82),(R u34 Z1918 34),(R (R Z3200 u61 61) u64 64),(R Z4030 u120 120)⟩,⟨(R u82 Z1113 82),(R u98 Z2145 98),Z3602,Z4117⟩⟩,⟨⟨(R u73 (R u65 Z443 65) 73),Z1395,(R (R Z2538 u81 81) u97 97),Z3850⟩,⟨Z726,Z1770,Z2878,Z3955⟩,⟨(R u18 Z971 18),(R (R Z1979 u47 47) u55 55),Z3373,(R Z4049 u126 126)⟩,⟨(R (R Z1179 u95 95) u119 119),Z2200,Z3642,(R Z4135 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4141,(R u1 Z10 1),(R u1 Z10 1)⟩,Z1187,(R Z2220 u123 123),Z3661⟩,⟨(R u73 (R u65 Z452 65) 73),(R u124 Z1424 124),(R u34 (R u18 Z2560 18) 34),Z3861⟩,⟨Z751,(R (R Z1794 u67 67) u97 97),Z2912,Z3961⟩,⟨(R u18 Z983 18),(R (R Z2005 u111 111) u119 119),Z3424,Z4055⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4161 u126 126),(R u1 Z206 1),(R u1 Z206 1)⟩,(R Z1259 u9 9),(R (R Z2297 u47 47) u61 61),Z3724⟩,⟨(R u73 Z551 73),Z1500,Z2624,(R Z3903 u96 96)⟩,⟨Z786,(R u98 Z1829 98),Z2965,(R Z3980 u126 126)⟩,⟨Z1037,Z2041,Z3493,(R Z4074 u96 96)⟩⟩,⟨⟨Z317,(R u18 Z1299 18),Z2335,Z3767⟩,⟨Z634,Z1620,Z2710,(R Z3923 u76 76)⟩,⟨(R u18 (R u1 Z836 1) 18),Z1892,(R u128 (R u124 Z3110 124) 128),Z4018⟩,⟨(R u18 Z1081 18),(R u73 Z2106 73),Z3543,(R Z4105 u112 112)⟩⟩,⟨⟨Z384,(R u59 Z1356 59),(R (R Z2458 u47 47) u64 64),Z3823⟩,⟨Z695,(R u98 Z1735 98),Z2756,Z3943⟩,⟨Z924,(R u98 Z1938 98),Z3321,Z4036⟩,⟨Z1126,(R u98 Z2158 98),Z3616,(R Z4123 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z4145 u120 120),(R u1 Z99 1),(R u1 Z99 1)⟩,Z1197,Z2224,Z3670⟩,⟨(R (R Z511 u66 66) u76 76),(R (R Z1469 u31 31) u61 61),(R u98 (R u82 Z2586 82) 98),Z3874⟩,⟨(R (R Z774 u95 95) u111 111),(R u34 Z1801 34),Z2922,(R Z3966 u96 96)⟩,⟨(R u82 Z998 82),Z2011,Z3447,Z4059⟩⟩,⟨⟨(R u1 Z213 1),Z1265,Z2307,Z3738⟩,⟨Z586,Z1504,(R (R Z2645 u119 119) u123 123),Z3908⟩,⟨Z791,Z1852,(R u124 Z2994 124),(R Z3987 u96 96)⟩,⟨Z1044,(R (R Z2062 u112 112) u120 120),Z3500,Z4079⟩⟩,⟨⟨Z335,(R u18 Z1306 18),Z2343,Z3793⟩,⟨Z647,(R (R Z1630 u31 31) u64 64),(R (R Z2724 u55 55) u61 61),(R Z3928 u76 76)⟩,⟨(R u18 Z890 18),(R (R Z1904 u69 69) u97 97),(R u128 (R u124 Z3115 124) 128),Z4023⟩,⟨(R u18 Z1089 18),(R u34 Z2125 34),Z3572,Z4109⟩⟩,⟨⟨Z403,Z1370,Z2488,Z3829⟩,⟨Z713,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2767,Z3947⟩,⟨Z950,(R u98 Z1948 98),Z3328,(R Z4041 u112 112)⟩,⟨(R (R Z1151 u31 31) u55 55),(R u59 Z2178 59),Z3620,Z4127⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),(R Z4151 u126 126),(R u1 Z103 1),(R u1 Z103 1)⟩,Z1211,Z2241,Z3686⟩,⟨Z519,Z1479,Z2598,Z3879⟩,⟨Z778,(R u34 Z1811 34),Z2946,Z3971⟩,⟨(R u82 Z1008 82),Z2017,Z3460,(R Z4064 u126 126)⟩⟩,⟨⟨Z288,(R u73 Z1273 73),(R (R Z2325 u111 111) u125 125),Z3758⟩,⟨Z591,Z1513,Z2654,Z3913⟩,⟨Z795,Z1867,(R u63 (R u59 Z3030 59) 63),Z3997⟩,⟨Z1053,Z2076,Z3519,Z4088⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),(R u82 Z1325 82),Z2364,Z3801⟩,⟨Z654,(R u34 (R u1 Z1668 1) 34),Z2745,(R Z3932 u76 76)⟩,⟨(R u82 Z907 82),(R u34 Z1911 34),Z3197,Z4027⟩,⟨(R u82 Z1107 82),(R u34 Z2132 34),Z3594,Z4114⟩⟩,⟨⟨(R u73 (R u65 Z437 65) 73),(R (R Z1392 u95 95) u123 123),Z2513,Z3847⟩,⟨Z722,Z1763,Z2789,(R Z3952 u112 112)⟩,⟨(R (R Z966 u67 67) u81 81),Z1958,Z3341,Z4045⟩,⟨Z1161,(R u59 Z2190 59),Z3637,(R Z4132 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z191 u66 66) u67 67) u76 76),Z4155,(R (R (R Z191 u66 66) u67 67) u76 76),(R (R (R Z191 u66 66) u67 67) u76 76)⟩,(R (R Z1234 u96 96) u120 120),(R (R Z2271 u76 76) u112 112),Z3703⟩,⟨Z530,(R (R Z1495 u95 95) u125 125),(R u59 Z2609 59),Z3897⟩,⟨Z782,Z1824,(R (R Z2959 u123 123) u125 125),Z3975⟩,⟨Z1023,Z2025,Z3467,(R Z4069 u96 96)⟩⟩,⟨⟨Z309,Z1288,Z2330,Z3762⟩,⟨Z626,Z1532,(R u124 Z2682 124),(R Z3918 u76 76)⟩,⟨(R (R (R Z826 u76 76) u96 96) u112 112),Z1877,(R u63 (R u59 Z3037 59) 63),(R Z4009 u120 120)⟩,⟨(R (R Z1072 u69 69) u81 81),Z2096,Z3536,Z4097⟩⟩,⟨⟨Z361,Z1341,(R (R Z2381 u112 112) u126 126),Z3809⟩,⟨(R u73 Z663 73),(R u34 Z1716 34),(R (R Z2750 u119 119) u125 125),(R Z3937 u76 76)⟩,⟨(R u82 Z914 82),(R u34 Z1922 34),(R (R Z3201 u61 61) u64 64),Z4031⟩,⟨(R u82 Z1114 82),(R u98 Z2148 98),Z3604,Z4118⟩⟩,⟨⟨(R u73 (R u65 Z446 65) 73),Z1399,(R (R Z2539 u81 81) u97 97),Z3852⟩,⟨Z735,Z1777,(R (R Z2880 u55 55) u64 64),Z3956⟩,⟨(R u18 Z972 18),(R (R Z1982 u47 47) u55 55),Z3395,(R Z4050 u96 96)⟩,⟨(R (R Z1180 u95 95) u119 119),Z2205,Z3644,(R Z4136 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4142,(R u1 Z11 1),(R u1 Z11 1)⟩,Z1190,(R (R Z2221 u111 111) u123 123),Z3663⟩,⟨(R u73 Z455 73),(R u124 Z1429 124),(R u34 (R u18 Z2561 18) 34),Z3866⟩,⟨Z761,(R (R Z1795 u67 67) u97 97),(R u59 Z2914 59),Z3963⟩,⟨(R u18 Z985 18),(R (R Z2008 u111 111) u119 119),Z3434,(R Z4056 u112 112)⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z4162 u120 120),(R u1 Z207 1),(R u1 Z207 1)⟩,(R Z1260 u9 9),(R (R Z2299 u47 47) u61 61),Z3726⟩,⟨(R u73 Z554 73),Z1501,Z2636,Z3904⟩,⟨Z787,(R u98 Z1836 98),Z2971,Z3981⟩,⟨Z1038,Z2044,Z3495,(R (R Z4075 u96 96) u120 120)⟩⟩,⟨⟨Z318,(R u18 Z1302 18),Z2339,Z3773⟩,⟨Z638,Z1623,Z2719,(R Z3924 u76 76)⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R Z1900 u69 69) u97 97),(R u124 Z3112 124),(R Z4019 u96 96)⟩,⟨(R u18 Z1083 18),(R u73 Z2109 73),Z3546,Z4106⟩⟩,⟨⟨Z400,(R u59 Z1357 59),(R (R Z2459 u47 47) u64 64),Z3826⟩,⟨Z707,(R u98 Z1736 98),Z2757,Z3944⟩,⟨Z935,(R u98 Z1942 98),Z3323,Z4038⟩,⟨Z1129,(R u98 Z2160 98),Z3617,(R Z4124 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R Z4146 u120 120),(R u1 Z100 1),(R u1 Z100 1)⟩,Z1200,Z2228,Z3680⟩,⟨Z512,(R (R Z1470 u31 31) u61 61),(R u98 (R u82 Z2587 82) 98),Z3875⟩,⟨(R (R Z775 u95 95) u111 111),(R u34 Z1802 34),(R u59 Z2926 59),Z3967⟩,⟨(R u82 Z999 82),Z2013,Z3451,Z4060⟩⟩,⟨⟨Z247,(R u73 Z1267 73),Z2311,Z3739⟩,⟨Z587,Z1507,(R (R Z2646 u119 119) u123 123),(R Z3909 u112 112)⟩,⟨Z792,Z1854,(R u124 Z2995 124),Z3989⟩,⟨Z1046,Z2064,Z3505,Z4081⟩⟩,⟨⟨Z336,(R u82 Z1316 82),Z2344,Z3794⟩,⟨Z648,(R (R Z1631 u31 31) u64 64),(R (R Z2726 u55 55) u61 61),(R Z3929 u76 76)⟩,⟨(R u18 Z891 18),Z1905,(R u128 (R u124 Z3116 124) 128),Z4024⟩,⟨(R u18 Z1094 18),(R u34 Z2126 34),Z3579,(R Z4110 u120 120)⟩⟩,⟨⟨Z404,Z1375,Z2499,Z3830⟩,⟨Z718,Z1746,Z2768,Z3949⟩,⟨Z952,(R u98 Z1949 98),Z3335,Z4042⟩,⟨(R (R Z1153 u31 31) u55 55),(R u59 Z2180 59),Z3632,Z4128⟩⟩⟩,⟨⟨⟨⟨Z113,(R Z4152 u126 126),Z113,Z113⟩,Z1214,(R Z2247 u60 60),Z3688⟩,⟨Z521,Z1481,(R u59 Z2602 59),Z3881⟩,⟨Z779,(R u34 Z1813 34),Z2947,(R Z3972 u112 112)⟩,⟨(R u82 Z1009 82),Z2019,Z3462,(R Z4065 u96 96)⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),Z1274,(R (R Z2326 u111 111) u125 125),Z3759⟩,⟨Z618,Z1515,Z2666,(R Z3914 u120 120)⟩,⟨Z796,Z1868,(R u63 (R u59 Z3031 59) 63),(R Z3999 u112 112)⟩,⟨Z1058,(R Z2088 u9 9),Z3521,Z4091⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),(R u82 Z1329 82),(R (R Z2376 u112 112) u126 126),Z3803⟩,⟨(R u73 Z656 73),(R u34 (R u1 Z1669 1) 34),(R (R Z2747 u119 119) u125 125),(R Z3934 u76 76)⟩,⟨(R u82 Z909 82),(R u34 Z1916 34),(R (R Z3198 u61 61) u64 64),Z4028⟩,⟨(R u82 Z1108 82),(R u34 Z2135 34),Z3595,(R Z4115 u112 112)⟩⟩,⟨⟨(R u73 (R u65 Z440 65) 73),(R (R Z1393 u95 95) u123 123),Z2525,Z3848⟩,⟨Z723,Z1764,(R (R Z2805 u120 120) u126 126),Z3953⟩,⟨(R (R Z967 u67 67) u81 81),Z1962,Z3343,(R Z4046 u120 120)⟩,⟨Z1167,(R Z2192 u47 47),Z3639,(R Z4133 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z195 1),(R Z4157 u126 126),(R u1 Z195 1),(R u1 Z195 1)⟩,Z1235,Z2276,Z3706⟩,⟨Z531,(R (R Z1496 u95 95) u125 125),(R u59 Z2614 59),Z3900⟩,⟨Z783,(R u98 Z1826 98),(R (R Z2960 u123 123) u125 125),Z3976⟩,⟨Z1025,Z2028,Z3488,(R (R Z4070 u96 96) u112 112)⟩⟩,⟨⟨Z310,(R u18 Z1290 18),Z2331,Z3763⟩,⟨Z628,Z1534,(R Z2696 u120 120),(R Z3919 u76 76)⟩,⟨(R (R (R Z828 u76 76) u96 96) u112 112),Z1880,(R (R u59 Z3042 59) u60 60),Z4011⟩,⟨(R (R Z1074 u69 69) u81 81),(R u73 Z2100 73),Z3538,(R Z4101 u126 126)⟩⟩,⟨⟨Z377,(R u59 Z1345 59),Z2446,Z3813⟩,⟨Z671,(R u34 Z1719 34),(R (R Z2752 u119 119) u125 125),(R (R Z3939 u76 76) u126 126)⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R u98 Z1932 98),Z3317,(R Z4033 u126 126)⟩,⟨(R u82 Z1115 82),(R u98 Z2151 98),Z3613,Z4119⟩⟩,⟨⟨(R u73 (R u65 Z447 65) 73),Z1400,Z2541,Z3854⟩,⟨(R (R Z747 u31 31) u47 47),Z1778,(R (R Z2881 u55 55) u64 64),(R Z3957 u120 120)⟩,⟨(R u18 Z974 18),(R (R Z1983 u47 47) u55 55),Z3399,Z4051⟩,⟨(R (R Z1181 u95 95) u119 119),Z2211,Z3647,(R (R Z4137 u112 112) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u9 9),Z4143,(R (R (R u1 Z18 1) u2 2) u9 9),(R (R (R u1 Z18 1) u2 2) u9 9)⟩,Z1191,(R (R Z2222 u111 111) u123 123),Z3665⟩,⟨Z475,Z1447,(R u98 (R u82 Z2577 82) 98),Z3868⟩,⟨(R Z772 u111 111),(R (R Z1796 u67 67) u97 97),(R u59 Z2915 59),Z3964⟩,⟨(R u18 Z986 18),(R (R Z2009 u111 111) u119 119),Z3439,Z4057⟩⟩,⟨⟨⟨(R u1 Z211 1),(R (R Z4164 u120 120) u126 126),(R u1 Z211 1),(R u1 Z211 1)⟩,Z1262,(R (R Z2300 u47 47) u61 61),Z3733⟩,⟨Z557,Z1502,(R (R Z2641 u119 119) u123 123),Z3906⟩,⟨Z789,(R u98 Z1839 98),Z2972,Z3983⟩,⟨Z1039,(R (R Z2058 u112 112) u120 120),Z3496,(R Z4076 u96 96)⟩⟩,⟨⟨Z320,(R u18 Z1303 18),Z2341,Z3774⟩,⟨(R Z643 u9 9),(R (R Z1628 u31 31) u64 64),(R (R Z2721 u55 55) u61 61),(R (R Z3925 u76 76) u96 96)⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R Z1901 u69 69) u97 97),(R u124 Z3113 124),Z4020⟩,⟨(R u18 Z1087 18),(R u34 Z2119 34),Z3553,Z4107⟩⟩,⟨⟨Z401,(R u59 Z1361 59),(R (R Z2460 u47 47) u64 64),Z3827⟩,⟨Z709,(R u98 Z1739 98),Z2761,Z3945⟩,⟨Z941,(R u98 Z1943 98),Z3325,Z4039⟩,⟨Z1132,Z2170,Z3618,Z4125⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4147,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1202,Z2230,Z3682⟩,⟨Z517,(R (R Z1471 u31 31) u61 61),Z2594,Z3877⟩,⟨(R (R Z776 u95 95) u111 111),(R u34 Z1803 34),(R u59 Z2927 59),Z3969⟩,⟨(R u82 Z1000 82),Z2014,Z3452,(R Z4061 u120 120)⟩⟩,⟨⟨(R Z272 u2 2),Z1268,(R (R Z2323 u111 111) u125 125),Z3741⟩,⟨Z588,Z1509,Z2647,Z3910⟩,⟨Z793,Z1855,(R Z3016 u126 126),Z3993⟩,⟨Z1048,Z2065,Z3506,Z4083⟩⟩,⟨⟨Z346,(R u82 Z1319 82),Z2345,Z3799⟩,⟨(R u73 Z650 73),(R u34 (R u1 Z1663 1) 34),Z2732,(R Z3930 u76 76)⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1906 34),(R u124 Z3117 124),(R Z4025 u112 112)⟩,⟨(R u18 Z1095 18),(R u34 Z2128 34),Z3589,Z4111⟩⟩,⟨⟨Z405,(R (R Z1389 u95 95) u123 123),Z2511,Z3831⟩,⟨Z719,Z1751,Z2776,Z3950⟩,⟨Z961,(R u98 Z1950 98),Z3337,Z4043⟩,⟨(R (R Z1154 u31 31) u55 55),(R u59 Z2184 59),Z3633,(R Z4129 u120 120)⟩⟩⟩,⟨⟨⟨⟨Z150,Z4153,Z150,Z150⟩,(R (R Z1232 u96 96) u120 120),(R u124 Z2252 124),Z3696⟩,⟨Z522,Z1490,(R u59 Z2603 59),(R Z3895 u76 76)⟩,⟨Z780,(R u34 Z1814 34),Z2948,Z3973⟩,⟨(R u82 Z1012 82),Z2020,Z3464,(R Z4067 u96 96)⟩⟩,⟨⟨Z300,(R u73 Z1277 73),(R (R Z2328 u111 111) u125 125),Z3760⟩,⟨Z621,Z1516,(R Z2671 u60 60),Z3915⟩,⟨Z797,Z1874,(R u63 (R u59 Z3035 59) 63),Z4005⟩,⟨Z1064,Z2091,Z3524,Z4093⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),(R u82 Z1331 82),(R (R Z2378 u112 112) u126 126),Z3806⟩,⟨(R u73 Z657 73),(R u34 Z1714 34),(R (R Z2748 u119 119) u125 125),(R Z3935 u76 76)⟩,⟨(R u82 Z910 82),(R u34 Z1917 34),(R (R Z3199 u61 61) u64 64),Z4029⟩,⟨(R u82 Z1109 82),(R u34 Z2137 34),Z3596,Z4116⟩⟩,⟨⟨(R u73 (R u65 Z441 65) 73),Z1394,(R (R Z2537 u81 81) u97 97),Z3849⟩,⟨Z724,Z1768,Z2875,Z3954⟩,⟨Z970,Z1971,Z3352,Z4047⟩,⟨(R (R Z1177 u95 95) u119 119),Z2198,Z3641,(R Z4134 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z201 1),(R Z4158 u120 120),(R u1 Z201 1),(R u1 Z201 1)⟩,Z1236,Z2285,Z3716⟩,⟨(R Z536 u9 9),(R (R Z1497 u95 95) u125 125),(R Z2617 u55 55),Z3901⟩,⟨Z784,(R u98 Z1827 98),(R (R Z2961 u123 123) u125 125),(R Z3977 u120 120)⟩,⟨Z1027,Z2031,Z3489,(R Z4072 u96 96)⟩⟩,⟨⟨Z314,(R u18 Z1293 18),Z2332,Z3764⟩,⟨Z632,(R (R Z1552 u96 96) u126 126),Z2700,(R Z3920 u76 76)⟩,⟨(R (R (R Z829 u76 76) u96 96) u112 112),Z1881,(R u128 (R u124 Z3108 124) 128),(R Z4015 u126 126)⟩,⟨Z1076,Z2102,Z3540,Z4103⟩⟩,⟨⟨Z378,(R u59 Z1350 59),Z2450,Z3816⟩,⟨Z681,(R u34 Z1720 34),Z2753,Z3940⟩,⟨Z917,(R u98 Z1936 98),Z3318,Z4034⟩,⟨(R u82 Z1120 82),(R u98 Z2154 98),Z3614,(R Z4120 u120 120)⟩⟩,⟨⟨(R u73 (R u65 Z449 65) 73),Z1406,(R u34 (R u18 Z2551 18) 34),Z3855⟩,⟨(R (R Z748 u31 31) u47 47),Z1780,(R (R Z2883 u55 55) u64 64),Z3958⟩,⟨(R u18 Z981 18),(R (R Z1984 u47 47) u55 55),Z3417,Z4053⟩,⟨Z1182,(R (R Z2217 u111 111) u123 123),Z3651,(R Z4138 u112 112)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
