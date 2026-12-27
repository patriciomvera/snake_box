import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1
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
private def s2573165 : Store4 := (node (node (node (node (node (node (lf 1161964990027153418) (lf 95667980976156) (lf 1161964990027153418) (lf 1161964990027153418)) (lf 15637749927) (lf 129207314784459) (lf 7584161873)) (node (node (lf 97316510998665) (lf 123157516910646) (lf 97316510998665) (lf 97316510998665)) (lf 62126769446953) (lf 132506252353681) (lf 1711436585662906428)) (node (node (lf 50031738724379) (lf 126458870415456) (lf 50031738724379) (lf 50031738724379)) (lf 101167352135830) (lf 1558296054712647706) (lf 3277107)) (node (lf 53330676293661) (lf 139101174472877) (lf 2007269) (lf 3309935))) (node (node (node (lf 11342651529) (lf 95668115193886) (lf 11342651529) (lf 11342651529)) (lf 128654538801323) (lf 14027432139) (lf 1666395641519816754)) (node (node (lf 3422773267) (lf 126456320278586) (lf 3422773267) (lf 3422773267)) (lf 132504104607889) (lf 6241820755) (lf 1135043461647171776)) (node (node (lf 51131384569877) (lf 16912449637) (lf 51131384569877) (lf 51131384569877)) (lf 66524816023577) (lf 68725718605853) (lf 3408193)) (node (lf 106113677893785) (lf 12953526449) (lf 66527500754985) (lf 3539321))) (node (node (node (lf 9887797121271134789642) (lf 12214255651) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 15906250925) (lf 114912858300615) (lf 68727597867093)) (node (node (lf 100615985504407) (lf 136352327729216) (lf 100615985504407) (lf 100615985504407)) (lf 133053122248883) (lf 14564352199) (lf 3178773)) (node (node (lf 8117414157133615939732) (lf 138555109113976) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 1414163272302936090) (lf 139103053652125) (lf 3277139)) (node (lf 10773348927599370633250) (lf 1876181) (lf 129758144512202) (lf 102264245534736))) (node (node (node (lf 11745239183) (lf 113261375242286) (lf 11745239183) (lf 11745239183)) (lf 97318524477583) (lf 53331750363153) (lf 1693419988130136120)) (node (node (lf 101715094446217) (lf 128656685744206) (lf 101715094446217) (lf 101715094446217)) (lf 16443187381) (lf 15101272277) (lf 3522847)) (node (lf 1318945) (lf 68723570860077) (lf 15101272225) (lf 3162467)) (node (lf 127005875314855) (lf 5973286921) (lf 9298240007367613317292) (lf 100065759117336)))) (node (node (node (node (lf 1630345) (lf 10469531676) (lf 1630345) (lf 1630345)) (lf 15637881001) (lf 128657491853515) (lf 16175177961)) (node (node (lf 114910844690577) (lf 128655075131446) (lf 114910844690577) (lf 114910844690577)) (lf 97318524526737) (lf 8855446076609772716176) (lf 16980484317)) (node (node (lf 50029859659787) (lf 136354475212896) (lf 50029859659787) (lf 50029859659787)) (lf 1515577) (lf 120410684874907) (lf 3408183)) (node (lf 53330676293649) (lf 9298023808194401697964) (lf 7047274535) (lf 3391859))) (node (node (node (lf 900812294652559497) (lf 10603749406) (lf 900812294652559497) (lf 900812294652559497)) (lf 3020251149) (lf 14832771277) (lf 134706483716275)) (node (node (lf 15944596496403) (lf 136351925076026) (lf 15944596496403) (lf 15944596496403)) (lf 1466419) (lf 7852499029) (lf 3285391)) (node (node (lf 121506840682651) (lf 133056342933606) (lf 121506840682651) (lf 121506840682651)) (lf 106115288719529) (lf 105180088500219139439820828) (lf 3522881)) (node (lf 106113677861009) (lf 581699) (lf 132506789404841) (lf 3391869))) (node (node (node (lf 94568470151309) (lf 14630469667) (lf 94568470151309) (lf 94568470151309)) (lf 8707709976289488486540) (lf 114363102478478) (lf 112434676557187076642734132)) (node (node (lf 12282175639) (lf 15033172035) (lf 12282175639) (lf 12282175639)) (lf 4094074931) (lf 14497235142) (lf 3424537)) (node (lf 1302559) (lf 103916399583387) (lf 9298154428528259072156) (lf 3391835)) (node (lf 1482925) (lf 13893181639) (lf 1941613) (lf 119856431841296))) (node (node (node (lf 113811198713999) (lf 15369355310) (lf 113811198713999) (lf 113811198713999)) (lf 96768768688270) (lf 114912858316945) (lf 16712114361)) (node (node (lf 119309428007049) (lf 138552290541646) (lf 119309428007049) (lf 119309428007049)) (lf 9002857885867424759956) (lf 16711950553) (lf 3260709)) (node (lf 53328528793629) (lf 68723839311901) (lf 106993846205060452603936802) (lf 3211625)) (node (lf 15503581351) (lf 15638012103) (lf 925743) (lf 113259898847256)))) (node (node (node (node (lf 1368215) (lf 10469810204) (lf 1368215) (lf 1368215)) (lf 90068884478223274941366282) (lf 6241755211) (lf 16175145169)) (node (node (lf 7674638256168252850316) (lf 138550679928886) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 132503030849705) (lf 12470404363979179180050) (lf 2072801)) (node (node (lf 120407194837147) (lf 15704342629) (lf 120407194837147) (lf 120407194837147)) (lf 35737953558553) (lf 120410617757850) (lf 3359035)) (node (lf 123705863954589) (lf 35738222010417) (lf 127558852821190) (lf 3309941))) (node (node (node (lf 2885804043) (lf 15369224222) (lf 2885804043) (lf 2885804043)) (lf 7315267629) (lf 14832738445) (lf 134156727894194)) (node (node (lf 117108525703317) (lf 119859653066816) (lf 117108525703317) (lf 117108525703317)) (lf 63225610002451) (lf 14832804051) (lf 3449251)) (node (node (lf 103914386186381) (lf 133056611369066) (lf 103914386186381) (lf 103914386186381)) (lf 106115288703129) (lf 139103053766869) (lf 3227973)) (node (lf 8265006124671624741008) (lf 630857) (lf 9150634525732254580904) (lf 3539325))) (node (node (node (lf 25840603766799) (lf 16107044899) (lf 25840603766799) (lf 25840603766799)) (lf 3288719399) (lf 53331750412365) (lf 139104664576181)) (node (node (lf 1499287) (lf 16241279043) (lf 1499287) (lf 1499287)) (lf 4094074901) (lf 14094483606) (lf 3391773)) (node (lf 1288047087694561294) (lf 103366643761306) (lf 1585320401323098192) (lf 3244381)) (node (lf 1368103) (lf 1695943) (lf 132507057873101) (lf 128652524994576))) (node (node (node (lf 113811198828687) (lf 133052584837166) (lf 113811198828687) (lf 113811198828687)) (lf 35737416622125) (lf 132506252353743) (lf 16711884985)) (node (node (lf 7969822186296669536392) (lf 126458467762266) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 1396146674501828646) (lf 16711884953) (lf 3309863)) (node (lf 35736342749201) (lf 106115557187741) (lf 133056612303075) (lf 3359083)) (node (lf 3825541159) (lf 14564270217) (lf 843855) (lf 126454038577176)))) (node (node (node (node (lf 22541666230281) (lf 131951865233436) (lf 22541666230281) (lf 22541666230281)) (lf 129205167038635) (lf 5436448781) (lf 1085497268139327664)) (node (node (lf 1812111379) (lf 119859250413626) (lf 1812111379) (lf 1812111379)) (lf 106114751766673) (lf 16309248211) (lf 2040001)) (node (node (lf 119857371906203) (lf 16241279077) (lf 119857371906203) (lf 119857371906203)) (lf 35737953542169) (lf 68725987057755) (lf 3522875)) (node (lf 106113677910161) (lf 1441187618644951072) (lf 127008761233574) (lf 3408249))) (node (node (node (lf 5033517067) (lf 133051511095326) (lf 5033517067) (lf 5033517067)) (lf 12684992683) (lf 5436465227) (lf 68727597867123)) (node (node (lf 17044108140563) (lf 126456722931776) (lf 17044108140563) (lf 17044108140563)) (lf 133602945179827) (lf 16443449557) (lf 3178765)) (node (node (lf 121506572181645) (lf 136355548954736) (lf 121506572181645) (lf 121506572181645)) (lf 9150449853405433594024) (lf 139103053766813) (lf 3162443)) (node (lf 417827) (lf 1745097) (lf 7315742763) (lf 86871082516496))) (node (node (node (lf 43432789794827) (lf 100067235512366) (lf 43432789794827) (lf 43432789794827)) (lf 3154436111) (lf 62127843434513) (lf 2039929)) (node (node (lf 84628054252200188107210760) (lf 123159127523406) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 12148170901) (lf 66526963769417) (lf 3408159)) (node (lf 87971601793174) (lf 35738222026797) (lf 12986944727638820388896) (lf 3440993)) (node (lf 100617059377319) (lf 5973352521) (lf 130307900154029) (lf 138548129792016))) (node (node (node (lf 44533509398541) (lf 105565330604086) (lf 44533509398541) (lf 44533509398541)) (lf 62125695688721) (lf 123709085556881) (lf 68727329235005)) (node (node (lf 17044376608787) (lf 136354072559706) (lf 17044376608787) (lf 17044376608787)) (lf 101717107957911) (lf 9150593986187708924056) (lf 3359023)) (node (lf 35736342732825) (lf 139100906021037) (lf 958565) (lf 3342701)) (node (lf 3825541129) (lf 58829979639883) (lf 1974385) (lf 136349643374616))))) (node (node (node (node (node (lf 1171593) (lf 100066027552796) (lf 1171593) (lf 1171593)) (lf 12416589993) (lf 129207314800843) (lf 7584161841)) (node (node (lf 114910844559501) (lf 12214640694) (lf 114910844559501) (lf 114910844559501)) (lf 62126769446929) (lf 8265082710607389065360) (lf 1711436585126035516)) (node (node (lf 32437673615379) (lf 128657893703776) (lf 32437673615379) (lf 32437673615379)) (lf 828762948696850582) (lf 1558296054712582170) (lf 3309875)) (node (lf 35736342700049) (lf 139101174472861) (lf 1892455) (lf 3342703))) (node (node (node (lf 13490135177) (lf 100066161770526) (lf 13490135177) (lf 13490135177)) (lf 128655344107691) (lf 14832738507) (lf 1666395641519685682)) (node (node (lf 5570256915) (lf 128655343566906) (lf 5570256915) (lf 5570256915)) (lf 8855301943827497320616) (lf 7852433491) (lf 3162371)) (node (node (lf 85837127663781805736280084) (lf 16913309820) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 106115288719541) (lf 68725987057749) (lf 3440961)) (node (lf 123705863938201) (lf 12953526433) (lf 108807456308923179341512744) (lf 3187075))) (node (node (node (lf 95118293082253) (lf 12482723875) (lf 95118293082253) (lf 95118293082253)) (lf 12684992653) (lf 114912858300559) (lf 68727597867061)) (node (node (lf 10671562903) (lf 138551351017536) (lf 10671562903) (lf 10671562903)) (lf 133053390684339) (lf 14564352151) (lf 3277077)) (node (lf 8117414157133615939724) (lf 1414162721943142426) (lf 9298167940976811344076) (lf 3293523)) (node (lf 1417385) (lf 125358554317000) (lf 129758144512170) (lf 105562780467216))) (node (node (node (lf 13892722831) (lf 119858445107246) (lf 13892722831) (lf 13892722831)) (lf 96218744414351) (lf 62128917192721) (lf 1693419987324829752)) (node (node (lf 119307280490633) (lf 131955220676686) (lf 119307280490633) (lf 119307280490633)) (lf 12685058197) (lf 16711885013) (lf 3178789)) (node (lf 18144022470681) (lf 68723570860061) (lf 15101206689) (lf 3309923)) (node (lf 15503532199) (lf 7047028745) (lf 925803) (lf 102264782405656)))) (node (node (node (node (lf 1237135) (lf 113260167282716) (lf 1237135) (lf 1237135)) (lf 15637749897) (lf 128657491869899) (lf 16175177937)) (node (node (lf 6493974569610265067656) (lf 131953610063926) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 132503030849709) (lf 1728595) (lf 1139544861982818492)) (node (node (lf 50031738740763) (lf 138553498501216) (lf 50031738740763) (lf 50031738740763)) (lf 35737953558581) (lf 120960977617098) (lf 3424567)) (node (lf 88521357631641) (lf 9298010295745849426076) (lf 6913024039) (lf 3424627))) (node (node (node (lf 1006739467) (lf 113260301500446) (lf 1006739467) (lf 1006739467)) (lf 7315234859) (lf 15906513101) (lf 134706483585203)) (node (node (lf 29139004497941) (lf 138550948364346) (lf 29139004497941) (lf 29139004497941)) (lf 63225610018867) (lf 6241820693) (lf 3293443)) (node (node (lf 86322065875085) (lf 136354877866086) (lf 86322065875085) (lf 86322065875085)) (lf 106115288719513) (lf 123709890978005) (lf 3547567)) (node (lf 123705863905425) (lf 614467) (lf 136904835915977) (lf 3416479))) (node (node (node (lf 112161729937549) (lf 15033172003) (lf 112161729937549) (lf 112161729937549)) (lf 1433647) (lf 114363102445710) (lf 136905641320661)) (node (node (lf 12282224791) (lf 15435874371) (lf 12282224791) (lf 12282224791)) (lf 7852171315) (lf 118761350283414) (lf 3490073)) (node (lf 17044242358287) (lf 102816351084699) (lf 1843297) (lf 3440987)) (node (lf 1876141) (lf 15503794375) (lf 68727060930667) (lf 123154966773776))) (node (node (node (lf 11745353871) (lf 126455514972206) (lf 11745353871) (lf 11745353871)) (lf 96768768655502) (lf 123709085573321) (lf 136905641238745)) (node (node (lf 6789122479188201341064) (lf 123159932829786) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1499191) (lf 15101272217) (lf 3309861)) (node (lf 18144022437905) (lf 95509714816837451367415836) (lf 133606435250403) (lf 3228009)) (node (lf 15503646887) (lf 14564335817) (lf 876647) (lf 119856968712216)))) (node (node (node (node (lf 1630359) (lf 15369207836) (lf 1630359) (lf 1630359)) (lf 90068884532266470469812234) (lf 7315497035) (lf 16175145137)) (node (node (lf 7674638256168252850312) (lf 105565599039546) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 106114751783057) (lf 14698586323) (lf 2072769)) (node (node (lf 120409073885339) (lf 15705350250) (lf 120409073885339) (lf 120409073885339)) (lf 66524816023607) (lf 1810525) (lf 3391803)) (node (lf 88521357598865) (lf 1441187618913452080) (lf 127558852821158) (lf 3342709))) (node (node (node (lf 5033287691) (lf 126454441230366) (lf 5033287691) (lf 5033287691)) (lf 4094009357) (lf 15906480269) (lf 134156727763122)) (node (node (lf 116560313385109) (lf 123158187999296) (lf 116560313385109) (lf 116560313385109)) (lf 92487031301390908245950482) (lf 16443416787) (lf 3514795)) (node (node (lf 121508719730843) (lf 136355146301546) (lf 121508719730843) (lf 121508719730843)) (lf 136901614280857) (lf 121510733455517) (lf 3260741)) (node (lf 8265006124671490523280) (lf 696397) (lf 9150666052578913616040) (lf 3383707))) (node (node (node (lf 43432789811215) (lf 16241279011) (lf 43432789811215) (lf 43432789811215)) (lf 3288719375) (lf 53331750412361) (lf 134706483601589)) (node (node (lf 1253401) (lf 16643981379) (lf 1253401) (lf 1253401)) (lf 7852236853) (lf 1777753) (lf 3490077)) (node (lf 88521357615255) (lf 102816283967642) (lf 1585320401323098144) (lf 3318163)) (node (lf 30239724216359) (lf 15503843527) (lf 132507057873069) (lf 131951059927056))) (node (node (node (lf 927837191354318991) (lf 136351119769646) (lf 927837191354318991) (lf 927837191354318991)) (lf 35737416622121) (lf 123709085573265) (lf 136904835801273)) (node (node (lf 7969822190145161576584) (lf 128657491050586) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 1396146674501828630) (lf 123709622493337) (lf 3244331)) (node (lf 53328528793617) (lf 103916399665309) (lf 827491) (lf 3178861)) (node (lf 3825606697) (lf 15638012041) (lf 843823) (lf 128653061865496)))) (node (node (node (node (lf 10268844169) (lf 133051376877596) (lf 10268844169) (lf 10268844169)) (lf 129205167055019) (lf 7315628109) (lf 1990771)) (node (node (lf 3422724115) (lf 123157785346106) (lf 3422724115) (lf 3422724115)) (lf 132503030833297) (lf 133055538430163) (lf 1974497)) (node (node (lf 119859250954395) (lf 16242221170) (lf 119859250954395) (lf 119859250954395)) (lf 66524816023605) (lf 53332555816989) (lf 3326269)) (node (lf 123705863954577) (lf 106115557105825) (lf 1908841) (lf 3424633))) (node (node (node (lf 15944059559947) (lf 136350046027806) (lf 15944059559947) (lf 15944059559947)) (lf 15906218155) (lf 5436465167) (lf 66528306159701)) (node (node (lf 30238650343447) (lf 128655746220096) (lf 30238650343447) (lf 30238650343447)) (lf 133603213615283) (lf 14564368533) (lf 3244303)) (node (node (lf 121508719730837) (lf 138554572243056) (lf 121508719730837) (lf 121508719730837)) (lf 1531963) (lf 123709890928797) (lf 3342667)) (node (lf 811043) (lf 1876169) (lf 13355929156955920744490) (lf 9663963152))) (node (node (node (lf 43433863667727) (lf 102266258800686) (lf 43433863667727) (lf 43433863667727)) (lf 11142049619144025096206) (lf 62128917192781) (lf 66528305946681)) (node (node (lf 84628054252200188107194376) (lf 13825253454) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 16443154611) (lf 53332287234073) (lf 3440927)) (node (lf 87971601793166) (lf 35738222026781) (lf 15101305049) (lf 3490145)) (node (lf 11745435815) (lf 7047094345) (lf 132507057627309) (lf 85772107743256))) (node (node (node (lf 82209907429036952849072140) (lf 12214362166) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 35737416605713) (lf 132505178579089) (lf 68726792364093)) (node (node (lf 17044376608779) (lf 138553095848026) (lf 17044376608779) (lf 17044376608779)) (lf 100617327796375) (lf 1794139) (lf 3522863)) (node (lf 53328528777241) (lf 139100906021021) (lf 1876195) (lf 3162479)) (node (lf 7046897705) (lf 99740291179273090748661770) (lf 7584194665) (lf 138548666662936))))) (node (node (node (node (node (lf 1237129) (lf 102265050841116) (lf 1237129) (lf 1237129)) (lf 11879653513) (lf 119860593524939) (lf 7583965233)) (node (node (lf 97317584773257) (lf 15369420854) (lf 97317584773257) (lf 97317584773257)) (lf 91882494582086001678942224) (lf 8855446076609906966672) (lf 16980549869)) (node (node (lf 50029859659795) (lf 131956428636256) (lf 50029859659795) (lf 50029859659795)) (lf 101167352037526) (lf 1558295504352788506) (lf 3326259)) (node (lf 53328528744465) (lf 139100905906333) (lf 7047274595) (lf 3482023))) (node (node (node (lf 92919001391241) (lf 102265185058846) (lf 92919001391241) (lf 92919001391241)) (lf 3288703019) (lf 15906480331) (lf 1666395090623021106)) (node (node (lf 5570453523) (lf 131953878499386) (lf 5570453523) (lf 5570453523)) (lf 8855234388183685070992) (lf 6241853525) (lf 3187075)) (node (node (lf 85837127663781805736280076) (lf 128658296356966) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 101717107974297) (lf 68725987057741) (lf 3473729)) (node (lf 106113677893777) (lf 12953460897) (lf 136905372803303) (lf 3219847))) (node (node (node (lf 112710479126669) (lf 12885426211) (lf 112710479126669) (lf 112710479126669)) (lf 15906349229) (lf 113813078204559) (lf 112434528969722038816768052)) (node (node (lf 12282175639) (lf 13825065027) (lf 12282175639) (lf 12282175639)) (lf 1482805) (lf 14564253847) (lf 3326229)) (node (lf 8117414155484147122316) (lf 103916399648939) (lf 9298167940976811344028) (lf 3342675)) (node (lf 1482921) (lf 13893181639) (lf 129758144315562) (lf 9664225296))) (node (node (node (lf 96217938927759) (lf 123156980039726) (lf 96217938927759) (lf 96217938927759)) (lf 792729753094504590) (lf 123709085573325) (lf 13872496542763149099064)) (node (node (lf 119309428007061) (lf 133054732320846) (lf 119309428007061) (lf 119309428007061)) (lf 16443220149) (lf 14564368537) (lf 3195173)) (node (lf 18144022470673) (lf 68723839311925) (lf 1013430876934635680) (lf 3342691)) (node (lf 12282355879) (lf 14027399367) (lf 925799) (lf 105563317338136)))) (node (node (node (node (lf 1368207) (lf 119857237147676) (lf 1368207) (lf 1368207)) (lf 8560118009301034123400) (lf 1679437) (lf 16175177905)) (node (node (lf 7674566190327676371080) (lf 133053121708086) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 106114751783081) (lf 63228026200147) (lf 2072825)) (node (node (lf 85232590957988797898440714) (lf 15435874405) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 66524279136309) (lf 120960977617050) (lf 3506487)) (node (lf 88521357631633) (lf 9298023808193998979228) (lf 128108608643239) (lf 3506547))) (node (node (node (lf 2885787659) (lf 119857371365406) (lf 2885787659) (lf 2885787659)) (lf 4094042157) (lf 14027432077) (lf 133605898215603)) (node (node (lf 10182981059645553156114) (lf 12885450816) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 63225878454323) (lf 7852433429) (lf 3326211)) (node (node (lf 103914386186389) (lf 138553901154406) (lf 103914386186389) (lf 103914386186389)) (lf 136902151184567) (lf 123709890977997) (lf 3178821)) (node (lf 7084274890716363292816) (lf 680003) (lf 136904835915945) (lf 3441021))) (node (node (node (lf 1171471) (lf 15435874339) (lf 1171471) (lf 1171471)) (lf 3288719403) (lf 113813011087502) (lf 136905641320629)) (node (node (lf 1302679) (lf 15704342595) (lf 1302679) (lf 1302679)) (lf 4094107701) (lf 14497235094) (lf 3522841)) (node (lf 1288047087694594070) (lf 103366643826858) (lf 53332555800657) (lf 3490139)) (node (lf 1876149) (lf 1646791) (lf 110016382146554406048989228) (lf 9664503824))) (node (node (node (lf 13892837519) (lf 128654538260526) (lf 13892837519) (lf 13892837519)) (lf 96218677297294) (lf 132505178595529) (lf 16712016089)) (node (node (lf 7969714099905612644488) (lf 14630559834) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 31339772796951) (lf 16711885001) (lf 3326245)) (node (lf 35736342749209) (lf 106115557187765) (lf 128658297356515) (lf 3309929)) (node (lf 1384489) (lf 15638077641) (lf 876623) (lf 123155503644696)))) (node (node (node (node (lf 1630375) (lf 126454307012636) (lf 1630375) (lf 1630375)) (lf 102816082665643) (lf 6241787981) (lf 132506789224625)) (node (node (lf 7674638256168252833928) (lf 12482797626) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 132504104607919) (lf 16309199059) (lf 2040049)) (node (node (lf 120409073901723) (lf 16107044965) (lf 120409073901723) (lf 120409073901723)) (lf 66524279136297) (lf 53332555817045) (lf 3440955)) (node (lf 106113677910169) (lf 1441187618913452064) (lf 1044962122311188646) (lf 3252619))) (node (node (node (lf 2885902347) (lf 128653464518686) (lf 2885902347) (lf 2885902347)) (lf 7315365933) (lf 8707854109071898132620) (lf 133605831098546)) (node (node (lf 116560313417877) (lf 12885729344) (lf 116560313417877) (lf 116560313417877)) (lf 92487031319405306755432466) (lf 14295916693) (lf 3547567)) (node (node (lf 121508719763613) (lf 138554169589866) (lf 121508719763613) (lf 121508719763613)) (lf 106115288604825) (lf 139103053766861) (lf 3293509)) (node (lf 319523) (lf 11953940565911115726914) (lf 1925227) (lf 83572547584016))) (node (node (node (lf 43433863553039) (lf 16643981347) (lf 43433863553039) (lf 43433863553039)) (lf 3154468903) (lf 62128917192783) (lf 9150688575524852891828)) (node (node (lf 48932092846103) (lf 16912449603) (lf 48932092846103) (lf 48932092846103)) (lf 12416622771) (lf 66526963769429) (lf 3522845)) (node (lf 88521357615247) (lf 1548349) (lf 1585320401323032608) (lf 3375457)) (node (lf 56628540153895) (lf 1892551) (lf 139104127639757) (lf 133050571571216))) (node (node (node (lf 1187857) (lf 138550143057966) (lf 1187857) (lf 1187857)) (lf 35737416622097) (lf 132505178595473) (lf 2072701)) (node (node (lf 7969822190145161560200) (lf 131956025983066) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 1396146674501730326) (lf 136903762026649) (lf 3309867)) (node (lf 53330676293663) (lf 139100906021045) (lf 860261) (lf 3244397)) (node (lf 3288670217) (lf 8560262142083443769480) (lf 647215) (lf 131951596797976)))) (node (node (node (node (lf 11342585993) (lf 136349911810076) (lf 11342585993) (lf 11342585993)) (lf 102266259734699) (lf 6241755149) (lf 64329148424243)) (node (node (lf 1812127763) (lf 12483076154) (lf 1812127763) (lf 1812127763)) (lf 106114751733905) (lf 1744981) (lf 1974465)) (node (node (lf 119859250970779) (lf 16643981413) (lf 119859250970779) (lf 119859250970779)) (lf 35737953443865) (lf 68725718605909) (lf 3350935)) (node (lf 123708011454623) (lf 12953559217) (lf 66528037642343) (lf 3449251))) (node (node (node (lf 24740957921293) (lf 138549069316126) (lf 24740957921293) (lf 24740957921293)) (lf 12685025453) (lf 5302214671) (lf 66528306159669)) (node (node (lf 30238650327059) (lf 131954281152576) (lf 30238650327059) (lf 30238650327059)) (lf 133603213631667) (lf 16443482325) (lf 3457297)) (node (node (lf 6936696433977169445004) (lf 136355683172466) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 1414163272303001642) (lf 123709890863261) (lf 3539279)) (node (lf 368681) (lf 1745101) (lf 130307900334283) (lf 95667175669776))) (node (node (node (lf 9961593105863934074890) (lf 105564793733166) (lf 9961593105863934074890) (lf 9961593105863934074890)) (lf 97318524510375) (lf 53331750395921) (lf 1693419988130267224)) (node (node (lf 101715094462613) (lf 15369617486) (lf 101715094462613) (lf 101715094462613)) (lf 12685090997) (lf 66526963769369) (lf 3473695)) (node (lf 87971601760398) (lf 68723839311931) (lf 15101305041) (lf 3514795)) (node (lf 127005338443943) (lf 5436416009) (lf 9298240007368016167116) (lf 86871619387416))) (node (node (node (lf 82209907429036952849072136) (lf 113261912113206) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 62126769446957) (lf 123709085524113) (lf 1711436585663037532)) (node (node (lf 32437673631771) (lf 15033213024) (lf 32437673631771) (lf 32437673631771)) (lf 828762948696850582) (lf 1558296054712647754) (lf 3211569)) (node (lf 35736342732817) (lf 106115557138589) (lf 1908965) (lf 3244399)) (node (lf 11879653543) (lf 120410416455883) (lf 7584194641) (lf 86871887822876))))) (node (node (node (node (node (lf 1368201) (lf 105563585773596) (lf 1368201) (lf 1368201)) (lf 15637815465) (lf 128656686547147) (lf 62129722499121)) (node (node (lf 114910844559497) (lf 126456051843126) (lf 114910844559497) (lf 114910844559497)) (lf 106114751783085) (lf 8855446076609906933904) (lf 16980549821)) (node (node (lf 32437673615371) (lf 133055940280416) (lf 32437673615371) (lf 32437673615371)) (lf 100617260679318) (lf 121510733439131) (lf 3359031)) (node (lf 53330676293657) (lf 7084401006900703232156) (lf 57731273482279) (lf 3359091))) (node (node (node (lf 110511187435657) (lf 105563719991326) (lf 110511187435657) (lf 110511187435657)) (lf 4094009387) (lf 13758980237) (lf 134706483716307)) (node (node (lf 1220629) (lf 133053390143546) (lf 1220629) (lf 1220629)) (lf 8855301943827363070096) (lf 7852466261) (lf 3227907)) (node (node (lf 103914654638235) (lf 131956831289446) (lf 103914654638235) (lf 103914654638235)) (lf 136901614297269) (lf 68725987057693) (lf 3506497)) (node (lf 123705863938193) (lf 869298094524989600) (lf 132506789404873) (lf 3375485))) (node (node (node (lf 112711552966797) (lf 13825064995) (lf 112711552966797) (lf 112711552966797)) (lf 15906218125) (lf 114363102478534) (lf 112434676543674628493180980)) (node (node (lf 1253527) (lf 14630469699) (lf 1253527) (lf 1253527)) (lf 3825639475) (lf 14161600663) (lf 3375385)) (node (lf 8117414157133615890572) (lf 103916399648923) (lf 9298167940976811278492) (lf 3359067)) (node (lf 1876137) (lf 127007486189767) (lf 129207784521898) (lf 113259361976336))) (node (node (node (lf 113810124972175) (lf 11677769774) (lf 113810124972175) (lf 113810124972175)) (lf 96768768688294) (lf 132505178595533) (lf 16712114393)) (node (node (lf 119307817394313) (lf 136353267253326) (lf 119307817394313) (lf 119307817394313)) (lf 16443154581) (lf 15101272265) (lf 3227941)) (node (lf 35736342749213) (lf 68723839311917) (lf 1859683) (lf 3178857)) (node (lf 127005875364007) (lf 14564270279) (lf 925775) (lf 10201096216)))) (node (node (node (node (lf 1630351) (lf 123155772080156) (lf 1630351) (lf 1630351)) (lf 1400875) (lf 5436448843) (lf 132507057660081)) (node (node (lf 7674638247921714299016) (lf 136351656640566) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 97318524493969) (lf 63228026183699) (lf 2072817)) (node (node (lf 102815008792731) (lf 15436914790) (lf 102815008792731) (lf 102815008792731)) (lf 35737953558569) (lf 120960977551514) (lf 3522871)) (node (lf 106113677910173) (lf 1581121) (lf 127008828350631) (lf 3539315))) (node (node (node (lf 1812062219) (lf 123155906297886) (lf 1812062219) (lf 1812062219)) (lf 3288702989) (lf 15906611405) (lf 134156727894226)) (node (node (lf 99516339658901) (lf 113262583201856) (lf 99516339658901) (lf 99516339658901)) (lf 63225878470707) (lf 14564368595) (lf 3350935)) (node (node (lf 121506572230805) (lf 131957099724906) (lf 121506572230805) (lf 121506572230805)) (lf 101717107875993) (lf 123709890977949) (lf 3195205)) (node (lf 8265006124671624773776) (lf 811075) (lf 9150666052579048063176) (lf 3506557))) (node (node (node (lf 17043571204107) (lf 15704342563) (lf 17043571204107) (lf 17043571204107)) (lf 26941189316623) (lf 1712209) (lf 139104664576213)) (node (node (lf 12282224791) (lf 16107044931) (lf 12282224791) (lf 12282224791)) (lf 7852204085) (lf 14497136790) (lf 3244315)) (node (lf 1288047087694594062) (lf 103366643826842) (lf 53332287299617) (lf 3539291)) (node (lf 125356406571176) (lf 15503843527) (lf 139104396091627) (lf 126453501706256))) (node (node (node (lf 13892968591) (lf 131953073193006) (lf 13892968591) (lf 13892968591)) (lf 1450033) (lf 114912858284177) (lf 16712016057)) (node (node (lf 7969822190145161576596) (lf 15369715802) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 30239992635415) (lf 14564270233) (lf 3162407)) (node (lf 53328528793625) (lf 106115557187757) (lf 133056343867619) (lf 3342697)) (node (lf 3288670247) (lf 15638143177) (lf 876591) (lf 15369175064)))) (node (node (node (node (lf 891803995751956616) (lf 128653330300956) (lf 891803995751956616) (lf 891803995751956616)) (lf 129204361732267) (lf 7315529805) (lf 16174948529)) (node (node (lf 1543675923) (lf 113262180548666) (lf 1543675923) (lf 1543675923)) (lf 132503030849681) (lf 133605361361107) (lf 2040033)) (node (node (lf 102265185861787) (lf 16108003440) (lf 102265185861787) (lf 102265185861787)) (lf 66524279136281) (lf 53332555817037) (lf 3506491)) (node (lf 123705863954585) (lf 1441187618913386528) (lf 127558852591782) (lf 3375481))) (node (node (node (lf 5033385995) (lf 131951999451166) (lf 5033385995) (lf 5033385995)) (lf 11879686315) (lf 1695823) (lf 2007157)) (node (node (lf 1237015) (lf 15369502784) (lf 1237015) (lf 1237015)) (lf 102816619602099) (lf 14832836821) (lf 3383707)) (node (node (lf 103914386137229) (lf 133057014022256) (lf 103914386137229) (lf 103914386137229)) (lf 136902151184537) (lf 121510733389981) (lf 3342661)) (node (lf 352291) (lf 1679561) (lf 7315742795) (lf 85771570872336))) (node (node (node (lf 25840603750411) (lf 16912449571) (lf 25840603750411) (lf 25840603750411)) (lf 3154468879) (lf 53331750412305) (lf 9298276040562678857908)) (node (node (lf 84628054252200188107210772) (lf 119860592590926) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 12685058227) (lf 66526426865689) (lf 3359007)) (node (lf 720663361889681550) (lf 35738222026805) (lf 1585320401054597152) (lf 3408225)) (node (lf 10847144907794660253730) (lf 1646665) (lf 139104127639725) (lf 136349106503696))) (node (node (node (lf 44533509398543) (lf 102266795671606) (lf 44533509398543) (lf 44533509398543)) (lf 62126769446959) (lf 132506252353741) (lf 68727329366109)) (node (node (lf 1269787) (lf 133055537627226) (lf 1269787) (lf 1269787)) (lf 1396146124410372118) (lf 123709622395033) (lf 3326251)) (node (lf 18143888220177) (lf 103916399599773) (lf 893029) (lf 3309933)) (node (lf 7046832169) (lf 1663051) (lf 13503521123394619293742) (lf 133051108442136)))) (node (node (node (node (lf 13490069641) (lf 138548935098396) (lf 13490069641) (lf 13490069641)) (lf 1053944579064430763) (lf 7315496973) (lf 1666395641519816786)) (node (node (lf 3422740499) (lf 15369453626) (lf 3422740499) (lf 3422740499)) (lf 132503030800529) (lf 5973385299) (lf 1843393)) (node (node (lf 1286173) (lf 16644874360) (lf 1286173) (lf 1286173)) (lf 66524816023593) (lf 68725718605901) (lf 3375425)) (node (lf 88521223381137) (lf 106115288670369) (lf 66527500755017) (lf 3506553))) (node (node (node (lf 42333143965709) (lf 11677319203) (lf 42333143965709) (lf 42333143965709)) (lf 11879686285) (lf 12322785372643846045710) (lf 68727329415221)) (node (node (lf 10671562903) (lf 133053792796736) (lf 10671562903) (lf 10671562903)) (lf 102266796671155) (lf 14832803989) (lf 3522833)) (node (node (lf 8117288054694580748428) (lf 138554706460786) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 1414163272303001626) (lf 139103053717661) (lf 3162451)) (node (lf 434217) (lf 1876173) (lf 129207851638955) (lf 100065222246416))) (node (node (node (lf 10671497359) (lf 11677491246) (lf 10671497359) (lf 10671497359)) (lf 97318524510351) (lf 62128917192777) (lf 1693419988130267192)) (node (node (lf 119309428007063) (lf 126457662455886) (lf 119309428007063) (lf 119309428007063)) (lf 12416622741) (lf 66526426767385) (lf 3490079)) (node (lf 87421510402190) (lf 68723570860085) (lf 15101272273) (lf 3539297)) (node (lf 12282306727) (lf 7047159881) (lf 9298240007368016167084) (lf 95667712540696))) (node (node (node (lf 97316511015049) (lf 119858981978166) (lf 97316511015049) (lf 97316511015049)) (lf 35737416572945) (lf 132505178546321) (lf 1711436585663037500)) (node (node (lf 50029859676187) (lf 15369764960) (lf 50029859676187) (lf 50029859676187)) (lf 101167352135846) (lf 12765561280206010400794) (lf 3162419)) (node (lf 53328528777233) (lf 106115557073053) (lf 1941733) (lf 3285391)) (node (lf 12416524455) (lf 129206509478091) (lf 7584194609) (lf 10469269532))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21724a1c4990991 0x1f0a4a2c2790506 0x25164a287bd04ee 0x251e2f285e711bd) (w 0x17a443580690f9d 0xfac1e149498bca 0x113422583ff1297 0x11341f28448929b)) (q (w 0x254606384ce929f 0x254e1ff83c3078a 0x255649385e910d5 0x25542f285f310dd) (w 0x255e3d986d692ab 0x256e0a689598e3e 0x2576480859d1211 0x1c7a4afc4dd0fe1))) (q (q (w 0x25641cb49618f66 0x241426e87f492c7 0x42c0a649659272 0x20ec454817512cf) (w 0x1a3c4aa496991f2 0x25b6234844892d7 0x1ad4394496f80d2 0x24024b8c3990e53)) (q (w 0x1c9a4afc92b12be 0x25ce36f83990d66 0xd3a4bac5e512bd 0x1b5c0a6896901ee) (w 0xa0c1cc871f0d6e 0x1fe43eb81750622 0x1e6a4bbc88f1076 0x25ee39189798f3a)))) (q (q (q (w 0x2594008859912e9 0x133c31385c112a6 0x160426983d10992 0x1a14348868f0d1a) (w 0xa0c1cc49758c9e 0x20bc237816d0f96 0x25f600580cd0896 0xf0a4bfc10b1135)) (q (w 0x13e24bec3ff12fa 0x189c264898187d6 0x1a4434685c1088e 0x16424c1c64f0d0a) (w 0x166c4ae89858ad6 0x1a3c34889050d1a 0x261e00584ce92bb 0xfb41f789898896))) (q (q (w 0x26362f289009317 0x1a4434789050b22 0x193c1ff83c31316 0x13424c7c9830b02) (w 0x1c8c4c7862712fa 0x260c332879b0d62 0x18dc2c087ed0642 0x1a3c48289750c9e)) (q (w 0x257434686911212 0x25f606384d092bb 0x254c4c7c4ef0785 0x25f431385c107fe) (w 0x254e32786850b02 0x255237cc7b30df1 0x16044a6897d80de 0x1e6c3ce87589323))))) (q (q (q (q (w 0x19844cac5571327 0x20dc1898175132f 0x155a4ccc9391116 0x1794419499b82ea) (w 0x267e3ac899b133b 0x1f742ce83210cc9 0x167432e46659066 0x23c408588a09343)) (q (w 0x3dc1a789a11347 0x1d5435b86d7029a 0x1e6c33281751336 0x26644bb899f0d62) (w 0x3341fa844f08de 0x133c05b800501a2 0x1a3431b862b1322 0x25744ba86870d1e))) (q (q (w 0xf0c4c585910806 0x260c2c0864f07fe 0x2c4a6466592a6 0x199436bc4c909a2) (w 0x1d52332c64f0b02 0x266c0a8894d92ae 0x25762f2883692a7 0x1b5a4bac7b30f2d)) (q (w 0x193c2c086650c4e 0x267c4bc89a08ccb 0x1c463d987108daf 0x118c3e749778eaa) (w 0x118c3dc4983924e 0x1d4c3754991906e 0x26661da81c10e6a 0x267e330897b0731)))) (q (q (q (w 0x19924c6c98d1209 0x25d4383466587a2 0x2686201850a92eb 0xfb44d2c2010b65) (w 0xf3c2cc8591088e 0x24924d3c68f0d1a 0x16044d389a98bca 0x269e3478665125e)) (q (w 0x252a4d5c4990a15 0x26be22589ad8842 0x26c626484d10016 0x16044d883cf1351) (w 0x1994347892f0c9e 0x1b5c49249a9934e 0x1f442cc84d308c6 0x18c036800d099e))) (q (q (w 0x1024210844b0016 0x269c4d4849907a2 0x24cc347892f0c6e 0x199434889030d1a) (w 0x20d40c489528daf 0x13e423480c30fa2 0x13422783eb0786 0x2dc4d8844d088e)) (q (w 0xf3c26484d109a6 0x240c36b856d0c4e 0x1a4434685810cca 0x11bc1e146658c9e) (w 0x1ad437046d788d2 0x254e085814f0dc3 0x9b24d3c20f0b85 0xaf41a649a98436)))))) (q (q (q (q (q (w 0x26ce13b83989363 0x20924dac35b1031 0xc024dbc8210436 0x6142ab49b9816e) (w 0x179445c49bb88c6 0xf144c58591137b 0x16042e083ff0786 0x1a3c45e864f0d0a)) (q (w 0x1a1634986651176 0x22f4342856b1379 0x1a4c34786651176 0x178c2f589268ccb) (w 0x262e085814e8d0b 0x26bc22649bf82ea 0x5d40b887ca935f 0x270e0f485969383))) (q (q (w 0x5724e2c4730895 0x1e8c37f49c78336 0x70415986e30dff 0x272e067815e9393) (w 0x18ba4e6c31305e1 0x273e24a84cd0972 0x195a4e8c35d0725 0xfac26742e185c2)) (q (w 0x119c1e149d387ca 0x5bc05d815093ab 0x276616a82be93af 0xcf44edc7110e3d) (w 0x27760ba835d072a 0x5721d1c3a302b9 0x100c40b49df833a 0x1cc24f0c80d1016)))) (q (q (q (w 0x14a41da87510f2a 0x27960f3859293c7 0x279e1cb895902a1 0x27a63d487ab0ead) (w 0x5724f5c0c302b1 0x1c40ad49ed8186 0x2164038887c93df 0x27ce35b87a693e3)) (q (w 0x1c9c4fac75d0eb5 0x1c2a4fcc55513ef 0x27ee17a870b8d62 0x1c824fec94d0aa9) (w 0xe5c4ffc7a90f56 0x280e3d987469403 0x1acc38b4a058eaa 0x1c4e3d58712940f))) (q (q (w 0x281c3a64a098db2 0x282e0c589ea940f 0xe5a506ca030f4d 0xf3c2234a0f93f2) (w 0x14d41fe850e9423 0x263e272898e9427 0x21924f5c19513d5 0xf0a50ac8d900e2)) (q (w 0x22dc4578a1788ca 0x1c1e3d987069433 0x198250dc97505e9 0x1c1c38f4a1d92f6) (w 0xcfa510c2f5143f 0x1acc3864a238552 0x1b6a512c6df05ea 0x1ad437d4a278e16))))) (q (q (q (q (w 0x28a60f383068df7 0x1ea229ac5350785 0x1acc36f47a98f56 0x22cc18989088d67) (w 0x1c40af46df9102 0x28b603882689457 0x1ba415a86a90e01 0x1c0639683b48d53)) (q (w 0x20aa517c923039d 0x168a518c8370bce 0x22ba519c5e90be6 0x28de45e8a358bce) (w 0x1abe0e086af0dd9 0x15ec376c5810c61 0x28ee4fb83969473 0x1c2251ec21b0b89))) (q (q (w 0x15ac2e14a3f8e26 0x290e3d587489483 0x112a522c56b0c69 0x16a42cb4a47879e) (w 0x4ec05a4a4983ba 0x20d209dc2e3097e 0x165a525c8370bc6 0x79c1364a4d83ce)) (q (w 0x20cc2f8882a949f 0x20ac2f6883494a3 0xd741ad881e94a7 0x206c1ad88a694ab) (w 0x20041b4887494af 0x296e2fa88ae94b3 0x25cc0a84a5d90ba 0x298629b813e94bf)))) (q (q (q (w 0x298e2bd85810c5d 0x176e23385db0c31 0x29962f585e5125d 0x11341f584210911) (w 0x17bc4374a678896 0x178c4364a69925e 0x240a534ca690bd2 0x14844754a6b8bde)) (q (w 0x1782536c80f1216 0x1222537c57f0856 0x1dc2538c3b9077a 0x9d41cc47718f66) (w 0x1e2e3ce878a94e7 0x1ecc3c34a758e2a 0x112a53bc71f0f67 0x72419c4a7987a2))) (q (q (w 0xf4400b4a7b8386 0x29fe4ff839494fb 0x1c22540c4930785 0x1e1a541c7890f56) (w 0x264c2ac478793e6 0x2a1610483f493e7 0x1e6c34086b10f59 0x1e6e227844a8d63)) (q (w 0x2a1e16a82dd069d 0xcfa544c7a90f31 0x1a8a545c39513b6 0x43718a8d8f46) (w 0x18ec3304a8f8382 0x2a4626e86608c77 0x1e22549c6391075 0xc4c45d47898f56))))))) (q (q (q (q (q (q (w 0x2a4c41e4a959266 0x1a9435180009527 0x1a96009844a8d47 0x198a54bc6390c45) (w 0x88a54cc2f512ea 0xc4c3fc4223846e 0x276c1a04a9b8622 0x217254fc395153b)) (q (w 0x872550c8590626 0xf0a551c11300de 0x1ad438c4aa588da 0x1c6618b8a908d6b) (w 0x57a4f9c4dd13e6 0x15ec2b74a91816e 0x2a9e38887a68adf 0x1132554c06d02b9))) (q (q (w 0xc4c1cc4aab8806 0x2abe4c98662955b 0x9b2558c5cf0b85 0x9a2559c1d1041e) (w 0x81453e4ab58436 0xc4c4134ab783fa 0x2aee15786249573 0x142c298c5310a69)) (q (w 0x8e411e82688a6b 0x2afe0fe8268957b 0x112a560c2af067d 0x1e8c39f4ac388da) (w 0x1ce63d187388e7f 0x198a562c63911d1 0x9d43e94ac78b36 0x92c13b8ac990de)))) (q (q (q (w 0x2b264a28ac89597 0x2302566c2a90601 0x13841e14acf862e 0x2b4626884cd078a) (w 0x139c569c3c5099d 0x2b5e006844a95ab 0x113256cc4990a21 0x11ac50c4adb879e)) (q (w 0x14b41e14a19915e 0x2b7e296850a95bb 0x197a570c363100d 0x542684a1b9436) (w 0x12dc1e14ae38022 0x2b9e038844895cb 0x1332574c3c5088d 0x108c2864aeb87ce))) (q (q (w 0x2bbe0e482a695db 0xf0a578c4e1099d 0x1342579c4e109ce 0x12c41e14af587a2) (w 0x2b762958adc95ef 0x1132235c46b142d 0x1e9c3414a1780e2 0x2a3439646b78d6e)) (q (w 0xc1a396c3b50002 0xaf41a94a8d857a 0x216418887de95f3 0x15b62bd856c95f7) (w 0x151a51dca3b0aa5 0x155a2a2c545077a 0x1264266454788c6 0x2bfe4c7895095fb))))) (q (q (q (q (w 0x111a580c4bd0c5d 0x2bac2684b038806 0x1aa635481c095d7 0x2c160a6894d0aa5) (w 0x18d2576caed0a21 0x163c2b74b07857a 0x2c2e3d586d89613 0x5c419f8a09029d)) (q (w 0x13a42664b0d86ba 0xbcc5138150961f 0x2c4e1b483949623 0x18ae16d862b0ca9) (w 0xd3a50eca1d0729 0x1adc3a34b15822a 0x18dc32e46b789fa 0x2c5e2c8862f0b36))) (q (q (w 0x1a3443c835d1121 0x2c2c3a44b198d32 0x42c28189670e93 0x13dc27983c29617) (w 0x13de4a6855689e7 0x14c22b8b1b829e 0x2c7e07e814c963b 0x167426e89950cc5)) (q (w 0xf0c24984048b3b 0x25400180909643 0x2c961e784d09647 0x9b2593c5190a05) (w 0x28142a94abf957e 0x1d743c64b298a02 0x1cea595c74d0c3e 0x41fd86ad0e3a)))) (q (q (q (w 0x2cbe15e885a965b 0x572598c5d50b81 0x2cd60338b338326 0x56a59bc2bd0c61) (w 0x12644314b398222 0x73c2e985b29677 0xd4259ec6530c96 0x13dc0a64b3f86aa)) (q (w 0x2d062d4859289ef 0x114c2ab4b4383c2 0x2d1e0b787de968b 0x20025a4c7570aa5) (w 0x146c43a8b4b86f6 0xcbc1824b4d8a32 0x1cdc1da4b4f83be 0x2d4607787de8e6f))) (q (q (w 0x2d025a9c01b01d5 0x78e0e785e103c6 0x2d062c880150b25 0x193c0f181c3167a) (w 0xef42b5862f0ca6 0x2cf634d895483c7 0x1a0a5aac0c90fbd 0x182c4aa4b5793fe)) (q (w 0x2d6e2f8886a96b3 0x21825aec16102b1 0x1e9c33e4b5f96b6 0x1d7c3948b1296c3) (w 0x1c3e395870e96c7 0x2d9626480130999 0x2d9e224800f088d 0xf445b4c00b0899)))))) (q (q (q (q (q (w 0x17c44308b6b95ea 0x12e45b24b6d90d6 0x16f45b8c62f16df 0xd8c19f4b6d96da) (w 0x198c2c489cc96e7 0x21a40f18b6c96eb 0x2db6033882083c7 0x25362aa894d029d)) (q (w 0x2dde00a80130609 0x78c1e185d112a9 0x134c2664b7990d2 0x195c2d68b4096f7) (w 0x18bc31a82db039e 0x17542ec8b790ad6 0x78e43481e30786 0x20825bcca050aa9))) (q (q (w 0x12541e14b7d82ea 0x25545c0c5d116ff 0x20825c1c1e310d2 0x1e425c2c7bd02e6) (w 0xed432387350ea6 0x2e261018304970f 0xed25c5c1e10b25 0x179c43047318e62)) (q (w 0x10942158a11171b 0x12544348b830786 0x16625c1c1e310de 0x26942cc4b8f87a6) (w 0x2e045c149a58b22 0x20820f1c1e310d2 0x6243de4b47968e 0x6c0464b8190ba)))) (q (q (q (w 0x2b7e2008ade9707 0x13e25c8c10b0a05 0x2e4e26484d10192 0x195a39ac7350769) (w 0x2e56317863505b6 0x2d9a5cbc69310b9 0xf0c5ccc3ff08ce 0x5725cdc95510d2)) (q (w 0x2e7e0668b9d80be 0x5d40c488210f7a 0x2e6c5af4ba182c2 0x2e8e34788749737) (w 0x42c07f8b4b10b5 0x2e962718b649697 0x2e6a3a6c75d0e99 0x25843a34ba5974a))) (q (q (w 0x25865b185528e8f 0x2dd25b1c4050b81 0x2dd642e88591542 0x2cba5d3c69d12a9) (w 0x1c341ca8b7506ba 0x1d6c3ae87270f3e 0x217419081870aa6 0x263c3ef89550d3a)) (q (w 0x18cc1548b6509a6 0x21cc5cd83bd10d2 0x219428c886b174a 0xc845aa475b967a) (w 0x1d6a597c85d1542 0x21d23adcb9b16de 0xe523adc75b12d6 0x2dbe3318b5592f6))))) (q (q (q (q (w 0x26845bac4b716c9 0x2e6c3ad886316be 0x2d7e1e784c88eb7 0x2dc63ad856b16e1) (w 0x21845cdc5e710dd 0x2ea65538680974b 0x2e9434786951729 0x21a45b883c307fe)) (q (w 0x78c3ad856b0b82 0x2dc6029814e8eb7 0xb8232ac5810ca9 0x160432b42e18b02) (w 0x25264a489468caf 0x16ca2d7c57d0b5d 0x15fc2f045b38afa 0x17762bf85dc8bc3))) (q (q (w 0x16c22efc57f0bbd 0xe3c56445b18afa 0x18ae2c0862a9593 0x168a108c1b70421) (w 0x15e432345a38aea 0xfee1d583fa8c8f 0x1922109c1b70425 0x15e432246498af2)) (q (w 0xad60dc82b48c8b 0x1732159c1b90565 0xeb424845cd8aee 0x6d60da81d68923) (w 0x28ca0ddc1bb0ad1 0x3145a741d78aea 0x27260dc89c88ad3 0x2519c3ab1659)))) (q (q (q (w 0x1ab400046ab8d56 0x635380008d5b 0x702353c6e30381 0x1b9c0e046e38dca) (w 0x1b9e37481c08dcb 0xed20e0c6eb0381 0x1ccc1da46e98e5e 0x1bae3be85f6876b)) (q (w 0x17da397c7810bed 0x1dec2fb47338f06 0x1b463d586d08bef 0x1af2364c79d0d91) (w 0x1d7436546bd8f0a 0x1b4e3ae86d28d97 0x1b3235fc72b0d7d 0x1cac36a46cd8e56))) (q (q (w 0x1cae3d187608dab 0x17da377c7a30ddd 0x1e9437145f78f46 0x1ba63d286e88dc7) (w 0x23aec7950ed5 0x1e5437240018f2a 0x1cc63ca87308dcb 0xed2373c77f0dcd)) (q (w 0x1d4c3a143b58efe 0x1aae3a986aa8e87 0x1b1239ac7530e69 0x1c7437b46c58e3a) (w 0x1c1638e87048def 0x1ab238dc71d0e35 0xebc0dd46ad8e3a 0x15ec2b841bb8ae6)))))))) (q (q (q (q (q (q (q (w 0x15ce259862a8ae3 0x2dfa315c1731639 0x2d9a38ec75b10d2 0x17c423b886107fe) (w 0x11de38e886b12aa 0x26923a9c1eb057d 0x21a434d869707aa 0x2dca23bc4770ad6)) (q (w 0xbe44ec47618202 0x1dae2f5886a85f3 0xe523bdcaa70cfd 0xc84589477d86b6) (w 0x1e0619083988eff 0x1e0e2cf85a11331 0xd4c1a782390441 0x1e5639483968f0b))) (q (q (w 0x1c0a3cec0b70999 0x43c0a047038d56 0x1e962588b008f47 0x1eae31884b30c69) (w 0x29a2580c14f1041 0x1aba23bc4770d36 0x28342814b1d86ce 0x14840808a0d8d06)) (q (w 0x122c5924b2d86c6 0x166c56b8596969f 0x25ec3314b73879e 0x122c319497b8732) (w 0x166c0e8859696ff 0x1e5613787949757 0x2e325d6c3d509a1 0x12c425b886f16be)))) (q (q (q (w 0x1a6c59e88690786 0x1d8430e8500967b 0x28043404b8d8d02 0x280631c852106d2) (w 0x8ec2f04baf82fa 0x2ece2e085c71763 0x13245af84410ade 0x2cbc1908b50976b)) (q (w 0x20825a8c85d0612 0x5c41aa885b0f46 0x1e8e1cc839313a2 0x25542b383cf1349) (w 0x1e8c38f87b30c3e 0x2ed424584b516a2 0x1ef44a28baf1002 0xf0c2b28ba508e6))) (q (q (w 0x21744378b3d10d2 0x1a4443a86390d3e 0x1e8e439847710e2 0x6ac394877f0fbd) (w 0x280434089450f62 0x18e442e852106d2 0x2dcc32f477f82c2 0xe64391897912aa)) (q (w 0x68c4a287df0642 0x2e943bf8801034e 0x18e43d181610ac6 0x1a7c348885d10ea) (w 0x21bc23b887110e6 0xaa44dc447794d2 0xda435886608eff 0x11da358c6390a42))))) (q (q (q (q (w 0x11de43483c309c2 0x11da3d1c7350ed9 0x1cd43bb44778d36 0x2cf611a89b98b9a) (w 0x2d4637187690b45 0x2d925b9c4030a1d 0x2e9643483c30926 0x218a5dac50916cd)) (q (w 0xf0c2708477174a 0x104c519447790d2 0x2e9607b850e9467 0x13325d9c4031765) (w 0x4045c64bb78916 0x1a5c23b4b8d8a42 0x3fc290850088ef 0x1d2e3c5874a9773))) (q (q (w 0x51a595cb2b09f9 0x3c2684bbb8166 0x2efe43481ce977b 0x168a5e0c1811475) (w 0x30c2664bc383f6 0x14fc2a083c2978b 0x150621e814e8a7f 0x13f25e3c5670c49)) (q (w 0x15ac24585c107ee 0x61c1ca4bc98eb6 0x2f363d4867c9797 0x17325e7c49b0991) (w 0x2f4633e8681046a 0x16425e9c7750b99 0x2c9a5eac3cb0b4e 0x42435645418a82)))) (q (q (q (w 0x2f443d886e1029e 0x122c2478bc51042 0x1dd43b181bb1656 0x114439887350e6e) (w 0x219c2a784390876 0x134c2f6883f10be 0x122c5b2454f8be2 0xd3c154862317af)) (q (w 0x15044104bd989a6 0x216c5ec80f7021e 0x1a041aa8a5906ba 0x1b8450187b30f52) (w 0x15543af87550eae 0x21d45d086390a9e 0x1f7c34e868f10ba 0x21cc26c84d509ba))) (q (q (w 0x18822a0c5e710de 0xc043b282a90376 0xc245508b2f0d5e 0x198411a836503f6) (w 0x25e433e86810cba 0x1d5c3ac87b30f52 0x18e45d085530eaa 0x1a74347885d10ea)) (q (w 0x219c2f885ed0a82 0x179c4378873107e 0x150428c8ba28a83 0x16422a0c5e710de) (w 0x15ac5ea454f8796 0x2d6c5ecc1e314b3 0x2f6e2f6886d10e2 0x21ac4a8c3d512a1)))))) (q (q (q (q (q (w 0x134c26e87df0be2 0x2f7e52c8b5a97bb 0x21b25f0cbdd10e5 0x2e8442e4be38bda) (w 0x2325f3c69d17cb 0x16643de800d000e 0x154c1ea845702c2 0x109c21087570aa2)) (q (w 0x15ac5e485c11486 0x12541e185f110d6 0x2f845ed88690eb6 0x179c437854110e2) (w 0x179c437887117be 0x154a2a0cbe30a82 0x30c0ab4bdb97ce 0x2f7e2b585c082af))) (q (q (w 0x21d42f3868f10dd 0x2f922a0c5410a32 0x12543174be18d26 0xf0c5f5c4b917d3) (w 0x2fbe3278be897db 0x19825f8c3cb0b2d 0x1da45e1c65d1786 0x29424846e98dd2)) (q (w 0x1ecc3b4c6210c3e 0x1cfc31c86e90f2e 0x29643ad4bf38e02 0x1d8c0dd4bf58932) (w 0x17025f9c73517e6 0x155a5fbc5d10802 0x2fe63cf89f517ce 0x2fee1ea8ae30b2d)))) (q (q (q (w 0x8dc3de847b0c31 0x44c410821d0c56 0x171428780f70222 0x124c1e185d10802) (w 0x2fe432e859b17f6 0x20045f983d708a6 0x21a429385250c72 0x21c4289885f10ce)) (q (w 0x21bc2f6886d17ea 0x218c2f8886b0bce 0x21bc34788750a46 0x2fce2a088730bce) (w 0x2d1a5fcc4270119 0x2eb25a3c0cd018e 0xf2c57f4bfb81a2 0x2f745f94bfd8786))) (q (q (w 0x12645b24bdd90e6 0x2f0c3ae877497e7 0xec45e1475d97a2 0x25e43ae43b197a2) (w 0x18e43ab87590f52 0x21bc229845117b6 0x2f441d987688ebb 0x1d0c39587750376)) (q (w 0xb340e086a70dca 0x1974330823503f6 0x1ea44bc86810cfa 0x1d543ab87590f66) (w 0x219c31c875d0aa2 0x21b45fa8871107e 0x21bc2f8886b0bda 0x21bc4398ba310c6))))) (q (q (q (q (w 0x7ee2a08bdd0bce 0x1a041d9c9e90aa5 0xe544fb85528e87 0x26141f784c88ebb) (w 0x2d923bac75b0796 0x1e1c3b4483f89a6 0x1ddc39f81bb17a2 0x1dde39a87010ec6)) (q (w 0x124c3bb840d17f9 0x219c43485b5107e 0x218c26a84d910be 0x18e42fc84dd0fbe) (w 0x2d6c4388be30b06 0x218c2698bdd17e6 0x2e8c43981fb0a82 0xedc2f041fb9736))) (q (q (w 0x2f7c2e381e30476 0xfa42c945418ad6 0x2b1c2cb47778b32 0x2b1e1ad8bc090cf) (w 0x2d8a5adc2e50cad 0x2e8e2b58bdf0846 0xb025e0c3d5099d 0x2f0e1a9835105ae)) (q (w 0xbca5e8c9fd0299 0x18c25edc859062e 0x288a328c6510576 0x2f76286863301ee) (w 0x7ec432869b1735 0xee41e58bce83f7 0x2fd615e82fe97c7 0x2ff629b85330785)))) (q (q (q (w 0x17042e3842f1761 0x1b9437982109763 0x7ee34a81fa97ff 0x165a600c0cd1781) (w 0x7ec5cd4c038cda 0x20845a3815883f7 0x27a43414b9b82c2 0x149c1b18c058aaa)) (q (w 0x20040888b9a980f 0xc1416a82c29737 0x32c0f58c09860e 0x303626985569817) (w 0x1702607c4af1359 0x138c1e14c118ba2 0x176410e4c1389da 0x164260ac5c10b8e))) (q (q (w 0x16ac2a74c178b56 0x30660688bc08a9f 0x252e25b84291295 0xe5a60dc35d0729) (w 0x10045984c1d86ba 0x307e160834c9663 0x308642e89451839 0x11de1dc83bd08ed)) (q (w 0x28ea611c58d0609 0xadc5df4c2586ba 0x344182830103c2 0x19cc6114bbf8432) (w 0x29fe53f86809847 0x309e15e82190699 0xf0a614c0bb0299 0x144c5d24c2b8852))))))) (q (q (q (q (q (q (w 0x30b615e834e974b 0x193632682bb0c65 0x153a617c0430115 0x5bc5b6454f8ad6) (w 0x13c41ff87df0892 0x2e325b6c8691826 0x16944354b8d86c6 0x30c643685eb14d2)) (q (w 0x5bc0bd8b9b1041 0x30ce1e785909737 0x1ef40338b4702b9 0x5840b781851042) (w 0x444033815a986b 0x61441088010f7a 0x30de0b0816f02f6 0x30e62f58c3310d5))) (q (q (w 0x2c0261dc4af1341 0x2bea580c04d00da 0x17141cc885b177e 0x11a421589451842) (w 0xf3c1ff8729088e 0x154c4aa8a690ebe 0x21a460984f11742 0x21bc26981fb10c2)) (q (w 0x1a64338887510ba 0x2bee43286950d1a 0x1bf25dfc23b0439 0x2622142c2850dc6) (w 0x30c461c46e387a2 0x2de237ec86d0ae2 0x11341fb84fd168e 0x133c34a8a7100c6)))) (q (q (q (w 0x2d7c1e7848b179e 0x262622784fb10ca 0x122c27e83f716d1 0x17025b4c4c9099e) (w 0x1d545018b690882 0x113c0fd88610aaa 0x1d5c2e48bcc96d3 0x2da6227855516d2)) (q (w 0x2de6380873907f5 0x1b8a5e6c56f0b81 0x21844aa88631312 0x262634a8afb03f6) (w 0x13403681511041 0x1b8437e840315b6 0x113c05b85550ebe 0x25541e786e3099e))) (q (q (w 0x1a540fd88611742 0x21944c4869910ba 0x3dc58046fd95f6 0x2bee5fe850e9313) (w 0x13f4245800b09a1 0x154c3aa8a031603 0xffc4c787df186a 0xf3c508844b07ee)) (q (w 0x134c0fd886110d2 0x19742fd867c9743 0x2d1c2674c218c72 0xec631c83b0968f) (w 0x30c61dc83c5179d 0x30ea5b4c63916d1 0x25e46104c39896e 0x15443ab87590f52))))) (q (q (q (q (w 0x21845d086e29843 0x18c5384ba183f6 0x1a2a61dc3cf179e 0xd5418084d10ae6) (w 0x28ec1848b2f1542 0x12244a285d50732 0x1a4c5f0885d00c6 0x30843af88750e52)) (q (w 0x134c4a583eb0aa2 0x1bf443988691876 0x7ec43083cf10de 0x218c4388ba1089e) (w 0x31c3ef4c3b90ca 0x30f626984dd099e 0x30fe33186030731 0x21742458b25165e))) (q (q (w 0x25e43498be109fa 0x1d6443a87291406 0x1544610875f0eaa 0x30ec56d83f7187a) (w 0x21841e78ba1089e 0x1bf4439886503f6 0x2554437887110c6 0x2d7c26983b09877)) (q (w 0x17dc24587670ee6 0x1ecc3d489790c3e 0x1d543ab87590ace 0x113c30885551866) (w 0x7ec43085831742 0x18e45f385f90b6a 0x18821d8c68f10ea 0xc245978aa1159a)))) (q (q (q (w 0x25e432e86610b0a 0x154c3aa87590f66 0x1d9e1ff8c108bef 0x17dc2698b690dc5) (w 0x18e41d8886b0ade 0x1a3c5f3869d10ea 0x7ec43088631876 0x1bf4439887110ca)) (q (w 0x219461e8c208763 0xf3c37e887310e2 0xec42018a11089e 0x17de43781fb10c2) (w 0x1dce20189890a1d 0x1dcc298800b13a5 0x2f842aa875f0dc2 0x28442278adb10d2))) (q (q (w 0x2a860fd88610806 0xf0c2498c3916bd 0x21d42fb846708da 0x21944348a111542) (w 0x7ec43083b10806 0x2a862018b668bef 0x17dc2b785c116b2 0x7ec43083b10806)) (q (w 0x26845da850e8763 0xf3c56b45f78806 0x2cbe31c8680959b 0x2d661e78ad70b31) (w 0x2d6430883ed1349 0x2d6643483cf1866 0x21825b4c9930aa5 0x15c437e81fb16b2)))))) (q (q (q (q (q (w 0x263c5a346fd8762 0x1f7c434844707fa 0x1bf43b54b479736 0x1aba1d8c3b110da) (w 0x197237ec27d0502 0x17f4300867d1512 0x2f22544c6391842 0x27225acc54f03c6)) (q (w 0x2d6459d42c7858e 0x1a645f247758eea 0xec43ba89549393 0x11223bac7551406) (w 0xf143ad4b3b87ee 0x21845b686e296b3 0x1ef4227855303f6 0x21943ba855108c6))) (q (q (w 0x2df442e477590de 0x1cd43c8864490df 0x21cc3ba8a6896db 0xf0c1ff8bde8eeb) (w 0x21a42a78bef03c6 0x108c57241e38ad6 0x2e6e201854096fb 0x2e8624c840316d5)) (q (w 0x26941f683ef0dc5 0xf3c434856b130a 0x2f8632c8a69176b 0x7ec43083b10eea) (w 0x2eae5d586628eeb 0x1d6a3bac77512a9 0x13f44c2848b0b56 0x2e6c1fb886307a6)))) (q (q (q (w 0x1d545018a690a82 0x15060fd886110e6 0x1b8c22789c90aa9 0x134c0fd88610a82) (w 0x129c5b6454190e6 0x192c31742d385a6 0xb4c33e464b892a 0x2d6426442d38d06)) (q (w 0x11bc1e4844a9393 0x15044aa4b5980c6 0x1a343ba83b110ca 0x2f84430454190e6) (w 0x15041d8895503f6 0x1dd61ff896c8a83 0x21a45ac80630786 0x2d6634a854092db))) (q (q (w 0xffc3ad84c1088d 0x2db61ff84468eb7 0x1b8a552c4671549 0x125443483c308ce) (w 0x11b457449c99392 0x2d665ac887295d3 0x28424b8c9710ebd 0x5cc2a94b9b8812)) (q (w 0x290c41087bd0eae 0x122c27e806d00c6 0xff40638863164a 0xf3c50889af07ee) (w 0x1dac1de84d310d2 0xef43ad84f910da 0x21841d88865076e 0x19665ac865903f6))))) (q (q (q (q (w 0x2f6452c8bc910c5 0x2c592475b9742 0x112c3ad8b9b0932 0xfdc580475b879e) (w 0xee41f389af088e 0x21a45d088630e3a 0x2c062f5886c94b3 0x280c3ad886b14b2)) (q (w 0x1f7c61a85530eaa 0x21944348659131e 0x7ec43085410762 0x2eac17a465989a6) (w 0x20840678859062e 0xf3c59280b712ce 0x2dc0688bda8eb7 0x18cc2b682a9164a))) (q (q (w 0x125425c870f0c5e 0xf0c38e875f0fbe 0x119c2368551131e 0x21944348659089e) (w 0x7ec43085410762 0x2a9232cc4d316b2 0x21a45af86e3092a 0x272423686e28e3b)) (q (w 0x218438e886b1602 0xb5c15f471d83f6 0xec432c871c9393 0x108c57b43b18a82) (w 0x19662fe86828a83 0x265238ec5a51865 0x30f24cac65d089e 0x1b843b94a59879e)))) (q (q (q (w 0x155c1e8875f089a 0x144c2fb8403089e 0x21941d8851910c6 0x2bde53481fb10c2) (w 0x2f042b78c151765 0x44c1e8844d0016 0x29a45acc4030a1e 0x20042898af709a6)) (q (w 0x21d428c88630a4e 0x7ec43088650762 0x119c2368a8095ef 0x144c43485f71342) (w 0x21941d8851910c6 0x2652540c1fb10c2 0x166c4398acd0c72 0xf3c619871d0b32))) (q (q (w 0x21b443a88650ed6 0x21ca4cac1fb10c2 0x26543b5871d14b2 0x21b40fd886110ca) (w 0x19741ed86e88e3b 0x1ba63aa87970aae 0x2bdc54085710e39 0x2c0238ec87510e2)) (q (w 0x2004088850f0806 0x146443185130a4e 0x7ec43088650762 0x2dc3cd84f68ed7) (w 0x20841e88af50016 0x134c28680f70222 0x20042898bf30932 0x1c740fd88610a4e))))))))) (q (q (q (q (q (q (q (q (w 0xec443a851910c6 0x7ac5c7471d90ca 0x26561e9859690db 0x12bc24d4a5983d6) (w 0x112c0058b251503 0x216a57bc3cf0dc6 0x16f43ad868b169a 0x26bc4d284af0972)) (q (w 0x1b84289886907d6 0x1d644bc875f0e1e 0x1d6e1e7844d10e6 0x16f40a68b4b0d15) (w 0x2f3c4d280b70966 0x1d6c61884cf16ca 0x11341ff8aff0fbe 0x1b843468af710d2))) (q (q (w 0xec428983cf0ebe 0x218438e886510c6 0x126c5b5475b83f6 0x1d6c031844314e2) (w 0x1d6e0fd886115ee 0x2c945e084af1301 0x11341ff80cd15fe 0x1a343ad882100da)) (q (w 0x21841e7886915ee 0x2bda3adc71d03f6 0x21843ad8557089e 0x1a3c534886503f6) (w 0x1d6e38e896b0e3a 0xf3c3468c3d10e5 0x7ec430896b10ca 0x26923adc71d0eb6)))) (q (q (q (w 0x2f0242dc59107de 0x255c0058755181a 0x100c227844d0ee6 0xec428988650bee) (w 0x1dce0fd8861079e 0xff450989890899 0x21a457184930786 0x442674873879e)) (q (w 0x1d542ab84d31313 0x113c1f6887312ae 0x15c46198599159a 0x1d6c43283cf0ee6) (w 0x1d6e0fd88610e3a 0x1c723b9c3c7182d 0x2ed23adc75b12d6 0x7ec4308a6903c6))) (q (q (w 0x255438e868f0eb6 0x2d1a0f1c71d0d1e 0x2ce4410471d879e 0x1c74431475b82e6) (w 0x21940f183b10a32 0x2d6238ec1fb10c2 0x1a7443748739872 0x1c744358a690ed6)) (q (w 0x218c0f185130bee 0x218443283b10a32 0x25b45c245f783f6 0x100c439850f0222) (w 0x2e0238eca6910ca 0x17dc38e84750d3a 0x78c28981fb10c2 0x149c400851910c6))))) (q (q (q (q (w 0x17de43283b110ea 0x125c285844115fd 0x1106234846f0786 0x11be031806d1709) (w 0x218443281e314f2 0x11043de471d83f6 0x78c61b87df10d2 0x218c0fd88610bee)) (q (w 0x144c43288750a32 0x5843ad44418762 0x17dc220871c8bef 0x149c40081e308de) (w 0xec443a851910c6 0xec60fd886110ca 0x11063de8189172d 0x1f7c41080bf1669))) (q (q (w 0x1a4c42e818702ea 0x218443281e30762 0xec40f1844103f6 0xf3c4e241e390ca) (w 0x110631c8a1c8763 0x2bcc50883ff14d1 0x7ec430847708d6 0x25540f1869b10d2)) (q (w 0xd02237c1e30d36 0x11bc37145f7940e 0x7ec430847708d6 0x250a0f1c1e310d2) (w 0xf1426441fb878a 0x11de05d8b1088df 0x16ca38ec06702b9 0x12a3adc3ef040e)))) (q (q (q (w 0x404280476b884e 0x1f7e2b589a48f7b 0x86c13581e90ad9 0x218e066815e90c3) (w 0x221c432c40315b5 0x21a62f385e510fa 0x1a3c435c5e71115 0x115c2aa85271122)) (q (w 0x220439389f510fa 0x21ce1e884ce90df 0x22222acc55909a6 0x21d62f1886990d2) (w 0x118c2ac851b10fe 0x21bc440872713ea 0x113c53c496b8f7e 0x156644885270ab2))) (q (q (w 0x21bc4b5888b0d1e 0x65c0c988810f7e 0x65e1cb872713ea 0x1a6c34785591101) (w 0x9dc13588588ab3 0x149c448486f84de 0x222c0c6868f1006 0x25ae22b84550f7e)) (q (w 0x25b61aa835110ed 0x146c448837b1005 0xd441aa8a3b0a32 0x22242f6887c934b) (w 0x284e2fa887c938b 0x28ea566c5191849 0x1a3458c88910a32 0x704112834095ef)))))) (q (q (q (q (q (w 0x2c06441884103e6 0x208c3f0805f13d9 0x6240ba81870f7e 0x17144444b1982c2) (w 0x25b259ac5c90b96 0x133a4b6c397183a 0x1a7443c4b3989d6 0x9e613c82751116)) (q (w 0x144c28c850f10fd 0x25862938960968f 0x2d2e1b485271475 0x21625a6c21b1111) (w 0x1b443e4b5980d6 0x223a5accb590bea 0x2c4c34a8b6b8642 0x1d7c13b87291116))) (q (q (w 0xda429385531476 0x6643f0880310f2 0xd4a5c0c193031a 0x1a344484b858436) (w 0x27e460e4b97911e 0x44443f4ba18a32 0x15ac2e34bab9006 0x2f26149826a976b)) (q (w 0xfdc1fc844d10f9 0x2204348889087f3 0x1a0a5ecc51b0a42 0x83c1344bdb86c6) (w 0x222c13b88590682 0xe54190888f0d2a 0x58407b87290d6a 0xd6c13781930fc2)))) (q (q (q (w 0x21e40c6880310ee 0x2d64066815d0332 0x149c5cb4be18f7e 0x2e5e2ab855509ba) (w 0x224430385270d05 0x220434a868d1116 0x200c43b835b138e 0x5740cc8879031a)) (q (w 0x1ec43df8b59019a 0x29e443e460797c2 0x223c26e855312d6 0x1f845cb844f0c0e) (w 0x5844e388810326 0x3340ae818d1006 0x2f843af87bf16b2 0x12bc4d74607822a))) (q (q (w 0x2f8657a83d1099e 0x2e025f2cb59110a 0x1a54448888f09ba 0x21bc42c888b0d1e) (w 0x21e40b08b5904d6 0x9bc0c987e10332 0x21841a5863490df 0x122c42c888d04d2)) (q (w 0xc845948b810d62 0x1a54448888f09ba 0x21e40b080f70d1e 0x9bc0c987e10332) (w 0x21fc5ec89c71102 0x5740c6811b1006 0x181c3df8b59019a 0x22241fc85028d63))))) (q (q (q (q (w 0x9a43aa821b1406 0x9dc22a8859172e 0x21f400a86b11116 0x58407b811b17ca) (w 0x64c3f0819910f2 0x6344018bd904de 0x2204303887f10de 0x2d64066815d138e)) (q (w 0x28145cb43f98f7e 0x21f424584550a02 0x1a545f084cd1116 0x221426984dd111e) (w 0x22040c987e101ee 0x200c5ec8161138e 0x2d64066815d031a 0x2d3459a46078f7e))) (q (q (w 0x2e0434188590b96 0x1a34445889106d2 0xfdc3c0888f0d2a 0x1ca450187a90a06) (w 0x154c3af87550eae 0x13ec5ec811b0c0e 0x200c0c987e101ee 0x66443c83f9031a)) (q (w 0x5843df89c71102 0x181e5ac80cd02ba 0x222c26e8695111d 0x21f44b58455158e) (w 0x27d45cb844f14f2 0x21dc1ad83970e4e 0x1f84303887f022a 0xfe40c688030326)))) (q (q (q (w 0x271c440819910f2 0x3340ae81610f7e 0x156443e43f996b2 0x155423184571116) (w 0x181e5f0887c8ab3 0x21f4358c5f1110d 0x22145f08bc10f03 0x21be0a984d316b2)) (q (w 0x2ca4443848b1759 0x21bc5f0887d0be2 0x54c07b8b59110a 0xa0c4b8854690df) (w 0x223c44584dd0642 0x62c346868f0fc2 0x146c28c88031122 0x1562437c3f910de))) (q (q (w 0x2244293834112ee 0x222c134868f041e 0x9bc13c828310b2 0x200c0d9835b032e) (w 0x21fc08a811110ee 0x3dc5ac815310de 0xe3c2a583f900ea 0x65e066815c82a7)) (q (w 0x2eaa0a9cb5902a6 0x21a213cc5270a32 0x21dc4018c070b96 0x22445ac81150222) (w 0x1a7444584630d26 0x15661fc815310f2 0x179443e8adb110d 0xfdc5ac85cb8bce))))))) (q (q (q (q (q (q (w 0x3dc2ac887f0a06 0x118c2aa87551406 0x9e41fc869d1116 0x54c43c86931122) (w 0x222c5ac887482a7 0x9e60a988810d36 0x18dc59a834b0c65 0x1a0434183f70916)) (q (w 0x280c3d485030a02 0x2ebc38f8721111a 0x2f6414180f7072e 0x223c08f811b06d2) (w 0x222c34888910d2e 0x1a7c43c83f90d36 0x9e443f81531102 0x200c0c8819684f3))) (q (q (w 0x54c4408b5904f2 0x9e65ab8c1c82a7 0x61443c869f1101 0x2fc3f045598306) (w 0x54c0b0815d0ab2 0x2d644318b5907f2 0xfe62f1888a82a7 0x1d72434c40310fd)) (q (w 0x221a3aec4dd0642 0x2d9c509486f8be6 0x181a43ac555089e 0x534026805b016e) (w 0x22143af86e1029e 0x21640a988231632 0x2f041e887808c0f 0x13743f080c7099e)))) (q (q (q (w 0x17a44458695111e 0x25ae58c855709a6 0x30741ca831b1601 0x1a54389871f111e) (w 0x222c39a86d912ae 0x16c22a8453029e 0x25ac2278b6710fa 0x21fc089887706ba)) (q (w 0x146429185251006 0x3dc30388750a4e 0x208c58c888310f6 0x21d24b5c85902a6) (w 0x2d1c42c8b190c0e 0x41c356460792d6 0x2bec40148758206 0x42407d897790fe))) (q (q (w 0x3ee0a98823110a 0x1ab408280f912ed 0x31c26783cd01f6 0x137426a87e10e6e) (w 0x11544458695111e 0x113c5b3887d08a2 0x154c2aa84d307b2 0x220c420887b110a)) (q (w 0x21f24bbc1531046 0x13402d8bfd129e 0x21fc40181510a1e 0x221408280f9013a) (w 0x222a07cc1531046 0x2d9c23689c78bd2 0xd941ca4a7990b2 0x29e45094ac78636))))) (q (q (q (q (w 0xb3c3404a7990b2 0x1a9a167c365072a 0x222a580c27104e6 0x96c34a804d0b96) (w 0x1a9c18f81f1111e 0x25b41cc8367041e 0x1a8c1678b01072e 0x1ea407c8a7901f6)) (q (w 0x1d5c39486fb0dc2 0x2d1c30389770ebe 0x210443d885912d6 0x307207ccb191106) (w 0x2d1a07dc35d153a 0x1cb20f8c51910d2 0x13f40848105093e 0x210443d874d0a06))) (q (q (w 0x117c0a988231106 0x17a442c445b88b6 0x21dc24fc21b08bf 0x116c3938c1d12da) (w 0x127c1a8445b9632 0x2bdc1aa88770b97 0x17e43508b191476 0x181e1c786750a96)) (q (w 0x21dc394849f12d9 0x116c2aa8ba10ebe 0x2a3a22dcb190c0e 0xd9c18f8109020a) (w 0xe5c1cc82cf0a06 0x1d5c3948a030f52 0x1554303c75f0eaa 0x208c441884110f6)))) (q (q (q (w 0x1a544478b1902a6 0x1b8a37dc45b1116 0x21ec303486989a6 0x54c41188831082) (w 0x1bec22788690aa6 0x116c4458695111e 0x100c43f83f703e2 0x8c454741f19632)) (q (w 0xd541ca868303e6 0x220c420887b06a2 0x1ca43ab87a9059e 0x1a8c580445b8ebe) (w 0xb3c22d821b10b2 0x220c420887b03e2 0x1d5c3d4875f0e52 0x21dc082810901ee))) (q (q (w 0x280c1fb8b270216 0x208c201887f0eaa 0x172c44541f182a6 0x7c443c869d06e2) (w 0x3fc085880310ee 0x54c4118b2701ee 0x280c201887f07ee 0x127c44541f18eaa)) (q (w 0x1a4134449f8d1e 0x9dc14188590f7e 0xd441aa839704de 0x222c3af8729093e) (w 0x127e34988790d1e 0x224424f80f70a05 0x280c5c8887703e2 0xfdc201887f0eaa)))))) (q (q (q (q (q (w 0x21a20f8c1531046 0x15542a9849f889e 0x16642df826c8b97 0x424355460783d2) (w 0x14ec1e146fb820a 0xc641ca496b8a7a 0x9cc0e0431986ae 0xffc4b7496d84e2)) (q (w 0x25de16b835292df 0x183c2254a7986a2 0x17d44e1885895ef 0xfbc1f385f1110e) (w 0x2cd631c861e9603 0x2d1e2f3869b1115 0x2d362f7806f10b1 0x26bc22384031112))) (q (q (w 0xee4442851910fe 0x2c0443e83eb07ce 0xb34119836a96b3 0xe641cb89bf00f6) (w 0x1ca437086bf0e36 0x145c28d875f0e6e 0x151c23182830a2a 0x100c58c87bf10fe)) (q (w 0x208c43c804d00d2 0x54c34989af088e 0x17a42f188591112 0x2d64448868f1116) (w 0x134c441887b110a 0xfac1f383d70772 0x165a166cb0110fa 0xfac2258887001a)))) (q (q (q (w 0xf9c1f78b0110fa 0x5cc0f8855286d7 0x27c403488230f7e 0x134c44289af088e) (w 0x21f41f583e70772 0x17ac44482cd1602 0xb361b585f310b2 0xb3616684e71101)) (q (w 0x17b443e8b4d0895 0x1bc225436b9112 0x15ac5fb8bec8e37 0x151c28c81f093e3) (w 0x2d364428af29603 0x3dc2df837b06a1 0x53c401885b10ee 0x1b845ec868d1316))) (q (q (w 0x2c043af81f11122 0x221c5a688810a8e 0x134c44285f90bca 0x21fc22381531046) (w 0x112c026836b1606 0x172e0f885ca9603 0x1a6c44888810a32 0x21fc580888b0d1e)) (q (w 0x2c061b584471606 0x5cc3f084f31101 0x208c4428b010ab2 0x2c642e5455982a6) (w 0x224443c88810a32 0x222c347869d0d36 0x1efc03488590bd2 0x111c225887f0ab2))))) (q (q (q (q (w 0x26922acc36b1606 0x414084821b08b6 0x262c0a7887701ee 0x17d442c81531046) (w 0x14642a9875f0dc2 0x21e458c868f1122 0x222c34d88810d3a 0x86c43b445b8bce)) (q (w 0x13421e82691722 0x154c3aa8a0308b6 0x22440a988230a32 0x1a6c4408b190d1e) (w 0x216414b869d10f2 0x172e2f3888b0bea 0x1d5437485250aa5 0x181c026814f12ae))) (q (q (w 0x143444680f70c72 0x172c43f89f10a16 0x134c441887b110a 0x54c411836b059a) (w 0x221c25784b7093a 0x223c2fa88590be2 0x2c6434788910d2a 0x1a7443c869b1102)) (q (w 0x156443e85e71116 0x116c43f449d877a 0x14c31580f70a1a 0x1a6c440849d0f7e) (w 0x156443e85e71116 0x134c1de84b7095e 0x12760a9882306d6 0x111c43e805308b5)))) (q (q (q (w 0x134424584fd07ee 0xdac34a84f9018e 0x280c2a582cd093a 0x5cc28c85530eaa) (w 0x116e26981531046 0x2fdc44685671669 0x1ecc22d887f13e2 0x5cc22b85570eaa)) (q (w 0x221c0a9882309a6 0x1344245888f0be2 0x1a3c44884f9018e 0x21f42f3888b0d2a) (w 0xdac44283c316da 0x116e24e854b059a 0x16342acc06104d5 0x172c30c887f17ee))) (q (q (w 0x134c22d87bf052e 0x17d442c85f1110e 0x21f42f3888b0ba2 0xb3424e83c316da) (w 0x220222dc36b110a 0x179c445845b0d36 0x12741e18b6d10fa 0xdae166888506d6)) (q (w 0x17c444386111385 0x179c44585f510b2 0xa5c134445b86d6 0x172e10d8350893b) (w 0x22141b584e108d5 0x2c92374c45b10fa 0x15ac5f549a5816e 0x262c02689ae93e3)))))))) (q (q (q (q (q (q (q (w 0x1d7c51e86e110ee 0x17a40b9854710b2 0x10ac234888b0f7e 0x22141e189ad08ce) (w 0x21f41b582cd09a6 0x2c060a9882308b6 0x28f43af895310ed 0x12240b9860b0aae)) (q (w 0x220422780690f7e 0x3e443c4b4d809a 0x222c347869d1122 0x11345a688590bd2) (w 0x266a07cc8811046 0x21e40b9851903e2 0x1a3c34e87bf1122 0x1f825a6c44f08ea))) (q (q (w 0x7c4447816f09ea 0x134c28c85511512 0x179444389f1111a 0x1d7c1aa879483e3) (w 0x2c644cd868b04d2 0x216c43c85bd0b7e 0x7c4448868d0d26 0x17942f4888710b2)) (q (w 0x3e42218b4d1116 0x220458083bd0972 0x113c16684d30dd2 0x21f4442836b1296) (w 0x3e60a9882308b6 0x119c445806f08bd 0xb3461c89af0786 0x116c43e888506d6)))) (q (q (q (w 0x7c407c887e83e3 0x178c347888a81f3 0x19720f8c0f91112 0x166c2d2888f0c72) (w 0x222c44685710b22 0x22242f588870bc6 0x163430a826a88b7 0x13d6145826888bf)) (q (w 0x1bc22fc45f1385 0x17bc42c845b17d6 0x119c1e185eb110e 0x7c44488885059a) (w 0x113c2ab875912f2 0x220423a87bf02e6 0xdac2f1888b08e2 0x3e444485ed10fa))) (q (q (w 0x102450b41f189a6 0x216427d81f11046 0x178c44584670bde 0x3e444485ed10fa) (w 0x33426841f186d6 0x222c23383c3095e 0x2214166836b0bc6 0x3e444485ed10fa)) (q (w 0x142c221845e88b7 0x18442c8445f962e 0x17bc42c845f0ae2 0x5cc2ab875912f2) (w 0x11d43df845b1046 0x113c238888109a6 0x7c443f8695111e 0x21f423383c3095e))))) (q (q (q (q (w 0x17ac44382cd0bda 0x3e444485e31116 0x3e6442836b1296 0x16e433f41f187a2) (w 0x9ac111826c859b 0x221c1ea80f88447 0x3e60f8887d0be2 0x208a0f8c1dd0b25)) (q (w 0xd74220436b82a6 0x117e038844a88b7 0x13f22a8c4210811 0x16962a9858d940a) (w 0x171c2e184250809 0x1ba644281ce8b7b 0x1e56411816f1101 0x1ba24cdc0090119))) (q (q (w 0x133a502c37f06fa 0x99a580c15d001e 0x90c0254b1783ba 0x1ba2121c13f0282) (w 0x133a58cc331066a 0x1ff2338c3050ce2 0x166c30c4b4d82fe 0x18c2254b5984de)) (q (w 0x14c42864b8187a2 0xf0c25b850c8a63 0x2eae1b48a7e972f 0x2a625d7c46d088d) (w 0x16442cc859b03a2 0x111c57489d49533 0x27565768b96888f 0xe625cbc2d70719)))) (q (q (q (w 0x2a042674a219442 0x143c2588c2a97b3 0xf961f28be58a22 0x18d431782db057d) (w 0x15462a8844a97cf 0x303c2674bed942e 0x2bd450b8c0d8896 0xf3c5334c0f87a2)) (q (w 0x305624c86349823 0x126431782db0c69 0x305c15f8634982f 0x79c1824c218932) (w 0x1c40668c0e984b 0x30ae14a81b2981f 0xe5a510c3111441 0x133a61ac35b02fa))) (q (q (w 0x30de1e88af5095e 0x170261dc06d148d 0x165a5dfc5c7177e 0xf942244c3d87de) (w 0xf2c1e143e5889a 0x310e20185c69883 0x1712311ca750c45 0x31161fb8a758b92)) (q (w 0x11241e284290911 0xabc1784c47889a 0x312e619890e9893 0x2c92626c57b0afa) (w 0x30361e78adb181a 0x313e25784c1135d 0x31461f783e9099d 0x1662629c2450bc1)))))) (q (q (q (q (q (w 0x275262ac00d001e 0x275626884cd0796 0x24da2d7cc510b5d 0x9d460e4c5788c6) (w 0x29d61078a7498b3 0xc1259dc44f1675 0xf245614c5b8196 0xec01e8a8e8793)) (q (w 0x170c21285c6807b 0x15402d87b89587 0x20ac02887c680ab 0x11404a405580aa) (w 0x209c0b987c298bb 0x3f44054c5f9166 0x2062630c8971056 0x318e452883701fa))) (q (q (w 0x170a632c5270aa5 0x192c1e14c678ba6 0x170c62983508c97 0x1aac37a4c539586) (w 0x1f5414988be98d3 0x31b648d81ce98d7 0x31be1468287039d 0x572638c89f039d)) (q (w 0x31d605f8c7380d6 0x99a63bc9f50f19 0x31ee1348c79801a 0x20c40e78c7d842a) (w 0x141c258849a98ff 0x320641881ce8a0f 0xb82641c8b7039d 0x2cba642c6310f56)))) (q (q (q (w 0x19823c3c6210f0e 0x15ac2cc4b6996d2 0x32262b58592990f 0x99a645c2dd0699) (w 0x2e72646c20303fe 0x8c0764c8f8326 0x9b410b82228047 0x175e2eb85c29923)) (q (w 0x324e10a8abd06a1 0x238a645c2d51915 0x207a64ac45708c6 0x1f6a64bc5190a36) (w 0x1faa64cc81d09ba 0x167264dc8f909ba 0x9b22cec18508c6 0x101a64ec3070696))) (q (q (w 0x57a64fc51115da 0x328e0668ca180d6 0xc1a652c63916d1 0x14645944ca783ca) (w 0x3c5ec8bbc9953 0x203429388fa97b3 0x2b144724c97992e 0x32b603581969957)) (q (w 0x16f2657c2d90699 0x86c2e345bd8436 0x57400889a89963 0x2dfe31b8b7e9967) (w 0x9aa536cc9714d9 0x32de62a8cb583d2 0xf0a65cc1db0ab1 0x9aa65dc47908fa))))) (q (q (q (q (w 0x31fa65ec00b0022 0x31fe12081c30392 0x121a65fc21718cd 0x120a242c485076e) (w 0x9c0764487877a 0x330e02682689983 0x16ca23fc47f0785 0x19cc1048cc587de)) (q (w 0x331e28c882c8ce7 0x20dc664c46716d9 0x332e2fa85e91056 0x33361f783e71309) (w 0x20ba667cc850601 0x19bc1824cd18d36 0x17442d383c299a7 0xaec0f4821c99ab))) (q (q (w 0x17a44104cd78c62 0xf0a66dc1e919b3 0x332e41885a71996 0x332c66dccdb106d) (w 0x335c32989851042 0x15ac1ea85990392 0xf542b5859903d2 0x195c33589889997)) (q (w 0x8643a986310f56 0x8046658c810cea 0xf544c2856b0b32 0x1d4e2f488368cd7) (w 0x2084335883d0d1e 0x8046658c81042e 0xf544c2856b0b32 0x16642e78cda8cd7)))) (q (q (q (w 0x15ac33585c307aa 0x79c63f82be8b9f 0x195c3188cd90392 0x166410085b30772) (w 0x72441b83d5130a 0x170c2e78ac30bc2 0x192a2e7c56b0cd6 0x261441885cf0b56)) (q (w 0x15ac3358ac307aa 0x32043298be88b57 0x20c42d58c6719aa 0xf544c285990402) (w 0x16ae2b5866b0b86 0x11222e7c4030891 0x16ca325c47300d2 0x13743ee43ed87da))) (q (q (w 0x19ae16182fe8ca7 0x996107804d04c9 0x2fa61bf837d1901 0x31fe238848100a9) (w 0x9aa665c5ab1071 0x30a266ac2070402 0x14345364c2982c6 0x1bdc39d4cd78a26)) (q (w 0x1ee40c4882e8e77 0x263c07a49c19382 0x336e213814299b3 0x337614c829d0dd1) (w 0xba266fc52d15e5 0x1a0405382a90c6e 0x1c4c3d48123067e 0x13e2670c3630da2))))))) (q (q (q (q (q (q (w 0x283a25dc4bb015e 0x2c62507c35b0302 0x270462f4b198656 0x317e05f8c8e9383) (w 0x329a27ac21709e9 0x298c5ca4c8f81a2 0x2de61d58b78972b 0x1e0a5a5c1811695)) (q (w 0x13b461847838aea 0x1d760c3875c9863 0x1725f6c07117d9 0x207a02ec0010d76) (w 0x18c235dc90b02d2 0x2ef23d5c7ab0cae 0x7946044ca78016 0x339665d856499c7))) (q (q (w 0xf92673c01102b9 0x115c3ec4ce98806 0x115c4054ceb91d2 0xc8c0e74ced8f6e) (w 0x1a6c45943238652 0x33c62bf8b6299df 0x16ca679c00b0609 0x112a67ac5930eee)) (q (w 0x8742e14cf780d2 0x316e0f28c5a99f3 0x11663e5845911b1 0x2cba67dc06f0d49) (w 0x2b0c2f04cfd86c6 0x247c0e74ac38b86 0x34060678c2499ff 0x9aa681c19d120d)))) (q (q (q (w 0x85c1334d058016 0x342606483009a0f 0x2bca685c2bd1909 0x15ec1914d0d8a7a) (w 0x246c31c89228647 0x73a687c1cf123e 0xadc0e74d118af6 0x24ec31c89369a27)) (q (w 0x206c29088f69a2b 0x12d425982e89a2f 0x34661fe8af28967 0x31ea68dc06f15b5) (w 0xe9463d4d1d8436 0x2a4055803c9a3f 0x344a01ec1250246 0x2a61a9835106ee))) (q (q (w 0xc12055c06104d9 0x441804d2181a2 0x2b925fac2bd17ea 0x348e26684d107ce) (w 0x33ca692c3d50b2d 0x9042e14cf3801a 0x79c17f4ac39586 0xc140f08d129a4f)) (q (w 0x2dfc3404d298602 0x27a45974b7f8a02 0x2082696c5531a57 0x17a44db8833162e) (w 0x1a7441b8a4b0bca 0xa3458b439d873a 0x320419d839c9043 0x20d21cec36f06da))))) (q (q (q (q (w 0x20824dbc8390b56 0xabc1794d2f8436 0x322c6468d109a63 0x122c31183429a67) (w 0x188e287850b01ee 0x73a69ac1f91331 0x23740e74d379226 0x17cc2f789249a73)) (q (w 0x42c07e880c9a77 0x74410782669a7b 0x12e02581469a7f 0x3506080810b0ff9) (w 0x1f2a6a1c0ff1009 0x73a6a2c16b02de 0x348c2864d4791fe 0x250a6a4c49915da))) (q (q (w 0x2fca1f4c3e907de 0x143456c83e916fa 0x3f46144d4b8932 0x353e2698bf29a9b) (w 0x2cda2ebc2190bad 0x26a259bcd0b0cd2 0x354624c8ca715c6 0x56e0ad800b02b1)) (q (w 0x17126a9c277072d 0x5b41ca4d558802 0x18345614d578622 0x10cc2f0460d8b86) (w 0x2ee63a48bb89ab3 0x50409e80450a85 0x9d40288a5e9ab7 0x191438287929abb)))) (q (q (q (w 0x22f2159c2cb0566 0x2742322cacb128a 0x17bc470470596ae 0x80c15149458bea) (w 0x23410282a29597 0xaf431942058122 0x357e2fb850296af 0x358612382410121)) (q (w 0x53a6b1c1db04d5 0x148c39a4d6580a2 0x2a8e55185ce9acf 0x1cda58ec3651639) (w 0x2d126b4c5250a46 0x14946b34b4589b2 0x7ac06283049acf 0x35b630d866a9ad7))) (q (q (w 0x2e3a6b7c1ef0369 0x16a40f84d7183d2 0x164c66a8cf48b53 0xc5418686ae9ae7) (w 0x33d40078cd49aeb 0x35de4f281e70b32 0x2dca6bcc3f71721 0x122c30f4b738226)) (q (w 0x35f60318a469af7 0x6d26bfc96f1765 0x14642aa4d818dde 0x361663b86209b07) (w 0x9aa6c3c06f0445 0x362e0378d8983ca 0x1a8a6c4ccf31b11 0x1b945e94d8d820e)))))) (q (q (q (q (w 0x363e1ff85c497a7 0x12443124d918ba2 0x35562e88d548923 0x2dfe3d48a4316fd) (w 0x27326c1c4631b05 0xf643964d9383a2 0x106401584ad012e 0x5342a985550d02)) (q (w 0x1e9c0928123029e 0x1c4436986b313ea 0x3f4293833f0e2e 0x14645e8402b86c6) (w 0x1c07544198216 0x19226cac2dd05c6 0x1bbc35346498946 0x330e661898a9b2f))) (q (q (w 0x366638f87111581 0xbc26cdc3ff0891 0x36320e9c31503a6 0x2f43514d8d8206) (w 0x1a9c39581ba9b3b 0x188432486249b3f 0x1cac324c7930376 0x18826d0c6a70d5e)) (q (w 0x1d8c0e081bb0c7a 0x369602b86aa9b47 0x1a9a324c7650c91 0x42c5bf4da79b3a) (w 0x2dfe0858a230a32 0x36a611b82410b89 0xb1a23dc47b08fd 0x11fe1a0833d0142)))) (q (q (q (w 0x2426d5c0b712cd 0x32f461240918086 0x259c3bf833e9b5b 0xe5c38f89570e22) (w 0x8245c5477f8216 0x198c25386469717 0x2bc0a04daf8cbe 0x36ce0ec866a9b63)) (q (w 0x36d640d8639103d 0x29963428a651249 0x36de49885ed11c9 0xad26dcc3131005) (w 0x146447c47038e06 0x19e43304dbb9282 0x1c7c3cb83950cf3 0x36fe00380f09b7b))) (q (q (w 0x432556c2751559 0x9aa086c0010d9e 0x9ac0f146cf80de 0x1340e8824f1b83) (w 0x284381424f84de 0x1bc65a40a18372 0xc3c13f83988373 0x20dc2d5899c8e07)) (q (w 0x14643404dc39496 0x17662ec85c49b8b 0x24d26e3c3691015 0x17c42f6892d0ad6) (w 0x294c2d58a509b93 0xb57 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1787965338231652362),(17,7969898751338826875028),(21,20771215915279992755492794126762762269),(30,3166841946425577600608726120165309177573613585),(37,544755279439118145865691332752),(42,927828394320977935),(46,193138595101796551330933891082),(72,62870636653085369849487502),(80,34456821090472030252523530),(84,68915671624569631903293594),(85,96218677297297),(124,14564114486),(125,37781330205425513064038426),(134,222849156487367541195838472202),(157,14832607381),(169,12215115830),(171,720663361889706126),(173,10738720922),(203,10738720910),(218,1324114368627277863),(220,127007485984943),(221,194620672491619),(224,14905419600110310195234),(233,11437526291494759424041),(235,1621353595046060072),(241,1425454),(248,1044962122311000233),(253,1094495120471482569),(258,4868293345967603203088656224075916),(264,10994736874783114616842),(265,10994736881380184383498),(273,1053944579131490446),(289,66498447071048940483936400),(295,3288653839),(306,792729752825061391),(316,309517654212968340240143351840),(322,2271877479334687806636249575604240),(345,36272091640008663909163026),(346,11289920815357093109778),(355,282280554205729115229634494482),(358,14020088509751536091179),(359,114859759342597481028821024),(361,517249969341432039186687935647780430217282),(368,1135043461982617785),(380,102266997989527),(396,11806208973589042167833),(401,1022423230701822124),(437,12214255646),(462,869298644481982494),(465,869296443579613326),(472,1040455222873432206),(473,1715924790516842528),(474,14794739153262386675778),(484,132505044328590),(498,8412701699742960402574),(500,133606300934345),(502,1117024664621293736),(508,131953610022966),(509,12175328513094859710474),(524,309514329630138465305336471574),(544,309521584070535900715876286496),(547,8892357580805170086086),(556,8265069165717538734161),(557,309521584070535900715809177632),(559,936862535235526815),(565,1026944424327389391),(567,118761350357193),(571,16926990841650492131713038),(573,1085492868750647441),(575,52174511276858908223245567086349860904),(578,1080987069898670224),(579,8265100726655300206736),(584,916177787546131378790954582034),(590,1085463728873414798),(591,13892264017),(601,7859263338288086687922),(605,74961665934843113161072789),(633,1026944424662892697),(634,1085496714558021774),(635,29319698112917294823981078),(643,133055739748507),(664,9335079442422691332250),(666,9335079442422691348680),(671,1139536064882999453),(672,1026942225236975816),(674,1135030266232520860),(675,12987016787981636993041),(679,1121529913650503881),(680,8634058125027915120782),(684,96768768655505),(692,12282306713),(694,15705358563),(695,16242229475),(696,16242262243),(697,136355885244595),(710,1589821252104241226),(718,36574175471427282584936465),(721,13282160193960348811304),(722,29319845736440270149992480),(724,1085494518957334697),(725,133604488495134),(727,1117024664621465750),(728,1117020816129196200),(729,1117024664621220008),(734,8670987648019868377263),(741,1058449279075868826),(742,13429734148749316948012),(743,1058466322915647630),(747,1139539913509134509),(748,1058458625931321514),(749,8892375592454766067885),(750,1135039063399416012),(751,1135039063399415980),(752,1135039063399170220),(763,1562782060006162458),(771,8671010157771131052174),(774,1135036313881682090),(785,544759813427198308464242081834),(789,3579064710499651502097),(797,13872496542212319518776),(802,8855301942176215605295),(803,13724936101522781667380),(804,8276139231400080858977336694308914),(805,1013423729169260689),(806,1121529911972421813),(808,1139544311555645621),(809,5829855740962542395422),(810,1117027414004367540),(811,1135043461982617780),(812,14020088508101262188604),(818,1139545412208287850),(821,8929061902373466046630),(824,1121505171148685462),(825,131957033476281),(828,113643639274780257918885944),(834,16108011627),(849,1751936541212688394),(850,114363102060686),(851,14315123789751604543522),(852,2312442300355490579888528234397714),(853,1823994135250616330),(854,1842008533760098314),(855,15089887040847405711394),(856,126456051654710),(857,3514655),(858,3547451),(859,37782916774058281973399612),(861,9298167905236373741599),(862,3481873),(863,3547409),(866,3350805),(868,3449113),(869,3514649),(870,3547417),(871,113811266068646),(872,3416349),(873,3514653),(874,3547421),(875,1026937277300465809),(879,9150593972441799458873),(880,3547423),(881,14497218767),(882,14647165183078376472610),(883,14794739135668052885538),(884,819754099772031030),(885,14610325767817192390702),(886,133606032556210),(887,3186983),(891,3350827),(892,3383599),(893,14942272563556993196059),(894,123616834470152191827386402),(895,3186995),(896,14315123807345938333762),(897,11806208971389213605905),(898,309517654212968340240143417392),(899,3383607),(901,3449143),(903,3547447),(904,3383611),(905,3416379),(908,13872496542762679066649),(909,114363102445743),(910,932333094467453073),(916,3547457),(917,3187043),(918,247613398103517356855681761290),(919,14905473672996545216558),(920,14647165200672710262850),(921,15053047625586221629486),(922,14942313105852063088706),(923,15052993570294320398402),(924,3187019),(925,2711851),(927,3187027),(929,37783211944482009621430304),(931,2842945),(932,2842911),(933,3039579),(934,3514715),(937,131951998918686),(941,1117024664621359281),(942,4464548965583463874585),(944,11585118278274758623261),(947,1085496717980852429),(948,111838108835827811588194388),(949,111611974123661),(952,3383659),(953,1121523315976560841),(954,1058459725644046478),(955,127008761258150),(957,1418702609883955260),(958,11806208973589243494429),(959,3732416480631746550397719739105311),(960,126457663111222),(961,2454431560583041301546289728946210),(962,1053945129088696474),(963,309521584107551004197323767858),(964,3416435),(965,3449203),(970,8264961087019103297561),(973,113812742193233),(974,14497234967),(977,13318999627365622546498),(978,133605831188693),(980,3416445),(981,9298276039463032750258),(985,3383667),(990,12765561280206010277917),(1007,614091710584585833374241325254),(1040,1040437628540108969),(1055,1720409),(1069,74962256293719262833090758),(1072,8375664079363223412878),(1073,10671571086),(1074,1058472920723611790),(1075,113647550331341190040584248),(1076,13960339545),(1077,131953609793590),(1078,127008761307319),(1079,126456051449903),(1081,14497210518),(1082,15089733922307694649371),(1185,133605361385670),(1186,15705161775),(1187,15436726385),(1188,126453434687504),(1189,125359158403281),(1190,29319845686869884500393998),(1191,113813011112078),(1192,15503917209),(1193,15975290227836303171598),(1194,16108011694),(1195,3383583),(1196,2629919),(1197,1445673074652561430),(1198,131951999377438),(1199,9150621011629736509529),(1200,37782510927659966457446429),(1201,1292568831210160160),(1202,9150666047626010296409),(1203,10551947470165694996502),(1204,5801383230797183359292692140400662),(1205,1026944424931295389),(1206,122105197422654854925770786),(1207,1058459725644292241),(1208,1589806406348177440),(1209,1292568830941724704),(1210,3088695),(1211,851283146058317978),(1212,3449209),(1213,36573843362462369216593952),(1214,131956832067727),(1215,8264979067335235330075),(1216,9150593986187708997784),(1217,8855473062466563088465),(1218,1094503917638443206),(1219,14497136783),(1220,14497136807),(1221,10551947470165694996494),(1222,131956832206944),(1223,125358889861273),(1224,8855148803293056737310),(1225,3088737),(1226,127558852665510),(1227,36574286124865180886564896),(1228,2028448957264014187371642338213922),(1229,7674741838959682371724),(1230,126454441320478),(1231,36574286084320138245832736),(1232,1058466873409683663),(1233,8486484160886587252763),(1234,127007687565335),(1235,129758144512043),(1236,1058448728514674830),(1237,133605428519114),(1238,1026940026280878283),(1239,8412692695292820635790),(1240,1094478076094898346),(1241,11806425149669892284448),(1242,8855139778499468304443),(1243,1040418382992457758),(1244,2271899778577775247328590166507564),(1245,12987016787981636935697),(1246,126456723021888),(1247,86441775180659589822799886),(1248,1008911880251637793),(1249,127558852591791),(1250,128656686366774),(1251,131953609588783),(1252,103916332564659),(1253,100615985512590),(1254,11437526296992653131814),(1255,133605831123094),(1256,11806479192865622130736),(1257,14027399318),(1258,8523422703179470684310),(1259,10551974489564368805902),(1260,102266998014131),(1261,2629947),(1262,309514328670813196232205615135),(1263,1013416029701980302),(1264,7490080713748104462364),(1265,2028478672963555933725056765018140),(1266,1044962122311065775),(1267,19647258394216945615552526),(1268,3121505),(1269,106113543651481),(1270,87971601784974),(1271,932341340871843994),(1272,1094503917571219669),(1273,299616551934913576221182001177),(1274,3514721),(1275,2892097),(1276,1445708812874547232),(1277,1896046233139855382),(1278,1292586425543950368),(1279,3121473),(1280,309521584070549411513952895005),(1281,3383643),(1282,7121294492848293650486),(1283,2842939),(1284,2580767),(1285,87421711761561),(1286,37782916774058281436413978),(1287,29319845686888028321480733),(1288,127007553347786),(1289,113261911916591),(1290,8264857495984155508782),(1291,932356186829086879),(1292,8301989711202151415872),(1293,36574286156372784414244886),(1294,36574286084320138514333728),(1295,2629943),(1296,19647073926779507122053142),(1297,1414228693312036890),(1298,1292563883072208918),(1299,2547999),(1300,1040432131183337622),(1301,932341340804694166),(1302,932341891634380959),(1303,1135006073687965820),(1304,131955221053470),(1305,32947139645564276338475018),(1306,113262583488576),(1307,131955221332032),(1308,16309330098),(1309,29319845722916825407553568),(1310,1062978718233223343),(1311,2580791),(1312,1094504467595583658),(1313,3416411),(1314,1094503917571162290),(1315,127007553347726),(1316,1085494517078286505),(1317,131957100101662),(1318,1044962120432017583),(1319,1040432130981970062),(1320,126457662914590),(1321,128656686170142),(1322,1134992872366907451),(1323,8929061886975671803965),(1324,127558852665527),(1325,113262583087151),(1326,113262583988288),(1327,19647110820264355939139598),(1328,66196252509633430609363084),(1329,16309330130),(1330,16108044518),(1331,72543814295617704243101838),(1332,16108044462),(1333,128657893621807),(1334,1135030266030686301),(1335,1135039063399211180),(1336,1080987070167130256),(1337,11806208971939372072977),(1338,129206173147179),(1339,3039553),(1340,102816485294234),(1341,1116998273120780461),(1342,932336392398291080),(1343,37783211921949166198521888),(1344,133055538471123),(1345,3039543),(1346,65289669010057027776749704),(1347,102816753819802),(1348,37783396492999085485949016),(1349,19647258443769736931311642),(1350,1094477526070509718),(1351,247607957051759260403119570954),(1352,87421510336535),(1353,9298275992726473170974),(1354,9150639008432972570679),(1355,13651153631026661179442),(1356,571996609764109550677930729494),(1357,1116976274834137143),(1358,1445688469694529562),(1359,19647258443769736394440730),(1360,129207314809039),(1361,581898014827530504505419604123),(1362,1085492868750647503),(1363,3121467),(1364,113810192195734),(1365,1058466322848465038),(1366,96718529974000387191210001),(1367,1589837195895308344),(1368,1139543212648317098),(1369,96216797241383),(1370,1058448728581857422),(1371,932342440987377806),(1372,7084261359569871495198),(1373,13651108582383788974135),(1374,103915594293390),(1375,96218677321870),(1376,11585073225236054728730),(1377,9298240006267967250602),(1378,9298086821201158496334),(1379,11806479223652350337056),(1380,1080959577744744497),(1381,8855301948225745174700),(1382,309514329630174497402702397472),(1383,9150449786876590481433),(1384,8412728722990328021142),(1385,118761148981398),(1386,123708951306390),(1387,114363102445735),(1388,133605361270938),(1389,127007486197902),(1390,1026944424931451080),(1391,1058469622188753101),(1392,7084252354570109820987),(1393,1720487),(1394,1026942225639637192),(1395,936862535503962271),(1396,132505044336841),(1397,14094508182),(1398,120410617782426),(1399,8855301946026721869968),(1400,123709353934998),(1401,125359426838732),(1402,14094557334),(1403,8892398110452433166478),(1404,1094477526070542490),(1405,8412701696994047139994),(1406,133605361385622),(1407,125358017396889),(1408,118757994520726),(1409,1058466322915647686),(1410,29319845722898681519357974),(1411,1094498968359362743),(1412,133056142303399),(1413,27808651491856696322809878),(1414,309504657042854804172140847118),(1415,136904298872982),(1416,16926990841650492131688462),(1417,11806479192865420607517),(1418,986391685037965471),(1419,1040428282691272873),(1420,869296444452053046),(1421,29319698112917294823981070),(1422,123617277192009961460531234),(1423,10551803340134145040406),(1424,8412665670396320243912),(1425,936845490254913676),(1426,127007687565462),(1427,12765709902292852490266),(1428,29319845736440270149648410),(1429,35063091961364546388115530),(1430,4612172457219889520669),(1431,14020088512500852293692),(1432,1139539913509396685),(1433,716156463458951310),(1434,13651153631026661310546),(1435,9298253512116429856951),(1436,123708346933398),(1437,113808983597131),(1438,2271899778577775247328590166507581),(1439,102815746965565),(1440,15571149026),(1441,1085494518957400233),(1442,12987052816778052313120),(1443,123707272585270),(1444,1873550777474809888),(1445,4612122915974116933661),(1446,5829873742162616893457),(1447,127007485771859),(1448,2271889873848535090615370251567138),(1449,6789122479188201341073),(1450,1697892797673570336),(1451,1099011913835569335),(1452,1085497266527871025),(1453,1135043461982617789),(1454,87421510402081),(1455,127008090243279),(1456,1855551773738893404),(1457,8707921672962785788108),(1458,1769682),(1459,13960339658),(1460,36574286124867380446691360),(1461,9150404751430072582169),(1462,1058460275534569670),(1463,36573843362462369485094944),(1464,10551893412126692425745),(1465,8670960626971927077021),(1466,14832804050),(1467,13356171447),(1468,262473514573395310948597170186),(1469,14094090329),(1470,1026942225639629000),(1471,8458542304514273450104985848602655),(1472,13960339601),(1473,7674566194725924225164),(1474,1058448728716075162),(1475,2515308503280075497729613917339700),(1476,824256049930616982),(1477,1040455771153162409),(1478,940939013525403965817992208413),(1479,127008761307302),(1480,12765561280205473407007),(1481,74961665912330613857763511),(1482,9298276039463033012434),(1483,9298023808193931870364),(1484,132506923425997),(1485,8634116677870720508108),(1486,87971601760401),(1487,10738720913),(1488,309514329630138468605683433504),(1489,73450951463264434129682638),(1490,120410079993883),(1491,15436619950),(1492,1418702609883824188),(1493,37783211921949165929889821),(1494,15503868054),(1495,1085481323207401670),(1496,9298240006267967611082),(1497,76171182131347190535807180),(1498,1094503917571096746),(1499,14496743507),(1500,10588994098295986184221),(1501,544757697290793403921059741836),(1502,14094090383),(1503,1058470170803519662),(1504,15503917206),(1505,1089973926376063130),(1506,118761349963929),(1507,1666456664415027250),(1508,869290946491195534),(1509,11806353092076122865689),(1510,1090000867968205002),(1511,1089990971088339142),(1512,29319845686869884500394006),(1513,2271899778577775211286597128749090),(1514,132506655146185),(1515,1769555),(1516,133055537922191),(1517,14020088505352482938909),(1518,777500098112323837167787278395),(1519,1094504467595583690),(1520,125358218330254),(1521,1089998118048170185),(1522,8412701700842472407194),(1523,1094498968359354550),(1524,7121294485151041167390),(1525,133605831155925),(1526,8634058125027579388063),(1527,139104530219221),(1528,127558852616358),(1529,16309248216),(1530,133603213639863),(1531,1085496717980950733),(1532,62871706699349633019265160),(1533,15503868087),(1534,1026942225773822109),(1535,2150183021712667094620374800023562),(1536,15503917215),(1537,1121523315372507302),(1538,37782916796576829731733536),(1539,37782916796570231252451357),(1540,1089973376687325334),(1541,1089998115900416159),(1542,1040456872140914830),(1543,125358218535071),(1544,72544072581565431730536590),(1545,136904500256972),(1546,133605831172274),(1547,133605831172277),(1548,15503917239),(1549,11806479192865622130720),(1550,11806479192865622065184),(1551,8929070911221921120426),(1552,1094498968963334326),(1553,75264229494205337832972438),(1554,1040432681274695830),(1555,8966176069101918019757),(1556,10551785325185745502233),(1557,596754805312387332284288794768),(1558,1094478076094898330),(1559,53199119357155448965939336),(1560,1121529362753642697),(1561,127558852821199),(1562,11806208973588706598929),(1563,14295883926),(1564,1058466323519676623),(1565,127007553347743),(1566,1040450824424702118),(1567,931027628072796158036596424736),(1568,1040456872476901575),(1569,1058470171944542378),(1570,129204025663563),(1571,72543814313632103021019278),(1572,11437499272096421175334),(1573,1044961022799634534),(1574,15369625702),(1575,1026940026213752974),(1576,15638012054),(1577,76171182131347188388020378),(1578,15503999119),(1579,8929305058264664907793),(1580,96718677547955175890878481),(1581,101167352111263),(1582,62871706577752443885592712),(1583,10671562897),(1584,7600896314770914394139),(1585,8855274911783164182555),(1586,12987070831177165439005),(1587,1085496717980573866),(1588,1346612574749343754),(1589,8929021365024385925136),(1590,1089970077414260850),(1591,1026926829993599151),(1592,837768498281513018),(1593,96218006151318),(1594,96218006151321),(1595,3039585),(1596,96768768688271),(1597,11812593834),(1598,102816149790893),(1599,8892344068353730928655),(1600,810742502202261534),(1601,864790096045736000),(1602,9298276039463032791218),(1603,1094503917571063974),(1604,1094503917638443174),(1605,102816753819818),(1606,101716571013289),(1607,12282380463),(1608,837765749569536142),(1609,842269349196808334),(1610,1080977166776803345),(1611,1135026963334570077),(1612,9150287705671201398812),(1613,9150566928848098377817),(1614,56524034363536096271450254),(1615,1053962723422486682),(1616,96217939001494),(1617,11745353882),(1618,309521584070576447957808644128),(1619,1720463),(1620,37782510941183411468107802),(1621,9298248997517256466510),(1622,11745362079),(1623,846779546430947477),(1624,1058470170803527855),(1625,8670811983991813693582),(1626,127005405601934),(1627,127008761053359),(1628,96768768680081),(1629,1026944424327389329),(1630,11812593815),(1631,1085496717980590253),(1632,65289410570967669760229521),(1633,708154901664426648692720926751),(1634,1117024664621359272),(1635,8043492053604476100638),(1636,1085496716705767622),(1637,1058472916629209118),(1638,1094503917571219657),(1639,76171477315281164491440278),(1640,132501755133982),(1641,1121524412602171542),(1642,128104850071694),(1643,9298167934925336166493),(1644,68916298818366239090573448),(1645,66498484158208914712928410),(1646,7121262966551994310710),(1647,1026944424931451097),(1648,69289822828910869351608530264234631194),(1649,1089973376687399062),(1650,68917073743777711762178193),(1651,91819959640206),(1652,8670996655768945770638),(1653,9298086833846011830353),(1654,7600761199081552486428),(1655,132504036835392),(1656,8671001163217602461900),(1657,12349530255),(1658,9150666051479267508390),(1659,936862535235526801),(1660,8707921672960638042284),(1661,114363102257303),(1662,114852565094406981989916701),(1663,1116991675178483832),(1664,1040432681274695839),(1665,8929093414924862767200),(1666,96768768655511),(1667,1058442681200779430),(1668,101167352135833),(1669,76171477315281164759933111),(1670,1026944424931434653),(1671,76171477310752275358351477),(1672,124806650757288),(1673,8412557571359201657000),(1674,9298249016208954138736),(1675,8929206002164486258781),(1676,8412728727938801459403),(1677,127007486197935),(1678,129205167063215),(1679,106114617524385),(1680,12349530278),(1681,1026942225169875094),(1682,15571148966),(1683,1040432681274720431),(1684,69823878640316744065187990),(1685,13023964332520536506428),(1686,309521584070576447957808676896),(1687,8671010152272834715817),(1688,11437499272096421175318),(1689,8375664084311025746090),(1690,16617053857906804222971016431100248073),(1691,1053941280395296874),(1692,927840490828922958),(1693,15705358383),(1694,981870484633411611),(1695,96768767647783),(1696,711654509138894875),(1697,6862891406993494630427),(1698,1008885483583037465),(1699,1008905284121591904),(1700,1094500068474699926),(1701,1094502817858281626),(1702,10551803352778528759833),(1703,16309248089),(1704,1094503916765667503),(1705,11806425149670160719904),(1706,1085496717511073962),(1707,11806208974138932191257),(1708,1135039063398908045),(1709,41875225666782005104206695762565955729),(1710,19647110815760756311769105),(1711,27808651491857247890653210),(1712,8744693534779314937998),(1713,96768768680078),(1714,10551749296938616569873),(1715,122408351372412926619615298),(1716,123315045737123898500644930),(1717,127005942538393),(1718,6863017558368784269427),(1719,1324114368828653607),(1720,127008761307311),(1721,74962256293718159898493070),(1722,123617129618052973334986786),(1723,9150666051479267631279),(1724,12766061180315008196639),(1725,1666447868389384290),(1726,127007553347729),(1727,623994324019996184869332181137),(1728,1751956333227474983),(1729,106390084321065885076029457),(1730,1589834447854518322),(1731,1053956124741853350),(1732,101167352119471),(1733,113811735838895),(1734,14351864159359312584731),(1735,1062978718568915114),(1736,1085496716705767594),(1737,11437733493362508881970),(1738,6973684503214724161686),(1739,10884029392041627942946),(1740,11843327642267988451354),(1741,1058460275534569614),(1742,117570471175457090184601610),(1743,262474119626695491017844785186),(1744,4125806661722910743014263376384913609589063714),(1745,549957784193497929607120731413282958934050),(1746,122406174417886809864421391),(1747,16616688722534411402086030355577626634),(1748,129206173704365),(1749,10552217703737335218207),(1750,1040432681274704047),(1751,931043344219167655751412285492),(1752,66497856869815823421882521),(1753,73146875104243433854066857),(1754,9298248970029465772060),(1755,133056612122738),(1756,6715317470896962609180),(1757,9298276025712023183453),(1758,1020100375767547252664519032864),(1759,7969822193993452273812),(1760,96768164479022),(1761,133606770196510),(1762,14020088509750865256508),(1763,7600761188634916823101),(1764,1135040711994867791)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2573165,get4 s2573165 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2573165 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x26a2055c21b0155 0x1bc1364dcb83a2 0x373e2f188f49b9b 0x37462f685e311c5) (w 0x32543e384550fa5 0x17d42f988de992b 0x2c1607f8b049ba7 0x235a2d6c5ad0b2d)) (q (w 0x154c2ab851908ae 0x375e14482689bab 0x2dae54d8b6b0fc1 0x2b3e54d8acf0fc9) (w 0x9aa6ecc5ed0fe5 0x17546c74ddb83b2 0xa6c14f81ce9b1f 0x2c1628d8b04853f))) (q (q (w 0x37762fa85e911c5 0x377e3ec85190f91 0x24ea663ccc71079 0x23326f0c81906d2) (w 0x9341cb4de38bda 0x255c389871f0682 0x26dc4194de58db2 0x19ae0f0866a936f)) (q (w 0x262c129825701f5 0x37961ae810b1bca 0x7e635181f90d4d 0x19f434084171679) (w 0x24614d8090967b 0x27ee36d825113f5 0x37826f3c0430285 0x35a24d9c3951366)))) (q (q (q (w 0xb6c0e74de1963a 0x25542b58a6885b7 0x37ae08588769bd3 0x4fa6f6c045027d) (w 0x35a2299c5330162 0xde46134def90ea 0x8642e98248984f 0x10c404642498086)) (q (w 0x6040c487b68863 0x37c615d834e8ba7 0x239a6dccdb91039 0x33fa6f9c87d0626) (w 0x3d26fac6e90626 0x233c4cc4df78162 0x23ca4ccc851122a 0x201a6fcc9350a32))) (q (q (w 0x8dc0e74dfb82d2 0x37fe0b488049bfb 0x1eda700c0fd029d 0x20f2701c16902e6) (w 0x262c41e46bb8d76 0x2d343dc4e059156 0x16c4124b4d9c06 0x5944074e03912e)) (q (w 0x1fd40c388bc9c0f 0x5d40b787e49c13 0x5d40c387dc9c17 0x5bc0b487da9c1b) (w 0x1f740bd87fc9c1f 0x245c0e74e0f9c1e 0x1fa426e88e69c23 0x385647781ce9c27))))) (q (q (q (q (w 0x1ed270bc4dd1151 0x384c22b87d709ba 0x250270cc5530aaa 0x1f8a70dc7fb09ba) (w 0x149c4744e179c2e 0x14646754e1d9016 0x206270fc5570aa6 0x386a710c93b0a4e)) (q (w 0x3842711ce190a32 0x387a150c2990542 0x6143ee4e239c46 0x5bc3da4e2582e6) (w 0x33fa712ce250f72 0xa641d34e278d32 0xdf463641a5834a 0xdfc1be8e149c53))) (q (q (w 0x38ae0058a8c9c2b 0x3772716cbeb1729 0x326c6ea4e2f8d3a 0x38647118ddf11f6) (w 0x381670288fa9bab 0x23ea0d2c37f0349 0x133a70cc8ab0216 0x31343168e3190b6)) (q (w 0x38ce2c18b25079e 0x30dc4c489810895 0xc1434c83d119e6 0x38bc069854b01a2) (w 0x38de21485429c6b 0x2f8271cc24b14d1 0x333c2bd8e3b801a 0x38cc4aa4ccf860e)))) (q (q (q (w 0x34434e832d199e 0xcb61258e2f1c6a 0x13e2667c06317c1 0x1a745344e33877a) (w 0x239422b87d49c6b 0xf3c6268e309c7b 0x38fe1f6844a9c63 0x38c2720c01119e9)) (q (w 0x7143354e318b06 0x390e0f583048cd7 0x126a722c57d0b21 0x15c425789811606) (w 0xf3c7188b25099e 0x152c34c8e2f01a2 0x255434e832d01a6 0x2552196c24b0d3a))) (q (q (w 0xf3c26749818496 0x39262f489389c8f 0x16c701810b11ad 0x26ba701c151029a) (w 0x1a4c1964e4b879e 0x39362fa882a865b 0x20ca4aec69d12b9 0x17a43fa4e4f8be6)) (q (w 0x2262196c32d0d3a 0xfdc5084e5181fe 0x149c1b18d2c9ca7 0x395e34e87f49cab) (w 0x2efa5d3c24b174d 0x17bc41a4bbf8806 0x396e34e88369cb3 0x397658f89671019)))))) (q (q (q (q (q (w 0x164a72fc4031421 0x35aa730c1e1040e 0x73a195c32d0656 0x6841d3432d9026) (w 0xcac5d34e6386e2 0x1edc23188188657 0x390e0678e42974f 0x177c2ee842b1ac1)) (q (w 0x177e24c8ca68bbb 0x1912123c2471ab1 0x15f46a546458496 0xa8614e82a09a97) (w 0x9226acc90f18dd 0x15dc4dc42498536 0x26e62bb8bd28537 0xaa5e9c1711ab9))) (q (q (w 0x5dc01e402b82d2 0x18be2b5862e807b 0x9226b0c19513d9 0xd74382424986ee) (w 0x2c160b48b048e0b 0x121a4b0c18112c1 0x146c3db44878772 0x8ec0e74e658f92)) (q (w 0x399e115833c8477 0x23c2734c37d074d 0x33d2735c8150202 0x17c44714e6d83ce) (w 0x24a2737c947124e 0x24b2738c9310bd6 0x2362739c9350bd6 0x23a273ac9010be2)))) (q (q (q (w 0x17947084e778be2 0x1f2c703882e9c23 0x14642a94b4d969a 0x228c2f588a09c0f) (w 0x20542f588169cf3 0x23c42f588f29cf7 0x39fe02887d09cfb 0x23c2740c163101d)) (q (w 0x32644074e838a32 0x2b7c5798b649d0b 0x7146d94adf8932 0x3a1e28c8a889b67) (w 0x2e3c71882011c81 0x3f419f42019866 0x2362720c3631c63 0x134c5db4e898bce))) (q (q (w 0x33f62908cfc976f 0x24b2745c5ed11bd 0x267441b4e779cee 0x22942f288a0933b) (w 0x3a3e107833c9d1b 0xcac748c5e91209 0xcae0f1869f0d3a 0xe9a749c1730a8d)) (q (w 0x8540e74e95853a 0x3a6668e8a649d2f 0x2994306825d1a41 0xcac34e86930ade) (w 0xae47088d588c1b 0x1834647828d050e 0x24aa306c32b0d3a 0x36226acc9390bca))))) (q (q (q (q (w 0x3092306c32b0c1a 0x18341958e1181a2 0x9ac0378e6e8c1b 0x1a7419583a103ca) (w 0x18b45fd4e9b8c1a 0x85c2b88cbd060e 0xe840f382670646 0xca41958e9b1cda)) (q (w 0x209a191c69d0c1a 0x1f0a194ce0b1c1a 0x194599432b830a 0x14641d98dc48743) (w 0x1836087815a8767 0x209a195c32b0fc9 0x128c5bc4b339bf6 0x18ca251c5030a02))) (q (q (w 0x25e461f4dfb892a 0x30fe3af87590e52 0x155c302860112f5 0x5d43fe497b987e) (w 0x20aa599cb330302 0x143261fc8af02ea 0x5d44194e9b8a72 0xb640a24e9d9172)) (q (w 0x1e76269879c828b 0x22ea74fc5eb1069 0x230a750c8b90bd6 0x1a3c49f4ea38d1e) (w 0x3a9e6e981e29d4b 0x2282652c5191949 0x17cc4964ea98be6 0x22842f888969d57)))) (q (q (q (w 0xa440ec82669d5b 0x3abe2f981e283b3 0x34b2758c5f31171 0x3a2c4924d2d86ba) (w 0x39cc1b48e7a9d17 0x17ac2f888e09d67 0x3a7c4194e8b9d16 0x6240c387b49d3f)) (q (w 0x3ade3d285429d6b 0x174c403817f0f85 0x174e23a844a82ff 0x3ae647385f11255) (w 0x3aee389835d16fd 0x2c0a75ec5eb1265 0x30d275fc40317ca 0xb7417e4a9d953a))) (q (q (w 0x3b0e6858bf49d83 0x1fa2762c1e51b0d 0x157c2254ec782da 0xc0c69482c29d93) (w 0x16cc33981c50386 0x126c57a42c38afa 0x193c6fd4303986e 0x11ac24a8ad08c9f)) (q (w 0x12d40764ad188ca 0x216e722885a9bf7 0x19aa722c49308d5 0x29dc30f466b9716) (w 0x2e2e07b8ac094ef 0x2eb2765c3ff15e5 0x247c1e14ecd816e 0x2ec2273c4e909ce))))))) (q (q (q (q (q (q (w 0x3b3e3d28b950a82 0x2aa2768c0c30741 0x31044a14ed3817e 0x3b560e88c489883) (w 0x245a76bc0cd1601 0x245c1e14ed98d36 0x3b76036815e9db7 0xb7c05a4edf819a)) (q (w 0x170205ac0ed01e6 0x2b3c43c4ee18856 0x3a3e1548e8e9dc7 0x3b966e885e7125d) (w 0x1eda4c3c00f130d 0x1c12773c17102ce 0x42c28047058506 0x3bae02987d89dd3))) (q (q (w 0x1fcc776c35d0eb9 0x3bbe48188bb1266 0x20ba243c4871c6d 0x351671287ed1a8a) (w 0x22ea61fcc3f11b1 0x22c2712c90302ea 0x3bb43f54e3782ea 0x3bc647588f91162)) (q (w 0x236445781890f8d 0x38de71b882c9de7 0x201c3f28163104d 0x3bd60b687da82c7) (w 0x15ac21787a50a91 0x1ca460d45499746 0x355c05d895a9def 0x33c62bd8cf09df3)))) (q (q (q (w 0x3bee1db83b90a85 0x1fa40c580c31601 0xd7434a88e70eba 0x151428988d9115e) (w 0x62c63a4b018d36 0x3bba77fc5451dfb 0x1a6c2898eff0bda 0x78a580c6951602)) (q (w 0x2c065808eef928a 0x3ad43f681830f95 0x3c062f688ba9d6b 0x108c2e0862d191d) (w 0x13342588543085e 0x388c73a4f03819e 0x1c9c21789f51746 0x2dac2588c1b0a86))) (q (q (w 0x3bfc7788f0316ca 0x10bc5d18ea70a26 0x388e5b284b10a86 0x1a54711818d1dad) (w 0x388e580869b0a8a 0x388e71181611dad 0x2e8c76bc5f11171 0x2d942588543085e)) (q (w 0x1a6c5808e23115e 0x17b44744b018d3a 0x10bc6e485c09c47 0x2d9425885410a86) (w 0x1a6c77d8e23126a 0x150658088e91246 0x235a491cf01115d 0x306a580c8f30bda))))) (q (q (q (q (w 0x37cc75d8dc98e42 0x1b645b84e2391b2 0x17b448187d11d76 0x38dc4754ef18216) (w 0x3aec1898dc89c6f 0x17b448188891266 0x83c54f4dc99c46 0x36b40f3830904ce)) (q (w 0x25140f18e8b1b92 0x3ada54fc10b06ba 0x37265d1856b085e 0x12f435a8a230c65) (w 0x1a0c2a187b10962 0x12f628985c9085e 0x288e22b89fd16e1 0x23c2711ced7115d))) (q (q (w 0x3ba275bc8d70be2 0x23622fbc10b0bee 0x307477887211d76 0x78c54f826f052e) (w 0x17b47124a9f928a 0x16ac4918a9f187e 0x83c21185c4953f 0xd742fb8543097a)) (q (w 0x2d94711848b0962 0x16ac0858a9f1b92 0x1a5434d85410a26 0x23cc6e488f0897b) (w 0x12f446b85ed0be2 0x24d225ec69d0d36 0x24b22a0c8e90bda 0x17de2a08dc90be2)))) (q (q (q (w 0x12f625e88e90d36 0x38966e88ee511c1 0xfdc35b4ed7897a 0x1e945ca8bb10916) (w 0x39bc5d1856b0b92 0x22bc1ae87a58a26 0x179c1ae88bc9763 0x3b5c25e8bb10f4a)) (q (w 0x2ec66e48e6e8f4b 0x3bc60e6857b0f55 0xbd23d2c69f0f49 0x2ec277fc31503aa) (w 0x1e9625e8ed70f4a 0x2ec647a85e711ad 0x25aa3d2c7a5097a 0x153c2a48dc90afe))) (q (q (w 0x39bc3d28ed71746 0x1c4c5bf454f897a 0x2e0a5bfc6d90f4b 0x179c4744b83930e) (w 0x12f42a78ed79276 0x153e2f3893a897b 0x12f277ac1671de9 0x3bf40f1455b8ab6)) (q (w 0x23842f78a9f953e 0x17d454f4f018d42 0x37242a286a11e02 0x156c77d84b709f2) (w 0x156c6e48b01097a 0x2a7c34a8e24953f 0x78a54fc55b1b92 0x3c060c58dd318ea)))))) (q (q (q (q (q (w 0x30fc5a4cebb1691 0x23644578f011056 0xc1c53d4ebb8a26 0xc006821d01d6) (w 0x4bc5de862d00d6 0x17042e2815902ba 0x13e419d80c30316 0x3a745a4412f896e)) (q (w 0x388c2f88e7514a2 0x134c2898ebb025e 0x12dc27c8423085e 0x3bec2a28e8b1d6e) (w 0x156c25e84b70a86 0x1a54737412f953e 0x3892097c12f153e 0x39ba25ec12f0d3a))) (q (q (w 0x12f46e48a9f8d3a 0x23a2097c55b025e 0x4be2ad812f0bee 0x2d0225ec3cd15fd) (w 0x4ba2adc57b0afa 0x20ba2fbce250d1e 0x2ccc459880f02ce 0x23642f6890295ff)) (q (w 0x2d0614b826a9667 0x2e8a512ca250299 0x1a3c7374b498d12 0x4bc2fb8b49177b) (w 0x3ad419588b2825f 0x17de4c487768657 0x244a3bbc56b0796 0x22f25a4c8dd0bda)))) (q (q (q (w 0x3a2448249b5936a 0x3aee52681e29d13 0x1512780cb6b0731 0x5e43fe4f038d36) (w 0x58e0b18ef50fba 0x38920bccdc711d1 0x1a6c7374dc79e06 0x15146e385491deb)) (q (w 0x15264de88bc8a8b 0x26f644b85ed1145 0x13e26e3c5f503c5 0x300477d84b70d2a) (w 0x3bee2a2869b0316 0x6c274bc2bb1d2d 0x32f45e04f0392a2 0x1a6c78182971e0b))) (q (q (w 0x29240e74efb9df6 0xd3c10a82bb07aa 0x3bec7774f0386a2 0x4bc78189bc9df7) (w 0x150c1df8129026a 0x3bec2a2869b096e 0x4bc4de41299dde 0xd4474b834e826b)) (q (w 0xe641278150896f 0x1ca4370870f05ea 0x37543f4875f0176 0x37cc43e89511d2f) (w 0x54413d8da69df7 0x1ea416787030732 0x1d7c3ab87290dc2 0x14c51185550212))))) (q (q (q (q (w 0x1f44444831308ae 0x378c42789111266 0x2d643314a238bda 0x1d6439489790732) (w 0x263c70f842f0ebe 0x21f477d8e9709a6 0x2d2451188e71be6 0x144c49185ab1666)) (q (w 0x121c09481350c1a 0x323a243c5450d36 0x121c2a04a23857a 0x121e34a81351446) (w 0x34da2acc1e90ab1 0xa5c2ac4a238bda 0x2702243c4871693 0x4d430684871692))) (q (q (w 0x2c042a2869b0252 0x34454641299dde 0x282a243c1eb026b 0x4a4745460d821e) (w 0xf544e141298d3a 0x16b60ee85ac9417 0x2d661ea81e90b31 0x398a69bc10f1945)) (q (w 0x4a47124da7866a 0x1a6c6e48eac8253 0x22926f1c12f0252 0x225c6f18e1f8bce) (w 0x12c45ba412f825e 0x378e1378c7a96eb 0xd345b2862d0b79 0x18b45b24e978436)))) (q (q (q (w 0x3a5c0998c5306a6 0x14f434d8cf115e6 0x4ce094821b0a8a 0x10be21784231479) (w 0x4cc2178b750a85 0x1dda097c12f0252 0x15ac2ad8ecf1a1a 0x1514094869b1cde)) (q (w 0x37240978ea68267 0x1a5c0948133025f 0x4cc09781288267 0x1ff40be87b88253) (w 0x4ce6f18398825f 0x10be40c81811209 0x150e48481751075 0x151644081751045))) (q (q (w 0x1a243478ba31c49 0x4a43478e6f0252 0x22bc52f882a8253 0x4be773812e8d13) (w 0x24ca3bbccab11cd 0x1d825bac8e70bda 0x2cba5d1ccfd154e 0x2532553c33f154e)) (q (w 0x15524a6c43d0872 0x1b843aa814f0876 0x2534281874f1406 0xc241548a8a929b) (w 0x2a2e0f38c25060e 0xbee17d800b04d9 0x2282629c1011abd 0x1ef2655c81506c6)))))))) (q (q (q (q (q (q (q (w 0x290c28047bd940e 0x259c6a14cf18db2 0x14c0a84cfd829a 0x2ed610d8bb49a87) (w 0x2f626e4c3fd1421 0x1a5449b4bd98016 0x3a5e0c781969bc7 0x306a753c9f70aad)) (q (w 0x78a767c98b12b2 0xc241378ee79b5a 0x354e1cb8d53072a 0x53a777c69b126d) (w 0x30d607e8c3512b2 0x1552439c0d110e5 0x2a277dc4510a2e 0x80c6d940a98226))) (q (q (w 0x3c0e14b87d49b67 0x28e25080a30e59 0x128625580990e59 0xc84396c6951279) (w 0x3c2618f872c9e0f 0x1a3449e4f0b8732 0x3c3e28c8ea49e1b 0x3032753cea714e5)) (q (w 0x2640a64f11809a 0x1f5204cc0b901ae 0x61c3fb818918be 0x1fda789c1751072) (w 0x17c74b4f158186 0x6143ea8f13117e 0x3c5274bc0bf0fee 0x3a5e74b881b02f6)))) (q (q (q (w 0x31b278ac5e9126d 0x179c4724f178662 0x3c5e19a8f169e33 0x20e40b780c70fed) (w 0x274c1e14e979d2e 0x12fc07080950852 0xdfc0d28143027a 0x274e48d82990086)) (q (w 0xf0c49b84691e31 0x3cc04a83eb08f6 0x2bc636829d004a 0x274c78b891b0162) (w 0x4f40128e289e37 0x274c78b8f1b01d6 0x38a674a8c6c827b 0x3a5678b80af026e))) (q (q (w 0x940408e6918d9 0x3c5c09e8e9501d6 0x5a43ea881b13a6 0x5840ac883902e6) (w 0x4f674b8f13117e 0x4ac1d3808101d5 0x112478c40818262 0x51c03f808716fa)) (q (w 0x9c636837d074e 0x246c07580ef004a 0x9e78b869d126e 0x9c09680af1c51) (w 0x22a013cf170102 0x384072807f930e 0x3b44a580948103 0x4c407484cc8263))))) (q (q (q (q (w 0x69404081470a0e 0x9c14c804306fe 0x5a43ea881b1236 0x3c4c45f816102e6) (w 0x2392013c13d1d2e 0x1b443880818bea 0x24da09ec15d00d6 0x20e20d2c69d0bce)) (q (w 0x3a5c0b08027027a 0x20e45ce87d4804f 0x9c3fb816f030a 0x51a013c1611d2e) (w 0x1a7c483413d8106 0x42c47b4299804e 0x274e7698f188a0f 0x5c441c869b126e))) (q (q (w 0x9c48381610faa 0x274a5cec299117e 0x179449449d382c2 0x25ac22583c71c53) (w 0x39a601389071236 0x1a474ac5e910e1 0x59c40d855d1cd2 0xa6445f89d31072)) (q (w 0x3c640138907173a 0x157601389071dde 0x15924e9c3131119 0x241c2ae816109d6) (w 0x9140a3455d804e 0x3c625cec5e1048e 0x1a6c49b855d08e6 0x2522aec027120e)))) (q (q (q (w 0x20209fc13f01c6 0x20e463a88711da6 0x5842ae87d502e2 0x30ea2aec299117e) (w 0x1794472892908e6 0x1f5434d89370bce 0x1fdc0b688390306 0x241c14c88bf0aba)) (q (w 0xc946364027804e 0x157610d8abe8533 0x24da734c69d117d 0xf9c5814e978d1e) (w 0x4542874f1387d6 0x3c6e28c84fc9e2f 0xc1278ec5510899 0x3a8c45e4f1f83ca))) (q (q (w 0x1d263a485049e43 0x73a791c4230809 0x322c60f44f589ea 0x3c9e15788a49e4b) (w 0xd02794c0f71455 0x3b8a795c2350456 0x26a40f14ee396d6 0x42c3a4898a9e5b)) (q (w 0x397467e88989e5f 0x39762f5890299fb 0x3cc62e0842116c5 0x3be263ec28b18f9) (w 0x86c0994ef982da 0x3cd66f988ae9e67 0x10441fd873b0421 0x3ba428282270072)))))) (q (q (q (q (q (w 0x1ad43a68343067e 0x42c312878f0f1a 0x38942b58e6e844f 0x1cee10b8dd68823) (w 0x14426ebc0ff1851 0x6c0494f378806 0x14f46f64f3980c2 0x25ce4b9814e8a7b)) (q (w 0x37b60e281c90545 0x155279dc957029d 0xb243544f3d88c6 0x1aa628d85028593) (w 0x2ac279fc1e91b99 0x7dc5a84f418436 0x2dce5fe8b7296a3 0x140a7a1c0670895))) (q (q (w 0x31927a2c6830b6e 0x29d41a04f47955e 0x2f8253ac36317b6 0x2bea7a4c8b70196) (w 0x2fb27a5c40315d2 0xd6c54e4bed87a2 0x1aa608086a8953b 0x7d411682d1151d)) (q (w 0x3641cc809901ae 0x1174230870083eb 0xb4634c8322845b 0xe520fac1f50729) (w 0xd746af432392b6 0x22a4189889292b7 0x20345c888049abf 0x42c4524f4d8ffa)))) (q (q (q (w 0x382c4594f4f91ea 0x3d4620d89b89c17 0x1c4c3d482cd0679 0x2ee65dc8dd6859b) (w 0x35346ebca091c81 0xa4458b4f53855e 0x34c450f8c1a9eab 0x12261f584889eaf)) (q (w 0x3c427acc40115f5 0xc4c3964f11816e 0x246c05b8c0c9eb7 0x179455889369ebb) (w 0x3d7e494856f1ce2 0x33025fcc42117f1 0x9b40f14cc1833e 0x253e201894e9ec3))) (q (q (w 0x297a25ec3b70979 0x11da7b1c3110176 0x2b927b2c31102da 0xfc607580ef07e2) (w 0x1ce23d8aa500e5 0x572572c009099d 0x22409e4f6782c2 0x3da62aa88ea827b)) (q (w 0x3dae2c0857f0d15 0x99c7b6c28b039d 0x1fc27b7c2b703b2 0x3dc6419890102de) (w 0x20bc705c16d1c15 0x3712194c3290fda 0x20ba4ffc39713fe 0x11644824f73998e))))) (q (q (q (q (w 0x37740f14459992a 0x3dd610d85c2992b 0x112a68fc21b1a3d 0x2c7a7bbc44d0842) (w 0x66438e4dd79bae 0x3de600a8ad68e3b 0x3ba6774861d1b89 0x1c4c52187a9067e)) (q (w 0x14644c5810b0db2 0x323c75788de9ef7 0x2402243c2bd090e 0x4c5464f7d8be6) (w 0x38ec1834f7f802a 0x1a5415e8ef101a2 0x30b2243c4870d1e 0x18c459b85090d0e))) (q (q (w 0xaf4204856d160e 0x13fc7b4440997ea 0x1c7c3938a0313ea 0x2d5c0b089b30916) (w 0x29b43348aa91e92 0x309c1bb86a10232 0xd4c64580f71a22 0x2fd418485bf1362)) (q (w 0xfdc0f281e303be 0xaf4183800d1556 0x199459b44ff9efe 0x113c2da84ff0c62) (w 0x3de47bb844d0812 0x344183800d03d6 0x10267bf8bf5057a 0x3dfc225855f10e5)))) (q (q (q (w 0x3471544098812 0x4d40f58e6e89ff 0x121c16884ff0812 0x1026763882a826b) (w 0x9b4243c5e903c5 0x199668886ec8a13 0x14c2334c37918d9 0x8ea298c3b90926)) (q (w 0x19940e7423b8afe 0xa7419a83a68ccb 0x209c0b287c28ddb 0x3b92097c12f100e) (w 0x13842734165886e 0x26ce0698e0a89cf 0x1bb2583c21918cd 0x69c29e46ed8352))) (q (q (w 0x2cde0b68f628a7b 0x380a1e0c3c10a61 0x6dc5ff45318292 0x2ffe0b38c3497eb) (w 0xbea5a8c57516a1 0xeb405142fb8696 0x128e2bc84a28147 0xb0a25ec3bb0979)) (q (w 0x13ac5f942c387de 0x9d44b1814e984f 0xcc40e7496380a2 0x1bc6b14c2d866a) (w 0x319e05f8ca0986b 0xde61bc83751a21 0x6e4103806f1c7d 0x208a6b1c3d31386))))))) (q (q (q (q (q (q (w 0x1a4447f4ab99572 0x2eb624c8bac9c07 0x2e02433c4d310cd 0xc5c5b44e0b8dae) (w 0xf3c72589889c57 0x394271dcb8f18aa 0x3bac41e4e3f9a7a 0x9cc16786e69ca3)) (q (w 0x383c74087ec8dcf 0x2abe5578e069d03 0x26fe1ae8b7f137d 0x2dfe3f580bb10fd) (w 0x3b1e3f183211151 0x7c60f88207162d 0x209441e8ba1104d 0x42c44b4ee5905a))) (q (q (w 0x2e22775c82b11ae 0x150c4604b8983fa 0x3bc655c883a8a87 0x24e26afcd5f10ed) (w 0x3d2644588bd0626 0x195a7b1c5e71271 0xc4c60d46578972 0x3de61ae8ef89ed3)) (q (w 0x209c41b82830f71 0x14644744ee59dca 0x20141b488aa9eff 0x4740a04f8194aa) (w 0x3dfe7bf88d69f07 0x9aa7b6c2911ed9 0x1a847b681e5194e 0x1a6c53186330572)))) (q (q (q (w 0x18a634782d10c52 0x26e213cc35d04f1 0x8ec2e34a63846a 0x1c40cb423b8b82) (w 0x3e1e349893a9f0b 0x24ec7c4c5e51259 0xd74157893e9f17 0x24fa7c6c3410686)) (q (w 0x5f43e54d179a2e 0x5f60bf880f1166 0x5fe45e8455115d 0x35a27c7c06f129d) (w 0x3e462a9855708a6 0xcf401a822517e9 0xc8441d4f93867e 0x8844d84f958fba))) (q (q (w 0x278e20d89e29f2f 0x30ba7ccc69b106d 0xabc5d14f9b8036 0x3e662f28f989747) (w 0x3e7645285e31145 0xb7e07982df01d9 0x226407f8d411009 0x33c40a64d3d9a7a)) (q (w 0x202c1ad88ae99e3 0x23046ab87f89a83 0x1fac18888b09aaf 0x21e40b887be9f3f) (w 0x37ae6f5887e9f43 0x20647d1c5e51029 0x20dc0b388189f4b 0x200c16888069f4f))))) (q (q (q (q (w 0x22ba7d4c3170642 0x178c45e44098812 0x3eb67b188e69f57 0x1f4a7d4cfa90fb5) (w 0x17a440c4faf8d3a 0x125427284cc9f63 0xf2c66685f69f67 0x2b3c5e545f78ad6)) (q (w 0x1f92567c7f91182 0x2f2e3ed87ed0302 0x3c727dac5131e79 0x3c4c1e14fb7802a) (w 0x372c4494fb99872 0x259c17a8dcb809a 0x3eee370870f13ae 0x1e842ab86010cc5))) (q (q (w 0x21e47718fbb0ebe 0x17a40f187e51182 0x3eec3af8e071e42 0x26cc77188c109ba) (w 0x1f9443c80bb0a96 0x34c4017810c9e43 0x1c3c4eb814d0132 0x19843d086e10d9a)) (q (w 0x1a3c461863918ca 0x26cc26e8845115a 0x372a04cc0bb0a96 0x1c3c4eb82f51a62) (w 0x1f0a086c0bb0dc2 0x5fc4dd85cf00c6 0x155c2278099117a 0x3c84458810d0ebe)))) (q (q (q (w 0x3b8c43c88c109ba 0x2663f2854b1366 0x230c34786011179 0x1e8438c86630c72) (w 0xf74250410d89ba 0x36406b805702ff 0x1b8436689d7029a 0x155c2a98415021a)) (q (w 0x137442288ad116a 0x15e05d854b1366 0x1c3c4eb825905e9 0x78c02b875f0dc2) (w 0x23043f280bb0132 0xd0202bcee310f2 0x17a445e40999752 0x26ce2f788ba821b))) (q (q (w 0x388c4ddc06f03c5 0x3c64388b90be6 0xdb46f84ba9801a 0x37c67d088229b97) (w 0x16462c8866d10b5 0x33364f88ccd0785 0xcf2790c9c303c5 0x388a7d0c75f0d6a)) (q (w 0x17c0ab4fbb8ab2 0x3efe17181429f7b 0x125c08b8bfd1341 0x14121dcc3b919d2) (w 0x32c76e44978216 0x19bc6904fc1822a 0x1f4c02888368cdf 0xc1c1048d129f87)))))) (q (q (q (q (q (w 0x241a7e2c57d060a 0x17027e3c83909ee 0x2d9a123c76b048e 0x19ba211c4290846) (w 0x259a7e4ca5903d6 0x21ca4accc1b12b2 0x1443ec4fcb89d2 0x1a9600586a49f9b)) (q (w 0x3f3e4198de511e1 0x3f247e8c6951301 0x5c043844a9f93 0x21cc06883d114ce) (w 0x3f2c03781e504d6 0x3f240f14fcb8d2a 0x34457a4fc99f96 0x85414582669f97))) (q (q (w 0x179c4054fd383ca 0x3f5e2f188169fab 0x144c28785e713c1 0x203c5d08555101a) (w 0x27d434a88190d2e 0x1a3440f8c1d0e4e 0xcec08b8699100e 0x3d327ecc5b50292)) (q (w 0x11242e783f714da 0x11545d3880b00c6 0x1a5c4078fd9089e 0x52419d86951032) (w 0x207c60e871f1406 0x3f5c34c88070d1a 0x3e8a5d3c6951032 0xa0c0f187b70ab2)))) (q (q (q (w 0x20645d3826f04ee 0x9de34c88070d2a 0x20647ea8813181d 0x9dc3fe84870d2a) (w 0x2f2a13bc6951032 0x2bfc0c3817d18be 0x1a5c4078277174f 0x172a13bc699100e)) (q (w 0x300a5cbcb85172e 0xf5424c894315c6 0x2b8c6018b649287 0x18b43c24bcb87aa) (w 0x19b42c889c3130a 0x3c747ea4c038d2a 0x300c4c38989190e 0xf5434a88190232))) (q (q (w 0x121a4a1cbcb1286 0x3e8c34a88191386 0x1a5440c866d0982 0x300e34a8fa49797) (w 0x16642f48f2d0ae1 0xf5460089891286 0x20645e589871806 0x250e13b88050d2a)) (q (w 0x205c5e5c21b1e7d 0x179c2f181e31016 0x26bc7ea4c038bd2 0x20644098ca709c6) (w 0x20527a6c9430d2a 0x3d345b24c039806 0x26a424349439286 0x3c00a85e3102e))))) (q (q (q (q (w 0x201434a88191286 0x143c64b427784ee 0x126466b49438a26 0x17946014cd7992e) (w 0x3d365d3880e9807 0x78a577c1c515dd 0xe3c5d34fd58bde 0x122c41f4fd7901e)) (q (w 0x27d428085531fb3 0xe5438f87271406 0x3f5e07b880f1fae 0x3f5c34d8c031031) (w 0x13f27ebc80d0236 0x2d9c245880b0872 0x1554269844f16ca 0x1c9c50189f50aa6))) (q (q (w 0x203c5d383950e3e 0xe3c60188190d36 0x317c76e8cec96cf 0x27d43fe8555017e) (w 0xe5439087270f4a 0x203c3ae8ba70fb6 0x33b61c78277103a 0x20044058d631029)) (q (w 0x20642f485e70bca 0x9dc676869b1dbb 0x1edc2e4870499db 0x205c40a864b17be) (w 0x178c2f288011016 0x206435085e90bce 0x1c1640f838f04ee 0x3f5c5b38ced1009)))) (q (q (q (w 0x3d325b3c80d103e 0x3d3640c8ced8d36 0x25e41c9865f0c06 0x29fc3d887ad0e52) (w 0x207440d8db5165e 0xe4e40f838f04ee 0x1c9c4fa8d4f0aa5 0x203c1c78ba7072a)) (q (w 0x205c5da88149faf 0x178c2f288051002 0x1a6c40c87050bd2 0xe4e1c98b671fae) (w 0x9ac382c6130b25 0x3aba5b3c1e918aa 0x31440a830503ca 0x20741848fa91ad6))) (q (q (w 0xdc3514bb584ee 0x29b459485a5013a 0x273c5ca8499101a 0xbcc0f780b70d4e) (w 0x20243ff8811139a 0x1a6c4078ba7103a 0x200c40f836706ca 0x1a3c7c08ec31b72)) (q (w 0x273e34e880704ee 0x27d43cb86790aa5 0x20744e7870d0e0e 0x1a6c4078ba7103e) (w 0x1a3c7c08ec31b72 0x19e634e880704ee 0x273e40585f11029 0x261c0638be11782))))))))) (q (q (q (q (q (q (q (q (w 0x9dc40984d31d0a 0x38b67168b649faf 0x207c33c89711c0d 0x122c34d880f174e) (w 0x36e47168499101a 0x9dc3478f811d86 0x28233cc69d100e 0x2ca42d28679006e)) (q (w 0x202452a83651fae 0x201c4078ba70c36 0x1a6c536848b0d3a 0x9dc7168499101a) (w 0xe4a33cc68f103e 0x1c7c50184fd07ee 0x29b433c848b072a 0x38b424c880d174e))) (q (q (w 0x203c347869d100e 0x36e21c9c2770d36 0x1a744038393176a 0x179440c439384ee) (w 0x1bc4a346798726 0x35ca4a3c81918aa 0x19e440a8a5583d2 0x19e613b8393128e)) (q (w 0x121a4a3cc5514a9 0xe4e1c988190cf2 0x8262c9820919e9 0x82e1f9820b0b65) (w 0x3e8a1f9c5f11015 0xe4c2f188170ad6 0x20046c3880a8cf3 0x205c54685ef0bda)))) (q (q (q (w 0x29561c9856b03d6 0x202c4008f6d0d9d 0xc1c15c85f10be6 0x205433c88191026) (w 0x17cc4004bb594aa 0x295440a8bb503ca 0x33b44034a5581a2 0x2ed633c88190d3a)) (q (w 0x83c2ddc5bb102d 0x142c1a683f70b7e 0x29b433d83550ee2 0x2da450e87970a26) (w 0xe4c2b3881d0cc2 0x1a3c40f869b101e 0x201c13b8a551b72 0x18dc33c88190d3a))) (q (q (w 0x28747c0867b8c66 0x20743198637107e 0x9dc52a8db90d1e 0x19e440c869d100e) (w 0x20345368b28907f 0x1a3c34d8499101e 0x122c07b86791032 0x20541e883f2901b)) (q (w 0x134c1f9cbc1099e 0x2ed441f880d19db 0xfdc2df85ba907f 0x27d42a986771286) (w 0x287438f87270ee2 0xd3c1078355072a 0xe4c2b3881d06a6 0x1a3c40f869b101e))))) (q (q (q (q (w 0x201c13b8a551b72 0x16ee33c88190d3a 0x1c9c4fa8cd70aa5 0x33b42dd88051836) (w 0x1a3c40f869b101e 0x201c13b8a551b72 0x2ed433c88190d3a 0x9446c045bb907e)) (q (w 0xd9c0fb86a70b12 0xe541cc89cd0cc6 0x190c394870f12f2 0x154c5b4875f0eb2) (w 0x2bd41ea89ce8c87 0xe4c2dd862d09a2 0x1c1c6de86428727 0x204415482f3174e))) (q (q (w 0x1a6c407881d0ffe 0x36e4401868f103e 0x1a74403827714aa 0xe4c05b86791032) (w 0xd3c406867a8b77 0x201c34783551f02 0x16ec33c88190d3a 0x1a6c24c8a6c8c87)) (q (w 0x287431b86330d1e 0x29546dc881d0c86 0x206434e880704ee 0x27d42a985bb0cf2) (w 0x203c32183950e4e 0x9dc52a8db90d36 0x19e440c869d100e 0x16ec0638c988b77)))) (q (q (q (w 0x1a6c4078393176a 0xe4e13b86791032 0x9dc64c80c707e5 0x2f8473743f389a6) (w 0x16ee4c388131782 0x36e47ab8c031009 0x16ec05b80d11006 0xe4c40d881904ee)) (q (w 0x1a4434d881f100e 0x134c1f9880f0d3e 0x17945e0881487e7 0x134c0638f4d0b77) (w 0x16ea321c38f07e6 0x201c34e8819018e 0x16ea321c4d30c86 0x1a6c0b18819019a))) (q (q (w 0x9dc3218e850d3e 0x57a1f9c3f309a6 0x16ee03581e5193a 0x17d440546438196) (w 0x202c7e083028cef 0x19e606583930bea 0x32c33c85bb1001 0x16ec0658ce28b77)) (q (w 0x3e0422046798726 0x2064347867b903e 0xfcc13b881d0bd2 0x20523b8c3931036) (w 0xc2472187ff8be6 0x19da402c6791002 0x5840ae817d00ce 0x19e440088050ee2)))))) (q (q (q (q (q (w 0x16ee06588070b76 0x16ec33bc69b1f61 0x201a2ddc6791002 0x3c5a33cc80f174e) (w 0x381c2898a6d13c2 0x27d433c877116d2 0x207c6da86610f3e 0x17bc2fa88190d1e)) (q (w 0xfcc40e83930bd2 0x16ec6dc8677101e 0x2a5a3b8c80704ee 0x1ecc28682a90916) (w 0x144c5368b15022a 0x2da41aa8f810f2e 0x207c6da84410cc2 0x19e44bd88190d1e))) (q (q (w 0x20741c9881b101e 0x9dc2dd8db907e6 0x358c40545bb900e 0x1a6c40c8fa50bce) (w 0x9dc3b888010b76 0x203c348867a8b77 0x20741c9881b12f6 0x19e660183f304ee)) (q (w 0x39ea33dc5cf1015 0x1ca4799857116ce 0x11043308f810f42 0x2064347881f1b6a) (w 0x20741c9881b0cf2 0x1dc640383f304ee 0x338a402c0c51e3d 0x20146dc40c5818a)))) (q (q (q (w 0x20743b883091f52 0x3ec23b8c80704ee 0x35ac3ff48058d1e 0x20747d483091002) (w 0x1dc440382771b72 0x113c33d88168fff 0x265c2f785f514da 0x203c4028db516d2)) (q (w 0x1dc440087ff0cee 0xfcc13b881d0726 0x205c550880a8cf7 0x17bc2fa8a6d089e) (w 0x203c6da8b69132e 0x20741c98677100a 0x202a3b8c3f304ee 0x17b42cc8943088a))) (q (q (w 0x39ec13180f716d2 0x53c40788170ae2 0x1b8434d8f330266 0x3e043d088190e52) (w 0x36d422086610cf2 0x20741c9881b103e 0x16ec3fe83f304ee 0x1dc4400867b009a)) (q (w 0x19e440c4263900e 0x98e40382630d1e 0x98c1848cf31b71 0x98e40382770cf6) (w 0x202c1c9c0690761 0x3e9433b88010bce 0x2bfc097869b1032 0x3b72131c5bb04c6))))) (q (q (q (q (w 0x98e131869d04ee 0x9de2ff86051809 0x306a033c0671819 0x3dc5ae43b193ee) (w 0x1f4414188ba87e7 0x2e3c30a8ad6888b 0xd0a2ddc3cf1866 0x445f04677841e)) (q (w 0x19ee5c7800d0cf3 0x392a3b8cf770785 0x5123ffc57b00da 0x1dc20a2c2bf1392) (w 0x37f23b8c3cf189a 0x316c1838b8905aa 0x1a6c44d480184ba 0x57c0c7811a900b))) (q (q (w 0x2aba405c0cd02ba 0x178c499480d89ba 0x205e2f189389023 0x347241fcd8d0299) (w 0x3c624a1c21b1586 0x3d724f0c21b1e7e 0x27de0a6814f009a 0x179c38f88e512ae)) (q (w 0x3c5252ac8bf072e 0x24c2557c8710d3a 0x397c4944ac38bde 0x2c56036880a95af) (w 0x17bc2f98ad71261 0x3a5449b847510e2 0x378a040c8710102 0x11fa56bc93d1d2a)))) (q (q (q (w 0x17a474b447f8722 0x1d743964b5d90e2 0x36c04b80ac974f 0x2d441f1864101b2) (w 0x203433086c31626 0x24f416786e70642 0x9c43478695127e 0x23dc438891910a6)) (q (w 0x1b3439485830bf2 0x25e43ab87a90ebe 0x22fc0c385530eb2 0x3c1c1cc4641955e) (w 0x154c3af87290c82 0x3c3c55788bf030e 0x17cc494464191ee 0x21c478a88710c82))) (q (q (w 0x190426e8ad68c83 0x22fa040c0810fee 0x75a320caaf1e0e 0x198433184a90f46) (w 0x27d42a98695127a 0x29cc391872712f2 0x117423088690c82 0x61c48c88d1089e)) (q (w 0x1f5455788bf0fee 0x21c474a89370102 0xc8426e8ea683af 0x75c254c72d030e) (w 0x2abc45f87f710e2 0x3a5449b80810faa 0x115c25441d791ca 0x21c455788bf0faa))))))) (q (q (q (q (q (q (w 0x2b44b086468c83 0x1cdc39a86c50f22 0x24f425580970cc2 0x1a542a980d901b6) (w 0x113c22e846110d2 0x640df891911a2 0x27d439186c912f2 0x1f544728a730e4e)) (q (w 0x19040eb831d030e 0x1fdc0408e95126e 0x12a455788bf10e2 0x2043ea8e95126e) (w 0x1fdc55788bf10e2 0x20634d89068033 0x664388f150032 0x25e43885e91ddd))) (q (q (w 0x2aaa06dc0b71c8d 0x4e407a41bf8026 0x4fe0cf813e83af 0x24a447284751af9) (w 0x24dc43885f30bea 0x2d4432f431d9d2a 0x3dc1b489628953 0x11b45b98be51036)) (q (w 0x24fc2fa88e50806 0x9c438891b0d1e 0xc743ea8aaf117e 0x190607b89628957) (w 0x11b449f8be506ba 0x17d4472868f0806 0x9c48d84ab114e 0xc743ea8aaf117e)))) (q (q (q (w 0x2b0c43844ab90e2 0x1b160638e468c8f 0x191c43884ab1e29 0x24a472f88e48957) (w 0x21c425585f30bea 0x284447244ab8c8e 0x21c42f989290bea 0xffc4c786e28dcf)) (q (w 0x191c00c891b0dce 0x21c4323c5f511ca 0x27408481f88dcf 0x53c03e82cf06ce) (w 0x1ea4539839702a2 0x1d5c39486e10d7e 0x9d428c85550ebe 0x1b9c2278ea500a2))) (q (q (w 0x12ac47b85e9126e 0x2344429831d0faa 0x9c48388711232 0x27655788bf012e) (w 0x206a0fccb5d127d 0xd741b488a70c1a 0x20e400c8aaf117e 0x62c769431d813a)) (q (w 0x1554293881b0957 0xc741cb872713ea 0x239423a87d504ea 0x21c42f485f5126e) (w 0x25c01389070032 0x27441c8aaf117e 0x21c432381f9089e 0x640358cb28033))))) (q (q (q (q (w 0x179c6b188e4812f 0x24dc2f289290d1a 0x134c362409d8032 0xc7677e801883f3) (w 0x191e1358b411855 0x22fa2ddc5bb126d 0xa5c49b46bf872e 0x165430a89368d8b)) (q (w 0x36dc73885e30d4a 0x4400989310ae2 0x26a22cac019197a 0x165430ac0110016) (w 0x358c71445958032 0x1b9e00c85f91e32 0x24a23c8c5f111c9 0x1e423d1c01916b2))) (q (q (w 0x2232406c7a31e6e 0x3e3c3c848699eb6 0x246c40684930786 0x1e463d18bf70032) (w 0x2dc06581511071 0x1c4419e82a91452 0x83c1ca871f12ae 0x9ac1338309009a)) (q (w 0x642b781e71b5a 0x39045048e008f47 0x241c2938554901b 0x10ec02987d50356) (w 0x35347ae87f711ca 0x1acc4fa8b1f1c02 0x79c1a0888d0e2e 0x64134826b041e)))) (q (q (q (w 0x6ae07e836302c2 0x6ba438c4751701 0x24dc438869d0d36 0x24a42f888e50bca) (w 0x206c453893f0356 0x345c6bc41ab9072 0x173c2248a0311ee 0x6bc1cb84710e3e)) (q (w 0x24dc14a8297117e 0x17c44728e710bca 0x9bc1b180191252 0x24fc40d883902c2) (w 0x2dc478189369413 0x2c7c7ae88e514aa 0xe3c1cb871f12ae 0x9bc07e83630032))) (q (q (w 0x241c259846a94e7 0x345c29389a10b9e 0x1b641548ce10a26 0x23947ae8b1f1bae) (w 0x24dc2f185e71262 0xa54637839f0736 0x6ac5048a73117e 0x24fc0b080191236)) (q (w 0x229c40d883901fa 0x179c03788e48357 0xe5c45f8295126e 0xd8c0b0801904de) (w 0x1de21cdc93f1036 0xe7e10885cd0dee 0x8a4016803f0b72 0x202016c1250d06)))))) (q (q (q (q (q (w 0xe6c63c403f8a4e 0x1c4c38f8341041e 0x13470086d912ae 0x6441c80fd0356) (w 0x229c40d836302c2 0xfc49f41ab927e 0x1ea4016403f9036 0x9bc1cb87210da2)) (q (w 0xb6125820f04d2 0x49403c85550101 0x2a7438b86d313ea 0x641b1802d0682) (w 0x2e9c483402d926e 0x1e60c9819b0fee 0x1a6c1c780c30365 0x1f5401680f71456))) (q (q (w 0xd8c0b0803f00f2 0x1c449f88a71036 0x39a449b80190356 0xa5435f402d926e) (w 0x340c45f403f84de 0x1d5403cc3970aaa 0x17f43a78a030e52 0x345c0808b2d0a06)) (q (w 0x11241fb85cf11ee 0x64038836302c2 0x206c2f1893104de 0x33a447b439b927e) (w 0x12ce48d80f70202 0x584390875700f1 0xd041078f3e80f3 0x24c425980790e26)))) (q (q (q (w 0x345a2dcc01900e2 0xe6c22785b910ca 0x17942f189291262 0x24fc40d836304de) (w 0x24c21cdc01900e2 0x3ec259c5e30966 0x66c45f87d50506 0x640388161033a)) (q (w 0x1e9c32c80788337 0xd0413b87110e26 0x241c29384b302c2 0xe6c134820f0336) (w 0xd8c00c8071005a 0x6ac49f88a71036 0x1cb43ae8e68805b 0x1e640d89070a4e))) (q (q (w 0x24da0cdc4dd0e59 0x11fa03cc7f700f2 0x1c9c589419d8626 0x1a5449e8711033a) (w 0x1d544fa8269041e 0x1554137827b04fe 0x22fc3ea8e3d141e 0x24dc03c81950326)) (q (w 0x246448385270bce 0x206c1b181610032 0x179c777407991ca 0x1e20c9c02d11ca) (w 0x6ac016819300d6 0xb649f88a70032 0x3cac108809f18d1 0x2f3203cc341067e))))) (q (q (q (q (w 0x474555840307a6 0x2c5c7af419380de 0x255c38f839704de 0x1340aa8839029e) (w 0xe1c1c6821b0aba 0x58400c81c50386 0x22fc093835501ee 0x6ae1ba8668833b)) (q (w 0x100c47b8d171419 0x24a449f85f111ca 0x32c41fb8f750b92 0xd5407b80190ade) (w 0xdd60ce81ab024e 0xb7417184f301e1 0x355400181af035a 0x24dc4d480ab18da))) (q (q (w 0x18544f081e9047a 0x86c093891b18f6 0x2ae1ba819d0032 0x13c02980bd1465) (w 0x140c34187d5111a 0xa5c693814f029a 0xb744ab8a030f52 0x31b438f8721126e)) (q (w 0x9bc11e839714aa 0x22fc1aa801910a6 0x17fc18789b8835b 0xe5c167822f083e) (w 0x1c7c09286831e66 0x1b644ab86d10f52 0x1340f3814f111a 0x345c0d68ab504ce)))) (q (q (q (w 0x20e41ba80ab11ee 0x3dc0b085b510a6 0x22fc093881b06aa 0x24fc1a380190436) (w 0x16f2055c19d0356 0x15bc4a18f7515ee 0x9b4134801503d2 0x6ac0558155022a)) (q (w 0x2ae0ce80190436 0x134038814f1071 0x13cc77141278032 0x144c6a986970aca) (w 0x1a0c494847312de 0x17fc2f289310faa 0x6448d85e30506 0x55677788bf072a))) (q (q (w 0x9ec02780b9151d 0x1f540a7814d0632 0x68c0d388390fee 0x2344429802d0322) (w 0x21a2016c33b1232 0x24dc49480b99b5a 0x55447285e70be2 0xe5418481f3005a)) (q (w 0x1c44359871f0f4e 0xd7413783410e2e 0x6434f88bf01f6 0xc2405c402d8cea) (w 0x1c7c49b8929072a 0xd0438885e70be2 0x6407d835d04de 0x2e40d288be8173)))))))) (q (q (q (q (q (q (q (w 0x29bc0c940b991ca 0x100c2878aa10222 0x64289851911ee 0x1a6437341558cea) (w 0x640c8c295126e 0x64e00c80b90372 0x24a434e85e5126d 0x85c0aa41938326)) (q (w 0x178c29389311036 0x67600c893704ee 0x1a540f389d31279 0x2aaa0d1c0191ce2) (w 0x26e20d1c1a3002a 0x1a0c20782310b6e 0x2c9c28c82cf0aaa 0x23da0d2c39503e6))) (q (q (w 0x6742fc81a50346 0x49c1ca826b04d2 0x1d344fa871f0f4e 0xd0438b87110d66) (w 0x22fc07d835d04de 0xb448380b90326 0xb619d801910a6 0x3a9201fc03f0031)) (q (w 0x27449f40b9805a 0x27605c802d805a 0x3ee26e81f90fed 0x64e05c8e29126d) (w 0x315a0cec32f0531 0x6445f8c6b052a 0x69605c88a68347 0x24fa0d6c2d51451)))) (q (q (q (w 0x137478641f986ba 0x306c453422f8fee 0xa6601380191e66 0xc241898d891119) (w 0x6434e88bf0532 0xb3e34a893d0533 0x641878f1f1119 0x1f52171c5950612)) (q (w 0x115423188e519ee 0x112a18cc44f0032 0x621bac26b002a 0x6e400c43879a3a) (w 0x38f422a86c48737 0x113222ac4370032 0x11fe20183d100de 0x12ce50b8b090b8d))) (q (q (w 0x15540d18a57072d 0x1d3c50187290eaa 0x100c47b86a90a36 0x1c413684b307ee) (w 0xcec13780270032 0x149c75241a3823e 0x24dc14a88bf141e 0x68c47284550bce)) (q (w 0x16ea0d1c26f0032 0x24c46db8e710bc6 0x68e0d1851b8ae2 0x16e660e8747164d) (w 0x24dc49e8b6b12f5 0x8bc527868f0d1a 0x9c2dc893f1ebe 0x22fa117c01900e2))))) (q (q (q (q (w 0x100c47b822f0322 0x1c413684b307ee 0xc7428d826f0032 0x27410781a31036) (w 0x66c2ab4191804e 0x24fc60e872713ea 0x24dc14a88bf0d1e 0x64447284550bce)) (q (w 0x68c40d831d0fee 0x9c00c809d041e 0x43c2e5419184de 0x134c6df41a386e6) (w 0x1ac0d98b4b1352 0x1a3c04b82d9127e 0x22fc2ca854b069a 0x68c40d821b1916))) (q (q (w 0x2ac63940978032 0x68c04b81ab172e 0xa44145829718da 0x16541378019052a) (w 0x239479f8928812f 0x25c49b85e70bca 0x3c7204bc0190436 0x1c4515811507a6)) (q (w 0x165404b8db71ce2 0x3dc65140978032 0x6404b88a70322 0x2ae00c8cbd012f) (w 0x9c07b81b90325 0x28b410d88a7041e 0x2ac51541918032 0x2ae04b80190322)))) (q (q (q (w 0x2ac0c8c1b91ce1 0x23da055c0970032 0x32f465041a38f22 0x31ea0d5c0970032) (w 0x6ac07b80b9041e 0x24dc04b80270032 0x6ae05588e50bce 0x6ac117cd1d114d)) (q (w 0x25c00c80ab1b6e 0x640c88db6812f 0x2ad410781a48157 0x3c1400c419184d2) (w 0x6ae1c380aa834b 0x42c40d8f5911ed 0x13bc0d588a701fa 0x53c4eb87f7131e))) (q (q (w 0x25c41c80271236 0x6ae0d2888d0156 0x1d7c49f87290531 0x10ec49b85570d1e) (w 0x27da14cc0270bce 0x9c48d8ce90a0e 0x24dc14c872c85b3 0x229c16c88e50bce)) (q (w 0x134c0d5804d156a 0x25c41c8019034a 0x83c01641a58156 0xb6013801904d2) (w 0x360c07d8f0d127d 0xb403487d50a8e 0x20e401380190216 0x1f52016c937012e)))))) (q (q (q (q (q (w 0x100c034850f1f6a 0x9c00c891b19d2 0x23dc016822e8357 0x2ac00c89370356) (w 0xb60d289570eaa 0x8be34782cf127d 0x255c38f80ab005a 0x8bc49b402d834a)) (q (w 0x1c7c01688e50bce 0xb605581a512ae 0xd7447b87a30f21 0x1a3c05c893f0216) (w 0x22fc04b8839004e 0x86c453820f05a2 0x2ac01681e704ce 0x2dc60440b98032))) (q (q (w 0x1a43ea828314be 0x2e449b85e711ca 0x99c184804d0436 0x79c6d688bf04d6) (w 0x9c00c802d05a2 0xb605580971072 0x24a42f88d8b11c9 0x68a05cc019005a)) (q (w 0x20e401383131d9e 0x229c446893f012e 0x24dc347872d009a 0x23dc08581928347) (w 0x246c1348ce9041e 0x25c41c80270032 0x24a42f888e50156 0x68c73441a5805a)))) (q (q (q (w 0x24dc2b788a7034a 0x2ac01689290bca 0x86c5e1402d8172 0x2ac00c80b9005a) (w 0x255c38f822e805b 0x3dc01381270157 0x24dc2f888e5005a 0x2e673889290bca)) (q (w 0x2ad41078193114d 0x2e4013801904d2 0xe6c01680f71ce2 0x2ae055814e8173) (w 0x49e01381910031 0x24dc093804d0155 0x2e44728db70bce 0x20e4013802d01ee))) (q (q (w 0xf8469a402d812e 0x1554252841d0466 0x1af458d807b00fa 0x53c4ab87550dba) (w 0x2e617188a68157 0x1a3c49f8c1d1bc2 0xe6448c88d110a6 0xfc1378295117e)) (q (w 0xa5c3ea8461004e 0x22fa093c02d0032 0x9c00c82951e16 0x19f20c8c02d04de) (w 0x246446882d30cb6 0x154c0c88a631d4a 0x2ac230845d024e 0x1c7c3aa803f0732))))) (q (q (q (q (w 0x53c36c89570f52 0x9c48c88d110a6 0x16d413780971072 0x1f5414a88bf0bf2) (w 0xa4463682c5052e 0x2ae01680190516 0x15bc2e1801515ed 0x1ccc10d89a90b06)) (q (w 0x24fc60e8b1d114e 0x2464429803f0d1e 0x16d413780270496 0x6414a88bf0bf2) (w 0x26a201fc8e5005a 0x229c093c0af1b7e 0x641b4835d1036 0x6463fb80b70612))) (q (q (w 0x149c09180a701dd 0x152c013881b035e 0x6414b8295012e 0x49c00c40a7805a) (w 0x129432d82b28247 0x1a0c33f82ed013e 0x48c4538079067e 0x23444298191014e)) (q (w 0xa5445f85b50496 0x13c145829118da 0x1b44388830909a6 0x1fdc05b87210f52) (w 0x1c7c4ab814d01aa 0xa5c3ea8053007e 0x2ac026802d0032 0x3a9404b8839004e)))) (q (q (q (w 0x6414a88bf1e12 0x3d7c0fc4079805a 0x1ccc04f8583067e 0x84437986f70002) (w 0x2344429809d041e 0x53438880190496 0x25c41c802712ae 0x3bc6ca8cae8003)) (q (w 0x86c4d48123035e 0x35604b854b0032 0x1c05380af01e1 0x1ccc2c18f5f127e) (w 0x9b419f809f0d5a 0x274000820f06b2 0x234442980d5114e 0x31b42fc85b50496))) (q (q (w 0x13c026828b0522 0xa5c3ea80ab00a6 0x1c84368871109a6 0x1c7c4ab814d016e) (w 0xa5445f80790732 0x9c016826f0032 0x1fda000c0971072 0x24f2000c0010336)) (q (w 0x2ec26e888d064e 0x155204ec0971072 0x135411686ad1ad2 0x24f46ce80bd09b2) (w 0x1fdc0ce8333111a 0x4347893f013a 0x1c9c4ab89f5029a 0x214c03c83990e3e))))))) (q (q (q (q (w 0x9bc013891911a2 0xa446368295117e 0x1f54055804f0516 0x20e40168019052e) (w 0x173c47b4001812e 0x9c2ab8e07089e 0xfc60e80b880f3 0x1e43af87290732)) (q (w 0xa5445f826f004e 0x3a94472802d0032 0x2ac02680530002 0x20e400c82970faa) (w 0x3f1a000c02d012e 0x9c48d8b1b1e22 0x239404b88390a96 0x24dc2f289290bce))) (q (q (w 0xf3c18c403f8002 0x24a42f388e5007e 0xfe00089370bca 0x24dc2f388e5093e) (w 0x36a40aa40798002 0x206c0d584030226 0x1464293875511ee 0x9c0a68bd112ae)) (q (w 0x24fc01680971072 0xfc07d893d0d1a 0x179449485e711ca 0x36c03c8001126e) (w 0x2394494803f09a6 0x449b85e70bca 0x23dc2018da88003 0x8f42e588a70216)))) (q (q (q (w 0xb404b88390032 0x1d6a01fc00101ee 0x9842cb80798cda 0x24a46068e47079e) (w 0x6448d85f90bca 0x23da04ec0b7005a 0x2ffc085881b1e96 0x52c07b826f1236)) (q (w 0x22fc00080971072 0x24dc14b87d5052a 0x29e0168019013a 0x229c10d89770b95) (w 0xa4463680a70157 0xb400c809d126e 0x27601f800101ee 0x157445f804d13cd))) (q (q (w 0xd5416b8c6d051a 0x6410d85cb06a6 0x9bc04b8839004e 0xfc00080f7005a) (w 0xf1c5d7409d813a 0x17142e385e10ade 0x2bec12f85370a72 0x23dc2018ce90a1e)) (w 0x229c07e810b1036 0x6448d803f013a 0x3dc01680971072 0x3f8002)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1090000310091128858),(12,16241770610),(17,7969898751338826875028),(19,16241279009),(21,2535548817783202240660741470543901),(22,133052719054945),(30,386577386038278515699307387713842374189073),(31,1090000316332392545),(37,544755279439118145865691332752),(42,927828394320977935),(43,5030619471559233034823523358998559),(46,193138595101796551330933891082),(51,8523422696578978332817),(57,72846193301957050977468559),(60,131957033476273),(63,7969786161347605659784),(64,133057081131104),(72,72845455256526777952116878),(75,133051578204257),(76,37783211921946417352228890),(80,34456821090472030252523530),(81,247616118444883924500303011850),(84,68916852234211894783967389),(85,73148682871647458716172346),(90,65289816399338940839149704),(98,1089973376687399065),(124,14564114486),(134,131954280759343),(148,133605495619790),(151,864778000343892001),(152,37887480728195765903539943364824760456),(153,11806704430571753766944),(154,133603213631566),(157,14832607381),(158,66498631664601462463430801),(159,4462667441651053929332178511077516),(162,66497783087353573571510412),(169,12215115830),(171,720663361889706126),(173,10738720922),(177,864778000343957537),(178,16108044367),(188,9298086840439994327101),(190,1008911880117420065),(191,16617236411973846406574652797659201545),(203,10738720910),(214,8523229028602338467990),(218,1324114368627277863),(220,127007485984943),(221,194620672491619),(223,1058466322848080014),(224,14905419600110310195234),(233,11437526291494759424041),(235,547234786147519752868272906376),(236,1085468127255675049),(241,1425454),(248,1040455770481967273),(250,239478555724302879372056982676053456799775627191435274),(253,1094495120471482569),(256,1117024664487215311),(258,4868293345967603203088656224075916),(260,9150666051479267647654),(261,136355549880457),(264,10994736874783114616842),(265,10994736881380184383498),(273,1053944579131490446),(275,19109802617489906538005272892369387551),(278,117269494288329120636485649),(285,1058470170803470504),(289,66498447071048940483936400),(291,76171182131347187381174413),(292,8892389092256384262289),(295,3288653839),(305,1277980),(306,792729752825061391),(315,37783101264017565484982304),(316,37782916774043986778521632),(322,2271877479334687806636249575604240),(333,277331515939597768003812868140),(335,1085492866602901649),(336,869293696008462448),(346,11289920815357093109778),(353,5030636817228774789258891844960406),(355,282280554205729115229634494482),(356,2312442301262406305528384630046738),(358,126035128903319903525101618),(360,1581239),(365,1103507265045233832),(367,7969808679346279465096),(368,1135043461982617785),(380,102266997989527),(381,6899906540717217112215),(385,133055538389142),(401,19647258430245742634549270),(404,1008911880251703329),(405,1008911879848984609),(406,810742502202245148),(437,12214255646),(442,936862533759131790),(444,1139535512979595432),(457,1040455222873677969),(462,869298644481982494),(463,277331515939561722712240250890),(464,788217356233130129),(465,869296443579613326),(472,13023964301730452537376),(473,37783211944481459865616416),(474,14794739153262386675778),(476,4929207434422672393067064959680654),(480,139102919499930),(484,132505044328590),(498,8412701699742960402574),(500,133606300934345),(502,1117024664621293736),(504,564567458592767445992035500180),(505,87421241008155),(508,131953610022966),(509,12175328513094859710474),(516,7600923336368410181665),(520,133606770761934),(524,309514329630138465305336471574),(529,14832754893),(535,8855446047466539458593),(536,66800826302568819349110920),(544,309521584070535900715876286496),(546,8633940996796946661425),(547,8892357580805170086086),(554,8929021331488140566607),(556,1080987069696835665),(557,309521584070535900715809177632),(559,936862535235526815),(565,1026944424327389391),(567,118761350357193),(571,16926990841650492131713038),(573,1085492868750647441),(575,129207314800815),(578,1080987069898670224),(579,1425521),(580,8855446081008154804368),(584,916177787546131378790954582034),(587,12765556771658043711519),(590,1085463728873414798),(591,13892264017),(592,2028471240184721324206693776793610),(593,57491484122092335728539755907505143818),(596,511804786775564539324151757568452537450530),(597,113810125070489),(603,73450656103665879947215002),(605,74961665934843113161072789),(606,1646745),(627,123709622419576),(633,1026944424662892697),(634,72846451628415734097707150),(635,29319698112917294823981078),(639,133603213631631),(644,93469629595761),(653,133056611885170),(664,708167596529302768272017711126),(665,66196547657538609962229900),(666,9335079442422691348680),(670,8301958157414907936913),(671,1139536064882999453),(672,138554170261628),(673,9150593972440189042721),(674,8264961087019841667105),(675,12987016787981636993041),(676,131956831944768),(679,138554572243023),(680,8634058125027915120782),(684,127005405601937),(685,1892581),(686,1058448728514699406),(692,12282306713),(694,15705358563),(695,16242229475),(696,16242262243),(697,136355885244595),(710,1589821252104241226),(712,1080990919330308294),(718,36574175471427282584936465),(721,13282160193960348811304),(722,29319845736440270149992480),(724,1085494518957334697),(725,133604488495134),(726,1121523314097250473),(727,1117024664621465750),(728,1117020816129196200),(729,1117024664621220008),(734,8670987648019868377263),(743,1058466322915647630),(745,1085481322938507406),(747,1139539913509134509),(748,1058458625931321514),(749,8892375592454766067885),(750,76171182140358783877128334),(751,16309248143),(763,133606435250377),(771,8671010157771131052174),(774,102815008792729),(778,129205167054999),(785,544759813427198308464242081834),(788,614091710621443281176749301935),(789,3579064710499651502097),(791,1099011915513651410),(797,13872496542212319518776),(800,46848273857038281074794513),(801,102816619552927),(802,1080969473349263407),(803,596754805238559823592804253838),(804,8276139231400080858977336694308914),(805,1013423729169260689),(806,1121529911972421813),(807,139104530112690),(808,1139544311555645621),(809,5829855740962542395422),(810,1117027414004367540),(811,1135043461982658740),(818,1094473677444317352),(821,8929264587446643253417),(823,136904835522726),(824,1121505171148685462),(825,131957033476281),(827,1414224295198343194),(828,125358218469518),(829,127008895680719),(834,16108011627),(836,4178651795082777512440015679045646),(849,1751936541212688394),(850,13960339607),(851,14315123789751604543522),(852,12765583798203610259485),(853,1823994135250616330),(854,1842008533760098314),(855,15089887040847405711394),(856,126456051654710),(857,3514655),(858,3547451),(859,37782916774058281973399612),(861,9298167906338033598497),(862,3481873),(868,3449113),(869,3514649),(870,3547417),(871,113811266068646),(873,3514653),(874,3547421),(875,1026937277300465809),(879,9150593972441799458873),(880,3547423),(881,14497218767),(882,14647165183078376472610),(884,819754099772031030),(885,14610325767817192390702),(886,869298093518168209),(887,3186983),(892,3383599),(893,14942272563556993196059),(894,123616834470152191827386402),(895,3186995),(896,14315123807345938333762),(897,11806208971389213605905),(898,1085494518957351078),(899,3383607),(901,3449143),(903,3547447),(904,3383611),(905,3416379),(908,13872496542762679066649),(909,114363102445743),(910,932351236409311377),(916,3547457),(917,3187043),(919,14905473672996545216558),(920,14647165200672710262850),(922,14942313105852063088706),(923,15052993570294320398402),(924,3187019),(925,1058442131310518414),(927,3187027),(929,37783211944482009621430304),(932,1292583126337929242),(933,3039579),(934,3514715),(937,131951998918686),(941,1117024664621359281),(942,4464548965583463874585),(944,11585118278274758623261),(947,1085496717980852429),(948,111838108835827811588194388),(949,111611974123661),(952,8523350638987691802726),(953,1121523315976560841),(954,1058459725644046478),(955,9298276038911934242894),(957,1418702609883955260),(958,11806208973589243494429),(959,3732416480631746550397719739105311),(960,126457663111222),(961,2454431560583041301546289728946210),(962,1053945129088696474),(963,309521584107551004197323767858),(964,3416435),(965,3449203),(970,8264961087019103297561),(973,113812742193233),(974,14093590551),(978,1032515439619671655611281924127),(980,3416445),(981,9298276039463032750258),(985,3383667),(990,11621863147636018077725),(1007,614091710584585833374241325254),(1023,8523418198480466337951),(1024,68915524023598193443070102),(1026,132503634182202),(1029,981890834122399886),(1030,37781108803955435071840270),(1032,136355146301553),(1035,136355548954731),(1040,1040437628540108969),(1055,963203791195364248659031220246),(1069,9150666051479267909830),(1072,8375664079363223412878),(1073,10671571086),(1074,1058472920723611790),(1075,113647550416927178166837304),(1077,131953609793590),(1078,127008761307319),(1079,126456051449903),(1080,16174932113),(1081,14497210551),(1082,15089733922307694649371),(1169,128656686448704),(1185,9298240006267967332527),(1186,15705161775),(1187,1117024664487215279),(1188,126453434687504),(1189,125359158403281),(1190,29319845736435318991872026),(1191,1058466322848489614),(1192,15503917209),(1193,15975290227836303171598),(1194,16108011694),(1195,3383583),(1196,309512515282083774287235506198),(1197,309512818472836928721450778650),(1198,106113476124702),(1199,9150621011629736509529),(1200,4612122915974116999197),(1201,19647258389713345988214801),(1202,9150666047626010296409),(1203,10551947470165694996502),(1204,5801383230797183359292692140400662),(1205,1026944424931295389),(1206,122105197422654854925770786),(1207,1058459725644292241),(1208,1589806406348177440),(1209,19647110820264355939172366),(1210,3088695),(1212,3449209),(1213,36574175444400737622622240),(1214,131956832067727),(1215,8264979067335235330075),(1216,16108011567),(1217,8855473062466563088465),(1218,1094503917638443206),(1219,1769615),(1220,14497136807),(1221,10551947470165694996494),(1222,131956832206944),(1223,125358889861273),(1224,8855148803293056737310),(1225,3088737),(1226,127558852665510),(1227,36574286124865180886564896),(1228,594245071879327059109264850984),(1229,7674741838959682371724),(1230,131956831666206),(1231,36574286084320138245832736),(1232,1058466873409683663),(1233,8486484160886587252763),(1234,127007687565335),(1235,129758144512043),(1236,1058448728514674830),(1237,133605428519114),(1238,1026940026280878283),(1239,8412692695292820635790),(1240,1094478076094898346),(1241,128655745876015),(1242,8855301932278463569979),(1243,711631420401696798),(1244,277331515939561726010775109666),(1245,13892706350),(1246,128656686399546),(1247,601676641603635984366515249166),(1248,1008911880251637793),(1249,127558852591791),(1250,128656686366774),(1251,131953609588783),(1252,103916332564659),(1253,100615985512590),(1254,11437526296992653131814),(1255,126457662898204),(1256,11806479192865622130736),(1258,8523422703179470684310),(1259,10551974489564368805902),(1260,102266998014131),(1261,2629947),(1262,309514328670813196232205615135),(1263,1013416029701980302),(1265,2211030263823540322784191168659484),(1266,1044962122311065775),(1267,19647258394216945615552526),(1268,3121505),(1269,106113543651481),(1270,87971601784974),(1271,932341340871843994),(1272,1094503917571219669),(1273,299616551934913576221182001177),(1274,3514721),(1276,1445708812874547232),(1277,10588683330128273858582),(1278,1292586425543950368),(1279,309520072249192106574746091552),(1280,309521584070549411513952895005),(1281,3383643),(1282,7121294492848293650486),(1283,2842939),(1285,15571148975),(1288,127007553347786),(1289,113261911916591),(1290,8264857495984155508782),(1292,8301989711202151415872),(1293,36574286156372784414244886),(1294,36574286084320138514333728),(1295,2629943),(1296,19647073926779507122053142),(1297,1053941280395296847),(1298,16926990787607296603275286),(1299,2547999),(1300,1040432131183337622),(1301,932341340804694166),(1303,1135006073687965820),(1304,131955221053470),(1305,32947139645564276338475018),(1306,113262583488576),(1307,131955221332032),(1308,16309330098),(1309,29319845722916825407553568),(1310,1062978718233223343),(1311,2580791),(1312,1094504467595583658),(1313,3416411),(1314,1094503917571162290),(1315,127007553347726),(1316,1085494517078286505),(1317,131957100101662),(1318,1044962120432017583),(1319,1040432130981970062),(1320,126457662914590),(1321,128656686170142),(1324,127558852665527),(1325,113262583087151),(1326,113262583988288),(1327,19647110820264355939139598),(1328,66196252509633430609363084),(1330,16108044518),(1331,72543814295617704243101838),(1332,16108044462),(1333,128657893621807),(1334,1135030266030686301),(1335,1135039063399211180),(1336,1080987070167130256),(1338,7708093146764150929878369727389722),(1339,1445719259778662482),(1340,102816485294234),(1341,1116998273120780461),(1342,932336392398291080),(1343,37783211921949166198521888),(1344,133055538471123),(1345,3039543),(1346,65289669010057027776749704),(1347,102816753819802),(1348,37783396492999085485949016),(1349,4685689757393953241241532473016346),(1350,1094477526070509718),(1352,87421510336535),(1353,9298275992726473170974),(1354,9150639008432972570679),(1355,13651153631026661179442),(1356,571996609764109550677930729494),(1357,1116976274834137143),(1359,15436726465),(1360,129207314809039),(1361,581898014827530504505419604123),(1362,1085492868750647503),(1363,309521584070553912365539541018),(1364,113810192195734),(1365,1058466322848465038),(1366,96718529974000387191210001),(1368,1139543212648317098),(1369,96216797241383),(1370,1058448728581857422),(1371,932342440987377806),(1372,7084369466306188484638),(1373,13651108582383788974135),(1374,103915594293390),(1375,96218677321870),(1376,11585073225236054728730),(1378,9298086821201158496334),(1379,11806479223652350337056),(1380,1080959577744744497),(1381,8855301948225745174700),(1382,309514329630174497402702397472),(1383,792356585627693820369307140151),(1384,8966144564246968131734),(1385,118761148981398),(1386,123708951306390),(1388,133605361270938),(1389,127007486197902),(1390,1026944424931451080),(1391,1094503917369958619),(1392,7084252354570109820987),(1393,1720487),(1394,14496743561),(1395,936862535503962271),(1396,132505044336841),(1397,14094508182),(1398,120410617782426),(1399,1080969475833340048),(1400,123709353934998),(1401,125359426838732),(1402,14094557334),(1404,1094477526070542490),(1405,8412701696994047139994),(1406,133605361385622),(1407,1008911880251736097),(1408,128657491869786),(1409,1058466322915647686),(1410,3579078226246335963158),(1411,1085496717980688557),(1413,27808651491856696322809878),(1414,309504657042854804172140847118),(1415,136904298872982),(1416,16926990841650492131688462),(1418,981898531173777567),(1420,869296444452053046),(1421,29319698112917294823981070),(1422,123617277192009961460531234),(1424,8412665670396320243912),(1425,936845490254913676),(1426,127007687565462),(1427,12765709902292852490266),(1428,29319845736440270149648410),(1429,35063091961364546388115530),(1431,14020088512500852293692),(1432,1139539913509396685),(1433,128657894522976),(1434,13651153631026661310546),(1435,2398324453952106733582),(1436,123708346933398),(1437,113808983597131),(1438,517249969260297448407461202620828797698114),(1439,102815746965565),(1440,1085463728604979342),(1441,1085494518957400233),(1442,12987052816778052313120),(1443,123707272585270),(1444,132506654728337),(1446,1008893188419747873),(1447,127007485771859),(1448,277330306866150144393750085666),(1449,6789122479188201341073),(1450,1697892797673570336),(1451,1099011913835569335),(1452,15503999151),(1453,1135043461982617789),(1455,127008090243279),(1456,1855551773738893404),(1457,8707921672962785788108),(1458,1769682),(1459,132506655146159),(1460,36574286124867380446691360),(1461,1116992773347090489),(1462,1058460275534569670),(1463,36573843362462369485094944),(1466,136355147006072),(1467,13356171447),(1468,262473514573395310948597170186),(1469,14094090329),(1470,1026942225639629000),(1471,8043600154838469697559),(1472,13960339601),(1473,7969930276536218427532),(1474,1058448728716075162),(1475,2515308503280075497729613917339700),(1476,100617193595030),(1477,11585253399457786454071),(1478,940939013525403965817992208413),(1479,127008761307302),(1480,12765561280205473407007),(1481,74961665912330613857763511),(1482,9298276039463033012434),(1484,132506923425997),(1485,8634116677870720508108),(1486,623994324093756131316914692244),(1487,10738720913),(1488,309514329630138468605683433504),(1489,37783396492986988307603485),(1490,120410079993883),(1492,1094503914953367616),(1493,37783211921949165929889821),(1494,133606166716566),(1496,131956026753114),(1497,76171182131347190535807180),(1499,10067058771),(1500,37782289539703984942719001),(1501,544757697290793403921059741836),(1502,16980426958),(1503,8670987648569691291822),(1504,15503917206),(1505,1089973926376063130),(1506,118761349963929),(1507,1666456664415027250),(1508,869290946491195534),(1509,1058472919918141615),(1511,1089990971088339142),(1512,29319845686869884500394006),(1513,2398328957001978265617),(1514,132506655146185),(1515,1769555),(1516,16242131087),(1517,14020088505352482938909),(1518,777500098112323837167787278395),(1519,1094504467595583690),(1520,125358218330254),(1521,1089998118048170185),(1522,8412701700842472407194),(1523,1094498968359354550),(1524,7121294485151041167390),(1525,133605831155925),(1526,1053962173465092255),(1527,139104530219221),(1528,127558852616358),(1529,16309248216),(1530,262473513392659557448776220682),(1531,1085496717980950733),(1532,7564079388915934544008),(1533,15503868087),(1534,1026942225773822109),(1535,19647221500728248306376718),(1536,15503917215),(1539,37782916796570231252451357),(1540,1089973376687325334),(1541,1089998115900416159),(1542,1040456872140914830),(1543,125358218535071),(1544,72544072581565431730536590),(1545,136904500256972),(1546,133605831172274),(1547,133605831172277),(1548,15503917239),(1549,11806479192865622130720),(1550,11806479192865622065184),(1551,8929070911221921120426),(1552,1094498968963334326),(1553,75264229494205337832972438),(1554,1040432681274695830),(1555,133605764063385),(1556,10551785325185745502233),(1558,1026926830329102489),(1559,53199119357155448965939336),(1560,1121529362753642697),(1561,127558852821199),(1562,113811266068649),(1563,14295883926),(1564,1058466323519676623),(1565,127007553347743),(1566,1040450824424702118),(1567,8265069192108837552161),(1568,73450766964291902237212876),(1569,1058470171944542378),(1570,129204025663563),(1571,72543814313632103021019278),(1572,11437499272096421175334),(1573,1044961022799634534),(1574,15369625702),(1575,1026940026213752974),(1576,15638012054),(1577,27808651491857247890653213),(1578,15503999119),(1580,96718677547955175890878481),(1582,62871706577752443885592712),(1583,10671562897),(1584,7600896314770914394139),(1585,8855274911783164182555),(1586,12987070831177165439005),(1587,96217939001497),(1590,1089970077414260850),(1591,1026926829993599151),(1592,837768498281513018),(1594,96218006151321),(1595,3039585),(1597,11812593834),(1598,132503701938349),(1599,8892344068353730928655),(1600,810742502202261534),(1601,864790096045736000),(1602,9298276039463032791218),(1603,1094503917571063974),(1604,1094503917638443174),(1605,102816753819818),(1606,101716571013289),(1607,12282380463),(1608,837765749569536142),(1609,842269349196808334),(1610,16107815086),(1611,1135026963334570077),(1613,9150566928848098377817),(1615,1053962723422486682),(1617,11745353882),(1618,309521584070576447408052830240),(1619,1720463),(1620,37782510941183411468107802),(1621,8486340029207381065789),(1622,11745362079),(1624,1058470170803527855),(1626,127005405601934),(1627,127008761053359),(1628,96768768680081),(1629,1026944424327389329),(1630,11812593815),(1631,1085496717980590253),(1632,65289410557456870878118033),(1633,708154901664426648692720926751),(1634,1117024664621359272),(1635,9298140884736309698590),(1636,1085496716705767622),(1637,1058472916629209118),(1638,8966176092744169758924),(1639,125358218330257),(1640,132501755133982),(1641,1121524412602171542),(1642,128104850071694),(1644,68916298818366239090573448),(1645,66498484158208914712928410),(1646,7121262966551994310710),(1647,1026944424931451097),(1649,1089973376687399062),(1650,68917073743777711762178193),(1651,91819959640206),(1652,8670996655768945770638),(1653,9298086833846011830353),(1655,132504036835392),(1656,27808651527870649867649046),(1657,12349530255),(1660,8707921672960638042284),(1661,114363102257303),(1662,86446239720617418101612566),(1663,1116991675178483832),(1664,1040432681274695839),(1666,96768768655511),(1667,1058442681200779430),(1668,101167352135833),(1669,76171477315281164759933111),(1670,1026944424931434653),(1671,76171477310752275358351477),(1672,124806650757288),(1673,8412557571359201657000),(1674,9298249016208954138736),(1676,8412728727938801459403),(1677,127007486197935),(1678,129205167063215),(1679,1058452027854938273),(1680,12349530278),(1681,1026942225169875094),(1682,15571148966),(1683,1040432681274720431),(1684,69823878640316744065187990),(1685,13023964332520536506428),(1686,2535600816706162261670369016897568),(1687,8671010152272834715817),(1688,11437499272096421175318),(1689,8375664084311025746090),(1691,102816082550941),(1692,927840490828922958),(1693,15705358383),(1694,8043618172539943247899),(1695,96768767647783),(1696,7600923335263932358715),(1697,10551893412126692392977),(1698,1008893188151312417),(1699,1008905284121591904),(1700,1094500068474699926),(1701,133606300934298),(1703,16309248089),(1704,1094503916765667503),(1705,96722588789153246367678496),(1706,1085496717511073962),(1707,792356585627693820366824071199),(1708,136355549855864),(1709,41875225666782005104206695762565955729),(1710,19647110815760756311769105),(1711,9150449853955188408377),(1712,106113543643278),(1713,1117024664487059631),(1714,10551749296938616569873),(1715,122408351372412926619615298),(1716,123315045737123898500644930),(1717,127005942538393),(1718,6863017558368784269427),(1719,1324114368828653607),(1720,127008761307311),(1722,123617129618052973334986786),(1723,9150666051479267631279),(1725,1666447868389384290),(1727,623994324019996184869332181137),(1729,106390084321065885076029457),(1730,1589834447854518322),(1733,113811735838895),(1735,1139539912234213546),(1736,1085496716705767594),(1737,11437733493362508881970),(1739,10884029392041627942946),(1740,11843327642267988451354),(1741,1058460275534569614),(1742,117570471175457090184601610),(1743,262474119626695491017844785186),(1744,4125806661722910743014263376384913609589063714),(1745,549957784193497929607120731413282958934050),(1746,122406174417886809864421391),(1747,7121285482350571135129),(1748,129206173704365),(1749,10552217703737335218207),(1750,1040432681274704047),(1751,931043344219167655751412285492),(1752,66497856869815823421882521),(1753,8929061901823307538601),(1757,9298276025712023183453),(1760,96768164479022),(1761,133606770196510),(1762,14020088509750865256508),(1763,1425487),(1764,1040451924406165709),(1765,1094480824873951386),(1766,113811198918822),(1767,131956025942106),(1768,16107815019),(1769,15436726319),(1770,7140032177226632345236223594078240),(1772,128653061644312),(1773,824255500577480846),(1774,16107814959),(1775,9298140877039728304144),(1776,20771215915288153484462613428554760226),(1778,37782289463144991374442527),(1779,66497856833787026402918545),(1780,133606770761902),(1781,8043618185727237677083),(1782,1080969475833340078),(1783,20771215915288153484462610128207863835),(1784,7084369466307731963937),(1785,9150512902143969075257),(1786,74960116241692341310070841),(1787,65289853400915678606860424),(1788,9298212975316300472413),(1789,65289853522512868277403784),(1790,1026919682966642856),(1791,6862891410292029530143),(1793,16980418656),(1794,708177872841491411418101317646),(1795,12987070831177367224352),(1796,8855301930079440609313),(1797,125358554341521),(1798,711652310518341665),(1799,711654513232846881),(1800,127005942538415),(1801,9150512885652569923662),(1802,8043649714780571410522),(1803,9150422813660022513722),(1804,9298140900131283918875),(1805,9298275989428407902297),(1806,9298086840441269624910),(1807,131953878229050),(1808,9298239962829606887517),(1809,126457663193152),(1810,16108044494),(1811,869293695673106552),(1813,299616551934913580619228512281),(1815,13826007087),(1816,11584825526706189361181),(1817,9150593986187239162008),(1818,15705055406),(1819,8265123235304366096417),(1820,16108044335),(1821,1040456873416491215),(1823,8043618171432042995739),(1825,127005942538399),(1826,8412728727938398822607),(1827,127008090218646),(1828,136355548954671),(1829,8523422702080093708430),(1830,113260301246494),(1831,126454440779806),(1832,9297870661063897899023),(1833,127007553347659),(1834,309521584070576445756839034909),(1835,106113073545240),(1836,128653464035358),(1837,106113476198430),(1838,128657893679200),(1840,1040455771018895529),(1841,7121285486749087408281),(1842,8043483056850581823504),(1843,11585046203638290464813),(1845,8486484144393913065499),(1846,74962256293718160435437736),(1847,16108011726),(1849,138554170458236),(1850,126458871267424),(1851,138553901826172),(1852,128658297012282),(1853,128658296766492),(1854,128658297274458),(1855,8633724803119682150415),(1856,8264852999535111446559),(1857,8486484127351483146333),(1859,37783396492999085485940824),(1860,131956429406304),(1861,15705358542),(1862,131956831895610),(1863,1414228700761129019),(1864,131956428505135),(1865,12987016787981636984849),(1868,1080990366956912815),(1869,1139531116342124698),(1870,8486367051903113371681),(1871,128658296782878),(1872,128658297061440),(1873,132504037064768),(1876,126456319918127),(1877,138553901154351),(1878,126457663143994),(1879,1425511),(1880,126456722620463),(1881,9298212981916725420093),(1882,1008889889078911009),(1883,126458468614234),(1884,136354878570616),(1885,1044962120432017454),(1886,136355146301543),(1887,71032804604059206840533146),(1888,6973693518111768363158),(1890,1053956124741918895),(1891,9150422813657874776121),(1892,1013429227063132302),(1893,8670996659068152176843),(1894,15503867927),(1895,309512515282083774287235506190),(1896,96217938993297),(1898,11437733490063571353655),(1899,138554572914812),(1900,15369773168),(1901,1080980472493310064),(1903,13892837530),(1904,1058470171273437386),(1905,1116998272919207993),(1906,343044507118220237439298888728319677956126),(1907,1040432681274703918),(1908,517286689366230118061172669833153459150879),(1909,8043708259925788049435),(1910,37783396411922745173434393),(1911,133056007389296),(1912,9150449851754554531870),(1913,8265069192107898028065),(1914,15436882126),(1915,15975443353523980795936),(1916,2398346975798534291481),(1917,12986944727088460570656),(1919,11437526317883373985814),(1920,96723215973969593341706272),(1922,127008089964719),(1929,1058466323519627465),(1933,12765709902292852555850),(1934,1053962173465280654),(1936,127558852591662),(1937,121510666289355),(1938,8929070911222122463402),(1939,8855274888140710928435),(1940,932341340804661275),(1941,1414190210337841178),(1942,1058448727910498350),(1943,27506087995559712257204238),(1944,8707921672962785812686),(1945,96722736381154319414001696),(1946,9150512907648506642489),(1947,1058466323049865370),(1948,7674638264415596781713),(1949,1860004240370647054),(1950,12987016787981905428497),(1951,127007485976746),(1952,9335137998015013806255),(1953,936862535235395729),(1954,940939006552453628518105317402),(1955,309521583664748076135027572765),(1956,9150666030035837517881),(1959,8855419042361449373723),(1960,277331515939638287204440408098),(1961,37783174879836731571675161),(1962,1085494515534741673),(1963,309519768837001462063827255318),(1968,93469629595694),(1969,136355548954703),(1970,2398324455051618361358),(1971,87421241901089),(1972,96718677800160054364004384),(1973,139103590645948),(1974,1085492866602901679),(1975,596756014607177867081553363110),(1976,8486511167094544711713),(1977,9298167939323516395550),(1978,1062978719843836079),(1979,113813212414094),(1980,37781330205429360616488985),(1981,2535585955985303143781221217329166),(1982,126458870366255),(1983,9298140911124588765262),(1984,1135009371148263485),(1985,544759510679549847462653173908),(1986,113811198836895),(1987,131954348359792),(1988,138553901154417),(1989,138554573111420),(1990,777502515926371432365142917146),(1992,8276094665860160089353458796740640),(1993,52174349017582079009859655311515041832),(1994,9150296712868308394014),(1995,73450877464594764998754476),(1996,123705662169118),(1997,53199119357155449502834830),(1998,131957100331066),(1999,8043645190834743615543),(2000,1589803657770450986),(2002,131956831649820),(2003,8855148809891133005857),(2004,702645112874147868),(2005,131954281111616),(2006,136355549659256),(2007,106112536674320),(2009,133604958216342),(2011,1053962173465026702),(2012,8670996655769617293516),(2013,7600923346265558884416),(2014,720663361889706129),(2015,66497598520821549844570252),(2017,8855148803294063091727),(2018,8597025012095827361942),(2020,16711803063),(2021,14094557367),(2022,9297807599668830658575),(2023,4665493998454194643506903682244640),(2024,16711991343),(2025,1085470326815842477),(2026,1425515),(2028,729171)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2573165 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x155c2aa83e11bdd 0x1c9c35e89f500fa 0x1a3c49f8c1d0e4a 0x9c48c88d110a6) (w 0x22fc22a800104de 0xa5c3ea8053052a 0xb400c85e7126e 0xfc47280971072)) (q (w 0xa441458c6d0156 0xfc47285e7126e 0xb400c800101ee 0x204000c02d0a36) (w 0x81c0fe8596804f 0xfe2328b6c805b 0x2bbc0168dfd1e7d 0x246c2f388e5079e))) (q (q (w 0x1f601389370032 0x1f42f3839311c9 0x6400089070d3e 0x647828027126e) (w 0xf3c2358b6c8033 0x179c2f188e51262 0x24dc00c8af309c2 0x4483891b004e)) (q (w 0x9e11e8d328033 0x8ac01c8413073d 0x1c7c50182790a06 0x1794777407d983a) (w 0x448380191252 0x349c6458c828003 0x22dc7b78f550516 0x660f3826705a2)))) (q (q (q (w 0x99c69380270699 0x373451a402783ce 0x86c00c88bd03ce 0x904520401985a2) (w 0x32dc1038dfd1906 0x22dc644856b0572 0x20664781e705a2 0x640f380d11811)) (q (w 0x66168885d0102 0x248c040c1e7171d 0xb4442e80190ae2 0xb44037885c8033) (w 0x32dc3168628812f 0x2c51482d51eda 0xb4442e8019116e 0x36b415c8f6c813b))) (q (q (w 0x1a5404e40a79a4e 0x6442e88b7014e 0x179c45e409d85a2 0x25c457809d0157) (w 0xf3c457409785a2 0xa9c1038a4d0bce 0x9ac5278237117a 0xb4442e81e7012e)) (q (w 0x320c15c8c8e813b 0x9ac11b809d0522 0x21740f38097149e 0x28a204bc2d10032) (w 0x320c00c82b901a2 0xb4442e8289051e 0x217404b8559012e 0x17a42a4809785a2))))) (q (q (q (q (w 0x179c3fa409d8bf2 0x12645ee40b98fd2 0x349a06ac0010c6e 0xabc11340db8552) (w 0x122c3f085670fd6 0x2d9460c8b5908fe 0x1fcc3f881e30fd2 0x178c2f285e90bce)) (q (w 0x78c6b187e881df 0x17942f485e70fe2 0x3c634d87f50d2e 0x2d9207dc61503c5) (w 0x321c00041238936 0x55628c895a824f 0x64628a85170e01 0x11a47bb80451335))) (q (q (w 0x1fb45cf8e0c8327 0x20cdc1611d6a 0x33345f9419d982a 0x6963d280008347) (w 0x21f20d5c0f10fd9 0x239a0d7c7bf00a6 0x23620fcc7d700a6 0x23620fec82b1636)) (q (w 0x8be0f182078bea 0x8ce2a38e650aa5 0xb6a11bc0bb01e1 0x2ec3f1425f8b02) (w 0xace31a80008533 0x2b72162c55b0cf5 0x2a42167c12907d2 0x1eac00042d381ee)))) (q (q (q (w 0xb66318800085af 0xb6e495821b1d79 0x247c16d86791b99 0x303c08e42db80de) (w 0xf44037891f1556 0xbb675e892a85c7 0xb6e79f82db05c6 0x2af2171c06f157d)) (q (w 0x29e41a88cff00de 0x242216dc2db05c6 0x2dec2a942e38d36 0xc767d588ba8633) (w 0xcce52187a91e89 0x225a1c3cb8503c5 0x17d447488d71bca 0xe6e0cd87e48727))) (q (q (w 0x23d44458bb91031 0xe7e41b893b0fea 0x2eea1e3c2311371 0x1ed211fc23f047a) (w 0x1f721f0c7b902da 0x5c61f0818302e2 0x60e085835d067d 0x7cc157830b1f25)) (q (w 0xfa61458d0687c3 0x115622b89fd1a85 0x2da2230ca410001 0xd0a232c7771efe) (w 0x194c41d44b3947e 0x126624c80008a0f 0x215cc2b90001 0x18cc00042bb8576)))))) (q (q (q (q (q (w 0x14e62b580008a37 0x15c22a3c61b0ca9 0x18b4000455b8c36 0x15c631380008ad7) (w 0x126a160c61b0581 0x1254000449b8c36 0xaf615e8000892b 0x15ba2c0cad90001)) (q (w 0x2e54000456f8c36 0x16e654680008b2b 0x22ddc61b179d 0x261400045cb97de) (w 0x17865ef80008b9b 0x302a2ffc61b17c5 0x1f7c00046278c36 0x18b65f580008c53))) (q (q (w 0x30c20fdc1fb0001 0x27c400046318c36 0x18d661080008c67 0x3022329cc170001) (w 0x321400046558c36 0x19a668580008cb3 0x345233ccbf30001 0x186c687467b8c36)) (q (w 0x1b164d880008d7f 0x2368cb570001 0x2f9c000464d8c9a 0x1b9e6a880008dbb) (w 0x2379cafd0001 0x352400046f79a96 0x194632880008e5b 0x22d5c5ab0001)))) (q (q (q (w 0x37a400047339b86 0x18be31780008e8f 0x23bccadf0001 0x186c5ec464f8c9e) (w 0xc0e30d83028f23 0xb0a3d1cad10001 0x186c33542c38c36 0x4a609480008cd7)) (q (w 0x23d2c9ab0001 0x310400044b7896e 0x1dde30d87768f57 0x36ca3dacaf90001) (w 0x186c79247d58c36 0x1fde30d8c1e8fbf 0x240dca450001 0x4d400048399912))) (q (q (w 0x19963328000826b 0x2a02429c61b1785 0x13fc000485d8c36 0x21a651c800089ff) (w 0x3e32446cf970001 0x353c00048a78c36 0x22fe4df8000916f 0x22fbc5f70001)) (q (w 0x2eb400048d19b96 0x23de666800091cb 0x338a483cba90001 0x309c00049198c36) (w 0x31630d80c49237 0x2494cfb30001 0x177c00043b98772 0x6630d80188bbf))))) (q (q (q (q (w 0x48a053c0a70001 0x68c00041238c36 0xb3e16780008347 0x1192000c4110001) (w 0x303c73a44118c36 0x29f4712446591fe 0x389230dc2a7010a 0x26a410a861b156e)) (q (w 0x3340ae826d04d6 0x39ba30dc06b0d2a 0xb62044c08908be 0x2ad463d856d0696) (w 0x199c42e81b30112 0x544c48ae309e2 0x1a5434b861b03d2 0x57465181151a6e))) (q (q (w 0x1992044c06b019a 0x15b410a834b0ca2 0xb620d9cab518f6 0x117e1a683790d0e) (w 0x39f439483131e65 0x2ca43af88b111f2 0x58407b84650aa6 0x7a432181530112)) (q (w 0x3340ae856109a6 0x454571848b00d6 0x119600a89891946 0x3dac0e782410d15) (w 0x117c1a382bb0ae6 0x144c53681b304ba 0x2b8c2b0885d08ca 0x7a400a81db1312)))) (q (q (q (w 0x57465181151a6e 0x226044806b019a 0x389474586131415 0x906309875a8367) (w 0x9ac4d48bed0365 0x1ac65181150112 0x3a2c0f486468113 0x57469b8d611c4a)) (q (w 0x277c651811517da 0x347c03580cd0112 0x1ac066815d0112 0x6ce24c8c9e8113) (w 0xa212ec7bd0ec1 0xfbc01680e7010a 0x57413580170b2e 0x1ac0f483d51802))) (q (q (w 0x5846564029819a 0x1c7c3838d30810b 0xfbe3bd833c81cf 0x50a22fcdcf11e5) (w 0xfe44444143823a 0x66e0c3819a87f3 0x119645285e7112d 0x19fa2b0c3b71c65)) (q (w 0x15ce31c8b2f13c6 0x774147806504d5 0x22040b9836a8c37 0x22040b488228c87) (w 0x1996401869f02a6 0x199443c816706d5 0x12fc1f841679006 0x75c2b243f1877a))))))) (q (q (q (q (q (q (w 0x221466c41d789e6 0x151443c44bf82c2 0x2bc0958cdd02ae 0x24c02281d7097e) (w 0x59c0b08885011a 0x21e47de85448127 0x58409b812b074e 0x221466c815782ce)) (q (w 0x20e041842d02c2 0x20c2798df71975 0x59c0b08885085a 0x32ec2af8df68107) (w 0x13ce1be8cdc897f 0x21e4332c0bf0a89 0x3ac4a5813d09e6 0x59c0b0888501ea))) (q (q (w 0x21e462f854489e7 0x12fc27980af19ba 0x221404980830116 0x21f2041c16702c2) (w 0x1b5c23d809390d6 0x12fe44281670162 0x58425f800b01d5 0x3e407a44bf8106)) (q (w 0x2c04140f582c2 0x21e4275854489e7 0x75c0ab466799ba 0x5844428095008a) (w 0x199c07a84bf02ce 0x2bc02f84f301e6 0x59c0b0808301ea 0x281409881468107)))) (q (q (q (w 0x2214198833519ba 0x39406f816702c2 0x23423d8aca81eb 0x15141d0805f0116) (w 0x11407a887914f6 0x13ac27284f1131e 0x37c0b38161110a 0x4ac7de40df8106)) (q (w 0x37c0b080bf01da 0x4e467240bf82ce 0x31c07640f58162 0x584442816701ea) (w 0x2c6443c80bf0a8a 0x37c04181670086 0x3d6005808a817f 0x51c16e86e90406))) (q (q (w 0x58434b853b14f6 0x2fc1c7866502ce 0x3d206ec08301ba 0x3d60b0833119ba) (w 0x2c0468cbb0cc9 0x221407a887901ba 0x37605f808302c2 0x23465d815d0a89)) (q (w 0x3b405880bf110a 0x59c06f816101ba 0xce4101809481eb 0x17c2a286971976) (w 0x20c442838f01ea 0x3b405882df017e 0x59c06f816101ba 0x21e466e807e8107))))) (q (q (q (q (w 0x37405f82df0106 0x1fe00d80df02c2 0x1fc3df869f0c85 0x20c0a98df08107) (w 0xaa428d407f80fe 0x21e40b688228107 0x1fc3f0869f02a6 0x1fc3f081530f2a)) (q (w 0x221c2f2888a80ff 0x21f206ec69b017f 0x1a5c6b140df968e 0x17a442c80df01ba) (w 0x19fa06ec69b1116 0x250a06fc7210f52 0x11d41ba40f58a72 0x198c5ba412b80d2))) (q (q (w 0x2d5432f41318f42 0x3cd447388af02af 0x55e189815682cf 0x30f20dac1b505e1) (w 0x383c41741d787ce 0x2364508890086eb 0x221a1d0c5e70bca 0x16521f3c8890bd6)) (q (w 0x18b424c84e90d22 0x13ce07c8678897f 0x357c44b86951c3d 0x151617b82f5055e) (w 0x2422010c02101d5 0x288c69c45959b76 0xe52321ce250522 0x178c3f946658626)))) (q (q (q (w 0x1f7c1d346678fea 0x115c2ab46e985a2 0x156614985588eb7 0x1dee7c08ae11185) (w 0x23723cac54b1c05 0x2d8c48947bd989a 0x1f867ba81e28fbf 0x15ec2f585f31226)) (q (w 0x179476c48038afe 0x21ae3838c4890b3 0x313446e85ed0fbd 0x15fc1df857b10b2) (w 0x23745d989128fbf 0x15ec48b85e70bc6 0x1f7c3ca869b077e 0x1f7e7ea89128f2b))) (q (q (w 0x15f44018c4b0c85 0x15ec7ba81cb039a 0x200c62646438afe 0x1e541df83bb0906) (w 0x11d42f688dc8777 0x15f432186190776 0x15fc2bd8f751226 0xefe0f28d208777)) (q (w 0x17cc0f185f50f79 0x27ba1ddc3bb03c6 0x204c3f788310316 0x314c3ae80f70216) (w 0x100c477851902aa 0x170c11d820f07ee 0x17ac2f8891311ba 0x1e5447f857f0af6)))))) (q (q (q (q (q (w 0x7340e38c8306ba 0x28bc1dd889f0396 0x247c0e681cb038e 0x1f7a0c5ceaf0d2a) (w 0x72c1dd857f19f2 0xafc434423b8af6 0x269c19e4483839a 0x1c2416687131226)) (q (w 0x120c35f82af1892 0x8ec4f288851bea 0x62c487859303a2 0x15fc2be857b0d2a) (w 0x320c1dd889f06ba 0x7340e581c7145e 0x34448c418b8d1e 0x31342f388dc838f))) (q (q (w 0x62c0e5c9170bca 0x73606883028317 0x62e0c5869d0395 0x24ea0e5c58d0aa9) (w 0x1d2211dc35d0d1a 0x24021ddc9670216 0x130c43944839cba 0x23ac1dd889a8af7)) (q (w 0x78c7ea8e7e8afb 0x1dec7c088928aff 0xef425882428b1b 0x23d42f288f08b27) (w 0x230235fc3bb0c87 0x377c2aa474992d2 0xfdc0e5477b8f96 0x4c352844d089e)))) (q (q (q (w 0x125470541cb8016 0x14640e547958316 0x4409389548f7b 0x1b8c24a84c7154a) (w 0x3a323efc18b0986 0x1f7c30a87330d7e 0x49c2268aa507ee 0x3514008800b0dc6)) (q (w 0x2dc24a8795018e 0x62c26384c30916 0x15f469e8bd08d7f 0x20941888f568f2b) (w 0x209c411883d0fba 0x6c41218a6d0f2a 0x2dc30a811d0d3a 0x1a3c1fb8d450916))) (q (q (w 0x20b466381ca8363 0x3e7c6ae41cb905e 0x90e43f87c91162 0x14413a831114bd) (w 0x22443ec88c30f2b 0x1e5445947dd8ff6 0x1ef444087cb0fda 0x72c34e82430fba)) (q (w 0x29c434781b103c6 0x2c371844d089e 0x15ec24580b71a8a 0x16ec25884b5077a) (w 0x31c26184c70d7e 0x17941dd88f48363 0x2552121c0b71d1a 0x2402121c2430c2a))))) (q (q (q (q (w 0x90c478892d0f7a 0xfdc0d88b8108ea 0x72c263800b089a 0x185424342438916) (w 0x1ef449d88ab0f2b 0x15f21ddc0b70776 0xeec2bec9050f2a 0x142447a43bb816e)) (q (w 0x90c5c785bf0776 0x11d4008848b0396 0x11341fb81b11702 0x78a0e5c4c70016) (w 0x17a447882438c0e 0xeee47a844d0bca 0x25ec02bc057104d 0x18543498ee30e92))) (q (q (w 0x142605b85e903c6 0x1a4c18b81f51179 0x21443fa89390212 0x20dc4458915119e) (w 0x1b3450185050a12 0x1d7c3aa87290dc2 0x257a284c0b70aae 0x11342f285e90486)) (q (w 0x11341fb850912ca 0x20ba1ddc00b0776 0x72c34683bb0afa 0x113c23a844d07ee) (w 0x2dc0638b810016 0x131c35f857b0916 0x5bc3f141cb8362 0x3bc3fa43bb904a)))) (q (q (q (w 0x90c7b840ef82de 0x3bc41b85e50bd2 0x16fc5c7895481df 0x18541b8813d0dd2) (w 0x12d470780ef0776 0x2c226832902c2 0x6c40638b8108ea 0x16ec00881cb0962)) (q (w 0x3be35f84c3098e 0x42c5608a070a09 0x1e547c1889b06aa 0x20bc47589051d02) (w 0x11d422683f701de 0x1fc0638b810016 0x15ec24581cb02c2 0x1afc2dd84b1096a))) (q (q (w 0x3be0d884c3098e 0x131c077800b1555 0x445c78a6481df 0x4f607784990ab6) (w 0x124c09e8aa50d49 0x2c78e413d8316 0x72e347883c8363 0x3bc09e84c70361)) (q (w 0x3c74722844a81df 0x62c07784c70016 0x221c7a9892c827b 0x98c2f28e8d1066) (w 0x1a442b18593073e 0x12d423884730916 0x26a4078846b092a 0x26a408e86070316)))))))) (q (q (q (q (q (q (q (w 0x6c6225844d1556 0x20dc3e98bd31179 0x11c42398ee30bd2 0x6c40f1869f0d2e) (w 0x4f4005844b018e 0x131c2bd80b70022 0x26ba077c0cd01de 0x4f60c584c509ca)) (q (w 0x13220d8c0ef08dd 0x165c737424381de 0xeee24d8128873f 0x11360c58c1316c9) (w 0x26b21e1c18b0785 0x62c4c7446f8316 0x11ae0c5846a898b 0x2c82264c18b15e5))) (q (q (w 0x62c4d745098316 0x73e0c581ce8afb 0x252a2c9c18b1825 0x62c5fe45bb8316) (w 0x18a60c586288c0f 0x303a35fc18b17c1 0x62c29f46e98316 0x1d260c58c0c8a7f)) (q (w 0xf923cac18b17c9 0x62c29a43e58316 0x1ef60c589d48a6b 0x313a3efc18b18dd) (w 0x62c65d47ef8316 0x204e0c58aa49007 0x344a418c18b16f9 0x62c69148598316)))) (q (q (q (w 0x22160c58d2890d3 0x392a396c18b0e59 0x62c3bc489f8316 0x23760c58afa8ef3) (w 0x1e8a223c18b088d 0x62c75f47a38316 0x23fe0c58d1891df 0x12da487c18b1d95)) (q (w 0x62c14f44b78316 0x1eae0c587aa853f 0x3432489c18b15b9 0x62c4b549178316) (w 0x13d60c584f4923f 0x2a223dc18b08f5 0x62c6fe40a98316 0x1b5e0c586d69263))) (q (q (w 0x3dba49bc18b199d 0x62c039493d8316 0x24fe0c58e3a80e7 0x3db24a5c18b1859) (w 0x62c674495b8316 0x23de0c588f692d3 0x2002033c18b00cd 0x62c1dc48018316)) (q (w 0x25ae0c58fb88773 0x68a167c18b059d 0x62c05341a38316 0xfc60c583f0814f) (w 0x24120c5c18b19bd 0x25de481869d0bc6 0x24144c2c5e31205 0x35c0bf80d8931f))))) (q (q (q (q (w 0x15b40ce417f882a 0x3f542f989b6882b 0xa54518499b83c6 0xeb41d78b34934f) (w 0x2d7c0778e469357 0x26be34a88d2935b 0x23124d8c68f11a9 0x134c4d649b78bda)) (q (w 0x274e2c989ac937f 0x1bc0dc8617148d 0x26de4db8fd513ab 0x206c65f85a904bd) (w 0x97e24c85390c5e 0x16a67998c1b1129 0x26ac12f8f1b118d 0x16a438f8a030f66))) (q (q (w 0x22b446988d50626 0xeac34e86950d1e 0x23244db88cd075a 0x1a74456425f8d36) (w 0x1a6c464825f02ea 0x14e43b388f684bf 0x206e61c84468c5f 0x277e1d683af1575)) (q (w 0x125a4f0c62f1359 0x68a24bc3ad0756 0x206a0d1c53917ee 0x206e20189ad079e) (w 0x26dc46685f5118a 0x16924f1c25f10be 0x232419489ef8a32 0x1a3c26284c911aa)))) (q (q (q (w 0x332426983ad0756 0x23341e789ad0d3a 0x278c4638149136e 0x278c2fa88c493c7) (w 0x231212fc25f10be 0x22442f85f513c2 0x26dc466825f1052 0x3da41f9834093c7)) (q (w 0x30c39486b5041e 0x17243f3874f08c2 0x146435b875d09fa 0x234c46488d506ba) (w 0x1a5434d868f115a 0x20a41d683ab0d3a 0x14e431a88c704be 0x225417589b7119a))) (q (q (w 0x2142d443f393c6 0x26b446285f510be 0x1ca43cb866109a6 0x26ac31c878f0f66) (w 0x22b446988d50626 0xfcc34e86950d1e 0x26dc466825f1052 0x20a43068808810b)) (q (w 0x31240ba8181112a 0x217c2c487e70b52 0x17cc32f8719119a 0x1ca438787970bd6) (w 0x26ac31c878f0f66 0x1ba4462425f8626 0xfce2f985f110be 0x1ade1d683ab1e35)))))) (q (q (q (q (q (w 0x280c35b8679118d 0x17cc42f85a90e3e 0x1a6c464869d115a 0x20a40ba868f11aa) (w 0x1a7445684d307e6 0x181a1f9c69b1192 0x126420189a115d2 0x20a476887c48ebb)) (q (w 0x16940ba81890336 0x23143ae88c70a32 0x20242f985f110be 0xeb41d583f312c2) (w 0x1a6c464869d115a 0x23320cdc68f11aa 0x97c465819b0bd6 0x234c46488d50626))) (q (q (w 0x1a5434d868f115a 0x21604288cb0d3a 0x125c2828f291051 0x171c07b867684bf) (w 0x97a1f9c4030f2a 0x24fa12fc3ad0756 0x125e29c89ad0c5a 0x100c29a8f1303f5)) (q (w 0x17a442f41fb8932 0x15f229ac085119e 0x1afa316c06f07a2 0x24fe30a867780de) (w 0x21446785e51195 0x175c0f881ce936f 0x14e407a821b0ca2 0x7c629c8d7081eb)))) (q (q (q (w 0x1e344db853513be 0x179c46285e3119a 0x22522ebc085119e 0x233446285d71796) (w 0x21446785e30bce 0x23322ebc535136e 0x233c5e586518bc6 0x277e29a89b7010a)) (q (w 0x89c12f80cd1051 0x1bc1e98aab118e 0x10dc12583ad075e 0x225415785e3119a) (w 0x14d404288cf13be 0x97e2eb874d136e 0x231201fc03f0991 0x233c12f85d78bce))) (q (q (w 0x35c429a425f810a 0x175c4db825f0a72 0x233c3288085119e 0x3f544664085810a) (w 0x14d624c8bfa84bf 0x233a2ebc08510f6 0x175c465869b0bca 0x19462f988ca8baf)) (q (w 0x23124dbc5e7119d 0x21ec24c89b71f96 0xc840cd49b7810a 0x164c26288d30fce) (w 0x68c33c84011196 0x21ec16888ad136e 0x23a0cdc7a5010a 0x108421387c5053e))))) (q (q (q (q (w 0x101c329862b0012 0x15b426984d1118a 0x2fec33c80d11f96 0x2324042887b0bbe) (w 0x1e944db88290bae 0x66c24c850d01ee 0x21a429b8116811f 0x2b8c068872d0b72)) (q (w 0x23c24c808510f6 0xc244b089b0811f 0x4442698b771012 0x33c39686f309a2) (w 0xb444568499011e 0x175c464808510f6 0x1a6c464408f936e 0xa7e148826a8337))) (q (q (w 0x1a3c32c82b9039d 0x14e40538cbf1686 0x17b42fa88cd10be 0x1a54462808510f6) (w 0x7ac0934407935a 0x109e042887b07aa 0x87c44682dd1109 0x14de15c81c91452)) (q (w 0x2d6c053888d043d 0x130c28d84b905c2 0x87e0e482b90a6e 0xb860428ec510f5) (w 0xb842dc84c30da1 0x17b47ea88c503ce 0x21443d821f0cae 0x87e21388cd080e)))) (q (q (q (w 0x66a170cd330cd1 0x274438f8a030d6e 0x9bc14582e1112a 0x79c05382670612) (w 0x21443d82d1115a 0x3f5446a808f118e 0x1a5421388cd043e 0x19dc42f419b8d1e)) (q (w 0x3442f885f3118a 0x66c465808510f6 0x21ec2f381348337 0x87e0cd88cf010a) (w 0x3242758e471195 0x5b446487e70bca 0xeb41d58f2f02ea 0x21443d82d1115a))) (q (q (w 0x66c467808f118e 0x23e462821f112a 0x134047806d1051 0x3443a4408f918a) (w 0x23c2f288cb043f 0x233c042887b118a 0x66c46785e70336 0x5442e84ce811f)) (q (w 0x444087865515c6 0x21443d80cf011e 0x235426989ee8337 0x206c34789ad118e) (w 0x17cc46688cf1196 0x1c442f8fd50bd2 0x2252170c3ad0756 0x1cf446a83091dee))))))) (q (q (q (q (q (q (w 0x10fc3478d010112 0x115c46788cb10be 0x23142f385f10bea 0x5840c687c505c2) (w 0x66c4e58159009a 0x22b41d583a9019e 0x2324042887b05a2 0x66e170874882b3)) (q (w 0x28a442f85f5118a 0xb86042887b019e 0x79417e83250c8d 0x5742f288cf02b2) (w 0x17cc42f80cf00e2 0x17c4462808510f6 0x13d41488dda864b 0x231442f8071064a))) (q (q (w 0x17c42f988cf119a 0x21443d85e50bd6 0xc9417088ca864b 0x22b40ac88090302) (w 0x2324042887b05a2 0x21ec067819a85c3 0xc242d4419b810a 0x217c3478c2511aa)) (q (w 0x17b42fa88cf119a 0x33c0cd88c50bce 0x21443d82d1115a 0x173c1f988948337) (w 0x14144638115129e 0x33c0388a2b01ee 0x17cc46688c510be 0x232c2b785eb0be2)))) (q (q (q (w 0x1ca435a874d0336 0xaa4312878f0f1a 0x564404818105c2 0x22b41d683af0756) (w 0x23c042887b05a2 0xd6c71841599192 0x2cac31c89ae8303 0xeac34788d50a32)) (q (w 0x232404783ad075e 0x100c65889188337 0x23c2b7819b118e 0x17ac46685e5119e) (w 0x17cc42f85f1118a 0xb86042887b1196 0x32fc3058aa3022d 0x3cdc65885c10b8e))) (q (q (w 0x5640cd88c70806 0x1794467808f0ade 0x17cc42f85eb119a 0x21443d82e10af6) (w 0x66e46585f1118a 0xb8605b804d0e91 0xc9620085090a19 0x28421adc8dd0c0e)) (q (w 0xb0a1d4c9ad0b76 0x30640f58a591036 0x21ec2fa88c51f92 0xb0e0cd808f010a) (w 0x17d44628303011d 0x34443d42c38586 0x97a161c2c3010a 0x231212fc2c30496))))) (q (q (q (q (w 0x16d42ad85ed171e 0x97c42f81e7011e 0xb0e042887b0336 0x34433183091849) (w 0x26b44ca84d30b36 0x350c3e243ab83ce 0x30946d680b7052e 0x22b40ac882902ea)) (q (w 0x2324042887b05a2 0x16a44d843f38336 0x179c46783f30612 0x22b40ac882902ea) (w 0x2324042887b05a2 0xb0c466825f10be 0x234c0688c2282b3 0x2e3c4d689950756))) (q (q (w 0x1b843cb8159118a 0x18943c787b30e52 0x23c1d683af0552 0x66c12f885f03ce) (w 0x21ec647808510f6 0x56612f885f010a 0x66e1e78ec91359 0x11c4371890f1421)) (q (w 0x233c46688c504bf 0x5642f485ef0bea 0xb0e42f865110be 0x1e5c46283ab1195) (w 0x26ac3d985e70bca 0x1a4446788d311aa 0x21443d869b0d2e 0x2161618159011e)))) (q (q (q (w 0x49c29c885b1311 0xf0a047c6970d36 0xffc1e141598796 0x23e1ea808e8587) (w 0xeae02c8109029d 0xa8a14fc1dd053d 0xb5a1d6cb23047a 0xd1c3c880630002)) (q (w 0x70c1c482050226 0x11412583ad038a 0x1a6c34881a709d2 0x2eec6f68b22840b) (w 0x92c0d3869b040a 0x16e20d3c045077a 0x73c0ef820581a2 0x77e362837306ee))) (q (q (w 0xc141cb82fb167d 0x255c184871f05fe 0x134137814f12e6 0x25c10d89a904ce) (w 0xd3217fc1e70496 0x18f45a843479d82 0x165a1bbc6630cc2 0x2f0400885090b4e)) (q (w 0x2a821c4cb6507aa 0xeb65d984031dc2 0x124c46e84010785 0x30645fd81eb03ae) (w 0xebe08a886283af 0xfce066805f02bd 0x15746498a79039d 0x1a347a444078436)))))) (q (q (q (q (q (w 0x10fe25e83c2884f 0x1602238c06d0d7d 0x2c9448044b98806 0x24142f385e511b2) (w 0x1f0c0b5882689d3 0x3b920b5c1710fca 0x27a433e41719322 0x3cf2284c5191c0e)) (q (w 0x2e1a29bc18912e2 0x157604285170a2a 0x17d47bf85a511ad 0x5744e04207840e) (w 0x1a74103816117f2 0x18a42e885e107ee 0x18a434781e3011e 0x1c24584990cda))) (q (q (w 0x227c2e6812709a2 0x17dc269863311ee 0x2f041ea8c5516b2 0x32a445842078a72) (w 0x15ac268457b9166 0x16065e083d50b22 0xbd42d4c0b70e91 0x94c1cc871f0e0e)) (q (w 0x25c22dcc04d04b2 0x113c36b85570c8a 0x13142728b6d120a 0x391c1e784d309d6) (w 0xe3c05b80bb0fea 0x27ec52f45cd9116 0x16e42e685d182a2 0x3d24445824b14d2)))) (q (q (q (w 0x20522dcc981071e 0x243442688330056 0x17360428901125a 0x175e1798a270299) (w 0x49a2f0cc5117e1 0x17de103801107aa 0x22f22a8c55115b5 0x3892305c9050d3e)) (q (w 0x17dc1ea800b0aa2 0x18ce2fb81648c53 0x238c3a4806f1fa9 0x17dc49786290c66) (w 0x34bc6628a0a8c53 0x5947378ddd03c6 0x15f2319c4f1086e 0x255424b83cf0f22))) (q (q (w 0xf3c42d463d94d2 0x238c316863c8c8f 0x2372316c4e50c66 0x18b4089860719b6) (w 0x131427783710342 0x2f0435f8e6e8343 0x6860d080c7130e 0x18b64d684f10401)) (q (w 0x19c2319c2931179 0x18f61ea81eb01a2 0x19464aa893f1cdd 0x182a329ca2903c5) (w 0x206441b8fa702d2 0xc5c0b78b688c17 0x13b40c58939120a 0x2412276c51309a6))))) (q (q (q (q (w 0x20dc305816f0a5e 0x21441f822c8cd3 0x19b631b8680845b 0x2412338c76f0b45) (w 0x1ade227846b0aaa 0x3d5a362c67b1271 0x5b618880bb02da 0x2992073c0e70ef9)) (q (w 0x1b46224874907fe 0x1cf628c89f91835 0x3de23b7c48b178d 0x24ea3bec8a51e9e) (w 0x3f0c4b947c38d22 0x1f1641b81e31592 0x3d3c3f3c2af0bad 0x191c5324809914a))) (q (q (w 0xf6c2ae46479c4a 0x198c2a98e070596 0x255c4bc87550cc2 0x53427b85d70db6) (w 0x1aae04286aa8abb 0x1cc2356c0850d59 0x2141da4731810a 0x1cd60428734876b)) (q (w 0x1cda380c0850e01 0x2143514737810a 0x1bee04286fa8d47 0x1e0a414c08510e9) (w 0x21401e4783810a 0xa6e042829a807b 0x35a242fc0851acd 0x2140154863810a)))) (q (q (q (w 0x21a60428da48057 0x2cf243ac0851b39 0x214050487b810a 0x128604284a08143) (w 0x1720fac08503e9 0x2147c8405d810a 0x20fe042883e911b 0x64244ac0851bc1)) (q (w 0x2142b94191810a 0x216042817e8ae7 0xe520bfc08912a9 0x10a4218489f8e3e) (w 0x1f4c0d48bf90f4a 0x246c26289050c56 0x238c33c84d30bbe 0x1264268800915ea))) (q (q (w 0x10c66328f868353 0x12fa456c67909a6 0x22b448287790ada 0x1fd461489570eaa) (w 0x222c26883d50352 0x6a633c849905a2 0x1d5434f84311209 0x6a405b814d12ae)) (q (w 0x46433c860b09a6 0x6a60a480f71032 0x24e44b283170ab9 0x24542a5869902de) (w 0x2ec3fa82d11116 0x1a7c48281a10fea 0x222c0d4811311ea 0x5fa0d4c0f705a2))))))))) (q (q (q (q (q (q (q (q (w 0x6a441b81150c52 0xf444be857c82ff 0x25543ef8e988353 0x10c6314817f11a2) (w 0x146c38782a905e5 0x13b42a986370ebe 0x241449c8669062e 0x62c22687f5106e)) (q (w 0x31c06685131062 0x143457684d3016e 0x126433c85110e5a 0xb44445817f0862) (w 0x275c017814c82ff 0x1ca437086cd03ea 0x1fd42a98a9b0ebe 0x31c289844d1116))) (q (q (w 0x143457680b701a2 0x126442889150e5a 0x7d60ba867909a6 0x1d5406b81210aa5) (w 0x30a436d89570d92 0x5d418880bb1df2 0x13441ea8e6e8243 0x1fd40638af50863)) (q (w 0x3dc08988190242 0x24140bf88bd03ea 0x814445867909a6 0x20da0bfc49915c6) (w 0x5fe2ef817f075e 0x1e943bc83fd1c49 0x5fc33c818b0992 0x5d4306883682ff)))) (q (q (q (w 0x241445e842f1c12 0x7d61038e2482eb 0x133c1e886291cdd 0x7d4737420582fe) (w 0x18a461b81a883eb 0x6a60bf820503ea 0x18a44aa86151e39 0x6a40bf80130016)) (q (w 0x39bc07a8e2482ff 0x238c6e3817f01eb 0xb4404e417f82fe 0x6a60a48e80813b) (w 0x34f20fac11f1c7d 0x6a41ba42058292 0xdd60b984548353 0x195211fc1c9047d))) (q (q (w 0x16c42ed43af83d6 0xb443ea82a6885f 0x228c7b48932889b 0x115649a88891176) (w 0xbda25fcbbf1a75 0x12fc0f144ed8562 0x144624c850c897f 0x18ec15886a30e01)) (q (w 0x15ac5fd42b185e6 0x122c797457d8ada 0x70c6d4842e8b63 0x3644508821d0d2a) (w 0x70e1ff83b708ce 0x155a217c5e91275 0x1d4675818912e2 0x7cc11282c68313))))) (q (q (q (q (w 0x176e0308b40858f 0x36a42d983b70809 0x1a6c5c48fc50d2e 0x13fc133856f0b2e) (w 0x3c0f285bd0436 0x23a202c06f0016 0x2c2028ef5075e 0x19542ef808f80de)) (q (w 0x73a1d7c00b03ca 0x3f4c0ec893d068e 0xbfc518434783ca 0x250c1a8856f01ee) (w 0x2a4348823d025e 0x1bc0358c8d039e 0x23c1a38aef09fe 0x99c03082d10016))) (q (q (w 0x33cc0f283af0436 0xc1410181ce8017 0xb54647408f84d6 0xc140f28c91011e) (w 0x3440f2800b1352 0x23e06886be8017 0xbfe19e8035067d 0x20221a3cd99072d)) (q (w 0x20221d7c3110176 0xc45fa44058b52 0x3d2411d88a489ff 0x19da11dc38f05d6) (w 0x18360a6860b816e 0x8ec56087170d66 0x389211dcf4f114a 0x1fd42ad8a650c5a)))) (q (q (q (w 0x2c3c2744615875e 0x1414324848b02aa 0x17c41d5843d0d5a 0x2f405b814f055e) (w 0x8ec4714155829a 0x23d4428822502aa 0x199438a878b0e9a 0xc2c1c782eb1e92)) (q (w 0x78c388871f072a 0x1c5c359814f04a6 0x3d3c45283471582 0x8ee027887482ab) (w 0xc2c0aa86a7050a 0x5341ca8253061e 0x1c44359871f029e 0x245456083470e2e))) (q (q (w 0x5567a788a510a2 0x24ec1c782eb084d 0x22942da815506ba 0xf7428b84a0884f) (w 0x36406b85530aae 0xbc38686cb13ea 0x5bc23b82f30bae 0x424042402f8176)) (q (w 0x27d40a685530aae 0x2ec0b786cb0d66 0x145c30e8b28810b 0x1a8c1da82b50212) (w 0x2b436086c30dfe 0x35c1f1809b095a 0x26e165816f01b2 0x145c1ed82b10141)))))) (q (q (q (q (q (w 0x5342a985570212 0x1b1c36689570ebe 0x1c6433182cb0136 0xbc042879f0e1a) (w 0xbe26e816f0176 0x2163e781850fe1 0x26e47383170fd1 0x2b603580611a89)) (q (w 0x7a40ae85e51ee1 0x1fd4056826b197a 0x2b61cd81610d3a 0x35e03280710f8d) (w 0x179c7d740d999ce 0x152c0b0832b01b2 0xe8a06cc18501a6 0x1941be83a70022))) (q (q (w 0x13d2158c4371f76 0x248c7118e090c36 0x10dc032818701a6 0x1a7449342b58bce) (w 0x85c0b242cb83ba 0xad416581cf0d3a 0x61c0b082690562 0x179c2f880d900ca)) (q (w 0xac614b863282cb 0x59440385591029 0x5ec2f885e70562 0x1c720b2c0d9030e) (w 0x7a454f417b8022 0x3e14457417b82f6 0x3640b2817b056b 0xad206cc18702c2)))) (q (q (q (w 0x9ac14982b10bce 0x2120b2c16100ca 0x1f4c34c85e51ac6 0x35c3e3826b052a) (w 0x3640b2832b030a 0x216069854b030e 0x1f4c14a806b04d5 0x59419580850bce)) (q (w 0x614069854b01b2 0x1a745184085830e 0x35e149826b00d2 0x35c0f4895d1ee1) (w 0x152c04283291a8a 0xca2042c16f01a6 0x78c2f480d31cb6 0x238c066871c81a7))) (q (q (w 0x78c2f485f50d3a 0x152c0b7808501a6 0x22e423a8c3a81af 0x61c06b8a5d117a) (w 0x34c0f185f30bd2 0x35e2a5816f010a 0x3660368161032d 0x17d406980d70f8e)) (q (w 0x6140b7808503c6 0x179c72b40858a96 0x78a069c9ed0fd2 0x364069806b1c5e) (w 0x1f1a069c08502c2 0x28c40b987d30bce 0x20da06bc0d30d3a 0x358a06cc7d302e6))))) (q (q (q (q (w 0x5cc3e781658d32 0x17a40f185e501ae 0x5be069869d01b2 0x78c0b781651065) (w 0x1a7406c85e90bca 0x51a069c0d301ae 0x150206bc043070a 0x19842cd86391866)) (q (w 0x156c38387970cc6 0x26b42b0896a81b3 0x1ddc2f386c482cb 0x5ee793888a82df) (w 0x22ba0c2c5870c41 0x61e1ae810b129a 0x3a0a0cbc0bb0bad 0xac67bf8e770be2))) (q (q (w 0x2ec428c854f1efd 0xb2e18b8196856b 0xd0a0d6c1ad1849 0xb2a1cdc9cd1566) (w 0x276c33243a3855e 0x21d40c843db9582 0x27d41d58b450323 0x146442b89210d66)) (q (w 0x273469f83428757 0x31221eec70d0e2e 0x5421f1c20f0966 0x1554380843b10ea) (w 0x10f635989f51df6 0x1c9c3cf84a90731 0x42c449443d887a 0xa1c4e044779162)))) (q (q (q (w 0x6c16f42878512 0x37fc41242df818e 0x12a614984868943 0x17a40f182930159) (w 0x395c042854b1a8a 0x358c0f14085810a 0x2145cf80d2815b 0x1e442fb408582c2)) (q (w 0x78c5358f7d095b 0x43c088880b00d6 0x43e0b0815b010a 0x8ba0adc6930715) (w 0x3340ae871d00ca 0x43c40781770f96 0x19604281ab02c2 0x192087cba304c5))) (q (q (w 0x16fc13440658d3e 0x64c4e98adb0402 0x179446c890100d2 0x356a0bbc9050bce) (w 0x1a740bb4193823a 0x35140d489770526 0x19404281610d3e 0x5de74881e280cb)) (q (w 0x1a7c34e808500ca 0x216263812680cb 0x25421087950f21 0x13bc26280450116) (w 0x416c408b804a 0x11ec04586570353 0x4fc27884c508d2 0x3cc058813b026e))))))) (q (q (q (q (q (q (w 0xafc06380eb025a 0x9419a8da70706 0x1940e2829d0dda 0x28ba012c16105a2) (w 0x261a045c37d06fe 0x4de021814701ca 0x19209dc3a71296 0x144c09d8f9b1296)) (q (w 0x4ee0328161074e 0x4fe1be837f039d 0x4fa09dc0250276 0x940e7413f804a) (w 0x58409f83a70662 0x181c09b422f80ca 0xa7600d84bd185e 0x4fc1d38065045e))) (q (q (w 0x14fc0c9413f82c2 0x3e0c2668cc10962 0x3a42dd8c5c8327 0x3a67c18193098a) (w 0x4e41dd86d70129 0x4746f38d108327 0x126c0c9869305ae 0x2c407280e1099a)) (q (w 0xcc44ec833701d2 0x1a7c06382d1074e 0x4fc012816100ca 0xabc5538e2681c3) (w 0x1a6416b40e98216 0x22c6388d1101d2 0xdfc5f48e151392 0x3841aa838306fa)))) (q (q (q (w 0xb4403f813b027e 0x1e44617408b804a 0x4a409b40e18036 0x31c00d8937185e) (w 0xa741b88e6301c2 0x398c1b88331039e 0x940b080650116 0x2bc0638b52804b)) (q (w 0x17a4150408b8662 0x78c0b080650116 0xaca012c0250526 0x5a46a3408b8916) (w 0x1332070c32d1902 0x1cea05ac0b51bf6 0x236448180e980d2 0x17a42f385e303c6))) (q (q (w 0x5a434e8137920a 0x19401286ed01c2 0x94131413b8d3e 0x3a40f1413b8276) (w 0x20dc5188a4b0bd2 0x1bb4070813b0d3a 0x3a634f802500ca 0x4ee41d8a930f0d)) (q (w 0x178c2b385c31069 0x1a7434c88370276 0x1a74399413f855e 0x1284293813f0327) (w 0xdbc11c82450d76 0xd54168807f0702 0x1ff434f882f01d2 0xe740ad413f804a))))) (q (q (q (q (w 0x4fe09f80e9004a 0x17944808d2f090d 0x5a448285e31206 0x384349838b04c6) (w 0x1a7c01280e9027e 0x5a413140e18d3a 0x1a7409b813f004a 0x2062070c69f01c2)) (q (w 0x3a6482883702d2 0x20b42b38d7f03c5 0x43c09d85e91462 0x178c41a883b055e) (w 0x209439983630a4e 0x3a4168807f105e 0x1aec34c82630d3a 0x1fe012869f0d26))) (q (q (w 0x17940f185591201 0x98c03f81690bd2 0x1a7c012869d01d2 0x74c6cf862080ff) (w 0xe9c25480e8821f 0xcc403f836d0d3a 0x1940b0802501c2 0x1a7415240258d3e)) (q (w 0xdf41d381c9038a 0x945a681610662 0x26b203fc0650d3e 0x1342070c749027a) (w 0xfc430383bb0012 0x31c25e867701d6 0x25dc0b987d081d3 0x68451e89a70bc6)))) (q (q (q (w 0x1a740638677074e 0x12c0a384330ed6 0x2bc198807f01d2 0xdf40b081c900ca) (w 0x12e34f8025169a 0x88c3d2856f048d 0x282c3b5804b023a 0x5040a380070006)) (q (w 0x12f407480eb0b66 0x1a7434c8693018e 0xcc4057837d00fe 0x1940b081c50392) (w 0x12e34f8025169a 0x31c4a58021039d 0x131457280ec8043 0x51c0638021008e))) (q (q (w 0x945a6806502c2 0x82023c04b0d3e 0x1940b0804706fe 0x12c34f8025169a) (w 0x13bc06380228043 0x1940b086070047 0x8434f8025169a 0x121479183a0808f)) (q (w 0x1314267407f920a 0x3a606383d10846 0x11c07480d300fd 0x1a7c01280650042) (w 0x31c03240218d3a 0x58457280f2808f 0x3a4203fc04700ca 0x78c074c69d01a6)))))) (q (q (q (q (q (w 0xdfc0b083a7050e 0x945a6804b039e 0x94074404b8d3e 0x16fc46e40e98d3e) (w 0x9ac2d78c55095a 0x76c5a6820d04ce 0x11c34c869d12ee 0x4b403f80e309de)) (q (w 0xa340108161074e 0x19402580e903c6 0x11e34f8025169a 0x11c012c02501a5) (w 0x24044d688d8808f 0x9448285e50bce 0x1a7c032804701ca 0x3252010c69d0042))) (q (q (w 0x27b4061806b1552 0x19401081610d3a 0x14043a58a968043 0x2ce42fa8ef2804b) (w 0x31d40f180cd0042 0x1b4007805f02c2 0x133c42e84d0808f 0x584023815c8097)) (q (w 0x1a6c6ee4047819a 0x1b419581e300cb 0x847b3805f00d6 0x181a023c0cd008e) (w 0x841948aff097a 0x31c59c407f808e 0x14bc4898163079a 0x1fe023802100fe)))) (q (q (q (w 0x78c05981a714c1 0x23404a80611bda 0x132402284e10d36 0x1594275816302d6) (w 0x11c010816100fe 0x1147df853c81a7 0x82c004839e81c7 0x5ac5c080d3000e)) (q (w 0x1a6c34b856509d6 0x1fc023802102c2 0x78c2fa8c3e80ff 0x114046806100c6) (w 0x6c57f8161098a 0x1fc19480639382 0x2a12069c021008e 0x10c1e181cf079a))) (q (q (w 0x261c04640e9808a 0x3cc05880e9026f 0x6c06982df01da 0xca457f89c1018e) (w 0x11c010816100fe 0x34e0b08b8280ff 0x27042b284bd123d 0x11c010816101a6)) (q (w 0x247c00f813681a7 0x34c194816b0aca 0x34e023802102c2 0xfd43718123059d) (w 0x14ec48f83cd003e 0x584194816b0aca 0x7e03f80470042 0x159448f81390045))))) (q (q (q (q (w 0x3b405880e88047 0x270400d82df01e6 0x34c00f80c70046 0x7e023802102c2) (w 0x4bc063801b0169 0x840b0801f02c6 0x3a74480401f808e 0x7c27580628047)) (q (w 0x14f2031c021008e 0x78c6f681a70166 0x1384046809500c2 0x1a6c0b58045122e) (w 0x584194801f0992 0x11c010806302c6 0x102c2ee8434811b 0x73c071811d1352))) (q (q (w 0xc591823f0546 0x2e04046801d000e 0x132448b80450d36 0x58c0b5869109c2) (w 0x1fc00f80630652 0xe023802102c2 0x840b58b391381 0x7e0028009008e)) (q (w 0x6c1948af11005 0x840048005003e 0x39ba002c003008e 0x33546e340099782) (w 0x3cc42b7859707da 0x2400980111c4a 0x124c24a84b5173a 0x1a442048b65130e)))) (q (q (q (w 0x11cc240891f09c2 0x1a5c23e880308f2 0x840b0816302d6 0x24c2004c003008e) (w 0x46135826d0406 0x2c45e0846b1cdd 0x58427580c701da 0x2434d8003000a)) (q (w 0x2406384eb016a 0x371a004c00502c2 0x261c26780150022 0x3b405886d7187e) (w 0xc0b082df01e6 0x31c4e08aff000a 0x8402380090652 0x32e42cb89548037))) (q (q (w 0xb740e7820303fe 0x39433980d7028e 0x10b42dd8aff02c2 0x139423d86a1098a) (w 0x6c27880031382 0x8400480470652 0x15a40a281a8803f 0xe143ca81cf0936)) (q (w 0x1b5c096868706f6 0x270423d86a1085a 0x2bfc0b080eb015e 0x17940ba40638652) (w 0x126442d81430046 0x18c34585470ae2 0x130400f80eb015e 0x31c57f800502c2)))))))) (q (q (q (q (q (q (w 0x10b423783eb0b76 0x11ec35084c50856 0x13c400189c109ca 0x2402383290036) (w 0x1b5c06384310042 0xca400d84e508f6 0x8402380091382 0x1a6c71240038006)) (q (w 0x260d88ad4800b 0x6e1848d090dbd 0x78a00fc06903c5 0xf141e14021852e) (w 0x11e0c68b9e8047 0x18e26787ef09a1 0x17944708d631249 0x1a6434e892f0bce))) (q (q (w 0xa2c0f1407f9c6a 0x25610a81e2811b 0x22ca057c5ad03c5 0x14645b4405780ae) (w 0xac47768e768163 0x2d61d88e068167 0x78a059c0b31d59 0x4cc0f140d3928e)) (q (w 0x38e20381e281af 0x2972072cf3303c5 0x23aa074c1e30726 0xe441f040eb92fe) (w 0x47607b8b1a81db 0x3122091c66b1cd9 0x4b62cd866312ea 0x20ec778897b106d)))) (q (q (q (w 0x1b840a8412f904e 0x4de0088c248267 0x4e649d85e31269 0x22a441d8b0d0fad) (w 0x4f66cb81b48277 0x4de0f381ad026d 0x195209fc0b7040d 0xbe432c41418192)) (q (w 0x29c0a1c539040e 0x25041ae8ac0828b 0x2a2a0adc8c1111e 0x81467e815d816e) (w 0x58e05b865482c3 0x2d240f387c106ea 0x226c34788ab0a32 0x24242ca894c82d3))) (q (q (w 0x242c0a08dd482d7 0xc2406d4173886e 0x1b6438989590306 0xaa464740db92ce) (w 0xa5c133820f0686 0x1c4c3aa80db02e6 0x644b386d912ae 0x5a4085868f03ce)) (q (w 0x79c0b185f503c6 0x25320b1c5f503c6 0x10f20b4cb331bf2 0xd9c08484d909aa) (w 0x29fc4a68b6906ca 0x1a3c45586390a32 0x224c45488771abe 0x160c44d889d1086))))) (q (q (q (q (w 0x7bc09e41738bf2 0x1c9c38683991892 0x175c1ac83570756 0x2244157831307b6) (w 0x253428c88571242 0xf6a09ec10b0bea 0x242c440817586ba 0x253209ec10b027a)) (q (w 0x22cc461818d8a32 0x1a3c0b5813d0343 0x160c0b181730216 0x57406d41638006) (w 0x58a06dc10b06ba 0x36c2a0415d8d36 0x25c3478145137a 0x17dc451416383c6))) (q (q (w 0x22420b9c15d0bda 0x15720c6c881031a 0x248470d87fb0176 0x81c04286dc834f) (w 0x4fc29c8a2503a2 0x6a6189810b010b 0x5a62f6843702d1 0x6340b481a90341)) (q (w 0x5cc085868f02d6 0x10dc2fa815d02c6 0x11020aec0030d36 0x23e43f58c9b0642) (w 0x15cc08f816082c7 0x137c26b89570f52 0x306c50e871f0e42 0x3143f581630642)))) (q (q (q (w 0x1a3c47d863906ba 0x31647c889911da 0x7d441488630ae5 0xf6c1ef84a50f52) (w 0x55c50e8a7f0e42 0x23ec31c8f6906ba 0x31443f83130d1e 0x23e444c88ed1092)) (q (w 0x52434d8e36823f 0x58408f85f682c3 0x78c0ae88b11602 0x259a08fc4370bea) (w 0x3da4474415d85c2 0x22bc44b88e710fa 0x5060a08e1282c3 0x228c040c0811fa9))) (q (q (w 0x174c2bf41698ab6 0x2ec3fc416b809a 0x134c48484f7098a 0x36c1ed887c82e7) (w 0x239c47480e906ba 0x52445788971dd6 0x131420689b88343 0x2da41b28ec7063e)) (q (w 0x142428c83b3046a 0x26b412f84d31136 0x16d445488430bf2 0x22ac0b488a90c72) (w 0x47c34781a11126 0x379406d81e282d3 0x11d47e68b1a8353 0x6b451741b1889e)))))) (q (q (q (q (q (w 0x292406d83e901a2 0x112a06dc3cf03ce 0x78c6f281b1095a 0x134c1e7810b01b6) (w 0x6a448540db935a 0x34459240db81b6 0x230c2bd848b035b 0x26b4269810b01b6)) (q (w 0x6a449a40db84be 0x36c2ad80811176 0x47c34781a102d2 0x1a6c058889a8103) (w 0x18e445489ad09a6 0x6844548d5f1156 0x2c6040811f0d1e 0x1c5c359815d1315))) (q (q (w 0x2db206dc10b02b6 0x57627284c51026 0x5743f241698ff6 0x3e41d1816902ea) (w 0x27320aec9ad079e 0x1e8206cc31301b2 0x38432e804d12a6 0x36446187e50c72)) (q (w 0x2e3c61981d10b36 0x3e42ad82af0746 0x36c4d6815d09a6 0x68404080b10216) (w 0x2362040c11f0d1e 0x6a447440b18d36 0x3dfc05840d9915e 0x1c8409f88e10666)))) (q (q (q (w 0x36479a816112b2 0x225c77588e906ba 0x20408f8149115e 0x3b147ea40d98d1e) (w 0x20406c89e11146 0x1342d88b9282bb 0x112c1db83bd07ee 0x6861e78b9b1422)) (q (w 0x2c9405b84f714d5 0x6842278813092a 0x1a6c4d684d30216 0x3644f08ec503c6) (w 0x18620aec15d0102 0x166c4098447084a 0x198c27284c504de 0x1ca44bc87e30732))) (q (q (w 0x25843af8759005e 0x210c44e84d31c0e 0x22ac43b8d5f100a 0x1c6a0d0c8931152) (w 0x256448541b1879e 0x3b8c59280b709ee 0x119c40984c5092a 0x26b426981b1089e)) (q (w 0x2f420e2c69b0216 0x1464245844f134a 0x134c459857b0362 0x1a6c461810b135a) (w 0x26b41e781a1038a 0x57406c868f0102 0x3cbc2458ca68363 0x284422583f7009a))))) (q (q (q (q (w 0x106445941c5879e 0x2c9405b87dd12b2 0x204c26284951dc6 0x714227847508ce) (w 0x68434d89ad03c6 0x1a3c04089ad079e 0x2060ae81b101b2 0x1314272807316d9)) (q (w 0x97c475816301c2 0x1972039c9ad079e 0x52403940d992f2 0x23ca039c89906ba) (w 0x314039815d9faa 0x2784762407391f6 0x572062c8d700e6 0x1a3c03980c513c2))) (q (q (w 0x204458811f11ae 0x134c0e8812c80e7 0x3164d68b8f1866 0x4b61ae89bf0881) (w 0x47c46b868f11f6 0x1cc43f83131132 0x57604088b111f2 0x112c21282610c31)) (q (w 0x26542278b9b1422 0x23ac2cd8fd50aae 0x18bc34d866311e6 0x27d44d683cf09a6) (w 0x3da4391872712f2 0xc4c0ae868f11f6 0x22c447c807310fe 0x47c04088d71132)))) (q (q (q (w 0x34409b40738006 0x79c06886548103 0xc24708411f9b8e 0x79c473814112f6) (w 0x47c64a815d91c6 0x266208fc0731d12 0x18ac4b984d904fe 0x12d47c1416380a6)) (q (w 0x6860cf84cd0936 0x1a2c0a382e70a8d 0x131427285d5008a 0x58c3e9819f0342) (w 0x253428985150a2e 0x26d41ac8357016e 0x185440487f506aa 0x222c7a483af07b6))) (w 0x1cc7b1810b0292 0x160c7b1813d0bce 0x4580e6 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,131956630732914),(1,33),(2,15705317582),(4,123709555335369),(5,129207717257391),(8,833264898855452814),(12,1040432126954569774),(13,74961665822241025969356857),(15,113809185431598),(16,132503030603822),(17,116562125750471),(18,309521584070553929409513275418),(19,69823841746828046554751146),(20,15503581343),(21,309515236545769524621889232925),(22,127006882013353),(23,164713282907300581937537245383196120678425),(30,47189622319123981246824399612898648081),(31,1058469622054510790),(34,1520408451724066113268468767785699409059926441904375595039),(35,10671595665),(37,119860056211571),(42,927828394320977935),(43,5030619481231008661753662960197696),(46,23575750736072334194630666),(49,113812742258830),(50,15101181999),(51,1040445324047597713),(57,74962293187201910412099615),(60,131957033476273),(62,1393949039022681677936019624959045249339228186),(63,15705055338),(64,127005875363982),(65,134154512384051),(66,39050758073369052247481072724333551642),(68,12550791327),(69,124256760250451),(70,132503030833198),(71,13893034126),(72,72845455256526777952116878),(73,131955221250102),(74,102815948431406),(75,127005874454574),(76,37783211921946417352228890),(77,9150512885651294593079),(78,12281847872),(80,4206118886174890352650),(81,247616118444883924500303011850),(83,8892371076209278574706),(84,8080516178031825715357),(85,131954280882240),(86,1117024664487059502),(87,1121523314097201198),(88,132504976359502),(89,5111736738432350287052876932456473),(90,309514329630174497402702463008),(92,131955221004312),(95,131956831862838),(98,571996610096150958848310968375),(105,1117024664487215150),(106,94908794393493469892411451),(107,11806681854848652394528),(108,1896081971361939544),(109,2810231493508501399290643533954484678322028575),(110,15100985398),(111,1445724207648178236),(112,127007485796494),(113,1058448727105191982),(114,96722736381093845670412320),(115,284745856257174233466464870422),(116,623987673857924007602229084191),(117,8265123232001669980187),(118,52174531574135881825906638357912756270),(119,14161666199),(120,15100739608),(122,1080977172817371250),(124,14564114486),(125,129205166858286),(134,131954280759343),(135,276895188119542529707702894009510433681369394770706466),(142,46849454574777929994330126),(143,2765606862747638174051241217335874806066970655),(144,240186966387719739778397323289),(145,614090803558139171936910303347),(147,1058472919313989746),(148,121510666289266),(149,1085481321462358161),(150,4685749163403196508338317940949024),(151,5030631850959625915637973905571870),(152,130573139157396080288268344),(153,1950076232918024206),(154,102816619053134),(155,1040432130981806222),(156,138554573144188),(157,41209840788751249626629652695998480398),(159,129208119345175),(160,5030547669223602709884177650229326),(161,76171477279255116452929650),(162,5111781311226158137380889341321330),(169,12215115830),(170,326707297479799010224456539914513796038687),(171,36574286156377732552253472),(172,127007821758663),(173,6369300612286909530330409959120922),(174,2765619114075678385712161406923517957841100832),(176,6490995069909336106780441988153376),(178,74962071826276326244475032),(179,5030547671036954320631944035401760),(180,623994626251410549532305358872),(181,72846414640361890040242191),(182,37783174906860529969782809),(183,9298276037812422615155),(184,41875550185329618828039415127968317470),(185,41210611666411246728427264346308206618),(186,309521584070432314625576140826),(187,131956429144160),(188,9298086840439994327101),(189,8855274924974552252467),(190,1008911880117420065),(191,131953945624688),(192,11584848044704326213661),(193,94905288935630121780789279),(194,111829918476949987696984103),(195,34231515423619814515075923824446013471),(196,5111677288896685996264274927157265),(197,123709890978009),(198,5111721872267303252898964243210266),(200,16617317571327355649384538369299767306),(201,106113476214814),(203,16926990841650492131721241),(205,127008694198414),(206,124259512238194),(208,299484708734776982869718888195130060316787),(209,1085496718316494962),(210,1032479775902164654429017956383),(211,23021416287278623335296680216726909592641978228762),(212,571983611118188938019704406047),(213,10201333784),(214,127007687565495),(215,7600878292668978028559),(217,1053962723153625202),(218,767611684168065468537604784168),(220,127007485984943),(221,194620672491619),(223,1058466322848080014),(224,14905419600110310195234),(225,8892389103253648261294),(227,102266863738995),(229,132501755363358),(230,119860660461683),(231,12081004712),(235,8671010166566217293978),(236,1085468127255675049),(239,842273747042017394),(241,1425454),(248,1058472919918043250),(252,9150512881256066441231),(253,1139539913039536242),(254,4543769830269976613703121300045838),(256,1117024664487215311),(259,129208119640178),(260,9150666051479267647654),(264,10994736874783114616842),(265,10994736881380184383498),(271,127007486042254),(273,1053944579131490446),(275,19109802617489906538005272892369387551),(278,389299645075102643614248539636182877913105),(281,871575679870109442291643645984),(283,1013393482733314071),(285,117570065252510226595323919),(288,136355079987377),(289,118761148956823),(292,8892389092256384262289),(295,3288653839),(302,37782326473739374294351901),(303,1085496718316544207),(305,1277980),(306,792729752825061391),(315,37783101264017565484982304),(316,37782916774043986778521632),(322,2271877479334687806636249575604240),(332,6862873374452841963543),(333,33853944816845430664527916),(335,1085494515534733454),(344,9298194960924501876829),(346,9298239996920775581789),(348,100617462112370),(349,102816485367922),(350,102816619585650),(352,100067639189619),(353,1058462474557808840),(354,15503999183),(355,282280554205729115229970063378),(356,2312442301262406305528384630046738),(357,36572035410388216220696601),(358,126035128903319903525101618),(360,1581239),(361,87420704088087),(364,134155586650226),(365,9150517408498885935224),(368,127007484731407),(369,136355616063584),(374,136355147202680),(381,6899906540717217112215),(383,1414163272303001611),(385,119860660191347),(396,12987453666283154538528),(398,131957100380224),(401,19647258430245742634549270),(402,71032509456153477933236378),(405,1008911879848984609),(419,284745856294081232413839851546),(429,8670956116225004118170),(437,12214255646),(443,511804786755282129721090455014657052999714),(444,1139535512979595432),(451,1058448728715903022),(452,8892371093803008360651),(461,52178486814857015110190098567072727066),(465,299616248301339463385859964953),(468,127008425763018),(470,9298240006267967594703),(473,37783211944481459865616416),(474,1805998431794724936),(476,581898015011997952938223976562),(479,12349530287),(480,139102919499930),(481,14228750536),(483,277331515939561726011110653986),(484,132505044328590),(493,299616248522722925113529073690),(494,8681307118151712408278467210526746),(497,423410252229882007121058643994),(498,986402131404865678),(499,128658296979510),(500,1085496714558021798),(503,37783211994004011390222378),(505,10671571089),(508,131957100298294),(509,12175328513094859710474),(514,2676403880956371528608055507274922307856105503),(520,343045836346250665029640582780883600605216),(522,1053968771340189810),(524,309514329630138465305336471574),(531,326710122738502948880034163708071736770591),(535,138554572242991),(543,14228750489),(544,309521584070535900715876286496),(546,8633940996796946661425),(547,1085484072322023622),(550,594267440659900176538755268723),(554,6490995069910369124448569723273248),(556,1080987069696835665),(557,309521584070535900715809177632),(559,131957100593242),(560,1062978720179241074),(562,131955221282874),(568,13892837526),(571,8043645209524696244251),(573,132505379938449),(575,129207314800815),(577,128658297323616),(580,8855446081008154804368),(584,916177787546131378790954582034),(586,14295916658),(587,129208120107122),(588,14698569842),(590,1085463728873414798),(591,13892264017),(593,57491484122092335728539755907505143818),(597,113810125070489),(598,129208120197263),(603,6936818041063652671602),(604,1058466322848104562),(605,74961665934843113161072789),(606,1646745),(607,8486520207832595775662),(610,14564294809),(627,123709622419576),(630,11437499269896189689875),(633,120408737988662),(635,29319698112917294823981078),(639,262473513392659557448776220687),(643,9150296712870456139806),(644,37783211994024354503131168),(648,120960977158258),(653,134154512908402),(664,708167596529302768272017711126),(665,66196547657538609962229900),(666,127008291348594),(667,34155733486830477442940945),(668,129208120270962),(671,139103053611165),(672,138554170261628),(673,9150593972440189042721),(674,6288057066463505758112884468269078),(676,131956831944768),(679,138554572243023),(680,8634116677870653325454),(684,127006546452625),(685,15705333875),(688,1117015867454496920),(693,124808731189362),(694,15705358563),(695,15436898419),(696,134705409843314),(697,517249969361716922252418954640481151582236),(702,1053967119656837234),(704,1080990916175642738),(710,1135012671697158205),(712,1080990919330308294),(713,16711885004),(714,9298276029017134923869),(718,36574175471427282584936465),(721,13282160193960348811304),(722,29319845736440270149992480),(724,127007485706263),(725,113260301795358),(729,1117024664621220008),(732,5030631855493097532009655514169375),(734,8670987648019868377263),(741,139103389261938),(742,623991301299312499258460430386),(743,1058466322915647630),(744,160949132097927575430135726094),(747,16926990841650492131721238),(748,1058458625931321514),(749,132502896558225),(751,14698012786),(752,127007083249814),(763,15772475506),(767,1040451375187173491),(771,121510733349021),(773,13892968471),(774,10552469951494144385050),(778,39881586497192807100286871427134783519),(785,544759813427198308464242081834),(787,1040433780786192499),(789,3579064710499651502097),(790,1080990919330226329),(792,1121516167875862643),(794,1017933924792713330),(798,16711999671),(800,46848273857038281074794513),(801,131956832157786),(802,1080969473349263407),(803,1117024664688541913),(805,1013423729169260689),(806,1121511768487010418),(807,139102516559986),(808,131957167800507),(809,1040432131183132718),(810,837770147146154099),(818,11806461178467179749408),(819,131957100052504),(822,1711502556964552764),(823,136904835522726),(824,15053047625036465766440),(827,13892968598),(829,9298239943588489093232),(834,16108011627),(836,4178651795082777512440015679045646),(850,13960339607),(851,14315123789751604543522),(852,12765583798203610259485),(853,222653386473482),(854,224852409729034),(855,15089887040847405711394),(856,126456051654710),(857,3514655),(858,3547451),(859,871582331028445444661406564384),(862,3481873),(863,13892763790),(871,113811266068646),(872,8855374017916289859726),(873,3514653),(874,3547421),(875,116562259992721),(879,9150593972441799458873),(880,3547423),(882,14647165183078376472610),(883,1058466321506099314),(884,13892968607),(885,14610325767817192390702),(887,3186983),(889,120411019985010),(891,128107802738802),(892,3383599),(893,1824007879146070043),(894,123616834470152191827386402),(896,1747451636638908488),(897,11806208971389213605905),(898,1085494518957351078),(899,3383607),(901,3449143),(903,3547447),(904,3383611),(905,3416379),(916,3547457),(917,3187043),(918,120406859235442),(919,14905473672996545216558),(920,1787984033285242952),(921,131951999467550),(922,1824012830304206920),(923,1837523629186318408),(924,3187019),(926,309514329630138468605683499040),(927,3187027),(929,37783211944482009621430304),(931,131956630470770),(932,127007485771918),(934,3514715),(937,131951998918686),(941,12986944725439192760337),(942,8892389109850852008050),(944,11585118278274758623261),(947,1085496717980852429),(948,111838108835827811588194388),(951,1666456670857748530),(952,8523350638987691802726),(953,1121523315976560841),(954,1058459725644046478),(955,9298276019114752237646),(956,129207717552242),(957,871585958248666644077842006032),(958,4868318102953192130084776423186457),(959,3732416480631746550397719739105311),(960,126457663111222),(961,299613227610234533879222730786),(962,1053945129088696474),(964,3416435),(965,3449203),(968,14630903923),(970,986403230916870298),(973,113812742193233),(974,14093590551),(977,1013424829016227954),(978,120960977551474),(980,3416445),(981,8523382169133691535474),(985,3383667),(986,842273747041992818),(990,1040451924539949206),(993,131956495843440),(994,4868209155767955255592982107389978),(1007,106114953126063),(1008,1062978719843835950),(1011,284744042757759830836367278102),(1019,6936818044912748806259),(1023,8523418198480466337951),(1024,6752305564330484818070),(1026,132503634182202),(1030,37781108803955435071840270),(1032,136355146301553),(1033,132505379938511),(1035,136355548954731),(1037,1085496718316495055),(1040,1040437628540108969),(1044,1842004685469507611),(1052,1058473471284396146),(1055,117578587760863920963969046),(1065,842273197286178931),(1068,842273747646120104),(1071,14942425704640249831496),(1072,8375664079363223412878),(1073,15053106169082507141192),(1074,1058472920723611790),(1075,113647550416927178166837304),(1076,14942074387581001416719),(1077,15237528551280588808230),(1078,127008761307319),(1079,126456051449903),(1080,16174932113),(1081,14497210551),(1082,14351814606019314769930),(1085,63140865388219903370051416335550390344),(1090,8523238036351483216022),(1094,1010265462141132823407404638240),(1098,2535548817784198423395765091368994),(1103,1855518784631537696),(1107,777502511240898437642916806682),(1115,14697775193),(1119,309519467786282299260091490318),(1134,986399382491603098),(1138,127008291078258),(1143,8670956116774760267930),(1147,1058472920589369458),(1151,1013430327245922507),(1155,1058451475145834560),(1169,128656686448704),(1172,117108257243250),(1182,72844680538322124993282214),(1185,9298240006267967332527),(1186,15705161775),(1188,126453434687504),(1190,29319845736435318991872026),(1192,15503917209),(1194,16108011694),(1195,3383583),(1196,309512515282083774287235506198),(1197,132503232192687),(1199,9150621011629736509529),(1200,4612122915974116999197),(1201,19647258389713345988214801),(1202,9150666047626010296409),(1203,10551947470165694996502),(1204,1058466322848104590),(1205,1058466323519627468),(1206,122105197422654854925770786),(1207,1058459725644292241),(1209,19647110820264355939172366),(1211,128657894416480),(1212,3449209),(1213,36574175444400737622622240),(1216,16108011567),(1217,8855473062466563088465),(1218,128657893761120),(1219,1769615),(1220,14497136807),(1221,10551947470165694996494),(1222,131956832206944),(1223,131957100642400),(1225,3088737),(1226,127558852665510),(1227,36574286124865180886564896),(1228,594245071879327059109264850984),(1229,95668115750942),(1230,131956831666206),(1231,36574286084320138245832736),(1232,1058466873409683663),(1233,8486484160886587252763),(1238,15503917263),(1241,128655745876015),(1245,13892706350),(1246,128656686399546),(1247,15503843417),(1248,1008911880251637793),(1249,127558852591791),(1250,128656686366774),(1251,131953609588783),(1253,100615985512590),(1254,11437526296992653131814),(1255,126457662898204),(1257,136904701501644),(1258,132506654990511),(1262,309514328670813196232205615135),(1266,1044962122311065775),(1267,19647258394216945615552526),(1269,106113543651481),(1273,299616551934913576221182001177),(1274,3514721),(1279,309520072249192106574746091552),(1280,309521584070549411513952895005),(1281,3383643),(1285,15571148975),(1288,127007553347786),(1289,113261911916591),(1290,8264857495984155508782),(1292,8301989711202151415872),(1293,36574286156372784414244886),(1294,36574286084320138514333728),(1295,2629943),(1296,19647073926779507122053142),(1298,16926990787607296603275286),(1301,932341340804694166),(1303,1135006073687965820),(1304,131955221053470),(1305,32947139645564276338475018),(1306,113262583488576),(1307,131955221332032),(1309,29319845722916825407553568),(1313,3416411),(1315,127007553347726),(1316,1085494517078286505),(1317,131957100101662),(1318,1044962120432017583),(1319,1040432130981970062),(1320,126457662914590),(1321,128656686170142),(1325,113262583087151),(1327,19647110820264355939139598),(1330,16108044518),(1331,72543814295617704243101838),(1332,16108044462),(1333,128657893621807),(1335,1135039063399211180),(1338,7708093146764150929878369727389722),(1339,1445719259778662482),(1340,102816485294234),(1343,37783211921949166198521888),(1345,3039543),(1347,102816753819802),(1348,37783396492999085485949016),(1349,4685689757393953241241532473016346),(1353,9298275992726473170974),(1354,9150639008432972570679),(1355,13651153631026661179442),(1356,571996609764109550677930729494),(1357,1116976274834137143),(1360,129207314809039),(1363,309521584070553912365539541018),(1364,113810192195734),(1365,1058466322848465038),(1366,96718529974000387191210001),(1368,1139543212648317098),(1372,7084369466306188484638),(1376,11585073225236054728730),(1378,9298086821201158496334),(1379,11806479223652350337056),(1382,309514329630174497402702397472),(1383,792356585627693820369307140151),(1385,118761148981398),(1389,127007486197902),(1393,1720487),(1395,936862535503962271),(1396,132505044336841),(1397,14094508182),(1399,1080969475833340048),(1408,128657491869786),(1409,1058466322915647686),(1410,3579078226246335963158),(1411,1085496717980688557),(1413,27808651491856696322809878),(1416,16926990841650492131688462),(1418,981898531173777567),(1421,29319698112917294823981070),(1422,123617277192009961460531234),(1426,127007687565462),(1427,12765709902292852490266),(1431,14020088512500852293692),(1432,1139539913509396685),(1433,128657894522976),(1435,2398324453952106733582),(1436,123708346933398),(1437,113808983597131),(1441,1085494518957400233),(1442,12987052816778052313120),(1447,127007485771859),(1448,277330306866150144393750085666),(1452,15503999151),(1456,1855551773738893404),(1459,132506655146159),(1460,36574286124867380446691360),(1461,1116992773347090489),(1462,1058460275534569670),(1463,36573843362462369485094944),(1466,136355147006072),(1468,262473514573395310948597170186),(1471,8043600154838469697559),(1472,13960339601),(1477,11585253399457786454071),(1478,940939013525403965817992208413),(1480,12765561280205473407007),(1484,132506923425997),(1488,309514329630138468605683433504),(1489,37783396492986988307603485),(1490,120410079993883),(1493,37783211921949165929889821),(1496,131956026753114),(1497,76171182131347190535807180),(1499,10067058771),(1502,16980426958),(1503,8670987648569691291822),(1504,15503917206),(1506,118761349963929),(1508,869290946491195534),(1512,29319845686869884500394006),(1513,2398328957001978265617),(1514,132506655146185),(1515,1769555),(1517,14020088505352482938909),(1530,262473513392659557448776220682),(1535,19647221500728248306376718),(1536,15503917215),(1539,37782916796570231252451357),(1544,72544072581565431730536590),(1548,15503917239),(1549,11806479192865622130720),(1550,11806479192865622065184),(1554,1040432681274695830),(1562,113811266068649),(1565,127007553347743),(1569,1058470171944542378),(1570,129204025663563),(1571,72543814313632103021019278),(1572,11437499272096421175334),(1578,15503999119),(1580,96718677547955175890878481),(1584,7600896314770914394139),(1585,8855274911783164182555),(1586,12987070831177165439005),(1587,96217939001497),(1595,3039585),(1597,11812593834),(1598,132503701938349),(1599,8892344068353730928655),(1605,102816753819818),(1607,12282380463),(1611,1135026963334570077),(1617,11745353882),(1618,309521584070576447408052830240),(1619,1720463),(1621,8486340029207381065789),(1626,127005405601934),(1628,96768768680081),(1630,11812593815),(1633,708154901664426648692720926751),(1634,1117024664621359272),(1635,9298140884736309698590),(1636,1085496716705767622),(1637,1058472916629209118),(1640,132501755133982),(1641,1121524412602171542),(1651,91819959640206),(1653,9298086833846011830353),(1655,132504036835392),(1656,27808651527870649867649046),(1657,12349530255),(1661,114363102257303),(1666,96768768655511),(1677,127007486197935),(1678,129205167063215),(1680,12349530278),(1682,15571148966),(1683,1040432681274720431),(1685,13023964332520536506428),(1686,2535600816706162261670369016897568),(1688,11437499272096421175318),(1689,8375664084311025746090),(1693,15705358383),(1696,7600923335263932358715),(1697,10551893412126692392977),(1705,96722588789153246367678496),(1706,1085496717511073962),(1707,792356585627693820366824071199),(1708,136355549855864),(1711,9150449853955188408377),(1713,1117024664487059631),(1714,10551749296938616569873),(1717,127005942538393),(1718,6863017558368784269427),(1719,1324114368828653607),(1720,127008761307311),(1722,123617129618052973334986786),(1723,9150666051479267631279),(1725,1666447868389384290),(1729,106390084321065885076029457),(1730,1589834447854518322),(1733,113811735838895),(1735,1139539912234213546),(1736,1085496716705767594),(1737,11437733493362508881970),(1741,1058460275534569614),(1744,4125806661722910743014263376384913609589063714),(1745,549957784193497929607120731413282958934050),(1749,10552217703737335218207),(1750,1040432681274704047),(1751,931043344219167655751412285492),(1752,66497856869815823421882521),(1757,9298276025712023183453),(1760,96768164479022),(1762,14020088509750865256508),(1764,1040451924406165709),(1766,113811198918822),(1768,16107815019),(1769,15436726319),(1772,128653061644312),(1774,16107814959),(1778,37782289463144991374442527),(1781,8043618185727237677083),(1785,9150512902143969075257),(1788,9298212975316300472413),(1794,708177872841491411418101317646),(1795,12987070831177367224352),(1801,9150512885652569923662),(1803,9150422813660022513722),(1804,9298140900131283918875),(1805,9298275989428407902297),(1806,9298086840441269624910),(1808,9298239962829606887517),(1809,126457663193152),(1810,16108044494),(1813,299616551934913580619228512281),(1818,15705055406),(1820,16108044335),(1825,127005942538399),(1828,136355548954671),(1830,113260301246494),(1831,126454440779806),(1832,9297870661063897899023),(1833,127007553347659),(1834,309521584070576445756839034909),(1836,128653464035358),(1840,1040455771018895529),(1843,11585046203638290464813),(1845,8486484144393913065499),(1846,74962256293718160435437736),(1847,16108011726),(1849,138554170458236),(1850,126458871267424),(1851,138553901826172),(1852,128658297012282),(1853,128658296766492),(1854,128658297274458),(1859,37783396492999085485940824),(1860,131956429406304),(1861,15705358542),(1862,131956831895610),(1863,1414228700761129019),(1864,131956428505135),(1865,12987016787981636984849),(1869,1139531116342124698),(1871,128658296782878),(1872,128658297061440),(1873,132504037064768),(1876,126456319918127),(1877,138553901154351),(1878,126457663143994),(1880,126456722620463),(1881,9298212981916725420093),(1883,126458468614234),(1884,136354878570616),(1885,1044962120432017454),(1890,1053956124741918895),(1891,9150422813657874776121),(1894,15503867927),(1895,309512515282083774287235506190),(1898,11437733490063571353655),(1899,138554572914812),(1901,1080980472493310064),(1903,13892837530),(1905,1116998272919207993),(1907,1040432681274703918),(1908,517286689366230118061172669833153459150879),(1909,8043708259925788049435),(1912,9150449851754554531870),(1916,2398346975798534291481),(1919,11437526317883373985814),(1920,96723215973969593341706272),(1922,127008089964719),(1929,1058466323519627465),(1936,127558852591662),(1941,1414190210337841178),(1942,1058448727910498350),(1946,9150512907648506642489),(1947,1058466323049865370),(1948,7674638264415596781713),(1949,1860004240370647054),(1951,127007485976746),(1952,9335137998015013806255),(1953,936862535235395729),(1955,309521583664748076135027572765),(1956,9150666030035837517881),(1959,8855419042361449373723),(1960,277331515939638287204440408098),(1963,309519768837001462063827255318),(1968,93469629595694),(1969,136355548954703),(1970,2398324455051618361358),(1972,96718677800160054364004384),(1977,9298167939323516395550),(1979,113813212414094),(1981,2535585955985303143781221217329166),(1983,9298140911124588765262),(1988,138553901154417),(1989,138554573111420),(1994,9150296712868308394014),(1996,123705662169118),(1998,131957100331066),(2000,1589803657770450986),(2002,131956831649820),(2004,702645112874147868),(2006,136355549659256),(2011,1053962173465026702),(2018,8597025012095827361942),(2020,16711803063),(2023,4665493998454194643506903682244640),(2024,16711991343),(2026,1425515),(2028,729171)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2573165 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25cc29b804f0321 0x14fc0d087c70506 0x134c26c80b70bfe 0x1fa41aa8d4111d2) (w 0xf6c0ba897b0bae 0x21f479a82af0746 0x238c46d884711ce 0x11940858149008a)) (q (w 0x1cc7448073023e 0x1192022c0731762 0x179c3e1404f80e6 0x1a44474411f8352) (w 0x13c08f81a9027b 0x1f0a027c04500e6 0x1194085888b02ea 0x179c0398045009e))) (q (q (w 0x4f208fc0731ec6 0x47c473887d02ea 0x1cc02784650216 0x1160398bb1008a) (w 0x25ec1848d6b1d8d 0x22a4452889b137e 0x36b45778d6c809f 0x156c2df8a4e823f)) (q (w 0x4f6325812300d2 0x3e740a3c00b03c5 0x1cc452804f0bd2 0x13458d404f808a) (w 0x206034808082c7 0x1344ab8dab026d 0x42c1cc89730e3e 0x24e42f480ac8323)))) (q (q (q (w 0x1fd425680e08343 0x358c53487c50642 0x394a0d8c10b0292 0x122c25785050dae) (w 0x26b41e784d11486 0x1344c580d10db2 0x6c60d8821f0216 0x1f2c0e2c9bf12f5)) (q (w 0x6460c8828303a7 0x79c0c88309023d 0x6c42f481e30102 0x13c02280730342) (w 0x9ac10b844c823f 0x2040f3806f149e 0x23d42f4845f03c6 0x2060228073023e))) (q (q (w 0x156a08fc1a90f85 0x17a40f181230016 0x1cc040804f023e 0x349c184865e823f) (w 0x188433f82a90bf6 0x1c8c3d987a912f2 0x18e460e871f0e42 0x1f2447d828306ba)) (q (w 0x48c09e86910ace 0x23e447a85e903c6 0x1cc0278081023e 0x9fc372404f808a) (w 0x16d43e989730dd6 0xd641ab8069009a 0xf6c0f184050c2a 0x3d3c2dc89391e92))))) (q (q (q (q (w 0x222c4528851122a 0x11421b80730b06 0x25ec44d4081809e 0x47e4df88a91abe) (w 0x1b844c5823b12cd 0xabc3538da10f1e 0x175c17089728247 0xd641ab8123061e)) (q (w 0x42c2c18283068e 0x1e6c0b94123855e 0x1a43ba89ad079e 0x24cc33a81230fae) (w 0x247442a888f01b6 0x42c2f481e30bc6 0x1140278081023e 0x4f607c89ac8247))) (q (q (w 0x16a44b341738626 0x25cc38f804d12ae 0x5cc0e982830732 0x2daa0b9c11f0216) (w 0x2dc3f3419181c2 0x6444d6874901f2 0x42c091817300d2 0x2042f481e3023e)) (q (w 0x712040c04f008a 0x23d4475887f0626 0x114039808111f2 0x8dc2eb4081809e) (w 0x22a434880da823f 0x26b41e7803e81b7 0x2040398f9d007f 0xfc1fc4123808a)))) (q (q (q (w 0x47a06dc0db0626 0x26b407c84eb055e 0x1cc091810b01b6 0x13e040804f008a) (w 0x204027803f08bd 0x1160018073008a 0x26b407084d302c5 0x13142278b6c809f)) (q (w 0x26b41e78081809e 0xe8c3f285e31176 0x11dc459809d10f2 0x22ea04eca351126) (w 0x28d404e85e3007e 0x11446088bd0006 0x46bb404580e6 0x36e2fa809d83c6))) (q (q (w 0x3d24042c0851c49 0x3d3c47180db1116 0x78a06dc04500e6 0x17a404e411f826e) (w 0x48e2f380da813b 0x3bac43e8f350109 0x36c04e81490246 0x802042c073008a)) (q (w 0x114039809d8a72 0x14e443640db810a 0x48c7628a688247 0x48e042804500e6) (w 0x3e7209bc0690aa1 0x299a0b1c0db00e6 0xf3c0b9c13700de 0x1cc2dc81e3135a)))))) (q (q (q (q (q (w 0x64606d8123010a 0x26120d0c31307f1 0x26b426981a112f6 0x21403981911022) (w 0x66a0c8c0db0246 0x1cc2dc81e300de 0x6a60c88123010a 0x78c2f181370889)) (q (w 0x68402685e912e6 0x204408583cf0336 0x36c0b181910352 0x48e091808500e6) (w 0x214091809d08bd 0x22ea022c04500e6 0x11445e80db0bc6 0x1952022c00300e6))) (q (q (w 0x14942aa407383ce 0x14cc23d408588a2 0x10e0cf80430122 0x155a048c1e70bb5) (w 0x255c06487551c2e 0x14c22b80b702a2 0x176c44b87c100e6 0x226c2fa81e303ce)) (q (w 0x20a4431409d912e 0x1eec3e6814d168a 0x14c4ab89f50aaa 0x279c38f87270876) (w 0x293206dc35d183a 0x1cc68286130026 0x1aac3b1412383ce 0x122c30f81378376)))) (q (q (q (w 0x2cbc28981638a1a 0x41c08187b30f52 0x258c38f872101ee 0x1ddc474835d18b2) (w 0x211c47387c70d1e 0x160c09181e30bea 0x24404e80450b6a 0x41c08181628123)) (q (w 0x255c2da814f01ee 0x48e1cb871f0f66 0x1d140b1c1bb0ed1 0x95c1a088290eca) (w 0x1a0428985230246 0x1c8438887b30f52 0x16d427d83970e3e 0x2b1c7a8412386ba))) (q (q (w 0x1ea438f867f0d02 0x25b20c8c6d912ae 0x236c0f18ac70d56 0xab47a841a1908e) (w 0x1ea419e867f0d02 0x68438f87210e22 0x6440a781070206 0x9cc1388253049a)) (q (w 0x1ddc474835d0246 0x211c47388d90d1e 0x27404881e30bea 0x17e402285b50b06) (w 0x27605b8bc08123 0x264c32f41a194be 0xd9444a8b510aaa 0x1db20d4c99709b2))))) (q (q (q (q (w 0x29fc0d8c5a310be 0x9ec13f81a902ae 0x265c26984d90342 0x22742c188ab0c72) (w 0x357c43b88a91086 0x226c44b845700a6 0x2442fc87c10d1e 0x1ae411480408343)) (q (w 0x21d419e807b010a 0x41c38886bd13ea 0x279c38f87250e4e 0x2ffc1ae8c1d0276) (w 0x7e44a082af08ae 0x52442a888f0fae 0x1ec20e85548083 0x20a435e89f50e6e))) (q (q (w 0x1c9439384d909aa 0xc4c4b983990312 0x215c49087d919d6 0x1d8c0b1407b9122) (w 0x6261da87350e82 0x2145a285230aee 0x1ea44fa8b2f0cfe 0x1c7c39087270f66)) (q (w 0x1ec1ae8639183a 0x5d40a580da80f7 0x10403d81af1ca2 0x40c35540418292) (w 0x1cbc38882ff00f7 0x1c7c157817506ba 0x239c0b0887d11d2 0x13ec2c18041108e)))) (q (q (q (w 0x21d441f4041808a 0xc2c38b86a70d66 0x36e13f827b01da 0x8440e2c6ab0de9) (w 0x40c06d89dd03a7 0xabc13d813b020e 0x223c3eb81f91282 0x36e0a4891d10aa)) (q (w 0x1bc46d18a830369 0x18ac2698bc08277 0x2f409d86ab020e 0x9ec13f8b11016e) (w 0x24843ec82af0626 0x7d62c1889110ae 0x9fc0c8809d1a85 0x210407c87bf04f6))) (q (q (w 0xd7404885f90b6a 0x4ea0fcc6390342 0xf7c0db822510be 0x110453f857503ee) (w 0xabc189815713ba 0x7d41ae863903f2 0x17e402080db0b06 0x16d404881a10d1e)) (q (w 0x5d40a58f5683eb 0x7d40d78e510626 0x17e402080db0292 0x16d404881a10d1e) (w 0x1cbc083807a8297 0x211c43e88e902ea 0x160c02080db0296 0x68404885f90b6a))))))) (q (q (q (q (q (q (w 0x1ea42b940418d1e 0x1ee39084a507be 0x20342208a7f02ae 0xd7431c82af1ed2) (w 0x242c44086df00a6 0x23f448488d90f96 0x23a413a812280a7 0x17d442387c70eee)) (q (w 0x68434780530082 0x24402284fb0b06 0x1d8c39f81628083 0x13540c440538e02) (w 0x27d43308085168a 0x1c8c39387b312f2 0x13ec2c183990e3e 0x226c44b889d008a))) (q (q (w 0x3ce206dc8a90c72 0x67c3de849308f6 0x6c2091c0f70b1a 0x29fc0ab84d903ee) (w 0x15520a5c6390882 0x10ec356816390c6 0x1f8c091814f00b2 0x2dc05e80bb168a)) (q (w 0x25e450d86db0eb2 0xa140fb81ef0cbe 0x227403a85f903c6 0xd9c1b2826f1086) (w 0x36c0a585f51156 0x226c34788ab0c72 0x225c45488771abe 0x1142da8583113a)))) (q (q (q (w 0x36e02080910bf2 0x143424581370c49 0xa6a091c5b50a26 0x1554253822b08a6) (w 0x48c51d868104f2 0x1ea44fa833d010a 0x41c08187110f66 0x1c7c390872701ee)) (q (w 0xabc2da8c1d068e 0x48c341413786ba 0xa143c587a70462 0x3b418587150e22) (w 0xd7415785b503e6 0x3b6081810701ee 0x3b44ee822503a5 0xabc2da81070206))) (q (q (w 0x6ec24840ed826e 0x15543b287450a46 0x16421d80bd0d5a 0x27d43c5814f029a) (w 0x56c38b87150d66 0x24742da84fb01da 0x223c157894110aa 0x14a076c8e70bea)) (q (w 0x2145a2852310be 0x1ecc3d489f5165e 0x220c38f87210e4e 0x20a40b140538c72) (w 0x2740a841238876 0x27d41a08b450246 0x1ec43d786e10d6a 0xa1411882250cfe))))) (q (q (q (q (w 0x2b1c60e8c1b03e6 0x22441ae863900a6 0x160c441884101f2 0x2372029c5b509f6) (w 0x9944534123864a 0x181c09180f712e6 0x74405b881f0bc2 0x1c444e68d310302)) (q (w 0xabc1cc871f0e0e 0x144c6d841638626 0x10ec0218555145e 0xd6a021c19f009a) (w 0x2c4405b84cf0796 0xddc2698e1b0086 0x1c1c4fa8797168a 0x7b40f78c490e1a))) (q (q (w 0xd541ac8357050a 0xabc03a85f90b06 0x3dc49088570626 0x4ea021c0fd103e) (w 0xcf40f782250d56 0x1c7c3838711139a 0x41c08180430cca 0xc4c15785b50b06)) (q (w 0x74a021c92110ae 0x1c4c0a788a700b2 0x312438687090d66 0xd5c05e828503de) (w 0x10c1ed85d706b2 0x16d442b892102c6 0x78c14b80750bf2 0x218a021c313055e)))) (q (q (q (w 0x13642ba80598d5a 0x29fc0838103036e 0x5d44ee844102ae 0x10c09dc35d0c72) (w 0x17d402982af0626 0x1d406d868f01da 0x1142fc80910082 0x149405140438b06)) (q (w 0x29fc0838a9709b2 0xd740ba87b30882 0x1ddc474871f055e 0x211c0b0887d1e6a) (w 0x160c076804311b6 0x36c34780750bf2 0x10602280910082 0x55c53f80fd00f5))) (q (q (w 0x18e40ba8f690882 0x242c44086df06ba 0x1a3c02088fd1212 0x11427d809101b6) (w 0x318a021c4650083 0x1140a480f703ae 0x35ac3fa40538082 0x1c7c1cc83090642)) (q (w 0x195405b814d12ae 0x14c2fa81e303ce 0x32f432a40538082 0x9bc2fa81e303ce) (w 0x1047b185e700a6 0x2f041ea886680a7 0x25e40f48d31016e 0x1c7c39181e30e0e)))))) (q (q (q (q (q (w 0x35ba03ac3991bba 0x1e3c38789cd1bba 0x1d9437881bb0c4a 0x3a6c24588290d56) (w 0x3dc083810318c6 0x1ee42885b50292 0x33143158cb90fa5 0xf545e0859709a6)) (q (w 0x175c0f180b703d2 0x1d4137807b0bea 0x1140bd888b1e92 0x14c2f385831ec6) (w 0x34c2029c0430082 0x189203ac707013a 0x6d438487891fb2 0x1a9c39586ef0376))) (q (q (w 0x199413e828106ae 0x134c03a871f0732 0x21f479a82af12f6 0x239c6ee81e302ba) (w 0x14c47188db108e 0x10c02085b50b06 0x10c02086a08087 0x112020c0411d12)) (q (w 0x1eaa021c0410346 0x14e459888f70b96 0x10c02086a1008a 0x10e0a281e28083) (w 0x14e020881b0089 0x23bc026844f0239 0x87c50884d309de 0x100c0b289ad079e)))) (q (q (q (w 0x3a44022804100eb 0x1040298d6303c6 0x2462f485b880f7 0x14c2018d1b03c6) (w 0x106022804100f6 0x7443c7870f0a89 0x133c2cb8621016e 0x13bc5ea83cb0ace)) (q (w 0xac40386070b4e 0x211434788c30c72 0x224c43c82af116a 0x83c6aa843e8057) (w 0x1a3c46186390c46 0x114015850b0926 0x224c43c82af1182 0x52452d801900ae))) (q (q (w 0xe22015c0411166 0x296c00c8057098a 0x1140a4802b0802 0x2ac02281a30082) (w 0x22ca00cc041115e 0x104022801900ea 0x113c07b804e8057 0xf3c50884ef11de)) (q (w 0x15c027c403135a 0x10445981490056 0x2efa015c0450032 0x100c01585391a36) (w 0x306200cc0450032 0x3cea015c40109ce 0x354c0f1871f00b6 0x3dc261835d1516))))) (q (q (q (q (w 0x1a44287850b1282 0x1a6c49c8c190316 0x6447388a90056 0x116c76b402b808a) (w 0x1a4427580f10642 0x1a6c2328c1909a6 0x62015c0190056 0x14e23280418d36)) (q (w 0x2ce203acf570a9d 0x1d405b823707aa 0x1d600c80dd0626 0x1ea40ab85fb0cfd) (w 0x1ddc474872106ba 0x1d4471887d02c2 0x3eb400c80530d22 0xfc2fb802b0082))) (q (q (w 0x1a6c055402b8032 0xac457802b0032 0x660018019007e 0x2d1429182310535) (w 0x3074597867f010a 0x1e7c39487a913ea 0x18e41ae87a10f32 0x309406487f28057)) (q (w 0xac32f83090642 0x156c4f2859b0bda 0xaa4166402b8c72 0x197418487991a4e) (w 0xac470814108b6 0x166c2a0835d0c72 0x156c4f281e70d1e 0x38942fc89bd16ea)))) (q (q (q (w 0x162015c94503c6 0x1502020c911109e 0xabc189868f0276 0x2ccc4de802b138a) (w 0xc00c8e2516ea 0x1cdc26a888c8057 0x248a029c085168a 0x312015c0190056)) (q (w 0x1664d680f90626 0x3f5203ac55b10d9 0x156c499807b96b2 0xa6454c40858032) (w 0x37244d683cf098a 0x22ac31c8997089e 0x26fc43b8d5f0d1e 0xac03a855b1136))) (q (q (w 0x16404280450032 0xac03a855b010a 0x205c49940758032 0x156c03a8200810b) (w 0x1d6001802b0032 0x276262844f1b91 0xac2ad8d711fa9 0xae03a80191176)) (q (w 0x6b203ac01916e9 0x11403a80ab8932 0x2743fc40c58056 0x134c07e812109ee) (w 0x1ca46ab409d935a 0x181c2a984ef0ebe 0x3f5206dc4d30a26 0x3dc27b844f19f6)))))))) (q (q (q (q (q (q (q (w 0x25041ae80db0a22 0x2dc04e881d0d1e 0x26b424c84d3164a 0x11400c89331152) (w 0x31403a8085111e 0x640a485431212 0x644de40758056 0xac29a8044810b)) (q (w 0x3dc7668322813b 0x1a3c2a0835d0366 0x21427984990626 0x1d40158019008a) (w 0xc00c8e25013a 0x11401580ab010b 0x13dc22786a4813b 0x2dc4d684d301ee))) (q (q (w 0x1bdc57189948157 0x2ae24c8b250156 0x316022802b010a 0x2dc31b808305e5) (w 0x12642698b250cc2 0x1c1c4bc8083935a 0x242c7b4871f0e46 0x226c44086df0d1e)) (q (w 0x1d404e8085018a 0x263a03ac0450056 0xc00c8075018a 0x1d400c892280eb) (w 0x11401588b30156 0x1a6c015c00300ea 0x64002802a80eb 0x14b40c587aa800b)))) (q (q (q (w 0x144c06a40858a56 0x156c03a8200813b 0x1e9203ac019000a 0x2164d6808511fe) (w 0x14015804500ea 0xae13783dc800b 0x1164c589730d66 0x27341a181d509fd)) (q (w 0x3a3203ac7070e22 0x112062c68f000a 0xabc022c10b0626 0x93c1f1826881b7) (w 0x1d438f839904de 0x245449380db009a 0xd5c4aa824b0b6a 0x42c18983db06b2))) (q (q (w 0xe6a06dc2af0c86 0x1cda076c7070e22 0x181437e85550a2e 0x3b438f87550732) (w 0x135426c8045009a 0x17944bd890d109a 0xc4c1ed835701b6 0x25540e380bf055e)) (q (w 0x35644c686430216 0x36e3478005018a 0x2552076c2830a6d 0x1406d8e6f08fe) (w 0x71c0f140db8d1e 0x1a3c06d8a6481e3 0xf1c33f40db800a 0x71c3588160823b))))) (q (q (q (q (w 0x29fc3d883130e52 0x18e46e981e3165e 0x3ab473b835d1d72 0x5066e980f08277) (w 0x221c09b83130295 0xd742f8890d109a 0x162438389cc826f 0x21f40b3871f055e)) (q (w 0x50409b816111be 0x18e41ae813b0562 0x3ab473b8eb91cea 0x4de2fc80db000a) (w 0x50660e826f1b15 0x280c3d48ee90305 0xd7438f87210e22 0xf6420784a2828b))) (q (q (w 0x381c2aa8dc50066 0x1d344fa87a71722 0x5040ad87170e22 0x36ec0858f7b028a) (w 0x25041ae843711f2 0x2e9434140339152 0x1c8438887a90682 0x11fc019414b8e3e)) (q (w 0x1449585f303c6 0x1e7417a40338b6a 0x13f432f848b0b12 0x1d643878a0312f2) (w 0x1554209875f0eaa 0x17e433e887b0536 0x14645b484d909aa 0x1e0c22e828482b7)))) (q (q (q (w 0x25e42aa865f0b42 0x56c3d787ad13ea 0x2da426a85f30bf2 0x21ec2aa415b8a32) (w 0x1c8439387a913ea 0x135426c815b0732 0x29fc5b4836506ce 0x14640e388771abe)) (q (w 0x18e4421889d0bf2 0x56e45085f303c6 0x576550860f1b15 0x56c0b1c47f1131) (w 0x22ac45085f303c6 0x4dc01985b5000a 0x93c4e6415b81b6 0x229c38a870b008a))) (q (q (w 0x11615785c7041e 0x273445381ef09fd 0x1b8438786b51316 0xf6c1ac8357055e) (w 0x2e441fb804482cf 0x78c2da81670e9e 0xe6403a871e808b 0x1f6203ac31312e6)) (q (w 0x1cd40e0827f10e2 0x14543c1866309b2 0x59c02287a10a2e 0xf6c1ab835900ea) (w 0x71c44882af0626 0x248442b85f303c6 0x15bc47d892d1c32 0x4dc01985b5000a)))))) (q (q (q (q (q (w 0x2fd2022c15b01b6 0xc41128ac7063e 0x2640a28a7f1106 0x14647bd89ff02ea) (w 0x1d61ae86390216 0x55c38f858910d5 0x23c443f83131ed2 0x1d20a2c35d0c72)) (q (w 0x7340a280759bca 0xcc2da8005008a 0xce0ad80db026e 0x12fa022cae911b9) (w 0x142b7803308fe 0x9bc6614033826e 0x1ec4107807d0dc2 0xd7431c8b2f0132))) (q (q (w 0x1e9c08e407d83c6 0xaa43bf81830e22 0xc241ae884b0036 0xc843f6831f0636) (w 0x1f428f86391212 0x23ac07581751102 0x242c00289010be6 0x17e4019889b1212)) (q (w 0xa6a00dc0db0b6a 0x19fc32f8f2b0b3e 0x1c8c38887a912f2 0x6c60d871f0e42) (w 0x3ac03e851f0a3a 0x18e42fc85b511d6 0x36c485835d1212 0xcc48085f31136)))) (q (q (q (w 0x50436f401b800a 0x1724107814b1836 0x6c20185c10b8e 0x242c2f9835d03c6) (w 0x4dc019889b1202 0x6e06d80050ade 0xce00281c712a9 0x356401980750c85)) (q (w 0xeb47374033800a 0x15bc7468f8b0066 0x6c2da80db000a 0x6e002801b131a) (w 0xce00280db1ce6 0x1d6002801b05d9 0x3a2c69d8ec503c5 0xf7c166804080fb))) (q (q (w 0x29fc39081070206 0x3da40ba815708b6 0x1f41f382af0626 0xcc1ae80750c72) (w 0x120c002801b1cf2 0x1a6c00dc0050036 0xcc3488f8a8067 0xe52020c01b000a)) (q (w 0x2c05f407581be 0x29944aa8d590626 0x42c07e852881b7 0xa6c3988f2b0ea2) (w 0x25e432f85fb07be 0x1c8c2bb841b0e22 0x29fc03a84a50e3e 0x1a1406d845b1836))))) (q (q (q (q (w 0x356431c8e8d06ba 0x6c2a580410066 0x1524751801b800a 0x201a019c01b000a) (w 0x11dc07e8403008a 0x388c2a4889301ee 0x10600d80051d42 0x2c9c33e80311465)) (q (w 0x1d343d3814f0686 0x1e343d986e10d6a 0x2fd2018c5190f1e 0x197c01cc039062a) (w 0x290c4bc8343164e 0x11636c86db0e26 0x142426983d10995 0x154c1ec887a81b7))) (q (q (w 0xe459340df8aaa 0x1ad45018c490686 0xd7c3af87550e1e 0x14641578aa706c2) (w 0x105c1ec829a8073 0x36c01c85550aa6 0x1614022814d016e 0x123401886210b16)) (q (w 0xd7c1b0848b091e 0x21e41578aa7004a 0x22d44228519038e 0x17ac71186391126) (w 0x17cc0f185e50be2 0x1c445b040319172 0xabc31183430a26 0x83c2e4815d10f2)))) (q (q (q (w 0x22c420185c70b82 0x224c2b780410062 0x152446080330c72 0x17cc0f18ea11c46) (w 0x33bc002801b1172 0x6e00d80050a92 0x2402018c1d51399 0x48401740338d36)) (q (w 0x210c44e87e31c2e 0x1e4c6d740399152 0x42022c6af0083 0x79464783050572) (w 0x78a07ec0d101b7 0x177c07e411d8cee 0x1b640d282e28243 0xb1a09bc35d12ce))) (q (q (w 0xd0460d8c1d013e 0x255c389871f0306 0x27e085835d0db2 0x27c0a7804d011d) (w 0x23e4085891d026e 0x78a04fc2eb1152 0x362c0f1406180c2 0x3bfc16482f28283)) (q (w 0x28401886a6828b 0x424082814510ea 0x15e42bb867e8063 0x6743bc856c8143) (w 0x416389833f0552 0x1bc30b8cfb01b5 0x127c2aa414b9b16 0x55e28c89f51c0e))))))) (q (q (q (q (q (q (w 0xe5456383670061 0x3ab2018c7270e1a 0x3a3434d889b02ae 0x210c44e88990062) (w 0x17cc0f1814b10ee 0x22a47468ead1142 0x55e03789688063 0x39e475680f70062)) (q (w 0xc645085f303c6 0xd9c052870b0289 0xc8c2eb8cf10db6 0x2edc70340a5829a) (w 0x255c52187550a02 0xb0a0a2c5190db2 0x1340318449078a 0x24a44098145029e))) (q (q (w 0xe428c80a5016e 0x20144548843113a 0x52c6af803110ee 0x39e445085f303c6) (w 0x3144558e8d1d5a 0x78c0b180050036 0x22847568e790be6 0x1a3c6ac4031800a)) (q (w 0x1bc04740399282 0x2ef43478955011f 0xc4c3588f34814b 0x193c6c78022818b) (w 0x134154820f00c6 0x1c440a7833f0682 0xc8c38f80b712ae 0x180c0204145872a)))) (q (q (q (w 0x243442689270dfa 0xffc1e28eda8083 0x26620adc4490896 0x145c3e984d90e06) (w 0x1adc36b85570a2a 0x1794037815b089e 0x1c7c3aa83990082 0x39bc36d895712f2)) (q (w 0x1061898a6512aa 0x193c1cc82a90055 0x255c35980410e3e 0xd64306831312aa) (w 0x2554737814506ae 0x2fc189810b14ca 0x1400d8039131a 0x1a3c32186910062))) (q (q (w 0x8a015c005014a 0x13405b80631252 0x38640a48e05029a 0x3bfc2c480448083) (w 0x182c3858979144a 0xc4c42b89210db6 0x24b42f981e31cee 0x1122022c35906ae)) (q (w 0x10402683ff08ce 0x227a020c1491c0a 0x38640208957008a 0x78c0a588910626) (w 0x24b42f2893b0be6 0x242c0d38e771ce6 0x224418988fb1c32 0x24ec2f981e30296))))) (q (q (q (q (w 0xe473b892d0bca 0x24b42f2893b0d36 0x1400d80310056 0xe603e86348057) (w 0x1a3c73781fb14c9 0x10600d802b000a 0x5243ae81170971 0x39dc73985e51276)) (q (w 0x140158041125a 0xcbc3f5402b8036 0xb5402681cf1d9e 0x3f464783e90612) (w 0x582020c1e5077e 0xd7402081a50e42 0x2cc00d8e8b01d2 0x3adc085894d1d72))) (q (q (w 0x19d400282b10062 0x1a6c73a40418056 0xf0a020c0050082 0x24a422780459b36) (w 0x18c5678555078a 0x2dc3908757009a 0x4dc0d288bf111e 0xc4015835d013e)) (q (w 0x165447c801b0082 0x27e01586751212 0xa12052c5f31f9d 0x196c03b8099044a) (w 0x1d5c60e8e070aaa 0x146445f81a50e42 0x37ac43f88831082 0xd7418f83130636)))) (q (q (q (w 0x218c116855480ef 0x20a45b784d909aa 0x1c1c4ab82f50b12 0x28439389f50e3e) (w 0xd7460d87210f52 0x131456983c28133 0x54404c805c8167 0x41c60d871f12ae)) (q (w 0x10dc0f1860b0206 0x69443f884911e2 0x17e403b8c1b0e42 0x1761ae8149014a) (w 0x24a40318d910045 0x2dc5bf804d041e 0x174191814f0682 0x1c844ab8711034a))) (q (q (w 0xd7403b8c1b0e3e 0x8e2fc8149014a 0x24a41e288130089 0x2dc0d58063008b) (w 0x3b3c4ac8ef9009a 0x23ac07588810dbe 0xd7404f808f0046 0xc401580a503c6)) (q (w 0x6c0208149000a 0x3da40d287208047 0x39f4241807d07ce 0x6c002802305da) (w 0x1a6c018802b06ba 0xac33a86a08047 0x299202ec0230083 0x1b441e140778016)))))) (q (q (q (q (q (w 0x13ac3d180091252 0x256402680b7046e 0x1dc05f83131d9e 0x39bc3218d5900ba) (w 0x52405281e30046 0xac018801b000a 0x5243ae81168013 0x3ae42f981e302ae)) (q (w 0x19b2011c92b05da 0xaa4288851b0a26 0x126419182f301ee 0x181c06a8a1c80bb) (w 0x1bcc575811709a6 0x13cc02e80b70e5a 0x1c1c1ae81490932 0x1c843d4871f0e22))) (q (q (w 0x8c09080c51836 0x6c018802b0012 0x8e004847f000a 0x11b43e786410f29) (w 0x17cc2018aa108ea 0xd7401181e31ba6 0x14018802b0012 0x8c2b680388047)) (q (w 0x8e00d8009000a 0x3dc08240398082 0x2fc7b487210972 0x29946ac80390016) (w 0x240118e6f12aa 0x14018802b06ba 0x2e75180098036 0x146420c8b3b1615)))) (q (q (q (w 0x18c02287e48047 0x241c01180b70176 0x17cc0f1814b10f2 0x22c445c88931c46) (w 0x24002800b19de 0x2400285490036 0x2e00280091d42 0x1e92015c9070771)) (q (w 0xac40986d7188e 0x241c0a484030b9e 0x14004801b1c46 0xac50c40318016) (w 0x388c48384370b9e 0x6c00281490062 0x24750800b0012 0x31143414005800a))) (q (q (w 0xc00240098a06 0x3492005c695000b 0x48c630401b83d6 0x4c669402b81ee) (w 0x4e0f58839024e 0x562018c54d10f5 0xe626684cf0926 0x1345bf898b0fc5)) (q (w 0x2ec4d6874909e2 0x138c3b84041816e 0x358a022c583135a 0x191a02ecfd50d3a) (w 0x18e4d6855b0d3a 0x346c40d803f02ed 0x13422780f71636 0x3c4c5558b030f2a))))) (q (q (q (q (w 0x134c1e780630806 0x2ac4bb4063935a 0x18c31a80850a72 0x27d4749406385a2) (w 0x600080d280ef 0x1cda03ec69d1bba 0x524015882907ae 0x1b6a042c84711b6)) (q (w 0x7f40a7860101b2 0x1c3c76a40998292 0x198422c87a11792 0x270a04fc54b132e) (w 0x32d41ea8bc10482 0x148c0428099009a 0x23a454485130a4a 0x1a4c0b78e2511c6))) (q (q (w 0x3eb403e8ddd03c6 0x21603180b70a96 0x1d9402981bb1b09 0x18ac2ac87d280a7) (w 0x245449d80531052 0x160c04285e710a2 0x78c349816f1ba2 0xb4404982af1bba)) (q (w 0x2160318fad00fa 0x26404d84bd0055 0x238c7d681491622 0xa342d9402b9c4a) (w 0x32d41ea84bd1386 0xac026809f0136 0x238c4748a890a26 0x37740f1869302de)))) (q (q (q (w 0x1f41688093055e 0x214031854b1f5a 0xd84733867e8057 0x1b646ba87130f52) (w 0x13da04cc1511622 0x14c04c843b1052 0x179c42889151276 0x160c7d680850056)) (q (w 0xabc349816f1ba2 0x18c03e82d10126 0x134c4a88e128057 0x179c4a8896480a7) (w 0x152c01584d300a6 0xae031846500c6 0xaa01cc4c50071 0x1a7c744402b8d3a))) (q (q (w 0x18c015869d00a7 0xe8c04087f48057 0xf3c4d68f4f1272 0x1e32031c2010ab6) (w 0x89c31287c900ee 0x1d2459280690916 0x78c4d684d3086e 0x1a424440778bd2)) (q (w 0x1a64d68adb1422 0x188447d863911f1 0x1c24359878912ce 0x26540e882f70e1a) (w 0x1a42df8821198a 0x1dc05b80c70ac2 0x18c2f481e30d26 0x159c2ad82af0b6a))))))))) (q (q (q (q (q (q (q (q (w 0xb444d6820101f2 0x22aa031c54b0056 0x26fc45286931d0e 0xac03188a91132) (w 0x14e40b9874680c7 0xac4d683cf0402 0x18e34e80630a96 0x1c2c1a1825505ed)) (q (w 0x14c436c86db0e26 0x5242fa8eeb112e 0x37ac347818c80d3 0xb4443e809310fe) (w 0x2a2447440778a96 0x1a4c15a894d11c6 0x18c5d8810b1f5a 0x2f5c012407d8056))) (q (q (w 0xad44a688e711d2 0xabc03e84d30d26 0x18c5d880770216 0x1a7403184650056) (w 0xaa40458cf0804b 0x4fc34780691efe 0x21f446b8eeb0a72 0x5242fa8ddd128a)) (q (w 0x18c012869d0002 0x29a2000c02b05a2 0x17a40008905007e 0xb4409e402583c6) (w 0x9634e802480c7 0x802034c03f1135 0x31c59240778ab6 0x89c1d1848b0fda)))) (q (q (q (w 0xfc47580eb1212 0x10dc15782010ace 0x1dc2da80250496 0x1a4015800100c6) (w 0x9634e800100ee 0x80429c869f12ed 0x9634e80250002 0x1a74012800100a5)) (q (w 0x2dfc09940018d32 0x2c6c2ab810b0ebe 0x60018000804b 0x55c321402b94ca) (w 0x407b810b1cde 0x11fc73740538056 0x182c73740638002 0x8c6c1894880d3))) (q (q (w 0x8a03ec5e5125a 0x1d5403e893b00de 0x1a4c034814d12ae 0x263403186431cde) (w 0x2554015800100a6 0x3a3434e80030002 0x2ca000c69d0002 0xf0c1e284c50486)) (q (w 0x634f80008057 0x14e0388ce70445 0x1f044558d831149 0x1b40df40639132) (w 0x10a43d240699552 0x38d2037cdc907fa 0x2b4419405380a6 0x1a7441b85e50bd2))))) (q (q (q (q (w 0x14a03ec0010d32 0x20ca029c07d00d2 0x2a242f284d3135a 0x20ec41b883d1ee6) (w 0x1a6434e86930326 0x1a60298001105e 0x39ac1a0820f0011 0x1f647888a11956)) (q (w 0x14e03480531629 0x1a6168800106d5 0x20634e80531cdd 0x78a042c0011461) (w 0x2146ee80298052 0x14e34e808100a6 0x20ca040c4d501bd 0x17941d281e30372))) (q (q (w 0x441b80530bd2 0x2ecc2158ae68117 0x2662018bbf0b82 0x2642b7869902c9) (w 0x22c04dc1950d26 0x149c544409f80a6 0x385c45288ab1152 0x134c4d6895e814b)) (q (w 0x190c5c6892c8167 0x1d54501875f0d6a 0x26b206ac7570f52 0x2cc11980d51822) (w 0x78c03885e504c6 0x36613180a50bd2 0x24e449d8ba311e9 0x29613180a501b2)))) (q (q (q (w 0x3a3406cc6310089 0x205406a855481bf 0x37c06c8c971306 0x17a42f281e300e2) (w 0xec26d8b7881ab 0x1aa46328bdb083e 0x1d344fa87a7024a 0x123438b87110da6)) (q (w 0xd8c12e81010ec2 0x1f4c40c893b11ea 0x229448a817b0fea 0x1a4c64b80a501aa) (w 0x16d421b82d1013e 0x22c0c78199032a 0x285406c403b80a6 0x2e8c484898d0bd2))) (q (q (w 0x26c47586931216 0xec44d8905101e 0x10dc029808b031e 0x29a46b886848077) (w 0xee01d807f0ab6 0x179c4b24085810a 0xc5c3fd408b9c26 0x22c7d689971caa)) (q (w 0x119434c816f04c6 0x11640c781950d26 0xec02980850332 0x167201dc03b1d12) (w 0x1f6c40a881d1f52 0x80422c40858f6e 0xc5c2fd8f468117 0x24b44af87f1180e)))))) (q (q (q (q (q (w 0xf2042c5e5010a 0x1b5438782f505a6 0x3d1c3af85890b42 0x249c18b836318ca) (w 0x206449d8e2112ca 0x214448a87f50fa6 0x39bc4aa80711ab2 0x17944c18084807b)) (q (w 0xf66ac8e8d007a 0x21629c85e901a5 0x118435a8e8f05b1 0x27cc2e4875f0c6e) (w 0x24e41b18c0718ca 0x1fd449d8e2112ca 0x98c29c8085114a 0x63c01e85390116))) (q (q (w 0x439981950332 0x1a64349803b00a6 0x17a40f881e28003 0x4482898d1d12) (w 0xee53280018076 0x1fc01d805d1c49 0x197a000c6990002 0xabc31c8c49030a)) (q (w 0x634e80008077 0x78a01ec21703c5 0x7940f140538436 0x1fe0f481e280bb) (w 0x78a042c1db03c5 0x99c0f1406b80d6 0x26e14881e28117 0x87204fc29503c5)))) (q (q (q (w 0x92c11040a58496 0x3560f381e281a7 0x78a038c07103c5 0xa3c0f140df83ba) (w 0x3f614481e281d3 0x78a080ca4903c5 0x21840f1410392de 0x41e37481e2820b)) (q (w 0x78a08bc7df03c5 0x16f40f1412198f6 0x49664781e28247 0x78a093ca2b03c5) (w 0x32f40f14133893a 0x4fe37381e2826f 0x78a0a2cd3303c5 0x39b40f141499b9a))) (q (q (w 0x55e1258bbe8297 0x78a0acc1d903c5 0x92c3c2415b896e 0x58e5ac81e282bb) (w 0x78a0b3cf0503c5 0x3d040f1416f9416 0x5de68e81e282e7 0x78a0bdc2fb03c5)) (q (w 0x349c0f141819e7e 0x62649e81e2830b 0x78a0c5cc6703c5 0x256c0f1418d986a) (w 0x64e40081e2831f 0x78a0cac94303c5 0x1b3c0f1419996ce 0x68665181e2833f))))) (q (q (q (q (w 0x78a013c02703c5 0x29c0f141a385b6 0x69e23f81e2814f 0x78a0d6cc7d03c5) (w 0x2240f1412b8256 0x6be125899a8113 0x78a0d8c9d503c5 0x3d40f141b5853e)) (q (w 0x6de12581c281eb 0x78a008c01103c5 0x1cc0f141b98bb6 0x36e06d81e280e7) (w 0x78a0b5c24b02d5 0x23c0f141bf9a36 0x55c3b789a0811f 0x1a4001800082af))) (q (q (w 0x144ce40018d3e 0xfba034c68f0002 0x171c2e0820f0b92 0x17cc0d341c38806) (w 0x71e00080051066 0x3bc439e849f0169 0xc413882f105a 0x14412883d038e)) (q (w 0xbac0348a510002 0x1522034c001000a 0x41c03441c78002 0x74e737898103a3) (w 0x24a401541d58d1e 0x75e2f981068057 0x388c00088b900d2 0x371447841d98002)))) (q (q (q (w 0xabc31c803b0386 0x144c53a41c38ade 0x12e43d2881501ee 0xaa0edc4030eba) (w 0x23c4703895f0186 0x17cc0e181b703b6 0x1ecc3d4897913ea 0x1c8c39387070e22)) (q (w 0x3da41ae871f0e42 0x1a40e88eab1d52 0x76418981d303aa 0x70e0ea8e77036f) (w 0x149426c884d0145 0x116c01d82ff152e 0x4157813b02ea 0x1ecc38887070626))) (q (q (w 0x28439189790e3e 0xd747b487210f52 0x387406683188077 0x28e24c81a10222) (w 0xa6c79580f70341 0x1a0c20b84d509b2 0x235c7bf873d1c0e 0xd742fc85b50146)) (q (w 0x205445b89608147 0x1f3a088c1a10222 0x155403e8457008e 0x28c2f881110562) (w 0x280c3d489f50076 0x1c7c39087270e22 0xc4c0e981c31ed2 0x7540ec81b71d5a))))))) (q (q (q (q (q (q (w 0xee0db8dd300d2 0xec48081d71ce9 0x3ae201dc00300d2 0x17cc01d8069020e) (w 0x3e6401dc03b1256 0x1a600080051066 0x39ba03ec0cd0d7d 0x1a6c4c080a3820e)) (q (w 0x1a3401dc0690076 0x3dc20188dc80d3 0x60c56083c50c86 0x2dc2788711099e) (w 0x306c7ab87f10e3e 0x1734496835d02da 0x152415780690076 0x4464ce8e6f0002))) (q (q (w 0x27740aa820f1885 0x4442f2893b06ba 0xabc2b780690b6a 0x42a4898d1d1a) (w 0xd1a088c99d1cde 0x268c28c813b84ee 0x15241ae85e50c86 0xeb42138f890002)) (q (w 0x1524737899d0222 0x15bc0348001131a 0x17f45d041119d1a 0xd7428c827704f2) (w 0x49a0bac5e5125a 0x1c7c05b87111716 0x49e1ae8c1b1eae 0x1fd4255811b0315)))) (q (q (q (w 0x5d449d81270622 0x152473780990c86 0x47468111131a 0xc4c0856f00d2) (w 0x39ba04cc03b0d2e 0x1b440154111834e 0x8c2aa80b7089e 0x1df402687570fea)) (q (w 0x5d428c88bf034a 0x3e2c1ae81110c86 0x71c4c68e6f0e66 0x260404c80691d1a) (w 0x2604051803b0d2e 0xc440cb40238006 0xec34a802280d3 0x41c097882e8047))) (q (q (w 0x6417589ad09a6 0x28c201dc0010046 0x401180998032 0x5bc03c8dc08147) (w 0x1e6600807f00d6 0xee011803b0146 0x8c01f80010131 0xc01d802300f2)) (q (w 0x26fc22d81ca8077 0x2094175883b1572 0x40118019104e 0x134c4a8850680f3) (w 0x2ae4347883d08b6 0x20bc41382eb1076 0x64412869b0006 0xee01d80010046))))) (q (q (q (q (w 0xee01d80290045 0xec04cc5e91149 0x4086803a8147 0x155c2278c3a821b) (w 0x46e39389bf13ea 0x432283991bba 0x2dc0334127920a 0x11c40c80e71bba)) (q (w 0x8c00c8753024e 0x28c2f483130002 0xec724803b021a 0xec01f8ddc808f) (w 0x11e00180470046 0x1d5438787b3021d 0x381c1af83610ebe 0x230c45886390766))) (q (q (w 0x160c2da868f1036 0x26fc15788b5108a 0x11c01d88b314b6 0x401188c11126) (w 0x19c01f8a5a80cf 0x19e01d80010046 0x2262051c68f008d 0x265c28c844f1542)) (q (w 0x1a3c455863916d2 0x357c44d8897137e 0x20aa073c0011152 0x4011801900f2) (w 0xcf412a89cc8033 0x1c7c1ae87070e22 0xbac000816111d2 0x3345a740798bea)))) (q (q (q (w 0x2ab438f87b30c4a 0x1f6423a8f42821b 0x134c2b3845b021a 0xbac4d683cf00b2) (w 0x8c03c8313055e 0xec2fa8019055e 0x381c1268fa08033 0x206c26988f9159a)) (q (w 0xd742fa88e7135a 0x28c00c89091282 0x8c17580e7055e 0xec2fa8067008e) (w 0x8c01f88968033 0x16600c803b0bea 0x1e2051c51314fd 0x164157868f007e))) (q (q (w 0x19c023803b0046 0xfc47340478032 0x8c2fa8019008e 0x8a00cc0030076) (w 0x6600c803b8bee 0x8c27889ad1d11 0x3ac03487ed0032 0x226c15780011166)) (q (w 0x1663468018808f 0x28dc0b689510171 0x3b5c23280291462 0x164c4e980590002) (w 0x274c6ee80230032 0x1712033c0230032 0x19a034c403014a 0x6fa033c0190d2a)))))) (q (q (q (q (q (w 0x1e601180670802 0x5b405c84f112a1 0x119451b80a59462 0x6400080291dae) (w 0x1e603c80590046 0x1a603c80691bb9 0x1a45378dc91bb9 0x19c02c802300f2)) (q (w 0x62033c0190d2a 0x4ea034c02313a6 0xad40c381550216 0x3a2476b8a371462) (w 0x11942da80011762 0x164c600407980b2 0x19c011801900f2 0x2f42034c00300d2))) (q (q (w 0x70441280410df6 0xe5c2c683670956 0xc3c39486e10fc6 0xa0c3af830b0622) (w 0x1464031846301da 0x226c45588990f82 0x210c44e8893114a 0x6401182eb0002)) (q (w 0x40b8882e8083 0x134227802480c7 0x284402384d309e2 0x8c17589ad01b2) (w 0xffc012c0630032 0x19c03481030082 0x1c406c404780b2 0x8c0338019008e)))) (q (q (q (w 0xcac255817c808f 0x408180471382 0xa403c404780d2 0x19c02380030046) (w 0x23d46f28836808f 0x2642f488bd1276 0x362031c0590002 0x64011806300da)) (q (w 0x11c6ee80638006 0x1a5400c404780ce 0x17644e94047808e 0xf400c80230806) (w 0x40c4e9403d808e 0x16400c80230082 0x110c0124041807a 0x274c5b68071003e))) (q (q (w 0x6401183cf01b2 0x7e020803d00b2 0x113c0ab8c770aad 0x26b450883a909a6) (w 0x3a4404c82af0806 0x1a54011801f00c6 0xa4052401f8032 0x119476b8ddd146e)) (q (w 0x8c00c8059003e 0xc00c86950002 0x6601d80190d2e 0x418e401f94ca) (w 0x1dc00f40238032 0x199a012c0191c4a 0x1340388a4b1eca 0x38943b9862d008a))))) (q (q (q (q (w 0x3e7415780250ab6 0x38e400c801f0046 0x647ce40258032 0xf3c7bb89d28077) (w 0x26b2020c071007b 0x2b471240458ffe 0x7c00c8e390032 0x16627889ac808f)) (q (w 0x209a031c68d008d 0x18c09c40678052 0x256422f40638032 0x1bc41a83110176) (w 0x1644e980410fe6 0xec01285e31c4a 0x18c00f8023008e 0x164023403b8032))) (q (q (w 0x1a600c8e25003e 0x1a43fa80ab0ef9 0x18c00f8023004a 0x8e01d80191c4a) (w 0xec0118041106d 0x7c02380191c4a 0x6471c8019131e 0x1c40cd40238006)) (q (w 0x1400f8a4b1c4a 0x1a5c00c80230002 0x7e00c8e390046 0x41c74f40238d1e) (w 0x47458d3b000a 0x9600f86950032 0xee000800500ce 0xa2020cb1d0ce1)))) (q (q (q (w 0x6445d88270bde 0xa60008005004a 0x156c012807b1145 0x58c01240478032) (w 0x4b2031c0190ab6 0x251449a8933152a 0xa402380630bde 0x9401180190002)) (q (w 0x41c4de40298006 0x400288250032 0x1504083883c808f 0x400280190046) (w 0x25e4041882c80c7 0x1c7c39180b50e0e 0x20bc5298c1b137e 0x641758ef11076))) (q (q (w 0xa40008005004a 0x19e01d804700c6 0xdc2db843907f5 0x122c39c850109fa) (w 0x136420b8bc50e02 0x1cf434184d309aa 0x239458085191c0e 0xde1ae80a10186)) (q (w 0x2dd426e8dd91c25 0x154c04e8b0080d3 0xdc03480b5143a 0x1c4450187a913ea) (w 0x3da438f87210e4e 0x41c5998b750626 0x11c031806706ba 0x9401480190076)))))))) (q (q (q (q (q (w 0x6bc08d8454806f 0xdc2f7894514d6 0x14011801905d6 0xc01280290002) (w 0x7c34a801f0d36 0x208a00fc0bf0033 0x40028019011e 0x5040c981488047)) (q (w 0x8c0a980cf00ba 0x640a940238032 0xa600c813c804b 0xa400f8fc90045) (w 0x208a00fc0231f92 0x6400f80010016 0x2e047801902a6 0x2a00fc0cb08e1))) (q (q (w 0x8e00080051c9e 0x7e011801f004a 0x206c41e8cc71a59 0x20bc4df8ccb0d1e) (w 0x209c00585e9106e 0x1400f883b104a 0x97c41b40238002 0x14005801f0bd2)) (q (w 0x2c72c80230002 0x8e0018001000a 0x1d22014c029003d 0x7c01480cf00da) (w 0x644e3401f8046 0x1a5400f400b8016 0x2e00f8fc90016 0x28c200fc06d00f9)))) (q (q (q (w 0x8e0058001000a 0x6404940298d1a 0xee07880378016 0xdc35080131cdd) (w 0x2c00080290076 0x2c712800b1bba 0xa600c81530027 0x47a01bc00b1cdd)) (q (w 0x33c01b803b80d6 0x2c6ee80130052 0x32c03580da8027 0x94065803a8053) (w 0x4c34b80370046 0x6e2009c00b1bba 0x4002882300ba 0x20ac2fa80130032))) (q (q (w 0x1a6c00940238016 0x140058a50806f 0x1401140478002 0x2c72640238002) (w 0x19e60d81ca80c7 0x1cc665857d02c5 0x6441180c90ca6 0x660238001000a)) (q (w 0x441380671049 0x141c3ad40478026 0x11c39389f519a2 0x209c00980191f2a) (w 0x8c3dc800b1056 0x140318001000a 0x4a000c0030002 0x92000c0010d2a))))) (q (w 0x374a002c00101e2 0x2002c0050016 0x1400080250c4e 0x660128000800b) (w 0x400c8dd30051 0x11c0050016 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1523870),(1,33),(2,1523827),(4,7708172374925484602595248007774234),(5,1695930),(8,833264898251276334),(9,1966266),(12,1523894),(13,15571148983),(15,1695903),(16,132503030603822),(17,1884346),(19,69823841746828046554710062),(21,932357283320610930),(22,127006882013353),(23,164713282907300581937537245383196120678425),(24,517249969260297448407461225141575915020360),(25,132506587021408),(27,1843386),(28,1040451924137287830),(29,1040432129908064302),(30,136904701501582),(31,129208120254671),(32,20771459324013159049212607835098382370),(33,5111781311226158137380889340821550),(34,1040456322721112223),(37,119860056211571),(39,581901642010817707564226314271),(41,129205167022126),(42,927828394320977935),(43,5030619481231008661753662960197696),(44,136904701501593),(46,12282290222),(48,9731956782),(50,15101181999),(52,9150639016132641300569),(55,1040451924339040370),(58,37783211994006760236449824),(59,9150666053128870813811),(63,15503515694),(64,4237620726065084971185638217811325865203277856),(66,11342766126),(68,12550660142),(69,96768433111086),(70,132503030833198),(71,13893034030),(72,614090802672497231485666066463),(74,102815948431406),(75,127005874454574),(77,132503030800430),(79,132504104607790),(81,66797763742179984220291104),(83,8892371076209278074926),(84,8080516178031825715357),(86,1117024664487059502),(87,1121523314097201198),(88,132504976359502),(89,9150593980686123450457),(90,309514329630174497402702463008),(95,131956831862838),(98,614087780321099807087980453945),(105,128654404575279),(106,127005875298350),(107,11806681854848652394528),(110,15100985398),(111,127004935774254),(112,127007485796494),(113,1058448727105191982),(114,96722736381093845670412320),(116,97318121644078),(119,14161666199),(122,1080977172816871470),(124,14564114486),(125,129205166858286),(126,97318390079534),(128,1085494517078237230),(130,8375664079362954739758),(136,1080993118622015534),(139,106114953125934),(142,13892763694),(144,11812552750),(145,8670987648019868377134),(146,12282380334),(148,121510666289266),(149,1085481321462112302),(152,130573139157396080288268344),(153,1085460978416599086),(154,102816619053134),(155,11812397102),(159,1058466321505599534),(161,76171477279255116452929650),(162,8375664084310824402990),(163,129207717257262),(164,113810863341614),(165,74962256293718160435380270),(172,1085468126920122414),(173,6936818037214422122542),(174,1053945129088532527),(177,15503999022),(178,74962071826276326244475032),(179,127008089964590),(180,623994626251410549532305358872),(181,72846414640361881517416463),(183,15571148846),(185,9335137998015013806126),(187,129205167063086),(188,9298086840439994327101),(189,6899906540715874902062),(191,131953945624688),(192,127007485935662),(194,1040432681274720302),(196,72844680538322124657705006),(198,113811266019374),(199,132503232192558),(200,3200327097279531363133591163359954430461231136),(202,9298240006267967332398),(204,132506655146030),(206,124259512238194),(207,113811265994798),(209,9150517408498549981230),(211,129207314800686),(212,6277843550040196747335671491891840759009088443953099540021280),(213,10201333784),(214,132503701921838),(215,86869069389854),(216,132506654990382),(217,1053962723153625202),(218,1085494515131858990),(220,132502292406318),(221,194620672491619),(224,14905419600110310195234),(226,164379270201354),(230,119860660461683),(231,12081004712),(239,842273747042017394),(256,1117024664487215311),(259,129208119640178),(260,9150666051479267647654),(265,10994736881380184383498),(292,8892389092256384262289),(305,1277980),(349,102816485367922),(350,102816619585650),(352,100067639189619),(354,15503999183),(357,36572035410388216220696601),(360,1581239),(374,136355147202680),(385,119860660191347),(444,1139535512979595432),(451,1058448728715903022),(473,37783211944481459865616416),(480,139102919499930),(481,14228750536),(484,132505044328590),(498,986402131404865678),(499,128658296979510),(505,10671571089),(520,343045836346250665029640582780883600605216),(522,1053968771340189810),(535,138554572242991),(544,309521584070535900715876286496),(547,1085484072322023622),(577,128658297323616),(586,14295916658),(587,129208120107122),(598,129208120197263),(605,74961665934843113161072789),(610,14564294809),(630,11437499269896189689875),(644,37783211994024354503131168),(653,134154512908402),(666,127008291348594),(672,138554170261628),(676,131956831944768),(685,15705333875),(693,124808731189362),(694,15705358563),(695,15436898419),(696,134705409843314),(704,1080990916175642738),(712,1080990919330308294),(722,29319845736440270149992480),(724,127007485706263),(725,113260301795358),(729,1117024664621220008),(732,5030631855493097532009655514169375),(744,160949132097927575430135726094),(751,14698012786),(752,127007083249814),(763,15772475506),(771,121510733349021),(798,16711999671),(801,131956832157786),(802,1080969473349263407),(806,1121511768487010418),(808,131957167800507),(818,11806461178467179749408),(823,136904835522726),(829,9298239943588489093232),(836,4178651795082777512440015679045646),(851,14315123789751604543522),(863,13892763790),(880,3547423),(892,3383599),(893,1824007879146070043),(898,1085494518957351078),(899,3383607),(916,3547457),(929,37783211944482009621430304),(937,131951998918686),(947,1085496717980852429),(955,9298276019114752237646),(957,871585958248666644077842006032),(960,126457663111222),(968,14630903923),(980,3416445),(985,3383667),(986,842273747041992818),(990,1040451924539949206),(1008,1062978719843835950),(1019,6936818044912748806259),(1037,1085496718316495055),(1065,842273197286178931),(1068,842273747646120104),(1074,1058472920723611790),(1076,14942074387581001416719),(1078,127008761307319),(1079,126456051449903),(1080,16174932113),(1081,14497210551),(1082,14351814606019314769930),(1090,8523238036351483216022),(1134,986399382491603098),(1172,117108257243250),(1186,15705161775),(1195,3383583),(1204,1058466322848104590),(1205,1058466323519627468),(1206,122105197422654854925770786),(1209,19647110820264355939172366),(1212,3449209),(1216,16108011567),(1219,1769615),(1220,14497136807),(1230,131956831666206),(1231,36574286084320138245832736),(1238,15503917263),(1241,128655745876015),(1245,13892706350),(1246,128656686399546),(1248,1008911880251637793),(1253,100615985512590),(1255,126457662898204),(1257,136904701501644),(1269,106113543651481),(1274,3514721),(1279,309520072249192106574746091552),(1280,309521584070549411513952895005),(1289,113261911916591),(1295,2629943),(1296,19647073926779507122053142),(1304,131955221053470),(1313,3416411),(1315,127007553347726),(1320,126457662914590),(1325,113262583087151),(1327,19647110820264355939139598),(1330,16108044518),(1333,128657893621807),(1339,1445719259778662482),(1340,102816485294234),(1343,37783211921949166198521888),(1347,102816753819802),(1353,9298275992726473170974),(1355,13651153631026661179442),(1357,1116976274834137143),(1368,1139543212648317098),(1378,9298086821201158496334),(1399,1080969475833340048),(1408,128657491869786),(1410,3579078226246335963158),(1411,1085496717980688557),(1426,127007687565462),(1431,14020088512500852293692),(1433,128657894522976),(1435,2398324453952106733582),(1441,1085494518957400233),(1460,36574286124867380446691360),(1462,1058460275534569670),(1471,8043600154838469697559),(1472,13960339601),(1484,132506923425997),(1493,37783211921949165929889821),(1513,2398328957001978265617),(1536,15503917215),(1548,15503917239),(1578,15503999119),(1599,8892344068353730928655),(1605,102816753819818),(1618,309521584070576447408052830240),(1619,1720463),(1636,1085496716705767622),(1657,12349530255),(1680,12349530278),(1685,13023964332520536506428),(1693,15705358383),(1714,10551749296938616569873),(1717,127005942538393),(1725,1666447868389384290),(1737,11437733493362508881970),(1769,15436726319),(1774,16107814959),(1785,9150512902143969075257),(1788,9298212975316300472413),(1795,12987070831177367224352),(1801,9150512885652569923662),(1806,9298086840441269624910),(1809,126457663193152),(1810,16108044494),(1813,299616551934913580619228512281),(1820,16108044335),(1825,127005942538399),(1830,113260301246494),(1831,126454440779806),(1836,128653464035358),(1840,1040455771018895529),(1847,16108011726),(1849,138554170458236),(1850,126458871267424),(1851,138553901826172),(1853,128658296766492),(1854,128658297274458),(1861,15705358542),(1872,128658297061440),(1880,126456722620463),(1881,9298212981916725420093),(1883,126458468614234),(1884,136354878570616),(1885,1044962120432017454),(1903,13892837530),(1905,1116998272919207993),(1907,1040432681274703918),(1912,9150449851754554531870),(1920,96723215973969593341706272),(1936,127558852591662),(1942,1058448727910498350),(1946,9150512907648506642489),(1947,1058466323049865370),(1968,93469629595694),(1977,9298167939323516395550),(1983,9298140911124588765262),(1989,138554573111420),(1994,9150296712868308394014),(2002,131956831649820),(2011,1053962173465026702),(2018,8597025012095827361942),(2024,16711991343)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2573165 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x6401180050a69 0x30403480b4804b 0x2c045998541137a 0x25c021803b0612) (w 0x14347800b014e 0x400c80130046 0x390c0004025804a 0x2c01289450286)) (q (w 0x4c01180050d1e 0x1a5400180370032 0x1619d80018026 0x2992005c17f0001) (w 0x214c00040138222 0x8e15b80008033 0x2012c2bb0001 0x864000402986e6))) (q (q (w 0xee0298000806f 0x2021c1130001 0xd2c0004047822a 0x18e1b8800080a7) (w 0x2033c34d0001 0xd3c000406986a2 0x1b61a9800080d7 0x2038c0050425)) (q (w 0x2540004073857a 0x1ee1a2800080f3 0x203ec3490001 0x48c0004083820a) (w 0x25679680008127 0x204cca870001 0x2164000409d9916 0x29632680008143)))) (q (q (q (w 0x2053c8850001 0x51400040ab827e 0x2e61248000816b 0x2060c15b0001) (w 0x1ed400040cb82ba 0x3663fb8000819f 0x206dc3870001 0x1f8400040a98152)) (q (w 0x3ae0b9800081cf 0x2076c1770001 0x5ec00040e581ca 0x40e09a800081e3) (w 0x2082c3790001 0x2c1c00041078312 0x4367e280008217 0x2087c1950001))) (q (q (w 0x9c00040fb81f6 0x44653c8000804f 0x2089c1a30001 0x2240004115835a) (w 0x46e0ef80008113 0x2071c0e30001 0x3d4000411f8ca2 0x16002802e8003)) (q (w 0xbe0ce80530365 0x15541768d2b1ce5 0x112c286844f0a26 0x63207ac3d10926) (w 0xf0407a409b8136 0xf241f283fd0786 0xd5401d80131376 0xec2418e8b00d6))))) (q (q (q (q (w 0x149c1898baa8247 0x39cc73d8ea10c72 0x4c34e83e705da 0x10c009868f0906) (w 0x67401d8123024f 0x3aca091c03b0ada 0x124c07a850d0c0e 0x3a841f283fd0786)) (q (w 0xec1e4868f0d3a 0x4c09180531376 0x3d601d84831d16 0x3d4060809b005d) (w 0x15b4091805300f6 0x1d2017c0130076 0x39dc71180c50c72 0x388c4e783691d72))) (q (q (w 0x10c090809f1cee 0x39c07585c90032 0x69c01780130ade 0x26e0828ab080eb) (w 0x6203ac0750155 0x27e03a802f024e 0x63c0e780850115 0x1d404f8415004a)) (q (w 0xbe0098115005e 0xba010c0210255 0x1a54009402f8006 0x17417e402f805e) (w 0x26c1c6809d01f6 0x48404680a100ce 0xb4401d81590152 0x1d6047802e80bb)))) (q (q (q (w 0x4c03a805d1d15 0x2840924013805e 0x26ec7db819e805f 0x1d601d8a6480bb) (w 0x299204dc0c70239 0x13435f409d823e 0x5404a409f829e 0x2ae07d811c8153)) (q (w 0x2a64c380a9099d 0x54407b804d01c5 0x134c05440c5829a 0x27d40628e07016e) (w 0x39438f872712ae 0x3adc75c8e230626 0x1a743c0868f1cee 0x4c04e80ab14a2))) (q (q (w 0x27405586951cea 0x270403081328153 0x27401d869d0152 0x2ae347809c8153) (w 0x2ce3f985eb0165 0xaa40a487071b25 0xc4c06b80670e3e 0x137404d80b2818b)) (q (w 0x9bc02e409b85da 0x381c3af87290732 0x3a8404d83131cfa 0x4c1768e730d3a) (w 0xf9c05580a9013a 0x120c04e86950152 0x1a744e0405d8152 0x3a2c04e802100ba)))))) (q (q (q (q (q (w 0x17604780218152 0x23e009856f0126 0x23c067811b0231 0x4e01080130076) (w 0x4e009805d1d15 0x392010c0730249 0x224009405d8626 0x1a4434d810e8027)) (q (w 0x1a4400940738ade 0x4c0398a64811f 0x4a039c0130d36 0x1a6c03a40938d36) (w 0x15ac65340758026 0x4c0718691021e 0x2994039807500da 0x152203ac0130d36))) (q (q (w 0x27a02ec0bf00ba 0x26e03a80fb01ee 0x2403185211f49 0xec3218f8b00ba) (w 0x290c3d4871f06aa 0x3dc04d86d912ae 0xec08981a700ea 0x158c0794009811e)) (q (w 0x112c06287e50abe 0x37416581170672 0x26ec00a8085000e 0x19c15480250292) (w 0x3dc009800901da 0x3ec01d811300e6 0x4c34d899d00ea 0x39bc009869b14ca)))) (q (q (q (w 0x1a5c00180130d36 0x4a003c0890026 0x24c5328007028e 0x3a407e80a0800f) (w 0x156c10080068013 0x5605680068027 0x1762ad8163000d 0x18e06d80151c49)) (q (w 0x172009c03b0025 0x4c712405d8076 0xb409b40138076 0x4c060858107aa) (w 0x4e031800700f6 0x8f409040678032 0x2039c01300d2 0x1cc0e780df0292))) (q (q (w 0x4c0338063004a 0x17400c4013800e 0x4c0d88006804b 0x6d4007810080c7) (w 0xec03181b280cf 0x10d41e14073804a 0x169c30486110092 0x125403f816f0372)) (q (w 0x1c01482e50a36 0x19c0e7402980f2 0x4c00381290052 0x102c012806b00f2) (w 0xa603180730076 0x1c03d80670181 0x9600980250052 0x4440c7807f0115))))) (q (q (q (q (w 0x4e0038013004a 0x5600381b10029 0x20a012c05d0002 0x6642ef816f0c26) (w 0xa6003805d004a 0x4c4370814f0b55 0x329c2b882e90612 0x20c26984bb009a)) (q (w 0x166c2d3861302ce 0x664033816f039e 0x14c03e807901ee 0x1a6c00a803b0026) (w 0x464003805d004a 0x4e00180290026 0x4c00ac181000d 0x3c8401685b2804b))) (q (q (w 0x3c07d807f0bc2 0x1c090807f1ec2 0x1dc71240298026 0x3c82014c029000e) (w 0x1fc7b0800f0c26 0x4c014802d8242 0x940004029800e 0xb400340258052)) (q (w 0x3b9a009c013004a 0x3540a582091cc2 0x8f405a8cf2804b 0x25401d808b00d2) (w 0x4c06a80250ab6 0x25cc5184029800e 0xc140a383091382 0x52401480f701e2)))) (q (q (q (w 0x9c026826f0012 0x156c01d80950116 0x9406a809705a2 0x4c01080070026) (w 0x156c5a1802e8013 0x4c004803b00f2 0x2d43824025800e 0x22c083808d030a)) (q (w 0x4c00480d5004a 0x260098021000e 0x1c2c889890b31 0x1c1e7803b0ab6) (w 0x4c01d8e248027 0x2bbc11e80d88027 0x3c0578699054e 0x1fc7b0808b00c2))) (q (q (w 0x4e00380090026 0x1c00483cf015d 0x1e40e780130002 0x560098001002a) (w 0x3bc00b808715dd 0xf4c4dd819f148e 0x54052800100fe 0x4c00380090d32)) (q (w 0x3aea000c0090d2a 0xc9c008800f0cde 0x406a80091a42 0xbc2000c089000e) (w 0x272003c2ab0616 0xf7c02040098d3a 0x1d8c37d88f0801f 0x188424581bb1e6e))))))) (q (q (q (q (q (q (w 0x1c7c17787b3152e 0x9441cc8a5f12e6 0x17cc4268dd30b6a 0x261a008c3130c72) (w 0x1982009c96912d6 0x1e5c332865f001e 0x29fa007c3130e3e 0x21d428c86a706ce)) (q (w 0x54400381090066 0x4400988f1029e 0xc4c2b78dd30ece 0x18e4007870712ae) (w 0x17cc426890d125a 0x1dea003c5f90002 0x4e2278c7f08ea 0x96a00ac6950139))) (q (q (w 0xe6438f86f90022 0x4c5c040118626 0x13402889690f9e 0x27d40008dd31066) (w 0x4e18983990e4e 0x2f401a81c500e1 0x5444b98011037a 0x1c7c4ab8013000e)) (q (w 0x16d404e80010732 0x24ac1898833109a 0x24b400488b9002a 0x9cc12980068023) (w 0x20cc04e80010022 0x5449580091172 0x13b2003c09d0d1e 0x17cc0034011817a)))) (q (q (q (w 0x34ec000886f0002 0x381a003c0030002 0x1b643d485190102 0xe62009c9570eaa) (w 0x197c007801583ee 0x1a5449586390626 0x1b6c4ab89790e3e 0x243442685f9029e)) (q (w 0x3dc00488b9125a 0x21c43e74007800e 0x237c00380510013 0x3a003c0010bea) (w 0x17cc003400f8c72 0x21bc0008e4f0002 0x2ac00089810002 0x315401e8200800f))) (q (q (w 0x9671c80008043 0x1d4c00040278d1e 0x3772016c68f0053 0x1e42017c0010d1e) (w 0x15c45980e1009e 0xfc346802d0d26 0x2440178007004e 0xbc01680010d1e)) (q (w 0x287c78040278d1a 0x2a6c12c825305ea 0xbe6ee8000805b 0xbc000869d14b5) (w 0x255c139800e8067 0x236c1c781510d12 0x5432f4035908e 0x255c4bc871f001e))))) (q (q (q (q (w 0x5e4051400f8db6 0xedc20088dd0a1e 0xe6200ac8e90072 0x13344b6848b14ee) (w 0x104453f84d306ca 0x1a6c0dd88d90a32 0x5446b86fb0ec6 0x236c2da85830002)) (q (w 0x239c3bb88e9108e 0x1fa4007814f01ee 0x239c01a80b70176 0x211c4748df30eee) (w 0x1a5401985f511b6 0x9c00385830002 0x4726802f0bf2 0x434a8ddc801f))) (q (q (w 0x13340dd8d7a8067 0x21a405b84d30ec6 0x25e400882f50cc2 0x1c7c39187070f66) (w 0x1a744578f350732 0x239c42385b50b06 0xbc12c825300b6 0x1c02d80330eee)) (q (w 0x3934000800f004e 0x3e00089450002 0x82008c42f0001 0x11a432240218ab6) (w 0x274c3fa8b6d166e 0x22f400083cf00b2 0x42f488bd0b72 0xb402b40358042)))) (q (q (q (w 0x401f803d01c2 0xb60268007001e 0x17a445e803d0b71 0x3c01a804d0002) (w 0x13c0b24035800e 0xc3437d81c08073 0x2da411a814f062a 0x146428483b30026)) (q (w 0x2414269803911ea 0x24542da803f135a 0x24e433d893910a2 0x4400086990bd2) (w 0x38ac3fa403b8042 0x14644d680e109a6 0x23d434f867b120a 0x1a642f4893910ca))) (q (q (w 0xec02680110002 0x1c013800f006a 0x46003800f0042 0xc4405d8b050009) (w 0x230c47d890b1282 0x134c42b892102d2 0x6ac65287f8800b 0x2a6c2e880bb16fe)) (q (w 0x1466484c500ae 0xf3c4d6869509a6 0x44000881b007e 0x160038027001e) (w 0x3c00385a90059 0x4434e8005009a 0x462ad82c4800b 0x16003800f000a)))))) (q (q (q (q (q (w 0x206c00740218052 0x2da2014c021000e 0x134c549883b1de2 0x1a5434e882f1ee6) (w 0x9c003803f135a 0xa40108005001e 0x16003800f0022 0x26b40028a130001)) (q (w 0x16003800501f2 0xc241908d6b0fd1 0x73a003c2d1115e 0x1b404c81e1006e) (w 0x1ef2007c301060e 0x3c1548a970916 0x462fa8000801f 0x29c182858f0215))) (q (q (w 0x29fc2698309099e 0x8631f83650e86 0x6a426c84d50061 0x1ea44bc83910cc2) (w 0x9e36c86db0322 0x9cc013825302a1 0x1c344402984e2 0x324709402d85a2)) (q (w 0x1ecc4bc800f0cc2 0x22bc1cc871f0e46 0x2b1400388e705a2 0xc634788e911ce) (w 0xf54068801d002d 0x1ac01181cf03d6 0x27fc13183550172 0x3dc01888d701fe)))) (q (q (q (w 0x2b1447485b50052 0xb4445788e70d1e 0x17e42c188db108e 0x1c1cc40178002) (w 0x5c0a689570e3e 0xa4016804d00aa 0x236c2c185f90002 0x2b1416888af108e)) (q (w 0x44474803311ce 0x1401785b50d1e 0x198400a8e12802f 0x2e470e401591ce) (w 0xc241c880a7165e 0x1ecc3cb87a7002a 0x23a44738ac5001e 0x413a87c70d1e))) (q (q (w 0x25b2007c2d1115e 0x3dfc46b80210df6 0x211c46d80f7001e 0x405b868f11d2) (w 0x53a007c2d1115e 0x9cc013800f04a6 0x160c2fc800104e2 0xb44457884711b6)) (q (w 0x1a3c47488e7158a 0x3dc018800f8b6a 0x7ac086801a802b 0x27fc1aa8069006e) (w 0x22bc07b801511ae 0x23a44738ac505a2 0x5600780b70d1e 0x1c0bc84d30881))))) (q (q (q (q (w 0x22bc01880431832 0x1a3c47488e705a2 0x10442698c18800f 0x1f1c05c80a70612) (w 0x4c5008d6504c6 0x3c00a800711ae 0x42da8017016e 0xb4445788db0bf2)) (q (w 0x23a401988e7158a 0x14017868f0022 0x440588001128a 0x39340008dd3005e) (w 0x18f4002400f8002 0x732008c0011fa2 0x4e3b3887312d6 0xfc48280390399))) (q (q (w 0x38e42f48011001e 0x460008981000a 0x14008881b0399 0x15bc0094015801e) (w 0x440078005002a 0x156c4368d3a8023 0x400780050022 0x4e00087530023)) (q (w 0x3dcc2628f9516d1 0x26b440d8cc909a6 0x2a4c417883b079e 0x4c34a868f0d36) (w 0x141688011104e 0x440008e4f001e 0xc00080111cb2 0x3e1ea804a800b)))) (q (q (q (w 0x6416081c901a5 0x33418140118196 0x5600f80048027 0x3a00bc0011bba) (w 0x267a007c0cd008e 0xfcc26987c704ea 0x1ddc4738df31802 0x9d400384ac8033)) (q (w 0x644e5805f0f8e 0x1434786950002 0x251446c8005001e 0x17d400b8a5b1ba6) (w 0x3b7c00240078002 0x11c0094017800e 0xc0038017000a 0x4e4a28000800f))) (q (q (w 0x12b4653849309f1 0x33434c8c010bc2 0x440af8dd3001a 0x1400089eb019a) (w 0x2003c00705a2 0x1c007800d9ba6 0x16002801f000a 0x5400280650001)) (q (w 0x374c003c5f7000b 0x17d4081400f8002 0x400789448023 0x2e2f4800a802b) (w 0x38e200bc9b30001 0x1400a8001092e 0x6634a809d0d2a 0x174412982591441)))))))) (q (q (q (q (w 0x1424b80168037 0x5e0008eb1002a 0x22240b580bb0ba1 0x40c24b83cf0fe6) (w 0x42f78005086e 0x3b8c00085e90b72 0x5421b81030032 0x40d78005002e)) (q (w 0x2ec00d401d800a 0x42f988870fe2 0x6400e80171dc6 0x1400a84370206) (w 0x140d78000802f 0x5e00180170033 0x5a00dcd3b0001 0x2a00ac015003e))) (q (q (w 0x2e00280010d3a 0x125c6ee4015802a 0x44c080050002 0x767588000802f) (w 0x22010c695002d 0x17cc495831317a6 0x2e6401540098002 0x1400a8009016e)) (q (w 0x5c000801d10de 0x640078021000e 0x1e00280010022 0x3e3478009804a) (w 0x1312008c0070025 0x1400889ad00de 0x37e42d24017802a 0x122c53585ef11e6)))) (q (q (w 0x111c1fb80c7164a 0x26b41e784d309ca 0x2400a80010022 0x34ec003800f002e) (w 0xe00180070002 0x427589ad1289 0x60018007002a 0x600080070035)) (q (w 0x5400280c3040d 0x11416240038002 0x1406189290026 0x340008003002a) (w 0xc00f80008007 0x16 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1.H3 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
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
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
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
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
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
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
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
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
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
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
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
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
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
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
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
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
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
  intro h55 h67 h69 h95 h107 h123 h128
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u3 := (R u67 Z88 67)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u119 := (R u55 Z2806 55)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u61 := (R u63 (R u55 Z3238 55) 63)
  have u59 := (R u63 (R u55 Z3241 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2573165 := ⟨⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u3 3),Z3943,(R (R (R u1 Z18 1) u2 2) u3 3),(R (R (R u1 Z18 1) u2 2) u3 3)⟩,(R u82 Z1000 82),Z1886,(R u55 Z2865 55)⟩,⟨⟨Z391,Z4041,Z391,Z391⟩,Z1200,Z2057,(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z628,Z4135,Z628,Z628⟩,(R (R Z1390 u95 95) u123 123),(R (R Z2299 u47 47) u61 61),Z3559⟩,⟨Z793,Z1541,(R u98 (R u82 Z2587 82) 98),Z3824⟩⟩,⟨⟨⟨(R u67 Z175 67),Z3963,(R u67 Z175 67),(R u67 Z175 67)⟩,(R (R Z1072 u69 69) u81 81),(R u98 Z1932 98),(R (R Z2934 u59 59) u61 61)⟩,⟨⟨(R u1 Z423 1),Z4059,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1228,(R u34 Z2122 34),(R u128 Z3316 128)⟩,⟨⟨Z690,Z4151,Z690,Z690⟩,Z1413,Z2339,Z3615⟩,⟨Z815,(R u128 Z1650 128),Z2656,Z3864⟩⟩,⟨⟨⟨(R Z272 u2 2),Z3983,(R Z272 u2 2),(R Z272 u2 2)⟩,(R u82 Z1115 82),Z1985,Z2977⟩,⟨⟨Z544,Z4077,Z544,Z544⟩,(R (R Z1285 u73 73) u81 81),(R u107 Z2198 107),Z3412⟩,⟨⟨Z720,Z4167,Z720,Z720⟩,(R (R Z1471 u31 31) u61 61),Z2375,Z3703⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1742 98),(R (R Z2747 u119 119) u125 125),Z3902⟩⟩,⟨⟨⟨(R u67 Z332 67),Z4022,(R u67 Z332 67),(R u67 Z332 67)⟩,Z1161,Z2029,(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z605,Z4109,Z605,Z605⟩,(R u82 Z1329 82),(R u107 Z2250 107),Z3467⟩,⟨Z777,Z1509,(R u128 Z2480 128),Z3765⟩,⟨Z952,(R u34 Z1814 34),Z2805,Z3923⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z118 65) 67),Z3947,(R u67 (R u65 Z118 65) 67),(R u67 (R u65 Z118 65) 67)⟩,(R u82 Z1011 82),(R (R Z1903 u69 69) u97 97),(R u128 Z2896 128)⟩,⟨⟨Z399,Z4045,Z399,Z399⟩,Z1211,Z2063,(R u128 Z3217 128)⟩,⟨⟨Z633,Z4139,Z633,Z633⟩,Z1394,Z2320,Z3574⟩,⟨Z797,Z1548,(R u55 Z2601 55),Z3835⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3967,(R Z193 u66 66),(R Z193 u66 66)⟩,(R u18 Z1082 18),(R u98 Z1942 98),Z2947⟩,⟨⟨Z460,Z4063,Z460,Z460⟩,Z1235,(R u34 Z2134 34),Z3324⟩,⟨⟨Z701,Z4155,Z701,Z701⟩,Z1425,Z2351,Z3619⟩,⟨Z820,(R u34 (R u1 Z1663 1) 34),Z2680,Z3874⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z3997,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,Z1126,(R (R Z2008 u111 111) u119 119),Z2991⟩,⟨⟨(R u107 Z548 107),Z4085,(R u107 Z548 107),(R u107 Z548 107)⟩,(R u18 Z1293 18),(R (R (R u107 Z2217 107) u111 111) u123 123),Z3434⟩,⟨Z724,Z1481,Z2380,Z3735⟩,⟨(R u82 Z910 82),(R u67 Z1779 67),Z2753,Z3908⟩⟩,⟨⟨⟨Z336,Z4027,Z336,Z336⟩,(R (R Z1179 u95 95) u119 119),Z2041,(R u128 Z3110 128)⟩,⟨⟨Z611,Z4113,Z611,Z611⟩,Z1337,(R u107 Z2255 107),Z3493⟩,⟨Z781,Z1516,Z2511,Z3794⟩,⟨(R u67 Z962 67),(R u98 Z1828 98),(R u63 (R u55 Z2815 55) 63),Z3928⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z3953,(R u67 (R u65 Z128 65) 67),(R u67 (R u65 Z128 65) 67)⟩,Z1046,(R u34 Z1910 34),(R u128 Z2902 128)⟩,⟨⟨Z403,Z4049,Z403,Z403⟩,Z1215,(R Z2086 u43 43),(R u128 (R u127 Z3293 127) 128)⟩,⟨⟨Z648,Z4143,Z648,Z648⟩,Z1400,(R (R Z2328 u111 111) u125 125),Z3589⟩,⟨Z807,Z1617,(R (R Z2641 u119 119) u123 123),Z3848⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3974,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u18 Z1089 18),(R u98 Z1949 98),(R (R Z2960 u123 123) u125 125)⟩,⟨⟨Z498,Z4069,Z498,Z498⟩,Z1251,(R u98 Z2148 98),Z3333⟩,⟨⟨Z705,Z4159,Z705,Z705⟩,Z1432,Z2361,Z3635⟩,⟨Z828,(R u34 Z1719 34),Z2697,Z3879⟩⟩,⟨⟨⟨Z308,Z4009,Z308,Z308⟩,(R u55 Z1136 55),Z2013,Z2998⟩,⟨⟨(R u107 (R u67 Z558 67) 107),Z4097,(R u107 (R u67 Z558 67) 107),(R u107 (R u67 Z558 67) 107)⟩,(R u18 Z1305 18),(R (R (R u107 Z2222 107) u111 111) u123 123),Z3452⟩,⟨(R (R Z749 u31 31) u47 47),(R (R Z1497 u95 95) u125 125),(R (R Z2456 u47 47) u64 64),Z3745⟩,⟨Z917,(R u107 (R u67 Z1790 67) 107),Z2782,Z3913⟩⟩,⟨⟨⟨Z346,Z4031,Z346,Z346⟩,Z1184,Z2045,(R u128 Z3116 128)⟩,⟨⟨Z615,Z4127,Z615,Z615⟩,(R (R Z1363 u31 31) u59 59),(R u107 Z2259 107),Z3505⟩,⟨Z785,Z1529,(R (R Z2539 u81 81) u97 97),Z3801⟩,⟨(R u18 Z972 18),(R u98 Z1840 98),(R u63 (R u55 Z2823 55) 63),Z3934⟩⟩⟩,⟨⟨⟨⟨Z158,Z3957,Z158,Z158⟩,Z1058,(R u34 Z1918 34),(R Z2908 u119 119)⟩,⟨⟨(R u1 Z411 1),Z4055,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1222,(R u107 Z2102 107),(R u128 (R u127 Z3297 127) 128)⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z4147,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,Z1406,Z2332,Z3596⟩,⟨Z811,(R (R Z1631 u31 31) u64 64),(R (R Z2646 u119 119) u123 123),Z3859⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3978,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u82 Z1107 82),(R u55 Z1961 55),Z2966⟩,⟨⟨Z513,Z4073,Z513,Z513⟩,Z1265,(R u98 Z2157 98),Z3372⟩,⟨⟨Z715,Z4163,Z715,Z715⟩,Z1442,Z2365,Z3661⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1736 98),(R u55 Z2704 55),Z3897⟩⟩,⟨⟨⟨Z315,Z4017,Z315,Z315⟩,(R u55 Z1148 55),Z2021,Z3071⟩,⟨⟨Z590,Z4105,Z590,Z590⟩,(R u82 Z1322 82),Z2240,Z3462⟩,⟨(R (R Z773 u95 95) u111 111),Z1502,(R Z2461 u64 64),Z3760⟩,⟨Z948,(R u34 Z1810 34),Z2789,Z3917⟩⟩,⟨⟨⟨Z369,Z4035,Z369,Z369⟩,Z1192,Z2052,Z3196⟩,⟨⟨Z619,Z4131,Z619,Z619⟩,Z1370,Z2275,Z3536⟩,⟨Z789,Z1535,(R u34 (R u18 Z2561 18) 34),Z3817⟩,⟨(R u18 Z984 18),Z1866,Z2859,Z3938⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),Z3944,(R u67 (R u65 Z115 65) 67),(R u67 (R u65 Z115 65) 67)⟩,(R u82 Z1007 82),Z1892,(R u55 Z2866 55)⟩,⟨⟨Z395,Z4042,Z395,Z395⟩,Z1202,Z2059,(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z630,Z4136,Z630,Z630⟩,(R Z1391 u123 123),(R (R Z2300 u47 47) u61 61),Z3560⟩,⟨Z794,Z1542,Z2594,Z3825⟩⟩,⟨⟨⟨(R u67 Z176 67),Z3964,(R u67 Z176 67),(R u67 Z176 67)⟩,(R (R Z1074 u69 69) u81 81),(R u98 Z1936 98),(R (R Z2935 u59 59) u61 61)⟩,⟨⟨(R u1 Z424 1),Z4060,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1230,(R u34 Z2125 34),Z3317⟩,⟨⟨Z694,Z4152,Z694,Z694⟩,Z1421,Z2341,Z3616⟩,⟨Z816,(R u128 Z1651 128),Z2670,Z3866⟩⟩,⟨⟨⟨Z287,Z3985,Z287,Z287⟩,(R u82 Z1119 82),Z1988,Z2978⟩,⟨⟨(R u107 Z545 107),Z4078,(R u107 Z545 107),(R u107 Z545 107)⟩,(R (R Z1286 u73 73) u81 81),(R u107 Z2200 107),Z3417⟩,⟨Z721,(R (R Z1473 u31 31) u61 61),Z2376,Z3704⟩,⟨(R u82 Z906 82),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2748 u119 119) u125 125),Z3903⟩⟩,⟨⟨⟨(R u67 Z333 67),Z4024,(R u67 Z333 67),(R u67 Z333 67)⟩,Z1167,Z2031,(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z606,Z4110,Z606,Z606⟩,(R u82 Z1331 82),(R u107 Z2252 107),Z3488⟩,⟨Z778,Z1510,(R u128 Z2481 128),Z3773⟩,⟨(R u67 Z953 67),(R u34 Z1815 34),(R u63 (R u55 Z2808 55) 63),Z3924⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z125 65) 67),Z3949,(R u67 (R u65 Z125 65) 67),(R u67 (R u65 Z125 65) 67)⟩,(R u82 Z1012 82),(R (R Z1904 u69 69) u97 97),(R u128 Z2899 128)⟩,⟨⟨Z400,Z4046,Z400,Z400⟩,Z1212,Z2064,(R Z3228 u125 125)⟩,⟨⟨Z634,Z4140,Z634,Z634⟩,Z1395,(R (R Z2323 u111 111) u125 125),Z3575⟩,⟨Z804,Z1551,(R u55 Z2607 55),Z3837⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3969,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u18 Z1083 18),(R u98 Z1943 98),Z2948⟩,⟨⟨Z471,Z4064,Z471,Z471⟩,Z1239,(R u34 Z2135 34),Z3325⟩,⟨⟨Z702,Z4156,Z702,Z702⟩,Z1426,Z2356,Z3620⟩,⟨Z821,(R u34 (R u1 Z1666 1) 34),Z2681,Z3875⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z3999,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,Z1129,(R (R Z2009 u111 111) u119 119),Z2994⟩,⟨⟨(R u67 Z555 67),Z4091,(R u67 Z555 67),(R u67 Z555 67)⟩,(R u18 Z1297 18),(R (R u107 Z2218 107) u111 111),Z3437⟩,⟨Z735,Z1490,Z2435,Z3737⟩,⟨(R u82 Z912 82),(R u107 Z1780 107),Z2755,Z3909⟩⟩,⟨⟨⟨(R u67 Z343 67),Z4028,(R u67 Z343 67),(R u67 Z343 67)⟩,(R (R Z1180 u95 95) u119 119),Z2042,Z3111⟩,⟨⟨Z612,Z4124,Z612,Z612⟩,Z1341,(R u107 Z2256 107),Z3495⟩,⟨Z782,Z1525,Z2525,Z3795⟩,⟨(R u67 Z963 67),(R u98 Z1836 98),(R u63 (R u55 Z2817 55) 63),Z3930⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z129 65) 67),Z3954,(R u67 (R u65 Z129 65) 67),(R u67 (R u65 Z129 65) 67)⟩,Z1048,(R u34 Z1911 34),(R u128 Z2903 128)⟩,⟨⟨Z404,Z4050,Z404,Z404⟩,Z1216,(R u107 Z2091 107),(R u128 (R u127 Z3294 127) 128)⟩,⟨⟨Z654,Z4144,Z654,Z654⟩,Z1401,Z2329,Z3591⟩,⟨Z808,(R (R Z1628 u31 31) u64 64),(R (R Z2642 u119 119) u123 123),Z3849⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3975,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u18 Z1093 18),(R u98 Z1950 98),(R (R Z2961 u123 123) u125 125)⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z4070,(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,Z1259,(R u98 Z2151 98),Z3337⟩,⟨⟨Z707,Z4160,Z707,Z707⟩,Z1436,Z2362,Z3637⟩,⟨Z829,(R u34 Z1723 34),Z2699,Z3881⟩⟩,⟨⟨⟨Z309,Z4011,Z309,Z309⟩,(R u55 Z1139 55),Z2016,Z3001⟩,⟨⟨Z565,Z4099,Z565,Z565⟩,(R u18 Z1306 18),Z2223,Z3456⟩,⟨Z751,(R (R Z1499 u95 95) u125 125),(R (R Z2458 u47 47) u64 64),Z3756⟩,⟨Z922,(R u67 Z1791 67),Z2783,Z3914⟩⟩,⟨⟨⟨(R Z350 u69 69),Z4032,(R Z350 u69 69),(R Z350 u69 69)⟩,Z1187,Z2046,Z3117⟩,⟨⟨Z616,Z4128,Z616,Z616⟩,(R (R Z1364 u31 31) u59 59),Z2262,Z3521⟩,⟨Z786,Z1532,(R u34 (R u18 Z2551 18) 34),Z3810⟩,⟨(R u18 Z981 18),(R u98 Z1841 98),(R u63 (R u55 Z2824 55) 63),Z3935⟩⟩⟩,⟨⟨⟨⟨(R u67 Z172 67),Z3958,(R u67 Z172 67),(R u67 Z172 67)⟩,Z1064,(R u34 Z1922 34),Z2912⟩,⟨⟨(R u1 Z414 1),Z4056,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1224,(R (R Z2115 u73 73) u97 97),(R u128 (R u127 Z3298 127) 128)⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z4148,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,Z1407,Z2333,Z3604⟩,⟨Z812,Z1646,Z2647,Z3860⟩⟩,⟨⟨⟨Z249,Z3979,Z249,Z249⟩,(R u82 Z1109 82),(R u55 Z1968 55),Z2968⟩,⟨⟨Z518,Z4074,Z518,Z518⟩,Z1268,(R u98 Z2158 98),Z3385⟩,⟨⟨Z716,Z4164,Z716,Z716⟩,Z1447,Z2368,Z3670⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1737 98),(R Z2725 u61 61),Z3898⟩⟩,⟨⟨⟨Z320,Z4018,Z320,Z320⟩,(R Z1150 u31 31),Z2025,Z3087⟩,⟨⟨Z591,Z4106,Z591,Z591⟩,(R u82 Z1323 82),Z2241,Z3463⟩,⟨(R (R Z774 u95 95) u111 111),Z1503,(R u128 Z2473 128),Z3762⟩,⟨(R u67 Z949 67),(R u34 Z1811 34),Z2795,Z3918⟩⟩,⟨⟨⟨Z377,Z4036,Z377,Z377⟩,Z1196,Z2053,Z3197⟩,⟨⟨Z620,Z4132,Z620,Z620⟩,Z1381,Z2276,Z3543⟩,⟨Z790,Z1536,(R u98 (R u82 Z2577 82) 98),Z3818⟩,⟨(R u18 Z985 18),Z1875,(R u55 Z2860 55),Z3939⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),Z3945,(R u67 (R u65 Z116 65) 67),(R u67 (R u65 Z116 65) 67)⟩,(R u82 Z1008 82),(R (R Z1900 u69 69) u97 97),(R u55 Z2869 55)⟩,⟨⟨Z396,Z4043,Z396,Z396⟩,Z1205,Z2061,(R u128 Z3214 128)⟩,⟨⟨Z631,Z4137,Z631,Z631⟩,(R (R Z1392 u95 95) u123 123),(R (R Z2302 u47 47) u61 61),Z3561⟩,⟨Z795,Z1546,(R u55 Z2595 55),Z3830⟩⟩,⟨⟨⟨Z184,Z3965,Z184,Z184⟩,(R u18 Z1077 18),(R u98 Z1937 98),(R (R Z2938 u59 59) u61 61)⟩,⟨⟨(R u1 Z426 1),Z4061,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1231,(R u34 Z2128 34),Z3318⟩,⟨⟨Z695,Z4153,Z695,Z695⟩,Z1423,Z2343,Z3617⟩,⟨Z817,(R u128 Z1652 128),Z2678,Z3868⟩⟩,⟨⟨⟨Z288,Z3987,Z288,Z288⟩,(R u82 Z1120 82),Z1997,Z2989⟩,⟨⟨(R u67 Z546 67),Z4079,(R u67 Z546 67),(R u67 Z546 67)⟩,Z1288,(R u107 Z2205 107),Z3420⟩,⟨Z722,Z1478,Z2378,Z3706⟩,⟨(R u82 Z907 82),(R u107 Z1777 107),(R (R Z2750 u119 119) u125 125),Z3904⟩⟩,⟨⟨⟨Z334,Z4025,Z334,Z334⟩,(R Z1176 u95 95),Z2039,(R Z3097 u64 64)⟩,⟨⟨Z607,Z4111,Z607,Z607⟩,(R u82 Z1332 82),(R u107 Z2253 107),Z3489⟩,⟨Z779,Z1513,(R Z2483 u111 111),Z3774⟩,⟨(R u67 Z960 67),(R u98 Z1826 98),(R u63 (R u55 Z2811 55) 63),Z3925⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z3951,(R u67 (R u65 Z126 65) 67),(R u67 (R u65 Z126 65) 67)⟩,Z1021,Z1905,(R u128 Z2900 128)⟩,⟨⟨Z401,Z4047,Z401,Z401⟩,Z1213,Z2070,(R u128 (R u127 Z3291 127) 128)⟩,⟨⟨Z643,Z4141,Z643,Z643⟩,Z1398,(R (R Z2325 u111 111) u125 125),Z3578⟩,⟨Z805,Z1552,Z2624,Z3840⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3971,(R u1 Z200 1),(R u1 Z200 1)⟩,(R u18 Z1087 18),(R u98 Z1944 98),Z2958⟩,⟨⟨(R Z484 u2 2),Z4065,(R Z484 u2 2),(R Z484 u2 2)⟩,Z1242,(R u34 Z2137 34),Z3327⟩,⟨⟨Z703,Z4157,Z703,Z703⟩,Z1427,Z2357,Z3632⟩,⟨Z824,(R u34 (R u1 Z1668 1) 34),Z2682,Z3876⟩⟩,⟨⟨⟨Z300,Z4005,Z300,Z300⟩,(R u55 Z1133 55),(R (R Z2010 u111 111) u119 119),Z2995⟩,⟨⟨(R u107 (R u67 Z556 67) 107),Z4093,(R u107 (R u67 Z556 67) 107),(R u107 (R u67 Z556 67) 107)⟩,(R u18 Z1299 18),(R (R (R u107 Z2219 107) u111 111) u123 123),Z3439⟩,⟨(R (R Z747 u31 31) u47 47),(R (R Z1495 u95 95) u125 125),Z2446,Z3739⟩,⟨(R u82 Z914 82),(R u107 (R u67 Z1781 67) 107),Z2776,Z3910⟩⟩,⟨⟨⟨(R u67 Z344 67),Z4029,(R u67 Z344 67),(R u67 Z344 67)⟩,(R (R Z1181 u95 95) u119 119),Z2043,(R u128 Z3114 128)⟩,⟨⟨Z613,Z4125,Z613,Z613⟩,Z1344,(R u107 Z2257 107),Z3496⟩,⟨Z783,Z1527,(R (R Z2537 u81 81) u97 97),Z3799⟩,⟨Z970,(R u98 Z1837 98),(R u63 (R u55 Z2820 55) 63),Z3931⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z130 65) 67),Z3955,(R u67 (R u65 Z130 65) 67),(R u67 (R u65 Z130 65) 67)⟩,Z1051,(R u34 Z1916 34),Z2904⟩,⟨⟨Z405,Z4051,Z405,Z405⟩,Z1217,(R u107 Z2093 107),(R u128 (R u127 Z3295 127) 128)⟩,⟨⟨Z660,Z4145,Z660,Z660⟩,Z1403,Z2330,Z3593⟩,⟨Z809,(R (R Z1629 u31 31) u64 64),(R Z2643 u119 119),Z3854⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3976,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u18 Z1094 18),Z1955,(R (R Z2964 u123 123) u125 125)⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z4071,(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,Z1260,(R u98 Z2152 98),Z3339⟩,⟨⟨Z713,Z4161,Z713,Z713⟩,Z1437,Z2363,Z3639⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 (R Z1729 u2 2) 34),Z2700,Z3895⟩⟩,⟨⟨⟨Z310,Z4013,Z310,Z310⟩,(R u55 Z1142 55),Z2019,Z3015⟩,⟨⟨Z575,Z4101,Z575,Z575⟩,(R u82 Z1316 82),Z2235,Z3458⟩,⟨Z752,Z1500,(R (R Z2459 u47 47) u64 64),Z3758⟩,⟨Z926,(R u107 (R u67 Z1792 67) 107),Z2787,Z3915⟩⟩,⟨⟨⟨Z353,Z4033,Z353,Z353⟩,Z1190,Z2047,Z3177⟩,⟨⟨Z617,Z4129,Z617,Z617⟩,(R (R Z1366 u31 31) u59 59),Z2265,Z3524⟩,⟨Z787,Z1533,(R u34 (R u18 Z2557 18) 34),Z3813⟩,⟨(R u18 Z982 18),Z1850,(R u63 (R u55 Z2826 55) 63),Z3936⟩⟩⟩,⟨⟨⟨⟨(R u67 Z173 67),Z3959,(R u67 Z173 67),(R u67 Z173 67)⟩,(R (R Z1070 u69 69) u81 81),(R u34 Z1923 34),Z2922⟩,⟨⟨(R u1 Z417 1),Z4057,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1225,Z2117,(R u128 (R u127 Z3299 127) 128)⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z4149,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,Z1411,Z2335,Z3613⟩,⟨Z813,(R u128 Z1647 128),Z2652,Z3861⟩⟩,⟨⟨⟨Z261,Z3980,Z261,Z261⟩,(R u82 Z1113 82),(R u55 Z1974 55),Z2969⟩,⟨⟨Z524,Z4075,Z524,Z524⟩,Z1274,(R u98 Z2160 98),Z3395⟩,⟨⟨Z718,Z4165,Z718,Z718⟩,(R (R Z1469 u31 31) u61 61),Z2370,Z3688⟩,⟨(R u18 Z890 18),(R u98 Z1739 98),Z2732,Z3900⟩⟩,⟨⟨⟨(R Z323 u3 3),Z4019,(R Z323 u3 3),(R Z323 u3 3)⟩,Z1156,Z2026,(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z594,Z4107,Z594,Z594⟩,(R u82 Z1325 82),Z2242,Z3464⟩,⟨(R (R Z775 u95 95) u111 111),Z1504,(R u128 Z2475 128),Z3763⟩,⟨Z950,(R u34 Z1812 34),Z2800,Z3919⟩⟩,⟨⟨⟨Z378,Z4038,Z378,Z378⟩,Z1197,Z2055,(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z621,Z4133,Z621,Z621⟩,(R Z1388 u95 95),(R (R Z2297 u47 47) u61 61),Z3546⟩,⟨Z791,Z1538,(R u98 (R u82 Z2583 82) 98),Z3821⟩,⟨(R u82 Z997 82),Z1880,(R u55 Z2862 55),Z3940⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),Z3946,(R u67 (R u65 Z117 65) 67),(R u67 (R u65 Z117 65) 67)⟩,(R u82 Z1009 82),(R (R Z1901 u69 69) u97 97),Z2875⟩,⟨⟨Z398,Z4044,Z398,Z398⟩,Z1210,Z2062,(R u128 Z3216 128)⟩,⟨⟨Z632,Z4138,Z632,Z632⟩,(R (R Z1393 u95 95) u123 123),Z2309,Z3572⟩,⟨Z796,Z1547,Z2598,Z3833⟩⟩,⟨⟨⟨Z185,Z3966,Z185,Z185⟩,(R u18 Z1081 18),(R u98 Z1938 98),Z2946⟩,⟨⟨Z459,Z4062,Z459,Z459⟩,Z1234,(R u34 Z2131 34),Z3321⟩,⟨⟨Z700,Z4154,Z700,Z700⟩,Z1424,Z2345,Z3618⟩,⟨Z818,(R Z1653 u95 95),Z2679,Z3873⟩⟩,⟨⟨⟨Z293,Z3993,Z293,Z293⟩,(R u82 Z1121 82),(R (R Z2005 u111 111) u119 119),Z2990⟩,⟨⟨(R u107 (R u67 Z547 67) 107),Z4083,(R u107 (R u67 Z547 67) 107),(R u107 (R u67 Z547 67) 107)⟩,(R u18 Z1290 18),(R u107 Z2211 107),Z3432⟩,⟨Z723,Z1479,Z2379,Z3733⟩,⟨(R u82 Z909 82),Z1778,(R (R Z2752 u119 119) u125 125),Z3906⟩⟩,⟨⟨⟨Z335,Z4026,Z335,Z335⟩,(R (R Z1177 u95 95) u119 119),Z2040,(R u128 Z3109 128)⟩,⟨⟨Z609,Z4112,Z609,Z609⟩,(R u82 Z1334 82),(R u107 Z2254 107),Z3491⟩,⟨Z780,Z1515,Z2488,Z3793⟩,⟨Z961,(R u98 Z1827 98),(R u63 (R u55 Z2814 55) 63),Z3926⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z127 65) 67),Z3952,(R u67 (R u65 Z127 65) 67),(R u67 (R u65 Z127 65) 67)⟩,Z1023,(R u34 Z1906 34),Z2901⟩,⟨⟨Z402,Z4048,Z402,Z402⟩,Z1214,Z2083,(R u128 (R u127 Z3292 127) 128)⟩,⟨⟨Z647,Z4142,Z647,Z647⟩,Z1399,(R (R Z2326 u111 111) u125 125),Z3579⟩,⟨Z806,Z1606,Z2636,Z3841⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3972,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u18 Z1088 18),(R u98 Z1948 98),(R (R Z2959 u123 123) u125 125)⟩,⟨⟨Z497,Z4067,Z497,Z497⟩,Z1248,(R u98 Z2145 98),Z3328⟩,⟨⟨Z704,Z4158,Z704,Z704⟩,Z1428,Z2359,Z3633⟩,⟨Z827,(R u34 (R u1 Z1669 1) 34),Z2694,Z3878⟩⟩,⟨⟨⟨Z302,Z4007,Z302,Z302⟩,Z1135,Z2011,Z2997⟩,⟨⟨(R u107 Z557 107),Z4095,(R u107 Z557 107),(R u107 Z557 107)⟩,(R u18 Z1303 18),(R (R (R u107 Z2221 107) u111 111) u123 123),Z3445⟩,⟨(R (R Z748 u31 31) u47 47),(R (R Z1496 u95 95) u125 125),Z2453,Z3741⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R u107 Z1789 107),Z2781,Z3912⟩⟩,⟨⟨⟨(R u67 Z345 67),Z4030,(R u67 Z345 67),(R u67 Z345 67)⟩,Z1182,Z2044,(R u128 Z3115 128)⟩,⟨⟨Z614,Z4126,Z614,Z614⟩,Z1355,(R u107 Z2258 107),Z3498⟩,⟨Z784,Z1528,(R (R Z2538 u81 81) u97 97),Z3800⟩,⟨(R u18 Z971 18),(R u98 Z1839 98),(R u63 (R u55 Z2821 55) 63),Z3933⟩⟩⟩,⟨⟨⟨⟨(R u67 Z139 67),Z3956,(R u67 Z139 67),(R u67 Z139 67)⟩,Z1053,(R u34 Z1917 34),(R u128 Z2905 128)⟩,⟨⟨(R u1 Z408 1),Z4053,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1218,Z2096,(R u128 (R u127 Z3296 127) 128)⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z4146,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,Z1404,Z2331,Z3595⟩,⟨Z810,(R (R Z1630 u31 31) u64 64),(R (R Z2645 u119 119) u123 123),Z3858⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3977,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z1103 82),Z1958,Z2965⟩,⟨⟨Z512,Z4072,Z512,Z512⟩,Z1262,(R u98 Z2154 98),Z3341⟩,⟨⟨Z714,Z4162,Z714,Z714⟩,Z1439,Z2364,Z3641⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1735 98),(R u55 Z2703 55),Z3896⟩⟩,⟨⟨⟨Z314,Z4015,Z314,Z314⟩,(R u55 Z1145 55),Z2020,Z3017⟩,⟨⟨Z588,Z4104,Z588,Z588⟩,(R u82 Z1319 82),Z2239,Z3460⟩,⟨(R Z772 u111 111),Z1501,(R (R Z2460 u47 47) u64 64),Z3759⟩,⟨(R Z940 u3 3),Z1799,Z2788,Z3916⟩⟩,⟨⟨⟨Z363,Z4034,Z363,Z363⟩,Z1191,Z2051,Z3194⟩,⟨⟨Z618,Z4130,Z618,Z618⟩,(R (R Z1367 u31 31) u59 59),Z2267,Z3525⟩,⟨Z788,Z1534,(R u34 (R u18 Z2560 18) 34),Z3816⟩,⟨(R u18 Z983 18),Z1852,(R u55 Z2829 55),Z3937⟩⟩⟩,⟨⟨⟨⟨(R u67 Z174 67),Z3960,(R u67 Z174 67),(R u67 Z174 67)⟩,(R Z1071 u81 81),(R u34 Z1924 34),(R (R Z2933 u59 59) u61 61)⟩,⟨⟨(R u1 Z420 1),Z4058,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1227,(R u34 Z2119 34),(R u128 (R u127 Z3300 127) 128)⟩,⟨⟨Z671,Z4150,Z671,Z671⟩,Z1412,Z2337,Z3614⟩,⟨Z814,Z1649,Z2655,Z3863⟩⟩,⟨⟨⟨Z262,Z3981,Z262,Z262⟩,(R u82 Z1114 82),(R Z1980 u47 47),Z2972⟩,⟨⟨(R u67 Z543 67),Z4076,(R u67 Z543 67),(R u67 Z543 67)⟩,(R (R Z1282 u73 73) u81 81),(R u98 Z2161 98),Z3399⟩,⟨⟨Z719,Z4166,Z719,Z719⟩,(R (R Z1470 u31 31) u61 61),Z2374,Z3697⟩,⟨(R u18 Z891 18),(R u98 Z1740 98),Z2745,Z3901⟩⟩,⟨⟨⟨(R u67 Z331 67),Z4020,(R u67 Z331 67),(R u67 Z331 67)⟩,Z1158,Z2028,(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z601,Z4108,Z601,Z601⟩,(R u82 Z1328 82),Z2243,Z3465⟩,⟨(R (R Z776 u95 95) u111 111),Z1507,(R u128 Z2478 128),Z3764⟩,⟨(R u67 Z951 67),(R u34 Z1813 34),Z2801,Z3922⟩⟩,⟨⟨⟨Z385,Z4040,Z385,Z385⟩,Z1199,Z2056,(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z622,Z4134,Z622,Z622⟩,(R (R Z1389 u95 95) u123 123),(R Z2298 u47 47),Z3553⟩,⟨Z792,Z1540,(R u98 (R u82 Z2586 82) 98),Z3823⟩,⟨(R u82 Z998 82),Z1881,(R u55 Z2863 55),Z3941⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
