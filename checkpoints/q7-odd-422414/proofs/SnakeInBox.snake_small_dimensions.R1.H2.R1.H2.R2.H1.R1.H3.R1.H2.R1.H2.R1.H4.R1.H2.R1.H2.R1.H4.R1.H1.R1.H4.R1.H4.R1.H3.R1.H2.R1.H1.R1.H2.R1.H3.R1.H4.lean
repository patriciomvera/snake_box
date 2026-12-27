import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s2396633 : Store4 := (node (node (node (node (node (lf 90119) (lf 26941189365777) (lf 50033618231379) (lf 3227941)) (node (lf 113810124955783) (lf 101167352135830) (lf 423388948615282762) (lf 131951059927056)) (node (lf 14563877015) (lf 4228341791) (lf 136904835915977) (lf 933923)) (node (lf 100617059377319) (lf 50033081278475) (lf 136355885383860) (lf 13825441870))) (node (node (lf 11208417415) (lf 132504104607919) (lf 6241853525) (lf 3342661)) (node (lf 14026940559) (lf 35737953443865) (lf 6376087631) (lf 131951596797976)) (node (lf 270231922305826828) (lf 581699) (lf 1663147) (lf 11677876270)) (node (lf 12416524455) (lf 15906480331) (lf 66528305946681) (lf 15436914790))) (node (node (lf 10403045515) (lf 63225878437907) (lf 119311441748119) (lf 3162467)) (node (lf 29139004497941) (lf 136902151184537) (lf 893029) (lf 131951865233436)) (node (lf 1581213) (lf 56630687948871) (lf 13503521126143398363182) (lf 13825065018)) (node (lf 1417261) (lf 114912858267791) (lf 576529479565672540) (lf 16643981426))) (node (node (lf 1171471) (lf 16443187381) (lf 12691900403601495457864) (lf 3187075)) (node (lf 118209782161559) (lf 68723570860061) (lf 127558852821158) (lf 10604134430)) (node (lf 1482915) (lf 5436416071) (lf 1085497268139327664) (lf 126456722931776)) (node (lf 1433647) (lf 132505178595533) (lf 8658067577) (lf 1433647)))) (node (node (node (lf 1335431) (lf 62125695688721) (lf 63228026183699) (lf 3244331)) (node (lf 7600770206283894702214) (lf 1515577) (lf 1810525) (lf 85772107743256)) (node (lf 17044376608779) (lf 1581121) (lf 8855486620552901755048) (lf 1015843)) (node (lf 127005875364007) (lf 13893214411) (lf 8121147479) (lf 126458199326806))) (node (node (lf 22541666230281) (lf 132503030833297) (lf 14295916693) (lf 3244363)) (node (lf 5570453523) (lf 94300641405253634983526424) (lf 6375989279) (lf 86871887822876)) (node (lf 14832345243) (lf 11953940565911115726914) (lf 68727060930605) (lf 105565330604086)) (node (lf 12416524425) (lf 15906611405) (lf 4722911483303528562744) (lf 1876082))) (node (node (lf 13624369291) (lf 98968060313746) (lf 972895731106496662) (lf 3211625)) (node (lf 1237015) (lf 279256166205636650) (lf 1941733) (lf 10940039198)) (node (lf 864778000343957648) (lf 98531217821732469624815622) (lf 4722875450107926216784) (lf 1876026)) (node (lf 7315234859) (lf 114363102478478) (lf 563013732344234044) (lf 7315234859))) (node (node (lf 43433863553039) (lf 1499191) (lf 14564384969) (lf 85771570872336)) (node (lf 100615985488007) (lf 68723839311901) (lf 1908841) (lf 11678277678)) (node (lf 1482925) (lf 7047159881) (lf 63228563054643) (lf 12885917760)) (node (lf 4058562945784431853582) (lf 16174948559) (lf 8658034753) (lf 4058562945784431853582)))) (node (node (node (lf 89070240874630) (lf 91882494582086001678942224) (lf 14363033811) (lf 3326259)) (node (lf 7600842271574514024582) (lf 35737953558569) (lf 51133398229021) (lf 100065759117336)) (node (lf 50031738724379) (lf 576496490592567344) (lf 15906660555) (lf 105564793733166)) (node (lf 8486285992611741450374) (lf 5436448843) (lf 7986896951) (lf 14362312790))) (node (node (lf 900812294652502150) (lf 8855234388183685070992) (lf 9003002018649834406036) (lf 3211601)) (node (lf 10403111059) (lf 106115288719529) (lf 1777873) (lf 10469457948)) (node (lf 87421510402190) (lf 1745101) (lf 132507057627309) (lf 15369420854)) (node (lf 32438747504683) (lf 44535523139655) (lf 136904835801273) (lf 1876092))) (node (node (lf 15944059559947) (lf 7852171315) (lf 1777753) (lf 3342701)) (node (lf 47832447000599) (lf 1548349) (lf 56631493189671) (lf 105563719991326)) (node (lf 811043) (lf 127008023109831) (lf 132507057856721) (lf 16643981370)) (node (lf 12684992683) (lf 62127843434573) (lf 1056831) (lf 12684992683))) (node (node (lf 113809185431687) (lf 4353710855362368028694) (lf 119311441666201) (lf 100065222246416)) (node (lf 6715326495144419672198) (lf 106115557073053) (lf 66527500755017) (lf 12886237248)) (node (lf 1368103) (lf 13490512009) (lf 531487984525656114) (lf 1015875)) (node (lf 97318524510351) (lf 14027432081) (lf 3187075) (lf 97318524510351)))) (node (node (node (lf 13355786375) (lf 106114751783081) (lf 1744981) (lf 3195205)) (node (lf 360314359609671692) (lf 66524279136297) (lf 14832803997) (lf 117657945423896)) (node (lf 85772310036618) (lf 12953559225) (lf 15906463915) (lf 11677769774)) (node (lf 3825606697) (lf 7315628109) (lf 113038991888536552793096246) (lf 16107044954))) (node (node (lf 5033517067) (lf 63225610018867) (lf 3468384250458863616022) (lf 3293523)) (node (lf 14161240211) (lf 136901614297241) (lf 13060808269526108487714) (lf 117658213859356)) (node (lf 1302673) (lf 1630279) (lf 7584210991) (lf 136351656640566)) (node (lf 11745468587) (lf 4058707078566841466894) (lf 136904768684216) (lf 15436054630))) (node (node (lf 9887797121271134789642) (lf 12148170901) (lf 48934106505241) (lf 3309941)) (node (lf 100615582834835) (lf 68723839311931) (lf 128108608643271) (lf 10603937822)) (node (lf 1859747) (lf 963883583378350214) (lf 132506990739632) (lf 117660629778496)) (node (lf 15906250925) (lf 62127843434513) (lf 909407) (lf 15906250925))) (node (node (lf 96217938911371) (lf 101717107859607) (lf 16711885001) (lf 117657408552976)) (node (lf 396330512580509704) (lf 4362592303) (lf 108807751488355205353373736) (lf 1335386)) (node (lf 30239724199943) (lf 15638012041) (lf 68727597867061) (lf 126457662455886)) (node (lf 96768768688270) (lf 132505178546321) (lf 3293453) (lf 96768768688270))))) (node (node (node (node (lf 9518817198302440800262) (lf 26941189333009) (lf 63228026200147) (lf 3309861)) (node (lf 113811198697607) (lf 828762948696850582) (lf 423388948615282714) (lf 9664610320)) (node (lf 12416393353) (lf 4228309039) (lf 136904835915945) (lf 1335410)) (node (lf 127005338443943) (lf 99739700883462732043010058) (lf 134705476960436) (lf 14362034262))) (node (node (lf 13355901063) (lf 132503030849681) (lf 14564368595) (lf 3162439)) (node (lf 14027202705) (lf 66524816023593) (lf 6376087583) (lf 10201481240)) (node (lf 414347110381682700) (lf 614467) (lf 129757540335786) (lf 136351119769646)) (node (lf 15637749927) (lf 14832771277) (lf 70926621024345) (lf 16107044965))) (node (node (lf 11476787339) (lf 92487031301390908245950482) (lf 119311441649815) (lf 3309923)) (node (lf 46731190542357) (lf 7084382990303170461848) (lf 958565) (lf 10469916700)) (node (lf 1253521) (lf 47834057990151) (lf 1974385) (lf 14362001466)) (node (lf 3288703019) (lf 113813078204559) (lf 576529479565672508) (lf 1015922))) (node (node (lf 43431850270727) (lf 16443220149) (lf 14564384981) (lf 3219847)) (node (lf 100615985488019) (lf 68723839311925) (lf 1044962122311188646) (lf 136350046027806)) (node (lf 1417385) (lf 5973286983) (lf 65428794531891) (lf 131954281152576)) (node (lf 61026184060971) (lf 114912858316945) (lf 8658067569) (lf 61026184060971)))) (node (node (node (lf 1204363) (lf 35737416605713) (lf 102158438002440724053245970) (lf 3326251)) (node (lf 7600842263877932630150) (lf 35737953558581) (lf 68725718605909) (lf 86871619387416)) (node (lf 32437673631771) (lf 35738222010417) (lf 9150634525732254580904) (lf 1335420)) (node (lf 127005338427527) (lf 113813212455051) (lf 8121147447) (lf 131955757547606))) (node (node (lf 40133852274697) (lf 132504104607913) (lf 14832836821) (lf 3293515)) (node (lf 10134659219) (lf 106115288719541) (lf 14832836817) (lf 10940022812)) (node (lf 8117414155484147122316) (lf 1679561) (lf 13429734148748914294828) (lf 113261912113206)) (node (lf 15637881001) (lf 14832738445) (lf 4722911483303528431672) (lf 16643981413))) (node (node (lf 13624500363) (lf 1482805) (lf 118761685926038) (lf 3342697)) (node (lf 17044108140551) (lf 279256166205636634) (lf 2007269) (lf 95668115193886)) (node (lf 319523) (lf 118211393167559) (lf 4722875450107926216752) (lf 15435874362)) (node (lf 7315267629) (lf 114363102445710) (lf 1056887) (lf 7315267629))) (node (node (lf 43433863667727) (lf 65424767508531) (lf 16711885015) (lf 86871082516496)) (node (lf 118208171532423) (lf 68723570810909) (lf 66528037642343) (lf 12215148598)) (node (lf 1876141) (lf 14027399367) (lf 531488535422451794) (lf 737347)) (node (lf 4058562945784431820814) (lf 14027448465) (lf 8657969217) (lf 4058562945784431820814)))) (node (node (node (lf 2617319431) (lf 106114751783085) (lf 117661972979858) (lf 3211577)) (node (lf 1187857) (lf 35737953558553) (lf 68725718605853) (lf 10201022488)) (node (lf 50031738740763) (lf 576496490592534576) (lf 15906660523) (lf 113261375242286)) (node (lf 8486322021408760414342) (lf 6241755211) (lf 7986798679) (lf 827482))) (node (node (lf 1138699) (lf 8855301943827363070096) (lf 1761367) (lf 3244369)) (node (lf 12013723795) (lf 136902151184567) (lf 14765719760) (lf 105563585773596)) (node (lf 12953313437) (lf 1876173) (lf 1080994217999302828) (lf 126456051843126)) (node (lf 32438747488267) (lf 61028197556295) (lf 136905574121688) (lf 131956831289446))) (node (node (lf 24740957921293) (lf 4094107701) (lf 66526426882133) (lf 3162479)) (node (lf 47830836371475) (lf 35738222026805) (lf 4353927054535982596134) (lf 10603749406)) (node (lf 1368227) (lf 118211393151111) (lf 132507057856689) (lf 1015866)) (node (lf 15906218155) (lf 44535523155985) (lf 974959) (lf 15906218155))) (node (node (lf 96217938927759) (lf 4353710854812276670486) (lf 136903762043033) (lf 9664151568)) (node (lf 7895918115861830975622) (lf 103915929829532) (lf 66527500754985) (lf 13825761358)) (node (lf 30239724216359) (lf 14564335817) (lf 2007157) (lf 117661569302606)) (node (lf 97318524477583) (lf 132505178579089) (lf 3293443) (lf 97318524477583)))) (node (node (node (lf 10134610055) (lf 97318524493969) (lf 6241820755) (lf 3227973)) (node (lf 360314359609671688) (lf 66524279136281) (lf 14832738461) (lf 10201284632)) (node (lf 86871821664394) (lf 12953559217) (lf 1859787) (lf 15369355310)) (node (lf 7046832169) (lf 7315496973) (lf 2039929) (lf 933978))) (node (node (lf 2730307288387953983499) (lf 32439150206995) (lf 4353854988144777773078) (lf 3277145)) (node (lf 14161436819) (lf 136902151184565) (lf 126459139874978) (lf 10469720092)) (node (lf 1581215) (lf 47834058006599) (lf 7449927759) (lf 12214829110)) (node (lf 11611234443) (lf 4058707078016750108686) (lf 1121530463204868280) (lf 16107061360))) (node (node (lf 95117487743115) (lf 16443154611) (lf 66526426882073) (lf 3342709)) (node (lf 118207768879251) (lf 33539064504349) (lf 128108608643239) (lf 15369224222)) (node (lf 10773348927599370633250) (lf 1035941177416278150) (lf 1085497268139327664) (lf 12885639232)) (node (lf 15906349229) (lf 62127843418129) (lf 909375) (lf 15906349229))) (node (node (lf 113810124955787) (lf 100617327796375) (lf 14564270233) (lf 9664413712)) (node (lf 396347555212083220) (lf 4362592287) (lf 136905372803303) (lf 15436374118)) (node (lf 56628540203047) (lf 8560262142083443769480) (lf 112434528969722038816768052) (lf 131955220676686)) (node (lf 96768768655502) (lf 16174948497) (lf 3326221) (lf 96768768655502))))) (node (node (node (node (lf 1138823) (lf 35737416622097) (lf 63228026216531) (lf 3326245)) (node (lf 113811198828687) (lf 101167352037526) (lf 423388948615217178) (lf 136349106503696)) (node (lf 7969822186296669536392) (lf 4228309023) (lf 136905372803273) (lf 16643981347)) (node (lf 127005875314855) (lf 12175202411205714526218) (lf 8121147507) (lf 14362124374))) (node (node (lf 13356032135) (lf 106114751766673) (lf 14832804051) (lf 3211591)) (node (lf 7674638247921714299016) (lf 66524816023577) (lf 6376054863) (lf 136349643374616)) (node (lf 414364153013288980) (lf 680003) (lf 1941613) (lf 11677958190)) (node (lf 12416589993) (lf 15906513101) (lf 70926621024313) (lf 16108003440))) (node (node (lf 13624270987) (lf 100617462112403) (lf 118211661586583) (lf 3342691)) (node (lf 810733705035423890) (lf 9150449853405299277976) (lf 1876195) (lf 136349911810076)) (node (lf 1581209) (lf 56630151012359) (lf 62129856946257) (lf 737338)) (node (lf 4094009387) (lf 114363102478534) (lf 576529479565541436) (lf 16644014200))) (node (node (lf 25840603766799) (lf 16443154581) (lf 136903762043093) (lf 3309953)) (node (lf 118208171532435) (lf 35738221912093) (lf 127558852591782) (lf 10604216350)) (node (lf 1482921) (lf 7047028807) (lf 64329148424243) (lf 12885835840)) (node (lf 61026184060967) (lf 14027448521) (lf 8658067521) (lf 61026184060967)))) (node (node (node (lf 1335435) (lf 35737416572945) (lf 102158438020455122562727954) (lf 3244337)) (node (lf 7600842271574581174410) (lf 31339772813337) (lf 51133398294557) (lf 10939990040)) (node (lf 50029859676187) (lf 4722659250934311747632) (lf 9150666052578913616040) (lf 100067235512366)) (node (lf 127005875298439) (lf 13893197963) (lf 7986896999) (lf 14362230870))) (node (node (lf 756688309946753158) (lf 132504104607889) (lf 16443449557) (lf 3342667)) (node (lf 10403094675) (lf 101717107974297) (lf 1810649) (lf 95667980976156)) (node (lf 1302559) (lf 1745097) (lf 16175177933) (lf 117659958689846)) (node (lf 15637749897) (lf 15906480269) (lf 4722911483302723125304) (lf 16644874360))) (node (node (lf 7453250302387237781643) (lf 3825639475) (lf 118761685827734) (lf 3244397)) (node (lf 30238650343447) (lf 279256166205571098) (lf 1892455) (lf 100066161770526)) (node (lf 352291) (lf 127007486189767) (lf 4722875450107926020144) (lf 16107044922)) (node (lf 7315365933) (lf 113813011087502) (lf 1056879) (lf 7315365933))) (node (node (lf 96216999387275) (lf 4353710855362368127014) (lf 14564384921) (lf 10939924496)) (node (lf 118209782210711) (lf 68723570745373) (lf 62129454243913) (lf 475171)) (node (lf 1876149) (lf 14564270279) (lf 531488535422451762) (lf 16107044931)) (node (lf 4058562945234340462606) (lf 132505178595473) (lf 14167680481138641338432) (lf 4058562945234340462606)))) (node (node (node (lf 2582715319200744800263) (lf 97318524526737) (lf 14228807826) (lf 3350935)) (node (lf 44531361882121) (lf 66524816023607) (lf 68725718556701) (lf 105563317338136)) (node (lf 86871888846994) (lf 576496490458316848) (lf 1941707) (lf 117659421818926)) (node (lf 8486322024707295297670) (lf 7315497035) (lf 7986798647) (lf 1876058))) (node (node (lf 2885787659) (lf 1466419) (lf 48934106587207) (lf 3293521)) (node (lf 14161207443) (lf 101717107875993) (lf 1859683) (lf 10469531676)) (node (lf 1302685) (lf 1876181) (lf 7584211047) (lf 131953610063926)) (node (lf 10994466657705893576714) (lf 4058707078566841499718) (lf 136905574121656) (lf 15435972710))) (node (node (lf 42333143965709) (lf 12416622771) (lf 48934106603545) (lf 3244399)) (node (lf 47830836371463) (lf 35738222026797) (lf 4353927054535982366758) (lf 113260301500446)) (node (lf 1400995) (lf 127007486173319) (lf 132506789224625) (lf 12885450816)) (node (lf 12685025453) (lf 62127843434569) (lf 974943) (lf 12685025453))) (node (node (lf 113810124972175) (lf 101717107957927) (lf 16711885013) (lf 105562780467216)) (node (lf 7896026202252887867526) (lf 4362592315) (lf 108807456308923179341512744) (lf 14362632278)) (node (lf 56628003282983) (lf 15638077641) (lf 68727597867123) (lf 13825163342)) (node (lf 96218744414351) (lf 16174948553) (lf 3326211) (lf 96218744414351)))) (node (node (node (lf 11208351879) (lf 132503030849705) (lf 7852433491) (lf 3260741)) (node (lf 9731956873) (lf 35737953542169) (lf 121510263619740) (lf 15369175064)) (node (lf 1286173) (lf 12953526449) (lf 1859755) (lf 126455514972206)) (node (lf 7046897705) (lf 14027432139) (lf 66528440393833) (lf 16643981402))) (node (node (lf 9597722763) (lf 32439284424723) (lf 4353854988144777674774) (lf 3244381)) (node (lf 1220629) (lf 136901614280857) (lf 827491) (lf 15369207836)) (node (lf 1286297) (lf 56630151028807) (lf 7449927727) (lf 12885426234)) (node (lf 11745452171) (lf 114912858300615) (lf 70926889558109) (lf 136355548954736))) (node (node (lf 918820095555379338) (lf 12685090997) (lf 66526426865689) (lf 3252619)) (node (lf 100615985504407) (lf 33539064438813) (lf 128108608413863) (lf 126454441230366)) (node (lf 1384611) (lf 1035945575462789254) (lf 132506990543024) (lf 12885729344)) (node (lf 15906218125) (lf 12396716465226540220488) (lf 778303) (lf 15906218125))) (node (node (lf 113811198697611) (lf 828762948696850582) (lf 16711884953) (lf 15369109520)) (node (lf 396347555212083208) (lf 4228341815) (lf 132506789404873) (lf 16107044899)) (node (lf 56628003266567) (lf 1663051) (lf 112434676557187076642734132) (lf 13825359950)) (node (lf 96218677297294) (lf 8855378520966094717072) (lf 3178789) (lf 96218677297294))))) (node (node (node (node (lf 1204359) (lf 62126769446959) (lf 50033618214931) (lf 3162407)) (node (lf 6420178585566483398790) (lf 100617260679318) (lf 423388398255423514) (lf 9664692240)) (node (lf 1269787) (lf 4228243487) (lf 136905372803241) (lf 16644333688)) (node (lf 100617059360903) (lf 12175256454401242972170) (lf 8121147495) (lf 15369683030))) (node (node (lf 13745036271623) (lf 132504104607917) (lf 16443416787) (lf 3162443)) (node (lf 3422724115) (lf 94300641436780481776877608) (lf 6376054815) (lf 10201563160)) (node (lf 414364153013288972) (lf 811075) (lf 68727060930637) (lf 12214288438)) (node (lf 15637815465) (lf 14027432077) (lf 4722911483303528562776) (lf 933989))) (node (node (lf 11476885643) (lf 819754100241744018) (lf 118761685926086) (lf 3178857)) (node (lf 954862087519248530) (lf 33539064487979) (lf 1908965) (lf 10469998620)) (node (lf 1581201) (lf 98531217785703672605851654) (lf 62129856946225) (lf 827450)) (node (lf 3020251149) (lf 936862535504150670) (lf 576529479028670524) (lf 3020251149))) (node (node (lf 43432789811215) (lf 9002857885867424759956) (lf 119311441764505) (lf 83572547584016)) (node (lf 118209782145171) (lf 68723839311917) (lf 127008761233574) (lf 11677319203)) (node (lf 1876137) (lf 5973352521) (lf 65428660052019) (lf 136352327729216)) (node (lf 61026049810471) (lf 132505178595529) (lf 8658034801) (lf 61026049810471)))) (node (node (node (lf 1335443) (lf 62126769446929) (lf 118211795902611) (lf 3309875)) (node (lf 7600842271574581174406) (lf 66524279136309) (lf 68725718605901) (lf 95667712540696)) (node (lf 50029725442067) (lf 576496490592567352) (lf 1941731) (lf 11677417518)) (node (lf 6715398561535624495238) (lf 113263389532298) (lf 7986896983) (lf 136353804124246))) (node (node (lf 900812294115631238) (lf 7084346957107568115856) (lf 16443482325) (lf 3178833)) (node (lf 12013707411) (lf 136901614297269) (lf 1810641) (lf 100066027552796)) (node (lf 10671546511) (lf 1876169) (lf 16175177901) (lf 12214550582)) (node (lf 1400875) (lf 1695823) (lf 136905641238745) (lf 1015909))) (node (node (lf 1155085) (lf 3557187605) (lf 118211594469526) (lf 3309933)) (node (lf 47830836387863) (lf 279255615845777434) (lf 61029942616163) (lf 10603675678)) (node (lf 417827) (lf 127008023060679) (lf 4722875450107657584688) (lf 933946)) (node (lf 11879686315) (lf 1712209) (lf 1056863) (lf 11879686315))) (node (node (lf 113809185431691) (lf 4353710855362368126998) (lf 136903762043081) (lf 95667175669776)) (node (lf 118209782145159) (lf 106115557138589) (lf 62129454243881) (lf 1335354)) (node (lf 1026919682631073954) (lf 15638012103) (lf 531488535422320690) (lf 933955)) (node (lf 97318524510375) (lf 16174948557) (lf 3162371) (lf 97318524510375)))) (node (node (node (lf 9597689991) (lf 132503030849709) (lf 14363025554) (lf 3178821)) (node (lf 216182128902242312) (lf 31339772715033) (lf 12839492372788570325020) (lf 113259898847256)) (node (lf 86871888846986) (lf 106115557171377) (lf 1941675) (lf 11677679662)) (node (lf 3825541159) (lf 6241787981) (lf 7986667575) (lf 15435874394))) (node (node (lf 2885902347) (lf 32439284441139) (lf 4353854988144777773126) (lf 3277139)) (node (lf 12013756563) (lf 136901614297257) (lf 13060754226330580041762) (lf 113260167282716)) (node (lf 1302681) (lf 125358554317000) (lf 7584211023) (lf 12214747190)) (node (lf 96218878664843) (lf 4058707078566841499662) (lf 136905573990584) (lf 136354877866086))) (node (node (lf 9887797121270329483274) (lf 12685058227) (lf 66526426882121) (lf 3285391)) (node (lf 47832447049751) (lf 35738222026781) (lf 4353927053985891008550) (lf 117658348077086)) (node (lf 1466531) (lf 127008023044231) (lf 132506990739664) (lf 113262583201856)) (node (lf 11879686285) (lf 44535523123217) (lf 974911) (lf 11879686285))) (node (node (lf 113811198713999) (lf 101717107957911) (lf 14564368537) (lf 113259361976336)) (node (lf 1253401) (lf 4362592311) (lf 108807751456828358694338600) (lf 737315)) (node (lf 56628540153895) (lf 15638143177) (lf 68727597867093) (lf 15369617486)) (node (lf 96768768688294) (lf 14027399313) (lf 3350935) (lf 96768768688294)))) (node (node (node (lf 13355835527) (lf 106114751783057) (lf 5704933397) (lf 3293509)) (node (lf 11879456911) (lf 66524816023605) (lf 6376087639) (lf 126454038577176)) (node (lf 51131384569869) (lf 106115490054320) (lf 15235375275) (lf 131953073193006)) (node (lf 11879653543) (lf 14832738507) (lf 70926621122649) (lf 1015898))) (node (node (lf 13624254603) (lf 63225878470707) (lf 4353854987594686316566) (lf 3318163)) (node (lf 15944596496403) (lf 136902151184553) (lf 860261) (lf 126454307012636)) (node (lf 1286289) (lf 43435608825863) (lf 7449731119) (lf 548922)) (node (lf 783720904639398026) (lf 114912858300559) (lf 70926889361469) (lf 16107143280))) (node (node (lf 918828892453707914) (lf 12416622741) (lf 66526426767385) (lf 3342711)) (node (lf 100615582834823) (lf 68723570860077) (lf 127558852821190) (lf 131951999451166)) (node (lf 1417379) (lf 1646665) (lf 132506722107568) (lf 15369502784)) (node (lf 8707709976289488486540) (lf 14027448525) (lf 576525630872207422) (lf 8707709976289488486540))) (node (node (lf 96217938911367) (lf 101167352135846) (lf 136903761928345) (lf 126453501706256)) (node (lf 12416393367) (lf 4228341807) (lf 132506789404841) (lf 16107462768)) (node (lf 88859811120682653817520134) (lf 50033081294923) (lf 136905641074869) (lf 136353267253326)) (node (lf 1450033) (lf 1728595) (lf 3195173) (lf 1450033))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f1e104820f0e21 0x1f1c33782070ce9 0x14d429b87788f8f 0x52c0a884d28f93) (w 0x1f361b983368f97 0x1f3e1e6836b0791 0x153a3e8c339088d 0x14e438e47d38f8e)) (q (w 0x14f438f47d58f66 0xc4a3eac7d50a6a 0x10c04347d7840a 0x1f6e10783128fb3) (w 0x11c419b47dd8526 0xbe417b870c88e3 0x1f8615283128fbf 0x161c3f1c5350bbd))) (q (q (w 0x1f9e14482808fcb 0xf2a3f4c1a30a19 0xe743e647eb8036 0x153a3f7c3cb0fdb) (w 0x81c18947f1879e 0x1fd616b86c08fe7 0x1c9a3fbc4e90b4d 0x1e223fcc2f505ee)) (q (w 0x1e3a3fdc5870b12 0x1fee3fd87b70b26 0x1ff639185890e29 0x1f4a3f7c7ef0799) (w 0xbd438747d389d6 0xfac1e547ff85f2 0x200e2c2879a9003 0x142a402c0ed0261)))) (q (q (q (w 0x1562403c36f09ba 0x1352404c55f074a 0x13ac2d6480b89d6 0x91e12a8246901b) (w 0x1562407c2d9061d 0xfa42ab481189f6 0x205621187ec9027 0xca431e865d0c35)) (q (w 0x205e0c484e08c7b 0xc4240cc4730b71 0x1bd4008481b85f6 0x1c34042872a903b) (w 0x208617a8310903f 0x1b3a411c49f0db1 0x1be4008482585fa 0x1e7c24f87908df3))) (q (q (w 0x20a63858010904f 0x42415c6f10021 0x17dc31046ef8dde 0xf12416c6050652) (w 0x119c238482f86a2 0x20c60c481f688e3 0x20ce38b80850ee9 0x20d625084a50f05)) (q (w 0x45608b800b0229 0x1d5c08bc3df066d 0x127c39748378ebe 0x127c3ca48398e5a) (w 0x8fc139483b8f0e 0xbd418086d0907b 0x1bae3758010907f 0x16da420c189050d))))) (q (q (q (q (w 0x198c2ff484388e6 0x5ba422c15b0c26 0x1c2c39288478426 0x2140fc48498f62) (w 0x212410c87249097 0x1e1c37a816e9093 0x213630b83288deb 0x1c2e3d8870b02dd)) (q (w 0x213e42485390f7d 0x214636f85370da9 0x17de0ad85f70c09 0x20aa302c219108d) (w 0x55c143484780f6 0x211c3ab485382a6 0x21560428130908f 0x215e3b385850ec9))) (q (q (w 0x21663ac858f0ec9 0x1b9242dc221063d 0x17843b3485d8bc2 0x13ec3df485f8bca) (w 0x101424148618f72 0x1c9411087be90c7 0x1e2c27d878890cb 0x1c7427d871e90cf)) (q (w 0x36e06d810490d3 0x21ae35385e30d41 0x21b60a9815704fd 0xf2c1e28045010d) (w 0x21c612b827e90df 0x21ce36583010e1d 0x21d618382ff0d9d 0x21c4302487390e6)))) (q (q (q (w 0x1b5a436c86d0312 0x128c3c148239046 0xf22411c823094e 0xcdc03e838b07be) (w 0x62427248778022 0x21ee0c481fc90f3 0xf2c1e4835d0096 0x14ec36a487d80fa)) (q (w 0x10143cb487f8dba 0xb5c36348818f6a 0xb5c35f488385b2 0xb5c3a748858e96) (w 0x10143b248878d86 0xba439248898eb6 0x14fc3ab488b8d5a 0x1b2a447c711111b))) (q (q (w 0x1c42448c6d105f2 0x224644882fb060e 0x85c2ae81d303ed 0x128c3ce489387d2) (w 0x202c36f48958dc6 0xbec18948978dba 0x1b7c29a88969133 0x13ec42848978dba)) (q (w 0x2114154489b90fe 0x1ba637480108553 0x1e22422c8530021 0x42429c7730a76) (w 0x96406346f38de6 0x1b8c2c3889684b3 0x227618381ea912f 0x64244fc40f0895)))))) (q (q (q (q (q (w 0xdd428548a182a6 0x922451c55d0ab2 0x8640fd48a584b6 0x16343c648a78302) (w 0x42c35f48a98b26 0x16d2455c74b0dba 0x157a456c4c70996 0x14ca457c37306ee)) (q (w 0x16aa458c4c9074a 0xd541e548b38aea 0x22de174830e916b 0x22e62ee85cf0fad) (w 0x171245dc1a5045d 0x8fc2b648bd85d2 0x3ac0728010917f 0x230e17082cc9183))) (q (q (w 0x17f4462c6610bdd 0x1b8a463c15b0006 0x1712464c6e50aea 0x17bc00148cb85c2) (w 0xdac1ae45ef8be2 0x23362ba85c48be3 0x15ba467c0230795 0x17c41e448d18aea)) (q (w 0x6bc16645f1879a 0x7fc18848d383f2 0x17742e7880e91ab 0x23660ff831291af) (w 0x236e14982950d49 0x237611582f3063d 0x1c4246fc16302ca 0xcda470c70d052a)))) (q (q (q (w 0x131425d48e387ce 0x8242a744bb82b2 0x9b611f826c91cb 0x15c2473c2950da1) (w 0x5ec0f548e9847e 0x23b6066826e91d7 0x88436f48ef8536 0x7440ea81f891e3)) (q (w 0x23d60cf81f891e7 0x155a47bc2b1063d 0x198431348f98a4a 0x23ee2ba87808c4f) (w 0x1ba247ec3e90965 0x7ea47fc081010a 0x173c3ed490183fe 0x81434049038bba))) (q (q (w 0x116c2d649058e3e 0x7841038904920f 0x24163e389049213 0x242e2ea85cf1019) (w 0x153c3b384e90b65 0x1f1c0f5490d8fa6 0x244614d8766921f 0x4c2487c90f0ec5)) (q (w 0x1d6a489c0810042 0xcda48ac759093e 0x118c23489178712 0x246e1df84b31233) (w 0x112c1a58463066d 0x128c3ad491d889e 0x2486098891f8da2 0x245a491c0ed123d))))) (q (q (q (q (w 0x113c225834b08c6 0x249602480110172 0x1bc43af891b1242 0xd6a48dc9151246) (w 0x113c225892186da 0x24a6250875a924f 0x246e48d892b8eae 0x24b6234834b0899)) (q (w 0x109425983bd0899 0x24b448e83370846 0x24bc1cf891a925f 0x245449589230ebe) (w 0x1fb400e83ca9237 0x94226844f0846 0x1d7c48d8021122a 0xf343f6c9290eae))) (q (q (w 0x246e4958025003a 0x243a491c4ad0895 0x22840cf81a31012 0x18404280750e22) (w 0x5c42ee85d90262 0xd443af891d1236 0x3b44948757089e 0x6841404809922a)) (q (w 0x21405b890f9142 0xf240768757108e 0x24741a883df1012 0x246c3f6875f089e) (w 0x245407689290eae 0x24c612482809013 0x1bc445081650342 0x3b448d88090172)))) (q (q (q (w 0xb144984933922a 0x142411985b302d2 0xf24231842707d2 0x24cc0c0887703f2) (w 0x1d5c49687ed0ebe 0x4e441580470de2 0x202405c8847026e 0x245407689291236)) (q (w 0x24c61a883cc90ef 0x245405c884710ee 0x24a43ab891b0fda 0x20bc0c848779012) (w 0x2ec41b82810342 0x4c44238085081e 0x3b4496880910ee 0x246c3f689150de2))) (q (q (w 0x20da0c8c9290eae 0x247a3f6c75707ca 0xb8435941918322 0x20de27585a89013) (w 0x10c43b385730536 0x6840d180c50b72 0x1a543b0819302ca 0x4dc09a80e506a2)) (q (w 0x17542e7891d088e 0x64439486f10ebe 0x23d243bc91508c6 0x12bc43b491b808e) (w 0x128c36883e90ec6 0xf7c1d787ed0eb6 0x84012844890ef 0x24543f6846310ee))))))) (q (q (q (q (q (q (w 0x942274877875e 0x10ac19b49338042 0x24de04283c8926b 0x6443788195123e) (w 0x24e648a8877105e 0x24e400e8025078d 0xf1243bc92b10ee 0x2040ca49398696)) (q (w 0x1b441e4882f126e 0x128425187570fda 0x64448a86f10eb6 0x1d5c04088469277) (w 0x64c48d8130908f 0xd44222882b032a 0x1b4442383cd004a 0x1d6c25084a30eae))) (q (q (w 0x2454378893b081e 0x4c243bc8770322 0x7e402588c1124a 0x21dc48a86f10ebe) (w 0x6540c9819f123e 0x64448a86f106a2 0x20f439e4191804a 0x6460c8892a832b)) (q (w 0x21dc0c883c31255 0x113c20789168323 0x128c3ab86d11182 0x6443af875b0942) (w 0x1bc443b80450022 0x230449643c3922a 0x1bc4251838f0da2 0x1d6c1958877122a)))) (q (q (q (w 0xf0e43b80450786 0x1fb420784630891 0x1d6c25087570796 0xf0c0c889151182) (w 0xe3448f86f10022 0xf0e494875710ee 0x24cc40ac8150899 0x64443b89150ebe)) (q (w 0x6441e583c30042 0x64649583c3003a 0x155c2ae81a70a15 0x118c23483368787) (w 0xa6c142872890ef 0xd4c22749178512 0x249623c83369237 0x127c3ac8389125d))) (q (q (w 0xb12499c75f0eb6 0x24cc495493b82c6 0x24ce29285c09257 0xf1249ec8770899) (w 0xf34423840f0fda 0x1d5c495849f0eb2 0x1d6c25186d10942 0x1d6c24f8759089e)) (q (w 0x25062128336927f 0x16cc2dc82610b05 0x17542e785aa9287 0x15d43b249458ece) (w 0x245c3b48767128a 0x11ac0c886950ece 0x1b44259813708a2 0x1d6c24f87590946))))) (q (q (q (q (w 0x8242ae8762922f 0xcdc1d481eb03fe 0x1764256844b084a 0x24ac49b87110bba) (w 0x19d4030892d0ebe 0x128c368891700ea 0x12843ab849f0eb2 0x2ec49149458eb6)) (q (w 0x25140bd8729050e 0x24dc3888191108e 0x20bc3b084a30da2 0x127c3ac84a10eae) (w 0xf2448b892b0eb6 0x24ac3ad84a10eae 0x17642e7890c922f 0x1d843b183cf0f8e))) (q (q (w 0x1bc4008804703fa 0xfac0c8893f0782 0x109c098891707d2 0xd4c231891d081e) (w 0xf043f6875f06a2 0x245c3ab83df127e 0x1fb648f8929122a 0x16e2486c23f0add)) (q (w 0x142248bc28909d2 0x247e2d985b70356 0x1bc4460838d0799 0x128c36880e5108e) (w 0x1d6c25087570fda 0x17642e7854e9247 0x6940d385b89253 0x7ec0fe81b70466)))) (q (q (q (w 0x24fe0de81fc9257 0x1c440bd81950ec9 0x248c1a88761127e 0x230407288470e52) (w 0x128c3ab86d101da 0x17742ea875b0942 0x1fb406481910de2 0xf9408b4191922a)) (q (w 0x65604283cc822f 0x2072378c3e90789 0xa1a3f6c6f9093e 0x1a340084847921e) (w 0x1ddc25087948d1b 0xc46286169183 0xac01386178652 0x3ec07e80c3017e))) (q (q (w 0x8dc11e88c6918b 0x1dfc250879c921f 0x5760ae8010922b 0x250a491c3f5066d) (w 0x1caa4a2c5b30996 0x1a6a4a3c72f0942 0x1dca4a4c6970942 0x252e41a8775093e)) (q (w 0x56a4a6c4eb0a9d 0x15cc2e2482d905a 0x1c4c2528714929f 0x1d0c24f874492a3) (w 0x1e0c08886b892a7 0x17742e7831292ab 0x1c5424f871692af 0x1a6424f869a92b3)))))) (q (q (q (q (q (w 0x257624985c692b7 0x257e3c5849f0f31 0x20824b0c36d06b1 0x6ac2db496385ae) (w 0xeac05249658b66 0xaac30243ab8746 0x25a6122828092cf 0xb2a302c60512ce)) (q (w 0x177a4b3c30105b2 0xe0430b496b8b0a 0x42c166496d86fe 0x25c6235844a92df) (w 0xc3a45bc5e5116d 0x4fc1fe49738bd2 0x25d6198832d0966 0xc24bbc5eb0bbd))) (q (q (w 0x6a400cc01906e2 0xdc627d855e8353 0x12124bcc2d90e75 0x100430b497b8226) (w 0x11dc19b4617880e 0x13a42af447788f6 0xc4c2d681ff12fb 0x11d4492497f854a)) (q (w 0x248e1f78922924b 0x7f24c0c351089d 0x7443748f591ea 0x1041e449838796) (w 0x14fc2ef49858092 0x2626064843c930f 0x262e0c284ff09c1 0x10f24c6c8730bbd)))) (q (q (q (w 0x14ec2ef498f8682 0x188419449918e3a 0x264e070868e8c43 0x16ca476c30511d9) (w 0xb6438749958aa2 0x266609b8890932f 0x266e17081110595 0x267622380230895)) (q (w 0xf124cfc11312cd 0xf324d0c3c9003e 0xfa44d049a38046 0x269e2498484934b) (w 0x26a64ce835b088d 0x26ae1e289a106b9 0x26b601280230509 0x12ca4d7c46b123d))) (q (q (w 0x4ec38849b188d6 0x22824d9c8730ffe 0x26d613f82810042 0x120a4dbc0cf0879) (w 0x109c48f49b98226 0x26f61a084369377 0x26fe1d483a50965 0xa024e0c1a50509)) (q (w 0x6842dc49c3816a 0x13824e2c50309c2 0x272628189c7830a 0xd6230dc61b0651) (w 0x272e26f84e1004a 0x139a4e6c35509cd 0xb323f4c4df0fd2 0x13ec2d949cf8226))))) (q (q (q (q (w 0x274e1be89aa93a3 0x26aa4eac2b30509 0xcdc08b89d78712 0x276e3ea85de93b3) (w 0x16e44eec1a30a11 0xae406f828093bf 0x187e30f832893c3 0x169a4f1c4510b4d)) (q (w 0x279627585870bce 0xee24f3c46b1351 0x44424249e980ce 0x26660a2899893d7) (w 0x25444f6c4631351 0x224407687de92a3 0x238415289928fbf 0xb4418f48e18e22))) (q (q (w 0x230e0d788c29327 0x155a4f7c351088d 0x43424149f189f6 0x27d619c83b893e7) (w 0x16da4fbc2930625 0xfac3e949f98566 0x2bc12c47d3879e 0x9260ab824884b3)) (q (w 0x160a0c7c153031d 0x5540df45838996 0x64e0a98192837f 0x1602403c4c7100d) (w 0x131c28445818996 0x1436263850c8a13 0x142a299c4c90a65 0x55c123450b898e)))) (q (q (q (w 0x22960ab88a4848f 0x23fa482c3091209 0xc243ef48ff80f6 0x6d60a681b48fbf) (w 0xd2227ac4bf09e9 0xc8c1c343498642 0xe161918384870f 0x13da1c1c3230705)) (q (w 0x12fc27c44f7897e 0x15f6261857c89f3 0x90a2bdc4c30af5 0x13042954243829e) (w 0x1036192840c8a57 0x5fa205c3250815 0xc841a3417f8296 0x12de0a884b6868f))) (q (q (w 0x24fa25cc1510971 0xc5c43649fb80f2 0x18160078604862f 0x23ba436c49912e9) (w 0xc141374975860a 0x25b6191896c93fb 0x185a4b7c30112dd 0x12a44f44617864a)) (q (w 0x225e44b86dc93d3 0xa495c0791255 0x17d400145f38be6 0x17d62fe815a8007) (w 0x56a2fec5ff02b5 0x180c0ad45ff8c02 0x180630c832882b7 0x1502194c61d0651)))))))) (q (q (q (q (q (q (q (w 0x194c2a046038caa 0x166632f85988a83 0x19022f6c6650bd9 0x198431146198cc2) (w 0x181e33086068c3b 0x17f22a0c6610a81 0x198c30045fd8cc6 0x17fe32e85fe8c03)) (q (w 0xca230dc65d0c35 0x18fc2fc43298cae 0x188e31f862a8bf3 0x18e2315c63f0c69) (w 0x18fc2f946358c7e 0x187e31f861e8be7 0x182a2fdc6150bf5 0x1854308460b8c2a))) (q (q (w 0xe30a80028c23 0x420a9c1530021 0x564008416182c2 0x5560aa801082b3) (w 0x420abc1570021 0x1b24008415f82be 0x18e637d80108c2b 0x4231fc7030021)) (q (w 0x1aac00846418dfe 0x195638380108ca7 0x5ba008c66d0021 0x340b740098012) (w 0x3e007816e801b 0x12e20b7c327096d 0x12f40b74327864e 0xc9e25e832682df)))) (q (q (q (w 0x25ea25bc1a3100d 0x1443e44b98946 0x197624f88628caf 0x114e22b84530c3d) (w 0x1c3232fc3390789 0x198617e87110566 0x16a2123c277048d 0x9de2a585c30616)) (q (w 0x198e006800902ad 0x1572332c2a5116d 0x13cc416466d8752 0x18d430744f189e2) (w 0x211a205c2430816 0x2082279c007016a 0x35c4fe460f85b2 0x1aae4f787128c6b))) (q (q (w 0x1b263e3888b0621 0x12e237dc2e112b9 0x38c0ac46ff8926 0x2d4209470381d2) (w 0x1c1e46c855c8827 0x1c3c403c2d90621 0x3c00486e890c7 0xa942d5487d801a)) (q (w 0x257600381189117 0x264a4bdc2350fcd 0x67c13f49938512 0x18c1a283b893ff) (w 0x10244b64a018a76 0x128424184851407 0x24ce49983c2940b 0x15aa503c8cb0e1d))))) (q (q (q (q (w 0x27cc3654a09896a 0x256425086aa93e7 0x159424146ab8e2e 0xaec15f887c9417) (w 0x4ec4f94a0d8e36 0x1ab42448a0693e7 0x1c8439185750932 0x283e38d83370e4a)) (q (w 0xf22503c575140d 0x1ffc3304a118a2a 0x44424146618e1e 0x28561ae83ca9427) (w 0xb842e28a0b1335 0x1c3c3308a0b8222 0x19862db86ad0e42 0xc7450bc52f0ab9))) (q (q (w 0x12243304a19941a 0x283c38b84990e4a 0x1c6c19b842b085e 0x286e1c683c88cc3) (w 0xfa407288ff0dd2 0x112c4ce86cb123e 0x256425186ab12a2 0x10bc38b8a0f0cc2)) (q (w 0x1c6c19b842b084a 0x152629285488cc3 0x116c4a8c0cf0875 0x4d434786cb141f) (w 0x124c45e4a1d827a 0x1c4250fc575117b 0x276a45ec575117a 0x254436549db93de)))) (q (q (q (w 0x2546347845b0276 0x1b2c2c28405141d 0x28860a2868f0276 0x22ca511c01d02a5) (w 0x14dc2ef48b38b0a 0x12d42b9856a944b 0x354069896c944f 0x177c24383b3087e)) (q (w 0x4f436586ad021a 0x116c22b868f026e 0x10da069c6e70e32 0x4342ef84870766) (w 0x4dc09e86cb0d5a 0x187c32740d381a6 0x192427a40d58a56 0x83417184578bfa))) (q (q (w 0xc4c18785a90416 0xa942c285df0a76 0x193e37387190aea 0x1c7a4dec4051379) (w 0xa241894a29944a 0x25460a289509457 0x1764259813b0fa5 0x23f438f84a30d96)) (q (w 0x1c743e9c4a10e26 0x34a355c7170d56 0x22cc39240d39332 0x1a3c22d82a51333) (w 0x10144a8871101a6 0x124c50340d38b0a 0x5044a8c6ad0e4a 0xc3c4cb8724940f)))))) (q (q (q (q (q (w 0x281c38888e10fbe 0x1c4c06987150896 0x288445e872481a7 0x16142028a1d0d5a) (w 0x16144d989da8fbf 0x34c47e87df0e2a 0x120c249872481a7 0x4ec35686cb021a)) (q (w 0x1c8c06983ff0282 0x1c6c19b84190cc2 0x149429148bd8e42 0x170c0d7837d096a) (w 0xb6416684870ad6 0x1c9438785750226 0x224436587110b0a 0x26cc327872491c3))) (q (q (w 0xa942a1899908be 0x4e4347866f07fa 0x22f438888e1026e 0x34c1ff84b30e26) (w 0xcdc20c86610e46 0x1c92069c7210e36 0x1f1c448871110c6 0x23f438f84b307d6)) (q (w 0xa944d9831288bf 0x1f1c22f81370d1e 0xfac38f8a070e22 0x1c8439180d311fa) (w 0x34e38b86610966 0x20b222fc4931195 0x1c5a327c5290a4e 0x34c23187150fbe)))) (q (q (q (w 0x1c84391871b066e 0xf3428d87e881a7 0x103c38e88ff06a2 0x1b2c35587d311fa) (w 0x128425184630e26 0x1c6c19b871712b2 0x34e06987230cc2 0x27ca2b3c5671335)) (q (w 0x1aae0a086ad0926 0x1f4e2138a2b0b6d 0x1f7e2498a0b0e1d 0x26cc390886d0d5a) (w 0x34c38d833708ea 0x22464d985de90c7 0xc7445ec52f0ab1 0x203c38848cb941a))) (q (q (w 0x13ec2dc82891196 0x163429d88909197 0x1c8438788cb0e3a 0x11d443189b30e26) (w 0x1c94069871b066e 0x22462498a0a90c7 0x201a465c1410d5a 0x201e46587110f8e)) (q (w 0x1c7a470c57308bd 0x26cc1f5870f100e 0x1c8443188fd0e4a 0xcdc23a86610966) (w 0x201e38b80d30e36 0x218e38984a10e2d 0x4d409d86c90e21 0x177438b84a30d96))))) (q (q (q (q (w 0x23f438f84b307d6 0xacc2dc46c988ea 0x201c364886291ff 0x1c6c19b866101a6) (w 0x434249848281a7 0x13ce05d84f28cc3 0x161451246c9882a 0x12cc24d8950900f)) (q (w 0x26cc403871f07de 0x1c8c38b871301a6 0x7c22748638e42 0x1fde3fb855692a3) (w 0x265e2ba85850a5a 0x1c8a43ec71b10f9 0x15d42e04807900e 0x276e05a84149333))) (q (q (w 0x14aa503c44d088e 0x13a447c464d8c9a 0x15b247cc5a70b82 0x5bc2b64a0b896a) (w 0xdbc1b585569443 0x28be116855e945b 0x192a518c0e10899 0xdbc2704a338bee)) (q (w 0xa241874a3589ce 0x28e61ab844c946f 0x1ab251dc0b70501 0x1c5c202845f143a) (w 0x1c9439187210aea 0x1ff638787fd0e2a 0x12cc1fa83ef01a5 0xa942968706943b)))) (q (q (q (w 0x12c443b846d0d1e 0x1c8c3fe871b143a 0xcb41b58a06947b 0x1c4451e8a28947f) (w 0x28f639187210b0a 0xd3e196834f140d 0xebc25688631322 0x1c8c39085850ffa)) (q (w 0x124c47c4a3d947a 0x16140a086ad0e2e 0x1c8c39287210aea 0x218c22880d307de) (w 0x1272431c3af147a 0xcb42348a1d0282 0x28f43fe88630656 0x1c7c40387208ffb))) (q (q (w 0xa242d647fd8ffa 0x201e48283128b5b 0x218e2ff86090369 0x113247cc0eb1471) (w 0xacc18f4a1d81d6 0x290603083b8947b 0x138426f8025031d 0xa1412a82489487)) (q (w 0x3a40c68a45850e 0x29262828336948f 0x292e2378465066d 0x28e2526c50109bd) (w 0x10bc4a14a3981de 0x294627d89d1149f 0x1f3621583a30f99 0x294e19685051285))))))) (q (q (q (q (q (q (w 0x250a52ac52d0aad 0x160c2db4a578a02 0x113426e828494b3 0x296e15c80e10b72) (w 0x29252ec2350505 0xdd44a14a5f80be 0x98c2c14a61865a 0x299615b85b894c7)) (q (w 0x73c1174a678a06 0x250c27d899094d3 0x1c6c52980d30662 0x2646390858f0ffa) (w 0x29ae196833101a5 0x1c842c789911451 0x14ec29b88689323 0xd6c003841490d3))) (q (q (w 0xdbc53584fb13ce 0xe741cf89b094db 0x1b2c08682cc94df 0x19bc24d81390d5a) (w 0x1ff41e783d91362 0x10c0484a718e2e 0x50c4d880190756 0x7fc3e383f10272)) (q (w 0x1c4416c8a710a9e 0x148c38781af1196 0x1c84281835709b2 0x1c7c43484e90e4a) (w 0x26fc53783af14da 0x1c5c503836f01a6 0x1c54535871b1286 0x160a00cc7fd1322)))) (q (q (q (w 0x26bc048c50902ca 0x281c1b78a6d0032 0x1c6c4c887151286 0x6653587fd075e) (w 0x25821d5c4031405 0x16344de48cb8046 0x163c43485de9323 0x643fe846b0e2a)) (q (w 0x248c52a48698e42 0x24945358a29137b 0x11ac38a858f0e36 0x21a439080190ffa) (w 0x197e1be865e8033 0x148c0e78043037d 0x12ec3ea852d0aba 0x1ff61c4882f0792))) (q (q (w 0x137a434c52d066d 0x101421b4a0386a2 0xf141b689aa9453 0x29b62bf85b694ab) (w 0x29c61138a0d10fa 0x1fae1a987eb0899 0x1ba2539c427066d 0xe12374c07100de)) (q (w 0x228253ac84d0c4e 0x281a53bc50709f6 0x15ea53cc32d0696 0x24d232cc61f0cb2) (w 0xdbc1e24a7b873e 0x20bc1d0855694fb 0xf1253fc3e109f6 0xf844714a818712))))) (q (q (q (q (w 0x24e61f3893891c7 0x157a4ebc32b13ad 0xdf41e64a83834a 0x25061cf8940950b) (w 0x2732543c5750b4d 0xd5427249cd831a 0x108c20a4a89831a 0x113405a89ee9517)) (q (w 0xddc3f44a8d86a2 0xd345264a8f89be 0x2a460cf818e949b 0x1c3a549c4050875) (w 0x33c5494a958972 0x1ff44b54a978b1e 0x1c5423588770e46 0x1c4c5358117152e))) (q (q (w 0x1c84228871b0032 0x4f4365868f0e2e 0x29ac08b84b3026a 0x1ff638d80190e26) (w 0x45c1e4837d1529 0x1c6c00c871314d6 0x163c53c8714952b 0x6c20a84489533)) (q (w 0x11261a5886f000e 0x1f541be83390de1 0x1c8c52b8481087e 0x33c20285df141e) (w 0x45c54c84490e2a 0x1c6c00c871314d6 0x2a5439086cb0e2e 0x4d409e86cb0d1e)))) (q (q (q (w 0x126c0698717095a 0x6609f87fd0912 0x28a2224c389105d 0x1f7c38b47fd8b1e) (w 0x1c8400c86ad0e4a 0x1f7e11a827e8033 0x1c52507c42f066d 0x1c74228846b1322)) (q (w 0x178439184fb0e42 0x295e00c85e30e3e 0x43429188c30e1d 0xcdc36586ad073e) (w 0x12cc538813b0282 0x1c5c38d855d14ae 0x141c2f287110e26 0x1c8c27d85050976))) (q (q (w 0x642f1871f0bc2 0x1c5420289f28e1f 0xcdc356842513ce 0x12cc4df81410912) (w 0x1414390870f14ae 0x1c4c38b871b09f6 0x178439185e30e3e 0x1c3e00c85e50e22)) (q (w 0x230e49284751379 0x89c50689f38b72 0x1c7c38d870f0abe 0x1c442f087230bc6) (w 0x1c3e39280190bca 0x27a41a2833d1409 0x1b2c3568493021a 0x1b9c38c813b0282)))))) (q (q (q (q (q (w 0x642f287110b9a 0x1c4c38b84fb0e3a 0x1c6c4918419079e 0xfec33785e10e46) (w 0x178c38f870f0e42 0x22f2337c0190e4a 0x16e415f8a0d14e2 0x179438885e30e3e)) (q (w 0x642f0872308ea 0x1c7c38789230cde 0x6438d87250bc6 0x1b9e1a089e88cdf) (w 0x155a387c4050901 0x1c42389c3370752 0x1c5420285e50d56 0x1784391872108d6))) (q (q (w 0x27c452a46ab8032 0x1aac38b47198752 0xf243ec85228d57 0x29c424e839f1342) (w 0x28642db471b8aba 0x1c6c4df849d085e 0x1c8c27d85070976 0x4ec0a388fd0bc2)) (q (w 0x1c7c1f486ab0282 0x1794388866f0bc6 0x16e238dc0190e4a 0x1c8c38d855f063a) (w 0x1aac2f287110bc2 0x1c942f1871f07d2 0x249200cc0190cde 0xafc2dc466f87be)))) (q (q (q (w 0x1c6e21685828d57 0x69c286471d8b6a 0x13a42a7471f86ee 0x8405a81528e4b) (w 0x26861a9844c917b 0x207a502c1af03d1 0x1ce2506c5370a72 0x23540fc4a19854a)) (q (w 0x295e103831091ab 0x29ae14f82e3061d 0x29c624d8499066d 0x343754a958966) (w 0x1a4254cc731001e 0x884394847b1116 0x1c342e985cd08a2 0x11e439c85750a7e))) (q (q (w 0x1cdc29b87350e76 0xddc29b87350abe 0x7cc548488b86e6 0xa9444c4a91803a) (w 0x207c11086cd0e52 0x138c399853d0e1a 0x155c0ff8a910a22 0x1cac1e285cd0abe)) (q (w 0x1b3454b873689c7 0x1cbc2718735141a 0x1a4439687ef0bb2 0x249423d84690e72) (w 0xdb41b9888b0e56 0x1cc4195832d06ee 0x2454c447b88a2 0x14462e685c089c7))))) (q (q (q (q (w 0x1abc09a8a970d99 0x1a4439685110926 0x1cec2ba847710ee 0x114439885250a5a) (w 0x1fda288c7370bb2 0x1144288c5110aea 0x1cec39b85d30b9a 0x1c3423587388e1b)) (q (w 0x1fde29d872a8e1b 0x26f427d873313ae 0x1c343988475124a 0x1c3428887388e1b) (w 0x174c2e684510e76 0x1fa2288c72f0e6e 0xe2428d833708ea 0x14dc399872b078a))) (q (q (w 0x1cc428887350a6a 0x7e2288c4b108f6 0x814307470d8a42 0x222e10b81f8903f) (w 0xf22506c07d0799 0x64c0fe4a9187d2 0x11445144a9991ea 0x17642e985110672)) (q (w 0x2a76514872c9537 0x174c228873306a2 0x1cdc28883390bb2 0x11ac1e14a9f8e5e) (w 0x2a861f489d70a5a 0x2a8443b8a9b0e59 0x1cbc39b847b0e62 0x2a7c29a8735099a)))) (q (q (q (w 0x2a6e01281fc88f7 0x230a54fc22303f5 0x1ccc3988aa189f6 0x1cac29b87350a76) (w 0x145c2ae4aa388f6 0x265a553c1f7154b 0x1ce42e6845107de 0x1cec29b87351546)) (q (w 0x11ee23d872b0e6e 0x1cbc23d88771539 0x174c22887310e6e 0x11ee28883390bb2) (w 0x104a288c0850795 0x1cc427144138846 0x265e0d1819289c7 0xf0a54ec18303ed))) (q (q (w 0x163c5494aa38752 0x2aa627d84e49527 0x1c1098225010d 0x21c1e44aab8016) (w 0x2abe0b881ea955b 0x247a527ca4f0b65 0x225a048c9430122 0x153a558c1fd02e2)) (q (w 0x22f42264ab3841e 0x85c4514ab5888e 0x1c942724ab782c6 0x2aee14988b89573) (w 0x173c55ec293061d 0x113255fc2d70bba 0xd4c48d8ac19516 0x2b1605981569587))))))))) (q (q (q (q (q (q (q (q (w 0x65440ac8150795 0x183a48dc3531236 0x6241424ac7841e 0x5540a981fc9593) (w 0x214075891a9597 0x297e0b48a5e9237 0x2a62566c3130321 0xf2c1e483510096)) (q (w 0x17742e789f6959f 0x139c0d1818e95a3 0x8144b14ad389be 0x17542ee827095ab) (w 0x1a64072868c95af 0x2b6e1a884e695b3 0x2b4a56bc17b15ad 0x9241404add86a2))) (q (q (w 0x291445081650342 0x5f40ba88c695bf 0x5f6104867282eb 0x1e82570c8ad0f59) (w 0x2b8e26284c71406 0xd4449888151301 0x2b961c583c8902b 0x1132573c35109c9)) (q (w 0x183a574c37706de 0xc641614aeb83fe 0x2bb62db896504ba 0x113c225801f1241) (w 0x2bbe00e8a449243 0x7c2734af195be 0x2ec2254af3803a 0x103c215844a95eb)))) (q (q (q (w 0x3a4071881c95ef 0x1400580f4903b 0x207640e813095f3 0x1f7a57dc45b13c9) (w 0x3a456247df82e2 0x25ca57ec28504fe 0x13ec2704aff85d2 0x2c0e1f3835c9603)) (q (w 0x64433d8abb12b5 0x2aee09d8139026e 0x2c16300863107b9 0x2aee24f8abb1045) (w 0xb5c583c2050621 0x4ec33d86bb0322 0x254c0988075026a 0x173c0718281016e))) (q (q (w 0x2c26411894b0bba 0x244c585c1350231 0x1cbc57e8b090df2 0x127c4a588231576) (w 0x2aee3f0879c9227 0x1fb2584c7d70cf5 0x1fb641180e901c6 0x2c363cd85750f3d)) (q (w 0x642434c8af10d1 0xa2409d81391612 0x208c2ee85cf1226 0xd741e34913893e) (w 0x20ec49284790716 0x252c411807b000a 0x17742e78a2a9613 0x127c09c867b040a))))) (q (q (q (q (w 0x2c3e411813b0322 0x28561f485051429 0x127c09c88b90cf5 0x2c46411813b0322) (w 0x32589c36f06b9 0xe2c24e4b1583be 0x12cc2db842f078e 0x252c411807b1612)) (q (w 0x257c3f880051626 0x142ec85cf142a 0x208c09a894b00f6 0x173c3f843c789d2) (w 0x10bc25947f18bb2 0xe2c19b89250b6e 0x14044af87f10792 0xa943ce83c709f6))) (q (q (w 0x1ec41d84e91622 0x4dc4ad894b1226 0x127c09c867b040a 0x2c3c411813b0322) (w 0x12c45728924878f 0x244c03d883b0b72 0xf1c587894b1046 0x19ec4ad82051576)) (q (w 0x4ec09c81370322 0x208c24f85dd0b9e 0x1fc61b6835c878f 0x20e414985dd116d) (w 0x64409b895b0fda 0x208c09a86bb0276 0x254a3f6c827093e 0x64409a86bb157e)))) (q (q (q (w 0x127c09b895b0276 0x1f9c18748279046 0x254c16b85dd0b9e 0x46405b86bb0322) (w 0x4d409d88270e5e 0x127c41987ed0262 0x1f9e41183c7106a 0xcb41b6849d0965)) (q (w 0xe2c0988af90cae 0xf241e587e70092 0xf1c4ac88351066 0x4dc24f81351296) (w 0x173c3f047e79046 0x28ac2dc47ed8bba 0x14243f6879d104f 0x2b4439781810312))) (q (q (w 0xf1c4ac85dd0b9e 0x12c41f2813712b6 0x1f9c1f4895f041e 0x127c09c867b1296) (w 0x20e6411813b0322 0x69c0d284b10b71 0x4e40fe81cf0466 0x7ec3f383e90276)) (q (w 0x20cc4a589591072 0x20d424f8823078e 0xfa44af820f1576 0x64433d895b0fce) (w 0x127c09d8139026e 0x252c41185dd0b9e 0x14402988c6878f 0x43c05f81248fcf)))))) (q (q (q (q (q (w 0x20ce2828556821f 0x17ac41ac3d91565 0xf644f448398a6e 0x1a4035866a9077) (w 0x1b540328676918f 0xd041dc48c7918e 0x254e1ec854e9227 0x1d0436a810b0d6d)) (q (w 0x1b7c08586c092b3 0x5a40df495f8e9a 0x28ae2f587be942b 0x4a625981290939) (w 0x2aee341821f0ec9 0x1ea400680090c7d 0x864109800895a3 0x864109866295cb))) (q (q (w 0x2c263a4800e95f3 0x34004815503ed 0x2c3e006800902a6 0x1d2400680090ddd) (w 0xbf4584cb091623 0x20943664b1789c6 0x2c662ee8484904b 0x288a58dc57508bd)) (q (w 0x288e0fc81f70082 0x2c7618283010e4d 0x3c5874825904a 0x15be202856e961f) (w 0x185258fc4250829 0x3c36d8009001a 0x20fc3674b218db6 0x3c4154b23828a)))) (q (q (q (w 0x2c963af8009001a 0x20fc59182fb0e79 0x1fc4154b23828a 0x1e403f8160964f) (w 0x2c9e03c8b269653 0x1cf2595c4050ad5 0x624596c71105fe 0x1ca417e873c965f)) (q (w 0xd62597cb2f1663 0x4dc5914b33946a 0x6940d081f69647 0x2cde0dc81fc966b) (w 0x228a59cc18703f9 0x2cf60b58b3b8a5e 0x20d63a684eb1069 0x1d4a59fc07f03f5))) (q (q (w 0x4ec5974b418926 0x211405b8287108e 0x11ac1624b4381da 0xa1c0d0813b168b) (w 0x24da5a3c16901da 0x1d7c48e84b10712 0xd6c09d80ed0896 0x112c1b68b430312)) (q (w 0x2dc14380b9089e 0x1d3a5a1c0ed108a 0xabc3a887531166 0xbd43a48b47001e) (w 0x2c8c14485d11686 0x114405b82870342 0x3b442280b90896 0x2d1e40687629687))))) (q (q (q (q (w 0x211a5a4c1890115 0x2d2e07687ff165e 0x10525a6c2af1649 0x2a2c226835b065a) (w 0x249c5a1800b169f 0x3b413a8b4b0312 0xb144dd811696a3 0x112c119816902d6)) (q (w 0x288c05184b107d2 0x6245a889850f9e 0x11c0058b231696 0x3b45a180410092) (w 0x26ee09d82750342 0x4ec3ffc7ff1659 0x11c4dd81fd165b 0x250a4ddcb430082))) (q (q (w 0x2d14226835b15d2 0x2c8c3a4813b058a 0x2ec14381a1081e 0x1e442280851242) (w 0x2d0e4dd880501da 0x157a574cae90a15 0xa43f34b459246 0x2ba45a288349697)) (q (w 0xaac157873d0ea2 0x1d242ed85d11686 0x1d2c03986730e82 0xa1c0f981a1081e) (w 0x211404289210176 0x26ec40280ed00f2 0x176c1ec83b8906b 0x2d0e33987410bba)))) (q (q (q (w 0xb140d281ab1689 0x1d325a8c13b08c6 0xce42358b511686 0x95405d844b089e) (w 0x1845918189050e 0x1cc042874901da 0x1e44228835100a 0x20d607689bb100a)) (q (w 0x6ac54e851d09c1 0xa1c12a82c5034a 0x2d145a34a9d8312 0xa1c0d081f315d2) (w 0x2a7449087610176 0x1144231846b0ece 0x2c8c14485d70ba2 0x4ec40280850ebe))) (q (q (w 0x120a490c2f501da 0x4442ee84b30912 0xa1c0c4835b147e 0x11341ff80bb0eb6) (w 0x4ec35989210896 0x211441a82f5026a 0x26ec402808500f2 0xa1a41acb2d01da)) (q (w 0x1ffc162818704aa 0x2cfc3ff49219646 0x26ee15881a50342 0x26ec076813b1241) (w 0xbd45924a3f906a 0x61c03f8b371622 0x28fc15982af0ffe 0x20d641a80071376))))))) (q (q (q (q (q (q (w 0x4ec4ddc7f91661 0x64a54ec835147f 0x7e40fb807f0342 0x2c460c3828695d3) (w 0x2cc615d82bf0011 0x1df259fc40f066d 0x15d434148fb91f6 0x15d43cd4b438d0e)) (q (w 0x176c2e8854e968f 0xe041bf861696a3 0xcac196849c8c2f 0x112c4ce80f096a7) (w 0xfc41fb833696ab 0x6c01081fa87e3 0x2d6625d852296af 0x16d42db837713b9))) (q (q (w 0x10b419689de96b7 0x153a4efcb5b0b06 0x248c2594b5d8a72 0x2d86202857096bf) (w 0xa1403e80831589 0x1b7a5b1c1fb04fe 0x226e29a889b07d2 0x2425b2c427022d)) (q (w 0x117c3674b679246 0x2da636f85e30ae6 0x2dae37283e90db2 0x1aa40a08ab30da1) (w 0x19ac37285e316d6 0xf3c1f483eb0dbe 0x2ace36e889b09d2 0x11d45b4886d0d51)))) (q (q (q (w 0x1b2a436cab30dca 0x231c59085230372 0x21b41fd85070aa2 0xdf45b38ab30afe) (w 0xf3c36d83b50772 0x1b7444d85af06ea 0x12ec55986d50942 0x281c003835a876b)) (q (w 0x279c213886d882a 0x1b5c1a083b49137 0x1b742d783751136 0x14321dacab30daa) (w 0x16be2d881ab06ee 0x13822d8c4890b89 0x14e42ef489b8a06 0xac014882c9567))) (q (q (w 0xfac03b83c896cf 0x2dae159827e96d3 0x2db63a8845b0d25 0x209417a813b0e51) (w 0xdd428642fd85fa 0x96c05d824896df 0x1d5c1a084d496e3 0x2dc098808516e7)) (q (w 0x5c40c48761114a 0x176c2eb8281050a 0x7f25bac83f05ea 0x38c41581b704f6) (w 0x2dde17a883f01d2 0x12cc5af837513b9 0x10bc2c14b798b62 0x15540fc4b7b8b6e))))) (q (q (q (q (w 0x12ca5bec3750a12 0x9fc0c48b7d16f6 0x4bc59281b716ee 0x2dd407480e31056) (w 0x1d642db85b909d2 0x2de20dbc2f5107e 0x1da413f82e10312 0x17440db825b0afe)) (q (w 0x20fc09a86b30ebe 0x16e42db857305ea 0x141c4958afc836f 0x4e42dc81b70302) (w 0xdf458c41b7907e 0x764249811116b2 0x6e40fb87690eb6 0x2c9441f81350d66))) (q (q (w 0x6dc15b82f5055e 0x12d42b887649257 0xa1c27382351112 0x1fc042812f06b2) (w 0x175c4958501166e 0xabc592883f0eb2 0x24ae0db82b705ea 0x17443b4845f0eb5)) (q (w 0x16cc58cc57305ea 0xbd441f81350d66 0xcb419883fc96eb 0x293c4a184b316ef) (w 0x24ae4958b7496f3 0x14225bdc1950ead 0x2141e5837507d2 0x16cc2748b1316e6)))) (q (q (q (w 0x1d642ed85d71632 0x20fc09a86b30ece 0x2c6617a876102e2 0xadc4958189030e) (w 0x1d6422d8767036e 0xbd434a82fd08a2 0x8cc47e835a836f 0x92420a8169065a)) (q (w 0x11c09c8a23163e 0x61c5938845100a 0xa1405d81810312 0x20d4226844b0502) (w 0x114441f81b701da 0x9fa0dbc2fd05ea 0x2dc4140483584b6 0xacc4fc844b1257))) (q (q (w 0x111c1b789a896e7 0x2e0609d81b696ff 0x117a5c1c04303ed 0x15cc18086a90ba2) (w 0x2e1e0598248970b 0x1b925c4c28504fe 0x1b6422889f9170a 0xc040db82fd0282)) (q (w 0x233437142fd9702 0x124c17086e10dca 0x1b640a086a90dca 0xc040db8b8105fa) (w 0x4ec43941b78ba2 0x6de0db87ff05fb 0x5140db4b81826e 0x2e0417a83010da2)))))) (q (q (q (q (q (w 0xbc41778b20836f 0x2b3e03e8ace9703 0x1b825c1cb8303f5 0x10b44344b858b0a) (w 0x7ea434c5b90b6a 0xf2a0d1c1a70346 0x1c620d3cb1316fa 0x42c165471994f6)) (q (w 0x15cc1334b8b85c2 0xb2c2e280bd046a 0xf1a05ec2e1024a 0x110420942678866) (w 0x104e05c8b1e878f 0x1ba24eec4c713b9 0x179430746e980ee 0x198e00786628c1f))) (q (q (w 0x23321f3c3e71065 0x127c54948338bc2 0x2a4e0dc888a919b 0x1982588c0ef1621) (w 0x12844c846618946 0x294e1978a529323 0x2072535c5e114d5 0x14dc4a9481d900a)) (q (w 0x22ce2f088b292a7 0x1962523c007148d 0xc8c53a46598986 0x2b3e0028ace94eb) (w 0x2d6a563c5eb158d 0x58c59e4b1f915a 0x2d6e2f0896a967b 0x171250fc5e1143d)))) (q (q (q (w 0x178c2a74b8d8bca 0x193e260864e971f 0x2a5a5c8c49f090d 0xbdc4fb4a978946) (w 0x5d60a5817493ef 0x26da278c4bf09e1 0x129421b44a7894e 0x2e4e252898e936f)) (q (w 0x9da5cac2f90fe5 0x17a438342778bc2 0x25fe2f4897e8e0f 0x2360468005011d) (w 0x29e2047c49f0ff9 0x179440f47fd88de 0x2ade0b58ab6903f 0x1c3a514c49f1451))) (q (q (w 0x164c5c9449f893e 0x2e4e2f58b948e1f 0x25420d3c8f5034d 0x61c52249518036) (w 0x2e5e1748b8c972b 0x7cc55c4b998ea6 0x2ae62ed85d103fe 0x20925cdc4931065)) (q (w 0x144ae4a3f947e 0x2e7629081fc92bb 0x2e7e01284dd132d 0x131c0ed8b0f10f9) (w 0xc7a43ec55f0aba 0x2e045878ba18556 0x21c41794b818db6 0xaac5874871863e))))) (q (q (q (q (w 0x24944fc4ba38562 0x2e9e5a98b5e974b 0x2e9a5d4c0f30501 0x2e94285832d06ee) (w 0x98c0b288710312 0x14b45d1831f05e6 0xc0436d8a3f0a5e 0x2eae439855d0abe)) (q (w 0x198a4b4c0e312d1 0x2bf41408181142e 0x2eb6071800b12d2 0x157c3af8507169a) (w 0x2eb25a6c55d0a5e 0x6dc2eb85d10b5a 0x1d9c2af84e90ebe 0x28fc41f87ff169a))) (q (q (w 0x145c2ac45ad85ea 0x6e412a8b250356 0xbd40fb8afd050e 0x20fc071800b0ffe) (w 0x175c21b4b4d947e 0x2a743ac81b70bba 0xf325d6c2f5107e 0xd043ab80850e1a)) (q (w 0x1d644448bad0672 0x6243b0883f153a 0x2eb617a87ff147e 0x2d64042839d071d) (w 0x2c9429781b903f2 0x6240c08bad12d2 0x2c3ff82f5169a 0x16b62d68a3f107e)))) (q (q (q (w 0xd044c48131107d 0x1d840db85dd0bae 0x11c40287590312 0x7e40fd81871056) (w 0x1ffc2d68b27147e 0x6524b4c2f5107e 0x1d5a581c9371606 0x12c4028b0312d2)) (q (w 0x6240c3882b008e 0x16b459381fb03f2 0x28fc17a883f0ffe 0x17742eb843c8b5b) (w 0xc7c12b828092d3 0x228a5a6cba3161e 0x5ac0e988f3147a 0x7ec0c488a703f2))) (q (q (w 0x211405d8926975b 0x16b25d7ca9d0502 0x1c4504bb18276 0x95c5d9cb890492) (w 0x131c2648558976b 0x1e041a087b8976f 0x2eee0dc81f69773 0xac459d8bbd8312)) (q (w 0x21cc18086db1746 0x2cee51f85ad1762 0x76c0e88831156d 0x6240c088a29063) (w 0x7ec5b18088977f 0x6c1424bc19706 0x7ec0508bc11787 0x2f0636d855d177e)))))))) (q (q (q (q (q (q (q (w 0x2f1637088c90b85 0x2eaa5e3c51703ed 0x2f143724b819702 0xc7c1688bc10a4a) (w 0x16b451f85d11676 0x2cee5d888730602 0x16dc27d83b50db1 0x2ec418084b10b72)) (q (w 0x16b451f8b3b0566 0x141c0ed8b80876b 0x21cc180855f0aba 0x2cec159831f1762) (w 0xed61da85ad147e 0x9fc5e180b30c29 0x16b60fd8b83050a 0x1d84489c9130eb1))) (q (q (w 0x62458f4b3b953a 0xa040c48b3a9703 0x1842ee85db050e 0xf6451f8b2701c6) (w 0x2143ab80730cea 0x2cee17a87ff107e 0x1d7c0c4827513bd 0x1d8c59d8a3f048a)) (q (w 0x20fc17a87ff164e 0x2eae0dc8b2484eb 0x9140fb8b89056e 0xed43b18b3b147e) (w 0x20fc17a87ff164e 0x2eaa13ac3b504ea 0x20ac05b8281055e 0x60441f8131008e)))) (q (q (q (w 0xbd43ff8a3f030e 0x175c1a089891677 0x1d840fc81b70bba 0x28fc13a81fb0312) (w 0x2eba4c4c2f50ffe 0x1d640768805008e 0x20fc17a83af1312 0x7ec0c3818903f2)) (q (w 0x26263ff8a3f04ea 0x3b4415804b0be1 0x26243ab8b3b01c6 0x6240fc883f05ea) (w 0x28fc13a81fb030e 0xbfc4d942758ffe 0x62413189de85ff 0xbfc09d85ad1702))) (q (q (w 0x9d41598a3d15c2 0x28fc2cd83b50602 0x16b65c0828484eb 0x324076898f0eb1) (w 0x61c02381569313 0x2dc59381fb03f2 0xa2440687609677 0x17441438281165e)) (q (w 0x2cec3b381b70bae 0x1ffc13a83b50ec6 0x2cbe17a8a3f107e 0xf2459dc37d1721) (w 0x2ec60238a229757 0x2cbc07480e31056 0xbd43ff883f147e 0xce41a08b7a965f))))) (q (q (q (q (w 0x624025876112d2 0x2c9c41581fb03f2 0x3a407680e30eb2 0x20fc51f81b70192) (w 0x4c45bdc2f50ffe 0x21e25e0c83f165e 0x95416281ab13ea 0x176c14282871646)) (q (w 0xf640308a3f0bba 0x1d5c5e080730cea 0x20fc5978b7b10aa 0x9d41da82f50ec6) (w 0x2ebc48949f58ffe 0x28fc2ee85db0ec2 0x1ffc42a875707b2 0x27d2489c83f05ea))) (q (q (w 0x1e433a89130312 0x2f04030807300fe 0x1d8c3ff8b2f16f6 0xed451f82f5107e) (w 0x138451a850c9227 0x13140dc8ba28a1b 0xed414282b10a1a 0x7dc51f891304ea)) (q (w 0xaac0dc8b2093eb 0x55413f80e30562 0x2e0c4fa801b158a 0x28fc18081fb03ee) (w 0x203436e49f59226 0x175c2e886df0dc6 0x9d41da81b70602 0x4ec489480d8512)))) (q (q (q (w 0x244c09d880c946b 0x4bc30a480d93ea 0xa1413f801b0166 0x7ec51f8301101a) (w 0x117c36c480d9706 0x27d60a3866a9227 0xf343e7880506b9 0x249a3e7c04b008e)) (q (w 0x6240c380ed1582 0x2dee46486e0965f 0xcc421283fd0965 0x9d45bd43fd865a) (w 0x27925bdc301146a 0x9d43718b7b036e 0x1b7c40681890dba 0xc0451a8a3f076a))) (q (q (w 0x9d451a887284eb 0x18e031809a84eb 0x9f21daca3309ed 0x7fc5a8427d848a) (w 0x61c0a9480d84ea 0x9e40fe4a3395fa 0x28fc0748920946b 0x3a45654921907e)) (q (w 0x4ec33a4b5181c6 0xb142cd8b1896f7 0x8cc1ae816906da 0xa1c0d08a9d0312) (w 0x46400380b70502 0x2d4442a8137026a 0x4ec3ab80850a22 0x28fc17a8b7b07b2)))))) (q (q (q (q (q (w 0xf3c2a182ff04ea 0x25a43ac4b198272 0xce442a88050192 0xf643ab8511130a) (w 0xbd40db81390cea 0xbfc03c83cf147e 0x2e4258ccb190276 0x1f430a4b7b880a)) (q (w 0x3cc45a8bc18106 0x9fc1428245028a 0x84c59082ab0312 0x20c4674bc58432) (w 0x2f2e0a08b529793 0x20fc1ae836d0966 0x1f4562827e979b 0x2f245e683cb03e6))) (q (q (w 0x8641098b210556 0x9d417f883f178a 0x18525e2c301147e 0x7cc0c38bcd9436) (w 0x10cc5e282850c0a 0x2c8415586db079e 0x1b5451f82190426 0x20fc10f866b07b2)) (q (w 0xc0458c82ff04ea 0xf241c5892e978b 0x18140f981870c2a 0x2c8415586db050a) (w 0x2f321c5c2190426 0xe2c0738bc91782 0xf6436a8bc50dae 0x2c6441f821f0cd6)))) (q (q (q (w 0x9d451f8301079e 0x12c558438b85fe 0x110c30a850911fe 0xc04073834b06a2) (w 0x20fc10c8543147e 0x181619c82ff04ea 0xce4302843d0dad 0x17742eb83cb0792)) (q (w 0x2f2406481b70602 0x91413f460585fe 0x18140f98bc11563 0x8641098b210556) (w 0x28fc180827505fe 0x96c1404605907e 0x2c7c44b4b198b6a 0xa14140817104b6))) (q (q (w 0x2c841558ac90a86 0xc0413a82190426 0xce451f82ff107e 0x2f0244bc6050796) (w 0x181444b81f304fa 0x8641098b210556 0x28fc180827505fe 0x16d4371427d907e)) (q (w 0x24fa302c4e909d6 0x8c12286151482 0x2b2443c827f0672 0xaac2ee85db0312) (w 0xbfc10c82131642 0x20fc51f830104ea 0xc042e88912912f 0x15cc37281410d52))))) (q (q (q (q (w 0xe2c44b86dd0c0a 0x8641098b210556 0x1b5451f827505fe 0x13a441f830104fa) (w 0x7fc2ed85d10a9e 0x15b213ec2750716 0x12d411a86e11192 0x175c0c4850d04fe)) (q (w 0xc041098b210556 0xbfc10c8543147e 0x1b72302c83f04ea 0x176c2e88605129a) (w 0x1b8c13a838b03fe 0x12c447f46058602 0x7cc0c481ef16fa 0xaac302827d04fe))) (q (q (w 0xbfc10c82131642 0x20fc51f830104ea 0x96c39285b484fb 0x176c2e8860504fa) (w 0x2c84155838b03fe 0x9d417f82190426 0x9f641f8a3f0602 0x34302c00f1595)) (q (w 0x1c96109821915ca 0x18e2406c38b1019 0x84c572800d001e 0x1e843b082ab0432) (w 0x24fe155800e912f 0x24006800f0ca9 0xaac1598a418f5a 0x2cda5e0c1a50426)))) (q (q (q (w 0x2c9c51f882b030e 0x2f1613e82f505fe 0x7645ac80490261 0x73c593887b178a) (w 0x28fc1578b2505fe 0xbd413e8275034a 0x9f417f8b27146a 0x28fc1578b25039e)) (q (w 0x28d613a82f5034a 0x2ae2599cb3309cd 0xabc5928b370716 0x9d417f82f5034a) (w 0x25845ba4ab9947e 0x2a745998ab909b2 0x2c9459b8085000e 0xbfc13a81a5055e))) (q (q (w 0x9f451f8a3505ea 0xd0444489b689b3 0x175c26c8897136f 0x1d5c54e8759036e) (w 0xabc5928b37010a 0xbfc51f8275034a 0x2cea26cc2f504fa 0x1d6c17a8b591112)) (q (w 0x7cc0c48131020e 0x76451a80e309b2 0x1d641578b25039e 0x2a740d28bc10ece) (w 0xbfc13a8a3f05ea 0x38c51d44d984fa 0x141c685f0912f 0x2d4444b8854946b))))))) (q (q (q (q (q (q (w 0x22c251dc0851466 0x2d6449b88b183b2 0x21400287cf071a 0x9d451f87571476) (w 0xbd413e854305fe 0x249c5b88b808f9f 0x3b41408285030e 0x9f42a182ff147e)) (q (w 0x2ae44db87589573 0x175c26687cf075e 0x2bf23e7c2f5036e 0x1f3c3b0818913f6) (w 0x9f417f8a3f05ea 0x26de4e482328f9f 0x136417a87cf0ecd 0x1f3e09d827c89b3))) (q (q (w 0x25343b044d989b2 0x176c2e88ac9129b 0x9d40ff8a3f05ea 0x13643e7838b05fe) (w 0xa1c0c487609393 0xb14406825509d6 0x1f3c4e48b23034a 0xbfc13a8a3f05ea)) (q (w 0x20aa3e7c4d90b36 0x1f3c07180e913f6 0xbd417f8a3f04fa 0x1f3c0c4894c8f9f) (w 0x7fc17a85db0ba2 0x13641c582ff04ea 0x15d43c8438b947e 0x4ec1c544d98f1a)))) (q (q (q (w 0x6244fd427d84fa 0x28cc1558ae48717 0x176e11087a50c82 0xe2c2ed893f15f9) (w 0x88410982190f4a 0x38c0b0438b8312 0x95415782871242 0x85c5928a3f15fa)) (q (w 0xbfc13e8763043a 0x27ec2edc2f504ea 0x9d451f81890716 0x25a21c5c27d05fe) (w 0x20143ac8341036e 0xbd41c58761147e 0x1f3c06481308f9f 0x1d8c17f8b030eae))) (q (q (w 0x28fc402838b04fa 0x263c3ab47cf85ea 0x6dc2ee85d7071a 0x32451f88050eb2) (w 0xbd41c587610262 0xbd41f48762901b 0x20345a8492184fa 0xbfc51f87cf0262)) (q (w 0x203654e82808f9f 0x20343ac88891721 0x2d441be82450eb6 0x24844c289371596) (w 0x85c5928a3f0eae 0xbfc13e8763043a 0x1f3c08382f504ea 0x6dc2eb8a28901b))))) (q (q (q (q (w 0x1d6c1a087651243 0x1d8451f8baf0eb2 0x20341d782f50716 0x2cbc196835a927f) (w 0xbfc51f8417082a 0x24861a08920929b 0x253449089270eb1 0x11c0fe875b0eca)) (q (w 0x1d8417f893f0016 0xebc3e782f50716 0x175c4068989101a 0x1d8451f81b70bba) (w 0xa1a0dbc2f50716 0x2c9c0f980e3048a 0x85c5928a3f036e 0xbfc13e8763043a))) (q (q (w 0x176a0dbc2f504ea 0x28fc0db8005030e 0x20fa0dbc13b05fe 0xbfc13e81b711e2) (w 0x2220dbc30104ea 0x9d60fd8b830036 0x2eea13ec1b70d9d 0x8845db8ba304f2)) (q (w 0x8840fb81b910e2 0x1d0428a86f085eb 0x1d2c58989690682 0x157c2ae82f50312) (w 0x1d0c1108b570192 0x98c42d42ff836e 0x2eb44538ba31612 0x12c449180890862)))) (q (q (q (w 0x2edc0db83e9095e 0x21f2180c1470442 0x2db442d85b704c6 0xbfc0c0827908a2) (w 0x1d0c0a0830105ea 0x7840db80e701b2 0x2d4005822116ae 0x1bba17ac8250156)) (q (w 0x2d5c0db82791706 0x109c5bf42ff8442 0x12c449180f3174a 0x1f40c4814507de) (w 0x21f437781f70ab2 0x2eb441881d103b6 0x7840db816902c6 0x216c1108b57176e))) (q (q (w 0x1d12180c2f505fe 0xd6c22383ff0cc2 0x6dc1fa83e90962 0x22bc20a84468717) (w 0x176e25b850b065a 0x157c2ed846b13f1 0x6240a280f30716 0x1d4c17786b104c6)) (q (w 0x1bbc5c181811612 0x216c180822116ae 0x6dc13e82f505fe 0xc61bc803085df) (w 0xbd4177814501e1 0x17a177c22116ae 0x1dc05242f5875a 0x8845db8b4c85ff)))))) (q (w 0xc06412818105de 0x2242db800b1149 0x28414083e90962 0x5a45d6883110fa) (w 0x8840f0885b0602 0x20940c3818105de 0x603 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,15089733908562725388294),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(12,95663820357678),(24,1049431082355728518),(49,2951834862553510510599),(70,927837191354318991),(71,517963990832963654),(72,75264487744119319828267208),(94,31240590312485579380233183539824402458),(105,918844286824349742),(106,277331515718236839119298248748),(109,65289927187888124550340744),(135,3394610770115943407635),(138,10604478619),(139,125358554357967),(148,972894081704886427),(169,91819019944070),(170,94018043199622),(171,98416089710726),(172,124804368777350),(173,14905419600110310195234),(174,92918531571846),(175,95117554827398),(176,99515601338502),(183,23757373539),(186,2089335797133173826439968242941962),(190,648580472641036335),(191,10847144912192706764806),(199,819750800968704134),(200,12885680192),(201,1035927981128999046),(202,932356186829086879),(209,128104850071694),(211,576949579437753854169768378502),(212,109413823348873),(218,1342097980676988938),(219,516155),(223,95669055742090),(289,11289920813158069854226),(291,101716839293074),(292,12081062034),(300,116560246309013),(307,778327),(310,35667554709024130099240998),(314,62266173752288553118916752),(315,2535600817613557697243831549624385),(318,10603716638),(340,2434136757675242939008448914014232),(375,8892199934473958252607),(378,1067447680156934282),(382,12953436223),(383,62871780364736984255660168),(384,72844901903752409575047231),(395,69823878667341090608521391),(403,23757471843),(404,14794739153262386675778),(419,12027736546106405347334),(420,12027736550504451858438),(423,127008090284233),(440,1121528813870252208),(449,12175256455500821782538),(450,1486230763086635018),(451,1486237360156401674),(469,2332724719933924086383570313297926),(474,2434149150677748454006948261855266),(481,74962293209726508034818248),(483,14564352151),(499,1121528814205788361),(504,125358554357905),(510,8855410050012246818960),(517,282276323961615250046836957202),(518,12470512453668838203410),(521,14832787611),(548,1040449725382910157),(553,122408203798455938494070850),(555,2271889873848535090615370251567138),(559,4722929496600848326685),(568,1026940026482163865),(571,125358889861273),(573,119309226336310),(591,517964540790104138),(595,4353827965996116467737),(603,136355079839911),(604,414381198463688735),(605,1884387),(620,117655865303126),(625,819754099772031030),(632,2454431560583041301546289728946210),(633,1035943925054292115),(634,13282160193960348811304),(635,13282196222757367775272),(636,13282196226605859799080),(644,1080992019110232232),(645,1117020816129196200),(646,9150666051479267508390),(648,936862535235526815),(661,1639371844329504812),(665,131957301805228),(672,14352071353534037737518),(676,8744333213820420685904),(691,309520979607639614095909937181),(695,4353954082180255375410),(701,13724918087124272185396),(702,13724936103172250435636),(704,16645005492),(705,16443408564),(716,123314861355260900778098742),(726,75264635363083714307678358),(727,131957033476281),(728,995365894782615612),(758,14905550244087023403072),(759,14351864145614343323654),(760,8486466158039661658246),(761,14942159955973048975366),(762,14315123789751604543522),(763,15089887040847405711394),(764,3318029),(765,3350797),(766,14499591230488700059682),(767,14647165183078376472610),(768,14499591248083033849922),(769,14610325770565971460142),(770,564555066033151200969620537478),(771,3186983),(773,3350827),(775,68723839295536),(776,3350835),(778,711649014735487006),(779,2028466291749516073564784185065478),(780,3187043),(781,14647165200672710262850),(782,3187015),(783,14942313105852063088706),(784,15052993570294320398402),(785,3318091),(787,3187019),(789,3318097),(794,4353823445353052389407),(796,1035908187906162790),(798,12876277769596593307714),(799,80273610948722),(800,1080944184179867760),(806,1783487032405360684),(807,2535581007851665260734022372622370),(809,702641815480746012),(810,1116972981198831736),(811,64685206127272410331078795),(812,297140974714950986839901093940),(814,517964540790104090),(815,114363101438023),(816,562999986703556637),(817,1026919683100868776),(818,4612230989720588623897),(822,1085489020191482032),(823,1121521666105155791),(838,684627416971264024),(853,1121523865061171369),(868,1035944476689227950),(883,33249260460538639820251153),(884,932325396946477102),(885,819735405792378934),(887,80273610948666),(888,132505044336838),(889,927821796849270862),(890,963869287847886934),(892,80273610948698),(893,4722929492202801815581),(895,4612095886679368523805),(897,1022417731398590602),(899,72846488431799445993537592),(901,98967590600828),(902,111612242813070),(903,463919145969901590),(905,72846340947973834312122568),(908,41377109994087445669221092327994007752),(909,16443449524),(910,1121523865128206516),(911,1117024664621359281),(914,8412584591307564245134),(995,864786795631353905),(996,126457662546031),(997,531485236149411875),(998,125359158403281),(1000,118761685925959),(1001,616559429417641872169948921904),(1002,131956831797359),(1003,4722659250934043238417),(1004,6420237140058287759494),(1005,4722875425365827190801),(1006,38689795484596856279998481),(1007,101167351095335),(1008,4722911454162846089241),(1009,4722897969754994884670),(1010,4722911480553876996158),(1011,16616688715103144019930474951534026758),(1012,74962256293719262832951494),(1013,972895730972352647),(1014,544987786076618777),(1015,8412692695292820635790),(1016,1035947225669755014),(1017,4722875425365827190831),(1018,8855139778499468304443),(1019,927841586246377526),(1020,12214345791),(1021,136354878636151),(1022,136903627759817),(1023,12886327359),(1024,113812742217870),(1025,8121147482),(1026,968374535870169230),(1027,72541969292404120854446136),(1028,7084252354570109820987),(1029,36574359983911165934223398),(1031,4722929468561355661368),(1032,1121528814205984944),(1033,132506990739663),(1034,8523422700980246069390),(1035,1044962122311065775),(1036,1121523864993988761),(1037,576496490458251295),(1038,6752224487990373728342),(1039,562985691509022737),(1040,576496490458341424),(1041,14362591327),(1042,12215107647),(1043,75264192533108759976198192),(1044,80273610948732),(1045,864771402066083904),(1046,2028448957264014187371642338213922),(1047,1040449725382910154),(1049,563016481593065532),(1050,1103483076057931942),(1051,38690090871222506590363704),(1052,508963937799643153),(1053,4169459600052776591377),(1054,35667554709024130031992854),(1056,1040432131183337622),(1057,1121530462063755417),(1058,824241204979908742),(1059,8486326530506415587462),(1060,869293696008290350),(1061,932341891634380959),(1062,14315123807345938333762),(1063,8855306449076593066095),(1064,1080977170870689822),(1065,1035945575864721494),(1066,932341340804694166),(1067,136352327721024),(1068,117660630048832),(1069,1085473625686343855),(1070,86870076629022),(1071,136352327803005),(1072,1121524408642306150),(1073,247603725590029681966163705866),(1074,869292043183980590),(1075,9187528005075795230806),(1076,75264524669134864467296432),(1077,131951596937240),(1078,69521204589671502350762184),(1079,62871780463815627174445190),(1081,11678236735),(1082,10603716655),(1083,125358889951436),(1084,1044962120432017583),(1085,1040432130981970062),(1087,1035941174596984862),(1088,126450683011155),(1089,85766269542459),(1090,1035913683047817277),(1091,85769557909565),(1092,105558955417664),(1093,1085463729074946190),(1094,927847083804196911),(1095,927847088032440384),(1096,316950433232094832885995364381),(1097,1085481321395232934),(1098,136350046027871),(1099,828762947421692051),(1100,576496490189815839),(1101,1121523315976249510),(1102,4058499894839288782862),(1103,972895731307430035),(1104,1035923583082487942),(1105,74962293209726508034556072),(1106,16443138194),(1108,14362271847),(1109,1035914786183626779),(1110,16711983288),(1111,132505715417264),(1112,131957301846193),(1113,563016481593032760),(1114,1040445877024571527),(1115,562985691710423069),(1116,427877702486581265),(1117,7084382987553988771984),(1118,116009685147786),(1119,4353954082180724908087),(1120,15369617503),(1121,1121528813937524953),(1122,136127569817955574348880391086603411529738),(1123,927828394320977935),(1124,1116979576859156510),(1125,977398780709626007),(1126,517963990832963606),(1127,936862532081139847),(1128,4612231018861203963954),(1129,53199193063014718004224026),(1130,52896777140706607834316860),(1131,563002184586190904),(1132,797207507151339576),(1133,1116976274834137143),(1134,72844901903755158689751196),(1135,1085473625417785500),(1136,9039481125595567841309),(1137,1085492868750647503),(1138,38689795687281930933755921),(1139,7084261359569871495198),(1140,4353949569234174959671),(1141,33249260347934903160397838),(1142,4353683833214512390169),(1143,36574359754197344811474969),(1145,103915594293390),(1146,96218677321870),(1147,869298094457880745),(1148,1040450275608092807),(1149,113257818792014),(1150,132505916866767),(1151,1121523865061171383),(1152,96218408665137),(1153,508958989057720337),(1154,1080959577744744497),(1155,38690090871215907775381529),(1156,1080943079768596527),(1157,4464621029226829250616),(1158,4353954082179651166263),(1159,16616688732438838669006218255830958086),(1160,9150449786876590481433),(1161,47757292804274451101499421),(1162,136353267253343),(1163,136903694032953),(1164,1026940026482188491),(1165,8412683685342639022215),(1166,8412683686994054316182),(1167,75264635363109006095352008),(1169,132506453704913),(1170,136904500256972),(1171,8486470663288824971398),(1172,508963938873507888),(1173,1103497919532032150),(1174,118211393167510),(1175,8412683685344585539734),(1176,1040449725315760270),(1177,41210956499568206630329475438587314268),(1178,1026942225639637192),(1179,936862535503962271),(1180,1085485721589465289),(1181,9150449853405299318936),(1182,1026938926232289430),(1184,1026942225236975816),(1185,1121523865866666196),(1186,136904768684244),(1187,113261912252470),(1188,113259898986520),(1189,14362984543),(1191,1103452285839310908),(1192,118211594018951),(1193,4722875446807444717585),(1194,963856087936098331),(1195,52231164854320),(1196,927828395126538267),(1197,117657945497624),(1198,10470252679),(1199,1080950782457413659),(1200,977398780709625990),(1201,576496490391142429),(1202,136905573990569),(1203,4611978784842115702810),(1205,4722911481653858385982),(1206,2028466290842674116885172300431366),(1207,270248416054075421),(1208,136903627784342),(1209,544971293200973880),(1210,4464643520833666670617),(1211,4353940568632795340862),(1212,819690870403457078),(1213,100615380738099),(1214,132505111232617),(1215,596749967542816792195078012953),(1216,1040449725517127830),(1217,62871780463815627778539664),(1218,114363102093451),(1219,4722897959308023545903),(1221,1085494518957400233),(1222,6420178576768712425566),(1224,4243215057748501389391),(1225,106114683740217),(1226,9187577559523492823249),(1227,1049465169229701254),(1228,4722929499351238410332),(1229,4612095880082298912797),(1230,118761685926023),(1231,4612095881731566354463),(1232,972895730904776839),(1233,932356183674699911),(1234,132505044336775),(1235,4612109406825106087962),(1236,8486475169637500305608),(1237,8486466158589753508040),(1238,109413756493959),(1239,75264635363109006095343816),(1240,136903963369680),(1241,11677458478),(1242,8486331036855090659496),(1243,5050914272351927793952714355212432),(1244,3468402267056396263455),(1245,12886392895),(1246,1085495068847669453),(1247,15906570445),(1248,824256049930616982),(1249,950360688727310483),(1250,1121523315976634537),(1251,1044962122311065769),(1253,8560329705974331457736),(1254,1040455772629557383),(1255,3357586677581343965215),(1256,1121530463808970968),(1257,8486466158589753491531),(1258,1121502422369616022),(1259,1035945575999725773),(1260,8486529212283407163592),(1261,14228807831),(1262,1080992019110232231),(1263,75264487744119317680521383),(1264,1121496924475826311),(1265,8006463455270622101608),(1266,544999334170386520),(1267,9187514494833246453960),(1268,4058644027621698166801),(1269,3468402267055859392541),(1270,8486470664938361307336),(1271,1040450275608510671),(1272,1121528814205984976),(1273,1121528813937524920),(1274,106113475526672),(1275,576496490122706969),(1276,1121530462130938039),(1277,96218408804491),(1278,4353683833214512390166),(1279,828762948696940713),(1280,3800452661534907310087),(1281,1044962122311327951),(1282,6309281903255759478798),(1283,118761685942470),(1284,1022381994384711762),(1285,1022381994384711730),(1286,932356186829086859),(1287,1103507267864068296),(1288,130306088231054),(1289,3468402267056396263453),(1290,99517480657034),(1291,132505111232685),(1292,9150404751430072582169),(1293,114363101986955),(1294,972895730300870791),(1295,4612231017210325770269),(1296,13060826292721785028658),(1297,792729753094414482),(1298,4722897969754390782014),(1299,1103506711195312210),(1301,131950053392449),(1302,132506990485703),(1303,1085495067505336465),(1304,972895730301067417),(1306,1035945575932084363),(1307,833236304170303548),(1308,1040450275608289415),(1309,7637780809464249835658),(1310,1121502422705299632),(1312,1116991675178483832),(1313,8560329705972183711912),(1314,100616455241874),(1315,127005875232903),(1316,9187564044325960188108),(1317,1121521666105204940),(1318,1121523315976560841),(1319,1121523865866707160),(1320,9187564043226448634072),(1321,136905372664009),(1322,8486479672687237652682),(1323,4722875425365827223599),(1324,1121515068699639988),(1325,9187518998982964994201),(1326,828762947891413043),(1327,4219246331805963177450369021198472),(1328,1121521666038046921),(1329,16443408573),(1330,1121523865061089449),(1331,1121523315305275561),(1332,7084346957107501006992),(1333,563016478237376565),(1334,1121515068766748853),(1335,136903627743435),(1336,125359158263965),(1337,1103507267192979656),(1338,30226244894692669982834698),(1339,9187564044322335940742),(1340,118761685901513),(1341,1026942225639629000),(1342,1049453076279804105),(1343,9187564043225576104141),(1344,114363102503110),(1345,1085495067505270953),(1346,113812742193227),(1347,38690238458686994794741848),(1348,1044962121035997319),(1349,14564352146),(1350,1040450275608486035),(1351,74962256293719262833090758),(1352,132505044336782),(1353,132502896615566),(1354,1026939476256555165),(1355,4243161012903637934105),(1356,8486322025257252274310),(1357,896312544523829383),(1358,118209916428351),(1359,1085463728604979342),(1360,1121528813870416089),(1361,614091105752709613889171071176),(1362,132505111232683),(1363,1085481871218172070),(1364,1121528813870170278),(1365,7121240444704291709071),(1366,515045625707151570402731442310),(1367,6161707950666083065870),(1368,828762948898177171),(1369,4722897969754390642735),(1370,972895730300936330),(1371,9150670557827942441133),(1373,797233348962942992),(1374,4722659250934311739417),(1375,3505174140419878133785),(1376,968389931650171026),(1377,968387729405657223),(1378,98416425255046),(1379,563012080190840849),(1380,1040432681274695830),(1381,788210208669253766),(1382,7084126237287734771760),(1383,7933036814229268979851),(1384,810742502202163314),(1385,8523413684433464967302),(1386,4722659249284171669521),(1387,3800457151938784780310),(1388,48060409819999336426815512),(1389,1040455773166624934),(1390,69823804979453883109982342),(1391,8486326528305781686406),(1392,15369437304),(1393,125908511481958),(1395,1044962121573064870),(1396,69520060742900351029821599),(1397,797207511177895995),(1398,9187577545776375971992),(1399,824241204979949703),(1400,8486326528305781686415),(1401,127008760782983),(1402,972895729025728659),(1403,995413729444282515),(1404,68915892971992665942253714),(1405,4464634545523806363673),(1406,828762947891486858),(1407,4612230989720588845085),(1408,1121528813870399654),(1410,277328795044833386145847509058),(1411,4722659250934311673873),(1412,98967590600762),(1413,87421577478282),(1414,8121131098),(1415,8412526042313250930856),(1416,968374537145409671),(1417,1049465171377447046),(1418,4787213223945863495938016134922379),(1419,819754099772031039),(1420,9187523484988258820246),(1421,38690238458685343916318749),(1422,12214329375),(1423,9187577558973266985127),(1424,810742502202261534),(1426,864790096045736000),(1427,7084337941660231131200),(1428,815247750492995727),(1429,4353954082180725170263),(1430,11678244927),(1432,9187505475537685807239),(1433,8523413693231168536710),(1434,101716571013289),(1435,96218878623886),(1436,824254950485901447),(1438,1117025214175510701),(1439,8412683687543608770707),(1440,51133398073373),(1441,79172958330896),(1442,1085495068847669424),(1443,68727597867098),(1444,571990564581816351695794421894),(1445,136123913954110099019494177768791812939782),(1447,69521167678165653793161350),(1448,6752296548333794738314),(1449,14832705692),(1450,65289927304997658451706002),(1451,96768768532615),(1452,129757808771242),(1453,4612231017211601076286),(1454,4722875446807511826479),(1455,1085492869287575764),(1456,4353949569234779168818),(1457,7637780809464317075622),(1458,1103507267193020623),(1459,16617053857904990317674203731435069449),(1460,113813010899089),(1461,1121502422369714342),(1462,1116976276444995642),(1463,1117024664621293736),(1464,16443400371),(1465,9187451444437322227862),(1467,1080981022584717456),(1468,75264487753126519082958992),(1469,517963990765748250),(1470,70428415436174596618125454),(1471,8597218685024632193230),(1472,75264635363083714307678375),(1473,96768768655499),(1474,86869539741726),(1475,12081062039),(1476,101167352152230),(1477,4611965274043233591325),(1478,563013731270271036),(1479,4612194985665400274992),(1481,62126769504303),(1482,824254949143756935),(1483,563013731270271005),(1484,522468138672406557),(1485,4612231017210325729309),(1486,111612175630478),(1487,128106460790951),(1488,869298094457921712),(1489,68915892994512863035252908),(1490,9187577552374452461751),(1491,8892357583004528877724),(1492,529893954154155089181849829510),(1493,62871780211568413543907354),(1496,792729752087707787),(1497,69520023853918002529812648),(1498,69520208325863988520140968),(1499,16175112368),(1500,1035941172315086919),(1501,96768768712870),(1502,1040432131049119917),(1503,614091105974070521880817033383),(1505,828762947891355783),(1507,130303940485286),(1508,936862533691826311),(1509,14832705729)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2396633,get4 s2396633 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2396633 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2e8c159852f156d 0x8845db81890602 0x74c55b4301904a 0x8845db8ba3177a) (w 0xbbc11081f7050a 0xc044ea8301104a 0x23da177c2ef104a 0x38414043018456)) (q (w 0xbbe177887286f3 0x19721c5c49b10ed 0x176e08683ad8926 0x56232ec45113c9) (w 0x1314004800d001e 0x20360c4850c8f9f 0x34418c00f02a5 0x21c62138582907f))) (q (q (w 0x21f63df85750f75 0x229e36284930f39 0x23c636184930f35 0x29f247bc42f0121) (w 0xf2a490c50906ea 0x1154310493f804a 0x25a622180f2929b 0x112c227836d1269)) (q (w 0x24d62748952889f 0x2f0a4c4c45b1199 0xdcc2dc498f803a 0x11f407949c986ea) (w 0x2e6c36c49d588d6 0x8243354a2985d2 0x22ce22d88b29467 0x9fa51fc0e70501)))) (q (q (q (w 0x12c1e44a7d8312 0x1c7447f404b8086 0x2ae61a086d4956f 0x2b962da871b0b71) (w 0x2b22581c2bf0a06 0xadc3e74b2381da 0x28145ac4b2f855e 0x1d435086670412)) (q (w 0x1a741e483c300c2 0x1a3c41785d90bba 0xea4251868b126e 0x256c234887714f6) (w 0x12ac34e869b1292 0xb4441944ab8b36 0xe3456c844e9067 0x113e34e839f1282))) (q (q (w 0x113c49b881f0d1d 0x199c34a87eb0d26 0x4d409c813b16a6 0x1a2c4ad826708d6) (w 0x1a22502c69b0946 0x4ec24d8695143e 0x1a3457b83370d46 0xf241a5807b15b2)) (q (w 0x1a2c133869d078a 0x256c3f5869b0946 0x126e50286a50956 0xe342278ad91259) (w 0x256c13387eb0936 0x12ac34d84a30d16 0x12bc3538a050d4a 0x126e2ba8b96889f))))) (q (q (q (q (w 0x1a32227c44f1291 0x2434e800d001e 0x240aa44ab8d3a 0x24379495b801e) (w 0x28163bb800f001a 0x2b663bc817b0e55 0x6259dc1b70599 0x42c35d49b39366)) (q (w 0x290e27d8a42969b 0x2d325bac0651139 0x5ec1364b4d8226 0x1ed25c8c3030b2a) (w 0x33434c4ba38b2a 0x165426a4bad81ae 0x16441374baf82f6 0x16441364bbd847e))) (q (q (w 0x44c354426d836e 0x128c36a4bc18222 0x33c3a14bc38942 0x1cb25e2c6930d9e) (w 0x2f365d68691019e 0x425e7c1b703d1 0x2431c4011801a 0x2f463d0800d001e)) (q (w 0x2272568c00f15a1 0x116c54b4bd382f6 0x2ed65da89b497ab 0xeea5ebc2351369) (w 0x35c1394bd98952 0x2f760db82ca97b7 0x1415e82af01e1 0x1ac44e4bdf8016)))) (q (q (q (w 0x79c1384be18a7e 0x177a5f1c5df059a 0xda427a4be58a7a 0x2f9e102889889eb) (w 0x9f2486c4051219 0x184432d4be985f6 0x90e12882430af6 0x9462c885970f19)) (q (w 0x132e26584c70b65 0x10e021803d1629 0x15ee48487c70ec5 0x18461a0853b0771) (w 0x1d623e3c1691275 0x157c0ff81410c1e 0x16ea484c6f106de 0x15cc3c78759063a))) (q (q (w 0x171c2e485e10bca 0x149448486b905c2 0xdb45af8489145a 0x1bc419b836f0abe) (w 0x1b5a2ddc7871246 0x214c2ef490980ca 0xa6414785f690a7 0xa661be84b8851f)) (q (w 0x1e0a45ac0711169 0x6f40fc493b8226 0x2fae3078790962b 0x183a4e7c1b7139d) (w 0x6dc2ef4bed83fe 0x2fc627d85b497df 0x226a5f9c47d0b6d 0x6dc18741838306)))))) (q (q (q (q (q (w 0x2fd616c85e51137 0x1e2a326c5ff0c99 0x42c35c4bf78fc6 0x19e41fd855c97f3) (w 0xcb42dd4bfb8a4a 0x134a2ddc3e91356 0x179418744f189e2 0x24ee49d8bdc97fb)) (q (w 0x1b5a135c26b0595 0x1cb43c6823f1276 0xb2e3a1875905b2 0x1a6249dc29517e9) (w 0x1cb41878293026e 0xb640db87590bca 0xb2e16587430eb2 0x2f72469c1b711a5))) (q (q (w 0x44c3968bff847e 0x1e3436b87830e86 0xb840a086b88e5b 0x1cb616587430e5a) (w 0x1cb2600c1af1675 0x2f72165c2cb0276 0x6dc5c5472d85c2 0x95c12a885a9717)) (q (w 0x301600e89969807 0x15f2603c1170965 0x14145a2441d883a 0x302610788208afb) (w 0x16d2135c26b061d 0xb2c3c84c0b89d2 0x3036103860e8597 0xb642f281b7146d)))) (q (q (q (w 0x2ff616c8bfc981f 0x134c26b836509f1 0x13e616c8b8c89af 0x19e2608ca510965) (w 0xb22609c2050272 0x42c5ff42c9836e 0x2acc3c54c1585c2 0x30661048678982f)) (q (w 0x10762b6841d0ae1 0x17dc30c865b02de 0x2f3436b46198bea 0x30761f4855e9837) (w 0x1e2a60fc2d117b9 0x14c45244c21981a 0x177a298c55d0abe 0x2d5c5624a499152))) (q (q (w 0x624564827f1706 0x2c7c12d89de9847 0x309e2c2878c984b 0x1e324e3c1ab138d) (w 0xfe42af4c2992d6 0x11fc2dc43f989fa 0x1a6223fc2b90a02 0x6dc4b982a5027a)) (q (w 0x13f63ac874305b2 0x9fa615c1b70fc5 0x269a12ec25704ba 0x16ec1be878312aa) (w 0xfa427e89d70d72 0x17940db88530e86 0x2fdc3ac87430f22 0x1d0c3c885e5036e))))) (q (q (q (q (w 0x1e3c3fd87890eb2 0x7fc1448c2289fb 0x17940db860f061e 0x183c3a147fb85b2) (w 0x1fec27e49558eb2 0xb2c3ac87430f22 0x1a6409b882289fb 0x17940db830f054a)) (q (w 0x1e3c3ac874305b2 0x235a27ec4fd0f22 0x13f438a4699854a 0x235e16c8b3a89fb) (w 0x7fc1028bfb0b85 0x1364606878b0c1e 0x1d0c3c882d90bca 0x13f627e878f0eb2))) (q (q (w 0x275c2ae85150b75 0x17940db885307d2 0x7fc3c488a90f22 0x1fec3a1875917d6) (w 0xb2c3ac87430f22 0x6dc45487e28b77 0x1fec3c448538bca 0x1e442dd878b10a6)) (q (w 0x16ee16587590e86 0x6dc51a8a371475 0x1d643c882d90bca 0x16ec411894b010a) (w 0x25523fdc7430596 0x2143fd81891202 0x1e442dd88231296 0x6dc52445bb8596)))) (q (q (q (w 0x1d643c885e50e86 0x16ec38a87890a7a 0x230c51b85b88ff7 0x6dc3c387fb09f6) (w 0x1d0c3c882d90bca 0x1d0c61084fd0eb2 0x16ec38a87910eb2 0x208c609860e89fb)) (q (w 0x1c543ac87430f22 0x2e2227ec4fd0b76 0x21a42ac45bb8302 0x13ec11089b48e2b) (w 0x15d436347fb8566 0xa5418748538d86 0x16242c787c090d3 0x255619c84e49203))) (q (q (w 0x18d24d3cbe50f71 0x7544084a498b2e 0x20c0fe4be583b6 0x2fde29e877897d7) (w 0x14ec3d04bfb8a7e 0xcbc26387771396 0x261c5fb4c13898a 0x6940fd4bf78bbe)) (q (w 0x8540fc4c218342 0x236c50c8690985b 0x236c48886949433 0x2f34068868a91b7) (w 0x3cc14249118866 0x30c64bf87be985f 0x30ce10d818103f5 0x4124adc00d12b5))))))) (q (q (q (q (q (q (w 0x35c46640c7818e 0x23ae29e88ea986b 0xd1a61bc2950c69 0xa543f943478c4a) (w 0x2b463d48ad08c4b 0x30e629f85390ef5 0x30ee34282950ce1 0x19d261ec15304fd)) (q (w 0x4aa61fc75700d2 0xba43df4c418912 0x4343cc4c438d82 0x1b8a623c6c1188b) (w 0x2082434c6cd10d2 0x78e08982cd03c6 0x1b0a166c5d30add 0x44435b456f8b1e))) (q (q (w 0x6145c448218eea 0x177c16c81e29893 0x312e557828483c7 0x1cba626c4fb0b71) (w 0x9c2627c78301ae 0x30a43c74c5183ca 0x2400780109853 0x14003811a8023)) (q (w 0x30f60ab8c3c98a7 0x1df262ac00506b5 0xb5c3344c578b0a 0xc841918bd898b3) (w 0x316e22888cc8643 0x30da312c5e90c49 0x17940f14c378b12 0x1f7c0f541e385f6)))) (q (q (q (w 0x31762b98b8c8fbf 0x24064808c270f1d 0xeae24283ab0905 0x309e27182951481) (w 0x34004800f0ca5 0x1e242c787b498bf 0x15bc35c4c619152 0x2400786408adf)) (q (w 0x1db44164c63801a 0x272a416c6fd0f46 0x23343ad49cb896a 0x319e0e7895a98cb) (w 0x3400785910c7d 0x1b32634c4e30012 0x1cca635c6e10b22 0x1cda636c5910b1a))) (q (q (w 0x20625d1cc6d1746 0x20dc3a842c18582 0x1b7a41bc74b0e9a 0x5a41184a339466) (w 0x5f43a64c6f82ca 0x1dec104867682fb 0x19cc085866898e3 0x1d0a639c95f0412)) (q (w 0x107c1214bf997f2 0x198444885c5014e 0x29e17081251336 0x3c00680090df1) (w 0x107e3d28c628487 0x90a4acc95917b9 0x19f400842438f2a 0x318e12e8b888023))))) (q (q (q (q (w 0x1e443c784d90b89 0x31d6570866289b3 0x1e7a63bc8750bbd 0x11142734c79952e) (w 0x44c3cf427984f2 0x2dbc4374c7b8ea6 0x2925b7c35109ca 0x3bc0ac405b80b6)) (q (w 0x161c3da4c7d81ce 0x16343e04c7f8b0a 0x320e2c286849903 0x2c6455b4c858d06) (w 0xd3c3f44c878566 0x13341a88ae3151e 0x2bc449f8ade8fd3 0x594624493f948a))) (q (q (w 0x31fc64087b6951f 0x2a3a63fc5df1893 0x16143de4c818562 0x1dfa645c7bb1913) (w 0x16343d94c5798ae 0x27bc2138a06991b 0xd442264c8f86a2 0x3400488309923)) (q (w 0x26d40cf831e9063 0x110c4b04c9384fe 0x8d45c549618046 0x325e0868744992b) (w 0x31da64cc96b0f85 0x13ec47f4c9b9202 0x31bc1318a3c993b 0x30a429c878a993f)))) (q (q (q (w 0x328655987bc9853 0x328e45689df1711 0x317a5d9cbb31369 0x161c3d04c5f8d7a) (w 0x23760b188dc994b 0x1e2a653c38d1879 0x1e72654c7b30b26 0x1f1436287c11122)) (q (w 0x6b40184cab8ea2 0x7760ee82f48063 0x244217ac1e10af5 0x6dc167457b84d2) (w 0x24460db899a859f 0x159a252c4a50c21 0xccc4de4567836e 0x266e1578b188c23))) (q (q (w 0x2af24dec1651605 0x17ac3f94abd85ee 0x1fee28387fa8fe7 0x228a3ebc2f90fad) (w 0xcbc53048a3976e 0xed625f83b494c3 0x3521fec42307f9 0x130432640d58982)) (q (w 0x1306196857c8847 0x18922bec30311d5 0x31cc51946258606 0xc3617c830c8c9b) (w 0x14c2475c14f121d 0x12a44c3453182d6 0x261e1598ab6921f 0x277a448c1b71121)))))) (q (q (q (q (q (w 0x22b461249df915a 0x28962548a24956f 0x1c5205ec1b70179 0x9f44344715976e) (w 0xc0e1818be290d3 0x2982581c1b71779 0x165c486437386e6 0x243e183890e921b)) (q (w 0x5521d5c4a10755 0x55a530c0e901c6 0x7c5604b1980f6 0x74c4ad495192a2) (w 0x2b060e482c883a7 0x1b943538bb9094d 0x1eec54b8798977b 0x326c29c86a10dbe))) (q (q (w 0x32825f1c8751852 0x1a82612c90110ea 0x305c43a845b1566 0x240443a8c2517c6) (w 0x232448986ce97c7 0x1a9a464c6e50d52 0x1afa489c57518f2 0x22ac3cb87b9075a)) (q (w 0x13941f48982982f 0x233427483390eea 0x10f60f085a7087a 0x1a2434d845f0d4d) (w 0x305c21e80cf178a 0x2324489853d0a7e 0x240463b8be31202 0x232628d84e6887b)))) (q (q (q (w 0x244e1f486f11306 0x243c29e877d0f6a 0x1a8c25383390bbe 0x21d40f0843d0dc2) (w 0x1a6a21ecbe31202 0x1a9c2ba8b6d08be 0x10f422d86890d46 0xb8424984d8887b)) (q (w 0x1e4435c87430f06 0x51c0a28cab087a 0x10f609d88750282 0x31da26ccab90db9) (w 0xb844b74ab98276 0x29e24980a696db 0x1ee4455874b0f2e 0x166c13486bf0dba))) (q (q (w 0x3272455c53d10ea 0x309627d8be39186 0x30a615988ad0dbe 0x1d3436080a70f31) (w 0x309443a895f0f7e 0x2ae429c88ab1852 0xacc456859b04d2 0x22ae09d843d0282)) (q (w 0x1b8255cc10b014d 0x1e6a614c6d70b1e 0x2ae63e1874f1572 0x1d0c5fc80a70f05) (w 0x9a455c858f0f22 0x15bc43a843d0b36 0x4ec4558c290282 0x10f6104889c814f))))) (q (q (q (q (w 0x2e6a43ac8910f31 0x124c35848ab85c2 0xf642524ab98e8a 0x1afc08887969737) (w 0x29c10c89b297f3 0x31ce0a082f29853 0x30a418f816302ca 0x14ec3bd4c298562)) (q (w 0x2bea63bc7c90f66 0x15d43534afb8aea 0x326e5f7875098f3 0x1d3c3a68afb0e95) (w 0x1d4434987430ea6 0x1ed460b878895f7 0x21d436047e38fc6 0x6dc3f187bb0f7e))) (q (q (w 0x5140a08afb1202 0x2cc07947e38276 0xc74564827f131e 0x203428e887b03ee) (w 0x4ec3f189b30312 0x1f8e61480a7028a 0x1e0257dc18918c5 0x14bc5df4c178a76)) (q (w 0xc045d08b0f1776 0xbbc00c8221176e 0xc063f180a70276 0x1bc41f48b130abd) (w 0x2e0c28c898f0112 0x2e9a589c1f703f6 0x142e285832d115e 0x22be5db83e90abe)))) (q (q (q (w 0x171c2e1849310a5 0x1e42429c5c3168e 0x2c5d44b47977a 0x22bc28b81f90112) (w 0xbcc6018b13030e 0x2bec46f88a303b6 0x6411083010632 0x51409d814705de)) (q (w 0x29e05387e30282 0x1d32180c535083d 0x1eec3df86c110ea 0x21d603e8a348fc7) (w 0x21ca51ac2ef0bbd 0x20cc18f4afb953a 0x2d640f883c89067 0x1fac0738ca683e3))) (q (q (w 0x7c41c48877125e 0x153c4a983cf0e82 0x7fc3a585350e92 0x1d343a584eb0a4a) (w 0x2ae441985750b82 0x4ec0a38673131a 0x14d43a78c49014e 0x31fa419c74b0e9a)) (q (w 0x2e9e4198b13836e 0x1e5a5dec4930b89 0x1ed458dc6bf1636 0x2e9e4198ba70a6a) (w 0x2ef61708bbd0f31 0x2e9c43e8c298d82 0x1f943dc48339066 0x20cc3a981b70f7e)))))))) (q (q (q (q (q (q (q (w 0x1d3c2ba88368fcb 0x2c4c3f28c490512 0x1ed458d874a8fcb 0x20de614874c9067) (w 0x1f94419853510fa 0x20ce0dc81f88fcb 0x1efc3dc8c2b0ea5 0x16ea3f2cc490fca)) (q (w 0x5043f245bb82ca 0x13c1be804c8fcb 0x1edc29a8c7e90fb 0x1f943a881b70f7a) (w 0x321421e8b848fcb 0x263c5b781710bbe 0x1fa428d893100c2 0x16744a9443d8a72))) (q (q (w 0x82417084930b8a 0x315c3a786c30f36 0x26342cec585190a 0x10f464c89b30a72) (w 0xbf4547813b028e 0x26cc29c87e5014e 0x10c1d3805c85fb 0x1f3c0ef8931078a)) (q (w 0x1fa428e851b0a1e 0x10e266835115c6 0x10c64c859d1565 0x2bec18e8319028e) (w 0x14e417e82ab0562 0x10e3f280a71366 0x1d3c02ec5750ad9 0x77e0db85d70ea6)))) (q (q (q (w 0x1b0c24981110179 0x177c2c288030e9e 0x208439642fd9932 0x14dc3c087410d6e) (w 0x8d403e81df05fa 0x2e2413f898f158a 0x7dc18b831d1592 0x12d4262851d10f6)) (q (w 0x32040218189101a 0x10e0a087e30fca 0x77e15882191845 0x1d440db81411955) (w 0x159c33040438086 0x4ec6248a3485fb 0x22ac3a543178086 0x14f43da86bf0f2e))) (q (q (w 0x269c4d98141062e 0x3124021813b05de 0x14f464d43179366 0x312418b87b70e46) (w 0x15dc2bc840a862f 0x124c08786610b8a 0x1b841708b8b0f36 0x1f0c35186c30e9e)) (q (w 0xe9e1a88912821f 0x1d0435b88ab0f01 0x28d429f83a70eea 0x5140a3810f0b0a) (w 0x29c21982690276 0x5044d98043062e 0x4ec1778caa821f 0x43e021810f0282))))) (q (q (q (q (w 0xc5e0b282b111b9 0x214c1d3cc170f71 0x22bc16885df1956 0xbbc59e8b0f1742) (w 0xc5c45185250276 0x10c0878221176e 0x222205c1411892 0x147456d8af30276)) (q (w 0xaac0e9855d0142 0x7ec5c181df1846 0x2edc205818903ee 0x29c021810f0442) (w 0x2864ff89b48087 0x29e3a685350e95 0x43e5e08b4d0db1 0x74e3de85350f6d))) (q (q (w 0x2f420efc06d1629 0x22c41e443018602 0xe3403e81f916b2 0x14d431c440b837a) (w 0x2ec522443d8c82 0x1bc50d4567850e 0x15e611a82ce8aef 0x21522cecc0d0f89)) (q (w 0x2d3c493472d81c6 0x1d2c29d87408fc7 0x200e05d89c28fcb 0x15da1c7c3bf071d) (w 0x25ec5ee457787da 0x314a429c30f1043 0x1c0028119026a 0x1b642548774915f)))) (q (q (q (w 0x173c56a44a99786 0x1d443f686929163 0x173c4b186c491bb 0x199c45886889227) (w 0x199e46e89130fda 0x199c39187ed0d1d 0x24144ab4667920a 0x99c457881c8fdb)) (q (w 0x14411894b0102 0x1e5c25186dc9163 0x1e7c25186e491bb 0x1b6c25187949227) (w 0x22c4457880492f7 0x26360038ac2915f 0x1dea4a8c00712a1 0x19ea4d3c7990942))) (q (q (w 0x128458649c38942 0x22bc25448fb91f6 0x22c4077898d12a2 0x22c65cc86b0915f) (w 0x2e324ffc0851595 0x2d62458c8b11106 0x128c37c45338a66 0x128c36f4a358c2a)) (q (w 0x128c3654ab38f32 0x1141e546cb8e2e 0x1a6c251868a8e2f 0x2b560ff8b829587) (w 0xc3c4818c590ce5 0x24b459f891c95f7 0x2c4e251867a961b 0x170258ac46b0995)))))) (q (q (q (q (q (w 0x11a453c4b1b8b9e 0x1e6c25186e0967f 0x11445438912969f 0x13ac5a785d50b9e) (w 0x7e44824b6f91ba 0x15245ac4b9983fe 0xe3420583cd0fb2 0x13ac45785d90b9e)) (q (w 0x12cc1f583cf11ba 0x15262548ab316de 0x102c2a4844515bd 0x45c411840f146a) (w 0x12a45598b6f0966 0x28ca2a4c97b115e 0x28ce55982091626 0x2c4e20586cb0a9e))) (q (q (w 0x237427585d90b9e 0x12a425983eb079e 0x112c45780e7146a 0x208c5598b6f0a92) (w 0x17542e789e28a93 0x2d624f1c57509d6 0x13cc4df856703ea 0x10541e4833701ce)) (q (w 0x2c6a0fac941084a 0x12c1c68b590a4a 0x7d422580e7146a 0x244c24489e30aea) (w 0x2d3c59f88af0a92 0x23742548ab312f6 0x2c4c51a4b1b9046 0x45c212844b01ce)))) (q (q (q (w 0x278c58d83cf07d6 0x173c27585491226 0x25ec55988dd0bb2 0x22bc41184a9169e) (w 0x1b2c5c981908a93 0x328c20582890566 0x39c51a857f1566 0x26bc04884270896)) (q (w 0x11ac4bd84a9167e 0x22bc4118549112a 0xa1c06e82c48a93 0x5740a98157187a) (w 0x4ec27e40dd82c2 0x15244f1c26702a7 0x152403a86669627 0x20143968137026a))) (q (q (w 0x1524589813b0322 0x7e429083c88ccf 0x6043e382330962 0xa1c23680850272) (w 0x2dc44b844b108e 0x211409d86670172 0x152458980ed115e 0x247c21380908303)) (q (w 0x60423584cb0896 0x2c4c59f854901da 0x8cc0ec8b588303 0x4e447a8a230ccf) (w 0x4ec024804715be 0x604005807b100a 0x15244578b1301da 0x17742e78afa8093))))) (q (q (q (q (w 0xa2409d81350322 0x249c3f188030272 0x1244a589a701da 0x1f62024c8af0a92) (w 0xf0a0c0c55d013e 0x11a42a4c8770a5a 0x208c02483e908d6 0x8a402d472d92f6)) (q (w 0x2daa02dc06f001a 0x2252114c9f9114a 0x12742178ba51332 0x52429185250a5a) (w 0x28d42bb804b071a 0x7d422580e701c2 0x12ec59f8b4f152a 0x244c39688fd0912))) (q (q (w 0x22bc2e7882312f6 0x22c20fac04907d2 0x54c0fa45778aea 0x13242ab415384ce) (w 0x11ac2a4472d898e 0x3b449683e90e5a 0x1f66024815303ea 0xf2442384f31631)) (q (w 0x23f42258941126e 0x3b4496872d0fb2 0x22bc1f481f502a6 0x7d64a581538092) (w 0x12a212cc2590505 0x12843a2428382a6 0x12843c047d98e82 0x23042a448458f3e)))) (q (q (q (w 0x12425984691362 0xd6a44bc15303ea 0x22c6226813516a6 0x11ac2348aa310ed) (w 0x3b446088971162 0x54c02488af0506 0x230443b489783ea 0xd6c14180ed089a)) (q (w 0x7d444b83f507de 0x126457804902a6 0x208a0a9c07b1435 0x56456d41f593c6) (w 0x5661a88a8d156a 0x1140ac8a8110ed 0x2b8c41783510796 0x7d402484cd115e))) (q (q (w 0x225e4e186768507 0x25240c882a51206 0x12cc23681390276 0x26c448a84a9134e) (w 0xa1a458c28303ea 0x270e40289999692 0x201400580bb1331 0x112c2098425082a)) (q (w 0x1244578139095a 0x7d414184a901da 0x128435d44139162 0x22c645b84a18d6e) (w 0x24544a482a5108a 0x4d44d882830bba 0x7d409d8191026e 0x245447d8b8c9333))))))) (q (q (q (q (q (q (w 0x12840c88a5105d2 0x122409a813b095a 0x1cb44cc8283108a 0x1d02209c0490826) (w 0x23ee36a86b71716 0xa0e14184130951 0x104e14183e90951 0x27bc3f482790b6d)) (q (w 0x2e941448acc84f3 0x15ac2ba88950b6e 0x146c50686cb1466 0x11341ff8279096a) (w 0x21dc4f78c8f02b2 0x2b8c1a88b4f1226 0x22bc2ea85dd0b9e 0xfac0248413099a))) (q (q (w 0x208c14184a907be 0x104e1ff8a0884f3 0x109c4e886651229 0x112c25089490322) (w 0x21dc09a81370276 0xa0c2ee83ef1246 0x2304024827901da 0x12c41414999908a)) (q (w 0x2e405d89c29413 0x4e45bb84150016 0x112c14188af1332 0x12413c80ed1412) (w 0x2b8c1a8893c915f 0x133407688af07be 0x12613c82830092 0x278a141c9c7151d)))) (q (q (q (w 0x642024c2790092 0xa245814279828a 0x24f60668b02915f 0x12436684a30e5d) (w 0x266629688768947 0x11a448c882f0a91 0x1fac0ac454991fa 0x270e417838d1232)) (q (w 0x270c46e865d0965 0x12a441185491566 0x2d3c44a857512f6 0x21dc411465d9226) (w 0x104c4f749e392f6 0x2d3c41185d50fd2 0x2b0a209c9e30952 0x128c14d829504f2))) (q (q (w 0x9e62ea85cf0b52 0xf7c20988dd09d6 0x22545a789130aea 0x12a432e83e91566) (w 0x8407f80f08827 0x2a3456d844d0b6e 0x12a40248351191e 0x24c22eac82308d6)) (q (w 0x3fc078801b0a36 0x2a342ea844d0b6e 0x11ac0248351191e 0x24a22eac4a91046) (w 0x24840d186cb1466 0x68e55984a909d2 0x197646e8ad70945 0x2a640dc8c2112b5))))) (q (q (q (q (w 0x16e4144865d0d96 0x11ac4bd80490346 0x3241e083bd1046 0x15fc48e8447133a) (w 0x45c2ea891f084e 0x23f41e783eb07be 0x104c23589b106e6 0x68e4bd84a91046)) (q (w 0x5621b9c57b1835 0x1fac41783bd871a 0x11a43d683368827 0x20bc1e1457b88d6) (w 0x24ca2eac39f0752 0xfa42ea88770826 0x15d441184890b9e 0x22540d1897b1226))) (q (q (w 0x15d413c465d8952 0x2acc46e84eb1226 0x197444a897b1386 0x2d3c41184a9167e) (w 0x247a13cc1a3095e 0x12c0df465d91ee 0x5a41cf83a90a46 0x12e2178583066e)) (q (w 0xea41e481810a45 0xce45d74181873e 0x60419b8425088e 0x1fac25185d90d96) (w 0x12a420984bb11ba 0x9e42358a4f09d2 0x6060d1897b1046 0xe7c1d481f10ab9)))) (q (q (q (w 0xe7e1108aa6837f 0xb0c03b822314bd 0xc4005839f0292 0x112c2db80ff01e2) (w 0x6fc19b8425085e 0x293c4cb85070302 0x25ec54a81a30092 0x11ac25487eb0826)) (q (w 0x104c32e882304f2 0x11ac4bd84a90346 0x12a453c82791046 0x606411827908d6) (w 0x109421789ef123d 0x6041f483e5022e 0x12a44bd827908d6 0x1ee20c0c1a31046))) (q (q (w 0x25ca0d1c6bf15fe 0x64409a85dd1886 0x6fe48581810276 0x9e62ee88b71089) (w 0x177439689990e0d 0x68e0df81a2873f 0x6441cf8903134d 0x60409c813b112e)) (q (w 0x251c23689490536 0x68a0dfc9150092 0x4d422885dd073e 0x68e0c0813b0322) (w 0x22c21cfc13b0301 0x251c14a85dd152a 0xe7c0c889150092 0x252c46081bf108a)))))) (q (q (q (q (q (w 0x4dc50c88b6837f 0x1b140c080490bba 0x22e439143a98f8a 0x2afc58444a38d0a) (w 0x1bac0b0815d0ca6 0x1243f5844b01ca 0x4d41cf819102a6 0x12cc0c08137089e)) (q (w 0xd4c28c8a9882bb 0x1240428511126e 0x2e5c33444a98302 0x34a28ccb430d0e) (w 0x17541e184a90fae 0x6fc28c84130b9e 0x4e402481371432 0x12cc2448181026a))) (q (q (w 0x2a62069c39f0322 0x12404289370a42 0x3940af44a98302 0x6040a9815d0896) (w 0x12a4403415d8fd6 0x6442ee85cf0fd6 0x104c0c08139073e 0xe7c0c88a1901a6)) (q (w 0x6fc0c081370092 0x4d41cf81910752 0x240c20f40d38302 0x59c0b5872d0cfa) (w 0x4e450c80d302da 0x1241cf8191026e 0x20bc0d140d38302 0x11b450c81bf1232)))) (q (q (q (w 0x12450c84a30092 0xf2403a893708da 0x68e0df81811232 0x6040d1813b0321) (w 0xa6c48587a08347 0x1cb434e841f1406 0x5ac26387ad0e62 0x68c0b684c502ce)) (q (w 0x124069845108da 0x39458640d3837e 0x34c0fa41a38302 0x12cc09a8b5281a7) (w 0xb2c06984690302 0x16ca069c2670092 0x3045b341bf98ba 0x287207ec0fb01fa))) (q (q (w 0xea60c0835386a6 0x5b40b382c31159 0x4d413c84a088d3 0x113c02489470526) (w 0x60409d8191026e 0x113e5318aec84f3 0x34c13c89b11295 0xb0c50a852284f3)) (q (w 0x12c24e85b7137e 0x5742548941084a 0x294428384bb02a6 0x1ff452783a9026a) (w 0x4dc09d846904f2 0x12b406980490302 0x574209865c82bb 0x11a425682790ffa))))) (q (q (q (q (w 0x34c0c081370276 0x12413382cb0092 0x5744d881f482bb 0xb0c2dc40d381a6) (w 0x27444e284fb0afe 0x7d609a818082bb 0x203a13cc0d11605 0x1f641cf81910526)) (q (w 0x173c4228949128e 0x24c2250c0490bba 0x1fa40ac851b00f6 0xea406983e90302) (w 0x194c24985768947 0x1be431f86551052 0xfa420587ec8953 0x286406984a107d6))) (q (q (w 0x1240c0813b0322 0x4ec0c881350952 0x1a6434e44a98302 0x68c3d687b10e92) (w 0x6441d484a30952 0xf7c0c0813b0962 0x99c16580d30942 0x20409844a38092)) (q (w 0x194c55f868c8103 0x12a602486ef0dd6 0x176439d8b8f0e69 0x146606983cf0092) (w 0xa4c3538b8f0d41 0xa242dc84e90a32 0x24c4205890512ae 0x644254807b071a)))) (q (q (q (w 0x132c0d181f5073e 0xb2c251846b0752 0x60402485d904ce 0xfac1f483df079e) (w 0x602024c0d30942 0x177c024c049026e 0x60646d872881a7 0x6462f385e10f7d)) (q (w 0x11320d1cb9f1569 0x1ef20fac01f0036 0x26e2133c5e10bc6 0x19c343439f8092) (w 0x11340fa835a8753 0x1202250c0ed100a 0x6dc40744818092 0x12a602489ea8947))) (q (q (w 0x198228cc04917dd 0x2fb42ae457787fe 0x17561d1866c8b9f 0x17663ab853b0ec1) (w 0x17763ba853b0f2d 0x29921d1c3a31545 0x161c3b045df8a0e 0x2cc12345e78ece)) (q (w 0x194e107867e848f 0x1d8a1bcc2b906f1 0x1f12336c5e30bca 0x12424141918322) (w 0x46462a844c8907 0x2b22250c4a101da 0xb5c44d467d946e 0x1a6619c89e88d1b))))))))) (q (q (q (q (q (q (q (q (w 0x1eb2365c29f0be9 0x168c46246eb994a 0x2f045ee45a38b4a 0x1c1e3fa87628b4b) (w 0x217c3e285e90ed1 0x1c8e33086ce8bd3 0x295a3ecc42513d9 0x99c0c847ed85f2)) (q (w 0x1e7c2f2875a8323 0x1d4c39186b084cf 0x198436a47238e8a 0x62c27347f58d6e) (w 0x28ac3b4418b86ae 0x1245fb43578cda 0x201e10788988cdb 0x21b2407c5070aad))) (q (q (w 0x1f023ecc9a90fb2 0x1ce2411c58b0b22 0x211641187370b0a 0xd3e538838b069d) (w 0xa1c58880e702a9 0x10de024843690bf 0x10fa242c0490909 0x12421d443f8092)) (q (w 0x121e02484868877 0xeda21cc0490871 0x1241dc43b78092 0xeee02483ba8773) (w 0x2242436c04916b5 0x1244b548918092 0x225e0248a00912b 0x284a00cc0490031)))) (q (q (q (w 0x1244d9489b8092 0xc0e02483029163 0x25da0f1c04903c5 0x12402148b98092) (w 0x12600d8b388087 0x26ac460c37d0909 0x224c00c48db821a 0xaec0bd8ad11127)) (q (w 0x10bc5d285b70e6e 0x13540b88507066e 0x173452784e90ba2 0x43446083c50672) (w 0x4ec3708a710d86 0x1e6c3e185e50eca 0x1ed42e583e90912 0x1cda46ec7a914a2))) (q (q (w 0x21c0bd800b0452 0x23742ea82210e42 0xf2419c84d502e2 0x236c3f588c1078a) (w 0x4ec27486e1021a 0x294452787b5028e 0x12241f485cd0b96 0x1d943cd8a710d86)) (q (w 0x8a63d487c30bca 0x8a423587191249 0x1b82114c3e90f52 0x1d9425387198276) (w 0x1f0c1e285e50672 0xe861f485cb0742 0xe84460c9f113b1 0x249423e878d0d46))))) (q (q (q (q (w 0x23f44d8845108ea 0x8a61f487a90452 0x8a6114847914a5 0x27ca1d0c5cb094d) (w 0x1ed427d855f063a 0x8a43be87a90e1e 0x1b840a286a3019e 0x1f0c2f287650276)) (q (w 0xd0460887b48e1f 0x172246dc4510f52 0x93c0e3865901aa 0x10342498125024e) (w 0xf4c05483290c6e 0x115446d89e9087e 0x42c4b7870f08b2 0x17342e58b8b05c2))) (q (q (w 0x1dbc3d3859b0a86 0x1a0c0a286a3019e 0x1b84114877d028e 0x1f0c2f287650276) (w 0x29443ec40a98e9e 0x1e3423589b114a6 0x8a4054824f8f52 0x2a40a086c28153)) (q (w 0x2a63e185e50eca 0x2dfc37086e70f19 0x1aaa1e9c4270276 0xaec536440d8a0e) (w 0x17341e985b68c6f 0xc643da84750efa 0x1a0c1e782290ab2 0x2b445f281db07f6)))) (q (q (q (w 0x248c23a840d0c6e 0x17943b287a90152 0x18dc56882270f86 0x2a44918475081a) (w 0x1f0c2f287650f52 0x103c5ab80f08633 0x1e3400c89e7089a 0x1df43da834102f6)) (q (w 0x2aa419c873708ea 0x9c41dc81710672 0x4ec39b86e1019a 0x89c18f8a3d0512) (w 0x172c206863715a2 0x1a8c1fa85d10b9a 0x1ea44918475028a 0xc64114877d079e))) (q (q (w 0x2a43e185e50eca 0xc6403387188633 0x1a0c3e185e50eca 0x8a43be80a907f6) (w 0xafc38e840c8153 0x1b32114c1650a0e 0x1d6218ccbcd06e6 0x1ca21b9c7910bca)) (q (w 0x1a9a1e9c73b0bca 0x1d82206c6950bca 0x10da32cc7b90bca 0x17943af46ab8b96) (w 0x124c25446e78f62 0x1e0403486868953 0x1d5a034cc3f0bca 0x1b42387c7810bca)))))) (q (q (q (q (q (w 0x111a38cc6e50bca 0x52238ec6f11282 0x179434347b180de 0x1afc170874a91b7) (w 0x23de2e683b691bb 0x2eca481c01d0325 0x32744fc89b504b6 0x14bc587490b8566)) (q (w 0xe945a289250c6e 0x13ec4de88110abe 0x12c42db43a5976e 0x5041798263154a) (w 0xaec587491390b6 0x8a40c94915857e 0x244c0fb81f9003a 0x244e1d28bb7122a))) (q (q (w 0x24560fb8c0503f1 0x244c29781b90ab2 0x23dc36a4913874a 0x1dd437f874091ef) (w 0x23dc1db87810d6e 0xfa41be813b118e 0x20445ac83cf07f6 0x642e6852f0aba)) (q (w 0x1bfe0a085d11226 0x1e043ba84050fe9 0x10fa3b9c7730feb 0x124c1cf48f7880a) (w 0x317c5848405123f 0x2486121870b1642 0x10dc18c84511215 0x8a42e58405087e)))) (q (q (q (w 0x14bc5ac443783c2 0x25bc5ec81af06fa 0x1e7c36c874505c2 0x10de2e684370d76) (w 0x1d2c35f8881123d 0x13645dc83410f2e 0x24843fa88c7086e 0x2ecc16544378452)) (q (w 0x10de11481e1086e 0x22400582491751 0x216c48988f3131e 0x10dc00c8221161e) (w 0x5140a0813b0ba2 0x10de11488ad028e 0xcdc26cc52d0ab9 0x98c4fc84750962))) (q (q (w 0x88442d84c11226 0x24443a147f5915a 0x22063c887830d72 0x248620284931135) (w 0x1b6435486e50d9e 0x10bc47e84369253 0x242c2db87f50b06 0xc5c15980a9193a)) (q (w 0x8844be49338282 0x172c3cb89b509a6 0x10ec2b48aa10b9a 0x5c449984510962) (w 0x1cbc159831716d6 0x33c5c58bff046a 0x1aec3cf869b05c2 0x2d3421985cb0f2a))))) (q (q (q (q (w 0x5040a280a91252 0x22b446144d38276 0x251e27d82b31266 0xce44e88a2709bd) (w 0xc64466843f08a2 0x10cc2e584fb128e 0x2a4202813b028a 0xd0433086be8633)) (q (w 0x101421987731772 0x12241be848089bf 0xce426f88fd0de2 0xc64466843f08a2) (w 0x2a449485cb080a 0x1d1218cc13b0282 0x1984353448189a6 0x101418c80cf0d12))) (q (q (w 0x50409d89290902 0x220218cc0a9028a 0xb2c1598281046a 0x27e2240c3190282) (w 0x2ab2269c2b31256 0x2c3ec894110b6 0x248c5af844f000e 0x16dc27d8427082a)) (q (w 0x51c0a2813b0b72 0x113e2358a530996 0x137e5af85d50939 0x17340f683b915b1) (w 0x1bfc46381af0ba2 0xd6c4898b310032 0x10944d888fd079e 0xc7443889d109be)))) (q (q (q (w 0xce4269844f0576 0x113422584cb14a6 0x4ec2e8848108d6 0x1cea227c1470282) (w 0x2cec2418b030b7e 0x1bfc39181af1782 0x155407882891662 0x26c44fc85b30b6e)) (q (w 0x105419a8425084e 0xffc1e380b5082e 0x2a40a281410276 0x1bfa19ac44f0192) (w 0x9843e7831d0a3a 0x32744e88a430b72 0x8a4529835b09f6 0xb2a1e3c99d088e))) (q (q (w 0xc641e384819266 0xc5c4a38bd6878f 0x11ac16588810566 0xc640a081e1078e) (w 0x6243fa8436878f 0xacc0548a3d18c6 0x111a21bc2211226 0x6241ad843708d6)) (q (w 0x244c1598a3d18c6 0x8845ab8bb70982 0x113c2e883c70032 0x10bc4fc435b866a) (w 0x1cb4110891309be 0x1bfa1e3c8fd07d2 0x16dc007831d154a 0x29bc19b804b0c6e))))))) (q (q (q (q (q (q (w 0x3c400580870792 0x267411483c71216 0x113c0a381450276 0x12ec0a08b53066a) (w 0xfa439688fd14a2 0x12e18c848106b6 0x251c4d584930531 0x1ae416586d70e86)) (q (w 0x12c23584790f22 0x50409d835b07d2 0x21c44f3404b8632 0x242c42d8263078e) (w 0x8a41598c9d13f2 0x1cba14cc46b14a6 0x42c170829917fe 0x1e7c3c186d90e8a))) (q (q (w 0x4ec18c804b0d76 0x19e2025c0a90282 0x178c38542999212 0xafc15d8319883e) (w 0xa5e14b82708577 0xf8c0378a4b02b1 0x1eea15fc931105e 0x139427484fb11ca)) (q (w 0x174c2e58721031e 0x1a0c41783cf06a2 0x9441348ba3057e 0x5620c7c7a91046) (w 0x26f40c78a0d08d6 0x9a45d183511046 0x6c4a8418f84a2 0x9a45d18931031e)))) (q (q (q (w 0x84464418f84a2 0x2e8c1288351131a 0x201c34142bf84d2 0x9442358822866b) (w 0xd6c15f83bc86b7 0xafe1348ba304a2 0x3c44c0418f831e 0xef62328473082a)) (q (w 0x3c45f3828917e5 0x1d941de8c8f089a 0x1c846358683031e 0x2c506807b00de) (w 0x24c41a885cb000a 0x208c1348ba3057e 0x7d40ac418f84a2 0x24c41ad818f077b))) (q (q (w 0x9a45d18251057e 0x175c2e5826a831f 0x1d3c36188870216 0xafe0a2876504d7) (w 0x4f415f81370dc1 0xd6e307874e857f 0x2744626826110e1 0xf8e3d4834e878f)) (q (w 0x109c21bc7d10771 0x201c3dd89d116be 0x4fc1e7868300ce 0x172c3d483e30966) (w 0x1df41348ba30ba6 0xafc3518293031e 0x9ac128882308d6 0x10da135c26918d6))))) (q (q (q (q (w 0x11ac12783c7079e 0x94441185d300ce 0x1df41348ba30b2e 0x14bc6344437831e) (w 0xfcc19b8a4b0c6e 0x8b451783f91022 0x13ec11484370d06 0x2e8c12888230f52)) (q (w 0x51c3b2422984d2 0x276a1f9c68304d6 0xfe6223844d07fa 0x24c128882308d6) (w 0xf6403383b90672 0x1d9411487bb07e6 0x174c1348c6b04d6 0x1f720c7c18f0efa))) (q (q (w 0x63a114c5d70b96 0x4e40c7426b8276 0xfcc114868287e7 0xafc351826b0eca) (w 0x69428788108453 0x4ec135c2c302ba 0x274462682611286 0x8a43dd84fb08d6)) (q (w 0x9445d182bf031e 0x63e3d482691046 0x2b4429788d91021 0x177c3b2828904c2) (w 0x172c64e85b913a2 0x13ec0c787370bae 0x8a627d87a91186 0xa242e584a30e9d)))) (q (q (q (w 0x109c4fc85b70eca 0x1ea41f4892313ce 0x294c3e1818f0e6e 0x9461148c6108d6) (w 0x250421289370d91 0x242a15fc0ed0896 0xf2403e87b10bbe 0x38431f848506fa)) (q (w 0x4342bb844b01ce 0x1b0c3cd82bf0dc2 0x26c454a87eb0912 0x1f0c5298251049e) (w 0x1ed4630859308d6 0x63c39b87a90452 0x5940d680c68453 0x2fcc40c8509084e))) (q (q (w 0xae4005892d0896 0x7d40a4808701c2 0x1ff404840c788d6 0x18fc4d880e715ee) (w 0x1cdc3d4806f07d6 0x11ac0fa8229031e 0xacc4ee8b88835b 0x27e464f87fd11fe)) (q (w 0x242063c46b018e 0x39c58687fd0662 0x6b4063807d0c7e 0x8a40c787370f52) (w 0x27e2063c46b03ea 0x20bc0a48117084e 0x1134022806f01c2 0x31c1a889ef077a)))))) (q (q (q (q (q (w 0x11ac0c787370f52 0x323c4fc8148818f 0x20541e580e107d6 0x63c39b87a906a2) (w 0x328a063c0c708d6 0x3840a481ad8566 0x26bc2bf84270896 0x1cdc3d483e5022e)) (q (w 0x31c2358229031e 0x93e3d4865c83eb 0x94623589b10ffa 0x31c12883eb03e9) (w 0xa7432740c78452 0x153418984ef09da 0x174c2eb85cb0a9e 0xf3c08b84190f86))) (q (q (w 0x1a8c380876f0f52 0x5043b2820f027a 0x8a43dd813f0d06 0x1ff454a41f58f6a) (w 0x27ba128c46b0f52 0x94408b81f50fa6 0x4fc3b28683041e 0x172c3d480c70282)) (q (w 0x11ac11487bb0bae 0x7d66118018818f 0x7d2128c28903fe 0x1c820fac1ff0412) (w 0x28f46118c63155e 0x1cdc15985d30bae 0x5c461743f3831e 0x1c8411881eb1556)))) (q (q (q (w 0x318434181f50ba6 0x263c03085d70f76 0x2daa118c18f0e6e 0x1f45648189158a) (w 0x1844c783f30462 0x3184159868303ea 0x175c0c787370f76 0x1d3c0d78b6c8463)) (q (w 0x31840c7873710f6 0xacc6378b88886f 0x5c41f9818f0e6e 0x10dc3908065113a) (w 0x174c3e189bd0462 0xacc34181f50dc2 0x63c39b87bb18c2 0x8a40a281470bae))) (q (q (w 0x9441874231818e 0x221c128c3110fda 0x172c36182310eca 0x1eec0c787370bae) (w 0x8c60638c610452 0x73e0e7851d136d 0xa2421bcab11711 0x21ec03e88990c7e)) (q (w 0x1cdc0c485cb17d6 0xf04259444f831e 0x308c0fd8a710b5e 0x73c526881709ce) (w 0x1ea40c4844f0a3a 0x1d9434187bb041e 0x73e0c787370452 0x26c04b83db00b1))))) (q (q (q (q (w 0x17e40bf8001004e 0x7142fa815b0c0e 0x227412982a103d2 0x73c390806517ce) (w 0x1a8c341820f1036 0x50409e813f0eca 0x22a46308231023a 0x172c38087a7018e)) (q (w 0x1eec0c785d30bae 0x20e202cc6e10452 0x10041c340c789d2 0xf4431084550872) (w 0xd0c1dc83bb07aa 0x18b4303817f0002 0x7a40e285f70bea 0x206c44c819704a6))) (q (q (w 0x81c03580cf17c2 0x65c12982a882ff 0x7ac1888313039a 0x71627482070a96) (w 0x1a8c15c847d0b72 0x1c043b787a702fe 0x1cdc2e985d70b96 0x8a43dd859b031e)) (q (w 0x1b8402c877d00d6 0x17da0bfc4cd0f1a 0x226412982e50542 0x20620e7c5cb1036) (w 0x73c35182b9038a 0x1c043d383e30d86 0x1cdc2e985d70b96 0x81c02c877d00d6)))) (q (q (q (w 0x10cc2cc82290f76 0x5fc266818f0b36 0x96408241c58dc2 0x11340178b7709ba) (w 0x38415c81431032 0x1b0c0e786a308fe 0x81c02c87010f4e 0x10cc2cc82290f76)) (q (w 0x299c51c84cd0b36 0x1b84235818f0e6e 0x4160bf81c51362 0x1a0c41c84e9104d) (w 0x5fc2358105027e 0x1eec2eb85cb040e 0x41602c877d0452 0x1a0c063846b16f1))) (q (q (w 0x1df411487bb0f52 0x39c45240c780b2 0x62456485b704fe 0x217c0738af482ff) (w 0x1cdc5c181f70c7e 0xabc56841c5831e 0x714063817f042a 0x6242358a3914ce)) (q (w 0x1cdc2eb81050032 0x20d42db40c7831e 0x8545dd417f855e 0x73e28e84e6838b) (w 0x11f407980490046 0xabc558817f1592 0x175c08280190312 0x31e063818f0e6e)))))))) (q (q (q (q (q (q (w 0x2b4415b821b1845 0x63c39b8189038a 0x86e0c48b88838b 0x1a0c10d8289100d) (w 0x1cdc2e580c7038a 0x1b8411487bb031e 0x31e2eb81050032 0x2aec12d89350b69)) (q (w 0x308c5c48b6b03fe 0x1d9415985cb0312 0xfca082c18f0e6e 0x175c04981f518de) (w 0x63c39b82b30f76 0x7140a38682838b 0x1d94082872100d6 0x1df411487bb018e))) (q (q (w 0x261a082c6e100b2 0x1a0c0fa895309d2 0x1df41598105028e 0x175c11487bb00b2) (w 0x1cdc06387650b96 0x200c20a40c7831e 0x11ac4fc84270566 0x2dfc0c7873718c2)) (q (w 0x1640c7873711fe 0x4160638c6108d6 0x7163d489c90121 0x93c10dc36f140d) (w 0x2dfc21381c51362 0x16411485b70b72 0x7160638c6108d6 0x11ac127832d0435)))) (q (q (q (w 0x293c11480c718c2 0x31c630846b0f52 0x172c1fb83348437 0xfc43ed86828463) (w 0x8c44f389af084e 0x714144821b1362 0x31c63081050eca 0x172c3d486e100b2)) (q (w 0x16611487bb0bae 0x162063c1390d05 0x4ec3b241058272 0x86e1ad87c2838b) (w 0x1a0c11487bb041e 0x16602c81c5020a 0x416270850f0ab1 0x1f1c12a84ff161d))) (q (q (w 0x2c8c09b8287020a 0x8143dd80190312 0x31242eb87a9041e 0x3b42e580430eca) (w 0x164480818f0e6e 0x1a8a063c0c703fe 0x175c06381370fc2 0x16402187650f82)) (q (w 0x31e0c787370b96 0x1b0c443810b10a5 0x1d942eb813d01c2 0x172c02c89010086) (w 0x31c370818f0e6e 0x128c3e140c78e9e 0x1d9435182a50e9e 0x63c39b85cb0086))))) (q (q (q (q (w 0x16606380590f82 0x28fa063c06f0795 0x39c44f4105848a 0x8a607789a0831f) (w 0x16e42db850514e5 0x93e03583b88463 0x16ea129c20f0d05 0x20d45f84259834a)) (q (w 0x2c0794287855e 0x14142af42a9800a 0x27c40ec837085cb 0x1c279892683b3) (w 0xd6e2978810866b 0x34a0cec19d0769 0x14dc069436f80b2 0x16428c874e876b))) (q (q (w 0xf060db874e8777 0x10a1e8c53f01a5 0x2c5d843d591fe 0xf8e17c88b887b7) (w 0xf8a1c7c39d071d 0x1f40ab43e38a72 0xee21f9cbeb07e3 0x3bc41543f787b2)) (q (w 0x10e62ed86b28803 0x139a226c451011d 0xfa40ec444f8312 0x11960db873c83b3) (w 0x10fa23fc5cd1075 0x230c4e84481819e 0x272c2b544a389f6 0x11f454b86a689a7)))) (q (q (q (w 0xce425344ed88a2 0x2a4276826689df 0x17a41ab846b06e6 0x13ce1c4892489db) (w 0x1c6a27fc5e90dce 0x22ec11785b502ca 0x24dc27d81d906e2 0x11ac09c84ff1356)) (q (w 0x17a449283ef08f2 0x13b438c83570dce 0x99c20286aa83b3 0x11ac1b984510152) (w 0xdcc5dc83570bd2 0x2a842f481d908d6 0x7662f483570dce 0x44c1cf85bf1675))) (q (q (w 0x27644c8870e86e3 0x230c13384fb0ec2 0x11d423c84510152 0x1b9c2f4846b06e6) (w 0x7660ec85e506ae 0x17a43738a4f11f9 0x127a276c35703b2 0x14144d5826706fa)) (q (w 0x23f42448a5109da 0xd5c05486e707d2 0x127e1b981d90bd2 0x35c20681370e31) (w 0x17943a940d181a2 0x34421f440d8e7a 0x101444d86b281a3 0x13b62f483570152)))))) (q (q (q (q (q (w 0x13b42f2889b0d8d 0xd5c0548267080a 0x12cc244840d0bd2 0x342276c37303b2) (w 0x294c53840d18b96 0x76437384b309da 0x1962276c5e906ae 0x1c3c1b984a5894a)) (q (w 0x13fe03083cf093e 0x134a2a5c1eb0031 0x13fc269c9d10ae6 0x7642f480a90b96) (w 0xd5c27683f5093e 0x13fc202826689ff 0xdcc2f483570152 0x13fc27d84a489ff))) (q (q (w 0x1c3c1b985e900c2 0xd5c27683cf093e 0x13fe46d8674894b 0x15fc5d98a93161d) (w 0x16e462685b70aaa 0x24302454d8bbe 0x15de5498009801a 0x15dc00c80690771)) (q (w 0xf4c2ef854d055e 0x1c3c2e885cd01a2 0x1b9c49183cf093e 0x76425284ed07f6) (w 0x2a41b98267080a 0x134a034c5e906ae 0x1a41a0865909f6 0x2a42e58267080a)))) (q (q (q (w 0x1c3c1b981d90bd2 0xd5c27683f5093e 0x6f40d181fa80d3 0x62068cae91652) (w 0xf4c16180d11722 0x174409b81350942 0x8c4144840f0cb2 0x10342d9855512ca)) (q (w 0xfbc49189e7084e 0x1a40548a5307d2 0xd5c2f486e703b2 0x1ebc120896c81a3) (w 0x2d640d78371059e 0xd1424387cb06fa 0x1c6408989e9067a 0x2654274840d01a2))) (q (q (w 0xffc21382670b66 0x17342e5865913ce 0x76403480a914a6 0xfec27f83cf0bd2) (w 0x248c20c83e90e1e 0x27a2068c6e706ae 0x3b413541a38b9a 0x3fc19c81a30e32)) (q (w 0x31342bf844b088e 0x1a406889d1078e 0x248c1e785e903b2 0x1c3c1fd84ff0dce) (w 0x62068c35707d2 0xb0c5d78161159e 0x173415f80e507a6 0x141c27486590ba2))))) (q (q (q (q (w 0x1c7419c87eb149e 0x294c3738a510fb2 0x109422580ff06ae 0x344259842f0b6e) (w 0x99e0ec85e900d2 0xf24052803f03b9 0x20ac2f28828807f 0x12cc52887d90fd6)) (q (w 0x7641ab86e714a6 0x29606880690bd2 0x141c0c782af00b6 0x1f6438e81a9149e) (w 0x3fc133814914a2 0x10bc2db84250896 0x1b9c0688a950966 0x17a40ec806914a6))) (q (q (w 0x88c17f405b86ae 0x5a45ef801900be 0x16c1e982c3175e 0x3fc0d482670292) (w 0x1094217844b0b6e 0x2a542e885cd0662 0x293c28384e90cb2 0x29443ec871d0672)) (q (w 0x17a40348a530dce 0x76406884b306ae 0x22ec042814880b7 0x17e04f8169057a) (w 0x3c09b8217010d 0x17e04f805f0586 0x8bc04280db0291 0x16dc2c1826502d2)))) (q (q (q (w 0xafc0a440db813e 0x29406d805f0572 0x29bc1e4809f005e 0x2a5402d84df066e) (w 0x141c52887d90fd6 0x1b9c06884b3149e 0x17a40ec806914a6 0x3fc52c402f86ae)) (q (w 0x524117844b02d2 0x2c03d807d082a 0x29bc1e4809f005e 0x141c02d833709be) (w 0x2a545288a4f0fb2 0x1a452980d10966 0xd5c2f486e703b2 0x16e06b88f6805f))) (w 0x17e1f388e31181 0x34c5071505 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,15089733908562725388294),(4,8412526041763293757582),(6,1026919682631073931),(7,1026919682631073939),(8,810742502202146832),(12,11677450286),(23,1572993),(24,128103306305670),(31,586846450401634976841080094856),(33,136352395354240),(36,824254950485975175),(37,136905372475521),(44,974962),(45,35667554839643913395298335),(46,4612231018861204095026),(47,75264524664629064877375695),(49,2951834862553510510599),(52,1121528812326559913),(64,932332544376094855),(70,927837191354318991),(71,517963990832963654),(72,75264487744119319828267208),(80,8486331036855090684078),(83,131956831281210),(84,136905371951218),(94,3813548622129587326688620836003866),(99,936862535235281035),(105,70376663924798),(106,33853944717761840547381292),(110,74960485190077466081837190),(126,1115157053278122909712430984547846095248736273),(130,968375087236817043),(135,86871888060443),(138,10604478619),(139,125358554357967),(148,972894081704886427),(169,114363102126219),(170,94018043199622),(171,98416089710726),(172,8523368657784717525126),(173,14905419600110310195234),(174,5050916748232006472816148891484312),(175,95117554827398),(176,99515601338502),(183,23757373539),(186,2089335797133173826439968242941962),(190,1080943079298834479),(191,1121515066753458342),(192,9150449851754151936057),(193,1121523315976298665),(197,1040455773166362759),(199,972895731307700371),(200,16644964481),(201,1035927981128999046),(202,932356186829086879),(206,297137347494716231541116469282),(209,4759620302422661128209),(211,576949579437753854169768378502),(214,9187559539074716328116),(218,1342097980676988938),(219,516155),(223,75264192533107112520720444),(226,10671243328),(231,127006881964198),(233,1117024664419237999),(239,96768768483467),(241,37783285704421861342175263),(248,71335109796399563205386415),(250,69822255308784818331197457),(269,7650943024),(276,972895730905047175),(280,75264524628593670587252920),(289,98967590600794),(291,12416606359),(292,12081062034),(295,4058644027621698297887),(296,69822218167598691608150076),(297,648581026087968817),(300,100617193644201),(302,103916131229862),(310,517946396499173414),(314,62266173752288553118916752),(315,2535600817613557697243831549624385),(316,4243142982560129671193),(318,10603716638),(321,127008761110697),(323,9187564043223428407462),(327,123617129618052973334986786),(331,35665599322617222682320918),(332,7895918111459421577231),(340,963857191877664907),(349,9187559518733214253185),(351,38219929815440751218275198667677163679),(352,1121523864994062489),(356,32989308665898),(357,14362787926),(358,4280162600086766542898),(359,32438948806682),(370,1121528812326690992),(375,132504104452159),(378,1080969473349263407),(382,37783322706010693469200413),(384,8855473082262470590575),(385,2596440601252749426262078562451478),(390,4722659249834531618863),(395,1085473625350676636),(396,1080962878159519873),(400,495439394216599566),(403,23757471843),(404,14794739153262386675778),(410,69521167655635012883234963),(419,14462706763836066160646),(420,12027736550504451858438),(423,1040456873080971421),(425,972895730904850567),(429,1121528813869990061),(439,70376395489342),(444,1121514516997619865),(449,12175256455500821782538),(450,1486230763086635018),(451,1486237360156401674),(453,1026942225639727261),(455,114912589373578),(463,414381199000559647),(464,4759656335617726603289),(465,74962293182703810289180872),(466,9187564043224099455151),(467,126457662636143),(468,648586521364127759),(469,2332724720236450689190755142156294),(470,4612203982418153283610),(474,576525631073411134),(475,495439944778072078),(476,495439944778039310),(477,8590868590),(478,8523368657784717566090),(480,933951),(481,74962293209726508034818248),(483,1121528813870317779),(488,576525628791570479),(490,1044953873759264896),(493,96768768565387),(497,64878769872943),(499,1121528814205788361),(504,7637758287066120183942),(505,62568515887658852229988495),(507,4169459600052776476686),(508,8855410051111422836880),(510,1080981022718935184),(512,64986847178252377344000064),(517,1080990368299081867),(521,1040450275608494287),(526,921064870356481043704182112306),(527,1080962878159519856),(529,33853944681719847509622818),(539,101167352037523),(540,475416127804754978517230813215),(541,531473140380483606),(542,8855473063568490938479),(543,531472590289027094),(548,1040449725382910157),(550,977344347165614150),(551,1040455772025577647),(553,122408203798455938494070850),(555,2271889873848535090615370251567138),(559,4722929496600848326685),(562,12885426239),(564,1121522214183026840),(568,1026940026482163865),(571,125358889861273),(573,119309226336310),(575,4759768921210364354577),(576,4353823459647710027801),(577,50583642456090),(578,50583642390554),(579,50033282596890),(589,4612231017210392879133),(593,1121530463808970980),(595,4353827965996116467737),(596,562999986166915101),(597,810742502202212376),(603,136355079839911),(604,414381198463688735),(605,1884387),(608,1121528813668868272),(613,16711983320),(619,7301964598591474088643648282755110),(620,132505111470256),(623,8892357583004528672924),(625,819754099772031030),(631,7342335614476781608985),(632,1349355716067263655911072989139753773855719458),(633,1121521666105139403),(634,13282160193960348950568),(635,13282196222757367775272),(636,563013731270271035),(638,14362869846),(644,1080992019110232232),(645,614091105863399089376826032284),(646,9150666051479267508390),(648,936862535235526815),(652,70376663924795),(661,1639371844329504812),(664,9187564032779745624237),(665,8855473095458623422634),(672,14352071353534037737518),(676,74962293173692212585300175),(677,6419962367698016714766),(691,116010759012502),(695,117658214129692),(699,8892357563210836279438),(700,98410250453018),(701,977399330868134008),(702,463901001410535438),(704,16645005492),(705,16443408564),(718,9150125554641991589935),(721,1438562779418960800669590602711336997122875402),(722,5829873738865894187058),(726,75264635363083714307678358),(727,131957033476281),(728,995365894782615612),(733,101167352111273),(743,8892393607397661745211),(746,132505983885488),(748,1035941176878686272),(749,4612203982418153299997),(750,126457662529626),(751,1121528812863414441),(755,1117019164310954048),(758,14905550244087023403072),(759,14351864145614343323654),(760,8486466158039661658246),(761,14942159955973048975366),(763,15089887040847405711394),(765,3350797),(766,14499591230488700059682),(767,14647165183078376472610),(768,14499591248083033849922),(769,14610325770565971460142),(773,3350827),(775,68723839295536),(776,132506722140365),(778,711649014735487006),(779,2028466291749516073564784185065478),(780,168799994806331341887158093083520920780834),(781,14647165200672710262850),(782,3187015),(783,14942313105852063088706),(785,3318091),(786,544997681681326127),(787,3187019),(789,3318097),(794,4353823445353052389407),(795,1121515068766822581),(796,1035908187906162790),(798,12876277769596593307714),(800,1080944184179867760),(806,72541379050645752696397851),(809,8486150854381987700785),(810,1116972981198831736),(811,64685206127272410331078795),(814,75264487744119320163844296),(815,114363101438023),(816,562999986703556637),(817,1026919683100868776),(818,4612230989720588623897),(819,594280739544959767354428162192),(822,8486430085806295597103),(823,1121521666105155791),(830,571983612963129092403693600828),(838,576496490391207965),(844,7342299581281179262993),(869,960678044181140015910979174434),(884,932325396946477102),(885,136354878759031),(887,80273610948666),(888,132505044336838),(889,927821796849270862),(890,963869287847886934),(892,80273610948698),(893,4722929492202801815581),(897,1022417731398590602),(899,8855301932278463569979),(901,98967590600828),(902,111612242813070),(905,72846340947973834312122568),(906,1121528813937164464),(907,936862535571259531),(909,16443449524),(911,1117024664621359281),(913,86871888248890),(914,8412584591307564245134),(918,16175112400),(996,126457662546031),(998,125359158403281),(999,124806650757288),(1002,131956831797359),(1003,576496490189807633),(1004,8486497688185728516296),(1007,455617246871830257881386967054),(1009,8486470661086043586694),(1010,126457662529594),(1011,16616688715103144019930474951534026758),(1012,9150666051479267893455),(1013,972895730972352647),(1015,8412692695292820635790),(1016,1035947225669755014),(1017,508942496181977135),(1019,927841586246377526),(1020,12214345791),(1021,75264524651099022461124785),(1022,136903627759817),(1023,12886327359),(1024,113812742217870),(1026,968374535870169230),(1027,4722875425365424332817),(1028,7084252354570109820987),(1029,36574359983911165934223398),(1030,74962256293718160435437736),(1031,1121528814205796521),(1032,1121528814205984944),(1033,132506990739663),(1034,8523422700980246069390),(1035,1044962122311065775),(1038,6752224487990373728342),(1039,562985691509022737),(1040,6752183903911110189082),(1042,12215107647),(1044,80273610948732),(1045,864771402066083904),(1046,594245071879327059109264850984),(1047,1040449725382910154),(1048,1026919682631073959),(1049,96768768712846),(1051,8855139787299588309104),(1052,508963937799643153),(1054,35667554709024130031992854),(1055,8412526040113757872262),(1056,1040432131183337622),(1057,1121530462063755417),(1058,16644489335),(1059,8486326530506415587462),(1060,869293696008290350),(1061,932341891634380959),(1062,14315123807345938333762),(1063,8855306449076593066095),(1064,1080977170870689822),(1065,453131393819343980141442719770),(1066,932341340804694166),(1067,136352327721024),(1068,117660630048832),(1069,1085473625686343855),(1070,86870076629022),(1071,64986515114354248252702858),(1072,1121524408642306150),(1073,247603725590029681966163705866),(1074,869292043183980590),(1075,9187528005075795230806),(1076,74960116142588953339854878),(1077,131951596937240),(1078,563016481593212990),(1079,62871780463815627174445190),(1081,11678236735),(1082,1035945575932354699),(1083,125358889951436),(1084,1044962120432017583),(1085,1040432130981970062),(1086,6272586617478516924429),(1087,1035941174596984862),(1089,85766269542459),(1090,1035913683047817277),(1092,105558955417664),(1093,1085463729074946190),(1094,927847083804196911),(1095,927847088032440384),(1096,4722929496051092512797),(1097,8892262983769765953582),(1098,576527280475324478),(1099,463914747386011655),(1100,576496490189815839),(1101,414381199000559645),(1102,4058499894839288782862),(1103,972895731307430035),(1104,1035923583082487942),(1105,9150670557827942449320),(1106,16443138194),(1107,1116978477884440669),(1109,4612231017210325721117),(1110,16711983288),(1111,833229156942012438),(1112,1425454),(1113,4612231017210057261081),(1114,1040445877024596103),(1115,562985691710423069),(1118,116009685147786),(1119,4353954082180724908087),(1121,1121528813937524953),(1122,136127569817955574348880391086603411529738),(1123,927828394320977935),(1124,127007217729702),(1125,977398780709626007),(1126,517963990832963606),(1127,936862532081139847),(1128,4612231018861203963954),(1129,6494042121949904592922),(1130,52896777140706607834316860),(1131,562985691508981786),(1134,1035913684591624253),(1135,1085473625417785500),(1136,9039481125595567841309),(1137,1085492868750647503),(1139,7084261359569871495198),(1140,4353949569234174959671),(1141,2028404386284037923462673126735878),(1142,4353683833214512390169),(1143,36574359754197344811474969),(1144,85770296508509),(1145,103915594293390),(1146,96218677321870),(1148,1040450275608092807),(1149,7600770212879756017714),(1150,132505916866767),(1151,1121523865061171383),(1152,16644751479),(1153,1035927981128999055),(1154,1080959577744744497),(1155,38690090871215907775381529),(1158,4280162589091381600311),(1159,576525628791447583),(1160,562999985160208413),(1162,8597218666330316988586),(1163,136903694032953),(1164,1026940026482188491),(1165,8412683685342639022215),(1166,8412683686994054316182),(1167,4612095891077415034909),(1168,4612203982418153529373),(1169,132506453704913),(1170,136904500256972),(1175,8412683685344585539734),(1178,8596759261228663439377),(1179,936862535503962271),(1180,1085485721589465289),(1181,563016478237351991),(1182,4243016880121228550169),(1183,69520909405721580576882834),(1184,1026942225236975816),(1186,136904768684244),(1190,1010189298486272970121208676377),(1191,1103452285839310908),(1193,4722875446807444717585),(1194,127558852329543),(1196,62265509583885121565974578),(1197,1026919682631098536),(1198,10470252679),(1199,1080950782457413659),(1200,119310837670039),(1201,576496490391142429),(1203,4611978784842115702810),(1204,65591568229887283272237190),(1206,2028466290842674116885172300431366),(1208,136903627784342),(1209,544971293200973880),(1210,4464643520833666670617),(1212,819690870403457078),(1215,596749967542816792195078012953),(1216,1040449725517127830),(1217,62871780463815627778539664),(1218,114363102093451),(1219,1121523863517585588),(1220,4464630029828476837910),(1221,1085494518957400233),(1222,118211392749703),(1223,101167351849095),(1224,4243215057748501389391),(1225,106114683740217),(1229,1121523862846480534),(1230,118761685926023),(1231,4612095881731566354463),(1233,932356183674699911),(1234,132505044336775),(1238,109413756493959),(1239,75264635363109006095343816),(1240,136903963369680),(1242,8486331036855090659496),(1245,12886392895),(1246,136904701386921),(1248,824256049930616982),(1251,1040455771153162409),(1254,1040455772629557383),(1255,409860555399315487),(1256,1121530463808970968),(1257,8486466158589753491531),(1258,9187455916698049331334),(1259,1035945575999725773),(1260,8486529212283407163592),(1263,9187559539074112323751),(1264,1121496924475826311),(1266,544999334170386520),(1267,9187514494833246453960),(1268,4058644027621698166801),(1271,1040450275608510671),(1272,1121528814205984976),(1274,106113475526672),(1275,576496490122706969),(1276,1121530462130938039),(1277,96218408804491),(1278,4353683833214512390166),(1279,7637740263871517638790),(1281,1044962122311327951),(1282,927840490828922958),(1285,1022381994384711730),(1286,932356186829086859),(1287,1103507267864068296),(1288,130306088231054),(1291,132505111232685),(1292,1116992773347090489),(1295,4612231017210325770269),(1296,13060826292721785028658),(1298,4722897969753384009759),(1300,47757182105795060981547037),(1302,132506990485703),(1304,972895730301067417),(1307,833236304170303548),(1308,1040450275608289415),(1309,7637780809464249835658),(1310,1121502422705299632),(1311,968375087236792467),(1312,1116991675178483832),(1314,100616455241874),(1315,127005875232903),(1316,391843957598208031),(1317,1121521666105204940),(1319,1121523865866707160),(1320,9187564043226448634072),(1321,136905372664009),(1322,8486479672687237652682),(1325,9187518998982964994201),(1326,828762947891413043),(1328,824252750724522122),(1331,1121523315305275561),(1332,7084346957107501006992),(1333,563016478237376565),(1334,1121515068766748853),(1335,136903627743435),(1336,125359158263965),(1338,30226244894692669982834698),(1339,9187564044322335940742),(1340,118761685901513),(1341,1026942225639629000),(1342,1040432681274720431),(1343,9187564043225576104141),(1344,114363102503110),(1346,113812742193227),(1347,38690238458686994794741848),(1348,1044962121035997319),(1349,14564352146),(1352,132505044336782),(1354,1026939476256555165),(1356,8486322025257252274310),(1357,896312544523829383),(1358,118209916428351),(1359,1085463728604979342),(1362,132505111232683),(1371,9187559539074112315559),(1372,85770296336442),(1374,576496490458308633),(1376,490925348692049965),(1378,98416425255046),(1379,563012080190840849),(1380,1040432681274695830),(1381,788210208669253766),(1384,98967590600818),(1385,8523413684433464967302),(1386,96218408640561),(1389,1040455773166624934),(1390,69823804979453883109982342),(1391,8486326528305781686406),(1392,15369437304),(1393,125908511481958),(1394,136904768422068),(1395,1044962121573064870),(1397,797207511177895995),(1399,824241204979949703),(1400,8486326528305781686415),(1401,127008760782983),(1402,972895729025728659),(1404,68915892971992665942253714),(1406,828762947891486858),(1408,1121528813870399654),(1409,517946396499173398),(1410,277328795044833386145847509058),(1411,4722659250934311673873),(1412,98967590600762),(1413,87421577478282),(1414,8412683685344585105555),(1415,8412526042313250930856),(1416,968374537145409671),(1418,16711983319),(1419,819754099772031039),(1422,12214329375),(1423,9187577558973266985127),(1424,810742502202261534),(1425,8523364137141049614495),(1426,864790096045736000),(1427,7084337941660231131200),(1429,4353954082180725170263),(1430,11678244927),(1431,1121521114201645228),(1433,8523413693231168536710),(1434,101716571013289),(1435,96218878623886),(1437,32989308600346),(1438,1117025214175510701),(1440,51133398073373),(1443,569517103203394519795109904472),(1445,136123913954110099019494177768791812939782),(1446,85765866643483),(1448,6752296548333794738314),(1449,14832705692),(1450,65289927304997658451706002),(1452,129757808771242),(1454,4722875446807511826479),(1455,1085492869287575764),(1456,4353949569234779168818),(1457,7637780809464317075622),(1458,1103507267193020623),(1460,113813010899089),(1461,1121502422369714342),(1464,16443400371),(1465,9187451444437322227862),(1466,4058499894839288782865),(1467,1080981022584717456),(1469,517963990765748250),(1470,70428415436174596618125454),(1471,8597218685024632193230),(1472,75264635363083714307678375),(1473,96768768655499),(1474,86869539741726),(1475,12081062039),(1476,101167352152230),(1477,562982392370028573),(1481,62126769504303),(1482,824254949143756935),(1484,8855202846491604951089),(1485,4169428079254035374094),(1486,111612175630478),(1487,128106460790951),(1488,869298094457921712),(1489,15436529783),(1490,9187577552374452461751),(1493,62871780211568413543907354),(1494,963853886832238615),(1495,4058752127206894788655),(1497,8486331036855224877224),(1498,8486353555403318870184),(1499,16175112368),(1501,96768768712870),(1502,72540272106374352739983389),(1503,614091105974070521880817033383),(1504,711654509138894875),(1506,963857191876902935),(1507,130303940485286),(1508,936862533691826311),(1509,14832705729),(1511,4058549434985549742094),(1512,1035926881885814886),(1513,33249260316405857410867214),(1514,4464630029828476887065),(1516,4058639521273291726862),(1517,35666521691353802938302495),(1518,32989308665882),(1521,75264524646616316574703799),(1522,1121528813870096557),(1523,4722659247634904244241),(1524,10603733055),(1525,932341341542989959),(1526,97315168198715),(1528,1121530463808970936),(1529,136905573728409),(1530,68723839295544),(1532,1035913683047768091),(1533,126457662529583),(1534,562985691710447672),(1535,517946946456313882),(1536,94012271190042),(1537,1085473625216540847),(1539,1026941675816779983),(1540,4722875425365692997649),(1541,136905573728361),(1542,563012080190840879),(1543,101713214709819),(1545,125908444364911),(1546,4612203964823819771933),(1548,7895855044022208176175),(1550,132506722099376),(1551,103907808657434),(1553,1040432681274704047),(1554,9187564043226448404663),(1555,74960116241692341310070841),(1558,788225053955334286),(1560,4219048243263650201884672379043865),(1561,824254950418817166),(1562,4243161012903638130719),(1563,4464503914743112024095),(1564,131955220668463),(1565,9150404794861318774800),(1566,828762946549137542),(1568,6936682921528617173085),(1570,1080925485300686875),(1571,1080949679992332315),(1572,16644882551),(1573,455617248347785962607578832910),(1574,1121528813870317752),(1575,963870381855465495),(1576,292187399250492547794767044630),(1579,136353267245134),(1581,977344347165614102),(1584,15436791927),(1585,103916198355110),(1586,7084067686645966045206),(1587,1026919682966642856),(1589,100066162303006),(1590,126456051982451),(1591,1080963428250927248),(1592,8855364976073895190575),(1593,106115557130412),(1594,6789212565475876470904),(1595,131956832059503),(1596,684613671666475032),(1597,8321753115),(1598,1022435325195247754),(1601,1116971880411979792),(1603,1121523863517585558),(1604,1117024656970113136),(1605,136355548946544),(1606,1080990362393010288),(1608,1040450275608486038),(1609,69520355917831526730317998),(1610,806213056735731741),(1611,31887917817883),(1614,9187564043225643098295),(1615,616568195125877223662843969680),(1617,9187559539074112348340),(1620,1080990368768385136)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2396633 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x125a052c37d16f5 0x16e2068c4590c7a 0x72459d406980d2 0x28640c040db839a) (w 0x10ec30b83b68303 0x172c0d183430676 0x20aa0d4c0670b9a 0xd040d140b18162)) (q (w 0x76608984868393 0x34a0eecbe908c9 0x3a45224265805e 0x6e44ad4267800e) (w 0xb0e2f1878084d7 0x34a17fc1b91859 0x232c2dc435798c2 0x240c0fb4371850a))) (q (q (w 0x14d4069437383f2 0x66e0cd845687a7 0x34a1fac29512e5 0x2174371440d8a7a) (w 0x115e0db8726881f 0x9921c1c3910705 0x14ec06942658612 0x82c10686ca892f)) (q (w 0x1e6224fc311061e 0x129624484a1890a 0x1e62269c13b005d 0x1b7c244874d0972) (w 0x24643c544ed86fa 0x13b425984510742 0x1dec1e483cb0672 0x51434086a100ce)))) (q (q (q (w 0x1e9426986df028e 0xe86030802f079e 0x3240b885a309a9 0x17342e5828104fe) (w 0x30c20d812289db 0xa40cc80968837 0xbb4061882d01fa 0x1db4093812305d6)) (q (w 0x1e62175c7a30dfa 0x1b7c08484a10926 0xbc0a086c10276 0xd8425341098f7e) (w 0x115407c42ed86ce 0x12542504361819e 0xd9e01781410d82 0x12963c584a51361))) (q (q (w 0x1e62253c191079e 0x33c07c84350cc2 0x48c2df8120886b 0x17bc05f8435012a) (w 0xf745ec84a70686 0x1db4300884d0c62 0x1a042e687a30dfa 0x1a840a086c1028e)) (q (w 0x1b7c1d08109028a 0x1efc1b3802f0276 0xf3c17684a4812b 0x2541cb84a08213) (w 0x4ec36f85cb0212 0x64401781450d42 0x9c0618360812b 0x18bc31985ef0c36))))) (q (q (q (q (w 0x1b7c62380948213 0x25601781410276 0xbc0a0813b12bd 0x12cc5e5802e8243) (w 0xd860c88479079e 0xd9e4d8846b0fb1 0x33c21f8405070d 0xec43dd83670f16)) (q (w 0x1a842e583cf075e 0x2541c88191028a 0xd84017813b0dbe 0x17b4203866086c3) (w 0xbb41ee862b0212 0x42601783090b96 0x2541c883610709 0x1dec417878a86c3))) (q (q (w 0xe161e783d705da 0xe0c41781090f15 0x1e8c37e876d0ef6 0x1b040a38681079e) (w 0x166c0a286a10282 0x2541c8837d0322 0xd84017813b0dbe 0x1e2c20287ba8213)) (q (w 0x1e2c067843f0f32 0x20b21c1c6df0b96 0x3e402981970182 0x18ec23082eb118a) (w 0x32c01380150652 0x120c3dd83ab0806 0x26c424487990f7e 0x4241d883830866)))) (q (q (q (w 0x1bf43b68361070a 0x1a042e583cf0f46 0x1a840a086c1028e 0xdf40c8859b028a) (w 0xe8409080950722 0x32e017813b0dbe 0x125409282e10e99 0xe1407cc61b0186)) (q (w 0x1a042e587a30eda 0x1a840a086c1028e 0x2541c8837d028a 0x18a409d86df0242) (w 0x6442cd86230bda 0x3e2084c02f0612 0x1b043d1876d07ae 0x26c4235865c81f3))) (q (q (w 0xf741af82ed0f16 0x17b4317810901f2 0x1e9431486230c4e 0x1a0418485cb079e) (w 0x5143508141028e 0x2541c881910b36 0xbc09d86df0242 0x2c141af865c81f3)) (q (w 0x11ac24481230186 0x1e943d1876d1362 0xe440c881450d42 0x50436080510242) (w 0xf3c07c80cb0d02 0x30e04a802f028e 0x2c1420d84550875 0x30c3c580cf05da)))))) (q (q (q (q (q (w 0x1a842e587a30eda 0x48404a8391028a 0x32c028813b0dbe 0x1a040a086c101f2) (w 0x1e62061c02f028e 0x25406181098702 0x1202061c0f90196 0x106c1e2878b0672)) (q (w 0x4243bd8b05105e 0x32c02880c3070a 0xdf41c8812101f2 0x1a0436086a1012a) (w 0x51c0a081450dbe 0x1db42e5802f0276 0xb204ac3cf0f46 0x68404e80170206))) (q (q (w 0x16e41bd84e50796 0x5e23c8501069a 0x8ca016caf310f5 0x2765c181fd00da) (w 0x30e07380ef0c81 0x32e3a882950e79 0x3e63cc81130e99 0x2df2081c5e307a5)) (q (w 0x4260428985008e 0x28ec084880510e9 0x4260b28085055e 0x1422090c58d00b1) (w 0x328c2da816506ee 0x17e296805e8247 0x1f02092c0d7087d 0x178c2f087bb0152)))) (q (q (q (w 0xbae0c487368343 0xe3a176c29311d9 0xab41214329808a 0x2fcc0794243856a) (w 0x85c331434d88d6 0xdee2c7805886c3 0x31943ac438181a6 0xd342db43838eca)) (q (w 0x34c17c8464869b 0xe1625883ca85f3 0x105217cc02f05f1 0x11ac2db4387884e) (w 0x2a2c1c385b6871f 0xe5e221835c870f 0x1d121d0c8c71139 0x4ec23243b1836e))) (q (q (w 0xbde22b827d05ee 0x12ca203cb2d04f9 0x2d4432b8b5306da 0x106e288808501da) (w 0x106c42a81070909 0xec449b837d023a 0x21d40de887a8763 0x106e04280ed16a2)) (q (w 0x10d64fd81890815 0x2e4056894f0861 0x1d2408b84350232 0x106c42a84b1095e) (w 0xec41f485d1036e 0x474203827d05ee 0x6dc55c846505d2 0x4ec13e40ad823a))))) (q (q (q (q (w 0x2b409a86b085ef 0x2b617b827d036e 0x1d4a052c0a50be1 0x1fba056c0ad036e) (w 0xf542da87f1085a 0x1445680850212 0x42602182b31476 0x2b60db80ad0e81)) (q (w 0x40608089690709 0xf5404887fd034d 0x840c481f30202 0x2dac02142f78086) (w 0x2b409681dd0ba2 0x27543378bc88763 0x2d8c0598af902fe 0x6dc3a087490762))) (q (q (w 0x174402182b310e6 0xec6056812d03ba 0x15fc0db874905ed 0x2e041318a3d03de) (w 0x77402182ef0566 0xf52203c8730ba2 0x101c07381a70fe2 0x7bc0c480210796)) (q (w 0x2e041318a3d03e6 0x77402182ef0566 0x15fc08b88730ba2 0xacc5c081b70e92) (w 0xbbc43985d10086 0xec40c48ca303ba 0x1d0417780430566 0x17440ee8873036e)))) (q (q (q (w 0x6dc39380ad025a 0x2b2182c0ad060a 0x96c65143b1963a 0xacc2d68ac90502) (w 0xec443984078086 0x4b40ee82ef060a 0x328a056c5d1015a 0x34a182c2131846)) (q (w 0x10d609083b1815a 0x1dec0c487c90ef2 0x12409789d48887 0x1424273851d10f6) (w 0x96c4b085b506ee 0x22b410c8af902fe 0x10c5b580b30566 0xddc631831e86ef))) (q (q (w 0x101c02182b30886 0x2e041318ca286ef 0xacc611831f18c6 0x3b408444438086) (w 0xf543f887ee8213 0x10c15988ad034e 0x118451f82f688c3 0x7cc651857f0212)) (q (w 0x9ec0c48b8103de 0x10c15988ad0042 0x8c09d81008213 0x6c1f84101870a) (w 0x2e24059817f0202 0x10c159810916d6 0x40620383770886 0x4261e6839d0795))))))) (q (q (q (q (q (q (w 0x27e42da84dd0709 0x1b5a17bc0430566 0xa661c08299113a 0xa6429c8837109d) (w 0x109c09d814113de 0x140426e8109066e 0xbdc2b9871b07aa 0x2840cf883f044a)) (q (w 0x10c15988ad03fe 0x9ec01081710032 0x1d345de87be844b 0xa621bbc5390d82) (w 0x219c09d81471832 0x27bc1bb80d306f6 0x15cc0848337084e 0xf544fc850109ba))) (q (q (w 0x13340b88019115a 0x10c159831f05e2 0x11d42c182f68213 0x840c2883f0212) (w 0x10c1598225115a 0x26d40b18c728213 0x89418f8109030b 0x42613d80430566)) (q (w 0x51c0218c9f05ed 0x8408481651142 0xacc0c28c928213 0x2d944f7418584f6) (w 0x27541a682a9105e 0x21c0058045028a 0x8415988ad025e 0x2c7c1318184844b)))) (q (q (q (w 0x9ec15982251926 0x4260218109028e 0x11d44c780230fdd 0x61645289f9069a) (w 0x2cc15988ad0276 0x426084804316d6 0x10c15988ad0309 0x2dd436741858166)) (q (w 0x11ac5b942f18ce6 0x14e417842f78086 0x620bec74d02fa 0xc7a14cc1710532) (w 0xa640ff864d183e 0x5f44fc857306ee 0x6443781410962 0x63417b823502e2))) (q (q (w 0xa0455b8c8709ba 0x10c1598109050a 0x2e22084c1470276 0x4ec46381eb02e2) (w 0x31c461c80430566 0x2b408080190212 0x4ec168895882fb 0x1d04159831f0282)) (q (w 0xa64637817c8533 0x4040848043046a 0xe8436a417d815a 0x5f45b581710276) (w 0x42461c804318e2 0x51c05681010032 0x426161877a8203 0xc7a0bec13b13a9))))) (q (q (q (q (w 0x58c0b2819f18e6 0x5945c442998562 0x402161c2b10532 0x137454242f18322) (w 0x1e6457284930972 0x2dac4da8281044a 0x1efc1598b8b046a 0x4ec36086df060a)) (q (w 0x1d3415981690282 0xd741b688fe844b 0x7cc1e580c3034e 0x28f408b840b03de) (w 0x96c131857f0502 0x22b45c08189030e 0x32545b541ef8566 0x19bc26e898285ef))) (q (q (w 0x327c4fc85b5163e 0x22b436f82f703de 0x50436087bf0566 0x1d34112841f0276) (w 0xbc416181470ef6 0x13a427988fe83df 0xf2c1e4833909aa 0x15fc51e811703e6)) (q (w 0x22b40b88b1f04c6 0x48a112c7b90566 0x8945b5817f04b6 0xacc2e685cb035a) (w 0x19bc5e4817c8247 0x2dac42480b302fe 0x48c0c48ac91846 0x48e15988ad03c2)))) (q (q (q (w 0x318c5c48c6f1479 0x1b9403281eb02e2 0x48c00c82090276 0x7bc2f181090d0e) (w 0x17340a382f10566 0xf2a080c0ad0202 0x48e133812f072e 0x29020d6c04b0201)) (q (w 0x9fc155831d142e 0x1d443628b8b046a 0x4ec20781410bc2 0x1c2c12e8ba083df) (w 0x1ee2112c55d0a5e 0xe7c209840902ea 0x1e442a48489095a 0x6cc064824b1312))) (q (q (w 0x7ac1428b890362 0x8940ff831d179e 0x1f141f4872d0f3e 0x1f0c3a987af0ee2) (w 0x1a1c03281450d4e 0x4ec20781ef028e 0x1c2a0bac3e90b9a 0x5d20f7ca410bc2)) (q (w 0x5d608080ad035a 0x28f42aa81230309 0x16d42828b8704ba 0x2cc4528bf113f2) (w 0x10c1598b6b050a 0x24fa091c10102ea 0x96c4cd8bf10aaa 0x5d6159827b048a)))))) (q (q (q (q (q (w 0x2c07180871421 0x15fc47189f102fa 0x2840108c9d17e2 0x22b411681750502) (w 0x2fc44da41758566 0x5d451e825704c6 0x2f9441f41758566 0x61614089b50042)) (q (w 0x61463a8be51769 0xacc456859b147a 0x6141138830830b 0x5d60ba82b3115a) (w 0x155c0f580611421 0x8b409d8983096e 0x17340b8801903fe 0x6160ba804307d2))) (q (q (w 0x157425b85150789 0x5d41f48185183a 0x40405680190246 0x5d60d087c28247) (w 0x4040918141062d 0x61602a861e8247 0x68602185e10efd 0x23ec11a8c251369)) (q (w 0xacc0a0813b062e 0x1ddc08087810342 0x12c426c41238246 0x2edc13189f9174a) (w 0x10c0918221147a 0x1145ac41ad8202 0x76c0e888f30112 0xbdc0c381ad161e)))) (q (q (q (w 0x4ec35b83170daa 0x308c0a387810282 0x2edc02182b3147a 0x1d0408081230442) (w 0x12c0d08780835b 0x285a0d0c1ad0202 0xaac1588b0f07d2 0x142a0d6c221176e)) (q (w 0x30745db852d174a 0x2c3c13183e90aba 0x5042ae81db062e 0x6b442d8c2307d2) (w 0x48c1108bb70342 0x2f543c841018202 0x686283855e8247 0x772063c0c710dd))) (q (q (w 0xcc430841ad85de 0x8b6231857a844b 0x5a025c04b005d 0xcbc260401787ca) (w 0x93e29f824e84b7 0xfda158c2bb005d 0x14f45d742bb8a6e 0xbbe29a880a8587)) (q (w 0xf0a178c58511a1 0x132c52743058e5a 0x7a618381e8865f 0x15220f6c30703d9) (w 0xcac1d1430787d2 0xdb62f588068657 0x218a1bbc58f01a5 0x6dc1324385829a))))) (q (q (q (q (w 0x66e25f819a84cb 0x31a1cbc593092d 0x17ac12840c7800a 0x246265809084a3) (w 0x19f21cec1b710a5 0x136c29143a1836e 0x1145ac85590747 0x6e40fb852f1116)) (q (w 0xbc18843c3842e 0xbee17d83d58612 0xbba158c2b10321 0xccc19542ef8b0e) (w 0xcce07383348657 0xbea15fca79057d 0x13ec38a433583fe 0xfc647386cc87cb))) (q (q (w 0xfde09d840f0085 0x48e3e281230d4d 0x1d44203c405073d 0x48c2f0878f114e) (w 0x1e742f0879e8813 0x1ac41980188887 0x167c07e406b80c2 0x1f1435386c70d0e)) (q (w 0x16f40a782890192 0x15c45c48a450986 0x120c25a84db0ad6 0xc841be837f0a46) (w 0xffc3918bc103b2 0x3140af84310376 0x28e44918419031e 0x12c4257806b0812)))) (q (q (q (w 0x15640ba85810aba 0x704113852f167a 0x514080816902d6 0xfdc0a381410276) (w 0x6442e885cd0b96 0x187a035c0430886 0x612062c491091a 0x31424181270806)) (q (w 0x17cc0138015067e 0x6cc2d2815b0482 0x1a1c63d87530406 0x1dc43d786a70d8e) (w 0x121200ac1c3029a 0x1954086812710fa 0x542f086c5114e 0x22740f6808d035e))) (q (q (w 0x110c2e683af03c2 0x15942e44015822a 0x229c3a88b8b0cc2 0x13c207ec5e10d8a) (w 0x100c2b48055038e 0xeda0a6c483024e 0xf3c19e834512da 0x124424684b309da)) (q (w 0x1694120814d0912 0x31ec3a987b91676 0x1f1435386c70d0e 0x3f43b887090f5e) (w 0x7e4044803310ee 0x308c292852d0a2e 0x3bc00a8019177e 0x97414081710192)))))))) (q (q (q (q (q (q (q (w 0xebc5d082d104ae 0x51c09d81450202 0x17442e685cb07ee 0x414125816d0886) (w 0x50418b81ef0556 0x56021819100d6 0xf5c01480c502b5 0x31608f8099012e)) (q (w 0x25c1eb80130755 0xdf4026804f0132 0x169441480c5090a 0x9fc142823501de) (w 0x6bc0d881eb02e2 0x1a1c63d875303d2 0x1c243d786a70d8e 0x17341fb81450ee2))) (q (q (w 0x41412581150886 0x50418b81ef0556 0x174400c81ff00d6 0x10c0c88221011a) (w 0x4ec08083af028e 0x1d443ef8b8a8027 0x6400985e10d8a 0x17341fb81ff0442)) (q (w 0xc5c0f782ab0ba2 0x1ac02181410322 0x4e0218175002a 0x5634385e10d09) (w 0x1b143c785db02e9 0x4c22181410bc2 0x51c021801500ce 0x5d2026c3f70202)))) (q (q (q (w 0x19c009804d0246 0x4040218443002a 0x4e1fb8147028a 0x563a885e10ea5) (w 0x722021cb4d192d 0x51c372868707b2 0x1362f181010276 0x187c153845501f5)) (q (w 0x17f40ad80bf0c26 0x13e02980550fce 0x2b8463a883104fd 0x14e00982b30b36) (w 0x934001894d01f5 0x42c16d8bdd0476 0x13c3a980c1019e 0x264014805500a2))) (q (q (w 0x68c1a1833b0136 0x1a1c06783d903ea 0x4ec0a386a70dca 0x1c243d787b9028a) (w 0xc24134804d0ee2 0x4c159859b0202 0xfe2001c5e30ba2 0x11ac1ec89e90672)) (q (w 0x51c3c886e50d0e 0x4c08083af0276 0xe00185e30b9a 0x4ec0a383a90dc9) (w 0xe00185e30202 0xc09d8c450dbd 0x1e2c0d48798809b 0x4c080845108d6))))) (q (q (q (q (w 0x4ec36f86fd0f46 0x13e06481470d02 0x26c04c88971695 0x62412081ff0f66) (w 0x98c64f8175063e 0x1e8c3b680530496 0xa640a286a10dfa 0xa0417b804f13f2)) (q (w 0x1efc3a68b8b046a 0x51c34080670566 0x254080813b0dbe 0x152a035c0130006) (w 0x17442e681ff0426 0xacc0c489de811b 0xe8c4da40bf8026 0x23451e81db017e))) (q (q (w 0x13c2dc806b02d2 0xa6411a81af0502 0xbdc5c58b3b02e2 0xdf4026874d05c2) (w 0x1b7c3408067076e 0x1efc09d8147012a 0x173400982b30202 0x178c36040038006)) (q (w 0x504363404d8d8e 0x1b02027c5e30006 0xe001804f0282 0x1afc3dc8b8b0db9) (w 0x1e445c586d6809f 0x13e02783970d72 0xebc63b800306ad 0x4c235806b8202)))) (q (q (q (w 0x2ddc1ba8090811b 0xacc2dc8101075e 0x10cc03540958026 0x26c446e85b080d7) (w 0x289205fc7890f72 0x1ac05f81010242 0x2344fc8573012a 0x4c00181470282)) (q (w 0x26c45a98366817f 0xebc05f86d70183 0x504046809500d6 0x404009813b028e) (w 0x11ac04a80c080d7 0x5040a38013011b 0x1d2a04ac101075e 0x6dc33980671736))) (q (q (w 0x1ac13e8101028e 0x2343a140bf8276 0x4c03581b7017e 0x4041d78141028e) (w 0x34c04a8ca880d7 0x31dc035874d036e 0x1ae0018101075e 0x1e62046c37b0f15)) (q (w 0x23423589f911c2 0x624458853f01a6 0x1efc36f82f7036e 0xc08086c10e9a) (w 0x1ac0a0813b0026 0x16e40fa8934811b 0x4c159810108d6 0x256046806b0006)))))) (q (q (q (q (q (w 0x4ec36b80030701 0x254080808d0a6e 0x15bc17b8790817f 0x4c0c480d306f6) (w 0x5c41b884e48183 0x8244a9889d09d2 0x2fc03380c11162 0xc15983af012a)) (q (w 0x14dc03581410026 0x261a033c101011a 0x254c27485b5193e 0x2340fa81470006) (w 0x40403580130566 0xdec2358742812b 0x2cc57c80d302fe 0x62453e8ac91846))) (q (q (w 0x166c5708067012a 0x1ac00180130566 0x19e080808d0a6e 0xd344b081cf0091) (w 0x2cc57c88a502fe 0x62453e8ac91846 0x2b8408083af10e6 0x12600982b30b36)) (q (w 0x34c33d82fd00b1 0x19cc34389f50a6e 0x12403386810cd2 0x4ec001810100d6) (w 0x922001c141028e 0x8c2024c0031806 0x3cc1b389e707de 0x2c024828102fa)))) (q (q (q (w 0x96c611813b0112 0x4041d78221028e 0x514001859b15c2 0x12600982b3131e) (w 0x2b8405087fb17c5 0x88400982b30b36 0x243c36740678006 0x5fc235804f18c2)) (q (w 0x12c080827b050e 0x89c02981410026 0x6b411080190456 0x19c11a80030276) (w 0x6429f88c71896 0x4041d781ff0442 0x6b400982b3028e 0x222a027c0030276))) (q (q (w 0x28f40e880030092 0x2eca033c013009e 0xbcc03382b311be 0x4c51e82570282) (w 0xbcc5f28003009e 0x28f40a0800304ae 0x157a035c013009e 0x13c00188ff0962)) (q (w 0x12c4552408d8026 0x12413181f913f2 0x2342838a7700a6 0x840278a3d0006) (w 0xacc035828104fe 0x19c4da40218026 0x1ac1f2802102c6 0x4c1598003009e))))) (q (q (q (q (w 0x4e1948b588007 0x860ee80031049 0x12634982a50ea1 0x1d02027c58b01a5) (w 0x14e36a87750226 0x2702033c1b906e5 0x10408d406b833e 0x1c0058088811b)) (q (w 0x2861f886e2812b 0x1ef2059c0cb0e4d 0x2fe39a8763052a 0x30639385950e95) (w 0x19aa062c9110d51 0x32e36886df041e 0x1d4a079ca370b6d 0x3ee44186b105d2))) (q (q (w 0x23601e808d0255 0xd8207ecc310d4d 0x14ec3db4101843a 0xfcc0fe41158efe) (w 0x62406c8ac5037a 0xd1a08dcac914fa 0x116453a86010002 0x123c24388cd087e)) (q (w 0x6089839f0916 0x230c00b8a0f0965 0x13ec1f482250946 0x15c411a8840802f) (w 0x23a08fc4b50976 0x23e20284870cbe 0x48e3b185350ec1 0x53604288f50ccd)))) (q (q (q (w 0x5340dc806b0465 0x552051c0030146 0x212c0fd83db004a 0x2e408c414d810a) (w 0x14d43dc4119826a 0x3b4051417d8f7e 0x54c1c688751532 0x53408c8005008e)) (q (w 0x11e05c8c77010a 0x11c0ca838d1615 0x11e3ea8c770172 0x1c4a051c8f10f85) (w 0xb2a08cc42b0f9a 0x6820a6c4fd0006 0x14b44074185843a 0x2760de809c832b))) (q (q (w 0xb2401b81c30709 0xa94371403797ba 0x1c5c49c419f8d16 0xbe20d0c34b11c6) (w 0x46452841a38a7a 0x9f4128411989f6 0x1aa400186d105d2 0x46436f86e514e2)) (q (w 0x126c36841a98db6 0x1b8c37286a90006 0x1b6c53881a90dc2 0x20bc20841a98912) (w 0x6b62128941022e 0x1b3a0d8c46b13dd 0x6c436b84051136 0x22ac36741b18d52))))))) (q (q (q (q (q (q (w 0x6c40ddc6e30367 0x1aa436c8489035a 0x1b6c37286e114e2 0x6b442880d2835b) (w 0x178c0d48c6b04fa 0x6ea0d4c6e50dbe 0x1b6437081a90232 0x1b6c53886a90dca)) (q (w 0x1b940d986d88353 0x1b6c3718a710d52 0x12244a741ad8dc2 0x1aa436882e9005e) (w 0x6c636d86e514e2 0x1b520d9c2b917e5 0x29ec36b899114aa 0x1b64228846b0f9a))) (q (q (w 0x1b840d486dd0db6 0x9f40d880f3035a 0x1b44174802f035a 0x1b9453886a90006) (w 0x40c36f40f38db6 0x2ffa0d4c6e504fa 0x1b6436782e11782 0x1b6c53886a90dca)) (q (w 0x3ce07986cd0dc2 0x1a5a0d6c5350ca5 0x2a740ee41b18a76 0x4345e086b08377) (w 0x1d5a086cb4d0e8a 0x25fa0e0c6b705ae 0x264c5ff41c988b6 0x12c02641d19606)))) (q (q (q (w 0x641a8887883b7 0x77629a85390d7e 0x17a047c113011d 0x238c172405f8662) (w 0x172c58341e9866e 0x10343b041eb8bae 0x7be1c68a0c83db 0xb320fac15906a2)) (q (w 0x2162113c575047e 0xebc1d8422b8006 0x20ac03888008477 0x2a7c00c42418006) (w 0x34c3b081230a7a 0x2b41208355004a 0x8ac038802f075e 0x202012c0031056))) (q (q (w 0x44c368807181d2 0x2faa120c003020e 0xc41581870a42 0x6bc2bc873c84af) (w 0xc415818717d6 0xc4d2823284c7 0x87453e81228467 0x34c1318233034a)) (q (w 0x7ec01783af015a 0x61c5f581b90106 0x8ce12b80031056 0x8cc00182410eb5) (w 0x8ce001873d1056 0x2b400c802f03d9 0xf320f6c003075e 0x7b40c683551192))))) (q (q (q (q (w 0x7b400d8aee83db 0x94001882b0466 0x2cac3c240258456 0x130c25e87930f4e) (w 0x8ae60687b883db 0x2a22119c00305f1 0x31f44c6424189f6 0x218212bc9cd000a)) (q (w 0x1d343cc86df03c6 0x2b400c890516ba 0x22131c4e9075e 0x20c5f581b902fe) (w 0x2a242638503031a 0xbc33783eb04c6 0x2a2426384cd0006 0x99c0028007004a))) (q (q (w 0x95c0a6837b031a 0x522120c3cf0482 0x2a540d9c42f0366 0x22d419b89250966) (w 0x131c13382411502 0x6341aa8a890a02 0x22944f0418d8006 0x90600382b917e6)) (q (w 0x1e543d480cf18b5 0x95e34e86db0996 0x98e23c847513b1 0x61c2ef817f0aed) (w 0x14d400c87bb0106 0xebc05687b50a7a 0x20c3ea4267831a 0xdf419c89a5079a)))) (q (q (q (w 0x99c2028b7b087e 0xbc069814d04c6 0x2b40c68c610006 0xdf44d24263875e) (w 0x1a8c29a8b7b0d42 0x34c13180cf0d3e 0xc01783af015a 0x98e0c68c61029a)) (q (w 0x98a133c0071729 0x14844d142638226 0x20c0c38beb04ce 0x63463082328107) (w 0xebc05680830032 0x1b7413187968467 0x9040a68257031a 0x90429e82328483))) (q (q (w 0xebc05680830032 0x8cc0d1874a8467 0x640c68c610006 0x6361d780ad0106) (w 0x1c20d1c46b0451 0x1c002818d1616 0x6c46740718346 0x68e0f18796831b)) (q (w 0x1b72119c37b0299 0xebc21a41a38346 0x1d92120c003005e 0x62435f42578872) (w 0x98e29c85350032 0x9ee27081ab0a19 0x14dc35f81f50d6d 0x37c133427d8a6a)))))) (q (q (q (q (q (w 0xa0643686c484ff 0x147413e871f03ed 0x1ab413181dd0106 0x1adc2a187e90a72) (w 0x20e29a86bf0a6e 0x20c35788bf0d61 0x1b142c287e9096a 0x1afc2a185370d6e)) (q (w 0x89c35d40838a6a 0x303c53e41dd8d72 0x1ab42ba82cd046a 0x1acc29a86bf0a72) (w 0x77435786bb0006 0xa0404186b90d62 0x1b12041c6c50aea 0x162054c5e10152))) (q (q (w 0xf3c4d841dd8b22 0x20c43e78b0084c7 0x1a6283806884fb 0x2ccc00380231489) (w 0x2c8a0e7c51d039e 0x95463342818376 0x8c4e381fb1082 0x2ccc4d6802d003e)) (q (w 0x113c40b84c70502 0x1ffc05683af0312 0x101408f401f8042 0x27ec38185d7029a) (w 0x1ffc0c482810042 0x26ec1e08021003e 0xb609a8020803f 0x254c1448c0b0091)))) (q (q (q (w 0x4dc339820f062a 0x6dc01080ad0272 0x2ae42e885c50ae6 0x6dc232802d01f6) (w 0x6ee0dd838e823f 0x1572140c44d0b6d 0x6e410b852f0026 0xabc15b8b090aee)) (q (w 0x6ec0a683410502 0x2b43a785750ea2 0x11943fc801f0e96 0x6dc08f874d0e92) (w 0x2ae42e885c50ae6 0x119401680fb036e 0x25541dc40138ffe 0x8200fc06103e6))) (q (q (w 0x18a009c0130276 0x4c0694021804e 0x4fc1298764804f 0x230c0df402d8282) (w 0x14ec3e087b509f6 0x1ea4051836f0cca 0x1d94174802f023a 0x1eea031c6a30f86)) (q (w 0xbc02c8063076a 0x4760ba83ba80c7 0xec015839107b9 0x23ac04b80990c56) (w 0x5cc0f287e702b6 0x8dc16382dd02f2 0x23bc1818271047a 0x1ed400b87c10536))))) (q (q (q (q (w 0x1df429c853d0f76 0xf4406680650a32 0x1a8c37086c31782 0x1c040a2813b0282) (w 0x1643d487a70ede 0x1e6c00187370782 0x1c843a781750d06 0x86c3b2403b828e)) (q (w 0x1a0c3908205012f 0x1d3a04cc03b0eca 0x1643cd87c303c6 0xee01d87650e42) (w 0x26401d81390dc1 0x2661e083108077 0x47e3b282d90e9d 0x2fd20bcc3110ec9))) (q (q (w 0x234c01d41bb854a 0x1b0c370810b05c2 0x5e20f2c74f0f86 0xb8404c41798442) (w 0x28c05e409983fe 0x1c9418e831b017b 0x1ea40f280990eca 0x42c0ba87c30076)) (q (w 0x2663a786c30dc2 0xc7418d80bd15a1 0xc443b282190426 0x5d401d83c103fe) (w 0x2f63e186c305c2 0xe1404d80290d45 0xd42a28547028a 0x28c09385c7038e)))) (q (q (q (w 0x1f0c01d81e10f4e 0x19420f2c6c302ea 0x1540da852b0c16 0x49c2e381c7006a) (w 0x7940f9c0a300ab 0x2cec0f080770d06 0x5d406982e10216 0x8dc01d83c100b2)) (q (w 0x1845c580030e6e 0x19420f2c7c30d86 0xe6c02b852b0bf6 0x171c02a81c7006a) (w 0x1df429b80a3024e 0x42c59d81e103ca 0x1b8406987c305c2 0xf0402c81750d86))) (q (q (w 0xcc04440358076 0x14dc10881b50126 0x70c01d81e10efa 0x1a0c10781f28067) (w 0x1824306803300ee 0x70c12681990bfe 0xd43b28311061e 0x6bc05e81f7003a)) (q (w 0x2645c580d31676 0x1e9c38086e10216 0xec0f083c100b2 0x1d3c36182e102ea) (w 0x6bc46a401d8f86 0xec17083c11676 0xcc088879a8067 0x1f0c3a786c302ea))))))))) (q (q (q (q (q (q (q (q (w 0x71401d801d010a 0x7fc0bc4033803a 0x4ec1e08062806b 0x74019877d026e) (w 0xce0a0801d8d86 0x15601988d70ec9 0xd601d83c10069 0x146202bc2a50f81)) (q (w 0x1543a740638a6e 0x9544204055835e 0x2665fa874e8127 0x157c0fd8b9f0795) (w 0x2f61ef8a808147 0x183a0bac2d904a1 0x1f0c3a7801d005a 0x5e619483a2805b))) (q (q (w 0x1eec01680330ec9 0x15640bc855c805b 0x740a0809682f3 0x2af417581f6812f) (w 0xbc09e86a300aa 0x25c0ff87c305b2 0x5043b2874f0076 0x44c3cd4055803a)) (q (w 0x7409a86e100aa 0x14840f840558e9e 0xfa401d85170aba 0x14d43dd853b0efa) (w 0x157204bc0550f6a 0x1df41f485cd006a 0x47429a87bb0a76 0x24520dac0550f6a)))) (q (q (q (w 0x2bac2af41c58aa6 0xfa401d8269038a 0x14d43dd853b0efa 0x6d42e680550f6a) (w 0x1d943e182d9012e 0xce3a7811d0066 0x1df201dc3d30f75 0x1543da853b13ae)) (q (w 0x1ea4492846b023a 0x1a8c09e801c812f 0x1d941e0805912fe 0x114401987370006) (w 0x12c404b87c1005a 0x1cdc001811e805b 0x15a04bc7c30066 0x4f424c86a303d2))) (q (q (w 0x1f0c3b280990f52 0xbc04b80350baa 0x23f401987370006 0x1ed408e853b0efa) (w 0xec00e802d00aa 0xc01780550f6a 0xf0402c80330e6e 0xb602080b0803b)) (q (w 0x97c154834f0119 0x6243af82ad04ba 0xc5938a7d1082 0x254c274801e8067) (w 0x1d8c00fc53707b2 0x1acc0198b25042e 0x743b4875b1122 0x1f403687570cea))))) (q (q (q (q (w 0x2cd439e802f1056 0x6240fb81ff14fa 0x3102019c00310f6 0x95c1cf81d503ae) (w 0x26243b382af001e 0x222400e87690eb6 0x1a5401ac0030ebe 0x36405586d10eb2)) (q (w 0xb401980e301ce 0x62443d81f7166a 0x32453e80030e7a 0xebc000402d9082) (w 0x7442c87690eb6 0x1d743aa81cf1112 0x1d64064873d099a 0x2984368818910be))) (q (q (w 0x6f441580d90d2a 0x60018841005a 0x13a459789070ecd 0x139c34a875910b2) (w 0x37c5888b3709ca 0xa2400080230036 0xc017884114fa 0x2a1c3b440018312)) (q (w 0x13942748003005e 0x624522882b0046 0x8e0018859003a 0xb140d584ef10f1) (w 0x62400182451712 0x8a016c0f70002 0x4b40168a450552 0xc42c87590312)))) (q (q (q (w 0x1d8a011c59b01ee 0x19d41b5855b0576 0x184039833906b2 0x1d5c28981fb10f2) (w 0x271c03581ab166a 0x95405b82c510aa 0x27ec5628afd01ba 0x166c01186d1148e)) (q (w 0x3dc00180010312 0x7e0ff801e8047 0x21436880cf0705 0x1d8c33a801f0eae) (w 0x2cdc0fb8101042a 0x2e2415b8b250372 0x6243af802f048a 0x8c3b387590002))) (q (q (w 0x18c3ab402d8006 0xa1c3b1809d004a 0xb4124816502d2 0x62401780230ece) (w 0xc42c80010e7a 0x1b4406780348047 0x19d400f8757010a 0x7dc08082150ec6)) (q (w 0x2dc05781b9166e 0x299c5c48249164a 0x114422d876702fe 0x6243af802f0046) (w 0xc3ac80010e7a 0x12d45b0875a8047 0x2e2408082b904f6 0x8d40c4875f048a)))))) (q (q (q (q (q (w 0xc388801d0002 0x1da425a805c805b 0x46c1438b330ece 0x55c0b482ad013a) (w 0x62412c802d0492 0x743ac8001046a 0x8c34a827f10b2 0x9aa016c0030e22)) (q (w 0x308c0fb8255056a 0x1d7c0118695005a 0xc38880010312 0x91c2d78af48047) (w 0x5a410b8b890492 0x1142a98522805b 0x198c1228161013a 0x1d7c40b818b005a))) (q (q (w 0x96400081890006 0x1743b4402d90f6 0x274143876710ae 0x954522898f158a) (w 0x6243af8663048a 0xc00e8001046a 0x260400f87568067 0x1d8c33a82470176)) (q (w 0x85c10a8b890492 0xb425a803302d2 0x40c4802f10f6 0x291200fc2590006) (w 0x6f463382450802 0xc3af8259003e 0x271a00fc0010312 0x9540dc86630a3a)))) (q (q (q (w 0x8c00f8c2303ee 0x1c440c4875f0002 0x14e409180018006 0x31e44f2401f8a86) (w 0x20bc34f801d0d4a 0x1a7443b84510712 0xc1a011c69708d6 0x8c350402d8656)) (q (w 0x45c1c4882f005a 0x1a7443b846b0d2e 0x17842d3402388c6 0x742c286a70aea) (w 0x13a423586a508a2 0xb634e8877044a 0x11ac352886d0039 0x8c01686a10a6e))) (q (q (w 0x6dc34940238d4e 0x1a42011c023005b 0x13e434a40338006 0x1a6c45586890282) (w 0x1a9401188fd0912 0xd424b8696806b 0x1a7c35285870bc2 0x1a4c353801d036e)) (q (w 0xd42ba801c806b 0x68201ac6a50d4e 0x9c34d403b865a 0xd4353804b0242) (w 0x9e34f86970a76 0x1a3c0a4857d0065 0xce030807d00f6 0x64c25582c31125))))) (q (q (q (q (w 0x1a5400186370d22 0x16dc19c8289116e 0x1a7c212842f088e 0x23f41d780ad0fd6) (w 0x11601183e900d2 0x15611089370291 0x21c2be82bf0d21 0x27c01980550d1e)) (q (w 0x29bc0ff83c900c2 0x13a4022833709be 0x294c5388689065e 0x9c47e83e90fd6) (w 0x8c34e869f006a 0xfa420940278d4e 0x1a9c45586928067 0x29f201ac6a5003a))) (q (q (w 0x6044b38045846a 0x1a4c0898bf50512 0x1a5434583d10032 0xd43448141026a) (w 0x8c01380330d2e 0x161435385e10026 0x1a4a01ac01d0d4a 0x15624985c505c2)) (q (w 0x50434a8bf50d25 0x12c35380550d12 0x31344e882890ae6 0x1a6c0118027006a) (w 0x640fa8696804f 0x14d429c85370d3e 0xbc01680d2806b 0x1a4425a88e880ab)))) (q (q (q (w 0x267451c818b07fe 0x14e401a869f0032 0x1a8401180550a6a 0x8e00e802d004e) (w 0x9c35081750d4d 0x16443488695005a 0x74011858d0d3e 0xe1459d40238d26)) (q (w 0xb620a8b54804f 0x1a243458b8b0d4d 0x7411f81410276 0x1a4c01180030d22) (w 0x156457801c806b 0x1a7a02bc30905f1 0x178c34040598362 0x178c39a405d8d0e))) (q (q (w 0x18e01780030e76 0x1a63d185e30f5d 0x1ae37285e30dbd 0x1efc3dc820917a5) (w 0x1784352406d80ca 0x178439c40738d4e 0x33401a407b8e76 0x25e08582ce811b)) (q (w 0x1eca04ccb710895 0x1ea04ec7b90bc6 0x1b1a03dc02f0006 0x178c3cc409f8152) (w 0x174032806a8153 0x59c0b5831880cb 0x178c3a940ab82da 0x5cc14b40af8e9a))))))) (q (q (q (q (q (q (w 0x1e7a058c5d10b96 0x12c43540a98152 0x130c25e856c81bb 0x47616e86188203) (w 0x2c0c5ff8709051a 0x2bc021823f182a 0x13342cd85cb003a 0x2c4066804d00d2)) (q (w 0x4ec0a0806b019a 0x10e06e804b005e 0x135c193823f015d 0x9342fb86450c96) (w 0x80c100827304e2 0x5ec2f1889d0dfa 0x1ac04e80cd00da 0x172c034805d00ca))) (q (q (w 0x166c06e85d10b9a 0x51c09d804b0086 0x10e0258063005e 0x52032c23f0039) (w 0x134c20788ed047e 0x74039829b0b96 0x103a036c04300f6 0x50409d86c51716)) (q (w 0x5411f87c5005e 0x1b4021807b003a 0x10c0a2802e8087 0x1b60468bac8087) (w 0x540a0805511bd 0x6440a2807b00da 0x4ec2074073805e 0x1ce0178073011b)))) (q (q (q (w 0x7dc0b8806504e5 0x42c11f809e8163 0x5040c88b3b0592 0x2c204fc07b005e) (w 0xb4400a809f035e 0x640c882210b96 0x1ec036802f0086 0x5c45e340b18ba2)) (q (w 0x2c442d828904e2 0x8842e5807b00da 0x174402180190322 0x15442d40b1805e) (w 0x6bc00a809f05a2 0x174402180190322 0x5603d806d005e 0x540fb817903f1))) (q (q (w 0xbc11080b11146 0x174402180190322 0x234017814500e6 0x134c0354015805e) (w 0x5202ac0150096 0x19405740738096 0x1b40fb817104e6 0x10c00c85cb028a)) (q (w 0x18c02a802f0ba2 0x172c41e406580e6 0x1ee03980630ba2 0x42c60a811d17fd) (w 0x1a400a859b0b96 0x86410983190496 0x74057823f099a 0x64017806500c6))))) (q (q (q (q (w 0x15403985d10086 0x504017408d8296 0x9cc0cb808c813f 0x18c11f85cb13fa) (w 0x154057809f009a 0x1b42e88073003a 0x1540398063028a 0x23c054408d805e)) (q (w 0x12c40578c15168e 0x1144235847d0596 0x4b400a80030b96 0xbc04f804d00c6) (w 0x74046805500e6 0xac42dc8014811f 0x6401780650426 0x23c03985d10086))) (q (q (w 0x4245a98c068153 0x196c20e84d108fe 0x21945ff82dd0bee 0x1ec60a814b02ee) (w 0x166c2e5823f0216 0x1740558069002a 0x13418c824b043e 0x23c00e809d013e)) (q (w 0x8640548509065a 0x640328213011a 0x1b401785d10086 0x2bc039806300aa) (w 0x10e039802f028a 0x10c0d7823f012d 0x5040ed801d015e 0xbc00a813b00d6)))) (q (q (q (w 0x5600a804b00c6 0x54069402f8476 0x12e00a85188087 0x1d02026c01507a1) (w 0x1343c0877503c6 0x4e009875280ab 0x1aea02ec2d917fd 0x42ec40639716)) (q (w 0x8fc145803680cb 0x85c5dd40698332 0x1ce00a866c80d7 0xc4a027c015009d) (w 0x542d5407b802a 0x23e00a85a6811b 0x170204bc0150b51 0x542e3409d802a))) (q (q (w 0x2a600a85c2813f 0xc3a055c0150b89 0x542a740af802a 0x34e00a88988163) (w 0x224206ec01508bd 0x5437d4109802a 0x47e00a8894823b 0x2d720a3c01512c5)) (q (w 0x544a9414b802a 0x59600a830c82c3 0x1f5a0b4c01510d1 0x545f34173802a) (w 0x5de00a839c82eb 0xdda0bcc0150741 0x544fb417b802a 0x64600a868c8317)))))) (q (q (q (q (q (w 0x30220c9c015093d 0x545834197802a 0x66661d8674802b 0x1d320d0c1c307a9) (w 0x11cc04c41ab8e0e 0xae4421837901c2 0x6c61fe84148133 0x10a0dac5910085)) (q (w 0x244435941c398da 0x176402141c58eb6 0x75623d817a838f 0x1d120ebc189039d) (w 0x31b2009c1b70026 0x51403641db95a6 0x7a62c6804283cb 0x10a0f9c58d0095))) (q (q (w 0x2a20fac45708f6 0x21140fa41f98a4a 0x115c0ea41f588d6 0x10a0eac1f50596) (w 0x6045fe41f58a72 0x1cec39381818e52 0x8060a083af015a 0x115c39a85350085)) (q (w 0x82663682038e66 0x23f4395853b0085 0x96c5f687268423 0x70c29d872b0402) (w 0x1ca439d821114e2 0x115c3988141027a 0x824636873303aa 0xa245fa873a8413)))) (q (q (q (w 0x60439d4211989a 0x50439387290422 0x4f410481d508ae 0xf544bc87268303) (w 0x19c40a08729041e 0x115c0c08735027e 0x802104c01d0303 0x4443ce4201827a)) (q (w 0x43e0878bfe842b 0x10a10ac2150d89 0x14dc3a6421b9872 0x8de29b8734844b) (w 0x31344e8826104f9 0x25a10ec21d042e 0x2ae4241423b89d2 0x3ec4048768847b))) (q (q (w 0x91e4098776848b 0x5ac0b3816d162d 0x6de0db87488493 0x304c021424b8086) (w 0x15841fd8010849b 0x59c0b681ff040a 0x4626484c702d6 0x8163d685850039)) (q (w 0x4610380110f49 0x1c2c3a482d902c9 0x4410288ad0512 0x131c26288170032) (w 0x5ac0b381b7164a 0x2c543c3401182da 0x5965e886eb0b26 0x5ac0b3816d0022))))) (q (q (q (q (w 0x14ec12387a48023 0x81626484c70a6a 0x2f4410280110495 0x81e0b6816702d6) (w 0x155c5db83fb045d 0x1324263816b02ce 0x8bc0fa87a4845f 0x4410388170032)) (q (w 0x460db84c7098a 0x5b414488ad184d 0x132a103c16b02ce 0x1eb2117c46908fa) (w 0x441178731009e 0x13843d0404f836e 0x6de26384c5040a 0x1cc400e826d0e91))) (q (q (w 0x5ac0b68b25040e 0x59c00881b702e2 0x5b40b24011809e 0x99a027c16b02ce) (w 0x924021416581de 0x280c3c342078006 0x131c262804f0b2e 0x13e00880030e62)) (q (w 0x1bd2103c011040e 0x6dc571817117b6 0x7411f8207040a 0xc12487310e92) (w 0x59c590804f0022 0x4409d816d02d6 0x1e1c58a87ac809f 0xc39885970b16)))) (q (q (q (w 0x50435e41b78022 0x1d243ca801d1156 0x5ac0b3816d0e16 0x93458a87ad0022) (w 0xc124804f036e 0x2d420b40118022 0xec0798b5e809f 0x7a400e403b8022)) (q (w 0xec36f853501e7 0x2b408b84130dba 0x11041148615075e 0xee00880b5009e) (w 0x59e144834d033d 0x1b441d780ad00f5 0xfac06581670006 0x109c21288fd0966))) (q (q (w 0x38400186d10076 0x2d402784410452 0x18e429e80f28077 0xf3403786e902b2) (w 0x8a405a83af015a 0x4408b406f8882 0x13a405840f3878a 0xd343de40b195ce)) (q (w 0x1d8c0698289054a 0xc29c80350de2 0xebc056801901c2 0x1e7433087c4822f) (w 0xa24095834d0d8a 0xffc17d80d305a2 0xec2208229016a 0x1d8c05887608257)))))))) (q (q (q (q (q (q (w 0x5c400186f10256 0x16142c68019113a 0x10401e81170086 0x10a42138425141a) (w 0x2b405a84410452 0x74030803b075e 0xf61e283cf01e6 0x6401e86f105e9)) (q (w 0xc1d780ad141a 0x7fc069403d80de 0x21c61e81f70512 0xf445e81551056) (w 0x11041148003016a 0xf61e6803b00de 0xe3437781d90df1 0x8a401e837d07fe))) (q (q (w 0x13c05a803b0882 0xf648283d48077 0xee01d8445009d 0x10612280fb0e79) (w 0x1863cc85350f2d 0x1bba037c7d50085 0xf1437c837d03b2 0x1854027844507fe)) (q (w 0x14ca043c0b50036 0x21c1f483df077e 0x6c1de815502be 0x21e0278441016a) (w 0x1d8a058cb9d0799 0x146c56d40f382ea 0x45c636806e822f 0xf341f4801d0162)))) (q (q (q (w 0x2b445e80870796 0x13c222803b075e 0x1b4405087f2810f 0x2fc07940a18dbe) (w 0x28402185390d02 0x641f583e9108a 0x111406383af015a 0x21c00280f1028a)) (q (w 0x28602780b50076 0x3c405080ff070d 0x2d401d8087000a 0x13c222808703de) (w 0x11140f78aca8077 0xec04280b501d6 0x1ba027c0b5082e 0xf3428d8add03b6))) (q (q (w 0x2b420b80eb088a 0x13c1f480b5075e 0x13e01d812f003a 0x21e05a813701e9) (w 0x21c222812f0795 0x13e01d804f031a 0x2d402780ed082d 0x4454a403b8076)) (q (w 0x21e0088336809f 0x2472050c01108e1 0x4449740ad8022 0x2d600888768163) (w 0x1fba063c0111245 0x444d740eb8022 0x3ce008892481e3 0x3a07ac01108ed))))) (q (q (q (q (w 0x44006400f8022 0x3fe0088a50801b 0x230a08bc0111495 0x4448d412b8022) (w 0x5560088814825f 0x238a0acc0110cc5 0x44586415f8022 0x5ae008830682cf)) (q (w 0xe2a0b6c0111231 0x4453841b78022 0x7a6008857683b7 0x220f7c0110945) (w 0x4411840098022 0x81e0088c66840b 0x17a00bc011002d 0x4408c405f8022))) (q (q (w 0x8a6008827c8233 0x872117c011069d 0xec64840118022 0x29fc08b803b93de) (w 0x8c611083a4843b 0x916192832303b1 0xea123ca2d0609 0x2f405a424988d6)) (q (w 0x44409a86b4816b 0xc8c12284870da6 0x118c0754245864a 0x20ba075c3510076) (w 0x91439f416d82da 0x11940e342458ed6 0x5ce0b98686838f 0x1ba033c16300cd)))) (q (q (q (w 0x11b4648416383c2 0x33406b86a10596 0x34a125c7350192 0x1cd402b824b18a2) (w 0x15e0b18309017e 0x10a125c8b30ea1 0x4c0e1424d8026 0x94e009826e8387)) (q (w 0x211a12bc8410031 0x14f4126425983c2 0x5ee009817a84b7 0x24f210dc0130435) (w 0x30e412b425d8526 0x2c0a12bc01318ee 0x215401e425f8536 0x9ae48887be807b))) (q (q (w 0x4c001803d0ec5 0x31dc0bc808a807b 0x4c43a681ab007a 0x1c00180e30ec6) (w 0xf609a81390016 0x1d8a098c2930321 0x1d3439a81310276 0x1b0409b86a1007a)) (q (w 0xeb43df403d826a 0x4d4360803d020e 0xf600e87990f16 0x1f52098c3890791) (w 0xf7c09880850892 0x9b601e80e502ce 0x1ef436088ab0f7d 0x2ec3a68971026a)))))) (q (q (q (q (w 0x743cc826d04ae 0x1efa01ec03d01ca 0x1b040888bff05c2 0x1efa05dc74d0f32) (w 0x4cc3b1829317ea 0x4dc350874d0176 0xf601e8735003a 0x93205dc26b0d81)) (q (w 0x20840c84133991a 0x1d8c36081ab0222 0x1e6409a80e30006 0x10c0ee87348223) (w 0x1d340098111007a 0x10e00983f4807b 0x62088c2d90f7d 0x4fc0bc8681002a))) (q (q (w 0x163c646878b0186 0xc3b1801d0016 0x30c0bb40198026 0x3e400187630016) (w 0x30e3a6803d0dbe 0xf436f80f902ed 0xc3b1874d05b2 0xa740d083848357)) (q (w 0x76435080390542 0x6ac06c89cf015e 0x1e8c061878b080a 0xb6400c81e3003a) (w 0x1d8c3a6803d0dbe 0x6600987990006 0x342037c01300dd 0x7641c9843b08aa)))) (w 0x163c20280cf073e 0x1d3436f87990f46 0x61c2450d42 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,127005874454574),(1,1581239),(4,810744151738220686),(6,98967590600843),(7,98967590600851),(8,9187564043225642967215),(9,63),(10,292768064666460177),(11,136905372786895),(12,8855261400433922383984),(14,114),(15,864791741353287744),(16,2951834862554047455239),(17,118210386133016),(18,7896138809285666750528),(19,2028389531003455795916933943214090),(22,65289927314004857706446994),(23,13892501614),(24,128103306305670),(25,1085494518286573775),(26,14429650968),(27,247606143921320289786875199528),(29,127008090284239),(30,131952066846832),(31,586846450401634976841080094856),(32,12886179901),(33,66524816048183),(34,1040432681274695731),(35,8855473099304028299375),(36,1116976274834145337),(37,7919747131),(38,64876488146991),(39,118761216082077),(41,113260301500443),(42,7600590018862654021663),(43,41210936160199455203795705936694599711),(44,1035941174194331672),(45,35667554839643913395298335),(46,4612203968122623287322),(47,1121528812729393357),(48,131956831281242),(49,5755947150432784498719),(50,7600923350109553950766),(51,1035927981665935533),(52,2332724712075057618579200745545774),(53,132502896615590),(54,83566574952471),(55,131956831797366),(56,136903090692231),(57,1035941171912228911),(61,35738289111088),(64,932332544376094855),(65,74959156763271189135605788),(67,14228750536),(70,545000433883217976),(71,545000433883349080),(72,9187559539076260069576),(73,8523229028602338467990),(74,927828394523099279),(75,545000433883349048),(76,136903627563161),(78,68727262249052),(79,68726725247036),(80,119311441690777),(81,72845455409661261185933454),(82,4665484109743848984185096018518042),(83,131956831281210),(84,68727262249020),(85,68727262117948),(86,968389382498779286),(87,35738289143864),(88,968387733030002838),(89,1116998272918437945),(90,119311441715398),(93,8855139778501213118514),(94,13893214406),(95,9150666030035837517881),(96,126456051982394),(97,594258977035226017794913656860),(98,47758325821928834941206558),(99,16174973137),(101,8855301933380122583070),(105,35737886392351),(106,33853944717761840547381292),(109,59927343505434),(110,563013731203112989),(117,127008023109774),(120,9187577558973267239112),(121,16711885004),(122,14564294809),(124,131948911779867),(125,10469515325),(126,4219117568812655255390274315624510),(127,1121528813870358744),(128,64878904385586),(129,563014832191496254),(130,968375087236817043),(132,563013181447299101),(134,86871887831067),(135,5829873752060033720375),(136,1080925487582650427),(138,1117019165250486383),(139,136903762043084),(140,1121528813870358728),(141,69823103863554299089068166),(142,563009333156601885),(143,66528171900990),(144,974951),(145,1080990367291924544),(146,4353823459647710224415),(148,972894081704886427),(149,136905372795097),(151,968387731083485319),(152,114363102503054),(153,1080990362124550254),(163,35738087718941),(165,508963937866612783),(166,1753174),(169,114363102126219),(170,1040449725315334286),(171,98416089710726),(172,98968060395688),(173,14905419600110310195234),(174,5050916748232006472816148891484312),(175,132505379938511),(176,508963937799503889),(177,1080990362325467183),(178,118209782341767),(179,968387733029568659),(180,9150404802557900193822),(181,1117025213504741583),(182,1040450825364308175),(183,23757373539),(185,648586520424808495),(186,292764765259030545),(187,6752183906659956383770),(188,69822218379288215059660859),(189,7718420567),(190,131956831387759),(191,1121515066753458342),(192,100066095161398),(193,1121523315976298665),(194,1121528812326477993),(197,35737819283481),(198,114363102060679),(199,972895731307700371),(200,35738087784477),(201,960678044181140018660831936529),(202,1121528812326723753),(203,508942496047783953),(204,9150449851753615007760),(205,277330306866150144393750085666),(206,297137347494716231541116469282),(207,9150296712868308394014),(209,569500175253367203568871235631),(211,576949579437753854169768378502),(212,1080950779907203102),(214,8486150854382591680561),(216,1080979922871271568),(217,616560940574830852306308923536),(218,63229301080119),(219,121510599254173),(221,563016478237351961),(223,75264192533107112520720444),(224,7600923335263932358715),(225,126456051949678),(226,7084252354570109804594),(227,1035941176878743616),(228,596749967542816791645322199065),(231,8523359645636050116774),(232,58337164568266199873568790),(233,1117024664419237999),(234,119309226369078),(235,8523359645636050149547),(236,409872651033993247),(237,14832697501),(238,974903),(239,96768768483467),(241,37783285704421861342175263),(242,106106563321879),(244,1085466477988216974),(245,535964093811908625),(246,14362263653),(247,136905574195431),(248,71335109796399563205386415),(249,63229301415995),(250,64878769848367),(252,130300517449788),(256,1117006519256457270),(257,1080990366620893238),(258,9187564034978970435768),(259,98967926169768),(260,12215099446),(264,616566985868119797940785471542),(266,1116978477548396571),(269,131955220725807),(270,1121528813870309583),(274,131948845064250),(275,309521584070639497802768932919),(276,9187564043223227007144),(277,8486011236743742185519),(278,119311441690744),(279,127008425828509),(280,1121528813870129327),(281,1753207),(283,1080963973576777782),(285,1049405241550602296),(286,5755947150984083882010),(288,113811735298151),(289,833266547921461338),(290,67),(291,9150670557827942711495),(292,136904701567183),(293,74958013020087226015875097),(294,966766),(295,360331405596942367),(296,8523219982912391200828),(297,531455546046693398),(300,8486326530504804843567),(301,7919689775),(302,4243043903368260214809),(303,4464630012234143309846),(305,136903963369553),(306,64878568546363),(307,100617059221639),(314,62266173752288553118916752),(315,2535600817613557697243831549624385),(316,4243142982560129671193),(321,127008761110697),(323,9187564043223428407462),(327,123617129618052973334986786),(352,1121523864994062489),(357,14362787926),(359,32438948806682),(374,4353724365611158724633),(375,544997684231585830),(376,563016481592983602),(378,1080969473349263407),(380,105561036013615),(381,35738154827807),(383,96218878451854),(384,8855473082262470590575),(407,136904768725208),(409,8486470661088258408595),(410,97311141625887),(420,12027736550504451858438),(425,972895730904850567),(429,1121528813869990061),(435,9187514494833112236232),(438,508942495779119121),(450,30225064158939170161885194),(463,414381199000559647),(467,126457662636143),(470,4612203982418153283610),(481,132502896615563),(483,1121528813870317779),(490,35738289143856),(497,64878769872943),(498,1121528813870055600),(499,1121528814205788361),(515,4243165518152532975647),(517,1080990368299081867),(525,932345739924988055),(527,1080962878159519856),(529,33853944681719847509622818),(539,101167352037523),(542,8855473063568490938479),(553,122408203798455938494070850),(573,119309226336310),(577,50583642456090),(578,50583642390554),(579,50033282596890),(589,4612231017210392879133),(596,562999986166915101),(604,414381198463688735),(605,1884387),(625,819754099772031030),(634,13282160193960348950568),(635,13282196222757367775272),(644,1080992019110232232),(648,936862535235526815),(661,1639371844329504812),(664,9187564032779745624237),(672,14352071353534037737518),(691,116010759012502),(718,9150125554641991589935),(733,101167352111273),(743,8892393607397661745211),(748,1035941176878686272),(749,4612203982418153299997),(750,126457662529626),(751,1121528812863414441),(755,1117019164310954048),(760,8486466158039661658246),(766,14499591230488700059682),(767,14647165183078376472610),(769,14610325770565971460142),(775,68723839295536),(780,168799994806331341887158093083520920780834),(782,3187015),(783,14942313105852063088706),(786,544997681681326127),(794,4353823445353052389407),(795,1121515068766822581),(796,1035908187906162790),(800,1080944184179867760),(810,1116972981198831736),(816,562999986703556637),(844,7342299581281179262993),(889,927821796849270862),(902,111612242813070),(999,124806650757288),(1002,131956831797359),(1009,8486470661086043586694),(1010,126457662529594),(1016,1035947225669755014),(1019,927841586246377526),(1022,136903627759817),(1026,968374535870169230),(1030,74962256293718160435437736),(1032,1121528814205984944),(1035,1044962122311065775),(1038,6752224487990373728342),(1039,562985691509022737),(1052,508963937799643153),(1056,1040432131183337622),(1057,1121530462063755417),(1058,16644489335),(1064,1080977170870689822),(1066,932341340804694166),(1067,136352327721024),(1068,117660630048832),(1069,1085473625686343855),(1071,64986515114354248252702858),(1085,1040432130981970062),(1087,1035941174596984862),(1090,1035913683047817277),(1094,927847083804196911),(1095,927847088032440384),(1103,972895731307430035),(1104,1035923583082487942),(1109,4612231017210325721117),(1112,1425454),(1123,927828394320977935),(1126,517963990832963606),(1148,1040450275608092807),(1149,7600770212879756017714),(1150,132505916866767),(1152,16644751479),(1158,4280162589091381600311),(1160,562999985160208413),(1162,8597218666330316988586),(1163,136903694032953),(1167,4612095891077415034909),(1168,4612203982418153529373),(1179,936862535503962271),(1181,563016478237351991),(1186,136904768684244),(1198,10470252679),(1208,136903627784342),(1209,544971293200973880),(1210,4464643520833666670617),(1220,4464630029828476837910),(1221,1085494518957400233),(1229,1121523862846480534),(1231,4612095881731566354463),(1240,136903963369680),(1246,136904701386921),(1255,409860555399315487),(1257,8486466158589753491531),(1266,544999334170386520),(1267,9187514494833246453960),(1268,4058644027621698166801),(1277,96218408804491),(1278,4353683833214512390166),(1279,7637740263871517638790),(1282,927840490828922958),(1285,1022381994384711730),(1295,4612231017210325770269),(1296,13060826292721785028658),(1300,47757182105795060981547037),(1304,972895730301067417),(1314,100616455241874),(1315,127005875232903),(1316,391843957598208031),(1321,136905372664009),(1325,9187518998982964994201),(1326,828762947891413043),(1332,7084346957107501006992),(1333,563016478237376565),(1334,1121515068766748853),(1338,30226244894692669982834698),(1340,118761685901513),(1342,1040432681274720431),(1344,114363102503110),(1352,132505044336782),(1356,8486322025257252274310),(1357,896312544523829383),(1362,132505111232683),(1372,85770296336442),(1376,490925348692049965),(1379,563012080190840849),(1380,1040432681274695830),(1381,788210208669253766),(1386,96218408640561),(1391,8486326528305781686406),(1394,136904768422068),(1400,8486326528305781686415),(1406,828762947891486858),(1409,517946396499173398),(1437,32989308600346),(1440,51133398073373),(1449,14832705692),(1452,129757808771242),(1460,113813010899089),(1469,517963990765748250),(1471,8597218685024632193230),(1473,96768768655499),(1474,86869539741726),(1476,101167352152230),(1477,562982392370028573),(1481,62126769504303),(1484,8855202846491604951089),(1489,15436529783),(1493,62871780211568413543907354),(1506,963857191876902935),(1514,4464630029828476887065),(1518,32989308665882),(1530,68723839295544),(1532,1035913683047768091),(1533,126457662529583),(1535,517946946456313882),(1536,94012271190042),(1542,563012080190840879),(1543,101713214709819),(1550,132506722099376),(1553,1040432681274704047),(1561,824254950418817166),(1562,4243161012903638130719),(1563,4464503914743112024095),(1564,131955220668463),(1566,828762946549137542),(1572,16644882551),(1574,1121528813870317752),(1575,963870381855465495),(1579,136353267245134),(1584,15436791927),(1590,126456051982451),(1595,131956832059503),(1597,8321753115),(1601,1116971880411979792),(1604,1117024656970113136),(1605,136355548946544),(1606,1080990362393010288)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2396633 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x94a00cc0190f7d 0x3462c8874d047e 0x1a840a087630526 0x6439a813d00da) (w 0x6601e86df003a 0x1e643df81090e99 0x7400cc0190d82 0x1ee009807a81b3)) (q (w 0x2ba0d0c01307a9 0x4c13940af8026 0x95e00989728357 0x187a135c24508a5) (w 0x4c08f426d848a 0x9be0098a6a823f 0x94206ac24501a9 0x4c0c942458026))) (q (q (w 0x40e00981028327 0x3f200ac0130029 0x4c04140fd8026 0x15600980548107) (w 0x722026c0130099 0x4c0fa41c98026 0x1ce009807283eb 0x58a0dac0130369)) (q (w 0x4c02b41638026 0x7e001801e8027 0x72202bc12d0219 0x54343410d8b12) (w 0x7c02540158ed2 0x946630824c8393 0x932138cc490499 0x62414342738b1a)))) (q (q (q (w 0x9f614480ae84f7 0x1ea13fc1f50f7d 0x14ec126428183fe 0xa1e3f2824c850b) (w 0x1ea145c04d0f01 0x14dc126428d8512 0x6e00d8266852f 0x1f9214cc60f074d)) (q (w 0x92a14dc071039e 0x1a4c3a9829b0092 0x7ea125c14d030e 0xa6e0c3801b0502) (w 0x73e03881cf0531 0x183c35382a50f89 0x7f4125829b039e 0x37c0a6858f049a))) (q (q (w 0x7ec0ff826701de 0x19200dc1870036 0xc126801b004a 0x163c0f08007000a) (w 0x7413380ef029a 0x3240aa814c800b 0x1d3411f80d11492 0x3e45ff874c800f)) (q (w 0x27a00dc74d0222 0x22c2012c2df01b6 0x14dc3cc40659592 0x14dc3c040d18eea) (w 0x24c56440db8f7e 0x44611f89748127 0x9320aac2d904ad 0x44c39e418798ae))))) (q (q (q (q (w 0x77412641cf8eb6 0x1b1c04186c08497 0x7f40d282068107 0x96c45841a583f6) (w 0xa66072889e84cf 0x22c214dc537023d 0x88c45842a780ee 0xaae14780968553)) (q (w 0x313210bc2171161 0x9b432142ad981e 0xac6480824c84db 0x223a159c1550dc9) (w 0x1562e988b100aa 0x28141148537083d 0xc1098066856b 0x6160c288b08577))) (q (q (w 0x2032034c30b00d1 0x1fdc39942838506 0x6a60d486dc857f 0x1a6307806917e9) (w 0x82435742c3981a 0xb1616c88ab17fe 0xb1e39a85350e65 0x2b22164c2d70489)) (q (w 0xb640b441a5834a 0x32e065860e82d3 0x22c20b4c1690dc9 0x24c0d242cd82f2) (w 0x47c3a840938312 0xbec56a8654834b 0x6240bc80ef01ce 0x4fc08486c481df)))) (q (q (q (w 0x3bc45881eb1906 0x215c42287c505b2 0x1f12077c5851202 0x5e63b3873900ba) (w 0x12a0f5c13d00d9 0x3be00e81a501de 0x3bc3ce811f0039 0x9544c5815881df)) (q (w 0x308c0fb885f0a3a 0x624035822303be 0x77e04a8a4482b3 0x2fd44cf82890089) (w 0xda40cd80d2808b 0x150c2668097011a 0xb9c17185750dda 0x66e3a88049015e))) (q (q (w 0x66c09e8a1f0d61 0x2f720cdc7510ea6 0x1a9c11a813d0082 0x88e14482a514fa) (w 0x2e0c0eb81590111 0x2260c481fb03ee 0x2240ff822300f5 0x44c00280450f8a)) (q (w 0xebc09680010336 0x3bc29f88b10ba6 0x23432484f48113 0x82c10685fd012e) (w 0x19cc17680d30472 0x150c09e8693027e 0x126a046c6ed0e8e 0x234069c6b11572)))))) (q (q (q (q (q (w 0x1c9c05987530aea 0x174c266873d0ea2 0x5e2046c08901de 0xb1439d41598226) (w 0x2ba0bcc113052a 0x7ac129419b8082 0x5e40cd8209047e 0x1aca0bcc1590ba6)) (q (w 0x75e4558695027a 0x5e439487690222 0x174c044808d02b2 0x308a044c01d01de) (w 0x1a6a046c243066a 0x1e7c16c808d0376 0x1e743a2818900d6 0x1cbc49d879e811b))) (q (q (w 0x1d6c3ce8745011a 0x3bc29f88b10112 0xca046c1870113 0xac4019c3e902da) (w 0x2ffc395408d811a 0x1e0402a82d9008a 0x4b43ab874100a6 0x1a4c5e2898880ab)) (q (w 0x101433086b1027a 0x1d440968033029a 0x22404680550ea6 0x11602288b081df) (w 0x1d9c3e2816d83c6 0x542a0819282f3 0x50c09e86870082 0x5b438487af0d4e)))) (q (q (q (w 0x562e98543099a 0x2f5400a81d70ed1 0x3bc0bc8033029a 0x22404680550ba6) (w 0x2840af8a80802b 0x57e35380a188ce 0x57c02e80a10d29 0xec1a8847b0222)) (q (w 0x8fc61b40a18ba6 0x44608982c50e76 0x44439482270ed1 0x44c0ac80a1029a) (w 0x23402a801501de 0x7e200ac01d0112 0x15616c85cf0aea 0x1d143ce808d87d2))) (q (q (w 0x2243ba801d0f3e 0x1d3200ac0150eb6 0x2263a087510536 0x2863a082970e99) (w 0x21143de85370095 0x44600a808881df 0xb4c41c83650339 0x27a40cb807b05aa)) (q (w 0x1c14342820f07b2 0xb24362415f8a6e 0x13343de815f027e 0x93429b87be82bf) (w 0x57e0af858502da 0x57c62b816d0f01 0x1efa088c0150222 0x224089873500ba))))) (q (q (q (q (w 0x3bc14d80150222 0x3be00a81110112 0x3bc395805d0f01 0x5408880890226) (w 0x34408f879c80bb 0x21ea02ec01500ba 0x2da414180770a3e 0xa2408d80488113)) (q (w 0x224339820f00f6 0x69429c88b1000a 0x3be02e80150e9a 0x446644816d0f7d) (w 0xec1a880bd0459 0x93405ec5851202 0x46c353415f80ba 0x83c03d8289054a))) (q (q (w 0x22400281790d0e 0x5b40af85391162 0x17405e80ef0222 0x2b1c3cf4111802a) (w 0x14e445880890cf6 0x2f40888799049a 0x2f602e801501de 0x1ec301820d0bfd)) (q (w 0xb4c03b86810096 0x2ffc458800705aa 0x1e8c07c8013017e 0x133439a874d0dfa) (w 0x211402e83af002a 0x8fc30c4007817a 0x4c148807a8027 0x83c0d082d505a6)))) (q (q (q (w 0x1b41294013899a 0x3be0ac8750817f 0x2d601d83510169 0x3ac19c805b0299) (w 0x19cc1f580770796 0x2cc31288b106da 0x1c07788450e4e 0x1aba02dc05d017a)) (q (w 0x44610780f9828e 0x3bc14a81990302 0x11b411f80be81df 0x19c201dc03b03aa) (w 0x4460c080bf8222 0x534088823f0c69 0xee42280ef0076 0x3ac0a684051755))) (q (q (w 0x93429c88b100ee 0x16c089803b07d6 0x2f4422805d000e 0xee1b68798800f) (w 0x1dc0758c4f1605 0x1894458803b0cf6 0x1e743cc872f052a 0x17405e80070e8a)) (q (w 0x14e40bd4007802a 0x16e14b87568077 0x243202ec1c90e79 0x53461a8a490b42) (w 0x174394823f016a 0x1d8c39e875b00b6 0x54003876710ae 0x24c4584007803a))))))) (q (q (q (q (q (q (w 0x6240ef8092802b 0x24e40f878080bb 0x91205ec1f50e99 0x8dc39540eb8082) (w 0x1d8a088c24d01df 0x10dc61e405b80b6 0x1c13841598312 0x27e244809e82bf)) (q (w 0x5b635f813d0d3d 0x13a0bcc06d1605 0x3f40a6845114f2 0x312409e86a7021a) (w 0x9a07ec3e90a86 0x1224085812700a2 0x157429680f511fa 0x1a1c0d081ff0416))) (q (q (w 0xa9415186a70286 0x1b1c1f487af053e 0x3f402080af0ea6 0x1ee412683a70a7a) (w 0x9e3e280071892 0x57a028c1ad0341 0x9e003802702fa 0x5240188077007d)) (q (w 0x183c0ff8c1d0aba 0xc600283e9025a 0xe142b28039090d 0x82c01b8b3b0152) (w 0x157409f85250d0a 0x1e74089860f03fe 0x1eac14e82a10062 0x97439c83e905b2)))) (q (q (q (w 0x9c5fa88b10d4a 0x1edc29e81150ea2 0x23f2018c15f000e 0x149429680f5013e) (w 0x1b140a381ff0aba 0xb641f48031027a 0x9c0038751022a 0x8ec60e403182be)) (q (w 0x15d4024807b03fe 0xdc09e80d2806f 0x57c0038c490fca 0x15b201bc0270062) (w 0x72c211814f02a2 0x183c05480ab0732 0xb642ba85431892 0xa7c0038027006e))) (q (q (w 0xdc0aa80310546 0x1ef2018c0270062 0xde62487b70206 0xbbc178817114b9) (w 0x28c4225833907fe 0x56c135814d01c2 0x12415185270a52 0x9dc13782890166)) (q (w 0x27942758451012e 0x1bb43a580a70e9a 0xfe2ba8c490e8e 0x1a7c30781430359) (w 0x102c21e80190a6a 0xa5415282c7000a 0x5543ea8c77006e 0xc401b803f02be))))) (q (q (q (q (w 0x1da4013c007004e 0xde091824c8063 0x5ac0ed81b714f1 0x15ac3598405029a) (w 0x1d9c2ba873d0212 0x48c2ec80311892 0xfe013815f000e 0x12e4012839501a9)) (q (w 0x12241af845d013a 0x4f447e804f0d2a 0x42404786b308a2 0xfc26783e90aea) (w 0x1d9c018873d1892 0x17640e787610a6a 0x9c0af80070246 0x9600e80270eb6))) (q (q (w 0x68a013c53b0d6d 0x16e2018c5d30a7a 0xabc082403f851a 0xbfc6198008811f) (w 0x25e060824c8013 0x27e08c846f01fd 0x2fd40ff828907c9 0x11bc52940c18c1e)) (q (w 0x35615b85ba81a7 0x2dfa070c1d50421 0x244207ac5b9040a 0x1cea06ec0dd0ac6) (w 0x1c9c07ec6af0212 0xc0da81810e5e 0x2b0405440ff803a 0x2a64fe828f05be)))) (q (q (q (w 0x2882082c2250e81 0x2a611f80a90c8a 0x174c16781e70355 0x4b429f80530e82) (w 0x2a62ba80a880a7 0x1cea085c0b50299 0x80408cc6af1156 0xc39387390e5e)) (q (w 0x4f412f869a824f 0x8fc3cf8b8b0d76 0x9b20a1c79d01ae 0x12f40b783930842) (w 0x15c40ec839f06c6 0x51e2028c35024a 0x1334085823f0286 0x42e07f81270ba6))) (q (q (w 0x5340a28bd50d25 0x42c3a88745016a 0x2e2c06d410b803a 0x3bc11f81410106) (w 0x41407f810b0006 0x462041c10b01fe 0xc39c872f0302 0x1e7c0f280a8824f)) (q (w 0x133437b87930f3a 0x79402940a98ba6 0x8840f281d08287 0x2a408981431162) (w 0x42c07f8127047e 0x15c11e40a98106 0x194427482aa824f 0x14940e6852b0ab2)))))) (q (q (q (q (q (w 0x121404e80ab072a 0x15d40a080571572 0x14fc45882210ea6 0x1d443a287410e4e) (w 0x150c05487470dda 0x3fc2e980030106 0x5ba041c01d0216 0x1aba04ec36304da)) (q (w 0x60439d8405123e 0x18a054c0030e5e 0x8fc0a3879f0282 0x3fc2e984cd0152) (w 0x18e0418249029a 0x15c3588b410905 0x18c3a28141080a 0x18e0418249029a))) (q (q (w 0xecc3c0814111f5 0x4b4202812503b2 0xb2054c23f0ba6 0x18dc0a281fd012a) (w 0x6ac15a81af02e2 0x74410f8213059e 0x2a40a6846b03ca 0x174c0968113047e)) (q (w 0x26f400180ef01a2 0x3fc0318c391162 0x3fc03181050106 0x5341608696805b) (w 0x8fc02980d7019a 0xc29f87410e56 0x14c11888b080a7 0x3fc01684fb00c6)))) (q (q (q (w 0x1e62016c01d0106 0x50402b40538176 0x18e09e86ba80af 0x2a62041c0030385) (w 0x20a04ac3cd1536 0x1dc05140a9805a 0x300448a407787da 0x2ae142872a8147)) (q (w 0x336399853d0385 0x29c001802d012d 0x7941014097805a 0x346016800318da) (w 0x35e126897503a5 0x11ac180857f0121 0x35c10c87fd01e2 0xd402b824d03a2))) (q (q (w 0x51411f800318da 0x25c01682bb01a2 0x10841b18a74806b 0xb3c0f683930072) (w 0x10140ec839f024a 0x15c1268061186a 0x25c11f8035029a 0xb40018c6d075e)) (q (w 0xb40018c6d0406 0xb40018c6d00de 0x31dc0414035803a 0xd600e802d006a) (w 0x245201cc0ab0e65 0xc1108c1d154a 0xd43a5826707d2 0x1be016800318da))))) (q (q (q (q (w 0x88417080a31839 0x93429e88b10e76 0x15c0a087330d5e 0xb40018c6d00da) (w 0x1b601a814500de 0xa240f3885b1161 0x5e416781ab05a2 0x3f2041c23f17fe)) (q (w 0x20c39780030282 0x31b40a2806d049a 0x1bc02b802d0006 0xa1a02bc01d006a) (w 0x15c016800318da 0x44c11081d080db 0x2a45fd85dd1162 0x1b401c802d03ca))) (q (q (w 0x15c016800318da 0x932016c01d006a 0x244435b403590fe 0x22c201cc5370f02) (w 0x9c35f4057926e 0x1b65fc8bfe804f 0x22c2037c1bd1161 0x1fc45840838372)) (q (w 0x22e0f0808a80ff 0x22c204bc1fb1161 0x7843ea40a38312 0x1e603c88b08153) (w 0x22c203ec07d1161 0x7844504085810a 0x3464fd88b08157 0x2b7a06bca991161)))) (q (q (q (w 0x4bc45840ef83c2 0x3f656588b081e3 0x22c207fc1e115e1 0x2154458410b96d2) (w 0x4b628888b08227 0x22c2097c87b1161 0x205c4584143834e 0x51e0f888b0828b)) (q (w 0x22c20a7c40b1161 0x60c45841518e1a 0x56e0f08a6882ab 0xcca0afc1e91161) (w 0x2104458416b83c2 0x5c61e188b082df 0x22c20bcc41b1161 0x1ac458411b8236))) (q (q (w 0x4600888b080d7 0x22c20bdc9ff1161 0x9ec458406780ce 0x1600288b08303) (w 0x22c203bc0771161 0x24458405d80ba 0x35606a88b08013 0x22c20c1c2751161)) (q (w 0x254458415982b2 0x22604488b0812b 0x12a0b2c1651161 0x244437241879746) (w 0x8fc36c81410d52 0x4ec01686cf003a 0x62648886c08283 0x504016813b0d99)))))))) (q (q (q (q (q (q (q (w 0x14f40f940038006 0xc0ee8036805b 0x5060e9824a8277 0x1ee20c9c00305f1) (w 0x96c3a5419984b6 0x3ee07d8042833b 0x1b920cec1dd0339 0x9436886cf1276)) (q (w 0x9a40b441a38006 0x3ee09a80fa82d3 0x91a0d2c0030246 0x1d6c359811d0a4a) (w 0x17641f4812d026a 0x3ec001873d0ed2 0x3ee0d1824b034a 0x1d2c3b0893b0f71))) (q (q (w 0xc12580fb0a7a 0x77400181c681f7 0x68e1fd867e823b 0x1b120a0c0fb0281) (w 0x4d41be879d0952 0x93408a83e900ae 0x1b8c3a881dd0f8a 0x50407d8003004a)) (q (w 0x3ec3db81dd04b6 0x1b7429a86de80af 0x506149827881f7 0x7743a581030ea5) (w 0x303437241038e9a 0x267c3dc41a58dbe 0x18411f801b0a6a 0x4ec0ee824d01f6)))) (q (q (q (w 0xcc40b3401b8206 0x1ff40bd809101ca 0x2ea072c46b06a6 0x184020813900a2) (w 0x774001824d026a 0x40c11f801b0276 0x30340f187988037 0x6e00d801c80a3)) (q (w 0xe3403e806f0129 0xe240a3855c812b 0x19a05dc52d07c2 0xa640434067842e) (w 0x3c4069811702f6 0x1de154807681e3 0x1d6a07dc25b0ec1 0x1cf2081c6d1080e))) (q (q (w 0x25c209dc0030336 0x4ea064c2cb0192 0x10bc2db8289021e 0x294c02780870082) (w 0xfa405d80f311fa 0x43e00180570036 0x2060c6895d0101 0x2d4c04080f106b9)) (q (w 0x2540878135025a 0x3cc47e83e904d2 0x7400d80570176 0x14f40188760812b) (w 0x6740cc8031849a 0x3c604a81dd0006 0x674126853d00d9 0xc07881350082))))) (q (q (q (q (w 0x1b600e809503ba 0x9f41024095823a 0x3c61b389e707de 0x1a5a087c46b01a6) (w 0x5b429d86b7027a 0x5042ee8911023b 0xe9c16c810f0596 0x25412587e5047e)) (q (w 0x1b400d805704d2 0x5a4368401b803a 0xc00d80070d9e 0x95a02bc135000f) (w 0x1cf405980570082 0x15e13480030ea2 0x1acc3b488ab0eb5 0x4d4020804300db))) (q (q (w 0x10e001800700ae 0x1b143e289110f39 0x15c11f81350086 0x4dc3494007800e) (w 0x1e003801c8087 0x1b943cf8c7b16f5 0x1e4c034879e80af 0x1e640f186de80d3)) (q (w 0x6d429c87630f7e 0x2ce1f1874c812b 0x4043cc82c30f3d 0x1efa080c591047e) (w 0x16a087c59107c6 0x49a02dc5910006 0x1cf41498693027a 0x83c0c541278006)))) (q (q (q (w 0x4fc09e86730d26 0xc39e81270336 0xb2c3a284050ea6 0x9a400d80070492) (w 0x1cf41498042824f 0x4d402080af0006 0x1cf43a681270d9e 0x27409240438006)) (q (w 0x30d42b8848b091e 0x1d6c3688103080a 0x1334001875d0ed2 0x1c12482cb0b22) (w 0x27611f82690036 0xdf4057c10b0d0d 0x1ebc3df80570026 0xb2c2c8859b0e12))) (q (q (w 0x9a400d80070492 0x1a6a009c043013a 0x15e4cf8b8b00c6 0x1b64345813d0189) (w 0x274009814100ae 0x6c00382490596 0x4e021823f04d2 0x2ba02bc1c50ed1)) (q (w 0x6840ff820f02a2 0x244434440638f7e 0x18c0a081370d36 0x21409a804100ae) (w 0xc021823f0026 0x6c00382490596 0xc04a401384d2 0x15e02180130b22)))))) (q (q (q (q (q (w 0x14a01dc03b0ec5 0x15c09a803b07c6 0xc0098043047e 0x1c12482cb0b22) (w 0x6c00b82690036 0xee02d8013800e 0x10e00985910141 0x93406d899f10a1)) (q (w 0x1644021823f00d2 0x692029c03b0026 0x10c080810f03c6 0x14e2c8803b00a6) (w 0x4d40c4823f0071 0x8fc03481b501b6 0x14c01d80430436 0x27f201cc0130b22))) (q (q (w 0xee1348a490192 0x1b4409b8a0b02b9 0xc39e823f0076 0x7bc2b9859104d2) (w 0x31341448945078e 0x1c00d84fb0256 0x143c0aa403b8072 0xd6c40882290087)) (q (w 0x1363a0804d0022 0xd6c40880430569 0x31341308011049a 0xe427d812b03de) (w 0x6c00385910026 0x4406081728023 0xa240098591009a 0x98419784b307f6)))) (q (q (q (w 0x7bc27d812b189a 0xec00d8039000e 0x46028827e800f 0x1b92003c0070039) (w 0x85c29840138196 0xc01281a88037 0x37c08d40399892 0xee144819f00ca)) (q (w 0x1ea021c1790029 0x3c14480831732 0x39c4cd8ae50012 0x1ff4284807101fa) (w 0xabc0ac4009829e 0x4bc04b806f040e 0x19ca026c0a301aa 0x1463a686cf06da))) (q (q (w 0x1c39382c7030d 0x7fc0a1803e80a7 0xe240a8852101e6 0xc39e80090be2) (w 0x2602980d5000a 0x11ac3fe818f0121 0xa2403d8036807f 0x3cc0ff81430b72)) (q (w 0x17c41c481510a42 0xc07e803f18c2 0x14c01c814f000a 0x1d2c0538272806f) (w 0x18e421e81f280af 0x5f40d6860e80b7 0xa9c001804b0246 0x16c01f8c610032))))) (q (q (q (q (w 0x140a7803700ae 0x6600e80530072 0xde05683df0261 0x11c01b80a50299) (w 0x214002827100c2 0x14c0bc8113020e 0x5dc09140378032 0x1040728c61049a)) (q (w 0xc01b8009029e 0x44c0838085026a 0x7400c805302f2 0x1cbc490873a8013) (w 0x2405a814d003a 0x1c10486af0e4e 0x1b3c04480128033 0x640008003004a))) (q (q (w 0x83c06140138012 0x6445fa807b0d0e 0x56414482b900a2 0x7402682a700fa) (w 0x53400280010026 0x4e0048019016a 0x4c01bc0850085 0x274a004c0190012)) (q (w 0xaf42bf84a91086 0x138c3978b53093a 0x61439d872700ce 0xfa40a486af0966) (w 0x9403b80bb01e6 0x82400480030d9a 0x148406b4013800e 0xfa41048a910102)))) (q (q (q (w 0x240038013010a 0x24070801c8027 0x1c39380030e52 0x23439d40138026) (w 0x240098739003a 0x1c39380030e52 0xfa402a86e48027 0x1b8c36886cf0033)) (q (w 0xe60048003004a 0x34c08b8a6d010d 0x45c0c78086807f 0x10b4043404381a6) (w 0x50c1f385b50b72 0xfc2f885210a2a 0x2ec038815f055e 0x13c0d98086807f))) (q (q (w 0xfa40798a5311fa 0x2ec06a803f054e 0x4c00480030072 0xd7419681288073) (w 0x4b41c480b10fe2 0x44c1f480051522 0x214009800902f2 0xaca01cc01d0072)) (q (w 0x437186cf0076 0x4c01c8003004a 0xde01c8013006e 0x354114821706b5) (w 0xe400480370302 0x2dc07740098026 0x4e076880504b2 0xde00480a904e1))))))) (q (q (q (q (q (q (w 0x3ea01cc1630011 0xee00480030bce 0xfa400e80550f71 0xbc29e874b0f6e) (w 0xec01b80091892 0xf8c00c86de805f 0x1b3c36886e1170a 0xc01280090dc6)) (q (w 0x1d8c00f824c8033 0x4d4359401f8006 0xc3ad87691156 0x4dc35040378032) (w 0xdc1f187bf0376 0xde00c8009017a 0xc39e804904ad 0x1a6c45586888077))) (q (q (w 0xec036810d0d4e 0x53409b81350082 0xc01b83e90066 0xce00e802f0032) (w 0x4d436282150759 0x1f140a6801d0f3a 0xcc0178751016a 0x2d448040198032)) (q (w 0x1cea00cc019005e 0xc3938729181a 0x240038735005f 0x5c066801c8067) (w 0xcc00380190012 0x1d2c2c681f48067 0x1d8201bc0090e9a 0x2a401dc00304e6)))) (q (q (q (w 0x1634115403f8012 0xfc0048039191a 0xca01bc01d006e 0x9240a6858f003e) (w 0x2200fc0370032 0x9240a6858f0166 0x69201fc0190073 0x163c00f803f0022)) (q (w 0x64124814d0012 0x1ee2008c01d006e 0x1b92016c009005a 0x14f4120403f8182) (w 0xce00480330e96 0x2401980310059 0x13c35f40318006 0x1e5c23580d301ba))) (q (q (w 0xb4018858d18c2 0x6400883e90066 0x740088019002e 0x15740ad8b588023) (w 0xe2429683e1032a 0x4c07780750086 0x24001821d01da 0x4e00c801100e2)) (q (w 0xb600480070199 0xc3b0853d0075 0x9f457e40318012 0x17c07985df0156) (w 0xc0a980130082 0x1c409a83e90012 0x6401680110062 0xe4009c01d006e))))) (q (q (q (q (w 0x1b02016c01f0032 0xf8c3df87991242 0x163c016801f0012 0x640098249029a) (w 0x2600e8011026a 0x2400c80170025 0x4600381110013 0x3b452280a30fc5)) (q (w 0x52a009c00902ca 0x5da00bcb93122e 0x1e40ab4019820e 0x5600a816f00fe) (w 0x7e0048c7704e5 0x1afc0cb813f0cfd 0x9343dc80dd05b2 0x7c3b0874b0f2e))) (q (q (w 0x4cc0048c770006 0x7e00e800918ee 0x1b3c12282d90dc9 0x1c36686df0da2) (w 0xb600f8003004a 0x102018c00301d5 0x1e02019c003027e 0x214429b8775008a)) (q (w 0x4004824d020a 0x1e6201bc01f0022 0x1b7c01cc7bf008a 0x4400080370e9a) (w 0x38c1664037803e 0x34409a86f30382 0x9340828537000a 0x28c01b80090006)))) (q (q (q (w 0xee00f80110002 0x5407480d10c81 0x44051803b007a 0x2410d801f006e) (w 0x3b416b82cc8023 0x161448087510d8a 0xb409a801f0002 0x44422801d0022)) (q (w 0xb6003802e802b 0xbe008800310ad 0x742c2859d0ea1 0x322c0088015005e) (w 0x37439d40158022 0x82435787270e5e 0xbe00e8011000e 0x7c00080330489))) (q (q (w 0xa040c14033805e 0x4004803300ba 0x11ac0bf8b890512 0x54008858f029a) (w 0x7400f802f0146 0x1d6c06e8768805f 0x4fc00186b30e7a 0x4fc018802c8067)) (q (w 0xbc018c01f0066 0xd244f440338022 0xa427b86470c3a 0x26c01081610056) (w 0x1b443ab867507b2 0x5a010c0090006 0x840a4822f04c6 0x8c01982f5118e)))))) (q (q (q (q (q (w 0x163c0a6846b14b6 0x7c26680090006 0x542cd80110ba6 0x5e00e802f005a) (w 0x1c39a8039003d 0x1b7c3a680030ec6 0x4243df4021802e 0x743a6813f0d82)) (q (w 0x1efa011c0170f32 0x8401182f50c1e 0xc00b87630e9a 0x1ca405f8726802f) (w 0x25c2010c0070006 0x8407680a30ace 0x5c00f8139026a 0x54008858f029a))) (q (q (w 0x1ca407c87268043 0x42011c0070006 0x2072014c0210062 0x6c400580b90116) (w 0x4d401180ed12e2 0x23e4010802905ea 0xc2c7814d08d6 0x54008801f0012)) (q (w 0x5a005c01d002e 0x3b44b8401f8272 0x242c781b1029a 0x1cd406c801f003a) (w 0x4400a80170016 0x2401a400b800e 0x1b3c15986e28023 0xc01286d1033e)))) (q (q (q (w 0x28a43724015827a 0x1aa436886e3003a 0x560018025002a 0x5e0048007057d) (w 0x1c39981210499 0x264119824c803f 0x532010c015003e 0xe9c04c85dd0bb6)) (q (w 0x8408e8017003a 0x8607b80150012 0x4840018009038d 0xcba011c0030ec2) (w 0x244d883670a0a 0x3c2012c46b0016 0x1f941d38a5305b2 0x2c004846b049a))) (q (q (w 0x12ca014c023002a 0x12242dc85230aa2 0xe7c228828906fa 0x23345fa81af03b2) (w 0xb642ee89cf080a 0x7406784bb074e 0x53412687e500b2 0x2c00a80090052)) (q (w 0x32010c0230042 0x3d431c82af02e2 0x9406383ef031e 0x2c23585df0012) (w 0x5400f858d02ca 0x8cc00e80210ba6 0x207c0d1400d8042 0x1d2c06987b906ce))))) (q (q (q (q (w 0x24001858d0ec2 0x54010801d0016 0x318417c401f801a 0x240068bfb0006) (w 0x1634008400d803e 0x36006801d0dba 0x1ca2008c06b0f9d 0x600380030002)) (q (w 0x60405180d50021 0x3843934011828a 0x44000800b000e 0x3132008c00b09f6) (w 0x1abc0ea82d704fa 0x111c34c8674803f 0x26c41e383cf07f6 0x1d5c005809f08d6))) (q (q (w 0x440018009111a 0x64a010c015001a 0xc446802110b2 0x5400680110012) (w 0x5d412786768043 0xfec14484470672 0x26c462683c7079e 0x44004809f08d6)) (q (w 0x840058015001a 0x4ac15687408047 0x163c14581930a7e 0x440108023029a) (w 0x3400a84fb0012 0x2a010c01d0016 0x1b3c00a800d007e 0x3601080030da2)))) (q (q (q (w 0x3200ac0dd0f89 0x42ec40218272 0x1cba000c0090006 0x4d400640238232) (w 0x1b1400a8264804b 0x1d443b3879d004a 0x1c9a00ac003023e 0xe9a011c0070046)) (q (w 0x1f942ee80271156 0x9f40ac40298012 0x291c00180d10082 0x8c00080290146) (w 0x8e00a8025001a 0xb3406880e30ca9 0x45416b80050146 0x8c36287510e72))) (q (q (w 0x240038001004a 0x19da000c015001a 0x223429f87410126 0xc01080150002) (w 0x5c0e140018012 0x6a00ac011000b 0x23c0c7800f018e 0x354005801308d6)) (q (w 0x3e000800d002a 0x24842ee401384a2 0x4c01387e5074e 0x3c0a680250012) (w 0x1cc007c0010022 0x6440240118012 0x1d843a5888501fe 0x31842c680ed02d6))))))))) (q (q (w 0x9400480030022 0x160068005001e 0xc394801f0e4d 0xf1a003c00b000e) (w 0x6fa008c97108d6 0x1e043ba84930256 0x14fc3a086b70382 0x24001824d111a)) (q (w 0x94007800509f6 0x42001c00b0002 0xc2c7814d01da 0x2c000800d000e) (w 0xe8005004a 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1.H4 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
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
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3193 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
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
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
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
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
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
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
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
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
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
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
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
  intro h80 h95 h97 h112 h117 h125 h128 h143
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u143 := posOk (f:=f) (i:=143) ((endpointIff z 14 (by decide)).mpr h143)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u48 := (R u112 Z2435 112)
  have u53 := (R u117 Z2700 117)
  have u61 := (R u125 Z3124 125)
  have u63 := Z3230
  have u127 := Z3231
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u205 := (R u143 Z3460 143)
  have u208 := (R u143 Z3462 143)
  have u210 := (R u143 Z3463 143)
  have u212 := (R u143 Z3464 143)
  have u213 := (R u143 Z3465 143)
  have u215 := (R u143 Z3467 143)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u179 := (R Z3791 u214 214)
  have u211 := (R u212 Z3830 212)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3840 u214 214)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3863 u214 214)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3878 u214 214)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3885 u214 214)
  have u2 := Z3893
  have u66 := Z3894
  have u126 := (R u127 (R u125 (R u117 Z3152 117) 125) 127)
  have u121 := (R u127 (R u125 (R u117 Z3161 117) 125) 127)
  have u109 := (R u127 (R u125 (R u117 Z3164 117) 125) 127)
  have u93 := (R u127 (R u125 (R u117 Z3165 117) 125) 127)
  have u131 := (R Z3343 u209 209)
  have u133 := (R Z3363 u207 207)
  have u136 := (R Z3392 u206 206)
  have u140 := (R Z3432 u206 206)
  have u142 := (R Z3451 u206 206)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have good : Claims4 f s2396633 := ⟨⟨⟨⟨⟨(R u1 Z8 1),Z1185,Z2065,Z3491⟩,⟨Z344,(R (R Z1390 u95 95) u123 123),(R (R Z2297 u61 61) u173 173),Z3914⟩,⟨(R u80 Z598 80),(R u63 Z1569 63),Z2681,(R Z4011 u121 121)⟩,⟨Z948,Z1867,(R (R Z3013 u121 121) u126 126),(R Z4113 u126 126)⟩⟩,⟨⟨(R u65 Z128 65),Z1217,(R u34 Z2128 34),Z3641⟩,⟨(R u80 Z388 80),Z1411,(R u63 Z2396 63),Z3936⟩,⟨(R (R Z692 u16 16) u142 142),(R u34 (R u1 Z1663 1) 34),(R u125 (R u117 Z2746 117) 125),(R Z4031 u121 121)⟩,⟨(R u82 Z998 82),(R u98 Z1937 98),Z3087,Z4142⟩⟩,⟨⟨(R u65 Z231 65),Z1254,Z2200,Z3765⟩,⟨Z471,Z1439,(R u34 (R u18 Z2560 18) 34),Z3957⟩,⟨(R u112 (R u80 Z819 80) 112),Z1763,(R Z2829 u53 53),(R Z4053 u93 93)⟩,⟨Z1076,Z1991,(R (R Z3198 u61 61) u190 190),(R Z4165 u121 121)⟩⟩,⟨⟨Z300,(R u82 Z1329 82),(R Z2244 u48 48),Z3866⟩,⟨Z548,Z1510,(R (R Z2642 u119 119) u123 123),(R Z3978 u121 121)⟩,⟨(R u82 Z903 82),(R u34 Z1800 34),(R Z2911 u128 128),Z4073⟩,⟨Z1129,Z2040,(R u63 Z3265 63),Z1129⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1192,Z2083,Z3521⟩,⟨Z348,Z1394,Z2329,Z3918⟩,⟨Z620,Z1606,Z2696,(R Z4015 u126 126)⟩,⟨Z961,(R u117 Z1881 117),(R u63 Z3024 63),Z4118⟩⟩,⟨⟨Z158,Z1224,(R u98 Z2152 98),Z3665⟩,⟨(R u1 Z426 1),Z1418,(R u63 Z2402 63),Z3940⟩,⟨(R u80 Z701 80),(R u34 (R Z1729 u2 2) 34),Z2768,Z4035⟩,⟨(R u82 Z1010 82),(R u98 Z1948 98),(R Z3093 u188 188),(R Z4148 u121 121)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1286 u93 93) u121 121),(R Z2218 u111 111),Z3794⟩,⟨Z512,(R (R Z1469 u61 61) u157 157),(R u98 (R u82 Z2586 82) 98),Z3962⟩,⟨(R u80 Z824 80),Z1770,(R Z2880 u184 184),(R Z4058 u93 93)⟩,⟨(R u18 Z1083 18),(R (R Z2008 u111 111) u119 119),(R (R Z3202 u61 61) u190 190),(R u18 Z1083 18)⟩⟩,⟨⟨Z310,Z1341,(R u112 Z2254 112),Z3896⟩,⟨Z555,Z1516,Z2647,Z3982⟩,⟨(R u82 Z910 82),(R u34 Z1813 34),Z2932,(R Z4078 u126 126)⟩,⟨(R Z1153 u151 151),(R u112 Z2045 112),(R u63 Z3271 63),(R Z1153 u151 151)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1205,(R (R (R Z2111 u97 97) u109 109) u121 121),Z3561⟩,⟨Z352,Z1399,Z2338,Z3923⟩,⟨Z628,(R (R Z1630 u16 16) u160 160),(R u117 Z2732 117),Z4019⟩,⟨Z966,(R u34 Z1906 34),(R u63 Z3031 63),(R Z4123 u126 126)⟩⟩,⟨⟨(R Z191 u66 66),Z1231,Z2166,Z3690⟩,⟨(R u65 Z443 65),Z1425,(R u112 (R u80 Z2479 80) 112),(R Z3945 u93 93)⟩,⟨(R (R Z776 u95 95) u111 111),(R u98 Z1739 98),Z2795,Z4043⟩,⟨Z1025,Z1959,Z3117,(R Z4152 u126 126)⟩⟩,⟨⟨Z249,(R u18 Z1297 18),Z2223,Z3817⟩,⟨Z522,Z1500,Z2610,Z3966⟩,⟨(R u18 (R u1 Z840 1) 18),Z1789,Z2897,(R Z4063 u93 93)⟩,⟨(R u82 Z1107 82),Z2014,(R u63 Z3236 63),(R u82 Z1107 82)⟩⟩,⟨⟨Z333,(R Z1366 u155 155),Z2258,Z3901⟩,⟨Z559,Z1540,Z2655,Z3988⟩,⟨Z917,(R u98 Z1829 98),(R (R Z2938 u61 61) u185 185),(R Z4101 u126 126)⟩,⟨Z1158,(R u112 Z2052 112),Z3318,Z1158⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1213,Z2117,Z3633⟩,⟨(R (R Z377 u16 16) u136 136),Z1403,(R u112 Z2368 112),Z3929⟩,⟨(R (R Z669 u93 93) u109 109),(R u80 Z1644 80),(R u117 Z2736 117),Z4026⟩,⟨(R u18 Z981 18),(R u34 Z1922 34),Z3042,(R Z4129 u109 109)⟩⟩,⟨⟨(R u1 Z213 1),Z1239,(R Z2192 u171 171),Z3704⟩,⟨(R u65 Z450 65),Z1430,(R Z2513 u53 53),Z3950⟩,⟨(R u112 (R u80 Z812 80) 112),Z1746,(R u63 Z2815 63),Z4048⟩,⟨(R u117 Z1053 117),(R Z1983 u167 167),(R (R Z3122 u123 123) u128 128),(R Z4157 u126 126)⟩⟩,⟨⟨(R Z272 u2 2),(R u82 Z1322 82),Z2232,Z3848⟩,⟨Z541,Z1504,Z2623,(R Z3971 u109 109)⟩,⟨(R u82 (R u65 Z866 65) 82),(R Z1794 u97 97),(R (R Z2907 u119 119) u128 128),Z4068⟩,⟨(R u82 Z1115 82),Z2021,(R u63 Z3244 63),(R u82 Z1115 82)⟩⟩,⟨⟨Z340,Z1375,(R u112 Z2266 112),Z3907⟩,⟨(R (R Z587 u16 16) u140 140),(R u63 Z1562 63),Z2673,(R Z3998 u109 109)⟩,⟨Z934,(R u98 Z1841 98),Z2978,Z4108⟩,⟨(R (R Z1179 u95 95) u119 119),Z2056,Z3378,(R (R Z1179 u95 95) u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1188,Z2070,Z3495⟩,⟨Z345,(R Z1391 u123 123),(R (R Z2299 u61 61) u173 173),(R Z3915 u121 121)⟩,⟨(R u80 Z608 80),(R u63 Z1571 63),Z2682,(R Z4012 u121 121)⟩,⟨Z950,Z1874,(R (R Z3016 u121 121) u126 126),(R Z4114 u109 109)⟩⟩,⟨⟨(R u65 Z129 65),Z1218,(R u98 Z2145 98),Z3642⟩,⟨(R u80 Z399 80),Z1412,(R u63 Z2398 63),(R Z3937 u121 121)⟩,⟨(R (R Z693 u16 16) u142 142),(R u34 (R u1 Z1666 1) 34),(R (R u117 Z2749 117) u119 119),Z4032⟩,⟨(R u82 Z1000 82),(R u98 Z1942 98),Z3088,Z4145⟩⟩,⟨⟨(R u65 Z232 65),Z1259,Z2205,Z3773⟩,⟨Z472,Z1441,(R u34 (R u18 Z2561 18) 34),(R Z3958 u121 121)⟩,⟨(R u112 (R u80 Z821 80) 112),Z1764,Z2859,(R Z4054 u93 93)⟩,⟨(R u18 Z1077 18),Z1997,(R (R Z3199 u61 61) u190 190),(R (R Z4166 u121 121) u126 126)⟩⟩,⟨⟨Z307,(R u82 Z1332 82),(R u112 Z2250 112),Z3868⟩,⟨Z550,Z1513,(R Z2643 u119 119),Z3979⟩,⟨(R u82 Z906 82),(R u34 Z1801 34),Z2916,Z4075⟩,⟨Z1133,Z2041,(R u63 Z3266 63),Z1133⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1196,Z2088,Z3525⟩,⟨Z349,Z1395,Z2335,Z3919⟩,⟨Z621,Z1617,Z2697,(R Z4016 u126 126)⟩,⟨Z962,Z1882,(R u63 Z3025 63),Z4120⟩⟩,⟨⟨Z159,Z1226,(R u98 Z2154 98),Z3668⟩,⟨(R u65 Z434 65),Z1421,(R u112 Z2472 112),Z3942⟩,⟨Z722,(R u98 Z1735 98),(R Z2776 u53 53),Z4038⟩,⟨(R u82 Z1011 82),(R u98 Z1949 98),(R Z3094 u188 188),Z4149⟩⟩,⟨⟨(R u65 Z239 65),Z1288,(R (R Z2219 u111 111) u123 123),Z3800⟩,⟨Z517,(R (R Z1470 u61 61) u157 157),(R u98 (R u82 Z2587 82) 98),Z3963⟩,⟨(R u18 (R u1 Z833 1) 18),Z1777,(R Z2881 u184 184),(R Z4059 u93 93)⟩,⟨(R u18 Z1089 18),(R (R Z2009 u111 111) u119 119),(R u63 Z3233 63),(R u18 Z1089 18)⟩⟩,⟨⟨Z320,Z1345,(R u112 Z2255 112),Z3897⟩,⟨Z556,Z1519,Z2652,Z3984⟩,⟨(R u82 Z912 82),(R u98 Z1826 98),(R (R Z2933 u61 61) u185 185),(R Z4083 u109 109)⟩,⟨(R Z1154 u151 151),(R u112 Z2046 112),(R u63 Z3273 63),(R Z1154 u151 151)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z1210,(R (R Z2112 u97 97) u109 109),Z3582⟩,⟨Z353,Z1400,Z2339,(R Z3924 u93 93)⟩,⟨Z634,(R (R Z1631 u16 16) u160 160),(R u117 Z2733 117),Z4022⟩,⟨Z967,(R u34 Z1910 34),(R u63 Z3035 63),(R Z4125 u109 109)⟩⟩,⟨⟨Z194,Z1234,Z2170,Z3691⟩,⟨(R u65 Z446 65),Z1427,(R (R u112 (R Z2482 u111 111) 112) u128 128),Z3946⟩,⟨(R u80 Z806 80),(R u98 Z1740 98),(R Z2805 u126 126),Z4044⟩,⟨Z1037,Z1970,(R (R Z3118 u123 123) u128 128),Z4154⟩⟩,⟨⟨Z261,(R u18 Z1299 18),Z2226,Z3818⟩,⟨Z525,Z1501,(R Z2616 u179 179),Z3967⟩,⟨(R u82 (R u65 Z859 65) 82),Z1790,Z2898,(R (R Z4064 u93 93) u126 126)⟩,⟨(R u82 Z1109 82),Z2015,(R u63 Z3241 63),(R u82 Z1109 82)⟩⟩,⟨⟨Z334,(R Z1367 u155 155),Z2259,(R Z3902 u93 93)⟩,⟨Z560,(R (R Z1551 u93 93) u126 126),Z2656,Z3994⟩,⟨Z922,(R u98 Z1836 98),Z2965,Z4103⟩,⟨Z1161,Z2053,Z3325,Z1161⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1214,(R u34 Z2122 34),Z3635⟩,⟨(R (R Z378 u16 16) u136 136),Z1404,(R u112 Z2370 112),(R Z3930 u109 109)⟩,⟨(R (R Z670 u93 93) u109 109),(R u80 Z1646 80),(R u125 (R u117 Z2743 117) 125),Z4027⟩,⟨(R u18 Z983 18),(R u34 Z1924 34),Z3071,(R (R Z4130 u109 109) u121 121)⟩⟩,⟨⟨(R Z218 u133 133),Z1241,(R Z2193 u171 171),Z3729⟩,⟨(R u65 Z452 65),Z1433,(R (R Z2538 u97 97) u121 121),(R Z3951 u109 109)⟩,⟨(R u112 (R u80 Z813 80) 112),Z1751,(R u63 Z2823 63),(R Z4049 u126 126)⟩,⟨(R u117 Z1059 117),(R Z1984 u167 167),(R Z3123 u128 128),(R Z4162 u121 121)⟩⟩,⟨⟨Z276,(R u82 Z1323 82),Z2233,Z3849⟩,⟨Z542,Z1506,Z2624,Z3974⟩,⟨(R u18 (R Z900 u2 2) 18),(R Z1795 u97 97),(R Z2908 u119 119),(R Z4069 u109 109)⟩,⟨(R u82 Z1120 82),Z2027,(R u63 Z3245 63),(R u82 Z1120 82)⟩⟩,⟨⟨Z341,Z1381,(R u112 Z2267 112),(R Z3908 u109 109)⟩,⟨(R (R Z588 u16 16) u140 140),(R u63 Z1563 63),Z2678,Z4006⟩,⟨Z935,Z1850,Z2989,Z4110⟩,⟨(R (R Z1180 u95 95) u119 119),(R u112 Z2057 112),Z3380,(R (R Z1180 u95 95) u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1190,Z2076,Z3496⟩,⟨Z346,(R (R Z1392 u95 95) u123 123),(R (R Z2300 u61 61) u173 173),Z3916⟩,⟨Z615,(R u63 Z1572 63),Z2690,Z4013⟩,⟨Z952,(R Z1875 u53 53),(R u63 Z3019 63),Z4116⟩⟩,⟨⟨(R u65 Z130 65),Z1222,(R u98 Z2148 98),Z3644⟩,⟨Z402,Z1413,(R u63 Z2399 63),Z3938⟩,⟨(R (R Z694 u16 16) u142 142),(R u34 (R u1 Z1668 1) 34),Z2753,(R Z4033 u126 126)⟩,⟨(R u82 Z1007 82),(R u98 Z1943 98),Z3089,Z4146⟩⟩,⟨⟨(R u65 Z233 65),Z1264,Z2211,Z3774⟩,⟨(R Z506 u66 66),Z1446,(R u98 (R u82 Z2577 82) 98),Z3959⟩,⟨(R u112 (R u80 Z822 80) 112),Z1765,Z2862,(R (R Z4055 u93 93) u109 109)⟩,⟨(R u18 Z1081 18),(R (R Z2005 u111 111) u119 119),(R (R Z3200 u61 61) u190 190),(R Z4167 u126 126)⟩⟩,⟨⟨Z308,(R u82 Z1334 82),Z2252,Z3891⟩,⟨Z551,Z1514,(R (R Z2645 u119 119) u123 123),(R Z3980 u126 126)⟩,⟨(R u82 Z907 82),(R u34 Z1802 34),Z2922,(R Z4076 u121 121)⟩,⟨Z1136,(R u112 Z2042 112),(R u63 Z3268 63),Z1136⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1199,Z2089,Z3547⟩,⟨Z350,Z1397,Z2336,Z3921⟩,⟨Z622,(R Z1628 u160 160),Z2699,Z4017⟩,⟨Z963,(R u117 Z1894 117),(R u63 Z3029 63),(R Z4121 u121 121)⟩⟩,⟨⟨(R Z188 u66 66),Z1228,(R u98 Z2157 98),Z3670⟩,⟨(R u65 Z437 65),Z1423,(R u112 (R u80 Z2474 80) 112),Z3943⟩,⟨Z724,(R u98 Z1736 98),(R u117 Z2782 117),Z4039⟩,⟨(R u82 Z1012 82),(R u98 Z1950 98),(R Z3096 u188 188),Z4150⟩⟩,⟨⟨Z244,(R u18 Z1290 18),(R (R Z2221 u111 111) u123 123),Z3813⟩,⟨Z518,(R (R Z1471 u61 61) u157 157),Z2594,Z3964⟩,⟨(R u18 (R u1 Z836 1) 18),Z1778,(R Z2883 u184 184),(R Z4061 u93 93)⟩,⟨(R u18 Z1094 18),(R (R Z2010 u111 111) u119 119),(R u63 Z3234 63),(R u18 Z1094 18)⟩⟩,⟨⟨Z329,(R Z1363 u155 155),(R u112 Z2256 112),Z3899⟩,⟨Z557,Z1520,Z2653,(R Z3985 u93 93)⟩,⟨(R u82 Z914 82),(R u98 Z1827 98),(R (R Z2934 u61 61) u185 185),Z4095⟩,⟨(R Z1155 u151 151),Z2047,(R Z3290 u48 48),(R Z1155 u151 151)⟩⟩⟩,⟨⟨⟨(R Z113 u131 131),Z1211,(R (R (R Z2115 u97 97) u109 109) u121 121),Z3613⟩,⟨Z366,Z1401,Z2348,Z3925⟩,⟨(R (R Z667 u93 93) u109 109),(R (R Z1632 u16 16) u160 160),(R u125 (R u117 Z2734 117) 125),Z4023⟩,⟨Z969,(R u34 Z1911 34),(R u63 Z3036 63),(R Z4126 u109 109)⟩⟩,⟨⟨(R u1 Z200 1),Z1235,Z2172,Z3694⟩,⟨(R u65 Z447 65),Z1428,Z2488,Z3947⟩,⟨(R u112 (R u80 Z807 80) 112),(R u98 Z1742 98),(R u63 Z2811 63),Z4046⟩,⟨(R Z1046 u53 53),(R Z1979 u167 167),(R (R Z3119 u123 123) u128 128),(R Z4155 u121 121)⟩⟩,⟨⟨Z262,(R u82 Z1316 82),Z2227,Z3821⟩,⟨Z530,Z1502,(R Z2619 u179 179),Z3969⟩,⟨(R u82 (R u65 Z862 65) 82),Z1791,Z2904,Z4065⟩,⟨(R u82 Z1113 82),Z2017,(R u63 Z3242 63),(R u82 Z1113 82)⟩⟩,⟨⟨Z335,Z1369,(R u112 Z2261 112),Z3903⟩,⟨Z562,(R u63 Z1557 63),Z2670,Z3996⟩,⟨Z924,(R u98 Z1837 98),Z2966,(R Z4104 u109 109)⟩,⟨Z1167,(R u112 Z2054 112),Z3327,Z1167⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1215,(R u34 Z2125 34),Z3637⟩,⟨(R u80 Z384 80),Z1406,(R (R Z2380 u109 109) u126 126),Z3933⟩,⟨Z671,(R u80 Z1649 80),(R u125 (R u117 Z2744 117) 125),Z4028⟩,⟨(R u18 Z985 18),(R u98 Z1932 98),Z3073,(R Z4131 u109 109)⟩⟩,⟨⟨(R u65 Z221 65),Z1247,(R Z2195 u171 171),Z3745⟩,⟨Z459,Z1436,(R u34 (R u18 Z2551 18) 34),Z3954⟩,⟨(R u112 (R u80 Z816 80) 112),Z1752,(R u63 Z2824 63),(R Z4050 u93 93)⟩,⟨(R u117 Z1065 117),Z1985,Z3189,Z4163⟩⟩,⟨⟨(R Z295 u66 66),(R u82 Z1325 82),Z2239,Z3854⟩,⟨Z544,Z1508,Z2630,Z3975⟩,⟨(R u82 Z901 82),(R Z1796 u97 97),(R (R Z2909 u119 119) u128 128),Z4071⟩,⟨(R u82 Z1121 82),(R Z2032 u48 48),(R u63 Z3246 63),(R u82 Z1121 82)⟩⟩,⟨⟨Z342,(R Z1388 u95 95),(R u112 Z2268 112),Z3911⟩,⟨(R (R Z590 u16 16) u140 140),(R u63 Z1566 63),Z2679,Z4009⟩,⟨Z936,Z1852,Z2991,(R Z4111 u121 121)⟩,⟨(R (R Z1181 u95 95) u119 119),Z2060,Z3488,(R (R Z1181 u95 95) u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1191,Z2077,Z3498⟩,⟨Z347,(R (R Z1393 u95 95) u123 123),(R (R Z2302 u61 61) u173 173),(R Z3917 u126 126)⟩,⟨Z618,(R u63 Z1573 63),Z2691,Z4014⟩,⟨Z960,(R Z1877 u53 53),(R u63 Z3023 63),Z4117⟩⟩,⟨⟨Z146,Z1223,(R u98 Z2151 98),Z3661⟩,⟨(R u1 Z414 1),Z1416,(R u63 Z2401 63),(R Z3939 u126 126)⟩,⟨(R (R Z695 u16 16) u142 142),(R u34 (R u1 Z1669 1) 34),Z2767,(R Z4034 u93 93)⟩,⟨(R u82 Z1009 82),(R u98 Z1944 98),(R Z3092 u188 188),(R Z4147 u121 121)⟩⟩,⟨⟨(R u65 Z237 65),(R Z1282 u93 93),(R (R Z2217 u111 111) u123 123),Z3793⟩,⟨(R Z510 u66 66),Z1452,(R u98 (R u82 Z2583 82) 98),(R Z3960 u126 126)⟩,⟨(R u112 (R u80 Z823 80) 112),Z1769,Z2863,(R Z4057 u93 93)⟩,⟨(R u18 Z1082 18),(R Z2006 u111 111),(R (R Z3201 u61 61) u190 190),(R u18 Z1082 18)⟩⟩,⟨⟨Z309,Z1337,Z2253,Z3895⟩,⟨Z554,Z1515,(R (R Z2646 u119 119) u123 123),Z3981⟩,⟨(R u82 Z909 82),(R u34 Z1810 34),Z2928,Z4077⟩,⟨Z1142,Z2043,(R u63 Z3269 63),Z1142⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1202,Z2094,Z3560⟩,⟨Z351,Z1398,Z2337,Z3922⟩,⟨Z625,(R (R Z1629 u16 16) u160 160),(R u125 (R u117 Z2731 117) 125),(R Z4018 u93 93)⟩,⟨Z964,(R (R Z1900 u97 97) u109 109),(R u63 Z3030 63),Z4122⟩⟩,⟨⟨(R Z190 u66 66),Z1229,(R u98 Z2160 98),Z3689⟩,⟨(R u65 Z440 65),Z1424,(R u112 (R u80 Z2476 80) 112),Z3944⟩,⟨(R u80 Z755 80),(R u98 Z1737 98),(R u117 Z2783 117),(R Z4040 u109 109)⟩,⟨Z1023,Z1958,Z3111,(R Z4151 u126 126)⟩⟩,⟨⟨Z247,(R u18 Z1296 18),(R (R Z2222 u111 111) u123 123),Z3816⟩,⟨Z519,(R (R Z1473 u61 61) u157 157),Z2595,(R Z3965 u93 93)⟩,⟨(R u18 (R u1 Z838 1) 18),Z1780,(R Z2884 u184 184),(R (R Z4062 u93 93) u121 121)⟩,⟨(R u82 Z1103 82),Z2011,(R u63 Z3235 63),(R u82 Z1103 82)⟩⟩,⟨⟨Z330,(R Z1364 u155 155),Z2257,Z3900⟩,⟨Z558,Z1538,Z2654,(R Z3986 u93 93)⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1828 98),(R (R Z2935 u61 61) u185 185),(R Z4097 u121 121)⟩,⟨Z1156,(R u112 Z2051 112),Z3317,Z1156⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1212,(R (R (R Z2116 u97 97) u109 109) u121 121),Z3632⟩,⟨(R (R Z374 u16 16) u136 136),Z1402,(R Z2355 u48 48),Z3928⟩,⟨(R (R Z668 u93 93) u109 109),Z1643,(R u125 (R u117 Z2735 117) 125),(R Z4024 u109 109)⟩,⟨(R u18 Z972 18),(R u34 Z1916 34),(R u63 Z3037 63),(R Z4127 u109 109)⟩⟩,⟨⟨(R u1 Z211 1),Z1236,(R Z2191 u171 171),Z3703⟩,⟨(R u65 Z449 65),Z1429,(R Z2511 u53 53),Z3949⟩,⟨(R u112 (R u80 Z810 80) 112),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u63 Z2814 63),(R Z4047 u121 121)⟩,⟨Z1052,(R Z1982 u167 167),(R (R Z3120 u123 123) u128 128),Z4156⟩⟩,⟨⟨(R Z270 u2 2),(R u82 Z1319 82),Z2231,Z3823⟩,⟨Z531,Z1503,(R Z2620 u179 179),Z3970⟩,⟨(R u82 (R u65 Z864 65) 82),Z1792,(R (R Z2906 u119 119) u128 128),Z4067⟩,⟨(R u82 Z1114 82),Z2018,(R u63 Z3243 63),(R u82 Z1114 82)⟩⟩,⟨⟨Z336,Z1370,(R u112 Z2262 112),Z3906⟩,⟨Z565,(R u63 Z1560 63),Z2671,(R Z3997 u109 109)⟩,⟨Z926,(R u98 Z1839 98),Z2977,Z4107⟩,⟨(R (R Z1177 u95 95) u119 119),(R u112 Z2055 112),Z3328,(R (R Z1177 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1216,(R u34 Z2126 34),Z3639⟩,⟨(R u80 Z387 80),Z1407,(R u63 Z2394 63),Z3934⟩,⟨Z691,(R (R Z1654 u95 95) u128 128),(R u117 Z2745 117),Z4030⟩,⟨(R u82 Z997 82),(R u98 Z1936 98),Z3083,(R (R Z4132 u109 109) u126 126)⟩⟩,⟨⟨(R u65 Z227 65),Z1248,(R Z2196 u171 171),Z3756⟩,⟨Z460,Z1438,(R u34 (R u18 Z2557 18) 34),Z3955⟩,⟨(R u112 (R u80 Z818 80) 112),Z1753,(R u63 Z2826 63),(R Z4051 u93 93)⟩,⟨(R Z1070 u93 93),Z1988,Z3193,(R Z4164 u126 126)⟩⟩,⟨⟨(R Z298 u66 66),(R u82 Z1328 82),Z2243,Z3857⟩,⟨Z546,Z1509,(R (R Z2641 u119 119) u123 123),Z3977⟩,⟨(R u82 Z902 82),Z1799,(R (R Z2910 u119 119) u128 128),Z4072⟩,⟨Z1126,(R u112 Z2039 112),(R (R u63 (R Z3247 u61 61) 63) u191 191),Z1126⟩⟩,⟨⟨Z343,(R (R Z1389 u95 95) u123 123),Z2269,Z3912⟩,⟨(R u80 Z597 80),(R u63 Z1568 63),Z2680,Z4010⟩,⟨Z941,Z1854,Z3007,Z4112⟩,⟨Z1182,Z2064,Z3489,Z1182⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
