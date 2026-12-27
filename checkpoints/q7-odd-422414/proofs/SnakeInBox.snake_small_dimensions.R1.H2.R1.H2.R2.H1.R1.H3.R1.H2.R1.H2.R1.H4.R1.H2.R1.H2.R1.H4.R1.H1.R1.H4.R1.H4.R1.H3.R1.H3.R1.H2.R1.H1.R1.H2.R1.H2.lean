import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s2387273 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 495421800352890894) (lf 53332555800657) (lf 3309941)) (node (lf 25840603750407) (lf 1548349) (lf 129758144512170) (lf 827422)) (node (lf 828746454143238280) (lf 113813212455051) (lf 136905641320661) (lf 16912449600)) (node (lf 1368227) (lf 12470512450370236071954) (lf 576527830432464990) (lf 1368227))) (node (node (lf 9597689991) (lf 16308936883) (lf 106994141370980030466244642) (lf 123154966773776)) (node (lf 7674566190327676371080) (lf 35738222010417) (lf 139104396091565) (lf 14631067738)) (node (lf 120407060603019) (lf 13758980237) (lf 1684412239321120870) (lf 123159932829786)) (node (lf 10847144904496058220550) (lf 14295916693) (lf 3350935) (lf 10847144904496058220550))) (node (node (lf 900812294115631238) (lf 16443154581) (lf 128108608413863) (lf 119856968712216)) (node (lf 12013723795) (lf 12027628456416746422278) (lf 1974385) (lf 548910)) (node (lf 423355959239458838) (lf 1712209) (lf 16712007864) (lf 16107044965)) (node (lf 12416589993) (lf 1794139) (lf 3309875) (lf 12416589993))) (node (node (lf 13624500363) (lf 11511308765289616048152) (lf 136904835915945) (lf 123155772080156)) (node (lf 10268893331) (lf 7047159881) (lf 134706483716307) (lf 827450)) (node (lf 35736342732817) (lf 123709085573265) (lf 139104664527037) (lf 136355683172466)) (node (lf 4094009387) (lf 53332555817045) (lf 3178841) (lf 4094009387)))) (node (node (node (lf 1204363) (lf 62125695688745) (lf 4722803383716721393696) (lf 3342711)) (node (lf 113809185431687) (lf 68723839311931) (lf 1941613) (lf 16241279006)) (node (lf 17044376608787) (lf 129207314800843) (lf 134706483601589) (lf 15704342595)) (node (lf 434211) (lf 133605361361107) (lf 8658067521) (lf 434211))) (node (node (lf 13355835527) (lf 3825639475) (lf 133056612294818) (lf 133050571571216)) (node (lf 7674638256168252833928) (lf 576496490189815840) (lf 1135037413930401964) (lf 15436374118)) (node (lf 119857170497674) (lf 1695823) (lf 66528440164409) (lf 131956025983066)) (node (lf 15503515783) (lf 1720518) (lf 3178789) (lf 15503515783))) (node (node (lf 2885804043) (lf 1515687) (lf 127558852591782) (lf 128653061865496)) (node (lf 14161436819) (lf 113812943986823) (lf 132506990739664) (lf 827438)) (node (lf 1318945) (lf 53331750412305) (lf 8389615675) (lf 128658296356966)) (node (lf 15637881001) (lf 67626206978075) (lf 3350935) (lf 15637881001))) (node (node (lf 95118293049483) (lf 16711622825) (lf 132506789159081) (lf 133051376877596)) (node (lf 1253527) (lf 13490512009) (lf 134156727894226) (lf 16241279034)) (node (lf 53330676293649) (lf 132505178579089) (lf 16980476092) (lf 53330676293649)) (node (lf 12684992683) (lf 68725718605853) (lf 3318163) (lf 12684992683)))) (node (node (node (lf 1105927) (lf 62126769446957) (lf 15101198496) (lf 85771570872336)) (node (lf 2951695242168969052172) (lf 68723839311925) (lf 110016824881924623227781164) (lf 1335342)) (node (lf 50031738724379) (lf 981897982156300426) (lf 139104664330421) (lf 123159127523406)) (node (lf 1482915) (lf 16309182611) (lf 8657969249) (lf 1482915))) (node (node (lf 9740205152083120300038) (lf 12416622771) (lf 958565) (lf 10200793112)) (node (lf 5570224147) (lf 811075) (lf 7584211023) (lf 16241279011)) (node (lf 103914654638235) (lf 4058707078016750108686) (lf 4722911483303528562744) (lf 15033213024)) (node (lf 3825541159) (lf 1622166) (lf 3309861) (lf 3825541159))) (node (node (lf 10403029131) (lf 1368215) (lf 62129454243913) (lf 138548666662936)) (node (lf 117108525703317) (lf 15503843527) (lf 132506722107568) (lf 16241279022)) (node (lf 53328528793629) (lf 62128917192721) (lf 8255266907) (lf 138553901154406)) (node (lf 58827831877675) (lf 4501428942933745811482) (lf 3260741) (lf 58827831877675))) (node (node (lf 918828891648401546) (lf 33539064422427) (lf 1117024664621220008) (lf 1335326)) (node (lf 48929945346057) (lf 1044949476249747592) (lf 2007157) (lf 14630469696)) (node (lf 123705863905425) (lf 132506252353681) (lf 1056879) (lf 123705863905425)) (node (lf 12684992653) (lf 105181121517887267174711324) (lf 3342691) (lf 12684992653)))) (node (node (node (lf 4764852231) (lf 97318323159184) (lf 1859683) (lf 9664151568)) (node (lf 114910844559501) (lf 139100905971869) (lf 139104127639757) (lf 1335360)) (node (lf 50029859659787) (lf 5436448843) (lf 1135043461982617780) (lf 131955220676686)) (node (lf 98967590600866) (lf 6241820755) (lf 3187075) (lf 98967590600866))) (node (node (lf 92919001325703) (lf 12685090997) (lf 4353927054535982596134) (lf 10201022488)) (node (lf 10403094675) (lf 1745101) (lf 7449960495) (lf 16912449571)) (node (lf 846764701413228692) (lf 936862535504150670) (lf 16712106216) (lf 133055940280416)) (node (lf 7046897705) (lf 66526963769417) (lf 3326247) (lf 7046897705))) (node (node (lf 11476787339) (lf 66524816023605) (lf 136905372803303) (lf 10469457948)) (node (lf 1237015) (lf 1035941177416278150) (lf 65428660052019) (lf 548922)) (node (lf 35736342749201) (lf 123709085573321) (lf 4722929499901061333084) (lf 138554169589866)) (node (lf 129204227498123) (lf 120410617757850) (lf 3211591) (lf 129204227498123))) (node (node (lf 43432789811215) (lf 549472143847866410) (lf 4501501009324950503466) (lf 548894)) (node (lf 101715094462601) (lf 50033081278475) (lf 68727329415221) (lf 15704342592)) (node (lf 319523) (lf 8855446076609772716176) (lf 1007711) (lf 319523)) (node (lf 61026184060943) (lf 6376087631) (lf 3244397) (lf 61026184060943))))) (node (node (node (node (lf 1138823) (lf 1450033) (lf 53332555800609) (lf 3162487)) (node (lf 43432789794823) (lf 35738222026805) (lf 1062978719843958954) (lf 15435874334)) (node (lf 828750302635278472) (lf 129207314784459) (lf 136905641320629) (lf 13825065027)) (node (lf 1400995) (lf 14698586323) (lf 8658067577) (lf 1400995))) (node (node (lf 13355786375) (lf 16308920467) (lf 133606435250403) (lf 126453501706256)) (node (lf 7674638247921714299016) (lf 576496490458316848) (lf 132507057627309) (lf 15033172003)) (node (lf 85772310036618) (lf 15906513101) (lf 2039929) (lf 14630559834)) (node (lf 11342766215) (lf 16443416725) (lf 3211529) (lf 11342766215))) (node (node (lf 900812294652502150) (lf 1515699) (lf 127558852821190) (lf 123155503644696)) (node (lf 14161207443) (lf 12027736542807803314182) (lf 62129856716849) (lf 13825065006)) (node (lf 423355959239458830) (lf 53331750412365) (lf 8389615731) (lf 16241279077)) (node (lf 11879653513) (lf 51133398278219) (lf 3211577) (lf 11879653513))) (node (node (lf 7453250302387237781643) (lf 12416622745) (lf 128108608430249) (lf 126454307012636)) (node (lf 10268893331) (lf 5973286921) (lf 134706483716275) (lf 15435874362)) (node (lf 53330676293661) (lf 132505178595473) (lf 16980541676) (lf 138554706460786)) (node (lf 7315234859) (lf 53332555817037) (lf 3211609) (lf 7315234859)))) (node (node (node (lf 1335435) (lf 35737416622097) (lf 4722803383716721328160) (lf 3187075)) (node (lf 79174434898054) (lf 68723570860085) (lf 68727060930667) (lf 16643981342)) (node (lf 17044376608779) (lf 120410416439435) (lf 139104933028053) (lf 16107044931)) (node (lf 10773348927599370633250) (lf 133604958691475) (lf 8658034801) (lf 10773348927599370633250))) (node (node (lf 11208417415) (lf 7852171315) (lf 827491) (lf 136349106503696)) (node (lf 1812111379) (lf 581699) (lf 1135039063399170220) (lf 15704809578)) (node (lf 1286173) (lf 4058707078566841499718) (lf 66528306077785) (lf 133055537627226)) (node (lf 1035920284480454790) (lf 14094483606) (lf 3195173) (lf 1035920284480454790))) (node (node (lf 2885902347) (lf 1515671) (lf 127008761233574) (lf 131951596797976)) (node (lf 7748434236364146507923) (lf 15503794375) (lf 132506990739632) (lf 15435874350)) (node (lf 18144022470681) (lf 62127843434513) (lf 8255332459) (lf 131956831289446)) (node (lf 15637749897) (lf 67626072629275) (lf 3178821) (lf 15637749897))) (node (node (lf 95118293082253) (lf 16711622809) (lf 136904835670185) (lf 136349911810076)) (node (lf 1237139) (lf 15638077641) (lf 134156727894194) (lf 16643981370)) (node (lf 88521223381137) (lf 132506252353737) (lf 139104597409980) (lf 88521223381137)) (node (lf 15906218155) (lf 68725987057749) (lf 3162467) (lf 15906218155)))) (node (node (node (lf 2617319431) (lf 62126769446929) (lf 1843360) (lf 9663922192)) (node (lf 2951695242168969052168) (lf 68723839311917) (lf 139104396091627) (lf 475171)) (node (lf 32437673615379) (lf 1053955576194228362) (lf 1135043461982863540) (lf 13825253454)) (node (lf 1417385) (lf 133605361344659) (lf 8657969217) (lf 1417385))) (node (node (lf 9740205152083657170950) (lf 12685058227) (lf 1892455) (lf 10200834072)) (node (lf 3422773267) (lf 11953940565911115726914) (lf 7584210991) (lf 16241680498)) (node (lf 103914386186389) (lf 114912858300615) (lf 4722911483303528431672) (lf 126458870415456)) (node (lf 2751782921) (lf 14094483606) (lf 3326245) (lf 2751782921))) (node (node (lf 11476770955) (lf 101167016493206) (lf 62129454243881) (lf 10469228572)) (node (lf 954862087250813074) (lf 13893165191) (lf 1085497268139327664) (lf 16643981358)) (node (lf 18144022437905) (lf 123709085573325) (lf 8255266875) (lf 131957099724906)) (node (lf 58827831894059) (lf 4501428942383386017818) (lf 3293509) (lf 58827831894059))) (node (node (lf 1171471) (lf 67624059232299) (lf 1925227) (lf 376862)) (node (lf 48932092846103) (lf 1663051) (lf 68727597867123) (lf 15033172032)) (node (lf 88521156264080) (lf 8855446076609906966728) (lf 1056863) (lf 88521156264080)) (node (lf 15906349229) (lf 6510338139) (lf 3211625) (lf 15906349229)))) (node (node (node (lf 2617434119) (lf 131953275011240) (lf 63229100089443) (lf 9664200720)) (node (lf 114910844559497) (lf 139100905906333) (lf 139104127639725) (lf 13825064995)) (node (lf 50031738740763) (lf 6241755211) (lf 8121147507) (lf 133054732320846)) (node (lf 1368103) (lf 7852466261) (lf 3195139) (lf 1368103))) (node (node (lf 110511187370119) (lf 12416622741) (lf 4353927054535982366758) (lf 10201071640)) (node (lf 12013707411) (lf 14228750536) (lf 7449927759) (lf 16912769148)) (node (lf 846764701413228684) (lf 114363102478478) (lf 136905574121656) (lf 136354475212896)) (node (lf 11879653543) (lf 53332287234073) (lf 3244331) (lf 11879653543))) (node (node (lf 13624270987) (lf 35737953443865) (lf 132506789404873) (lf 10469507100)) (node (lf 17044108140563) (lf 1646665) (lf 4501537042520553046098) (lf 13825065018)) (node (lf 53328528793617) (lf 132505178595529) (lf 4722929499901061333052) (lf 133057014022256)) (node (lf 94569476931722) (lf 14698561690) (lf 3342663) (lf 94569476931722))) (node (node (lf 43433863553039) (lf 549472143847866394) (lf 4501501008774590709802) (lf 13825064990)) (node (lf 6789122479188201341064) (lf 58829979607051) (lf 112434528969722038816768052) (lf 16107044928)) (node (lf 352291) (lf 1728595) (lf 974959) (lf 352291)) (node (lf 495422350444281894) (lf 6376087583) (lf 3309933) (lf 495422350444281894))))) (node (node (node (node (lf 1204359) (lf 35737416622125) (lf 53332287299617) (lf 3211639)) (node (lf 43433863667727) (lf 35738222026797) (lf 129758144315562) (lf 15704342558)) (node (lf 828750302635262088) (lf 120410282221707) (lf 139104664576213) (lf 14630469699)) (node (lf 1466531) (lf 16309199059) (lf 8658067569) (lf 1466531))) (node (node (lf 10134610055) (lf 1089970077883973778) (lf 128658297348258) (lf 128652524994576)) (node (lf 7674638256168252850316) (lf 576496490458316832) (lf 139104127393965) (lf 15033720928)) (node (lf 119857237680274) (lf 14027432077) (lf 66528440393817) (lf 126458467762266)) (node (lf 15503532199) (lf 134154714497172) (lf 3293449) (lf 15503532199))) (node (node (lf 1138699) (lf 12416606375) (lf 127558852821158) (lf 10201374744)) (node (lf 12013756563) (lf 13893181639) (lf 62129722499121) (lf 14630469678)) (node (lf 423355959239426062) (lf 53331750412361) (lf 8389615723) (lf 16643981413)) (node (lf 15637815465) (lf 51133398278171) (lf 3277117) (lf 15637815465))) (node (node (lf 86321394720907) (lf 16711622837) (lf 136905372803273) (lf 128653330300956)) (node (lf 10268893319) (lf 14027399367) (lf 134706483585203) (lf 15704342586)) (node (lf 35736342700049) (lf 132506252353741) (lf 139104597409980) (lf 138555109113976)) (node (lf 7315365933) (lf 68725987057755) (lf 3277145) (lf 7315365933)))) (node (node (node (lf 1335443) (lf 62126769446959) (lf 4722803383716452892704) (lf 3219847)) (node (lf 113259295359110) (lf 68723570860077) (lf 68726792478797) (lf 16912449566)) (node (lf 32437673631771) (lf 129206509461643) (lf 139104933028021) (lf 16241279043)) (node (lf 1384611) (lf 16309248211) (lf 8658034785) (lf 1384611))) (node (node (lf 13355901063) (lf 4094107701) (lf 860261) (lf 138548129792016)) (node (lf 1812127763) (lf 614467) (lf 7584211051) (lf 16107044899)) (node (lf 33537051025421) (lf 4058707078566841499662) (lf 66528305946681) (lf 136354072559706)) (node (lf 1384489) (lf 1720470) (lf 3227941) (lf 1384489))) (node (node (lf 5033517067) (lf 12416508055) (lf 1908841) (lf 133051108442136)) (node (lf 86321931657363) (lf 13490512007) (lf 1085497268139327664) (lf 15704342574)) (node (lf 18144022470673) (lf 62128917192781) (lf 8255332443) (lf 133056342933606)) (node (lf 8560118009301034123400) (lf 4501428942933745877066) (lf 3195205) (lf 8560118009301034123400))) (node (node (lf 112710479126669) (lf 136901614280857) (lf 1080992019110232232) (lf 138548935098396)) (node (lf 1237127) (lf 14027399305) (lf 134156727763122) (lf 16912449594)) (node (lf 123705863938201) (lf 123709085524113) (lf 1056891) (lf 123705863938201)) (node (lf 12685025453) (lf 68725987057741) (lf 3195235) (lf 12685025453)))) (node (node (node (lf 1543626759) (lf 132503030833297) (lf 15101198496) (lf 10939924496)) (node (lf 97316510998665) (lf 68723839311901) (lf 132507057873101) (lf 1335354)) (node (lf 50029859659795) (lf 1053962173263995018) (lf 1117027414004367540) (lf 126457662455886)) (node (lf 1482921) (lf 1089990970819895442) (lf 8657838145) (lf 1482921))) (node (node (lf 84122371432583) (lf 12148170901) (lf 65427854647335) (lf 10939990040)) (node (lf 5570256915) (lf 1679561) (lf 7449960551) (lf 16643981347)) (node (lf 6936696433977169445004) (lf 114912858267791) (lf 4722911483302723125304) (lf 128657893703776)) (node (lf 7046766631) (lf 66526963769429) (lf 3162407) (lf 7046766631))) (node (node (lf 13624254603) (lf 1515577) (lf 108807456308923179341512744) (lf 10940022812)) (node (lf 954862087519248530) (lf 127007486173319) (lf 1990771) (lf 16912449582)) (node (lf 35736342749209) (lf 132505178595533) (lf 8255135803) (lf 133056611369066)) (node (lf 58827831861259) (lf 120410684874907) (lf 3342661) (lf 58827831861259))) (node (node (lf 17043571204103) (lf 32439015923739) (lf 4501501009324950700106) (lf 475166)) (node (lf 3246771085906328846344) (lf 50033081294923) (lf 66528306159669) (lf 827456)) (node (lf 123156108116120) (lf 8265082710607389065360) (lf 1007735) (lf 123156108116120)) (node (lf 15906218125) (lf 6510338127) (lf 3309929) (lf 15906218125)))) (node (node (node (lf 4764917767) (lf 1466419) (lf 106993846205060452603936802) (lf 113259361976336)) (node (lf 114910844690577) (lf 103915929829532) (lf 130307900154029) (lf 13825761358)) (node (lf 50031738707987) (lf 14027432139) (lf 8121147495) (lf 136353267253326)) (node (lf 56628003282983) (lf 7852499029) (lf 3293443) (lf 56628003282983))) (node (node (lf 92919001391241) (lf 16443187381) (lf 4353927053985891008550) (lf 10201096216)) (node (lf 14161191059) (lf 1630279) (lf 7449927727) (lf 475182)) (node (lf 846763051944411276) (lf 114363102445710) (lf 16712106168) (lf 138553498501216)) (node (lf 11342766217) (lf 66526963769369) (lf 3162419) (lf 11342766217))) (node (node (lf 11476885643) (lf 66524816023593) (lf 132506789404841) (lf 113260167282716)) (node (lf 17044108140551) (lf 5436416071) (lf 4501537042520553046066) (lf 14630469690)) (node (lf 53330676293663) (lf 114912858284177) (lf 4722929499901061201980) (lf 136355548954736)) (node (lf 1417261) (lf 14698496154) (lf 3162451) (lf 1417261))) (node (node (lf 25840603750411) (lf 549472143847800858) (lf 130307900334283) (lf 14630469662)) (node (lf 720660063086346376) (lf 120410416455883) (lf 112434676557187076642734132) (lf 16241279040)) (node (lf 417827) (lf 63228026183699) (lf 974943) (lf 417827)) (node (lf 495422350444281870) (lf 6375989279) (lf 3342701) (lf 495422350444281870))))) (node (node (node (node (lf 1335431) (lf 35737416622121) (lf 4722803383716721393744) (lf 3252619)) (node (lf 113809185431691) (lf 35738222026781) (lf 129207784521898) (lf 16107044894)) (node (lf 1269787) (lf 129206375243915) (lf 139104664576181) (lf 15033172035)) (node (lf 1859747) (lf 14295916691) (lf 8658067553) (lf 1859747))) (node (node (lf 11208351879) (lf 1482805) (lf 133056343859362) (lf 131951059927056)) (node (lf 7674638256168252850312) (lf 576496490458251296) (lf 1080994218401956012) (lf 15435874339)) (node (lf 119857237680266) (lf 1062963875027697804) (lf 66528440393785) (lf 128657491050586)) (node (lf 127004935774343) (lf 14161600663) (lf 3162391) (lf 127004935774343))) (node (node (lf 1812062219) (lf 12416606359) (lf 1044962122311188646) (lf 126454038577176)) (node (lf 14161240211) (lf 127007486189767) (lf 132507057856721) (lf 15033172014)) (node (lf 423355409148067854) (lf 62128917192783) (lf 8389615707) (lf 16912449637)) (node (lf 12416524425) (lf 51133398212635) (lf 3326269) (lf 12416524425))) (node (node (lf 112709673787531) (lf 12416524441) (lf 136905372803241) (lf 131951865233436)) (node (lf 10268893319) (lf 15638012103) (lf 133605898215603) (lf 16107044922)) (node (lf 53330676293657) (lf 123709085556881) (lf 16980541628) (lf 53330676293657)) (node (lf 11879686315) (lf 53332555816989) (lf 3178845) (lf 11879686315)))) (node (node (node (lf 89070240874630) (lf 62125695688721) (lf 1843408) (lf 83572547584016)) (node (lf 1187857) (lf 68723570860061) (lf 110016382146554406048989228) (lf 376867)) (node (lf 50029859676187) (lf 129207314768011) (lf 136905641074869) (lf 119860592590926)) (node (lf 1417379) (lf 14698569875) (lf 8658034753) (lf 1417379))) (node (node (lf 13356032135) (lf 7852236853) (lf 893029) (lf 85772107743256)) (node (lf 3422740499) (lf 680003) (lf 7584211047) (lf 16107462768)) (node (lf 51131384569883) (lf 4058707078566841466894) (lf 4722911483303528562776) (lf 138553095848026)) (node (lf 3288670247) (lf 14094483606) (lf 3260709) (lf 3288670247))) (node (node (lf 9597722763) (lf 1466519) (lf 66528037642343) (lf 136349643374616)) (node (lf 99516339658901) (lf 127007083520135) (lf 132506990543024) (lf 16107044910)) (node (lf 35736342749213) (lf 62128917192777) (lf 8255332411) (lf 136354877866086)) (node (lf 1400875) (lf 4501428942933745877018) (lf 3227973) (lf 1400875))) (node (node (lf 112711552966797) (lf 136901614182553) (lf 1117020816129196200) (lf 286750)) (node (lf 1253401) (lf 15638012041) (lf 133605831098546) (lf 13825065024)) (node (lf 123705863938193) (lf 132505178546321) (lf 1056887) (lf 123705863938193)) (node (lf 15906250925) (lf 68725987057693) (lf 3309923) (lf 15906250925)))) (node (node (node (lf 2617368583) (lf 132503030800529) (lf 15101198496) (lf 9664053264)) (node (lf 114908697043081) (lf 95509714816837451367415836) (lf 132507057873069) (lf 524323)) (node (lf 32437673615371) (lf 1679437) (lf 1135041812513849524) (lf 128656685744206)) (node (lf 1482925) (lf 1744981) (lf 3162371) (lf 1482925))) (node (node (lf 92918464454791) (lf 16443154611) (lf 4353927054535982596166) (lf 10200924184)) (node (lf 5570453523) (lf 1745097) (lf 7449960527) (lf 16644333688)) (node (lf 720662262378037388) (lf 114363102478534) (lf 136905641238713) (lf 131956428636256)) (node (lf 3825606697) (lf 53332287332377) (lf 3309863) (lf 3825606697))) (node (node (lf 10403045515) (lf 35737953542169) (lf 108807751488355205353373736) (lf 10469359644)) (node (lf 954862087519273109) (lf 15503777927) (lf 65428660183123) (lf 524346)) (node (lf 53328528793625) (lf 114912858316945) (lf 2072701) (lf 136355146301546)) (node (lf 90068884478223274941366282) (lf 14698561738) (lf 3162439) (lf 90068884478223274941366282))) (node (node (lf 25840603766799) (lf 67623924883483) (lf 4501501009324950700074) (lf 524318)) (node (lf 84122774184073) (lf 58829979639883) (lf 68727329415253) (lf 15435874368)) (node (lf 123156108083344) (lf 8855378520966094717072) (lf 1007727) (lf 123156108083344)) (node (lf 26941189349391) (lf 6510338079) (lf 3178861) (lf 26941189349391)))) (node (node (node (lf 4765048839) (lf 11289920812058490978322) (lf 106994141352965631956762658) (lf 119856431841296)) (node (lf 6493974569610265067656) (lf 138551150149804) (lf 139104396091597) (lf 14630469667)) (node (lf 120407060603027) (lf 15906480331) (lf 7986896999) (lf 138552290541646)) (node (lf 56628003266567) (lf 16443416787) (lf 3326211) (lf 56628003266567))) (node (node (lf 110511187435657) (lf 16443220149) (lf 128108608643271) (lf 113259898847256)) (node (lf 10403111059) (lf 56630151012359) (lf 7449731119) (lf 524334)) (node (lf 846764701413179532) (lf 113813011087502) (lf 136905574121656) (lf 15435874405)) (node (lf 15637749927) (lf 12691900403601361141784) (lf 3277107) (lf 15637749927))) (node (node (lf 13624369291) (lf 66524816023577) (lf 136904835915977) (lf 119857237147676)) (node (lf 1252013892092182534) (lf 5973286983) (lf 4501537041969656250418) (lf 15033172026)) (node (lf 35736342732825) (lf 132506252353743) (lf 4722929499900524331068) (lf 138554572243056)) (node (lf 3288703019) (lf 120410617757850) (lf 3277139) (lf 3288703019))) (node (node (lf 43432789794827) (lf 549471593488007194) (lf 129758144512202) (lf 15033171998)) (node (lf 828750302635278484) (lf 129206509478091) (lf 139104933028083) (lf 16643981376)) (node (lf 811043) (lf 12470404363979179180050) (lf 909407) (lf 811043)) (node (lf 495422350444249102) (lf 1843297) (lf 3285391) (lf 495422350444249102))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1afa3b3c38d0751 0x186a3b4c20f0426 0x1da63b48617041a 0xcaa3b5c4b10655) (w 0x1db61a384b107ea 0x1dbe25784b10e29 0x1dc619f82e50675 0x1b2a3b9c51d086d)) (q (w 0x1b3a3bac74b0966 0x1dd63ba84af097a 0xaa23bbc07703f9 0xef432347798416) (w 0x1df608d81408ef7 0x1a2c37583f302ba 0x164045477f8e5a 0x1e0e1ab833a8f03))) (q (q (w 0x1dee3a7877b0e65 0x1b7a3c2c2130551 0x108c22147878236 0x113c28e852e8f13) (w 0x1e3612f82a88f17 0x1e3e0ae83f70819 0x1e46392811b0dc5 0x188a3c9c5550b01)) (q (w 0x184a3cac74b06a2 0x16023cbc68706a2 0xc241eb4799895e 0x1e760df84708f37) (w 0x3a3cfc0250679 0xb1416982bb0602 0xd5c1ae82ba8f43 0x1e961a0840c8f47)))) (q (q (q (w 0x199a3d3c20d0551 0x39c1d847a9850e 0x15442a986dc8f57 0x12b425a874a8f5b) (w 0x1ec608d81428f5f 0xfdc33e47b382ba 0xfec33f47b587e6 0x7f23dac7b50e42)) (q (w 0x19cc33a87b783a6 0x5740ac86208f73 0x16a430585bc8f77 0x7ea2dec18b043e) (w 0xb941d847bd841a 0xb641aa82ba8f7f 0x7ac2b247c185ca 0x124c26447c383d2))) (q (q (w 0x1f1e13380fa8f8b 0x1f2633f85950ced 0x1f2e31d85950c85 0x1f3608f8121001d) (w 0x1f3e36e85470dd9 0x1f4636b85950dbd 0x1bc23e9c5890e79 0x1b723eac7210b2a)) (q (w 0x3a3e6c6950f9a 0x1aec00746a18d42 0x1f5e34c800e8d77 0x3a3ecc6a5001d) (w 0x16842ea46958d2a 0xcda3edc5b30566 0xbf41ee47dd85a2 0x49c00481248fbf))))) (q (q (q (q (w 0x49e1a982ba824b 0x87413d47e18dde 0x1f9625981fe8fc7 0x15723f3c2a70ced) (w 0x172c15947e98a86 0x62c2d085b28fd7 0x16ce18583dc8b43 0xeb23f6c4ff0a79)) (q (w 0x127c26447ef871e 0x1bfc28d86fc8fe3 0x1fd6062800e8fe7 0x12023fbc4ff09d5) (w 0x160c37f47f98846 0x163c34547fb8b12 0xd9420747fd8cee 0x142c23282bb0fff))) (q (q (w 0xcf2400c53d0a82 0xb1419e480385a2 0x201e27f8538900b 0x20262c585930dfd) (w 0x1bfa405c49f099d 0x1cea406c6f30b1a 0x203640685950b1e 0x203e36584590d9d)) (q (w 0x22a408c1450ce5 0x204e19e833700b6 0x1eb437285550e4d 0x1b0c1fe86728f5b) (w 0x205e18583d6902b 0x206634384ad0d09 0x206e34184bb0cf5 0x207634685490ce9)))) (q (q (q (w 0x207e14482870cd9 0x208637182870cc5 0x208e33482870dd1 0x1afc412c4bf0ddd) (w 0x1a2c1fd872c904f 0x1a2c1fe871c9053 0x20b6348800e9057 0x1a0a34ec69d001d)) (q (w 0x1a12417c73307ee 0x1cd2418c6890836 0x20c41fb87390836 0x8d611a80d49067) (w 0x1a9635283f70ce1 0xeb241ac29b0279 0x6040d54837870e 0x132c175846e8357))) (q (q (w 0x12bc3a94839899e 0x434331483b896a 0x1b3a41ec6e30d06 0x1b3241fc7530972) (w 0x20fe41f84b3095a 0x210602f84850851 0x210e0f481f30909 0xde2422c3230955)) (q (w 0x9f2423c2b70572 0x212e147884983a6 0x21360298059013d 0xaea427c1c10431) (w 0x72417848518706 0x214e10181fc85e3 0x165a42ac1d30401 0x42d488578c16)))))) (q (q (q (q (q (w 0x13cc34548598316 0x82c0fe485b8d1a 0xa3c3f4485d8afe 0x16642cb800090bf) (w 0x166610182a68b2f 0x1b4a430c2810549 0xaea431c6eb03a6 0xa3c2ae486586b6)) (q (w 0x109e0c3842690cf 0x21a602e805f090d 0x121a435c309067d 0x1202436c05900b6) (w 0xfdc33d486f8926 0xff433f487187ea 0xc24438c8710e22 0x13c42b148738f6a))) (q (q (w 0x21de14382a490eb 0x7f243cc4930ac5 0x83c0fe487b80e6 0x1a96352800e90fb) (w 0x21d243fc0e30755 0x19ca43ac4db0912 0x220e363888187ee 0x221639a83f70d09)) (q (w 0x221e2b4823f0ac5 0xcf2444c48908e9 0x116c264488b86b6 0x223e14082a6911b) (w 0x1772448c4890991 0x103a2eec5cb0c16 0xc241ef489386be 0x225e2b98784912b)))) (q (q (q (w 0x189a44cc50b0acd 0x83444dc6cf0416 0x226e3b4889a913b 0xf7a44fc2c50761) (w 0xb4419f48a1871a 0x1bbc1ac87e09147 0x229602b833a8fc3 0xeb2453c2c50575)) (q (w 0xa3c32d48a981d6 0x14c622785309157 0x22b6015802f0755 0xeb2457c2c5066d) (w 0xe3c1d448b1817e 0x1bbc3f0833c9167 0x219e2798866916b 0x132426781c508dd))) (q (q (w 0x22de0f6829c88df 0x19da45cc2d30765 0x22f637888bb87f6 0x22fe33b83fd0ddd) (w 0xec418e82e50575 0xeb41c188c1881e 0xfd41fc86f30de2 0xe3c3d083b09187)) (q (w 0x1bbc1d686990706 0x19da34cc8bd1186 0x15623d0c6f307ee 0x74c36b48c38912) (w 0x150411e8516918b 0x31c1d648c78a72 0xa402b87d71193 0x22fc1d886990676))))) (q (q (q (q (w 0x22ec34c86f107ba 0x22ee03d81fc8d33 0x1bc43f083830759 0x1a6433b83fb07fa) (w 0xb41d446998f42 0xea2465c0bf0fae 0x232c1ed48cd8666 0x17c1eb48cf8d32)) (q (w 0x233e46783db11a3 0xff437787e10671 0x1f8602f80570cee 0x22fa43ac87508e9) (w 0x1e843f083dd0616 0x233c1c18699074e 0x941fe88b48fc3 0xe0c3f087d70cee))) (q (q (w 0x1e8446783a70186 0x72423646998d32 0x10ea3d0c5390a7a 0x22f221dc57f0afa) (w 0x106423a46998d32 0x49e1ac81268fc3 0x172a31ac635001d 0x172e159800110ae)) (q (w 0x3a42bc23f0a31 0xdac15d418d831a 0x22f610781fe916b 0x157a3edc7db0315) (w 0x165438048bf87d2 0xd4420648cf8b0e 0x23561c683ac91a7 0xf6a46bc30307b9)))) (q (q (q (w 0xa1c15348d98712 0x2376184833691b7 0x14f246fc46b0a71 0x1ca2470c5390392) (w 0x153c2aa875b071a 0x23962bc814091c7 0x1602473c1070281 0x161c2c048e98a36)) (q (w 0xbe42e548eb87e6 0xb9422442f585ea 0x7cc2b142f985d6 0x17c18948ed8ace) (w 0xa92189c3db07ae 0x5bc1bb48ef8b1e 0xae415b840f0826 0x23ce2c9858091e3))) (q (q (w 0x9d623d827509bd 0x14ba47ac3a70749 0x11d247bc44d09e2 0x23e62a284ad0916) (w 0x8e01182e90085 0x116426848fb838e 0x23fe08d83d091fb 0x14d4101844d09a1)) (q (w 0x22d229ac25f0552 0x43c1e848b586ca 0x11ea480c55105ee 0x1e40a1490385ee) (w 0x241e0868140920b 0x242615d83830621 0x2a405280210085 0x242e16883b28043))))))) (q (q (q (q (q (q (w 0x24362a383e507a1 0xaa2452c05f1149 0x14742c0490f8ed2 0x244e3ba86cb1223) (w 0xbfc48ac49908fd 0x66424b8470922f 0xcb248cc5090a02 0x247603c891b8692)) (q (w 0x1b5248fc0790289 0x125c0cc49218926 0x14f447087a10462 0x160c49086ce9247) (w 0xf9c20449218b16 0x249e22e8444924b 0xd142064929834a 0x24b61f284089257))) (q (q (w 0x6aa497c44d086d 0x55c31b49318376 0xa0409e86569267 0x24d62ac855b07d2) (w 0x160249bc3ef0811 0x24ee36589398976 0x24f6339877d0d79 0x18da2eac5d50565)) (q (w 0x15242c0493f81fe 0x12ac0d389269283 0xbc22241a78332 0x69c0c989190886) (w 0x108c27485090a0a 0x93c1d641a78572 0x1404493c4ed1233 0x24f60ab893c9287)))) (q (q (q (w 0x1b3a4a2c67307f6 0x251436388930f16 0x5240a0478b8d96 0x1b1c35e811b0826) (w 0x19cc1fd878b077a 0xeb406c80e90c6e 0x1dca3c5c6d309e2 0x1b3c3ba8945889e)) (q (w 0x25260748636928f 0x1e2e4a1878b124d 0x102a4a3c9470d95 0x1e2c362494b8682) (w 0x253626385388f17 0xea24a7c7930d79 0xf5c3c5895185b2 0x304186800e8f17))) (q (q (w 0x254e1d483ad05b2 0x24d24aac7750b01 0x24d602a805f0a8e 0x11f4348895309dd) (w 0x14d435f478b8f16 0xa3c088827a8a6b 0xea401683ac92af 0x25660b38408805b)) (q (w 0xcda3c5c02d0f15 0xcfa4adc33b0052 0x257645c82d3004a 0x6624afc9410d79) (w 0x108c0f584ab1252 0x258449a848692c3 0x12241d680c1001e 0x13c434881a70572))))) (q (q (q (q (w 0x1b5427783a30a12 0x1e2c21184e90a0a 0x17c3fa49358d8a 0x13bc49a88d907ae) (w 0x1a443c58423034e 0x13b42118922834f 0x2484369850109d2 0x25420d3c691034e)) (q (w 0x13c42ac478b805a 0x24860ad840a8feb 0x21c339861706a2 0x1a4419d895b001e) (w 0x1614111878b07e6 0x13b2491c3e50d9e 0xc7c24489230fea 0x125436785850646))) (q (q (w 0x126436a83e50a8e 0x1b4a3fac1a70576 0x1b1a491c7a11222 0xaec19187f5081e) (w 0xc8c20747f5834e 0x1b124a8c2bb126b 0xaec18f87f507ae 0x69422247f5834e)) (q (w 0x66428c896188c2 0x108c27484ef046e 0xaec24c849d0fea 0xf3a0d3c691034e) (w 0x1af433987f58236 0x18da4b2c3f312c7 0xf944b2496784d6 0x25a624c86d50a8e)))) (q (q (q (w 0x19ca4b5c3850575 0x152435e496d82b6 0x25c61c686c492df 0xf324b9c38512a1) (w 0x155435e497585e6 0x90e121853c92ef 0x25e6281822109d5 0xaea2e7c5cf0565)) (q (w 0xe140d3837b12d2 0x1e742254969834e 0x25a44b8479d8886 0x25cc0d34969834e) (w 0x14e20d3c9690d8e 0x504339496988b2 0x25ee27f856292e3 0x3a4339893d0c6d))) (q (q (w 0x19ca49ec0d907e6 0x3c07189339266 0x24f41d6497d8d22 0x25fe18183d6927b) (w 0x24f615d893d0d8a 0x1e2c4c0c127081d 0x9fa49ec93d0d8e 0x260e35e827f8236)) (q (w 0x26162c2897b0da9 0x2824c3c1690c2d 0x174c1594989806a 0x13bc11b85188ba7) (w 0x162c297498b89d2 0x1afa4c6c44f0a3a 0x6d422b498f82ce 0x18da0dac437087a)))))) (q (q (q (q (q (w 0x10f61de83ad01c6 0x1af222bc0790659 0x177415949918236 0x264e28087a08bbb) (w 0x19cc4cac15d0d7d 0x185c4b6840a932f 0x266e1a083631333 0x14f24cec9431279)) (q (w 0x24bc29c499f8496 0x23fe2aa88fe925f 0x138c016895308fd 0x24824a9c1a70d22) (w 0xd8c339861707ca 0xaf44a3846f0682 0x26740d386d30752 0x106449e85050daa))) (q (q (w 0x24863c5895309de 0x1b141eb83090f15 0x1e6c36249219242 0x244e44989130a8e) (w 0x244c36184bb12bd 0x1b4c28e89210d8e 0x141436a86cb133a 0xfec3624913927a)) (q (w 0x103c199867307ae 0xea43c588810d8e 0x73c4c148819226 0x14744aa4913843a) (w 0x151c48986729243 0x254e08886bc9227 0x1b524afc0d10749 0x220449349838ac6)))) (q (q (q (w 0x249e1fd86729103 0x18418849a18d8a 0x25224d1c48108fe 0x158a4d2c6bf04be) (w 0x160c36a89a78a0a 0x260e1f289829353 0x267436989a91101 0x3a440c1a7127a)) (q (w 0x76a49ec0c5005a 0xc74207499d83d2 0x1a4449e88d89353 0xae4030831109de) (w 0x26ae16883a8927b 0x24f418489130d89 0x13bc3fc85050daa 0x69c211847f09d2))) (q (q (w 0x244c36a493d9102 0xaec18186c50ad2 0x11fc030899d127a 0x22043fc842309de) (w 0x1322348c691034e 0x43c1e7488188b2 0x1b542a3865707f2 0x24f608789049227)) (q (w 0x26164c2858b0da5 0x8d24cec0790c2d 0x61c21240bb8176 0x8960c28224846b) (w 0x76a212c1870851 0x5ec0eb41db8306 0x10a6216845483af 0xb0a216c5950f1d))))) (q (q (q (q (w 0x10c427e42c38556 0x10c621884fa88ab 0x124210fc17d043d 0x10bc2474491885e) (w 0xdfe157837e885f 0x6821c0c2af0701 0xaac16041a182f2 0x107e0bf841e8583)) (q (w 0x108220ec17f0839 0x38c41b417f82fe 0x1be03788348843 0x2432247c3fb0ef9) (w 0x164446944fb87e6 0x1e3e1fb87b289fb 0x212a2dec17d0b79 0x151c47547b38a92))) (q (q (w 0x21060c38840906b 0x102217ac2ad05e9 0xfd4206484b8b2a 0x23ae1fe890491a7) (w 0x502486c3f31259 0x164420349ad87ee 0x26c62578436935f 0x24d9c153091d)) (q (w 0x167c000459d8b3a 0x62cd80008b3f 0x62a2cdc5a90315 0x16b40c545a98b56) (w 0x16b62d7818a8b57 0xaca0c5c5b10315 0x174415945af8b9a 0x16c630285208567)))) (q (q (q (w 0x14822e6c6090a41 0x182c2f545218c06 0x175e30585d68ba3 0x16d22d3c60b0b4d) (w 0x182c29045b58c16 0x17ae30685ec8a43 0x16a2000c60d0001 0x18342d745a98c1a)) (q (w 0x16ae30385aa8b5f 0x16b22e7c6070b9d 0x17fc15945ad8bfe 0x16962f485a48567) (w 0x174a2cec5e90b39 0x17242dc45d38bd2 0x171e2e485c68b73 0x3a2cfc5c90b3d))) (q (q (w 0x64400741818302 0x61e0c3800e8323 0x3a0c1c183001d 0x63c0074185830a) (w 0x1726338800e831f 0x3a2f4c6a9001d 0x1abc00745ed8d66 0x180e32a800e8bff)) (q (w 0x3a302c6b7001d 0x185400746078d56 0x1e0038198801f 0x662005c00b0331) (w 0xac420f400d801a 0x1076158841c8333 0x6620bfc2b102fd 0x10ac20e41998856)))))))) (q (q (q (q (q (q (q (w 0x5fe215817e883b 0x23fa20fc38307ad 0x12cc3de442b87f6 0x182e02e88408c13) (w 0x2432306c15b11d5 0x162435f46158b0e 0x19c64b586908cab 0x1aa627089a908fd)) (q (w 0x1b2c20783651245 0x69c2b186d50a8e 0x69c35446ab8ce2 0x20b2354c6910ce2) (w 0x1abe4ad833b00b2 0xd9436182ff090a 0x1ace36587750976 0xe4435986a90d55))) (q (q (w 0x249c0d386710d22 0x1aae32a86d48d53 0x1aa44c287ff0d9d 0xe343628671034e) (w 0x6a422546a98d22 0x60c35bc2d50d67 0xaec1c4838b0622 0x1a443fc89a900c2)) (q (w 0x1aa40d3842308fe 0x1ef625a85808d53 0x210635486cd0aa2 0x23fe354823509d1) (w 0x14742c189270b01 0x141428086d50da6 0xaec36584b511fe 0x1aa436686c50aa2)))) (q (q (q (w 0x24362c786be91ff 0x23fe15d838511fd 0xc4c185802d0309 0x236427780c507ae) (w 0x8d415d88ff0712 0x1c0c248d98d52 0x147442048ff8016 0x15442c04841924e)) (q (w 0x1b2c42086c49247 0x1ffc3d048418da6 0x1aaa493c84111b2 0x8d427489730ac6) (w 0x11ba493c9270d52 0xa24153496b893e 0x26d635f8769130b 0xd9c1b286cf0d7a))) (q (q (w 0x210427f86d5081e 0x249c46c84130292 0x243648686d29083 0x1aae48684ff0d55) (w 0x21024dbc2f707a5 0xf72355c9270d56 0xd4c2074841860a 0x41c4758672924f)) (q (w 0x185c1ee86c31373 0x5241b3831d06a6 0x23643558413081e 0x236648786be8d57) (w 0x243e275839f09dd 0x19ca4ddc4b70b01 0x16c18a49bd8286 0x270619e8337137f))))) (q (q (q (q (w 0xea44e1c2bd0655 0x1b1417b840f0682 0x1b3419484b70626 0x7bc25449c58d52) (w 0xa92254c4c909a2 0x26ac36149c784be 0x1b324e2c6ab138a 0x129a4e4c83f1246)) (q (w 0x158c2b389cb83e6 0xaec1c289c4939b 0xe1418986c4938b 0x26aa4e7c6c307f2) (w 0x27144e789d1870a 0x1aae15d86ab0d52 0x22fa4e2c2930b41 0x14044b448bf851e))) (q (q (w 0x26d61b089b4939f 0x195c480c3e91201 0xdc44ce832c93a7 0x115c339499d8682) (w 0x103c1a083670c2e 0x1e3222bc2f7096e 0x1aaa4eac6370ed2 0x115e35486cd08ae)) (q (w 0x1aac22b89270d85 0x1aa62cf85f088af 0x20b24e9c9d30ce5 0x275e005800d000e) (w 0x1f824ecc37b09d9 0x166426849db8912 0xe341eb459988b2 0x1b144efc31d13bb)))) (q (q (q (w 0x20b222bc6ab08ae 0x103a4f0c0eb01da 0x3a41d6445788ae 0x277e4ef840e93c7) (w 0x20521d9c2d70765 0x26841c683d705fa 0x136a22bc6ab08ae 0x15342c046ab8836)) (q (w 0x23aa4f3c51b13cb 0xdf417a49e9829a 0xfe42a683cf07a2 0x27ae06c814085eb) (w 0x1b0c4f6c4b10b01 0x27c620c84da93df 0xeb44f9c0d912e1 0x27de12583ac93eb))) (q (q (w 0x1afa42fc85f0d79 0xa542ae49f9854a 0x27ee279854d07d2 0x27ba4fec39f0acd) (w 0x115c368854d0a36 0x223c2b349ef8d9e 0x27ec36a89f5073e 0x1b3c4a986bf0ed2)) (q (w 0x103c1b084130292 0x5b44ea86be92a7 0x27bc1b089530cae 0xaec20784130292) (w 0x1b3c22b86d10da6 0x121c0f584aa92a7 0x109c4f7c47f13ab 0x27ee1d489ab0666)))))) (q (q (q (q (q (w 0x9544d2825f127d 0x3641d8493f8d7e 0x23a647486d293ff 0x159a500c1650551) (w 0x13c426d4a0390c2 0x281e24989a2940b 0x5b4339893d0cad 0x247c339493d8292)) (q (w 0x1b0c1d68a0981b2 0x103c1b886171126 0x28361bd8a0b8292 0x185c449893d0d85) (w 0x107249ec40f06e2 0x37406d81190d52 0x12dc0a2814309b6 0x146c03c85810976))) (q (q (w 0x1b0433984f30a9a 0x280a354c1490d1e 0x1aa436a8a0b073e 0x24f431b825f0292) (w 0xdc430b86bf141a 0x224c36182bb081e 0x254c20984570da2 0x16c41646a98da6)) (q (w 0x254e20d8474927b 0xeb401680bf1059 0xf5c1ed805f1407 0xaec506c3831417) (w 0x28462a58580941f 0x27b2509c2550551 0x285e3698a158a36 0xf54452895b1059)))) (q (q (q (w 0x1aa450786c49433 0x241648286728d53 0x20b250dc54f0b01 0xeae1d5887f01ce) (w 0xeac31b825f112d 0xccc36786170d7e 0x17c40a889306c2 0x5244d083d707b6)) (q (w 0x26841c1840f0826 0xeae36982bb0d52 0x1aa625b82f70655 0x1b3a43fc28911dd) (w 0x13644ab489793da 0x279435e89130a9a 0x12c432b867307d2 0x115c36886cf11e2))) (q (q (w 0xfa62ab82bb0d86 0xe7c1d680d90289 0x160425d86cb12d2 0x104c0a4867300f2) (w 0x1b0c22b86d10a9a 0x1b141f483710c2e 0x13661d582bb081e 0x11641cf89f70a81)) (q (w 0x136428f86cb12d2 0xeac22b86d107d2 0x275a1f4c6c50576 0x158c2b3849b0472) (w 0x136628588e10a7a 0xeac26c83e90da9 0x23c44e943e98576 0x19ca489c2bb0d86))))) (q (q (q (q (w 0xbdc25b8913133a 0x272a489c40f0d86 0x142c2b18567129a 0xeac20789130daa) (w 0x1b141f486cd0576 0xe7c509853c87d3 0x1b3c3b489fb1227 0x13640a483610d7e)) (q (w 0x16024abc893081e 0x26d435e499d8a3e 0x104c20786cf0292 0x27324dac3e91126) (w 0x26d436a89d38a16 0x224c209845712ae 0xeae15d83ab07d2 0xfa6179810707b9))) (q (q (w 0xeaa4abc50b0ac5 0x27ba1d5c2bb141a 0xdec1d649b58612 0x27de12683ac93df) (w 0x26824fdc9bb0d99 0x15a21d5c3ab141e 0x8fc28a4a1d847e 0x28862a683cc943f)) (q (w 0x287e2b18a1f0ad1 0x260c2b381a71395 0x19ca4e5c2bb0a0a 0xd1c216c6bf085a) (w 0xa9a511c6c30d9e 0x13241018369130e 0x76c24049878996 0x15a432b84e10536)))) (q (q (q (w 0x1242512c3e71306 0x289e23d847503c6 0x15a414089870d7d 0x276c2744a29893e) (w 0xaec28283851306 0x275c22e898693b7 0x141c140829b0d7e 0x195c24f89830ad2)) (q (w 0x276e4ed898787ce 0x158a515c1631095 0x7b44eb4a2d893e 0xd0426484cf08ba) (w 0x141c2b48a2f880e 0x1592516c49f145a 0x10641108889145e 0x14141c284e909da))) (q (q (w 0x1b2c4ed8a2d0576 0x12dc17b89bb0a3a 0xc1c23f48898da2 0x28964c18a2509c2) (w 0x11fa516c4e110f1 0x28945168a2f92ea 0x1a441bd83850576 0x1b4c44486cd034e)) (q (w 0x1b143618a230da2 0x222636289770daa 0x132c264821706e9 0x641614a2388ba) (w 0x12c4196876d145b 0x153450a4a31868e 0x23a2519c6d3142b 0x288c4eb48e98a9a))))))) (q (q (q (q (q (q (w 0x288e28882b90536 0x124c43c8a1f0ad2 0x12ec25b86cb0d9a 0x195c51986cf11d2) (w 0x135436186c707ce 0x6e60dc842891d3 0x1022214c54d1375 0x1b1c4748a33932e)) (q (w 0xbdc4a948e98daa 0x254e24484930d9a 0x1b1436388e91111 0xa0449f89f89113) (w 0x260c50f85690746 0x106c51648e98da6 0xbdc23a832d0656 0x285436784930d9a))) (q (q (w 0x1b4c26a88e90912 0x124c47449f98a9a 0x12c425b86cf0d9a 0x10042d785d913f2) (w 0x1b0436483e30806 0x1b4c26a83b50772 0x642cf85da93f3 0xcb4518837d008e)) (q (w 0x15341e683d10eda 0x9042b24047868e 0xa9c1548281127e 0x85c10a89d70d7e) (w 0xd2426786170406 0x254a49fc40b0682 0x264433949538a9a 0x24fa50ac3d11323)))) (q (q (q (w 0x1b3c3668493132e 0x27e44f384b1096e 0x279e36986c50d86 0xebc51ac37b0799) (w 0xbdc3b580e9057a 0xef431b81a70d9a 0x265c20543af868e 0x108c1bd8a2e8ed7)) (q (w 0xbdc50a4a2f8d22 0x1daa50aca2f0d9a 0x1f842744a37868e 0xaec17b8505070a) (w 0x12240d3849f0d9a 0x1dac202893e8fc3 0x28dc36786c30fc2 0x1b144bb86c50d86))) (q (q (w 0x1b544f386d10da6 0x133c0f68568880b 0xc1c18e81db0fc3 0x69c4d1848108fe) (w 0x1b2c36786cd0846 0x1b0c25d84b1096e 0x160428e8a30946f 0x1b342a88a3185ee)) (q (w 0x1a4251cc3b9034e 0x272e36889cb144a 0x15544e58a310d99 0x1b443678a390d7a) (w 0x1b241f185af0bb2 0x272e1dc83b50d82 0x257e282838512bd 0x28a44d281cb0205))))) (q (q (q (q (w 0x275c14082a504aa 0x1afc14d89830a0e 0xf9c32b849f0ad2 0x195c4e5895f0576) (w 0x28dc202840307ce 0xef431b89e70da2 0x1b0c36986c71112 0x1592202c6d50d8a)) (q (w 0x58c27886570532 0x11344eb86bf0a5e 0x133c2648217042a 0x101c1a083490c2e) (w 0x222628d86d50812 0x275a4d2ca2f08dd 0x9d41e949cb842a 0xcac2ec8a2c84eb))) (q (q (w 0xee420085af065a 0x1b44279855893cf 0xea2512c489034e 0xf3415e8a2986f6) (w 0x30c1ca4a2f8eda 0xb2c518c3b10752 0x24fe249893e9477 0x15643f481e5085d)) (q (w 0x24fc36a84f303cb 0x102c1a185cf0bf2 0x1b3c36086c9132e 0x1b3436983b50772) (w 0x50c00a82f4885f 0x195c339810f0282 0x102c1a4861702d6 0xbd634786c90292)))) (q (q (q (w 0x24fe165845b0885 0x10ba041c0830b3d 0xef431b82f51376 0x285c28d83b9076a) (w 0x124c44442f58da6 0x1134448442f8daa 0x10bc279852f0ab2 0x27ec20383410a36)) (q (w 0x1b3c369851b05ea 0x17e40f242f5942e 0xbdc4f341e58b9e 0x124c4a9842f8d9a) (w 0xf841f186c10d92 0x1e3a2e7c3e50daa 0x185c33986bf00f2 0x1b54474816b0d7a))) (q (q (w 0x100c1f3865707ca 0x173c36983bd0c6e 0x1b3c17a86d309aa 0x117426445cf942e) (w 0x5ac14d837513ae 0x15a415b82b90a22 0x124c50f856313f2 0x12ec25b86cb0d9a)) (q (w 0xca41de86370b9e 0x195c26a83ff0da6 0xbd41f286d507ce 0x18da2e7ca170d9e) (w 0xd2430b816b0a6a 0x10140a4840d0682 0x254c21286cb127e 0xf041ff83290926)))))) (q (q (q (q (q (w 0x1b4c36a851b09aa 0x101415b8a1e8bf3 0x1b541ff81491113 0x185c0b588889123) (w 0xca4448840d0692 0x14d2444c6d507fe 0x18dc4c7840d0682 0x13541e085f91112)) (q (w 0xf9c32b86d30a36 0x285c36782f507ca 0xadc51145358b9e 0x124c50f85630ad2) (w 0x12ec25b86cb0d9a 0xf9c36a86570a6a 0x285c36782f507ca 0xbd61ff832909aa))) (q (q (w 0xec229ac2cb0885 0x1b2c16585cf81d2 0x18dc1d789ed0a3a 0xdec4b143af877a) (w 0x285436845f98752 0xb2c1d8488985ea 0x1b2c07488891123 0x1b441d788970a3a)) (q (w 0x1b4c1de863705ea 0x108c49f43af8d9e 0xe0605a838091d3 0x1b3424988350da9) (w 0x23a436584bb1376 0x26ec36686d1034e 0xb9c17284c892a7 0x52420285f912c7)))) (q (q (q (w 0x158a2fcc3c107fe 0x71410a89d70a0e 0xd2426784c90c2e 0xca42fc840b0682) (w 0xbd41d789530da2 0xbac26545f98daa 0xa4c0c549f9899e 0x10e415482a70362)) (q (w 0x275c0bf86bf044e 0x11a42f782150d96 0x185c4748203089a 0x269426784c90ba6) (w 0x102c1a083430692 0x1a3c36086c9132e 0xed44dd86cd0da2 0xbd41d789530772))) (q (q (w 0x76a149c5f90da6 0xc1c18e84cf03ce 0x1fe4211847f1346 0x254c14984bb0d96) (w 0xf0419489bb0d9a 0xa4e1d782f50da2 0xeb22f7c8e9034d 0x127c15d85f9870a)) (q (w 0x156436a889101d2 0x3a436586d10912 0x1ace16b86b28ff3 0x1a441838391105a) (w 0x108c474847f1346 0x1fe444486ca92a7 0xebc149851d0a4a 0xbd436983bd0c6e))))) (q (q (q (q (w 0x13ec1c083cc9113 0xcb4516832a8703 0xacc2ef838089f7 0x1b043648559091a) (w 0x258c1d8438185ee 0x149407487f91112 0x18dc17a82930a3a 0xa4e1d786d3077a)) (q (w 0x28ca1d7c2d70f55 0x108c4c542938526 0x177e2f789528a4b 0x1fe61e280b112e1) (w 0x1fe41e981150ce5 0xcb415f80490b3e 0xbdc23c89e70656 0x1b3c24986cd096e))) (q (q (w 0x1b54347848913da 0x1754200840307ca 0xf8c36086c90772 0x108c23f42bf87c2) (w 0xbcc17b86cd0803 0x1b0436486cb13ce 0x87a3fcc3e107c6 0x77c13e8279023a)) (q (w 0xa9415382590316 0x1af435f89d7035a 0x15a4140829b0532 0xf9c32b868f057e) (w 0xbd420183e50daa 0xee415985bf0ba6 0xf8c36086c90da6 0x28e208ec29307c2)))) (q (q (q (w 0xee42d785d91122 0xf841f186c10d92 0x1b4436787f90d96 0x6b42ef842e835b) (w 0x15ec28e86cb01d2 0x1b241de8637023a 0xf0436983290d82 0xf841f182f50da2)) (q (w 0xe14274411d8526 0x106449f89da835b 0x17bc36682f708ea 0xafe1f286d50912) (w 0xb2c201c1a50891 0x28dc47486cc885f 0xf041948581096e 0x1b5444b82f50da2))) (q (q (w 0x6b22dfc29307ca 0x16fc49d41ad8a0a 0xa4c2bd82be8b7f 0x1b4c2df851d0d96) (w 0x10ba15fc2f50da2 0x14144eb82bb08ba 0x15a44c1829b0532 0xf9c32b8987057e)) (q (w 0x1b4414983e50daa 0x16fc28e86cb05ea 0xd1c27d42bf8da6 0x1b0436485af0bb2) (w 0x88428384ea885f 0x126c23189d709f7 0xbdc36684230f12 0x1b4416d82cb085e))))))))) (q (q (q (q (q (q (q (q (w 0x524202442f8d96 0xca42178405881a 0xf8c17a83c107fe 0xa4c1f286d507c2) (w 0x16fc28e857b023a 0xafc36783470da6 0x694231844885eb 0xb2c14d829913ae)) (q (w 0x1012217c5690d96 0x10bc1f283c107fe 0xafc367834705ea 0x195c08e85bf0a3a) (w 0xa4c1f283e70daa 0x1afa08ec6d30652 0x6e4299429382c6 0x6e62d785f30a5e))) (q (q (w 0xdfa15fc29913ad 0x2de26e84db016e 0x1a420dcc4f30371 0x280a17ac38d11d2) (w 0xdfe1eb83db061e 0x101624a830308fd 0x20b416b88ad0891 0xf5c1ed830f023e)) (q (w 0x185c1b484cc885f 0x19cc0ed860d03ce 0x12141ee805d020e 0xe0c15d84950606) (w 0xb6c297844d085e 0xfb427986570372 0x1b4436086c907de 0x1b3c25b86cd05ea)))) (q (q (q (w 0x1b1425d86cb0962 0x124c5068a1e8373 0x1b541f581b885b7 0x1b3c36682f505b6) (w 0x12ec25884b70d96 0x6e608e86c50da6 0xf741c781211059 0xc8405042f587ae)) (q (w 0x6e60dc85808643 0x10be4be80e71265 0x282a1d9c0ed0765 0x146c3688463871a) (w 0x47436286d30372 0x20b416587aa8373 0x1336181830f0576 0xe3c26683af05e9))) (q (q (w 0x1b2c366837f141a 0x20b21d7c4bb096e 0xc3c1bf87ab071e 0x195c1d7858086ff) (w 0xef431b86c507de 0x1b3c16d86cc875f 0x1b542c084b1096e 0x47436284d5075e)) (q (w 0x1b4428d86d30372 0x47436286d308c6 0xebe16583a88373 0x1572266c1b91465) (w 0x137635f86bd0512 0x1a422dfc15d0549 0x217c32b43af875e 0x20b418783df0242))))) (q (q (q (q (w 0x1766279843d005a 0xc5c15d89f1127d 0x17641bd838303ca 0xee436086c908e6) (w 0x13cc26086c5076a 0xdfa0f2c6d113f6 0xe3c484882d059a 0xc0c1de86370bb2)) (q (w 0x1224194847f061e 0x2da1bfc4f30ab2 0x106c24680b78bba 0x109c2ac837f0d9a) (w 0x1b4427981e50d96 0xee436286c10d92 0x1b140dc8463076a 0x6e636984cd023a))) (q (q (w 0x27ea0f2c1e903b5 0x1b5408e86c505b6 0x47436284630372 0x48445041b9912e) (w 0xdfe07488d485b7 0x18dc0dc851b0da2 0x47436284cd077a 0x153c35e411d8da6)) (q (w 0x4741dac6d10373 0x73601e81cc891b 0x1b52266c4f11319 0x17424345d992de) (w 0xb9c22245dd87ba 0xd1c20645df8896 0x17ce4bb86c48bdf 0xaea3fcc2d70761)))) (q (q (q (w 0x118c246485f859a 0x124c4b183a8891b 0x47424685f29113 0x39c071882c823b) (w 0x17ce45a840e891b 0xeaa296c52d0ab9 0x225e207836b06ca 0x22b615b82e51461)) (q (w 0x287a474c2b71475 0x1b1a499c3230572 0x287a49dc11d0826 0x6e44f64953893e) (w 0x1b4428d88970d9e 0x25be08e86c70da6 0x185a4b8c2f70659 0x103c1b687bf1412))) (q (q (w 0x25bc08e86c708ae 0x102a08ec93b0292 0x1194463493b87de 0x954152496f856e) (w 0x16664a5859892fb 0x75e2d585bb03ad 0x1b3c2d5c3470815 0x1b2c28f89388b77)) (q (w 0x260e0e085409273 0x132c28681ed13ae 0x124c43c84590ad2 0xdec1798874930f) (w 0x231a43ac3db07ba 0x263622c8969073e 0x269622282490a81 0x13240e089cb06e9)))))) (q (q (q (q (q (w 0xf5c23e89bb8996 0x263415b82b90a1e 0x26944b488c70a82 0x12c436586cf08b2) (w 0x272e08e83290976 0x16024edc4650575 0x76a4e5c6c51396 0x121c24e89e780ba)) (q (w 0x27ac1d849ed88fe 0xf7408389ed087e 0x231c22f82bb0606 0x1b2c35f815d141a) (w 0x1b4408e89cb0a3e 0x272e36286730d8e 0x14d24f5c45f0885 0x3b43fc453588be))) (q (q (w 0xe3c02e882c9413 0xc0c1eb83dd090e 0x22ca505c5350576 0xc3c15d882d0596) (w 0x125426448b38606 0x285e0e089d6942b 0xb5c22f802b0891 0xc0c45982bb0ff2)) (q (w 0x210e42185689167 0x92c1d84a238936 0xaec22f82cb0a82 0xe3c091860b0932) (w 0xf5c1ee8a0b05ea 0x47426c88b31412 0x282e24c82ba9167 0x279c2434a2d8ad2)))) (q (q (q (w 0x22cc49c49e79446 0x22ce4e586c50da2 0x3c604980f10289 0xe3c4e5c11f07b5) (w 0xbd4182882d146f 0x28ee25b899c9473 0x111e1d8824d088d 0x26924fdc8b313f5)) (q (w 0xc145014a3d88b2 0x94a501c3d707b6 0xa9413d8255043a 0xec422086bf050e) (w 0x41c35e890701b2 0xe3c416830507ba 0xaec51c86571406 0x26545048a0d08be))) (q (q (w 0x1b2c4d2811d0d8e 0x19cc36889fb0a3e 0x1b1408e88b3084a 0x1434132853a9167) (w 0x2456181891493f7 0x22ca4f3c9e707b9 0xbac46343b5876a 0x41c48248b3856e)) (q (w 0x5241b388d70c2e 0xed4362840f0826 0x1b2c12682f8920b 0x1efc2a085810a3e) (w 0x1b4448283ab05d6 0x1b3c258811d081e 0xf72482c3b5112e 0xd9c18e86171372))))) (q (q (q (q (w 0x1b1420784130292 0x147c35549b9876a 0x150427884470d96 0xbac172837b0a72) (w 0x10944dc83ab0626 0xca420789050d9a 0x1b141da811d0da2 0x1b420dcc6d10372)) (q (w 0x111e0dc83b593ca 0x143c15c88c31375 0x25a4463854109e2 0x1b2c36788e908b2) (w 0x1b5419484bb0962 0x1b1c36a83e50b02 0x6e41e086d10a9a 0x16642dd4905823a))) (q (q (w 0x265435e86bf0512 0x19cc482851f0d96 0x1b541f286d1023a 0x14f2482c6c70372) (w 0x26e6287899584ca 0x126c4ddc29b0ad1 0x28861798a209407 0xafa4c3c9870239)) (q (w 0x150215fc56711c2 0x29062308a3f84d2 0x280c15f850d13ae 0xd1c3b583e70cae) (w 0x1b1c0dc89870d9e 0x132a15fc905023a 0x1dae24984671306 0x275a4c1c03d0205)))) (q (q (q (w 0xafc49c49878a1a 0xafe36881b90a9a 0x24e615b82b90755 0x203e25d84b1101d) (w 0x26a4521c43f08fd 0x28c417383ab126a 0x24e446381b90782 0x145a522c2bf023a)) (q (w 0x291e3d0846d032a 0x28c41738897148a 0x4740dc83c1118e 0x2652522c2bf1272) (w 0x290c3654a498a1a 0x12644d485810a3e 0x153440782e70756 0xf045188a450da2))) (q (q (w 0x47415f89390372 0x292e45a87c49487 0x292c36784b1088d 0xafc49c8a451486) (w 0x230424c8842888f 0x290412583ab13ae 0x111c28f86cb11d2 0x290c29c85410a1a)) (q (w 0x47415f8939148a 0xafe0dc83c10da2 0x1b3436884290371 0xa6c4eb43ab857e) (w 0xdf42cf44298532 0x175435e827503aa 0x1b0436483e307c2 0x111e2a6847b0d1e))))))) (q (q (q (q (q (q (w 0x20b409e8069094d 0x28241d083870572 0xf4c08383a91462 0x1db415e847509ae) (w 0x12dc2a683c10912 0x147c36586cd05ee 0x10a42b486cf0da2 0x118422c83e70cae)) (q (w 0x135e368851f0d96 0x1db44d782df008d 0x135c1a382f7096e 0x147c36584590d9e) (w 0x1b4434786c10756 0x1b1c0dc82bf0d9a 0x270a023c11d120a 0x132422184d78682))) (q (q (w 0xaec25285689087 0x290421489d711d2 0x14e4365850b0a1a 0xf9c32b83ab0a3e) (w 0x1b1c0dc83c10da2 0xeae023811d120a 0x29044eb84a51085 0x14e428582bb0a1a)) (q (w 0x18dc35f81670b76 0xf042a088e904d6 0x1b3417b84b7084a 0x241436381b9057e) (w 0x11e1d58047023a 0x15340238a3b0d95 0x6e415f86cd0da2 0x103c26b8a30808f)))) (q (q (q (w 0x1b3417b84b70782 0x11c49c81b9057e 0x195c2148566808f 0x280c32b41b987ce) (w 0x10a42b542bf87ce 0x135e45a8a148757 0x16ee34882e70751 0x210e2ba896506f6)) (q (w 0xf32460c5031329 0xf9442149058aea 0x13724b2c0470daa 0x25942ba853909e2) (w 0x137636a811d07ca 0x13ba2ddc38d0b75 0x108c4d249658726 0x137423186c4932b))) (q (q (w 0x210a26ec0470d8e 0x14e446089d7057e 0x210e27f86c711c2 0x210c36285bb0a71) (w 0x47402384dd09fe 0x16ee51a84e889bb 0x134a421c9590d7d 0x26be2518959842a)) (q (w 0x24122ccc2890b31 0xbdc517490586f6 0xca43c549c387ca 0x116423283e5120a) (w 0x15d408e89c30d9e 0x270a482c6cd05ee 0x128c4eb49c38aea 0x18dc25484c904de))))) (q (q (q (q (w 0x47420388430682 0xe02421c6d507ca 0x11c26a83bb076e 0x15d4421896707ca) (w 0x270c36785410a06 0x1b54482853909e2 0xe0608e80470d9a 0x18dc35f81670815)) (q (w 0xa4c32b484384d6 0xd1c42142938852 0x47402384ff0a7a 0x116411a85ba9087) (w 0xbdc2ba88430d9e 0xe0427f85390d9a 0x23840dc811d008e 0x474023838109fe))) (q (q (w 0x26b21c0c4dd0d8e 0x118c02344dd81b2 0xe062c083810d8a 0x203c36589950d99) (w 0x4741c084bb096e 0x125c50b4381808e 0xe022ddc4c909a2 0xa4c15243818bb2)) (q (w 0x1afc2b382550502 0x13fc29e88e10d8e 0xa4e08e8381008e 0x25ea1c0c4a10ac9) (w 0xe242ecc2bb093e 0x115c175840e901f 0x14d2421c0470526 0x52446c49058846)))) (q (q (q (w 0x954207841306da 0x115c08e88430a82 0x225c36780470526 0x116436540478526) (w 0x47636684b5107e 0x26f2149c2d10885 0x21c423444380e6 0x10941868337067e)) (q (w 0x14f44b4824d0896 0x28c41d8839f13c2 0x147c36589ab05a2 0x1ec433944578da2) (w 0x76a421c33b00e6 0x210c361489783d6 0x210e4cb86bd008e 0x1e7e169879f0761))) (q (q (w 0xbcc339842b0d79 0x142c3d0442b9086 0x210a46cc2bb1087 0xa4c3654843856e) (w 0x1b34212811d096a 0x259e1cf82ba823b 0x1b0c1e084570769 0x21c41643b5808e)) (q (w 0x25d419f49bd8112 0xe1c4b48847137a 0xb441bd8a31073e 0x1b442a683c11356) (w 0x120c012878092eb 0xdec1e682f3067e 0x1b0a1e6c3a90762 0x25d43ba80471336)))))) (q (q (q (q (q (w 0x1b1c02386c30856 0x8ac22a43b5876a 0x76a115c4db09be 0x263c4a5442b861a) (w 0x3a41858637066e 0x28241c783b1105a 0x147c36589ab05a2 0x266222ac0470d86)) (q (w 0xcdc19f8341137a 0x120e02386c30612 0x476366811d1421 0x26ac168838f0906) (w 0x11c36186d108aa 0x25d61cf879a89bf 0x1b1c1da84df0d89 0x263e135854089bf))) (q (q (w 0x76a4ccc9d30575 0x283a4e1c33b00b2 0x270c4f383231166 0xc2423f848703d6) (w 0x115402386c3023a 0xaea08ec6d10d8a 0x152c3de445592ae 0x4724f0c6cd1387)) (q (w 0x1b1c1da84df084e 0x1e7c49e833c823b 0x27921dac2d10fba 0x41c22144df8eea) (w 0xed406183b093cb 0x1b0c1dac9ab05a2 0x288419f4a0f808e 0x28c44238387137a)))) (q (q (q (w 0x1b444d582d106f6 0x11c3618a0f0d8a 0x474369851b09be 0xf32508c6c50da2) (w 0x1b0c28d8a2513e2 0x1b54279854d008e 0xdec1b1839f10f2 0x26ac47483b51462)) (q (w 0x1b1402386c305a2 0xb1451843cd8da2 0x16419d49f1856e 0x285e1868487142b) (w 0xeb421e842f0811 0xaec50b882d070e 0x1b4c3cf846f092a 0x266c21380470d86))) (q (q (w 0x1b0c36983cd13e2 0x4743638a11008e 0x26ac1c78482879b 0x10be02386c305a2) (w 0x10bc21388c308fd 0x1b4c368854309e6 0x10f602386c30612 0x1b54217842713cd)) (q (w 0x11c3618309087a 0xf361e6811d0d8e 0x28c41c389bd108d 0x18da217c2d11356) (w 0x10f61de83b1091a 0x120e50b879f1059 0x123618489e507b9 0x1e6c1ee80c71431))))) (q (q (q (q (w 0x101c36348478612 0xec2203ca0f0682 0x101c461c3bd1292 0x47436986c705a2) (w 0x1fa2203c0470d86 0x1ef436547e989e6 0x1b342a584071293 0x474369851b079a)) (q (w 0x8a42de411d8da2 0x101e1628690879b 0x10c22deca330d8d 0x1002218c5d30c02) (w 0x6b40d382bb05fe 0xaea4cdc423120a 0x185c1ab835d13a2 0x120a4b6c96d076a))) (q (q (w 0x1e243ce839105d6 0xebe1688423075e 0xed41a0896d0815 0xf3a241c0470d86) (w 0xe6c218496d93de 0xc3419d422f845e 0x10c64de882d0737 0x185a454c3911151)) (q (w 0xd041a8879f0862 0x13a2218c9970816 0x229a4f7c3850a02 0x26f419d833d0602) (w 0xd443cf8617105a 0x26f64cb840b0682 0x8be2af822f0ab1 0x10c411a89ef1379)))) (q (q (q (w 0x10c636986cf1152 0xaea203c4070751 0x10c436149bd86ae 0x1b1c08e8483008e) (w 0x120e4a786c48863 0x147436582d10b9d 0x1b141d789c8929f 0x18dc4a782d10ece)) (q (w 0x11c3618523077a 0x1e0e17f87829393 0x1b0c203838d0905 0x7c1604483808e) (w 0x253c2c04a0f8872 0x18dc3ba80470d86 0x1b142a889c9077a 0x1dd424186cd08c6))) (q (q (w 0xef431b894f1392 0x11c36185bd0862 0x1322218c11d0d8e 0x12d43664483863e) (w 0xd5443245bd8b02 0x26ac270829290cb 0x12a24e4c45912d2 0x284615d835b08ca)) (q (w 0x185c339815b0f61 0xcec3628073010e 0x286645283011142 0xaec24283550d5d) (w 0x101c1c88385034e 0x22be1ad88ae8d5f 0x1ef2510c3910759 0x26523dec6cd0a8a)))))))) (q (q (q (q (q (q (q (w 0x140c2dd499588b2 0x1aba2ddc5390a82 0x16ec4168465061a 0x219420383910f3e) (w 0x28422ddc407070a 0x27bc41686bd1432 0x16ec4e482351152 0x11c361879f0da6)) (q (w 0xd544f78a109433 0x27242dd82351432 0x1b1c36980470d86 0x13424e4c431023a) (w 0x25344bd49ef8382 0x7b42b24a1989fe 0x127c4eb8a25899e 0x6b427582bb0462))) (q (q (w 0x238429e85bb046a 0x13fc29c846512d2 0x47436989c91432 0x8c602386c30862) (w 0xb443ee89bf0679 0xed41c288648b77 0xb144e049bf9356 0xbfc33849c9856a)) (q (w 0x24f419b46718d5e 0xd6c162879f067a 0x1ef420383910ce2 0x1b0c4df86cb0a3a) (w 0x12a2203c6d5008e 0x101c08e44838906 0x1022203c2310862 0xcf419b805b087a)))) (q (q (q (w 0x1abe02386c30ce3 0x127c11a81ad0575 0x1abc168846f034e 0x252c29180470d86) (w 0xb1433846af932e 0x11c36186af06b6 0x1abe24989f88ce3 0x8c420389970ce1)) (q (w 0x47608e86c70862 0xed2118c3551421 0x150c4ce44078f4a 0x11641494431907e) (w 0x147c36986cb0ce3 0x113425447a58a36 0xcec15e82fd086e 0xb4446147bd867a))) (q (q (w 0x109c4f689b49187 0xb4c19f80250ff2 0xbd618483dd05ea 0xbac0158a390575) (w 0x28341da83b10896 0x10c436582d10526 0xfbc32b82f5084a 0x47436a83e50d8a)) (q (w 0x1b4402386c30d8e 0xd541ad885085eb 0xf9436288470f36 0x11c36186c7023a) (w 0x1b4c279852e8863 0x1e941498671089a 0xbf41c18a108a5f 0x50c08383dd07b6))))) (q (q (q (q (w 0x25223dec7bd00e6 0x1b3436a85430a5e 0x14be02386c30f4a 0x211e33888c30da5) (w 0x12d43de8a0d0461 0xee405b42318d9a 0x106c11886d309e6 0x1e9429788470d96)) (q (w 0xfb41f586c10d92 0x1b1c08e83e50d8a 0x1b542a180470d86 0xbd421884250d9a) (w 0x2de33986d50da2 0x19cc41684dd1171 0x205c1ed8107023e 0x1b0c1f78657071a))) (q (q (w 0xf9436280b7008e 0x2de363811d0daa 0x1b4a118c3931395 0xbd6368851b08ae) (w 0xb441d880c31355 0x11c20386c28863 0x6ec22444078d8e 0x15a4214845d0996)) (q (w 0xe7c4d541bb8926 0x31c05f890a88af 0x11fc21584808a5f 0x167a215c493057e) (w 0x10dc2fe837d003e 0x124413a81d50872 0x13240f186bd089a 0xbcc24f847508f6)))) (q (q (q (w 0x1a3c36083371382 0x1b142a683e30aae 0x1b3420d84b50982 0x137c21585bc83c7) (w 0x153420386cb084e 0x1b1c36282f50da2 0x11c361811d016e 0x1b4c186843c84eb)) (q (w 0x6ec21784d9067e 0x1b1c16883b51462 0x109c21589548377 0xbd4368854d0376) (w 0x1b1c36283e70cae 0x6ee02386c3023a 0x1e74126c24d0a79 0x211c51883b1073e))) (q (q (w 0xb444d588e90896 0xdec1e289f486fb 0x113429c84f109b6 0x4744a384370da6) (w 0x153436584b50836 0x113c514822a878b 0x1804160801f0872 0xb7c3f585d30bae)) (q (w 0x1b2436783c5057a 0xf8c05b85570d82 0x11c363811d07c2 0x153436584b50836) (w 0x23844a683aa803f 0x1d4223422b8a16 0x27cc33983c7028a 0x1b4c1dc83b101b2)))))) (q (q (q (q (q (w 0xd6c30b82bb0456 0x195c0f1836306aa 0x106c25a86c507ce 0xf0c51340758d9a) (w 0x17ec0da852b09b6 0x10dc17085d30bea 0x7c2608075057a 0xdf436584b50836)) (q (w 0x9d40dd86cd084a 0x1b0c36086c905ea 0xf8c05b8557008e 0x1b14368854d07c2) (w 0x254a00fc6c7023a 0x9bc2a040758572 0x261c0dc41b588c2 0x123419f41bb857e))) (q (q (w 0x11c36182d10612 0x242c08389f283c7 0x279419f422b87b6 0xe0c15d82fd0fbe) (w 0xed417582d10456 0x7c0f184250526 0x27aa0f1c0470d86 0xc244f3422b858e)) (q (w 0x1b0c00f80b713c2 0x1b2c28f8427008e 0xaea00fc6d103c6 0x266c1d741e38646) (w 0x11c36184230856 0x7c36386c5023a 0x237c0d34275816e 0x1b4c27f897b0376)))) (q (q (q (w 0x1f120d3c6c50a3a 0x10a4348846906b6 0x124c43c856909c2 0x6ee1f386570856) (w 0x25dc3ba81a70b01 0x1b140dd82750d96 0x1b1c08e80b7003e 0x110a0d3c0470d86)) (q (w 0xb44362833d1322 0x9d41a0842c84eb 0x9d636380470d86 0xafe23082690a75) (w 0x6e627f88e10371 0x11ba160c51d0da6 0x272415d849f12f6 0x1602163c235035a))) (q (q (w 0x9d436584b50582 0x1b1c08e80b7003e 0x1b140d386cd0aa2 0xaec12882f8834f) (w 0x204213ac385063a 0x36413a833f00e6 0xb441da89ab0762 0x9d602386c3003e)) (q (w 0xee40bf8a0f0ee5 0x1b3c3ba8923089e 0x1b2c00f84d5008e 0xee43f585d70ba2) (w 0xf8c1f086c90d82 0xb1a0bfc11d0d8e 0x253c0bf81bb10ca 0xef413a863712be))))) (q (q (q (q (w 0x11c36181b90da6 0xf9c32b801f016e 0x69c363811d0d8a 0x2dc231801e816f) (w 0xea200fc6c7132e 0x13544b740b78722 0x1b0c49c8980823b 0x1afa00fc01f008e)) (q (w 0x7a023c6c70b2a 0x1afa0bfc6d50caa 0x69e00f86cf0b26 0x6e600f840f008d) (w 0x22d428584c70ac5 0x6ee45a850b0a72 0x5fc0d381b9121a 0x157200fc01f008e))) (q (q (w 0x30c0c0404787de 0xb4c1d8417f8056 0x6e61f2884a834f 0xf7a13ac1cf03f9) (w 0x102a160c3090726 0x108c24342c787ce 0xdf610682a685eb 0xeae08981170b3d)) (q (w 0xebe12c82910549 0xed610282070b35 0x202a1e1c3e71455 0x81c0c543c586d2) (w 0x147c50d4407840a 0x23ec0e585408853 0x82c4c240238046 0x10b6140827c8857)))) (q (q (q (w 0x10be1ee80c707ad 0x4fa21cc2990acd 0x8205cc13b0172 0x8605481cb05de) (w 0x10f60f681ef0ad1 0x110e200842313a9 0x50a223c1ed099d 0x22c2231c10f07f6)) (q (w 0x73c43e448d871e 0xd5419184850d0e 0x184c44182bb084a 0xe341c187bf0896) (w 0x257401280270112 0xcfc03980570d4a 0x15fc29787dd05a2 0x9e1fb87b510e2))) (q (q (w 0x237423f87bf03c5 0x137e447869889b3 0x15a2295c1a710e1 0xaea216c579085a) (w 0x21c446687b5083e 0xd743da82bb0706 0x11da297c87106ae 0x19d4244853b83a6)) (q (w 0x16f62bc857f064e 0x14bc43880870675 0xb4c04483388ba3 0x22c41ef87b48baf) (w 0x1a922fac7b5071e 0x21c42eb85f50ba2 0x22419e45d18a5e 0x123435245d785a6))))))) (q (q (q (q (q (w 0x1744185852f0bae 0xe3c1ed88710f6a 0xc2c29785d70d4a 0x12363da88710ba2) (w 0x14be07580ed0d49 0x15e42be857f10e9 0xeb405f83de8ba3 0xea416987b50d4a)) (q (w 0x1ed4438881710e2 0x17ee45883da8beb 0x1ed42fa830b0d4a 0x17d643883a905a6) (w 0x136a2feca47118d 0x15e42be860190b6 0x13e427b87da8c2f 0x15fc23b84db03a2))) (q (q (w 0x114c22885790afa 0xc0445283dc88a3 0xb1435287c10576 0xe0c1c7843305a6) (w 0x114e43887b50bea 0xcdc17e8a110c01 0x21c43da85790afa 0xdec438845310ca)) (q (w 0xe3441986890706 0xaea229c7b50bea 0x9429544f79166 0x13dc15a85fc89f3) (w 0x13de3da838d0706 0x21c447c82f3066d 0x1a3430b843309ee 0x20cc2298687110a)))) (q (q (q (w 0xdec3da838d0d12 0xb142fe44f78bea 0x20cc229861709ee 0xdec1c683830d12) (w 0x10cc3da88710bea 0xaec1918a1688a7 0x11fc16982c50d4a 0xaea27bc87310e2)) (q (w 0x23741918845115e 0x11fc24381eb09ee 0xe3c1c68383084e 0x14ae43987b510e2) (w 0x14ac3da879b10e1 0x1a92229c43308a6 0x136419f802500b2 0xe0c213848709ee))) (q (q (w 0x21cc1eb838f071a 0x1ee226cc7b510e2 0xaec1ad8687041e 0x1a9402b88830fbe) (w 0xcdc19f807309f2 0x123430988710afe 0x1ed41c1838f110a 0x10b227cc43309b2)) (q (w 0x14408385bd0646 0x22141ee867503a6 0x10cc26c838d1066 0x114c1c782d30d4a) (w 0x21c427c82c50576 0x10b644187b50706 0x20cc34485d11109 0x10cc22984d9071a))))) (q (q (q (q (w 0x17d43da842d07aa 0x10b44d58682885b 0x22f4343445390e2 0xbe445788830336) (w 0x9c03987df0576 0x19fc2bf87dd067e 0x1a0c168848d0c26 0x114c1c18871085a)) (q (w 0x5fc2ef40278f6a 0xbf418584250576 0xe0c1d8802710e6 0xb443da8453071a) (w 0x9e438842d0d06 0x10b61d4817f0761 0x11ea229c2fd07ad 0x9d4242448d83a6))) (q (q (w 0x1a9402b83dc84eb 0xec419f802509b3 0x1ed42fa838f09f3 0x11444d8452b90e2) (w 0x1cc4383857d0916 0xe3439c837b0d46 0x9c1fb87b50bea 0x158a228c82f062e)) (q (w 0xdec2bc857d140a 0x1ed42fa838d0e72 0x114439e802707ee 0x13dc44288330dbe) (w 0xaf4168882f084e 0xd5419187370a56 0xaec1c6838f10e2 0xfdc3da85f50706)))) (q (q (q (w 0x136419d4027804e 0xe3c43880270f3e 0x13e2013c7b50bea 0xe3c4388027058a) (w 0xec2013c7b50bea 0xbf415d82c50a5e 0x17d4438830b0706 0x2172013c0270f6a)) (q (w 0xc741ba445183a6 0x13de060818489b3 0x216227cc38d09dd 0x84c4c2452b83c2) (w 0x15fe16883b08a5f 0x15022dec16111b5 0x225c23f45d185d6 0x224415d45f5890e))) (q (w 0x185e168844a8c03 0x121a31bc2cb0575 0x67442c46558612 0xb9c1d8419d833e) (w 0x195e0e98278833f 0x1a3e0f581f500c5 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14499438098204019736582),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,657604719695413264),(15,770094),(16,70427603630808318149271692),(17,136902553567369),(19,1835103),(22,1720455),(35,38690238463189493702164509),(55,9334975834338937225364),(58,1139547061408899277),(65,1012658830855501810954313785354),(91,16309076115),(92,846764701413171340),(93,116560246309013),(120,1906766880250537241395865460023310),(142,1135044011469906035),(146,14631010459),(147,123709286916303),(191,116009685147786),(192,91819019944070),(193,94018043199622),(194,98416089710726),(195,124804368777350),(197,14905419600110310195234),(198,92918531571846),(199,95117554827398),(200,99515601338502),(204,194621209362531),(206,17115838850114959986196219847254360074),(207,15638012054),(208,1324114368224616454),(211,13892763783),(213,126455112851590),(214,139104530219221),(218,136904701190297),(220,37782510954695860020584480),(221,1139547611097473233),(230,70124486732194071539032209),(235,2150183021712667094620374800023562),(237,11544125578),(241,130306356682952),(242,12684976266),(271,1378164161628233746),(274,133052988022930),(277,1121523315976560841),(279,1427417854162581457445396562946634865632149570),(280,133605360902291),(282,15705358563),(289,16712106163),(294,136905573589143),(314,71335294236765365886902286),(319,4501415413990170116127),(329,127558852821199),(345,14794739153262386675778),(351,136905574113449),(352,8966176086145690189971),(353,1468229558448218118),(355,38689205319406831364472861),(365,1094495119531548811),(376,7674750867052342616200),(378,1094503917571096746),(380,127007620407462),(393,1053962723422486732),(400,62871706699349633019265160),(446,4722875425365692899360),(447,16309248153),(448,1139544862318100653),(461,1058460275534053515),(469,123615100291544634567647238),(471,4722929499347882516512),(473,15503868039),(474,117269494144196338226946082),(481,3579091738698311016477),(482,1139543210634641553),(486,34458075464564892649193490),(500,14697455643),(512,1094504467595583690),(513,127558852591785),(514,1085496717980950733),(515,122105197422654854925770786),(526,194620672491619),(527,14698586314),(528,14295441555),(530,16242262243),(531,16242229475),(532,4722884457306845331515),(533,38690238206452975504982033),(534,13288923274),(535,14698496147),(536,15503843475),(540,139104596959389),(541,468430992471277606),(542,16979992749),(545,76171292834334579537576138),(547,1085497266528559277),(552,32342270848831749764554766),(553,120410617798861),(554,1139547610761756872),(555,134705678295247),(561,409845160357371918),(567,9150670557827942711496),(577,9298244509318241714379),(582,36876296263881447094837295),(583,409860003831472150),(584,13429788193594314162220),(596,9298244509318241714380),(614,1103448436743397464),(619,8892389116998885998797),(620,8265082710607321956496),(622,680096872194629658),(623,851250704692936736),(635,98416425255046),(636,133605831172274),(637,139104530219189),(638,4169401061505165950993),(656,1751966233731678310),(658,76171477315286115515269330),(661,16616688737389691836617105506075492358),(662,316950433490470847659435851833),(663,38690238422629056958955537),(664,38690090871222506590363704),(666,136904701657289),(669,36876296268389996135145519),(703,15503843478),(715,14351864145614343323654),(716,338961285132181299076296216168329539706912),(717,14315123789751604543522),(718,14942159955973048975366),(719,15089733908562725388294),(720,15089887040847405711394),(722,3318025),(723,3186967),(724,14499591230488700059682),(725,38689795628729639025369120),(726,14794739135668052885538),(727,14499591248083033849922),(728,1765477032613789798),(729,120410416038027),(730,3186983),(732,3350823),(733,8634116677870720508108),(734,4722659249284238778385),(735,4722803367771655045151),(739,3350845),(740,80273610948638),(741,2028448957264014187361744988487686),(742,1837534626651717734),(743,1622169),(744,136903225057464),(745,14942313105852063088706),(746,15052993570294320398402),(747,114363102011527),(748,9335174031211086119112),(750,1058470171944501387),(751,127008761258150),(756,1035908187906162790),(757,3219811),(758,1089951383434608754),(759,38689795628729638756933664),(761,16175079636),(762,129207784521866),(764,16309198998),(765,14698561683),(766,76171514204273412018962632),(767,1080944184179867760),(768,127007821758614),(769,702641815480746012),(770,1116972981198831736),(771,1053922586415644778),(772,508942495175229478),(773,1090000867430719627),(774,436892596644823057),(778,563003285842886688),(779,127008761307302),(794,684627416971264024),(795,127007821758663),(810,1058470171944542378),(811,4501487472134567903279),(824,1121528813870399695),(839,8744666513181148037259),(842,80273610948666),(844,778304),(846,927821796849270862),(848,981864992377716826),(852,3948026620171965292614),(853,36876591452328371157786706),(855,1139543212648112304),(857,15503999111),(859,127008761307271),(861,1134987379708313724),(947,16309248198),(948,9664602161),(949,1139547611097555113),(950,508960089509019718),(951,126457662546031),(952,113813011112078),(954,16108011631),(955,4058499894839557218321),(956,4722659247634904252433),(957,9150621011629736509529),(958,3468397745861227175958),(959,9150566911255912128534),(960,94017909022854),(961,1058459725644046478),(962,4722875425365424341009),(963,1008859099196284955),(964,1094503917638443206),(965,126457931743432),(966,4722911454161906434073),(967,3579078213603831308302),(968,1035947767907999771),(969,4722897968105123438651),(970,8855473062466563088465),(971,1080943081916342302),(972,4722915986902954598494),(973,129207314825423),(974,9150666051479267770566),(975,13960339591),(976,1121530463741853896),(977,116562259992721),(979,4722875425365424463904),(980,8855139778499468304443),(981,13288808583),(982,15705260155),(983,131956831281259),(984,3468397745861227175950),(985,4612167936026263920666),(987,4058765613815044628494),(989,1008885485730537503),(991,14027399318),(992,8892366588004559020166),(993,139104596893867),(994,1139543212648366288),(995,6235720156976914792584),(996,15033442334),(997,123155503915032),(998,707150362641645626),(999,138553095839802),(1000,15033442362),(1001,1135030260057505857),(1002,123159933100122),(1003,80273610948672),(1004,1008886590141939808),(1006,127007553347786),(1007,120410416455834),(1008,1139543212715278509),(1009,806211407535628314),(1010,508933149326360590),(1011,576493740873744414),(1012,4722929499351238279228),(1013,14315123807345938333762),(1014,139104933011640),(1015,14698070163),(1016,1139543212446843085),(1017,136355683164224),(1018,36875705900513246224801823),(1019,1139547611231699122),(1020,15503376519),(1021,16644055165),(1022,16644055070),(1023,16175079629),(1024,1139547611097473208),(1025,127007553347726),(1026,114363102470286),(1027,139104933011688),(1028,16644055153),(1030,16644833409),(1031,76473745663681217957617864),(1033,936862535235272838),(1034,13825204270),(1035,120410617798795),(1036,131957099716638),(1037,126457662529566),(1038,16912441374),(1039,1134992872366907451),(1040,1035913683047817277),(1041,1089956879381569597),(1042,113257147269167),(1043,13825335360),(1044,136354072559711),(1045,136353267253343),(1048,1089999759597133854),(1050,563014831990120539),(1051,14295416979),(1052,9150670557827942449320),(1053,131957099716711),(1054,126454307012635),(1055,16108044399),(1056,120410281820299),(1057,1139547611030405333),(1060,4501487472134567878682),(1061,3579091739248066830368),(1062,6494024117452704669832),(1063,101716705247376),(1064,120410684883144),(1065,797197610338566158),(1066,4058765613814977445902),(1067,1135043461982617789),(1071,116561924382855),(1072,851250702679736352),(1073,136347495784491),(1074,132505379938511),(1075,316950433490470860304020889629),(1076,129207784136843),(1077,1058466322848465038),(1078,129207784038539),(1079,1139543212648317098),(1083,4722659249284775673885),(1084,139104597450987),(1085,644075223075119146),(1087,4612230989720387518496),(1088,1121528814205984976),(1091,16980476085),(1092,1139543212648186057),(1093,1085481323140268174),(1094,1085497268072218825),(1095,851250702679670816),(1096,15503794326),(1097,16175079631),(1098,1058466323049865370),(1099,15906201738),(1100,139104932765884),(1101,131951059542065),(1102,1080943079768596527),(1103,13893181590),(1104,133605361270938),(1105,127007486197902),(1106,114363102093451),(1107,116562125750471),(1108,1990803),(1109,702630265642000443),(1110,133055538405577),(1111,132505044336841),(1113,1135044011537080521),(1114,132506252378321),(1115,103915929870492),(1116,115462613680263),(1117,4058639506978097152017),(1118,4169459582458442948622),(1119,38690238463185095252992029),(1120,16712097973),(1122,58828167438379),(1123,1135044011537268948),(1124,10403102867),(1125,945841144033525824),(1126,115462748365003),(1127,16912490593),(1128,120410617372811),(1129,4722803380417381130272),(1130,16309248150),(1131,129207314784410),(1132,9335174029561080414408),(1133,4722659249284238802973),(1134,1058466322915647686),(1136,16712106153),(1137,1080979917300957243),(1138,553960348433203222),(1139,698109621436669974),(1140,133056410894537),(1141,355801964828901393),(1142,16980541613),(1143,544971293066723360),(1144,1080987619922919581),(1145,4501537040870950027329),(1146,1098995420422660244),(1147,9039954005207722934360),(1148,563012083009732682),(1149,109413823348873),(1150,1121528813870252208),(1151,810746350761476242),(1152,37782879889577333607358493),(1153,36876296263881448235851818),(1154,1121529913650503881),(1155,3468253615829677219862),(1156,7785453852792479875210),(1157,127007687565462),(1159,133605831123122),(1160,4722915988552020713566),(1161,75263491534315960876269600),(1162,1139539913509396685),(1163,1139539913509298381),(1164,1720499),(1165,33249039131134402605752334),(1166,33249039131134402605867025),(1167,3468343687822224572433),(1168,72544035255679487509848158),(1170,38689205319406831901343773),(1171,15101190349),(1172,132506655146153),(1173,38689205319405182030258208),(1174,38690238350587407987572768),(1175,75264634813603872468910150),(1176,126455716831366),(1177,1139547061408637133),(1178,15906644173),(1179,38690238350587407785787421),(1181,38690238350587407248916509),(1183,132506655146185),(1184,4722929497701635309627),(1185,136905506857170),(1186,4464621033075656900678),(1190,1121530463809020113),(1192,130307229122760),(1195,139104932954325),(1196,8892393620597372199057),(1197,114363102478471),(1199,1139544310682984601),(1200,136904701657257),(1201,132506990485703),(1202,1094498968963268755),(1203,134704336044232),(1204,136905574195431),(1205,76473708761179823231574216),(1206,5534572712950625951770),(1207,1135044011537342665),(1208,33249408066022474269712398),(1209,1094505016680145096),(1210,1103511116020621519),(1212,136905506963637),(1213,139104933011692),(1214,833236304170287136),(1215,129207314825421),(1216,15101231311),(1217,6789163015433339715729),(1218,4722929468561154244640),(1220,62870046267194771252543623),(1221,9298276039463033012434),(1222,9298280542513911357651),(1223,16712007833),(1225,9187573055373639852232),(1226,1121529914053189863),(1228,9335174029561348849864),(1231,16712106135),(1232,14630510638),(1233,8707921672962785788108),(1234,136904768807138),(1235,139104530301141),(1236,15101173963),(1237,15503868111),(1238,436866758121570326),(1239,8892375593004521857169),(1240,4353940565334864707654),(1241,3357573150837261385745),(1243,36876185524866361928048666),(1244,16711852213),(1245,139104060022941),(1246,954878033860821137),(1249,4722897970854775021662),(1250,1012672734756945604285477224482),(1251,4722911454162711740441),(1252,1053962173532463305),(1254,1139544862251368652),(1255,1121529914053157077),(1256,133606166667471),(1257,9335174029561348923596),(1260,134156727500883),(1261,1121528814004502732),(1262,16309248202),(1263,133605764063437),(1265,1720473),(1268,355801414938869777),(1270,1058470171004977307),(1271,1085495067505270953),(1272,133055538389193),(1275,14094377127),(1276,132506990485680),(1277,139104932921525),(1278,139102516830396),(1279,1622039),(1280,4722659247634971303953),(1281,139103992914077),(1283,76473450479738995181469900),(1284,1892487),(1285,1139541013624946888),(1288,76171514199766512648708300),(1289,833236304170188832),(1290,936862535503929483),(1291,1058470171206344843),(1294,139104664518837),(1295,1139547061408858324),(1296,16308682899),(1297,139103993151661),(1298,9335151512113102061741),(1302,1139539912569716924),(1304,133055538430150),(1306,7785075489943191248970),(1307,14698127507),(1310,136905372786914),(1311,16712007849),(1312,16711999657),(1316,16980582581),(1317,9335137998015416770772)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2387273,get4 s2387273 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2387273 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d4a348c20d03f9 0x1b9c31386cf08a2 0xb26164888a88a3 0x1112351c9fd07b5) (w 0x15f435546a588b2 0x15cc3c645798af2 0x1b1e23284c88d7b 0x1b26240831f090d)) (q (w 0x184a365c5851281 0x1872366c07b010a 0x1b3e366867b00ee 0x51236ac5910bdd) (w 0x56c30d4707810a 0x19723b9c6f30cee 0x1e9636d867b021a 0x1b9c343810d0ccd))) (q (q (w 0x1ee624b84808f6b 0x19da3dec5930ebd 0x17b23edc6ef010a 0x1a52405c00b000e) (w 0x2046006800b000e 0x34003800b0b91 0x2c00687d6905b 0x108c225482f800e)) (q (w 0x211621184449067 0x144a423c49b0901 0xd4438c45138ad2 0x249436e43518692) (w 0xef432048598cb2 0xf9c32c485b8e5a 0x124c265485d8dbe 0xe1e1c382ba90e3)))) (q (q (q (w 0x19fa439c4f113b1 0xaea43ac1690826 0xf7243ec36706da 0x221618788838242) (w 0xca445c3e50ab9 0xdd2009c2e30026 0x85c41640338572 0x138c21342e3842a)) (q (w 0x22c601f80fc89c7 0x21e222bc45710c9 0x19d2461c493143a 0x132a46fc6850aa6) (w 0x12842b4490d88b2 0x248c0f689f89247 0x288c34249238942 0x19d426c81fd03a6))) (q (q (w 0x82c367867b097e 0x249649186770c26 0x158c28587fd0b79 0x19d41058925116a) (w 0x19dc14d86530c26 0x25c2492c4a10ad2 0x2494339493987f2 0x158c22b8838924b)) (q (w 0x64c492835508aa 0x1284491856903da 0x16540b182c688af 0xf6c02f8122924b) (w 0x18c4210893d87ae 0xe7c345840d077a 0x249433e84550ac6 0x19fc15d81630b2a))))) (q (q (q (q (w 0x115c1b88369004e 0x15a414d86530cee 0x115e25083411246 0x20b2491c467147d) (w 0x251e49189259492 0xaea4a4c6cf03f9 0x1416c494b86de 0x6e24a7c3951462)) (q (w 0x13aa0dcc3ff004e 0x254e23e82438486 0x255627584230f41 0x52442688750c25) (w 0x72c0e281db130a 0x1004242846d0326 0x164c339820d0cea 0x19fa426c6870cee))) (q (q (w 0xc7433e840f1116 0x1a1c2c9884d0606 0x19d42a486770512 0x13fc280868d0576) (w 0x19f2426c95509e2 0x694416487587ca 0x222e21184e90a06 0x11124aac9611059)) (q (w 0x222e445882d08c2 0x110c0f589291059 0x25762118401090e 0x7d40f9813d0ca5) (w 0x151c24484ab117e 0x88c2e445478d1a 0x25c616b85c8917f 0x17224bbc0610446)))) (q (q (q (w 0x13bc4c3c2d70722 0x25de211806112ee 0xe244b880c10759 0xb2c15d890f061e) (w 0x30621189770d92 0x20b43dc85470ce9 0x160c21186c90902 0x12aa4b8c68b0d1a)) (q (w 0xe8c4b881931252 0xe140d684e90a12 0x30433e831100be 0x120436482cb0576) (w 0x306168842312ee 0x6b4274850912b9 0xc4621182b9070a 0xa3c10681630fcd))) (q (q (w 0x24d4329867f0cee 0x13ac11f8241027a 0x162c34686730442 0x19da147c68b0d0e) (w 0x72c05186cd0d22 0x20b40d28445038a 0xc8c24c8687051e 0x12fc18882bb092a)) (q (w 0x17402986730cea 0x7ac168867b10da 0x30424381cf0802 0x282c4c5428f8846) (w 0x100421189870622 0x28a147c28f0182 0x8040fd86cf0406 0x21b40298673097e)))))) (q (q (q (q (q (w 0x30424381cf0cf6 0x66c16882e905ca 0x17d4211828f0bbe 0x222a060c4230182) (w 0x304211840103d6 0x103c3b6867e851f 0x2204343867b057a 0xa3c179831d063e)) (q (w 0x140416882bb0d92 0xa3e21180c10a06 0x13bc14782cf117d 0x90a147c423130e) (w 0x90e060828f0846 0x7642408953090d 0xa3e21180c10486 0x117c2ef82450a81))) (q (q (w 0x1b2414785010576 0x8844b0882d03b2 0x91621180c10486 0x91448786c90c6d) (w 0x103c013428f8846 0xa3c0ec8954859f 0x90c12284eb0a06 0xaea060c4230182)) (q (w 0x110a121c49508b6 0x141c1218471056a 0x884275890f0a06 0x1840ec8401105a) (w 0x1e24211844b037e 0xa3e44b82458182 0xc46122819703b5 0x146422f84591099)))) (q (q (q (w 0xc44147839f09ca 0x1722221c0c10f12 0x1b3606485098352 0x914366844309d5) (w 0x304211844b0aae 0x112c11185088887 0x7a414785688a13 0x142427784430d1a)) (q (w 0x6fc188882d048a 0x3043c484230896 0x126c27d882c848b 0x3043c4844b037e) (w 0xa3e21182450902 0x28c30986cf1179 0x66c284886d061a 0x91424380c10896))) (q (q (w 0x13ac33984b30846 0xadc17582ef0a32 0x1e2422581bf08e2 0x7bc0cb86870182) (w 0xa3c36484ab03ea 0xc4621182450902 0x19d4284805f0a8d 0x13a41c483a10cfa)) (q (w 0x117c15d8501121e 0x1e2434385850622 0x121c36484810182 0xa3c3468423048a) (w 0x20b4110890e851f 0x6fc14787b90486 0x120406087890896 0x4a2060c423048a))))) (q (q (q (q (w 0x9441d8424380be 0xa3e184833a848b 0xc4646787d30de5 0x11c2221c29b0ad5) (w 0xef4318450985d6 0x139406482248a8f 0xae41bb40c9846e 0xdec2774237856e)) (q (w 0xea4173878a89cb 0x19ce093833a8ad7 0x1b361af83710d9d 0x243c3b6c3851231) (w 0x1ee606086888f13 0x1eec30981690cfd 0x10e628384388f77 0x1eca3e9c3230909))) (q (q (w 0x144415d47b3821a 0x1ede25c87b68a23 0x1f9e1438163054d 0x4a3b9c7bb0ee5) (w 0x16244c240138366 0x1eee1b489ae8367 0x1b1a426c00d11fd 0x160c3f4435b86b6)) (q (w 0x1fa61fc89008d8f 0xeba3d8c3fb0f61 0xfd436a43af8b06 0x16ae2c885aa8b07) (w 0x14ba29dc5530a75 0x16142ac452f8b26 0x1b562c289848ab3 0x102a445c58d138d)))) (q (q (q (w 0x5e40ce489787e6 0x22f62c6840c833b 0x14ea2d5c3f50b55 0xfcc1e1453b8972) (w 0x10ae2c4842a8787 0x24ea45fc4b71205 0x16544c248cf8b0e 0x222e0b3888a91ff)) (q (w 0x1e9a480c51f1385 0x16542cc47a78b26 0x243c28c84ea8b33 0xc00281228a33) (w 0x24ee43e84109207 0xf724a2c4af1289 0xb641d849538612 0x11142ef847092ab))) (q (q (w 0x25761a3832e88e3 0x120423f806103b5 0x18841a5871092e3 0x120436484aa92ef) (w 0x2c0068604930b 0xbbc0214987800e 0x1284289838085df 0x2c00681868a27)) (q (w 0x340c04991800e 0x266e1cf8516932f 0xb22d6c5ad0b89 0x4242cf45c5871a) (w 0x3742cf41098216 0x26be1bd89e2933b 0x18c24dac2d70891 0x83c30949bf81d2))))))) (q (q (q (q (q (q (w 0xf3c439855c9383 0x3060608684879f 0x9a44c848738d12 0xe7c01649c384ca) (w 0xfec31845178a2e 0x1c30349c78c82 0x60a4e5c00d0016 0x1a724eac00d000e)) (q (w 0x275e006800b000e 0x1d224ecc4670a81 0x197a4f0c4bd0972 0x50c3d889e5821a) (w 0x74c25c847893cf 0xbdc39044798aa6 0x154c13e49eb8e22 0x279608d89e493e7))) (q (q (w 0x27d62a7854b0dc9 0x1f62502c0d90759 0x2836005800d000e 0x446088811b0ca5) (w 0x283e1fc83fb0cf5 0x17a250cc10f0cb1 0x286e005800d000e 0x1eda405c00d1015)) (q (w 0x56c3d84a1d80ee 0xd8c2684a2780ee 0x28ae1c683da9453 0xeb2198c3fd0661) (w 0x8341514a2f89ee 0x97c0aa87a69467 0x28ce1408a329473 0x28ee188850d1019)))) (q (q (q (w 0x512521c0850e21 0x11642a04a4580ee 0x8ae11582ba948f 0x227644e87690df5) (w 0x293625f84b90e2d 0x293e2c9858f0eb9 0x29405081c30435 0xa0c12c82a28387)) (q (w 0x1dc0a14a518ade 0x1cc3d84a538236 0x295e1f585d294ab 0x1752148c2911389) (w 0x24aa1f5c3ed07d6 0xfb452b492b8772 0x7f400b81a0938b 0x177c15d401783f6))) (q (q (w 0x166c2da801694af 0x16d612a82a28b37 0x10ba52cc2550f4d 0xc2c0bf4a5b8612) (w 0x2976184895a82ff 0x1572293c5270549 0xcea293c5270aea 0x165a2aec0870616)) (q (w 0x80c0d94a5f822e 0xa242c482a494c3 0x125417f848494c7 0x299e0a4841494cb) (w 0xb9e23782e70991 0x21c21fbc3f70ef9 0x5b42094a6988ba 0x29b62c982a894d7))))) (q (q (q (q (w 0x1f9a537c4ff11c1 0xdc420b47e78b2a 0x29c627f8566882f 0x6ca539c4bd0b01) (w 0x16244be4a75841a 0x122429d497d8512 0x29de22f85408a77 0x16fa52fc11314bd)) (q (w 0x21410045bf8b2a 0x29ee24f82ba94f3 0x121a53ec50b10c9 0x1f42ce4a7f87aa) (w 0x14142b34a818102 0x124c2674a838576 0x108c2828a56950b 0x2a1e282898094af))) (q (q (w 0x15241f2811b079d 0x2a261f286c6879f 0x2a2e18485dd0be9 0xf3a544c2891511) (w 0xf3e2a4811b0fc6 0x16be2d785e3077d 0x178e0f381ef0909 0x1f8e2ca828906f9)) (q (w 0x133c26884a313b5 0xda61b4894a93b7 0x2cc1e6494b93b6 0x123a059c27d04f2) (w 0x1ac052427981b2 0x2a3625e8428879b 0x159611e82390ac9 0x13ea547c40508a9)))) (q (q (q (w 0xdbc4464a918846 0x2a4e0f48568911b 0x134252bc49914ad 0x15a254ac45b06de) (w 0x14342b34a978936 0x29de1358a769533 0xaea54dc0850f61 0x88c4b2446988d2)) (q (w 0x2a761b0840e92cb 0x104a54fc8431301 0x13cc3364aa182e2 0x20ec3a44aa38cd2) (w 0x16b414b47af8f5e 0x20ee029813c8b5b 0x2a962a285430ea9 0x2432553c3170575))) (q (q (w 0x512554c1f303da 0x2aae33b801f0fb6 0x12b625b84ad0e31 0xd4430e83470c4d) (w 0x12fc25e871486a3 0x2abe383871c955b 0xd8c233821709a1 0x2ace2c186ee9563)) (q (w 0x14f24eac00b13a9 0x40255ac50d04da 0x402137c03d04de 0x128426740d581aa) (w 0x22ee10588ba956f 0x2ae625f84b30e31 0x275c38a821714d1 0x12fc52684bd1572)))))) (q (q (q (q (q (w 0x225e1f2889694d3 0x2aee31683e50c3d 0x17da43ac8750d19 0x236c32e45f78b2e) (w 0x2afe2a4872e957b 0x197a560c0770f61 0x7dc3d848db91b6 0x46c14481b304fa)) (q (w 0x6cc38f41f78aaa 0x1f6c3d886f09587 0x7ea562c6d70cee 0x8541e64ac78362) (w 0x102c18c83d0879b 0x1ac09d431987c6 0xc002812887a3 0x2b260368136800b))) (q (q (w 0x1b9a1e8c29b07a1 0x2e412149419282 0x34409b40b9864e 0x2b3606780fa9597) (w 0x1a72567c20b1439 0x2afa568c121023e 0x218c3ab4abf8aaa 0x2b4e22e84d090c7)) (q (w 0x260a56ac51b0e35 0x33c07f498384ce 0x2b6654d871c95af 0xdf256dc0650141) (w 0x2e409d4add8b26 0x9b4281853c8173 0x1c5c245871884db 0x1c006860295bf)))) (q (q (q (w 0xa6440846038016 0x14743414ae18536 0x342ff4ae38d16 0x4da572c00b000e) (w 0x24420f8c29f03e2 0x54432d4ae7897a 0x9fe0e9827e95d3 0x2752575c54f0dad)) (q (w 0x2bbe0e28aed83ce 0x27d437485530ea9 0x2bce2a5875895e3 0x294e33d8a530c39) (w 0x2bd636d85530e2d 0x1b8c37385310dd5 0x1bac2a987568a63 0x27064e0868695ef))) (q (q (w 0x1d9433587b30d15 0x152437247b38dd6 0x26c04a832695f3 0x154c2a286ec812b) (w 0x1b6c3db87168137 0x1b9c0e9875295f7 0x18643db862495fb 0x1b6c042867495ff)) (q (w 0x2c0e3db86749603 0x1a22582c51f0e91 0x2afc3e74b078a9e 0x1b7255fc5810f9f) (w 0x19f2584c65908c6 0x1d8a585c6750aaa 0x1ba2586c54f0a92 0x2c3e58686ed0a86))))) (q (q (q (q (w 0x1ba2588c30f0319 0x18ea2a6c54d0aaa 0x1caa0abc15d02ae 0x2c4e2a686dd0a9e) (w 0x2c560ae81670c61 0x2c5e32085550c71 0x1a8258cc299105d 0x2c6e006800b000e)) (q (w 0x1ca258ec7a50281 0xef43754b1f9536 0xbd40f584009643 0x2c8659086389647) (w 0x2c9632e83ef0e3d 0x3d20fac1f50145 0x26c57c40318062 0x2be618485f481eb))) (q (q (w 0x2c9e36d848f0e1d 0x2c9a594c84d0fed 0x1c1c58e4b278e0e 0x25c62498970963b) (w 0x2a965528af30ec5 0x26e04d80f50eb1 0x3d637185530e91 0x1eda473c8e707bd)) (q (w 0x216a579c077041e 0x112a42dcb2107ee 0x46c397444b874e 0xc7c2674b2b8dda) (w 0x16ee2dd87dd165b 0x1baa034c0690279 0x1862597c6e30a3a 0x50403b861f0236)))) (q (q (q (w 0x3b40c34b31828a 0x14743a64b3381d6 0x1ecc3ab4b358a36 0x2cde28f87608f67) (w 0x18aa59cc12107b1 0x2cf63148b3b8a36 0x2cfe38d83490c51 0x294e36d8a530e1d)) (q (w 0x2d0637387b10e51 0x26ac474817f0fb9 0xb44149879d0a12 0x2144ae417f88e2) (w 0x2cd459b874e8a13 0x1c7259bc5810f3b 0x147c3a54ad595aa 0x1c5428f871a9687))) (q (q (w 0x26ac1cf8a30968b 0x1c4cb4b4785a2 0x27842c049978016 0x1b6c2aa870e9693) (w 0x238e47186e69697 0x1454252839f0625 0x1b725a6c5670ad2 0x2824302485d90ba)) (q (w 0x2d464888682969f 0x16025a9c11f0c09 0x10d41974b55961e 0x83c25e858103fe) (w 0xbe01781aa96af 0x241e483848f0cbd 0x2d660d281c50889 0x1b9a5adc183090d)))))))) (q (q (q (q (q (q (q (w 0x1b1a5aec61909fa 0x14743ab4b5f87de 0x294176804296c3 0x72c1774b63813e) (w 0xfe61fc86a885df 0x24aa354c551117d 0x65c28943f587ea 0x195e2a986568a27)) (q (w 0x22ea45fc16b0825 0x56452248bb897e 0x9fe2a8827e9257 0x7f2299c58d0a65) (w 0xff43834551897e 0x149e2b78526948b 0xf3a078c15301e1 0x16341fa43cf87e6))) (q (q (w 0xfd628289cc87e7 0x118a4a5c2151295 0x161c1e74b6582a2 0xce15b8032879f) (w 0x18620f5c1eb13a9 0x18e25b3c6290a9e 0x18e25b4c64d0a9e 0x187a324c6490aa6)) (q (w 0x13ba5b5c6190aaa 0x12ec38c4b6d8186 0x188a3b7c76f0e96 0x1b8a5b7c0790976) (w 0x27fa5b8c6e5096a 0x147436549ff857a 0x15fc0df817e96e7 0x23aa0bfc2930c2e)))) (q (q (q (w 0x27045814293820e 0x2c0e36789c18d0a 0x29125bac7bf06ed 0x7a5bbc3ad01b2) (w 0x12dc38a4b799692 0x1b8c2aa872496f7 0x2c1e583867496fb 0x2dfe408854f1015)) (q (w 0x2e0636f854f0e71 0x1d6c5c1c54f0dcd 0x1d842a786ea970b 0x1b7c2a98734970f) (w 0x4444f2867c9713 0xe3418788e69717 0x26160c1898491cf 0x1e9a5c6c0eb0fdd))) (q (q (w 0x17fc31a8b8f84be 0x97c31a4b918fae 0x2c5433b4b938fae 0x1940ba415782ae) (w 0x6aa58ac0a70146 0x1dd45aa41bd837a 0x14ce12f8532972b 0x222a5cbc39307b5)) (q (w 0x1e745ca4b998512 0xf5c02f8b90972b 0x2afc1c688a907b6 0x2afe00f8775172a) (w 0x1d4437b8b990c8d 0x55c55f8b2f0a3a 0x2e4614486e8957f 0x1bdc3808b730dad))))) (q (q (q (q (w 0x14743f1875096e7 0x1f8e5b98581165e 0x2dcc3f1815d16a1 0xdfc3e747e3803e) (w 0x2afc5ca87750fc6 0x2afe48886f68fc7 0x1d2c28e87751281 0x191a3f1c7e30ebe)) (q (w 0x1f7c15d4941971e 0x155448847df858a 0x2e3e3ba86f716e7 0x17be2f785b30ddd) (w 0x1e9c12f8b171221 0x1df42f786f0972b 0x1b5c31d8677077a 0x1df439245ef81b2))) (q (q (w 0x1df65ca86e30d06 0x18c42d987070c7d 0x1df406c87a704be 0x36400f87750bde) (w 0x1c1e18783dc8bdf 0x1df648885530df2 0x1bc22f7c0e90bdd 0x1dd437b86d716e6)) (q (w 0x25045ca801e96e7 0x21c1cd4941803e 0xd041a38b4b0737 0x23cc5b587ad081a) (w 0x11fa5cac51d09fa 0xb144a284191416 0x282e3d682bd061a 0xe1450585091695)))) (q (q (q (w 0xaf44888b131616 0x70a284c3ad0762 0x5ac0328a0b87a2 0x1c541a08795010e) (w 0xf0c331840d068e 0x160429487a69733 0x1c942aa8b991737 0x2dcc4a085090dc6)) (q (w 0x1f8c2f7801f0eea 0x1f6c4ae86ee9733 0xec41c182bd0fbe 0x1c1c57847df875a) (w 0x257648883ad071a 0xc2c5cec5830e29 0x153c5cd4b9f87ba 0x2e7c1d6838d0e9a))) (q (q (w 0x2e643ef895d0dc6 0x17be00f87750bde 0xd741ab8acb0575 0x1f7e03280871416) (w 0x2dcc0ae8b0b16a1 0x1df436b495d8eea 0x1df64ae87750dee 0xf7418788df1221)) (q (w 0x25743be815d0d06 0x1fba2f7c7750bde 0x1df61de863b01d2 0x153c37c82c10df9) (w 0x1df455989110aa6 0x147436b87930de2 0x2c6409c477d8fae 0x4d23f7c03d07a2)))))) (q (q (q (q (q (w 0x99c006806b0536 0x3343f780fb04c6 0x19dc07081510cb6 0x1df40a481570ee6) (w 0x1f8c1ff86f70fae 0x1a8209ac5ef0eea 0x3ea3bec6950aaa 0x236a07dc0cd02d6)) (q (w 0x6f407d88590aaa 0x1df411180e104a6 0x3ee5898b6b162e 0x18fc5b482c10c91) (w 0xc244e542c19726 0x63c0c883dd0aa6 0x38434a869d031a 0x6140c0825281c3))) (q (q (w 0x109c57c8af08fdf 0x13bc44a823490b3 0x236e42c82230726 0x1b6c2a788d50e35) (w 0xb0407087ef11b6 0x95412f834701f6 0x8343d384fd081a 0x1df2070c01f1222)) (q (w 0x2dfa07dcb131152 0x63c0c880e911aa 0x3ec5c68635031a 0x38648880e1077a) (w 0x3ee47988a91669 0x153c3928b970e99 0x1b8c2f480fb0aaa 0x4d42f7877501c2)))) (q (q (q (w 0x4e414c800c81c3 0x3ee066803d07a2 0x2d445858231160d 0x58c0ae85c90ca6) (w 0x1dd42f7813501c2 0xd1c1cd86ee81c3 0x13f430d840d0682 0xef41bf863a826b)) (q (w 0x1bc437c86fd026a 0x2afc2aa85530a9e 0x133427641358dae 0xb0605f88c88463) (w 0x1bc209ac1350fae 0x54432d8121171e 0x1dd409a86d70cee 0xdfe574867682a3))) (q (q (w 0x1e4c37844cd823e 0x4d40a887d7099a 0x1dd437b86d70a3a 0xaec0f78094826b) (w 0xb1405280a10386 0x1e5438a816b0672 0x10344af8341068e 0x198c4a08581166a)) (q (w 0x14402f87250786 0x38409a891100ae 0x2cd20a8c7e30eea 0x5441eb88f3071a) (w 0x1dd4070813500be 0x4d400f87751736 0x3a4284415181c2 0x2df45ca83bd162e))))) (q (q (q (q (w 0x97c0a086308387 0xf0e06c80e90f4e 0x18742a9828f0c49 0x6f405144cd96ba) (w 0x139c12941bd9262 0x1c5c38d848707ae 0xcec36d85530a9e 0xd1c1e184cd037a)) (q (w 0x13f420682550682 0x14402f81070f4e 0x15c0a881c300ba 0x1f8c3ba801f026a) (w 0x239c32441bd81c2 0x364074863116d2 0x109c2438af08787 0xef41e183ad071a))) (q (q (w 0x1740a881c3037a 0x4d400f877500be 0x17a20a8c7e301c2 0x3843ba89110582) (w 0xb043be41bd82a2 0x2fc47285c88387 0x21621e1c10701b2 0x2af436d42318462)) (q (w 0x48c06280c70462 0x8c408f87ee8463 0x103412a83470786 0x2e72118c20d0f4e) (w 0x17a407a80c70f36 0x18d207ac01f0462 0x17b2118c0bf01d2 0x31c1c686950a9e)))) (q (q (q (w 0x3d41de8231075a 0x4d40a881bd0386 0x1dd45a840f581c2 0x38409a80f502ba) (w 0x2c2c090865282a3 0x172408f8652837b 0x5740a881bd1616 0x38409a80f502c6)) (q (w 0x3d60b587de81c3 0x154c39487070ea5 0x1b9c3ba89110aaa 0x1d2a09ac0e10e96) (w 0x238c1eb41519242 0x54437385550e52 0x4d6070813500be 0x153c3948b970eb5))) (q (q (w 0x17fc37389110aaa 0xf5c23e856882a3 0x94c0d58193053a 0x141c14388ef04aa) (w 0x47c27784ed0cce 0x153c39487530eb6 0x31c48885550aa6 0x17fc0a880c5017e)) (q (w 0x1bec3ba87e3026a 0x4d6070874b0dce 0x1bec09a815d0d0d 0x216c31840e181c2) (w 0x13b209ac0d901d2 0x130c1544151870a 0x155437841bd881a 0x259457841c38dae))))))) (q (q (q (q (q (q (w 0x153c36d43c3846a 0x6f60de85808987 0xdfc0b1815d0ca5 0x1bbc0ae867a82c7) (w 0x13363df82d886ff 0x139e37b815d0d05 0x1be437889b70ddd 0x1f5c0ae85c88a13)) (q (w 0x19260ae81c28bdf 0x1e4e37385550e51 0x1d723caca750ec9 0x218c13e47998f32) (w 0x1b4c10687e68fbf 0x34c09e47e38dd6 0x2874315806501ea 0x8d43ab81ad09f6))) (q (q (w 0x1bfc3ae86d3041a 0x3d6375879d0012 0x2a0a3f7cac10c55 0x1fbc04387710f06) (w 0x19ac3ce80f5061a 0x1e6454d871d0fc6 0x1b4c37f86eb0f2a 0x1a2c447875d0e9e)) (q (w 0x1d74369820d0e5a 0x154207ac0e10dfe 0x1c74431868b010a 0x3d4450830b061e) (w 0x8343a787990f3a 0x38437f875d0da6 0x1bfc25788f281eb 0x1e54454879c8f2b)))) (q (q (q (w 0x1d3c3ae80f50c0a 0x13744b640f581c2 0x1f8e2aa86ea8f33 0x1f8c396870715ed) (w 0x1f8e3f1872c8e0f 0x18143f18b97170d 0x3d607a80e10e0e 0x41c39687990d15)) (q (w 0x1e52383c0e101ea 0x3843ae874f0f3a 0x22943b889bc8f2b 0x1ddc54d862b0e3a) (w 0x12bc3698863041a 0x1bac02b805f0e9e 0x1e5411a81ad0d16 0x1cb438383e50eca))) (q (q (w 0x3843ae86ff01ea 0xe14502877e8f33 0x12143b884990576 0x2b6402e805700be) (w 0x1b4c345872d0dd6 0xf943b287950f32 0x1bfc07a872d0e0e 0xdf43ae470781c2)) (q (w 0x484369866b050e 0x38437f86eb0e0e 0xb04302470781ea 0x1c1e07a80e10e0e) (w 0xe341d680d911cd 0xdf4369477f8d16 0x47c33582870dfe 0x1554396877f0c0a))))) (q (q (q (q (w 0x1c1c3758af7170e 0x38437f875d01ea 0x1c1e0ae868a81eb 0x38607086ff01ea) (w 0x3d61ca82b712a9 0x1dfe37b84b50df1 0x181a3cac0611429 0x2de23ccc5e9096a)) (q (w 0x3d41d647ef8f3a 0x124c0fb875081eb 0x1c54186847f0d06 0x12f425f86f70dc6) (w 0x109c00f87ef166e 0x25ac15d485981c2 0xf94144852690b7 0x21944e4885a911f))) (q (q (w 0x2b8c54d871511b7 0x223c3a881ad11c7 0x2de4597851d0dee 0x8d442c80e1003e) (w 0x1bdc447875091cb 0x1b8a473cb2f0a3a 0x23ce00f8b2f14e6 0x12f437b81f70d05)) (q (w 0x2486479801f106a 0x248400f8a730ea1 0x21e447b87c49243 0x1e5245ec8bd0682) (w 0xb6418684850f82 0xeb41d8838512c6 0x124c45e83bd026a 0x216447280e11242)))) (q (q (q (w 0x22f63e0885a826b 0x25c427088890752 0x21e433185051406 0x258c45e43e787ce) (w 0x3a41d683b1070a 0x124c1f384090ef6 0x147437b888f0ea2 0x21641ff88f3026a)) (q (w 0x262a09ac0e111ca 0x223c47186bb0722 0x2cbc28e86f70f12 0x38411a87ef16f2) (w 0x144a1f3c01f026a 0x1dee4b8886f03d2 0x1b8c3a68a890ea1 0x7c2c084bd0dee))) (q (q (w 0xf9c213879d0ef6 0x21bc28c485981c2 0x61c0c18191030a 0xf9c42c88a90323) (w 0x216a09ac13501c2 0x1c021f3c2b906aa 0x2b9c3924859925a 0x4d609a888f803e)) (q (w 0x1eb445ec4930ad1 0x72412948e58f9e 0x124c4388839037e 0x212e42581c28393) (w 0x3a412989310391 0x25c458b84e30393 0xa9414d825504be 0xa04425885d10f2)))))) (q (q (q (q (q (w 0x15540e183ff11ca 0xffe07087cf0f5a 0xec41c287c105cd 0xffc59080e9075a) (w 0x15343e787ad0926 0xb9e09a80e10aaa 0xffe43781e912e1 0x2c5c27182550391)) (q (w 0xffc4458879054a 0x1eb437888e50502 0x4d417380e10f9e 0x1bdc35586f8826b) (w 0xb9e57385e88393 0x138e36b8a8d0df9 0xf741c7830f05cd 0x4d400f87ef07b6))) (q (q (w 0x1fbe1a4861885cf 0xb9e09a8a2b05cd 0xb9a425cb7b0e91 0x1dec578485d961e) (w 0x217421382e701c2 0xb9c515813485cf 0x2176432833685cf 0x1e7400f8aa51691)) (q (w 0x1c041f7865a91cb 0x109c43482e687df 0x12f400f48f391ca 0x2d5442c81b90ea2) (w 0x6e6587888f0f3a 0x8c41d680c70251 0xb9c47981b9077a 0x1a741848b5a8373)))) (q (q (q (w 0x109c2f489110976 0xfbc4334859961e 0x1b5c37e87010cb6 0xa540234867961e) (w 0x12ec3cd865c808f 0x2a8a023c0470cc6 0x11e5878047126e 0x1d4425d879b0e3d)) (q (w 0x47c5aa8867008e 0x109c4348859018e 0xeb40c18a7e808f 0x11c1de8231171a) (w 0xb9c47281b910d2 0x1c5a023c79d084e 0x6e642584b50976 0x2cda118c9e1003d))) (q (q (w 0xa72118c23115e2 0x1dec118484b8472 0x11e0708427008e 0x239c118c7ad16f1) (w 0x2cbc28e88e290b3 0x38442c81ad0462 0x1eb4447801f046a 0x31c2774231808e)) (q (w 0x23440c240c5818a 0x8c4062838d09f2 0x3161738047046a 0x2c0404285490e3d) (w 0x17c4ee4231903a 0x31407082e70322 0xb9c1608135008e 0x3163248b0a808f))))) (q (q (q (q (w 0x139c25e851d0b02 0xb061b1839a826b 0x4d600f8135008d 0x11c00f84e309cd) (w 0x1a24214867485cf 0x139c25e82e702ba 0x4d45158047003e 0x48408f85ee85cf)) (q (w 0x11c09a816305ce 0x4d61b1855c808f 0x1e743a78a730da5 0xb9e0238b87008e) (w 0x9fc1e9821d09c9 0xcec11a875705e6 0x18ac38e83630582 0x1e3c5608a9b00e6))) (q (q (w 0x57407086eb0236 0xb9c36986ff0d16 0x11c30287e30e5a 0xc2c06c8aae89c7) (w 0x138c36988a111aa 0x1bfc345815d05ce 0xb9a271c0470c0a 0x9a173c4e31152)) (q (w 0x24d42b444e3953e 0x9c2f982bb0bfa 0x1394098890289cb 0xec41c182cd0826) (w 0x9c07683ad0b8a 0xf72002c0051412 0xe0c16682bb1352 0x9c07683ad0762)))) (q (q (q (w 0xff43874005800a 0xb4c272ca0f0cfa 0x14076855d8762 0x192612f8778800b) (w 0x21ac2fa82d5084d 0x159a369c0030612 0x3b40d348598262 0xb3443e8376834f)) (q (w 0xc4c1d8840f0706 0x24d450f4377804e 0x9c0d383770572 0x162e280ed000a) (w 0xb41d8838310bd 0x1a0c1fe871486ef 0x1b6c297871e90bf 0x1a641fe845115fe))) (q (q (w 0x21f458186cf113a 0x9c209840f0292 0x69c1bb88150572 0x1c62002c0ed000a) (w 0xdda228c68707fa 0x1401380ed0ffe 0xe344bf8376800b 0x235c18189ec8fff)) (q (w 0x143ff842706ee 0x178c0ed400581da 0x121bbc4cf090a 0xfec34140059412) (w 0xfec34647ff8e4a 0x142ae48678e5e 0x93c277400581da 0xe341d6838d0abb))))))))) (q (q (q (q (q (q (q (q (w 0x17241fe869c90d7 0x1a341fe871e911f 0x234618783d69143 0x21ac11a88a9030e) (w 0x1a82435c005071a 0x1a1a471c5c907f6 0x187a472c72907f6 0x1c9c36286dd15e6)) (q (w 0x49c19b46c587f6 0x546282815091cf 0x2602479c05b0679 0x13942ae8027070a) (w 0xe9c473455d90d6 0x20a2473c027070a 0x49c10685010f1a 0x1a644d084ed0292))) (q (q (w 0x239c1278413081e 0x15cc2ae8235061a 0x3ac47184e5004e 0x3a44e388e5000a) (w 0x1b144e0455d90d6 0x1b72362c9a111ca 0x21c36248e787f6 0xaec180833b00e6)) (q (w 0x1445488e3070a 0xeb4435855d113e 0x157445488e3142e 0x49a362c00510d6) (w 0x25cc01348f78bf2 0xc343ca8485075a 0x22a447186c5046a 0x157447b889f000a)))) (q (q (q (w 0x13ba2aec02710d6 0x1392362c2230722 0xeb22aec86b0aba 0x249c1c3c89f070e) (w 0x238c01384e501d6 0xe0c46683d690d7 0x2336013840f024e 0x238e5c68005111e)) (q (w 0x240e39383fb0d09 0x21ae471800510d5 0xf741c180570ce5 0x19ce013830b102e) (w 0x129c0cb81f31699 0x24cc1898383143e 0x1a2253c027081e 0x34c00581210536))) (q (q (w 0x244fd8a3f02e6 0xf74090817280d3 0x1a41758999060a 0x210c207841310fa) (w 0x19cc01380e9094e 0xec2034c55d10d6 0x19cc034840f099a 0x1a64358005004e)) (q (w 0x1c6a253c30507ad 0x20c420d84cd87fa 0xff438b467391f2 0x133434448178d0a) (w 0xf5c1bd8578899b 0x205c279867305e6 0xe0c3c544cd899a 0x20ac45985fd0af3))))) (q (q (q (q (w 0x217c013840f099a 0x157403488a108a2 0x109c2ee4069919a 0x21ac034830f0aba) (w 0xeb414089fc80d3 0x1af44e380e9054e 0xd8409386990ed2 0x15cc209840f0292)) (q (w 0x20a401384e511ca 0xfec32944cd80d2 0x271c14a816d0cbe 0x1a643b486bd054e) (w 0x103c20983610292 0x20a427280270ae6 0x1a447284cd10ce 0x1cac1fd8688899b))) (q (q (w 0x1134125854087f7 0xeb41d482bd1362 0x1e8427185fd073e 0x15f4481841b099a) (w 0x13944f888e50ffe 0xfee2ae806907f6 0xa041d680c90acd 0x66c15380e904a6)) (q (w 0x1af421d8255138e 0x1a643b4844f0f4e 0x210c20988290292 0x1a3c15e84ab1342) (w 0xcfc1b08353024e 0x285c436886908fe 0x139447283fb061a 0x15cc43580690ffe)))) (q (q (q (w 0x1a62ae8427004e 0xfee0348893004d 0x94a21dc8e70ce9 0x15e445a40bb8176) (w 0xb3c1b583fb09ca 0x185a034c02700d2 0xb44218842d030e 0x10b619e805b07f7)) (q (w 0xff636d83fd0ce9 0x1122218c4a70625 0x112622d82cb048a 0x2e3444788d10625) (w 0xd9427282bb0706 0x14013835f06d6 0x1b3c3db444d859e 0x205c218838310fa))) (q (q (w 0x113e10684e5004e 0x5cc49a80e916e9 0x174090887d090a 0xc3c1eb83dd0706) (w 0x9c5c6888f089e 0x114400284e5059e 0x20541fe8699089a 0x1a62002c0270826)) (q (w 0x10ec3b481490daa 0x233447288670826 0xb3c0028361089a 0x233400243fd804e) (w 0x159c3b484de8877 0x23942098b470292 0x113403485730876 0xff4167800506c2)))))) (q (q (q (q (q (w 0x274409343fd804e 0x9c167800500d2 0xfd4093400587fa 0x2612013c35f06a6) (w 0x1d9a034c187031e 0xe143c5418f8c6e 0xea21a9c9cf059f 0x2f406943f585ca)) (q (w 0x34e0028580817b 0xff625684b10ea5 0xec221dc1d30aa1 0x241a014c029004a) (w 0x53c308444d800a 0x14bc33b444f82b2 0x116e00287f488a3 0x129e38e851d0e29))) (q (q (w 0x1c42266c8ff0ced 0x57437c437f86fe 0x57437844df8e6a 0x1bbc0b4861c89c7) (w 0x138c33e44e58e22 0x137e26f868489c7 0x14be33e814f0cbd 0x196c31d814b0ced)) (q (w 0x15460aa862e8297 0x10222aec0050d95 0x5742d54573800a 0x16060e988ba8afb) (w 0x133a281c50312d1 0x12dc37c463794c2 0x14b42df465f8dde 0x1c82204c0050812)))) (q (q (q (w 0x28d41d644e389c6 0x16fe2338b1a8a5b 0x19ce37f851d0ded 0xff625683fd0e2d) (w 0x12b62c285890df5 0x1a3e29c843f09d1 0x102a34cc0291311 0x53c2a8440b800a)) (q (w 0x1af628e874a8aa3 0x1b2e38783470e51 0x19fa3b4c1cf0eed 0x19aa3fac7211536) (w 0x1ffe41082870a3a 0x1c723a4cb610e91 0x1bc240ac6ef0b1e 0x1bea40bc72d0b1e))) (q (q (w 0x7a404c809149e 0x1eaa410c0051536 0x53c33f47ab859a 0x58e0b186f30cc2) (w 0x20a638884b70e69 0x1d720a0c0050281 0x38c07e46bd8d7a 0x9e41d8482b819a)) (q (w 0x20c606c814084f3 0x217e0028aad003d 0x1bea22dc55508b5 0x1aa2433c5910b2a) (w 0x1ea437d46a983a6 0x1d942c787008f53 0x57c32947fb8ff6 0x52e0a585510c62))))) (q (q (q (q (w 0x1546367889d03f9 0x19b6336814f0e01 0x21ae39785890de1 0x2472048c12d0121) (w 0x140a1412d800a 0x85410b88108287 0x22861318ad6911f 0x19d2296c0050a59)) (q (w 0x22ce36b86df02ba 0x1c7c38b8adf08ed 0x41c0a1447787fa 0x12b43de8700919b) (w 0x1ef60ac88ea895b 0x247a468c0850285 0x58430948e3800a 0x1c1c39d41618ca6))) (q (q (w 0x14b617b852c8e0f 0x14c2472c9911651 0x113c0b04531965e 0x516002814482c3) (w 0x51a206c0050819 0x141e94147800a 0xcb6002832c87a7 0xcaa197c005065d)) (q (w 0x1427e432b800a 0x13f60028598889f 0x10a22ccc005119d 0x1400f4429800a) (w 0x233e0028900803f 0xb1a473c00513cd 0x1455542c7800a 0xc66002831891f3)))) (q (q (q (w 0x3c247fc0051255 0x1448840f1800a 0x240e0028a529203 0x246a483c00516ad) (w 0x145984911800a 0x24760028b1c9237 0x11a48fc005164d 0x142844047800a)) (q (w 0x38600280e08a13 0x2e6a0dec0050379 0x141734921800a 0x1d8c2c486fc800b) (w 0x159c11c880a85cf 0xaec28588e10a7a 0x142c2b1849f0942 0x6ee0dd840e924f))) (q (q (w 0xb9a495c10d0285 0xadc49342e78376 0x1c7c2c486ee924f 0x125c2f184ce925b) (w 0x1a342c486768bc7 0xadc44983529263 0x186a173c2e70be6 0x16243ac435382a6)) (q (w 0x24de06c81449267 0x2c224a0c5890c59 0xbcc196495591ce 0x28624afc3d712bb) (w 0x5124b5c141091e 0xa41fd496d80ee 0x25c64ff832e87f7 0x17524b9c065026d))))))) (q (q (q (q (q (q (w 0x10324bfc3b70776 0x27dc22249858ade 0x8545008628888b 0x109424b890d0406) (w 0x9ac405864d088a 0x263437e8255047a 0x15bc2a089691246 0x1284440444588b2)) (q (w 0x248c285880b116a 0x116422289fb12d2 0x103c49388b4888b 0x1e43d886e8924f) (w 0x104c39581490d12 0x1e2c38d86290706 0x25bc1af8371116a 0xeb2222c445124e))) (q (q (w 0x111420748319062 0x6540e580d4888b 0x14f42a0846d073e 0x9ac004889f075a) (w 0xa40b9808b01d2 0x5ca06ac445153a 0xec4043889f81d2 0x35606a82d107f6)) (q (w 0xcf4074836102e5 0x35606a82d10afe 0x1e841cf889f0759 0x3542228359024e) (w 0x50206ac40f06c2 0x26cc37443fb820e 0xccc2f68b390e56 0xeb41d480d901d6)))) (q (q (q (w 0x210c287839f0a2e 0x19341ac81270f42 0x11140b7862902da 0xd6448989aa86b3) (w 0x18a4109840f024e 0x52406a816f0dfa 0x1a24222875b0ade 0x1cc0a240d58826)) (q (w 0x145e1be801e86b3 0x7f244fc1490825 0x167c15e8331009a 0x36406e80db0762) (w 0x136042857b028a 0x8dc22080bb0201 0x5c42a083b10082 0x193453b80e904d6))) (q (q (w 0x1c6c358870d009a 0x11143ad820d01aa 0x282421985230b9a 0x104c344889f1482) (w 0x784153404d881e 0x95c12d85a1002e 0x19342dc820d0552 0x227c209804d02da)) (q (w 0x15bc35887430b9a 0x11143ad85230af6 0x13637e801f0866 0xe7c483887d0c51) (w 0x1504207856b0682 0x1d6c2ba856f0a7a 0x214026874d088a 0x16d434480d50e36))))) (q (q (q (q (w 0x11143ad856f041a 0x2ee00f82810dfa 0x17f415d83230ad1 0x15ac1cf840f0ba2) (w 0x354222853d0a82 0x238a05dc0bb009a 0xdb43df862901b2 0x21f43c2862883c3)) (q (w 0x7843c587a1073e 0x9ac3268155081e 0x13437e80bb04aa 0x15bc34480d50e36) (w 0x1932026c4450eb6 0x1a240ac87610c92 0x13437e8b3d0da2 0x16f433440bb8ade))) (q (q (w 0x1b4410580bb02da 0x13437e8b3d0dd2 0xcf205dc4130ade 0x25c40a240d5810e) (w 0x55415441e18af6 0x2a84326825f0d12 0x1d842b786fd0176 0x208c1524237809a)) (q (w 0x1d6c1b8841502de 0x55412f8237041a 0x2ec3688aa10c9a 0x1343b086fd0d12) (w 0x200c38d404d8ade 0xaea05dc073010a 0xeb41ee8383063e 0x1ec408380d90e56)))) (q (q (q (w 0x1a243748143028a 0x23ec0fa880a846f 0xe7c29e826504d6 0x20da0fac3ad0762) (w 0x83437e444581d6 0x28c03581748b6b 0x1d36042801e8ba3 0x50c00d80ad01bd)) (q (w 0x11b206fc14503fe 0xe7c1d0853f04de 0x18a438d82c50576 0xc5c06f8077010a) (w 0x169c29082b30866 0xeb41d885e10bca 0x3bc13580e9077e 0x5742bd870d0e86))) (q (q (w 0x13439c86890dfa 0x50206fc5230982 0x165c52f826f81b6 0xe7c15d83170fd6) (w 0xec416286e90f42 0x1c343a183ad0afe 0x1ce437e815d0d62 0x1f4040864d009a)) (q (w 0x148634480850e36 0x1c6c24785b30e55 0x3640a08107010a 0x13439c86fd02ba) (w 0x148407585ed0dd2 0x21438d81a70982 0x3cc15445218d12 0x37c3268521028a)))))) (q (q (q (q (q (w 0x1a242b786fd02ba 0x1d8206fc04d0e72 0x15d42bd80df1242 0x1a242b786fd02ba) (w 0xaa206fc04d0e72 0x1bf40ae87610a52 0x1ce4290c6890ade 0x2a9c1594529809a)) (q (w 0xeb423285e5073e 0x3a42a083bf0a7a 0x3be29180ef04d6 0x150429e846512cd) (w 0x1bf40ae83171426 0xeb402687390ade 0xefe042832e8567 0x1d8c28681dd1015))) (q (q (w 0x96c148853d0b42 0xaa4153825504ae 0xa462b786b10e86 0x32629e80c904a5) (w 0x57415982910ba9 0x248c39c86890dfa 0x1d6c29480ef0c9a 0x1d0c386804d01be)) (q (w 0xaec287880a8523 0xcec58a8301042a 0x1cc042871b06c6 0x5740a282b38d12) (w 0x13439c86890dfa 0x1504232853d1246 0x14fc47f86288a7f 0x17b4125854105de)))) (q (q (q (w 0xa4406c80ed01d6 0x14a407786890dfa 0x1d0c38680df0eb6 0xd0c1f1840a81bf) (w 0x3b407585ec81df 0xc605580308523 0x167a055c19f08d9 0x29843b1419f81b6)) (q (w 0x10341dd80de88db 0x1d6c15d85b5072e 0x574344435786ae 0x1bf402687390a53) (w 0x169e1328a468a7f 0x2d61cc80b50b95 0xd041b1835d06ad 0x14fc02687390ade))) (q (q (w 0x21438d80e90c9a 0x37a1abc6890da2 0x13439c83bb076e 0xc454040df8da2) (w 0x1ba2018c0810b4a 0x96c018818b050a 0xaa41538141045a 0x15bc358870d0e86)) (q (w 0x14fc06c86d10dfa 0x3a432680df011e 0x37c4c2834f0d12 0x14fc02687390b6a) (w 0xc636880e90c9a 0x27c402182b3133d 0xc43ad81351562 0x3b4148804d0f3a))))) (q (q (q (q (w 0x1b44042871b01d2 0x1b441ab80bb0d12 0x14fc06c81450d12 0x25b431440318d12) (w 0x36429f86890062 0x6c429540318da2 0x7f4056804b0036 0x8b40a2814303fe)) (q (w 0xc7c0fa82ba8087 0xcec19e84cf058a 0xc42bf879d1562 0x82c31483630406) (w 0x242a040c6fd0da2 0x261439c408f871e 0xa0c37440bb809a 0xfac2b941b18dfa))) (q (q (w 0x297c2ce810b0b5a 0x168452280ad0ade 0x80413886e88217 0x101c1da810b0036) (w 0x1c343a182a50362 0x2142bd856f0d62 0x13439c80bb068a 0x291437e8205040e)) (q (w 0x149a085c71b0da2 0x2a5453d41b187d6 0x2cd40d88763099e 0x13439c870d0e86) (w 0x297c37441f58dfa 0xe5c0fa826101ba 0x16842d485d30b86 0x1c343a18407076a)))) (q (q (q (w 0x81410382030d62 0x7d637e82a10da2 0xec4116c02f0191 0x23f42a084670ad6) (w 0x9540fa82590ec2 0xc437e8a450216 0xd143688b3f0682 0x1ce405d871b0686)) (q (w 0x133a085c203009a 0x119410181f5846e 0x202c4dc82ba846f 0x119c23284a1093e) (w 0x214085814284c3 0xa9a085c71b0da2 0x1d0c021c2a90086 0x15ec2b786b10e1a))) (q (q (w 0xa4636880850dfa 0x2b400d804b0b3d 0x29140a181ff03fa 0xa4438d404b810a) (w 0x15bc2b9410b8216 0x15fa148c04d0e72 0xa86344810b0062 0x1e742b482610a81)) (q (w 0x1d8c0d986e884c3 0x95414082a104c2 0x1bf42b782a9054e 0xa86250844684c3) (w 0x27ec21289611015 0x220422c84930942 0x1d8c54285ba8567 0x1ce4047872b07ca)))))))) (q (q (q (q (q (q (q (w 0xd5e2f68031009a 0xd5c3ce823709a1 0x18a403980870112 0x984101820b0102) (w 0x2ec1a0810b0522 0x2ee34486d10dfa 0x204039833503e9 0x9ac32680df0406)) (q (w 0x1e7449181ab0192 0xec41d682c505a2 0x20605d8031034e 0x1342085c5d1014d) (w 0x42c01482d908ca 0x994135880b0046 0xec41d6802f0192 0x1e744918031009a))) (q (q (w 0x1b4410586290406 0xeb2011c0810dfa 0x9ac017c3b1045a 0x248c01180df0c9a) (w 0x8e05d80310f3a 0xeb429082b31319 0x37e018804d0e72 0xe0c39583e50a59)) (q (w 0x128c24b82bb0eaa 0xeb402687390aea 0x2e440d841f58062 0x1d0c40582270b42) (w 0x13439c86b10e1a 0x7d426741b18dfa 0xec416580810e36 0x8c01880df0406)))) (q (q (q (w 0x99c0e641f58176 0x1caa0e6c1a508ba 0xaec37483831536 0x6c43b184cf093e) (w 0x81c040871b0d12 0xb2c1d683b9040a 0x19340e680310762 0x1ce447e8761077a)) (q (w 0x1b441058629009a 0x2ec06f82030dfa 0x2adc3b141b18046 0x37c10181b103ea) (w 0x782011c0bb0046 0x2ee34486d1010a 0x8c040871b0682 0x20628589688047))) (q (q (w 0x37e44081ef11f9 0x10320d8c4971219 0x2b1c2cd41e19242 0x81e2bf871a83eb) (w 0x13439c83470175 0xc410380230eb6 0x3240df80aa8177 0x29640dfc3ad0a82)) (q (w 0x1d6c01886d10dfa 0x8e05d879d0046 0x10a018c26b037d 0x14a401140bb810a) (w 0x8e02687390dfa 0x34a026c4b301a5 0x46c0a341bf897e 0x81e29486fc828f))))) (q (q (q (q (w 0x1a2204cc099027d 0x89e31486fd02b2 0x1a22116c08715b5 0x1ce445f8669029e) (w 0x81e11386fd040e 0x1a22113c5930099 0x1bf4103864d02aa 0x8de4428b12840f)) (q (w 0x18ea130c0850661 0x117442d426782a6 0xad415c836509ae 0xace2348a4a8523) (w 0x7a198c11b0dad 0x17dc248435791a2 0xe6649986f886bb 0x24c21dac9410c35))) (q (q (w 0x15c417b832d00f2 0x24b41b883b50682 0x25bc3c5838310d6 0x22d41af82e709aa) (w 0xee63fd8311095a 0x25341dc89a30731 0x109c3c58383073e 0x1fec17384d512de)) (q (w 0x12b445a835f06ca 0x238c49843658622 0xd944c683ad01b2 0x1fec17384d50292) (w 0xd7c4968371076a 0xc442098311095a 0x2832173c311081e 0x19fa188c82f0b2a)))) (q (q (q (w 0xd963108735143a 0x186c37c8a1d0ced 0x80c3e883650b2a 0xc440f3886f003e) (w 0x14f423384271476 0x20043f68541148e 0x224c406436585ce 0x14e451d83108733)) (q (w 0xb9c1ad84650942 0x127c2b28310876b 0x224c0e083b50576 0x28941cc836505ce) (w 0xaec24f84c90a6e 0xb9c44981c1076a 0xd961cc836510ca 0x1344267846514f5))) (q (q (w 0xb9c1cc886506ca 0x1cdc2c986f286cb 0xd944c083b590ce 0x142c4cf857e86cb) (w 0xee617388091086 0x8e418884a10ac5 0x142c29e88e11126 0xb9c1b283b90732)) (q (w 0xee444c8398888f 0xd961b2844705ce 0xe66375858f0dad 0xee639985950ded) (w 0x111e39a85950df1 0xc42234c46713dd 0x124617382a10472 0x15a444382a10621)))))) (q (q (q (q (q (w 0x164c41744a385ce 0x135e11c84ad95ca 0x14861738a230ace 0x1bf2293c4690a81) (w 0x1242294c7390b2a 0x1ff2248c80d08d2 0x164c36b452b8f62 0x164c32d45378dce)) (q (w 0x164c394453f8cce 0x164c33b45658de2 0x124429e459b8d0e 0x12841888a3b0ace) (w 0x20341da8ab10946 0x12461738365081e 0xd941b183610769 0x165438843658922))) (q (q (w 0xd72248c3650dde 0x1aaa0e8c1d503a2 0x158c223837b09e2 0x15bc2b6840507ae) (w 0x14a41ba832309b2 0xed41b280330bb2 0x23aa0eac80d05ce 0x164c38c435d8292)) (q (w 0x104a223c3650dde 0x2384290452982de 0x52441845218a7a 0x15be08783b50826) (w 0x5ca290c5211011 0x142c417887d036a 0xb9c51185210a1a 0xed4209840f1012)))) (q (q (q (w 0x21f44f4861a836b 0x148608783b5081e 0x14241e982f30369 0x210c1e083650ada) (w 0x43c2b7837b0a42 0x4ae40482e70256 0x14fc0b7835d0c35 0xcc41da84130256)) (q (w 0x6d603c832c8257 0xd042b8887d0c36 0xd761da840f05e6 0x23b429e88e109ad) (w 0x20241ae850b0d46 0xb9c095856507ba 0x21f4475861a86bb 0x103c2b283d70706))) (q (q (w 0xed409584130292 0xeb226bc35d020e 0x135c02f83d51196 0x166c095856506ba) (w 0x23ac08d85368257 0x159420981490b36 0xed409585930c4e 0x8e424d84ac86bb)) (q (w 0xb9c2b385631332 0x142c29e88e11012 0xb9c1b6836710fa 0xd741da840f1012) (w 0xa4e14983dc86bb 0x166c149807912b9 0x104c0a483410ae2 0x103c43e862706ba))))) (q (q (q (q (w 0x4ae0958593076a 0x23b4149c84b0a79 0x4ac478850b0ace 0xed4404836505ce) (w 0x127c24983128257 0xee40ea84d286bb 0x15a455481ed084e 0x203440382b50f76)) (q (w 0x22d4440436d85ce 0x5242318816876b 0x20343fe80790826 0x134e1c1895e895b) (w 0x103c2f98341095a 0x186c32d8079095b 0x5c40b687fd0ae2 0x135e406812b0826))) (q (q (w 0x5b433585710959 0x135c2c7862b00f2 0x2034095841302e2 0x52429541718ffa) (w 0xe6640684130732 0x12b6315858f0c35 0xf6c1ae81310ad1 0x1e41cc88170706)) (q (w 0x17cc1b88173095a 0x1ff41b28171081e 0xb9c095880d0826 0x6ec3a687c882e3) (w 0xd760b8812b05ce 0x5c409584650995 0x12841b682ba8733 0x27ec29c83110a16)))) (q (q (q (w 0x4ac0b8892305ce 0x12b62498a8e86db 0x7b41e281d50945 0x127c2b488870622) (w 0xe0c40782bb084e 0xdb422c856b0772 0x5c4095892306ca 0x7b41cc41d585ce)) (q (w 0x27ec18884a10ad2 0x4ac49181d508ca 0x26ea0eac2e702e2 0x554379436d8942) (w 0x1f243e5839982ae 0xb9c0dd81d48773 0x10920ddc1710256 0x119c40389610ed6))) (q (q (w 0x5c4491812a83ab 0xdb455a83108947 0xb9c44f81630772 0xc4625181710256) (w 0xc441ae87b10fa1 0xee60dd87d50f92 0x15c420783410659 0xbdc1dc835d09af)) (q (w 0x1a1423186648a13 0x17cc28588790886 0xd7417384a10a12 0x4ac0b883b90622) (w 0x118e4ab85f28623 0x124c26389fb1395 0x135a263c40f08c6 0xee418884c705ee))))))) (q (q (q (q (q (w 0x4ac0b8835d0946 0x2041da431185ce 0x159c11c880086bb 0x4ac1dc81710a1a) (w 0x128423143b585ce 0xee418883b51636 0x4ac0b881bb0946 0x118c173412b85ce)) (q (w 0x111c1b288150922 0x17cc285894d0256 0x12441b28815081e 0x4ae173812b088e) (w 0x187427287790d85 0x275c250894b06ba 0x754040812b0dde 0x291c12a89690a1a))) (q (q (w 0x264424f822a82e3 0x5c443280df1102 0x25a404081d50a1a 0x6ee09580d282e3) (w 0x8ae2a581d58a3e 0x272c4058a1b0f32 0x1434006800b000e 0x150429c84a108d2)) (q (w 0xb9e40387c50992 0x202c2a5851f01a5 0x272c50d87990fee 0x340058007109a) (w 0x4ac25084931322 0x202a188c2e708ce 0x264442687f70456 0x286c43787990c0e)))) (q (q (q (w 0x34005800713aa 0x8ae17384671322 0x8aa173c0770285 0x8ae52483110fc2) (w 0xf6a188c35b08a9 0x5c4115435b87f6 0x11344b586dc8457 0xd544a6831086cb)) (q (w 0x268a115c22b14fa 0xe02188c47f063a 0x18fc32e815f10c2 0x14f412a826b0886) (w 0x248c52489d70942 0xe0655686c282bf 0x1b6c1dac54f01a5 0x13fc5a2871b0702))) (q (q (w 0x4ac0b886ef02be 0x161438f415f8456 0xe061b184ce82e3 0xe601c80e50f8d) (w 0x4da1dcc0730285 0x12f406943fb819a 0x111e095840c8887 0x113614485490abd)) (q (w 0x6d2231c1430d0d 0x1c641a883fd05ee 0x512234c6270ea6 0x3b42ff449182aa) (w 0x14bc37844a381d6 0x135e25c81ba898f 0x1396394811b0dcd 0x14260c984a11071))))) (q (q (q (q (w 0xa3e589828f15e1 0x6ea221c12b0885 0x7a424045218046 0x13400f452b8ad2) (w 0x11ba297c12b0046 0x258c0af877b087e 0x135c3aa84930f8a 0x1d8c1b18329067a)) (q (w 0x14bc3ad801f03ee 0x8c10386890dd2 0x1ba4344820714aa 0x28a43e2846c8a6f) (w 0x2be446e8427087e 0x4d41b186e9040e 0x11b426b875488db 0x8c00f85370e56))) (q (q (w 0x7a29bc52f0eb6 0x8e011875509ae 0x1d8c29fc2811179 0x7c105842b054e) (w 0x8c09586e9040e 0x14bc3ad85370c52 0x109c25683108047 0x2a143578493121a)) (q (w 0x7c25f8520895b 0x8e37e80230e36 0x1486432897510f1 0x1484147895b0f01) (w 0xc2424286fd08da 0x2c3c57884931626 0x15dc0fe428f8046 0x11b413982a688db)))) (q (q (q (w 0x1b44236c56d010a 0x1ba434482070a5f 0x2a14101828f0e36 0x1bf40118af1161e) (w 0x257c04286d08a6f 0x12b443c8a1f073e 0x12b61a0871b0926 0x1ba410382030a5d)) (q (w 0x1c6c37e8023160e 0x2c342bb84ad051e 0x2bc45898b070dd2 0xa3e29b828f0046) (w 0x1b44236c20d08d9 0x81c37484ad8e36 0x1d6c37e8023160e 0xc242ee452f851e))) (q (q (w 0x2c4c545852e8a6f 0xdf2297c02315e2 0x1b4c0c388851046 0x10bc083814300e6) (w 0x81c18486d107ba 0x2bc45898b070ada 0xa3c3ad86fd0046 0xa3c3ad84ad0a5e)) (w 0x8c1038b070dfa 0x238dd2 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14499438098204019736582),(2,9150620973145621790817),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,657604719695413264),(9,1188999232510689289),(11,88860106484765013867577384),(15,46),(16,70427603630808318149271692),(17,1982578),(19,9335147004664445804751),(20,1171591),(22,1720455),(23,1121522763401855126),(24,1121528264046878870),(25,1008923428546789520),(28,761196308224704647),(33,174242850776866923983668606799832529756174),(35,9150620962150102802529),(37,8295777898580896110860182363570207),(38,576527830432489519),(52,9298240006262598221958),(55,9334975834338937225364),(58,1139547061408899277),(64,1139547611097522389),(65,1012658830855501810954313785354),(71,1040451924338589843),(72,198088844175441529287697637390),(74,8707786551777073176713),(76,63173310847861194681909393),(77,16913350779),(85,1080992019109970070),(89,2474736252199820223822533220450344),(90,16617236416925606785221221818539524102),(91,16309076115),(92,584373592674637362994024259724),(93,174242850776899110727548675399889912594463),(94,954879131560116373),(96,133606165790750),(98,119855022612513),(100,1121512318041374870),(105,70376932425838),(106,936862535235281035),(111,1121528813870252205),(112,9150666050923337351265),(119,4722803382066581446688),(120,26901551181667118887346190),(122,73148498570856949995421830),(125,626446022704158281875865084041),(132,123615100178952994481725446),(133,554660008236503444125805297800),(136,85768014356507),(142,1135044011469906035),(146,14631010459),(147,123709286916303),(149,129),(150,4058720588815631900689),(154,1085487920612253835),(160,17594266632214),(161,17594266632206),(162,17594266599438),(163,409860003764289550),(165,10470228001),(168,139104530112690),(171,10201341985),(175,139104932995150),(176,85771571175457),(177,15033663521),(184,1135020364452995150),(191,9150675063626660593871),(192,91819019944070),(193,94018043199622),(194,98416089710726),(195,124804368777350),(197,14905419600110310195234),(198,92918531571846),(199,1094501717742616780),(200,74962367019223544285446278),(204,194621209362531),(206,2089335797133173826439968242941962),(207,1012654900665982928595003195398),(208,1324114368224616454),(211,1695879),(213,126455112851590),(214,139104530219221),(216,9187564045425672847533),(217,562985691509030944),(218,4058644027621966602257),(220,128658297176175),(221,8188248174),(222,2596450522304480526742089292513312),(223,576527830432210991),(225,14630740032),(228,579425456121722852350888656960),(230,8892371071810292359313),(232,168798665395774055638519414805783537401862),(234,67077927714919),(235,2150183021712667094620374800023562),(237,11544125578),(240,21270122686145945190439363693699784736),(241,130306356682952),(242,12684976266),(245,130304208887976),(248,76169300315717404611264660),(250,18278953995427402691493735433433858082),(251,37782289463144991374442527),(271,1378164161628233746),(274,133052988022930),(275,549504033309073455),(277,1139547611097325646),(278,62871780292669494613074056),(279,1427417854162581457445396562946634865632149570),(280,1135020364049801231),(282,15705358563),(283,1090000312977154171),(289,119860391796882),(290,1622183),(294,136905573589143),(304,4058639521273291857951),(307,684582329947250705),(310,136905506594969),(311,144132232251121683),(314,71335294236765365886902286),(316,891762757958107167),(319,3948013091778883608607),(328,76473708761182573151494313),(329,1121530460318826652),(336,1139543210836074669),(345,76473450479738445022986409),(351,136905574113449),(352,1085496716705276043),(353,1468229558448218118),(355,4722803382066648186909),(356,1085481323139809415),(359,1094501167584100552),(365,1094495119531548811),(369,1085466478122246174),(371,211686776753045521),(375,128103306305670),(376,7674750867052342616200),(378,1094503917571096746),(380,127007620407462),(392,8707921672962785812686),(393,1053962723422486732),(396,38690127670121315522838554),(400,62871706699349633019265160),(405,495439944778072134),(406,495439944778072078),(407,495439944778039310),(408,50032074285083),(424,1080977169931051089),(425,648553532928286745),(427,43432857034778),(428,78617229123606),(429,986403769262792726),(430,9335174030111239102689),(434,981870482821472278),(436,132505379938449),(438,139104395567261),(443,8892393622246639878282),(446,4722875425365692899360),(447,123159127375905),(448,1085497266461343889),(451,113813144912019),(460,1008889881629548569),(461,1058460275534078091),(469,123615100291544634567647238),(471,563016478237302816),(473,15503868039),(474,576525631207882811),(476,78617229123610),(479,4058644027621698297887),(481,1053968771339935867),(482,1139543210634641553),(486,72845455256526777952116878),(487,73446855664506345412321311),(488,9334831712004035788945),(489,549489187821797402),(499,76473708761179823164465352),(500,14697455643),(501,123315045737123898500644930),(503,1134992874514653248),(505,544988886527975456),(506,14094573769),(507,3579078210303484485654),(508,481935193277063238),(509,5903665253401217884300),(510,131957100494959),(511,1139543212648317117),(512,1094504467595583690),(513,127558852591785),(514,1085496717980950733),(515,122105197422654854925770786),(516,21270183535853053596022753182343233567),(517,576514084792041504),(518,576514084523606048),(523,132506251952273),(526,194620672491619),(527,14698586314),(528,14295441555),(530,16242262243),(531,16242229475),(532,576523981604839483),(533,4611978784841914384401),(534,8523332624589384106118),(535,14698496147),(536,1053962723422486667),(540,139104529850525),(541,3947959048583220944910),(542,16979992749),(545,67078128984111),(546,1745043),(547,53332220182560),(548,16175128777),(549,1040455772897853591),(550,4722929492202868973627),(551,508960090112655377),(552,4612194957623021518865),(553,120410617798861),(554,1139547610761756872),(555,1139543210903052318),(557,414381199000559647),(561,1080925485367771150),(564,594281948618137126052138016799),(566,304567404733485990960005644319),(567,9150670557827942711496),(568,9150666051479267508390),(571,623994323983012571395736059946),(572,486447588594638895),(577,9298244509318241714379),(582,36876296263881447094837295),(583,409860003831472150),(584,292751019887214606),(593,131951529902192),(595,1117019165250478158),(596,9298244509318241714380),(609,113257952993358),(611,119857237147681),(614,4612122900030057349150),(617,8080633231483922407438),(619,67078129016879),(620,8265082710607321956496),(622,680096872194629658),(623,128657893703713),(625,123159932780577),(626,1080983764852793371),(627,126450683093025),(635,98416425255046),(636,133605831172274),(637,139104530219189),(638,5050916748228279694518374927654944),(641,1121529914053157045),(644,9335169526511208628397),(648,1139545409590984885),(649,9335169527061702738093),(651,576522879072960544),(652,9298276039463032750258),(656,9335137998014544224463),(658,76171477315286115515269330),(659,1121528813937361065),(660,15100780689),(661,1139540463869247661),(662,5534572720097451532367),(664,74962256289160680241053752),(665,36574359997414816984080409),(666,136904701657289),(667,1058470171944542347),(669,1067411942136045615),(671,139104396075069),(675,684613670324084766),(678,16241352795),(680,8855364976076042657834),(684,4612235521361185701980),(686,563014832191553595),(697,576514084792107040),(700,1035948325114331336),(702,4169401060405050613791),(703,15503843478),(704,3947959051882494025745),(705,508960090113040416),(715,14351864145614343323654),(716,563003285104230429),(718,14942159955973048975366),(720,15089887040847405711394),(723,136905372786869),(725,508960090381475872),(727,297135835857880420980431011864),(728,1765477032613789798),(729,120410416038027),(732,3350823),(734,4722659249284238778385),(735,75264524651112766155096154),(738,16309248135),(739,3350845),(740,80273610948638),(742,1837534626651717734),(743,1622169),(746,15052993570294320398402),(747,114363102011527),(751,127008761258150),(753,1085496716772851885),(756,1035908187906162790),(757,3219811),(759,657601420891791393),(761,16175079636),(762,129207784521866),(764,16309198998),(765,14698561683),(766,76171514204273412018962632),(767,1080944184179867760),(768,127007821758614),(769,810742502202245148),(770,1116972981198831736),(771,1053922586415644778),(772,508942495175229478),(773,1090000867430719627),(774,436892596644823057),(778,563003285842886688),(779,127008761307302),(794,684627416971264024),(795,72846488431801645016768544),(804,38690090632493787752112145),(810,1058470171944542378),(811,481918149437308975),(815,128656685785152),(822,1134992876326101023),(824,1121528813870399695),(825,136354877857856),(839,9187577560622601748679),(840,4169459592354651783182),(842,80273610948666),(844,7674566194725924208775),(846,927821796849270862),(848,981864992377716826),(850,1121528813870399654),(852,3948044634570407501871),(855,1139543212648112304),(857,15503999111),(859,127008761307271),(861,1134987379708313724),(862,1117024664419229808),(866,16309305491),(867,563016481593065532),(868,129207784546474),(869,8855419053355559501905),(870,1085491219280551951),(871,113259361722383),(874,4612194960923368488992),(899,1117015860943790113),(932,1117021365884346474),(934,5301854223),(947,16309248198),(948,6309281895559110844433),(950,16309199027),(951,131956832059503),(952,113813011112078),(953,15033565217),(954,16108011631),(955,4058499894839557218321),(956,4722659247634904252433),(957,9335169527061703123170),(958,981864992377716859),(959,128658296397888),(961,1058459725644046478),(963,1008859099196284955),(964,16309305557),(965,126457931743432),(966,4722911454161906434073),(967,3579078213603831308302),(968,1035947767907999771),(969,131956026073200),(970,114363102224523),(971,1080943081916342302),(973,129207314825423),(974,136355684073591),(975,13960339591),(976,1121530463741853896),(977,116562259992721),(978,113260167282715),(979,508942495779250208),(980,1080949679992578107),(981,13490135175),(982,15705260155),(983,131957100691567),(984,409860003831472142),(985,9298276034510532313135),(986,131951865233435),(987,481917598943272974),(988,129208119345182),(990,355820106770759697),(992,8892366588004559020166),(993,139104596893867),(994,1139543212648366288),(998,707150362641645626),(999,16913219707),(1001,1058460825156141226),(1003,80273610948672),(1004,1008886590141939808),(1005,113253993013263),(1006,127007553347786),(1007,74962034441838634165821466),(1009,136354072584312),(1010,508933149326360590),(1011,436884901942657053),(1012,4612167953620597465117),(1013,14315123807345938333762),(1014,139104933011640),(1015,648571678091763770),(1016,1139543212446843085),(1017,136355683164224),(1018,67707889111224370044723232),(1019,1139547611231699122),(1020,15503376519),(1023,74961887021007882399752251),(1026,114363102470286),(1027,139104933011688),(1032,98967590600762),(1033,936862535235272838),(1036,131957099716638),(1037,126457662529566),(1038,16912441374),(1039,1134992872366907451),(1040,409871000759697439),(1042,113257147269167),(1043,13825335360),(1044,1053965471932342368),(1045,720662262310920328),(1046,98967590600734),(1047,98967590600768),(1048,115450868654106),(1049,1094503917571063974),(1050,563014831990120539),(1053,6936745973573070520459),(1054,126454307012635),(1055,16108044399),(1056,120410281820299),(1057,1139547611030405333),(1058,1094503917638443174),(1059,1139539913509019818),(1060,4501487472134567878682),(1061,103916265373852),(1063,101716705247376),(1064,120410684883144),(1065,797197610338566158),(1066,4058765613814977445902),(1067,1135043461982617789),(1068,1139544856949137563),(1070,1085484072322023622),(1071,15436726383),(1073,136355146301483),(1074,132505379938511),(1076,129207784136843),(1078,129207784038539),(1080,1139543212648366256),(1081,127001244287006),(1082,1135026959375114270),(1083,4722659249284775673885),(1084,139104597450987),(1085,644075223075119146),(1086,123709286916241),(1087,4612230989720387518496),(1089,120410080518283),(1090,129207314391179),(1091,16980476085),(1092,1139543212648186057),(1093,544988885588344857),(1094,1085497268072161425),(1095,1085466478122246202),(1096,15503794326),(1097,16175079631),(1098,1058466323049865370),(1099,4722929486155488034848),(1100,139104932765884),(1101,131951059542065),(1102,131951059410991),(1103,1843233),(1104,815239504021627030),(1105,127007486197902),(1106,114363102093451),(1107,116562125750471),(1108,1990803),(1109,702630265642000443),(1110,133055538405577),(1111,132505044336841),(1112,7416311777694326096017),(1113,15032860705),(1114,132506252378321),(1115,103915929870492),(1116,115462613680263),(1117,355820107844632593),(1118,139104396075196),(1119,123705595469969),(1120,16712097973),(1121,139104396075189),(1122,58828167438379),(1123,1135044011537268948),(1124,10403102867),(1126,85214298890254),(1127,70376462573671),(1128,355810211233259546),(1129,4722803380417381130272),(1130,16309248150),(1131,129207314784410),(1132,9335174029561080414408),(1133,626472622171603138407065878735),(1135,15704481822),(1137,355801964828868625),(1138,9335174031206992150696),(1139,8043483010116975058958),(1140,133056410894537),(1143,544971293066723360),(1144,1080987619922919581),(1145,936862535571259531),(1146,1098995420422660244),(1147,1094498418536603798),(1148,113253992890390),(1150,1121528813870252208),(1151,292759816382890001),(1152,576527830633791591),(1153,8043708236830674903072),(1154,1121529913650503881),(1155,2596450520792954240776185957195790),(1156,7785453852792479875210),(1157,127007687565462),(1158,1121528814205984944),(1159,133605831123122),(1160,4058720588815631785998),(1162,1139539913509396685),(1163,1139539913509298381),(1164,1720499),(1165,8043428960324376846358),(1166,7600761145750876053526),(1167,8043708183501273817110),(1169,16712081577),(1170,1139547606466494494),(1172,132506655146153),(1173,265729972281516046),(1175,75264634813603872468910150),(1178,15906644173),(1179,83015275634702),(1180,4058765631409378418702),(1181,123709286514833),(1182,120410617381010),(1183,132506655146185),(1185,136905506857170),(1186,544997684231815238),(1187,1139547611097038878),(1188,7600707137191037755434),(1189,1121528812594897041),(1191,73148498570860252624437448),(1192,130307229122760),(1193,129207314800794),(1194,981870482821472270),(1196,8892393620597372199057),(1198,914291202865094670),(1200,136904701657257),(1202,133605831172243),(1204,136905574195431),(1206,211686776753012753),(1208,495439944777654286),(1209,5903665253400882323595),(1210,1103511116020621519),(1211,8265069165717538734161),(1212,136905506963637),(1213,139104933011692),(1214,833234654902837280),(1215,123314123386405014953541657),(1216,15101231311),(1217,761196308224721041),(1219,1116991675178483832),(1222,9298280542513911357651),(1223,16712007833),(1224,124806650757288),(1225,9187573055373639852232),(1226,1121529914053189863),(1227,98967590600871),(1228,9335174029561348849864),(1229,1135041812513841332),(1230,1012654900665982928595003260938),(1233,8707921672962785788108),(1234,136904768807138),(1235,139104530301141),(1237,15503868111),(1238,436866758121570326),(1239,1253459),(1242,127558852329607),(1247,10133684248),(1249,136904432885932),(1250,122408351372412926619615298),(1254,1139544862251368652),(1255,1121529914053157077),(1257,9335174029561348923596),(1258,98967590625448),(1259,927840490828922958),(1260,136905372401833),(1261,9187564032779745624237),(1262,16309248202),(1263,133605764063437),(1264,128658296397871),(1265,1720473),(1266,981870484633411611),(1269,8265123242997524987979),(1272,133055538389193),(1273,481918149437243418),(1274,15704481907),(1276,132506990485680),(1277,139104932921525),(1278,139102516830396),(1279,581655),(1281,139103992914077),(1283,76473450479738995181469900),(1284,1892487),(1286,1008905284121591904),(1288,76171514199766512648708300),(1291,1058470171206344843),(1293,1035926881885814886),(1295,1139547061408858324),(1296,16308682899),(1297,139103993151661),(1299,3579078210304491118609),(1300,1085495067438088337),(1301,16309248154),(1302,1139539912569716924),(1303,115460734533766),(1304,133055538430150),(1305,6973445782741283438639),(1307,14698127507),(1308,4464621008332886630425),(1310,136905372786914),(1311,16712007849),(1312,16711999657),(1313,8265069139324829949967),(1314,355810211233259542),(1315,136905372786872),(1316,16980582581),(1318,128656685785135),(1320,4464648029931456340016),(1322,644064778452729887),(1323,76473598089726430331855014),(1325,129207314800787),(1326,1058466322915647623),(1327,117570471193471488694116358),(1329,562985691509096480),(1330,1085496716705767594),(1331,15101198369),(1332,76472158959926164293804079),(1333,15100780697),(1334,508942495779258400),(1335,139104933011625),(1336,139104933011644),(1338,4612194960923368480800),(1340,4058639506428005761055),(1344,122406174417886809864421391),(1346,1139543212648169648),(1347,1139545412208435407),(1349,129207784661199),(1352,1139544312159985845),(1353,139104060022955),(1354,1085494517279621265),(1355,139103993036973),(1356,139104932561077),(1357,3357663238224448061471),(1358,15101190289),(1360,15100747921),(1364,1121528813870096557),(1366,126457662529583),(1372,131955220668463),(1373,9298140877039728304144),(1376,3357573159633824243729),(1377,76169927045596515364372512),(1378,981897972759781408),(1380,7563885732483294199953),(1381,7859033637662647066764),(1382,55617266144289887205113992),(1383,3947895998188370518033),(1384,8080601732130087682126),(1385,1085494517749383337),(1386,1117025762320244814),(1387,6789217058629136621718),(1390,508942496047685664),(1392,1139514620849135674),(1393,136354877857822),(1394,1080962878159519856),(1397,8255332416),(1398,98967926169768),(1399,128105185681579),(1400,16242262139),(1402,128656685883470),(1405,8634004010903483572238),(1406,1080992560945946667),(1408,113253590360079),(1410,1053968764628787306),(1411,16241352734),(1413,14630739998),(1415,16913416315),(1416,8670956114573656211590),(1417,16242131067),(1419,119856968982552),(1421,981883686357368922),(1423,594277109446578018561850343455),(1424,1116976276981882938),(1425,1094503917571096749),(1426,9298086840441269624910),(1429,1135026961186545691),(1430,1085481873164558512),(1431,136354877857850),(1433,15234949258),(1437,1116971880411979792),(1440,8855419001674150436878),(1441,1080990362393010288),(1442,1089997567486255182),(1443,1103514965116666063),(1445,119860592861262),(1447,1117019710979915896),(1449,74961481197161656525832312),(1452,127008761061545),(1453,8670987639219748421766),(1455,4612231017210728382493),(1457,435805674616520401644369838214),(1458,436899193714614286),(1459,133050571644944),(1460,133051108515864),(1461,119856432111632),(1462,1094498966211584147),(1463,8486150853280932290575),(1464,128658296397882),(1467,945799355611480095),(1470,126458467934310),(1471,1089970077414260859),(1472,133055940354144),(1473,131949650665584),(1474,133057014095984),(1475,136355683197048),(1476,128657893843040),(1477,119857236893723),(1478,1794195)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2387273 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x402103c31d0641 0x5ac458403b8076 0xa3e47883728203 0x71654281c50f89) (w 0xc865b48b210a65 0x1b6c1a3874d0659 0x15dc1eb879b05e6 0x2bc424986e71626)) (q (w 0x8c2a78b0713fa 0xa3c20744ad8ad2 0x159c2b489750926 0x2bc415c84ad1702) (w 0xa3e5788a2d1626 0x2c4c256c38307b5 0x14bc1ea83a48a5f 0x14bc099841f1626))) (q (q (w 0x158a1eacb130ac2 0x4145b4452f873e 0xdc477825504be 0x1e6c36d860d16ce) (w 0x2e1c0ae8af11626 0xdc2098b80806f 0x4cc0988b070a5e 0xa042a681070f9a)) (q (w 0xf5422a8ae10dae 0x14bc1ed40378572 0xa3c58983d5006e 0x121201bc0230a9e) (w 0xaec24c830303b6 0x2bc4147829b006e 0x234436d40379626 0x28fa147c01f020b)))) (q (q (q (w 0xadc50f83d588d6 0x14ce3d586948a5f 0x153c570852f006d 0x5ac190452f8046) (w 0x15d409e813900e2 0x15d41904071970e 0x14bc2b4413d970e 0x26b406c803a8643)) (q (w 0x57403881070f9a 0x1b5c15a8b070a9a 0x2bc45018a6b1702 0x158427880230a9e) (w 0x1454120823d0642 0x1b5a01dc037056e 0x13c4011854f027a 0x84c3c640718076))) (q (q (w 0x5bc0a48b670dae 0x2da40388b810826 0x1b9c2b68b870076 0x8c2a78af10926) (w 0xf545bf403b8642 0xdc01d8a030a1a 0x1c62b3803b95e2 0x1f3409981310071)) (q (w 0x14ca01ccae10a9a 0x1c401c83db071e 0x8c2a780371626 0x5542b682a6806f) (w 0xe4106801e8073 0x124c37382810dae 0x8c2a78af10642 0xec2b3803716d2))))) (q (q (q (q (w 0x15b405d4037960e 0x1dc02140398aee 0x1c604e80988077 0x19fa04cc77501a5) (w 0x2760ab86430732 0x1f4a05dc843024d 0xe7c1ca4131863a 0x19fa0abc53d027b)) (q (w 0xdf437742b590ea 0x25dc39b43218e32 0x27c3b9435186a2 0xc34212437d8292) (w 0x1eb21ccc6171146 0x24e439a43c38786 0x14562aa872087ab 0xcf2297c16f1275))) (q (q (w 0x1c62299c33f063a 0x23cc42e417182e2 0x26ac1c2854b90ca 0xb4405b454d85a2) (w 0x15864b6861a816f 0xc4a048c0790121 0x154c37c45658706 0xb44218456b8dae)) (q (w 0x17143b38235030e 0x2bc427c838d1152 0x35440944318f5a 0x19dc0a6861a8adf) (w 0x13a20a6c1610cb6 0x12fc1df416189fe 0x73610b81cc877f 0x11a130c4bf04c1)))) (q (q (q (w 0x164420640478b1a 0x15c615b899289d3 0x15ba0ebc17b03ad 0x162c480456f8006) (w 0x145e2c985168b0b 0x241a05ac2af0169 0x16540de458b8696 0x7460bd81d0837b)) (q (w 0x1022025c4bf0095 0x5c419044098b2a 0xa9e09582a682e3 0x1132023c523008d) (w 0x12cc2c243218b12 0x1ee03d858a889b 0x1b62018c0e90061 0xcf22c2c7090aa6))) (q (q (w 0x78c19d435986b2 0x13841d441e38ee2 0x162e0d28a568b13 0x188419489eb0369) (w 0x6d639a87110cfe 0x13222c6c5010d1d 0x125418884cf15de 0x14409f44c98d92)) (q (w 0x4e22c7c129024a 0x97c37541f183e2 0x133434645918c72 0x46c36d44cd8cea) (w 0x1b8a2c9c67b0e1e 0x4a22cac7251536 0x4ec0b1412980ae 0x1c1c37f459b8292)))))) (q (q (q (q (q (w 0x13262648a068b3f 0xf5639083d50e21 0x169653881f312f5 0x19f433a86a90181) (w 0x2c8430a40c18cf6 0x184a2d4c5230dba 0x19dc2d6c6870426 0x247a266c4cd0b6b)) (q (w 0x290c33f45bb81b2 0x172e1f2871e8b87 0x174634380850e31 0x1bb22e9c0e30195) (w 0xa5640f8659052a 0x1c3a2c7c58f0271 0x82c30f45cb8b96 0x19dc3b981448bb3))) (q (q (w 0xcdc03981270f46 0x3641d48385067e 0x121a2eec6ef0762 0x220a0f5c47f03d6) (w 0x12bc37b44878616 0xdc14e45e18df6 0x15a4443805d03d2 0xc0c24c88d7090a)) (q (w 0x7a65878af11626 0x2c3c5788237006d 0x7960f28484806f 0xa4a11bca49161d) (w 0x115428588990936 0x7a45878af10576 0x211c5bf4293806e 0x2a4c2138b0f15e2)))) (q (q (q (w 0x117c2358b7f0936 0x8dc5878af10526 0x1b5c2a786fc8527 0x15b4519856888d7) (w 0x2e1400f846b161e 0x2c3c11b8b7f0936 0xa4c2a0825515e2 0x11ac1498a3e88d7)) (q (w 0x27e445b85688527 0x8dc149849308aa 0x2bc458781e9006e 0x1bec1a386ee83d3) (w 0xa4e18782da846f 0x7aa16dc0d911a9 0x15b6211846b92c2 0x13dc05f818709dd))) (q (q (w 0xb418783ad07b6 0x26c016c9dd071a 0xb9a04dc1e90f9e 0x29bc04d415b82b6) (w 0x8e43f645e583d2 0x169453885e511ca 0x1f8c04dc1e90136 0x1c006877c83d3)) (q (w 0xd141f545e58016 0x1a2a1f5c573081a 0x22ba2f6c63104be 0x17de162886511e6) (w 0xe4405b823509dd 0x12cc00f40b78446 0xeb422080c88c1b 0x1106074826b0762))))) (q (q (q (q (w 0x7a30ac4b9003d 0x12f400f4629844e 0x19364f0801e8c87 0x3f2332c4b10375) (w 0x196211dc1030476 0x279436e810f0222 0x197414386ee821f 0x19760e987168223)) (q (w 0xace24989a70565 0x10a334c05b064d 0x4ac44e862702b2 0x1bec35687410e16) (w 0x1a1c0a786668d13 0x1e7c21687dc8d1f 0x14ae24d852a885b 0x1a8e486832311f9))) (q (q (w 0x198437985bd0dbd 0x29bc11c88e48cc3 0x243a354ca710fda 0x862355c385145e) (w 0x196a10cca85038a 0xca404646b19256 0x1b0e44a86ef0052 0x1b0a368c05b07b9)) (q (w 0xa436887d70726 0x1f5c05f88d48727 0xe4e014839300ae 0x1b0e0a484130139) (w 0x36433b81470dad 0xeb41c986f100e6 0x51e01487d70722 0xca42ee8335081d)))) (q (q (q (w 0x1bc419882e6866b 0x1dcc30d801f0726 0xa4045805b066a 0x21c0a343358cee) (w 0x16943544147866a 0x189c0ac8686866b 0x227c3b943938df6 0x186c53582668bbb)) (q (w 0x564535860e84cf 0x34a133c26702aa 0x46c1e940d38ad6 0x34e09580d28ad7) (w 0x20d201dc20b0075 0x1dc34346a9897a 0x4ac04c46d18c4e 0x136095804c8133))) (q (q (w 0x1b8c369ca750ea1 0x1cdc53a873c8dd3 0x26c0dd46fd8dbe 0x26604d80988dff) (w 0x1c1e34181f70e49 0x2b32115c3290455 0xbf43d6426384c6 0x3b445c470b85fe)) (q (w 0x145628a86de8e1b 0x2c4c184842f0305 0x10c238dc1a715e2 0x1c6c395c22314b6) (w 0x1e4c0cd86088e73 0x1c2c15d86af0bbe 0x88c2188b230846 0x1e9a385c7cf0386))))))) (q (q (q (q (q (q (w 0x94c3c98255113e 0x11c0d585090a2a 0x79c3e185050e16 0x1f3c00f81db0326) (w 0x88c39c81e90386 0x1c6c0e7809b034e 0x181a0c9c1a70306 0x61c34a85530caa)) (q (w 0x64c39581ab8efa 0x260428a41e7834e 0x7a40d38505008e 0x88c21887cf0846) (w 0x22c54e85148c0f 0x7a40d3804703c6 0x88c21881e7090a 0xe2c0d381930356))) (q (q (w 0x10c4211860709da 0x69c0c981ab0446 0x2a1c28a408b83ce 0x22c23e80470ac6) (w 0x6ac11184310846 0x1f3c0f481a70326 0x162c023408b83ce 0x126c00689810a2a)) (q (w 0x13ac487848109f6 0x79c0f487cf0116 0x64c0d582230862 0x296c589400d834e) (w 0x64c0d5800d15e2 0x15fc213400d834e 0x22e0068af10a6e 0x340c9c30b13b9)))) (q (q (q (w 0x6b40f1408b8116 0x2c4c3e7886d08fe 0x3404587ad061a 0x7a44a287928357) (w 0x23dc2b782bd1126 0x7a40d380470a2a 0x108c5be8419001a 0x22c3d68b130356)) (q (w 0x17940d28616801b 0x126c58984231522 0x2c5a045c7cf0f5a 0x23fc5b58aa11472) (w 0x11c28a801f1616 0x69c24987930116 0x70c0f4800d01b2 0x1212045c7ad0f9e))) (q (q (w 0x1df20d5c30d0f2a 0x269c09381ab01d6 0x340d380470a2a 0x22c58987cf03d2) (w 0x13dc5b641e78f5a 0x108c200830d0efa 0x2c4c3d6808b03ce 0x2252045c00d034e)) (q (w 0x17d205fc0c3017e 0x2fc18481a7030e 0x22a05fc00d0116 0x254a0c9c0bf0326) (w 0x79e18488a300ae 0x2fc29b8193084e 0x93c006408b8116 0x58a006c08b0862))))) (q (q (q (q (w 0x299c0b1408b913e 0x2fe0b1814d06c2 0xc04033879500c5 0xc82031c087114a) (w 0x64e0d9840b098a 0xd420f4c4510d0d 0x24fa127c341081e 0x12a415d82e50b12)) (q (w 0x25a440382bb120a 0xc8622c86a3139e 0xe2e4cb89910d49 0x10b2218c5330575) (w 0xe144a1442d85a2 0x76a23ec2bb08a3 0xd5453282ff0bc6 0x11fe233852683b7))) (q (q (w 0xdae45a836b059d 0x1e2a167c2b7059d 0x29d43eb43f587ea 0x10c2254c6bb0bfe) (w 0xb464d5838505a2 0x10c615d858d0751 0x168a262c587112d 0xd142ea40018002)) (q (w 0x25fc2b9840d07c2 0x213c52340ef81de 0x1922206c8fd01be 0x4ac3bc416782ce) (w 0xaa609582a88a4f 0x4540a080b107a5 0x23344ae83de87a7 0xf7408382e687bf)))) (q (q (q (w 0x86415085128a67 0x6f61de81bc8433 0x25fa150c28913e5 0x2aa414f419f833e) (w 0x144e25986be877b 0x183a29bc2891091 0xec31845638a52 0x191431e86330292)) (q (w 0x224c1b5840e8adf 0x161e15b85f686d7 0x15ba2c4c35f0859 0x5422b7c01f097e) (w 0x18e22c5c5f30eda 0x52432081430236 0x183c31880790826 0x224c31f840f06e2))) (q (q (w 0xd04318807909a6 0x191c449863f0976 0x17cc20783710c1e 0x18fc2b7841289a7) (w 0x18ec09584d30b12 0x134e20783710c1e 0x134c325860d0769 0x145a2b7c0230256)) (q (w 0xec00f45898512 0x18f431985290c1e 0x18c431d812b0c8a 0xa1c28b45a3913e) (w 0x227c2d1862f0bc7 0x134c325856f0af6 0x158a269c6390c76 0x18c431d814b02b2)))))) (q (q (q (q (q (w 0x291416d86408297 0x2a7430742db9536 0x18e431886411582 0x3641ad45638296) (w 0x18c42b1838d11aa 0xd6e00f814b09a6 0xd6c31f82db003d 0x134c0a586390c62)) (q (w 0x1e44b888e28297 0xd6e419802285b7 0xf861f083e30fd5 0x8a269c4f90045) (w 0x1e438e43cf879e 0x50c33d44f98c56 0x15be1af833a8ac7 0x8a277c4ef0045))) (q (q (w 0x140c1c545a39442 0x7dc36d45e581be 0x7a22fac71f0e1e 0x1a34309867502ca) (w 0x183a0f4c6310cee 0x18c22fbc61302aa 0x5962fb816502b2 0xcea2fbc4bf003d)) (q (w 0x166430846078f46 0xed609583b48c1f 0x1a2a0dfc12b037d 0xe3401145478a8e) (w 0x89626a8224871b 0x8a110c2210045 0x13ac01145078a0e 0x13b6276802289d7)))) (q (q (q (w 0x1092211c4230045 0x1384011442589aa 0xa8e09582a289c3 0x15ca1cac4d50729) (w 0x13fc01145738256 0x1416282802289ff 0x8a1c2c3850045 0xe4401143898712)) (q (w 0x157e095855e8723 0x102a2adc12b0ab5 0x1404011440b8256 0x88e11180228a03) (w 0x1fca152c12b0549 0x1354305461189aa 0x109e26a84268c17 0x234a317c4d5118d))) (q (q (w 0x269c01146338256 0x19164ef80228c7b 0x287a292c5250045 0x1354518464989aa) (w 0x1c2e4e780228cab 0x8a0d6c1ad0045 0x2654011471b920a 0x100620080228e57)) (q (w 0x8ba39cc4d511d1 0x1354456422f8256 0x1d5645480228e87 0x27c23adc8c10045) (w 0x4ac214476189aa 0x17f626a85fc8853 0x233a2dec12b0b79 0x1fdc01147638256))))) (q (q (q (q (w 0x146628c80228ecf 0x8a3b5c7890045 0x2354011476d9456 0x1df653880228ef3) (w 0x8a3c0c7ed0045 0x25e401144fb89f6 0xb1e09582c68f0b 0xc6217ac2f50045)) (q (w 0x4ac29843198256 0x1e2609589008a63 0x5fa3c5c4d50f39 0x13545a2417f89aa) (w 0x1e4e26a8ad48f1b 0x2c3a03dc12b00f5 0x13545a3479589aa 0x15c62b880228f33))) (q (q (w 0x8a070c12b01c1 0x259401146c58d8a 0x5460a880228f3b 0x1d23bdc4d50ef5) (w 0x644011407589aa 0x3d626a80f48323 0x123cfc4d5160d 0x277401140058256)) (q (w 0x63e0c780228f77 0x10a3dfc4d51319 0x13544a740438256 0x5860b080228f87) (w 0x266a3e3c8070045 0x4ac43b47c989aa 0x1f3642280228f97 0x55a281c5030045)))) (q (q (q (w 0x1534011415789aa 0x1f4626a8b128a9b 0x4f21ccc4d50731 0x1634011413d89aa) (w 0x16962d280228b1b 0x8a060c0c10045 0xacc011402d805a 0x15b62b680228567)) (q (w 0x8a21cc4390045 0x4ac1f547d394de 0xde26a803687d7 0x8a330c12b0cc1) (w 0xa4c01145c58b8a 0x2de05b80228527 0x59a01dc12b0075 0x4ac0c941678256))) (q (q (w 0x10c621880228327 0x78210cc4d50431 0x4ac07741e18256 0x4ae168802281df) (w 0x8a168c3350045 0x1aac011433588a2 0x13562fc802288a3 0x8a190c3210045)) (q (w 0xb3c0114027804e 0x51e0a38022859f 0x8a1b5c36b0045 0x11f4011458b8b16) (w 0x17962f2802288fb 0x1b9a011c26d0045 0x2ae40dd426d8f52 0x1aae37e86f28bf3)))))))) (q (q (q (q (q (q (q (w 0x19dc36b827f0df1 0x11042a046fd8de2 0xc613580310883 0x6ea3d4c51b0375) (w 0x27d40dd47d58372 0x1f861a0840a8fbb 0x12de36d84b70dc9 0x20ea3f1c7d10375)) (q (w 0x127c28847eb80ba 0x1e1224fc5690ace 0x156a288c503046a 0xb4189455b8912) (w 0x1eee3dd838d063a 0x256214fc1ed053d 0x80c154436f86de 0x17e62fc801e8fdb))) (q (q (w 0x291c4b4823d0715 0xa5445587008fe7 0x1fee25781ba8fef 0x1f623fec04d003d) (w 0x1dcc04385ef8bde 0x200625e81d48fb3 0xe1442e82d10999 0x16c00683a71002)) (q (w 0x184c0b4801f0b92 0x11c34586830cee 0x14f2400c0250186 0x1a2c0f3824b0f32) (w 0x172430989bf02ce 0x2004012801f0cee 0x1f9434341e78186 0x19c630b86710336)))) (q (q (q (w 0x1a2c33881e70849 0x82c40089bf02ce 0x1cc00f86130cee 0x1334125878083cf) (w 0x59c34581e70a9a 0x19dc0b48801137e 0x9400f85c90c26 0x110c00f40258186)) (q (w 0x5a6341800d02cf 0x29b412a853d0bd9 0x103c1b081650b6a 0x26041cf88930d0e) (w 0xe620f3c0e90cee 0xde4043824d849a 0x1a0c345842d12d2 0x1e82266c51f0a36))) (q (q (w 0x1536043824d849a 0x6f634585ed0379 0x6f42a680250499 0x26fc33b800d0d0e) (w 0x1334074809d0cfe 0xadc15c8385073e 0x30c0d385c903ce 0x4dc1638652837b)) (q (w 0xcf402a805f0682 0xe9c0128177067e 0x19fc06181a70b92 0xe8407481e7013a) (w 0x3520bbc3830cfa 0x17241d3817706c6 0x5de0de80c3034e 0x6f63c082470ecd))))) (q (q (q (q (w 0x6f206ac7a301a9 0x1a2a0dec0e1046a 0xbac00f87c703c2 0x1e5c0f481bd085a) (w 0xaec1ca881901aa 0x34180830b061a 0x79c04e867f0cee 0x5dc2a5868701d2)) (q (w 0xe9c06181a70b92 0x19fc012833e81ab 0x961d380d503ce 0x9404387a30671) (w 0xe9c2e4817701aa 0x18d2012c0c3034e 0x1cc04387d70922 0x69c06180d9067e))) (q (q (w 0x2740a240d581d2 0x1cc07480d9024e 0x5320bbc025066e 0x13c0a28149026e) (w 0x9406a80d900ae 0x13e0bb83a100e6 0x13c3eb81650289 0x69c06180d900e6)) (q (w 0xcfc01280d501d2 0x3c185891a809f 0x52a007c56111fe 0x3563b9816506a6) (w 0x4ae1cc82f90255 0x3a402780d5001d 0x3640618025034e 0x147c026400f803e)))) (q (q (q (w 0x1aaa06ac6e70dc6 0x55c00f812b000a 0xe141cf8251139a 0xd843d18363013a) (w 0x3a40d380c3067a 0xc0400780870496 0x13c02f830d0616 0xe0c3d18358800b)) (q (w 0x55434a848f0d42 0x3c00287d70c6a 0x30c06c81a701d2 0x17c09b4005804a) (w 0x5ac4b9400f80aa 0x13e0ae86fa804b 0x1b5a002c3a70009 0x6ea02ac7f7052a))) (q (q (w 0x36448d405f8f9e 0x52400781628187 0x4ae3fd8736801f 0x4a0a5c7e10675) (w 0x5e400d80ad0002 0x7fc0a281430126 0x6107844f01e2 0xab400f86150919)) (q (w 0x1b6423985850562 0x26ac002857e8027 0x2b610182a68127 0x3c615782ad0ad5) (w 0x55e15682ab04c1 0xe343cd41778e06 0x3c62aa80f0837b 0x79e36c802d0e0a)))))) (q (q (q (q (q (w 0x19e20f4c0130e11 0x1c120f3c1e903ce 0x3c438487031516 0x1b0436c801302ae) (w 0x24c33c81e7084e 0xc0c48483da8027 0x19e4009817681e3 0x9141ad40138d82)) (q (w 0x5de199840e82af 0x108c20781270621 0xae40bb89a283cf 0x55c211840103ce) (w 0x79e211876a82ef 0x1f3411081a503d5 0x25440bb41a58846 0xb2c0ab417783ce))) (q (q (w 0x4640a1415782ee 0x36c4ce407f80fe 0x45404141198026 0x1fc08c8141028a) (w 0x1bd431d809d01de 0x4c33b86f30d2e 0x3be43e840e8107 0x20ba08cc369099d)) (q (w 0x5de24d8a491482 0xaec47880310105 0xca424e84970e72 0x1c6c23e41e78782) (w 0x79c04588d083d3 0x12740f480930dde 0x1afc36b86770236 0x196c045892a83cf)))) (q (q (q (w 0x1bc45c687d7110a 0x1b5c33b87db03ce 0x20bc35f80931412 0x2e343eb41e79482) (w 0xf941f786f1110a 0x13c449a86f30ab2 0x291c29e86fb0956 0x5dc38084891412)) (q (w 0x79c13281970136 0x342a7810482ef 0x10bc0914105803e 0xe0c43e412387ba) (w 0x60a0cbc40f127a 0x54c33b41e78722 0x54e0b2863b0c36 0x79a047c0eb011d))) (q (q (w 0x1b2403083ad0ff2 0x6b430084990802 0x114429241658846 0x79e21180090722) (w 0x15420f4c4d50c01 0x6945ac81cb0146 0x108c43685190016 0x5c2051c01f1572)) (q (w 0x166c3f5805514f2 0x13ac0cd88570482 0x28c0ca822108e2 0x7c24a8ab90f72) (w 0x10041918a1700a6 0x60c02e806103b2 0x73c15c87f903ce 0x55c21181e90d92))))) (q (q (q (q (w 0xc1c3c2856c80a7 0x594029842303d2 0x14c362818280a7 0x108c0f486c90ff2) (w 0x20f40a140538ef2 0x71446189d680c3 0x596019862e8147 0x6120b8c8c30991)) (q (w 0x60e28f84d30d8a 0x1fe401582d706b5 0x20ac0e380fe8057 0xeb20b6c0cd02da) (w 0x656004838f0946 0xa9c15281b70165 0x6963da84628167 0x168a0dbca45003d))) (q (q (w 0x55c1fe41c781c6 0xb9c00f41cb8ede 0x79e0fb801e83b3 0x4c00f87750075) (w 0x104176841483d3 0x1672020c82b02da 0x4c2ea416d8026 0x8860098596841f)) (q (w 0xeaa117c013045d 0x4c0ce42418026 0x4260098108833b 0x2a02122c0131389) (w 0x4c52f42478026 0x10e0098042849b 0x742128c01312fd 0x4c02541d18026)))) (q (q (q (w 0x99600985ae8097 0xfaa01cc0130071 0x4c01d42958026 0xaae00983e08077) (w 0x20cfc013033d 0x12bc0ea40018026 0x2ee1af80ba8027 0x2156c82907a9)) (q (w 0x186c33b86f300ee 0x9c40fe40018966 0x24f203bc143054e 0x242d98121071a) (w 0x1dcc133814c8013 0x1884173867e84cf 0x18b4173868c84e3 0xb9c2cc8652855f))) (q (q (w 0x7c13882af0c1e 0x22940a6856f0682 0xf74083812100ae 0xa9a09ac30b026a) (w 0x1ba45a14271913a 0x15c185851f1146 0x110c451874a855f 0x3418582af044e)) (q (w 0x7c02b81350012 0xac6289855c855f 0xac428f88a30ded 0xabc37d86d70e02) (w 0x15c09a80090616 0x16f43134009817e 0x2fe37d86e70cce 0x2624380090b65))))))) (q (q (q (q (q (q (w 0xa0413880010df5 0x21943d181270ad2 0x22c45281e30682 0xc2c02283d70706) (w 0x15c090801f0012 0x1e2c0dd40018b66 0x49e1c4858c8013 0x4d600f8a8b13c1)) (q (w 0x61c0008a5b16b5 0x1c02138c42f0002 0xabe346873d02ba 0x19b40ae85290e79) (w 0x1c02158c68d0e02 0x1a34158862d02b2 0xac63e881d482b3 0x76a163c3410c65))) (q (q (w 0x6ae1aa84950356 0x76e0ff8435065d 0x1e920ffc81b0375 0x192a16bc83d0976) (w 0x5740aa8737117e 0x1bec343868f0726 0x1f1c3e980aa85d7 0xbb646286f88157)) (q (w 0x2974183c30904e1 0x13e02786868617 0x6ea188c19b0401 0x12c43944333801a) (w 0x1e4c0dd43378e1e 0xcf63c681ba8673 0x1c521a9c299093d 0xc6c20543598562)))) (q (q (q (w 0x2b4a18dc343065a 0x62414b4389842e 0xf8c128819f0b8e 0x84420580dd07ca) (w 0x51407982a9054a 0xd1c5b2807f0f62 0x626203801e81e7 0x214108c20d0085)) (q (w 0x1bc2154c01f052f 0x88415543318662 0xcac196801905be 0x6603f8115078e) (w 0x1fe07380350475 0x27a08ac4b30769 0xbc2053c0a7064a 0x1ac15d8007059a))) (q (q (w 0x52434c406d80da 0x88420a87728443 0x105404e42218292 0x8860a482210477) (w 0x1b211dc1490475 0x1fc08180fd01a2 0x39c2088773006a 0x1b60a482210476)) (q (w 0x524036841502c5 0x886273873280db 0x8ee2ee80350d85 0x1514226826b0b3d) (w 0x121426f42ab813a 0x8842b481590556 0x2bb419182070ff2 0x704003801f03da))))) (q (q (q (q (w 0xaec053807f0206 0xda417580290f56 0x8ec07380fd01a2 0x1dcc0368163013a) (w 0x1452003c89f0292 0x47c1ec4029818a 0x220c2f7406d871e 0x1fe0b1800700da)) (q (w 0x58a053c5f70769 0x3a408140c5946e 0x2c01f809f0382 0x33c06883d10576) (w 0x3c090805b060a 0x31415785ef00ca 0x58c04e80070292 0xa7a073c07f0ee6))) (q (q (w 0x194012813b019e 0xaec01f809f01fb 0x19402d83051596 0x1dcc0b1809d0292) (w 0x8cc0f8409f8aae 0x3341c785d30272 0x1c0a4809f0bde 0x27e2ab8163013a)) (q (w 0x27c090811f0bdd 0x1c0b1807f01ce 0x53c33a407f913e 0xfec1ca409f8cb2) (w 0x17ba073c2b9064a 0xaec22280d1004a 0x58c003814901ce 0xad2073c09d0ee6)))) (q (q (q (w 0x1efc2cf86c7077e 0xe5415c8373003e 0x137c02980e7018e 0xd042ab828907f2) (w 0xdfc03f84e31166 0xb9400382d9057a 0x39e44f809d01d2 0x4f415c887906e5)) (q (w 0x31c07d411f872a 0x47c02940fb9056 0xa6c14c800a823f 0x4ee1fc84de8273) (w 0x39c15780fb023e 0x1dcc0b183410292 0xaf41bf807f09c6 0x3a4172800705b2))) (q (q (w 0x3a41d6889f013a 0xea2073c89f013a 0x39c2e740fb870a 0x4da073c89f013a) (w 0x52441580971192 0x58c04e80cd01c6 0x4ea04bc89f0ee6 0xe544f1411f8802)) (q (w 0xc74191811f00fe 0xaf417282d90576 0xdfc271809d0682 0x1c44f809700fe) (w 0x25e44f809d0b9e 0x22cc04e89af08b5 0x85c1be411f8cee 0xf941578139007a)))))) (q (q (q (q (q (w 0x163c09b8129023e 0x1bcc271809d0292 0x1c2f7806500fe 0x344210877302c6) (w 0x135208fc163013a 0x47c1b9413b81d2 0x39c04b82b70572 0x4ec3d14097913e)) (q (w 0xac404b8773013a 0x8841b1807f0bc2 0x39e04b87730126 0x12bc0ae8ae30375) (w 0x20d208fc221009e 0x147c09d414f895e 0x210c0a782ae8277 0x4ec271804f023e))) (q (q (w 0x13e04e80930442 0x47e1c2850109d9 0x39c09d804f0255 0xd8c3d180930442) (w 0x25c03f809d0ee6 0x54c535814c809f 0x13e04b804f06c2 0x14740b3409794ce)) (q (w 0x39e04b82210b3e 0x3d600380e901e9 0x10841d681010f85 0x58c07a80e3019a) (w 0x2b2207ac09d0ee6 0x10841d682bb018e 0x24ba063c0e3019a 0xeb41d8813d057a)))) (q (q (q (w 0x4e414f412b8a3e 0x3dc29e858f047e 0x12d420d812b01f2 0x8b405284df007a) (w 0x17bc3ec80650736 0x1c07a8761018e 0x274110877302c6 0x13c0738149082a)) (q (w 0x25415d40f580fe 0x4fc12181ef01a2 0xfc14f80fd0016 0x19411680a5007a) (w 0x2740a485ef0fb2 0x29204ac77302c6 0x163c012829f0252 0x4a407e402580ca))) (q (q (w 0xb6417480a90142 0x25403280e90762 0xb4401181c70bde 0x58c03f800701ea) (w 0x13c20a809d0ee6 0x31a011c0e70292 0x33407181490202 0x2540208772812b)) (q (w 0x22c07180070292 0x25630881ba8083 0x9204ec26b0881 0x3fc2c782390272) (w 0x260c1d6839501a2 0x13c03f814901d2 0x25c2f7877302c6 0x3ea012c0070082))))) (q (q (q (q (w 0x11e400f40c791ea 0x31c15d83270912 0xbdc11f823901fe 0xfc0f684df0016) (w 0x28405282f5007a 0x3c2c7812900ba 0x22cc0278149026e 0x24c1bf807f09c6)) (q (w 0x1042f780650046 0x25c3b98163000e 0x10ec26f400f804a 0x16c02c801f05ea) (w 0x2a4050820300e6 0x22cc027814901ee 0x194011809306fe 0x1dcc00380410bde))) (q (q (w 0x25c0b1800f004a 0x2a40e08102804b 0x19a40524059807a 0x4e4005829f03e6) (w 0xec416582bb00b2 0x8c0278149004a 0x1c02085ef00ca 0x3c06880cf0ee6)) (q (w 0x2e2011c09702c6 0xfc00582bb03de 0x4a405080a5007a 0x33c06880230b36) (w 0x1dcc2f78065001e 0x1c0a4809702c6 0x1b0c020804f00fe 0x153c04f8aea8017)))) (q (q (q (w 0xa4c2f7400f806e 0xa42a980c509be 0x3c045889f1166 0xab2003c0070016) (w 0x12cc108400b8b86 0x10c415b818e801f 0x964be8a468047 0x6ea014c1c30375)) (q (w 0x108c0b8403d8f5a 0x209c25f85f4807f 0x162439b4041803e 0x1661408516809f) (w 0x1c8202dc16d0b6d 0x6542ff405d8f0e 0xad40c9868c80cb 0x1cd43b1873280ff))) (q (q (w 0x1d3c25a87568117 0x27e0b68406812f 0x2860bd81790401 0x6ea052c2550fd9) (w 0x81405940a98bc2 0x58c08783568167 0x167c41086ea8173 0x2642062c51b0e5a)) (q (w 0x6ea063c36d110e 0x982062c7d1018a 0x204422e8403057a 0x1b9417b843906da) (w 0xfc00f80b90236 0x2140a180c50652 0x14b437240cd803e 0xf942d480e900a6))))))))) (q (q (q (q (q (q (q (q (w 0x17408d8b2b0dd6 0x21406681430aea 0x33402f80c5003e 0x214c265405f800e) (w 0x24a404284190a76 0x2c6c00f81d308ba 0xfc21c836d0e4e 0x2cc0fe40cd8652)) (q (w 0x14c39380cf83a6 0xa2400f80850b76 0xca42ba80cd0e5e 0xf2066c6dd0e46) (w 0x1bc40668329007e 0x2e4062805f09c6 0xebc1228188807b 0x6cc144840907e6))) (q (q (w 0x1cb401e87cf0e5e 0x1c8427186dd0de2 0xf602f869f0e46 0x1f4402fc7a90dd5) (w 0x105c13340b99042 0xf405c80c58292 0x14a401d86188173 0x1bb400f87e90cb2)) (q (w 0x1a4c36b86e50b16 0xf405c81570dc2 0x2e601e80c51042 0x1902062c7d10f51) (w 0x1bc4263815514d6 0x22ec294861e819b 0x7c04281d311ce 0x1c9c06686f10dba)))) (q (q (q (w 0xf439680c502ae 0x15fa01ec5f70172 0xce205cc48f01b2 0x2b2062c7d1007a) (w 0x24c06240ad8502 0x21c405688bc818b 0x7e429f82a6815b 0x31400f86ef0ac6)) (q (w 0x7a066c03d0b26 0x31406680d1949a 0x24c02040cd8126 0x542062c0c5019a) (w 0xaea066c3851232 0x9e4165843f0fe2 0xaec10a83c481c7 0x13ec494893f13ae))) (q (q (w 0x38e066836901c6 0x39e1b684391321 0x7c56780e30c39 0xfc38b86db0dde) (w 0x170201fc03d018a 0x10e440840c5848e 0x24c01f40e386da 0x3d61ff88bc807f)) (q (w 0x1b6c37781e70e3d 0xfe049803f007a 0xf401f80930e1d 0xa242ad8636807b) (w 0x3de1af803f89e6 0x7a01ec0070079 0x1b9c258834703c2 0x3e636d86eb0dbe))))) (q (q (q (q (w 0x2ae40f040fb8fa2 0x1c643c987fc81fb 0x3f400f40ff9042 0x1c84081c3470203) (w 0x1f44387872d0e52 0x1f4401e80fb01fe 0x3fe33286e681f7 0x3fa094c3370375)) (q (w 0xf436d86eb0a36 0x178c33540ff8fa2 0x7c29486ce8257 0x1c643d885170222) (w 0x3ec01e80ff1042 0xcdc3d4872c81f7 0x3ee3e8803d01f6 0xf4373860d00bd))) (q (q (w 0xc34599405f8fa2 0x109452a857f1146 0xf428d872d02fe 0x3ea07fc05f01f6) (w 0x1f8a02fc05f0172 0x17c394860d01fe 0x1bba02fc007007a 0x1bc207dc7d10cca)) (q (w 0x1c07d86d70172 0x17c308803d0df6 0x2e641086e680bf 0xf438c803d0e52) (w 0x13941ab871881f7 0x1bac08186de81ff 0x1c72081c5750db6 0x208408141379042)))) (q (q (q (w 0x87c0b685c08273 0x1f413f8a51015e 0x14c38b801f041a 0x1ec4247801501b2) (w 0x40c09b81390d36 0x1c84365810080fb 0x1f62ba807d0e5a 0xd5c2c180190815)) (q (w 0x1a4c36f83470962 0x1ff200cc8210dc2 0x6603e80191696 0x4a4080c46d003d) (w 0x1f400c870f0dba 0x6607d805f007a 0x1a4c00f8b010421 0xf40e580fb0dc2))) (q (q (w 0x1f6410805f0032 0x14a430e8acf003d 0x1b6c38b85170222 0x640ab80fb00fa) (w 0xaa4387407d80be 0x3ec03e869f0e46 0x17c00c803d0396 0xcc41ab40198126)) (q (w 0x1c04980190dde 0xf608681d88033 0xf43358885169d 0x13e41a483df071e) (w 0x1e4c59d86eb0e76 0xfa4488403d8a36 0x1b7c30c835700f2 0xf40dd405f8db6)))))) (q (q (q (q (q (w 0x2214046403d8032 0xd0c1f6840a80fb 0x16841288294811b 0xda2046c08d04ae) (w 0x5ac03583cd1596 0x124c256864880d7 0x95c20382a681f7 0xa2406e816d14c6)) (q (w 0x1ac45089868207 0x193c0e6816b00fa 0x36407d87650206 0x44c3358a09028a) (w 0x1d14083810d022e 0x50c28d801f0d6a 0x1e4c375801f010a 0xf601e80190a36))) (q (q (w 0xaec43c839f07b5 0x2d7a07dc0750d5e 0x4a6376865900aa 0xe201ec03d0375) (w 0x7c08380fb0406 0x130c08286e10d26 0xe600c854f0f2a 0xe401e85f70db5)) (q (w 0x864019864881f7 0x10ac38f40338926 0x7c25f861d0066 0xce07d8039007a) (w 0x29a41b685fb1279 0xaec43c88c3073e 0x4de03a8493111a 0x1f40358ad713ad)))) (q (q (q (w 0x5b40e6816b0022 0x222c20382550c7e 0x1c4c00f83af14c6 0x1e9406c82890d36) (w 0x51408381170226 0x1c7c0d981f90286 0x12fc38e8711026e 0xf407d8033003e)) (q (w 0x6fa019c0190072 0x3c41ee40398a9e 0x4bc2d5403d910a 0x1b9c08280370cb2) (w 0x1b6c36f80f90a2e 0x1812035c0330dce 0xf6c504807d871e 0x41c1ab40f1910a))) (q (q (w 0xa1c33580f101f3 0x1da078c75d0a2e 0x1ac3a6801f1572 0x13d426d40fb8066) (w 0x17c420e801f080e 0x17fc008824102da 0x1ed41ed888506f6 0x10cc08381170226)) (q (w 0x1ab428d854f08e6 0x3ec1ab81950e82 0x199403580330032 0xcc00c80f10a36) (w 0x7a078c06b0a9e 0x3c438c8793022a 0x62019c06b0066 0x3a019c033005a))))) (q (q (q (q (w 0x1ae00f800f810a 0x134c27b88690ed9 0xae21180530056 0xc24249852106ed) (w 0x24c01940538002 0x1bbc01c86d68067 0xb4019801f0c22 0x17ca019c0930032)) (q (w 0x2e345a74039883e 0x221409540f1861e 0x1bac5c68a090c0a 0x3c401c875d0032) (w 0x2dda078c0190066 0x2824224869d1212 0x7c181830f171a 0x3e41ee40398072))) (q (q (w 0x153c2fc40fb8db6 0x3c428d803901f6 0x11c2078c0190066 0x282458881870302) (w 0xe4078830f171a 0x1872019c0190066 0x1ac373403985ce 0x3c637086930db6)) (q (w 0xae00c80330055 0xf74091897510b1 0x418484131302 0x41c1dc833e8067) (w 0xc2413883dd05aa 0xb0a015c0190056 0xb7400e82410bb6 0xf74179832d04c2)))) (q (q (q (w 0x291425f88d1020e 0x1a5c00c84330fb6 0x1afc01586ef0dae 0xae00380930056) (w 0x146c335810d0fbd 0xe5c10740fb93ea 0x7454a81090576 0xc6c02182610406)) (q (w 0xf7448e808505e6 0x41c02f801f07e6 0x1964094835700ea 0x1a4c36d86eb0dbe) (w 0x6200ec0190dc2 0x24fc15d405f8706 0x6403a831300be 0x1f7202fc02b084a))) (q (q (w 0x7402f805501f6 0x2104428401d8056 0xf6a02fc12107b6 0x17c03e83b316a6) (w 0x1f6212851b0d66 0x6bc00d805b0341 0x27d403e81ba8037 0x7600c802b003a)) (q (w 0x7202dc51b0fb9 0x760158425127e 0x1d603a88510625 0x1a4203ec34905b5) (w 0x1c743ae8863010a 0x74015805b003e 0x76003802b01a2 0x44c3db801b10a9))))))) (q (q (q (q (q (q (w 0xd5c3ed8a45022e 0x1bbc34b84330d7e 0x7432f80948037 0x60200ec02b13ea) (w 0x1adc0008617011e 0x74015842500b7 0x2ccc485401d8032 0x23e000838d00b6)) (q (w 0x7a04ac2030085 0xe341ef80fb9602 0x502082c4b70db6 0x1de2084c1b70f4a) (w 0x7400c810901b2 0x4561c68b768213 0x7c08a8ad10ed9 0x641c683b30212))) (q (q (w 0x24dc1d64109803a 0x42600381088243 0x1864091c03b003d 0x42404780188253) (w 0x1824356401d803a 0x5bc3d9410982f2 0x7c43188bb1676 0x109449f80750826)) (q (w 0x1d7203ac51b0f26 0x1d1435a80750552 0x1d7203ac51b0f26 0x1d1435a871d001e) (w 0x6403a81ba801f 0x34401589f5003a 0x197c00d40758056 0xac03a86d70df2)))) (q (q (q (w 0x743dd840e8037 0x7200dc0190036 0x6e00d81490826 0xac212805b0031) (w 0xa24059401d8036 0x1d7c57e802b8366 0x23a02dc6e70e82 0x6600c801b003a)) (q (w 0x6e00c84270ef5 0x6c4fa878b0fa9 0x2dc40dd401d8032 0x1e2c00d89f500eb) (w 0xf4c0e8408f8032 0x1ec400a847b08ea 0xb8413240b3891e 0x111c1cb8437033e))) (q (q (w 0xcfc1a08865057a 0x2cc17982fb0676 0x106c18c8073002a 0x25c08d87b1091e) (w 0x1ad4396874f0eae 0x130400c878b0e8a 0xb4c19f401593ea 0xc16483e7062a)) (q (w 0x1ec42ec8076812f 0x278404b80730112 0x6400a8047003e 0x23c00d801d0aae) (w 0x5600d80190116 0x27d4004c0190011 0x5400c8427026a 0x2200ac01d0036))))) (q (q (q (q (w 0xf8c107401d8fa2 0x643ba801c80ef 0x54078401d802a 0x6400e84271516) (w 0x1dd400c878b076a 0x1f7200ec0150032 0x1e2c00a801d0f5e 0x1e5400440158032)) (q (w 0x6442f8015802a 0x226321874e803b 0x190c371408b8032 0x190c3a8408f8032) (w 0x2ce0d38046812f 0x7400a808b0032 0x743218732803b 0x1d200ac019002a))) (q (q (w 0x59c3a8401d8f16 0x6e00c878b0036 0x6400488930371 0x2200dc01b002a) (w 0x6e00c801b0eea 0x22f445b85090539 0x164429840759186 0x1e542b384f10a9e)) (q (w 0x84c04887bc81a3 0x34455086190696 0x1b6c01b86590502 0x1f444fa87950066) (w 0x4a2019cb830a9e 0xcc15285911542 0x1e54370869300ea 0x15dc4fa854f006e)))) (q (q (q (w 0x6e00a80190036 0x2600d85430011 0x23c00440338116 0x12ec07b863e806f) (w 0x21fc2a1825f0c8e 0xfe2a1803e8117 0x1240ef871303ad 0xb5c0a1827d16de)) (q (w 0xfc1af8371155a 0xa2423985430366 0x5400d8009006e 0xcc12e82590032) (w 0xdc0458a6b10fe 0x5400c80090066 0x150c00e40378036 0x6e41af803e803b))) (q (q (w 0xdc019801d0012 0x5600d80150032 0x6400a87750011 0x2457581ba8013) (w 0x1bdc32180190f16 0xaca004c0190012 0x2cbc0dd40158522 0x1e24392401b8032)) (q (w 0x6400d811b0e5a 0xce083876c803b 0xda200ec009003a 0x21e45b581c50a0a) (w 0x5c409680e7006f 0x343e787ad0db6 0x54071403f8012 0x1eb4004803f0dbe)))))) (q (q (q (q (q (w 0x15f436d40158f9e 0xf2c00a84e5001a 0x7408786dd0792 0x1a4c3708122802b) (w 0x5436f85290c32 0x22ec01b4015821e 0x5c42c9801f01ce 0x43c3e787ad001a)) (q (w 0x340808592806f 0x2413b80370e52 0xcc00e80150aaa 0x13841ff40158012) (w 0x7624988790ad2 0xaea019c00d051d 0xca01bc7a3100a 0x18aa01fc01b002a))) (q (q (w 0x141423782e706d2 0x124c00e88791112 0x234438e4049803e 0x6b446d408b803e) (w 0x22c0248091846a 0x3e007801e8093 0x35a045c1a701c1 0x54406584ed0a0e)) (q (w 0x1814111839101d6 0x14a42eb839b024a 0x7a43158aa106c2 0x22c39d86b50e8a) (w 0x19aa065c049001e 0x1054315828702de 0x1d5c0138acf054e 0x1cec00f820d0196)))) (q (q (q (w 0x1243ae800f0116 0x5400480190eca 0xc3e0400f807e 0xaec18e83a903ca) (w 0x15a4444850508de 0xe249801d10f2 0x129c024ca9b0e49 0x135c38b408b8a3a)) (q (w 0x7c001808b11a2 0x6442c382ba8007 0x6ac3aa81a7019a 0xaea001c0030122) (w 0xa045c2c509aa 0x129a001c0090032 0x50c0dd80918e9a 0xe1a065c0150032))) (q (q (w 0x5042f4878301b2 0x50c2eb839b00e6 0x1cfc0f4862306c2 0x33628e87330d4e) (w 0x188c153816f0ffd 0x1d240138acf082a 0x1ccc00f820d019a 0x6ec28e86bd0166)) (q (w 0x3c00180090032 0xe0658015007e 0x1d42013c4d5006d 0x6400780030f12) (w 0x341ab8b4a8007 0x134a001c0150006 0x41c6870d030a 0x2440a1400f8f3a))))) (q (q (q (q (w 0x61c59985a2806f 0xdc000870d001e 0x2400c81bb071a 0x24f201bc003002a) (w 0x741eb40918a52 0x2a1408c88b509b2 0x76249863d0d5e 0x18f410a83690145)) (q (w 0x1b3c57a8493003a 0x3400f8143010a 0x2400a8003006e 0x2ce2e280e08147) (w 0xe3405980911711 0x50c03c86250786 0x154c051802d15ea 0x3400a80190066))) (q (q (w 0xe0018009006e 0x340a18231003d 0xe01b80150006 0xc2ab87cf0035) (w 0x6e535810e801b 0x11c008809f003d 0x97c320801b00ba 0x1c8c0d982a504b2)) (q (w 0x45c089872d0d3e 0x7a008c2890236 0x8a410f8143018a 0x50413d817d015e) (w 0x341448011054a 0xc2ab87cf0032 0xb411a400d8012 0x152413d821d09a6)))) (q (q (q (w 0x6401f80150512 0xe00680030012 0xd8c237400d811e 0x2b0403986230592) (w 0x1ccc08d80470286 0x278425e84930e4a 0x463ba885f003e 0x217c00888930ee9)) (q (w 0x64001800d0112 0x5604583b08023 0x640018011012d 0x6442f80028023) (w 0x14c11a81348037 0x4400c80030036 0x1dbc0de87ae8037 0x4400c80030036))) (q (q (w 0xc00c80970012 0x6e14483ce8023 0x7c019c4bd0e0d 0x64001800d0022) (w 0xd8c2998622801b 0x2ab425e83090616 0x64001800d003e 0x1dd400180190c9a)) (q (w 0xa2001c0030032 0x190c00c80030ce6 0x3600180190dee 0x2600680090059) (w 0x19cc004877f01a5 0xe00380190006 0x124c0e2863d06d1 0x73c4a4801e8013)))))))) (q (q (q (q (q (q (q (w 0x1d0c1ba82030262 0x1032006c7c510e2 0xc22c800d02ca 0x14e42858368801b) (w 0xe243f940118f8a 0x6c41c5401981be 0xd941de892300e2 0x25a406c823d0746)) (q (w 0xda43df83ad148e 0xc22c80110032 0x27ec1c5400d801a 0x6622c80df0712) (w 0x6600c808106d1 0x34014c4251479 0x11fc2f2400d8006 0x291a01bc003005b))) (q (q (w 0x92417c403f814a 0x291c01f86a306ea 0xde001800d006e 0x37c1c485030715) (w 0xfe01b8003001a 0xdc01f870b06d1 0x2d02006c003001a 0x95400f86cf0f4e)) (q (w 0xde001800d0a7a 0x10fc240852b13a9 0x142c15d86550932 0x118422f80370a1a) (w 0x2f403740378006 0x50c1d68107021e 0x1b3c4e180310496 0x1ce415d801f134a)))) (q (q (q (w 0x142c2868541001a 0xde00180370a72 0x2bea01fc4690e51 0x7c44d86cf077e) (w 0x14f42858655057a 0x226c53640538006 0x6d401f805304aa 0xde0068351006e)) (q (w 0x188201fc0a10085 0x14e388805d0f7a 0x102c2e582db1575 0x14c01b800d06a2) (w 0x1cc21e810a806f 0xd1c2c989d70286 0x3fc00184610682 0x28241778037001a))) (q (q (w 0xde0018a49013a 0x1c4436f87f5003d 0x3fa01bc03700a7 0x954006801f0f4e) (w 0xde00180370a82 0x1b9c31c80f30b05 0x27454d80850dc2 0x1c8c14b872880bb)) (q (w 0x1da02ec05d0d3e 0x96c12b840b0b42 0x1e9c0ee83bb076e 0x1a6c31f89d709d2) (w 0x17438787130e32 0x17604e8a491482 0x83424d82f304e9 0x1cdc506800b065a))))) (q (q (q (q (w 0x7c02e85c30e22 0x3401b8a411492 0xd1c05c400b8006 0x1762c4871e806f) (w 0xdc037c7190db6 0x13c39e40378d96 0x1314376404f8dbe 0x208439440718dba)) (q (w 0x1e62c4872e80ef 0x1bc03880771042 0x2c01bc04f006e 0x83401f400b801a) (w 0x2c1688036809f 0x1b8a005c003001a 0x26c19e400d8562 0x3600688210006))) (q (q (w 0x252c491875b1021 0xb3c36d83490c32 0xb4437683e50816 0xb44410871e806f) (w 0x2c00680370036 0xac4392400d8006 0xde006800b0037 0x134424a846508f9)) (q (w 0xda430f406f899e 0x6cc101820b00de 0x1b74168872f059e 0x214067406f803e) (w 0x1c3c391809b003e 0x1b74168872f0512 0x2c01b806f0e4e 0x3c2006c00d0006)))) (q (q (q (w 0x3400583591042 0x2b0a005c00b0036 0x2a6c38c820d05a2 0x3400180f1003e) (w 0x1ac394400b8016 0x2c34f87230e1e 0x21c2005c053001a 0x116434986e1012a)) (q (w 0x1efc1ed400d803e 0xde0d489b48037 0x3400188cd0035 0x7c580872b0006) (w 0x1f241d6400d8006 0xa4001405392d2 0x223c3f7406b801a 0x140c36d8321020a))) (q (q (w 0x169415f838a80df 0xf7a038c50309fe 0x25a401684e10682 0x34035806e80ef) (w 0x84400f400d8006 0x3ec37386930dc2 0xa2006c00b001a 0x6a035c459015a)) (q (w 0xc005806b01f2 0x6c01b8ad080d7 0x1c7c27e8b2508b2 0x2c035815f00df) (w 0x86a035c00d0006 0xc3c5114081887a 0x29242ff8ae50113 0x2642045c1951412)))))) (q (q (q (q (q (w 0x2e3452481870112 0x22a044c4611412 0xaea045c3471482 0x364083889111ae) (w 0xf7c1c18a450286 0x2c00f80850116 0x5d4010408b8006 0x2042ff805f00ce)) (q (w 0xd441a381950d66 0x10944b080310682 0x86001845f1332 0x15c0288b630aa1) (w 0xc1402f83dd02ea 0x322028cafd0bfe 0x1f9412a819b0896 0x204028820d0f4e))) (q (q (w 0x26644b0801f0d66 0xf7c005838f0006 0x214018845f0042 0x22c212800b003e) (w 0x50a010c00300d6 0x844d240518f6a 0x1ac001808b084a 0x694466803c8043)) (q (w 0xfa01ec74d08be 0x21410686d50e8e 0xf4033c01f00af 0x22140d2403d8006) (w 0x6542ff801f010a 0x3401e8067006e 0xf6005802100d6 0x40a033c6b300c9)))) (q (q (q (w 0x17c033408181b6 0xc22f842500a2 0x1ac01e801f010a 0x3400f80570016) (w 0x20452240518042 0x1d7c033864b008a 0x15c21286ad0e82 0xf4028801f131e)) (q (w 0x3400580030042 0x29244eb402180d6 0xf623080890a56 0xc3c51189c30a81) (w 0x2e3434e830f08d6 0xf601e803713f6 0x275a028c71900ba 0x16454c8569094a))) (q (q (w 0x10944b087191332 0x14402e84250a6a 0xc03580210e32 0xaea010c00d0016) (w 0x6a41ad85df024e 0xc3c168872b00d2 0x1e743c281eb0606 0x28f2028c42312c2)) (q (w 0x16600f808500ee 0x7a033c2d10005 0x26c00f805700b6 0xc02c806700a2) (w 0x146005800d0042 0xe343b683b315a1 0x1c438f84fd164a 0x1c64168805c80af))))) (q (q (q (q (w 0x34010805100ae 0x1b8a006c00b0006 0x86001809b03aa 0x9a407681a304a5) (w 0x17c1128a1b0bd2 0x198a028c35306da 0x147c04280511256 0x22ec3114051803e)) (q (w 0x292450d84a106de 0x74c02884651246 0x3d400f851f160a 0x26c5c681bb084e) (w 0x462028c0030042 0x41c15d83dd063e 0x7f431182030286 0x147c58281d31176))) (q (q (w 0x4742bc82bb080a 0x6ec00f8085084e 0x14401080030136 0x13a010c00b001a) (w 0x1cfc00f8051810a 0x34010851f1686 0x86001809b0376 0x8438a84290db5)) (q (w 0x23343b6400d801a 0x1db408388308043 0x36005800d071a 0x31c5c688850319) (w 0xdc10186210cc2 0x3d443880110926 0x46001802908b2 0x5142d380d900a5)))) (q (q (q (w 0x2c008801f0b86 0x13a008c00d0006 0x7c2e1801f0e62 0x4600680110e6e) (w 0x1b7c00884290e65 0x4543884011801a 0x340058011003e 0x14f4099884a8017)) (q (w 0x12b41c183a50936 0xaec22a850b1132 0x8a006c9150a6a 0x13ba008c38d0c8a) (w 0x2932011c00509ee 0x19d2014c01f0e56 0x16b4536404f8852 0x159c32985050a5e))) (q (q (w 0x1a1c1528281050e 0x1a0c257868680a7 0x16e3b088d880af 0x1a3202ec34b05b5) (w 0x186a02fc68714ea 0x7dc394405d80ba 0x143c2df406794ea 0x1b72035c53d0a82)) (q (w 0x1b7c37186ed0d52 0x12f401986f680e3 0x1b5c00586748067 0x1b6c25f88b300ef) (w 0x19c026875e8103 0x274c45383a8809b 0x5ec084406788a6 0x2b74140877c810b))))))) (q (q (q (q (w 0x1a92044c6770d0e 0x10a2045c1870302 0xc341867500ae 0x19d403f867e80af) (w 0x1bfa03fc6870cee 0x14055408f8f5e 0x24604d81d4800b 0xaea04ac0bb081d)) (q (w 0x89a04bc11d088a 0xc343867715c6 0xc5718168813f 0x26c06a40a18126) (w 0x2a2051c01f0142 0x28404d86f70a3e 0x28448b805a814b 0x13202dc4271516))) (q (q (w 0x109c54580a10136 0x147c369404d803e 0x1fc00f804d1686 0x2a2c05180a500b6) (w 0x26c314405b884e 0xb44050407f8142 0x45c686948153 0x1cc01f40ab834e)) (q (w 0x1b9c10686e1007f 0xc340a5801f0dae 0x2b637686dd07ca 0x2ac05687550d29) (w 0x69c33a86df0152 0x2a2055c05b0eea 0x69c18340a980b6 0x186c3c18026815b)))) (q (q (q (w 0x51c1fb80d91582 0x7c33b86f30de2 0xde426e8026815f 0x2ce08d87710676) (w 0x2cc043815b0c59 0x1e408d830d003e 0x2b40d3875500d2 0x1e600f820d0366)) (q (w 0x2bc03c85890e79 0x16c05480ab015a 0x1cc01386d080f3 0x1ca41fb878f01b2) (w 0x7c05780790e6e 0x9e055805b015a 0x9c34385890d19 0x2ac02d80ad015e))) (q (q (w 0x1da424240278152 0xae43c181e30c5a 0x1a343a3803f05fe 0x2bc10681b3041a) (w 0x2a4056801f0eea 0x1e6013805b0156 0x1e3c03987830da1 0x1e434387370e52)) (q (w 0x2ac05680af004e 0x9e049801f00b6 0x188a02dc0a1012a 0x1e4420782e706c2) (w 0x294051804d0a3e 0x7c2138a8b00b6 0x28c052805f004e 0x26c01f00b6))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,14698537099),(1,2031647),(2,76473745650164371224649842),(3,33),(4,9335137998011188256882),(5,8265069147022619312159),(6,9335174026812368634075),(7,124259512475762),(8,1121523315909550194),(9,67077927739495),(10,113813144911986),(11,88860106484765013867577384),(12,1139547611097522321),(13,76171514199764863850594419),(14,76473450479735146085220466),(15,46),(16,986350992704659470),(17,8338860649461973041266),(18,75264524642054431891218464),(19,1080993118219264032),(20,9187564043224971362415),(21,2535603292284119936378569713074208),(22,1121528813870252146),(23,1121522763401855126),(24,16712073369),(25,69521277971268295186571296),(27,15571148935),(28,62264992723753242454122522),(29,272377034186562443665748516881),(30,76473745627646923380473934),(31,354084100385299736032576798751),(32,9298140911125527789599),(33,2231312664056356490545854004060174),(35,126452830773345),(36,569518308291935531589676826655),(37,123615579857358102141861919),(38,8855495627750746513440),(39,63229301415966),(40,279807698028239979279261368351),(41,5132043908949013103528718140440606),(42,16912711741),(43,136355549855859),(44,5050916748231747758975322532610079),(46,43525498965726702663368735),(47,76171181365643433117745182),(48,8486204891525504294926),(49,936862535705043083),(50,1080984316354281584),(51,76473745650166570784800975),(52,9298240006262598221958),(53,75264524583556023233904730),(54,120410080518291),(55,2810232856299990922462145360452557907566223392),(56,76170813146921715617972271),(58,9335169526511544615068),(59,1008919573611102240),(61,4501514517373174276113),(62,4058720588812813328401),(63,113807373246529),(64,123159127212079),(65,1008889885522255936),(66,131945757794339),(68,76473745650100588542951454),(69,9187564043220945027206),(70,170157800778005888907665418252958143086617),(71,1121528264315945078),(72,136896916078695),(73,1892559),(75,9298280541961671827571),(76,136905305669750),(77,2039931),(78,16711999641),(79,1117024664419254319),(80,2031823),(81,1080990368298590266),(82,1080990368298590272),(83,64878904205371),(90,2028471242300489109506482273075206),(91,128656753188978),(95,1080949682140479536),(96,69823509790965174181945374),(97,8043460538849089028127),(111,1121528813870252205),(112,1117024664419352673),(115,9335137993613074735218),(119,15101231249),(122,139104396075234),(126,39881018352019772192298728357137604640),(136,927827290380279867),(143,136903493304434),(144,115450868654094),(160,17594266632214),(161,17594266632206),(171,1058472921126355058),(176,1139547610090717298),(187,1121526615115620416),(193,8338914685510407348327),(195,124804368777350),(197,14905419600110310195234),(203,1013430323151782033),(204,194621209362531),(206,255045873156951779398740230154),(207,16617317561419300461217300369379508230),(211,1695879),(213,132506923425997),(217,562985691509030944),(221,8188248174),(223,67078128787503),(228,579425456121722852350888656960),(230,1085494515131949201),(234,67077927714919),(237,294662978610349518316584165390),(250,18278953995427402691493735433433858082),(251,37782289463144991374442527),(255,1035941172181123102),(275,549504033309073455),(277,139104932995279),(279,20771662185251023817211120256314605640),(282,15705358563),(283,1080977166776803392),(288,15089702383366206349318),(291,14942074387581001416719),(294,14351832620417824284678),(295,131955220938833),(296,15052993577442018426905),(305,6678442016945168629896),(310,131951865233469),(311,144132232251121683),(330,123315045737123898165157920),(336,4612167939325604216858),(337,35738154893360),(338,35738154893344),(339,35738154827808),(352,1085496716705276043),(355,941305654340608032),(360,16980582514),(365,4058644027619148029969),(369,1085466478122246174),(371,211686776753045521),(374,128647155802155),(392,752161614064861198),(397,4058720588815833235470),(407,495439944778039310),(408,119851062648859),(409,13892501614),(410,16711852146),(430,9335174030111239102689),(437,132506588029042),(438,139104395567261),(448,1085497266461343889),(452,1085494517749325969),(453,9187564043223227007144),(454,14698569842),(479,360331405596942367),(506,126457931768014),(510,131957100494959),(517,53332488618016),(530,15705333875),(531,15436898419),(540,139100368904306),(541,3947959048583220944910),(547,53332220182560),(555,1139543210903052318),(557,414381199000559647),(571,623994323983012571395736059946),(574,136902889504882),(577,9298244509318241714379),(596,623994320736079376242646048800),(618,14295416946),(626,1080983764852793371),(628,508960090113048608),(648,1121528814071357554),(659,292764765259038737),(660,15100780689),(666,136904701657289),(667,37783433350432045056516122),(675,1116976276981882910),(687,563017030879117372),(689,927784406339502094),(690,1053962723623813324),(696,1121528264047370354),(697,53332488683552),(704,3947959051882494025745),(707,132505044328587),(713,119860592492571),(714,69521277867667910765576223),(728,1765477032613789798),(732,3350823),(738,14697947250),(740,80273610948638),(742,1837534626651717734),(744,1080977167783157775),(756,1035908187906162790),(757,3219811),(758,1116976274834137118),(761,16175079636),(766,76171514195260713998024819),(769,810742502202245148),(771,954876934013198478),(773,1062974317032202355),(810,119860996128883),(811,481918149437308975),(814,8634004010904221769771),(836,72540862343634613392629774),(840,4169459592354651783182),(848,981864992377716826),(850,1121528813870399654),(856,5755672413811272572942),(861,1134987379708313724),(870,1085491219280551951),(871,113259361722383),(873,623991297203883063285142380576),(884,76170812646958381748576288),(894,1053962163867500591),(895,16711073902),(901,1121528813870293106),(938,1204338),(944,119860660609139),(947,1139547610090455154),(951,131956832059503),(955,4058499894839557218321),(956,14698070130),(961,1058459725644046478),(966,1035941171979771982),(968,1035947767907999771),(974,124259511984242),(975,8255332382),(976,1121530463741853896),(979,508942495779250208),(984,409860003831472142),(986,131951865233435),(987,481917598943272974),(988,129208119345182),(991,9298280541963484291187),(997,292766415130460189),(1003,80273610948672),(1005,113253993013263),(1011,436884901942657053),(1032,98967590600762),(1037,126457662529566),(1038,16912441374),(1042,113257147269167),(1046,98967590600734),(1055,16108044399),(1066,4058765613814977445902),(1074,132505379938511),(1081,127001244287006),(1085,644075223075119146),(1086,123709286916241),(1090,129207314391179),(1097,16175079631),(1102,131951059410991),(1114,132506252378321),(1128,355810211233259546),(1135,15704481822),(1144,1080987619922919581),(1148,113253992890390),(1153,8043708236830674903072),(1169,16712081577),(1170,1139547606466494494),(1187,1139547611097038878),(1189,1121528812594897041),(1194,981870482821472270),(1216,15101231311),(1228,9335174029561348849864),(1234,136904768807138),(1247,10133684248),(1260,136905372401833),(1261,9187564032779745624237),(1264,128658296397871),(1274,15704481907),(1277,139104932921525),(1279,581655),(1281,139103992914077),(1284,1892487),(1288,76171514199766512648708300),(1299,3579078210304491118609),(1300,1085495067438088337),(1312,16711999657),(1316,16980582581),(1318,128656685785135),(1329,562985691509096480),(1333,15100780697),(1338,4612194960923368480800),(1349,129207784661199),(1355,139103993036973),(1360,15100747921),(1366,126457662529583),(1372,131955220668463),(1378,981897972759781408),(1383,3947895998188370518033),(1390,508942496047685664),(1393,136354877857822),(1406,1080992560945946667),(1408,113253590360079),(1410,1053968764628787306),(1413,14630739998),(1421,981883686357368922),(1423,594277109446578018561850343455),(1429,1135026961186545691),(1430,1085481873164558512),(1441,1080990362393010288),(1477,119857236893723),(1478,1794195)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2387273 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x9c02dc5711301 0x1c049804d0142 0x26c00986f6804f 0x405081a700ca) (w 0x19c1c785e88027 0x89c00081a70a3e 0x19400f80270136 0x4c00080a1034e)) (q (w 0x1fc28f86e8809b 0x19400f8013009a 0xcca009c001034e 0x1e9a026c027107e) (w 0xa9c141828503ea 0x8340e986a70e7e 0x1345a18b050a3e 0x28c00f8027107e))) (q (q (w 0x23c050404d814a 0x1e740c185e880cb 0x9c11a81a70002 0x87437e4067809a) (w 0x13411a801f0ece 0x62a03cc0a1004e 0x21540fd82470412 0x2c422d407f833a)) (q (w 0xcc40a086f10dae 0x157c146828b00fe 0x1e4380848b07ca 0x1bc405b87d7008a) (w 0x1bdc37c82ed0de6 0x1b5c34b86f50df6 0x20fc05081a70136 0x1340328067003e)))) (q (q (q (w 0x140b04079804e 0x284043c235000b 0xd341178572811f 0x122c1f2840b069e) (w 0x1b7c36e808f0dda 0x148c37086e50dce 0x23a04ac0a10136 0x1d62047c027009a)) (q (w 0xc0430340a38366 0x5607484d5002a 0x1fc00a826f0ca1 0x1cc3a386b9008a) (w 0x18b410681d303fa 0xa9c1418285159e 0x29d400f820d1656 0x7c41f81a70952))) (q (q (w 0x23c05186d3016e 0x1e404a801f041a 0x9c026806500ce 0x14150875e802b) (w 0x5457e875309ca 0x1940338079012a 0x9c11a80a1003e 0x143464015809a)) (q (w 0x19d433b868714ea 0x28411a804d002a 0x16049801f004e 0xeb200ac093011d) (w 0x103c1cf83610186 0x7c3b085fd0f42 0x5400280130142 0x24c04340138126))))) (q (q (q (q (w 0x4c02d80a0802b 0x132002c093000a 0x5402f40138126 0x1433a86770026) (w 0x1c00f80270142 0x1b8c28f8070800b 0x14115801f1516 0x1aea009c0a1084e)) (q (w 0x1cc1608783012e 0x12f401d87b10c5a 0x1ae43a3872f0ea2 0x7c54581a70e02) (w 0x28421380050456 0x9e0ea86f6802b 0x125424b806b0575 0x187c514838108ca))) (q (q (w 0xa94101820b04aa 0x1400f81b303ee 0xcc01382890142 0x7c5458013002a) (w 0x4e21380a10136 0x7c00989e10dfd 0x8ac00240158142 0x1b403040338142)) (q (w 0xd5417e833b00e6 0x5428f85e9012e 0x1405081a70002 0x1e4429b40018066) (w 0x147c58286e30ea2 0xcc0008027002a 0x26c00f801313c2 0xfc19d40018142)))) (q (q (q (w 0xd8c51484830406 0x1b5c25c803b0c32 0x7c34986e10dca 0x604980008027) (w 0xb140c380230761 0x69c23e87550b0e 0x560d580a1000a 0x3a011c001000a)) (q (w 0xcd44a5400f846a 0xec23386191022 0x1a4c28889e10026 0x7c01986d70dc2) (w 0x2842009c0a1000a 0x40094027866a 0x18c31640138046 0x1c0435d8759159e))) (q (q (w 0x18c513861a8077 0xd5437986f10fae 0x3c00980b7004e 0x1400080330046) (w 0xfe00f80a1034e 0x276c30f82030eed 0x1a8458d81d300c6 0x1161aa82b90e4e)) (q (w 0x1cc1018b2d0675 0x1361aa81430366 0x13408d89230089 0x9c1aa803b007e) (w 0x3c2888013016e 0x69c019802313c2 0x4002801f0142 0x24405040018126)))))) (q (q (q (q (q (w 0x7c0008683097a 0x4e0028015001f 0x184c19d820b10f5 0x21942e480630602) (w 0x87408f80b7004e 0xcc34682890cae 0x4c34281d3001e 0x7c0d38683097a)) (q (w 0x19dc33a80a1000a 0x1444980930002 0x17145854001800e 0x23e44ff83be800b) (w 0x8dc00086ef0cee 0x400f800f8de6 0x563f386528027 0x8e2308a031249))) (q (q (w 0x27ec5208a031059 0x147c34180150046 0x3f4345820d0376 0x1a1c33f867b068e) (w 0x4c00580810a9e 0x17c000801f1572 0x2ae404080130016 0x38200ac001003e)) (q (w 0x17a011c09f000a 0x19fc3dc80230112 0x54009800b0cea 0x56000801f1572) (w 0x16e43d3825b002d 0xc5c274820d04a2 0x41a383fd1332 0x1a0c01885350c62)))) (q (q (q (w 0x1a2c34681bb0a3e 0x7c0e980fd14ea 0x1a1c33f8685068e 0x4c00586810cf6) (w 0xff44fa842500ee 0x3a009c001002a 0x400a83fd0016 0x224345400f803e)) (q (w 0xd1c53a80fd0d1a 0x19ec343867f11be 0x7c00786750cee 0x3e00080150026) (w 0x4e000865d0db5 0x436d8111054d 0x5e2b880ee802b 0x1b5c33b87db0d61))) (q (q (w 0x26402b40238002 0x1bdc39f8050804f 0x147c5a1878d0d06 0x7c000876f004e) (w 0x1ec1398adc804f 0x2a8436786130d22 0x1a1c02f80530bda 0x1a0c33a86770cf6)) (q (w 0x43b7800f0006 0x1dbc37f8027003e 0xc57140318002 0x863ed80208067) (w 0xe3401dc3f5081d 0x9e0078001004e 0x7c01fc0011589 0x16543c64045804e))))) (q (q (q (q (w 0x13600f80010a3e 0xcc0268017001d 0xe2026c0270062 0x188a01cc0010b26) (w 0xe40ed879105ce 0x9c018876f049e 0x7c02686cf113a 0x1b3c0ed40278002)) (q (w 0x147c1068017049e 0x9c341867b0d0e 0x3c0188033008a 0x5e00f80010ede) (w 0x9e3cf87b911bd 0x7c0018677044e 0x1bfc0018687002e 0xc6000801f1572))) (q (q (w 0x17b432982870545 0x10ea01ccaa10a52 0x83443980390d9e 0x19d433b867b0a36) (w 0x3c000868b0d0e 0x7c0018031002e 0x8e29480228073 0x1162948b8d032d)) (q (w 0x1b8433a8b010085 0x13610680010d26 0x1545248a970c05 0x13456e8281050e) (w 0x8c2948a410af6 0x21f41b38564809b 0x1460078001081e 0x433a8b0112a9)))) (q (q (q (w 0xa1c468865280a7 0x540298b8b15ba 0x8c106804d00a2 0xc400f80170a52) (w 0x1bba00ac00f0072 0x8e000867700ba 0x1a4c37080430ce9 0x4367889d0af6)) (q (w 0x1a40c3800c8087 0x2e3444280170072 0x240a006c0171412 0x15ec32a82bd065e) (w 0x1c5a026c0010d9e 0x34342862505b6 0x23c4127804d0f6e 0x8c021841302e6))) (q (q (w 0x27400a889d0d9e 0xc42bd80170002 0x56007801f0072 0x304025801308ed) (w 0x2b140cc820d010a 0x173416881570bd6 0x10cc00080110b62 0x148c0188575002e)) (q (w 0x54007801f0072 0x3444e80be8023 0x4400f800f008a 0x1ed4136827c801b) (w 0x1b9c2ba800f0a52 0x440068afd0062 0xc42bd8689003e 0x4400f85d10d0e))))))) (q (q (q (q (q (w 0x1a1c00f8b1f0002 0x400886e70e32 0xcc0ff400d800e 0x237a007c0010006) (w 0x1e7c585881d003a 0xd413182e3001e 0x1a2c000804701ca 0xc0068a6b0cfe)) (q (w 0x1a2c28d80a6801f 0xc000867b0cea 0x19d4015868c8023 0x4e00186770d02) (w 0x4c21c836d1059 0x44439801f03a6 0xc00781cd0cea 0xc0078027001a))) (q (q (w 0x3d400480e6801f 0x6ec3cf881d11be 0x4006881b0066 0xb1c1c440098006) (w 0x4c21c836d105a 0x4628d887303a6 0x104c33f85470d16 0x19ec00f84bf0376)) (q (w 0x19d400480270002 0x3e0078003001a 0x19ec25f80110375 0x1a2c00680270002) (w 0x19fc2a38009003e 0x19d4007816b02de 0x1e7c00240098006 0x1a2c33f80470376)))) (q (q (q (w 0xc000881b0066 0x29ac2f68526800b 0x184c33b801f000a 0x21ca002c0030012) (w 0x1a2c0dd851b0b02 0x12fc00280270cea 0x19dc00f80010cf6 0x1600180090c26)) (q (w 0x19ea004c5ed0f95 0x3e0008003037e 0x3440e807511bd 0xcc0078003000a) (w 0x1de45c54011803e 0x21cc07481d304fa 0xa1c345800f0a36 0x9c33a86770ca6))) (q (q (w 0x7c00880090006 0x19dc33a80050ca6 0x2a001c0070006 0x276401740058002) (w 0x1bfa005c26b0013 0x22007c001155a 0x26006826b01d2 0x3e001800f003d)) (q (w 0x722004c0090005 0x2d4380839d01ea 0xa5421383f1068a 0x1de42f384470ae6) (w 0xcc41268241033e 0x36406e8117021a 0x23e446880830636 0x1a5c36b8aad001a))))) (q (q (q (q (w 0x1f6c37986ef0dea 0x82008c63b0002 0x26c00480110a3e 0x7c55680050dee) (w 0x1401f80030002 0x26000801f155a 0xec00683830be5 0x147c37180490002)) (q (w 0x3c1b580010f1a 0x26004801f001a 0xc000881b0dfd 0x26fc005400f8012) (w 0x8140d9400b8c62 0x19bc531825b011a 0x147c168868d0d02 0x19dc33a867f001e))) (q (q (w 0x2c34180010cf6 0x340018009003e 0x440d804e8017 0x34005836b0d06) (w 0x209403e40098012 0x6430d80010dde 0x2400f86f3001a 0x182c4d2400b8006)) (q (w 0x1bc45c6801b0116 0x11640bb80370f62 0xc44352400f801a 0x2c007842505da) (w 0x20400687db104a 0x40018009003e 0xf42c985628017 0x1b3c0028a4d097e)))) (q (q (q (w 0x400f800d0032 0x3e00580030012 0x10425f806f0e21 0x204005800f000a) (w 0x240018001003e 0x16401f400b801a 0x7c01480050dde 0xc00680010016)) (q (w 0x12841c540018012 0x11644fd892306ba 0x1efc3668120800b 0x4002801f081e) (w 0x1600680030012 0x1438588b50059 0x3400480030002 0x251c22b80de8003))) (q (w 0x943464005801a 0xc004800d000a 0x1c00086770cea 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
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
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z887 := (m.upC 17 0 [16, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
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
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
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
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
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
  intro h91 h95 h97 h107 h108 h110 h114 h184
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u184 := posOk (f:=f) (i:=184) ((endpointIff z 55 (by decide)).mpr h184)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u27 := (R u91 Z1341 91)
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u206 := (R u184 Z3826 184)
  have u210 := (R u184 Z3828 184)
  have u211 := (R u184 Z3829 184)
  have u212 := (R u211 Z3830 211)
  have u214 := (R u184 Z3831 184)
  have u185 := (R Z3839 u212 212)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3862 u212 212)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u96 := (R u127 (R u95 (R u91 Z1586 91) 95) 127)
  have u93 := (R u127 (R u95 (R u91 Z1592 91) 95) 127)
  have u87 := (R u127 (R u95 (R u91 Z1597 91) 95) 127)
  have u79 := (R u127 (R u95 (R u91 Z1598 91) 95) 127)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3397 u213 213)
  have u140 := (R Z3434 u209 209)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have u167 := (R Z3680 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3761 u212 212)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have good : Claims4 f s2387273 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R Z1155 u31 31) u151 151),Z2446,Z3848⟩,⟨Z317,Z1500,(R (R Z2748 u119 119) u125 125),(R Z3973 u79 79)⟩,⟨(R Z615 u108 108),Z1882,Z2994,(R Z4078 u96 96)⟩,⟨(R u82 (R u65 Z859 65) 82),(R Z2088 u43 43),(R (R u63 (R Z3247 u31 31) 63) u191 191),(R u82 (R u65 Z859 65) 82)⟩⟩,⟨⟨(R u65 Z115 65),(R u91 Z1265 91),Z2513,Z3909⟩,⟨Z401,Z1617,Z2794,Z3998⟩,⟨Z653,(R u98 Z1938 98),(R (R Z3042 u27 27) u43 43),Z4124⟩,⟨(R Z941 u27 27),(R u98 Z2152 98),Z3328,(R Z941 u27 27)⟩⟩,⟨⟨(R Z190 u66 66),(R u82 Z1334 82),Z2630,Z3930⟩,⟨(R u65 Z446 65),(R Z1768 u43 43),Z2859,(R Z4020 u87 87)⟩,⟨(R (R Z747 u31 31) u143 143),Z2011,(R (R (R Z3122 u108 108) u123 123) u128 128),Z4145⟩,⟨(R u82 Z1007 82),Z2276,Z3560,(R u82 Z1007 82)⟩⟩,⟨⟨(R u65 Z239 65),(R Z1418 u27 27),Z2682,Z3952⟩,⟨(R u91 Z541 91),(R u34 Z1813 34),Z2946,(R Z4057 u93 93)⟩,⟨Z791,Z2046,Z3221,Z4165⟩,⟨(R u18 Z1081 18),Z2330,Z3725,(R u18 Z1081 18)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1189,(R Z2458 u176 176),Z3857⟩,⟨Z333,Z1504,Z2753,(R Z3978 u79 79)⟩,⟨Z619,Z1892,Z3001,Z4093⟩,⟨(R u18 Z887 18),Z2096,(R u63 Z3268 63),(R u18 Z887 18)⟩⟩,⟨⟨(R u65 Z127 65),(R u18 Z1290 18),(R (R Z2539 u97 97) u114 114),Z3915⟩,⟨Z405,(R (R Z1631 u31 31) u160 160),(R Z2804 u114 114),Z4006⟩,⟨(R (R Z670 u79 79) u93 93),Z1958,Z3081,Z4129⟩,⟨(R u91 Z963 91),(R (R (R (R u107 Z2217 107) u108 108) u111 111) u123 123),Z3488,(R u91 Z963 91)⟩⟩,⟨⟨(R u1 Z206 1),(R u95 (R u91 Z1372 91) 95),(R (R Z2645 u119 119) u123 123),Z3935⟩,⟨(R u65 Z452 65),Z1779,(R (R Z2906 u119 119) u128 128),(R Z4026 u87 87)⟩,⟨Z777,Z2020,(R u63 Z3128 63),Z4153⟩,⟨(R u82 Z1011 82),Z2286,Z3613,(R u82 Z1011 82)⟩⟩,⟨⟨Z281,(R u91 Z1429 91),Z2692,Z3958⟩,⟨(R u107 (R u91 Z548 91) 107),(R u98 Z1829 98),(R (R Z2959 u123 123) u125 125),(R Z4062 u93 93)⟩,⟨Z797,Z2053,(R (R (R Z3227 u110 110) u125 125) u128 128),Z797⟩,⟨(R u82 Z1107 82),Z2339,Z3756,(R u82 Z1107 82)⟩⟩⟩,⟨⟨⟨Z88,Z1197,(R (R (R Z2483 u108 108) u110 110) u111 111),Z3896⟩,⟨(R Z377 u136 136),Z1513,Z2779,(R Z3982 u87 87)⟩,⟨Z628,(R Z1900 u97 97),Z3010,Z4105⟩,⟨(R u82 Z903 82),(R u107 Z2106 107),(R u63 Z3272 63),(R u82 Z903 82)⟩⟩,⟨⟨(R Z164 u2 2),(R u82 Z1316 82),(R u34 (R u18 Z2561 18) 34),(R Z3919 u79 79)⟩,⟨(R u1 Z421 1),(R u34 (R u1 Z1669 1) 34),(R u63 Z2814 63),Z4011⟩,⟨Z700,(R Z1984 u167 167),(R Z3093 u188 188),Z4133⟩,⟨(R u18 Z972 18),(R (R (R (R u107 Z2221 107) u108 108) u111 111) u123 123),Z3495,(R u18 Z972 18)⟩⟩,⟨⟨(R u65 Z225 65),(R u95 (R u91 Z1384 91) 95),Z2653,Z3939⟩,⟨Z498,(R u107 Z1789 107),(R (R Z2910 u119 119) u128 128),(R Z4031 u87 87)⟩,⟨Z781,Z2031,(R u63 Z3138 63),Z4157⟩,⟨Z1032,(R Z2300 u173 173),Z3637,Z1032⟩⟩,⟨⟨(R Z296 u66 66),Z1455,(R Z2699 u114 114),(R Z3962 u79 79)⟩,⟨Z574,(R Z1850 u108 108),Z2965,(R Z4069 u96 96)⟩,⟨Z821,Z2057,(R u63 Z3234 63),Z821⟩,⟨(R u82 Z1119 82),Z2354,Z3774,(R u82 Z1119 82)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z1229 u87 87) u96 96),Z2488,(R Z3902 u93 93)⟩,⟨Z395,Z1545,Z2787,(R Z3988 u96 96)⟩,⟨Z633,(R u34 Z1906 34),(R Z3017 u114 114),Z4110⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R u34 Z2122 34),Z3318,(R (R u82 (R Z916 u66 66) 82) u114 114)⟩⟩,⟨⟨Z175,(R u82 Z1325 82),(R Z2616 u179 179),(R Z3924 u93 93)⟩,⟨(R u65 Z437 65),(R u98 Z1739 98),(R u63 Z2821 63),Z4015⟩,⟨(R Z720 u110 110),(R Z2006 u111 111),(R (R (R Z3118 u108 108) u123 123) u128 128),Z4138⟩,⟨(R u18 Z985 18),Z2240,Z3506,(R u18 Z985 18)⟩⟩,⟨⟨(R u65 Z232 65),Z1407,Z2678,(R Z3945 u93 93)⟩,⟨Z512,(R Z1795 u97 97),Z2928,(R Z4051 u93 93)⟩,⟨Z785,Z2042,(R Z3198 u190 190),Z4161⟩,⟨Z1059,(R (R Z2324 u110 110) u111 111),Z3644,Z1059⟩⟩,⟨⟨Z309,(R (R Z1469 u31 31) u157 157),(R Z2724 u181 181),(R Z3967 u79 79)⟩,⟨Z599,Z1867,Z2972,(R Z4074 u96 96)⟩,⟨(R u18 (R u1 Z833 1) 18),Z2063,(R u63 Z3239 63),(R u18 (R u1 Z833 1) 18)⟩,⟨Z1139,(R u63 Z2396 63),Z3813,Z1139⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1182,Z2448,Z3850⟩,⟨Z318,Z1501,(R Z2749 u119 119),(R Z3975 u79 79)⟩,⟨(R Z616 u108 108),Z1886,Z2995,Z4079⟩,⟨(R u82 (R u65 Z862 65) 82),(R u107 Z2091 107),(R u63 Z3265 63),(R u82 (R u65 Z862 65) 82)⟩⟩,⟨⟨(R u65 Z118 65),(R u91 Z1277 91),Z2525,Z3912⟩,⟨Z402,(R (R Z1628 u31 31) u160 160),Z2795,Z3999⟩,⟨(R (R Z665 u79 79) u93 93),(R u98 Z1943 98),Z3071,Z4125⟩,⟨(R u91 Z951 91),(R u98 Z2163 98),Z3352,(R u91 Z951 91)⟩⟩,⟨⟨(R Z191 u66 66),(R u95 (R u91 Z1368 91) 95),(R (R Z2641 u119 119) u123 123),Z3931⟩,⟨(R u65 Z447 65),(R Z1770 u43 43),Z2869,(R Z4022 u87 87)⟩,⟨(R (R Z748 u31 31) u143 143),Z2013,(R u63 Z3125 63),Z4147⟩,⟨(R u82 Z1008 82),Z2281,Z3582,(R u82 Z1008 82)⟩⟩,⟨⟨Z244,(R u91 Z1423 91),Z2683,Z3955⟩,⟨(R u107 Z542 107),(R u34 Z1814 34),Z2947,(R Z4059 u93 93)⟩,⟨Z793,Z2047,(R (R (R Z3224 u110 110) u125 125) u128 128),Z4166⟩,⟨(R u18 Z1083 18),Z2331,Z3726,(R u18 Z1083 18)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1190,(R Z2459 u176 176),Z3866⟩,⟨(R (R Z347 u79 79) u87 87),Z1507,Z2755,(R Z3979 u79 79)⟩,⟨Z620,Z1893,Z3003,Z4095⟩,⟨(R u18 (R Z900 u2 2) 18),Z2100,(R u63 Z3269 63),(R u18 (R Z900 u2 2) 18)⟩⟩,⟨⟨(R u65 Z128 65),(R u18 Z1297 18),(R u34 (R u18 Z2551 18) 34),Z3916⟩,⟨(R u1 Z411 1),(R u34 (R u1 Z1663 1) 34),(R Z2805 u114 114),Z4008⟩,⟨Z671,(R Z1979 u167 167),Z3085,Z4130⟩,⟨(R Z966 u87 87),(R (R (R u107 Z2218 107) u108 108) u111 111),Z3489,(R Z966 u87 87)⟩⟩,⟨⟨(R u1 Z211 1),(R u95 (R u91 Z1373 91) 95),(R (R Z2646 u119 119) u123 123),Z3936⟩,⟨Z455,(R u107 Z1780 107),(R (R Z2907 u119 119) u128 128),(R Z4028 u87 87)⟩,⟨Z778,Z2021,(R u63 Z3135 63),Z4154⟩,⟨(R u82 Z1012 82),Z2296,Z3632,(R u82 Z1012 82)⟩⟩,⟨⟨Z287,(R u91 Z1430 91),Z2693,Z3959⟩,⟨(R u107 (R u91 Z554 91) 107),(R u98 Z1837 98),(R (R Z2960 u123 123) u125 125),(R Z4063 u93 93)⟩,⟨Z814,Z2054,(R (R Z3229 u110 110) u128 128),Z814⟩,⟨(R u82 Z1109 82),Z2341,Z3765,(R u82 Z1109 82)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z1202,(R (R (R (R Z2484 u108 108) u110 110) u111 111) u128 128),(R Z3897 u79 79)⟩,⟨(R Z378 u136 136),Z1515,Z2781,(R Z3985 u93 93)⟩,⟨Z630,(R Z1901 u97 97),(R Z3013 u114 114),Z4106⟩,⟨(R u82 Z906 82),Z2109,(R u63 Z3273 63),(R u82 Z906 82)⟩⟩,⟨⟨(R Z165 u2 2),(R u82 Z1319 82),Z2594,Z3920⟩,⟨(R u1 Z423 1),(R u34 (R Z1729 u2 2) 34),(R u63 Z2815 63),Z4012⟩,⟨Z703,Z1985,(R Z3094 u188 188),Z4135⟩,⟨(R u18 Z973 18),(R (R (R u107 Z2222 107) u111 111) u123 123),Z3496,(R u18 Z973 18)⟩⟩,⟨⟨(R u65 Z226 65),(R (R u91 Z1391 91) u123 123),Z2654,(R Z3940 u79 79)⟩,⟨(R Z509 u66 66),(R u107 Z1790 107),(R Z2911 u128 128),(R Z4032 u87 87)⟩,⟨Z782,Z2039,(R u63 Z3139 63),Z4158⟩,⟨Z1038,(R Z2302 u173 173),Z3639,Z1038⟩⟩,⟨⟨Z300,Z1456,Z2700,(R (R Z3963 u79 79) u87 87)⟩,⟨Z575,Z1852,Z2966,(R Z4070 u96 96)⟩,⟨(R (R Z824 u79 79) u96 96),Z2058,(R u63 Z3235 63),(R (R Z824 u79 79) u96 96)⟩,⟨(R u82 Z1120 82),(R u63 Z2385 63),Z3794,(R u82 Z1120 82)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z1230 u87 87) u96 96),Z2499,(R Z3903 u96 96)⟩,⟨Z398,Z1546,Z2788,Z3993⟩,⟨Z634,(R u34 Z1910 34),(R u63 Z3019 63),Z4111⟩,⟨Z917,(R u34 Z2131 34),Z3319,Z917⟩⟩,⟨⟨Z176,(R u82 Z1328 82),(R Z2619 u179 179),(R Z3925 u96 96)⟩,⟨(R u65 Z440 65),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u63 Z2823 63),Z4016⟩,⟨(R Z721 u110 110),(R (R Z2008 u111 111) u119 119),(R (R Z3119 u123 123) u128 128),Z4139⟩,⟨(R u82 Z997 82),Z2241,Z3521,(R u82 Z997 82)⟩⟩,⟨⟨(R u65 Z233 65),Z1411,Z2679,(R Z3946 u96 96)⟩,⟨Z513,Z1799,(R Z2933 u185 185),(R Z4053 u93 93)⟩,⟨Z786,Z2043,(R Z3199 u190 190),Z4162⟩,⟨(R (R Z1070 u87 87) u93 93),(R (R (R Z2325 u110 110) u111 111) u125 125),Z3651,(R (R Z1070 u87 87) u93 93)⟩⟩,⟨⟨Z310,(R (R Z1470 u31 31) u157 157),(R Z2726 u181 181),(R Z3969 u79 79)⟩,⟨Z612,Z1872,Z2989,(R Z4075 u96 96)⟩,⟨(R u18 (R u1 Z836 1) 18),Z2064,(R u63 Z3241 63),(R u18 (R u1 Z836 1) 18)⟩,⟨(R (R Z1151 u31 31) u151 151),(R u63 Z2398 63),Z3816,(R (R Z1151 u31 31) u151 151)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1184,Z2453,Z3852⟩,⟨Z320,Z1502,(R (R Z2750 u119 119) u125 125),(R Z3976 u79 79)⟩,⟨(R Z617 u108 108),Z1887,Z2997,Z4083⟩,⟨(R u82 (R u65 Z864 65) 82),(R u107 Z2093 107),(R u63 Z3266 63),(R u82 (R u65 Z864 65) 82)⟩⟩,⟨⟨(R u65 Z125 65),(R Z1286 u93 93),(R (R Z2537 u97 97) u114 114),Z3913⟩,⟨Z403,(R (R Z1629 u31 31) u160 160),Z2799,Z4000⟩,⟨(R (R Z667 u79 79) u93 93),(R u98 Z1944 98),Z3074,Z4127⟩,⟨(R u91 Z952 91),(R (R Z2166 u108 108) u110 110),Z3357,(R u91 Z952 91)⟩⟩,⟨⟨Z194,(R u91 Z1369 91),(R (R Z2642 u119 119) u123 123),Z3932⟩,⟨(R u65 Z449 65),(R u107 Z1777 107),Z2875,(R Z4024 u87 87)⟩,⟨(R (R Z749 u31 31) u143 143),Z2016,(R u63 Z3126 63),Z4149⟩,⟨(R u82 Z1009 82),Z2283,Z3602,(R u82 Z1009 82)⟩⟩,⟨⟨Z275,(R u91 Z1424 91),Z2690,Z3956⟩,⟨(R u91 Z546 91),(R u98 Z1826 98),Z2948,(R Z4060 u93 93)⟩,⟨Z794,Z2051,(R (R Z3225 u125 125) u128 128),Z4167⟩,⟨(R u18 Z1094 18),Z2332,Z3729,(R u18 Z1094 18)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1191,(R Z2460 u176 176),Z3868⟩,⟨(R (R Z352 u79 79) u87 87),Z1509,Z2761,(R Z3980 u79 79)⟩,⟨Z621,Z1894,Z3004,Z4097⟩,⟨(R u82 Z901 82),(R u107 Z2102 107),(R u63 Z3270 63),(R u82 Z901 82)⟩⟩,⟨⟨(R u65 Z129 65),(R u18 Z1299 18),(R u34 (R u18 Z2557 18) 34),Z3917⟩,⟨(R u1 Z417 1),(R u34 (R u1 Z1666 1) 34),(R u63 Z2808 63),Z4009⟩,⟨Z679,(R Z1982 u167 167),Z3087,Z4131⟩,⟨Z970,(R (R (R (R u107 Z2219 107) u108 108) u111 111) u123 123),Z3491,Z970⟩⟩,⟨⟨(R u1 Z213 1),(R u91 Z1375 91),Z2647,Z3937⟩,⟨Z486,(R u107 Z1781 107),(R Z2908 u119 119),(R Z4029 u87 87)⟩,⟨Z779,Z2025,(R u63 Z3136 63),Z4155⟩,⟨Z1021,(R Z2297 u173 173),Z3633,Z1021⟩⟩,⟨⟨Z288,Z1436,(R Z2696 u114 114),Z3960⟩,⟨(R u107 (R u91 Z558 91) 107),(R u98 Z1838 98),(R (R Z2961 u123 123) u125 125),(R Z4064 u93 93)⟩,⟨Z816,Z2055,(R u63 Z3232 63),Z816⟩,⟨(R u82 Z1113 82),Z2343,Z3767,(R u82 Z1113 82)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1224,(R (R (R Z2486 u108 108) u111 111) u128 128),Z3899⟩,⟨Z391,Z1516,Z2782,(R Z3986 u93 93)⟩,⟨Z631,(R Z1903 u97 97),(R Z3015 u114 114),Z4108⟩,⟨(R u82 Z907 82),(R Z2115 u97 97),(R u63 Z3274 63),(R u82 Z907 82)⟩⟩,⟨⟨Z172,(R u82 Z1322 82),Z2614,Z3921⟩,⟨(R u1 Z424 1),(R u98 Z1735 98),(R u63 Z2817 63),Z4013⟩,⟨Z718,Z1991,(R Z3096 u188 188),Z4136⟩,⟨(R u18 Z974 18),Z2235,Z3498,(R u18 Z974 18)⟩⟩,⟨⟨(R u65 Z227 65),Z1394,Z2670,Z3942⟩,⟨(R Z510 u66 66),Z1791,Z2912,(R Z4033 u87 87)⟩,⟨Z783,Z2040,(R u63 Z3140 63),Z4159⟩,⟨Z1043,Z2320,Z3641,Z1043⟩⟩,⟨⟨Z305,Z1464,(R Z2721 u181 181),(R (R Z3965 u79 79) u93 93)⟩,⟨(R Z587 u140 140),Z1854,Z2969,(R Z4071 u96 96)⟩,⟨(R (R Z826 u79 79) u96 96),Z2059,(R u63 Z3237 63),(R (R Z826 u79 79) u96 96)⟩,⟨(R u82 Z1121 82),(R u63 Z2390 63),Z3799,(R u82 Z1121 82)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1235,Z2511,Z3906⟩,⟨Z399,(R (R Z1547 u93 93) u96 96),Z2789,Z3994⟩,⟨Z637,(R u98 Z1932 98),(R u63 Z3023 63),Z4112⟩,⟨Z924,(R u34 Z2134 34),Z3325,Z924⟩⟩,⟨⟨Z184,(R u82 Z1329 82),(R Z2620 u179 179),Z3926⟩,⟨(R u65 Z441 65),Z1746,(R u63 Z2824 63),(R (R Z4018 u87 87) u93 93)⟩,⟨(R Z722 u110 110),(R (R Z2009 u111 111) u119 119),(R (R (R Z3120 u108 108) u123 123) u128 128),Z4140⟩,⟨(R u82 Z999 82),Z2242,Z3553,(R u82 Z999 82)⟩⟩,⟨⟨(R u65 Z237 65),Z1412,Z2680,Z3949⟩,⟨Z517,(R u34 Z1800 34),(R Z2934 u185 185),(R Z4055 u93 93)⟩,⟨Z787,Z2044,(R Z3200 u190 190),Z4163⟩,⟨Z1076,(R (R (R Z2326 u110 110) u111 111) u125 125),Z3697,Z1076⟩⟩,⟨⟨Z314,(R (R Z1471 u31 31) u157 157),Z2732,(R Z3971 u79 79)⟩,⟨(R Z613 u108 108),Z1880,Z2991,(R Z4076 u96 96)⟩,⟨(R u18 (R u1 Z838 1) 18),Z2083,(R u63 Z3242 63),(R u18 (R u1 Z838 1) 18)⟩,⟨(R (R Z1153 u31 31) u151 151),(R u63 Z2402 63),Z3817,(R (R Z1153 u31 31) u151 151)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1187,(R Z2456 u176 176),Z3854⟩,⟨Z330,Z1503,(R (R Z2752 u119 119) u125 125),(R Z3977 u79 79)⟩,⟨Z618,Z1888,Z2998,Z4085⟩,⟨(R u82 (R u65 Z866 65) 82),(R u107 Z2094 107),(R u63 Z3267 63),(R u82 (R u65 Z866 65) 82)⟩⟩,⟨⟨(R u65 Z126 65),Z1288,(R (R Z2538 u97 97) u114 114),Z3914⟩,⟨Z404,(R (R Z1630 u31 31) u160 160),(R Z2802 u114 114),Z4005⟩,⟨(R (R Z668 u79 79) u93 93),(R Z1955 u110 110),Z3075,Z4128⟩,⟨Z953,(R u107 Z2211 107),Z3422,Z953⟩⟩,⟨⟨(R u1 Z205 1),(R u91 Z1370 91),(R Z2644 u123 123),Z3934⟩,⟨(R u65 Z450 65),Z1778,Z2897,(R Z4025 u87 87)⟩,⟨(R (R Z750 u31 31) u143 143),Z2019,(R u63 Z3127 63),Z4151⟩,⟨(R u82 Z1010 82),Z2285,Z3604,(R u82 Z1010 82)⟩⟩,⟨⟨Z277,(R u91 Z1428 91),Z2691,Z3957⟩,⟨(R u107 Z547 107),(R u98 Z1828 98),Z2958,(R Z4061 u93 93)⟩,⟨Z796,Z2052,(R (R (R Z3226 u110 110) u125 125) u128 128),Z796⟩,⟨(R u82 Z1103 82),Z2333,Z3742,(R u82 Z1103 82)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1192,(R (R (R (R Z2482 u108 108) u110 110) u111 111) u128 128),Z3895⟩,⟨Z353,Z1510,Z2776,(R Z3981 u87 87)⟩,⟨Z622,Z1898,Z3007,Z4104⟩,⟨(R u82 Z902 82),(R u107 Z2103 107),(R u63 Z3271 63),(R u82 Z902 82)⟩⟩,⟨⟨(R u65 Z130 65),(R u18 Z1306 18),(R u34 (R u18 Z2560 18) 34),Z3918⟩,⟨(R u1 Z420 1),(R u34 (R u1 Z1668 1) 34),(R u63 Z2811 63),Z4010⟩,⟨Z681,(R Z1983 u167 167),(R Z3092 u188 188),Z4132⟩,⟨(R u18 Z971 18),(R (R (R u107 Z2220 107) u108 108) u123 123),Z3493,(R u18 Z971 18)⟩⟩,⟨⟨(R u65 Z221 65),(R u95 (R u91 Z1379 91) 95),Z2652,Z3938⟩,⟨Z497,Z1782,(R (R Z2909 u119 119) u128 128),(R Z4030 u87 87)⟩,⟨Z780,Z2028,(R u63 Z3137 63),Z4156⟩,⟨Z1023,(R Z2299 u173 173),Z3635,Z1023⟩⟩,⟨⟨Z293,Z1440,(R Z2697 u114 114),(R Z3961 u79 79)⟩,⟨Z565,(R u98 Z1841 98),(R (R Z2964 u123 123) u125 125),(R Z4067 u96 96)⟩,⟨Z818,Z2056,(R u63 Z3233 63),Z818⟩,⟨(R u82 Z1115 82),Z2345,Z3773,(R u82 Z1115 82)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1227,(R (R (R Z2487 u108 108) u110 110) u128 128),(R Z3900 u87 87)⟩,⟨Z392,Z1525,Z2783,(R Z3987 u96 96)⟩,⟨Z632,Z1905,(R Z3016 u114 114),Z4109⟩,⟨(R u82 Z910 82),Z2117,Z3317,(R u82 Z910 82)⟩⟩,⟨⟨Z173,(R u82 Z1323 82),(R Z2615 u179 179),(R Z3922 u87 87)⟩,⟨(R u1 Z426 1),(R u98 Z1736 98),(R u63 Z2820 63),Z4014⟩,⟨(R Z719 u110 110),(R (R Z2005 u111 111) u119 119),Z3112,Z4137⟩,⟨(R u18 Z981 18),Z2236,Z3505,(R u18 Z981 18)⟩⟩,⟨⟨(R u65 Z231 65),Z1406,Z2673,(R Z3943 u87 87)⟩,⟨(R Z511 u66 66),(R u107 Z1792 107),Z2926,(R (R Z4050 u93 93) u96 96)⟩,⟨Z784,Z2041,Z3177,Z4160⟩,⟨Z1046,(R (R (R Z2323 u110 110) u111 111) u125 125),Z3642,Z1046⟩⟩,⟨⟨Z308,Z1467,(R Z2722 u181 181),(R (R Z3966 u79 79) u96 96)⟩,⟨Z593,Z1866,Z2971,(R Z4073 u96 96)⟩,⟨(R (R Z828 u79 79) u96 96),Z2060,(R u63 Z3238 63),(R (R Z828 u79 79) u96 96)⟩,⟨Z1132,(R u63 Z2392 63),Z3810,Z1132⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z1259 u27 27),Z2512,Z3908⟩,⟨Z400,(R (R Z1548 u93 93) u96 96),Z2793,Z3997⟩,⟨Z651,(R u98 Z1937 98),(R u63 Z3029 63),Z4113⟩,⟨Z936,(R u98 Z2151 98),Z3327,Z936⟩⟩,⟨⟨Z185,(R u82 Z1332 82),Z2623,Z3928⟩,⟨(R u65 Z443 65),Z1765,(R u63 Z2826 63),(R (R Z4019 u87 87) u96 96)⟩,⟨(R Z723 u110 110),(R (R Z2010 u111 111) u119 119),(R (R Z3121 u108 108) u123 123),Z4141⟩,⟨(R u82 Z1000 82),(R Z2247 u43 43),Z3559,(R u82 Z1000 82)⟩⟩,⟨⟨(R u65 Z238 65),Z1413,Z2681,Z3951⟩,⟨(R (R Z536 u27 27) u43 43),(R u34 Z1801 34),(R Z2938 u185 185),(R Z4056 u93 93)⟩,⟨Z789,Z2045,(R Z3201 u190 190),Z4164⟩,⟨(R u18 Z1077 18),(R (R Z2328 u111 111) u125 125),Z3703,(R u18 Z1077 18)⟩⟩,⟨⟨Z315,(R (R Z1473 u31 31) u157 157),(R (R Z2747 u119 119) u125 125),(R Z3972 u79 79)⟩,⟨(R Z614 u108 108),Z1881,Z2992,(R Z4077 u96 96)⟩,⟨(R u18 (R u1 Z840 1) 18),(R Z2086 u43 43),(R u63 Z3244 63),(R u18 (R u1 Z840 1) 18)⟩,⟨(R (R Z1154 u31 31) u151 151),Z2435,Z3823,(R (R Z1154 u31 31) u151 151)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
