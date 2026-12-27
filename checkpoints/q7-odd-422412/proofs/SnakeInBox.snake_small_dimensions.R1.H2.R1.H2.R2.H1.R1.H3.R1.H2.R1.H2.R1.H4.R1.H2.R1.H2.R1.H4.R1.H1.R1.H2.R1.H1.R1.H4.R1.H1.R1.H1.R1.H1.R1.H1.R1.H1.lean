import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2570091 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 4362477613) (lf 14564384921) (lf 3408225)) (node (lf 14161191059) (lf 106115288719541) (lf 196819561267238) (lf 100067235512366)) (node (lf 981886983818403978) (lf 9298023808193998979228) (lf 1675407238955171892) (lf 981886983818403978)) (node (lf 58827026571307) (lf 5033746447) (lf 3293449) (lf 58827026571307))) (node (node (lf 11208417415) (lf 63225878470707) (lf 122610245066907) (lf 3285391)) (node (lf 47830433718291) (lf 7084382990303170461848) (lf 130307900334283) (lf 138551351017536)) (node (lf 8117414157133615939724) (lf 178126521466952) (lf 134155989614776) (lf 8117414157133615939724)) (node (lf 129204361715851) (lf 120410953375891) (lf 3359023) (lf 129204361715851))) (node (node (lf 11476770955) (lf 4094074931) (lf 6241820701) (lf 3375485)) (node (lf 1253401) (lf 1548349) (lf 8389500973) (lf 1253401)) (node (lf 160532187676712) (lf 7047159881) (lf 14020088513050675216444) (lf 160532187676712)) (node (lf 12685025453) (lf 16443482325) (lf 3350935) (lf 12685025453))) (node (node (lf 385039) (lf 1396146674501730326) (lf 14967070935) (lf 138548666662936)) (node (lf 32437539397651) (lf 139101174472891) (lf 1990771) (lf 32437539397651)) (node (lf 1384489) (lf 129206375243915) (lf 2105597) (lf 1384489)) (node (lf 131403384971431) (lf 8191327264458147414166) (lf 3440975) (lf 131403384971431)))) (node (node (node (lf 9799024774) (lf 532529) (lf 1794139) (lf 3539297)) (node (lf 12013756563) (lf 106115288719513) (lf 860201) (lf 119858981978166)) (node (lf 51131384569883) (lf 35737953509409) (lf 139104664576213) (lf 51131384569883)) (node (lf 58827831861259) (lf 183623408467982) (lf 3277083) (lf 58827831861259))) (node (node (lf 2751537159) (lf 102816619602099) (lf 8191345281055680184474) (lf 3482023)) (node (lf 47832446984199) (lf 11585104750433446281242) (lf 131407411962027) (lf 128657491050586)) (node (lf 35736342732825) (lf 14228750536) (lf 8389615723) (lf 35736342732825)) (node (lf 1053944578930204810) (lf 1089988771796639890) (lf 3277107) (lf 1053944578930204810))) (node (node (lf 13624270987) (lf 7852236853) (lf 139103053766869) (lf 3383707)) (node (lf 101715631349911) (lf 33539064504349) (lf 139104127639725) (lf 101715631349911)) (node (lf 12081004712) (lf 13490512009) (lf 139104664395965) (lf 12081004712)) (node (lf 15906349229) (lf 48934106488855) (lf 3506497) (lf 15906349229))) (node (node (lf 9597698182) (lf 100617327796375) (lf 193520221224992) (lf 117658213859356)) (node (lf 50031738724379) (lf 139100906021037) (lf 13651140117478999998514) (lf 50031738724379)) (node (lf 11879653543) (lf 128656552321162) (lf 3187075) (lf 11879653543)) (node (lf 1071953480082866318) (lf 999917328870719638) (lf 3342675) (lf 1071953480082866318)))) (node (node (node (lf 2617368583) (lf 105564995961004) (lf 12765696388745191309338) (lf 3424615)) (node (lf 29139004497941) (lf 12416639129) (lf 59930564976683) (lf 119859250413626)) (node (lf 121506840682651) (lf 1441187618644951072) (lf 1135041812513849524) (lf 121506840682651)) (node (lf 102816082665643) (lf 63227757764691) (lf 3227941) (lf 102816082665643))) (node (node (lf 110512261243017) (lf 133603213615283) (lf 999919527894007962) (lf 3424627)) (node (lf 118207768879239) (lf 103916399648923) (lf 1071986469458690218) (lf 138554169589866)) (node (lf 4362346525) (lf 4899528711) (lf 8255332443) (lf 4362346525)) (node (lf 3020251149) (lf 7852466261) (lf 3522871) (lf 3020251149))) (node (node (lf 7453250302387237781643) (lf 16443154611) (lf 139103053766813) (lf 3506559)) (node (lf 119307817394313) (lf 35738221977629) (lf 138554371571884) (lf 119307817394313)) (node (lf 3691372583) (lf 8560262142083443769480) (lf 1153060609204125884) (lf 3691372583)) (node (lf 26941189316623) (lf 1540278906820018198) (lf 3195205) (lf 26941189316623))) (node (node (lf 1225005489071439884) (lf 100617260679318) (lf 1859683) (lf 1490998)) (node (lf 120407060603027) (lf 106115557073053) (lf 134706483585203) (lf 120407060603027)) (node (lf 12416589993) (lf 7315628109) (lf 3293443) (lf 12416589993)) (node (lf 35737416622125) (lf 5973401625) (lf 3490135) (lf 35737416622125)))) (node (node (node (lf 13355786375) (lf 32439284441139) (lf 121510733439179) (lf 3391851)) (node (lf 954862087250813074) (lf 106115288604825) (lf 13355992207350703931434) (lf 117660629778496)) (node (lf 121508719730837) (lf 1153027620096901280) (lf 15638143161) (lf 121508719730837)) (node (lf 129205167038635) (lf 12470512453668838203410) (lf 3162411) (lf 129205167038635))) (node (node (lf 2885804043) (lf 133603213598867) (lf 8389369947) (lf 3252619)) (node (lf 819738705199775878) (lf 103366643826842) (lf 1941613) (lf 819738705199775878)) (node (lf 106113677893785) (lf 14362935495) (lf 8255135803) (lf 106113677893785)) (node (lf 11879686315) (lf 16443416787) (lf 3391803) (lf 11879686315))) (node (node (lf 112161729912970) (lf 1499191) (lf 995415378645057692) (lf 102264782405656)) (node (lf 7969822186296669536392) (lf 95509714816837451367415836) (lf 24696946792) (lf 7969822186296669536392)) (node (lf 100617059360903) (lf 7181262859) (lf 2105583) (lf 100617059360903)) (node (lf 1360112928808026126) (lf 122610110881991) (lf 3342661) (lf 1360112928808026126))) (node (node (lf 3422740499) (lf 35737953558553) (lf 1982691) (lf 1785946)) (node (lf 120409073868947) (lf 139100905906333) (lf 134156727763122) (lf 120409073868947)) (node (lf 15637749897) (lf 15906611405) (lf 3482023) (lf 15637749897)) (node (lf 4362477615) (lf 14564384981) (lf 3391835) (lf 4362477615))))) (node (node (node (node (lf 1138823) (lf 4362477609) (lf 14564368537) (lf 3473761)) (node (lf 10403111059) (lf 101717107974297) (lf 196819158614054) (lf 105564793733166)) (node (lf 981886983751221386) (lf 1581121) (lf 16980549875) (lf 981886983751221386)) (node (lf 32438747488267) (lf 22414966854) (lf 3490065) (lf 32438747488267))) (node (node (lf 13355901063) (lf 63225610002451) (lf 122610245001371) (lf 3375473)) (node (lf 47830433718279) (lf 1531963) (lf 130307900334251) (lf 128657222615126)) (node (lf 8117414155484147122316) (lf 1679561) (lf 140753059381432) (lf 8117414155484147122316)) (node (lf 129205167022219) (lf 133605092909203) (lf 3457327) (lf 129205167022219))) (node (node (lf 13624254603) (lf 7852171315) (lf 8389369933) (lf 3391869)) (node (lf 48932092846103) (lf 35738222026805) (lf 68726792233005) (lf 48932092846103)) (node (lf 1417385) (lf 5973286921) (lf 14020088513050138345532) (lf 1417385)) (node (lf 11879686285) (lf 14832803989) (lf 3375425) (lf 11879686285))) (node (node (lf 3154239499) (lf 1396146124410372118) (lf 14967062742) (lf 1277980)) (node (lf 50029725442067) (lf 103916399665309) (lf 63228563054643) (lf 50029725442067)) (node (lf 3825541159) (lf 129207314768011) (lf 17249050817) (lf 3825541159)) (node (lf 131403384971407) (lf 999917878962176150) (lf 3457359) (lf 131403384971407)))) (node (node (node (lf 1543577607) (lf 106114751783085) (lf 67626206978123) (lf 3309923)) (node (lf 14161240211) (lf 12953526455) (lf 15638012073) (lf 128655075131446)) (node (lf 51131384569869) (lf 1441187618913452080) (lf 139104664576181) (lf 51131384569869)) (node (lf 10994520702001000833034) (lf 1712332) (lf 3522845) (lf 10994520702001000833034))) (node (node (lf 9740205152083657170950) (lf 100617462112403) (lf 999920078253867162) (lf 3506545)) (node (lf 100615582834835) (lf 11585104750433446215706) (lf 131407411765419) (lf 133055537627226)) (node (lf 2214830105) (lf 1630279) (lf 8389615707) (lf 2214830105)) (node (lf 1417261) (lf 1089990970819895442) (lf 3359031) (lf 1417261))) (node (node (lf 11476885643) (lf 12416622771) (lf 121510733455517) (lf 3408255)) (node (lf 119307817394327) (lf 68723570860085) (lf 130307900154029) (lf 119307817394327)) (node (lf 1368103) (lf 15638143177) (lf 139104127525053) (lf 1368103)) (node (lf 15906218125) (lf 1540279456911474758) (lf 3522881) (lf 15906218125))) (node (node (lf 11678113930) (lf 101167352135846) (lf 193520221224992) (lf 119857237147676)) (node (lf 10404224881745549475850) (lf 139100906021021) (lf 13651140116928103333938) (lf 10404224881745549475850)) (node (lf 12416524455) (lf 128657491845258) (lf 3227907) (lf 12416524455)) (node (lf 1071953480082833550) (lf 1777753) (lf 3359063) (lf 1071953480082833550)))) (node (node (node (lf 4764852231) (lf 105564995961000) (lf 122610379350227) (lf 3457383)) (node (lf 86321931657363) (lf 106115288703129) (lf 13355992207901063921738) (lf 128655343566906)) (node (lf 103914386186389) (lf 106115557105825) (lf 16443580633) (lf 103914386186389)) (node (lf 96218878664843) (lf 47834460741651) (lf 3260709) (lf 96218878664843))) (node (node (lf 109961364447366) (lf 102816619585683) (lf 1810525) (lf 3277173)) (node (lf 118209782161559) (lf 103916399583387) (lf 1071986469458493610) (lf 138554706460786)) (node (lf 270361) (lf 712775) (lf 8255332411) (lf 270361)) (node (lf 7315234859) (lf 7852499029) (lf 3211577) (lf 7315234859))) (node (node (lf 95118293049483) (lf 12685090997) (lf 139103053717661) (lf 3539327)) (node (lf 6789122479188201341064) (lf 68723839311925) (lf 16040943791) (lf 6789122479188201341064)) (node (lf 3691307015) (lf 1663051) (lf 1153060608667254972) (lf 3691307015)) (node (lf 1360113478899417126) (lf 122610110882003) (lf 3227973) (lf 1360113478899417126))) (node (node (lf 1225005489071439880) (lf 1515577) (lf 7718396003) (lf 1523770)) (node (lf 102814874558603) (lf 139101174472877) (lf 133605898215603) (lf 102814874558603)) (node (lf 11879653513) (lf 14832738507) (lf 3326211) (lf 11879653513)) (node (lf 3288719405) (lf 5973385241) (lf 3539287) (lf 3288719405)))) (node (node (node (lf 10134610055) (lf 63225610018867) (lf 121510733439131) (lf 3457387)) (node (lf 954862087519248530) (lf 12953526441) (lf 131407546245347) (lf 119859653066816)) (node (lf 6936696433977169445004) (lf 1153027620096835744) (lf 140753864818904) (lf 6936696433977169445004)) (node (lf 129204227498123) (lf 133605092925651) (lf 3244331) (lf 129204227498123))) (node (node (lf 5033287691) (lf 837769598330101906) (lf 6241869853) (lf 3449251)) (node (lf 963853893275631750) (lf 103366643761306) (lf 8389501035) (lf 963853893275631750)) (node (lf 10805805208) (lf 13423403142) (lf 2072701) (lf 10805805208)) (node (lf 12684992683) (lf 14832836821) (lf 3506491) (lf 12684992683))) (node (node (lf 1171471) (lf 31339772796967) (lf 1135028616763703452) (lf 105563317338136)) (node (lf 7969822190145161576584) (lf 106115557187765) (lf 202317388120112) (lf 7969822190145161576584)) (node (lf 100067236446375) (lf 12175328519691929477130) (lf 2105567) (lf 100067236446375)) (node (lf 97318524510375) (lf 122610110881943) (lf 3162443) (lf 97318524510375))) (node (node (lf 5570224147) (lf 35737953542169) (lf 7047012391) (lf 1917034)) (node (lf 120409073868939) (lf 7084401006900703232156) (lf 133605831098546) (lf 120409073868939)) (node (lf 8560118009301034123400) (lf 14832738445) (lf 3514795) (lf 8560118009301034123400)) (node (lf 4362477615) (lf 119311441764505) (lf 3490139) (lf 4362477615))))) (node (node (node (node (lf 1204359) (lf 4362477609) (lf 14564270233) (lf 3490145)) (node (lf 12013723795) (lf 12416639157) (lf 1908841) (lf 102266795671606)) (node (lf 1286173) (lf 35738222010417) (lf 16443662549) (lf 1286173)) (node (lf 58827831894059) (lf 22414966798) (lf 3522833) (lf 58827831894059))) (node (node (lf 13356032135) (lf 63225878437907) (lf 120410684874907) (lf 3408241)) (node (lf 47832447000599) (lf 33539064422427) (lf 130307900137643) (lf 133055269191766)) (node (lf 8117414157133615890572) (lf 1745097) (lf 1153055660596461752) (lf 8117414157133615890572)) (node (lf 837765199746654346) (lf 133605361344659) (lf 3506479) (lf 837765199746654346))) (node (node (lf 10403045515) (lf 4094107701) (lf 6241755165) (lf 3416479)) (node (lf 101715094462613) (lf 35738222026781) (lf 13429788191944845393964) (lf 101715094462613)) (node (lf 1482921) (lf 14564270279) (lf 139104664527069) (lf 1482921)) (node (lf 15906250925) (lf 16443416725) (lf 3408193) (lf 15906250925))) (node (node (lf 3154239495) (lf 101717107957927) (lf 6241853473) (lf 102265050841116)) (node (lf 32437539397643) (lf 139100906021045) (lf 13651140117479000129618) (lf 32437539397643)) (node (lf 3825606697) (lf 128657491853515) (lf 2105537) (lf 3825606697)) (node (lf 792729753094504590) (lf 972895731106496662) (lf 3490127) (lf 792729753094504590)))) (node (node (node (lf 2617319431) (lf 106114751783081) (lf 12765696388745191374922) (lf 3342691)) (node (lf 14161436819) (lf 101717107875993) (lf 15638003880) (lf 138550679928886)) (node (lf 85837127663781805736280084) (lf 1441187618913452064) (lf 16980549845) (lf 85837127663781805736280084)) (node (lf 10994736874783114616842) (lf 1712328) (lf 3178789) (lf 10994736874783114616842))) (node (node (lf 92919001325703) (lf 133602945179827) (lf 999920078253801626) (lf 3539313)) (node (lf 118207768879251) (lf 11585104749883086422042) (lf 129207851638955) (lf 138553095848026)) (node (lf 4362346525) (lf 5839069255) (lf 8389615675) (lf 4362346525)) (node (lf 3288703019) (lf 7852433491) (lf 3424567) (lf 3288703019))) (node (node (lf 13624369291) (lf 12685058227) (lf 139103053766861) (lf 3441023)) (node (lf 101715631349909) (lf 68723570860077) (lf 139104127393965) (lf 101715631349909)) (node (lf 30239724216359) (lf 14564270217) (lf 1153060609204256988) (lf 30239724216359)) (node (lf 1433647) (lf 1540279456911474710) (lf 3547567) (lf 1433647))) (node (node (lf 11678113926) (lf 101167352135830) (lf 23623073824) (lf 138548935098396)) (node (lf 10404368996933625331722) (lf 106115557138589) (lf 134706483716307) (lf 10404368996933625331722)) (node (lf 11342766217) (lf 1679437) (lf 3260675) (lf 11342766217)) (node (lf 1071952929991475342) (lf 5973401685) (lf 3424599) (lf 1071952929991475342)))) (node (node (node (lf 10134560903) (lf 105564995944616) (lf 122610379350219) (lf 3506535)) (node (lf 99516339658901) (lf 12953526453) (lf 13355992207901063921706) (lf 133053390143546)) (node (lf 121508719730843) (lf 869298094524989600) (lf 16443580601) (lf 121508719730843)) (node (lf 129204361732267) (lf 63228026216531) (lf 3309861) (lf 129204361732267))) (node (node (lf 109962438189190) (lf 133603213631667) (lf 6241869909) (lf 3309941)) (node (lf 118209782145171) (lf 102816351084699) (lf 1062978719843958954) (lf 118209782145171)) (node (lf 4362346521) (lf 581639) (lf 8255266907) (lf 4362346521)) (node (lf 7315267629) (lf 14564368595) (lf 3277113) (lf 7315267629))) (node (node (lf 112710479093899) (lf 16443187381) (lf 139103053652125) (lf 1245208)) (node (lf 7969714099905612644488) (lf 68723839311917) (lf 16040935598) (lf 7969714099905612644488)) (node (lf 100617059377319) (lf 6107537483) (lf 1139544861982818492) (lf 100617059377319)) (node (lf 1360113478899417102) (lf 119311441748167) (lf 3260741) (lf 1360113478899417102))) (node (node (lf 1204243) (lf 35737953558581) (lf 194621209395299) (lf 1572928)) (node (lf 120407060603019) (lf 139101174472861) (lf 134156727894226) (lf 120407060603019)) (node (lf 15637815465) (lf 15906480331) (lf 3350935) (lf 15637815465)) (node (lf 35737416622121) (lf 5973286937) (lf 3211609) (lf 35737416622121)))) (node (node (node (lf 11208351879) (lf 63225878454323) (lf 121510733373595) (lf 3178861)) (node (lf 1237015) (lf 12953526425) (lf 131407546245323) (lf 128655746220096)) (node (lf 8117288054694580748428) (lf 1153027619828400288) (lf 140753864818872) (lf 8117288054694580748428)) (node (lf 102816082649227) (lf 133605361361107) (lf 3309867) (lf 102816082649227))) (node (node (lf 2885902347) (lf 1089971177462849682) (lf 68725718605853) (lf 3187075)) (node (lf 963870386017198226) (lf 846779546229620890) (lf 7315742765) (lf 963870386017198226)) (node (lf 12886220956) (lf 1646665) (lf 14020088513050675347548) (lf 12886220956)) (node (lf 11611234445) (lf 16443449557) (lf 3522875) (lf 11611234445))) (node (node (lf 122891) (lf 1396146674501828646) (lf 1135028616763637916) (lf 119856968712216)) (node (lf 7969822190145161560200) (lf 106115557187757) (lf 24696946736) (lf 7969822190145161560200)) (node (lf 95668787273862) (lf 129207314784459) (lf 1958111) (lf 95668787273862)) (node (lf 97318524477583) (lf 122609976631447) (lf 3342667) (lf 97318524477583))) (node (node (lf 5570256915) (lf 35737953443865) (lf 196819561496646) (lf 1982578)) (node (lf 981870491076804746) (lf 9298023808194401697964) (lf 2007157) (lf 981870491076804746)) (node (lf 1400875) (lf 15906480269) (lf 3547567) (lf 1400875)) (node (lf 401455) (lf 14564384969) (lf 3318163) (lf 401455))))) (node (node (node (node (lf 1204363) (lf 401449) (lf 977398781112287384) (lf 3514795)) (node (lf 14161207443) (lf 106115288719529) (lf 860233) (lf 105565330604086)) (node (lf 51129237069837) (lf 35738222010401) (lf 16443662517) (lf 51129237069837)) (node (lf 58827026554891) (lf 22414934030) (lf 3244315) (lf 58827026554891))) (node (node (lf 7305658333200028598407) (lf 11289920815357093109778) (lf 999920078253867210) (lf 3457393)) (node (lf 47832446984211) (lf 11585104750433446281258) (lf 131407411962059) (lf 138552827412566)) (node (lf 1318945) (lf 1745101) (lf 8389615731) (lf 1318945)) (node (lf 1053937981860438154) (lf 981902380739747986) (lf 3522863) (lf 1053937981860438154))) (node (node (lf 11476787339) (lf 7852204085) (lf 8389369885) (lf 3359103)) (node (lf 119307280507029) (lf 68723839311931) (lf 139104127639757) (lf 119307280507029)) (node (lf 1482925) (lf 15638012103) (lf 139104664527037) (lf 1482925)) (node (lf 12684992653) (lf 1761367) (lf 3473729) (lf 12684992653))) (node (node (lf 95667109314694) (lf 101717107957911) (lf 23623073880) (lf 105563585773596)) (node (lf 50029725442059) (lf 103916399599773) (lf 13651140117479000129586) (lf 50029725442059)) (node (lf 7046897705) (lf 119860459298954) (lf 3162371) (lf 7046897705)) (node (lf 1071953480082866342) (lf 999917878962077846) (lf 3539279) (lf 1071953480082866342)))) (node (node (node (lf 1543626759) (lf 97318457409704) (lf 12765696388745191374874) (lf 3359079)) (node (lf 15944596496403) (lf 12416639145) (lf 1925227) (lf 105565599039546)) (node (lf 88521223397525) (lf 1441187618913386528) (lf 16980549813) (lf 88521223397525)) (node (lf 10994736881380184383498) (lf 1728595) (lf 3195173) (lf 10994736881380184383498))) (node (node (lf 110511187370119) (lf 102816485367955) (lf 990912328639266970) (lf 3391859)) (node (lf 100615582834823) (lf 103916399648939) (lf 1071986469458690250) (lf 133056611369066)) (node (lf 270365) (lf 598087) (lf 8255332459) (lf 270365)) (node (lf 4094009387) (lf 6241853525) (lf 3506487) (lf 4094009387))) (node (node (lf 13624500363) (lf 12148170901) (lf 121510733389981) (lf 3473791)) (node (lf 119307817394325) (lf 68723570860061) (lf 130307833036972) (lf 119307817394325)) (node (lf 30239724199943) (lf 15638012041) (lf 1153060609204256956) (lf 30239724199943)) (node (lf 26941189349391) (lf 1540279456911376406) (lf 3178821) (lf 26941189349391))) (node (node (lf 1224996691770441736) (lf 101167352037526) (lf 23623041056) (lf 1425454)) (node (lf 102814874558611) (lf 139101174472885) (lf 134706483716275) (lf 102814874558611)) (node (lf 15637749927) (lf 6241755211) (lf 3285391) (lf 15637749927)) (node (lf 1450033) (lf 5973401673) (lf 3473751) (lf 1450033)))) (node (node (node (lf 11208302727) (lf 1466419) (lf 122610379350171) (lf 3539303)) (node (lf 117108525703317) (lf 12416622745) (lf 13355992207901063725098) (lf 138550948364346)) (node (lf 121508719763613) (lf 1153027620096901296) (lf 16443449529) (lf 121508719763613)) (node (lf 102815948431499) (lf 63227757748243) (lf 3326245) (lf 102815948431499))) (node (node (lf 1812062219) (lf 133602945163411) (lf 6241869901) (lf 3342709)) (node (lf 118209782145159) (lf 103366643826858) (lf 1071985919098699946) (lf 118209782145159)) (node (lf 532513) (lf 118210990497927) (lf 8255266875) (lf 532513)) (node (lf 7315365933) (lf 14832804051) (lf 3359035) (lf 7315365933))) (node (node (lf 112711552966797) (lf 16443220149) (lf 1135028616763703500) (lf 100065759117336)) (node (lf 7969822190145161576596) (lf 68723839311901) (lf 7315726385) (lf 7969822190145161576596)) (node (lf 100616656707719) (lf 7181393995) (lf 3129466) (lf 100616656707719)) (node (lf 1360113478899384334) (lf 119311441748119) (lf 3293509) (lf 1360113478899384334))) (node (node (lf 1812127763) (lf 35737953558569) (lf 1917155) (lf 1753174)) (node (lf 120409073885339) (lf 139100905971869) (lf 134156727894194) (lf 120409073885339)) (node (lf 15637881001) (lf 13758980237) (lf 3449251) (lf 15637881001)) (node (lf 3288719401) (lf 12691760790363645214744) (lf 3359067) (lf 3288719401)))) (node (node (node (lf 13355835527) (lf 32439284424723) (lf 122610245066955) (lf 3244397)) (node (lf 30238247673875) (lf 12416524441) (lf 131407546245291) (lf 133053792796736)) (node (lf 8117414157133615939732) (lf 696397) (lf 140753864687800) (lf 8117414157133615939732)) (node (lf 129205167055019) (lf 133605361377491) (lf 3326251) (lf 129205167055019))) (node (node (lf 10403029131) (lf 1089973376486105234) (lf 8389369941) (lf 3219847)) (node (lf 963870385950048390) (lf 102816283967642) (lf 8389501005) (lf 963870385950048390)) (node (lf 12886220952) (lf 5973286983) (lf 14020088513050675347516) (lf 12886220952)) (node (lf 15906218155) (lf 14564368533) (lf 3277117) (lf 15906218155))) (node (node (lf 122887) (lf 1396146674501828630) (lf 1135028616360984732) (lf 128653061865496)) (node (lf 1269787) (lf 106115557187741) (lf 24696913968) (lf 1269787)) (node (lf 100066833784966) (lf 120410282221707) (lf 17181819102) (lf 100066833784966)) (node (lf 131403519221927) (lf 999917878962176198) (lf 3359055) (lf 131403519221927))) (node (node (lf 12013707411) (lf 11511056563710483300376) (lf 196819561496614) (lf 2064508)) (node (lf 981886983818403986) (lf 9298010295745849426076) (lf 1675403390463148084) (lf 981886983818403986)) (node (lf 32438747504683) (lf 8707854109071898132620) (lf 3383707) (lf 32438747504683)) (node (lf 4362477613) (lf 119311441666201) (lf 3375457) (lf 4362477613))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a0e0fe82090d05 0x170a35ac6490c1d 0x11c03346b78c92 0x172e2be85ca8d73) (w 0xca235dc0df0571 0x19242d046bd87fe 0x15fc32385568d7f 0x1b0632485fe8aff)) (q (w 0x155c2ff86490c8d 0x16da362c46f0d87 0x15e430945b78c92 0x9b2363c4830c27) (w 0x1682364c27102d6 0x9cc13645a18d6e 0x1b3632486228d97 0xdfc19446cf8c8e))) (q (q (w 0x174c31c861e8da3 0x160a2e9c321098a 0x67c0f645838c0e 0x1b560a881d28da7) (w 0x1b5e057815904dd 0xc4236cc6bf0c45 0x19442ab46db83f6 0x19bc0cf86728dbb)) (q (w 0x1b8605883e68dbf 0x1b8e29a85370d21 0x19cc372c18503a9 0x8e400446e78cde) (w 0x1bae163830a8dd3 0x12ca376c02502b9 0x1aea377c1e90092 0x92c11d46bb8582)))) (q (q (q (w 0x6ec0df854e8de3 0x1bd617a81208de7 0x13e237bc4010a45 0xa4c0a446f98a06) (w 0x190c32286008df7 0x19d417a867e8dfb 0x1c0630386048dff 0x1c1623687038b92)) (q (w 0x17922f1c6290bc5 0x1c1e2d285e58c0e 0x17122bbc5770b59 0x222d6c6430c8a) (w 0x17da078c0f101ea 0x17de2ff85c58c92 0x1c26348852b0d2d 0x16e22bdc57b0b75))) (q (q (w 0x15ec2fd45b98c8a 0x3bc07980088af7 0xc842ba85d88e17 0x19342ab470d8b2e) (w 0x154c0e2831a8c9b 0xa6437d470f85e6 0xfee1fd86bc8df7 0x168a35ec39f07bd)) (q (w 0x171c0eb87118af2 0x40400380fe8e27 0x40632485aa81ff 0x1c5613085ab8b86) (w 0x17aa2f6c63b0bd9 0x15f431645eb8c92 0x18a4327471789be 0x75c2d1c5570b46))))) (q (q (q (q (w 0x1c6e2be85a68e33 0xc6a38ec19303d1 0x1c86179871f8416 0x17fa391c44d0651) (w 0x191432147258bd6 0x1ca6200851e8e4f 0x163a395c16f0291 0x163e0a085b30c7e)) (q (w 0x16a22d9c5270a81 0x89e2c982270ade 0x165a2b7c5cf0641 0x7b22bac1410aea) (w 0x140c28f4597808a 0x1cb607d82ba8b53 0xb7418b81b9056d 0x148c283872a8e5f))) (q (q (w 0xb8415c472b8a3e 0xae402582b68e63 0x1cd635f85fe8e67 0xc3a39bc46d03ae) (w 0x67c0f347398e06 0x1cf60cf84b28e77 0x157a39fc50309ed 0x1c4c18747418ac6)) (q (w 0x1d1632485de8e87 0x19142fc47478bfe 0x1d26281851a8bf3 0x1b8c34985390d51) (w 0x19f411a86728dc7 0x1d2e33f85270a5a 0x1d3616382c50cd9 0x155c18786b70c8d)))) (q (q (q (w 0xaea3a7c2d70d6f 0x165e2ae819d0b2e 0x19f43a8c4730cf5 0x26e127809a8ea7) (w 0xada328c6070ca1 0x9b23aac2db0452 0x189a3abc0ab0466 0x72425947598af2)) (q (w 0x18ec318475b8376 0x1d760b5815a8c63 0x1d7e12582530571 0x16343b0c63d0acd) (w 0x61c3b1c1410002 0x191431747658302 0x7542d0830e8c5f 0x15a42b380008ecf))) (q (q (w 0x15a639386248acf 0x120a2bec57d0b79 0x13425b448382a2 0x12e429f45bd8096) (w 0x11c02484b68c4b 0x177e36685de8ed3 0x15e42e346cd89be 0x1dae1e084588af3)) (q (w 0x36a2bcc5790c4d 0x16c0ea462782e6 0x1c8e22487228edb 0xc342d5c5ab04bd) (w 0xfec05683e08edf 0x1dc620d82ba87c3 0x186a3b9c0f90855 0x7040f4461b8c52)))))) (q (q (q (q (q (w 0x88415446298376 0x1dde0c284968eeb 0xea230cc6450c31 0x12e42a947798772) (w 0x1df62be82a68ef7 0x97236cc6d903a9 0x18f42ed477f82a2 0x1e0617085508bb7)) (q (w 0xafa3c1c4bb0a85 0x17ac311478582fa 0x1e261cf84308f0f 0x18423c5c4bb09b9) (w 0x941f446118c76 0xeec194463b8042 0x1e3e1ba83688f1b 0x14423c8c04d06d1))) (q (q (w 0x1e4e28d852304aa 0x84610981430421 0x148a109c4730d39 0x92c1504795890a) (w 0x147c0bb848c8f2f 0x5d429147998a36 0x169e38b85a68f37 0x1c5e136816b02b9)) (q (w 0xc8400087610b9d 0x1d8612683188b9f 0x1d8a3cec4d308ed 0x46a3cfc219043e) (w 0x9c23d0c05305e2 0x8d415f47a3846a 0x1e9e16e82ba8f4b 0x146a386c70d0281)))) (q (q (q (w 0x11aa3d4c5590916 0xc9c22e47398e72 0x181c315445b88b6 0x18ae1cf83e288bb) (w 0x1eae226835d0859 0x13d2370c3fb0dc1 0xfc423547ad8782 0x122c1fe851a8f5f)) (q (w 0x146c0bb851e8f63 0x89e113814082ef 0x1ece21883730855 0x9b23dac23509f5) (w 0x1b0c23547b78456 0x1eee2fc864a8f73 0x10e43dec557081a 0x10ac3c884268f7f))) (q (q (w 0x14a425d84928f23 0xf3c392846e8f83 0x1f1609c83188f87 0x1f1e1288257056d) (w 0x1f2629584390821 0x18123e5c4c7095d 0x8d427b445d88ba 0x1f3624384d88c0b)) (q (w 0x1f3e23787470705 0x1e923e8c29b0291 0x5a40ae47d38346 0x1f5e28284f48fab) (w 0x19462ab86510be1 0xf923ecc64b0aad 0x111c3dc47db8676 0x55c146826e8fbb))))) (q (q (q (q (w 0x1f8621c87b88fbf 0x192a3f1c2df0f89 0x155c321c6430c8a 0xc82325c53d0c8b) (w 0x190429f45d98bb2 0x1f8629587e08fcb 0x1f0a3f3c5650abd 0x17c23f4c0a5026a)) (q (w 0x190c2a145f18c0e 0x68c37446438aae 0x1fae2be86528dd3 0x16c23f6c33b07bd) (w 0x97c32985b18b9a 0x8c1f1425f8aae 0x177c26c402387be 0x16c413145df8706))) (q (q (w 0x1fc61f585228fdf 0x8c3f647f3890a 0x1b0e36184668fdb 0x840ae47f587d6) (w 0xf2a3fbc26b04da 0x1e1e19984d90f0e 0x155a3dfc52b0f7d 0x21c13646cf8d9e)) (q (w 0x141c11684f68ff3 0x13642b4853c8ff7 0x1584281854c8ad3 0x5f41a984b28ffb) (w 0x200628b826c8fff 0x1232401c4a909f5 0x8b427c480582de 0x1c9423348078a0e)))) (q (q (q (w 0xc82405c3cf1013 0xd7421345d78bae 0x203e23884f4901b 0xe12408c74708d9) (w 0x181c2fd440b8816 0x19242ff846c8bf7 0x10c2303c5570c8e 0x1fac2ab464781f6)) (q (w 0x12bc02783668c93 0x192415447eb8962 0x183e360860e8c93 0x1b062ab87bb081d) (w 0xc423ddc3330705 0x84135481384f2 0xa2c28f481584da 0x26e03f809a902f))) (q (q (w 0x1a0a3c4c4610f11 0x2bc3ef48198606 0x1c3e2b1870e8fbf 0x23f4c3f10fd1) (w 0x15cc00045718ae2 0x15ae2b580008ae7 0x502000c56d0001 0x16440a0456d8b1a)) (q (w 0x16462c981408b1b 0xc820a0c5950281 0x175419045938ba2 0x165632985568643) (w 0x16122abc64f0aad 0x17342c545858b9a 0x166631e85988b17 0x15aa2c9c63f0b25))))))) (q (q (q (q (q (q (w 0x18e42c6456b8c72 0x631080008b1b 0xc822c8c6210b21 0x17f42c043218c42) (w 0x15c62fe85708b03 0x167a2e6c5fd0bad 0x17042b9459f8b82 0x170613386f08ae7)) (q (w 0x170a2e8c01702b9 0x1aec20745d58afe 0x1b3c26e45d78a82 0x18862bc84dc8bfb) (w 0x133a31cc3b70f59 0x15d231ec5510392 0xe3c407463f85aa 0x194e04383a68c9f))) (q (q (w 0xc3a35dc08d074d 0x175418846218c42 0x85c1c784f88f5b 0x1b2e10b86ca901f) (w 0x17f240dc2e10aa5 0xcd41c345fd8976 0x172c186481d80be 0x20863208540903f)) (q (w 0x12ba411c2950fa1 0xee42a848258972 0x20a61758550904f 0x1392415c01d0011) (w 0x20c00444e589fa 0x130425f870c905b 0xc640e0820e8983 0x1b3c26c482f863a)))) (q (q (q (w 0x20c625d84d88d9f 0x153231ec63d0a99 0x85c15c48338a1a 0xa243e2483581be) (w 0x20e60988738906f 0xca23dec3570f79 0xc3241dc45308aa 0xdbc1c1483d826a)) (q (w 0xec0078572907f 0x17a4420c3870706 0xf2c1e7807b0732 0xe66176814880f7) (w 0xe1c1c1803b06b5 0xdc41b784928bd3 0x150437e846a9087 0x211e40f8608908b))) (q (q (w 0x212607d83630859 0xaea425c09b01b1 0xb1441c484d85c2 0x213e126823c9073) (w 0x153a428c2bf0576 0x3cc15d485389da 0x2242bc1a310ab 0x1faa42cc0b1015a)) (q (w 0x22c1d4485390a6 0xb1c35b485b885a 0x217e19983ca90bb 0x1342430c38f0795) (w 0x218e25b84af0332 0xb74432c1990575 0x12fe25f84d890cf 0x10b2434c38f09d1))))) (q (q (q (q (w 0x14cc2bf486b86d2 0x21be11a826a90db 0xca2438c44708d9 0x632225c44f0896) (w 0x15ba2cdc58d0b36 0xdbc439c5e90bb6 0xa2c2b2831686df 0x11b437e854290eb)) (q (w 0xca237ec447059e 0x119a43bc3fd07f2 0xca243cc43f07da 0xc7243dc4050806) (w 0x144428f487d853a 0x216e42d842690ff 0xca2440c2530291 0xa742914883898e))) (q (q (w 0xb1c18648858aca 0x2226163830e910f 0x158428782850a39 0x1f2e1ae87ca9117) (w 0x223626482e90aa5 0x158428782e50aa1 0x154c15984b4911f 0x22461ae87ab098e)) (q (w 0x8f2449c4610abd 0xadc44ac2bb0112 0x1f2c2ae8890912f 0x22662b985dc9123) (w 0x209244dc4790969 0x8cc138482586a6 0x227e142851e913b 0x228617182290571)))) (q (q (q (w 0x522451c2570a21 0x51428848a5851e 0x11c425848a7891a 0x22ae1a984b49153) (w 0x14c4328839510bd 0x22b6318864c8ca3 0x227a400c80109ed 0x66415b48af8a0e)) (q (w 0xe9427d48b1846a 0x22d639187fc9167 0x109a45bc45d08d9 0x1ff245cc37906ea) (w 0x22e443b48bb889a 0x1fb245ec39f08c2 0xae21efc3df068e 0x8c427c48bf846a))) (q (q (w 0xc7c2f448c18a0e 0x17ac420807b0bba 0x13542af48c38e8a 0x21dc45e88ba918b) (w 0x1c0409b846c9177 0xe4c44c835a917b 0xf2c01d800f063e 0x17ac1c1838700f6)) (q (w 0x202c2ff807b8e8a 0xbac22c431f88ce 0x140c2b087fd0a9e 0xe4e382830c86b7) (w 0x1aee27a86bb09ed 0x1fda405c2dd062d 0x5d42464899846a 0xc942868798918f)))))) (q (q (q (q (q (w 0x232e28683289193 0xca2466c4c90a9d 0x1482419c7231066 0x1372467c4fd04e6) (w 0x112c21648d188ba 0x235609d831c91a7 0x15d246bc32508b1 0xc6246cc201040a)) (q (w 0x18d427f48db8516 0xdcc3c648dd8b9a 0x9241d888dc91bf 0x1f4e07d87d28493) (w 0x23861d180b507c5 0x14f21cdc39b0fad 0x10c2124c5430492 0x8ea3ebc3a501f2))) (q (q (w 0x117423748e3849a 0x62424c48e589b2 0x239e22e84de8313 0xe541e648e988de) (w 0xaae2bd82aa91d7 0x15422bdc50f0a3d 0x2341d448ed8a16 0x23c60e2854e91df)) (q (w 0x1474479c3bd0a21 0x2346468846e91eb 0x23de0a28147041d 0x23e601080870011) (w 0x23ee2b68599031d 0xafa47ec19d0575 0x12c00448ff833e 0x10e438288889203)))) (q (q (q (w 0x17562ea86ea9207 0x15b2375c5290f05 0xc323c1c1f103ea 0xafa482c2c304f6) (w 0xaea483c2bb049a 0xed427a490981ee 0x67c15d490b877a 0x243e1268550921b)) (q (w 0xada329c3b50ca5 0xdd41b349118462 0xe12489c4b70962 0x14b442e49158e8e) (w 0x245e149831890bb 0x2466118850709ed 0xada48dc64f0f81 0x16248ec2bb0112))) (q (q (w 0x247e08e811f038e 0x1e62490c7230855 0x7523c9c793114e 0x61436c48a78e36) (w 0xeec21546d98f16 0x93418049238652 0xafa493c1c1124b 0x1c54188492984d2)) (q (w 0x24ae04280088e2b 0x13ec27a82510475 0x24be1a2833a925b 0x13ea498c3e907c6) (w 0x94427d4933873e 0x1d8a49ac39f09ea 0x8ec27d4937835e 0x214249ac39f126a))))) (q (q (q (q (w 0x1ecc4914939833a 0x1c5613c87149247 0x4b6162812d061d 0x15442a7837908b1) (w 0x24f62cc856c9277 0x97249fc71b03a5 0x7ec40949418442 0x16862d081d29027)) (q (w 0x250e1a5834707cd 0x24ba4a2c5491145 0x24be1f483e3003e 0xd7421683790969) (w 0x25260e484d0928f 0x10b2444c1f91111 0x252e32383a9076e 0xc9422488271241))) (q (q (w 0x38c047810c8893 0x38e2818604811f 0x93425a82af0475 0x131c2a6854f06e6) (w 0x106415784b48c0b 0x1dc2413c54d0a9e 0x157421647718a96 0x107c2af4921896e)) (q (w 0xac4490494d893a 0x15423b8c7710aa2 0x127c157855f0826 0x1bc4413894d0ee2) (w 0x21dc1a586bb0a3a 0x13d404686050652 0x242c2b0850309ee 0x1324174854e8c0b)))) (q (q (q (w 0x5dc378824b0292 0x23430285610a3e 0x181628184f709ea 0x1dc62588375096d) (w 0x199c350812b0fc1 0x137a333c69b0cb6 0x169c0ea48278c46 0x1214490c6830b4f)) (q (w 0xabc18b866f00c2 0x5d428c817d033e 0xd2c24681450476 0x253e27b84f5011a) (w 0x254608e831d0601 0xdf44a8812711c9 0x11ba4a9c4b906f2 0x9c02d83eb122a))) (q (q (w 0xd844a88009024e 0x12d41a9837306ee 0xf5c1ea809912a6 0x251c15d86bb0802) (w 0x146424283eb0c0a 0x5d40bc8143100a 0x23424681450476 0xca43b8855d09ee)) (q (w 0x245627a890b0696 0x18b438d815103ad 0x251e022806a8c5b 0x2064338862d09bd) (w 0x2442b866700c2 0xf5c1ea8947004e 0xfac30286bb0802 0x51411d82b11216)))))))) (q (q (q (q (q (q (q (w 0x19bc27b84f5011a 0x12e43c3867687ab 0xf541ae839f096a 0x201424283eb071e) (w 0x2454158831702f2 0x13dc04681450476 0x134c28c848d02ea 0xd2c194894f0ee2)) (q (w 0x12d21eac4f51216 0xa7c0a484cb0332 0x92c191835d080e 0x23437883290c5b) (w 0x16c05e80268ccf 0xf2c2f785e30712 0x1d7433b83eb0666 0xd8c2af800909a6))) (q (q (w 0x2341c78353083e 0xe263bf866e817b 0xc7c43c844310e5 0x178c2ff83890d1a) (w 0x17cc2f785eb0b62 0x19dc1f583330796 0xd3405e886309a6 0x199c19e8345080a)) (q (w 0x123c204839f0c5a 0xe3c10b860509c2 0x147437882731216 0x13dc27a808d07aa) (w 0x19e421c867e817b 0x1c041e5c467069b 0xe261f583890b5e 0x107e12588670fa1)))) (q (q (q (w 0x1a1c0fd81350621 0x171420780df083e 0xf2c30485ff0b96 0x195c34684390a56) (w 0x1bc413986890d02 0xf4c2af84d30712 0x9cc05e86bb0802 0x85c30283d50a3a)) (q (w 0x13dc27a808d071e 0x1e6405ec90b07d6 0x19dc19985de8713 0x13d44a686ba8797) (w 0xaec026836687ab 0xe2419283d5073e 0x1dc425b84b10392 0x92c0a486f10332))) (q (q (w 0x23405e81770a3e 0x97a1c4c4f709ea 0x19c433f86790a56 0x181410b809d04e6) (w 0x147c3cc8943073e 0x2f428d84f709ea 0x1b321eac3890aba 0x107c33b87bb0d06)) (q (w 0x1bc42428353084a 0x4c4331441f811a 0xccc33b44258cea 0x188c2d7c745070e) (w 0x12e4337806109b2 0xf5435d841f096a 0xe242698799064a 0x92c24281490332))))) (q (q (q (q (w 0x147c0bb851b0de2 0x13dc27a808d017a 0x12c44a482ba817b 0x1df42ca43898ee2) (w 0x16721eac52d058e 0x158c40d441f8ae2 0x177e25c84330b3b 0x17be106820b0291)) (q (w 0x792316c1bb0351 0x114415465782be 0x2474333c1e903ce 0xedc1d546818576) (w 0x2bc13846878836 0x6ec15c46cd82b2 0xccc34c475d857e 0x1e1e12982b68efb))) (q (q (w 0x1f460b8816b03cd 0x35240dc2e9112d 0xde4267402f805e 0x218e2a8854f1057) (w 0xaea48ac4c90961 0x1e1a4a3c1910c52 0x10ec33647878496 0xd5c1c1466d8872)) (q (w 0x25361ab83849293 0xda24a7c3a31261 0x9c21b4c4310f66 0x134c489495182b2) (w 0x19ac22386ac92a7 0x140c2a7466d8cda 0x255e16d831892ab 0x15442a7819f1055)))) (q (q (q (w 0x256612a87871057 0xc624adc2e5056d 0x67c4a9495d8aca 0x1b4e26986d292a7) (w 0x1f424afc19f096d 0xa6c18e4961833e 0x12ec33d49638aca 0x158c4ac831892cb)) (q (w 0x8c05c495985b6 0xa5418c496787c6 0x6c01081ea92d3 0x9bc135892b0aba) (w 0x19ec0cc867292d7 0x20124b6c5290a5a 0x147428f896f8696 0xc94402852292e3))) (q (q (w 0x20164b88511077a 0x25ce1b180f50859 0xae1a1800d0055 0x6c401585810281) (w 0xe32015c07100e6 0xae2039c38b0646 0x94412b87c70096 0x6fc0e281e68363)) (q (w 0x11c0d443438aba 0x13bc23c41a983d6 0xe3617589088717 0x19e22c0c2e1062d) (w 0x25d633e89098a62 0x25de28782e50a9d 0x139a4bcc29b0b01 0x19f44bdc753115a)))))) (q (q (q (q (q (w 0x25fe147852292fb 0x10aa4c0c3570821 0x12ec367498381ee 0x261617b85508d9f) (w 0x75a4c3c1850929 0x14b42ab47078e0e 0x262e21985529313 0x2636339852d0cfd)) (q (w 0x263e09a82790f59 0x14bc23986c70aad 0x264614585228d8f 0x264e10682870639) (w 0x944278808d047d 0x265e128826a932b 0xc5a4ccc3f10cbd 0x79a4cdc20b05e6))) (q (q (w 0x21411f4047808e 0x157a4cec26f04d6 0x159433a499f89a6 0x4e443886629343) (w 0xbc41cc4871824e 0x1bbe0d086ee8733 0x162023c04703d5 0x4942a9803f06fa)) (q (w 0x1ffc33d49a3823e 0x18437381d5070a 0x5bc0f546e78cde 0x67449547ff82ea) (w 0x25724d2c2b90576 0xd24aec29d05be 0x1dec26e49a78692 0x1b0c31189a98866)))) (q (q (q (w 0x25406e49ab8afe 0xc8c1938406935b 0x194e1eb8652935f 0x1a1a4a2c3c11289) (w 0x118435e46878116 0x1cf6269873c8d7b 0x26424d8c1370ce9 0x158c2c049918aca)) (q (w 0x25de2b089768b03 0x25724aac56112a9 0x159443e495d8272 0x266e2b1899a90fb) (w 0x261a4a8c0b712a1 0x134c37749878a6e 0x20ce2b088328ddf 0x24ba4acc14712b1))) (q (q (w 0x14d43de492f8036 0x1bf629686fc8f7b 0x1ae035800300d9 0x2322036c565102d) (w 0x113444848178ac2 0x232600389389123 0x1ada367c5290d9d 0x26ce29b8939858a)) (q (w 0xe1a4dac1bf099d 0x7924dbc33300c2 0x11cc23f462d8c5a 0x26ee14083169373) (w 0x5724dec3330901 0x1baa4dfc23f000a 0x9ba4e0c6010e4e 0x13cc23c49c392e2))))) (q (q (q (q (w 0x271e0b4899c938b 0x9b24e4c2570a39 0x14724e5c51d04a2 0x13424e6c4850aca) (w 0x12623b8c4b10ee2 0x20c07e49cf86ae 0x274e04180b893a3 0x9b24eac0830571)) (q (w 0x37c3c249d78166 0x27660df82b68f0b 0x5224edc1910d01 0x82c40549dd8452) (w 0xee61dc851093bf 0xb6c3aa81db062d 0x16fe2c885be8eab 0xa6c4f0c20d062d))) (q (q (w 0xaec02680fc93c7 0x134c34049e5923a 0xe7c01149e7833e 0x27064e0846c93d3) (w 0x191a4f5c0f70859 0xb9c4ee49ed86c6 0x258a4f7c2bf0576 0x8d415b49f18276)) (q (w 0x27d61f5899093e7 0x8d4437802104d9 0x55c4ee826c93ef 0x15944f149f98042) (w 0x27ee1a5848c93c7 0xd2c46349fd8a3e 0xfa41a2878c918f 0x10744f2434587c6)))) (q (q (q (w 0x14341dd851e8f1b 0x4ec18c49ff8ac2 0x7400d826e9403 0x8d411485109407) (w 0xafc02286288a23 0x281e0ac81ec940b 0x12da502ca05056d 0x134c3b44a0989a6)) (q (w 0x7142584a0b8da6 0x2d41364a0d8ee2 0x32c1ed80ba816b 0x5d40b4899104de) (w 0xae443a831913ba 0x12b42174a0f8aca 0x69c27d867908be 0x1c04387e10646))) (q (q (w 0x19fc1ed80bb080e 0x117e06583eb024e 0x1f8647c8803034d 0x2ec23b83d70f69) (w 0x157c3f080070346 0xef406588f308be 0xb8416f89910a3a 0x9b40b7815502ae)) (q (w 0xa1c0b4831d0566 0x159416e82db0292 0xfac27e884488bf 0x258c4c8851d024e) (w 0x19e421e852b0aca 0xafc041800901f6 0x198c160826d08be 0xa1c170867f05be))))))) (q (q (q (q (q (q (w 0x5240b7816902ae 0xa1c13582dd05b6 0x117e16e82db0292 0x15fc25886410c49) (w 0x23d44c8462592fa 0x200e05b826e8fc3 0xfac2a084fd00d9 0x19fc2bf87b90c82)) (q (w 0x111c3a582c1025e 0xb7c33182e10cfe 0x4bc331445f88be 0x199a47cc2df108b) (w 0x1840eb466781f2 0x11b4304871b03fa 0x19ec269866f02a2 0x111c47c86070a52))) (q (q (w 0xb8433f82df0cc6 0x12fa22fc45f0ce2 0x19544398885090a 0xfac1f883ed07de) (w 0x224c33b8333063e 0x14ac3a287590cf2 0x17fc30185270a52 0x208225fc46d0c0e)) (q (w 0x12fa410c52b0afe 0xb8433f844711f2 0x159422f82df0cc6 0x12fe14288a488bf) (w 0x1542439c2e50571 0x55413748a58ac2 0x2bc09d428d851a 0x140c28e48f984de)))) (q (q (q (w 0x284e17082b69423 0x1a4a50ac2e10a9d 0x198a50bc5330a5e 0x1cd40ea4a1981d2) (w 0x24fe49f85948e6b 0xd142154a1b82a2 0x1ece230839f0f66 0x1af61a3834b0d79)) (q (w 0x75c0e98039126d 0x12dc4e282be926f 0x191c07d85590346 0x66448a49c58ab6) (w 0xafc25687b4922b 0x156c07c87d7074a 0x24bc31d86d2895b 0x7ec187463b873e))) (q (q (w 0x18ee2ad863a8faf 0x98a497c9f904dd 0x1de03b8a1d843e 0xa9c154803d0319) (w 0x28861be84d0943f 0x22511c28b04d5 0x5443454a258162 0x261a372c1d70dca)) (q (w 0x1c11d49878976 0xadc13281e6944f 0x28ae11a84f89453 0x204a50ac5631429) (w 0x69a2d5c2790b56 0xe1a516c79d0952 0xaac2084a2f8666 0x172c41e42ab8a72))))) (q (q (q (q (w 0x28c621f85cc8823 0x18da31fc2d30c7d 0xe40c74a3391b2 0x17f629485fc946b) (w 0x28de221843f0bb1 0x28ce1238a3309fd 0x28d60e98a3503ad 0x2672518c4431461)) (q (w 0x8bc15c4a3989c2 0x28ee0aa8148845f 0x1cb2502c19d1409 0xdc42e9472d8346) (w 0x8dc3fc84fa86e3 0x1fe630d84948ba7 0xe1251ec43908d9 0x2712412c4d9104a))) (q (q (w 0x82426f49c586c6 0x29062238606947f 0x5a40af4a438cd2 0xbb414987c4948b) (w 0x141c14a851e8527 0x291e125814885db 0x262a524c5030aa1 0x1c0426e846d0972)) (q (w 0x262e2e385c90eb2 0x7a40f3801d02bd 0xeb61d685009497 0x1dd2434c4fd10d1) (w 0x10ec30347758a66 0x293e1798148949b 0x16c410f80770c91 0x96c0e940778b2a)))) (q (q (q (w 0x14b42ca871b0baa 0x11d423f421f87aa 0x294e21c854094a3 0x22d252ac1fb03ad) (w 0x295e202887b098e 0xeb627383ad09d5 0x74a527c2ef149d 0x23411d4a5982fe)) (q (w 0x164c2fa83f694b7 0x6e40e284b287ef 0x17d610e8a1e8b27 0x201250fc1fb10b9) (w 0x153a52ec97104a2 0x25aa12ac25504a6 0x26a4303496b808e 0x15fc35b86230582))) (q (q (w 0x16a44638a109353 0x29241a5883a918f 0x181a52fc5a91422 0x143c4fe4a618866) (w 0xfac36249fd9116 0x1214532c52314c7 0x29a60a289fc94cf 0x211a535c14b0901)) (q (w 0x10cc236484784e6 0x1f6430c849894db 0x137a538c47314df 0x26ac31183eb0f2a) (w 0x94c13549ab8afe 0xcbc23e4a73849a 0x14e41ab8776865f 0x29d60aa899c8eef)))))) (q (q (q (q (q (w 0x216e286849d10b5 0x7e453bc06103a9 0x14a429586a894f3 0x29f600b80d894f7) (w 0x9d413b81ff0281 0x25aa53fc30d061e 0x67442a4a8182b2 0x2a0e1e3846290ab)) (q (w 0x27bc542c1bd0245 0x6ec1804a8785ce 0x2a263af82b9057e 0x52c0e881eb0cdd) (w 0x1d9a0e8c1ef00b6 0x80c188476783f2 0x18fc53f4a8b84ee 0x2a3621c860694ff))) (q (q (w 0xfbc51b8a3114fd 0x170c54586c50c0e 0x19c40938a7f8afe 0x1d143118a3e951f) (w 0x13c421783530706 0xfac3f8851f090a 0x21842174a918ab6 0x1f3c2ff83530bd6)) (q (w 0x1843b3486188de 0xae40be86df0582 0xccc4308a91057e 0x19ec33c867d01ee) (w 0x2a3c294852b0a4e 0x2a323b3c1270546 0x3dc33c88618a56 0x2a3454282ba951b)))) (q (q (q (w 0xa7c066814905ce 0x1d9e0938767052e 0x19fa16cc5bf05b1 0x2a1c4ee45bf8ece) (w 0x32c067826f02de 0x156c148851f0a3a 0x1f7c54381488ecf 0xaec0208122950b)) (q (w 0x10e42958540950f 0x1b061ca86c0951b 0x27dc21c852b0cfa 0x3cc07b80090cf2) (w 0x1892547c75701be 0x2a1c16082af08f2 0x144404b8a850012 0x8a43a5876709fa))) (q (q (w 0xa443ab8217046a 0x5240b785228c4b 0x9ac17182e70196 0x2a3c31282b904da) (w 0x19fc2df82910ab6 0x132e26584b28b7f 0x189629485270d5d 0xc7a3b3c3330905)) (q (w 0x12dc277851f07d6 0x19ec270855b056a 0x16fe2df813c863f 0xca4542c48b0a45) (w 0x2a462238662950f 0x1f0a549c66d0c0d 0x132a196c32d07de 0x16fc33a44cb8332))))) (q (q (q (q (w 0xaec18981e88b7f 0x2a5e5488606952b 0xfac3dc4a998cfe 0x2a761a780349537) (w 0x2a7e09c81271531 0xd4c15b831f1529 0xe0c02d866f0dbe 0x17fc3a28a2f136e)) (q (w 0x19ec33e833308da 0x2a44294852b0a4e 0xa8c14e867f08be 0xc7e54f8139024e) (w 0x1b7e40581b90f4d 0x1b7a0d8c1b10291 0x5bc13746df8ab6 0x16fe18f85be952b))) (q (q (w 0x2a1247ac8f50a45 0x112c118814910f6 0x25b433c867d089e 0xaec53f852b0a4e) (w 0x49c09e81170222 0x16fc33a867f0ab6 0x44415c4a858ce2 0x2a8609e8a9f822e)) (q (w 0x2a22542c5bf150a 0x2a2654f845b082e 0x522551c96d14fd 0xaec5518aa5853e) (w 0x19fc09381170222 0x92c338813d0cea 0x45e2df8a851512 0x147a542c3c10a21)))) (q (q (q (w 0x156c09382911536 0x45c3a58a850866 0xc7c2df8aa10b7e 0x9e4052876e822f) (w 0x16fe1a58406863f 0x2a2628f851d0776 0x1952410c4391041 0x7ec35b4a9b814a)) (q (w 0x223c524823c9543 0x2a8e17580ef0222 0x156c28782970a3d 0x48c2638058954f) (w 0x6fc0038093034e 0x156c5248553047a 0x2aa60bb814880b3 0x2ab62ad8aab8a06))) (q (q (w 0x2abe29885350d5d 0x14c4456c8ad09d1 0x13f433c867d072a 0x1c62558c55b0a3e) (w 0xba44ec471982a2 0x16602c82b893b3 0x114417580f7111e 0x2252559c13d071a)) (q (w 0x247244ac147037e 0x143c11e8007034e 0x22562ad889510c6 0x8f41ba808d085d) (w 0xb94158854b099e 0x69a267c89505d2 0x188244ac2b70e66 0xba44324ab583f6))))))))) (q (q (q (q (q (q (q (q (w 0x2ace559846290cb 0x2ade2ae8117078e 0x11b255cc4c710f5 0xaec219817d0e6a) (w 0x1b6a55dc55b0aa6 0x262e2ad81fb1316 0x129602784a50f1d 0x29242a98779085e)) (q (w 0x114417580f7114a 0x26aa3c7c55b071a 0x19ec33e81fb0a5e 0x7ec26e49ab8ab6) (w 0x2afe1b184b2957b 0x1c0426f87f308dd 0xc3c2e385c90eb2 0x157455f45c783f6))) (q (q (w 0xa44057892e957f 0x118c3c7813c925f 0x157408b83c71583 0x2ade55b82910eae) (w 0x50c06c834f0919 0x156c23184010dee 0x3bc0878463144a 0x43e09e80f701e6)) (q (w 0x136245bc8b71579 0x11b2512c46d08ba 0x248433748e791ce 0x1214337817d00c2) (w 0x24862ad84630dee 0x1afc31184bb1579 0x1a9c35181f903aa 0x66449084610d32)))) (q (q (q (w 0xb9c03082bb02fa 0x4f4087866f156e 0x24860fd88e6821f 0x19d2561c3c50135) (w 0x11b430485cb0622 0x2b1e1a68ac58d06 0x2b140de84330245 0xb9c56380f70576)) (q (w 0x43c0668273024e 0x1c0c36d40cd827a 0x1214490410f88da 0x156c37b834d0cde) (w 0x218434d4921824e 0x248609389210d42 0x2484552c2971549 0x19da066c0cd08c6))) (q (q (w 0x2adc066892188c2 0xb62559cab3019b 0x75c12281af02c6 0x1c6c36d830f03aa) (w 0x7e423686090b96 0x19bc030853b0546 0x16415d42d98cea 0x122c194405985d6)) (q (w 0x131c14f86f7156f 0x2a8c4ec88950292 0x15442a9850d00b2 0x41417582d90866) (w 0x2acc2008aa7027a 0x16606681270ab6 0xb662f3840b0b29 0x102e22284410bb1))))) (q (q (q (q (w 0x100404b8a7d02b9 0x1bdc059826f02de 0x1cda04bc2910ab6 0x1d5c56044418296) (w 0x1bb41f249d98522 0x5bc04b83ab0ddb 0x1bdc09e823504de 0x11844eb84010166)) (q (w 0xa443ab80cd13b2 0x29fa02cc55b00b2 0x49c338867f0a5a 0x75a066c6770ce6) (w 0xb0c54581d50056 0x1b142c185cb0e36 0x7e436e85950d6e 0xb0425c8ab48057))) (q (q (w 0x14cc33e8a490ffa 0x18433884510056 0x3042ad8463027a 0x19bc0668673024e) (w 0x1c1c517402b80b2 0x19d209ec151019b 0x164339402b8056 0xfac24288e88757)) (q (w 0x26a22c1c5a91422 0x217433f47078ab6 0x1c1a40cc819024e 0xeac40c812703f6) (w 0x160c33e47078cde 0x14cc093855b03f6 0xeac14888190e0e 0x1ab2015c66f0056)))) (q (q (q (w 0x295c2d443ab8a5a 0xae01586748b07 0x9bc4ca816f0dd9 0xa444eb86f70a3e) (w 0x7e438c46ed8166 0x7e4376867083f3 0x19e429c855b0802 0x184339866f08c2)) (q (w 0x19d401580590cde 0x1aa429786aa8057 0x65c15d4059955e 0x3f2355c2e903f3) (w 0x26a376c003000a 0x26e06d80d3077e 0x1c1e0a489dd10e5 0x28da0fcc2e703f1))) (q (q (w 0x5c04d48198c7e 0x26e057881504de 0x23a600180050205 0x34a4d4c48b0291) (w 0x9a406d49d9812a 0x1434194834f0fee 0xa4443d85230a3e 0x13342a94a578ab6)) (q (w 0x29f617c855b08aa 0x148c28f89a91195 0x156c148887b154e 0x16a40b7899c9197) (w 0x268a4d4c55b0a46 0xbde2ad809505ee 0x28424d1c9a90291 0x9b4137823f02de)))))) (q (q (q (q (q (w 0x2402a811d018e 0xa444d181490fbe 0x34a02ac4550ab6 0x2ac0a4826f02da) (w 0x267202ac0550126 0xbe453e8a5714be 0x156c14881470286 0x52400b89d8818f)) (q (w 0x268e05787df04de 0x3c417b829100a9 0xa4406388cb1346 0x14e41d5405588a2) (w 0x36c0b785d0818f 0xbde148826f0dee 0xb6630482d908d9 0xeae26482f912a9))) (q (q (w 0x2cc2ad840105ed 0x1ccc40a800885ef 0x232e288851e8ba3 0x25c28f851113ad) (w 0x25e2ad84010522 0x19c24d1c2210c91 0x27660308677027a 0x4c43a74a7f8cde)) (q (w 0x15ac2c380ea8e9f 0x17ec3e4807d01d7 0x10e436e874f0f7a 0x14ac33f456b86ae) (w 0x14ac0c3856a8b0f 0x2a8e297867c830f 0x2a9a489c55d1225 0x1ef2559c9771572)))) (q (q (q (w 0x12e421984930c9e 0x156c28189551492 0x2a9c554449386ae 0x255426484c710f6) (w 0x29da327c55b0a06 0x2a3c15d8ab982fa 0x1d3c2ca86630e36 0x19dc33f867b0a52)) (q (w 0x6644974ac18522 0x2a3c42b82bb0012 0x17443a5874f0cc6 0xa443ab86770cfe) (w 0xde42a8474f9582 0x21ec27484fd0a9e 0x156c33c8ab1072a 0x174411a867d042e))) (q (q (w 0x26aa274c2910eae 0xa443ab85d1046a 0x193431884e8925f 0x8d433e86790a62) (w 0x13a614887570ba2 0x1e3c04d872d0011 0x19dc148875709d2 0x13a605580088137)) (q (w 0x19bc3a7809b125d 0x1940eb409b8056 0x165449f871b030e 0xde01b81d48e5b) (w 0x26e53f809b0ce5 0x61c2b580370f91 0x16540a785fb0e36 0xd5c29a872d0dba))))) (q (q (q (q (w 0x19c423086790cfe 0x2a9c55c8896806f 0x165438d84010926 0x19ec29a85570c36) (w 0xdc33984610cf2 0x5f445440378cf6 0x15740a8893f08fe 0x192c25c85570c26)) (q (w 0x1bdc28f848509fa 0x19fc295834d0ab6 0x61e20084610cf2 0x66415b82170efd) (w 0x9cc14b829f0292 0x16542d88671030e 0x118433c867f0a56 0x14c40be8a1a830f))) (q (q (w 0x193c559867d112e 0x61c33884610cf2 0x275a01bc673006e 0x25c28f80d71586) (w 0x2cc2ad84010522 0x29f40a440978ce6 0x9bc561816d14ae 0x147c06b89d701b6)) (q (w 0x156c2008291154e 0x26c01b80970166 0x147a01bc02b0cde 0xda04bc2970a0e) (w 0x26f201bc66f03f6 0x14d4358409b82a2 0x4f20b6ca7b0d5a 0x7ec53f418780c2)))) (q (q (q (w 0x172c16c44938cde 0x7ec09b8061061e 0x19bc16084610cf2 0x171a16cc0370926) (w 0xa442ad82c1026e 0xde337803705b2 0x4c24087f3079d 0x9d42b685670152)) (q (w 0x24fc2ea818304ee 0x1b742f8855b0e32 0x54403b85570c26 0x1de338852d058e) (w 0x172c16381370619 0x1da16cc52d0b2a 0x6ac16c827303f6 0x1da0d5c67f0cee))) (q (q (w 0x7ec338821f02fe 0x19dc0d58aa50cfe 0x6ae2bf882680ef 0x148c33e84850a66) (w 0x87e43d855b14be 0x87c13981371315 0x2af216cc1fb14fa 0x154c2bf84b90c46)) (q (w 0x87c33e84550a66 0x2a940fd855b14be 0x193c33e421f85b2 0x26cc35b867b0a66) (w 0x87c3318131058a 0xdc337807703f6 0x8841ca84ea80ef 0xb660988938843f))))))) (q (q (q (q (q (q (w 0xdc33f813710b9 0x118a2b5c66f03f6 0xb142e3405580aa 0xa4402a86630262) (w 0xac33782a30ab6 0x1de2b58077006e 0x14b409bc1370d6d 0x19bc0fd80370cfe)) (q (w 0x1aa203bc0770582 0x4722b5c6b10872 0x198a0e3c2fd038e 0x7ec15182d900aa) (w 0x19e42c1867c80ab 0x14dc29c85330cf6 0x156c249829100aa 0xac337803700ee))) (q (q (w 0x13dc04686f080ab 0x296c27b407789ea 0x7ec09b449389ea 0x118433c85390582) (w 0x12644aa8752826f 0x6143bb83570972 0x14e42ab861b0cf6 0x139c23887ea8933)) (q (w 0x153c2a984fd08aa 0x19f41108abd0972 0x156c17b86710c9e 0x118433c85390aba) (w 0x7ec16c86630932 0x18c42bf8623026e 0x118433c85390c9a 0xb662ad8728826f)))) (q (q (q (w 0x13f40fd85d504e6 0x4dc33f82c71042 0x15423086790a72 0xae01b802b0cde) (w 0x19d201bc817150d 0x163c13f402b8056 0x4de283851c80ab 0x26da17bc3910b9d)) (q (w 0x7f426f43918bc6 0x1bdc242857f0c46 0x12662ad840908c6 0x5d42c1c1b90291) (w 0x19bc55784988b1f 0xe461c885568933 0x26e22e3c66f0cee 0x1a2424285cf82a2))) (q (q (w 0x19f423086f70d52 0x156c32686110b8e 0x1aba24cc4990cde 0x175650b86950a6e) (w 0x133c11e80891575 0x156c43188950a1e 0x6e444b44cf8cde 0x49c03084cf028e)) (q (w 0xb842c0831903de 0x156c24c80590baa 0x1a8a02cc66f0056 0x16224cc6a50a5e) (w 0x19da02cc02b053a 0x11fc24286f70ece 0x156c0a8867b08e6 0x133e2ea864d0c22))))) (q (q (q (q (w 0x1a2c3468473130d 0x1f6430c84cf0d0a 0x2252267c67d0baa 0x23cc451814704a2) (w 0x156c442851d0806 0x5444dc867a8bab 0x193e338864d0c22 0x149c345c52f0d61)) (q (w 0x1754242867d0c9e 0x156c3f1464f8cde 0xac32784ce8d4b 0xac14e80590cde) (w 0x133e52186a680b3 0x124c327c1450919 0x16a42818a11080a 0x19ca357c55b053a))) (q (q (w 0x1aba394c67b0a6e 0x1abe02c802b08ee 0x1cb60a382ef10c5 0x160402c855b118d) (w 0x17fa02cc6af0056 0xa7402c45af8b5e 0x14b434940598056 0x14dc29486968d5f)) (q (w 0xe1c23d84de8e9f 0x188c38d85e303ae 0x7f42bf85950aae 0x11ee33780610e52) (w 0x1a9c3518529099d 0xa7422f8318899f 0x14a433f46a38ab6 0x1a8c01547538cf6)))) (q (q (q (w 0x5b454946a388f6 0x133e08b84cf08c2 0x11ec35181270272 0x166015855d00b2) (w 0x11ee2ad82ef122d 0x156c18c82f30292 0x28444ce46a38512 0x1a8c3bbc17502d2)) (q (w 0xa242ad831d08f6 0x2cc42589d688f7 0x16be2d7846e8d47 0x5244d483eb0802) (w 0x18417982ef024e 0xac144866f08f6 0x140c4e3478f80b2 0x23dc2ad8863041e))) (q (q (w 0x10cc220899c8f93 0x1f240e2855312aa 0x23dc0f7866f0ab6 0x1843c7855b062e) (w 0xac144847b024e 0x154a220c66f00b2 0x1b6433f447b94da 0x19ec03081fd0ce6)) (q (w 0x110633784410f1f 0x24ac07d86ab141d 0x1d5c17085d1015e 0x174605984630512) (w 0x7143808a6d0b39 0x5a40eb89dd0b4a 0x1744136826f0296 0xc640f7812700c2)))))) (q (q (q (q (q (w 0x19bc2ad82e10b02 0x110401580590512 0x156c267831c8ba3 0xa2435288450aba) (w 0x5a443785d4899f 0xa2416e820f02ea 0x16422085d1099e 0x2cc33b45d58056)) (q (w 0x11b4548867e8d57 0x75c2d287010f93 0x45c355826f0296 0x133c0f785d50632) (w 0x1a942e88061108a 0x19bc2ae855b0882 0x16601580590512 0x19f2220c5331345))) (q (q (w 0x1bdc4ec44cf8a66 0x156c18e817503de 0xac337855b105e 0x31e06387088ba3) (w 0x61a2eac52d0721 0x19dc0c3c67103fa 0x19e421d86628d57 0x14e433c47098c0e)) (q (w 0x118438448278ce6 0xac09c81270b8e 0x61e0c3866e8b8f 0x61c33b8461104d) (w 0x1aca0c3c5d10b8e 0x1a522e3c5330a5a 0x171e2e386970a4e 0x17462a783730ed5)))) (q (q (q (w 0x61e015829d030d 0x6642c9842313c9 0x117c18b820f10ce 0x1642ae855b0d4a) (w 0xac14e81870056 0x22141f585ae8d2b 0x1a94422806102ea 0x52c0bd45af8532)) (q (w 0x1c6c44281d701a2 0x11b44738609090a 0x19a4353844703fa 0x156c2d7831d022e) (w 0x1a9442280610aba 0x117c0c340d18532 0x1bdc23141178056 0x1cd423745af8ab6))) (q (q (w 0x221444b83eb02fa 0x7bc18c81271422 0x19bc030855b062e 0x16bc230814501a2) (w 0x45c2ad831702ea 0x19bc0c386950532 0x9343fb40d18056 0x3441448149022f)) (q (w 0x45a0c3c1c10056 0x1d1c43845af8512 0x13a2334c67f070a 0x24aa274c26d102a) (w 0x19a234ac26f11f2 0x16bc0a4875b06a6 0x61c18e80610aba 0xa24527866f0ab6))))) (q (q (q (q (w 0x61e015805901a2 0x16be33680610e6d 0x7142c985d10aa5 0x9bc0a585af041e) (w 0x19bc2ae84630166 0xc6409387c500b2 0x156c0c3831703de 0x16be01580d10512)) (q (w 0x16942f280610709 0x13a434a814b03ae 0x7142c98abf06a6 0x1842d7820f0372) (w 0xc643e2831703de 0x15742ad866f030e 0xac068828900b2 0x13a60b786f6830f))) (q (q (w 0x156c23180b304de 0xac06881870512 0x19dc3a583908b5f 0xbd418e816904d6) (w 0x1184144855b0272 0x17461b180088723 0x51413780cb1351 0x7f406686768cd3)) (q (w 0x1184334814b00c2 0xc740a2814305fe 0x16bc1c882890ab6 0x61c01580d10cde) (w 0x16bc1c882ff0eee 0x50c0a282890ab6 0xac068866f030e 0x9bc0658884819b)))) (q (q (q (w 0xc6418b817502d2 0xa242ad80cd0723 0x33601580d1030e 0x160418b82af0ee1) (w 0x9bc11a816908f2 0x15742ad80b313ae 0x1422d7c2890286 0x3ec0d18abf1442)) (q (w 0x17440a182e10012 0xa243ab85af08c6 0x1ac06683910fbe 0x1640688289030e) (w 0x9ba015c02b0ab6 0x2a242a840598196 0x34609a8654819b 0x61e32e85390cb1))) (q (q (w 0xe4634485390d09 0x16be32a812b0cc5 0x19ea334c55b1401 0x14d44c046959546) (w 0x19a601586688d4b 0x12e41ed88b508c5 0x5bc24584d904de 0x1d6433e8a11090a)) (q (w 0x11bc2ff860310da 0x293c33989a907d6 0xa2c334845f05de 0xac2d781cd0ab6) (w 0x4442a94669839a 0x5240e286df0e6b 0x156c17a83170632 0x156c0e2847a8e6f)))))))) (q (q (q (q (q (q (q (w 0x1d14373447b85ea 0x11ec30485ff0e36 0x15740a48737038a 0x156c17a831703de) (w 0x156c1ed852288f7 0x1dec468473784de 0x1cdc23187f108a2 0x7bc23d816902ea)) (q (w 0x23dc2ad82f5062e 0xbd42ad828b062e 0x195409981cd0cd2 0x15ea23dc1cd0056) (w 0x11ec33a4669850a 0x1cde099865488f7 0x1b9c3b5c1c5041d 0x1c6c0f7855d039a))) (q (q (w 0x1dde2ff87450c12 0x10243bdc34d08d9 0x19e23bbc7770fbf 0x28bc425c67708c2) (w 0x22562ff874500c2 0x1954451c3f108dd 0x22540e6802b1096 0xc5c18c81270eee)) (q (w 0x23423bbc28b0ab6 0x15740e686e70972 0x17fc3a286e78e36 0x5d44fa846f0c12) (w 0xc6418b812703de 0x1dde2ad8777050e 0x1b7c07b8a831095 0x734015813b041e)))) (q (q (q (w 0x156c18b83190eee 0xfc435347df8fbe 0xa2c3ef46a78cc2 0x1b7c45081488fbf) (w 0x212c1e3846301ee 0x212e0e6802b0276 0x3cc0a588030011 0x1cbc36f81d70466)) (q (w 0x212c2048463041e 0x73401580610276 0xc5c0f783190e36 0x1f7c304828b0ab6) (w 0x21bc3f047df8eee 0xc5c401c16902ea 0x156c3ef8145050e 0x73401587370eee))) (q (q (w 0xac2ad88d48eef 0x1ddc0e082f1039a 0x1ddc0e681170292 0x7f437341178516) (w 0x11bc30485ff0e8a 0x2482373c77705be 0x1b9c32a867907e2 0x2a52373c1cd0056)) (q (w 0x156c036851d07b6 0x294c33f47df850e 0x102406386010e4e 0x118c3ef84fd0ef6) (w 0x45c16086e70812 0x200a373c77705be 0x27c43efc287028a 0xbfc0e6802b0ab6))))) (q (q (q (q (w 0x45c0a181450dce 0x73401587370eee 0x26208bc47b0cea 0xf0e08d81210786) (w 0x236a23dc74f0d5d 0x122c20346af8aca 0x1b9e50885a91216 0x1aca3bbc01b0f45)) (q (w 0x1ac2312c6250d16 0x23ba23dc74f08f6 0x11444c182b90892 0x44409d468b81ee) (w 0x14741fe848c8d67 0x200e52e826e8e9f 0x1234192834b10fd 0xa2c3fb82290fc2))) (q (q (w 0x21fe16f813a9097 0x12da44ac5651095 0x23c443148a18346 0x16a432984f49153) (w 0xbcc46648d58a06 0x140c4b848cd8ac6 0x1fdc0b4831691b7 0x1411f48ef84d6)) (q (w 0x26740b7815d0fee 0x158c4c8851f0a1e 0x22340888866847f 0x5d43fb89dd0276) (w 0xa2c43a86af1322 0x2772478c56305c2 0x1604136826f02d2 0x1d0447884d491e7)))) (q (q (q (w 0x14b436248f987d6 0x30439b86730cfe 0x19fc2968606922f 0xe7c33e49218ce6) (w 0xf7c311886d125f 0x24841a681fd09be 0x19dc4c884850ce6 0x45c48b83eb07e2)) (q (w 0x245e06087370606 0x24863fb822d0291 0x209c49cca190551 0x182445a857d0cf2) (w 0x19cc472846f0972 0x288c16082f5042e 0x27341f5834b10ea 0x28442d488c711b6))) (q (q (w 0xa2c39b85630a06 0x8fc2998a629303 0xa2c39b89810cfa 0x245c33980c1039a) (w 0x9b40418900922f 0x27dc22f82b9056e 0x149c3624901846a 0x21d24c0c9010cfa)) (q (w 0x264444a817508be 0xb7c18c489587d6 0x15944c081270b5e 0x3040e68901112a) (w 0x2256145867f122e 0x23c443b868b0275 0x14bc33c867b1122 0xc6409386c50a62)))))) (q (q (q (q (q (w 0x19f423c82e10ac6 0x225418181171202 0x23e40e680c1122e 0x3041818117039a) (w 0x3061458895122e 0x159414982f10291 0x2ac3db468b8f8a 0x1a2c0ba887c8f6f)) (q (w 0x2672345c5650272 0x26fc4ce4895900a 0x32c4c848f18fee 0x1bdc2ea867691f3) (w 0x30432a85650d16 0x24822eac6730cfe 0x13f40e0851d02ea 0x21c42a08319063a))) (q (q (w 0x15942bf85ff0c82 0x198c16784470a5a 0x19540e685d50ce6 0x11aa345c67f0182) (w 0x13f403683eb108a 0x198c22382cf0b66 0x21b42ff86410baa 0x19cc33f868b0cfa)) (q (w 0x20dc32a42cf8516 0x304167856305ea 0x175606086548b67 0x231c46d805910f9) (w 0x175414485630b52 0x298c11f4059859e 0x19cc33e85330512 0x16cc2ea884500b2)))) (q (q (q (w 0x192a02cc1cd059e 0x68c004423f8976 0xc6447c88f2859f 0x2a5a2d9c56305c2) (w 0x19fc29387e3108a 0x195414489010cfa 0x17562b280590182 0x226c345c52f0cf5)) (q (w 0x2134219878d0c0e 0x5243b581b90b3a 0x23dc42282e10cfa 0x5d414485b2906f) (w 0x16043f188370286 0xa2448085d50ac6 0x73406080590caa 0x3060e58a2080b3))) (q (q (w 0x1a0a144c46113d1 0x158450845b3839a 0x1a0e2b08a488bab 0x7e22d4c5610b51) (w 0x15844bc41f981e6 0x20de2ae8a808fc7 0x275243ec2851395 0x8e425648f9810a)) (q (w 0x231e2b088c6895b 0x297a480c55d12d5 0x14c410f49178ac2 0x1f8614587e0843f) (w 0xaea3efc5650fbd 0x158446a478d8f1a 0x236e2b088da91ab 0x1f823aac2810ea9))))) (q (q (q (q (w 0x14bc53847e18aca 0xedc193886a9243 0x522435c3690752 0x126c23b496b837e) (w 0x69e0dc81a692f3 0x197e32f85370cb1 0x70416d87df0291 0x5140ba87e08fbf)) (q (w 0x26060e487708fc3 0x1cee0aa84d30e75 0x12c24c3c2330011 0xbc438f498b89a6) (w 0x268e0a28a748e3f 0xbc44d4c20b062d 0x1b660fe86d89357 0x268a4d9c39f084d))) (q (q (w 0x23340a449a3850e 0x26ee17789ba936f 0x19ca0d4c1a903cd 0x83418e44cf899e) (w 0x11b42fb86a4937b 0x2d2074c0e90876 0x76c15b45f78466 0x6440a441db84d6)) (q (w 0x76e4ee81da937f 0x19624e3c0d10ce9 0x1e8a4e5c68f026a 0x22724e6c2350e2e) (w 0xba438347178e2e 0x65c383489d8576 0x12e42aa4707913a 0x22764c382b88aab)))) (q (q (q (w 0x1a6a2d0c5a1061d 0x22ca4eac68f0a72 0xf1409148b3846e 0x1c5e1198716878b) (w 0x252e02780071295 0xaea47ec8fd1139 0x243a44ec89d1296 0x22c27d490f84a2)) (q (w 0x1a9433d494b8112 0x27961da832893b3 0xaa217bc39705ed 0x17242dd830d0d96) (w 0x16ee01283e6872f 0x522365c19d057d 0x13ea4f4c5ef0e3a 0x1a8a11bc2370746))) (q (q (w 0x3ec21646a38522 0xd1c19d435f86be 0x1b6c0fd871293e3 0x283e1d087728e27) (w 0x1e463c88363084d 0x1b62508ca9b0ced 0x3942b346d980c2 0x1e5c27b4a2181c2)) (q (w 0x25023cbc51f02ee 0x1d8411d4a438296 0xdcc1b247618de2 0x19e43de867a86cb) (w 0xd5c50c82aa9493 0x1a9415286ea8557 0x186c2fd8641092e 0x12ec4c486dd0afe))))))) (q (q (q (q (q (q (w 0x207402e80ea854b 0x61415540eb870a 0xc8c19284568557 0x1a961c787bc892f) (w 0x20760a885a303b1 0x294e00280850fb5 0x13e4036851f0de2 0xa9252bc3b70782)) (q (w 0xe8c11d42a586ae 0x10cc152867a94bf 0xcba152c2a3018e 0xa9c12188dd0682) (w 0x12bc259847102fa 0x13f41d887990ab2 0xde416386c31042 0x115c33a835306aa))) (q (q (w 0x10cc1c783b7081a 0x90e24b82a3018e 0x13f42a082c70ce9 0x90c3f6855b0f32) (w 0x1c9c30882a5092e 0x1f64326857d0bf2 0x31c27084330b2a 0x2142e042438546)) (q (w 0xcbe14889d6854b 0x14f21aac2a30f1d 0x11b4300872712ca 0xd5433743b1824e) (w 0xd562b281490e3e 0x13d427b829514bd 0x1b62b2806d0a3e 0x7f438c80590ce1)))) (q (q (q (w 0x120426b81d2881b 0x207438d86110702 0x193432587bf02a2 0x19bc02c86710b2a) (w 0x12d4257817d09a6 0x1fb41c784ed1492 0x14f62b2879909fa 0x159414d879b12c5)) (q (w 0x31c1d883550c03 0x15943cc84fd0546 0xec62c9831a86ab 0x192e21981270c0d) (w 0x18040a483990761 0xd542ae85650c96 0x141c1bc83730a7a 0x125c3cc8a570652))) (q (q (w 0xa8c063843308b6 0x19fc33c82430aca 0xd56139883c8487 0x1fd21d8c99f0cdd) (w 0x90c063853d8866 0xa644de42438546 0xa4c38f81490c97 0xcdc370478f8272)) (q (w 0x24c05680d48dc3 0x1efe19188d68f37 0xc2a410c5390c0d 0x140c3cc48d783f6) (w 0x90c46ec7bf0ac2 0x13dc1d185c0937b 0x20ec4a1847707be 0x146c2d482a3137a))))) (q (q (q (q (w 0x170612185610a06 0xec24dec7bf0f31 0x208434d83b1821e 0xeac0a449d784e6) (w 0x23744eb89c7052e 0x5dc2d484330b82 0x170612185610a06 0xa961ee82a50df1)) (q (w 0x13624ebc1e70055 0x45c4e386db0af2 0x22a40f384b90cde 0xa4417c86f30a9e) (w 0x1dc132824b0292 0xa8c46e847709ee 0x12142d4827302ee 0x90c2b085030a36))) (q (q (w 0x214a03bc5c10aba 0xc3426c82c10972 0x182430185cb0eb2 0x9cc410869b08da) (w 0x140c28d84850b52 0x2ab455389c70ac2 0x20ec1a383e50756 0xa9403b88dd08aa)) (q (w 0x16a428d85c10aba 0xa8c21985610a06 0x158c39640778486 0xd1e2b1899e854b) (w 0x11da2bcc5391271 0xa540a485c1919a 0x140c2d4817700da 0x90c15180770ac6)))) (q (q (q (w 0x1de23b873e80db 0x28642bc880f081d 0x17fc2e286090afa 0x17161f584670af3) (w 0xa8c371853d00d9 0xb0428185c48a7b 0x29cc17d45c58a72 0x9e43ad88db0d12)) (q (w 0x19bc41e84d304e6 0x1ce430481fb0b96 0xfac151869b08ce 0x1974335812b0582) (w 0x11641b985c50802 0x158428183bb1276 0x1b421982430a7a 0xcd4510810c8d13))) (q (q (w 0x176c2c685e90122 0x6d4262861d0c3e 0x1d6424284d911ce 0x180c2ea858b0e8a) (w 0x58414d86090bfe 0x2334177814908da 0x1974335812b0d12 0x24ec1b682c10b8a)) (q (w 0xeec29d843308b2 0x100412185030ac2 0x20ec29e848f00da 0x1b6121806d07fa) (w 0x19d432a81290cc5 0x186427e891a8253 0xd5c3ec823f0f7a 0x1e8c2dd89cc847f)))))) (q (q (q (q (q (w 0xcd632988008487 0x22da29ec3dd0f45 0x7e40a445bb92ca 0x8d419a87b483f3) (w 0x17160ce8008866b 0x176e3f684f10f31 0x19ea32ec17503cd 0x10cc0b6867f047e)) (q (w 0x1a26088831a847f 0x1b3c39384870491 0xdb425d87d90d86 0x5b4270843308ae) (w 0x8fc35486ad0c72 0xb04340423f88ee 0x1cf2124c30d03de 0x1fb2354c37906e6))) (q (q (w 0x28aa356c3b70776 0x103a396c3b70782 0x1c6c2fc81d50f0a 0x19ca3c2c5950fb2) (w 0x1c9c2eb47a380da 0x13f433f87d90bf2 0x1fb43cc85db071e 0x1e622ebc4330fea)) (q (w 0x1692276c7ed09da 0x5f4400c1d3117a 0x203e0fd84ed096a 0x208609a8279021d) (w 0x20843308401101d 0x14ac350868d02a2 0xdcc1bc84330bae 0x115c3d186a90cde)))) (q (q (q (w 0x175e11f84970d5a 0x7ec33780610f09 0x1fb41c784f30cea 0x34430346618cde) (w 0x198420087858cea 0x54440046618866 0x14ac350868d03f6 0x12bc259817d0cc2)) (q (w 0x1aa433785d70ab2 0xdcc1bc84330f46 0x125c11f86ad08ae 0xc6414e83c28baf) (w 0x103c2a080df0582 0xe3c1d184fd0a0e 0x1c9c09387ed0f32 0x1f6430383eb0bf2))) (q (q (w 0x10cc34b80c70d86 0x115c1bd845b00da 0x175c2b284970d5a 0x444300814886f7) (w 0x141c15b82b90332 0xb7c2b287990bb6 0xfac2c386c28787 0x10cc2eb837b0786)) (q (w 0xdee11f849708b6 0x115c43b83c10f31 0x161c3c243c1892e 0x19cc1e086a90056) (w 0x156c11f806d0866 0x2a7c30043c386f6 0x1e64283838b0292 0x132c2c386c307d6))))) (q (q (q (q (w 0xf041bc8373095e 0x156c2ae83c30f46 0x125c22d843306f6 0xb3c25a437b847e) (w 0x90c27688e1016e 0x27cc08a87a48487 0x157c12183350952 0xdcc1bc849708b6)) (q (w 0xdec39684570d52 0x17dc1674115847e 0x90e26584bf13ee 0xdcc08a855d0966) (w 0x1e8c396845706f2 0x1e8a08ac37b047e 0xde41b984b30486 0x156c2ac86ad08ae))) (q (q (w 0xdec11f8497022a 0x1a9427a41158cf2 0x104211fc69308ee 0x196430482c104f2) (w 0xeec200846b1276 0x4c42b0843307d6 0x140c11f42438cca 0x1b434881150866)) (q (w 0x1efc1218798847f 0x90e34785030ac2 0x121425c89cb1449 0x16a428d8255052e) (w 0xeac43b87b10292 0x10cc12184551076 0x90e28185610d0a 0x163407380910219)))) (q (q (w 0x54c30e861f0ace 0x239423f81b5098a 0xa6c2ea848511ce 0x162c35a808f02c2) (w 0x17fc1608a4f0256 0x24ec32c836d0c12 0xeec200887708ce 0x1efc332879907d6)) (q (w 0x1584348853b0866 0x26da047c4710a06 0xbd43d88917052a 0x1814121808f1076) (w 0x8fc24785610a06 0x1b608a806d0d0a 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289410566),(17,999917878962176135),(21,14966702233),(23,65289410570967669760229511),(27,9445872495205962678441),(35,1071953480082833547),(42,2361439975203838165016),(44,12953509935),(53,1425551),(54,8966113035201688322230),(57,209),(59,139104530284722),(61,1022572930746698239975394689047),(75,1153055109766619289),(77,1612345847042203695),(90,968375087236792467),(94,9445831977654804037814),(96,16913375373),(99,138553096355963),(102,77380587606833533654859928),(104,10201079841),(113,1139544311555645623),(116,481935191867392029),(117,12322758339498122371090),(120,120407060603014),(127,119859250954395),(128,3383607),(135,414366903604469792),(138,1135040711592984791),(139,122607827943471),(148,105563586494497),(150,1441187618846277661),(155,1153055110840385717),(158,391843407372607502),(160,222104838832168),(182,138554170359931),(187,140753864687785),(195,981886983549706264),(196,109412288162616966606446603),(211,1053939631262097546),(212,71939720181063231424790694),(213,8188133424),(216,1103484724587069579),(227,41875144472763757057525538908229812372),(232,130845172359183),(237,465521978842596042451436535976),(252,842272097640358027),(264,12886352046),(265,1053947873639292992),(271,111829881506892948957519927),(275,34456525915544702910005266),(279,846779546430816403),(283,1094498968694874259),(292,6490960389150973569731359194619936),(298,1153060608666968245),(303,549469944556175382),(324,1094495120471548039),(326,824254950418882710),(329,1153027619626918041),(338,1139544861848379573),(341,47152054982583509181751343),(364,1099000919054811289),(374,1153055109766717621),(379,34759827421229969580310534),(399,26296534923593984359268377),(400,220457719136328),(406,47833655017494),(407,118209782366361),(417,1067475718978773158),(418,8191349782456284315798),(419,1139539913240748207),(422,16913219677),(426,1441253589946695705),(429,76473524271214491197866171),(431,8191345281055344517259),(434,128657693294795),(436,8634076146023963771018),(439,826975986208353579166706761798),(440,37480722275694266527842348),(452,76171108344370893549813914),(454,1139531114798727325),(456,981886985562972214),(457,414366903872978976),(459,8681324441756512924499580899557402),(460,106115557032093),(461,133605831139541),(470,921139219441979310386612437042),(472,77379923424900609844117536),(476,1135041812513841332),(482,74054823978158554413744268),(485,117654992781386),(490,562985691509047338),(495,1049460773465284818),(496,67103316034431699526033555),(507,3283907800872843280408),(509,119311441690777),(517,224306613780509),(518,106111059746830),(527,164378196393990),(530,12886179873),(544,517946946456313882),(548,77380587507757092309532826),(549,121510733349021),(558,3023201),(559,12953559227),(573,138554170097787),(577,1612342547366469679),(585,9003105606937009897652),(587,138553297944777),(588,1089999767046414422),(594,15906463915),(598,77682450086326068823122067),(607,12416639148),(608,4612176956971091918888),(615,16241868923),(626,13651694063531701583954),(628,9445701340825587605657),(648,9298262511619103187123),(670,73450471757835527735664806),(682,1139544860908814445),(683,3473530),(691,213856219643910),(692,4612235521360850124892),(693,1135035763588415581),(694,213308745809960),(695,213310893555784),(696,222652312666118),(697,224851335921670),(698,224853617901608),(699,3449143),(700,7160294778276210400456988401565755),(701,1153060607324782773),(702,3547451),(703,3383418),(704,1139516821147680944),(705,98967926169768),(706,3547409),(707,16912441435),(711,128105185681579),(712,220455571390504),(713,1071985917487882413),(714,3539066),(715,8228094636420488282251),(716,3186987),(717,32038452888361113923944458),(718,1139540462862344379),(719,3350827),(720,19647258394225192691089440),(721,2482298),(723,468400752680058894),(724,139104530137272),(725,19647073935791654179119126),(726,3121473),(727,10470228001),(728,3547447),(729,12885303343),(731,3383611),(732,3416379),(733,8633639227031388807200),(734,1071985919098314891),(735,1049458024551973016),(736,1139544861378617517),(738,842269349062525062),(739,138554706968699),(741,3547457),(742,222656742391880),(743,13208386729564038422575),(744,1058466322579603590),(745,1094498966614499475),(746,139104530268344),(748,224306009833544),(751,1139516821147066461),(753,3481935),(754,3514703),(756,12323911287395169435718),(757,3383639),(758,3449175),(759,106114953126063),(760,3514711),(762,52178243294711966323187463104263209004),(765,3514715),(766,8389484592),(770,1139544312159944886),(771,8188035104),(775,2941281),(776,3449191),(777,3481959),(780,3416427),(781,3481963),(784,486424497910841376),(786,138554707361915),(787,65288783458239154064924822),(788,1071960626908471438),(789,8966117539351138853014),(790,579413066993516285054074077322),(791,3416435),(792,3449203),(796,133605831188693),(797,636374631107183171192447426695),(798,9445872510601139028172),(799,1842040971433844776),(801,563017030879117372),(802,3121274),(803,8191340772507713495179),(804,549472143847866394),(805,9445602256685983072409),(806,3440762),(807,15638003893),(808,63228026224727),(809,119861331779735),(811,55012618834602977764950150),(814,8781699614017601216678),(815,1053944577587634200),(819,71939166783244619765596315),(820,1153060607324774581),(822,138553096110173),(832,8781496958631842013354),(833,139104530170044),(835,133055739748507),(836,77379406785514940790972571),(837,15704481907),(842,16242262139),(849,65289927314005407328051336),(851,1135024764043100249),(853,14362787887),(854,999920627741270216),(855,106115490046112),(857,121506840666264),(858,3383655),(859,549474892694028320),(860,95668988403846),(861,9003105606939157643476),(862,1094502817254269129),(863,3383599),(864,4501523518525920698394),(865,8188035160),(866,8188002336),(867,63229099819046),(868,100617260703894),(869,842270998598467723),(870,824256600088977543),(871,8389484648),(872,71334740879533037279838348),(873,1058448728514674830),(874,1360117327257264170),(875,828762948495417479),(876,68726657867823),(877,1441187618644942880),(878,3506298),(879,8228117154419229171866),(880,8191322754810601742471),(881,128657491705979),(882,91282533276818569756532750),(883,633901773638340877042373173400),(884,8966176068551625236614),(885,1711436585058926652),(886,119857237680263),(887,1062978716488294539),(888,837771247731761298),(889,1153060609203740843),(890,76472675527300427052957836),(891,1153049062385582233),(892,139104530088114),(893,106115288629401),(894,563009331008897053),(895,103914385932352),(896,3514721),(897,2892097),(898,21542699040),(899,9334894775043940892811),(900,119857237409824),(901,102814874558598),(902,3099395317540793450536),(903,1139531664957218976),(904,3481903),(905,2398328957002448109582),(906,19647073926779507122053142),(907,6899906537966760255622),(908,549469394330574862),(909,3547439),(910,8781442908839042203787),(911,9445602256686251507869),(912,9445872482559632711840),(913,139103053766856),(914,2892119),(915,3416445),(916,15704998011),(917,9445827459208346697895),(919,9445602263284059619501),(920,1139516821147631770),(921,103366643826827),(922,77380587570790441172574363),(923,1245217),(924,3394597262067920928800),(925,8670811988390934077609),(926,1062978718233223343),(927,139104530219186),(928,139104194642113),(929,19647258394225192422604814),(930,3383631),(931,2892111),(932,1153060609137115352),(933,138550747488379),(934,1134992872366907451),(935,9445831963359810355368),(936,15704416355),(937,16913350779),(938,77378373740822466848481447),(939,842274297670213779),(940,3481969),(941,1071985917487980717),(942,102816283992218),(943,102816753819802),(944,77378373736318317330956434),(945,1918659564040838266886),(946,32340684347767820887670790),(947,1612342548507320367),(948,1071985919098216587),(949,130304007585960),(950,1360165705768886314),(951,19647258430258388293386262),(952,9298230999068712468650),(953,8191345281055680061587),(954,11585073225236054728730),(955,8965959893569615552647),(956,1103514963975757970),(957,193530959708192),(958,117660629655616),(959,1396146674501828655),(960,9445872510600199282875),(961,1747432393037717551),(963,102816753819818),(964,1094495120404332698),(965,202318528995376),(966,8154375214670621786268),(967,1153027619224264857),(968,8191345281055680200843),(969,9445868005900792004808),(970,140751985377385),(971,633899053555246745226778689688),(972,140753864687816),(973,65289927079803932852248712),(974,16040878255),(975,17833685210871661313736710),(976,58337054090517623562469515),(977,1094496220117393594),(978,1094477526070542490),(979,869297544030929050),(980,1099009715215081641),(981,9335110969269954388122),(982,549474892425592864),(983,1585317652208025625),(984,1153055659455488169),(985,1094495120403939478),(986,1094498968359362743),(987,828762948898070675),(988,67076384030752),(989,22415073354),(990,58830046847058),(991,121510666248348),(992,1630371791766306890),(993,396364600662294550),(994,9445602263833815261337),(995,134702725243050),(996,193530959200288),(997,9335124487216131956941),(998,24696946761),(999,48383478251552),(1000,1071958427885191337),(1001,8966176086144348250251),(1002,97318457368710),(1003,1441187618913378336),(1004,3407994),(1005,7969961829224554872966),(1006,563017029536448541),(1007,9298028311794096201905),(1008,9298248990374592127145),(1009,1139516821147615401),(1010,15200680133768086650940),(1011,15973728449),(1012,391851654850732057),(1013,8781713157805590659276),(1014,999917878962176200),(1015,1950088878576943126),(1016,140753059119193),(1017,140749837246553),(1018,14563623004),(1019,828762948696916136),(1020,15680281961188467425322),(1021,133605830877365),(1022,139104530301148),(1023,1071984816164249742),(1025,77380550704321693971013782),(1026,9445868005898644258983),(1027,133604757135541),(1028,23019094104),(1029,9445602263284059603117),(1030,8670969634721743126733),(1032,22482223136),(1033,11806208971389616259097),(1034,101167352135815),(1035,16980312277),(1036,4612104892779514535976),(1037,76473487157030168680571050),(1038,549469394263425038),(1039,1950094376806318112),(1041,12953526444),(1042,111233498901573041151344654),(1043,14631256187),(1044,9445872510600199233693),(1045,633901773675063213559941267627),(1046,85222285721734),(1047,9445602261634121007264),(1048,202318528995432),(1049,1139540462795325640),(1050,103366642786331),(1051,8228076619823022727303),(1052,3394597262067853819933),(1053,139103053611165),(1055,183624683593798),(1056,1842155870734180370),(1057,13355992207350704087117),(1058,1277985),(1059,1589872377649922080),(1060,8670969634721742938251),(1061,633901471369843851606483124392),(1062,1139516821147566234),(1063,1089975025887764626),(1064,8929066404872709161106),(1066,846779546028187787),(1067,1058449279075721355),(1068,118207768879242),(1069,42041805156286080216497951413611749590),(1070,562985691509030944),(1071,188022394642514),(1072,8389353504),(1073,9445872510601138765996),(1074,1139539910891774106),(1075,1058452027854921882),(1076,13651694112460438921266),(1077,599233709365912283561411625098),(1078,27716902971),(1079,1094477526137757862),(1080,1585373182512275581),(1081,1139513522210095258),(1082,106115490046128),(1083,14564384972),(1084,193522435809365),(1085,14564294809),(1086,1153049060238074006),(1087,869298644482007192),(1088,103916265373864),(1089,1139541013624946888),(1090,127557845917849),(1091,11806479192865622130720),(1092,11806479192865622056992),(1093,139103791669429),(1094,9445872505652396908717),(1095,139102986395829),(1096,77380587566307736158838971),(1097,140753462059223),(1098,77380550704322793549783220),(1099,8929070911221921120426),(1100,8965959894120512471208),(1101,1090000867967975594),(1102,4908892835657731628581331590660230),(1103,1153055659522449589),(1104,8781708649256550097035),(1105,193519885221913),(1106,139104597278908),(1107,1950085030084952078),(1108,9445872510601138766001),(1109,1062978719843696715),(1110,549502933931802674),(1111,1153055109766635701),(1112,8966176069101918019757),(1113,1094498968963309715),(1114,1139544312226996424),(1115,486439341653352480),(1116,1067475172176052429),(1117,1139544311086129367),(1119,1094478076094898330),(1120,133604757168309),(1121,8376917448676951981878433292673042),(1122,140753193648302),(1123,139104529875121),(1124,8929066404873044705419),(1125,633901470410698728166573662387),(1126,1139544861915488429),(1127,127557845295161),(1128,59379533873184),(1129,8191340768109532520602),(1130,9335147000265929326743),(1131,1441187618913452079),(1132,224854490382385),(1135,121510599155912),(1137,851282596369686674),(1138,59380607942688),(1139,57180779053088),(1140,119859250946183),(1141,12618090910408166268950),(1142,9445872510050443428021),(1143,77378373745326616365908142),(1144,73146875104243433854058664),(1145,76471679376112044857458838),(1146,9445868005901865517236),(1147,12148154542),(1148,103366643605651),(1149,32038674276311596202786826),(1150,6936818045462168944774),(1151,1058448728716075162),(1152,8228076619823022727334),(1153,4612095881731566338080),(1154,11806208973589042167833),(1155,102816485294234),(1156,14630740083),(1157,133605831155925),(1158,1058449279075868826),(1159,1153060607593193651),(1160,1094478076094881962),(1161,8670987650769452613770),(1162,9335124487216131694765),(1163,1139544309005484189),(1164,133605830910133),(1166,103366643761299),(1167,66498447071048940483936394),(1168,63229099851818),(1169,8191340776356541169818),(1170,9298023808193931870364),(1171,9298023808193931911324),(1172,6899906535768877908119),(1173,98416425255046),(1174,8966135548799832473746),(1175,120410953375858),(1176,999917328870326406),(1177,1094498968963571890),(1178,73450582456316567458594962),(1179,6125438744705404038538038238920710),(1181,77380587606835734288760988),(1182,164380478373928),(1183,549465545972727846),(1184,11437499272096421175334),(1185,1049460773398061206),(1186,134706416558269),(1187,8781492448434943377550),(1188,183625623232582),(1189,133605830647955),(1190,183625623232526),(1191,8966117537147685855366),(1192,968374537145409671),(1193,8670987648018593210506),(1194,139104530301116),(1195,9445602263284059644064),(1196,9334921798841600958624),(1197,1139513522210095274),(1198,106115422724249),(1199,8781708649256550097071),(1200,8781708627814932406441),(1201,106114684625056),(1202,15704498285),(1203,67103352950441142543122578),(1204,1153027620096876704),(1205,130304208887976),(1206,95119232442491),(1207,15638143143),(1208,140753864425639),(1209,8670969634721742692491),(1210,16242131067),(1211,139104060137653),(1212,16040960227),(1213,8929278041066222542898),(1214,1089999760872341554),(1215,1153049062452682921),(1216,76171108353383043224281258),(1217,8191345281055680061597),(1218,9445872510600199184541),(1219,842273747645841542),(1220,28455182395),(1221,1062978719843737770),(1222,16912957563),(1223,549474892358483993),(1224,127557845917879),(1225,9445602261084432310432),(1226,134704335896755),(1227,1103483076057931942),(1228,1053925882802675799),(1229,1139516820946280621),(1230,8929061902373466046630),(1231,140753260757167),(1232,2105408),(1233,8929093428670369226921),(1234,6936818041062713122950),(1235,109412682375302),(1236,9445602263833815408813),(1237,9445602261634188157085),(1238,65288783476248604570755208),(1239,119311374590104),(1240,1572897),(1241,8966117539901095993546),(1242,130307833036971),(1243,9335151508811681267880),(1244,1612351895698735142),(1245,9445872482560169648304),(1246,9445831965559035199644),(1247,842272098110234792),(1248,563008783467905056),(1249,1153055657374965910),(1250,1157554311548854411),(1251,12886147105),(1252,1153049060640751797),(1254,8965959893570152480902),(1255,13355992207350704070698),(1256,981870491076845706),(1257,819740354534367366),(1258,981890284366291008),(1259,8781654578571083301017),(1260,1558374120105402394),(1261,8781496958631842013357),(1262,842273747646120104),(1263,9445602263284059594925),(1264,9445602263833815408809),(1265,106115489980585),(1266,119311173255368),(1267,1058449279075877039),(1268,71938207521027039251513483),(1269,8191345281055143190685),(1270,8670969634171383144587),(1271,6899906535768945041562),(1272,15637995654),(1273,1094478076094898346),(1274,127556302331993),(1275,1094477526137757831),(1276,6899911046515666509959),(1277,15638143144),(1278,9445872477612367323304),(1279,139103053717688),(1280,9445602263833815253144),(1281,101167351849095),(1282,8781492450084345192587),(1283,8781474434036232470663),(1284,1058470170803429546),(1285,8670987630975357599883),(1286,9298230999068712509610),(1287,8191345281056015605907),(1288,117657945169943),(1289,1139516821147631786),(1290,1139544861982597307),(1291,128655343706227),(1293,549469394330574890),(1294,11437247068317056942099),(1295,562985691509022752),(1297,106115154460838),(1299,837769598330101899),(1300,589316285113278448538756702378),(1301,1099011913835569335),(1302,1076485117055426698),(1303,22415073294),(1304,222659493994568),(1305,4317051569789406224433),(1306,747805852612901954708832616486),(1307,224308761436232),(1308,6863017558368784269427),(1309,824257699600760999),(1310,193522435842080),(1311,24696913985),(1312,68727664279581),(1313,11437733490063571353655),(1314,100067437764742),(1315,101716839465128),(1316,128657490935890),(1317,8781469930986696687784),(1318,67076316463133),(1319,139101174472872),(1320,13209463093723405287462),(1321,7969961829224555110547),(1322,1360122824748220430),(1324,11142099159290017587238),(1325,950361788171845811),(1326,9445868005898644250791),(1328,14832058400),(1330,1153049060304699424),(1331,1153022667864743968),(1332,1153060605177290933),(1333,196823789404230),(1334,23624130592),(1335,549497984988561450),(1337,103916131229862),(1339,166029477404714),(1340,166030618255402),(1346,9298262516566905512115),(1348,9445831965558766502040),(1349,1441187618577784864),(1350,1711436585662898236),(1353,1135026963334774816),(1356,138548935082016),(1358,128104380047494),(1360,549474892694020128),(1364,1153055659522425004),(1365,9445872510050174927020),(1370,486424497910833184),(1371,128107333386409),(1374,202317387800623),(1378,864786792141226016)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2570091,get4 s2570091 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2570091 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x231a047c2490621 0xe3c524409182e2 0x140c219847709ea 0x1ce433a40e7822a) (w 0xfac212810d8b66 0xb94174814902ee 0x1efc356893b0582 0x1b4219899f0cde)) (q (w 0x45407385030ac2 0x5dc1e986f88257 0xdcc2598149055e 0x11642a582e505d2) (w 0x157428185611276 0x6d41dd8798836b 0x1b4073812b0f7e 0x39e08a85030ac2))) (q (q (w 0x28541bc88771379 0x140c2b0806d01ce 0x3cc08d40e7822a 0x1b8406280c90012) (w 0x1a0401540c99286 0x1e5c11c80c90aba 0x26d423b81cb0e7e 0x146c48b88631152)) (q (w 0x158428182eb10ee 0x128c3c381488193 0x1ec406486050992 0x20ec2818455122e) (w 0x2132064c56105d6 0x26dc4b588a90d12 0x245c3d880c9052a 0x114c175835b1076)))) (q (q (q (w 0x158428180e708aa 0x27ca036c11500da 0x22c2064c8bf0096 0x194c13640e785d2) (w 0x11dc07384bf0b52 0x140c07182351456 0x1b608a806d0f46 0x156c0d8889f0291)) (q (w 0x25fc0ba804681cf 0x15742ad80e702aa 0x45600d8a0681cf 0x522095c5fb0db9) (w 0x1fbc30b41b182e2 0x8fe2f883ce836b 0x5da121ca110ce1 0xaac33942498a0a))) (q (q (w 0x225a155c6790cf6 0xb3e2c082e1052a 0x1f8c1678295137d 0xfd42ec42cf8b02) (w 0x265c28f431187e6 0x8ac05a4335850a 0x8ae065887e816b 0x67407d892903c9)) (q (w 0xdb621986ea86b7 0xdee2e4870108d5 0x6c21c5c0f713dd 0xb0c18541b18372) (w 0x60c2b8814104ea 0x7540a6814f02fe 0x5062e5871b03ae 0xefc12780cf0131))))) (q (q (q (q (w 0xae402081230242 0x53607980070576 0x53e2378747070d 0x1552161c5630f01) (w 0x1d641878abd0582 0x11bc30486030b96 0xb5c3eb430b83f6 0x10ec0fd87388757)) (q (w 0x5244ee895a8783 0xfce3c6889a8787 0xfd61c785eb0799 0xafa207c28f04dd) (w 0x21aa041c2330106 0xdb2208c233056a 0x5644c3436d8582 0x16a2229c26f04da))) (q (q (w 0x1b0222bc8d51176 0x3e423144598a62 0x147c129855088b7 0xdcc1b344678a1e) (w 0x12ce1a5851c8953 0x1a1225ac22104c5 0x229225fc6e50e32 0x158433444c58e46)) (q (w 0xa3c0aa89008997 0x141610484dc89db 0x2782298c5f107a1 0xc5a2aac55b050e) (w 0x156c4ef855503b6 0x207c2ca41db85b6 0x15c6139810e8aab 0x19cc33c80e90cf5)))) (q (q (q (w 0xb7c15d40e98cc6 0x163612989c88b17 0x1a022ebc2730fe1 0x176e0c882dd0416) (w 0x101a09bc295026d 0x15fc3f245f78056 0x279a2fcc5290976 0x16a22fdc1c9038a)) (q (w 0x23411e460190f6 0x89e12082268c2f 0x23e0cf84d3011d 0x90623685df09b9) (w 0x218a2efc209061d 0x149230ec1470a1e 0x179436e452590f6 0x106c04583a68c3f))) (q (q (w 0x14a42bf43a7876e 0xfb41f785d8876f 0xc6c0d883188a53 0x11bc39288ea8ca7) (w 0x8fc36e465987e2 0x14dc03d423f8666 0x11bc36285ff0a72 0x14b4321407b8666)) (q (w 0x854023452d858e 0xfac3ca847c842b 0x11cc326823f0c22 0x74a321c3330a5e) (w 0x7f40ea41d383f6 0x1f7c18e41d58e36 0x76a330c28b0d5e 0xb7451441db8502)))))) (q (q (q (q (q (w 0x156c4ef820b0322 0xecc27f46698aba 0x1904163852d0a7e 0x11444f544ff8afe) (w 0x21c04080d88d0b 0x21ec14f86f70752 0x122c19283230062 0x20619186e08063)) (q (w 0x134c0f481690da5 0xba40a440d9833e 0x131c292468985ca 0x158414b89770a1e) (w 0x1a36377847a8a4b 0xfac4d8896511c9 0x1a4c11589928d27 0x9bc0ba873b090a))) (q (q (w 0xc5a115c8f502de 0x15940ba869388be 0x1aa34bc99104ce 0x8a434b814913be) (w 0x212a34bc2670aca 0x6e40338045109a 0x8d40a4880b13be 0x99c2b2801b0452)) (q (w 0x19c022884c8d4b 0x1f8434940678d72 0x1a94133856500ce 0x19fa033c2350036) (w 0x278c2c0822b8456 0x1a5c3528067041a 0x99c11482350aca 0x11411588fc80cf)))) (q (q (q (w 0x8d411482670036 0x19ec1ab83ca8457 0x234c1ef89650cf2 0x2494242848b0772) (w 0x23f447a851f0cfe 0x6c13382290ab2 0x282c03380450092 0x39c11a826908f2)) (q (w 0x1adc33a40e78286 0x1a5e0f788fd0582 0x11400d80e7008e 0x282c31280671362) (w 0x39e11a826908f2 0x1a5c02385590455 0x11e4505862501ce 0x11400d8269046a))) (q (q (w 0x232a073c0671362 0x23d424683250696 0x852115c229046a 0x156447e80470382) (w 0x39c13482670456 0x19e03380450036 0x17da073c4d312bd 0x1a54361421587b6)) (q (w 0xc8c4da85530866 0x23d41f583bd080e 0xabc0ba85230a3a 0x1b4c41b81150b06) (w 0x280c1348229046a 0x15744c380b7015e 0x8421dec2670ab6 0x19ba2fbc66f00b2))))) (q (q (q (q (w 0x17dc0bd469780b2 0x1cd409d45f78696 0x1b7c2c0882f0ed6 0x25ea352c2e90ab6) (w 0x52448a867d0d2a 0x23d423c84fd0bee 0x8d410b834b0a3a 0xef42ae801504d2)) (q (w 0x8a44c3855b04ce 0xccc4cc814e802b 0x19f44bd84990a5e 0x245439b866f00c2) (w 0x1444245814908f2 0x5428f852309fa 0x157405b8235042e 0xc942ad8267077a))) (q (q (w 0x561148987015e 0x53e33b86430cf5 0x16cc53b44998cfa 0x19541f8823e8a5f) (w 0x2dc33b80af013a 0xfac18545f7930e 0x1c8c19488170a1a 0x157408b867f0f96)) (q (w 0x17dc293869508c6 0x541de867d0cde 0x2dc23c80af0e6e 0x2a2200ac235130e) (w 0x16b454643bd950a 0x20c433f45ad861e 0xed428f45f78cf6 0x1f72321c3b90752)))) (q (q (q (w 0x19dc33f866307e2 0x1cdc3a586a98caa 0x8cc11486431306 0x2bc05b83bd046a) (w 0xef600a8267130e 0x1532321c1cd09a9 0x10ac2168779093a 0xaec25584308d5b)) (q (w 0x27fc54485490752 0x107444d44ab8d5a 0x2292356ca890a8a 0xad4356855310b6) (w 0xef432184ab0562 0x99c11982350abe 0x261c00a80b7015e 0x19541f886c4877b))) (q (q (w 0x158433b89c70e96 0x2bc1de85650957 0x12621dec987016e 0x1b4c05b809d046a) (w 0x280c13483bd0cde 0x452356c267130e 0x1b4c35685590822 0x9a411a83bd0cde)) (q (w 0x261c05b82671406 0x2bc2554015802a 0x1a6208ac987016e 0x1a7c34d865b0cb2) (w 0x1fc424284df03f6 0x1b743ac870108de 0x2bc39b89750aae 0x261c05b8015022a))))))) (q (q (q (q (q (q (w 0xef611a809d04ce 0x154c35386cf0ad5 0x12e40f781e5055e 0x1fc424284d909be) (w 0x1c0423686c50866 0x1b4c2ab86dd0eb2 0x45439b83bd0cde 0x2bc1338a0304d2)) (q (w 0x544ba8987016e 0xabc18b4015846a 0x1a4a05bc5ef03ca 0x2dc34b41158aca) (w 0x261c50180150aca 0x56114826704d2 0x198c21e89650ad1 0x2ea05bc6790cfe))) (q (q (w 0x14421dec87710f6 0x19da1e2ca85078a 0x1ea2208c975047e 0x1c1c391854907ae) (w 0x124033842d0c8e 0x3ec00188fd08c2 0x25141af4049802a 0x5d4291851d077a)) (q (w 0x1241ad81c10292 0x3ec230855f11fa 0xc1148233046a 0x1b12024c267002a) (w 0x5d429183eb12ea 0x8d40e0814906b7 0x6740f2822904ce 0x1fb21afc269002a)))) (q (q (q (w 0x10cc34387bf0fea 0x52411581c50aa6 0xd7c4d2885506b6 0x8a40f681e50aba) (w 0x674133800304d2 0x8d40248975002a 0x23f4175870886b7 0xc1ad804500ce)) (q (w 0x8d40248975002a 0x5400180bb0e6e 0x1262024c66f0466 0x27411a84791416) (w 0x124059826704d2 0x26c2024c66f002a 0xd6e13381270632 0x157c091802b0131))) (q (q (w 0x148c24584d51076 0xef422a814c86bf 0x104431850d06be 0x3cc38382bb0286) (w 0x226a0a6c00310ae 0xdcc1bc84d50346 0x154c26384d486bf 0xc9c10a855f06be)) (q (w 0xd7e00183bd0646 0x2ec230897512f9 0x85c26a855f0056 0x540018233046a) (w 0x147c27e8049039a 0x1240e6835f04ce 0x10f611a8233002a 0x22342638ab70291))))) (q (q (q (q (w 0x14342918553087a 0x734114835f0a3e 0x8d411980150092 0x68c1f9443d84ce) (w 0x147c27e897c87e7 0x85c15d80fb12ea 0xd7c28f854507e6 0x1240e6814d087a)) (q (w 0x54119822904ce 0x7542ca414d846a 0x1c8c4ba81d580c2 0x5f415a87070916) (w 0xd7c291843d029a 0x99c00a8233046a 0x191a0a6c049039a 0xc07d889d07ae))) (q (q (w 0xfac31287b886bf 0xd6c2198a850a3e 0x10f611a814d04ce 0x147c06783bf0131) (w 0x8cc1e281230242 0x10415d40cf8452 0x5421e80f3019e 0x239a067c267029a)) (q (w 0x118433683bf8b66 0x33c2af802b0176 0x8cc0ba84d5062e 0x1240e680150006) (w 0x99c47a848506b6 0x8ac11a814d0452 0x2392067c14d04ce 0x1344193879307d6)))) (q (q (q (w 0x12e411581430916 0x68c15d804d1136 0x53447a8485019e 0x99c00a8229046a) (w 0x226c46240cf86b6 0xd2c1b98379042a 0x147c28e83bd0776 0x2ea0a6c003128a)) (q (w 0x135210ac02b08c2 0xc10a855f1092 0x5d408a8300842b 0x8a4067822b0286) (w 0x226a08ac2670a46 0x122c26a832906c2 0x454383850d0a8e 0x73400a82350abe))) (q (q (w 0x33c15882af0092 0x45613385230a3e 0x25d41adcaa10ce9 0x2da1b0c2c105c2) (w 0x148c24284fd12ea 0x454015873706c2 0x7340a682150a3e 0x12406782af0466)) (q (w 0x2de11a801504ce 0xd8405b84790711 0x4542ae802b0e6e 0xac4157814d042a) (w 0x5402481cd019e 0x2de11a823304ce 0x33c49281430455 0x166024805904ce)))))) (q (q (q (q (q (w 0x19d433183c10cf1 0xfac02c82e1084a 0x53410a82c1016e 0x1240e680cf055e) (w 0x8d41198267002a 0x2de1a683be80b3 0xbac47a84851362 0x8a410a805905be)) (q (w 0x73406782af029a 0x8cc13380150092 0x7ec2d64049846a 0x16633a867f0cf2) (w 0x1e4427e85650582 0x8a41dc8511064e 0x158454280150ab6 0x162067c2350092))) (q (q (w 0x19d4331867f05ae 0xaea08ac0f300b3 0x156c3c88115019e 0xee42888327150a) (w 0x15942b084fd0452 0x33e11a80150092 0xabc02083c500b1 0x13f42b28115019e)) (q (w 0xee428883270f22 0x2a1400a855b0452 0x10611a80490ac2 0x9a40ce806703d9) (w 0x19e2b08559002a 0xd32067c485016d 0x26c408684330856 0x4361f582bb0582)))) (q (q (q (w 0x3cc33689750d85 0x156c1eb810d01f6 0x4361f585650ac2 0x191a08ac0fb0821) (w 0x454208842b11be 0x2ec20184050752 0xc04e83eb021a 0x10205dc66f0ab6)) (q (w 0x1594033866f1362 0x18941ad40418092 0x19bc2b080cf138a 0xaec16085651362) (w 0x540248067046a 0x33c07d80b6819f 0x158400a84851362 0x1242b280670cde))) (q (q (w 0x2dc05d8520816f 0x541338233046a 0x2de020804900ce 0x844019817b0291) (w 0x19fc1a685ba8067 0xff401940bb8cea 0xfac1af84110166 0xce001809d0a42)) (q (w 0x12142d980610b4d 0xabc0cb804f0066 0x19bc02080b702fa 0x1242ad856500ce) (w 0x9a41338229046a 0x16f41c44015802a 0x1eb2019c55d0346 0xa3c401404183f6))))) (q (q (q (q (w 0x5411482350292 0x8d42ad884a8093 0x1a92027c6690286 0x19a401581430516) (w 0x54479404f809e 0x13c1148149050e 0x2de0cf898a80cf 0x156c02780670091)) (q (w 0x13e0ed8a3a8093 0xac330887f11dd 0x288c2ad872f009e 0x22027c28b0092) (w 0xb84399806791f2 0xa2c1368815009e 0x224c03640498092 0x1aea027c55d0ab6))) (q (q (w 0x33e31c84f50826 0x8340aa82871201 0x49c38f8844821b 0x11ec36e41158ab6) (w 0x1a43468a40829b 0x18a433f81c90416 0x26ac331899b0aba 0x21d441b81150ab6)) (q (w 0x1a610580490516 0x456539825712e1 0x9444e1417b8632 0x65e140855b04da) (w 0x11841ce80cb0b7d 0x31c40388af026e 0x76e024855b0b8e 0x26440f6c4850355)))) (q (q (q (w 0x76c0f786c507d6 0x3320edc127032e 0x132c28783db0196 0xa0418981db0ab6) (w 0x45418b40cd832e 0x5ec2ad8281019a 0x522066c55b0502 0x1a60668069021a)) (q (w 0x3360b480911339 0x522086c0690d2d 0xf3a08ac16b0ebe 0x154a0b5c3f1014a) (w 0x4443c6417b8ac6 0x158c509884d121e 0x77c2af419785c2 0x9444fd851c83b7))) (q (q (w 0x5540d44211866a 0x25bc51141a98292 0x159411682ed026e 0xa045398318842b) (w 0xa0453442298aca 0x54137422b8aca 0x9461458a23045b 0x23e2140c01d0eed)) (q (w 0x452143c0830376 0x1ed208ac7a50376 0x20c0438287145a 0x45445f4083800e) (w 0x45611a826d04e2 0x4544a5879d1399 0x199a041c0050106 0x51c40d42878566)))))))) (q (q (q (q (q (q (q (w 0xc9428684c485af 0x8b6116826a8627 0x8b2135c37b0619 0x19a192c157051e) (w 0x1dc34a40678192 0x1a3c29b869c80ef 0x19e429a867a8193 0xd6e2b189ba866b)) (q (w 0x13d21afc4611365 0x15843a443618a06 0xbb62b282ec86e7 0x33a1bcc461141d) (w 0xa0c3db40cf809e 0xe762b084668507 0x15ea09bc565026d 0x15943aa43a98ac2))) (q (q (w 0xef600287168773 0x2da1dfc535139d 0x158430e43c18bf6 0xf5e20086a2878b) (w 0x27f2201c08d14a5 0x215c1f944118ac2 0x10f629c857887e7 0x104222ac5630e41)) (q (w 0x15843734411850a 0x166212805888cf 0x1d4a24cc4010511 0x142c152407780ee) (w 0x12ae07d86ca854b 0x23b2262c6890aa1 0xa2c06644df85de 0x55433740cd828a)))) (q (q (q (w 0x14460a284108a1b 0x32c1a58457080d 0x16a42ea890b04de 0x5244d1815508ee) (w 0x1594145899b133e 0x5244cd88f08197 0xa2c46380cd0822 0x4340658696819b)) (q (w 0x159418e835b0b02 0x33606680cb8516 0x226c1f9841d0951 0x27cc0e2859d09aa) (w 0x8ac2c18149109a 0x1240b4855f03be 0x32c066822d05c2 0x267a024c5650516))) (q (q (w 0x1a5c03480cb8aca 0x22544d18210819b 0x1a5c024828b0aca 0x21d2108c2511446) (w 0x280c06685ef0c5a 0x84410a82510516 0x9bc04280090d2e 0x174a108c28b1446)) (q (w 0x12ec37e42158516 0x56410a80088457 0x85634b84770422 0x25c412b81db062d) (w 0x1a5c0348215100a 0xa2c02485650422 0x8461a6860683b7 0x1594034899f03b5))))) (q (q (q (q (w 0x33423d40698d2e 0x12144fa40cd8092 0x8420edc6cf0d8a 0x25cc33d42158092) (w 0x29040ed84330cc6 0x12433f82150c0e 0x12608680cd00d2 0x277c0aa83b90291)) (q (w 0x1594024822d0d2e 0x95c4f440498516 0x1f540ef81dd02d2 0x1a5a066c00312e2) (w 0xc7406682290bde 0xa2c02481270d5e 0x19fa024c0690aca 0xaa42db85c31112))) (q (q (w 0x4fc08e80df0ce6 0xac06887f7042e 0x1a63378049022e 0xaaa066c13f123d) (w 0x45c33686730e9a 0x1094074410d88c2 0x1752074c4610092 0xb0c242867506aa)) (q (w 0xb0421e867309b2 0x140c3fe86830972 0x18242e586630876 0x19c20edc6030eb2) (w 0x76c23641dd8092 0x76e33c86630876 0x76c33f852b1499 0x19e433185af009e)))) (q (q (q (w 0x5220edc65508c2 0xcc4a941df921e 0x8a626887ea842b 0x7a63b48a0d03d1) (w 0x946093811f0251 0x15742cb8a450d01 0xfc0924257833a 0x47a07fc10301fe)) (q (w 0x240c33a41c7838e 0xa2e33c86730cfe 0x476093811d0b5d 0x162155c13f0249) (w 0x1c2de80990246 0x25ac0e583171226 0xc8c3f581c9038a 0x15742ad8143091a))) (q (q (w 0x271a02cc66f0056 0x20920e5c12712c6 0x17fc30187450eb2 0x72c1aac55d08da) (w 0x5240ba8061069a 0x1184015866f00b2 0x1454242839b009e 0xd5202cc55b017a)) (q (w 0xd6e2308355869a 0x5241dcc1951495 0x10462ae81cb07e7 0x28321adc73706b5) (w 0xfca21ec55d0b1e 0x49c1aa43f38aba 0x11841ad885901b6 0x5e43ff804700b6)))))) (q (q (q (q (q (w 0x16421e83f302de 0x157424285130a2a 0x12ba02cc55b017a 0xd562ae837d06ee) (w 0xd6e1f587370d89 0x28321bbc5230dee 0x29920d8c55d0362 0x156c2f781b11362)) (q (w 0xdf62308215018e 0x1bdc1f584110d89 0x854063855b0a46 0x100c27d443d88c2) (w 0x48c54944038746 0xd5420180990206 0x104417e82290646 0x10f428b829f0536))) (q (q (w 0xfcc0a187710342 0x157410a80c706fa 0x2f41cd804f08c2 0xd3408741a18ab6) (w 0xa6c0e584610cea 0x692087c2730362 0x1c6c29741b1944e 0x72c18b846b0c12)) (q (w 0x9c38d876c86fb 0x7bc0b481730c12 0x19b41be811d08d6 0x1ba415a80990246) (w 0x13ec0d88239055e 0xfac1e983db07b2 0x5f41aa810f0a46 0x156c0a187710452)))) (q (q (q (w 0xe6c02784610aba 0x43e0d0866f0056 0x26408ec12303b5 0x118400288e90247) (w 0x5a6015839b009e 0x5a4004835b0805 0x6fc06387eb0646 0x6640dd819b037a)) (q (w 0x11840a4802b0aba 0x10c0e4812282d3 0x12dc25880070b7a 0x43c0a481691226) (w 0x13c02c81a10056 0x1662ae84610736 0x664087c3250291 0x48e01989130012))) (q (q (w 0xbf41aa85bd0239 0x13c2ae8229034a 0x48c01580990092 0x11841cd8059046e) (w 0x6f4081811c8343 0x13c0d081bb0336 0x8dc091802b0132 0x48e230839b00b2)) (q (w 0x16f402181c90239 0x1dc448984b70962 0x157401580990246 0x8dc1cd804f08c2) (w 0x16f4081404380b2 0x76c09f81c6823b 0xe6c02780990247 0x8542ae8237023a))))) (q (q (q (q (w 0x164024804308c2 0x66e0f48912823b 0x6861468149032a 0x164021811d0166) (w 0x124a021c4610aba 0x157401582150342 0x4762ae819a80b3 0x156c08e81951551)) (q (w 0x13f427a846107a6 0x156c554411d8086 0x10c27e84f507a6 0x124c0248122832b) (w 0x2642ae80330b7a 0xe6c23083dd00b2 0x10c27e84f50746 0x5a44894033809e))) (q (q (w 0x4740ca81430066 0x8e427d403388c2 0x72c05d40438746 0x9bc0d480b30cde) (w 0x124230855d10de 0x94202cc0330286 0xbf405d812701fe 0x19bc015804f08c2)) (q (w 0xf744e6411d8092 0xac04c811d0f6a 0x50c11b815702aa 0x1ed208ec39b0066) (w 0x5d402c41238a7a 0xf7427d82670a46 0x103c08e855b07b6 0x1cdc05d4059823a)))) (q (q (q (w 0x1242308033023b 0x7ac00f800882ab 0xf940aa866f008e 0x157427a85170522) (w 0x3a200fc26f046e 0x15740238103019a 0x11e024804f08c2 0x11c33780490239)) (q (w 0x1e6414883230132 0xcc1cd84610ab6 0x26541e9826f046e 0x7e1388123003e) (w 0x432023c3510da1 0x124027813f038e 0x4fc09280e8819b 0x70c024804f0132))) (q (q (w 0x11408140e98382 0x52414880e8821b 0xcc1cd826f003e 0x7e0918059046e) (w 0x247a074c0490555 0x14c02b813f0206 0x6ec0f380688207 0x40c07482c10382)) (q (w 0xcc0b6804f0aba 0x264091804908c2 0x99c02c8149046e 0x2cc1cd83dd09f6) (w 0x7c05981db003e 0x9a41ee84fa803f 0x3a6030866e80d3 0x1bdc1a784f10fb5))))))) (q (q (q (q (q (q (w 0xa441eb832f0802 0x564034839b0ab6 0xb6208ec01f0056 0x474091c4f704ca) (w 0x7a08ec01f03b6 0x27c41f241238246 0xcbc20086f709e2 0xac0ac81230522)) (q (w 0x48e00f80690ab6 0x4940e3810d0c51 0x40e0248103027e 0x19bc0ae88e90199) (w 0x11842ae81490206 0x7c02c8033009e 0xe6c0918099023a 0x26c405d40cd846e))) (q (q (w 0x7e400481590cde 0x28140ae40bb8092 0x52405d80fd0dda 0x1a40668235022a) (w 0x157411b8059003e 0x239a00fc03308c2 0x1eb434d86a10872 0x13c4242851f04e6)) (q (w 0x156c43b83e506a2 0xca403989b108c2 0x71415b807306fe 0x276c0c881ef0386) (w 0x1574314804f0bb6 0x11e039804680b3 0x11a034c1c3038a 0x1a452581bf037a)))) (q (q (q (w 0x11e0a1804f0aba 0x181a034c55b1351 0x3361a680bb82da 0x18a428a80691362) (w 0x24b41e980470aba 0x8402c8493000a 0x1184001836b02da 0x57c00b801d004a)) (q (w 0xcc00f814302b6 0x118406640178736 0x6ec18b401d8066 0xac14e820b03ce) (w 0x2ea012c55d0ab6 0x94019873708c2 0x5e230834d002e 0x5e00b89b10039))) (q (q (w 0x19e41a6812b13b1 0x4bc075401d82da 0x741ab87bd00fa 0x179433c834d0422) (w 0xa8c33d816d0dba 0x26c200ec03308c2 0x1cda012c12712c6 0x940ba81710dee)) (q (w 0x1f3438640258ab6 0x17e434882cd0596 0x10e421f84430976 0x1c04311846d0ad6) (w 0x19fc0b6814d0afe 0x11840a4802502c2 0x11e0158736804b 0x7424984fd0049))))) (q (q (q (q (w 0x5e019801f002e 0x1a0c3fe81c90291 0x49c0908424803b 0x741e98176803f) (w 0x5c027850306c2 0x1bb412b40178ab6 0x264155402581fa 0xc8c19387990802)) (q (w 0x164c012804d06ce 0x276c2ed81c308ee 0x8e40a484610aba 0x13c00b84ef046a) (w 0x147a012c2bb0ab6 0x156c019c2a10e9e 0x19fc295840c80b3 0x118402c80610cf2))) (q (q (w 0xac2ad84c5046a 0x5c27780250cde 0x66423b4025809e 0x9600b8149004a) (w 0xca02cc477002d 0x249c02c83f30056 0x131401282dd05ce 0x13c2ad84ef046a)) (q (w 0x76a012c0170292 0xc8c19d83e50802 0x241b389d10746 0xb9c3ad86ed009a) (w 0x11842ae8199056e 0x11dc0a480250eba 0xfcc23b4025802e 0x118406382108067)))) (q (q (q (w 0x1c7c023404d804a 0x211402cc1270ab6 0x1a0a026c149009a 0x524027804d05e6) (w 0x1a0c0e487fc809b 0x7bc4d8828a80d3 0x1c64338407d8066 0x1f43378061018e)) (q (w 0x134012801708c2 0x1f402685b280fb 0x264019866e8133 0x1a400b807d03de) (w 0x1a2019c149009e 0x271c108407d809e 0x1f6230807d018e 0xcbc14884ef1385))) (q (q (w 0x13403e80b30ab6 0x5c0198149004a 0xce1048674804b 0xfec3cd404d8516) (w 0x2661fc824880fb 0x19e433f852b0421 0x2643d888828167 0x2cc04cc5030ffa)) (q (w 0x9402784610ab6 0x156c04c40bb9362 0x11da04cc025009e 0x79a05dc0170176) (w 0xbfc2ae819f09d2 0xa6418b878f0286 0x94015820d0ab6 0x9600b84770176)))))) (q (q (q (q (q (w 0x9404cc09908ed 0x26400b4025802e 0x118439b80b2802f 0x193a00bc017004a) (w 0x5c176813707fa 0x5c28382d8804b 0x2660ed8017052e 0x2ee23085870cf1)) (q (w 0x2ec066c50b1309 0x156c02780170132 0x3ae07f811e8177 0x13c06680bb0421) (w 0x118400b80990ab6 0x211200bc0251362 0x19ca012c7370526 0xd4c3dd404f8a66))) (q (q (w 0x1c04097846a8133 0x2ee242847f0c2a 0x54414d83eb0baa 0x19bc0a4879908e2) (w 0xd1c17786050722 0x1b8c2b084330092 0x1c8c281883b0cd6 0x12342c640cd899e)) (q (w 0xbea07ec561028a 0x33607e883b019a 0x7ec07fc4d30cdd 0xfac46f88390eb6) (w 0x33446689d50f32 0x158421985390cd6 0x140c391883b0dc6 0x211c23540cd899e)))) (q (q (q (w 0x123409883eb0baa 0x50c46689d50f32 0x1b8c26785030ac2 0x11c40a880ba8207) (w 0xe4433785d507d6 0xd1c14d81770c0a 0x40c17d81490092 0xb0407e80cd0cca)) (q (w 0x20ec37185610866 0x2ee26785030e46 0x2ec49d83bb102d 0x140c2b087231076) (w 0x291c37c40bb899e 0x40e3df80ba819b 0x18542f8824307a1 0x1814238833308fa))) (q (q (w 0xe3c0a48285052e 0x121435e80cd0cee 0x15841b985a902ee 0x217a086c4cf0a06) (w 0x514066838f1012 0x157a08ec433099e 0x52414786050936 0xff433b8a89023a)) (q (w 0x132408683eb080a 0x2ec26785030ac2 0x133c4aa87290206 0x40c22888268207) (w 0x170c1fa84f88207 0x3443b7830d042e 0x61c1c889d5014a 0xa3c14d82fb08a2))))) (q (q (q (q (w 0xb0426785030292 0x15842a5825504e6 0x4361f5837a81a3 0x17ac3be807b079d) (w 0x1ebc347807b8bfe 0x133c270810d061a 0xff433b83eb04e6 0x434135865a821b)) (q (w 0x34417c82f30252 0xfac20283fd0cee 0x9cc16080bb0866 0xec432f410d8206) (w 0x1eba08ec5610cb6 0x48e18685c90e02 0x1a3c3d783f100f5 0x1384094811d0246))) (q (q (w 0xbe413982c10866 0x140c0bb814905e6 0x40c2b0854b04aa 0xdcc05d86bd0cee) (w 0x11f203dc4cf021a 0x11c43be846d0c1e 0x121421980c90c0a 0x10cc1c984cf06e6)) (q (w 0x1af403d8291084a 0xbe41b982730582 0x4340bb814905e6 0x15842a582550a06) (w 0x1efc08184cf0176 0x4340bb814905f2 0x133c281856104aa 0x1ee081854b0176)))) (q (q (q (w 0x1754064c34b0b51 0x263426780bb00f6 0x13243ad895480f7 0x16a40bb80cc8177) (w 0x1f4456241038a06 0x2440e589550946 0x9cc066829b01a2 0x40c1f5887b1512)) (q (w 0x15742ad84330176 0x140c06780170cee 0x209c2098415089a 0x33c23b84cf00f6) (w 0x2634267807b0a06 0x49c32589b080f7 0xf8c416842a8177 0xd7c1cf802306c6))) (q (q (w 0x121453540cd802e 0x40e1b7838281a3 0xe742c6834b01f9 0x11fa086c6830ac2) (w 0xe440528151036a 0x8ec044842f030e 0x16cc310411d842e 0x4740248117138e)) (q (w 0x128c37c81e70cde 0x119c1da84710942 0x14640ba816f080e 0xb0425c84850696) (w 0x5c33b855d0d06 0x5dc3fe84c710f6 0x1ec034810d0292 0x133c4c685030ac2))))))))) (q (q (q (q (q (q (q (q (w 0x27544e3831e822f 0x22421781870722 0xb0437c82170de2 0x21ec00b86770d06) (w 0xa6c2818177098e 0x1ff414786050942 0x4340a481170baa 0x26342b0807b00d2)) (q (w 0xc3433a411d899e 0x90c1e685f30b96 0x474091c38f138e 0x1754139829b051e) (w 0x1ff4263887b022e 0x5c33b86830582 0x4340a4817707d6 0x140c2b0807b00d2))) (q (q (w 0x43639484cf131a 0x61a08bc123084d 0x1be208ec9d5026a 0xc3410b85c307ea) (w 0x2754052811d063e 0x128408b81870722 0x9cc14d828f0c0a 0xfac08686830582)) (q (w 0x5dc43b867710f6 0x140c3fe8729098e 0x26342b0807b099e 0xed42138826814b) (w 0x119c1a584a10652 0x21ec43b80a50baa 0x434281856102ee 0x26343fe8729098e)))) (q (q (q (w 0x3f2052c07b099e 0x524129858d0192 0x15840348683014a 0x1ee267807b131a) (w 0x142c48789e509f1 0x6b42cd40a58292 0x32615482a7007a 0x1ada05dc0bb0e6d)) (q (w 0x140c0bb40fd8412 0x45e10b8076821b 0x22b207ec0fd0ce9 0x4761ca8459106a) (w 0x253a091c78900d9 0x15b2094c005002e 0x9d413b878314b2 0x60c031881c8257))) (q (q (w 0x4d60538a1c825f 0x4fe34a823100ed 0x5360b3816308fd 0x1a0c2d4810d1101) (w 0x61436a41558ac2 0x556034815482af 0x56e230801712e9 0x1f8a0aec2db1221)) (q (w 0x57e0ae81490122 0x140c2b086011511 0x5a60bc8a9c82c7 0x1e2a099c1330d89) (w 0x1c0c237416d8b66 0x260425841838db6 0x656367867e830f 0x66e46c863709fd))))) (q (q (q (q (w 0x134c0c38a0d13cd 0x25a432941a1833e 0x7d413e87ac834b 0x10cc40883848353) (w 0x6c6218842b06a6 0x39c44b819712b1 0x154a0cbc049033e 0x6c36941b5894a)) (q (w 0xa44136401b8042 0x6ee2b0899e8043 0x18fc2fc82470aa9 0xdb415d41bd91b2) (w 0x12541a9817d085a 0x24fa0e3c4bb0f82 0x155c30989b909ae 0x72e30f89488393))) (q (q (w 0x76e21a84370add 0x1bd20f3c6050cf9 0x24cc33e41e988a2 0x188c2ff824083d7) (w 0xc5c2ed882283f3 0x218a10ac56305c2 0xb844f385630a06 0x1a0c1d383608453)) (q (w 0xe9c27882c28463 0x64411887a6846f 0x854170879d0452 0x574285882a842b) (w 0x854106820b0292 0x65a0aec2e10ac6 0xb84431847905c2 0x524287856302ba)))) (q (q (q (w 0x57402482cf041a 0x65c0c882d6832f 0x29820aec04902ba 0x194c09381990d2a) (w 0xb5c0a381bf0b3a 0x65e02482e10ac6 0x6fe2b185030de5 0x8dc28185c106c1)) (q (w 0x65c0df87a7056e 0x128c0af419785c2 0x140c4aa88630c0a 0x65c2b182e10092) (w 0x25d408e867882bf 0x19f4170813b08a2 0x194c27e86770866 0xb840af8049112e))) (q (q (w 0x147208ec5630a1e 0x5243f1817102ea 0x5c62b18197023a 0x514125876b0b01) (w 0x47450a815d02e2 0xadc35981a4823b 0x158c170811d0572 0x19541f888d0823b)) (q (w 0x194c093859d0972 0xb8444788970ac6 0x7bc0af86770092 0x47444781490fc6) (w 0xac2af411d832e 0x5c608e815d0ac6 0x23dc024815f112d 0x1bec2c0815d05c2)))))) (q (q (q (q (q (w 0x11a20d2c197023a 0x229c21986090fe2 0x69c24f859d00c2 0x5d40d2817d0096) (w 0x7bc0ae866f041e 0x1bec18c81270b02 0x4742b182e1032e 0x1afc53b417182e2)) (q (w 0x19bc426817d03f2 0xc64093817103de 0x65c08e86fb0b02 0x4762b182e102ba) (w 0xa9a0aec4fb0cf9 0x138c0ae41718f3e 0xf120cbc38f08e2 0x87415441a585de))) (q (q (w 0x21dc01b41a78592 0x6fe43b83a8806f 0x19ba094c1290cf9 0xac15041f991fe) (w 0x71426689db02c6 0x52434484c50a9e 0x5c0af855d0ab6 0x119c0b789d6838b)) (q (w 0xc3c13981ef0baa 0x217c2f985cb061a 0xabc1f58675084a 0x55400e88290582) (w 0xd84067838f114a 0x15742ad815f0a06 0x11dc3a980170cee 0x7603b807b027e)))) (q (q (q (w 0x9405d80590291 0x11c2ad89b1108a 0x88413a80c8808f 0x15944ab405982ca) (w 0x131c0df40bb852a 0xa540d28977023a 0x33e283867c8193 0x8f20afc4f30cf9)) (q (w 0x140c33e416589c2 0x696284867c82df 0x19f20dfc3a50cf9 0x1cac33e420f846a) (w 0x8a62708478842b 0x19f2118c7fd0cf9 0x22ec33e4235900e 0x8e6457867c846f))) (q (q (w 0x19f211dc8990cf9 0x38c33e423d926a 0x2f605e867c81c7 0x2322120c9190cf9) (w 0x13844a2424989c2 0x94e270868684a3 0x19f212ac73f0cf9 0x27dc33e42578512)) (q (w 0x99e4f9867c84cb 0x19f2134c86f0cf9 0x230433e426b92aa 0x9f631d867c84e3) (w 0x19f2144c8b50cf9 0x1ecc33e428b9162 0xa5e256867c851b 0x19f2150c4e11135))))) (q (q (q (q (w 0x16a433e42ab8d06 0xb2e3fd867c8593 0x225a167c4e114b9 0x13842e342d989c2) (w 0xbb6459867c85bb 0x19f2177c94b0cf9 0x1384427406d80da 0x246048867c85e7)) (q (w 0x19f217cc7a50cf9 0x4dc33e42fb86c2 0xc62708030826f 0x19f208ac1150cf9) (w 0x1384428406780ce 0xbfe24c867c85fb 0x19f2041c0830cf9 0x138416b42818502))) (q (q (w 0x1a6034867c85af 0x19f218fcaab0cf9 0x48c33e40cd819a 0xc8e26f867c8247) (w 0x19f2086c10d0cf9 0x10c33e4017802e 0x296052867c8087 0x19f20b1c1630cf9)) (q (w 0x1f4c33e415582aa 0xc9e315867c864b 0x19f2197c4e10c2d 0x25c33e42a5854a) (w 0x7160e2867c812f 0xada00ec01d0cf9 0x11cc1df433b82be 0xd3e4978368868f)))) (q (q (q (w 0x1fe21aac2790aa9 0xeb21abc55708e6 0x12e40bd435b8c66 0xd8648288d886bf) (w 0x19ca1b3c35d13d5 0x130c2a1436b9282 0x9601289b086db 0xa321b7c8230631)) (q (w 0x8f40f582ef010a 0xa363ff8148847b 0x47c127807f02c9 0xb4069407f8572) (w 0x93e24285d6805b 0xd5a177c6450dd5 0x6cc0c743738976 0xdf6020868e86f7))) (q (q (w 0x28f21bfc5310db9 0x12d21c8c78b08ba 0x15dc338867302a2 0x2fa1c9c9090c9a) (w 0x12400180b90802 0x2e40b48884872b 0xe6e1ca80490006 0xe6c06e87a10df5)) (q (w 0x12400180b90272 0x219c1c9439b872a 0xd96024806d06ca 0x11ec33785a3097d) (w 0xd940f483630b16 0x1ac090806100a2 0x82c02981b90cde 0x4e418a81ef0092))))))) (q (q (q (q (q (q (w 0x5240ba888480a7 0x2fc04e831500a6 0x25406283950272 0x12400180b90736) (w 0x1dc4b980c680a7 0x31e0fe871880d7 0xac030806b0ce2 0xb7c17a80490cde)) (q (w 0x1ac106896280d7 0xc05c81390732 0x124471839b0232 0x2212029c05305be) (w 0x44c37d80dd02f2 0x1ae09c82f10732 0x19c406ec07b0e31 0x7bc106866f00c2))) (q (q (w 0x4e40248299062a 0x97c11086728227 0x37208cc06d1212 0x376079866f03de) (w 0x9cc062811901d5 0x125c07540c5813a 0x158c4d68095006a 0x82c04ac7c50292)) (q (w 0x4e4062831501ba 0x3d4079806b0226 0x2fc05c839500a6 0x12433880490006) (w 0x82c37d8094817f 0x4e400180490cae 0x19bc03080be812b 0x12c0358113012a)))) (q (q (q (w 0x14c02280f501e6 0x12400180b9072a 0x8fc3f986ce8007 0x1adc1d98a32808b) (w 0x12e2fc82ef0aaa 0x14e1f5843302a9 0x15942ed845f06dd 0x1a4059406b8276)) (q (w 0x1e9c16c80f70222 0xa54411813b0322 0x159402483170636 0x19fa04ac45f0e6e) (w 0x82c2fe81490192 0x134c33d809503de 0x243204ac45f13c6 0x17f4059867b01ee))) (q (q (w 0xc5c06481ef0cfe 0x176c03588230292 0x117c4f187370aca 0x149c520406b812a) (w 0x111c4738485026e 0x7bc09380c90cfe 0x278c18b83190292 0x1e3c4ef866308be)) (q (w 0x1ae2b2806b053a 0x299c2fb40958ce6 0xa144fc822c8173 0x6bc47d40bf828e) (w 0x2fe05f810e818b 0x118a06ec2e3045d 0x43c38540eb802e 0x3ce13382e305ce))))) (q (q (q (q (w 0x68c0cc89f90011 0x43e293867e81eb 0x22088c4190689 0x21dc41983e7066e) (w 0x157c088849d06f2 0xd7403d810f02b6 0x43a088c68b1212 0x39a088c1110ac2)) (q (w 0x1ec08880e90452 0x23fc07441118d16 0x2424495800901f2 0x44e03d81110d16) (w 0x3a208cc90f02c9 0x1a2c08881130036 0x152c15d401b80f6 0x68c07d88490542))) (q (q (w 0x242400d836300f6 0x6e087815b0d16 0x3644a389070291 0xda06cc4d3033e) (w 0x50c1dc40378ac2 0x4462ae896081d3 0x44e04e826f0485 0x48633a80330f59)) (q (w 0x67c10a865d0a45 0x50c2ae855b0222 0x1940318566826f 0x4ee17482ba8273) (w 0x9cc2918485147d 0x155c3ac855b0f5a 0x51c3be8382828f 0x243403d85570bc6)))) (q (q (q (w 0x7044d883530846 0x157407481ef0b26 0x11b44208a3681d3 0xfbc1e480a70cfe) (w 0x97c13980b8828f 0xdfc1c7815d042e 0x1d6423b855b0666 0x51c023801d0aae)) (q (w 0x17fc2ab85e30cee 0x11c00b801d0afe 0xac07580e90ce2 0xbea0a3c01707d6) (w 0x11dc0a381550826 0x5c01580eb01d2 0xa7c05c40e987d6 0x155c3ac855b0292))) (q (q (w 0x25c18f801d008e 0x4dc0a440478ab6 0x14fc13a84c08173 0x5dc163888709fa) (w 0x52433f867302c2 0x156c04b831f0cea 0x16542e587d90e4e 0x2e433889b100f6)) (q (w 0xfbc1f680e9008e 0xac2ad80970cee 0x165200bc01707d6 0x21143e4404780f6) (w 0x1240ff86748173 0x88410e86710aea 0xa44247814e81d3 0xa9c33881ad031a)))))) (q (q (q (q (q (w 0xa400680e904c6 0x15cc038806f0016 0x38407281070212 0x1ec01581cd0ab6) (w 0x19cc230843302aa 0x6bc156400b8b3e 0x81c07485750552 0x19d43ba81dc801b)) (q (w 0x34038812d0216 0x55403d800b034e 0x22b2005c6730866 0x38411281a70a02) (w 0x17402f857305ee 0x14a42e686350016 0x55433184450ce6 0xfac1f783ed0866))) (q (q (w 0x118433b846f08da 0x16142e5807b108a 0x14ec023857d0b62 0x1ec2bf400b8172) (w 0x1d8a005c00b0bfe 0xe5c0ff820301ca 0x19d4162812d120a 0x90c05080a30092)) (q (w 0x172c11f8655013a 0xfc423786090e02 0x19dc33186730caa 0x1ec005884508c2) (w 0x76c19f81ca801b 0x11e26382308053 0xf8a02ec0830abd 0x3cc17c405f815a)))) (q (q (q (w 0x1c6230832680df 0x1d82001c0070005 0x11841a740078092 0x64c0e180508107) (w 0x19fc1d5866280a3 0x114442240a18cea 0x2e6345801c8147 0x9b2070c9090afd)) (q (w 0x19e107826500ce 0x14a2072c1a10cdd 0x29c1e48841107e 0x3ce1ac818881d3) (w 0xf6153803d0551 0x1162083c1c906ad 0x154c1a6410988ca 0x384075410b8866))) (q (q (w 0x38623685ff08c2 0x188c25c81ef09b9 0x3842ad810b0afe 0x1bfa085c15b08c2) (w 0x198c08582c10d6e 0x7bc07084390876 0x42e230867902b6 0x1eb4362824f0355)) (q (w 0x4de0ad855b025b 0x198c26e86ff06bd 0x15fc219843b0c46 0x4dc33a853b0c0e) (w 0x4de230867902b6 0x208c04a8a430685 0xc5c13981fd0cde 0x16c433186ff02f6))))) (q (q (q (q (w 0x181c2ca84330876 0x156c33a80490ce2 0x82429d867901d6 0x11840ad810b026e) (w 0x11841a680e081d7 0x1e3c42240e181d6 0xac070855b1362 0x22070c0e10e6e)) (q (w 0x3ae05880038006 0x211439b85650525 0x1bec01681488217 0x2b4001402d8162) (w 0xf9a001c8450e6e 0x15c1fd80d50032 0x4de07080b1005a 0xa6406981730629))) (q (q (w 0x1f44d383e0828f 0x22c0a3814900ae 0xfc09b80030012 0x49c070811f024a) (w 0xfe08588450e6e 0x15e14c840101ad 0xbc401680030732 0x1cdc0858845007e)) (q (w 0x2c4017403f824e 0xd241f3402f87fe 0xbc00180d500fb 0x49c070844b07fe) (w 0xbe01f88450e6e 0xfe07083ff00f9 0x49c01f80570069 0x34a01ac0030e6e)))) (q (q (q (w 0x49c0018035053a 0x257447440038e6e 0xbc401781c30236 0x2114093810b005a) (w 0xc52017c7370006 0xb4178802f053a 0x211439b81270006 0x640b440038216)) (q (w 0x3ac07080db07ce 0x49c200829d110a 0x211439b80030126 0x79433740039362) (w 0xb605681288033 0xdda017c1650579 0x96c153403584e6 0x4e42b6812b02fe))) (q (q (w 0x9dc13a83070282 0xc8201fc71b0612 0x1542da82cd06da 0x91c2a0405584fe) (w 0x1b7202ac055048a 0x4c36340578d16 0x223403d40118022 0x118a009c55b0172)) (q (w 0x25ac133407d81c2 0xe9c138408b850a 0x153c04581c50ebe 0x22e070855b0d12) (w 0x147a049c1910cdd 0x9c406784210ebe 0x38433b40ad8ab6 0x3841f886768163)))))))) (q (q (q (q (q (q (w 0x85c0cb40d38caa 0x3560a8876704c6 0x19ba06bc3330f85 0x174445040d981b2) (w 0x27e41198229130e 0x2742ae811304da 0x219206dc0e10486 0x4e05c8013082e)) (q (w 0x143c20b875f1511 0x3ae070855b111e 0x26bc209834b0149 0x52411c82351116) (w 0x12ca052c0e10ab6 0xed421084070ebe 0x156c06780ad04e2 0x23c33740ad81c2))) (q (q (w 0x149c009867e811f 0x19dc32886788027 0x42e07080d3019f 0x27408980d110f9) (w 0x156c326823f0c22 0x34614280d301c2 0x1ec29380eb0cfd 0x8fc068824281d7)) (q (w 0x42c33b833301d6 0x4ca068c0e101a6 0xa3c06d40eb81a6 0x4c0a487c30486) (w 0xccc07580b900f6 0x34c068810b0cee 0x1ec3dc401381c2 0x1a42198a890116)))) (q (q (q (w 0x34c070855b02de 0x19bc544830a80d3 0x29404884ed051e 0x34c070855b02de) (w 0x1b2404e87c28117 0x1ec3a580ad0292 0xccc069808b0d8a 0x1d6a045c0e10cee)) (q (w 0x25b414582f90846 0x19fc362801d00f6 0x19d4045814300d2 0x4c069855d00fa) (w 0x19d419987e88027 0x38400986770ce2 0x34c06b4013938e 0x12407082430cee))) (q (q (w 0xe043e040138026 0x195439b801280d3 0x16618280588027 0x40a045c0ef01b9) (w 0x181c1f683ef0bca 0x13c19986c50dba 0x38433b807d0812 0x4443f840a5891e)) (q (w 0xccc0ef84850f9e 0x12e447f83cb0cee 0x1f41a98423082a 0xf0407380b70342) (w 0xac070855b014a 0x1b1a052c2290026 0xccc517812d03a2 0x15742ad86750cf6))))) (q (q (q (q (w 0x2c434586dd0bca 0x221a052c9b1014a 0x15fc2e1885d00b2 0x287c02cc7d90b72) (w 0x2e3c7800a815b 0xac052855b00fa 0x4c015806b0026 0xb1c02540a5814a)) (q (w 0x21ec26382888163 0x4c16480b9880a 0xcc42e40d1814a 0x19fc4d886730cea) (w 0x1f4009829101a2 0x5c4d886c48067 0xcc03d80a50026 0xa34028871c8067))) (q (q (w 0xe0c3f8805b06a6 0x3407886c5145e 0xccc00486dd0bca 0x38433b855d0ab6) (w 0x11dc17682cb00f6 0x1b5c03e80a50066 0x36009802b0522 0x29400980170d89)) (q (w 0x364d8807b001a 0x24055845b0229 0x38410784ab0d9a 0x1f4009802b014a) (w 0x17fc05388c28067 0x294247846f0f86 0xcc33b83330ce2 0x14603e840901c2)))) (q (q (q (w 0x5c028801d0d89 0x3401980a50026 0x156c005400d9362 0x3403e80130056) (w 0x34009802b00d6 0x11d42b9860c8017 0x4e221846c801b 0x15d400bc31108dd)) (q (w 0x11b200ec01304f6 0xae16885750816 0x332019c3750c79 0x11bc23683eb0866) (w 0x1ae16a86b680a3 0x2d203ec00b0abd 0x2c0dd40a5850a 0x221c24288ce8157))) (q (q (w 0x2d616386cf0bf2 0x11e023887702a9 0x8dc068c3df0a35 0x2c497816f0ac2) (w 0x1e641c784e481a7 0x153206bc00b0fda 0x13f41c7863d1172 0x2b206dc4e709d6)) (q (w 0x2b62bf85c3016a 0x52205ac00b1019 0xc74106820b004a 0x14dc33d4025824e) (w 0x38600580ca81bb 0x1a073c00b0fcd 0x1e12a82fb011a 0xdc2075c1ef0721)))))) (q (q (q (q (q (w 0x6ac26e81b30682 0xc7416081ef054e 0x158c38788230632 0x10cc2ca857d0a76) (w 0x3be3628607075e 0xe62078c00b133d 0xc6418e86550c4e 0x250404e82730186)) (q (w 0x3c4337815104c6 0x16542d886730442 0x2a642b283eb009e 0x21b4362862301de) (w 0x123c339804f0442 0x11b419981028187 0x17a077c3ef07da 0x34202fc00b0742))) (q (q (w 0x4417b40d18016 0x34433b8a2f07de 0x139c27584fd071e 0x1d441f580f31086) (w 0x19cc11086c508da 0x18c436e87010bca 0x1a2c3ec86190c9a 0x3ce33d856501a3)) (q (w 0x3bc33b40c38186 0x844430810380a2 0xfac21981550cfe 0x1b1430385e50e02) (w 0x30c247807b0dba 0x293c04889628217 0x1594003897904d6 0x2a406a837e800f)))) (q (q (q (w 0x1d9c0978135001a 0x16c424781510666 0x24632686110b2a 0x30c00580070fcd) (w 0x90c0228676800f 0x1c7c3c7823d1046 0x198c36c866f0f3a 0x124339867f0456)) (q (w 0x30c00587e70aca 0x42c003847b0cf6 0xb04075831a808b 0x19e41a6867f1382) (w 0x42c02285650cf6 0x24433b4007800e 0x116339807b01a6 0x14e36280530c0d))) (q (q (w 0x40a022c045104e 0x1b1443085e50e02 0x263433f80b30dba 0x19c2022c48f008a) (w 0x1c62003c049000e 0x19bc061c1fd00c2 0x13c18189a101e2 0x1a2c06d404f81e6)) (q (w 0x11433740d58016 0x116005804f0196 0x32e12a8a5b05f5 0x11402482a508ee) (w 0x8f433b40db809e 0x21c432a877b1146 0x1b7438080490cfe 0x13c00380db08ee))))) (q (q (q (q (w 0xfa2003c07b008a 0x2c21640458016 0x36e0058430809f 0x1eaa075c00b0851) (w 0x2c01140f38016 0x42e00587408047 0x22e2088c00b1091 0x2c3b941138016)) (q (w 0x46e0058922822b 0x259a08fc00b0891 0x2c49841258016 0x4ae00583de8253) (w 0x27b2097c00b06d1 0x2c04041338016 0x4de00581b08103 0xd9a09cc00b038d))) (q (q (w 0x2c34241418016 0x2e005805c828f 0x22aa02eca090cdd 0xe3c075414f8972) (w 0x56e0cf866e81d7 0x19ba0acc1590cdd 0x78c3374169833a 0x6260f0866e82ff)) (q (w 0x19ba0c6c1cd0475 0x92433741918e7a 0x65e366866e8327 0x19ba0cec9510cdd) (w 0x9f4337419f93c6 0x69e333866e8343 0x19ba0d8c1cd11ed 0x7341de41b99316)))) (w 0x3c6078866e8377 0xe1c4550cdd 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,220453289410566),(1,1761313),(3,106115354779680),(5,1153024321226170482),(6,4206335084793312657414),(8,63229099368455),(9,193522435727392),(10,102816619585687),(11,1837662167114186777),(12,792727004046802990),(13,118205755318287),(14,871547568987104129643635277849),(15,8117432186925086769185),(16,100617260572822),(17,118761685926023),(18,1153027619828391969),(20,14315222899183265210457),(21,871531550720012250205579903005),(22,118207768846450),(23,465521978768795551508016021619),(24,9445683335772926845043),(25,77380587606846181125882059),(26,1153049062385074233),(27,1139528916916437161),(30,11585104750433446281227),(31,71950834250551135052605737490264104978),(32,549474892425584672),(33,1017931725836279922),(34,118211594469526),(35,1139539913106710642),(36,1581239),(37,37783433381980332595052576),(38,1135026965751218208),(39,120960977551514),(40,12987566294214908985376),(41,139096409128992),(42,517249969381942381777674658290393072074776),(43,28724510835),(44,2535603292586572752211112058273824),(46,1058470170803388462),(47,986407080079597715),(51,846779546632380530),(52,13356005718149586018319),(53,4612235493319276601376),(54,121510666362994),(55,842273747042017394),(56,986407080079573106),(57,209),(59,15704932475),(61,1523835),(62,2097390),(63,544750443698991235197847158899),(64,118210990121095),(65,8634062633022300176498),(69,102816485187731),(71,96722736381093845670412320),(72,71028893421371639380500527),(73,102815948431406),(74,12953444410),(75,1153040264010604658),(76,22416023639),(77,1612345847042203695),(80,11807051219843796033568),(81,139103053766689),(82,118209782390931),(85,16980467887),(86,534827880404670739598497210400),(88,37783433381980332595044384),(89,16913219616),(90,1058466873409683661),(91,1062978719843836079),(92,9335110967620552302706),(93,106115422920864),(94,9445831973256153186418),(95,102816619528327),(96,16913375373),(97,8187732015),(98,32038784983802034270830602),(99,67073900666894),(100,139101174456501),(101,9335070417079615520882),(102,8670960626972531286130),(103,119861129666648),(104,77379886369295523041959968),(105,139102919516274),(106,7505125455124424329325344960823346),(107,916153008293598563414295076962),(108,1058448727105191982),(109,120410617757850),(110,15704481851),(112,15772164271),(113,1139534963089530994),(114,1135036313881763886),(115,1949889),(116,12322843924937432293399),(117,990912328102002771),(119,106397795028559649852547104),(120,17181794350),(121,1139539913039519898),(122,71031291813405979613388946),(126,105561304039456),(127,16040943662),(128,3383607),(129,7140235195464102712985451542290464),(131,4501523526769304748070),(132,4243161013453393764378),(133,16980492481),(134,1153060607324659826),(135,16912441459),(136,1058466873409495179),(137,130306826453197),(138,990912328639144083),(139,15704481843),(140,77380587498729549807632499),(141,986407629500252314),(142,139102583791803),(143,9445872496855834132634),(144,105561304006688),(145,995413728706117746),(146,7969961829223346929810),(148,118211594076294),(149,128107601912018),(150,1152988579178610720),(151,1053962723422060682),(153,1058466323049701515),(154,11437373171306787553299),(155,986403777450082318),(156,7708211984171665776226567422042210),(157,1139513521673158810),(158,391843407372607502),(159,128655411290235),(160,8670960626971792859293),(163,1139531115805499549),(166,196819158507561),(167,1058470168655405131),(170,139102986633330),(171,11142315338119982219311),(172,100616522227758),(173,129205167022126),(174,124258908258418),(175,124808731189362),(177,9335047914476117885042),(178,819754100241612915),(180,102815813951534),(181,1540278906014588953),(182,1657430224378093615),(183,16980549746),(184,52174673437100231914691127032965840902),(187,140753864687785),(189,1139540462862344380),(191,131403116306478),(193,396352505094987808),(195,9298230999068712607914),(196,131403116503086),(198,6899911046515397640239),(200,1062978718233223214),(201,6899902023371278147630),(202,16912310376),(203,824256598612434990),(205,309521886265187388218231128113),(206,968374537145081902),(207,106115489931310),(208,636372212665230101780229931054),(210,139104664330354),(211,71939166783244619429929006),(212,4501298313802184654873),(213,8188133424),(216,12148154415),(218,9445872497404918857899),(220,1062978719843696686),(221,842273745699758127),(222,1012672735568791496911868985376),(223,120410684416114),(225,1139516820207960110),(233,1360122824748253222),(234,8187666474),(243,1139539913509093490),(245,1017933926738837618),(246,15637364784),(252,1058448728715903022),(263,102816619585650),(264,138553095831584),(265,1053947873639292992),(271,111829881506892948957519927),(275,34456636623030742931537938),(276,1859699),(278,102816686727334),(280,139104060407922),(288,124257364779122),(289,117659959230487),(296,134705007009907),(297,121510196109427),(298,139103388975218),(299,986407080079450226),(303,549469944556175382),(307,846779546565165170),(308,842274297670320242),(309,139104060145778),(320,842273745229897842),(321,100617461899411),(323,71939166792257866401439899),(331,77682154866345702977593458),(336,1062978718233084019),(341,139102986403954),(353,1139544860908855483),(357,124257096343666),(359,9445867974012471402611),(363,9334894774494520754291),(364,6936818044912748806259),(366,138550948356211),(374,1017933924591100018),(375,563017030812008508),(377,851280397144834163),(380,842273747041992818),(381,139103389237362),(382,6899902032168378056819),(383,986406526162886770),(393,139102919499964),(399,9445872495204351967346),(401,9445872497404247711858),(402,8670956105778502656114),(406,47833655017494),(407,950359589014364275),(410,15705260155),(413,8375772172352155369586),(419,1630366294208110634),(426,4501298320949949759513),(427,549502383706431530),(429,990463861641960605780963393586),(432,123624471264569421887438873),(437,11437819058456290058278),(441,563017031349002282),(445,10994750418568285085706),(446,58035302079768664473985056),(447,549486988798509078),(452,76171108344370893549813914),(453,8080516178031825715357),(454,1139531114798727325),(467,121510397894811),(475,27716984939),(481,9334894775044209459368),(482,139103925928117),(490,562985691509047338),(507,3283907800872843280408),(509,119311441690777),(527,164378196393990),(530,12886179873),(544,517946946456313882),(553,6899911046515867697290),(559,12953559227),(573,138554170097787),(577,1612342547366469679),(597,986391134678147211),(608,4612176956971091918888),(613,139102717927605),(642,24696946753),(646,100616656707630),(648,16980041909),(658,9335110974765364846745),(662,563009333223759931),(682,549474892694093856),(683,3473530),(694,213308745809960),(696,833216512960880672),(697,224851335921670),(698,224853617901608),(699,3449143),(702,3547451),(703,3383418),(704,1139516821147680944),(712,220455571390504),(713,1071985917487882413),(714,3539066),(716,3186987),(717,32038452888361113923944458),(718,1139540462862344379),(719,3350827),(720,19647258394225192691089440),(725,19647073935791654179119126),(728,3547447),(729,12885303343),(732,3416379),(738,842269349062525062),(741,3547457),(743,13208386729564038422575),(748,224306009833544),(751,175926223011872),(753,3481935),(754,3514703),(756,12323911287395169435718),(757,3383639),(758,3449175),(760,3514711),(762,52178243294711966323187463104263209004),(763,202327052861544),(766,8389484592),(771,8188035104),(776,3449191),(780,3416427),(781,3481963),(784,486424497910841376),(791,3416435),(792,3449203),(799,1842040971433844776),(801,16040935471),(804,549472143847866394),(806,3440762),(836,139100906021032),(837,15704481907),(852,9298122869241979813920),(853,14362787887),(858,3383655),(863,3383599),(866,8188002336),(867,63229099819046),(874,1360117327257264170),(877,1441187618644942880),(878,3506298),(893,106115288629401),(896,3514721),(898,21542699040),(904,3481903),(905,2398328957002448109582),(906,19647073926779507122053142),(908,549469394330574862),(909,3547439),(916,15704998011),(920,1139516821147631770),(923,1245217),(929,19647258394225192422604814),(930,3383631),(936,15704416355),(937,16913350779),(939,842274297670213779),(943,102816753819802),(946,32340684347767820887670790),(947,1612342548507320367),(959,1396146674501828655),(966,8154375214670621786268),(982,549474892425592864),(989,22415073354),(992,1630371791766306890),(993,396364600662294550),(995,134702725243050),(999,48383478251552),(1003,1441187618913378336),(1004,3407994),(1033,11806208971389616259097),(1036,4612104892779514535976),(1038,549469394263425038),(1041,12953526444),(1057,13355992207350704087117),(1058,1277985),(1062,1139516821147566234),(1070,562985691509030944),(1071,188022394642514),(1072,8389353504),(1073,9445872510601138765996),(1076,13651694112460438921266),(1081,1139513522210095258),(1083,14564384972),(1084,193522435809365),(1085,14564294809),(1091,11806479192865622130720),(1094,9445872505652396908717),(1095,139102986395829),(1096,77380587566307736158838971),(1097,140753462059223),(1115,486439341653352480),(1131,1441187618913452079),(1132,224854490382385),(1155,102816485294234),(1156,14630740083),(1166,103366643761299),(1168,63229099851818),(1175,120410953375858),(1179,6125438744705404038538038238920710),(1182,164380478373928),(1184,11437499272096421175334),(1190,183625623232526),(1198,106115422724249),(1202,15704498285),(1211,139104060137653),(1219,842273747645841542),(1220,28455182395),(1223,549474892358483993),(1240,1572897),(1248,563008783467905056),(1250,1157554311548854411),(1251,12886147105),(1257,819740354534367366),(1262,842273747646120104),(1280,9445602263833815253144),(1289,1139516821147631786),(1291,128655343706227),(1293,549469394330574890),(1295,562985691509022752),(1303,22415073294),(1304,222659493994568),(1306,747805852612901954708832616486),(1307,224308761436232),(1308,6863017558368784269427),(1320,13209463093723405287462),(1322,1360122824748220430),(1334,23624130592),(1335,549497984988561450),(1340,166030618255402),(1349,1441187618577784864),(1356,138548935082016),(1360,549474892694020128),(1370,486424497910833184),(1374,202317387800623)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2570091 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x19ba0e2c4530cdd 0x12ac33740b7816e 0x726143866e838f 0x19ba0e5c5c50cdd) (w 0x3843374095812a 0x2ae055866e81c3 0x19da012c0250cdd 0x208c01241cd8006)) (q (w 0x70e2b281270386 0x1c0e1807b0185 0x15cc51b80548187 0x250409a8489090e) (w 0x940a8809b00ca 0x21e401d8655053a 0xccc51787bb02d6 0x15fc32085ff0606))) (q (q (w 0x18442f685950b62 0x159436e85e50c9a 0x38202ac67f039a 0x19cc06180550122) (w 0x15603d8007039a 0x7dc18a82c102e1 0x55c03281ef03e6 0x195414e8025030a)) (q (w 0x28bc3dd816b0076 0x1c6c33d81270666 0x19342f685950afa 0x1c0e686dd0bca) (w 0x1594339805501ba 0x112003c0490ce2 0x984241832b013a 0x960a881010d6a)))) (q (q (q (w 0x148c28f88690255 0x11c069806c8077 0x4d40548936808b 0x312023c15104c6) (w 0x15638c86d50072 0x91402a8221008d 0x7ec5508a8b0082 0x16c438d857f0b86)) (q (w 0x58c15540478b2a 0x2a8402082c104e6 0x9cc01d867680cb 0x97413183eb01d2) (w 0x8840a886c508da 0x15fc2ff80070d1e 0x1b742f285950b62 0xee03d864d0c62))) (q (q (w 0x1ec2b081ed0069 0x11c33b403583f6 0xec03d8041006a 0x24434740358ac2) (w 0x9aa01dc07b000e 0x2a8403282c1098e 0xd402286770076 0xd603d80ab091e)) (q (w 0x107a01dc15106d5 0x3c0d7818f00f2 0x250412e82610072 0x235c0a887190daa) (w 0x1c33a400f83f6 0x2af40a787ba808f 0x7ec11486d502fa 0x15fc3118047039a))))) (q (q (q (q (w 0x1b742f285950e36 0x19601a807b0156 0x73432686110ecd 0x9640f3847100f6) (w 0xd6055803500ca 0x2a84545827500a9 0x1c347837d03f6 0x165438d857f0b86)) (q (w 0x11c02c867e80ab 0x19cc01a807b091e 0x19650f867e80b3 0x16402a8035008e) (w 0x7a02ac48f00f6 0x12e4060852d0866 0x5f406f81b9030e 0x19d416383d50882))) (q (q (w 0x19cc110867f01fe 0x1541148035000e 0x4d401f8046803f 0x734339803b02a2) (w 0x16542be85b100aa 0x1b1200fc07b003e 0x15fc2ff848f0206 0x84420486dd0bca)) (q (w 0x7e00f803500f6 0x7c01ac0071361 0x3b40008588803f 0x192401e80a70152) (w 0x62ca857d04be 0x17a201dc1fb09b5 0xfe2ee85d9067e 0x15600f80d10cf5)))) (q (q (q (w 0x15202cc40100bd 0xfac05640558ac2 0x15433a867f0d8a 0x7c50b80070ce6) (w 0x17f4184800080ab 0x11cc10f8675058e 0x734110864d0c62 0x28c2b080d480bf)) (q (w 0x87c33c805f0cfe 0x10942398221020a 0x1540e6867b0ce6 0x285c3268631000e) (w 0x10cc0754055803e 0x1f0423684eb06a6 0x17fc350869d0426 0x186432686310afe))) (q (q (w 0x88c1ad405f8fb2 0x28da03cc7650b22 0x9341e240918682 0x7c12c82550196) (w 0x2b600f847700aa 0x12e43808a6d0461 0x3063eb8ab50b92 0x30e21984b9116d)) (q (w 0x30416082ab04d6 0x3160fd85fc8183 0x141403084910709 0x30433a40cb94f2) (w 0x54c19884808183 0x166c0b884c109ae 0x8040cd80b1087e 0x18442ca857d0c0e)))))) (q (q (q (q (q (w 0x9d4163885d0c9a 0x15fc2e1888704ee 0x356056867e81a3 0x135c306825b14a1) (w 0x66c46c80b1007a 0x18442ca857d01a2 0x9d4163885d0c9a 0x3542bf85c3110e)) (q (w 0x2b423d867300aa 0x1ac201ec047003e 0x1c6c0fd8a1f02ae 0x2b423d86730b2a) (w 0xf600f803d008e 0xc240cd82190001 0x12ec17784390bfa 0x19fc0e682c70262))) (q (q (w 0x19cc056847b0cf6 0xf4023801f00aa 0x19fc058867a8003 0x60008670803f) (w 0xfc2ba859f0be9 0xebc22182050402 0x217443085e30b72 0x26243ec86c50c0e)) (q (w 0x123c339867f058e 0xf602380ab05ba 0x1b142f185ff0205 0x102424789890afe) (w 0x13433f867300f6 0xf60558007007a 0xfe0fd85610259 0xf402386730a66)))) (q (q (q (w 0xf4339804700ca 0x19cc0608064809b 0x1c01e804d008e 0xfdc1b085d8807b) (w 0x1d4442180d7067a 0x15fc2e183c70cf6 0x186431783af07d6 0x1f643628607025a)) (q (w 0x11c2b08673142e 0x52c51c404d807a 0x195419982910d8e 0x1b141f583f10996) (w 0x19ec50b804d0cee 0x242000c001007a 0x19fc3628195037a 0xb1c4e08621040a))) (q (q (w 0x285c000867f12ca 0xf4023867b0ce6 0x1ca4029801e8003 0xf400386730cea) (w 0x3fc44940018002 0x2bc0ac826e800f 0x601a8000803f 0x5a01ac4850075)) (q (w 0xa8c000403b8026 0x11e20e8118807b 0x21342b18a130112 0x11c17e404d8002) (w 0x152c08a40478002 0x4023891d011a 0x170c3a287ba808f 0xb040e481ef061e))))) (q (q (q (q (w 0x19d402382b7057e 0x13421280070cee 0x1741c6856106a6 0x3fc11480b701ca) (w 0x4da003c00102b6 0x3640fc805b02be 0x6dc01540478002 0x23c187814d09ba)) (q (w 0x172c30885ff0c46 0x179c2f0874507de 0x419983830f9e 0x44c160833a8057) (w 0x164c25c84d10c42 0x3940ad80ff0322 0xaa026c00103de 0x394238804d06a6))) (q (q (w 0x68433b800103de 0x3dc07c86630012 0x27140ad8047034e 0x3c42b0867501ca) (w 0x400380ff01ce 0x1e07f80e71362 0x7240e080bf0011 0x8a413382f9052e)) (q (w 0x1f405589c501ca 0x407f815b000e 0x64c197812e800f 0xae0008907057e) (w 0x19fa023c03d0129 0xb6c000404d86e6 0x16e172800080ab 0x202ec1990001)))) (q (q (q (w 0x3ec00040658346 0x1f607c800080f7 0x2044c0f70001 0xac4000408d856a) (w 0x24615b8000811f 0x204ac2bb0001 0xbac00040ad8572 0x2de15f80008163)) (q (w 0x62a068c03d031d 0x83c00040d5807a 0x24e049800081af 0x206cc1690001) (w 0xabc00040dd85c2 0x396174800081c3 0x2074c2b30001 0x1f1c00040eb8eae))) (q (q (w 0x3c6088800081db 0x207bc18d0001 0x223400040f99122 0x3fe447800081f7) (w 0x2081c1150001 0x247400040e381c6 0x4461c48000820b 0x2089c59d0001)) (q (w 0x160400041158482 0x4ae4bb80008233 0x2096c38d0001 0x2774000412f8ebe) (w 0x4ce09980008263 0x209ac95d0001 0x9a4000413784ce 0x53e01e8a34829b))))))) (q (q (q (q (q (q (w 0x20a9c45f0001 0x284c000415790e6 0x57e14b800082b7 0x20b1c78d0001) (w 0x71400041698376 0x5c616c800082d7 0x20c2c2c30001 0x71c00041878716)) (q (w 0x63634480008317 0x20c7c22d0001 0x14940004015802a 0x64e14080008323) (w 0x20cac2d70001 0x10c000413f827e 0x66639880008087 0x20cdc3250001))) (q (q (w 0x4e4000411d823a 0x2ee05d80008273 0x20d0c9070001 0x72c00040c98192) (w 0x1fe03f80008347 0x20d3c03d06f5 0x261c00041418282 0x2fe05f8000836f)) (q (w 0x2045c08b0001 0x3d4000406f80de 0x51e0a3800081eb 0x209dc13b0001) (w 0x2c00041b98786 0x19e03380008017 0x89a000c02f0001 0x1c33d402f807a)))) (q (q (q (w 0x51c22881b4807b 0x3a402741b58162 0x29bc25c83530aa6 0x11b423983570866) (w 0x1c345857f0bfe 0x1342b0803d02fa 0x5f4003868b007a 0xd4c0a3867e807b)) (q (w 0x19ec212892106e6 0x1c345817d007a 0x6b426e403d808e 0x1362bf8623097a) (w 0x3fc0b882c101f9 0x4b4212846d0866 0x3a6345857f0bfe 0xac07ec0891531))) (q (q (w 0x11c01e80e90d16 0x11cc09c402b800e 0x19ec212867f0112 0x11c01e80e90056) (w 0x15fc2ab86410c36 0x20a015c0070d16 0x218a01ec1eb011a 0x15840b7825501c2)) (q (w 0x274199837e8107 0x122c0bc8339004e 0x217c00483eb0a46 0x3840ae838f037e) (w 0xa6c0cf817f0312 0x52433b80e70aca 0x1b742f88093022a 0x9e23b80d9007a))))) (q (q (q (q (w 0x12c23684871031 0x19fc33d85f70cea 0x9c2bf86230bfe 0x20c08a814902c2) (w 0x20c3a984770126 0xac00384770126 0xc7c1d3813a804f 0xe3c42f83eb02aa)) (q (w 0x4542b082fb0be2 0x11dc06986770dba 0xf6013802b000e 0x13a041c02b01a5) (w 0x11ac21982310066 0xfac42f85eb0bfe 0x158404a80e5063e 0x11dc17d838f02de))) (q (q (w 0x23c20d82aa8067 0x20c33b82fb0066 0x11dc01e813f00ee 0xce013802b000e) (w 0x19fc33d804b0ce9 0x3f404a82c1008e 0xac00380270066 0x9e00380330ea6)) (q (w 0x9c015c0471361 0x1a2c06b8076804f 0xf607281b88067 0x11e147850d031d) (w 0x22c14180a50d51 0x6dc03e814902ae 0x24c06c80bf0346 0x9c02380070066)))) (q (q (q (w 0x65c01e86a88097 0x1f40238009033a 0xcc04880b70316 0x12c0238187000e) (w 0x177c02f403d804e 0x12404a813b0582 0x170c0238131042e 0x482027c0330afe)) (q (w 0x13c03d816b04e6 0x12c00380330092 0x56013803d002a 0x7040ac81930031) (w 0xb2c0c583010012 0x35c07182ed026e 0x11c0258187002a 0x9c024800708ee))) (q (q (w 0x3ac00f81a2800f 0x10940238291030e 0x9c0248007138e 0xe402680d4800f) (w 0x186c1a38599129a 0x155c02980290bca 0x19e436286070dba 0x1c05583350cf6)) (q (w 0x66077846e802b 0xac00380150165 0x560da812c800f 0xbcc0b2824b062d) (w 0x5c40768862803f 0xa6167818e804f 0xae0ca81a10291 0x4a201ec295062d)))))) (q (q (q (q (q (w 0x5941978085000a 0x752002c199023a 0x140be8007021e 0x5dc245811a800b) (w 0x11e08182510a3a 0x14025c15302e1 0x19342bb877e800b 0x13e0028674809b)) (q (w 0x60008075126d 0x6bc029c93d029d 0x54436a8a8b00bf 0x1c442e1848f0ce2) (w 0x2a8402082450aae 0x1c2bf804f03f6 0x5f4008800080eb 0x54436a87191516))) (q (q (w 0x91403a86710cf6 0x2a8402081fb0582 0x155c2e18711009e 0x252000c0070afe) (w 0x26406d40758582 0x195401b80310cee 0x1b6c409832904e6 0xb042f285c3023e)) (q (w 0x16840a485a50d7e 0x15840be805d0daa 0x7ec345890901e6 0x19c40a88001009e) (w 0x1d43a14001800e 0x69a018c00703f6 0xc201bc1b3127a 0x19c40a8800100c2)))) (q (q (q (w 0x342000c007009e 0xb4c2b680390b32 0x2a2c0e981d705aa 0x19d40a881fb1542) (w 0x170c38886710cfe 0x43c247857f0aae 0x19ec0b6867e8063 0xc4345857f0c46)) (q (w 0x86c13a825c8063 0x1c0008030809f 0xdc55e4001800a 0x74c0eb82770072) (w 0x54400781fb009e 0x170c338848f0cea 0x155c388857f0c46 0x3e003864d0aee))) (q (q (w 0x19ec0a883330d8d 0x144d880008063 0x5f40fe86d48003 0x155c38880010342) (w 0xf2002c671000e 0xde02a85650362 0xd201cc12f0231 0x195409581910972)) (q (w 0x188c06486751026 0x5440eb86bf0b86 0x30c07f4035800e 0x6c08e86750256) (w 0x149c003867f006a 0x6e00080050d16 0x7bc33f80390b65 0x149c00080070036))))) (q (q (q (q (w 0x3a002c671000a 0x49c00080bb021e 0x514015400f800a 0x286a00dc00f0002) (w 0x1c00d817d0b66 0x3c001811d0ce2 0x1fc212401b800a 0x47400d89090146)) (q (w 0x49c000800f00b6 0x732000c0050006 0x19c400380010062 0xdc0034001800a) (w 0x5f40fe8a1a800b 0x19c4025867f0a4e 0x14a002c007000a 0x1f5c0fd8a8b05aa))) (q (q (w 0x19fc33a8151009e 0x15fc2e18005091e 0x19342bb85570e22 0x160878671000e) (w 0x7bc0be801f02b5 0x3e2b181d703b2 0x8c24f825302f5 0x474064887702e2)) (q (w 0x41200dc0e701ba 0x54440e800f02fa 0x155c388806101ba 0x22007c005000e) (w 0x1f403d80f90036 0x8a42b1800f1212 0x1f5a007c0050002 0x7ec54581d300be)))) (q (q (q (w 0x170c3888577009e 0x123c2bf85570c9a 0x28bc04086768037 0xc4c32a80f90652) (w 0x9e416085e50ac2 0x75c38987430b4a 0x1c33a81fb02a2 0x17943808018803f)) (q (w 0x24030801e8033 0x6c484807d00f6 0x1c0a8800f0cea 0x19c400280010452) (w 0x1434580c6800b 0x155c30d8069000e 0x1b1c33f87510d16 0x1c0a880050cf6))) (q (q (w 0x1eb40b38078801f 0x173c3188011039e 0x41c0c0864d0c22 0x16542d88151009e) (w 0x5442ca871b14aa 0x3740ca80268023 0x5f400886750ac6 0x19ec3a88151020e)) (q (w 0x1a2c003800f0a76 0xa82002c671000a 0x5a007c36300ca 0x152c04a40118c7e) (w 0x194078807b001e 0x3ec0b182a0801f 0x5e02e80e50992 0x5a404380470159)))))))) (q (q (q (q (q (q (w 0x240db828f00fa 0x5400b80bf0292 0x3c00385110ac2 0x19d401f80051212) (w 0x3e00380050092 0x181c24483411031 0x149c55086c50356 0x19d40fd800f0cfe)) (q (w 0x3e00380050092 0x179438d86230195 0x19ec02b85950afe 0x1c007868b0cea) (w 0x1552002c0050092 0x1c04009801d0022 0x18fc186400f8dba 0xec0f881f5003a))) (q (q (w 0x1cda008c5c30bfe 0x63a009c845026a 0x42406740158522 0xc06f80890cf2) (w 0x15640884003839a 0x25405b80b10052 0x52c363867b01ea 0x8a4148801501d6)) (q (w 0x73419980030002 0x4c00289c7084a 0xfc43e14001800a 0x1c4e380c08007) (w 0x14405940058002 0x5636d85c90e02 0x271c00380050cea 0x9e433840178002)))) (q (q (q (w 0x5c33a801b8caa 0x9840808010802f 0x19c433f81510e2a 0x90c00d80070caa) (w 0x144e38675002e 0x1c1f88182802f 0x6c00a86768037 0x5632a8001000e)) (q (w 0x7ec037817d0b41 0x50c0a582c10602 0x3dc0a68067028a 0x271c33a801504e6) (w 0x1400b80070002 0x36031800c802b 0x5e02081170b55 0x1d4c1db8011131d))) (q (q (w 0x5a00dc67b0cfe 0x76003865504f2 0x7e00080d30669 0x263c02681f1005d) (w 0x27c00f81a906aa 0x54000801b003a 0x19c413c89c7000e 0x1a00dc6550cea)) (q (w 0x5a00ec0010182 0x19c413c801b0486 0x544e386750caa 0x1ac0074017800e) (w 0x6a4002867f0022 0x1c2bf86550cea 0x271c00a80170066 0x4022811c800b))))) (q (q (q (q (w 0x190c003400f800a 0x3e00780050216 0x274c09184a70085 0x1c412b80cd024a) (w 0x449780050092 0x9423880bc8023 0x17fc50082730a2e 0x1594024815300a2)) (q (w 0x21dc05a844f000e 0x24bc00280e70022 0x19c400780b30002 0xa007c0050092) (w 0x90c33b86550666 0xe0028049001e 0x14007c64301cd 0xe39b80070006))) (q (q (w 0xc7c0c684c904d5 0xc0008097021a 0x1600180010172 0x24bc02c81330011) (w 0x46000800305fe 0x198c05084470e09 0x5600280070cfe 0x15c200bc0190c29)) (q (w 0x121430585231462 0x5c3b3809b08ea 0x123c33a867f065a 0x19dc00380010812) (w 0x1d9a002c0050022 0x7ec00b813d001a 0x1405380a90cea 0x1c204848f0002)))) (q (q (q (w 0x502002c0110cee 0x21ec002400d889e 0x19c40018015001a 0x360578008800b) (w 0x35c010819b0016 0x1600280010006 0x24bc09982570011 0x69c2d040098002)) (q (w 0x28c42cf863f116e 0x1224305860d00c6 0x26c23a813d090e 0x54400b876703f6) (w 0x19dc33a86710cfe 0x123c00080110ac2 0x2e00380050812 0x241fd844d0169))) (q (q (w 0xc000892f005a 0xc00680208013 0x57c0cd800101ae 0x2cc00080050016) (w 0x19fa002c9b1003a 0x19d4003801d018a 0x164d880050cf6 0xcac3118745070d)) (q (w 0x5cc0f7835109ba 0xfec194811902ea 0x12e426386fb0292 0x44c07d8323034a) (w 0x1cc004806d030a 0x18408e80010ac6 0x190c0018005000e 0x6002810b000e)))))) (q (w 0x1402480110d55 0x3c0034003800e 0x2ca001c0050006 0xc00080050026) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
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
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1756 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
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
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h15 h31 h55 h59 h72 h79 h95 h97 h103 h112 h115 h120 h123 h124 h125
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u8 := (R (R (R Z3897 u15 15) u72 72) u79 79)
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u39 := (R (R (R Z3969 u15 15) u79 79) u103 103)
  have u48 := (R (R (R Z3972 u15 15) u79 79) u112 112)
  have u50 := (R (R Z3973 u15 15) u79 79)
  have u114 := (R (R Z3974 u15 15) u79 79)
  have u51 := (R (R (R Z3975 u15 15) u79 79) u115 115)
  have u56 := (R (R (R Z3977 u15 15) u79 79) u120 120)
  have u40 := (R u56 (R u48 (R u39 Z2019 39) 48) 56)
  have u47 := (R u63 (R u48 (R u39 Z2390 39) 48) 63)
  have u64 := (R u63 (R u56 (R u48 Z3272 48) 56) 63)
  have good : Claims4 f s2570091 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u56 Z1197 56),(R u124 Z2259 124),Z3759⟩,⟨(R u65 Z441 65),Z1421,(R (R (R u51 Z2619 51) u55 55) u59 59),Z4017⟩,⟨(R Z668 u79 79),Z1552,(R (R Z2991 u50 50) u60 60),(R Z668 u79 79)⟩,⟨Z1027,(R u39 Z1971 39),Z3357,Z1027⟩⟩,⟨⟨(R u65 Z128 65),Z1248,Z2315,Z3823⟩,⟨Z516,Z1441,Z2732,Z4078⟩,⟨Z721,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R u124 (R Z3121 u123 123) 124),Z721⟩,⟨Z1065,Z2103,Z3536,Z1065⟩⟩,⟨⟨(R u65 Z226 65),(R u18 Z1293 18),(R u48 Z2342 48),Z3873⟩,⟨Z565,Z1500,(R u56 Z2768 56),Z565⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u34 Z1813 34),(R Z3200 u64 64),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R u82 Z1113 82),(R u98 Z2160 98),Z3613,(R u82 Z1113 82)⟩⟩,⟨⟨(R u39 (R u8 Z310 8) 39),(R (R Z1366 u31 31) u59 59),(R u127 Z2420 127),Z3939⟩,⟨Z624,Z1530,Z2912,Z624⟩,⟨Z970,Z1888,(R u127 (R u124 Z3291 124) 127),Z970⟩,⟨Z1168,Z2218,Z3683,Z1168⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u56 (R u8 Z1202 8) 56),Z2276,Z3764⟩,⟨(R u65 Z449 65),Z1426,(R u56 (R u51 Z2654 51) 56),Z4040⟩,⟨Z681,Z1623,Z2997,Z681⟩,⟨Z1043,(R (R (R u39 Z1984 39) u47 47) u55 55),Z3446,Z1043⟩⟩,⟨⟨(R u8 Z147 8),Z1262,Z2324,Z3830⟩,⟨Z532,(R Z1470 u31 31),Z2739,Z4128⟩,⟨Z789,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u63 Z3126 63),Z789⟩,⟨(R Z1074 u81 81),(R Z2114 u97 97),Z3559,(R Z1074 u81 81)⟩⟩,⟨⟨(R u65 Z233 65),(R u18 Z1306 18),Z2361,Z3881⟩,⟨Z597,Z1506,Z2788,Z597⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u98 Z1829 98),Z3222,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R u82 Z1120 82),Z2179,Z3618,(R u82 Z1120 82)⟩⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),Z1381,(R u48 (R (R Z2457 u40 40) u47 47) 48),Z3950⟩,⟨Z628,Z1535,(R Z2935 u59 59),Z628⟩,⟨(R u82 Z997 82),(R (R Z1901 u97 97) u103 103),Z3318,(R u82 Z997 82)⟩,⟨(R Z1179 u95 95),(R Z2222 u123 123),Z3706,(R Z1179 u95 95)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z1232 u72 72) u120 120),(R Z2300 u47 47),Z3787⟩,⟨Z471,(R u124 Z1430 124),Z2710,Z4055⟩,⟨Z701,(R (R Z1631 u31 31) u64 64),(R Z3016 u114 114),Z701⟩,⟨Z1051,Z2067,Z3491,Z1051⟩⟩,⟨⟨Z187,Z1268,(R Z2328 u125 125),Z3837⟩,⟨Z547,Z1479,(R Z2748 u125 125),Z4161⟩,⟨(R u48 Z793 48),(R u51 Z1756 51),(R u63 Z3136 63),(R u48 Z793 48)⟩,⟨(R u18 Z1082 18),(R u34 Z2131 34),Z3579,(R u18 Z1082 18)⟩⟩,⟨⟨Z244,(R u82 Z1323 82),Z2365,Z3885⟩,⟨Z609,Z1512,(R (R Z2805 u114 114) u120 120),Z609⟩,⟨(R u51 Z935 51),Z1850,(R Z3226 u125 125),(R u51 Z935 51)⟩,⟨Z1135,(R (R Z2196 u47 47) u59 59),Z3633,Z1135⟩⟩,⟨⟨(R (R u8 Z377 8) u40 40),(R (R Z1393 u95 95) u123 123),Z2488,(R (R Z3964 u15 15) u79 79)⟩,⟨Z651,Z1540,Z2948,Z651⟩,⟨(R u82 Z1007 82),(R u34 Z1922 34),Z3325,(R u82 Z1007 82)⟩,⟨Z1184,(R u48 Z2230 48),Z3722,Z1184⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1236,Z2307,Z3803⟩,⟨(R Z509 u66 66),Z1437,(R Z2726 u55 55),Z4068⟩,⟨Z716,(R Z1655 u95 95),(R u124 Z3117 124),Z716⟩,⟨Z1058,(R Z2089 u33 33),Z3517,Z1058⟩⟩,⟨⟨(R u1 Z206 1),Z1280,(R u48 Z2332 48),Z3854⟩,⟨(R Z559 u79 79),(R (R Z1496 u95 95) u125 125),Z2753,(R Z559 u79 79)⟩,⟨Z815,(R (R (R Z1793 u97 97) u103 103) u115 115),(R u63 Z3140 63),Z815⟩,⟨(R u82 Z1103 82),(R u98 Z2151 98),Z3591,(R u82 Z1103 82)⟩⟩,⟨⟨(R (R Z296 u66 66) u72 72),Z1341,(R Z2377 u112 112),Z3924⟩,⟨Z615,Z1525,(R (R u56 (R (R Z2880 u40 40) u55 55) 56) u64 64),Z615⟩,⟨Z960,(R u39 Z1868 39),(R u127 Z3250 127),Z960⟩,⟨(R (R Z1155 u31 31) u55 55),Z2201,Z3641,(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨(R u1 Z420 1),Z1400,(R (R (R (R Z2538 u81 81) u97 97) u114 114) u115 115),(R (R Z3971 u15 15) u79 79)⟩,⟨Z663,Z1546,(R (R Z2961 u123 123) u125 125),Z663⟩,⟨(R u82 Z1012 82),(R u98 Z1948 98),Z3335,(R u82 Z1012 82)⟩,⟨(R u8 Z1190 8),(R u124 Z2252 124),Z3735,(R u8 Z1190 8)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u8 Z1199 8),(R u124 Z2265 124),Z3761⟩,⟨(R u65 Z443 65),Z1423,(R (R (R u51 Z2620 51) u55 55) u59 59),Z4019⟩,⟨(R Z670 u79 79),Z1606,(R u124 Z2992 124),(R Z670 u79 79)⟩,⟨Z1037,(R (R (R (R u39 Z1979 39) u40 40) u47 47) u55 55),Z3397,Z1037⟩⟩,⟨⟨(R u65 Z129 65),Z1251,Z2317,Z3826⟩,⟨Z521,Z1447,Z2733,Z4119⟩,⟨Z722,(R u98 Z1735 98),(R u124 (R Z3122 u123 123) 124),Z722⟩,⟨Z1069,Z2106,Z3540,Z1069⟩⟩,⟨⟨(R u65 Z227 65),(R u18 Z1297 18),(R u48 Z2343 48),Z3874⟩,⟨Z575,Z1501,Z2773,Z575⟩,⟨(R u82 Z906 82),(R u34 Z1814 34),(R Z3201 u64 64),(R u82 Z906 82)⟩,⟨(R u82 Z1114 82),(R u98 Z2161 98),Z3614,(R u82 Z1114 82)⟩⟩,⟨⟨(R u39 Z316 39),(R (R Z1367 u31 31) u59 59),(R (R (R Z2430 u79 79) u103 103) u112 112),(R (R Z3940 u15 15) u79 79)⟩,⟨Z625,Z1532,Z2932,Z625⟩,⟨(R u18 Z972 18),Z1898,(R u127 Z3294 127),(R u18 Z972 18)⟩,⟨Z1171,(R Z2219 u123 123),Z3684,Z1171⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z1210,Z2284,Z3773⟩,⟨(R u65 Z450 65),(R u124 Z1427 124),(R u124 Z2693 124),Z4045⟩,⟨Z691,(R (R Z1628 u31 31) u64 64),Z2998,Z691⟩,⟨(R Z1044 u17 17),(R (R (R (R Z2061 u72 72) u103 103) u112 112) u120 120),Z3458,(R Z1044 u17 17)⟩⟩,⟨⟨(R Z165 u2 2),Z1264,(R Z2325 u125 125),Z3831⟩,⟨Z541,(R Z1471 u31 31),Z2742,Z4130⟩,⟨(R u48 Z790 48),Z1746,(R u63 Z3127 63),(R u48 Z790 48)⟩,⟨Z1076,(R Z2115 u97 97),Z3572,Z1076⟩⟩,⟨⟨(R u65 Z237 65),(R u82 Z1316 82),Z2362,Z3882⟩,⟨Z598,Z1507,Z2789,Z598⟩,⟨Z917,(R u98 Z1839 98),Z3223,Z917⟩,⟨(R u82 Z1121 82),(R (R Z2191 u47 47) u59 59),Z3619,(R u82 Z1121 82)⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),(R (R Z1389 u95 95) u123 123),(R (R u48 (R Z2458 u47 47) 48) u64 64),Z3951⟩,⟨(R Z639 u15 15),Z1536,(R Z2938 u59 59),(R Z639 u15 15)⟩,⟨(R u82 Z998 82),(R (R Z1904 u97 97) u103 103),Z3321,(R u82 Z998 82)⟩,⟨(R Z1180 u95 95),Z2223,Z3716,(R Z1180 u95 95)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z1233 u72 72) u120 120),Z2303,Z3789⟩,⟨Z486,Z1432,(R Z2721 u55 55),Z4060⟩,⟨Z703,Z1646,(R u124 Z3111 124),Z703⟩,⟨Z1052,Z2068,Z3493,Z1052⟩⟩,⟨⟨(R (R Z189 u66 66) u72 72),Z1273,Z2329,Z3847⟩,⟨Z548,Z1481,(R Z2750 u125 125),Z4166⟩,⟨(R u48 (R u8 Z795 8) 48),(R u51 (R u39 Z1763 39) 51),(R u63 Z3137 63),(R u48 (R u8 Z795 8) 48)⟩,⟨(R u18 Z1083 18),(R u34 Z2134 34),Z3582,(R u18 Z1083 18)⟩⟩,⟨⟨Z281,(R u82 Z1325 82),Z2374,Z3886⟩,⟨Z612,Z1513,(R u127 Z2847 127),Z612⟩,⟨(R u51 Z937 51),Z1852,(R Z3227 u125 125),(R u51 Z937 51)⟩,⟨(R (R Z1151 u31 31) u55 55),Z2197,Z3635,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨(R (R u8 Z378 8) u40 40),Z1394,(R u51 Z2499 51),(R (R Z3965 u15 15) u79 79)⟩,⟨Z652,Z1541,Z2958,Z652⟩,⟨(R u82 Z1008 82),(R u98 Z1936 98),Z3327,(R u82 Z1008 82)⟩,⟨(R u56 Z1186 56),(R u48 Z2236 48),Z3724,(R u56 Z1186 56)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1239,Z2309,Z3806⟩,⟨(R Z510 u66 66),(R u124 Z1438 124),Z2727,Z4069⟩,⟨Z718,(R Z1656 u95 95),(R u124 (R Z3118 u123 123) 124),Z718⟩,⟨Z1059,Z2093,Z3521,Z1059⟩⟩,⟨⟨(R u1 Z207 1),(R Z1282 u81 81),(R u48 Z2333 48),Z3861⟩,⟨(R Z560 u79 79),(R (R Z1497 u95 95) u125 125),(R u56 Z2755 56),(R Z560 u79 79)⟩,⟨(R (R (R Z825 u72 72) u79 79) u112 112),(R (R (R Z1795 u97 97) u103 103) u115 115),Z3177,(R (R (R Z825 u72 72) u79 79) u112 112)⟩,⟨(R u82 Z1107 82),(R u98 Z2154 98),Z3595,(R u82 Z1107 82)⟩⟩,⟨⟨Z300,Z1343,(R Z2378 u112 112),Z3925⟩,⟨Z616,Z1527,(R (R u56 (R Z2881 u55 55) 56) u64 64),Z616⟩,⟨(R (R Z965 u81 81) u115 115),(R Z1877 u33 33),(R u127 Z3251 127),(R (R Z965 u81 81) u115 115)⟩,⟨Z1156,Z2203,Z3661,Z1156⟩⟩,⟨⟨(R u1 Z421 1),Z1406,(R u51 Z2604 51),(R (R Z3976 u15 15) u79 79)⟩,⟨Z664,Z1547,(R (R Z2964 u123 123) u125 125),Z664⟩,⟨Z1021,(R u98 Z1949 98),Z3337,Z1021⟩,⟨(R u56 Z1191 56),Z2253,Z3739,(R u56 Z1191 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u56 Z1200 56),(R u124 Z2269 124),Z3762⟩,⟨(R u65 Z446 65),(R u124 Z1424 124),Z2647,Z4034⟩,⟨Z671,Z1617,(R u124 Z2994 124),Z671⟩,⟨Z1038,(R (R (R (R u39 Z1982 39) u40 40) u47 47) u55 55),Z3399,Z1038⟩⟩,⟨⟨(R u65 Z130 65),Z1254,Z2320,Z3827⟩,⟨Z522,Z1455,Z2736,Z4121⟩,⟨Z723,(R u98 Z1736 98),(R u124 Z3123 124),Z723⟩,⟨(R Z1070 u81 81),Z2109,Z3542,(R Z1070 u81 81)⟩⟩,⟨⟨(R u65 Z231 65),(R u18 Z1299 18),(R u48 Z2344 48),Z3875⟩,⟨Z594,Z1503,(R Z2778 u50 50),Z594⟩,⟨(R u82 Z907 82),(R u98 Z1827 98),Z3220,(R u82 Z907 82)⟩,⟨(R u82 Z1115 82),(R u98 Z2163 98),Z3615,(R u82 Z1115 82)⟩⟩,⟨⟨(R u39 Z319 39),Z1369,(R u48 Z2448 48),Z3945⟩,⟨Z626,Z1533,(R Z2933 u59 59),Z626⟩,⟨(R u18 Z981 18),(R (R Z1899 u97 97) u103 103),(R u127 (R u124 Z3297 124) 127),(R u18 Z981 18)⟩,⟨(R Z1176 u95 95),(R Z2220 u123 123),Z3686,(R Z1176 u95 95)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z1213,(R Z2297 u47 47),Z3774⟩,⟨(R u65 Z452 65),Z1428,(R (R (R Z2696 u114 114) u115 115) u120 120),Z4049⟩,⟨Z694,(R (R Z1629 u31 31) u64 64),(R u124 Z3003 124),Z694⟩,⟨(R Z1046 u17 17),(R (R (R (R Z2062 u72 72) u103 103) u112 112) u120 120),Z3488,(R Z1046 u17 17)⟩⟩,⟨⟨Z175,Z1265,(R Z2326 u125 125),Z3832⟩,⟨Z542,(R Z1473 u31 31),Z2745,Z4132⟩,⟨(R u8 Z791 8),(R u39 Z1751 39),(R u63 Z3128 63),(R u8 Z791 8)⟩,⟨(R u18 Z1077 18),(R u34 Z2125 34),Z3575,(R u18 Z1077 18)⟩⟩,⟨⟨(R u65 Z238 65),(R u82 Z1319 82),Z2363,Z3883⟩,⟨Z603,Z1509,Z2799,Z603⟩,⟨Z922,(R u98 Z1840 98),(R Z3224 u125 125),Z922⟩,⟨Z1129,(R (R Z2193 u47 47) u59 59),Z3620,Z1129⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),(R (R Z1390 u95 95) u123 123),(R (R u48 (R (R Z2459 u40 40) u47 47) 48) u64 64),Z3960⟩,⟨(R Z640 u15 15),Z1538,Z2946,(R Z640 u15 15)⟩,⟨(R u82 Z999 82),Z1905,Z3323,(R u82 Z999 82)⟩,⟨(R Z1181 u95 95),(R u48 Z2224 48),Z3719,(R Z1181 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z1234 u72 72) u120 120),Z2304,Z3791⟩,⟨Z497,(R u124 Z1433 124),(R Z2722 u55 55),Z4062⟩,⟨Z707,(R Z1653 u95 95),(R u124 Z3112 124),Z707⟩,⟨Z1053,Z2076,Z3495,Z1053⟩⟩,⟨⟨(R (R Z190 u66 66) u72 72),Z1274,(R u48 Z2330 48),Z3848⟩,⟨Z554,Z1490,(R Z2751 u125 125),Z554⟩,⟨(R u48 Z796 48),(R u51 (R u39 Z1765 39) 51),(R u63 Z3138 63),(R u48 Z796 48)⟩,⟨(R u18 Z1089 18),(R u98 Z2145 98),Z3585,(R u18 Z1089 18)⟩⟩,⟨⟨Z282,(R u82 Z1329 82),Z2375,(R (R Z3919 u15 15) u79 79)⟩,⟨Z613,Z1515,(R (R (R Z2855 u103 103) u115 115) u120 120),Z613⟩,⟨Z948,(R u39 Z1854 39),(R Z3228 u125 125),Z948⟩,⟨(R (R Z1153 u31 31) u55 55),Z2198,Z3637,(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨Z406,Z1395,(R (R (R Z2513 u17 17) u33 33) u50 50),(R (R Z3966 u15 15) u79 79)⟩,⟨Z653,Z1542,(R (R Z2959 u123 123) u125 125),Z653⟩,⟨(R u82 Z1009 82),(R u98 Z1937 98),Z3328,(R u82 Z1009 82)⟩,⟨Z1187,(R u48 Z2241 48),Z3726,Z1187⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1242,Z2311,Z3810⟩,⟨Z512,(R u124 Z1439 124),Z2729,Z4074⟩,⟨Z719,(R Z1657 u95 95),(R u124 (R Z3119 u123 123) 124),Z719⟩,⟨Z1063,Z2096,Z3524,Z1063⟩⟩,⟨⟨(R u1 Z211 1),(R Z1285 u81 81),Z2339,Z3866⟩,⟨(R Z561 u79 79),(R Z1498 u125 125),(R u56 Z2757 56),(R Z561 u79 79)⟩,⟨(R (R (R Z827 u72 72) u79 79) u112 112),Z1799,(R Z3198 u64 64),(R (R (R Z827 u72 72) u79 79) u112 112)⟩,⟨(R u82 Z1108 82),(R u98 Z2157 98),Z3596,(R u82 Z1108 82)⟩⟩,⟨⟨(R u39 (R u8 Z304 8) 39),(R (R Z1363 u31 31) u59 59),(R Z2379 u112 112),Z3930⟩,⟨Z617,Z1528,(R (R u56 (R (R Z2883 u40 40) u55 55) 56) u64 64),Z617⟩,⟨(R (R Z966 u81 81) u115 115),Z1886,(R u127 Z3260 127),(R (R Z966 u81 81) u115 115)⟩,⟨Z1161,Z2209,Z3670,Z1161⟩⟩,⟨⟨(R u1 Z424 1),Z1411,(R (R (R u51 Z2615 51) u55 55) u59 59),(R (R Z3978 u15 15) u79 79)⟩,⟨(R Z666 u79 79),Z1548,Z2965,(R Z666 u79 79)⟩,⟨Z1023,(R u98 Z1950 98),Z3339,Z1023⟩,⟨(R u56 (R u8 Z1192 8) 56),(R u124 Z2257 124),Z3756,(R u56 (R u8 Z1192 8) 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u56 (R u8 Z1201 8) 56),(R Z2271 u112 112),Z3763⟩,⟨(R u65 Z447 65),Z1425,(R u56 (R u51 Z2653 51) 56),Z4035⟩,⟨Z680,Z1618,(R u124 Z2995 124),Z680⟩,⟨Z1039,(R (R (R (R u39 Z1983 39) u40 40) u47 47) u55 55),Z3445,Z1039⟩⟩,⟨⟨Z139,(R Z1260 u17 17),(R Z2323 u125 125),Z3829⟩,⟨Z528,(R Z1469 u31 31),Z2738,Z4123⟩,⟨Z777,(R u98 Z1739 98),(R u63 Z3125 63),Z777⟩,⟨(R Z1072 u81 81),(R Z2112 u97 97),Z3543,(R Z1072 u81 81)⟩⟩,⟨⟨(R u65 Z232 65),(R u18 Z1303 18),(R u48 Z2345 48),Z3880⟩,⟨Z595,Z1504,Z2787,Z595⟩,⟨(R u82 Z910 82),(R u98 Z1828 98),Z3221,(R u82 Z910 82)⟩,⟨(R u82 Z1119 82),Z2170,Z3617,(R u82 Z1119 82)⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),Z1370,(R (R u48 (R (R Z2456 u40 40) u47 47) 48) u64 64),Z3946⟩,⟨Z627,Z1534,(R Z2934 u59 59),Z627⟩,⟨(R u18 Z985 18),(R (R Z1900 u97 97) u103 103),Z3317,(R u18 Z985 18)⟩,⟨(R Z1177 u95 95),(R Z2221 u123 123),Z3688,(R Z1177 u95 95)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z1231 u72 72) u120 120),(R Z2299 u47 47),Z3784⟩,⟨Z460,(R u124 Z1429 124),Z2700,Z4050⟩,⟨Z698,(R (R Z1630 u31 31) u64 64),(R u124 Z3004 124),Z698⟩,⟨(R Z1048 u17 17),Z2064,Z3489,(R Z1048 u17 17)⟩⟩,⟨⟨Z176,Z1267,(R Z2327 u125 125),Z3835⟩,⟨Z546,Z1478,(R Z2747 u125 125),Z4159⟩,⟨(R u48 (R u8 Z792 8) 48),(R u51 (R u39 Z1752 39) 51),(R u63 Z3135 63),(R u48 (R u8 Z792 8) 48)⟩,⟨(R u18 Z1081 18),(R u34 Z2128 34),Z3578,(R u18 Z1081 18)⟩⟩,⟨⟨(R u65 Z239 65),(R u82 Z1322 82),Z2364,Z3884⟩,⟨Z604,Z1510,(R (R Z2802 u114 114) u120 120),Z604⟩,⟨Z934,(R u98 Z1841 98),(R Z3225 u125 125),Z934⟩,⟨Z1132,(R (R Z2195 u47 47) u59 59),Z3632,Z1132⟩⟩,⟨⟨(R (R u8 Z375 8) u40 40),(R (R Z1392 u95 95) u123 123),(R (R u48 (R (R Z2460 u40 40) u47 47) 48) u64 64),(R (R Z3963 u15 15) u79 79)⟩,⟨Z650,Z1539,Z2947,Z650⟩,⟨(R u82 Z1000 82),(R u34 Z1910 34),Z3324,(R u82 Z1000 82)⟩,⟨Z1182,(R u48 Z2228 48),Z3721,Z1182⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1235,Z2306,Z3792⟩,⟨Z498,(R u124 Z1436 124),(R Z2724 u55 55),Z4064⟩,⟨Z713,(R Z1654 u95 95),(R u124 Z3113 124),Z713⟩,⟨Z1057,Z2080,Z3496,Z1057⟩⟩,⟨⟨(R u1 Z205 1),Z1277,(R u48 Z2331 48),Z3849⟩,⟨Z558,(R (R Z1495 u95 95) u125 125),(R Z2752 u125 125),Z558⟩,⟨(R u48 (R u8 Z797 8) 48),Z1781,(R u63 Z3139 63),(R u48 (R u8 Z797 8) 48)⟩,⟨(R u18 Z1094 18),(R u98 Z2148 98),Z3589,(R u18 Z1094 18)⟩⟩,⟨⟨Z293,(R u82 Z1332 82),(R Z2376 u112 112),Z3923⟩,⟨Z614,Z1516,(R u56 Z2872 56),Z614⟩,⟨Z951,(R u39 Z1866 39),(R (R u63 (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) 63) u64 64),Z951⟩,⟨(R (R Z1154 u31 31) u55 55),Z2200,Z3639,(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨(R u1 Z417 1),Z1399,(R (R (R (R Z2537 u81 81) u97 97) u114 114) u115 115),(R (R Z3970 u15 15) u79 79)⟩,⟨Z654,Z1545,(R (R Z2960 u123 123) u125 125),Z654⟩,⟨(R u82 Z1011 82),(R u98 Z1938 98),Z3333,(R u82 Z1011 82)⟩,⟨(R u56 Z1189 56),(R Z2247 u60 60),Z3733,(R u56 Z1189 56)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1247,Z2313,Z3813⟩,⟨Z515,(R u124 Z1440 124),Z2730,Z4076⟩,⟨Z720,(R u34 Z1723 34),(R u124 (R Z3120 u123 123) 124),Z720⟩,⟨Z1064,Z2102,Z3525,Z1064⟩⟩,⟨⟨(R u65 Z225 65),(R Z1286 u81 81),(R u48 Z2341 48),Z3868⟩,⟨(R Z564 u79 79),(R (R Z1499 u95 95) u125 125),(R u56 Z2767 56),(R Z564 u79 79)⟩,⟨(R (R (R Z828 u72 72) u79 79) u112 112),(R u34 Z1801 34),(R Z3199 u64 64),(R (R (R Z828 u72 72) u79 79) u112 112)⟩,⟨(R u82 Z1109 82),(R u98 Z2158 98),Z3602,(R u82 Z1109 82)⟩⟩,⟨⟨(R u39 (R u8 Z307 8) 39),(R (R Z1364 u31 31) u59 59),(R Z2381 u112 112),Z3935⟩,⟨Z618,Z1529,(R (R u56 (R (R Z2884 u40 40) u55 55) 56) u64 64),Z618⟩,⟨(R (R Z967 u81 81) u115 115),Z1887,(R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127),(R (R Z967 u81 81) u115 115)⟩,⟨Z1162,(R Z2217 u123 123),Z3680,Z1162⟩⟩,⟨⟨(R u65 Z440 65),(R Z1420 u60 60),(R (R (R u51 Z2616 51) u55 55) u59 59),(R (R Z3980 u15 15) u79 79)⟩,⟨(R Z667 u79 79),Z1551,(R (R Z2989 u50 50) u60 60),(R Z667 u79 79)⟩,⟨Z1025,Z1955,Z3341,Z1025⟩,⟨(R u8 Z1196 8),Z2258,Z3758,(R u8 Z1196 8)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
