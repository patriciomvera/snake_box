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
private def s2561600 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 1015909) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 35737416622097) (lf 1794139) (lf 3490127)) (node (lf 5570256915) (lf 35737953443865) (lf 827491) (lf 3473791)) (node (lf 51129237069837) (lf 56630687948871) (lf 134706483716275) (lf 524323)) (node (lf 3288670247) (lf 62128917192781) (lf 3244315) (lf 548928))) (node (node (lf 11208302727) (lf 92487031319405306755432466) (lf 120960977617050) (lf 3318163)) (node (lf 3691192343) (lf 103916399648923) (lf 62129454243913) (lf 835600)) (node (lf 2214830105) (lf 99135754527527676485877768) (lf 2007257) (lf 917539)) (node (lf 58827831877675) (lf 120410953375891) (lf 3162411) (lf 1876035))) (node (node (lf 5033385995) (lf 7852204085) (lf 105180088500219139439820828) (lf 3309929)) (node (lf 118209782145171) (lf 68723570860061) (lf 129758144315562) (lf 10201333784)) (node (lf 1319068) (lf 99740291233316286277107722) (lf 68727732019261) (lf 11677777966)) (node (lf 3288703019) (lf 14295916693) (lf 3473719) (lf 119861129461846))) (node (node (lf 5301723143) (lf 1396146674501730326) (lf 778327) (lf 3506547)) (node (lf 3959644179) (lf 581699) (lf 62129722695729) (lf 117658213859356)) (node (lf 1482925) (lf 15906480331) (lf 3285391) (lf 12214730806)) (node (lf 1360113478899417126) (lf 118761685827734) (lf 3178821) (lf 14630748250)))) (node (node (node (node (lf 1204363) (lf 16241279078) (lf 1204363) (lf 1204363)) (lf 62126769446953) (lf 51133398212635) (lf 3359063)) (node (lf 12013723795) (lf 12416639145) (lf 1876195) (lf 10469212176)) (node (lf 88521223397525) (lf 118210990497927) (lf 134156727894194) (lf 1335374)) (node (lf 7046832169) (lf 50033618231379) (lf 3408159) (lf 786496))) (node (node (lf 13355835527) (lf 102816485367955) (lf 53332555817045) (lf 3473761)) (node (lf 5838659603) (lf 103366643826858) (lf 128108407095464) (lf 1015824)) (node (lf 2214797329) (lf 15638143177) (lf 8389615731) (lf 1015843)) (node (lf 90068884478223274941366282) (lf 1089988771796639890) (lf 3359023) (lf 16241279043))) (node (node (lf 11476787339) (lf 12685058227) (lf 121510666338508) (lf 3457387)) (node (lf 963870385950048390) (lf 68723839311901) (lf 68727060930667) (lf 128653061865496)) (node (lf 811043) (lf 129207314768011) (lf 68727329235005) (lf 11677958190)) (node (lf 3288702989) (lf 16443416725) (lf 3359035) (lf 14362132566))) (node (node (lf 11678113930) (lf 100617327796375) (lf 53332555735073) (lf 3449251)) (node (lf 6107389979) (lf 696397) (lf 1657386792527921200) (lf 15369207836)) (node (lf 1368103) (lf 43435743043599) (lf 3449251) (lf 12482797626)) (node (lf 97318524510375) (lf 53332287348809) (lf 3293509) (lf 15704342624)))) (node (node (node (node (lf 1105927) (lf 15704490090) (lf 1105927) (lf 1105927)) (lf 1466419) (lf 104576584825608357357961290) (lf 3539287)) (node (lf 14161436819) (lf 1531963) (lf 57731273482311) (lf 12482723856)) (node (lf 8117414155484147122316) (lf 1646665) (lf 68727329415253) (lf 14631067738)) (node (lf 11342766217) (lf 50033618214931) (lf 3522847) (lf 15704342592))) (node (node (lf 9740061028098951421958) (lf 133602945163411) (lf 68725718605909) (lf 3162467)) (node (lf 5838921751) (lf 102816283967642) (lf 13355992207901063921738) (lf 95667712540696)) (node (lf 6509830161) (lf 50033081294923) (lf 8255332459) (lf 11677466670)) (node (lf 129205167038635) (lf 7852433491) (lf 3522863) (lf 786510))) (node (node (lf 13624500363) (lf 16443220149) (lf 6510338139) (lf 3375473)) (node (lf 7969822186296669536392) (lf 103916399599773) (lf 68726792478765) (lf 10469269532)) (node (lf 1859747) (lf 5436448843) (lf 14020088513050675216444) (lf 12214452278)) (node (lf 12684992683) (lf 48934106488855) (lf 3277117) (lf 14362312790))) (node (node (lf 82209907429036952849072140) (lf 100617260679318) (lf 12986944728738332016672) (lf 3375485)) (node (lf 102814874558603) (lf 1876169) (lf 64329148424243) (lf 133051376877596)) (node (lf 88858040197222780681601030) (lf 12322848423038629232654) (lf 3383707) (lf 12483035194)) (node (lf 96768768688270) (lf 12691760790363645214744) (lf 3162443) (lf 835685)))) (node (node (node (lf 4764852231) (lf 63225878470707) (lf 121510733439179) (lf 3473755)) (node (lf 954862087519248530) (lf 11585104750433446281258) (lf 1612345848116297766) (lf 14362001424)) (node (lf 1288081172622163982) (lf 5973352521) (lf 16443662549) (lf 835619)) (node (lf 15637749897) (lf 120410953392339) (lf 3260709) (lf 639043))) (node (node (lf 1812062219) (lf 8929061900174174208146) (lf 53332555767837) (lf 3424615)) (node (lf 118207768879251) (lf 35738222026781) (lf 130307900334283) (lf 10201096216)) (node (lf 53330676293661) (lf 58829174300683) (lf 8255266875) (lf 119858445107246)) (node (lf 129205167022219) (lf 7852499029) (lf 3277107) (lf 15704342606))) (node (node (lf 43433863553039) (lf 31339772796951) (lf 6376087639) (lf 3506545)) (node (lf 1946378259) (lf 1441187618913452080) (lf 110016824868412175078228012) (lf 102265050841116)) (node (lf 1482915) (lf 7315529805) (lf 3162371) (lf 12214640694)) (node (lf 15906349229) (lf 12617996332616565440534) (lf 3473729) (lf 14630568026))) (node (node (lf 1812127763) (lf 35737953558569) (lf 106994141370980030466244642) (lf 3359103)) (node (lf 120409073868939) (lf 47834058006599) (lf 13651140117479000129586) (lf 12214255651)) (node (lf 100617059360903) (lf 53331750412361) (lf 3211543) (lf 128655343566906)) (node (lf 35737416622125) (lf 119311441666201) (lf 3359055) (lf 917605))))) (node (node (node (node (node (lf 1138823) (lf 1876092) (lf 1138823) (lf 1138823)) (lf 62126769446959) (lf 67626206978131) (lf 3539279)) (node (lf 12013707411) (lf 11511025036863824265240) (lf 860261) (lf 3506559)) (node (lf 51131384569877) (lf 47834057990151) (lf 134706483585203) (lf 1335360)) (node (lf 3825541159) (lf 62128917192777) (lf 3391773) (lf 639040))) (node (node (lf 13355786375) (lf 102816619602099) (lf 120960977551514) (lf 3375457)) (node (lf 5838675991) (lf 103916399583387) (lf 62129454243881) (lf 15704342544)) (node (lf 2214830097) (lf 14564270279) (lf 2007225) (lf 1335408)) (node (lf 58827831894059) (lf 133605092909203) (lf 3244331) (lf 835651))) (node (node (lf 5033517067) (lf 4094074901) (lf 105181121517887267174711324) (lf 3342697)) (node (lf 118209782145159) (lf 35738221977629) (lf 1062978719843958954) (lf 10201374744)) (node (lf 319523) (lf 129207314784459) (lf 68727731888189) (lf 128654538260526)) (node (lf 4094009387) (lf 14832836821) (lf 3506487) (lf 14362083414))) (node (node (lf 5301985295) (lf 1396146124410372118) (lf 778319) (lf 3309941)) (node (lf 6107127827) (lf 614467) (lf 62129722499121) (lf 119857237147676)) (node (lf 1876141) (lf 15906611405) (lf 3293443) (lf 133053121708086)) (node (lf 1360113478899417102) (lf 118211594469526) (lf 3195205) (lf 827488)))) (node (node (node (node (lf 1335435) (lf 1015910) (lf 1335435) (lf 1335435)) (lf 62126769446929) (lf 67626206978075) (lf 3424599)) (node (lf 14161207443) (lf 12416639129) (lf 1908965) (lf 1335312)) (node (lf 121506572230805) (lf 14362935495) (lf 134156727763122) (lf 14362001443)) (node (lf 7046897705) (lf 63227757764691) (lf 3440927) (lf 827456))) (node (node (lf 11208417415) (lf 133603213615283) (lf 53332555817037) (lf 3490145)) (node (lf 47832446984211) (lf 103366643826842) (lf 1925227) (lf 85772107743256)) (node (lf 4362346521) (lf 15638012041) (lf 8389615723) (lf 1335420)) (node (lf 90068884532266470469812234) (lf 1089990970819895442) (lf 3440943) (lf 1015875))) (node (node (lf 13624270987) (lf 16443154611) (lf 121510666338460) (lf 3244397)) (node (lf 84628054252200188107210772) (lf 68723570810909) (lf 62129722712141) (lf 10201464856)) (node (lf 1368227) (lf 119860459298954) (lf 68726792364093) (lf 102266795671606)) (node (lf 7315267629) (lf 1761367) (lf 3391803) (lf 128657222615126))) (node (node (lf 11678113926) (lf 101167352135846) (lf 12986944728738600517712) (lf 3162491)) (node (lf 85232590957988797898440714) (lf 11953940565911115726914) (lf 1657386792527724592) (lf 10469818396)) (node (lf 30239724216359) (lf 12322848423588720623686) (lf 3482023) (lf 12482887738)) (node (lf 792729753094504590) (lf 53332287348761) (lf 3342661) (lf 917600)))) (node (node (node (node (lf 1006706695) (lf 16241279088) (lf 1006706695) (lf 1006706695)) (lf 32439284441139) (lf 104576584825608357357961242) (lf 3211609)) (node (lf 7748434236364146507923) (lf 33539064487963) (lf 57731273482279) (lf 524304)) (node (lf 2214780943) (lf 5436416071) (lf 68727329415221) (lf 786467)) (node (lf 15637749927) (lf 63227757748243) (lf 3178789) (lf 917568))) (node (node (lf 92919001325703) (lf 133603213598867) (lf 68725718605901) (lf 3309923)) (node (lf 47832446984199) (lf 1548349) (lf 13355992207901063921706) (lf 100065759117336)) (node (lf 6510092321) (lf 58829174317131) (lf 8255332443) (lf 11677491246)) (node (lf 102816082649227) (lf 6241853525) (lf 3178801) (lf 827470))) (node (node (lf 1171471) (lf 16443154581) (lf 6510338135) (lf 3408241)) (node (lf 7969822190145161576584) (lf 103915929829532) (lf 68727060930637) (lf 10940022812)) (node (lf 10773348927599370633250) (lf 6241755211) (lf 14020088513050138345532) (lf 117659958689846)) (node (lf 15906218155) (lf 12617996333166656897094) (lf 3350935) (lf 14630518874))) (node (node (lf 82209907429036952849072136) (lf 1515577) (lf 1859683) (lf 3391869)) (node (lf 120407060603019) (lf 1745101) (lf 67627683307571) (lf 10469998620)) (node (lf 88859811084653856798556166) (lf 1712209) (lf 3178761) (lf 12483076154)) (node (lf 96768768655502) (lf 14564384981) (lf 3195211) (lf 1876070)))) (node (node (node (lf 2617434119) (lf 63225610002451) (lf 120410684874907) (lf 3490139)) (node (lf 1237015) (lf 11585104750433446281242) (lf 1612345848116068390) (lf 14630469648)) (node (lf 1288081172622131214) (lf 7047094345) (lf 16443662517) (lf 1335398)) (node (lf 1400875) (lf 133605092925651) (lf 3309861) (lf 14362001475))) (node (node (lf 2885804043) (lf 3825639475) (lf 68725987057741) (lf 3457383)) (node (lf 100615582834823) (lf 68723839311931) (lf 129207851638955) (lf 10201186328)) (node (lf 35736342700049) (lf 58829979607051) (lf 8255135803) (lf 11677728814)) (node (lf 6862972516324592599178) (lf 14564368595) (lf 3309875) (lf 917582))) (node (node (lf 3154239499) (lf 31339772698647) (lf 6376087631) (lf 3539313)) (node (lf 1946378251) (lf 1441187618913452064) (lf 130307900154029) (lf 10469507100)) (node (lf 1417385) (lf 5436448781) (lf 3187075) (lf 15369420854)) (node (lf 1433647) (lf 119311441748119) (lf 3506497) (lf 128657491050586))) (node (node (lf 3422740499) (lf 35737953558553) (lf 128658163130530) (lf 3383707)) (node (lf 837755303000948874) (lf 56630151028807) (lf 13651140117478999998514) (lf 12215148598)) (node (lf 783718705347707014) (lf 62128917192783) (lf 3424537) (lf 12483166266)) (node (lf 62125695688749) (lf 14564384921) (lf 3408207) (lf 1876080))))) (node (node (node (node (node (lf 1204359) (lf 15704342630) (lf 1204359) (lf 1204359)) (lf 62125695688721) (lf 51133398278171) (lf 3277139)) (node (lf 14161191059) (lf 101717107974297) (lf 893029) (lf 3539327)) (node (lf 85837127663781805736280084) (lf 56630151012359) (lf 133605898215603) (lf 1335363)) (node (lf 3825606697) (lf 62128917192721) (lf 3490077) (lf 14362001472))) (node (node (lf 10134610055) (lf 100617462112403) (lf 120410617757850) (lf 3408225)) (node (lf 47832447000599) (lf 102816351084699) (lf 13282128667113555558440) (lf 917520)) (node (lf 4362346525) (lf 15638012103) (lf 1777849) (lf 16241279011)) (node (lf 58827026554891) (lf 133605361344659) (lf 3309867) (lf 15704342595))) (node (node (lf 11476770955) (lf 7852236853) (lf 121510733455517) (lf 3359083)) (node (lf 819738705199775878) (lf 68723839311925) (lf 129207784521898) (lf 15369175064)) (node (lf 352291) (lf 120410282221707) (lf 68727329366109) (lf 11677859886)) (node (lf 7315234859) (lf 16443482325) (lf 3522871) (lf 14362124374))) (node (node (lf 81605370723237347941498886) (lf 101717107957927) (lf 53332555800657) (lf 3342709)) (node (lf 3959644171) (lf 680003) (lf 62129454063665) (lf 10469769244)) (node (lf 1876149) (lf 44535523139599) (lf 3326211) (lf 12214829110)) (node (lf 1360113478899384334) (lf 1777753) (lf 3227973) (lf 1876064)))) (node (node (node (node (lf 1335443) (lf 15704391786) (lf 1335443) (lf 1335443)) (lf 91882494582086001678942224) (lf 67626072694811) (lf 3473751)) (node (lf 12013756563) (lf 12416622745) (lf 1941733) (lf 11677319184)) (node (lf 121508719763613) (lf 13423403142) (lf 133605831098546) (lf 14362632278)) (node (lf 11879653543) (lf 47834460741651) (lf 3473695) (lf 1876032))) (node (node (lf 13355901063) (lf 102816619585683) (lf 68725987057755) (lf 3514795)) (node (lf 3691175943) (lf 103366643761306) (lf 59930565173323) (lf 10200834072)) (node (lf 6509830169) (lf 8560262142083443769480) (lf 8389615707) (lf 100067235512366)) (node (lf 102816082665643) (lf 5973385299) (lf 3457327) (lf 14362001486))) (node (node (lf 11476885643) (lf 12685090997) (lf 121510666272924) (lf 3309933)) (node (lf 84628054252200188107210760) (lf 95509714816837451367415836) (lf 62129722712109) (lf 133051108442136)) (node (lf 1400995) (lf 128656552321162) (lf 14020088513050675347548) (lf 12214337590)) (node (lf 7315365933) (lf 48934106587207) (lf 3506491) (lf 14362214486))) (node (node (lf 95667109314694) (lf 101167352135830) (lf 12986944728738600517664) (lf 3187075)) (node (lf 102814874558611) (lf 1679561) (lf 1657386792259289136) (lf 128653330300956)) (node (lf 56628540203047) (lf 12322848423588720623630) (lf 3514795) (lf 117660227125306)) (node (lf 96768768688294) (lf 53332287332377) (lf 3211591) (lf 16241279072)))) (node (node (node (node (lf 1543626759) (lf 1015920) (lf 1543626759) (lf 1543626759)) (lf 63225878454323) (lf 104576584825608357357895706) (lf 3359067)) (node (lf 86321931657363) (lf 33539064422427) (lf 56631493189671) (lf 548880)) (node (lf 1812127759) (lf 5973286983) (lf 13724904574675183108148) (lf 1335392)) (node (lf 12416589993) (lf 102157552558725185994768402) (lf 3195173) (lf 16241279040))) (node (node (lf 110511187370119) (lf 6863008549520194945170) (lf 68725718605853) (lf 3342691)) (node (lf 84023517546404981246148614) (lf 35738222026805) (lf 13355992207901063725098) (lf 102264782405656)) (node (lf 53328528777241) (lf 58829979639883) (lf 8255332411) (lf 11677581358)) (node (lf 129205167055019) (lf 7852466261) (lf 3211569) (lf 1876046))) (node (node (lf 3154255887) (lf 1499191) (lf 6510338127) (lf 3457393)) (node (lf 7969822190145161560200) (lf 35738222010417) (lf 68727060930605) (lf 95667980976156)) (node (lf 1384611) (lf 7315497035) (lf 1007711) (lf 119858981978166)) (node (lf 12685025453) (lf 12617996333166656897046) (lf 3375425) (lf 14630559834))) (node (node (lf 1204243) (lf 35737953558581) (lf 63229100089443) (lf 3416479)) (node (lf 120409073885339) (lf 125358554317000) (lf 63228563054643) (lf 11677319203)) (node (lf 100617059377319) (lf 53331750412365) (lf 3244303) (lf 15369453626)) (node (lf 96218677297294) (lf 119311441764505) (lf 3244363) (lf 15704342629)))) (node (node (node (lf 4765048839) (lf 63225878437907) (lf 120960977617098) (lf 3244381)) (node (lf 1677910035) (lf 11585104750433446215706) (lf 1612345298024710182) (lf 786448)) (node (lf 1288081172219478030) (lf 7047159881) (lf 1103514964915290292) (lf 15704342563)) (node (lf 32438747504683) (lf 133605361361107) (lf 3326245) (lf 14630469699))) (node (node (lf 5033287691) (lf 4094107701) (lf 53332555702301) (lf 3506535)) (node (lf 118207768879239) (lf 68723570860085) (lf 129758144512202) (lf 117657945423896)) (node (lf 53330676293657) (lf 99739700883462732043010058) (lf 114248065300118170422165562) (lf 11677769774)) (node (lf 8633859947400709554314) (lf 14832804051) (lf 3359031) (lf 16241279054))) (node (node (lf 5301723147) (lf 1396146674501828646) (lf 778331) (lf 3391859)) (node (lf 3959660571) (lf 1441187618913386528) (lf 130307430383788) (lf 10469531676)) (node (lf 1482921) (lf 7315628109) (lf 3195139) (lf 12214648886)) (node (lf 26941189316623) (lf 118761685926086) (lf 3522881) (lf 14630649946))) (node (node (lf 5570224147) (lf 31339772715033) (lf 133056209641634) (lf 3408255)) (node (lf 981870491076804746) (lf 56630687899719) (lf 13651140116928103333938) (lf 12482723875)) (node (lf 819747502366670982) (lf 53331750412305) (lf 3490073) (lf 133053390143546)) (node (lf 35737416622121) (lf 14564368537) (lf 3440975) (lf 16241279077))))) (node (node (node (node (node (lf 1335431) (lf 917606) (lf 1335431) (lf 1335431)) (lf 62126769446957) (lf 67626206978123) (lf 3342675)) (node (lf 10403111059) (lf 12416639157) (lf 958565) (lf 10200743952)) (node (lf 85837127663781805736280076) (lf 98530627489893313900199942) (lf 134156727894226) (lf 639011)) (node (lf 3288670217) (lf 1728595) (lf 3359007) (lf 14630469696))) (node (node (lf 11208351879) (lf 133602945179827) (lf 1810525) (lf 3440993)) (node (lf 3691175955) (lf 846779546229620890) (lf 13282160193960214593576) (lf 16241278992)) (node (lf 6509830173) (lf 13490512009) (lf 134155989614776) (lf 16241680498)) (node (lf 90067113590792198824411146) (lf 981902380739747986) (lf 3326251) (lf 917571))) (node (node (lf 10403045515) (lf 12416622771) (lf 121510733389981) (lf 3391851)) (node (lf 963853893275631750) (lf 68723839311917) (lf 1941613) (lf 10201382936)) (node (lf 417827) (lf 129206375243915) (lf 68727329366077) (lf 133052584837166)) (node (lf 4094042157) (lf 14832803989) (lf 3211577) (lf 15369683030))) (node (node (lf 9597698182) (lf 101717107957911) (lf 53332555800609) (lf 3252619)) (node (lf 6107127819) (lf 811075) (lf 1657386792527921232) (lf 10469810204)) (node (lf 1026919682631073954) (lf 44535523106831) (lf 3350935) (lf 12482773050)) (node (lf 1360112928808026126) (lf 53332287348821) (lf 3260741) (lf 835680)))) (node (node (node (node (lf 89070240874630) (lf 133056611369066) (lf 89070240874630) (lf 89070240874630)) (lf 11879678120) (lf 67626072629275) (lf 3490135)) (node (lf 14161240211) (lf 12416524441) (lf 2007269) (lf 12214255632)) (node (lf 121508719730837) (lf 14362927238) (lf 2007157) (lf 14630469667)) (node (lf 12416524455) (lf 63228026216531) (lf 3490079) (lf 835648))) (node (node (lf 13356032135) (lf 133603213631667) (lf 53332555816989) (lf 3539297)) (node (lf 5838659591) (lf 846779546229620890) (lf 58830516477995) (lf 10939990040)) (node (lf 4362346513) (lf 1663051) (lf 8389615675) (lf 102266258800686)) (node (lf 129204361732267) (lf 6241820755) (lf 3506479) (lf 14630469710))) (node (node (lf 13624369291) (lf 12685058197) (lf 121510263619740) (lf 3285391)) (node (lf 7969822190145161576596) (lf 103916399665309) (lf 68726792478797) (lf 10201563160)) (node (lf 1466531) (lf 1679437) (lf 14020088513050675347516) (lf 12214362166)) (node (lf 11879686315) (lf 48934106587159) (lf 3522875) (lf 133055269191766))) (node (node (lf 26940249612303) (lf 101167352037526) (lf 12986944728738600452128) (lf 3219847)) (node (lf 120407060603027) (lf 1745097) (lf 1990771) (lf 10469900316)) (node (lf 56628540137479) (lf 12322848423588720590862) (lf 3547567) (lf 119859250413626)) (node (lf 792729753094504590) (lf 53332287234073) (lf 3424585) (lf 1015904)))) (node (node (node (node (lf 2617368583) (lf 16241361010) (lf 2617368583) (lf 2617368583)) (lf 32439284424723) (lf 104576584825607806998102042) (lf 3391835)) (node (lf 99516339658901) (lf 32439015923739) (lf 1612345848116297798) (lf 638992)) (node (lf 1288081172622163990) (lf 7047028807) (lf 13724936101521842143284) (lf 1876003)) (node (lf 15637815465) (lf 102158438020455122562727954) (lf 3227941) (lf 1015872))) (node (node (lf 1138699) (lf 8929043885775664726162) (lf 68725987057749) (lf 3359079)) (node (lf 100615582834835) (lf 35738222026797) (lf 13355992207350703931434) (lf 10201071640)) (node (lf 53328528777233) (lf 50033081278475) (lf 8255266907) (lf 117659421818926)) (node (lf 129204361715851) (lf 5973385237) (lf 3162419) (lf 835662))) (node (node (lf 5301739535) (lf 31339772796967) (lf 794719) (lf 3482023)) (node (lf 1269787) (lf 35737953509409) (lf 110016382146554406048989228) (lf 100066027552796)) (node (lf 1417379) (lf 6241787981) (lf 25636585566) (lf 12214599734)) (node (lf 15906250925) (lf 12617996333166656798742) (lf 3408193) (lf 15369715802))) (node (node (lf 1812111379) (lf 31339772813337) (lf 106993846205060452603936802) (lf 3539325)) (node (lf 120409073868947) (lf 1630279) (lf 13651140117479000129618) (lf 11678277678)) (node (lf 100616656707719) (lf 62127843434573) (lf 3490065) (lf 12483084346)) (node (lf 1450033) (lf 14564384969) (lf 3342667) (lf 15705350250)))) (node (node (node (lf 10134560903) (lf 92487031301390908245950482) (lf 990912328639266970) (lf 3342685)) (node (lf 1677910023) (lf 11585104749883086422042) (lf 1908841) (lf 1875984)) (node (lf 1318945) (lf 5973286921) (lf 2007273) (lf 15704809578)) (node (lf 58827026571307) (lf 133605361377491) (lf 3309863) (lf 786499))) (node (node (lf 2885902347) (lf 3825639445) (lf 68725987057693) (lf 3539303)) (node (lf 118209782161559) (lf 68723570860077) (lf 129758144512170) (lf 119856968712216)) (node (lf 53330676293649) (lf 99740291179273090748661770) (lf 68727732019293) (lf 15369355310)) (node (lf 1417261) (lf 16443416787) (lf 3424567) (lf 1015886))) (node (node (lf 3154239495) (lf 1396146674501828630) (lf 6376054863) (lf 3424627)) (node (lf 6107144219) (lf 1441187618644951072) (lf 62129722695761) (lf 10469621788)) (node (lf 1876137) (lf 14832738507) (lf 3227907) (lf 128655075131446)) (node (lf 25841409253391) (lf 118761685926038) (lf 3547567) (lf 133055537627226))) (node (node (lf 3422773267) (lf 35737953542169) (lf 1876069) (lf 3441023)) (node (lf 1286173) (lf 56629748359175) (lf 134706483716307) (lf 12483584058)) (node (lf 1384489) (lf 62127843434513) (lf 3522841) (lf 12483264570)) (node (lf 62125695688745) (lf 14564270233) (lf 3457359) (lf 16242221170))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x2066102820b0e61 0x206434682030d25 0xdec22a836a9033 0x207602a81e29037) (w 0x161a40fc67b0c6d 0x208e2ea88218cf6 0x19a42d54825822e 0x20a633d85d4904f)) (q (w 0x162a2eec56f0bb9 0x176a415c6390cd2 0x20b62c782df0ada 0xbd2417c0e90ee1) (w 0x19ec2d443f987f2 0x20ce22b84709063 0x208431148358266 0x155a41cc11b106f))) (q (q (w 0x188a41dc5710cf2 0x19ec33c483d8cf6 0x155c420c623107f 0x1722422c4711087) (w 0x15ac31d45c98cf6 0x16a2423c49d0c77 0x9cc13645a99052 0x212e33d86509093)) (q (w 0x8c4136484d8cf2 0x15bc2c8484f816e 0x192a429c11910a3 0xbac26c85e50cce) (w 0x15de316857689b3 0x6d40fa464b8cb2 0x215e0b681e090ab 0x9b242cc19b0559)))) (q (q (q (w 0x80c16f485b845e 0x217e341855690bb 0x16442ab856f0d09 0x16b432b858c90c3) (w 0x219615c86ee90c7 0x9c2433c09b04d9 0xf82434c49d02d2 0x14e43b7486b817a)) (q (w 0x3a408c486d8a6e 0x1a72438c13310df 0x3a439c133025e 0x16da43ac14f0466) (w 0x54c10f85930cda 0x16de4258636843f 0x18de0f8804b0981 0x46a43bc8630231))) (q (q (w 0x8d243cc12d0142 0x199c2f2487b848e 0x21f622082eb0c3a 0x21fe16e88230235) (w 0x176c440c62d0c55 0x17fa442c46f1107 0x18b430048878cae 0x16fa445c5af1113)) (q (w 0x20dc23745698ad2 0x19cc33a85d6911b 0x3bc079800e911f 0x224e33d86149123) (w 0x14b43bf48958c46 0x19d42e548978ede 0x1dba44cc5890b97 0x3a44dc6ff1122))))) (q (q (q (q (w 0x3b407887118e22 0xb7244dc89b01ea 0x1cac0074885910a 0x1c0e381800e913b) (w 0x3a38ac715001d 0x159c2f546ff8dfe 0x155a44fc59d05d6 0xfd41fc48a18cfe)) (q (w 0xfe61cf83dc87eb 0x794451c56b0b59 0x19ec2de48a58bb2 0x984454c5d5114f) (w 0x22b6108829a9157 0x984457c56d0b85 0x19a430548b18b1e 0xf5c45ac58b1167))) (q (q (w 0x22e633d8608916f 0x98a45dc5690b15 0x3a457c58f115e 0x195c34046fb8df6) (w 0x7942d6c5570b5a 0x16c62b785b0917b 0x188a45fc8b30bf9 0x19d433948c19172)) (q (w 0x163e2b6858e9187 0x15b62b6862b08dd 0x16e2462c5290aa1 0x15862cc82210ac2) (w 0x16e63e3870d02cd 0x59a386c5e105d5 0x1672395c8030e56 0x17ac2b3c1530ace)))) (q (q (q (w 0x142211fc2eb047e 0x1f1e244859d891e 0xaac463c04d0551 0x232e41886229193) (w 0x9c2466c3a107bd 0x1302467c14b029e 0x229416e48d1836a 0x2356229846e91a7)) (q (w 0x188c46bc67b0bf1 0x185a46dc36f11b3 0x221c2c648dd8cea 0x1832470c36f11bf) (w 0x209c2df48e38c76 0xf1c08780988b7f 0x22dc08d424f849e 0x1de429d87da878f))) (q (q (w 0x19a42fe482790da 0x2396231873490db 0x239e404838f0fb1 0x23a615d82b90de5) (w 0x155c16e88290cf1 0x23ae29482c91053 0x3a476c82d0235 0x233c00748ef8dee)) (q (w 0x1c26384800e919f 0x46a478c4750fd1 0x5ea479c1e510c6 0x218408d417b8296) (w 0x2dc116826c91eb 0x23e62b5865491ef 0x1b943f784350fa5 0x7440ec84c091f7)))))) (q (q (q (q (q (w 0x191633d864491fb 0x197a47fc20105bd 0x5b43ec465f8cd2 0x93415549018eaa) (w 0x16fc0f34903848e 0x241633685588b7f 0x241e0a980010b26 0x19720d2c19f034a)) (q (w 0x5a424e465d8cea 0x78c2d482dc9213 0x156c2ac80009217 0x156e15988588ab3) (w 0x12722b7c56f0b9d 0x122423e485982da 0x1724338447d82a2 0x13402784c4921b))) (q (q (w 0x244623187b0921f 0x126024804b0989 0x17622fcc84b0bf1 0x115c488456b8ad6) (w 0x15ae2b586549097 0x195607b83a10849 0x1a72488c8a904bd 0x3dc210491380aa)) (q (w 0x192632b8648922b 0x245e0e881d503e1 0xa62323c6750c8d 0x19b42f849198ade) (w 0xbac19e85e10be3 0x1d1410086a4867b 0x24760ed82031237 0x154a48dc8191235)))) (q (q (q (w 0x66c158491f8992 0x248e1cf84249243 0x18e2492c4c909d5 0xbc1f149278cd2) (w 0xf0c17a49298056 0x24b6027834c9257 0x24be3c784750f21 0x5ea498c6490969)) (q (w 0x9c41368933831e 0x1abe357800e926b 0x15c62b886710aa5 0xbac00089050bc1) (w 0x84c10b89068bc3 0x5560aa800e8427 0xac2482c22f04e1 0x227c0a94937845e))) (q (q (w 0x1cdc22c8738913f 0x11ee244847a9273 0x112e22582f30899 0x1962226c38508e1) (w 0xe7c1ef493b8c5a 0x21ae1fa886a927b 0x11b249fc3c50a0d 0x1a3a4a0c55507d6)) (q (w 0x15840a9494380aa 0x45c45a83d48ac3 0x20dc23649458aaa 0x107406b8427022e) (w 0x10824a3c39f1246 0x45a4a4c42506be 0x14324a5c4610146 0x894136494d845e))))) (q (q (q (q (w 0x254633a8588929f 0x19f24a9c84308d9 0x155c208895591ba 0x2566228842d12af) (w 0x256e19883370bc1 0x24b6210892d0839 0x22ee12f88bb0235 0x18524aec2c905b5)) (q (w 0x12c22b8c4110ae2 0x11c230ac52b0992 0x45a4afc3d71182 0x254430b496181d2) (w 0x2546074841512c2 0xe261c883890bc1 0x127424b84a302e1 0x258e41b847082e3))) (q (q (w 0x259602b837d0232 0x22da4b3c0dd022d 0x22de4a580a307d6 0x25a617a83990695) (w 0x25ae296842d0829 0xcfc2b285d30bed 0x24ec315433f8002 0x128c10484e89277)) (q (w 0x17a4310859b02a6 0xed412282c705d6 0x1944338854d0aa6 0x25be117850892db) (w 0x153c162824105b5 0xe0c2734971858a 0xdec39a49738942 0x25d640c865109d6)))) (q (q (q (w 0x25de23888d906d5 0x45a4bcc2b30559 0xdec273496392c6 0x25f60dc893692f7) (w 0x1ac24bfc1270da9 0x14642834981825a 0x258225cc4b91307 0x155a4c2c53b10c2)) (q (w 0x10fc4a949878cfa 0x262e21689529313 0x19ce33986750cf9 0xbaa4c6c54d0aae) (w 0x25fc08b45eb8bd6 0x153a4bfc0d701ea 0x14b44c5498f8ce2 0x264644785529317))) (q (q (w 0x14b42ab883f12e9 0x20fe3a284c70e92 0x264e052813d12bd 0x265639d845b107d) (w 0x16de27385b7092d 0x154a307c62d0c1d 0x1a12339c5570ce6 0x155c14f89978ade)) (q (w 0x1ce44ca8734853f 0x266618683dc932b 0xb0414d890d0aa5 0x3c07c872f0a5e) (w 0x1b5406b8211011a 0x1d2428586f71122 0x109420e8427078a 0x224625c84c7132a))))))) (q (q (q (q (q (q (w 0x265631785dd12b9 0x1a142e2c5df0b89 0xf7a4cdc55704be 0xfcc4cec3dd005a) (w 0x26861458526933f 0x267c49c883f0e75 0x1ac241fc7391122 0x265423649939326)) (q (w 0x149c09c8273132b 0x13740ad84a90e62 0x114c3a486d50e7e 0x2c412f499f8e76) (w 0xa2c2de872d1347 0x25d4293867b04e6 0x1d1426e815b0952 0x1ac410884c70e7e))) (q (q (w 0x142c39b899f07d6 0xf0c1e2873b133a 0xbcc20e8427088a 0x12e625c883f1122) (w 0x26622dec2a90e5d 0x1bc346483f933a 0x25cc4b6873080df 0x19ec311865108d6)) (q (w 0x1bd439985570cf2 0xdec3a087450e7a 0x14b43a288918e6a 0xd3c263842d08a2) (w 0x12e417a89758e92 0xdec27549998e7e 0x9b4015817a933f 0x266439d49a584d6)))) (q (q (q (w 0x266420e87389333 0x12e417a836306c2 0x131c44844b98e7e 0x225423748918e8a) (w 0x2666099846e912b 0x19cc15982bb0b79 0x10b40e984c50a0a 0x1d2426e87310a5a)) (q (w 0x12e4263873f12ea 0x25622dec73b08a2 0x12e41c387490a5a 0x16f639d85bd065e) (w 0x11c4275806f06dd 0x19a431186510bfa 0xf4c304860b0cf6 0x2242037c37b08a6))) (q (q (w 0x6ec07a86d5087e 0x1bdc27f84c5009a 0x136c1b1842308a6 0xbd43a48361069e) (w 0xe7c39b873f073a 0x1cec25c85bd0e72 0x19ce05881168c13 0x119c34285df0b22)) (q (w 0x114c39688910aae 0x1bc1b1842301ae 0xd841a787350602 0x1cdc3a087450e92) (w 0x131c1c3873b073e 0x16f439c839d05ea 0x18244d0873f0972 0x127c1f586b107ca))))) (q (q (q (q (w 0x188431984790b6e 0xfa41f382eb0bd2 0x12ac399838700de 0xc0439e86f509de) (w 0x1cec1a7873506f6 0x1cfc1ce82f50e8a 0x16f439c839f0e6e 0x182626387410972)) (q (w 0x18f42c8867302e1 0x18ac317862d0bbe 0x4421f812708de 0x3e407a800f0daa) (w 0x11e4304852f0e5e 0x17a431086330b3e 0x1bc1f483e705d6 0x1ccc39a837b0602))) (q (q (w 0x13bc39e86f70dea 0xe941c384c70956 0xe7c39b84530e82 0x108c06b8745069e) (w 0xbd43a4836306c2 0x12e42de8739073a 0x155a037c73b0e7e 0x22c13644b9909a)) (q (w 0x146c11385088b23 0x17962f282ea8b7b 0x14b4304c84308d5 0x210e1bd8451085a) (w 0x14ec14c82bb0e61 0x3c05c8980909b 0x210c39a48918dee 0x1d2441f83e50e8a)))) (q (q (q (w 0xf8c04d89469087 0x20fc1f288e5061a 0x284482872c92b3 0x24a439789470136) (w 0x23942ab89590a5e 0x1ac409a883f07ca 0x18b4341883f07f6 0xdec1f2846b0c56)) (q (w 0x1d2439a88e5107e 0x107421384470daa 0xbd442187390686 0x18ae39d87450e7e) (w 0xe244ad80ab07b1 0x18cc23c849d02de 0xcdc17585e90c42 0x11ac40d83e907ce))) (q (q (w 0x188c30586390bfe 0x1a0433d86690cae 0xc0422986790cfe 0x1cd419bc55706f6) (w 0x12ac39e86f50e66 0x1d1439f82f5069e 0x1cdc229872d0e82 0x2352305c52d085a)) (q (w 0x19e433d8623024e 0x161c41e88d48d07 0x1cbc058897f024e 0xdec34185570a5e) (w 0x109c22386d50e6a 0x1ce44a48343083a 0x1cfc17a84530c16 0x1cec39687370e8a)))))) (q (q (q (q (q (w 0x161e3a4862b09de 0x11e40b880170939 0x17a431086330b3e 0xdbc1f483e705d6) (w 0x188c31c85ff08d6 0x1a0433d86690cae 0x1bd439986790cfe 0xdec18084530e7a)) (q (w 0x182e0c984a882e3 0x13bc39a81710aad 0x1d043a2834f0956 0x10b439b845304aa) (w 0x2ec13646838a5a 0x49c45b86b10516 0x3e407b822f001e 0x1bdc2ab852f0e5e))) (q (q (w 0x252406b873708a6 0xc040b8873f05ea 0x109c22386d50e6a 0x1a0c39c8343083a) (w 0xbd41a784ab09de 0x1d1431587370e7e 0x5c62c382550e82 0x161e28d82270a15)) (q (w 0x5c63a481710e75 0x1bd439983370e59 0x3a420a43378e7a 0xf5c460846a8c57) (w 0x17a62f482ea8d07 0x155a36ac3430839 0x141a37bc52d08ba 0x2364237483d88e6)))) (q (q (q (w 0x230602b836d1087 0x20fa46ac8db08e1 0x18b430d48db87e6 0x206c19883368c37) (w 0x1cbc11787350602 0x13bc260819b109a 0x1d14108806f0956 0x177c2e7873b085a)) (q (w 0x1a0432b85ff0d0a 0x14b43a087370aae 0xcc620089390e92 0xe0424b84df12d9) (w 0x254c23783e9079a 0x18e433c867b0c46 0x4cc2ab867f0cd2 0x185c198832f0822))) (q (q (w 0x10b42ab867d0cea 0x1d243a287310a5a 0x1cf437a87330e76 0x1d0439b84011272) (w 0x142c283847311b6 0x1092198c1710a32 0x265c2ab433781f2 0x1cbc297829e879b)) (q (w 0x10940cd80d7054a 0x264a14fc2110982 0x268a2e7c3e507fa 0x1cb42e7852704e6) (w 0x14bc24f872f045e 0x170431e8557092e 0x180432b862d0d02 0xc041bd881b0bfe))))) (q (q (q (q (w 0x11cc14f832f0e6a 0x142c3a482110a0e 0x236c39b84530a32 0x1ce439d87450e62) (w 0x5c43a0806f0662 0x5c6096895280df 0xa6a14fc16904d5 0x21b431c4331879a)) (q (w 0x1bdc420846e879b 0x255420945c1885a 0xc0440d45cf8aae 0x180602b81188bff) (w 0x46230bc27b05bd 0x11ea31cc05711c2 0x53c11c447b82a2 0x1476247851c8473))) (q (q (w 0x6ea11bc14f046d 0x5340de41bb829a 0x5f60a5817c837b 0x12a211ac14f0469) (w 0x123426e44a98916 0x195e0a7887a89bb 0xd020d4c1450351 0x5140d5434185c6)) (q (w 0x129624184a48357 0x145a253c483094d 0x121c28a4517890e 0x8860a382208a2b) (w 0xe5a26bc48509ad 0xb941ca439785ca 0x69e0a281a6872b 0xc1a0b9c14302e5)))) (q (q (q (w 0x52423b430785c2 0x11e60a4847888ef 0x258233cc45710f1 0x11444b5467b88ba) (w 0x19fe22b88708cfb 0x254210fc147043d 0xb8c19f46f78a76 0x6960a281a4867f)) (q (w 0x15c2420c45312bd 0x11544bb45718a5a 0x21b62318964909b 0x22da438c4511315) (w 0xb941c4487988ae 0x114e22986828713 0x18e2341c45712c5 0x115c2e0463988c6))) (q (q (w 0x158e2b180008b83 0x22b2c5650001 0x157c000455d8aba 0x157e2c981528003) (w 0x54a2c9c59502a5 0x16640a945958b2e 0x54e2cd81528b2f 0xbaa2ccc5e305d5)) (q (w 0x17bc19042eb8bce 0x14f6335853c8643 0x155a2cdc6850aad 0x19d42c145578d02) (w 0x15ee334857a8b07 0x15f2190c6690641 0x18b42c2457d8c5a 0x15fe2ef857e8b0b)))))))) (q (q (q (q (q (q (q (w 0x16822efc66d0c61 0x19b429e45a18cda 0x178e33785f28a7b 0x164a2aec66f0ab9) (w 0x19bc2cc45938cde 0x633380008b33 0x17922cac6670b29 0x193c2cb45e58cce)) (q (w 0xbae32782ea8b2f 0x17a22b1c6210ac5 0x174c2d345e78c42 0x15962e985648b4f) (w 0x3a0a5c14b001d 0x544007415982b2 0x5360a6800e82a3 0x3a0a7c14f001d))) (q (q (w 0x1c14007415782ae 0x17a638d800e8ba7 0x3a2f7c727001d 0x1b4c00745f38e46) (w 0x18b638f800e8c43 0x59a007c68b001d 0x2c0b34007800e 0x3600681668017)) (q (w 0x11e20b3c2e708ed 0x12040b3447785ce 0x11de240847682cf 0x1bda23cc4610ce5) (w 0x4c4436463188ba 0x199e09688788c9f 0xdc2334c8e3092d 0x221c20b83d9022a)))) (q (q (q (w 0x22842ab88dd1166 0x840bd466b930e 0x2c003814e8043 0x19b615c82da82f7) (w 0x24d2337c319113d 0x6f2339c0050116 0x6f615882ab03a2 0x175233ac009011e)) (q (w 0x12e427546819076 0x1a2e2b584ea8d0b 0x24fa2ddc5630b75 0xefc28646d3877a) (w 0x237c08c46f78a12 0x185432485568e0b 0x159238dc7430e8a 0x1c7e08d80af0152))) (q (q (w 0x1782391c2c70acd 0xb72393c30305f2 0x20f2436c2bb0ad6 0x1a2c16e483d870e) (w 0x21e634082de8d17 0x142a43dc5650c0d 0x1c141b648b7870e 0x2122382c05706fe)) (q (w 0x132434248498422 0x217c2c781168d0b 0x23862ee82da91b7 0x15c626483350ae1) (w 0x1542471c68105b5 0x74c26e44f189e2 0x24e604d83e0926b 0x219a49fc0270295))))) (q (q (q (q (w 0x179c32048678422 0x135c2f3864c8c83 0x21c47744d7839a 0x23ba326c3df133a) (w 0x10742108087009e 0x227a4a3c3df133a 0x139a4a8c4d509a6 0x132427344b98972)) (q (w 0xe1c197841c92ab 0x22241ec836b12b3 0x256e450885f1166 0xf7a4afc0d708f1) (w 0x2443394961870e 0x255e19a89568ce7 0xb6a304c37b0c11 0x2fc1f04963827a))) (q (q (w 0xd5c1a9836a92cb 0xf400a856492d7 0xe5a4b6c36f06d6 0x25d61e983d700fa) (w 0x1f41cb896d0c0d 0xbe44bbc3d307ae 0xc44175497f86f2 0x25d41c3860500de)) (q (w 0x1d1c399873d07a6 0x179430e844285d7 0xd0c1fa864c8c0b 0x1cfc20e84210692) (w 0xdac01e83408c3b 0x193c346497586de 0x109c1cf842101ae 0x224405e89809317)))) (q (q (q (w 0x21ac1d088ee9123 0xd241a1873f0c3a 0x1cfe17b83e08c3b 0x26061ae83530961) (w 0x190a4a3c39f128d 0x3cc22749938ace 0x220c23649979246 0xbb417789969343)) (q (w 0x265e1cf806f0692 0x108a4d3c0f31245 0x8da4d4c0f90692 0x26ae15882ad0492) (w 0xb7a4d6c88d022d 0x3c415649af8baa 0x9b24d9c1b91363 0x20a24dac087011a))) (q (q (w 0x24433a49b78576 0x12f40d884dc8ceb 0x26c4b049b9898a 0x26ee1a6842292c3) (w 0x9aa4dec5351075 0x111417a49bf845e 0xd8c49a4445888e 0x6a24e0c4bd098a)) (q (w 0x1c324e1c5950b46 0x27164ba85f18be2 0x17fc1f4830106a6 0xf824e3c3b306f6) (w 0x15b442f49c98612 0x190632084a48adb 0x8e22fcc5f909d5 0x91e138826f048e)))))) (q (q (q (q (q (w 0x272e1c980a907b1 0x27361fb83f305e9 0x44c23889c708dd 0x12ac180895b06de) (w 0x217c4408557110e 0x86c2ac411386f6 0x1514396870d09f6 0x11c423780c307da)) (q (w 0xe1c1d0889111de 0x18741ee83e10d62 0xbdc18282fb00ba 0x1ac409684708a8b) (w 0x11aa30ec3fb07ca 0xbd2477c43707ce 0x1d124adc3ff07fa 0x1ce4399873d0226))) (q (q (w 0xdb42a2836a8227 0x1ccc39e832f0692 0x81c2b345458dea 0x139c27585eb0946) (w 0x1ccc39e897312e2 0x151425e49718dea 0x10dc21d8971098e 0x1d24398813308de)) (q (w 0x261c46188a10cbe 0x22042ab88f9110e 0x1d1c2cd85dd10be 0xdec30e874506f6) (w 0x1cec08987370e8a 0x217c440847d0e72 0x43c06a41138e82 0x11bc098868c821f)))) (q (q (q (w 0x1d141bd885f1102 0x109c30ec73b0a8b 0xaec16d41138226 0x19060c486408d1b) (w 0x271e27384eb063a 0xb724e7c0ef0841 0x85427c49d18576 0x169c2b381a70a26)) (q (w 0x15324e9c6f50e7a 0x274c2f584370a22 0x139c27581c10946 0xce419989730966) (w 0x1d1438d837b0992 0x194423a87330e7a 0x228432f883b0ce2 0x1d043a189870c8e))) (q (q (w 0x44c39d87470e92 0x4b405188408227 0x274e18087408e37 0x1d1c08985290e91) (w 0x275627185528227 0x1844ebc5650bed 0x272c1b7897500ba 0x16840d349d98602)) (q (w 0x11f426149db8abe 0x228432f84f693bb 0xdec099856c93bf 0x1d1c299854493c3) (w 0x1cec0898749085a 0x151643684ec8227 0x10b4436c6090e89 0x8bc0d882a893c7))))) (q (q (q (q (w 0x279e1d2850c93cb 0x10724f4c0a1022d 0xf8a4f5c36306c2 0x8bc15549ed8136) (w 0x1cec29689e293df 0x262c43649e387ca 0xfdc03787430a56 0x1ce41f2873b073e)) (q (w 0x2552436c11313c6 0x10dc4bb498b86f6 0x217c30488890c1e 0x1ac24f8c37b0602) (w 0xf9403783ff0e36 0x25d44b985f080df 0x11ac47783530a7e 0x221c47c86270bfe))) (q (q (w 0xe1c1e9860d1166 0x1cf41bd89f100de 0x1cec27786f50e66 0xc0425589e307ca) (w 0x21b439b81130e82 0x146c115850a80df 0x1be03787448be3 0x13ac21d897f0c81)) (q (w 0x262c4f8860911de 0x1944311837b0992 0x217c30788891076 0x1d0c3a286278a56) (w 0x278c436873700de 0x1bd4399873d0e92 0xf9439d811309de 0x1cc41bd899880df)))) (q (q (q (w 0x1cec21686230e8a 0x19063a4852d1076 0xbac2fa83e90bc9 0x1cf425589d312ea) (w 0x1cc22f2c4ef0e66 0x189c4e3846712e2 0xdec2f287430992 0x13bc37a87330e7a)) (q (w 0x20ec33886510baa 0x10dc42f860f1112 0x1cdc39d87490876 0x1ce430e8427128e) (w 0x187603781130c82 0x274c2f2846505d5 0x18743a245e589de 0xdec421881a8c3b))) (q (q (w 0x2244491832f0e8a 0xf741ef864d05ee 0x1cec4a3839f132e 0x19364eb83408c4f) (w 0xf400a82e9071a 0x206c1b7897707a6 0x114c31188d71172 0x13aa174c37b08d6)) (q (w 0x11bc31488f91032 0x1cf44e284d30266 0x1cc41f383e906f6 0x1bd427789d305d2) (w 0x1d0c31387370e66 0x187439c87490a56 0x44c037873b0c82 0x221c314899885d3))))))) (q (q (q (q (q (q (w 0x1cec1bd873105d2 0x25cc3a042e98e8a 0x1cf444388f9138a 0x1cb21c6c37b0e66) (w 0x159c1398275137e 0x127410382db02d2 0x271c23b87310946 0x194431984e709d6)) (q (w 0x235c2f585e7124e 0x17941f484670bfa 0xe342ec860d05d6 0x1bd4399873d06f6) (w 0x150c297872f09de 0x274c21d84370a7e 0xba421389470e6e 0x1d2429587430e72))) (q (q (w 0x1cec03786410c3a 0x2692037c7450226 0x177c2af4113845e 0x8342c985b485d3) (w 0x143c139852685d7 0x94612882aa871b 0xf8a233c4450845 0x16642f644d3870e)) (q (w 0x81c10485668b6b 0x17b6058811a8bcb 0x1452306c23b043d 0x45a30ec5e70cc6) (w 0x24aa206c3d5081a 0xed430e462786be 0x3e44be4641848a 0xe8c06083de8cc7)))) (q (q (q (w 0x154c320854c8d63 0xe9407b84248c83 0x1cbe058867a8deb 0x273a398c2330561) (w 0x183c330473d874a 0x1d0649d84ec8cc3 0xf4a3a1c38f07a9 0x21d41554745871e)) (q (w 0x1be03787348e93 0xa7239ac0a11175 0x22c0a548438ade 0x16840d5486d8056) (w 0x14dc3af48918abe 0x251e0d982ac91df 0x7241ad83b7047d 0x4160838105030a))) (q (q (w 0x2352083c43f1329 0xf7c1f183e505ee 0x6d415841c988aa 0xd6e4c889d0847f) (w 0x247a1dbc52f0e95 0x15ac49248d58a56 0x247e2d481e28ad7 0x25c607080e50ac9)) (q (w 0xb1416d82410aa1 0x18ae29d862a92ef 0x25f607180e70ac5 0x25fe15a827f05b5) (w 0x264615682490561 0xcfa4cac1b50559 0x23c20e433f807a 0x28c1e349978846))))) (q (q (q (q (w 0x12fc1b0834a878f 0x23641b64999898a 0x26de29789b6938f 0x273e37d887513cd) (w 0x8ae115851b0a11 0xaa241ec83d0c29 0x4624e9c2ad011a 0x139a06fc0df08ba)) (q (w 0x22241bb836b06aa 0xd5640f86510c7a 0x14a43b8822f0fd9 0x14941f043778a5e) (w 0xfec36049d784de 0x143c29349e384f6 0xf7443683e093e3 0x27ce30a87ee87bb))) (q (q (w 0xb7a4fac24905a5 0x2240a748ab9156 0x141c125823493ef 0x13442a749f98a1a) (w 0x27f6191830c93f7 0xe844ffc3e307be 0x280e1cf850c9403 0xe7c283824b0a19)) (q (w 0x281e0e18906940b 0xe7c50282350a19 0x282e0d989aa9413 0x15ae105856b13a1) (w 0xacc15d82ab0ed9 0x5340a581f4941b 0x22ae13d88aa941f 0x1d5a508c13d0d7d)))) (q (q (q (w 0xd8c26e49e393c6 0x28561c286989427 0x157a50bc2f70939 0x16d41834a198b42) (w 0x197427d430785c2 0x16d62d881e089f7 0x185a50dc21904b9 0x16a40f046178406)) (q (w 0x1754453825c8b53 0x287e2548526943b 0xf8c1ef802913f9 0x108c1b184c29443) (w 0x76426e4a238686 0x289e1f2873e944b 0xea2514c65d09f9 0x5b43f34a2b877a))) (q (q (w 0x28be045850a945b 0xd8625f83610989 0x28c603180550d2d 0x23d2472c8e500dd) (w 0x21c43c34a3380c6 0x28b65168756946b 0x11c61bd89c708e1 0x1b924e3c0b110fd)) (q (w 0x4c43494a378592 0x1bba51cc8730f12 0x11b251dc77b01ba 0x2844764a3d887e) (w 0x290605888ba947f 0xdb245dc84b1175 0xc041b84a4386f6 0xab2522c7bb100e)))))) (q (q (q (q (q (w 0x291e1b084bf144a 0xaec48cc9190b35 0x18c3c14a498a5e 0x131c2fc881a9497) (w 0xdec26284bf065e 0x69c2b185a48bf3 0x2c00385ee949b 0x1c37f4a4f8ffe)) (q (w 0x7b2528c7750016 0x2c003814d0296 0x7b4023893e94a7 0x34528493f83e2) (w 0x29564e9893e94a3 0xab2529c00d14a5 0x343814a5594aa 0x295e3c680070016))) (q (q (w 0x29660bc80bb04e1 0x296e3c783010f09 0x29760ca818f03d9 0x297e0d689170559) (w 0x29861be83850f75 0x10be216842f0de5 0x27fa531c33506d5 0x25241a64a658746)) (q (w 0x5e4138434d884a 0x1b8c21f87e094cf 0x11d43ae442f885e 0x29ae025892294d3) (w 0x22da4ccc1b51331 0xfac22948b78a1e 0x23ee21788fa88a7 0x29b61ef899d0189)))) (q (q (q (w 0x29be012802b03e5 0x29c61a480f30845 0xdaa539c37b08dd 0x3ea53ac3d3117e) (w 0x14c441d4a77809e 0x29ee19a841494f3 0x12e253ec0f50841 0x68c25944b98992)) (q (w 0x222e44581e494ff 0x21e2540c52f0aad 0x155a43cc13d04f6 0x211e2988475108e) (w 0x1eb2541c3351021 0x8e2542c6bb07d6 0x2a1e137826b0112 0x13f231bc1b70c6d))) (q (q (w 0x19861c787430cc2 0x65e0cb819303e5 0x27da090c12113d1 0x27a615582ad0366) (w 0x2a26213842111f5 0x2a2e3b0837b0ea1 0x221204bc09701a9 0x182a442c2b90272)) (q (w 0x1174315460b8916 0x5ee006817a8c57 0x299a3a1c4590e85 0x118c3004a678186) (w 0x21be22e886e8c03 0x17b24e5c4611395 0x115c42f45ed88c2 0x29fe29c8a7e951b))))) (q (q (q (q (w 0x1c6a30ec4870c39 0x514526471b87d6 0x2a3e0128a20949b 0x1c124abc53712ad) (w 0x12144a8470588c6 0xf1e23083c692a3 0x1c7a53ac45f14e9 0x118c335471f88c2)) (q (w 0x276623189d88cd7 0x1a6034800300d5 0x290a035c4590e89 0x1154539474588aa) (w 0x11c622a84709487 0x1822505c0091415 0x116c4ab460988aa 0x12e629584b892af))) (q (q (w 0x196000857500c9 0x15d63f781270de5 0x91a528c77514a1 0x1407d4a7382f2) (w 0x109c2104a918006 0x2a5623a84989527 0x2a5e3df837d0d51 0x2a66344837d0dbd)) (q (w 0x2a6e3df83011015 0x24fa54ec30d07c1 0x141423e4a9f809a 0x12964c984a49543) (w 0x264e34e837f0f61 0x2a8e25f836109b9 0x12da552c00d141d 0x21c07e4aa7866a)))) (q (q (q (w 0x2aae04382aa9553 0x2482556c0bf04d9 0xe3c27b492181ae 0x2ac60d68a54955f) (w 0x542039c64b00e5 0x1224003800b001a 0x2ace111817a8c97 0x2ad6005800d0295)) (q (w 0x276a1dfc3bf0a39 0x2ae60218ab78386 0x174255dc0570ea1 0x13c07e45978b2e) (w 0x295207ec9d3055a 0xe7c28345d1836a 0x2afe1cf899c957b 0x108a560c09f0ac9))) (q (q (w 0xd2419b4ac381ea 0xab41688ab2958b 0x88c1534ac78562 0x8bc15442a7859e) (w 0x2b2e016826e9593 0x8bc4df802b04d9 0x5dc559826c959b 0x17942f54acf8056)) (q (w 0xf8c191892a95a3 0xacc154492b87be 0xc041ec4ad38422 0x9c012826e95ab) (w 0x8bc111851c95af 0xac402389168a3b 0x2b6e0bc81f495b3 0xaa2153c0f1054d))))))))) (q (q (q (q (q (q (q (q (w 0x12442a4ad995b2 0x2a8c0eb84be95bb 0x2b86197842495bf 0x2a4a571c0c104d9) (w 0x22dc2a84a93870e 0x3dc49f48b78826 0xa1c144864a95cb 0x946128896e95cf)) (q (w 0x2ba602680511245 0x15c437853b10c1 0x34003814c95d7 0x2c003870895db) (w 0x1d42577c7b5001a 0x9aa578c7b702da 0xcd43e94af3844a 0x14e414e4af58f62))) (q (q (w 0x18c619a863095ef 0x2be629a85310ef1 0x1af605880a10d79 0x2c00680070e29) (w 0x1ad4051876c95f7 0x1acc051875295fb 0x28436346bd8d7a 0x4b434e4aff82da)) (q (w 0x2c0074b018252 0x2bee3f28afa801f 0x17a2581c8cb03c5 0x1fcc005800d000e) (w 0x293e0068a4e8fe7 0x166a582c16d11e5 0x24ac21045b58b6a 0xfe2583c39f1292)))) (q (q (q (w 0x20e2584c3250652 0xdc241cca4300c6 0x982585c30100c6 0xec5034b0d8162) (w 0x1fba587c1e503c2 0x2a841584b118a5e 0xcdc07c81b9098a 0x1fa429587ee9543)) (q (w 0x2c443b88aa11627 0x1f4c29687ee962b 0x2bea58acb15162f 0x7c40fa8a5f031a) (w 0x92615882ad0492 0x14ac3e983490fd1 0x2c5658a87ef0a5a 0xe9415884bb1299))) (q (q (w 0x25ba58cc0f70dea 0x106c47e4b1b8a46 0x142c0d882a90562 0x2b3458d852315ce) (w 0x1dc41bb8b190e2a 0x14b43e98b151622 0x14ac3f485290fda 0x208c23c43778fde)) (q (w 0x21cc0fb89c6963b 0x14c01382b303da 0x9264258249055a 0xb240928b1d05b9) (w 0x3d449f86e503ee 0x926002824901ae 0xe7c547892910a9 0x6d412487c310e7))))) (q (q (q (q (w 0x208448981188493 0xb2409282db0baa 0x212c06b80f50dca 0x271c4a489cc938f) (w 0x1f941cf8abf13c6 0x1d5c3c482490e76 0xb5c13049c78fde 0x21442e281e50bda)) (q (w 0x18c58586030b62 0xcbc3d8816d0162 0x92439d884b084a 0x271c3e187570f12) (w 0x1fb429587e906ee 0x1fbc29687d30a52 0xb7216bcb110ee2 0x2c7e2ea8b0b8406))) (q (q (w 0x2c408b88210fd6 0x3d437282c9024a 0x1e243ab884b01ae 0x22cc56a87b09643) (w 0xe1c425811b0b16 0x2c8448980b105ae 0x92439d89c70f86 0x1fb41bb87570f12)) (q (w 0x1fa458887710a52 0x1fbc29687d30a56 0x12ec28642499472 0x3dc37a83a50e62) (w 0x1fa4124871510ea 0x14a429587d30fda 0x1dc458a87ef0a5a 0x4ac16d42499622)))) (q (q (q (w 0x85c13142d784f6 0xa6c01f81a886ef 0x28bc13641a98532 0x27dc51746f58462) (w 0x1cee03188f28e63 0x271e100805511d9 0x206648e88190f25 0x185a48ec22f0a15)) (q (w 0xf7a488c27b1222 0xdba517c0910112 0x29243b64ad58602 0x1f2a588c211045e) (w 0x11cc26384ad097a 0x285427544ad865e 0x7844188651162b 0x148c13581691643))) (q (q (w 0x212c2398b110a12 0x1f3410187d10f86 0x1f2a588c4ad0f0a 0x11cc0cd84af098a) (w 0x5b459044af865e 0x12b42578b110ea6 0x1e143e682030f86 0x2c4650a87cc895f)) (q (w 0x13b4248881b0f59 0x20c444486511622 0x1e1410181e10b5e 0x1d4c0b687c30f9a) (w 0x2c8e294883a9643 0x1c8a592c4370bcd 0x2b7c52a4723858a 0xacc15d876d036a)))))) (q (q (q (q (q (w 0x2ca646b8744964f 0x2a8c56f81d914a9 0x1992595c1b5097e 0x4cc16f4b2d8bca) (w 0x2cc658884ec965f 0x1f44425852f0b35 0x2c8c3e74b338bba 0x2cd601d81aa9647)) (q (w 0x124c0f284d503c2 0x2cde58884ed09d6 0x13bc23b86350b4e 0x1db459587371646) (w 0x176441888f91666 0x1f0c42584730baa 0x2cce3e587cd0fa2 0x2ce63e8813313a1))) (q (q (w 0x2c8c3288b310f85 0x2cc642587d10f9a 0x7840cd85f90f59 0x1f343e184910926) (w 0x2cc42398b2b0e6e 0x1f3c294859b0b62 0x2cda249c7d11096 0x20ec2cd86510b62)) (q (w 0x169c59587370f9a 0x124c27784770c6a 0x11cc4258b390eda 0x1f443e187851666) (w 0x14455045f98f96 0x216c0ad886d1546 0x2cc64a68113137e 0x66c2b381bf1545)))) (q (q (q (w 0x1d4c590827504f2 0x17e429687c11662 0x13bc25784770c6a 0x9cc38587c50926) (w 0x2cac39b87d1165e 0x1e145998b390eda 0x124e23987cb0f86 0x1db4297884b0d01)) (q (w 0x124c10187371656 0x11cc3e587850f9a 0x27542b644af8fa2 0x25422fcc83b0ce2) (w 0x66c18a8a49042a 0x131c25684bf1036 0x1f0c239870b0f36 0x212c54088870f0a))) (q (q (w 0x2712256c7d10f9a 0x12b427389730922 0x1f143cd87cf0f5a 0x212c540888711f2) (w 0x1f2c58887d10f9a 0x8ec0d444918f86 0x11dc31a85a70bca 0x2c44422849109de)) (q (w 0x17e4216843b086e 0x1c2c3e2859b0ade 0x14bc10482071096 0x12bc16d8b2b0eda) (w 0x1cdc59387c30266 0x1f443e684930406 0x124623987cb0f0a 0xaec4e8846911a9))))) (q (q (q (q (w 0x194449286710baa 0x194450a892488d3 0x14ac3e1884b1076 0x124624887cd0fa2) (w 0x124e21d84370bd5 0x12b61208b2d0a29 0x1244257c20b0d31 0x2a8a248c7cd0f0a)) (q (w 0x1a060df85f98336 0x7924eac3490989 0x2c92588c1e1166a 0x13bc5434b218876) (w 0x2c96425883a950f 0x14ac59284690f85 0x12e418e8844965b 0x9042f284930706))) (q (q (w 0x4cc46a854f05b6 0x2c9442587c30ce2 0x14ac38587c50f36 0x1f3409982dd0992) (w 0x8a41554b338f86 0x7843408b108453 0x124624887c88d03 0x146c13581750b71)) (q (w 0xa6410885090a46 0x1f44297819b035e 0xcbc3a287ac8a13 0x2b7c0f884c500a6) (w 0x172446b8b230a12 0x2c9c3b682dd0baa 0x4cc3e8884b1656 0xdec19e45098f86)))) (q (q (q (w 0x10c216843b086e 0x12cc46a892512e6 0x191446188f90c2a 0x274423485d70bb2) (w 0xcf6264852b0576 0xb1c251804313b5 0x13a430a84b3058a 0x1754328864905ba)) (q (w 0x1324295883b0aae 0x11a60d98ad88087 0x1f2c3e4833d0085 0x1f0c3e881330a12) (w 0x1c2c3e2879b1096 0x10e3c281db0922 0x212c59589b70ed9 0xcf63e181330fa2))) (q (q (w 0x2ae2284cb2d0fa1 0x1854259827904ea 0x17543248b2f05ba 0x1c2c3e2883b0aae) (w 0x1424264852b0922 0x1f44099833d0f96 0x1d4c0ed884b0f86 0x1f3a021c7850086)) (q (w 0x9ac4df821109f2 0xb740b482730a8e 0x19742ea81e1165e 0x155c4c3883b1146) (w 0x212c4db876d0922 0x2cc219ec7c30266 0x14b43e787c11636 0x12fc0cd833d0a52))))))) (q (q (q (q (q (q (w 0x26dc3b68737098e 0xcf63e181331096 0x179c14183ed12a5 0x164c0a985c71642) (w 0xe040c582c5058e 0x13ac59782dd0636 0x20ec47c85d509d2 0x1c2c3e2879b0aae)) (q (w 0x12463e181331096 0x216c4df866310d9 0x1f3c3e0894d1636 0xcf424885290a5a) (w 0x4cc42589b70eda 0x1eb219ec2550f86 0x19f43e0450980c6 0x291c19780d701ea))) (q (q (w 0x1e122a3c7c3098a 0x1eb219ec043067a 0x220458a853f1486 0xb742ec85db11f2) (w 0x4cc16e45938266 0x164c425883b0baa 0x5b43e445938f86 0x151c0cd81e10c8b)) (q (w 0x1d4c39b88311126 0x16c432286808a8f 0x1f2c42587530b36 0x150458a46458e6e) (w 0x9e42af85a10c8a 0x151c2ea8651165e 0x1f0c3a9870b0f8a 0xaec3b682c7058a)))) (q (q (q (w 0x1f2c2c982c90dc2 0x10c3c287cb067a 0x14ac24887848087 0xcf612a80430992) (w 0x179c4c683b512a5 0xe041c181531642 0x249413c8275058e 0x19440998b2f1666)) (q (w 0x2c9442587c30baa 0x14ac38587c50f36 0x1d4c02187850992 0x2c92021c7d1067a) (w 0x11ba19ec7d10a5e 0x176447c84eb0a7e 0x1b82248c5db1102 0xb24156854781ea))) (q (q (w 0x285424882dd0566 0x20ec099852d0f82 0x1db40da884b0f86 0x1cdc3c287d1067a) (w 0x151c506433d8f96 0x285424845478592 0x12463e185550266 0x9cc566866302a1)) (q (w 0x2c642a3849105b2 0x1f3c3e0876d045e 0x2c94294852d0a5e 0x14240f242d98fa2) (w 0xb643a987c902da 0xcf441880430f0a 0x12ac23d42d98f96 0x11ba021c04305b2))))) (q (q (q (q (w 0xb7450a84eb0a96 0x1f4442587c30266 0x194431185d50f0a 0xd7426c40438086) (w 0x1240db81f085b3 0x1e1425780428093 0xcf632484b28087 0x1d12248c52b0d09)) (q (w 0xd2455044af865e 0x2b5c0bc81f289b3 0x10e02187cc8a13 0x2a022a3c0e50ab1) (w 0x155629784c9067a 0x238a2c9c8430b35 0x2922322c4570266 0xc5424b465d9096))) (q (q (w 0x143437b83a68cfb 0x1a060c6817c874f 0x1a1646188dd116d 0x156237bc16903d5) (w 0x10b44d6470b815a 0x2b4239bc45701d2 0x75410747538702 0x145e1d885169087)) (q (w 0x129a42dc8610c01 0xc5e24c849d062e 0x157c253c0e10a8d 0x1c2e053870a8a8f) (w 0x2462430c8a303cd 0x145c27e48b78346 0x19940b3851789f2 0x177e2af85670bbe)))) (q (q (q (w 0x1a12471c86303c5 0x22b4297842d01d2 0x18aa456c52f01d2 0x184c1f84919866a) (w 0x75c2604a0d8b32 0x1fc30641d7839e 0xdaa14ec29d0532 0x17ac1a082fb06f2)) (q (w 0x8540d4460d8bee 0x26da50ac5a70bca 0x219c14d4a498406 0x175441085c90cf6) (w 0x13f2550c0e905ba 0x190c18b4ab988ea 0x14ac29687da862f 0x28d651a87968c87))) (q (q (w 0x882568c5290fbd 0x15c2f642218b76 0x25f64be81528b77 0x1a924d8c1b31361) (w 0x7441694ad986f6 0x3aa58ac2ab0562 0x79a075c0010b02 0x1bc22c0c11b10c6)) (q (w 0x14b434248638a52 0xb8417283d88d0b 0x7740f9806e9647 0x2c9e0fb805302d2) (w 0x8860a3807f0441 0x2cb6518820110fd 0x2512166c5970599 0x14b42a844038806)))))) (q (q (q (q (q (w 0x136c2604597885a 0x2b462968ad0928b 0x2cbe2958529101d 0x2162598c2c90dbd) (w 0x9d42af4b338602 0x17403080ea966b 0xfa41bc8840966f 0x6c44a24b3985f2)) (q (w 0x1bc52588f4928b 0x298456c86969677 0x1aa42dd87be95b3 0x1f8429988168b77) (w 0x7644fa4ad195a2 0x2cfe2958764967b 0x9ba5a0c3c50a39 0xdf43d74b438c16))) (q (q (w 0x2d1e031811a968b 0x80c4144b498146 0x2bb60058aec9697 0x2d3630d83cf0825) (w 0x236a45ec16d1179 0x2d364a9885f169a 0x236c307840507a9 0x1fa2202c85f12a6)) (q (w 0x14c43de4b4f8a6e 0x1ffc5274b518f72 0x267e101899e8fff 0x9aa527c3490981) (w 0x24ec5214b538296 0x1d04521493b933e 0xb2440a499f86f6 0x220c42e4b558dde)))) (q (q (q (w 0xdf42e04b579486 0x10f421c85ea96b3 0x3a429d8b4c96b7 0x5b44458ad4969b) (w 0x2d7629787e09117 0x2d7e0b4827304dd 0x1d525b0c1e505be 0x17825b1c7c10162)) (q (w 0xd6426b4b6581c6 0x2c3226bc54d0aa2 0x102c201454d9152 0x4cc2a682de8807) (w 0x214445c840c9153 0x11b2206c62f0c46 0x1052201c40d0806 0x261c2b688dd06a2))) (q (q (w 0x21745aa440d8856 0x3dc3844b6785b6 0x1c8c2494b6981f2 0x1c006800e96d7) (w 0x2054297877a801f 0x2d4e0a78b5296db 0x2d25aec53b16b9 0x16fc13140b58af2)) (q (w 0x16fe10c83308af3 0x20325b7ca430ec1 0x20425b8c8150a56 0x190e32187e10a6e) (w 0x1f725b9c3010939 0x158a5bac8150a5a 0x13243dd4b778076 0x343104b798f72))))) (q (q (q (q (w 0x17ca5bdc00b000e 0x360058007001a 0x1c843fc87a7113d 0x860c88020913f) (w 0x646408842d0fb5 0x105a5bec38b0bc1 0xcee29b80e70676 0x2a520e7c1cf15d9)) (q (w 0x14c43e54b7f82da 0x14c440847cf8f9e 0x2e0e29787789703 0x1dfa5c2c1310d21) (w 0x20325c3c5390a56 0x1aa25c4c77b0346 0x18c3b54b8b840a 0x16fe29a85be971b))) (q (q (w 0x259a44bcb5d112d 0x5b44304b5d824e 0x14bc39548618b1a 0x14bc40b4a5194a2) (w 0x14a43be4b8f8a6a 0x1a6a5c7cb8f0efe 0x14b43ec4b918a5a 0x2e465c886a89727)) (q (w 0x1e4a064c0c901a1 0x1ada5cac6cb027a 0x2e660998b97825a 0x28c20283eb0805) (w 0x1fec006440387d6 0x10161808806801b 0x3a53dc53714f5 0x10fc3df400f8d3e)))) (q (q (q (w 0x10fc377469f8dbe 0xfac3e84b9b902a 0x2de43df4b9d8d9e 0x1aec09a86de973f) (w 0x1b2c09a86ee9743 0x1efc5bc8552826b 0x2e0e5c38b829747 0x205a5d2c0251209)) (q (w 0x2702597cb2f1702 0x2e0621184250a0a 0x2e0e5c38b831021 0x5425d3c37b1089) (w 0x26925d4c0c10186 0xdf43534bab83b6 0xfc08c4bad8f7a 0x166c2c785b103ce))) (q (q (w 0x1efa5d7c05b10be 0x253a5d8c7bd0a52 0x13244c6494f816e 0x2ed61c980ea9767) (w 0x2cbc4d48a2b1589 0x14a43954a2b95a2 0x21de43b81e2976f 0x1f42374c6e916f5)) (q (w 0x6e45a94b7b8a52 0x1b2c1f587cc9773 0x2ef646a87dc9777 0x1db635a83eb0ed9) (w 0x2efe35583eb0dc1 0x254c09a86091741 0x20660ed8818826b 0x298a56ac45f15a9)))))))) (q (q (q (q (q (q (q (w 0x115c5ae4a6388b6 0xcee22e833a96bb 0x1cea22ec0891555 0x88c128473b88c6) (w 0x2aae1198b1884a3 0x28aa398c0050e61 0x120c2524a2b8012 0x276e0a289da894b)) (q (w 0x290255bc145156d 0x14e445b446188c2 0xb6624282d88a73 0x2cb222fc45f1691) (w 0x4bc4e348b7825e 0x115e22b89ac938f 0x84a41cc4551071 0x118c5194213828e))) (q (q (w 0x118e231885a935b 0x29ea228c4511159 0x28ac5c7485b88b6 0x116622c8660915b) (w 0x2baa083c139020d 0x1154306445b88b6 0x18361be836c88ab 0xea41de82f31375)) (q (w 0x74c5764661869a 0x28ae26487e89377 0x28ce3bb83010ed5 0x2b52520c88715a9) (w 0x2c8c3cd437f86fe 0x2bae116814e94f7 0x7624c801d060d 0x204c183c5291029)))) (q (q (q (w 0x24e617b89389633 0x1072591c0d70c01 0x37414d4b2d873e 0x14d43bd42c18582) (w 0x2e8626385b69693 0x29aa5e0c22d15c5 0x29ae57481f1127e 0x23325e1c14d1545)) (q (w 0xdec56a48cd8182 0x1d9c09e86b4978b 0x1dbc5248786978f 0x1e944a84bc990e2) (w 0x8b40a649518e3a 0xb72155c2ad0556 0x6dc4ea45a98b52 0x6d411682b093ab))) (q (q (w 0x2f3609987829797 0x2dde0a9801516ed 0x4424f3c23113cd 0xeec54e41118792) (w 0x13f21ddc3ab05de 0x2ae21e4c1470292 0xeec4ff4a9d871e 0x6dc56f80488777)) (q (w 0xaae4a382aa8093 0x1e0a2c8c0910b21 0x14c4366494794b6 0x14c44024ab98d92) (w 0x14bc5194adf9012 0x10fc36d4a339536 0x9cc3224bcf8f2e 0x2f460fb893e8c8b))))) (q (q (q (q (w 0x14325a2cb450d35 0x1efa5e9c08d011e 0x2e340318bd58a5e 0x2f66099878c97af) (w 0xa6a1c9c39316f9 0x176c2e682db1092 0x6c426d89dc8b9b 0x21260d982b089b7)) (q (w 0x28021a2c3450839 0x80c4524a018182 0xe8448a48a590ba 0xd161a2892c96fb) (w 0x2f6e49683490839 0x1b2a4a8c4c912a1 0x2f0a09dc6a50276 0xd245e1c15102ae))) (q (q (w 0x1efc42d87e097bb 0x2ef43ed485b9022 0x230c46e885b0826 0x2c143a6485b9096) (w 0x2c164258a4b0f1e 0x2ef6014802507c1 0x2f7e42580e90825 0x2c065cc8b010d81)) (q (w 0x1e425e6cbcd0f61 0x1e1a5f0c7e90266 0x1ec10f4be38266 0x2f9609f86a8843f) (w 0x1aa25f3c1310d49 0x28443c34be98262 0x246648c87dc9423 0x212c16b80a11049)))) (q (q (q (w 0xbb41778448904b 0x5b42d681e697d7 0x223430045ad9096 0x15c2446c84b06fa) (w 0x189452145719096 0x109c1c38bde97db 0x2fac41f8291112e 0xa4444b898711ba)) (q (w 0xa2c5564bdf9096 0x11462e58450955b 0x28441c4bef8b12 0x212c2b64bf1825a) (w 0x225c2138be30adb 0x1ebc3e9837b0522 0x18aa5efcbdf0fba 0x18ae4258133112a))) (q (q (w 0x116a44aca2b0fd5 0x1f4c3d8869d1602 0x1aea515cbdf07f6 0x2e520b8c84b02e2) (w 0x5c442589530c12 0x225c21383e507f6 0x5c61488bdf1456 0x185248cc9191019)) (q (w 0x18043544a2b866a 0x21ae184886a97bf 0x1e224e4c0c31391 0x195c04b4b97972e) (w 0x21943c94097846a 0x21961bd8b94846b 0x20f2598cb310f7d 0x2ecc4ab86470a1e)))))) (q (q (q (q (q (w 0x20f64258335130e 0x1a3a5cac0630b59 0x1d32350c6a102da 0x2fce525878f0b5a) (w 0x1d22460c37d1181 0x212c46047499362 0x1d9c09987709183 0x29c05680ea97eb)) (q (w 0x18c5d789ad0232 0x5b442f858f17c6 0x212c387879d01fe 0x2fde0768150975f) (w 0x21d4076814d0551 0x185a3a4c9b10e92 0x1d4435d813d1342 0x212c3d887830f76))) (q (q (w 0x26c60788bf69343 0x1c2244ac8950fdd 0x28fa5fbc0f101da 0x278c360820300c6) (w 0x212c3c487570fd6 0x28fe3c486c10256 0x532460c1311181 0x2f344a94bf98366)) (q (w 0x230c32889730c82 0x1eec3db89871076 0x1ecc3cc87bf16f2 0x17025fdc84b0f62) (w 0x1a925fecbe106f6 0x20f43f588c19182 0x2ff4406483d866a 0x1fba41ec83d0fd2)))) (q (q (q (w 0x212c3cb881513c2 0x11241a78bfb107a 0x13bc321847b0da6 0x1284320483d884e) (w 0x261c30484b91186 0xdec26487d50f3a 0x11243e9834f1096 0x1b4c32184ef084e)) (q (w 0x1f743ed87e10f5e 0xd3e23d883d0fb2 0xb6c0fb82b314a9 0xd8c1af88d08c13) (w 0xef41e1883e8da7 0xef41e2891c8787 0x78c4908412877b 0x166c4c385b111ba))) (q (q (w 0x4bc300483d9096 0x1dec5fa8a429243 0x188c3b8876b084e 0x212c0b888971076) (w 0x2bc410185b49077 0x1d824f0c84b0f76 0x2c0a52ac80702da 0x2f945214b0380c6)) (q (w 0x2f960f085af1102 0x2e564038b950ec1 0x212c0378a311079 0x2fcc4f08b950406) (w 0x1bc41f83870a0a 0x290a41ec84b0336 0x28fc10181331606 0xfec4d08b9517e6))))) (q (q (q (q (w 0x1bc213883d07ca 0x2f9241ec84b0336 0x1fbc3b2820302da 0x2dd43df87971016) (w 0x13040cd883d0a5a 0x20ec369806f097a 0x11241af8363084e 0x212c5f5834f0786)) (q (w 0x20f64658a429077 0x232e1018b8d03c5 0x2686137817916a5 0x2b9c5668bc11771) (w 0x2ea44674945928a 0x232c03781b714ce 0x66c41f86b10a0a 0x2682358c84b0ece))) (q (q (w 0x1ba465c1b71752 0x148437a88cb1792 0x16c435883e50a4a 0x2fd43bd8a430c5e) (w 0x109c3b5877f0ee2 0x130425e883b02e2 0xf0c224835f06c6 0x25144258beb069e)) (q (w 0xd8c1af84bd0982 0xd3c5f583c30892 0x1504469406f9076 0x80c5f180631276) (w 0x5b45d787dd0f0e 0x1dbc21386d30e72 0x1ac41e184488d63 0x112c5f587d30fb2)))) (q (q (q (w 0x5c43f087af069e 0x2c42225c06f0eaa 0x16542d881690b46 0x9fc31784d5137e) (w 0x290c49d82730502 0x28443ee820316ae 0x109c3c38aad0d7e 0x1f8438787d50956)) (q (w 0x1ce43d787d3045e 0x112c1de84490da6 0x1bc1a781710ede 0x212c4588b4680df) (w 0xd3e30482de82e3 0xef637781390fd5 0x173a224c8ef0ea9 0x134564444b9096))) (q (q (w 0x212c08b44d593de 0x46e425811a822f 0x11b21e9c84b07a5 0x212c08c446d9096) (w 0x476425811c8233 0x104a20ac84b0829 0x212c20844139096 0x11be425846e8823)) (q (w 0xf5a235c84b08d5 0x212c1ec43d79096 0xf5642583d487b3 0xdb220bc84b082d) (w 0x212c1b7436d9096 0xdae425836a86df 0x21fa1b8c84b06e1 0x212c47a45959096))))))) (q (q (q (q (q (q (w 0x182642588f28b9f 0x23aa358c84b11d9 0x212c4a947399096 0x1136425844c9077) (w 0x266a43fc84b12cd 0x212c2cd48b19096 0x228642588a08b37 0x217a465c84b130d)) (q (w 0x212c2ab485f9096 0x23ae42589748aaf 0x236a476c84b12d9 0x212c4b548db9096) (w 0x23ce42589c491df 0x291247ac84b1379 0x212c4db493b9096 0x21164258844928b))) (q (q (w 0x12e21aac84b06a9 0x212c42344b99096 0x254e42589de908f 0x29e243cc84b10f1) (w 0x212c44249679096 0x4864258120910b 0xcc24b5c84b1319 0x212c54043319096)) (q (w 0x1556425855492db 0x124229cc84b0a71 0x212c52444919096 0x20a6425882892eb) (w 0x16d2342c84b0d09 0x212c5a645b59096 0x22f642588bc930f 0x41a445c84b1115)))) (q (q (q (w 0x212c59341079096 0x266e4258b3a931b 0x164a206c84b0819 0x212c45b45939096) (w 0x268642589c6916f 0x100a429c84b10a5 0x212c39a44039096 0x26de4258b4a8e6b)) (q (w 0x21da2dfc84b0b7d 0x212c5d948779096 0x16064258580937b 0x28f2306c84b0c19) (w 0x212c4c449c59096 0x4d642581349313 0x2e9a4e3c84b14f5 0x212c4c249df9096))) (q (q (w 0x212e4258b46930b 0x9a40a7802503e9 0x9456d49e1845a 0x28f60f888e49423) (w 0xf4a51fc60f07ad 0xbc56546698cd2 0x292603183c6948b 0xf6253cc1f311c9)) (q (w 0x11843ae48b5916a 0x5b439d44618f92 0x29ee02b811a8f93 0x3f60da80fd0989) (w 0x11ba49cc93906dd 0x82c2ca4a81906e 0xfbc2f54acb80ae 0xbdc1b74adb87da))))) (q (q (q (q (w 0x2c0e411811895cf 0x13aa112c22515c5 0x188c328846f06ba 0x18c1b74ae38702) (w 0xdd4215846e964f 0xf7c12583be9677 0x109c46a424b84da 0x2d2e46f8744968f)) (q (w 0x15925a6c0dd0231 0x3d45634b57813a 0x238e471811a958f 0x2e9e41086231065) (w 0x17825d4c84b06f6 0x281a2f0c3af0102 0x1e401f801b0306 0x46c08c81e503c6))) (q (q (w 0x281e11e88510b62 0x1e400d803f0ac9 0x212c08c81e503c6 0x6e03188211062) (w 0x27fa418c8d908dd 0x1292339c0050ce6 0x152c40b4baf8316 0xb7c50382dc9767)) (q (w 0x1dc08b4a078bba 0x79203bc09d0196 0x16c45b04b5f96be 0x92c2934b618bba) (w 0x92c1928b428497 0x2d0e1fd828b07c2 0x166a5dcc1310d4d 0x230c4654bc990a2)))) (q (q (q (w 0x2a7e0048a9e97c7 0x27325dccbb90fd9 0x187c2204be58686 0x20cc46c836e8883) (w 0xb245854beb86f6 0x106620c89c097e7 0x2c3229ec53d0e19 0x20725fdc58b0ad2)) (q (w 0x21c158481d840a 0x22fc1b84bfd845a 0x3dc045834c917f 0x2d1a5ffc0f71796) (w 0x8b40a54b478566 0x3006137826d02f2 0x14ce299838f0895 0x180a601c8b50239))) (q (q (w 0x1c552485390a6 0xa345764aa58016 0x8641314c05851e 0x214e429836c980f) (w 0x4624d7cb25135d 0xe3c2094c0980aa 0x302e1c783d88827 0x30363f685310fd1)) (q (w 0x22aa607c42708dd 0x2092455c0a10256 0x2e4c40548258256 0xd3e0da834e9727) (w 0x252a342c4350d09 0x183c1ec4c118256 0x13ee27d88ca9827 0x10c420b833b16c9)))))) (q (q (q (q (q (w 0xc0c17c88dd0866 0xcd433588cb12ae 0x121c240895285f3 0x5140a484b68607) (w 0xc0c17082f88677 0x191c19d838f0cd6 0xbe629683351196 0x105c08e836907b1)) (q (w 0xcee470859a8607 0x23fc218c34f11c9 0x19ae49885568867 0x1a6634c81310f85) (w 0x45a470c42d08d9 0x281c2cd48ff9046 0x2d9632485569263 0x14ac2648b25131d))) (q (q (w 0x2174031891e931f 0x80c455491f8406 0x305604882369157 0x158260bc38508dd) (w 0xdec4194c1980f6 0x3076444885e9837 0x19ae29b83350cd5 0x294a60fc52b1649)) (q (w 0x105a529c2d1059e 0x1d443af838f066a 0x154a3b1c7630eaa 0x133c3374c2197c6) (w 0x15b441d851109a2 0x2c9433888c50aa6 0x68448344cf8a62 0x46457b803b002a)))) (q (q (q (w 0x172c42f858f11b6 0xfa42f5466f9196 0x10fc2b648c587ce 0x28fe51f885e95ef) (w 0x90c4834c238602 0x32c0c38013038e 0x46c06682df00ee 0xaec2978c208027)) (q (w 0x107453b842080ef 0x61e5f387ea819b 0x9b2121c1250cd9 0x1fec559800d049a) (w 0x14c48b490782ea 0x25742ea88210232 0xa84092826d04e6 0x1bbc3c9881501ae))) (q (q (w 0x133a150c90705a2 0xe1c28987eb1512 0x9b410884fd09f2 0x126416d818904e6) (w 0x1ce4493865f0bba 0x203423a88a10b36 0x5a43fc87210f4e 0x1bbc1598815100e)) (q (w 0x12fc1de8b191026 0x1e4c150893708fa 0x241c0ec81d105a2 0x7640bc82aa83b3) (w 0xbdc26987cc8543 0x10d442385330896 0x1f7407e86ef101a 0x2342f980f901e2))))) (q (q (q (q (w 0x35c40a880702d2 0x11f440981790542 0x6b40ec8ac91632 0x3f60ec81ad0552) (w 0x3446382871801 0x5d43fd80fd1566 0x9bc07ec2a103b2 0x29740ea800c83b3)) (q (w 0x1a92150c24d03da 0xb6c15982ad1646 0x177442f858f0f76 0x2034298812b0b36) (w 0x9cc3c989051026 0x340d6828b0d96 0x3f411181d90512 0x10cc4118600886b))) (q (q (w 0x2654352813b01ae 0x6b43dd84350542 0x9cc1458289001a 0x3f4111879303b2) (w 0xb6a07ec0fd04e2 0xa2400640138026 0x23fc16d413b850e 0xacc06b812b03b3)) (q (w 0x9cc04d82a90562 0x4ec0d680fd04ce 0x4ee14586cb0f26 0x9a40fa804713c1) (w 0x21b423d894c8543 0x6cc0da89bf0867 0x10d45fe85f2886b 0x133e09d80fd159a)))) (q (q (q (w 0x2eec52989890ddd 0xac405b817503d2 0x27dc2f989e904d6 0x7a609d80fd0ff6) (w 0x100c1ea89891769 0x4405d86cb1776 0x173c06b803903d2 0x20543f5813311b6)) (q (w 0xa4439087a70796 0x217c30780fd0136 0x203426788130a62 0x30406185f283d3) (w 0x133c0f487cc899f 0x28442f941e981fa 0x134e07e81b517fa 0x7a626981e90f25))) (q (q (w 0xaac09982b30b29 0x1fac3c9805303ee 0x9ac0fa81ed0542 0xc09d80fd0136) (w 0xac209dc1e90366 0x9a40f481b3008e 0x7c2150c13b01fa 0xa8615081e90366)) (q (w 0xac416e80d711fd 0x3415386ef024a 0xacc15081f703aa 0x9a40f481b30136) (w 0x1e4c09d817501fa 0x9a40f481b30552 0x1ce2006c13b01fa 0x2d9425b40fd824a)))))))))) (q (q (q (q (q (w 0x7a6058874c8277 0xa863ee80e90ef5 0xb020f0c20303c1 0x12c43d242a79132) (w 0x105a160c2e305ce 0xee428a44b7870e 0x19c415d80770a9e 0x151c08c44d3964a)) (q (w 0x2b413a8279056e 0x173c4d7882910a2 0xad42af45138b36 0x1c2e08a870b0536) (w 0x236c45884a71669 0x166c2b782130e16 0x9e402e80610e17 0xb7416f8513056e))) (q (q (w 0xb72289cb250baa 0x2b9c1f047399606 0x3dc33a834c9133 0x109c5f846758012) (w 0x241e01a80d0918f 0x239246cc8d91065 0xbb4435491783ea 0x11bc203836c90d7)) (q (w 0x7c40c6885493c3 0x13ac409418d836a 0x9ec095873493d3 0x284641b81168e6b) (w 0x982529c06306e1 0x80c53c4a7784f6 0x22d42f64a7983ee 0x8043544ab38162)))) (q (q (q (w 0x2b2e0978aca95cf 0x173a581cad908dd 0x2cbc51c80530136 0x8bc134847d15ba) (w 0x2c8e1bd849095bb 0x1eb259aca3111c5 0x1ef43dc87b7153a 0x292254ecad10f5e)) (q (w 0x2e5a524c301025a 0x23c43f34b658256 0x16c5da83d491e3 0x22842e788db1166) (w 0x1f4c1f585291312 0x1f4a3e0c6bf0f82 0x2b443f687c308b2 0xb74447859688b3))) (q (q (w 0x1fbc29489ac8f87 0x1a1a447c7ed0f62 0x2a4c1ea468787d6 0x2a4e45088b31076) (w 0x236c4d680d7150a 0x1b3c29486cc972f 0xfac5d48bb08d9b 0x2e645cb8b190d9a)) (q (w 0x2ec04d822f0086 0x223a58ccaeb0186 0x1b045b2822f0136 0x223e58c8aeb0176) (w 0x2d4418086671819 0x236c56f87cf1572 0x8bc580866101ae 0x30c05d809b045a))))) (q (q (q (w 0x9a444788e510aa 0x1f3e1338aeb15ae 0x13ac0c884c91739 0x2e641bd8a43108a) (w 0x217c440855711f2 0x1fa417c87ee911f 0x2a7444787ed0fa6 0x340fb88a10cbe)) (q (w 0x10c56888550a12 0xb14140897c911f 0x80c4d788db058e 0x1e243f78b65136e) (w 0x1c4c36087d30fd6 0x23124bec7e30f3e 0x238436186ad0aca 0x1f02201c40301c6))) (q (q (w 0x100a3e0c7df0e1e 0x17044708bbb0702 0x217c44088db0f82 0x271c5cc85cf00b6) (w 0x100e56888a11166 0x205c3f08b9d0e85 0x2b4445088b30806 0x10c44788e512fa)) (w 0x9a404d82910422 0x2ec1338ad70022 0x8bc3e78ad10186 0x40395d6)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14647012050793696149510),(3,1026919682631073927),(5,1026919682631073931),(6,102816619552880),(7,98967590600720),(9,29233222134314316329596799643072931738253458063370),(13,1022662088029662530512739385376),(14,487301631484064890391735115939970007236679),(16,11678310537),(33,1753174),(36,129207784300683),(50,1582191371073917348503010435743750),(52,1425551),(53,12618090910408166268998),(55,133605495619799),(57,111526358554691710335696904),(59,563009333223759931),(75,4381461043096104420541146531512456),(90,118477903405421912725274630),(100,4381530368342877960578152063369350),(102,8117553796211801292946),(111,1288079523354746894),(117,1825580289944514897476308764278790),(126,563013179702378525),(130,212523165492200682788326650029407069528578917757329434),(131,4612122915974116999197),(135,547234786332095281645961289864),(136,74054823978158554413744268),(137,8965959894120512471208),(139,157232310468630),(140,157232310468622),(141,157232310435854),(142,157231907782670),(144,1288059731944095769),(154,5756068765217460027480),(157,549497984988561450),(165,91819019944070),(166,94018043199622),(167,98416089710726),(168,124804368777350),(169,14905419600110310195234),(170,92918531571846),(171,95117554827398),(172,99515601338502),(179,194620672491619),(184,23878351220449002249256982),(185,10847144907794660253702),(189,1026919683100868776),(190,100066833784966),(195,917537),(198,1058448728514699406),(200,1053962166686457949),(203,128104850071694),(210,2170465435547780508135207559380998),(211,10994520702001000833034),(212,6369414464686187078001509626396716),(213,10994736881380184383498),(221,837765199746654346),(222,8633918497494601515146),(228,532377691032703401500782886926),(231,1026919682966642856),(235,129206173704365),(236,2398346976348357214230),(240,11142342363015744405542),(244,100061397123095),(265,2028404386284037923462673126735878),(271,282280554095039643588122443799),(272,282270278373146871828672757766),(274,968375087236817043),(276,846779546430816403),(277,133605830910133),(282,85769423659067),(283,1089971177462849682),(284,1089973376486105234),(287,1058448728716075162),(289,1441187618846343197),(291,8929061901822569136274),(292,8255234144),(293,73148572348830995663216790),(295,121508719665298),(296,8966135536155247419546),(334,427414925892076731037272061131940495179816),(335,101167352135719),(336,119859250593819),(339,10588994115336873066525),(341,6936818045462168944774),(352,1630431716156735555),(358,2515266397298923014271456770277404),(363,1441187618913443865),(364,307042076882487431396084695084),(372,13097638680886774136866),(373,2271877479334687806636249575604240),(380,4612203991214515216463),(385,57496048109920638440809688417190494230),(387,8255332464),(395,123323641973908741550309414),(400,127243279833567804797796360),(408,549472143847866394),(411,986403780672577675),(413,549474892694093856),(414,15680281961188467425322),(415,262466865186225991416331493382),(416,12175328519691929477130),(418,1053963273782313099),(422,1053962723422060682),(423,96722736381154319414001696),(426,13245271208861257801798),(429,2535603290470436059051997159358496),(432,129207784546474),(437,1504246261309063238),(438,1504246261309063182),(439,1504246261309030414),(440,1504245711217672206),(443,11437247068317056942099),(447,100949475365900790123339790),(452,2028466291749516060052333485178886),(454,127557845295161),(457,19109680895795185690677187267669344262),(458,12470404365078758055954),(459,12470512453668838203410),(467,8966135553199758000274),(475,837769594638655542),(477,8929206034601757261958),(478,85769423691809),(479,134706416476340),(481,121510465020104),(483,3247018808625516978190),(484,1666398940054568995),(486,2941263),(489,1540279456911474758),(490,1540279456911474710),(491,1540279456911376406),(492,1540278906820018198),(494,972895730300936330),(506,1026940026482163865),(508,1094495120471548102),(513,842273747645948042),(514,61578490273863),(518,4501442453181932240922),(520,12765696388745191374922),(521,104576584920183949532782618),(522,12765696388745191309338),(523,12765696388194831515674),(524,1058470172078858451),(535,119857237205085),(536,96722736381093845670412320),(537,73450877460088965274198154),(538,73449143452635238231269527),(544,123313975794438577060413468),(546,1026942225773822109),(548,1053962171786944566),(549,549489738181656602),(550,12987016787981636993041),(552,126039482375448200147861563),(553,29319845718421472788291606),(554,4549806655356813774617112663118893514687528970),(555,3579082725447983906838),(556,599228873366940919434832134166),(557,409871000759697425),(558,103366643605651),(559,10551929466763308433433),(560,64684246423623442796642318),(561,549482587396194321),(563,8412701696994047139994),(564,842270998598623371),(565,1585320401323098192),(566,1585320401323098144),(567,1585320401323032608),(568,34155733468823776722681870),(571,194621209395299),(572,1288077325875019802),(573,1917155),(574,1982691),(584,563012083009585200),(585,123315045737123898500644930),(594,31738066224962816010682402),(595,14351864159359312551942),(596,15638003880),(598,2373324208112046637570628149190690),(599,12323339334091253866510),(603,12766097225604701700122),(604,563012083009781840),(615,968374535333167216),(617,921065172661704905407299280948),(618,1094478076094898315),(619,4237311749177358838688117838567301463753162818),(620,129207314636939),(621,8929282590301354418349),(622,15906472108),(632,940872213290275484610427584563),(637,549502933931802674),(644,828762948562706567),(649,20272755372294808110281649409895972896),(650,1675403390463148084),(651,921139219441979310386612437042),(654,1103498469489172659),(665,517964540790104090),(668,481918149437308975),(670,168800493185677839290464912911126164422714),(674,309519165813032273038830600224),(675,2028404386283927211470834052063238),(678,1445703312900284454),(682,4612194984015730008106),(683,3473530),(684,14351864145614343323654),(685,102814672461867),(686,14499438098204019736582),(687,14315123789751604543522),(688,2312442300355490579888528234397714),(689,14942159955973048975366),(690,15089733908562725388294),(691,15089887040847405711394),(692,3449143),(693,309519165923712737481087778833),(694,549492487027818528),(695,3547451),(696,309519165923766794971811274812),(698,10469998625),(699,3514641),(700,16624574905800796888285198),(701,3449113),(702,3514649),(703,3547417),(704,1734183115005916004366),(705,3416349),(706,3514653),(707,133604757135541),(711,3514655),(712,116010826260627),(713,549472143847800858),(714,2398346971950310670350),(715,14020088509750865256508),(716,14499591248083033849922),(717,3539066),(718,133606032556210),(720,3186987),(723,3350827),(724,19647258394225192691089440),(726,4501469454986473979918),(728,3547439),(730,549465545972727846),(731,34156139369264188121284678),(732,963869287847886934),(733,1288097668987805728),(734,133605830877365),(735,517946946456313882),(736,563003285842821152),(738,3547447),(740,3383611),(741,3416379),(742,8681324441756512924499580899557402),(743,67072356958222),(744,1058449279075877039),(745,80273610948675),(750,3547457),(751,4125806662055217741960492344610865374659149858),(752,16617236416925606785221221818539524102),(753,3219787),(754,123616834470152191827386402),(755,14942313105852063088706),(756,80273610948710),(757,15052993570294320398402),(758,1288077325875019790),(759,1089951383434608754),(760,133604757168309),(761,80273610948720),(764,129207784276011),(767,100949475365906288218857546),(768,1288072926284955665),(770,2515266406971510306941989988876316),(772,1771099121151471960078),(773,15638003879),(774,12322861933837510909966),(775,3514711),(778,13356005721448725102666),(779,96718234826095207838384153),(781,3514715),(782,35365286459720864111280180),(784,702641815480746012),(787,1026942225639629000),(789,29319845736435871566536763),(790,1053922586415644778),(792,32342160285471893740584982),(795,1062978716488294539),(796,2951834874649145196561),(797,3481959),(800,517249969381996858393991276495674932789314),(801,15705260155),(802,833233007782928444),(803,3416427),(804,3481963),(805,124806650757288),(806,2150158270166506314933169543004166),(807,436897547668373521),(810,986406529451647123),(811,837771247731761298),(814,562985691509047338),(815,3449203),(816,73148646149317537614151818),(817,8966176086144348250251),(819,436896997308579865),(820,31435871780660690543067206),(821,486447589735653418),(822,11806208973589243494429),(823,1360491114580098908211968849235594733703872530),(825,968374536876769427),(826,1053962721878720659),(828,1288082823433101326),(829,1288079525166710806),(830,13208337187768711716937),(831,10551974509357860085774),(832,100067437764742),(833,3579064711049474424854),(834,1032515441575152628214060523546),(835,684600475647664144),(837,34156139261156903793066016),(838,11806479192865622130720),(844,14362001441),(847,85768417288270),(848,100058712563728),(855,684627416971264024),(856,2398328957551801188366),(862,117659959230487),(870,133051108515864),(873,1058467422225785007),(874,1058466873409683661),(884,810742502202245148),(890,1099011912090706067),(891,792729753094307879),(893,819735405792378934),(895,837749804301860922),(897,80273610948672),(898,4169319985712998858769),(900,80273610948686),(901,11145065111753407323852033750603385507228309078022),(902,14315123807345938333762),(904,981864992377716826),(906,80273610948704),(909,436896997980028953),(911,1012721393541574235948188811274),(913,123617277192009961460531234),(915,16617114724944771795730637837180223498),(917,98967590600828),(919,10551947485560669921312),(920,1099011909875818634),(922,292764215704494094),(923,37782510941179011878092822),(924,2398346971950310703118),(925,2914801762269296590870),(926,1094495670428213395),(927,118761685434439),(928,1589832797848731696),(930,12322934001327489499150),(932,8965964399368870273158),(937,153824247165813226898073070772647151149090),(945,7018312956572696138332952435539994),(950,7896044216647773003834),(993,309520072249192106574746091552),(995,16309330098),(996,31132754688364718296662038),(1017,98967590600806),(1023,1089970077414260850),(1036,401455),(1037,12322934001327489499206),(1038,1360149213027319825),(1039,3383655),(1040,3383583),(1041,2629919),(1042,292766964819116057),(1043,128657491705979),(1044,549474892694028320),(1045,2941215),(1046,1292568830941724704),(1047,102261024579611),(1048,1508759207657734176),(1049,1585320401054597152),(1050,1585320401054597185),(1051,2892063),(1052,34155733486838173420224534),(1053,549492487027884064),(1054,11179235868758369755168),(1055,118761685926088),(1056,29319698144468883111936022),(1057,12685025448),(1058,549492486759383072),(1059,517972787932479526),(1060,842270998598467723),(1061,1288072927291637782),(1062,29319698112943136233275424),(1063,1094475876802961555),(1064,3547423),(1065,2951834876848168452110),(1066,1058448728514674830),(1067,11142297321521979711530),(1068,13208332681418425950255),(1069,1032512722967784510947531915290),(1070,11806425149669892284448),(1071,3506298),(1072,10588894999310626013198),(1073,1089956880120242204),(1074,684600475110727713),(1075,101167351095319),(1076,108205613165563492789141574),(1077,1026938926030594183),(1078,116009685147786),(1079,1288079525166710798),(1080,563003285842886688),(1081,73450914497709894297575559),(1082,1094477525801844870),(1083,1771099123350495248398),(1084,4501442438886804815897),(1085,12507189738243388162054),(1086,2028478672963555933725056765018140),(1087,1288061931168702486),(1088,3514721),(1089,2892097),(1090,29319845686888028321480733),(1091,3481935),(1092,3514703),(1093,255041945181199821217651351566),(1094,3579082724898228092945),(1096,2150183023526277184971203076702218),(1097,3383643),(1098,15704367200),(1099,14631256187),(1100,100953275899617767240359950),(1101,707150362641645626),(1102,80273610948732),(1103,33853022344527157685223464),(1104,3440762),(1105,3481903),(1106,34154552733070276633559054),(1107,3383607),(1108,29319661151888348744646694),(1109,4169256924873861939225),(1110,133055269396603),(1111,1292563332980850710),(1112,549469944556175382),(1113,3449175),(1114,1292580927314640918),(1115,292766964282212369),(1116,3383639),(1117,2066283061724913516558),(1118,4501469454986541129742),(1119,1544778107864006670),(1120,504456490754105418),(1121,3416445),(1122,123314123386405015691821122),(1123,66797320934761518516789273),(1124,103366643826827),(1125,3407994),(1126,986407080079843475),(1127,824241204979908742),(1128,1062978718233223343),(1129,19647258394225192422604814),(1130,14020088508102268911676),(1131,3383631),(1132,1508759207389298720),(1133,67072356990998),(1134,3416411),(1135,2744607),(1136,12987070831177367224352),(1137,1771099123350495215630),(1138,1425454),(1139,1089990963436904531),(1140,85766269542459),(1141,827043686533867342118183862342),(1142,8296332496021207130562548075782162),(1143,1504253408134668358),(1144,128650578780256),(1145,454634856505781752285016908601761049657410),(1146,27716902971),(1147,842274297670213779),(1148,3481969),(1149,14631010397),(1150,129206173802669),(1151,176473763954710),(1152,981884780365078567),(1153,102816753819802),(1154,1094477526070509718),(1155,65289410679054060817121415),(1156,1612380482732572742),(1157,19647258394225192691040270),(1158,3121467),(1159,129207784136843),(1160,279794095952431733781381193750),(1161,6442835983),(1162,990912328639144083),(1163,93469629595694),(1164,104580717454738217274826811),(1165,11677474865),(1166,1099011913835569335),(1167,34155069282441685553725472),(1168,1288072928499548177),(1169,1094495120404332698),(1170,13577366650333239574576),(1171,3449191),(1172,118211594215559),(1173,8412710711340798935190),(1174,1053963273782313164),(1175,128650578780224),(1176,2474701579603035184346131025100814),(1177,101716503879814),(1178,15906472107),(1179,1094477526070542490),(1180,100953275899579284265820174),(1181,1504263854031978510),(1182,1094495120471548054),(1183,792729753094414482),(1184,106390010462029247152390169),(1185,100059182391311),(1186,562985691509030944),(1187,14361878592),(1188,120410617782426),(1189,1288077324331466777),(1190,1094498968359362743),(1191,828762948898070675),(1192,579393721486876025016562384936),(1193,549502933931933778),(1194,13577366650333239771216),(1195,481935743771099215),(1196,120960976576587),(1197,125358889861273),(1198,11806479192865420607517),(1199,1288114711418036256),(1200,118761684885527),(1201,11806353092076122865689),(1202,972895730301067417),(1203,27716903019),(1204,68916704768357243251392650),(1205,563017031416119388),(1206,28455182395),(1207,1099011914909311159),(1208,15089733922307694616582),(1209,13577312604388663763017),(1210,4612194960923368480800),(1211,940931148534693687421135396896),(1212,102815746965565),(1213,13577312604388730871887),(1215,11806208973589042167833),(1216,13355992207350704087117),(1217,133605831123154),(1218,50031738748950),(1219,3579082731498989117472),(1220,4612235510914146893853),(1221,111225787599529900205940815),(1222,3288653839),(1223,563013732679901244),(1224,102816485294234),(1225,7584088145),(1226,1058449279075868826),(1227,120960977551507),(1228,8670987648018593210506),(1229,783693409666990102),(1230,118761685926023),(1231,34155991763780352463994912),(1232,292764765258956817),(1233,1396163716999209010),(1234,828762948696916136),(1235,8966104026352293486731),(1236,1058466873409495179),(1237,8929066404872709161106),(1238,549482588402876438),(1239,549474892425592864),(1240,1022419930287661190),(1241,1058449279075721355),(1242,101167351947411),(1243,4501514496481178279968),(1244,1058470170937868475),(1245,1067478468093370536),(1246,4612235521361185693788),(1247,1094477526137757862),(1248,129207784677578),(1249,2150183021712667094620374800023562),(1250,12987070831177165439005),(1251,188030850195478),(1252,972895730502393991),(1253,1540294300318351379),(1254,125358889951436),(1255,601707171482019217629267410998),(1256,11806479192865622065184),(1257,103366643761299),(1258,1058470171944280203),(1259,968382783818088598),(1260,3813882065300745560858799776979029577131638818),(1261,247605539200129040543652315146),(1262,1090000867967975594),(1263,4501514514075243634720),(1264,7140235161609678654624763700576270),(1265,8006855301971831169081),(1266,8966176069101918019757),(1267,1094498968963309715),(1268,13577893572039464845360),(1269,130306826453197),(1270,118211594469399),(1271,1094478076094898330),(1272,127557845844085),(1273,13355951674954057777226),(1274,103915862720668),(1275,98416425255046),(1276,8966135548799832473746),(1277,114852565098911132379742253),(1278,14564253830),(1279,118211594076294),(1280,986406528176251014),(1281,1094498968963571890),(1282,1094498968963571893),(1283,8782530966338704686193726175051790),(1284,73450582456316567458594962),(1285,8929066404873044705419),(1286,247614909629780805311978291224),(1287,788210208669253766),(1288,194065949999126),(1289,15906611372),(1290,306078818200324343041614247578744315936372938171056162),(1291,1612398074918617126),(1292,11031603344631304355874),(1293,11437499272096421175334),(1294,1445686270402904102),(1295,1098997069757481128),(1296,118211594076303),(1297,8670987648569556943002),(1298,15906472125),(1299,118207567044679),(1300,15385134059856801185842),(1301,109412398870107956041179215),(1302,100062000963623),(1303,118761685672083),(1304,385039),(1305,102262836486215),(1306,981838050986819616),(1307,702630267789516861),(1308,33),(1309,102265051283483),(1310,96768432914478),(1311,549487538889867286),(1312,15680196381248863199246),(1313,12987016787981905813536),(1314,109413756493959),(1315,1058470169796755610),(1316,31133418919791602168094745),(1317,4295352335),(1318,163425616307353245215308726278),(1319,1062978719373934731),(1320,837768498281513083),(1321,1504245711217672239),(1322,100063074705447),(1323,98967590600768),(1324,824256600088977543),(1325,117653046353984),(1326,101716571013289),(1327,842269349196808334),(1328,6510223377),(1329,12322906976431257542726),(1330,1094492917018550406),(1331,968374537145409671),(1332,819718361281486902),(1333,73450324183863695800156299),(1334,7969961829223346929810),(1335,96768768532615),(1336,1058466873409249419),(1337,73146875099735434166681735),(1338,26599578134329822517215302),(1339,11437274089914821189654),(1340,747675611052908593),(1341,1288072926284922897),(1342,990912328639144093),(1343,13355929156955920621615),(1344,1292586425543950368),(1345,1053910488633172043),(1346,963853889651286094),(1347,6863017558368784269427),(1348,115459191160925),(1349,100062068351030),(1350,28723593313),(1351,118211594018951),(1352,102265051635847),(1353,542264285352494175162378485782),(1354,13208386729564038815782),(1355,8322293841),(1356,85768417189916),(1357,8322211911),(1358,111834567592447048017362994),(1359,96768768565387),(1360,3732416490001880905621477370757152),(1361,129207784276138),(1362,8412526041763293757582),(1363,109412288162616967747461162),(1364,981870491076845706),(1365,8966176086144348250259),(1366,118209782366361),(1367,111830139842387969061904471),(1368,846779546095444141),(1369,3210102802481504583694),(1370,8412526040113757872262),(1371,247606446115881703097323814922),(1373,100059182145551),(1374,1099011914909573335),(1375,1094495120471548039),(1376,123615100178949695544115210),(1377,990912328102273181),(1378,1058466323049701515),(1379,68916852234211894783967389),(1380,1094478076094898346),(1381,4169319980767075549201),(1382,1094477526137757831),(1383,68915671629080378624761991),(1384,16242131067),(1385,102815746203699),(1386,12322888959833724805134),(1387,101167351849095),(1388,794705),(1389,123314123386405014953541657),(1390,56524034381555442314764427),(1392,120410617364555),(1393,15200626076826045120544),(1394,8080516174183870578843),(1395,68174083399727),(1396,1094495120404078731),(1397,842273747645841542),(1398,1026919682631098536),(1399,98967590600782),(1400,100060793004071),(1401,828762948898177171),(1402,119853948862539),(1403,4612235510913610022941),(1404,128655343706227),(1405,98967590600800),(1406,963872585039691799),(1407,684577383084515351),(1408,1245217),(1409,193520556802080),(1410,6714903099597861945366),(1411,8966144560948835467414),(1412,1094502817254269129),(1413,11806425149670160719904),(1414,1396163716999208998),(1415,3367548648892260790728930442054176270729756678),(1416,747805852612901954708832616486),(1417,15704481888),(1418,842272098311438490),(1419,14630740064),(1421,1094498966815842487),(1422,1445703312832987162),(1423,15200626059232718217248),(1424,122408351372412926619615298),(1425,4612194984015663063088),(1426,3383418),(1427,1504246261309030447),(1428,15237519564973598654478),(1429,129207784399023),(1430,1094495670428688586),(1431,16242262139),(1432,85767141990461),(1433,108202661326189092844003375),(1434,216198623455870998),(1435,1825612478804273427330400673480719),(1436,3579060206902842753046),(1437,12986944727088460570656),(1438,130304812933276),(1439,100063813394486),(1440,1103503417291497651),(1441,1089989319605821590),(1442,119853277724753),(1443,14020520895449146466411),(1444,102262836715632),(1445,10588940058398791647246),(1446,1288061931168702478),(1447,128651115626587),(1449,828762946549137542),(1450,85769423691837),(1451,123615100178949695544049670),(1452,4612122917624323768337),(1453,123314123386407213708361757),(1454,1288082823701569558),(1455,91280651564806763794784270),(1456,1072111387911702669827462397966),(1457,981902378725490711),(1459,11806618804453869215776),(1460,986391133134307406),(1461,20771215915288153484462613428554760226),(1462,12483256432),(1463,106392187177829944342790176),(1464,15704481904),(1465,13208332681419566997542),(1466,14630740080),(1467,16616688715104353277841031299877453839),(1468,128651249950798),(1469,117655999504470),(1470,990912328974688403),(1471,108203104088588605979025455),(1472,8966176086145354850458),(1473,15704998011),(1474,102261091418145),(1475,12483256427),(1476,1053944574902657067),(1477,68177304625199),(1478,102258474082319),(1479,16241868923),(1480,14630739984),(1481,14630740070),(1482,6715164343562769129514),(1485,85769423954013),(1486,963853891463290969),(1487,15704367182),(1488,71633024244758429632692294),(1489,14020579405408447873084),(1490,8965959893569615552647),(1491,1292586425275514912),(1492,34155733468823774910742550),(1493,828762948696866863),(1494,133048558166097),(1495,31738066224965565326655522),(1497,1089933789302071357),(1499,810742502201974899),(1500,16241279009),(1501,963853890657984601),(1502,118761685377159),(1503,7895909108658951888924),(1504,968376736571383955),(1505,129202415288454),(1506,100949475365906288218857486),(1507,837753100084658209),(1508,2351226),(1509,8670811988390866796691),(1510,639009),(1511,85768417288256),(1512,788223403681267761),(1513,133605830647955),(1514,8255029307),(1515,102262836158479),(1516,15368724513),(1517,990912328639283339),(1518,1058466322579603590),(1519,1288097668450746394),(1520,15704342561),(1521,3121274),(1522,8670996655769617359051),(1523,7516987425),(1524,8322293793),(1525,34155733468823776454246414),(1526,15348200029416728420384),(1527,86749393237972751969910843),(1528,34155733486838173957218329),(1529,96718677764131256539545629),(1530,12482723873),(1531,842259452384034894),(1532,842269349062525062),(1533,1292580925569687590),(1534,842273747041968275),(1535,66195588530439463898341514),(1536,6899911046515867697290),(1537,3210102802479558344718),(1538,1026922431410167961),(1539,11437499272096353927190),(1540,1288055334098911249),(1541,12618090910408099020822),(1543,1585388571379499040),(1544,1288077326546059289),(1545,1932092074401251350),(1546,1089987120515678387),(1547,12987016787981905428497),(1548,2312442300355490579888528234397719),(1549,12987016787981637378080),(1550,2744442),(1551,27716984939),(1553,4501469473131100495894)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2561600,get4 s2561600 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2561600 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x31a3a1c3011815 0x14723e0c9cd12b6 0xf52088cb410222 0x11623e7cc2311ce) (w 0x1faa22cc7ed11e2 0x277c3e6488f9776 0x197c54e87cf0d32 0x116442f88a10c1e)) (q (w 0x2d5416e445995a2 0x2fcc3c146998f26 0x1f3e3dd86df0f7e 0x1e22473cb8b1029) (w 0x212c5d48821163e 0x20e44db878292fb 0x2ae64d687ba9073 0x1ebc3d8842d1071))) (q (q (w 0x2b4455c89ad0f7e 0x212c46f8a5295bf 0x1ebc10187c291bf 0x1eec3df87b10f06) (w 0x35c04d88da8f87 0x1140884b1995a2 0x1f0c1598b31055a 0x2c644d6850f0f06)) (q (w 0xbcc5ed8ad10136 0x100c11183bf0a3a 0x7d2022c22f1682 0x100c13481b315ba) (w 0xab41598ade8223 0xefe4be8ab88447 0x147655c88390f62 0x1efc3d8842d0f5d)))) (q (q (q (w 0x14742138421077e 0x291c1598b2f1472 0xefe23e83e5055a 0x1e2209acad10269) (w 0x4d43f787c3946e 0x2b4447d8a390a3a 0xf6c1df80f901e2 0x4d61f2809b017e)) (q (w 0x11f407c890f08b1 0x20e65ec87e4877f 0xcdc21386270a3a 0x291c15984590842) (w 0xffc1d483bf055a 0x4d406388ad07fa 0xc04d83e508fa 0x28e4022413591ca))) (q (q (w 0x266a022c11111ca 0x136459788191052 0xacc51c88e50446 0x264c3f54223855a) (w 0x8bc11143a995b2 0x88e20181110136 0x1a64521899309d9 0x175431187cf1032)) (q (w 0x45c2c6882111f2 0x35c07c80f111f6 0x26c24f8a390446 0x88e08888e50806) (w 0x84411181350a4d 0x100c133822d045e 0x2cd2022c0450222 0x26c4728a391032))))) (q (q (q (q (w 0x11608880450336 0x44607c80f111f5 0x4d60dc890f148d 0x12fa111c203135d) (w 0x20dc08d4267836a 0x100e5e4886e877f 0x11663bb852f1015 0x2eba25fc42d130d)) (q (w 0x240c576431b8636 0x2941eb451d831e 0xa9c43f47cf87d6 0x236c4338330854f) (w 0x219e022826e906f 0x1cc437a851d04e1 0x27bc49b81d1045e 0x2412398c91d011e))) (q (q (w 0x2e92456c02f005a 0x11ec58d490f804e 0x7441448aee923b 0x24dc4f7890312fb) (w 0x17544108c1101ae 0x247442a88e510ba 0x30c35d87ad0256 0x2b3413989050176)) (q (w 0x264e3c187bb121e 0x41c4f282d10dbd 0x2bbc1ee87bf150a 0xa1c292828b0f62) (w 0x2b3413988ad0006 0x24744c981770f06 0x1cc40ab4107959a 0xa1c2918ab508d2)))) (q (q (q (w 0x1ed4083822f1266 0x74422e43dd831e 0x2f44472446997fa 0x20842ea8b0b05ba) (w 0x2fdc36f8125022e 0x8bc5fe82b101ae 0x16a2398c09b0f06 0x10d44728203179a)) (q (w 0x41c15987310336 0x9b40b487830f76 0x1c222d4c22f07ba 0x16a4464c8c908ba) (w 0x41c11783dd04da 0x9344be873087bb 0x24144df88c90566 0x41c11787bb07ba))) (q (q (w 0x1474325859c820f 0x63c117893703a2 0x208408c418f849a 0x2b2422e814c87bb) (w 0x9c40c789ee8a3b 0x241a0c7c22f04da 0x2b922cec28b12b6 0x27344e445a98546)) (q (w 0x1cc650e885c8c97 0x9aa464c063140d 0x192c17a486790ce 0x5dc14488668c97) (w 0x190c1cf80c69267 0x3e432140c7965e 0x135626a851c92fb 0x43a219c433165d)))))) (q (q (q (q (q (w 0x108c086844507fe 0x2432182d3018e 0x9444a6802103a2 0x14423d811302be) (w 0xa8c4df84330366 0x2cbc1368acd09aa 0x844be89368043 0x2cbc4df826d0866)) (q (w 0x31e144872a8043 0x82087c48d1375 0x280a010cb2f123a 0x845c141d188f6) (w 0x9461018b888043 0x1fba151cb4f0fa5 0x14763cb84338266 0x247628e852b17c1))) (q (q (w 0x18b6316852b1139 0x2802142c285129d 0x14dc553494f800a 0xa9e29782a692fb) (w 0xf0a446c1311119 0x5144e143c385de 0x26ee0048bfe9327 0x1d8a2f0c2e50bc1)) (q (w 0xb941c9476395a2 0x216e321885a8727 0x7c24e1c53b1541 0xbc443549ef836a) (w 0x21ae0048a6a85e3 0x1672339c0c10ce5 0x2fc5a1459d8176 0x15410087389403)))) (q (q (q (w 0x28760e880428e73 0xf6251bc3fb157d 0x2cfc3af4a6b9536 0x2a9e197881a9543) (w 0x2a84295891d0b75 0x184453545bb8042 0x2ad603188e494d7 0x2ae62c080630f7d)) (q (w 0xe1c53588510b75 0x2044058847b0a1a 0x16ee0108aa1165e 0x29ae18080571565) (w 0x14341c387b90d46 0x2474597847b100a 0x8455085bb0a56 0x16ee3218b2f143a))) (q (q (w 0x262424c0f91091 0x2d2c08d491d8212 0x42608480d0943b 0x209a15fc2bf13f5) (w 0x2392010c021045e 0xc94305417582ea 0x209e02b869c864b 0x1f34403852f1845)) (q (w 0x202a4fdc77b102a 0x1f4256cc6eb054e 0x2b6461186e1054e 0x2e7457b8bbe854f) (w 0x14bc3b84ad9908a 0x28cc5924add8fde 0x213256fc81f092e 0x2f1c3b84aef87d6))))) (q (q (q (q (w 0xaec5f7867e9633 0x2c6e29687648cff 0x2c7e35f80a10ea9 0x2cd63c3852d0f2d) (w 0x8ce1d182330a19 0x7d21d1cbc90231 0x14c51888e5035a 0x2a0e54187e0967f)) (q (w 0x1ec43f488950cd5 0xdf42b6466b8fa6 0x8ec1104b418262 0x1d945ac868e9687) (w 0x100a5a5c7510eaa 0x2e9c08c44038a76 0x1a4c22d8766969f 0x1e1a22dc7870f06))) (q (q (w 0x220460b4b518b82 0xb7434585db0a7e 0x1efa5aac20b1052 0x18c3dd4b59885a) (w 0x24e05c809296cb 0x23a436c82c90efd 0x5b458d890091d3 0x2d643d749019726)) (q (w 0x2e2618083d296b3 0x13121adc2bb06b5 0x1eea087c4bd021e 0x2c43ae4405880a) (w 0x2e661bd877a972f 0x1d92229c0a508a5 0x2e7659983b7876e 0x19a25d2c52f0f2d)))) (q (q (q (w 0x11aa334c4591466 0x24aa235c46d10ca 0x10642834865873e 0x26c06986bc8833) (w 0x47e08f8b02974f 0xf6404d826d174e 0x2c0e21383870a0a 0x2e9e367852f0d69)) (q (w 0x1f3c4a0813d0e99 0x35404180969753 0x2e02041cba9174e 0x34c08580bb17ba) (w 0x11ac3c1409781aa 0x2e9c4a0813d07d6 0x47c04186f5012e 0x188c3078b030a16))) (q (q (w 0x11cc24b8adf0c7a 0x109c124844f0832 0xca424f82ef05da 0x2e0c51984590656) (w 0x225c5c78b090086 0x22e405183d68107 0x14bc3b940978c46 0x147c041410b9002)) (q (w 0x11cc24b84588107 0x2c6409e8ba4823f 0xdec3c14329974e 0xfdc1fc432b8f26) (w 0x2e3c17b8a330086 0xd244d34419912e 0x7d434081f08a3f 0x1a060298bd711ca))))))) (q (q (q (q (q (q (w 0x11ba37acbd50ed5 0xdbc46b86230266 0x20543cb89a786f6 0x269c3b34adf95ba) (w 0x2b7456f852f0ef6 0xb742a084ea934f 0x2704239849d131a 0x207c47c881b065e)) (q (w 0x188c31485dd11ae 0xdec0998a430c5e 0x109c3bf877b0ece 0x96c08b45419706) (w 0x10944c680d705be 0x270423984ff093a 0x235c40f881b065e 0x18bc31185dd10a2))) (q (q (w 0x20543cb81331486 0x225c21385410a5e 0x2b744d384591706 0x10642138b8f0a4e) (w 0x27ea4c6c6f50106 0x10c052845306f6 0xffc1fb8ba715ba 0x1064213898d07ca)) (q (w 0x25c02144538dea 0xffc1fb846b174e 0xa7c24e409787ca 0xcbc4e084730a02) (w 0x188c46b881f1036 0x1e5c1bd813308de 0x2e3c2a0852f102a 0x269c22c8b83084e)))) (q (q (q (w 0x109c56e80970a4e 0xedc37a80830832 0x28cc021408388a6 0xa7e1fd83de812f) (w 0x22141ffc20b0d51 0x200c22286f30f2e 0x20c44b84270a5e 0x1bd456e8b6d06f6)) (q (w 0x114e030811a8833 0x1d9c4748b550d21 0x1bd456e8b6d06f6 0x4dc348446b8efe) (w 0x1dd422286d908d6 0x20c44b8add0832 0x17743368796826f 0x9cc2978a430c5e))) (q (q (w 0x106409c87968833 0x1bcc56e81370dea 0x2db444b8427088a 0x2b7209cc52f1006) (w 0xffc16f441997d2 0x18bc2ee82730a5e 0x2db420c87971486 0x20c2138add0a5e)) (q (w 0x10a041c6f50272 0x225c17b8a3307f2 0x17744ae87668273 0xefc4a043ff8c5e) (w 0x28721dfc04315fa 0x267437a889b15c2 0x2e3c44b839f0802 0xe7c495809b07ee))))) (q (q (q (q (w 0x2db42138b8f077e 0x11142238add170a 0x2e9c44b80830eea 0x1d40758456877f) (w 0x26c1bd805d00c2 0x24ac4ce86f50dfe 0x2e3c1fb839f0a3e 0x2db42008b83084e)) (q (w 0x2b745c287690dfa 0x1dd4222844701fe 0x4a20cc8970106 0x21442bf894b0072) (w 0x1db44a0862f0bba 0xefc20c804315fa 0x1da437e810b174e 0x1d9c56e8b8504e6))) (q (q (w 0xefe0418427026e 0xb14104807f0ac1 0x171416d82df04be 0x290c3b5425f8bba) (w 0x214412f8116888b 0x10c05884450c5e 0x42c5c784ef0832 0x2e14139877f0dfa)) (q (w 0x109c5b6876715ba 0x6fc14583b70106 0xefc146828f14a2 0x26c432425f826e) (w 0x10662f6811b0086 0x106441086230889 0xefc14583b704be 0x225c2138b8f088e)))) (q (q (q (w 0x4dc5c2877516da 0x111212fc08315ba 0x2e1412f86d907fe 0x109c56e813704e6) (w 0x20e041877f16da 0x5940af816314a1 0x1aa42978690826f 0x22e451983d284bf)) (q (w 0x28e41bd88330c46 0xe1c02186f516da 0x225c1a18083083a 0xdec5b643bf9706) (w 0xf941df8adc87a7 0xefe09b895b07f6 0xffe2ff89591711 0x10665d383d30e35))) (q (q (w 0xefc5198add0dea 0x10c5f28b2c877f 0x225c0418b8f077e 0x14321dfc1371706) (w 0x10844fb808702a2 0xe7c4ce834907be 0x2e744724445965a 0x249c29181f504d6)) (q (w 0xcb41b9836b0bfa 0x11cc19784450086 0x941df81390976 0x544015801f005a) (w 0x4dc1a182f50692 0x2e3c22c850b0a32 0x225c5c186f50106 0x2b7444485fe803f)))))) (q (q (q (q (q (w 0x7c24f811f0c7a 0xcbc222804316da 0x4e422c80830dea 0x225c5c18b8f077e) (w 0xd448e80d2803f 0x1f3c5d38907006b 0xedc2ff85fd1166 0x10c291826d15ba)) (q (w 0x108437a832f088a 0x11641a481510106 0xbd428d83bf0272 0xd0c5c7850b0a32) (w 0x7c09b88971706 0xca4577401f96da 0xa2c1bd8329974e 0x149c32b8b6d15ba))) (q (q (w 0x20c1df84450086 0x2e0c37a832f171e 0x206c56e432d912e 0xdce37a832f16da) (w 0x127c08f863d1112 0x4e400f8501065a 0xca200fc3bf171e 0xca656e86f5065e)) (q (w 0x167405d828b0069 0x2b741e98328806b 0x20c1df84450086 0x225c5c186f5171e) (w 0xefc22280968653 0x2e3c04188971706 0xd4194c329012f 0x27e417a851b029e)))) (q (q (q (w 0x7c4c185070a1a 0xd0c5c783bf026e 0x20c2108b830692 0x199c56e401f912e) (w 0x35c2228043174e 0x2e0c04184210272 0xd65c783bf112e 0x7c01a828b109d)) (q (w 0x28e450e4035971e 0xcbc3408b6d15ba 0x10c1db80b10dea 0x225c5c183bf088a) (w 0x12ec01a8b8f0106 0x108400f800517a6 0x225c5c18b8f0106 0x126c24f832c803f))) (q (q (w 0x9b422c81690a06 0x2c41db828b04de 0x22cc49383d90136 0x111402183730bfa) (w 0xe941c38083077e 0x2e0c5c7801f012e 0x10a00fc329112e 0x1bd404184450832)) (q (w 0x225c5c1809715ba 0x1bca01acb8f077e 0x294209cc6d90a5e 0x2c4601415982b2) (w 0x146c293432997ae 0xefc5c78a510952 0x97e02b825e865b 0x300c04d810901a5))))) (q (q (q (q (w 0xcb401980fb04be 0x74c49a8c0505da 0x11140218137097a 0xd45c78b83077e) (w 0x108c06b8997012e 0x20c00f841d070e 0xdba019c6f5112e 0xdec08f8053079a)) (q (w 0x149c56e849f032e 0x56c14781bb16da 0x34e04b8035077e 0x222447982e31035) (w 0xc4431e835507ce 0x2db41bd811f0cd2 0x149c56e849f0952 0x10c200810b170e))) (q (q (w 0x25c5c183bf088a 0x13fc23986f5070e 0x225c041801f083a 0xca447240fb971e) (w 0xa2c60283b7035e 0xcc27f80d301f6 0xefc2228043026e 0x25c01a8b8f1706)) (q (w 0x10741c3842301ae 0x1bd444b8083003e 0xd4c17188f28067 0x2c41ec40d386d6) (w 0xefc22280430c1e 0x10741c380971706 0x225c5c78083003e 0x42601a828b076e)))) (q (q (q (w 0x2ccc47281d7127d 0x29441db81090c7a 0x10c07d828d0516 0xd45c183bf088a) (w 0x116437a89970846 0x225c041801f08e6 0xdec5d04109971e 0x149c56e849f0982)) (q (w 0x13fc084828f16da 0xefc5c18b8f08e6 0x7c20e8097006a 0x116437a88970106) (w 0x7c5c18033098a 0x5540ab81588067 0x7c44b89970066 0x3ec26240338106))) (q (q (w 0x13401a8b83051a 0x225c04184230066 0x13145c14109803e 0x20c2118033009a) (w 0x7ba085c897003e 0x5f419488e503ae 0x42c07d828b076e 0x10c09b81090016)) (q (w 0x2e3c5c183bf088a 0xe1c06b8097006a 0x11c0268003083a 0x225c04184230066) (w 0x9ac064400b803e 0x141429381930332 0x264262828f09fe 0x29c4026800b02ba)))))))) (q (q (q (q (q (q (q (w 0x265c1ce80330006 0xefc2228423083a 0x2e3c04188971706 0x1f9a005c035003e) (w 0x246c414401f8492 0x20cc1bc84928067 0x72c2af403588da 0xb6c0c2855312ee)) (q (w 0xc74249404d85ba 0x290c60d85450107 0x1754101837b0036 0xaec58585db1102) (w 0xfc0e089928037 0x41204bc29b0532 0x221c1b840c98632 0xcd41b640fb8aae))) (q (q (w 0x1d44300868e820b 0x217c058858f0213 0x65c472410b91b6 0x1a940978a06823f) (w 0x1c843fc87a71032 0x80c27541558f26 0x7600e849682b3 0x11ba0c9cb2f1089)) (q (w 0x23e444084eb0a7e 0xb7c4d785d90bb6 0x11bc064846c832f 0x175431182dd05b6) (w 0xae42c488210b06 0x20d41f48b5a8333 0x248c03741af88de 0x74e0028a648377)))) (q (q (q (w 0x1262055c0ab06ed 0x13b20f7c18b0306 0x1ce18e831f00e6 0x220460b810100e1) (w 0x1dda038c3850aee 0x1d7a080c77908ea 0x109c60b424994d2 0x29042c6425f9102)) (q (w 0xa3653d837d00ae 0x1c0a176c1a310ad 0x3ea18fc0b9017a 0x16940d5432994b6) (w 0xa3448781e8865b 0x1e0c349813108b6 0x7a63c787850f12 0x1d9c4cc8505047d))) (q (q (w 0x1e0c32780d701d2 0x2a3c3c380030d26 0x7a401283e107ca 0x1a603480290f12) (w 0x2b541f283f90f09 0x4642c68887169e 0xd561cf8a8e83d3 0x14c0f4c32b03d1)) (q (w 0xa403487830f1e 0xd0445f8b8886e7 0x155a1bbc5f7118a 0x2b541dfc8870016) (w 0x25c4072837706ea 0x2acc3a689050ece 0xdde38087810f16 0xa361e7828d0d25))))) (q (q (q (q (w 0x1a4c1be88d915a9 0x14c1b98377051a 0x100401280110956 0x251c3c1878f0f0a) (w 0x1e24013806906aa 0x3bc38140699472 0x21d411f428d808e 0x1a4023806686e7)) (q (w 0x1e2406e81e880cf 0xcac56a41e98f06 0x1e24029858d110e 0x1d3404d818e86ef) (w 0x1d9c1bb85ed0236 0x28e403381e906ef 0xc3c3c180530db6 0xdda033c3cb00d2))) (q (q (w 0x2a0f4c78300a6 0x19c14681e90522 0xd44326406780d2 0x2bc08c8ad50082) (w 0x173c42888890152 0x19c194859b10be 0x1c043c084ab00a6 0x28e43c183cb0802)) (q (w 0x2c042e740678f1e 0x248c04d804b063e 0x1e143c68053160e 0x21c51041e980ce) (w 0x7a4146c0470e06 0x19c3c2839f00d2 0xe7c034828c83d3 0x2a146c0670f0a)))) (q (q (q (w 0x248c025806d06e6 0x19c3c281e9051a 0x4bc352406780d2 0x1b6074841680d3) (w 0x15450341e9871e 0x23c44f9428d8402 0x1baa187c7eb0fd2 0x1f1218fc80b0592)) (q (w 0x12043ea87fd155e 0x2b42194cad1090e 0xe145aa40218042 0xf36146859a86ef) (w 0x1dc43f589750fdd 0xf4e0028a72879f 0xe9c047808b031d 0x1b3a20cc22f129a))) (q (q (w 0x2ac222cc6bf0a5a 0xacc47488e503ee 0x116e16d8b6705be 0x239403182031261) (w 0x1b7436886e702f2 0x14cc1dd804288d7 0x188407c81110dc6 0x1b6c37786df08d6)) (q (w 0x14a451c804510ce 0x35c379822f0de2 0x26dc2ad85b48777 0xddc344446b8406) (w 0x23940bc82ab0566 0x1bc451c852908d6 0x1b94117822d0776 0x219c0b486db0de6)))))) (q (q (q (q (q (w 0x6cc4d242ab8dde 0xaac58a82b102ba 0x115c1bd86de8777 0xeec06b8a390222) (w 0x9b404d86ef0dca 0x14a459243bb8556 0x11b42c386230de2 0x2a2451c8bbf05a6)) (q (w 0x2f04234845d010e 0xeec310886d11ee 0x219c155826d0056 0x1da155c6f30dca) (w 0xeee4a2856d09c6 0x1b6c37986ef0dca 0x28e415581390db2 0x11764da85911512))) (q (q (w 0x23940bc8a9f16a5 0x28e416e8b0b03ee 0x84414d85c90baa 0x23a4377826d04de) (w 0xaac09c86d90db6 0x2392234c0d708ba 0xb7458581f7153e 0x1bbc31088ff08d7)) (q (w 0x117415586db11d2 0x28e4234809b01ae 0x108a234c2ab1522 0x1b8c2ed834904be) (w 0x15ac4e189d10dda 0x1bbc3448a990416 0xaac36c88e90de6 0x1b9436d84691472)))) (q (q (q (w 0x8445df82a684bf 0x9ac04d80bb0186 0x6c472817904de 0x28e412f86210dbe) (w 0xaac36c813908ba 0x1b9436e86d10dce 0x6e36d86f30dde 0x97e36d89450de5)) (q (w 0x1a22153ca430dbd 0x1bbc12f82ab8416 0x239212fca390db6 0x274c4ca819b103a) (w 0xb7449282b30dda 0x18a42ee85b111f2 0x1b9454c86f30c5e 0x1b6c37786890416))) (q (q (w 0x2140678bbe88bb 0x2a241f28b7d0116 0x11bc4198427085e 0x1b940a08a9908ba) (w 0x21612f86d91472 0x1bcc3728a990b81 0x28e404280f70dc6 0x1d4a042c25f0db2)) (q (w 0xcec21b8383058a 0x14a441d884510f2 0x21c4371839f0de2 0xfec355827b027a) (w 0x1b7436886e707ca 0x1b6c37986ef0dca 0x2392045c01b0dae 0x65c0fb820314de))))) (q (q (q (q (w 0x28e405e86ab04f6 0x1b6c37986ef07c2 0x188454c801b0dae 0x287a067c6e5010a) (w 0xf0404c815d04a6 0x9ec09e81968283 0x29e40a080d10d56 0xbc01683090046)) (q (w 0x1b6c37986ef019e 0x22c5de801b0dae 0x1b9404286211532 0x28e453586888117) (w 0x1b841c3801b0dae 0x22e37586df0116 0x33e3758ad50dbd 0x5060298a8f0dc2))) (q (q (w 0xb7c130816914f1 0x1aac370827b014a 0x1b5c37783fd07e6 0x29636d8a390036) (w 0xffc47286d3089d 0x244447242539666 0xfec439809b0d56 0x1bac129804307c6)) (q (w 0x141c28584730422 0x14ac37186f10dda 0x1b7c4ef88710a52 0x22e440f8141014a) (w 0x188c2ee85c511ae 0xf9429088330c5e 0x1b6436b86f30dde 0x188451c801b04be)))) (q (q (q (w 0x22c37286db010a 0x113c3698ab4814b 0x2b542ff832f083a 0x14b437186ef0dca) (w 0x1bac379852b0dda 0x94e4af8a888283 0x1b5c42f856d0b1e 0x22c3728a390036)) (q (w 0x267c29f85b68783 0x182c3758a790602 0x260c2938473093e 0x1b6c51c82ef0a32) (w 0xf0429486f10dca 0x18844ce86e10dde 0xff6379808b010a 0x2144311825308dd))) (q (q (w 0x504129c60311ae 0x6c36b83c107fa 0x1b9451c825f0db2 0x1884052899d0dc2) (w 0x1b920a0c08b010a 0x14ac42f425384a6 0x5060a086de87ff 0x94c0a08053019d)) (q (w 0x1b5c052899d0dc2 0x2143108a390036 0x17c443140a58116 0xff437080990782) (w 0xb4045899d01a2 0x65c13d86ab0046 0x294014802f14f2 0x21437786211472))))))) (q (q (q (q (q (q (w 0x1bcc372825f0db2 0x8e36d801b0dae 0x8c19183fb0615 0x29e40cb827b0d56) (w 0x28e40528029005e 0x1b9404286ef0c42 0x1b6c00d86d70de6 0x6e3728a990dbe)) (q (w 0x19c436c897911a9 0x14ac36d8b2500ee 0x8e37986ef0992 0x14b409c84d90dc5) (w 0xe7c544402d8de6 0xb43764085885e 0x15b2016c6f30a56 0xd24371408b9472))) (q (q (w 0x8c2b686ed0a5a 0x1bbc36f837b0de6 0x28e4028804f0dca 0x80c51e40238036) (w 0x1bb4248809983ee 0x12c011842f0692 0x6c36d86f300a2 0x1b9437786df06f6)) (q (w 0x28e4474846a8047 0x109c217842301f2 0x166c2ee86db0dca 0x1bbc00d8023005a) (w 0x1b7c1bd802d0116 0x6e37786e50036 0x1bbc011c2ab05bd 0xb600d82730db6)))) (q (q (q (w 0xb42ed8881054d 0xb637786e51472 0x175441086010dbd 0x28e4344820b05be) (w 0x109c217842301ae 0x1b6c37786e5005a 0x1a22016c01b04e6 0xcbc37786df0e0a)) (q (w 0x2cfc3a2404b805a 0x116c2ea86df11ae 0x1b9414482650dd2 0xcbc13986db0dde) (w 0x35c4818b15005a 0xb600d8a390096 0x8dc54c808508dd 0x22044d18043145e))) (q (q (w 0x1b942ea85db114e 0x2c54108852504e6 0x28e402580d71206 0x8c01686d70036) (w 0x9cc36d86ef1472 0x4e419d40238036 0x6c139802311d2 0x23a200dca390db6)) (q (w 0x20fa011c2b3055a 0xb617783f30736 0x12e31188d706d5 0x5140a4897d0e39) (w 0x2163a0846e80a3 0x22e2f2866509a5 0x16ba052c97f0a8d 0x81440e887700e2))))) (q (q (q (q (w 0x48c604407180aa 0x346050884a819f 0x211421483790bd5 0x220459d8adb1076) (w 0x1f420b412390be 0x217c30d80e311b6 0x109c418836c8273 0x5062128421065e)) (q (w 0xcbc3118c0f0839 0x35c08c88531042 0x10e429e41978282 0x12ac3fe87a9087e) (w 0x94e5688401165e 0x1ea43928b2f0799 0x1e545dc87470ffa 0x714038425f8d4e))) (q (q (w 0x14fc1ae82d90c0a 0x305c0ac80730766 0x1541008385089a 0xf34317865b1026) (w 0x1ff43d48725051a 0x1e545dc87ed0e8e 0x97c20084ab0d4e 0x1c456883cc80e3)) (q (w 0x1ff43d487250d4e 0x1c63ca8bb90e8e 0x2bdc19d85850191 0x1ce21f885f1312) (w 0x3263288bb309d5 0x2152022c0450561 0x2bda012c02b004a 0xa2c136402b86f6)))) (q (q (q (w 0xe4405483028403 0x9961e8836e84bf 0x188c16e80c908dd 0xdec13240c98baa) (w 0x10b440b426593be 0x2b6a146cbb90ada 0x90419d42a796ae 0xaae2f28723131e)) (q (w 0x211418e84930f2a 0x12e40c487a90ada 0x205c5928651124a 0x1c943fe8bb9101e) (w 0x54c15e877c85b3 0x153c15981c70ba2 0x1ff4392818909c2 0x20a43ca41c780e2))) (q (q (w 0x19445dc84eb0a96 0x1e5215ec817164a 0x152430e824105b6 0x19c42ea82bd038e) (w 0xb6442283b3164a 0x15b43d48b210876 0x71e40b87fd1772 0x11f40da8ae5148d)) (q (w 0xcec11d81a90efa 0x172c5dc81db0f2a 0x6a603884ab1196 0x159c0c084991011) (w 0x13b42a581cb0352 0x169423b81c709ce 0x1c9459084930c66 0x228449387fd0f52)))))) (q (q (q (q (q (w 0x2ee42b68b250ca2 0xb64255828d0fbe 0x23ac3de4181902e 0x6a42f241c78bee) (w 0x72c3ca81c70b4e 0xc7427384ed0a96 0x205c21d8181062a 0x2c9432887fd0e4a)) (q (w 0x15b44228557110e 0x1f7c16c84ab1772 0x27a20c0c813051a 0x1e5441488170a96) (w 0x2ee42b6818103ee 0x6065d68b250ca2 0x13642f741a98016 0x1ef41bd81410122))) (q (q (w 0x14c0f6823f004e 0x6a44f781b515ca 0x6045978ad11772 0x83a0d4c81300e2) (w 0x23420e3c1d502ba 0x32426388d7095e 0x6343ca80530d16 0x2ee403881c70ffe)) (q (w 0xacc0fb8181165e 0x204c0d48bad03aa 0xc5412940c98f7a 0x223431c864f087a) (w 0x1bc406b82911772 0x2cbc064899501ea 0x2eb40c08ad100e2 0x60400587bd0d4e)))) (q (q (q (w 0xcec14988b080e3 0x1c43f640c991b6 0x4a60948a7a80e3 0x60606180c10e05) (w 0x66c2118b470559 0x132430a84b3065e 0x71e60e8a628353 0x72e105812f1289)) (q (w 0x83e02b893914f5 0x1c3203fc07f09f9 0x1c2129c4290856 0x1144038428d9406) (w 0xb6655d868e857b 0x5ac586818503c9 0x1634451858b0ad2 0xbbe286807082d7))) (q (q (w 0xbba14cc2130531 0xc0e1c3847309ea 0x2cba185c05706fd 0x2400285bb10ea) (w 0x74e0e980708647 0x1e4c11a83bd1051 0x19c4278435d8ef6 0x14bc59283310896)) (q (w 0xe4611f88e486ff 0x1b3a1cdc0630745 0x1ee21d1c6c90a56 0x20121e0c7bf0a56) (w 0xc0454d83f38a56 0xbe43ee43fd8782 0x15e217cc80d102a 0x105e0a281470286))))) (q (q (q (q (w 0x10be07482bb0535 0x25a12fc0e304bd 0x10e60c2821904ea 0x10f61be8a8114f5) (w 0x166350805915e1 0x1c2226c52d0f7d 0x13bc11c439f873e 0x89e11380708473)) (q (w 0x1c2228c50700e1 0x21d4038445b8a16 0x11a6282807088bb 0xeaa11bc4ef046d) (w 0xe7403843ab89de 0xe961d28070873b 0x1c2235c50300e1 0x8c4038422f845e))) (q (q (w 0x126649180708463 0x1c223ec4ef08f9 0x241403844a9929a 0xfe61fc8070895f) (w 0x1c2089c11300e1 0x282403844c18e7a 0x134e5028070898b 0x1c2123c4ef048d)) (q (w 0x13bc505422b8456 0x13c64e7807089c7 0x1c227acabf00e1 0x2b3403844ff957a) (w 0x140e4b780708a03 0x1c2282cac900e1 0x2ba40384507937e 0x143643980708a17)))) (q (q (q (w 0x1c228cc9e500e1 0x2aac038451b960e 0x148e27789dc8a43 0x1c2292c5bd00e1) (w 0x13bc5c743a7874e 0x14fe4f380708a7b 0x136a2a0c86b00e1 0x2f4c03844db89de)) (q (w 0x1be03780708a8b 0x1c22a3c74900e1 0x24dc0384549965a 0x158627786608ab7) (w 0x2802125c4ef0495 0x10d4038456b89de 0x15de2778762886b 0x2a72083c10700e1))) (q (q (w 0x1a14038457989de 0x63e0c780708aff 0x26aa26ac4d500e1 0x744038458389de) (w 0x16162778ad083a3 0x1c22c3c4ef165d 0x13bc366459d946e 0x16de48780708b4f)) (q (w 0x1c22dec7c700e1 0x260c03845c9915a 0x111622280708ba3 0x64a0ddc1bb00e1) (w 0x147c038419389de 0x8ce11980708a3f 0x1c22ecc67f00e1 0x13bc194406780ce))))))))) (q (q (q (q (q (q (q (q (w 0xf4e27783d28653 0x1c21b9c37300e1 0x24f403845db8cc6 0x13be2778c148bdf) (w 0x1c2016c02d00e1 0xd5403844198832 0x8d611a877a80e3 0xaa21aac3cf0f11)) (q (w 0x11d44be43cf88d2 0x17de1cf834c8be3 0xcf2305c27b0675 0x1ee419ec55708ea) (w 0x24342a746218f6e 0x476457811c8c67 0xc6e275831b09d1 0x1e3c3c88b7f0e99))) (q (q (w 0x18f61bd884c8c73 0x1dec3b889df0ed5 0x1d844ef87508c9b 0x195e3ad89cc8c9f) (w 0x1d5a330c9df0ec1 0x26e2331c68f0262 0xaec19d466788fa 0x1d2c3318765076e)) (q (w 0x19b61a18ac28cd3 0x22f20c5c18b16d5 0x22428d405580aa 0x1316262828d0a8a) (w 0x15161cf89490cad 0x11ba32bc37b0ec1 0x1d5c33186570096 0x15141fc82f70ea2)))) (q (q (q (w 0x108424c8427065e 0x28444e2404b873e 0x108436b80d70eca 0xf8c04d866314fa) (w 0xfe43ab83e5073e 0x4222a2c75b098a 0x11b431188210cc6 0x3e427884f507ca)) (q (w 0x1314331804b01ae 0x12e3ab84270eb6 0x1d443ab86571099 0xbdc27884f507ca) (w 0x10842a2832f01f2 0x198c262804b0a92 0x11ea025c39f0eb6 0x27342a4804b0686))) (q (q (w 0x17ba084c4f50eb6 0x1bec04383e313fa 0x1524210804f0212 0xb645f5404f873e) (w 0x27b43a8866305ee 0x189c0dd80d708ae 0x1d5c1bd8427073e 0xf943a8875b009e)) (q (w 0x4263b083f70cc6 0x20843118b6f0ead 0x147c3a586d710fe 0x198c04386fb158a) (w 0x26c27a804f084e 0xe7c08487510bde 0x1742b28ada8377 0xdc4236837500c2))))) (q (q (q (q (w 0x2084443862306d6 0xfb426b42d98b1a 0x19c4237846d1486 0x206c3b043ed8c46) (w 0x1d941db83ed11ae 0xb64425872d06e6 0x198c3a786f90eb2 0x26c17b804f084e)) (q (w 0xc3418887510956 0x1acc03a832f07f2 0x143c02581510172 0x12641a489f708b6) (w 0x42427a85ef0376 0x12c23d8757073e 0xf94331864e8097 0xee44a9404f8eae))) (q (q (w 0x14a43b241098716 0x19843ab404f809e 0x1ec20ddc6630ea2 0x1a1c34e42d9950a) (w 0xede04d8b608717 0xcf21fbcbe311a9 0x17fc3da44d78992 0x20da278c10f065e)) (q (w 0x18c445454584e6 0x23941bd87f30406 0x99c3da85b90eb6 0x2edc09b84ff0a06) (w 0x295c246848f0912 0x1f940b1816502be 0x14b440141378ff6 0x200a09bc1370fae)))) (q (q (q (w 0x4de09b87f70a56 0x1ed21e9c0c307a5 0x140e3f288391486 0x1f9421688390775) (w 0x1dd452b872b026e 0x1fec0b2815f02c6 0x1b1413d875a8c4f 0xf6c1fd823904da)) (q (w 0x9cc21085270742 0x20e41dd868d084e 0x1f9452b848b091e 0x58c0af872b026e) (w 0x1dd447a85d502ca 0xa0433742398ff6 0x1b143fb813d12c6 0x8740cd8aad1546))) (q (q (w 0x164c3ad8211042a 0x8e406b85bf0662 0x1e8438b847f0912 0x1cac15d81370fca) (w 0x58c0b2815f14ae 0x1f5c3ba88f50baa 0x25cc249421d8c4e 0x1c5c23f84c90556)) (q (w 0x82409b87e50f42 0x58c0b2815f14ae 0x13c43fb42398ff6 0x12241dd89d10472) (w 0x22243ba87e514ae 0x1cac09b87fb10be 0x8e60b2816302be 0x16e411c813f001d)))))) (q (q (q (q (q (w 0x23d42ea8651043a 0x295c3f287f30eea 0x3e0b2816302be 0x16e43f988390471) (w 0x175432887d709fe 0x12241fb8b25085a 0x1fec09b87e5091e 0x57c52b872b0576)) (q (w 0x3c3ba816302ca 0x8442fc865c827f 0x3c09f87f70b7a 0x57c52b872b0912) (w 0x3e3ba816302ca 0x262c10482ab0105 0x11fc59189df1486 0x57c52b87a10e2e))) (q (q (w 0x19443f2816302ca 0x1ed409b87fb164a 0x1f9454688811072 0x123424482670fee) (w 0x3e4018137001e 0x1fec59286230a05 0xe0c0c54083826e 0x11fc2a5815909d2)) (q (w 0x80c3f287a10e2e 0x57c52b8223136e 0x194441c816302ca 0x1fec00788e5164a) (w 0x3e4018083026e 0x1d9a02ac20500a9 0x217a041c77b0446 0x9cc13541379826)))) (q (q (q (w 0x1be1d5806e827f 0x56600789cd14d9 0x1be179844700dd 0xfd20afc00f05e9) (w 0x3c4b44163801e 0x1e007800682cb 0x256a0c5c00f1399 0x3c0bd4205801e)) (q (w 0x8760078ace82f7 0x146a11cc00f1255 0x3c5764267801e 0xbce007846684d7) (w 0x2a9217ac00f1809 0x3c56343ab801e 0x73e00781ce87b7 0x192a1fac00f0f81))) (q (q (w 0x3c2624467801e 0x20443d8396801f 0xc046118137075a 0x173c46d803900c2) (w 0x20a41dc84ac8103 0xe5e4c783f70676 0x584143821d10cd 0x11fe12d89ae8773)) (q (w 0x14ec17282e300d9 0x122649388a080db 0x122e17382e110b1 0x4be3c0812f0d29) (w 0x294a246c1c31121 0x1e8a247c2e305c2 0x122e2fe89270916 0x1ccc245848f0f31))))) (q (q (q (q (w 0x221c40d879e8917 0xb8c1708557091f 0x12b600587a70f32 0x14c26f88550581) (w 0x12741b8836b02d2 0x249c4438649092e 0xb8c17088a10aae 0x1e9c3d1848b05ce)) (q (w 0x161a160c4ad0f32 0xd3a262c47d1656 0x1e040978a1d04b6 0x1774245885500a6) (w 0x1e9c171881b0c06 0x1eaa097c16905c2 0x127409787a50a56 0x1e7c40d85fd124e))) (q (q (w 0xb9c17182e10582 0x12b43cc87a70f46 0x1ae404d8200825f 0x29d445983eb138e) (w 0xb8440d837b0bfa 0x4bc3a782e505c6 0x1d3c11787990f36 0x206a160c79f025e)) (q (w 0x1e6417182e1077e 0xb063d3879f0582 0x147c3b48b5d0db9 0x27fc2e9809b0bb6) (w 0x1d3c4a7839f0f3e 0x4f431e434f825e 0x13d42ce83e50d72 0x1e7c3c082e305c2)))) (q (q (q (w 0x1eaa09ec7a70582 0xb9c1a787a50c2a 0x191c30188510582 0xb8c3cf881b0bf6) (w 0x1e6409e82e10f4e 0x206c2968c1c827b 0xb84083879f0f56 0x1e9c09e879d05c6)) (q (w 0x1862160c12f0e9e 0xb8c170806d091e 0xb043b4813d0f3a 0x232a036c7a70f32) (w 0x1b417282e71452 0x8444938868827b 0x1da2160c13d1142 0x26bc149827310ce))) (q (q (w 0x1e7c3c081331052 0x249c24e8169027a 0xb9c097874f1142 0x1cca09ec7a305c2) (w 0x4f40fb81dd03e6 0x249c029849d02d2 0xb8445085cf11b6 0x1e7c3c0813305ce)) (q (w 0x174a09ec09b0f46 0x1ccc4ea80251376 0x16143cc876911be 0x26c09e85350b0e) (w 0x1e0409982e305c2 0x11f43cf812f0e9e 0x14a43d5413d80da 0x1e8c09e82c100da))))))) (q (q (q (q (q (q (w 0x4bc3a782e705c2 0xd0c0b2842080db 0xee4499826a825f 0x596227892c827b) (w 0xb0602e80e70231 0xb86036809d1581 0x236a114c2cf0451 0x1a171c6c10142)) (q (w 0x14b444e42e59266 0x3c407682911136 0x6c409e814c85cf 0x268459a434f8042) (w 0x12bc4728b910136 0x14040bb818d04e6 0xb4417380070b6e 0x841a78505059e))) (q (q (w 0x3c407a80ed0b0a 0x4fc04d81d8800f 0x1abc0a588cf0256 0x26c438183a7155a) (w 0x3c407a80ed01ae 0xb3c16882e5045e 0x462010c5050566 0x131400540f1905a)) (q (w 0x1fbc46385a6827f 0x169c45587968297 0x14a43b2889d017a 0x2e40a542cf860e) (w 0x16143df82cf16fa 0x2cac472816d060e 0x202c29e858708fa 0xf7a0a5c5290eca)))) (q (q (q (w 0x20f40f342cf87ca 0x66c3f784270aea 0xd0c511842305e6 0x18c1f0830902be) (w 0xb3c1cc830707ca 0x11f459588e502da 0x1d94405853d0b0e 0x22743df85850a52)) (q (w 0x16140a582cf0742 0x33c354414b8a52 0x2e2c0f240cf8de6 0x5b4067858d1146) (w 0x18c18385291016 0x2cac47285290f7e 0x35c29e858708fa 0x52c2c2853d01ea))) (q (q (w 0x11ba0a5c5290eca 0x3e42c142cf86ea 0x52c00481b905cf 0x52e29e85870b0a) (w 0x288c1568a250985 0xb921a7c1b90692 0x57c481834309b6 0x26741f08399148a)) (q (w 0xd3c44e80c31392 0x14f423e85290b0e 0x16141f2814b119a 0x9cc47380f0874f) (w 0xf844728a4500c6 0x227409280c3027e 0x35c00380f90de6 0x23343cb87bf074e))))) (q (q (q (q (w 0x14f42c283e50296 0x2d7c5b340f18a52 0x228c2ea879711ce 0x18c08c858d1042) (w 0x494061813f11ca 0x3dc07c86f3113a 0x14f42c280d7000e 0x1e29487bf0f2e)) (q (w 0x30c44e81b90089 0x2f0400385290b0e 0x532022c53d04e6 0x4960dc81b1043a) (w 0x1e5c01188e711a5 0x114137812502d2 0x161c29482731782 0xd3a09fc53d000e))) (q (q (w 0xf6c0bb889d08fa 0x1141378125027e 0x161c2c282731782 0x116003853d0a52) (w 0x1fbc16d888308d9 0x26a44d984270566 0xd0c233413f8f2e 0x4fc0ed8673113a)) (q (w 0x16142c380f1008a 0x119a0a5c53d0a52 0x76c339889d00de 0x14f40788045027e) (w 0x16141cc85290b0e 0xe641e1842080df 0x10940378422827f 0x1c2c2813f0296)))) (q (q (q (w 0xab459e852280df 0xc1a09fc53d0b0e 0x1143cb819b123e 0x52e29487bf00c6) (w 0x16940d58ae71215 0x212c03c80db0ac6 0x6fc2ea88210232 0xab401189f505b6)) (q (w 0x14c4008814b0562 0x1e5c29e87290a6a 0x1bc3798045000e 0x1b429487bf00c6) (w 0x8e339889c8023 0x6e41a4813f0561 0x161403780110046 0x76c003853d0b0e))) (q (q (w 0x10cc29487bf00c6 0x284a008c5290f2e 0x2654468842311fa 0x7b452e88428047) (w 0x227406181791802 0x2f2c4ca80230692 0x1c00888e5036a 0x14a429e85870b0a)) (q (w 0x4623e8b2a800f 0x4ac068882305ad 0x13bc11c8b7c8047 0xac44c885830112) (w 0x16141a180070a7a 0x11c418340458b0e 0x23943f7857500c6 0x14f44948a8f10aa)))))) (q (q (q (q (q (w 0x161c3df832f01e2 0x3dc20d889d0a52 0xd2429e804501ea 0x11629485870b0a) (w 0x11432a800705cd 0x1cd2037c5850a7a 0x1e5c031802315a6 0x169c3df802511ca)) (q (w 0x57c18482f107c2 0x1bc44e899d0732 0x161c29480070eca 0x161429e80450caa) (w 0x7dc57240238316 0x23e403184eb11ca 0x306c1bd8629169e 0x1efc06b87ef0aea))) (q (q (w 0xd8c183866d0846 0x148c263852901e2 0x161429e80450b0e 0x199c29e40238046) (w 0x218440540458b0e 0x1c3b28063019e 0x14f40da88e50336 0x3d429480230b0e)) (q (w 0x14f42c287bf01ae 0x1e2c284230a52 0xd8c2c3847d0979 0x2362003c045000e) (w 0x1fbc3068a970262 0x18c19780f10d52 0x14f401181b511ca 0x14a42c380070f7e)))) (q (q (q (w 0x1c245078ab4800f 0x6340be402380a6 0x26441d5404590aa 0x1be0da818d14be) (w 0x2d0a067c00513fd 0x17b41318b0d0072 0x1b442885c508f2 0x3c615d87ee81b7)) (q (w 0xacc3f785470f85 0x4c61c2838a8257 0x50c23f8759140d 0x166c4d6806303ca) (w 0x4fe03685571146 0x26bc02f81dd01b5 0x52e05885cf0b36 0x1c620a6c3b905c9))) (q (q (w 0x5de0a1814916e6 0x71a0bec5450675 0x1b42328253062a 0x6e60368726831b) (w 0x1ba0dfcaf3150d 0x17b423c805301ae 0x87646087ba83bb 0x17ca16bcc1d164d)) (q (w 0x1faa172c0f701f2 0xcea093c6ef024e 0x1eea173c793046a 0x175441086a51242) (w 0x1e4c13682730486 0x1dec046808701ae 0x23607786ef01ee 0x7040c28b771699))))) (q (q (q (q (w 0xb9c1ae858f042a 0x217c46d83310b26 0x1bbc3bd87f90e42 0x2d243c983bd046a) (w 0xa7c3e6423580da 0x484365812708f2 0x35c5a4885f0b1e 0x1bbc07b808f010e)) (q (w 0x23e046876101de 0x236a043c08703a5 0x21c3e680b10016 0x2343b080f701ae) (w 0x21e0778127011e 0xb7416d81850539 0x6f2046c5dd0ade 0x4b43f5408f801a))) (q (q (w 0x20541f687ea81df 0x12ac077800b164a 0x57c18887bb069a 0x1b2c22d850f078a) (w 0x2413380b90112 0x108421389490ff2 0x22603683a5010e 0x2c4352843d0f75)) (q (w 0x21c21084270fd6 0x1d8404487cd074a 0x2f8c2a84089830e 0x1e4c22d82bb0a1e) (w 0x2db440a83a50462 0x21c21084270ef6 0xac2044c3a50112 0x1422e82ef0976)))) (q (q (q (w 0x21c1d284250112 0x21c004834d0012 0xd9c4224089874a 0x173c44780ef947e) (w 0x4cc3e686cb0146 0xea456a412d8fd6 0x1eec403885f1112 0x2245a486a500ae)) (q (w 0x166a02bc7cd0f76 0x33c02b415582aa 0x244002800913ee 0x21c4a4823880af) (w 0x2400289f7122a 0x173a002c0570122 0x444728b650162 0xd3411687610112))) (q (q (w 0x143e6879300d2 0x21c004809100ae 0x23a002c089060e 0x8d2008c009045a) (w 0x66c5ca40579476 0x1eec04386730562 0x804365406983b6 0x1f34058845f0ec2)) (q (w 0x163c4d6809b00d2 0x1a60c387bb10be 0x1a4472823f0699 0x22418380870012) (w 0x1a618380888013 0x8fc4728b6502a9 0xf62047c08700d2 0x443b080b1080a)))))))) (q (q (q (q (q (q (w 0xe843e68387011e 0x1a442f860f0012 0x2032004c005010e 0x4b43c9401188ea) (w 0x23bc2b640698f76 0x23140b983750602 0x3bc2b185650b3e 0x236c2e780e500c2)) (q (w 0x1b442f8889135a 0x98c0c18be7011f 0x1d445088b10ad2 0x1fac3dd87f90e42) (w 0x243bd82191692 0x2463e680b10112 0x2443b080b70401 0x2240048b4900d2))) (q (q (w 0x2464a78069800a 0x1b2c05081290d49 0x33e3b0885f0b1e 0x49c51d86010d49) (w 0x2440678093012a 0x1eec043885f0b1e 0x1404480091692 0x2052002c0690742)) (q (w 0x2e41ef40098576 0x21e03681a480d3 0x158a000c06d0001 0x1b42b2408980da) (w 0x24e036871e8123 0x179a04ac06d0c09 0x1b438640b980da 0x3be03685ea819f)))) (q (q (q (w 0x1562093c06d0b31 0x1b42ae412980da 0x55603688ec825b 0x18720b9c06d0c81) (w 0x1b44ec41a580da 0x8b603688f2837b 0x25c2118c06d10f9 0x1b4526423580da)) (q (w 0x8fe0368b0e8473 0x115214ec06d0925 0x1b4109429f80da 0xb9e03684a68427) (w 0x3aa178c06d16b5 0x1b411040eb80da 0xc260368b368443 0x2b6a1a1c06d140d))) (q (q (w 0x1b4385434980da 0x4e0368012869f 0x28321aec06d0a25 0x1b4462436380da) (w 0x1960368064870b 0xd21c5c06d1191 0x1b40d7403580da 0x6660368198835f)) (q (w 0x48a1ccc06d0799 0x1b4052412380da 0x1ce0368072814b 0xa621d2c06d16d5) (w 0x1b4129429980da 0xa9e03682a684a7 0x156a036c06d0101 0x35c1ee40218042))))) (q (q (q (q (w 0x2f40ac40818baa 0xe7c13389490186 0x40c23640bd800a 0x20842bd86230196) (w 0x28441281210b16 0x9c2065c13304f6 0x1b2a081c22f0186 0x3d437780cb0b3a)) (q (w 0x1fac3c980bd01ae 0x40c3b084f507ca 0x87205ec39f1252 0x1094210832f084e) (w 0xe7c3f580bd05ca 0x32e1d485c0817b 0x61c3f587dd102a 0xd9408c40bd817a))) (q (q (w 0x4861f58a488207 0x46416e829503c5 0x166c2c785dd0b62 0x1ce4354413390be) (w 0x22d423c41598f2e 0xf9c04a41878162 0x15b441a88ef07d2 0x2c943118557110e)) (q (w 0x8761b383d6812b 0x3a138c39f0841 0x289c1b742338466 0xb962c28b24852b) (w 0x25f425881c50471 0x2a520e2c3350a6e 0x2ad408343678912 0x208408c805313de)))) (q (q (q (w 0x75406b82db0baa 0x6c428c855b0566 0x35c0ac436f8f2e 0x8bc0b082d1162a) (w 0x31a0acc2b311ca 0x22dc35440c7849a 0x564063826d0136 0x23943cb822f0566)) (q (w 0x140426a826c818f 0x247c40a4159845e 0x66c47287970f7e 0x31c0ac850504e6) (w 0x2a0c25b82ee818f 0x7dc4f785bb08f6 0x1f8446e85d505ba 0x212402385891042))) (q (q (w 0x2ff406b889d022e 0x26c21a82b30ab6 0x8bc280826d02b2 0x12da0b0c0c70f2e) (w 0x7444ff87e11506 0x224c25787d102f2 0x7642ea809b0146 0x16ec15980d705b6)) (q (w 0x6b41b782a90ab6 0xa2c144872b0d9e 0x8bc0b08273050e 0x14743df80c70f2e) (w 0x58659588e4818f 0x17820e8c8ef0709 0xc220ecc31306ae 0x9363a183011396)))))) (q (q (q (q (q (w 0x124239890903e9 0x96446d4309836e 0x81406a436f8662 0xdec0cb40d5851e) (w 0xc041f583c6840b 0xb240398828851f 0x3ee18080fa80e7 0x2eba1d3c1b7149d)) (q (w 0xb7c60d823d063a 0xeae2ea862305ba 0x236c03080e30121 0x1d6409182e10b9e) (w 0x217c2c782c10df2 0xdb41a9856c8247 0xef642f888906ea 0xa9a04ec09d0111))) (q (q (w 0xc141b843bf813e 0x3a43b343c380c2 0x4a412943c58f0e 0xdac1b68019062a) (w 0x94e16080e30812 0x19ec030812d0169 0x100a05ac2c110de 0xd0c2cd412d904e)) (q (w 0xd1e1a381d686db 0x7cc0fa8195039d 0x73e0f588e4832b 0xa2c1258325048d) (w 0xaba05fc0bf12ca 0xed40d241eb846e 0x165c1bf897706f2 0xaec21685c110e2)))) (q (q (q (w 0x175446588c3081a 0x80c1b641f3964a 0x236c4b0844a846f 0x42fa83408497) (w 0xf5c1898832864b 0xc4e21d829d070a 0x217a1a0c0610469 0x64423436d8b0e)) (q (w 0x10409d437f802e 0xf440aa43c7807e 0x26c2e643cd8152 0x23921eec61b07a3) (w 0x9cc19d41ad835a 0x1c3c03687d88677 0x98c108830287d7 0x2392181c16d1666))) (q (q (w 0xadc16e43ed9096 0x10ce0ee88e48813 0x217c2e7860f0439 0x1bc472421d908a) (w 0x7760ee83ec80df 0x21143d9870703b1 0xe400c821d1076 0x183c1ea88db0b9e)) (q (w 0xe742e841d990be 0x1ec40ec83d6873b 0x76642f8c230c1e 0x7643db821d0fcd) (w 0x163c2ea801283b3 0x6403240138afa 0xf5e1d2860a87ab 0x17408c804101f5))))) (q (q (q (w 0x23bc1bc8b890726 0x2bc42888b3110e 0x22842ab883b108a 0xde61808c230b36) (w 0x10e21f6c82f0fa5 0x3b4114443585aa 0x8a60588c0681db 0x6f221cc0050be5)) (q (w 0x17fc521837b06a6 0x1be41bc8750837b 0x10f605887590162 0x112e3db89df100d) (w 0x7461e681d11485 0x33a21ec43d03b1 0x18424b81290906 0x272c19c8ad508ea))) (w 0x17fc1bd81bd11de 0x11560bb8a430602 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1787947744971800582),(2,14698045552),(3,14429413491),(4,61577013731387),(5,1523835),(6,102816619552880),(7,8338914727845095194738),(8,1053905542240329827),(9,583992998906572183929797398953586816368650),(13,1277980),(14,59485062437019639940397353020015870024),(15,1007712),(16,842273747042017394),(17,80273610948623),(18,1058448728514551943),(21,37783433377471236348837917),(22,14430150770),(25,783693409734328352),(26,1010265462141132823407404638240),(33,1753174),(34,8670811987841110884486),(36,129207784300683),(37,986406528108871734),(38,528181378281776873853403463729148384788512),(39,119309226369078),(40,1630431714076123171),(42,4501514517371563663377),(43,837755300316315666),(44,100058712563727),(50,193132550029904561722414415878),(51,1058466318552809536),(52,972895731106128019),(53,12618090910408166268998),(54,2474736253107621519290811197685782),(55,1058448727105191982),(56,986406525491798130),(57,2535603288052768887249180442206234),(59,563009333223759931),(63,111830139837875022511431699),(64,176482018394126),(65,6862738266464088088608),(66,34155991763780352531103776),(67,264949393471234821048244518918),(68,1823976541990764550),(69,170161456499879453608604782221811719217186),(70,589389332546443441157032551283095306059808),(71,1360481586175790601159046157604650966375907346),(72,1841990940500246534),(73,123623216985037856403734538),(74,1382812276721273616643891442821278570889084956),(75,427414925729817454208058675220165660360744),(76,765690009562390577),(78,14942015835837506338822),(82,435578046327251259143184955956725259902982),(85,11437373171306787553299),(90,47521746761534239977301491585189609490),(92,1824012830304206920),(94,118210050277488),(95,65289927196911816815034483),(99,102816619135090),(100,36874635840718940101935126),(101,68725987041312),(102,8117553796211801292946),(103,1747451636638908488),(104,10551893424772149936153),(105,55497419007054343473973257905663180870),(106,7527032778381721763976),(109,8782565635006407006921444038983686),(111,1288079523354746894),(117,222846737750257574251306500102),(118,102816485187731),(119,1837523629186318408),(120,52780920709179),(125,4501469472580807770126),(126,563013179702378525),(128,1053944575104409658),(129,10551902445167423258650),(130,12322906976431257542670),(131,102816619053134),(132,4501523521824589799509),(133,819722208229457946),(135,1058470170803470504),(136,102814740209757),(137,6899911046515800735858),(139,157232310468630),(140,157232310468622),(141,157232310435854),(142,2029367048981885141006),(143,128104447197230),(144,3800466176182080364569),(145,450647050116454887553186922521),(146,71031291813405979613388946),(147,1769969634775760968),(148,1751918947952836614),(149,6899870487177092399165),(150,432395597308715040),(151,581898317464849823625718743178),(152,5608319158497883906129),(153,36874635840714541518553102),(154,129207784398987),(155,549486988798509078),(156,549489187284582419),(157,549497984988561450),(158,842273747176349831),(159,55010626153839720491507744),(160,542281211494560396289652293646),(165,2474736248270995773011576853225504),(166,102816619528327),(167,98416089710726),(168,124804368777350),(169,14905419600110310195234),(170,1012735900393213761052850970642),(171,95117554827398),(172,846779546632380530),(175,14228750536),(176,129207784398894),(177,119311441690777),(178,8634062631376791371932),(179,194620672491619),(181,10588822941716588077070),(184,23878351220449002249256982),(185,63140865403075788378172763244100943944),(186,100616656707630),(187,196818420490275),(189,98968060395688),(190,55312857545690234961002522),(192,968374535333167168),(195,3210102802481504583706),(197,14564384972),(198,7869877015928889217684978472263759),(199,842273745968218226),(200,1053962166686457949),(201,8633594193785437945888),(202,833264898855452814),(203,66196436693305054948753422),(204,47688082829932397421023843468236267546),(210,4317051569790144544820),(211,10994520702001000833034),(212,63145672574334286038848040321772511330),(213,10994736881380184383498),(214,102815948431406),(215,8276094658304262991257188937498653),(220,2028456387322359838346022978994186),(221,100063746129974),(222,32156849903345165088026223914710504380701331439648),(223,6863017558367844589683),(226,60149737269758787654810196241998233606),(227,4501487489178407657542),(228,532377691032703401500782886926),(229,563012080190840849),(231,792727004046802990),(232,32156760399552265980371310896859619160863998738455),(233,118207567519858),(235,129206173704365),(236,549487538889555990),(238,708172733762614016875667128342),(240,11142342363015744405542),(244,104576584920183399508426811),(245,465521978768795551508016021619),(247,1612345298024603689),(249,2535603287145853224676763071938586),(256,100617260572822),(258,66196436765371994835517454),(263,827030392408698227366784401425),(265,247605841542286926641138581510),(270,36875816562961090747826198),(271,282280554095039643588122443799),(272,34456525915544701768908806),(273,4501514496480909844512),(274,968375087236817043),(275,100617462112370),(276,11437499287489785290790),(277,124257364779122),(278,55497419007053436558229603100800909382),(279,102816619585650),(280,247617025508246573941046968348),(281,8338914727844826472562),(282,1842004685469474822),(283,302091525429678474908066381838),(284,17531121683048928624328710),(287,411077715827796721407849408258558233034758),(289,1441187618846343197),(291,6863013045421294633075),(292,1053942376081154102),(293,65289926908631408722575386),(294,465525387689586840804952077866808587239439),(295,121508719665298),(296,8633913931764177690667),(297,3724613747799689189566023328769629919654445083),(303,856757880895147300374652248083),(306,6774626899144977018705631592505358),(307,986406526230118514),(309,98967590625448),(312,990912328974418034),(322,100617461899411),(326,1017933926738837618),(327,31133418915283601339916302),(330,100953238713362108937527310),(332,427414925608023961080626757365047582867462),(334,15053106169082507141192),(335,555396320233986056471815510634630555992074),(336,119859250593819),(337,128657491189856),(339,2028481147634191950828891317288966),(341,556722723944823243973432583674370365603872),(350,126035128894307208792604731),(351,114852565098911132379734061),(352,1288079526508888075),(358,2515266397298923014271456770277404),(359,12986944727638216384544),(363,549483140306485295),(364,117657945448526),(368,1841990940970115082),(369,5608359690342492274714),(370,27717746803),(371,1751932692922064902),(372,13097638680886774136866),(373,2271877479334687806636249575604240),(374,91277847448039477437923375),(375,124258908258418),(376,15052993577442286829597),(377,986399382491603098),(378,101716369694873),(380,8634058074444272427087),(385,7261870192064704909931283600498710),(387,8255332464),(388,108207531613431964069847110),(389,12322934004626561294353),(391,1630431715686875210),(393,67797768039999964398932169738355474454),(395,123323641973908741550309414),(397,7464206541237453734074509424951330),(399,85768752603197),(400,127243279833567804797796360),(401,128655411011707),(402,262470491963684835303855570950),(404,1666451723256750181),(405,6510223424),(406,14905446625006609326090),(408,549472143847866394),(411,986403780672577675),(413,833233005635403808),(414,4501523527323087593514),(415,262466865186225991416331493382),(416,15089792469102850433039),(417,1072086299564922611997169942542),(418,1053963273782313099),(419,1058458624253599883),(420,15052993577442018426905),(422,1053962723422060682),(423,1360481580858310651124825061673225048865980422),(426,102261024219168),(429,309521886043754401739678548000),(430,2474701583532044147637670730022944),(432,129207784546474),(433,30226429398166602210934808),(435,4501523526773130453030),(437,1504246261309063238),(438,28724510835),(439,36874451373278752762232858),(440,1504245711217672206),(441,71031291772857637833588850),(443,37783101264002722077868049),(444,20273059667870261821225228862679695392),(447,517972787932028935),(450,15052993577442018517068),(452,2028466291749516060052333485178886),(453,1072086300081508007805330931744),(454,127557845295161),(456,1058448728715903022),(457,2332724718724998253256490438705158),(458,12470404365078758055954),(459,20771662170395441077438150307458859040),(460,36875927139820748323160081),(461,549482588402876442),(462,124259512524914),(463,120410953375858),(465,128653062004760),(466,2535548817784198423395765091368994),(467,1062978719373975691),(468,81),(469,560804118161052627195151735391591885717536),(475,1072111384775679615552410804238),(476,102816619602055),(477,309521886228244375318720634912),(478,4501442446584862474254),(479,247617327592064447122667397130),(480,15704481870),(481,1504258905692782599),(482,119859250200603),(483,549497984988176395),(484,1666398940054568995),(486,1012735900725291188677219991575),(487,8375772172352155369586),(488,8681324433291929235854224083075095),(489,7932937721842857205875),(490,193140106259071069617402273802),(491,1393962649320538935637765512335904444533440537),(492,1540278906820018198),(493,8080516178031825715357),(494,7038449255396143931514496728907799),(501,539778733572187066652145483798),(502,119859250462747),(505,128651250065510),(506,977393279460065414),(507,4612235519711515476028),(508,986407080079966322),(510,128651115552839),(511,28723617899),(513,50031738748942),(514,7516905543),(516,11806208973588706730016),(518,4501442453181932240922),(520,12765696388745191374922),(521,104576584920183949532782618),(522,12765696388745191309338),(523,247723820377620494),(524,8338910223695779127410),(535,94905289075256004283162674),(536,96722736381093845670412320),(537,86446866914381592246206496),(538,427414925912374008010874722203212058075182),(540,120405785362544),(542,450647050780591727300146028576),(544,123313975794438577060413468),(546,8670960626972531286130),(548,1053962171786944566),(549,549495236142497824),(550,8255135822),(552,134155586912370),(553,1288072926284922887),(554,267919560966108526460150633892024640165601439488999456),(555,3579082725447983906838),(556,119856968982552),(558,842271545871089778),(560,64684246423623442796642318),(561,549482587396194321),(563,968390481808908423),(564,124808731189362),(565,134704335839346),(566,1585320401323098144),(567,1585320401323032608),(571,194621209395299),(572,1288077325875019802),(573,1917155),(574,1859699),(582,2150183024433192946639856491315210),(584,563012083009585200),(588,986406529451376754),(594,31738066224962816010682402),(596,1017928977057505394),(599,842273746773524594),(604,563012083009781840),(607,4612122917624860860448),(608,990912325082046578),(615,968374535333167216),(617,1017933926738862194),(618,6936818045460558168178),(619,37783433386487233576230954),(620,129207314636939),(622,15906472108),(625,6899902034917157068915),(631,950359589014364275),(634,986407080079450226),(637,549502933931802674),(639,1099002568590942322),(642,846779546565165170),(643,842274297670320242),(644,828762948562706567),(645,986406527370879090),(646,71032472544640484764606578),(650,1675403390463148084),(651,921139219441979310386612437042),(652,8670816494190054449266),(655,8670956121169920614514),(656,8670956105778502721650),(658,124257096343666),(665,517964540790104090),(668,481918149437308975),(670,12483256435),(671,1017933924591100018),(672,8080642274973436698738),(676,990912328974811250),(678,1445703312900284454),(682,4612194984015730008106),(683,3473530),(685,842273747041992818),(687,14315123789751604543522),(688,70730241085215083955568755),(691,15089887040847405711394),(692,3449143),(693,118209782161523),(694,549492487027818528),(695,3547451),(696,309519165923766794971811274812),(699,856725237389530740534217719834),(700,111834272372482068959576114),(703,1032495794575179479080858001434),(704,1734183115005916004366),(706,14630740083),(707,15704481907),(711,3514655),(712,116010826260627),(714,2398346971950310670350),(717,3539066),(718,986406526162886770),(720,3186987),(724,8080525187430506422427),(726,4501469454986473979918),(728,3547439),(730,549465545972727846),(731,842273745229897842),(733,15704932475),(735,517946946456313882),(736,563003285842821152),(738,3547447),(740,896319142465953906),(741,3416379),(742,8681324441756512924499580899557402),(743,67072356958222),(748,37783138157505163483897870),(749,8670956105778502656114),(750,3547457),(751,4125806662055217741960492344610865374659149858),(752,2028471242300489109506482273075206),(753,3219787),(754,123616834470152191827386402),(756,80273610948710),(758,1288077325875019790),(759,986407080079573106),(760,109412029908202684592807978),(763,8634062633022300176498),(767,100949475365906288218857546),(772,1771099121151471960078),(773,4501298320949949759513),(775,3514711),(778,13356005721448725102666),(779,96718234826095207838384153),(781,3514715),(784,8633625728879776350250),(789,29319845736435871566536763),(790,1053922586415644795),(792,32342160285471893740584982),(793,11622011783468433637436),(795,1062978716488294539),(796,108207494751454168286232623),(797,3481959),(798,34155733468823776722993184),(801,15705260155),(802,833233007782928444),(803,3416427),(804,3481963),(806,837736606806261792),(814,562985691509047338),(815,3449203),(820,837769590611574838),(821,128657490968618),(825,118209782333587),(826,1053962721878720659),(828,1288082823433101326),(829,1288079525166710806),(830,13208337187768711716937),(833,3579064711049474424854),(837,34156139261156903793066016),(838,11806479192865622130720),(844,1441237650182111264),(847,85768417288270),(856,2398328957551801188366),(862,117659959230487),(874,1058466873409683661),(891,792729753094307879),(895,837749804301860922),(897,80273610948672),(900,80273610948686),(904,981864992377716826),(906,80273610948704),(909,436896997980028953),(913,123617277192009961460531234),(919,10551947485560669921312),(920,279794095989347741577211330592),(923,37782510941179011878092822),(925,2914801762269296590870),(927,118761685434439),(929,103367400792108542871592982),(930,12322934001327489499150),(996,31132754688364718296662038),(1037,12322934001327489499206),(1038,1360149213027319825),(1040,3383583),(1043,6443098127),(1044,549474892694028320),(1045,2941215),(1049,1585320401054597152),(1053,549492487027884064),(1055,118761685926088),(1056,29319698144468883111936022),(1058,549492486759383072),(1059,517972787932479526),(1060,986391134678147211),(1061,1288072927291637782),(1064,3547423),(1065,2951834876848168452110),(1066,1058448728514674830),(1067,11142297321521979711530),(1068,13208332681418425950255),(1069,126039150752886889338339354),(1070,11806425149669892284448),(1071,3506298),(1075,102816686727334),(1080,563003285842886688),(1088,3514721),(1091,3481935),(1092,3514703),(1093,255041945181199821217651351566),(1098,15704367200),(1100,100953275899617767240359950),(1103,33853022344527157685223464),(1104,3440762),(1105,3481903),(1106,34154552733070276633559054),(1107,3383607),(1108,29319661151888348744646694),(1109,4169256924873861939225),(1113,3449175),(1117,2066283061724913516558),(1118,4501469454986541129742),(1121,3416445),(1125,3407994),(1126,986407080079843475),(1127,824241204979908742),(1128,1062978718233223343),(1129,19647258394225192422604814),(1130,14020088508102268911676),(1131,3383631),(1133,67072356990998),(1135,2914918868504595922966),(1136,12987070831177367224352),(1137,1771099123350495215630),(1138,1425454),(1139,8321900591),(1141,827043686533867342118183862342),(1143,1504253408134668358),(1144,128650578780256),(1146,27716902971),(1148,3481969),(1149,14631010397),(1152,981884782579671079),(1161,6442835983),(1163,93469629595694),(1164,104580717454738217274826811),(1171,3449191),(1175,128650578780224),(1177,102816619503751),(1180,100953275899579284265820174),(1181,1504263854031978510),(1184,106390010462029247152390169),(1185,100059182391311),(1186,562985691509030944),(1187,14361878592),(1188,120410617782426),(1191,120410953146515),(1192,579393721486876025016562384936),(1194,13577366650333239771216),(1195,481935743771099215),(1198,11806479192865420607517),(1203,27716903019),(1205,563017031416119388),(1206,28455182395),(1209,13577312604388663763017),(1210,4612194960923368480800),(1211,940931148534693687421135396896),(1213,13577312604388730871887),(1215,11806208973589042167833),(1216,13355992207350704087117),(1218,50031738748950),(1219,3579082731498989117472),(1220,4612235510914146893853),(1223,563013732679901244),(1224,102816485294234),(1225,262473513392659557448776220682),(1226,1058449279075868826),(1229,783693409666990102),(1230,118761685926023),(1233,1396163716999209010),(1238,549482588402876438),(1239,549474892425592864),(1240,1022419930287661190),(1243,4501514496481178279968),(1246,4612235521361185693788),(1253,1540294300318351379),(1256,11806479192865622065184),(1258,1058470171944280203),(1259,968382783818088598),(1261,247605539200129040543652315146),(1263,4501514514075243634720),(1264,7140235161609678654624763700576270),(1265,8006855301971831169081),(1269,130306826453197),(1272,127557845844085),(1279,118211594076294),(1289,15906611372),(1290,306078818200324343041614247578744315936372938171056162),(1291,1612398074918617126),(1292,11031603344631304355874),(1293,11437499272096421175334),(1296,118211594076303),(1299,118207567044679),(1301,109412398870107956041179215),(1302,100062000963623),(1304,385039),(1306,981838050986819616),(1308,33),(1309,102265051283483),(1313,12987016787981905813536),(1315,1058470169796755610),(1317,4295352335),(1321,1504245711217672239),(1322,100063074705447),(1324,824256600088977543),(1328,6510223377),(1331,968374537145409671),(1336,1058466873409249419),(1339,11437274089914821189654),(1343,13355929156955920621615),(1345,1053962167894270027),(1348,115459191160925),(1349,100062068351030),(1353,542264285352494175162378485782),(1357,8322211911),(1360,128655075270710),(1363,12323339334091253866566),(1364,981870491076845706),(1369,3210102802481504583694),(1371,247606446115881703097323814922),(1372,4575004222554749796374),(1377,990912328102273181),(1378,1058466323049701515),(1381,4169319980767075549201),(1386,12322888959833724805134),(1387,101167351849095),(1388,64683287418147878306709536),(1392,120410617364555),(1393,15200626076826045120544),(1394,8080516174183870578843),(1397,842273747645841542),(1400,100060793004071),(1402,119853948862539),(1403,4612235510913610022941),(1404,128655343706227),(1405,98967590600800),(1407,684577383084515351),(1408,1245217),(1410,6714903099597861945366),(1413,11806425149670160719904),(1416,747805852612901954708832616486),(1417,15704481888),(1419,14630740064),(1421,100063813263414),(1422,1445703312832987162),(1423,981884784526180375),(1425,4612194984015663063088),(1426,3383418),(1428,15237519564973598654478),(1432,85767141990461),(1436,3579060206902842753046),(1437,12986944727088460570656),(1440,549492487027810321),(1442,119853277724753),(1445,981884780834897952),(1446,1288061931168702478),(1448,8043343419422468997152),(1449,828762946549137542),(1452,119853277749326),(1457,981902378725490711),(1458,7516577807),(1460,986391133134307406),(1464,15704481904),(1466,14630740080),(1468,128651249950798),(1469,117655999504470),(1473,15704998011),(1478,102258474082319),(1480,14630739984),(1481,14630740070),(1483,100062403944471),(1484,837722862441324602),(1485,85769423954013),(1487,15704367182),(1489,14020579405408447873084),(1493,828762948696866863),(1495,31738066224965565326655522),(1502,118761685377159),(1505,129202415288454),(1506,100949475365906288218857486),(1511,85768417288256),(1519,1288097668450746394),(1526,15348200029416728420384),(1528,34155733486838173957218329),(1530,12482723873),(1532,842269349062525062),(1533,1292580925569687590),(1548,2312442300355490579888528234397719),(1549,12987016787981637378080),(1551,27716984939)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2561600 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17544a284350d19 0x10d646585cb164a 0x1f843b2872f0efd 0x117e4ba843488b7) (w 0x11960a2814303cd 0xe5a238c4790aed 0xf341c2447f8576 0x1a72245c8890913)) (q (w 0x2fec2f6430b8616 0x11dc0488634891f 0x113622687ae8927 0x7960f3825103c9) (w 0x9462b683650829 0xeae1bd83ab09d9 0x1056241848509d1 0x129e1ba843b08dd))) (q (q (w 0x159c256c3490069 0x83a13fc4a704fe 0x2114428888907ca 0xbca107c59b10be) (w 0xeaa097ca71025e 0x129c1c242f38ca2 0x236c0308623046a 0x14bc2e7821d164a)) (q (w 0x174030834e843b 0xd742e782070412 0x175420482f28757 0xd61c2803485e7) (w 0xdf410744098126 0xdf64898236841f 0x12c6241848512f5 0x37415c836f0485)))) (q (q (q (w 0x692121cb250baa 0x15b403b855106b2 0xae659286710576 0xc4c0d282bf0acd) (w 0xfa41f382b90876 0x35c13c82751526 0x32431186710c1e 0x2c4592885f11b6)) (q (w 0x2d3421381988193 0x143778a3b019a 0x65c1bd87210ff2 0x544146400580c6) (w 0x2b408d4151829e 0xae613380428333 0x50e0a181e10e41 0xafe2e7834111b5))) (q (q (w 0xafc05680a70121 0xd6603182368683 0x1bf43bd8b8d046d 0x25d43df44b78ee6) (w 0x10a25dcb6500c6 0xbc416744c384e2 0xb0c0a985670172 0xb0e37b88e48173)) (q (w 0x7a40548353067d 0x462167c0150a66 0xf4c38a42f180ba 0x1c4c1be433f929e) (w 0xb9c2af43538fc6 0x68426884b286fb 0x12ce4b9829c8343 0x290a155c2ab0992))))) (q (q (q (q (w 0x1b2262c37b04a6 0xae207dc0fb022a 0x65215cc09b0162 0x5e4533826f044e) (w 0x81c1a741958186 0x89e1ae805d0412 0x53e1778345029d 0x1112038c0710329)) (q (w 0x306c52183e5084e 0x21c41f2824a84df 0xb24026424b885a 0x108c09480eb084e) (w 0xcbc0208079015e 0x175420080fb00da 0x1e606b8b250ce2 0xdc41a880410649))) (q (q (w 0x12142a740fb95aa 0x186c1284325890e 0x9463c1840310be 0x3bc265835709cd) (w 0x16c42328342868b 0x187c1de84428687 0x12c447a8650869f 0xb7e10482de86a3)) (q (w 0x39411a82e108a5 0xdc62e0877e86af 0x2e643b544438ede 0xc744aa88ea888b) (w 0x49e2f18127062a 0x66216fc27905bd 0xa1c112419980c2 0x3ee44480fa844b)))) (q (q (q (w 0xdc2060c0c103a5 0xc441864371888a 0xa9c1f08363061b 0xf94214809b002a) (w 0x2614201840d0582 0xdec2c788450ada 0x2054400872910be 0x3a41e5800b07a6)) (q (w 0x132e074839a88a7 0x1cdc1e8c88107a1 0x114a26dc37b1486 0x2c26588e503e6) (w 0x1efa229c37101d2 0x3a422984df8496 0x4a2229c00b06e2 0x63418281390582))) (q (q (w 0x71c2b683350b1e 0x11143bc836d0326 0x1dcc37e87770ed6 0x2441c2806a89cf) (w 0x5405482cf0372 0x100c2068429007a 0x3a44c381e9130a 0x186c30784ab06e2)) (q (w 0x228432f83c910be 0x1aa0dcc00b071e 0x3bc1c2844b05fa 0xf400a80a90122) (w 0x2614201840d0852 0x139c074898703d2 0x197c19483c90372 0x217c450860f0c36)))))) (q (q (q (q (q (w 0x2c2298043071e 0xc540aa82be807b 0x38413f83f1053e 0x824103861301ca) (w 0x1a34253812702fa 0x1c3c3f082bb128a 0x21142b683b30faa 0x6f4255885f1112)) (q (w 0x194431185d50956 0x217c307888905ca 0x127c1c6406b8e1e 0xaec25c898f0d1a) (w 0x10c1f484548373 0x1f6c0dc87e083d3 0x21142ea83e500d6 0x2d143d787dd05ca))) (q (q (w 0x2c01e876f0fb2 0x214449c811a807b 0x1ae31188d70c5e 0x65417b83091785) (w 0x26c02983e507c2 0x261420189df124e 0x2c40a880b1142 0xaf4312846e859f)) (q (w 0xea416782bb085a 0x6dc04c42cf8182 0x175c0ca89d11786 0xaec2ec82bd00a6) (w 0x30416787bb0f7e 0x274415e85d6836f 0x1eec10187bf0576 0x2c0db88e50996)))) (q (q (q (w 0x261424589de836f 0x2004394837b10be 0x261c21584bf102a 0xaf602184bf0f7e) (w 0xf40058371036e 0x163c15380b4836f 0x217c4c289df0272 0x214c215805d00c2)) (q (w 0x2004394837b0c56 0xf2c0748a83102a 0x24641ee8630816b 0x10b426d80e9101a) (w 0x95400580b50576 0x87a05ac37101d2 0x1a3433d842f0476 0x81c2ee88510ade))) (q (q (w 0x23541ad86770412 0x1efc5ac82bb16f2 0x2d43dc87bb0f66 0xaf41b882550016) (w 0xf400581b706e2 0x142431b8710816b 0x154c0fb8273098e 0x177446189d10d1a)) (q (w 0xaec521862f0c4a 0xaec565869a836f 0x8041df86be843f 0x72403584691836) (w 0x1c3c10f809b022a 0x72607287dd0faa 0x214446b8357053d 0x306c35f862f0c46))))) (q (q (q (q (w 0x3940e483e507f6 0x12ac3ee87d50e1e 0x8b4533830c8393 0xf7c17b888908d2) (w 0x87c04d83e10b9a 0x10ec15d84ab0faa 0x1ebc06081b7086e 0xf44341421f8fc2)) (q (w 0x72410f83e51836 0x10ec15d8b450fb2 0x1f7406081b7086e 0x275a0dbc7e10f5e) (w 0x30c0bc81950052 0x3040db80490e22 0x2bc08a80fa8053 0x217c0be83010152))) (q (q (w 0x1f8402183eb0576 0x23943b784ab0052 0x1f543d787dd06b2 0xa600587d90e1e) (w 0x1f743b7847f0fc1 0x1f6c005870f0faa 0xa601e80b50052 0x1dc400580f102f9)) (q (w 0x110a014c02907da 0x1ca4113403d888a 0x543b288151002 0x3a44c2840303e6) (w 0x116a024c0e909be 0x10c25f885f0b1e 0x12601e800b0092 0x26c5b182271131)))) (q (q (q (w 0xeac05683e51112 0x1d543ee884510be 0x1c3c3ea8b450f5e 0xa4005803d0092) (w 0x1ec409687d28053 0xd2014c0290ee2 0x87425380af046a 0xd639087f9102a)) (q (w 0xaec10e811502f9 0x249c0bb87f11016 0xe141bc40499142 0x178403f8090816b) (w 0xb8408d88db00c2 0x1de408089810692 0x1ad401b89d507de 0x253c1e980bf0dfe))) (q (q (w 0x15b437e877308fa 0x163c222884507ca 0x2c450865f10be 0x183c493864703d2) (w 0x23941d986231112 0x2c9442f88a11196 0x111425b856d108a 0x100400587770ef6)) (q (w 0x1794252834480ff 0x27544bf83ef100a 0xf4c05f85e90d8e 0xecc104820711ca) (w 0xbcc1ac8a4307ca 0x1fc438c88070896 0x188c2ea894f08fa 0x3c60058b250ca2))))))) (q (q (q (q (q (q (w 0x20341f2873f108d 0x2c943118a431076 0x624120889e81f7 0x10dc0d084f705f6) (w 0x211c1b389450d1a 0x1754406881508ea 0x4b6450865f164a 0x4b41bd829513bd)) (q (w 0x27541c3816901f6 0x26c46789ff048e 0x253c23e83bd0b9e 0x3ee1e9885f1112) (w 0xaec02682e702f9 0x290c39087f9102a 0x2c9433886230baa 0x83417385b2809b))) (q (q (w 0x1a340d0817d030a 0x205423a82bb128a 0x2c942ea8721101a 0x25142f2829c825b) (w 0x1b24408897f07de 0xafc1a441898e3a 0x260439486cf054e 0x2fc0c484750372)) (q (w 0xdec4ef84b107ca 0x19442ea820f025a 0x136005804d164a 0x17402689d51785) (w 0x76c1e980fb00c2 0x232c323894f08fa 0xa403f80f10016 0x1b2c04f80a4809b)))) (q (q (q (w 0x80c0fe81f90ff2 0xe6c4d684650266 0x134472856b00c6 0x2c942cd85d50b62) (w 0x136014807f0016 0x217c44482650b9d 0x2fe4038049013f 0x2bc11a87f90169)) (q (w 0xef42e78119013e 0x252078c85f0b1e 0x15c05a80ff06ea 0x183c18089cb0ff2) (w 0x25202bc00b10be 0x15c1bd84b1035e 0x2c59286510c46 0xc9405a40578602))) (q (q (w 0x24402b82bb094e 0x272c078806100ba 0x2c9433886230602 0x2fc005885f0c1e) (w 0x10c450892702ee 0x1004005807f009a 0xcec136404d8052 0xe1c27e82110526)) (q (w 0x173c08c809b13fe 0x228432f885f0b1e 0x5f4070806480af 0xdfc3df82bb0396) (w 0x27543dc847500ae 0x76c1e98709006e 0x1dac3db847d0016 0x1864a787bb0e0e))))) (q (q (q (q (w 0x2940a9809d11b5 0x16c14082b5056e 0x88c4db86bb00be 0x184472856b046e) (w 0x1c1c3d980290016 0x1eec3b588f50baa 0x12841c1832080c3 0xa74018838505fa)) (q (w 0x72c1dd82090876 0x8d42b987bf128a 0x46405780a305ce 0x1dac3d987b70b9e) (w 0x217c2c788a10e0e 0x2852018c7bb0016 0x454032831306fe 0x5f410380e501c2))) (q (q (w 0xaec4a281cb0776 0x1ecc0ed80310f7e 0x1edc47a86230e0e 0x15bc42f860f0ed6) (w 0x10c3dd800b0b36 0x8da018c04d00c2 0x1eec01888e50976 0x1343d9876b0e0e)) (q (w 0x13d40a740318016 0x1a0c21383e5009b 0x65a030c39f08ae 0xc4014839f0752) (w 0x8e28f802280ff 0xa34285826903e9 0x30c011847b0bee 0x10841338949089e)))) (q (q (q (w 0x14c1cf802d0182 0x35c319829a8047 0x114421082110a1e 0x11ec026409585de) (w 0x290c13783e5084e 0x5f2026c39f13be 0x1fc15d802301ae 0x304026877b102a)) (q (w 0x2c9431180290062 0x5541c240238016 0x277a03fc8ef0152 0x1114180806d03a2) (w 0x188c3b987770ef6 0x5dc42f8889164a 0x46204ec8a1124e 0x2c94311809f006a))) (q (q (w 0x5f201ac85f0b1e 0x201c03681150012 0x2c450892702ee 0xc0403f806c8013) (w 0x277c52184b10092 0x27401a800906f6 0x249c011804302ee 0x228431186511112)) (q (w 0x10040058b2510be 0x1dea004c0290062 0x1dfa011c39f040a 0x8c021839b00f2) (w 0x2c3b986fd0eee 0xbdc1fc402380c6 0x26c06183f511be 0x10941338949065e)))))) (q (q (q (q (q (w 0xcbc5294049873e 0xf8c22382f70a92 0x3cc21c84cf08ce 0x4642c68887000a) (w 0xb4102804901ae 0x8c031839f0182 0x1401a8042800b 0x2394031800b0046)) (q (w 0x1601480310012 0x2d4c0cd8ad703e1 0x9cc538808d0982 0x81c213869f11ca) (w 0x25d434687b903ee 0xaec23f89450776 0x166c2ea87bb0f7e 0x1ecc3b58707164a))) (q (q (w 0xa40058031000a 0x209c02b400584aa 0x11f419f89d511e2 0x1fac1ac88e507a6) (w 0x1dc438987e30052 0x2600287b10016 0xcbc24d84e506d5 0x16440df842502d2)) (q (w 0x7dc4ea85090e2a 0x42425082308047 0xc3c46a84970666 0x37401187e911e2) (w 0x1a340be827301ae 0x23943f782bb128a 0x10c18087eb06b2 0x222449386470012)))) (q (q (q (w 0x19c442f88a11196 0x1f9c23e88f50baa 0x1dc401484010016 0x143d887e30e26) (w 0x113c1a38a128013 0x147c2a083a7019a 0x8e1cf80710e2a 0x109c1ad820b0d39)) (q (w 0x8c23d8895012a 0x3041cf87eb0016 0x1dc43f782bb005a 0x1240408b0a8047) (w 0xaec01188e51226 0x1ec43b880c10fde 0x222418540238fd6 0x1fac011804310be))) (q (q (w 0x143d880090fce 0x6ba002c0290016 0x934048839306ea 0xfa44e5813700ba) (w 0x2c42f684790332 0x1dac3a5843d0602 0x188c3b986fd0eee 0x217c307858f164a)) (q (w 0x23c24085168013 0x3840c182750cca 0x11e411489a3057e 0x217c2c782190162) (w 0x8e450865f0ad2 0xb63fa84351021 0x872018c65d1015 0x2c401182bb064a))))) (q (q (q (q (w 0x242011cb250ce2 0x272c057823505e2 0xc04253821d070a 0x1d743ac8765087a) (w 0x2c9431181770046 0x249c42f860f0b1e 0x8d408c40239142 0x217c2c78199044e)) (q (w 0xd8c17082be806b 0xd41d9834e8093 0xd444ef8a43044e 0x6641218b250c46) (w 0x15e394885f0b1e 0x52438e85550e51 0x129c2444071828a 0x1d940dd8a8b043a))) (q (q (w 0x1d443ac874b0df2 0x217c4448b250c46 0xcc406b812e80ff 0xa0c1f882150622) (w 0x171c309827f0ebe 0x6e436b8427040e 0x129c21b8127030a 0xaec01583bb128a)) (q (w 0x6ec33487611516 0x1d2c37c804f0eca 0x175420087510eb2 0x222459286510c46) (w 0x13e1e5800b10be 0x131c050897306c5 0x106c06b84bd11b6 0x2c94328883f025e)))) (q (q (q (w 0xd8a040c3e50796 0x1de2046c3b307ae 0xc4425084b90102 0x1b6421383b3011a) (w 0xac25382df1486 0x1dfc326877b088a 0x17543b986fd0eee 0xf2c0058b250c46)) (q (w 0xdf2040c47d009e 0x16fc13c82750382 0xd7415d868d0cba 0x175439087f9102a) (w 0x217c2c78199164a 0x6e422f408f8432 0xf9402b8b250baa 0x23c1bd835113be))) (q (q (w 0x13c200800b0102 0x251416f82aa80af 0x1efc3dd845f0776 0x1edc3d9876b0e0e) (w 0x19442ea804f00ae 0x192027c00b164a 0xe407082bb06ee 0x1efc3dd801715e2)) (q (w 0x8a42f684790e0e 0x10c004807f0046 0x22842c78569009e 0x14014800b10be) (w 0x12c03f80428013 0x23845a240178016 0x10fc22b40239066 0x1fe40e868e80af)))))))) (q (q (q (q (q (q (q (w 0x2060ff81fb0425 0x13f427c83b10729 0x2461c08172811f 0x2563ec824b1015) (w 0x28e4d68af104c5 0x1eec14b808110ad 0x17c05187b70f66 0x39415c85cf135a)) (q (w 0x16c4450856901ae 0x58c35d40818b36 0xf9441d84270daa 0x28402185ef073e) (w 0xe6c46d84790136 0x20642f858f0102 0x124a052c4df0f5d 0xebc41d40af8292))) (q (q (w 0x90427d8395075a 0x286c0ce818502a6 0x59c0b685ad117a 0x18d4303808f0902) (w 0x45423282350112 0x3940748219015a 0x228432f856901c2 0x2392047c59b0b62)) (q (w 0x2c404740a38146 0x12ac45085690146 0x2d2047c21911ca 0x27426140938126) (w 0x290c26284270ede 0x1bf43b9876b13be 0x22242c78b250c46 0x27606b877b10be)))) (q (q (q (w 0x98c130823b0441 0x28e01c816d00be 0xfc0e080890659 0x2b408a85ad117a) (w 0x1043a2403f814e 0x46a02ec05d0232 0x21442e281170146 0xc0425880d28113)) (q (w 0xfa41f3837b1486 0x1a61d08068817f 0x30e13780bf0085 0x4ea066c00f0085) (w 0x197c27e838715c2 0xe1c20f40d39142 0x38616581a481bb 0x2392074c1b511c9))) (q (q (w 0x7b447240f182f2 0x3ee0d988e481e7 0x2392084c1db0225 0x138c472411391a2) (w 0x49e52c88e4822b 0x2392096c85511c9 0x1434472412f94ce 0x52657288e48267)) (q (w 0x23920a9c1db1335 0x76c339416393aa 0x5e64ca88e482cf 0x19d2006c00d11c9) (w 0x2124472417d83b6 0x6262d488e48307 0x2392019c1db0065 0x94472419586e6))))) (q (q (q (q (w 0x65e5fc88e4804b 0x2392022c04511c9 0x76c047412b8256 0x6761e988e4811f) (w 0x2ac0a280b3047d 0x2ae0b6885704c6 0x22f442b803b0919 0x177a059c6fd0eee)) (q (w 0x86415b80ab0e32 0xb7c111823d0166 0x2c942ea8203136e 0x197c2cd85c50b62) (w 0x120427c40ab9142 0x9d405941a1890e 0x20c10189b705be 0x17543b987670ef6))) (q (q (w 0x20e2cd85b1164a 0x126c27d849f13e1 0xf841ef82f7070e 0x166c2e282630136) (w 0x1dc2059c8a1124e 0xa7a0d2c7670012 0x1742e084370682 0x1e0c19584a71486)) (q (w 0x1e243c98797035f 0x188c25587010f1e 0x22242cd8851164a 0x228432f81a110be) (w 0x6ce00581a50432 0x6cc21a80090fdd 0x12ac450865f0342 0x6ce0d282190016)))) (q (q (q (w 0x9543c1808f0735 0x20c1aa80090016 0x20e255800b0366 0x5b402183fb0165) (w 0x9cc40580ab0d9e 0x175411189750c2e 0x228432f81a1164a 0x20a047c00b0432)) (q (w 0x9bc02140839472 0x1dac04e803d08f2 0x1dec42f858f1102 0xf6041800b0ee2) (w 0x188c4288889035d 0x1e5c592859b10be 0x1e2c3c787890f26 0x27600584ab0e02))) (q (q (w 0x277a055c0190935 0x202c40a87bf0186 0x194431184ab0fde 0x100442f8889164a) (w 0x138405587b68167 0x72c04583ab00ca 0xc944a288a1124e 0x3942e782750ce2)) (q (w 0x2c942ea868d06de 0x2bc18b40658576 0x201c3dd8199057e 0x21441b780e500ca) (w 0x95c0a388a1124e 0x9d404b821704b2 0x25140c2859b0ade 0x19c419285d50d1a)))))) (q (q (q (q (q (w 0x12ac05982bb164a 0x274041800b0052 0x2040144065807a 0x1941aa803d013a) (w 0xf6041800b04aa 0x1963cb832b16a1 0x94201eca390079 0x1e1c1e28797085a)) (q (w 0x1b2041c7890103 0x5dc405806d8162 0x13a204bc8a1124e 0xe1c212409d8406) (w 0x2be5fa81a48157 0xd020a3c0650f11 0x22242cd885100ba 0xfec034418590be))) (q (q (w 0x6142598a4280d3 0x1e4c3c187910992 0x1c043c787890f2e 0x61659286510c46) (w 0x13f419983af0881 0x23c41878077006a 0x22543f787eb0f62 0x95402782430e26)) (q (w 0x68420088cb0c8e 0x2be4450865f0432 0x8640d08185007a 0x2be405788a10cbe) (w 0xeac3d84035807a 0x2405887130fd6 0x228432f82190342 0xd4021803d15f2)))) (q (q (q (w 0x8640d08185005a 0x2be4450865f015e 0xa4041402d807a 0xf457c802d015e) (w 0x109c06e402d9472 0x185452184fd065e 0x1e4c3c18791125e 0x2c9431187890f2e)) (q (w 0x232c32388a10cbe 0x13e1628ab6806b 0x29fa008c011100d 0x24bc31c82ed09c2) (w 0x9543c787930f22 0xbb416a8a1a80ef 0x20e10c853902da 0x166c2d880770ecd))) (q (q (w 0x232c32388a1124e 0x1de016803d15f2 0x18540f283690ed5 0x1dec3bf816d10b2) (w 0x16c43bb81010ef2 0x191c45089270b36 0xb401e8af91196 0x23c40640dd80ee)) (q (w 0x37403b802d007a 0x68c0418030811f 0x28e404740318432 0xb403b80dd0062) (w 0x2be42cd85b10b8a 0x5140a1402d807a 0x1324163831a8063 0x20ec1da851480ef))))) (q (q (q (q (w 0xc7425c4083937a 0x20c1d28383108a 0xe5c16287230cca 0x1d9c3b986fd0ee2) (w 0xb459285d505be 0x1dec3bf8b830ece 0x8fa041c03d0ef2 0x2fd4041408f814e)) (q (w 0x2e0c3c581850107 0x10a06eca39007a 0x1efc200800f012e 0x2e0c01682550052) (w 0x3e01e847b01ba 0x20140b782ff0935 0x264c14c895109c2 0x81c045847f086e))) (q (q (w 0x166c2b780710776 0xc944a288a1124e 0x9e413a86710576 0x1c659285d50d1a) (w 0x203415080c90199 0xdbc07280710e42 0x3c15d868d064a 0x374041802d04aa)) (q (w 0x2c9433885d508f6 0x1fba007c03d1706 0x1f8c3f587e908fe 0x20c016800f0e26) (w 0x3e06e803d1706 0x25d440882ed1015 0xaec019402d8406 0x166c2d8802d102a)))) (q (q (q (w 0x3c06e8b830106 0x3062007ca39007a 0x97413082c503fa 0x2c942ea82db135e) (w 0x1d9a016c59b0b8a 0x242019c7890102 0x5cc236403d92e6 0xe0444088c300e3)) (q (w 0x21432c86530706 0x2b8c038408189d2 0x1da038c6230ce2 0x5c0144077847a) (w 0x1d5a00bc74d0eae 0x26007874d0012 0x23340ce8181119d 0x183c0de83e50086))) (q (q (w 0x100431188451112 0xcc0b188f510be 0x1e24195847d0f1e 0x1d9c38087930f06) (w 0xa6004853d0956 0xa601480050011 0x30a007c00f002d 0x277c47c88870c46)) (q (w 0x1004255896d164a 0x1e0c3c987670016 0xa43c787970f12 0x3a00bc78900ca) (w 0x5e00b8029000a 0xf9417b83e10085 0x277c16b809f0136 0xa6525878302a6))))))) (q (q (q (q (q (q (w 0x20e3c987890656 0x1400b80af0a6a 0x2c01440858012 0x5c3c987890656) (w 0x5e042800f000a 0x25cc22a80490539 0x1743cb84c90b82 0x191c49389810766)) (q (w 0x15b42c788890c1e 0x188c32888cb1142 0x24bc47a836d0326 0x1e2c3808af90f1e) (w 0xcac3c887830f26 0x1400b81a50f12 0xf3415f40098012 0xc74026829d0086))) (q (q (w 0x12e444488810a7e 0xffc4ef856d0066 0x1e2c38087670016 0xcac3c887830f26) (w 0x143cb847b0f12 0x28e4004800f002e 0x2625384ac800b 0x1ec436f89890f7d)) (q (w 0x3e14880048017 0x5e002847d02c1 0x2f3c02180b108ad 0x35c07a81331472) (w 0x1e24037804506f6 0x19c3c1874d0f26 0xddc34b4029800a 0xce00281790566)))) (q (q (q (w 0x4cc16e8b1d0085 0x3d45b481f71662 0x1efc01980d70292 0x3a43a887bb0f62) (w 0xce00280170052 0x7dc0a0801f1051 0xacc23480f30752 0x6541c88053004e)) (q (w 0x1364074806f02f2 0xb244144027800a 0x73405c40498166 0x7bc0bb84eb082a) (w 0x188c328843105ba 0xf9c1f485dd124e 0x18f430185fd11ae 0x14180837b1036))) (q (q (w 0x27ac15983ce809b 0x75c26384dd0d16 0x7dc0b080e90226 0x2e5c02b4067800a) (w 0x19c197804d1016 0x7dc0b0847306f6 0x2c7434c404d800a 0x12400f804d0ec2)) (q (w 0x6c5e181330086 0x52407a80f703ee 0x3a4019802701ae 0x5c014816109b2) (w 0x2f0a00bca39000a 0x14840c481d5029a 0x58423e85050ab6 0x14074801709b2))))) (q (q (q (q (w 0x1f9c44a833c802f 0x35c5ef401f8b0e 0x109c09d832f0846 0x1efc4058a4308ea) (w 0x166c4288b250c46 0x1edc01586ea804f 0xd32014c02709ae 0x2644158811509de)) (q (w 0x7c3f44033800a 0x1260d88004803f 0x12026c0e90009 0x3e4002405788ba) (w 0x21607b800480cf 0x12045c0f50009 0xaa40024091854a 0x2be1568004812f))) (q (q (w 0x12059c2af0009 0x3c0d540b98562 0x32600781a68187 0x12066c22f0009) (w 0x3ec00240dd835a 0x3a6168800481cb 0x12079c4a90009 0x42400240f5895e)) (q (w 0x3e6523800481ef 0x1207dc3370009 0x3c11c41018456 0x44e09680048213) (w 0x276a08acac50009 0x1414002412d801e 0x50628380048267 0x120a4c00f1621)))) (q (q (q (w 0x148400241538a32 0x5be00782cc82c7 0x12075c00f01d5 0x2b0c00241779362) (w 0x6262ad8004830b 0x120bcc1790009 0xf6c00241938722 0x360068004832b)) (q (w 0x120bec17d0009 0x41c002419d8862 0x60e0c18004820f 0x120d0c9330009) (w 0x63c00241a390ce 0x69626a8004831f 0x12088c1110009 0x172400241a78b6e))) (q (q (w 0x6b62ed80048357 0x120b0c1610009 0x9400241af8832 0x6c61918004804b) (w 0x120d4c1a90009 0x65c00241b39322 0x6d61dc8004832f 0x120dbcaeb0009)) (q (w 0x3b4002413d827a 0x5360a6800481db 0x12010c0210009 0x1140024125824a) (w 0x1be0378004808b 0x1206dc00f01b5 0x3c0a5412b8256 0x6e621980048297)))))) (q (q (q (q (q (w 0x1209ac1350009 0x2f400240c7818e 0x6fe00781c4817b 0x120acc1590009) (w 0x7ac00241c583ba 0x1e60078078800b 0xfa051c00f0145 0x3c044403f801e)) (q (w 0x13e007804e8113 0x1a8a007c00f0059 0x20140de87cb041e 0x1fa4406871d0f72) (w 0x221c59286230802 0x161c42f860f0aae 0x109c0c2402d802e 0x188425a8a43065e))) (q (q (w 0x188c01480270992 0x161c2ab8649164a 0x15b40758102804f 0x61406984270436) (w 0x66420080ff0116 0xce4197859b10a2 0x9e417540298276 0x1a644ae89771682)) (q (w 0x134401486ef1736 0x201c40a8011067a 0x1c843fc87930f76 0x19c42ea80270ec2) (w 0xb400f8587164a 0xa651c819b002e 0x70c27588290655 0x2c9432884cd0382)))) (q (q (q (w 0x1f412484fc805b 0x1ee2c380a700f6 0xb601d802d0211 0x2044376802b0f71) (w 0xec01680268077 0x26407e40278b0e 0x9c3c487ef0dca 0x46400a80530116)) (q (w 0x236c03d859b10a2 0x228432f803301ae 0x1cc37740158b0e 0x1fe43c987eb102a) (w 0x35c04580150e42 0x5c01485870066 0x2442fb40159472 0x1e423c4027851a))) (q (q (w 0x1e2438987b10fde 0x1ee2014c7e70fc6 0x1eda016c805017e 0x6a425a849506d2) (w 0x6406d802d0992 0xe1c09b84051536 0x17b40ec80d7069a 0x188c20080b108f2)) (q (w 0x214459286710ca2 0x155c32488870b36 0x290c1f483a4805b 0x1d943af81bb072e) (w 0x1be43ac87610ea2 0x2c94311802d0e9a 0xb40148756805b 0x10c0cd859b10a2))))) (q (q (q (q (w 0x9ac0bf80e5004e 0xa623d80dd0202 0x2acc2938053023d 0xf941c3846b05ea) (w 0x1c6c420834d0746 0xff41bd80b10122 0x2dc458983c10b76 0x40413580291542)) (q (w 0x37407280270086 0x9e00a801708f6 0x352014c0530585 0x4341fc817b064e) (w 0x5940c5815f01d2 0x252400180c5049e 0x2bc2fb826704e2 0x277c005402d873e))) (q (q (w 0xdec030400b85c6 0xe8c58983c10142 0x13d42ce83e50016 0x35c045806700ae) (w 0xa34269839d005a 0x11ec05e804b0466 0x2e0138015002e 0x2c42f6802904c5)) (q (w 0x1e0a014c5c510a2 0x1e5c3c887931646 0xb615981f705ba 0x1d943af83970e99) (w 0xa437c87590ec2 0x2e41598211005a 0x42c0214033815e 0x1754021803301ae)))) (q (q (q (w 0x1ec2019c59b164a 0x1d5c3f3871300da 0x2c02184010066 0x5600a8017004e) (w 0x8442ee802d0051 0xf6419780aa8053 0xa430186111036 0x1072014c0b1015e)) (q (w 0xe1c2138887154e 0x11e40c384570b1a 0xdec058802901ae 0x2c4c1e085bb07fa) (w 0x10c00a8aa116e2 0x28e400b80270016 0x161c06685ba8017 0x21440298118802b))) (q (q (w 0x5d40d140278b36 0x4c441d40298512 0x7c5448ad90086 0x3b414282250b22) (w 0x21429f826b050e 0x66c06e813d032e 0x5c00a800d08f6 0x2d4a00fc00b0052)) (q (w 0x2b62016c7030c8a 0xb409781270752 0x2e40c180850566 0x65400b8015012e) (w 0xb6005801f0052 0x6c354802b0d2d 0xacc01a82dd0416 0x8440ca800d015e))))))))) (q (q (q (q (q (q (q (q (w 0x5459285d50052 0x3c401389168057 0xac06b8067036e 0xb400f8017002a) (w 0x118c34e40278016 0x6a43f7402b81ae 0x155c33886490056 0x1ec43f488f1164a)) (q (w 0x5c00a800d004e 0x69c0e740278016 0xb4c0ab81d501e2 0x14fc09985250306) (w 0x7c0ca8027019a 0x2c00b847b0052 0x12c43d9400b9472 0x1f742f887ba802f))) (q (q (w 0x144129401f900e 0x21441bd89df1486 0x222459286230b36 0x5c2ab864910be) (w 0x5da013cb250ca2 0x44a012caa9004a 0x4e40df402b805e 0x11d402e8199005b)) (q (w 0x202c40887bf1506 0x11f40b088150fc2 0x217c444859b10a2 0xbe2c285570c92) (w 0x70406785a10191 0x1324591843712e6 0x129c521805d09ae 0x1f543ee87d90fb6)))) (q (q (q (w 0x188c2cd88510f5e 0x217c4448b250ca2 0x2e7c31040338b0a 0xdec00f880c806b) (w 0x7200fc585006a 0x914288812d0946 0x2e8c4b584750386 0xe043db8b9f0f72)) (q (w 0x11f40b08017004e 0x18ec59286710ca2 0x39c21685c10aae 0x20340cc81be803b) (w 0x39c00e80110f76 0x5841e5824b01c6 0x19242cd885108fa 0xd941ea403b8aae))) (q (q (w 0x38c073841107b2 0x11c41c780b10bda 0x7c0a2803b0086 0x17042168a610632) (w 0x192401780230066 0x2144311860f0c36 0x2c9442f85571696 0x161423e81610b36)) (q (w 0x96c18a849c803f 0x131421488db06c6 0x1efc4ef8a431676 0x214439487e11016) (w 0x217c44486230b36 0x194400b85570c76 0xc7433e402f964a 0x1f642538a43011a))))) (q (q (q (q (w 0x18ec31187af0e1e 0x166c2ee82df0aae 0x32c5928651002e 0x67413d802f0046) (w 0x166c59285dd0c46 0x2f41e5816108e6 0x14c59486228047 0x103c205806f08de)) (q (w 0x115a017c37b01ae 0x214c51084070136 0x1bc0c9805308d2 0x2ef401583e08077) (w 0x1a0c05084588057 0x2f0a02ec3e507f6 0x58401281d30056 0xc0238044804b))) (q (q (w 0xec001c05d004a 0x1f843df837b005e 0x2e42012c0bd02c2 0x2f40bc82b306ee) (w 0xac06b80028057 0x8c012852d168a 0x2c00f81471696 0x1ebc05f8c1a8007)) (q (w 0x290c20385fe8047 0x2e4c011852d0f7e 0x221c311885f16ea 0x1634410858f11f2) (w 0x2d2c00180430372 0x1ba001c4ab0016 0x45c08d80d700a6 0x1ebc107869a8047)))) (q (q (q (w 0x4a40c640258c86 0xb040cc8a430272 0x20443df8a8313be 0x188c2cd88510e52) (w 0x190c5928651002e 0xe045cf81728057 0x10b418c837b005f 0x9401588e10b82)) (q (w 0x194431180bd002e 0x963218b250ce2 0xba01dc3eb0f5d 0xac01385c1085a) (w 0x2c943388651002e 0xe244ab402b8c86 0x20340cc8b3b085a 0x1c843fc87bb102a))) (q (q (w 0xe41f4803b0056 0x11e405885ed03b2 0x214431180250086 0x190c5a5859b164a) (w 0x28e4005801f0006 0x96c50b83e08007 0x674021809b13c6 0x18ec3c481b90046)) (q (w 0x166c2ab85dd10a2 0x1fbc0b0852d08e6 0xc3e987e70eae 0x13c1cb401f8016) (w 0x6fc47887ef0cd6 0x2bd416081990272 0x214432482df0f62 0x166c2ab87890bba)))))) (q (q (q (q (q (w 0x1d5c00f87e90546 0x1f4c38987e30fd6 0xe51c800b0006 0x204454184750059) (w 0xb042ab86491016 0x7e2c2859b10a2 0x8e3dc81911485 0x66c15980d70165)) (q (w 0x37409e8196804b 0x2d412f81548057 0xdec59d83010e86 0x20143ed87b90f96) (w 0x188c2cd88510e3a 0x217c30d860f1112 0x16145928651002e 0xbe01987e0805b))) (q (q (w 0xd412589730039 0x19441e587bf173e 0xc1400f401d964a 0x741bd8a2b038e) (w 0xbc2ab864908ea 0x161459286230046 0x1edc0138094803b 0x762c2802f003a)) (q (w 0x8445d180250825 0x1eb42bc8b59006a 0x64094401f8b0a 0x4140c6813900a2) (w 0xcd40e382c11486 0x5c00f837b13be 0x222430d86490cbe 0x214431186510ce2)))) (q (q (q (w 0x228400e802d005e 0x166c592885f0aae 0x5840058585001a 0x6fa00bc00308fa) (w 0xb0419a84750786 0x155c2c788890c92 0x2bd43d8836d0272 0x5c3f387d30fd2)) (q (w 0x161423e81611472 0x14c04c40178016 0x1e1c08c82dd0033 0x18942ee88510afe) (w 0xacc47d8a430c5e 0x84063801b01ae 0x41c02681930266 0x2fb200ec00d019a))) (q (q (w 0x35c15988fb10b6 0xac0c481330042 0x6bc07980c1070e 0x41c005801d08f6) (w 0x760018017001a 0x162416e801901bd 0x35c159857f0bae 0x4cc01080c70036)) (q (w 0x34066804d0326 0x62408885708033 0xe1c06e81570256 0x2bec06380c1025e) (w 0x1fa408081af01e6 0x1f4c3c4801908f6 0x334014800b003a 0xc00b800d020e))))) (q (q (q (q (w 0x153416d40039472 0x78402c81e28017 0x154349400d8406 0x1403a823e802f) (w 0x522002c19b03be 0x1e3a00cc1c31432 0x228c0064017802e 0x17c002800d8aae)) (q (w 0x10541598275046e 0x26dc111803105be 0x19442ea80170406 0x162ab88a3164a) (w 0x1d643a683990d1d 0x1f22002c0050df2 0x239c40587bf0162 0x1c5bd85290eca))) (q (q (w 0x1dc4054005800a 0xe64352401b900a 0x763c987f90e42 0x28e40018005060e) (w 0x740068016800b 0xc00281b30336 0x6cc0cd807e801b 0x343b085571146)) (q (w 0x2ae2006c003000a 0x2dec0d980b10336 0x202c0b68529000e 0xc002800d0a52) (w 0x28e400685290eca 0x163c5188118800b 0xc00280d710be 0x2acc279811c801b)))) (q (q (q (w 0x2a6c0b680b100c6 0x2dec40587650f7e 0xc0068529000e 0xf62002c00501ae) (w 0x6458540078606 0x3610182df03c2 0x5e0a281430e01 0x9d412d808703cd)) (q (w 0x109c0c286d68033 0x1d14521843f065e 0x26da00ec62f0c06 0x1774101885d00ee) (w 0x7e59286510b36 0x277c16b809b144d 0x26b2011c37b135a 0x96031859b076e))) (q (q (w 0x62c1a5841b1339 0x43c02480f906c2 0x2f0c0d081b5029a 0xc0b3847d026a) (w 0x27c3c24027800a 0x1e4c3c18a4b0f12 0x405488da8053 0x30c05785a301ae)) (q (w 0x17c2da819b0386 0x1eb411b816900b6 0xacc01284150346 0x88c4db820304e6) (w 0x659286510956 0xef408c80410125 0x1fac3e688071276 0x43fc8b650f76))))))) (q (q (q (q (q (q (w 0x22242d880170052 0x642f859b0b1e 0x18c1c586031789 0x1e5c47387ef0fa2) (w 0x1ca440088150f7e 0xc00085291016 0x92000c027000a 0x3ba012c2030b0e)) (q (w 0xe9439189bd0a22 0x2b8c493838303de 0x88c4db849108ea 0x1ec43dc8b251142) (w 0x1edc3d987070f7e 0x140418203004a 0x9600085870006 0x35c2b080370811))) (q (q (w 0xe6c311817d0b1e 0x259c17c885f077a 0x1c843fc85870f9a 0x203440a87bb16ca) (w 0xf1c17084ac804f 0x173c1cd86cb1102 0x442b5885f077a 0x1c843fc85870006)) (q (w 0x20343f588150f76 0x945b287eb004e 0x60008003000a 0x7f413f872305b5) (w 0x1fe2002c00903f2 0x462418485013a 0x68a000ca390001 0x29dc35d40258516)))) (q (q (q (w 0xc04003402795e2 0x1d5c09086b28053 0x5c2015c8bb08c2 0x1e0c3c780a102da) (w 0x2bc4455402d8e9a 0xb435b402f81a2 0x250c0318026805b 0x80c2ea86b1114e)) (q (w 0x35c0c7403190ba 0xc42581190136 0xc0318001020e 0x1d42019c001020e) (w 0x1d9201ac6bb04f6 0x2bfc4808a2d003a 0x21742ee8063114a 0x1aec0178750806f))) (q (q (w 0x17544108223006e 0xc016803110ba 0xbe00080bd1602 0x2f3c0a3808b04e1) (w 0x1e0c35b8bf1084e 0x2c0400187890e9a 0x9ba018c001017a 0x20844808a2d0c46)) (q (w 0x4001884b0e76 0x17bc10289e2806f 0x9ec58d4039873e 0x26c01c8459163e) (w 0x18c1018001006e 0x2f4101813f0006 0xc401a80030002 0x22017cb01005e))))) (q (q (q (q (w 0x160431181c10ace 0x2840b68821160a 0xb433c827d04ee 0x1adc3cb8a4b0f1e) (w 0x1e2c3c4874d0f06 0x202a004cb010e02 0x5b436387f1000a 0x18c3588171145a)) (q (w 0x212c41086230baa 0x1acc0028764805b 0x119401687590eae 0x208445185d50c46) (w 0x18c358884b0b1a 0x18bc2a18940800b 0x1efc0a580890016 0x1aec3a88af10f6e))) (q (q (w 0xc00080050f62 0x9ec01486c68017 0x249c45985690006 0x1acc090875c8053) (w 0x212c2c580290eae 0x2c01a80298006 0x2401780430d7a 0xf8a005c0031602)) (q (w 0xe7c0c087030356 0x14b40b38787035a 0x41c147885f0f0a 0x163c3c780030002) (w 0x1e2435b8a4b0066 0x2c00080c70006 0x66c010402d9602 0x56c0b482d303ce)))) (q (q (q (w 0x3dc0a0815902ba 0x692017c0030002 0x79c0b480f5029a 0xacc09981530336) (w 0x1754017827305b6 0xcc2c688211146 0xc000810700c6 0x2e0058b01005a)) (q (w 0xe8a004c0090005 0x1600289ad04f6 0x7e40fe8019001d 0x1b242cd813f0b62) (w 0x1b0c35686cf0746 0x29c05080ad15fe 0xc0318001000a 0x12c0918754800b))) (q (q (w 0x143598aa10eae 0xb1c00740058002 0x1efc01a83c10c16 0x1c1c35d875115e2) (w 0x2c00080050f66 0x160048b010006 0xa42dd82110055 0x10c0018063135a)) (q (w 0x16c009400f8d7a 0x9c24785c3114e 0x1d44578803505b2 0x3c3d987070d76) (w 0xc00280430d7a 0x160048b010016 0x5442f858f0065 0x16580800b000a)))))) (q (q (q (q (q (w 0x166a004cb4b0ead 0x441a1400b8112 0x3e592859b0ca2 0x28d4216803d0b81) (w 0x1944295878b0002 0x13243c38c1f0ce2 0x1eda009c7970f22 0x42cd89ad0112)) (q (w 0xfcc40540158006 0x400580028033 0x1fac10186088017 0x9e3c48a2d1226) (w 0xa645480590d61 0x201c2f6882b10b1 0x13b2015cb65080a 0x7141bd858d11f2))) (q (q (w 0x70413a82e8805b 0x160439d817108ee 0xac05885ed02d6 0x1c843dd8a550ff2) (w 0xc000879316ca 0x74101838a8057 0x1d943b089430ea2 0x1be43ac874d0eae)) (q (w 0x1a408a8150803b 0x4002859d073e 0x18fc2b480068063 0x17b4044858b0c22) (w 0x292c3c1878f128e 0x1e05880010006 0x238c44581c3175d 0x2ce401684170b2a)))) (q (q (q (w 0x80c058806306f6 0x28c23c402d84ea 0xc41088a7006b 0x11b201bc0b10002) (w 0x2c2c2a18723070a 0x18bc01b85d515c6 0x1c1c3df86090112 0xb457887b70f66)) (q (w 0x54101802904f2 0x2c40158007004e 0x10c00184ab0002 0xc4001801d000f) (w 0x80405d8bc2803b 0x6b400080cd000a 0x76000801d02c6 0xe2c035860313c1))) (q (q (w 0x1efc031835906f6 0x80c40087290fc2 0x290c2a188d2804f 0xdec011806b1202) (w 0x292011c20300c6 0x1c1c3db8015007e 0xc0138023089a 0x2f4032800507f6)) (q (w 0x2c5c1a940158002 0x545a540238f12 0xc00080bd0046 0x540038008802b) (w 0xd2003c01d0956 0x16ac2d785690b1e 0x2605880010006 0x5740ad802105a5))))) (q (q (q (q (w 0x2ec0d28bab024a 0x8041458025016e 0x406680050006 0x382003ca39000e) (w 0xfdc18c8381076a 0x14ac4c48af7137a 0x43c98797179e 0x5636d80070f22)) (q (w 0xae4005852b0f2d 0x1e443c780150116 0x5600380010f12 0x53c07d835f089d) (w 0x16741cf862d003b 0x6c4000839d000a 0x11e406c816e8043 0x2c2c11f819f0a56))) (q (q (w 0x5c42b800d0b1e 0x242e180110baa 0x98c32d805f006e 0x10c05880890c12) (w 0x1cc413c82750042 0x2dc4108816d0406 0x11ec00085bb0032 0x7402b40218006)) (q (w 0x16741cf8069051a 0x76000839d000a 0x1754403831f1615 0x10c0588b250016) (w 0xc23d8021003a 0xf044b587be803b 0x109c19788df173e 0x9c424c82f70a1e)))) (q (q (q (w 0x141fd83f909fe 0x86000847b0006 0x2c2c0cf852b02dd 0x175400b8857001a) (w 0x9d401b80090022 0x1cc4304865b04f2 0x8440b680890406 0x42dd801916e2)) (q (w 0x7c40340098006 0x2c38c88051016 0xae401080430012 0xc00e80ff0116) (w 0x2600380150002 0x27403884a30749 0x307c24886510706 0x1d9455084c9072e))) (q (q (w 0x1d6437c87610406 0x1c3af87570e9a 0x24000875d0006 0x1e4c009878e8013) (w 0x23c005400d8f12 0x4400b801b02da 0x9d432888a300be 0x2c942ab800f04f2)) (q (w 0xc1018223136e 0x190c00080bd001f 0x2c4034011801a 0x4402180b1001e) (w 0x1c0048643001a 0x128460f80708017 0x1d9421684c90102 0x1d6400087610406)))))))) (q (w 0x11243ae80030eaa 0x2c3a687570ebe 0xba003c0070012 0x228c03180050516) (w 0xc08380330b1a 0x51c80070002 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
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
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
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
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1756 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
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
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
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
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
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
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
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
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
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
  intro h15 h31 h55 h59 h72 h79 h95 h97 h103 h112 h115 h120 h123 h124 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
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
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u126 := (R u128 (R u127 (R u124 Z3291 124) 127) 128)
  have u96 := (R u128 (R u127 (R u124 Z3297 124) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2561600 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z4151 u126 126),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1190,Z2276,Z3686⟩,⟨(R u1 Z424 1),Z1411,(R u34 (R u18 Z2551 18) 34),Z3884⟩,⟨Z680,Z1763,Z2947,(R Z3987 u96 96)⟩,⟨(R u18 Z971 18),Z2025,Z3445,(R Z4065 u96 96)⟩⟩,⟨⟨(R u65 Z117 65),Z1260,(R (R Z2325 u111 111) u125 125),Z3756⟩,⟨(R u15 Z518 15),Z1479,Z2653,(R (R Z3912 u72 72) u115 115)⟩,⟨(R u15 Z778 15),Z1824,(R u128 (R u124 Z3109 124) 128),(R Z4009 u120 120)⟩,⟨Z1032,Z2103,Z3517,Z4088⟩⟩,⟨⟨(R u1 Z212 1),(R u18 Z1303 18),Z2351,Z3799⟩,⟨Z554,Z1510,(R (R Z2750 u119 119) u125 125),(R Z3931 u112 112)⟩,⟨(R (R (R (R Z827 u72 72) u79 79) u96 96) u112 112),Z1877,Z3186,(R Z4028 u115 115)⟩,⟨(R u18 Z1077 18),(R u98 Z2152 98),Z3577,Z4114⟩⟩,⟨⟨(R u15 Z318 15),(R (R Z1366 u31 31) u59 59),(R u63 (R u15 Z2401 15) 63),Z3840⟩,⟨(R u15 Z630 15),(R u34 (R u1 Z1663 1) 34),Z2872,Z3950⟩,⟨(R u82 Z910 82),(R u98 Z1937 98),Z3324,(R Z4046 u120 120)⟩,⟨(R (R Z1151 u31 31) u55 55),(R (R Z2221 u111 111) u123 123),Z3632,(R Z4132 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4155 u115 115),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1200,Z2285,Z3716⟩,⟨(R u65 Z446 65),(R u124 Z1429 124),(R u98 (R u82 Z2577 82) 98),(R Z3896 u72 72)⟩,⟨Z698,Z1781,(R (R Z2960 u123 123) u125 125),(R Z3994 u103 103)⟩,⟨(R u18 Z983 18),Z2065,Z3462,(R (R Z4070 u96 96) u112 112)⟩⟩,⟨⟨(R u65 Z127 65),Z1267,Z2330,Z3761⟩,⟨(R u15 Z525 15),(R (R Z1495 u95 95) u125 125),(R (R Z2696 u115 115) u120 120),(R (R Z3917 u72 72) u126 126)⟩,⟨(R u15 Z782 15),(R u98 Z1839 98),(R u63 Z3125 63),(R Z4015 u126 126)⟩,⟨Z1046,(R Z2114 u97 97),Z3536,Z4097⟩⟩,⟨⟨(R u65 Z232 65),(R u82 Z1319 82),(R (R Z2376 u112 112) u126 126),Z3806⟩,⟨(R Z564 u79 79),Z1516,Z2755,Z3935⟩,⟨(R u18 (R u1 Z840 1) 18),Z1898,Z3196,(R Z4033 u126 126)⟩,⟨(R u18 Z1088 18),(R u98 Z2163 98),Z3589,(R Z4118 u115 115)⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),Z1381,Z2450,Z3861⟩,⟨(R u15 Z634 15),(R u34 Z1723 34),(R (R Z2881 u55 55) u64 64),Z3954⟩,⟨Z917,Z1971,Z3333,Z4051⟩,⟨Z1156,Z2228,Z3639,(R Z4136 u112 112)⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z4161 u126 126),Z88,Z88⟩,Z1235,Z2297,Z3724⟩,⟨(R u65 Z452 65),Z1447,Z2597,(R Z3902 u72 72)⟩,⟨Z722,Z1799,Z2971,Z3998⟩,⟨(R u82 Z999 82),Z2077,Z3467,(R Z4074 u96 96)⟩⟩,⟨⟨(R Z162 u2 2),Z1277,Z2335,Z3765⟩,⟨(R u15 Z531 15),(R (R Z1499 u95 95) u125 125),(R Z2721 u55 55),Z3922⟩,⟨(R u15 Z786 15),Z1854,(R u63 Z3135 63),(R Z4019 u96 96)⟩,⟨Z1058,(R u34 Z2125 34),Z3543,(R (R Z4105 u103 103) u112 112)⟩⟩,⟨⟨(R u65 Z239 65),(R u82 Z1332 82),(R u63 Z2385 63),Z3826⟩,⟨Z615,Z1534,Z2762,Z3941⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1906 34),(R Z3200 u64 64),(R Z4038 u103 103)⟩,⟨(R u82 Z1107 82),Z2179,Z3602,(R Z4123 u126 126)⟩⟩,⟨⟨Z377,(R (R Z1393 u95 95) u123 123),(R Z2460 u64 64),Z3873⟩,⟨Z652,(R u98 Z1737 98),Z2922,Z3958⟩,⟨Z938,(R Z1984 u55 55),Z3341,(R Z4056 u112 112)⟩,⟨(R (R Z1179 u95 95) u119 119),(R Z2247 u60 60),Z3661,(R Z4141 u115 115)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1248,Z2307,Z3738⟩,⟨(R Z510 u66 66),(R Z1469 u31 31),(R (R Z2616 u55 55) u59 59),(R Z3907 u72 72)⟩,⟨(R (R u15 Z748 15) u31 31),(R u34 Z1810 34),(R u124 Z2994 124),(R Z4005 u115 115)⟩,⟨(R u82 Z1012 82),Z2091,Z3493,(R Z4079 u103 103)⟩⟩,⟨⟨(R u1 Z205 1),Z1286,Z2342,Z3787⟩,⟨Z542,Z1503,Z2732,Z3926⟩,⟨Z793,Z1868,(R u63 Z3139 63),Z4024⟩,⟨Z1069,(R u34 Z2134 34),Z3559,(R Z4109 u103 103)⟩⟩,⟨⟨Z310,Z1344,(R u63 Z2394 63),Z3831⟩,⟨(R u15 Z619 15),(R (R Z1628 u31 31) u64 64),Z2778,Z3945⟩,⟨(R u82 Z903 82),(R u34 Z1917 34),Z3317,Z4042⟩,⟨(R u82 Z1120 82),(R Z2196 u59 59),Z3617,(R Z4127 u115 115)⟩⟩,⟨⟨(R u1 Z417 1),Z1399,Z2513,Z3880⟩,⟨Z664,Z1751,(R Z2934 u59 59),Z3983⟩,⟨Z960,Z2016,Z3424,Z4060⟩,⟨Z1184,Z2258,Z3680,(R Z4145 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z4152 u126 126),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1191,Z2282,Z3688⟩,⟨(R u65 Z440 65),(R Z1418 u60 60),(R u34 (R u18 Z2557 18) 34),Z3885⟩,⟨Z690,Z1764,Z2948,(R Z3988 u96 96)⟩,⟨(R u18 Z972 18),Z2028,Z3452,(R (R Z4067 u96 96) u103 103)⟩⟩,⟨⟨(R u65 Z118 65),Z1262,(R (R Z2326 u111 111) u125 125),Z3758⟩,⟨(R u15 Z519 15),Z1481,Z2654,(R Z3913 u72 72)⟩,⟨(R u15 Z779 15),(R u98 Z1827 98),(R u128 (R u124 Z3110 124) 128),(R Z4010 u120 120)⟩,⟨Z1038,Z2106,Z3521,(R Z4091 u115 115)⟩⟩,⟨⟨(R u1 Z213 1),(R u18 Z1305 18),Z2354,Z3800⟩,⟨Z558,Z1512,(R Z2751 u125 125),Z3932⟩,⟨(R u18 (R u1 Z833 1) 18),Z1886,Z3187,Z4029⟩,⟨(R u18 Z1081 18),(R u98 Z2154 98),Z3578,(R Z4115 u112 112)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z1367 u31 31) u59 59),(R u63 (R u15 Z2402 15) 63),Z3848⟩,⟨(R u15 Z631 15),(R u34 (R u1 Z1666 1) 34),Z2875,Z3951⟩,⟨(R u82 Z912 82),(R u98 Z1948 98),Z3325,Z4047⟩,⟨(R (R Z1153 u31 31) u55 55),(R (R Z2222 u111 111) u123 123),Z3633,(R Z4133 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4157 u115 115) u126 126),(R u65 Z29 65),(R u65 Z29 65)⟩,Z1202,Z2286,Z3719⟩,⟨(R u65 Z447 65),(R u124 Z1430 124),(R u98 (R u82 Z2583 82) 98),(R Z3899 u72 72)⟩,⟨Z704,(R (R (R Z1793 u97 97) u103 103) u115 115),(R (R Z2961 u123 123) u125 125),Z3995⟩,⟨(R u18 Z985 18),Z2067,Z3463,(R Z4071 u96 96)⟩⟩,⟨⟨(R u65 Z128 65),Z1268,Z2331,Z3762⟩,⟨Z528,(R (R Z1496 u95 95) u125 125),Z2700,Z3918⟩,⟨(R u15 Z783 15),(R u98 Z1841 98),(R u63 Z3126 63),(R Z4016 u126 126)⟩,⟨Z1048,(R Z2115 u97 97),Z3539,(R Z4101 u126 126)⟩⟩,⟨⟨(R u65 Z233 65),(R u82 Z1323 82),(R (R Z2378 u112 112) u126 126),Z3813⟩,⟨Z588,Z1519,Z2756,(R Z3936 u120 120)⟩,⟨(R u82 (R u65 Z859 65) 82),(R (R Z1900 u97 97) u103 103),Z3197,Z4034⟩,⟨(R u18 Z1089 18),Z2170,Z3591,Z4119⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),(R (R Z1389 u95 95) u123 123),(R Z2456 u64 64),Z3865⟩,⟨Z643,(R u34 (R Z1729 u2 2) 34),(R (R Z2883 u55 55) u64 64),(R Z3955 u115 115)⟩,⟨Z922,(R Z1979 u55 55),Z3335,(R Z4053 u103 103)⟩,⟨(R Z1176 u95 95),Z2230,Z3641,(R (R Z4137 u112 112) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R Z4162 u120 120),(R u1 Z89 1),(R u1 Z89 1)⟩,Z1236,Z2299,Z3726⟩,⟨Z455,Z1453,Z2598,(R (R Z3903 u72 72) u96 96)⟩,⟨(R u15 Z729 15),(R u34 Z1800 34),Z2972,(R Z3999 u112 112)⟩,⟨(R u82 Z1000 82),Z2080,Z3488,(R (R Z4075 u96 96) u120 120)⟩⟩,⟨⟨Z175,Z1280,Z2337,Z3773⟩,⟨Z532,Z1500,(R Z2722 u55 55),Z3923⟩,⟨(R u15 Z787 15),Z1855,(R u63 Z3136 63),Z4020⟩,⟨Z1063,(R u34 Z2128 34),Z3545,(R Z4106 u103 103)⟩⟩,⟨⟨Z300,(R u82 Z1334 82),(R u63 Z2388 63),Z3827⟩,⟨Z616,(R (R Z1552 u96 96) u126 126),Z2767,Z3942⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1910 34),(R Z3201 u64 64),Z4039⟩,⟨(R u82 Z1109 82),(R Z2191 u59 59),Z3613,(R Z4124 u112 112)⟩⟩,⟨⟨Z378,Z1394,Z2488,Z3874⟩,⟨Z653,(R u98 Z1739 98),Z2931,(R Z3960 u126 126)⟩,⟨Z940,Z2011,Z3351,Z4057⟩,⟨(R (R Z1180 u95 95) u119 119),(R u124 Z2252 124),Z3663,(R Z4142 u115 115)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1251,Z2320,Z3739⟩,⟨Z512,(R Z1470 u31 31),(R (R Z2619 u55 55) u59 59),(R Z3908 u72 72)⟩,⟨(R (R u15 Z749 15) u31 31),(R u34 Z1811 34),(R u124 Z2995 124),(R Z4006 u115 115)⟩,⟨Z1023,Z2093,Z3495,Z4081⟩⟩,⟨⟨(R u1 Z206 1),(R u18 Z1290 18),Z2343,Z3789⟩,⟨Z546,Z1504,Z2745,(R Z3928 u103 103)⟩,⟨Z794,Z1872,(R u63 Z3140 63),(R Z4025 u112 112)⟩,⟨Z1070,(R u98 Z2145 98),Z3560,(R (R Z4110 u103 103) u120 120)⟩⟩,⟨⟨(R u15 Z314 15),Z1349,(R u63 Z2396 63),Z3832⟩,⟨(R u15 Z620 15),(R (R Z1629 u31 31) u64 64),Z2789,(R Z3946 u96 96)⟩,⟨(R u82 Z906 82),(R u34 Z1918 34),Z3318,Z4043⟩,⟨Z1129,Z2200,Z3618,Z4128⟩⟩,⟨⟨(R u1 Z420 1),Z1400,(R (R Z2537 u97 97) u115 115),Z3881⟩,⟨(R Z665 u79 79),Z1752,(R Z2935 u59 59),Z3984⟩,⟨(R Z966 u115 115),Z2019,Z3434,(R Z4061 u120 120)⟩,⟨Z1186,(R u124 Z2259 124),Z3682,(R Z4146 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R Z4153 u115 115),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1192,Z2283,Z3703⟩,⟨(R u65 Z441 65),Z1423,(R u34 (R u18 Z2560 18) 34),Z3886⟩,⟨Z694,Z1765,Z2958,Z3991⟩,⟨(R u18 Z981 18),Z2031,Z3456,(R Z4068 u96 96)⟩⟩,⟨⟨(R u65 Z125 65),Z1264,(R (R Z2328 u111 111) u125 125),Z3759⟩,⟨Z522,Z1490,(R Z2671 u60 60),(R (R Z3914 u72 72) u120 120)⟩,⟨(R u15 Z780 15),(R u98 Z1828 98),(R u128 (R u124 Z3116 124) 128),Z4011⟩,⟨Z1039,Z2109,Z3524,Z4093⟩⟩,⟨⟨(R u65 Z226 65),(R u18 Z1306 18),Z2362,Z3801⟩,⟨(R Z559 u79 79),Z1513,(R (R Z2752 u119 119) u125 125),Z3933⟩,⟨(R u18 (R u1 Z836 1) 18),Z1887,Z3194,(R Z4030 u120 120)⟩,⟨(R u18 Z1083 18),(R u98 Z2160 98),Z3579,Z4116⟩⟩,⟨⟨Z323,Z1369,Z2446,Z3849⟩,⟨(R u15 Z632 15),(R u34 (R u1 Z1668 1) 34),Z2878,(R Z3952 u112 112)⟩,⟨(R u82 Z914 82),Z1962,Z3327,(R Z4049 u126 126)⟩,⟨(R (R Z1154 u31 31) u55 55),Z2223,Z3635,(R Z4134 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4158 u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1205,Z2295,Z3721⟩,⟨(R u65 Z449 65),(R u124 Z1436 124),(R u98 (R u82 Z2586 82) 98),(R Z3900 u72 72)⟩,⟨Z713,(R (R (R Z1795 u97 97) u103 103) u115 115),(R (R Z2964 u123 123) u125 125),Z3996⟩,⟨(R u82 Z997 82),Z2068,Z3464,(R Z4072 u96 96)⟩⟩,⟨⟨(R u65 Z129 65),Z1273,Z2332,Z3763⟩,⟨(R u15 Z529 15),(R (R Z1497 u95 95) u125 125),Z2706,Z3920⟩,⟨(R u15 Z784 15),Z1850,(R u63 Z3127 63),Z4017⟩,⟨Z1051,(R u34 Z2119 34),Z3540,(R Z4103 u103 103)⟩⟩,⟨⟨(R u65 Z237 65),(R u82 Z1325 82),(R (R Z2379 u112 112) u126 126),Z3816⟩,⟨Z590,Z1525,Z2757,Z3937⟩,⟨(R u82 (R u65 Z862 65) 82),(R (R Z1901 u97 97) u103 103),(R Z3198 u64 64),(R Z4035 u96 96)⟩,⟨(R u18 Z1094 18),Z2172,Z3595,(R Z4120 u120 120)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R (R Z1390 u95 95) u123 123),(R Z2458 u64 64),Z3866⟩,⟨Z650,(R u98 Z1735 98),(R (R Z2884 u55 55) u64 64),Z3956⟩,⟨Z935,(R Z1982 u55 55),Z3337,Z4054⟩,⟨(R (R Z1177 u95 95) u119 119),Z2236,Z3644,(R Z4138 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R (R Z4164 u120 120) u126 126),(R u1 Z99 1),(R u1 Z99 1)⟩,Z1242,Z2300,Z3733⟩,⟨Z486,Z1455,Z2610,(R Z3904 u72 72)⟩,⟨(R u15 Z735 15),(R u34 Z1801 34),(R Z2989 u60 60),(R Z4000 u112 112)⟩,⟨(R u82 Z1007 82),Z2086,Z3489,(R Z4076 u96 96)⟩⟩,⟨⟨Z176,Z1282,Z2339,Z3774⟩,⟨Z536,Z1501,(R Z2724 u55 55),Z3924⟩,⟨Z790,Z1866,(R u63 Z3137 63),(R Z4022 u103 103)⟩,⟨Z1064,(R u34 Z2131 34),Z3546,(R Z4107 u103 103)⟩⟩,⟨⟨(R u15 Z308 15),Z1341,(R u63 Z2390 63),Z3829⟩,⟨Z617,Z1617,Z2768,Z3943⟩,⟨(R u82 Z901 82),(R u34 Z1911 34),(R u63 Z3239 63),Z4040⟩,⟨(R u82 Z1113 82),(R Z2193 u59 59),Z3614,Z4125⟩⟩,⟨⟨Z406,Z1395,Z2499,Z3875⟩,⟨Z654,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2932,Z3981⟩,⟨Z948,Z2013,Z3385,Z4058⟩,⟨(R (R Z1181 u95 95) u119 119),Z2253,Z3665,Z4143⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1254,(R (R Z2323 u111 111) u125 125),Z3745⟩,⟨(R u15 Z513 15),(R Z1471 u31 31),(R (R Z2620 u55 55) u59 59),(R (R Z3909 u72 72) u112 112)⟩,⟨(R (R u15 Z750 15) u31 31),(R u34 Z1813 34),(R Z3016 u126 126),Z4007⟩,⟨Z1025,Z2096,Z3496,Z4083⟩⟩,⟨⟨(R u1 Z207 1),(R u18 Z1299 18),Z2344,Z3791⟩,⟨Z547,Z1507,(R (R Z2747 u119 119) u125 125),Z3929⟩,⟨Z796,Z1874,Z3149,Z4026⟩,⟨Z1072,(R u98 Z2148 98),Z3572,(R Z4111 u103 103)⟩⟩,⟨⟨(R u15 Z315 15),(R (R Z1363 u31 31) u59 59),(R u63 (R u15 Z2398 15) 63),Z3835⟩,⟨(R u15 Z621 15),(R (R Z1630 u31 31) u64 64),(R (R Z2805 u120 120) u126 126),Z3947⟩,⟨(R u82 Z907 82),(R u34 Z1922 34),Z3319,(R Z4044 u115 115)⟩,⟨Z1135,(R (R Z2217 u111 111) u123 123),Z3619,(R Z4129 u120 120)⟩⟩,⟨⟨(R u1 Z421 1),Z1402,(R (R Z2538 u97 97) u115 115),Z3882⟩,⟨(R Z666 u79 79),Z1754,(R Z2938 u59 59),Z3985⟩,⟨(R Z967 u115 115),Z2020,Z3437,Z4062⟩,⟨Z1187,(R u124 Z2265 124),Z3683,Z4147⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4154 u115 115) u120 120),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1197,Z2284,Z3706⟩,⟨(R u65 Z443 65),(R u124 Z1424 124),(R u34 (R u18 Z2561 18) 34),(R Z3895 u72 72)⟩,⟨Z695,Z1768,(R (R Z2959 u123 123) u125 125),(R Z3993 u103 103)⟩,⟨(R u18 Z982 18),Z2064,Z3460,(R Z4069 u96 96)⟩⟩,⟨⟨(R u65 Z126 65),Z1265,Z2329,Z3760⟩,⟨(R u15 Z524 15),(R Z1494 u95 95),(R Z2673 u60 60),(R Z3915 u72 72)⟩,⟨(R u15 Z781 15),(R u98 Z1829 98),(R u124 (R Z3121 u123 123) 124),Z4012⟩,⟨Z1044,(R Z2112 u97 97),Z3525,(R Z4095 u120 120)⟩⟩,⟨⟨(R u65 Z231 65),(R u82 Z1316 82),Z2364,Z3803⟩,⟨(R Z560 u79 79),Z1515,Z2753,(R Z3934 u115 115)⟩,⟨(R u18 (R u1 Z838 1) 18),Z1888,Z3195,Z4031⟩,⟨(R u18 Z1087 18),(R u98 Z2161 98),Z3582,Z4117⟩⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),Z1370,Z2448,Z3854⟩,⟨(R u15 Z633 15),(R u34 (R u1 Z1669 1) 34),(R (R Z2880 u55 55) u64 64),Z3953⟩,⟨(R u82 (R Z916 u66 66) 82),Z1965,Z3328,(R Z4050 u96 96)⟩,⟨(R (R Z1155 u31 31) u55 55),Z2224,Z3637,(R (R Z4135 u112 112) u115 115)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4159,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R (R (R Z1234 u72 72) u96 96) u120 120),Z2296,Z3722⟩,⟨(R u65 Z450 65),(R u124 Z1440 124),(R u98 (R u82 Z2587 82) 98),(R Z3901 u72 72)⟩,⟨Z716,(R (R (R Z1798 u97 97) u103 103) u115 115),Z2965,Z3997⟩,⟨(R u82 Z998 82),Z2076,Z3465,(R (R Z4073 u96 96) u115 115)⟩⟩,⟨⟨(R u65 Z130 65),Z1274,Z2333,Z3764⟩,⟨(R u15 Z530 15),(R Z1498 u125 125),Z2719,Z3921⟩,⟨(R u15 Z785 15),Z1852,(R u63 Z3128 63),Z4018⟩,⟨Z1053,(R u34 Z2122 34),Z3542,(R Z4104 u103 103)⟩⟩,⟨⟨(R u65 Z238 65),(R u82 Z1331 82),(R (R Z2381 u112 112) u126 126),Z3823⟩,⟨Z614,Z1532,Z2761,(R Z3939 u126 126)⟩,⟨(R u82 (R u65 Z864 65) 82),Z1905,(R Z3199 u64 64),Z4036⟩,⟨(R u82 Z1103 82),Z2174,Z3596,Z4121⟩⟩,⟨⟨Z361,(R (R Z1392 u95 95) u123 123),(R Z2459 u64 64),Z3868⟩,⟨Z651,(R u98 Z1736 98),Z2912,(R Z3957 u120 120)⟩,⟨Z937,(R Z1983 u55 55),Z3339,Z4055⟩,⟨(R Z1178 u119 119),Z2241,Z3654,(R (R Z4140 u112 112) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R Z4166 u126 126),(R u1 Z100 1),(R u1 Z100 1)⟩,Z1247,Z2302,Z3735⟩,⟨Z497,Z1464,(R (R Z2615 u55 55) u59 59),(R (R Z3906 u72 72) u103 103)⟩,⟨(R (R u15 Z747 15) u31 31),(R u34 Z1802 34),(R Z2991 u60 60),Z4002⟩,⟨(R u82 Z1009 82),Z2089,Z3491,(R (R Z4078 u96 96) u126 126)⟩⟩,⟨⟨Z194,Z1285,Z2341,Z3784⟩,⟨Z541,Z1502,(R Z2726 u55 55),(R Z3925 u96 96)⟩,⟨Z792,Z1867,(R u63 Z3138 63),Z4023⟩,⟨Z1065,(R u34 Z2132 34),Z3553,(R (R Z4108 u103 103) u115 115)⟩⟩,⟨⟨(R u15 Z309 15),Z1343,(R u63 (R u15 Z2392 15) 63),Z3830⟩,⟨Z618,Z1623,Z2776,Z3944⟩,⟨(R u82 Z902 82),(R u34 Z1916 34),(R (R u63 (R (R (R Z3247 u31 31) u55 55) u59 59) 63) u64 64),(R Z4041 u112 112)⟩,⟨(R u82 Z1115 82),(R Z2195 u59 59),Z3615,Z4126⟩⟩,⟨⟨(R u1 Z411 1),Z1397,Z2511,Z3879⟩,⟨Z663,Z1746,(R Z2933 u59 59),Z3982⟩,⟨Z951,Z2014,Z3397,(R Z4059 u115 115)⟩,⟨Z1182,(R u124 Z2257 124),Z3670,Z4144⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1259,(R Z2324 u111 111),Z3749⟩,⟨(R u15 Z517 15),(R Z1473 u31 31),Z2647,(R Z3911 u72 72)⟩,⟨Z777,(R u34 Z1814 34),(R u128 (R u124 Z3108 124) 128),Z4008⟩,⟨Z1027,Z2102,Z3505,(R Z4085 u112 112)⟩⟩,⟨⟨(R u1 Z211 1),(R u18 Z1302 18),Z2345,Z3792⟩,⟨Z548,Z1509,(R (R Z2748 u119 119) u125 125),Z3930⟩,⟨Z797,Z1875,Z3185,Z4027⟩,⟨Z1076,(R u98 Z2151 98),Z3575,(R (R Z4113 u103 103) u126 126)⟩⟩,⟨⟨(R u15 Z317 15),(R (R Z1364 u31 31) u59 59),(R u63 Z2399 63),Z3837⟩,⟨(R u15 Z622 15),(R (R Z1631 u31 31) u64 64),Z2871,(R Z3949 u103 103)⟩,⟨(R u82 Z909 82),(R u98 Z1936 98),Z3321,Z4045⟩,⟨Z1141,(R (R Z2219 u111 111) u123 123),Z3620,Z4130⟩⟩,⟨⟨(R u1 Z423 1),Z1406,Z2541,Z3883⟩,⟨Z671,Z1756,Z2946,Z3986⟩,⟨Z970,Z2021,Z3439,(R Z4064 u126 126)⟩,⟨Z1189,(R u124 Z2269 124),Z3684,Z4148⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
