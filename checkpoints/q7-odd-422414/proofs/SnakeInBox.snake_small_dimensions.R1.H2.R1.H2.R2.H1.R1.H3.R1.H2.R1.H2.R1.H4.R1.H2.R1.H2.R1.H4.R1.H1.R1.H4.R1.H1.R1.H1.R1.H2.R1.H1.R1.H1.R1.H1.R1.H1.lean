import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s2255201 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 14630469667) (lf 155655) (lf 155655)) (lf 15906349229) (lf 5973385299) (lf 16443580633)) (node (node (lf 43432789811215) (lf 123159127523406) (lf 43432789811215) (lf 43432789811215)) (lf 32439015923739) (lf 104576584825607806998102042) (lf 3522833)) (node (lf 10256632915856606773254) (lf 7047028745) (lf 133606435250403) (lf 3162443)) (node (lf 1482915) (lf 114363102478478) (lf 110016382146554406048989228) (lf 3424627))) (node (node (node (lf 4765048839) (lf 548910) (lf 4765048839) (lf 4765048839)) (lf 62125695639569) (lf 48934106587207) (lf 8255135803)) (node (node (lf 26940249612303) (lf 138552827412566) (lf 26940249612303) (lf 26940249612303)) (lf 16980091053) (lf 68725987057741) (lf 3309861)) (node (lf 50029859659787) (lf 58829979639883) (lf 1612345848116068390) (lf 3490135)) (node (lf 88859811084653856798556166) (lf 123709085573325) (lf 1974385) (lf 3441023))) (node (node (node (lf 13490266249) (lf 14630469686) (lf 13490266249) (lf 13490266249)) (lf 32439284424723) (lf 118211594469526) (lf 139104597278908)) (node (node (lf 936845489248256140) (lf 15435874405) (lf 936845489248256140) (lf 936845489248256140)) (lf 125358554317000) (lf 16980353237) (lf 3162419)) (node (lf 103364428988556) (lf 981897982156300426) (lf 132506789404841) (lf 3490145)) (node (lf 15637749927) (lf 8265082710607389065360) (lf 132506722107568) (lf 126453501706256))) (node (node (node (lf 11476885643) (lf 15435874362) (lf 11476885643) (lf 11476885643)) (lf 7852236853) (lf 1777877) (lf 3293443)) (node (node (lf 14161207443) (lf 133057014022256) (lf 14161207443) (lf 14161207443)) (lf 127007083520135) (lf 53332287299617) (lf 3244349)) (node (lf 1335331) (lf 14027432077) (lf 13355992207350703931434) (lf 3391851)) (node (lf 129204227498123) (lf 102158438002440724053245970) (lf 133605831098546) (lf 1875998)))) (node (node (node (node (lf 1335431) (lf 1335397) (lf 1335431) (lf 1335431)) (lf 26941189316623) (lf 7852466261) (lf 16376463576)) (node (node (lf 43433863536651) (lf 128656685744206) (lf 43433863536651) (lf 43433863536651)) (lf 11585104750433446215706) (lf 120410684874907) (lf 3359007)) (node (lf 117657878806662) (lf 13490512009) (lf 827491) (lf 3359055)) (node (lf 1482925) (lf 53331750412365) (lf 132507057873101) (lf 3309941))) (node (node (node (lf 10134610055) (lf 15033172014) (lf 10134610055) (lf 10134610055)) (lf 16174686381) (lf 12617996333166656897094) (lf 68727329366109)) (node (node (lf 82209907429036952849072140) (lf 126458467762266) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 614467) (lf 139103322218715) (lf 3309867)) (node (lf 10404369013426299748362) (lf 99740291179273090748661770) (lf 127558852821190) (lf 3359067)) (node (lf 126455045701766) (lf 132505178595529) (lf 62129454063665) (lf 9663922192))) (node (node (node (lf 2885804043) (lf 15435874358) (lf 2885804043) (lf 2885804043)) (lf 92487031301390908245950482) (lf 1549287205854937160) (lf 1056863)) (node (node (lf 1812127763) (lf 16108003440) (lf 1812127763) (lf 1812127763)) (lf 56630687899719) (lf 6510338135) (lf 3424567)) (node (lf 990895282450497676) (lf 5436448843) (lf 16175145161) (lf 3309923)) (node (lf 1044931881915957384) (lf 8855446076609772716176) (lf 63228563054643) (lf 138548129792016))) (node (node (node (lf 1155085) (lf 16912449594) (lf 1155085) (lf 1155085)) (lf 16443154581) (lf 1777865) (lf 3482023)) (node (lf 1220755) (lf 127008023044231) (lf 106390194929471084095471648) (lf 3350935)) (node (lf 811043) (lf 1695823) (lf 129758144315562) (lf 3178861)) (node (lf 3288703019) (lf 118211795902611) (lf 13724904574675183108148) (lf 16241279006)))) (node (node (node (node (lf 89070240874630) (lf 16107044899) (lf 89070240874630) (lf 89070240874630)) (lf 1360113478899384334) (lf 14295916693) (lf 8389615723)) (node (node (lf 43433863667727) (lf 119861129461846) (lf 43433863667727) (lf 43433863667727)) (lf 68723570860077) (lf 120960977551514) (lf 3490079)) (node (lf 118757323341960) (lf 15638143177) (lf 1876195) (lf 3539279)) (node (lf 1368103) (lf 62128917192783) (lf 130307900154029) (lf 3187075))) (node (node (node (lf 13355901063) (lf 15704342574) (lf 13355901063) (lf 13355901063)) (lf 132503030800529) (lf 119311441748167) (lf 114852675792889672658419772)) (node (node (lf 97316511015049) (lf 138553095848026) (lf 97316511015049) (lf 97316511015049)) (lf 696393) (lf 139103053766861) (lf 3440943)) (node (lf 10403094669) (lf 113813212455051) (lf 1908841) (lf 3539291)) (node (lf 2751782921) (lf 132505178595473) (lf 13577380161131920359472) (lf 9664118800))) (node (node (node (lf 5033517067) (lf 16912449590) (lf 5033517067) (lf 5033517067)) (lf 133052988022946) (lf 123709622509769) (lf 8658067553)) (node (node (lf 5570256915) (lf 16913309820) (lf 5570256915) (lf 5570256915)) (lf 56630687883271) (lf 6376087631) (lf 3178809)) (node (lf 18144022421519) (lf 7315529805) (lf 8855486620552901755048) (lf 3457383)) (node (lf 58827831877675) (lf 47834460741651) (lf 13651140116928103333938) (lf 442398))) (node (node (node (lf 11610988683) (lf 15033172035) (lf 11610988683) (lf 11610988683)) (lf 1396146674501828630) (lf 67626206978123) (lf 3178761)) (node (lf 1237015) (lf 1646665) (lf 15101296848) (lf 3227973)) (node (lf 1859747) (lf 12322848423588720623630) (lf 68727060930667) (lf 3285391)) (node (lf 7315267629) (lf 133605361377491) (lf 16443662517) (lf 442403)))) (node (node (node (node (lf 2617368583) (lf 16912449571) (lf 2617368583) (lf 2617368583)) (lf 62125695688749) (lf 14832803989) (lf 8255332443)) (node (node (lf 79174434898054) (lf 126458199326806) (lf 79174434898054) (lf 79174434898054)) (lf 1548461) (lf 53332555817037) (lf 3293473)) (node (lf 1269787) (lf 1663051) (lf 1892455) (lf 3359063)) (node (lf 56628540203047) (lf 53331750395921) (lf 139104127393965) (lf 3416479))) (node (node (node (lf 11342520455) (lf 475190) (lf 11342520455) (lf 11342520455)) (lf 32439284441139) (lf 118761685926086) (lf 139104664527037)) (node (node (lf 114910844559497) (lf 128657893703776) (lf 114910844559497) (lf 114910844559497)) (lf 1745097) (lf 15101305045) (lf 3178801)) (node (lf 12684796045) (lf 129207314800843) (lf 13282128667113555558440) (lf 3375457)) (node (lf 7046897705) (lf 132506252353737) (lf 132506789224625) (lf 117657408552976))) (node (node (node (lf 13624254603) (lf 14630469690) (lf 13624254603) (lf 13624254603)) (lf 4094074931) (lf 14564384969) (lf 3195139)) (node (node (lf 12013707411) (lf 138553901154406) (lf 12013707411) (lf 12013707411)) (lf 118211393167559) (lf 6375989279) (lf 3473723)) (node (lf 10551960966121102950414) (lf 15906480331) (lf 67627146567755) (lf 3228009)) (node (lf 58827831861259) (lf 50033618214931) (lf 133605898215603) (lf 14362001438))) (node (node (node (lf 918828891648401546) (lf 16241279043) (lf 918828891648401546) (lf 918828891648401546)) (lf 33539064487979) (lf 67626072694811) (lf 3326223)) (node (lf 30238650327047) (lf 5973352521) (lf 63229100089443) (lf 3162439)) (node (lf 827437) (lf 114912858267791) (lf 68726792478765) (lf 3482023)) (node (lf 15906218155) (lf 981902380739747986) (lf 16980549813) (lf 13825064995))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 14631067738) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 15906218125) (lf 6241820755) (lf 16376463576)) (node (node (lf 43433863553039) (lf 13825253454) (lf 43433863553039) (lf 43433863553039)) (lf 67623924883483) (lf 121510733439179) (lf 3162391)) (node (lf 10256777044238822162438) (lf 14027399367) (lf 1053968771944571042) (lf 3244363)) (node (lf 1417385) (lf 114363102445710) (lf 110016824868412175078228012) (lf 3506547))) (node (node (node (lf 10134560903) (lf 13825065006) (lf 10134560903) (lf 10134560903)) (lf 11215841098488869093392) (lf 48934106587159) (lf 2072701)) (node (node (lf 44532435656719) (lf 123159932829786) (lf 44532435656719) (lf 44532435656719)) (lf 1548465) (lf 12839492372788973043788) (lf 3326245)) (node (lf 50031738740763) (lf 50033081278475) (lf 1612345298024710182) (lf 3539287)) (node (lf 88859811120682653817520134) (lf 132505178595533) (lf 62129722695761) (lf 3473791))) (node (node (node (lf 900812294115631238) (lf 15033172022) (lf 900812294115631238) (lf 900812294115631238)) (lf 63225878470707) (lf 1777753) (lf 139104060407996)) (node (node (lf 936845489248256136) (lf 15436914790) (lf 936845489248256136) (lf 936845489248256136)) (lf 1630279) (lf 16980353229) (lf 3277107)) (node (lf 120956615032972) (lf 1053955576194228362) (lf 15638257865) (lf 3514795)) (node (lf 11879653513) (lf 8855378520966094717072) (lf 1990771) (lf 128652524994576))) (node (node (node (lf 13624369291) (lf 15704342586) (lf 13624369291) (lf 13624369291)) (lf 12685058227) (lf 15101272265) (lf 3326211)) (node (node (lf 12013756563) (lf 138554572243056) (lf 12013756563) (lf 12013756563)) (lf 127008023109831) (lf 106390194929471084095537232) (lf 3277117)) (node (lf 319523) (lf 15906611405) (lf 130307900334283) (lf 3441003)) (node (lf 94569476931722) (lf 102158438020455122562727954) (lf 2007157) (lf 15435874334)))) (node (node (node (node (lf 1204363) (lf 15436374118) (lf 1204363) (lf 1204363)) (lf 25841409253391) (lf 14564368595) (lf 1900760)) (node (node (lf 25840603750407) (lf 131955220676686) (lf 25840603750407) (lf 25840603750407)) (lf 11585104749883086422042) (lf 120960977617098) (lf 3408159)) (node (lf 10134659209) (lf 14564335817) (lf 860261) (lf 3440975)) (node (lf 1876141) (lf 62127843434573) (lf 132507057873069) (lf 3342709))) (node (node (node (lf 11208351879) (lf 827438) (lf 11208351879) (lf 11208351879)) (lf 132503030833297) (lf 12617996333166656897046) (lf 68727329366077)) (node (node (lf 82209907429036952849072136) (lf 128657491050586) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 680003) (lf 15101305051) (lf 3326251)) (node (lf 14698111123) (lf 99740291233316286277107722) (lf 127558852821158) (lf 3391835)) (node (lf 1384489) (lf 114912858284177) (lf 13577380161132188991568) (lf 9663963152))) (node (node (node (lf 5033287691) (lf 15704342582) (lf 5033287691) (lf 5033287691)) (lf 92487031319405306755432466) (lf 123709622509781) (lf 1007711)) (node (node (lf 3422740499) (lf 16241279077) (lf 3422740499) (lf 3422740499)) (lf 56630687948871) (lf 6510338127) (lf 3473719)) (node (lf 120958896734348) (lf 6241755211) (lf 16175145129) (lf 3342691)) (node (lf 1400875) (lf 1728595) (lf 13651140117479000129618) (lf 286750))) (node (node (node (lf 1207006484530044938) (lf 13825065027) (lf 1207006484530044938) (lf 1207006484530044938)) (lf 1098981675319574676) (lf 1794139) (lf 3514795)) (node (lf 1482901) (lf 963883583378350214) (lf 106390194929471083827036192) (lf 3547567)) (node (lf 1368227) (lf 44535523139655) (lf 1062978719843958954) (lf 3244397)) (node (lf 4094009387) (lf 133605361361107) (lf 13724936101521842143284) (lf 16912449566)))) (node (node (node (node (lf 1105927) (lf 16107462768) (lf 1105927) (lf 1105927)) (lf 1360112928808026126) (lf 14832836821) (lf 8389615707)) (node (node (lf 81605370651179753903570950) (lf 123159664394326) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (lf 1423205656064065580) (lf 120410617757850) (lf 3522847)) (node (lf 14496743572) (lf 14564270217) (lf 1908965) (lf 3162451)) (node (lf 30239724216359) (lf 53331750412305) (lf 139104396091597) (lf 3219847))) (node (node (node (lf 13356032135) (lf 16107044910) (lf 13356032135) (lf 13356032135)) (lf 16174686353) (lf 119311441748119) (lf 114852675792889672658288700)) (node (node (lf 114910844559503) (lf 15033213024) (lf 114910844559503) (lf 114910844559503)) (lf 696397) (lf 14832853197) (lf 3457327)) (node (lf 12684845205) (lf 129207314784459) (lf 62129454243913) (lf 3244381)) (node (lf 7046766631) (lf 132506252353741) (lf 132507057856721) (lf 9664151568))) (node (node (node (lf 9597722763) (lf 548922) (lf 9597722763) (lf 9597722763)) (lf 133052920774802) (lf 15101272279) (lf 8657969249)) (node (node (lf 5570453523) (lf 128658296356966) (lf 5570453523) (lf 5570453523)) (lf 98530627489893313900199942) (lf 6376087583) (lf 3277113)) (node (lf 17044242358287) (lf 7315628109) (lf 1925227) (lf 3506535)) (node (lf 32438747488267) (lf 63228026200147) (lf 134706483716307) (lf 475166))) (node (node (node (lf 11611021453) (lf 15435874371) (lf 11611021453) (lf 11611021453)) (lf 1396146674501730326) (lf 51133398212635) (lf 3326221)) (node (lf 30238650327059) (lf 5436416071) (lf 15101264080) (lf 3260741)) (node (lf 368681) (lf 12322848423588720590862) (lf 62129722712141) (lf 3375473)) (node (lf 7315365933) (lf 120410953375891) (lf 139104664576213) (lf 1335350)))) (node (node (node (node (lf 4764852231) (lf 16912769148) (lf 4764852231) (lf 4764852231)) (lf 26941189333009) (lf 16443416725) (lf 8255332411)) (node (node (lf 113259362508938) (lf 128657222615126) (lf 113259362508938) (lf 113259362508938)) (lf 16980091053) (lf 68725987057755) (lf 3178789)) (node (lf 32437673615379) (lf 50033081294923) (lf 57731273482279) (lf 3408215)) (node (lf 56628003266567) (lf 62128917192777) (lf 8855504637150434525356) (lf 3359103))) (node (node (node (lf 13490004103) (lf 548918) (lf 13490004103) (lf 13490004103)) (lf 63225610018867) (lf 972895731106496662) (lf 139104664395965)) (node (node (lf 792713258540826760) (lf 131956428636256) (lf 792713258540826760) (lf 792713258540826760)) (lf 1876169) (lf 139103322218701) (lf 3211569)) (node (lf 14832279693) (lf 120410416439435) (lf 13282160193960214593576) (lf 3408225)) (node (lf 7046766601) (lf 123709085524113) (lf 132506990739664) (lf 119856431841296))) (node (node (node (lf 10403045515) (lf 15033172026) (lf 10403045515) (lf 10403045515)) (lf 7852171315) (lf 1777879) (lf 3227907)) (node (node (lf 14161191059) (lf 131957099724906) (lf 14161191059) (lf 14161191059)) (lf 127007486189767) (lf 53332555800657) (lf 3506491)) (node (lf 10551960965571011592206) (lf 13758980237) (lf 13355992207901063921738) (lf 3309929)) (node (lf 90067113590792198824411146) (lf 63227757748243) (lf 134156727894226) (lf 14630469662))) (node (node (node (lf 1171471) (lf 16912449603) (lf 1171471) (lf 1171471)) (lf 33539064487963) (lf 104576584825608357357961290) (lf 3375377)) (node (lf 47830836371463) (lf 7047094345) (lf 106993846205060452603936802) (lf 3211591)) (node (lf 10773348927599370633250) (lf 113813078204559) (lf 68727060930637) (lf 3506545)) (node (lf 12685025453) (lf 1089988771796639890) (lf 16443416757) (lf 13825761358))))) (node (node (node (node (node (lf 1138823) (lf 15033172003) (lf 1138823) (lf 1138823)) (lf 26941189349415) (lf 7852433491) (lf 1999080)) (node (node (lf 25840603750411) (lf 15369617486) (lf 25840603750411) (lf 25840603750411)) (lf 11585104750433446281258) (lf 121510733439131) (lf 3211543)) (node (lf 14429642899) (lf 14564270279) (lf 1089997568963535010) (lf 3293515)) (node (lf 1482921) (lf 113813011087502) (lf 110016824881924623227781164) (lf 3539315))) (node (node (node (lf 11208302727) (lf 14362001454) (lf 11208302727) (lf 11208302727)) (lf 11216124826914660876304) (lf 48934106488855) (lf 68727732019293)) (node (node (lf 44533509398543) (lf 14630559834) (lf 44533509398543) (lf 44533509398543)) (lf 1540272) (lf 123709890978005) (lf 3211559)) (node (lf 50031738707987) (lf 58829174300683) (lf 128108608643271) (lf 3178841)) (node (lf 127004935774343) (lf 114912858316945) (lf 62129722695729) (lf 3506559))) (node (node (node (lf 1138699) (lf 827446) (lf 1138699) (lf 1138699)) (lf 63225610002451) (lf 53332287348821) (lf 1139544861982818492)) (node (node (lf 936845489248239752) (lf 15704342629) (lf 936845489248239752) (lf 936845489248239752)) (lf 47834058006599) (lf 9298167940976811344076) (lf 3309875)) (node (lf 120958896783508) (lf 1053962173263995018) (lf 15638257833) (lf 3539297)) (node (lf 15637815465) (lf 8855446076609906966672) (lf 64329148555347) (lf 131951059927056))) (node (node (node (lf 13624500363) (lf 16107044922) (lf 13624500363) (lf 13624500363)) (lf 16443154611) (lf 15101272265) (lf 3350935)) (node (node (lf 14161240211) (lf 138554706460786) (lf 14161240211) (lf 14161240211)) (lf 118211393151111) (lf 106389051217826615441096736) (lf 3309885)) (node (lf 352291) (lf 15906480269) (lf 129758144512202) (lf 3457387)) (node (lf 128654404575394) (lf 120410953392339) (lf 68727329415253) (lf 15704342558)))) (node (node (node (node (lf 1335435) (lf 15704342563) (lf 1335435) (lf 1335435)) (lf 1360113478899417126) (lf 14832804051) (lf 16376463576)) (node (node (lf 43432789794823) (lf 133054732320846) (lf 43432789794823) (lf 43432789794823)) (lf 1548349) (lf 990912328639266970) (lf 3440927)) (node (lf 14563860617) (lf 15638077641) (lf 893029) (lf 3457359)) (node (lf 1876149) (lf 53331750412361) (lf 139104127639757) (lf 3252619))) (node (node (node (lf 13355835527) (lf 1876014) (lf 13355835527) (lf 13355835527)) (lf 11879653521) (lf 12617996333166656798742) (lf 68727329235005)) (node (node (lf 79724190736521) (lf 131956025983066) (lf 79724190736521) (lf 79724190736521)) (lf 811075) (lf 139103053766869) (lf 3359023)) (node (lf 14698111115) (lf 120410416455883) (lf 127558852591782) (lf 3473755)) (node (lf 3288670247) (lf 132506252353743) (lf 13577380161132188991536) (lf 10939924496))) (node (node (node (lf 2885902347) (lf 16107044918) (lf 2885902347) (lf 2885902347)) (lf 133602810945683) (lf 14564384981) (lf 210015311839326)) (node (node (lf 5570224147) (lf 16242221170) (lf 5570224147) (lf 5570224147)) (lf 47834057990151) (lf 6510338079) (lf 3506487)) (node (lf 18144022454295) (lf 7315497035) (lf 132506789159081) (lf 3359079)) (node (lf 32438747504683) (lf 50033618231379) (lf 13651140117479000129586) (lf 1335326))) (node (node (node (lf 9731940491) (lf 14362001475) (lf 9731940491) (lf 9731940491)) (lf 30239992635415) (lf 51133398278219) (lf 3547567)) (node (lf 1745045) (lf 1035941177416278150) (lf 123709823844560) (lf 3178821)) (node (lf 1400995) (lf 44535523106831) (lf 129207784521898) (lf 3309933)) (node (lf 7315234859) (lf 120410819158163) (lf 16980549875) (lf 376867)))) (node (node (node (node (lf 2617319431) (lf 16241279011) (lf 2617319431) (lf 2617319431)) (lf 1450033) (lf 16443449557) (lf 8389615675)) (node (node (lf 113809185431691) (lf 14362124374) (lf 113809185431691) (lf 113809185431691)) (lf 1548469) (lf 1810525) (lf 3178785)) (node (lf 14496743560) (lf 15638012041) (lf 1941733) (lf 3277139)) (node (lf 56628003282983) (lf 62127843434513) (lf 139104396091565) (lf 3375485))) (node (node (node (lf 1188989886728839174) (lf 16241279022) (lf 1188989886728839174) (lf 1188989886728839174)) (lf 1080961228892078224) (lf 119311441649815) (lf 114852675792889672121417788)) (node (node (lf 97316510998665) (lf 15369764960) (lf 97316510998665) (lf 97316510998665)) (lf 11953940565911115726914) (lf 16980353243) (lf 3506479)) (node (lf 14832328853) (lf 120410282221707) (lf 62129454243881) (lf 3342685)) (node (lf 3825606697) (lf 123709085556881) (lf 132507057856689) (lf 9664225296))) (node (node (node (lf 10403029131) (lf 13825065018) (lf 10403029131) (lf 10403029131)) (lf 1482805) (lf 15101272279) (lf 3162371)) (node (node (lf 10134659219) (lf 131956831289446) (lf 10134659219) (lf 10134659219)) (lf 98531217785703672605851654) (lf 6376054863) (lf 3309881)) (node (lf 10551960966121102983190) (lf 14027432139) (lf 59930565173323) (lf 3539303)) (node (lf 58827831894059) (lf 63227623530515) (lf 134706483716275) (lf 548894))) (node (node (node (lf 13758505101) (lf 15704342595) (lf 13758505101) (lf 13758505101)) (lf 1396146124410372118) (lf 67626072694859) (lf 3211535)) (node (lf 47830836371475) (lf 5973286983) (lf 123709823844560) (lf 3293509)) (node (lf 434217) (lf 12322848423038629232654) (lf 62129722712109) (lf 3408241)) (node (lf 11879686315) (lf 133605092909203) (lf 139104664576181) (lf 475171)))) (node (node (node (node (lf 2617434119) (lf 442414) (lf 2617434119) (lf 2617434119)) (lf 62125695688745) (lf 9003002018649834406036) (lf 8255266907)) (node (node (lf 113259362508934) (lf 131955757547606) (lf 113259362508934) (lf 113259362508934)) (lf 2072765) (lf 68725718605909) (lf 3195173)) (node (lf 50029859659795) (lf 58829174317131) (lf 1612345848116297798) (lf 3424599)) (node (lf 56628540137479) (lf 53331750363153) (lf 9298226494919463764140) (lf 3383707))) (node (node (node (lf 11342585993) (lf 13825065014) (lf 11342585993) (lf 11342585993)) (lf 63225878454323) (lf 118761685926038) (lf 139104597410012)) (node (node (lf 936828446616682632) (lf 133055940280416) (lf 936828446616682632) (lf 936828446616682632)) (lf 1745101) (lf 15101305037) (lf 3309873)) (node (lf 14832607381) (lf 129206509461643) (lf 16175145191) (lf 3440993)) (node (lf 11879653543) (lf 132505178546321) (lf 132506990739632) (lf 123154966773776))) (node (node (node (lf 11476787339) (lf 827450) (lf 11476787339) (lf 11476787339)) (lf 4094107701) (lf 15101272277) (lf 3260675)) (node (node (lf 10403111059) (lf 133056611369066) (lf 10403111059) (lf 10403111059)) (lf 113812943986823) (lf 53332555800609) (lf 3522875)) (node (lf 53328528793617) (lf 14832771277) (lf 13355992207901063921706) (lf 3342697)) (node (lf 90068884478223274941366282) (lf 63228026183699) (lf 134156727894194) (lf 15033171998))) (node (node (node (lf 25839664226311) (lf 117661569302606) (lf 25839664226311) (lf 25839664226311)) (lf 33539064422427) (lf 104576584825608357357961242) (lf 3457297)) (node (lf 47832447049751) (lf 7047159881) (lf 106994141352965631956762658) (lf 3293511)) (node (lf 1384611) (lf 114363102478534) (lf 68727060930605) (lf 3539313)) (node (lf 11879686285) (lf 1089990970819895442) (lf 139104664330421) (lf 14362001443))))) (node (node (node (node (node (lf 1204359) (lf 15033720928) (lf 1204359) (lf 1204359)) (lf 26941189349391) (lf 6241853525) (lf 1999064)) (node (node (lf 43432789794827) (lf 126457662455886) (lf 43432789794827) (lf 43432789794827)) (lf 11585104750433446281242) (lf 121510733373595) (lf 3244315)) (node (lf 14429642887) (lf 15638012103) (lf 1089999767986790562) (lf 3342667)) (node (lf 1876137) (lf 1712209) (lf 139104396091627) (lf 3277173))) (node (node (node (lf 13355786375) (lf 14630469678) (lf 13355786375) (lf 13355786375)) (lf 11879686289) (lf 47834326425623) (lf 70926889558125)) (node (node (lf 44533509529617) (lf 15369715802) (lf 44533509529617) (lf 44533509529617)) (lf 581699) (lf 123709890977997) (lf 3309863)) (node (lf 50031738707979) (lf 99739700883462732043010058) (lf 128108608643239) (lf 3211609)) (node (lf 92370185240710) (lf 123709085573321) (lf 62129722499121) (lf 3539327))) (node (node (node (lf 1812062219) (lf 1876022) (lf 1812062219) (lf 1812062219)) (lf 63225878437907) (lf 53332287348809) (lf 1056891)) (node (node (lf 1204243) (lf 15705350250) (lf 1204243) (lf 1204243)) (lf 56630151028807) (lf 6510338139) (lf 3326259)) (node (lf 120958896783500) (lf 1679437) (lf 128108608430249) (lf 3162467)) (node (lf 15637749897) (lf 8855446076609906933904) (lf 64329148424243) (lf 133050571571216))) (node (node (node (lf 7453250302387237781643) (lf 16241279034) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 16443220149) (lf 1843417) (lf 3449251)) (node (lf 14161436819) (lf 127007486173319) (lf 106390194929471084095537184) (lf 3326269)) (node (lf 417827) (lf 8707854109071898132620) (lf 129758144512170) (lf 3539307)) (node (lf 1417261) (lf 133605092925651) (lf 68727329415221) (lf 16107044894)))) (node (node (node (node (lf 1335443) (lf 15704809578) (lf 1335443) (lf 1335443)) (lf 1360113478899417102) (lf 16443416787) (lf 8389615731)) (node (node (lf 43433863536647) (lf 138552290541646) (lf 43433863536647) (lf 43433863536647)) (lf 68723570860085) (lf 120960977617050) (lf 3473695)) (node (lf 10067542152) (lf 14027399305) (lf 958565) (lf 3490127)) (node (lf 1026919682631073954) (lf 62127843434569) (lf 139104127639725) (lf 3449251))) (node (node (node (lf 11208417415) (lf 15435874350) (lf 11208417415) (lf 11208417415)) (lf 16174686377) (lf 12617996332616565440534) (lf 114852675792889672658419804)) (node (node (lf 97316511015053) (lf 133055537627226) (lf 97316511015053) (lf 97316511015053)) (lf 630857) (lf 14832853205) (lf 3408175)) (node (lf 119857170497674) (lf 129206509478091) (lf 127008761233574) (lf 3490139)) (node (lf 3825541159) (lf 123709085573265) (lf 13577380161132188794928) (lf 9664053264))) (node (node (node (lf 5033385995) (lf 16241279030) (lf 5033385995) (lf 5033385995)) (lf 98968060313746) (lf 14564384981) (lf 8658067569)) (node (node (lf 3422773267) (lf 16912449637) (lf 3422773267) (lf 3422773267)) (lf 56630151012359) (lf 6376087639) (lf 3522871)) (node (lf 18144022454287) (lf 6241787981) (lf 15638012073) (lf 3424615)) (node (lf 58827026571307) (lf 63227757764691) (lf 13651140117478999998514) (lf 376862))) (node (node (node (lf 112709673787531) (lf 14630469699) (lf 112709673787531) (lf 112709673787531)) (lf 1396146674501828646) (lf 51133398278171) (lf 3383707)) (node (lf 14295670933) (lf 1035945575462789254) (lf 15101296856) (lf 3195205)) (node (lf 1466531) (lf 12322848423588720623686) (lf 1941613) (lf 3342701)) (node (lf 4094042157) (lf 133604958691475) (lf 16443662549) (lf 1335342)))) (node (node (node (node (lf 1543626759) (lf 16241680498) (lf 1543626759) (lf 1543626759)) (lf 26941189365777) (lf 16443482325) (lf 8255332459)) (node (node (lf 113809185431687) (lf 15369683030) (lf 113809185431687) (lf 113809185431687)) (lf 16980091061) (lf 53332555817045) (lf 3244321)) (node (lf 14496727176) (lf 8560262142083443769480) (lf 2007269) (lf 3342675)) (node (lf 30239724199943) (lf 62128917192781) (lf 132507057627309) (lf 3391869))) (node (node (node (lf 9731907719) (lf 16912449582) (lf 9731907719) (lf 9731907719)) (lf 1466419) (lf 118211661586583) (lf 139104664527069)) (node (node (lf 114910844559501) (lf 126458870415456) (lf 114910844559501) (lf 114910844559501)) (lf 1679561) (lf 139103322218709) (lf 3522863)) (node (lf 12684845197) (lf 129206375243915) (lf 57731273269289) (lf 3318163)) (node (lf 7046832169) (lf 132505178579089) (lf 132507057660081) (lf 113259361976336))) (node (node (node (lf 11476770955) (lf 14362001466) (lf 11476770955) (lf 11476770955)) (lf 3825639475) (lf 14564384969) (lf 3187075)) (node (node (lf 10403094675) (lf 133056342933606) (lf 10403094675) (lf 10403094675)) (lf 98531217821732469624815622) (lf 6376054815) (lf 3391803)) (node (lf 10551960966121102983182) (lf 14832738507) (lf 59930564976683) (lf 3178857)) (node (lf 58827026554891) (lf 63228026216531) (lf 134706483585203) (lf 13825064990))) (node (node (node (lf 13758734477) (lf 16107044931) (lf 13758734477) (lf 13758734477)) (lf 171527639564328) (lf 50033349713947) (lf 3244303)) (node (lf 47832446984211) (lf 7047028807) (lf 1859683) (lf 3342661)) (node (lf 434221) (lf 114912858300615) (lf 68726792478797) (lf 3457393)) (node (lf 12684992683) (lf 133605361344659) (lf 16980549845) (lf 1335354)))) (node (node (node (node (lf 4764917767) (lf 475182) (lf 4764917767) (lf 4764917767)) (lf 62125695688721) (lf 1761367) (lf 8255266875)) (node (node (lf 1187857) (lf 133055269191766) (lf 1187857) (lf 1187857)) (lf 16980091061) (lf 68725987057749) (lf 3260709)) (node (lf 32437673615371) (lf 58829979623499) (lf 1612345848116297766) (lf 3473751)) (node (lf 88858040197222780681601030) (lf 62128917192721) (lf 9298240007367613317292) (lf 3408255))) (node (node (node (lf 13490069641) (lf 14362001462) (lf 13490069641) (lf 13490069641)) (lf 63225475784723) (lf 118761685827734) (lf 139104597409980)) (node (node (lf 7674638247921714299016) (lf 138553498501216) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1876181) (lf 16980386013) (lf 3326257)) (node (lf 14832607373) (lf 129207314768011) (lf 132506789404873) (lf 3473761)) (node (lf 11342766217) (lf 132506252353681) (lf 132506990543024) (lf 9664503824))) (node (node (node (lf 13624270987) (lf 1876026) (lf 13624270987) (lf 13624270987)) (lf 7852204085) (lf 15101272277) (lf 3285391)) (node (node (lf 12013723795) (lf 138554169589866) (lf 12013723795) (lf 12013723795)) (lf 127008023060679) (lf 53332555735073) (lf 3178813)) (node (lf 158331889238032) (lf 15906513101) (lf 13355992207901063725098) (lf 3359083)) (node (lf 90068884532266470469812234) (lf 102157552558725185994768402) (lf 134156727763122) (lf 827422))) (node (node (node (lf 25840603766799) (lf 119860592590926) (lf 25840603766799) (lf 25840603766799)) (lf 67624059232283) (lf 104576584825608357357895706) (lf 3490065)) (node (lf 47832446984199) (lf 5973286921) (lf 106994141370980030466244642) (lf 3342663)) (node (lf 1417379) (lf 936862535504150670) (lf 68726792233005) (lf 3391859)) (node (lf 15906250925) (lf 1744981) (lf 9298262528114529304756) (lf 14362632278))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20a2473c3f10871 0x160a474c7bd043e 0x132c1b748eb8a1a 0xc2c16048ed8722) (w 0xe14181838091df 0x23ce03f820e91e3 0x1a223a6c79d0e99 0x1e3c35846898f3a)) (q (w 0x26247bc74f11eb 0xe941c048f980ba 0x23f6091885a91f7 0xb0247fc5010a51) (w 0x1e74356490188b2 0x22a409188608d5b 0x241634487389207 0x1e6c326490782b2))) (q (q (w 0x1e743cd49098cde 0x2436326890b8e72 0xe7c3d4490f89d6 0x19a43a849118fce) (w 0x122a48ac5231227 0xa41c149178672 0x246e1aa88ee9233 0x1e743b9491d8706)) (q (w 0xeac160491f8f36 0xcc41604921874a 0x249633686929247 0x160c378878d0ed5) (w 0x1d0c33f4583856a 0x249e0cc820c8cff 0x1dca494c5d30ac9 0x1e94326492b8d5a)))) (q (q (q (w 0x193433687a6925b 0x1de434746938d26 0xb0c1c2492f8d66 0x24ce083843e9263) (w 0x24d630e861f10b1 0xe1249bc12302ad 0x13343ed491d923a 0x134c3ee4939898e)) (q (w 0x83a49cc9391146 0x1f3c3e9893b83aa 0x224417188a8927b 0x1b063c886c0927f) (w 0x25060bd82490d36 0x250e181830b087d 0xc0c17683a30581 0x251e4978156928b))) (q (q (w 0x25260fb81f90c7d 0x51a4a5c5870b75 0x102c48d494d853a 0x123c27784f1129f) (w 0x116c30549518922 0x25562f685de92a7 0x21a24abc46509e5 0xeb42794959853a)) (q (w 0x25762a4860292b7 0x1d024afc29d0fd5 0x1de438649618e86 0x18324b2c7a312c7) (w 0x259e289851708ce 0x1c3a4b4c3b909e5 0x25ae35a870f8e86 0x13a24b6c6670d91))))) (q (q (q (q (w 0x133c3ed496f920a 0x4ac096801092e3 0x25d63ce872892e7 0x25de42c861310d1) (w 0x21624bcc7990dad 0x424b9c7f712e6 0x206c00848039006 0x25f6403801092f7)) (q (w 0xb023fbc7f70021 0x13cc25d84b7074e 0xb8c1be497f89de 0x260e3d0864c9303) (w 0xb0425d83a109e1 0x25fe4bf846508be 0x12de25d84b70581 0x2616258832d0921))) (q (q (w 0x22424c3c44f1201 0x1aca4c4c4d109aa 0xe84160498b8cd2 0x1f5c26b887c8743) (w 0x136426a87d8931b 0x19ac366498d931a 0x145428b863c931f 0x264e3c7871c9323)) (q (w 0x1e7438c49958d1a 0x26664b6868c932f 0x266e2d8866d0ef9 0x424cec0dd0211) (w 0x1de43d147f38fe6 0x844359c64d0d66 0x268633686b6933f 0x1ce24d1c4b10581)))) (q (q (q (w 0x1e643cb49a5932e 0x1a463358690934f 0x13a24d4c45b0c0d 0x18ca335c66b0e82) (w 0x197c36149ab8c1e 0x63a32fc69f0496 0xad2361c8970ffe 0x145c31f47ff8dda)) (q (w 0x206c0c749ad8a2a 0x1994351481b91a2 0x384247466582f6 0x26be2f686068d47) (w 0x26c626b84c90fb9 0x26ce28885170bb9 0x26d610886ad0e71 0x424dbc5ed0bb9))) (q (q (w 0x14042b349b980c2 0x26f626484e89377 0x1ce44dfc79d0e11 0x270e3cc872a9383) (w 0xb641c149c58e36 0x27263a78520938f 0x1a3a4e5c5ed0c05 0x27224e6c37312c6)) (q (w 0x14f444c46678cce 0x244c38f49c9913a 0x1b2647a86c8939f 0xe0c1be805f0131) (w 0x218c31088aa91eb 0x13643e74935926a 0x25c43ec49d19046 0x135c269889092e3)))))) (q (q (q (q (q (w 0xcec245497192e2 0x27563f7801093a7 0x1f623fdc7fb0021 0x26c64d88893099a) (w 0x275e45b84cd0fc5 0x1fa44ecc4f90fc9 0x22f427c88b893b7 0x22d24edc9db099a)) (q (w 0x1f324eec7e1099a 0x176a403c807099a 0x5624efc5110a2e 0x17024f0c211125e) (w 0xfa421e49e3928a 0x7042e043e9889e 0x1d0c3d249e5837a 0x279e34981588f4b))) (q (q (w 0x27a628985170c09 0x27ae18583110b81 0x15a23bbc6690eed 0x167a4f6c1f70402) (w 0xf224f7c51506be 0x1d7a4f8c2b9057a 0xb9c1c1475f8f3a 0x1e063c7878093e7)) (q (w 0x27d602b805d0175 0x10ea4fbc56f0b79 0x66445449f987ca 0xe1c1c149fb9082) (w 0x27fe28a859c93fb 0x1952364c6c90425 0xc34d8a018f22 0x73c0eb8a0382f6)))) (q (q (q (w 0x75e3cc877e839f 0x84a502c5bf1175 0x2c40874a0783aa 0x282e18980429413) (w 0x195632b86550005 0x1dd232bc30305dd 0xc41c14775934e 0x283e2f18630941b)) (q (w 0x195e1c286570701 0x1b5c508c7990d5d 0x284e1d482c08daf 0x148a336c66d0db9) (w 0x144428246dd8332 0x19a4365450582e2 0x1b2e19c83848cd3 0x285602e805f0ad9))) (q (q (w 0x19241cf821f0b61 0x28662c38566942f 0x286e26584cd0fad 0x286c44084d90fb9) (w 0x287649c83391437 0x18f250fc5e30c79 0x13343e84a218b0e 0x90c2e84a239086)) (q (w 0x268e25689a2944b 0x201c0084a278916 0x261c082843a900f 0x28a629883168877) (w 0x5ec38987910d35 0x1dfe508877e9457 0x28462e5856f143d 0x28b641484cd0f9d))))) (q (q (q (q (w 0x28be45c84cd0fc9 0x1d423b2c7790ec9 0x90c14346698cd2 0x28c60ea855e8ea3) (w 0x2ea3b0c7990ec1 0xea41c14a33845a 0x16de2db859a946b 0xa1251bc56f0c85)) (q (w 0x24ac1074a398cda 0x285e10f8a171257 0x1c4a51dc56f0b75 0x28f637687138f22) (w 0x1bb4380c7910e01 0x190251fc2b5064e 0x8542d74a418bee 0x29162b886349487))) (q (q (w 0x124a523c2db0705 0x15c42d74a4987e2 0x29363c7874e9497 0xb02527c2e30709) (w 0xcc22044a7894e 0x104c1604a51805e 0x295616c837c94a7 0xb0252bc4150581)) (q (w 0x1102228c44b08a2 0xc141604a5985ca 0x297620682c094b7 0x10e2252c4a5094d) (w 0x28442ad44a786ee 0x148433482729423 0x297e2f186028cd3 0x14c43054a618a62)))) (q (q (q (w 0x29960e2860a94c7 0xe82533c7650abd 0xeb41be43a1874e 0x1ade4cd86b694d3) (w 0x266e44284d1114d 0x19be33787950c69 0xad40018a010dd9 0x8e41208a029403)) (q (w 0x29b620684ee94d7 0xb020bec17d0021 0xc341604a6f8772 0x13cc1ae84ee94e3) (w 0x21fc267887c94e7 0x12e41d049899312 0x29de27984ef14eb 0x181253cc45f0741))) (q (q (w 0x12ac4a84a7b8a62 0x29f620a863c92a3 0x29fe41284cf104d 0xbaa281c5110a05) (w 0xe7c2754a81860a 0x2a163a1877a9507 0x1242543c3f10879 0x24ca544c4b10666)) (q (w 0x105c2ed4933930e 0x2a361f5848f1517 0x10f2547c33906f9 0x1ec2548c441060a) (w 0x5ea549c81d00fe 0xd5c247465f8cbe 0x1e643454a958926 0x2a661da84f0952f))))))) (q (q (q (q (q (q (w 0x1e7a54dc90d09cd 0x193423d8a9d9386 0x131c328849b153f 0xc6c1918a009543) (w 0xc34181852c9547 0x2a9e100863c954b 0x123c24580630685 0x9c44cc81588687)) (q (w 0x16761b1859c9553 0x2aae2b082810ba1 0x19be23d866f0e51 0x156a556c22f0b79) (w 0x1702557c6110ae2 0x48c0aa4ab18a7a 0x2a5e54b872a9567 0x3d455ac3cd1401))) (q (q (w 0x2ad255bc42d0852 0x117c1604ab587b2 0x14c42e04ab988ca 0x29be1d98a6e9577) (w 0x17042dd81ff0b39 0x16f42cb82c08b3b 0x24142754abd93d6 0x2041c98abf82ae)) (q (w 0x2b0e17184409583 0x2b16309849b08fd 0x2b1e031805b0701 0xca433186e90e0d) (w 0x16342b24ac98006 0x2a1654287409597 0x2b36299839b0b55 0x184c41a83f1104d)))) (q (q (q (w 0xc1c3054acf8c1e 0x2b4e205860695a3 0x1c8256ac5ef0581 0x2664138498f931e) (w 0x2b5e1c885aa9333 0x176a56cc5410a55 0x1e943904adb8bde 0x2b7621687a58c9a)) (q (w 0x2a6a56fc79f0c99 0x1e643cf4ae18936 0x18bc3268ae38f2e 0x1bde37b82b495cb) (w 0x18c2573c037021d 0x140456d4ae98f2a 0x2b863098ae095d7 0x181a576c5b30c05))) (q (q (w 0x2bc62f78aef88c2 0x181a579c45d0c0d 0x1d0c3904af58886 0x193457186348e43) (w 0x2b7607e8adc95c7 0x2bde127800b03c5 0xa2c57cc66d0f4d 0x1bac3674afb8c9a)) (q (w 0x193413887a70d9f 0x10e4018843c95fb 0xe04016837c95ff 0x2c0e2f786069603) (w 0x296417280290709 0x16ac54284e2960b 0x2c263678274960f 0x14c4585c4430c15))))) (q (q (q (q (w 0x2bfc1768438961b 0x85406087ae961f 0x2b92588c07b0142 0x193c2ed8b138bc6) (w 0x3640a44b15906e 0x2540088b1781c6 0x18d41cf828d0f5e 0x1e7439c879509c6)) (q (w 0x193c3f7864d0f36 0x2c141c0883315ea 0x1ce457a84e29633 0x193c326879b0f3a) (w 0x208c1c88af59066 0x2c664198b191637 0x2c761be8b0105dd 0x2c664198b191636))) (q (q (w 0x574274890502ad 0x1f3c3d78123073e 0x2c0403d8011012a 0x207c26387ef0702) (w 0x184c2ea8b189637 0x177a58cc49b098e 0x15bc58a8b191626 0xd941af836306b2)) (q (w 0x184c2c488330c9e 0x163441b849b098e 0x2c564168af10582 0x181a58cc05d03c5) (w 0x114c2764b1f88a6 0x2c5427888289643 0x20b4160836306be 0xd8c2784b1595e2)))) (q (q (q (w 0x2c961608b2386be 0x78a593c4670c0d 0x293428e4b2980c2 0x2c5424588269657) (w 0x2bc4160836306b2 0x99457b4b15905a 0x14042ed85e10ada 0xb041ac8591162a)) (q (w 0x2bde41687ef15e2 0x1ce41cf815d09d1 0x2543ce87af0f9e 0xfd432680110f36) (w 0x1fbc1c08b01163a 0x2c4a58ac8330ca6 0x208c1c88af50ca6 0x20cc57b856f162a))) (q (q (w 0xd7c41b86130936 0x181a57ac4c70b1a 0x2c562058b13881e 0x20b457a8b2d8582) (w 0x2cb257ac82915ee 0x2bdc4168af50b12 0xb0458a8af695eb 0x1f3a58ac82d06b2)) (q (w 0x2cbe3d78b2d82ba 0xdca57acb1515e9 0x1c2c27585af1622 0x1e743c787390ee6) (w 0x132421487190e3a 0x2ca42b64b118722 0xd8c24887ef0ba6 0xfac16083590b22)))))) (q (q (q (q (q (w 0x2bdc57a8827105a 0x2cc607e8154962b 0x2c442218b150c0d 0xd6458e88230596) (w 0x20cc2c688370ca2 0x2094417835f06ca 0x15bc1e5882907e2 0x209c1f582c10b12)) (q (w 0x2bd64168af715ea 0xb041b1835f09d9 0x2c4a588c3e708a6 0x2bd459182c11572) (w 0x193257ac82d15ee 0x1e44376491f923e 0x181a376c2b50e8e 0x2c8e3178b158bc6))) (q (q (w 0x1e22599c4431629 0x2b4c1604b358e6e 0x182a569c58d0bda 0x17c43034b378a8a) (w 0x1fbc59b818f1673 0x2cee1608591105a 0x17c41608591031d 0x3143d74b3d881e)) (q (w 0x1e6439d84e3073e 0x184c24d862f0f2e 0x26e42484797898e 0x6f43cb882707ee) (w 0x14ac2b681a5037e 0xd641b1835f06ca 0x2cf416088370a8a 0x1fbc2f1840f0bda)))) (q (q (q (w 0x140457b856f105a 0x10c430441a595ea 0xe4458385310a52 0xd641af89811046) (w 0x15bc41682c107f2 0x14040d285dd01ce 0x1bf20d2caf715ea 0x7c16a85e9166a)) (q (w 0x10ac1c8839b04c2 0x1c6c271862f0852 0x1e743cc87390f2a 0x11ec33787290e56) (w 0x20940fc856d0632 0xaf41ff83e70b3e 0x131c309849b034a 0x20b4415882108d6))) (q (q (w 0x2bdc1e5856f0b86 0x20cc57a85010a32 0x2ca424841a58c46 0xd641b185910ada) (w 0x1404337c3eb0582 0x20dc57a81a5104e 0x1fbc4168af715a6 0x2bdc2078b24834b)) (q (w 0x102c53646fd905a 0x1bf42ee80e707f2 0x2c4457a850108d6 0x20b457b81a51052) (w 0x6943378826834b 0x140457b882d0fde 0x1bc415a41a595ea 0x20b459d8af48cdf))))) (q (q (q (q (w 0x804101814a8de3 0xaf4208840d0b3e 0x2b4c0d284430de2 0x18ba0d2c82d15ee) (w 0xbaa378c5ab0eea 0x1bf6294852b0066 0xe0a38dc53d0c05 0x103c38d47298056)) (q (w 0x6942c482c10816 0x69657a8af7105a 0x2ae4160840f0c05 0x20cc41485890a7a) (w 0x2b4c41b864f0ca2 0x2bdc4168af5034a 0x1dd609187ce834b 0x1d0c40f86db0516))) (q (q (w 0xe4422184e30e82 0x72c1978823161e 0x126c30985670aca 0x17842f68237106e) (w 0x131c41981a50bb6 0x1e5e22d8b0e8e83 0x138a4dcc5ed0c79 0x20dc24d8a6d921a)) (q (w 0x18841c3835d1372 0x131c02e881f0702 0x180a569c32f0ad2 0x168c31785e308b6) (w 0xdf4161851d0a62 0x1e543a784e3070e 0x1e843ce878f0e72 0x126c309864d0f36)))) (q (q (q (w 0x2bd62638833105e 0x20dc2f6894903c5 0x15a43f78ad315ea 0x279c3e74949865e) (w 0xe1c270838100f6 0x1fbc082801095a7 0x2c6c1d28b2e95eb 0x2b4c2748af50016)) (q (w 0x19343cd879d0e72 0xcbc263849b0c26 0x26bc41b4ad381e2 0x2524221843d15a6) (w 0x20cc0d2832f160a 0xb043cb874109ee 0x12cc2454741905a 0x1d044a4c8270666))) (q (q (w 0x13ca3a0c82d0582 0x20a42298b0f0742 0xa2a3a0c82d0e82 0x2bde40f8ad38246) (w 0x20dc41484b71371 0x2c46416864f0ca6 0x2ad455180f7085d 0x1d2427f8523033a)) (q (w 0xc8c15a86f50e6e 0x138c4768447088a 0x1ce438e874f0e1a 0x1e8c3ce878f0ef2) (w 0xb2c264879b0f42 0x2cbc4de470d8722 0xcbc58e8387074a 0x1c343ce88230e72)))))))) (q (q (q (q (q (q (q (w 0x184c24d864d0f36 0x154c41587ed1042 0x20cc41682c1068e 0x2094264881d105e) (w 0x252641682c11292 0x13ba4dec32f1639 0x119c2794b1b892a 0x13ba594c35d164b)) (q (w 0xb045948b3588ce 0x20b42e189491052 0x6944198b110e82 0x23b423a84289293) (w 0x1ce43ce87090e32 0xb2c1c8864d09c6 0x29fc41488230e1a 0x12ec2218b1d104e))) (q (q (w 0x12541ab835d1346 0x20dc2f689b90c0e 0x1fb4410881d1292 0xd1c2a985c31056) (w 0x1d04412882d0582 0x20bc0d288331622 0x2a8c090847e88eb 0xf641e680fb156e)) (q (w 0x1e643958429085a 0x1e843c7871d0f3e 0x18bc2f186048977 0x1c3627b851c8e13) (w 0x13d238cc12308fd 0x269427144f5870e 0x1bd415a471d885a 0x1d06199848a8e57)))) (q (q (q (w 0x1e6630984d30c99 0x160a3cfc4f70bb5 0x7d458c458383e2 0xe8c2b483810b7e) (w 0x12ec3e74949865e 0x1fb441084e3071a 0x194426886131056 0x1e6c3ce87390936)) (q (w 0x148c0d9853a8977 0x1d6c27f879b8a3a 0xad437a87370e92 0x1d3c25d8447088a) (w 0xb2c32687a10f1e 0x20843288797104a 0x154c2e1882b0fda 0x20bc30985a1068e))) (q (q (w 0x11d44a4882309a2 0x1fbc41681a50582 0x20a41d98b248977 0x11d441682c10976) (w 0x16ec2a5818e8977 0xd5c1ae826313da 0x17b44dc85df0c7e 0x6943f784bb106e)) (q (w 0x12ee23a882d0582 0x2041b889c109d1 0x1d3e11987ae8deb 0x16fa3c7c123103d) (w 0x1841ae81e303ea 0x15a43f78a950916 0x28f415a47978666 0x12ec3cb88268f3b))))) (q (q (q (q (w 0x69441682c108ea 0x12ee0ae874e88eb 0x11d23a7c7430e5d 0x12b44dc447595e2) (w 0x1e5e57c864c895b 0x9c23d0c5310a39 0x72c57b47ef81fa 0x252630987cf046e)) (q (w 0xd0220ec0ed0839 0x26962b3856500ca 0x20723cbc797050d 0xc642b24a3d81fa) (w 0x242c2744a7f89ee 0x11f23ccc49b0f32 0x13ca485c64d153a 0xdba54ec4f10826))) (q (q (w 0xb2c4764ab78596 0x13b430086fc95e3 0xcbc1aa8af79642 0x20b456d82c106ae) (w 0x11d428085650bb6 0x1dd45624af9834a 0x207c36d87430e5e 0x10e236dc4c71292)) (q (w 0x2bac23a472f85c6 0x17b436d88368e87 0xccc41385e10bb6 0x2be441487430582) (w 0x14042b28319105a 0x11d60d284751376 0x193236dc53d0b75 0x2040ab474392ca)))) (q (q (q (w 0x252622984ee8eeb 0x259604089cd02ad 0x69a281c1710a05 0x5ac0d441a782d6) (w 0x17fe28b85fe8353 0x78a283c1710a0d 0x5b40f241e382da 0x94e0b7825283cb)) (q (w 0x93a128c16f04a1 0x14542cd424f82de 0x154628985508b37 0x7722cfc5150b3d) (w 0xa9c16b41dd82ca 0xcae154832a85af 0xc9a194c2a90651 0x5940ef43278552))) (q (q (w 0x14e6285853883bf 0x17aa29dc50b0a75 0x143c2f445eb8a1e 0x92e0b3824a8bd3) (w 0x67a124c1670491 0x14342c2419f82c6 0x160628685808b0b 0xf7a1f1c2ab07c5)) (q (w 0xaac1f043df8556 0x76e0b281da87c3 0x6820d1c1630345 0xa9c16a41a182c6) (w 0xb4e15382d285ab 0x13ea27ec16909f9 0x5a427f44fb82d2 0xfa608283e889ff)))))) (q (q (q (q (q (w 0x2aca2dbc5150b6d 0x131c56249cd89a6 0x2a0e3298a829567 0x2a824a0c1671281) (w 0x12e42774aa18c26 0x2b261548ac8958b 0x2a8a0e7c165039d 0x13645604aa38552)) (q (w 0x2b862638ae09583 0x1c7255ac2ab1569 0x194c583471d8992 0x259626c896495d7) (w 0xa3ccc4cd0f31 0x198c00146618cc2 0x196632c80028cc7 0xa32dc65b0005))) (q (q (w 0x1a6c0bd40038cba 0x1a6e34e817a8cbb 0x5ea34ec69f02f5 0x1bbc15a417b8d42) (w 0xad637982b48d3f 0x1932350c7a70c99 0x1de433e464d8f46 0x1a0637586808cfb)) (q (w 0x1be2375c7910e8d 0x1e4434146ef8f22 0x19663c986588d07 0x1a7a34dc7930d35) (w 0x1e343ac469f8f26 0x196e3c6865a8de7 0xa337c78d0cdd 0x1dc434e40038ee2)))) (q (q (q (w 0xad63b882b48d3b 0x1c1234cc7370d31 0x1cdc33046f98e6e 0x1c1639b872a8cc3) (w 0x19e2339c6e90ce5 0x1ba435546798dd2 0x1afe37486be8d57 0x1b9a363c6e90d8d)) (q (w 0x1ba433146e78dd2 0x5ae0b580108cc7 0x420c0c1810021 0x584008417182e2) (w 0x5b60b6801082c3 0x420b7c16f0021 0x2024008417f82fe 0x1cae3e680108dd3))) (q (q (w 0x4239bc80b0021 0x204c0084747902e 0x1dc640780108eb3 0x63a008c7ad0021) (w 0x340c740098012 0x3e007818e801b 0x13ea0c7c2ad09f9 0xab427f44fb855a)) (q (w 0x63e284818e89fb 0x13f227dc50909f5 0x144428344fd8a12 0x141e1af85b689ff) (w 0x2b022dbc4d71661 0x1944570477982ba 0x1e4626b8adc8f1b 0x14723c9c6510f31))))) (q (q (q (q (w 0x1744ea4799939e 0xb0c1be47a38702 0x1eb61908ab68f4f 0x17bc4168af30581) (w 0x5ba3e6c82d0582 0x1f32404c00d0012 0x16fa3e6c46714e6 0x247c2d7480b86c6)) (q (w 0x204e25e84f0901f 0x2c7240bc6610d89 0x11c55a49cf865a 0x2a2e2068a8a956f) (w 0x2b062ee840f0bc1 0xd1256ec1570f9d 0xe0c1be8ae180be 0x17040ff89fe95e7))) (q (q (w 0x1d943264af98b76 0x20c44198aaf160f 0x1904100859a9623 0x2ca622f84ee9633) (w 0x2cc607d80f50cc5 0x17bc38d4b3b82b2 0x2cfe0298142967b 0x27525a0c3e70e5d)) (q (w 0x117c5624b4385ce 0x1e7e1e5879e958b 0x16725a2c0e107f1 0x13dc5574b478a7a) (w 0x2d2e07383f89693 0x2a625a6c6630e95 0x198c38b4a99897a 0x3c00489d4969f)))) (q (q (q (w 0xf2c2ef4b51801a 0x20cc2b88ae296a7 0x28f43e74ae39062 0x203e2b8880e96ab) (w 0x2d5e24583cb0855 0x2d6608c83cb091d 0x20ca5adc45d1679 0x1a440aa4b5d968e)) (q (w 0x1e543194b5f925a 0x2d8e25c82c096c3 0xbbc1c14b65905a 0x16fa5b3c05f000a) (w 0x171c3194b698b16 0x290e2b78a428b8f 0x167a5b5c56f0ac9 0x2dbe2b68b6d83f2))) (q (q (w 0xddc2828b718aca 0x10fa5b9c4390e5e 0xac0b54b7581e2 0xb341628aa296ef) (w 0x2dee2f185ca96f3 0x1c143ad4b7d89ee 0x2d365a684fa96ff 0x27525c0c05f13a9)) (q (w 0x2e0e21e8aff01ba 0x123c06e806313a9 0x2e1621e8aff0916 0x2c044ea4b8787ca) (w 0x5125c4c489158e 0x2c542e54b8b853a 0x2e3e29e860a971b 0xb0422e8b6509dd))))))) (q (q (q (q (q (q (w 0x247c2d54b65905a 0x2e462b885aa923f 0xb525c9c5f70c0d 0x18f25cac6630dfe) (w 0x2e5e2fb8b199632 0x122a5ccc5f70c79 0x2e761e58b9b8632 0x264c387842f06de)) (q (w 0x2dc25cfc983125a 0xf2c21e4b718672 0x2e8e2f186f09743 0xb5a5d2c2670c85) (w 0xd5c2b24ba78df6 0x2d464168b509753 0x18f25d5c29d0c85 0xf825d6c5930986))) (q (q (w 0xc8454f4baf8f3a 0x11ec1b584e2953f 0x264c4e189610852 0x2ec64c18adf125a) (w 0xdc4476801b05ad 0x23450042d78722 0x2ed61c88a6c9767 0x1bfa5dbc3d71761)) (q (w 0xf74023801b0cc6 0x11fc476837105ae 0xb5e1c8861908f6 0x2ee626084c30581) (w 0x20b414e8bbb8c86 0x2efe27b85d0977b 0x2f062b2831908f5 0x2f0e23a85010796)))) (q (q (q (w 0x10762f983e70839 0x1dba5e2c1c70229 0x104c53e4bc78cca 0x2aae555848094fb) (w 0xff25e4c3cb0871 0x2f2e21f843901c2 0x18bc4d581f30b01 0xb7c29f85288b03)) (q (w 0x2f362988a3a9357 0x17325e7c02f034d 0xb7c2944bd189f6 0x2f5615b89a497a7) (w 0x2f5e18383030b75 0x2f662df830d0b79 0x11ac2808bd51785 0x2f5611985c09787))) (q (q (w 0xb043178593106d 0x15bc41683ff080a 0x11fc023837497b7 0x148c00e8aa30caa) (w 0x1ffc3a484fd085a 0x258427183890e0a 0x264c52689c30e1e 0xf644c18adf125a)) (q (w 0x20bc1658bb1079a 0x10b400b837497bb 0xb2c0c74bdf859a 0x15925f0c3750ac2) (w 0x11b44764be38a02 0xd2c1b74be58852 0x5c3314be7869e 0x2fa61b9836f0096))))) (q (q (q (q (w 0x10a421680cd07c5 0xf8c5f4871697d7 0x2fb6214842d019a 0x2fbe0d2853f11fd) (w 0xdac5f7855b1061 0x1c4c0c78beb0586 0xe3438287ff0e92 0x15bc41788211056)) (q (w 0xb145f64bef906a 0x1e745f54bf1871a 0xb041f584748f3b 0x4ac4ea4bf3905a) (w 0x19bc39984a297eb 0x172c06983de8e67 0x261c5c14bf78b9a 0x122c247833f0666))) (q (q (w 0xccc2b24bf9905a 0x4b44ea4bfb8b12 0x2ff6245849107e6 0xcaa5ffc2950019) (w 0x30061b9836f0096 0x275257ac10715e9 0x2fe44998c0387e6 0x2fe619f8333105a)) (q (w 0x16ac2d883530b05 0xd4c1a5855a8b07 0x2e161f88b84980b 0x2fca379c6f30ed5) (w 0x4b45244c078666 0x7dc0f14c09867e 0xb042988bd29817 0x15942b7858d0b56)))) (q (q (q (w 0x23b44d18b9a981b 0x2e6e21c82c305be 0x6940fc82b70b3d 0x303e2808be30ada) (w 0x304629783070a55 0x138a609c0871401 0x258c39e836f08e2 0x11c6214871f1326)) (q (w 0x14045f183571349 0x3056174843e8e7b 0x252a60bc96f02a9 0xfea60cc30b0622) (w 0x13c260dc49101ca 0x2c1fc4c1d94de 0x3ec55143418682 0x30861658428983f))) (q (q (w 0x307a611c3cb0851 0x11f4217847b023a 0x309638b83e2983f 0x16aa613c13d022d) (w 0x2d921c5c38b0af6 0x13b41d9c3b90766 0xae41818bca9853 0xae416f8bca9857)) (q (w 0xadc29f8af8985b 0x30c60788ba0985f 0x30ce24783cb0b9d 0x242261ac3190921) (w 0x2f543d74c378c36 0x12bc1604c398726 0xd8c5b64c3b8966 0x2ab25b6c5650ada)))))) (q (q (q (q (q (w 0x7dc1608b510a92 0x159c2fb85f90666 0x161c51086430aca 0x1c043ff4c3d905a) (w 0xb2c1a58c3f9802 0x101c1c88af1088e 0x19ae335892c9883 0x156a5bfcb7f0a71)) (q (w 0x8cc2df4c438c52 0x311e01981a6988b 0x2842624c5930c79 0x123c24883cb0632) (w 0x14ac62385289423 0x312e22184ea988f 0x20b41c3839116b9 0x30e61c38c3896bb))) (q (q (w 0x27541f98a810c15 0x3136294852b0066 0x158c2dd894f171d 0x123c248833f189a) (w 0xb02626c53d105a 0x10c4226848b0666 0xcc3058a81060a 0x16f2019c5290a56)) (q (w 0x313e2b18a818466 0x31462c483b70b75 0x394205890107f5 0x1ebc6288c4f0916) (w 0xcc5c784430ef2 0x20b429e8c4d0232 0x2072019c82906d2 0x1de61ed85d1048a)))) (q (q (q (w 0x1ffc375865509f6 0xffc5c38825058a 0xdc4160801b010e 0x159418c833311da) (w 0x150c2d5838b0ade 0x20ac416860b0a62 0x14642a987ed1042 0x1de432a49018722)) (q (w 0x6c04383ff0ffe 0x23b41b882c1058a 0x10e418c8333104a 0x2084415882d0916) (w 0x2e323bcc3910fda 0x14941c587790796 0x260c3c085310a86 0x13dc326877712c6))) (q (q (w 0x20dc41a89010c16 0x1ddc4b189830f02 0xccc5ab47798c9a 0x118441282c116aa) (w 0x1de4221845b08d2 0x20a441680331066 0x10ba019c9831326 0x16023bcc3db01ea)) (q (w 0x1db43ff849f0bca 0x2343bc86610caa 0xdd41c68389010e 0x2e0c41282cb06de) (w 0x122c2478319067e 0x154c3f688211056 0xb2c51e842e8b03 0x24061e5882f104a))))) (q (q (q (q (w 0xb0251ec5890ac9 0x31363058b578a92 0x20b42c08901170e 0x16844178837106a) (w 0x304a2c0c50517f6 0xdd41e7838d0712 0x2f7c3bc842906de 0x2e742144c138596)) (q (w 0x261c41282cb1826 0x20b45fd85810886 0x20d43f688211056 0x13a22c0c505105e) (w 0xdcc0a884eb1882 0x258c2a982cb173e 0xe4449689610c9a 0x2e7e1618bf8973b))) (q (q (w 0x15bc2b2831911da 0xe4430585310b56 0x20cc5ce882508b6 0xcc41785050b02) (w 0x264c4d389630eee 0x20ac4c18adf0c9a 0x209c3e788291042 0x160603081e28067)) (q (w 0x2fe62b2856d0b22 0x2f4a627c5430a51 0xfcc21c4bd38a86 0xcfc16089d505be) (w 0x138a628c82d0666 0x1bf2629c49f088a 0xb0262ac529060a 0xdba62bc46908c2)))) (q (q (q (w 0x2eca5cfc319173e 0x304c1ba8445010e 0xe241c682cb0ef2 0x304e29e8c389767) (w 0x1c2624a856f0e11 0x23be209835d11dd 0x269c47787090b75 0x2e3c22184e30e76)) (q (w 0x20dc416853d1826 0x162c2c04709892a 0xc642b2856d0926 0x20ac41289011766) (w 0x20bc41a87ed1042 0x152430549018a0a 0x304c52e8b0e9827 0x2fec1b4882d1202))) (q (q (w 0x258c4c189930a0a 0xa92480c7090c9a 0x1ebc61d803f184e 0x2404274815d0976) (w 0x24b44b08495105a 0xb0425d89ea9203 0x2404221841309ce 0x14145fd892d12c2)) (q (w 0x1c2624a882d0e12 0x30ec480c5430c15 0x116c4124c27905a 0x3ac2ff86069873) (w 0x12bc61d803f022e 0x2584274815d0f5e 0xe445da892d0886 0x20a441687091066))))))))) (q (q (q (q (q (q (q (q (w 0x209c3e78033092a 0x1c265be86028067 0xb025becc1b0915 0x20b45be83331202) (w 0x150c017852c9837 0x31441608c1505d2 0x2e32628c82d0666 0xf2c6288c0d09ee)) (q (w 0x20d44168c1b1736 0x2e3c41983911726 0x163c4f686429737 0x111c5318582981b) (w 0x20ac27484eb080e 0x2e6a60dc6231042 0x19343c089630eee 0x16341604b9b9306))) (q (q (w 0x11a42308c518c86 0x2d4262cc82d053a 0x16f42fc81fb155a 0x161c510853d0c86) (w 0x2e6e62c8b9a98b7 0x15b25cfc391173d 0x30362488c0d0b02 0x20ac5ce8825173e)) (q (w 0x20cc32689631042 0x16aa5cec827187a 0x30f62b78b9f94c6 0x2e6c41785051739) (w 0xcc41387cf1052 0xce4138033096a 0x2e6e4848773173d 0x2dfa5cecc030871)))) (q (q (q (w 0x16bc17e8b9f836e 0xe445cd4c038b56 0x123a62ecb8f1066 0x27541f98c5f8256) (w 0x3172630cbfd066a 0x20dc5c788330ae2 0x14f422d8c5498bb 0x20c427f8c5d06d2)) (q (w 0x16ac2988c5498c7 0xda422d89090ee6 0x20cc2b88c658722 0x20c427f8c5d18c6) (w 0x146304c5d906e 0x2e1c21f82c115ea 0x147416182cb104a 0x20b4609860b0a62))) (q (q (w 0x20bc4c18a4d09f2 0x20c441a882918ba 0x179c11e85cc98c7 0x20ac355866503b6) (w 0x179431741db8fda 0x14d40ed86f7093e 0x15742d585af03d2 0x15c4192831d159a)) (q (w 0x20ac4198b110722 0x1e543b984f91042 0x1d844c187811212 0x2fda0edc83115be) (w 0x1e6c165836b1886 0xb2c5aa842c97ef 0x318c221845b104a 0x20bc496872103b6))))) (q (q (q (q (w 0x209c41a883718ba 0xdba621c0331052 0xb2c390870f1766 0x3176531851c9767) (w 0x298428e4c638596 0x10fc1e582c30b96 0x4645af80f1087a 0x293463188251422)) (q (w 0x2b7c3b089830f02 0xa741524c6389f2 0x20bc63184bb18cf 0xa845a84c63971e) (w 0x190c52182a498d3 0x318c4198391053a 0x20a441a89090ee6 0x310c01988310f9e))) (q (q (w 0x31841604a43904e 0x318e48d85ba98c3 0x261c226848b0b26 0x14f42948c550862) (w 0x31b62b78baa98d7 0x20b4635883318ca 0x19843534c6586d2 0x6cc00e819f833e)) (q (w 0x1de43c8842d064a 0xb2c5d9851d0a46 0x13e43f688211056 0x293461c81b38e42) (w 0x3194417892d1306 0x20d46218a430886 0x13fc3e78829104e 0x1e6a192c0331062)))) (q (q (q (w 0x111c22287050eb6 0xb2c5d981b3063a 0x13e43f688211056 0x76c6098c3a8367) (w 0x20d44168c27105e 0x2d7453641db906e 0x30e23bcc443092a 0x260c5da8a4d0366)) (q (w 0x110c3bc882f125a 0x1254418883503b6 0x209c0198325096a 0x207a019c7cf1052) (w 0x20ca0d9c8350c36 0x76e29885490b56 0x182a019c1b30065 0x13bc01941b3861a))) (q (q (w 0xc9601988270956 0x1de64c187810b95 0x290e2d585310a51 0xce01984670649) (w 0x11f4166811d1545 0x1f3c390874f183e 0x1fb4415892d1542 0x2edc222844707ae)) (q (w 0xcc30c88370936 0x1732192c829106a 0x90c2f18ab314fe 0x207440f86070246) (w 0x20cc1c88b9b0ade 0x24b43a787cf171e 0x20a441b89830f02 0x29fe01988350c32)))))) (q (q (q (q (q (w 0x2c3c1e5878f08f9 0x20dc24d83691826 0xcc30c892d0e9e 0xc645b54bb3906a) (w 0x48c2988ab30b56 0x20cc1c8881f0c16 0x1d3c53f85051766 0x1f3c484892d0ee6)) (q (w 0x20a441b8325104a 0xc9601988350c32 0xb341c88be9085d 0x33c38d8aa31066) (w 0x13ec2e585d10bc6 0xf5c30c87ed0a32 0xc6c38287490dee 0x148253fc8211056))) (q (q (w 0x29842d54bb38a62 0x269c39f87770c5e 0x17ec303473f8e76 0x307e13385fe94c3) (w 0x163c621c2a10c85 0x180c27d8b7a98cb 0x160c38285310e92 0x306c26e8be5058a)) (q (w 0x20844158499092e 0x146431185530c32 0x2e3c419839107ae 0x111c2228a7e8b07) (w 0x160c5db847d08f6 0x1c3c390874f0f02 0x24b44c187390ee6 0xcc30c83d71212)))) (q (q (q (w 0xc944148553106a 0x17e459b8b508b07 0x14c42fb860294ff 0x15bc2c685ab0582) (w 0x11ac4168c2d177a 0x209430c89090ee6 0xe4441a80330b06 0x20a41928b8f1066)) (q (w 0x2c5658a85ce8b07 0x4525bdc54b0c15 0x17e45a84c6b807a 0x16fc51081f518df) (w 0x26942b3835506ae 0x31c62c38b7b0aca 0x2d44305854f1779 0x130c4d24c738bf2))) (q (q (w 0xe4461e8c7318ca 0x11ac2828c711066 0x1864484877306d2 0xc942c188350066) (w 0x30a2192c6071052 0xc946098b65097a 0xae415e8b648b07 0x10bc0658be89853)) (q (w 0x1d243a58705058a 0x9b4191819e98e3 0xdbc06581ad003a 0x13ec165842f0a42) (w 0x18a42e585cf18e2 0x127427a85b10b56 0x1fb4410882b092a 0x67e1c583d70c32))))) (q (q (q (q (w 0x240424eca7316c9 0xe3c5514c71864a 0x186431785ab0bca 0x31ce1c384f2871f) (w 0x32400e8b6b071d 0x1414165842f0a42 0x11ec18c8c71105e 0x29343c0819f08fa)) (q (w 0x1e5438787210e9e 0x242449689830ee6 0x160c30588330a62 0x154c30c87ed1056) (w 0x20d41eb8837064a 0xc1c24e401d8066 0x67e019846b1796 0x744128c290c16))) (q (q (w 0x6142ff401d864a 0x13dc2b3438f8aa2 0x178c53f85cb03ee 0x12dc2c686430c7a) (w 0x269224ec82d16ca 0x29fc2e5858f09ee 0xadc2a186030bc6 0xda44c18781093a)) (q (w 0x74192861908d6 0x1276019883507ae 0x12da2c1c5f90c0d 0x20b42778115062a) (w 0x1c84217860b01e2 0x127441782cb125a 0x20d4019861907ae 0x67a00ec01d064a)))) (q (q (q (w 0x7441283251852 0x1714378401d8c16 0x20cc58883910ae2 0x186424d8a9f0642) (w 0x67e41888350066 0xb1c02685771401 0x14742b0855b059e 0x67c29e882f09f2)) (q (w 0x1d3c52687611566 0x260c56f83d307ba 0x20844158a9f125a 0xc8441a86190fda) (w 0x14c4019849b1062 0x7441488370c16 0x11c0928662833f 0xf5c16284810dee))) (q (q (w 0x31a2192c01b0c32 0x17dc5e5429f853e 0xc94412829f0c8a 0x20ac24a8497103e) (w 0x11ac41a87ed1042 0xbd416b43258586 0xc9454f8bb507ae 0x16ac1b8856f0ae6)) (q (w 0x1514419839111da 0x1fb441085190a7a 0x14c40cf88290642 0x1d3c38789090ee6) (w 0x186400e8831125a 0x198a0cfc8350066 0x207c55581d907ba 0x20ac24c84970dee))))))) (q (q (q (q (q (q (w 0x18642b087ed1042 0xb5c5e48a9e85af 0xb2c16782c7104a 0x20bc27c851d0586) (w 0x29343c08761033e 0x24b44c18adf0e9e 0x20c419088350c32 0x14c44148033003a)) (q (w 0x125427a419f8c16 0x2a7c2e2862e864b 0x1dcc3ca85ab064a 0x20d430c89091622) (w 0x15c40cf80330642 0x14f400e88311066 0xc9641b860b0a62 0xb0c1658bcb1049))) (q (q (w 0x260c5268c5d093b 0x11ac192882f09f2 0x7441888350c32 0xc960cf8c290066) (w 0x20b419284b709dd 0x13d63058543033e 0x7b43cd86f30b09 0x158417d83510b46)) (q (w 0x1d841b7851d0ab6 0x260c56f870f149a 0x20bc27c849d125a 0x30a4192862309ea) (w 0x744188321033e 0xcc30c846b1056 0x2edc61c401d906a 0x7422188350c32)))) (q (q (q (w 0x31920cfc0330936 0xa7c3224325892a 0x2ed42d584950ade 0x242441987730722) (w 0x14c4300853d0a8a 0x110c41a80330c32 0x12760cf8837003a 0x18645da849518b1)) (q (w 0x7422188350066 0x252c4778c5a89eb 0x7441684f51066 0x67e0cf8837093a) (w 0xe1c1c8894b1065 0x741b48c5489eb 0x116c0cf84ff093a 0x30820cfc829003a))) (q (q (w 0x24b43908c3907ae 0x110c0cf882f0c32 0x119c00e88350066 0x10c423a401d803a) (w 0x23fc280830518aa 0x12ec1c385be8067 0x10e20cfc4e709c6 0x1eba24ec475060e)) (q (w 0xe1c1c985bf0456 0x1bc659b8c468b8b 0x303a24ec3f10939 0x26e2379c543180e) (w 0x252e2a181a50e7a 0x69453fc9a31371 0xc2c6174b65905a 0x2ede14f864096d7))))) (q (q (q (q (w 0x2a142744c07892a 0x17a415885389843 0xd8c1ac848a98b3 0x31a625889b898b7) (w 0x26e41c8856f15d5 0xc4429e89a31066 0x1814221882d0a62 0x31c60fe814a95d7)) (q (w 0x261a63ac5d30c09 0xa7a63bc3f118b6 0x2e8a63cc6050a8a 0x149441985db0ae2) (w 0xc1c5878b5d0a7a 0x20dc41883690a62 0xb025aec439092a 0xe2455b4ba386ba))) (q (q (w 0x2f7c5598375071a 0x1d3c165832109c6 0x20c439c870f0e42 0x11d4484892d105e) (w 0x1fb441583110a7a 0xf2c5da8833003a 0x126c22d88251762 0x2ade22186131052)) (q (w 0x11d401982f117b9 0x1fb4410882b0aa6 0xf2c00e85c306d2 0x2f7622188291762) (w 0x134023874917c1 0xe341c48ab50e0a 0x1d842718bdf1566 0x1ce438787210e9e)))) (q (q (q (w 0xc84484892d15be 0xf3455b8bdd1062 0x126c22d88251762 0x1fb4410882b0c26) (w 0x110c414801d0b86 0x147427b8564956f 0xb2c214871f1226 0xf2c1998be3105e)) (q (w 0x209c23a81a517e6 0x2f7e1c88b909763 0x140c1658c230bb5 0x20cc29e8be1905e) (w 0x24b43b9872117be 0x2ec441886111212 0x20a429883110c02 0x209400e8ab70886))) (q (q (w 0x127c5f64bb188b6 0x24b45da870f0e42 0x11d2611c3910596 0x10a463dc3cb08d2) (w 0x185440f4c7d8886 0x31f44c9898318ff 0xda4019882f0596 0x2ec422d8825003a)) (q (w 0x12845f88b9e98fb 0x308c5da8c530b5e 0x1ce41c8857117be 0x1c8438789090ee6) (w 0x318a5cfc611125a 0xd0c24582bd18b6 0x20b4271849518ea 0x2fc6413844306d2)))))) (q (q (q (q (q (w 0x127c1b58bdb0851 0x16ec2b78bef0ab6 0x13dc5f883870712 0xda44178b6b18aa) (w 0x184441284430b86 0x2fb21b5c831106e 0x28ec3174bdb98a6 0x2fbe1c389090f2a)) (q (w 0xe245f7849f0f39 0x176c2f18bdb071a 0xb2c28184290796 0x2e7c419836b0a32) (w 0x1e5438787210ec2 0x24244968adf0e72 0x2ec463e88310c22 0x20dc55b845b104a))) (q (q (w 0x170c3f688211056 0xdae2218829003a 0x1c7c27b89130a39 0xb2c07384290bba) (w 0x20bc1e5840b07f2 0x14c4188894b08ea 0x20942f6844306d2 0x1c3c3908be49297)) (q (w 0x110c414892d17ba 0x252c019882f0596 0xda400e836b08d6 0x11c255bc45b104a) (w 0x20ca238c44318f6 0x2f7455b84951442 0x13d441782cb08e2 0x20a41b4894b0066)))) (q (q (q (w 0x209400e836b0bda 0x2d92019c46b08b6 0xdac019882708d2 0x301c5da4033803a) (w 0x20a429e85451066 0x741b585ed0886 0x181401988310c3a 0x11c600e836b0bda)) (q (w 0x2a7c6038185049d 0x176c2ee83cb07ea 0xdac2f684710a06 0xcc418861d003a) (w 0x20942388be089eb 0x1874496872109ea 0x741b585ed0886 0x31a2238c0331062))) (q (q (w 0x20a227ac98718ee 0x741b585ed15d6 0x19024a5c471104e 0x17b44a5849518f2) (w 0x20ca4a5c01d06d6 0x15644dc859311da 0xc4428e89a30582 0x244c4c186050a62)) (q (w 0x10a438f899312c6 0xb2c2ed83cb0816 0x20944a5882f0a06 0x20c4238882709ea) (w 0x110c1b585ed0066 0xce414801d105a 0x138c31783871475 0x126c30987390f2a))))) (q (q (q (q (w 0x14f438d85e31212 0x184c0198bb51066 0x2f0a1b5c8290936 0x2f7c2d588310ade) (w 0x20cc3b9874f0722 0x14c429e8909125a 0x126c309801d06d2 0xbd41b744719052)) (q (w 0x10040688baf071a 0xc8454f85771566 0x18bc2b78bc31062 0x1c3c3a786030bc6) (w 0x20ac484892d0f2a 0x742e183691042 0x20a424d86130066 0x181a1b5c47106d6))) (q (q (w 0x85415245598066 0xa341c885b10aef 0xf2c2e98bc09297 0xf2c5874a3b88ea) (w 0x152451d8831153e 0x18cc2b7894b1066 0xda42ac85e30c5e 0x20a424d8033003a)) (q (w 0x24243ca8773104a 0x184c1b5892d0e9e 0xcc30588370a62 0x111418d870486d7) (w 0xf2c214847b088e 0x154c27e85db0e92 0x280255bc4f70b86 0xe341c480470032)))) (q (q (q (w 0x2acc1ba83cd07b2 0x126c1908a9f0f5a 0x184c496874f0e1e 0x152451d47ad8596) (w 0x28ec4a588329477 0x178c31786330ade 0x14843d68831156e 0x1d3c52682cb0a3a)) (q (w 0x20bc3b987950e42 0x11c4484892d1306 0x1fb4410882b0a62 0x20a424d8613003a) (w 0x1eb6019860a88e3 0xdae41b836b08e2 0xfc45c2849d16b9 0x209c01988290c16))) (q (q (w 0x2fea238c01d06d6 0x20bc5f982cb0e1a 0x1c36298853d0a92 0x300416586f3105d) (w 0x314c223866f0e06 0x20cc1c88bb50716 0x208441585530e1a 0xdac41388371052)) (q (w 0x24243b98739003a 0x260c526892d0e1e 0xe2e2988471104a 0x15bc2aa85c506dd) (w 0x178c2f8862f16a2 0x20bc165851d0ab2 0x2f7c419853d0a96 0x74298838b1062)))))))) (q (q (q (q (q (q (q (w 0x1e543b988371052 0x2934496870f1212 0x1eb423888251306 0x20bc6208c228717) (w 0x16845ef88310de6 0x170c3f688211056 0x24243b988371052 0x2e14412892d0e1e)) (q (w 0xdac413838b092a 0x11c62988033003a 0xedc3d780810f9d 0xdbc1b9831906ce) (w 0x17c45a8859700ee 0xb2c2ac85ef0582 0x20942a5853d105e 0x1c3c1c58495170a))) (q (q (w 0xcc1b58827125a 0x11c44198549003a 0x136c3ce4559905a 0x20bc1658559071a) (w 0x20ac23888330a7a 0x24b439085c31042 0x20a441b84a1093e 0xe2c24a8b85104a)) (q (w 0xcc00e836b104e 0x174c303436b8f5a 0xdac63f88368717 0xce00e8033135e) (w 0xdae2ed8b4b0bb9 0xcc3e6830d12ad 0x14045e94471803a 0x118c238860a8ab3)))) (q (q (q (w 0x76019801d0f9a 0x10a4019c3190f4d 0xe1c61c83d71542 0x24b439c872109c6) (w 0x1740f144719212 0x2db415e8b7c8b8b 0x14f429286f396e2 0x1c3619c8b1d06fa)) (q (w 0x110c00e84711045 0x12cc5be44718c1e 0x1e9e2c482c08f3b 0xc14230879d0581) (w 0x74411882d06fa 0x1eb617185288f3b 0x20b43ce832d18ad 0x138c1c3801d1046))) (q (q (w 0x209c22d89090e72 0x20d441b860f08e2 0x14451f44718886 0x11c623888288f3b) (w 0x1f361be83051639 0xdf24a5c40b122d 0xe1c0194a3b8632 0x1d3c271842908f6)) (q (w 0x242449687390e42 0xf5c019c01d1046 0x186422d8825147f 0x2ade22188351052) (w 0x2df2575c07b15b9 0x268c1608b4b865a 0x209c22d846908c2 0x74411882d156e))))) (q (q (q (q (w 0x186451f447188e2 0x118419782c0947f 0xabc16a4ab788d2 0x124c08c8adc855f) (w 0xb0c03d84290796 0x2f2a56ec37d0702 0x2c4e39782e31626 0x1745aec1f903c5)) (q (w 0x2604282856d0aca 0x2bd45d04b9f8702 0x2e7c18c833d1542 0x2ec627c851c973f) (w 0x26045e0c2c3105e 0x2f0421c4bc386fa 0x2a845e0c3cb0e5e 0x2e7c4188bc30632))) (q (q (w 0x744118983149a 0x2e7e29888350c32 0xb041148a6116a1 0x2bd421f4bd38b7e) (w 0xb9448c843e97b7 0x182c5cf88369233 0x2f765c982c0973f 0xb6428285650b1a)) (q (w 0x2f725f0c37d1302 0x11ec1e5843905b2 0x20b45f08319065e 0x11ea5eec8350c32) (w 0x18645e183191782 0x208c5ee883114c6 0x24b43a78b9f003a 0x20d430c8983149a)))) (q (q (q (w 0x2f060ce881c973f 0xc645eec0950709 0x10fc4f88aa115ea 0xb8c29e83cb1796) (w 0x2f9623588290e5e 0x181c5f7c40f0581 0x1ebc1d883a516e6 0x208c41687cf02ba)) (q (w 0x242439c84e9003a 0x20d430c8c2b070e 0x20a4238846b173e 0x1bbc392844896e7) (w 0xbd45e582d307fe 0x147c28e80210586 0x2f9441784f907ff 0x11ac41a88230a62))) (q (q (w 0x29345b98831083e 0x20dc30584e31306 0x24245cf83870e72 0x20d42388619003a) (w 0x2e4c5e547259052 0xddc5654b7385c6 0x2b2e6158bcb0582 0x20b45b985051726)) (q (w 0x10fc5e7852e97cb 0x2f3e17187ad0a8a 0x13e4531841f07fd 0x20c427f8bcf105e) (w 0x1c94411883517ca 0x260c39c8a4d09c6 0xe1c41a86191212 0x11c400e846b173e)))))) (q (q (q (q (q (w 0x2544ea43ff9052 0x1c041944725812e 0x5343e74b9f8ffe 0x2f961be82c3085e) (w 0x1c225f8cb23106d 0x30f42d585650a62 0x161c28285648e13 0x2fc43848833171e)) (q (w 0x154c5cf834d0692 0xf5c30c88211056 0x1c260278319106a 0x2f9403d8b3b0f9d) (w 0x208c3f688210702 0x2e444194be5803a 0x2e4630585310a7a 0x195429882d10a39))) (q (q (w 0x17442f180cf0c06 0x17aa5f8c4f90b96 0x301e2e585d104b6 0xea4611c5f70581) (w 0x300c41983a30e36 0x2e4441b8c070aaa 0x2f941c38bf1105e 0x1ffc37b82b50f0e)) (q (w 0x20b43848831063e 0x208c3f688211056 0x1dcc2228447003a 0x1c8434889090f2a) (w 0x28fc4c18781149a 0x11ec23e804f0632 0xf5c30c892d0e9e 0x2d542154709906a)))) (q (q (q (w 0xffc3848824947f 0x13a21ffc4711052 0x1ebc3e7815d120e 0xe141c3807b0e4a) (w 0x74411833906fa 0x13fc5e7470981e2 0xb8c1f9843f0e12 0x7441188250e5e)) (q (w 0x268c5c98b7c8e13 0x103c48b4b91905a 0x1c343054bcf882e 0xce41be82db1722) (w 0x1c9429283848e1b 0xfb44f88b710c06 0x2df45c782bd081e 0x24045c88c27122e))) (q (q (w 0x7441183390e1a 0xffc4138709083e 0x2c8a386c82908e2 0x182c29e88330ae2) (w 0x20c430b89090f2a 0x122c1f687249647 0xb025f2c38116fa 0xaf45a54b97972e)) (q (w 0x14f44d18b9717e3 0x20da601c60b0a86 0x107c3868c031646 0x74411882d0e12) (w 0x209c23888351052 0x17141c0470987fe 0xb0420b8b868b8b 0x20b44f781b315da))))) (q (q (q (q (w 0xc34301470d86be 0x268c613c6371647 0x7e42e2870d181a 0x20b419c85650ada) (w 0xcec1618b9c8b8b 0x246427c8bc30a3a 0x1c3641a883114c6 0x207402282450cc5)) (q (w 0xf2c57a86ff0ba2 0x8421c843f05a6 0x147428f82c305ea 0x298c41287ed1042) (w 0xe1c38646ff89c6 0x1ce452687810dfe 0x185c27c89091306 0x208c41285c51062))) (q (q (w 0x171641a8827003a 0xce458e8ad106f9 0xb045e78aec8dff 0x1c361af81b313de) (w 0x1c346068c271721 0x15942b681f90dfe 0x1bfe282882d0672 0x304c2a5856f17a5)) (q (w 0xc641968b110ab6 0x14c428e82c306fa 0x208c41688370c16 0x260c52684f9003a) (w 0x20c430b8adf0ec2 0x2e64160470d906a 0x1340ad4ad19346 0x109c37b86630f9e)))) (q (q (q (w 0x178c2e583cf07b6 0x152441985730c0e 0x156c2b0856f15a2 0xe0c18c832d00f6) (w 0xb0c16882c906fa 0x20ac41685310a3a 0x7441187ed1042 0x2934496869109f2)) (q (w 0x2b7c3b089830f02 0x20c4386860b0c2e 0x171420f86ff106a 0x208c413882f0a0a) (w 0x108462e42c9803a 0xb241c384e3171a 0x260c39c8a4d0f02 0x20c430b84f91212))) (q (q (w 0x14142e2841f0dfe 0xffc4138709105e 0x20d4414801d1046 0x2e041c142c988e2) (w 0xffe17189811232 0x1bca238c1590f9d 0x46457545738672 0x1bce61d84908b8b)) (q (w 0x10ac214801f05a9 0xffc070843e8dff 0x56a1ffc72f05c6 0x2d54492881f0246) (w 0x1ec21487cf0e46 0x1c261be83810586 0x11c603d80f108e1 0x1c3615c82d91795))))))) (q (q (q (q (q (w 0x15b4568c05d0701 0x104c4a54aed867a 0x28f61978a3c9297 0x2e0619c85c50921) (w 0x12445c4c0e51711 0x24c25c6c339122e 0xf2c08c842915d6 0x24c619c89170922)) (q (w 0xe0c5c8c02b034d 0x2e425ccc1c105c6 0x14bc29483830382 0x2bd41e584409723) (w 0xe0c18c805f08f6 0x261c5ed4b9d86fa 0x20b41be832d0676 0x2f6e07e81589787))) (q (q (w 0x12d4613c29d0c81 0x20dc63f890c987b 0x317618c83809883 0xf2c1fa8aa10e4a) (w 0x2e765ce82d908ea 0xfc4631c2d908e9 0x1d3c5ce88271786 0x208c41b82c9125a)) (q (w 0xe7c3d78387003a 0x20cc4148c4109c6 0x31d61f782c098d3 0xb6c4ea8c7788ea) (w 0x1c9263cc82d05ce 0x23fc1c1854318ee 0x303c576832f18f2 0xe0a63bc82d0a02)))) (q (q (q (w 0x45c18380e90e4a 0x31ee01f84690c16 0x31f61cf87af070e 0x11d2640c2dd13a9) (w 0x208c01983cb18fa 0x2c7263ec4e3003a 0x31f4413833918f6 0x1ebc63b8c69104a)) (q (w 0x138c1c38833073e 0x208c16488291882 0x31a641b8c7f003a 0x31de29882150b59) (w 0x1844557879f08f5 0x1d743c58c5898fb 0x16bc0db81ef0cca 0x243262cc2610b56))) (q (q (w 0x320e41b88310c22 0x17a2642c45b07fd 0x31f2643c7050f12 0xfd4413872518ba) (w 0x18bc2f185db07e2 0x2b7c3ca874f0ec2 0x32142818909125a 0x15c4308801d1046)) (q (w 0x1f3a63ec8331062 0x321c202842b01fa 0x1e54390862f04c2 0x20745718909125a) (w 0x15c430888211056 0x31f441288331062 0xe7c1cb839b0f5e 0x31a464184e3070e))))) (q (q (q (w 0xb242e18829106e 0x12743014c699066 0x12762f6882d09ea 0x242463ec621103d) (w 0x2c8a24ec49d104e 0x20b44988add11de 0xeac63d4c838672 0x320c63dcb2d0f5e)) (q (w 0x242463e882716ca 0x24944cb849d104a 0x208c2f687450e72 0xcbc384449d803a) (w 0x11d416088270796 0x11a4230882516ca 0x138c1c3860708b6 0x74411882d093a))) (w 0x11c448e449d8bda 0x20b43978ac3089a 0x70985c6 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(14,70375053058094),(25,21270122626719080242988137158177079342),(176,80273610948643),(181,91819019944070),(182,94018043199622),(183,98416089710726),(184,124804368777350),(189,14905419600110310195234),(190,92918531571846),(191,95117554827398),(192,99515601338502),(199,194621209362531),(207,58490920459597166208358579073938997279),(208,10847144907794660253702),(209,10847144912192706764806),(210,1094505017351143470),(211,11275657350),(212,15436406918),(217,14497226953),(231,2170465435547780508135207559380998),(235,3416435),(237,111229772492578133818081326),(238,10994736874783114616842),(239,10994736881380184383498),(241,11544125578),(242,15704883371),(292,11289920813158069854226),(293,11289920815357093109778),(295,12081062034),(296,16241819827),(297,16241811602),(335,139100905865262),(343,12027736546106740891654),(346,14794739153262386675778),(356,8929233008367007137838),(361,12027664488512367419398),(362,12027736546106405347334),(363,276899940508696327518024208211173748053474071068131334),(402,139103992914013),(403,12175256455500821782538),(404,12175328513094859710474),(405,12175328519691929477130),(416,65894353330339971014951115),(417,8634067138824709456076),(437,9003105606939157643476),(453,133605898256595),(455,623995835435588178280642674888),(464,1026944424327389391),(473,132506252353582),(495,12470404365078758055954),(496,12470512451469814947858),(497,12470512453668838203410),(500,14430150803),(511,8523368657784785199150),(526,9335146996967260479701),(541,8412683686993852940435),(552,1026944424662982860),(568,10552217732326986465312),(570,1094503916161794094),(590,5132051339612080017815436285116462),(594,1026944424931451080),(595,7969961829225159319755),(598,1139544312226996437),(603,1139536065151606984),(605,8892127833991449681951),(634,9335147001365508333783),(637,194620672491619),(638,194621209395299),(639,16242262243),(641,15705358563),(642,16242229475),(643,1067481768574460076),(668,1621353597059530792),(669,1621357445551554600),(680,1080992019110232232),(684,1094503917571203273),(697,623994928667413969166757707983),(699,1540145),(704,11544125595),(705,16980312245),(706,13429788193594314162220),(717,1080994218401956012),(718,76171219020335037466517712),(719,1135039063399170220),(731,10551929453568162258970),(738,10552235746725495947296),(739,7707632599821125204926016757661747),(756,1675403390463148084),(757,1675407238955171892),(767,1135041812513849524),(806,233105056022622),(810,14351864145614343323654),(811,8486466158039661658246),(812,14499438098204019736582),(813,14647012050793696149510),(814,14315123789751604543522),(815,2312442300355490579888528234397714),(816,14942159955973048975366),(817,15089733908562725388294),(818,15089887040847405711394),(819,1896072624640409638),(820,31435871654542306642804758),(821,38690127670122965797306400),(822,3547451),(823,14647165200672710262850),(825,3350797),(828,3350799),(830,3481873),(831,3514641),(832,3547409),(833,3186967),(836,3383583),(840,3514655),(841,157788509519966),(844,3318049),(845,14499591230488700059682),(846,14794739135668052885538),(847,14499591248083033849922),(848,237503102533726),(849,990912324880752787),(853,3350827),(854,3383599),(857,166584602542174),(859,11179303431549678649392),(863,3350833),(864,3186995),(865,963869287847886934),(867,3350835),(868,1400645325454360590),(869,1058466322848465038),(871,3547447),(875,2580783),(877,132506990731472),(878,13208332681418425950255),(883,3350845),(884,80273610948709),(885,3187043),(886,13097638698481107927106),(887,3187015),(888,127558852821208),(889,1026941125121343642),(890,21269615559050743809829540848082346001),(891,15052993570294320398402),(892,3318091),(894,8560329705974331457736),(895,6937391252185562137352696987500616),(896,3187019),(898,14942313105852063088706),(900,708171525870366083499755421728),(902,8929206035155875651785),(903,3514703),(905,3187027),(908,856691382891383663475881893919),(909,134156593717464),(910,316941969902780279295553617942),(912,3514711),(914,932325396946477102),(916,936862535235461255),(917,80273610948638),(919,1040450275608510671),(921,307039356319764441765379637314),(923,1035908187906162790),(926,73450951463264434129682638),(927,7160225418876249407119981298810960),(928,1058466873409683661),(929,184176788586590),(931,1089951383434608754),(934,3383655),(935,3514715),(936,94905178363249321801343002),(940,1080944184179867760),(943,3383659),(944,3416427),(946,3481963),(952,1053922586415644778),(954,86441664446133808216096785),(955,3481969),(956,38690127755702903992205394),(959,3039535),(960,3449203),(966,563003285842886688),(967,50030866325531),(968,38690127629586719383674911),(969,4612122917624390877215),(971,38690127656593473002684442),(972,1544791853705740358),(973,891425031278863905493223014470),(974,2028463814962558657141726528421931),(975,134156726853715),(976,1612416766616289350),(977,62871780481828375611097134),(978,188574835097694),(979,8892398125847609508040),(982,1044962122311327951),(998,8486479672687237652682),(1015,11437373169657520209951),(1017,80273610948662),(1019,80273610948666),(1021,927821796849270862),(1023,14315123807345938333762),(1025,981864992377716826),(1027,1008886590141939807),(1028,8412526043962317013138),(1029,1085489020191482032),(1031,316950433490434827109089804336),(1033,15101198541),(1035,11326598117525976858630),(1037,1135006073687965820),(1139,1094495120471548102),(1140,1008885488952279089),(1141,13429788191944845393964),(1142,12322934001327489499206),(1143,125359158403281),(1144,113813011112078),(1145,11142049619144025038865),(1146,936862535235272838),(1147,2941231),(1148,94017909022854),(1149,932357836364718222),(1150,1008859099196284955),(1151,1094503917638443206),(1152,15503917257),(1153,1035947767907999771),(1154,2892063),(1155,13023824671998182866958),(1156,227057742069854),(1157,38690127656611067336474650),(1158,194072393236574),(1159,38690127670122965528870944),(1160,1080943081916342302),(1161,3481959),(1162,1914086473058533414),(1163,1058466873409683663),(1164,972895730972352647),(1165,1026940026280878283),(1166,8412692695292820635790),(1167,38690127742188257222049872),(1168,1026937277300465809),(1169,8412670174545636294795),(1170,3547423),(1171,11142297321521979711530),(1172,9039999100585275711690),(1173,1661854653933240334),(1174,235304079278174),(1175,2482463),(1176,465553802615604145432106890351835995291680),(1177,1026938926232289415),(1178,15705260155),(1179,86441664500191847218667534),(1180,15034171487),(1181,11142315338119512449038),(1182,1360145914559447054),(1183,8043712770668483002454),(1184,282280554095039643588122443794),(1185,118211527385238),(1186,72846267160992591470190726),(1187,11179150264627227738126),(1188,15101296855),(1189,1058466323519676623),(1190,139102986125452),(1191,1026940026213769419),(1192,125359426855066),(1193,1900759),(1194,139104530088114),(1195,15101198537),(1196,12684591162),(1197,132506252411087),(1198,134156593594569),(1199,12684591134),(1200,3514721),(1201,3481935),(1202,24181431293125797785845777),(1203,1876193),(1204,132506252411081),(1205,2744623),(1206,3449143),(1207,86745150360733360006496288),(1208,14631485535),(1209,85221144477754),(1210,3383643),(1211,138553095839802),(1212,3416379),(1213,1134987379708313724),(1214,1008886590141939808),(1215,139103523578063),(1216,1040449725382910154),(1217,230906032767070),(1218,1139531116141191322),(1219,125358889951436),(1220,119861130412127),(1221,3481903),(1222,14362984543),(1223,2810167),(1224,16980418780),(1225,3449175),(1226,2810143),(1227,3383639),(1228,1292563883072307222),(1229,125908712800351),(1230,117658147283078),(1231,38690127656586875127513102),(1232,3547439),(1233,1139536064883155144),(1234,8707921672962785788108),(1235,3416445),(1236,1999063),(1237,1085494518957662409),(1238,16980418748),(1239,16980533464),(1240,15034138719),(1241,16309330098),(1242,1589797059895279630),(1243,139104530219186),(1244,139104530301148),(1245,1094504467595583658),(1246,71032878368518053767520456),(1247,3383631),(1248,2892111),(1249,3416411),(1250,2842967),(1251,968388282987126926),(1252,1049456368438526038),(1253,139104530268376),(1254,10551947470165694996502),(1255,69521315265630145689002184),(1256,13825204270),(1257,990912328639307915),(1258,80273610948654),(1259,126458870415455),(1260,1053905541636317214),(1261,8929278097140443013215),(1262,15369764959),(1263,16309330130),(1264,232747236229651964539936358414),(1265,596757225119620152176533700742),(1266,132505111175335),(1267,38690127656578077960617998),(1268,229),(1269,132505715417264),(1270,129206173802669),(1271,1135039063399211180),(1272,1080987070167130256),(1273,1040445877024571527),(1274,792727552393306248),(1275,132506721845357),(1276,8080646800016091431062),(1277,1035947767102824487),(1278,113812742193233),(1279,1135037413930401964),(1280,2028448957264014187361744988487686),(1281,2028404384168011861222355525255174),(1282,8707872123468460720224),(1283,11142315338119445266446),(1284,797219607349960847),(1285,977373487780929670),(1286,936862532081139847),(1287,114856992344515369245704252),(1288,61484137663793039905343294851823525986),(1289,8892357580805304344780),(1290,129207784038539),(1291,279805884528902140591339610126),(1292,1139543212648317098),(1293,15034073183),(1294,129207650312287),(1295,139104060407925),(1296,1139544862318485724),(1297,15033163830),(1298,111830139837875022511693879),(1299,9335079442422691348680),(1300,7969930299079226622057),(1301,12507342870528068485154),(1302,15033163822),(1303,128657893703775),(1304,109412288167125514036142127),(1305,761188061149233288),(1306,1085481323140268174),(1307,139102986403949),(1308,15975429839976319565866),(1309,114363102445643),(1310,1085496717980852429),(1311,12617996333166656897070),(1312,139102986608828),(1313,911193692718942731579859763280),(1314,940873120095352196768440483900),(1315,1040445877025054862),(1316,1094495120404332698),(1317,111225898334040836727767088),(1318,3449191),(1319,1040449725315760270),(1320,118211594215559),(1321,1026942225639637192),(1322,968388282987135177),(1323,1103507267595632840),(1324,968389382498336903),(1325,1026940026280837319),(1326,1026942225236984008),(1327,15571026037),(1328,14497259701),(1329,1769577),(1330,14496964777),(1331,15680281961188467228714),(1332,1085491219147604166),(1333,16616688732438838669006218255830958086),(1334,38690127670122965797371984),(1335,1085492869623087313),(1336,1049464071731683532),(1337,15101264077),(1338,1026944424931369167),(1339,125359426830543),(1340,1026944424662933711),(1341,1998953),(1342,139104060383445),(1343,9335147005764158841032),(1344,132506990739601),(1345,106389641527148872540094481),(1346,3023201),(1347,1094495120471548054),(1348,1139539913039519898),(1349,133605831188693),(1350,1094498968963555482),(1351,1058466322915647686),(1352,118211594494102),(1353,79168461332495),(1354,120410617782426),(1355,2842911),(1356,15101173905),(1357,38690127670122965797371936),(1358,15101239504),(1359,316949526242582217286463668303),(1360,563003285842837578),(1361,2028466290842674116885172300431366),(1362,127007620407462),(1363,1139544860908822701),(1364,232749654376493142173167042574),(1365,4126130648087052356507011271050266403307864123),(1366,132506990739625),(1367,13356005721448725102666),(1368,132506654998704),(1369,12765709902292852490266),(1370,2028466291749516060052333485178886),(1371,1058471271321952459),(1372,125359426838732),(1373,132505111232617),(1374,72846340947971635288604845),(1375,2596388618048038926244901537660942),(1376,133605831123122),(1377,1040449725517127830),(1378,1843413),(1379,114363102093451),(1380,262466865186225991416331452422),(1381,344405969237793044558499687455897939484879),(1382,111225898279994892151955529),(1383,968389926751002670),(1384,936862535503929483),(1385,94905178255162380384550943),(1386,1103515514671038664),(1387,111225898279994892219064399),(1388,1085494518957285542),(1389,133605831123154),(1390,465553802291055877585775388157457776099360),(1391,228707009511518),(1392,1053962173263995023),(1393,4868357699505024922893391837495342),(1394,38690238463189494440640604),(1395,82473305383047),(1396,124524082349806706056069180),(1397,10552181676588711280666),(1398,1058470171206344843),(1399,1999061),(1400,100949475365906288218857546),(1401,8634058125577939419334),(1402,118207634554926),(1403,606660443054860831728525230280),(1404,9298244509318241714380),(1405,38690127656592922642825242),(1406,38690127656591273710993430),(1407,118761685926023),(1408,114363102478471),(1409,16309223637),(1410,968389382498762887),(1411,199569951375454),(1412,1950088878576943126),(1413,1900633),(1414,860249),(1415,8486475169637500305608),(1416,4868357699505024922895590995083310),(1417,8929264583050610270415),(1418,13651563459142507708466),(1419,990895284128211084),(1420,9335151511563212128460),(1421,15101263965),(1422,8486466158589753508040),(1423,16376406231),(1424,123709823836368),(1425,134154915815625),(1426,1843408),(1427,1999073),(1428,15101296853),(1429,1896072624640639046),(1430,53329401225233),(1431,79171347136545),(1432,123615875086320927760375818),(1433,958553),(1434,1843420),(1435,15503917225),(1436,16309223605),(1437,67962582286409492337299852447543574538),(1438,1094507216106094805),(1439,990876590350131339),(1440,8966158070098450620623),(1441,8523328116587884527662),(1442,981902380739747991),(1443,76171219020334487710703824),(1444,13356465095208189386826),(1445,73148129640483477639520461),(1446,262474119589653374185372729350),(1447,12507189738243388162054),(1448,98967590600750),(1449,134156727500883),(1450,5838848023),(1451,1085495618603483340),(1452,120960976576539),(1453,1094507216106168533),(1454,15906201738),(1455,38690127656578077960650774),(1456,124524082349806706055938108),(1457,1026944424931328200),(1459,69521130771167260804972683),(1460,1085496716772638893),(1461,9298244509318174679241),(1462,9298240006267967611082),(1463,76171182140359338062610634),(1464,76171182131347190535807180),(1465,76473487355208345910436047),(1466,118761685827607),(1467,91819019985034),(1468,2028466291749552967052931537059858),(1469,16175005865),(1470,8929215044004330766538),(1471,259998239548057189669654773800),(1472,5801351044961842555010750104322080),(1473,7969961829221534875694),(1474,8966108532151884111918),(1475,8117553799512282800174),(1476,8080624278169260875822),(1477,139102986125460),(1478,8670960626971994349614),(1479,16175128792),(1480,1040455772696862918),(1481,16980312277),(1482,2068998919981883390543564107759622),(1483,76473413581748347780825288),(1484,8597223188074033963175),(1485,65286717175174129274044496),(1486,258930137233191315080716328393940664587454946910887982),(1487,2150183031385254387290908018622474),(1488,118761685434451),(1489,1026942225304133832),(1490,1139545411738632373),(1491,14462706768234112671750),(1492,1062978719844114637),(1493,16980476124),(1494,139104597450957),(1495,2312442308819152052944432278290450),(1496,13208386729564038815814),(1497,1612416766616059942),(1498,316949526463956658069439184975),(1499,1139544860908650542),(1500,139103523545288),(1501,1139540463399272636),(1502,139104060244014),(1503,13651612998738408783922),(1504,56627936157703),(1505,8080642292567770710062),(1506,128107601535126),(1507,13466573562360965169186),(1508,118761685827667),(1509,8929206035155875692742),(1510,132505110683753),(1511,1103511116020621519),(1512,916182623507745332878251966514),(1513,4888645091095336919995631533359150),(1514,132506722107537),(1515,132506990485703),(1516,132506990485680),(1517,86441664482175249685929998),(1518,932356186828841099),(1519,911162559152462534475478999119),(1520,5132048863735691331864512293363914),(1521,1094504467595583690),(1522,4908887883897574577143220932845614),(1523,12322848430735546228806),(1524,67963555842068352477073370509482319890),(1525,6937420966373282454330931436748870),(1526,31243321877580584061201579937868077580969868541986),(1527,1103507267192979656),(1528,8929215044004330725581),(1529,8966176086145489240110),(1530,986373539807412270),(1531,10215804678950112822160357106960881687566608594767936228811613710127325256),(1532,1058470171004977307),(1533,1085496717980950733),(1534,8117553798961653923886),(1535,1026924630433398923),(1536,6775141880085588885621298107613254),(1537,5132048863433570611470692345626831),(1538,13355992207350704087117),(1539,921139219441979310386612699218),(1540,1094503916765896843),(1541,12684976266),(1542,9335110971469044867274),(1543,76171292834334579537559598),(1544,127008761258150),(1545,16175005897),(1546,1040450275608019079),(1547,2596388618048186500197491214073878),(1548,1139543212648243401),(1549,33618462934167355584661814948799622806835747471392),(1550,1085492869623152852),(1551,1135041812513849533),(1552,111528129662833258087972896),(1553,1139545411201630408),(1554,15053056623988175429650),(1555,16980541660),(1556,15101239342),(1557,8929206035155875668169),(1558,8929264583050610270409),(1559,9298244509318174605513),(1560,118761684885527),(1561,916142128071627733735354294322),(1562,120960977158219),(1563,1860057022566481979),(1564,14563328046),(1565,125359158419656),(1566,16980541659),(1567,3724368744495445259213762556098501381221564482),(1568,1589909215517589550),(1569,139104060407981),(1570,132506990542993),(1571,127558852821160),(1572,1139544862318362829),(1573,106393478589529442245804064),(1574,1085492869019107532),(1575,127008761258182),(1576,76473229087281614337671356),(1577,871548477895258300936702566480),(1578,8560329705974532849870),(1579,15302598860),(1580,500916914128878184984395749612371084550178),(1581,130306826453197),(1582,114363101986891),(1583,120960977617043),(1584,564567156914854504724933165102),(1585,73450914479692748351397934),(1586,139103993299117),(1587,2072752),(1588,623994323613726393757044768814),(1589,118758598426769),(1590,16980344941),(1591,1139545407443238958),(1592,990895283994206356),(1593,15101263953),(1594,8966144556550051135635),(1595,13577853074278777233516),(1596,601709892007925292405208727598),(1597,932355630294220833),(1599,8389615662),(1600,7637857379452061827118),(1602,1040449725382909998),(1603,289712427268365160154757873716)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2255201,get4 s2255201 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2255201 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xeac22d8b410581 0x2cb464287af074a 0x17b44d44b41905a 0x207a5b2c2c918d2) (w 0x127441889090c3e 0x6c16a4c7d8e72 0x1e44091815b1907 0x3216496869101fa)) (q (w 0x1f3a644c35714a5 0xf3434f86fb190a 0x2084415861d0066 0xe6c1cb849d1062) (w 0x20cc271881d0a32 0xce63e801d103e 0x17b40198c3d104d 0x10a430f87a48067))) (q (q (w 0x208c1c182c3103e 0xf2c0738725003a 0xcc28185db0bba 0x138c1c3839f0f5e) (w 0x20c45b2882518fa 0x208c63485ed093a 0x20cc1648829003a 0x18bc2f1836a8067)) (q (w 0x127619c8c0e879b 0x2c142498c0917e9 0x317a5b2c3f10672 0x2fd639283f7096a) (w 0x31641308397190d 0x12744134c598c5e 0x20dc30886131062 0x74411890d18d3)))) (q (q (q (w 0xe1c5a084e8921b 0xf2c5504b4187fe 0x31e447f854308ea 0xc64197833d104e) (w 0x303e41b8c0f093a 0x24243b9879518b1 0x303c418857115c6 0x170c3f688211056)) (q (w 0x111c63485191066 0x24345a08825088a 0x744118443106e 0x9842048c86921b) (w 0x303e19e83809683 0x1ebc62cc72513aa 0x31e61c3839f1232 0x18ba63ec3e715b5))) (q (q (w 0x10e25a0c6351682 0x24845ce4c6398c6 0x13a45978613105a 0x318c1fa83e718f2) (w 0x209c309892d0e9e 0x74411882516ca 0x110c41982c91052 0x209a5cec8370066)) (q (w 0xc6419c8c799542 0x1474161842106fa 0x1c142d1874909fa 0x20ac1c383971682) (w 0x111422385531042 0xe0c16e8c58990b 0xfe262cc7250756 0x208c62c84751606))))) (q (q (q (q (w 0x2c72645c46b003a 0x2a841608319074a 0x31ec23a83cb07de 0x2cb43d7882d1916) (w 0x2fca645c01d1046 0x1c9462c8381074a 0x31ec23a4bf38672 0x322c4138bf307ee)) (q (w 0x32142748b2d0f5e 0x24244c18795149a 0x20bc22188330b86 0x31fc20f801d1046) (w 0x20dc4868c41173a 0x2e7641482c90066 0x1e1c29a81ef0d39 0xe5c2f485ab0b5e))) (q (q (w 0x18bc5a0840904c2 0x2b8c3b98795159a 0x20c430885711212 0x20dc486882f173a) (w 0x20a43f688211056 0xcc41982c90b86 0xcc22182c9135e 0x17a619788fa8067)) (q (w 0x20b462c87250582 0x26041ac85ba8f0f 0x11d247dc3a30a7a 0x28f416d82c10816) (w 0x2436416850111fe 0x1f3c03d8bdb1039 0xe8c2dd83590702 0x1d1449284610582)))) (q (q (q (w 0x74411882d09ce 0x14f4414845b104a 0xec45ea4ae38066 0x2b8c59687af173b) (w 0x74411890d16d6 0xcc29e88290592 0x158c2b783cc921b 0x15243e685bb0672)) (q (w 0xdf21e6c2b90752 0xb0416183a3065e 0x11d41e5840b0852 0x1cec4cb89a7079a) (w 0xf36412882d0e72 0x138c1c38ab70f99 0xdaa1e6c82d079a 0xd644e785bb0c02))) (q (q (w 0x11a41d882c10f9a 0x2a6c59687af08c2 0x208c41683cd0a06 0x284a1e6c45b003a) (w 0x252c3e68a138746 0x184c41888270672 0x116c48683cd0c22 0xcc1648829105a)) (q (w 0xf3641b801d1046 0x1c6c39785d30f59 0x152457c490d8a7a 0x1e8a55bc2c10752) (w 0xb042b483a31232 0xfd41f3882d034a 0xea452a47a398c6 0x11ec18c87a315c7)))))) (q (q (q (q (q (w 0x2cb4273873912ea 0xfd456787870f5e 0x318c41383cb07ce 0x1e1e41b882916ca) (w 0x2bd4567c3f50879 0x27525b2c0950e4a 0xe041988af5159e 0x1ebc55b8acf96ca)) (q (w 0xe1c48c8b2d18fa 0x2a6c484873909c6 0x1e1c41885030c22 0xb24414882d121a) (w 0x20dc00e88230066 0xadc4de4787879a 0x152c0d28bd2937b 0x20b44de860b0a92))) (q (q (w 0x265c51f4af5971e 0x138c23a87390796 0x208c57a83870752 0x1f3a23ac825003a) (w 0xadc58e8359033e 0xd141f585da833f 0xae42f78b1d16ce 0x1ce40cf8b65956e)) (q (w 0x20b45c785031212 0x208c23a88310c22 0x29b20cfc837003a 0x20c4308819f070e) (w 0x20a41e6878708ea 0x67e41b80330592 0x27542a4833d0f45 0x318c1fa89190c16)))) (q (q (q (w 0x20b463183e71426 0xf2c1f88c78879b 0x11c428e843d0aaa 0x11c61be83810586) (w 0x11ec0638401175d 0xcb4198882713aa 0x16ec29884710632 0x13a417c8b410ade)) (q (w 0x107c2e188211056 0x24243ca87391232 0x2934496874f0d22 0x1844486882f1306) (w 0x208c22183cd1062 0x1eba238c347003a 0x24642388b2d159e 0x11c600e88230886))) (q (q (w 0x11c423acb03156d 0x110c1e68837105a 0x11d2238c01d1046 0x20b41e684710746) (w 0xf36221801d1046 0x11c600e8af51045 0x2074090819d0cc5 0x108429885210f9e)) (q (w 0x11ec23f85bb07b2 0x1bdc413831906b2 0xadc1a389cf163a 0x111c3f688211056) (w 0x20bc3088825088a 0x260c3a78a4d16ca 0x2e3c3088503125a 0x20dc41684711062))))) (q (q (q (q (w 0x744118443079a 0xf360678654833b 0xea4238cb030581 0x67c221819d0746) (w 0x208c1648829105a 0xb020cec033003a 0x67e2c38c1914fa 0x140c23ac53d0c09)) (q (w 0x67c160840b0bb6 0x11a42f6882d175a 0xb240ce85ed0c0e 0x2b841c140338066) (w 0x27320cec2e31302 0xb64579419f81fa 0x1556131824e8593 0x209c1e58c3b091d))) (q (q (w 0x207c0cf842b0232 0x20743e78b550b6e 0x2a5c0ad4787905a 0x2436091847f0f47) (w 0x2ada52ec35714b9 0x2a142754a6d8746 0x14c45cc83870b56 0x29f617187ad0a5e)) (q (w 0x1ddc2ae8acd0f39 0x2b7c3268b110ec2 0x74410882b09f2 0x20c441985710c1e) (w 0x10b464189e68f3b 0x55a567c9831326 0x76408f855f0096 0x1bbc5988ace95c3)))) (q (q (q (w 0x136c1cd86f70ffe 0x1eb2567c4a1093e 0x14c457c4af58a7a 0xe04161832d0a3a) (w 0x24945c04b318706 0x13ac1728745070a 0x2e3419c838717fa 0xcc24d8827092a)) (q (w 0x2d9600e88231052 0x1e742b88a7d105d 0x208c5b2883109fe 0x126c250849f003a) (w 0x20cc41a88290066 0x14145fc8b7094fb 0xb941c28029182a 0x2d9619c849117fa))) (q (q (w 0x14bc186802f18c1 0x1eb45c383ff087e 0x13fc3ce882f05c6 0x20b453e844316ca) (w 0x209c250849f092a 0x20a401988370936 0x29f641a801d1046 0x275439282e70709)) (q (w 0x1414072812d13e2 0xce42b9849116fa 0x207a5b5cb8d122e 0x20ac2758acf15c2) (w 0x20a401987ed1042 0x242439c8571003a 0x2b7c3b0892d0d22 0x110c26d8b9a959f))))))) (q (q (q (q (q (q (w 0x20c43ce8571159e 0x20cc53e882516d6 0x127c24a801d1046 0xcc24d88270942) (w 0x20dc41a860f1052 0x24944cb893094fb 0x20a427587450e72 0xcc24a8b8d070e)) (q (w 0x78a498c01d1046 0x14142b2856d0b16 0x4b45e7894b0e36 0xe8c1d484910582) (w 0x12544168b8d0672 0x20a4019849b104e 0x2ada567c01d1046 0x1244247832d07ca))) (q (q (w 0x2cc403d81570232 0x2934275838715c3 0x24b44c187390d22 0x2bd441784f91212) (w 0x126c4138495105a 0x20dc30788290066 0x7441188251062 0x2b845c38a6c96e3)) (q (w 0x260c3488a4d105a 0x2bd441784f9125a 0x12544128b710886 0x20a4019849b104e) (w 0x20dc307801d1046 0x11845a54a6d9062 0x20b429e860b18ae 0x126c4138495083e)))) (q (q (q (w 0x7441188290066 0x20dc56784ff14da 0x1ffa570c83514fa 0x12428e865505f6) (w 0x2d7c0ab80fb084e 0x34c1e5848f0232 0x156c31485cd0b96 0xe1c56e83190ac2)) (q (w 0x1d840eb8a4d09d6 0x260c39c86910e42 0x13e4484892d15be 0x20844158ae1105e) (w 0x128424f84950fda 0x20a4019849b104e 0x20c400e88230c1e 0x20dc56784ff14da))) (q (q (w 0xf32213c83514fa 0x17444f38b5f008e 0x1e6c210842505a2 0x2b7c4c181d7149a) (w 0x1d6c5c7882f09f2 0x110c22387ff0e0a 0x20c427f8a6d084e 0x20ac53e85a1159e)) (q (w 0x128424f87ed1042 0x20d430788290066 0x261a1e6c7cf106e 0xfc42458427865a) (w 0x208c24a882d170a 0x126c41383cd003a 0x18a64148033106e 0x63c56e83191621))))) (q (q (q (q (w 0x1a4400e88230a32 0x20c4308892d0e42 0x29b61fb8c5e8f37 0xe1c1cd86ed0f35) (w 0x20cc484873909d6 0x20c430888211056 0x14fc394852c8ddb 0x275416082e70752)) (q (w 0x123c19d832d07d6 0x14b2394c82d0922 0xb9c1c1802b0a7a 0x1bb4394812d13aa) (w 0x170c31488251262 0xf34536849f0942 0x20a441b849b104e 0x744118033092a))) (q (q (w 0x24944cb87868e53 0xea427587450e72 0x24c43768729070e 0x20942e184a1093e) (w 0x7441183cd0c52 0x20a441b849b104e 0x12457d46ed8066 0x1c545608003046e)) (q (w 0xb740668beb0582 0xe0c0aa81570586 0x464575881f0f9e 0x4c51f83cb091e) (w 0x2b7419d832d13aa 0x1a4439084eb070e 0x1844484892d0e72 0x1bb449888310a06)))) (q (q (q (w 0x127c3f68821105a 0x29b431488250b86 0x209c00e8823079a 0x125441488370936) (w 0x76c30546ed8066 0x20cc48485710ee6 0x20c455b82c10c22 0x123c19c832d07d6)) (q (w 0x208c41b882d0922 0xa3c12441db803a 0x198c024828b0512 0x25e407e80f502ae) (w 0x24b456f8b5f0d22 0x1f3c00986150d8e 0x464096881f13aa 0x136c22386f703b6))) (q (q (w 0x209453686ed0886 0x209c1e685c30c52 0x20dc24d849f0942 0x20a43f688211056) (w 0xff20edc033092a 0x11341fe43cd8816 0x744118b730e12 0x18a63a2892503b6)) (q (w 0x26041ff832f130d 0x74411882d07ff 0x24741d280988d8f 0x20b45b9844d130e) (w 0x38439746ed85c6 0x1b1a384c2e3087e 0x18a4003800b0dda 0x76c00e8823104a)))))) (q (q (q (q (q (w 0x13ac1c383fe8c53 0x208c412882d0c52 0x190a1ffc829003a 0xe1c4c0819d06b2) (w 0x70439c829f09d6 0x13fc29785291212 0x209c41a861907fe 0xcc24a81db1052)) (q (w 0x209400e882305c6 0x39406e8ac2833b 0x1f3c3c7815687ff 0x11345c9462980f6) (w 0xcbc16c82c10d8f 0x20b431483810706 0x1a4400e882303b6 0x1ce42758387125a))) (q (q (w 0x1472376c8291212 0xb5c2d1851f0042 0x13e4603846d0ab6 0x24b43a7882f0c46) (w 0x293456f81d70ec2 0x1c143c486191306 0x208441588330736 0xcc4148499092e)) (q (w 0x1ca437688308e53 0x76c484873909d6 0x1bb641288290c32 0x15942b3833d03c5) (w 0x198a192c587064a 0x14743b783dd0042 0x161455581d90a3e 0x16ec0f6881f0a62)))) (q (q (q (w 0xc642c9855b0ac2 0x1fb4410837d15e6 0x209c30c84990c46 0x76641884f90b42) (w 0xc642398aeb0701 0x14c42dd856f0ab6 0xe1c0ec82c30a3a 0x1d840eb8a4d09d6)) (q (w 0x260c39c86910e9e 0x13e4484892d15be 0x141437683251062 0x20d430c819d105e) (w 0xcc0ed8829104e 0x2dca0cec01d1046 0xcbc5f041d98886 0x1b1c38682c11596))) (q (q (w 0x208c41681d90a0a 0x2c4a0ecc443003a 0x2f0416b46c78886 0x180c2f185cb08da) (w 0x1474291853105fa 0x13e422180331052 0x75c3b0892d0e9e 0x20bc4c18a4d15be)) (q (w 0x2f2460342d78c32 0xb0c17a87050f12 0x188c410882b05ae 0xcc24b849903b6) (w 0x13e422188251052 0x18644178adf03ae 0x6740ec88310d8e 0x76c00e8823104a))))) (q (q (q (q (w 0x1e0a0cec827106a 0x18a41c141d98e42 0x13ac21483870586 0x24b439c86910e42) (w 0x186400e88231212 0x20d40ce83d71052 0x28dc2d542d7904e 0x125441989090ee6)) (q (w 0x14f429880330c32 0x20d459b829f0c16 0x1ce43b98c1a88db 0x154c19288331212) (w 0x76c30c801d1046 0x301a192c0331052 0x20c427c8adf03ae 0x11b44178505064a))) (q (q (w 0x136c22387050f12 0x6741eb82d70886 0x209c24c84970c32 0xcc41488211056) (w 0x67641a81db0c46 0xa439c8c4b1829 0x16c5c089d50d12 0xe1c1f98491070a)) (q (w 0x20a45c689170672 0x208c1718033092a 0x29440d342d7803a 0x26142e28384864b) (w 0xc941f282c1065a 0xe12192c2e3105a 0xcb44c289d500b6 0x1c2421f82c1005e)))) (q (q (q (w 0x1ce42758443170e 0xe1c18683250d12 0x1eb42978b990382 0x20b417182d709fe) (w 0x67401984951052 0xb5e00e882303b6 0x24c45be84431725 0x208c01984950672)) (q (w 0x20940ed819d003a 0xb6c627432585ae 0x14f42fb860488db 0x18a62368b970582) (w 0x13fc1e5848b065a 0x20b40198495064a 0x74411819d03b6 0x125441686288d8f))) (q (q (w 0xc9427f81db0066 0x74411837d065a 0x1e942144629833a 0xb5c41286290586) (w 0x20d419288310c2e 0xe1c48746298d8e 0x20c430b88290c52 0x300a314c835064a)) (q (w 0xb5c19286290886 0x208c0ce81db105a 0x16ec41942d7803a 0xb0c28e85310b46) (w 0x156c1c383830ade 0x1d8452684eb0b8a 0x2b7c4c187390d22 0x185c27c8909125a)))))))) (q (q (q (q (q (q (q (w 0x123c48b83191062 0xcc24a88290916 0x20bc0ce801d1046 0x3032192c83505ae) (w 0xe1c5c445a38672 0x1d840eb84eb1422 0x13e44848adf0e72 0x20a42d188310c2e)) (q (w 0x6740ed8033092a 0x20bc282801d1046 0xc96192883505ae 0x7441184950b45) (w 0xb5c28281db033a 0x111c39945a38066 0x2b1c5c18629904a 0x188c410882b1712))) (q (q (w 0x3014203844308d6 0x2e0a363c61709f2 0xd7c16046ed93a6 0x178c181863d0e53) (w 0xf2c24485cb070a 0x18a44168b870dda 0x20a4410882b0d8e 0x101c221846b0c46)) (q (w 0x28442e28c05064a 0x75c0ed84f90ec2 0x1a44019849515be 0x168c4188617125a) (w 0x67441a82d7105e 0x18120cec01d1046 0xd641be42d78a8a 0x12262f68640864b)))) (q (q (q (w 0x6742d1c495053a 0x122a0cec03303b6 0x76e19689851712 0x1e5a2e2ca850b61) (w 0x261408c881f0c3e 0xa3410082370b36 0x208c31e86410bba 0x18a62f68831003a)) (q (w 0x2072363c2e31785 0x1f3c41282c30f22 0x14c430786c70a52 0x15c448487730b56) (w 0x183c26f84dd1066 0x209c24a8b8d1062 0x20a40ce80330936 0x317a376c01d1046))) (q (q (w 0x2754399c2c107da 0x1ebc5f2833b065a 0x1b1c5c88b2d05ce 0x30bc5c684ff105a) (w 0x12545c684ff0dda 0x20dc24d8827033a 0x7441188290066 0x252c5b246c7906a)) (q (w 0x1e4441246ed96d6 0x14a43e787ad0586 0x24243b985ab0a62 0x1bb441884ff0ae2) (w 0x20741d283ab0582 0x12544168b2d0f5e 0x209c0ce84df09ba 0x208c41480330936))))) (q (q (q (q (w 0x20dc41a860f003a 0x30d23b7c8330d8e 0x15bc392855b0256 0x29343b085bf1662) (w 0x1f3c4c18adf0976 0x20c4417879d09f2 0x127c24a8b8d0d8e 0x1ebc41a860f0942)) (q (w 0x20dc24d8827165a 0x208c414819d0066 0x1bb43ce46c7803a 0xeac3b782c1105e) (w 0x1ebc36383b1074a 0x74411882d165a 0x128424f819d092a 0xcc41b849b104e))) (q (q (w 0x2d0a363c8351052 0x1bb61c083830676 0x2c443b984f71485 0x122c18c83771212) (w 0xe941d582c107d6 0x2cb43d787250dda 0x29b40ce84df105a 0x20c42b88c69092a)) (q (w 0xcc24d8827093a 0x7441186c71052 0x2cba24ec8371066 0xec4597476f8e4a) (w 0x29b43b786ed093a 0x20dc24d88270d8e 0x20a40ce8033092a 0x43a24ec01d1046)))) (q (q (q (w 0x9c01882c101da 0xcec19689d505ba 0x1dbc41683810706 0x126c41386c714da) (w 0x6740198495106e 0x1e0e00e88231052 0x1bdc0f486bf0445 0x16bc566855f0a6a)) (q (w 0x2b7c3b987610b56 0xfac24583191212 0x20c416086110ae2 0x1ebc5f983a50756) (w 0x137c410882b105a 0x29b40ce84a1093e 0x209c00e88230d8e 0x125441488370936))) (q (q (w 0x2cb441987830066 0x12744178829033a 0x30c25d87ce8447 0xcec4ea8027093b) (w 0x88c1d883810706 0x29b43b78b2d0f5e 0x7441184950d8e 0xcc41b849b104e)) (q (w 0x10aa111c829033a 0x70c14f44bb87ae 0x51c26fc0c1017a 0x10a235fcac700da) (w 0x137c32146c787ae 0xfa4160835906b6 0x209416c82e513aa 0xe0c16186bf0d8e)))))) (q (q (q (q (q (w 0x44226fc82d0702 0x56c0568b551872 0x2e2c091814b01ba 0x1c9407487cf053a) (w 0x125440f84df00f6 0x674111803309ba 0x1a4400e88231052 0x2b630c892d0e42)) (q (w 0x137e41689871725 0x137c41283d7147d 0x24b4390819d09ba 0xe941d582c10c32) (w 0xcc1118829015a 0x744118827106a 0x20a40ce8b2f105a 0x694150859a815b))) (q (q (w 0xb042f9863d0c82 0x69641683a50756 0x2b411185a30065 0x137e11982a4815b) (w 0x20b416d87330dd9 0x4ac64045a38706 0x1e043b08a11172e 0x20bc27c898315be)) (q (w 0x1afc41886170b46 0x20b45c681db0706 0x744118033092a 0x166a399c223015a) (w 0x30f40a58bcf0406 0xb04076829d177a 0x1ccc1d283ab105a 0x88c056801d1046)))) (q (q (q (w 0x2e2a399c033092a 0x1c96392812b01d2 0x88c01984950e66 0x1cce00e8823015a) (w 0x1bb45f985030c51 0x20d45368bf5034a 0x2b400e88230e66 0x69601984950446)) (q (w 0x1d8428e8bcd0ab5 0x13e44c18adf149a 0x168c18c82c3105e 0x2e3441883810706) (w 0x12722d1c01d1046 0x20d453689d5006e 0x187c39286bf0b46 0x207c5c681db1062))) (q (q (w 0x7441181a50762 0x12540ce8223015a 0x20a459788290066 0x2a6455c4033833a) (w 0x30a41d084f0815b 0x20b400e88230066 0x69614a8140833b 0xe840edcab909e5)) (q (w 0x20b400e88231852 0x76019819d097a 0xfc4019c2d90871 0x118c25b84f0833b) (w 0x127625484f08447 0x168e2a58601176d 0x2d4414f85f90c81 0x16ec2e08595045e))))) (q (q (q (q (w 0xd8c31f45a38b46 0x152c30082c1053e 0x18a6209882d0622 0x18a42dd86370c09) (w 0x20dc32988330b46 0x164c61145a38ca2 0x152c14f86430c82 0x1832314c82d0a92)) (q (w 0x16541178b510bf2 0x31ba306c5bb0b82 0xa7c2df863f0452 0x1afc31b86068d7f) (w 0x1836306854b0c52 0x183235fc5ed0c09 0x20dc32988330b46 0x2ab414f45a38ca2))) (q (q (w 0x1054302460d8c86 0x18342c982c10ddb 0x20b418588ef0c52 0x194441b86531066) (w 0x105c160460d8b46 0x18a414f835d0c7e 0x20b418685b30a96 0x20cc2d1860d0c16)) (q (w 0x20a432888370ca6 0x20b44098ab8853f 0xecc00e829f09e6 0x20dc3278833053e) (w 0x88c27943b3803a 0x119c25f84ee8447 0xecc00e829f0b47 0xa7e2fa863e803b)))) (q (q (q (w 0x16ea1d9c66d0511 0x1f322d9c2c106c6 0x18a61b1860d8db6 0x164c31e86010b75) (w 0x18f60ff863e8b27 0x1814392c4150bfd 0x99e13386048e67 0x5aa03cc35b00f1)) (q (w 0x212a3b7c02f01c2 0x14042b647838ad2 0x10fc205891c8f0f 0x20e23c7ca5905ca) (w 0x1844522479b8c2a 0x1ebe1d883808f3b 0x1fb608d811f0cc5 0x198238cc6210e31))) (q (q (w 0x2d8a409c11d0242 0x1304520481f897a 0x3c00687f29047 0x211c4c34827908e) (w 0x20ae4238c569053 0x176a413c009104d 0x24da416c4150816 0x1404416482f920a)) (q (w 0x20ce096848c9063 0x190241bc40b07f1 0x12c564493184c6 0x1244072848a93ab) (w 0x28fe095848c9423 0xd12521c40b1689 0x211c4134a4586aa 0x294614c8295104f))))))) (q (q (q (q (q (q (w 0x35e0a380d70295 0x29f60fd81ff0c85 0x2aae04b80950fe5 0x2b2e5f1850116dd) (w 0x3154567c3110581 0x2aba56ec5011062 0x2b1c3f9479f8f3e 0xb6c1604ae181ba)) (q (w 0x26c44ee842695d7 0x285a213c9391436 0xd7c2b487e70396 0xb0427f85310746) (w 0x14bc29687a9145a 0x25c1f883e51286 0x201c58280290056 0xb8c1c2807b00b6))) (q (q (w 0x26c44ee83ff1302 0xffe26689391436 0x2a3c2b289430e51 0x1f9c10f893c942f) (w 0xb043d48a2d0746 0xe144a1807b012e 0x141450b8a2f1602 0x29641f283ff07e2)) (q (w 0x286c49c84cd05ca 0x1faa57ac9dd1362 0x1e1452585cb143e 0x276c32586490efa) (w 0x268410f8a17145e 0x2bd43f389d70a0a 0x28b41d1835f07fe 0x25c16084910f52)))) (q (q (q (w 0xe141c3894311de 0xfc41f287e91602 0xb9452c843f0796 0x24e450d89b113ba) (w 0x30ec245464b8fba 0x26c449c82c107ca 0x109c21c478593ba 0x286c3c28377143f)) (q (w 0x26c44ee82c107ca 0x261c21c47859272 0xe941d5878495eb 0x37440347859436) (w 0x181a589c48d1623 0x4ac4034b2d882e 0x24e42468b01158e 0x24e44ee8c3b1436))) (q (q (w 0x286c4d88a550f0a 0x2541c04a558f0a 0xdfa597c7851436 0x2952598c2e5012e) (w 0x29564d8893907e6 0x2cc452a8b2f100d 0x29563c28a1b1362 0x2cbe17280970705)) (q (w 0xb64598c3e90581 0x201c4ee832d0706 0xcec4d88785165e 0x2d0e50d893914aa) (w 0x10ea5a2c9a3091d 0x2d0c1bd89dd065a 0x1e14597880707e6 0x24e452a833b1362))))) (q (q (q (q (w 0x116421c47859436 0x287c4d84a5585b2 0x2d0e226843c943f 0x2c4a5a5c933100d) (w 0x24e450d89b1160a 0x277457a89b0960b 0x23bc02d848c95eb 0x2c4e19d837d070a)) (q (w 0xdf458988ef1609 0x10e42208af5065a 0x24e450d89b113ba 0x201c51f893895eb) (w 0x26c457a8a1b05ca 0xb6449c89dd1876 0x28fe50d89b115ea 0xb6449c89dd1875))) (q (q (w 0x20cc4d88a1b15ea 0x201a51fc939147e 0xcb419d82c107d2 0x2bd417282d9147e) (w 0x24e450d89b113ba 0x182c1c7860687d3 0x28fe1d4837c871f 0x14743aa89a11279)) (q (w 0x16742df8531042a 0xe04248807b06c6 0x25141608331158e 0xb0c17282d9100e) (w 0xfcc517851913ba 0xfa41f889db07ca 0x167650d89b11272 0x27741be832d156d)))) (q (q (q (w 0x16745098a1b1272 0xfa41f28a1b13ba 0x6ca2cec9b11272 0x192a4a2c2c1130e) (w 0x116c1c7464b8052 0xf944ee8945056e 0x25164d8893907e2 0x24e450d832d06f9)) (q (w 0x1d7c51d8aae956f 0x286c32485ab0ee6 0x1f743c287a9073e 0x2adc4c38a630ae2) (w 0x1fac28c89dd128a 0x276c2ce87e7145e 0xfa44d8893907e2 0xb64218838e8ebf))) (q (q (w 0xfc41f2859d0ebe 0x24e450d89b107d2 0xd7c576459d8a32 0xb6440382c10ebf) (w 0x15944d889dd05ca 0xb024a2ca1d1436 0x2a3c1af89ef15c6 0x15942b681f9128a)) (q (w 0xfcc1f883e50a0a 0x24e450d89b113ba 0x23bc21c4a2f943a 0x30ea51dc917151e) (w 0x28bc48b8a3b05b2 0x286c4d889dd0b3a 0x289a2cec5191272 0x201a557ca3b05b2)))))) (q (q (q (q (q (w 0x285c1c2802900ba 0xf94282856d128a 0x287455783f307e2 0x24e450d89b113ba) (w 0x16c25a8490928b 0x286c1c2864b100e 0x16744d8893907e6 0x2abe2b785ae942f)) (q (w 0x268c55bc12d0921 0x285c17282d9100e 0xfcc2ce8a1b13ba 0x24ca50bc9391362) (w 0xcec160880705b2 0xfcc1f28a17065a 0x24e450d89b113ba 0xb94588843c9267))) (q (q (w 0x122c2478a1f084e 0x24e450d89b113a6 0xe0c01488f4884f 0x274e16c83a91522) (w 0x27744e989a3084d 0x24e43c28a1b1362 0x2e5a213c9330b3a 0x122c1968a1f05b2)) (q (w 0x24e450d89b113ba 0x24cc28c859d128a 0x167449c8427096a 0x15a43b98aae884f) (w 0x87c10884ff0d5a 0x10fa2cec7e70f5a 0x261c356c4390ede 0xb8c4ee84ff0a5e)))) (q (q (q (w 0x28744d884270fc6 0x286c49c833b065a 0x24cc4c388e69267 0xb8c49c89dd065a) (w 0x26c450d84270fc6 0x201c1f9848c9267 0x2774356802b11de 0xb8c1c289811272)) (q (w 0x24cc1ff8a1b1362 0x274e3ee84270fc6 0x28ec32583f3100d 0x27744e9852f09fe) (w 0x292450d82e3070a 0x1f7421387e307fe 0x192e4d889391266 0x26044ee8aa50de5))) (q (q (w 0x24cc49c87dd07fe 0x286c21387e31362 0x2b8c186859c93a7 0xe1c248835d0582) (w 0xb8c1c2807b1302 0x1ea44ee86491492 0x24e43ee83ff0f0a 0xe143258a2d00ba)) (q (w 0x1f8c4d882e31266 0x274c0c88a1b084e 0xf94589872e87ff 0x1f8c171864b07fe) (w 0x286c4d889dd084e 0x116c4d843ff9272 0x167635b8210884f 0x192652581d51255))))) (q (q (q (q (w 0xa4403805b0921 0xfa41f9843f070a 0x286c21389b11272 0xb9455b8806884f) (w 0xfa41f98a1b084e 0x2d2a213c9391362 0xcb416082d907e6 0x26c44ee83e907ca)) (q (w 0x286c49c84270676 0x8544748a04884f 0x148c3aa89a10422 0xb0451683630332) (w 0xb0c16c807b012a 0x2c041be8381100e 0xfcc1ff84cd13ba 0x286c4c089d707ca))) (q (q (w 0x24e41f484270906 0x251451743ff9362 0x1ade29889528c97 0x192c4ed83ff1445) (w 0x286c4c089d707e2 0x24e41f484270906 0x23bc30543ff9362 0x109c1ae82c1061a)) (q (w 0x24e44d883e907ca 0xf021f4c3ff13ba 0x37c0b743ff86aa 0x12442068ba2884f) (w 0x994127464b8926 0xe0a3c2c5e10bb6 0x253c21f4807948a 0x15e4318492b8706)))) (q (q (q (w 0x24e61f885e09267 0xfc42ed82650bc1 0x253e0f58a02928b 0xfc44a2824f0bc1) (w 0x14bc0e081a6928b 0x75445c41c18a52 0x2964205843e9363 0x26c442d49d385ca)) (q (w 0x1b5e36b82849363 0x275e2b68b5d0ac9 0x2a442478a9514a5 0x90c3fb49db887a) (w 0x2816171852e93bb 0x148a50bc5510c09 0xc0c3254a1b8586 0xb0250ec3850702))) (q (q (w 0xb8c0e04a1f85be 0x66c0ca8a029447 0x28be10f87b2945b 0x173a51dc2430b9d) (w 0x26841064a4583ae 0x2bd6121826e955f 0x144428987ad1185 0x293c4958ac28f5b)) (q (w 0x10c448e492b85c6 0x16ec4644b058816 0x276c1bb85130a2a 0x13ea1bbc4930882) (w 0xd8c2b54b118332 0x84a2b5c3330922 0xb429746d78dae 0x14c42d64b138056))))))))) (q (q (q (q (q (q (q (q (w 0x2d8e16f843e9697 0xb2615b89430591 0x22da5b2c40d07f5 0xb7451a4b6b8332) (w 0xb041f58b44946b 0x2dbe1838382968b 0x14aa5b8c3a915f2 0xe1c55d4b738a7a)) (q (w 0x1bb637686f09577 0x2e0611c828f0509 0x13c23d3c9eb0f4d 0xfa453cc4ef14f2) (w 0x1e863d086029707 0xbba5c2c30705dd 0x15242dd4b87860a 0x2b3e56786049713))) (q (q (w 0x18fa5c5c24f031a 0x39c567858d0aaa 0x20b42f685dd0bb6 0x2b3e2f6860713d2) (w 0x17742ed80e71715 0xd642b6482d905a 0x10c41754b8b8ace 0x2e360028aed0382)) (q (w 0xd7c2c4855103c6 0x93c0c48185056e 0x78a5c8c0e71716 0x18145c88565066e) (w 0x20b45c5824f0312 0x20b62ee85db01ce 0x2e4604180910f51 0x2e443eb807f0f6d)))) (q (q (q (w 0x27464e8801c9733 0x279a5cdc3950b61 0x2dac4214ba38122 0x2eb607e842a96d7) (w 0x2aa25dbc58b0acd 0x20b43034aa981fa 0x2ef632785aa905b 0x2b5a5e0c39106e1)) (q (w 0xc2c5914ad78ca6 0x28e651c86a09787 0x233400680090e8d 0x3400487f69793) (w 0x1caa5e6c00f10be 0x3c3f08009001a 0xd7c4ff4bd38fc2 0x14aa5f0c5bd0b82))) (q (q (w 0xec0884be58a02 0xe4c1cf888a97e7 0x2fe653785c097eb 0x63a5fec9bf06e1) (w 0x17b431f4c038e96 0x301e27c8848980b 0x2d4a606c3630b35 0x15c43f24b538bc6)) (q (w 0x18fc60686409837 0xed41dd82c0981b 0x308e0fc8bd2876b 0xd255bc33f156d) (w 0xf1a00ac2ff002a 0x1caa17fc3c5056e 0x13a21e2c095012e 0xc0c4f243c78722))))) (q (q (q (q (w 0x14a62a6852b0a52 0x30ba2a6c03f0221 0x28824f2c2b914de 0x16f25d2c587174a) (w 0xa5c3204c298a7a 0x30f619087da9873 0xb02620c32108fd 0x15c448f4c4b877a)) (q (w 0x7542ae491f8c9e 0x315624d87da989f 0x3166188830511fd 0x17c4127800b13ad) (w 0x317e28085db0bc2 0x1e925c6cb8d0e55 0x25c43ed84290c26 0x317c1e58b8d07ee))) (q (q (w 0xd7c3ec85010886 0x2f8c2c687eb0c9e 0x1f8441882c1065e 0x20c41608a3d0fce) (w 0xb8c16185010fc2 0x2f4a3d2c2db05ce 0x31862f88b8d966e 0xcf45f185010ebd)) (q (w 0x1d7c5678aca8ebf 0x1c6c073872b067a 0x14043d28c610bba 0xcbc63a475f85ce) (w 0x7e40f08be30e56 0xb6c17387e10ebe 0xb041f7872a8ebf 0x1d7c2b68b8b067a)))) (q (q (q (w 0xb6c17385010fc2 0xb041978c5e87df 0x1f841f785db0bde 0xfe21f7c2db0a02) (w 0x1caa175c2eb000e 0xbaa3afc2e907ea 0x1caa175c2c10666 0xd061a083f7067e)) (q (w 0x2fa3d2c96b0421 0x84c1068b99042a 0xe542e087e698c3 0x2fc3d48b9106e6) (w 0x2e4630a864c817f 0x2f8c2b681f91719 0xadc18282e10682 0x17c42f783ef0a02))) (q (q (w 0x2f8c2a28c2285c3 0xb0417586fd1716 0x14043f0875f05c2 0xb862f885ef07de) (w 0x93a175cb170e55 0x78c0fb82eb000e 0x2e2c62f835706b6 0x17c42f787e10582)) (q (w 0x311a175c5010bc2 0x150c5c685010306 0x17c417082eb060a 0xbae280882c85c3) (w 0xbaa3afc0e7049d 0x140456742e185c2 0x2c2f8824e85d7 0x2c5e280882d05c2)))))) (q (q (q (q (q (w 0x6fc05f896b18c1 0x2f4c4f787cf037a 0x1f5c0e581f900ae 0xb7c1a040bf8322) (w 0x1f842b68b8b0582 0x1784170800507de 0x6fe2808b171582 0x2fc15b8af707d1)) (q (w 0xb0c5658b6d13de 0x1945f18a1507de 0x7845e985450a56 0x17c417582e1037e) (w 0x2fe2808b170bba 0x162416089eb166d 0x151429581bd017e 0x1940f08be317a6))) (q (q (w 0x177456085f1037e 0x14043f082e1162e 0x6fe00281c0817f 0x2d740f0c0bf0a02) (w 0xd06360865c85c3 0xfbe0f0818903c5 0xfe4360c0070381 0x1ab428080bf081e)) (q (w 0x150c30082c10666 0x1f843af85dd1582 0xfbc1708be303c2 0x2fc47f85010a5e) (w 0xb86360824e83c3 0xfbc17081e10bc1 0x20b20f0c0bf0a02 0x23fc2a182c10bde)))) (q (q (q (w 0x14040f08b8b017e 0x150c16040bf8fc2 0xb8619c838083c3 0xfbe3e986150fd5) (w 0x185c27c89150c99 0x25ae53982c0922b 0x2c3a57bc32111bd 0x2f4a58bc439060e)) (q (w 0x25a25aec299052a 0x2f4a5c6c2b71572 0x2e62611c22f0452 0x1fa21d6c3ad077e) (w 0x10543d34c5f817e 0x1e9e3058be10c0a 0xf5c25d81d90ba1 0x2dc615b8b7098c3))) (q (q (w 0x16ba631c54b17c1 0x1dcc32684e30c4a 0x194c4df89630e72 0x262c028820e98d3) (w 0x1894380864d0656 0x314c27187ff0936 0x1aac38346258552 0x1854028832b03be)) (q (w 0x2684484820f0c26 0x15f431287450e72 0x16c42d7850b0af6 0x5e40ef457b8ca6) (w 0x1c0c383866f0d56 0x138c02884a10656 0x83c309861518a6 0x1dec4d0890912c2))))) (q (q (q (q (w 0xb142bd877d0ee6 0x31a41b883730552 0x1461c886530996 0x142c15382c516fd) (w 0x15ee184804282f3 0xe4430a880f00a1 0x125451b85ae80a3 0xe444848bb50ee6)) (q (w 0x18962fa8c388afb 0x186c420884f096a 0x144428857d0c42 0x315c08b40518122) (w 0x1d442380b50afb 0x8c05c8ae08e03 0x28223bdc113022e 0xd5c097838101ba))) (q (q (w 0x23bc5638c570966 0x5040a588470ef6 0x20f2380c2a50e02 0x194c075870100a2) (w 0x89c116884d104e 0x207415182150466 0x2102028c8390fa2 0x125461d84e5105e)) (q (w 0x19f4347477b908e 0x46403481570152 0x5743bd81450296 0xd6c1b2860c905f) (w 0x52c64486289413 0xe4c426883d1412 0x11a4221882f073e 0xfa44238c5708b6)))) (q (q (q (w 0x20f2314c4671086 0xe7c1c9884d0c1a 0x20e464483630ef6 0x315c22d84690886) (w 0x210c0ae83e9108e 0x209a306c7d108ce 0x51a3bdc22f0452 0x55c054811900d2)) (q (w 0x2a0c3a289250d02 0x18343bd884d073e 0x1ec40ae862901d6 0xa8c10a80511526) (w 0x20fc22188390fa2 0x119c42183e908b6 0x21341c8883c80d3 0x135c229883e8c1b))) (q (q (w 0x57455f462987d2 0x51c02881190f62 0xd7c32188510ca2 0x110c3e882a306c2) (w 0x20fc42388ef070e 0x119c4238c571086 0x1463e8862900d2 0x2a4c41e83a518ad)) (q (w 0x211c40e80510122 0x20f2028c7d100d2 0x20740488a93074a 0x14622d805080d3) (w 0x83c0e581d50f05 0x194c2d8877d1342 0x29cc1aa835f1086 0x18a640e8069070e))))))) (q (q (q (q (q (q (w 0x13bc41382270791 0x18a416084170bf6 0x211c18685b9109a 0x181c41c87d1042a) (w 0x14430581c50a62 0x106c63888268793 0x51a20dc4170bf6 0x1df449281570232)) (q (w 0x5741cf81fd0b62 0x85454987b1046a 0x78a2dcc84d0ca6 0x20f4425856715da) (w 0x16c42d683910ae2 0x14144278c370ee6 0x17e42f888510b3e 0x21343298839104e))) (q (q (w 0x125461085b08c53 0x1ec42dc815d073e 0x150c31485b9844e 0x2134329841b0582) (w 0x1f441518215108e 0x182c0e285310c0e 0xf24279884307d2 0x17ec160441b80a2)) (q (w 0x211c20d877b0a92 0x106e028860b0c0e 0x74c0e6811b1459 0x1a44107821102ae) (w 0x1854326892d1316 0x21240ae88510ca2 0x2a4c3d882550bf2 0x20ec119877b0a7a)))) (q (q (q (w 0x207410a88450fe2 0x18a632986928bf7 0x20f408c809102b5 0x44c380814101e2) (w 0x214430a862900ea 0x6242fc8269046a 0x21340e2841b0546 0x13cc1f488430bf6)) (q (w 0x144303860b0792 0x106e40e87d11072 0x194c20d85b9104d 0xfa442185fb109a) (w 0x14c40e283c909e6 0x85402886070c16 0x14641c87d10546 0xf26113822d104d))) (q (q (w 0x13ca20dc35f0ad1 0x188448645b988a2 0x18a601180428bf7 0x20f2340c0eb022d) (w 0x178c13546938122 0x19042fe82c08e03 0x17f60c489ef06be 0x2eec320835f14ad)) (q (w 0x1a023c1c30b11de 0x7fc283482f98ae 0x24362198a428a0f 0x5203cc05900f1) (w 0x134c38c40158362 0x1c663278a4a8363 0x2e02404c00f1011 0xea45c44a098c2a))))) (q (q (q (q (w 0x1e76327879c9487 0x12ea525c4d71759 0x113c20e44bb899e 0x1dd626c8774883b) (w 0x30aa52bc4c918a5 0x134c49b4abf8616 0x2b8626b8bda926f 0x313a1e3c653078d)) (q (w 0xaac5d74b7f8c3e 0x2e262878c869703 0x2e7a5d6c65317bd 0x60c6314b9f8552) (w 0x5e61658178975f 0x2af2417c18d105d 0xadc4e74abd8316 0x2ed63298bb4939f))) (q (q (w 0x28b254fc61d153d 0x14542fe4a2d82c6 0x2cee26b8b3a8bfb 0x27239fc64f0e7d) (w 0x2b3204dc09b000a 0x130420e409d8ca6 0x295e3288a56883b 0x1c32363c4cf0d8d)) (q (w 0x132c5e0470d88ae 0xf1e26583c6959b 0x2ed2269c4d30bf5 0x134454f45fb8996) (w 0x247e308891e953f 0xdca324c64f0c91 0x132416583930106 0x18c24383448993)))) (q (q (q (w 0x2f0642f8bcc976b 0x147a5e6c495091d 0xce450e4bdb89f2 0x223c1c987c897bf) (w 0x30ae16585209843 0x30de28985150b79 0x30e644782cb11b1 0x78a627cc8909e1)) (q (w 0x314e2b3856500ca 0x2f8c03281f503c5 0xe544404c639376 0x2e2c2cf4c698f7a) (w 0xcf432b4c6f8ace 0x12ec4494657800a 0x1582638c8bd1146 0xf5c2e54c758642))) (q (q (w 0x3400781708b97 0x5aa63cc5110012 0x103c2ff416b801e 0xe3e20b838e98f7) (w 0x181a63ec3f115fd 0xc2c3054c7f8622 0xb741bf4c81861a 0x7660ec85ce9907)) (q (w 0x321663781ff0acd 0x2f32643c21f0f51 0x2d4c3194bcd8796 0x1d3c3ca8b5388fa) (w 0x322e309892d1212 0x152c399c7330c15 0x323e16587d6991b 0x2d825f6c2cb17d9)))))) (q (q (q (q (q (w 0x32463098b619212 0x2fe3f480bf0fc9 0x9c2399c5450e65 0x1bb452d42718486) (w 0x1902376c53d0de2 0x243b846f1954e 0x296e463800f001a 0x2a9e007800902d9)) (q (w 0x3c00680090ff5 0x66441e4885910a 0x8bc1524c93910e 0x18fc2da8604992b) (w 0x326647b8210992f 0x311a64bcc970549 0x1dfc1064c9b8a7a 0x13e40cc877f8b9a))) (q (q (w 0x1dec1218c9b0e6e 0x75430b8c79042a 0x296c3fb822916a2 0x245e4816d1432) (w 0x17e463c800f001a 0x325c2f185170bda 0xa741528229192a 0x220419088a28ef7)) (q (w 0x325630f828896a3 0x325e30d861710c5 0x212a334c1990cd1 0x25f264ec83903aa) (w 0x327e006800f0012 0x24be107892f126d 0x1cda64fc8b5193d 0x230c006800f0012)))) (q (q (q (w 0x2f260078bc89943 0x15bc651c3190abd 0x24be03f892e994b 0x664557caaf0d41) (w 0x7540ae892e994f 0x32a61d885c0925f 0x239a655c3f113b5 0x2c5a656c3070622)) (q (w 0x149406f816f0676 0x2a2c63e88e70bbe 0x32b41608c89082e 0x123c54a8cab1492) (w 0x244483416f87e2 0x193c5c84907878e 0x32be07e82729723 0x8441068049129d))) (q (q (w 0x253e14682a48093 0x324658c24104e9 0x32d61b2859e9967 0x143c0d7825f02f5) (w 0x414083816c996f 0x32ee04888809973 0x842638c72118e1 0xf5c51d4cbd8326)) (q (w 0x145c28986029477 0x212c0cc88d2997f 0x2dfa469c2111276 0x2c1274cc18ae2) (w 0x331616583729987 0x1c12663c5871889 0x127c37b4cc9893e 0x12846644ccb8942))))) (q (q (q (q (w 0x33363a4818e9993 0x16b41cb81ed11d5 0x25c4f948eb8b62 0x317603d8c5c93e7) (w 0x13a2667c7650ab9 0x18444074cd18936 0x28ae51583de901f 0x2b62669c3391601)) (q (w 0x6440cc88990a02 0x335620083e095b3 0x2e4266bc11f0ca9 0x336630a8571199e) (w 0x2aca1d9c3b30d41 0xc6419c88910246 0x27de29889f699b7 0x33762c4832f0ad1))) (q (q (w 0x337e2c483330ad1 0x2b4670c3af09e5 0x13bc25c83b4815b 0x2a6455c84f319c7) (w 0x25c4091879699cb 0xfe2673c7d91122 0x2d4a674c5e11582 0x1b0a5a9c9a71386)) (q (w 0x4644a84ceb8532 0x2e0a677c89719db 0xa546754b838956 0x48c677889099d7) (w 0x193c1cf8cd099df 0x33c607c865499a3 0x1334091849b182d 0x9fc57e44cd8ca2)))) (q (q (q (w 0x10142f5427f84f6 0x75c08c8c32982f 0x186c6738adf0f2e 0x33ce5948c1c9867) (w 0xed267ac61b0ea1 0x33de27784f108be 0x2af267cc29b0d85 0x11d43d3860b082a)) (q (w 0x225c44e89c91852 0x13dc5bf4abd9132 0x27245ad8bf899f7 0x2d6e44c8897113a) (w 0x26ec416856f141d 0x23fc51e86ec9377 0xbdc29d46ed8a02 0x1e5a29dc51f0a46))) (q (q (w 0x1a8436782411966 0x27ac1b182c0941f 0x14044dd49eb8b7e 0x13ec2f385cc9377) (w 0x198c330874b02f6 0x9c40cb81930192 0x2fe6121861515ea 0x140463185b5188d)) (q (w 0x17342f184748b6b 0x7c45014c6389ee 0x84c31a81970326 0x124403d8495041e) (w 0x48c08f8891143a 0x282414482410232 0x225c44a886d050a 0x522501c6150ffa)))))))) (q (q (q (q (q (q (w 0x28741fc84111516 0x285403080570f0a 0x14043c389d70016 0x284c6174149912e) (w 0x13dc44e8ac10582 0xcb42af85610ae2 0x8dc44b8a030632 0x22444508615050a)) (q (w 0x226c0ea8c950246 0x46c1208afa9407 0x84c0a982749967 0x21f466d8a1c99fb) (w 0x46444b807b0122 0x2af267fc1231122 0x64c32a865d0432 0x8540cc8d01832e))) (q (q (w 0x47c67f820f0426 0x22843fe889510da 0x13f40db851e9a07 0x198c32a874b0cba) (w 0x83410980850116 0x336c0a44d058332 0x9b40ad414990ae 0x244684c2131a0f)) (q (w 0x341444c814910fa 0x2bec144828d0522 0x225443685531a06 0x32cc2e188250ffa) (w 0x2684496874f0d22 0x19b45048983149a 0x20fc32886150d42 0x892681c8571142)))) (q (q (q (w 0x1aec0da85710af2 0x178c32c82730c62 0x1774045807f02a6 0x664281820d0426) (w 0x8546804d058a32 0x21f4048893b0426 0x8dc68288991406 0x21b464a8285023e)) (q (w 0x194430a87fd112a 0x280e44d88a11412 0x2bea680c5770419 0x195408f80851a0e) (w 0x34040cb81930cba 0x340c501828d0522 0x19b43ca87611412 0x32cc34889a10d9e))) (q (q (w 0x24b4350890915be 0x20fc3fe889510da 0x194442b8615104a 0x15dc1074a039142) (w 0x335e08d8cd69967 0x29ac15281ab19d5 0x21b4140815b01f2 0x33ae1f487fd112a)) (q (w 0x18c428f85a50a75 0x19743a4825f09fa 0x6d432a86610eae 0x33ac13a826f01f2) (w 0x22544368211042a 0x7340e981d50ffa 0x1b3c4d0892d0d22 0x293448487950d42))))) (q (q (q (q (w 0xfa40cc8a0f1306 0x33ae30a88930ca2 0x147c291853705a5 0x1d2437d8a6b09fa) (w 0x33fc3308659050e 0x283c675808b0122 0x21b44dd88990332 0x170c41f87fd112a)) (q (w 0x226c0e681d30396 0x19b4496874f03aa 0x293448487950d42 0x19441f486151306) (w 0x85465e45379126 0x3e432a82a50cba 0x2254436815b01e6 0x6e428f4cbd8ffa))) (q (q (w 0x22642b6804909ee 0x9bc0a48cdb01e6 0x244105887d04ea 0x9e465e82070116) (w 0x14dc146828f04fa 0x1d3c4d086cf149a 0x24b435089830d22 0x20fc3fe889510da)) (q (w 0x72c45086510c2a 0x75444d81cd03a6 0x215c1f488931406 0x335c32e4149904a) (w 0x33f414881970326 0x268457d82851412 0x1854350866d0d9e 0x18cc24a8c32840f)))) (q (q (q (w 0x3e466b865d04be 0x2bd413a8211036a 0x24243ca86cf1342 0x1ff41218207039a) (w 0x19b467a886d112a 0x14de3ec86150d42 0x19843a58cb717a1 0x6640cb8bf90fda)) (q (w 0x33d408d8cff0a6e 0x19b4367892d0e9e 0x18544c187810d42 0x75444d81cd03a6) (w 0x1f643288243040e 0x14de43688950ffa 0x89c2f4859f0ad1 0x1ee466d82a50466))) (q (q (w 0x1ec048807f10fa 0xa34147827d197a 0x74c0e6889b0a6e 0x268410381cb03aa) (w 0x24b435086910e9e 0x19440a4889f0486 0x225443683e91126 0x1854412883f0ffa)) (q (w 0x5263ec88571142 0x2d6a29bc0f319e1 0x83c10982150332 0x2a744f584f09407) (w 0x21f43dc8ce10466 0x280c048807f075a 0x262c56f864f113a 0x1f6444b86d912f2)))))) (q (q (w 0x1a444d08d089407 0x1b0a5e8c92d0d42 0xa942f881c50452 0x22742338b270c16) (w 0x2f4641f8bd10c9e 0x1fc43e80ad0f71 0xa241468bd10122 0x20fc44b8a030516)) (w 0x280e3ec8cef0c2a 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(10,145141507874825),(14,770094),(25,972895731106570441),(36,3367548648892260790728930442054176270729756678),(40,1450038),(52,941365025686413327),(60,111611974123661),(77,13825605775),(78,13577312604388663763017),(86,125359426756753),(95,127001244287006),(107,120958896726156),(164,138553499238486),(176,80273610948643),(181,68915413320611904489603206),(182,94018043199622),(183,8966167083895043580058),(184,124804368777350),(188,31737512876698645807292456),(189,14905419600110310195234),(190,92918531571846),(191,95117554827398),(192,99515601338502),(199,194621209362531),(206,8966104026902922125513),(207,86441553801713007995387935),(208,10847144907794660253702),(209,10847144912192706764806),(210,99516138291340),(211,11275657350),(212,15436406918),(216,12765561280205473407007),(217,14497226953),(223,127008761233547),(224,127008761233542),(231,2170465435547780508135207559380998),(235,3416435),(236,12655015937498684211250),(237,125359426765004),(238,10994736874783114616842),(239,10994736881380184383498),(240,1049465722072891596),(241,11544125578),(242,15704883371),(259,1427417850506677007530128195947216313386287135),(273,139103523578064),(292,11289920813158069854226),(293,11289920815357093109778),(295,12081062034),(296,16241819827),(297,16241811602),(307,15570804917),(312,11437499272096421175318),(319,316941062064586814320378339350),(335,1139544312226742453),(343,12027736546106740891654),(346,14794739153262386675778),(356,8634058129426230091926),(361,12027664488512367419398),(362,12027736546106405347334),(363,16376455337),(368,1058466322915647630),(373,139104530292967),(383,1080987069898670224),(402,1067467474789310662),(403,12175256455500821782538),(404,12175328513094859710474),(405,12175328519691929477130),(416,11326751249810657181730),(417,8634067138824709456076),(437,9003105606939157643476),(443,66196621669722373959630960),(453,133605898256595),(455,623995835435588176630771286216),(464,1026944424327389391),(470,1085491219280551951),(473,38690127656593473002618906),(474,1026944424327389329),(482,932325396946477086),(483,12987016787981905813536),(484,98967925956662),(486,1089990971155439762),(495,12470404365078758055954),(496,12470512451469814947858),(497,12470512453668838203410),(500,1835103),(503,16912441374),(511,8265082710607321956496),(525,1058460825156141226),(526,139104530129109),(531,98416425255046),(541,8412683686993852940435),(552,1026944424662982860),(566,127008761307337),(568,1094500068273782984),(570,16376537319),(580,139104530170044),(590,139103322202320),(594,1026944424931451080),(595,7969961829225159319755),(598,1139544312226996437),(603,1139536065151606984),(605,12618090910408166268950),(612,100949106403997718168330257),(614,309514329630138465305336471574),(617,27808651491856696255627278),(623,16174776465),(634,9335147001365508333783),(637,194620672491619),(638,194621209395299),(639,16242262243),(641,15705358563),(642,16242229475),(643,130307833077937),(660,1085494518957547689),(667,117570471175457090184601610),(668,1621353597059530792),(669,108816532138533191453835302),(678,972888030498160785),(680,1080992019110232232),(682,12685041810),(684,1094503917571203273),(693,8670987648569556943002),(697,623994928667413969166757707983),(699,1540145),(701,896308694488260742),(702,125358016987272),(704,11544125595),(705,16980312245),(706,13429788193594314162220),(713,9335137989768072790221),(717,1080994218401956012),(718,316946806048744545341571121166),(719,1135039063399170220),(721,2072801),(729,72846340947973834312122568),(730,8966203116541158236328),(731,10551929453568162258970),(732,1026944424528707788),(738,13023977838920633810992),(739,7707632599821125204926016757661747),(741,111830139842387969061904471),(756,1058459725644046478),(757,1675407238955171892),(765,4501514514075512143951),(766,72544293924475519219761333),(767,1135041812513849524),(774,1080977166776803382),(786,139104530170037),(788,900812294585450633),(798,1139544858761240749),(804,309519165923712734181814820878),(805,8412701700842472407194),(806,233105056022622),(810,14351864145614343323654),(811,8671005660219421343883),(812,14499438098204019736582),(813,14647012050793696149510),(814,14315123789751604543522),(815,2312442300355490579888528234397714),(816,14942159955973048975366),(817,15089733908562725388294),(818,15089887040847405711394),(819,1896072624640409638),(820,31435871654542306642878486),(821,38690127670122965797306400),(822,3547451),(823,14647165200672710262850),(825,3350797),(828,3350799),(830,3481873),(831,3514641),(832,14496997512),(833,3186967),(836,3383583),(840,3514655),(841,927771213206642703),(844,3318049),(845,14499591230488700059682),(846,14794739135668052885538),(847,14499591248083033849922),(848,237503102533726),(849,990912324880752787),(853,3350827),(854,972895730300936330),(857,166584602542174),(859,1761385),(863,16980533480),(864,127008761233555),(865,963869287847886934),(867,12618090910408166268998),(868,1400645325454360590),(869,1058466322848465038),(871,3547447),(875,302075505649868013033444655118),(877,132506990731472),(878,13208332681418425950255),(883,3350845),(884,80273610948709),(885,3187043),(886,73451135930705721652183247),(887,3187015),(888,139104597278893),(889,1026941125121343642),(890,21269615559050743809829540848082346001),(891,15052993570294320398402),(892,3318091),(894,8560329705974331457736),(895,6937391252185562137352696987500616),(896,846776247694557301),(898,14942313105852063088706),(900,1040450275608486035),(902,1089990971021189321),(903,3514703),(905,3187027),(908,13577366650333239574576),(909,134156593717464),(910,316941969902780279295553617942),(912,3514711),(914,1135041812513890484),(916,1067478470241165512),(917,80273610948638),(919,1040450275608510671),(921,1135040162507948201),(923,1035908187906162790),(926,73450951463264434129682638),(927,874050954341973183765798420560),(928,1058466873409683661),(929,184176788586590),(931,1089951383434608754),(934,3383655),(935,3514715),(936,94905178363249321801343002),(940,1080944184179867760),(943,14161445043),(944,3416427),(946,3481963),(951,116009685147786),(952,1053922586415644778),(954,10551893412126692425745),(955,3481969),(956,38690127755702903992205394),(957,2072817),(959,2474741208494851100910749900685350),(960,3449203),(961,1139536064614637756),(962,133605831098514),(963,1094503917571096746),(966,563003285842886688),(967,8412683685340961161351),(968,38690127629586719383674911),(969,4612122917624390877215),(971,38690127656593473002684442),(972,1544791853705740358),(973,8389615670),(974,14020088508102268911676),(975,896342341883292443312474710090),(976,13208967753839286173766),(977,12802463742563576889358),(978,1508732266602610702),(979,76171219033845836348260524),(982,125908511481958),(983,1085481323206942862),(998,8486479672687237652682),(1014,123615100291544634567647238),(1015,11437373169657520209951),(1017,80273610948662),(1019,80273610948666),(1021,927821796849270862),(1023,14315123807345938333762),(1025,981864992377716826),(1027,70730204160228680669446282),(1028,1026919683100868776),(1029,1085489020191482032),(1031,38690238422652149052342320),(1033,122407096840658888262115334),(1035,11326598117525976858630),(1037,1135006073687965820),(1039,125359426871496),(1041,16980287676),(1043,98967590600758),(1044,119311441690678),(1045,14564294710),(1046,134156727967970),(1047,13691691144),(1048,1094503917571219669),(1049,990912328639266955),(1051,981904030141407378),(1090,927840490828922958),(1129,91282533492991351870316558),(1139,1094495120471548102),(1140,1008885488952279089),(1141,61151870920151990288516444850930188331),(1142,12322934001327489499206),(1143,125359158403281),(1144,113813011112078),(1145,11142049619144025038865),(1146,936862535235272838),(1147,2941231),(1148,94017909022854),(1149,1085494518219399373),(1150,1008859099196284955),(1151,1094503917638443206),(1152,15503917257),(1153,1035947767907999771),(1154,2892063),(1155,2292152473993411439342929221771286),(1156,227057742069854),(1157,38690127656611067336474650),(1158,119861331779735),(1159,38690127670122965528870944),(1160,1080943081916342302),(1161,3481959),(1162,38689869460746878073749542),(1163,1058466873409683663),(1164,972895730972352647),(1165,1026940026280878283),(1166,8412692695292820635790),(1167,4612194984016132948048),(1168,1026937277300465809),(1169,8412670174545636294795),(1170,3547423),(1171,11142297321521979711530),(1172,9039999100585275711690),(1173,8523422700980246069390),(1174,235304079278174),(1175,264948488215770193770485899281),(1176,1139544860908757171),(1177,940873120095352198417707663405),(1178,15705260155),(1179,10551947470165694996494),(1180,1094498968963571890),(1181,11142315338119512449038),(1182,1360145914559447054),(1183,8043712770668483002454),(1184,282280554095039643588122443794),(1185,118211527385238),(1186,1094498968963571858),(1187,11179150264627227738126),(1188,15101296855),(1189,1058466323519676623),(1190,139102986125452),(1191,1441853),(1192,125359426855066),(1193,1900759),(1194,139104530088114),(1195,15101198537),(1196,12684591162),(1197,132506252411087),(1198,134156593594569),(1199,12684591134),(1200,3514721),(1201,3481935),(1202,24181431293125797785845777),(1203,1876193),(1204,132506252411081),(1205,1026944424595849416),(1206,3449143),(1207,86745150360733360006496288),(1208,14631485535),(1209,85221144477754),(1210,3383643),(1211,138553095839802),(1212,3416379),(1213,1134987379708313724),(1214,1008886590141939808),(1215,139103523578063),(1216,1040449725382910154),(1217,230906032767070),(1218,1139531116141191322),(1219,125358889951436),(1220,119861130412127),(1221,3481903),(1222,14362984543),(1223,2810167),(1224,16980418780),(1225,3449175),(1226,2810143),(1227,3383639),(1228,1292563883072307222),(1229,125908712800351),(1230,117658147283078),(1231,38690127656586875127513102),(1232,3547439),(1233,1139536064883155144),(1234,8707921672962785788108),(1235,3416445),(1236,1999063),(1237,1085494518957662409),(1238,16980418748),(1239,16980533464),(1240,1053965464549842987),(1241,16309330098),(1242,1589797059895279630),(1243,139104530219186),(1244,139104530301148),(1245,7707917359279642519717388076662844),(1246,8671005660219488985293),(1247,3383631),(1248,2892111),(1249,3416411),(1250,2842967),(1251,968388282987126926),(1252,1049456368438526038),(1253,139104530268376),(1254,10551947470165694996502),(1255,8486488679886492393677),(1256,1687598),(1257,968391031765778567),(1258,262466865186225991416331493382),(1259,129207784521866),(1260,1053905541636317214),(1261,8412701704141543784598),(1262,5387070839946763231283),(1263,16309330130),(1264,232747236229651964539936358414),(1265,596757225119620152176533700742),(1266,76171219020334487710736585),(1267,38690127656578077960617998),(1268,229),(1269,72846193342493848220860592),(1270,129206173802669),(1271,1135039063399211180),(1272,1080987070167130256),(1273,1040445877024596103),(1274,792727552393306248),(1275,132502963200105),(1276,8080646800016091431062),(1277,1035947767102824487),(1278,113812742193233),(1279,1135037413930401964),(1280,2028448957264014187361744988487686),(1281,4929182671387177792929622835716138),(1282,1040455773166624934),(1283,11142315338119445266446),(1284,11585118260682304167978),(1285,977373487780929670),(1286,936862532081139847),(1287,316949525762813730838326591507),(1288,120960977551507),(1289,1085492868750647503),(1290,129207784038539),(1291,1099010265910411432),(1292,1139543212648317098),(1293,1612398074918617126),(1294,8412701699742960402574),(1295,8523422700980582056135),(1296,1139544862318485724),(1297,1040455773166624902),(1298,111830139837875022511693879),(1299,9335079442422691348680),(1300,7969930299079226622057),(1301,16617175577126854323326785609787523090),(1302,2089335797133173826439968242941962),(1303,648580472641036335),(1304,109412288167125514036142127),(1305,761188061149233288),(1306,1085481323139809415),(1307,139102986403949),(1308,38690127656593473002684458),(1309,916112505588842238706562064439),(1310,1085496717980852429),(1311,1085481323207401670),(1312,139102986608828),(1313,132506990534857),(1314,15385134060407697850418),(1315,1040445877025054862),(1316,1094495120404332698),(1317,12617969311018801094687),(1318,3449191),(1319,1040449725315760270),(1320,12684951606),(1321,1026942225639637192),(1322,118211594543305),(1323,12987070831177098764368),(1324,968389382498336903),(1325,1053941280395296874),(1326,1026942225236975816),(1327,15571026037),(1328,14497259701),(1329,1769577),(1330,14496964777),(1331,15680281961188467228714),(1332,1085491219147604166),(1333,16616688732438838669006218255830958086),(1334,133605428519059),(1335,1085492869623087313),(1336,1049464071731683532),(1337,15101264077),(1338,1026944424931369167),(1339,125359426830543),(1340,125359426863311),(1341,1998953),(1342,139102986313901),(1343,9335147005764158841032),(1344,132506990739601),(1345,106389641527148872540094481),(1346,3023201),(1347,1094495120471548054),(1348,1139539913039519898),(1349,133605831188693),(1350,1094498968963555482),(1351,1058466322915647686),(1352,118211594494102),(1353,79168461332495),(1354,120410617782426),(1355,2842911),(1356,15101173905),(1357,38690127670122965797371936),(1358,15101239504),(1359,4722848418613416312911),(1360,563003285842837578),(1361,2028466290842674116885172300431366),(1362,127007620407462),(1363,8412526040113959207050),(1364,232759023588511171590498803726),(1365,932325396946477110),(1366,132506990739625),(1367,38690127656586875127545894),(1368,132506654998704),(1369,12765709902292852490266),(1370,2028466291749516060052333485178886),(1371,129207382007947),(1372,125359426838732),(1373,132502963167313),(1374,9298122880234411573334),(1375,1089990971021205705),(1376,133605831123122),(1377,1040449725517127830),(1378,1843413),(1379,114363102093451),(1380,262466865186225991416331452422),(1381,76171292834334579537576138),(1382,12322934001327489499150),(1383,139104530292962),(1384,936862535503929483),(1385,94905178255162380384550943),(1386,1103515514671038664),(1387,13577312604388730871887),(1388,4929222291818579336290314859438119),(1389,133605831123154),(1390,601709892008019875145216278732),(1391,228707009511518),(1392,10551929453568162258958),(1393,1085485721589465289),(1394,38690238463189494440640604),(1395,82473305383047),(1396,124524082349806706056069180),(1397,8523422699330979070151),(1398,1058470171206344843),(1399,1999061),(1400,100949475365906288218857546),(1401,8634058125577939419334),(1402,11437499272096421175334),(1403,9298212923638247186507),(1404,9298244509318241714380),(1405,38690127656592922642825242),(1406,38690127656591273710993430),(1407,118761685926023),(1408,114363102478471),(1409,16309223637),(1410,8412692696942356586638),(1411,199569951375454),(1412,1950088878576943126),(1413,1900633),(1414,860249),(1415,8486475169637500305608),(1416,13060772240176380764199),(1417,127008760782983),(1418,13651563459142507708466),(1419,8597218685024632193230),(1420,9335151511563212128460),(1421,15101263965),(1422,8486466158589753508040),(1423,16376406231),(1424,123709823836368),(1425,134154915815625),(1426,1843408),(1427,1999073),(1428,15101296853),(1429,1896072624640639046),(1430,14832828629),(1431,968388282986668167),(1432,1026938926232305811),(1433,958553),(1434,1843420),(1435,15503917225),(1436,16309223605),(1437,8296213655892576140887563882840074),(1438,1094507216106094805),(1439,990876590350131339),(1440,4237315833064344087779009381475393138711920706),(1441,118211795894422),(1442,76473524235186243397812378),(1443,76171219020334487710703824),(1444,13356465095208189386826),(1445,13577853047339735679024),(1446,262474119589653374185372729350),(1447,12507189738243388162054),(1448,8265123242997524987979),(1449,567631366935083183760035983048725752152090),(1450,5838848023),(1451,1085495618603483340),(1452,120960976576539),(1453,73450545540288976459186262),(1454,12684951582),(1455,38690127656578077960650774),(1456,38690238463189493501100092),(1457,1040450275608436886),(1458,1089992620221554834),(1459,69521130771167260804972683),(1460,1085496716772638893),(1461,1035951066040360999),(1462,9298240006267967611082),(1463,1049453076279795854),(1464,9298244509316563935374),(1465,132506655146150),(1466,118761685827607),(1467,91819019985034),(1468,2028466291749552967052931537059858),(1469,16175005865),(1470,8929215044004330766538),(1471,13355929156955920621615),(1472,282280555275775397087943393298),(1473,1026944424797134943),(1474,1049465171377447046),(1475,1035947225669755014),(1476,35365286459720864111280180),(1477,129207784546474),(1478,132506453811401),(1479,16175128792),(1480,1909594969065898043),(1481,16980312277),(1482,2068998919981883390543564107759622),(1483,76473413581748347780825288),(1484,113259361722383),(1485,111225898279992691517685777),(1486,132506722099345),(1487,262473514573395310948597170186),(1488,118761685434451),(1489,316949525762899292632633303062),(1490,1139543212648267957),(1491,14462706768234112671750),(1492,1062978719844114637),(1493,16980476124),(1494,111225787599529900205940815),(1495,1135039612953428137),(1496,13208386729564038815814),(1497,1612416766616059942),(1498,1053963822531436699),(1499,1085496717980573866),(1500,139103523545288),(1501,1139540463399272636),(1502,13577366650333306880080),(1503,13651612998738408783922),(1504,98967590600762),(1505,16376275145),(1506,128107601535126),(1507,13466573562360965169186),(1508,8929251051358054056050),(1509,8929206035155875692742),(1510,120406858768467),(1511,1103511116020621519),(1513,98967590600734),(1514,132506722107537),(1515,132506990485703),(1516,132506990485680),(1517,13208386729564038815782),(1518,932356186828841099),(1519,8670996655768945770638),(1520,9298244509318241452204),(1521,1094504467595583690),(1522,1094503917638443174),(1523,12322848430735546228806),(1524,67963555842068352477073370509482319890),(1525,6937420966373282454330931436748870),(1526,31243321877582079523831428445331070963849705832482),(1527,1103507267192979656),(1528,8929215044004330725581),(1529,972888030498160775),(1530,1080977166776803345),(1531,10215804678950112822160357106960881687566608594767936228811613710127325256),(1533,1085496717980950733),(1534,15237433987234829778958),(1535,1026924630433398923),(1536,6775141880085588885621298107613254),(1537,224308023312483),(1538,139104530301116),(1539,1035891143395270710),(1540,1094503916765896843),(1541,12684976266),(1542,9335151511563211866284),(1543,1058460275534053515),(1544,127008761258150),(1545,16175005897),(1546,1040450275608019079),(1547,1675407238955163700),(1548,1139543212648243401),(1549,1053911039865626654),(1550,1085492869623152852),(1551,1135041812513849533),(1552,9298086833846011830353),(1553,132503232192542),(1554,15053056623988175429650),(1555,16980541660),(1556,132506990731440),(1557,13208337187767973437478),(1558,8929264583050610270409),(1559,9298244509318174605513),(1560,118761684885527),(1562,120960977158219),(1563,16175112368),(1564,9298194954321929101383),(1565,125359158419656),(1566,981843547941068830),(1567,3724368744495445259213762556098501381221564482),(1568,856691383371008017142481805338),(1569,139104060407981),(1570,132506990542993),(1571,127558852821160),(1572,1139544862318362829),(1573,8892357580805304320145),(1574,1085492869019107532),(1575,8412728726838685819080),(1576,76473229087281614337671356),(1577,129758144512172),(1578,981853444753825822),(1579,15302598860),(1580,1094503917571219657),(1581,130306826453197),(1582,114363101437967),(1583,129208119345182),(1584,2474738727476690407505014072688662),(1585,111834530685453043344760882),(1586,139103993299117),(1587,2072752),(1588,8265069165717538734161),(1589,118758598426769),(1590,16980344941),(1591,9298240006267967209642),(1592,1062225701984066208323351543830),(1593,15101263953),(1594,109412288162616967747461162),(1595,13577853074278777233516),(1596,124806650757288),(1597,1135041812513841332),(1598,1094495120471548039),(1599,16376471753),(1600,1712329),(1601,7674777890850203615367),(1602,9298240006267967250602),(1603,648580472037040158),(1604,1026942225639629000),(1605,4929066279031579845472555744329754),(1606,1135040163179036841),(1607,927798153926205470),(1608,38690238436155800974745660),(1609,1035941169227751463),(1610,11585037196439035658266),(1611,15704481907),(1612,1616818657659502606),(1613,132506655146152),(1614,128646484713515),(1615,1008905284121591904),(1616,1035926881885814886),(1617,13356357007167529508906),(1618,13356510174086020554794),(1619,316949526095008244352936173610),(1620,1085495067438088337),(1621,8966144560948835467414),(1622,1094502817254269129),(1623,11437373169657520111647),(1624,11437247068317056942099),(1625,1360190444713361422),(1626,1135039063398908045),(1627,14905496164052754554914),(1628,118208976838794),(1629,8265069139324829949967),(1631,1876184),(1632,109412398870107956040917039),(1633,12081062027),(1634,100949106390486919353589774),(1635,1139543212648169617),(1636,122408351372412926619615298),(1637,123315045737123898500644930),(1638,222109000056931),(1639,15680281961188467425322),(1640,871547570758171732196060299281),(1641,1058466322915647623),(1642,12470512453119216607250),(1643,117570471193471488694116358),(1644,37783101309056862575353898),(1646,1085496716705767594),(1647,1085496717511073962),(1648,123709555335313),(1649,1026944424595824785),(1650,15302664337),(1651,539806539382691151824076365874),(1652,8966135553199758000274),(1654,125359426854939),(1655,8301998650772515184667),(1657,132506453811420),(1658,11585073225236054728730),(1659,125359426863249),(1660,9335016375533220200534),(1661,13356465085861937504303),(1662,6288294709540321106910483858055195)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2255201 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x26364c68b8312e1 0x147a501c8971406 0x14c45c1c74909fa 0x2264233860b0cc2) (w 0x56c4dd80f904da 0x260c3488795149a 0x1ff4436892d1212 0x26ee44d85c3107e)) (q (w 0x1d2c3ae84fd0a75 0x85410d8b5b0cca 0x170c3fe88950422 0x65c0c98a6a97a3) (w 0x56a5fcc1cd03a6 0x1d5432e89250a6e 0x22544368bd10436 0x76a5e8c2110ffa))) (q (q (w 0x1ee41df85bf0b12 0x2fe4108821517a2 0x9044dd864f113a 0x225c44a886d0472) (w 0x33bc30a883f0ffa 0x226c0e681d30396 0x8a45b441db83aa 0x17bc2a586c314de)) (q (w 0x119c593860b0be2 0x225c3cb864f113a 0x2722361ccef0c2a 0x182c33085311706) (w 0x1a440ad80f908ce 0x1ac435a864f149a 0x9045fc81db1376 0x1ff444a886d0d86)))) (q (q (q (w 0x33bc2e18615107e 0x75444d81d30396 0x17bc18a896a83b7 0x119c593860b022a) (w 0x16d2361c89701e2 0x227444c8b5b15b2 0x24b413a864f0332 0x56c346869112da)) (q (w 0x20fc0ed82790d86 0x226c3ec8cef0c2a 0x22840a48a0303aa 0x33820edc82510ae) (w 0x21f43dc85e91572 0x225c03d809100fe 0x9e44c681da84f3 0x225c50181d51136))) (q (q (w 0x5243ec88a1104a 0x66455e41db90ae 0x262c1078213042a 0x33ca2dac83f0db2) (w 0x48c44886c38956 0x313c1c0496b912e 0x21f43dc8b7119c2 0x24403f8279075a)) (q (w 0x25ac14585b500f6 0x228430a8897113a 0xeb641f82430fb2 0xeb4327898d040d) (w 0x1ff444b889510da 0x227c12187d91142 0x33bc3cb43ad907e 0x17fc59345b58fb2))))) (q (q (q (q (w 0x119c08980eb01da 0x16d413e815b01e2 0x228430a892d0d22 0x20fc44f82430fb2) (w 0x13cc20c8a6e8b6b 0x119c20cc11309de 0x17fe44b815b01e2 0x106644b80f10831)) (q (w 0x9d40cc8b8f1131 0x20fc12188250832 0x117425e8c1c8833 0x1a344b684191572) (w 0x193c44e896b0bfe 0x227c45088970b6a 0xeb40ea889b04f2 0x76c4c688250fb2))) (q (q (w 0x52642b88970292 0x148a0edc1d51471 0x9e63a5801b09fa 0xeb627984bd1571) (w 0x8dc0ed441989e2 0x13dc56789b71136 0x17b430285310a3e 0x20fc4c18a4d0332)) (q (w 0x173460b85d088bb 0x1bac2dac78b09f6 0x1f622ffc65d0cca 0xa5c67c478b82a6) (w 0xce4566887c8f73 0x339c2b688a18632 0x9d43c5889b0396 0x90c67a81db050a)))) (q (q (q (w 0x1b3c22e889f0a0a 0x2b7c350870f12f2 0x20fc28c8199125a 0x11763bd889d0ca6) (w 0x30123dcc2d70f71 0x13dc3dc8b7f0ade 0x2a2c5cb47b98bda 0x19024b5c2b9057a)) (q (w 0xa5c2a1898d9346 0x39c1b5824f0d7e 0x1d943dc85db12d6 0x225c11b82850db2) (w 0x226c0ea85ed0ef6 0x209442b814905d6 0x26dc58387b886d7 0x194c175889b06d6))) (q (q (w 0x117444c877b113a 0x20940a483e91126 0x1014515436b90ae 0x13dc2e685d104be) (w 0x339c23588a10ada 0x9d43c58211043a 0x1ff444a8af5141e 0x75c496870f0f2e)) (q (w 0x226c35086cf1342 0xa140e681cb03b6 0x90c3298adf12f2 0x1db453d88ea8db3) (w 0x17442f180d10cc2 0x1ff443684f70b9a 0x1dec44e86530c46 0x14ac2b78b4a8edb)))))) (q (q (q (q (q (w 0x65c102876d0ace 0x72c0e986d90322 0x75c3b9889b050a 0x24240ed879712f2) (w 0xdac44f824315be 0x20fc42b845d1132 0x2274329882507d2 0xdae44981490ef6)) (q (w 0x117604580850cc1 0x2b5c160894b10f9 0x1d342b7858d0ee6 0x14c4188851f14fe) (w 0x22640cc89af0d7e 0x227c56782eb09ee 0x188430d889b1122 0x1dec44e836b0c3e))) (q (q (w 0x209441f8857112e 0x8321b5c8930292 0x84a36cc1ef039a 0x1afa3a6cafb0f16) (w 0x2b3c27b851f0a62 0x176c0c4875e8edb 0x140c43ec59b136e 0x194c4c18a4d0eda)) (q (w 0x3014244889d06c6 0xfa40a4877b0bda 0x14641b5828d1126 0x1db6412883f0332) (w 0x1d3635089a10e99 0xe6c3b486ef05a5 0x14842d888eb0722 0x1b4c13b439b8ca6)))) (q (q (q (w 0xe6c29a88a18d3a 0x9740cc8211002e 0x253e10a894e8737 0x9d43a681d50736) (w 0x29343b986d915ea 0x260c48489a10d9e 0x1dec44e86530d42 0x6643b6889f0486)) (q (w 0x20fc42b87fd112a 0xfa40a48623104a 0x19021cdc36b1126 0x1b8c149476d8be6) (w 0x26dc3dc889a8dc7 0x8dc121889f05d6 0x1ee443e496b907e 0x3014244889b06c6))) (q (q (w 0x209442b82eb0bda 0x5243bd836b051a 0x16d23dcc39b1132 0x14dc04945b58e96) (w 0xe441cf8769002e 0x6e410885b111d6 0x16d433c8665036a 0x9743a681d503a6)) (q (w 0x21b436c826f04ea 0x2b7c0eb87fd112a 0x1dcc35086cf1342 0x32ca2dac6531212) (w 0x1fb43ec46798f16 0x14e236cc7fd10da 0x7cc2d785ad05f6 0x1a7437142fb83de))))) (q (q (q (q (w 0x97436c875d05f6 0x225457d867904fe 0xa34311883f0ffa 0x1a844d0877b113a) (w 0x1d844b589090ee6 0x9c213fc89915be 0x1d2c331825d019a 0x9842e685cf09f6)) (q (w 0x7540e981cd0bfe 0x16d40cb819304fe 0x1b3c4b587b9113e 0x2b7c350876103ae) (w 0x215c3fe889510da 0xdac1f48623107e 0x194c412839b1132 0x224c0a4877b113a))) (q (q (w 0x1afc18889a284ff 0x227c244839b935e 0x9fc310861b1122 0x215c44b836b051a) (w 0x161c2df427f8292 0x14e620989ea86d7 0x88c2778c81096d 0x52444b822388ce)) (q (w 0x18450e414984fe 0x112213fc56d142a 0x15a2224c69f0e4e 0x2d5a2dac1f503fe) (w 0x165e2df85c10b2e 0x165c33cc3b71895 0x1a7e0ea82848d3b 0x2ee236cc0730181)))) (q (q (q (w 0x26bc35f84890622 0x1c9e5e385848dc7 0x1d3629f83bd0b81 0x13e456f87610ac1) (w 0x1ee604889368f17 0x1f6631083211461 0x2f23fecc5d0abd 0x1e9c2de410d821a)) (q (w 0x184430988aa8f4f 0x20fe30788ae904b 0x32a240bc8170495 0x1a1c09448578a82) (w 0x184c5a941298cb6 0xa9c155842e8d0f 0x59c067881690fb 0x3f44cc85b6902f))) (q (q (w 0x126c30986329127 0x20fe309883e912f 0x20b244cc2cb0db9 0x10a2ebc5d70bb2) (w 0xe443e24043862a 0x23922eccbf50f6e 0x20fe41f88b10c32 0x324244ec64f1175)) (q (w 0x8c42e048eb8936 0x26661d8854b12d7 0x562349c6930fa1 0x14f437649bb8122) (w 0x27260068aa68ddb 0x27ae3a7842308f9 0x311a4cfc199133d 0x27ac5af4a03837a))))))) (q (q (q (q (q (q (w 0x2f224f5ca9b125a 0x17141e34a0f919a 0x126c3dd45c58722 0x31543f54a2b8f92) (w 0x48c31089ea9463 0x48c3108b5e93d7 0x2a9e64c85209473 0x1e960cc87a51989)) (q (w 0x22c255ec2370f2d 0x3f44204ad98c2a 0x8ac36c4b079122 0x270c1a4847e8db3) (w 0x2d2e24c8adf0cd6 0x2ea5a9c073028d 0x9944044b57807a 0x14003812e96b7))) (q (q (w 0x2e0e1d886d896d3 0x2e5e471861510c9 0x50a5e3c1231071 0xa845a94bc980ea) (w 0x12bc076814296a7 0x4b409587fa97a3 0x2b663108ad897eb 0x44a081c6850205)) (q (w 0x8c442b468581d6 0x1b2636482748463 0x22e242bc2430f2d 0xf40874c1796a2) (w 0x30ce0e58ca6983b 0x2fb64df899717d9 0x237a615c1991855 0x209641288b10c3a)))) (q (q (q (w 0x312e44485711115 0x1184627c0ed0225 0x24007875898ab 0xf5c2e84c5d801a) (w 0x8045f04c918486 0x126c45545bd8b7a 0x49c3304c9991be 0x17c43024ca7824a)) (q (w 0x32ce1e78a009953 0x452569c1d515a5 0x7d44e44cbd8612 0x2f6a670c1c519b7) (w 0x187c46e4ce78332 0x236a675cc9710ce 0x31e2677c8df0ef6 0xa5c63c4cf18452))) (q (q (w 0x33fe2a28cf98536 0x34063f2861f0fa5 0x340e0c482971819 0x55c643cc870fcd) (w 0x34164d089250422 0x218a674c80919d1 0x5743d94d078c2a 0x187c30888689a13)) (q (w 0x194c32888e29a17 0x21940ea88da9a1b 0x21a449b87ea9a1f 0x6140c482349a23) (w 0x215404887d29a27 0x1c6638c87ea9a2b 0x1f4c3f586490fcd 0x1b5e0ea86d69a2f))))) (q (q (q (q (w 0x1eda517ca2f10c9 0x215a68cc88b043e 0x186c3f448578c36 0x25de56c89769a37) (w 0x2b663e986210fb5 0x206a68ec51518a5 0x239268fcbc10c2a 0x219a690c61b0c2a)) (q (w 0x348e69088690c1e 0x34963eb815d0f6d 0x219a693c15d0999 0x22ba694c6190c42) (w 0x34a669488590c36 0x34ae42086211071 0x33a60078c7919d1 0x3c00680091005))) (q (q (w 0x23264648c5c9a5b 0x34b2620c61d1881 0x7e45f14c5d914e 0x1fc3d94d2d8f0e) (w 0x89c11988c89a5f 0x21fc04187ba9a63 0x34cc10f82109a67 0x17ea699c8ad0f76)) (q (w 0x6b40d14d358936 0x34e64f488089a6f 0x283a69dc2270549 0x342c6834d3d852a) (w 0xa6414a8c5c9a0f 0x350640489b69a7f 0x1224378829719f2 0x161c62946f18bda)))) (q (q (q (w 0x195e50a865699f3 0x341c46f4d4393ae 0xe444874d0b9a16 0xe7c10f86489a8b) (w 0x27bc2b44d4780fe 0x34ee14c8d3a9a93 0x352e43481231161 0x1eca6a6c35d0989)) (q (w 0x55403f87bb0246 0xa645ff4d4f82b2 0x22341c987c697ff 0x21a40ea88de9aa3) (w 0x2f7619e8bdc9aa7 0x2ff2646c1851919 0x10fa5fec7390726 0x240b54d5585c6))) (q (q (w 0x48c43f416b801a 0x5640aa80911a2a 0x18f631e8c0c9aaf 0x17b44d7890d0bb5) (w 0x3566171891c921b 0x60c117854117c1 0x2f860ff82348a83 0x2b926adcbff0549)) (q (w 0x5b42b64d5d8ae2 0x251e4a3820e9abf 0x2ed26b0cc811775 0x80c65a4bb586ae) (w 0x341e3118d06996b 0x32da0b7c51302dd 0x8b46984cb782c6 0x279615d89e49a63)))))) (q (q (q (q (q (w 0x1cca662c4d51989 0x131c6684733830a 0x1a7e30f869e99a3 0x2aa251dc6191475) (w 0x187c0ed44d789ae 0x2aa60b38bf883b7 0x2b4a5fcc6191921 0x14343934ad38c3a)) (q (w 0x278e61b89e28e4f 0xbea265c4cb120d 0x59c535417382e6 0x165e0c5859685f7) (w 0x23aa34ec18b0d39 0x13645d148eb8ca2 0x1e9e61b87a689b3 0x2e3226ac4d517d9))) (q (q (w 0x194444b49078576 0x13462688c40912f 0x31822e2c6530b89 0x193c40744cf899e) (w 0x14e661b8538901f 0x23aa115c22b0d39 0x187c36b44c7898e 0x185e30b878a8d3b)) (q (w 0x272236bc39306e1 0x20c36b41f983f2 0x22e236bc7b310aa 0x323c3f1478b8ae2) (w 0x2184165885491d7 0x1ecc31087ba94d7 0x251e0ea8946971b 0x754687821f0f85)))) (q (q (q (w 0x2fb614a8c9e9747 0x3312620c2950549 0x21f44364c61872a 0x323e1008c6e90fb) (w 0x2dd2648c8e91175 0xfc42454b758586 0x35964d0893a9ac7 0x68a5d0c4431741)) (q (w 0x1a6c4a086a50002 0x14345bf400182ce 0x9640d680010a12 0x2b4c64a821303de) (w 0x1d844c581d51276 0x48c345868f12f2 0x68e49e87e48003 0x283a4a0cd1b0fa5))) (q (q (w 0x22e264acbc10c36 0x1ee268dc85b0c3e 0x2a0a000c0910002 0x8b41524d6782ba) (w 0x31be0b68c6e9ad3 0x28426b5c3911989 0x4b43794d6d8672 0x215451c887e9adf)) (q (w 0x303e04a8c0e9ae3 0x35ce3fb86211005 0x275a6bac0e9021d 0x282c0874d778672) (w 0xfc05e4a0b8226 0x2a6c5d0847c9af3 0x2d7c078892d0e9e 0x59c0b485d09743))))) (q (q (q (q (w 0x1960328ad09af7 0x2b4650c81f719f1 0x24c2176c30905d9 0x284c1be493184ca) (w 0x30e430a8a6a9afb 0x38c07285e094d7 0x35fe30a888e9873 0x36061f78d150122)) (q (w 0x32ca6c1ca8b0989 0xb9c2824cb387b6 0x1419c86cb13ae 0x274c1fe8a589b0b) (w 0x62c68e4007800e 0x17c1c149d38a22 0x129e253848a94b3 0x347615e835916f9))) (q (q (w 0x361e19d8ac70921 0x1c2435681711409 0x25241f4470985c6 0x362664082c09293) (w 0xdfa6c5c2291391 0xe3c3034d8d8906 0xaf41f58342871f 0x5c40bf8c6e8687)) (q (w 0x363e50f88e698df 0x10e26c8c5710abd 0x6f45d74d8d9b1a 0x6f664d853d0a56) (w 0x207a6c9cb2507d1 0x364c64083e91336 0x266c4a489889337 0x262620b8b1e9293)))) (q (q (q (w 0x364c65f83a109de 0x25c41f484531292 0x25c625584ee9293 0xfa61f4894908ce) (w 0x26924a4ccb50ad1 0xab45a6499b8b0e 0x223c26888b0963f 0xa421f4b4d91be)) (q (w 0x25a440f402d805a 0x279c04087ba996b 0x1f926c9c3e91472 0x36563ed87d7153e) (w 0x35c61f48d931ae1 0x364e1f4812308f9 0x365e1b880810f91 0x36664e68a971b25))) (q (q (w 0x1eda5d0c1231741 0x1f5c444887f125e 0x8bc2df492f9102 0x134413e879c9b37) (w 0x1d943a787950abe 0x193c5c8892d1212 0x322a6cec3e90ae2 0x32d255ec3e9157a)) (q (w 0xae42624c8b997e 0x2ff42744cb5856e 0x2ff61f483930106 0x84a6cfc5f10e35) (w 0x1ace1f481990d66 0x1cf428083631b05 0x360e59684c48e7b 0x16fc2a5858b17a5)))))))) (q (q (q (q (q (q (q (w 0x25bc3ba4da18b82 0x202a4b7c3e90726 0x2cf46a6480b86ba 0x2ce46114b47968e) (w 0x140c54584c51016 0x1f8664587e1168e 0xa3426884df0f85 0x125456f8abd1386)) (q (w 0x2af61f4812312ee 0x1cc449287b90039 0x125444088b909a2 0x27426a6c3e90246) (w 0x202c10a8233125e 0x27440488946925f 0xfa410a82330f86 0x3534497896f1016))) (q (q (w 0x2b7a4a3c123092a 0x3536268896f9386 0x2af26d1c3e91172 0x251c4978da302ba) (w 0x2d1c2818a8b098a 0x12543f08123197e 0x24ea3f0cc8b12ee 0x8cc3de89d10102)) (q (w 0x202c3ee8881042a 0x1cc454589a1098a 0x1f745a381b10a06 0x194445a88b916a2) (w 0x1f8664584950fc2 0x22d61ab85b51015 0x131430383631251 0x32fc587840d14ba)))) (q (q (q (w 0x322c3f0873d196a 0x24a6119880a8fc3 0x2d043dd856f1889 0xe1c1c4838d0726) (w 0x2294437866b1536 0xfa43288adf134e 0x1eec4948d82925f 0x1f6c43f892f02ba)) (q (w 0x170c24a87e11146 0x365a3f0cc8b12ee 0x2a2c26289291842 0xc84396850312c6) (w 0x125446f8b4d168e 0x22c444788d1117e 0x81429d492f87d2 0x1ac0ee81750152))) (q (q (w 0xa2c14381eb0526 0x1bac3ad80d309fa 0x2a8c33986ab0dce 0x100437b87ff0e0a) (w 0x364c27283230636 0x293433e87390362 0x1a3c34489791386 0xb3c163868b0d1a)) (q (w 0x1f244b280810eea 0x233c43d88191842 0x5741f48123111e 0x2cb426289290f92) (w 0x24bc2a9873d11b2 0x22fc45887eb0246 0x12542d08c8b0fc2 0x3672035c9770b86))))) (q (q (q (q (w 0x320440f40a98642 0x32fc0bac4f301a7 0x181c2f18b6083bb 0xb1e1f4849512ee) (w 0xc6e30185250bb5 0x2a63f380a90fc9 0x22146a38d3b0f6d 0x220444587d71112)) (q (w 0xfa40918d4c8647 0x1f0c0ae85c489cb 0xa9469d8531042a 0x236c45c8a5b0c16) (w 0x17c419180a909ca 0x74163828d0c0e 0xfa459b8977092a 0xb1e60d87e68153))) (q (q (w 0x1ac0ee873d0151 0xc8e4b78d928153 0x174c2b283e91b2a 0xd5c3038b0f0796) (w 0x32d459682c106c6 0x25dc24a80a903ba 0x77445d40a9997e 0x1ac05486510c9e)) (q (w 0x2a445381748153 0x2442bb864882eb 0x34fc1c8801d0fb6 0x1cf445583e9166e) (w 0x22b443f81751146 0x22aa272c06b0152 0x2c3c2e98b6d1aba 0x22b43278977092a)))) (q (q (q (w 0x1ac30385e30152 0x139459684c506ae 0x2a61f48175196a 0x258c56680910039) (w 0xc843f581b10e5a 0x77445f873d11be 0x1ac47188b1092a 0x5d61f480a9111e)) (q (w 0x48c04087a31b25 0x10e407883cb0fd6 0xed418189430f92 0x125425c881f09e6) (w 0x22c444788d112ee 0x1faa0d8c3e90152 0x2c3c68683cb0646 0x5d40d88cb5117e))) (q (q (w 0x1ac4588977092a 0x22ea035c3e90152 0x20c00840a98f16 0x6c62b887d882eb) (w 0x22b2035c45b00d5 0x13ca191c87f0722 0x144c62343bb8776 0x178225cc511030e)) (q (w 0x139621e878501be 0x144607481050221 0x2e82289c58717b1 0x1f9a2e2c3e90c42) (w 0x364a339c7d70722 0x18846cc467d8c42 0x1ae4d7806a8d1f 0x1aa355c2d70a05)))))) (q (q (q (q (q (w 0x178c3cf406b88b6 0x2b7c6ae8a9f0ec2 0x1ec2373c3e90642 0x1bd2396c7c10332) (w 0x32fc5a346f58726 0x1bd61f486f48eeb 0x1dd23c5c9e5103d 0x217c3c5477588b6)) (q (w 0x29bc27947758eea 0x1d0c36b478b88a6 0x216c26286511252 0x21a400e83210f16) (w 0x209442f885510c6 0x194444746d787d2 0x2a2c36b47439102 0x216403587750a06))) (q (q (w 0x312c2ae46d780d6 0x22fa3bac88f1112 0x57437a478b8152 0x219432786e68deb) (w 0x125442a886310d2 0x216436b882500d6 0x104c58746d780d6 0x114c0ee46e7881a)) (q (w 0x23540cc884c83bb 0xe2e1c58b0e8f3f 0x15a400e82151865 0xfa41ab83631016) (w 0x110c1c58b6c8f47 0x19443d188650bf6 0x25dc430883910b6 0x1ac24a885510d2)))) (q (q (q (w 0x1cf437384c506ae 0x77636b81dd196a 0xe2e686889d117d 0x1ac42f829d0dc5) (w 0x24943b3406b83ba 0x13161f4890a83bb 0x362a36bcc3d0fc9 0x31e46a0473d845e)) (q (w 0x5561f481548f47 0x10a20acc3e902b1 0xfa4275442987d2 0x139e1f484e689d7) (w 0x56a0abc3e902ad 0xfa423f415b87d2 0x11f61f4847c88ff 0x13a223dc3e908f5))) (q (q (w 0xfa427144e987d2 0x10b61f4842c89c7 0x10aa217c3e9085d 0xfa4240442b87d2) (w 0xdc61f483708903 0xdba1b9c3e906e5 0xfa41ba436f87d2 0x1f661f489e686eb)) (q (w 0x2a6a3f0c3e913c1 0xfa4541482587d2 0x242e1f48afc913b 0x1a82484c3e91211) (w 0xfa44c146a187d2 0x24be1f48ade9253 0x1932496c3e91259 0xfa4600464d87d2))))) (q (q (q (q (w 0x25961f48be8928f 0x2faa4b7c3e915f5 0xfa45af498387d2 0x27861f48be693a3) (w 0x724f2c3e9187d 0xfa437f401d87d2 0x243e1f4890e8dff 0x245248fc3e9123d)) (q (w 0xfa43bc491587d2 0x19ae1f4866a8ef3 0x1e5a4f3c3e915c9 0xfa45c8479787d2) (w 0x2a2e1f48cd89507 0x203a0edc3e903b5 0xfa4343480f87d2 0x81e1f482068d0f))) (q (q (w 0x2aba30bc3e90c2d 0xfa44f54a9b87d2 0x267e1f4899e93d7 0x2d2a3d2c3e90f49) (w 0xfa41d94aaf87d2 0x2af61f48d048767 0x357242bc3e910ad 0xfa46a74adf87d2)) (q (w 0x2bee1f48d5695cb 0x351243ec3e910f9 0xfa451c4afd87d2 0x26ee1f489ba9473) (w 0x23921f4c3e91acd 0x194c32888e10ef6 0x2d1e46684189683 0x2ca640f8b2914dd)))) (q (q (q (w 0xee65a383b9119a 0x10b25a3c77b1919 0x1e642144b4b8e42 0x165e11485968f33) (w 0x2d362c585b50b7d 0x1aa5a8c995085d 0xb024adcce912b6 0x256c114880b158a)) (q (w 0x2ce46098b7b197e 0x2cd425583b9166a 0x193c40d43b988ce 0x2040ac495b9192) (w 0x2d86196898096bf 0xdca016c02d0e11 0x24142744b7596ea 0x2e466188480920b))) (q (q (w 0x12de46684b7071d 0x12dc16c8d8d0e19 0xe8225bc4531642 0x114c27784f31312) (w 0x262604a83828e1b 0xb02590c53909e5 0x276c37983e506b2 0x24dc08c80f1115e)) (q (w 0x2e86466815702b2 0x1dcc27483530b5d 0x2fba1a9c3970e72 0x2f9e30586070a92) (w 0x13a25f4c09106e5 0x2aa5f5c3890932 0x13c33140ab873e 0x2fbe27483711996))))))) (q (q (q (q (q (q (w 0x3006344873909d5 0x306e20180d11401 0x2ac24e0c9c109d1 0x283a0ffc6db03fe) (w 0xa6414a81371466 0x9dc0db8a9a9467 0x2b2416981d50a42 0x1c541f082b30562)) (q (w 0x196400186d50df6 0x9cc120823908ba 0x293c46b819904ea 0x11fc048808b111a) (w 0x1d3c367891302b6 0x1a84326841f0d22 0x213c4ce84c5125a 0x1fa4078881510f2))) (q (q (w 0x283a1f0c6530232 0x3ac05d8d3b045a 0x12540a5499d8216 0x238450783e1052a) (w 0x26741138233045a 0x2ec01e8d5a87c3 0x34a4457883507c2 0x16c096806310ce)) (q (w 0x2334002804500da 0x23bc08b40458f8e 0x267405e814b07c3 0x34d44464a4f919a) (w 0x30ce4178a0e9843 0xa9403a8073045a 0xa40118a33149e 0x1f1c06e80450e8e)))) (q (q (q (w 0x28ce0f682fa808b 0x2334011c0230af9 0x12c00d8a32949f 0xa1c144847f0c6a) (w 0x19b44ba89a702b6 0x1d1439c873b124a 0x48c24d84e30e3a 0x213c247889f115e)) (q (w 0x38408283870886 0xf43a380c3022e 0x348c0d58651149e 0xa7409f8a0f11ca) (w 0x219c14682950272 0x3c443c88cb054a 0x1c76039807500da 0x1c7411680b51865))) (q (q (w 0x1c763f4807300ea 0xa54507822d16ad 0x1c744ce81410532 0xf861f081428e3b) (w 0x237445787650361 0x22342b484911506 0x17c47089ef106a 0x1d1c33c809500ba)) (q (w 0xf8406a80ed027a 0x239401488cd018a 0x6c6348892c81ab 0x22bc091873b82b6) (w 0x4fc3a380e1091e 0xf432880d500a6 0xa746908a0f11ca 0x3c41528867052a))))) (q (q (q (q (w 0x69206ac02900f6 0x2bc1168a0f01d6 0x11438e8d3b01aa 0x1163f4815d0f8e) (w 0x23841d28c21115d 0x239469182c10c96 0x110c185891b0cf2 0xa9408a80c5053a)) (q (w 0x3ac507822d007a 0x35669d88cd01da 0x43c0a0803d1a79 0x283a06acd3b01aa) (w 0x3ac09c81a59ad2 0x2d46208a0e8e3b 0x35438e810f007a 0x5743e380d59a76))) (q (q (w 0x43a38ec0450fd2 0x4dc09882a5016a 0x4cc60e8a0e8263 0x17ec446499d852a) (w 0x32245dc883f0702 0x2e422184951876 0x44c0a5803f0162 0x238450780eb021e)) (q (w 0x26741528233045a 0x5743e38d3b0262 0x1fa438e8045119a 0x4c605b814a808b) (w 0x2ca40228b251179 0x11445e88cd120e 0x20fe4668ce48e3b 0x207c55c8aa509e5)))) (q (q (q (w 0x246c20d499d897a 0x13c42778ab908be 0x72c46e8191133a 0x83c49d821111ae) (w 0x1f1c10f807f133e 0x193c541898b107e 0x22f446688e51a46 0x1fa4433884f008a)) (q (w 0x117e38e88e1106a 0x12fc0228b351179 0x11602288bd08be 0x261a22fc333130d) (w 0x7544b7471d8b1a 0xc2c1828a8e907f 0x23ce10f88f29317 0x267638f896306e5))) (q (q (w 0x1312403c8070709 0x12024d3c61907ae 0x2a5c2404a3387ae 0x2a5e4898bb0949f) (w 0x2c96388892502ad 0x284c16086db1379 0x26542154a439486 0x664121877e932b)) (q (w 0x7b4144477f8c8e 0x90c13a41ed83e6 0x2ca627c877e83e7 0x1bf2592cb2506e1) (w 0x15242e046fd8a7a 0x16562ca8c4296af 0x20e25d8c07f02ad 0x234e4698861133e)))))) (q (q (q (q (q (w 0x269260ec5871775 0x13a2610c56506aa 0x1ddc3264c33892a 0x30f6390842e8eef) (w 0x1582522ca45125d 0x56a61fc16502d2 0xec42df4c418122 0x312e19c84929887)) (q (w 0x2f22533ca670c99 0x207c67944bd897a 0x126c2734907920e 0x1bd619086f49793) (w 0x322e03a83b70189 0x1932646c5250c05 0x24245744cb58eca 0x184630885710c9e))) (q (q (w 0x16740dd83010069 0x1ad433f839f0156 0xd6329821f0422 0xe041c1832d15d5) (w 0xe7c27441bb9242 0xfa400a80aa8603 0x2ae23283ba802b 0x30321ddc39109d5)) (q (w 0x299a1f4c1890bf2 0x1202232c61d0642 0xfdc5bb459d8642 0x19fe3258493154a) (w 0x2642ef84171241 0x12140e0817101c6 0xdf41c284b90cfe 0xac5528c3a890b)))) (q (q (q (w 0x12e41be8385090a 0x84c5d18a2e890b 0x174c591467f8422 0x704477864b0926) (w 0x12e4242800500b6 0x1bda242c38506fa 0x1bca533c445088e 0x2d2c4964ae995c6)) (q (w 0x50a591c2cb15d7 0x186c4844b4b86c2 0x251c4b2870696ef 0x135421482b307a2) (w 0x188430f89bf132e 0xb2c275890f0e72 0xe641ce87fe8567 0xe7665a85608733))) (q (q (w 0x213c3f4804515c1 0x22b4091886487a3 0x251e58486a089ab 0x9c24b7c24312dd) (w 0x33aa4c7c42d131e 0x22ba5d1cd2905c2 0xe3c2078793094e 0x22f45c9860711ca)) (q (w 0xeac1d78921130e 0x1144668387074a 0x27340918b90871f 0x16411980c0875f) (w 0xd6459844a78702 0x23343a382331886 0xe0c16c82e50702 0x194c54d44a7894e))))) (q (q (q (q (w 0x2a7406088bd042a 0xb040ea884f0332 0x2bb4198805911ba 0x141416c8381119a) (w 0x235c00e8ba310ce 0x129c470838305c6 0x22bc22d83ae80b3 0x270c4928b31065a)) (q (w 0xc64466892f0d42 0xb9402c874710ce 0xe0416c8ba30fd2 0x22f202cc383008a) (w 0x238402c8653096e 0x1661c182e3094e 0x1fa403f821f133d 0x22f4329884f003a))) (q (q (w 0x1f1c2d08ba3096e 0xe0c17188d700b2 0x198c2008c248183 0x22c042811b085e) (w 0x16dc3c8819f01fa 0x213c00e87e907a2 0x24a43508993124a 0x219c022881510f2)) (q (w 0x227c1c182c31746 0x10041f140c18182 0x24a20cfc42d085e 0x14c446b81990cce) (w 0x1dec691860b171e 0xb9600e884f0886 0xb945a083b91179 0xebe2c48a4285cb)))) (q (q (q (w 0xf4632181f70acd 0x1142e289eb113d 0x24ac44f44a78fd2 0x48c5ef88ae896f) (w 0x17163f488cd0232 0x233407880fd096d 0x30ec5d08642896f 0x1a7c103828d11ca)) (q (w 0x64413688af1822 0x235c44f82130f72 0x3f44d089250cda 0x21e426c86a10d66) (w 0x11446688151196 0x13fc0ea87e90122 0xee447046678aa6 0x88c47247938c9e))) (q (q (w 0x199c5a088bd0f26 0x199e00e884f119a 0xb0246bc8cd0445 0x261c1f2843f197a) (w 0x22bc08c8a8913b6 0x249444f87b902ae 0x136435080f101fa 0x233446b88bd1682)) (q (w 0x1fa4048884f008a 0x199e33388dd003a 0x2fa427582f517dd 0x55c08c80d51aa2) (w 0x3e439c89250e1e 0x1a8449680f101e6 0x21e432884d91212 0x213c02288151196))))))))) (q (q (q (q (q (q (q (q (w 0x743f4809106d2 0x22ba17ac66711ca 0x24943dc815719da 0xbd445e87930d42) (w 0x2334048866711ca 0xbd600e87e9008a 0x4640918951115d 0x1f1a333c7e9119a)) (q (w 0x199c0ab807f015a 0x24943f48045119a 0xbd4446801d0d42 0x25fc47240ad90ce) (w 0x223446680ad0f26 0x182a056c86705ea 0x15bc5a082a518ee 0x692333c29d0c86))) (q (q (w 0x190416085f90b32 0x1f1c14e88230c86 0x199c2218469113a 0x1dcc39c8045119a) (w 0x22ba0d2cb411212 0x69424a84a7096a 0x2d04470886711ca 0xd20d2c0ad117a)) (q (w 0x3543e3821f002a 0x3e408c8cd70ce2 0x21e43ec815701e2 0x213c3f48045102a) (w 0x249448487390cf6 0x565a0801d0d42 0x28740ea85711945 0x48c2e288af11ba)))) (q (q (q (w 0xd63f488cd0232 0x12dc44f838f0181 0x1f1c01a89d10b6e 0x69400a807b00fe) (w 0x1a8449789250ec2 0x213c3f4804511c2 0x219c17a888d003a 0x5605688bd1682)) (q (w 0x227c16182e50f21 0x1f1c1d880590706 0x213c3f4807b00fe 0x219c17a888d003a) (w 0x5405688bd1682 0x16616d8a3e806b 0xcec4c389190e8d 0xfcc5098ae9065a))) (q (q (w 0x3f444f837707ca 0x48c45787d901e2 0x1fa402288cd0232 0x6c40ab40c18b42) (w 0x5401a80c101ab 0x223405688bd1682 0x1fa4022884f05ea 0x1dec691401590ce)) (q (w 0x2f3c5104035802a 0x2b61d48a131346 0x32044d185fd1775 0x3582060c8cd141e) (w 0x1e0c53280c10b1e 0x283a060c2a3119a 0x12d43208a7d0bf2 0xa0c0ab41a58546))))) (q (q (q (q (w 0x1df44d0892511e6 0x1f1c03f839f0b5e 0x694321822d0ade 0x30424e88bd096a) (w 0x854151803511c2 0x34a44a08647008a 0x33ac4338d21106a 0xa746904035802a)) (q (w 0xa9200ac01510ce 0x9fa00ac015006a 0x37435140358672 0x30601b8116808b) (w 0x290442f84b518a1 0x186c69484b519d6 0x186c3118959002a 0x12d45d541a5802a))) (q (q (w 0xb9619c88f084ff 0x153c17acc570c15 0xadc42f85f9192a 0x34a425a81a518ca) (w 0x69600a861b19d6 0x69469484b50c81 0x5430d862312b2 0xc5e2a38316834b)) (q (w 0x43c089831314a5 0xdde4908a468627 0x2b821c7c09106e9 0x223a1d4c0fd16a2) (w 0x14e2253c8bf159a 0xe4440744b791de 0x7660ec842a8a73 0x151e3f386530fb9)))) (q (q (q (w 0x1f5c3f38bad0fd5 0x2f3421545998fca 0x17164948993104a 0x16b22fec81f19ed) (w 0x199e3f387eb058e 0xff220dc3550835 0xf343038671881e 0x1a8e51887dc8cf7)) (q (w 0x17662ec8c691175 0x24da3a3cd0b1259 0x185446c41b18362 0x126c37a477d90c2) (w 0x1e0e31088a28deb 0x1faa3c9c77b0e85 0x126c4f547b98ca2 0x1fa61ca83728f8f))) (q (q (w 0x20561c283550705 0x22ec47487e10fb9 0x208e2f6863c8fc3 0x2fc241acb130131) (w 0x17dc4c648678962 0x14540fc48798572 0x17cc1f585de83f3 0x17ce4c488f48a2b)) (q (w 0x255a446c5ed0bb5 0x194c18043a7874e 0x22763288bc88603 0xeea15fc2bf10f1) (w 0x186426743bb8ca6 0x21e61b18d1c899f 0xd4a44fc61d18e9 0x30dc25b43538ca6)))))) (q (q (q (q (q (w 0x22be5b38b1c896f 0x1b9a45ec9ad1775 0xae41bb46e78572 0x17ce00285f286ef) (w 0x306a466c64f15bd 0xaac65948d78556 0xaee15d837691bb 0xd121bbc65315f9)) (q (w 0x187c429434586b2 0x1aac37848e190ea 0x264467589b70bda 0x26cc1cd46ab9a16) (w 0x24d46858ceb0d56 0x19041b18c048737 0x1f9430e87da8d57 0x1bc64908b2e8c3b))) (q (q (w 0xb8c0028d590d59 0x23965118a051626 0x1ca647887290701 0x24ca474c5d30871) (w 0x318445449338522 0x224644887bb115a 0x255e45f861510b5 0x192e02d805f0c95)) (q (w 0x202218dc5ef0635 0x33842dd48099262 0x2e2c2c48c210b7e 0x270e3098850931b) (w 0x276e09780550295 0x1f5c43f812310a9 0x1676091859c93d7 0x19aa507ccc303c5)))) (q (q (q (w 0x2bdc4584a418d46 0x290c3288c169487 0x1f723c9c38b0f26 0x290c25347b98f72) (w 0x205a253c88f11c6 0x7144a94a4384ae 0x6c631081b0948f 0x55a529c98d1335)) (q (w 0x4146ba4a9d9802 0x14464c3851095bf 0x1f6c3f586131481 0x32ec3ee4a418fba) (w 0x2bb624d888e95d3 0x2bde3f380911115 0x21fa4edc9db0289 0xb2c2144aed95da))) (q (q (w 0x12445b2849295fb 0x15940fc856c9627 0x2cbe19d8d6e83f3 0x213a598c2c30a41) (w 0x348a427c8390c36 0x1c742b441a5834a 0x1244205806116fa 0x15a238ec33f0916)) (q (w 0xccc2c686431816 0x214238ec4b10e3a 0x20c00e479b8f36 0xef44b58d1e9683) (w 0xef62a482b90456 0x16ca2dacc890b69 0x1e622d9c41311de 0x217a3ccc77d14d6))))) (q (q (q (q (w 0x12d45dc88a70c42 0x1afc18889ae914f 0x197a188c1a5114e 0xa0c068825710ba) (w 0x56c13a842f02ca 0x249436787210426 0x1d543a981b51342 0x36043348521154e)) (q (w 0x741f780fd0332 0x17c468f81e70f36 0x2a3c0a48a6b18fe 0xc1c2a78cad0efa) (w 0x170c2988543061a 0xc446858977034a 0x140428e877c8507 0x239a32fcd0b09ee))) (q (q (w 0x23fc535814908ae 0x342c4bb81a50586 0x229e6bf88548cd3 0xa0e23482830c15) (w 0x30ea209c4131659 0xa0c4bb861511a2 0x217c61d48d18622 0xa0c188897711a2)) (q (w 0x29ac47381488507 0x180a188c9770586 0x6942a483bd0be2 0x23461c88864877b) (w 0x7e62808b3703f1 0x6340c3818b1a3d 0x2a9e69d87c892d7 0x2a9c30a8d3b0f65)))) (q (q (q (w 0x29aa553c95702ba 0x265c21482c30d96 0x2a74275807b0e72 0x2cb668589770c8e) (w 0x2cb41c3807706cd 0x6946968957154e 0x46424583cb0b22 0x342c19982830922)) (q (w 0x52422183ef12ee 0x25ac62b846708b6 0x2a9e2c48d9a8b23 0x1c7c4b18d811989) (w 0x26f44538afd0722 0x140f187870efa 0x25dc68583330292 0xe444ce4b2d803a))) (q (q (w 0x229c5358d8115fa 0x16c3c382e10efa 0x2e5c596817d00c2 0x28440a481a5154e) (w 0xccc24583cb0922 0x744bb82831a16 0x1e6653d879885c3 0xd7c2c085691a15)) (q (w 0x164468f849105c2 0x255c22d84430506 0x25ac62b833308ce 0x1e62170c9771a16) (w 0x285a2c0c1a50be2 0x122c1e585811426 0x17c40c2896b0506 0x159427b81a517c6))))))) (q (q (q (q (q (q (w 0x342c4bb833306be 0x154432f8bfa8b03 0x181468589770a62 0x29ac57e871f1226) (w 0x6942f881850efa 0x342c199848b0796 0x154645389770506 0x154428085d70bb9)) (q (w 0x122c0d285f108d2 0x110c22d814905c2 0x342c4b58c570666 0x6022a8c9770506) (w 0x28442a88b011b0e 0x52419982e10b02 0x116c234846118ae 0x25ac68589770506))) (q (q (w 0x17c441642e18886 0x16061c88b968aa3 0x16463d986150f91 0x109c06e81710bc1) (w 0x2bfc19f843d091e 0x304a213cd6307e2 0xb8430545d785c2 0x255c3878af08f33)) (q (w 0xc3432f84ed0ea6 0x175c5cb87990a62 0x229c18c84270292 0x1404188877d0506) (w 0x17bc16082e10672 0x342c19981a50bbe 0x181a186c96b12ee 0xb840d2830d0baa)))) (q (q (q (w 0x255c1de8580861b 0xe1c5a084ed0b22 0xb84141836f06ea 0x342c19c88a70632) (w 0x150c334431192ee 0xb84213814914d6 0x69414189771a16 0x6941868784877b)) (q (w 0x25dc0d2828314da 0x1e6c07e83ee861b 0xc443858993085e 0xf2c1f582c1077a) (w 0x109c0a4896b061a 0xccc0d2828305c2 0xc364bb8d0b0672 0xc4618689d71a15))) (q (q (w 0x122c2e982e10c0d 0x6944bb8283061a 0xaa44f242e18622 0xb82186c36f0696) (w 0xa0c4bb8d0b156e 0xd64508824e85c3 0x24c430389b918ae 0xa0c4c889350736)) (q (w 0xc460d282e10bda 0x17b44c88c570c0d 0xb844dc83110b1a 0x332a141c283034a) (w 0xb8627384eb071a 0xb645098a5915c5 0x16e42288ce2877b 0x87c3d244ed9532))))) (q (q (q (q (w 0xc841b840838106 0x17562b88bbc8b03 0xeca2ebc467171d 0xb0c5f4465f83aa) (w 0x1df65e388408cd3 0x1934217847902b5 0x1c2c4b189251326 0x17c38444798e22)) (q (w 0x1c2648c89810706 0x1aa385cceb121d 0x22435947999492 0x3dc658408983a6) (w 0xd241a8855a8f4b 0x6e40d7851e8693 0xf462c783d08373 0x229e614835f1561))) (q (q (w 0x2d5a1d7c2bd075d 0x181a4b5c2c11426 0x267650985ef1296 0x2d0a50bc5011871) (w 0x13043b64a5987ce 0x26365fd898c8edb 0x279a535c54119e1 0x13e44304a998ca2)) (q (w 0x301c4254aa790c6 0x2cb60ea89269563 0x252e4a5898b0581 0x77a5a0c70f06e9) (w 0x2ac25241df8d52 0x161c5d4899a8157 0x1341678a00894b 0xbcc1ee83d3113e)))) (q (q (q (w 0x13e426883750692 0x258c1908581153e 0x24b43a7864d0eca 0x10e0e38042859f) (w 0xd264188c590581 0xf4e1eb81230901 0x2022268c7770b61 0x172c44a46a99322)) (q (w 0x143c28488a51196 0x1fc3f345cb9a52 0x243c63847778f8a 0x1aaa404cd29125a) (w 0xcbc4eb46ab8bda 0x22560148a0c9063 0x15a23c1c78310b5 0x33ba465c33d00ca))) (q (q (w 0x19403349918ca2 0x254563833100de 0xb0c03d83a880df 0x266e64785668663) (w 0x24ec493845d1999 0x1acc0c74a0183aa 0x19740bd86eb08ba 0x33045008219043a)) (q (w 0x33fc30246eb83aa 0x1fac48f87e69403 0xc0c47489aa923f 0xb042ac8af90582) (w 0x261c59e871b1396 0xc0e29e8c37114e 0x15660b58c7916e5 0x11c238dc8150581)))))) (q (q (q (q (q (w 0x23a64c3833d15c6 0x33741978b4d03c5 0xfd42aa49ab8746 0x272e2f6888d0bba) (w 0x1222506c9a90291 0x1eb438d49cb9396 0x323421c471b85c6 0xa5414c800e8f5b)) (q (w 0xb0418d8438953f 0x1494272431b930e 0x37c2204ae38872 0x176e2ed85df0a4a) (w 0x176e2ed860115c5 0x2b8e6758c4b1a51 0x26d610f89b50601 0x1f60cb807d0425))) (q (q (w 0x1ff257cc0351aed 0x1ff632687d90eca 0x2b32590cb2109e1 0x120259ec495186a) (w 0x1d3c08e89d1019a 0x27041b84b43925a 0x124c2478319092a 0x1ce4619848a9383)) (q (w 0x55c59286890632 0x2aca4e0c9c10232 0x144c60e4b258632 0x2d462218b8e969b) (w 0x56a315c62b0b99 0xf542e84b578246 0x1dac32a866f047e 0x16942c287270ed2)))) (q (q (q (w 0x12c00d81f1036e 0x2f6c1098a9b05ee 0x193448986a11342 0xe741a6892f03ae) (w 0xae41de423f89f2 0x105c20685de87ab 0x2045ba8b5e8b0b 0x14045fd8adc8b4b)) (q (w 0x1374211847c8e4f 0x23c166837288fb 0x111426e847b1546 0x1ffa3b4c44709c2) (w 0x11f23b5c4970932 0x2bf43b4842f0192 0xe24271447d8596 0x261c23844998932))) (q (q (w 0x1da6567801488e3 0x81a4a6c4b51299 0x9043754aa383aa 0x26843b282430472) (w 0x1bae350864d1546 0x29123b2c9390029 0x2b3e121896f16b2 0x2063d880811079)) (q (w 0x2d6642686531085 0x2d9645686531145 0x1ef407e807f0fc1 0x26c23f0c84316d6) (w 0x743bd8d0f0ca6 0x38c073848e9363 0xe6c2548931049e 0x194c4c84931926a))))) (q (q (q (q (w 0x22e446389069323 0x237a463c8db1322 0x22e4463864f0b46 0x217c1114b679322) (w 0x193c48388648447 0x75442f82231aa6 0x19446a9422396ce 0x2d9c0ea89b110b6)) (q (w 0x194440d42238446 0x194446c464f993e 0x19443de485f916e 0x264445c49b18f92) (w 0x249c47b8ce69323 0x210c328885091ef 0x2dce53d88f696cf 0x28345b380fd0f71))) (q (q (w 0x664358896d04ea 0x11d442f8b67124e 0x85411b864f04ca 0x88c3bd8229045e) (w 0x2c9c28b8b5a88eb 0x11d6117822908ea 0x36420c80d30289 0xe2c689824f01c6)) (q (w 0xe2c4f48ce513d2 0x208c12840d388ea 0x11d4069863d04ca 0x2d2c16040d3854a) (w 0x2b1420c8c81103e 0x38c07380d913be 0x34c131855504a2 0x99614e80d281b3)))) (q (q (q (w 0x266462182010c9d 0x1fc3a189b10466 0x1dec100c7b90122 0x106606c80d304c6) (w 0x11d642d865110d1 0xa6442f85410c9d 0x2d9c23a869d0332 0xa3411b841904ca)) (q (w 0x3644c880d304c6 0x140c16b8c7884cb 0x94407385ed111a 0x98c1c5829b0aaa) (w 0x34e06980d904ca 0x14f40de8ca909fd 0x19b467e828a81b3 0x39e32389a10d9e))) (q (q (w 0x1d9c5ed89f70ab9 0x11d412180e70eaa 0x88c323801509f2 0x2d9c0cc87b91322) (w 0x52449c879281cf 0x1fc3a18cc506e2 0x165c4d883871426 0x2ebc2f8864f0456)) (q (w 0x34c4d985dd1582 0x94628c85030f72 0x84c115807f1361 0x1c442f889a10c9e) (w 0x9442ee8ac1175e 0x6643dc80d30446 0x39c28c850316ce 0x17c4594801481cf)))))))) (q (q (q (q (q (q (q (w 0x11d4075826b0bc6 0x85411782290c9e 0x2644069822301ce 0x229c17a40e796ce) (w 0x6f406c8a6b0972 0xa5432742638a7a 0x39a0fdc1fb045e 0x996131885f052a)) (q (w 0x16f400a853117b5 0x1ac452681fb04a2 0x80410986b50e1e 0x217c0cc80e704ca) (w 0x88c5b3899104c6 0x170c60f8b2681cf 0xa9407383b9158a 0x6f4461890683f7))) (q (q (w 0x39c1dc85c309fe 0x8040cc80508403 0x29a441e425183f6 0x210418c83210586) (w 0x2ac436185610a46 0x191c423884b1092 0x227c62e42638772 0x29bc2dd4265910a)) (q (w 0x1dfa16bc18d158a 0xb5c40d8bc10c4e 0x23dc2ae85310ade 0x1d841dc864709f2) (w 0x231c100820d0d5e 0x1ac43b08a4d04c6 0x6f4128820d0d5e 0x16841dc85c309fe)))) (q (q (q (w 0x39c10a8229045e 0x52073c22303f6 0x1dec07341fb8bc2 0x8062988b9c81cf) (w 0x216a117cbd91179 0xa12128c8650ca6 0x17240fd426385f6 0x327a16bc3cb09ee)) (q (w 0xfa21dcc8c90ca6 0x194c3bb4297852e 0xfa62a3807f0f7a 0x1066113822d0771) (w 0x13e43bf85e316e5 0x22dc32988d488eb 0x145e501852a8973 0x2b4c53e84b516c9))) (q (q (w 0x1abc2a289790772 0xfa425c820f0a2e 0x88c10a841908ea 0x90c27f8547052e) (w 0xa940738251002a 0x115c5258148852f 0x1d8c30189930886 0x1034160855d0a86)) (q (w 0x13dc281856f0796 0x17b44aa84890d56 0x151c14b89b7180a 0x39c06982230c8e) (w 0x2642069c5a3135a 0x264425f80d3166a 0x168c5ac40d381a6 0x34e14e80d301ce))))) (q (q (q (q (w 0x256a111c5f51a05 0x61e0c681870316 0x29cc2798ac514e1 0x61c0c5c4670c16) (w 0x34e07380d30716 0x331461582151575 0x26844b189130422 0x39e0cc87230e3e)) (q (w 0x14120c3c9670315 0x15a42b3835703c2 0x18ec15281c519b6 0xe2c2fc89af0c6e) (w 0x105c06989d3030e 0x2ce428242978c0e 0xd5c45a85650c9e 0x2e3c2a482c10b12))) (q (q (w 0x105c14b877b16f6 0x181c06989d3030e 0x2ce42828c52852f 0x2b5428243e98312) (w 0x7dc4f68bb706aa 0x193c11485bf054a 0x181c4e9818707d2 0x2e3c5bd80d30ef6)) (q (w 0x193c53082c083ef 0x15240fb858b0b12 0x274c0c3877b16f6 0x71415241f781a6) (w 0x34c2c786390772 0x17e45d581870716 0x181c14b81f70716 0x18fa0e2c1870c16)))) (q (q (q (w 0x315c2c68601053a 0x61c1c580d313a6 0x90c2678b6483ef 0x7dc35f80150e3a) (w 0x9442218c5309ee 0x5245ac854701fa 0x274c62b858d08b6 0x7de0c3838b01a6)) (q (w 0xa6c32185b50549 0xe2c62b858d03ee 0x11a406989d3030e 0x39c21641f7838a) (w 0xd840a540e78596 0x14f4302826904ce 0x94606985890db6 0x30a4128873d0835))) (q (q (w 0x217c29e86db0b66 0xebc3a1809101ce 0x2d9c62b80fd0b12 0x5240fb877b0f72) (w 0x714221846908b6 0x34e06989d3030e 0x52073ca611899 0x8cc62141c592aa)) (q (w 0x9460488b5683ef 0x20a069c0d30039 0x1e542e34083872a 0x18544848797098a) (w 0x367c2ac426781a6 0x24406a41ff83fe 0x34c26840d581a6 0xc3c314811284d3)))))) (q (q (q (q (q (w 0xa5e0c2868101d6 0x11e432680fd1385 0x34c1658cc512c6 0x59c0b186c88537) (w 0x2de41b8438b82ca 0xee60488be9072b 0x34c1c9890516bd 0xcec61d88328833)) (q (w 0x5d60ba87fa8837 0x25bc121820b128d 0x89c5cc447581a6 0x12e6280855088f3) (w 0x1fac27b8c53058d 0x18142f185f90b9a 0x13442d785310ade 0x24a43c087e70ce6))) (q (q (w 0x44a25fc0d30506 0x52407584cf88b6 0xa12268c0f101fa 0x82c3ae865d02e6) (w 0x1fb466b81af0332 0x134423a827104ea 0x21ac44187f91116 0x2ba425f80910116)) (q (w 0x90c12a818d19ca 0x34545bb87730d26 0x1a84336892912da 0x85411980d30506) (w 0x182a0b9c01508f2 0x5cc5cc418d9766 0xfc61f8801482e7 0x52126c24d0029)))) (q (q (q (w 0x177400a44798be2 0x13462ef8014897f 0x13fa280c5010029 0x174c00a44ff8b86) (w 0xff62e183fc8a2f 0x139a275c0d309d5 0x17b400a44e781a6 0xf9e1f380148a57)) (q (w 0xfea1f5c3eb0029 0xfdc00a43fb8b86 0xfd61fa801487ef 0x16aa2a0c0d30b5d) (w 0x34c317454781a6 0x159606986348ac3 0x18c22c6c0d30b59 0x34c274458f81a6))) (q (q (w 0x138e06984e289d3 0x94a2d1c0d30c65 0x17bc00a42538b86 0x16b606985b08b57) (w 0x522d7c0d30fb1 0x170c28245b19492 0x16d606988248a0b 0x242a2e3ca8d0029)) (q (w 0x26e400a45c981a6 0x177606987908ba7 0x522efc5c31795 0x34c48445e191fe) (w 0x107620e80148bdb 0x24a22f7c0d30d41 0x34c49745f181a6 0x17e6069892c8beb))))) (q (q (q (q (w 0x52313c0d30c99 0x12b400a46299582 0x18be06989d0895b 0x30b2318cbe30029) (w 0x239c00a46338b86 0x13d627a80148c6b 0x2afa31bc5c316f9 0x67400a46398b86)) (q (w 0x15ce2e18572833b 0x5231dca6d0029 0x20b400a463d928a 0x191e069890e8c7f) (w 0x52326cacb0029 0x170c60f464f968a 0x194e56e80148ca3 0x1de234ec0d31229))) (q (q (w 0x34c5cd46a181a6 0x1abe4db80148d57 0x19aa358cc7d0029 0x301400a466b81a6) (w 0x1afe2e187328d6b 0x52364c0d313cd 0x29fc00a46db8f0a 0x1c8e06987968e3b)) (q (w 0x520b7c16f0029 0x170c39247339956 0x76e06981da8e4b 0x52244c4890029) (w 0x1b8c00a4743935e 0x34c34380148dc7 0xbae17580148d0f 0x81a376c6ed0029)))) (q (q (q (w 0x1e1c00a420781a6 0x185e06986168eab 0x267a3aec0d31535 0x34c26c476381a6) (w 0x1d9e0698aae89b3 0x215a1d9c0d30765 0x243400a477981a6 0x1e160698a388eff)) (q (w 0x1a3c3c5c310f1 0x170c4a040078b86 0x1e4e2e18d848f23 0x2ff23cbcc390029) (w 0x1ac00a47b981a6 0x1ace06986b280d7 0x52272c4e50029 0x358c00a43438686))) (q (q (w 0x208e6c780148fb3 0x35c2262c0d30989 0x170c5a3482581a6 0x20ce0698bea905b) (w 0x5242bc0d3134d 0x34c469485f99d2 0x2236446801490f3 0x31ea44fcb390029)) (q (w 0x34c4b748a78b86 0x230e5f28014916b 0x52463c0d31645 0x34c1ce48c99952) (w 0x12162428014873b 0x2dda232c0d308c9 0x34c15948d381a6 0x171606985c48567))))))) (q (q (q (q (q (q (w 0x2baa39dc0d30e75 0x34c3e348e781a6 0x19ee2e1867a8f8f 0x219a333c0d30ccd) (w 0x170c1e648678b86 0x23de2e18d28879b 0x29123a3c0d30e8d 0x145400a48ff81a6)) (q (w 0x19c62e186708a2b 0x52482c0d31265 0x170c589490995b6 0x24360698a9c9217) (w 0x5237ac0d30de9 0x109c00a47a38f46 0x1e663cc8014884f 0x520fcc1f90029))) (q (q (w 0x154400a46258c4a 0x213e2e1884e8aa3 0x6c241fc0d3107d 0x34c17041b181a6) (w 0x170c069870a85c3 0x6962e181a48e17 0x52487c0d31481 0x267400a49159812)) (q (w 0x22606980889253 0x52496c9cb0029 0x34c32f476d8eda 0x24be50b80148cbf) (w 0xb3a1a4c3490029 0xc6c00a42cf81a6 0x23a647480148637 0x522e5c5c30b95)))) (q (q (q (w 0x2a1c00a49339606 0x250652c80149273 0x2b8a181c3030029 0x170c40449458b86) (w 0x176c00a480981a6 0x1ff606987fc8bb7 0x2d0a4a3c0d31381 0x34c11f495581a6)) (q (w 0x16162c28014847f 0x1262393c7270029 0x11c400a449981a6 0x256e0698aa288e3) (w 0x2b3a375c0d30dd5 0xa7c00a40d381a6 0x88e1118014853f 0x520ffc1ff0029))) (q (q (w 0x170c0b940158972 0x2ae0558cf682e7 0x12e631384f9199d 0x22ac49f8a970c4d) (w 0x1a7443045c38586 0x24442a0469d90c6 0x2dfa49fc7e70fba 0x259e3f187e513b2)) (q (w 0x35e06b812f028d 0x20e2097c07b13f9 0x25be431886119ce 0x21324c8c243107d) (w 0xddc41e499d86ee 0xccc2588636933f 0x14415244b1857a 0x12ec4c985f0934f))))) (q (q (q (q (w 0x26c60258a32935f 0x119c42184430b69 0x3124d9c495034a 0xa5452883c9007a) (w 0x5744d387b1027e 0x1f4423388431366 0x21024d9c84711de 0x1afc31b88490536)) (q (w 0x18c4425429b8292 0x33140bc88490baa 0x1dcc387849f06e6 0xa6c2f685f90bf6) (w 0x24841aa8069107a 0x21341c388ef06be 0x1d46458149018a 0x315c22d8461068e))) (q (q (w 0xa0c3e888470886 0xf40d5829d10a2 0x2102034c2a514a2 0xb041aa86f3098e) (w 0x4cc09c80ed018a 0x181c08b854f0bc6 0x214401e80690c16 0xa94146829d14a2)) (q (w 0xa744d34069908e 0x6ae423857c82f3 0x6ac14dc0eb0791 0x6ae05e80c300ea) (w 0x15f42eac1390549 0xd8605b8361108e 0x4c42bec2950791 0xa6c423811711de)))) (q (q (q (w 0x6ae0d583610176 0x210c0d580b300d1 0x2ae2059c84719ca 0x15f40a0429b897a) (w 0x2bc0344361818a 0x37414d884306c2 0x45c05988470fe6 0x1a60d5810f0052)) (q (w 0x4240a189b30f31 0x1b404a805f00b6 0x43c01480690016 0x312034c1ab022e) (w 0xf2403480b30baa 0x2942034c06901d6 0x1a64d38069007a 0x1f440ae8b351085))) (q (q (w 0x45a057c0690f62 0x1a41e180b3861e 0x2bc1ae884711de 0x241c05983c08357) (w 0x211c47780690356 0x1f42059c0af06ba 0x1ec40d5c84302ba 0x1a442380b314ea)) (q (w 0xeb40d540b3815e 0x1ec442380af0166 0x4f44d340af80d2 0x210c057846709de) (w 0x1a43d887d102ba 0x2be03d85ae80d3 0x62a059c9250bdd 0x207c59a418b908e)))))) (q (q (q (q (w 0xa7424441ab874e 0xd86255806a8537 0xe9e24d86130cd5 0x1d8a1d6c1190ef1) (w 0x1ce427443c180fe 0x12f62bf85648793 0x20e442081b10fa1 0x25f40ae80108afb)) (q (w 0x175614e89ac8aff 0x6440cc8c110fc5 0x18c42bb875c8c63 0x5e427f87cf03aa) (w 0x130426182c1053a 0x1f9425a861d0baa 0x18c614e86e28c3b 0x18762ea87d30c3a))) (q (q (w 0x2a441fe80db0625 0x1b3c0cc827501e2 0x90c47b82c10bde 0xb7c22c85de87fb) (w 0xff616083fd0fc6 0x329c0e5807d02bd 0x13ec3a4856d0d32 0x13dc2a987cb0faa)) (q (w 0x11f46a187d680fb 0x13dc18c807d0a32 0x215c1eb8bf908f6 0x12543e983fd0292) (w 0x26843ed87cb0fbe 0x1d3c390870f0bde 0x23dc2f887810bf2 0x5e430e86310f9e)))) (q (q (w 0x130c25a84c10baa 0x1450f81c080fb 0x11d623a873a87fb 0x19740c9821d0421) (w 0x83a23ec1510a6e 0x9f412e829303de 0x13ec65b85cc8983 0xa140ed81cd0bab)) (q (w 0x19843a486e50982 0x53c08d8199032e 0x11d42e48275023e 0x19b436789a10486) (w 0x186c2f887810bde 0x983 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,18943669410329915909079727572120764447),(1,14794586003383372562438),(3,8043748803866770071667),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(10,129208119894130),(14,46),(17,1026932875361157255),(22,8523368657784717566090),(25,972895731106570441),(26,8670996659618042208395),(33,128102769434758),(34,120960977133715),(36,3367548648892260790728930442054176270729756678),(40,1450038),(44,1085494517682487497),(50,114363102224523),(52,442401),(53,995415378846400626),(55,936862535705043083),(60,111611974123661),(62,1139532208269434910),(64,927820691699654671),(65,34155954825249060334985233),(68,36876037883342183842832395),(77,13825605775),(78,13577312604388663763017),(84,8855491120847081283680),(85,125359426855057),(86,76473450479740094760231119),(87,644081819071012886),(89,2351226),(95,127001244287006),(96,118757189099655),(105,544759810475719256670713864234),(106,4501361364196363853850),(107,990911777406550154),(108,1135039612953878709),(115,1085492869019041973),(129,14462634693044599930886),(134,8006823759735298310284),(148,222849156487367540645478612998),(151,113812741693455),(152,8117508748120295637137),(164,1753174),(170,1288047087694594070),(171,1288047087694594062),(172,1288047087694561294),(173,1288046537603203086),(176,80273610948643),(181,1026919682631073959),(182,94018043199622),(183,1049459124130234482),(184,124804368777350),(185,7600873807215386288143),(186,62265066808017147323080719),(188,2072630),(189,14905419600110310195234),(190,92918531571846),(191,95117554827398),(192,99515601338502),(195,225),(197,1843254),(198,1612407420767223846),(199,194621209362531),(206,8080646800015688802418),(207,846853145309220564801958363154),(208,10847144907794660253702),(209,1360215733547810830),(210,1007731),(211,11275657350),(212,15436406918),(213,15302664399),(216,409860003831472142),(217,14497226953),(220,1612345298024603689),(221,69823878784447326914224270),(222,1135039612953878754),(223,127008761233547),(224,127008761233542),(226,139102315233394),(231,2170465435547780508135207559380998),(235,3416435),(236,302092432677549112876117409814),(237,481918149437308975),(238,2973983),(239,14905446625006609326090),(240,1049465722072891596),(241,11544125578),(242,15704883371),(246,11585104777371481120794),(249,11437499272096353927190),(251,132506990534801),(252,8671010164918225109106),(253,124258908258418),(255,72846304054482937845186674),(256,132505043869801),(259,20771215838525594552040946039781605407),(273,1139542662825025650),(277,132505379643537),(279,1139543212715114672),(280,1085494517682217105),(287,11327998191319609669637327268873207728793018744866),(292,11289920813158069854226),(293,11289920815357093109778),(294,99517816004722),(295,12081062034),(296,86441553765684210439544854),(297,12013682803),(305,3501383070581053986107205716584766583720722438),(306,7342772080645354432000200985559082),(307,37783175028475312430604314),(308,549501283926147120),(312,11437499272096421175318),(316,1010267275124060900622499700743),(319,16980476123),(321,123),(331,118761283035280),(333,16980344946),(335,1139540460714762354),(343,12027736546106740891654),(345,1271282688770091462077457424766480533688680471),(346,14794739153262386675778),(349,1040445326866129038),(351,139102919499964),(355,1080992561818869790),(356,8634058129426230091926),(359,166076904880330251801161425498472678965262),(361,12027664488512367419398),(362,12027736546106405347334),(363,97863179329587),(368,8276094665860160089353458796740640),(370,1058466322848489614),(373,139103993389170),(374,1035941177348661382),(378,15571124428),(381,2028404386284037923462673126735878),(383,1080987069898670224),(384,12987016787981905428497),(385,1085494518219145330),(390,55497419007054343473973257905663180870),(392,1917051),(393,1026942224766779540),(395,69823436013043914066174088),(397,69823878766431828692238450),(401,8855419053355559501905),(402,1067467474789310662),(403,12175256455500821782538),(404,12175328513094859710474),(405,12175328519691929477130),(408,60149335686491133622616095),(416,11326751249810657181730),(417,8634067138824910782578),(418,1067481769178652810),(420,8671010171516301705330),(425,15200626076826045120544),(432,1013431426623324274),(437,1139543212648169648),(439,1504246261309063238),(440,1504246261309063182),(441,1504246261309030414),(442,1504245711217672206),(443,4501514514075243634720),(453,247723820377620494),(455,12322780866295170981919),(458,454633859402235799525011484646539853447182),(460,117269494288329120636485649),(461,15704932475),(462,549497984988561450),(464,1026944424327389391),(467,563003285842821152),(468,26297162157928485549760526),(470,698121168188039223),(471,8892389114799124504781),(473,549472143847800858),(474,1026944424327389329),(476,454633859402235799525011484633345714020370),(477,12987016787981637378080),(478,72846193315469501341966475),(480,36876037775249744934985745),(482,932325396946477086),(483,12987016787981905813536),(484,1855536378965262368),(486,981904029939548275),(488,1139539913509404845),(489,856691383666142408773032435743),(490,8892357582454437519499),(495,12470404365078758055954),(496,8412656634606004568200),(497,12470512453668838203410),(499,118211795902578),(500,1062978720112509109),(501,120410819158130),(503,16912441374),(504,120410953375858),(506,118211661160562),(507,120410684416114),(509,963886882650996851),(510,69823878815974173909287051),(511,8265082710607321956496),(521,1810645),(524,29319845682366284872990737),(525,8412701701392563765387),(526,139102651064434),(531,8670960626972531286130),(532,1540279456911474758),(533,1540279456911474710),(534,1540279456911376406),(535,1540278906820018198),(541,8412683686993852940435),(548,30226429398166602210934850),(552,1026944424662982860),(558,122406174417886809864421391),(559,8670996655769617359051),(562,486447589735653418),(566,127008761307337),(568,1026938926232305778),(570,302092128379910232181995421718),(572,16443154546),(573,12765696388745191374922),(574,27587103532848423576303947098332945965984338075658),(575,12765696388745191309338),(576,12765696388194831515674),(578,69823620530027545866322034),(580,139102986403954),(588,12986944727089064566861),(590,139103322202320),(594,76473450479738995382894798),(595,6774948801943641015287354764525582),(598,1139540462795399282),(600,9335110967620351402099),(603,132505983983792),(604,4501523527323087593514),(605,12618090910408166268950),(606,114852565098897936226943021),(607,134155586650226),(608,20605366575196534842970811419704156182),(610,549489738181656602),(611,563013731606028348),(612,100949106403997718168330257),(613,279803768724178316658479456278),(614,309514329630138465305336471574),(615,14429634708),(616,134154512908402),(617,27808651491856696255627278),(618,1080983764852793371),(619,26296202859679909463449614),(620,4501361364196363853846),(623,16174776465),(625,1585320401323098192),(626,1017932277471658098),(627,1585320401323098144),(628,1585320401323032608),(629,1585320401054597152),(630,125359426822289),(634,9335079442423161217138),(637,194620672491619),(638,194621209395299),(639,15705333875),(640,129208120270962),(641,15705358563),(642,15436898419),(643,130307833077937),(648,1026938926231871624),(649,1139543212648112304),(650,1139531116543623282),(651,134705409843314),(660,1085494518957547689),(661,16980549746),(667,117570471175457090184601610),(668,4612194984015663063088),(669,108816532138533191453835302),(672,1657386792527724592),(675,1657386792527921232),(678,972888030498160785),(680,129207784349810),(682,12685041810),(684,8892371100398333034664),(688,14020088513050675347548),(690,14020088513050138345532),(693,8670987648569556943002),(697,623994324019996184869802205299),(699,1540145),(701,896308694488260742),(702,119850391568398),(703,67705232996282978609143839),(704,12322906976431257542670),(705,16980312245),(706,121510330515570),(710,1657386792527921200),(711,14020088513050675347516),(712,138548129783824),(713,9335137989768072790221),(714,139104395952301),(715,132505379930285),(716,911200040096166714913829167134),(717,1080994218401956012),(718,856691383370994500845236084767),(719,1135039063399170220),(721,14020088513050675216444),(722,6775032974612055878588697816588305),(725,16443416690),(726,1657386792259289136),(727,549456748805799950),(728,986406529451376754),(729,8892375604000712237256),(730,549492487027884064),(731,10551929453568162258970),(732,1026944424528707788),(734,9298244509318241558704),(737,4746623651680872823704292449534038),(738,542264285352494175162378485782),(739,1017933926604423282),(740,549469944556175382),(741,1666451723256750181),(745,139104060407922),(746,549957788919316701138740612613394363940903),(747,16175128801),(748,1080987069696835665),(749,8597223188074167689330),(750,4501401918585793077279),(751,8043753311868605218931),(752,1058473471284658290),(756,1058459725644046478),(757,1675407238955171892),(758,3383418),(759,3539066),(760,3440762),(761,114363102445707),(762,3407994),(764,3506298),(765,4501514514075512143951),(766,125359426699409),(767,4125806662055217741960492344610865374659149858),(774,1080977166776803382),(776,563013732679901244),(779,517972787932512298),(786,139102986346610),(787,3473530),(788,124259109585010),(789,916113412504567888459300577330),(791,549456748805832726),(793,8523377665534265466995),(794,986407080079966322),(795,8117553798412569755763),(796,981902930294153331),(797,120960977100914),(798,1017933926738575474),(799,134156191023218),(803,549492486759383072),(804,309519165923712734181814820878),(805,8412701700842337722507),(806,76171182131349938308202610),(807,76472970792323388858908786),(808,1135041810500395123),(809,581901642342904170429692870770),(810,14351864145614343323654),(811,8671005666816961405067),(812,14499438098204019736582),(813,14647012050793696149510),(814,14315123789751604543522),(815,4501487472134567878682),(816,14942159955973048975366),(817,15089733908562725388294),(818,15089887040847405711394),(819,111230473644551594096066590),(820,12323321301549594304543),(821,549492487027818528),(822,3547451),(823,14647165200672710262850),(824,1103501769634365555),(825,1080977166776803358),(828,1085492868750647441),(829,119860928594035),(830,12765561280206010277919),(831,91282754871981364071415822),(832,14496997512),(833,3186967),(834,14496997526),(835,1032495794575179479632694444058),(836,3383583),(839,27808651527885493341773846),(840,3514655),(841,113253321924623),(844,3318049),(845,14499591230488700059682),(846,8634112117636982063142),(847,11585037196439035723823),(848,549502933931933778),(849,1135030266030170142),(852,1139531664017686696),(853,13577312602188029493265),(854,972895730300936330),(855,139103388975218),(856,986407080079450226),(857,4501469454986473979918),(858,139104060145778),(859,1761385),(863,138553968631923),(864,127008761233555),(865,132506453811419),(867,12618090910408166268998),(868,563017031416119388),(869,1058466322848465038),(871,3547447),(875,1053962164874338334),(876,1085481871016599694),(877,124258907996274),(878,13208332681418425950255),(881,139103523274866),(883,1035949424760234190),(884,80273610948709),(885,170161456479582186305375642384497956372511),(886,8892389116449331470450),(887,3187015),(888,8412683688093565460615),(889,1026941125121343642),(890,37782879903088132489469969),(891,15052993570294320398402),(892,3318091),(894,8892371099301103386824),(895,846849518089030855946956030024),(896,846776247694557301),(898,14942313105852063088706),(900,8523368657784785199302),(901,8633594193785437945888),(902,125359426822351),(903,3514703),(905,3187027),(908,111230473072524620821037086),(909,69823399137573463825432678),(910,9335115476168116600946),(912,3514711),(913,549472143847866394),(914,1135041810835865715),(915,4888642616122395485350566311870578),(916,8744783628215493673102),(917,80273610948638),(918,1035907082286850064),(919,1040450275608510671),(921,8412701704137785655410),(923,1035908187906162790),(925,549456198714441742),(926,1085492866602901675),(927,874050954341973183765798420560),(928,1058466873409683661),(929,16980312178),(931,28724658410),(934,1085494517279621265),(935,3514715),(936,94905178363249321801343002),(938,1058472919582457970),(940,1080944184179867760),(942,549465545972727846),(943,14161445043),(944,3416427),(945,4501469454986541129742),(946,1017933926738837618),(947,4501442453181932240922),(948,139103993348210),(949,117269494288334069109948482),(950,139102516641906),(951,116009685147786),(952,1053922586415644778),(954,7342856270845887706040300701597738),(955,1080943082922696719),(956,517946946456313882),(957,2072817),(958,119850391560219),(959,1139534965169643634),(960,3449203),(961,123159933050976),(962,409860003831472150),(963,1067473522573025395),(965,9298240005718076661856),(966,563003285842886688),(967,8412683685340961161351),(968,8255332382),(969,8670956116770867437683),(971,124255217016946),(973,16912441398),(974,14020088508102268911676),(975,1080990361922691111),(976,13208967753839286173766),(977,9335079420979664191602),(978,11437373171306787553299),(979,1135039612819210412),(982,9003051564293250801874),(983,1085481323206942862),(988,29319845682389375690997777),(995,37782510941182860168790047),(998,8486479672687237652682),(1004,990912328974811250),(1008,4868347824999631169779652177952799),(1012,12322933991431280402446),(1014,123615100291544634567647238),(1015,11437373169657520209951),(1017,80273610948662),(1019,80273610948666),(1021,927821796849270862),(1022,4219253741612034072489199617171478),(1023,14315123807345938333762),(1025,981864992377716826),(1027,8634058125027579117706),(1028,554663031952743786333545431062),(1029,132505983885488),(1031,563012083009585200),(1033,122407096840658888262115334),(1034,113813212414094),(1035,282270278373146871828672757766),(1037,1135006073687965820),(1039,125359426871496),(1041,571997215002210520882378014834),(1042,539804122121347718079146352662),(1043,98967590600758),(1044,119311441690678),(1045,14564294710),(1046,16174620787),(1047,13691691144),(1048,1058470171139219594),(1049,12986944727088460570656),(1050,1040455768401371274),(1051,981904030141407378),(1055,4501487471584208085018),(1063,8255332406),(1067,517964540790104090),(1071,68916815462319288170643570),(1075,9335038907277064642675),(1084,91282533493025986486591502),(1086,188030850195478),(1090,927840490828922958),(1094,139103389237362),(1096,6774919088359793276237139554197518),(1097,26296202859679909463449626),(1098,114363102060679),(1099,14020088509750865256508),(1100,108202661326189092844003375),(1102,12987070831177367224352),(1103,14496997490),(1104,3689605548510925881378),(1107,1135041810433212531),(1111,8486466158589753491595),(1114,4501523500381562552346),(1118,139104060244156),(1121,1058473471284396146),(1123,4501469473131100495894),(1124,15570739314),(1125,1062978718636040331),(1126,4612235521361185693788),(1128,1080917242319331386),(1129,27716902971),(1131,2028471242300489109506482273075206),(1134,2332724718724998253256490438705158),(1136,15704481859),(1138,8523422707028097401039),(1139,549487538889867286),(1140,596758131740139337309976879218),(1141,1035941169831927838),(1142,12322934001327489499206),(1143,125359158403281),(1144,113813011112078),(1145,11142342353119804121105),(1146,936862535235272838),(1147,14630740083),(1148,94017909022854),(1149,1085494518219399373),(1150,1008859099196284955),(1151,549502933931802674),(1152,15503917257),(1153,1035947767907999771),(1154,114852565098911132379734061),(1155,16175104225),(1156,124259109847154),(1157,8080637785666051260531),(1158,29319698112917294823981070),(1159,9298167939318281404446),(1160,1080943081916342302),(1161,3481959),(1162,1058466323384852594),(1163,1058466873409683663),(1164,972895730972352647),(1165,1026940026280878283),(1166,8412692695292820635790),(1167,9298239935891034996766),(1168,1026937277300465809),(1169,8412670174545636294795),(1170,3547423),(1171,11142297321521979711530),(1172,72846451628437176856469618),(1173,8523422700980246069390),(1174,1139534965304385650),(1175,1058472916428152946),(1176,139103926231163),(1177,14497259634),(1178,15705260155),(1179,10551947470165694996494),(1180,986407080079573106),(1181,11142315338119512449038),(1182,1360145914559447054),(1183,111230030850586753274085406),(1184,118211795402866),(1185,118211527385238),(1186,945869731537051763),(1187,542281209391555010140188172302),(1188,9298240006266356580493),(1189,8670996655769617293516),(1190,139102919016588),(1191,499761),(1192,125359426855066),(1193,1900759),(1194,4501415422235299274771),(1195,138553498493024),(1196,12684591162),(1197,20771357899574858552920570202153041951),(1198,134156593594569),(1199,12684591134),(1200,3514721),(1201,3481935),(1202,8296332496021207130562548075782162),(1203,896339319089083022074815307806),(1204,132506252411081),(1205,8892357580805170102448),(1206,3449143),(1207,108207494967626950399967279),(1208,15101288664),(1209,85221144477754),(1210,3383643),(1211,16913219707),(1212,3416379),(1213,1134987379708313724),(1214,1008886590141939808),(1215,139103523578063),(1216,1040449725382910154),(1217,846853145309220565352855535686),(1218,1139531116141191322),(1219,125358889951436),(1220,936862535235281035),(1221,1058466323519627465),(1222,72846451628441024945823924),(1223,284752808613717738307371589654),(1224,36876480731300742438445082),(1225,3449175),(1226,1292581477406097430),(1227,3383639),(1228,132505044066449),(1229,9298240006267967348906),(1230,72540050619329283281567776),(1231,62264181224667477740797984),(1232,3547439),(1233,1139536064883155144),(1234,8707921672962785788108),(1235,1540150),(1236,1999063),(1237,1085496716705767562),(1239,4501523517975963557910),(1240,856691383666142408769810849803),(1242,279803768724034196522601160718),(1245,10551893420373096783894),(1246,8671005660219488985293),(1247,3383631),(1250,2842967),(1251,968388282987126926),(1252,1026919682631098536),(1254,10551947470165694996502),(1255,8486488679886492393677),(1258,262466865186225991416331493382),(1259,129207784521866),(1260,1053905541636317214),(1261,990911777406615698),(1262,5387070839946763231283),(1264,1504253408134668358),(1265,72846340956976084891861126),(1266,454634856505781752285016908601761049657410),(1268,229),(1269,119860592492571),(1270,129206173802669),(1271,1135039063399211180),(1272,1080987070167130256),(1273,1040445877024596103),(1274,792727552393306248),(1276,8080646800016091431062),(1277,1035947767102824487),(1279,1135037413930401964),(1280,1139544861647331517),(1282,1040455773166624934),(1283,11142315338119445266446),(1284,11585118260682304167978),(1285,756687210703618182),(1287,98968060395691),(1288,120960977551507),(1289,1085492868750647503),(1290,129207784038539),(1292,1139543212648317098),(1293,1612398074918617126),(1294,8412701699742960402574),(1296,1139544862318485724),(1297,1040455773166624902),(1298,111830139837875022511693879),(1299,9335079442422691348680),(1300,7969930299079226622057),(1301,9298140877039728304144),(1302,2089335797133173826439968242941962),(1303,1080943079298834479),(1304,1135026959375114270),(1306,1085481323139809415),(1307,139102986403949),(1309,111829918476942290041921591),(1310,1085496717980852429),(1311,1085481323207401670),(1313,282270278373169389826809610246),(1315,14429855913),(1317,12617969311018801094687),(1318,3449191),(1319,10588980587497104424986),(1320,12684951606),(1321,626470506330030860124707995828),(1322,118211594543305),(1323,12987070831177098764368),(1325,1053941280395296874),(1326,1026942225236975816),(1327,15571026037),(1328,14497259701),(1329,1769577),(1330,14496964777),(1331,123314123386405015691821122),(1333,76171219020334487643259057),(1335,1085492869623087313),(1337,15101264077),(1339,125359426830543),(1340,125359426863311),(1341,1998953),(1344,132506990739601),(1345,233104854622267),(1346,3023201),(1348,1139539913039519898),(1349,4612194984015730008106),(1351,1058466322915647686),(1353,79168461332495),(1354,120410617782426),(1356,4612235521360850067548),(1359,125357010518163),(1360,563003285842837578),(1362,127007620407462),(1363,1053968764360220730),(1364,247607957310063223079140941863),(1365,932325396946477110),(1366,132506990739625),(1368,1053968764360220726),(1369,12765709902292852490266),(1370,2028466291749516060052333485178886),(1371,129207382007947),(1374,1072128614883190179116829851662),(1377,1040449725517127830),(1379,114363102093451),(1380,262466865186225991416331452422),(1382,12322934001327489499150),(1384,1139543212648317117),(1385,94904624852840169098043423),(1387,13577312604388730871887),(1388,14630739998),(1391,14429610120),(1392,10551929453568162258958),(1394,86446239531406310368337942),(1395,82473305383047),(1396,1008919572671488015),(1398,9298140911124588765262),(1399,1999061),(1400,100949475365906288218857546),(1401,8634058125577939419334),(1402,11437499272096421175334),(1403,1080977167783157775),(1404,1058471271926030543),(1405,86446239810629487265308694),(1406,12618036865563303231567),(1407,118761685926023),(1408,114363102478471),(1410,8412692696942356586638),(1411,981902372550991895),(1412,1950088878576943126),(1413,1900633),(1414,860249),(1415,8486475169637500305608),(1416,13060772240176380764199),(1418,13651563459142507708466),(1419,8597218685024632193230),(1420,9335151511563212128460),(1421,15101263965),(1422,8486466158589753508040),(1423,32040297801453765893636102),(1424,132506252345520),(1426,12766061198457352970266),(1427,1999073),(1429,1896072624640639046),(1430,91277847448039477437923375),(1431,1026941125456887947),(1432,1612398074985766950),(1433,958553),(1435,15503917225),(1437,8296213655892576140887563882840074),(1438,827010140613364059372920627214),(1439,990876590350131339),(1440,1932087675817869326),(1444,13356465095208189386826),(1446,9335137998015148032176),(1447,12507189738243388162054),(1448,16175128665),(1449,1139531663614886033),(1450,5838848023),(1451,10551947470165627813902),(1454,12684951582),(1455,10551893412126692392977),(1456,8523382168583667310797),(1457,1040450275608436886),(1460,14631002247),(1461,1035951066040360999),(1462,9298240006267967611082),(1463,1049453076279795854),(1464,9298244509316563935374),(1466,100953275899579284265820174),(1469,16175005865),(1471,13355929156955920621615),(1472,282280555275775397087943393298),(1473,1085481321260785806),(1474,1049465171377447046),(1475,1035947225669755014),(1476,35365286459720864111280180),(1477,129207784546474),(1478,119856432111632),(1479,16175128792),(1481,16980312277),(1482,2068998919981883390543564107759622),(1484,113259361722383),(1486,132506722099345),(1487,262473514573395310948597170186),(1490,1139543212648267957),(1491,14462706768234112671750),(1495,1135039612953428137),(1496,10551749296938616569873),(1497,1612416766616059942),(1498,128657693171867),(1500,139103523545288),(1503,13651612998738408783922),(1504,98967590600762),(1505,16376275145),(1506,128107601535126),(1511,1103511116020621519),(1512,120410818691212),(1513,98967590600734),(1514,132506722107537),(1515,132506990485703),(1517,13208386729564038815782),(1518,1058459725174284427),(1519,8670996655768945770638),(1520,1080994214576455824),(1523,1085492869019099340),(1524,12322785372643577421855),(1526,1008910231923916896),(1529,972888030498160775),(1530,986401578494771278),(1531,10215804678950112822160357106960881687566608594767936228811613710127325256),(1532,111829881506892948957519927),(1533,1085496717980950733),(1535,125357010518155),(1537,224308023312483),(1543,1058460275534078091),(1544,127008761258150),(1545,16175005897),(1546,1040450275608019079),(1548,1139543212648243401),(1553,132503232192542),(1555,16980541660),(1556,132506990731440),(1557,108202698242195238399959087),(1559,9298244509318174605513),(1560,118761684885527),(1562,120960977158219),(1565,125359158419656),(1566,1932092074401251350),(1567,1630370142498668579),(1568,10551893420373029634070),(1569,1085497266461343889),(1570,132506990542993),(1571,127558852821160),(1572,1139544862318362829),(1573,1058466323049865370),(1575,14497259670),(1576,76473229087281614337671356),(1577,129758144512172),(1578,1745046),(1579,15302598860),(1581,130306826453197),(1582,981883686357368922),(1583,129208119345182),(1585,111834530685453043344760882),(1586,139103993299117),(1587,2072752),(1589,118758598426769),(1590,16980344941),(1591,9298240006262598221958),(1593,15101263953),(1596,124806650757288),(1600,1712329),(1601,7674777890850203615367),(1602,9298240006267967250602),(1603,1080943078694838302),(1605,1085480221950484616),(1608,1080987065535692849),(1609,1035941169227751463),(1611,15704481907),(1612,9298212975316300472413),(1613,132506655146152),(1614,128646484713515),(1615,1008905284121591904),(1616,1035926881885814886),(1618,13356510174086020554794),(1619,122407096840672632358789126),(1623,11437373169657520111647),(1628,118208976838794),(1632,109412398870107956040917039),(1635,1139543212648169617),(1636,122408351372412926619615298),(1637,123315045737123898500644930),(1640,106390084321065885076029457),(1641,1058466322915647623),(1642,12470512453119216607250),(1643,117570471193471488694116358),(1645,1026919682966642856),(1646,1085496716705767594),(1647,1085496717511073962),(1650,15302664337),(1651,108203104088588605979025455),(1658,11585073225236054728730),(1660,1139543212648317100),(1661,13356465085861937504303),(1662,6288294709540321106910483858055195),(1664,15704481822),(1667,15704498299),(1668,648571676547883039),(1669,16913350779),(1672,10552672585443788980238),(1673,131953543487632),(1674,113253590360079),(1675,623994319296972082435108093966),(1676,8855364976073895190575),(1677,128657893843040),(1682,927820694585720865),(1683,309514329630138465305269288977),(1685,14630740022),(1687,648550235332927503),(1688,98967925956720),(1689,747788327321254800621033611302),(1691,10847144912193310744582),(1692,98968060395688),(1693,1417361),(1695,119859452379226),(1700,76171182131337843545833642),(1701,1135026961186545691),(1705,1135035757279698987),(1706,1040450275608486038),(1709,125356138102923),(1711,8670987639219748421766),(1714,15975362285431414972430),(1716,12617851025),(1717,100949475365906288218857486),(1718,1058466873409659027),(1721,981864992377716859),(1722,10067533960),(1724,936859233143603340),(1725,1666398940054568995),(1726,8892357580805170086086),(1732,125358554357964),(1736,109412398910643651826237482),(1744,8892389103801726271518)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2255201 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x98457a8b110b99 0x198423e874904ba 0x1de445a81cd03a6 0x3e4079814d107e) (w 0x268436787810982 0x90c30d85ef0be2 0x13064ca8158829b 0x1d943cb80df0e65)) (q (w 0x62c421461d8c7a 0x1d96423861c8c63 0x1104174845f0a05 0x1f643b283f1108e) (w 0x1fca22fc1070d62 0x123c031845f0c76 0x30ec22fc3f10fb2 0x1fca3cbc457108e))) (q (q (w 0x24e435880dd122a 0x4140b847998f2e 0x1e642d8833f0eca 0x1ac63cb86b11272) (w 0x1d9428182df1875 0x117c42387970c6a 0xa0c313445f8d62 0x1c3c4f089e48c6b)) (q (w 0x111c14185f90cd6 0x1fc442282b3088a 0x52423580691076 0xace1c8883908be) (w 0xcac1a387690c99 0x259418c804b0e0e 0x20ec3f888ed06e6 0xe442d0855308d6)))) (q (q (q (w 0x258c31a46b18a02 0x154c15988490d62 0x211c3938b8e8567 0x1e82358c36908be) (w 0x118448485ab09ee 0x11862f88a4d07d6 0xe1c1db808106e5 0x147429885bb06d2)) (q (w 0xede5fd858909ee 0xb042a4884705e9 0x1c3c5268461076e 0x211c3cd85f90be2) (w 0xacc42686b11092 0xede22f814901ea 0x1c742958c1912b9 0xacc42683b70b0e))) (q (q (w 0x117c0a480f5108e 0xddc31842b38c62 0x213417580690f36 0x5241658849084a) (w 0x1b6a1dbc2b308be 0x14fc16083eb0d82 0x14042f083b717f6 0xacc16182cb1092)) (q (w 0xace22f8149108e 0x211c5978a110fe5 0x12cc15b83b79602 0xe8c1db4461865a) (w 0xede15b84b3065a 0x1f3418c8c9d0c2d 0x252c42588491052 0x6f228ec847076e))))) (q (q (q (q (w 0x16ee27f884d0c46 0x16ec28e83870e15 0x1a442683b71296 0x119c4218443108e) (w 0x14761eb86fe876f 0x12542c985bb10a1 0x213432383870b6a 0x119c421806906ee)) (q (w 0x9842f545938886 0x91c09285cf0e46 0x19540428936848f 0x1e2434182470202) (w 0x7c17987050ffe 0x26bc1eb86c7092e 0x1e044c986470b6a 0x7e2fc86910be2))) (q (q (w 0xc6430b85931091 0x18dc41e884b193a 0x7c42088670962 0x211422181491072) (w 0x210c034883b0fe2 0x6941a382bd08ce 0x20ac42884c3103a 0x11844cf401f88b6)) (q (w 0x7c3c688411056 0x110c0348647070e 0x4062338843034a 0x13dc5fd85bb1561) (w 0x210c3c688411056 0x1a4221801f08ce 0x2122123c101109a 0x293442585bb17ee)))) (q (q (q (w 0x17d43b085f10f02 0x1c54664875b048e 0xedc41e838d056a 0x1e34420881d0202) (w 0x16d424f88450c8e 0x210c0d280690886 0x20ac1a3801f08ce 0x16241b342479076)) (q (w 0x1ec403a82470666 0x21341db883d0726 0x210424a83870202 0x110c3c685b50c8e) (w 0x20ac233884300d2 0x7e00f881d034a 0x406095812d0fe5 0x1a441e899d1085))) (q (q (w 0xede3c085f0848f 0x23fa01cc039021d 0x18b447f446187ae 0xf5c307877910ae) (w 0x23dc4d744c38486 0x16ee2b884b88b27 0xf022e7c9630c4d 0x248c6be43c1843e)) (q (w 0xdfa1eac9e907aa 0x16b22f5c0951242 0x48c527460f8a62 0x12ac53c4617939a) (w 0x185c42d462d93d2 0x27a42f546179146 0x1a0e61e85f88bd7 0x1ec43e08ce70f85)))))) (q (q (q (q (q (w 0xfec20880228d63 0x4240188029102a 0x3622011c9e901c2 0x225440a802307d6) (w 0x38408480290062 0x20dc303402393d2 0x38401183f9081e 0xc64f48be68047)) (q (w 0xc6455087a312f5 0x200c0be817f0302 0x1bc44c4837d12fa 0x10dc07083cb1242) (w 0xfee4f4802307ce 0xb02360c15d0f75 0x15a428b835f1786 0x23d447c833d142a))) (q (q (w 0x10dc4f483e70132 0x1bfe011810707f6 0x200c2bf87850fed 0x1bfc1c2833d0e56) (w 0x10dc07080f1020e 0x216a1fdc3fb0046 0x1d42347c4e90d1e 0x210c30b885b08e6)) (q (w 0x33d4434461791ee 0x185c24d88511a96 0x1ce44ed828d0d1e 0x1a2c344838712f2) (w 0x741e58ae511ea 0x185e2ef840d0822 0x200c19e80af0709 0xe9a30bc8f70c2e)))) (q (q (q (w 0x1cac19e837d070e 0x185c3ee87db0fd6 0xe1402d8b3e8c2f 0x15fc395468f867a) (w 0x23d2347c68f0dff 0x1a3c30b8a2113e2 0x38433880f1020e 0xfec2ef840d0822)) (q (w 0x185e0118433086e 0xe0c3fb807b09a5 0x31bc2b683b10632 0x200c4bd849b02e2) (w 0x41c65c872b12fa 0x103430b8c2701e2 0x19c421984370bbe 0x2f74070802307f6))) (q (q (w 0xfee01184370c2e 0x27ba269cc87127d 0x2a940d38183096a 0x192c28284910ad2) (w 0xce401a805b00ba 0x177e4f48a8f0d96 0x177c0b681710ad9 0x1b2c19c80291afa)) (q (w 0x3841fd83f107ca 0xfee4f48023086e 0x1cdc27c89dd0ba1 0xf2c01487710fe6) (w 0x422efcc9701c2 0x1fcc3ac87370782 0x4600e81070e56 0x17c43c085df0709))))) (q (q (q (q (w 0x13fc64b876f140a 0x8c21b83fb07e2 0x321c53182688c2f 0x325c3ee87e71222) (w 0x14c452f86a08d1f 0xf043e186b109f2 0x1ac664b85f1149a 0x22ec3bb815d02b1)) (q (w 0x1fc2d7470b8f8a 0x1c763e088b702ba 0x1ac40348a930b5d 0x1a44347870b0e3a) (w 0x17ac00e8a230bf2 0x3c46be8617000a 0xf9421b84330796 0x8c1f884ff192e))) (q (q (w 0x4230bc9e907f6 0x1dbc5028c9701c2 0xfec27f86170676 0x2ba008c02307e2) (w 0x284c44a83830afe 0x10dc07080f10022 0x185c19d8c9707ca 0x27a401183f107f6)) (q (w 0x1e042ef83828023 0x10dc00889210be2 0x1dbc50283e5192e 0xfec27f86170676) (w 0x464f4802307e2 0x178c1638b190fd5 0x1d8451a86a10ab6 0x1f8c2fa802913b2)))) (q (q (q (w 0x281400887e50e56 0xcb419d82c10ede 0x13fc30b83190906 0xf2c1f883e5192e) (w 0x27a41fd802301c2 0x11ec18c83848023 0x10dc1e5877f1462 0x1d3c28187db0fba)) (q (w 0xfec00889350bf2 0x321c3b140af8046 0x120e03d83c5003a 0x27642e882430fa5) (w 0xf2c24180af0ab7 0x1f8c2f8878101c2 0xfec00889350fa2 0x1e041e5855a815f))) (q (q (w 0x1caa241c9350be2 0xf9c1ea8a131232 0x3843f180af0906 0xfec01184370866) (w 0x2be4f487d10022 0x1dbc0168aa50e35 0x10dc21987090a32 0x14640d9871a805b)) (q (w 0x149c30441b387ce 0xd742e98d168907 0x120c55282c106be 0x745118c870a2e) (w 0xb400281b300f6 0x1f941f38a131242 0x10cc384838707f6 0x27a401180af086e))))))) (q (q (q (q (q (q (w 0x28140178a228367 0x8c05781b309fe 0x19c430340af87f6 0x8c008843301c2) (w 0x1b46bc8a5c8367 0x27a449080950bd6 0x238c6a988f286bf 0x120e3a188688867)) (q (w 0x3c42d7807b0705 0x2cc5724527926a 0x3c42938921003a 0x2bc1fd8011126a) (w 0x8c21b81b307ce 0x1bac3e4452793d2 0x1ed43df87ab0f86 0x192442d455b8f66))) (q (q (w 0x1fc219821f1172 0xa92219c55b02ba 0x141e14e86430a0e 0x17e434884330e15) (w 0x141c00e85ef1342 0x24d407883871242 0xf5405783fb0022 0x8c21b81b307ce)) (q (w 0x17cc4f4852700d2 0x1eea219c023086e 0x216a283c7b30cfa 0x1fc10f88b91276) (w 0x2684385850702ba 0x17e42f786910e9e 0x10cc24a835f003a 0x4449a83cb01e2)))) (q (q (q (w 0xf9c1ea80af07f6 0x149c01184370366 0xf56083857e86bf 0xf542d7807b100d) (w 0x24d421b80e101e2 0xd7c05783fb0022 0x10dc1c140af8046 0x6cc1f380af1242)) (q (w 0x1fda057c9e90046 0x1dc439b86b303aa 0x74057807b0052 0xfec008893501c2) (w 0x6cc1f3835f005a 0x4629380690046 0x27a4008870d0045 0xaf419683f88023))) (q (q (w 0xb639f84e88047 0x27a421a844f1239 0x27a452a841a815f 0xce00880328367) (w 0x1cea1afc0110871 0x170c4b789670246 0x16fc2e0856f0a62 0x26843b08879042a)) (q (w 0x17c42f785f5149a 0x1ec47b8505142a 0x337447443d586f2 0x1741ea84e50a06) (w 0x27a439781b3083e 0x22c45ab886887ab 0x1a443ca858f0fd6 0xfe64bb85f90bda))))) (q (q (q (q (w 0x21843e08d2711b1 0xfee3f188b71152 0x9d41218d0910b5 0x1c7457280690332) (w 0x17c44b685f90d22 0x6640f9441b91ee 0x106c3f187d10fa6 0x106e47b85f112da)) (q (w 0xe0450983b11266 0x6cc00e870d07aa 0x11d21eac9e90e5e 0x212445488610246) (w 0x632219c8f70fc6 0x1e143e8418d8332 0x63403488411072 0x23dc2f88a4d0866))) (q (q (w 0x1cbc161801d01e2 0x1408480110366 0x1ec2b783f8831b 0x214221ac0670ad2) (w 0x210c4208839099a 0x17c221bc7d100d2 0x27d41c383fb1656 0x14c40e3843500ca)) (q (w 0x27b4006828d0c16 0x178c14e8977052a 0x1964f4855509a2 0x352202bc0571291) (w 0x15c0328ac700c2 0x1964f682a3053a 0x6240a5824f0b09 0x15a439489ef01da)))) (q (q (q (w 0x15c02d8ac700c2 0xd74465443593d2 0x10d40a3847106c6 0x1cbc272850300ae) (w 0x314202bc9e90022 0x19402b8bb9083a 0x63427284f70a06 0x1cbc38680f107aa)) (q (w 0xb0c00881b30066 0x27a4002810906be 0x13940c684388067 0x1cbc019833d0a06) (w 0x116c00281090022 0x422019c0050212 0x182c02bc00508b6 0x2ffa0c6c1c700cb))) (q (q (w 0x10c30541b393d2 0x6340d9814100da 0x15c08b8057000a 0x106c3b1818a80db) (w 0x1ac47b86330866 0x26842f7418d9732 0x7427f83fd10f2 0x208c281433d93d2)) (q (w 0xcfc685833d0c7a 0xd5c160818d129a 0x26c0a38b9900ce 0x1c40fa8d3b003a) (w 0x1c64f482a5042a 0xa940388a650019 0x15c019810901e2 0x1403680ed01d6)))))) (q (q (q (q (q (w 0x2adc4bb407193d2 0x814479418d8736 0x153c0e4433d8f3e 0x6cc00281a9148e) (w 0x6a416f83168353 0x6a627782ff0366 0x2adc19a81e500cd 0x26841288d3280cf)) (q (w 0x321c5178d190d22 0x1d8c0cc85f90bde 0x19c21b8b3707f6 0x17640c681a90582) (w 0x7404d8b9909de 0x6cc14c829d01e2 0x15c019810913d2 0x155400280ed0216))) (q (q (w 0x1b40388139027a 0x326430888ac80cf 0x129c3c585a3098e 0x17b438783f90f2a) (w 0x15a44d487470bc6 0x1ec02f89ef0922 0x2ec06284ef031a 0x4e4033822d13ea)) (q (w 0xa642aa81b3027a 0x42c038828d053a 0x1408480f100da 0x68a02fc0570066) (w 0x745cc873b190e 0x182a033c5ef1342 0x6cc0998117038e 0x1a469585ae80db)))) (q (q (q (w 0x1d8c3f140718fa2 0xa9204dc2830e76 0xd9c0f0410b94ca 0x3b4277809b05fe) (w 0x1940218117026a 0xa945f0821500aa 0x46400e8b9900e2 0xcc03680630216)) (q (w 0x15c02f812d01e2 0x13b2032c9e9000a 0x1a04006407193d2 0x27a41528d3b0172) (w 0x5cc39d86668137 0x7410a85ed0ee6 0xd8c30585690a62 0x94c13584170582))) (q (q (w 0x276c5dc806b12ee 0x3405e80eb007e 0x1941528d3b0136 0x42c02a805b0232) (w 0x18c096806100da 0x424019805700be 0xce4f480f1000a 0x1a0202bc54b12a5)) (q (w 0x254c002804308b6 0x356c1198229001a 0x424019805713d2 0x41c0bf4033800a) (w 0x16e1198c8a80af 0x17e51e89e91319 0x18615e83330c6d 0x202c2b483e90e79))))) (q (q (q (q (w 0x18e4f4858906ae 0x1cf44e482990549 0x1964f4858907d2 0x328400481750ec5) (w 0x1b64f48827001e 0x74036829501ad 0x16fc2cb82150466 0xd6c19b832f06aa)) (q (w 0xa0c0328cdf0ad2 0x18c2c482bd16f6 0x27a41604063971e 0x1b64f4891a80cb) (w 0x261a04dc9e912fd 0x27a44d140b993d2 0x42e4f4843a81af 0x114209ac9e90741))) (q (q (w 0x27a4537413d93d2 0x5fe4f4891c82eb 0x32007c9e9001d 0x27a4004400d93d2) (w 0x6364f484f48013 0x30ea0d1c9e911dd 0x27a462b41a993d2 0x7264f4878e838f)) (q (w 0x28720f0c9e91255 0x27a432741e593d2 0x9464f48a268453 0x2c12160c9e90ca5) (w 0x27a41da42ff93d2 0xcbe4f48a12862f 0x1b8a1aac9e90e65 0x27a4376435b93d2)))) (q (q (q (w 0xd7e4f48ce486bb 0x35f21b3c9e90de5 0x27a441143a193d2 0xf564f4881e876b) (w 0x217a1f4c9e90cf1 0x27a41f043f993d2 0xfee4f4890687c3 0x336a1fec9e90b71)) (q (w 0x27a4189441d93d2 0x10ce4f489208627 0xd2056c9e90159 0x27a42fe403593d2) (w 0x10ee4f486f0886b 0x192a0b5c9e902d5 0x27a4472444f93d2 0x129e4f4895088a3))) (q (q (w 0xbd2266c9e90e51 0x27a43d142f593d2 0x13964f4896a89a3 0x16ca1dec9e90779) (w 0x27a459744ed93d2 0x6ee4f481ba89eb 0x24a21d7c9e9075d 0x27a45ef452793d2)) (q (w 0x153e4f48a528a97 0xc6a1a4c9e90691 0x27a42ac431b93d2 0x15fe4f48a9e8ab3) (w 0x2be22c2c9e90d85 0x27a44a5459793d2 0x2ae4f480aa8b67 0x11c2073c9e901cd)))))))) (q (q (q (q (q (q (q (w 0x27a45a6447193d2 0x7fe4f481fe8b73 0x6aa2e1c9e914ed 0x27a438641ab93d2) (w 0x14464f485108bb3 0xf8a2efc9e90c39 0x1a0c20080d1169e 0x11c04682cb118e)) (q (w 0xdca2f5c5af0c5e 0x110c3a14395872a 0x30a406c8a6a8bfb 0x7541ce40d9837a) (w 0x238415682a9003a 0x3552304c8530aa6 0x2e4308c72f0022 0x6a409581448c2f))) (q (q (w 0x140451e83488c3b 0xab430d8a248c67 0x271443e46378556 0x21b409180fd0902) (w 0x18cc2cb861110de 0x21d428082ab0552 0x173c1c744818c12 0xaa4153848110d6)) (q (w 0x1dec43d44819042 0x18da240c4810c2a 0x12041dbc61b076e 0x18d2240c7d510a6) (w 0x20840cc85231226 0x120443982ad054e 0x148e52685f08903 0xab615682a70db9)))) (q (q (q (w 0x12761c3849d10e1 0xdbc438838709e1 0x1884313896311da 0xaa4153886f00d6) (w 0x127443d45cf86d2 0x1c3c54188ed06de 0x21cc15687531226 0xa9c2e785df0a02)) (q (w 0x120443b88210552 0xedc304887510a6 0xedc429449d90a6 0x110c6398870876f) (w 0x258c21488ed06de 0xa9c2f886271326 0x120443b82ab0552 0xdbe141849d10da))) (q (q (w 0x21bc24ec5010b2d 0xab443a862110e6 0x208430483b70bf2 0x1c841b7886b10a6) (w 0x11422e7c71f1226 0x114628086110896 0x21bc25483390fb1 0x189c541862110f6)) (q (w 0x114443982ad1226 0x214c24088771042 0x21d41db836f10d6 0x2c6c23d44518c12) (w 0x21cc280859710de 0x17e4489874f055a 0x26c43d86151506 0x114443684290886))))) (q (q (q (q (w 0x18241db85cf10ea 0x208415582a9054e 0x21ac429848110ee 0x2a84437409b86de) (w 0x1404175859710f6 0x17c452682ad10e6 0x208415582a90506 0x21d41db836f10d6)) (q (w 0x26e04d88710c12 0x672153c45b0c21 0xfc419c82511316 0x1d0c62480b8833b) (w 0x26c41d42a98a56 0x18440d189808137 0x1844225817e8557 0x4840ab42ad85c6))) (q (q (w 0x2ccc4d7436f810e 0x1ac15443b791fe 0x10a61f485be8553 0x123a225c53f0a59) (w 0x1b9c24744518352 0x235c215448187ca 0x32bc0238a428953 0x1b3c2db8ae104ea)) (q (w 0x5222e7c09b124a 0x182616182e30bba 0x1886032834916c5 0xba42f086010c7d) (w 0x10f22f0c501182a 0xf9e1a4862107ce 0x1b6c218855103f1 0x178400583370382)))) (q (q (q (w 0x283a0fcc50107ce 0x230c12681a70306 0x5b41fa85db03f6 0xf9c5c585e103f2) (w 0x1864230416d8a02 0x2e520d3c25904c2 0x111c023811d0036 0x164c2d7862f0d06)) (q (w 0x26c1eb861908d6 0xf9420a8b0e83f3 0xb2126c6510572 0x12945d2402d8ae2) (w 0xcde3a18c9884c3 0x147a1f3c5e3097d 0x14dc3b544158a46 0x16d4348838d06de))) (q (q (w 0x10c604d85f90c8e 0xdd432c838d174d 0x16bc38780f906e2 0x153a1bac09b0bf2) (w 0x10cc607426184c2 0x152c1988a8e88c3 0x129614682848663 0x123c03083ed00c9)) (q (w 0x1c3c1ca43ed8352 0xf2c5df43958bf2 0x84a2a7ca230a47 0x2e7c33185570042) (w 0x8604d834d0dee 0x15463f38af70e75 0x16ac18b81350785 0x2c9c2798a731902)))))) (q (q (q (q (q (w 0x26c0e7431788ce 0xf0e04d865a839f 0x1982001c09b0005 0x26c33144678136) (w 0x176e04d8b3a8aaf 0xad22f0c09b0cdd 0x26c38242b58136 0x186604d87fe8c03)) (q (w 0x1952310c09b0ded 0x26c32c46358136 0x18f604d89648c6f 0x204a31fc09b1711) (w 0x26c3f646498136 0x193e04d8a2c8c97 0x122329c09b1991 0x26c66540498136))) (q (q (w 0x81e04d82068cab 0x14da22ec09b08b9 0x26c17d45378136 0x196604d8cd685f7) (w 0x4a232dc09b1551 0x26c40b41298136 0x198e04d8ca68cc3 0x299a224c09b0891)) (q (w 0x26c1cc466f8136 0xb8604d82e08733 0x1baa167c09b059d 0x26c11f46718136) (w 0x98e04d8262847f 0x256a33cc09b0ed5 0x26c23e46818136 0x53604d814c88fb)))) (q (q (q (w 0x9ca04dc09b0bd5 0x743cf85ef0d9e 0x2c01945eb909a 0x10660ae84188067) (w 0x2b0a2c9c46b0b25 0x83a1e6c611079a 0x25433f468f84fa 0xc043d846a180f6)) (q (w 0x1ea2180c84d1086 0x13d22adc7c50ab6 0x68c1bf42d985b2 0x1f843ee437f970e) (w 0x2e1430146b1803a 0x321c48887188d87 0x1b8e0ae87e70fca 0x452373c33b03c9))) (q (q (w 0xc245c386eb8212 0xc2600282ef0016 0x1bae00580050dd5 0x1baa187c30f0be5) (w 0x13d415b830f038e 0xc2c08a43098612 0x13d416d837d061e 0x2c00281090612)) (q (w 0x2adc27f43098676 0xcec00282ab1446 0x1a843718b6a8617 0x12440d483bd0ab6) (w 0x17bc2f689a10ee6 0x69418585050b2e 0x25400e894d17a2 0xc242d886e700a6))))) (q (q (q (q (w 0x4d2029c0690676 0x12ac24684f107ca 0x14e19d830900a6 0x4d6255833b0921) (w 0x441be8943089d 0xb6616c86e70676 0x1a84643833d0e59 0x259c3e94309812a)) (q (w 0x3c42df81590ade 0x12dc21c843d06f2 0x1d8443c82150612 0x17bc2fa86911342) (w 0x12344a282ab0bf2 0xcec2d882d91896 0x14c373807b003a 0xb661e583a88557))) (q (q (w 0x242c24282db09e9 0xcec24882ab0016 0xcbc4e784e48617 0x268443c82150612) (w 0x1b9c03d801d0bde 0x124c248840d0556 0xc26141830b0676 0x1ea43f181991369)) (q (w 0xe82185c7d10fce 0x1f74185830f8d86 0x16cc187430b803a 0x1d5401a851706c6) (w 0x1034184805d0ad2 0x2c48584930922 0x1419d86e70556 0xcf634483c8861f)))) (q (q (q (w 0xde61988ae1070e 0xe7c10f8a850a81 0xde43d8884d0602 0x15bc0a4801d061e) (w 0x145c1b185b30616 0x1742b48755006a 0x124424a840d0612 0x2c48584930796)) (q (w 0x25402981350556 0x1419d86e700f6 0x1ac41978330843f 0x16cc185821f1086) (w 0x15a43aa851706c6 0x12542068309006a 0x124c248890b0796 0x14c09a82ab0292))) (q (q (w 0x1b9c03d809500ba 0x1619d800b000a 0x2a4c3e189910f65 0x17e434881571762) (w 0x1201ac01d192e 0x35b46af4005825a 0x28440028171000a 0x1761b6842c80a7)) (q (w 0x26aa04ac45b0879 0x4d61d185891196 0x109431e89e10cdd 0x28fc58e421f81ee) (w 0x1dcc28d858c8557 0xa1a184c5ed0eba 0x14a185c285009a 0x245a029ccd30672))))))) (q (q (q (q (q (q (w 0x1b6a187c3cb0352 0xa840a543318a02 0x71c08b42a180e6 0xde611f84b886c7) (w 0xcf624d833d126d 0x53c25d84dd10ad 0x2d042fc415182a2 0xd2c33543a98596)) (q (w 0x17e4387838906e2 0x40e31b810286e3 0x24ca1dec58900c9 0x25b42f843c9889a) (w 0xa3c0e9847c881b 0x17bc3bc88b51342 0x113e034814d08ea 0x53422782910ef1))) (q (q (w 0x143c32e444f80d2 0x7340e985cd0c6a 0xbea23ec1650486 0xa1c1d981cd03a6) (w 0x2fb2143c5ef0cda 0x163a242c2a51a76 0x314c25f856f0bc6 0x12ee58485ee896f)) (q (w 0x73432e44e596d6 0x90c22782070cb2 0x311a278c069029a 0x18dc37d44f58a02) (w 0xf5431c83608a37 0x12ac27985d906c3 0x1cea22ac45509de 0x5f2255c4751a2a)))) (q (q (q (w 0x1cea0bec1070066 0x116c08a44f38a6e 0x176601e8adf02fa 0xa8607482a1001d) (w 0x17ce14a82991035 0x18e62ec8c67054a 0x1212350cd3f0549 0x115431c86a10936)) (q (w 0x229c4d446398bb2 0x1ac41d6848e8d63 0xa6463c8bc10bbe 0xa94146829d052a) (w 0x176403484950c72 0x31bc2ac824c875b 0x1a043288771179e 0x1ba4121801d1352))) (q (q (w 0x2f042ef800902c2 0x6cc2bf85f318f2 0xa7414a829916ba 0x93615285d900d2) (w 0x1fea133c12304cd 0x56c04886db0022 0x99c343868b003a 0x48c0048c7901e2)) (q (w 0xf9c44b415b9782 0x25d4336879519ea 0x48c63c867d0e62 0xf2c04a42679782) (w 0x17cc64f815b04ce 0x6cc2bf8d3f0aaa 0xa7414a829916ba 0xeb412682a5051a))))) (q (q (q (q (w 0x56e2ec845500d2 0x133a0d9c10715cd 0x133a126c0eb020a 0x6cc12681810066) (w 0x32143b841b381d6 0x6940a686710c46 0x10745e080690bbe 0x340b086e918f2)) (q (w 0x1312126c009001e 0x126c09181fb0796 0x134469c8c791036 0x31746b98123089e) (w 0x327c3748161049a 0x2f4c0068009001e 0x11540d98bc11a62 0x7411382330bb2))) (q (q (w 0x12d4312415b82b6 0x6944ab878302c3 0x197432c84f2849b 0x74c0e68193032e) (w 0x17bc4d0820f0422 0x1ef403f824d04cf 0x201445987dd10b6 0x7410a825500d2)) (q (w 0x11540ad8295054a 0x1eac13387b2849b 0x1c02133c15d0f7e 0x13ec06385cd04a6) (w 0x199432e874b0c6a 0x2fc0c981970cb6 0x24ec10881d3039a 0x17c44d08781041e)))) (q (q (q (w 0x1f2c3e987e30bde 0x1a43b182670fbe 0xcc0c0425384aa 0xa5c0898919020a) (w 0x724505418181d6 0x1ec5cc8181015e 0x2be0c2801d01d6 0x1dec2c8815d07dd)) (q (w 0x8d412680af04a6 0x3ac0c48185003a 0x56c14a82a5042a 0x41c01c8008815f) (w 0x41401986fe8073 0xa920c0c45502b6 0x42a0c2c10f0386 0x3c03b85110af6))) (q (q (w 0x60437f80e5030a 0x5140a5805516d2 0x3e057845502b6 0xe402ac181099d) (w 0x3e057800f0532 0x396096812b0dfd 0x3940a1807906cd 0x604505810f0082)) (q (w 0x11540ad82990072 0x192020c00f015e 0x44401d802713f2 0x41c01c80770172) (w 0x1040a2814b01ca 0x2bc22a815b001e 0x11640838bf2801f 0x1040c083128083)))))) (q (q (q (q (q (w 0x3e00781a90966 0x3c0fe8b690281 0x15405780390532 0x15401c8299054a) (w 0x3437f400f815e 0xb7c03240098012 0x1f240ae87ea801b 0x5f45e24039917e)) (q (w 0x10a020c45b0c16 0x10e08a843f004e 0x24021803300ad 0x2bc22d860b0082) (w 0x11540ad800f01d2 0x3e51585068013 0x3a020c33506cd 0x1b8c2ad404382ba))) (q (q (w 0x216c6b285ee80ab 0x28a202bc8b91a36 0x8541b985ad0586 0x1de05e80c500f6) (w 0x13ba03cc4330701 0x2be09e85c306c2 0x228205ec45b0e85 0x46445a40e5835e)) (q (w 0x42e3328620820f 0x1102057c0af07f9 0xf82088c43f05fe 0x4f60748d7501ba) (w 0x17ea014c0290211 0x222446d84911932 0x4cc21983e900da 0x43c22181a301da)))) (q (q (q (w 0x31409e8029022a 0xa7400483110176 0xa5452d822d007a 0x1d41b1406d8532) (w 0x296c01e806d0272 0x20ba01ec2950532 0x1cc52d82a5016a 0x1b603a803d1ad2)) (q (w 0xe0a014c0290219 0x2c43f2837f0c12 0x212c014810f006e 0x4240894029976a) (w 0x17ec44440758182 0x1d422181a30052 0x236c0a0814b092a 0xa9452d823301d6))) (q (q (w 0x35a400483111a76 0x11e2014c06d007a 0x296c221826b0b26 0x22ac07e8d3b0226) (w 0x4ac07180dd0fca 0x1b401480e90282 0x240a4803d1ad2 0x5743f240299096)) (q (w 0x251a014c0290f86 0x24419e88ab07e2 0xe444318029003a 0x18445c7888911b6) (w 0x116c3a188df0fca 0x100433e8862807b 0xbe41a8874f0892 0x1e341d385f90d92))))) (q (q (q (q (w 0xcdc3f28029118a 0x140c2ef88ab126a 0x107c3a188df007a 0xf64d485e308b6) (w 0x1b63178c310989 0x2bfc08280330ee1 0x90c47f83cb087a 0x178c01e8c9710c6)) (q (w 0xce425845b1352 0x3f4014878510c5 0x1f9442580331136 0x7ac072403d9156) (w 0x33d4145827504ba 0x1a2c346897912da 0x231440685b71126 0xcc44d80fd0052))) (q (q (w 0x218c1218c970fca 0x1dec2cd40759096 0x51c321820306ca 0x12d403a8119053a) (w 0x12f415a4075807a 0x9dc45086d30522 0x97412f85a28163 0x11140ec40b18162)) (q (w 0x16d205ac3cf0bca 0xcc44d8029088e 0x38e2f6879481bb 0x37405881af0975) (w 0x1d446f80b501c6 0x3f464b88630486 0x212c3f280331136 0x90c2e4880d118a)))) (q (q (q (w 0x212c07e8c9710c6 0x2d6019889b0fca 0x19bc325808b0039 0xcc44d88c5101a) (w 0x6c46b40dd8fca 0x292c071c4eb05e6 0x135c02380fd131e 0x1b344b087211126)) (q (w 0x224c06e82430fde 0xa4462880d09ae 0x1f9442588630486 0x2d425080331136) (w 0x16da072c07511be 0x1f94425802901ba 0x2cc06ec0331136 0x2d42508c9710c6))) (q (q (w 0x2222059c07511be 0xb0c1b683870706 0x264c39c842d09d6 0x1ec014868d0d12) (w 0x292c071842c820b 0x47c2fc872112c2 0xa405981050b6e 0x325c019889b01fa)) (q (w 0x218c462880d0fca 0x237c05a84a11096 0xbcc27540b380ea 0x128432a866f085a) (w 0x212c0cb801c81c7 0xa441478664821b 0x38c086864b19ea 0x264c39c8275035e))))))))) (q (q (q (q (q (q (q (q (w 0x1a34344897912da 0x3940598ae10d16 0x90c03a88df016a 0xa4462880d10c6) (w 0x212c019889b01fa 0x4142db40758fca 0x1954221864b0982 0x4c01d82f1022a)) (q (w 0xcec011877100ca 0x22241e583eb0022 0x136431d848f0922 0xa4462880d003a) (w 0x212c24a889b01fa 0x342c43180330fca 0x4e311803d00ea 0x342c00981190c5d))) (q (q (w 0x226c07e80290c46 0x4e3f2884b0066 0x4c46f80750535 0xd4406e4013892a) (w 0x16bc3358a990d22 0xa44318d0b0bf2 0x4c3f2884b01fa 0x226c30385e311be)) (q (w 0x19ba011c4430066 0x1d0c011403b8aae 0x9d2011c44300ea 0x17140cc839b046e) (w 0xac400e89bb05aa 0xc37d871507c6 0x6c08c80d10c6e 0x16dc215842d008e)))) (q (q (q (w 0x2494367899715c2 0x203427387450e72 0xcc44d80fd0052 0x1d423587e51096) (w 0x4e0118013007a 0x342a011c08d0c95 0xce64b893502c2 0xe7201ec11d0c5d)) (q (w 0x83203ac04d009e 0x18f2059c1b5035e 0x1d2205ac0f5084a 0x8dc16b40d18c02) (w 0x3760cc889904ea 0x17e42d7872100b9 0xd3c254405d8c8e 0x1c84179801b008e))) (q (q (w 0x239c31785af0b6a 0x229440488a30bf2 0x6e2c988f71002 0xbcc28e86ef0cf1) (w 0x16d432387210d8e 0x1c4c30c40e38bf2 0x278424f838d1306 0x16d4323899312c6)) (q (w 0x1902072c5f10c4e 0x4c45c41058bc6 0x55c02783a8821b 0xe3457e88dd010e) (w 0x24944c9896313c2 0x189c2da864701f6 0xb2c46385ef0be2 0x68423386a6810f))))) (q (q (q (q (w 0x4ae47e88a2821f 0x7ca099cb5f0f65 0x3ec2ab413981fa 0x7e43b3866f01ea) (w 0xddc46a40e381c6 0x58c109413d910e 0x26c40d8414182ca 0x210c41c877d01c6)) (q (w 0x75c6bd85f90e9e 0x38e47b83d70bea 0x3f42db81f90255 0x75c2e58d7b01c6) (w 0x23dc2fc85f50d22 0x19aa071c14907ae 0xe1c61741439222 0x51e24a81a909d2))) (q (q (w 0x56e07e82b31079 0x19ba0b0c25f0b1d 0x606387817d816a 0x61627e85570e95) (w 0x22aa0c4c1211569 0x5b40a441a18ce2 0x4220d1c0f101fa 0x45c089803701c2)) (q (w 0x16543128c7881c3 0x92422e86c48213 0x70e12c80cb022f 0x20c20ebc2c3033d) (w 0x13a2037c3a500de 0xfa20ecc3890942 0x1ce03986d917a2 0x249438784430b49)))) (q (q (q (w 0x7ae2f785f90c8e 0x1ce432581d90cdd 0x1742f6862f011a 0x14a02ec6150b5e) (w 0xcc2029c0ad01ae 0x14042e383eb125e 0xb6c1d5837c83e7 0x7ae1c981ea83f3)) (q (w 0x7f6285850d15ad 0x1234161807b05b1 0xe8c25983a10702 0x30d2101c2bd065a) (w 0x3e40ac4235896a 0x94e1aa8148849b 0x178c2ae84f7097d 0x187c0e889050af2))) (q (q (w 0x18bc08c85c484ab 0x16bc011862e84cf 0x3e407985568047 0xa0413a40238046) (w 0x3d41a589d484d7 0xa2e00b885707a6 0xa5e0e885790ab9 0x7460e881f10ab9)) (q (w 0x8a20f8c4970bc1 0x2b42114ca890a26 0x161c51086430a2e 0x3c407e82528533) (w 0x10cc4e3806484a7 0x17a4158c9410537 0xaf607887c1056b 0x5d41ff82990915)))))) (q (q (q (q (q (w 0x144c1b5842901ae 0x94206bc587095a 0x125421341758666 0x9461dd83c70886) (w 0x126c3c6844300d9 0x143c286858e80db 0x2b45eb82aa8533 0xce40ce858700a6)) (q (w 0xea423b842e80a7 0x162c0b540ad8596 0x17c1a489a5166e 0x14f400a85011186) (w 0x17e5bd81fe802b 0x20e20b5c5f700c9 0x21440408841067a 0x1cd41b884a28103))) (q (q (w 0x7f44698772833b 0xaae468885483ff 0x11c2046c08d0499 0x16fc2e085890a92) (w 0x47c08d864e849b 0x24945ba815885ab 0x56639c89bf0e8a 0x2f605e806d111d)) (q (w 0xddc1d384430905 0x216442a88650556 0x335455042d78506 0x107c15488690f1a) (w 0x3f4337842c8553 0x1c5415481490596 0xdbc04680030aae 0x1a4439089551066)))) (q (q (q (w 0x17b42fc83210e72 0x218442a883910c6 0xaa6141885d0fea 0x1d0a16ccb6d0921) (w 0x115c1da42db831a 0x10216fc2b70572 0x304c0324041825a 0x14145fd84810172)) (q (w 0x33e40fa85b8825b 0x21a0facad11432 0x2c5c30140878cde 0x6361f8852b031a) (w 0xbc63058031162d 0x1eb422b81750171 0x17342e885e30796 0x6720bac4f709fe))) (q (q (w 0x2a2c40c419d880e 0x5960b28169101a 0x183402e81d902f9 0x20e43f88851048e) (w 0x17b439c883d108a 0x2ba02ec5f90e1e 0x58c08740af94e6 0x24c4685410f835e)) (q (w 0x91e08c84a682fb 0x114c05742f38c5e 0xbfe57d801c815f 0x1a44057814901fa) (w 0x2be0c582830bf2 0xc46057845312e1 0x25c45cc84630869 0xc440a48ae1003a))))) (q (q (q (q (w 0x2bc14185f90d22 0x280424440af8316 0x2192188c52b125a 0x89c18182ab005a) (w 0xa0c44f8b371782 0x1d1449282fe805b 0x4340168443113a 0x126c42a84190f66)) (q (w 0x1ac188886910b2 0x72181c0af10b6 0xc0c00a88650996 0x21a442c849b10aa) (w 0x2bc42d806b0622 0x116c01687b28607 0xc0c0d1810d0dea 0x216442a88690936))) (q (q (w 0x1ac18880af10b6 0x17e434882fe805b 0x34ec00742ff8506 0x16744518c5d03d6) (w 0x227c59b843d0796 0x3c414185f90e9e 0x223c24d867c801f 0x3c1e5887f1102)) (q (w 0x68c086845b087a 0x17e43a782ff01e2 0x2bc0358311005a 0x3f417f400f8506) (w 0x17a007c00f0292 0x22741c3860d0886 0x21044218851086e 0x212c000801c805b)))) (q (q (q (w 0x146401682eb0003 0x27343448739107a 0x2016c8391082 0x20f4420851902da) (w 0xa741ad40019072 0x68e3e3885102db 0x210c00083038292 0xb407888391082)) (q (w 0x2c52000c0af001e 0x3e22d843d0796 0x3c447b85f10f02 0x522188c243005b) (w 0x90c17f80fd005a 0x136400e402d8002 0x44c06d867a85ff 0x10c40a48443087a))) (q (q (w 0x215417f80f101fa 0x21743fa885b10b2 0x447b80af005a 0x20f406a801c805b) (w 0x2f543d840db8efa 0xe1c30683930a7a 0xb406d4313907a 0x128a000c00111ee)) (q (w 0x19c41bb83c7080e 0x64c0f7822503fe 0xcac0ed8a071276 0x1c1c39a86b906ea) (w 0xdc43258659023e 0xb6048814101aa 0x10f421f83e50019 0x36e0098d1a801b))))))) (q (q (q (q (q (q (w 0xa0c42d8243001d 0x90c016801c83ff 0x17b439c846b0a32 0x1a4404685ef1342) (w 0xa0c0a481eb0bf2 0x741558668805b 0xb422d8b8f087e 0x3f4079814903fe)) (q (w 0x1c3c00080af01e2 0xa0c2f887810bf2 0x46c0878274805b 0xbfa046c24304e2) (w 0x522016c283005a 0xa0c07880fd001e 0x2212007c8550486 0xa946b4810f82e6))) (q (q (w 0x82c69d8285051a 0x11c00c808d1732 0x3c2d7862f04ea 0x19b401688550486) (w 0x17c42f7896d0f02 0x24e2016c2830a32 0x3c407e814908b6 0xc86016800102e7)) (q (w 0x216c45f80a916fd 0x24419085ae8153 0x1dd2190c01d0506 0x3640ea815503ba) (w 0x2a5462d810d0232 0xb7c18d84f70a02 0xa0c1f885df05b6 0x22120eec855003a)))) (q (q (q (w 0x2e6444f8b371a76 0x52413385af0886 0xc84440817303ba 0x2bc141802d003a) (w 0x464248402d8002 0x13a4492849502ae 0x1a4c5f481590e22 0xfcc3f98335003a)) (q (w 0x3421f843d0586 0x36189883d182a 0x109405a89e10c41 0x191c3878445088e) (w 0x340a485f90cd6 0x211441e800101e2 0xc4c00f884f0fe2 0xbfc01680af1086))) (q (q (w 0x36016883d109e 0x191c26c83710301 0xc4c00e86930bf2 0x3422f81490506) (w 0x210c41e88450fe2 0x60578001005a 0x4ac006c3870c8d 0xb8c15684430706)) (q (w 0x4bc323402d8c22 0x522057c6090b5e 0x4be07e80b5854e 0x22b410483530cdd) (w 0x645c7808d0c96 0x216440084430272 0x6ac071801b0256 0x11c01681490b96))))) (q (q (q (q (w 0x4bc2d7862f00f6 0x17b400083690a32 0xa0c2f8878112da 0x7fc0068b608033) (w 0x184422184530172 0x407880fd0292 0x6414185f10f02 0x1844226871a801b)) (q (w 0xafc0dd401b8a32 0x76c3de88bf051a 0x74121807f0d02 0x43442d88051166) (w 0x6ac000402d80f6 0x38e3688276811b 0x58c0d7825d0c6a 0x9c408d813903b6))) (q (q (w 0x103c247412f8486 0x1ecc0dd8607082e 0x74045807f025e 0x43401680af0886) (w 0x11b400d8149011a 0x11c08c854b09fe 0x342d7862f00f6 0xa0c2f8896d0032)) (q (w 0x34dc503400d8002 0x29444d340199276 0x3400f8b370037 0x4c1968754801b) (w 0x151400c81e305ea 0x18dc00d86a50306 0x20e428c8157023e 0x3400080050fe2)))) (q (q (q (w 0x17bc4d085f90d22 0x16ac57740138506 0x1ec0dd8a928033 0x6c00986308037) (w 0x2d54000800d0032 0x4e0a480f501f6 0x20e43e3817910a1 0x175c18b402d9082)) (q (w 0x2340168842811b 0x4e00681490026 0x2434555839f0f61 0x1ec1fa8843109a) (w 0x110c229877d11f6 0x117c30b81e11586 0x407880130c22 0xfac2284013801a))) (q (q (w 0x18bc00d81190572 0x3414180130b5e 0x6ac421401b8002 0x5240d1883881eb) (w 0x400d80f51082 0x1e14420401b801a 0x20e4009801b08be 0x155c6014013801a)) (q (w 0x1d840ea8c3f073a 0x6ac086401b8bea 0x3d618c811b0036 0xe741f584f71211) (w 0x1ecc431820b0376 0x152c18c80f50b9e 0x22c03f811903ca 0x18bc2f7807b008e)))))) (q (q (q (q (q (w 0x428c80fd0b5e 0x3400e82830026 0x7205ac001016a 0x317407acd3b15ca) (w 0x48c07a8bc082b3 0x110c44f8b3702b2 0x1a440d5812b015e 0x52407e862f0bf2)) (q (w 0xa0c009800d0002 0x600082a7016a 0x3629f852909e9 0xcc2009c2b70081) (w 0x313c314801101be 0x1dec27f81bc8023 0x11a42768060815f 0x2d629e860b038e))) (q (q (w 0x3d607e89530291 0x15e49d802900ad 0x97c625847d020d 0x65c0c983cb07b6) (w 0x1e0409c85d10b9a 0x90c2f885c912da 0x1e4a083c0fd0c36 0x6442974159812e)) (q (w 0x23dc2f8896d0272 0x403480090292 0x22b412f84f082f3 0x5e427b8bf90b9a) (w 0x9c40b181970326 0x25b407e82430272 0x23dc2f887810b96 0x403480090292)))) (q (q (q (w 0x264408f812e82f3 0x4e40cb80fd021a 0x240a485f112da 0x13dc083412f80d2) (w 0x240a4812f0b2e 0xa0c00e800100d2 0x2cdc2bf8144820f 0x18243fb844301d2)) (q (w 0xa0c000806905ce 0x31540bf8114825f 0x70401780250056 0x25cc09740258a5e) (w 0x11b40d4802505ce 0x25ca015c00508d6 0xce40fc836702b2 0x5743d9802b09fe))) (q (q (w 0x11ac000810710b6 0x2c40a6402b8c5a 0x22b445184dd088e 0x64c341840107ae) (w 0x9c4161860902c6 0x7407e81790272 0x172c4b685ed0f2a 0xac14185f10f02)) (q (w 0x403480090292 0x842988546805f 0x11ec30582450242 0x111434183b70e76) (w 0x138426e84470886 0x216c2c983d702a2 0xbc3fa885910ca 0x1d3c3c089a10b96))))) (q (q (q (q (w 0x17c42f787730e42 0x1a407e85ed0bf2 0xda400080090292 0x6ac0158283003a) (w 0x24ec27d847c8043 0x26842f88781041e 0xa92015c61b0bde 0xbe10a8205094a)) (q (w 0xac27d825f0b99 0x192c3a5802f1276 0xe2c09c81970326 0x25b43c089a10cda) (w 0x17bc2e4814f0236 0x186c12184ab0be2 0x52403480fd0a32 0x41e01080010012))) (q (q (w 0xb34525834b11ad 0x1c842ee85fb058a 0x23fa097c04f0bf2 0x4a430382450bc6) (w 0x2fa42218421059a 0x1c3c566804f025e 0xe440d284ab0bf2 0x21544328d1510b6)) (q (w 0x3f4083885d0fea 0x4004814900d2 0x11ac00e81458042 0x4742228394829b) (w 0x345442d82ab0b26 0x12ac42e87f510aa 0x1a407e8107028a 0x8400080090292)))) (q (q (q (w 0x51600e814d11ee 0x64429882c30a59 0x1ecc10886ab0fd2 0x26841af8865145e) (w 0x17e42f787730e1e 0x215468a82830bda 0x740a28021020e 0x119c3a585d48043)) (q (w 0xa1408d864b039a 0x90c3bc869f0616 0x17bc33685f10f02 0x41e0cb81630c36) (w 0x41c23a814f0d1d 0x4e400e8107805e 0x17244b689a10cda 0x52407e85f10bde))) (q (q (w 0x1a4121861b0012 0x53609186a0828b 0x51628c81450001 0x1fdc074857f0c39) (w 0x141d8823113e6 0x1bf20a8c2330e9a 0x544119874d09fe 0x216c004815d0f66)) (q (w 0x5660008021028a 0x1fdc20584110181 0x1841f6848f00ca 0x310408c8159156e) (w 0x3f40d4815110aa 0x1ecc119874d003a 0x17e4348802102ba 0x5240a2885b034a)))))))) (q (q (q (q (q (q (w 0x30600080690012 0x3f4060859310b1 0x5145a8814900d2 0x30600080090042) (w 0x17bc33689a1020d 0x4e412180fd0b92 0x52430d85f112da 0x13ba083c0690012)) (q (w 0x164c221896907aa 0x161442c806901fa 0x5240a280210182 0x702010c0010012) (w 0x6ec161809702e2 0x123c1e583eb0d06 0xa92060c0050c76 0xeac01f80c5027e))) (q (q (w 0x4dc15240c58352 0x22e205dc0370176 0x2ec0b841378052 0x1ec0dd83eb0db6) (w 0x18ec06081190e76 0x52403480fd018a 0x8400280010012 0x27cc0778130818b)) (q (w 0x18ec36d817118f2 0x1ec0dd83eb095e 0x8b411382a300ae 0x17bc06289a1042a) (w 0x127400e80050002 0x187c06d40c58042 0x8424e80c501b7 0x3be11a801a818b)))) (q (q (q (w 0x32440cb802900aa 0x47c08d80570cfe 0x1dcc00e8119029e 0xa62f789a10bda) (w 0x1334098c3190035 0xa74321876d0482 0x1f0c2ad883f096a 0x1ec045808500fe)) (q (w 0x36c06280290e76 0x3f428c801d093a 0x4004814900d2 0x22940d040298042) (w 0x48c26a8d4b0716 0x240a480fd029e 0x14341a6866e818b 0xe140548b7f0c12))) (q (q (w 0x6c3a48319031e 0x59c120845d0aae 0x17d43b08519107e 0x1cec042808b00f6) (w 0xa742bb413f81fa 0x26840a780c500ae 0x1e20a2c0690bde 0xa743b682410262)) (q (w 0x20fc03d808b010a 0x14640a2873b027e 0x240a4806901fa 0x4dc010801d0052) (w 0xdec0e041318002 0x14040084159812e 0x275c0ac82ba8023 0x5e6037846100ca))))) (q (q (q (q (w 0x1bc1a480118022 0x4c601081310a02 0xa740bcc76d02f1 0x4c449a89770a02) (w 0x22f2098c0290042 0x1db418c88f1099a 0x21414e82410036 0x4fc41f807b0116)) (q (w 0x24d409b81450e76 0x52403480fd0a32 0x8400e80290012 0x1b04095413f8002) (w 0xd1c326417f8246 0x2acc1ec83191592 0x240a480390086 0x1eac3de82eb0aa6))) (q (q (w 0x22c042807f0f76 0x3f42fc874f0e76 0xda4004814900d2 0xe60108001003a) (w 0xe43c1815d1719 0x4098813f02fe 0x111430c40298052 0xb14525831d0a1a)) (q (w 0xf2c3ba80a916fe 0x1c5c249818f033e 0x196432583190e96 0xe2c50381970036) (w 0x4640a7811f0236 0x1c8409b81d501fa 0x1d842f789a10bf2 0x11ac00481490bea)))) (q (q (q (w 0x220c338888e8073 0x10e2a88c4102ca 0x1a4409b80fd0072 0xe600481490bf2) (w 0x46c503819701dd 0x268408c814f023e 0x79c44240a98bde 0x18d436f8d690526)) (q (w 0x1fe414682390482 0x197c41f808b010a 0x2a4033873b1882 0x146401c86230446) (w 0x74014802101fa 0x36c2fc8691026e 0x403480090292 0x3f406280428073))) (q (q (w 0x240a485f90d22 0x31606d81448087 0xa4c0c781e704c9 0x155c36f874b1ad2) (w 0xa3411c82410c6a 0x20fc04580850ff2 0x19c39d8c410cbe 0x10c3118223018a)) (q (w 0x75434887610072 0x36c09b85f90bea 0x52403480fd0a32 0xa401080010012) (w 0xa041094039803a 0x194608819104ea 0x4640a782d90666 0x26842f8896d01fa)))))) (q (q (w 0x10e00481490bde 0x8dc0fd876f0229 0x304401f819104ea 0xcfc19982c100ca) (w 0x4c4eb40ef8a02 0x1cec5cc80ef0c9a 0x140400e80fd0086 0x240a485f112da)) (w 0xa0c0f9806905d6 0x8401c80290002 0x27 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,15502409759),(1,1805962143481282566),(2,14698537099),(3,8043748803866770071667),(4,1761313),(6,8892389116449197203570),(7,111833238890868408787918871),(8,71032915316053794761089138),(9,8855477610054506995743),(10,8892389116448660373618),(12,1745010),(13,20273039395364782098066800655049244678),(14,46),(15,14563565622),(16,15503089695),(17,8295807609141580737087798440615946),(18,127008761307334),(20,8855477610053701689375),(21,3947388446977557672358430242802674174554914822),(22,8043217313133599391775),(23,94905178111042244439302183),(24,132505648390348),(25,15704957051),(26,8633724808066477842458),(28,8855491124702015348767),(29,2028481147634597968354644743766022),(30,4501415399145487908883),(32,120410282197131),(34,120960977133715),(36,411077715827796721407849408258558233034758),(40,1450038),(41,76473450479741194271842418),(42,61149599567608196705163732951415250977),(43,747786514153224225637118779406),(44,1085494517682487497),(45,132504909652104),(46,41875550200189128178374637277809999903),(47,1085494518286516338),(48,8670960626972396986483),(49,132506923499725),(50,14228750536),(51,72544183180924942815543318),(52,442401),(53,995415378846400626),(54,532352000326018928547245318170),(55,1058470171139219601),(56,15101255825),(57,8892317026964489773198),(58,549497984988176395),(59,500951143757960956654757307846507830575183),(60,954876934013198478),(62,1139532208269434910),(64,5111707024242342181974342134661151),(65,34155954825249060334985233),(67,4549518097405046314058125967765590225579147295),(68,36876037883342183842832395),(70,15503990898),(74,14430126230),(77,20273039385457635486030325331441999894),(78,13577312604388663763017),(84,2821342375240585964863043822292592005719777307),(85,15101288593),(86,6936886172951654472131751815856142),(87,132506856513651),(88,517249969381962191236597621490615855677474),(89,1360118426701742121),(90,8892389116448727548019),(92,14564384972),(93,792718756300308615),(94,35727180865189793878967172634509565978),(95,127001244287006),(96,38385921050682553998002578452856365078),(98,4868357728522675404289582999789595),(104,1598832848935682120),(105,544759810475719256670713864234),(106,4501361364196363853850),(107,76473450479735146085220466),(108,1135039613088121063),(109,128657893843003),(110,7261870192064704909931283600498710),(112,972895181417382033),(113,213309081419816),(114,170161456499847263842668527111146324934688),(115,132505648332981),(122,127547040063511),(128,120406926213174),(129,25993897523209520810115078),(130,139102986403957),(131,4243210536553936068639),(132,9335137993616564486258),(133,247613398103517349159771635746),(134,15705309290),(135,510084797499531249920057401359),(136,968387732626915470),(139,2312328408058450683973249662074895),(148,27202970916778938684489734),(149,1008926169741123611),(150,596758131813944332401505419379),(151,1360499281357533834765910849009730771784818715),(153,86443509120555472889569302),(154,132506923425997),(155,128657893703713),(156,93695994163116321102151711),(158,594280739692218426733602996256),(160,166029410197518),(161,72540862388663465860661278),(163,7140032175111602569348910112579616),(164,1753174),(166,8043573142034718122011),(168,8892371095452342427706),(170,1288047087694594070),(171,1288047087694594062),(172,8523413689382676340879),(173,71032472504067950037426199),(176,114852565098906731179089973),(178,1135035756541599779),(181,139104664256712),(182,2072690),(183,1049459124130234482),(184,124804368777350),(185,986350994248163351),(186,7505118020834838350240404990746674),(188,626468692793718467944640553074),(189,14905419600110310195234),(190,15705317499),(191,67707889327386155297267739),(194,34458297014635613919461382),(195,225),(196,16617195862012035563948715911994892294),(197,1843254),(198,9335088449622281666674),(199,194621209362531),(206,67793143105908251793484941976339218446),(207,846853145309220564801958363154),(211,517963990765641781),(212,14832853192),(213,1843407),(216,409860003831472142),(217,14429888657),(220,1612345298024603689),(221,8523382166934332252302),(222,1135039612953878754),(223,127008761233547),(225,2312345739823463589104412837208079),(226,139102315233394),(227,1777868),(228,968387729405624455),(231,264949393471234821048244518918),(232,109412288162616965599731757),(235,846853148445275145374047322130),(236,12987070831176561827872),(237,481918149437308975),(239,14905446625006609326090),(242,986402131404865678),(245,64984264246732899983024145),(246,11585104777371481120794),(248,119989577382466984753070152),(249,1058472920723660914),(250,139104396075234),(251,132506990534801),(252,1040445326933696657),(253,124258908258418),(254,1657386792058101839),(256,132505043869801),(257,4888602994786734592461149145661471),(259,2535548806298001085418097323819039),(271,454633859523945113938808465196839636058135),(273,1139542662825025650),(276,76473450479735144071774322),(277,132505379643537),(279,1139543212715114672),(280,1085494517682217105),(287,1382812279213819539750650301376113544635138082),(291,15101288475),(292,11289920813158069854226),(293,11289920815357093109778),(294,8892389107651896017010),(295,12081062034),(296,7139990078500473355283763900833824),(297,8080367521303252688919),(298,940943844211168035737010921517),(304,9335137998015014060238),(305,427414925608023961080626757365047582867462),(307,542254613023559521493410111510),(308,549501283926147120),(309,93693927983656080322551830),(312,11437499272096421175318),(316,1010267275124060900622499700743),(319,16980476123),(321,123),(323,2474701577789425125520500542619654),(325,31606333409285388874656860590140562884703952232463),(331,109412398910640352687251501),(332,1711436586065633340),(333,7933054828629254611086),(335,1139540460714762354),(336,9335043392182376620177),(340,328071086296155400528874185929865371582495),(341,1080977166776803386),(343,12027736546106740891654),(344,64987400675149630982439026),(345,71032472089717540651261975),(346,71032324934638755090907250),(350,4766935774263614220460717638869008),(355,1080992561818869790),(356,8634058129426230091926),(359,20273059677774688940571463073543766030),(361,12027664488512367419398),(362,2089335795017553642114367187312667),(363,72543592885098089758015520),(368,1010265462141132823407404638240),(370,1058466322848489614),(373,139103993389170),(374,1035941177348661382),(376,8892366590203984986316),(377,8302021188560049397782),(378,1900748),(381,247605841542286926641138581510),(383,549482587396235286),(384,106394327572128235501568032),(385,529872794779079984893265182751),(388,302091525724997545461501255722),(390,55497419007054343473973257905663180870),(391,1058466322848481363),(392,8043748753283127631895),(401,8855419053355559501905),(402,1067467474789310662),(403,12175256455500821782538),(404,12175328513094859710474),(405,12175328519691929477130),(407,132505379938511),(408,1058472920119132274),(416,11326751249810657181730),(417,8634067138824910782578),(418,1067481769178652810),(420,1058472920589369458),(430,1085496718316396658),(431,1843345),(435,120410080870554),(440,4501442446584862474254),(443,4501514514075243634720),(444,168800327052463252566774282149446663061538),(453,247723820377620494),(455,12322780866295170981919),(460,14315123814493300858897),(461,15704932475),(462,549497984988561450),(464,1085484072322023622),(467,563003285842821152),(471,1085496717175546061),(473,549472143847800858),(475,36876480659258543375269910),(476,454633859402235799525011484633345714020370),(478,1085497818096500936),(480,36876406926307849530499089),(481,1787947744971800582),(482,932325396946477086),(483,12987016787981905813536),(484,14430150770),(486,69823509831548701609443443),(488,1139539913509404845),(495,12470404365078758055954),(499,124256760275058),(500,132505379938449),(501,120410819158130),(503,16912441374),(504,120410953375858),(506,118211661160562),(507,120410684416114),(508,8043744285425212391538),(509,1974497),(518,2547834),(521,1810645),(522,549496336056860710),(525,69521499751050090746601494),(532,1085497266796888209),(536,166074412374984344859182941150032710328343),(537,116562259992721),(541,968390482009923719),(548,3689749682393384058952),(549,1085494517279801510),(554,1843415),(558,14942074387581001416719),(559,120410952581174),(560,1058462474557333643),(562,486447589735653418),(563,1823976541990764550),(573,12765696388745191374922),(575,12765696388745191309338),(578,1008903084829712480),(580,139102986403954),(588,12986944727089064566861),(590,1058472920723611762),(600,9335110967620351402099),(603,7707897549516975513633810621022268),(604,4501523527323087593514),(607,134155586650226),(609,37783175023969513712836634),(610,549489738181656602),(611,563013731606028348),(612,100949106403997718168330257),(614,1067469673812541582),(617,111230030850586753274077214),(618,1080983764852793371),(620,4501361364196363853846),(623,16174776465),(625,1585320401323098192),(626,569520122418611275476664442902),(637,194620672491619),(638,194621209395299),(639,15705333875),(640,129208120270962),(641,15705358563),(642,15436898419),(650,1139531116543623282),(651,134705409843314),(653,1472695771055865862),(657,13651613047667146252338),(659,8892389109850986635378),(661,16980549746),(667,14351814606019314769930),(668,4612194984015663063088),(669,108816532138533191453835302),(672,1657386792527724592),(675,1657386792527921232),(677,1058466322848104590),(678,972888030498160785),(679,7505063546636816165151708275433522),(683,1841990940500246534),(688,14020088513050675347548),(690,14020088513050138345532),(693,8670987648569556943002),(697,623994324019996184869802205299),(699,1540145),(702,119850391568398),(704,12322906976431257542670),(705,16980312245),(710,1657386792527921200),(713,517963990832963606),(715,129207784661199),(716,911200040096166714913829167134),(717,1080994218401956012),(719,1135039063399170220),(721,14020088513050675216444),(726,1657386792259289136),(727,549456748805799950),(728,986406529451376754),(729,1058466323519627468),(730,549492487027884064),(731,10551929453568162258970),(733,37783433386487233576230954),(734,9298244509318241558704),(738,542264285352494175162378485782),(745,139104060407922),(749,1012721393541430119660534218762),(750,4501401918585793077279),(751,124259512541298),(756,1058459725644046478),(757,8855473050372605935638),(758,3383418),(759,3539066),(760,3440762),(762,3407994),(764,3506298),(766,16979476569),(767,4125806662055217741960492344610865374659149858),(772,69823103931074752555704351),(775,1657452763560935472),(784,1837523629186318408),(788,124259109585010),(789,916113412504567888459300577330),(790,15101288655),(791,549456748805832726),(793,8892389116448593272946),(794,1751918947952836614),(795,1769933346462318598),(797,120960977100914),(799,4317051569790144544820),(803,549492486759383072),(804,14942272545964605792262),(805,15089702383366206349318),(809,14942425704640249831496),(810,15053106169082507141192),(811,8671005666816961405067),(812,14351832620417824284678),(814,14315123789751604543522),(815,4501487472134567878682),(816,34456525915544701768908806),(817,14942272559708702466054),(818,15089887040847405711394),(819,111230473644551594096066590),(821,549492487027818528),(822,3547451),(823,15052993577442018517068),(824,20771662167917747351698897698812084255),(825,1080977166776803358),(828,14315123814493904920648),(832,2535566149850188328264132368547871),(833,549486988798509078),(834,14496997526),(840,3514655),(841,113253321924623),(844,3318049),(845,14499591230488700059682),(846,8634112117636982063142),(847,11585037196439035723823),(849,1135030266030170142),(852,1139531664017686696),(854,972895730300936330),(855,139103388975218),(857,4501469454986473979918),(858,139104060145778),(859,1761385),(863,138553968631923),(868,563017031416119388),(869,1058466322848465038),(871,3547447),(875,1053962164874338334),(878,13208332681418425950255),(892,3318091),(903,3514703),(912,3514711),(913,549472143847866394),(914,1135041810835865715),(917,80273610948638),(925,549456198714441742),(928,1058466873409683661),(934,1085494517279621265),(935,3514715),(942,549465545972727846),(943,14161445043),(944,3416427),(945,4501469454986541129742),(947,4501442453181932240922),(948,139103993348210),(950,139102516641906),(956,517946946456313882),(957,2072817),(958,119850391560219),(960,3449203),(962,409860003831472150),(963,1067473522573025395),(966,563003285842886688),(968,8255332382),(974,14020088508102268911676),(975,1080990361922691111),(978,11437373171306787553299),(979,1135039612819210412),(983,1085481323206942862),(988,29319845682389375690997777),(1004,990912328974811250),(1017,80273610948662),(1019,80273610948666),(1022,4219253741612034072489199617171478),(1029,132505983885488),(1031,563012083009585200),(1042,539804122121347718079146352662),(1043,98967590600758),(1046,16174620787),(1049,12986944727088460570656),(1050,1040455768401371274),(1055,4501487471584208085018),(1084,91282533493025986486591502),(1090,927840490828922958),(1094,139103389237362),(1096,6774919088359793276237139554197518),(1100,108202661326189092844003375),(1102,12987070831177367224352),(1103,14496997490),(1107,1135041810433212531),(1111,8486466158589753491595),(1114,4501523500381562552346),(1124,15570739314),(1126,4612235521361185693788),(1129,27716902971),(1141,1035941169831927838),(1145,11142342353119804121105),(1151,549502933931802674),(1152,15503917257),(1153,1035947767907999771),(1159,9298167939318281404446),(1160,1080943081916342302),(1163,1058466873409683663),(1167,9298239935891034996766),(1171,11142297321521979711530),(1174,1139534965304385650),(1178,15705260155),(1180,986407080079573106),(1182,1360145914559447054),(1184,118211795402866),(1191,499761),(1196,12684591162),(1198,134156593594569),(1199,12684591134),(1200,3514721),(1203,896339319089083022074815307806),(1206,3449143),(1207,108207494967626950399967279),(1209,85221144477754),(1211,16913219707),(1218,1139531116141191322),(1224,36876480731300742438445082),(1228,132505044066449),(1229,9298240006267967348906),(1232,3547439),(1245,10551893420373096783894),(1246,8671005660219488985293),(1259,129207784521866),(1265,72846340956976084891861126),(1269,119860592492571),(1273,1040445877024596103),(1277,1035947767102824487),(1279,1135037413930401964),(1282,1040455773166624934),(1283,11142315338119445266446),(1284,11585118260682304167978),(1293,1612398074918617126),(1304,1135026959375114270),(1307,139102986403949),(1309,111829918476942290041921591),(1317,12617969311018801094687),(1318,3449191),(1323,12987070831177098764368),(1328,14497259701),(1329,1769577),(1341,1998953),(1344,132506990739601),(1349,4612194984015730008106),(1351,1058466322915647686),(1353,79168461332495),(1360,563003285842837578),(1363,1053968764360220730),(1365,932325396946477110),(1366,132506990739625),(1368,1053968764360220726),(1369,12765709902292852490266),(1371,129207382007947),(1374,1072128614883190179116829851662),(1377,1040449725517127830),(1380,262466865186225991416331452422),(1382,12322934001327489499150),(1385,94904624852840169098043423),(1388,14630739998),(1392,10551929453568162258958),(1394,86446239531406310368337942),(1396,1008919572671488015),(1398,9298140911124588765262),(1400,100949475365906288218857546),(1401,8634058125577939419334),(1402,11437499272096421175334),(1407,118761685926023),(1411,981902372550991895),(1413,1900633),(1414,860249),(1423,32040297801453765893636102),(1424,132506252345520),(1426,12766061198457352970266),(1430,91277847448039477437923375),(1432,1612398074985766950),(1435,15503917225),(1438,827010140613364059372920627214),(1444,13356465095208189386826),(1448,16175128665),(1449,1139531663614886033),(1454,12684951582),(1461,1035951066040360999),(1463,1049453076279795854),(1464,9298244509316563935374),(1469,16175005865),(1471,13355929156955920621615),(1472,282280555275775397087943393298),(1473,1085481321260785806),(1479,16175128792),(1481,16980312277),(1484,113259361722383),(1486,132506722099345),(1487,262473514573395310948597170186),(1495,1135039612953428137),(1496,10551749296938616569873),(1497,1612416766616059942),(1503,13651612998738408783922),(1504,98967590600762),(1513,98967590600734),(1514,132506722107537),(1517,13208386729564038815782),(1524,12322785372643577421855),(1530,986401578494771278),(1532,111829881506892948957519927),(1533,1085496717980950733),(1553,132503232192542),(1557,108202698242195238399959087),(1568,10551893420373029634070),(1569,1085497266461343889),(1570,132506990542993),(1571,127558852821160),(1573,1058466323049865370),(1577,129758144512172),(1578,1745046),(1581,130306826453197),(1583,129208119345182),(1585,111834530685453043344760882),(1586,139103993299117),(1589,118758598426769),(1590,16980344941),(1591,9298240006262598221958),(1600,1712329),(1601,7674777890850203615367),(1603,1080943078694838302),(1609,1035941169227751463),(1611,15704481907),(1613,132506655146152),(1614,128646484713515),(1618,13356510174086020554794),(1632,109412398870107956040917039),(1635,1139543212648169617),(1640,106390084321065885076029457),(1641,1058466322915647623),(1661,13356465085861937504303),(1662,6288294709540321106910483858055195),(1664,15704481822),(1667,15704498299),(1669,16913350779),(1672,10552672585443788980238),(1673,131953543487632),(1674,113253590360079),(1682,927820694585720865),(1687,648550235332927503),(1693,1417361),(1701,1135026961186545691),(1716,12617851025),(1717,100949475365906288218857486),(1718,1058466873409659027),(1736,109412398910643651826237482),(1744,8892389103801726271518)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2255201 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc6416181bf13ad 0x4ac1918acd17d2 0x53c09184d513d6 0x2c1984043803a) (w 0x131418c83cb13ae 0x14044478aed1566 0xbac43f85f90e9e 0x10c39d8c4115d2)) (q (w 0x3f42fc86910e1e 0x4004814900d2 0xe4280801d0052 0x2e14180130042) (w 0x6c18c805906cd 0x47c08d8a07032e 0x4dc28c8119029e 0xe12009c5ef1342))) (q (q (w 0xc18c871503ae 0x2140b382410036 0x1cec41f807b0116 0xa62fc872101fa) (w 0x7428c846b0026 0x36c09b800b0042 0x403480090292 0x1efc33787bc8027)) (q (w 0xe041c283b10c12 0x6c2ab8319063e 0x21403f81670482 0x20fc014807b0116) (w 0xa607e85190e76 0x5fc11982310299 0x240a480130052 0x74005802100d2)))) (q (q (q (w 0x4e000813701b6 0x202c161844b00c9 0x124c248819f07d6 0x6c32583190e2e) (w 0x281c10a8191032e 0x47c08d838b00ae 0x3f428c8119029e 0x26842fc8721026e)) (q (w 0x11ac00481490bde 0xd9c05d8bf48053 0x8cc3a6801b0632 0x2e6404580850482) (w 0x1cec41f8c4100f6 0x7407e85190052 0x1a4409b800b0042 0x240a480db0bf2))) (q (q (w 0xa6009800100d2 0x89401cc18f03a1 0x196432586b90e96 0x281c0ae81ad032e) (w 0x53c095838b00ae 0x17bc4d0813701fa 0x240a485f50ec2 0x2e6414684de8087)) (q (w 0xa4021873b0cbe 0x146406d81370026 0x240a4806901fa 0x2c2d080210002) (w 0x14040064013803a 0x7cc5fd8064801b 0x841ae40298a02 0xa400a80130016))))) (q (q (q (q (w 0x2c0108013001a 0xc645a481588017 0x6a40dd886903f2 0x3043b084af096a) (w 0x35a4354400d8bea 0xe6c4ac84b516a6 0x218c0068d071a16 0x203c4ac814a801b)) (q (w 0x85405b848701da 0x2ec1c283870866 0x25cc17389f3012e 0x362358863001a) (w 0x4bc1b384431201 0x17e43878acd0632 0x217403480090292 0x4005885b0fea))) (q (q (w 0x10e14180138232 0x12d41278d690541 0x342c019839b12b2 0x3454021873b1a0e) (w 0x1a407e800d10aa 0x1ecc01080090292 0x74005885b02ba 0x8542c6400d8002)) (q (w 0xa3430282a50a62 0x126c36485650bc6 0x1dcc005885b0ae2 0xfe2019c5ed0f2a) (w 0x25641118d691a76 0x216449a803310d2 0x840048865001a 0x218c42d815d0f66)))) (q (q (q (w 0x1fda006c0010016 0x194020805b006e 0x5440d483430c76 0x2bca019c2330e9a) (w 0x1061d88c43064a 0xb1416681891881 0x292c02088550932 0x1ce434887210586)) (q (w 0x24d42f685f90bba 0x2d44119803310b2 0x52403480fd001a 0x1fd442e80210012) (w 0x442d815d0f66 0x1cea006c01d0016 0x52403480fd0026 0x345414180010012))) (q (q (w 0x84006849d10aa 0x4e00e800b10ca 0x7ec07480df0225 0x92019c5010662) (w 0xcc1e586830586 0x240a4806901fa 0x1ecc280806f0692 0x2c000885b02ba)) (q (w 0x5e2012c021001a 0x94309897712b2 0x442d815d0f66 0x2164010800d0a02) (w 0x4ba012c00b0026 0x47456683b9088a 0x3f42fc873b0e1e 0x215468a82ab0506)))))) (q (q (q (q (q (w 0x21940098859004a 0x2174004814900d2 0x4005885b0fea 0x18cc0084013803a) (w 0x1d3401480150a02 0x8400680130466 0x442d815d0f66 0x6010808d0016)) (q (w 0x213464e8a8b10a1 0x2362005cab11096 0x58c0cc88c10d02 0x2c121899119fa) (w 0x26842f8896d03aa 0x15bc13f400b8bde 0x75442484b9001b 0x4e000800b0023))) (q (q (w 0x9fc3e08b530b35 0x6644c288f3096a 0x264467e81190f3e 0x25b40ea80130486) (w 0x2c2f789a10be2 0x4e06d810d0002 0x4f41e380910339 0x1e7c0cc8c930046)) (q (w 0x33f408f816316d6 0x4c00882431322 0x25b4469873903aa 0x188c2f789a10be2) (w 0x406d810d0016 0x66409c401188d6 0x240a48069020e 0xa4c23386e48027)))) (q (q (q (w 0x22c04280cb047a 0x1e14569865f03da 0x21043be857d0972 0x19b40ea88490fe2) (w 0x17c44b680130bde 0x27ec67e40158002 0x54121899115a6 0x2c31180130022)) (q (w 0x17bc4b689a10cda 0x75406d80010be2 0x2aac641400b821a 0xd9c1fb83ab0fe6) (w 0x2ea008c0050926 0x8540088101012e 0x33042af83090632 0x52402e88510ae2))) (q (q (w 0x17d43b0800b0bbe 0x23cc3d888431092 0x7408681d5109a 0x36c28185ef1342) (w 0xfdc12740158002 0x54111888d0d5e 0x4281801d0016 0x230433888d8802b)) (q (w 0xbec14c88ce8043 0x87410c827504f6 0x5940108b2d0332 0x1b5413b4023823e) (w 0x238c22e80b31412 0x75401188110bd6 0x25b42f68795021a 0x17bc33689a10be2))))) (q (q (q (q (w 0x22c2db811b01fa 0x742fc869115c2 0x9fc65284908047 0x86417d4025896a) (w 0x940114029843a 0x75400a85b70232 0x2c2ef8149021a 0x1d842fc8691003a)) (q (w 0x406d85030bea 0x8e01088d4802b 0xce0ea86b30716 0x8c020c5771659) (w 0x20fc32f8167051a 0x17bc4d08033029e 0x1acc054402380d2 0xc9a019c1d5029e))) (q (q (w 0x1bec00d819f055e 0x18dc02087150e06 0x90414680030786 0x197c045808502ce) (w 0xcc620873b107e 0x5403480fd0046 0x17bc34887211342 0x11ac2ef81490bf2)) (q (w 0x43406d80010a06 0x197a001c01d0016 0x15f43c2883f0386 0x36c3be88410fe2) (w 0xc00e800b021a 0x20044528670802b 0xce09184d51a96 0xa428585090a3d)))) (q (q (q (w 0x59c2f88a4d0042 0x22b2010c1d50eba 0x8445d88e300da 0x52407c826d010a) (w 0x16dc317883f02ae 0x862fc86910066 0x229467e808b0051 0x135459681990d66)) (q (w 0x7544818123023e 0x17bc4d085f112da 0x20fc11b86ae8067 0x140c00a80210066) (w 0x2c08680db0002 0xa4a00ac003003a 0x23540c78b7f0aea 0x117402087490dca))) (q (q (w 0xa344d087610c46 0x1cec0b382390482 0x197c2f785f50046 0x1a406280fd107e) (w 0xc00a80090292 0x36c000801d0016 0x10141ef4003821a 0x2362005c5d10b9a)) (q (w 0x220200ac8a900da 0x10fa010c07b0a96 0xcac1c782c308b6 0x5041b8864b0e0e) (w 0x3c40a980f9001e 0x17c43c085f90e1e 0x8e08f85ef1342 0xce26c8c9304e9))))))) (q (q (q (q (q (q (w 0x52423585530045 0x14142cb803301fa 0x17c44b682430006 0x43a011c001003a) (w 0xa346b482a5044e 0x2ec40ab87790f6e 0xc2cb802301aa 0x14142fc8691003a)) (q (w 0xa744cd40238002 0x72c3b18215054a 0x27ec13a8cfd02a6 0x25b400e81231206) (w 0x14142f789a10be2 0x522021c2430002 0x10c31785b70622 0x17e434880030046))) (q (q (w 0xa0401489268047 0x221c441888b00af 0x1ec045854b0066 0x47c12985af09b2) (w 0x26842f8896d0232 0x1d0405c40598bde 0xfc422185b5092a 0x16dc07881491272)) (q (w 0x17e434880590c5e 0x13f435b851e80b7 0x3e4583864b0e96 0x27ec48185f1149a) (w 0x17609188010002 0x16bc13a808b00ad 0x13544fd88a500ba 0x25b4091811f1206)))) (q (q (q (w 0x42f789a10be2 0x17605e887e80af 0x172037c1690309 0x66450d408d81aa) (w 0x23415e80a98222 0x1ec042814900de 0x16dc07880f301f2 0x15c5d8862f02ae)) (q (w 0xc2a9802300b6 0x29342fc8691003a 0x1212011c0010be2 0x15ac10a80b918d6) (w 0x33f40a981cb0ec6 0x268400181190086 0x22ec1e087bd0bde 0x13940788505116e))) (q (q (w 0x2dac09c81490486 0x42f8896d003a 0x22042cb831080b7 0x13940a4805b01aa) (w 0xc28282430272 0x8c5b585f112da 0x15a02dc001003a 0x15e2a9800100b2)) (q (w 0x3c403d82b50291 0x18bc0ab85b71102 0x1ef402d805701aa 0x8c45b88bb0782) (w 0x7400185f90d22 0x2cf41e340238002 0x1df42cb883d0d26 0x181a02bc01d0232))))) (q (q (q (q (w 0x298421e8b93114e 0xa2c0a480598536 0x1ec2f485971082 0x55c41e87b101e2) (w 0x15c06a8bb10c5e 0x1ce4348870f0e9e 0x1414469801f0bf2 0x1fc4000801d0aa6)) (q (w 0x1254180401f909a 0x4619c80110922 0x4441e815b09b1 0x117c0a485ed0e72) (w 0x1e2008c1190efa 0x55c3d8807b0032 0x17e419c86911762 0x15e00e82b3107a))) (q (q (w 0x17a414e876d0535 0x20f403d8a9310a2 0x7406a81b100da 0x4402b88411086) (w 0xc421801f003a 0x15c42083030046 0x8c421801f0022 0x443178003003a)) (q (w 0xc0118843003e 0x4a008c283003a 0x1a0a009c01d081a 0xb9436582c3061e) (w 0x320409d8076803f 0xd9c22180e1007e 0xc6409784930922 0x221c3e08391159a)))) (q (q (q (w 0x1a40a488c111aa 0x1c3c2f6877302ba 0x46400080090bf2 0x9ac3594023829e) (w 0xfdc0b8405b8332 0x142a58c4b012e 0x16c3e080230b2e 0x3f408c814f0716)) (q (w 0x4c0ae80690292 0x17c44b6801d0006 0x8e00080110012 0x1bc36a81b904ed) (w 0x9cc3d2823908ba 0x221c3fc8c9304ea 0x31042f88a4d12da 0x21404585f90d22))) (q (q (w 0x7c03bc0fd0e76 0x74011873b00f6 0x400185530026 0x1a4004814901fa) (w 0x53c02d401f8022 0x8e004814901fa 0x2ba40378a1b0d95 0x1cec03d808b010a)) (q (w 0x13945b582410046 0x25b45268013003a 0x154c00f88b70be2 0x52407e80010006) (w 0x7e00880690012 0x72046c0130021 0x3f40a7890300b6 0x25b400f80690292)))))) (q (q (q (q (q (w 0x400880090be2 0x10cc5b78064812f 0x2de2f4801905ea 0x1cec03d815d0f82) (w 0x1a4004814901fa 0x1260f780488177 0x6e4285828705f6 0x59c11c806f082a)) (q (w 0x66413a82730f4a 0x1dc04580850176 0x23404b873b003a 0x17bc4b68a4d1342) (w 0x400185530be2 0x1a4004814901fa 0x6e417d40778022 0x9cc3ae806f039a))) (q (q (w 0x22c04280290482 0x293400e84e516d6 0x17c4046873b12da 0x22cc45b88bb0256) (w 0xc2a9801f00ee 0x240a480fd0002 0xe141801100d2 0x5243dd81eb13d5)) (q (w 0x4608c80fd04a6 0x2304340802511b1 0x33f40b189fb0332 0x264412181190246) (w 0x26842f8896d03aa 0x42fa87610bde 0x2e6400885ae803f 0x94c35988a88023)))) (q (q (q (w 0x123a03bc11902a6 0x6a419684430062 0x2dc40f2814904ce 0x2b94012807b0bbe) (w 0x48c00880770b5e 0x1a440ea85030232 0x42fa87610bf2 0x278a008c01d003e)) (q (w 0x8544a082c31766 0x1ec3ae81110392 0x1f043db80f10292 0x18bc2db815704da) (w 0x4441f80d51762 0x29342fc869103aa 0x7400f80010be2 0x19640da80e28023))) (q (q (w 0x1fe4596823904e6 0x25b444380331926 0x26ec2f789a10be2 0x16bc04585f90d22) (w 0x75400f812300ee 0x15bc3fe40318002 0x1dc01883b11886 0x7c00081d50246)) (q (w 0x1b414940318466 0x14841618110811b 0x6dc04688a910fe 0x1ae436f81ef044a) (w 0x21429b875d0bbe 0x9b4078814900f6 0x16dc0ab81670472 0x20fc06a865f0c5e))))) (q (q (q (q (w 0x7c008809f0062 0x17e42f88691149a 0x75400085030b42 0x8045494011803a) (w 0x745038bdb0d26 0x136404381028063 0x46c3258707064e 0x1fc44228123023e)) (q (w 0x75442484b9069a 0x7dc41e408d8002 0x66c04680d5006a 0x15bc52689a10062) (w 0x12e42f885ef073a 0x212400e81d51562 0x191a018c0010022 0x127c25083990cde))) (q (q (w 0xa3c0ed825b0b46 0x85c07d82d50cb2 0x21e42d78a070bb6 0x212400e87b11526) (w 0x1e5408f87f1108a 0x26842fc86910bda 0x9240ed408d8bde 0x1b1411281770522)) (q (w 0x196423381950d72 0x54c07d8879140e 0x46c08f87f11092 0x17bc4d0845f0292) (w 0x17d43b0802510a2 0x1df40ea81190002 0x2e0c44f8826812f 0x20f403d89990886)))) (q (q (q (w 0x25c4dd85af04ce 0x94428808d013e 0x17e42fa86910ec2 0x4643be845f0292) (w 0x740ea80010b42 0x55a046c0310022 0x1a440658259022e 0x17e441f865f0c5e)) (q (w 0x443f88031011a 0x46001810d003a 0xf7c20084030b69 0x6d40bd825f11fe) (w 0x1acc3b18af5039a 0x2c28484fb0332 0x192c233874b0e2e 0x90c07c81530282))) (q (q (w 0x25b408d811f0246 0x17bc4d085f10f02 0x9d42cb89fa8017 0x2a018c01d0066) (w 0x17c44b6803101fa 0x141400e85530246 0x165c007400b8486 0x3542f883110f02)) (q (w 0x141400580fd0292 0x18bc0008011003a 0x2e00080110016 0x293413781b90a75) (w 0xa043ab85f112da 0x22a403b853700de 0x47c12989fb1002 0x3e407981190246)))))))) (q (q (q (q (q (q (q (w 0x54054805c801f 0x1ec2f88a4d01aa 0x5cc2fc869102ae 0x3f40a480f10ef6) (w 0x1a440ab808500de 0x3e400e80010bf2 0x3c00ac55301e6 0x742a985a10002)) (q (w 0x158c5408b98801f 0x177c2d8854b02de 0x80428f403180f6 0x240c4f589fb0f76) (w 0x1fc03780310067 0x17c42d78a4d0116 0x46426c85530002 0x39c03988848063))) (q (q (w 0x2e642218b7b00c6 0x52426c854b0b8a 0xcc02ec5af00f6 0x2934045807f00de) (w 0x154c00085f10b5e 0x46c018811909b2 0x3c00e8123023e 0x18bc00180110016)) (q (w 0x44001800b001e 0x5242ed80868017 0x20f43498371025a 0x46408f877d0b2e) (w 0x1a4428287f1108a 0x3e00e88490bf2 0xec44208b250701 0x20f43d8807b0b2e)))) (q (q (q (w 0x3c06a8bb102ae 0x17e442886910e9e 0x3e00e850503ea 0x16cc28b895d06cd) (w 0x4d42cb8c4b0672 0x117c0a4805d02b6 0x3c00e81190efa 0x4400080030016)) (q (w 0xcbc1f480808063 0x1dec1e4824d070e 0x2c007845f00a2 0xce00880010006) (w 0x52431780570059 0x2c00780310066 0x2e00180010022 0x210c086801f0039))) (q (q (w 0x19742b78160801f 0x73457a81b50ace 0x25b43b181cb04fa 0x2ba429b82070f2a) (w 0x2dac45f85ed0be2 0x740fa859709ca 0x2014459811f0256 0x90c0008505116e)) (q (w 0xc005800f1086 0x8cc6b48484801f 0x1a441468bb10f7a 0x3c00e85f90e46) (w 0x2c42180030486 0x310c69d89fe801f 0x943de82150406 0x2ba403f81d5165a))))) (q (q (q (q (w 0x740a489a10ec2 0x177c2f785f50b5e 0x22dc0018503021a 0x3c09582530002) (w 0x4600588430232 0x7426c80210b5d 0x46409582530022 0x46007800b1086)) (q (w 0x197c00fc94f1659 0x4342f7801d1342 0x400588b71086 0x1ec15840218022) (w 0x2ec40ab81490f7a 0x1a4407880fd026a 0x3542fc862f1102 0x3c0088021003a))) (q (q (w 0x2e001800b1086 0x63c14b400f8026 0x236435c874b044a 0x65c01286590c96) (w 0x83c50389030326 0x4640a780230716 0x754034814901fa 0x17bc4d085f112da)) (q (w 0x400485f50ec2 0x221c18c87ae8023 0x214020801b0f82 0x904146807b0116) (w 0x20fc32f873b1882 0x17bc34889a10022 0x1684086801d0bf2 0x52407e80010006)))) (q (q (q (w 0x2c0ae80690012 0x15241de4011801e 0x6411587a70852 0x1f0411982290466) (w 0x17c44b680231206 0x400e815d00d2 0x464001800f0022 0xa3414340138016)) (q (w 0x9cc03781b9054a 0x220c64982330f4a 0x29344b68b99110e 0xdc17740218be2) (w 0x2e741c180c3060e 0x243e082330762 0x5ec0248286805b 0x6e420a845d0a16))) (q (q (w 0x9cc03781670472 0xb40cc87a504ea 0x24404580850042 0x25b452689a100f6) (w 0x3f42f885ef0e76 0x8603480090292 0x442a9801d0026 0xc000815d001e)) (q (w 0xa341d9400f8016 0x26840ea80230082 0x17c42f7801d12da 0x4645b8069021a) (w 0x1a400e840d0045 0x4005800f116e 0x90c03f80208027 0x4c00e84e50e76)))))) (q (q (q (q (q (w 0x3f400780110aa6 0x2c004814900d2 0xe14180030002 0x3e4079851b05a5) (w 0x16ec1bc400b81fa 0x91411d81ce801f 0x25b42d782750116 0x14d400780f50be2)) (q (w 0x21744b7869d0a62 0x17c452688630fea 0x443088390332 0x16a400585208023) (w 0x4e2b883a7013a 0x85400989590549 0x1fd40a981210ec6 0x17b43b9886310b6))) (q (q (w 0x21840cc85f1149a 0x3f40a485df10b2 0x4400085031072 0xd5c49640138006) (w 0x1ec43480790536 0xda4009815700da 0x177c4a0885905ae 0x216c07880fd0292)) (q (w 0x1ecc2fc86910a06 0x20e400088610782 0xc432801d0022 0x8612b86608027) (w 0x9d4139808b010a 0x4c016c62f0b5e 0x218400e81990022 0x42f8896d1072)))) (q (q (q (w 0x2f02008c00310ca 0x21a44ac82231ad2 0x292c26e88cc8027 0x7ec25f83cb0bc6) (w 0x9d411b8d3b0026 0x17e439088630a06 0x219400085f112da 0x20e4004814901fa)) (q (w 0x216c008815d0f66 0x66400e40138006 0x441c88610026 0xb440e740138006) (w 0x14d4122823b001e 0x6644b782750d3a 0x20e443087f510ba 0x17c4526896d10c6))) (q (q (w 0x52407e8013003a 0x20e443280110012 0xe82007c0010006 0x14c41ac85210586) (w 0xb242e085bf00ca 0xaa442c4011865e 0x20e407e81490bbe 0x34bc43c40138a06)) (q (w 0x17bc4d082150466 0x250400840318002 0x3f400981490bbe 0x2934281885b01e2) (w 0x218441c81990be2 0xc00780310002 0x20e44308199005a 0x400185f112da))))) (q (q (q (q (w 0x4e01082728023 0xd2008c0110039 0xda45ce800b0242 0x1602010c8390fea) (w 0x345421882cf09b6 0x1fd442e802110aa 0x17e4387886310b6 0x1a7417b8531001e)) (q (w 0x25bc43088390332 0x400885f1149a 0x1d401a40218006 0x1fd41b48b9d0016) (w 0xbdc2988aa710c6 0x218441c81990d3a 0x42f88a4d12de 0x35403a81288017))) (q (q (w 0x1fd4010800b10aa 0x44553800f10c6 0x20e407980f90002 0x1eca005c01d0006) (w 0x345403f8531173a 0x16bc00e800112de 0x17c452680110016 0x2f02005c00f0006)) (q (w 0xa9414a829d175e 0x5743d982331a76 0xc42d800f0016 0x118421d87f68017) (w 0x2541f883f505ae 0x219443083c10f66 0x20e407e81491282 0x2c42d801d01e2)))) (q (q (q (w 0x9d2007c0010006 0x11c0cc808b0026 0x18bc2d78011803a 0x21842f8896d001e) (w 0x3e00188390002 0x1340f4864903bd 0x94c359876310b2 0x7400a811902a6)) (q (w 0x443087f501f2 0x154c001885b1072 0x42007c00f0016 0x17c431785af12da) (w 0xc41c800110c2 0x8741a0400f801e 0x1acc3b1824b03d2 0x3452008c14f019e))) (q (q (w 0x4439d807b016e 0x66413a827304ae 0x2c43087f510ba 0x20e4004814901fa) (w 0x216c007815d0f66 0xc2f8896d10ca 0x2152008c01d0002 0x13dc44c851f0402)) (q (w 0xa941468959096e 0x293413a82371a76 0x17b42f8879512da 0x44119801d0332) (w 0x5240ae80fd0f66 0x4430800f0012 0x2c001885b1072 0x7a423381de801f))))))) (q (q (q (q (q (q (w 0x54c3598763009a 0x162008c0f301f2 0x1ec68a85e90172 0xf043d9801102ae) (w 0x2c2a988610fea 0x17e43488865001e 0x3f40a480f10002 0x4e00e80031072)) (q (w 0xe5c0d9866f0291 0x35a42da866b1782 0x167c04e829d0cf2 0x219442e8c530ade) (w 0x155c69d85ed0ee6 0x106c04585e90c6a 0x152c42c803d003a 0x2c42d88610fea))) (q (q (w 0x1ec08c800f0a0a 0x4c31785af008e 0x7200ac0010006 0x16bc00a80219a2a) (w 0x11ea009c0030026 0xc642c983d709ba 0x195c2cb89d710b2 0x1d3c00785050016)) (q (w 0x52407e80010bf2 0x216c00988390012 0x846b540158006 0x240a4801510aa) (w 0x21942fc870f0026 0xc42d800110c2 0x2acc0428ac88027 0x216443481570ece)))) (q (q (q (w 0x742cb81f50022 0x216c43087f506d2 0x3c282800b0aa6 0x17e43a786910026) (w 0x20e407980f90002 0x4406a40158006 0x5442a8011803a 0x20e400088610fea)) (q (w 0x2e00585530006 0xec42988b310705 0x345403f87b3173a 0x16bc03d801d0332) (w 0x21842f88a4d0016 0x4c00188390002 0xa544168bc08017 0x1ecc1198d3b054a))) (q (q (w 0x3c009800b02ba 0xe141800310b6 0x154c008400b8356 0x20e400088610fea) (w 0xa0c005885505fe 0x3f422a8148801f 0xc0c580118006 0x5617980028027)) (q (w 0x5431780430ef9 0x522010c00f0026 0x27ac40080710136 0x18bc3c288251206) (w 0x5401080030002 0xa0c007800b0026 0x561fd8002801f 0x8cc590400f801e))))) (q (q (q (q (w 0x2ac0014021877e 0x2e64123873a805b 0x52407e8003005a 0x74016c00900d2) (w 0x2242018c00b001e 0x1cec48189eb015a 0x3f4001835f1732 0x1c3c01880690292)) (q (w 0x2400585f90e42 0xce00e8001001e 0x27ac056802310b1 0x1cec39086cf1206) (w 0x745cc85f90bde 0x2c01880330042 0x52407e80010006 0x3e00780690012))) (q (q (w 0x218442a80830f65 0x3e141800e8043 0xbca011c62d0005 0x3c001817d0022) (w 0x8c01680030316 0x3c001817d003a 0x8e1af80028023 0x554412813313d5)) (q (w 0x2c00880230026 0x3c0be85f90d22 0x8400e40138006 0x240a4800110ca) (w 0x2e6402d89028043 0x17bc367801d00ce 0x52407e80230042 0x5f40c580130012)))) (q (q (q (w 0x3c00080110006 0x275a000c0150016 0x152c1e283f70a0a 0xe00283391896) (w 0x1a8c48785a70ac9 0x9f4152829d12be 0x1e543b186b3042a 0x19d2005c7e30bda)) (q (w 0x5c007c0930c6e 0x344435185648023 0xec46218cc70ade 0x2c10a827d0fce) (w 0x7400887630d66 0x1f4c3f187db024e 0xda400080c90f96 0x17b43ca85f90d22))) (q (q (w 0x199413c400b813e 0x249c05982190052 0x9d412b82430502 0x7402d819904e6) (w 0x1f8c3ed87e7024e 0x43ef87cb0fa6 0x29342f786cf1342 0x43e940138be2)) (q (w 0x159413d8274802b 0x15bc3f586a30332 0xec46218cc7003a 0x400987e30466) (w 0x17b43ca85ef0d9e 0xc0058553002a 0x165a001c1190002 0x312c1e585d109ee)))))) (q (q (q (q (q (w 0x3fc58f8bf88017 0x2b0c003854e8027 0x146407880130292 0x97c01540078486) (w 0x19dc27d80930b9a 0xbc2ab83c30e96 0x9c413a81af032e 0x494093801d000e)) (q (w 0x2fc121800b0fb6 0x1b3c2a980030a32 0x17c43c085ef0cda 0x1f2c1b4809f002a) (w 0x42001c0010232 0x192005c0470192 0x10cc19680c3007e 0x8dc121862903ca))) (q (q (w 0x85403d800b04ea 0x7540cc8b2d0d66 0xda404f8015003a 0x43f187e50f96) (w 0x131a008c5030232 0x9ec121895f07ce 0x2c13a8041046e 0x740ea81990d66)) (q (w 0x1f8c28180110fb6 0x542f786cf1342 0x1f743e58369013e 0x5e00080030fca) (w 0x119c112804f1b21 0x282434d817b0d76 0x8401287ea8043 0x65c136869f03de)))) (q (q (q (w 0x2c49e8a07035a 0x19b44d083690192 0x27c2fa87610bde 0x43e587df0232) (w 0xba011c01d03aa 0x82014c5ef0cda 0x8dc067824304aa 0x281c0d681970052)) (q (w 0x17bc33689a1127a 0x17d43b085ed0f2a 0x75400087cb0fbe 0x19d40494021803a) (w 0xa440c981970d36 0x2824367869f04ea 0x123a015c66d03aa 0x12bc015824307d6))) (q (q (w 0x8403d80470376 0x1d842f780250fd6 0x43e587df0bea 0x46400a801d03aa) (w 0x540118369013e 0x522010c0010fca 0x8e27f81a7140a 0x11cc5bf85a70cd5)) (q (w 0x5ec011801b031e 0x1d2435e81ef044a 0x65c13686630d3e 0x24f450381ad0322) (w 0x19b44d083690016 0x1f7c2fa87610bde 0x146400087e50f96 0x2e00e8127024a))))) (q (q (q (q (w 0xbec12187490071 0x6b40cb80290cc6 0x17bc4d0893d140e 0x1f2c3ef85f50ec2) (w 0x6e00e81270002 0x10241a882f90c7d 0x22741d384c70aca 0xa9414e895f0d46)) (q (w 0x85413d82430472 0x3c0cb820d04ea 0x740ea800b0036 0x843ed8125024e) (w 0xc3f280170a32 0x1b3c4d085f912c2 0x542f687950bde 0x1f743e58369013e))) (q (q (w 0x125433540038002 0x2a3c1e283871ada 0x1e1c17a400b8d96 0x149445a81cb0ad2) (w 0x1b743f180bf05c6 0x293400e859709ee 0x1f4c19c85530be2 0x2c007c2c30002)) (q (w 0x2e00180010fba 0x1b8423f809d03e1 0x159c14983190ade 0x73412e87e70ada) (w 0x22d457a81f50396 0x1f4c3ef85050ef2 0x43f1801d0332 0x3a439540158c46)))) (q (q (q (w 0x19418282dd0a9a 0x10cc07885e90706 0x15dc3b1401788c2 0x543b6801700f6) (w 0x1b3c2fc874f053a 0x742f687730bde 0x563b380010fc6 0x2e7c5c081d31169)) (q (w 0xbe42118401019a 0x243c559889d098a 0xda400a87eb0d46 0x154c2fc89610e9e) (w 0x1f743b387d30fbe 0x74001800b0fb6 0x74c35940158002 0x10041c08b9f00f6))) (q (q (w 0x13141c382f90632 0x1a8c4878ab3113a 0x9d4121816d0fd6 0xda43f18199002a) (w 0x1b3c2fc89610e9e 0x1f4c3ef85530bde 0x2c3ed87dd0ece 0x56000801d0006)) (q (w 0x31c07b83cd0291 0x17fa003c0f1000e 0xf74550825d0486 0x5ec37c84670652) (w 0x9c40cb81af04ba 0x7340e9800704ea 0x2fc3bc8243116a 0xda400e80150a32))))))))) (q (q (q (q (q (q (q (w 0x17c43c085ef0d9e 0x1f4c3e587df0aa6 0x2c3ed87dd0ece 0x1f8a003c0030002) (w 0x1f4c2f789a10082 0xfdc0e2400b8002 0x8dc28a81bb078a 0x36416340158002)) (q (w 0x6ea00bc7eb0ade 0x7ec31483f7078a 0x5400b8b7f09ee 0x197c11b828d0016) (w 0x43e98991107e 0x43400185f50ec2 0x131200ac007003a 0x71424483cb092a))) (q (q (w 0x281a00dc0010fb6 0x188403d86650326 0xe1c17c84010702 0xe9c14884c50632) (w 0x1fac3518ab3113a 0x8dc11c828d0036 0x1d9c4c8883f0cbe 0x1f2c3e987dd0fb6)) (q (w 0x25843a780010fbe 0x4342f789a10bf2 0x1c0018015003a 0xe1c66980988007) (w 0x152c24884950cd6 0x2442003c339000a 0x12542d9866b171e 0x17441e5891718b6)))) (q (q (q (w 0x15b42b484f70a0a 0x1e0412188b50396 0x5619c87d30be2 0x14c48885fd0c8d) (w 0x1d6c29d401b98be 0x19ac32985a10436 0xe1c17b8abd0ec6 0x2a3c28f86dd00f6)) (q (w 0x3c0cc84f70d96 0x6c3f587cf0b2e 0x46400a8c5f0fc6 0x17c452685ef000e) (w 0x1e00087a90fbe 0x1d8400e81d50049 0x43e981190bea 0x259c27c862a801f))) (q (q (w 0x5c26940158fc6 0x7434f8015015e 0x19b4121800f0fd6 0x1e042f687730bde) (w 0x1f4c2fa87610be2 0x321a00dc10d0002 0x1f4c3f18b2d0ef6 0x111c32a40238002)) (q (w 0x524332866b0c8e 0x177c10b821b014a 0x1f8c2818b2d0d66 0x28243e587df1342) (w 0x19b400087d303aa 0x20d40f240258bde 0x2dfc2af84f70632 0x740ea8025002e))))) (q (q (q (q (w 0x46400d800f0fd6 0x1f4c00285f50ec2 0x1f74003810d0f52 0x1f3a007c0030002) (w 0x20d4266401b9322 0x2dfc2af84f70632 0x145435a81d50ade 0x197c0118237051a)) (q (w 0x17bc4d0801d107e 0x1f4c00285f50ec2 0x6f426940058002 0x9400b8b7f09ee) (w 0x6c00287eb003a 0x1ea4003810d001e 0x1dcc00087d30fba 0xc2fa87610bda))) (q (q (w 0x150424a8c6c800b 0x24443f38c870cd6 0x1e3bd85ed0ee6 0x19461183150b81) (w 0x45408980ed01d6 0x110c000841b01e2 0x1e0008006801f 0x8e0738c231b41)) (q (w 0x50c1c38443026a 0x1fac351890f113a 0x17e44b0801d000e 0x400287db0fba) (w 0x15bc32240258006 0x66411f86dc8057 0x29343f1896709f2 0x1f7c2fa87610be2)))) (q (q (q (w 0xaa016c1d50f96 0x11cc47f855f0bc6 0x17d43b0849508de 0x19ac3bd89108057) (w 0x1a7c14681d50056 0x1f4c2f7866d0486 0x6f43f3402b8002 0xac3f58cd1002a)) (q (w 0x90c00d801d0d3e 0x19b42fc896109fe 0x1d842f887810bde 0x1f6c3ee87d30bea) (w 0x6e08680010f52 0x75459680a50d65 0xac02f87e28057 0xe9c0a18443070e))) (q (q (w 0x1c3f586a3113a 0x94086801b003a 0x1f4c3ee87db0f52 0x26842fc89610002) (w 0xa0c00280030bde 0x1600087d08007 0x7f418640038006 0x11141c883c70596)) (q (w 0x9c1764007888e 0x1c0a48115087e 0x1f8c3eb83770886 0x1dcc2fc89610e1e) (w 0xbc200dc0f10bda 0x2c2c17040258172 0x30ac07f85310aae 0x1fac01281490f4a)))))) (q (q (q (q (q (w 0x6c3f38bfb0ef6 0x1f7c282855308d6 0x25843eb80890f96 0x9d42f88a4d0bf2) (w 0x1e442f786cf0486 0x43f181990fa6 0x314c2b7809c8037 0x125c10f83d10892)) (q (w 0xddc1e3890f092a 0x1f2c3ef87e70ce6 0x17b43b9870f0fc6 0x17e44b087db1066) (w 0x9600087d70fba 0x20b43428d3b17a5 0x1e341c984430f52 0x9413087eb121e))) (q (q (w 0x9d4078801b0fb6 0x6642f782430d9e 0x1f743c887d70fc6 0x428287cf0fa6) (w 0xf445e9401b8006 0x10f2012c58302ea 0x14ba013c3f3008a 0x2bfc35683cb177e)) (q (w 0x2adc0138c6f05d2 0x962f88781004a 0x9d430580290c1d 0x1c3c3e587df043e) (w 0x1dcc2f786cf0bf2 0x2f4a013c4430bda 0x94518858318ca 0x125459b80270292)))) (q (q (q (w 0x19cc1bb83c70886 0x90c3ee801b0fce 0x1f3c2fc89610fa6 0x43c880030fae) (w 0x1afc6318c9a804b 0x17c43c080250ef6 0x6c3e987910486 0x28dc2a3401b8002)) (q (w 0xa343058531123e 0xf1c1428443092a 0x19cc0ea824306ee 0x1f3c3e987d70fce) (w 0x17e44b0810d0002 0x17b43b985ef0cda 0x1f7400d8c970006 0x5401640258002))) (q (q (w 0x17c43c0824303b6 0x5664b85f50ec2 0x1f4c00a882d1935 0x43427f80250f9e) (w 0x52200dc0010036 0x1a0a003c251000e 0x1e9403780ff01ba 0x66416588990112)) (q (w 0x29342f786cf0aa6 0x6340a480258be2 0x1f8c3eb87d30506 0xdda013c00118be) (w 0x9c56c80298bfa 0x9e00087e70fae 0x1c3c4b08773000d 0x17e42f68377074e))))) (q (q (q (q (w 0x9c1f787eb121e 0x1f5c3ee87e70ce6 0x462f87e30aa6 0x308c151829e800f) (w 0x9e000858701ae 0x2e4611880b0e81 0xb0c29884391192 0xfc427b86dd0a3e)) (q (w 0x293401281490bbe 0x1f4c01383ef0be2 0x317c3f181990fae 0x422013c0010f9e) (w 0x524298806b155a 0x7d427b88990a3e 0x1f8c0cc87d70b0e 0x2b642f88a4d18be))) (q (q (w 0x1024068402b8002 0x15bc28f856109fa 0x8cc5ea85bf0a62 0xe1c17c83930f52) (w 0x1fac4878a31113a 0x1e5452688330056 0x17e42f685f112c2 0x1c0138ad90fb6)) (q (w 0x154c62f87e30332 0x1f5c3ee87df0f9e 0x340401440078002 0x282408540278002) (w 0x101c17e821d0432 0x247c29c866d0942 0x1f7c2f783770cd6 0x1fac3f381d50f96)))) (q (q (q (w 0x1f9c3e98d01004e 0x1f5c3ee86730002 0x1f62013c001021a 0x140c1ce8319028e) (w 0x1f4c0ea85df09ee 0x468085f912c2 0x1e94047803a8053 0x66404486b301ca)) (q (w 0x1f2c3ef87e311d6 0x25840ec85ef0d9e 0x33ea015c7d70bf2 0x52401581bd002e) (w 0x11ac3bd87eb0052 0x17d43b087cf03aa 0xa60008d010fa6 0xa7414f8c23045d))) (q (q (w 0xe1c62287a88057 0x1fac51883a70f72 0x1b5c232856f0056 0x75401380290fb6) (w 0x1f743eb8007021a 0x400d87cf0fa6 0x412001c0050006 0x7540ed80d3051a)) (q (w 0x2232002c243003a 0x522003c6af0ebe 0x28c108401b8012 0x71c5314027814e) (w 0xa62cb87d71856 0x6c00485050962 0x1052015c0010fc6 0x14ac3b484f714f6))))))) (q (q (q (q (q (q (w 0x740cc802b005b 0xc2f88a4d0fc6 0x2c2015c0010506 0x14d429985570caa) (w 0x30ac0478af50f4a 0x295c025801d0332 0x1f5c3398d6b15e2 0x1f2c00485050ae6)) (q (w 0x1e5439c87e30fbe 0x29342f786cf0bda 0x1f742fc870f0be2 0xbe3f587e70036) (w 0xf1421984131ad9 0x2a3c03d8763190e 0x13dc36e82c30d96 0x7401287d70b2e))) (q (q (w 0x1f8c3e9802b005e 0x6c00085f1149a 0x1902015c2830006 0x28ec2f1895f00fa) (w 0x188c3ed87dd0036 0x740cc802d005f 0x16b2016c5f10f02 0x57c29a8221073e)) (q (w 0xf0c36a869704ee 0x2bd413a80ff0cc6 0x4942f387cf0332 0x90c2618a3b024e) (w 0x1052018c7cb0036 0xbd4629853109ee 0x10cc69d89bd0b3e 0x2c342d640338012)))) (q (q (q (w 0xcc4888c8709c6 0x743f387e30032 0x740cc80250fae 0xb43f586a30062) (w 0x1f4c3f3802b0fb6 0x17b43b987390fc6 0x17c43c085ef0d9e 0xc00d80010fba)) (q (w 0x2fec014402b8506 0x6c2f88a4d0a0a 0xc015801d0506 0x8a014c0010fc6) (w 0x1f5c09a85b30a4e 0x1f4c00d8029004a 0x7400082830fc6 0x3a011c0030056))) (q (q (w 0x349427183af065e 0x57c04f84c9004e 0x3fc31a8c550d2a 0x130c13a812701e2) (w 0x1ce43e580090486 0x17e438789a10bda 0x1f8c00e81990f4a 0x1f6c14185ef0d9e)) (q (w 0x1f743e980230d46 0x6c015877b0fd6 0x192007c0010006 0x4d400c82f50a92) (w 0x7400780250fae 0xc00d82830056 0x3e00087e30fa6 0x44144828d0015))))) (q (q (q (q (w 0x17bc33686cf1342 0x43f287d303aa 0x1e11180068017 0x1fac351801f0f39) (w 0x54643800b000e 0x1f943f1801d165a 0x26842f687950a06 0x1f4c00780db0bde)) (q (w 0x98a008c0010fce 0x86410e82a5051a 0x754596808f042a 0x35ac578804b003a) (w 0x1f7c3f380110fae 0x26843f287e30fba 0x17e438785ef0cda 0x3c06d80030036))) (q (q (w 0xe02008c0010fa6 0x310c00588af068a 0x1ec3d48b710762 0x2cb450382150142) (w 0x1f8c004801d0332 0x36c2f789a10fca 0xc00087d3001e 0xa92005c0110ef6)) (q (w 0x30ac10a85310b7a 0x2c3eb801d165a 0x268452680110ef6 0x1f9406d85ef0be2) (w 0x43e987e3001e 0xeda005c0030036 0x148c48b400f87ae 0x5ac30340118b2e)))) (q (q (q (w 0x12c417a81c70a86 0x242f88781005e 0x7e40d4401598be 0x9a2008c0110672) (w 0xbd41528531042a 0x6425980608033 0x245ae80110ce6 0x17c43c087d30486)) (q (w 0x43f38c5f0f22 0x1814392860a8023 0x16b415285311a26 0x1f9c0088911190e) (w 0x17b45ae87730fba 0x1f4c3c880150d7e 0x462f8003003a 0x317c00480b50016))) (q (q (w 0x2600180010016 0x130c07b81270025 0x1e0400487db001e 0x1f2c28c801b0be2) (w 0x543f582430aa6 0x2c3e98c5f0f22 0x12004c0010006 0x345bf4005896a)) (q (w 0x1dec002800709ee 0x17d43b0810d0fa6 0x1662002c0011a02 0x1afc0108c470a62) (w 0x13dc0de87731322 0x5c2fa876116fe 0x43e98d010bda 0x1d2434c815e801b)))))) (q (q (q (w 0x15404f800d031e 0x5c5bf84f7037a 0x4343ee8519000a 0x1d842f687730fa6) (w 0x24680801d0bea 0x1600580030002 0x362f88781005d 0x2dfc2b7807d0ba5)) (q (w 0x1dec006800709ee 0x1d843e9810d0fba 0x24680801d0bea 0x1e00080050006) (w 0x311c29885770ccd 0x13dc0de80551ad2 0x5c2b28b7f051a 0x1400387eb0d46))) (q (w 0x17d43b987950ec2 0x240868d010bda 0xc00087d30fba 0xa000c01d0016) (w 0xc3800100d2 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z896 := (m.upC 17 0 [21, 49] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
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
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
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
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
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
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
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
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2293 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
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
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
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
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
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
  intro h55 h59 h76 h78 h96 h97 h111 h119 h123 h124 h125
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u14 := (R u78 Z671 78)
  have u80 := (R u96 (R u78 (R u76 Z815 76) 78) 96)
  have u18 := Z883
  have u82 := Z884
  have u92 := (R u124 (R u96 (R u76 Z1439 76) 96) 124)
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u124 (R u96 Z3297 96) 124) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u95 := (R (R u127 (R (R (R (R Z3263 u111 111) u119 119) u123 123) u125 125) 127) u128 128)
  have u31 := (R u95 Z1553 95)
  have u93 := (R u127 (R u96 (R u95 Z1583 95) 96) 127)
  have u91 := (R u127 (R u96 (R u95 Z1586 95) 96) 127)
  have u87 := (R u127 (R u96 (R u95 Z1588 95) 96) 127)
  have u79 := (R u127 (R u96 (R u95 Z1589 95) 96) 127)
  have good : Claims4 f s2255201 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3997,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u82 Z1120 82),(R u34 Z2119 34),(R u124 Z3111 124)⟩,⟨⟨Z309,Z4105,Z309,Z309⟩,Z1464,Z2302,Z3399⟩,⟨(R Z533 u12 12),(R u34 Z1815 34),Z2525,Z3661⟩,⟨(R u82 Z903 82),(R (R Z2008 u111 111) u119 119),Z2776,Z3837⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4020 u87 87),(R u1 Z104 1),(R u1 Z104 1)⟩,Z1201,Z2172,(R u63 Z3140 63)⟩,⟨⟨Z361,Z4123,Z361,Z361⟩,(R u78 Z1546 78),Z2343,Z3495⟩,⟨Z633,Z1866,(R (R Z2619 u55 55) u59 59),Z3722⟩,⟨Z940,Z2039,Z2859,Z3883⟩⟩,⟨⟨⟨(R u76 Z187 76),(R Z4040 u91 91),(R u76 Z187 76),(R u76 Z187 76)⟩,Z1247,(R (R Z2222 u111 111) u123 123),(R (R Z3226 u125 125) u128 128)⟩,⟨⟨(R Z403 u80 80),Z4141,(R Z403 u80 80),(R Z403 u80 80)⟩,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u78 Z2374 78),Z3553⟩,⟨(R (R u78 Z718 78) u80 80),(R Z1900 u97 97),Z2680,Z3762⟩,⟨(R u82 Z1000 82),Z2059,(R (R Z2910 u119 119) u128 128),Z3912⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4059 u93 93),(R u65 Z237 65),(R u65 Z237 65)⟩,(R u18 Z1306 18),(R u124 (R u76 Z2265 76) 124),Z3325⟩,⟨⟨(R u65 Z447 65),Z4162,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1782,Z2453,Z3601⟩,⟨Z830,(R u98 Z1944 98),(R Z2726 u55 55),Z3803⟩,⟨Z1059,Z2088,(R (R Z2964 u123 123) u125 125),(R Z3974 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4003,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1135,(R u34 Z2131 34),(R u124 (R (R Z3121 u92 92) u123 123) 124)⟩,⟨⟨Z316,Z4109,Z316,Z316⟩,(R Z1471 u31 31),Z2320,Z3460⟩,⟨(R (R Z564 u79 79) u91 91),(R u98 Z1829 98),(R u34 (R u18 Z2551 18) 34),Z3680⟩,⟨(R u82 Z910 82),Z2013,Z2782,Z3848⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4025 u87 87),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u96 Z1223 96),(R Z2191 u59 59),Z3194⟩,⟨⟨Z377,Z4127,Z377,Z377⟩,(R u34 (R u1 Z1666 1) 34),Z2358,Z3524⟩,⟨(R Z643 u14 14),Z1875,(R (R Z2641 u119 119) u123 123),Z3733⟩,⟨(R (R Z969 u87 87) u91 91),Z2043,Z2878,(R Z3897 u79 79)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4044 u91 91),(R u1 Z206 1),(R u1 Z206 1)⟩,Z1259,(R (R Z2247 u12 12) u60 60),(R u63 Z3235 63)⟩,⟨⟨(R u1 Z417 1),Z4146,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1754,(R u63 Z2388 63),Z3575⟩,⟨(R u78 Z722 78),(R u34 Z1906 34),(R u124 Z2690 124),Z3773⟩,⟨(R Z1021 u92 92),Z2063,Z2932,Z3917⟩⟩,⟨⟨⟨Z247,(R Z4064 u93 93),Z247,Z247⟩,(R u82 Z1334 82),(R u124 (R u76 Z2269 76) 124),Z3335⟩,⟨(R u78 (R u76 Z486 76) 78),Z1792,Z2459,Z3613⟩,⟨(R u18 (R u1 Z840 1) 18),Z1958,(R (R Z2750 u119 119) u125 125),Z3810⟩,⟨(R u18 Z1077 18),Z2094,(R Z2989 u60 60),(R Z3978 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4009,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R (R Z1154 u31 31) u55 55),(R u98 Z2152 98),(R u63 Z3126 63)⟩,⟨⟨Z320,Z4114,Z320,Z320⟩,Z1509,(R (R Z2326 u111 111) u125 125),Z3465⟩,⟨(R (R u76 Z613 76) u80 80),(R u98 Z1839 98),(R u98 (R u82 Z2577 82) 98),Z3688⟩,⟨Z917,Z2019,Z2789,Z3866⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4029 u87 87),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1227,Z2198,Z3199⟩,⟨⟨Z385,Z4132,Z385,Z385⟩,(R u34 Z1720 34),Z2363,Z3539⟩,⟨(R u78 Z702 78),Z1882,Z2647,Z3741⟩,⟨(R u18 Z973 18),Z2047,(R Z2884 u55 55),(R Z3901 u91 91)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4049 u91 91),(R u1 Z213 1),(R u1 Z213 1)⟩,(R (R Z1283 u91 91) u93 93),Z2254,(R u63 Z3267 63)⟩,⟨⟨(R u1 Z424 1),Z4152,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1766,(R u63 Z2396 63),Z3581⟩,⟨Z729,(R u34 Z1917 34),Z2696,Z3789⟩,⟨Z1032,Z2068,(R Z2938 u59 59),(R (R Z3964 u79 79) u91 91)⟩⟩,⟨⟨⟨(R u78 Z281 78),Z4085,(R u78 Z281 78),(R u78 Z281 78)⟩,(R (R Z1364 u31 31) u59 59),Z2284,Z3351⟩,⟨Z512,Z1799,(R (R (R Z2485 u80 80) u111 111) u128 128),Z3635⟩,⟨(R u82 (R u65 Z866 65) 82),(R Z1982 u55 55),Z2755,Z3823⟩,⟨(R u18 Z1089 18),Z2102,(R u124 Z2995 124),(R Z3983 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4015,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1186,(R u98 Z2161 98),(R u63 Z3136 63)⟩,⟨⟨(R (R Z347 u79 79) u87 87),Z4118,(R (R Z347 u79 79) u87 87),(R (R Z347 u79 79) u87 87)⟩,(R u96 (R u78 Z1540 78) 96),Z2331,Z3473⟩,⟨Z618,Z1852,Z2594,Z3716⟩,⟨Z935,Z2026,Z2799,Z3875⟩⟩,⟨⟨⟨(R u76 Z175 76),(R (R Z4034 u91 91) u93 93),(R u76 Z175 76),(R u76 Z175 76)⟩,Z1236,(R (R Z2217 u111 111) u123 123),Z3221⟩,⟨⟨Z398,Z4136,Z398,Z398⟩,(R u98 Z1736 98),(R u78 Z2368 78),Z3545⟩,⟨(R u78 Z714 78),Z1892,(R Z2671 u60 60),Z3758⟩,⟨(R u18 Z985 18),Z2054,Z2904,Z3907⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4055 u93 93),(R u65 Z227 65),(R u65 Z227 65)⟩,(R u18 Z1293 18),(R u76 Z2258 76),Z3319⟩,⟨⟨(R u65 Z440 65),Z4157,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1777,(R u63 Z2402 63),Z3594⟩,⟨(R Z749 u31 31),(R u98 Z1937 98),Z2717,Z3795⟩,⟨Z1043,Z2077,Z2958,(R Z3970 u79 79)⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4097,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1452,Z2295,Z3390⟩,⟨Z529,(R u34 Z1810 34),Z2499,Z3642⟩,⟨(R u18 Z896 18),Z1991,Z2762,Z3830⟩,⟨(R u82 Z1109 82),(R Z2112 u97 97),(R u124 Z3004 124),Z3993⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3998,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z1121 82),(R u34 Z2122 34),(R (R u124 (R Z3118 u123 123) 124) u128 128)⟩,⟨⟨Z310,Z4106,Z310,Z310⟩,Z1467,Z2307,Z3422⟩,⟨(R Z536 u12 12),(R u98 Z1826 98),(R Z2537 u97 97),Z3665⟩,⟨(R u82 Z906 82),(R (R Z2009 u111 111) u119 119),Z2778,Z3840⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4022 u87 87),(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z1203 u32 32),Z2174,Z3177⟩,⟨⟨Z362,Z4124,Z362,Z362⟩,(R u96 (R u95 Z1634 95) 96),(R Z2354 u14 14),Z3496⟩,⟨Z634,Z1867,(R (R Z2620 u55 55) u59 59),Z3724⟩,⟨Z941,Z2040,Z2871,Z3884⟩⟩,⟨⟨⟨(R Z190 u66 66),(R Z4041 u91 91),(R Z190 u66 66),(R Z190 u66 66)⟩,Z1248,Z2223,(R (R Z3227 u125 125) u128 128)⟩,⟨⟨(R Z404 u80 80),Z4142,(R Z404 u80 80),(R Z404 u80 80)⟩,Z1746,(R u78 Z2375 78),Z3559⟩,⟨(R (R u78 Z719 78) u80 80),(R Z1901 u97 97),(R u124 Z2681 124),Z3763⟩,⟨(R u82 Z1008 82),Z2060,Z2912,Z3913⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4060 u93 93),(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z1319 82),(R u124 Z2266 124),Z3327⟩,⟨⟨(R u65 Z449 65),Z4164,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1789,Z2456,Z3602⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1948 98),Z2732,Z3805⟩,⟨(R (R Z1070 u87 87) u93 93),Z2089,Z2965,(R Z3975 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4006,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1141,(R u98 Z2145 98),(R (R u124 (R (R Z3122 u92 92) u123 123) 124) u128 128)⟩,⟨⟨Z317,Z4110,Z317,Z317⟩,(R Z1473 u31 31),(R (R Z2323 u111 111) u125 125),Z3462⟩,⟨(R u76 Z593 76),(R u98 Z1836 98),(R u34 (R u18 Z2557 18) 34),Z3683⟩,⟨(R u82 Z912 82),Z2014,Z2783,Z3849⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4026 u87 87),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1224,(R Z2193 u59 59),Z3195⟩,⟨⟨Z378,Z4128,Z378,Z378⟩,(R u34 (R u1 Z1668 1) 34),(R u78 Z2359 78),Z3525⟩,⟨(R u78 Z651 78),Z1877,(R (R Z2642 u119 119) u123 123),Z3735⟩,⟨Z970,Z2044,(R Z2880 u55 55),Z3898⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z4045 u91 91),(R u1 Z207 1),(R u1 Z207 1)⟩,Z1260,Z2250,(R u63 Z3239 63)⟩,⟨⟨(R u1 Z420 1),Z4147,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1763,(R u63 Z2390 63),Z3577⟩,⟨(R (R u78 Z723 78) u80 80),(R u34 Z1910 34),(R u124 Z2691 124),Z3774⟩,⟨Z1023,Z2064,(R Z2933 u59 59),(R Z3961 u79 79)⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u14 14),Z4079,(R (R Z272 u2 2) u14 14),(R (R Z272 u2 2) u14 14)⟩,(R Z1337 u92 92),Z2276,Z3337⟩,⟨(R u78 (R u76 Z497 76) 78),(R Z1794 u97 97),Z2460,Z3620⟩,⟨(R u82 (R u65 Z859 65) 82),Z1959,(R Z2751 u125 125),Z3813⟩,⟨(R u18 Z1081 18),Z2096,(R Z2991 u60 60),(R Z3980 u79 79)⟩⟩⟩,⟨⟨⟨⟨Z88,Z4010,Z88,Z88⟩,(R (R Z1155 u31 31) u55 55),(R u98 Z2154 98),(R u63 Z3127 63)⟩,⟨⟨Z322,Z4115,Z322,Z322⟩,(R (R Z1526 u14 14) u32 32),(R (R Z2328 u111 111) u125 125),Z3467⟩,⟨(R (R (R u76 Z614 76) u80 80) u92 92),(R u98 Z1840 98),(R u98 (R u82 Z2583 82) 98),Z3697⟩,⟨Z922,Z2020,Z2793,Z3868⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4030 u87 87),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u96 Z1228 96),Z2200,Z3200⟩,⟨⟨Z389,Z4133,Z389,Z389⟩,(R u34 Z1723 34),(R u78 Z2364 78),Z3540⟩,⟨(R u78 Z703 78),Z1886,Z2653,Z3745⟩,⟨(R u18 Z974 18),Z2051,Z2897,(R Z3902 u93 93)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4051 u93 93),(R u65 Z221 65),(R u65 Z221 65)⟩,(R (R Z1287 u91 91) u93 93),(R u124 Z2255 124),(R u63 Z3272 63)⟩,⟨⟨(R u1 Z426 1),Z4153,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1768,(R u63 Z2398 63),Z3585⟩,⟨Z735,(R u34 Z1922 34),Z2700,Z3791⟩,⟨Z1037,Z2070,Z2946,(R (R Z3965 u79 79) u93 93)⟩⟩,⟨⟨⟨(R u78 Z287 78),Z4091,(R u78 Z287 78),(R u78 Z287 78)⟩,(R (R Z1366 u31 31) u59 59),Z2285,Z3380⟩,⟨Z524,(R u34 Z1800 34),(R (R (R Z2486 u80 80) u111 111) u128 128),Z3637⟩,⟨(R u18 Z890 18),(R Z1983 u55 55),Z2756,Z3826⟩,⟨(R u18 Z1094 18),Z2103,Z2997,(R Z3984 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4016,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1188,(R u98 Z2163 98),(R u63 Z3137 63)⟩,⟨⟨(R (R Z350 u79 79) u87 87),Z4119,(R (R Z350 u79 79) u87 87),(R (R Z350 u79 79) u87 87)⟩,(R u96 Z1541 96),Z2332,Z3488⟩,⟨Z630,Z1854,Z2598,Z3718⟩,⟨Z936,Z2028,Z2802,Z3880⟩⟩,⟨⟨⟨(R u76 Z176 76),(R Z4036 u91 91),(R u76 Z176 76),(R u76 Z176 76)⟩,Z1239,(R Z2218 u111 111),Z3222⟩,⟨⟨(R Z400 u80 80),Z4137,(R Z400 u80 80),(R Z400 u80 80)⟩,(R u98 Z1737 98),Z2369,Z3546⟩,⟨(R u78 Z715 78),Z1893,(R Z2673 u60 60),Z3759⟩,⟨(R u18 Z986 18),Z2055,(R (R Z2906 u119 119) u128 128),Z3908⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z4056 u93 93),(R u65 Z231 65),(R u65 Z231 65)⟩,(R u18 Z1297 18),(R u124 (R u76 Z2259 76) 124),Z3321⟩,⟨⟨(R u65 Z441 65),Z4158,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1778,Z2446,Z3595⟩,⟨(R Z750 u31 31),(R u98 Z1938 98),(R Z2721 u55 55),Z3799⟩,⟨Z1044,Z2080,(R (R Z2959 u123 123) u125 125),(R Z3971 u79 79)⟩⟩,⟨⟨⟨Z300,Z4101,Z300,Z300⟩,Z1453,Z2297,Z3392⟩,⟨Z530,(R u34 Z1811 34),Z2511,Z3644⟩,⟨(R u18 (R Z900 u2 2) 18),Z1997,Z2767,Z3831⟩,⟨(R u82 Z1113 82),(R Z2114 u97 97),(R u124 Z3007 124),Z3994⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3999,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1130,(R u34 Z2125 34),(R (R u124 (R (R Z3119 u92 92) u123 123) 124) u128 128)⟩,⟨⟨Z314,Z4107,Z314,Z314⟩,(R Z1469 u31 31),Z2309,Z3424⟩,⟨(R u76 Z542 76),(R u98 Z1827 98),(R Z2538 u97 97),Z3668⟩,⟨(R u82 Z907 82),(R (R Z2010 u111 111) u119 119),Z2779,Z3841⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4023 u87 87),(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1208 u32 32),Z2179,Z3185⟩,⟨⟨Z363,Z4125,Z363,Z363⟩,(R (R u96 (R (R Z1658 u80 80) u92 92) 96) u128 128),Z2356,Z3500⟩,⟨Z637,Z1868,Z2623,Z3725⟩,⟨Z953,Z2041,Z2872,Z3885⟩⟩,⟨⟨⟨Z194,(R Z4042 u91 91),Z194,Z194⟩,Z1251,Z2224,(R Z3229 u128 128)⟩,⟨⟨(R Z405 u80 80),Z4143,(R Z405 u80 80),(R Z405 u80 80)⟩,Z1751,Z2376,Z3560⟩,⟨(R (R u78 Z720 78) u80 80),(R Z1903 u97 97),(R u124 Z2682 124),Z3764⟩,⟨(R u82 Z1009 82),Z2061,Z2920,Z3914⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4061 u93 93),(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z1323 82),(R u76 Z2267 76),Z3328⟩,⟨⟨(R u65 Z450 65),Z4166,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1790,Z2457,Z3603⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1950 98),(R (R Z2747 u119 119) u125 125),Z3806⟩,⟨(R (R Z1071 u87 87) u93 93),Z2091,Z2971,(R Z3976 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4007,(R u65 Z29 65),(R u65 Z29 65)⟩,(R (R Z1151 u31 31) u55 55),(R u98 Z2148 98),(R (R u124 (R Z3123 u92 92) 124) u128 128)⟩,⟨⟨Z318,Z4111,Z318,Z318⟩,Z1500,(R Z2324 u111 111),Z3463⟩,⟨(R u76 Z600 76),(R u98 Z1837 98),(R u34 (R u18 Z2560 18) 34),Z3684⟩,⟨(R u82 Z914 82),Z2016,Z2787,Z3854⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4027 u87 87),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u96 Z1225 96),(R Z2195 u59 59),Z3196⟩,⟨⟨Z380,Z4129,Z380,Z380⟩,(R u34 (R u1 Z1669 1) 34),Z2361,Z3536⟩,⟨(R u78 Z653 78),Z1880,(R (R Z2645 u119 119) u123 123),Z3738⟩,⟨(R u18 Z971 18),Z2045,(R Z2881 u55 55),Z3899⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4046 u91 91),(R u1 Z211 1),(R u1 Z211 1)⟩,Z1271,(R u124 Z2252 124),(R u63 (R (R (R Z3247 u31 31) u55 55) u59 59) 63)⟩,⟨⟨(R u1 Z421 1),Z4148,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1764,(R u63 Z2392 63),Z3578⟩,⟨Z725,(R u34 Z1911 34),Z2692,Z3784⟩,⟨Z1025,Z2065,(R Z2934 u59 59),(R Z3962 u79 79)⟩⟩,⟨⟨⟨(R u78 Z275 78),Z4081,(R u78 Z275 78),(R u78 Z275 78)⟩,Z1355,Z2281,Z3339⟩,⟨(R u78 (R u76 Z498 76) 78),(R Z1795 u97 97),(R (R Z2482 u111 111) u128 128),Z3632⟩,⟨(R u82 (R u65 Z862 65) 82),Z1965,(R (R Z2752 u119 119) u125 125),Z3816⟩,⟨(R u18 Z1083 18),Z2097,(R u124 Z2992 124),(R Z3981 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4011,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1182,(R u98 Z2157 98),(R u63 Z3128 63)⟩,⟨⟨Z330,Z4116,Z330,Z330⟩,(R u96 (R u78 Z1538 78) 96),Z2329,Z3469⟩,⟨(R (R (R u76 Z616 76) u80 80) u92 92),(R u98 Z1841 98),(R u98 (R u82 Z2586 82) 98),Z3703⟩,⟨Z924,Z2021,Z2794,Z3873⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u12 12),(R Z4031 u87 87),(R (R Z165 u2 2) u12 12),(R (R Z165 u2 2) u12 12)⟩,(R Z1231 u87 87),Z2205,Z3201⟩,⟨⟨Z391,Z4134,Z391,Z391⟩,(R u34 (R Z1729 u2 2) 34),(R u78 Z2365 78),Z3542⟩,⟨(R u78 Z704 78),Z1887,Z2654,Z3749⟩,⟨(R u18 Z981 18),Z2052,Z2898,Z3904⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4053 u93 93),(R u65 Z225 65),(R u65 Z225 65)⟩,Z1288,(R u76 Z2256 76),Z3317⟩,⟨⟨(R u65 Z434 65),Z4154,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1769,(R u63 Z2399 63),Z3586⟩,⟨(R Z747 u31 31),(R u98 Z1932 98),Z2706,Z3792⟩,⟨Z1038,Z2074,Z2947,(R Z3967 u79 79)⟩⟩,⟨⟨⟨(R u78 Z288 78),Z4093,(R u78 Z288 78),(R u78 Z288 78)⟩,(R (R Z1367 u31 31) u59 59),Z2293,Z3384⟩,⟨Z525,(R u34 Z1801 34),(R (R Z2487 u80 80) u128 128),Z3639⟩,⟨(R u18 Z891 18),(R Z1984 u55 55),Z2757,Z3827⟩,⟨(R u82 Z1103 82),Z2106,Z2998,(R Z3985 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R (R Z4017 u87 87) u91 91),(R u1 Z102 1),(R u1 Z102 1)⟩,Z1189,Z2166,(R u63 Z3138 63)⟩,⟨⟨(R (R Z351 u79 79) u87 87),Z4120,(R (R Z351 u79 79) u87 87),(R (R Z351 u79 79) u87 87)⟩,(R u96 (R u78 Z1542 78) 96),Z2335,Z3489⟩,⟨Z631,Z1855,(R (R Z2615 u55 55) u59 59),Z3719⟩,⟨Z937,Z2029,Z2804,Z3881⟩⟩,⟨⟨⟨(R u76 Z184 76),(R Z4038 u91 91),(R u76 Z184 76),(R u76 Z184 76)⟩,Z1242,(R (R Z2219 u111 111) u123 123),(R (R Z3224 u125 125) u128 128)⟩,⟨⟨(R Z401 u80 80),Z4138,(R Z401 u80 80),(R Z401 u80 80)⟩,(R u98 Z1739 98),(R u78 Z2370 78),Z3550⟩,⟨(R u78 Z716 78),Z1894,(R u124 Z2678 124),Z3760⟩,⟨(R u82 Z997 82),Z2056,(R (R Z2907 u119 119) u128 128),Z3909⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4057 u93 93),(R u65 Z232 65),(R u65 Z232 65)⟩,(R u18 Z1299 18),(R u124 Z2261 124),Z3323⟩,⟨⟨(R u65 Z443 65),Z4159,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1779,Z2448,Z3596⟩,⟨Z786,(R u98 Z1942 98),(R Z2722 u55 55),Z3800⟩,⟨Z1046,Z2083,(R (R Z2960 u123 123) u125 125),(R Z3972 u79 79)⟩⟩,⟨⟨⟨Z306,Z4103,Z306,Z306⟩,Z1455,Z2299,Z3395⟩,⟨Z531,(R u34 Z1813 34),Z2512,Z3649⟩,⟨(R u82 Z901 82),(R (R Z2005 u111 111) u119 119),Z2768,Z3832⟩,⟨(R u82 Z1114 82),(R Z2115 u97 97),Z3010,Z3995⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4000,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1132,(R u34 Z2128 34),(R (R u124 (R (R Z3120 u92 92) u123 123) 124) u128 128)⟩,⟨⟨Z315,Z4108,Z315,Z315⟩,(R Z1470 u31 31),Z2311,Z3445⟩,⟨(R u76 Z547 76),(R u98 Z1828 98),(R Z2539 u97 97),Z3670⟩,⟨(R u82 Z909 82),Z2011,Z2781,Z3847⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4024 u87 87),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u96 Z1222 96),Z2185,Z3188⟩,⟨⟨Z373,Z4126,Z373,Z373⟩,(R u34 (R u1 Z1663 1) 34),Z2357,Z3505⟩,⟨Z638,Z1874,Z2624,Z3726⟩,⟨(R (R Z964 u87 87) u91 91),Z2042,Z2875,Z3886⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z4043 u91 91),(R u1 Z205 1),(R u1 Z205 1)⟩,Z1254,Z2228,(R u63 Z3232 63)⟩,⟨⟨Z406,Z4144,Z406,Z406⟩,Z1752,(R u63 Z2385 63),Z3561⟩,⟨(R (R u78 Z721 78) u80 80),Z1905,Z2683,Z3765⟩,⟨(R u82 Z1012 82),Z2062,Z2922,Z3915⟩⟩,⟨⟨⟨Z244,(R Z4062 u93 93),Z244,Z244⟩,(R u82 Z1332 82),(R u124 (R u76 Z2268 76) 124),Z3333⟩,⟨(R u65 Z452 65),Z1791,Z2458,Z3604⟩,⟨(R u18 (R u1 Z838 1) 18),Z1955,(R (R Z2748 u119 119) u125 125),Z3809⟩,⟨Z1076,Z2093,Z2972,(R Z3977 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4008,(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R Z1153 u31 31) u55 55),(R u98 Z2151 98),(R u63 Z3125 63)⟩,⟨⟨Z319,Z4113,Z319,Z319⟩,Z1507,(R (R Z2325 u111 111) u125 125),Z3464⟩,⟨(R (R (R u76 Z612 76) u80 80) u92 92),(R u98 Z1838 98),(R u34 (R u18 Z2561 18) 34),Z3686⟩,⟨(R u82 (R Z916 u66 66) 82),Z2017,Z2788,Z3861⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4028 u87 87),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u96 Z1226 96),(R Z2196 u59 59),Z3198⟩,⟨⟨Z382,Z4130,Z382,Z382⟩,(R u34 Z1719 34),(R u78 Z2362 78),Z3538⟩,⟨(R (R Z670 u79 79) u93 93),Z1881,(R (R Z2646 u119 119) u123 123),Z3739⟩,⟨(R u18 Z972 18),Z2046,(R Z2883 u55 55),(R Z3900 u87 87)⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z4047 u91 91),(R u1 Z212 1),(R u1 Z212 1)⟩,(R (R Z1282 u91 91) u93 93),(R u76 Z2253 76),(R u63 Z3266 63)⟩,⟨⟨(R u1 Z423 1),Z4151,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1765,(R u63 Z2394 63),Z3579⟩,⟨Z726,(R u34 Z1916 34),(R u124 Z2693 124),Z3787⟩,⟨Z1027,Z2067,(R Z2935 u59 59),(R (R Z3963 u79 79) u87 87)⟩⟩,⟨⟨⟨Z277,Z4083,Z277,Z277⟩,(R (R Z1363 u31 31) u59 59),Z2283,Z3341⟩,⟨(R u78 Z504 78),(R Z1796 u97 97),(R (R (R Z2484 u80 80) u111 111) u128 128),Z3633⟩,⟨(R u82 (R u65 Z864 65) 82),(R Z1979 u55 55),Z2753,Z3817⟩,⟨(R u18 Z1087 18),Z2100,(R u124 Z2994 124),(R Z3982 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4012,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1185,(R u98 Z2160 98),(R u63 Z3135 63)⟩,⟨⟨Z333,Z4117,Z333,Z333⟩,(R u96 Z1539 96),Z2330,Z3471⟩,⟨(R (R (R u76 Z617 76) u80 80) u92 92),Z1850,(R u98 (R u82 Z2587 82) 98),Z3706⟩,⟨Z934,Z2025,Z2795,Z3874⟩⟩,⟨⟨⟨(R u76 Z172 76),(R Z4033 u87 87),(R u76 Z172 76),(R u76 Z172 76)⟩,Z1235,Z2211,Z3220⟩,⟨⟨Z395,Z4135,Z395,Z395⟩,(R u98 Z1735 98),Z2367,Z3543⟩,⟨(R u78 Z705 78),Z1888,Z2657,Z3756⟩,⟨(R u18 Z983 18),Z2053,Z2901,Z3906⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4054 u93 93),(R u65 Z226 65),(R u65 Z226 65)⟩,(R u18 Z1290 18),(R u124 Z2257 124),Z3318⟩,⟨⟨(R u65 Z437 65),Z4155,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1770,(R u63 Z2401 63),Z3591⟩,⟨(R Z748 u31 31),(R u98 Z1936 98),Z2710,Z3793⟩,⟨Z1039,Z2076,Z2948,(R Z3969 u79 79)⟩⟩,⟨⟨⟨(R u78 Z293 78),Z4095,(R u78 Z293 78),(R u78 Z293 78)⟩,(R (R (R Z1420 u12 12) u32 32) u60 60),Z2294,Z3385⟩,⟨Z528,(R u34 Z1802 34),Z2488,Z3641⟩,⟨(R u18 Z894 18),Z1985,Z2761,Z3829⟩,⟨(R u82 Z1107 82),Z2109,(R u124 Z3003 124),(R Z3986 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),(R (R Z4018 u87 87) u93 93),(R u1 Z103 1),(R u1 Z103 1)⟩,Z1192,Z2170,(R u63 Z3139 63)⟩,⟨⟨Z353,Z4121,Z353,Z353⟩,(R u78 Z1545 78),Z2341,Z3493⟩,⟨Z632,Z1860,(R (R Z2616 u55 55) u59 59),Z3721⟩,⟨Z938,Z2031,Z2805,Z3882⟩⟩,⟨⟨⟨(R u76 Z185 76),(R Z4039 u91 91),(R u76 Z185 76),(R u76 Z185 76)⟩,Z1245,(R (R Z2221 u111 111) u123 123),(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z402,Z4140,Z402,Z402⟩,(R u98 Z1742 98),(R u78 Z2371 78),Z3551⟩,⟨(R u78 Z717 78),Z1898,Z2679,Z3761⟩,⟨(R u82 Z999 82),Z2057,(R (R Z2909 u119 119) u128 128),Z3910⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4058 u93 93),(R u65 Z233 65),(R u65 Z233 65)⟩,(R u18 Z1303 18),(R u76 Z2262 76),Z3324⟩,⟨⟨(R u65 Z446 65),Z4161,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1780,Z2450,Z3598⟩,⟨(R (R (R Z798 u12 12) u14 14) u32 32),(R u98 Z1943 98),(R Z2724 u55 55),Z3801⟩,⟨Z1048,Z2086,(R (R Z2961 u123 123) u125 125),(R Z3973 u79 79)⟩⟩,⟨⟨⟨Z308,Z4104,Z308,Z308⟩,Z1457,Z2300,Z3397⟩,⟨Z532,(R u34 Z1814 34),Z2513,Z3651⟩,⟨(R u82 Z902 82),(R Z2006 u111 111),Z2773,Z3835⟩,⟨(R u82 Z1115 82),Z2117,Z3016,Z3996⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
