import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2569789 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 12684992653) (lf 63227757764691) (lf 3244337)) (node (lf 936845490254889100) (lf 7852171315) (lf 119311441666201) (lf 3178869)) (node (lf 50031738724379) (lf 11584834533905444192282) (lf 66527500755017) (lf 131954281152576)) (node (lf 56628540153895) (lf 5973286983) (lf 136905641320629) (lf 56628540153895))) (node (node (lf 10134610055) (lf 1450033) (lf 981902380739747986) (lf 3293509)) (node (lf 14161436819) (lf 31339772796951) (lf 120960977617050) (lf 85772107743256)) (node (lf 981886983818403978) (lf 11658630518499183001628) (lf 1630361895557480490) (lf 136354877866086)) (node (lf 3825606697) (lf 6107537483) (lf 136905573990584) (lf 3825606697))) (node (node (lf 5033385995) (lf 132504104607917) (lf 16443482325) (lf 3440987)) (node (lf 5838921751) (lf 66524279136309) (lf 6241853521) (lf 126454307012636)) (node (lf 8117414157133615939732) (lf 4228309039) (lf 1925351) (lf 8117414157133615939732)) (node (lf 58827026571307) (lf 5436448843) (lf 3285391) (lf 58827026571307))) (node (node (lf 112711552966797) (lf 102816619602099) (lf 118211594469526) (lf 3457383)) (node (lf 119307280507017) (lf 136901614297241) (lf 1612345848116297766) (lf 126456051843126)) (node (lf 270361) (lf 1679561) (lf 1666395090623021106) (lf 270361)) (node (lf 1053944579064430763) (lf 183623811153990) (lf 3522847) (lf 1053944579064430763)))) (node (node (node (lf 9799024774) (lf 1433647) (lf 63228026183699) (lf 3391803)) (node (lf 3422740499) (lf 12416622771) (lf 1117012018962530504) (lf 3424633)) (node (lf 6107127819) (lf 102816351084699) (lf 13282196226605859799080) (lf 119861129461846)) (node (lf 10847144907794660253702) (lf 14027399367) (lf 2039929) (lf 10847144907794660253702))) (node (node (lf 13355901063) (lf 62125695688745) (lf 5973385299) (lf 3342667)) (node (lf 954862087250813074) (lf 11437260579666835849238) (lf 6241869909) (lf 117657945423896)) (node (lf 121506840682651) (lf 103916399665309) (lf 1062978719843958954) (lf 136355146301546)) (node (lf 12416524455) (lf 7181262859) (lf 25636634686) (lf 12416524455))) (node (node (lf 10403045515) (lf 16174686377) (lf 48934106587159) (lf 3342685)) (node (lf 100615582834823) (lf 35737953542169) (lf 1585337443753263136) (lf 136349911810076)) (node (lf 2214813719) (lf 35737953509409) (lf 1974385) (lf 2214813719)) (node (lf 58827026554891) (lf 7315628109) (lf 3449251) (lf 58827026554891))) (node (node (lf 122891) (lf 133603213615283) (lf 5973401673) (lf 3359083)) (node (lf 119309428007061) (lf 106115288604825) (lf 128108608643271) (lf 1490998)) (node (lf 10805813401) (lf 1630279) (lf 133605898215603) (lf 10805813401)) (node (lf 4094009387) (lf 1712209) (lf 3260709) (lf 4094009387)))) (node (node (node (lf 4764852231) (lf 11142112670088899674150) (lf 120410953392339) (lf 3350935)) (node (lf 10403094675) (lf 12685090997) (lf 51133398278171) (lf 3416479)) (node (lf 120407060603027) (lf 103366643761306) (lf 136904835670185) (lf 1753174)) (node (lf 100616656707719) (lf 14564335817) (lf 13872528070710125199448) (lf 100616656707719))) (node (node (lf 11342651529) (lf 11216124835161333661736) (lf 7852499029) (lf 3162451)) (node (lf 1677910023) (lf 100617327796375) (lf 6241755165) (lf 131951596797976)) (node (lf 121508719730843) (lf 851282596235411612) (lf 1639371844329504812) (lf 1982578)) (node (lf 11879653513) (lf 120410282221707) (lf 1056881) (lf 11879653513))) (node (node (lf 13624500363) (lf 32439284441139) (lf 1540279456911376406) (lf 3490145)) (node (lf 118209782145159) (lf 106115288719541) (lf 194620672491619) (lf 105564793733166)) (node (lf 1288063580436119574) (lf 106115557171361) (lf 13577380161132188794928) (lf 1288063580436119574)) (node (lf 102816082665643) (lf 14832771277) (lf 3383707) (lf 102816082665643))) (node (node (lf 11745222795) (lf 133603213598867) (lf 8120901717) (lf 3244397)) (node (lf 7969822190145161576596) (lf 7084382990303170461848) (lf 15504007367) (lf 128655343566906)) (node (lf 105563922071704) (lf 5839052807) (lf 1099011914909499570) (lf 105563922071704)) (node (lf 7315365933) (lf 7583965257) (lf 3309863) (lf 7315365933)))) (node (node (node (lf 9597689991) (lf 97318524510375) (lf 133605361377491) (lf 3522881)) (node (lf 12013723795) (lf 16443220149) (lf 1558296054712582170) (lf 3441023)) (node (lf 120409073868947) (lf 35738222026805) (lf 59930564976683) (lf 1785946)) (node (lf 127005875298439) (lf 14564270217) (lf 136905641238745) (lf 127005875298439))) (node (node (lf 1812062219) (lf 11879702697) (lf 14295916693) (lf 3424599)) (node (lf 3691175955) (lf 101167352037526) (lf 121510666338508) (lf 102265050841116)) (node (lf 121508719730837) (lf 4362592303) (lf 130307833036972) (lf 121508719730837)) (node (lf 15637749897) (lf 119860459298954) (lf 3187075) (lf 15637749897))) (node (node (lf 95118293049483) (lf 63225878470707) (lf 118761685926086) (lf 3309923)) (node (lf 1253401) (lf 106115288719513) (lf 16242229475) (lf 102266795671606)) (node (lf 1318945) (lf 106115490054304) (lf 1990771) (lf 1318945)) (node (lf 129204227498123) (lf 8707854109071898132620) (lf 3408159) (lf 129204227498123))) (node (node (lf 11879424137) (lf 1089973376620322962) (lf 8120901657) (lf 3457393)) (node (lf 1946378259) (lf 32439015923739) (lf 1044962122311188646) (lf 117660629778496)) (node (lf 1482925) (lf 118210990497927) (lf 66528306159669) (lf 1482925)) (node (lf 15906218155) (lf 16174948557) (lf 3408175) (lf 15906218155))))) (node (node (node (node (lf 1138823) (lf 15906349229) (lf 63228026216531) (lf 3277107)) (node (lf 936845490254889096) (lf 4094107701) (lf 136903762043033) (lf 3309941)) (node (lf 3959644179) (lf 103916399648939) (lf 66527500754985) (lf 133053792796736)) (node (lf 30239724199943) (lf 7047028807) (lf 136355885498580) (lf 30239724199943))) (node (node (lf 11208351879) (lf 35737416622125) (lf 1089988771796639890) (lf 3342661)) (node (lf 86321931657363) (lf 30239992635415) (lf 120960977551514) (lf 100065759117336)) (node (lf 981886983751221386) (lf 106115557187765) (lf 15906726115) (lf 1884262)) (node (lf 7046832169) (lf 7181279307) (lf 1121530463204868280) (lf 7046832169))) (node (node (lf 10403029131) (lf 16174686381) (lf 14832803989) (lf 3473755)) (node (lf 84023517546404981246148614) (lf 35737953558569) (lf 5973352481) (lf 128653330300956)) (node (lf 8117414157133615939724) (lf 516151) (lf 1925295) (lf 8117414157133615939724)) (node (lf 58827831877675) (lf 6241755211) (lf 3293443) (lf 58827831877675))) (node (node (lf 918828892453707914) (lf 100617462112403) (lf 1777753) (lf 3178857)) (node (lf 119309428007063) (lf 106115288703129) (lf 1612345848116068390) (lf 128655075131446)) (node (lf 532513) (lf 1745097) (lf 134706483716307) (lf 532513)) (node (lf 1053937981860438154) (lf 183623811153934) (lf 3178789) (lf 1053937981860438154)))) (node (node (node (lf 1105927) (lf 26941189349415) (lf 12470404365078758055954) (lf 3506491)) (node (lf 5570224147) (lf 12685058227) (lf 977398781112287384) (lf 3449251)) (node (lf 6107389979) (lf 846779546229620890) (lf 136905372803303) (lf 131955757547606)) (node (lf 10847144912192706764806) (lf 14564270279) (lf 66528306077785) (lf 10847144912192706764806))) (node (node (lf 13356032135) (lf 62126769446959) (lf 6241820755) (lf 3359055)) (node (lf 954862087519248530) (lf 11437260579116744491030) (lf 6241869901) (lf 119856968712216)) (node (lf 103914386186389) (lf 103916399599773) (lf 62129722712141) (lf 1917034)) (node (lf 11342766217) (lf 58829979607051) (lf 8658034801) (lf 11342766217))) (node (node (lf 11476787339) (lf 16174817457) (lf 48934106488855) (lf 3318163)) (node (lf 118207768879239) (lf 66524816023605) (lf 1585337443484827680) (lf 1277980)) (node (lf 2214813711) (lf 96718788228421268288241696) (lf 62129454063665) (lf 2214813711)) (node (lf 58827831861259) (lf 14027432139) (lf 3482023) (lf 58827831861259))) (node (node (lf 3154239495) (lf 102816619585683) (lf 8120901719) (lf 3391851)) (node (lf 119309428007049) (lf 136902151184553) (lf 15638257863) (lf 105565599039546)) (node (lf 106113677893785) (lf 5839069255) (lf 134156727894226) (lf 106113677893785)) (node (lf 7315234859) (lf 663629) (lf 3309861) (lf 7315234859)))) (node (node (node (lf 2617434119) (lf 11142112670088899674126) (lf 133605092925651) (lf 3375425)) (node (lf 12013707411) (lf 12416622741) (lf 51133398212635) (lf 3359103)) (node (lf 102814874558603) (lf 846779546229620890) (lf 1080992019110232232) (lf 126458467762266)) (node (lf 127005875314855) (lf 15638077641) (lf 13872528070710125199416) (lf 127005875314855))) (node (node (lf 13490135177) (lf 106114751783085) (lf 14564368595) (lf 3277139)) (node (lf 3691192343) (lf 101167352135846) (lf 12839352759550854397980) (lf 133051108442136)) (node (lf 121508719763613) (lf 864795044384964764) (lf 132507057873101) (lf 2031736)) (node (lf 15637815465) (lf 129206375243915) (lf 8657969217) (lf 15637815465))) (node (node (lf 7453250302387237781643) (lf 63225610018867) (lf 1540278906820018198) (lf 3514795)) (node (lf 819738705199775878) (lf 101717107974297) (lf 194621209362531) (lf 117659421818926)) (node (lf 1288063580436119566) (lf 106115288670369) (lf 13577380161131920359472) (lf 1288063580436119566)) (node (lf 96218878664843) (lf 15906513101) (lf 3211543) (lf 96218878664843))) (node (node (lf 11745222791) (lf 837769598330101906) (lf 5973385241) (lf 3342701)) (node (lf 7969822190145161576584) (lf 9150418326558640242840) (lf 15504007335) (lf 131953878499386)) (node (lf 160532187676712) (lf 6912794631) (lf 133605831098546) (lf 160532187676712)) (node (lf 11879686315) (lf 925777) (lf 3162411) (lf 11879686315)))) (node (node (node (lf 10134560903) (lf 96218744414351) (lf 120410953375891) (lf 3547567)) (node (lf 14161207443) (lf 16443154581) (lf 1558295504352788506) (lf 3473791)) (node (lf 120409073868939) (lf 35738222026797) (lf 1630362445917470794) (lf 128658296356966)) (node (lf 1035923583082487942) (lf 15638012041) (lf 136905641107641) (lf 1035923583082487942))) (node (node (lf 2885804043) (lf 12953460911) (lf 14832836821) (lf 3490135)) (node (lf 5838659603) (lf 100617260679318) (lf 121510666338460) (lf 105563585773596)) (node (lf 121508719730829) (lf 532543) (lf 1974507) (lf 121508719730829)) (node (lf 8560118009301034123400) (lf 128656552321162) (lf 3195139) (lf 8560118009301034123400))) (node (node (lf 112710479093899) (lf 63225610002451) (lf 118761685926038) (lf 3342691)) (node (lf 101715094462613) (lf 136902151184567) (lf 16242262243) (lf 105565330604086)) (node (lf 2214830105) (lf 106115489988768) (lf 1666395641519816786) (lf 2214830105)) (node (lf 102816082649227) (lf 5436432399) (lf 3440927) (lf 102816082649227))) (node (node (lf 792721504878035080) (lf 1482805) (lf 136903762043093) (lf 3482023)) (node (lf 1946378251) (lf 11584834534455804051498) (lf 1908841) (lf 119859653066816)) (node (lf 12081004712) (lf 127008023044231) (lf 1675403390463148084) (lf 12081004712)) (node (lf 12685025453) (lf 131955422757064) (lf 3457327) (lf 12685025453))))) (node (node (node (node (lf 1204359) (lf 15906218125) (lf 50033618214931) (lf 3424567)) (node (lf 936845490254872712) (lf 7852204085) (lf 136903762026649) (lf 3252619)) (node (lf 6107127827) (lf 103916399648923) (lf 13282160193960348811304) (lf 136352327729216)) (node (lf 56628540203047) (lf 5973352521) (lf 134706416484532) (lf 56628540203047))) (node (node (lf 13355835527) (lf 62125695688749) (lf 1089990970819895442) (lf 3211591)) (node (lf 99516339658901) (lf 11437260579666835947558) (lf 120410617757850) (lf 102264782405656)) (node (lf 1286173) (lf 106115557187757) (lf 15772442827) (lf 131957099724906)) (node (lf 7046897705) (lf 7181393995) (lf 136904768684216) (lf 7046897705))) (node (node (lf 11476770955) (lf 12953460905) (lf 16443416725) (lf 3490139)) (node (lf 100615582834835) (lf 66524816023607) (lf 1585337443753328720) (lf 131951865233436)) (node (lf 8117414155484147122316) (lf 516143) (lf 1892527) (lf 8117414155484147122316)) (node (lf 32438747488267) (lf 7315497035) (lf 3326211) (lf 32438747488267))) (node (node (lf 1171471) (lf 133602945179827) (lf 5973401685) (lf 3211625)) (node (lf 101715094446217) (lf 136902151184565) (lf 1612345298024710182) (lf 131953610063926)) (node (lf 4362346525) (lf 1745101) (lf 134706483716275) (lf 4362346525)) (node (lf 1053944578930204810) (lf 183623811121166) (lf 3195173) (lf 1053944578930204810)))) (node (node (node (lf 1543626759) (lf 26941189316623) (lf 12470512451469814947858) (lf 3522875)) (node (lf 3422773267) (lf 12148170901) (lf 1117012018828214424) (lf 3187075)) (node (lf 85232590957988797898440714) (lf 103366643826858) (lf 136904835915945) (lf 133055269191766)) (node (lf 100617059377319) (lf 15638012103) (lf 66528306077753) (lf 100617059377319))) (node (node (lf 10268778631) (lf 62126769446957) (lf 7852433491) (lf 3457359)) (node (lf 1237015) (lf 101717107957927) (lf 6241869853) (lf 126454038577176)) (node (lf 121506572230805) (lf 106115557138589) (lf 62129722712109) (lf 136355548954736)) (node (lf 15637749927) (lf 12175328519691929477130) (lf 1056889) (lf 15637749927))) (node (node (lf 11476885643) (lf 8855301943827497320616) (lf 1540279456911474758) (lf 3375457)) (node (lf 118209782161559) (lf 66524816023593) (lf 1859683) (lf 100067235512366)) (node (lf 2214780943) (lf 96718788228421268288176160) (lf 13577380161132188991568) (lf 2214780943)) (node (lf 10994520702001000833034) (lf 14832738507) (lf 3514795) (lf 10994520702001000833034))) (node (node (lf 122887) (lf 133603213631667) (lf 5973401625) (lf 3457387)) (node (lf 6789122479188201341064) (lf 136902151184537) (lf 15638257831) (lf 119859250413626)) (node (lf 12953329821) (lf 56630687899719) (lf 134156727894194) (lf 12953329821)) (node (lf 4094042157) (lf 7583965261) (lf 3326245) (lf 4094042157)))) (node (node (node (lf 4764917767) (lf 11142112670088899641358) (lf 118211795902611) (lf 3440961)) (node (lf 14161191059) (lf 16443187381) (lf 1558296054712647754) (lf 3383707)) (node (lf 120407060603019) (lf 102816283967642) (lf 1117020816129196200) (lf 131956025983066)) (node (lf 100617059360903) (lf 14027399305) (lf 13872528070710125068344) (lf 100617059360903))) (node (node (lf 900812294652502150) (lf 11879702701) (lf 14832804051) (lf 3293523)) (node (lf 5838675991) (lf 101167352135830) (lf 121510733455517) (lf 136349643374616)) (node (lf 103914386137229) (lf 4362592315) (lf 132507057627309) (lf 103914386137229)) (node (lf 12416524425) (lf 129207314768011) (lf 1056833) (lf 12416524425))) (node (node (lf 10537246859) (lf 63225878454323) (lf 119311441748119) (lf 3539297)) (node (lf 963853893275631750) (lf 136901614297269) (lf 194621209395299) (lf 136351119769646)) (node (lf 1288063580436086798) (lf 869298094524989600) (lf 16175145169) (lf 1288063580436086798)) (node (lf 102815948431499) (lf 15906611405) (lf 3244315) (lf 102815948431499))) (node (node (lf 95667109314694) (lf 1089971177462849682) (lf 8120901705) (lf 3285391)) (node (lf 7969822190145161560200) (lf 1531963) (lf 127008828350631) (lf 136351925076026)) (node (lf 1417385) (lf 12027736550504451858438) (lf 2007157) (lf 1417385)) (node (lf 12684992683) (lf 7583965261) (lf 3309867) (lf 12684992683)))) (node (node (node (lf 11208302727) (lf 11745452199) (lf 133605092909203) (lf 3178821)) (node (lf 12013756563) (lf 9002857885867424759956) (lf 120960977617098) (lf 3506559)) (node (lf 837755303000948874) (lf 35738222026781) (lf 1630362445917470762) (lf 131956831289446)) (node (lf 1384489) (lf 8560262142083443769480) (lf 136905574121688) (lf 1384489))) (node (node (lf 5033287691) (lf 132504104607919) (lf 16443449557) (lf 3359067)) (node (lf 3691175943) (lf 1515577) (lf 121510666272924) (lf 117658213859356)) (node (lf 6936696433977169445004) (lf 4228341807) (lf 1974503) (lf 6936696433977169445004)) (node (lf 1400875) (lf 128657491845258) (lf 3227907) (lf 1400875))) (node (node (lf 11611119757) (lf 11289668611578937106450) (lf 972895731106496662) (lf 3408231)) (node (lf 119307280507029) (lf 101717107875993) (lf 1892455) (lf 117659958689846)) (node (lf 4362346525) (lf 106115221553312) (lf 1666395641519816754) (lf 4362346525)) (node (lf 129205167055019) (lf 5436399631) (lf 3473695) (lf 129205167055019))) (node (node (lf 936836692953890952) (lf 3825639475) (lf 119311441764505) (lf 3391859)) (node (lf 3959660571) (lf 11584834534455804051482) (lf 66528037642343) (lf 126456722931776)) (node (lf 1368103) (lf 126457260597382) (lf 1675405039931916340) (lf 1368103)) (node (lf 11879686285) (lf 1728595) (lf 3522863) (lf 11879686285))))) (node (node (node (node (lf 1204363) (lf 8707709976289488486540) (lf 63227757748243) (lf 3522871)) (node (lf 1812127763) (lf 7852236853) (lf 136903761928345) (lf 3375481)) (node (lf 3959644171) (lf 103916399583387) (lf 13282196222757367775272) (lf 1572928)) (node (lf 56628003266567) (lf 7047159881) (lf 136355885252788) (lf 56628003266567))) (node (node (lf 11208417415) (lf 35737416622121) (lf 1089990970954113170) (lf 3162443)) (node (lf 117108525703317) (lf 11437260579666835947542) (lf 1810525) (lf 105563317338136)) (node (lf 103914654638235) (lf 106115557187741) (lf 15772442795) (lf 133056611369066)) (node (lf 11879653543) (lf 6107521035) (lf 1056831) (lf 11879653543))) (node (node (lf 13624254603) (lf 132504104607913) (lf 1761367) (lf 3244381)) (node (lf 118207768879251) (lf 66524279136297) (lf 1585337443753328672) (lf 133051376877596)) (node (lf 8117414157133615890572) (lf 1581121) (lf 131957100691630) (lf 8117414157133615890572)) (node (lf 58827831894059) (lf 6241787981) (lf 3350935) (lf 58827831894059))) (node (node (lf 3154239499) (lf 102816485367955) (lf 66526426882133) (lf 3342697)) (node (lf 119307280490633) (lf 136901614280857) (lf 15638257891) (lf 136351656640566)) (node (lf 4362346521) (lf 14228750536) (lf 134706483585203) (lf 4362346521)) (node (lf 3288703019) (lf 183623408467982) (lf 3227941) (lf 3288703019)))) (node (node (node (lf 2617368583) (lf 25841409253391) (lf 12470512453668838203410) (lf 3309885)) (node (lf 5570256915) (lf 16443154611) (lf 1794139) (lf 3219847)) (node (lf 102814874558611) (lf 103366643826842) (lf 136905372803241) (lf 136353804124246)) (node (lf 96218610196615) (lf 13490512009) (lf 66527500640313) (lf 96218610196615))) (node (node (lf 92919001325703) (lf 62126769446953) (lf 6241853525) (lf 3490127)) (node (lf 1677910035) (lf 101717107957911) (lf 6241820701) (lf 128653061865496)) (node (lf 103914386186381) (lf 106115557073053) (lf 1639370194860736556) (lf 1966192)) (node (lf 12416589993) (lf 129207314784459) (lf 8658034753) (lf 12416589993))) (node (node (lf 13624369291) (lf 1466419) (lf 1540279456911474710) (lf 3440993)) (node (lf 118209782145171) (lf 66524816023577) (lf 63229100089443) (lf 102266258800686)) (node (lf 1812127759) (lf 96718788228421268019740704) (lf 13577380161132188991536) (lf 1812127759)) (node (lf 10994736881380184383498) (lf 13758980237) (lf 3547567) (lf 10994736881380184383498))) (node (node (lf 385039) (lf 133602945163411) (lf 66526426882073) (lf 3178861)) (node (lf 7969714099905612644488) (lf 136901614182553) (lf 128108608413863) (lf 126456320278586)) (node (lf 12953329817) (lf 6912925767) (lf 134156727763122) (lf 12953329817)) (node (lf 7315267629) (lf 663625) (lf 3211559) (lf 7315267629)))) (node (node (node (lf 4765048839) (lf 11142112669538808283150) (lf 133605361361107) (lf 3506497)) (node (lf 10403111059) (lf 12685058197) (lf 1558296054712647706) (lf 3408255)) (node (lf 120409073885339) (lf 1548349) (lf 1925227) (lf 136354072559706)) (node (lf 127005875364007) (lf 15638143177) (lf 13872528070709319761976) (lf 127005875364007))) (node (node (lf 1138699) (lf 106114751783081) (lf 16443416787) (lf 3342675)) (node (lf 47832447000599) (lf 828762948696850582) (lf 121510733389981) (lf 1245208)) (node (lf 121506572181645) (lf 4362592311) (lf 131957302051020) (lf 121506572181645)) (node (lf 15637881001) (lf 128657491853515) (lf 3162371) (lf 15637881001))) (node (node (lf 11610988683) (lf 32439284424723) (lf 119311441649815) (lf 3162467)) (node (lf 963870385950048390) (lf 106115288719529) (lf 15705358563) (lf 1425454)) (node (lf 1288063580033433614) (lf 106115490054320) (lf 1085497268139327664) (lf 1288063580033433614)) (node (lf 129205167038635) (lf 14832738445) (lf 3359007) (lf 129205167038635))) (node (node (lf 10805698701) (lf 1089973376486105234) (lf 5973286937) (lf 3375473)) (node (lf 1269787) (lf 33539064422427) (lf 15503777959) (lf 1523770)) (node (lf 1482921) (lf 127008023060679) (lf 66528306159701) (lf 1482921)) (node (lf 11611234445) (lf 7583965257) (lf 3359023) (lf 11611234445)))) (node (node (node (lf 13355786375) (lf 792729753094504590) (lf 133605361344659) (lf 3227973)) (node (lf 14161240211) (lf 1499191) (lf 990912328639266970) (lf 3539327)) (node (lf 981886983818403986) (lf 35738221912093) (lf 1630362445917274154) (lf 133056342933606)) (node (lf 3825541159) (lf 1663051) (lf 136905574121656) (lf 3825541159))) (node (node (lf 2885902347) (lf 12953460909) (lf 14564368533) (lf 3391835)) (node (lf 5838659591) (lf 35737953558581) (lf 121510263619740) (lf 119857237147676)) (node (lf 8117288054694580748428) (lf 516155) (lf 1974447) (lf 8117288054694580748428)) (node (lf 32438747504683) (lf 1679437) (lf 3260675) (lf 32438747504683))) (node (node (lf 13758603405) (lf 11289920815357093109778) (lf 118761685827734) (lf 3424615)) (node (lf 119307817394327) (lf 136901614297257) (lf 1612345848116297798) (lf 119858981978166)) (node (lf 270365) (lf 178126521466952) (lf 1666395641519685682) (lf 270365)) (node (lf 129205167022219) (lf 5033746447) (lf 3490079) (lf 129205167022219))) (node (node (lf 936845489046913160) (lf 4094074931) (lf 136903762043081) (lf 3424627)) (node (lf 6107144219) (lf 11584834534455803985946) (lf 62129454243881) (lf 128655746220096)) (node (lf 30239724216359) (lf 5436416071) (lf 136905641320661) (lf 30239724216359)) (node (lf 15906250925) (lf 50033618231379) (lf 3178801) (lf 15906250925))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xd9a39ac3f307c1 0x1a542eb47378722 0x1ab239cc6130baf 0x1a54309473b88f2) (w 0x1cb423c86b08e7b 0x18662e786188e7f 0x1d0632f868b0bb5 0x185a39dc73b0e41)) (q (w 0x1d0e2ef834f0b9a 0x1854344c68b0d11 0x1d161c8848c8c2b 0x17da3a3c48106cd) (w 0xcdc36645f78d2a 0x58c26547498672 0x1d3627e85908e97 0x1d3e389810b0ddd))) (q (q (w 0x5543a8c5d70c99 0x174434985a88ea7 0x1d5634a864c8ba3 0x19343abc6950d25) (w 0x1d6e26587598b52 0x1394330c5cb0cc1 0x1d5e3ab86868ebb 0xf2c39b475f8b52)) (q (w 0x1d8e2e785e08ec3 0x14bc30f86850ce1 0x614108476586be 0x1da6115834e8ecf) (w 0x1a7a3b5c69d0b51 0x17862f085a90b9e 0xad23b6c31d0d89 0xcf4368476f815a)))) (q (q (q (w 0x1dc61a186da867b 0x54a3b9c0cb08bd 0x71c10947758216 0xce419a86ce8eef) (w 0x1de62c785528d9f 0x193433b834f0996 0x9c4004477b8c26 0x1dfe16282a48efb)) (q (w 0x117a14ac2950b0d 0x9ca1c4c3890722 0x120c2d247818512 0x1c1c19386f68f07) (w 0x1e1e171817a8f0b 0xd323c4c2dd01d9 0x194c328478b866a 0x18b230bc6170f1b))) (q (q (w 0x194c317478f8cf6 0x17262e486048c5f 0x223c8c7510991 0x223c9c111022a) (w 0x1e5e08787958226 0x193431ec6950c79 0x1e6e34886088f33 0x1e4e3cb87930dd9)) (q (w 0x17b41af85c70c45 0x1a6634c85a88f3b 0x1d1a3c3c2e90f0d 0x106422c474788fa) (w 0x1e862e585fa8f3f 0x47e0908007023d 0x176c090c68b0c71 0x1a6a3d1c4510c73))))) (q (q (q (q (w 0x1e962d485fb0cf6 0x173c2fe47a7842a 0x1ea6119835a8bfb 0x1b9a3d5c1970575) (w 0x177a3d6c6dd08d6 0x120c2d047af8b9a 0x173432884c88f63 0x1946119817a8b9b)) (q (w 0x170430147b38dae 0x1b5a12fc5e904be 0x17a63d985c1846e 0x1b323d9c61d06bd) (w 0x17b2366c3450686 0x19422e3c1730b8e 0x7cc18645ed846e 0xd32328c32506ae))) (q (q (w 0x106c22d46178c2e 0x1ede1a086d08f6b 0x18aa11ec23d06ad 0x1ee6326862b8d2a) (w 0x1cba3ddc6910c7d 0x17723dec7230a16 0x16b438247bf8f1e 0x4e405547c18b6a)) (q (w 0x55214bc2970886 0x17ee2fd85cb0bba 0x1c4a3e1c11f00a5 0x1b2a3e2c71f0806) (w 0x1cf434947c7863a 0x1b4239ec5a9069a 0x138a368c33b068a 0x1d0c0aa47c989fa)))) (q (q (q (w 0xa3405547438676 0xd142fd8214851b 0x11f420a845a8f97 0x1bbc07e86c0882b) (w 0x1a76329869c8f9b 0x17840aa45df8bbe 0x16c42d6872c8f9f 0xc8c130830c8fa3)) (q (w 0x31413582b48fa7 0x172e2e586788fab 0x19e6369846b0da9 0xbca334c6950cd1) (w 0x19fa34ac17502f2 0x12c03d467f8d16 0x6143894045808a 0x1a1c2cb46d38dbe))) (q (q (w 0xa24148830e8faf 0x1f6e34685b68fb3 0x1f760b980010bc6 0x19f23efc1c10392) (w 0x71c10b47e18d22 0x19f4348865c8fc7 0x16e42db80008cbb 0x182434885f88b6f)) (q (w 0x1bd40e386d48b73 0x173e2e7860c8bf3 0xe72304c18509c9 0x464250439d89f6) (w 0x19f633d866c8c1b 0x19aa36ac25905f9 0x133c290466b8d22 0x1f9e2e782fa8fcb)))))) (q (q (q (q (q (w 0x18c630e868d0c61 0x1292313c68d0c4d 0x1a2c32f47e98832 0x9c01584608cbf) (w 0x1fb621d83668fd7 0xbc23f7c24f0575 0x6dc28942f18512 0x16923f8c59d0b42)) (q (w 0x19f428f47f38366 0x1fd60d4819a8a3f 0x1fe615d87f7856a 0x1fee1ae829106b5) (w 0xd7c00087db0c39 0x15142a184d68c3b 0x94412b87dc8fb7 0x95e14c858684a3))) (q (q (w 0x1ff602c832f0279 0xd6c1ac81af05e5 0x200613682ba8fff 0xc42401c26d0629) (w 0x1e740b94805864a 0xd740fd83588f3b 0x20262da8706900f 0x12f230bc617098d)) (q (w 0x116a25dc4bb06ca 0x1d1c3b944bd8832 0x202e220856a8ee7 0x1682406c4170942) (w 0x116a407c59d036e 0x5ca408c4610716 0xf5c03f425f84be 0x344004481387a2)))) (q (q (q (w 0x1d442634815819e 0xf34250481782a2 0x2d40a84819894a 0x207613685729037) (w 0x176240fc2630569 0x1d5c2ca46918d22 0x1d6426345958b52 0x20863dd86968eaf)) (q (w 0x1872411c5a9092a 0xeea412c3a1074e 0x209e250849d009e 0x20a600f838f0069) (w 0x20ae085833f02a1 0x18fa416c16b06b1 0xffc30e463f8d22 0x3fc24c43ff880a))) (q (q (w 0x19ec3214691874a 0xe9429084950cda 0xa3c14c830c8cdb 0x20c63a884ca905f) (w 0x20ce19f80fd02a1 0x21404080190069 0x125c3cc84c6906b 0x16a42ef8152906f)) (q (w 0x9b42b645df80de 0x20ee1f984c89073 0x15ac2b9828f0b0d 0x18143458698907b) (w 0x542345c2a70c0b 0x20c40a8483f8bc2 0x21061f9854c9063 0xd0c06087a302a1))))) (q (q (q (q (w 0x210e0ef88028f47 0x131a422c3ef0995 0x9141ae484788f2 0x212e25387569093) (w 0x18ea426c1a70335 0x1a7622885a90d3a 0x1a5c2d4484f86de 0x21461be845c8d2f)) (q (w 0x214e0c882dd0571 0xd7a42ac3271059 0xb407646238c46 0x3041a1869c90af) (w 0x1a4c3aa84c490b3 0x18ee329863a8d27 0xc043aac5cf0d3d 0xdf422c485b8b52))) (q (q (w 0x217e0b7835c90bb 0x116a303c61b0c0d 0xa9a014c4590052 0x6dc1ae461b8182) (w 0x2176014885c90c3 0xad4431c0270335 0x5dc43148658566 0x1322431c2b3056a)) (q (w 0x3040a848678f32 0x21ae27e84de90d3 0x193e3278121089d 0xad2436c2d70565) (w 0x9942b6486f8136 0x187c1af48718b02 0x21ce1d985288c3f 0xc022cdc59b0569)))) (q (q (q (w 0xda422e48758216 0x21e6016807c90ef 0x126243dc1ad0a25 0x18841af487d8216) (w 0x21fe3f582b88c43 0x16a23b2c1ef0ec9 0x18c41af46938d26 0x18c6329864486bf)) (q (w 0x1292322c43b0939 0x1d542d446538236 0x1a6e34d85a88eab 0xbf2316c62d0cf6) (w 0x10f442e467b8eaa 0x16a441084968eab 0x2206193830e9043 0xf820dbc1b706ad))) (q (q (w 0xdbc39a488386de 0x221604c80088e6b 0x1682443c17d09c1 0x24c146488985b6) (w 0x222e2208256851b 0x1d2a3a6c5ab0e99 0x31c20a474b8b6a 0x214e0648852882b)) (q (w 0x21a23bfc3370efd 0x16d430b48698686 0x1dee2d7877a8c2f 0x22e1c5c30001) (w 0x16ec00045c58b8a 0x16f62de80008b77 0x5ca000c5bf0001 0x17940b945bf8bc6))))))) (q (q (q (q (q (q (w 0x17962f381728bc7 0x16a20b9c5eb02e5 0x1a3432b45a98d3e 0x17ae34685f28bcf) (w 0x178a2ddc68f0b75 0x1a142de45e38d1e 0x179634285e48b7b 0x22f9c6850c3d)) (q (w 0x192c31a40018cea 0x170e32585c28c3f 0x1712310c64b0c41 0x53c1f345c58c22) (w 0x4843c7849b08a6 0x1a5c34c869b0f76 0x241bd84208c23 0xe9444146358142))) (q (q (w 0x195e15787808c97 0x1e7233ac31d0695 0x78a342c5010a06 0x26c3fc468d809a) (w 0x7d40f1468f800a 0x220e18a869f861e 0x184a446c007013e 0x10d4405488f8ba2)) (q (w 0x15b421b85729017 0x224e3df81529123 0x22561b8836b0c39 0x1a5a44bc32f06b5) (w 0x26c21048998f76 0x2276447834e9137 0x200a44fc5c50c6d 0x118234fc26d0d3e)))) (q (q (q (w 0xdec23048a1883a 0x229615e83589147 0x1dba447c88f0695 0xdac412476f849e) (w 0x1714333482586e2 0x178c3328504914f 0xd7411085528bc7 0x1a1c2cb82bd0b1a)) (q (w 0x163634385910cee 0x1996120832506b5 0x116a454c0f702a1 0x28434748ab87fa) (w 0x22b61b484608d1f 0xdd2457c02508c1 0xd7c20643758c4a 0x10361d2882286bf))) (q (q (w 0x19ca312c3f30d25 0x59c1a546938b8e 0x116404d842482cf 0x1b42e2482388be) (w 0x22ce125835a9163 0x16442cb82850af5 0x1646066845e8af7 0x22d61e383c307c1)) (q (w 0xf8401e800d0b89 0x191c25948b787ca 0xcb40bd46478be6 0x22ee125835c9173) (w 0xf41d648bd82da 0x1f245fc3e507c2 0x34445148c1879e 0x154c1e487649147))))) (q (q (q (q (w 0x117a3b2c4fd0a9a 0xf0c28d48c386d2 0x171c33348c58792 0x232608a87e8918f) (w 0x218a327c64f098d 0x117a431c587052a 0xa2c13a48cb86f6 0x233e18a8311119b)) (q (w 0xc42468c79102a1 0xdbc22648d38226 0x2236050888c91ab 0x235e19281d70621) (w 0x128a46cc39f0945 0x9b415948db8776 0x12dc25a836691bb 0x22fc31387b291bf))) (q (q (w 0x17362e6876a8c4f 0x9da470c2db06ad 0x238e15d82b90512 0x114a472c2bd069d) (w 0xd9a473c4070176 0x239223dc47f08f6 0x12141b348e58c32 0xbb41ae4485890e)) (q (w 0x10ec1e88736890f 0x23a62c285a08e6f 0xd62475c2ed0b49 0x27413a48ed82da) (w 0x1362477c30d0622 0x171431444d98a82 0x22fc034806d11e3 0x22fe1b788e707ca)))) (q (q (q (w 0x17ae2df85eb0399 0x23ce34c867f0ab5 0x117247ac26b0575 0xa642c2445d87fa) (w 0x23e607b883e91ef 0x23ee28682df0b49 0x126247ec03101e5 0x15b247fc4c70f32)) (q (w 0x90c2ab459b8b36 0x2cc0a845358a6a 0x240e1e883669203 0x15ba482c26d061d) (w 0xeb2483c58104d2 0x17403d48f191e2 0x242e19283569213 0x125a486c26d10c9))) (q (q (w 0x142c0cd490f829e 0xa042be49118a1e 0xc3a140c55b0ac2 0x237c251457d8532) (w 0x8b411785c69227 0x140c0c084e0922b 0x140e06081548303 0xd6248bc36909bd)) (q (w 0x18c424c491985b6 0x210a48dc10b0ed6 0x33c22d491d8236 0x15fc2b5491f883a) (w 0x1222491c4131243 0x9c418a4489872e 0x249e3108682924b 0x1692494c4330849)))))) (q (q (q (q (q (w 0xd3a495c50d05de 0x184c26585970a96 0x1a642e8878d0d12 0x100c227454b8ed6) (w 0x24be201844c925b 0xbfa498c77d061d 0xbac2d249338b9e 0x24de22088f6926b)) (q (w 0x167c49cc43d0b09 0x24f611f835a9277 0x22080c101092d 0x171249fc0270136) (w 0x16fa4a0c103020e 0x170a4a1c223044e 0xd2a4a2c1050212 0x5ca4a3c3190592))) (q (q (w 0xc524a4c223044e 0x15aa4a5c3110516 0x10824a6c43d0866 0x10cc44d494f8866) (w 0x131c3cc84949137 0x1e66493857a892b 0x225a493c2e306b1 0x9c41874951847e)) (q (w 0x255619788b892a7 0x2460a18091028d 0x2140dc839b1069 0x9a42c0856c92af) (w 0x256e191817a92b3 0x274186495d864a 0x1934263495f8622 0x258e07f815292c3)))) (q (q (q (w 0x156a4b2c17d0429 0x17f44b2455b8cba 0x116449f845e8cbb 0x259e145833292cb) (w 0x10d4481496983f6 0xdf2481c4a50946 0x118422d896b8716 0x15ca4b7c41b12db)) (q (w 0xa3c2b949718832 0x1f724b9c4190ad6 0x9cc2b9497583d2 0x233a139c41912e6) (w 0xc8c13a497783b6 0xbea4bcc311062a 0xddc1b345b98b72 0x6a413b82b492f7))) (q (q (w 0x25f6471819b02ee 0x8424bfc7e10abd 0x96415249818bfa 0x2616120890a9307) (w 0x261e1cb838d08bd 0x25aa4c4c18509a1 0x25ae230845b004a 0x230a2dcc5b9042d)) (q (w 0x10d425148c388c6 0x1fba4c5c6530846 0x17ec10b47ef82fa 0x26361f985528bf7) (w 0x85a4c7c36f07c9 0x1edc36d47a58f4a 0x1bc3e747498e92 0x26461f983e28f6f))))) (q (q (q (q (w 0x2124c9c0c1089d 0x58435b499580be 0x1bcc07e86c4932f 0x266e2d9872e9333) (w 0x16a2420c5b11081 0x170c2fa47e78fce 0x7d40f241cd839a 0x1dc619d877083cb)) (q (w 0xaea4cec1d102f5 0xa524cfc1950192 0x1c1a4d0c56d1122 0xcf437549a38676) (w 0x1bf41b786f8867b 0x108621a8420934b 0x15b24d3c4ad0d95 0x11e435049a98fb6))) (q (q (w 0x11e435549ab8d92 0x1b3c19e49ad8e2e 0x1b3e4c38514867b 0xf82269c65b09a5) (w 0x10744b649af874a 0x129440c83ba9363 0x26ce0ca82ba8777 0x1c8a4d3c9a70e31)) (q (w 0x135a4dac5790d0a 0x1b824dbc53b0a7a 0xc8c1ac49b9899e 0xe9c1d083fe9377) (w 0x26f601880ec8743 0xd724dfc3430dd1 0xa406949c185d6 0x1c400449c388b6)))) (q (q (q (w 0x271e039821e938b 0x21ea0c7c239031e 0x167c2d089c9872e 0xd8c43d85a49397) (w 0x27364e58585087a 0x5bc4e7c03301dd 0x274e027811c93a3 0x14562ab853d0a29)) (q (w 0x137a4eac3a50931 0x11ec4a7455b8ab6 0x275e0e3851c929f 0x242a4ecc04f0245) (w 0x16b439949db85b6 0x133c3ae869a93bb 0x277e16d85a48ebb 0x2786235846d0d69))) (q (q (w 0x9da4f1c4790d51 0x279614785670142 0x279e1c9853f0a25 0x1c3e4f089e30e1d) (w 0xaca4f1c3a50e55 0xe3442e49e9851e 0x8ec1ab49eb88b2 0xacc04c827693db)) (q (w 0x8ec1ae49ef8572 0x56e0ad890093e3 0x240622c838d0b49 0x27ce25384a1134d) (w 0x27d6176832706b1 0x18a3a6c75f0e99 0x9140bd4047808e 0x17123afc23f00c7)))))))) (q (q (q (q (q (q (q (w 0x132a4fbc62300ce 0x115444d49f987e6 0x27d60b589f49137 0x26ca29ac3f90a69) (w 0xcd44a349b381a2 0x20ee2d8883a866b 0x24020b3c5b502cd 0x16ac3a6490188fe)) (q (w 0x18962d886248e9b 0x16324a3c5771369 0xcfc3ba458d8b56 0x140e1a185028eeb) (w 0x1d924bbc00712ed 0x57c36547658b56 0x22442c3856c936b 0x22be01088ae9123))) (q (q (w 0x4724fdc19511c5 0x87a4fec003000a 0x129c25041e583ca 0x280626784e093ff) (w 0x280e16b82d102f5 0x281613b80050335 0x117a503c36f0e45 0x8415c4a0986fa)) (q (w 0x283603980089417 0x283e39184fd0e65 0xffa283c8c70a0d 0x12b447f43ff86da) (w 0x167c14782b4918f 0x284616885ec91ff 0x1482509c3a50935 0x169c4634a15874a)))) (q (q (q (w 0x5ec0c682b2918f 0x286619f86f6942f 0x276a1cdc39b0069 0x10f447b4a1b8482) (w 0x143c47089df0b3e 0x25c1874a1d848e 0x1f4c346830e943f 0xd5a510c32302f2)) (q (w 0x33415a4a238496 0x289e16b817a944b 0x135a514c26d1341 0x2374515c8910326) (w 0x46c0044a2d84da 0x28c64db8a28945f 0x28ce48681a711b9 0x28d610f82ad0619))) (q (q (w 0x242a51bc26102f5 0x10dc2c242338466 0x1f4c10c83569473 0x10642b547d38646) (w 0x28f620c80289477 0x3e607d80f90b89 0x128a51fc0b10b89 0x5bc1ac4a41822e)) (q (w 0xc441958a369487 0x13642944a45862a 0x8fc1228a3689b3 0x29260b6835a948f) (w 0xad2525c26d0619 0x293613688dd004e 0x9c0c88a370569 0x293e1228356804f))))) (q (q (q (q (w 0x116c230838b0fd9 0x1fb60118a0a8717 0xe4e1c983910b49 0x282e13682610b09) (w 0xad2528c39f0949 0x65c1594a53819e 0x27fe1fe89fe94ab 0xad415c8193146d)) (q (w 0x29660b780d494af 0x169249dc93b13bd 0x296e2cf89399272 0xa9a52ec2eb0a1a) (w 0xb7c0bd4a5f84b2 0x15f441c4a6185aa 0x1dac31783e68afb 0x13402887e894c7))) (q (q (w 0x257e0e8895e94cb 0x1afa131c2630565 0x299e0a9877501fa 0xbf40e380fd0d85) (w 0x299c2ec879b05f6 0x29ae267871294d3 0x1aa606080b30d51 0x260a536c5ad0eb5)) (q (w 0x3fc35c4983867e 0x1a8c05a86dc94df 0x26042d446a98d52 0x1b9c0c287208dbb) (w 0x20641c584a08dcf 0x1bc3a949818832 0xf9a539c83b14e3 0x3041544a7580de)))) (q (q (q (w 0x29e615e835494ef 0x292a33dc33f0cf5 0x10f414a4a7b83ae 0x29fe115834c94fb) (w 0x2a060cf828502e5 0x22541c2db0565 0x143449a4a858196 0xb9c16a80d2926b)) (q (w 0x1f2a543c0070006 0x10f42c14a8980de 0x4f402f84b88b07 0x3f433d4a8b8282) (w 0x2a3e0d7824c951b 0x20403e81b10499 0x936162889c8363 0x2a4619281d51495))) (q (q (w 0x116a549c26d0add 0x149c0f14a958132 0xb3c0b34a978fb6 0x211623a884482cf) (w 0xc3a54cc80d06cd 0xb042e34a9b84ce 0x43c00442c7858e 0x2a7e02a813c953b)) (q (w 0x15ca550c82f1121 0x1472551c26f10de 0x1bc0a94aa58cfa 0x2aa608385b6954f) (w 0x167a555c33f0ba1 0x24cc2d44aad8a16 0x2abe0b1888e9267 0x20b2558c32f02f5)))))) (q (q (q (q (q (w 0x20ea559c32d05c6 0x8ec5244ab58c9a 0x2ade14c83309493 0x168255cc17d043d) (w 0x16da55dc58105ca 0x18fc3484abd817a 0x1a4619f86d48c7f 0x138427283830a11)) (q (w 0x85c0a782aa8dab 0x2aa60818aa8957f 0x2e455e4ac18b7e 0x2b0e1728358957b) (w 0x1f9e19f81c70fcd 0x2b1603580670b85 0x2b1e2a084db09f1 0xbea557c5b5155d))) (q (q (w 0x9944324ac9838e 0x2b3602e80809597 0x2b3e4e5828f1399 0x14c2568c4cf0ac1) (w 0x19ac29046938d26 0x2b562678ad38d2e 0xaca56bc6670da9 0x1dd2148c28b0522)) (q (w 0x6344f74ad980de 0x181630282aa95b7 0x234a3a9c7530995 0x1943e748d383b6) (w 0x16f42ea810c95bb 0x16f62318960821b 0x16fa2eac0ad107d 0x1b40864961857e)))) (q (q (q (w 0x112c1f2410d80d2 0x205e07f881695bf 0x122a570c4411415 0x16842cf843b072e) (w 0x2b96037815495c7 0x125a573c22b0e79 0x1e9a224c6310892 0x1ac4fb47a7830a)) (q (w 0x258c20484290782 0xe143b184970932 0x17342d487570f76 0x102607f84ad0d2e) (w 0x30e06185bb0ba5 0x1b0a2e9c24902f5 0x20fa393c7270812 0x11263ab876b0892))) (q (q (w 0x113a40bc4ad102d 0x1d5c41f863b0922 0x1bc1f244918ed6 0x2ba6222828c93ef) (w 0x258a575c6211291 0x12bc311463f8c7e 0x197415c44af8962 0x19761658aea8963)) (q (w 0x20fa224c10b0891 0x2b42584aeb8216 0x27ba258c7cf0b52 0x30436f4aed8326) (w 0x90c5664aef8e12 0x2bc61e08498959b 0x12ac34b85cd0f76 0x2bd651b886495e7))))) (q (q (q (q (w 0x1c3257bc05d0285 0x1c2638486bd0812 0x1c3600180050245 0x1b6257cc317040d) (w 0x2940764afb8216 0x17e62fc872895fb 0x289247ec2dd11f9 0x3c257fc2d304ca)) (q (w 0x23942584b01814a 0x16d4037833b0b52 0x251405d883e8963 0x2b9a472c06b158a) (w 0x282c2d04ae78b66 0x2c1612c867a9607 0x1682583c17d0db9 0xc3a584c2e70b02))) (q (q (w 0x179c4a14b0b84d2 0x2c3e01d85c2961b 0x167a338c6710a61 0x229c2844b118b02) (w 0x1006200861c8a13 0x53c2e28af30c45 0x229e033806b029a 0x11422b2c5650b3d)) (q (w 0x15ea1ffc44f07fe 0x12a434186230a02 0x2ec3ab88e50b8a 0x1ac03383ff029a) (w 0x4842e8868708d6 0x52c57843ff8d32 0xffc2558757098a 0x174434b864d0f76)))) (q (q (q (w 0x57c35d43ff88d6 0x15ee0e388748a03 0x1172341c4ad0d75 0xeac24d445d88c6) (w 0x7cc0bd43ab8212 0x23960c28a0090eb 0x54a578c32502f5 0x57c5334b1381fa)) (q (w 0x2c5637686bf00de 0x1e46256879112c5 0x2c5258bc3fd0819 0x16c4397496392c6) (w 0xba411f817a9633 0x2c763ba86f69637 0x22ea49ec3251279 0x71c2dc48bb82de))) (q (q (w 0x2c7e06687108b73 0x20ca3c8c3f30f21 0x258c35c4b2182be 0x290a533ca6712c7) (w 0xed40044a4392ba 0x58c0b086a69647 0x1aac56c86a4964b 0x11b405a8490964f)) (q (w 0x5840af86a08923 0x2cae1b7871c9653 0x1e42533c34514cd 0x42c37a479180de) (w 0x11e437a4b2d8e2e 0x26b45938ad9165f 0x2cc623c8732964f 0x1bc4b14b338d6e))))))) (q (q (q (q (q (q (w 0x2cd64d3875692c7 0x2b62597cb2f0d49 0x1c4259bc6550ec6 0x1fa59cc6b708da) (w 0x5b44e04b3b840a 0x5b41ae4b3d848a 0x24ea5a0c245167f 0x5dc0d381b311ba)) (q (w 0xfcc39f4b4385ae 0x1d6439fc4c70992 0x2d1e14889ee968b 0x4f40a184430151) (w 0x2d26438817a8887 0x5b444b4b4b936e 0x2d40b087b6912f 0x5b44594b4d868a))) (q (q (w 0xd5c45e83309167 0x19442798b48917b 0xb6c13688dd121a 0x2074293869e8ca3) (w 0x1c3478097124a 0x293415a819301aa 0x1eda34fc26d11ba 0x10c43cc4925868a)) (q (w 0x14f4518890c8f33 0x2d261928a7a9463 0x14d25a7c0211001 0x248c42e83670b32) (w 0xd9441345359202 0xd5c29a85871116 0x28ec20c817b0482 0x135c43282650e22)))) (q (q (q (w 0x1cfa491c53b0a7a 0x1fc32680351202 0x23440a883e90bae 0x15c024896d015a) (w 0x4a408e89fd047e 0x129424e80f7094e 0x24068887e823b 0x5ec403811d076a)) (q (w 0x99413787110832 0x25b208ec54110ca 0x21fe15c84610056 0x129c0a887510e7d) (w 0x15ca3a8c49d01ee 0x2d4e5418b5189e6 0x1e7a273c4e70ac9 0x11822b2c9df09d6))) (q (q (w 0x13e227bc2b909ee 0x16641588b5588ae 0x2d4c2738a3b0aca 0x2d4415945658832) (w 0x1d463a884a496a3 0x2d4e0b6843b097d 0x1e7c1bb84f11531 0xec4027882716a6)) (q (w 0x5ec44288070ea2 0x2b42b28b5104ca 0x1c4420c88a309ee 0x2a661a282090a8e) (w 0x2d4e2538a710e7d 0x1d525abc94d1079 0x110424e475586c6 0x26842b78525052a))))) (q (q (q (q (w 0x2534292849c96b3 0x27f41bc848d11be 0x2604230845b12da 0x10642a08b59055e) (w 0x13c44a6848c8a4b 0xabc230845b06ee 0x1d563aa829493fb 0xa541b28441104d)) (q (w 0xd1408e8a9896b3 0x3640b08b4d1246 0x1d5451d411d8412 0x14ec26b87110832) (w 0x1d6a491c2db0a7a 0x1c2c3878a9987e6 0x149616d852496b7 0xddc02786450919))) (q (q (w 0x2604230845b0012 0x135c13782af1146 0x14945ac856b0ade 0xb6c4918b5b0832) (w 0x58406c8345023a 0x91c45e411d969a 0xdde16b817502ee 0x1e7a292cb4d0e21)) (q (w 0x5441be85d70b7a 0x1d4407b84a71202 0x33c59187e9093a 0x150443f80ad01a2) (w 0x12822dec2d70832 0x1d44442804f16a6 0x13dc5a880ad0aca 0xb5c10485471146)))) (q (q (q (w 0x14941a285bd0832 0x58406c811d06ee 0x5dc1988a4e809f 0x11fc289411d82ea) (w 0x149616d88890b3e 0x1d8c4b1882b1629 0x269c26385658caa 0x2b44ef846302da)) (q (w 0x2794480887f0a26 0x9940bd88070a4a 0xd1410482db10ca 0xd5a292c5410a76) (w 0x764294820303fe 0x5120ffc00902f6 0x7f6197835703fa 0x8fc03f820106ad))) (q (q (w 0x7422f874502f6 0x3443f682b90056 0x269c2b2873e8c8b 0x12e40bd81fd0acb) (w 0xae41d989d9015a 0x19140cd800903fe 0x219413285690152 0x150429d83450412)) (q (w 0x7f6209841d0a4a 0x81a0ffc3450ac9 0x7fc1978059047e 0x8243fc8009015a) (w 0x299c4878b148767 0x195432687630c7a 0xd144d381ff0e7e 0x1c340b68a8a8acb)))))) (q (q (q (q (q (w 0x149c291832f0766 0x2a429d89a1144e 0x5b40a343b385a2 0x12e41ea88728c8b) (w 0xcbc02c81d90c8a 0x8141dc852883b3 0x4f2102c1f700c2 0x764091820502da)) (q (w 0xecc2b4817b065e 0x7f416880a90aca 0x3641fe841d0826 0x1c4429285410a76) (w 0x7660b0804f169a 0x2b4403816d03fd 0x21fc0fec26502f6 0x2c520ffc20910ca))) (q (q (w 0x19543b18963166e 0x1fc02e89a70e7e 0x12341b283fb047e 0x118422d83791052) (w 0x5ec157896d12d6 0x7fc16887550ade 0x14ec2a0852503b2 0x13c38880d9068a)) (q (w 0xef20ecc161169a 0xae41ec819b0006 0x11544a785550976 0x167c19782010406) (w 0x9044f283571112 0xb6c29e8b4b10ca 0x13b44ef41ff883a 0xb6c15a8a831136)))) (q (q (q (w 0x115427682b88407 0x80c4f288890b3e 0x7fe16d81ff0a8e 0x26dc5a585350ad5) (w 0x1162101c2db0a7a 0x2d52102c9df09d6 0x139c2b582050b32 0x151c27b8b510562)) (q (w 0x7fe16d81ff0406 0x1bc1a28a690ded 0x9041ab8317065e 0x2194127826502f6) (w 0x90444b42038412 0x19344238732840b 0x20da1d9c9a70bae 0x2c9c4b18b150216))) (q (q (w 0x3641a289a70766 0xa6447643b382c2 0xacc27988910ada 0xef60b688068773) (w 0xecc1dc826502f6 0x2d3438881ff07fa 0xee602781d90412 0x554032823f1025)) (q (w 0xd8432a80350ec6 0x191425384b90e7e 0x2b4068800900b2 0x289c279832f0576) (w 0x2a429e83451342 0x2c7438c43d985a2 0x18d44c384f889cf 0x166030805906ce))))) (q (q (q (q (w 0xd8411f816d1069 0x16432284b907a2 0xab4157817b065e 0xb4405483d90ad2) (w 0x104c20e80d90772 0x1c440ff83fd0766 0x7641048161169a 0x8140bd4059809e)) (q (w 0x1642a3820305a2 0x7640ff83fd0766 0x13c0b08b4d0e22 0x7f45a840598412) (w 0x7640ff80d909ee 0x13c0b08b4d0e22 0x18629e80590412 0x13c42c3843d08b1))) (q (q (w 0xb444fe89a10ade 0x7640ff80d900c2 0x8240278b4d0e22 0x253442e406180b2) (w 0x18426b883d06c6 0x8240ec81ff00b2 0x13e5a6804f0e22 0x1cba02cc4f508c1)) (q (w 0x2d0408e406187e6 0x13e02782d70153 0x47637b810b0e31 0x7665978b211355) (w 0x21b20fec16d12a1 0x200a0ffc1771456 0x195429387631152 0x118c22a84c7103a)))) (q (q (q (w 0x1d8c4544203815a 0x1cfc00486551086 0xc9c4d3820313be 0x16f41ab81ad019e) (w 0x15044868a330d3e 0x2b452688dd0a76 0x9b45a48a03056a 0x1c2c38789f88407)) (q (w 0x242eb80d10c9a 0xc3c07b809702a2 0x28c40bd83251522 0x80c51080ad0ca2) (w 0x13cc26b420584da 0xad440082db1452 0x816101820504da 0x207434f84191135))) (q (q (w 0x28b415a84d713be 0xb5c4368193035a 0x9b41018a21040a 0x3641a28209009e) (w 0x2492027cb4d02c2 0x2b92101c0ad02c2 0x1842654205868a 0xece12588e0855b)) (q (w 0xee616d88ff1275 0x1413b828b0765 0x2b3a1d9c2091222 0xae41dc83b309da) (w 0x66a1d9c2db056a 0x1c4400280a109ee 0x92c1ab828b04ee 0x80c10482b50572))))))))) (q (q (q (q (q (q (q (q (w 0x25b21dccb4d009e 0xaec00280a10a7a 0x2cec2ab43d991c6 0x90422f84330e8a) (w 0x7401580230fd6 0x14f40cd86cf02f6 0xee4168871107b2 0x13c10183b30412)) (q (w 0xab200ec0d9169a 0xecc1a287591662 0x7402781610406 0x1a245078596803b) (w 0x71c39542038d32 0x80c39743b38dee 0x24921dcc7330407 0x1d6415643d9815a))) (q (q (w 0x13d61a28161055b 0x2bb227bc3450559 0xddc00e452582ee 0x277c399437789ea) (w 0x118c23c89ef035a 0x740bb82d706ee 0x286c57a401d809e 0x261451b437785b6)) (q (w 0x2b43db453590ca 0x3dc553455582c2 0x1ebc2ab81f90622 0x1ccc536876b07d2) (w 0x1b3c1208325068a 0x14d4168871102f6 0x2d340b083450aaa 0x82400e853d06ee)))) (q (q (q (w 0x1bc1f9875283f3 0x15561308a208a6b 0x159651b8a4713b5 0xb6c2aa84ed1275) (w 0x29c426344ed8a82 0x28dc523890a8b33 0x7e60fc84f48b7b 0x219227ac5651505)) (q (w 0x23a22b2c2090b7a 0x24ec2898363072e 0x16f616d886504c2 0x14e231ac2d71439) (w 0x9ac00485570762 0xad42518191035a 0x2b429d80f70572 0x1ebc03787b702a6))) (q (q (w 0x1dac1f484a7134e 0xc9c0ba875b0eae 0xd1416b824706ae 0x58400e81f909ee) (w 0xf04020861c83f3 0x117c1b483e707ca 0x2b405780b102a6 0x118c0b087b700de)) (q (w 0x364387847708e6 0x13de3b587af0c5e 0xd14104853d06ee 0x13d2322c1f9003a) (w 0x364599820909da 0x13b60fc801d009e 0x191427685bd09ed 0x7402783450412))))) (q (q (q (q (w 0x24d4599401d83f2 0x27ac38844ed88c6 0x16842c2843708c6 0xb5c0bb846313be) (w 0x7e400e84ed09ee 0x2d3406c8345009e 0x13e2e887d6803b 0x1cb438b87910d91)) (q (w 0x7e627e804e81b3 0x1e62276c22502e5 0x1d3434383f507ee 0x13f42e88a6d0eae) (w 0x13de31a837689eb 0x2ac22c2c01d0d6d 0xcb459446459566 0x14f4156465182f6))) (q (q (w 0x2a43284689868a 0x5641ac835d03f6 0x56432283588153 0xa440e38b068c8b) (w 0xd1419886c30d72 0x194412286448ca3 0xd7411081fb0152 0x1a240ac815f06b2)) (q (w 0xcc41aa40a98a82 0x19464aa882c8c8b 0x207a344cab302f5 0x142c4ef469f818a) (w 0x149629286508d73 0x121c48c81fb156d 0x10e414646cf82de 0x334512845b01e2)))) (q (q (q (w 0x1c442358732851b 0x1b3a146c28d0e17 0x24d42d086b70ca2 0x19460548463003a) (w 0x5bc559806306b9 0x2bfc0bd4063877a 0xef4399846b0e22 0x23f4066870a8d9f)) (q (w 0x1b3e0b784630d9e 0xa32386c46b0e21 0x118c2c2816f0d9e 0xa32367c6510152) (w 0x1b3c35b816f0a4a 0x7405484630ca2 0xa364e689ee8153 0xcc2292c26502f5))) (q (q (w 0xd7440382451596 0x914322465186b2 0x1942322c17702ea 0x5bc054820900c6) (w 0x28144f740638b0a 0x2acc424865190ca 0xa2c1ac46cf82de 0x1b3c32288650ca2)) (q (w 0x8242c2816f00c6 0xb6435b40638152 0x1afa031c01d00c6 0x22ea054c8331056) (w 0xb64521464585b2 0xab4231893500c6 0x16143228733068a 0x210c08d80d88c8b)))))) (q (q (q (q (q (w 0x277c0ff80090a76 0xad40d6835d01be 0x29344868a330faa 0xd14104826d11ba) (w 0x161416c88550c8a 0x2d0c42f40d980c6 0xb6410484f70b7a 0x161406c873300c6)) (q (w 0xc9c48c40d98c8a 0x6b60ac8b290d6a 0xc8c1928b4302f5 0x16f648c848703ff) (w 0xb642de88550d91 0x3640ac815f035a 0x201a00ec063003a 0xae40c9817b02de))) (q (q (w 0x1554156846b163e 0x161416c83450a7a 0x18c2a08209003a 0x18c2c282d90aca) (w 0x3660b78848803b 0x762c282d9003a 0x6b6193816b06a9 0x2152156c1df0011)) (q (w 0x740af86cb05b2 0x1af200ec0630b0a 0xd2031c6a108da 0xe5603d8081072a) (w 0xbf21cdc1b90735 0xcfc17f42fd867e 0xc0619f830085ff 0x1dda17dc33f05f5)))) (q (q (q (w 0x26450f4555867e 0x56e1a1815a8acb 0x15f22c2c17714b9 0x16cc3b4457d84c2) (w 0x16f61a087a68b67 0x932322c33f10b5 0xcfc499424d866e 0x19461a28abe866f)) (q (w 0x297a35ec34314ed 0xce42d946bf867e 0x1b3e2d688448b67 0x2b2230dc3430c35) (w 0xcfc2bd473f867e 0x1d1616887d28af7 0x29ca126c5af0499 0xcec55745af868a))) (q (q (w 0x1d4e0af88168ea3 0x2012204c15f0811 0x236a3aac90b03e6 0xeec211843506ca) (w 0x148e29184d68eb3 0x69e15981a710c9 0x1da619381170621 0xc0c10f87ed14b1)) (q (w 0x27bc15982b904d6 0xd5c0bb86d7031a 0x1dde16b801d0b82 0x1b5a3c8c26b0011) (w 0x28323ccc01d13da 0x7444af8a3500e2 0xee41688a1902f6 0xb643878353057a))))) (q (q (q (q (w 0xc4408d8a0c86a7 0x1e9e0e8895f146a 0x1b5c3bb83530f31 0x7436b8545003a) (w 0x1bdc07e881a86a7 0x1ebc38886cb0d6e 0x5640b78a190ed6 0xd4c3bb895d12aa)) (q (w 0x1dde29f86d686a7 0x1dda1a9c01d06a6 0x28441ac4799803a 0x289a11bc23712ba) (w 0x1fec1ad835d064a 0x741a986d7046e 0x1c3c50c83b8846f 0xd7415e82d90a8a))) (q (q (w 0x7436b82370476 0x8de00e877706a6 0xd4e448874511b9 0x9b436b87db1452) (w 0x7411d86d68773 0x741dc8a188e8b 0x56427a43b9846e 0x1cbc39187330e1e)) (q (w 0x5bc11b83b90ab2 0x1ede00e86d70a8a 0x156439984f50e45 0x1cbc38783b9046e) (w 0xcbc3d44237932e 0x8dc16c89f08773 0x7436b87b70a8a 0x151436b42378f32)))) (q (q (q (w 0x1ede44382b28f53 0x27123e9c01d0dad 0xc0c0c6821f031e 0x5ea0c7c26b146e) (w 0x63c50b47d7831a 0x8cc11d83570646 0x1e9c411418f8fa6 0xd841b2837d091a)) (q (w 0x1dc03982070a6e 0xd6c0bd81d1146a 0x2bc450882d705a2 0x8dc0c782d705a2) (w 0x9b41a940778fa6 0x150c26b80771452 0x8cc3eb40778fa6 0x33415c82610fa6))) (q (q (w 0x8dc03b82d9144a 0x28445684e280ef 0x27bc13b817d0562 0x1a6432f87b70516) (w 0x283c37b84cf067e 0x1cc4397872b0e46 0x1d1411b807706ae 0x80c16c8b32831f)) (q (w 0x63c15e80771432 0x1dc50c418f8e66 0x28941278a8c840f 0x9de59984f48467) (w 0x9da119c1590466 0xc5c11986cb02d6 0x8ec1ae835702b2 0x7436b85590dee))))))) (q (q (q (q (q (q (w 0x63c03b8237040e 0x7e20c7c72f0e46 0x1dc37b833f1666 0x1c8c0c782d9057a) (w 0x1f4a03bc7330e5e 0x2b6a03bc0770a86 0x106424e418f82ee 0x1dc2a287d2840f)) (q (w 0x8ce23188aa80ef 0x1da0c7c2d7031d 0x1fbc27240778f32 0x117c1fe83690ac2) (w 0x25c004423788b6 0xa2e0ed800884ef 0x8da168c18d12b9 0x9bc52942d7899e))) (q (q (w 0xd4e599820285b3 0x263a1bec0cf0f69 0x1dc36844e387e6 0x66e0d5819a89cb) (w 0x1c1c1a982cf0d6d 0x237410e882e8357 0x1f6c4d48a291122 0x15f4448435384da)) (q (w 0x9b4421853789ae 0x9b43fb88008afb 0x1e6603b89a28e8b 0x1e9e13580cf0ff1) (w 0x6ae3cc80770355 0x1ed619f833b0dd5 0x3143ea87f511e9 0x1c1c0b18a988f6f)))) (q (q (q (w 0x1f5639780770f32 0x1c1c11583f30ef5 0x154a3ebc5d10dae 0x1f5c261822b141e) (w 0x1c1c2e886770dae 0x1f543cc872f00ee 0xb5e06682d68faf 0x1c8c398870d0e56)) (q (w 0x1a5c3f084630a86 0x1c1a3f0c6990cbe 0x1f843eb47e982c6 0x1f560d587990faa) (w 0x57c2be81130d75 0x2cd23ebc1630012 0x242be81130236 0x1b443eb8b1f08d6))) (q (q (w 0x1f541a987450f6e 0x1e721a9c1ab00ee 0x1dec2a783f503e2 0x2b9c2c782cd0596) (w 0x174433b86130b66 0x153e115847508e2 0x5cc48a831b0e79 0x1d3421886210c46)) (q (w 0xb2c1fa83f70e46 0x80c5368757059a 0x1ed438386f702c6 0x80e397807706a6) (w 0xfd615d80a111c5 0x1a6432f87c90e45 0xfd40be845f06d2 0x1c44066846308b6))))) (q (q (q (q (w 0x80c0d587b508d6 0x10c6397835300ee 0x1b5c38381630a9d 0x1dc1a982030f6a) (w 0x18bc1f989ae8a9f 0x150c39587190ed6 0x106422f83690a9e 0x1c443da80cd08b6)) (q (w 0x10c4101846308d6 0x1cbc03b81ab06a6 0x1aac20486b28357 0x102438f42038d42) (w 0xc3a1a9c6c10e26 0x129c32744098f22 0x10c625284a307fa 0x153e051816901d9))) (q (q (w 0x66e426819b00fd 0x118c235845b0e21 0x2b406681d88b1f 0x2cbc41589ac83b3) (w 0x4f22d9c0ad019a 0x1a0c37d462182d2 0x14060b185008c9f 0x1a12341c1630df9)) (q (w 0x59c19a804f0636 0x59e2e88613059e 0xb3e0b9800d161d 0x15ca0d5c1ab0e65) (w 0x125a342c26f083e 0x1dac31887570466 0x15c2119c83f015a 0x10cc504457194fa)))) (q (q (q (w 0x1d5a38fc42506c6 0x18723a6c9a70e1a 0x24bc05f80bb06da 0x1cc43918711125a) (w 0xdc3ab84a90956 0x1c3419d876b0c76 0x1c642be80770e0e 0x80c16b86c686db)) (q (w 0x8cc231847901fe 0x197c33f89a70eae 0x1b5c34c83530e4e 0x1a9a101c0770da2) (w 0x198433f8237019a 0x190c320846308f2 0x3fc1d28499118e 0x1aec37f84cf095a))) (q (q (w 0x14ec19d86fd0e06 0x1b1c16b86c286a7 0x11e407f86a10d82 0x269c3ab823308c6) (w 0xd4c34c865f0cfe 0xdb40d580770a76 0x17cc0e086708467 0xe94367851b0a42)) (q (w 0x1dac3c68549099e 0x1cc439186970cd6 0x1d5c25484ab0e56 0xd4e03b86d10dae) (w 0x197c26783d9046d 0x1cac23186990cfe 0xcac21a8144846f 0x23f451b84250872)))))) (q (q (q (q (q (w 0x3340b487f908b6 0x1c359814580aa 0x8dc0a2873a87b3 0xd4c231847907b2) (w 0x6ac03b86d10dae 0x516119836d000e 0x514119c53f0355 0x1c642be81ab0a76)) (q (w 0x8de3d38008828b 0xdfc39e865d0695 0x1024201844d062e 0x12a425587110e62) (w 0x1dac31d875714da 0x1c1c38685d10c26 0x51411b84e50dae 0x7b41a5435380ee))) (q (q (w 0x12ac3988947069e 0x1d5c02785950c26 0xd4a1b6c7070ba2 0x14da1a9c1ab0a7e) (w 0xdfe136831503ba 0x1c443db84910d6d 0xdfc11b86d10012 0x1c640a2807706a6)) (q (w 0x7c42498336828b 0x133c4eb85210d26 0x1c1c39182cb059a 0xecc398836d0e56) (w 0x12ac34b866b0dee 0x1c7c4b641f18eae 0xffc27342cd8b66 0xdb62bd872a86a7)))) (q (q (q (w 0x139c5758089114d 0x173c3b587af06da 0x1ebc56c436d8b52 0x1dc19e86d70ed6) (w 0x6ac29f81450dee 0xd4e1a98722828b 0x9bc3478571123d 0x1c6216cc00905b2)) (q (w 0x281c2264145828a 0xff43b5863b0e22 0xf663ab84a70942 0x1caa1ffc1450f32) (w 0x93c391873115a2 0x128c1fe8051062a 0x1a64253867f0942 0xffc0a282370eae))) (q (q (w 0x14ec0d5853f0f32 0xb5c59943ff8356 0x1c3439187310e56 0x1b4434c865f0cfe) (w 0x14fc1ff846300ee 0xb5e0d5853b0356 0x1cc41d98ad50e55 0x129c251839f0e46)) (q (w 0xb5c19e86d70eae 0xf621ffc14500ee 0x106c59143d9867a 0xf6442584a10946) (w 0x51416b833d07fe 0x162c48b43d980ee 0x133c06688f308be 0x1c8c398872b0d6e))))) (q (q (q (q (w 0x197c23184a507fa 0x1f9439543ff8d32 0xe7c39187310766 0x11e434b866b07fe) (w 0x12921ffc46b0e22 0x11ac388837d1646 0x14ec1ff437d88c6 0xb5c19e86d707b2)) (q (w 0xb5e03b81ab028a 0xb5a1ecc0a110dd 0x15f400442d78466 0x1134503871087ff) (w 0x1c44235876b0c76 0x10641ff8233067a 0x1dc25083fd083e 0x2a4a119c14505ae))) (q (q (w 0xffc187841f1116 0x12d441e440984da 0x116c1be81d909ae 0x11ac3d787110832) (w 0x10243ab876b08c6 0x8cc253814505ae 0x51420487b483b3 0xb5c11981d900ee)) (q (w 0x1c242ea845a828b 0x1b5c3ab846308d6 0x1dc08986d1134e 0x1b4459a41d981ee) (w 0x1d32119c009021e 0x19e43cb86f90672 0x1dc11b823308d6 0x80c38c4233828a)))) (q (q (q (w 0x1c08981d9084e 0x1c420ecc1450466 0x80e235858f0b66 0xb320f8c1f10e31) (w 0x11ac1018711013e 0x1b5c3b587af03e2 0x152403b81d9067a 0x6ac29f81450356)) (q (w 0x7c608c8a2e83b3 0x1c1c3e383b3066d 0x8ce3bb82038dee 0x8ca11bc0f7022a) (w 0x3dc11b80090222 0x6ac03b81d903e2 0x7660d5853b028a 0x27c004804d1541))) (q (q (w 0x514136881d1072 0xd4a0f8c4d703b2 0x1c642d487630ab2 0x14fc388833d0dae) (w 0x7c40ec81ab00ee 0x51c07282b68467 0x93c0b4819b00fa 0x191435b85d5062e)) (q (w 0x129c254816705fe 0x12437b87230766 0x1c1c2e783e90086 0x2bcc00487570406) (w 0xcf407b85a90eb6 0x1c6403b81450dae 0xdb437b416783e2 0x1b5c38c8077067a)))))))) (q (q (q (q (q (q (q (w 0x59c23a847103e2 0x59c00382d882cf 0x14fc11984d703b2 0x28bc0a241678356) (w 0x8dc004419b82ce 0x1dc0a281670336 0x27c2b941678356 0x135c0b3819b813a)) (q (w 0x21720a2c14503b2 0x14ec0a241678876 0x1dc3f441458356 0x133c50a4145828a) (w 0x7c6203840083b3 0x117a101ca291499 0x76c18a402b8056 0x9bc20e85728467))) (q (q (w 0x1c08d898a846f 0xade1d8849c84df 0x128a166c0cf12dd 0x228216bc3b10236) (w 0xb6626d8009102a 0x1a4215bc2b7104d 0x133c2ad42ff81ee 0xd4e4bd879e867b)) (q (w 0x168440782f10ad9 0x7140df825085e3 0x1cac4ea871886db 0xec61e683b686fb) (w 0x86012802108bd 0x1bfa200c10b092d 0x58c37d440782c6 0x107e1d2891a8813)))) (q (q (q (w 0x1ada213c10506bd 0x58c3ab44398906 0xd841b184b888f3 0x136e12389c08923) (w 0x1e92272cb1710b9 0xf6c43e4521830a 0x156e03786d68a6f 0x1fea200c8990801)) (q (w 0x264428456d8496 0x121c4ab4571800a 0xf44125816d0aae 0x12e42bec3d707aa) (w 0x14f426b880b0b17 0x16ce44c837c8b1f 0x1d8c3dd853709cd 0xcfc2d486970b9a))) (q (q (w 0x1c1c0b1871905ea 0x16ca273c4a71012 0x14de4ee833f094e 0x14da2b8c5710f01) (w 0x14de38c810b0a76 0x16822d9c58f0975 0x11042b788890ae2 0x16cc2a0858b086a)) (q (w 0x12ec24884e70a6e 0x26432b44e785ea 0x1674274856a8a6f 0x58405985ae8ad7) (w 0xbac3f989c08ae3 0x58c433887c8b17 0xfcc0b185cc8b67 0x2c6420f872a8bab))))) (q (q (q (q (w 0x1c6419f84a70a82 0xff4200441f89ce 0x107c248885d1632 0x139c38c833f094e) (w 0x107e1f987148803 0x1d5c31281610d61 0x20f22f9c57d09cf 0x190639584d7162e)) (q (w 0x118c19f84a708f1 0x190e40487070802 0x1cac1d2833f1235 0x14ec39746578e32) (w 0x129c4ee86570c4a 0x195e2008463067e 0x17ca2bec57d1631 0x15f4231833f094e))) (q (q (w 0x12e432186570906 0x1006200843b0976 0x1aba2bec3790ee5 0x10343c68729108e) (w 0xb2c2df45f38ed6 0x14540db85568597 0x5960b286c4836f 0x2702321c76d0e01)) (q (w 0x9b44314657848a 0xac3a2465d9072 0xce453f402b9002 0x145443085568ce3) (w 0x1396272872a8cf3 0xdde4ef850f06ed 0x270a347c2691339 0x234c4984691952a)))) (q (q (q (w 0x1a8620086f68d27 0x1a3e188868f061d 0xdf42068471084d 0xfbc3dd872b0e66) (w 0x1d5c2e6869707d6 0x129c40487710ab2 0x1a9e3be8882884f 0xf9c359c3fd10ed)) (q (w 0x2002361c3a5081a 0x2a720ccc19901a2 0x1b1e5258905009a 0x1baa381c1b500f5) (w 0x6d4022470982c6 0x1bc43da840c808b 0x111c21341b5894e 0xdfc1018794884f))) (q (q (w 0x12ec0da842706ff 0x1f0441e83fd083a 0x14f426b880b0802 0x101e2068406836b) (w 0x6d4384837f137e 0x1f0425d8401094e 0x202c41e841d07fa 0x19020dac53d09ae)) (q (w 0x129c0da86d10f82 0x6d629e84d71016 0xdfe3ab846309c9 0x124425386d11012) (w 0x101a213c53f0a7a 0x2c94241885d07fa 0x14fc25384270da2 0x14f40da88090922)))))) (q (q (q (q (q (w 0x101e44d859a836b 0x6da0dac1b50e31 0x12e41e883d50496 0x14f426b880b0922) (w 0x12ec0da86a1064e 0x6d60da84bb0b1e 0x66441c888b0d8d 0x234c54e8692836f)) (q (w 0xfcc3618724884f 0x1734056806f0f1e 0x1c1c0b189250d36 0x1d2436b87c1094e) (w 0x1c1a272c1b50a8a 0x1d24272846308f2 0x11e62a287c1094e 0x200c0bd8a8f0089))) (q (q (w 0xcac09982d911ba 0x13c427981310652 0x151423c81990d8e 0x100425d81b50dee) (w 0xb661f98724808b 0x1c1c0b185cd081a 0xff40db87490f82 0x1514022880b107a)) (q (w 0x12ec20084a70dee 0xc407a4045836a 0x116223cc2ef036f 0xe9416c44e589e2) (w 0x1bc16cc3e707ca 0xda4263864d0c56 0x34c221846102b2 0x204a278c80908c6)))) (q (q (q (w 0x78c0f98175006a 0x1c13880750626 0x1b1c36b879709e2 0xf5c2418907094e) (w 0x4a403e44f188f6 0x110c0ac85988b1f 0x2b400d86d70b1e 0x66445784610e92)) (q (w 0xf5c278800506f6 0x118c241847b0e6e 0x2024248890709ca 0x12ec02285450dee) (w 0x13962538401036a 0x13a40bd8a8708bd 0x13c62ce880f0b42 0x1b8c39285710d5d))) (q (q (w 0x13c424185718cda 0xc4c36b81bd03aa 0x133436387970012 0x6c2c7830e89e3) (w 0x131a2ccc8cb0042 0x125c31e864d164a 0x15c22cdc80901ee 0x120c2cd8313037a)) (q (w 0x66436b859908c6 0x12e41e883d709e2 0x107421a85690ac6 0x133437b84e507fa) (w 0x6d425d80450a8a 0x220a189c4a70802 0x13964e18691000e 0xf44025c04b0361))))) (q (q (q (q (w 0x15a400484b9062a 0x1bdc272841d086a 0xaca278c4790802 0x64e1368a610326) (w 0x13c620086f709e2 0xc540de8a150e55 0x15c6263864d0cd2 0x1184032836905b1)) (q (w 0x1df418180d300a6 0x1934315857104e2 0x19c439242d9898e 0xff424a83a50dfe) (w 0x131c32a861905b2 0xb6618b84cd164a 0x125638386710e5d 0x13c4231848305b1))) (q (q (w 0x4ec09888090762 0x64c36b81330272 0xc4c195832902f6 0x10040da84bb0dee) (w 0x64e2a28045094e 0xa445787370361 0x64c00188830ad2 0x4c409d832b0266)) (q (w 0x6d420086f70626 0x1b1a09dc5450976 0x159c17841938332 0x24ac16cc9c30363) (w 0xc443be81d502f6 0x25643cb8953061e 0x6c418742f18dee 0x84065801b0b1e)))) (q (q (q (w 0xf4417880291196 0x1bdc0c986f707ae 0xc5423c82d88037 0x1a9c0bd804b000e) (w 0x5ea025c32b12b2 0xcac4ac804b11f6 0x259428684f88097 0x12c001837b02f6)) (q (w 0x4c409c832b0266 0x25641eb83d10036 0x1e5c353401b8dee 0x4e63a484e68097) (w 0x202424186c708c6 0x64c0cc81388327 0x120c2318809094e 0x195430c84948273))) (q (q (w 0x202436b8b25098e 0x20720c9c48308c6 0x64a0d8c26d080e 0x1bdc00d8139062e) (w 0x151409d880b0972 0x12ec20084a7008a 0x5ea00dc719036a 0x1a9c18887d903aa)) (q (w 0xd6c1ac81af0f2e 0x9140d64045864e 0x4ee272813985d2 0x4ec21d81390919) (w 0x4e6193830f0ad2 0x1140ac816b0be5 0x4e4405883d07fa 0x1b343cb87d1094e))))))) (q (q (q (q (q (q (w 0x7540bd83270d8e 0xc3c134804b0622 0x151437b83270f2e 0x6c20081b50922) (w 0x32c24640458976 0x12e01484610876 0x129c3e880f71041 0x12441bd804b07fa)) (q (w 0x1d540b582f28273 0x9a40ba81f306b6 0x4e4188830f03c6 0x6643668003064e) (w 0x12ec2a284010dee 0x1c6402281b50036 0xd64172875e808b 0x4e6193816d06b6))) (q (q (w 0x100400d80450dee 0x1cc43c401b8976 0x2c942f9404582d2 0x135c10180450ee2) (w 0xffc4df8640808b 0x129c02284270262 0xff437b841d0fa2 0x100425d81b5107a)) (q (w 0x202c25c83d707a2 0xdfa022c01b09ae 0x19743a4870702c6 0x1bdc3e884a7008a) (w 0x6d400d84d71016 0x6b2022c4910802 0x5642f9413b85d2 0x9a42f6813b0886)))) (q (q (q (w 0x125c07b830f0d1e 0x80c4df86970f76 0xc9c3e884d7084e 0x1c6c29086e28327) (w 0xc440de840d00de 0x1a5c3dd849701ee 0x64c32e89bf0dae 0x12e41eb8045064e)) (q (w 0x12ec20084a70dee 0x10741fe81b50fa2 0x6c26b880b107a 0x266c38340458e32) (w 0x21742b387f08327 0x1c1c2ea872e8333 0x6d40c9c7710326 0x129c0c941ad894e))) (q (q (w 0x4c414583148327 0x151c13689b30d8e 0x1bdc0d684d7046e 0x6c20084bb036a) (w 0x12ec20086f70272 0x1162a1801b808a 0x6a09cc43502cd 0x149c44841678a76)) (q (w 0x6b618783150652 0x3b20b3c1670325 0x123414a801f08ae 0xff442e856f0096) (w 0x4a40968797092e 0xc9c253830f01ee 0x5b43ff404b8272 0x215458d835a825b))))) (q (q (q (q (w 0x12c134812d02d6 0xc9c4ee86970f76 0x6c2a084910d9a 0x11425d86a102ce) (w 0x149c0988a4a8097 0x12ec09c865d035a 0x9b400d85410922 0x10d42208a92825b)) (q (w 0x114096804a8273 0x61437240458d42 0x158c3f8404b8e3a 0x162c0bd412d90ba) (w 0xc3418781d70252 0x14ec3f881990b02 0x1b342734129864e 0x14ec09484631632))) (q (q (w 0x59c2a186a113ea 0x124402284bb094e 0x14a2094c01b0a82 0x4b448f80d1055a) (w 0x4c4401402b8056 0xac0d885271496 0xf341ea84910976 0x4e425c853b0a86)) (q (w 0x6c02285410252 0x6e38c84010dee 0x1bec35d863f0dfd 0x24140268a4a8057) (w 0x2ab42858938808b 0x4a631c8452809b 0x29ba096c36f08a5 0x1592098c1511056)))) (q (q (q (w 0x9c06a817b0646 0x18d451b82b51506 0x188a09cc2db1436 0x16820b3c47308ee) (w 0x13220c9c2d513d2 0x28e20ccc3eb0956 0x6b615a845b051e 0x29120d8c0af0b89)) (q (w 0x23c30e41b5822e 0x67c4ba41f38856 0x84c043803f0026 0x17f40aa8153042a) (w 0x1322101c2830ec6 0x69428342378f72 0xd3c101834c834b 0x6b42d142038c32))) (q (q (w 0xe3443d82b8835b 0x120c170845f035a 0xab60378156852b 0xb6609f873701e9) (w 0x212178c5e102ad 0x1362179c0ef0e6e 0xc428a431387a6 0x4fc073808486f7)) (q (w 0xdfe19c8ae681cf 0x191201ac3990069 0x172435e4399838e 0x25c18a43b18bb6) (w 0xc243ac43d384d6 0x51438243d784d6 0x1006267872887ff 0x9ba203c66f0a61)))))) (q (q (q (q (q (w 0xf8a028c1e300a2 0x1440f041e39126 0x2a409886ec80a3 0x4c625384c88153) (w 0x1a6c44e85cb0ef1 0x103631d845283c3 0x114a213c97f0d2d 0x55e24d815707be)) (q (w 0x1a6a215c3271491 0x3243c4443b8a3e 0xfe4042402f805e 0xc9c188444180be) (w 0x115e1728b108887 0x97a050c0a104e9 0x68c2f1425f84fe 0x10ee1d2843a88e7))) (q (q (w 0x54c0aa80bd01f1 0xc3c346830c81f3 0x10a401e861c88f3 0x2bcc080887d0116) (w 0x1ebc0a9800d0c62 0xe1407e883f0ed6 0x188a01ec5cd0eae 0x192a080c46508d2)) (q (w 0xfb431143858c5a 0x6bc43a43f187e2 0x1282246c35b06b2 0x19d2248c49d13a6) (w 0x20720aec33b02ba 0x23740cb893f09ae 0x1a5a24ac1db03ba 0x1bca24bc8091346)))) (q (q (q (w 0x191225cc7150216 0x7fc1ae44cd84b2 0x144a0ffc2db1232 0xff424d44e5872e) (w 0x114c214840e89cf 0x2b040a944f188a2 0x2f415f82c30636 0x1f3c44e873d0ec6)) (q (w 0x13e61a388090b52 0x2af417e83190b7d 0x2aa44b0450b829e 0x944285883f0d16) (w 0xd1c40485a90b9e 0xb0c034806d0a17 0xd341a784f90636 0xd1c40485d10c26))) (q (q (w 0x14561e588c089f3 0x1c08c888d0775 0x14a60b489ce8a3f 0x140a2b1c16f0109) (w 0x1fa094c0c10252 0x2c0a1cdc39b13ce 0x296c2898363072e 0x24921cbc26104da)) (q (w 0x58435645139012 0x2c94523835c8acf 0x2b84571456982b2 0x108c21985a08ae3) (w 0x2c6441f44239472 0x3dc2b48345015a 0x9ac13084230942 0x324068857104da))))) (q (q (q (q (w 0x144a211c2af0f22 0x2b413684230272 0x1e44064856901a2 0x27fc2274423855e) (w 0x10ce34c81210eae 0x150c2f683d7043d 0xac436b826104da 0x1e4406882af0fda)) (q (w 0x23e43ac43d78846 0x2b4135826d0ad2 0x150c40480d10192 0x108c1eb89a30dae) (w 0x24b21ebc2af0f22 0x48439887191672 0x1c444d188090d32 0xf5c06880c9015a))) (q (q (w 0xd5a1ebc79104da 0x108e2f6821f0606 0x1b5c00ecb190039 0x34413681390ae3) (w 0x1fb41eb84230192 0x98415782b10f22 0x11e1e780468273 0x352189c3cb0625)) (q (w 0x291206ac47b090a 0x2b428943cf8226 0xf3c27b85010dae 0x296c287817b03aa) (w 0x14fc1368261009a 0x1c1a026c139055e 0x1f1422743398672 0xce43b543d7909e)))) (q (q (q (w 0x8e41cb44239012 0xabc1588545043e 0x1c4026813903b6 0x10dc21242398272) (w 0x8e611c86d68563 0x4f405380dd1605 0x15a4280811300aa 0xabc09c815906b2)) (q (w 0x13de22a8652886f 0x2b40d983570a25 0xabc52d84370472 0xc422b4c26d04c2) (w 0x2c641a280ad11f2 0x9842b4817b03aa 0x10dc11c804d0272 0x1cbc1158706886f))) (q (q (w 0x12ec27b826e8ad3 0x13642a3850d079e 0x167c06a83cd07aa 0x9be00189370b42) (w 0x128406a8a390b41 0x168216bc00305ae 0x14a158c9290562 0xc94100850115ba)) (q (w 0xedc2a388fb02f6 0xb5c58c8345015a 0x10dc182830304de 0x4e402682390412) (w 0xd94136826b04c2 0x14e15785a11416 0xe5c0ba801d0665 0x8e421b80530a82)))))))))) (q (q (q (w 0x14e1578261009a 0xc9636287530e29 0xaa1dbc22b0c2d 0x150419283b700de) (w 0x14044b38175072e 0x118c18b8345015a 0xb5c4d38b1900a6 0x10dc182830304de)) (q (w 0x4e402682390412 0x984157826d04d6 0x760268239003a 0x2142a3831307f5) (w 0x6cc289815900aa 0x296c288850d0372 0x98400e8327148a 0x10dc1818305015a))) (w 0x4e402682390412 0xec26d055e 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289410566),(13,133605495619799),(14,1121499123834839191),(16,118761685377159),(19,6899911046515666509959),(20,118761685926023),(23,6752269527285920596103),(26,977373488317800582),(30,38689020838439351058956317),(34,1094478076094898315),(35,111611974221965),(37,8855473083357954695207),(39,4722911475605067776056),(40,73148646149317538956542123),(44,8523418197380820164758),(48,1966161),(49,963856092365529116),(59,136352395354240),(72,8117414157133615882380),(80,1089987120515678387),(84,86446239720617420114886678),(97,25993897478173524536410118),(106,9187455941986816770182),(108,106115221495961),(115,4462667441651053942844626727805068),(124,123623216872459410591686670),(128,224306345467980),(134,3320675157441081655311),(142,14631256091),(143,119859250954395),(144,3449175),(148,3210102802481504583694),(150,1540287703248683030),(152,1585388573459873824),(157,7121285482350571135129),(162,9150620989088540393593),(171,7018560560291902968519432794750998),(173,1288059731944095769),(174,11806492703664504242205),(178,1080949679992610849),(179,224306345377817),(185,222104838832168),(192,13208413748962376736809),(199,8929093428670369226921),(201,1121515066753458342),(204,1585337443686129696),(205,133605830647955),(210,36271648864101102483046444),(211,8486331036855090684078),(213,9150666050926625734784),(214,616567288136468207895427080342),(216,1841985993033465862),(218,8080516178031825715357),(219,7969822195093433688212),(230,17531121683048928624328710),(236,13355960682153648021546),(240,2596448044912359161173876716994592),(241,2951812352252961832974),(242,579413066993516285054074077322),(248,34759827421229969580310534),(249,28110587807869520008265734),(252,38690090848697359949873208),(254,12953428125),(255,1121502422638190752),(257,1072094762045722965346804301838),(258,157233317150742),(259,1094495670428688586),(281,842270998598467723),(283,1508776250087964704),(286,1085473625686343855),(294,544971292731113504),(296,17833685210871661313736710),(299,136355885252797),(303,34456636623030742931537938),(305,828762948898177171),(313,73450582456316567458594962),(315,85222285721734),(320,112443752355270242096283730),(325,842269349062525062),(326,616567288431679147526644490420),(328,103916131229862),(330,616567288431679163469495738518),(331,121508719665298),(342,1288063581442752534),(344,9187568539678109270162),(347,1053963273782313099),(355,1842038771873669164),(357,14315218372491477352488),(358,8486488680434569994374),(359,15717659162145441464860687),(360,7121294495598079500455),(364,4239479217460481894408915371786376),(376,576494838908895246),(377,547222696003848361992449523848),(381,1414163272303001642),(382,1414163272303001626),(383,11585253399457786454071),(384,1414162721943142426),(410,96718788228419618550841369),(411,576493741612023834),(412,12885418031),(414,35063092001903540909523014),(425,73450766923757856256327884),(431,34457559077345613054541842),(438,17833685210873310782750726),(442,14462706768234112671750),(443,616566985831226315848868618414),(445,614091105973980459234118279305),(446,1558374128561127450),(447,508942496047685664),(450,38689574294820702671994942),(452,118211527385238),(453,995413729243398294),(457,136903225057464),(458,53198934889711962890010758),(460,4722848400468722704410),(461,4726370943268103663863954989482118),(462,7969930299079226622057),(464,3357699280217485934598),(469,1558304301049856011),(472,1292580925569687590),(473,128655343083563),(476,869290946961080477),(477,1053962723422060682),(478,106115221528733),(489,842273747041968275),(491,6937183316949163393809462680076310),(492,116010826260627),(504,224307956056145),(506,8929174493463661822102),(511,74961887183172657988239424),(512,9150638968851158327395),(515,1747458235386396716),(516,119859653066785),(518,1932092074401251350),(522,118211795427475),(527,131956025802833),(528,995415378779332754),(529,28724166703),(531,4722888963653842223154),(533,106115422871709),(536,542278793643060783018334748694),(537,542264285573814571098813235222),(540,136903762042904),(541,4722852930459380727850),(544,8892253978219376779400),(545,869297543829495962),(548,38689020838453095155851296),(555,1121529913448865973),(558,968382781602865235),(569,33853797224871843798065196),(572,8633923006042299809964),(573,136903762043084),(578,136903761952921),(579,1121502421899804825),(580,1117020815256895700),(582,869298094256513184),(584,8117553796211801292946),(586,73449143452635238231269527),(587,3408064),(599,224306613780509),(600,824194469158314016),(604,1080983769819512859),(606,1094495120471548054),(614,4722884429266077171738),(617,224308023312483),(621,1121528811319795872),(625,1504264404861640718),(626,1080992019110371496),(627,1558361475654434842),(630,14905478146905801613352),(632,846853145309220564801958363154),(634,316949224269467305101136216096),(636,2398355985198423080992),(640,12886179873),(641,1288077325875019790),(643,36271648864101102147436584),(644,297139463225581012236298698758),(645,10801235121241416860097930748334522374),(650,923349534779752584),(655,1053962721878720659),(656,38689426536200734379425806),(657,15906685155),(658,1094475326778867880),(660,7969898749689559433364),(666,38689795588179647172706326),(667,102266997989527),(677,316949224232461206070567043104),(679,6789108968389319221384),(682,11142315338119512449038),(685,1425423),(689,7674714826158548025480),(690,103366643605651),(691,126454038577185),(692,131954280636463),(693,75264635376620353927921863),(694,132504104640672),(696,131954348843182),(701,11585037213481465954351),(702,968386083560824967),(705,136355885498585),(706,1121529363625943209),(710,1020120928945452853645913292880),(712,972895730301067417),(714,4722911482202137542712),(724,28992077886),(727,508957338582122518),(729,38689020838449247670509627),(731,213856219643910),(732,264937908971150434294726705166),(733,216055242899462),(734,4722830383871055749134),(735,213308745809960),(736,106114751733806),(737,222652312666118),(738,224851335921670),(739,224853617901608),(740,3449143),(741,3481969),(742,576511335207518240),(743,3547451),(744,27717009470),(745,132503232192684),(747,3383583),(751,576494840318263322),(754,218256548134952),(755,3187043),(756,106114953125934),(757,17531343052985563827470346),(758,106114953126063),(763,3383599),(764,9150639005139001606187),(765,18740084387141758123950094),(766,3547439),(770,4722645736286467702806),(771,3547447),(772,13208332681418425950255),(774,990912328639144083),(776,38688983926947801253593150),(778,3088705),(780,3547457),(781,1396163716999209010),(782,3099395317538511470598),(783,3318099),(784,6936682921528952782988),(785,224306009833544),(786,62128581705790),(787,826975986097646090927729082438),(790,22482518078),(791,3514703),(792,3514715),(797,3514711),(798,3383643),(801,8855301932278463569979),(802,576493191252230170),(803,3431499767861029175324),(807,981890282352779328),(808,767614100285683728870908674075),(809,986403780672577675),(811,136902151053472),(815,3449191),(816,3481959),(818,1085473625619144864),(821,3416427),(828,614091105973980459235259318432),(829,576493741612089370),(830,3481963),(831,3449203),(833,126456722931745),(834,1094498968963309715),(836,869289297358069913),(837,4722645736836559159318),(842,1116994424628682904),(844,28186771518),(845,28455206974),(846,4722762847470307754006),(847,828762948898070675),(852,117659959230487),(857,972895727079022663),(860,9187564043225643098295),(862,1396163716999208998),(863,11437499272096421175318),(871,193522167259168),(873,8486484158686758821927),(874,891425031574052344718489354278),(878,4722645732437975711782),(883,9150620988537844391975),(897,6826088033726422433932),(901,16644751449),(903,136353804386393),(922,1504264404861640778),(923,14832836817),(924,2629919),(925,1117019161626460249),(926,4722659250934311682080),(927,11585037196439035723823),(928,2941215),(929,38688024556625685391785998),(930,73450729886136376067539078),(931,119311441690777),(933,193519952724033),(935,1035947773545725979),(936,4362567736),(939,576511335744389152),(940,73148646149317537614151818),(941,576509136184262688),(942,38689869460746876463071270),(943,12953485489),(944,119311240405195),(945,3547423),(946,7464226349789387355817909219360840),(947,91277699689437103546294314),(948,986394433816969373),(949,28723642430),(951,101167351095319),(954,1288079525166710798),(955,1974318),(958,1094477525801844870),(959,11437526296992653131814),(961,1121523864993988761),(962,103914385440826),(963,106115288629401),(965,96718788228420168709439520),(966,3514721),(967,3481935),(968,842273747645841542),(969,707150362641645626),(971,102814874558598),(973,3416379),(975,1094495120471548102),(976,3481903),(977,3247018808627060539418),(980,1892398),(981,1040432131183337622),(982,1117010367546597430),(983,3514655),(984,1121530462063755417),(985,213310893555784),(989,3416411),(990,136904834941030),(991,2744607),(993,539802914745270831757384581259),(996,13208413754460270542886),(997,1771099121151471960078),(998,1035930179346415643),(999,576494839311548430),(1001,106115154428032),(1004,102816753819802),(1005,1859759),(1006,1918659564040838266886),(1007,32340684347767820887670790),(1009,91277847263391892178780174),(1011,4722848401019082522671),(1012,1572897),(1014,101167351849095),(1021,106115020226720),(1022,58337054090517623562469515),(1024,1094477526070509718),(1025,1094477526070542490),(1026,869297544030929050),(1028,1572993),(1029,133605831188693),(1030,1094498968963555482),(1032,118211594494102),(1036,120410617782426),(1037,10551929457416452915225),(1038,1094498968359362743),(1042,3357699280767241740306),(1043,1053963273782313164),(1045,1288079525166710806),(1048,38688873214947163669479446),(1053,193521630543904),(1054,1117026313418997970),(1055,576494839311581206),(1056,202317723697256),(1063,4722830402015614976022),(1065,100616656593031),(1067,6789122479188201341063),(1068,576509136654090295),(1074,8486331036855090659496),(1076,1288077325875019802),(1077,13208413754460270772294),(1080,1121529913046130869),(1085,1080992019110232231),(1087,8486470663287348846742),(1088,869297544366366874),(1094,1053958323832209555),(1095,4722659250934311747616),(1096,1117026313418735794),(1098,3210111812980367835146),(1102,4722659250934043246624),(1103,186368428949510),(1106,106115489857593),(1111,118211594018951),(1112,224851335962634),(1113,132504104698013),(1114,183624683593798),(1115,15090940898555117887506),(1116,869298643475431581),(1117,132504104665241),(1119,6937411063155642406598053234081868),(1121,118207567044679),(1122,1630361895557636173),(1124,8966104026352293486731),(1126,1089975025887764626),(1127,8929066404872709161106),(1128,38689020788899753345892374),(1130,1540287703315832914),(1131,1058452027854921882),(1132,120960977158219),(1134,1094477526137757862),(1135,121510733349021),(1136,1121502422705299632),(1137,8929061901822569136274),(1138,108203104088588605979025455),(1139,1540294300318351379),(1141,1121523865061171353),(1143,8929070911221921120426),(1144,32039854976035745423245318),(1147,134706416484541),(1150,7969817691493806317718),(1153,986403230916870298),(1154,1094478076094898330),(1156,6494033124652764741768),(1158,73450729886136926427529384),(1160,9187564044322335940742),(1161,986399382491603098),(1162,1842034374364004401),(1166,8966176086144348250251),(1168,1121529913046376658),(1170,70371898556438),(1171,869298094323531929),(1174,12618090910408166268950),(1178,1121523315305357481),(1179,134706416558269),(1182,106115422855328),(1184,224854087524358),(1185,1747432393037717551),(1186,222657211752454),(1188,1819489987075645487),(1189,102816485294234),(1194,106115557032093),(1196,1121529913046163637),(1197,869298644482097320),(1204,864795044317896860),(1206,1035946125889290374),(1208,1094498968963571890),(1209,1094498968963571893),(1211,8929066404873044705419),(1212,73147133372170714242826386),(1213,1040449725651321031),(1214,599232499111764944048062873734),(1216,1094495120403939478),(1217,11437499272096421175334),(1218,1085473625619234989),(1220,13060772240176380764199),(1222,1657395039200673840),(1223,1504258906229702670),(1224,183626025746446),(1225,1540279456911474743),(1226,7674768869354546372744),(1227,1245217),(1228,1080966175620202523),(1231,824256600088977543),(1232,1117026313418776754),(1233,1572927),(1234,1035945574924869696),(1235,14631010397),(1236,134156727500975),(1239,1504261105521393734),(1240,8966153565944704819334),(1241,968374537145409671),(1242,1277985),(1243,1974499),(1244,8486321992267675230262),(1245,869297544769216672),(1246,6789163015433339715732),(1247,1491007),(1251,792729753094504583),(1252,1080992019110371495),(1253,9187577558973266985127),(1254,75264561576132708304060583),(1256,7969898769480768733332),(1259,13355929156955920621615),(1261,9187347846252058771629),(1262,2031745),(1263,1121523865061171383),(1264,136349643120727),(1265,15704219723),(1270,106115490054319),(1272,106115221545120),(1273,115459191160925),(1275,183623811121199),(1276,1585337445162614816),(1277,73146875099735434166681735),(1280,13208386729564038815782),(1283,15435751495),(1287,136354877808745),(1289,1558304301049856026),(1290,1630361895557619754),(1293,9187564022332975931565),(1297,132504104698040),(1300,9150679559526753444023),(1307,842273747646120104),(1308,134706416476340),(1309,1099011914909573335),(1310,1094495120471548039),(1311,1841985993033531402),(1312,990912328102273181),(1316,106115489980573),(1317,1094478076094898346),(1318,1094477526137757831),(1320,120410617364555),(1322,1040432681274720431),(1323,8523238036351483216022),(1325,1121529363692978356),(1329,576501438931779598),(1330,1094495120404078731),(1333,8486484121854260568154),(1334,544983938792669216),(1338,183623408468015),(1340,869298093987987513),(1341,8966176069101918019757),(1344,1819518574713471015),(1345,1121502422369714342),(1346,968358042658816138),(1348,216198623187435542),(1355,124806113878154),(1356,576522880616480800),(1357,846779546430816403),(1359,6936696433977169445003),(1361,1094498966614499475),(1362,1914089222441812010),(1364,213858971246598),(1365,27717009467),(1369,106115020071065),(1370,226506979377184),(1372,792729753094307879),(1373,1121529912375124149),(1374,213858702778378),(1376,2176950012070290743302),(1377,1121502422705283232),(1378,222654258888719),(1379,1089998668676251814),(1382,8892267487368991449230),(1383,75264561576132708304052391),(1385,4722848421910810181674),(1387,1010267275345448851108805279782),(1391,12322825909438941159438),(1393,9187577548526832779416),(1394,1288063581442801686),(1396,134702188167317),(1397,4722776344524556075030),(1399,981902378725490711),(1401,4722776352771094609946),(1403,8117414164280642871450),(1404,8707655931444491026493),(1405,837769592356388891),(1406,55617266144289887205113992),(1408,65288783476248604570755222),(1410,4722884429816101527578),(1412,1121529912375025817),(1413,1094478076094881946),(1414,1598813605334491183),(1417,10551816865776501235726),(1420,1966209),(1426,12886147105),(1428,10470228001),(1429,1080990361923018823),(1430,1117012566838542363),(1433,16644243545),(1438,136902151053469),(1439,106115221553309),(1442,74962255937879907695575072),(1443,8929075414271926919334),(1447,8965959893569615552647),(1451,1117026313419038930)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2569789,get4 s2569789 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2569789 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xae57287bf14e9 0x13616f850f14b5 0x13415c8a57159d 0x984136817b05be) (w 0x1ebc3ba404d803a 0x15a42a940538ed6 0x1f640bd41399012 0xd0c17841a98352)) (q (w 0x2de05b84508367 0x272454141b988da 0x8e61328abb08ae 0x21ea03bc9dd00ed) (w 0x7415c426189de 0x99616d8a83003b 0x1592135c023169d 0x6a2137c3d303ea))) (q (q (w 0x220d4c80303ea 0x2a5c40e41f58aca 0x1c1e9809b04de 0xaec0d4890484df) (w 0x1d120d4c26d056a 0x6a40cd87db09e6 0x9b4002826f0576 0xabe23584c684df)) (q (w 0xb7c00ec01d0565 0x16426b42b38322 0xd5202cc9710832 0xaee0b7824505d2) (w 0xb3216bc2d30d3d 0xd043b342cd800a 0xc1619f8b1285e3 0x27e2022c04503e9)))) (q (q (q (w 0xcfc2dc41f58b62 0x5162d681448627 0x17ea192c3610af9 0xcfc5754397868a) (w 0xdde35c8376876f 0xffa1e7c5b50b65 0xcfc22443fb9012 0x10de2d8853487ff)) (q (w 0x152a07cc34301f1 0xcec10143438b6a 0xf619f803c8407 0xcee1a388090699) (w 0x7e20a2c5890289 0xd0429041f98b56 0xd362d88a98867f 0xa521a2c345086d))) (q (q (w 0x120c51e4295819a 0x8ce08d8232886f 0x1232096c0c10259 0x8c2224cab302d6) (w 0x98222bc5e50c02 0x256c4704261871a 0x15c21c6c07713b6 0x13942cf44bb8a86)) (q (w 0xa340c7828f0326 0x2a0c2b8854505b6 0x23820c7c07704ca 0x1fb425d85ed03ca) (w 0x63c11c826505b6 0x2403b85710a8a 0xb6c54182b90132 0xb6c551418f80ee))))) (q (q (q (q (w 0x63c0ca800900ee 0x64e2b8854509ae 0x64c4e6829913d9 0x1dc2a282db1396) (w 0x15c42a18571031e 0x63411d838c831f 0x1dc16d801d0ae2 0x122c10387c28327)) (q (w 0x1fc1c887370ec2 0x15c1cd89df006a 0xa340bd857f043a 0xc4e5818d0532) (w 0x23840c780710326 0x8ec1ae816f02da 0xcc201ac07705b6 0xd4148821f03a6))) (q (q (w 0x1c4470835d02da 0x63c03b82db0476 0xd658c87d30326 0xd601a85450ae1) (w 0x14f429c81a70aad 0xd416d83610726 0x26dc2b9405780ee 0x2a2411088e111ee)) (q (w 0xd4168823c80ff 0x63e03b82db003a 0x122c22a807f0dad 0x37c2cf8057087a) (w 0x2b40c783771222 0x5f40268159056a 0x286c0ff80270a76 0xd403b82db003a)))) (q (q (q (w 0x15e29d8034809b 0xecc189876f072d 0x1bdc03780570e56 0x5644708317009a) (w 0x5f403b82db06ba 0x288a03fc0350496 0x1dc01a82db168e 0x904123852481bf)) (q (w 0x1ebc102418f806a 0xc5c0ac873f0c16 0x37c0c788e106ba 0x13437b80570e56) (w 0xae40568a83049e 0x1ddc03b82db00fe 0x14dc2b74035806a 0x15e2bf856a809b))) (q (q (w 0x26fa03bc7af0845 0x1b7a03fc9a3006a 0x1ba206fc6ab0166 0xdf20c7c6b70166) (w 0x10c0a34193823a 0x3c2021c123023e 0x42c509411f82de 0x74e159817a834f)) (q (w 0x79620e82710ae5 0x1c620ffc0490245 0x1cbc4c8821d93c6 0x8f60b187048473) (w 0x153a01ec4ad0079 0x2ad43974241818e 0x10e0218140848f 0x1c02132c0c10dc1)))))) (q (q (q (q (q (w 0xed4464427187e6 0xa3e1f986f2851b 0xed422d82770941 0x9de10384190052) (w 0x992148c3c30c4d 0x996227844d06de 0x118c2358a3d0e21 0xdbc267886a8533)) (q (w 0xb460e383368567 0x1b7a16dcb2b0f45 0x7dc525431395f6 0x11a425741f78402) (w 0x26c2100c4c90e96 0xb944dd4331800a 0x104c23e845a86ef 0x1bc426786ee871b))) (q (q (w 0xe6e4dc86e28723 0x73a1dac1c705e1 0xf0447841cf8bea 0x13f447243c18082) (w 0x11361918b0a887b 0x27ea227c46b14d9 0x47440d4455800a 0x88457c447d8d6e)) (q (w 0x2bf2245c34f0696 0x78453644ad85a6 0x78611583470672 0x22014cb570051) (w 0x1342d143398192 0x124620c8490809b 0x11ec1b3805708b1 0x116619a8ac080af)))) (q (q (q (w 0xc2e19384490615 0x22ca224cac30919 0x45c440448d864e 0x131e18b88a48977) (w 0x1d6c25483ef0c45 0x1e340cc81670eae 0x23644c844c98ed6 0x22c24d44d9894e)) (q (w 0x1dac3188105107e 0x39e0b480e689cb 0x13be1b7846b08a1 0xe7c253823707c5) (w 0x127211bc4a50942 0x175c1cf864d0262 0x8dc07b815303c6 0x2de23780b68263))) (q (q (w 0x55a11bc2e10569 0x2b7a0abc4050176 0x59a202c34d07e6 0x65c0a241b18362) (w 0xd43834197832a 0x13ce31689ae88df 0xf8207fc0ff0d55 0x114c23484c30742)) (q (w 0x18ec317836f109e 0x2342b043a18ed6 0x12a425587b288a7 0x12ac1f584c48987) (w 0x14364b8873089ef 0x5ea265c5ad0995 0x202433284db06ee 0x136e1d98b1913ba))))) (q (q (q (q (w 0x1c8a288c24f0619 0x144e58c81850a7a 0x2c6440483231445 0x18041188a888a43) (w 0x14840bd819d0bca 0x144c15482ab04fa 0x20241a385a7130a 0x15240ac872b0382)) (q (w 0x172426d8b190766 0xd4428882a684fb 0x169c2e4827d057a 0x136c0de83b31012) (w 0x9f42ed820484fb 0x1ba213ec4db02b2 0xd4640482a7806a 0xda44ac833d0e61))) (q (q (w 0x15d426b817b07fa 0x143c3de845b08be 0x1ec44c2853d09f6 0x1adc17687830906) (w 0x2b44ee85491012 0x9f406087110166 0xecc3958b1906a2 0xcf633186d484fb)) (q (w 0x6140378161072d 0x2cc13e853d0e46 0x22ea13ec3510d6e 0x20244ee827d05da) (w 0xd462b9873084fb 0x2c6429d827d1631 0x1b5c29f8b1884fb 0xcc4398427d84fa)))) (q (q (q (w 0x190c0b2873c8663 0xe5e13e86f30e02 0x2ca226dc27d0bbd 0xee60ac8b250772) (w 0x11ba287c23b090d 0xe9c24d451182c6 0x4140ab43a78212 0x126e41283e282af)) (q (w 0x133412c820f0c09 0x1cc2107c27d0682 0x9a439843418832 0x10662b7873084d3) (w 0xd3a289c77d0e61 0x156413a434f84fa 0x10962ac842484eb 0x164a290c27d0b2d))) (q (q (w 0x104c398452584fa 0x105e20b87308827 0x154220ec41d0e61 0x9f42a6453584fa) (w 0x131613e84c48a6f 0x1cc213cc55904f1 0x15fc398426d84da 0xd2e13e834a8a73)) (q (w 0x1e2a2a3c27d0aa5 0x9f43e7454b84fa 0x153e13e87428a9b 0x1cc22a8c27d0ead) (w 0x20f43984553901a 0x159613e868a8aaf 0x20c22b4c8010e61 0x9f442c456b84fa))))))) (q (q (q (q (q (q (w 0x15c613e86108adf 0x16522b9c27d0ba1 0x9f42d4457d84fa 0x160613e86988aff) (w 0x1a6a2c5c27d0ed5 0x9f4322458f84fa 0x165640587308b27 0x1cc22cbc27d107d)) (q (w 0x243439845998f3e 0x167613e8aaa8b37 0x1cc219ac27d0669 0x15644be427384e6) (w 0x168e4b987308b3f 0x1d6a2d3c55911c5 0x256439845a984fa 0x16b62ac89788b57))) (q (q (w 0x24da2d8c55912ed 0x9f43ae45b38ab2 0x16e64d087308b6b 0x1cc22e8c9a90e61) (w 0x224439845d59452 0x177e51e87308bb7 0x17322f0ca3b0e61 0x9f446845cd84fa)) (q (w 0x179652687308bc7 0x1cc22f9ca4b0e61 0x15642c245f591ba 0x17ee53287308b0b) (w 0x1cc2300c27d0cf5 0x2604398460594f6 0x184613e8a628c17 0x1cf230bc27d0fcd)))) (q (q (q (w 0x21c4398462784fa 0x18b62ac8ace8c57 0xffa31ac27d0db9 0x9f42de43ff84fa) (w 0x18e613e89248b7b 0xcda31fc27d15e5 0x9f4582433784fa 0x13d613e84f48c83)) (q (w 0x6aa027c27d009d 0x1a1439841ab84fa 0xede13e83b68c8b 0xfd2218c27d0861) (w 0x66c39843f58ab2 0x6e00d87308337 0x1cc219fc27d067d 0x15644664207840e))) (q (q (w 0xd4e1a987308c97 0x80a0ccc27d0331 0x1564563420384fa 0x197640187308cab) (w 0x1d62028c55900a1 0x15640d646638ab2 0xa562ac8294835b 0x2272332c55911dd)) (q (w 0x2aec398466984fa 0x19c62ac8a388cdb 0x1cc20aec27d02b9 0x9f42664495892a) (w 0x19d613e884e899b 0x1cc233dc27d15a5 0x9f421d4685920a 0xf613e803c8877))))) (q (q (q (q (w 0xaba1c2c27d0709 0x9f421942af84fa 0x9f42ac83d68867 0x6ce13e81b287af) (w 0x160a345c27d0d39 0x156415845838ab2 0x6a60d487308563 0x233a022c0450e61)) (q (w 0x164398468d8ab2 0x10de21b873080b3 0x109a137c26f0e61 0x9ac398442784fa) (w 0x1a3e490873084d7 0x1cc2348c27d1689 0x9f4447427784ee 0xe6613e83988d27))) (q (q (w 0x1cc2029c27d00a5 0x9f410042998532 0xa3614687308403 0x26320f2c1e50e61) (w 0x7dc398469784fa 0x1246248873083ef 0xb42226c44d0e61 0x15c39842d184fa)) (q (w 0x78613e81e080af 0x1152264c27d0991 0x13439844558ab2 0x1a6648e8730809b) (w 0x1cc225ec4bd0e61 0x9f422c438d871a 0x122e13e848a88b3 0x1cc2050c5590141)))) (q (q (q (w 0x9f409840298052 0x139613e84e48263 0xe82279c27d09e5 0x9f427b43a184fa) (w 0x13de584873084fb 0xeea2acc6430de5 0x133c55246438682 0x29ac28e469b8b1e)) (q (w 0x1fc2c7867d0876 0x147626787228877 0x48e04881230285 0xe6234ec4fd1401) (w 0x4842c0469f84b2 0x1d8c2bf46a1925a 0x1aae1d782068d4f 0x2902357c3fd0aad))) (q (q (w 0x18541a546b9875e 0x212292c2c50a4a 0x5ea121c24300ba 0xd6c1ac81af0526) (w 0x83e10781b28527 0x16fc0bf82290429 0x84a1acc14d157a 0xbdc141832103da)) (q (w 0x1344540855c8643 0xbec30b81bf0c2b 0x170c32c860f0642 0x52c08181850306) (w 0x83c2b282ab020e 0x173c30385fd04b2 0xc862c0867f0afe 0xa1c4c189890ab9)))))) (q (q (q (q (q (w 0x170c1ac86590506 0x190426681bf038a 0x2f405c81490732 0x17f4303867f0642) (w 0x52612c857f0b02 0x2ba4055809506a1 0x182a055c4450536 0x9cc286819b0132)) (q (w 0x716162834a8337 0x162a139c0d108a9 0x58c3804321881a 0x4fe0b5813e86b3) (w 0x10a0fec1fd0d11 0x1ec1e882451172 0x12402d83bd00fa 0x1d1c0b58113022a))) (q (q (w 0x5ec1228562881b 0x4f416c832d065e 0x3843a3805b081a 0x5ac06b80dd01c6) (w 0x16e01a800301a6 0xd4001803101a5 0x386212801a81bb 0x5ac06e8955153d)) (q (w 0x37601a800301a6 0x37407a87fd0f0d 0xd400180d302d6 0xaec0bd40dd80b6) (w 0x37405280db077a 0x38e01a800301a6 0x36c07180d912a9 0xd400180d301ba)))) (q (q (q (w 0x4ac3c381b681bb 0x38e0b5832f12aa 0x37407182bb03f9 0xd400180d300b6) (w 0x148206eca8500b7 0x92c22040e38e16 0x227c20741b782da 0x19d41908429011e)) (q (w 0x165c01c806d06de 0x126c1f240398a9a 0xb54013801c811f 0x4440a0417982f2) (w 0x5e40e9414191be 0x74e25f882682f3 0x54a0fec07f0afd 0x28fa084c0690212))) (q (q (w 0x41445840af815e 0xcbe1948a9a85b3 0x9ac2f281af0e05 0x1ce41a541af82f6) (w 0x6bc3cb440d82a2 0x49c09783290656 0x8d44e341278be6 0x137c3598560825f)) (q (w 0x75c0138008835f 0xb1c339402783be 0x21042a381ef0a5e 0x1bc10141df87e6) (w 0xfc55e41ef8afe 0x11ac265423589b6 0xca603f86a6858f 0x143a207c07f0b51))))) (q (q (q (q (w 0x2af4261442982de 0x1ebc1f781090883 0x1fc2c585a90aa2 0x130c1c084f2888b) (w 0xdd222ac07f0982 0xf9c1bac5bb07de 0x153431780bd07c6 0x108a24dc07f0b16)) (q (w 0x1a4a260c9f70c5e 0x132e03f87010ab2 0x79c0d082cf0609 0x132c1cb87af04aa) (w 0x162c2cb8601066e 0x5942ac86c50de6 0x15920b2c07f0e02 0xf742d4425580fe))) (q (q (w 0x1532167c07f0d16 0xe5e03f806f0182 0xe2a0b2c99902c9 0x2b431c44cb818e) (w 0x143e18b82fa89bf 0x1fc2c5862f011d 0x148603781b2811f 0x116a297c07f0aa1)) (q (w 0x1fc10a4551818e 0x84e03f8212842b 0x85a108c07f0421 0x1fc1a7421780fe) (w 0xcee03f833a869f 0x5520a8c07f02a1 0x1fc0a9415580fe 0xaa603f82a882a7)))) (q (q (q (w 0xa921a5c07f0695 0x1fc15542a580fe 0x153603f854c8557 0x15c22acc07f0ad5) (w 0x1fc2b9456380fe 0x15ae03f857c8acb 0x16022b8c07f0c49 0x1fc2c5457380fe)) (q (w 0x15fe03f858e8afb 0x16d22c0c07f0b2d 0x1fc2e6458b80fe 0x165e03f85e28b1f) (w 0x189a2d4c07f0c21 0x1fc31a45b580fe 0x178e03f863e8b9b 0x7e227ac07f09e9))) (q (q (w 0x1fc02741f980fe 0xd3603f834c809f 0x2a21a1c07f0685 0x1fc33440a980fe) (w 0x142e03f850a8c1f 0x13e2308c07f0ce9 0x1fc33d44f980fe 0xe1603f83848c4b)) (q (w 0x10ca0f1c07f03c5 0x1fc1eb443380fe 0xae03f802a87af 0x1a42213c07f084d) (w 0x1fc349462780fe 0x14e03f80528c6b 0x132223ec07f08f9 0x1fc24544c980fe)))))))) (q (q (q (q (q (q (q (w 0x4c603f81308917 0x136a272c07f09c9 0x1fc1d044db80fe 0x13ce03f84f28743) (w 0x113a202c07f0809 0x1fc0ab444f80fe 0x149603f852482af 0xc820e2c07f0389)) (q (w 0x1fc156432180fe 0x18fe03f869a855b 0x52232cc07f0fc5 0x1fc01c414980fe) (w 0x42603f81088073 0x1a82206c07f0819 0x1fc0f7466980fe 0x1fe03f823483df))) (q (q (w 0x16a093c1270cb9 0x384210405b800e 0x8d601a85ac81c3 0x4e201ec15f0079) (w 0xbdc10941398a92 0x17f40a9833b05ef 0x108c0fe87af0c32 0x16b61fe83208843)) (q (w 0x191a339c25b0555 0x1d2c45a846908ca 0x19342bf878f0b1e 0x10a438346758aca) (w 0x19ee0b081630d6e 0x11ca344c70b0699 0x183c1f7828703da 0x113c2b5804f0ea2)))) (q (q (q (w 0xd34397404f82c6 0x11ce1a084a0889f 0x26d22b5c1e50335 0x12445780090222) (w 0x19dc2c681388093 0x13ec39783f30aca 0x151432a853d0dae 0x1ccc23180250046)) (q (w 0xd04024860a8047 0x240168514804b 0x26d446f8111040e 0x182c25e88110e8e) (w 0x1adc0ac8341004a 0x1e1c57e402582c2 0x1ec122823f02f6 0x58c383802d00be))) (q (q (w 0xd9c024c159136a 0x1adc1c68009064a 0x27420c411182c2 0x28c0a3813f04ae) (w 0x58c383805f0036 0x116c1b38483136a 0x44409cc41d1022 0x58435b838d02b2)) (q (w 0x56409c4111804a 0x4e60b086b7071a 0x81e11c862f0af9 0x15940fc867703bd) (w 0x145c2a08723141e 0x6dc374872f040e 0x1ccc0b18707006a 0x1d1c24183bf136a))))) (q (q (q (q (w 0x24010801908c6 0x9408880650272 0x1182012c1610d6e 0xda435c8091084a) (w 0xf9425386f70f0a 0x5641f985710292 0x15fc3c7806f06ca 0x4460b1805f02be)) (q (w 0x6dc125853306f5 0xf9209cc36107f2 0xfcc08881499186 0x1c1c35b81390e5e) (w 0x1bc4da816302c2 0x242088c57f0f1e 0x1ec004803112aa 0x58c38381590092))) (q (q (w 0x26d402f81610d6e 0x4e62a186d68093 0x1e12088c0250222 0x24409f831705fe) (w 0x19e411c413f8146 0x4fc1e884b707aa 0xd8403280730012 0x173c01a86e900be)) (q (w 0x12209fc70703fa 0x17c0ac808107a2 0x10f43974049936a 0x6401181b70e46) (w 0x4fc36b80750042 0x1adc4da81590092 0x15cc32f872b02c2 0x1ba4088857f0f1e)))) (q (q (q (w 0x1ccc0b18707006a 0x14641094019804a 0xfcc03783e30a6a 0x92c11d872f0dae) (w 0x19dc3c780190442 0x7f42b2857f0bfa 0xd437481110e56 0x19c200cc1630e0e)) (q (w 0x116c2d080f10536 0x1adc00c848305da 0x5640b181610e0e 0xde40044019804a) (w 0x8e053809506ce 0xd9c00f84150011 0x116c011852901de 0x1d1c0ac89b508be))) (q (q (w 0x660b086b70032 0x285428d81eb0399 0x19842bf401f874a 0x3dc26d40239402) (w 0x1bdc26f81a9004b 0x135c2a280498dae 0x1a1203ac6f70baa 0x1c1c31a8317004a)) (q (w 0x4e437b82bd006a 0x150c2ad407580ea 0xd2c30985d702a6 0x181432e831701ee) (w 0x20601a870703ae 0xad2024c2f50091 0x3be13685e5008a 0x135c10e84e706a1)))))) (q (q (q (q (q (w 0x176438c87bb0a86 0x3dc00481510466 0x2b424a865d07a6 0x9b42f282b514aa) (w 0x87427341118092 0x65402c896d0e32 0x18f42b487ab0e22 0x103430980ad016a)) (q (w 0x197418b80f70696 0x1adc0e88081061a 0xb5417082df02f6 0xbd408882bd00ea) (w 0x12401a870704da 0x2af42df40498a22 0xbec01f82fc80b3 0x1804150858080eb))) (q (q (w 0xbbc24280f48103 0x4461f98130816b 0x2da09fc36f0b51 0x69205bc6b11656) (w 0xd3c0fa8283070e 0x546309864d0676 0x1e3408486cf0881 0xb642c041618f5e)) (q (w 0x42426480af0a9a 0x163a0d2c57d0f5e 0x18bc1f583e30786 0x9fc1a541b78afa) (w 0x1baa0ebc25d0592 0x130a0efc6fb0216 0xf8c00883810b6e 0x424082849307c2)))) (q (q (q (w 0x20ac03680c28023 0x14ba0f5c1090eea 0x1eca11cc7b308e2 0x42455e844508e2) (w 0x1b5a11dc57d0f5e 0x80c0fe425d89b6 0x1904263825484ff 0x1a541de428384b2)) (q (w 0xdb419b429b806a 0xa860fe85cf05fa 0xcb402a82930279 0x2f415086d68527) (w 0x42c00c81b300e2 0x240c37b871900ca 0x12043a3807b0796 0x3cc14b813501ce))) (q (q (w 0x90406e80ed0256 0xc4174813b062e 0x265c0ce82450576 0x660ac80350dd2) (w 0x20c02f838906cd 0x29c07280db00f6 0x82018c3550086 0x174004814701d2)) (q (w 0x17e00c89548043 0xd54171801902f5 0x1c64cb815900be 0xc9448488df0041) (w 0x212010c009005a 0x4f446f80e50712 0x8402d81150286 0xd544cb807100ba))))) (q (q (q (q (w 0x2742010c15900be 0x31c05181410902 0x5644cb805f0042 0x27c075845a8043) (w 0x174091862105e6 0x1c06380a302f6 0x116c21a80e0800f 0x1cdc4ca405d8086)) (q (w 0x10c02e874701d6 0x7fc57b817a8087 0x3a422d80e10062 0xb8c0038043014e) (w 0xb8c00380dd06aa 0x640ac899706aa 0x1e00c89550042 0x564003832706b5))) (q (q (w 0x860658856800f 0x8400481130525 0x5643af82e3014a 0xc64cb8007047e) (w 0x43c0bd82670615 0x8fc00c89970062 0x160c00d4031800e 0x24409e809d053a)) (q (w 0xcc03c84830282 0x294063824101e2 0x9e42c1829c8087 0x51c24181150036) (w 0x16c02a80f1027a 0x29401080430012 0xc40bd803505c6 0x8fc00c8159132e)))) (q (q (q (w 0x1b2c00c8955000e 0x237c355400782be 0x151c1b4839c8033 0x214032822107ca) (w 0x1c3f4401b80fa 0x8610f86d6800f 0xb840d682610b4d 0x9fa018c0cd0b22)) (q (w 0xba406c40438456 0x16e1fe842680ab 0x19341db81990475 0x118c1a6405d8aca) (w 0x1c621486d680bf 0x160203cc06d1281 0x104312407b820a 0x964155407d807e))) (q (q (w 0x6840cf8210810b 0x2ec22588b68123 0x27e0e886d6813b 0x152a051c2cf0a99) (w 0x105c34740a58636 0x31e08e8580814f 0x4fa065c1210ae5 0x7c403481530082)) (q (w 0x1e3c45a83ef11aa 0x103c05f87630242 0x7f42b9857f0a5e 0x1ba2066c36f0c22) (w 0x170c2f840d98182 0xb9c58040db8312 0x386087832e81bb 0x22fa042c0c10109))))))) (q (q (q (q (q (q (w 0x20ec1f9836f116a 0x1194234829081cb 0x1cd41b7883b07e6 0x3a61a6871c81cf) (w 0xea44c7806d0c39 0xfcc07288b511ce 0x39641d836f0e6a 0x13d2075c3f7081d)) (q (w 0xfcc1c240ed88d6 0x1c5c39687210e52 0x41623580a281e7 0x276317809d0201) (w 0x1262087c3b10a05 0x8ea089c58f07b6 0x66437a86d90d9e 0x115208ac57d0f1a))) (q (q (w 0x1ba2091c445157a 0x1604089873302c2 0x44e2be87af02a6 0x15dc18c85250315) (w 0x188c4a185ef0a0a 0x17142db85bb0cce 0x35a009c2270026 0x3d4078802d0136)) (q (w 0x35e0f087a88137 0x136a078c4db0f51 0x11d422240f58216 0x18c4089405d80ba) (w 0x3c2089c10b0afa 0x1741db412b83be 0x14f425c80f080bb 0xfcc0a88546826b)))) (q (q (q (w 0x1d8c3178010827b 0x7f42be834d0b1e 0x1c5a008c3f301e2 0x4d4008841f01ae) (w 0x58c008c12b0a7a 0x1a444a845081af 0x1314254808f029a 0x19341f9846b04fa)) (q (w 0x18ec31881570aca 0x1c440fe87630afa 0x14f438086fb000e 0x4600880d70e0a) (w 0x4f206bc24d0dd1 0xfcc0f0412b8cee 0x13c55482ca826b 0x108405f82270446))) (q (q (w 0x11ac03780a309b6 0x3640828732809f 0x11ac1a6804e81b3 0x184c052812a809f) (w 0x4160378042814b 0x1ba2095c565048d 0x17dc109413d838a 0x17e4037822b014a)) (q (w 0x50636b86f50e5a 0x196209ac1350de5 0x40c11587250026 0x1b3c21081b7020e) (w 0x137403780f10c72 0x159432681fd0bfa 0x151436b8141026a 0x58c29e854109ba))))) (q (q (q (q (w 0x2040ae40138e0e 0x159430980fd063a 0x3c615b80088103 0x18603780610261) (w 0x1b5c02787110682 0x4c00884dd0a8a 0x58c29e86f70e66 0x4e05e81548023)) (q (w 0x10ca027c60b0e21 0x1602098c58101ee 0xaaa03cc54d00f2 0x44383413585f2) (w 0x50608286f28023 0x1b5c0a1c1bd043d 0x14c2bd84cd00ca 0x7f42e782590216))) (q (q (w 0x54655c86d6828f 0x20ec36784710ec9 0x50a0aec3f3069a 0x44c38c41438442) (w 0x193433b815c8313 0x1c8c399872f0aca 0x62e29d80110a2e 0x108433782230a61)) (q (w 0xf1426d806f1552 0x1b5c1d989d70c4a 0x15240a2800b0a7e 0x19ac391872b099e) (w 0x18dc205419d892e 0x2e421685c7028e 0x157418c831b02fa 0x88412a861b0ac2)))) (q (q (q (w 0xb140e289830302 0x67437480d704b2 0x1864303865f0cfe 0x1cac0fe84cf0ae6) (w 0x62c37b87230e66 0x164459940d78022 0x51e1a684630e16 0xd0c07180ad08b9)) (q (w 0x96416282550ac2 0x21ac1b481470dd2 0x1cac39784cf141e 0x159434387230e66) (w 0x35c2b9867f0cbe 0x1c1c0c580110dee 0x132c146800881af 0x155c599829909ae))) (q (q (w 0x206425384b50a5e 0x2352071c34108e6 0xabc25384a107fa 0x3dc07187110e16) (w 0x15f431d85650c9a 0x1ccc07e86cb0e46 0x4406b811d0dee 0x3f60cb82b881c7)) (q (w 0x13e05680c1009d 0x1a4117822d0a15 0x50c2c9414789f2 0x26cc15e824f0c1e) (w 0x3f60a280fd032e 0x9720a1c8690dd1 0x160405680fd81fa 0x20c25685d28317)))))) (q (q (q (q (q (w 0xfa40b4802d159a 0x62c388847d058e 0x1940a2803d0d96 0x1594326871900a6) (w 0x1604056857d0f5e 0x14c03280fc807b 0x1ccc2c080ad0e32 0x20e00880e30dee)) (q (w 0x20c076c0ed0e21 0x1bdc06b803d0e5e 0x38c39980110e46 0x1ba402e8718807b) (w 0xf637b8733007a 0x21fc23182bd03f1 0x156a02ec341097a 0x3b2041c1530a7e))) (q (q (w 0x1cbc056872300ba 0x15f42c087af0106 0x38c06b80110e66 0x643a3405d807a) (w 0x66c25e881109ae 0x1b2c38886b70682 0x1ba404080c10166 0x1742c080ad0dee)) (q (w 0xf407180d70022 0xf6088872c8033 0x20ec23184a704ed 0x1cc36b405d83ea) (w 0x263c1e083e680e7 0x1534046810c8107 0x64383408d84aa 0x35e1d58abc8033)))) (q (q (q (w 0x38e29583c70a6d 0x188a076c1630031 0x12240dd40e381c6 0xb740c888fd087e) (w 0x12b40bd802f0492 0xfa4138802d0486 0x534374898f07f6 0x18442b7862f015a)) (q (w 0x2c9437e81590afa 0x2694388870508d6 0x44280802d800e 0x51a008c01901da) (w 0x12ca00cc053001a 0xd3a017c649036e 0x642c04053845e 0x1bdc38c86e9023a))) (q (q (w 0xb0c02940198e5e 0x4e036801280a7 0x1bdc08584db0eed 0x33c19840ed8e32) (w 0x1c4423480e4819f 0x150c07a86d681cb 0xedc04e834c81eb 0x12ac39783f30afa)) (q (w 0x1bda04ec71107fe 0x6c40f540f581ea 0xedc1a684e50f5e 0x12ac034806d0afa) (w 0x1cbc1f983cf03c6 0xa7c223810b043a 0x3d437b809d0dee 0x1cba04ec71901da))))) (q (q (q (q (w 0x14ec00c40ed828e 0x4240914019813a 0x18c439586e90326 0x1bdc2be83b70f5e) (w 0x6604e80190e32 0xd841b1847f06a5 0x1bc021872e813b 0x14f42a286d701eb)) (q (w 0x2c22c80c281fb 0x2b411382230b3e 0x108430981070206 0x1bc2b284db0c72) (w 0x111c166853f0dae 0x6407e86f7053e 0x48e080852e821b 0xe7c0be83f5093d))) (q (q (w 0xdbc09f80830b16 0x250409184a70e46 0x2b405d80bf01ee 0x123c0db854d02a6) (w 0x20e2be862f0f5e 0xf7409188e70b89 0x15f431d858f07d6 0x3320a2c06900da)) (q (w 0x239c2e280cd8202 0x514391836f116a 0x18bc041806d00d2 0x4fa041c57d0c76) (w 0x48c39184a711b2 0x43404187108247 0x20e07e80190dee 0x1b40f984530b89)))) (q (q (q (w 0x59c05781550b02 0x11dc3788391118a 0x2435280370a86 0x163c16682730062) (w 0x1ebc147840f08c6 0x3942b9867f0afa 0x1934317863b0cd6 0x15f424b86d7085e)) (q (w 0x5042c7840f0aca 0x4437786f3051e 0x141c0714037891e 0xcd423b871b122a) (w 0x1b5c01886ad0a86 0x118c217822f045a 0x3a405281051076 0x184c16685890e3a))) (q (q (w 0x2962b286770c9a 0x1cbc1f981490699 0x15f4317854d015a 0x6c403c8166815f) (w 0x1cac26788c50d6e 0x1cbc1a684630062 0x1b403485430256 0x125c33582cd015e)) (q (w 0x3f40418037014a 0x1162018c0110032 0x89c11186b10162 0x136c31c84210456) (w 0xc436b829500de 0xdc00885650c26 0xc600c80fd0106 0x15f431784050a99))))))))) (q (q (q (q (q (q (q (q (w 0x2fc4a080cc80f3 0x1ebc0db854d02a6 0xfac33a40a58afa 0x239c0b280cd024a) (w 0x2be2be863b06de 0x2bc1f982010ce9 0x17141b785650c9a 0x239c052806d00d2)) (q (w 0x1c8c2be863b06de 0x20c01b80310e22 0xc607e8019091e 0x118c25385df01e1) (w 0xd041a6883b00ba 0x14fc07e80cf0e5e 0x159432680190062 0x2ec45b8100806f))) (q (q (w 0x1c8c1b78039116a 0x1cbc1f9834d1076 0x193431780370e22 0x3f424785650afa) (w 0xde00c80310a7e 0x35401583690b31 0x20641cf80ad01a2 0xae1a084a50c16)) (q (w 0xd4412783b30601 0x1841a0853b09ae 0x3dc0a985d90f36 0x1bc1a080cf0056) (w 0x2504091402b8dee 0x18e40db80f7017e 0x1bdc015871109b6 0x4401b86d700de)))) (q (q (q (w 0xae00c803101fa 0xcf2018c08d0b01 0x7bc31c822700fe 0x1b5c0378185067e) (w 0x1b6429d83910a7e 0x197c2a485890dde 0xcfc39140378ae6 0x1cac03fc1c700c3)) (q (w 0x14fc36b806f0dd2 0x4429e853b006e 0x25040a940378056 0x15f43d78013028e) (w 0x20c217802e8107 0x19341a6883b028e 0x1ebc00980810aca 0xac374402f8afa))) (q (q (w 0x1bdc017872e8103 0x6401b8081091e 0x165c2538490805f 0x206407b8793012e) (w 0x13a4026853906a6 0x12f42ef8599015a 0xde0cd8341091e 0x206405980f70ab1)) (q (w 0x118c241847b0d4a 0x1ba41a0828f006e 0x1cbc0a38110806f 0xd042be87af0026) (w 0x64374853d006e 0x46008802f0056 0x153403680ed0ded 0x1c4429e86e90182))))) (q (q (q (q (w 0x36a008c02b0022 0x2cf44aa4037833e 0x81436b80a91492 0x2aa026c57d0f5e) (w 0x47c3d883bd09d2 0x37c0bd82ed11d6 0x116c22f83fd034e 0x18c401a866d126a)) (q (w 0x1cac21c80ad0afa 0x1bdc02685410166 0x1c44060804c8103 0xd40c440818102) (w 0x1bb2046c0810107 0xd4063808d022a 0x10a408940818102 0x69426d86a30dae))) (q (q (w 0x20436f83130db2 0xbb435b4081806a 0xff42af85750b42 0x15cc33f843908b6) (w 0x3040598711015a 0x1360408259009a 0x171426484290d49 0x42431c807b0dae)) (q (w 0xac2046c57d0f5e 0xbb422d811f012a 0x111438886a508c6 0x23405680c10166) (w 0x1ebc02686ed0026 0x20c026c0810afa 0x16dc26182388103 0x4c084811500f6)))) (q (q (q (w 0x1bd437686cf0332 0x19343d7804d0102 0x1ba401a85650afa 0x10bc259404d806a) (w 0x7b4118834d1076 0x185c32c855502fe 0x19242ff849b075a 0x250455481070c52)) (q (w 0x1bc26d81b7060a 0x19343d785fd0f52 0x9642ce857d03fa 0x30424784dd068e) (w 0x13437b80bd0172 0x117c208897a80f7 0x18e43d4408188b6 0x14fc227407b80f6))) (q (q (w 0x97405684bd08c6 0x1ec026860b01ee 0x13605680c10e22 0xaaa03dc46b0261) (w 0x96435f8103006e 0x1bc026854c806f 0x13615385450dae 0x71c31285c509a5)) (q (w 0x2063a380808107 0x27c2046c48311d5 0x143c1aa409582b2 0x7ca04bc2210416) (w 0xdac1b889930786 0x15f431d856f0ae2 0xee40bd40a58082 0x25417682eb05ca)))))) (q (q (q (q (q (w 0x170c32d86148153 0xbec0818941037e 0x964320873f00ea 0x7f42e785730cfe) (w 0x52c17b40758306 0x1b5c04b8075041e 0x173c15e8085012a 0x7f412a85c90bfa)) (q (w 0x1c4406081590ae6 0xd43748259000e 0x1d637b84dd009a 0x264c1d184650f65) (w 0x129427883fd06d6 0x2aa44a0839f0c6e 0x40c32c81830106 0x30407b814b020e))) (q (q (w 0x17f42be863b0e56 0x123c003871103fa 0x1c38880c10a42 0x1ba436b807509ba) (w 0x148203ac035009a 0x1c38880c1023a 0x13401a86e900ea 0x1bdc2a285410dae)) (q (w 0x19440c28722809b 0x1ba403ac2590d3e 0x17f42b985c9038e 0x1cac026803503fa) (w 0x89412882aa8107 0x1c8c1da81850452 0x1724395872f020e 0x3040fe85fd0ae6)))) (q (q (q (w 0x1ebc281806b10d2 0x942042c6d70afa 0xa9a04bc229044a 0x20c0cd8711010a) (w 0x13401a84d70dae 0x88453c82a8810b 0xc5c39183b5030a 0x172403f814b05a2)) (q (w 0x5640fe85fd0ae6 0x1ba406080350dd2 0x66c388808500ff 0x1cac02684d7006a) (w 0x1732041c6d70106 0x19c39781c7012e 0xe640a980bd0546 0x15f43d7811d0b02))) (q (q (w 0x20c36b872b054e 0x1c03f87108107 0x13401a86d70106 0x13fc3ee407f8e56) (w 0x15740d7808b050e 0x19fc32f82fd0ac2 0x2b40fe85cf0ae6 0x21602687228107)) (q (w 0x15842ae842d0815 0x18dc04284cf0157 0x19fc06080bd1282 0x964081810b0ae6) (w 0x14b40e1863e810b 0xdc267855d1502 0x1afc155800f0b86 0x172410480850a9a))))) (q (q (q (q (w 0x40c08385730cfe 0x121a007c72f04b2 0x1c840b584f70bda 0xde02687cd0d5a) (w 0xdc060810b0071 0x1ec219846308da 0x3c0cd87110182 0x1fc39584d7006a)) (q (w 0x47407b804d054e 0x18cc28e80aa801f 0x96426681cb0002 0x19fc01a848f0336) (w 0x1cca01bc7110ae6 0x20c2df84390302 0x72c2ae8abd050e 0x96426684cf03d2))) (q (q (w 0x15cc33f865f0c82 0x1ee2c080b3017a 0x11c41af80d70f65 0x10a439984f508ea) (w 0x1ec38c86b70bc6 0x1ebc43486310e56 0x160405980b90afa 0x2f401b87230e5e)) (q (w 0x21a42c087110172 0x1fc39584d7001e 0x134153857d0f5e 0x1afc15e8094801f) (w 0x1ba400387110182 0x154c3574037806a 0x1c4433d870b1326 0xdc01a86e9000e)))) (q (q (q (w 0x15f431d807f09ae 0x13400785730b92 0xa0a01bc11d01ee 0x2a42dc407b8182) (w 0x25415e861b049e 0xd437480070e22 0x1ec2b985c909ae 0x1c4401a86e9006e)) (q (w 0x1fc0078159000e 0xde2a1800f809a 0xda4358848308bd 0x18a41d68a751322) (w 0x2f405981b71282 0x15f431780ad029e 0x16c01e407b820e 0x6843ee82c1050a))) (q (q (w 0xcfc2de8983037e 0x18dc05584d1030a 0x53c4a0807b0cb6 0x19fc28b81070206) (w 0x30438880bd091e 0x172412c800f0c72 0x136c01b86d70ae6 0xd7201ec0370dae)) (q (w 0xaf40b785bd0442 0xaac4c1814f01be 0xd4085874f0da6 0x1342b985c90dae) (w 0x1b5c01e84db04b2 0x25c178403d806e 0x13c31c405b85f2 0x23203dc4db01ee))))))) (q (q (q (q (q (q (w 0xb042708b2d09f6 0x196c1528ac109aa 0x250417c81bf0452 0x2bbc06f833f0b7a) (w 0x197c2e4814f017a 0x134369874f0ae6 0x16a03fc10b006a 0x1fc2a682ab00d6)) (q (w 0x41c3a784b90da6 0x15cc2e480350216 0x136c02681fd0bfa 0x3c28b803d00f6) (w 0x20ea01ec0370dae 0x3dc189806f09b2 0x11d4075405b8dae 0x18bc02d84da80d7))) (q (q (w 0x1b5c2ce857d0c9a 0xf401b80350dca 0x11ac0528990807b 0x6a02dc71d0e42) (w 0x26c0198393026e 0x1294251891308c6 0xfcc4c8839f014a 0x1c742b387cd05da)) (q (w 0x19dc374871102b2 0x1c2be862f0aca 0x52c07b804d006a 0x61409a833e8037) (w 0x1c4400d805a8067 0x1c2be862f0dd2 0xcc0a5804d006a 0x1ba438880c10296)))) (q (q (q (w 0xdc2b985c90dae 0x6e01a803d000e 0x3042be87af0559 0xdc36b801b00b7) (w 0xf437480070e22 0x52c019401b806a 0xce00387110182 0x1b5a00dc01b0239)) (q (w 0x3c00d854300b6 0xd437480070e22 0x6e29f800f807a 0x15cc2e481c700e9) (w 0xde02681fd0bfa 0x53c027833f0e25 0xdc085863901ee 0x1b5c26d804d038e))) (q (q (w 0x6e395801b054e 0x6a01bc16f0d6d 0x1c8a00dc00f0a76 0x15cc2e486e90066) (w 0x1ebc156804d006a 0x3c29f86d70afa 0x1ba400387110182 0x1c42007c01b006a)) (q (w 0x6e374800700b6 0x73a007c00f0ded 0x16f401f81e70b86 0x2e405e814f067e) (w 0x54c02089908067 0x11ac227403d80d2 0x106c2a8403f8e66 0xff452886248083))))) (q (q (q (q (w 0x1362b9867f0ac2 0x1b5a027c7c9016d 0x77436b405b831a 0x1d60ca86d680d3) (w 0x1b5a03fc1db0dad 0x86436b40838436 0x236104888c810b 0x1b5a04ac2090b35)) (q (w 0x267c36b40978b62 0x2962e886d68137 0x2192057c9b30dad 0x82402840b18412) (w 0x2de21586d680a3 0x1b5a05dc2090a3d 0x82423c40bf8466 0x33614586d6818f))) (q (q (w 0x1b5a067c12f0dad 0x1c38840a98152 0x6e402786b481ab 0x15cc090865f06de) (w 0x39c388404f81aa 0x3c383405d80ba 0xbe007802f01af 0xbc06dc00f0fd1)) (q (w 0x1cbc02e834c805f 0x159432685170e46 0x64247857d0c5e 0xe8202ec0d7005e) (w 0x1c0427180c100da 0x1b62be862f01aa 0x17629d80db00b9 0xe639180c10071)))) (q (q (q (w 0xaaa06fc3970e21 0x118c29740e3830a 0x3c008870681cb 0x17602e800f0fd2) (w 0x102008c00f0021 0x57438d40418906 0x19dc32687250e52 0xe438840e78aca)) (q (w 0xa7c00c848f0336 0x17426b80d7005e 0x1ba406d80d70022 0x1fa406b800f0056) (w 0x18ec1eb400f801e 0x281c2c540118afa 0x3a00cc7230e56 0x3e4257402b85ea))) (q (q (w 0x132017c83b07be 0x45c25d824f0a3a 0xbc3744039801e 0x1934267862510d6) (w 0x19840fe87630aca 0x1c8c017c06b0afe 0x1ccc0af805d8e5e 0x6f439580390d96)) (q (w 0xc4151804c8073 0x1c8c16284cf0d3a 0x198424786e90e0e 0x45c397802b0afe) (w 0x1cac399805d0d96 0xacc1ac4031801e 0x1ccc01880d50d06 0x19840de80390e56)))))) (q (q (q (q (q (w 0x1da400740318afe 0x21c03e81cc8073 0x8403281530a9a 0x5f400b822103ce) (w 0x13f434e886b0d2e 0x1d8c2b28677099e 0xac2bf866103fa 0x5e397805d0e46)) (q (w 0xe4365815f0e66 0x13609c80310e56 0x17aa06bc13d0e0d 0x1ba40178053007a) (w 0x1b2c383831f0e46 0xc44332811704f6 0x159430980d7062e 0x15fc3c781fd0ec6))) (q (q (w 0x3c015872b0062 0x3541598682805f 0x1cac2bf8661005e 0x4e4026872f0e66) (w 0xc605b800e805f 0xc1c0ad80370891 0x18941cf84a301ee 0x1b2c41d84cf094e)) (q (w 0x159432686e90e46 0x3c0de81fd0ec6 0x2a439580310e5e 0x1a02018c02f0272) (w 0xff42c08281157a 0xe7c251849d01ee 0x133c253842f0c4a 0x1c8c1a6883b007a)))) (q (q (q (w 0x1d8c2b2864d0dd2 0x19fc2bf878f03fa 0x2841dd40378ae6 0x3c4a58315012e) (w 0x2cc03886b6807b 0xf407b85810dd2 0xbc09c80a90062 0x136133800e8063)) (q (w 0x3a029c269001d 0x1a400740718646 0x25e289800e80d3 0x3a05bc11b001d) (w 0x45c00740db8232 0x3b6184800e81d7 0x3a07cc327001d 0xc3c00740fd8622))) (q (q (w 0x40e18a800e8203 0x3a083c26d001d 0x1fc007409f813e 0x42e181800e80ff) (w 0x3a086c1d5001d 0xac3c941138656 0x45e0158784822b 0x3a046c08d001d)) (q (w 0x235c0074095812a 0x46e306800e8233 0x3a08ec653001d 0x8d4007411f8b56) (w 0x48e01581cc8243 0x3a092c805001d 0x1754007412b8fb2 0x4c651b800e825f))))) (q (q (q (q (w 0x3a09ac5f3001d 0x181400741378bea 0x4fe49e800e827b 0x3a09dc13b001d) (w 0x110c0074141836a 0x2ee05d800e828b 0x3a05fc0bf001d 0x6a4007401d803a)) (q (w 0x116022800e828f 0x3a0a4c68d001d 0x794007414b84d6 0x53e0fb800e829b) (w 0x3a0aac48d001d 0x1994007415b889a 0x59634c800e82bb 0x3a0b3c377001d))) (q (q (w 0x1794007416b9296 0x31e063800e8313 0x3a066c0cd001d 0x5e4007418b8f22) (w 0x386070800e82f3 0x3a093c127001d 0x9bc0074027804e 0x126024800e831b)) (q (w 0x3a00fc02b003d 0xac0eb400f81de 0xce015803281df 0x1caa015c02b04bd) (w 0xdc39741918272 0x6f401785890322 0x9c20c8c0310fd2 0x79c0f485350b6a)))) (q (q (q (w 0x64e2b286770a5a 0x224045839b0ac1 0x64c09140898172 0x162439580370076) (w 0x7f43b18153001a 0xf407b85810112 0x64439785730cfe 0x1fa409c802f0062)) (q (w 0x3b4321400d8062 0x281c190402f8a1a 0x21a407b83bb07fa 0x1ba40fe87630182) (w 0x135c03f802f0e22 0x22018c00d0272 0xde1a0856b0052 0xada01dc06502a1))) (q (q (w 0xd0401b85870b2a 0x2d201bc5a30bc2 0x4cc2cc817b071e 0x74c23d83670226) (w 0x206400180d3052e 0x3f4321860b08e6 0x17c2ef40038682 0x29c00180b7012e)) (q (w 0x15ac28685a3006e 0x3409c84d70e5e 0x36438840378062 0x140c01d82aa807b) (w 0x1ba430387630182 0x17e12785e90077 0x8844b4833b022d 0x93c02f803b062e)))))))) (q (q (q (q (q (q (q (w 0x50a01dc0fd0206 0x184c388803b01ee 0x47c0fe87630aca 0x135c0188037007a) (w 0x1b22018c00d0272 0x17044f0846b0276 0x56c1fe817b04ca 0xde03f809f0776)) (q (w 0x35401b80eb0d95 0xc409c815f0196 0x3042d6400d801a 0x1a0c075836f0776) (w 0x35403f800d0a02 0x3601881390dd2 0x95201bc0391369 0x304127802d058a))) (q (q (w 0x8f428080eb0206 0x1ba406a800d006e 0x2a43f4400d8062 0x3a2006c031001a) (w 0x158416e84cf0e76 0xff415c824f0262 0x198c1dd80af01a2 0x1d4002807f013e)) (q (w 0x39c2b9867f0356 0x3b40578688805b 0xb60d5872f005a 0xfcc04d870f081d) (w 0x6ac0168107005e 0x4e403f872f09ae 0xd3c383402d801a 0x184c03980210442)))) (q (q (q (w 0x344385402f8aca 0xbc15e82b9069a 0x1cbc01a81ab00ea 0x72016c00d005a) (w 0xe52017c2df00b6 0x21404184a5008e 0xb5c13183d902e2 0x36c0bd82d501c2)) (q (w 0xd404f8179019a 0xc6006802d005e 0x5e401bc075019d 0x40c05f80db0012) (w 0xee006802d0062 0x18d415e862d0039 0xd407e83170e0e 0x2dc01b818a807b))) (q (q (w 0xec0988031007a 0xde006802d005e 0x7ec03a814b0041 0x18ac05f83330012) (w 0xdc0838645026a 0xb401780310282 0x3401a813909ae 0x1c82006c00d0a22)) (q (w 0x9943d6846b025a 0x100439040218e22 0x363bb800c805b 0xf2432381d90e45) (w 0x20ec035843b08e2 0x1594326872f069a 0x174399857f0cfa 0x2bbc008402f8e66))))) (q (q (q (q (w 0x354010846b0806 0x1ccc0178011800e 0x4e42be863b0e56 0x1b2a010c00d037a) (w 0x1ccc00b802f828a 0x15f431d872b0022 0x3f2008c7330272 0x7f430c80d7062e)) (q (w 0x4438381630e66 0x189a008c00d0042 0xd5c0b68787134e 0x17a42ed810b06b6) (w 0x1a426b809f02b6 0x42c12b80a4802f 0xeac1df861c8043 0xde438c83670e56))) (q (q (w 0x11c405680b908be 0xb141a1825508c6 0x1ac005857d0c62 0x40412786e90e66) (w 0x104c00b87070042 0x534066802907fa 0x4401f87110e5e 0x2e006806909ae)) (q (w 0x5e2e0813b0d95 0x1c2b386a909dd 0x5c0bd402181aa 0x843f4809f02b6) (w 0x2c06a815f01e6 0x34034857d0c76 0x154313400b8022 0x51409289a702f6)))) (q (q (q (w 0x46005816b001a 0x4438382c50c69 0x3f418b87330dd2 0xbc3f440118016) (w 0x2e005801102be 0x18c438c816106f9 0x1ba439985810afa 0x2c07b800d0272)) (q (w 0x11ac503856e8017 0x35409c80f301aa 0x2e006800b0dd2 0x1152008c4e5003d) (w 0x4c41d84e50b6e 0x1cac10e834d0212 0x159432681fd0ec6 0x4e4374872f0e32))) (q (q (w 0x1b42044013801a 0x3405481630d06 0x1ddc00986e90016 0x87426780108017) (w 0x15fc33e87230e56 0xdcc0fe87630212 0x1cac38c83f309e6 0x4e4006872f0e46)) (q (w 0xe942b140118eee 0x1a0c204836f0806 0x4e400880d50e56 0x1240058035001a) (w 0xa241ab400b8016 0x116a006c64b04ea 0x1ea4005401181ca 0x4e17283568017)))))) (q (q (q (q (q (w 0x1cba00bc0b70011 0x7e2ee85cb0a8e 0x2c374806f00c1 0x11b407f4021837a) (w 0x564051858100c6 0x2cf402a86570d52 0x2ca405140298e22 0x15435481450e1e)) (q (w 0x40c04c896d0e22 0x5ec0508149000a 0xbe01081190206 0xc6174816f1379) (w 0x1c8c3958a0f11c9 0x15fc33086e90e5e 0xbe005802f006f 0xa408d85b315c5))) (q (q (w 0x2644b682eb0062 0x5ec00280a10126 0x4640ae81490206 0x1c8c35480e2800b) (w 0x46c40c838b0dd2 0xec00880288077 0x195c018815913e6 0x26404685730b92)) (q (w 0x40c0bd824f0126 0x140a281250292 0x160058021005e 0x1bc4d281290db5) (w 0xcc0a940118e22 0x1bc2de40218a9a 0xbe08286da8053 0x1c8c17881bd01f9)))) (q (q (q (w 0x1c1c115837f062e 0x1cbc017857f0f42 0x13b2018c0050016 0xcfc2e68091158a) (w 0xce0c2857f0f42 0x94c01981bd0205 0x1af4155824f04b6 0x15cc2e486fd030a)) (q (w 0x1ba406a81630182 0xc2019c3590016 0x1572002c0050fd2 0x30c2bc860301de) (w 0x101a000c7df0002 0x18940c383c50b6e 0x15fc3d082170c7e 0x15f43d780208063))) (q (q (w 0x2c01dc06f0043 0xf637487230a2e 0xfe12982c10549 0x133c2e1818102e5) (w 0x22405e81c90382 0x19842a6833f0042 0x61401f867f0afe 0x2c03785730b92)) (q (w 0x7242e28ad6807f 0xcfc04480bd0346 0x15cc33f854d0b7a 0x15fc330818509c2) (w 0xb4394806f008f 0x1c8c0058549007e 0x1401e86e9005b 0xee28b803a807f))))) (q (q (q (q (w 0x11a024c53b0009 0x15240378021099e 0x1c8c00580218b12 0xfe002803f0092) (w 0x541c181a30a11 0x562c58023042a 0x115a011c03f0dd1 0xcfc1a481a103ce)) (q (w 0x94c03785490b7a 0x3040c282a90556 0x15cc2e480d50dd2 0x8c00287230016) (w 0x4c1108028800b 0x8e01b872300e2 0x8c39781050e0d 0x14005803d0dd2))) (q (q (w 0xde0c285cc8047 0xf62bf87a10425 0x404026824b0019 0x36011800500e2) (w 0x3437e81ef0015 0xa8c4a280aa807f 0x153428181530172 0x1ebc30f8183041a)) (q (w 0x11e2b9867f0afa 0x19c5628abd0ce5 0x1e842e48047042e 0x179c268857f0ae6) (w 0x2c01f89491286 0x1bf428b800504f6 0x6f40b5400d801a 0x19ca006c005001a)))) (q (q (q (w 0xec006403f8172 0x1c4009400d8016 0x3600686e88027 0x7040e4817f00b1) (w 0x1e8401e82150a9a 0x9ec005806f0afe 0x1b040b480dc8077 0x1c4435680fb0906)) (q (w 0x54c05680b3157a 0x15f43d7854d0a06 0x83401f8ac4808f 0x1bf44a48943008e) (w 0xb401d82210026 0x1724011800504f6 0x3438d800b0ae6 0x8c010802c8027))) (q (q (w 0x1ba40058013001a 0x4e0148682801b 0x4c010c1590ad9 0x1400686e90016) (w 0x1af41a487068027 0x172406a8683030a 0x4c010800b0ae6 0x4e00686e9000a)) (q (w 0xd5411080370e45 0x5ac0de80710256 0x1ba40ac80050066 0x160058013001a) (w 0x1b92006c00b004a 0x8341544013805e 0x8e2a0800c8043 0x1c1c47584eb08bd))))))) (q (q (q (q (w 0x1cbc35b80430906 0x140c05680b30e22 0x2c2be87af0a9a 0x96005806f001a) (w 0x1f741f883a907c5 0x109c2bc85770b8e 0x85c11482250546 0x20640de83fd007a)) (q (w 0x18bc05d80810242 0x2c0fe85fd0afa 0x1adc3838207015a 0x2e4395872f0e66) (w 0x153407a80bd0166 0x54c07b85030e22 0x1bc005857d0f5e 0x2c011800d004a))) (q (q (w 0xf8c08483748047 0x9610e871914ea 0x1ba4006853d0045 0x130405688c2801b) (w 0x8e1f98639069a 0x8ac25840298e02 0x1bc03c86f8805b 0xd401680290e02)) (q (w 0xa6397800b001a 0x82c00a402d8a7a 0x21c267807d0062 0x1cac00ac1fd0bfa) (w 0x136c31c85890446 0x1524391806f0962 0x2c016846f0a76 0x32017c029001a)))) (q (q (w 0x14ec014403388de 0x80c1118014806f 0x136c31c87290e42 0x200ac1fd00de) (w 0x82c2c5801906e6 0x88c113807d0062 0x1c8c3958203099e 0x18e426d8087002a)) (w 0x18642a4829f00de 0x2c2b9867f03fa 0xb4014800d006e 0xc033005e))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,942112),(1,338960121814511499895195946880787280969842),(2,126456052269171),(3,1761313),(5,46),(7,103366442541170),(8,569517102686993733635365265440),(9,8855301946568222302240),(11,120406926311558),(13,100058712514586),(14,136901547188390),(15,1292665041430642736),(16,93693817303194937204064271),(17,968379480584609824),(18,454664766853846717871925543475258050330630),(19,8670798477591716356242),(21,4206132396423546994706),(26,1581239),(28,120409476645021),(32,1121516718168154259),(34,846777345394131058),(37,8855473083357954695207),(39,614090803520912371778742173729),(40,70730241085224981237751855),(41,12148170866),(42,12953395353),(43,75264155635162102235725938),(56,12953559221),(59,19261816879),(61,986350994248294432),(71,3357699280767576850446),(74,8486331036854419079215),(75,98415552807026),(78,9187519000632232583282),(83,1121520566727778418),(88,8486331036855090610223),(93,128657558495279),(99,1053945678844493871),(106,704545),(111,117651435544608),(117,14698127515),(120,8634067138824708964486),(124,12953559197),(131,12282388594),(134,11611234443),(135,3209985700643714891790),(136,986403774698618894),(137,12684992669),(138,86322065752154),(142,120410617757835),(143,136904365744242),(147,100616723734642),(151,1117016964818460786),(155,101167352037490),(158,1058449278807416946),(159,12953428128),(163,100615649935474),(167,100616924930162),(169,157232310468622),(170,16174817437),(171,12766687287315840819219),(178,1058466321237368946),(179,136902151151776),(196,101167351783538),(198,12282126450),(199,12215058455),(226,11806461178467179749408),(258,157233317150742),(267,1360112928808026126),(270,15705260107),(283,1121496924475826326),(294,544971292731113504),(298,30790016974870),(315,8670960626972531286130),(333,1116998822071083160),(365,594280736224077410239720456218),(400,47834259308566),(404,287),(412,824242854582960266),(416,120410953375858),(418,508955139558866966),(421,1441187618913452064),(467,190221619183627),(529,28724166703),(536,66196141802109452939427862),(539,9187464955233519591538),(578,136903761952921),(581,792352958149339777467081490464),(606,986407080079573106),(641,1288077325875019790),(646,1017933926738837618),(648,1499169),(657,15906685155),(678,2147663886),(679,2398328957551801188366),(690,413),(691,126454038577185),(697,420),(702,428),(703,424),(706,1121523313761656947),(727,508957338582122518),(740,3449143),(747,3383583),(765,986406527370879090),(772,13208332681418425950255),(792,3514715),(796,3154378774),(797,3514711),(807,981890282352779328),(811,136902151053472),(817,70730241085215083955568755),(820,517963990832963606),(852,117659959230487),(883,9150620988537844391975),(928,2941215),(959,11437526296992653131814),(967,3481935),(976,3481903),(983,3514655),(997,1771099121151471960078),(1012,1572897),(1021,106115020226720),(1036,120410617782426),(1053,193521630543904),(1065,100616656593031),(1098,3210111812980367835146),(1171,869298094323531929),(1242,1277985),(1338,183623408468015),(1348,216198623187435542),(1414,1598813605334491183),(1426,12886147105),(1428,10470228001),(1429,1080990361923018823),(1439,106115221553309)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2569789 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (w 0x119c44a83ed011d 0x55c0378321074e 0x1cbc39984030cd2 0x18c431d87af0e32) (w 0x35437480c10afa 0x56409f817a801b 0x198c0868050802b 0x26d405d80eb0072)) (q (w 0x42a080070e0e 0x59c00a40198016 0x1c1c2c2802982b2 0x400c800d0002) (w 0x3600081630016 0x92c02a87fb0029 0x1c1c0aa81591652 0x40b1800d0002))) (q (q (w 0x2c00d8000801b 0x16006800501ee 0x2006c2e10039 0xa2000c0050a22) (w 0x20ea002c1590cae 0x51a00ac7010c9e 0x8140a980ad01ee 0x2c03780010016)) (q (w 0x6e037854e8033 0x49a00ec6390015 0x5f41998217037a 0x4dc007817702ea) (w 0x3e0058001012a 0x18e2014c3290031 0x2c94016c00b031e 0x442014cb250052)))) (q (q (q (w 0x1cbc1a0800b00de 0xa401a802c805f 0xd0440c8056805b 0x13a018c001013a) (w 0x2c2a08567030a 0x140aa80350dd2 0xce014802d1652 0x91459f82bd04a9)) (q (w 0x31c127805302f6 0x1ba4000800b0066 0x3e401a80070d52 0xb459480050536) (w 0x129c2d740058052 0x12f43978277015a 0x4002800b0906 0x140c3a08608800f))) (q (q (w 0xa60378b2b0e3a 0x81411583f3003d 0x6c15e85a509f6 0x2c3200fc7070456) (w 0x43c3e584d5057e 0x1bc0258029005b 0x2c000801f0e02 0x3dc1a282da803f)) (q (w 0x118c24283af0862 0x1400580c1003e 0x150400387110a2e 0x442003c00b0026) (w 0x2c037801107fa 0x1c44060801c8023 0xa4060802c8027 0x4380806f0096))))) (q (q (q (q (w 0x63419c401f8016 0x14083823702ca 0x14ec00340298002 0x401740078052) (w 0xb143738a888053 0x304008822b0036 0x1c4400f87110016 0x1c2a085170052)) (q (w 0x1c1a003c53b0dd2 0x62008c6130696 0x4f418b80110bae 0x214c15e82d302f6) (w 0x5940c680090312 0x1e0028001000e 0x2a004c0130dd1 0x26004872f0046))) (q (q (w 0x5dc0ba81270665 0x32402280b1004e 0x8dc170800d018a 0x408380050016) (w 0x122c00a400d8a82 0x149c0a7813d0226 0xb4c097817b0a46 0x193400782bd05ba)) (q (w 0x17742eb87a10c26 0x14005801900de 0x24000800d0a82 0x1dfa003c53b000e) (w 0x1a004c1850056 0x5c01840078fd2 0x400284370082 0x12fa006c00b01be)))) (q (q (q (w 0x25c078811d079a 0x10dc1a080410a1a 0x3e00080a7000a 0x45404b85fb0005) (w 0x10dc020850d001e 0x29c08f848f000a 0x34009800109ae 0x29d2001c6e9000e)) (q (w 0x2b422f8369043a 0x1e3c0028483003a 0xc003800b0afe 0x1ea001c6e90026) (w 0x36374800b0002 0x2f405c878f0049 0x18e4223806f0afe 0x137400584230f5e))) (q (q (w 0x2c06f8007001a 0x842a640078dd2 0x4004800a801b 0x3405c87230b92) (w 0x9340e28223044e 0x184c3838733058a 0x2c2b985c90aca 0x63748003000e)) (q (w 0x2c00080770031 0x1c449340018fd2 0x5bc02a813f02f6 0x50002) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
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
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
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
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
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
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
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
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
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
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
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
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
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
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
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
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h55 h59 h61 h62 h72 h79 h95 h97 h103 h112 h119 h123 h126
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u119 Z3250 119) 127)
  have u125 := (R u127 (R u119 Z3254 119) 127)
  have u111 := (R u127 (R u119 Z3260 119) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u15 := (R (R (R Z3980 u62 62) u79 79) u126 126)
  have u17 := (R (R Z4015 u62 62) u126 126)
  have u81 := (R (R Z4016 u62 62) u126 126)
  have u33 := (R (R Z4101 u62 62) u126 126)
  have u39 := (R (R (R Z4113 u62 62) u103 103) u126 126)
  have u48 := (R (R (R Z4140 u62 62) u112 112) u126 126)
  have u50 := (R (R Z4151 u62 62) u126 126)
  have u114 := (R (R Z4152 u62 62) u126 126)
  have u47 := (R u63 (R u48 (R u39 Z2390 39) 48) 63)
  have good : Claims4 f s2569789 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u82 Z1119 82),Z2067,Z3547⟩,⟨(R u72 Z403 72),(R u18 Z1297 18),Z2258,Z3842⟩,⟨Z628,(R Z1473 u61 61),Z2655,Z4075⟩,⟨Z926,(R u34 Z1801 34),Z2995,Z926⟩⟩,⟨⟨(R u65 Z125 65),Z1182,(R Z2112 u97 97),Z3639⟩,⟨(R u65 Z452 65),Z1344,(R (R Z2325 u111 111) u125 125),Z3918⟩,⟨(R Z668 u79 79),(R Z1526 u62 62),(R (R Z2726 u55 55) u61 61),Z4156⟩,⟨(R u18 Z981 18),(R u39 Z1854 39),(R (R Z3120 u123 123) u128 128),(R u18 Z981 18)⟩⟩,⟨⟨(R u1 Z212 1),Z1223,(R u98 Z2160 98),Z3737⟩,⟨(R u15 Z531 15),Z1398,(R u48 Z2446 48),Z3955⟩,⟨Z720,(R u63 Z1571 63),(R u127 (R u119 Z2843 119) 127),Z720⟩,⟨Z1027,(R u34 Z1906 34),Z3324,Z1027⟩⟩,⟨⟨Z293,Z1262,(R (R Z2222 u111 111) u123 123),Z3789⟩,⟨Z600,Z1430,(R (R Z2616 u55 55) u59 59),Z4044⟩,⟨(R u48 (R u15 Z784 15) 48),(R u98 Z1735 98),(R (R Z2938 u59 59) u61 61),(R u48 (R u15 Z784 15) 48)⟩,⟨(R Z1071 u81 81),(R (R (R u39 Z1979 39) u47 47) u55 55),Z3467,(R Z1071 u81 81)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1129,Z2083,Z3591⟩,⟨(R u1 Z420 1),(R u82 Z1316 82),(R Z2270 u112 112),Z3860⟩,⟨(R u15 Z633 15),Z1490,(R Z2673 u50 50),Z4114⟩,⟨(R Z940 u17 17),(R u98 Z1826 98),Z3071,(R Z940 u17 17)⟩⟩,⟨⟨(R u65 Z129 65),Z1189,(R u34 Z2119 34),Z3670⟩,⟨(R Z509 u66 66),(R Z1366 u59 59),(R u48 Z2330 48),Z3929⟩,⟨Z701,Z1532,(R Z2751 u125 125),Z4160⟩,⟨(R u82 Z998 82),(R u39 Z1868 39),(R u63 (R (R (R (R Z3247 u47 47) u55 55) u59 59) u61 61) 63),(R u82 Z998 82)⟩⟩,⟨⟨(R u65 Z231 65),(R u72 Z1227 72),Z2174,Z3749⟩,⟨Z546,Z1406,(R u48 (R Z2459 u47 47) 48),Z3959⟩,⟨(R u15 Z725 15),Z1623,Z2859,(R u15 Z725 15)⟩,⟨Z1039,(R u34 Z1922 34),Z3333,Z1039⟩⟩,⟨⟨(R u39 (R u15 Z315 15) 39),Z1268,(R u48 Z2228 48),Z3801⟩,⟨Z607,Z1437,Z2623,(R (R Z4049 u62 62) u126 126)⟩,⟨(R u72 Z814 72),Z1746,Z2958,(R u72 Z814 72)⟩,⟨(R u18 Z1081 18),Z2011,Z3493,(R u18 Z1081 18)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z1151 u55 55),Z2091,Z3613⟩,⟨(R u65 Z437 65),(R u82 Z1325 82),Z2283,Z3875⟩,⟨Z651,(R (R Z1497 u95 95) u125 125),Z2693,(R (R Z4123 u62 62) u126 126)⟩,⟨Z951,(R u98 Z1836 98),(R Z3092 u59 59),Z951⟩⟩,⟨⟨(R u72 Z184 72),(R Z1208 u8 8),(R u34 Z2134 34),Z3697⟩,⟨(R u15 Z517 15),Z1381,(R u48 Z2344 48),Z3936⟩,⟨Z707,(R Z1551 u126 126),(R (R Z2779 u50 50) u62 62),(R (R Z4166 u62 62) u126 126)⟩,⟨(R u82 Z1008 82),Z1887,(R u63 (R u48 Z3272 48) 63),(R u82 Z1008 82)⟩⟩,⟨⟨(R u65 Z239 65),Z1236,(R (R Z2195 u47 47) u59 59),Z3762⟩,⟨Z558,Z1421,(R (R (R Z2511 u17 17) u33 33) u50 50),Z4019⟩,⟨(R (R u15 Z747 15) u47 47),Z1644,(R Z2883 u55 55),(R (R u15 Z747 15) u47 47)⟩,⟨Z1051,(R u98 Z1942 98),Z3341,Z1051⟩⟩,⟨⟨(R u72 Z329 72),Z1280,(R u48 Z2235 48),Z3813⟩,⟨Z614,Z1441,(R u119 Z2632 119),Z4060⟩,⟨(R (R Z826 u79 79) u112 112),(R u39 Z1764 39),(R Z2962 u123 123),(R (R Z826 u79 79) u112 112)⟩,⟨(R u18 Z1094 18),(R u39 Z2017 39),Z3505,(R u18 Z1094 18)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1156,Z2102,Z3619⟩,⟨(R u65 Z446 65),(R u82 Z1332 82),(R (R Z2300 u47 47) u61 61),Z3883⟩,⟨Z663,Z1501,Z2710,(R (R Z4132 u62 62) u126 126)⟩,⟨Z963,(R u98 Z1840 98),Z3111,Z963⟩⟩,⟨⟨(R u1 Z205 1),(R u72 Z1214 72),(R u98 Z2152 98),Z3719⟩,⟨(R u15 Z524 15),(R (R Z1392 u95 95) u123 123),(R (R Z2376 u112 112) u126 126),Z3945⟩,⟨Z716,(R u63 Z1562 63),(R (R Z2804 u114 114) u126 126),Z716⟩,⟨(R u82 Z1012 82),(R (R Z1900 u97 97) u103 103),Z3318,(R u82 Z1012 82)⟩⟩,⟨⟨Z281,Z1248,(R (R Z2217 u111 111) u123 123),Z3773⟩,⟨Z565,Z1426,(R (R (R Z2538 u81 81) u97 97) u114 114),Z4034⟩,⟨Z777,(R (R Z1655 u95 95) u128 128),Z2912,Z777⟩,⟨Z1059,Z1955,Z3462,Z1059⟩⟩,⟨⟨(R u72 Z391 72),(R Z1287 u81 81),(R u48 Z2242 48),Z3829⟩,⟨(R u15 Z619 15),Z1464,(R Z2644 u123 123),Z4068⟩,⟨(R u82 Z910 82),Z1781,Z2969,(R u82 Z910 82)⟩,⟨(R u82 Z1109 82),(R u72 Z2053 72),Z3538,(R u82 Z1109 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u82 Z1120 82),Z2076,Z3559⟩,⟨(R u72 Z404 72),(R u18 Z1299 18),Z2259,Z3848⟩,⟨(R u15 Z630 15),Z1478,Z2656,Z4076⟩,⟨Z934,(R u34 Z1802 34),(R (R Z3012 u114 114) u126 126),Z934⟩⟩,⟨⟨(R u65 Z126 65),Z1184,(R Z2114 u97 97),Z3641⟩,⟨Z486,Z1355,(R (R Z2326 u111 111) u125 125),Z3923⟩,⟨(R Z670 u79 79),Z1527,(R u119 Z2727 119),(R (R Z4157 u62 62) u126 126)⟩,⟨(R u18 Z983 18),(R u39 Z1855 39),(R Z3121 u123 123),(R u18 Z983 18)⟩⟩,⟨⟨(R u65 Z225 65),(R u72 Z1224 72),(R u98 Z2161 98),Z3738⟩,⟨Z536,Z1399,(R u48 Z2453 48),Z3956⟩,⟨Z721,(R u63 (R u15 Z1572 15) 63),(R u127 (R u119 Z2847 119) 127),Z721⟩,⟨Z1032,(R u34 Z1910 34),Z3325,Z1032⟩⟩,⟨⟨(R Z298 u66 66),Z1264,Z2223,Z3793⟩,⟨Z601,Z1432,(R (R Z2619 u55 55) u59 59),Z4045⟩,⟨(R u48 (R u15 Z787 15) 48),(R u98 Z1736 98),Z2946,(R u48 (R u15 Z787 15) 48)⟩,⟨(R Z1072 u81 81),(R (R (R u39 Z1982 39) u47 47) u55 55),Z3488,(R Z1072 u81 81)⟩⟩⟩,⟨⟨⟨Z88,Z1130,(R Z2086 u33 33),Z3595⟩,⟨(R u1 Z421 1),(R u82 Z1319 82),(R Z2271 u112 112),Z3861⟩,⟨(R u15 Z634 15),(R Z1494 u95 95),Z2678,Z4120⟩,⟨(R Z941 u17 17),(R u98 Z1827 98),Z3085,(R Z941 u17 17)⟩⟩,⟨⟨(R u65 Z130 65),Z1191,(R u34 Z2122 34),Z3680⟩,⟨(R Z510 u66 66),(R Z1367 u59 59),(R u48 Z2331 48),Z3930⟩,⟨Z703,Z1534,Z2756,(R (R Z4161 u62 62) u126 126)⟩,⟨(R u82 Z999 82),Z1872,(R u63 Z3269 63),(R u82 Z999 82)⟩⟩,⟨⟨(R u65 Z232 65),(R u72 Z1228 72),Z2179,Z3756⟩,⟨Z547,Z1407,(R u48 (R Z2460 u47 47) 48),(R (R Z3960 u62 62) u126 126)⟩,⟨(R u15 Z726 15),Z1629,Z2878,(R u15 Z726 15)⟩,⟨Z1043,(R u98 Z1932 98),Z3335,Z1043⟩⟩,⟨⟨(R u15 Z317 15),Z1273,(R u48 Z2229 48),Z3803⟩,⟨Z611,Z1438,(R u119 Z2626 119),Z4050⟩,⟨Z815,(R u39 Z1751 39),(R (R Z2959 u123 123) u125 125),Z815⟩,⟨(R u18 Z1083 18),(R u48 (R u39 Z2013 39) 48),Z3495,(R u18 Z1083 18)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z1153 u55 55),Z2093,Z3614⟩,⟨(R u65 Z440 65),(R u82 Z1328 82),Z2285,Z3880⟩,⟨Z652,(R Z1498 u125 125),(R Z2696 u114 114),Z4127⟩,⟨Z952,(R u98 Z1837 98),(R Z3093 u59 59),Z952⟩⟩,⟨⟨(R u72 Z185 72),Z1210,(R u98 Z2145 98),Z3703⟩,⟨(R u15 Z518 15),(R (R Z1389 u95 95) u123 123),(R Z2354 u62 62),Z3937⟩,⟨Z713,(R Z1552 u126 126),Z2782,(R (R Z4167 u62 62) u126 126)⟩,⟨(R u82 Z1009 82),Z1888,(R u63 Z3273 63),(R u82 Z1009 82)⟩⟩,⟨⟨Z244,Z1239,(R (R Z2196 u47 47) u59 59),Z3763⟩,⟨(R Z559 u79 79),Z1423,(R (R (R Z2512 u17 17) u33 33) u50 50),Z4023⟩,⟨(R (R u15 Z748 15) u47 47),Z1649,(R Z2884 u55 55),(R (R u15 Z748 15) u47 47)⟩,⟨Z1052,(R u98 Z1943 98),Z3424,Z1052⟩⟩,⟨⟨(R u72 Z332 72),(R Z1282 u81 81),(R u48 Z2236 48),Z3817⟩,⟨Z616,Z1444,(R u119 Z2633 119),Z4061⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u39 Z1765 39),(R (R Z2964 u123 123) u125 125),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R u82 Z1103 82),(R u48 (R u39 Z2019 39) 48),Z3517,(R u82 Z1103 82)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1167,Z2103,Z3620⟩,⟨(R u65 Z447 65),(R u82 Z1334 82),(R (R Z2302 u47 47) u61 61),Z3884⟩,⟨Z664,Z1502,(R (R Z2721 u55 55) u61 61),Z4153⟩,⟨(R Z966 u81 81),(R u98 Z1841 98),Z3113,(R Z966 u81 81)⟩⟩,⟨⟨(R u1 Z206 1),(R u72 Z1216 72),(R u98 Z2154 98),Z3722⟩,⟨(R u15 Z525 15),(R (R Z1393 u95 95) u123 123),(R (R Z2378 u112 112) u126 126),Z3946⟩,⟨Z717,(R u63 (R u15 Z1563 15) 63),(R u127 (R u119 Z2834 119) 127),Z717⟩,⟨Z1021,(R (R Z1901 u97 97) u103 103),Z3319,Z1021⟩⟩,⟨⟨Z282,Z1251,(R (R Z2219 u111 111) u123 123),Z3774⟩,⟨Z594,Z1427,(R (R (R Z2539 u81 81) u97 97) u114 114),Z4035⟩,⟨(R u15 Z778 15),(R (R Z1656 u95 95) u128 128),(R (R Z2933 u59 59) u61 61),(R u15 Z778 15)⟩,⟨Z1063,(R u39 Z1962 39),Z3463,Z1063⟩⟩,⟨⟨(R u72 Z400 72),Z1288,Z2252,Z3830⟩,⟨(R u15 Z620 15),(R Z1469 u61 61),Z2647,Z4069⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1792,(R (R Z2990 u50 50) u62 62),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R u82 Z1113 82),(R (R Z2058 u103 103) u112 112),Z3540,(R u82 Z1113 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u82 Z1121 82),Z2077,Z3575⟩,⟨(R u72 Z405 72),(R u18 Z1303 18),Z2265,Z3854⟩,⟨(R u15 Z631 15),Z1479,(R Z2670 u50 50),Z4077⟩,⟨Z935,(R u34 Z1810 34),(R (R Z3016 u114 114) u126 126),Z935⟩⟩,⟨⟨(R u65 Z127 65),Z1186,(R Z2115 u97 97),Z3644⟩,⟨Z497,(R Z1363 u59 59),(R (R Z2328 u111 111) u125 125),Z3924⟩,⟨Z671,Z1528,(R u119 Z2738 119),Z4158⟩,⟨(R u18 Z985 18),(R u39 Z1866 39),(R (R Z3122 u123 123) u128 128),(R u18 Z985 18)⟩⟩,⟨⟨(R u65 Z226 65),(R u72 Z1225 72),(R u98 Z2163 98),Z3739⟩,⟨Z541,Z1401,(R u48 (R Z2456 u47 47) 48),Z3957⟩,⟨Z722,(R u63 (R u15 Z1573 15) 63),(R u127 (R u119 Z2850 119) 127),Z722⟩,⟨Z1037,(R u34 Z1911 34),Z3327,Z1037⟩⟩,⟨⟨Z300,Z1265,(R u48 Z2224 48),Z3794⟩,⟨Z605,Z1433,(R (R Z2620 u55 55) u59 59),Z4046⟩,⟨(R u48 Z793 48),(R u98 Z1739 98),Z2947,(R u48 Z793 48)⟩,⟨(R Z1074 u81 81),(R (R (R u39 Z1983 39) u47 47) u55 55),Z3489,(R Z1074 u81 81)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1135,(R Z2088 u33 33),Z3596⟩,⟨(R u1 Z423 1),(R u82 Z1322 82),(R Z2275 u112 112),Z3866⟩,⟨Z643,(R (R Z1495 u95 95) u125 125),Z2682,Z4121⟩,⟨Z948,(R u98 Z1828 98),Z3086,Z948⟩⟩,⟨⟨(R u72 Z172 72),Z1197,(R u34 Z2125 34),Z3684⟩,⟨Z512,Z1369,(R u48 Z2333 48),Z3934⟩,⟨Z704,Z1538,Z2757,Z4163⟩,⟨(R u82 Z1000 82),(R Z1877 u33 33),(R u63 (R u48 Z3270 48) 63),(R u82 Z1000 82)⟩⟩,⟨⟨(R u65 Z237 65),Z1230,(R (R Z2191 u47 47) u59 59),Z3758⟩,⟨Z548,Z1412,Z2488,Z4017⟩,⟨(R u15 Z729 15),Z1630,(R Z2880 u55 55),(R u15 Z729 15)⟩,⟨(R Z1044 u17 17),(R u98 Z1936 98),Z3337,(R Z1044 u17 17)⟩⟩,⟨⟨(R u39 (R u15 Z318 15) 39),Z1274,(R u48 Z2230 48),Z3806⟩,⟨Z612,Z1439,(R u119 Z2627 119),Z4055⟩,⟨(R u72 Z817 72),Z1754,(R (R Z2960 u123 123) u125 125),(R u72 Z817 72)⟩,⟨(R u18 Z1087 18),(R u39 Z2014 39),Z3496,(R u18 Z1087 18)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z1154 u55 55),Z2094,Z3616⟩,⟨(R u65 Z441 65),(R u82 Z1329 82),(R (R Z2297 u47 47) u61 61),Z3881⟩,⟨Z653,(R (R Z1499 u95 95) u125 125),(R Z2697 u114 114),Z4129⟩,⟨Z960,(R u98 Z1838 98),(R Z3094 u59 59),Z960⟩⟩,⟨⟨(R Z191 u66 66),(R u72 Z1211 72),(R u98 Z2148 98),Z3704⟩,⟨(R u15 Z519 15),(R (R Z1390 u95 95) u123 123),Z2362,Z3938⟩,⟨Z714,(R u63 Z1557 63),Z2795,Z714⟩,⟨(R u82 Z1010 82),Z1898,(R u63 (R u48 Z3274 48) 63),(R u82 Z1010 82)⟩⟩,⟨⟨(R u72 Z275 72),Z1242,Z2200,Z3764⟩,⟨(R Z560 u79 79),Z1424,(R (R (R Z2513 u17 17) u33 33) u50 50),Z4032⟩,⟨(R (R u15 Z749 15) u47 47),(R Z1653 u95 95),(R u119 Z2891 119),(R (R u15 Z749 15) u47 47)⟩,⟨Z1057,(R u98 Z1948 98),Z3445,Z1057⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R Z1285 u81 81),(R u48 Z2240 48),Z3823⟩,⟨Z617,Z1447,Z2636,Z4063⟩,⟨(R u82 Z906 82),(R Z1770 u33 33),Z2965,(R u82 Z906 82)⟩,⟨(R u82 Z1107 82),(R u48 Z2025 48),Z3524,(R u82 Z1107 82)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u119 Z1168 119),Z2106,Z3632⟩,⟨(R u65 Z449 65),Z1337,(R (R Z2323 u111 111) u125 125),Z3885⟩,⟨(R Z665 u79 79),Z1503,(R (R Z2722 u55 55) u61 61),Z4154⟩,⟨Z970,Z1850,(R (R Z3118 u123 123) u128 128),Z970⟩⟩,⟨⟨(R u1 Z207 1),Z1217,(R u98 Z2157 98),Z3733⟩,⟨(R u15 Z529 15),Z1394,(R (R Z2379 u112 112) u126 126),Z3950⟩,⟨Z718,(R u63 Z1568 63),(R u127 (R u119 Z2837 119) 127),Z718⟩,⟨Z1023,(R (R Z1904 u97 97) u103 103),Z3321,Z1023⟩⟩,⟨⟨(R u72 Z287 72),(R Z1256 u17 17),(R Z2220 u123 123),Z3786⟩,⟨Z595,Z1428,Z2594,Z4039⟩,⟨(R u15 Z780 15),(R (R Z1657 u95 95) u128 128),(R (R Z2934 u59 59) u61 61),(R u15 Z780 15)⟩,⟨Z1064,(R u39 Z1965 39),Z3464,Z1064⟩⟩,⟨⟨(R u72 Z401 72),(R u18 Z1290 18),Z2253,Z3835⟩,⟨(R u15 Z621 15),(R Z1470 u61 61),Z2652,Z4073⟩,⟨Z917,(R (R Z1795 u97 97) u103 103),(R (R Z2991 u50 50) u62 62),Z917⟩,⟨(R u82 Z1114 82),Z2064,Z3543,(R u82 Z1114 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1126,Z2080,Z3579⟩,⟨(R u1 Z417 1),(R u18 Z1306 18),Z2269,Z3858⟩,⟨(R u15 Z632 15),Z1481,(R Z2671 u50 50),(R (R Z4078 u62 62) u126 126)⟩,⟨Z936,(R u34 Z1813 34),(R (R Z3017 u114 114) u126 126),Z936⟩⟩,⟨⟨(R u65 Z128 65),Z1187,(R Z2116 u97 97),Z3661⟩,⟨Z498,(R Z1364 u59 59),Z2329,Z3925⟩,⟨Z700,Z1529,(R u119 Z2739 119),Z4159⟩,⟨(R u82 Z997 82),(R u39 Z1867 39),(R u63 Z3236 63),(R u82 Z997 82)⟩⟩,⟨⟨(R u65 Z227 65),Z1226,Z2170,Z3745⟩,⟨Z542,Z1403,(R u48 (R Z2458 u47 47) 48),Z3958⟩,⟨Z723,Z1606,(R u119 (R Z2855 u103 103) 119),Z723⟩,⟨Z1038,(R u34 Z1916 34),Z3328,Z1038⟩⟩,⟨⟨(R u15 Z314 15),Z1267,Z2226,Z3800⟩,⟨Z606,Z1436,(R u119 Z2621 119),Z4048⟩,⟨(R u48 Z796 48),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2948,(R u48 Z796 48)⟩,⟨(R u18 Z1077 18),(R (R (R u39 Z1984 39) u47 47) u55 55),Z3491,(R u18 Z1077 18)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1141,(R Z2089 u33 33),Z3603⟩,⟨(R u1 Z424 1),(R u82 Z1323 82),Z2276,Z3868⟩,⟨Z650,(R (R Z1496 u95 95) u125 125),Z2691,Z4122⟩,⟨Z949,(R u98 Z1829 98),Z3091,Z949⟩⟩,⟨⟨Z175,Z1200,(R u34 Z2128 34),Z3686⟩,⟨(R u15 Z513 15),Z1370,(R u48 Z2342 48),Z3935⟩,⟨Z705,Z1540,(R (R Z2778 u50 50) u62 62),(R (R Z4164 u62 62) u126 126)⟩,⟨(R u82 Z1007 82),Z1886,(R u63 Z3271 63),(R u82 Z1007 82)⟩⟩,⟨⟨(R u65 Z238 65),Z1235,(R (R Z2193 u47 47) u59 59),Z3760⟩,⟨Z554,Z1413,Z2499,Z4018⟩,⟨(R u15 Z735 15),Z1631,(R Z2881 u55 55),(R u15 Z735 15)⟩,⟨(R Z1048 u17 17),(R u98 Z1938 98),Z3339,(R Z1048 u17 17)⟩⟩,⟨⟨(R u39 (R u15 Z320 15) 39),Z1277,Z2233,Z3810⟩,⟨Z613,Z1440,Z2630,Z4059⟩,⟨(R u72 Z820 72),(R u39 Z1763 39),(R (R Z2961 u123 123) u125 125),(R u72 Z820 72)⟩,⟨(R u18 Z1089 18),(R u48 (R u39 Z2016 39) 48),Z3500,(R u18 Z1089 18)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z1155 u55 55),Z2096,Z3618⟩,⟨(R u65 Z443 65),(R u82 Z1331 82),(R (R Z2299 u47 47) u61 61),Z3882⟩,⟨Z654,Z1500,Z2700,Z4131⟩,⟨Z961,(R u98 Z1839 98),(R Z3096 u59 59),Z961⟩⟩,⟨⟨Z194,Z1213,(R u98 Z2151 98),Z3706⟩,⟨Z522,(R Z1391 u123 123),Z2364,(R (R Z3939 u62 62) u126 126)⟩,⟨Z715,(R u63 Z1560 63),(R (R Z2800 u114 114) u126 126),Z715⟩,⟨(R u82 Z1011 82),(R (R Z1899 u97 97) u103 103),Z3317,(R u82 Z1011 82)⟩⟩,⟨⟨(R u72 Z276 72),Z1247,Z2205,Z3765⟩,⟨(R Z564 u79 79),Z1425,(R (R (R Z2537 u81 81) u97 97) u114 114),(R (R Z4033 u62 62) u126 126)⟩,⟨(R (R u15 Z750 15) u47 47),(R (R Z1654 u95 95) u128 128),(R Z2911 u128 128),(R (R u15 Z750 15) u47 47)⟩,⟨Z1058,(R u98 Z1949 98),Z3460,Z1058⟩⟩,⟨⟨(R u72 Z381 72),(R Z1286 u81 81),(R u48 Z2241 48),Z3826⟩,⟨Z618,Z1455,(R u119 Z2639 119),(R (R Z4064 u62 62) u126 126)⟩,⟨(R u82 Z907 82),Z1780,Z2968,(R u82 Z907 82)⟩,⟨(R u82 Z1108 82),(R u48 Z2028 48),Z3536,(R u82 Z1108 82)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z1176 u95 95),Z2109,Z3635⟩,⟨(R u65 Z450 65),Z1341,(R Z2324 u111 111),Z3886⟩,⟨(R Z667 u79 79),Z1514,(R (R Z2724 u55 55) u61 61),Z4155⟩,⟨(R u18 Z972 18),Z1852,(R (R Z3119 u123 123) u128 128),(R u18 Z972 18)⟩⟩,⟨⟨(R u1 Z211 1),(R u72 Z1222 72),(R u98 Z2158 98),Z3735⟩,⟨(R u15 Z530 15),Z1395,(R (R Z2381 u112 112) u126 126),Z3951⟩,⟨Z719,(R u63 (R u15 Z1569 15) 63),(R u127 (R u119 Z2841 119) 127),Z719⟩,⟨Z1025,Z1905,Z3323,Z1025⟩⟩,⟨⟨(R u72 Z288 72),(R Z1260 u17 17),(R (R Z2221 u111 111) u123 123),Z3787⟩,⟨Z598,Z1429,(R (R Z2615 u55 55) u59 59),Z4040⟩,⟨(R u48 (R u15 Z781 15) 48),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R Z2935 u59 59) u61 61),(R u48 (R u15 Z781 15) 48)⟩,⟨Z1069,(R u39 Z1971 39),Z3465,Z1069⟩⟩,⟨⟨(R u72 Z402 72),(R u18 Z1293 18),Z2257,Z3837⟩,⟨(R u15 Z622 15),(R Z1471 u61 61),Z2654,Z4074⟩,⟨Z922,(R u34 Z1800 34),Z2994,Z922⟩,⟨(R u82 Z1115 82),Z2065,Z3545,(R u82 Z1115 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
