import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s2332797 : Store4 := (node (node (node (node (node (lf 155655) (lf 6241755211) (lf 3309861) (lf 155655)) (node (lf 5838675991) (lf 118761685827734) (lf 3219847) (lf 5838675991)) (node (lf 7181017131) (lf 1117024664621220008) (lf 7181017131) (lf 7181017131)) (node (lf 4094058539) (lf 139104933028083) (lf 4094058539) (lf 4094058539))) (node (node (lf 13356032135) (lf 183623811153934) (lf 3440961) (lf 13356032135)) (node (lf 237595) (lf 120960373571738) (lf 1245208) (lf 237595)) (node (lf 1450151) (lf 68726792478765) (lf 1450151) (lf 1450151)) (node (lf 139100905971869) (lf 13872528070709319761976) (lf 139100905971869) (lf 139100905971869))) (node (node (lf 13624500363) (lf 14430150867) (lf 3424599) (lf 13624500363)) (node (lf 2214780943) (lf 63229100089443) (lf 136354877866086) (lf 2214780943)) (node (lf 417811) (lf 13577380161132188991568) (lf 417811) (lf 417811)) (node (lf 1630279) (lf 139104597278908) (lf 1630279) (lf 1630279))) (node (node (lf 7674638256168252850312) (lf 14832804051) (lf 3285391) (lf 7674638256168252850312)) (node (lf 1368103) (lf 127008761233574) (lf 1368103) (lf 1368103)) (node (lf 3825623063) (lf 1666395090623021106) (lf 3825623063) (lf 3825623063)) (node (lf 14564270279) (lf 3350935) (lf 14564270279) (lf 14564270279)))) (node (node (node (lf 1204363) (lf 14027432139) (lf 3162411) (lf 1204363)) (node (lf 5838659591) (lf 66526426882121) (lf 3359103) (lf 5838659591)) (node (lf 1417261) (lf 1630362445917470794) (lf 1417261) (lf 1417261)) (node (lf 172627352502298) (lf 139104664576181) (lf 172627352502298) (lf 172627352502298))) (node (node (lf 900812294115631238) (lf 7583965261) (lf 3195205) (lf 900812294115631238)) (node (lf 10537361547) (lf 14094516378) (lf 126454307012636) (lf 10537361547)) (node (lf 7583703085) (lf 13429788193594314162220) (lf 7583703085) (lf 7583703085)) (node (lf 4094107697) (lf 136905573990584) (lf 4094107697) (lf 4094107697))) (node (node (lf 112710479126669) (lf 16309215443) (lf 3318163) (lf 112710479126669)) (node (lf 157232310435854) (lf 15705358563) (lf 136355548954736) (lf 157232310435854)) (node (lf 1482805) (lf 132507057856721) (lf 1482805) (lf 1482805)) (node (lf 127008023060679) (lf 3129472) (lf 127008023060679) (lf 127008023060679))) (node (node (lf 10403111059) (lf 16443449557) (lf 3391859) (lf 10403111059)) (node (lf 15503532199) (lf 66528037642313) (lf 15503532199) (lf 15503532199)) (node (lf 170427658059798) (lf 134156727763122) (lf 170427658059798) (lf 170427658059798)) (node (lf 14027399305) (lf 3547567) (lf 14027399305) (lf 14027399305)))) (node (node (node (lf 2617434119) (lf 14832771277) (lf 3424567) (lf 2617434119)) (node (lf 117657878806662) (lf 119311441666201) (lf 3473791) (lf 117657878806662)) (node (lf 12684992683) (lf 129207851638955) (lf 12684992683) (lf 12684992683)) (node (lf 499765) (lf 1135043461982863540) (lf 499765) (lf 499765))) (node (node (lf 5033385995) (lf 132505178579089) (lf 3244363) (lf 5033385995)) (node (lf 103914386186381) (lf 14832803997) (lf 1753174) (lf 103914386186381)) (node (lf 16174686381) (lf 139104127639725) (lf 16174686381) (lf 16174686381)) (node (lf 1441222253529727008) (lf 68727329366109) (lf 1441222253529727008) (lf 1441222253529727008))) (node (node (lf 122891) (lf 1089988771796639890) (lf 3342691) (lf 122891)) (node (lf 270361) (lf 1612345848116297798) (lf 270361) (lf 270361)) (node (lf 12148170901) (lf 132506990543024) (lf 12148170901) (lf 12148170901)) (node (lf 117661167575174) (lf 8658034801) (lf 117661167575174) (lf 117661167575174))) (node (node (lf 14161240211) (lf 1761367) (lf 3277173) (lf 14161240211)) (node (lf 3825541159) (lf 132506789404873) (lf 3825541159) (lf 3825541159)) (node (lf 466969) (lf 66528306159701) (lf 466969) (lf 466969)) (node (lf 7181279307) (lf 3440927) (lf 7181279307) (lf 7181279307)))) (node (node (node (lf 11208351879) (lf 15906480269) (lf 3522875) (lf 11208351879)) (node (lf 7969822186296669536392) (lf 977398781112287384) (lf 117657408552976) (lf 7969822186296669536392)) (node (lf 12684992653) (lf 129758144315562) (lf 12684992653) (lf 12684992653)) (node (lf 8389107765) (lf 2039929) (lf 8389107765) (lf 8389107765))) (node (node (lf 11476787339) (lf 1728595) (lf 3490127) (lf 11476787339)) (node (lf 8117414157133615939724) (lf 139103053717661) (lf 1982578) (lf 8117414157133615939724)) (node (lf 132503030833297) (lf 1080994218401956012) (lf 132503030833297) (lf 132503030833297)) (node (lf 1679561) (lf 139104664527069) (lf 1679561) (lf 1679561))) (node (node (lf 114908697059465) (lf 6241853525) (lf 3391851) (lf 114908697059465)) (node (lf 1417385) (lf 128108608643239) (lf 1417385) (lf 1417385)) (node (lf 16443187381) (lf 64329148555315) (lf 16443187381) (lf 16443187381)) (node (lf 7047028807) (lf 3187075) (lf 7047028807) (lf 7047028807))) (node (node (lf 99516339658901) (lf 1540278906820018198) (lf 3375481) (lf 99516339658901)) (node (lf 12416589993) (lf 136905372803273) (lf 12416589993) (lf 12416589993)) (node (lf 136901614280857) (lf 68727597867061) (lf 136901614280857) (lf 136901614280857)) (node (lf 13758980235) (lf 3178789) (lf 13758980235) (lf 13758980235))))) (node (node (node (node (lf 141838208024582) (lf 7315497035) (lf 3326245) (lf 141838208024582)) (node (lf 188435) (lf 118211594469526) (lf 3375485) (lf 188435)) (node (lf 7181000715) (lf 1925227) (lf 7181000715) (lf 7181000715)) (node (lf 4094058523) (lf 136905641320661) (lf 4094058523) (lf 4094058523))) (node (node (lf 84122371432583) (lf 183623811121166) (lf 3522881) (lf 84122371432583)) (node (lf 221203) (lf 14765670554) (lf 136349643374616) (lf 221203)) (node (lf 1400999) (lf 68727060930637) (lf 1400999) (lf 1400999)) (node (lf 139100905906333) (lf 136905641238745) (lf 139100905906333) (lf 139100905906333))) (node (node (lf 7453250302387237781643) (lf 133605092925651) (lf 3490135) (lf 7453250302387237781643)) (node (lf 1812127759) (lf 194620672491619) (lf 138553901154406) (lf 1812127759)) (node (lf 942131) (lf 13577380161132188991536) (lf 942131) (lf 942131)) (node (lf 56630687899719) (lf 139104060407996) (lf 56630687899719) (lf 56630687899719))) (node (node (lf 7674638256168252833928) (lf 16443416787) (lf 3375473) (lf 7674638256168252833928)) (node (lf 6912548903) (lf 1908841) (lf 6912548903) (lf 6912548903)) (node (lf 170428060811302) (lf 134706483716307) (lf 170428060811302) (lf 170428060811302)) (node (lf 15638012103) (lf 3449251) (lf 15638012103) (lf 15638012103)))) (node (node (node (lf 9799024774) (lf 14832738507) (lf 3244331) (lf 9799024774)) (node (lf 712727) (lf 136903762043093) (lf 3383707) (lf 712727)) (node (lf 3288703019) (lf 1630362445917470762) (lf 3288703019) (lf 3288703019)) (node (lf 172627352436762) (lf 139104933028053) (lf 172627352436762) (lf 172627352436762))) (node (node (lf 1812062219) (lf 7583965257) (lf 3227973) (lf 1812062219)) (node (lf 85772310036618) (lf 1810525) (lf 128653330300956) (lf 85772310036618)) (node (lf 7583703081) (lf 139104396091627) (lf 7583703081) (lf 7583703081)) (node (lf 4094107681) (lf 136904768684216) (lf 4094107681) (lf 4094107681))) (node (node (lf 1171471) (lf 14430134419) (lf 3514795) (lf 1171471)) (node (lf 157231907782670) (lf 16242229475) (lf 138554572243056) (lf 157231907782670)) (node (lf 7852204085) (lf 132507057660081) (lf 7852204085) (lf 7852204085)) (node (lf 118210990497927) (lf 8658067577) (lf 118210990497927) (lf 118210990497927))) (node (node (lf 12013723795) (lf 16443482325) (lf 3424627) (lf 12013723795)) (node (lf 127004935774343) (lf 66528037642281) (lf 127004935774343) (lf 127004935774343)) (node (lf 1515577) (lf 133605831098546) (lf 1515577) (lf 1515577)) (node (lf 15638143177) (lf 3383707) (lf 15638143177) (lf 15638143177)))) (node (node (node (lf 9597689991) (lf 15906513101) (lf 3522871) (lf 9597689991)) (node (lf 6789122479188201341064) (lf 136903762043033) (lf 3506559) (lf 6789122479188201341064)) (node (lf 15906218155) (lf 129758144512202) (lf 15906218155) (lf 15906218155)) (node (lf 499757) (lf 1117027414004367540) (lf 499757) (lf 499757))) (node (node (lf 5033517067) (lf 132505178546321) (lf 3342667) (lf 5033517067)) (node (lf 6936696433977169445004) (lf 16980353229) (lf 1884262) (lf 6936696433977169445004)) (node (lf 11879653521) (lf 139104396091597) (lf 11879653521) (lf 11879653521)) (node (lf 1441222253529661472) (lf 14020102025498824900668) (lf 1441222253529661472) (lf 1441222253529661472))) (node (node (lf 122887) (lf 5973385299) (lf 3424615) (lf 122887)) (node (lf 270353) (lf 1612345848116297766) (lf 270353) (lf 270353)) (node (lf 16443154611) (lf 132506722107568) (lf 16443154611) (lf 16443154611)) (node (lf 126457260597382) (lf 1056889) (lf 126457260597382) (lf 126457260597382))) (node (node (lf 14161436819) (lf 1540279456911474758) (lf 3309941) (lf 14161436819)) (node (lf 3825606697) (lf 132506789404841) (lf 3825606697) (lf 3825606697)) (node (lf 991289) (lf 66528306159669) (lf 991289) (lf 991289)) (node (lf 7181262859) (lf 3473695) (lf 7181262859) (lf 7181262859)))) (node (node (node (lf 13355835527) (lf 5436399631) (lf 3350935) (lf 13355835527)) (node (lf 7969822190145161576584) (lf 14832787659) (lf 1179664) (lf 7969822190145161576584)) (node (lf 15906349229) (lf 129207784521898) (lf 15906349229) (lf 15906349229)) (node (lf 8389107757) (lf 13872528070710125199448) (lf 8389107757) (lf 8389107757))) (node (node (lf 13624270987) (lf 63227757764691) (lf 3211601) (lf 13624270987)) (node (lf 8117414157133615890572) (lf 139103053652125) (lf 2031736) (lf 8117414157133615890572)) (node (lf 132503030800529) (lf 1135037413930401964) (lf 132503030800529) (lf 132503030800529)) (node (lf 1745097) (lf 139104127525053) (lf 1745097) (lf 1745097))) (node (node (lf 6493974569610265067656) (lf 7852466261) (lf 3457387) (lf 6493974569610265067656)) (node (lf 1482921) (lf 127558852821190) (lf 1482921) (lf 1482921)) (node (lf 12685058197) (lf 1666395641519816786) (lf 12685058197) (lf 12685058197)) (node (lf 7047094345) (lf 3227907) (lf 7047094345) (lf 7047094345))) (node (node (lf 117108525703317) (lf 119311441748167) (lf 3424633) (lf 117108525703317)) (node (lf 15637881001) (lf 136905372803241) (lf 15637881001) (lf 15637881001)) (node (lf 136901614182553) (lf 13724918087124272185396) (lf 136901614182553) (lf 136901614182553)) (node (lf 15772246155) (lf 3195173) (lf 15772246155) (lf 15772246155))))) (node (node (node (node (lf 1138823) (lf 6241787981) (lf 3162407) (lf 1138823)) (node (lf 5838659603) (lf 1777753) (lf 3391869) (lf 5838659603)) (node (lf 1342130966025822218) (lf 59930564976683) (lf 1342130966025822218) (lf 1342130966025822218)) (node (lf 3422904347) (lf 136905641320629) (lf 3422904347) (lf 3422904347))) (node (node (lf 92919001391241) (lf 183623408467982) (lf 3547567) (lf 92919001391241)) (node (lf 221195) (lf 14765605018) (lf 138548666662936) (lf 221195)) (node (lf 96768433111182) (lf 68727060930605) (lf 96768433111182) (lf 96768433111182)) (node (lf 103915929829532) (lf 136905574121688) (lf 103915929829532) (lf 103915929829532))) (node (node (lf 86321394720907) (lf 16309199059) (lf 3244381) (lf 86321394720907)) (node (lf 157232310468630) (lf 194621209395299) (lf 136355146301546) (lf 157232310468630)) (node (lf 7717937171) (lf 13577380161132188794928) (lf 7717937171) (lf 7717937171)) (node (lf 6912925767) (lf 1139544861982818492) (lf 6912925767) (lf 6912925767))) (node (node (lf 5570256915) (lf 14295916693) (lf 3457393) (lf 5570256915)) (node (lf 6912532487) (lf 66528037642343) (lf 6912532487) (lf 6912532487)) (node (lf 170428060811286) (lf 134156727894226) (lf 170428060811286) (lf 170428060811286)) (node (lf 14564335817) (lf 3482023) (lf 14564335817) (lf 14564335817)))) (node (node (node (lf 1543626759) (lf 15906480331) (lf 3211569) (lf 1543626759)) (node (lf 118207768879251) (lf 119311441764505) (lf 3408255) (lf 118207768879251)) (node (lf 7315267629) (lf 1630361895557480490) (lf 7315267629) (lf 7315267629)) (node (lf 172626681348122) (lf 139104933028021) (lf 172626681348122) (lf 172626681348122))) (node (node (lf 5033287691) (lf 7583965201) (lf 3293509) (lf 5033287691)) (node (lf 1286173) (lf 1567303803253391388) (lf 136349911810076) (lf 1286173)) (node (lf 11216124826914660876304) (lf 132507057873101) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 3825606689) (lf 1121530463204868280) (lf 3825606689) (lf 3825606689))) (node (node (lf 1140973575) (lf 133605092909203) (lf 3162467) (lf 1140973575)) (node (lf 1318945) (lf 16242262243) (lf 1318945) (lf 1318945)) (node (lf 12416622771) (lf 132506990739664) (lf 12416622771) (lf 12416622771)) (node (lf 127007083520135) (lf 8658067569) (lf 127007083520135) (lf 127007083520135))) (node (node (lf 14161207443) (lf 16443416725) (lf 3473779) (lf 14161207443)) (node (lf 15503515783) (lf 13282196226605859799080) (lf 15503515783) (lf 15503515783)) (node (lf 466997) (lf 2007157) (lf 466997) (lf 466997)) (node (lf 8560262142083443769480) (lf 3359007) (lf 8560262142083443769480) (lf 8560262142083443769480)))) (node (node (node (lf 13355786375) (lf 14027432077) (lf 3359035) (lf 13355786375)) (node (lf 7969714099905612644488) (lf 136903762026649) (lf 3539327) (lf 7969714099905612644488)) (node (lf 12685025453) (lf 129758144512170) (lf 12685025453) (lf 12685025453)) (node (lf 499741) (lf 1135041812513849524) (lf 499741) (lf 499741))) (node (node (lf 11476770955) (lf 131955422757064) (lf 3440975) (lf 11476770955)) (node (lf 8117288054694580748428) (lf 14832738461) (lf 1917034) (lf 8117288054694580748428)) (node (lf 16174686377) (lf 139104396091565) (lf 16174686377) (lf 16174686377)) (node (lf 1441222253261226016) (lf 14020102025498824769596) (lf 1441222253261226016) (lf 1441222253261226016))) (node (node (lf 9731956875) (lf 6241820755) (lf 3457383) (lf 9731956875)) (node (lf 88521223381137) (lf 1612345298024710182) (lf 88521223381137) (lf 88521223381137)) (node (lf 12685090997) (lf 1990771) (lf 12685090997) (lf 12685090997)) (node (lf 1646665) (lf 1056881) (lf 1646665) (lf 1646665))) (node (node (lf 7748434236364146507923) (lf 1540279456911474710) (lf 3342709) (lf 7748434236364146507923)) (node (lf 7046832169) (lf 136904835915977) (lf 7046832169) (lf 7046832169)) (node (lf 8120639541) (lf 68727329415221) (lf 8120639541) (lf 8120639541)) (node (lf 1486246156249423882) (lf 3490079) (lf 1486246156249423882) (lf 1486246156249423882)))) (node (node (node (lf 11208417415) (lf 5033746447) (lf 3375425) (lf 11208417415)) (node (lf 7969822190145161560200) (lf 14832722075) (lf 131951059927056) (lf 7969822190145161560200)) (node (lf 15906218125) (lf 1941613) (lf 15906218125) (lf 15906218125)) (node (lf 8389107741) (lf 13872528070710125199416) (lf 8389107741) (lf 8389107741))) (node (node (lf 11476885643) (lf 63227757748243) (lf 3342673) (lf 11476885643)) (node (lf 2214813719) (lf 1135028616360984732) (lf 2064508) (lf 2214813719)) (node (lf 1466419) (lf 1135039063399170220) (lf 1466419) (lf 1466419)) (node (lf 1745101) (lf 139104597410012) (lf 1745101) (lf 1745101))) (node (node (lf 7674566190327676371080) (lf 7852499029) (lf 3244397) (lf 7674566190327676371080)) (node (lf 1482925) (lf 127558852821158) (lf 1482925) (lf 1482925)) (node (lf 16443220149) (lf 1666395641519816754) (lf 16443220149) (lf 16443220149)) (node (lf 7047159881) (lf 3293443) (lf 7047159881) (lf 7047159881))) (node (node (lf 1237015) (lf 118761685926086) (lf 3449251) (lf 1237015)) (node (lf 8560118009301034123400) (lf 1080992019110232232) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 101716906541208) (lf 13724936101522781667380) (lf 101716906541208) (lf 101716906541208)) (node (lf 128656552321162) (lf 3227941) (lf 128656552321162) (lf 128656552321162))))) (node (node (node (node (lf 1204359) (lf 7315628109) (lf 3309863) (lf 1204359)) (node (lf 188423) (lf 66526426882133) (lf 3416479) (lf 188423)) (node (lf 15771984011) (lf 58830516477995) (lf 15771984011) (lf 15771984011)) (node (lf 172627352502314) (lf 139104664576213) (lf 172627352502314) (lf 172627352502314))) (node (node (lf 110511187435657) (lf 1712209) (lf 3178821) (lf 110511187435657)) (node (lf 10537361555) (lf 120960373571738) (lf 1277980) (lf 10537361555)) (node (lf 1450033) (lf 13429734148749316948012) (lf 1450033) (lf 1450033)) (node (lf 138551150149804) (lf 136905574121656) (lf 138551150149804) (lf 138551150149804))) (node (node (lf 95118293082253) (lf 14295916691) (lf 3342685) (lf 95118293082253)) (node (lf 157232310468622) (lf 133606435250403) (lf 138554169589866) (lf 157232310468622)) (node (lf 12081062034) (lf 13577380161131920359472) (lf 12081062034) (lf 12081062034)) (node (lf 5839052807) (lf 1139544861982818492) (lf 5839052807) (lf 5839052807))) (node (node (lf 5570453523) (lf 14832836821) (lf 3482023) (lf 5570453523)) (node (lf 1324114368224616454) (lf 66527500755017) (lf 1324114368224616454) (lf 1324114368224616454)) (node (lf 170428060712982) (lf 134156727894194) (lf 170428060712982) (lf 170428060712982)) (node (lf 15638077641) (lf 3514795) (lf 15638077641) (lf 15638077641)))) (node (node (node (lf 2617368583) (lf 13758980237) (lf 3408183) (lf 2617368583)) (node (lf 118207768879239) (lf 136903762043081) (lf 3441023) (lf 118207768879239)) (node (lf 11879686315) (lf 130307900334283) (lf 11879686315) (lf 11879686315)) (node (lf 1548349) (lf 139104664330421) (lf 1548349) (lf 1548349))) (node (node (lf 2885902347) (lf 12396716465226405969936) (lf 3342661) (lf 2885902347)) (node (lf 103914386186389) (lf 16980353237) (lf 138548935098396) (lf 103914386186389)) (node (lf 11879686289) (lf 139104127639757) (lf 11879686289) (lf 11879686289)) (node (lf 1441222253529727024) (lf 2072701) (lf 1441222253529727024) (lf 1441222253529727024))) (node (node (lf 139279) (lf 16309182611) (lf 3309923) (lf 139279)) (node (lf 270365) (lf 1892455) (lf 270365) (lf 270365)) (node (lf 12685058227) (lf 132506990739632) (lf 12685058227) (lf 12685058227)) (node (lf 127008023044231) (lf 1056893) (lf 127008023044231) (lf 127008023044231))) (node (node (lf 12013756563) (lf 9003002018649834406036) (lf 3539315) (lf 12013756563)) (node (lf 3288670247) (lf 136905372803303) (lf 3288670247) (lf 3288670247)) (node (lf 466985) (lf 68727597867123) (lf 466985) (lf 466985)) (node (lf 1663051) (lf 3408159) (lf 1663051) (lf 1663051)))) (node (node (node (lf 10134610055) (lf 15906611405) (lf 3391803) (lf 10134610055)) (node (lf 7969822190145161576596) (lf 136903761928345) (lf 85771570872336) (lf 7969822190145161576596)) (node (lf 15906250925) (lf 1062978719843958954) (lf 15906250925) (lf 15906250925)) (node (lf 1024061) (lf 1135043461982617780) (lf 1024061) (lf 1024061))) (node (node (lf 13624254603) (lf 114912656949392) (lf 3457359) (lf 13624254603)) (node (lf 8117414157133615939732) (lf 16980353181) (lf 1966192) (lf 8117414157133615939732)) (node (lf 16174686353) (lf 132507057627309) (lf 16174686353) (lf 16174686353)) (node (lf 178126521466952) (lf 14020102025498287898684) (lf 178126521466952) (lf 178126521466952))) (node (node (lf 9731956871) (lf 7852433491) (lf 3342697) (lf 9731956871)) (node (lf 160532187676712) (lf 128108608643271) (lf 160532187676712) (lf 160532187676712)) (node (lf 12416622741) (lf 64329148555347) (lf 12416622741) (lf 12416622741)) (node (lf 5973286983) (lf 3162371) (lf 5973286983) (lf 5973286983))) (node (node (lf 86321931657363) (lf 1540279456911376406) (lf 3252619) (lf 86321931657363)) (node (lf 15637749927) (lf 136904835915945) (lf 15637749927) (lf 15637749927)) (node (lf 8120639529) (lf 68727597867093) (lf 8120639529) (lf 8120639529)) (node (lf 15772262603) (lf 3522847) (lf 15772262603) (lf 15772262603)))) (node (node (node (lf 13355901063) (lf 183623811153990) (lf 3408193) (lf 13355901063)) (node (lf 1269787) (lf 14765670602) (lf 85772107743256) (lf 1269787)) (node (lf 1450155) (lf 68727060930667) (lf 1450155) (lf 1450155)) (node (lf 8389107765) (lf 13872528070710125068344) (lf 8389107765) (lf 8389107765))) (node (node (lf 13624369291) (lf 1522279351851835410) (lf 3342675) (lf 13624369291)) (node (lf 2214813711) (lf 1859683) (lf 131956831289446) (lf 2214813711)) (node (lf 434227) (lf 1974385) (lf 434227) (lf 434227)) (node (lf 14228750536) (lf 139104597409980) (lf 14228750536) (lf 14228750536))) (node (node (lf 7674638247921714299016) (lf 14564368595) (lf 3342701) (lf 7674638247921714299016)) (node (lf 12081004712) (lf 127558852591782) (lf 12081004712) (lf 12081004712)) (node (lf 3825623079) (lf 1666395641519685682) (lf 3825623079) (lf 3825623079)) (node (lf 14027399367) (lf 3326211) (lf 14027399367) (lf 14027399367))) (node (node (lf 204823) (lf 118761685926038) (lf 3187075) (lf 204823)) (node (lf 1400875) (lf 1117020816129196200) (lf 1400875) (lf 1400875)) (node (lf 136351858458792) (lf 13724936103172250435636) (lf 136351858458792) (lf 136351858458792)) (node (lf 5436448843) (lf 3260709) (lf 5436448843) (lf 5436448843))))))
set_option maxRecDepth 65536 in
private def p2332797 : Prog := (q (q (q (q (q (q (q (q (q (w 0xfb2266c1e5037d 0xb9425d43ed8916 0x122c20e44cf8966 0x108e1f4842289a3) (w 0x1086210847d08f5 0x6fa23dc2c705b5 0xb941cd42918522 0xfac24483c889a7)) (q (w 0x1056245841487d7 0xc0222ac3e508a9 0x82426640f781ee 0x122424584628603) (w 0x13561f483f68917 0x125226bc4930791 0xfde1fb83c907d2 0x126a26cc08f0501))) (q (q (w 0x5cc0b144db81a6 0x137e0cb81ae89bb 0x1072270c14d028d 0xcac1a64415882a) (w 0x111423b842a89c7 0xeaa215c2ad036e 0xe041b444458526 0x139e17c83a489cb)) (q (w 0x10e221bc467086d 0xf8c20844398896 0x1214243841e87c7 0x105e24384168823) (w 0xf3c25e43ef87de 0x6dc1f0842e89d3 0x123c1e444eb8806 0xa461468290891f)))) (q (q (q (w 0x11021cfc421073d 0xf8c1f8444188fa 0x13be034809089db 0x1212278c2b3037d) (w 0xf9c1fa44f3890e 0xfd60b984ba87cf 0xf8606b83e10805 0xea2201c06d0545)) (q (w 0xe041b344f58702 0x13e61c083a489ef 0x13ee111843707e5 0xd4227ec3d10975) (w 0xf4c25d44ff8666 0x3a417982de8a03 0x6cc26884888a07 0xb0425a44898792))) (q (q (w 0xd3c0f382fe89a3 0x112c24942ff86a2 0x14161fb80c88927 0xd4a27ec4fd096d) (w 0x1192283c1e503d6 0xbc40f643e587ca 0x44408d831888cb 0x142e11c82a88a13)) (q (w 0x16a235c47d08d5 0x6c201ac0350072 0x9040df40398822 0x11a4243840e8823) (w 0x7b607d81ec881f 0xf5a286c4790741 0xc1fc850f88fe 0x121c234451181ae))))) (q (q (q (q (w 0x13160b984c488d3 0xf5e1ec83d70005 0xf660b881730945 0xc6a1f4c3e90831) (w 0x8da20cc03d007e 0x144e1a7835103ce 0xef228ac32b0629 0xabc27845178656)) (q (w 0xe4a28cc29f09e3 0x119c22d451b84d2 0xf0c0ae83bc88b7 0x14760a1818888cf) (w 0x94222cc48708b1 0xfa40c3451f84c6 0x148e178834c8a43 0xb42292c26b0785))) (q (q (w 0xc7c1db42e385c6 0x14a612482a88a4f 0x7f2229c47d08a5 0x5641ca447d807e) (w 0x109a295c3a50756 0x109e0db80030a1e 0x143e09f81410a21 0xef2275c4eb01ad)) (q (w 0x92413f452d84d2 0x136614884d88a5f 0x914151826b06c9 0xe9407d83a88a63) (w 0xa0c0f0827e81f7 0xaa410582a28a67 0x6241f780c68417 0xa7a154c19701a6)))) (q (q (q (w 0x32223ec2a308fa 0x6c229ac16509da 0xd821cfc3d3073e 0xc220c2c30d030a) (w 0xbbc1a94537863e 0x14ee19783128a73 0x59229ec1fb0635 0x11402144ed89da)) (q (w 0xf2424984428087 0x12341e4449384ee 0x1214243848c8a7f 0x10bc0db44858792) (w 0xd261a483a4885f 0x124a221c44b0885 0xfa424a444b8116 0x6361e4818d090f))) (q (q (w 0x104a246c1d304f9 0x59424a8413884a 0x7c13f44258792 0x1236246854184fa) (w 0x150e10b820d053d 0xf222a2c08b0189 0xb94168448b8916 0xb7401081d08a8f)) (q (w 0xb822a5c2db0a93 0xe9207bc2db01ee 0xe041de454d85de 0xed22a8c4f10a9f) (w 0x10b40db455386da 0x15560fb829e885b 0xd941b58153072d 0x121e24383c8872f)))))) (q (q (q (q (q (w 0x9ba2abc08b02c9 0xabc1de455980f6 0x121e24381888ab7 0x31a2aec2ef0699) (w 0x134a27dc04f09f6 0xf7400144d387a2 0xf7e1ef800287bb 0x35a001c3db0005)) (q (w 0xfec06b43db87f2 0xfee1fe80d687f3 0x35a1fec3ff01ad 0x10a40db40d78802) (w 0xffe24a83c8836f 0x11321e4c4910791 0x11fc202440188fe 0x102623f8408880b))) (q (q (w 0x6da1fcc48107f1 0x11dc00141b78902 0xfee23b83fa8007 0xf721fec46107f9) (w 0x112421643dd8892 0xf7e20d83de8853 0x10a220dc3cf09bd 0x6c2216c289050e)) (q (w 0xfac20e4449832a 0xd162458344889b 0xd341a981170675 0xf0408d833888c3) (w 0x11fe1c1854c88ef 0x10fa226c44d0369 0x404275448187be 0xd1618f83448923)))) (q (q (q (w 0x125604f82390545 0x137e26b83e70189 0xcf22afc4230361 0xc8c27541138226) (w 0x11dc1de4325864a 0x15861c583bc88ef 0x158e11c81ef053d 0x9fa2b2c2ef0a95)) (q (w 0x5741e145678472 0xf0c0ae83928ad3 0xaec0df456b877a 0x90c2ac456d8572) (w 0x99c2964559870e 0xc9e22e83268a5b 0x72422ec2f105b5 0x15c60e482da8adf))) (q (q (w 0x15ce0f181df0699 0x15d61a881e7069d 0xc4a1cbc2c7072d 0xccc23e4577858e) (w 0x7ec15245798656 0x7dc189457b8152 0xa0a2bfc32d0afb 0x83c02e4581811e)) (q (w 0x81c1008308841f 0xc2605485288403 0x160e17081e305b9 0x16160f281eb09c5) (w 0x161e152807104a1 0x6ba2c4c1970911 0xddc19281770256 0xc961db83b506f2))))) (q (q (q (q (w 0xdde11483230681 0xde60dc82f108c1 0xa922b3c07d0acd 0x944004807103fa) (w 0xac40df41fd88fa 0x85c0894251856a 0x412089c3130636 0xef2205c3fb0816)) (q (w 0xa3c140458b8666 0xbe40df458d8392 0xa3c14581be8b1f 0x15c617a85708517) (w 0x152e16d81e10a95 0xa5e14b8295037d 0xbbc2a6826b0a55 0x99c10884cc84d7))) (q (q (w 0x6ec17c852a8423 0x14ae2c3829e899b 0x142619885090785 0xa8a2c3c1970361) (w 0x65c0d94591814e 0x1656131847c8b27 0xd6a29dc1f70a75 0xf0a2cbc48f08d6)) (q (w 0x166e19885998346 0xde201cc0390769 0x46c1e0437983ca 0x167e159854e8b3b) (w 0x167c12485430515 0xcd41df459f8516 0x6fc199854e8b43 0x15c22d1c24509e2)))) (q (q (q (w 0xcb40df45a5858e 0x4b41fc840c8b4f 0xfe613181be825b 0x10362788561037d) (w 0xed22b0c2510549 0x4ac1f045a986de 0x22c06445ab8252 0x10a4239837a8b5b)) (q (w 0x11ce1c183648853 0xcac2c2852d037d 0x16be07c83528a5b 0x1642081c1030619) (w 0x7ac07b4591849e 0xccc2b545b185b6 0x5ec1d545b3837a 0xdbc1cf45b585ee))) (q (q (w 0x16de1c683a8873f 0x16e61de82110749 0xd320c5c3e90315 0x11f22ddc1bf042e) (w 0xd322dec1bf04be 0x16fe19983bd0746 0xe722e0c2690729 0x1b400545c387ea)) (q (w 0xb1c18d45c5803a 0x28c05283de8b8f 0x5d40cf81b08b93 0x67e11884fe82eb) (w 0xd92090c12105bd 0xb1c27fc26904be 0x17360a783c08b97 0x173e1528071053d))))))) (q (q (q (q (q (q (w 0x6fa2e8c0e905b9 0x172c2a585d383d6 0x4541a845d5858e 0xfd414984a08baf) (w 0x13c415145d982e2 0xd6c20781668bb7 0xe941d5836d02d6 0x14de29b84bc881f)) (q (w 0xa8a2eec209046d 0x51a2efc1bf04ce 0x17861b5836502a6 0x74a2f1c3210765) (w 0x74e141827f03c2 0xdaa2f2c24906d5 0x179e124836502a6 0x9242f3814706d5))) (q (q (w 0x14cc10585de8bcf 0xb041ad420b84fe 0x11a6234835e86b7 0xb822efc14302c5) (w 0xa0200cc0190036 0xbbc16e45e98392 0x4fc0cc81868bd7 0x141e28385a68333)) (q (w 0xd32171c2e30749 0x13841d445a785f2 0x13842e983a68bdb 0xd9403985ed0ba7) (w 0x51a2f7c38106ce 0x17c619783bf029e 0x17c42f684ff0bdd 0xe041b3836500e6)))) (q (q (q (w 0xd9403985d28bdb 0xc6a2e9c4ff06ce 0xaa22f7c315041a 0xaa624e84cb009e) (w 0xa62116c22d09f5 0x2c07682e1039e 0x112c24c449d80e6 0x33415484e9045a)) (q (w 0xa1409e849d0126 0x7c0e0815109c2 0x47c00a805f039e 0xb84152809f0032) (w 0x1cc0a3800b01da 0x86419682fd020e 0x6e410b8213041a 0x1cc2f7814701b6))) (q (q (w 0x174c27083a70afa 0xd9c1b280730bda 0x1cc270401589fe 0x541d4836706ca) (w 0x65c29083fe802b 0x7e109833a8033 0x74202fc34f06a6 0x14941c940938b06)) (q (w 0x5462ce83bc81b7 0xd3a06dc0db0721 0x9340e941d18656 0x8b61c083be83a7) (w 0xefc1e082170671 0xaa627883c2849b 0xd0a17ec0a90549 0x9c04a433985ca))))) (q (q (q (q (w 0xcac2b485168723 0x1276177834e8933 0x2aa265c3350bad 0x13c41e044fb807e) (w 0x148619583be89ff 0x6fa292c38d0779 0x6841e045698466 0x7ac0f0847a8afb)) (q (w 0x174e17b82dc8b3b 0x78e13e81e30919 0x17c1d382690a0d 0xe242be405f8756) (w 0xcb40fb83188713 0xe3e1c781be865b 0x164a283c3870ab5 0xf2c2d4455b879e))) (q (q (w 0x149e1e685268b27 0x5d22acc28d0ab1 0xf3c01c41758796 0x156615c85588073) (w 0x16221bbc3cd06ed 0xf3c00c4589879e 0x1400380aa8033 0x11ec1638548800b)) (q (w 0x16a616082d28a93 0xcf22ebc15d074d 0xb822f8c3150bde 0x36c2d040938126) (w 0x98c1ca40db866a 0x15061248540872b 0x164a2a9c5530751 0xeaa1e5c3cb090a)))) (q (q (q (w 0x50c0b245a18b82 0xf402085288b83 0x1061c083a6807b 0xf22105c2490415) (w 0x22c0b345f3879a 0x86610c833c8beb 0x17de078814b01ad 0x17e6274838d0a01)) (q (w 0xa60f480590051 0x88a02cc1730899 0x16ac23a41e9838a 0x39a0a5c14b06f6) (w 0x2941eb40118022 0x17ee17783a68447 0xc9a074c0e90ba5 0x62c1ff432787f6))) (q (q (w 0xfee24283b28317 0x4921ebc08707ad 0x68c06f45d381fe 0xbcc0e845fd8342) (w 0x17fe03b809083a3 0xeee1dd857509e1 0xdfa300c1830849 0x10141ed425784ae)) (q (w 0x180e050818886ff 0xe92302c3810781 0x76417646078772 0x88a0ecc2d305aa) (w 0xb4e1ed82238146 0xd8216ac08307ad 0xb0c12bc35d04ae 0xf6c1f0840108ea)))))) (q (q (q (q (q (w 0xbb616385ec8587 0x163a1ebc32b06a1 0xcde1a88353066e 0xcdc200c2310ad1) (w 0x5640aa83be866f 0x163e2bf840c8ad3 0x10430281eb0ad9 0x8cc29145ed89ea)) (q (w 0xe8412d837c8a47 0x80c194425b873a 0xbc411983528407 0xca6118840c85e3) (w 0xd3a1bec45703b1 0x13b42a2405f80be 0x5b41ed43a18116 0x99c0f5829889db))) (q (q (w 0xea214cc3a9074e 0xc62304c38d02f2 0xbbc1d5460b83f6 0x183e0bc80de8c1b) (w 0x18460d180470171 0x184e158807b0169 0x8b2179c2f306a5 0x10a230ac3310346)) (q (w 0x50c243442983b6 0x5e41c283a88c2f 0x186e0b984ac8c33 0x18760bd82f7074d) (w 0x4660d381190169 0xa9a30fc17b01bd 0x8ec21342a78472 0x43e08780de8477)))) (q (q (q (w 0x1432106c20d06a1 0x1436172842787d6 0x6f40fb81130a55 0x4e00980288c43) (w 0xce2014c11d0431 0x37406d411d87a2 0x8661ea832481b7 0xd1202cc3d300b1)) (q (w 0x4e419b4325879a 0xcde2bf86208273 0x17c219cc31f0969 0x92414f43458236) (w 0x6760ce860287a7 0x2ca29ec1070a79 0xadc15140b381aa 0x54e0a985cc8c43))) (q (q (w 0xdaa2e6c1550349 0x1232038c06f00e2 0x8f411d448d84ce 0x11f40fc829e8477) (w 0x1896177854a8c47 0x5e00d80170501 0x6e06980cf092d 0x153224bc0d1093d)) (q (w 0x5ac2a9449f870a 0x125e06784968aa7 0x136219cc339096d 0x33c25344d98396) (w 0xbc609b82f08c4f 0x18a603b808d0129 0xb82315c32b0ae9 0x12f2170c1cf01da))))) (q (q (q (q (w 0x98424643398672 0xaa619582a884c3 0x17ec17783350b41 0x5641ca448d893a) (w 0x2d20acc54d0c1a 0xbe41fc4395808a 0x8d21fcc3ab0752 0x28406342358412)) (q (w 0x18b617c83528b43 0x14e2317c38b0a99 0x32a08bc55d022e 0x84c18c43f787ee) (w 0x108c24182188c63 0xf3c0cb83ff07d6 0xab622382ac8433 0xe82119c2330651))) (q (q (w 0x5541e043298286 0xf561ea84b68743 0x37a194c3290971 0x13a4265844782aa) (w 0x13840f583a68c67 0x13dc1b285a300e6 0x28425340738702 0xadc09b84db0652)) (q (w 0xa2c31984b10782 0xe9c199816b01f2 0xb24039834d06a6 0xca6274850107aa) (w 0xd3627885bf0b79 0xa3c0fe83b90651 0x6e40dd81eb0b4e 0x13a41648073069a)))) (q (q (q (w 0x16fa039c3d50a02 0x1cc2c2852d09e2 0x1ce1ea850109d2 0x7ae1c083b903f9) (w 0x99c0df81e10241 0x10407c86330782 0xa2c2a582cd0702 0x14e42ae84e30666)) (q (w 0x1404274807305de 0x14b423e407387aa 0x13a4200823104be 0x486039821107aa) (w 0x4c409a852501bd 0xca61ea850109d2 0xca41a783a30b15 0x79409082370426))) (q (q (w 0x14041ea80730422 0x50c0b4407389d2 0x7960f183a48243 0x13a42fc85690759) (w 0xe841fc432980e6 0x15e40df80df04c6 0xd4417c82fb066a 0x126c09b819f06a6)) (q (w 0xf540398501009e 0xe2c1a4419f89d2 0x126c0cf82330802 0x1cc1ea8501009e) (w 0x1004316419f89d2 0x4dc0cf82af09e2 0xf54274804f0936 0x181c2d3419f8a02)))))))) (q (q (q (q (q (q (q (w 0xacc15781bf05f2 0x13a4280807307aa 0x4c419480de8693 0x14041ea834b026a) (w 0xf5417c834e8653 0xe941dc83290a02 0xabc0df82f90692 0x14041ea80730566)) (q (w 0xe0428f42af89d2 0x12cc2e7829f0a9a 0x10dc11081e903de 0x1cc11385ad07e6) (w 0x13a40cf850107aa 0x7aa110c271055e 0xbbc2ae84e30666 0x8920f5c54d0c5e))) (q (q (w 0x110421b82790ac6 0x16b404583f107e6 0xd26195858e8653 0x7ac25981c50651) (w 0xf5403982710442 0x13a4157819f0a02 0x7040f7822483d7 0x1f404f8281054a)) (q (w 0x135421b80c9018e 0x37a110c46f08da 0x1cc274815101f6 0x13a41e083a902aa) (w 0x159c1af427180e6 0x8840b581430a6a 0x12e41b68073033e 0x7ac25882710702)))) (q (q (q (w 0xa0628084e9055e 0xd2411c835b0969 0xbe40f184b30596 0x8841ea83ab0c1a) (w 0x12e41b68073033e 0x7ac25882710702 0xa0428084e9055e 0x78e19a8598833f)) (q (w 0x17fa068c0d10941 0x3f404e809b003a 0x4ec0bd8025088a 0x17e42be401d85f6) (w 0x78c068801d01be 0x67c06684db0c4e 0x13a428083d500e6 0x91c1374073855e))) (q (q (w 0x129a07ec15b0016 0x9e20adc0730892 0x11a429f417b8886 0x7ae2af83fe833f) (w 0x88602b802300c1 0x18e024823100c5 0xf220aac1550bad 0xf341fd423188b6)) (q (w 0xa5c14c4247863e 0xe34126427189ea 0x57c0ec424d81ba 0xa0624283b683b3) (w 0xa661158229085d 0xa02157c1c50925 0x13ec1514281832e 0x33c2244329853e))))) (q (q (q (q (w 0xd2e039853e8693 0xc9a118c2310619 0xcd417f4327840e 0x50c0c642ff81b2) (w 0x9e4129823e831b 0x9741bd427784ee 0x120c0cb82810766 0xb4c063434d87d6)) (q (w 0x21c0b6816f0326 0x1414226848909aa 0xf6a169c07307fe 0x30c16a81890322) (w 0x109411184ec86a7 0xfa4287835309be 0xc9a1a9c07307fe 0x14c1a9410d821a))) (q (q (w 0x64c0b7832780a2 0x10740d981b505a6 0x8320d9c07307d6 0x82410741b58412) (w 0x83e0348402841b 0x1362169c0d50721 0x1344259435b8372 0xe46104863086f7)) (q (w 0x5f20f3c1e70469 0xe0c23f85fb052a 0x5f606c80dd0272 0x6c2037c06f0015) (w 0x8d603983ed083a 0x160a14ac2b30b65 0xe2c27f40ed81da 0x9042ed43a18376)))) (q (q (q (w 0x9141b443a38376 0x18843134387870e 0xe9e1c08364874b 0xcda1d6c3cf0b0d) (w 0x6ec13043378a76 0x7606a801c84c3 0x143207ec15d01f9 0x37424643b787a2)) (q (w 0xa061e782808773 0x7a1e6c2930a81 0x7e24e853902fa 0x5f61e082170459) (w 0x178a10bc36304f9 0x46405b419b8336 0x33405c86268233 0x12ec26785c2845b))) (q (q (w 0x153a1b1c4fd096e 0xeb208dc6050236 0xa4431443cf82e6 0x1d6046807487a3) (w 0x16ea139c1c504e5 0xc22133c2670422 0x42c205430983f6 0xf560c48187005e)) (q (w 0x9aa1f6c2070855 0x2521f8c2ef04ce 0x3ea0abc09b02ae 0xfce06f80fb8702) (w 0x9da0e8c13503a1 0x1c0e941c7838e 0x74e1aa84cc800f 0xfe624e82130a71)))))) (q (q (q (q (q (w 0x181427a80fb088d 0xfee163807081f7 0x892201c2950a59 0x46c07d440b8872) (w 0x9c61c0827081f7 0x10be2e5859d037d 0x25221bc48b068d 0xdec29b444784be)) (q (w 0x5f2224c4b7096a 0x994223417d8702 0xd161a28314888f 0x6fc0ef82170add) (w 0x13e40df85a508c2 0xfe4145847f0a9a 0x16bc1d5421785de 0x11d41a642fb85f6))) (q (q (w 0x642d58359069b 0x116c18f81990616 0x91c1ff83e90be6 0x16ac1a64461832e) (w 0xd642148342869b 0x664185801908c2 0xfa42f9845b07ca 0x65c123825d07fe)) (q (w 0x66618f8281040a 0x8140cc81db0921 0x106c192834302de 0xffc21185f307ca) (w 0xa040cb824704ba 0x1341114199863e 0x1682026c0c9018a 0x145a062c19d07de)))) (q (q (q (w 0x18ac154419d8776 0x137c30081ea840b 0x10fc13b42a980e6 0xa940f78184863f) (w 0x61631082b70472 0xd0e1ce81ad068d 0xd660cb85530759 0xeee163857f0ba9)) (q (w 0xa020bec17d0971 0x179425c43e5863a 0x63424a819e87df 0xdac25c44298286) (w 0x116e27284b886d7 0x12e2230c28b0b6d 0x127c06f4007800e 0x6b42134117822e))) (q (q (w 0x118c174822b068e 0x71a115c07307d6 0x1cc21b40018002 0x50c0b683d4838f) (w 0x15402142e981e6 0x15612484b88087 0x12e2124c3850971 0xd9425c436786ce)) (q (w 0xda61b484b886cb 0xe4a163c2c70971 0xd54166438586aa 0x6be03981ae859b) (w 0xe6a1c0c3810971 0x1cc1ce439380e6 0x90e12184b88737 0x12e2122c2450971))))) (q (q (q (q (w 0x1cc1a0424f849e 0xe7603983b28683 0x12e21d9c0730769 0x1cc0d843838706) (w 0xd1e03983468363 0x12e21dac0730a09 0xd5416544278a52 0x10de1aa851a8597)) (q (w 0x1092234c5310971 0x153c25c442580e6 0x112e039844a88db 0x15aa1cbc3970971) (w 0x11ec25c446f86aa 0xfae03983ea88f7 0xffa23fc5590971 0x1cc24743ff80e6))) (q (q (w 0x122e03984d6890b 0x12e21e4c0730791 0x1cc26f448d8a0e 0x9ae1aa826a891f) (w 0x7f2248c5770971 0x167c25c41fd86aa 0x12561aa852a8927 0x12e224ec5910971)) (q (w 0x5425c449f8bce 0x13362ea84b8802b 0x12e2268c0730b2d 0x152425c44d789ee) (w 0x36e1aa80da89b3 0x12e2020c0410971 0xf425c44df8bc2 0x13862a884b8807b)))) (q (q (q (w 0x12e2243c073090d 0x1cc244420b8416 0x139627a84b88913 0x12e2274c5ed0971) (w 0x1cc12d42ed85da 0x13d62e384b884b7 0x185a0c5c0730315 0xd5419b44f780e6)) (q (w 0xa561aa8294866f 0x12e2038c0710971 0x185425c43d387a6 0x5661aa815889f7) (w 0x11321dcc3550771 0xe9c25c444d80e6 0x13e627c84b8874f 0x6321a4c0730691))) (q (q (w 0x1cc157418d80e6 0x8c60398230855f 0x12e21fbc07307ed 0xf3425c401f803e) (w 0x67e039819e879b 0x66a1c3c3870971 0x11cc25c419b80e6 0x46e08d84b888e7)) (q (w 0x12e21f9c3f30971 0x1cc0f543898712 0xc2618484b883d7 0xfc2138c2710971) (w 0xfec25c43f186aa 0x10be21784b887f7 0x12e20ccc0730331 0x14bc25c40fb81f6))))))) (q (q (q (q (q (q (w 0x85e10b84b889fb 0x100a1a6c0730699 0x1cc1a1435586aa 0xd6603983588687) (w 0x10a21ddc3bb0971 0x45c25c407380e6 0x100e30c84b8822f 0x37a214c17103d5)) (q (w 0xe3a097c133025e 0x4ce1e183c10666 0x1092199c2e50b51 0x14c065438f8286) (w 0x73c07582de8973 0x7dc159849481d7 0xfb41ce41bd837a 0x69a1f6c36f0b26))) (q (q (w 0x8e41b241a7822a 0x140609b862c86cb 0x15d2282c1f707a5 0x141e27883350262) (w 0x151217fc11505fd 0x78c00d82a5013e 0x10042ee83d30962 0xf0c08a85750996)) (q (w 0x135419a848d0a0e 0x27c153401b87fe 0x8240a184f706be 0x1214235836d0996) (w 0xf0c0c782f9081a 0x141c0a8801b066a 0x141c1e18115069e 0xbfc06d4209866a)))) (q (q (q (w 0x11ba153c01b0412 0xa5427881510b2a 0x36c08a83350aea 0x8d20a8c01b0412) (w 0x12c42d6809907b2 0x12c009800509de 0x189c09285db04fa 0x63c06c80dd02fe)) (q (w 0xb5c1aa84cb0346 0xd3c088831505b2 0xa540df826304da 0xa9c19a819d0aea) (w 0x82406d811502a2 0x15cc22e40138036 0x115c0ec82568037 0x5bc1fe83e108e2))) (q (q (w 0xfd40ad409982da 0xe6c21081b081b3 0x440b140db82e6 0xadc313401182ca) (w 0x44615b849681bb 0xfbc038806b0415 0x6c0df406b893e 0xb1c2bf832b091a)) (q (w 0x1c615f82e28037 0x13841c0858509cd 0x70c16841258656 0x5cc0d8415183b6) (w 0xffc21181ae82b7 0x159431281d282c7 0x149c279834a82cb 0xdc01f80b482ff))))) (q (q (q (q (w 0xfe0bd848a806f 0x189a05ac0d50729 0x8fa01bc0cd006e 0xfc12980650902) (w 0xac02981c5055e 0x9c2032c3b5091e 0x9740a5417b8566 0x91c0bf81eb0912)) (q (w 0x9d411c845a8297 0x122c2128443027a 0xba42ad40818102 0xf220bfc197075a) (w 0x91423941a388aa 0x6c60ca8602835f 0xf120e1c40106a1 0x2aa0e9c2690572))) (q (q (w 0x17a2055c2a50b9e 0xa0a0ecc1bf085e 0x9fa0edc1cf00aa 0x76621781d90486) (w 0xf4105806f07dd 0xb1c0ed81d90bde 0xb440eb839280df 0xbdc07541d785ce)) (q (w 0x1a6034800681d7 0x5a42fb80e507b9 0x9fa0ecc08b0aae 0x98415e41db811a) (w 0x68e0d185a88413 0x134c139836d06c9 0x40e0f98102846b 0x6260c3802f0311)))) (q (q (q (w 0x8fe2438161091d 0x2ce09780790165 0x8ba121c2c709bd 0x122a0dbc1b70876) (w 0x182a12ec1c50816 0xee402f4107820e 0x10540ad405f85de 0x15b409942618a3a)) (q (w 0x8c0ab41338342 0x50c0cf4157811e 0x9a60fc8560833f 0x16a136c2510a09) (w 0x172030c061042a 0x334148804900ae 0x34426d80230c4e 0x37c0e581ec80af))) (q (q (w 0x11e0248047037e 0x1ec023801700b9 0x15c0ab80950136 0x189c26d808f0046) (w 0x342023c0cd01a2 0x12d2024c4db0046 0xf0c25e83250722 0x43c0938213044e)) (q (w 0x26c07c80df022a 0xd6c0df806102ae 0x1ec20084b7002e 0x344024808f012a) (w 0x33426d80470c4e 0x1ec1ad81bf056a 0x124066808f012a 0xa7a00bc62701a2)))))) (q (q (q (q (q (w 0xa34180821104f6 0x12602380d1002e 0x71a02bc58101a1 0x18617283b7035a) (w 0xa4c25d8285044e 0x5c1468401096e 0x23e02384db01a2 0xdbc26882bf0b61)) (q (w 0x12f404784b307a6 0x12402b8239077a 0xc0414984bb0422 0xa3420082910426) (w 0x11c26d80d1002e 0x5741c283d28093 0xc0414982110092 0x11c0688017051a))) (q (q (w 0x15c11c819e8093 0xdbc03084b3039e 0xf4c21b83c7097a 0x12dc02480bb00f2) (w 0x100418082150426 0xa4c14682910976 0x136c00b82850422 0x11c11380d10c4e)) (q (w 0x29c1504017819a 0xbf400540478496 0x1263138017008e 0xd40c3818f0165) (w 0xffc1f4804301fe 0x2c02280cd0286 0x3440138627002e 0x124213825109b6)))) (q (q (q (w 0x189c00b800b0152 0x94414882d2806b 0xad401a808d00ee 0x136c31380d10092) (w 0x29c1d284bc806b 0x16a021c6270496 0x1ec0df8027025e 0xdc01d81f900f2)) (q (w 0x12f400582b7008a 0x34400b80cd0086 0xde01a84db0c4e 0x2d405c8079034d) (w 0xa6c13e4043808a 0x17402d81df0086 0x184c14881bf004e 0x334022803b03f2))) (q (q (w 0xebc26d862701a2 0x94401383d08077 0x53c08c4043856a 0x92c03a8043016e) (w 0x33401d800b00ee 0x136c31380d1002e 0x29c005403b875e 0xd401b803b0152)) (q (w 0x6fa00bc0170c4e 0x65c1e540358a66 0x1e0468006806f 0x7d201dc32f08d9) (w 0x1722001c0030862 0xbd4278404380a6 0x10a2022c0fb09f2 0xadc2534049832e))))) (q (q (q (q (w 0x17615784b280af 0x18607383dd080d 0x170403ac1a905d1 0x1e6045812080ef) (w 0x105c04580770365 0x1de1ff84130696 0x105c1f5841d02fd 0x65c0a5407b8696)) (q (w 0x23625b84bd096a 0x662047c1370385 0xdfc0084095869a 0xb141ef84508023) (w 0x2ce1e784bc814f 0x12c205ac19704c1 0x1be03e808b00de 0x25c011806d0121))) (q (q (w 0xe2406f406d813a 0x4d4179409183c6 0x27616a83da812f 0x50c27b81ab0849) (w 0x67413185da816f 0xa54102862b037e 0x49c1fa844c8173 0xa5419585130177)) (q (w 0x13616a804c81f3 0x9640ee84f307d9 0xe406d80fb883e 0x50c1e780c5073e) (w 0xfd4027819706de 0x3e425d849b097a 0x4c0e880de809f 0xcac29184f10932)))) (q (q (q (w 0xe405080fa818b 0x2d41e7839f01b6 0x12f41fa819706de 0xe602780c50976) (w 0x64c0c8812b0021 0xfd40a1815b0366 0xfac1ff841d0826 0xe4027c4b70976)) (q (w 0x4ac1934039859e 0x2d60d983b50252 0x3160cb83f503d5 0xe400d80f9897a) (w 0x12dc03780b48037 0x6e01c801b01f7 0x11a412283fb0485 0x5cc1544039858e))) (q (q (w 0xfd4045838e822b 0x6c08cc0170962 0x4be01184468243 0x12f414d83e50921) (w 0xaac15882b7072e 0x734232414b8c4e 0x15fc01c81bf0802 0x55e01182c70776)) (q (w 0xfc0e080ed01ed 0x55c04582430472 0x52c2bd849d0016 0x136c31380d10962) (w 0x484163801b002e 0xfac20e80d88037 0x2ce05984ba81db 0x3de07682b701f1))))))))) (q (q (q (q (q (q (q (q (w 0x189c15b80370979 0xde15580f70976 0x2a415182690821 0x50c0d840f78016) (w 0x104423e40f9895a 0x2cc166856f052a 0x6c1f5841d006e 0x8dc06a806c8243)) (q (w 0xf6406f812705e6 0x63c0f5848902d6 0x97c13181330782 0x11f40fe81bb04ca) (w 0x484059829503c6 0x6c1f5841d01da 0x3bc0084037806e 0x462ef81930322))) (q (q (w 0x4641678037009d 0x13e0808186806f 0x2840ca823f0691 0x242036c3eb083a) (w 0x2a048c2b70a06 0x15415b849d0c46 0x2cc0e780908167 0x2ce04380c88123)) (q (w 0x12c2064c08b0229 0x24425e40d58416 0x22c25381970962 0xfd4154806d03d6) (w 0x40a048c0370036 0x35c03583dd057e 0x20c25884590322 0x7ac094812b010e)))) (q (q (q (w 0x6cc05a80c90696 0x24425a83f5096e 0x24625d80370036 0xe24200809701bd) (w 0x189c06e83870026 0xafc1b3409789b6 0x66c190836d0616 0x106c077812d0202)) (q (w 0x34c19f8097097a 0x11641f58483083a 0x109409f813d0696 0x12141f185f50116) (w 0x96a04bc0170962 0xf7c287847505d6 0x60c1fb84b900a2 0xf9c1f584790326))) (q (q (w 0x109409f81410916 0x101400080e68193 0x4ac2d583db087e 0x122c22181630252) (w 0x40cb80c88003 0x4fc2fa8097096e 0xfd4242842507c6 0x5c25884b50116)) (q (w 0xdc00d82cf0122 0x10c24740018976 0x27c0c54037876a 0x1407e81a48087) (w 0x8142898401053a 0xd5419583d70172 0x41c009853b0176 0x4165832b0626))))) (q (q (q (q (w 0x145c1b68072800b 0x145407f8005056e 0x1442002c0010596 0x38c07281030106) (w 0xb0415481910326 0x12ac30d815b09ba 0xfac20e80f90952 0xffc1f4848507c6)) (q (w 0x1302039c06d0286 0x7ac0ad84c50582 0xd7c1b683c1031e 0x107423e823906c2) (w 0x20e242846b07d6 0x50c04182b700e5 0x141a58459052a 0x61425340058002))) (q (q (w 0x31a039c09f0142 0xf6c16a822300a2 0x4ac04381eb0322 0x6cc05a80750252) (w 0xfa424583e70992 0x97203ac30307fe 0x8e40f7803f0186 0x129c15b8621054a)) (q (w 0x20e0e2809f0142 0x16ac18e82990681 0xdcc1b8818f078a 0x1640ad82b706da) (w 0x12cc17280d906c6 0x107400284b700ea 0x41f5847908c6 0xc3409385d280b3)))) (q (q (q (w 0x118c10d821d068e 0x31c070804b07d6 0x1cc2a38333099e 0x12d425d84b3096e) (w 0x114c235845906f6 0x122c242834b07ce 0x16000800500b2 0xecc1ce81770219)) (q (w 0x65c1d6858902ea 0x120c25d84bd06de 0xc0c00283eb083a 0x65c06d4059867e) (w 0x12dc25e836f05ca 0x402c84bb0966 0xc841854059800a 0x95427540738202))) (q (q (w 0x75c0cd80f30402 0x11640f583cb02ea 0x107423c848308a6 0xd2c0cb858909a2) (w 0x12f41b783eb090a 0xdec25a84bb0966 0x16000800500b2 0x60418582030461)) (q (w 0xf8422f847504ae 0x121423581910326 0x3d407781a280b3 0xb040f5844d00b2) (w 0x3401683dc80eb 0x60424780c70462 0x11d412b81450306 0x6440c983e101ae)))))) (q (q (q (q (q (w 0x1214235848b07ce 0xb60458064801b 0xaa2043c621094d 0x12c41fa80918116) (w 0x27c002808700aa 0x352043c4bd0142 0xd4a04bc07d0116 0x6cc028812b0252)) (q (w 0xd40fb82c88143 0x11fc02a806b07a6 0x12b425884a3056e 0x1f4036808b00fe) (w 0x2ee2a284b08173 0x7dc18781d30069 0x13c428c818f0652 0x14cc034815b0592))) (q (q (w 0x154035820b09fa 0x107400280b90176 0x122c1f3807d07d6 0xd60438001091e) (w 0x14cc164826d0521 0x129402a806b09fa 0x22c03f84af0962 0x123c03e803500da)) (q (w 0x1604380050002 0x8940ff80310005 0x314002400383d2 0xca41968208800b) (w 0x154004803d0612 0xec40d6811c8013 0x8aa018c4d3076e 0xd600b84b10512)))) (q (q (q (w 0x86421582590061 0x11e4231803506ee 0x12c2018c2e507d6 0x6da01ec0170106) (w 0x974144828703fe 0x12c401882af03d2 0x12f42458439002e 0x34c05e80bf007a)) (q (w 0x1a625d84b3019e 0x812041c1190009 0x16c23e83a50162 0x32c13c804b0472) (w 0x110c1f380170962 0x4ec04580cd00c6 0x20c1c480df004a 0x189c068848b03c6))) (q (q (w 0x33c02b806909b6 0x12c400084b3038a 0xd0a012c005002e 0x14411d83570452) (w 0x12c406584b904f2 0xfac23c8463002e 0xd4245844307ce 0xa7c097800a806b)) (q (w 0x9740f784950b9e 0x15ec01a807d0182 0x189c06880cd06f6 0xb94067805709b6) (w 0x71424284530a8e 0xd600b84b10966 0x11f422783030589 0x8c114820d085a))))) (q (q (q (q (w 0x2a40f7800b043e 0x12c11c83a5053e 0x33406582af04f2 0x122c221843907ce) (w 0x114c2a384db01a2 0x5c25881c5090a 0xb12011c627093a 0xa6422783df03e6)) (q (w 0x8a411a8287085a 0x22404281e904ba 0xafc01a80230182 0x71401284b70a8e) (w 0x10e41f584790962 0x1214229848b0886 0x1a425d84b3002e 0x1406780570002))) (q (q (w 0xa2411d4023897a 0xabc25c827900a2 0x12d2012c1c50196 0x9740f78305062e) (w 0x81c18e80250182 0xb2c1b783cb073a 0xfac24180170962 0x12cc245844307ce)) (q (w 0xf7c18f402581fe 0x12e413c805100ce 0xd622183e70196 0x7d4117830702a1) (w 0xcc1ef8433087a 0x2140f4825d03fe 0x9401a80c10112 0x5c25881c50062)))) (q (q (q (w 0x122c21c80cf01a6 0x121c259848508a6 0x1a401181970316 0x1600080050976) (w 0x10fc21a844104ed 0x2fc05185c90006 0x5c25881c5017a 0x8e17d81168007)) (q (w 0x2ca012c38b037d 0xa3c135403180a6 0x7dc145403387e2 0xcc15182a502b2) (w 0x49c0b5805e806b 0xa92025c55b075a 0x124c02240518226 0x14e0548268808b))) (q (q (w 0x1541c0849303c9 0xcac11983d680ab 0x17e03d84c680b7 0x1f40708239081d) (w 0x7242c682df04fa 0x2bc2e6406385ea 0x90413783310752 0x10341c583a10746)) (q (w 0x15c4033c4f1037e 0x3ac06f40698a76 0xa2c034407d8016 0x172406340698a76) (w 0x122c1f380310142 0x11dc2a183bc8107 0xd741b0836d0472 0x21e1e6800a810b))))))) (q (q (q (q (q (q (w 0x4dc17884d9003d 0x3c4030401f85de 0x50c2e080a302d2 0x6fa007c02b001e) (w 0x171404d402b83aa 0x59c09e816b06d6 0x160c01380e102d2 0x7ec0fb84cd037e)) (q (w 0x93c0a34027858e 0x76a030c3a709ae 0x83c13f40898496 0x5c258409b8496) (w 0xbd401283a88143 0x13ec20183f2804b 0x2c1ad84a08147 0x19c05a809b00fe))) (q (q (w 0x14f425b80570516 0x14165806d0a76 0x1fc03b84b080ff 0x5ac15440778606) (w 0x22c02e828509ca 0x1403b80550962 0x22c01e80b680ab 0xf602a84b30142)) (q (w 0x28c14b82bb0075 0x1540688627007a 0x204250403b800a 0x104142829702d6) (w 0x12f201ec0a109f2 0x1de181805580f6 0xaac116407f8076 0xd1418e80290502)))) (q (q (q (w 0x13dc07f809f062a 0x50c25e81970032 0xa603f82cb0076 0xc401b80a706f9) (w 0x8fc05280b5097e 0x57c242845309aa 0x5b41ea814102c2 0x162407983ff07d2)) (q (w 0x65c1f5841d075a 0xec1cc8303097a 0x52018c029000a 0x1554015403780e2) (w 0xecc19182ab0856 0xae1b68383073a 0x121c0b480e50005 0x94c0158369027a))) (q (q (w 0x22c225803f0472 0x120c1818197096e 0x12f41ff841307d6 0x12cc0e28627015a) (w 0xc4014803b0142 0xe342904003800a 0x61c09a810f031e 0x145420680ff0c56)) (q (w 0xfa402a857f0656 0x50c165830307fe 0x972014c003000a 0x3fc18d81ef017e) (w 0x12f40cb801909ee 0x136c0a1813700b6 0x1401480a10966 0x21a014c2cb0006))))) (q (q (q (q (w 0x1e0928009000e 0x192004c02d0985 0x1c1ea84b102c2 0xeb4250816f02da) (w 0x12f40d98049032e 0xa418181250966 0xfa41f5841d0006 0x37a003c00507fe)) (q (w 0x100c00e83830272 0x114c2258285006e 0x136c06881c5090a 0x1c05086270966) (w 0xe00280030052 0x104c0f580110899 0xa003c14307fe 0xa5c30440118036))) (q (q (w 0xa2c03180668037 0x1f200ec0030022 0x119c05580470a12 0xcbc15981f7020e) (w 0xafc0088003003a 0xa615d857c803b 0x9614b80250755 0x68400d832f077d)) (q (w 0x22c05a402b871a 0x44034802d8962 0x7401640318006 0x16e200ec4b70062) (w 0x74427180df071a 0x7417780130656 0x187a00ec0030022 0x6f406e80250b36)))) (q (q (q (w 0x344313802b002e 0x7600e80030022 0x6c24b81110af9 0x6e1c68029071a) (w 0x64c003816f0585 0xc0c0a1818700f6 0xfa41cc8003059e 0x44242846b07fe)) (q (w 0x3441108092804b 0x94066801709b6 0x37c16e814903ce 0xc4c0748123023e) (w 0x442f8833d01fe 0x2a012c003003a 0xa2c01a809b0832 0xb6c0b280210066))) (q (q (w 0x4401282ef0bd6 0x2a010c003003a 0x44c2e7841905c2 0x15fc0fb833700a2) (w 0x8600e80030042 0x6341b0809f0a15 0x96242846b0286 0x92014c01d00ed)) (q (w 0x9615f80ff0622 0xdb42da860f0751 0x50c068835d052e 0xc01082bf0052) (w 0xae008848508d6 0x7dc01080250631 0x50c1b040258056 0x150c11c848508d6)))))) (q (q (q (q (q (w 0xac01082bf004a 0x18342da860e8043 0x10740254025852e 0x3c4276402b87d6) (w 0x41420480790aae 0x104c0a180a10606 0x641ff8487005e 0x740a184bd032e)) (q (w 0x7601480210212 0x10a010c00301f6 0x9c27a805101fe 0x33416382ed0072) (w 0x104c001801d002e 0x65c008802107fe 0x136c06884bd00de 0xc008801d05da))) (q (q (w 0x77c01140218042 0x15fc1c1842f037e 0x84177801508f6 0xc008801d058e) (w 0x15c1bd80848007 0x50c242846b00da 0x95415640118006 0xa04041836103e2)) (q (w 0x12f425b837b0892 0xd2c22c806d0672 0xc242846b0286 0xc008805f0022) (w 0x76405280b68023 0x2841ff84130116 0x116403980158286 0xd8411e835d0696)))) (q (q (q (w 0x50c242846b0582 0x374042401d8142 0xb040a1801d097a 0x11ac00884b50966) (w 0x1512008c003090a 0x1e404585ad001e 0x129c04480f6801f 0x1b427885d90942)) (q (w 0x1c2b882e102e2 0x400182cd059e 0x3c258401d8022 0xffc20984d5003a) (w 0x42007c011059e 0x27c30840018002 0x33404580df016e 0x136c06e801b0142))) (q (q (w 0xb3400080e90c4e 0x3e001800f0022 0x2d409481890139 0x12dc25e8199032e) (w 0x5cc0a183ff07d2 0xc02f816f02da 0x441678007001e 0x6640d685568023)) (q (w 0x104c050824706ea 0x50c25e819707fe 0x12d40008399096e 0x6008800f0006) (w 0x135c030814f0499 0xf2007c0010006 0x462b682bb05ea 0x3c16480450059))))) (q (q (q (q (w 0x12dc00280010006 0x762fe84e88037 0x5e406f80110235 0x189c068861d003a) (w 0xb2400083810036 0x3e0018005001e 0x2603580090961 0xc00780010119)) (q (w 0x155a008c0050732 0x12f404a816d027e 0xffc20984b70672 0x141cc80a1096a) (w 0x440018001001e 0x5f423082708003 0x1840a6814f02a6 0x1d425a400f89ae))) (q (q (w 0x461a58459000e 0x26200dc0030969 0xb04006801d809e 0x50c22983ff07d2) (w 0x12cc0b7848508d6 0xcfc00180110036 0x140008399075e 0xb0402c801c801b)) (q (w 0x116422983ff07d2 0x121423581430696 0x34007401b82de 0x3600280030592) (w 0xe342ef816b0bf5 0x3a416e80df01c2 0x3e1778013059a 0x11342588127042d)))) (q (q (q (w 0x1040b5801d8122 0xc00682ef001e 0x1400083ff0826 0x15340f084fe801b) (w 0x174406f838d02aa 0x4c00182cd05b6 0x3e000800505de 0x2841ff84130aad)) (q (w 0x12ca010c143001a 0x419f80210036 0x12d40028399075e 0x5ec0a940218006) (w 0x8426b8061029a 0x5c00280030592 0x3e0078021801a 0x8e0dc82670b15))) (q (q (w 0x13e4011802501a1 0x84177800f0702 0x40098005001a 0x10741d68010801b) (w 0x6c261400f87d6 0xf6c026812c8023 0x162400c81890216 0x5b40b78011032e)) (q (w 0x135419f805f001e 0x50c1cc83ff07d2 0x14001800d0002 0xd8411e8014801f) (w 0x12cc160807306ba 0x3c25a80a1097a 0xd2c22c848508d6 0x3e0a18003001a)))))))) (q (q (q (w 0xc164800d0011 0x6d40df4009801e 0xeac15582f9054a 0x12c402e828506b2) (w 0xb240358469012e 0x49c00780010906 0x8fc04f816b0b12 0xfac20e83ad032e)) (q (w 0x2600280090006 0x150c029824f0015 0x4e428082210676 0x3340d78401011e) (w 0x136c09b80d10c4e 0x3400780010592 0x2600280090006 0x592005c01f09b5))) (q (q (w 0x5ac0b884a5088a 0xb3c006802b000e 0x400182cd05de 0x592003c0050012) (w 0xc1668007002e 0x40028009001a 0x2400e8000800f 0x37a007c007000a)) (q (w 0x6fc1fc8131026a 0x17ec1bc83830492 0xc007816b0c1a 0x240008005001a) (w 0x5c0054003800e 0x2400680070006 0x50002 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2332797 : (runProg 5 (evenMask 217) (s2332797,get4 s2332797 0) p2332797).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  intro h23 h48 h55 h59 h61 h79 h95 h97 h103 h109 h112
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u15 := (R (R (R Z3972 u48 48) u79 79) u112 112)
  have u17 := (R (R Z3999 u48 48) u112 112)
  have u81 := (R (R Z4000 u48 48) u112 112)
  have u87 := (R (R (R Z4025 u23 23) u48 48) u112 112)
  have u33 := (R (R Z4085 u48 48) u112 112)
  have u39 := (R (R (R Z4105 u48 48) u103 103) u112 112)
  have u50 := (R (R Z4133 u48 48) u112 112)
  have u114 := (R (R Z4134 u48 48) u112 112)
  have u96 := (R u127 (R u95 (R u87 Z1588 87) 95) 127)
  have u93 := (R u127 (R u95 (R u87 Z1594 87) 95) 127)
  have u91 := (R u127 (R u95 (R u87 Z1597 87) 95) 127)
  have u47 := (R u63 (R u39 (R u15 Z2402 15) 39) 63)
  have u27 := (R (R (R Z4041 u48 48) u91 91) u112 112)
  have u29 := (R (R (R Z4056 u48 48) u93 93) u112 112)
  have u32 := (R (R (R Z4070 u48 48) u96 96) u112 112)
  have good : Claims4 f s2332797 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R u34 Z1910 34),Z3495,(R u1 Z9 1)⟩,⟨(R u27 Z522 27),(R (R Z2221 u111 111) u123 123),Z3868,(R u27 Z522 27)⟩,⟨(R u29 Z1032 29),(R Z2699 u114 114),(R u29 Z1032 29),(R u29 Z1032 29)⟩,⟨(R u29 Z1452 29),Z2992,(R u29 Z1452 29),(R u29 Z1452 29)⟩⟩,⟨⟨(R u65 Z130 65),(R (R (R u39 Z1982 39) u47 47) u55 55),Z3616,(R u65 Z130 65)⟩,⟨(R u29 (R u15 Z621 15) 29),(R (R u109 Z2324 109) u111 111),(R (R Z3931 u48 48) u112 112),(R u29 (R u15 Z621 15) 29)⟩,⟨(R u95 (R u87 Z1160 87) 95),Z2762,(R u95 (R u87 Z1160 87) 95),(R u95 (R u87 Z1160 87) 95)⟩,⟨Z1545,(R Z3096 u59 59),Z1545,Z1545⟩⟩,⟨⟨(R u65 Z239 65),(R u109 Z2091 109),Z3719,(R u65 Z239 65)⟩,⟨(R u15 Z729 15),Z2499,Z4156,(R u15 Z729 15)⟩,⟨(R u29 (R u27 Z1247 27) 29),(R Z2880 u55 55),(R u29 (R u27 Z1247 27) 29),(R u29 (R u27 Z1247 27) 29)⟩,⟨Z1746,(R (R Z3226 u125 125) u128 128),Z1746,Z1746⟩⟩,⟨⟨Z404,(R u98 Z2148 98),Z3823,Z404⟩,⟨Z917,(R (R Z2646 u119 119) u123 123),Z917,Z917⟩,⟨(R u27 Z1344 27),(R (R Z2938 u59 59) u61 61),(R u27 Z1344 27),(R u27 Z1344 27)⟩,⟨(R u98 Z1827 98),Z3328,(R u98 Z1827 98),(R u98 Z1827 98)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u98 Z1932 98),Z3517,(R u65 Z28 65)⟩,⟨(R u15 Z530 15),Z2231,Z3880,(R u15 Z530 15)⟩,⟨Z1076,(R (R Z2721 u55 55) u61 61),Z1076,Z1076⟩,⟨(R (R (R u29 Z1470 29) u31 31) u61 61),Z2998,(R (R (R u29 Z1470 29) u31 31) u61 61),(R (R (R u29 Z1470 29) u31 31) u61 61)⟩⟩,⟨⟨(R Z190 u66 66),(R u39 Z2014 39),Z3633,(R Z190 u66 66)⟩,⟨(R u109 Z653 109),(R (R (R u109 Z2328 109) u111 111) u125 125),Z3955,(R u109 Z653 109)⟩,⟨(R u32 Z1197 32),(R Z2779 u50 50),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R u32 Z1617 32),(R (R Z3120 u123 123) u128 128),(R u32 Z1617 32),(R u32 Z1617 32)⟩⟩,⟨⟨Z288,(R u109 Z2102 109),Z3756,Z288⟩,⟨(R (R (R u15 Z749 15) u31 31) u47 47),(R (R (R Z2537 u81 81) u97 97) u114 114),Z4163,(R (R (R u15 Z749 15) u31 31) u47 47)⟩,⟨Z1288,Z2897,Z1288,Z1288⟩,⟨Z1780,(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63),Z1780,Z1780⟩⟩,⟨⟨(R u65 Z443 65),(R u98 Z2157 98),Z3835,(R u65 Z443 65)⟩,⟨(R u87 Z950 87),Z2664,(R u87 Z950 87),(R u87 Z950 87)⟩,⟨(R (R (R u27 Z1367 27) u31 31) u59 59),(R (R Z2961 u123 123) u125 125),(R (R (R u27 Z1367 27) u31 31) u59 59),(R (R (R u27 Z1367 27) u31 31) u59 59)⟩,⟨(R u98 Z1838 98),Z3339,(R u98 Z1838 98),(R u98 Z1838 98)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u98 Z1942 98),Z3575,(R u1 Z102 1)⟩,⟨(R (R Z564 u79 79) u91 91),Z2258,Z3884,(R (R Z564 u79 79) u91 91)⟩,⟨(R u82 Z1107 82),Z2745,(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨(R u32 (R u29 Z1501 29) 32),(R Z3013 u114 114),(R u32 (R u29 Z1501 29) 32),(R u32 (R u29 Z1501 29) 32)⟩⟩,⟨⟨(R u1 Z212 1),Z2053,Z3665,(R u1 Z212 1)⟩,⟨Z705,(R u109 Z2362 109),(R (R Z4115 u48 48) u112 112),Z705⟩,⟨(R u87 Z1212 87),Z2788,(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨(R u32 (R Z1629 u31 31) 32),Z3194,(R u32 (R Z1629 u31 31) 32),(R u32 (R Z1629 u31 31) 32)⟩⟩,⟨⟨(R u39 (R u15 Z315 15) 39),(R Z2114 u97 97),Z3774,(R u39 (R u15 Z315 15) 39)⟩,⟨(R u32 (R u15 Z783 15) 32),(R (R Z2615 u55 55) u59 59),(R u32 (R u15 Z783 15) 32),(R u32 (R u15 Z783 15) 32)⟩,⟨(R u82 Z1322 82),(R (R Z2909 u119 119) u128 128),(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨(R (R Z1794 u97 97) u103 103),(R u63 Z3269 63),(R (R Z1794 u97 97) u103 103),(R (R Z1794 u97 97) u103 103)⟩⟩,⟨⟨(R u65 Z450 65),Z2170,Z3847,(R u65 Z450 65)⟩,⟨(R u18 Z972 18),Z2679,(R u18 Z972 18),(R u18 Z972 18)⟩,⟨(R u32 (R u27 Z1400 27) 32),Z2968,(R u32 (R u27 Z1400 27) 32),(R u32 (R u27 Z1400 27) 32)⟩,⟨(R u39 Z1855 39),Z3463,(R u39 Z1855 39),(R u39 Z1855 39)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u98 Z1950 98),Z3596,(R u65 Z126 65)⟩,⟨Z615,(R Z2271 u112 112),Z3907,Z615⟩,⟨(R u82 Z1119 82),(R (R Z2750 u119 119) u125 125),(R u82 Z1119 82),(R u82 Z1119 82)⟩,⟨(R u29 Z1507 29),Z3071,(R u29 Z1507 29),(R u29 Z1507 29)⟩⟩,⟨⟨(R u65 Z232 65),Z2064,Z3686,(R u65 Z232 65)⟩,⟨Z721,Z2374,(R (R Z4138 u48 48) u112 112),Z721⟩,⟨Z1224,(R Z2802 u114 114),Z1224,Z1224⟩,⟨(R u98 Z1735 98),Z3220,(R u98 Z1735 98),(R u98 Z1735 98)⟩⟩,⟨⟨Z386,(R u34 Z2128 34),Z3803,Z386⟩,⟨(R u82 Z906 82),Z2624,(R u82 Z906 82),(R u82 Z906 82)⟩,⟨(R u82 Z1329 82),Z2921,(R u82 Z1329 82),(R u82 Z1329 82)⟩,⟨(R u34 Z1802 34),Z3318,(R u34 Z1802 34),(R u34 Z1802 34)⟩⟩,⟨⟨Z497,(R (R Z2196 u47 47) u59 59),Z3858,Z497⟩,⟨(R u82 Z1007 82),Z2690,(R u82 Z1007 82),(R u82 Z1007 82)⟩,⟨Z1436,Z2978,Z1436,Z1436⟩,⟨(R u109 Z1887 109),Z3488,(R u109 Z1887 109),(R u109 Z1887 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u34 Z1911 34),Z3496,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R u27 (R u15 Z524 15) 27),(R (R Z2222 u111 111) u123 123),Z3873,(R u27 (R u15 Z524 15) 27)⟩,⟨(R u29 Z1043 29),Z2700,(R u29 Z1043 29),(R u29 Z1043 29)⟩,⟨(R u29 Z1453 29),Z2994,(R u29 Z1453 29),(R u29 Z1453 29)⟩⟩,⟨⟨Z172,(R (R (R u39 Z1983 39) u47 47) u55 55),Z3619,Z172⟩,⟨(R u29 (R u15 Z630 15) 29),(R (R (R u109 Z2325 109) u111 111) u125 125),Z3938,(R u29 (R u15 Z630 15) 29)⟩,⟨(R u95 (R u87 Z1166 87) 95),Z2767,(R u95 (R u87 Z1166 87) 95),(R u95 (R u87 Z1166 87) 95)⟩,⟨Z1546,Z3111,Z1546,Z1546⟩⟩,⟨⟨Z244,Z2093,Z3722,Z244⟩,⟨(R u15 Z735 15),(R (R (R Z2511 u17 17) u33 33) u50 50),Z4157,(R u15 Z735 15)⟩,⟨(R u29 (R u27 Z1248 27) 29),(R Z2881 u55 55),(R u29 (R u27 Z1248 27) 29),(R u29 (R u27 Z1248 27) 29)⟩,⟨Z1754,(R (R Z3227 u125 125) u128 128),Z1754,Z1754⟩⟩,⟨⟨Z405,(R u98 Z2151 98),Z3826,Z405⟩,⟨(R u27 Z926 27),Z2647,(R u27 Z926 27),(R u27 Z926 27)⟩,⟨(R (R (R u27 Z1363 27) u31 31) u59 59),Z2946,(R (R (R u27 Z1363 27) u31 31) u59 59),(R (R (R u27 Z1363 27) u31 31) u59 59)⟩,⟨(R u98 Z1828 98),Z3333,(R u98 Z1828 98),(R u98 Z1828 98)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u98 Z1936 98),Z3521,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R u27 (R u15 Z531 15) 27),Z2252,Z3881,(R u27 (R u15 Z531 15) 27)⟩,⟨(R u18 Z1077 18),(R (R Z2722 u55 55) u61 61),(R u18 Z1077 18),(R u18 Z1077 18)⟩,⟨(R (R (R u29 Z1471 29) u31 31) u61 61),Z3003,(R (R (R u29 Z1471 29) u31 31) u61 61),(R (R (R u29 Z1471 29) u31 31) u61 61)⟩⟩,⟨⟨(R u1 Z205 1),(R u39 Z2017 39),Z3635,(R u1 Z205 1)⟩,⟨(R (R Z665 u79 79) u93 93),Z2329,Z3956,(R (R Z665 u79 79) u93 93)⟩,⟨(R u32 Z1200 32),Z2781,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u32 Z1618 32),(R (R Z3122 u123 123) u128 128),(R u32 Z1618 32),(R u32 Z1618 32)⟩⟩,⟨⟨Z300,(R u109 Z2103 109),Z3763,Z300⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),(R (R (R Z2538 u81 81) u97 97) u114 114),Z4164,(R (R (R u15 Z750 15) u31 31) u47 47)⟩,⟨(R u18 Z1303 18),Z2901,(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨Z1781,(R u63 Z3265 63),Z1781,Z1781⟩⟩,⟨⟨(R u65 Z446 65),(R u98 Z2160 98),Z3837,(R u65 Z446 65)⟩,⟨Z953,Z2665,Z953,Z953⟩,⟨Z1394,(R (R Z2964 u123 123) u125 125),Z1394,Z1394⟩,⟨(R u98 Z1839 98),Z3341,(R u98 Z1839 98),(R u98 Z1839 98)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u98 Z1943 98),Z3579,(R u65 Z115 65)⟩,⟨Z612,Z2259,Z3885,Z612⟩,⟨(R u82 Z1109 82),(R (R Z2747 u119 119) u125 125),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R u32 (R u29 Z1502 29) 32),(R Z3015 u114 114),(R u32 (R u29 Z1502 29) 32),(R u32 (R u29 Z1502 29) 32)⟩⟩,⟨⟨(R u1 Z213 1),Z2056,Z3670,(R u1 Z213 1)⟩,⟨Z718,(R u109 Z2363 109),(R (R Z4135 u48 48) u112 112),Z718⟩,⟨(R u87 Z1214 87),Z2793,(R u87 Z1214 87),(R u87 Z1214 87)⟩,⟨(R u32 (R Z1630 u31 31) 32),(R Z3199 u61 61),(R u32 (R Z1630 u31 31) 32),(R u32 (R Z1630 u31 31) 32)⟩⟩,⟨⟨(R u39 (R u15 Z318 15) 39),(R u34 Z2119 34),Z3787,(R u39 (R u15 Z318 15) 39)⟩,⟨(R u32 (R u15 Z785 15) 32),(R (R Z2616 u55 55) u59 59),(R u32 (R u15 Z785 15) 32),(R u32 (R u15 Z785 15) 32)⟩,⟨(R u82 Z1323 82),(R (R Z2910 u119 119) u128 128),(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨(R (R Z1795 u97 97) u103 103),(R u63 (R u32 Z3271 32) 63),(R (R Z1795 u97 97) u103 103),(R (R Z1795 u97 97) u103 103)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z2191 u47 47) u59 59),Z3848,(R u65 Z452 65)⟩,⟨(R u18 Z981 18),Z2680,(R u18 Z981 18),(R u18 Z981 18)⟩,⟨(R u32 (R u27 Z1401 27) 32),Z2969,(R u32 (R u27 Z1401 27) 32),(R u32 (R u27 Z1401 27) 32)⟩,⟨(R u39 Z1868 39),Z3464,(R u39 Z1868 39),(R u39 Z1868 39)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u39 Z1965 39),Z3613,(R u65 Z127 65)⟩,⟨Z616,(R u109 Z2307 109),(R (R Z3909 u48 48) u112 112),Z616⟩,⟨(R u82 Z1120 82),(R (R Z2752 u119 119) u125 125),(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨(R u29 Z1509 29),(R Z3092 u59 59),(R u29 Z1509 29),(R u29 Z1509 29)⟩⟩,⟨⟨(R u65 Z233 65),Z2067,Z3690,(R u65 Z233 65)⟩,⟨Z723,Z2375,(R (R Z4139 u48 48) u112 112),Z723⟩,⟨Z1227,(R Z2804 u114 114),Z1227,Z1227⟩,⟨(R u98 Z1736 98),Z3223,(R u98 Z1736 98),(R u98 Z1736 98)⟩⟩,⟨⟨Z400,(R u34 Z2131 34),Z3806,Z400⟩,⟨(R u82 Z907 82),(R (R Z2641 u119 119) u123 123),(R u82 Z907 82),(R u82 Z907 82)⟩,⟨(R u82 Z1331 82),(R (R Z2933 u59 59) u61 61),(R u82 Z1331 82),(R u82 Z1331 82)⟩,⟨(R u34 Z1811 34),Z3321,(R u34 Z1811 34),(R u34 Z1811 34)⟩⟩,⟨⟨Z498,Z2198,Z3860,Z498⟩,⟨(R u82 Z1011 82),Z2691,(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨Z1440,(R Z2989 u50 50),Z1440,Z1440⟩,⟨(R u109 Z1898 109),Z3489,(R u109 Z1898 109),(R u109 Z1898 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u34 Z1916 34),Z3498,(R u65 Z24 65)⟩,⟨(R u15 Z525 15),Z2223,Z3874,(R u15 Z525 15)⟩,⟨(R (R Z1046 u17 17) u23 23),Z2710,(R (R Z1046 u17 17) u23 23),(R (R Z1046 u17 17) u23 23)⟩,⟨(R u29 Z1464 29),Z2995,(R u29 Z1464 29),(R u29 Z1464 29)⟩⟩,⟨⟨Z184,(R (R (R u39 Z1984 39) u47 47) u55 55),Z3620,Z184⟩,⟨(R u29 (R u15 Z632 15) 29),(R (R (R u109 Z2326 109) u111 111) u125 125),Z3939,(R u29 (R u15 Z632 15) 29)⟩,⟨(R (R u87 Z1178 87) u119 119),Z2768,(R (R u87 Z1178 87) u119 119),(R (R u87 Z1178 87) u119 119)⟩,⟨(R (R Z1547 u93 93) u96 96),(R (R Z3118 u123 123) u128 128),(R (R Z1547 u93 93) u96 96),(R (R Z1547 u93 93) u96 96)⟩⟩,⟨⟨Z275,(R u109 Z2096 109),Z3745,Z275⟩,⟨(R (R (R u15 Z747 15) u31 31) u47 47),(R (R (R Z2513 u17 17) u33 33) u50 50),Z4160,(R (R (R u15 Z747 15) u31 31) u47 47)⟩,⟨(R u29 Z1254 29),(R Z2883 u55 55),(R u29 Z1254 29),(R u29 Z1254 29)⟩,⟨(R u39 Z1763 39),(R Z3228 u125 125),(R u39 Z1763 39),(R u39 Z1763 39)⟩⟩,⟨⟨(R u1 Z424 1),(R u98 Z2152 98),Z3829,(R u1 Z424 1)⟩,⟨(R u27 Z937 27),Z2652,(R u27 Z937 27),(R u27 Z937 27)⟩,⟨(R (R (R u27 Z1364 27) u31 31) u59 59),(R (R Z2959 u123 123) u125 125),(R (R (R u27 Z1364 27) u31 31) u59 59),(R (R (R u27 Z1364 27) u31 31) u59 59)⟩,⟨(R u98 Z1836 98),Z3335,(R u98 Z1836 98),(R u98 Z1836 98)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u98 Z1937 98),Z3546,(R u1 Z99 1)⟩,⟨Z542,Z2253,Z3882,Z542⟩,⟨(R u18 Z1089 18),(R (R Z2726 u55 55) u61 61),(R u18 Z1089 18),(R u18 Z1089 18)⟩,⟨(R (R (R u29 Z1473 29) u31 31) u61 61),Z3004,(R (R (R u29 Z1473 29) u31 31) u61 61),(R (R (R u29 Z1473 29) u31 31) u61 61)⟩⟩,⟨⟨(R u1 Z207 1),(R u39 Z2021 39),Z3639,(R u1 Z207 1)⟩,⟨Z671,(R (R Z2351 u45 45) u48 48),Z3959,Z671⟩,⟨(R Z1205 u23 23),Z2782,(R Z1205 u23 23),(R Z1205 u23 23)⟩,⟨(R u32 Z1623 32),(R Z3123 u128 128),(R u32 Z1623 32),(R u32 Z1623 32)⟩⟩,⟨⟨(R u15 Z305 15),Z2106,Z3765,(R u15 Z305 15)⟩,⟨Z777,(R (R (R Z2539 u81 81) u97 97) u114 114),Z777,Z777⟩,⟨(R u82 Z1316 82),(R (R Z2906 u119 119) u128 128),(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨Z1782,(R u63 Z3266 63),Z1782,Z1782⟩⟩,⟨⟨(R u65 Z447 65),(R u98 Z2163 98),Z3839,(R u65 Z447 65)⟩,⟨(R u87 Z962 87),(R Z2673 u50 50),(R u87 Z962 87),(R u87 Z962 87)⟩,⟨(R u32 (R u27 Z1395 27) 32),Z2965,(R u32 (R u27 Z1395 27) 32),(R u32 (R u27 Z1395 27) 32)⟩,⟨Z1850,Z3460,Z1850,Z1850⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u98 Z1944 98),Z3589,(R u65 Z118 65)⟩,⟨Z613,Z2265,Z3886,Z613⟩,⟨(R u82 Z1113 82),(R (R Z2748 u119 119) u125 125),(R u82 Z1113 82),(R u82 Z1113 82)⟩,⟨(R u32 (R u29 Z1503 29) 32),(R Z3016 u114 114),(R u32 (R u29 Z1503 29) 32),(R u32 (R u29 Z1503 29) 32)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z2058 u103 103) u112 112),Z3683,(R u65 Z226 65)⟩,⟨Z719,(R u109 Z2364 109),(R (R Z4136 u48 48) u112 112),Z719⟩,⟨(R u87 Z1215 87),Z2794,(R u87 Z1215 87),(R u87 Z1215 87)⟩,⟨(R u32 (R Z1631 u31 31) 32),(R Z3200 u61 61),(R u32 (R Z1631 u31 31) 32),(R u32 (R Z1631 u31 31) 32)⟩⟩,⟨⟨(R u87 Z329 87),(R u34 Z2122 34),Z3789,(R u87 Z329 87)⟩,⟨Z814,(R (R Z2620 u55 55) u59 59),Z814,Z814⟩,⟨(R u82 Z1325 82),Z2912,(R u82 Z1325 82),(R u82 Z1325 82)⟩,⟨Z1799,(R u63 (R u32 Z3273 32) 63),Z1799,Z1799⟩⟩,⟨⟨Z455,(R (R Z2193 u47 47) u59 59),Z3849,Z455⟩,⟨(R u18 Z983 18),Z2681,(R u18 Z983 18),(R u18 Z983 18)⟩,⟨(R u32 Z1407 32),Z2972,(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R (R Z1877 u33 33) u45 45),Z3465,(R (R Z1877 u33 33) u45 45),(R (R Z1877 u33 33) u45 45)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u39 Z1971 39),Z3614,(R u65 Z128 65)⟩,⟨Z617,(R u109 Z2311 109),Z3914,Z617⟩,⟨(R u82 Z1121 82),Z2753,(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨(R u29 Z1510 29),(R Z3093 u59 59),(R u29 Z1510 29),(R u29 Z1510 29)⟩⟩,⟨⟨(R u65 Z237 65),Z2080,Z3696,(R u65 Z237 65)⟩,⟨(R u15 Z725 15),(R Z2381 u112 112),(R (R Z4140 u48 48) u112 112),(R u15 Z725 15)⟩,⟨Z1235,(R Z2805 u114 114),Z1235,Z1235⟩,⟨(R u98 Z1739 98),(R (R Z3224 u125 125) u128 128),(R u98 Z1739 98),(R u98 Z1739 98)⟩⟩,⟨⟨Z401,(R u34 Z2134 34),Z3813,Z401⟩,⟨(R u82 Z910 82),(R (R Z2642 u119 119) u123 123),(R u82 Z910 82),(R u82 Z910 82)⟩,⟨(R u82 Z1332 82),(R (R Z2934 u59 59) u61 61),(R u82 Z1332 82),(R u82 Z1332 82)⟩,⟨(R u34 Z1813 34),Z3325,(R u34 Z1813 34),(R u34 Z1813 34)⟩⟩,⟨⟨Z512,(R (R Z2217 u111 111) u123 123),Z3861,Z512⟩,⟨Z1021,(R Z2696 u114 114),Z1021,Z1021⟩,⟨(R (R Z1441 u91 91) u96 96),(R Z2990 u50 50),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R (R Z1901 u97 97) u103 103),Z3491,(R (R Z1901 u97 97) u103 103),(R (R Z1901 u97 97) u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u34 Z1922 34),Z3505,(R u65 Z25 65)⟩,⟨(R u27 (R u15 Z529 15) 27),Z2226,Z3875,(R u27 (R u15 Z529 15) 27)⟩,⟨(R u87 Z1065 87),Z2719,(R u87 Z1065 87),(R u87 Z1065 87)⟩,⟨(R (R (R u29 Z1469 29) u31 31) u61 61),Z2997,(R (R (R u29 Z1469 29) u31 31) u61 61),(R (R (R u29 Z1469 29) u31 31) u61 61)⟩⟩,⟨⟨Z185,Z2011,Z3632,Z185⟩,⟨(R u109 Z651 109),(R (R u109 Z2327 109) u125 125),(R (R Z3952 u48 48) u112 112),(R u109 Z651 109)⟩,⟨Z1182,(R Z2776 u50 50),Z1182,Z1182⟩,⟨(R (R Z1548 u93 93) u96 96),(R (R Z3119 u123 123) u128 128),(R (R Z1548 u93 93) u96 96),(R (R Z1548 u93 93) u96 96)⟩⟩,⟨⟨Z287,(R u109 Z2097 109),Z3749,Z287⟩,⟨(R (R (R u15 Z748 15) u31 31) u47 47),Z2525,Z4161,(R (R (R u15 Z748 15) u31 31) u47 47)⟩,⟨(R (R (R Z1282 u81 81) u91 91) u93 93),(R Z2884 u55 55),(R (R (R Z1282 u81 81) u91 91) u93 93),(R (R (R Z1282 u81 81) u91 91) u93 93)⟩,⟨(R u39 Z1764 39),(R Z3229 u128 128),(R u39 Z1764 39),(R u39 Z1764 39)⟩⟩,⟨⟨(R u1 Z426 1),(R u98 Z2154 98),Z3830,(R u1 Z426 1)⟩,⟨(R (R Z940 u17 17) u23 23),Z2655,(R (R Z940 u17 17) u23 23),(R (R Z940 u17 17) u23 23)⟩,⟨(R (R (R u27 Z1366 27) u31 31) u59 59),(R (R Z2960 u123 123) u125 125),(R (R (R u27 Z1366 27) u31 31) u59 59),(R (R (R u27 Z1366 27) u31 31) u59 59)⟩,⟨(R u98 Z1837 98),Z3337,(R u98 Z1837 98),(R u98 Z1837 98)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u98 Z1938 98),Z3574,(R u1 Z100 1)⟩,⟨Z547,Z2257,Z3883,Z547⟩,⟨(R u82 Z1103 82),Z2732,(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨Z1500,Z3010,Z1500,Z1500⟩⟩,⟨⟨(R u1 Z211 1),(R Z2037 u48 48),Z3641,(R u1 Z211 1)⟩,⟨Z703,(R u109 Z2361 109),Z3960,Z703⟩,⟨(R u87 Z1211 87),Z2787,(R u87 Z1211 87),(R u87 Z1211 87)⟩,⟨(R u32 (R Z1628 u31 31) 32),Z3177,(R u32 (R Z1628 u31 31) 32),(R u32 (R Z1628 u31 31) 32)⟩⟩,⟨⟨(R u39 (R u15 Z309 15) 39),(R u109 Z2109 109),Z3773,(R u39 (R u15 Z309 15) 39)⟩,⟨(R u32 (R u15 Z780 15) 32),Z2594,(R u32 (R u15 Z780 15) 32),(R u32 (R u15 Z780 15) 32)⟩,⟨(R u82 Z1319 82),(R (R Z2907 u119 119) u128 128),(R u82 Z1319 82),(R u82 Z1319 82)⟩,⟨Z1792,(R u63 (R u32 Z3268 32) 63),Z1792,Z1792⟩⟩,⟨⟨(R u65 Z449 65),Z2166,Z3841,(R u65 Z449 65)⟩,⟨(R u18 Z971 18),Z2678,(R u18 Z971 18),(R u18 Z971 18)⟩,⟨(R u32 (R u27 Z1399 27) 32),Z2966,(R u32 (R u27 Z1399 27) 32),(R u32 (R u27 Z1399 27) 32)⟩,⟨Z1852,Z3462,Z1852,Z1852⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u98 Z1948 98),Z3591,(R u65 Z125 65)⟩,⟨Z614,Z2269,Z3896,Z614⟩,⟨(R u82 Z1115 82),(R Z2749 u119 119),(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨(R u32 (R u29 Z1504 29) 32),(R Z3017 u114 114),(R u32 (R u29 Z1504 29) 32),(R u32 (R u29 Z1504 29) 32)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z2059 u103 103) u112 112),Z3684,(R u65 Z227 65)⟩,⟨Z720,(R u109 Z2365 109),(R (R Z4137 u48 48) u112 112),Z720⟩,⟨(R u87 Z1218 87),Z2795,(R u87 Z1218 87),(R u87 Z1218 87)⟩,⟨(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R Z3201 u61 61),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50)⟩⟩,⟨⟨(R u87 Z332 87),(R u34 Z2125 34),Z3800,(R u87 Z332 87)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2623,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R u82 Z1328 82),Z2920,(R u82 Z1328 82),(R u82 Z1328 82)⟩,⟨(R u34 Z1801 34),Z3317,(R u34 Z1801 34),(R u34 Z1801 34)⟩⟩,⟨⟨Z486,(R (R Z2195 u47 47) u59 59),Z3854,Z486⟩,⟨(R u82 Z1000 82),Z2682,(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R u32 Z1412 32),Z2977,(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R u109 Z1886 109),Z3467,(R u109 Z1886 109),(R u109 Z1886 109)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R u39 Z1979 39) u47 47) u55 55),Z3615,(R u65 Z129 65)⟩,⟨Z618,(R (R (R u109 Z2323 109) u111 111) u125 125),Z3918,Z618⟩,⟨(R u95 (R u87 Z1157 87) 95),Z2755,(R u95 (R u87 Z1157 87) 95),(R u95 (R u87 Z1157 87) 95)⟩,⟨(R u32 Z1513 32),(R Z3094 u59 59),(R u32 Z1513 32),(R u32 Z1513 32)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z2089 u33 33) u45 45),Z3706,(R u65 Z238 65)⟩,⟨(R u15 Z726 15),Z2488,Z4154,(R u15 Z726 15)⟩,⟨(R u29 (R u27 Z1236 27) 29),Z2859,(R u29 (R u27 Z1236 27) 29),(R u29 (R u27 Z1236 27) 29)⟩,⟨(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z3225 u125 125) u128 128),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114)⟩⟩,⟨⟨Z402,(R u98 Z2145 98),Z3817,Z402⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R Z2645 u119 119) u123 123),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R u27 Z1343 27),(R (R Z2935 u59 59) u61 61),(R u27 Z1343 27),(R u27 Z1343 27)⟩,⟨(R u98 Z1826 98),Z3327,(R u98 Z1826 98),(R u98 Z1826 98)⟩⟩,⟨⟨(R u27 (R u15 Z518 15) 27),(R (R Z2219 u111 111) u123 123),Z3866,(R u27 (R u15 Z518 15) 27)⟩,⟨Z1023,(R Z2697 u114 114),Z1023,Z1023⟩,⟨(R (R Z1442 u91 91) u96 96),(R Z2991 u50 50),(R (R Z1442 u91 91) u96 96),(R (R Z1442 u91 91) u96 96)⟩,⟨(R u34 Z1906 34),Z3493,(R u34 Z1906 34),(R u34 Z1906 34)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2332797 ok2332797)
