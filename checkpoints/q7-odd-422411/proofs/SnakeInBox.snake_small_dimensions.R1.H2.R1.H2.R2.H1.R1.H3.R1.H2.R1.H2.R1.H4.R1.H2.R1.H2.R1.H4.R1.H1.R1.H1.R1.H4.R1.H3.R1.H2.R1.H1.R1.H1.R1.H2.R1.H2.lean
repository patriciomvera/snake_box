import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s2574519 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 15906250925) (lf 16174948559) (lf 3547567)) (node (lf 1187857) (lf 16443154611) (lf 66526426882073) (lf 3490135)) (node (lf 828750302635278484) (lf 33539064504349) (lf 127558852821158) (lf 113259898847256)) (node (lf 35736342732817) (lf 118210990497927) (lf 13724936101522781667380) (lf 133054732320846))) (node (node (lf 13355901063) (lf 4362477609) (lf 12470404365078758055954) (lf 3309867)) (node (lf 12013707411) (lf 101717107859607) (lf 120410617757850) (lf 3342697)) (node (lf 85232590957988797898440714) (lf 139101174472877) (lf 136905372803273) (lf 126454307012636)) (node (lf 12953329809) (lf 15638077641) (lf 2039929) (lf 133056342933606))) (node (node (lf 13624254603) (lf 132503030800529) (lf 1744981) (lf 3359035)) (node (lf 30238650327059) (lf 66524816023577) (lf 16980353237) (lf 3187075)) (node (lf 121508719730837) (lf 1581121) (lf 138554371571884) (lf 102266795671606)) (node (lf 127005875314855) (lf 7315628109) (lf 14020102025498824900700) (lf 127005875314855))) (node (node (lf 2080514063) (lf 133602945179827) (lf 52232775720983) (lf 3293509)) (node (lf 118209782210711) (lf 33539064487979) (lf 14765654176) (lf 102264245534736)) (node (lf 10551960965571011592206) (lf 869298094524989600) (lf 1666395641519685682) (lf 131953878499386)) (node (lf 3959791659) (lf 114912858300615) (lf 8658067569) (lf 3959791659)))) (node (node (node (lf 9799024774) (lf 8707709976289488486540) (lf 14027432081) (lf 3408159)) (node (lf 7674638247921714299016) (lf 16443220149) (lf 12765570287955625001034) (lf 3490139)) (node (lf 1269787) (lf 68723839311925) (lf 1908841) (lf 1245208)) (node (lf 10805829785) (lf 127008023044231) (lf 136905641320629) (lf 1753174))) (node (node (lf 110511187435657) (lf 7583703057) (lf 133605092925651) (lf 3506479)) (node (lf 12013756563) (lf 1515577) (lf 68725718605853) (lf 3457393)) (node (lf 120409073885339) (lf 7084401006900703232156) (lf 1117020816129196200) (lf 138548935098396)) (node (lf 1417385) (lf 1663051) (lf 13872528070710125199448) (lf 1982578))) (node (node (lf 13624369291) (lf 1080969475564863632) (lf 6241853525) (lf 3506491)) (node (lf 47830836371463) (lf 136901614297241) (lf 16980353181) (lf 3539325)) (node (lf 8117414157133615939724) (lf 35737953509409) (lf 13577380161132188991536) (lf 119858981978166)) (node (lf 3825541159) (lf 14832771277) (lf 139104664527069) (lf 3825541159))) (node (node (lf 43432789794827) (lf 837769598330101906) (lf 12617996333166656798742) (lf 3359055)) (node (lf 7896026205551489900690) (lf 1414163272303001626) (lf 14765654176) (lf 119856431841296)) (node (lf 10805829783) (lf 1745101) (lf 134706483585203) (lf 117660629778496)) (node (lf 12483649674) (lf 114363102445710) (lf 8657969217) (lf 12483649674)))) (node (node (node (lf 4764852231) (lf 2886000655) (lf 132505178546321) (lf 3522847)) (node (lf 1204243) (lf 31339772698647) (lf 121510733439179) (lf 3514795)) (node (lf 50031738724379) (lf 106115557187757) (lf 66528037642281) (lf 138548666662936)) (node (lf 106113677893785) (lf 1646665) (lf 139104933028021) (lf 138552827412566))) (node (node (lf 900812294652502150) (lf 62126769446953) (lf 133605361377491) (lf 3277107)) (node (lf 99516339658901) (lf 35737953558553) (lf 14832853197) (lf 3424627)) (node (lf 120409073868939) (lf 9298010295745849426076) (lf 68727060930605) (lf 113260301500446)) (node (lf 1368103) (lf 113813212455051) (lf 136905641238713) (lf 136355548954736))) (node (node (lf 95118293049483) (lf 63225610018867) (lf 14295916693) (lf 3408193)) (node (lf 118207768879251) (lf 106115288604825) (lf 6376087639) (lf 3441023)) (node (lf 18144022454295) (lf 11806492703664302850080) (lf 132507057660081) (lf 136351656640566)) (node (lf 12416524455) (lf 14832738445) (lf 139104597410012) (lf 12416524455))) (node (node (lf 5301723143) (lf 1089973376620322962) (lf 118211594469526) (lf 3490127)) (node (lf 1253401) (lf 12685107371) (lf 1884387) (lf 133050571571216)) (node (lf 18144022470681) (lf 56630687899719) (lf 134156727763122) (lf 131954281152576)) (node (lf 7315234859) (lf 62127843434513) (lf 3260675) (lf 7315234859)))) (node (node (node (lf 10134610055) (lf 166029074677774) (lf 50033618231379) (lf 3309861)) (node (lf 3422773267) (lf 1396146124410372118) (lf 990912328639266970) (lf 3342691)) (node (lf 50029859659787) (lf 139100906021021) (lf 132506789404873) (lf 105563585773596)) (node (lf 12953329821) (lf 7047159881) (lf 1135043461982863540) (lf 136354072559706))) (node (node (lf 2885902347) (lf 132504104607917) (lf 981902380739747986) (lf 3424567)) (node (lf 17044108140551) (lf 35737953542169) (lf 121510733455517) (lf 3375481)) (node (lf 8043618172539877081226) (lf 1532087) (lf 132507057627309) (lf 1294366)) (node (lf 3691307015) (lf 113263389532298) (lf 16712007864) (lf 138555109113976))) (node (node (lf 918828891648401546) (lf 63225610002451) (lf 1098999269653364884) (lf 3522881)) (node (lf 118209782161559) (lf 7084382990303170461848) (lf 6376054815) (lf 83572547584016)) (node (lf 10551681742394114621454) (lf 12953526449) (lf 132506722107568) (lf 117660227125306)) (node (lf 12416524425) (lf 12322848423588720623686) (lf 1139544861982818492) (lf 12416524425))) (node (node (lf 113810124955787) (lf 4094107701) (lf 118211594469526) (lf 3277139)) (node (lf 101715094462601) (lf 35738222026805) (lf 1612345848116297798) (lf 86871619387416)) (node (lf 35736342749209) (lf 118211393167559) (lf 2007157) (lf 119860592590926)) (node (lf 11879686315) (lf 114912858316945) (lf 3350935) (lf 11879686315))))) (node (node (node (node (lf 1138823) (lf 12684992653) (lf 14027448465) (lf 3383707)) (node (lf 114910844559497) (lf 12685090997) (lf 1794139) (lf 3539287)) (node (lf 828746454143238280) (lf 68723570860077) (lf 1044962122311188646) (lf 117657945423896)) (node (lf 35736342700049) (lf 127008023109831) (lf 13724936103172250435636) (lf 136353267253326))) (node (node (lf 13356032135) (lf 7583703081) (lf 12470512451469814947858) (lf 3408175)) (node (lf 14161191059) (lf 12282388631) (lf 1810525) (lf 3244397)) (node (lf 120407194837147) (lf 139101174472861) (lf 136905372803241) (lf 1277980)) (node (lf 7084274890716363292816) (lf 14027399305) (lf 66528306077785) (lf 136354877866086))) (node (node (lf 10403045515) (lf 132504104607889) (lf 5973385299) (lf 3391803)) (node (lf 47830836371475) (lf 136901614297269) (lf 14832803997) (lf 3375485)) (node (lf 6936696433977169445004) (lf 35738222010417) (lf 1974385) (lf 105565330604086)) (node (lf 127005875298439) (lf 14027432139) (lf 14020102025498824900668) (lf 127005875298439))) (node (node (lf 43432789811215) (lf 133603213615283) (lf 48934106488855) (lf 3342661)) (node (lf 118209782145159) (lf 33539064422427) (lf 1802400) (lf 105562780467216)) (node (lf 88521357615255) (lf 178126521466952) (lf 1666395090623021106) (lf 136351925076026)) (node (lf 3959775243) (lf 114363102478534) (lf 8658067521) (lf 3959775243)))) (node (node (node (lf 1105927) (lf 3288686631) (lf 132505178579089) (lf 3440927)) (node (lf 7674638256168252850316) (lf 9002857885867424759956) (lf 12765570287955625000986) (lf 3539291)) (node (lf 17044376608787) (lf 35738221912093) (lf 66528037642343) (lf 131951596797976)) (node (lf 10805829777) (lf 963883583378350214) (lf 139104664576213) (lf 131955757547606))) (node (node (lf 110512261177481) (lf 35737416605713) (lf 118211795902611) (lf 3522863)) (node (lf 14161240211) (lf 35737953558581) (lf 68725718556701) (lf 3482023)) (node (lf 120407194820755) (lf 9298023808194401697964) (lf 1117024664621220008) (lf 100066161770526)) (node (lf 1482921) (lf 50033081294923) (lf 13872528070710125199416) (lf 2031736))) (node (node (lf 13624500363) (lf 1080969475564830864) (lf 7852466261) (lf 3522875)) (node (lf 47832447049751) (lf 106115288703129) (lf 139103053717661) (lf 3359103)) (node (lf 8117414155484147122316) (lf 11806492703664571351088) (lf 13577380161132188794928) (lf 126456051843126)) (node (lf 3825606697) (lf 15906513101) (lf 139104664527037) (lf 3825606697))) (node (node (lf 5301723147) (lf 1089973376620331187) (lf 12617996332616565440534) (lf 3408207)) (node (lf 7896026202252887867526) (lf 1414163272302936090) (lf 1859683) (lf 126453501706256)) (node (lf 10805829775) (lf 14228750536) (lf 133605898215603) (lf 119859653066816)) (node (lf 1417261) (lf 113813011087502) (lf 3162371) (lf 1417261)))) (node (node (node (lf 2617434119) (lf 166029477363750) (lf 16174948497) (lf 3178789)) (node (lf 1812127763) (lf 1396146674501828646) (lf 121510733439131) (lf 3162467)) (node (lf 32437673615379) (lf 139101174472891) (lf 13282160193960348811304) (lf 86871887822876)) (node (lf 10805813401) (lf 5973286983) (lf 136905641074869) (lf 126458467762266))) (node (node (lf 1138699) (lf 62126769446929) (lf 120410953375891) (lf 3309875)) (node (lf 117108525703317) (lf 66524816023607) (lf 16980353243) (lf 3277173)) (node (lf 6862900449933387776138) (lf 1581243) (lf 1639371844329504812) (lf 117658348077086)) (node (lf 3691323431) (lf 120410282221707) (lf 16712106216) (lf 138554572243056))) (node (node (lf 112710479093899) (lf 63225878454323) (lf 16443482325) (lf 3440961)) (node (lf 118208171548823) (lf 136902151184553) (lf 6376087631) (lf 3473791)) (node (lf 18144022454287) (lf 12953559225) (lf 132506990739664) (lf 138550679928886)) (node (lf 15637749927) (lf 8707854109071898132620) (lf 139104597409980) (lf 15637749927))) (node (node (lf 5301854223) (lf 1482805) (lf 14430126230) (lf 3539279)) (node (lf 84122774184073) (lf 12550824091) (lf 16242229475) (lf 136349106503696)) (node (lf 18144022470673) (lf 56630687948871) (lf 1099011914909499570) (lf 136352327729216)) (node (lf 4094042157) (lf 12396576851988690042896) (lf 3285391) (lf 4094042157)))) (node (node (node (lf 11208351879) (lf 1450033) (lf 63228026216531) (lf 3326245)) (node (lf 5570256915) (lf 12416639155) (lf 120960977617050) (lf 3424615)) (node (lf 50031738740763) (lf 106115557138589) (lf 132506789404841) (lf 113260167282716)) (node (lf 106113677861009) (lf 14027399367) (lf 1117027414004367540) (lf 138553095848026))) (node (node (lf 5033517067) (lf 132503030833297) (lf 1089988771796639890) (lf 3473719)) (node (lf 30238650343447) (lf 66524816023605) (lf 139103053766861) (lf 3424633)) (node (lf 1286173) (lf 1532063) (lf 139104127393965) (lf 131951999451166)) (node (lf 6912663591) (lf 119860459298954) (lf 2072701) (lf 6912663591))) (node (node (lf 918828892453707914) (lf 63225878437907) (lf 1761367) (lf 3547567)) (node (lf 118208171532435) (lf 9150449853405433594008) (lf 6375989279) (lf 85771570872336)) (node (lf 10551960966121102983190) (lf 12953526433) (lf 1990771) (lf 119859250413626)) (node (lf 15637881001) (lf 12322848423588720623630) (lf 1056863) (lf 15637881001))) (node (node (lf 711647915559436422) (lf 7852204085) (lf 66526426882133) (lf 3342675)) (node (lf 101715631349909) (lf 35738222026797) (lf 1612345848116068390) (lf 100065759117336)) (node (lf 35736342749201) (lf 127007486189767) (lf 68727597867123) (lf 126457662455886)) (node (lf 15906218155) (lf 14027448521) (lf 3449251) (lf 15906218155))))) (node (node (node (node (lf 1204359) (lf 15906349229) (lf 132505178595473) (lf 3244315)) (node (lf 6493974569610265067656) (lf 12416622741) (lf 51133398278219) (lf 3359067)) (node (lf 828750302635278472) (lf 68723570860061) (lf 127558852591782) (lf 119856968712216)) (node (lf 88521357631633) (lf 118211393151111) (lf 139104933028083) (lf 138552290541646))) (node (node (lf 84122371432583) (lf 4362477585) (lf 12470512453668838203410) (lf 3440943)) (node (lf 12013723795) (lf 12282290327) (lf 68725718605909) (lf 3285391)) (node (lf 102814874558603) (lf 139100905971869) (lf 132506789159081) (lf 131951865233436)) (node (lf 368681) (lf 15638012041) (lf 66528306077753) (lf 138553901154406))) (node (node (lf 11476787339) (lf 864788446778294416) (lf 6241820755) (lf 3440955)) (node (lf 47832446984211) (lf 136902151184567) (lf 16980353229) (lf 3391869)) (node (lf 8117288054694580748428) (lf 35738222010401) (lf 62129722695729) (lf 113261912113206)) (node (lf 100066833784966) (lf 14832738507) (lf 14020102025498824769596) (lf 100066833784966))) (node (node (lf 5301739535) (lf 133602945163411) (lf 12617996333166656897094) (lf 3293511)) (node (lf 6715326495144419672198) (lf 32439015923739) (lf 14765654176) (lf 113259361976336)) (node (lf 10805829787) (lf 1679561) (lf 134706483716307) (lf 138550948364346)) (node (lf 1342104577746755594) (lf 936862535504150670) (lf 8658034801) (lf 1342104577746755594)))) (node (node (node (lf 1543626759) (lf 3288686607) (lf 16174948553) (lf 3473695)) (node (lf 7674638256168252850312) (lf 1499191) (lf 12765570287955624935450) (lf 3244381)) (node (lf 32437673631771) (lf 68723839311917) (lf 66527500754985) (lf 133051108442136)) (node (lf 12953329823) (lf 1035941177416278150) (lf 139104664576181) (lf 133055269191766))) (node (node (lf 110512261243017) (lf 62126769446957) (lf 133605361361107) (lf 3244337)) (node (lf 14161436819) (lf 31339772813337) (lf 12839352759550854397980) (lf 3359091)) (node (lf 120407194820747) (lf 9298023808194401697948) (lf 1941613) (lf 102265185058846)) (node (lf 1482925) (lf 50033081278475) (lf 13872528070710125068344) (lf 2064508))) (node (node (lf 7453250302387237781643) (lf 1466419) (lf 14832804051) (lf 3350935)) (node (lf 47832446984199) (lf 136902151184565) (lf 139103053652125) (lf 3383707)) (node (lf 8117414157133615890572) (lf 11806492703664571351072) (lf 13577380161131920359472) (lf 1490998)) (node (lf 7046897705) (lf 14027432077) (lf 139104664395965) (lf 7046897705))) (node (node (lf 2080497671) (lf 1089971177462849682) (lf 118211661586583) (lf 3440975)) (node (lf 7896026205551489900678) (lf 1414162721943142426) (lf 23757373539) (lf 1179664)) (node (lf 720663361889681550) (lf 1630279) (lf 134156727894226) (lf 126456722931776)) (node (lf 3288703019) (lf 1712209) (lf 3187075) (lf 3288703019)))) (node (node (node (lf 11208302727) (lf 166029477363726) (lf 8855378520966094717072) (lf 3227941)) (node (lf 3422740499) (lf 1396146674501828630) (lf 120410684874907) (lf 3260771)) (node (lf 50029859659795) (lf 139100906021045) (lf 13282196222757367775272) (lf 100066027552796)) (node (lf 106113677893777) (lf 5973352521) (lf 139104664330421) (lf 1785946))) (node (node (lf 1812062219) (lf 91882494649641645356941328) (lf 133605092909203) (lf 3359031)) (node (lf 954862087519248530) (lf 66524279136297) (lf 14832853149) (lf 3342709)) (node (lf 8043618172539944263826) (lf 1581239) (lf 139104396091597) (lf 119857371365406)) (node (lf 6912548903) (lf 120410416439435) (lf 136905574121656) (lf 136355683172466))) (node (node (lf 95118293082253) (lf 32439284424723) (lf 14832803989) (lf 3473729)) (node (lf 100615582834823) (lf 136902151184537) (lf 6376087583) (lf 3506559)) (node (lf 18144022421519) (lf 12953559217) (lf 132506990739632) (lf 105565599039546)) (node (lf 12416589993) (lf 1695823) (lf 139104597278908) (lf 12416589993))) (node (node (lf 113809185431691) (lf 3825639475) (lf 118211594469526) (lf 3244369)) (node (lf 101715094462613) (lf 846779546229620890) (lf 1982691) (lf 138548129792016)) (node (lf 35736342749213) (lf 47834057990151) (lf 1099011914909499570) (lf 138551351017536)) (node (lf 7315267629) (lf 14027448525) (lf 3293443) (lf 7315267629)))) (node (node (node (lf 13355835527) (lf 4362477613) (lf 50033618214931) (lf 3162411)) (node (lf 5570453523) (lf 101717107957911) (lf 120960977551514) (lf 3457383)) (node (lf 50031738707987) (lf 139101174472885) (lf 136904835915977) (lf 117658213859356)) (node (lf 10805780625) (lf 15638012103) (lf 1135041812513849524) (lf 1884262))) (node (node (lf 9597722763) (lf 106114751733905) (lf 1089990970819895442) (lf 3506487)) (node (lf 47830836387863) (lf 35737953443865) (lf 121510733389981) (lf 3449251)) (node (lf 103914386186389) (lf 1499295) (lf 138554573168844) (lf 136350046027806)) (node (lf 6912532487) (lf 6241755211) (lf 70926889558077) (lf 6912532487))) (node (node (lf 1171471) (lf 11289920813158069854226) (lf 48934106587207) (lf 3178821)) (node (lf 118209782145171) (lf 9150449853405433495704) (lf 14832771233) (lf 86871082516496)) (node (lf 10551960966121102983182) (lf 12953460897) (lf 1666395641519816786) (lf 126456320278586)) (node (lf 15637749897) (lf 12322848423588720590862) (lf 25636634718) (lf 15637749897))) (node (node (lf 927828394321764490) (lf 12416622771) (lf 66526426882121) (lf 3359063)) (node (lf 101715631349897) (lf 35738222026781) (lf 128108608643271) (lf 102264782405656)) (node (lf 18143888220177) (lf 113812943986823) (lf 68727597867093) (lf 1687630)) (node (lf 12685025453) (lf 132505178595529) (lf 3482023) (lf 12685025453))))) (node (node (node (node (lf 1204363) (lf 15906218125) (lf 16174948557) (lf 3359007)) (node (lf 7674566190327676371080) (lf 16443187381) (lf 50033349713947) (lf 3391835)) (node (lf 828750302635262088) (lf 35738221977629) (lf 127008761233574) (lf 126454038577176)) (node (lf 10805829789) (lf 127007486173319) (lf 136905641320661) (lf 119861129461846))) (node (node (lf 92919001391241) (lf 7583834161) (lf 120410953392339) (lf 3457327)) (node (lf 14161207443) (lf 828762948696850582) (lf 68725718605901) (lf 3375473)) (node (lf 120407060603019) (lf 139100905906333) (lf 1080992019110232232) (lf 136349911810076)) (node (lf 160532187676712) (lf 1044949476249747592) (lf 66527500640313) (lf 1966192))) (node (node (lf 13624270987) (lf 1080961228892078224) (lf 7852433491) (lf 3473723)) (node (lf 30238650327047) (lf 136901614297257) (lf 14832738461) (lf 3416479)) (node (lf 8117414157133615939732) (lf 35738221944865) (lf 13577380161132188991568) (lf 117659958689846)) (node (lf 126455112851590) (lf 15906480331) (lf 14020102025498287898684) (lf 126455112851590))) (node (node (lf 2080497675) (lf 133603213598867) (lf 12617996333166656897046) (lf 3342663)) (node (lf 7895918115861830975622) (lf 1414163272303001642) (lf 1704096) (lf 117657408552976)) (node (lf 88521357582479) (lf 1745097) (lf 134706483716275) (lf 113262583201856)) (node (lf 12483657899) (lf 114363102478478) (lf 8658034753) (lf 12483657899)))) (node (node (node (lf 2617368583) (lf 3288653839) (lf 14027399313) (lf 3490079)) (node (lf 7674638256168252833928) (lf 31339772796951) (lf 12765570287405265141786) (lf 3318163)) (node (lf 50029859676187) (lf 68723839311901) (lf 66528037642313) (lf 136349643374616)) (node (lf 88521223381137) (lf 1035945575462789254) (lf 139104933028053) (lf 136353804124246))) (node (node (lf 900812294115631238) (lf 35737416572945) (lf 120410819158163) (lf 3162419)) (node (lf 86321931657363) (lf 35737953558569) (lf 14832853205) (lf 3391859)) (node (lf 120409073901723) (lf 9298023808194401632412) (lf 68727060930637) (lf 105563719991326)) (node (lf 12081004712) (lf 120410416455883) (lf 13872528070709319761976) (lf 133057014022256))) (node (node (lf 86321394720907) (lf 32439284441139) (lf 16443416787) (lf 3375425)) (node (lf 100615582834835) (lf 136901614280857) (lf 9298154428528259072156) (lf 3408255)) (node (lf 1302559) (lf 11806492703664571285536) (lf 132507057856721) (lf 131953610063926)) (node (lf 11879653543) (lf 15906611405) (lf 139104127525053) (lf 11879653543))) (node (node (lf 43432789794823) (lf 1089973376486105234) (lf 14430126278) (lf 3457359)) (node (lf 7896026205551422750854) (lf 12685107379) (lf 23757471843) (lf 131951059927056)) (node (lf 1318945) (lf 47834058006599) (lf 134156727894194) (lf 1572928)) (node (lf 4094009387) (lf 62127843434573) (lf 3227907) (lf 4094009387)))) (node (node (node (lf 13355786375) (lf 166029477330958) (lf 1728595) (lf 3260709)) (node (lf 5570224147) (lf 1396146674501730326) (lf 120960977617098) (lf 3309923)) (node (lf 32437673615371) (lf 139100906021037) (lf 136905372803303) (lf 102265050841116)) (node (lf 10805813393) (lf 7047094345) (lf 1135043461982863572) (lf 131956025983066))) (node (node (lf 2885804043) (lf 106114751766673) (lf 133605361344659) (lf 3408183)) (node (lf 1237015) (lf 66524279136281) (lf 139103053766869) (lf 3252619)) (node (lf 8043618172539944263818) (lf 1581215) (lf 139104396091565) (lf 126454441230366)) (node (lf 56628540153895) (lf 119860593524939) (lf 16712106168) (lf 138554706460786))) (node (node (lf 918820095555379338) (lf 63225878470707) (lf 16443416725) (lf 3506497)) (node (lf 118207768879239) (lf 136901614182553) (lf 6376054863) (lf 3539327)) (node (lf 17044242358287) (lf 12953559201) (lf 132506990543024) (lf 113262180548666)) (node (lf 15637815465) (lf 43435743043599) (lf 139104060407996) (lf 15637815465))) (node (node (lf 113809185431687) (lf 4094074931) (lf 14430027926) (lf 3162451)) (node (lf 101715631349911) (lf 1548349) (lf 1892455) (lf 85772107743256)) (node (lf 18144022437905) (lf 12027736546106405347334) (lf 133605831098546) (lf 117661569302606)) (node (lf 7315365933) (lf 132505178595533) (lf 3326211) (lf 7315365933)))) (node (node (node (lf 11208417415) (lf 7583703085) (lf 63227757748243) (lf 3244331)) (node (lf 10134659219) (lf 12416639143) (lf 990912328639266970) (lf 3309929)) (node (lf 50031738707979) (lf 106115557073053) (lf 136904835915945) (lf 119857237147676)) (node (lf 12953329817) (lf 13490512009) (lf 1135043461982617780) (lf 131956831289446))) (node (node (lf 10403029131) (lf 132504104607913) (lf 1089990970954113170) (lf 3522871)) (node (lf 47832447000599) (lf 66524816023593) (lf 139103053766813) (lf 3539321)) (node (lf 121506572181645) (lf 105565600006302) (lf 131957301805228) (lf 138549069316126)) (node (lf 100616656707719) (lf 6241787981) (lf 68727329366109) (lf 100616656707719))) (node (node (lf 17043571204107) (lf 11289920815357093109778) (lf 48934106587159) (lf 3227973)) (node (lf 118208171532423) (lf 1531963) (lf 1802448) (lf 100065222246416)) (node (lf 10551960966121102950414) (lf 106115557171361) (lf 1666395641519816754) (lf 1523770)) (node (lf 1400875) (lf 12322848423038629232654) (lf 8658067577) (lf 1400875))) (node (node (lf 927828394321764486) (lf 12685058227) (lf 48934106505241) (lf 3424599)) (node (lf 720660063086346376) (lf 68723839311931) (lf 127558852821190) (lf 105563317338136)) (node (lf 35736342732825) (lf 127008023060679) (lf 68727597867061) (lf 131955220676686)) (node (lf 11879686285) (lf 114912858284177) (lf 3514795) (lf 11879686285))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1eee11482270dc5 0x1ef61f5839b07cd 0x193c303c6cd0c0d 0x18923e0c15b0f7f) (w 0x1b3432746258d7a 0x1f1608d815a8f87 0x195a32cc6010cb1 0x195e30783510bfe)) (q (w 0x194c35dc6bd0d75 0x1f261a885ab0f8f 0x16a23e5c23306a1 0x46c3ae47cd8a16) (w 0x1b2c2ee47cf8f26 0x1b3435c46038c06 0x1f4e36686ca8fa3 0x1a72320c6cd0c81))) (q (q (w 0x1f4c35c47d58bfa 0x1f463e886348fa7 0x14aa3ebc3a10a55 0x641f447d983a6) (w 0x1f7636686a68fb7 0xfe61fc83ff06d5 0x18421ffc3b106d5 0x6ec10947df8c02)) (q (w 0x1f8e11383508fc3 0x1b5a3f2c6d50bb9 0x184630885dd0c02 0x1f9e31386ab0c19) (w 0xfa23f4c2fd0e49 0x35c23b47eb86da 0x1fbe08d815c8fdb 0x18ba3f8c2670011)))) (q (q (q (w 0x69c12e86130d82 0x1fce15982928c5f 0x11da3fac2ff0695 0xfdc1b547f78736) (w 0x5723fcc39b071a 0x9f413447fb8fce 0x1906320864e8ffb 0x12cc3ffc19f09c5)) (q (w 0x197e35b865e9003 0x12b625683630d1a 0x1a361a787bf02bd 0x139a401c2cb035d) (w 0x1aac33748058802 0x201e20684e68cdf 0x18a4338c6910ce1 0x202e18e81ae9013))) (q (q (w 0x19422fdc5fb0c71 0xd3c406c6c50d8e 0x1a163668684901f 0x1824321c6c70c85) (w 0x204e34286c29023 0x186c1b185f90cc5 0x205e1fd836a902b 0x138c27384c50982)) (q (w 0x206e1c183e29033 0x177240ec4b1102d 0x13041b546d18da2 0xb44401481f898a) (w 0x2086218846e9007 0x85c411c5fd0c4d 0x1e400448258caa 0x4dc0038134904f))))) (q (q (q (q (w 0x4de1fa836a826b 0x22414c19f1031 0x18d2415c12b025a 0x1f1c2d646358d9a) (w 0x20be31a864e905b 0x17fc31e4831852e 0x19fa31ec60f052e 0x20ce305867f8d7a)) (q (w 0x182a33ec6cd0cf9 0x1aac36948358bf6 0x85c313c5dd0c4e 0x18ae300862a8d57) (w 0x1b1241bc4bb06d5 0x17fc30748398d8e 0x97c2f986308bff 0x19741b145f38c2e))) (q (q (w 0x69c2fc861a8c1f 0x185e1da849c8bf3 0x11ca30dc5850b6d 0xf141dc46318866) (w 0xba432186369077 0x16142b7483d8532 0x2106206881e907f 0x1cfa421c6c70d0d)) (q (w 0x20d40ac48458bbe 0x178c2ef877282b3 0xdac20384de908f 0x21262c78521103e) (w 0x1eca425c5b70b72 0x1d3a426c7850802 0x16ca427c7531082 0x17a43b948518b0a)))) (q (q (q (w 0x19bc30648538bca 0x18e242bc3dd10ab 0x11c03d46258c4a 0x125a31cc3e907c6) (w 0x106c3c94859876a 0xbf4394485b8f42 0x1f0c365485d85fe 0x13ea365c5dd069e)) (q (w 0x195c0af47c38a16 0x85c3f3815e8caf 0x1fe63fc855890bf 0x1562215c42b08e5) (w 0x14a2430c1cf03a6 0x218e2ab85550742 0x57a36ac6910da9 0x17f435448658c22))) (q (q (w 0xb740d582da90cf 0xb76112835085b7 0x176c112882506a1 0x1ac635e86b090d3) (w 0x1ab2435c3c30775 0xf2c2a046ad8d9a 0x1562366c5590aaa 0x20ec250486d8a52)) (q (w 0x754122483b8936 0x2036406834c90df 0xdaa434c1bb10d1 0x1ae42d74871884e) (w 0xd3432082e890e7 0x21de0ea81ae90eb 0x21e610c86250525 0x17aa312c6250431)))))) (q (q (q (q (q (w 0x4309887b8d82 0x1b1c357487d834e 0x21fe159876e8d5f 0x17ac00048818f56) (w 0xe6c1c745eb8bda 0x220e01083e88bdb 0x16ba442c57b0ac1 0xf9a3e8c2970fa2)) (q (w 0x1c3a2f6c3eb0bda 0xdaa443c2b10566 0x1804325488987fa 0x192e2fe863a8c03) (w 0x16ba445c2b306a1 0x1f74334488d8a16 0x17f62fe86548cd3 0x1f762ed82fd10e9))) (q (q (w 0x17522fec5fd0d51 0x1f72354c57905ee 0xacc39747dd84ae 0x20de25b883690eb) (w 0x223e1a6882f0529 0xadc05d81590529 0x175c14485d082b3 0x192e325869c9123)) (q (w 0x175c2e882890b35 0x224e12b82e88d3b 0x175a2a8c5510a7d 0x1b0433b489588a6) (w 0x225e2bd87848cef 0x139c40ec4af1039 0x100426f489989c6 0x1f2e2ed87ca9137)))) (q (q (q (w 0x1bba44ec58f0ba9 0x12042d7489f844a 0x227e113889e9143 0x1dca451c5db1119) (w 0xde423b48a5856e 0x22a621884a0914f 0xfaa34dc6bd0d35 0x12c41b546bd8706)) (q (w 0x22b61bc83e29157 0x14a2457c4af09bd 0x14a62a9855703ae 0x11dc1e1839b06d5) (w 0x11341b548b189be 0x167245ac7f71167 0x22de2d985b9050e 0x16b2455c4af1155))) (q (q (w 0x81429f48b98902 0x22f62e888bb8baa 0x92612581a90491 0x138a125c3e108dd) (w 0x192c14b43e182d2 0x14242dc464b89f6 0xb62460c2a9117f 0x76c29348c384fa)) (q (w 0x4da462c5b30b6e 0x10041f1413787f6 0xfec1fa88b2918f 0x1df426987949193) (w 0x443d865c9197 0x95443e465d86c6 0xc7c0a1424f849e 0x1134271487b80a2))))) (q (q (q (q (w 0xdaa467c473119b 0xf2427148d1881a 0x13443ca48d389ce 0x235e00c800891ab) (w 0x69a46cc4d70ef9 0x23643c44815902a 0x1b9c26b86e491b3 0x1e2c26b877e91b7)) (q (w 0xae015836a8f17 0x1e40b6804907d5 0x237e218847291bb 0x126c470c4530ad9) (w 0x12d424d48e3885a 0x239e25985d491cb 0x23a62d981db0b6d 0x23ae14a882f06a1))) (q (q (w 0x69a476c0610dbd 0xf1424d45f38be6 0x2f40ad48ef8942 0x1b1c30448f189b2) (w 0x17743e985ac91e7 0x1b3a47ac57b0fa7 0xeb432e48f79086 0xe6c28248f98756)) (q (w 0x8142e848fb8742 0x125c02483b891fb 0x20d40af48ff8936 0xc3c1a64901852a) (w 0x20b41a649038bc6 0xf3c2a0482d8bce 0x5c1cf8030920b 0x241e28b8558873f)))) (q (q (q (w 0x19d2343c8f30d0d 0xfce1f983630cbe 0x197e20e84190cb9 0x241233ac40711a1) (w 0x23462ac85530402 0x1bda479c10d02b5 0x11e2484c6d902e6 0x10c1f3490b8706)) (q (w 0x764017490d8092 0x24461268570921f 0x140241ac8350529 0x1a02489c1c10a36) (w 0x11a436ac5dd0daa 0x245e36785dc922b 0x177436286c70d9d 0x198e33183628d8b))) (q (q (w 0x1a02363c54f0b65 0x32c48a46818d22 0x245630086d68d9f 0x18fa48cc5dd05da) (w 0xa5436b863f8cb6 0x2fc15b865b8bba 0x11bc01084729237 0xf9c00e83e2923b)) (q (w 0x248631f8298923f 0x248e48e838d08dd 0x24961f1891f071d 0x137a493c0cb02b5) (w 0x13e2494c3cf0796 0x7442dc492b8a16 0xe2a496c51f0a02 0xe2e27f85010046))))))) (q (q (q (q (q (q (w 0x141a497c3870a0d 0x16ca3ecc4ff0fb2 0x6c1f449318a2e 0x24d62c285d09267) (w 0xd8a49bc11b0919 0xa042cf43638cc2 0x234a330c56d0aee 0x1a443444939831a)) (q (w 0x1a4609884a08d13 0xa5248ac9150bb9 0x12dc2e8493b8196 0x245648a82e8927b) (w 0x122a49fc4c10ba1 0x174247bc5dd11ee 0xe0c2374941903e 0x251628b85529287))) (q (q (w 0x5724a3c06302b9 0x16da42bc06310ae 0x17943e64949858a 0x1f1626a87c48f9b) (w 0x242bc4db10ad 0x17dc00045f58bea 0x17be2f780008bef 0x69a000c5f10001)) (q (w 0x18540d345f18c26 0x69e30c81a68c27 0x177230ac6d70bb9 0x1b0434945dd8da6) (w 0x1876360861c8c33 0x184a2f7c6b70bdd 0x1a9434a46138d6e 0x635280008d27)))) (q (q (q (w 0x17d2332c68f0cc9 0x1a3c1b145f58d1e 0x17de32685f686c7 0x1fd22a8c3cb0aa1) (w 0x1364493464d8bc6 0x1a5626c86ce8d1f 0xd8e23e847b06c5 0x150410081a910d9)) (q (w 0x1ff235bc5290d4b 0xd0c2d546c1853a 0x1ae42a485c30d9f 0x245c30188671072) (w 0xbf41a646d38bba 0x155a3fac2c10daf 0xe5440a486d879e 0x249e301864e872b))) (q (q (w 0x12724a5c5f50c65 0xebc492494d8766 0x2546087868e929f 0x23824a9c5350a51) (w 0x11c1dd48e1889a 0x255e1f483e312ab 0x154c2ac82010a81 0x22ee45d893e8a83)) (q (w 0x24c249fc30d0bf1 0x17f41a749598b0e 0x210c48b495b85fe 0x257e433854a92bb) (w 0x1a624b0c0ad0871 0x65c27249638bee 0x259e263840912cb 0x19ea4b4c92706a1))))) (q (q (q (q (w 0x8e40d7467b8bee 0x25b620b857092d7 0x25be28481b10a09 0x145c468497186da) (w 0x146c0fe824492e7 0x14d42a985570bae 0x25d61e18496848b 0x25de25884df0862)) (q (w 0x25e63f285ff02b5 0x6ba4bdc6590699 0xfa24bec2cd05a6 0xeec0238003071e) (w 0x260622785d492ff 0x6ba407c80f0b89 0xdbc47c4983847e 0x15e42ae436f86ea))) (q (q (w 0x258c276437589d6 0x261606a800892c7 0x205218dc31b035d 0x22f240ac5310a5e) (w 0x163c2e849878b1e 0x262e28b838a9313 0x15324c6c41708e5 0x263e1a885fd8bfa)) (q (w 0x122a2fec5fd069d 0x11e24c8c10f0952 0x34c239401d803a 0x132c266836a9327) (w 0x265611d81ae899b 0x29c21e49978482 0x14ca4ccc47708de 0x146427f45338d46)))) (q (q (q (w 0x13ac2af46a386fe 0xe741cd855289d7 0x155c1d085549337 0x267e0698476933b) (w 0x9ee2d7827b0b01 0x14124d0c4290ad9 0x162c4d041c18382 0x9ee13d85a89343)) (q (w 0x15ba4d1c0d908ed 0xef41ec49a58b1a 0xafc0d343bd877e 0xd9428c8540934f) (w 0x26ae1e383b89353 0x10824d6c0a70011 0x2762af855d013a 0xdaa210c69709d9))) (q (q (w 0xdfc237455d8d46 0x26c601985ea935f 0x26ce283839d0a01 0xdaa1c4c38908ed) (w 0x193c1a849b58702 0x1274055843a936f 0x8c415f864c9373 0x26f617f86ca9377)) (q (w 0x11924dfc0c911f1 0x8c41a549c186e6 0x15fc2be8815057e 0x151a4e1c5c70b8a) (w 0x26621f7c3ef0a5e 0x26624e2c3670736 0x12724e3c36706fe 0x10ec00380ab0772)))))) (q (q (q (q (q (w 0x27c05a43b991fe 0xd3204fc105020e 0xdaa354c7d30d52 0x16d225ec4bd0972) (w 0x37c1c449c98af2 0x273606f84769397 0x140427f80230389 0x24b42dc829f139f)) (q (w 0x30c235429f8a02 0x14841b549d1883e 0x275628e84fe93a7 0x22da4ebc0e30711) (w 0x145c49889d988a6 0xd9c29088b693b7 0x26e64dc849693bb 0x16e24efc283035d))) (q (q (w 0xbfc1a649e185aa 0x279617f834e93c7 0x7c0e882a10389 0xa9a0e8c4770a06) (w 0xb0c2da42a1849a 0xe8445b45038b22 0x142427d49e786ce 0xb0c2db49e98b66)) (q (w 0xb1e16385b893d7 0x137a4f6c591035d 0x15324f7c3c3078a 0x6ac2ce495b92b6) (w 0x106c4e049f18a4e 0x16244f546d58daa 0x27ae40685c49383 0x2a414d82f304d1)))) (q (q (q (w 0x56a179c57104fa 0xf241b549f38176 0x27de16485b693eb 0x15ba4fcc5370ba5) (w 0x13fa4b0c56d12c2 0xebc4dc49fb8706 0xe143ed847693fb 0xd9c2c788c48fb7)) (q (w 0x261e4c3836a93ff 0x16ca4fec36913f9 0x26241b54a018742 0x12f424e4989906e) (w 0xd9c1bc89989407 0x281e2bd85c4940b 0x17e2405c3211015 0x57a504c22d0462))) (q (q (w 0x26342454a0b8196 0x283e2c3856c941b 0xf1c2a94a118852 0xfde1fb88889427) (w 0xff4444c5210a81 0xff44564a1586d6 0x286621a8472942f 0x23820eac1d50ab1)) (q (w 0x25541f44a1b89e2 0x255a4aac3831036 0xf1c3524a1d86f2 0x9a2352c52907ce) (w 0x284c2a04a1f84fe 0x22ce1e288b29427 0x223a510c42f0935 0x70c4974a2384ae))))) (q (q (q (q (w 0x28961c38504925f 0x29c4a14a278386 0x1a72514c38308ee 0x6ba515c3690a6a) (w 0xb5c2dc4a2d8a6e 0x2752517c51f05af 0xf2c1b549d586f6 0x28ce1b4853e9463)) (q (w 0x153251ac37d07d1 0xde42374a378a16 0x16da51dc4311473 0x114c1b54a3d8b22) (w 0x29061ad85b8947f 0x1752521c0bb1201 0x16342e94a458b1a 0x260e11c8982948f))) (q (q (w 0x25f2524c60105d5 0xb4c2dc4a4b8a6e 0x293e21388fe949b 0x174a528c4b31135) (w 0x4442454a538402 0x26b600f89ac94ab 0x79252bc38508ed 0x1d4252cc5f10c3a)) (q (w 0x144440a4a5b8582 0x45c2fb45118a1e 0xc241a64a5d8226 0x8842f84a5f8576) (w 0x4642fa4a61843a 0x130c1b54119822a 0x299626f8a63898e 0x299e17c82b90699)))) (q (q (q (w 0x69a44ec4cb1139 0x1752534c21d0442 0x100c2724a6b84fe 0xc6e18f831a94db) (w 0x98e13185890add 0x162537c1fd0aad 0x1660a281470406 0x80e08784d502b9)) (q (w 0x126a538c07b07cd 0x27642d94a73906e 0x22dc4f888c493b3 0x176c158888e916f) (w 0x223a4f8c2fd111f 0xac44754a75849a 0x29de418835091d7 0x128424e844d13e9))) (q (q (w 0x15b4140826893eb 0x21ac1f44a798aee 0x29ee0fd81ae90d7 0x15da418c8310699) (w 0xa042bb4a7d8862 0x21f253fc4310ada 0x9a42bb4a8183de 0x23aa541c43114fe)) (q (w 0x221c41848eb8bb6 0x21743af48318bb6 0x29de1588a76950b 0x13fc28381d30389) (w 0xbf40c0834e950f 0x223e12b888e9513 0x27d2545c3830a0d 0xfac1f389f58736)))))))) (q (q (q (q (q (q (q (w 0x2a3e1bf836a951b 0x21f2548c383150d 0x1b820dac1bd036a 0x18742f841bd8452) (w 0x2a5635785609527 0xa4a54bc62b0425 0xe0c23b4a9984ae 0x2a76453836a9537)) (q (w 0xb6254fc39d08ed 0x16dc474828306be 0x11602281e886bf 0x12720f4c22513c9) (w 0x1a46348843b089a 0xfa221dc44d0875 0xff61fe8541073a 0xd9c25b898114e5))) (q (q (w 0x176c05f8a769303 0x130c09b4aa18306 0x2a962718aa389ce 0xfaa553c3c507cd) (w 0xdec40f4aa98776 0x27c612b89f09557 0x2282556c55b09e9 0xe741c748a18bb6)) (q (w 0xd443e388a2955f 0x1f1e2ed82c10902 0x1b72451c5210aa5 0x1b92558c06500e6) (w 0x2ac6558873100c2 0x2192559c3f10a99 0x89c32b4ab580e6 0x2ae60658466956f)))) (q (q (q (w 0x1d5c398810d0e35 0x1cec08687249577 0x32c4804abd8ec2 0x2afe2f487b29203) (w 0x1cba560c2270ecd 0x1882561c76700e6 0x113421e4ac58bea 0x10cc2384ac78926)) (q (w 0x2b2e22684389593 0x16662cc88950b35 0x6ba44ac6750ab1 0x225c3c04acd859a) (w 0x2b462bd87a8959f 0x1bc637a857b0de1 0x2b4e27188d3099d 0x197a56ac5850ba5))) (q (q (w 0x14fa56bc3ad0756 0x2b662ea85d3079e 0x133a4b6c57912d9 0x138c56dc36506ce) (w 0x171c28885ae95bb 0x39256fc8390d76 0xdaa570c473123a 0xe52204c409081e)) (q (w 0x7cc0e58279077e 0x15242e185c10a8e 0x238426f43958bc2 0xa1c13e856e877f) (w 0x2b8e28585488b83 0x139a279c56709e5 0x19d44d44ae58342 0x207c2eb49a986ce))))) (q (q (q (q (w 0x2ba628b855495cf 0x137a099c0490265 0x10441b54aeb8cea 0x2664002838c8823) (w 0x202410b4999887a 0x2bb628e836a9013 0xcba152c2a508ed 0x255a196c32d035a)) (q (w 0x634273432f878a 0x1d8c24086fc95df 0xb1616285b895e3 0x234c27183a1147d) (w 0x28fe2db85b909ce 0xa042b480ad04dd 0xd9c1b484148ad3 0x11bc1ce892295e7))) (q (q (w 0x2bde1d184e695eb 0x2be620084131561 0x1b321fec36507f9 0x5c44f94afb8a46) (w 0x2bf61ce85b893e7 0x180c35c4aff88de 0x43438a4b018f9a 0x2c1625a84e29607)) (q (w 0x1d12583c0b1020d 0x16541b54b0980e6 0x16dc22984e29617 0x15461008550961b) (w 0x1d32055c0ab158d 0x162c49e4ac7866a 0x27962f189e4927b 0x281a49bc4d5126d)))) (q (q (q (w 0x136455c4a078bbe 0x264626a89909573 0x1fba4a3c4db128d 0x13644e847ef89aa) (w 0x297e2ef8a5e93a3 0x1b52505c4d91415 0x5fc4f846d589a6 0x2bee0d48afa93e3)) (q (w 0x23d2580c5e51601 0xd944a748f58bbe 0x27ae2f189ea929f 0x1b4a4adc5e112b5) (w 0xc03f46d38bbe 0x14076407d80fa 0x17841f7407f81d2 0x3b62f181e881d3))) (q (q (w 0x720f4c5e31379 0xc3c4f5401d8032 0x26f634c84ee87df 0x2c3e3c283730f49) (w 0x14ae28089b30a55 0x2c463d2850b0f71 0xda4226841509bd 0x142c3da4b1386ce)) (q (w 0x142c3d54b158f42 0x6ba58cc79d162f 0x15ec3c84b1b8502 0x204c2e24b1d8f1a) (w 0xc61d280309027 0x2c7e29b859913f1 0x15e29e80570411 0x1eba104c44f0b39)))))) (q (q (q (q (q (w 0x22da29ec7b30af6 0x142c2d5459d88a6 0x2c86218856c916f 0x1272591c4311239) (w 0x16642e941298252 0x2c962848ab28b33 0x2b642cc8a330b35 0x2c9e1d085b89467)) (q (w 0x281a594c2290db9 0x1712362c5df0d8a 0x1b0c4b6c48b12da 0x2cae3f286030d12) (w 0x2054288847d0b51 0x2fc3e845118bbe 0x16d23e8c2b70902 0x95c14a42d385a6))) (q (q (w 0x16d41698acc965b 0x1f9433883de85a7 0x28a65148008959b 0x2cbe237849107c5) (w 0x60418782330bf9 0x23f42ea45fd8bb6 0x1dec0dd874491fb 0x16d42e585549663)) (q (w 0x172e29a8ae68b6b 0x14842db858f06d6 0x43438f4b338b72 0x2cde0ae87ef166b) (w 0x2cca4e7c517139d 0x4343914b399016 0x182432182e91677 0x46c59a4b3d966e)))) (q (q (q (w 0x8fc29185b4966b 0x292c2dacb331672 0x2cce40f84e29497 0x16cc2c785c915d5) (w 0x25f64be85b49673 0x15542d8c5b113f1 0x25f419082390b6a 0x95c3af45b59496)) (q (w 0x32c05d870292fb 0x192e0dd864a93f3 0x292e088811b0e25 0x1d6259fc10f0e2d) (w 0x1d6637e872d017a 0x27e437d80bd0e8d 0x2ec38349f98e72 0x2a5c30a4b418376))) (q (q (w 0x1d440dd87a2952f 0x2d1620285589687 0x20825a3c39d1041 0xed457a4b498736) (w 0x15c427e80a50012 0x114c4708b231042 0x237c4548b4706d6 0x23be218849b11de)) (q (w 0x2a0257ac0cb052d 0x2c8e10b8213006e 0xd3a5a3c10d13e5 0x5e41a64b4b844e) (w 0x95414c4b4d8562 0x2d3e06b800884ab 0x2ada5a8c6871321 0x18432b4b5382ea))))) (q (q (q (q (w 0xdcc3ce4b55844a 0x1eec3b84b5787ba 0x6ec3ce4b59913e 0x2d7610b874d16b7) (w 0x2d7e3d6864d0edd 0x2d862f485e70f61 0x2d8e38381790e6d 0x11ca4b4c2b312d1)) (q (w 0xdcc1ee4b65814a 0x2da60c484e696cf 0x2dae08d806102b9 0x24fa399c0610e65) (w 0xdc0f2493f8612 0x170a5b6c213042e 0x26b22d2c5490b4a 0xed41f349ad876a))) (q (q (w 0x17aa5b8c07516df 0x184c2994b73822e 0x2dd620985568a67 0x139a524ca490c29) (w 0x130c2044b778806 0x28525bcc4e709c6 0x8cc5594b7b895e 0x2dfe4ac867496fb)) (q (w 0x25b641c884312d9 0x12d45c0c19909c5 0x2e161fa894e9707 0x2e1e2c482cd0b6d) (w 0x17aa5c4c40909cd 0x267441b4b8b818e 0x2e3e09b84de971b 0x13a2223c4470b05)))) (q (q (q (w 0x148444a45838826 0x2e4e2c285d49723 0xa4a5cac5e5116d 0x2dca5cbc2b50366) (w 0x2e662f88b738226 0x93a5c5c0c11715 0x7840f181b90366 0x157c22385629737)) (q (w 0x17e430c86b509da 0x2e760d984478be2 0x2e7e03680670be9 0x9a25d0c1e10425) (w 0x162c2ea4ba3815a 0x15241cb8514974b 0x7ce0f981f70a96 0x259228ac18b0b05))) (q (q (w 0x18440b04ba78826 0x2ea625984e28c23 0x16da5d5c4c909c5 0x1f9c10a4bad85aa) (w 0x156429c89d2975f 0x102c20845398aae 0x2674573440b8a72 0x33e06780088823)) (q (w 0x1602130c2611349 0x112e2d585af0896 0x259229cc22703d1 0x1cc3f74581896a) (w 0x22be457836a92cb 0x137a292c52506d5 0x1b3c57149a5964e 0x23fa367c5e70a16))))))) (q (q (q (q (q (q (w 0x103c40f49d3889e 0x2ece0ce84e29763 0x97a5dac2b30e29 0x894445425f9296) (w 0x2d1628d8b449297 0x4862f786050241 0x18160af87e70431 0x18223f3c5f514d1)) (q (w 0x26412f496d92da 0x2ede065874c84bf 0x1a3a5dcc22f06a1 0x1a325ddc0cb106a) (w 0xc3c38d468d80c2 0x2efe15585f0977b 0x4825e0c0730ef9 0x2ba2090c06900de))) (q (q (w 0x1c8a574c20503fa 0x8ec2054bc3861e 0x1a36112868c8817 0x18862fa862103c9) (w 0xba5e2c0610db5 0x148c0d7402f874a 0x17fc505874c874b 0x2f260368118978f)) (q (w 0x15625e5c2b30f55 0x2f3620285230482 0x1bea584cb090e55 0x1bfa52dc88714b6) (w 0x57a452c887114a 0x2f4605e8bcf80e6 0x1aaa5e9c2270d95 0xacc36f46ab8376)))) (q (q (q (w 0x265c2ac4bd58de6 0x12e02589aa932f 0x26ae392830f0f65 0x1bb25ebc2ff0f59) (w 0x46c4bc4bd980c2 0x6ec4048b6697b7 0x2f7612689149013 0x2f7e3bc81110e35)) (q (w 0x269a5b5cb6b0dd9 0x8343f749a7973e 0x1f940f48a490bfe 0x29825f0c11b05fe) (w 0x145c2dc4be396e6 0x2f9e065878897cb 0x1e1e3c380cb0e91 0xdda5f4c2cf035d))) (q (q (w 0x43c39143938726 0x2fb628d855897d7 0x4025f7c2fd0db5 0x89c4b44bf18162) (w 0x9045a24bf38bce 0x189631282988483 0x93a5a2c5e317c1 0x17a45e94be183c2)) (q (w 0x2fd612b891497a7 0xb3e16785890b6d 0x3fa5fbc2270f4d 0x2ed43934bf988aa) (w 0x1d141598782976b 0x95c20d856297f7 0x155410286cc8ac7 0x15bc05687fc97fb))))) (q (q (q (q (w 0x47c2fa4bff8ada 0x105c24f411d823a 0x127e1908b1e823f 0x1eb43d385b50f55) (w 0x1d7c5b587389803 0x1e9c45b87aa96d7 0xc7456c48b78f3a 0x8a43764c03835a)) (q (w 0x2ca439d4c058f4e 0x6ac0d682469653 0x1d5c039872c980f 0x6f60de87609813) (w 0x302e3bf82290dc9 0x1d02606c10d128d 0x43436d4b039606 0x2af41148c0f8dc2))) (q (q (w 0x2dae5b587949823 0x304e3cc811b0ec5 0xd8260ac0610dc1 0x25e20cac195046e) (w 0x127a11bcab51576 0xf14026449f835a 0x306618d8360982f 0x1e6a0cac31f0329)) (q (w 0x52a60dc7650236 0x1f7c5b54c1d8212 0x1ba408d86e0983f 0x30860af815b00c2) (w 0x206a611c1270931 0x1f5c4a189c7135a 0x14ac1c189fb0fb2 0x1f6630188728faf)))) (q (q (q (w 0x1cc604811b0ef1 0x2b62439c15f02b6 0x142c3ec49ad94a6 0x166c29d89d294a7) (w 0x9ba29dc5d50bae 0x146c366426f8502 0x30622cdc1a9047e 0x43c3ad46cd8322)) (q (w 0x145c1624c198e2e 0x309601181c6858b 0x309e47987c50e3d 0xf9a3fdc7fb0429) (w 0x7740184c29904e 0x2d9e26b8b668063 0x127a5bec5e916f9 0x17a43f1449f8b6a))) (q (q (w 0x2b8e2f28ae28fc7 0x2c7a45dc4c11175 0x13644804b1f835a 0x2e461b38b909203) (w 0x2f42615c18f16f1 0x5ec3464bd189ae 0x2d560bd8b548d1b 0x2d5a608cc111651)) (q (w 0x6940f944d189a2 0x7ce26d8ab4834b 0x270a269c4d31599 0x162c45d49c38bd2) (w 0x252e2f3894a9177 0x1c224b4c5e712d1 0x120436c4ab58902 0x12cc26f4acd8de6)))))) (q (q (q (q (q (w 0x30b605e88f296af 0x30be3ad84a90e2d 0x1c12618c4af0ce9 0x30ce39a86e902ee) (w 0x80a61ac1770db5 0x1ca461bc06102e6 0x30e639f86f50f36 0x1c92484c9090df1)) (q (w 0x30d261dc73b02e2 0x2d9a61ac90902e2 0x2ad43c44c3d87e2 0x30fe3ef8b36956b) (w 0x16aa61dcc3b0e15 0x8a43754c4195a2 0x2dbc0044c438f3e 0x2acc2a6877d07da))) (q (q (w 0x20541ca4ab38a16 0x2a6c0e987d6872b 0x125a0e9c9fb1516 0x43417447d78862) (w 0x10225b7c30513f7 0x5c438448cf919e 0x210c2458794988b 0x26be4d7836a988f)) (q (w 0x12c4624c9a906d5 0x1841014c4b895e 0x80e3ad87170dc2 0x2424389817d0db9) (w 0x80c3964909986a 0x30d606e86308407 0x1dba501c1271405 0x2f6c3bc4c4d866a)))) (q (q (q (w 0xcf439c4c4f8eae 0x314e214857098a3 0x15da62ac4bf0935 0x2832132c265086e) (w 0x283605b87e50d12 0x2ee216ec92705b9 0x254c1b54927857e 0xd941e385289773)) (q (w 0x1aa262bc95707c6 0x2e32354c6030c9e 0xa0453545cf8b9e 0x2e361fb83e294d7) (w 0x17b262cc1ed0c5d 0x2dc22f6c0490086 0x13643c44b71880a 0x15e196805689b3))) (q (q (w 0xcb647e83290ba9 0xcf426cc4d90e71 0x317646a878898b7 0x317e3dc87c70e21) (w 0x316c071c0e314ad 0x11dc21389b498b7 0x136c3be49b5923a 0x1ce40bd86ec89b7)) (q (w 0x136e26d873898c3 0x136a631c1790e01 0x1e5262dc33d18b6 0x2226ac73909aa) (w 0x16e43304c5b98b6 0x23bc24d88e30966 0x4dc1f148ef8862 0x314e2c58c5298cb))))) (q (q (q (q (w 0x3192633c04707d1 0x263a632c42908da 0x31a62ed850b0582 0x137a635c5871189) (w 0x10a42394c6d903e 0x1b82638c13718df 0x1f2e1a687cb17de 0x1a4600381310d21)) (q (w 0x109c125c24b092d 0x136461a8c5a97df 0x81429d4c3589aa 0x109c34e853f035a) (w 0x243229dc4b311fe 0x216424e8427026e 0x316e61a83b509b2 0x136409b88ad06d5))) (q (q (w 0x12bc2588c35076a 0xecc24b4c3598b6 0x30d661a84da98b7 0x1352639c45101fd) (w 0x4ac5104c35986a 0x288609686168257 0x30d23e5c5db0f95 0xf3c35b4c35867a)) (q (w 0x14a662b83790a52 0x312a35bc12d1299 0x11c514494d8966 0x316c47f4c7587d2) (w 0x1c6c5b7875698b7 0x109c09b4c778e62 0x31ee214894298f3 0x176c5114c7d826e)))) (q (q (q (w 0x176c40685c29447 0x25d64ba88fe901b 0x19d434e89290a75 0x1a7661a874c8a77) (w 0x137a63fc0bb0e11 0x137c63c84db0496 0x1a42640c4d909b6 0x8cc4c74691876a)) (q (w 0x320664084d49907 0x32161fa88bb026d 0x92c4ba4c878802 0x28a2125c43109be) (w 0x322640d89550762 0xe9c43080150389 0x2cba0e2c5190a0a 0x12bc26d836b06f2))) (q (q (w 0xdaa430cc810962 0x207426d4a3b9476 0x136626c88611902 0xa1c07e81d905b1) (w 0x29041d385b90b66 0x139c61a837b0a3a 0x206c1e2895481fb 0x135226dc529074f)) (q (w 0x167446244d589b2 0x3dc30d8ada89b3 0x59426a45298326 0x1c9c3ee87628b3b) (w 0x1f743ae47b58f6a 0x61c0b787a10e42 0x1e8626a818d0ede 0x257a430c1bb0fe5))))))))) (q (q (q (q (q (q (q (q (w 0x1bc432a83f10466 0x176c416834d159e 0x2cbe0c086d892bf 0x20b2577caef09a9) (w 0x32060b7830f15a2 0x19dc276809d0f51 0x168c285860f0c32 0x183e2ed8c40813b)) (q (w 0x137a30cc1630935 0x2df437846779156 0x257c40685a3159e 0x168e26a818b02de) (w 0x186626a861908e5 0x23fa406c6771195 0x1f1a4afc369085a 0x135c3c247c78466))) (q (q (w 0x322e5ad87f29883 0x62452d85db116d 0x1d3245bcc3509aa 0x15e42b7824d1916) (w 0x194c31a86bb116e 0x13c444f83510c9e 0x176c1e284db1036 0x296c0c5816f101a)) (q (w 0x136e61a84d50312 0x255426784f1077d 0x203426a818709b6 0x5fc0c186da877f) (w 0xefe1df84e689b7 0x1dbc406c33709a9 0x240a1dfc3bf116f 0x30d40b7818914b6)))) (q (q (q (w 0xefc3d5495589aa 0x21843cf43bf903e 0xefc26f48618e9e 0x2f0e5e189ea877f) (w 0x128c3d68ad195a2 0x1dbc52d818702de 0x30d426a8189031a 0x1dba1dfc3bf09be)) (q (w 0xefc2734c8b866e 0x28621dfcc6d0f56 0x323626a8a1981b6 0x1ecc3cb84a915a1) (w 0x1c9437781810e4a 0x2cbe59786f6991f 0x1bc437a83ef0db5 0x317433b83be8de3))) (q (q (w 0x209a1dfc4df1156 0x209e26a83e7123e 0x11da648c59d0935 0x324e26a837f02d2) (w 0xefc46583651439 0x171250ec8d50f12 0x2acc3d989ab0a7a 0x194432a883910ce)) (q (w 0x1bca559c5db06a2 0x5a454f4c958de2 0x2aca64cc4d5192f 0x11cc4da86f10866) (w 0x1e743d5889f11de 0xd940b2816902d6 0x296c0c5818702de 0x13c461a84d50312))))) (q (q (q (q (w 0xb6c5ab8c9911a2 0x2bbc3b784d50312 0x137c64984a3186a 0x11c20b2c3bf143a) (w 0x8cc63442db8702 0x5960b284e691df 0x31043c849b591b2 0x1c7426b871a9567)) (q (w 0x194456f865295df 0x20b4481857d0afe 0x15f62ed848102fe 0x1e063c684d70f01) (w 0x194c35d88a10f11 0x296c0b785db069a 0x1c2461a818d0ede 0x1b6a3c6c4d50312))) (q (q (w 0xc3c38a872110d2 0xff4284805d0f1a 0x5bc0b288d11352 0x1dbc52d818b030e) (w 0x12cc61a8189031a 0xefc26a89b5143a 0x1bd443487a48f1b 0xff43c6805d0ea6)) (q (w 0x5bc4da83bf1352 0x6343b78a5b0316 0x12cc61a84d50312 0x5ac1f4478d943a) (w 0xefc26a837b105b 0x2fc3c44869936a 0x5bc12688eb15bf 0x310626a818d0ede)))) (q (q (q (w 0x15d421b8491104d 0x27ac2bc889f1882 0x1dbc52d818b02de 0x1c242518c35031a) (w 0x59443484f10f1a 0x13540c48a1d136a 0x1c743e38720886f 0x61c0b7830f1356)) (q (w 0x15d626a818d0ede 0x1d1c38a857d0e9d 0x296c0c38165086e 0x128c61a818d0ede) (w 0x1e3426a81890e12 0xc3c2ba86da886f 0x6343b7818b030e 0x59421b857589aa))) (q (q (w 0x13540c4870910d2 0x10de50e84b30f1a 0x1e943d9823318bd 0x10dc3c886f50afb) (w 0x6240b781650f1a 0x13540c6876f0316 0x10de50e84b310d2 0x2fc18781bb1061)) (q (w 0x1d443dc87270f46 0x12cc38484370f1e 0x1dbc0c3816f02ca 0x30d426a8189031a) (w 0x10de26f8869143a 0xefc26a816b07f9 0xefe50e84b3136a 0x14f435d8b151141)))))) (q (q (q (q (q (w 0x27ac329857b163a 0x5bc2ed8575069a 0x6240c6876f14b6 0x1e422bacc3509aa) (w 0x5bc37885750afa 0x1dbc52d818b030e 0x30d426a8189031a 0x1c2443483bf0f56)) (q (w 0x59450e84a30966 0x137c21b84d50312 0xefe05f88ea82cb 0x1d8a0b2c16509cd) (w 0x2a3c41044378676 0x29e22bec8d90aeb 0x10c464684f10676 0x12bc2be84d5186a))) (q (q (w 0x15e44f5457d8962 0x5bc2dc85b30552 0x1bc626a818d0ede 0x1e2c2fe83f10ef9) (w 0xc3c37885090a42 0x2bbc46d8ab306d6 0x128c25884af0afa 0x6343b7818b030e)) (q (w 0x135c3a2457d89aa 0x1c0a2fecc350e8e 0x137a378c70109ae 0x15f60b288cb0afa) (w 0x10a42db87fd0ae5 0x27bc61447038b0e 0x61c61a8703099e 0x32242788c8d09aa)))) (q (q (q (w 0x1c0e0b2857d0fb6 0x1c0c3a3c33b09a9 0x61c0b78bc28e07 0x1e2e26a818d0ede) (w 0x30d43c582b10e99 0x27323c6c18d0ede 0x1e223c7c4d5070a 0x1c0e26f88d50e06)) (q (w 0x1f1e25784b11475 0x15e4154878b0ea5 0x15dc2b685b91882 0xfa42788491073a) (w 0x5ac07e87bd113e 0x62c61a88ab142a 0x12c4251818d0ede 0x13540c48709095e))) (q (q (w 0x15f438187c702ca 0x23a4461856e81fb 0x1e3426a416b8b6e 0x3f607e84de8afb) (w 0x207c0d685210a7d 0x16cc1af82d90ba6 0x634262861b11d2 0x161461a84d50312)) (q (w 0x3f607e816509be 0x12cc4ec8c971155 0x59446c84d51196 0x27c43ab453f81fa) (w 0x17f43c484d7017e 0x14fe29f84de89af 0x155a2fec9ef0775 0xb6429681ad10de))))) (q (q (q (q (w 0x15e441c85b70b8e 0xc3c48189eb0ca2 0x5bc0b28c350bb6 0x6343b7818b0312) (w 0x1c8c3d684a309aa 0x13544ec8523030e 0x203a381c0fd02ca 0x1b7c2bc830f044a)) (q (w 0xac42db87530e2a 0x5bc2ed87030552 0x128c3b7818b030e 0x3f45028c6d0e12) (w 0x13540c4818d0a7e 0x1362381cc3502ca 0x281463687031912 0x59429f80fd0f1e))) (q (q (w 0x20b226cc8d50f12 0x3f44ec88ab073a 0x14fc26c84b309aa 0x5bc1df40fd82ca) (w 0x59626a818d0ede 0x2bea07ec0fd09bd 0x273c28b8501039e 0x3f607e84e6839f)) (q (w 0x23ba1dfc8ab09c9 0x135226cc0fd07da 0x624271453f9396 0x248a3c5c4d50e07) (w 0x1f1e4ac878d8852 0x145c2c982d90b71 0x2e4a2c9c931125a 0x1762407c58506be)))) (q (q (q (w 0x19d42c7835f0d8e 0xd7e27180fd186a 0x28a446e88b318c9 0xfec26a83831286) (w 0x176607e878f09ba 0x2dc2b9830f14e9 0x113422984db0db6 0x1bd409b8a6318e2)) (q (w 0xfec2018c350dbe 0x13643ce457381fa 0x60c3d587a71043 0x13c407e84010ae6) (w 0x232c26a8c8b0bb2 0x100464787b08ae7 0x176607e88cb0806 0x2c44413cad10f55))) (q (q (w 0x176464a8233131e 0x30d42ed8a5b09b6 0x3f4465840307da 0x298c645882d81e2) (w 0x13542b984f503a6 0x3f425183fb0802 0x23244c945739196 0x3f426a85730e12)) (q (w 0x3f426e88191196 0x31f407e45739196 0x208641087aa9063 0x3f426a83e118e1) (w 0x138a434c8cb0ae6 0x12a436d486f831a 0x20b441086e90dea 0x13540b781870bb2))))))) (q (q (q (q (q (q (w 0x296c07e88cb0806 0x20822eccc3501e2 0x176427148218306 0x21a427a81d30ae6) (w 0x176607e88cb0802 0x1c22416c86f09a9 0x176427184d50312 0x17662b9882d0ede)) (q (w 0x1e9a434cc8701f9 0x3f4465886f8802 0x1d7408887a09143 0x13540c387930e42) (w 0x1e8458b88a08f43 0x263c11986ec8f43 0x100c1f685db0f42 0x22840b780fd1196))) (q (q (w 0x1d2c26c86de8f43 0x30d445087a10ea2 0x5bc07e88cb0806 0x1bdc08887dc89b3) (w 0x1bf438286fb0e1a 0x13d40e9874709b2 0x296c465840110d2 0x30d42b985d90f16)) (q (w 0x3f426a818702de 0x1dba26cc57309c6 0x1e242b984d9105a 0x298c27144d991aa) (w 0x23141f08a9a8ae7 0x12a415883ef0af2 0x634392870b0ede 0x5bc26e81870312)))) (q (q (q (w 0x100461a874f07f6 0x23122ecc4d501fa 0x1e8622684531286 0x1e5c2ec89871099) (w 0x1e8427183f507aa 0x3f420083fb026e 0x2a422ecc4d91196 0x1e3c61a883109ea)) (q (w 0x1f763ce878f9196 0x176c38881bb14ed 0x12a42be48318ede 0x20c438487950e46) (w 0x20b43b7878b0466 0x1e84271818702de 0x2dc2bc85d909aa 0x1e3c462844f08e6))) (q (q (w 0x136409b840107f6 0x1bb43ee80fd1196 0x1a7407e88cb0806 0x100409b878f13fe) (w 0x317426c80fd1196 0x19d4213897489b3 0x3f426e87a70afb 0x22ac4ba45d989b2)) (q (w 0x136407e8b490862 0x1e3e45584e28d3b 0xfba3d0c0fd081a 0x102439286ef0302) (w 0x3f425184af096a 0x1ec4159853d09c6 0x1a7461a87a10e9e 0x18621f7c5d909b2))))) (q (q (q (q (w 0x19d43d088ab084e 0x3f41f787b3081a 0xe6c23743ef89b2 0x6343d087a68a7b) (w 0xfbc3b784d909aa 0x14bc255809c87df 0x32042d18a070a1e 0xc3c26c84830c1e)) (q (w 0x1eac26a81870e46 0x20e432786ad0f52 0x219c32986bb0ca2 0x296c39189550caa) (w 0x13540c48187186a 0x209a04ec3ef08b6 0x267c3848a5b09b6 0x12d445584090736))) (q (q (w 0x135461a84a3095e 0x138c34e84d901fa 0x1354645869d013a 0x109c29d409d8f5a) (w 0x27425989750862 0x3f204ec4d901fa 0x2fbc1b543ef903a 0xfbc07e83fb07ea)) (q (w 0x27626c809d07df 0x12cc4558b4913cd 0x164c1b544ab81fa 0x58c24c89ef082a) (w 0x3f461a892308e6 0x62c416878b07de 0x58e26a84ab09c6 0x1b8415882ff1445)))) (q (q (q (w 0x167424e44998db2 0x109c1b583c309c6 0x13d407e89e702c6 0x27426c84ab0496) (w 0x12ac1f084d482c7 0x16e2125c4d9013a 0x2416c853f0a4e 0x174414483290352)) (q (w 0xf2c35b812f15ce 0x1fdc4588987093a 0x25d457984330496 0x61c0c5816306be) (w 0x12ac3c5882d09c6 0x135461a809d07de 0x236404ec4d901fa 0x1364257881702c7))) (q (q (w 0x58a125c0fd0792 0x2892144c0fd10de 0x2a8400485090362 0x20840c1812b12b6) (w 0x1d7c38481370466 0x3f420183ed0dda 0x13540b18a210512 0x2743c4824b09b2)) (q (w 0x30d4406876f0e9a 0x263a194c24b0f16 0x60c550838712de 0xfb42ed82331042) (w 0x2420186f50512 0x288407e81370256 0x13540b1824b09b2 0x2743c487b9056e)))))) (q (q (q (q (q (w 0x22dc61a83290ea6 0x135438183290e22 0x4ae26a833b0496 0x1c3437e84611659) (w 0x176c45c85ad0df6 0x1ed43a84329986a 0x194c31a86bb0652 0x296c3e587890c9e)) (q (w 0x61c0c48109025e 0x138c539876f02de 0x21a42bc844f105a 0xa2409588bd026e) (w 0xfd4200840307f6 0x135461a824b02c6 0x4ae04e84d901fa 0x26ac3d780bf111d))) (q (q (w 0x30d43a7870b0ec2 0x4be26a818702de 0x1264119897d02c9 0x2743c48709017e) (w 0x30d43d4874d02de 0x1ca405f89f082cb 0x1d4c38887650f6e 0x13540c3812f02ca)) (q (w 0x4be61a809d0f12 0x32420b2c8ab12bd 0x136426e8137085a 0x2074271424b81fa) (w 0x136407e824b0513 0x100c200812e8497 0x4be0b1824b01fa 0x92e07e828909b1)))) (q (q (q (w 0x58a097c163025e 0x1dbc0c681638496 0x4be3a384d5025e 0x1dbc26b880f0f01) (w 0x30d40c3818d15de 0x4bc259812b09aa 0x138c04e86f109b2 0x27626c812f0966)) (q (w 0xfd420083fb130d 0x1364259812b01fa 0x3f43a3809c81fb 0x6240b1409d825e) (w 0x2f8204ec4d5013a 0xa1405a40fd83c6 0x2cba05ac0ff020a 0x2e6c14b412b89b6))) (q (q (w 0x58e4528742825f 0x92e2f285df0f65 0x311a144c3c5076d 0xc143914329813a) (w 0xede03186da86bf 0xf2e2ef85e10f61 0xfbe0bd81750db5 0x1c8c230cc450e71)) (q (w 0x219403186e88933 0x274627809d17b6 0x27408d848a8957 0x135e3e2868709ab) (w 0x2dc42384ab0e71 0x23445318a9f0a42 0x5bc26e8199032e 0x2dc20b84d689b3))))) (q (q (q (q (w 0x2a7c39f879b08de 0x5bc26c8a63073a 0x128c33a84e711a2 0x1cc35544d78986) (w 0x27439c874d0f3a 0x2dc4c6832889b3 0x1c240bf87228653 0x1cd40ba871e89b7)) (q (w 0x1bfc0b8872e8a1f 0x5d4391453b8e32 0x14ee29d853f8e72 0x164e5318187100d) (w 0x167604e8bdd1655 0x128c39185a38222 0x17663b7879505fe 0x1eb42ec85e30edd))) (q (q (w 0x25b22c9c3370b26 0x5d459e8965049a 0x292c39c872300e6 0x1df404e85e305fe) (w 0x1e543b785930946 0xc142ef859c8bb3 0x176e52587230f56 0x122e2458c1f0d15)) (q (w 0x5bc0d08923082e 0x1f1c33a8ad312e6 0x2b6c16f8a4b0bb6 0x2742c985d90946) (w 0x135a2ecc7ad0f2a 0x2ec3e044d785be 0x17622edc09d169a 0x7a226bc59309ae)))) (q (q (q (w 0x162449841e9813a 0x17664ae84d48b27 0x2740dd86270431 0x18661e4886c8c1f) (w 0x1dba163c523058d 0x270a2cec59d05fe 0x1eac17f8a630722 0x444391876f0f4e)) (q (w 0x245c2ce86591072 0x2741e584a30c2a 0x168a1c8c79509ae 0x135439c45a3860a) (w 0x10541cd846f082e 0x131c0cc84e70812 0x168c39184c3066e 0xf2c25189171086))) (q (q (w 0x1e5404e839109ae 0x189e21a82688723 0xad615a81b7052d 0x130c2638aed0b65) (w 0xbfc2e285790d3b 0x168c41c876f0e46 0x2741c884a3122e 0x61c50084e68d5b)) (q (w 0xbfc2e28579118a 0x46c3b787230e72 0x128c2d183910b3a 0x135c35689171072) (w 0x159427f459d813a 0x298c4d7851d06fe 0x204c26a45a38d3a 0x248c46284170af2)))))))) (q (q (q (q (q (q (q (w 0x1ab62518adb0e72 0x15dc35bc0a50d81 0x1dc2360c47315fe 0x1674378c5e10bc6) (w 0x15940e8459d89ae 0x74628e837f164e 0x24422b2c3370b39 0x11845698b3d089a)) (q (w 0x1ce42db8bad06b6 0x5bc61f4461813a 0x114c2e28ad30d92 0x1cc39184610af2) (w 0x27439c84a30efa 0x16741c8856506be 0x26bc0e884e688c3 0x131c0cc8a630d3a))) (q (q (w 0xe442ce84610986 0x16cc27e856c83a3 0x15bc166862688c3 0x16764a485b70ada) (w 0x1ce21afc35f0d59 0x298c36084170bb2 0xb7c25184f106be 0x135c0e885650722)) (q (w 0x66427341d1813a 0xe462f087a686bf 0x11ba0e8c4d703a2 0x113422984d788c2) (w 0x1eb40e887948acb 0x92e12587b883a3 0x1ce22ecc5df0f55 0xdfc40f462792ca)))) (q (q (q (w 0x5a6273816908ee 0x1a7604e8a550e45 0x286423980e114f1 0x245c421869c81c3) (w 0x1ab63ca869d813a 0x13c407086c1882e 0x132416f84a302d2 0x744260867503a2)) (q (w 0x1b0636089ae82d3 0x1e5c374850b16f9 0x1a9c3cc876b0f26 0x105c04e86030d3a) (w 0x1df436084f101c2 0x1ba2070c2df0316 0x19643b5871f1512 0x2d6404e86150d3a))) (q (q (w 0x1b061cd846f082e 0x38607084e70812 0x1b265b4839b133d 0x1314251816901c1) (w 0x744264881f0982 0x1cd40398b3681c3 0x5bc3f285ff0c4e 0x5a63be809d100e)) (q (w 0xdfc28282a50389 0x283425541c58a32 0xb7c3bc8bdf0e62 0x5a440f42a5813a) (w 0x5a607081d10992 0x1ce423980b7184d 0x1f942ff869d082e 0x1fd438f4505813a))))) (q (q (q (q (w 0x14143cc87050ed6 0x189e04e86150cb2 0x2424386c40f09cd 0x251a313c62702de) (w 0x17fc39a86e9166a 0x141604e87e50a0a 0x67427342a5854a 0x5ec3724747881e)) (q (w 0x139a3c0c7670e62 0x1d1c152816f0d82 0x128c07081690c4e 0x3860e884c9103e) (w 0x5a63b785e70f55 0xa964298b610ee1 0x382313c3810fd9 0x27430140e182d2))) (q (q (w 0x29e405285768d83 0x18f40ad478b88e6 0x34407f47a1813a 0x1ad422540af815e) (w 0x1ad615d85f08897 0x5aa3d7c2270695 0x139c294856f053a 0x14741d08a9f09e2)) (q (w 0x16142d9861b103e 0x3860e880e102d7 0x130440f86750389 0x742294c1d1053b) (w 0x292c24547b5903e 0xbb2245c09d05be 0x122c3ca47b79022 0x5bc0c681a10917)))) (q (q (q (w 0x15b420b87b5100e 0x384251852909e2 0x15c406882688a53 0x17943d347c188e6) (w 0x105c35687cb8f56 0x634273839b08de 0x1f0405280e48d5b 0x1f06239891d0ae2)) (q (w 0x1cd459a80730c21 0x1f2c04e869d0ef2 0x13c41bf8477016e 0x105c21a82690ade) (w 0x184660182df0f82 0x184234ec9af09e1 0x14a43da86ad066a 0x14a607081d10946))) (q (q (w 0x14a629484c903a1 0x1862308c33701c1 0x16342c5836b1306 0x1ab607081d10a52) (w 0x13c43c584170915 0x201c0e2816f0342 0x128c30886ad0cea 0x3840e885290b16)) (q (w 0xcd407041c585be 0x1a743c541c5838a 0x27452588f68917 0x14140b986e88d3b) (w 0x17fc5a387050e8e 0x1c7c39a87490fca 0x141604e869d0ef2 0x1a7639e85e50e75)))))) (q (q (q (q (q (w 0x122c20b87cb0a09 0x1ed419a836505be 0x38425181c50c22 0x13240e885290b16) (w 0x68438641c583a2 0x1e8c2f2879e8917 0x9a43fe8b068a0b 0x184605d87a08a53)) (q (w 0x13f41b5844d08dd 0x2b5427883cf0a3a 0x16cc474859d1016 0xb7c07081c50b0a) (w 0x1fa43b840e183a2 0x13c428f82d2838b 0xcd43a441d1835e 0xf3e04e86ca85a7))) (q (q (w 0x211c3dc85e70ee9 0x1ab65de87848b3b 0x27448b832912f1 0x1dba194c73917d6) (w 0xcec194453f8a7e 0xcec29f43298b3a 0x384251875f0652 0x1c361f8898e8653)) (q (w 0x1d7a194c3290f29 0x2644391478b81c2 0x27439c89171086 0x92e1e5824a8f6b) (w 0xf2e38d81710e01 0xca43e0c3330f15 0xcec3da87ac8653 0x1c123dac923082e)))) (q (q (q (w 0x1ba4481819d0562 0x1b2c30182250c9e 0x1c7c3b58749061e 0x2b4c0b787b50f36) (w 0x1d7c19c809d0f8e 0x3843e3867512e6 0x1eb2365cadb0652 0x1daa3dac76f0bc6)) (q (w 0x1b2a3eec79b0bc6 0x2d4410146cb8f6a 0x1d6c3b287170e5a 0x1c6c4c887308407) (w 0x1c8c4c887388fd3 0x68419982028fdb 0x248c20b86cb066e 0x19d4569897302de))) (q (q (w 0xca456d80e10f8e 0x1e9c59285b28407 0x219c2e285790dda 0xd3c32886551072) (w 0x1c8c5ac876f061e 0x5bc32ac77d0de2 0x1eb2365c18b0f5a 0x43c2ed46558caa)) (q (w 0x1c0439887450d5a 0x1d3a356c7670e36 0x2d2c481870b0562 0x15e426b47f5861e) (w 0x20e43f685c5082e 0x1fd432786510d0a 0xac455b44d7861e 0x1c9437b80730176))))) (q (q (q (q (w 0x27426b87130e2a 0x1eb437886ad0ede 0x1d7c32a819d0672 0x80c07084a30d96) (w 0x135e3ca832902de 0x1eb404e86f1122d 0x195619d875e8ca3 0x1eb43f688430ca1)) (q (w 0x1e5449184170caa 0x80c56d80e109ae 0x15962b28c6a89af 0x210c23784170fd9) (w 0x57442b860906da 0x1bb439c83f1021e 0x274558816f0f4e 0x1e543d6877d0e46))) (q (q (w 0x2b4c26b89390342 0x2b6c1018565099e 0x6ec36f42038652 0x131c62443298dd6) (w 0x2d9457044d78986 0xe2606b83888acb 0x1bb226bc4d70405 0x16743b78a5b05ba)) (q (w 0x64c0cb816f013a 0x80c19c8a63100e 0x2222328c0e10ebe 0x19442638a630cea) (w 0x135c27888e10406 0xccc3af44d78f82 0x130c26389ae8ca3 0xbdc0ef82f48cab)))) (q (q (q (w 0x5841a582150212 0x89c32788230bfe 0x17743f280730566 0x1ce43a687a70c06) (w 0xcec3be87ab0ede 0xce404e856b0b3a 0x19541bf8477016e 0x7c4d9456b94c6)) (q (w 0x298c1bf8477150e 0x135c3af83390ad6 0x168a2b5c0e10406 0x1ce2263c4c3098e) (w 0x131c2b5459d80e6 0x1362101c7c10406 0x1df419d876f17ee 0x135c10180e10ebe))) (q (q (w 0x1bc455f87748407 0x3843af83390406 0x3843af833309ae 0x80e226892281c3) (w 0x131e0dd8b410e6d 0x135e3cf81bb0e9d 0x112a26cc0630dc1 0xc1c35d81b70bf2)) (q (w 0x176c30587a10616 0xacc2f389f30176 0x1bb20dbc09d02ea 0x252a183c6531296) (w 0x1842185c225104a 0x1c8c39c8709021e 0x266a225c79d0376 0x2dc2b784770b92))))))) (q (q (q (q (q (q (w 0x17ec3f98297049a 0x1d1c3ce83070376 0x201c0b784f10896 0x18f45e743078566) (w 0xc2c374444b813a 0x112c05d87050e8e 0x1cd43c980730376 0x201c0b782b3060e)) (q (w 0x1df419d876f0f56 0x3843c5829d103e 0x2d4c3d3429d8e9a 0xacc039809d0e46) (w 0xa9419d876f0e72 0x1eac1bf8477016e 0x1e2c14e877d103e 0x1bb2183c74d01c2))) (q (q (w 0xfb41f884e70316 0x103c0c584e68617 0xc2c0bf8c82881f 0x1e9c38486ed0a16) (w 0x1c32185c7230f3a 0xc2c3b7444b8466 0x1b24452840f0f56 0xc2e070881f054a)) (q (w 0x1c243a3844b0dd9 0x5d4087850b036e 0x1c8c39c879d0f4e 0x1eac3b7855b0566) (w 0x8cc32b41b7854a 0x1e52152c09d00c6 0xa742dd830b036e 0x384183881f0efa)))) (q (q (q (w 0x60436e41b78e9a 0x13240db429d8e26 0x27447b41b781c2 0x1e2c19981b6860f) (w 0x1e2c19980e102d6 0xa72070c78b0672 0x80c4cc416b87de 0x1e0a0dbc0e11246)) (q (w 0x2740ad4203959e 0x57e04e815e82b7 0x57214ec09d08c9 0x2740b0415d813a) (w 0xc2e04e848c82c3 0x11a2225c09d0911 0x2742354465813a 0x119e04e846688d3))) (q (q (w 0xf6a235c09d091d 0x2741ee43db813a 0xf6604e83d887bb 0x21921efc09d07bd) (w 0x27442f4489813a 0x123e04e8656891b 0x23ca2b5c09d11e9 0x27432d456f813a)) (q (w 0x172604e891a8b47 0x1b4a2edc09d0fa5 0x27430a4603813a 0x185604e86d08c23) (w 0x1f9231ec09d122d 0x2742ee4655813a 0x195e04e89188bbb 0xef232dc09d12f1))))) (q (q (q (q (w 0x27452a43bd813a 0x1ab604e8b008d0b 0x2cda364c09d13e5 0x27436246cb813a) (w 0x1b4604e89148d8b 0x25a2369c09d168d 0x27429c46f1813a 0x1c3604e8a968a73)) (q (w 0x2022355c09d0d55 0x274524478b813a 0x1a3604e868c8f3f 0x2d123d0c09d16a9) (w 0x2745f947c1813a 0x1f9604e8a428fa7 0x2fd23f6c09d17a5 0x2745b547f5813a))) (q (q (w 0x1fee04e87fa9013 0x1812406c09d14a5 0x2746134605813a 0x204e04e8c20901f) (w 0x1f6240bc09d1859 0x27411b47d9813a 0x208604e8872846f 0x2f6a16ec09d05b9)) (q (w 0x2745e74825813a 0x27604e86a8904f 0x155c49283c712fd 0x22ac0db43c78802) (w 0x20b62918a4c8d53 0x1da2418c68108c9 0x1ff23b4c7910bc6 0x178c3a147918536)))) (q (q (q (w 0x178c38847fd8ea6 0x178c3b648478dfe 0x6ec312484d8f4a 0x164e2c981ae8c4b) (w 0x16cc2dc858910ed 0x2e4445185210402 0x1e142f187668b13 0x1cfc2f1872e90a7)) (q (w 0x1ff4164884690bf 0x138a432c0cb017a 0x2bac2c385b706b6 0x57c4a883b690d3) (w 0x105c23486830fbe 0x5bc0d180fb08b2 0x1a4037825e81f7 0x57c3e2815b1276))) (q (q (w 0x11a434187df0c7e 0x9cc1428459082e 0x1ff407d819305b2 0x217c0b783730552) (w 0x57c3e284d881f7 0x11fc00788f8850b 0x13ec5b383d9083a 0x1a6c337846908ca)) (q (w 0xa14305860d0cfe 0x3ec1648339108e 0x23a4220885f10ca 0x161c2d985090b6e) (w 0x3ee271816f06e6 0xcf43fe80bf0c95 0x142407d8189108e 0x104c1f685b70552)))))) (q (q (q (q (q (w 0x256442683730b66 0x24d4434876910a6 0x1f1c2c384df0d8e 0x2bac27183671136) (w 0xbcc24d40fb8f52 0x16dc07d87dd085a 0x161c26f86c7126a 0x3ee3d4886915d6)) (q (w 0x207a142c83308d1 0xbce26086750b12 0xede3d4840d0b11 0x3ec3d489591435) (w 0x6bc11c861906d6 0x1ed45c383b7105a 0x3ee3d480fb05e6 0x2bac44d836913a5))) (q (q (w 0x16d44ee85b71156 0x1e3a1dbc0fb0ab6 0xedc1ad83591722 0x1de420d87e8876f) (w 0x1e22220c7770f0a 0xcd4395447f89a2 0x1a1434586011126 0x106c52584a9060a)) (q (w 0x1cd4389873f0e5a 0x224c16944a98b6a 0x205c18286090c86 0x16d438f879b0e0a) (w 0x67c07d84a9166a 0xedc0b7818d0332 0x56c3e28b3e85a7 0x24c41ba84fe89a3)))) (q (q (q (w 0x1abc33f846906da 0x27e426886090c16 0x12a422d8517066a 0x6340cc819f076e) (w 0xdd607d841b02de 0x2c3c1b989910e41 0x110620d845b0882 0x231c25183a90895)) (q (w 0x11a41b684411136 0x182430588430cfe 0x16d420d837509a2 0x66407d83b70952) (w 0x1d6a1bac16f031a 0x27e2169c3b705a6 0x116c1698375066a 0x1e24169c19f031a))) (q (q (w 0x6dc4598a7086eb 0x19d45758005000e 0x16dc28b844f087a 0x27740d0818d0b72) (w 0xdd4239835b0b6a 0x6de07d855b076e 0x10f4227835b0b6d 0x3ec2ad83b7014e)) (q (w 0x13d44e74375836e 0x20b44ee838d058a 0x156c2da891d08de 0xdd4169878901f6) (w 0x1ec2fe83e6858b 0x247419a80e5000e 0x6dc0d0819f031a 0xb1420083b706ea))))) (q (q (q (q (w 0x1b9a03dc2d30f12 0xccc03d41b78e66 0xb161c887ac80f7 0x57a169c06302bd) (w 0xa1c104437580c2 0x24b21c6c93117ca 0xa1c16c439189ea 0x19d429b8944876f)) (q (w 0x24c4163858f035e 0x1efc0ae44418a06 0x13fe0868a890953 0x10aa281c07507d1) (w 0x1cc1ee40dd81ba 0x149e54f85268857 0x57a2c4c10d02b9 0x192e03085fd975e))) (q (q (w 0x1a16001800701cd 0xe400981c91501 0x57410b82150126 0x9e43ef862b02be) (w 0x24e29b8a6e8027 0x241a345c58f1261 0xd3a100c9450402 0x4e32c83510026)) (q (w 0x69c15582f90695 0x6e40f081e30bea 0x18ac10b82150366 0x1f7c30841e38cb2) (w 0x85a373c1610d8f 0x1b0c4e147339736 0xbfc30886c10cb2 0x1f7c0af47698bc6)))) (q (q (q (w 0x67427446838d06 0x1f1e0bb86fe89d3 0x21ac1f547dd8dc6 0x1ff620d83068fd3) (w 0x205e12b810d1775 0x11aa1ecc3ed07b1 0xa0c2ea482d8836 0x1dbc2f487a69067)) (q (w 0x1a1e343846a908f 0x255a426c58f0b65 0x148c0ea48539556 0x43c343895083ab) (w 0x21960ea85b890bf 0x7c60fb81f105d5 0x13920b1ca5b02c5 0x5e45e841f78812))) (q (q (w 0x13240cb84e290d3 0x21b6494898690d7 0x103e0c5840f1665 0x261a437c25705d9) (w 0x138a439c36706d2 0x2cca0c3c4c9030e 0xf0c47f4877900e 0x14842a78c6c9113)) (q (w 0x153e3da88471672 0x153c42686750aa5 0x2502426c7b5108e 0x153c42688490a42) (w 0x5a60b487b5108e 0x153e29b83270bad 0xe4216bc52305ad 0x6ba1c8c52310a2)))))))))) (q (q (q (q (q (q (w 0x16443be83f70402 0x1a2e498868b0722 0x27b23dac6c1136d 0x16e42d9853703aa) (w 0x148c51641d58aa6 0xe940ea484783aa 0xec440f83d2874b 0x16c42db858f06d6)) (q (w 0xe94049855703fe 0x7fe0ea8521108e 0x221d8c06102b9 0xf1453841ff83fe) (w 0x175c2c7836b067a 0xf4e00385210ba6 0x175c2c78aa706d5 0x208c5ae805d0ba6))) (q (q (w 0x86c29081690bba 0x75411d81ff07a6 0x211c2ab83a50126 0xf4e1e2891e83ff) (w 0x174c2eb858f06d6 0x24c0ff81d50a42 0x17520ffc847074a 0x16442db8283103e)) (q (w 0x7560ea81ff0a42 0x11a20ffc81105d5 0x1a2c0ea42838836 0x203c268875a83ab) (w 0x75620081d485d7 0x1df21d2c0031551 0x219c2ee44d183aa 0x1a2e5fd87668b63)))) (q (q (q (w 0x203e24080bd08cd 0x1e12423c2330a95 0x5e447848498bc2 0x219e3408468909b) (w 0x18f2447c1750e35 0x1cc0b048a1952a 0x5841eb84689147 0x25ec30843d788d6)) (q (w 0x22c64038572914b 0xede2d983b70b71 0x207a25bc4b710e5 0x17ca2d9cbb30e8e) (w 0x684271487384ee 0x6b42c88ad89167 0x15e429686ce8b23 0x130428c88948d9f))) (q (q (w 0x64c4584519903e 0x86c28487c8916f 0x1cf22a9c5570aa6 0x1e1c0b047c9908a) (w 0x303438a47878e6a 0x6840cc872b0dbe 0x85a422c16f031a 0x22343a548c3980a)) (q (w 0x1952446c7510bca 0x512418c3731062 0x8bc35a43cd879a 0x8ae1a7834d0456) (w 0x4ce24b81330935 0x1b5a117c6a909bd 0x5a431e46b582ea 0x143e287876a8c7b))))) (q (q (q (q (w 0x232e39181750edd 0x23563b182b30ea9 0x1c4c38f89370e2d 0x1dcc0ba872691b3) (w 0x1e5c08d876091b7 0x23ae490861091bb 0x84a32bc2570cad 0x20440b048ef844e)) (q (w 0x278a479cb6f021a 0x69a417cb2d105e 0x2e640ae48f585f2 0x31c15582af05f6) (w 0x12243da83cf0fbe 0x23de1a081690c22 0x2e2c17482f90be1 0x2dcc5df490382ae))) (q (q (w 0x93c481865b0b46 0xd040b486110c02 0xabc127c06900de 0xd3c1a888f705f6) (w 0xd040b486c10c9e 0x138c1ad89a491ef 0x12a6254834e86b7 0x234047803d00b5)) (q (w 0x16e05d8824807b 0x33a047c0610ff5 0x18424640cf81aa 0xdd60bd83749207) (w 0x4da141c3730505 0x216c233491193fe 0x5a432a485b9062 0x245e227843c922b)))) (q (q (q (w 0x16da48ccac10efd 0xc3c36d4917922e 0x1ca42c4873e9237 0x2f40af49218eca) (w 0x1b1e36387ee924b 0x2dda3f7cb7f0401 0xb242dc492d832e 0x119605f8464926f)) (q (w 0xfa22f6c0030bd9 0x26b249cc3eb0786 0x18449249418b0a 0x1c4c36d86f70e3a) (w 0x24960d08b768e3b 0x1eb2424c8490efd 0x162438e45d98bb2 0x71c61289328e3b))) (q (q (w 0x18456681b6838f 0x57c38e8758836f 0x23e086808e8e3b 0x1cc2499c5df0f05) (w 0xfbc3b7494598c6 0x12ec4fe43ef8e72 0x149629288949293 0x22562048403149d)) (q (w 0x1dba281c5030c71 0x18e619a86ed02f6 0xd824a5c3370e71 0x15b24a8c23d05a2) (w 0x16d426849558b0a 0x1ee03d816889a3 0x22ea4a8c19b12a1 0x12ec51548bb86d2)))))) (q (q (q (w 0x256e2f189e28977 0x316a4aec5e91695 0x6745bb485990b2 0x249e2f3892692cb) (w 0x31aa410c14f1041 0x17a4152496986ce 0x13fe0ba84fe854b 0x6da2f1c5e3105d)) (q (w 0xc28141b7829e 0x17a62f4898e8a07 0x154a417c5350bad 0x179c04e45538bce) (w 0xd040b4834e813b 0x20362f2880c8bcf 0x12a2152c17b0549 0x17c2254c061044a))) (q (q (w 0x21d4395496d9362 0x226c64284de90eb 0x1ef451883e692df 0xf661d483d892e7) (w 0x8d6309862d0469 0x1794393810d0ec5 0x1bba309c14f157a 0x1e6a316c6f30bca)) (q (w 0x1bca4bac7990bbe 0x2912379c6f50bbe 0x177c3b24979863a 0x1794392497b8ec6) (w 0x17943b1497d8e4e 0x1784392497f8ec2 0x3844b0498d8e52 0x12c3))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289410566),(9,130870942632526844013043726),(14,118211594018951),(21,954875282531164297),(23,1049431081818857606),(24,128103306305670),(30,515044718053547161499015979144),(34,12483649679),(37,130305953980587),(43,343044506834266502988839716224238173159562),(44,544755278406032920444406988938),(45,38688983800832165461352473),(61,136905372213377),(62,113260302041231),(63,963870386419859607),(71,17833426915915635060088849),(73,1139543210836074669),(78,76472675203001665288863776),(79,64079857652130375701569672),(85,133055739748507),(87,7932820613957418115208),(90,64078972100324597892792456),(103,100615582834826),(110,118211795673235),(112,1094496220117393614),(113,118211393020039),(116,13577366650333038239821),(118,11806479192865621934097),(125,136905371951218),(126,2176963526717664985094),(140,1824007878944710662),(142,1824007880823758854),(143,990912328102002771),(144,222853085496267777941774155791),(148,990912328102273181),(149,702645114417717281),(151,93693927988166277892235286),(153,66499000698567076326113426),(154,981886983952629915),(155,14228791503),(172,299598114081900267279946555406),(173,1288047087694594070),(174,1288047087694594062),(175,1288047087694561294),(176,1288046537603203086),(177,1116998272919207993),(178,1094495120270147784),(180,1572993),(181,711654512695713825),(195,16979845277),(202,869295894763380881),(210,911232676960712175905661231149),(211,222104838832168),(218,3800263490556664102922),(219,74961296707196870690332687),(222,1080966174814453809),(224,1044962120432017577),(226,8855301932278463569979),(227,1035942277397414055),(231,9298280541963484414134),(232,9187577551823958343852),(233,74962330121229603585056975),(234,9335174030109292625998),(241,1072094762045709458396279881742),(244,562985691509030944),(248,1414190210337841178),(249,576504185160458262),(251,120960507445393),(255,1292566082363932698),(256,1121528813870252205),(257,9298276038911934242894),(260,1135041812513841332),(277,960738189273935717818408632337),(279,1035946125755531464),(282,33852284366665173325643792),(283,510087517066062512720043040790),(288,1085494517682217105),(290,626470506182420868841535438992),(292,131954281685136),(293,138555110064257),(295,1602471308727274242271834099933199),(298,11437247068317056942099),(303,34456525915544701768908806),(304,1139544311555612853),(305,1121529913046163637),(306,1094498968963309715),(311,1103514962096447634),(317,7627107077052457967525339046019156),(321,103367400792108542871592982),(322,1292580927314640918),(324,121510666289355),(334,1540279456911474758),(335,136904768807138),(336,828762947891413043),(338,34155069282441684479819793),(346,11437526317883373985814),(354,16913399937),(355,136905372393641),(359,136905506594969),(361,10551893412126692392977),(363,136905372278937),(365,968389382095683719),(366,576496490189684753),(373,86446239720617418101612566),(377,1139547611231822045),(387,576511335945879578),(389,1558296054712582170),(397,106115557032093),(404,1035927979517337616),(406,76473561092630749182853276),(407,8154442779661491069126),(429,136903963254977),(431,13960224925),(433,1824024375511933004),(439,27506272508047443628711954),(442,1288065229636419601),(452,127008022667399),(453,8560329705974331457736),(454,9298280542513911357651),(456,1139547611097522345),(457,12027736552154121953286),(458,4237642504136466491769222900821201007961079848),(463,109412682498185),(466,8043712773423704948871),(467,8523391177432659263695),(472,1288047087694594065),(475,9187523489386238115992),(476,73148129640483477639512268),(478,1504253408134668358),(479,120410483523744),(483,72846267115957694573904048),(485,7600761203478323535903),(486,66498631741153310279942292),(487,576496490458251296),(489,995409880751382663),(491,57496048109911269118111202800784588822),(492,1504317188130594886),(493,1504246261309063182),(494,1504246261309030414),(495,1504245711217672206),(496,14765252759),(503,864778000343892001),(505,3099417838839076028432),(507,132505379938511),(508,116562259992721),(510,1135039611141693582),(511,954876934080757899),(516,14228791441),(517,1121528812594897041),(519,16979845265),(520,1139543212715114672),(528,27112816739),(533,1504246261309030431),(539,136350113136698),(541,1089992620221554834),(544,9335174030110970667191),(547,7504798598752878630140239046606888),(549,1558296054712647754),(560,9187577560622601748679),(562,12617969311017995788313),(563,1540279456911474710),(564,1540278906820018198),(565,1558295504352788506),(575,100953792403915795887415310),(580,576478346570022926),(581,13490462865),(582,1771058585456223633422),(583,316932297167877614730114940942),(588,86871888822305),(591,1139543762806513837),(596,38688024574631287741169681),(597,4422075381112613579960434238414870),(598,3431499767861029175324),(603,1139547611030315221),(605,9335169527061702992077),(606,121510733349021),(611,8486213926214093299735),(614,139103053611165),(616,139104932995150),(617,4722776353871411855374),(618,12765561280206010277919),(619,1080990366620844071),(620,6862837357200896417807),(621,85772108046369),(628,120960238952593),(629,1666456664482406450),(633,134705611301043),(639,316932297278558078622482178062),(641,936862535235387531),(642,1117024664419311718),(647,8043645194137707954209),(648,62476251402708055010567876863376916520),(650,132505916399761),(652,1139543212379840688),(658,1085484072120484009),(659,8855486620552029077654),(660,460568707343608968540253733000),(661,9150666051479267508390),(665,4132561606655254822952),(668,563012080190840864),(669,864778000343957537),(670,118211594559689),(671,105563720744993),(672,1135039612819472588),(679,1139543211641249949),(680,15906513073),(681,596758433233301089616807788576),(686,8892371099301170544844),(689,111829881506892948957519927),(690,7933045807684426907800),(692,134704335896755),(693,563016481593032760),(695,10551803340134145040406),(697,13423083677),(698,8966158071747718054092),(702,8892321555856978747598),(704,120410483171473),(705,132505916407953),(708,10551803340134145040398),(712,1139547611030061237),(713,9187573055923462439080),(716,9335169527061367193780),(717,1135039612752240809),(718,10603847695),(721,576491542320398358),(722,63145794043468081231188187460934246448),(728,3022976),(729,16979796113),(730,139104932995265),(736,133605830893749),(740,4722911466257004249113),(741,1139543210634838204),(743,9335137990317962666160),(748,16913465473),(749,576527280542253112),(750,3473536),(753,309519768837001462063827255318),(755,1441187618913386528),(756,34155991687204313848217632),(757,213856219643910),(758,1035945575932190859),(759,218254266155014),(760,213308745809960),(761,34456525915544702910005266),(762,222652312666118),(763,224851335921670),(764,224853617901608),(765,3449143),(766,1771076599854733115406),(767,3514655),(768,3547451),(769,37783396497502685851615297),(770,1549697656571709014030),(771,3383583),(775,576517380843585550),(776,3539072),(777,74962256091017690671734811),(778,3440768),(779,990912328437547147),(780,132505983885488),(781,139104933011640),(782,3186987),(784,2140020494574620327942),(786,3800277004654282457102),(787,118210990121095),(789,3547439),(790,1117024658647949328),(791,34456378341592113233592338),(792,120410952876179),(794,3383607),(796,100614977888287),(798,3408064),(799,3547447),(800,2629947),(801,3416379),(805,1771076599854733115409),(806,11806479192865622130736),(808,1581114),(810,3506304),(811,4722884429266077171738),(812,3547457),(813,576478346570055702),(814,3099395317538511470598),(815,27506272503542194532073478),(816,9298276039463033012434),(817,224306009833544),(818,3318087),(820,3023183),(823,3481935),(824,3514703),(826,16174973137),(827,14698545352),(829,186368428949510),(830,3383639),(831,3449175),(832,3514711),(833,1544752266454679566),(834,963857191877664907),(835,1292583126337929242),(836,3514715),(837,9150512907648506642489),(838,4722659249832853684241),(839,10551929453568162258970),(840,8929210537655454359691),(841,3285347),(842,4722762847470307696671),(845,3449191),(846,1117024659587473438),(849,1085494518957662409),(850,623996742093014351363391946894),(852,1035949424760176840),(853,576517380843634702),(854,544999334170386520),(855,3416435),(856,3449203),(858,96718788228419618752159773),(859,102266997989527),(861,3449209),(862,1040449725315760270),(864,3383424),(866,563016481593065532),(867,4722776342873476685838),(868,10551785325185745502233),(869,86446239585456102966550542),(870,7121271971551621914777),(871,7627097208897392872371151748735037),(872,576493741612089370),(873,10551803352778528759833),(874,38689869442725882091987023),(875,96718788228419618752167965),(883,576477796478664718),(888,544971292731113504),(889,1135043455203942416),(897,14765252761),(902,70371965747238),(910,47524241745527376853886844539397988366),(921,91276076344431220690870286),(931,13490135185),(940,7896044219949998620695),(948,37783396483980339681173563),(960,7600923336367873310753),(963,708167596824432720079648669710),(965,31133049948876931300982798),(966,8966153565948933161160),(967,14698479776),(968,102266997989522),(975,576493741612023834),(976,4722659247633830428689),(983,11806492730053185994808),(986,576496490189815840),(987,1292565532004139034),(989,105562780868657),(990,113813011112078),(991,2629919),(992,4612095881731566207007),(993,13208413754460270542886),(994,10551947470165694996502),(995,7084234306634415071249),(996,1135043456143466526),(997,16644964481),(998,13872496542763753201752),(999,8486484160886587252763),(1000,38690090808156164995727385),(1001,544997681681326112),(1002,3481959),(1003,1094495670428688586),(1004,576527279736946744),(1005,118211460325511),(1006,7084234350616960573471),(1007,3547423),(1008,1360143716006101034),(1009,1441214007528063008),(1010,16926990841650492131713038),(1011,2398310943702107897862),(1012,981898531508961418),(1013,114363101986887),(1014,62126769537056),(1015,1121529914053157037),(1016,1094477525801844870),(1017,11437526296992653131814),(1018,4722884429816101527578),(1019,118211527385238),(1020,72846340956976084891861126),(1021,1771076599854733148174),(1022,4722884447410435317786),(1023,14765531289),(1024,139102919336089),(1025,106115288629401),(1026,16174932128),(1027,16174882976),(1028,10552519497145816055840),(1029,139101174472872),(1030,544997684231733304),(1031,12618117929806504124441),(1032,2580767),(1033,86446239720610821031845910),(1034,37783101318056363772248104),(1035,284752505349182113926925770781),(1036,16980238496),(1037,1040449725382910154),(1038,121510733422799),(1039,16980353224),(1040,86446239810705903323439126),(1041,3481903),(1042,4722776342873476685846),(1043,1288072926284996630),(1044,139102114029721),(1045,120407194820742),(1046,12765664862997775466522),(1047,1139543211641512124),(1048,4722830402015615115286),(1049,1139544860908789941),(1050,1292563883072307222),(1051,139103053766856),(1052,3416445),(1053,986403780940742794),(1054,18136064257745605194104854),(1055,1139547611231699122),(1056,139104395960529),(1057,3416411),(1058,86445317365402086047965238),(1059,111225898279994890608189457),(1060,1135039061318180942),(1061,139104932995256),(1062,10551929459065653248025),(1063,8154402232965622792246),(1064,139104933011688),(1065,76473081481802727489659084),(1066,2744607),(1067,24181431293125797785845777),(1068,120960977617035),(1069,6937183316949163393809462680215574),(1070,1134992872366907451),(1071,225331384312115152915699851293),(1072,767595368392434643754484768818),(1073,9150670557827942449320),(1074,1121528813937361065),(1075,1932092074401251350),(1076,10551929466764516384793),(1077,16979828881),(1078,9335174029561550307528),(1079,11585073224686030372890),(1080,986406530055766216),(1081,34456636623030742931537938),(1082,7084369466306188484638),(1083,16980517024),(1084,2066283061725584736270),(1085,58337054090517623562469515),(1086,1918659564040838266886),(1087,105561236906039),(1088,136352327213111),(1089,936862532081139847),(1090,13651153631026661179442),(1091,1116976274834137143),(1092,8117553796213345206475),(1093,96718788480624496352821280),(1094,931005871429744064899861381174),(1095,7600761162795520892959),(1096,139104060407989),(1097,11585073225236054728730),(1098,8117553798962124259473),(1099,9298086821201158496334),(1100,14698537120),(1101,16175038671),(1102,1139547609218121885),(1103,131951059542065),(1104,576524531696025650),(1105,1288072926217846806),(1106,576496490458316832),(1107,118211393167510),(1108,1094495120404332698),(1109,14832853192),(1110,968388282987135177),(1111,120410483556552),(1112,16174547101),(1113,14765531281),(1114,8154429270512010625174),(1115,16174522521),(1116,113643749955257344492765209),(1117,139104530333909),(1118,1139544862251253964),(1119,16711614569),(1120,16710967353),(1121,1360219038525210638),(1122,1121530463741853896),(1123,132505044336838),(1124,121510196551887),(1125,105563585519647),(1126,14295916704),(1127,968388829588406417),(1128,1135039612819579088),(1129,1679520),(1130,9150449853946866901047),(1131,83022926962826),(1132,856720400505552597449374777372),(1133,9150449837458353037343),(1134,8855419042361449373723),(1135,133605361377430),(1136,133605831188693),(1137,1094498968963555482),(1138,120410617389210),(1139,139104597270716),(1140,16712106153),(1141,576490992228941846),(1142,819734300642762767),(1143,1360149214235279398),(1144,10551929440923711389721),(1145,37781108803954885181751310),(1146,14905261979072161218600),(1147,23878683279861126248267807),(1148,27506161805062804009533446),(1149,127007620407462),(1150,139104597278893),(1151,990912328639299788),(1152,26296202859679909463449614),(1153,1771058585456223633425),(1154,138554371711148),(1155,1121528813870252208),(1156,711654513233231905),(1157,1040449725517127830),(1158,114363102093451),(1159,900821639964467334),(1160,9335174029561080455375),(1161,1085494518957400233),(1162,3506368),(1163,9187568539678109270162),(1164,1080977173152120881),(1165,5756032738067560767504),(1166,14430126215),(1167,114363102478471),(1168,708177871660773688811612012558),(1169,1035946125889749192),(1170,13893116049),(1171,11806461178465904492561),(1172,1941709),(1173,13208413754460270772294),(1174,13892821137),(1175,1040455772629557383),(1176,136905574195431),(1177,1117005965943611470),(1178,1139547611231781084),(1179,136904768413849),(1180,113813212414094),(1181,11437373169657520209951),(1182,1139544312226996437),(1183,1842040971433844776),(1184,9335174031211018813617),(1185,127008023134415),(1186,7600770210677578539041),(1187,10551893412126692425745),(1188,9335142492817743012045),(1189,1581086),(1190,132506655105243),(1191,8486488679886492393677),(1192,869298093518168209),(1193,76473708761179823231574216),(1194,1139547611231699154),(1195,981899081869263046),(1196,1121529914053157077),(1197,11806479192865622130720),(1198,1441214007528095776),(1199,1094495670428672206),(1200,73753441132047228951232718),(1201,459421589025406982),(1202,13892788369),(1203,13758603409),(1204,1121529913986040021),(1205,1085473625149415592),(1206,5128429063863818928134),(1207,139104530170063),(1208,127000640020519),(1209,1067469673812541582),(1210,1135043460169998426),(1211,133605361377485),(1212,1139544311153041589),(1213,1135043458022514746),(1214,1117024659453255708),(1215,1117024661466521658),(1216,1139531116543705242),(1217,132504104632497),(1218,824242854582960266),(1219,9335174029560409325768),(1220,9335174027361318961352),(1221,75264524642109967228846280),(1222,1135039057962737692),(1224,12765709898993713274909),(1225,118211594150041),(1226,1085466478122434705),(1227,1085495067505229969),(1230,132506990485680),(1232,1139544311555875029),(1233,118210789040281),(1235,299601136654793800024525520911),(1236,138554640228553),(1238,1139544862250991793),(1244,8929215044004330766538),(1245,96718677800186443045756969),(1246,27381350499),(1247,1845914700889494800027447644577810),(1248,136905506611381),(1250,1089990971021205705),(1251,1089998118048161993),(1252,136904768422005),(1253,127008022716551),(1255,9187564043226314096808),(1256,12618090908207934595091),(1258,1121523315976560841),(1259,127008022913159),(1260,1135044011537268957),(1261,9298280542513911357661),(1262,1135044011537342665),(1263,103916265373864),(1264,136904768495769),(1266,11806479192865622065184),(1268,13208990287230585585702),(1274,986403230916862106),(1275,136905573720217),(1276,963870386419859479),(1277,11584825526706189361181),(1281,986399382491603083),(1283,14020088512500852293692),(1284,1842034374364004401),(1285,10551929453568162258958),(1287,1121529913046376658),(1288,1121529913046393045),(1289,1135039612819472587),(1290,9298280541962209190092),(1291,1085485721589465289),(1295,851282596369686674),(1299,1044962121035997319),(1302,1139543212782157992),(1303,136904701190297),(1305,76473708765688919074701484),(1306,936862535436583047),(1307,111225898316026437949849648),(1308,118211594543305),(1310,139104932528309),(1311,16711614624),(1312,136904768495777),(1315,1139544312226742453),(1317,711654509138894875),(1320,139104395944143),(1323,118211392749703),(1324,2140056523923073073162),(1325,1116992773347090489),(1326,1842004685268148230),(1327,11806479223652350337056),(1328,213309618290737),(1329,14832697501),(1330,13960282269),(1331,96718788228419618550841369),(1332,222105711312945),(1333,139102986346675),(1334,120960171901073),(1341,130304208887976),(1342,1094498968963571890),(1343,1094498968963571893),(1345,73450582456316567458594962),(1346,1135009371148263485),(1347,1040455772025569414),(1349,1040455773166624934),(1350,986402131404865678),(1351,1040449725651321031),(1352,8523413693780991590534),(1353,164380478373928),(1356,11437499272096421175334),(1357,127008023109782),(1358,968390482010407062),(1361,121509927714973),(1362,13892845725),(1366,1859699),(1367,1049465171377447046),(1368,113260302041103),(1370,117657945710681),(1372,12617969311018801094687),(1373,7600896314770914394139),(1374,8855274911783164182555),(1377,927847086958313487),(1378,164378196393990),(1379,1581110),(1380,986406529182908563),(1381,995415378779332754),(1385,1135026967093182620),(1386,1139547611231781052),(1387,27506272503543844001349638),(1388,1139544862250991788),(1390,1135026966354985116),(1391,117651435364375),(1392,7933045807683017572498),(1393,13577348635934797389872),(1394,13960224913),(1395,139104060244156),(1396,1121528813870096557),(1397,16175038676),(1398,1121524415823773900),(1400,9150422813659485626426),(1401,1080981022584717456),(1402,11437373169657520111647),(1403,13490192521),(1404,132505178193935),(1406,136902688170168),(1407,1121514518809747640),(1409,6863008536317665730587),(1410,14698152093),(1411,6789217058629136621704),(1412,927841589400092687),(1413,1139545409590984885),(1414,136903493353632),(1415,9298194954321929101383),(1417,1080981022718935184),(1420,136354877808745),(1421,134702188298408),(1423,9335169527061702738093),(1424,1099011914909573335),(1425,747734221765796387574675292166),(1427,136903225057464),(1428,1080950781651591198),(1430,11437499272096421175318),(1432,1035941176207327271),(1434,981870484633411611),(1437,85765866643483),(1440,8486186851288941322263),(1441,1117019163639873575),(1444,1094495120404390089),(1447,968358042658816138),(1451,16980336848),(1452,131954281414705),(1453,15435489319),(1454,1360213543517290510),(1455,11807051219837286547504),(1457,8486213926217247629345),(1459,12322888959833724805134),(1460,13959946393),(1462,11143175525098584375334),(1463,11585118260681968443421),(1464,1085487920612253835),(1465,1751932692720738310),(1466,132506990280849),(1467,13892845713),(1468,10738704529),(1469,76171514199759366292889804),(1472,14765531293),(1473,14698422429),(1474,1035948325181448397),(1476,14228390033),(1477,1751930493697449994),(1478,1085484072322023622),(1479,14765686991),(1480,136905372541104),(1481,1139547611231649980),(1482,13872496542763753201720),(1483,1396182408629731369),(1484,17833574498879822037737478),(1485,265742618007527463),(1486,61479310120983581738122350168600051751),(1487,222653185146895),(1488,1360119526280503334),(1489,950361788171845811),(1490,1139544311153205436),(1491,132505916383377),(1492,16980336800),(1493,16979853469),(1496,139103053684881),(1497,14765203601),(1498,9150404801458388541468),(1499,100061396852759),(1500,76473708761179823500034248),(1504,13824679951),(1506,702640708787601423),(1507,15828126118205880262670),(1508,1824007878944710671),(1509,136343804387383),(1510,1121528812259319953),(1512,10551929466762301792281),(1514,9150404794861318774800),(1515,138542827675707),(1516,9663930383),(1521,19647221518752542554808326),(1522,136905372786872),(1523,117651435413527),(1524,1121498023584923801),(1526,1085494517749383337),(1528,6789217058629136621718),(1531,16106659889),(1532,8154420235271450837128),(1534,1135039612819316912),(1535,9003105606937009922230),(1536,106111194562672),(1538,16107307057),(1539,131953543487632),(1540,927843788423381007),(1541,1080977169930895409),(1543,6862891436128740794384),(1544,72542412077327683131154459),(1545,9150566947541339070491),(1546,837748699420680207),(1547,66800715464475091397607563),(1548,8043618171433854951451),(1549,9298140900131283918875),(1550,8117414155483744403483),(1553,8117553796212875042955),(1557,10537345169),(1559,8043618171438351753274),(1560,132505984000209),(1561,8043492068451037167649),(1563,1288079523287638033),(1564,86447494243330726261031036),(1565,8855148809893817745441),(1566,100949475365900790123339790),(1569,1080990364070625329),(1573,1135039612752470235),(1574,1499200),(1576,1499166),(1577,1139544310817661106),(1578,1139531116342124698),(1579,74962293182698311858643142),(1580,282266651374322594358569009170),(1584,86871082803233),(1587,936862535571259531),(1591,133605092925590),(1593,7859263322892843270280),(1594,69823399119559065517736070),(1595,777488611213829415970521333810),(1596,986406530055807183),(1597,1094501717474189519),(1599,83566574952471),(1603,139104530079951)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574519,get4 s2574519 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574519 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x532230c58708c1 0x4d609c8135007e 0x4e637e82c10ec5 0x1cc43bc811b0ead) (w 0x263e08d875e829b 0x7fc36549998f2a 0x21743b7499b966a 0x30640ae485d8ebe)) (q (w 0x99c2bb499f8d96 0x9d412f4577886a 0x269614c829704bf 0x1d024d5c8750e79) (w 0xacc3d848d591aa 0x5724d7c74f0ee2 0x81449a49b18bfe 0xacc4ad49359726))) (q (q (w 0x1d5c02d87009367 0x16e39887790e8a 0x26d639d80730efd 0xa7209ac135028d) (w 0xbbc2ea429d86e6 0x11bc1cd836b0b16 0x10ec25042ef89be 0xed4501443b893a)) (q (w 0x26de016809e8943 0xde41fb8c67142d 0x1334417836a9387 0xc4c18c853a905f) (w 0x12b61e084ac939b 0x9c21dfc747077d 0x2ddc0b549d3814a 0x201435449e382de)))) (q (q (q (w 0x2d9c334854c93cf 0xb2c1b046698a16 0x242412381af063a 0x26dc40f42cb87de) (w 0x130426481ab05a2 0x27e57b809e8357 0x12cc07089c509cd 0x1e2c37242d1903e)) (q (w 0x1c9a4dbc6df0dd6 0x1c94390897d0cd2 0x1a74334873c93d7 0x27ac0b987370e76) (w 0x1c6c0b987308cd3 0xfbc19a89b70cd2 0xfb427346699562 0x117c446884e936f))) (q (q (w 0x1e1c0b084d50196 0x6f43ef88430d76 0x19ac33684e71822 0x310c5b383330ce6) (w 0x26dc3348b291816 0xaa416a82d10f12 0xb2c0d6881f013e 0xfbc19a8ab10356)) (q (w 0x128c2dd89091032 0x27e25984c10992 0x6ae03282290f15 0x1dbc3a6888b0f55) (w 0x1db451b87728597 0x2bb2168c1690ee2 0x1ea226ac4c50982 0xacc2a9466995aa))))) (q (q (q (q (w 0x43c52587168aa7 0x1c8a087cb350eb6 0xf2335c6ed02e6 0x23a2015c23d0056) (w 0xbf43b3403d8b0a 0x104c274466d8e36 0x1d144a386de8ce7 0x196c32a80cb0bfe)) (q (w 0x1e2e08d87948f0f 0x1ba2427c1790edd 0xfba445c76b02f6 0x1bfa339c53b0ce6) (w 0x1c92446c76717a2 0x211a474c73b02ea 0x89c2a5484787e2 0x26de03d898c8a97))) (q (q (w 0x1f6e3ed8c751035 0x20ca40dc9450ecd 0xbf43cf4287850e 0x156c4ee48338222) (w 0x29845d085f0928b 0x9524eec2ab055e 0xf44ef4255818a 0x2e924efcb930c36)) (q (w 0x2ffc2db44cb8996 0xf7e33883de93d7 0x277a4f6c7471155 0x10045ac49df926a) (w 0x77401749ef8806 0x1bbc0bd873a805f 0x22dc3e341dd8ee2 0x22dc36c47c78dc6)))) (q (q (q (w 0x1f1c0bc817b13e3 0x27ce1fd84e08f8f 0x4a2d8c5b10a99 0x1c824fec22500c2) (w 0x1cd24ffc7a5061e 0x18439d488b9116 0x227c3da4a018dde 0x1c3c0bc873c9407)) (q (w 0x28364fe8610940b 0xdaa1e4c3c907a5 0x40c59385b708ae 0x1cb2081c1c71272) (w 0x48c5eb87590cb6 0x1c2a091c109150a 0x71e39d88dd109a 0x8745338b9911e1))) (q (q (w 0xf3c385873b0442 0xf4e30886590fda 0x1e9c50cc517144d 0x15c414d85b69437) (w 0xa6e1b5842d0b0e 0xa6c1d783f5123d 0x1eb214dca270a3a 0xa6c27a451d93ca)) (q (w 0xf244ab429b925e 0x17a450d43c989be 0x15c26184e302de 0xaa40228249113e) (w 0x22ec1dd85b707d6 0x100c09b83f50b0e 0x27040d783c907da 0x142428f8387066a)))))) (q (q (q (q (q (w 0xce40018c4d144e 0x24bc27a8a190536 0x8c00a8102808b 0x114153801b037e) (w 0x133a00ac2c901aa 0x139c26f8193078a 0x25545078137123e 0x54279856904de)) (q (w 0x11400282c90b6e 0x6e0cb8b78802b 0x196c2ff810f1026 0x23c2011c169122a) (w 0x15e388873f1836 0xf4c10d8b91078d 0x17fc00582ff13ca 0x5a43088659122a))) (q (q (w 0x40e1ea81d481ab 0x132446c41bf866a 0x247c1d484df0946 0x6fc1e9891105fa) (w 0x17fc34480d500ae 0xcd40b4800b122a 0x546268789008a 0x1d64011872c8017)) (q (w 0x2e00a83350016 0x2c0b78aa50a75 0x38c19e8015066a 0x5bc1df853a8017) (w 0x2a1200ac169069e 0x1604201801516ae 0x5ac1a740158806 0x8e25984b5150a)))) (q (q (q (w 0x27bc03b8a35115d 0x1b043274057913e 0xcf40b4801500ef 0x2c0228b8500ae) (w 0xcd40718c4d0672 0x137c32c8022802b 0x15c19e81690c22 0xce40058045170a)) (q (w 0x5419a80e3189a 0xd3c0c98122802b 0x113c0b781330936 0xdac48884e3118a) (w 0x15c19e81691156 0xce40058045170a 0xcd400280e3189a 0x5a403b801507f6))) (q (q (w 0x2e145bd4015866a 0x2c00a889b03aa 0xcd41ea80e30672 0x64441400b808a) (w 0x8e1fb8c56802b 0x5bc022c8cf09cd 0xcbc1f1405787de 0x3560b784e680ef)) (q (w 0x5ae1f781238806 0x1d1c3c741bf866a 0x92611387b483ab 0x76e28081db0a55) (w 0x9be1a585450b85 0xaec15f85a70729 0x2a4400f8a568537 0xe9c070432f9516))))) (q (q (q (q (w 0xd3c63d83f6869f 0x148c432434f81c2 0x19d4206878c870f 0xe9e29e8922872b) (w 0x11ba1dfc4f113d5 0x11e21e3c36b08c2 0x15b42b884fd014a 0xf4e05d864a8793)) (q (w 0x2ec36482b71069 0xfee0b983b087eb 0x23a230c8070f1d 0x162430688230e66) (w 0x13ce05d882688f3 0x175a094c4bf0251 0x1ed227ec3170a6e 0x11aa15ec221057a))) (q (q (w 0x1a2408a865b012e 0x12c2eb40978caa 0x140615b82968097 0x147e5b788110b11) (w 0x14ca232c48108c9 0x30c1eb452383ea 0x67c27343d7883a 0xb04240809c8a7b)) (q (w 0x15161b289528903 0x1c62195cae90655 0x89436c45698222 0x2bac21483a68b4f) (w 0x270a2f4c89b09be 0xe0c3ed46c986ce 0x12cc1a747338802 0x2941518268869f)))) (q (q (q (w 0x10a4535847305de 0x137c575840718a6 0x135442842a3869e 0x2d2445542ef93be) (w 0x8cc0bd81e8869f 0x16ac1a4854c89ab 0xd3e1a780e08a9b 0xcd41778585077d)) (q (w 0x2a6410582e6877f 0x29f43d4420b84ae 0x1b7c03187448e8f 0x1c2c05f874e8f1b) (w 0x1f6e25988528f1f 0x196c244810d1829 0x1c8a408c489178a 0x57c086816f1756))) (q (q (w 0x68440c482782c2 0x1cc030877d0dda 0xadc09783f4906b 0x186c3d4412f821a) (w 0x16843d6844710a7 0x58430486af0376 0x6cc2f88b730422 0x1d345cd81b903c2)) (q (w 0x3ea432c169066a 0x17842de87a70abe 0x190c35782e910ca 0x2dcc27681610c12) (w 0x7842fc85f10d32 0x6ec0dc81b30422 0x5a419a874d1736 0x157e19b816889db))))))) (q (q (q (q (q (q (w 0x104c391866b0a3d 0x1ce403984e7116e 0x1ec402877d0abe 0x130c33a84e68a3f) (w 0x279c56f883c8987 0x1c8c56e8111060a 0x1e740dd84e30986 0x147c3ca81cf0e12)) (q (w 0x156c12b846109ea 0x16d407d807b1802 0x5a419a874d0b42 0x292c1fa43058f4e) (w 0x6640c687230e72 0x21dc0b483350e9a 0x5a419a874d04ae 0x182c2fd812e87eb))) (q (q (w 0x1c8c39c86d30176 0xcd43a68199031a 0x21da097c87702d2 0x1eb40978709033e) (w 0x1d7c18287ab0bbe 0x5a419987a702d2 0xaa415684ec825f 0x11e424687e5055b)) (q (w 0x301439c88350176 0x63438487230dda 0x5bc0cf81990342 0xccc3af83350e9a) (w 0x150c3e585e10f5a 0x102223cc169025e 0x2e6c3d488c31176 0x1d7c19a874d04ae)))) (q (q (q (w 0x11e427381690666 0x4bc2f087ad0a86 0xa641568294891b 0x18342fd8823091a) (w 0x20d405d88270c16 0xccc3af83350e9a 0x150c3e585e10f5a 0x1c244a58169025e)) (q (w 0x2c9c1b5429582d2 0x16cc156c8d315e6 0x2064273829505aa 0x17843e587ad08f2) (w 0x4be0b4812f0a86 0x1bba14ac9330f09 0x1d3a23cc6f50bc2 0x5a419a87530bc2))) (q (q (w 0x1cfc2f0873a891b 0x1d3c2f287508987 0x1c3a276c169066a 0x5a40cf87110bbe) (w 0x16f656381688a3f 0xa042e9855109cd 0x8e411f835d035e 0xfa4558455182d2)) (q (w 0x9f44c145e580ba 0x177c3a845f982d2 0x1bcc32580bb0ea6 0x63403d851f0f92) (w 0x147e0b4833502de 0xbb408d846112e9 0x18410a86230c86 0x147c3e486f312f6))))) (q (q (q (q (w 0xccc19b85b7025e 0x8e458d85510bf2 0x9340b4823f0486 0x2c9c531451f8436) (w 0x5cc4c684e7028e 0x11cc2ff87891416 0x2a405680a10c52 0x1841348215014a)) (q (w 0x86c19a8479180e 0xd641ae8333091a 0x5a419b84c30496 0x30ec2f087108aa3) (w 0x5c64c684c302e2 0xd645868b890aa1 0x4bc125816906ba 0x23c31645518a3e))) (q (q (w 0x5bc0cc81a112fa 0x8f4295408f82d2 0xfec0d885050c5a 0x208c2ff82130fc2) (w 0x184c17686470c92 0x25fc34e8bab12fa 0xa0413589410ace 0xcdc1ae8ac7135a)) (q (w 0x86c28f85510666 0x9340978169066a 0x6ec0ed85048427 0x19142fd82930362) (w 0x2eac154861305da 0x1a74199897f06c2 0x76e2768169066e 0x18438581590f61)))) (q (q (q (w 0x23c309862d0452 0x5bc0cf81990342 0x25fc34e84ed03b6 0x23e0b483370666) (w 0x14dc29a85251635 0x162c04786750aae 0x1f2a047c24d0ace 0x15b42ea84f10a32)) (q (w 0x9ac13480ad011e 0xccc109812f066a 0x315c4b0408f82d2 0x207c28c839d09e2) (w 0x1edc4cf41598982 0xcdc19981db821e 0x189439b423d82d2 0x17943af823d0e56))) (q (q (w 0x207c28c89f9073a 0x9c44e980ad08e6 0x68426e855902b2 0x239c264816f033e) (w 0xa045358ad906c2 0xcd404781ad04fa 0xccc109824d025e 0x9aa047c169066e)) (q (w 0x23c2da8591077e 0x23e0b48333066a 0x139a0acc3650b95 0xff4352428180f6) (w 0x1f24039829505db 0xa0602e8af90502 0xfa40ec82d5073d 0x684201808d06c2)))))) (q (q (q (q (q (w 0x1cc030884908f2 0x1740b4824b0986 0x1bcc0d08804811b 0x1f240398061052a) (w 0x23457c8281120e 0x2b940b4408d82d2 0x14f4484823c83b3 0x5a419b88ab14c6)) (q (w 0x9344d484df0503 0xccc4bd83370f92 0x19821cfc1d902d2 0xd9c1358269015a) (w 0x137c4828281035a 0x155c0ec839f09e2 0xcdc3e4824d066a 0x7660b4833312f6))) (q (q (w 0x30c4531866b0479 0xccc4bd83370f92 0x9a6209840d02d2 0x5a2140c16f09c5) (w 0x2b4138439f9702 0xe7c11e88ff12be 0x100433a82690502 0x1f244bd81d9080e)) (q (w 0xcdc199824d066a 0x9f413541d982d2 0x1ec07d83610ab6 0x5a4199833503b2) (w 0x6f447987b280f7 0x31fc0ecc5fd0452 0x6640d089b708f2 0x92c0b4816f033e)))) (q (q (q (w 0x212211ec4c3091a 0x2a8c61988fb08fe 0x2c1433783ed14c6 0x18ec5bc84e7028e) (w 0x1e24480893b02e2 0x2b405081b108e6 0x1adc16a88790152 0x8f41b082a90f22)) (q (w 0x1ec125848d0986 0x23c1998337011a 0x93409781690426 0x298c1e6836a80f7) (w 0x762046c4e7164e 0x11e4030847902e6 0x32c046898d1712 0x130c58684730f12))) (q (q (w 0xcdc199824b091a 0x2360b4835306ae 0x22c27283d10055 0x17440c8ab10812) (w 0x1314015408b82d2 0xae0b4840909ca 0x25f44bf81731335 0x20ec30d869d0c5a)) (q (w 0x6bc045802b1032 0x23419183211176 0x29405480ad0142 0xd4c50f826b000e) (w 0xcd4199833706ae 0xbdc126812f02d2 0x5a41aa807b04fe 0xccc135402b80f6))))) (q (q (q (q (w 0x5a419a80fb0ab6 0x22e015807b04fe 0x5a40b7819f0e39 0x3fc484871c811b) (w 0x2a1c2b383c9011a 0x2be414a842b06da 0x155c01783ed0802 0x17fc4318bfd16ea)) (q (w 0x191c32487c90cde 0x2b405082e7066e 0x9ac4bd8005014a 0xc44102831f143e) (w 0x4bc0b48335035e 0x1ec13f82f7049a 0x162017c08b0056 0x198447083690b06))) (q (q (w 0x2a405680a10332 0xcd450f8331000e 0x166c27881a904fe 0xccc0b4405982d2) (w 0x1ec1998058811b 0x22c0158169005e 0xbc046826a805f 0x1ec13f8169066a)) (q (w 0x1ec13f81691306 0x260c0b4402f8056 0x22e259849a80b3 0x1162046c94b02d1) (w 0x103433a881f0b16 0x15b42e684de811f 0x2840478bed09e2 0x287c0568059035e)))) (q (q (q (w 0xac19a831304d6 0x9fc0b4802f0642 0x7fc2c4402b80f6 0xbe030810d02e6) (w 0x194202cc40107cd 0x17642a18169060a 0xe741ae87f880f7 0x20644ab87db06fa)) (q (w 0x5a440f84c10966 0x2cc2047c07b098a 0x17f4302821b0a32 0x63455887310176) (w 0x207c43b848b02de 0x14f438083350e8a 0x4bc047884102d2 0x1df2047c07b1082))) (q (q (w 0x1042047c08f1136 0x2860b48a4712d6 0x10e405183590515 0x239c26080e10ae2) (w 0xac0d7858d12f2 0xf54050853702d2 0xa2a054c07b011e 0x146405184f10b82)) (q (w 0x130407085710872 0xac2c6897911ce 0x1ec04783d502d2 0x28429b80a9035e) (w 0x28b403d40a180f6 0x17542ca8aea8147 0xfd438440a980f6 0x5a403d85b50f56)))))))) (q (q (q (q (q (q (q (w 0x19d429e86510f2a 0x5a405484b30982 0x2843d480a300f6 0x1ec2068ae68143) (w 0xd7427340a38142 0x28405181690aae 0x2860b4807b1016 0x21da051c4f30e11)) (q (w 0x2a603d816906ae 0x1ea4087886f0ebd 0x1754227858b11fe 0x149430484c10c86) (w 0xf5419980a302b2 0x67c0b7823f0abe 0x2a443b81690332 0x4bc03d808f0142))) (q (q (w 0x5943d4407b8b7a 0x157c03d8738811f 0x6f412b81da80f7 0x1ec097810f0ff6) (w 0x28e40c84c28143 0x28c030881908f1 0x2ac405040a39562 0xe74273895702de)) (q (w 0x132425984c50742 0x282054c1690916 0x290414f80a3013e 0xcdc199807b0152) (w 0x5a424584c90966 0x175c1ad886c813f 0x207a051c16900f6 0x1ea427a80a3013e)))) (q (q (q (w 0xccc19b83bf0e72 0x2ec4271409f82d2 0x16f2051c1a109ce 0x16140e8409f813e) (w 0x200437e40a9907e 0x1840b983d30142 0x4bc38b86e1037a 0x16f4191831300f6)) (q (w 0xc8418e80a90f52 0x53c0b4802b013e 0x1c8c01786ec8057 0xc8c17b812f0056) (w 0xae0468169013e 0x1f2c01580a302d1 0xae03d82c500f6 0xbe180825305d1))) (q (q (w 0x6aa03dc0631879 0x26c432a408d87e2 0x28626287da813f 0x1dc40e288e9079d) (w 0x2eca051c02b0ec2 0x2a65bb81d501c2 0x1d9a056c2010b25 0x20542d240fb911e)) (q (w 0xac1a582bb057e 0x27a097c6631412 0x1d5a04fc02b00e6 0x27c3c287790f82) (w 0x1bac0bd876c828f 0x59601587ae82b3 0x1b620b4c68f0e99 0x1be20b8c6dd02f2))))) (q (q (q (q (w 0x5c60b8818302f6 0xba20c6cb190f4d 0xf5a0d5c11b05fe 0xdbc1ed41bd822a) (w 0xed425e8c2283a3 0x95c10888ea83ab 0x1c020ecc02b0cae 0x76e05b80bb17e2)) (q (w 0x1a842f881a505cd 0x2dcc0e481bb0422 0x764596829914ba 0x1cc036877f03b6) (w 0xb342d082730e72 0x1b043538b0904ae 0x180430a85fb1812 0xac19a83330c22))) (q (q (w 0x31dc51e87848393 0x16745848c0904ae 0xb3419986110c02 0x68401581c9066a) (w 0x7263d48243066e 0x7260e483371561 0x1ea20edc4310f51 0x15c43d441ff8ada)) (q (w 0x84e2ad85968403 0xd4211ec7f10f51 0xac1a5423f8056 0x92e2ad826c8487) (w 0x1ea2134c55b0879 0xac2d6426b8b16 0xa5601585ae84db 0x16aa14fc02b0b51)))) (q (q (q (w 0x10a43d442c58056 0xc0621687a8859b 0x1ea2182c55b087d 0xac2a34311886a) (w 0xc7601585c68627 0x170a191c02b0a91 0xac2e243318056 0x9c62ad82708697)) (q (w 0x1ea21a8c5870f51 0xac1a6426784ce 0xd4e0158488869b 0x1ea21aac02b091d) (w 0x238c3d443579152 0xd7633087a886b7 0x17221b7c02b0b45 0xac34a439f8056))) (q (q (w 0xefe45d87a88743 0x1ea21e4c9770f51 0x26843d443cd92b2 0xf4e01586c087a3) (w 0x18421ebc02b0bb5 0xac30a43db8056 0xfd6015865487e3 0x9ea1fdc02b0bb9)) (q (w 0x23843d4427b8056 0x103649e87a8880f 0x1ea2214c02b0cb5 0x156c4ed442d9422) (w 0x10d62ad89c68863 0x26e21dcc55b0771 0x156c4e2443d8ab6 0x116601586d4887f)))))) (q (q (q (q (q (w 0x1ea223cc02b14cd 0x29fc3d4447f9506 0x98e13187a88913 0x2aa246c55b13b1) (w 0x20fc3d440ab8ab6 0x130659087a8891f 0x1f42261c55b163d 0x156c2cc44c58056)) (q (w 0x13b62ad8a3289bb 0x1b42279c02b1171 0x237c3d444f58056 0x134e01584d28a0b) (w 0x1ea21e7c02b079d 0xac0d2426184c2 0x147e015870c834b 0x7ca292c02b0d55))) (q (q (w 0xac3cf41f38056 0x151e015868c8a57 0x1fd22a4c02b0f41 0x156c0e945518056) (w 0x127e2ad849e83a7 0x8da2acc02b0fb1 0xac16e42378056 0x157e4b487a885bb)) (q (w 0x2092132c2650f51 0x156c25d45678056 0x15b62ad86908977 0x183a070c0e10f51) (w 0x257c3d445718056 0x161e3eb87a88b0b 0xc1a2bac5750f51 0xac25543078056)))) (q (q (q (w 0x80e2ad82028957 0x4a1c6c55b0719 0xac3fe40138056 0x163601587b48b17) (w 0x1ea20f1c02b03c5 0x21443d4459392aa 0xbce17987a88b2b 0x1ad2104c55b0411)) (q (w 0xac27f45978056 0x1666015865689ff 0x8aa2cdc02b0dad 0xac418422b8056) (w 0xac2ad885a8b3b 0x169601586e68b47 0x245a2d4c96f0f51 0x1fbc3d445ab8ab6))) (q (q (w 0x16be2ad89488b5b 0x12a22dac02b1141 0x283c3d444a98056 0x10ee2ad843a8b7b) (w 0x1e1a2e0c9350f51 0xac41945c38056 0x171e01588a48b8b 0x1b1a2e4c02b108d)) (q (w 0xf43d445cb8056 0x16e015805a807b 0xb2a2bbc5770f51 0x132c3d442cb8056) (w 0xaf601582bc8997 0x9222e6c02b1419 0xac50142498056 0xf1e1e387a88bb3))))) (q (q (q (q (w 0x1ea22d8c02b0b61 0xac1374395872a 0x176e4ef87a884df 0x27f22eecc6f0f51) (w 0xac2a545df8056 0x178664387a88a97 0x1ea204bc02b012d 0xa8c3d445e58bd2)) (q (w 0x1536015854c8547 0x1ea2177c2ef0f51 0xac408434f869e 0x2a605487a88057) (w 0x1ea2056c0ad0f51 0x156c0e442cf859e 0x156e5ea86e28393 0x1d822f4c9ed1765))) (q (q (w 0x2c4c13441c5838a 0x17f637887aa8bf3 0x2cb2302c57b0589 0x182e3af864f0c6a) (w 0x1eaa306ca5b0b19 0x14d4585460f8b72 0x31fa308c5d70baa 0x95c1b74613833e)) (q (w 0x281c25683308c2b 0x76c44444ad8af6 0x2cc0fb45878b0e 0x2e0230dc02914c6) (w 0xf6a311c1991546 0x12d407046258fbe 0x1dbc2a987aa8c53 0x175c33a80928aa7)))) (q (q (q (w 0x103629b840d0966 0x18b610d80650a49 0x15442b08109023d 0x24c1e1875f04ae) (w 0x26241f886b10af2 0x14dc2eb82f70a42 0x12cc47e840d09fa 0x12cc2eb81fd0aaa)) (q (w 0x82c12140938a6e 0x18fc32c87ab0566 0x15e4162411f8c02 0x1eac2e782b311fa) (w 0x142417b811f0d7e 0x130c0fe85370aaa 0x127c3b7840d0126 0x130c18b875f081a))) (q (q (w 0x1dba049c40d0126 0xc5c26e411f8256 0x8e4208412b835a 0x5bc43b41ad8a6e) (w 0x14dc26485d68473 0x6a44e74327864e 0x14921e1caad0353 0xc840d6440d80c2)) (q (w 0x102c31686ec835b 0x163c26885370822 0x14dc3af83170ba6 0xbdc2e38754862f) (w 0x14dc261812b11aa 0xc8418b879c8643 0xc5e0d68239051a 0xbf444981110f29))))))) (q (q (q (q (q (q (w 0x24c18b83db0c02 0xc9c39181ad0ede 0x15e427581a88223 0x6a629b85d30986) (w 0xb1415985690ed5 0x1eac40f88fd0af2 0x224c2aa899d0a12 0x6a417b8ae903fa)) (q (w 0xc9c29b828d04ae 0x1aec1ed86010222 0x6b404983f10d62 0x15e428c85d08127) (w 0xd3432986bb058a 0x14243b188d50eaa 0xbdc0fe80930aaa 0x4441e184c30256))) (q (q (w 0x6b411c8537051a 0x44615488528127 0x171a095c2f30b81 0x6b411c876f0566) (w 0x4ae049812b0f56 0x19d42bc82390aa5 0x19a42eb85d308a6 0x24c29b812b05ee)) (q (w 0x243c5fc4093835a 0x2a1a095c4550202 0x16920d4c003151e 0x76608d81ad83b2) (w 0x85a0fec3470415 0x2e2c2f881b30446 0x29428241b382aa 0x13e2052c47f0e8e)))) (q (q (q (w 0x258a111c39706e2 0x8e62b180cd018a 0xeda18bc2fb088d 0xacc1a643218722) (w 0xf6c32c8242864f 0xe5e4a2898a8487 0x2c121dbc2290819 0xffc5c643c3832e)) (q (w 0x46c34343ff8d92 0x1ba43708813081b 0x127e03083528823 0x5c43ee44c38dda) (w 0x1ce406c83350986 0x10343e244eb816e 0xfa2206c76b0eaa 0x2427580750806))) (q (q (w 0x6da071c0a701c6 0xfc433f84670806 0x2c00a878906a6 0x29c20b80b701ce) (w 0x2e06780e30e72 0x2ab447d830106d5 0x6428380151272 0x14ec00d8170819f)) (q (w 0x29c626800b130a 0x2c140df400b866a 0x1240a241b782de 0x2b2c14044eb8082) (w 0x11ac3ca41b7836e 0xbac08786091086 0x10442a3840c89f3 0x13ac0a5818f05ee))))) (q (q (q (q (w 0xea4020804909f2 0x6dc19a8417016e 0x114456587390d0a 0x38c00583390872) (w 0x132c3d64049814e 0x1dbc2a380ed05ee 0x204c37686070c9e 0x1d41f5414b866a)) (q (w 0x10340a5875e881b 0x52c08784288297 0x10e418283390092 0x38c00581b7016e) (w 0xd4a024c0a70e72 0x6dc05b83eb00ba 0xed407180a70e72 0xfd2005c00b0092))) (q (q (w 0x174341404990ce 0xdb420b8a8d08d2 0x38e2498789076a 0x38e07184b5037d) (w 0x49c29f828502b5 0x105c071849d0212 0x1e241da836d066a 0x2c2368739016e)) (q (w 0x2b2c20184e881c7 0x18e414288128297 0x52c20b83390f12 0xdb439c80b701c6) (w 0x11b4053802101ce 0x2c01080090016 0x156c2c6400b814e 0xfb44f7806105a2)))) (q (q (q (w 0xf4c35384010806 0x17fc0b7815f01c7 0x20743ff84e307ea 0x3bc03f80b7002a) (w 0x137a073c00b014e 0x1ce20a5c3e50922 0x8400f80cf01ce 0x7e00580a701de)) (q (w 0x138c22780f70b6d 0x7c0a5881d026e 0x3bc00c802100fe 0x240a00fc00b014e) (w 0x1bb43ce81bb0452 0xe9203fc7a70e9a 0x2c07780190042 0x29c00f843906d2))) (q (q (w 0x7e0c881448033 0x235c3f48c7907d1 0x8600c846d014e 0x67c3ff88c909cd) (w 0x2a440718352819f 0x922071caad0e72 0x39e39d872f1356 0x1134271816f01c5)) (q (w 0x140c0018137059a 0x394067846d016e 0x29c00580210006 0x11b428140e38032) (w 0x138a0a2c0190042 0xb3422685ab01ee 0x38c0a28137084e 0x8400180e50032)))))) (q (q (q (q (q (w 0xf82005c0a70016 0x660058137089a 0x860538b6901d5 0x11b4273816707d1) (w 0x82053c0190016 0x6400580a7002a 0x11bc005c00b067a 0x1e4c0ec875c802b)) (q (w 0x80200cc7370e96 0x3cc058859f0a52 0x860a4814308aa 0xd940298a63003d) (w 0x9c20a8a64803f 0x394311801f005a 0x38200fc3350006 0x13c123402d84d2))) (q (q (w 0x1b3418d814300a2 0x3940c880f9003e 0x200a00fc3350006 0x64400f810710f6) (w 0x7e19a800301ca 0x10d400c85250e99 0x2d7431583da8033 0x13c2027caad0352)) (q (w 0xccc027847f0aea 0x2ac402683c50512 0x7e40ca807d0292 0xd8410d833500a2) (w 0x278401040a78322 0xd5c1998c550082 0x860c8833503b6 0x10619a83b3009d)))) (q (q (q (w 0x132027c13f0939 0xccc020804f03ce 0x75c10d80b30042 0x3d41b080b1035e) (w 0x305c0a440218322 0x641b5404180a6 0x8540ef83330082 0x2dc19a83db0c56)) (q (w 0x38427140198322 0x1f455880210032 0x86c05381af12a2 0x188c0c880ef06c2) (w 0x7c05980b101ea 0x6619a800301ca 0xc072819109c5 0x6419a801f0282))) (q (q (w 0x7e2d287388033 0x41c01380219562 0xc7c18d813d1006 0x82013c1090322) (w 0x82020c10912a2 0x6405b86230212 0x20c58381ae809b 0x13e0c88361032a)) (q (w 0x14e07c83590109 0x114c10981c9003d 0x133407082710516 0x21c0588029026a) (w 0xd840ca804f035e 0x4240c8804d00a6 0x9c020803f0086 0x188c00c8127024a))))) (q (q (q (q (w 0xcd400180ef01ca 0xc07288b7016e 0x140200ccb4f066a 0x19ec212401f817e) (w 0x167402484430136 0x10a401a806f06e6 0x13c43a3402786a6 0xfe0e883dc8053)) (q (w 0x2a6a020c2910b19 0x2962026c9430016 0x28426f404f83de 0x1f607084de80a7) (w 0xd52041c2fd13f5 0x102426f4085817a 0x26e07085da810f 0x29e0ad87bf0699))) (q (q (w 0x2c63b781790e11 0x2f6380884d0eed 0x11ca071c4b509c1 0xd412f40e590e2) (w 0x1a3c505829915ea 0x1cba075c7df0c7e 0x5c437f86e302ee 0x3ce0bf859a81df)) (q (w 0x1d3c3d889b30ec1 0x171a07ac7b30ee2 0xf4c327895d135e 0x1dfc345824881f3) (w 0xf6c0398012820f 0x2d0c378874c824b 0x89c1fd8823042e 0x1ee429c8436826b)))) (q (q (q (w 0x1f4c1a081630b66 0x4d40328bd50e9a 0x92411381251356 0x17aa032c341020e) (w 0x2e2a035c07100d6 0x1cea038c09f0072 0xb843b080710676 0x9dc530806b0432)) (q (w 0xa5c14986f1012a 0x1d3c26b87b1135e 0xfc42fd810700ca 0xd0407c83fb1046) (w 0x1ae19d81c480cb 0x61419d8bab01e9 0xf4c32785d900d6 0x1ae1a080f9135e))) (q (q (w 0x2e7c10c803902b9 0x29a403580e71716 0xa5c04a827714c2 0x17ec41185ff10c2) (w 0xfec1fa80f90de2 0x1ec43a784d707e2 0x1e22035c341135e 0x282c038c0b71536)) (q (w 0xfd42ff874f06a6 0x2e2c13b85f081eb 0x83c03382970526 0x17ec10e822101ea) (w 0x1d3c1f880f90de2 0x1ac1a089af0f62 0x1b410780ea80d7 0x32c1a983db0b1a))))))))) (q (q (q (q (q (q (q (q (w 0x57c5e4815a81eb 0x4d65568396824b 0x11ac01a83bd0cb9 0x11ec47c84d30896) (w 0x245209ec41b08fa 0x162209fc42b0ce2 0x14ac2ff8141841a 0x1d8439d83f50146)) (q (w 0x1dc447481c50e4a 0x5cc2f486ee8147 0x50e392873b1876 0x7f20a2c6a10a25) (w 0x1740f1814b8692 0xa720b3c16f02da 0x19c401f4173890a 0xac4079403f87ea))) (q (q (w 0xfe1f6803e81e7 0x282a0bbc1bb003d 0x2a920c2c3270f7e 0x34423941918326) (w 0xf6c31f829681a3 0x43a0cac74f09ae 0x53c0df410f829e 0xb60168aca8353)) (q (w 0xe520dbc3351089 0x53c11b41bf8802 0x74616f84aa8393 0x10c1da813707cd) (w 0x89427f41d78602 0x1ce43af87230dda 0x18942c441d98ede 0x1cbc0f3c7550e32)))) (q (q (q (w 0x7f62e686da83f3 0x852109c5cd0dc1 0x57410ac5e705c6 0xf6c2ff86590c56) (w 0xed45464219922a 0x8de1bd85028453 0x8a402e807503b1 0xcd41da849d096a)) (q (w 0x1ef20ecc33d0672 0x22ac0ec8043076a 0xce400381270266 0x4ce0ec81d7067a) (w 0x1ce437684a90edd 0x242c21383fe83af 0x151c05b843b0706 0x16402180790e72))) (q (q (w 0x1c3d6876f05fe 0x1d7c1da8133066a 0x1342b68b710dda 0x17b421d42478266) (w 0x4cc1da800708b6 0x9a63e383ee84bf 0x186410d83cf0edd 0x128424e885d01ca)) (q (w 0x1ce4134815f016e 0x10c03c83f50bfe 0x285c5b8833500ba 0xed4123825f0f12) (w 0x91e1da805881cb 0x1cea072c33901ca 0xcd412fc72f0fda 0x1fb43774271825a))))) (q (q (q (q (w 0x1dbc13881090952 0x3943f680a284e3 0xcd442e812d0212 0xcd4096816b189a) (w 0x9de0d48c5082d7 0x79a12fc85d04bd 0x1bba0f3c3350fda 0x1dc43b0872509fe)) (q (w 0x1e45ac825f03ce 0x9dc072805d00ea 0x14aa072c33510ba 0x39411441e7821a) (w 0x28e40ea40e582d6 0xde43fb83e282d7 0xed40b5800b0942 0x4cc1da80070876))) (q (q (w 0x39619c80e5024e 0x2ae0558a39106d 0xfe457382f704e1 0x24343de897307ee) (w 0x125c005842700ae 0x4cc19a83b50156 0x10c09380e5067a 0x19cc0eb405783b2)) (q (w 0x175417b88bd16e2 0x49c084833d066a 0x125c21e844f0b5e 0xed4099805701ca) (w 0x1ef441b405783b2 0xed40ec804300ae 0x13c4052405781ca 0xd341198bd48157)))) (q (q (q (w 0x3961ed8659079e 0x1dbc3af89b30f55 0x1964099c7ad0e9a 0x7560b78b0482d7) (w 0x7663ff881d0a79 0x7541f7825f9212 0x9c6114807900ea 0x8de455881d046d)) (q (w 0x1ce43c48bb700fd 0x15c1da88c700ff 0x185c11b827100ea 0x1fa13bc22900f2) (w 0x1e4138823700ea 0x150430b80570452 0x20744558277073a 0x22b430b84b30962))) (q (q (w 0xed430b88ab103a 0x1e65e383f480eb 0x91a03fc3b10dd9 0x1fa114c0750086) (w 0x17b203fc3f50bfe 0x42403f4237814a 0x2edc214424780ea 0x4c4278823684e3)) (q (w 0x1d3211bc05700ea 0x149c307427780ae 0x1dbc5918951172e 0xbc10682a905ee) (w 0x2a6412b855105fa 0x1c8c38481bb0b32 0x30405d879d0ebe 0x345db878904ee)))))) (q (q (q (q (q (w 0x18fc30080b702ba 0xf6c21485ff0c56 0x424123823707ea 0x1d40988229024e) (w 0x96414c424780ae 0xa160d6875e84ef 0x1c8c10f802f0365 0xa140aa8b5d0ebe)) (q (w 0x8dc1ed862b0c02 0x1ce4123874d0286 0x42402b80330452 0x1d40968131024e) (w 0x14fc201825e805f 0x10c1f3812d024e 0x1ce2019c3b500ea 0x10a2093c075025a))) (q (q (w 0x424138412d8196 0x1af43c481270066 0x1d402183b5005e 0x76c24d402f80ae) (w 0x10e2bb80a48067 0x17c202bc18908c1 0xf3c2c6830d057e 0x1d61e9864f14be)) (q (w 0x1bf2052c7c10f29 0x49e3ab872d10d2 0xba2051cabd0145 0x1c2a0a1c2e70072) (w 0x23a40ee81791856 0x10a20c4c7710e76 0xc720d9c4f5051e 0x149a0f8c30303e2)))) (q (q (q (w 0x162a10fc595007a 0xf7c1fa42298946 0x1904193423786e6 0x133430842479126) (w 0x2ec0f9425f864a 0x1c8c0be86ec850b 0xba407e852a8513 0x126207ec3db0c02)) (q (w 0x139a145c01b066e 0x18a453184b5087e 0xa2c484862302de 0xa2e0b784e3066e) (w 0x2bc2fc801908e9 0x298c314839b0746 0x12d42738623116e 0x19ac39c401989c6))) (q (q (w 0x2be0b7828b0032 0x43c0d68c090b49 0x1ce446780b70666 0x17a405484e716ee) (w 0x5bc14580af035b 0x2bc61583350e9a 0x31cc23940af8516 0xcdc057428b816a)) (q (w 0x1c0c4e586a8815f 0xa3e06f8a570c4e 0x11da166c16f0ae5 0x11414482cd0702) (w 0x5bc06f828f0e12 0x37e278835c808b 0x2bc0b7857307dd 0xa2606a83a3008a))))) (q (q (q (q (w 0xa24012801b0a75 0x1ce2012c045015e 0x1c2402280af109e 0x298c01682da808b) (w 0x2cc09b84e3096a 0x35c07f80d5000a 0xa2c012816f008a 0x140b7804501ae)) (q (w 0xb60048025804a 0x1160ea80af0a7d 0x47a059c0db0c61 0x138c27384af0812) (w 0x34c47280af02de 0x35e012882b08e6 0xb206dc0251055 0x27d4273402d8166))) (q (q (w 0x34c0b6804708ee 0x5bc01684db008f 0x5f45c486e2805b 0x1c6400480470e12) (w 0x2cc01280af005a 0x109c06d8b0502de 0x96022816f01ae 0x234a016c3f907cd)) (q (w 0x10fc531404582de 0x11e55284e301c2 0x47c06988b51325 0x5bc27180af008e) (w 0x940b7804509ce 0x1b840c18754808b 0x1c8c0bf876e8167 0x5bc5bc8709015e)))) (q (q (q (w 0x23344c940d3808a 0x1140b7840901a6 0x2154215404581aa 0x35e09f877c81a7) (w 0x114057801b0a7d 0x15441a2861481b7 0x940b7804681ff 0x2bc02280db07de)) (q (w 0x28143b9402581aa 0x2be12582f4808b 0x26aa06ac26f0589 0x139a06dc55b02f6) (w 0x4c1ed4047808e 0x6ba09bc227023f 0xd9c2ba417d8126 0x4542144183878e))) (q (q (w 0x17dc4de8222822b 0xc042de41d595ae 0x92e0a681468447 0x1b8208ec11d0841) (w 0x13543ad426f85a6 0xa2639a879b0dd2 0x1dba145c5cd0dc9 0xa3e1ed8b590026)) (q (w 0x1240a8822909c1 0xf6a114c41b02de 0x97c0d7416b82d6 0xb464c7809e859b) (w 0x27a16dc5b318fd 0x104c27342e38236 0xc0e0b7826905eb 0x1c12168c14f05a2))))))) (q (q (q (q (q (q (w 0x53c2878179116e 0xb443ca43058ed6 0x1b8218dc77d05a3 0xea402c431d8b66) (w 0x14a18fc05d105a 0x1d9a192c31b0802 0x92e168814f0496 0xcde37089650df9)) (q (w 0x1d543b185cd101e 0x1e221aac3f50d02 0xc7c2e54357809a 0x18f442183550236) (w 0x92c39987890836 0xbec47a424b864a 0x17ac2fa822b124e 0x1dbc3e087ac8457))) (q (q (w 0x2e7c319431f8ebe 0x70628d81c0864b 0x9142ab88911329 0x7060e089570a6a) (w 0xbf42e2820d079d 0xd563af85cb0e46 0xdac26582f703ad 0x153c0d78241048a)) (q (w 0x7041bd835504be 0x53c3af811b0142 0xc6c200824b0636 0x53c19f40a18ede) (w 0x2863ca831f0142 0x53c40d88b701f5 0x3ec20284e681f7 0x53c0b7826905a2)))) (q (q (q (w 0x55c09b40a18142 0x1d840e0c09f03e6 0x90605081d78eae 0x19b4122c01b1561) (w 0xf6c2e5865912ba 0x904171877f029e 0x64c27142418142 0x30ac382424b8992)) (q (w 0x30ac37e425f9116 0x9043ca42d18dc2 0x1e24061887c8483 0xafc17d80b71536) (w 0x1b403385670576 0x9243f682270432 0x2843d3875f0f56 0x2863b787950482))) (q (q (w 0x14fc6308c2b0e11 0x284120c179029e 0xb8e0a781888143 0xc6e23e847b07e5) (w 0x93a050c0a10edd 0x23dc1a9822d0462 0x21743628764849f 0xc7e25184b50966)) (q (w 0x22dc38082c10109 0x1b9411284ff0e36 0x2160a78af90826 0x296a1aac85d0b8d) (w 0xbf407285c71766 0x272072c7150e9e 0x4821acc5b315e2 0xdbc09d812184b2))))) (q (q (q (q (w 0xd641aa842906a6 0x32c18f82a50dc2 0x1d5c3b0874111aa 0x160c13442a58906) (w 0x144218fc16f029e 0x1cc490425384a6 0x17fc3d586c50f0a 0xd5642e814f07ea)) (q (w 0x24110821d12d9 0x32415383cf0386 0x29ac17b80b70186 0x17540e48273050e) (w 0x10bc2278789065a 0xee20e1c0a1084e 0x12ec47f81c30aba 0xee20e1caad0142))) (q (q (w 0x153c16683670d46 0x20a143caad0976 0x1d8c3a8872704ae 0x12ec43888fe854f) (w 0x862166caad0d46 0x6cc2cb432d97ee 0xf4c327810d05fa 0xd6605b85048367)) (q (w 0xd861e9864f02c9 0x7ca1b2c2e50531 0x7a453485f50172 0xa1c38787b908f2) (w 0x44c39384b5116e 0x1e0c04f810d022e 0x244c1e9864f0ec6 0xa1c0e140b9955a)))) (q (q (q (w 0x2ab448980a10966 0x128c25a8354822f 0x15f426f41c38142 0x118c1ee8084850f) (w 0xfb43af8af906a6 0xfd4338814f09be 0x22dc0868728810b 0x80c3b28711013e)) (q (w 0x156414f82c10af6 0x14241e986b9010a 0x70c14387890716 0x2ab405c81171352) (w 0x7043d840858142 0x9140e440b98f06 0xfd42ff814f02be 0x4fc204828a822f))) (q (q (w 0x11dc239836d084e 0x2dc25984df07da 0xf0c55841c3822e 0x17fc0a7815f0392) (w 0x118c06b420387ea 0x28426f83ed0406 0x2ac45d9870081af 0x9160a7815f03e6)) (q (w 0xa1e0ae8be30429 0x55c0398bb30179 0x91406482871562 0x120406b809d0576) (w 0x53c25981c30f12 0xfd42ff83d30c9e 0x75c05c83db0c56 0x35e0508085013b)))))) (q (q (q (q (q (w 0x26d403985390f09 0x2fdc10a41c3829e 0x75c06b81c302ba 0x193c2ff862b010a) (w 0x1dbc1e983f507b6 0x12cc2c384de810b 0x12bc258857481af 0x12cc2c28aea842b)) (q (w 0xa7e05080850517 0x89c44f85b30e15 0xd9e2d980bc86ab 0x864558815700e6) (w 0x17fc240824506aa 0x53c1fa80b903ae 0xa7c3c480a10966 0x2e6050808501ae))) (q (q (w 0x26a404788ab15d5 0x75c0e1832c811f 0x28404280b9011e 0x312c18f40858ede) (w 0x1dbc12080848173 0x35e0508a51010b 0x14b42a583ed00a5 0x12cc3f682f70bae)) (q (w 0x1e9c3b783d30d4e 0x35e04280a101ae 0x70e4d488ab1135 0x90604280a101ae) (w 0x84c122c5390f59 0xa7c2018580853f 0x1e9c06b87ed10ba 0x1dbc12080850142)))) (q (q (q (w 0x139420186ec81af 0x5bc0d484b502f6 0x21405080d70ede 0x35e4a680a0810b) (w 0x170c46a810d1769 0x137c17b84130b8e 0xee43c4844f11ce 0x28425d82cd11fe)) (q (w 0x1e32120c0d7010a 0x2ed42c485e90366 0x171c2ff88d514b6 0x6ce04280a107ea) (w 0x1d7c3a68b3b048d 0x214120885d0f56 0x91e305834c8483 0x239c47f844f0771))) (q (q (w 0x1d5a14fc4bb059a 0xdbc1a984290242 0x1eb2090c13b0c2a 0xbdc14f875f0bc6) (w 0x22dc0b18c7f048e 0x21405082410e9a 0x24a444a40d781ae 0x17243c486e109be)) (q (w 0xf4c3538757054a 0x2141ed8601054e 0xbdc2eb852d038a 0x28425980d70366) (w 0x93c16d86da8277 0x19b417e80e50b92 0x7142eb852d0276 0xf4c35381b305ee))))) (q (q (q (q (w 0x284259808501ae 0x58c63f812081af 0x2ea406b874d0326 0x4cc04280a10906) (w 0x35e04283d30c9e 0x28406b828b011d 0x23c04e80a0811f 0x23e3b7808502d6)) (q (w 0xb2a04ec0a114a2 0x18d40cb864f0f76 0x205c59687a70e46 0x1d3406587ab0566) (w 0x2740e987890ebe 0x2840478aad1752 0x23c25985a9010a 0x2143a6409d8142))) (q (q (w 0x29c59d875e81af 0x11f41bb40e590ba 0x297455c84690cce 0x2bd424d800f082e) (w 0x61431a867d0212 0x26cc17f864f014e 0x12d43af87ab0f5a 0x1e240658bcb01ca)) (q (w 0x13dc04e80d7009a 0x1dbc04783d50142 0x193c35c80d4811f 0x18d42bd82ff1072) (w 0x1d7c59687ad0c6e 0x32c5e587a70f56 0x2143a680250f12 0x23c0b78ba90172)))) (q (q (q (w 0xd8204ec76f0142 0x7dc0ee86f505fe 0x2f2c0bd85850ebe 0x14fc25a831f1756) (w 0x5bc3a6809d029e 0x21604280a1011e 0x5bc0c88a6d01dd 0x14fc25a8085013b)) (q (w 0x1dbc050808f029e 0x23e17e81e6810b 0x28639088b70e0d 0x424259898115d5) (w 0x22dc0318947133e 0xde42c5878880c7 0x207c03b871f021e 0x100444d8a510946))) (q (q (w 0x16cc36d80630e36 0xfd42ff8709116e 0x1de2d986da80c7 0xbf417b82c100c5) (w 0x13245d386ec80c7 0x18c2c682250e46 0x18e3af87ab05fa 0xdc006825b10f9)) (q (w 0x15bc2c4808303da 0xfd42ff8723011e 0xaec1e783db0c02 0x27c2041c5c7057e) (w 0x20c2648ba7044a 0x18c2e383cf0582 0x18e3d687ab0ebe 0xf3c09c82330639)))))))) (q (q (q (q (q (q (w 0x8cc03b40838b8e 0x50404740778e4a 0x1c8a047c3f50bfe 0xbf416087090496) (w 0x1c8c435889e814f 0x29e053858d05fa 0x92c1e7808f00ed 0x29c2e382c10e12)) (q (w 0x1eb403187ab0ebe 0xcc41e0852280c7 0x1b1436181cb0576 0x150c1e981e90b8e) (w 0x1eac3af82ff0af6 0x6c4150407780c6 0xdb420b87c3110a 0x1e2406c89a308e6))) (q (q (w 0x14bc29881a706c6 0xaa446a8139057e 0x1ac4162860314be 0x142c32786b90d36) (w 0x1d8435683d307e2 0x14ca047c57b0eba 0x171c15d81cb0a72 0xcc40fa86c50782)) (q (w 0x15ec17f83d30d86 0x1eac04781e90f56 0x1dbc031808500ee 0x175c36785d480c7) (w 0x23e0cb8b8880ef 0x22c259830115d5 0x1b3c47340a780c6 0x12cc04182f70bae)))) (q (q (q (w 0x1ae405380b98ec2 0x1d943ae83d30d4e 0x1b62053c0850ec6 0x12e406f40d78b9a) (w 0x23c0c980d681bf 0x203c1808b3b160a 0x105c03181db0f12 0xfd434081090116)) (q (w 0x266408480a70f56 0x8dc0ab80268117 0xebc4f9836a81af 0x1c440c980d70f0a) (w 0xc041d48789101e 0x126c24e8033082e 0x22c3d28729096a 0x4343d583f50d02))) (q (q (w 0x2144cc8483014e 0x1d62045c10900c6 0x19e4211845b12ca 0xc2c2358001088a) (w 0x10141f383a9012e 0xec460480670dc2 0x3402e8689029e 0x10a41fa85ff02ba)) (q (w 0x1de17b80768003 0x1d943ae80e10106 0x1d841e986b90d4e 0x25e3b1875b0002) (w 0x20c453881f00ed 0x1a9c3b2875d012e 0x10a405b83d30d72 0x1d8c3ad80010ec2))))) (q (q (q (q (w 0x1d642d982128003 0x10a43b2814f0002 0x6042808b00c6 0xfdc01183791771) (w 0x1df2011c4f107a2 0x16cc3754083813e 0x2abc4cb40978e0e 0x15141f383bb0006)) (q (w 0x984376840518ae 0x5741d8805d09e2 0x20c01183f50bfe 0x13c41e88aea8007) (w 0x16cc2e140d781c2 0x53c06b878913f2 0x21403180030852 0x17e02f822a81af))) (q (q (w 0x30c02f89650dbd 0x8c3c489f90d1e 0x17fc0ae800d01ae 0xf4c1fa84290c9e) (w 0x18c042814f0006 0x20e04580828007 0x280206bc1690f11 0x229c1b580a312ce)) (q (w 0x1fb403b879c81cb 0xf4407288a7103e 0xf4c35c86a709e2 0x16cc3774077816e) (w 0x17e0a781c700be 0x92417c82fb134d 0x30c02f80e58fda 0x57400680770f12)))) (q (q (q (w 0xfd4214864f0bfe 0x18c042814f07a6 0x22c00087ab0006 0x2ee2000c7ad0106) (w 0x7fc004826b146a 0x13c424a82650007 0x1b84017840507ce 0x1740a783b11812)) (q (w 0x1ae42ff80b902ba 0x29c1e983f50d4e 0x2143b187650eba 0x17e03180010116) (w 0x574558850506cd 0x10a404f85ff016e 0x2203bc14f07ea 0xc1808bb906fa))) (q (q (w 0x174376840507d2 0xfd42ff815d0762 0x1dc01784f104ca 0x20e1ac842880ef) (w 0x30c3d580e50f4d 0x17fc0ae80830f12 0x1eb403b83f50852 0x22c031808500be)) (q (w 0x2ac06b405f8002 0x17c04583f50bfe 0x604280630002 0x22dc46e89650511) (w 0x237430d828880bf 0x22dc0c98101020a 0x1c1406c810f029e 0x1e642e382a90582)))))) (q (q (q (q (q (w 0x1de17f85bb0236 0x9d412e832502b9 0x10a427a85ff012a 0xbfc03b83f50b8e) (w 0x18c14680010ebe 0x20e20082ec80ef 0x2e6445b822d11b9 0x7a40e580270192)) (q (w 0x1c1452f8793021e 0xf4c327895b0582 0x17c0a640278236 0x1e641608705004e) (w 0x256c0a7810f0236 0x9e2dd83d30c9e 0x9c295820d02b9 0x17fc3af82ff03d2))) (q (q (w 0x21403b878907ea 0x16ec0b5800100c6 0x29a403a40278002 0x297c0338b9f0bd6) (w 0x1c9a02fc3d30c9e 0xb042e3407581be 0xcc06c80750e12 0x1d608481db0a0a)) (q (w 0xd4c024801100bd 0x55c06482868023 0xd6c1ae84170022 0x1e24089810909e2) (w 0xfd42ff83d30c9e 0x1eac15d83db0c56 0x16ec08680750b8e 0x9c031808505fe)))) (q (q (q (w 0xa2008c0010ebe 0xa632182e9049a 0xa4304835902b5 0x9d462c402985fe) (w 0x13d429581cb0186 0x1e240f485c70852 0x1d7c17f80110052 0x40318085051a)) (q (w 0x2140554011804e 0x9e0088063004e 0xc3404c82b510e5 0xfc42e3836f0bf6) (w 0x401387890196 0x2143ae876300c6 0xa600888d50e82 0xa4013812d0f11))) (q (q (w 0x1d32013c0110e82 0xf4c32787ab1366 0x1dbc0008011004e 0xa0c064813c8003) (w 0x17fc22c8373037a 0xfd434486810ce2 0x1e8c14187988023 0x1d6c17f84ac804f)) (q (w 0x11f423d87cf0506 0x168c5d58c1b004e 0x53c0a8810f029a 0x1b0c0ba878902de) (w 0x941fa868107a6 0x11240aa803e804f 0xa0c0de84590452 0x1e643c183730b16))))) (q (q (q (q (w 0x1a042ff87890f46 0xa601283f50d12 0xa6a01fc0850f39 0x1ab45ca847d08f6) (w 0x1e5c2d9879b0af6 0x44182888b0e0a 0x1a9c0bc8789007e 0x941e986c30d72)) (q (w 0x40a780270052 0x26ec1294011810a 0x2214252850b0c06 0x162c3bf88970f0a) (w 0x1dec07d85b30836 0x206c3c087570ef2 0x1e2401380290022 0x1ac41e986b90c9e))) (q (q (w 0x4012814f07e2 0x5ec19b4011810a 0x14bc18d402782f2 0x15ec19886ad0a9a) (w 0x142c60d802985fe 0x222c38287970b66 0x304c013811b060a 0x5e40bd87890f9e)) (q (w 0xf4c36186b90d4e 0x40128085029e 0x112013c01107aa 0xfe0a788db0322) (w 0x1c84022cc2b16c5 0x18e0ba814f02b2 0x1e242c584a30501 0xa43cd4075804a)))) (q (q (q (w 0x1c143cb85b30a16 0x1d43ad83051116 0xf54013803f00c6 0x1a9c35c86c30022) (w 0x214012878907a6 0x40a7817902f6 0x167423e865e8023 0x8dc0aa806f00d2)) (q (w 0x9e012878908d6 0xa74024847d137d 0x129c2528027090a 0x1a242ff8681037a) (w 0x943c4837307ea 0xeac1b1827a8053 0x1ae4183830b0832 0x1a5c1fa868907a6))) (q (w 0x5ca01fc6930d66 0xfc1de802706c6 0x1a2434086710d2e 0x943c4837307ea) (w 0x4f 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1116998273186660383),(1,2821381867769768285201828621824797949308256370),(5,14161666199),(8,74961444461316536950857759),(9,15975173128198677585934),(10,118211393142935),(12,64986883968161582362599568),(13,1286289),(14,118211594018951),(15,11437526309087280939033),(16,927828394320805910),(17,626472622171585117411285262450),(18,1761313),(19,483221566516121128120702888693381336391706),(20,2535600813079237224365342238957594),(21,6862891436128807936022),(22,954876934013198478),(23,14698537099),(24,128103306305670),(25,990912328974418034),(30,139104932405362),(32,2398324453952643661847),(33,8338914727844826472562),(34,69519064506113332699734049),(35,119861197144221),(37,9335043406478376927403),(38,15503909071),(39,2250764014361141116938),(41,139103724765391),(43,132505849290905),(44,132505044336782),(45,539804123671144490682269941792),(47,309521582225609273071271796742),(50,74962256289203565623779360),(53,614090802672497257325397278751),(56,127007485247511),(60,819702963084976142),(61,100949475365900790123454481),(62,981902930227085426),(63,79166984937498),(65,9298276038363789779086),(66,1117019714067316767),(67,14765686929),(70,4169428079254035685393),(71,14228365457),(73,139104395567159),(75,1139537156407230480),(77,9335174017465445892210),(78,8117499743118789156897),(79,43432857034778),(80,1085493960878817304),(81,8855301948774225772656),(82,8043343401828873404447),(84,968361891083722866),(86,9187564043225106022514),(87,465521978768795551508016021619),(88,105563317084191),(89,7084387473003888517145),(90,64078972100324597892792456),(94,708166387603330048300157231130),(103,116012369846425),(104,118211594100883),(105,1292577078822617119),(106,63145956778113885530151118148204986424),(109,614076294640216609290952581153),(110,118211795673235),(112,995415378846400626),(113,120410483196061),(115,74962256118053584033284126),(116,13577366650333038239821),(117,71946777681972486200700469567958466566),(118,11806479192865621934097),(119,864778000075456545),(121,11806208973589176360985),(122,282276625491981290012196208671),(124,74962256118053577792389152),(125,8892258490609593229343),(126,2213875031462415384582),(127,34759015656392787813941270),(129,1139547611097325760),(131,614090802635648843658031538208),(135,981886983817388059),(136,139104931954745),(138,409845160357314579),(139,927843779967442966),(140,1824007878944710662),(142,3763581697431596916742),(143,292760366205886478),(145,13892722721),(146,14943150779228091572246),(147,708163969013848118374596878394),(148,1139531115805499549),(149,547233880043450850055872970886),(151,4237642536536581450522740695042061408007585844),(153,96723363845181756778397728),(154,76171514199764863515476083),(155,508942494168506382),(159,864735114222419999),(161,1414163272303001611),(162,15053047625036465766440),(163,623987673857896919474481913882),(165,777520040665282849765950103585),(166,8043708259925788049435),(172,8486367044206531452959),(173,1288047087694594070),(174,1288047087694594062),(175,1288047087694561294),(176,1288046537603203086),(177,1116998272919207993),(178,1441214007528095800),(179,4828538781645542729975934756331812396978151442),(184,711652313672458273),(187,11437526317885521584153),(190,1139543208956854327),(193,75264155653179249926963314),(195,16979845277),(196,1080969474289303585),(198,136355549855849),(200,13892821145),(202,8855473083357954768918),(210,111234457600773039487164461),(211,222104838832168),(212,932345738648887327),(213,94905288935630121780789279),(214,532372553467179682164659855415),(218,3800263490556664102922),(219,10552406893405934149686),(223,1085493968463601778),(224,508950192964501535),(225,1135039612752453839),(228,7600896313663080882198),(231,9298280541963484414134),(232,65894057876106442438860822),(234,3991988576411953850705612070411677629077864454),(235,72543150073141387529027615),(236,120410416357529),(237,120410953375858),(241,130868618315755808209649678),(248,114859537981668596111482906),(249,43432857034774),(252,58035302241952127665831950),(254,5756032705079997095964),(256,134154512908402),(257,8080601748064751050774),(260,1135041810433212531),(261,777520040665260331767880409137),(265,6862837349504315031583),(266,1040453024656056434),(268,58030837683970551069270030),(271,76473745650164371492618354),(273,1121520566727778418),(279,1035946125755531464),(282,33852284366665173325643792),(283,463918595677175822),(284,7504776310391119793763775733227530),(286,842271545871089778),(287,1441187618644951072),(289,35738154893360),(290,1134969232866893856),(292,62126769504288),(293,16979828889),(298,11437373171306787553299),(303,65893541430376653316694040),(305,1121520564580032626),(307,102816350888050),(308,8892195421527541555231),(310,1693419988130136120),(311,708157922834867706985820971030),(312,819702963084976154),(315,11437499269896189689875),(322,355814609279770649),(327,8855301925676024848398),(330,1693419987324829752),(337,1139543212379791474),(342,75264487649531630877671568),(350,35736879628313),(354,1693419988130267192),(355,136905372393641),(357,11807033205447031390240),(359,136901345615986),(360,837755846246203408),(361,10551893412126692392977),(363,136905372278937),(366,35737886261265),(369,1080969471201648671),(373,86446239720617418101612566),(375,139104932913266),(377,1139547611097440370),(378,16174547089),(385,1085473073916026911),(387,50583642456090),(389,1558296054712582170),(392,118211661160562),(393,1657386792527921232),(395,503638508511097501599067267999990800597032),(400,626472924403049035413115551896),(401,1657386792527921200),(403,11806461178467179749408),(404,1035927979517337616),(405,623997044324473749823011897524),(407,1040455773166624950),(411,932347381339586576),(421,1711436585662906428),(423,995413729176305778),(424,136905641074802),(425,17594266599438),(427,15503843414),(431,13960224925),(434,93693927983656080322551830),(439,30790016974870),(442,1288065229636419601),(451,136905372598441),(452,127008022667399),(454,9298280541963484291187),(456,1139547611097522345),(457,12027736552154121953286),(463,544983387359035417),(464,396364600662482975),(467,1035946125889773774),(472,1288047087694594065),(475,508963386432938001),(479,139104328786034),(484,120410953326706),(485,7600761203478323535903),(486,1121528813870293106),(487,35738154827808),(488,1139534964968824946),(489,413),(491,66528238829624),(492,1504317188130594886),(493,432),(504,420),(505,3099417838839076028432),(506,428),(507,132505379938511),(508,116562259992721),(509,424),(510,1135039611141693582),(515,124259646742642),(516,14228791441),(517,1121528812594897041),(519,16979845265),(532,17594266632214),(534,1121520566459342962),(536,9298280541963484373107),(538,1040451375120064627),(544,9335174030110970667191),(547,7504798598752878630140239046606888),(549,1558296054712647754),(560,16175030432),(562,12618117929805699014681),(563,1540279456911474710),(564,1540278906820018198),(580,1017933926738862194),(581,13490462865),(582,1135044010866090099),(583,1139547610090455154),(591,17594266599441),(603,1139547611030315221),(606,121510733349021),(608,1099002568590942322),(609,79166984937494),(610,4464580488031405129753),(611,8486213926214093299735),(613,1139527816330846322),(616,139104932995150),(619,1080990366620844071),(620,6862837357200896417807),(622,9335169523759611019379),(630,76473708756653131980701811),(633,13872496542762007986201),(634,32989308665882),(642,120410952876146),(650,132505916399761),(654,11807051150018298118176),(655,3221569574),(658,56628540211214),(668,563012080190840864),(669,864778000343957537),(671,105563720744993),(676,292764764185214993),(678,7627097171416228316218063256559649),(680,517946946456313882),(684,66527433523256),(685,9150449851753615007760),(687,1121528264047370354),(689,111829881506892948957519927),(690,7933045807684426907800),(693,563016481593032760),(696,56628540162062),(699,1017931725836279922),(708,10551803340134145040398),(710,35737886392352),(712,1139547611030061237),(713,1139547610090717298),(714,139104932921458),(716,517946396431958042),(717,11806208973589243494429),(718,463919145969901590),(722,17044175241230),(723,684626312559992856),(726,1121528813869965426),(727,9335038907277064642675),(728,62129386946608),(729,16979796113),(730,63779392602162),(737,62266394973562410019053594),(739,35738154893344),(742,35736275640337),(749,139104932823154),(750,118211795402866),(751,1950094374927065105),(752,139102248362098),(754,1085493968799195250),(755,1441187618913386528),(756,14698094737),(757,213856219643910),(759,218254266155014),(760,213308745809960),(761,34456525915544702910005266),(762,222652312666118),(765,3449143),(766,1116928445407166496),(767,3514655),(768,3547451),(770,13872514559911175979064),(774,9150404799259365212192),(777,869283242459783191),(782,3186987),(784,2140020494574620327942),(785,13893116061),(788,995413728974577778),(789,3547439),(791,34456378341592113233592338),(798,3408064),(799,3547447),(806,11806479192865622130736),(812,3547457),(815,27506272503542194532073478),(818,3318087),(821,85771570913311),(822,7600923335263932358715),(824,3514703),(826,16174973137),(827,14698545352),(832,3514711),(836,3514715),(837,9150512907648506642489),(839,10551929453568162258970),(845,3449191),(856,3449203),(869,86446239585456102966550542),(888,544971292731113504),(931,1017933926738837618),(948,37783396483980339681173563),(960,7600923336367873310753),(965,119850727104539),(967,8855256894083166822423),(993,13208413754460270542886),(998,13872496542763753201752),(999,8486484160886587252763),(1001,544997681681326112),(1002,3481959),(1007,3547423),(1008,1360143716006101034),(1009,1441214007528063008),(1011,2398310943702107897862),(1013,114363101986887),(1014,62126769537056),(1017,11437526296992653131814),(1023,14765531289),(1026,16174932128),(1027,16174882976),(1028,10552519497145816055840),(1030,544997684231733304),(1039,16980353224),(1040,86446239810705903323439126),(1041,3481903),(1044,139102114029721),(1046,12765664862997775466522),(1047,9335137985368885264541),(1051,139103053766856),(1052,3416445),(1057,3416411),(1061,139104932995256),(1065,139104932528242),(1067,24181431293125797785845777),(1068,120960977617035),(1070,1135012671697158205),(1071,225331384312115152915699851293),(1081,34456636623030742931537938),(1082,7084369466306188484638),(1083,16980517024),(1087,105561236906039),(1088,136352327213111),(1091,1116976274834137143),(1094,708163969235181989925675597855),(1100,14698537120),(1102,1139547609218121885),(1105,1288072926217846806),(1109,14832853192),(1112,16174547101),(1113,14765531281),(1115,16174522521),(1119,16711614569),(1120,16710967353),(1125,105563585519647),(1128,1135039612819579088),(1129,1679520),(1130,9150449853955188408377),(1142,819734300642762767),(1143,1360149214235279398),(1148,27506161805062804009533446),(1156,711654513233231905),(1162,3506368),(1164,1080977173152120881),(1165,5756032738067560767504),(1166,14430126215),(1169,1035946125889749192),(1170,13893116049),(1173,13208413754460270772294),(1174,13892821137),(1176,136905574195431),(1179,136904768413849),(1183,1842040971433844776),(1186,1135044011469906035),(1189,1581086),(1191,8486488679886492393677),(1197,11806479192865622130720),(1198,1441214007528095776),(1202,13892788369),(1208,127000640020519),(1219,9335174029560409325768),(1224,12765709898993713274909),(1231,86446239720617418101612558),(1234,6287829244992428595538186706436102),(1239,9150666030035837517881),(1245,96718677800186443045756969),(1252,136904768422005),(1254,9334903784441547784225),(1255,9187564043226314096808),(1256,12618090908207934595091),(1258,1121523315976560841),(1259,127008022913159),(1262,117276946628805965713432614),(1265,932331994753802273),(1268,13208990287230585585702),(1275,136905573720217),(1276,963870386419859479),(1279,9298194926832661831741),(1285,10551929453568162258958),(1289,1135039612819472587),(1290,9298280541962209190092),(1303,136904701190297),(1311,16711614624),(1328,213309618290737),(1332,222105711312945),(1333,139102986346675),(1341,130304208887976),(1353,164380478373928),(1356,11437499272096421175334),(1357,127008023109782),(1358,968390482010407062),(1361,121509927714973),(1366,1859699),(1368,113260302041103),(1370,117657945710681),(1372,12617969311018801094687),(1373,7600896314770914394139),(1377,927847086958313487),(1378,164378196393990),(1379,1581110),(1380,986406529182908563),(1381,995415378779332754),(1385,1135026967093182620),(1390,1135026966354985116),(1392,7933045807683017572498),(1393,13577348635934797389872),(1397,16175038676),(1398,1121524415823773900),(1400,9150422813659485626426),(1401,1080981022584717456),(1402,11437373169657520111647),(1404,132505178193935),(1406,136902688170168),(1407,1121514518809747640),(1409,6863008536317665730587),(1410,14698152093),(1415,9298194954321929101383),(1425,747734221765796387574675292166),(1437,85765866643483),(1440,8486186851288941322263),(1452,131954281414705),(1453,15435489319),(1454,1360213543517290510),(1455,11807051219837286547504),(1459,12322888959833724805134),(1462,11143175525098584375334),(1467,13892845713),(1468,10738704529),(1472,14765531293),(1473,14698422429),(1476,14228390033),(1477,1751930493697449994),(1479,14765686991),(1480,136905372541104),(1486,61479310120983581738122350168600051751),(1487,222653185146895),(1489,950361788171845811),(1492,16980336800),(1493,16979853469),(1497,14765203601),(1504,13824679951),(1509,136343804387383),(1510,1121528812259319953),(1512,10551929466762301792281),(1516,9663930383),(1522,136905372786872),(1523,117651435413527),(1524,1121498023584923801),(1531,16106659889),(1532,8154420235271450837128),(1540,927843788423381007),(1543,6862891436128740794384),(1550,8117414155483744403483),(1557,10537345169),(1559,8043618171438351753274),(1561,8043492068451037167649),(1563,1288079523287638033),(1564,86447494243330726261031036),(1576,1499166),(1584,86871082803233),(1599,83566574952471)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2574519 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x58432f800f0f85 0x3e22f847d08ba 0x20342df834915c5 0x15fc06a403f8f9a) (w 0x1140ac40498576 0x40a7853f010a 0x8dc2438468808b 0xcdc0a6406386e6)) (q (w 0x5440a9811b00c6 0x53c0bc817b0f12 0x941fa8681008a 0x7545b340698002) (w 0x16741d681550192 0xfc434d83f50ce2 0x1be0128789083a 0x1d9203ac14f0605))) (q (q (w 0x1de37086fd0b66 0x13ba045c16f1755 0x1e14587892b004e 0x1e240c4850b0116) (w 0x1a6c0a7853f004a 0x1d4171402787e2 0x3c03740998002 0x943c480e9075a)) (q (w 0x142c2ff83d30d4e 0xc2c18383f10d36 0x2f2007c3f50d12 0x14fc00787811856) (w 0x9c1fa85ff029e 0x1143d5806900ea 0x21400080250022 0x124097400f8132)))) (q (q (q (w 0xfc3ab847d05fe 0x3c25384a50052 0x1ae4353864f0f12 0x1d401383d30d86) (w 0x1eac04c801100d2 0x2140008025008a 0x14fc04587ac801f 0x18ba013c001029e)) (q (w 0x1241b8847d0742 0x26ec0d5876903e2 0xc1c20e82d105fe 0xf4c36186b90c9e) (w 0x1532014c3db0c02 0x11f41f983130b7e 0xa425384a5007e 0x1a9c0bc817b0f12))) (q (q (w 0xf5401283d30d72 0x3c01387a70a16 0x14fc3d5806900ea 0x4022814f0022) (w 0x53c29f817904be 0xf6424b400f8002 0x12d4234841701c6 0x2d9c1f680e28023)) (q (w 0x5bc1b9801102aa 0x1a0433880250f12 0x1c8c022877d07ea 0x274007800102ea) (w 0x5d40a78723096a 0x63b7800f0002 0x8fa007c3870159 0x6ba008c2af0462))))) (q (q (q (q (w 0x44412440278816 0x2e0430982ea8053 0x10d440f803f89c6 0x11c22684ce808b) (w 0x184c23984e311a6 0x6640234049816e 0xfd42ff804905d6 0x1161fa85ff008a)) (q (w 0x1143c480cb1041 0xcd43a683f50bfe 0xfd42ff803e808b 0x2082022c04501c2) (w 0x1e2406583f50bfe 0x11619a874d008a 0x11dc271837f1155 0x11408b80b70c26))) (q (q (w 0x138c24588aa808f 0x1a65c181c88093 0x60a024c1a10091 0x80a037c1db0792) (w 0x11402387890196 0x16da022c3350e9a 0x188c391404786a2 0x32c214875f021a)) (q (w 0x1141ab8ac7008a 0x1d60cf8460808b 0x73a042c40106bd 0x5bc44c408b955a) (w 0x139c20986e08133 0x1845bb86ec814f 0x32c0b7878b0b4a 0x26401287890e9a)))) (q (q (q (w 0x19aa055c335008a 0x228a056c16f160a 0x17a425a83cb1676 0x17fc06580ad1166) (w 0x1d34012878907ea 0x2b60558335008a 0x32c3c588a30ef9 0x943c483f50bfe)) (q (w 0x1d3405580ad0173 0x1163af8335008a 0x2ae0dd83650ae1 0x943c480cb02a6) (w 0x6ec03689a4815b 0x7b43104035806a 0x55c2b885250072 0x2a7201cc0c1018e))) (q (q (w 0x561b58379002a 0x18fc0ad803502bd 0xe1409540358fbe 0x2b4c067847515ba) (w 0x6443ff81ad1132 0x31fc30987891052 0x2f60a780b70196 0x2d2064c1d918fd)) (q (w 0x10541d1839b1592 0x6427388d315e6 0x31fc30987890bd2 0x2d605b814f0196) (w 0x1f2067c2b70529 0x124370407d837e 0x1d743b0875700f6 0x941fa86710f12)))))) (q (q (q (q (q (w 0x7c3b1407b808a 0x1c8206ac1bb0dfa 0x169408680ad1706 0x32c0a780491562) (w 0x18fc03d874d0f12 0x11419a802507b6 0x1d5c04686e08093 0x2ddc015407b8eba)) (q (w 0x2b6064874c811b 0x2363118335011a 0x2340d080ad0055 0xae04c83350c46) (w 0x1d3401580b500d1 0x1260158049066a 0x2ac463f8b0302b9 0x1d40a782f50392))) (q (q (w 0xac1fa85ff0092 0x303a034cb83066a 0x53c2148abb05a6 0x1d12046c3f50bfe) (w 0x2343098741036e 0xfd42ff80690342 0xae5c183350056 0xac0b782f51211)) (q (w 0x53c02480751706 0x1d3405e84288057 0x188c015810f066a 0x124091866a8093) (w 0x643c440498c46 0x1d340a78c7f0196 0x53200cc199066a 0x640ad81d104de)))) (q (q (q (w 0x124015814f0036 0x1d8200cc3f50bfe 0x943c4804500f6 0x2ac405587ce80d3) (w 0xf6c31f814f0042 0x1e24065801b00d2 0xcd43a68019004a 0x6602480450056)) (q (w 0x31fc06581ad0f11 0x64087814f0852 0x8619a874d0056 0xac00c810f00fd) (w 0x184c21440218042 0xcd401080698e9a 0x860158019021e 0x16940a780b91811))) (q (q (w 0x9408787890196 0x6402483350e9a 0xbd200cc0210056 0x74426c40218332) (w 0x1260a7805b06a6 0x54c3e780630299 0x16e0128789029e 0x30cc02d8ab10b49)) (q (w 0x2141fa86810092 0x1d3445b8c7f0042 0xac19a8045029e 0xbd400c40218032) (w 0x4ac00b8470808b 0x21dc569844d17f2 0x1e242ff803f100e 0x170c1fa80b718fe))))) (q (q (q (q (w 0x8408783350852 0x1140158019100a 0x2ac200bc3350e9a 0x1d3406585a505ea) (w 0x201400b80250f12 0x43c00c8335029e 0x1a200bc02b0042 0xac010810f066a)) (q (w 0x158a00bc01702de 0x10cc0684019823a 0x123c5d185928043 0x1bf406787628057) (w 0x5e00b894a807f 0x2342022c50b0989 0x100433b84df0a42 0x16e01287888093))) (q (q (w 0xfc2328971003d 0x7e3b186fd15e2 0x15e423384170401 0xe7c27980bf049a) (w 0xf4c35c8789156a 0xfe38483f50d02 0xb940b6805d0ae1 0x87412140638212)) (q (w 0xa5c04a85f3061a 0x18fc286857f0fe6 0xf6c2ac856b07ae 0x1a6159875d0376) (w 0x334031c06301f9 0x6ec3f98297016e 0x90c11083db0c7e 0x88403140758566)))) (q (q (q (w 0x90c14980b7019a 0x18e1ed863f052e 0x1ee0b78bab0a7d 0x14fc20988b702e1) (w 0x112a03fc16f09ce 0x11f422f88f9185e 0x1d5c3ad88b708f6 0x3343b286fd00d2)) (q (w 0x9540668b2280d3 0xb84042c1bb0532 0x1f8401b804e811b 0x111a027c75d0a4a) (w 0x13c12b82fb010a 0x1fb4008824904f2 0x18ac1e9864f044e 0xfc435883db0c7e))) (q (q (w 0x79404a8ac4809f 0xa5c01b800d03de 0x14943f08a990526 0xbe45ce40858376) (w 0x1d7412b82fb1532 0x2561138165010a 0x216113808502c9 0x95414c800d0bd5)) (q (w 0x111c2f881bb0a4a 0xaac0a182e703c2 0x89c04a8345055e 0x2722006c25700b6) (w 0x105c27d85b50a12 0x2dc23b847306da 0x1a6c1ed863f0532 0x2ae3c4809987e2))))))) (q (q (q (q (q (q (w 0xaa43d2804f0376 0x95c2d082490a72 0x2dc0628166815b 0x2d6300863f00b6) (w 0x2760b78aa30139 0x95406681430bd5 0x23205cc9dd0532 0x16343f08279055e)) (q (w 0xf6c31f862b079e 0xd1c10881e2811b 0x59c08484f50b32 0x180405b80c51532) (w 0x16c1ed836f0c7e 0x82c32640bd84ae 0xbfc32c863f0c02 0x3340dc8298817f))) (q (q (w 0x2f405f873e8193 0x89c19140cf87b6 0x44155831681af 0x2fa206cc2490fda) (w 0x1dba06fcbe5145e 0x439c40e3802e 0x3cc39140e5802e 0x2de437640e98e12)) (q (w 0x5bc39c88cb02f6 0x6ec15480aa81e7 0x1e9c3ce8095009e 0x95c31f83d30c9e) (w 0xfc43af876f0d62 0x168400b83db0c56 0x1dbc3d387d30f56 0x212027c5bb002e)))) (q (q (q (w 0x1e9c3ce800d0566 0x18fc31583d30c9e 0xfc435883db0c02 0x13c3af85bb01c6) (w 0x1e9c0568132801b 0xf4c327828d002e 0x13e3af800d01c6 0xbfc0dd80b900b5)) (q (w 0x1eb43ce804f017e 0x38c006875f04ae 0xf6c315863f0c02 0x13e2d78986801b) (w 0x3fc416803b0471 0x16c1fa86890b32 0xb2a01dc3f10d62 0xa3404ac7a7044e))) (q (q (w 0x1e9a055c3d30c9e 0x95c1e9864f01b2 0x2ac2d083f10d62 0x5c07185bb09ee) (w 0x1e9a055c75f001a 0x2ac056c0e3048a 0x6401d40ab8ebe 0x16c1f886b10f2a)) (q (w 0x95c064816f1752 0x1d7c02d83db0c7e 0x2ac00684f701c6 0xaa451f8bca801b) (w 0xf4c327801716be 0x38c00680ab02de 0x38c3af814b0ebe 0xf6c31f86010156))))) (q (q (q (q (w 0xac13f8590801b 0x66006828d091e 0x38a01dc0c11645 0xa341e9864f012a) (w 0xbbc27840ab802e 0x2ac00680198032 0x2e60238b888157 0x2ae3af80ab0159)) (q (w 0x2b637681810e45 0x193c2d9808f01d1 0x2b206cc3bf07a6 0x406c8739030e) (w 0x2ac00b800d0ebe 0x36006801901c6 0x1d7c00b822716bd 0x38c00683d30c9e))) (q (q (w 0x38c5e587a7001b 0xaa40b78a3e8033 0x1e9c00c80ab001a 0x39420786e0801b) (w 0x166c0c387228033 0xacc16e80e50032 0x1eac07183d30c9e 0x2b42d980e88033)) (q (w 0x145405986fc8157 0x2ce00b84c9116e 0x1c5c0bf818100ed 0xfa03bc5bb0166) (w 0x2f4055803f916e 0x1dc01283d30c9e 0xacc00680e50032 0x214a00cc7ab01c6)))) (q (q (q (w 0x2ae247802b04fa 0x50a059c391139d 0x95404685eb0686 0x277404c8789019a) (w 0x18fc31581bb0532 0xaa412b83db0c02 0x2ca04cc79d011b 0x3400c828d155a)) (q (w 0x20ba066c5170b2a 0x86c3918b91113a 0x171c2c6859b05ee 0xf4c327800d01c6) (w 0x1dba06cc75f0032 0x5c3af80d90132 0x29ac01540998032 0x13c404c82f3091e))) (q (q (w 0xae00c800d051a 0xac28b80df0641 0x34049828d002e 0x2f403b402b8032) (w 0x3400b807b01c6 0x8445ae40998056 0xb9c08480b50532 0x2641a483450aa2)) (q (w 0x1804071807704ae 0xa341ed862b0c7e 0xac006801700f6 0x6414684f10156) (w 0x660068019019a 0x193c14680170265 0x2fa015c01907a6 0x1dbc3d6879d011a)))))) (q (q (q (q (q (w 0x5c1ed802b0ebe 0x22c405640778032 0x9542f5407b82de 0xbfc0dd89dd0286) (w 0x3243d6879d017e 0x16c3af82570ede 0x18ac31f860100ee 0x1de00c801707b6)) (q (w 0xcfa046c0190f59 0x285204cc28d002e 0x2e2055c3f7129e 0x3b415486ed0316) (w 0x38c015808d12b6 0x193c03b875f0132 0x6ec031408d87a6 0x1fa031c05b02de))) (q (q (w 0x234071800d002e 0x314402806880ff 0x6ec0788057052e 0x1d7406a876311aa) (w 0x18fc006828d002e 0x641fa868907b6 0x1fc046805b02de 0xbfc03a405781c6)) (q (w 0x16c0b787ad0f56 0x6407180570f3a 0x2e202bc07f011a 0x1e7403d80630552) (w 0x22c442e875f02de 0x6403b800d002e 0x5bc02b80e300fe 0xfc0564057811a)))) (q (q (q (w 0x512012c2b3004a 0x604053403f927e 0x15c00f88b70e2e 0xf6c31f83d30d72) (w 0x5bc00683f50d02 0x7e071802b00b6 0x33c27384130049 0x5c00082b3003e)) (q (w 0x64071802b02de 0x22a00fc7ab001a 0x6402b801f051a 0x19d40074019801a) (w 0x7c00c800f879a 0x1d34006c00d00ae 0x2e005821e8033 0x1bda00fc837009d))) (q (q (w 0x314400c40258b12 0x62000c0170002 0x24b442e402b867a 0x1d8439687ed0426) (w 0x2bf41b5404f802e 0xfe401683e9075e 0xaa402e80610dda 0x89c00b82490432)) (q (w 0x1d7c00084b70f4e 0x176a016c73901c6 0x24b439140579596 0x1fb42ff82fd1012) (w 0x38c016875f07ea 0x89c28e804e805b 0xb41e9864f01c6 0x2740d4402d8f4e))))) (q (q (q (q (w 0x1ce40168019002e 0x13e04e89e2805b 0x400b81030059 0x1a650983e680c7) (w 0x1eb43af80a501c5 0xb400080630092 0x13c071402d8e72 0x6419e8017005a)) (q (w 0x16c2024c77d005b 0x13e11382491182 0x18e2af80e1010d 0x5c558828f0e5d) (w 0x75c3964075805a 0x86439c4077805a 0x2d64558807500ee 0x1d601680170036))) (q (q (w 0x1cbc56185890e31 0x1ee01680170eaa 0x19b417e81c10e25 0x28c03d80770fda) (w 0x5c1fa85ff00ea 0xe9c26f4075805a 0x1d203dc1db00ef 0x9203ac019067a)) (q (w 0x2e22012cbd100e6 0x14ec4fb8bb308a6 0x40b7801716f2 0x1fe00680750e9a) (w 0x3bc27382c90559 0x40b7802d002e 0x1fc00680750e9a 0x2b0c0fc40018056)))) (q (q (q (w 0x27a03ac02d002e 0x1d043a28715021a 0x445b802d001a 0x1b842f4899e801b) (w 0x445b802d1812 0x1b942f4814680ff 0x445b802d1576 0x1b2c2f481fc810f)) (q (w 0x1fc04380730b12 0xf6c1e787df044a 0x34164884b10ba 0x407288b700ea) (w 0x1484246400d802e 0x8bc31484c900eb 0x1fe000802d09be 0x2bac11784b300e9))) (q (q (w 0x401684270cea 0x267c1f6807e80eb 0x17fc0248073027e 0x11dc1b68017122a) (w 0x3940168117016e 0x1fc03a81da80ff 0x39408b80b708e6 0x5c4464075805a)) (q (w 0x6c2d3407f805a 0x1cc0128bd10432 0x49c02489150bfe 0x5c48a85ff00fe) (w 0x1d400dc789005a 0x1102006c739001a 0x307442b40258a2e 0x24195836d00a2)))))))) (q (q (q (q (q (q (q (w 0x6bc23786e30346 0x104c06e84570586 0x24c4163838d07da 0x138c26f8aeb17ca) (w 0x145c49b843113ae 0x1d9c0008019004a 0x3940068017005a 0x145c00c89370036)) (q (w 0x6e0728001001a 0x15240af80d30dc9 0x11cc23780b706da 0xfb42098af90552) (w 0x10c426f8be5071a 0x3400c8025005a 0x4d400d800101ca 0x3940168019004a))) (q (q (w 0x3940078001001a 0x3639c8001001a 0x5c0b788b10a7d 0x6015800d0002) (w 0x2006c0570b25 0x2204302400f85be 0x1d343d587ad031a 0x200bc3d30d72)) (q (w 0x8f40004019862a 0x9609880008037 0x792015c3190001 0xce4000402d801e) (w 0x14619d80008093 0x202bc3330001 0x99c000407585e2 0x21e131800080ff)))) (q (q (q (w 0x2045c00f16d9 0x15dc000408d939a 0x27609480008133 0x3d2051c00f01d5) (w 0x2bc00040a5801e 0xe600780388003 0xd2053c00f10e5 0x12fc025400f801e)) (q (w 0x1d32015c02b013a 0x247400440358182 0x2162021c1db0086 0x76c021859f080e) (w 0x1dba021c4890982 0x1e43c4404b8bce 0x76c57f8922813b 0x139c07b8564815b))) (q (q (w 0x14143a380ad069e 0x2203dc07b03b6 0x3cc3b74009804a 0xa4c263836e804b) (w 0x192056c3f10bf6 0x2bd2057c77100d6 0x2d639d84d7135e 0x1d426e81fb09d9)) (q (w 0x5e02b801680eb 0xe40ae407580ea 0x73406b403986a6 0x13740f5852d034e) (w 0x19c04885f509da 0x9e409b800100da 0x1dbc07c824905ee 0x39c05783d30d4e))))) (q (q (q (q (w 0x1bfa03ac07500ae 0xedc0bb86e30b66 0x17ec397876d0ee6 0x16cc06d40af87e2) (w 0x5e404b808502c6 0x21205ec74d02f6 0x2f439b873d10ea 0x193c41185fb015e)) (q (w 0x16c1e983fb07e2 0xfc42fd80b50e9a 0x15c03a805b0e9a 0x15c3b74017802e) (w 0x7bc549808a80eb 0x77c3f0879c810b 0x22e11383fb1046 0x1a7c0d381bb0349))) (q (q (w 0x404885f51646 0x5c2d080110116 0x92413c82f70c9e 0x4c033806d0fda) (w 0x89c1fd882307b6 0x1d3403a83d30d4e 0xb200bc7a70e72 0xaac149408b8c3a)) (q (w 0x9400b40af84a2 0x9645cf401780ae 0x1f843d58a690fe6 0x2bc1fd88230ae2) (w 0xe205ac3f10bf6 0x17f201cc3f50bfe 0x2d605a8039041a 0x1ce43a68b5b0f3a)))) (q (q (q (w 0x1df205ec0570ede 0x18437681af179a 0x1c1a05fc03900e6 0x1dec14280c585ae) (w 0x6bc2ef86eb179a 0x1d341ed8093017e 0x15c05e876f0e72 0x2e2c14b4093802e)) (q (w 0x1a2c05786f114c2 0x1cc1f885fb1586 0xe6401f40bd80ce 0x1ae419382c504da) (w 0x1df201fc2b30c9e 0xe402e80730106 0x17c3b740bf8f3a 0xd601c806d006a))) (q (q (w 0xa5a064c4050fd5 0x17ec3d6887f006a 0xd63d581bb07e2 0x5c3a680bf0e71) (w 0xdb44f440bf8126 0x1e2423984770412 0x3360dd80b70196 0xfec3ea88bf09f5)) (q (w 0xd4c05d80c4819f 0x1dec5e686ea818b 0x33a069c07300c2 0xa5c15486ed0192) (w 0x17ec1fd87d5019a 0x18402e81bb07e2 0xe4039877d0193 0x52425e8792819b)))))) (q (q (q (q (q (w 0x29a40c780550232 0x1bac17b830913fe 0x1dbc2e685c70b1a 0x8242db82a905aa) (w 0x1e24383894508e6 0x6bc05b80c70176 0x3141a98a0b02ba 0x3343d283f50bfe)) (q (w 0xe3c01083ba80ab 0x22400280070062 0x81453d82070002 0xfa4034855706d2) (w 0x101411d840b07ce 0x1dec37581af07fa 0x174039806101a6 0x24c39c80cd00aa))) (q (q (w 0x163a68017017e 0xd240e581ed0469 0x282003c5250ae2 0x863b6817502f2) (w 0x15c1348081000d 0x2f340be40078a86 0x9a407d88810192 0x944003807300ae)) (q (w 0x32c0dd82970532 0xfc42fd805b0e9a 0x1c02b8020800f 0x1639c8005002e) (w 0x7bc033808b0be1 0x1f8c15788ef0072 0xf4c327876f0fda 0x1e0dd83fb1046)))) (q (q (q (w 0x9da00bc1bb0a3d 0x7bc02540218182 0x17bc30f802d00ae 0xdc0dd802100da) (w 0x5c2928739005b 0xfc42fd83d30c9e 0x1f9c3b740318f3a 0x8401c806d00ce)) (q (w 0x6ec1f885fb04e6 0xc402b87390043 0x163a6879d000a 0x1600280570049) (w 0x2c8a012c57b007d 0xc600882ab0522 0x44477808512b9 0x188c0d64037844e))) (q (q (w 0xec437687090336 0x1a3c3c484290176 0x1408483f50bfe 0x14084809f0efa) (w 0x1bac4b287068073 0x17fc1d8809f0ef6 0x42421480bb07ea 0x840168016807f)) (q (w 0xf4c3278035019a 0xe401f815d0bf6 0xfc408483f50bfe 0x2bc0034017800a) (w 0x6ec00b87a70ede 0x17ec0028039007e 0x2d2003c73907e2 0x5e0dd876f09a2))))) (q (q (q (q (w 0x1e9c3b780af006d 0x25c0dd8057002e 0x10a41d8809f0176 0x18ac1e9864f0212) (w 0x1ce41ed863f0fbe 0x163a68005000e 0x24643f180310fd9 0x1e2454d87670efe)) (q (w 0x10a434780b70182 0xf4c327807300da 0x1e1ed862b0fbe 0x5e34f81a5034d) (w 0x1de4000802b0e35 0x2e7c09280910216 0xaac17b8591002e 0x1f8c3e987ed0022))) (q (q (w 0x1cc3b3877f020e 0x1f7c1e986a70c9e 0x60ab810907b6 0xaac3ca8119002d) (w 0x1fb400889d5003e 0x1dbc04a87e30fa6 0x1c000804d0f4e 0x1b4556800509ee)) (q (w 0x61e986a70c9e 0x1f7c214868f00e1 0x83c378400787b6 0x1cc3b38783017a) (w 0x7e10782968023 0x1c0ab82cb1102 0x18fc00080b30022 0x141e983db0c9e)))) (q (q (q (w 0x85a000c057155a 0x16cc37640078082 0x2ec3b787090b9a 0x1ce4000805706a6) (w 0xe4c55c40018e9a 0x19945cf841f13a2 0xaac34086a7002e 0x1fb41fa83d3055e)) (q (w 0x5e3e9806d0492 0xf6c306863f003d 0x2fdc0034021910e 0xf6c315835300ea) (w 0x943d5402b9782 0xf4c27b80070442 0x1d41ed862b06a6 0x2ab40e785430f5a))) (q (q (w 0x9402b8010804b 0x4002802b039e 0xd4a008c739155a 0x1dba012c04d17ce) (w 0x1e243d383d5002e 0x4427b8025009a 0x24943764017800a 0x4400b802500c2)) (q (w 0x65c38c4017800a 0x1dac371841b10be 0x840ce8bd8804b 0x16440283a9004a) (w 0xd4c02e80610386 0x32c0008017039e 0x44556832f0f12 0x639c8057000a))))))) (q (q (q (q (q (q (w 0x1d32002c5cd0dbd 0x1642000c0490002 0x1b402f40118032 0x660618114802f) (w 0x1d4000834101e5 0x246c37a400180a2 0x252010c2dd0b8e 0x23a012c3db0cb2)) (q (w 0x14fc077808d0996 0x31fc0f9402b8002 0x1ce4058874d0efa 0xbcc2ed402d8092) (w 0x1e3c0ca40318002 0x85401940358492 0x403e40338002 0xb6028802c806f))) (q (q (w 0x1db43b981bb0089 0xd437f87430ee2 0x134016403582c6 0xfe00783da8073) (w 0x1bfc3a1876d0176 0x10600080490e5e 0x401c87a70052 0x58c124876e8053)) (q (w 0xa602487a70052 0x1d1c001801d0035 0x40c011802f03b6 0x13c41e8809907ee) (w 0xb400080290072 0x214c01e82d88007 0x4600080110092 0xb400085e100a5)))) (q (q (q (w 0x6c00880348037 0x40c02480030f12 0x40524011805a 0x1dbc39c80490e9a) (w 0xc00881630f12 0x1e9a001c02b0092 0x4638482b10492 0x16dc2dc835115d9)) (q (w 0x443a6401b8002 0x292008c76f0092 0x1343c4801d8562 0x1243a687090002) (w 0x8e016876f0e72 0x1240ed809915c1 0x13c411180ab0002 0xc01680010022))) (q (q (w 0x8c02040118046 0xae15882488053 0xac017c03f0e0d 0x6d459140358002) (w 0x1b403382b9061a 0x9243f681150c56 0x1d4c1ed8353057a 0xd437d874b0e92)) (q (w 0xabc5914035844e 0x1d3413c8b410182 0x1fb408f862b00da 0x12401a83db0492) (w 0xac3954035844e 0xa43d380350df2 0x4401180030092 0x34c01386ea8023))))) (q (q (q (q (w 0x41a9800f06ea 0x10b463f83db0fbe 0x3e00084f1010e 0x4043842d004d) (w 0x173436f8bcd09e2 0xa40088049001e 0x3e39c802d0046 0x1e2400e8001005d)) (q (w 0x1244fc87390002 0x8c014800f0e9a 0x174041400f8092 0x124124806b06a6) (w 0x30405380ac8023 0x884008874d0002 0xc2c685c7043a 0x3c011876f02c6))) (q (q (w 0x2c439c802d0092 0xfa001c0510e72 0x463ce800f8002 0x1b7a001c0570005) (w 0x32c007401d8bbe 0x47a011c7430eda 0x1e9c11380631562 0x179403240278002)) (q (w 0x342014c00101c2 0xae00080030622 0x1fc006800b0135 0x2e000848f0b26) (w 0x1e740dd803b001d 0xabc155882300da 0x9243f683fb023e 0x1bc2006c7a7044e)))) (q (q (q (w 0xd4c3c1868b003e 0x1dbc1f885fb03e6 0x29415987a2803f 0x4177402d801e) (w 0xd61258002805f 0x40ed8b8f00ed 0xee00085da8073 0x1d0c37180cb093d)) (q (w 0xa8c012403d8f12 0xbe3b7802f0002 0xbc3c480cb0985 0xbe3a680030b66) (w 0xc401d84b30015 0x2941ba855a8017 0x24542ff80010196 0xf6c3c4803d003a))) (q (q (w 0xe625980388063 0x1b8c38c8c370ed5 0x89400383748077 0xfec41186ed00c2) (w 0x1e48a85ff0076 0xf4401c803b003a 0x24541ed85ff0062 0x401784f10016)) (q (w 0x1ce401a80030b66 0x6c2588b8e8017 0xd4c1548ab1008e 0xc2f48001014a) (w 0x1e243b7874d0196 0x1d3200dc00100de 0x2a41548789014a 0xc000819d0172)))))) (q (q (q (q (q (w 0xaa45f287a6803b 0xfb40c98021009e 0x13407084df09c6 0x74001800b0002) (w 0x69a017c01b0ede 0xabc15586e9024a 0x9c42ff806102ae 0x245404e874d0b1a)) (q (w 0x6bc0f585ad16b2 0x1dbc00e802f0f12 0xc1678a2f0036 0x24019401b8002) (w 0x2600183890056 0xc0ce84610049 0xbe5ec80788057 0x1dbc00487890056))) (q (q (w 0x7c3a640098036 0x138420485dd016e 0x134070801b033a 0xce00080090006) (w 0x9405b85dd15d5 0x3843b7801b06a6 0xcc55880010012 0x259400f4009809a)) (q (w 0x243c480030196 0x1e24017874d0036 0x743b740098012 0xf2400a807a8037) (w 0x4200ac0010446 0x543c480050196 0x1dbc00d800909e2 0x4601b8026800b)))) (q (q (q (w 0xd0c36d80610025 0x16dc2bc834b061e 0x8461c84a30552 0xf6c0018191171e) (w 0x245441c85ff0022 0x1dbc00d800b0c7a 0x13c4000842d000a 0x32c05140058012)) (q (w 0x184476806d0652 0xf6c0028789013a 0x1600480010036 0x1e24018802b0045) (w 0x13c400580010086 0x1c62008c009000a 0x1f0c4c88771116e 0x11dc239836d082e))) (q (q (w 0x6ec0078789016e 0x1dd43b980230ed6 0x3e00187430eda 0x3445b8965000d) (w 0x4400780030052 0x18f442183f10d36 0x1d340058009000a 0x4065802c800f)) (q (w 0x1d4c00c80168003 0x27400087510e92 0x4400780070f12 0x18f41f888430d36) (w 0x1ce40058009000a 0x4615853e8003 0x43b78c610006 0x2b80510092))))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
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
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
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
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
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
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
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
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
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
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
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
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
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
  intro h23 h53 h55 h59 h61 h95 h108 h112 h117
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u87 := (R u23 Z1129 23)
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u48 := (R u112 Z2435 112)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z4007 u53 53) u117 117)
  have u81 := (R (R Z4008 u53 53) u117 117)
  have u33 := (R (R Z4093 u53 53) u117 117)
  have u97 := (R (R Z4094 u53 53) u117 117)
  have u50 := (R (R Z4143 u53 53) u117 117)
  have u114 := (R (R Z4144 u53 53) u117 117)
  have good : Claims4 f s2574519 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u82 Z1115 82),(R u112 Z2045 112),Z3339⟩,⟨Z353,(R u82 Z1323 82),Z2233,Z3722⟩,⟨(R Z614 u108 108),Z1506,(R (R Z2642 u119 119) u123 123),Z3928⟩,⟨Z791,Z1781,(R Z2990 u50 50),Z4111⟩⟩,⟨⟨(R u65 Z129 65),(R u23 Z1187 23),(R Z2086 u33 33),Z3524⟩,⟨(R u65 Z440 65),Z1375,(R (R Z2328 u111 111) u125 125),Z3800⟩,⟨Z643,Z1541,Z2690,Z3955⟩,⟨(R u112 Z823 112),(R u98 Z1837 98),Z3071,Z4155⟩⟩,⟨⟨(R u65 Z227 65),Z1227,Z2117,Z3589⟩,⟨Z524,Z1413,(R u112 Z2367 112),Z3866⟩,⟨Z716,Z1606,(R (R Z2804 u114 114) u117 117),Z4034⟩,⟨Z952,(R u34 Z1922 34),(R Z3198 u61 61),Z952⟩⟩,⟨⟨(R u23 Z308 23),Z1265,Z2177,Z3639⟩,⟨Z557,Z1452,(R u112 (R (R Z2483 u108 108) u111 111) 112),Z3902⟩,⟨(R Z750 u31 31),(R Z1658 u128 128),(R (R Z2935 u59 59) u61 61),Z4061⟩,⟨(R u23 Z1025 23),Z1985,(R u63 Z3266 63),(R u23 Z1025 23)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1126,(R u112 Z2052 112),Z3462⟩,⟨Z402,(R u82 Z1332 82),(R Z2297 u61 61),Z3739⟩,⟨Z618,Z1513,Z2647,(R (R Z3935 u53 53) u117 117)⟩,⟨(R u112 Z810 112),Z1792,Z2995,(R (R Z4119 u53 53) u117 117)⟩⟩,⟨⟨Z185,(R u23 Z1192 23),Z2093,Z3542⟩,⟨(R u65 Z449 65),Z1394,Z2339,Z3829⟩,⟨Z654,Z1547,(R Z2697 u114 114),Z3960⟩,⟨(R u82 Z906 82),Z1852,(R Z3092 u59 59),(R (R Z4159 u53 53) u117 117)⟩⟩,⟨⟨(R u65 Z238 65),(R Z1232 u87 87),(R u34 Z2128 34),Z3595⟩,⟨Z530,Z1430,(R u112 Z2371 112),Z3879⟩,⟨Z721,Z1623,(R Z2881 u55 55),Z4040⟩,⟨(R u18 Z972 18),(R u98 Z1942 98),Z3220,(R u18 Z972 18)⟩⟩,⟨⟨Z315,(R Z1282 u81 81),(R Z2195 u59 59),Z3680⟩,⟨Z561,(R (R Z1470 u31 31) u61 61),(R (R u112 (R Z2487 u108 108) 112) u128 128),Z3908⟩,⟨(R u95 Z756 95),(R u98 Z1739 98),Z2948,Z4068⟩,⟨(R (R (R Z1075 u81 81) u87 87) u117 117),(R (R Z2009 u111 111) u119 119),(R u63 Z3273 63),(R (R (R Z1075 u81 81) u87 87) u117 117)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u23 Z1141 23),Z2056,Z3467⟩,⟨Z406,Z1349,Z2307,Z3763⟩,⟨Z628,Z1528,Z2665,Z3939⟩,⟨Z815,Z1799,Z3004,Z4123⟩⟩,⟨⟨(R Z191 u66 66),Z1200,Z2102,Z3559⟩,⟨Z497,Z1400,(R u112 Z2357 112),Z3837⟩,⟨Z664,Z1551,Z2768,Z3969⟩,⟨Z917,Z1882,Z3112,Z4163⟩⟩,⟨⟨Z281,Z1239,(R u98 Z2152 98),Z3615⟩,⟨Z542,Z1437,(R u63 Z2394 63),Z3883⟩,⟨Z725,(R Z1631 u31 31),Z2901,Z4048⟩,⟨(R u82 Z998 82),(R u98 Z1949 98),(R (R Z3224 u125 125) u128 128),(R u82 Z998 82)⟩⟩,⟨⟨(R u23 Z319 23),(R Z1287 u81 81),(R (R Z2218 u108 108) u111 111),Z3686⟩,⟨Z565,(R u95 Z1475 95),(R (R (R (R Z2537 u81 81) u97 97) u114 114) u117 117),Z3915⟩,⟨Z778,Z1754,(R (R Z2961 u123 123) u125 125),Z4075⟩,⟨(R u18 Z1083 18),Z2021,Z3323,(R u18 Z1083 18)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R (R u23 Z1155 23) u31 31) u55 55),Z2065,Z3495⟩,⟨(R u1 Z423 1),(R (R Z1367 u31 31) u59 59),(R Z2324 u111 111),Z3774⟩,⟨Z633,Z1536,Z2679,Z3946⟩,⟨(R u112 Z819 112),(R u34 Z1813 34),(R Z3013 u114 114),Z4131⟩⟩,⟨⟨(R u1 Z211 1),Z1223,(R Z2112 u97 97),Z3575⟩,⟨Z517,Z1406,Z2362,Z3858⟩,⟨Z670,(R u127 (R u95 Z1592 95) 127),Z2795,(R (R Z3976 u53 53) u117 117)⟩,⟨(R u23 Z934 23),(R (R Z1901 u97 97) u117 117),(R (R (R Z3122 u108 108) u123 123) u128 128),Z4167⟩⟩,⟨⟨(R Z296 u66 66),Z1251,(R Z2166 u108 108),Z3619⟩,⟨Z548,Z1441,(R u63 Z2401 63),Z3895⟩,⟨(R Z745 u31 31),(R u95 Z1637 95),(R (R Z2910 u119 119) u128 128),Z4054⟩,⟨(R u82 Z1010 82),(R Z1979 u55 55),(R Z3229 u128 128),(R u82 Z1010 82)⟩⟩,⟨⟨Z341,(R u18 Z1299 18),(R (R Z2222 u111 111) u123 123),Z3703⟩,⟨Z599,Z1501,(R (R Z2615 u55 55) u59 59),Z3919⟩,⟨Z783,Z1777,Z2965,Z4104⟩,⟨(R u82 Z1103 82),Z2041,Z3328,(R u82 Z1103 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u82 Z1119 82),(R u112 Z2046 112),Z3341⟩,⟨Z398,(R u82 Z1325 82),Z2276,Z3724⟩,⟨(R Z615 u108 108),Z1509,(R Z2644 u123 123),Z3929⟩,⟨Z794,Z1789,(R Z2991 u50 50),Z4112⟩⟩,⟨⟨(R u65 Z130 65),(R u23 Z1189 23),(R Z2088 u33 33),Z3538⟩,⟨(R u65 Z441 65),(R u95 Z1379 95),Z2329,Z3813⟩,⟨Z648,Z1542,Z2691,(R (R Z3956 u53 53) u117 117)⟩,⟨Z824,(R u98 Z1838 98),Z3085,Z4156⟩⟩,⟨⟨(R u65 Z231 65),Z1228,(R u34 Z2119 34),Z3591⟩,⟨Z525,Z1424,(R u112 Z2368 112),Z3873⟩,⟨Z718,Z1617,Z2859,Z4035⟩,⟨Z963,(R u98 Z1932 98),(R Z3199 u61 61),Z963⟩⟩,⟨⟨Z309,Z1268,Z2179,Z3641⟩,⟨Z558,Z1455,(R (R u112 (R (R Z2484 u108 108) u111 111) 112) u128 128),Z3903⟩,⟨Z751,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R Z2938 u59 59) u61 61),Z4063⟩,⟨(R u23 Z1037 23),(R (R Z2005 u111 111) u119 119),(R u63 Z3268 63),(R u23 Z1037 23)⟩⟩⟩,⟨⟨⟨Z88,(R u23 Z1130 23),Z2053,Z3463⟩,⟨Z403,Z1337,(R Z2299 u61 61),Z3741⟩,⟨Z619,Z1514,Z2652,Z3936⟩,⟨(R u112 Z812 112),(R Z1794 u97 97),Z2997,Z4120⟩⟩,⟨⟨Z186,Z1196,Z2094,Z3543⟩,⟨(R u65 Z450 65),Z1395,Z2348,Z3830⟩,⟨Z657,Z1548,(R Z2699 u114 114),Z3964⟩,⟨(R u82 Z907 82),Z1854,(R Z3093 u59 59),(R (R Z4160 u53 53) u117 117)⟩⟩,⟨⟨(R u65 Z239 65),(R Z1233 u87 87),(R u34 Z2131 34),Z3596⟩,⟨Z531,Z1432,Z2374,Z3880⟩,⟨Z722,(R Z1628 u31 31),(R Z2883 u55 55),Z4044⟩,⟨(R u18 Z981 18),(R u98 Z1943 98),Z3221,(R u18 Z981 18)⟩⟩,⟨⟨(R u23 Z316 23),(R Z1283 u81 81),(R Z2196 u59 59),Z3682⟩,⟨Z562,(R (R Z1471 u31 31) u61 61),Z2488,Z3912⟩,⟨(R u95 Z758 95),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2958,Z4069⟩,⟨Z1076,(R (R Z2010 u111 111) u119 119),Z3317,Z1076⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R (R u23 Z1151 23) u31 31) u55 55),(R u112 Z2057 112),Z3488⟩,⟨(R u1 Z417 1),(R (R Z1363 u31 31) u59 59),Z2309,Z3765⟩,⟨Z630,Z1530,(R Z2670 u50 50),Z3940⟩,⟨(R u112 Z816 112),(R u34 Z1801 34),Z3007,Z4127⟩⟩,⟨⟨Z194,Z1202,Z2103,Z3560⟩,⟨Z498,Z1401,(R u112 Z2358 112),Z3847⟩,⟨Z665,(R u127 (R u95 Z1583 95) 127),(R (R Z2776 u50 50) u53 53),Z3970⟩,⟨(R u23 Z922 23),Z1887,(R (R (R Z3118 u108 108) u123 123) u128 128),Z4164⟩⟩,⟨⟨Z282,Z1242,(R u98 Z2160 98),Z3616⟩,⟨Z545,Z1438,(R u63 Z2396 63),Z3884⟩,⟨Z726,(R u95 Z1633 95),(R (R Z2906 u119 119) u128 128),Z4049⟩,⟨(R u82 Z1000 82),Z1955,(R (R Z3225 u125 125) u128 128),(R u82 Z1000 82)⟩⟩,⟨⟨(R u23 Z320 23),Z1288,(R (R (R Z2219 u108 108) u111 111) u123 123),Z3688⟩,⟨Z593,(R u95 Z1485 95),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3916⟩,⟨Z779,Z1763,(R Z2962 u123 123),Z4077⟩,⟨(R u18 Z1087 18),(R Z2033 u48 48),Z3324,(R u18 Z1087 18)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1182,Z2076,Z3496⟩,⟨(R u1 Z424 1),(R u95 Z1368 95),(R (R Z2325 u111 111) u125 125),Z3787⟩,⟨Z634,Z1538,Z2680,Z3949⟩,⟨Z820,(R u98 Z1826 98),(R Z3015 u114 114),Z4132⟩⟩,⟨⟨(R u1 Z213 1),Z1224,(R Z2114 u97 97),Z3577⟩,⟨Z518,Z1407,Z2363,Z3860⟩,⟨Z671,(R u127 (R u95 Z1595 95) 127),Z2799,Z3977⟩,⟨(R u23 Z935 23),(R (R Z1903 u97 97) u117 117),Z3177,(R u23 Z935 23)⟩⟩,⟨⟨(R Z298 u66 66),Z1254,Z2170,Z3620⟩,⟨Z551,Z1443,(R u63 Z2402 63),Z3896⟩,⟨(R Z747 u31 31),(R u95 Z1638 95),Z2912,Z4055⟩,⟨(R u82 Z1011 82),(R Z1982 u55 55),(R u63 Z3235 63),(R u82 Z1011 82)⟩⟩,⟨⟨(R Z347 u87 87),(R u18 Z1303 18),Z2226,Z3706⟩,⟨Z603,Z1502,(R (R Z2619 u55 55) u59 59),Z3923⟩,⟨Z785,Z1778,Z2966,Z4108⟩,⟨(R u82 Z1109 82),(R u112 Z2042 112),Z3333,(R u82 Z1109 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u82 Z1120 82),Z2047,Z3445⟩,⟨Z400,(R u82 Z1328 82),Z2281,Z3733⟩,⟨(R Z616 u108 108),Z1510,(R (R Z2645 u119 119) u123 123),Z3930⟩,⟨Z805,Z1790,Z2992,Z4113⟩⟩,⟨⟨Z172,(R u23 Z1190 23),(R Z2089 u33 33),Z3539⟩,⟨(R u65 Z446 65),(R u95 Z1384 95),Z2335,Z3823⟩,⟨Z652,Z1545,Z2692,Z3957⟩,⟨(R u18 Z890 18),(R u98 Z1841 98),Z3086,Z4157⟩⟩,⟨⟨(R u65 Z232 65),(R Z1229 u87 87),(R u34 Z2122 34),Z3593⟩,⟨Z528,Z1427,(R u112 Z2369 112),Z3874⟩,⟨Z719,Z1618,Z2872,Z4038⟩,⟨(R (R Z964 u81 81) u87 87),(R u98 Z1936 98),(R Z3200 u61 61),(R (R Z964 u81 81) u87 87)⟩⟩,⟨⟨(R u23 Z310 23),Z1277,(R Z2191 u59 59),Z3649⟩,⟨Z559,Z1464,(R (R u112 (R Z2485 u111 111) 112) u128 128),Z3906⟩,⟨(R u95 Z753 95),(R u98 Z1735 98),Z2946,Z4064⟩,⟨(R (R Z1048 u17 17) u53 53),(R Z2006 u111 111),(R u63 Z3269 63),(R (R Z1048 u17 17) u53 53)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u23 Z1132 23),(R u112 Z2054 112),Z3464⟩,⟨Z404,Z1341,(R Z2300 u61 61),Z3745⟩,⟨Z621,Z1515,Z2656,Z3937⟩,⟨(R u112 Z813 112),(R Z1795 u97 97),Z2998,Z4121⟩⟩,⟨⟨Z187,Z1197,Z2096,Z3547⟩,⟨(R u65 Z452 65),Z1397,(R Z2351 u48 48),Z3833⟩,⟨Z659,Z1549,Z2753,Z3965⟩,⟨(R u82 Z910 82),Z1867,(R Z3094 u59 59),(R (R Z4161 u53 53) u117 117)⟩⟩,⟨⟨Z244,Z1235,(R u98 Z2148 98),Z3613⟩,⟨Z532,Z1433,Z2375,Z3881⟩,⟨Z723,(R Z1629 u31 31),(R Z2884 u55 55),(R (R Z4045 u53 53) u117 117)⟩,⟨(R u18 Z985 18),(R u98 Z1944 98),Z3222,(R u18 Z985 18)⟩⟩,⟨⟨(R u23 Z317 23),(R Z1285 u81 81),Z2211,Z3683⟩,⟨Z563,(R (R Z1473 u31 31) u61 61),(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),(R (R Z3913 u53 53) u117 117)⟩,⟨(R Z772 u111 111),Z1746,(R (R Z2959 u123 123) u125 125),Z4073⟩,⟨(R u18 Z1077 18),Z2011,Z3318,(R u18 Z1077 18)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R u23 Z1153 23) u31 31) u55 55),Z2060,Z3491⟩,⟨(R u1 Z420 1),(R (R Z1364 u31 31) u59 59),Z2320,Z3771⟩,⟨Z631,Z1533,(R Z2671 u50 50),Z3944⟩,⟨Z817,(R u34 Z1810 34),Z3010,(R (R Z4128 u53 53) u117 117)⟩⟩,⟨⟨(R u1 Z205 1),Z1208,Z2106,Z3572⟩,⟨(R Z510 u66 66),Z1403,(R u112 Z2359 112),Z3849⟩,⟨Z667,(R u127 (R u95 Z1586 95) 127),Z2793,Z3971⟩,⟨(R u23 Z924 23),Z1893,(R (R Z3119 u123 123) u128 128),Z4165⟩⟩,⟨⟨Z287,Z1247,(R u98 Z2161 98),Z3617⟩,⟨Z546,Z1439,(R u63 Z2398 63),Z3885⟩,⟨Z729,(R u95 Z1634 95),(R (R Z2907 u119 119) u128 128),Z4050⟩,⟨(R u82 Z1007 82),Z1958,(R (R Z3226 u125 125) u128 128),(R u82 Z1007 82)⟩⟩,⟨⟨Z330,(R u18 Z1290 18),(R (R Z2220 u108 108) u123 123),Z3691⟩,⟨Z594,(R Z1498 u125 125),(R (R (R (R Z2539 u81 81) u97 97) u114 114) u117 117),Z3917⟩,⟨Z780,Z1764,(R Z2963 u125 125),Z4078⟩,⟨(R u18 Z1089 18),(R u112 Z2039 112),Z3325,(R u18 Z1089 18)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u23 Z1184 23),Z2077,Z3517⟩,⟨(R u1 Z426 1),Z1370,(R (R Z2326 u111 111) u125 125),Z3789⟩,⟨Z637,Z1539,Z2681,Z3950⟩,⟨(R u112 Z821 112),(R u98 Z1828 98),(R Z3016 u114 114),(R (R Z4153 u53 53) u117 117)⟩⟩,⟨⟨(R u65 Z221 65),Z1225,(R Z2115 u97 97),Z3578⟩,⟨Z519,Z1411,Z2364,Z3861⟩,⟨Z703,(R u127 (R u95 Z1598 95) 127),(R (R Z2800 u114 114) u117 117),Z3979⟩,⟨(R u23 Z936 23),(R u34 Z1910 34),Z3190,(R u23 Z936 23)⟩⟩,⟨⟨Z300,(R Z1259 u17 17),Z2172,Z3632⟩,⟨Z554,Z1445,(R u112 Z2476 112),Z3897⟩,⟨(R Z748 u31 31),(R u95 Z1640 95),(R (R Z2933 u59 59) u61 61),Z4059⟩,⟨(R u82 Z1012 82),(R Z1983 u55 55),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),(R u82 Z1012 82)⟩⟩,⟨⟨(R Z350 u87 87),(R u82 Z1316 82),Z2231,Z3716⟩,⟨Z608,Z1503,Z2623,Z3924⟩,⟨Z788,Z1779,Z2977,(R (R Z4109 u53 53) u117 117)⟩,⟨(R u82 Z1113 82),Z2043,Z3335,(R u82 Z1113 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u82 Z1121 82),(R u112 Z2051 112),Z3460⟩,⟨Z401,(R u82 Z1329 82),Z2294,Z3735⟩,⟨(R Z617 u108 108),Z1512,(R (R Z2646 u119 119) u123 123),Z3934⟩,⟨(R u112 Z807 112),Z1791,Z2994,Z4114⟩⟩,⟨⟨Z184,(R u23 Z1191 23),Z2091,Z3540⟩,⟨(R u65 Z447 65),(R Z1391 u123 123),Z2337,Z3826⟩,⟨Z653,Z1546,(R Z2696 u114 114),Z3959⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R Z1850 u108 108),Z3091,(R (R Z4158 u53 53) u117 117)⟩⟩,⟨⟨(R u65 Z233 65),(R Z1231 u87 87),(R u34 Z2125 34),Z3594⟩,⟨Z529,Z1429,(R u112 Z2370 112),Z3875⟩,⟨Z720,Z1620,(R Z2880 u55 55),Z4039⟩,⟨(R (R Z966 u81 81) u87 87),(R u98 Z1937 98),(R Z3201 u61 61),(R (R Z966 u81 81) u87 87)⟩⟩,⟨⟨(R u23 Z314 23),Z1280,(R Z2193 u59 59),Z3651⟩,⟨Z560,(R (R Z1469 u31 31) u61 61),(R (R u112 (R (R Z2486 u108 108) u111 111) 112) u128 128),Z3907⟩,⟨Z755,(R u98 Z1736 98),Z2947,Z4067⟩,⟨(R (R (R Z1071 u81 81) u87 87) u117 117),(R (R Z2008 u111 111) u119 119),(R u63 Z3271 63),(R (R (R Z1071 u81 81) u87 87) u117 117)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u23 Z1135 23),(R u112 Z2055 112),Z3465⟩,⟨Z405,Z1344,(R Z2302 u61 61),Z3756⟩,⟨Z622,Z1516,Z2664,Z3938⟩,⟨Z814,(R Z1796 u97 97),Z3003,Z4122⟩⟩,⟨⟨(R Z190 u66 66),Z1199,Z2097,Z3553⟩,⟨Z486,Z1399,(R u112 Z2356 112),Z3835⟩,⟨Z660,Z1550,Z2767,Z3966⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1880,(R Z3096 u59 59),Z4162⟩⟩,⟨⟨Z275,Z1236,(R u98 Z2151 98),Z3614⟩,⟨Z541,Z1436,Z2380,Z3882⟩,⟨Z724,(R Z1630 u31 31),Z2897,Z4046⟩,⟨(R u82 Z997 82),(R u98 Z1948 98),Z3223,(R u82 Z997 82)⟩⟩,⟨⟨Z318,(R Z1286 u81 81),(R (R (R Z2217 u108 108) u111 111) u123 123),Z3684⟩,⟨Z564,(R u95 Z1474 95),(R (R (R (R Z2513 u17 17) u33 33) u50 50) u53 53),Z3914⟩,⟨Z777,Z1751,(R (R Z2960 u123 123) u125 125),(R (R Z4074 u53 53) u117 117)⟩,⟨(R u18 Z1081 18),Z2014,Z3321,(R u18 Z1081 18)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R u23 Z1154 23) u31 31) u55 55),Z2064,Z3493⟩,⟨(R u1 Z421 1),(R (R Z1366 u31 31) u59 59),(R (R Z2323 u111 111) u125 125),Z3773⟩,⟨Z632,Z1535,Z2678,Z3945⟩,⟨(R u112 Z818 112),(R u34 Z1811 34),(R Z3012 u114 114),Z4129⟩⟩,⟨⟨(R u1 Z206 1),Z1222,Z2109,Z3574⟩,⟨Z512,Z1404,Z2361,Z3854⟩,⟨Z668,(R u127 (R u95 Z1589 95) 127),Z2794,Z3975⟩,⟨Z926,(R (R Z1899 u97 97) u117 117),(R (R (R Z3120 u108 108) u123 123) u128 128),Z4166⟩⟩,⟨⟨(R Z295 u66 66),Z1248,(R u98 Z2163 98),Z3618⟩,⟨Z547,Z1440,(R u63 Z2399 63),Z3886⟩,⟨Z735,(R u95 Z1635 95),(R (R Z2909 u119 119) u128 128),Z4053⟩,⟨(R u82 Z1009 82),Z1971,(R (R Z3227 u125 125) u128 128),(R u82 Z1009 82)⟩⟩,⟨⟨Z333,(R u18 Z1293 18),(R (R (R Z2221 u108 108) u111 111) u123 123),Z3697⟩,⟨Z597,Z1500,Z2594,Z3918⟩,⟨Z782,(R Z1769 u33 33),(R (R Z2964 u123 123) u125 125),Z4103⟩,⟨(R u18 Z1094 18),Z2040,Z3327,(R u18 Z1094 18)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u23 Z1186 23),Z2080,Z3521⟩,⟨(R u65 Z434 65),(R u95 Z1372 95),(R Z2327 u125 125),Z3799⟩,⟨Z638,Z1540,Z2682,Z3951⟩,⟨(R u112 Z822 112),(R u98 Z1829 98),(R Z3017 u114 114),Z4154⟩⟩,⟨⟨(R u65 Z225 65),Z1226,(R Z2116 u97 97),Z3579⟩,⟨Z522,Z1412,Z2365,Z3864⟩,⟨Z715,(R u95 (R Z1600 u87 87) 95),(R (R Z2802 u114 114) u117 117),Z3980⟩,⟨Z951,(R u34 Z1916 34),Z3194,Z951⟩⟩,⟨⟨Z302,(R Z1260 u17 17),Z2174,Z3635⟩,⟨Z556,Z1447,(R (R u112 (R (R Z2482 u108 108) u111 111) 112) u128 128),Z3901⟩,⟨(R Z749 u31 31),Z1644,(R (R Z2934 u59 59) u61 61),(R (R Z4060 u53 53) u117 117)⟩,⟨Z1023,(R Z1984 u55 55),(R u63 Z3265 63),Z1023⟩⟩,⟨⟨(R Z351 u87 87),(R u82 Z1319 82),Z2232,Z3719⟩,⟨(R Z613 u108 108),Z1504,(R (R Z2641 u119 119) u123 123),Z3925⟩,⟨Z789,Z1780,Z2978,Z4110⟩,⟨(R u82 Z1114 82),Z2044,Z3337,(R u82 Z1114 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
