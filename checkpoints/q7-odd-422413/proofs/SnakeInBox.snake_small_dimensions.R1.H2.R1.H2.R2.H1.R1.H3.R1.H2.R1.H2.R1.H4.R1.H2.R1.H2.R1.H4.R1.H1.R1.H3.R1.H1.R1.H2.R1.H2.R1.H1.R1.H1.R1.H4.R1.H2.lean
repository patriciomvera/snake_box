import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1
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
private def s2577747 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 138550948364346) (lf 155655) (lf 155655)) (lf 12684992653) (lf 102158438002440724053245970) (lf 136905574121688)) (node (node (lf 14161436819) (lf 136354072559706) (lf 14161436819) (lf 14161436819)) (lf 1396146124410372118) (lf 123709622493337) (lf 3162419)) (node (lf 32437673631771) (lf 35738222026797) (lf 106993846205060452603936802) (lf 3342709)) (node (lf 1008894837821505688) (lf 1630279) (lf 1135037413527748780) (lf 123155906297886))) (node (node (node (lf 4765048839) (lf 13826023502) (lf 4765048839) (lf 4765048839)) (lf 16174817457) (lf 6241820755) (lf 1711436585662906428)) (node (node (lf 1237015) (lf 16242221170) (lf 1237015) (lf 1237015)) (lf 31339772715033) (lf 121510733439179) (lf 3506497)) (node (lf 102815008776339) (lf 139100906021045) (lf 6912794663) (lf 3383707)) (node (lf 1417379) (lf 15638143177) (lf 16175136944) (lf 13825064995))) (node (node (node (lf 13624254603) (lf 16643981379) (lf 13624254603) (lf 13624254603)) (lf 102816619585683) (lf 1540279456911474758) (lf 3326211)) (node (node (lf 118208171548823) (lf 138554572243056) (lf 118208171548823) (lf 118208171548823)) (lf 136901614297241) (lf 68725987057693) (lf 3408215)) (node (lf 6936696433977169445004) (lf 175926223011896) (lf 132506789404841) (lf 126454038577176)) (node (lf 15503646887) (lf 7315497035) (lf 2007157) (lf 16912449571))) (node (node (node (lf 13892837519) (lf 123159664394326) (lf 13892837519) (lf 13892837519)) (lf 12148170901) (lf 53332287348761) (lf 3408159)) (node (lf 7896026205551422750854) (lf 33539064422427) (lf 139103322218653) (lf 3514795)) (node (lf 720663361889681550) (lf 811075) (lf 7181459531) (lf 123155772080156)) (node (lf 58827831861259) (lf 13893189774) (lf 139104664330421) (lf 136351656640566)))) (node (node (node (node (lf 1335431) (lf 117660629778496) (lf 1335431) (lf 1335431)) (lf 11879669903) (lf 118211795902611) (lf 1121530463204868280)) (node (node (lf 46731190542357) (lf 15033253984) (lf 46731190542357) (lf 46731190542357)) (lf 100617327796375) (lf 136904298930329) (lf 3424567)) (node (lf 32437673615371) (lf 68723570860085) (lf 860261) (lf 3424633)) (node (lf 319523) (lf 127007486189767) (lf 876647) (lf 131951999451166))) (node (node (node (lf 11208417415) (lf 14631329882) (lf 11208417415) (lf 11208417415)) (lf 1466419) (lf 7852433429) (lf 16980484317)) (node (node (lf 30238650327059) (lf 16913309820) (lf 30238650327059) (lf 30238650327059)) (lf 35737953443865) (lf 121510733373595) (lf 3195205)) (node (lf 120409073901723) (lf 106115557073053) (lf 127008828350631) (lf 10939990040)) (node (lf 1876137) (lf 58829979639883) (lf 1666395641519816786) (lf 14631067738))) (node (node (node (lf 11476885643) (lf 117661569302606) (lf 11476885643) (lf 11476885643)) (lf 8929061901273753084066) (lf 119311441748167) (lf 3547567)) (node (lf 100615985488019) (lf 106115288604825) (lf 123709890977997) (lf 3211609)) (node (lf 8117414155484147122316) (lf 106115557171377) (lf 136905372803241) (lf 136349643374616)) (node (lf 3825541159) (lf 14832738507) (lf 68727329415253) (lf 12214362166))) (node (node (node (lf 1812127763) (lf 14362165334) (lf 1812127763) (lf 1812127763)) (lf 16443187381) (lf 66526963769369) (lf 3178789)) (node (lf 101715631349911) (lf 1414163272302936090) (lf 9298167940976811344028) (lf 3309929)) (node (lf 87421510402190) (lf 1859779) (lf 1941613) (lf 133051376877596)) (node (lf 12550758539) (lf 794703) (lf 9298262528114529304756) (lf 13087752250)))) (node (node (node (node (lf 1597579) (lf 15369502784) (lf 1597579) (lf 1597579)) (lf 11812552870) (lf 120410953375891) (lf 1990875)) (node (node (lf 117108257235091) (lf 138553498501216) (lf 117108257235091) (lf 117108257235091)) (lf 101167352037526) (lf 9150562459341049888920) (lf 3391803)) (node (lf 87421711769739) (lf 68723839311925) (lf 1908965) (lf 3187075)) (node (lf 1368227) (lf 118211393151111) (lf 1974385) (lf 12214255651))) (node (node (node (lf 335897) (lf 15435874371) (lf 335897) (lf 335897)) (lf 92484965266054652776169490) (lf 14295916693) (lf 139104664395965)) (node (node (lf 47832447049751) (lf 136354877866086) (lf 47832447049751) (lf 47832447049751)) (lf 106115288719541) (lf 53332555817045) (lf 3342661)) (node (lf 8043618172539944263826) (lf 7084401006900703232156) (lf 127558852591782) (lf 10201096216)) (node (lf 1026919682631073954) (lf 113813212455051) (lf 16443662563) (lf 15436374118))) (node (node (node (lf 112161729912970) (lf 15369617486) (lf 112161729912970) (lf 112161729912970)) (lf 1482805) (lf 118761685926086) (lf 3162391)) (node (lf 118208171532423) (lf 7084382990303170461848) (lf 121510733455517) (lf 3490139)) (node (lf 157232243359766) (lf 106115490054320) (lf 8855486620552901755048) (lf 100066027552796)) (node (lf 12416524455) (lf 14832738445) (lf 112434676543674628493180980) (lf 119858981978166))) (node (node (node (lf 10403094675) (lf 138552827412566) (lf 10403094675) (lf 10403094675)) (lf 9002857885867424759956) (lf 119311441764505) (lf 3326245)) (node (lf 119309428072601) (lf 103916399583387) (lf 6510321753) (lf 3162479)) (node (lf 106113677910169) (lf 1745091) (lf 68727060930605) (lf 100066161770526)) (node (lf 7315365933) (lf 1513271053890732108) (lf 1693419988130267224) (lf 123157785346106)))) (node (node (node (node (lf 319495) (lf 133053792796736) (lf 319495) (lf 319495)) (lf 12953460909) (lf 8929188018558074372242) (lf 2072701)) (node (node (lf 117110136348821) (lf 1876074) (lf 117110136348821) (lf 117110136348821)) (lf 66524279136309) (lf 1558296054712647754) (lf 3350935)) (node (lf 120407060603027) (lf 106115557187757) (lf 7047274595) (lf 3416479)) (node (lf 368681) (lf 8486430125394151096454) (lf 16175169768) (lf 12885426211))) (node (node (node (lf 5033517067) (lf 16107044931) (lf 5033517067) (lf 5033517067)) (lf 100617462112403) (lf 16443482325) (lf 3187075)) (node (node (lf 100615582834835) (lf 16643981418) (lf 100615582834835) (lf 100615582834835)) (lf 106115288719513) (lf 51133398294557) (lf 3211601)) (node (lf 1286173) (lf 9298023808193998979228) (lf 66527500754985) (lf 119856968712216)) (node (lf 15503532199) (lf 981896882577490058) (lf 16309313747) (lf 16241279011))) (node (node (node (lf 13892706443) (lf 133054732320846) (lf 13892706443) (lf 13892706443)) (lf 7852204085) (lf 1777753) (lf 3391773)) (node (lf 7895918115861830975622) (lf 9150449853405433495704) (lf 139103322218709) (lf 3375457)) (node (lf 88521357615255) (lf 1597507) (lf 7315742795) (lf 13087506460)) (node (lf 15637881001) (lf 647239) (lf 136905641320629) (lf 126456051843126))) (node (node (node (lf 12013723795) (lf 126458467762266) (lf 12013723795) (lf 12013723795)) (lf 31339772698647) (lf 136903762043081) (lf 3309863)) (node (lf 972878684850667668) (lf 12550758555) (lf 15101296800) (lf 3424627)) (node (lf 123705863938201) (lf 1745101) (lf 132507057627309) (lf 13087522846)) (node (lf 15906218155) (lf 63228026200147) (lf 136905641238745) (lf 12483117114))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 12885450816) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 15906349229) (lf 102158438020455122562727954) (lf 136905574121656)) (node (node (lf 7748434236364146507923) (lf 138553095848026) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 101717107957927) (lf 136903762026649) (lf 3277107)) (node (lf 50029859676187) (lf 35738222026781) (lf 1035953273856082082) (lf 3252619)) (node (lf 1008911880453079196) (lf 56630687948871) (lf 925803) (lf 15369224222))) (node (node (node (lf 10134610055) (lf 14362001475) (lf 10134610055) (lf 10134610055)) (lf 132504104607917) (lf 7852433491) (lf 1711436585126035516)) (node (node (lf 30238650343447) (lf 16643981413) (lf 30238650343447) (lf 30238650343447)) (lf 66524279136297) (lf 14832853203) (lf 3522881)) (node (lf 120407194820755) (lf 103916399599773) (lf 128108608643271) (lf 85772107743256)) (node (lf 1482915) (lf 127557845983430) (lf 132506990739632) (lf 13825761358))) (node (node (node (lf 10403045515) (lf 16644595832) (lf 10403045515) (lf 10403045515)) (lf 133603213631667) (lf 1540279456911474710) (lf 3350935)) (node (node (lf 100615582834823) (lf 136355683172466) (lf 100615582834823) (lf 100615582834823)) (lf 106115288703129) (lf 68725718491165) (lf 3424599)) (node (lf 8117288054694580748428) (lf 21475369020) (lf 136904835915977) (lf 10201415704)) (node (lf 15503515783) (lf 761933) (lf 68727597867123) (lf 16912769148))) (node (node (node (lf 927828394254614662) (lf 14362124374) (lf 927828394254614662) (lf 927828394254614662)) (lf 16443154611) (lf 66526426882073) (lf 3440927)) (node (lf 1253401) (lf 32439015923739) (lf 139103053717661) (lf 3539297)) (node (lf 87971601793174) (lf 1630403) (lf 7181459499) (lf 126454307012636)) (node (lf 10994736873683535806474) (lf 13893157006) (lf 9298276040563618513108) (lf 138550679928886)))) (node (node (node (node (lf 1597575) (lf 119859653066816) (lf 1597575) (lf 1597575)) (lf 11879637135) (lf 120410819158163) (lf 2072819)) (node (node (lf 10182981059645553156114) (lf 131956428636256) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 828762948696850582) (lf 136903761928345) (lf 3506487)) (node (lf 50029859659787) (lf 33539064438813) (lf 893029) (lf 3449251)) (node (lf 352291) (lf 113812943986823) (lf 876623) (lf 133051511095326))) (node (node (node (lf 13355901063) (lf 15033172035) (lf 13355901063) (lf 13355901063)) (lf 32439284441139) (lf 14564368595) (lf 16980484285)) (node (node (lf 47830836371475) (lf 15435907174) (lf 47830836371475) (lf 47830836371475)) (lf 66524816023593) (lf 14698504347) (lf 3227973)) (node (lf 120409073868947) (lf 139101174472877) (lf 127558852821190) (lf 100065759117336)) (node (lf 1482925) (lf 58829979607051) (lf 1666395641519816754) (lf 15033720928))) (node (node (node (lf 13624369291) (lf 119860592590926) (lf 13624369291) (lf 13624369291)) (lf 8929043885775664726162) (lf 119311441748119) (lf 3383707)) (node (lf 118208171532435) (lf 136902151184553) (lf 139103322218715) (lf 3293529)) (node (lf 8117414157133615890572) (lf 106115557171361) (lf 132506789159081) (lf 138548666662936)) (node (lf 7046766631) (lf 15906480331) (lf 68727597867093) (lf 13087719478))) (node (node (node (lf 5570256915) (lf 131955757547606) (lf 5570256915) (lf 5570256915)) (lf 12685058197) (lf 12691900403601495457816) (lf 3195173)) (node (lf 119307817394327) (lf 1414162721943142426) (lf 9298167940976811278492) (lf 3359083)) (node (lf 88521357631641) (lf 1459221260487196738) (lf 68727060930667) (lf 136349911810076)) (node (lf 837764100167843978) (lf 925775) (lf 9298276040562678857908) (lf 113262180548666)))) (node (node (node (node (lf 1335443) (lf 126456722931776) (lf 1335443) (lf 1335443)) (lf 11812552846) (lf 133605092909203) (lf 1990843)) (node (node (lf 99516339626131) (lf 15435874405) (lf 99516339626131) (lf 99516339626131)) (lf 100617260679318) (lf 9150593986187708924056) (lf 3440955)) (node (lf 102815008792731) (lf 68723839311917) (lf 1941733) (lf 3219847)) (node (lf 1400995) (lf 127007486173319) (lf 925805) (lf 12215148598))) (node (node (node (lf 1138699) (lf 15436636262) (lf 1138699) (lf 1138699)) (lf 92487031301390908245950482) (lf 14832836821) (lf 139104127525053)) (node (node (lf 47832446984199) (lf 138553901154406) (lf 47832446984199) (lf 47832446984199)) (lf 101717107974297) (lf 53332555817037) (lf 3162439)) (node (lf 8043618172539944263818) (lf 9298023808194401697948) (lf 127008761233574) (lf 13087473688)) (node (lf 1368103) (lf 120410416439435) (lf 16443662547) (lf 868387))) (node (node (node (lf 112161730035853) (lf 126457662455886) (lf 112161730035853) (lf 112161730035853)) (lf 3557187605) (lf 118761685926038) (lf 3375385)) (node (lf 118209782210711) (lf 9150449853405433594024) (lf 139103053766861) (lf 3539291)) (node (lf 157232243359766) (lf 106115490054304) (lf 9150634525732254580904) (lf 102265050841116)) (node (lf 15637749927) (lf 15906480269) (lf 112434676557187076642734132) (lf 123157516910646))) (node (node (node (lf 12013707411) (lf 123159932829786) (lf 12013707411) (lf 12013707411)) (lf 1499191) (lf 123709622509769) (lf 3162407)) (node (lf 828750302635278484) (lf 12685107371) (lf 193520556802136) (lf 3285391)) (node (lf 123705863954585) (lf 1679561) (lf 110016382146554406048989228) (lf 102265185058846)) (node (lf 11879686315) (lf 1728595) (lf 1693419988130267192) (lf 12483076154)))) (node (node (node (node (lf 581639) (lf 136352327729216) (lf 581639) (lf 581639)) (lf 16174686381) (lf 8929206032956583854226) (lf 68727329235005)) (node (node (lf 954848893111279762) (lf 16107044965) (lf 954848893111279762) (lf 954848893111279762)) (lf 35737953558569) (lf 1558296054712647706) (lf 3375425)) (node (lf 102814874558603) (lf 106115557187741) (lf 7047274567) (lf 3441021)) (node (lf 434221) (lf 8486466154191170060422) (lf 132506990739632) (lf 12886237248))) (node (node (node (lf 9597722763) (lf 16107724912) (lf 9597722763) (lf 9597722763)) (lf 133602945179827) (lf 14832803989) (lf 3195139)) (node (node (lf 118207768879251) (lf 16912449642) (lf 118207768879251) (lf 118207768879251)) (lf 136902151184567) (lf 68725718605853) (lf 3162451)) (node (lf 10478164998020038606868) (lf 1581121) (lf 13282160193960349040680) (lf 123155503644696)) (node (lf 100616656707719) (lf 1679437) (lf 16309313715) (lf 16241680498))) (node (node (node (lf 10671480967) (lf 136353267253326) (lf 10671480967) (lf 10671480967)) (lf 7852236853) (lf 53332287348821) (lf 3490077)) (node (lf 7896026205551489900690) (lf 9150449853405299277976) (lf 123709890928797) (lf 3408225)) (node (lf 88521357615247) (lf 581699) (lf 7315742763) (lf 113260167282716)) (node (lf 1044936280432255142) (lf 5302214727) (lf 139104933028053) (lf 12214681654))) (node (node (node (lf 14161207443) (lf 14630600794) (lf 14161207443) (lf 14161207443)) (lf 1396146674501828646) (lf 119311441666201) (lf 3244331)) (node (lf 972878685320454294) (lf 846779546229620890) (lf 15101264032) (lf 3506547)) (node (lf 123708011454621) (lf 1876173) (lf 139104127393965) (lf 113260301500446)) (node (lf 12685025453) (lf 63228026216531) (lf 136905641238713) (lf 131953878499386))))) (node (node (node (node (node (lf 1138823) (lf 13087801408) (lf 1138823) (lf 1138823)) (lf 15906218125) (lf 120410953392339) (lf 136905573990584)) (node (node (lf 1220629) (lf 15369764960) (lf 1220629) (lf 1220629)) (lf 101717107957911) (lf 136904298930377) (lf 3359031)) (node (lf 50031738724379) (lf 68723839311931) (lf 1089996469384528034) (lf 3375481)) (node (lf 1008911880453079192) (lf 12027736546106338197510) (lf 925799) (lf 126454441230366))) (node (node (node (lf 11208351879) (lf 14362894422) (lf 11208351879) (lf 11208351879)) (lf 132504104607913) (lf 5704933397) (lf 16980549869)) (node (node (lf 47830836387863) (lf 16644874360) (lf 47830836387863) (lf 47830836387863)) (lf 66524279136281) (lf 121510733439131) (lf 3547567)) (node (lf 102815008776331) (lf 106115557138589) (lf 128108608643239) (lf 86871619387416)) (node (lf 1417385) (lf 1663051) (lf 1990771) (lf 14362001443))) (node (node (node (lf 11476787339) (lf 16912449603) (lf 11476787339) (lf 11476787339)) (lf 133602945163411) (lf 1540279456911376406) (lf 3449251)) (node (node (lf 118207768879239) (lf 138554706460786) (lf 118207768879239) (lf 118207768879239)) (lf 136902151184565) (lf 105181121531399715324264476) (lf 3490135)) (node (lf 8117414157133615939732) (lf 21475369016) (lf 136904835915945) (lf 131951596797976)) (node (lf 127005875298439) (lf 893005) (lf 66528306159701) (lf 102266795671606))) (node (node (node (lf 1204243) (lf 15369683030) (lf 1204243) (lf 1204243)) (lf 12685090997) (lf 66526963769429) (lf 3490079)) (node (lf 10330573028832560988180) (lf 1414163272303001642) (lf 139103053652125) (lf 3162467)) (node (lf 87971601793166) (lf 1663171) (lf 7181262891) (lf 10469851164)) (node (lf 12550774955) (lf 113813011087502) (lf 9298276040563618513076) (lf 105565599039546)))) (node (node (node (node (lf 1204363) (lf 123158187999296) (lf 1204363) (lf 1204363)) (lf 11476983951) (lf 133604958691475) (lf 2072795)) (node (node (lf 86321931657363) (lf 133055940280416) (lf 86321931657363) (lf 86321931657363)) (lf 101167352135846) (lf 9150593986187843240136) (lf 3522871)) (node (lf 50031738740763) (lf 68723570860077) (lf 958565) (lf 3506553)) (node (lf 417827) (lf 127008023060679) (lf 843855) (lf 136350046027806))) (node (node (node (lf 13356032135) (lf 15033983072) (lf 13356032135) (lf 13356032135)) (lf 63225878454323) (lf 14832804051) (lf 16980353213)) (node (node (lf 30238650327047) (lf 131956831289446) (lf 30238650327047) (lf 30238650327047)) (lf 66524816023577) (lf 990912328639266970) (lf 3260741)) (node (lf 120409073868939) (lf 139101174472861) (lf 127558852821158) (lf 102264782405656)) (node (lf 1876141) (lf 99740291179273090748661770) (lf 1666395641519685682) (lf 1876131))) (node (node (node (lf 13624500363) (lf 123159127523406) (lf 13624500363) (lf 13624500363)) (lf 8929061900174174208146) (lf 119311441649815) (lf 3178773)) (node (lf 118209782145171) (lf 136902151184537) (lf 123709890977949) (lf 3359067)) (node (lf 1302559) (lf 106115557105825) (lf 136904835670185) (lf 86871887822876)) (node (lf 860201) (lf 13758980237) (lf 68727597867061) (lf 113261912113206))) (node (node (node (lf 5570453523) (lf 133055269191766) (lf 5570453523) (lf 5570453523)) (lf 16443220149) (lf 123709622509781) (lf 3227941)) (node (lf 119307817394325) (lf 103916399648939) (lf 9298154428528259072156) (lf 3309933)) (node (lf 106113677910173) (lf 1646787) (lf 68726792478765) (lf 138548935098396)) (node (lf 4094009387) (lf 794701) (lf 2039929) (lf 117660227125306)))) (node (node (node (node (lf 1597587) (lf 12885770304) (lf 1597587) (lf 1597587)) (lf 11812520078) (lf 8929206034056162730178) (lf 1794235)) (node (node (lf 117108525670547) (lf 15436914790) (lf 117108525670547) (lf 117108525670547)) (lf 1515577) (lf 1794139) (lf 3506491)) (node (lf 120407194837147) (lf 68723839311901) (lf 2007269) (lf 3375485)) (node (lf 1466531) (lf 127008023044231) (lf 925801) (lf 12482723875))) (node (node (node (lf 2885902347) (lf 868419) (lf 2885902347) (lf 2885902347)) (lf 92487031319405306755432466) (lf 16443449557) (lf 1139544861982818492)) (node (node (lf 84022336846697872777953286) (lf 16107044970) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 136901614297269) (lf 68725987057755) (lf 3162443)) (node (lf 8043618171440365453450) (lf 9298023808194401632412) (lf 1908841) (lf 113259898847256)) (node (lf 10847144904496058220550) (lf 981897982156300482) (lf 16443662515) (lf 1335402))) (node (node (node (lf 10671480971) (lf 13825294414) (lf 10671480971) (lf 10671480971)) (lf 7852171315) (lf 118761685827734) (lf 3424537)) (node (lf 118209782145159) (lf 9150449853405433594008) (lf 121510733389981) (lf 3244381)) (node (lf 19193389082) (lf 106115489988768) (lf 9150666052578913616040) (lf 105563585773596)) (node (lf 12416589993) (lf 1695823) (lf 139104933028083) (lf 12214640694))) (node (node (node (lf 14161191059) (lf 14630559834) (lf 14161191059) (lf 14161191059)) (lf 31339772796967) (lf 136904298930391) (lf 3211559)) (node (lf 972865490711134356) (lf 12685107355) (lf 15101296856) (lf 3359091)) (node (lf 123708011454623) (lf 1745097) (lf 139104396091597) (lf 105563719991326)) (node (lf 12684992683) (lf 50033618231379) (lf 1693419988130136120) (lf 15369453626)))) (node (node (node (node (lf 2617434119) (lf 138551351017536) (lf 2617434119) (lf 2617434119)) (lf 12953460905) (lf 8929206034056095482002) (lf 1711436585663037532)) (node (node (lf 954862087250813074) (lf 16108003440) (lf 954862087250813074) (lf 954862087250813074)) (lf 35737953558553) (lf 1558296054712582170) (lf 3408193)) (node (lf 120407060603019) (lf 139101174472891) (lf 7047274535) (lf 3506557)) (node (lf 10773348927599370633250) (lf 14564270279) (lf 132506990739632) (lf 1335363))) (node (node (node (lf 10403029131) (lf 16241279043) (lf 10403029131) (lf 10403029131)) (lf 102816485367955) (lf 9003002018649834406036) (lf 3260675)) (node (node (lf 87421443301511) (lf 133057014022256) (lf 87421443301511) (lf 87421443301511)) (lf 101717107875993) (lf 68725987057749) (lf 3342675)) (node (lf 1279072875734867994) (lf 175926223011896) (lf 136905372803303) (lf 10201374744)) (node (lf 127005875314855) (lf 630859) (lf 16309182643) (lf 16643981347))) (node (node (node (lf 113810124955783) (lf 138552290541646) (lf 113810124955783) (lf 113810124955783)) (lf 12416622771) (lf 48934106603545) (lf 3522845)) (node (lf 7896026202252887867526) (lf 1531963) (lf 139103322218701) (lf 3440993)) (node (lf 88521357582479) (lf 614467) (lf 59930565173323) (lf 117658213859356)) (node (lf 1400875) (lf 113813078204559) (lf 139104933028021) (lf 131953610063926))) (node (node (node (lf 12013756563) (lf 131956025983066) (lf 12013756563) (lf 12013756563)) (lf 1396146674501828630) (lf 136903762043033) (lf 3309867)) (node (lf 972878685320454292) (lf 1548349) (lf 123709823844512) (lf 3539315)) (node (lf 123708011454617) (lf 1876181) (lf 1135039063399366828) (lf 117658348077086)) (node (lf 11879686285) (lf 63227757748243) (lf 136905641107641) (lf 133053390143546))))) (node (node (node (node (node (lf 1204359) (lf 113262583201856) (lf 1204359) (lf 1204359)) (lf 11879669927) (lf 133605092925651) (lf 136904768684216)) (node (node (lf 15944596496403) (lf 126458870415456) (lf 15944596496403) (lf 15944596496403)) (lf 101717107859607) (lf 123709622395033) (lf 3408183)) (node (lf 32437673615379) (lf 33539064504349) (lf 827491) (lf 3408249)) (node (lf 1008911880453062808) (lf 118211393167559) (lf 925775) (lf 10604068894))) (node (node (node (lf 13355835527) (lf 14630469699) (lf 13355835527) (lf 13355835527)) (lf 1080969475564863656) (lf 7852466261) (lf 16980549821)) (node (node (lf 47832447000599) (lf 16912449637) (lf 47832447000599) (lf 47832447000599)) (lf 35737953542169) (lf 14832853195) (lf 3178821)) (node (lf 120407194820747) (lf 139101174472885) (lf 128108608413863) (lf 10200834072)) (node (lf 1482921) (lf 50033081294923) (lf 64329148424243) (lf 14362632278))) (node (node (node (lf 13624270987) (lf 16913031292) (lf 13624270987) (lf 13624270987)) (lf 6863008549520194945170) (lf 1540278906820018198) (lf 3514795)) (node (node (lf 118209782161559) (lf 138555109113976) (lf 118209782161559) (lf 118209782161559)) (lf 136901614280857) (lf 123709890978005) (lf 3539287)) (node (lf 8117414157133615939724) (lf 175926223011896) (lf 136905372803273) (lf 133051108442136)) (node (lf 8486322021408760414342) (lf 7315628109) (lf 66528306159669) (lf 105565330604086))) (node (node (node (lf 3422724115) (lf 126458199326806) (lf 3422724115) (lf 3422724115)) (lf 12416622741) (lf 53332287332377) (lf 3522847)) (node (lf 88520954929301) (lf 1414163272303001626) (lf 9298167940976811344076) (lf 3309923)) (node (lf 87971601760398) (lf 1728707) (lf 13355929156955920744490) (lf 131951865233436)) (node (lf 11611234443) (lf 7584096335) (lf 9150688575524852891828) (lf 12482797626)))) (node (node (node (node (lf 1335435) (lf 12885729344) (lf 1335435) (lf 1335435)) (lf 96768433111182) (lf 133605361377491) (lf 2072763)) (node (node (lf 99516071190675) (lf 136354475212896) (lf 99516071190675) (lf 99516071190675)) (lf 101167352135830) (lf 8265118743802991411352) (lf 3359035)) (node (lf 87421711769747) (lf 68723570860061) (lf 1876195) (lf 3539321)) (node (lf 811043) (lf 127008023109831) (lf 1648379043383132238) (lf 138549069316126))) (node (node (node (lf 204807) (lf 1876163) (lf 204807) (lf 204807)) (lf 63225878470707) (lf 16443416787) (lf 139104664527037)) (node (node (lf 47830836371463) (lf 133056342933606) (lf 47830836371463) (lf 47830836371463)) (lf 66524279021593) (lf 1810525) (lf 3293509)) (node (lf 8043492070650799079562) (lf 139100905971869) (lf 1044962122311188646) (lf 105563317338136)) (node (lf 1876149) (lf 120410416455883) (lf 1666395090623021106) (lf 15435874339))) (node (node (node (lf 7453250302387237781643) (lf 13825253454) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 8929061901273685835922) (lf 118211661586583) (lf 3277077)) (node (lf 100615985488007) (lf 136901614182553) (lf 139103053766869) (lf 3391835)) (node (lf 157232243359766) (lf 106115288670369) (lf 9150666052579048063176) (lf 10940022812)) (node (lf 11879653543) (lf 15906611405) (lf 112434528969722038816768052) (lf 117659958689846))) (node (node (node (lf 10134659219) (lf 136353804124246) (lf 10134659219) (lf 10134659219)) (lf 16443154581) (lf 136903762043093) (lf 3309861)) (node (lf 119309428007061) (lf 12685107379) (lf 1843297) (lf 3342701)) (node (lf 123705863954589) (lf 1679555) (lf 68727060930637) (lf 10940039198)) (node (lf 7315234859) (lf 925793) (lf 66528305946681) (lf 119859250413626)))) (node (node (node (node (lf 873787397950750854) (lf 131954281152576) (lf 873787397950750854) (lf 873787397950750854)) (lf 11409866894) (lf 8043744303020015894674) (lf 138554707230906)) (node (node (lf 99516339658901) (lf 868453) (lf 99516339658901) (lf 99516339658901)) (lf 35737953558581) (lf 51133398212635) (lf 3522875)) (node (lf 102814874558611) (lf 106115557187765) (lf 1892455) (lf 3391869)) (node (lf 1859747) (lf 7896134315035445444742) (lf 132507057856689) (lf 12483584058))) (node (node (node (lf 5033385995) (lf 1597546) (lf 5033385995) (lf 5033385995)) (lf 102816619602099) (lf 14564368533) (lf 3162371)) (node (node (lf 87421443301523) (lf 16241279082) (lf 87421443301523) (lf 87421443301523)) (lf 106115288719529) (lf 53332555816989) (lf 3342667)) (node (lf 8043618172539877081226) (lf 9298010295745849426076) (lf 66528037642343) (lf 117657945423896)) (node (lf 12282306727) (lf 927853687049044106) (lf 134706483716275) (lf 16107462768))) (node (node (node (lf 113810124955787) (lf 131955220676686) (lf 113810124955787) (lf 113810124955787)) (lf 4094107701) (lf 118211594469526) (lf 3490073)) (node (lf 6715326495144419672198) (lf 9150418326558640242840) (lf 139103053766813) (lf 3318163)) (node (lf 19193389078) (lf 106115221553312) (lf 7315742819) (lf 10469531676)) (node (lf 15637815465) (lf 647243) (lf 136905641320661) (lf 15369420854))) (node (node (node (lf 10403111059) (lf 15369715802) (lf 10403111059) (lf 10403111059)) (lf 31339772796951) (lf 123709622509721) (lf 3260711)) (node (lf 7969822190145161576596) (lf 12550824107) (lf 123709823844512) (lf 3391859)) (node (lf 106113677893785) (lf 1876169) (lf 139104396091565) (lf 10603749406)) (node (lf 11611234445) (lf 63227757764691) (lf 1693419987324829752) (lf 126456320278586)))) (node (node (node (node (lf 4764917767) (lf 13825065027) (lf 4764917767) (lf 4764917767)) (lf 16174686377) (lf 5973385299) (lf 1711436585663037500)) (node (node (lf 954862087519248530) (lf 16241279077) (lf 954862087519248530) (lf 954862087519248530)) (lf 66524816023607) (lf 1558295504352788506) (lf 3440961)) (node (lf 120409073885339) (lf 103916399665309) (lf 6913024071) (lf 3539325)) (node (lf 1384611) (lf 15638012103) (lf 16175169712) (lf 1597603))) (node (node (node (lf 11476770955) (lf 16241942642) (lf 11476770955) (lf 11476770955)) (lf 133602810945683) (lf 1761367) (lf 3293443)) (node (node (lf 100615985504407) (lf 136355548954736) (lf 100615985504407) (lf 100615985504407)) (lf 136901614297257) (lf 68725987057741) (lf 3359063)) (node (lf 103914654638229) (lf 175926223011896) (lf 132506789404873) (lf 15369175064)) (node (lf 12282290311) (lf 6241755211) (lf 1099011914909499570) (lf 16644333688))) (node (node (node (lf 13892706439) (lf 119861129461846) (lf 13892706439) (lf 13892706439)) (lf 12685058227) (lf 66526963769431) (lf 3359007)) (node (lf 7896026205551489900678) (lf 33539064487963) (lf 123709890863261) (lf 3490145)) (node (lf 87421577519247) (lf 680003) (lf 59930564976683) (lf 119857237147676)) (node (lf 58827831877675) (lf 13893189830) (lf 136905641074869) (lf 133053121708086))) (node (node (node (lf 14161240211) (lf 133055537627226) (lf 14161240211) (lf 14161240211)) (lf 1396146674501730326) (lf 136904298930389) (lf 3326251)) (node (lf 1269787) (lf 35738222026805) (lf 1859683) (lf 3309941)) (node (lf 864779649745649816) (lf 1026937276964864194) (lf 1080994217999302828) (lf 119857371365406)) (node (lf 15906250925) (lf 102157552558725185994768402) (lf 136904835801273) (lf 136351925076026))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x214a207c40f08a1 0x197a464c5850b0e 0x233634d88cb8e42 0x1141f048cf82a6) (w 0x234e234874091a3 0xd0a46ac7210d35 0x11a43a248d7919a 0x54a46cc8bf1116)) (q (w 0x192435148db821a 0x221a46ec3450d47 0x1a82469c8b111a6 0x237e33283450c8e) (w 0x1a7c470c70b0e11 0xd14472c5f311c7 0x23a601183e291cf 0xdfa475c10d0fe1))) (q (q (w 0x232c382447b88f6 0x1c2c36e48ed82ae 0x1fda478c70911df 0x1b62479c879021a) (w 0x23de0ab88f59196 0x1b6247cc7210e09 0x1c8434748fb8e42 0x23f634f83448d1f)) (q (w 0x17d447fc7090c8a 0x240e385869e9203 0xf7a47cc8f90d09 0xa5414749058702) (w 0x24261c783de920f 0x2222485c1d30aa9 0x11c1f1490d87de 0x24461f788b4921f)))) (q (q (q (w 0xf82489c6470e19 0x192433349158086 0x245e08681550ccf 0x246643e84b70ecd) (w 0x236a48dc38107c9 0xc0c3b3491d8162 0x24861c083e2923f 0xa3a491c3ef0ff5)) (q (w 0x18410a49258142 0x160c2c488ac924f 0x24ae08681549253 0x24b642f838f10f1) (w 0x19a4340c7110d01 0x5a2119c19d0466 0xa7c13d492f81a6 0xe7c29385529263))) (q (q (w 0x24d6182833e9267 0x55a49bc2690bd5 0x1a3c34d49398146 0xd0449ec2e51277) (w 0x5d40b3493f860a 0x2034265881c9283 0x5f427c49439016 0x1aaa4a3c4cb128b)) (q (w 0x1aae1b586d50e06 0x14f436ac1c10a59 0x206c40b87c71026 0x252e23e86069293) (w 0x25361a188cd02ad 0x1b6a4a7c48709f5 0x59a4a8c7170e32 0x18442449538182))))) (q (q (q (q (w 0x25560b181650182 0x5a4abc06102c9 0x1544acc8250f4e 0x257603087cc92b7) (w 0x1b7a4afc64b0e29 0x258635086df8dc2 0x229416684890c11 0xd5a4b1c5110a2a)) (q (w 0x19143444965844a 0x197e4af865e8d13 0x259e38b87190d39 0x47400b49698686) (w 0x1c84366496b8232 0x1a524b7c6d912db 0x1c6434849718c8e 0x1b424b9c6610d23))) (q (q (w 0x25ac3f7497192e2 0x5a4b5c7e90f2e 0x46c3d4c8290f52 0x47e4b5811f022e) (w 0x5a4b5c96d0e29 0x5a4bac7c3108e 0x5a3cdc8050f36 0x5a3d5c7ab105a)) (q (w 0x1ac23cbc7e90f2e 0x25de338836b0c86 0x12041bf84dd09f1 0xdfa4bcc4fb090e) (w 0x11ea4bdc4dd09b2 0x704108447b88e2 0x132c27c497d8442 0x4cc006813092ff)))) (q (q (q (w 0x4ce3d680168263 0x1c8434247ad86fe 0x260e47c827e9303 0x17d2489c9130be9) (w 0x260434d498591c6 0x1a2a4c4c27f130f 0x199413f898b8c8e 0x263e38586c2931b)) (q (w 0x264e22289918cc6 0x1c144cac7210d7d 0x26663448662932f 0x5a4cdc07701c1) (w 0x1b123c9c7cb0f26 0x79c10949139226 0x267e10c8354933b 0xa7c43749a18656))) (q (q (w 0xa4a4d1c8090f9e 0x134c1bf49a58382 0x1f3c22f87e089a7 0x265436c49a78fa6) (w 0x26ae38c87169353 0x1812323c6470cc9 0x74c0d849ad88fa 0xd0c46a86be935f)) (q (w 0x203414f888e8d7f 0x15c0b249b18fa6 0x6c24dac1251367 0x18410949b78432) (w 0x21943d381b09373 0x26ee353836a8f4f 0x1f0e45487c30361 0x26f63c485870ef5)))))) (q (q (q (q (q (w 0x190e0ce86430ce1 0x592338c059042d 0x2dc0b149bf80aa 0x18124e1c1211383) (w 0x8744db49c58baa 0x14542ec89ae936f 0x26be0c886050c0e 0x114a4e3c9610685)) (q (w 0x65414949c98822 0x1540b449cb8322 0x115a4e7c125139b 0xd1a4e8c36306ce) (w 0x1840b449d39312 0x275e110835093ab 0x1b3a4ecc6910d0d 0x277636089db8e32))) (q (q (w 0xf8a4efc999029d 0x199c0a749e1871e 0x27962ea860093c7 0x219a4f3c97b09f1) (w 0x167a4f4c86b0a7a 0xfec3bf49eb8aea 0x150429849ed8f16 0x1641f149ef8372)) (q (w 0x9b40eb81b093e3 0x27ce0fd86050c0e 0xa324fac22306a9 0x27cc4fbc191032a) (w 0xd5c2f6848912c6 0x258e15c817d06a6 0xdfa4f9c3630735 0x13e41ef83650792)))) (q (q (q (w 0x27ee12f828c93f3 0x26da4fec99302ad 0x26de4fb81c113f6 0x1e1a4fbc3b107c1) (w 0x14c24fdc7890b06 0x70410b49ff8382 0xf841cd804d1403 0x1e1a501c05907c6)) (q (w 0x1db2502c77b0b16 0x1d8a503c3050606 0x1ff2504c7f70606 0x85a505c7690606) (w 0x184c4f64a0d83d2 0xfec40c49ed8c2a 0x283e30a86131016 0x28463b283151175))) (q (q (w 0x284e1b183690a65 0x28562cf81f90421 0x237c0ab4a178436 0x27444e580169433) (w 0x21242c688669397 0x20843d180169437 0x27e130809e8f47 0x28763b0810310e5)) (q (w 0x16450fc1e90425 0x288e20484529443 0x161445a447188e2 0x87410a4a258b12) (w 0x14543014a27836e 0x9041474a298a22 0x1682516c0b91457 0x12ec4394a2f8742))))) (q (q (q (q (w 0xe8a518c7611122 0x1c843754a338a7e 0x28d61c983e28dd7 0x17dc51bc5350b41) (w 0xb640d382d49473 0x6940d582d685ab 0x28ee34d834485b3 0x1c2c37c464b8c96)) (q (w 0x1c8639086f48df3 0x166a51ec5690b3d 0x7642d04a3f8ad2 0x290e1c883e29483) (w 0x58a522c05f07c5 0xf7a523c0c102d6 0xd02524c36306ca 0x29363108a4b92ce))) (q (q (w 0x1bd2527c7190d0d 0x99419b46f592be 0x29461f7886a92bf 0x1c2431086450e35) (w 0x294e2cf886a8c8b 0xf8a52ac5130b01 0x26ac3834a578056 0x296e2f9861d14b3)) (q (w 0xb9a48dc3a51235 0x297e1a08a5d9276 0x17ca530c7110c6d 0x17142fa4a638a6a) (w 0x299e23485f494cb 0x1bda534c5c30f19 0x1c8438246f78e32 0x29b62b4859894d7)))) (q (q (q (w 0xd0a0a7c647029d 0xa7c40a4a6f8d36 0x29a43c74a719172 0x18e431b800294d3) (w 0x18e61d983e08c6f 0x1682539c22114a1 0xb41f14a758442 0x29e62e185ac94ef)) (q (w 0x9fc53dc8f90bed 0x29fe0f981ea94fb 0x1882540c3050685 0x192c3424a8392d2) (w 0xa7414f87488c97 0x2a1e49d8340950b 0xd42544c93b05d1 0x6940d38225066e))) (q (q (w 0x192632486969517 0x299a34bc30f0ebd 0x2840b44a67854a 0x2a3e03083e0951b) (w 0x59a548c68f0e29 0x5c439d4a9380ba 0x223c13989b1054a 0x2a5e1f5888a952b)) (q (w 0x215a54cc29f0689 0x23c42fb4a9b87de 0x6cc0ee8216953b 0x27664ec827a953f) (w 0x210a550c29f0ee9 0x134a551c805053e 0x2a6c42644cf899e 0x2a961c383de89a7))))))) (q (q (q (q (q (q (w 0x9f2553c4350bcd 0x9f2554c341130e 0xa940518aab93be 0x7d40fd8212955b) (w 0x2ac60e78212955f 0x1cda559c22f05cd 0x9cc4d182a502e2 0x2ade2178418956b)) (q (w 0x166255cc2b706a1 0x61c0b14abb8a7e 0x240e4818340957b 0x1aea55fc3ef1179) (w 0x2b0635386bb8e22 0x58a35ac7110d69 0x170c42e4ac382ea 0x2b1e29a85f6958b))) (q (q (w 0x76a564c5350a5d 0x6cc13f41db873e 0x2b362b586229597 0x206a567c229051d) (w 0xa40b44ad1854a 0x10b427a4ad380ba 0x9a431a4ad58856 0x2b661f5881695af)) (q (w 0xdfa56dc38f07c9 0xc3c3aa4add8992 0x260e4c185f295bf 0x5a2570c43306fd) (w 0x6ac1134ae38246 0x167c0eb855295cb 0x11cc1bf4ae78b32 0x7ec1984ae988da)))) (q (q (q (w 0x2bae0b784f88663 0x1b3a576c48506fd 0x69416d4a4f949e 0x2bc6216837e95df) (w 0x180430382690bd1 0x2bd62638adc95e7 0x170c57bc4630be9 0x2bee57484f495f3)) (q (w 0x180430281d90aa1 0x7540eb860695fb 0x85410b81e7044e 0x2c061b183de95ff) (w 0x5a581c06107c9 0x13ea394c7330e52 0x9941aa4b0588ea 0x29843534b0786ae))) (q (q (w 0xbc353c36b0006 0xbe0728089010e 0x21e318826d0bd5 0xb92044c19f002d) (w 0x5d427c419f9522 0x2c261f5887c94c3 0xdcc1bc849109f5 0x59403b89409617)) (q (w 0x25de4bb819c961b 0x2c3e42f81050eb9 0x140a0edc1db0735 0xe741cb45038a1e) (w 0x271e4e384f29623 0x13a6274837909d5 0x270a275ca5d0685 0x7643024a5d82e6))))) (q (q (q (q (w 0x23d42794b138c02 0x54a58bc153162b 0x8e41474b19814a 0x2c7638c86609637) (w 0xb9c58fc97302a9 0x293c13e4b21860a 0x293e1fd822f0936 0x2c64591c97305d1)) (q (w 0x11d42294b258202 0x2ca64cc8156964f 0xc541a04b2b84fa 0x26164c28340965b) (w 0x166a2c0c3cf0b01 0x14f42d04b2f844a 0x2cce0bb83529663 0x236c58ecb1d0d9d))) (q (q (w 0xdfa59ac10d093a 0xd12240c4870902 0x11fc5764487855a 0xea4081849c95db) (w 0x16640ff8580966f 0x79c0d84b398b42 0x2cee0e181b9002e 0x264a59ec10102a5)) (q (w 0x2cfe58c80a508c2 0x12725a0c38f08ad 0x2ac410b4b43896a 0x245602589149563) (w 0x126c4b7c96f09e5 0x16a437086fa968b 0x1a6435b4b478da2 0x2d2600183ad0c82)))) (q (q (q (w 0x1b1208ac11502c9 0x2d2e13e898b9316 0x13ca4ccc99904f9 0x55a361c6c311de) (w 0x2d3622188ef9322 0x2c45a7c99302a5 0x6f42a0852c96a3 0x1ac6358836a96a7)) (q (w 0x1c5c38c86db09e5 0x2d561968b328e2f 0x188a342c8fb0d09 0x2d5e1a088fb92ce) (w 0x19940ab4b59860a 0x5f44bc46658dc2 0x1b1637086c496b7 0x2d7637186a31659))) (q (q (w 0x114a346c6a50d19 0xf7a5afc4510056 0x18125b0c3e1004e 0xc3c1734b638582) (w 0x2d9e01583e496cb 0x1c225b4c17d06a5 0x116427a47099206 0x2d7c1cc84509207)) (q (w 0xf7c5b0839a96d7 0x2db647a81548737 0x54a5b7c47509e9 0xf3c27a4b718162) (w 0x1abc36b86fe96e7 0xa425bac36b0ba2 0x263c2214b7783aa 0x2dee03d828e96f3)))))) (q (q (q (q (q (w 0x151429681d10c0d 0x2dfe0de852c96fb 0x25bc24c4b818a8a 0x14b4016839692df) (w 0xe4c2994b838a56 0x14ac4858532970b 0x2e1e29e86009217 0x12725c4c1d30aa1)) (q (w 0x31c2494b8b821a 0xdaa5c6c45108ae 0x2b041b546af8d5e 0x1b4637086d09583) (w 0x9f2366c8d50d99 0x2d7427948d58162 0x2e3e17e835096bb 0x2e4627c843309f5))) (q (q (w 0x16625c9c38f08a1 0xab44c24b958a7a 0x2e663308154972f 0x126c367c6cf0e32) (w 0x2e7615d86049737 0x140a04fc073013d 0x6541264503832e 0x178e28a85e2849b)) (q (w 0x179a20bc367082d 0x14542f445e78a2a 0x14160cb85048bd3 0x92a1cbc363072d) (w 0xd9c20d424b832a 0x7ae0c981ea8837 0x106220ac3670829 0xd9c20e441986ce)))) (q (q (q (w 0x71e0c881c6883b 0x24ca127c195049d 0xd8c1cc49338a22 0x179628a85e48733) (w 0x91a124c1950491 0x145449b4247832a 0x17ae28a85ea926f 0x15fa1dcc3650771)) (q (w 0xd941db457f8a26 0xed61b283b4876f 0x15422a7c5110a9d 0x14442aa45518a22) (w 0x15f6289857c8aab 0x2ada2a9c5110aa5 0x14545534ab786ce 0x29fe0c98a7e954f))) (q (q (w 0x21a588c3631621 0x62c0f140878872 0x14ee284853a83c7 0xeb22e8c50d0ba1) (w 0x14342e943ad86ba 0x173e28685ce8ba7 0x8c211ac18d0469 0x142c2b94231831a)) (q (w 0x100e1af84028ae7 0x10021ffc35f07fd 0x6240da440186be 0xe161ad8384836b) (w 0x11c2280c18f0a01 0xe2451944718176 0x2ad655a886e973f 0x26da119c18d0465))))) (q (q (q (q (w 0xd8c0ed43498692 0x26de0c98b3a83b7 0x280a59dc35d1691 0xdcc4fc4a038022) (w 0x2bfe02a8afe93f3 0xa31fc63f0005 0x18ec00146418c82 0xe31e80028c77)) (q (w 0x67231ec6690339 0x19b40ce46698cd6 0x676337819c8cd7 0xdaa336c6a906d5) (w 0x1bc42c7436b8d5a 0x196638c86588b1f 0x195a32ac70b0ca9 0x1b8432d46578dc2))) (q (q (w 0x1976352865c8cb7 0x1aca337c7110dc9 0x1c4432846a58e22 0x19ce38886728ca3) (w 0x18ea2c7c7110b1d 0x1c4c334463b8e26 0x19b6389866c8cd3 0x19da335c7030cd5)) (q (w 0x1bcc00146778de6 0xdae379836a8007 0x18fa354c6d70d95 0x1b5c357463f8dae) (w 0x19fe34c867e8d5b 0x5a320c6990c81 0x68c00b41918322 0x65e0cb80168347)))) (q (q (q (w 0x5a0c9c193002d 0x68400b4195832a 0x1a663ce80168343 0x5a357c76f002d) (w 0x1eec00b46b38f62 0x1b5e3db80168d97 0x5a370c74f002d 0x1ed400b46e58f7e)) (q (w 0x2600481b0802f 0x6c2007c00f0361 0x1e7c0d840138026 0x141c1b085008363) (w 0x4ce41781328a03 0x1412281c3690a05 0x74c49945058a1e 0x21e28a80868de3))) (q (q (w 0x1a620cbc369032d 0x20bc0d8469986b2 0x1abe3bc86ae8363 0x1b2a359c8330d65) (w 0x20ec36b46cb907e 0x1b863ac86e08daf 0x5a372c8430dc9 0x145014017906e)) (q (w 0x1c0e1bd89f88de7 0xb9a385c6a30685 0x154c2d047118d22 0x1c4e52a81ff034a) (w 0x4145b2471995ce 0x1d6601383988e9f 0x1dbe00780090329 0xd023cec4df09f1)))))))) (q (q (q (q (q (q (q (w 0xf3c2cf479f8606 0x2caa3dac34f0f63 0x197409e47b78146 0x14e629c89768f77) (w 0x110a3dfc44b051d 0xe6a417c5f5132e 0x1c443304933875e 0x27e60818b708e23)) (q (w 0x2caa501c57515cd 0x11c1dc4b498162 0x2e861f183df16cb 0x16642d081ff14a9) (w 0xc4e18986429747 0x12725d2c3a507c1 0x12ec082862312d6 0x175c5c34ba7861e))) (q (q (w 0x2eae25d8b369753 0x188a5d6c70b0da5 0x1ec20b496992d2 0x188c32f8154975f) (w 0xd1447185f68cbf 0x2ece2cc85351763 0x24d25dac1df0465 0x6cc2984bb78d36)) (q (w 0x4d25dcc3810a6a 0x2a441744bbb800e 0x2ef62ac85650c46 0x12725dfc6cf0939) (w 0x3241474bad975a 0x14f459c4bc1848a 0x241e11489069787 0x14f42cc856912d1)))) (q (q (q (w 0x198c2318b7892d3 0x2e3e14a8b8e96f3 0x126a23fc47f1751 0x29c4174ba992d6) (w 0x28f651e8622905f 0xc3c0828ba90c41 0x16a42ae861c9753 0x126a2aec9ab0932)) (q (w 0x1a8c1a34bc592da 0x144f983e2978f 0x2f2e1dc8bc9808e 0x8bc5554bcd8736) (w 0x12ec18a8a82979f 0x2945bc4a838b86 0x2f46053844296f3 0x24925e9c0250321))) (q (q (w 0xa9441749258452 0x191632285f4905f 0x2f5623180a51699 0x1bb25ebc0a50885) (w 0x121a5ecc5730d5a 0x2f764658bdb8d36 0x2ea25efc17312a5 0x15bc4bb4ba98976)) (q (w 0xc641aa456f8ae2 0x12ec24d45718446 0x2d1c24c49778206 0x10065608400968f) (w 0x2f8629a81b30a59 0xdfa5f1c0c108a5 0x59a272c4e309ca 0x13ca3acc4550eb2))))) (q (q (q (q (w 0x1ec20d4be58dbe 0x15ca5f3c45508a2 0x2fa630e862103e2 0xe345f5c53f0a55) (w 0x187429a8a6c97db 0xe7c2cc4a6d8be2 0x17dc12c85d097df 0xf2c1db45d18be2)) (q (w 0x16a403683fe876f 0x1c5c3104bf18b56 0xd044b084f297e7 0x1ab43768be897eb) (w 0x2b065608bf097d3 0x14b25f8c6790369 0x13ca5fbc533073e 0x2c40ab4bf991ee))) (q (q (w 0x2ff618189c697f7 0x13ca5ffc26d0bd5 0xe5422a4c018982 0x301612f824a9807) (w 0x13e2603c07d051d 0x2942224c0982f6 0xe0e1c184409817 0x172c2b782ab067d)) (q (w 0x15be31186210b9a 0x172e1ba838d17cd 0x17361b9853f1745 0x29b64d588e114d9) (w 0xdfa606c2430519 0x78a268c4d509a2 0xd4226ac66b0cf6 0x974126466b8576)))) (q (q (q (w 0x71433dc2930522 0x151c1bf4c0f819e 0x11e4237837e9823 0x30562a1852a9827) (w 0x305e295839d1705 0x120e245848306fd 0x14f45c3843915e5 0xdd42a38af29833)) (q (w 0x177415a86029837 0x307e26584f4983b 0xa4a610c1d50b41 0xad43024c238482) (w 0x309e15f8606984b 0x12bc27a4c298a8a 0x15440d385e89857 0x30be18289c6985b))) (q (q (w 0x30921c1c3fb0705 0xc144b44c258bb2 0x30ce05181529863 0x2e8a61ac31906a1) (w 0xe944824c378a8e 0x26544b684410932 0x30ee0eb85509873 0xe6a61ec38f0a55)) (q (w 0x242261fc3df073a 0x177c3024c41875e 0x311646589389887 0x23a61c888e908a9) (w 0x2f42623c3b307bd 0x7c1c24bd188c2 0x1b72624c4430882 0x29b627986db14da)))))) (q (q (q (q (q (w 0x2fa630e83c517d1 0x312e1ba838717cd 0x1882567cacf0b55 0x23c42794c4d8b86) (w 0x313e2d3827c91e3 0xd4a61cc3fb1871 0x1bfc2e74c518576 0xf245704c538d5a)) (q (w 0x96c2138c5295c3 0x109e1cf83de84b7 0x315620980cd08a5 0x96e311825b0c39) (w 0x242462bc3cb0b31 0x30dc1bf4c598a7a 0x316e58a892a986f 0xf8a62ec41308a5))) (q (q (w 0x2d961c7890916ca 0x317e1b983790919 0x31861f2804b02c9 0xb9251fca3f0c45) (w 0x318e18286230ab6 0xdcc632c3871741 0x1c4e1e5871298cf 0x167a634c25f048d)) (q (w 0x315c5d14c6b8446 0x1c4e3898ae698af 0x3f2636c541165d 0xf2457840fd84d6) (w 0x8c6341823095e3 0x30f2637c6ad0dfd 0xf742564c718a7a 0x2aa263ac45718e7)))) (q (q (q (w 0x2e1263bc305045e 0x10ac20d4c79838a 0x115403d8b9298f7 0x1dc5a04c7d871e) (w 0x150c1d14c7f80fe 0x14ac1d0890a8747 0x151416786069903 0x30561c48c149907)) (q (w 0x1102642c3fb0885 0x170c4c24c8787f6 0xe1c20984509913 0x32361fd8b4c9917) (w 0x2f740ab4c8f814a 0x24062e189009923 0x111a649c0c902c5 0xba264ac49913ba))) (q (q (w 0xe745d04c9792e2 0x326e1568bb29933 0x181264ec3731931 0x28c59a4c9f8bba) (w 0xdfc1e785989943 0x293e0538a4e9947 0x2bca652c53d0a55 0xb2c3034ca78c22)) (q (w 0x32ae21a85e89953 0x13045f94cad8c06 0x32be1e6805097e7 0x642658c1050935) (w 0x1f32659c02900f6 0x32de3e98cb587d2 0x1f4a65cc39108a9 0x162c3e64cbb87de))))) (q (q (q (q (w 0x12d46174cbd8fb6 0x2ff625b8bfc985f 0x115265fc10f0f25 0xfac3e64cc188ee) (w 0x2d762608b5c9987 0x331618a84c1138d 0x58a65dccbb0fb9 0xab43f04cc782de)) (q (w 0x332e18183429993 0x188a666c3150fc5 0x44465f4ccf861e 0x23ee47d8a80997f) (w 0x2fd2668c05907c1 0x5525fac469055a 0x4243204cd391ae 0x9643104cd5820e))) (q (q (w 0x2a0212cc3110682 0xdfa66bc3051512 0x13d466cc4df09b6 0x4c007879299b7) (w 0x33343a84cdd8fae 0x337e26f84dd199b 0x1412670c5c30b51 0x1f643e5852b0c16)) (q (w 0xe741d087db0b12 0x339610585a099c7 0x1732673c5890fb5 0x16243ee87d919c6) (w 0x14c2671c7db0b06 0x160c3ee85a10416 0xf8c3ed85890fb2 0x33a63ed858b0f9a)))) (q (q (q (w 0x5243a8830f17e5 0x1f142e182050406 0x185425587e314aa 0x2e8421984370c1a) (w 0x82c2cf83cb06fe 0x338c22c87d70a66 0x162c3e683e307be 0x1f74674853d0fc2)) (q (w 0x1f6c2c487d90b06 0x1f4c3e585050fbe 0x33b6110821099d7 0x295404181ab0491) (w 0x183430a84ab01be 0x120457484370856 0x167c1e5837f1742 0x141467585330416))) (q (q (w 0x1f7467187d70f96 0x25742c487d90b06 0xf7c023805f0f26 0x1f6c2c587cd07c6) (w 0xde43088ba099d7 0xaac5da8cd699df 0x1f140868b211766 0x94430586130fc6)) (q (w 0x86c1108cdd0f8e 0xebc1e587d10b3e 0x33ac2d28cef06fe 0x33a429e85410fc2) (w 0x17c3b8879300ca 0xf7c1f1804712ba 0x11643ea87d70f96 0x1f642c187dd19c6))))))) (q (q (q (q (q (q (w 0x1f6c2c587cd0b12 0x170c25a8a6c976b 0x33a625b8b4494db 0x842675c00919b9) (w 0x3132677c5a103a6 0x86c1094cf1860a 0x48c05b816899e7 0x33de02c83e499eb)) (q (w 0x85a67cc42b082d 0x159a67dcab1038e 0xc0c35f44ff89fe 0x1f143ef8751190e) (w 0x18ac307860b0292 0x149c3e385991746 0x1f3c10982170442 0x16243ee87d9071e))) (q (q (w 0x1f6c21984370b06 0x13402087d106fe 0x33441d983b10096 0x11643eb87cb00b2) (w 0x159e5da838119c6 0x12043e78c0b0e55 0x11643eb87cb15d2 0x1caa35fcbb50702)) (q (w 0x404052875102f2 0x187a605c15502ae 0x170c1748cfd8ab6 0x12243a887e1061e) (w 0x12b439580ff0232 0x110422283f3014a 0x198c34889ab131e 0x116427c8c0b0cc2)))) (q (q (q (w 0x1e4c1c787cf0702 0x2ed42c487d90726 0x1f8c30887df0ace 0x1dc430a87c50c1a) (w 0x2b72605c7db151e 0x29fc10b4add8866 0x2e8c2938cff842a 0x302c1ee83af1a03)) (q (w 0x1f2c306861515ba 0x159c5da8ce30fae 0x16243ec85830fba 0x18346804add8fb6) (w 0x16243ec85830fba 0x2ed41ee85670fb6 0x14b2605c615075e 0xf842d08d018416))) (q (q (w 0x1f74671848d0a7a 0x141456e838f0b06 0x16243ec8c0b0c22 0x340e3e58bb50fb6) (w 0x1b6c3f089ab1899 0xc3c39584f30906 0x1dc43a88b3f0982 0x12b407f81230232)) (q (w 0x1f1468183790856 0x183430a87df0fc6 0x1f5c3e58c0b0c22 0xe3c3e7838108b2) (w 0x16243ec83930f26 0x1f4c2b38bb50fb6 0x2f0c2464c0b95ba 0x2b746058433099e))))) (q (q (q (q (w 0x1f7467187d70f96 0x16243ec838f0b06 0x29ba267cbb50fb6 0x5543e388cb19be) (w 0x167c3a882210206 0x1dc45ca848d09be 0xdfc1e783c9151e 0x338c3eb87cb0866)) (q (w 0x1f641c785830fba 0x1f445da87db0b12 0x8fc2df448d899e 0x17c43ef83f30b82) (w 0x26544708c870882 0x1f1256ec69b0d3e 0xc5418187e30c1e 0x86c66e8add0686))) (q (q (w 0x167c29a85410a46 0x197a56ec3810b32 0x15d43f183150976 0x1d440818add0ad2) (w 0x5f40bc87710f8e 0x317c24884f902e6 0x1f74671845906f2 0x1e4c1c787cf0b06)) (q (w 0x1f6c2c487d90726 0x133c3e88567176a 0x121a32fc7e1091a 0x1204363872b0d46) (w 0x1dc43eb87cb0d7e 0x133c2b383b9151e 0x2b760f582108d7f 0x12d43f185770c1e)))) (q (q (q (w 0x12d430587e29817 0x1b7c64384f30fbe 0xd0c34d86a1132a 0xe0422c86bf0fa6) (w 0x16243ec838f0f9e 0x133c3e88bb50fb6 0x340e30781ea99bf 0x149c10881f914aa)) (q (w 0x341611085a10b3e 0x8a43f18c630f89 0x1f7c2df860b0c26 0x19244ca89ab190e) (w 0x13cc37186d90db6 0x168429385231816 0x1f742b3838108b2 0x1f641c787cf0b06))) (q (q (w 0x1f445da87db0b12 0x302e2158435099e 0x182c1f085051a01 0x302c10d859714aa) (w 0x338c1bf84cf0772 0x34143e387cb0fae 0x160c3ee85890fb2 0x302e5da85670fb6)) (q (w 0x9c4536823f0fbd 0x86c14a87e319ba 0x167c5d986350a82 0x1f4c17e8c0b0b32) (w 0x1e4c22c86bf19be 0x123426787d10726 0x338c1bf8435086e 0x34143e387cb0fae)))))) (q (q (q (q (q (w 0x160c3ee85890fb2 0x197c5da85670fb6 0x302c3e9423f8fc2 0x1f5c3e5857515da) (w 0x8fc2c487d9172a 0x197e3ed85830fba 0x1f143a881170291 0x30c417e8315011e)) (q (w 0x13bc25a8969091e 0x159c3c9838f19c6 0x337424684cf0fa2 0x86c5da8393043e) (w 0x2e8c1e983790fc6 0x8843e38b950cbe 0x16243ec853d0b42 0x1f6c2c187dd047e))) (q (q (w 0x133e05289fc891b 0x12343e984890e56 0x2e8c1e58a8f0ee2 0x8fc29e8b950cbe) (w 0x1f743ec838f0f9e 0x11643ed85830b12 0x8fe65e8bb50702 0x592246c1b90a59)) (q (w 0x197e089856782de 0x2eba35fc06107c5 0x277422049fd8856 0x31bc2e849dd893e) (w 0x29b63eb8cea8ba3 0xd4a5d7c2c906ad 0x302e1928bb58586 0x31be04981170289)))) (q (q (q (w 0x84266ec1d3038d 0x8040284cdf8372 0x5520a1c143028a 0x53c34a42018206) (w 0x1e241f78780829f 0x2bcc6168afc99c7 0x2bf6131824a95e7 0x30b62288cb308a9)) (q (w 0x14cc29a81b314f9 0x8c0ca4ceb8a56 0x86c2cf4d0180f2 0x2b8e0658ae29a0b) (w 0x6524c4c9890689 0x6940f54d0780f2 0x342667f8cfb038e 0x3422685c4ab1605))) (q (q (w 0x5a2684ccfb0092 0x12467f4d0d922a 0xa744c44d0f842e 0xc0c14e89d29313) (w 0x34461ce839893a7 0x1044689c45708a6 0x345e1f5884c9a2b 0x14f453a4d199116)) (q (w 0x34760e082909a37 0x347e0c98191042d 0x34861b183651605 0x61a691c0611485) (w 0xe3c5814d258442 0x84c0e8804d038e 0x33ea693c061042a 0xf8c1f0838f009a))))) (q (q (q (q (w 0x318602b8c609a53 0x28d2695c9f706fd 0x27641734d2d80ba 0x34be065816293b3) (w 0x2562698c38f0a65 0x49c09184ab16ce 0x4f2255c16502ce 0x2d9e17386950cb6)) (q (w 0x2292699c22f0b59 0x8bc13d4d359452 0x144461e88949a6f 0x11241f14d398a1e) (w 0x34ae1c38d2a8893 0x14c269dc2231869 0xe7c22a4d3d871e 0x9c6884d3f8742))) (q (q (w 0x14ca688c45708a6 0x17ca6a0c025004e 0x8a453c4d438b86 0x26ac2e1861c9a8b) (w 0x61c07884529a8f 0x33c06489589a93 0x1400680dc9a97 0xa340678d069a9b)) (q (w 0x296430f4d4f8522 0x2e8c1cf83e294b3 0x354e29e852c9aa3 0x19162e184690c89) (w 0x8ae115830905c9 0xfc2184c48909f5 0x25ea1f8c66d0d72 0xf241dc46b98712)))) (q (q (q (w 0x355e1cf89f29aab 0x5926acc39d13e5 0xbe410b4d5b8222 0x357e2a385989abb) (w 0x110a6b0c3eb0fd5 0xc543b04d638162 0x2d2e5a58bd09acb 0x1fac3bd81010eb5)) (q (w 0x1e24080876697a3 0x7543014d678ff6 0x205c1f7880c9ad3 0x35b61f388489ad7) (w 0x1b2a6b7cb2d0e99 0x35c6450800f0012 0x35ce10e82190011 0x35d610e82190edd))) (q (q (w 0x35de10881f503d5 0x3c00481930421 0x3c00481910362 0x3c00487969af3) (w 0x6c46bc4d7b8fea 0x35f602d81669af3 0x48c4e04d7f817a 0x8440218bd29b03)) (q (w 0xfec5a24bd38426 0x36161f487ea9b07 0x92a6bdc0131af5 0x35e26c3c2fb0c26) (w 0x10b420d4d798026 0x3c35744a5894a 0x1e0c00987830012 0x12ec5258acc9b13))))))))) (q (q (q (q (q (q (q (q (w 0x29642f94d8b862a 0x3636009879a94b3 0x20440f281e90012 0x240078d8c9b1f) (w 0x16c3cd4d8d9022 0x364e17982109b23 0x365605b812102d1 0x365e02a805b0345)) (q (w 0x2ea26ccc1f90b3d 0x1546c84ba98b86 0x79c02d81929b23 0x366e10d8211042a) (w 0x367640683e9100d 0x17d26cfc17309f1 0xa0c16948f191e2 0xe5a6d0c1d104ba))) (q (q (w 0x1f46494da397ee 0x7441084da58526 0x10b420b4da783aa 0x36166c287f09b53) (w 0x21626d5c3e910b9 0xfac45f4dad87d2 0x36c62bb8d049b5f 0x1426d9c05b02d1)) (q (w 0xfa454d4db587a6 0x12d425b876c9537 0x36e60df82169b6f 0x1b5a6ddc17302cd) (w 0xea45d34dbd87d6 0x1dac23487229b7f 0x220423487389b83 0x371669f85529b87)))) (q (q (q (w 0x1fea6e3ca4b1899 0x167c2aa4d619ac2 0x1fc425b87529b93 0x13ec23989e69b97) (w 0x37360878d2e93cf 0x36ca697c1211a5d 0x36b44464dcf81a2 0x374e1f488889ba3)) (q (w 0x22426eac5c311e1 0x34c4e54dd79b56 0x376e0df82929bb3 0x2a5e2698a9b152d) (w 0x377663e85ff1879 0x106a6efc2f70525 0x115c22a842b0c26 0x378e1f4884a9bc3))) (q (q (w 0x216a6f2c3e70e69 0x13044414de787d2 0x21626dbcdb70ebe 0x14e44594ac5958a) (w 0x14242e185c70f82 0x37a61f788be8a73 0x37ae17d80791b0d 0x1cd2361c6c31909)) (q (w 0x2dc0b04ded87d6 0xfbc3d54def8242 0x37ce1798da69be3 0x59a6fac3d100a1) (w 0xfac4284df78052 0xdcc1ba84ec9bf3 0x28c66db8a309bf7 0x13e26fec3e910a9))))) (q (q (q (q (w 0xb2c1ab4dff9bf6 0x114c5af80d69c03 0x380e0e1821496bf 0x14142964e059a82) (w 0xa410a4e078c26 0x86c6c44e098046 0x7043c24e0b843e 0xe845c44e0d8b12)) (q (w 0x181a707c6030c0a 0x17a421a83751712 0x81c1464e119c1e 0x85402281ea9c27) (w 0x7540e881a51b4e 0x385e18e83509c2b 0x1dea70cc53d0b35 0x15242d04e1b87d2))) (q (q (w 0x387e10f85a09c3b 0x1e12610cc210c0d 0x14140e8852d0b12 0x15243bc86070f0e) (w 0x1e1a589cb130baa 0x196409e4e218b12 0x1e12712c69d1c47 0x17745c38e219c42)) (q (w 0x3882589cb131b12 0x18a42cc4e278a7a 0x18946b44e299c4e 0x389c6c485990b42) (w 0x18d413286029ad3 0x8bc5a54e2b8bba 0x1dc414a83fb014e 0x3074301878b0efe)))) (q (q (q (w 0x17743b9860b0c1a 0x2bb43be87250f02 0x38ac2ba8c130906 0x2c4c7138e291ad2) (w 0x2c4e3c187790c1e 0xe625a5c3a90939 0x35a620d8be7000e 0x764713c3a10aa9)) (q (w 0x12d43bf4e298bfe 0x38be2a2852c9c5b 0xcd2417c463105d 0x30d2199c3330356) (w 0xf245d043358576 0xa32718c39b13e6 0xfec64a4e338576 0x1ffc231872c9c6b))) (q (q (w 0x1f84231872a9c6f 0x38ee0168c2c9c73 0x181a71ec2030b3d 0x118c39d4e3f8576) (w 0x11844474e4188be 0x1cda721ce410e92 0x3692722c86108d2 0xe945474da58192)) (q (w 0x48c09381909c8f 0x390c722886e9c93 0x39366f3888e9c97 0x2562727c2630519) (w 0x1bd430f4e519396 0x11441cf8b6a8deb 0x222423087429ca7 0x1d1c230888c9cab)))))) (q (q (q (q (q (w 0x86419583509caf 0x167c1018d789cb3 0x397602282109cb7 0xa4414680790499) (w 0x39861d28cd09cbf 0x34a2731ce3d066d 0x397410a4d2980b2 0x8941118d889cbb)) (q (w 0x397c177828c9ccb 0x75c0e982149ccf 0x39ae0658d1e9cd3 0x3542736cd5707c5) (w 0xee41f04d5186e6 0xb345b44e6f86e6 0x11441cf86069ce3 0x28ae0648a2a9ce7))) (q (q (w 0x180250fc055143d 0x14541be8511091e 0x34843d14e7586ee 0x19fc35b4e778322) (w 0xb3418d83528d6f 0x39ee26684f89cf3 0x9c273ecae909f5 0x188404282290b82)) (q (w 0x1a444d5813b05ce 0x14273fc30f0cb2 0xf60a2814b007a 0x52e05b80bd0f25) (w 0x3a061b98379091d 0x32ca282c3690a09 0x112c4fe4cb386ce 0x129603f84a493fb)))) (q (q (q (w 0x1602657c041195d 0x14445c445818a26 0x352e0698d4a9713 0x3912605c1771815) (w 0xd945704e419c82 0x2bc61b38af095c3 0x52a722c1771cf1 0xc7c637414b817e)) (q (w 0x1dbe009876e98df 0x306a6edc0d51bb5 0x11e47394c1b86ee 0x1c0e1bc87029ce7) (w 0x303a200c35f0801 0x14346294c0f800e 0x349e0028d2698a7 0x383a694c0051a51))) (q (q (w 0xdcc4994e0f9452 0x14e62e285389267 0x36e06d800701bd 0x312a06fc1b10edd) (w 0x18546f045c588f2 0x329e3068ca68edf 0x12a602584a90771 0x19ea6bdc7f51af5)) (q (w 0x170c4894de1837e 0x12e46584913990e 0x12dc0828d828973 0x2eee0028bba9b07) (w 0x149c66e4e7982d2 0xc9c1a84e83805a 0x3a1e6bc8e858562 0x7aa744c3e90eb5))))) (q (q (q (q (w 0x84c0268e8b83f2 0x3a2a746c061151e 0x1dfa745c2111cba 0xac41a84e8f8c22) (w 0x3a4e1b98a549d23 0x3a5600880150f35 0x3a5e28885130b35 0x3a662e083f30b7d)) (q (w 0x167a74dc39908a9 0x8c1484e9d9d16 0x3a4e74985529d3f 0x383a750c10f1925) (w 0x9141494ea38382 0x36466c88ea58192 0x9146c681e70341 0x27ca74ace950476))) (q (q (w 0x3aa635f8ea79cde 0x2f4a755cea30521 0x2fdc2aa4ead8092 0xe044ff45558a5a) (w 0x34041464eaf8a6a 0x345e54d8d169a03 0xc3c758c5c317e5 0x3a3e747878a9d67)) (q (w 0x397a75ac0bf02c5 0x14f43014eb78c16 0x353c0df81909d73 0x3240678d1e9a9f) (w 0x3af613686029d77 0x3afe02f80590d5d 0x313252bc05f14ad 0x4c68f4ec1861e)))) (q (q (q (w 0x6c46b9800f1d87 0x1b926b9c219043a 0x2294004800f0026 0x368e6d185329d8b) (w 0x3aec4ea80c9180d 0x301e69080611a9e 0x13c25683d100a5 0x352c4e84ec78766)) (q (w 0x21c2764c00b12b2 0x3b364368ecb8b86 0x2e8a767ca8f1b45 0x1c62768c59907a6) (w 0xa2a769c37506f2 0x15dc2cf4ed585da 0x3b6621784529daf 0x35a76dc077025d))) (q (q (w 0xbcc6774edd80ee 0x3b7e0db828c99df 0x1882770c2fd13ad 0x2952771c97712d6) (w 0x1bc41f14ee58c1e 0xc5c6bc4ee7842a 0x88c19a4ee98632 0x2ae61128ab89dd7)) (q (w 0x2ba2776c0c7051d 0x170c4544eef89be 0x35c2454c8a51142 0x4c37289750b86) (w 0x22a64548009001e 0x65a778c3eb10b1 0x143c004800f0026 0x3bd60e085549de7))))))) (q (q (q (q (q (q (w 0x64277bc23701bd 0x6c40078ef98026 0x30d610c8c349df7 0x22f277ec42f0bd1) (w 0x220277fc8c10b86 0x3ba2780c76b0976 0x2bb427a4f03836e 0x170c3f04f05875e)) (q (w 0x3c161b28f049e0f 0x3c26165821d06a1 0x1542785ce390f9d 0x2c0461f4427884e) (w 0xc7c11b82fa9603 0x3c3608b82fa987f 0xac1484f0f8636 0x6ec77b828e9e23))) (q (q (w 0x113406c4f138052 0x3c5e02186ae9e2b 0x321278cc4f50f01 0xe045644f1b88c6) (w 0x3a7e0128e9e9593 0x3c7623a848901b1 0x3c7e12182370bd1 0x30fa790c5790b3d)) (q (w 0x1dc1474f238236 0x3c5a792c24105f6 0x81c2d04f178046 0x3a4e74985a09e4f) (w 0xa32794c0cd051d 0x6f477b4f2b8382 0x3132796c28f0522 0x38fa4a8c4f312a2)))) (q (q (q (w 0x3cc62a48f2f995a 0x337a799c5c11739 0x4ac5e94f35843a 0x180c65586069e6f) (w 0x3cee16585451e73 0xb2479ec17d06ad 0x118c0538a7c9e7f 0xb2c3014a7d854a)) (q (w 0x3d0e0698d1c9e83 0x280467f804d1d9d 0x303c0e08da300c2 0x8bc13e4ecf8a0a) (w 0x1bd637a85aa9e8b 0x180c7a082c51de5 0xad415f8ef29e83 0x3d260b784fa9e8f))) (q (q (w 0x1ca27a5c0611dcd 0x2439f800f0026 0x2400b4f4d8e7e 0x3d3e44c8013001e) (w 0x3d4600980090325 0x4c00780090f45 0x8e41464f5390a2 0x3d5e080875e9eab)) (q (w 0x1fda7acc1551256 0x33b27adc7f90b12 0x24676c1910326 0x34d40098f5d801e) (w 0xc9c19581b10bda 0x144c2cc4f5f93ae 0x3d8e0078f618a22 0x1524301862f0b45))))) (q (q (q (q (w 0x18be7af822513ae 0x21ca2eac5d50c05 0x3d5a7afc84d0752 0xea459a4f57821a) (w 0x4c0d88f5c9ecb 0xb2c16285130aee 0x3a5c6bc4f5d8c5e 0xb2c16282211ecf)) (q (w 0x71c72e462f8c5e 0x1cdc3db87ce9ed3 0x2c405187369ed7 0x3d74635862e9edb) (w 0x4c00487aa8c5f 0x2c71d4c6b801e 0x7ac1094e3b800a 0x1d327aec005004a))) (q (q (w 0x1d4a7b7c105021a 0x2943f64f718206 0x1f3a7b9c72d0ee6 0x3dd67b6872b014a) (w 0x1aca442c88518d5 0x225400780130012 0x35c60098d7098d7 0x30ca7bbc0b104fd)) (q (w 0x10d449b4f798202 0x3df605389889ef7 0x78a7bfc29d0681 0x3e0617282e7006a) (w 0x34ca21ac4350bc5 0x183442f4d3387f6 0xc260b983089f07 0x3e1628a85110c01)))) (q (q (q (w 0x3e1e45d89351029 0x3b8e18a84bb1dc5 0x28ae50f8a2b1a9d 0x2bba7c4c173129d) (w 0x325c24e4aef8356 0x1f3c7ba8bce992f 0x3e362c1886a9f17 0x3e462bb8f8f90d2)) (q (w 0x24aa7c9c17502c9 0xfbc4304f959196 0x3e6625e86ac9f2f 0x2562188c3110625) (w 0x2a02189c1650222 0x12f43584f9b8d36 0x12fc7cc4f9d897e 0x3e7e2d28e5e9f33))) (q (q (w 0x6d25c2c1c31709 0x34dc00e8f810332 0x1a3c4c08f45045e 0x3e0600e81b48333) (w 0x3e862968e690aa9 0x21aa7d1c92b10bd 0xa643214fa59f2e 0x45c4ac42998546)) (q (w 0x270608789c09f4f 0xbaa7d4c0a102a5 0x2841494fab83ba 0x3ebe0aa877c9f5b) (w 0x6d27d8c10d10bd 0x1641094fb38ce6 0x3ede6a08da29f6b 0x32ca7dcc91512b1)))))) (q (q (q (q (q (w 0x1c845604fbb8766 0x1a6c23284b5097e 0x12fe1a08c89149a 0x18da560c12112b1) (w 0x12243024fbd8212 0x38be0dc8e2e9f7f 0x3f0643589e90b41 0x5e427c4fc38a2e)) (q (w 0x87c10d87a69f8b 0x3f0c103852c9f8f 0x3e6a7e4c86713d2 0x19f40cc4fcb8d1e) (w 0x66601a863f0cf2 0x219a31fc5691729 0x17241ff46798b12 0x33542d585af0d7a))) (q (q (w 0x2a40568563021a 0x1c847a282e505ce 0xd0434d89810d1e 0x30aa33ec22f060a) (w 0x3e5453746bd88b2 0x217c4048c2b860a 0x21a27e6c77d0c22 0x21b43d288230cfa)) (q (w 0x19f6404877d0f9e 0x1a547e7c6471255 0x217c08682e71fa3 0x3f5610583e09fa7) (w 0x14b424185a1075e 0x21ac4f488490c0e 0x19e42c185890b16 0x219443486170a0a)))) (q (q (q (w 0x268c14a8619104a 0x3f3433e829d0e6e 0x19f63e788090fda 0x3f3607f8567161d) (w 0x3f5e05080ff13a9 0x26043478f4505ce 0x5ac4aa4fd9845e 0x2d0a7edc0ff161e)) (q (w 0xb9c34a86d11c8e 0x6627eec85f1fb6 0xb9c1728069003a 0x26043478f451a6e) (w 0x7611783410d36 0x1a605b810f02c1 0x66642483e910c1 0x21a27efc1b30501))) (q (q (w 0x3f6c1744fe18cf2 0x188c4b48e4b0ab6 0xc1443084b509e6 0x160c435858b10be) (w 0x1a744d5869b0d1e 0x3a627edc6a10dbe 0x85c24f861f0a52 0xf8c0ee85650ab6)) (q (w 0x26ac7ed8fcd05d2 0x1a6c34e868f12da 0x2124030885f060a 0x202418283430b16) (w 0x157c24e4e9990d2 0x184474c455f8c46 0x3a6633e87ed1fc2 0x762c5858d0039))))) (q (q (q (q (w 0xd0434d8fd91092 0x21b418287a51046 0x286c2c68fdc9f9b 0x3f744244fd990ce) (w 0x3f644b4886b0b0e 0x3f6e182885f096a 0x5ac10d8e491d8d 0x84c55b83931cee)) (q (w 0x329429684ab19ea 0x27a443380611d72 0x16247e4884910d6 0x21a4282858b0b06) (w 0x209418488611fb6 0xa544d1829d0e6e 0x21b411788091f9a 0x1fb433e8e990f9e))) (q (q (w 0x12d458a88da8957 0xef420f8400956f 0x1b645a1849b09e6 0x1984465806513b6) (w 0x16402f892b12b2 0x107e25a810d10c6 0x1e9a74cc3290f4d 0xd541ab83290592)) (q (w 0x842763c1771816 0x3b9c2d04fc98366 0x162c424841f1f86 0x21ac110858910ce) (w 0x17da773c8690b06 0x15a443786230d7a 0x16842cf85350a7a 0x1c1438a8ee710c2)))) (q (q (q (w 0x8842c488671f2a 0x3f0e434858310d6 0x1d740bd8ee710c1 0x88417e830f06aa) (w 0x3f36434858310d6 0x1cdc29e82a510dd 0xd5c430817d0b42 0x3f347e182951dce)) (q (w 0x162443588670442 0x3b9e43487cf0b06 0xd545838e011d31 0x3b9c42f4e9982f6) (w 0x1fb4773c5a50c22 0x21827e1c77d0956 0xa547b54a7394e6 0x87410c87a69ed7))) (q (q (w 0x21a27e6cec71816 0x8847c74fdd8b06 0x187c2b1819e9fc7 0x21bc2b48ecd0dea) (w 0x21ac4338b310b3e 0x3f8c43485830b12 0x1f3c436822f0c32 0x3dac4eb419f8fda)) (q (w 0x3f34434858310d6 0x67c17e830f0eba 0x1f3c436822f0efa 0x12ac7e1819f8fda) (w 0x3dae16286048deb 0x3f8c2554fc38bb2 0xd545838e629fcb 0x3f7443581711d8e)))))))) (q (q (q (q (q (q (q (w 0x3f9e2c489e89d8f 0x275c434859b05ae 0x21ac3d381f503f2 0x149c0268b029fd3) (w 0x3fa40d585a103d6 0x18410982150372 0x162c2c4884910ce 0x3f74763886b10d2)) (q (w 0x3f9437a84ab0c32 0x2124746859e8957 0x21847cb83e910d6 0x14fc2d046f582ea) (w 0x13ae08084ea9607 0x18da746c1b31261 0x318c4344ec7815a 0x1a6c34e868f1356))) (q (q (w 0xc147ed89a30682 0x184442f84b51012 0x21bc4b48fe098c7 0x12d4631873717ea) (w 0x3f744358809060a 0x3ee2631c61110be 0x162c424895500fa 0x25560b98d7f10d2)) (q (w 0x28407f8cc7161d 0x2604347827d05ce 0x1cdc14e83410d36 0x1f3c631886112aa) (w 0x184440483050452 0x255633e84ab0fda 0x21ac75c89a30039 0x27544248a1b0b0e)))) (q (q (q (w 0x1e403e826304ba 0x2554436824f0492 0x12ac3e787a51046 0x19f43f68809060a) (w 0x4042608b66803b 0x3b9c3be467d861e 0x740cf801d0fda 0x86412e87a6833f)) (q (w 0x25561aa8353043a 0x1f456189d50331 0x275a0ccc24700f2 0x1bd2123c25f04ba) (w 0x67c00e817514e6 0x255412f81988deb 0x67c00e84ab0dea 0x6664658154803b))) (q (q (w 0x219a0cfc3431011 0x21a474585890372 0x21c237ac59f0957 0x286e00e89558c16) (w 0x1682539c21f14a1 0x40409e4c6399ba 0x2cda663c69d0cb2 0x66434d4ee7963a)) (q (w 0x3ee60128cdc8333 0x3f8219ec8cf0679 0x13847e24fdb8372 0x3f9625b8cb09f8b) (w 0x1a3c173810d1f05 0x8bc40483430d36 0x25e27f4c7cf10da 0x3fa43be4feb82f2))))) (q (q (q (q (w 0x174e21185d29fd3 0x232c438860d1f45 0x3e327f6c69b1f47 0x18d430188690b2e) (w 0x29ce53988609f1b 0x1e9a7f7c21b1f1d 0x3e342ee8fef14e6 0x3fb41a282951346)) (q (w 0x29ce40482fd10e2 0x29ca7c6c58b10d1 0x21c441288651fd6 0x29ce4388fe90efa) (w 0x743f68fa314dd 0x25c1384a6f9012 0x3f6c69b87a7052a 0x18d47c88e8b0366))) (q (q (w 0x3f3c42f4fa38fda 0x1fb47d1860d0d16 0xdfc58188669f47 0x1e9c43485e10b12) (w 0x209443284ab0aea 0x744388f911f1e 0x21a42c18a528957 0x744388fa30956)) (q (w 0x29bc17e87cf10da 0x1df400e87ed14e6 0x15dc3d344ab9436 0x8bc275877c8bc3) (w 0x202418187cf10da 0x1fb450d84ab0eba 0x13ae537877c8957 0x18d2529c64702a9)))) (q (q (q (w 0x6ac13181491b6a 0x924006807d00e6 0xc0c3ae860b049e 0x1fb425584eb05fa) (w 0x12ae404801d10e2 0x1fb41178a1b10d9 0x236c7c144eb8f9e 0x21b47a2868b0c8e)) (q (w 0x1cdc7ba829d1436 0x21c43e787ed0956 0x12ae3be8809003a 0x286e3be84d71fa5) (w 0x67a537c5470b41 0x1df450d875d198e 0x4340cc419f895e 0x13cc1fc846a9437))) (q (q (w 0x232c4ed86d90936 0x2714436892b0cc2 0xa6c245819d0d52 0x218c14a89a3053e) (w 0x43407187cf0f4a 0x218450d83451012 0x135c27284e110be 0xc0418182ff0eba)) (q (w 0x20244128865033e 0xd120cec4af0efa 0x135c42f819f9436 0x1c447bc44d7853a) (w 0x135c3ae83030202 0x13ac255819d0e6e 0x7443887cf0fda 0x21b20cec77d1012)))))) (q (q (q (q (q (w 0x2dc4ad44ab8c16 0xc4a26bc16302ca 0x2562034c0691afe 0x1a426b8055021e) (w 0x674034c16b1afe 0x85c07f8faa8627 0x3e34424806113aa 0x3d1469b80a10366)) (q (w 0x1a3c4aa886d045e 0xa741a2869b1302 0x20240ce83130e6e 0x6763f687cf003a) (w 0x8bc173860d161d 0x1f3c189c60b10da 0x332c34d868f0606 0x74438875d1012))) (q (q (w 0x2aca0cec19d0fda 0x1cda26bc69b0d1e 0xa54152835302fa 0x1aa61618b6889d7) (w 0x672255cf8b0955 0x3ec47c547119fc6 0xa54305886d0c1a 0x1fb41968fcd06a2)) (q (w 0x25560ce801d10e2 0xd4414a82c30955 0x1bd4435495b864e 0xcac3d388690b06) (w 0x25543ae810112b6 0x74438819d0e22 0x38542f046f58fda 0x160c76b886a8bc3)))) (q (q (q (w 0xd444348e150f4e 0x1d74080895b0dea 0x7443887ed12aa 0x34da37ac711033a) (w 0x25560d9853514f6 0x182c7458a7510da 0x3e5c725863510d6 0xd440b88ab504d2)) (q (w 0x21bc3f68327160e 0x286e0b88bae92b7 0x217c34a84b717c9 0x286c725860d0626) (w 0xcac19687a70eba 0x256c43087ed05fa 0x67438886f50efa 0x29ce3e7801d10e2))) (q (q (w 0xd440b88e1505ad 0x1df44ad8a7306aa 0x7443887cf0dea 0x21b24adc711033a) (w 0xa942554a739f16 0x1d7479f81010e6e 0xc9c195832d0f4e 0x7443887cf0fda)) (q (w 0x256c388886f033a 0x12ac4384a7b8efa 0x1f3c43784eb003a 0x5ec3ae810102fa) (w 0x6743888a7b06aa 0x29843f6877d12b6 0x35b24adc19d12b6 0x219c0dc821500c2))))) (q (q (q (q (w 0x14d4597886b0a6e 0x13cc36e88e10bee 0x286c39b8e4b054a 0xc9c19586330f4e) (w 0x14de4378861095e 0x17dc29a8a751f49 0x392c27986dd11c2 0x14dc1aa8171156a)) (q (w 0x1f3c43086f50efa 0x21bc0ce801d10e2 0x14de4ad84af0e22 0x256c00e862d10e1) (w 0x5f4255877c8c5b 0x18b41aa84eb02ea 0x14dc27084cb161e 0x1f3c3f6871112b6))) (q (q (w 0x21bc0ce801d10e2 0x1ac41fc84b889d7 0x276c559830b0c86 0x3de415086610d22) (w 0x3dbc39b875d1f16 0x5d4738817b0efa 0x217c2bf83bb1f2e 0x18d4306835310da)) (q (w 0xc9c2ee82c50c16 0x87410c87a704a2 0x1f3c3d288631046 0x2942150c62f10d6) (w 0x13ac1fcc8610c5e 0x12e600e8871033a 0xbf43e783130fd9 0x4040a7801d10e2)))) (q (q (q (w 0x3cfc7ba8e990eba 0xcac3d3877d0972 0x21c427582a1064e 0x53e0ce87ed003a) (w 0x182c738829514e5 0x1df4080814f06a2 0xa8425c8e990eba 0x1fb400e887109d6)) (q (w 0xcac3d3414f833a 0x5d458383551c02 0x1fb415084b9029e 0x13ac0ce801d10e2) (w 0xb2c2a68608829f 0xc9c19586310f4e 0x2194412897b090a 0x12142ee8f6a8543))) (q (q (w 0xc4e432882512f6 0x1e9c72c82950955 0xa847848e710626 0x12e427084cb161e) (w 0x7443887ed0efa 0xc4e0a784eb033a 0xd4c10c82c50f4d 0xa840ba8f0906aa)) (q (w 0x13ac0a7831307f2 0x7600e8871033a 0x3ae42e0863f0c3d 0xdfa0a7c86710d6) (w 0x6762cf8a2f079e 0x3ef2150c5cd06fd 0x2a47634313820e 0x12ae47c8f4487f3))))))) (q (q (q (q (q (q (w 0x132425ccaed09f5 0x137c25c44eb89f2 0x140229bc4f90973 0x174c2d7454d8cde) (w 0x19bc38085010b56 0x1df22e9c63d0c86 0x10cc0ce46099eea 0x4342af8cd6833b)) (q (w 0x1844434885f096a 0x1a744d5869b12da 0x21843f683050682 0x18c60ee8cd68c5b) (w 0xba4311855b10d1 0x1a6c34e868f1356 0x1a43ae8b0f165a 0x217c25a8bf50e6e))) (q (q (w 0x18443f6830510c2 0x21c4316877d10de 0x155c28c850080d3 0x3e6430f85f30dce) (w 0x1a7434f89ab11c2 0x12fe1a08a4d097e 0x21b2280c3051499 0x1fb44308305097e)) (q (w 0x1a4766882310c6 0x2802034c86f10e2 0x219c086841f0c62 0x162c2c4885f1092) (w 0x16943f688690c22 0x21c43be8861003a 0x5a40938fd8883f 0x20946a78d1d00aa)))) (q (q (q (w 0x8a43f6830510c2 0x2f0400e80bf051e 0xa54438801d083e 0x21bc03482ad0e6e) (w 0x2fdc3798da2883f 0xa340618d070a0a 0x20947f081c11a3a 0xab439b841f003a)) (q (w 0x1a64378069052a 0x1e9a20fc55f05d1 0x11aa25fc2b5057e 0x3042235c66d0d92) (w 0x18b62cf85a10af2 0x53a318c9ab1479 0x12fc34e89ab0b12 0x21c4182821b0686))) (q (q (w 0x164400e80690fda 0x53c2c48fc0829f 0x3e942c8806910d2 0x39747048d0680d3) (w 0x53e0e08d1d051a 0x3842034c0691011 0x17da25fce0f04c6 0xa4c72580a111da)) (q (w 0x36c43d3825d0566 0x219c0e086d50a6a 0x21a42828e150b12 0x21bc00e82950c16) (w 0x249417346338efa 0x1a6c465868f11b6 0x341a31fc10d0686 0x14cc1c9866d8de6))))) (q (q (q (q (w 0x1e9c11d850517ee 0x53c146821b043e 0x212443381c11a3a 0x18cc434858b0b12) (w 0x2b72319c01d104a 0x18cc435466f9cba 0x219c3058ece8c67 0x1b26434801d0b12)) (q (w 0x18ca2f0c5e10b3d 0x1782319c0690d92 0x178600e82b51f8e 0x21ac7e38fe71839) (w 0x19e2364c869003a 0x209443486c9029e 0x18cc43585e1003a 0x2e44ac406980d2))) (q (q (w 0x1a67cb80688bc3 0x27142ea83a11875 0x15441d086048c67 0x2dfa33ccc1d0bba) (w 0x28407c46c983b2 0x97c132828c8dcf 0x253411c8fac8deb 0x8443be89591f8e)) (q (w 0x33fc0f5806100be 0x21242e68a170de6 0xc142c1858b10d6 0x70440487ed10e2) (w 0x2a02380c869003a 0x1e9638f87118d46 0x219a431c8cb1f35 0x1c0643485890e02)))) (q (q (q (w 0x1cda432cf9510bd 0xc0c156875d1f8a 0x219434d8343068a 0x2024437870100d2) (w 0x3b3c43340698fda 0x21a4034877d0b12 0x183400e87010c16 0x27a436a40698e02)) (q (w 0x14142c1858910ce 0x1c04305801d10d2 0x6dc72f406980d2 0x21962708aea8e03) (w 0x22aa476c4b518b5 0x2162492c929144a 0x27a645b895b8b16 0x29e250dc29f0ea1))) (q (q (w 0x191c5fd4a3d87f6 0x12d44404a518d16 0x186c2fa4a61918e 0x29b2539c7050682) (w 0x16b253dc31f0646 0x199c5fd45ad87f6 0x2b762c48016956b 0x162445c4b0f8d66)) (q (w 0x1a6c4658bfa965f 0xd6c1af844696ff 0x2f9602f8e029783 0x2666058899916e1) (w 0x522608c0591561 0x12d43104c3b807e 0x331e18a875a98b7 0x353e10181fb1c31)))))) (q (q (q (q (q (w 0x3f7a6b6c05f042d 0x21f26dac6630d12 0x2ad43714e718b06 0x3a663338200956b) (w 0x3b1e2c5858310ad 0x3cfe74484c11b55 0x3dae3ec853d0fb9 0x9c258bc103162d)) (q (w 0x151429840ed81da 0x3e2e21c8f1e9f07 0x378e27984b51bc5 0x1caa7c6c4b50d85) (w 0x1cba664ca851992 0x1c92568ca8515a2 0x3e3e21f8f75014e 0x1cd47c8c58b0e85))) (q (q (w 0x6c40078f509f2b 0x177416386049ea3 0x27e425b8b149f2f 0x3e6e1c08c869f33) (w 0x2fea58bc4b7162d 0x22846b84fa39322 0xede02683b69ae3 0x22c27d2c1910519)) (q (w 0x38b43c74fab965e 0x1d9c18a88c09c5b 0x1d9c081887c9f5b 0x3b9e77382009f63) (w 0x1d6a7dec45b0d61 0x397a7e0c84b020a 0x14242f84fcd837a 0xc0c46b4fcf8a1a)))) (q (q (q (w 0x3f4e29e860691af 0x3f6642f80b10fa1 0x3f6e1b483630a55 0x3e9a7efc4b512e9) (w 0xc447ce4fa78236 0x3f8e08687c48623 0x3ca7f3c1d31cbd 0x3e92079c08d0172)) (q (w 0x33547ce4fa5832a 0x3fa62a085a099ab 0x1d9278fcf1f0c09 0x3fb63ad8feb8752) (w 0x18127f7c0b90d5d 0x17da7f8c2c70bb2 0x1aca7f9c29f08be 0x36227fac011002a))) (q (q (w 0x215a7fbc323063e 0x1e9a7fcc8550ad6 0x286c3b54ffb863e 0x1f3414f885a9437) (w 0x29b414f8ec49ffb 0x2400986d69fff 0x12d443d5001801e 0x176475c50039176)) (q (w 0x401e2ba8b94a00b 0x1d52804c5d90c05 0x80c2cd500b896e 0x42c1d5849ea01b) (w 0x403e0f98f508757 0x404642a83831155 0x1b4a809c1b31a6d 0x18bc45c50159d32))))) (q (q (q (q (w 0x1e1a80bc8bb116a 0x24ac3c750199256 0xc9c5da501b9002 0x405680a8baa976b) (w 0x407642e83eb1181 0x4c00780090f51 0x400644e9000a03f 0x216a810c2231dad)) (q (w 0xfa4811c73508d2 0x220408687fea04b 0x21de43b901ea04f 0x327a80fd02509e5) (w 0x11a44635029856a 0x29459e502b8e96 0x40be260876aa05b 0x36ae27984b51b55))) (q (q (w 0x40c646084c10ecd 0x40ce80f84b52055 0x36aa817d02f118d 0x30347974daba066) (w 0xadc0d381cf03ae 0x40ce100876c981b 0x1d0281ac2b712c9 0x1bd472f503788c2)) (q (w 0x21747fc8622a073 0x51c21d809ca077 0x34d406f409d8282 0xca41928876828f) (w 0x1fac55b884a90ef 0x40f60118a34956f 0x40fe642899111b5 0x36ac4418dc31bc5)))) (q (q (q (w 0x378e80d88829b87 0x2ade42e9023156d 0x16cc2de87bf1739 0x180c29285be8f7f) (w 0x11442fc852aa037 0x11342938e3ea083 0x38cc80d85b12082 0x14ca2d8c7bf051e)) (q (w 0x115a80dc289089a 0x180c80d82910a4e 0x16c42dd85b5173a 0x149c2d045b18f7e) (w 0x88c71e866a8f7f 0x41061e5859ea037 0x124a821cc8108a9 0x3540cb504586f2))) (q (q (w 0x37142d05047819a 0xe3c69c9042a093 0x172c7dd8908a087 0x34e4640890b1726) (w 0x34e62aa8517071e 0x3f327ddc5172085 0x14442954fcd834e 0x69c0de8e66a087)) (q (w 0x412e15b822506a2 0x3cc615b81a71e61 0x3be2826c38f08a9 0x3be600781b10012) (w 0x114c22b839d0925 0x372e6e587ee8927 0x179e5538ed90bcd 0x3fa22d8c2bb0b61)))))))))) (q (q (q (q (q (q (w 0xf2c5d04aa7844a 0x2424827c59f1db3 0x170431a5051871e 0x4c0c88e32a0a7) (w 0xac2268b10a0ab 0x2c6e05c8b1a9623 0x31c77685bd08a5 0x3dc218809ea0af)) (q (w 0x27e0638eed08a6 0x3de5148e111cbd 0x88c708ce3d06a1 0x2cf446d875ea0b3) (w 0x6f40eb852ca0b7 0x417622c86e6837b 0xc3c82fc1050279 0xd941d98fa4a0c3))) (q (q (w 0x1d14230886aa0c7 0x419e566887ca0cb 0x21a2834c3e31535 0x4444d94e559caa) (w 0x343602b8d0c9367 0xd52835c05713c1 0x4d2806c223201a 0xca44fa506d8086)) (q (w 0xa1c50981a093eb 0xf24254506f8192 0x3afe0308ebe8953 0x3e3a78bc15f1e2d) (w 0x3e146534f8f84e6 0x3b260088ec8994f 0x3cea499c36f1265 0x18bc7984f3b834e)))) (q (q (q (w 0x2f662858bd89e63 0x18b2837c0cf20dd 0xaec79741ad835a 0x12fe51484be8c5b) (w 0x254a2e8cfcf0ba1 0x1dc78b4f2f82e2 0x3b2600a8ec89e2f 0x672586c1751619)) (q (w 0x3ac44ba419d9d2e 0x1b8636586e10dca 0x64a758cf3f09e5 0x208a79fc0cf0192) (w 0x41c61ad883d190e 0x22fc4358eff15ed 0x7e47a850738e8a 0x33a60828ce8a0eb))) (q (q (w 0x344a83bc53514e9 0x3f9a688cd111cf2 0x39e66e281a7056e 0x3f9e369864905cd) (w 0x15764ed86f70ab9 0x2c926f6cded0e89 0x3e2c27a5079861e 0x2f1607f8bc49f17)) (q (w 0x2e4627d8b910921 0x38dc3f64dff9bfe 0x41f6082876ca0f7 0x3b12787c2411e1d) (w 0x35c283fc319062e 0x4152840c319062e 0x6c40a38009001e 0x28a42f68317181a))))) (q (q (q (q (w 0x18b2606c1fb0576 0x2e42316c1a703ae 0x326658584fb1932 0x167a82acbc11045) (w 0x118c3a1508394aa 0x41443c508590d2 0x6dc73350878ec6 0xadc10e8351034e)) (q (w 0x1b9422f86e0a113 0x1b8605c87ab12b2 0x422e45f85851161 0x2492846c2410329) (w 0x1fc2847c5051dea 0x215a3f6c7ed08be 0x424646488ad0b1a 0x8c2849c6671eb1))) (q (q (w 0x118c3a040038006 0x4224847423190ce 0x70437a8e66a113 0x1e2481687669ccf) (w 0x284c0a7502d8e8a 0x56c17d50958382 0x7e410882130506 0xac42cf8e971af2)) (q (w 0x425e55c89d70442 0x22c284cd0890302 0xae44eb509b8b12 0x1ccc6478778a13b) (w 0x2f4c08f8fa7107e 0x6fc1418f0f05f6 0x35e40fc82112132 0x884158859f1d2e)))) (q (q (q (w 0x2ae416e909713ae 0x47e844909d1c96 0x3ac43b0830f0fe1 0x1c344d586df0c3e) (w 0x3ac62e185f50e0e 0x426645d85891165 0x1847d589e91d62 0x1e1a758ce4b02da)) (q (w 0x1cc466a4e0d9c1a 0x2bc39d873d0e4e 0x55430e8f73014a 0x1c1c33389ab02ae) (w 0x22ba393c5f50e1e 0x1c9a39ec8b70b12 0x1cf484c8fe10b86 0x84c7588fab1c1a))) (q (q (w 0x35e42b481f90422 0xa54158859f1d2e 0x2ae408f89d70442 0x47e844909d1c96) (w 0x3a5c393cd991af1 0x70411082b10422 0x422455c811f13ae 0x8440ae8ed4823f)) (q (w 0x3a5c77481b7144e 0x42240c0834d0696 0x1b82457c11f0636 0x3974176828b1c12) (w 0x3a5c77481b70422 0xc6c1a6834b05fa 0x1b8608f9089115e 0x2132457ce930b3d)))))) (q (q (q (q (q (w 0x22ba66ac8870b1a 0xd34749c59f0406 0x47c1a586e11516 0x6dc3374eb1a112) (w 0xc941948ed59af2 0x399c1a68e971d62 0x422408f834b0dc2 0x1b865458e92823f)) (q (w 0xee41ef86f10b41 0x15e417d804300c6 0x167c0df82830c2a 0x35e40f282110426) (w 0x5d455c89d71d22 0xf7a749c2211d2e 0x38240ed80630e26 0x39742a582ed0516))) (q (q (w 0x6dc51385a10422 0x3a4c1a58ee91cce 0x76e1108e9702ea 0x1cf438384af1a8d) (w 0x14d451785f709ea 0xbb674b85a10e32 0xbb484285890461 0x15a42bc90991f56)) (q (w 0x35e450a859f0382 0x2ae44eb8e91052a 0x47c1108e9702fa 0x399c3704231a112) (w 0x8840ed82310696 0x47e844811f02f6 0xd4a0edc5891e9d 0x143c77983490562)))) (q (q (q (w 0x8c610c821d1dea 0x423a176c11f124a 0x47c1768357056e 0x8845838f6685db) (w 0x38f41aa4349a06a 0x1c661a4854b8446 0xa3208fc11f05da 0x249477a81c10b76)) (q (w 0xbb608f834f043a 0x2856435902d0ff5 0x28be448845f10e1 0x13ca486c5831219) (w 0x222c43e8d47896a 0x2436725890d1182 0x1fe43a190790ec9 0x399e7ee85831176))) (q (q (w 0x1fec3a290790ecd 0x5ec73388c110d6 0x55c46586d9121a 0xa4c050906f13f6) (w 0xae415b8ef50b76 0x39740a781dd03d6 0x7043088a130422 0x47c30982ed124a)) (q (w 0x2436194899e85db 0xd544cfce5d1aed 0x2494118c2310382 0xbb608f861305da) (w 0x1b8611086e113ad 0x22bc6bbc1d30cdd 0x16243b24e678b42 0x18466a4eb18ec6))))) (q (w 0x1b7c7ac84f31c1a 0x333c38f871d0cce 0x3ac484c8e4b1462 0x21e42c4887a99ab) (w 0x3834849871e9ecf 0x335425d8175199e 0x33567b390991d62 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1338782651207984607975840436797446),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,80273610948714),(14,117660227911766),(23,381132868086438622484051445136945460723722),(30,66498447197157976790245524),(52,117660630597718),(67,136355885326525),(68,873791246241448070),(78,465519862336850895076083253388),(79,65289927187904618030137497),(109,963870386419859607),(111,1026919683100868776),(118,604180330333784201347477020825),(121,6789226065828391362707),(123,5111783787408652625982233968566452),(126,7969844721339317092505),(138,986376289995956366),(143,9298276038912471736503),(152,981886983952629915),(153,125903880405126),(161,66498447071048940483936394),(163,6789212565475876470904),(165,716156463526002742),(167,1040438178900009136),(200,873790146729820294),(201,873792345753075846),(202,873796743799586950),(203,124804368777350),(204,21542199322),(206,1085489020795371696),(207,409863304178499615),(208,873793445264703622),(209,873797843311214726),(214,9187564032778806100141),(216,107214464712872),(218,1324114368224616454),(222,1040455771018895529),(227,1035927981128999046),(237,98967590600807),(241,1342130966025822218),(245,102266125508746),(256,157236269932573),(277,11585118260682304167978),(280,74962256293700018694971552),(281,282280554095039643588122443794),(282,11289920815357093109778),(287,14564114486),(291,132504104640691),(292,1089973376620331187),(293,1089971177462849682),(294,1089973376486105234),(295,1089973376620322962),(300,14020966716625669070901),(301,63140865398124028221031242144504447042),(332,123617129618052973334986786),(336,76171219006822038487269570),(362,1116998273120780440),(364,1116994424628682904),(374,9298276037812960108727),(388,136904298455193),(392,2535548817784198396374167327146018),(393,117570471193471488694116358),(408,7084401006900703273116),(409,1135012671898730652),(410,9187347846252058771629),(414,2398346976348290105366),(420,1085473625350701216),(437,1805998431794724930),(449,103367400792108542938767439),(450,1468229558850871302),(459,963883583378350214),(460,1035941177416278150),(461,8486466158039662133442),(465,1121523315305423046),(469,12765628834200420605963),(470,12175328513094859710474),(474,119860593524939),(475,130305953980587),(476,119860459298954),(504,33853612730416107753144386),(508,117570471175457090184601610),(511,12470404365078758055954),(512,34458075595187426402336786),(513,12470512453668838203410),(519,1094495120471548102),(522,1089990970954121427),(523,981902380739747986),(524,1089988771796639890),(525,1089990970819895442),(526,1089990970954113170),(527,63145348290970494991996903881989120026),(531,8855486620551492485288),(538,1135043461982863577),(548,977399330801049742),(565,297135835857889432578000699416),(568,118211795427475),(573,8412692696941886718105),(575,9187573055923462873301),(576,8412728726838417309849),(577,9187505488733100589209),(579,175929981149209),(582,127558852821161),(585,74961665925842512922214550),(594,133055739748507),(596,14832722075),(597,13909362977973501091862),(604,75264044999739702894657693),(607,623997044361407791257462661287),(615,396364600662286361),(616,8412710713539151020189),(617,131956429406286),(618,262473513392650549699564290058),(619,11843327642267988451354),(626,9335079443521531822237),(628,1135030266232520860),(629,9187505493132153733280),(639,13356465085861937627178),(640,4612208486566060318776),(641,1884387),(642,1982691),(667,9187505493130475733149),(668,5111736709112615321188628100038700),(669,1621357445551800360),(677,132504104575136),(678,213862125977699),(679,1117024664621465800),(680,1080992019110232232),(681,1117020816129196200),(682,9150666051479267508390),(686,1032479775976032704315389599826),(687,7708172341677700124820318760296474),(691,1013397337870123150),(695,517282369375258677201055587894100954152994),(696,1085473625619144864),(697,13429734148749316948012),(702,138554573168812),(703,131957301805228),(704,138554371711148),(711,1751961834812653646),(726,13651113095329869389874),(728,9187573050424830730423),(738,9187568539678377894089),(741,8929264583050610270409),(742,138554640228553),(743,13724918087124272185396),(744,7626493056676983223126425174900802),(745,4125806661722910743014263376384913609589063714),(746,1139547611231748280),(752,64684283546847403920375894),(753,1135043461982863572),(754,1135043461982863540),(755,9150688575523980214422),(756,1135041812513849524),(757,1135043461982617780),(772,7896026205551489368087),(790,76171514204247570341306537),(791,139104932995265),(792,15385670021749374943292),(793,76473745663680668939780273),(795,14351864145614343323654),(796,120410415939723),(797,14499438098204019736582),(798,14315123789751604543522),(799,55617339620467223978008607),(800,15089733908562725388294),(801,15089887040847405711394),(802,309521584070576447955929595929),(803,3514655),(804,3547451),(805,20871389240),(808,3186967),(810,3449113),(811,3514649),(812,3416349),(813,3514653),(814,3547421),(815,1013412731167154318),(818,28789956630),(819,3547423),(820,14499591230488700059682),(821,1121502422705299632),(822,529900906104879243145474400390),(823,102266393952422),(824,113810863341707),(825,3186983),(827,3285287),(828,626472924366146514227314466984),(829,8929061901822569136274),(830,4612122900030191558685),(831,3350827),(832,3186995),(834,2892087),(836,3449143),(838,3547447),(839,3383611),(840,3416379),(843,8043483046404751335483),(844,80273610948675),(849,3547457),(850,3187015),(851,247613398103490317664657686534),(852,1013416031648391321),(853,1571811251171459138),(854,1824012830304206914),(855,711649014735487006),(856,1837523629186318402),(857,1035908187906162790),(858,3187019),(859,2711851),(860,626467483757213892971438072002),(861,3187027),(862,15100256345),(863,13893157023),(865,34760196396652087829258262),(866,3514711),(868,1040455771153162409),(869,1089951383434608754),(870,2842945),(871,23287029786),(872,3514715),(874,127558852821175),(875,1080944184179867760),(879,3514721),(880,623996742093014343115645321372),(882,1116972981198831736),(883,972878684850651159),(885,3383659),(888,136355079839911),(889,963884133134033035),(890,103916131229862),(891,3416435),(892,3449203),(896,8929061902373466046633),(897,1013423729370775712),(900,207262304403512),(901,29058670652),(904,238052656554043),(905,76171477306276167280058568),(907,209463475404888),(908,132504104657056),(912,3383667),(915,8892357563210903412904),(916,684627416971264024),(926,16242229362),(935,11585118278274758623261),(940,569517707998561919609278292118),(951,968382784086392978),(969,819735405792378934),(971,837749804301860922),(973,864771402066083904),(974,123708816752797),(975,1441187618846343197),(977,927821796849270862),(978,209465354231867),(979,963869287847886934),(980,981864992377716826),(981,1008886590141939808),(982,64080595611984007657504902),(984,132505983885488),(986,8892326051758548132001),(987,252231819058208793),(989,1950109220213071898),(991,1085494517145403559),(993,1135006073687965820),(1014,8265105217604838694970),(1047,4464634531228745654297),(1073,157788307726395),(1074,139103321710749),(1083,8043649714780571410522),(1090,1008905284121591904),(1108,76171477310752275358351477),(1111,76171477306276163790143656),(1124,15436726385),(1125,3383583),(1126,2629919),(1127,176473696845846),(1128,113813010866315),(1129,9150621011629736509529),(1130,11437373169657520209951),(1131,157784281145373),(1132,9150666047626010296409),(1133,1288079525166702614),(1134,29058670648),(1135,19260776504),(1136,3449209),(1137,3088705),(1138,1445722008624889912),(1139,544999333566095416),(1140,118761685901447),(1141,8264979067335235330075),(1142,4612122917624927969311),(1143,23018594326),(1144,4464634536726975152184),(1145,8486484160886587252763),(1146,2892063),(1147,23689682966),(1148,3088695),(1149,4612172457769041363003),(1150,28186255416),(1151,25300574264),(1152,4612231017210124443704),(1153,15101296729),(1154,13893189703),(1155,100615380738099),(1156,127008023109834),(1157,74962256293719262832951494),(1158,106114483224733),(1159,113813078196363),(1160,16106995809),(1161,309521584070549424160954171448),(1162,13892804747),(1163,238050374803487),(1164,8855419025868775497821),(1165,113808983547975),(1166,10551947485560669921311),(1167,8855139778499468304443),(1168,13892698183),(1169,131953878376506),(1170,1966310),(1171,113811265994911),(1172,16108011627),(1173,157236270161951),(1174,8043712770668483002454),(1175,968374535870169230),(1176,11437526296992653131814),(1177,1035948325181448397),(1178,1441220604597854264),(1179,1135043461982617785),(1180,157233854013465),(1181,2629947),(1182,1445688469694595114),(1183,4611978784842518511658),(1184,1013416029701980302),(1185,8154325639884241059904),(1186,123709823656089),(1187,1139534415481282713),(1188,68311392898444387619962934),(1189,1121523864993988761),(1190,35738154688534),(1191,123708548317337),(1192,37783396492990289057349692),(1193,968361891486441614),(1194,576930535424586147048366473271),(1195,113810192195738),(1196,963850593868234838),(1197,133054732320875),(1198,819742552953045046),(1199,9298010295746184970396),(1200,2892097),(1201,1121520015226888345),(1202,1085473625417785504),(1203,3121473),(1204,75264524642054433703206972),(1205,3121499),(1206,3383643),(1207,3579082731499056414794),(1208,2842939),(1209,2580767),(1210,1134987379708313724),(1211,12765709898993713274909),(1212,9335079445720152146073),(1213,9335079445721964413122),(1214,1085494516742807722),(1215,139103322202272),(1216,3383607),(1217,36574286156372784414244886),(1218,4464634531777360658488),(1219,2629943),(1220,292764214899187734),(1221,2810167),(1222,1292563883072208918),(1223,3449175),(1224,2810143),(1225,1292581477405999126),(1226,3383639),(1227,3088727),(1228,3209985700644520189978),(1229,7896026205551691227270),(1230,96768634241163),(1231,103916332515494),(1232,139101174341792),(1233,9150548936445525671993),(1234,127005875388566),(1235,9150593984536427307062),(1236,2892119),(1237,3416445),(1238,1121530462063755417),(1239,9187573042176412975271),(1240,9150593972441799458873),(1241,932333094467510411),(1242,932347937941610635),(1243,69823878671839741628178578),(1244,113811266027679),(1245,1747451636638908482),(1246,131955221053470),(1247,87971601793163),(1248,720663362091032723),(1249,842261101920067731),(1250,1139547611231617208),(1251,436899747295928380),(1252,986407080079573139),(1253,7932924192900087103622),(1254,87421510402187),(1255,102815008735371),(1256,14430003350),(1257,19647221532257293988732950),(1258,113810125045910),(1259,132504104698040),(1260,18136064262251954405949466),(1261,3416411),(1262,27506309415048039130251290),(1263,170976138706966),(1264,127008023109774),(1265,238046348001302),(1266,1139547611231748312),(1267,9335079445721561710752),(1268,16242032754),(1269,139104395829424),(1270,842259997576028190),(1271,132506654916777),(1272,13893157003),(1273,1035945575462789254),(1274,1085473624679514269),(1275,113813211955339),(1276,10551947485560401289245),(1277,16107421726),(1278,119861331779735),(1279,127558852591799),(1280,127005875323022),(1281,76473708761179824573751496),(1282,13825720350),(1283,1134992872366907451),(1284,8486340029205837258813),(1285,8929061886975671803965),(1286,102815478431883),(1287,864793938631483456),(1288,1134992875118403645),(1289,15503745190),(1290,708174245916458614943049252976),(1291,16174653606),(1292,35737886253078),(1293,9150404801458388541468),(1294,8265123215508995563547),(1295,102816149659787),(1296,113812004274315),(1297,972895731307430035),(1298,1966183),(1299,106115154387086),(1300,16711983288),(1301,7158178974896976429215),(1302,842274297670213779),(1303,9298167937122211668057),(1304,1135030266030686301),(1305,1085494518286459078),(1306,127007485706375),(1307,16174678121),(1308,13873037007704923242552),(1309,27649384504),(1310,111830250545370408986271794),(1311,114856845238965178563526716),(1312,132503567728809),(1313,118211392684167),(1314,13893156999),(1315,968361341596418201),(1316,1695939),(1317,209461327659064),(1318,4612208486566060326968),(1319,2332704912893443004169322554933273),(1320,170979897040927),(1321,28789956634),(1322,138554371571884),(1323,13892771975),(1324,37783396497499936803749944),(1325,37783396497499936804012088),(1326,1013412731167121555),(1327,2398346977999235465242),(1328,9298276025712023183453),(1329,1693481561117065272),(1330,13872496542212319518776),(1331,13872496542762679066649),(1332,9298275992726473170974),(1333,3088755),(1334,819754099772031030),(1335,136905372541104),(1336,1116998267818156087),(1337,1020159311048953521966351392824),(1338,16175136961),(1339,113810661818503),(1340,13651153631026661179442),(1341,6973711533059362496566),(1342,4464580488031405129753),(1343,102266461053066),(1344,175930249584699),(1345,4612231017210325770269),(1346,1116976274834137143),(1347,173177443942456),(1348,1445688469694529562),(1349,76171218835662161023672476),(1350,87421510336535),(1351,13893189791),(1352,3121467),(1353,932333094467453063),(1354,74961665682618988334882871),(1355,16107962574),(1356,175929981149239),(1357,16107815009),(1358,1589837195895308344),(1359,9529810983),(1360,7084261359569871495198),(1361,1116999922856960055),(1362,118211393175753),(1363,132506654875817),(1364,2398346976349900914710),(1365,2066283061724846440470),(1366,4464359791307088150553),(1367,12684992654),(1368,11409891470),(1369,11585073225236054728730),(1370,194069641224223),(1371,41875712444610679281744410470527524886),(1372,1085473625686335657),(1373,132506990731465),(1374,67706930164301651246252182),(1375,133057014022241),(1376,64684431147823790384267350),(1377,1013416029702013078),(1378,9298248997517256466510),(1379,1693481561116835896),(1380,1040455769877454919),(1381,1396207697464320022),(1382,14020088508102268911676),(1383,111832427540413526741770338),(1384,1116998270905163831),(1385,932336942758183047),(1386,15101239507),(1387,9335115471767989592245),(1388,131954280882240),(1389,1040449725315760270),(1390,80273610948711),(1391,7084252354570109820987),(1392,1026942225639629000),(1393,986406526565638286),(1394,1080969475833340072),(1395,9150670557827942875336),(1396,8412728726839155589314),(1397,123709823377565),(1398,9187505493132019597506),(1399,1116998273120706712),(1400,1026942225236975816),(1401,5111783787408652626005325860470984),(1402,8412728729038447247554),(1403,13872496542762007986201),(1404,113643639274792352479641625),(1405,8412728728488423030978),(1406,1103514961828012178),(1407,75264487681049130479902859),(1408,1035947225669820618),(1409,132506654941360),(1410,136904298913952),(1411,106115020226720),(1412,131956025802831),(1413,9150598488137598763160),(1414,1013416029701955726),(1415,126453636219014),(1416,119310837670039),(1417,9335174030106943537182),(1418,157786428899416),(1419,3579078226246335963158),(1420,1288077324264357913),(1421,828762948898070675),(1422,2842911),(1423,21139546138),(1424,4611978784842115702810),(1425,1292566082363932698),(1426,26296350451642499535708185),(1427,1121520016703504534),(1428,20871110678),(1429,252231819058208790),(1430,1441220604597829661),(1431,16643981415),(1432,136905372786864),(1433,869298094524833945),(1434,3394610777814538117142),(1435,104576031414278396255133725),(1436,1135039612819636445),(1437,262466865186225991416331452422),(1438,1288061931101593622),(1439,3579060201952221806617),(1440,1040449725517127830),(1441,12765709902292852490266),(1442,3579082731499056414746),(1443,35063091961364546388115530),(1444,391843957598208031),(1445,12765628834750780792858),(1446,396364601467592726),(1447,3247018808625449877526),(1448,3247018808627060531226),(1449,1085494518957400233),(1450,1139516820946133145),(1451,4612172457769041363000),(1452,4612172457769041354808),(1453,9335079445720152416409),(1454,4612122915974116999197),(1455,65289927304997658451706002),(1456,13893189767),(1457,1121530462130856089),(1458,1040451375120113868),(1459,3394471157979148427290),(1460,1013416031648415897),(1461,69521204589670402503540930),(1462,23689682970),(1463,136904298954967),(1464,1288077325875011610),(1465,130307229155533),(1466,307044495029306091031446962228),(1467,824256049930616982),(1468,10588976081698453446681),(1469,950360688727310483),(1470,1121523315976634537),(1471,176477455179807),(1472,1121523315976364201),(1473,70126220951341723301773506),(1474,127008761307271),(1475,1121530463808970968),(1476,1080992019110232231),(1477,12765561280205473407007),(1478,614085967264501865862003212471),(1479,106114683740217),(1480,9150598488137263218840),(1481,1040450275608510671),(1482,136905372827879),(1483,4464634531777360658457),(1484,27917541402),(1485,414381199000330266),(1486,1121530462130938039),(1487,1085494518286508233),(1488,119860660633798),(1489,138554640236748),(1490,13892698187),(1491,4612172457219889520669),(1492,37783396492986989851140125),(1493,104576695564619044209549341),(1494,3394610777814941007898),(1495,869291496448458905),(1496,544992735422586936),(1497,8892393559566422908984),(1498,1139516820744831129),(1499,1855551770315939896),(1500,127000640020519),(1501,981886983818403975),(1502,37782879880561336984756250),(1503,414381198463459354),(1504,188022327369750),(1505,9298280541963484430557),(1506,1860071864429928530),(1507,238048629981240),(1508,8486466158039729242251),(1509,69521278372141448312742088),(1510,69521278372141448312717506),(1511,34758794281953104282992662),(1512,7600896314770914394139),(1513,873795096142897298),(1514,544983389170819097),(1515,12617969311018800898073),(1516,33853944816845430664478764),(1517,226507516026905),(1518,157788039290905),(1519,1013428124329910414),(1520,127008760471591),(1521,972895731106177177),(1522,127007485984903),(1523,8929206035155875692742),(1524,7707625169460437423101979533148226),(1525,1085494518957547718),(1526,1085494518957662409),(1527,132506990485703),(1528,1819510327235371014),(1529,4612208489316382900253),(1530,4464548965583463874585),(1531,127008761258150),(1532,436899747295649814),(1533,157236001693727),(1534,3579078226248617910301),(1535,1135043461982617789),(1536,1585335794821431325),(1537,1040450275608019079),(1538,1089975025887764626),(1539,932346290217672842),(1540,123709823656093),(1541,106115020071065),(1542,76171513983568989845381297),(1543,8929264565456209174663),(1544,113810863366283),(1545,9187505488733838868674),(1546,1121523315976560841),(1547,70126220951343373106135234),(1548,623997044361412295409798979800),(1549,9298280542513911234761),(1550,1139547610493149365),(1551,139103322202328),(1552,1121528813937426601),(1553,842273746773524627),(1554,1121529912375042229),(1555,1121523865061089449),(1556,1121523315305275561),(1557,562999985562935327),(1558,7969961822627082592394),(1559,4612122917624928018491),(1560,75264524642054433703206971),(1561,1288059732078313497),(1562,106115422945453),(1563,76171514199763214113800386),(1564,124829228345221518832894039),(1565,66497856824778177679360139),(1566,1044962122311327951),(1567,6899906541816393212058),(1568,1040451924875927757),(1569,1121515068766748853),(1570,227052842377241),(1571,120410416398475),(1572,103375185313602399407587406),(1573,8929206035155875651785),(1574,14020088512500852293692),(1575,93696068076206599713513494),(1576,1121502422705299616),(1577,36272091640008665385680948),(1578,1094493471136735379),(1579,138554640236747),(1580,9187564043225576104141),(1581,14020088509750865256508),(1582,1094493471136465043),(1583,1117015867454570701),(1584,932353985255563403),(1585,8892366571509669748870),(1586,981902930159960265),(1587,119861197529289),(1588,851282596369686674),(1589,1035926881885814886),(1590,1085497268072095913),(1591,8117409665079062012051),(1592,9187564043226314367183),(1593,66499000698578623949652111),(1594,544759813907237043329574289551),(1595,37783174906860530037088278),(1596,1040455772629557383),(1597,1089990971155439762),(1598,1040450275608486035),(1599,1040449725315375251),(1600,74962256293719262833090758),(1601,1121523315305160857),(1602,12618090910408166268950),(1603,12618090910408166268998),(1604,37783396492985339442855992),(1605,8966090515553747280019),(1606,4243161012903637934102),(1607,4243161012903637934105),(1608,544971291120312342),(1609,824246703410593939),(1610,27808651550416138681237526),(1611,27808651491857247890653210),(1612,74961702832842558533795992),(1613,8892393559566422908953),(1614,119861331747017),(1615,1139547609419415733),(1616,27808651491856697866313753),(1617,72846340947973834312057026),(1618,1121528813870399686),(1619,1121523865262686420),(1620,1121523865061171369),(1621,1135041812513890484),(1622,76171514204269013099806900),(1623,13624508557),(1624,12765561280206010277917),(1625,116009685147786),(1626,113261912268854),(1627,123159128227894),(1628,972895730904776839),(1629,131956429209654),(1630,13825916982),(1631,6715331001493094449206),(1632,1013428126947156118),(1633,113261912399926),(1634,563003285641371677),(1635,7600761188634916823101),(1636,1116992773347090489),(1637,175926223003677),(1638,9297978754048064987190),(1639,14020088505352482938909),(1640,13893189771),(1641,35738154688538),(1642,188591443095243506729284954024577811268122694394937403),(1643,562985691508981786),(1644,8412728729037172129949),(1645,8412728726288393060509),(1646,1049465169229701254),(1647,127005405561001),(1648,13651153631026661310546),(1649,131956429013022),(1650,132506721771663),(1651,12214657078),(1652,3579078226249758760989),(1653,571996609764109550677930729494),(1654,8892204447968384860294),(1655,1085471426595913897),(1656,114852565094406981989965883),(1657,132502762373262),(1658,986375739837407374),(1659,113813011087499),(1660,981904030141407378),(1661,1035927981263011974),(1662,14020088509751536091179),(1663,102265722617994),(1664,58639691477378641496760458),(1665,139099765039242),(1666,16175169709),(1667,873796744135131270),(1668,8486340043503045820550),(1669,986402131136471195),(1670,113810125013131),(1671,102265722724494),(1672,4665494015684523987948788457373846),(1673,8486470663288824971398),(1674,69521315270132641979064454),(1675,131956429406321),(1676,131956429406304),(1677,136905372786881),(1678,127005942538390),(1679,873778601589293190),(1680,13893132447),(1681,118211392823431),(1682,8892339547162119733400),(1683,64987400589598832328958091),(1684,118211393011851),(1685,564565645499289533462283927691),(1686,127007485845639),(1687,968376734960574611),(1688,1040455773166624934),(1689,111829918476942290041921591),(1690,15369437304),(1691,11437499272096421175334),(1692,5030636817228700979763500968902807),(1693,1085473625619234989),(1694,1044962121573064870),(1695,128107534688406),(1696,127008760782983),(1697,13872514559911175979064),(1698,13651396827605965365330),(1699,1585335794821455960),(1700,554662125111151953275046297750),(1701,824246153117778006),(1702,963870386017198219),(1703,1121528813870096557),(1704,1135039611141693582),(1705,1121528813870399654),(1706,121510666264714),(1707,1049465171377447046),(1708,1035947225669755014),(1709,720663362090942603),(1710,102815478538382),(1711,136905372827849),(1712,131955221282874),(1713,12617969311018801094687),(1714,8264843975289668640829),(1715,8855274911783164182555),(1716,4908912642396202648349303235002568),(1717,131956429291584),(1718,113810863341703),(1719,96719895442927891903873054),(1720,1089970077414260850),(1721,1026926829993599118),(1722,68915929924028158407221394),(1723,1049440979571277993),(1724,1026919682899542184),(1725,837768498281513018),(1726,87971601760391),(1727,87971601784967),(1728,986376289995923603),(1729,34760196392146838867107869),(1730,123159128260666),(1731,56826413423925238221193362),(1732,810742502202261534),(1733,37783101309053012338475037),(1734,864790096045736000),(1735,7084391996402309595200),(1736,73449327915563028776607808),(1737,103916399624358),(1738,842260551761551502),(1739,873797844183695503),(1740,132502963724459),(1741,8892204436974610931858),(1742,123159128309824),(1743,123709823377561),(1744,1116998273120755879),(1745,8523413693231168536710),(1746,824250002012627091),(1747,12416532649),(1748,995415378779332754),(1749,106394770402106484475043931),(1750,133054732320865),(1751,136355548954703),(1752,16980517037),(1753,87421510402183),(1754,1292624905967648790),(1755,1135026963334570077),(1756,100616723611783),(1757,1013397337601654926),(1758,1080944184179867727),(1759,37782916841612276182507549),(1760,9150287705671201398812),(1761,106394770402113085169139809),(1762,9150634525731381903510),(1763,37783396492987538466111544),(1764,9150648038178524889256),(1765,8265123232005697019962),(1766,968361891486474387),(1767,118208171556999),(1768,133055941034098),(1769,15033253967),(1770,37783396492990289057349688),(1771,138553499172988),(1772,7932924197847889428614),(1773,118209782366343),(1774,75264155684704447117074579),(1775,842273747109200022),(1776,8929061901821495361671),(1777,10552672637127211860092),(1778,927825093706129432),(1779,136353267253345),(1780,136355548954721),(1781,56826413423925238221193367),(1782,131955221004312),(1783,6899802946929194852494),(1784,1008886590141939825),(1785,103916399698089),(1786,121507578749066),(1787,752189109372567687),(1788,15369617521),(1789,1135028616763613340),(1790,13825294433),(1791,623996741502664501104538255512),(1792,1121502421899878560),(1793,127005405331591),(1794,127008761053319),(1795,1044962120163614886),(1796,11812397191),(1797,1085466478122352670),(1798,100616522416158),(1799,9187577558973266985127),(1800,1085473625417842861),(1801,828762948696940715),(1802,12483764393),(1803,1139516821147680944),(1804,1121528814205984944),(1805,113260301656094),(1806,136905372336297),(1807,16175136937),(1808,15436333086),(1809,1878051626175143962),(1810,1445706061947576346),(1811,1117024664621359272),(1812,131957033476281),(1813,9335174027362191507637),(1814,9298140884736309698590),(1815,136904701657257),(1816,569519219266552934985998286982),(1817,1121502422369714342),(1818,34760011924705551143452694),(1819,9150422813659485626426),(1820,9150404799260976144438),(1821,118761685573767),(1822,132503836164269),(1823,1121523865061171383),(1824,1008923974476701785),(1825,1117015863091470423),(1826,1121502422637977753),(1827,13892837451),(1828,8080547694432385982598),(1829,1117015867252736089),(1830,136354475917432),(1831,1103483076057931942),(1832,6752183951195412414550),(1833,70428415467721786926940354),(1834,1008923974476578905),(1835,8929233021562488823895),(1836,139101174431917),(1837,8892357568158974214312),(1838,11812520075),(1839,8929061902373466046630),(1840,13892673611),(1841,76171218817647762245812380),(1842,8892199937224012447774),(1843,76171477306276164461265068),(1844,15637749902),(1845,64986920857142280856879238),(1846,8597218683924583137414),(1847,981898531710288010),(1848,131956025942106),(1849,1121514518809747640),(1850,1121522216330772632),(1851,6161928673233353097294),(1852,5030636815113043852398060555919510),(1853,123709756276893),(1854,8412728725738905682080),(1855,8458230325794783856397525666996250),(1856,1008925627905581208),(1857,128106460790951),(1858,1139516820879220912),(1859,76472970675218252064719016),(1860,113260167438364),(1861,130304611582118),(1862,11437733493362508881970),(1863,86869069742110),(1864,869298094457921712),(1865,614091105568084529021766262945),(1866,601696894284350885131875041344),(1867,16175112368),(1868,238050374574109),(1869,69521204589668203077222534),(1870,132503634837670),(1871,101167351849095),(1872,824246703410618515),(1873,9187577558970179969191),(1874,1094475325906346131),(1875,569518312424582741825109966982),(1876,569518312424582719834877411462),(1877,9187577558970179969174),(1878,873795095136190603),(1879,127005874790471),(1880,15436316700),(1881,37783396492990288788676637),(1882,824246703410593945),(1883,9334890271995076182182),(1884,1121530463808970936),(1885,7158160946752423837834),(1886,1121523863249158325),(1887,113809252540446),(1888,114852565094406981989916701),(1889,564559297457987292908827525254),(1890,1116991675178483832),(1891,16107815019),(1892,107214665932886),(1893,9298122849998177460310),(1894,9298249001915302977622),(1895,8929264580849573486751),(1896,138554640236685),(1897,9298276038363789951189),(1898,8412553067759641428140),(1899,139104395591853),(1900,1067472972347433158),(1901,8043492070650799120522),(1902,6715326496793754263686),(1903,101167352135849),(1904,132504104665149),(1905,37783211917454912755327005),(1906,130305819631788),(1907,3948017612972643049501),(1908,8412584596256037666984),(1909,9187564022332975931565),(1910,968375087236792473),(1911,68917073748281861346967709),(1912,133054732320881),(1913,124806650757288),(1914,9150666051479267631272),(1915,8412557571359201657000),(1916,1026919682631073959),(1917,8412526040113757872262),(1918,1135041812513841332),(1919,9298249016208954138736),(1920,9150566931049000927325),(1921,68915893012529461037760679),(1922,75264044999739154816950475),(1923,9150404784419448447030),(1924,136902151209129),(1925,9150548930945954291766),(1926,6936818042713054355603),(1927,7121285486198928941203),(1928,896317493198766215),(1929,68915671629080378624761991),(1930,65591568229887283272237190),(1931,85222285762590),(1932,990910675881295902),(1933,103367622207080622914215958),(1934,75263934283211826116313222),(1935,623997043402050974995499638963),(1936,132504909906093),(1937,6899906541816393212043),(1938,6936818046012461760659),(1939,132506721804455),(1940,968375087236792467),(1941,127005942538418),(1942,69823878640316744065187990),(1943,968380033428299918),(1944,9187568552321285021865),(1945,1121515067424563317),(1946,127006546411689),(1947,8080547705428643233947),(1948,9298280542513306992820),(1949,9298280542513239957673),(1950,1013416031379914905),(1951,7158160953350030549130),(1952,9187577554575019221164),(1953,1040449723772100767),(1954,11437499272096421175318),(1955,1121521114201645228),(1956,123709554942109),(1957,1117020814585495711),(1958,810742502202212376),(1959,98967590600810),(1960,1026919682631098536),(1961,927840490828922958),(1962,828762948898177171),(1963,981870484633411611),(1964,1288149350664855583),(1965,15436562490),(1966,837766299258249351),(1967,8265123242997524987979),(1968,1974501),(1969,1085466477786890379),(1970,32342160285471893740576790),(1971,15436824666),(1972,8486322025806873845894),(1973,9187527987483609186358),(1974,963853886832238615),(1975,711654509138894875),(1976,6862891406993494630427),(1977,7896044219949998620695),(1978,963870386016215063),(1979,11437373169657520111647),(1980,10551803352778528759833),(1981,1135043461982658745),(1982,391848905400434713),(1983,1441187618913443865),(1984,1324114368224616471),(1985,1121523314097201318),(1986,16711983320),(1987,11807051219840440688696),(1988,123708548309145),(1989,76171366553746431651799219),(1990,37783175050993312446734358),(1991,711652309847171095),(1992,10201194520),(1993,1013416029702013070),(1994,13825671192),(1995,1139547609419391129),(1996,29319808829440772280672285),(1997,12618469225971206258775),(1998,15053106169082507141186),(1999,6863017558368784269427),(2000,9150666051479267491982),(2001,188572083085343),(2002,7158165463545855164550),(2003,7896048723000072126550),(2004,157240296464410),(2005,16644882552),(2006,9298239962829606625341),(2007,1288147151776038938),(2008,8855419025868774957083),(2009,1751956332824813574),(2010,113811266027659),(2011,8523413693231168536719),(2012,1049465169229701263),(2013,74962256293718162583183510),(2014,123314123386405015691821122),(2015,1121530462734844057),(2016,8043708243427744768027),(2017,1121529912375124149),(2018,139103321694361),(2019,1085485170021507158),(2020,11812552743),(2021,173181470515259),(2022,8929264565456276480169),(2023,206716307021912),(2024,173179188764703),(2025,1121528813870317752),(2026,113813010915495),(2027,113810124005399),(2028,8043744286519219970071),(2029,15571148995),(2030,14362222678),(2031,76167713706561583562072155),(2032,15436791894),(2033,6863008500583537827867),(2034,12765583798204147130397),(2035,1562782060006227994),(2036,132506654736553),(2037,702611574951075868),(2038,927827291252809756),(2039,55314186107630342338822174),(2040,1121529912375025817),(2041,113643491624268673533354039),(2042,126456924520550),(2043,6973711525362110013470),(2044,1080977168656080974),(2045,64684505060910222651138134),(2046,9150512902143969075257),(2047,74960116241692341310070841),(2048,1080962878159519856),(2049,1135026959979126877),(2050,9187573055923462537397),(2051,1139547611097522381),(2052,1121529913448792245),(2053,7084252339178893434944),(2054,1085495066498539680),(2055,1026919682966642856),(2056,846820507706404479814253346903),(2057,11437733490063571353655),(2058,4612167953620597465117),(2059,869262905857409130),(2060,1288116361960841275),(2061,1121528811319910573),(2062,138554572914812),(2063,12987624833859011223644),(2064,139104395731117),(2065,9150512885652569923662),(2066,1117005967486885977),(2067,9150566947541339070491),(2068,1139547609419407541),(2069,9298275989428407902297),(2071,9298275991627162722397),(2072,9298239962829606887517),(2073,10552672603038190100511),(2075,8486186877131357364311),(2076,8929075414271926919334),(2077,114857251103380087652335676),(2078,127007485780103),(2079,34759975017706603835285526),(2080,132504910127280),(2081,127008962789574),(2082,9150593986187239162008),(2083,1022435325195247754),(2084,74962293182696660443398294),(2085,8929309626192165789865),(2086,1040450275608486038),(2087,8892312542059848843440),(2088,8892371094903123992752),(2089,1139540462862303349),(2090,188030850195478),(2091,8966090515552203628697),(2092,132504104665261),(2093,10552519480646496935958),(2094,828746454008537111),(2095,10478165015064549482525),(2096,10478313634404088897565),(2097,66196326490279354777616518),(2098,8855401009271242760281),(2099,940906973449409311594649436220),(2100,131954684051553),(2101,1040449725315408011),(2102,8043618171440365453455),(2104,12618662935181008764995),(2105,7626810007715158032282968411471928),(2106,1067478468093370536),(2107,16174817385),(2109,9150548933144977547322),(2110,9297861642867312123931),(2111,9150454359204419666040),(2112,8929093430319905046642),(2113,1135039610940162220),(2114,963853891262038105),(2115,8486484144393913065499),(2116,1117025764602552503),(2117,136355549855864),(2118,7158178974346951868550),(2120,16108011726),(2122,127005942538416),(2123,72844901921773406228062367),(2124,16913318012),(2125,136354877866091),(2126,1085473625686335641)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577747,get4 s2577747 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577747 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b6451c8d47111d 0x24ac33188cb11c2 0x5b40bd8e0d1c96 0xa547ad8f6719aa) (w 0x80c84c835513ae 0x15a40fc8e8b0426 0x8843088e671a0a 0x28e608f82ed0c26)) (q (w 0x184c11081c11d39 0x28e608f82ed1472 0x275c37083291ccd 0x425266ac6130442) (w 0x28e415c8cd50442 0x2e3208fc11f05da 0x3942176c36306e2 0x288402f8211050e))) (q (q (w 0x28e60bd84fa86e3 0x1c025c6cdc10ec1 0x8641a84701834e 0x74c69c4dc18652) (w 0x34e661e8d311f76 0xb9a706c2b71f99 0x40b61878fbb8202 0x53c2dd821d0aa9)) (q (w 0x40d60e08a13051a 0x53a6decdbd0f45 0x411a837c2b7043a 0xa4c118834f1cba) (w 0x42242dd8613206a 0x704509906f1dea 0xa4a118c925023e 0x12ec76050359c76)))) (q (q (q (w 0x131c26482a09d83 0x3ba484b85708543 0x28ac15882b71af2 0x131e1108e971d92) (w 0xae484e82ef051d 0x162c42942b9818e 0x131c15c81808993 0xae6118811f087e)) (q (w 0xd2c77482ef1dbd 0x18c08d82fa9457 0x3c3c0df828306e2 0xae483a82110426) (w 0x275c7498e910b3e 0x88474b8a2b1572 0x47c21f8231098e 0xa0c2b883488507))) (q (q (w 0x39e42d042838462 0x1b8415cce8b050e 0x47c11882210b3e 0xae46e043498506) (w 0xae61108e671a0a 0xd221b8c2b70e01 0x8c408f82830572 0x3a2c14390488507)) (q (w 0x335473382b71a0a 0x88408f82830c26 0xac4393411f8462 0x844509906f029e) (w 0x88474b811f0382 0x8c6307811f8462 0x13e2141c4d909e9 0x77417242b789c2))))) (q (q (q (q (w 0x3b1422f88848573 0x117c44543498f4e 0x1ffa263c8bf10d6 0x8741ab44d98fda) (w 0x1c9e25b88808dc3 0x1dfa515c60d10e5 0x35e255ccf6f1eae 0x3a5c742860b06e2)) (q (w 0x8c449282211b62 0xdc477a4231823e 0x8c4305860f0a0a 0x3b5c6bc4371823e) (w 0x412c28882211d0a 0x8c41b8860b14ea 0x904794411f823e 0xdc60f28f508463))) (q (q (w 0xbb61b6836705d9 0x41a266acd971ab5 0x6dc72e4d5b8702 0x39e61228f289ccf) (w 0x39424e4c0cd1391 0x1c5c62d4e93818e 0x20433d4717896a 0x162445a4ec98526)) (q (w 0x12dc3614ed7915a 0x3c3e6908d1e9dbf 0x3fba2f0c0c70bc1 0x114c0344fef817e) (w 0x272a823c45908be 0x1ca2824c1231a96 0x1ca22f0c0770bc2 0x24844ee4e939d26)))) (q (q (q (w 0x412e1f083a513bb 0xb6a5d8c5951761 0x3e9404481a301c6 0x41a621f82ed1d26) (w 0x3442805d00b1015 0x59c03f8ea100c2 0x1a46a590692092 0xdfc62a8c4a9a23)) (q (w 0x11c6238801508f6 0x34aa625c0590c71 0x101e2298455080e 0x24ba5d2cba51669) (w 0x3244ea4d2b80aa 0x99c07782da9a97 0x31541498083036e 0x33412284131cf2))) (q (q (w 0x16fc3058f7a81df 0x48409286e49ef7 0x26fc05f8186a0df 0x41e608f84ef139e) (w 0x3d8a75ac16b1d69 0x287c7918ab10436 0x249483c81e900aa 0x10ac74d4f639c42)) (q (w 0x205274dc41b06ea 0x16ba83cc8130b12 0x1ac4320818d031e 0xfec64280af0156) (w 0x63e30788c4831b 0x422642a858910a5 0xe041d283db19ee 0x26544b68c870932)))))) (q (q (q (q (q (w 0x423e1fd84f30db2 0x423c25a860f2131 0x184c39e8fe108be 0x398424e50939ece) (w 0x2841f9896d1a26 0x13cc58b8b450db2 0x22ea58bc103096e 0x39862c4860f1506)) (q (w 0x106c218818301e9 0x398446980c708a6 0x3ac458b845920f2 0x34277811f0e7a) (w 0x2c5e8498f63029a 0x3a468c04d11a1 0x21545108c110436 0x7a42c4858d1132))) (q (q (w 0x304410d8c6a9cc3 0x22ac2c588531442 0x24940f48f231cc2 0x2c5e7b38613162e) (w 0x321c2d4851f1155 0x1b6c4ca87210aba 0x170c1fd84f30db2 0x3f8484c873d096a)) (q (w 0x398622f8fe08a3f 0x3c8e307851f8a3e 0x426439e84b51ba9 0x3d8e41a8be89bab) (w 0x12d42e1855d112e 0x1a744d590990e7a 0x114c1f99079068a 0x16446ea845908ca)))) (q (q (q (w 0x183c1188295019a 0x13bc08f8f2320d2 0x3d9c3098b17124a 0xe0c0c6877a962f) (w 0x3a6e74d8d12831b 0x3c8e3c38eb50e85 0x16243c28eb50e81 0x199c46d84871e46)) (q (w 0x117c64286c70d46 0x16459d89dc9d6b 0x215405780ab021a 0x16242c687b30f0e) (w 0x16482549dd8066 0x1e142c5810d10a6 0x2844e689dd1156 0x12dc2598eb11d6a))) (q (q (w 0x41e439e908f07f6 0x2776034845f1eb6 0x236a59dc2ab0689 0x1e1c3a18eb597ba) (w 0x1e1475a87409e47 0x2840638f230b12 0x138c0a44eb5a0f2 0x3ac484c832f0132)) (q (w 0xdfc5fe8c2f001e 0x84c02083b10436 0x16400888d107c2 0x319c2c488990083) (w 0x138c44a804089c7 0x3a6c33d8c67036e 0x2774695800d1d6a 0x41e458b8f5b124a))))) (q (q (q (q (w 0xacc0074041823e 0x84c10d80f909c7 0x10c40db88d11d6b 0x164823867b0836) (w 0x1d0c42a80c71e47 0x342c4858d1132 0x214a847c46908b2 0x234c2c580c71e46)) (q (w 0x116484788951156 0x13bc08f89dd0082 0x1064928b17001a 0x41e24eeca0306fd) (w 0x117c501d099185e 0x424e2c487429e47 0x16420348d391a6 0x162c44a8853080f))) (q (q (w 0x215284bc0110b12 0x22ac44c858d080e 0x13bc46980c7212e 0x280c23484590022) (w 0x47c7ad8f2300d2 0x1060208b170c16 0x399a203cc2f100d 0xeac3bd4a03843e)) (q (w 0xfec1c19011031a 0xe0e1828716831b 0x352c05a8487100d 0x1c5e0328273029a) (w 0xdcc1bd83cb15cd 0x632733cba107be 0x7c7e7858d0e2e 0x2d20c6cc85190e)))) (q (q (q (w 0x204c31b84870756 0x399c808818d0f5e 0xe0400f89bb0ca2 0x9cc1fd8c85190e) (w 0x263c34d80651f9e 0x232c4ed86f711c2 0x12cc49586610cc6 0x7e0868b450962)) (q (w 0x20d442a8d4b0f0e 0x117c49285890b1a 0xfec0208b0f1eb6 0x2d658b811f00d2) (w 0x214c6a5801f0f09 0x2d441888ab0b16 0x3d6c39e8b0f07f6 0x1a422f89250082))) (q (q (w 0x201a00fcb17023e 0x2d642e8ac50706 0x17d428c8295159d 0x1c84470818d8be2) (w 0x13cc1c1c6d90dba 0x1ff440084b50b86 0x170c6f144878fee 0x163405a8d4b0706)) (q (w 0x13cc3718667019a 0x204c67888b28707 0x13cc36d89ab0706 0x17da1c1c0cd090e) (w 0x171c29c86430556 0xaac18083428557 0x21143e088a70d62 0x1bdc470869b031a))))))) (q (q (q (q (q (q (w 0x378c33086631196 0x20742c680b51a96 0x12c425984b51166 0x33408f84870706) (w 0x206461788c4816b 0x33408f8487016a 0x6361bc89dc816b 0x11c43a18bdd1255)) (q (w 0x352c6338787031a 0x16242c6889910aa 0x47c83c84ef05da 0x31ac70a87008557) (w 0x114c21b80830472 0x319c0c6837f0812 0x2254455858b10a6 0x2d46d88f5b0556))) (q (q (w 0x3341768925162e 0x47c277804120d2 0x170c28040b5803e 0x47c84c9079096a) (w 0x26ac51f418d852a 0xd046b8869d0436 0x1d1c25a83050566 0x47c0c68819118a)) (q (w 0x63614a8469124a 0x234c15981db18d5 0x1bc47ad818d1b62 0x2047648f29036e) (w 0x1164234904708aa 0x7c83480cd016a 0x10458b84ef023e 0x3c8c034401f924a)))) (q (q (q (w 0x7c3058b171eb6 0x3bc83440b5823e 0x47c020801f016a 0x97c31a401f89de) (w 0x842020c24d04c6 0x3d9a05ac21f036e 0x254484c401f803e 0x185400f40ef8e7a)) (q (w 0x76e0408b7a831b 0x16242c68cd110a9 0x162c6688852849b 0x76c7d2824d1156) (w 0x5220edc4ad06ce 0x81668282050406 0x418c0468b1b1e9e 0x16242c6874310aa))) (q (q (w 0x2c6c10280128557 0x162c4299063011a 0xaac44a88ab0e82 0xab4758870103b6) (w 0x322425784c1052a 0x3d6c39e830501de 0x249400f818d20f2 0x3bb2102d099023e)) (q (w 0x1a6c15987211a8a 0x86c1bb8a81001e 0x1341d982130732 0x138a155ca03008e) (w 0x168425181db0436 0xfcc155824d112a 0x31c8238dc508aa 0x3d6c39e909911a6))))) (q (q (q (q (w 0x1a44e490691406 0x81422c845f08d2 0x2494277811f20f2 0x7c306818d003e) (w 0x76e26488aa831b 0x7e00f86110319 0x426483c83151d61 0x47c08d8db701de)) (q (w 0x147c7b340ef803e 0xa546ea8f66831b 0x3bc0c690690462 0x1cba077c4ef023e) (w 0x40ac3a38b8d1506 0x398422980c70e72 0x7c277811f0236 0x816077846908b2))) (q (q (w 0x8140c685e108a5 0x11a422f8459003e 0x2a0c758418d81de 0x41e47b3873d2132) (w 0x1fc20e8e930236 0x3bc22f8469031a 0x3be30b801f023e 0x636095812d161d)) (q (w 0x426483c8cc51d61 0x281c5f94205823a 0x3d6c83c8eb10b86 0x2c3c08c873d2132) (w 0x27a102c18d040a 0x13045268183052a 0x3ac446985c3060a 0x1cf484c8f5b20f2)))) (q (q (q (w 0x11a42778127023a 0x116408f845f00d2 0x117c03489c9161e 0x3bc0c6820508b2) (w 0x256204fc01f023e 0xa5414540efa0d2 0x636307809e823b 0x3d9c7ad8bfd1d61)) (q (w 0x8160c6811f20f2 0x7c1028111161d 0x16242c68854840b 0x8c648a81db83b6) (w 0x63400f8205026e 0x10c475a8186840b 0x106c0db816706fa 0x19ec02180490222))) (q (q (w 0x13bc06980ef208e 0x3be22f806908b2 0x225463580971d69 0x31c6d88a03211e) (w 0x4dc021804911a6 0x11a403480ef0262 0x47c102845908be 0x27c00f892509de)) (q (w 0x352468840ef831a 0x1f4006843f1e52 0x816087807f00ee 0x1cf47ad8d831d61) (w 0x43c10280691ece 0x1dc03f904709de 0x47c0c6801f01de 0x1a8c08e8344840b)))))) (q (q (q (q (q (w 0x11042d086c70416 0x412c73383811aae 0x1cf483c81db07f6 0x411c07f80691ece) (w 0x1dc08f818d00fe 0x249400f80ef00fa 0x11c40c2803c823b 0x144c2ba86290c56)) (q (w 0x36c479482951766 0x4c408e8d1320f2 0x1c403f9047040a 0x47c077807d00ee) (w 0x27c00f892509de 0x49c82440ef831a 0x1834077411d887e 0x8c4587409f813e))) (q (q (w 0x1454769893681df 0x1dc03f85bf051e 0x249430580ef00fa 0x7e281809f003e) (w 0x12b204fcf7b1e51 0x7c7d540ef875e 0xd0448382e68263 0x33fa0c6c6a10d2a)) (q (w 0x184430a867b0046 0x8160df8007000a 0x33fa118c3af15d9 0xaae0df824d80be) (w 0x85410b81d506e1 0xdc6282853285db 0x2e221bec0611e1d 0x5ec71f8e331bf6)))) (q (q (q (w 0x35cc4ce800e8707 0xd9c1b184508813 0xa4c05f82da8863 0x2240c881951f4a) (w 0x15c31c44378346 0x11b423989dc88e3 0x1c4c2888c5688db 0x11b623a846c890f)) (q (w 0x3452251c0c702fd 0x12ec66744c9819a 0x138e425875b0fd6 0x8c2280d0431901) (w 0x65c698423186ca 0x14661c78c7d185a 0xa4a271cff909c5 0x114c22a85bd0a4e))) (q (q (w 0xa8626582a08a3f 0x2aca29cc6c91f99 0x8bc55645c781fe 0xf2c105859e8bc3) (w 0x242469889e116ca 0x18267c786088ca3 0x2d921d1c3890745 0x1f72389c9090792)) (q (w 0x118c39a47179986 0x214e0658c5c8f83 0xee2254c4a907c1 0x2f454948b3800a) (w 0x644044855491a7 0x254618a8dc6920f 0x2b324acc4631765 0x1704526499d862a))))) (q (q (q (q (w 0x27263038601052a 0x6bc0d482d11451 0x6be29e8c168353 0x20024eecf61186d) (w 0x1d4c3fc87fb133a 0x28fe0e78e1c933b 0x16fa549c17309ed 0x13da21cc42d0872)) (q (w 0x49436b4aad82ea 0x7a467d4acf8242 0x2c3406e8940962f 0xd5416c895e9283) (w 0x20ec1bf495f86ae 0x3a0c10b4b7b913a 0x2fce1398b39171b 0x126c61bce7110f5))) (q (q (w 0x2fcc1a2869b12da 0x2e325f9c4af15a2 0x11543058b390a3e 0x2e345008716971b) (w 0xdec1f9845517e6 0x182c229842d09da 0x2e362c5880686f7 0xdee1bd8bf3902a)) (q (w 0x180428f8e8315fd 0x1241cc837b170e 0x104c2d98135000a 0x5646fd845308aa) (w 0x5bc0b9817502b6 0x3fc309860b09f6 0xdee187876a82b3 0x220a568cad10f8d)))) (q (q (q (w 0x317645d885d1696 0x57406580d11a3d 0x32062c5801698cf 0x104c0138cc38f46) (w 0x319c229845502d2 0x2a22633c15909f6 0xf24027834503ba 0x297a544ca0707a2)) (q (w 0x148c21c8a5f8452 0x2a24276842d08a2 0x2ce46fd8e690aa6 0x2a263058a071ec2) (w 0x1fac668c58b0ff1 0x2a263098a8919e3 0xae2682d07d1105 0xae6138804f0452))) (q (q (w 0x13b404d83d10792 0x14c15c409b801a 0x26c1bc843b076a 0x14e734821b001e) (w 0x167a04dc3c90769 0x26ac311856900a6 0x170434d869d0d1e 0x281c6828a4d0682)) (q (w 0x33c47b08b39095e 0x182c1998cc91512 0x22d2029c2d50c26 0x40ec15ccec70b0e) (w 0x281c1a0869d1356 0x362c3fd4333895e 0x1fbc3fc88010ea6 0x33240298333076b)))))))) (q (q (q (q (q (q (q (w 0x182c069815d17e6 0x27340ba81730c26 0xcce5e181da80a7 0x319c0298f850c16) (w 0x7f411343d182b2 0x13e02782131562 0x21ea21dca8705d1 0x4147f54a87a0ce)) (q (w 0x25b44d58a870932 0xfcc1a0869b0d3a 0x149c7e08d0508a2 0x71c2ec86010876) (w 0x79c4d781d105a2 0x1457f804f03ba 0x37b2027c3b5140e 0xf4438b804f053a))) (q (q (w 0x182c04d8613095e 0x319c029817502e6 0x1eec369404f82b2 0x2074082830f1696) (w 0x202c3aa8815100e 0x182c257804f0fca 0x319c02a81750c26 0xe6428f8600809f)) (q (w 0x34c22984550b66 0x140ac8053009e 0x13ec3058dfb18ce 0x317424d8a86809f) (w 0x13a029c9ab13b6 0x3a0c616404f9e92 0x14cc5b98ae68137 0x114421685b909da)))) (q (q (q (w 0x5667b0860b1bf6 0x2dcc5738c031985 0x114c209842d09da 0x7467b0860b1bf6) (w 0x744015806319fd 0x26c309804f02b2 0xccc3058f611672 0x1d9a0acc60b1ec2)) (q (w 0x26ac73f84e30b0e 0x26f482d8f570cc2 0x21c49b85eb203a 0x28468385bf0872) (w 0xe64209852908a6 0x33fc6168e3b0322 0x13c3058dfb095e 0x1152043c1590c26))) (q (q (w 0x18c0e8c0270046 0x184c6b08087076b 0x33fa043c159009e 0xf4650389c90136) (w 0x138e45d858b10b9 0x15ac6df43d187a2 0x2054403881d0a3f 0x14a640b87551016)) (q (w 0x1d6c3af8b4b0ec9 0x1a444ed82e9061e 0x17ae7ab905b0cc2 0x1e1c3a6851f0f11) (w 0x17aa28fc77f0ef6 0x114c10980a103ba 0x6443038413069e 0x184c67f8e3b0136))))) (q (q (q (q (w 0xf44294901d0a3e 0x3d6204dc6130c16 0x1c5e28f83d190c6 0x21c6b083b50135) (w 0x184c02784af02b2 0x26e1e88a04810f 0x2dcc0acc2210b3d 0x5f45af842d09da)) (q (w 0x26c27143b5801a 0x33c430583b517e6 0x26e0438613009e 0x276c029849b0d2d) (w 0x14c3308f5880a7 0x182c0be8b5f07e6 0x14e28f8f57001a 0x12bc02987170a51))) (q (q (w 0x3584305901d0c16 0x13c30980870136 0x16f4378829280a7 0x1ea2043c45308aa) (w 0x1abc00b87a31eca 0x40d204dc0a101aa 0x26c2298e510b7a 0x5fa04dcc55087e)) (q (w 0x774501855312fa 0x2840638a050bd6 0x128a1dac09b010e 0xe642d98455173a) (w 0x3d840028bc316d6 0x3d9444143d18c16 0x2843c788bb10ba 0x2ce41e88087076a)))) (q (q (q (w 0x26c3058dfb1ec2 0xed6257804f00a6 0x16c45ce85b50705 0x182c38b8529023e) (w 0x1b4c33390328707 0x1e3c4418d0518ba 0x13c25783b50706 0x21a1c1c0530c16)) (q (w 0xed630987731f52 0x1e5c2de80d52069 0xed45e183d116d6 0x1fd462a860b1672) (w 0x3ccc08f43b58c26 0x26742b587e50c3a 0x199c38a83b50ff6 0x40c59b86d312da))) (q (q (w 0x1fac3fc88010ea6 0x14c1c187730fde 0x37ec0278613095e 0x3b1c42a40538c16) (w 0x14e02984fa8707 0x3d8466c85cd03b5 0xf46029860b076b 0x201c39a829d16b1)) (q (w 0x12bc15c87cd1ff2 0xf44029817b02f2 0x13b6086849a8947 0xf4480e84a309f5) (w 0x162c3f543d18c16 0x147e14e8a188947 0x1f9439685298146 0x1f1427d817b02f2)))))) (q (q (q (q (q (w 0x13c30983d10ee6 0x2c7427643d180a6 0x37e45bd456b91b6 0xab45ac45b199b6) (w 0x3fe442d88070e6a 0x22d4182856e8bd7 0x1ecc44b88151172 0xd7c1d489ab0d36)) (q (w 0x15ac59a86611196 0x1b3c276456f91b6 0x15bc050845307e6 0x15be2f58b09021a) (w 0xc145ac82950c7d 0x17ae7fc884b100e 0x232c1d4869b1f0d 0x28414a88db166a))) (q (q (w 0x34fa34bc4531ce6 0x16cc2b586010142 0x2c24305869707e6 0x26f42d8856f0bd6) (w 0x136c257817b02f2 0x14c1da83d109be 0x407427d860b009e 0x33c4029860b076a)) (q (w 0x9447a9404f8c26 0x30bc233821b18a6 0xf3c14a859f149a 0x16cc27386050776) (w 0x30c42a48e53085a 0xc145fa885b1392 0x207c42588070e6a 0x182c2d284af109a)))) (q (q (q (w 0xc145fa4053809e 0x222440a88b90e86 0xf460698086876b 0xe621dac58b0769) (w 0x34c497845503a2 0x136e2c58dd28733 0x12bc7b083330769 0x13a40b6816b00a6)) (q (w 0x2f122b7c60b009e 0x2f8c34d816307e6 0x3ff402983410182 0x12bc4258807060a) (w 0x44464045b18ade 0x59c0b1841303a2 0x16c41da80c117c6 0x15bc27484af07a2))) (q (q (w 0x13c3058f611672 0x59c6598cfe87a3 0x6422d8cd9719aa 0xe6414981111c76) (w 0x3043ac439981a6 0x18142d8839905a2 0x394c20985bd0b66 0xf445e185490a8e)) (q (w 0x15bc02784e90c26 0xe663058f611672 0x5664fa858102b1 0x15bc02784e90732) (w 0x182c0278dd70c16 0x25b42b28b8a8733 0x21547fe8bb70876 0xccc182884b021a))))) (q (q (q (q (w 0x21a199cf61095e 0x21e06390570582 0xcce3bd8333100d 0xcca1e8c8cb176d) (w 0x2ce4043833389b6 0xe640c2860b1ec2 0xfcc729456f809e 0x12bc55b856b1786)) (q (w 0x2e7408f45b19096 0x28c22987cd0b66 0x1dec39a85b10142 0xe640278613109a) (w 0x16c63058f611672 0x1cec7af8ca10f01 0x40622dec7d31112 0x407c37186670b16))) (q (q (w 0x162c43d45bd8b7a 0x1ed430245bd8b7a 0x394c21685b309ce 0x3d8459c804f1786) (w 0x47c2de44e78c16 0x15bc0bb85b109ce 0x13c1cc84e9095e 0x21c1da44e78c16)) (q (w 0x15be10d81ac876b 0x3094729800f085a 0x14c1da8bc30a92 0x12bc199809b010e) (w 0x13c7b08b390732 0x13a427381590c16 0x182c6eb860b009e 0x14e0278a97009e)))) (q (q (q (w 0x184c029804f1b09 0x25b44d5855e809f 0x10ec49a869b0d3a 0x1cd466c82ad1f82) (w 0x11dc239830510b6 0x2144425880708ea 0x12bc426885510ba 0x182c027858b00a7)) (q (w 0x1d0c1e78c9a810f 0x11d423b8ae91172 0x11644448899102a 0x14a043c04f010e) (w 0x21c305804f0572 0x4141878c9680a7 0x67204dc3a9010f 0x14c0acc04f0442))) (q (q (w 0xcce15c838280a7 0x101c425405380a6 0xe0e305845910ba 0x2a041ccc58b1029) (w 0x12bc27986e30d46 0x162c45d43b588b2 0x14c0278383076a 0x14c54d81590c16)) (q (w 0x1fac3098cd0809f 0x33aa027c613009e 0x162c41b4053854a 0x13e02781599042) (w 0xe0e7bf80a3119d 0x38021dac5d9170d 0x162c4254407844a 0x1a74540443b90f6))))))) (q (q (q (q (q (q (w 0x201c2c6881289cf 0x16c614f89348abf 0x13ea2d9c305102d 0xa5449a45bd82fa) (w 0x17ae31085c10c0a 0x14da34bc2c11dd9 0xb2437046cf82f6 0x1c5e66483448dc3)) (q (w 0x1d66426858b1111 0x2eca3dac98d02a5 0x247c40b47bb853e 0x2146663885c8feb) (w 0x233e3ad89770ef5 0xea43b289770f0d 0x2f4a467c499119e 0x247e08d81170326))) (q (q (w 0x3e0a4bbc113148d 0x70c299497d8372 0x3bbc27d4395872a 0x26760f48192931b) (w 0x26be216843316d5 0x20524e4c0a31311 0x18ca523c7551dce 0x27f4147463383aa)) (q (w 0x2dac4d78d6893fb 0x2b1442d49af809e 0x216c2c588b8950f 0x3b04548874e9513) (w 0x336477785ca8e9f 0x2ade1eb8bbe9523 0xa4c6ed80cd0325 0xa4c14a8a5e958b)))) (q (q (q (w 0x36e252fc1c11a3a 0xf2c5e54aff8046 0x1272584c59f0736 0x278c3694b3793b6) (w 0x26be57a89ae93c7 0x32a25a5c1b31d15 0x15241658cad0a92 0x11125b5c62f034e)) (q (w 0x18243b84b738d8a 0x3d8411846099eea 0x1d52118c4751602 0x8ec0a34b7b82de) (w 0x27f64fe85be976f 0x6be6528363035d 0x3c42043c4bb010d 0x23bc2234bbf805a))) (q (q (w 0xe6c0028d5491df 0x41464b4bc59c62 0x26464c884469797 0x71a616caf509e9) (w 0x8c46164c5d804a 0x29bc5988a4918cf 0xb2c1628d78992f 0x8447dc82128597)) (q (w 0x54c46d8f709937 0x32961d284989943 0x24e235ec6bd1909 0x74428c4ca991ea) (w 0x3f4c1348efc995b 0x13345484cc7970e 0xb4613482d09523 0x28fe29e8a3f1c0d))))) (q (q (q (q (w 0x13d21e8c3d11255 0x393c3024cd59c52 0x14146d14d05856a 0x34740a781f315fe) (w 0xe4c1b8414f8382 0x28450c41c5838a 0x344e05081569a23 0x66608081991995)) (q (w 0x288a68ac2391e51 0xecc3654a23819a 0x223269fc3e1146a 0x35465c4d4587de) (w 0x352608081549973 0x3ae26b0c2411e19 0x3626b4c2b51c9e 0x1a9a6c2c005001a))) (q (q (w 0x2d02035c42100d6 0x176c5c344218822 0x2e540ff8b308bb7 0x58c08786ca8d4f) (w 0x2f405b86ca9b17 0xb241618d709b6f 0x36fe71f811e9b73 0x3ab26e2c05519e5)) (q (w 0xacc6b84dd5801a 0x37b627a888c9bc7 0x37b26fcc0770d95 0x5c40b14ded87ce) (w 0x198c3448f769bf7 0x393e25a84989c7f 0x1112728cc851015 0x1640ca49219242)))) (q (q (q (w 0xf8a730cd6d1ca7 0xc8c6b04e71841a 0x170c4cb8af69ac3 0x12ec5bd4e7f9e36) (w 0x11125bdc4b5101a 0x7042994e939352 0x3ad66ae81689d5b 0x2662760c99102a5)) (q (w 0x2662763c22f0202 0x1b146434ed3845e 0x3bb61fd849e9dcf 0x1e3277ecfa3088d) (w 0x2c7424f4f0d9626 0x3c0048ec2963b 0x340e4688d029d87 0x2e82787c8d103d5))) (q (q (w 0x3d4235cca490d72 0x2f32167c2cf058e 0x2cc42d085750a8e 0x18d25e6ca490b3e) (w 0x14f42cb85fb178a 0x17ee5e68a490a8e 0x13125e2c22f1691 0x22cc58044c58d56)) (q (w 0x29245d08c131ab2 0x22ce29e8fda8d57 0x2f3639780a70f8d 0x7c60f881ef05d1) (w 0x2762568ccc915a1 0x5bc27b4f11845e 0x18a427a4f1b89c2 0x2e0e7ed8b829e47)))))) (q (q (q (q (q (w 0x14145be4f338a7a 0x24aa4f2c54913ca 0x3d4a7afc10d163a 0x2e1c2ee89e50d4e) (w 0x15d460a87ac9ecb 0x3bcc009800f0012 0x17747b286a7172a 0x14f47ed89e50a2a)) (q (w 0x180228acb870bb6 0x2c3a2edc5990c4a 0x1eb6009800f0012 0x176c2a48f610aee) (w 0x15247b087ac9ecb 0x3d942cf821b0bb6 0x3d961fd849a8f5b 0x71c30785971d39))) (q (q (w 0x177430282b50a92 0x3d627b8c5db0f5a 0x41e41a2869b1196 0x33fa7c1cb131eb6) (w 0x13947c18d2900c2 0x23a40e38f710c6a 0xa540d585490bf6 0x1814132860d056a)) (q (w 0x176c2a387ad0bba 0x292428a860f1ec2 0x416c65087ee8bb7 0x1cec50e83828bf7) (w 0x22223d6c80d0fa6 0x176c0ed4a1d8b12 0x3ff440345158a2a 0x2f5e2318bd69ee3)))) (q (q (q (w 0x78a7c1c2a5158d 0xe41df83ad0d6e 0xb9c276849f03da 0x1bec32486d105d6) (w 0x1ade08685af0dfa 0x18a4efc9df0501 0x3e1651381b71cba 0x3ba2619c1031865)) (q (w 0x336427c4baf975e 0xc8c7fd4fa9929e 0x3af61328ebc9f73 0x40227e3cfc71661) (w 0xc643d34fcd858a 0xb443034fdb862e 0x317410842d18c02 0x5cc4bc46018426))) (q (q (w 0x3176040824a92f3 0x12727f5c60f0039 0x70c6b64ff9896e 0x2b960d38ae49ff7) (w 0x3ebe07f81211f5d 0x2b02581cb0312f5 0x272417d877d024a 0x9742d08809040e)) (q (w 0x27260d98ebd058a 0x1cda560cfc710dd 0x180c56082c71392 0x14f4296852b005a) (w 0x9a456049c990de 0x3f1e62b8fd49583 0x2b047e98c170b42 0x1f3c412801d1392))))) (q (q (q (q (w 0x21bc29e852d1fd6 0x239a4e4cfdd10d6 0xbea560c8091346 0x1d7417e82291f4e) (w 0x1a34596834104f6 0x268c2f9870f0d46 0x17b43e7801d1012 0xbec7d78bd28683)) (q (w 0x6cc412827b0452 0x1c3c333868d0422 0x3f6c4eb82950be6 0x9443887cf0682) (w 0x7410881b30426 0x337c51b8fdd10d6 0x3a321a0cfdd10d6 0x14d417d8e070452))) (q (q (w 0x23847fd85f31f4e 0x1a7c7dc88491302 0xd143ae858b0d36 0x88440489a31506) (w 0x185442f8341043e 0x3f7443587cf104a 0x21c443485ed003a 0x17cc29a8e068683)) (q (w 0x268c1a2869f11c2 0x7411082071012 0x17b47ee886b104a 0x268c4728b2c904b) (w 0x30ca4d1c5ed1012 0x17cc39b870f0cce 0x268c4eb82950586 0x1cde7ee886b0f9e)))) (q (q (q (w 0x218472584b511e1 0x302c4eb817b052a 0x3ea23e7c5ed160e 0x1f3c560486182f2) (w 0x3d2c3be87370eba 0x17b430a82f310be 0x1e9c2d0853510e2 0x7947ee886b1fd2)) (q (w 0x162c4244737803a 0x21a41a088250e6e 0x3fac43689c91d9a 0x239a1a0c5051fc2) (w 0x3f4a39bc5990a6a 0xf8a3d3ceb91956 0x184c1a047cf8416 0x156424e401d803a))) (q (q (w 0x2a7460043418c46 0x212616189d6904b 0x217e191831f1af1 0x2752473c3c907bd) (w 0x4147fc49a394ae 0x2b060ce84f89393 0x2b8260bc3ed1375 0xf841f18cab873a)) (q (w 0x13e465584fa9d1b 0x26ba655c3e107c6 0xe8a4d7cb6f08ea 0x70449243a3890a) (w 0x45c08d86d69d9b 0x3ea676682909f4f 0x8446d381fb2001 0x1641994faf84ca))))))))) (q (q (q (q (q (q (q (q (w 0x3ee676681e9042e 0x3b34176805f0665 0x1b5c44e8fa9046e 0x28027d4cfb90482) (w 0xaf48004fb99a82 0x3ea41494fd58566 0x287c36b4fa99d9a 0x3f6e7d480c9019e)) (q (w 0x133a7eec1d51cb9 0xe044358feb88c6 0x24946d38531158a 0x7647ed87891fba) (w 0xa1c41d900103aa 0x3f543a28fa9050a 0x34443c44531917e 0x3f561138e5c9b4f))) (q (q (w 0xa5441d8ebb1b4d 0x3246d34fdb9f52 0x3f547ed80230dae 0x69c7d48287052a) (w 0xac629882b1102e 0xac415a82bf2001 0x3e9c0218eda8563 0x3ebc57f82fb02be)) (q (w 0xa1c44e861505da 0x7940d58fa9050a 0x2804492415f8562 0x1642c588568563) (w 0x57c79286d70562 0xac645a8fa915fe 0xbbc176cecd0519 0x3402158c15f0562)))) (q (q (q (w 0x20ec0f4815f041a 0x6f449245319f52 0x227410a828d1dee 0x57c309850503ca) (w 0x57e76682b10a62 0xac606680d50dad 0x25f2298c26d1d45 0x2cf2614cc291622)) (q (w 0x12ec3b24d018142 0x3f643bf4da79176 0x1f92766cc87088a 0x1f7a7d4c7ff053e) (w 0x1e2a7d7c78b16a2 0x1fea7eac7df17f6 0x34a27edc87d021a 0x33f41724fdd81a6))) (q (q (w 0xd5a67ec6911356 0x303615d8c51181a 0x3de47fcc9732059 0x87c66f5009845e) (w 0x40664c58f44a023 0x40ae053901d888a 0x24bc736503388c6 0xad46038005122a)) (q (w 0x32c75a492f80c2 0x64c35f8d5703d6 0x23440308d2119ba 0x3a0c75a81eaa06b) (w 0x40d403086bf14ae 0x3a0c35f503591a2 0x14f44979035042e 0xee281ac1ab00c2))))) (q (q (q (q (w 0xe842a8503b8c1a 0x410e07b8603034e 0x21b2824c9e110d9 0xe04760504b9faa) (w 0x230c2418fd2a0af 0xa5414e829f0e8e 0x412282dc83f1142 0x401c46150498162)) (q (w 0x41a659888c2a0cf 0x110a83ec583116d 0xa7c0a5508f9352 0x425e0308fd48297) (w 0x2caa84ec29d0f6d 0x2c477e509f853e 0x11d47df80d89dfb 0x3ce40eb8e5c9f7f))) (q (q (w 0xa2414282370486 0x7a405a9090a143 0x30a602c8c2900b2 0x1643d38d1702bd) (w 0xdd41d08f1e8f4f 0x8dc1218f390aa2 0x37a78fc2851a2f 0x3c7c108821b1452)) (q (w 0x8dc1218c290f4e 0x1e9e0f48289050a 0x844614c21b01bd 0x181278fc237016a) (w 0x345c0a784751f16 0x4411b824301be 0x7a41428a291e3e 0x1643d390a10512)))) (q (q (q (w 0x1acc2c48836829f 0x2b745098ff48f4f 0x2b7612081950512 0x316a7c5c2f7042d) (w 0x3e2a4b3c34312ce 0x2b741428e9f0512 0x3946728880895bb 0xa1451481e91e3d)) (q (w 0x28327c5c28915ba 0x41944454a0d80ae 0x10be217841a9feb 0x280410781d71a2d) (w 0x8dc1218f39029e 0x7a47c58289050a 0x3eb41a1414f95ba 0x10bc302420f902e))) (q (q (w 0x3efc302428598f6 0x2b767168780885f 0x53a68bcd651019 0x152479c414f8c1e) (w 0x3cb425f4d65857e 0x37c15f8d650522 0x8de0a782370486 0xd5a121c6c310f9)) (q (w 0x3ac0c04d6582e2 0x18cc72f4e2d973a 0x29244104633839e 0x3e2e15a90049e5b) (w 0x8ec2ec89fd1849 0x17e44fe4c25856a 0x20ee459883a93fb 0x11847d6c0a70889)))))) (q (q (q (q (q (w 0x401630a88729f7f 0x1844ab807702cd 0x428e74185a0a143 0xc76628831d1819) (w 0x7144d2807d0325 0x27540308d211402 0x429655782fa981b 0x36fc853cd5907c5)) (q (w 0x14030892f2153 0x301e08f82bb180e 0x3c560758f1507c5 0x36fc57985c51cd9) (w 0xa40e0820b1e2a 0x11346ac50ab823e 0x30d40db8ef69ab3 0x12fa856c291051e))) (q (q (w 0x98c0a38e590b6a 0xa3c7558d1d036e 0x47c15d85ed0522 0x86484a88c8897f) (w 0x16d642b811f0576 0x2322269c17b09a5 0x1542464c8570382 0x2c4430183a106e2)) (q (w 0x35d45db8d0504c6 0xaec51485ed043a 0x47c71980791042 0x182c26983369aeb) (w 0xd5c1a886f52072 0xaec2da88c91aea 0x2492269c4bf023e 0x16d608f82bb212a)))) (q (q (q (w 0x42a2464c0d3180d 0x418c2134c079cda 0x3ca478a8dbf2156 0x177c62888c9180e) (w 0x3a8c10580f704da 0x28a401482890382 0x3de10e811f0576 0xf8c01588d10325)) (q (w 0x8c7294289842e 0x98c8218a130512 0x38cc72f80791a0a 0x3de08f82bb01ee) (w 0xa24015806101b1 0x154450985331a62 0x341460e80eb0742 0x40e472f807918a2))) (q (q (w 0x141408f82bb1c66 0x82c2ee8d728513 0x28a407b82891d46 0x3de10e811f0576) (w 0x3a8c10585d91ae5 0x86407b8bb71c66 0x12fc26985b5043a 0x47c15d8a290bda)) (q (w 0xd8c1b283e481ef 0xf9629383e28513 0x5d43c444bf8c06 0x1d9c44587fb167a) (w 0x15467fc8b3c89a7 0x3c722dac6271c1d 0x2842a8462782ea 0xaec71982910452))))) (q (q (q (q (w 0x14c629886f49193 0x2e2421383730771 0x38cc1d08b88884f 0x2e2611d8fc31f9a) (w 0x25fc27c8c9d12f5 0x316a5dbcf6109f6 0x26ac17384ed0b4e 0x434330869113b6)) (q (w 0x4222276c4b51256 0x88408f82bb212a 0xaec08f4c0781ee 0x35d672c8e86993b) (w 0xc94147892f1c59 0x275c1238ebd04da 0x88464e909506ae 0x275c74b8e5b023e))) (q (q (w 0x3b52497c221193a 0x3a5c49781a7034a 0x69c76a492f8442 0x185a6dfc2211d2e) (w 0x22bc64b8b9d13fa 0x35e4123826d0a06 0x167c1018dbf1aea 0x275c84a892f0b42)) (q (w 0x88474b8c07193a 0x24be30780f781ee 0x28a461a823705d9 0x3dc497811f0576) (w 0x3647398af285db 0x18547928627050a 0x2e242ee85df040e 0x70477d83171d22)))) (q (q (q (w 0xa340db8ea3037e 0x30d48568175029e 0xaec514831d12c6 0x53c1484285823e) (w 0x189e15d8e33063b 0x275a497c61301ed 0x24bc7988efb062e 0x28a43138eeb1e26)) (q (w 0x47c17680f70576 0x104c066845681ef 0x152470f42ed871e 0x24be10f8fe88c4f) (w 0x117c4fec0b117f1 0x4ac09686ca9453 0x2e2622f84f295e7 0x5a218ec31d0519))) (q (q (w 0x11dc27a405d80ba 0x6ec15f831c97f3 0xf5460985da8377 0x325e0588a18980f) (w 0xae264ec51320e9 0x30c7f742b987aa 0x36fe31785149aeb 0x132258dc2b31635)) (q (w 0x446ea44c9800e 0x37160f38dc49bab 0x26a3d3c00b0f4d 0x3d8459c409b8976) (w 0x2b9e7b08ae69673 0x2f241cdca490735 0x6c60d88ec29793 0x114a26ac18b09a9))))))) (q (q (q (q (q (q (w 0xa948194e0f8102 0x394e0308ea89c3f 0x3b32035c35f00d5 0xac6ac4e5b887e) (w 0x1e9e00887a69ab3 0x28fa00fc5ed003d 0x1e47074a3f9166 0x19e615a86789c1f)) (q (w 0x253272fc21d1f09 0x2f46d94e878162 0x3a8e22f88f09d23 0x325a550caa10ee1) (w 0x4143b04c97853e 0x3aae1f480f69d53 0x1ce2761c3eb01ed 0x28f43c64ecd814a))) (q (q (w 0xaec3194a3d8efe 0x3832319c1a7023e 0x47c15d85450baa 0x51c77c828c8a8b) (w 0x47c15d85ed1a6a 0x18ce2a28632828f 0x47c74282bb1d6d 0x3b0c755888a9c1b)) (q (w 0x8ec58883709d57 0xf540d38c9f0cf2 0xaec1488e3301ee 0x14c40a34eb7823e) (w 0x314415d835703f6 0x16344564531823e 0x180c2db8b811d86 0x73c3168e3303ae)))) (q (q (q (w 0x47c29882bb06ae 0xf54848453181ee 0x70446445b781ee 0x1d9c3fd88c10f12) (w 0x14c40bd8175023e 0x14c607b83eb0b6e 0xcd43358317028d 0xa142984335823e)) (q (w 0x385c2da8e0c8a63 0x47c29882bb0cd6 0x19e472c81468b6b 0x183c08f82bb0c66) (w 0x51a2dac5310b6a 0x18cc72c81c11d6e 0x14c408f82bb050a 0x15140a342858b6a))) (q (q (w 0x19ac7428e170656 0xaec29885b5050a 0x275a142ceab023e 0x17b469a82211e06) (w 0x47c15d831d050a 0x151671e81468a63 0x16d6142901b023d 0x16de1368e2d051d)) (q (w 0x275c3178337048e 0xaec298822106ae 0x18b62da8285023e 0x18b41928e5f028d) (w 0x275c07b83d51d3e 0x16d408f82bb050a 0x91c19285b68c5b 0x18b41098a271ea2))))) (q (q (q (q (w 0x275c2f68d350b6a 0xaec142822106ae 0xde484145b7823e 0x151c5ce80d3091e) (w 0x91c75e826d051e 0x34d41098aaf1ea2 0x2a2c0b889d70bda 0x8841ab85b702da)) (q (w 0x47c15d862f0a62 0x91c2a2448f850a 0x123c0ae828f0a8b 0xd5c2db816d1516) (w 0xaec298822113ae 0x123e08f82850c5e 0xa14110854513ad 0x362298c11f0576))) (q (q (w 0x34298828f135e 0x5d472f80630022 0x8845378357212a 0x17b469a80f707aa) (w 0x3a7c2478963050a 0xa1207bc11f0576 0x88414245318e32 0x34d477582368a8b)) (q (w 0xa1431782bb0bda 0x97c0bd8e63023e 0x14c42a2866b0c5e 0x8de08f8285091e) (w 0x16de2a285a10509 0x84c217800d03d5 0xcd40a380f704da 0x5d414285b70a92)))) (q (q (q (w 0x1514335848f0a62 0x8dc147828d0052 0xa62da811f0576 0x2034403900b148d) (w 0x2a746a340f79016 0x51e0bb890c823f 0x8de24681d719bd 0x1faa142c6471271)) (q (w 0xaee3bd884b021a 0xcd67ab8b231eb1 0x4da0e7c1cf16ed 0x3403141378086) (w 0x2a843c6442f800e 0x14c67d487c4891f 0x1f7440b829f117d 0x16d643181548a8b))) (q (q (w 0x370a2dbc4b510b9 0x18b63f087491952 0x2002319c0bb0105 0x19ae5038753062a) (w 0xee01d81370291 0x212a09bcbdb0e95 0x87c61445b78b6e 0x1c6673082168cf3)) (q (w 0x23ea3bdc05f1485 0x415c1ef4863860a 0x49c091879a915b 0x3a4467a879a9193) (w 0x18453b8cfe91f7 0x33fa4b1c9a30252 0xf824d1c0610c2a 0x170c150881b1e0a)))))) (q (q (q (q (q (w 0x41e42c18cfd102e 0x8bc18782810d0e 0x18443068819103a 0x2044402816f0eaa) (w 0x2754050895700c2 0x1f943e388c9102a 0x1a2c1c08b72935f 0x206411782810d7e)) (q (w 0x11844ea80a10c22 0x18543f289af101a 0x1f1c40489a30366 0x23ec6a58ae30e5e) (w 0x1844b188c90f36 0x262c22348c988e2 0x3ac4ab48fb8502 0x2c43c2496393aa))) (q (q (w 0x10cc65149a38fb2 0x1a4014801c935f 0xe1c4878aa480d3 0x1a5e34b817e921f) (w 0x3dbc20fc30f083d 0x13d466d84af0e9a 0x289e3b987790f06 0x291e2cc86291671)) (q (w 0x91473c85fd0b7d 0xbb4281809f18aa 0x27e62a82450826 0x36222fecd6f0ee9) (w 0x14f435389af184e 0x1de43c189fb1f16 0x14f44d78c1894df 0x25ec53789fb153b)))) (q (q (q (w 0x1dd2537c7830ef2 0x1dfc0148aa59506 0x2b8e3c7874d0f1a 0x4254795823b1c15) (w 0x2b8c3c589fb052a 0x2bd44bd8cd914de 0x1dca591c7830ef2 0x15642ad86131796)) (q (w 0x17f434e89ab0c46 0x2b8c3c587871646 0xa43ba831514de 0x1e3c57a877f095e) (w 0x1de466c874d12f6 0x26ac51345fd8f06 0x1164513c68f12da 0x2ecc34d869d0c26))) (q (q (w 0x2bd43bf83cf067e 0x1e3c3a6831513f6 0x1e0c3bc8cd912f6 0x1a6c513869c879f) (w 0xdfc2198b2d0c26 0x2f0c3c6848f079e 0x1e3c66c874d0efe 0x1e1c19d89fb12f6)) (q (w 0x1e0c3bc8af50bfa 0x3a747418ba0879f 0x2ce450282210f62 0x1de44bd8af50c26) (w 0xf3c3ba85fd0f06 0x241422343cf93f6 0x24164b88ab28867 0x1dd23a7c22f0e9d))))) (q (q (q (q (w 0x29a419f85f320ee 0x1c6c470871f0d46 0x1e34257878b189a 0x1e3c4fd83cf153a) (w 0x25c63c1877912f6 0xd5c1a983171cc9 0x123c152872502fa 0x289e3c68771052a)) (q (w 0x167c29a856914b5 0xfec4174a5b8b42 0x1dd41108a5a94df 0x1dcc5138971062a) (w 0x2a743c68a690e9e 0x1dc41e7878b13f6 0x2bd43bf84af0bfa 0x33643a6897b0f1e))) (q (q (w 0xf3e71087830ef2 0x3d844bd862917dd 0x2eb22fec92506c6 0x2e840ed4783820a) (w 0x17f62fe84cb09ba 0x25c63fd85830ff1 0x20543ed8a991171 0x2b8e14f8736944f)) (q (w 0x3d2591c29f0fb5 0x1d9207ac0fb04ce 0x3dbc3a940fb8b16 0x2cb67ab87ef0206) (w 0x1d6a4f1c9e30935 0xc0c4034b7381f6 0x12247e94b778eb6 0x3d145c78ab29703)))) (q (q (q (w 0x198c34486610d22 0x2e762c58f4e971f 0x1d425d6cfe30fa1 0x1c925e5c20117f6) (w 0x1932613c78d08c6 0x94c04583850d4a 0x1b432a80e5084a 0x118c0ab8bd50cc6)) (q (w 0xa9405187b70036 0x94e22c8d468037 0x3a221c2c611009d 0x169460d442582da) (w 0x306e0f28cf297ab 0x80e13282031109 0x30a63e989990f01 0x18410b8a7719f5))) (q (q (w 0x2ec062879a98a3 0x2bae66c8aea98ab 0x1e6a651c9d517e5 0x380a654c163021e) (w 0x43424f4cdf80b6 0x1d0c2c487409c07 0x71630981c49c1b 0x38b62a983a109f5)) (q (w 0xdcc1c583b907bd 0x15e41dc438b800a 0x86c0028b610b3e 0xe2c2a982b50012) (w 0x7140ec85110c2a 0xc722bcc1c5124a 0x109e00281bb084e 0xe2e213838b0a9d)))))))) (q (q (q (q (q (q (q (w 0x109e18e8e9f14ed 0x2c222a7c45f0881 0x2c737855303ae 0x140e2838b084e) (w 0x399a53bc6150af2 0xe2c2138a77004e 0xe2e30a8579038a 0xee20e2c1c51249)) (q (w 0x145b085990796 0x7160e2838b0c2a 0xa4414981d91ded 0x184c282438b8a22) (w 0x6fc0e2824c884f 0xf245b041bf800a 0x3f6c58c8744849b 0x233446d45798f12))) (q (q (w 0x1c6f048cd926a 0xaae00282aa94ef 0x290e02f8a43037d 0x2c5a5cbce41172d) (w 0x397258bc00500b2 0x7ac2d0800519ba 0x88470e860103ea 0x162c3ad4de193ae)) (q (w 0x35040e18fa09c67 0x14b40ec85549c83 0x26543518a729cbf 0x160c3b24a738d8e) (w 0xa5447289349cc3 0x398e4b0893491cb 0x354a6fdc0c11bf5 0x34c2732cef91de6)))) (q (q (q (w 0x13a73cc38f0f9e 0x152461047138e26 0x308605188da8a93 0x115e29185b908ad) (w 0x1d92291c06113c1 0xca400945b99fca 0x377c33d4329864a 0xdc46d180070056)) (q (w 0x40dc4434ddf8a0a 0xac75a8c0e9d0b 0x7047568da3004e 0x1f846648dc6981f) (w 0x3a460b78ea09d13 0x58274fc17320f5 0x58602d80bd1776 0x2eea750c34d1dd1))) (q (q (w 0x3440b3816902da 0x7d46a78c9a9d57 0x10bc0218d869d6f 0x33cc0b8802500c6) (w 0x7942b883190422 0x35e2012c0290356 0x3b0e74b8ea11092 0x76464d82f313ad)) (q (w 0xa4775cec3154e 0xd52012c0250b42 0x3a5c0128baf975e 0xb3469d8ec2804b) (w 0x34ee74b8baf1c3a 0x29a43c08ea30f19 0x12545188fd51796 0x1e2c534855c9d87))))) (q (q (q (q (w 0x184c30c878713da 0x269c41287e08abb 0x15747bb87d30ea2 0x3b0c33086630d12) (w 0x6cc8268613003a 0x326c14a80e901e2 0xa40f28c350422 0x28c40b885a10a6a)) (q (w 0x125474b8baf02ee 0x9477586191a76 0x168474b8029175e 0x1abc5f28a04804b) (w 0x28c234805293db 0x1f2c3998843105a 0xbe45e989ed06c6 0x184c282811b022e))) (q (q (w 0x47e234811e905b 0x18b63728be50c59 0x1ca41f48be50e69 0x125430c862d023e) (w 0x21340d98d308c5b 0x170c2c5801d1306 0x223c44680a31cfe 0x141444487d30e76)) (q (w 0x2a246a189e893db 0x18646d586dd11c2 0x7422c8c7c975f 0x1d1c2e18ea311e2) (w 0x39c263ec4b5023e 0x1b0a69dcd31071e 0x28c69d801d1c96 0x31f43a487e11186)))) (q (q (q (w 0x27b425a862d175e 0x47c392462d8a0a 0x7a431687810f1a 0x91c309882d05f6) (w 0x76416c82d7115e 0x60418d89d7052a 0x942d085350052 0x184c5d7462d8c32)) (q (w 0x2a9c75089d7052a 0x18b47a5875903b6 0x942d085351d2e 0x275c0f282ca804b) (w 0x387429e8ea10c02 0x168474b8029004a 0x15c40ec8d78804b 0x15c674b8357160e))) (q (q (w 0x3972012c5a1004a 0x7d40f588af03a6 0x159459b462d9936 0x125449583350cc2) (w 0x28c417e87811112 0xcd67b784950c32 0x351c650905d0e59 0x1fc43a987731866)) (q (w 0x1e1a416c0290f8a 0xba45a1892b0aca 0x1b7c4168f6f066a 0x1c74333864912da) (w 0x15a4311871f0e2a 0x28c413582fd0b3e 0x3a5c7088d79064a 0x942d0862d154e)))))) (q (q (q (q (q (w 0x125430c89d70052 0xcd67a58dc284d7 0x28c419a86310db5 0x3d2c3ac84950c32) (w 0x35e4192826b02e2 0xa43168aa71c22 0xd5c17e80251d2e 0x9ae30c89d70b42)) (q (w 0x18040f580051ed1 0x9ac70e853d1d6e 0x9401489d70b42 0xcd66cc8c9a84d7) (w 0x3a5c014853d0596 0x160c45c426b84d6 0x7744dc8a888c5b 0x7744dc8de68c63))) (q (q (w 0x37a238ec175111e 0x5d4447871d0442 0x216c1108dae8e3b 0x1c7431880ff12ae) (w 0x261c14046318f1a 0x27540d980a10686 0x2a2238eca89042e 0x2804458482d80c2)) (q (w 0x20b438e85890fc2 0x1e34318881b1172 0xb8417180ff03ba 0x70445842e18ffe) (w 0x1b92171c5890422 0x160c45e463180b2 0x261e09086ca8e3b 0x27b602d80550d95)))) (q (q (q (w 0x1b2a59bc45f1801 0x6c7d74baf8726 0x253c57a84f898fb 0x2b0656084fa929f) (w 0x362a6a1d04d10d9 0x17c51a4d8b9b6e 0x36ae08889be9b33 0x362e0b58d7f1b16)) (q (w 0x1afc6a383811d25 0x63e30a818f10fe 0x8526d7ca571b59 0x2840c74d259a4a) (w 0x36dc065886d1cae 0x36b46d786cb09de 0x40d42938552831f 0x37146a88c571ae2))) (q (q (w 0x2afc54786bf00aa 0x7a45068c110c1e 0x3820c7cdad031e 0x141439e8a011cf2) (w 0x147da80591823 0x256c0c781e9001a 0xd0c40c495b916e 0x379e46e86e29b5f)) (q (w 0x21b43ef8b89053e 0x2fd43a380bb0172 0x206425a89691186 0xbf484088c510fe) (w 0x1dc17d860f0c2a 0x22f43658d072022 0x27a439e85831ff6 0x925fac8b7107e))))) (q (q (q (q (w 0x23dc5c440258442 0x14f47938d529bd3 0x21b46f488c31c23 0x185443f8d3b096a) (w 0x160c45e860f118a 0x141405089e90e7a 0x63c3c58bf5116e 0x295c4f4418f92b6)) (q (w 0x2eac608885892b7 0x22dc6ea860f118a 0x21fc02181e9001a 0x276c08d876915e6) (w 0x4943c581530cc2 0x1e2a579c0a101fe 0x5cc6a64bab82ae 0x304450081651cf2))) (q (q (w 0x27a439e8fb500b2 0x34282818f111a 0x315a579caf303d2 0x2a3c10b8bf58a4e) (w 0xf82608c0610d7e 0x25343c54bf597ea 0x22f484088191822 0x27a439e8583046e)) (q (w 0x28417d860f05fa 0x20fc68388b70a0a 0x304657986cb00ee 0xde46f4c0eb0921) (w 0x160452a84f509f2 0x8341048d530b3e 0x37a427a4e718b9a 0xde41e4853d09f2)))) (q (q (q (w 0x39c41f083b918ae 0x160c69d88bd0b9a 0x63c44689e90e7a 0x79457988b70a0a) (w 0x256c30a860f1822 0x2bce152827e831f 0x2eae0508db71755 0x35c42c1892f1179)) (q (w 0x35c2608c1e5116e 0x160c45e892f0436 0x25cc6a44db7916e 0x41f445e4de9a05a) (w 0xd0c40c82211ce3 0x3a4e4628769061e 0x78c2b9867f0ddd 0xa94051802e83c7))) (q (q (w 0x784461874708b2 0x1cf4598817d09ea 0x130c260888d116e 0x41f445e813d095e) (w 0x196444f883d0f72 0x1a6c74986630caa 0x198434882e91196 0x1f7c6a4830f0202)) (q (w 0x1e2c46287690052 0x3524465869b1b5e 0x1ff43b4830f0f16 0x2fd41f1402f918a) (w 0xbc0f0c0610e7a 0x234467f44c3917a 0x130c33fc2170cab 0xf8a017c02f00c2))))))) (q (q (q (w 0x428c1f144c38f7e 0x1ee611086ef842a 0xba41ec2211b5d 0x118c7d6402fa0fa) (w 0x2fd601789e8913f 0x22846b88ea11cb2 0x335c40c4daf8696 0x11a430d84f299af)) (q (w 0x1d1c0bd888d14ce 0xb2c6dc83551186 0x1da401489d70fbe 0xbf4182830f1032) (w 0x1a4447086d905d2 0x228433086631196 0x3a4e0aa878a9cb3 0x3a4a75bc17b17e9))) (q (q (w 0x3a3427d4e9380c2 0x228427c8e931d1b 0x191c30c82dd1d6e 0x3b0e4f482e90d2a) (w 0x21b42c28c7d0f15 0x3a3473e845900c2 0xf543ce803d09f6 0xb1413388c31de2)) (q (w 0x36e445e8d710e8e 0x1da410c8221043a 0xbf4187835506a6 0xa43ef8eb71d86) (w 0x186416e883f1142 0x31f66e8803d99ae 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1338782651207984607975840436797446),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,80273610948714),(13,2454424128106880927353192260534297),(14,14362787926),(15,1035928528602734689),(18,8892339555959957332059),(20,1581239),(23,76171255792200701682352242),(29,36558191914900458220800452084559372427),(30,73148313684530863911813146),(32,76473487377727441545355410),(39,1094496220117393614),(41,571996609764109550677863374870),(46,932332544376094855),(52,14362820694),(53,247616118444883903609112182790),(67,4612095886679368613917),(68,873791246241448070),(77,37782879876059936313393181),(78,465519862336850895076083253388),(79,1094492920844050579),(90,132503433461929),(109,963870386419859607),(111,1026919683100868776),(118,604180330333784201347477020825),(119,8117553796213210980506),(121,6789226065828391362707),(122,972877036053012630),(123,67707889606682457972146207),(125,10469629980),(126,7969844721339317092505),(138,986376289995956366),(142,8080642278820653785222),(143,37783396443450693088903193),(152,1117019163707097185),(153,125903880405126),(155,15201252107413974097985),(161,66498447071048940483936394),(163,106114483200153),(165,48060446713487482973331513),(167,1121499123834839191),(172,1687747),(175,131953946189936),(176,65893320078456071998611591),(198,129361814882671981649944602),(199,133053457555570),(200,873790146729820294),(201,873792345753075846),(202,873796743799586950),(203,124804368777350),(204,35738087579677),(206,1085489020795371696),(207,409863304178499615),(208,873793445264703622),(209,873797843311214726),(212,1121522214183026840),(214,9187564032778806100141),(215,75264524642109967430238414),(216,1026919682631073934),(218,1324114368224616454),(221,1121499123834757255),(222,1040455771018895529),(223,117661637206151),(226,963884132261617799),(227,1035927981128999046),(231,100617193595030),(232,118761685377159),(237,1884366),(240,76171255945334634287718514),(241,33853944816841030470295562),(245,102266125508746),(248,1414190210337841178),(256,157236269932573),(257,8744765601171123798112),(258,14698340487),(263,11807051246234491912304),(277,11585118260682304167978),(280,75264524637605818181296335),(281,282280554095039643588122443794),(282,11289920815357093109778),(283,127008761004201),(287,14564114486),(289,4868318081494279149040043335278614),(291,132504104640691),(292,1089973376620331187),(293,1089971177462849682),(294,121509928083591),(295,1089973376620322962),(297,1585386374235431003),(300,14020966716625669070901),(301,63140865398124028221031242144504447042),(309,616566985941942809087406219355),(321,139103322177749),(322,235848935399449),(324,13893132430),(332,123617129618052973334986786),(336,72846304054487886520344770),(341,113811937222791),(344,8855405529915917942896),(347,139103321718941),(348,1966159),(349,8043708259925788049435),(357,9187505475537685840044),(359,9187505471138766872729),(360,75264192533143952200892568),(362,1116998273120780440),(364,1116994424628682904),(368,9150422796064212107291),(369,9150409316060179136619),(374,8966158069548157690003),(388,136904298455193),(392,2535548817784198396374167327146018),(393,117570471193471488694116358),(398,1121499123901980838),(404,8412584596254762442899),(408,7084401006900703273116),(409,1966286),(410,8892380108697233653933),(414,2398346976348290105366),(416,940939006552453628518105317402),(420,74961665921321318558793817),(437,1805998431794724930),(440,133056410730662),(445,9150287690829337698363),(446,932332543839125638),(449,2398346975798534291481),(450,133605495595214),(453,8597025012095827361942),(458,127008761372807),(459,963883583378350214),(460,12885549120),(461,1035945575932575944),(465,1121523315909451977),(469,12765628834200420605963),(470,12175328513094859710474),(474,9187573055923462799541),(475,130305953980587),(476,119860459298954),(487,1013431425616298014),(488,4612095881731566403615),(498,1049465720663236750),(504,33853612730416107753144386),(508,117570471175457090184601610),(511,12470404365078758055954),(512,34458075595187426402336786),(513,12470512453668838203410),(515,1121528811319795872),(516,8412584591306959995019),(519,1094495120471548102),(522,1089990970954121427),(523,981902380739747986),(524,1089988771796639890),(525,1089990970819895442),(526,1089990970954113170),(527,63145348290970494991996903881921765402),(528,8523382168583599734931),(530,7600927841617774911516),(531,1859771),(535,113260302065807),(536,14497276099),(537,12618505302596712546326),(538,1135043461982863577),(539,614076899472173896322188918918),(540,1094498969097773234),(541,14631419994),(548,977399330801049742),(555,8966167085544847892630),(565,297135835857889432578000699416),(566,626470506145563418837789630658),(568,120410416078987),(573,8412692696941886718105),(575,9187573055923462873301),(576,8412728726838417309849),(577,9187505488733100589209),(579,9298276038363789746376),(582,127558852821161),(583,9150449851754554531870),(585,74961665925842512922214550),(593,113262180786234),(594,133055739748507),(596,121509927673998),(597,13909362977973501091862),(604,75264044999739702894657693),(607,75264635322563962112106638),(609,8892371088853192466574),(610,307039356430458417006519009308),(611,9150666047630171045977),(612,8486488680436113793171),(615,396364600662286361),(616,8412710713539151020189),(617,5801363416200768434147452510797846),(618,32040223802813787805122570),(619,11843327642267988451354),(620,9150593984536695742522),(621,1835087),(625,16913121404),(626,9335079443521531822237),(627,228706807717947),(628,1135030266232520860),(629,9187505493132153733280),(630,37783175050993310567456799),(639,13356465085861937627178),(640,9150666051479267909830),(641,1884387),(642,1982691),(650,9335174030109896605774),(652,69823436044572409723961478),(655,292764214429425686),(657,127008023109791),(660,35737819144217),(664,9150449853955188408377),(667,9187505493130475733149),(668,8929264587446643253417),(669,1621357445551800360),(674,9150666030035837517881),(676,136905372663977),(677,132504104575136),(678,213862125977699),(679,12618117935304398225478),(680,4611951758295274070038),(681,1117020816129196200),(682,9150666051479267508390),(686,8458378879505343916514096951517214),(687,126457663193152),(691,1013397337870123150),(693,3394610782212584628246),(695,1121528812595069101),(696,8892380088356604084384),(697,13429734148749316948012),(700,708174246064032567532456902743),(702,138554573168812),(703,131957301805228),(704,138554371711148),(711,1751961834812653646),(726,13651113095329869389874),(728,11806479223652350386231),(729,8855301915236033339451),(730,562985691508891674),(731,9298140911124588765262),(732,104577839258251313914986555),(734,123709555220633),(738,9187568539678377894089),(739,11585253399457786454071),(741,8929264583050610270409),(742,138554640228553),(743,13724918087124272185396),(744,7626493056676983223126425174900802),(745,4125806661722910743014263376384913609589063714),(746,1139547611231748280),(749,76473745654660274002067534),(752,36574249060222102396944409),(753,1135043461982863572),(754,1135043461982863540),(755,9150688575523980214422),(756,1135041812513849524),(757,7708108006276379231926934898704443),(765,10552519497145680912406),(766,139103657795805),(768,1035927981665894568),(772,963870386419859479),(787,16712081577),(790,16643981425),(791,139104932995265),(792,9150517385956749787256),(793,64987511238522682488291475),(795,14351864145614343323654),(796,120410415939723),(797,14499438098204019736582),(798,14315123789751604543522),(799,55617339620467223978008607),(800,15089733908562725388294),(801,15089887040847405711394),(802,309521584070576447955929595929),(803,3514655),(804,3547451),(805,20871389240),(808,8892371099301371896015),(810,932347388924051598),(811,3514649),(812,3416349),(813,3514653),(814,3547421),(815,1013412731167154318),(818,28789956630),(819,3547423),(820,14499591230488700059682),(821,1135009371148263485),(822,529900906104879243145474400390),(823,102266393952422),(824,113810863341707),(825,3186983),(827,3285287),(828,1085492866602918065),(829,8929061901822569136274),(830,4612122900030191558685),(831,113811937083534),(832,3186995),(834,2892087),(836,3449143),(838,3547447),(839,3383611),(840,3416379),(843,616559126411297644121521635484),(844,80273610948675),(849,3547457),(850,3187015),(851,136905372786861),(852,1013416031648391321),(853,75264118800225148891422924),(854,1824012830304206914),(855,711649014735487006),(856,1837523629186318402),(857,1035908187906162790),(858,3187019),(859,2332739577330310856690096788619295),(860,626467483757213892972176335052),(861,3187027),(862,103371459129849054281523222),(863,13893157023),(865,34760196396652087829258262),(866,3514711),(868,1040455771153162409),(869,1089951383434608754),(870,2842945),(871,9187505493130476003485),(872,3514715),(874,127558852821175),(875,1080944184179867760),(879,3514721),(880,106114214789273),(882,1116972981198831736),(883,972878684850651159),(885,3383659),(887,1085481321865019534),(888,136355079839911),(889,963884133134033035),(890,103916131229862),(891,3416435),(892,3449203),(896,1089973376754573481),(897,1013423729370775712),(900,207262304403512),(901,29058670652),(904,238052656554043),(905,1094501717876883671),(907,1441288232415461441),(908,7637825843261164798098),(910,133057014022251),(912,3383667),(915,9150566911255912357917),(916,684627416971264024),(923,8892393559568301957176),(926,16242229362),(935,37783396492986988307603485),(940,15034073184),(951,968382784086392978),(957,14430101639),(961,27808651491859996736970781),(969,819735405792378934),(971,837749804301860922),(973,864771402066083904),(974,123708816752797),(975,1441187618846343197),(977,927821796849270862),(978,209465354231867),(979,15436636306),(980,981864992377716826),(981,1008886590141939808),(982,4543799551110257259754182165364767),(984,132505983885488),(986,2066283055127776673814),(987,252231819058208793),(988,1085481322603266190),(989,8892393559566422908983),(991,1085494517145403559),(992,7600743172038122463310),(993,1135006073687965820),(999,113812742480039),(1014,8265105217604838694970),(1018,8855301932278463569979),(1042,37783396443450692887576605),(1046,136350113325176),(1047,4464634531228745654297),(1053,136904701403248),(1054,11807006210786967044156),(1060,1085473625686319257),(1064,9298086840439994327101),(1065,1094493471136538771),(1071,8412566580757278294173),(1072,1026944423119003801),(1073,563009333223759931),(1074,139103321710749),(1083,8043649714780571410522),(1090,1008905284121591904),(1103,12618117929805699014681),(1108,76171477310752275358351477),(1110,62569364041521088088457238),(1111,76171477306276163790143656),(1113,136905372786883),(1124,986402130733817920),(1125,3383583),(1126,37782289463144991978414102),(1127,856716772695067061192430936146),(1128,13892935819),(1129,932333094467477639),(1130,11437373169657520209951),(1131,157784281145373),(1132,9150666047626010296409),(1133,1288079525166702614),(1134,29058670648),(1135,19260776504),(1136,3449209),(1137,3088705),(1138,55917431388194360284160059),(1139,121509928083654),(1140,118761685901447),(1141,8264979067335235330075),(1142,4612122917624927969311),(1143,391858252255846422),(1144,4464634536726975152184),(1145,8486484160886587252763),(1146,2892063),(1147,23689682966),(1148,3088695),(1149,26297162157928486757777430),(1150,28186255416),(1151,25300574264),(1152,4612231017210124443704),(1153,15101296729),(1154,12802558334100885135386),(1155,614090803558139176332473483398),(1156,127008023109834),(1157,74962256293719262832951494),(1158,106114483224733),(1159,118211393167499),(1160,16106995809),(1161,309521584070549424160954171448),(1162,13892804747),(1163,238050374803487),(1164,8855419025868775497821),(1165,113808983547975),(1166,10551947485560669921311),(1167,7158178970497184915590),(1168,12618505269611430862870),(1169,131953878376506),(1170,1966310),(1171,113811265994911),(1172,16108011627),(1173,157236270161951),(1174,8043712770668483002454),(1175,16175128745),(1176,11437526296992653131814),(1177,1035948325181448397),(1178,1441220604597854264),(1179,1135043461982617785),(1180,157233854013465),(1181,2629947),(1182,1445688469694595114),(1183,4611978784842518511658),(1184,557137702331033461370897154182),(1185,8154325639884241059904),(1186,123709823656089),(1187,1139534415481282713),(1188,68311392898444387619962934),(1189,1121523864993988761),(1190,35738154688534),(1191,8412728727937257570457),(1192,37783396492987538466078749),(1193,968361891486441614),(1194,576930535424586147048366473271),(1195,113810192195738),(1196,72846488039967586714583065),(1197,133051041505394),(1198,819742552953045046),(1199,5111781296717240300404234865836184),(1200,2892097),(1201,977394929264443545),(1202,1085473625417785504),(1203,4612208489316584267836),(1204,75264524642054433703206972),(1205,3121499),(1206,3383643),(1207,3579082731499056414794),(1208,16107651130),(1209,2580767),(1210,1134987379708313724),(1211,968376734893449369),(1212,9335079445720152137881),(1213,9335079445721964413122),(1214,136904701427881),(1215,139103322202272),(1216,3383607),(1217,36574286156372784414244886),(1218,4464634531777360658488),(1219,73146911885126194607210610),(1220,292764214899187734),(1221,2810167),(1222,68917073748280760425775261),(1223,3449175),(1224,1292580927314640918),(1225,1292581477405999126),(1226,3383639),(1227,3088727),(1228,3209985700644520189978),(1229,7896026205551691227270),(1230,873801143523885190),(1231,103916332515494),(1232,139101174341792),(1233,8486322015906839584791),(1234,127005875388566),(1235,9150593984536427307062),(1236,2892119),(1237,3416445),(1238,1121530462063755417),(1239,72846340947973834647601346),(1240,9150593972441799458873),(1241,932333094467510411),(1242,932347937941610635),(1243,69823878671839741628178578),(1244,113811266027679),(1245,1747451636638908482),(1246,131955221053470),(1247,87971601793163),(1248,720663362091032723),(1249,842261101920067731),(1250,1139547611231617208),(1251,436899747295928380),(1252,12765583798203610259485),(1253,7932924192900087103622),(1254,87421510402187),(1255,102815008735371),(1256,14430003350),(1257,19647221532257293988732950),(1258,113810125045910),(1259,132504104698040),(1260,18136064262251954405949466),(1261,3416411),(1262,9298280541962209165506),(1263,2029367048982220718102),(1264,127008023109774),(1265,3394610782210705539094),(1266,9335174030110903435433),(1267,9335079445721561710752),(1268,16242032754),(1269,139104395829424),(1270,1089958530797133938),(1271,132506654916777),(1272,13893157003),(1273,1035945575462789254),(1274,1085473624679514269),(1275,113813211955339),(1276,10551947485560401289245),(1277,16107421726),(1278,3579082729849721643039),(1279,127558852591799),(1280,127005875323022),(1281,132503433453707),(1282,13825720350),(1283,1134992872366907451),(1284,8486340029205837258813),(1285,8929061886975671803965),(1286,932347938344263819),(1287,864793938631483456),(1288,1134992875118403645),(1289,15503745190),(1290,708174245916458614943049252976),(1291,16174653606),(1292,35737886253078),(1293,9150404801458388541468),(1294,15033229408),(1295,102816149659787),(1296,113812004274315),(1297,972895731307700371),(1298,1966183),(1299,1441288233086795882),(1300,4464548965584940228639),(1301,139103254085722),(1302,842274297670213779),(1303,9298167937122211668057),(1304,1135030266030686301),(1305,1085494518286459078),(1306,127007485706375),(1307,16174678121),(1308,123709555220637),(1309,27649384504),(1310,7505105637502890508614596360028190),(1311,1121528813870080169),(1312,132503567728809),(1313,13893034119),(1314,13893156999),(1315,16175136989),(1316,1695939),(1317,209461327659064),(1318,4612208486566060326968),(1319,2332704912893443004169322554933273),(1320,170979897040927),(1321,28789956634),(1322,138554371571884),(1323,13892771975),(1324,37783396497499936803749944),(1325,72844274448711835198390328),(1326,1013412731167121555),(1327,69822218266651494795665434),(1328,9298276025712023183453),(1329,1693481561117065272),(1330,13872496542212319518776),(1331,13872496542762679066649),(1332,9298275992726473170974),(1333,3088755),(1334,819754099772031030),(1335,36574286205931623916429337),(1336,1116998267818156087),(1337,103670001262959567227592760),(1338,16175136961),(1339,1089973376687194247),(1340,13651153631026661179442),(1341,6973711533059362496566),(1342,4464580488031405129753),(1343,102266461053066),(1344,175930249584699),(1345,4612231017210325770269),(1346,1116976274834137143),(1347,9298276038911934242894),(1348,16644685944),(1349,76171218835662161023672476),(1350,87421510336535),(1351,13893189791),(1352,599232802892935526924194168989),(1353,1013430876934234265),(1354,74961665682618988334882871),(1355,16107962574),(1356,175929981149239),(1357,16107815009),(1358,5111783787408689523997073242390722),(1359,9529810983),(1360,7084369466306188484638),(1361,1116999922856960055),(1362,475416732267691820623990079517),(1363,132506654875817),(1364,2398346976349900914710),(1365,2066283061724846440470),(1366,1013430876934512799),(1367,12684992654),(1368,11409891470),(1369,11585073225236054728730),(1370,194069641224223),(1371,414381198799003674),(1372,981871590654828571),(1373,132506990731465),(1374,67706930164301651246252182),(1375,133057014022241),(1376,1085491218274975904),(1377,1013416029702013078),(1378,64986920965243517267132554),(1379,1693481561116835896),(1380,1040455769877454919),(1381,1396207697464320022),(1382,14020088508102268911676),(1383,8855279415932480438384),(1384,1116998272919207993),(1385,932336942758183047),(1386,15101239507),(1387,9335115471767989592245),(1388,131954280882240),(1389,1040449725315760270),(1390,9298167939323516395550),(1391,7084252354570109820987),(1392,1026942225639629000),(1393,8892393559568301957175),(1394,131954281717937),(1395,1117025214578606280),(1396,8412728726839155589314),(1397,8412728717491897098397),(1398,9187505493132019597506),(1399,1116998273120706712),(1400,1026942225236975816),(1401,11437526291493953937430),(1402,8412728729038447247554),(1403,13872496542762007986201),(1404,113643639274792352479641625),(1405,8412728728488423030978),(1406,1103514961828012178),(1407,100616723685511),(1408,1035947225669820618),(1409,626470506182456906985476997296),(1410,136904298913952),(1411,106115020226720),(1412,596756620213925433949422108848),(1413,9150598488137598763160),(1414,1013416029701955726),(1415,126453636219014),(1416,119310837670039),(1417,9335174030106943537182),(1418,157786428899416),(1419,1035941726299537547),(1420,1288077324264357913),(1421,100617461899411),(1422,1292583126337929242),(1423,21139546138),(1424,4611978784842115702810),(1425,819721659748982841),(1426,26296350451642499535708185),(1427,1121520016703504534),(1428,20871110678),(1429,252231819058208790),(1430,8043618172539943247899),(1431,16643981415),(1432,136905372786864),(1433,869298094524833945),(1434,3394610777814538117142),(1435,12987070844371909402653),(1436,138554640236765),(1437,175929981149225),(1438,1288061931101593622),(1439,3579060201952221806617),(1440,1040449725517127830),(1441,12765709902292852490266),(1442,3579082731499056414746),(1443,35063091961364546388115530),(1444,391843957598208031),(1445,130304611581991),(1446,396364601467592726),(1447,3247018808625449877526),(1448,3247018808627060531226),(1449,1085494518957400233),(1450,1139516820946133145),(1451,4612172457769041363000),(1452,4612172457769041354808),(1453,9335079445720152416409),(1454,4612122915974116999197),(1455,65289927304997658451706002),(1456,13893189767),(1457,1121530462130856089),(1458,1040451375120113868),(1459,3394471157979148427290),(1460,1013416031648415897),(1461,1121529364297031849),(1462,23689682970),(1463,136904298954967),(1464,1288077325875011610),(1465,13825703964),(1466,307044495029306091031446962228),(1467,7600923335263932358715),(1468,10588976081698453446681),(1469,58034379909235001332031552),(1470,1121523315976634537),(1471,176477455179807),(1472,9187564043226247004313),(1473,8560329705974331457736),(1474,127008761307271),(1475,1121530463808970968),(1476,1585333595798208599),(1477,12765561280205473407007),(1478,113262583439424),(1479,710635919714376543991970873366),(1480,9150598488137263218840),(1481,1040450275608510671),(1482,136905372827879),(1483,554661820739554943554306932761),(1484,27917541402),(1485,414381199000330266),(1486,98967590600783),(1487,1085494518286508233),(1488,119860660633798),(1489,138554640236748),(1490,62567150454755190760529942),(1491,4612172457219889520669),(1492,37783396492986989851140125),(1493,10552627565394461278322),(1494,8043618185727237677083),(1495,73148535414801652954251378),(1496,544997683224911928),(1497,8892393559566422908984),(1498,1139516820744831129),(1499,9335137992516180656288),(1500,127000640020519),(1501,981886983818403975),(1502,37782879880561336984756250),(1503,109413756493959),(1504,188022327369750),(1505,9298280541963484430557),(1506,4243142982560129671199),(1507,238048629981240),(1508,1035945575932559499),(1509,10552357351062059540511),(1510,7084369463005371957271),(1511,34758794281953104282992662),(1512,7600896314770914394139),(1513,873795096142897298),(1514,9298280541962477576307),(1515,12618117929806504124441),(1516,33853944816845430664478764),(1517,226507516026905),(1518,157788039290905),(1519,1013428124329910414),(1520,127008760471591),(1521,972895731106177177),(1522,127007485984903),(1523,8929206035155875692742),(1524,7707625169460437423101979533148226),(1525,1085494518957547718),(1526,1085494518957662409),(1527,132506990485703),(1528,1819510327235371014),(1529,13825998912),(1530,9298248986524824862834),(1531,127008761258150),(1532,123709823836313),(1533,157236001693727),(1534,3579078226248617910301),(1535,1135043461982617789),(1536,1585335794821431325),(1537,1040450275608019079),(1538,1089975025887764626),(1539,5132066196709630052102306700738752),(1540,123709823656093),(1541,106115020071065),(1542,73148535414792857733742730),(1543,73148535500378296238399647),(1544,8929264566005763760242),(1545,9187505488733838868674),(1546,1121523315976560841),(1547,1747451637511389250),(1548,623997044361412295409798979800),(1549,132503701921934),(1550,1139547610493149365),(1551,139103322202328),(1552,10551947470167238500377),(1553,842273746773524627),(1554,9187573047676252905653),(1555,9150296712869919252510),(1556,554652149554246349471216975898),(1557,562999985562935327),(1558,8412728727938734293186),(1559,4612122917624928018491),(1560,75264524642054433703206971),(1561,10551947467966604615705),(1562,106115422945453),(1563,16107913306),(1564,124829228345221518832894039),(1565,66497856824778177679360139),(1566,1044962122311327951),(1567,6899906541816393212058),(1568,1040451924875927757),(1569,1121515068766748853),(1570,227052842377241),(1571,120410416398475),(1572,103375185313602399407587406),(1573,14698537099),(1574,14020088512500852293692),(1575,93696068076206599713513494),(1576,1035941725963894943),(1577,36272091640008665385680948),(1578,7932964726946336424000),(1579,138554640236747),(1580,9187564043225576104141),(1581,14020088509750865256508),(1582,1089987120515678387),(1583,1117015867454570701),(1584,932353985255563403),(1585,8892366571509669748870),(1586,981902930159960265),(1587,5050916747929848845424482624012482),(1588,851282596369686674),(1589,1035926881885814886),(1590,1085497268072095913),(1591,8117409665079062012051),(1592,9187564043226314367183),(1593,66499000698578623949652111),(1594,544759813907237043329574289551),(1595,37783174906860530037088278),(1596,1040455772629557383),(1597,1089990971155439762),(1598,73147612708256062948851738),(1599,1040449725315375251),(1600,80273610948687),(1601,1121523315305160857),(1602,12618090910408166268950),(1603,12618090910408166268998),(1604,37783396492985339442855992),(1605,8966090515553747280019),(1606,4243161012903637934102),(1607,4243161012903637934105),(1608,544971291120312342),(1609,824246703410593939),(1610,27808651550416138681237526),(1611,544983388030165023),(1612,74961702832842558533795992),(1613,1049465169229775018),(1614,130304208887976),(1615,1139547609419415733),(1616,10552375365460568563734),(1617,864778549965537344),(1618,1558357077675171922),(1619,1121523865262686420),(1620,475417337985142373782020735040),(1621,1026944423991443598),(1622,69823436044572409724002442),(1623,13624508557),(1624,12765561280206010277917),(1625,116009685147786),(1626,113261912268854),(1627,123159128227894),(1628,972895730905047175),(1629,131956429209654),(1630,13825916982),(1631,6715331001493094449206),(1632,1013428126947156118),(1633,113259496685702),(1634,563003285641371677),(1635,76171514204273961841918163),(1636,1116992773347090489),(1637,175926223003677),(1638,9297978754048064987190),(1639,14020088505352482938909),(1640,12482895930),(1641,35738154688538),(1642,1080992018774851769),(1643,73147096199421999081406490),(1644,8412728729037172129949),(1645,8412728726288393060509),(1646,1049465169229701254),(1647,127005405470855),(1648,13651153631026661310546),(1649,131956429013022),(1650,132506721771663),(1651,12214657078),(1652,3579078226249758760989),(1653,571996609764109550677930729494),(1654,8892204447968384860294),(1655,1085471426595913897),(1656,13825949754),(1657,132502762373262),(1658,986375739837407374),(1659,113813011087499),(1660,981904030141407378),(1661,1035927981263011974),(1662,126035128903319903525101618),(1663,102265722617994),(1664,1288112510515535901),(1665,139102113857707),(1666,1121515066753458342),(1667,873796744135131270),(1668,8486340043503045820550),(1669,986402131136471195),(1670,113810125013131),(1671,102265722724494),(1672,83017490432031),(1673,19194372127),(1674,968375087236817043),(1675,8265006121920630620221),(1676,131956429406304),(1677,136905372786881),(1678,127005942538390),(1679,873778601589293190),(1680,13893132447),(1681,118211392823431),(1682,72846045520812488954937486),(1683,64987400589598832328958091),(1684,118211393011851),(1685,968374535870169227),(1686,127007485845639),(1687,968376734960574611),(1688,1040455773166624934),(1689,111829918476942290041921591),(1690,15369437304),(1691,11437499272096421175334),(1692,74962330121229603585056975),(1693,1040455773166624939),(1694,1044962121573064870),(1695,73148535468849246529241202),(1696,127008760782983),(1697,73148535455338447915335766),(1698,133055940280433),(1699,1585335794821455960),(1700,157234122448925),(1701,932345738851205267),(1702,963870386017198219),(1703,1121528813870096557),(1704,1135039611141693582),(1705,1121528813870399654),(1706,121510666264714),(1707,1049465171377447046),(1708,126458401448087),(1709,131950925586503),(1710,102815478538382),(1711,136905372827849),(1712,6899906537418346700947),(1713,12617969311018801094687),(1714,869295894964723865),(1715,8855274911783164182555),(1716,9187564043223428407462),(1717,131956429291584),(1718,113810863341703),(1719,96719895442927891903873054),(1720,1089970077414260850),(1721,1026926829993599118),(1722,824242854582894622),(1723,1049440979571277993),(1724,1026919682899542184),(1725,837768498281513018),(1726,87971601760391),(1727,87971601784967),(1728,986376289995923603),(1729,34760196392146838867107869),(1730,963857191877664907),(1731,56826413423925238221193362),(1732,810742502202261534),(1733,1089958531535413362),(1734,864790096045736000),(1735,7084391996402309595200),(1736,73449327915563028776607808),(1737,103916399624358),(1738,842260551761551502),(1739,873797844183695503),(1740,15503843463),(1741,8892204436974610931858),(1742,123159128309824),(1743,123709823377561),(1744,1116998273120755879),(1745,8523413693231168536710),(1746,824250002012627091),(1747,1134992875118633051),(1748,995415378779332754),(1749,87971601817739),(1750,133054732320865),(1751,599221316658600459073775435890),(1752,16980517037),(1753,87421510402183),(1754,1292624905967648790),(1755,1089998115497713778),(1756,8929093428119875035250),(1757,1013397337601654926),(1758,1080977170065604742),(1759,1139547611097399374),(1760,106115221528733),(1761,106394770402113085169139809),(1762,132502762283147),(1763,37783396492987538466111544),(1764,9150648038178524889256),(1765,8265123232005697019962),(1766,968361891486474387),(1767,118208171556999),(1769,15033253967),(1770,11812429963),(1771,138553499172988),(1772,7932924197847889428614),(1773,118209782366343),(1774,75264155684704447117074579),(1775,73148535446330701119840422),(1776,75264524637588223780389046),(1777,73146838206245638688153714),(1778,927825093706129432),(1779,23689961528),(1780,562982392370028573),(1781,56826413423925238221193367),(1782,8929215042348351627343),(1783,6899802946929194852494),(1784,1008886590141939825),(1785,103916399698089),(1786,121507578749066),(1787,752189109372567687),(1788,8928922272640055427186),(1789,968380033428308121),(1790,13825294433),(1791,623996741502664501104538255512),(1792,1121502421899878560),(1793,12765556771658043711519),(1794,127008761053319),(1795,1044962120163614886),(1796,11812397191),(1797,1085466478122352670),(1798,15436283928),(1799,118761685672083),(1800,1121528813870399659),(1801,828762948696940715),(1802,12483764393),(1803,1139516821147680944),(1804,1121528814205984944),(1805,113260301656094),(1806,136905372336297),(1807,36574249186331140179812377),(1808,15436333086),(1809,1878051626175143962),(1810,1445706061947576346),(1811,1117024664621359272),(1812,131957033476281),(1813,9335174027362191507637),(1814,9150634525732052992160),(1815,136904701657257),(1816,569519219266552934985998286982),(1817,113260167520284),(1818,34760011924705551143452694),(1819,9150422813659485626426),(1820,9150404799260976144438),(1821,118761685573767),(1822,132503836164269),(1823,10588822942266880737311),(1824,1117024664487215239),(1825,1117015863091470423),(1826,1121502422637977753),(1827,13892837451),(1828,8080547694432385982598),(1829,1117015867252736089),(1830,136354475917432),(1831,12765709902292852555850),(1832,846816881224440323224990384150),(1833,69521278372141445292310662),(1834,1008923974476578905),(1835,8929233021562488823895),(1836,47690963288648238662525983693063143450),(1837,846816880043695580120248672326),(1838,11812520075),(1839,9150666051479267647654),(1840,10469908508),(1841,1589839392301080632),(1842,75264524642111064458494120),(1843,9150670554528602513606),(1844,15637749902),(1845,64986920857142280856879238),(1846,8597218683924583137414),(1847,981898531710288010),(1848,16242311282),(1849,1121514518809747640),(1850,1121522216330772632),(1851,6161928673233353097294),(1852,1040455773166624945),(1853,123709756276893),(1855,309521584070549423609117614102),(1856,1008925627905581208),(1857,128106460790951),(1858,8486511163792654278743),(1859,391848905736118303),(1860,5030488237823707492897856671940662),(1861,130304611582118),(1862,8412728729037641613454),(1863,86869069742110),(1864,1013410532143898771),(1865,10552627595080738160666),(1866,601696894284350885131875041344),(1867,16175112368),(1868,238050374574109),(1869,599232500292500697545736077446),(1870,132503634837670),(1871,614086269458946160840778915898),(1872,8412584596256037601441),(1873,4464634536726975143992),(1874,1094475325906346131),(1875,569518312424582741825109966982),(1876,8264843959346414444571),(1877,65894390138245978464043143),(1878,127008761233591),(1879,127005874790471),(1880,15436316700),(1881,37783396492990288788676637),(1882,842264400454926478),(1884,1121530463808970936),(1885,7158160946752423837834),(1886,136904768463029),(1887,113809252540446),(1888,3210102802479893921814),(1890,1116991675178483832),(1891,34759827313132582266462237),(1892,8929174493463661822102),(1893,9298122849998177460310),(1894,8043465012764586795031),(1895,8929264580849573486751),(1896,138554640236685),(1897,34759827313132582266462234),(1898,8412553067759641428140),(1899,16108011632),(1900,1067472972347433158),(1901,8043492070650799120522),(1902,6715326496793754263686),(1903,34760196392146838866862102),(1904,132504104665149),(1905,37783211917454912755327005),(1906,130305819631788),(1907,15827824379233628250182),(1908,8412584596256037666984),(1910,12765664862997775466522),(1911,68917073748281861346967709),(1912,133054732320881),(1914,9150666051479267631272),(1915,8412557571359201657000),(1916,1026919682631073959),(1918,391858252256043039),(1919,9298249016208954138736),(1920,9150566931049000927325),(1923,9150404784419448447030),(1924,136902151209129),(1925,9150548930945954291766),(1926,9335137963375833579550),(1927,113811937132715),(1928,34758831188952601950732314),(1929,68915671629080378624761991),(1931,85222285762590),(1932,990910675881295902),(1933,1139534415279677597),(1935,72846193189352766977687718),(1936,132504909906093),(1937,139104127557848),(1938,6936818046012461760659),(1939,132506721804455),(1941,127005942538418),(1942,1597518),(1943,968380033428299918),(1945,75264524642109967228846280),(1946,127006546411689),(1947,8080547705428643233947),(1948,9298280542513306992820),(1949,9298280542513239957673),(1950,1013416031379914905),(1951,7158160953350030549130),(1952,9187577554575019221164),(1953,1040449723772100767),(1954,11437499272096421175318),(1955,1121521114201645228),(1956,123709554942109),(1957,1117020814585495711),(1958,810742502202212376),(1959,98967590600810),(1960,1026919682631098536),(1961,927840490828922958),(1962,828762948898177171),(1965,15436562490),(1966,837766299258249351),(1967,409872651033993247),(1968,1974501),(1969,940872213068901052624753360980),(1970,12765664863547799822362),(1971,15436824666),(1973,9187527987483609186358),(1974,963853886832238615),(1976,9150512907648506642489),(1977,7896044219949998620695),(1978,963870386016215063),(1979,11437373169657520111647),(1980,10551803352778528759833),(1981,74962366951659658565591218),(1982,391848905400434713),(1983,1441187618913443865),(1984,1324114368224616471),(1985,13873000948669119651865),(1987,11807051219840440688696),(1988,123708548309145),(1989,9187573055923462529205),(1990,37783175050993312446734358),(1991,711652309847171095),(1992,10201194520),(1993,1013416029702013070),(1994,13825671192),(1995,1139547609419391129),(1996,29319808829440772280672285),(1997,12618469225971206258775),(1998,15053106169082507141186),(1999,6863017558368784269427),(2000,9150666051479267491982),(2001,188572083085343),(2002,7158165463545855164550),(2003,8855279414832968810608),(2005,16644882552),(2008,8855419025868774957083),(2009,1751956332824813574),(2010,113811266027659),(2011,8523413693231168536719),(2012,1040455771018838151),(2013,11584825526706189361181),(2014,123314123386405015691821122),(2015,12618009843414642122777),(2016,8043708243427744768027),(2017,1121529912375124149),(2018,139103321694361),(2019,9298244508217052111015),(2020,11812552743),(2021,173181470515259),(2022,1121529913448865973),(2023,206716307021912),(2024,173179188764703),(2025,1121528813870317752),(2026,10552627581337849446487),(2027,113810124005399),(2028,8043744286519219970071),(2029,8855419042361449373723),(2030,968387730009677963),(2031,76167713706561583562072155),(2032,15436791894),(2034,12765583798204147130397),(2035,1562782060006227994),(2036,132506654736553),(2037,544983388365512729),(2038,927827291252809756),(2040,1121529912375025817),(2041,113643491624268673533354039),(2042,8855446079355061403737),(2043,6973711525362110013470),(2045,127007485935751),(2046,9150512902143969075257),(2047,74960116241692341310070841),(2048,1080962878159519856),(2049,1135026959979126877),(2050,123157852455002),(2051,1139547611097522381),(2052,37783174879836731571675161),(2054,1085495066498539680),(2055,1026919682966642856),(2056,132506654687401),(2057,11437733490063571353655),(2058,4612167953620597465117),(2059,869262905857409130),(2060,12654984380961251581974),(2062,284752808613717738307371589654),(2063,12987624833859011223644),(2064,139104395731117),(2065,9150512885652569923662),(2066,1117005967486885977),(2067,9150566947541339070491),(2068,1139547609419407541),(2069,284752808613717738307371589657),(2070,11585118260681968443421),(2071,9298275991627162722397),(2072,9298239962829606887517),(2074,9187564044324550647967),(2077,139101912785034),(2078,127007485780103),(2079,34759975017706603835285526),(2080,132504910127280),(2082,9150593986187239162008),(2083,63475689917244338323857497),(2084,599232802117798418224710410263),(2085,10552627598931646464114),(2086,1040450275608486038),(2087,8892312542059848843440),(2088,8892371094903123992752),(2089,1139540462862303349),(2090,188030850195478),(2092,132504104665261),(2093,599235825318070393513273925687),(2095,10478165015064549482525),(2096,10478313634404088897565),(2098,8855401009271242760281),(2099,76473487400251488270745714),(2100,8929309626191024423026),(2101,1040449725315408011),(2102,8043618171440365453455),(2103,9150427321111833264248),(2104,12618662935181008764995),(2105,7626810007715158032282968411471928),(2107,16174817385),(2108,15436611648),(2109,9150548933144977547322),(2110,16241279089),(2111,9150454359204419666040),(2112,8929093430319905046642),(2114,963853891262038105),(2115,8486484144393913065499),(2117,136355549855864),(2118,7158178974346951868550),(2119,1589819052812550166),(2120,16108011726),(2121,10201391128),(2122,127005942538416),(2123,86447125258922849435795543),(2124,16913318012),(2125,136354877866091),(2126,292764215704543257),(2127,4464404830053416034326),(2128,113810192195731),(2130,6899884019420209823886),(2131,8486479672687170011270)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577747 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3746749904902a5 0xf44468221157d 0xf601e8d44957f 0x28c70c8b4b0f69) (w 0x51c14a874705ae 0x39640d581a51b82 0xb740308e930f16 0x2afc01487df18fa)) (q (w 0xb5a5a5c03d117a 0x37040a381f91c32 0x1e2a6a2c0290356 0x35c46e88b0702da) (w 0x84c0dc8d451cb2 0x1f7c63e8b4b042a 0xf445e8abf0052 0x2abc3238e92807b))) (q (q (w 0x2c1c17483370d2a 0x1da45fa830f06aa 0x31f430c82dd007a 0xf666b873d157e) (w 0x3a4c19bc4c30429 0x20f432389e90e7a 0xba434a868f0d36 0x20f6053886c8987)) (q (w 0x1cf42ba85271741 0x168474e860d13d2 0x2b8c3ef4abf8b3e 0x17741318f2b1186) (w 0x18d439e85c104d2 0x139455d873c95c7 0x206441f88a115c6 0x87c10d8d710442)))) (q (q (q (w 0xe047df87469577 0x219435f8d8b111a 0x232c4ca8dd10f16 0x21b482d83450d36) (w 0x1cf436a8c3d0fbe 0x2aec2cb85750a0a 0x88440c8a0b13d2 0xb7426182fd157e)) (q (w 0x18d201ec03d118a 0x6946bb44c389ca 0x282e01e8e7090cb 0x21fa55dc2c1051d) (w 0xaf46f14b4b8c1a 0x3046608873c98fb 0x1d1c3ef8c7d1a39 0x31f605080a50162))) (q (q (w 0x117c46182c71fa5 0x335e27784591cae 0x35926a2c25d1349 0x1347374d658442) (w 0x3f526bbc9f307c2 0x5dc3704de39372 0x308e0e08c229cb3 0x39be10a8e8307c5)) (q (w 0xf7c28c83cb08f5 0x1b2a73ece8319ba 0x782749cbe50842 0x21b466b8bfd1696) (w 0x85c1108e791032 0x160c0308db7117a 0x141445b89e90e7a 0x206441e898883c3))))) (q (q (q (q (w 0x8840d987df1cf2 0x18445e82171402 0x22dc4f4873d0b06 0x1b345a1483d8a0a) (w 0x20f43a346cd9502 0x7843b48d8b107b 0xf8a0f0ca0b03ba 0x1844ea8121175e)) (q (w 0x63c4e789e90e7a 0x362c7678d4c9417 0x27547ee81050ed2 0x282c3fe81e101fe) (w 0x21fa5a5c73d13d2 0x1843658b4b1a7e 0x27a44ea895b0e7a 0x282c3fe81e101fe))) (q (q (w 0x2dc53f883c92b7 0x27a44ea895b001a 0x282c3fe81e101fe 0x70437788bc83c3) (w 0x85445b873d0b06 0x7866d681e100c2 0x38241ec2a520d1 0x16402681c115b6)) (q (w 0x256e5f2800d1cba 0x50426880eb173d 0x2340fa81f70292 0x21fc4ad86cb03d6) (w 0xf4080810d0ed2 0x20fc450818f0ffa 0x1cf45f281e10f16 0x22dc2c188bd13d2)))) (q (q (q (w 0x14fc2d1495b83ba 0x4340a4887f09a2 0xf40fa81f903ee 0x20fc45087fd03d6) (w 0x28a443641f783ba 0x21fc69d88c3096a 0x18544628b310fbe 0x304411e860f134a)) (q (w 0x7843c5808d03ee 0x141445b8583117a 0x1cf45f286cb12b6 0x2c44f141f793d2) (w 0x21fc69d810310da 0x27a428281e10f16 0x423c59b45a38e7a 0x3a4c43680b119ae))) (q (q (w 0xfcc26088c30b46 0x20c4628b310fbe 0x8f4047860f134a 0x22f40f0878b1822) (w 0x1b2c4ad88b70b06 0x1da44f4873d17ca 0x40401e45a383ee 0x7dc3b485a30ffa)) (q (w 0x160c45e81e10f16 0x27a446881dd116e 0x22f419b89e883ef 0xcde39e88b70b06) (w 0x3ab42978f830fbd 0x133c331838111c2 0x230c19b820d02ae 0x13bc72b80a51662)))))) (q (q (q (q (q (w 0x22f428281e10f16 0x1cf43a388b70b06 0xcdc69d886c866f 0x27a439e850503ee) (w 0x1a2441e827e83ef 0x1e2c05189390cc6 0xca4017433783c2 0xd5c2cf8ee90c56)) (q (w 0x3ddc40c829506a2 0x7843c588a11fe6 0x167a017c68911c2 0x198c017886d1cfa) (w 0x1b2c0d9883f1142 0x14d40e087df17ca 0x21b47499050805f 0x7840178fd51756))) (q (q (w 0x1d1c59888c3125e 0x3ed40d987df066e 0x22f439e82110382 0xbe4f488b70b06) (w 0x378c22f80b11325 0x30f4295886d0702 0x1f7c0f0878b005e 0x2cc446182110382)) (q (w 0x1cf445b8583117a 0x7dc017c50513d2 0x231466b8d4683ef 0x4ac3078c1110fe) (w 0xbc0ee803d0ffa 0x232c36c8c7f10da 0x1f44d287df1ba2 0x37545f286cb00ee)))) (q (q (q (w 0x1e2c39e81f701fe 0x22dc2c188bd03c2 0x39e4825402f93d2 0x199c1a282951a3a) (w 0x7846a386e30d46 0x206439e89e90a0a 0x22dc2c188bd0442 0x335c6a141f7805e)) (q (w 0x1cf46db89e908b2 0x22dc2c188bd005e 0x168e1058d30866f 0x20f6331898f1241) (w 0x183c43f81f71189 0x7de0c783370c2a 0xc144e384bd182d 0x27a441e8156866f))) (q (q (w 0x22dc2c188bd19ae 0xbc6db81ab18fa 0x21fe39e81e10f16 0x12bc57185970a5d) (w 0x231422284f30702 0xbf4182898f0db2 0x55c4a686631196 0x335c63e887f0416)) (q (w 0x6ac28281e10f16 0x88440c873d1b6e 0xbc45b8583117a 0x21b20f0c1f70ffa) (w 0x27a439e81e11cf2 0x27a2017c02f0a0a 0x786282886d1cf2 0x21b42828c3d1de1))))) (q (q (q (q (w 0x11d471341f7917a 0x22f46f688588a5f 0x20fc30685cb12f6 0x183c432852f1142) (w 0x223443681f703c2 0x13467b4859805e 0x21641c785191f6a 0x20fc0fb88650a5e)) (q (w 0x1414702886d0c1e 0x7de0f0802f111a 0x22340f08b0309e9 0x7dc450883f005e) (w 0x14bc4f58ae88a5f 0x223441f88a103ee 0x7de0f0886d005e 0x167c1e5890913d1))) (q (q (w 0x78441f88a115d2 0x13d4436802f111a 0x13ea297c02f111a 0x10b4229818f17ea) (w 0x6742e5837f19b2 0x228429782a10f62 0x21b4017888d107e 0x78673881f703c2)) (q (w 0xd5c4af8df305ad 0x7de0148355160e 0x14be1938bf5160d 0x7bc01c83c103c5) (w 0x1a6c4b68863093a 0x425c73741e39502 0x27a446588bd0b42 0x7847bf869b0b06)))) (q (q (q (w 0x1da20f7c7df116e 0x22844658b3d10c2 0xf06017888d107e 0xa7c4618b810e39) (w 0xf0434d8935052a 0x1f7c05881ef0e8e 0x22dc0f0802f111a 0x285c38e41ef860a)) (q (w 0x7041088e5d03d6 0x7be16e88b703de 0xf0614f906720b5 0x7bc46282dd157d) (w 0x1f7a0f7d07d117a 0x28843658c23192e 0x7bc3fe818f17ca 0x27a40f08b311186))) (q (q (w 0x5a20f7c8b70e3a 0x172e0c789cf130e 0x22346dd8f7d0e8d 0x37546fc47b1805e) (w 0x1da44e9874690b3 0x21640b2856702e6 0x172c3fe87b10142 0x784017888d041a)) (q (w 0x70c0d981ef0f16 0x21664dc89e88f63 0x1ec60f7878b0f62 0x16c432c0611b45) (w 0x78421f87b1042a 0x1ec60f7878b0a0a 0x1f7c0e08927181d 0x10fc0f7878b0f62))))))) (q (q (q (q (q (q (w 0x58a0f7c50503c2 0x7d40f5818f0242 0x8541088e5d13da 0xbc446817506aa) (w 0x21620c7c1ef1032 0x63c0dc8d7103ea 0x22340ba8355160e 0x63e0f78819005e)) (q (w 0x3a840bd852f1b5d 0x2234450835706a2 0x191c7ea452f805e 0x14bc14a8f770d16) (w 0x63c3c581b30372 0x206401487df03c2 0x2a9c84047b183de 0x243438e835503d6))) (q (q (w 0x7bc40c88b702f6 0x3974108802f111a 0x19dc0da48598f62 0x8d401080310d06) (w 0x2f5c231806d088a 0xb74461874704a2 0x7ac1658db91ae2 0x397410885171142)) (q (w 0x2c413e8f77131e 0x198c34487df0f16 0x78401487b11faa 0x7bc40c852f031e) (w 0x14b44bd8cd48063 0x2fd4080803d17ee 0x7d40f283550ffa 0x20fc450852f0062)))) (q (q (q (w 0x22340f788190a0a 0x7740c7878b005e 0x21643b487b10422 0x69460881ea8063) (w 0x1ec472e8211034e 0x14bc14a8030807b 0xc60f78819007a 0x1c7201ec0611955)) (q (w 0x1b645b80310442 0x27a20c7c91512ad 0xbc44688a1007a 0x343460687de807b) (w 0x116422280a1014e 0x25ec34d84f5132a 0x172c3fe8bf51996 0x1afc69683810712))) (q (q (w 0x20fc45089e900c2 0x1da4036881903c2 0xf40b9874702de 0x286201ec02f111a) (w 0x206418a88c50782 0x22dc2c188bd00da 0xc46db81ab18fa 0x1da401e878b03c2)) (q (w 0x31f40368819129a 0x1e2c0f08db70356 0x55a0f7c031007a 0x147c3a343c19196) (w 0xbc44681ef02f2 0x6ac63e806d1032 0x1e2c0f080311b6e 0x25643a3403d807a))))) (q (q (q (q (w 0x1b2c7aa8b1b052a 0x2fdc2cb88c30de6 0x70436a8c791ad2 0x27a445e803d0fbe) (w 0x78421f85831b6e 0x206401888b70a0a 0x354c5c8403d80da 0x10fc017888d0e3a)) (q (w 0x2fdc01e88b703c2 0x1b2a0f7c5050382 0x7bc6db8b1b0de6 0x7045fb89e918f2) (w 0xc428281e1087e 0x16043dd88c283c3 0x13e422c85cd153a 0x22f40d584fb176e))) (q (q (w 0x22842c18db713d2 0x22dc017888d107e 0xf403688190062 0xd4a017c1e10fbe) (w 0x1cf2018c2c51d7a 0x15d4573402f805e 0xf64267403d86e6 0x38140ec8e9480db)) (q (w 0x70401490950422 0x7be489880a83c3 0x14140e0859f1cbd 0x160c4a4452fa12a) (w 0x9cc29785cb8bda 0xa428288150a2e 0x14be0e082091d16 0x13433bc3e117e5)))) (q (q (q (w 0xa40e0852f19fe 0x7bc40e452f85ee 0x1cbc307861508c6 0xad415988091036) (w 0x20140f48d8f158a 0x2bba0f7c2950052 0xa40f581a10172 0x13402286768d07)) (q (w 0x1b240f788050d06 0x14bc4d28f2b0056 0xbc2828ead0702 0x172a0f7c0290382) (w 0x141440a851704e6 0x2e320f7c1ef0052 0x7bc500881500b2 0x3fac3ba452f8052))) (q (q (w 0x2e406488090e5e 0x363429781a3019a 0x201440d85550436 0x7041088ead0702) (w 0x7bc2828fb9046e 0x145c13985cb0052 0x14be0148505102a 0x19e42e5c583102d)) (q (w 0x14bc68e89a504ba 0x70440881ef0422 0x20520f7c029102a 0x3992297c0290b06) (w 0x19de7c582bf0d4e 0x118c2fb8eaf0889 0x14bc40b86771036 0x55c33188e1131e)))))) (q (q (q (q (q (w 0x28405c82950e5e 0x27c4d28f2b1012 0x1643ba879b048a 0xa4408806100be) (w 0x40543aa409f83de 0xe1440e880b0076 0xacc6c2860b0c22 0x184c00786f504ce)) (q (w 0x10bc0318e5d0436 0x8c40388110eea 0xa46c8452f8052 0x19e42dd81e08cef) (w 0x76429789a504ba 0x19dc04f88151022 0x78601481c103de 0x184401d84f501ed))) (q (q (w 0x26946c28b11070a 0x8ec37a82670566 0x397410d8613001e 0x27fc01380631406) (w 0x10bc3ba881103c2 0x27c0e081ef0cee 0x8ec33c40278052 0x9c01dcf2b212a)) (q (w 0x2b6401481ef1022 0x9e014809f100e 0x341c1f588d1100d 0x7544ff8f2b177e) (w 0x205c11381cf03ae 0x85450081f3100a 0x27e01481c1004e 0x1456d8a8f01b1)))) (q (q (q (w 0xacc5f9804d001a 0x8ec4d288110076 0x7cc04f821f1b1a 0x70401382151402) (w 0x33fa04fc02903de 0x704013809f0c26 0x14142d1402783de 0x141469c905113c2)) (q (w 0x24241d784750b4a 0x1ccc57487351c1a 0xaac394409f8e7e 0x3de39a861305da) (w 0x8843978ad11765 0x3dc2c1874520a2 0xebc1e5809f005e 0x1d0c70689090762))) (q (q (w 0x11d43a48ae908b2 0x27e39f87330e6a 0x27a07bc2210e5d 0x184401741cf9f22) (w 0x7ce17e905283c3 0xe1618284bb0f05 0xba297c17b0e45 0x243c39445a38c26)) (q (w 0x140c21c45bb9916 0x884547817e8873 0x103e20787128c23 0x103c5f38a3315e9) (w 0x103e27a8451085a 0x168407bca8301ed 0x275c6c9872c8cef 0x42543958ad10e9e))))) (q (q (q (q (w 0x1c6c47085f3052a 0x3dc2cf85690c3a 0x170c33b85350a4e 0x1c4c0178c190e92) (w 0x336457a87230e72 0x13d4257840f071a 0x73c706874b0e7e 0x8a479540f78e66)) (q (w 0x13c47485ba881f 0x3dc27a897b0996 0x16ee0e787330e7e 0x25ec5f3839f148d) (w 0x73c27a84cb0b76 0xa0c07b87330e7e 0x1d0a07bc1cf01ee 0xa0e3a281cf8b06))) (q (q (w 0xc142f540f781ee 0x17ae08787288b77 0x19de25884b31375 0x2a5a305c60b005d) (w 0x29c3ee46c982ea 0x132c35c46cb8e8a 0x1ce423188808d73 0x1c76222844707f6)) (q (w 0x222c36589190485 0x1c8e0bd87648487 0x1374399c5750c69 0x1d1e05180f68e7b) (w 0x54a3b4c0a30e59 0xe7c7334783971e 0x8bc595439f8aa6 0x1ec61fd88fa8f17)))) (q (q (q (w 0xd6c1af8efd0eed 0xc1c11682e68f77 0xc1e12e8350845b 0x723a3c7471ed9) (w 0x1f7e22c8475190a 0x16823feca411515 0x160c7a745718ae2 0x87418b8809a002)) (q (w 0x12a44ab48198432 0x3d4c254c4f900c2 0x37fa41fd00107d6 0xd4c41f82c50c2a) (w 0x206610e82191032 0x20fe808907f13ad 0xfec77683a51159 0x2dc433089db0b46))) (q (q (w 0x269443787e10162 0x220459788b118fe 0x1f4090812b0f1a 0x1b9242cc0ff00ee) (w 0x2912436cffb122a 0x126243fcd6d005a 0x188431185a70ab2 0x1a74780896d1356)) (q (w 0x3ffc1a1831f0d36 0x41fc40d82fd155e 0x55c3c6488d9102 0x223401748a180c2) (w 0x9fc45c86150c26 0x1a6c46389810502 0x6cc76283430642 0x206c17e8217155e)))))))) (q (q (q (q (q (q (q (w 0x1e32190c7e120fe 0xc84446c061129a 0xc8683f881b05fa 0x2234456ca011f55) (w 0xbf483f881b0642 0x216412082fa8643 0x22b402c805f0dca 0x86c7e4488d8642)) (q (w 0x160c34488bf0502 0x21ba456c8a10cc6 0x6cc5a083810f62 0x22b410b8cfb07c6) (w 0x20411e80791d8a 0xbc45c888d0fc2 0x220417d82290c26 0x12623d8c3210c2a))) (q (q (w 0x16b42d7861b0ac2 0x206c437834307f6 0x160c45f883f1cf2 0x260436886f70d36) (w 0x6cc140868b0d0e 0x1c647da8b1704ba 0x210c3d886e51b0e 0x141445c888d0fc2)) (q (w 0xbec1148613005e 0x1854440860f118e 0x2f4a190c87f0642 0xb442188590f9e) (w 0x82c4368cfb0642 0xc8442c8bd3111a 0x18c410b45ad9086 0xc8442c85ad1ada)))) (q (q (q (w 0x84410f908a8643 0x210c10881d71c0e 0x74c2d089248b5b 0x2ac42d681b90416) (w 0x21bc05883208b5b 0x2c4328886e8c63 0x1f842c188bf0642 0x18542d682ef1e56)) (q (w 0x22c430985051172 0x2d0431847b1965e 0xbec3f08d070102 0x2cbc45887b11e4a) (w 0x3400385ad1086 0x2d24437463190b2 0xb4c10c86011682 0x20411e87e11d8a))) (q (q (w 0x210c11482411a0e 0x1ec614a800d000e 0x3b1416981fb05c5 0x1ec417d907f04ca) (w 0x22e442c85ad0c62 0x5a4050832083f7 0x16b40fd878d00c2 0x21fc37241fb90b2)) (q (w 0xb8e2c188be85a7 0xf8c74183e118ae 0x16410b909b0382 0x7ec30788b905a6) (w 0xaf41598f5083f7 0x1f843a482410516 0x28445280b1014a 0x21bc698909a8483))))) (q (q (q (q (w 0x16402f86e50482 0x834416878d03ca 0x7ec45c86130a0a 0xf2c77242419512) (w 0xfec219428b8b3e 0x1854698886f1102 0x160c45f828b005e 0x141445c85891162)) (q (w 0x794104820d0c26 0x2284331898f03f6 0x31ba120ca890482 0xc7c04981411bea) (w 0x20520a0c1ab022e 0x137435c428b8b96 0x3c421a8270857b 0x1a9c1da8e6485a7))) (q (q (w 0x276c4d583408643 0xed67d184448683 0x1dca219c4590885 0x10d63ba878f126a) (w 0x3b8a26ec2210ae1 0xc14173457187f6 0x8ec01745ad821a 0x17662ec802e8477)) (q (w 0x178a2dfc5bf005d 0x16942f445e38b4a 0x14162d285048bd3 0x106a125c5a50495) (w 0x1034017441b8b4a 0x10562d28414881b 0x107220cc5a50831 0x104c017441d8b4a)))) (q (q (q (w 0x184e2d286168827 0x1792127c5a5049d 0x169412445e58b4a 0x175e2eb802e8493) (w 0xba122c245005d 0x169460c447f88fe 0x17162d285c48c2f 0x1292318c5a50cf5)) (q (w 0x169477f44a58b4a 0x1ae62d288a88cf7 0x3cea3d8c5a51d9d 0x175401747cf8b4a) (w 0x20fe4e2802e8bab 0x34e242cc5a520e5 0x16942f3486d8b4a 0x21fe2d290708bcf))) (q (q (w 0xba380c5a50e01 0x1694764488d9ef6 0x22962d28e9a9143 0x14e2020c5a50081) (w 0x13c01745398b4a 0x22a62d28c04809f 0x2a1a429c853005d 0x16945b548ad8b4a)) (q (w 0x22de2d28cc69163 0x2bf245ecfc3005d 0x3f3401748c38b4a 0x23ee7c5802e918b) (w 0x31ea487c5a51e71 0x309401749218b4a 0xbb6176802e924f 0x29da389c713005d)))))) (q (q (q (q (q (w 0x169460749498b4a 0x115e22b802e92b3 0x377a4adc5a518b9 0x3a9401749878b4a) (w 0x27162d28a909327 0xba0f7c5a503dd 0x10e4017403b8076 0xdc62d283708873)) (q (w 0xba169c5a505a5 0x3fc401743218642 0x16963fa87fa805f 0x540038c130a31) (w 0x16c75547f5801a 0x27a60b68daa93a7 0x1c75a802d0edd 0x2b5420d476f81a2))) (q (q (w 0x1dbe02d876e93db 0x3ba2393c727111d 0x282e1108e9719de 0x14f416581e51935) (w 0x28a61108e970052 0x28ce21d802509c5 0x29d451486151e96 0x13740ba8a0b13ae)) (q (w 0x39aa505c60f0442 0x348403089d5162e 0xa454b8a298ede 0x21b454b4a459416) (w 0x282c2d18505148a 0x1846978dbc948b 0x29147c9817500aa 0x2c12522ca0b0ede)))) (q (q (q (w 0x282c5228a9702ea 0x1844f08a289417 0x330a505c0291416 0x1dbc0928a2986fa) (w 0x282e5058a458242 0xdf453bc58b0f45 0x29fe3b780170ede 0x17ca4a8c29f12a1)) (q (w 0x27540ed4a87946e 0x381a545ca450196 0x32c0b4801519ca 0x370c4444a91948a) (w 0xcfc508897702de 0x1c3c38686a30dbe 0x20b414f85c30be6 0x14f445d8a0b102a))) (q (q (w 0x2a2c1998a910a6a 0x34bc30a85a30c1e 0x29fc06589d502d2 0x14f40ed4a8b948a) (w 0x22b42f94a9d8666 0x1d62456c8071ffa 0x21444bb816f1b86 0x1c3435186df067e)) (q (w 0xa7c2c588ad0e1e 0x275429a8a9d105a 0x168c30a81691a5e 0x9cc0658ca30c1e) (w 0x76a416ca0b148a 0x32c4ea83331522 0x29fc545882d148a 0x1e4e6ec8792905b))))) (q (q (q (q (w 0x29140b4858b12b9 0x76a4bbc0cb0fb6 0x32c4ea89771846 0x29143b7882d0f26) (w 0x170c63881fa8f27 0x160c4b387350e8a 0x1cec39c874b0b16 0x20b628289890e86)) (q (w 0x1cbc40d8ad10c89 0x2fcc63888168c8b 0x205434389ab159a 0x9b475c85ca92cf) (w 0xa5417d8aaf1df2 0x259c140827f0452 0x20744068b7b0c8a 0x20b440888151016))) (q (q (w 0x26fc4e780c10142 0x1414558876f19f6 0x34ac505860f0b46 0x85c0d98615148a) (w 0x172e3c9805503d2 0x26ac4b48acd0fb9 0xd0c25a869d1d12 0x1f6c3e887e30fa6)) (q (w 0x273c06085cb0f8e 0x7a402a8cfb0b46 0x34ac505860f0ede 0x172e3c98615148a) (w 0x11d45668f6b05a1 0x12ec34e87e11356 0x1f8c3a883431506 0x19163e387db0fa2)))) (q (q (q (w 0x2624408cd2917e5 0x172c2b380f70c8a 0x2ac44e780c10142 0x1854505860f0b46) (w 0x29146958cfb0a2e 0x7a410b81b30ede 0x2fca2e5c79300aa 0x33343e346459312)) (q (w 0x159c07b8fdd0c8a 0x183c4e780c10142 0x15410b81b31416 0x1e4c0f485cb1a56) (w 0x3f7465a4645948a 0x291469589cf0fa6 0x1d12322c6450f26 0x1c5c3a18eb90b06))) (q (q (w 0x1a6c408882d9312 0x97432282811302 0xbec6c382291186 0x85c0d985cb05fa) (w 0x28406085a319f6 0x7a402a89cf1a56 0x282c5228793001a 0x12ec20f45cb8ede)) (q (w 0x148c5f9441f820a 0x44608889cc8c8b 0x1fc0998c2d0269 0x16c0b1838d08a6) (w 0x5cc660847700aa 0x27442e580f717be 0xc0c07d8b768267 0x64207dc22f13b2))))))) (q (q (q (q (q (q (w 0x4d66e789d1139a 0x33c23b7c5c30e6d 0xd1434d89811a6e 0x3d12408c1b30b96) (w 0x33c44b3c69b1302 0x1244e680a1068a 0x172c8358811042e 0x3f4c141481180aa)) (q (w 0x9cc060844d15a2 0x252c5444969852a 0x59c0888133030e 0xa5414f829d12d2) (w 0x154408852b187a 0x41ac6f241338676 0x30406583950e52 0x4cc39d853d0e8a))) (q (q (w 0xa74568872901ee 0xcec06080cb072a 0x2044514413381a6 0x4ce06583950266) (w 0x264137873306fd 0x12461d409989ca 0x162c1f087cc8e67 0x7044c348118fb6)) (q (w 0x21cc22f88809297 0x8846318e5c92d3 0x10624bbc0050052 0x160452a84ad06f2) (w 0x12400681f90c1a 0x34ac09987da930f 0xbaa4ecc505139a 0x1fe40ee822f163e)))) (q (q (q (w 0x341477a4a0b8c1e 0x18c42268c9d0b2e 0x1b547568539042a 0x11400685050382) (w 0x113450587da889b 0x76c4ec8787021a 0x276630787f90092 0x1f6c3fc810d1415)) (q (w 0x183c0ed89d91296 0x39c07482709417 0x1e1c4df89cd1a9a 0x368c12789b71416) (w 0x141428989d91296 0x34002883703b6 0x183c312862b0092 0x93e7c98dd281cf))) (q (q (w 0x1a2472e82952025 0xccc349822113ae 0x93c3c3810d05d6 0x9c40a87db045e) (w 0x183c31587f901ce 0x21ec42a81db03ba 0x184a073c0450092 0x252a073c0e703d2)) (q (w 0x522127c1c1158a 0x1e4c03149d98126 0x165c70282151b46 0x183c2be85050a5a) (w 0x76c07381f903d6 0xa7c4eb88148f27 0x1c6c47085f3052a 0x170c4ec8da70c3a))))) (q (q (q (q (w 0x168464e88b90a6a 0x6e40e181911662 0x93c3ed8793040e 0x29542be88bb07a6) (w 0xbe417982f70b02 0x21ec07381eb0c1e 0x20dc0ed81f90ad2 0xb9414a8ee081cf)) (q (w 0x1bf434686491a6e 0x6cc45c879394f2 0x7741108e5d1662 0x22da505c22f1176) (w 0x3dfc544874308fa 0x1a3c37c869b14f2 0x205418282e50d26 0xfcc3ed822f1416))) (q (q (w 0x1244c384ad089a 0x1fe42c0857d1176 0x39c30a860d03d6 0x76c1db81f903ba) (w 0x29641828cf081cf 0xcec2c58f708d27 0x282e793852c8df3 0x2a242e186f90d25)) (q (w 0x8bc3c9469389c6 0x162c5448bf30f9a 0x6cc34984e319e2 0x282c29a85971cba) (w 0x12b422683f31c22 0x184c2c0857d130e 0x14141db81dd0ad2 0x7e402480e703b6)))) (q (q (q (w 0xbac2c58fc0889b 0x8bc69b86870d22 0xa5413387331022 0x39c1db81dd13ae) (w 0x18a4315860d008a 0x26dc2518b8d089a 0x4407385130366 0xede0ed8027001a)) (q (w 0x1a4e74585970a59 0x1f347fe8fc101f5 0x1a207dc33b0b16 0x26439a8bed14fa) (w 0x1f3442d8149012e 0xedc251858b01f6 0x183401f804901ce 0x6cc22686290c56))) (q (q (w 0x141434989b70382 0x340ed80110a26 0x141434982071662 0xcca01fc33303b6) (w 0x14d429682070b42 0x7a40ed8505007e 0x13d416984f8807f 0x2661068da2812f)) (q (w 0x170c7b8885114b1 0x138c2c58a8917e6 0x93c70880e70ad2 0x64c4ec853505ee) (w 0x32741b785971c0a 0x76c2828a0b0a82 0x160452a83d30afa 0x7ac17c82f30c1e)))))) (q (q (q (q (q (w 0x296a07dc1f9007e 0x170c3ad824f8976 0x138c2c5843b1512 0x39c07d8351052a) (w 0x64c4ec8e110c2a 0x32741b785971c0a 0x76c2828a0b0a82 0x160452a83d30afa)) (q (w 0x7ac17c82f30c1e 0x1d5201fc1f9007e 0x26e40a88070136 0x39e25d8e331b4d) (w 0x33c404d866b16ae 0x9942c082670e66 0x7ac3058e15193a 0x77401f85a303f2))) (q (q (w 0x3fb424c409b8ad2 0x333c5b940fb9962 0xfcc07d896d0e2a 0x39c72e85250b7e) (w 0x26c4bb822114ea 0x24dc2be856919e2 0x1ccc12e8a5506f2 0x7ac305858104ce)) (q (w 0x7e470a8c9d04ca 0x182c271803f0b46 0xfc0f0843b007e 0x22bc11d8e128137) (w 0x144c501803b193a 0x182c2be85a303d6 0x78421d423b83f2 0x2fca1dbc03f05a7)))) (q (q (q (w 0x188c17e830513ae 0x116427a8759096a 0x14d467884e30bee 0x168c2be85810ad2) (w 0xfc04d81f90c16 0x113638a8705076e 0x162c42e8935100d 0x884251ccf11f0e)) (q (w 0x168c34d844d0b42 0xfc0fc860b0afa 0x2d6424b82e8889b 0x15061108bf3060a) (w 0xbf4182884917e5 0xaec05182e90e6a 0x9fc05089cd140a 0x440ee81b3136e))) (q (q (w 0x18ae6788049001a 0x3a2c349854109fd 0x15a4289858b0c56 0x7e42be81eb03ba) (w 0x138c2d18cf103c2 0x1e1a27fc03f0c16 0x369c086888915d6 0xc145ac82e9096a)) (q (w 0x15a4289822117e6 0x7ac008857d03ba 0x33c40fc8a5506e6 0xfc30584e30b46) (w 0xc1442488148a83 0x28c174874305fa 0x2844e68a05021a 0x39740d989b704fe))))) (q (q (q (q (w 0x33c427184ff0a82 0x260434786eb197a 0x15f40ee8513089a 0x7ac024800d0022) (w 0x8ec2d1860b03f2 0x76c1db803f0136 0x1261cc8f708023 0xfcc311896b01f5)) (q (w 0x138c19285bf01ce 0x397464e852519e2 0x2a9c2d08c6917fe 0x275c17e89770442) (w 0x15a465e829f0092 0xde40f5800d0afa 0x168c30581f914aa 0xfc00882950476))) (q (q (w 0x2a2401f81e10876 0x23ec28189268023 0x1bac27f85408093 0x128c34d89810d1e) (w 0x2cc475c8f41052a 0x32f42ec8e110a7a 0x443138c9d0092 0x78430581f90afa)) (q (w 0x10ec0ed803f0b46 0x188a008c03f03c2 0x41e433083151356 0x3ac471080250402) (w 0x32744ec8a312132 0x16042b4862716de 0xbcc17c819307a6 0x2d844f98f6700c2)))) (q (q (q (w 0x7ac30a83e106e6 0xdbc1e583df11a2 0xfe00881f914aa 0xc5433083410fb5) (w 0x12ec081820112a2 0x42647588e2120f2 0x8fc0518c908137 0x124c04f8e2120f2)) (q (w 0x1d4037808d08a6 0x7641a8809b0292 0x3d9c01f839f0482 0x16041ea89f3158a) (w 0xde41ef83d306e6 0xdbc5b08193041a 0xbcc2d1861505f2 0x168403081eb05ee))) (q (q (w 0x23441e583e10412 0xfe0fc801114aa 0x1d7405089a51795 0x1f4a04dc20102ae) (w 0x116422f89a509ea 0x111c6438efd0142 0x12ec30e40fb87f6 0x3ec3ae88711d96)) (q (w 0x198433189ab131e 0x116478c409b8136 0x1c1c36d85f1166e 0x1d343be84bb0aba) (w 0x168c04d878f14d2 0x2844d28fd88137 0x28c4047809681f7 0x26ac4c7861d0e3a))))))))) (q (q (q (q (q (q (q (q (w 0x3ec0ab86610cc6 0x220c496877f0b86 0x90464e89d90136 0x145c69d8e111fd2) (w 0x16842828535007e 0x168c17982f700c2 0x8240c982f90c2a 0xf845b081eb0702)) (q (w 0xf2c1e988d107be 0x15a42c08a5506de 0x321a01fc01103f2 0x12dc22f8b891352) (w 0x7e4681803e812f 0x340c2be403f8022 0x460fc8011007e 0xa541608d3714d9))) (q (q (w 0x2df43028f971af6 0x1b9a01fc60b0c1e 0x8bc69b8281052a 0x68c58d808f134e) (w 0xfc22c836f0692 0x347201fc4590c16 0x18247a68e4b056a 0x321c22c84f5007e)) (q (w 0x2840528689131e 0x4344958ec10cc6 0x8dc4fd8c3707f6 0x2424034897100c2) (w 0x18343078011124a 0x182c28286250c52 0xe041f08b610af6 0x181201fc3cb07be)))) (q (q (q (w 0x3dd405882cd047e 0x43401483fb1d82 0x27ec2aa822700d2 0x18411b82111212) (w 0x14144928971186e 0x1a204dc3df0702 0x6cc04d42019212 0xf2c2bd83e1007e)) (q (w 0x1894306860f0022 0x183461b403f8c16 0x1f6c2c187dc8137 0x277c05882008477) (w 0x27ec086823b045e 0x8444dc81c10366 0x7fc04d892512e2 0x4401f857f2076))) (q (q (w 0x1d1a01fc60b0c1e 0x183c33741ff82fa 0x397434182108403 0xd26704860f050e) (w 0x2c421b7c2950689 0xa441468bbf0cda 0x14142998bf71426 0x2a3c55c42918c16)) (q (w 0x12bc2728ae10936 0x85c03089fa8733 0xb9455981dd021a 0x182c11783330136) (w 0xfa1dbc60f12e2 0xbf431a80110ce2 0xccc11f8399076e 0x26c306860f12e2))))) (q (q (q (q (w 0x1b0432489db0522 0x17e41c08c870d8e 0x284c296853317ee 0x1a41fd84590a0a) (w 0x34d4305809b0c1e 0x249201fc9250bda 0x141401f8e290a5a 0x34c454b403f8c16)) (q (w 0x141401f8475124a 0xfec5bc403f8c16 0xdcc82242919632 0x2b0c0be860886e7) (w 0x5cc56843998142 0x5bc73d43b782ea 0xbe244802e87a7 0x11360bd898d1811))) (q (q (w 0x1dc463286091431 0x137c26684fb02de 0x8fc3e587d719b2 0x1822249cad10f8e) (w 0x13d2251c0a1209a 0x28e424944ff847e 0x3d22249c23f09fe 0x8fc27d4513847e)) (q (w 0x157667387d88a83 0x124a2bdc9c509e9 0x13ec66d81790746 0x157411f87cb0fae) (w 0x157411f857a8afb 0x323a2bdc7d70f96 0x133430b87d11e16 0x15ec00e84ff09c2)))) (q (q (q (w 0x1f2c3eb88610e56 0x161c3ee855d047e 0x15f428987710f9a 0x15ee0f087d089ff) (w 0xa5450c457d821a 0x15f42da87e28aff 0x1f5c36787c70c16 0x13fc28987710f96)) (q (w 0x218424945138f8a 0x144c249c7cb0fae 0x13fc2d18513997a 0x10ec25b8b728afb) (w 0x17e62e085f28b03 0x2faa30bc0150f4d 0x3e643b9462597de 0x1d4c3f787f10fda))) (q (q (w 0x1e7a314c273003a 0x17dc544462b8d36 0xc0c26b466d8e1e 0x20543fc81050f3e) (w 0x3ed2338c87b0eca 0x794300468383ce 0x3aa443946e7834a 0x1be608288808dd7)) (q (w 0xa7c399c7090be5 0x1be637c876a8ebb 0x8bc082830316cd 0x9f47c0827a8f27) (w 0x225430686aa8f4f 0x162c6df81db13d6 0x342454647d79156 0x743c28d2300c2)))))) (q (q (q (q (q (w 0x1fb613980a70146 0x76c3f68f450c15 0x18fc43c47ed8fee 0x1e1431fc60d05fa) (w 0xad42cb90350c6a 0x1fdc3f687d9183a 0x1b7c27984af0c1e 0xd1434d86a11302)) (q (w 0x76c2c58dbf08b2 0x86c10f8c6b0bba 0x22ac31788130fae 0x18fe31f86348fdb) (w 0x13944438a09138d 0x1fdc31f84af0bfa 0x151c81a860f0f0a 0xa743ec8c1d0b2e))) (q (q (w 0x11644198895052a 0x17740ed858b1b7e 0x1f5c10d821f18d6 0x22ac492862f1026) (w 0xcbc8438eec8c7f 0x219c30583a50fee 0x2c04307873d10f2 0x25b4576823108ea)) (q (w 0xd143f6869b110e 0x36fc41988950c7e 0x31ac2ee81db0b16 0x204c3eb821b043e) (w 0x18fe45589250c5e 0x2ff43b1832f0985 0x15d449987f710f2 0x120c23e860f110e)))) (q (q (q (w 0x18fc3a084890916 0x87c10d8c6b0bba 0x36fc40984590fae 0x76c41988950c5e) (w 0x122e455858b124a 0x382c7aa86f515ad 0x183c0e086930b3e 0x18430585051d7e)) (q (w 0x116422f8f188987 0x1a43ba8aa11766 0x167c0308e790442 0x1846d88f0d0c1e) (w 0x82c3df8ba08c7f 0x183430785750d26 0x130c31f860b0a0a 0x1eaa261c60b0a0a))) (q (q (w 0x39a40d840c5818a 0x1cf621584148c7f 0x39da12fc25f0491 0x1eae6f787859902) (w 0x2e0a3dfd0650485 0x20ba1bbc3770a22 0xc3c09e47d78b86 0x240e18d9a827b)) (q (w 0x1d9a004c0070016 0x332a3ecc7fb19d2 0xdda3f6c30309ae 0x117c54443778a1e) (w 0x70c10b450f8eb2 0x24147f247f780b6 0x1fec3b387dd0b4a 0xa7446e86c69023))))) (q (q (q (q (w 0x20be5988a969027 0x3f4c5c382691cc9 0xb42134c21f0436 0x2984447483393ca) (w 0x21964328fa090e3 0x87c43ccb9d1ea5 0x48466148958666 0x249e14f833e91f7)) (q (w 0x1c5a496cd2d20dd 0x111c6ca86c70d46 0xe041c983fb133a 0x28414486bf1102) (w 0x1f5a1c9c92d02d2 0x202c397881d07f6 0x1c7436386a3124e 0xe4a496c6bf0702))) (q (q (w 0x89c29e881b0c2a 0x85c10a852d03ae 0x1c720ebc50500c2 0x9fc34586c50c2a) (w 0x5a46ca80a115a2 0x1f840fd906f133a 0xa0a1c9c0611a42 0x1b1c346827f053a)) (q (w 0xb4422c823f088a 0x6e40d982071662 0x3af40d48ef8926f 0x2cc414541a985f6) (w 0x341c0d48207126e 0x4846ca81690142 0x2e140308d21001a 0x149c1c081b90a0a)))) (q (q (q (w 0x258c07486068353 0x273c0928d4d137e 0x149c1c981a906fa 0x6cc2828b850702) (w 0x26720d4c6bf03ae 0x28045068f3f1846 0x18469081c1038a 0x75e1bc85e2838b)) (q (w 0x185417983b904e2 0x14b4288863f151e 0x8ea1c9c50500c2 0x1c74363868d04fe) (w 0x1afc7a5859b0702 0x81c288c6150022 0x2b4416a83930366 0x341c05085ed1b2a))) (q (q (w 0x1bc690800d000e 0xe4e030812102d2 0x1f443f18f0b1225 0xf8c17e8381125a) (w 0x341c1c982fb0c2a 0x36540b48ad10142 0x3484003800d0242 0x740d485ed00c2)) (q (w 0x14145c241a9838a 0xec42938ba28727 0x2ac411383e107c6 0xdf44ce8a0d143e) (w 0x18469081a90726 0x35340b889be8353 0xb2a1c9c9cf024a 0x6cc14a85111cea))))))) (q (q (q (q (q (q (w 0x74030821506a2 0x39542c18ff48a23 0x160c36188888c7f 0x88431f8243186e) (w 0x365400e82f30a22 0x28c409081690142 0x2c34850816d0c2a 0x7141c98d2d06fa)) (q (w 0xbea288c0610352 0x341c2888213069a 0xdf409090a102d2 0x7140d483931a5a) (w 0x40020d4cd2100c2 0xfae7a981c587d6 0x23ec6bf8819152d 0x44c01482210726))) (q (q (w 0x23ec0b4451182ca 0x88436485108c7f 0x2a5a288c60f0352 0xa410a81c31282) (w 0x1b240b887aa8d93 0xa41c982150386 0x185451943938352 0x14441c984dd02ea)) (q (w 0xbea1c9c60f0352 0x3fa46bc82470132 0x6a41aa815b0a0a 0x2661108e9700b6) (w 0x3a5c04c8aa71dd1 0x141443240998442 0xfac02d87cf0372 0xe4c18b80990352)))) (q (q (q (w 0xc1c17d40998c1e 0x82c77c835502b6 0xddc6d181b9041a 0xe4c04c805b0a0a) (w 0x368a04cc60f0352 0x16c30781a90a0a 0xe4e2e18a6282b7 0x23ec17d823d1985)) (q (w 0xfae106805500b6 0x9941368eb90665 0x1b2649387e28a23 0x2c8a073c0e709c5) (w 0x126445685f30752 0x1c5438d896d11c2 0xfec29a80e7189a 0x138c21d85a10b86))) (q (q (w 0x2a2417e8bf30666 0xfac42f86150a22 0x82c00e83771df2 0x6a40ad81b90382) (w 0x23ea0adc0990c1e 0xbc609282f10fee 0x39c1bbc6150875 0xd0c34e89ab189a)) (q (w 0xc7c5f98a8909c6 0x1cfa1d4c1a905fa 0x1ae476281b1172e 0x225410a43eb9b1a) (w 0x197c0b583eb0372 0xbc40b283a90672 0xdda178c1a905fa 0xdde2d4833987f6))))) (q (q (q (q (w 0x155c1bb8bc70df9 0x2a2427185c317e6 0x187a1bbc58b1ee2 0x3dc41bb83a99496) (w 0x138c2e18bf30b16 0x2a4c28743779512 0x2be42fa874308b2 0x12bc3848a890b86)) (q (w 0xddc3ed8a711b8e 0x6a454484e317e6 0x37245c14377803a 0x81c00885e306ea) (w 0x1bc16a82fb04e2 0x23ec3c28d95047a 0x70c0d385050c7e 0x1d6428786c2834f))) (q (q (w 0x5ac0b98a310876 0x26fc6a686150142 0x740d389cf024a 0x111c56485f2834f) (w 0x1a6c34f899511c2 0x52c56843eb868a 0x141419c83ea8297 0x28442c588508673)) (q (w 0x52c050833887d7 0x170c1f5811302d2 0x7a454484e317e6 0x44e00e81a7042e) (w 0x44c199892f10f1 0x56c0d482f106ee 0x2f5204cc60f0132 0xccc089cf33035e)))) (q (q (q (w 0x183c0d480990a0a 0x26428289588133 0x207204cc60f0352 0x3d920a5c66b15be) (w 0x346c199415b8976 0xe045d041699512 0x249c4b08b88834f 0x3d842c1889c8353)) (q (w 0x11642f841af9132 0xa7c22f8bb085e3 0x35606a89488673 0x10721bbc07b1d7d) (w 0x362288c5a30c2a 0x1bcc6ba463f94ae 0x197e03d841706ea 0x110c35cc9970bed))) (q (q (w 0x1ec52180d88e13 0xecc1bb83e081b3 0x36606c8d750cbe 0x364227837707c5) (w 0x1e6c2bf8fa481b3 0x236c0868b1c86ef 0x1c6e50e88868cbf 0x2841f1804706ed)) (q (w 0x364014807b06ce 0x11e1ef844b1972 0xdde023807b0c7d 0x1ec1bb80c3161d) (w 0x14cc81e81968187 0x30e659807b0186 0x105c1bbc3750de5 0x311c061807b008e)))))) (q (q (q (q (q (w 0xfcc47740478186 0x28428880690702 0x11c227807b01b2 0x1ec52b80e0808f) (w 0x28bc4634047808e 0x52c33587e48187 0x38614e8c7681b3 0x52e3e8865f0f89)) (q (w 0xd9c0118cad161d 0xf8c023844b00f6 0x113c4f88047089e 0x2bd467c4023808e) (w 0x5cc7c484fb09f2 0x6bc03d836701ba 0x5760ae83e2808f 0x8c225844f09f6))) (q (q (w 0x144452b80468a23 0x10640f040478046 0x13d42168da90833 0x8c02380d300f6) (w 0x33e421584188a23 0x11c069807b0a22 0x18e420b40478046 0xd9c0308d1f06ee)) (q (w 0x8c06980cf00f6 0x1ec52b80dc86ef 0xebc20b441986ee 0x574011441786f2) (w 0x1464587415d889e 0x8c068807b06ce 0x57463040d18896 0x8c20c844f01a2)))) (q (q (q (w 0x32545d18c3681a3 0x28c41f183811d06 0x85c1d283f30c16 0x5ac1dc804d00ae) (w 0x7402380a102ca 0x12c02b841d06ee 0x34406084170772 0xdf2023c07b0046)) (q (w 0x1ec05e80470766 0x36aa023c02301a2 0x2a3c011404b82d6 0x140c2df4023808e) (w 0x15e1648964808f 0x3460d781471af1 0x17cc2fb85c30185 0x5961118f2082bb))) (q (q (w 0x25ea1bbc1af06fd 0x6bc23d437f835e 0x105e0d78ae88767 0x2bb220cc1af1215) (w 0x6bc240441d835e 0x112e0d78bc28857 0x3a009c1af0025 0x6bc609400f835e)) (q (w 0x12060d784d088f7 0x336a241c1af0905 0x6bc27244d1835e 0x37e0d780de89cb) (w 0x2b82281c1af16b5 0x6bc5784511835e 0x18e60d78d788b7f 0x3bda31fc1af1ae5))))) (q (q (q (q (w 0x6bc789466b835e 0x1e160d78ee88e7f 0x14da25cc1af0971 0x6bc7a84537835e) (w 0xa860d782a08f57 0x1022236c1af08d9 0x6bc57a4409835e 0x20660d78eee8f9f)) (q (w 0xb3a432c1af19b1 0x6bc0d842cf835e 0xb2e0d782ca8363 0x217a355c1af0d55) (w 0x6bc430485f835e 0x1b3e0d786ce90c3 0x403a44cc1af12f1 0x6bc76a489d835e))) (q (q (w 0x23be0d78ef8915b 0x301a47dc1af1e3d 0x6bc633490b835e 0x24b60d789ae9227) (w 0x3a3233cc1af0cf1 0x6bc7324937835e 0x25460d78ea09283 0x2baa194c1af0651)) (q (w 0x6bc4a74961835e 0x13ae0d784ea929f 0x27124b2c1af13cd 0x6bc01d496b835e) (w 0xc860d783208077 0x1fd215ec1af0579 0x6bc22647f5835e 0x25de0d78afa889b)))) (q (q (q (w 0x9a2004c1af0011 0x29c57941af835e 0xd5c70a863884d3 0x5b44fa8979960e) (w 0x80e101859e92f7 0x107c439498786aa 0x16245988886931b 0xa444482d9110f)) (q (w 0x273469380dc932f 0x7ac7ae800d1baa 0x37603089b9042a 0x261c0b889970eb2) (w 0x261e11080291c2a 0x8844cbc9b90eb1 0x387459881c69353 0x78437549af8052))) (q (q (w 0x1a4417282e9045e 0x26bc54a827f0d0e 0x39740228a8d0366 0x7740f580051baa) (w 0x25ec01487d31352 0xd4417e87f106ae 0x265a022c221130e 0x261c1a8804503ea)) (q (w 0x160c44540458442 0x261e0228d1883eb 0x1ee44cbc1f51111 0x40123dcc02900c2) (w 0x2a5c02289a9804a 0x261a022c7b91122 0x1163dc80450c1e 0xd5c26e8e150405)))))))) (q (q (q (q (q (w 0x80e4cb822106aa 0x1ee611088871111 0x26ac443c1e11319 0x8bc330869113b6) (w 0x261e3b08de91a92 0x30d46e088910fe2 0xa43e988892042 0x261a4c6c0450f02)) (q (w 0x254444287f1064a 0x1f4c4448891154e 0xa410180450f02 0xc964c6871b13ae) (w 0x221463681b91d15 0x263419283271c2e 0xc9611089d70e36 0x6cc3da810d1455))) (q (q (w 0x212439d80a30cde 0x1e043f88e15110a 0xd2c14a8221008a 0x1f4c6d88203064a) (w 0x263630789878052 0x26a64c689a91121 0x4342e181e110e5 0x1cec05187b51306)) (q (w 0x19bc29a88490366 0x1e043e985a1110a 0x1ee44478029008a 0x2244101834b052a) (w 0xc94110898d1482 0x1d621a5c9a90fe2 0x3b1c0f047b5a09a 0x1ed63e987b5003a)))) (q (q (q (w 0xd0400e86611239 0x21cc5188759209a 0x1d8418781010f6a 0xb640a380e901e2) (w 0x22444d487f10696 0x1e043e98889131a 0xa43dc8203008a 0x22ba022c325052a)) (q (w 0x261c2cf860103f2 0x1ee411080291c2a 0x22ba0a3c045064a 0x51c373860f1482) (w 0x8843dc8325008a 0x22240fa80458052 0x7e65bf892683eb 0x12ec55c830f1c45))) (q (q (w 0xad439f831c864b 0xd84670434b8356 0xa54543473f86be 0x8843c289d70e0a) (w 0x2a9c2e1873f0e42 0x1ed62d1860f108a 0x1ed63da8d1b1081 0x1ee611080610ddd)) (q (w 0x1eea442c90d12f1 0x41323ddc2730f72 0x2102457cb930046 0xebc282847b00a6) (w 0x3b7441384ad03c2 0x8c075865f0e62 0xd7c1ac835d0142 0x22bc22c838f04e6))))) (q (q (q (q (w 0x1084413490d8eee 0x278402c8f5f0d32 0xd7c1ae8777121a 0x209629a88248d33) (w 0x353c80688451082 0xa5431c87570656 0xd541ab8b07110a 0x27bc34c8ac10406)) (q (w 0x22bc0ce8459071e 0x1eec411852306b2 0x6761108be50fce 0x674101c58b103d) (w 0x11ec457419d8f6a 0x1cc234ccc590657 0x16a4430861b1efe 0x1a8c37b87571056))) (q (q (w 0x1b1c36084bb096a 0xd6c0588bc1192a 0xd7c1b0835906ba 0x18460d80988c37) (w 0x200c21f861b0eee 0x21142d18203033a 0x186e30a88270c1e 0xa7c39f8a6b0bed)) (q (w 0x31c422c85351082 0x186c41188af187a 0x674401860f108a 0x186e2d185050406) (w 0x5ac55983030ead 0x1844ea816701fe 0x2c405387770e62 0x19243628bc10142)))) (q (q (q (w 0x8bc2d786fd0df6 0x21023dac35f06c2 0x33a422f84590642 0x39243ab882b104e) (w 0x5ac0b981c30372 0x27540b387311a1e 0xd7c1ac80a1014e 0x67440187e70f6a)) (q (w 0x59e101861b00c2 0x127c0e18e49104d 0xd641ae80ff1a1e 0x1e7c3ab47bb86be) (w 0x3f4c420816b053e 0x674401896301d2 0x80c4ab89d50fce 0x33fc14e8aca81d3))) (q (q (w 0x27540748d4d0e62 0x1a8c34689db0f76 0x59c5e086c70d82 0x674401827300c2) (w 0x3a621f82030c36 0x23545b882df067d 0x2a0442241679006 0xa7c420853d0baa)) (q (w 0x199c3468167052a 0x2c45e086c70d46 0x200c3da80e90eee 0x80c30d87e7033a) (w 0x1d3 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,1338782651207984607975840436797446),(4,8892371074009248555143),(7,98967590600843),(8,1941675),(9,98967590600851),(11,80273610948714),(13,2454424128106880927353192260534297),(14,14362787926),(15,1035928528602734689),(17,14161666199),(18,8892339555959957332059),(19,15503646784),(20,1581239),(23,1121520014421336178),(24,1121523863517569184),(29,1085494516138827890),(30,1139547061341700301),(31,1139547611030298790),(32,76473265944722270825103475),(34,132506185113696),(35,1099004767009914994),(36,9187564036076602826866),(37,87421711753355),(39,995415378846400626),(41,571996609764109550677863374870),(43,1085473624411078809),(46,932332544376094855),(52,14362820694),(53,247616118444883903609112182790),(54,396364601266266137),(67,4612095886679368613917),(68,873791246241448070),(75,36574249231378683204780061),(76,8523359635189951357043),(77,16980508762),(78,465519862336850895076083253388),(79,8302012232496138797080),(90,132503433461929),(97,9298276029016866521177),(98,67707778687504694805348448),(104,7121253957153112432793),(106,968376186748067955),(108,1135012671697158205),(109,963870386419859607),(110,512563398140874573238144065688),(111,98968060395688),(112,37783174906860529969733654),(115,1135020366264770651),(116,8892371033871637569591),(118,604180330333784201347477020825),(119,8117553796213210980506),(121,6789226065828391362707),(122,972877036053012630),(123,123709487775768),(125,69823509827029155035996183),(126,7969844721339317092505),(136,87421711728779),(137,623997044324473768516387455091),(138,986376289995956366),(142,8080642278820653785222),(143,37783396443450693088903193),(152,1117019163707097185),(153,571996610391470020608471343159),(154,7932852140254388469906),(155,15201252107413974097985),(158,10478313634401941168154),(160,6899897523071393882250),(161,66498447071048940483936394),(163,1085490668452135008),(165,539798078894022058797917528086),(167,1121499123834839191),(172,1687747),(173,104576695600647841765367834),(174,7626810007714493832351594782195768),(175,131953946189936),(176,65893320078456071998611591),(178,132504910045357),(180,127007419015288),(198,129361814882671981649944602),(199,113810192195723),(200,873790146729820294),(201,873792345753075846),(202,873796743799586950),(203,124804368777350),(204,35738087579677),(206,8892371081151979741239),(207,409863304178499615),(208,873793445264703622),(209,873797843311214726),(211,119860660633671),(212,36573585126071831024336951),(214,9187564032778806100141),(215,1121528813870317745),(216,98967590600846),(218,1324114368224616454),(221,1121499123834757255),(222,1040455771018895529),(223,117661637206151),(226,1080962878159519823),(227,1035927981128999046),(231,10201473048),(232,118761685377159),(235,1135043461982560371),(237,1884366),(240,1794162),(241,2535578531065187558735523680182298),(245,102266125508746),(247,127005874872384),(248,1414190210337841178),(249,1139540462861721661),(250,15033966688),(251,76171477090073693788536984),(252,4464503914743447609375),(253,1117006519592108152),(255,8301904116411758010391),(256,139100033482918),(257,13825302595),(258,14698340487),(263,11807051246234491912304),(277,11585118260682304167978),(278,11585073224685896048666),(280,75264524637605818181296335),(281,282280554095039643588122443794),(282,11289920815357093109778),(283,127008761004201),(285,16107618358),(287,14564114486),(288,136351992373368),(289,39881383673095563170576202846341627991),(290,100617327632498),(291,132504104640691),(292,837769598330101875),(293,819754100241612915),(294,121509928083591),(295,596740296283847353945146458141),(297,1585386374235431003),(300,14020966716625669070901),(301,63140865398124028221031242144504447042),(303,851282596369686643),(308,11437526309087280939033),(309,616566985941942809087406219355),(321,16107372568),(322,235848935399449),(324,13893132430),(325,16107700288),(328,36574249204354882658844697),(332,123617129618052973334986786),(336,8892371098751817441474),(341,113811937222791),(344,8855405529915917942896),(347,139103321718941),(348,1966159),(349,8043708259925788049435),(350,1139537714419048655),(357,1121502422503915692),(359,1121498023584948377),(360,75264192533143952200892568),(361,13825359962),(362,1116998273120780440),(364,1116994424628682904),(368,9150422796064212107291),(369,136355548954731),(374,8523364149785433104498),(376,1693472765024043112),(387,869298094323687600),(388,136904298455193),(392,2535548817784198396374167327146018),(393,117570471193471488694116358),(398,1121499123901980838),(400,9187564043225642893426),(402,1032507885051049904115563323421),(404,869298643206906003),(405,9187518998432672481474),(408,7084401006900703273116),(409,1966286),(410,8892380108697233653933),(411,960679253107103762772136566843),(412,4464621025927757307959),(414,2398346976348290105366),(416,126035128862779262621941786),(420,76473708549485900055576727),(421,1121499123834855559),(437,1805998431794724930),(439,21476352065),(440,127006881923187),(441,1117015867454496920),(443,116561924391106),(445,9150287690829337698363),(446,932332543839125638),(447,1139534415615557826),(449,2398346975798534291481),(450,4612095886679771406365),(453,8597025012095827361942),(457,13873000950870357991480),(458,127008761372807),(459,963883583378350214),(460,68009973429081233211736087),(461,1035945575932575944),(463,74962293196215708481609896),(465,1121523315909451977),(468,4612208495362153349176),(469,12765628834200420605963),(470,12175328513094859710474),(473,977399330331181209),(474,3247018808627060531222),(475,9150598470542459920441),(476,119860459298954),(480,27716214806),(487,1013431425616298014),(488,4612095881731566403615),(489,123709756268701),(498,1049465720663236750),(501,1135020366264541245),(504,33853612730416107753144386),(508,117570471175457090184601610),(511,12470404365078758055954),(512,34458075595187426402336786),(513,12470512453668838203410),(515,1121528811319795872),(516,869293695404458123),(518,117112149532786),(519,127005942538291),(521,118211661160562),(522,981902380739747955),(523,1013429227600052418),(524,9150666051479267770566),(525,981901281160478835),(526,1121520016837673154),(527,940939013525403961419945697309),(528,8523382168583599734931),(530,7600927841617774911516),(531,1859771),(533,1013429226861772953),(535,113260302065807),(536,14497276099),(537,1540350375411466262),(538,96723363592976877230686238),(539,614076899472173896322188918918),(540,1035949424625729650),(541,14631419994),(548,977399330801049742),(549,1135044011470151901),(550,1013428126679048349),(555,8597223194671573024882),(565,297135835857889432578000699416),(566,76473450457220447221768386),(568,120410416078987),(573,1121515618656944322),(575,9187564043226247241842),(576,995415927595483293),(577,1121515617918664857),(579,9298276038363789746376),(581,139104932905062),(582,127558852821161),(583,9150449851754554531870),(585,9150598484287764537398),(593,69823436008529866393845783),(594,121510196109427),(596,123708950970527),(597,13909362977973501091862),(604,9187491980132570366109),(607,75264635322563962112106638),(609,76473450461721297398390814),(610,307039356430458417006519009308),(611,9150666047630171045977),(612,8486488680436113793171),(615,396364600662286361),(616,1013428676837523613),(617,5801363416200768434147452510797846),(618,32040223802813787805122570),(619,11843327642267988451354),(620,9150593984536695742522),(621,1835087),(622,132504104689824),(625,16913121404),(626,1139532215182966941),(627,228706807717947),(628,1135030266232520860),(629,1121520016971808928),(630,37783175050993310567456799),(639,1013409982253522998),(640,9150666051479267909830),(641,1139534413803561113),(642,1859699),(647,1117015866715349079),(648,121510599155912),(649,1013412182954844214),(650,9335174030109896605774),(652,69823436044572409723961478),(655,292764214429425686),(657,127008023109791),(660,35737819144217),(663,8301904116418267545624),(664,9150449853955188408377),(667,1121520015293808797),(668,8523413677836462268531),(669,1621357445551800360),(672,123707273248822),(674,9150666030035837517881),(676,136905372663977),(677,132504104575136),(678,213862125977699),(679,12618117935304398225478),(680,4611951758295274070038),(681,1117020816129196200),(682,9150666051479267508390),(686,15436529718),(687,126457663193152),(691,1013397337870123150),(693,3394610782212584628246),(695,1121528812595069101),(696,309520072913274905323253260317),(697,13429734148749316948012),(700,708174246064032567532456902743),(701,100063209275446),(702,123707273224246),(703,101709187899414),(704,981897978934206557),(711,1751961834812653646),(721,1532018),(722,8855301948774091194429),(726,94905288935630121780789279),(728,11806479223652350386231),(729,8855301915236033339451),(730,562985691508891674),(731,9298140911124588765262),(732,104577839258251313914986555),(733,940931153109909574209830920251),(734,123709555220633),(735,121510196502728),(738,9187460451637516640371),(739,11585253399457786454071),(741,14429937823),(742,138554640228553),(743,13724918087124272185396),(744,7626493056676983223126425174900802),(745,4125806661722910743014263376384913609589063714),(747,136905641074802),(748,136905640812658),(749,76473745654660274002067534),(752,36574249060222102396944409),(753,1135043461982617715),(754,1135043461982355571),(755,9150688560678224183411),(756,1135041810500321395),(757,48060594305462168882036760),(764,1693488158186733624),(765,10552519497145680912406),(766,139103657795805),(768,1035927981665894568),(772,963870386419859479),(773,2072690),(776,72845418493652365844119704),(777,138553096355955),(779,1884355),(781,8892371077853444857911),(786,1085497268072366281),(787,16712081577),(788,4543799557759496850596632258363447),(789,1855518784564428829),(790,16643981425),(791,139104932995265),(792,6863013045421294633075),(793,64987511238522682488291475),(795,14351864145614343323654),(796,98967859069096),(797,14499438098204019736582),(798,14315123789751604543522),(799,106114953126030),(800,15089733908562725388294),(801,15089887040847405711394),(802,1040449724308774976),(803,3514655),(804,3547451),(805,20871389240),(808,8892371099301371896015),(810,932347388924051598),(811,3514649),(812,3416349),(813,3514653),(814,3547421),(815,3357676757270472679446),(818,28789956630),(819,3547423),(820,14499591230488700059682),(821,842273747646120104),(822,15939103885649318182968),(823,102266393952422),(824,539799892430658722247259652151),(825,3186983),(827,14315123814493904920642),(828,132503232209073),(829,9298239943588489093232),(830,4612122900030191558685),(831,113811937083534),(832,3186995),(833,113811266052235),(834,2892087),(836,3449143),(838,3547447),(839,3383611),(840,3416379),(841,8892398123648451821734),(843,616559126411297644121521635484),(844,9187564043225576104130),(849,3547457),(850,3187015),(851,136905372786861),(852,1013416031648391321),(853,9187514496482983665868),(854,1824012830304206914),(855,711649014735487006),(856,1837523629186318402),(857,1035908187906162790),(858,3187019),(859,2332739577330310856690096788619295),(860,1544801199621603384),(861,3187027),(862,103371459129849054281523222),(863,13893157023),(865,34760196396652087829258262),(866,3514711),(868,96723363547906793613566012),(869,8855256894083166822423),(870,37782510941175713746083866),(871,1121520015294079133),(872,3514715),(874,127558852821175),(875,1080944184179867760),(879,3514721),(880,106114214789273),(882,1116972981198831736),(883,1035930730847666349),(885,8265123215508995792923),(887,1085481321865019534),(888,136355079839911),(889,963884133134033035),(890,103916131229862),(891,3416435),(892,9150566931048664883227),(896,837770698042974323),(897,1013423729370775712),(900,36573843362474465589395478),(901,29058670652),(904,238052656554043),(905,1040453024588947570),(907,1441288232415461441),(908,7637825843261164798098),(909,15436873824),(910,846825948315481241548315213846),(912,3383667),(913,1013416029835837468),(915,9150593986731289845789),(916,684627416971264024),(921,4464634540573453680696),(923,8892393559568301957176),(926,981904030141407347),(927,1666400589724934211),(931,1013393482733314071),(935,37783396492986988307603485),(940,15034073184),(942,4464634540573453680695),(948,6862873374452841963543),(951,72846488058000680277254200),(957,14430101639),(961,477898052143236709364611104790),(962,869298644482130088),(965,4243016880121228550166),(969,34760011924693455508791325),(971,837749804301860922),(973,864771402066083904),(974,123708816752797),(975,1441187618846343197),(977,927821796849270862),(978,209465354231867),(979,93702598165047054264844328),(980,981864992377716826),(981,98967590625448),(982,4543799551110257259754182165364767),(984,8523359634640933740659),(987,252231819058208793),(988,1085481322603266207),(991,326708295050078089514040086137340563300439),(992,7600743172038122463310),(993,1135006073687965820),(999,1013431426891710658),(1003,37783396492984790827851801),(1004,594267439663483219696270639186),(1007,846826250805483333048840445974),(1014,4243043903368260198426),(1018,9187518998432672481427),(1019,127005002817671),(1022,76171218835662160486801564),(1028,131953476337832),(1032,326702977488978606511650112342177929117722),(1033,188570606690329),(1036,8302030247998388715677),(1042,70424541223559463946354717),(1046,53174069311323841376583111197415751702),(1047,1121523315842334896),(1049,5132066196709777698117437411999896),(1053,136904701403248),(1054,10589363421503380185110),(1055,1139547609419415666),(1060,1085473625686319257),(1064,9298086840439994327101),(1065,972895727683526770),(1068,7626810007715084128178995918143544),(1071,851283145722757277),(1072,123708078530713),(1073,563009333223759931),(1074,1013431425616593053),(1078,74962256293718162583183475),(1080,9298276029017134923869),(1083,8043649714780571410522),(1084,113261778665640),(1087,12618536779965616816195),(1090,869296994476359837),(1091,63145348291000416570214240597918048285),(1094,74961739721824905826025586),(1098,113261778706604),(1100,1139534413803282585),(1102,98967926169768),(1103,12618117929805699014681),(1104,7785363769252576936051),(1106,569518312461471699435135221875),(1108,851280397144834163),(1110,837770148085891244),(1111,127008090284239),(1112,1121528811319795827),(1113,136905372786883),(1115,76171514199764863649734771),(1118,1121515067424546930),(1121,1103481976277581939),(1122,1121523863517569138),(1124,986402130733817920),(1125,3383583),(1126,37782289463144991978414102),(1127,856716772695067061192430936146),(1128,13892935819),(1129,932333094467477639),(1130,11437373169657520209951),(1131,157784281145373),(1132,9150666047626010296409),(1133,1288079525166702614),(1134,29058670648),(1135,19260776504),(1136,3449209),(1137,3088705),(1138,55917431388194360284160059),(1139,121509928083654),(1140,118761685901447),(1141,8264979067335235330075),(1142,4612122917624927969311),(1143,98967590600871),(1144,4464634536726975152184),(1145,8486484160886587252763),(1146,2892063),(1147,23689682966),(1148,3088695),(1149,8892172917275649982630),(1150,28186255416),(1151,25300574264),(1152,4612231017210124443704),(1153,15101296729),(1154,12802558334100885135386),(1155,614090803558139176332473483398),(1156,127008023109834),(1157,626472924402972461026116124864),(1159,9298280537012527595635),(1160,16106995809),(1161,616566985831266862540508430530),(1162,13892804747),(1163,238050374803487),(1164,8855419025868775497821),(1165,113808983547975),(1166,10551947485560669921311),(1167,7158178970497184915590),(1168,981904029939548275),(1169,131953878376506),(1170,1966310),(1171,1441218405574606903),(1172,16108011627),(1173,157236270161951),(1174,8892375600152152965314),(1175,16175128745),(1176,11437526296992653131814),(1177,1035948325181448397),(1178,1441220604597854264),(1179,1013431426086076558),(1180,157233854013465),(1181,2629947),(1182,1445688469694595114),(1183,4611978784842518511658),(1184,9187564043223227007144),(1185,8154325639884241059904),(1186,123709823656089),(1187,1139534415481282713),(1188,837770146072289395),(1189,8523359645636050116723),(1190,35738154688534),(1191,1013430325702033561),(1192,869298644482064545),(1193,968361891486441614),(1194,576930535424586147048366473271),(1195,113810192195738),(1196,69823804974949733793783923),(1197,950359589014364275),(1198,819742552953045046),(1199,5111781296717240300404234865836184),(1200,1013419880341561501),(1202,1139534415212855456),(1203,11843327641718031310870),(1204,9150593986729276547159),(1205,69823768112991732306780275),(1206,3383643),(1207,3579082731499056414794),(1208,16107651130),(1209,2580767),(1210,1134987379708313724),(1211,1013430876867494082),(1212,869296994476458144),(1213,8892199940522480230557),(1214,136904701427881),(1215,139103322202272),(1216,3383607),(1218,4464634531777360658488),(1220,292764214899187734),(1221,2810167),(1223,3449175),(1224,1292580927314640918),(1225,824250001945419890),(1226,3383639),(1227,16107962464),(1228,3209985700644520189978),(1229,7896026205551691227270),(1230,873801143523885190),(1231,103916332515494),(1232,139101174341792),(1233,8486322015906839584791),(1234,127005875388566),(1235,9150593984536427307062),(1237,3416445),(1238,1121530462063755417),(1239,9187564022332237602950),(1240,9150593972441799458873),(1241,932333094467510411),(1242,932347937941610635),(1244,113811266027679),(1245,1747451636638908482),(1246,131955221053470),(1247,87971601793163),(1248,720663362091032723),(1249,842261101920067731),(1251,436899747295928380),(1252,12765583798203610259485),(1253,7932924192900087103622),(1256,14430003350),(1257,8043748796172604792967),(1258,113810125045910),(1259,132504104698040),(1260,66497856869814173953056908),(1261,3416411),(1262,9298280541962209165506),(1264,127008023109774),(1265,3394610782210705539094),(1266,9335174030110903435433),(1268,106113543676043),(1269,139104395829424),(1270,1013429777086955635),(1272,13893157003),(1274,1085473624679514269),(1275,113813211955339),(1276,10551947485560401289245),(1277,16107421726),(1278,3579082729849721643039),(1279,127558852591799),(1280,127005875323022),(1281,132503433453707),(1282,13825720350),(1283,1134992872366907451),(1286,932347938344263819),(1287,864793938631483456),(1289,15503745190),(1290,708174245916458614943049252976),(1291,16174653606),(1292,35737886253078),(1293,9150404801458388541468),(1296,113812004274315),(1297,972895731307700371),(1298,1966183),(1299,1441288233086795882),(1302,842274297670213779),(1304,1135030266030686301),(1306,127007485706375),(1307,16174678121),(1309,27649384504),(1310,7505105637502890508614596360028190),(1311,1121528813870080169),(1313,13893034119),(1315,16175136989),(1316,1695939),(1318,4612208486566060326968),(1319,2332704912893443004169322554933273),(1320,170979897040927),(1321,28789956634),(1323,13892771975),(1326,1013412731167121555),(1327,69822218266651494795665434),(1330,13872496542212319518776),(1331,13872496542762679066649),(1332,9298275992726473170974),(1334,819754099772031030),(1335,36574286205931623916429337),(1336,1116998267818156087),(1337,103670001262959567227592760),(1338,16175136961),(1339,927821796849270891),(1340,13651153631026661179442),(1341,6973711533059362496566),(1342,4464580488031405129753),(1344,175930249584699),(1345,4612231017210325770269),(1346,1116976274834137143),(1348,16644685944),(1351,13893189791),(1355,16107962574),(1356,175929981149239),(1357,16107815009),(1358,16712016078),(1359,9529810983),(1360,7084369466306188484638),(1361,1116999922856960055),(1362,475416732267691820623990079517),(1364,2398346976349900914710),(1365,2066283061724846440470),(1366,1013430876934512799),(1367,12684992654),(1369,11585073225236054728730),(1370,194069641224223),(1371,414381198799003674),(1372,981871590654828571),(1373,1121496924475826326),(1374,67706930164301651246252182),(1376,1085491218274975904),(1378,64986920965243517267132554),(1379,1693481561116835896),(1381,1396207697464320022),(1383,8855279415932480438384),(1384,1116998272919207993),(1385,932336942758183047),(1389,1040449725315760270),(1390,9298167939323516395550),(1394,131954281717937),(1403,13872496542762007986201),(1404,113643639274792352479641625),(1407,100616723685511),(1408,1035947225669820618),(1410,136904298913952),(1411,106115020226720),(1412,596756620213925433949422108848),(1413,9150598488137598763160),(1415,126453636219014),(1417,9335174030106943537182),(1418,157786428899416),(1419,1035941726299537547),(1420,1288077324264357913),(1421,100617461899411),(1423,21139546138),(1424,4611978784842115702810),(1426,26296350451642499535708185),(1427,1121520016703504534),(1428,20871110678),(1429,252231819058208790),(1430,8043618172539943247899),(1432,136905372786864),(1433,869298094524833945),(1434,3394610777814538117142),(1436,138554640236765),(1437,175929981149225),(1439,3579060201952221806617),(1440,1040449725517127830),(1441,12765709902292852490266),(1442,3579082731499056414746),(1443,35063091961364546388115530),(1444,391843957598208031),(1446,396364601467592726),(1447,3247018808625449877526),(1448,3247018808627060531226),(1449,1085494518957400233),(1450,1139516820946133145),(1454,4612122915974116999197),(1455,65289927304997658451706002),(1456,13893189767),(1457,1121530462130856089),(1458,1040451375120113868),(1460,1013416031648415897),(1462,23689682970),(1463,136904298954967),(1464,1288077325875011610),(1466,307044495029306091031446962228),(1467,7600923335263932358715),(1474,127008761307271),(1475,1121530463808970968),(1476,1585333595798208599),(1477,12765561280205473407007),(1480,9150598488137263218840),(1482,136905372827879),(1484,27917541402),(1485,414381199000330266),(1487,1085494518286508233),(1488,119860660633798),(1489,138554640236748),(1490,62567150454755190760529942),(1491,4612172457219889520669),(1492,37783396492986989851140125),(1494,8043618185727237677083),(1496,544997683224911928),(1497,8892393559566422908984),(1498,1139516820744831129),(1499,9335137992516180656288),(1500,127000640020519),(1501,981886983818403975),(1502,37782879880561336984756250),(1506,4243142982560129671199),(1508,1035945575932559499),(1510,7084369463005371957271),(1511,34758794281953104282992662),(1512,7600896314770914394139),(1513,873795096142897298),(1514,9298280541962477576307),(1516,33853944816845430664478764),(1517,226507516026905),(1518,157788039290905),(1520,127008760471591),(1521,972895731106177177),(1524,7707625169460437423101979533148226),(1526,1085494518957662409),(1528,1819510327235371014),(1529,13825998912),(1531,127008761258150),(1532,123709823836313),(1533,157236001693727),(1536,1585335794821431325),(1537,1040450275608019079),(1540,123709823656093),(1541,106115020071065),(1546,1121523315976560841),(1547,1747451637511389250),(1551,139103322202328),(1552,10551947470167238500377),(1553,1040434330541932691),(1555,9150296712869919252510),(1556,554652149554246349471216975898),(1557,562999985562935327),(1559,4612122917624928018491),(1560,75264524642054433703206971),(1561,10551947467966604615705),(1562,106115422945453),(1563,16107913306),(1564,124829228345221518832894039),(1566,1044962122311327951),(1567,6899906541816393212058),(1568,1040451924875927757),(1569,1121515068766748853),(1570,227052842377241),(1572,103375185313602399407587406),(1573,14698537099),(1574,14020088512500852293692),(1575,93696068076206599713513494),(1576,1035941725963894943),(1577,36272091640008665385680948),(1578,7932964726946336424000),(1579,138554640236747),(1581,14020088509750865256508),(1583,1117015867454570701),(1589,1035926881885814886),(1593,66499000698578623949652111),(1594,544759813907237043329574289551),(1595,37783174906860530037088278),(1596,1040455772629557383),(1599,1040449725315375251),(1601,1121523315305160857),(1602,12618090910408166268950),(1603,12618090910408166268998),(1604,37783396492985339442855992),(1606,4243161012903637934102),(1607,4243161012903637934105),(1609,824246703410593939),(1610,27808651550416138681237526),(1612,74961702832842558533795992),(1613,1049465169229775018),(1614,130304208887976),(1615,1139547609419415733),(1616,10552375365460568563734),(1618,1558357077675171922),(1619,1121523865262686420),(1620,475417337985142373782020735040),(1623,13624508557),(1624,12765561280206010277917),(1626,113261912268854),(1627,123159128227894),(1629,131956429209654),(1630,13825916982),(1631,6715331001493094449206),(1634,563003285641371677),(1636,1116992773347090489),(1638,9297978754048064987190),(1639,14020088505352482938909),(1640,12482895930),(1641,35738154688538),(1646,1049465169229701254),(1647,127005405470855),(1649,131956429013022),(1651,12214657078),(1652,3579078226249758760989),(1653,571996609764109550677930729494),(1654,8892204447968384860294),(1656,13825949754),(1657,132502762373262),(1658,986375739837407374),(1661,1035927981263011974),(1662,126035128903319903525101618),(1663,102265722617994),(1664,1288112510515535901),(1667,873796744135131270),(1669,986402131136471195),(1670,113810125013131),(1671,102265722724494),(1672,83017490432031),(1673,19194372127),(1674,968375087236817043),(1675,8265006121920630620221),(1676,131956429406304),(1677,136905372786881),(1678,127005942538390),(1679,873778601589293190),(1680,13893132447),(1682,72846045520812488954937486),(1684,118211393011851),(1686,127007485845639),(1688,1040455773166624934),(1689,111829918476942290041921591),(1691,11437499272096421175334),(1693,1040455773166624939),(1694,1044962121573064870),(1696,127008760782983),(1698,1040433231030558870),(1699,1585335794821455960),(1700,157234122448925),(1701,932345738851205267),(1702,963870386017198219),(1704,1135039611141693582),(1705,1121528813870399654),(1706,121510666264714),(1707,1049465171377447046),(1708,126458401448087),(1709,131950925586503),(1710,102815478538382),(1711,136905372827849),(1712,6899906537418346700947),(1713,12617969311018801094687),(1714,1085473625417703577),(1715,8855274911783164182555),(1716,9187564043223428407462),(1717,131956429291584),(1719,96719895442927891903873054),(1722,824242854582894622),(1723,569518312424582741827056156806),(1725,837768498281513018),(1726,87971601760391),(1727,87971601784967),(1728,986376289995923603),(1729,34760196392146838867107869),(1730,963857191877664907),(1731,56826413423925238221193362),(1732,810742502202261534),(1734,864790096045736000),(1739,873797844183695503),(1740,15503843463),(1741,8892204436974610931858),(1742,123159128309824),(1743,123709823377561),(1744,1116998273120755879),(1745,8523413693231168536710),(1746,824250002012627091),(1749,87971601817739),(1752,16980517037),(1753,87421510402183),(1754,1292624905967648790),(1757,1013397337601654926),(1759,1139547611097399374),(1760,106115221528733),(1762,132502762283147),(1765,8265123232005697019962),(1766,968361891486474387),(1771,138553499172988),(1773,118209782366343),(1774,75264155684704447117074579),(1776,75264524637588223780389046),(1779,23689961528),(1781,56826413423925238221193367),(1784,1008886590141939825),(1787,752189109372567687),(1789,968380033428308121),(1790,13825294433),(1792,1121502421899878560),(1793,12765556771658043711519),(1795,1044962120163614886),(1797,1085466478122352670),(1798,15436283928),(1799,118761685672083),(1800,1121528813870399659),(1802,12483764393),(1804,1121528814205984944),(1805,113260301656094),(1806,136905372336297),(1807,36574249186331140179812377),(1808,15436333086),(1810,1445706061947576346),(1813,9335174027362191507637),(1814,9150634525732052992160),(1815,136904701657257),(1816,569519219266552934985998286982),(1818,34760011924705551143452694),(1819,9150422813659485626426),(1820,9150404799260976144438),(1821,118761685573767),(1822,132503836164269),(1823,10588822942266880737311),(1824,1117024664487215239),(1825,1117015863091470423),(1826,1121502422637977753),(1827,13892837451),(1828,8080547694432385982598),(1829,1117015867252736089),(1830,136354475917432),(1831,12765709902292852555850),(1832,846816881224440323224990384150),(1833,69521278372141445292310662),(1834,1008923974476578905),(1836,106114214764697),(1837,846816880043695580120248672326),(1839,9150666051479267647654),(1840,10469908508),(1841,1589839392301080632),(1843,9150670554528602513606),(1846,8597218683924583137414),(1849,1121514518809747640),(1852,1040455773166624945),(1853,123709756276893),(1855,309521584070549423609117614102),(1856,1008925627905581208),(1857,128106460790951),(1858,8486511163792654278743),(1859,391848905736118303),(1863,86869069742110),(1864,1013410532143898771),(1868,238050374574109),(1870,132503634837670),(1871,614086269458946160840778915898),(1873,4464634536726975143992),(1875,569518312424582741825109966982),(1878,127008761233591),(1880,15436316700),(1881,37783396492990288788676637),(1884,1121530463808970936),(1885,7158160946752423837834),(1886,136904768463029),(1887,113809252540446),(1888,3210102802479893921814),(1894,8043465012764586795031),(1896,138554640236685),(1897,34759827313132582266462234),(1899,16108011632),(1900,1067472972347433158),(1901,8043492070650799120522),(1903,34760196392146838866862102),(1905,37783211917454912755327005),(1907,15827824379233628250182),(1914,9150666051479267631272),(1918,391858252256043039),(1920,9150566931049000927325),(1923,9150404784419448447030),(1924,136902151209129),(1926,9335137963375833579550),(1927,113811937132715),(1928,34758831188952601950732314),(1931,85222285762590),(1933,1139534415279677597),(1937,139104127557848),(1941,127005942538418),(1942,1597518),(1943,968380033428299918),(1946,127006546411689),(1947,8080547705428643233947),(1950,1013416031379914905),(1953,1040449723772100767),(1954,11437499272096421175318),(1955,1121521114201645228),(1957,1117020814585495711),(1958,810742502202212376),(1959,98967590600810),(1961,927840490828922958),(1962,828762948898177171),(1965,15436562490),(1966,837766299258249351),(1967,409872651033993247),(1969,940872213068901052624753360980),(1970,12765664863547799822362),(1971,15436824666),(1973,9187527987483609186358),(1976,9150512907648506642489),(1977,7896044219949998620695),(1979,11437373169657520111647),(1980,10551803352778528759833),(1982,391848905400434713),(1990,37783175050993312446734358),(1991,711652309847171095),(1994,13825671192),(1996,29319808829440772280672285),(1997,12618469225971206258775),(1998,15053106169082507141186),(1999,6863017558368784269427),(2002,7158165463545855164550),(2003,8855279414832968810608),(2005,16644882552),(2008,8855419025868774957083),(2009,1751956332824813574),(2011,8523413693231168536719),(2012,1040455771018838151),(2013,11584825526706189361181),(2014,123314123386405015691821122),(2015,12618009843414642122777),(2016,8043708243427744768027),(2018,139103321694361),(2019,9298244508217052111015),(2021,173181470515259),(2023,206716307021912),(2024,173179188764703),(2025,1121528813870317752),(2027,113810124005399),(2029,8855419042361449373723),(2031,76167713706561583562072155),(2032,15436791894),(2034,12765583798204147130397),(2035,1562782060006227994),(2036,132506654736553),(2042,8855446079355061403737),(2043,6973711525362110013470),(2045,127007485935751),(2048,1080962878159519856),(2049,1135026959979126877),(2051,1139547611097522381),(2052,37783174879836731571675161),(2054,1085495066498539680),(2056,132506654687401),(2058,4612167953620597465117),(2059,869262905857409130),(2060,12654984380961251581974),(2062,284752808613717738307371589654),(2063,12987624833859011223644),(2065,9150512885652569923662),(2066,1117005967486885977),(2067,9150566947541339070491),(2068,1139547609419407541),(2069,284752808613717738307371589657),(2070,11585118260681968443421),(2071,9298275991627162722397),(2072,9298239962829606887517),(2074,9187564044324550647967),(2079,34759975017706603835285526),(2080,132504910127280),(2083,63475689917244338323857497),(2087,8892312542059848843440),(2088,8892371094903123992752),(2090,188030850195478),(2092,132504104665261),(2095,10478165015064549482525),(2096,10478313634404088897565),(2098,8855401009271242760281),(2102,8043618171440365453455),(2107,16174817385),(2108,15436611648),(2109,9150548933144977547322),(2114,963853891262038105),(2115,8486484144393913065499),(2118,7158178974346951868550),(2120,16108011726),(2121,10201391128),(2122,127005942538416),(2124,16913318012),(2126,292764215704543257),(2127,4464404830053416034326),(2128,113810192195731),(2130,6899884019420209823886),(2131,8486479672687170011270)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577747 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xecc6208f5f104d 0x22bc1af835906ba 0x59c294873082cf 0x186c3f380e91046) (w 0x59e0ce88030406 0x1dda0cec1b31311 0x3a441181670a46 0x302c06840e98406)) (q (w 0x380a0b3c2211cb2 0x21fa101c35f06ba 0x3a441a42df88b2 0xd7c1ae8e4e81d3) (w 0x175629a85f88a53 0x17e62cf80110c01 0x20c430dc5891069 0x22ba074c0e90d83))) (q (q (w 0xd6c2a747b588ea 0x160c41a454f86be 0x159c3ab47bb9072 0x127c3bb80ff020a) (w 0x159e1af835d0406 0x13d2074c0e90f75 0x25843bb487f857a 0x107c101882b0eae)) (q (w 0x1a3c4b689ab0a52 0xa5419f869b0d3a 0x17343f383050076 0xa440183590b46) (w 0x209c42280e90f92 0x1b04305883503c2 0x94e12985ba867f 0x20d219fc33f0f75)))) (q (q (q (w 0x234475d45298b16 0x207c03089a51402 0x3a43e483590a52 0x3472294c61b1062) (w 0x118442087310582 0x4154220854f0142 0x1f241af835b1046 0xdbc68e435b81d2)) (q (w 0xa4401835b01a6 0x1b1436080e90f92 0x16bc37e86fb0d46 0xd7c1b085290452) (w 0x3eea1adc82b067e 0x344c68e44418606 0x3a43e4835b0eee 0xa4401836f0d82))) (q (q (w 0x1a8c33380e90f92 0xd8411485af0dfa 0x15fa1b7c33f06be 0xdbc4d28f2b0142) (w 0xa4401835b0eee 0xd6e36080e90f92 0x13d21b7c7cf09e9 0x12bc362838f05be)) (q (w 0x162c5a386fb103e 0x211475685c30e7e 0x183c41a8505104e 0xd7c1b0835d0c2a) (w 0x1f2419f884106b6 0x13d216fc6c101d2 0x141436a853505e2 0x1c1438a8621095e))))) (q (q (q (q (w 0x170c39f83050e42 0xcfc1ad80291006 0x207a178c0e90f92 0x80c2b3858b0986) (w 0x209c41a86fb0da2 0x14145fb837f0c1a 0x3a43e481c1067e 0xcc2101c35b06b2)) (q (w 0x1bd41a482db10c2 0x8a431a89a51e56 0x80c2d485af0b82 0x14e41bf8ef50d26) (w 0xbc4422850517ee 0x1b040e082df0fce 0xd7c1b083591082 0x1f241ad833f0052))) (q (q (w 0x160c41c420381d2 0xcfc41a85051aa6 0x80c07487c90382 0x6ec3d540e98d82) (w 0x23d46a341bb8696 0xb7e46f81548407 0x2dd2178c9ab0c39 0xcc607484b30962)) (q (w 0xcfe45783a11879 0x2fa21a4c0cd0841 0x1b646a3845b0b9e 0x12d433088cb1356) (w 0x182c460434b81d2 0x13ac73d895e86b3 0xd6e110802902ea 0x400a1aec8a10959)))) (q (q (q (w 0x3a14433435f8c16 0x11867aa8f9e86c3 0x21b2280c38f0a01 0x83a294c8af08fa) (w 0xcec0aa88cb0d36 0x1084492420f8f12 0x16941c1454f8666 0x18344604567902e)) (q (w 0x1d9c3c490090aff 0x2c7c81645a98ff6 0x1d9c3c4860d1182 0x4ac08c87fb045e) (w 0x26943ee80ff0246 0x784492807d00ee 0x186e47a8b888b9f 0x1b0646a88f90be9))) (q (q (w 0x2c437ac3051299 0x1cc62a887668df7 0x153a39fc2b910ad 0x1c00680151a0e) (w 0x1cc639887888eaf 0x2c44928a5f0fb9 0x546838d670e62 0x205c1828007001a)) (q (w 0x1dde3c482290ff6 0x1eee67f848118e5 0x7047568ef50a86 0x3400a85390daa) (w 0x7842a1c9250a0a 0x5468389d50eee 0x26c4608007001a 0x1cfc3ab886b092a)))))) (q (q (q (q (q (w 0x19ba3bbc0810b9e 0x2c45728bfb1b6a 0x1f7412481ab0f12 0x8a40f089d50eee) (w 0x1c00680151a0e 0x1d5c43585cf0e7e 0x2c441e8bfa8eef 0x24941c083708f93)) (q (w 0x3fd43e4820b099e 0x1cc4599817b0e8a 0x173c4ea87890162 0x26c460886b03c2) (w 0xd4401487dd092a 0x97c124825d06a6 0x1cfc3ab87770052 0x341c11481e10ff6))) (q (q (w 0x926003800d002a 0x116460a84f5098d 0x102c2508d6306ee 0xebc435801507e6) (w 0x7041ee8cfe84bf 0x269476b440b9d5a 0xf7a250c07b0102 0x198c1c0898f04be)) (q (w 0x24942828bfb1dfa 0x27543c484a10fba 0x1ec1f981e10b9e 0x9c203dc41110d6) (w 0x205c1a6863f069e 0x84c2d585c10686 0x97e17281dd0ac6 0x16942698d5b1f7d)))) (q (q (q (w 0x23021a6c86b0142 0xd34306816d0b66 0x1a4437b869b04be 0x1a1c4c086470d8a) (w 0x1d140d982810d16 0x1bc05b807919fe 0x275403080a10196 0x173c45a800d12ae)) (q (w 0x97e0f087fb045e 0x151460a87bb0a65 0xa047a289250366 0x141400680150d0e) (w 0x8bc13985cf00f6 0xd3605081e10ff6 0x12b41d784830c09 0x33f460a85c10902))) (q (q (w 0x22d414a8545124a 0x230440b830504e6 0x141463b87fb0c1a 0x18344608817045e) (w 0x3843a2434f8ff6 0x54050834d069e 0x1834460881703c2 0x3863fd85cf00f6)) (q (w 0xd3614e80a318ed 0x384041808d0e8a 0x1e243fd81e1102e 0x1834460824904be) (w 0x392070c5cf00f6 0x1c1442c86cf1fea 0x1a2c4c0854f0cae 0x1fec0f080151e8a))))) (q (q (q (q (w 0x28c04280e10c1a 0x924041808d0e8a 0x97c3c485cf00f6 0x3c2409f8e00869f) (w 0x22fc6e09001043a 0x1d141a78295054a 0x173c0418093011a 0x4fe070824900f6)) (q (w 0x1fd422883dd19f5 0x7ac25683af08f6 0x22fc7398dc10902 0x1c3a280db054a) (w 0x173c03d800d002a 0x4fc070825f04e6 0x1b84194421d852a 0x874124c1771666))) (q (q (w 0x251210ec0e1052a 0x19ec2fa4329899a 0x9221a7c8bf098e 0x2ec194834f059a) (w 0x11ea124c60d03c2 0x1464436848101de 0x1c1412480db067e 0x8747a28981124a)) (q (w 0x1c070813f0142 0x1ec282800d002a 0x9cc3fd81e10b9e 0x15442bf40e184be) (w 0x2494294886b0162 0x1d9c3fd822f0a0a 0x1e2407085a90e8a 0xcf2070c1e104be)))) (q (q (q (w 0x28403c828d052a 0x359c4928a5f0382 0xc142e78d4b0f12 0x205c24a809b1182) (w 0x1fec07087dd0052 0x1ec07087dd0a86 0x1ee30a81e10b9e 0xed2070c9a52121)) (q (w 0xcca077c0b107b2 0x259c3cf413f80f6 0x2dc4ea8332843b 0x13cc36f818c8493) (w 0x205c3fd8919208e 0x63645f80290b4a 0x5cc03e90a101c1 0x1f455d818d1116))) (q (q (w 0x3fc03f8acf021e 0x2dc003813f0492 0x24646cf888a831b 0x924087813f095e) (w 0x5cc850833284bf 0xca60308f2e851b 0x21f422c879310a5 0x1f743b3813f0ff6)) (q (w 0x16944e3881710d6 0x1c5678329102e 0x43c146888b04be 0x97e0c6886b0492) (w 0x1b32194c3fb1021 0x182c4608a8f074a 0x3fc43e88170652 0x4fc0038acf0ff6))))))) (q (q (q (q (q (q (w 0xa34445810f04be 0x42820c6c249031a 0x636199818d02e2 0xd62124c1c11325) (w 0x265412fc6d91a8e 0xe3c43590651f7e 0x21f454d86bf0702 0x1f740c68745027e)) (q (w 0xfd41f8428d8492 0xeec36584bb192a 0xe941dc886b0ece 0x2a3c1c0838f02de) (w 0xccc15c86bf2142 0xa34445860b1182 0x21f444d800d0492 0x2494074818d027e))) (q (q (w 0xae648c84f2851b 0x5b46428813102d 0x352c4ab80a10fba 0x1d1409f887d13aa) (w 0x21ac832810f031a 0xca60c6828d1536 0x2c2c46084e10285 0x1d1443585ed0fae)) (q (w 0xcfc29b88be867f 0x3400a816300de 0x43c0b78c930fba 0x21f41fd83291116) (w 0x634146886b027e 0xa40c38c9280df 0x3fd43ec82430242 0x21f443583fb1116)))) (q (q (q (w 0x42420c3c18d027e 0x169408289d514be 0x32440b815f0ff6 0x1d9c09f887d0052) (w 0xa7410e40c980de 0x1b1421984fc8487 0x3d14527868b095e 0x12bc556432987f6)) (q (w 0x1b1436887df0936 0x22fc17e8ab30d2a 0xca414a82a506a6 0x414121881702ea) (w 0x4292194c3fb0fba 0x1e4729809903ca 0x1fec19989d500c2 0x1c06486cb0652))) (q (q (w 0x21ac0c68745001a 0x61c3b3813f10fa 0xca203cc28d00de 0x127a064c273014e) (w 0x169438586d31c8e 0x1f7401480e1102e 0x1f456787fb0192 0x61c03c80ff00ee)) (q (w 0x21ac1fd806f0ece 0x1d1409f887d000e 0x2492037c28d031a 0xccc037806113c2) (w 0x1de20f88b480df 0x230203cc29d0f3d 0xae203bc60b00ee 0x114a064c88b1fea))))) (q (q (q (q (w 0x21ac05d841308ee 0x61e3ce842a81c3 0x6a0c6c93709f1 0x21ac44f82690a42) (w 0x4e425c8819117e 0x1a244c784f907aa 0x1d143a381570cc6 0x5419984fb030e)) (q (w 0xcf200dc06f0f12 0x21ac18282ad014a 0x12e440c88c1117e 0x205c00a84f909c2) (w 0x168c7ed87fb0052 0x1bc3c4801b0fba 0x61e3a284fb027e 0x21f42d183d10ff5))) (q (q (w 0x205c0378789027e 0x230400d87dd0052 0x1f7407982950c16 0x1e2200dc1870036) (w 0x3f6c1ac806f0b6a 0x1e2409f85a30ff6 0x6c0bd881700de 0x3f6c18283828037)) (q (w 0x1d1c50c40f38ff6 0x205c28f8744830f 0x1fea146c74702f6 0x1e2215cc87d123a) (w 0x4fc43e806f1856 0x57c01488170ff6 0xcfe16f87888653 0x3f6c0148817052a)))) (q (q (q (w 0x347409f806f0f12 0x183c492800d0562 0x1312158c3291182 0x263c1df844308ba) (w 0x294331856b0cbe 0x21f444d83fb0af2 0x3a43a287fb0f12 0xd3c158886a869f)) (q (w 0x4e4277806f027e 0xca4460860f0036 0xac619488c11f8a 0x17d2194c6f71a65) (w 0x51433d831b0a8a 0x1c1415c8117056e 0x358c36389950cce 0x21ac45f84df07f6))) (q (q (w 0x116423b84890856 0x1e2409f887d002a 0x6c15887dd00de 0x5e427d8179011a) (w 0x13ec40c84f8811b 0x12e445f4145802a 0x5427088c10fae 0x2343a282b10fba)) (q (w 0x6c0a2886b07f6 0x50a0bcc13f10fa 0x11646474095812a 0x514435817909fa) (w 0x1d1400d813f10fa 0x6e0378789011a 0xac43ee808d0519 0x6e03787890036)))))) (q (q (q (q (q (w 0x2363fd8fdb179d 0x276c43e86bd1ec9 0x54c331898f0cc2 0x1e2409f801b1f62) (w 0xe426a414380de 0xa8c175830b0aca 0x234117822d1566 0x1a443b3889b0ff6)) (q (w 0x183c7d881530cc2 0x127c2578b6f117e 0x19844ed887d13c6 0x4fc00d8fb102a6) (w 0x50c435806f0f12 0xbf45b487448073 0x2acc14a82a50a8a 0x17b430787fb011a))) (q (q (w 0x54c330869104e6 0x1e2409f801b1f62 0xe341bf414580de 0x11d45b784510bfa) (w 0xe41f98145117e 0xe60a1886b002a 0x1c23a85190665 0x22d20a2c00d002a)) (q (w 0x51449241798ab2 0x5e430e867b117e 0xe446084bb093a 0x26ac4ed876710fa) (w 0x6c7d881530cc2 0x21ac0378789027e 0x146449240398286 0x343a384770666)))) (q (q (q (w 0xe4058886b002a 0x1e003806f0f12 0x4fc3c48fb1041d 0x1f740378029102e) (w 0x334a01cc01b000e 0xa440b81438b4a 0x6c7d880070fba 0x183c0378789027e)) (q (w 0x168c0a140398072 0x1bc3c4801b1f62 0x50e01c8817027e 0x50a0a2c3410cc1) (w 0xe0438141798b7a 0x11642158b510666 0xa40be87dd02f2 0x3ec400a80e10286))) (q (q (w 0x4fc03787890036 0x1dc3fd40e18072 0x26ac4ed86910b46 0xa43ee8c330cc2) (w 0x159a03bc74510fa 0x50e7d887dd0b46 0xaa415382330881 0x198419e81df0d22)) (q (w 0x21ac50a80a5164a 0x168c17687fb0b4a 0x249445a814304e6 0x1d1403b88170666) (w 0x1d9c44d806501c2 0x1bc3c4801b1f62 0xa3a00dc039027e 0x205a01cc0b9048a))))) (q (q (q (q (w 0xa540378029067e 0x269449240398072 0x97a03bc245019a 0x3fd458c80cd9196) (w 0xe43a2807710d6 0x1bc3c4813f10fa 0xd6201cc01b1116 0x38643e8077896a)) (q (w 0xa541668345102d 0x2dc4465869b107e 0x15cc0cd834a8287 0x1ab42ac86ed0dfe) (w 0x23045a183bd04b6 0x11647fa845b0286 0x26ac36c80e109e6 0x2dc433088cb13b6))) (q (q (w 0x21ac445887d1136 0x6c09f80e90bda 0x1bc3c480390fba 0x131c0668b7081c3) (w 0x21f400d888b01c2 0x21ac01c87dd027e 0xcc2070c06f0f12 0x17d42798d4704aa)) (q (w 0x198c46588e10db2 0x5e65b889990287 0x50e0a981431555 0x21f400d80771115) (w 0x2db42794077827e 0x6c445806f0f12 0x2ec229407780ee 0x1dc22c88d90337)))) (q (q (q (w 0x1de07084130036 0x10044ed83bd0939 0x12d40a989e30cc2 0x182c3a288c108ce) (w 0x116422980a10176 0x1e2443e889b00ca 0x10fc00d888b00de 0x19609f80e10826)) (q (w 0x33605180cd02a5 0x3343a2847d0335 0x384209807700ca 0x4fc43e80390fba) (w 0x6c445806f0f12 0x19607486408073 0x1ab203bc0e906d5 0x3a44dd40cd81d2))) (q (q (w 0x54e07486b081c3 0x18ea0cdc0e90c6d 0x3a4629420f81d2 0x8ce07485d0845b) (w 0x3e7212dc0e917b1 0x3a41fc425f81d2 0xa3e0748312851b 0x3ef2151c0e908d5)) (q (w 0x3a460b42a781d2 0xe07480028553 0xc42158c0e9066d 0x3a433b42b781d2) (w 0xae655a8d4681d3 0x1a2185c0590dad 0x534596431185ba 0xcc601485148627)))))))) (q (q (q (q (q (q (q (w 0xe620a0c00d0281 0x172c4e943378052 0xd2e317890a867f 0x19ba068ce5901a1) (w 0xa4823434f9eba 0xdae014843686b3 0x37821ccc02912bd 0x9cc41643b58052)) (q (w 0x22bc4908b40877b 0xfc60d281c6877f 0xfe6058899116e1 0x10064fd80b10475) (w 0x35a2209c29505bd 0x313c2fa44338382 0x24542714437853e 0x119e0b9894e88bb))) (q (q (w 0x231a235c1af1661 0x24f45404137826e 0xb9401a82e6893f 0x128626b8342806b) (w 0x197c348856505d5 0x2dc41fd84b98cc2 0x1414294801d0162 0x13161178273116a)) (q (w 0x7c618681f10c45 0x42c25985a71689 0x1a040cd8077046a 0x10a4045864d0c9e) (w 0x954072801900ce 0x19c622865280cf 0x1c343458a6704fe 0x11a405187b7050a)))) (q (q (q (w 0x216c152873480cf 0x22e6fb837c80ef 0x3962c589b90eb5 0x26cc46990a106f9) (w 0x66e6bf8ca88217 0x29da11ac73d0105 0x14cc00b820d0512 0x9560c98363032e)) (q (w 0x64a214c58b1e59 0xfc467f41939e5a 0x16340c941eb83d6 0x17da0c9c2550d66) (w 0x1a34382826917c2 0xe0422286c7132a 0xa94053850500a6 0x3d1430a8cf084ab))) (q (q (w 0x17d42e184e287e3 0xe3c1f889810e0a 0x7430682a500a6 0xfc6282802904aa) (w 0x25ec0fb8eb30849 0xd6c1108cf1008a 0x281419984e30b96 0x642022c5ed01c6)) (q (w 0x1146258d310842 0xfc405080a313a2 0x743068505072a 0x64a022c02904aa) (w 0x38e5628ddb002a 0x34720c9c9170df9 0x2a7c17541f79a8a 0x3dc416f42559262))))) (q (q (q (q (w 0x151416f435b900e 0x7042098f9e87e3 0x2acc49d89268827 0xa540d9827a884b) (w 0xbf40ee83510422 0x1a2c34a8ab305d6 0x55a13dca53045e 0x4343f2428d851a)) (q (w 0x2ec06244d39016 0x135607b873a818b 0x144411289091c59 0x2b042398475125a) (w 0xf5479684fb09f2 0x11ce7308766844b 0x22721c6c38d06ed 0x75610a821703aa))) (q (q (w 0x135e20881190959 0x1b5a26fc459115d 0x175c02344e1800e 0x13f62e185f0808f) (w 0x1446156802715a1 0x3d3a28ac25b199d 0x5c402b8bb51b62 0x234c62580168a33)) (q (w 0x102228fc1711bfa 0x584161801700aa 0x5c402b81671aca 0x1d920b0c2dd0a3e) (w 0x1b8c32e816720c2 0x360443d90031a8e 0x146445d817102c2 0x38f47a741619222)))) (q (q (q (w 0x5c402b8b0706aa 0xb0c07e83528813 0x15c20482231e9e 0x24440b0845902e2) (w 0x5c44698dfc80af 0x5c4da8dfc81fb 0x15c3fc80fd1386 0x9443d405782e2)) (q (w 0x3f630786151176 0x59c3b2810104f5 0x1e1c01487db0442 0x13bc07e416180ae) (w 0x88c0b087f88447 0x442cf41619222 0x59c3fe85f88447 0x58401482210b46))) (q (q (w 0x22ac51281610c16 0x182c47688ba84f7 0x15c3c388af08b2 0x9ee13d816110f6) (w 0x215455b81670b01 0x21ec086891104f6 0x58402b878703c2 0x9ee0b085a30ff2)) (q (w 0x21ec30782b91175 0xa43ed827b10d2 0x13ca15cc0570f0e 0x247446586d906be) (w 0x9ec43482b90ff2 0x15c3c380290fb6 0x164c178440990f6 0x1fe2178c91d0cc2)))))) (q (q (q (q (q (w 0x22d445d82f10b46 0xd7c7e9883f0b82 0x117c45c82cd0c0a 0xa43ed840908b2) (w 0x9ec43480570f0e 0x16147b142f190f6 0x1d944fc86611356 0xb343028e450b82)) (q (w 0x116422d845f1172 0x183c15c88bb2006 0x1f6c13d8869112e 0x21ec02b87870052) (w 0xed215cc2f11156 0x3e6422f88b9059a 0xae449281670eca 0x1f6c13d886905e2))) (q (q (w 0x21ec02b87870052 0x22e472287648573 0x1b0c4f1845f0206 0x1f6c058860f2006) (w 0xfec02b87870052 0x9ec434887b0572 0xa545aa8764859b 0x15ac4cc9003096e)) (q (w 0xb343fc822f021a 0x2c443d82b907f6 0xa43ed827b10d2 0x407202bc0570f0e) (w 0x9ee27883e30702 0x15e02b816103c1 0x32e20880cb08a5 0x1471d81d119fd)))) (q (q (q (w 0x5c6258a9c800b 0x5865af8405194e 0x746199846b03b5 0x135c11083dd0ddd) (w 0xe1c4578481124a 0x584208845103a2 0x20dc3c3867d0eca 0x1fe4117860d1176)) (q (w 0x1401487db03c2 0x1d0c23488b90c2a 0x116427780571caa 0x11ac0e38d2482c3) (w 0xf9c45a82210ffa 0x27a402a89bf10aa 0x32c00b81271896 0x183430a800502c2))) (q (q (w 0x116472a84691172 0x15c3a1802909de 0x88445885f8800b 0x2442065c029124a) (w 0x32e0f080cb1a36 0x22d2093c2211221 0x586455858514ea 0x3d2c0e3c9390f0d)) (q (w 0x14d42fb870f0cce 0xa9409381db02c2 0x1f6c02b87431172 0x11400280cb0052) (w 0x32c45c800503c2 0xa43ed80570e86 0x32e02281e0800b 0x168464d83351e1d))))) (q (q (q (q (w 0x13cc342826882c3 0x25ec33785810366 0x746110860f1b62 0x29d415cc535023d) (w 0x21ec15281d11176 0x22d4036878707aa 0x1d0c434800507ce 0x5a401487db00ae)) (q (w 0x1b61ea858d1156 0x308464e89b90f0d 0x1fe4462859b0cce 0x9413586c30dc6) (w 0x387480b90031a8e 0x13bc2c882210c5e 0x1d0c053800510f6 0x22e401487db00ae))) (q (q (w 0x5a642a88691222 0x734074851d1f65 0x9a45c485f70032 0x265434686d90e0a) (w 0x66152889f0d8e 0x1a2c7a2810d02f1 0x1e1c7cc828500ce 0xa9400c83810d7e)) (q (w 0x21ec44b87b302d2 0x1d0c43480a7000a 0x215401487db00ae 0x7641cf401980da) (w 0x18bc2d089d70a2e 0xaa445a858f0442 0x400c258832d07de 0x2154002887b112e)))) (q (q (q (w 0x1f6c03081c680db 0x5a602b87430052 0xee409390411249 0x5a41f183e1071e) (w 0x1b427986e30cce 0x6400280291a52 0x337453a406d90aa 0x2b6c0938925042a)) (q (w 0x172c3fc89c9074a 0x30cc0b48787067e 0x1b8c36c866712da 0x1b43b284b709e6) (w 0x1d0c01487db10aa 0x64002887b00ae 0x3274300401987d2 0x9ac59888bd0b36))) (q (q (w 0x387407e90170c26 0xa42c882210c5e 0x11a448888b910f6 0x1d0c277801908b2) (w 0x5a002c00500ae 0x114c22a84110722 0x1a6c51340199896 0x17b41398f451302)) (q (w 0x8bc1404057800a 0x220c662887280db 0xfe207ec75f1016 0xfec086865f07b6) (w 0x2202093c88110b6 0xc146444169990a 0x3d144c08bda82f3 0x7364ca8bda838f))))))) (q (q (q (q (q (q (w 0x74640584d30521 0x14240a5879500cd 0xa443848497021a 0x52e1fd86c31dbe) (w 0x52c3e88bc50fdd 0x76680c8c848297 0x2532135ce631a8d 0x23842fb4285814a)) (q (w 0x1dcc09c80668553 0x1f143ca87f30c52 0x165428d853a80cf 0x12cc06682330dd2) (w 0x110c2798d4707ea 0x2cfc470898f0db2 0x236c08686631196 0x1f543e887c50ee2))) (q (q (w 0x1dd2119c2a5055e 0x2ae414841d183a2 0x15f43e887710f8a 0x220a0e8c1d10052) (w 0x1b1c3878c8515f2 0x14d41548662855f 0x263c21b84428553 0x198c166c8e10d12)) (q (w 0x379c6a342f197f6 0x1fbc14e878a865b 0x294647880b0fa2 0xcd60148cb4814b) (w 0x71219fc0051111 0x21ca0e2cf531282 0xb3447e435f91d6 0xed634d8a98870f)))) (q (q (q (w 0x278a178c0b105e1 0xb340b443db8206 0x5a64c78e51131e 0xf9e263845f0c59) (w 0x278a1f4c5391de9 0xfec08688a301d2 0x269c4b4845f0162 0xce443e40e98622)) (q (w 0x102652882808623 0x40fa036c0b100d9 0x2c467344378162 0x1b9a228ce211346) (w 0x247440044698436 0xd0a24bc8830fc6 0x49c3ff44b1862a 0x3a6437141278162))) (q (q (w 0x1f1431487fe8967 0x134e0ea8d1c896f 0x50e058829f0285 0x13c625a861b1239) (w 0x146646085831175 0x33aa28dc5831111 0x38fc5fd451d8702 0x14862a388648a3f)) (q (w 0x134a29ccfcf1145 0x1092269c1c103ee 0xc14559453b8606 0x150e40d87e1118e) (w 0x153e16d8d1103ed 0x17ca2b2c0a114bd 0x15942fd41f383e6 0x22841ac45678626))))) (q (q (q (q (w 0xa542074359818e 0x198434888cd0b5a 0x400c55b440f91b6 0xc14212456b8eb2) (w 0x7ce0f9833c8ae7 0x3cac7cf8f550081 0x1c3c0f940418382 0x179c31a41f391ba)) (q (w 0x297c0fb8da305fa 0xa540f980a11292 0x1a4c29a837f0082 0x141454486d517ee) (w 0x103a0f9c1c11426 0x103e08683050aca 0x8a443080d905cd 0xa541568f2b0e96))) (q (q (w 0x198434881c11426 0x103c463892b05be 0x7bc3fc810d03e6 0x7ce26d858b07aa) (w 0x19c4173c8610e85 0x20dc65e8a710bc2 0x15962c583d51512 0x150e0868fd10a85)) (q (w 0x7cc668810d0ac9 0x103c27141f389b6 0x136e013860b19e2 0x15962c583d50ad5) (w 0x29c430583d109c5 0x136c5f98cf1197a 0x10ec0f9858b07aa 0x137c03441f387aa)))) (q (q (q (w 0x216c1ac902289b7 0x104c06381f686b3 0x1fac4958bdd0e6a 0x2bfc4a4456b90b6) (w 0x7042b58da31296 0x53415d88070a0a 0xa542fb456b83e6 0x265427287050082)) (q (w 0x136404b8c870ea6 0xe04349853500d2 0x3ab436a8d3117ee 0x1fa43ff87f10382) (w 0xe3c75645798a0a 0x161632a8a008aff 0x7dc209458f8382 0x7bc1c08ec10142))) (q (q (w 0xf7a2cac5051d5a 0x198c1d2898f1f36 0x16a61fd892b1ebe 0x15fc03483fb0b29) (w 0x15ac2828579021a 0x133c5d987488af3 0x1a4020829501e2 0x7bc69886930702)) (q (w 0xaf428281c11d5a 0x3cb45db887f08b2 0x1060f9856b0af2 0x7cc0a682bb06b5) (w 0xaf64308ca08577 0x2c43ff84d9070d 0xaf4396435b80d2 0x116416680a50cc6)))))) (q (q (q (q (q (w 0x1a4058835b10fe 0x1ffc3e285310ca2 0x10415d87e90fca 0x141432840a58a0a) (w 0x8bc05884b8857b 0x4343f088b9123a 0xa7c614435b87f6 0x16a44d3845f045e)) (q (w 0x10da1c3c10d029a 0x1f1c40684b988be 0x8fa1adc35b070e 0xd6c43f8459086e) (w 0xaec05282bd00d2 0x34c2020c6130082 0x239c5d040a58322 0x222422f8b508577))) (q (q (w 0x182a1adc8b90fb6 0x30ac42e43878082 0xe1c0f987eb100e 0xaac4f887968ad7) (w 0x1042b5838f05da 0x1fc426c8d468af3 0xacc7b98a188aff 0xa5470a8a171af6)) (q (w 0x15e40a681c10076 0x65a2bcc0410fca 0x16561558ead13e2 0x28643e180a103ed) (w 0xa5470a840f142e 0x15e40e0803b004e 0xcb22bcc041070e 0xf2c5d9432d88b2)))) (q (q (q (w 0xcb43f8897707be 0x1f943ff88010a62 0x3f7c5c5432d88b2 0x2d044ed80bb018a) (w 0x3d7c49583f30cc2 0xdcc1d883a500be 0x22bc5b2890907c6 0x2b4416f40c5871e)) (q (w 0x43445780c508ee 0x315c1548c2086e7 0x11dc1ef84d515a2 0x1f1c40d80c509de) (w 0x1c4c22c832d06e6 0xe1c02088af071e 0x15fa062c5790ad6 0x11645d942a99bce))) (q (q (w 0xf7c5d084f50796 0x36419e432d8576 0x265444f433d8626 0x1cb42bfcbdb06e7) (w 0xcb41c0833d10c2 0x1f1429880b10552 0xe1c3f287ff1002 0xaa62bc80690ad6)) (q (w 0x30c44881430fc5 0x2d0c4d84143914e 0x2e2c438814307a2 0xe94495866113b6) (w 0x231a2d9c10d07be 0x51448e41438286 0x16d608687e110e2 0x12d46a383410db5))))) (q (q (q (q (w 0x16f608689a70fa6 0x16f414f80b11199 0xd6c0a183050b6a 0x50e08685b30702) (w 0x207440d84f11019 0x1d2a0a1c1430f8e 0x2c45ed833d10c2 0x125c3f188cb053e)) (q (w 0x2ef41c2433d918e 0x1f6c2be87510976 0x2184780435b860a 0x29c414f8cc90682) (w 0x24740588661119a 0x43419e830506b6 0x227c1bc81a6867b 0x2184268872f0922))) (q (q (w 0x26ac4c7841f0eaa 0x1984331869113b6 0x207440d8815123a 0x50c2e6833d0f8e) (w 0xaa42bc8069070e 0x106020856b018a 0x1f2c4238aa307a1 0x15e402088050fd2)) (q (w 0x14147564041870e 0x3ec50c40c5871e 0x118400982950472 0x16474e87a90436) (w 0x6fc2828b530b1e 0x212c40580c50382 0x31630581f30082 0x14d454088e30be1)))) (q (q (q (w 0x187a0a1c5c30b32 0xc140a185690f4a 0xbb42ca41438b86 0x100c62441a7871e) (w 0x55c35286bb0156 0x2e241f684bd01c2 0x220443a887312d2 0x21847668a18837f)) (q (w 0x159c0d38069037e 0x1b1c371869b1196 0xec14a88dd068e 0x220c18288290a2e) (w 0x31442586130fde 0x316020880b03e6 0x34c461e845912a9 0x192c46a41bf915e))) (q (q (w 0x212c28281bf00d2 0x202c440829f03e6 0x1fbc06287d1045e 0x167211cc60b0082) (w 0x24241f183cb0416 0x17dc29a8d3d16ca 0xaa6457838f08b2 0x238415481f900d1)) (q (w 0x220c18285b10d3e 0x3143e8829f0472 0x212c3f7880b1102 0xccc020c1f30082) (w 0x116445784d8818b 0x8e6020897083e7 0x1a2154c50507d1 0xbb622c845f115e))))))))) (q (q (q (q (q (q (q (q (w 0x104154433d9762 0x1047ed83f08553 0x14c45d8435b8552 0x174a1c3c1f30ffe) (w 0xb7a0c9c22f0326 0xc0417f81930536 0x64e08685170942 0x10dc35b854d01d1)) (q (w 0x8bc447806907f6 0xfbc4d840e98fc2 0xc0626d8bb085ff 0xe1c08682ff05bd) (w 0xbfe15480c506b6 0x1f4419c829f0601 0xbfc440887d10e6 0xbfe15480c50082))) (q (q (w 0x1ef445185830325 0x2aaa180c7e10ffe 0x186418043878e8e 0x1d42180c7ff0a86) (w 0xa7c1e8c4ff0332 0x8bc1c343018602 0xe1e457823f08ee 0xe1c0348ed307a1)) (q (w 0xd6c11c810d0602 0x30dc17f82a9018a 0x17bc19440c58082 0x10dc48e89990cc2) (w 0xa2a17fc0690553 0x22ba062c041018a 0x182c28c43018a02 0x31402082391856)))) (q (q (q (w 0xa9a062c041186e 0x17c18542398c86 0x104062828a80bf 0x1424032825e8083) (w 0x424083818b015a 0x24fc63b875d149a 0xc142e180c58ae6 0x117c1ac8068820f)) (q (w 0x2c463b418b90b6 0x1db2185c891054f 0xa9e3a88a1b054e 0x13344a185510ea9) (w 0x102194c4ef092a 0x113c45043598c1a 0x297c46b8d0086b7 0x1c3a1c3c3050202))) (q (q (w 0x31c03443d18e22 0xab422f8d1d0e86 0xf442f985f1052a 0x141436a85350b16) (w 0x8a467e40c78b86 0x17c414a87071e56 0x31c42a818b02f2 0x14d427183050b86)) (q (w 0x141436a81c10c1a 0x138a063ccf11512 0x8bc14f860d020e 0x1d6467880c7197a) (w 0x31e5f980411512 0x312c69883490321 0xa7c0df410798f2 0xada0c5c8af047e))))) (q (q (q (q (w 0x3a8c38786a31676 0x170c14a85f11912 0x183429a880108c2 0x7cc3cb86d50382) (w 0x1fcc3ca87ff0fe2 0xab62828c791896 0x1204256802306b9 0x231c1c3876b0232)) (q (w 0x704306840b0712 0x31e462586e51d5a 0x29240838069055a 0x11847d240238a0a) (w 0xa5415bc1c1055b 0x14145248c791896 0x14d447f815c8693 0x292408386d50c1a))) (q (q (w 0x8e01183490a0a 0x18345688c77118d 0x64421080a10176 0x210c6258d31072a) (w 0x15b411c41078fc2 0x64638f8623078a 0x231c1828e870fc1 0x1ffc08380690c1a)) (q (w 0x10406380230a0a 0xecc3b48cea820f 0x31043f488af071e 0x183448088008473) (w 0x31c01181f30a62 0x15a1a4c1070082 0x15e44487db0162 0xa7c3f1845f0285)))) (q (q (q (w 0xd240c580691362 0x31c08380410046 0x1f8a1aec3590a0a 0xe1e22f8179178a) (w 0xd741c3830b0fa5 0xd240c5806906b2 0x31c0118505020e 0xb8c45c41078082)) (q (w 0x160c03d86d685c7 0xb8c14f805700f7 0x21b44b88069170a 0x141401181070476) (w 0x8e02080c71896 0x6fc2108c5515a1 0x15e3e3881b1896 0xc3414c825f13f9))) (q (q (w 0x41e3cc880f08be 0x8bc67e866117f5 0x41c40d42998b86 0x170c14c86c10f8e) (w 0x1a422f860d103a 0x8bc5c2879b00ae 0x312c28281ef0f8e 0x206c3f28041018e)) (q (w 0x8e011880d102a 0x8e01181e10081 0x2fe407b85110e65 0x14d43e783050b86) (w 0x284c5fb84e31b46 0x70430682050daa 0x8c0208a8919e2 0x1040f08bf30a0a)))))) (q (q (q (q (q (w 0xa54078854e818f 0x2d4c63c8c4b056e 0x1f3c27c84f50a0a 0x10452483590b9a) (w 0xfa401380c70046 0x31e02081e10a0a 0x132c2e681590f9d 0x1d9207bc0230082)) (q (w 0x170c34e810119fa 0x138c1178927084a 0x3645448cf1197a 0x138a083c0c706b2) (w 0x1d1c3068cf118ee 0x41c27f886115a2 0x41e06380230082 0x211c25680ff0ae5))) (q (q (w 0x1fa430688430f96 0x3dc083836706ca 0x78419980c70082 0x1a207bcbf30082) (w 0x1ffc298823905e2 0x13d411f84590a0a 0x1041ac85cd0f9e 0x8c07b83d51e5a)) (q (w 0x1d1c5544107818e 0x4045a841ef95a2 0x1a41ef82a70702 0x7bc2158477075e) (w 0x41c117845901b2 0x17343e784f5047e 0xf54796804106b2 0x7be063802301ee)))) (q (q (q (w 0x9f463b8981026d 0x7bc4308ad10e8e 0x13d411f8107045e 0x10479685cd0f9e) (w 0xd6407b83d50046 0x31c11d4107818e 0x41c4b84137820e 0x151414f862c83df)) (q (w 0x81463b8518840b 0x1a409b80b103de 0x31c282810710da 0x1040f0835901ee) (w 0x2b4428e901c820f 0x141427a886108b2 0xca42a887550162 0x1e6c02b80690162))) (q (q (w 0x8bc1ac881d170a 0x3dc62580230a0a 0x206c3f288050082 0x78406381070f8e) (w 0x16e444440238082 0x8c0ed404190f6 0x31e0118f5a80af 0x7a07bc0231f55)) (q (w 0x8c07b801f8556 0x19cc070405780ae 0x1c6c02b855c820f 0xa7c16f40578046) (w 0x3dc7b3810d026f 0x183406380570046 0x2604347825480af 0x8c02b909883df))))) (q (q (q (q (w 0x7e00f81da80af 0x1574117829f0189 0xc1407b85c3003e 0x1c6c0118f5b00ae) (w 0x21843a0401f8046 0xf5479690930ec6 0x18347b3405783b6 0x38345ee8b19021a)) (q (w 0xf4236842b00d2 0x17f41ea84f51e5a 0x7c01181db1eb6 0x2494011909901ee) (w 0x15a41d440c58046 0x50e48181428473 0x1a744d58621095e 0x3d6c18285c31502))) (q (q (w 0x31400f802301ee 0x8c83c8023124a 0x354424383e0803f 0x1434285861e818b) (w 0x95622f8bb281ef 0x8c84c801f0c15 0xa646158f668533 0x7c0f08023018e)) (q (w 0x31e25a8ba4803f 0x7e011801f20f1 0x180a14cc5490641 0x1b52153c5d9058e) (w 0xad468a42f18a0a 0xc3623c8bd48617 0x29b2190c2bf0e01 0xb441638e190aee)))) (q (q (q (w 0x8fc4f28fd3035e 0x8e470c43298a7a 0x6bc18282950b82 0x8fc3f18fd3170e) (w 0x10c423e80d68473 0x2e005801513a2 0x13ea1a4c5c11359 0x5f44a741ff83fe)) (q (w 0x215420f875a86b3 0xa419a87d286bb 0x1154202838c866b 0x65c052436788a6) (w 0x18240b38750814b 0x53401481571a92 0x183478387e2870f 0x23842d085350be2))) (q (q (w 0x8ec11083870cc6 0x13bc01489a70fc2 0xf0c0668bf0870f 0x111427983f70042) (w 0x275a066cb4d0a72 0x3341f38221133e 0x7240d984ef00d2 0x1a244c786d900da)) (q (w 0x198c465829511c2 0x2c428b8bfb1692 0xe1e1c3822f00d2 0x8ec60f85cd06dd) (w 0xa43e987cb047e 0x11143e7890286df 0xdc41c083630712 0x1a244c7806d0366))))))) (q (q (q (q (q (q (w 0xdbc0588bfb0cc6 0x7841c381f500d2 0xa042d385f086df 0x3a742d081b30a6a) (w 0x2d3433188e10d12 0x1f1422f80b117f6 0xdc64b882210052 0x14d40d98a7d0e59)) (q (w 0x2b042d08e9d02fa 0x25c411083710fe2 0x1a401487c50fd2 0xdbe1b787ff03c2) (w 0x312c21089d10149 0x1ffc27e8800814b 0x1c343458281045e 0x183405280a10cca))) (q (q (w 0x30f40d98535072a 0x8fc22c85051a62 0x784014836f115e 0xd5c79e852e814b) (w 0x3321b7c295054a 0x263c36c806d0392 0x198c46588e10d12 0x8bc0588bfb1656)) (q (w 0x1f1426c80ee819b 0xa427783870fd6 0x2d3a077c069014a 0x182471c810107b2) (w 0x1f4c289875106b2 0x53401487cb0f9a 0x7b4334437180d2 0x42401a82eb04ae)))) (q (q (q (w 0x7240da8675041e 0x1b422281890042 0x2384344898f0a72 0x198433183fd0d22) (w 0x2c45fd8b4d1656 0x133439841c9845e 0x5f44a384f71182 0x116445f84630e8a)) (q (w 0x13342a8875a83db 0x5f44a384f710ba 0x161c42d84630e6a 0x11640a68d1903da) (w 0x390c0b3876083db 0x95e3e0885a841f 0xdbc1ab817b0ed5 0x4041078b49052a))) (q (q (w 0x7240f682210f06 0x1a41b880b1045e 0x169c4708af68203 0x2fec5a68b2b0cc6) (w 0x38dc39682a50162 0x1ffc3e287f106b2 0xa407781010fd2 0x3be03480a50a2e)) (q (w 0xd9a080c0a50665 0x59c3ad41c98766 0x1cd4306885d1d66 0xa43e6885b0146) (w 0x1cd40b38bd083db 0x7b411080450f06 0x1f34080814d03c2 0x116052885b0052))))) (q (q (q (q (w 0x54c3d1803300c9 0x300c22983bb0822 0x28405480ad0392 0xce3d08821109e) (w 0x8840b38bd10f05 0x116481184650066 0xa43e6885b008a 0x53405281e101de)) (q (w 0x162c00240338202 0x11401987ea808b 0x25ac6044033814a 0xd6426a85e117a2) (w 0x20843e6885b109a 0x78407780330052 0x1c8a022c0a5029a 0xa843a384f90aa2))) (q (q (w 0x138c41b822f06b2 0x162c3068cbd03ea 0xcc1998029008a 0x29467880a503c2) (w 0x116014823a8067 0x19643e84b9117d 0x3344b4845f01d1 0x1a402280650b06)) (q (w 0x1961ea84ef0052 0x145c032850510d9 0x2472032c9230066 0x30dc28c83e70406) (w 0x28c458a40a589de 0x14a054c4ef0bf6 0x43439c84cf0702 0x292029c0b1204e)))) (q (q (q (w 0xcc03480450c16 0xe402f404580ca 0x4342c183e3014b 0x1141c78c37000a) (w 0x1164b880650066 0x1f144d385a90fa1 0x19603484ef0052 0x59c39c82a50295)) (q (w 0x409c189810d08be 0x2c401482210f06 0x1a4019804500ca 0x1fbc0f98c8c819b) (w 0x1a403280b1019a 0xaf2032c4ef0066 0x19603280450066 0x199c0bb84a302a1))) (q (q (w 0xc3c37183550ea2 0x1f8c2de8d4705fa 0x2eb4110860b000a 0xa411f89a70fa2) (w 0x1142778033029a 0x413c1ef40cd80ca 0x19ba074cb510702 0x21dc292835105b2)) (q (w 0x29d4074810d00a6 0xcc01480a902ce 0x182c1108fe90162 0xdea029c04500ca) (w 0x390c06185b502ce 0x14029896908be 0xcc01480cd0c16 0x1a4032804509de)))))) (q (q (q (q (q (w 0x1cb4119806680a7 0x7cc25b80b102ce 0x14c3ff87ef0f8a 0xcc0a6802900d2) (w 0x14e032804509de 0x114029822120a1 0xa465e40458066 0x196022833280a7)) (q (w 0x1cd4033c3271091 0x8042f081d311de 0x4342c58db114ea 0x10ec54480050c26) (w 0xcc02280530442 0x1960228cf100ca 0x29d439a80770571 0xc3c1a08b988153))) (q (q (w 0x12d405481670eb6 0x14271810d0b16 0xccc21d8a8919e2 0x11403280530c16) (w 0x5ec64c40058066 0x140c3f1404590c2 0x1d441fd872b1752 0x22bc249806903a2)) (q (w 0x1f143f087d30fa2 0xa419d823f0f96 0x21b411782fe80cb 0x14144b882e3021a) (w 0x1a3415740c3986e 0x1ce423182a51e8a 0x220c2a8875f10c2 0x33641480b1045e)))) (q (q (q (w 0xcc00280c300c9 0x2edc06640c3829a 0xd7c086817b1e5a 0x2c43c190270626) (w 0x414403440cd87aa 0x1403280cd01d3 0x30c110814d0066 0xc4c14880e880cb)) (q (w 0x2b040be817b0e5a 0x1fa43ff87ef0fe2 0xcc061822100ca 0x140fa4065800a) (w 0x11601980448187 0x30dc0a6832508e5 0xdb41b18418819b 0x33433040e986d2))) (q (q (w 0x146448e804501df 0x182c03480c3186e 0x3a401480330476 0x3bc7bc404580ca) (w 0x113423b8473013e 0x11445781f50a32 0x1411d860b07aa 0x19407480290066)) (q (w 0x3b641ef404592e2 0x168474e859f0a4e 0x11601980450442 0x43411782a9024d) (w 0x7fc23b874680cb 0x3a60228332813f 0x10ea029c04500a5 0x14c022803300ca))))) (q (q (q (q (w 0x88404f878280cb 0x194034843b021a 0x11401980c300a6 0x14e0228cf101d2) (w 0xd72032c17b1109 0x30e4d589db0d22 0x162c1d385150ec9 0x2cd40f883f50186)) (q (w 0x1a444ed89ab119e 0x534058891d0cc2 0x4f43b240e9821a 0x198432c80c30b16) (w 0x3a4034809f11b6 0x182c271806501ce 0x33c465e810d0442 0xccc2c881f50876))) (q (q (w 0xcc002804500a6 0x2e1403d40058052 0xce6258505067e 0x11cc4a287470aa1) (w 0x160c41b86cf0f9e 0x14645c2822f09c2 0x183428289710476 0xa462580330746)) (q (w 0xfa019c333000a 0x40041408c9f0366 0x198c14a82190d12 0x28c610808d0f06) (w 0x160c11784c50e8a 0x8ec309810d1c5e 0x30dc282833f12e2 0x11600280290066)))) (q (q (q (w 0xe0464f88ef0a65 0xfe422c82950432 0xfec21b89990f06 0x8bc717810d0162) (w 0x30dc282823b0c26 0x1ed403480330052 0xccc4b88005008a 0x11645986988067)) (q (w 0xce0028d1b0065 0x7d42c180a5018d 0x284a029c10d067e 0x1b3c03282890416) (w 0x24743308053019a 0x78461b814d0802 0x1464014823b12e2 0x14e01980050c16))) (q (q (w 0x1642c180390dad 0x1ed44f0833f0ef6 0x25c4086805300d2 0xcc00281e1186e) (w 0x160028d1b0666 0x16bc2d5842307fd 0xa411081608067 0x1ae444f4039800a)) (q (w 0x1ffc396907b054a 0x14492405380d2 0x1ee0d9826880cb 0x13e45c883a11671) (w 0x89427d84eb12fe 0x8841cc408d86b2 0x212c061885c813f 0x24dc1ee8b00814b)))))))) (q (q (q (q (q (w 0x89427d84f90576 0x76c01c80648187 0x22c6874005800a 0xe64ab80612142) (w 0x3622032c00519c5 0x2c1c1aa8e151c7a 0x144fd822106ae 0x31e0c780388117)) (q (w 0x33654b808b8116 0x337a074c0051c35 0xc44a040ef8442 0xc6203853d201a) (w 0x2812080c22112f1 0x360421d4127800a 0x1d6c67684e30e9e 0x25ec6e28db1013e))) (q (q (w 0x2a2411080ef0202 0xc40938cf10b16 0x33419f808b03b6 0x216c2db8b8881df) (w 0x4f607781e0824f 0x254a052c0a50fd5 0x214a0a5cdfb20da 0x115c03f807d111a)) (q (w 0x16846fd80c10296 0x884054897b06ae 0x162c54484e30876 0x40203ec0e903b6) (w 0x29436d407f93ea 0x1a403f858b024e 0x51c305833f00fa 0x1f401881da80fb)))) (q (q (q (w 0x3bc04580cd027a 0xc404583348063 0x20842c5833e8063 0x1b5a03ec0310116) (w 0x1efc034407f970a 0x1bc03f8c4b13c2 0x1414494858300c2 0x5b40b8833f0052)) (q (w 0x2a5c0fa807d00ca 0x300426f80c880cb 0x146418783410db6 0x24643058473020a) (w 0x7840b8816d186e 0x160c19989fb12e2 0x19403e80051252 0x3492032c1f5067e))) (q (q (w 0x14710408b80c2 0x32611089b88153 0x3c42066c0290f71 0x275c62582fd210e) (w 0x32415281eb0366 0x18404580dd069e 0x3eac7ad87410442 0x5c419f80290b12)) (q (w 0x36c403e80a902da 0x3a630580650c5e 0x29d43fe8d510aa5 0x2eea077c22100c2) (w 0x26bc569802d1a16 0x3a4110808b01de 0x1f4054817102da 0x29f2074c1db00ca))))) (q (q (q (q (w 0x14140df806920ee 0x884337860b0366 0x5dc39282a5140a 0x3c343b980e900fa) (w 0x3be0328db1000a 0x6e447780670301 0x1f407782210cde 0x19e0328db101d2)) (q (w 0x34dc3468a370cd9 0xa5406e8cf12046 0x6e4477832713ae 0x162c110866f0366) (w 0xa403381710c16 0x36c4074833f00fa 0x1dfa033c0650c5e 0x3acc36d81e1064a))) (q (q (w 0x3763c6874d1802 0x14d408f80cb0efd 0x5dc3928a75054a 0x1f43c682ed01ba) (w 0x1dcc07480670f1e 0x3a468d800500ca 0x32e0028e1b00ca 0x32a06ec6a71281)) (q (w 0x2092066c065019a 0x408c53a8a8900ee 0x3343ad882f09c6 0x5c40b6858b0442) (w 0xcfc07480670196 0x1940a3806500fa 0x13e02784f880cb 0x19e45c889f0e85)))) (q (q (q (w 0x96a03bc08d0185 0x76a03ec3a707ea 0x2ce203bc17500ee 0x8c448984f50a8e) (w 0x1de03b80a8811b 0x166a054c197120d 0x324110801107ca 0x8ec2ae895d0116)) (q (w 0xc40b8816d07aa 0x19400287710f96 0x1943e98cb50052 0x2ee413440318052) (w 0xe2045c89f00cb 0x1272061c95708ba 0x32c466781f100fa 0x21ec45d8765020a))) (w 0x5f42a5810080fb 0x144fd40c98062 0x197 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,143617366974359995321851920390),(2,12953534495),(3,8855450546118566215735),(4,8892371074009248555143),(5,1121514517802959006),(7,98967590600843),(8,1941675),(9,98967590600851),(11,80273610948714),(12,8080646800015688384618),(13,131956496031856),(14,14362787926),(15,136352328269855),(17,1117019714067316767),(18,8892339555959957332059),(19,15503646784),(20,1581239),(23,1121520014421336178),(24,15033966778),(25,916177787546131378791088799762),(26,1414163272303001611),(28,932347388185796746),(29,1085494516138827890),(30,1139547061341700301),(31,1139547611030298790),(32,104580348519880933279154235),(34,1121528813870309583),(35,9187514493733734596722),(36,9187564036076602826866),(37,87421711753355),(39,8302016736099390718066),(41,614082943879771398753428652087),(43,1035951619554115608),(46,932332544376094855),(47,1080977719821459568),(50,767592644287603506904402681881),(51,103372307846716777690611767),(52,14362820694),(53,247616118444883903609112182790),(54,93695994163116321102151711),(55,131952066846832),(59,8892366595150377918650),(60,11806208973589176360985),(61,11437733493363985276953),(62,4237612590693947517292297382620011125315067963),(63,72544072590567129333448816),(67,4612095886679368613917),(68,873791246241448070),(69,846844687145160997130964754457),(70,623997044324469264367339823298),(74,544758000112454044295042850954),(75,36574249231378683204780061),(76,8523359635189951357043),(77,16980508762),(78,465519862336850895076083253388),(79,623996742092847706079396855960),(82,126039814835736222025089102),(84,74962256293700565766062214),(90,132503433461929),(97,9298091360537799811196),(98,9298276038363789779086),(99,113811937034399),(100,132504104681625),(101,131954348867742),(104,869293695941451929),(106,968376186748067955),(108,1135012671697158205),(109,963870386419859607),(110,1121528813870022824),(111,98968060395688),(112,213311967363148),(113,7932924208294927843466),(114,6494019613304059420700),(115,1135020366264770651),(118,604180330333784201347477020825),(121,4868318102953192130084776423186457),(122,972877036053012630),(123,208915598712892),(125,69823509827029155035996183),(126,76170591758956942238367832),(128,1085473625552027808),(131,162184676671564),(133,932333094467510425),(136,87421711728779),(137,623997044324473768516387455091),(138,986376289995956366),(142,8080642278820653785222),(152,1117019163707097185),(153,571996610391470020608471343159),(154,7932852140254388469906),(155,544971292730974234),(159,131956093378672),(160,842272646859301011),(161,596755109130037024306250653755),(162,86745039725303814443991066),(167,1121499123834839191),(172,1687747),(173,104576695600647841765367834),(174,7626810007714493832351594782195768),(175,131953946189936),(178,132504910045357),(180,69955653855569445169670854628402978838),(188,37783396492985339442847800),(195,8301719416050544992287),(197,4685796232328693435870563699007547),(198,123708950970510),(200,4817131121846527992575238000453777203944292386),(201,2575904870425032434676926161543203587260432415),(202,873796743799586950),(203,124804368777350),(204,35738087579677),(205,475417337985142375432093515840),(206,752136875589967894),(207,409863304178499615),(208,873793445264703622),(209,873797843311214726),(211,8523364149785634726002),(212,36573585126071831024336951),(214,9187564032778806100141),(215,1121528813870317745),(216,98967590600846),(218,1324114368224616454),(221,9187320822454533054599),(222,1040455771018895529),(223,4685796232328693161147684136353847),(226,9187518993483057954984),(227,299616248522718419864634204182),(230,188574364868633),(231,10201473048),(234,101716906524814),(235,1135043461982560371),(236,284753715345052498620337020950),(237,1884366),(240,1794162),(241,2535578531065187558735523680182298),(245,69520097636385747455000710),(247,1022581393780725258655153668122),(249,74961924220789191112073274),(250,15033966688),(251,127005875413142),(252,4464503914743447609375),(253,1117006519592108152),(258,74962256118053577792364599),(270,34759015656393339046174742),(273,16174678187),(277,11585118260682304167978),(278,4427745561524495286324),(280,75264524637605818181296335),(282,4422102624257213091369524367876211),(283,127008761004201),(284,623997044324473744317131218998),(285,16107618358),(287,14564114486),(288,136351992373368),(289,34759015656392787545497622),(290,100617327632498),(291,132504104640691),(292,1040432129908039794),(293,819754100241612915),(294,121509928083591),(295,596740296283847353945146458141),(297,63145470000320874737957369572219166779),(298,72846488039973085749190712),(299,9150512885652033036366),(300,14020966716625669070901),(303,1837537374155579485),(309,37782510941183410327478328),(317,34396654777853945666835569495631126550),(321,16107372568),(322,391848905735921689),(325,16107700288),(326,14352854949078310838282),(327,14351832620417824284678),(332,1121528813870317682),(336,8892371098751817441474),(337,36271464338121268625244184),(339,1121523862712033394),(341,113811937222791),(342,480376957082565696043135058035),(344,117270416639050752291512379),(347,571986937915114554884334076019),(350,8892371094903123992691),(357,1121502422503915692),(358,1042382087327481035551121268758),(359,1121498023584948377),(360,75264192533143952200892568),(361,13825359962),(362,1116998273120780440),(364,1116994424628682904),(367,35737886253082),(368,9150422796064212107291),(369,16644964472),(371,1013416579323215896),(374,8523328109439380889689),(376,127558852468851),(384,9150666051479267893455),(387,869298094323687600),(388,136904298455193),(389,1121514516997644435),(390,9298280541962410467443),(392,594277109778700493727029796919),(398,1121499123901980838),(400,1121498574078943347),(404,76473745654668519332560950),(405,9187518998432672481474),(406,596755109056619385512457150520),(408,9335174030109896532046),(409,1966286),(411,8301998709603233382423),(412,4464621025927757307959),(414,571990866923744537166968528952),(416,126035128862779262621941786),(420,1121514517064523893),(421,76473745654659724246352066),(422,37783174906860529969782809),(429,64987548226604016281632883),(432,8486511197880870289497),(437,74960558977053760920043654),(441,15237555588272455344153),(443,116561924391106),(446,932332543839125638),(447,1139534415615557826),(449,2398346975798534291481),(450,4612095886679771406365),(453,8597025012095827361942),(457,13873000950870357991480),(458,127008761372807),(459,963883583378350214),(461,1035945575932575944),(463,74962293196215708481609896),(465,1121523315909451977),(468,4612208495362153349176),(469,12765628834200420605963),(470,12175328513094859710474),(474,226507516026935),(475,9150598470542459920441),(476,119860459298954),(478,6490975257729960970384112317939734),(479,69823509831548701609443443),(480,27716214806),(487,1013431425616298014),(489,123709756268701),(493,3394610782210705563670),(498,1049465720663236750),(499,74962256262186360202010711),(501,1135020366264541245),(512,1080963976730959895),(516,3209981194295308443670),(518,117112149532786),(519,69822218154075798098108447),(521,571984519952776809396922736666),(522,981902380739747955),(523,1013429227600052418),(525,981901281160478835),(526,1121520016837673154),(527,940939013525403961419945697309),(530,36574249087246450819522586),(531,1859771),(532,1597547),(533,1013429226861772953),(535,113260302065807),(537,1121528813870047413),(538,96723363592976877230686238),(539,34759975017706603835482143),(540,1035949424625729650),(541,14631419994),(544,11584848044704326213661),(548,977399330801049742),(549,1135044011470151901),(552,1035927980457254935),(563,1013430325702025369),(564,1085493966584332461),(565,136905372786904),(568,120410416078987),(569,16107405340),(573,1121515618656944322),(575,9187564043226247241842),(576,995415927595483293),(577,1121515617918664857),(581,139104932905062),(582,127558852821161),(583,9150449851754554531870),(591,4611978785392475652138),(592,4243043903918284660762),(594,121510196109427),(596,123708950970527),(597,13909362977973501091862),(600,175930249584669),(601,194069909463069),(607,75264635322563962112106638),(609,76473450461721297398390814),(610,326709457901316846739336619137668313505818),(611,9150666047630171045977),(612,8486488680436113793171),(616,1013428676837523613),(617,127005875159182),(619,8117553798961654112403),(622,132504104689824),(624,72543850833281343355224119),(625,16913121404),(626,1139532215182966941),(627,228706807717947),(628,1135030266232520860),(630,37783175050993310567456799),(642,1859699),(647,1117015866715349079),(652,16913399932),(653,15033311328),(655,391843957598109727),(656,75264524651116617197437085),(657,127008023109791),(660,72544072590571531473723507),(664,9150449853955188408377),(667,1121520015293808797),(669,36574249087245900795060250),(672,123707273248822),(682,9150666051479267508390),(686,15436529718),(687,126457663193152),(690,76170591758901411733299226),(695,1121528812595069101),(696,309520072913274905323253260317),(701,100063209275446),(702,123707273224246),(703,4464503917492562223129),(704,981897978934206557),(706,8523328109443542204558),(711,1040445325859807374),(721,1532018),(722,8855301948774091194429),(726,94905288935630121780789279),(728,11806479223652350386231),(733,940931153109909574209830920251),(735,121510196502728),(738,9187460451637516640371),(739,11585253399457786454071),(741,14429937823),(742,138554640228553),(746,1693488165703065656),(748,136905640812658),(749,76473745654660274002067534),(753,1135043461982617715),(754,1135043461982355571),(756,1135041810500321395),(757,48060594305462168882036760),(764,1085493966248738984),(772,963870386419859479),(773,2072690),(776,72845418493652365844119704),(777,138553096355955),(779,1884355),(786,1085497268072366281),(787,16712081577),(789,1855518784564428829),(790,16643981425),(792,6863013045421294633075),(793,64987511238522682488291475),(796,98967859069096),(798,14315123789751604543522),(801,15089887040847405711394),(802,1040449724308774976),(803,3514655),(804,3547451),(805,20871389240),(808,8892371099301371896015),(812,3416349),(813,3514653),(819,3547423),(821,842273747646120104),(822,15939103885649318182968),(823,102266393952422),(824,539799892430658722247259652151),(825,3186983),(828,132503232209073),(831,113811937083534),(833,113811266052235),(838,3547447),(839,3383611),(841,8892398123648451821734),(843,616559126411297644121521635484),(849,3547457),(851,136905372786861),(852,1013416031648391321),(853,9187514496482983665868),(855,711649014735487006),(857,1035908187906162790),(858,3187019),(861,3187027),(863,13893157023),(865,34760196396652087829258262),(868,96723363547906793613566012),(869,8855256894083166822423),(874,127558852821175),(875,1080944184179867760),(879,3514721),(880,106114214789273),(885,8265123215508995792923),(888,136355079839911),(889,963884133134033035),(890,562985691508891670),(891,3416435),(892,9150566931048664883227),(893,4612077867333056913439),(904,238052656554043),(907,1441288232415461441),(908,7637825843261164798098),(909,15436873824),(910,846825948315481241548315213846),(912,3383667),(915,9150593986731289845789),(916,684627416971264024),(923,8892393559568301957176),(926,981904030141407347),(931,1013393482733314071),(935,37783396492986988307603485),(940,15034073184),(951,72846488058000680277254200),(957,14430101639),(962,869298644482130088),(973,864771402066083904),(979,93702598165047054264844328),(980,981864992377716826),(981,98967590625448),(982,4543799551110257259754182165364767),(984,8523359634640933740659),(986,1121523315909517519),(1003,37783396492984790827851801),(1004,594267439663483219696270639186),(1007,846826250805483333048840445974),(1014,4243043903368260198426),(1019,127005002817671),(1028,131953476337832),(1033,188570606690329),(1049,5132066196709777698117437411999896),(1053,136904701403248),(1064,9298086840439994327101),(1071,851283145722757277),(1072,123708078530713),(1073,563009333223759931),(1074,1013431425616593053),(1078,74962256293718162583183475),(1084,113261778665640),(1087,1139537714419007695),(1091,63145348291000416570214240597918048285),(1098,113261778706604),(1100,1139534413803282585),(1103,12618117929805699014681),(1106,569518312461471699435135221875),(1108,851280397144834163),(1110,837770148085891244),(1111,127008090284239),(1113,136905372786883),(1115,76171514199764863649734771),(1121,1103481976277581939),(1124,986402130733817920),(1125,3383583),(1126,37782289463144991978414102),(1130,11437373169657520209951),(1133,1288079525166702614),(1134,29058670648),(1136,3449209),(1138,55917431388194360284160059),(1140,118761685901447),(1143,98967590600871),(1144,4464634536726975152184),(1145,8486484160886587252763),(1147,23689682966),(1149,8892172917275649982630),(1153,15101296729),(1154,12802558334100885135386),(1159,9298280537012527595635),(1161,616566985831266862540508430530),(1162,13892804747),(1165,113808983547975),(1166,10551947485560669921311),(1167,7158178970497184915590),(1170,1966310),(1171,1441218405574606903),(1174,8892375600152152965314),(1175,16175128745),(1176,11437526296992653131814),(1177,1035948325181448397),(1178,1441220604597854264),(1180,157233854013465),(1183,4611978784842518511658),(1184,9187564043223227007144),(1190,35738154688534),(1192,869298644482064545),(1193,968361891486441614),(1195,113810192195738),(1196,69823804974949733793783923),(1197,950359589014364275),(1202,1139534415212855456),(1204,9150593986729276547159),(1206,3383643),(1207,3579082731499056414794),(1208,16107651130),(1209,2580767),(1210,1134987379708313724),(1213,8892199940522480230557),(1214,136904701427881),(1216,3383607),(1218,4464634531777360658488),(1221,2810167),(1223,3449175),(1226,3383639),(1227,16107962464),(1229,7896026205551691227270),(1230,873801143523885190),(1232,139101174341792),(1234,127005875388566),(1235,9150593984536427307062),(1237,3416445),(1240,9150593972441799458873),(1246,131955221053470),(1248,720663362091032723),(1249,842261101920067731),(1251,436899747295928380),(1253,7932924192900087103622),(1256,14430003350),(1258,113810125045910),(1259,132504104698040),(1260,66497856869814173953056908),(1261,3416411),(1262,9298280541962209165506),(1264,127008023109774),(1265,3394610782210705539094),(1269,139104395829424),(1270,1013429777086955635),(1275,113813211955339),(1276,10551947485560401289245),(1277,16107421726),(1279,127558852591799),(1280,127005875323022),(1281,132503433453707),(1282,13825720350),(1283,1134992872366907451),(1286,932347938344263819),(1287,864793938631483456),(1289,15503745190),(1292,35737886253078),(1293,9150404801458388541468),(1296,113812004274315),(1297,972895731307700371),(1302,842274297670213779),(1304,1135030266030686301),(1306,127007485706375),(1309,27649384504),(1310,7505105637502890508614596360028190),(1311,1121528813870080169),(1313,13893034119),(1315,16175136989),(1318,4612208486566060326968),(1323,13892771975),(1326,1013412731167121555),(1330,13872496542212319518776),(1332,9298275992726473170974),(1334,819754099772031030),(1335,36574286205931623916429337),(1336,1116998267818156087),(1337,103670001262959567227592760),(1340,13651153631026661179442),(1341,6973711533059362496566),(1342,4464580488031405129753),(1344,175930249584699),(1345,4612231017210325770269),(1346,1116976274834137143),(1348,16644685944),(1351,13893189791),(1355,16107962574),(1356,175929981149239),(1360,7084369466306188484638),(1362,475416732267691820623990079517),(1367,12684992654),(1369,11585073225236054728730),(1370,194069641224223),(1374,67706930164301651246252182),(1376,1085491218274975904),(1379,1693481561116835896),(1381,1396207697464320022),(1384,1116998272919207993),(1390,9298167939323516395550),(1394,131954281717937),(1404,113643639274792352479641625),(1408,1035947225669820618),(1410,136904298913952),(1412,596756620213925433949422108848),(1415,126453636219014),(1417,9335174030106943537182),(1419,1035941726299537547),(1421,100617461899411),(1424,4611978784842115702810),(1427,1121520016703504534),(1428,20871110678),(1432,136905372786864),(1436,138554640236765),(1440,1040449725517127830),(1441,12765709902292852490266),(1446,396364601467592726),(1448,3247018808627060531226),(1449,1085494518957400233),(1454,4612122915974116999197),(1456,13893189767),(1457,1121530462130856089),(1463,136904298954967),(1464,1288077325875011610),(1467,7600923335263932358715),(1474,127008761307271),(1475,1121530463808970968),(1476,1585333595798208599),(1482,136905372827879),(1485,414381199000330266),(1487,1085494518286508233),(1488,119860660633798),(1489,138554640236748),(1491,4612172457219889520669),(1497,8892393559566422908984),(1499,9335137992516180656288),(1501,981886983818403975),(1508,1035945575932559499),(1510,7084369463005371957271),(1513,873795096142897298),(1514,9298280541962477576307),(1521,972895731106177177),(1526,1085494518957662409),(1529,13825998912),(1531,127008761258150),(1533,157236001693727),(1546,1121523315976560841),(1553,1040434330541932691),(1555,9150296712869919252510),(1559,4612122917624928018491),(1560,75264524642054433703206971),(1562,106115422945453),(1563,16107913306),(1564,124829228345221518832894039),(1567,6899906541816393212058),(1568,1040451924875927757),(1569,1121515068766748853),(1573,14698537099),(1574,14020088512500852293692),(1576,1035941725963894943),(1579,138554640236747),(1581,14020088509750865256508),(1583,1117015867454570701),(1589,1035926881885814886),(1594,544759813907237043329574289551),(1595,37783174906860530037088278),(1599,1040449725315375251),(1601,1121523315305160857),(1613,1049465169229775018),(1618,1558357077675171922),(1623,13624508557),(1627,123159128227894),(1629,131956429209654),(1630,13825916982),(1631,6715331001493094449206),(1634,563003285641371677),(1638,9297978754048064987190),(1649,131956429013022),(1652,3579078226249758760989),(1656,13825949754),(1657,132502762373262),(1658,986375739837407374),(1661,1035927981263011974),(1663,102265722617994),(1670,113810125013131),(1671,102265722724494),(1675,8265006121920630620221),(1677,136905372786881),(1679,873778601589293190),(1680,13893132447),(1684,118211393011851),(1686,127007485845639),(1688,1040455773166624934),(1691,11437499272096421175334),(1693,1040455773166624939),(1696,127008760782983),(1699,1585335794821455960),(1701,932345738851205267),(1702,963870386017198219),(1704,1135039611141693582),(1705,1121528813870399654),(1706,121510666264714),(1707,1049465171377447046),(1708,126458401448087),(1710,102815478538382),(1711,136905372827849),(1712,6899906537418346700947),(1717,131956429291584),(1719,96719895442927891903873054),(1722,824242854582894622),(1723,569518312424582741827056156806),(1726,87971601760391),(1727,87971601784967),(1729,34760196392146838867107869),(1730,963857191877664907),(1731,56826413423925238221193362),(1734,864790096045736000),(1739,873797844183695503),(1740,15503843463),(1741,8892204436974610931858),(1742,123159128309824),(1744,1116998273120755879),(1745,8523413693231168536710),(1746,824250002012627091),(1749,87971601817739),(1752,16980517037),(1753,87421510402183),(1757,1013397337601654926),(1759,1139547611097399374),(1762,132502762283147),(1765,8265123232005697019962),(1766,968361891486474387),(1771,138553499172988),(1774,75264155684704447117074579),(1781,56826413423925238221193367),(1784,1008886590141939825),(1795,1044962120163614886),(1797,1085466478122352670),(1799,118761685672083),(1800,1121528813870399659),(1806,136905372336297),(1807,36574249186331140179812377),(1808,15436333086),(1810,1445706061947576346),(1813,9335174027362191507637),(1815,136904701657257),(1816,569519219266552934985998286982),(1818,34760011924705551143452694),(1824,1117024664487215239),(1826,1121502422637977753),(1828,8080547694432385982598),(1829,1117015867252736089),(1830,136354475917432),(1833,69521278372141445292310662),(1834,1008923974476578905),(1837,846816880043695580120248672326),(1839,9150666051479267647654),(1843,9150670554528602513606),(1846,8597218683924583137414),(1852,1040455773166624945),(1855,309521584070549423609117614102),(1856,1008925627905581208),(1857,128106460790951),(1863,86869069742110),(1864,1013410532143898771),(1870,132503634837670),(1871,614086269458946160840778915898),(1875,569518312424582741825109966982),(1878,127008761233591),(1880,15436316700),(1884,1121530463808970936),(1885,7158160946752423837834),(1886,136904768463029),(1887,113809252540446),(1896,138554640236685),(1901,8043492070650799120522),(1905,37783211917454912755327005),(1907,15827824379233628250182),(1914,9150666051479267631272),(1918,391858252256043039),(1923,9150404784419448447030),(1931,85222285762590),(1933,1139534415279677597),(1937,139104127557848),(1941,127005942538418),(1942,1597518),(1946,127006546411689),(1947,8080547705428643233947),(1953,1040449723772100767),(1954,11437499272096421175318),(1955,1121521114201645228),(1958,810742502202212376),(1959,98967590600810),(1965,15436562490),(1969,940872213068901052624753360980),(1970,12765664863547799822362),(1971,15436824666),(1973,9187527987483609186358),(1979,11437373169657520111647),(1982,391848905400434713),(1990,37783175050993312446734358),(1991,711652309847171095),(1994,13825671192),(2002,7158165463545855164550),(2003,8855279414832968810608),(2005,16644882552),(2011,8523413693231168536719),(2012,1040455771018838151),(2015,12618009843414642122777),(2016,8043708243427744768027),(2019,9298244508217052111015),(2021,173181470515259),(2025,1121528813870317752),(2027,113810124005399),(2029,8855419042361449373723),(2032,15436791894),(2034,12765583798204147130397),(2035,1562782060006227994),(2042,8855446079355061403737),(2043,6973711525362110013470),(2045,127007485935751),(2049,1135026959979126877),(2051,1139547611097522381),(2056,132506654687401),(2058,4612167953620597465117),(2063,12987624833859011223644),(2066,1117005967486885977),(2068,1139547609419407541),(2069,284752808613717738307371589657),(2071,9298275991627162722397),(2072,9298239962829606887517),(2074,9187564044324550647967),(2092,132504104665261),(2095,10478165015064549482525),(2108,15436611648),(2114,963853891262038105),(2118,7158178974346951868550),(2122,127005942538416),(2124,16913318012),(2126,292764215704543257),(2127,4464404830053416034326),(2131,8486479672687170011270)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2577747 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc40ba80c70665 0x105c3be40c78196 0xf7c27a8a7d0796 0x6cc74183cf0e4a) (w 0x3a7429a853f02fa 0x8842cf85a11582 0x140148e21140a 0x143c680c70062)) (q (w 0x2684064809e8197 0x31c110810112f6 0x27e01880cb02ea 0x31c04f8d1b00ed) (w 0x10a441b40778062 0x150203bc077013f 0x143b881750052 0x1601880770052))) (q (q (w 0x5ac08540319ad6 0x3d147eb81ee80ef 0x8747eb8424818f 0x32614f876d140e) (w 0x35fc0cd80b70f35 0x143428385aa8197 0x3a62c98862819b 0x28434785c713a9)) (q (w 0xc1449a8c770d36 0x4060b7853681df 0x3fd43a2829d04d5 0x47e10485a08217) (w 0x49e48e89730b59 0x1b7c34d871504a5 0x17209ec6950d1e 0xb4202eca571776)))) (q (q (q (w 0x1aca0a3c17f0a42 0x52e0b58d7f1382 0x1dd20a6c8610e49 0xc4444041519192) (w 0x5866a6811082a7 0x1fb20a9c15310e5 0x59e176876b0df2 0x1f6467483390ed5)) (q (w 0x740a983fb02ce 0x1bac29d415384e6 0x54e0a9888f0ec2 0x32e025816b0195) (w 0x12c6bf89c112e9 0x12ac57c416782d6 0x119c568872f179a 0x19143a7801d1016))) (q (q (w 0x5b61398755103a 0x29c0b18d7d0bd5 0x9fa0b1cdab0142 0xfec77e41759316) (w 0x48e09189d482ef 0x11aa0bdc4b51861 0xb1c4a0418188fa 0x22cc2418fd31906)) (q (w 0x30445b8452831f 0x104458740c188fa 0x35dc69481ea8337 0x72607f89d50056) (w 0x7463a180790ec9 0x74e002801f14d1 0x22220f6c0050515 0x5820f7c5830672))))) (q (q (q (q (w 0x312c0a981f180ee 0x25c40f7806f00fe 0x1401189fb05c6 0xccc282886d003a) (w 0x4520a9c273124a 0x7642398c3702de 0x1d0c84280a70486 0x456139801d053e)) (q (w 0x1fc121816108e5 0x160c00387450d96 0x34840a98899022a 0x21b44fd801d00c2) (w 0x9cc002802305c6 0xccc0f689250a0a 0x4274141400792e2 0x14a44f0806113f6))) (q (q (w 0x30da011c5050666 0x17b430c860d0326 0x7b44b8800713f6 0x160c3d98897124a) (w 0x10dc2628ff4822b 0x4543068c371fb6 0x8c00e833313f6 0x24940f68971045e)) (q (w 0x414482415384e6 0x11cc020830302c3 0xa7405381d88083 0x10403b87431caa) (w 0x9cc00e83fb0666 0x16940b08fe48083 0x5864b8800508e6 0x222c037807f03e2)))) (q (q (q (w 0x18341fd80410b06 0xccc28281530136 0x25c41178023003a 0x106139892503da) (w 0x312c61b8903086d 0x45441d84e106fe 0xccc5c28c1513f6 0x1c011801d0a0a)) (q (w 0x24940f68971045e 0x128208ac04104e6 0x26c2398303020a 0x10408a8d210202) (w 0x7b41998971000e 0x312c09f807e800f 0x1fe37d801c8083 0x249413989fb0046))) (q (q (w 0x25c411780070a32 0x3a2080c0050516 0x1dc23980e98982 0xa742c188890e86) (w 0x58208ac33301de 0x10403b8c3707f6 0x141408a888b0e8a 0x3bc011801d053a)) (q (w 0x1c19985190202 0x25c411780050516 0x102011c273124a 0x8c3098309039e) (w 0x4040778205053a 0xccc28c89710516 0x24942828273000a 0x8e3058007800e)))))) (q (q (q (q (q (w 0x4060508acb1a1d 0x146a08ac47d115d 0x30da0a9c62d067a 0x22fc17681e104d6) (w 0x8140a988c11116 0x25c4003827303da 0xccc49280050046 0x586011851882a7)) (q (w 0xa7405188cd186d 0x148c3a18c410f0e 0x20dc19981150656 0x5842c1807f0327) (w 0x25c40a98031124a 0x29c0ce407f84e6 0x7c43a181cf99fe 0x184074847300ee))) (q (q (w 0x64c00e807f0f0e 0x54c4b882730b06 0xccc0b089250062 0x17c51a86d680ff) (w 0x3a6199813f1896 0x3f6c48e84b50289 0x45400e80e9186e 0xc14492815304e6)) (q (w 0xccc018897102c2 0x3ca074c07f116a 0x1c074874503c2 0x3a603f81610062) (w 0x312c0cb81c319fd 0xd0427340f38082 0xc143b39031020a 0x4fc03b810a827f)))) (q (q (q (w 0x18429180f3186e 0x22d4074878900de 0x25c40b0833300fe 0x265c49280310046) (w 0x1be40288988063 0xe60b78dab0071 0x5cc6dd810112ad 0x1942fb407f80c2)) (q (w 0x74842874300ce 0x3cc61b406584e6 0x1942c1841f0036 0x238401c847300fe) (w 0x1a3c4ca896d1356 0x1a6c34e869f1302 0xb8c03085b113c2 0x8144fd83330a32))) (q (q (w 0x9cc002801f124a 0x8c0f6803112e2 0x100437a851880cf 0x249419987b5003a) (w 0x8c03389fb04e6 0x1fe4b8803103da 0x3a60828e2503a1 0xd043a2869d00f1)) (q (w 0x12ec18480e90b06 0xc1461b8473020a 0xccc28c81e10072 0x8c0f6897100fe) (w 0x1e0188067000e 0x8e0308d0f13a9 0x27843aa8d830039 0x762018c0610196))))) (q (q (q (q (w 0x2b440df801d179a 0xbb40a8880b0062 0x1f94139907917e6 0x1400f87751036) (w 0xc6002880d0a0a 0xe0470f40678c16 0x2fcc0df86bf003a 0x1bc568872f20f2)) (q (w 0x206c3f282730a0a 0x19c002801f0eea 0x2e141be40678c16 0x1be0308c4b19ea) (w 0xfec04b891b12dd 0x7403787ef1b96 0x9cc03b89e10ea6 0x1e603087f10a0a))) (q (q (w 0x372a03fc19d19fd 0x1fc27981f11896 0x7405382cd0dba 0x18403c872d0a46) (w 0x1fc47ad8cf103e6 0x1dcc3ff806704e6 0x15fa04bc005003e 0x1afc396801d0702)) (q (w 0x3d6c67888990a46 0x1fa43ff8773012e 0x19c002801f04e6 0xe042ba8ba0812f) (w 0x1a6c4ca8e5b04aa 0xbb400e860d068a 0x1e345028e210316 0x7c1398781091e)))) (q (q (q (w 0x14140038067000a 0x260406340cb812e 0x31e030829f045e 0x76c074c29f1476) (w 0x32c04b80671f56 0x365c044887881e7 0x5ac6e6804b12a6 0x2ddc7e084248113)) (q (w 0x224080c6710b16 0xe5409989d10c1a 0x14140038db1000a 0x41c3d34089853e) (w 0x299427981cb0786 0x1b7c3368931019a 0x1a8c4c0872111c2 0xd1434d869f0d42))) (q (q (w 0xa7c28b822f0a1e 0x32c07980e90eb2 0x142082c067012e 0x68c08789d913d6) (w 0x2dda083c11109ca 0xbf408381d10b16 0x18e44c0869b068e 0x19bc0d981b91a6e)) (q (w 0x2fb41ca8db1000a 0x141409989d1000e 0xcbc2ea8634820f 0x12bc2c086930a5a) (w 0x1b7c498901f0366 0x1a7c350898111c2 0x41c44a87170d36 0x41400e80890c1a))))))) (q (q (q (q (q (q (w 0x9cc14f80e90eb2 0x141403380071b62 0x3cc0658097045e 0xc0c7f38f648113) (w 0x1dac39388810df2 0x416282807700de 0x87403f81f10ed5 0x4145688749014e)) (q (w 0x2a240308523003a 0x9cc00280f30112 0x32c04b822f00ce 0x1c9430481c680ff) (w 0x11645d985750856 0x2814710818b10fe 0x25c282800700ce 0x1e34139848f00fe))) (q (q (w 0x226002801f0ef2 0xe4063862b1d61 0x32e7d581db053e 0x10ec00e816303b1) (w 0x3c6c1e9896508b2 0x27c139886102de 0xa7c002810081e7 0xa7c07480f30c1a)) (q (w 0x19c04b807f0112 0xe0422c902a81d3 0x1afc43f8749003a 0x2edc44c8523076e) (w 0x27c06580e91512 0x25c033800704e6 0x19e305808900fe 0x3ae2025c04b0295)))) (q (q (q (w 0x6cc2ee8d37052a 0x1414717852d1282 0x1d0a03fc53d1b62 0x2354051801d08fa) (w 0x192c11782731e8a 0x36fc7ad800520f2 0x122c2c4860b0b1a 0x8a044c00700ce)) (q (w 0x34dc7a281b30142 0x36c40448b130c96 0x76c7ad800520f2 0x22600380670c16) (w 0x3d3c21b90351625 0x183410f859910f6 0x120c00e857513d6 0x22414e874308fa))) (q (q (w 0x36fc41b84590c16 0x3d6c0ed858d0b12 0x9cc00290790916 0x22603380071b62) (w 0x1cb405381751f7d 0x3b9c39c40978fe2 0x25c03f902b0d16 0x38ac2ba847b003a)) (q (w 0xa54163860d125a 0x2e1c75c8459073a 0x6cc1c089410bba 0x1414296852b091a) (w 0x164441d8db104e6 0x182c00380670a7a 0x63c419407f8112 0x20ec29e9007083a))))) (q (q (q (q (w 0x9cc002807f0112 0x19c0038db10b22 0x388414f80ee80cf 0x19c84c801f1f56) (w 0x76c7ad800520f2 0x120463a821680ff 0x6cc07f8c4b0336 0x774005830d0ef6)) (q (w 0x34dc5598eb11ece 0x11042d6893f003a 0x388422889810d1e 0x31dc077869b0142) (w 0x76c0038273126a 0x41e40339099060a 0x1fc7ad822f000a 0x28422c80188017))) (q (q (w 0x1b414082b1003a 0x232c4c0828d1ece 0x128434d8109021a 0xc140ed82731502) (w 0x663d98897045e 0x6434d82790781 0xd2400e40199502 0x191c38a8bfb0c3e)) (q (w 0x158c17286950d1e 0x1b611782730aae 0xcc12f81910889 0x8437b898f09da) (w 0x198433186670002 0x19cc35d8157036a 0x127a000c63d0c86 0x2010c30503be)))) (q (q (q (w 0x2c82000c22f04f2 0xa02019c0ad051e 0x18f400080331652 0x224c3a0806d0042) (w 0xc1400c85890f5e 0xa7414b8295045e 0x11c47b340018536 0x315c741838519fe)) (q (w 0x3ac454786bf074a 0x18414e874300ee 0x9cc00580011c42 0x41e47ad807f000e) (w 0x76c0339099000a 0x196c042813a8033 0x2acc22c869501f2 0x864ea80ff138e))) (q (q (w 0x2a3c67d804d0d65 0x130401080bd016e 0x16243a0804b1d62 0x471080610032) (w 0x1fc0058295053a 0x41e47ad81db060a 0x9cc00290990e36 0x12bc2dd400180ce)) (q (w 0x1a6c38a847516de 0x16b4093868f003a 0x1340f5400b84e6 0x1845478c5100ba) (w 0x3d9c0058e210072 0x4264139807f011a 0x1483c809f00ce 0x40ed8f5b045e)))))) (q (q (q (q (q (w 0x189c2fc4001800e 0x8600081e08033 0x312019c93313b9 0x7c710800700c2) (w 0x12e033800503b6 0xba2026c3810d7d 0x400c09e810d03c6 0xc142c880211ece)) (q (w 0x41e47ad80672132 0x176003804b000a 0x16b449a827711b5 0xd0409e869d0cc2) (w 0x847b388f3096a 0x4264182805d0b12 0x1483c8f5b00ce 0x10e40d640218096))) (q (q (w 0x3d3c02ec4f50436 0x189c3a1802f0912 0x122402e8c6a80db 0x1b42c48741005e) (w 0x43400583830452 0x27c04686271ece 0xc140ed80210e36 0x41e47ad80672132)) (q (w 0x40258007000a 0xc140e482e88017 0x41e47ad80672132 0x31441f181dd000a) (w 0x7840ed806104e6 0x2c7108fcb0002 0x41e47ad80672132 0x13444f4001800a)))) (q (q (q (w 0x23c400e872d14e6 0x7cc29180790b86 0x1ffc29887f10ee6 0x19c1398cf11002) (w 0xc4002801f0002 0x1d2c053827a8017 0x7403b86d91712 0x324030829f018e)) (q (w 0x138c463878f0a46 0x14b2010c2731122 0xb940d982e10726 0x1a3c4708d371566) (w 0x24d434d869f1302 0x1414002801f0002 0x2a22025c305045e 0x12c247829f0a46))) (q (q (w 0x1400f800104e6 0xea41e3806a8097 0xb842e18c4d14f2 0xb9401a80cd0312) (w 0x1c844d58d371566 0x1a7405989810d1e 0x7c49a8c770d36 0xd6182822f000a)) (q (w 0xa7c54281051511 0x12c00e8035091e 0x403382730042 0x8bc0188005003e) (w 0x1ec67f400b8016 0x1d5403b81f10e5e 0x19244b689ab083e 0x1b8c36c86db0d1a))))) (q (q (q (q (w 0x1914405801d1a8e 0x2034176815100c2 0x2fcc40e881b0eea 0x19c13987e5102a) (w 0x86002801f0002 0xc667885230001 0xc400e81f1039d 0x2d743a980770e5a)) (q (w 0x1fc43b981f300c2 0x9cc67888010a62 0x1400f800100ce 0x36640cb40318042) (w 0x28c467a806f1896 0x140b380d90352 0x138c03088910002 0x353467f404d80ce))) (q (q (w 0x3df40d9805d8046 0x148c00e804d0e96 0x138c463878f00c2 0x7c000806704e6) (w 0x3a3a026c021000a 0x1e0450282ed04d6 0x4139848f0f1a 0x1340058005003e)) (q (w 0xeb2035c0210062 0x126401b855907ae 0x3841f986b50936 0x116423283c517c6) (w 0x10ec25a8d470c46 0xde18280f703c2 0x4094036c26b05a5 0x25b44d586df006e)))) (q (q (q (w 0x16c434d869d0d42 0x148c3ac8a89053e 0x8b42ad822a806f 0x40bc526862307da) (w 0xc1422f845b1172 0x1a744d5869b0d1e 0x7843af4079926a 0x1e603c826b16ba)) (q (w 0x331418287110321 0x286c45187bd205e 0xa7c14b829b14e2 0x1e6139807700f2) (w 0x1ce40118e4913a9 0xe042228fbf0142 0x1a6c4ca86bf1a5a 0x2b44725893504d6))) (q (q (w 0x13401b801d00f2 0x400580210062 0x3484139800500ce 0x221c3b0402380d6) (w 0x17da03cc88900ee 0x392c39d807b8116 0x25b44d588e100f2 0x1a7c4c0868f132a)) (q (w 0x223c49a869b0d3a 0xdc00e80231362 0x84018804d00d6 0x9cc00280010016) (w 0x143c14f806c8047 0x7401187591512 0xc4026806b006e 0x400582730042)))))))) (q (q (q (q (q (q (q (w 0x36474f89848017 0x148c01c85c30952 0x20043ff85310ee6 0x19c13987e519e2) (w 0x2c002801f0002 0x1e3c01c80c88043 0x19c40e84e3118e 0x840058005003e)) (q (w 0x1dd41e781428047 0xe40b640318f1a 0xc404f8bf31036 0x19c2e680210046) (w 0x1c000801f0016 0x12a45444037800a 0x7401a829f076e 0x8c01880370096))) (q (q (w 0x1400f82730042 0x19c000800b0b9a 0x14d40294021800e 0xf841c0817318ae) (w 0x1841f184a913c2 0x40338cf10ee6 0x1c0058005003e 0x1d3444f814c8047)) (q (w 0xe041c7841f003a 0x1a3c4ca896d1356 0x1a6c34e877f065a 0x1e3c502893503c2) (w 0x123c3c687750f0e 0x1c000806704e6 0x2c04f8005003e 0x21a018c0230042)))) (q (q (q (w 0x1d541d28ba70ab6 0x202c030803907c2 0x1440a8bf3103a 0xdcc34d403580ce) (w 0x1b243a5801d0702 0x5cc4f083e301b2 0x231c06180610072 0x19c139800509c6)) (q (w 0x17201bc00b0002 0xf8c0b98c570de2 0x18425489e107c2 0x2c000806704e6) (w 0x417c3b24039800e 0x5bc05280e70b16 0xd41828067009e 0x12e32c81e10876))) (q (q (w 0x294073858b00f9 0x19c003859110c2 0x10ec011800b013e 0x1cd2026c9ab0072) (w 0x1942c5825700f6 0x2384025801d009a 0x2604347899512da 0x16c434d869d0d3e)) (q (w 0xdc01c8a89053e 0x8c01881e1006a 0x2c00082730042 0x14f47e38b308017) (w 0x19c2828d530043 0x8e00080070016 0x2e8c4a082a71d01 0x14f435382990c4e))))) (q (q (q (q (w 0x2c03380450046 0x3e52011c001000e 0x14141a681130302 0x138c00380010016) (w 0x145f98a0500ce 0x5ec21d81e119e2 0x138c5f9875919e2 0x19c00380050046)) (q (w 0x135a018c00b0002 0x30455e813518ae 0x44c0e18e490266 0x12bc0f085051aa6) (w 0x33c40bd8c310876 0x8c2718bf30eb2 0x20ec03380050062 0x4005853d0b22))) (q (q (w 0x2d4421a4023800e 0x1b1c07f82950d46 0x3af422289d91d72 0x25047c781970bb2) (w 0x189c3088a8f00b2 0x11400e86a7000a 0x122422c8b611da2 0x112c27c83e109ea)) (q (w 0x315c1ef83810b42 0x846a985050a7a 0x1c13980670046 0x11aa018c00b0002) (w 0xd6282811308ea 0x110c30f84230459 0x1a6c34e89951356 0x3e5405383051502)))) (q (q (q (w 0x12241288569003a 0x2e541dd845908ea 0x16841bb81af112a 0x33c401a86a708fe) (w 0x173401884e317e6 0x17b441d853d0046 0x164403380010016 0x60028273000e)) (q (w 0x7c67140079976 0x411d400b800a 0xc6030858f0047 0x347a005c9250016) (w 0x1846258ebb0246 0x1a0c45640379a42 0x1646f8805e8073 0x9c0868412808b))) (q (q (w 0xfc814897113f6 0x1c0e0800b0136 0xa143a1403f924a 0x10428c8583060a) (w 0x25c415b82c10c26 0x1a42c7805919c6 0x284c01f85051a62 0x1c52181c1004e)) (q (w 0x2494018800b124a 0x24942c780068017 0x1a6c49a85188063 0xa5405081571196) (w 0x1141228f2b134a 0x290c4b8803119c6 0x1c005860b004e 0x18433f400b924a)))))) (q (q (q (q (q (w 0x1c0e0800b0063 0x3a9c1f14007924a 0x1400f89fa8017 0x13440bf84fa807f) (w 0x16415b82c10bfe 0x14282858f0daa 0x8c15581c11426 0x2494003803f0746)) (q (w 0x122464181b08083 0x33fc6c281e7005e 0xbe0e084d31402 0x9140cf82951e55) (w 0x116013888312ea 0x1ea412280fb1299 0x9c022840f060a 0x25c4017805913f6))) (q (q (w 0x1ed402081e10c16 0xaac4928007007e 0x8c0e080310046 0x42ae4007924a) (w 0x8fc6df82388047 0x2840e68446805f 0x1cac35f89d50702 0x33a43a88077197e)) (q (w 0x5e2018c7d107f6 0x183403787e315a2 0x1a43e989a70062 0x2e143f0823f115e) (w 0x1f14017801f0ee2 0x141ea80070f8e 0xc628280230002 0x13d443f84a70c25)))) (q (q (q (w 0x1dc4030803107c2 0xf5411f802f003e 0x1f1400287c7000e 0x182c017c0230002) (w 0x1f8c0bd857a8063 0x1f143e380070062 0x1dc400f802f0046 0x1842018c0050002)) (q (w 0xa6462b84f90912 0x15f42d0860b0896 0x7c7b580310fa6 0x1c2c880050ee2) (w 0xbc01185170002 0x1f4c1768c2e8063 0x1f8c3e280050f8e 0xe1201fc0010fc2))) (q (q (w 0x15f41f08751074a 0x1f4c0bd803e8083 0x182c3e887e30082 0xbc018806103c2) (w 0x143e387c50046 0xdda011c0070002 0xbe186847b1886 0xc3423d8a2306ed)) (q (w 0x17a404880f88063 0x120c5b18b1b0172 0x7c710403f8582 0xaac8534041800a) (w 0xec418589ca808b 0x15bc1f08d590362 0x1141a5846f07c6 0x1aaa022c2ab000e))))) (q (q (q (q (w 0x1c00285db0c1a 0xab2025c04107aa 0x27ac2cc820b0bfe 0x11402c804b0aea) (w 0x176c01183210556 0xf540208007000a 0xaac587404b8c2e 0x8c02586131896)) (q (w 0x4642408094809b 0x664758404f86ea 0x3d6c710800520f2 0x277401f8185009e) (w 0x4a01fcc4b000a 0xde4019856f0616 0x184c190804d007e 0x8c00380410096))) (q (q (w 0x232019c3d51e5a 0x12c30980331e5a 0xce00383d50082 0xaac01fc1310e35) (w 0x356479185988097 0xee45018d0d073e 0x12c1f086bf007a 0x8c00382ab006e)) (q (w 0x1c062803300c2 0x36fa01ec03300c2 0xc8401b8613008a 0x184690803d1486) (w 0x8c00383d50066 0x3c10d80388067 0x11a01bc0071406 0x189c0094039881a)))) (q (q (q (w 0x5412280390ade 0x2c3c00ac1e10092 0x290c0f08049006e 0x8c00380330082) (w 0x1c30580c48073 0x12401b403d80c2 0x290c00a81e106fa 0x1c0198039007a)) (q (w 0x13d456e40158046 0x5e45268459095e 0xada019c78f060a 0x312c3c781d311ca) (w 0xaac50980270c1a 0x70428286d50a6a 0x1dcc3c680150046 0x392a01cc005003e))) (q (q (w 0x382c5d9837f1636 0x1c74e86930986 0x2fdc6988a13004e 0x1400f878d0382) (w 0xca01ec0150046 0x1abc14a803d03a6 0x284c0138cff056e 0x8c0e085050556)) (q (w 0x7c3b9878d002a 0x33fc0308039000a 0x14146988bf70de6 0xce01180150382) (w 0x1c01985051aa5 0xce01180150382 0x11143c083810659 0x2846ba8c271a8e))))))) (q (q (q (q (q (q (w 0x9c3578245134a 0x1dfc3c6803b052a 0x361201cc60b0f1e 0x16401b84d30566) (w 0x1a844ca86df0072 0x1dcc3c789350d36 0xaac01d8295004e 0x182c0f081a700d2)) (q (w 0x1c0198005003e 0x161201bc0150046 0x540e0803700c2 0x1a9c7a340378046) (w 0xcc01d80371aa6 0x1c01180150382 0x244c1988bd4800f 0x4d200ac3d50462))) (q (q (w 0x229406984c9023a 0x35406986310382 0x1540ca4023800e 0xce26989a500b6) (w 0x36ac1b580cf1af9 0xcca01bc16f1d22 0x1c5024039800e 0x76a00fc005003e)) (q (w 0x1c678403d800e 0x1401387c68083 0xbc419440458002 0xe429e8001000a) (w 0x11c1788238808f 0x14f40008041008a 0x10cc4a040418072 0x86c0d7821f047e)))) (q (q (q (w 0xe459880390002 0x32da00fc03d003e 0xb6a023c0070002 0x114c0fb8da501e2) (w 0x34c0118f4306b6 0x14145a9853312b2 0x1c00280470382 0x8e01c803d003e)) (q (w 0x12e00380011979 0x1c00280450abd 0x138c0a18cf0808b 0x1c01e860d0542) (w 0x2a2402280390046 0x7dc16d404d800e 0x25940698f4302e6 0x141430987b116a6))) (q (q (w 0x8c002804b007a 0x8e00f804d0072 0x8c003804103b5 0x9aa020c1e10047) (w 0x138c67880bf204a 0xcc14a843b0eb2 0x1c01d8249004e 0xe401e80230c16)) (q (w 0x11e020801f008e 0x7c02380370095 0x27fc2318ac6806f 0xe5c7ca806911c2) (w 0x33c05f80d30d3e 0xa540198a89068e 0x1734003803b0492 0x182c01b80d9008a))))) (q (q (q (q (w 0x12c01c803d0046 0x712002c005003e 0x9240e082bf1b36 0x124003803d0076) (w 0x14011801f0082 0xf2002c04b0072 0xda41b187cb1d5a 0xb74000c001000a)) (q (w 0x1e3078000800b 0x200fc6150001 0xc5c0004023847a 0xde18f80008067) (w 0x201cc12d0001 0x4a4000403b8256 0x1060928000807b 0x2022c2f50001))) (q (q (w 0xbe400040478236 0x12e09080008093 0x2026c31b0001 0xbec000404f822e) (w 0x1562d1800080a7 0x202dc2f30001 0x7a4000405d83ca 0x19618c800080bf)) (q (w 0x2033c2f70001 0xc8c000406985de 0x1b64e1800080d7 0x2037ca2d0001) (w 0x283c00040779442 0x1ee52e800080f3 0x203ecd5d0001 0x361c000407f9bd6)))) (q (q (q (w 0x21e7038000810b 0x2044cc350001 0x30fc000408b8cd6 0x2467228000811b) (w 0x204ac7850001 0x3cdc0004097884e 0x27e7fb80008137 0x2051c91f0001)) (q (w 0x358400040a5947e 0x2b642f8000814f 0x2059ca7b0001 0x3e9c00040b782be) (w 0x2fe5068000817b 0x2060c31d0001 0x23ec00040c3829e 0x3264a88000818f))) (q (q (w 0x2012c0250001 0x2c5c00040cb8716 0xe002800281a7 0x2002cc230001) (w 0x90400040d58282 0x3860fd800081b3 0x2074c99d0001 0x172c00040ef88d2)) (q (w 0x26604c800081e7 0x207dc4dd0001 0x6ec0004101a11a 0xafc0db80c08003) (w 0x363409b8a6c820b 0x41e10f82211c16 0x42616182c90f55 0x884085cc9b0b41)))))) (q (q (q (q (q (w 0x43e1c88b0e821b 0x26ac30e85690e6d 0x41e414f83450d3a 0x426401285c3096a) (w 0x1c4928fab1ece 0x9602a855d003e 0x3874165809513ad 0x13c02940958442)) (q (w 0xdc4ec810e8223 0x40c1fd8eb11fc2 0x2d0c24c83c901fe 0xf841d283b9195e) (w 0x12d43d5820907c6 0x24e4151410f9ece 0xe6a089c55d0bda 0x44c21f83fb194a))) (q (q (w 0x17242b483c51abe 0x15462d862301ee 0x383c08840f7896a 0x14a088c8e9161e) (w 0x2dc446a80ff0452 0xc547588111003a 0x26ac08780f705fa 0x1a74465898112da)) (q (w 0x6410f83450d36 0x41e42ae805501a6 0x3d9c84c80ef012a 0x43c02a411388b2) (w 0x2ad400e4117843e 0xc5475881170222 0x1a8c4b6834305fa 0x3bc06986e30db2)))) (q (q (q (w 0x276458741178aba 0x38d208cc39100fa 0x3ac408c801d0162 0xf241a182fd062a) (w 0xe941dc8caf0d46 0xf8c1f086d30702 0x1eac1048207021e 0x3d9c25a855d01a6)) (q (w 0x25b44d580f6821f 0xd0c34d869d1196 0x524130867881ef 0x278c1e480ff00a6) (w 0x2c41fd83b9195e 0x151c088801d0736 0xbf418a86071d62 0x6410f810f01ee))) (q (q (w 0x34c22c8113052a 0x25483c855d00aa 0x3d9c84c84b501de 0x3d3406a872881ef) (w 0x3f8423e877b030a 0xa7475881171872 0x6410f8345198a 0x351c37186d90d46)) (q (w 0x426483c84b501ee 0x154710855d1ece 0x3bc0698025012a 0x1c6c00f8007124a) (w 0x290c01f402583b6 0x68a07bc025007f 0x76a087c047009e 0xfbc05b40f781ee))))) (q (q (q (q (w 0x4461bc856e816f 0x41418580311e9e 0x27dc0174113800e 0x85c67988ef056a) (w 0xbe02c8007020a 0x44c08bcb0f01d2 0x35445e441139486 0x1c05b8a430016)) (q (w 0x30208cc01f004a 0x17410687ab056a 0x2347a7411b820a 0x40c758811b014e) (w 0x1645cd801701fe 0x44c43483fb0232 0x4143c3887b2006 0x3dc05b80071486))) (q (q (w 0x45a046c01f004a 0x44463540a79486 0x1624053830b0062 0xc605b8007020a) (w 0x126400185610b5d 0x2ac05782590756 0x1a8c4b687211356 0x1b8c36c86db11ee)) (q (w 0x1bc7d2400387f6 0xd845ea82c10de6 0x1ebc0018d4708b2 0x41e42c48fe1096a) (w 0xc47108f672132 0x290c0148273011a 0x9407b80b7000e 0x3a2012c71b003e)))) (q (q (q (w 0x76a000c05d0002 0x2752012c055004a 0x2c016802b00fa 0xb603080d30d7e) (w 0x76c01280f3003e 0x1be0678db28063 0xfe018803f03b5 0x14c1438ebd121d)) (q (w 0x406180bf1cda 0x352c4ea80071d76 0xfc02a80611486 0x76c01280f30062) (w 0x3cc5218e528003 0x402081db007f 0x60128031003e 0x112427a85bf07c1))) (q (q (w 0x74304871c804b 0x31410482228063 0x92a03ec007124a 0x76a046c8a9060e) (w 0x61c83c407d80fa 0x2c0423b8ad11c42 0x2ce462b84f5047e 0x42c10f81db073e)) (q (w 0x1f4492810d000e 0x1f8a03ec01f0002 0x1f1c2be87510962 0x2ae4f68452814f) (w 0x1e3a057c42f17a5 0x1e3455087751ade 0x17404a8924816f 0x43449240bf80fa))))))))) (q (q (q (q (q (q (q (w 0x9431940bf817e 0x1eac0748067011e 0x99407c40258412 0x383c009807500a6) (w 0x1d6229842d0836 0x9403a80bb161d 0x2c9a012c0d30002 0x6401284a51db6)) (q (w 0x2c143bd814709a2 0x2fc23a85c516de 0x189c06980ef003e 0x66492807d0002) (w 0x38c41cd824d0771 0x1f7a012cbd509ea 0x3d9c83c80571026 0x3884244801d0162))) (q (q (w 0xf2427c817f0272 0x8fc244841d1602 0x1c00f80bf004a 0x2494000807d01a6) (w 0x6602a81db0032 0x7c0ed80f30059 0x18c68f40198032 0x2b40358226805b)) (q (w 0x1c10680c480af 0x290c02f810101c6 0x355c08f40758032 0x290c02f80750016) (w 0xa4a03ace670032 0x31427a820b1ab2 0x86c0458007148e 0x1d405a839f0b42)))) (q (q (q (w 0x400c801f1cce 0x1eac185800a80eb 0x17402f80e90236 0x1f600c81051486) (w 0x2c1426881010d2d 0xa423a85c5005e 0x400a807d1486 0x302017c01900aa)) (q (w 0x2c2462b820b0bfe 0x2c01284851602 0x400a80071486 0x1bca000c01900aa) (w 0xbc00080591aa2 0x644928075000e 0xf401f400183b6 0x315a005c1db0082))) (q (q (w 0x3cc0308a8f1cda 0x1bc003892503b6 0x400580190002 0xf9c7c640018032) (w 0x7d42008c370a32 0x1414436801d000e 0x12d400385188017 0x7bc44584c70d86)) (q (w 0xb8c2008c370516 0x21b400e800b0476 0x2e000801f0a0a 0x1b841a980330f55) (w 0x1f5c3a1817d0212 0x30dc2c1851907f6 0x1c00f823b05c6 0x4436801d00ba))))) (q (q (q (q (w 0x56005801b0a0a 0xa2c4fc89271101 0x27e440540198476 0x27e444140258f8e) (w 0x6401283150fc6 0x11ca00cc473016e 0x170c7718e7f05ce 0xa7c1fd80070a32)) (q (w 0x100461b828b0b06 0x7c11d82e313f6 0x4436801d002a 0x2e005801b0a0a) (w 0x40058d9901d1 0x23ba005c33300aa 0x27ea00ac03300ca 0x7434d89811eee))) (q (q (w 0x3841808927053e 0xccc11b85550366 0x1ac01b88ee8037 0x5400d828a804b) (w 0xbf411b823b0aaa 0x40058053012e 0x8ea00ac0670017 0x30da00dcc3702ee)) (q (w 0x117c20085191f1a 0x1a34140823a805f 0xcdc1c080310d8e 0xbc0fa86a907c6) (w 0x92c02c825d06a6 0x1a400f82290152 0x15540d98e410016 0x1414436801d01c2)))) (q (q (q (w 0x5400080071e6a 0xd540be81f48063 0x22410c82d9005e 0x7401880230026) (w 0x3cd428280e110da 0x1a400f8001000e 0xc6199800b002a 0x1f1c3f18a830fa1)) (q (w 0x92c5728076807b 0x1f4a01fc0010152 0x196406888b03de 0x6414588610779) (w 0x1a2c4c086470d36 0xbc03280b10502 0x1414436801d13f6 0x15f401e87508033))) (q (q (w 0x179401780650032 0x6cc6d0803f0046 0x1c00f82370aaa 0x3fec070886d003a) (w 0x5400582290002 0x15419985050062 0x2c11082228017 0x661f28214802b)) (q (w 0x1822017c96901f9 0xbc71a80a101ea 0x7462f81831462 0x124407880ec805f) (w 0x2764017818d09ea 0xf341bc83c90bc6 0xe041f083a50772 0x34ec2cf820907c6)))))) (q (q (q (q (q (w 0x7c008805b0c4a 0x1eac00a805f000e 0x3664074805d125e 0x8c000800b0a0a) (w 0x24bc3d58d9901d2 0xbe02e800b0002 0x10ec27180e71899 0x2fcc493869d1356)) (q (w 0x9c40eb80508063 0x218443282d513b2 0x1dbc6eb403d8126 0x189401e8bf3053e) (w 0x1eac02f805b0022 0xe54074805d125e 0x40058505000e 0x32f45448015005e))) (q (q (w 0xfac018403d805e 0x7c01e8bf3007f 0x14600a802f000e 0x1f343e890150ea1) (w 0x1963b887db0fc6 0x216c44090150ed5 0x1be3c688c71172 0x1c01e806500a2)) (q (w 0x1d6201ec01f005e 0x1465f9829f04aa 0x138c2e1873717e5 0x32f203ac86115a2) (w 0x14600e807500a2 0x1445f9803f00c9 0x7c008803d1512 0xbc00a800b000e)))) (q (q (q (w 0xaf4000401580ce 0xf606480fa805f 0xdc0078063042d 0x192007c06b004a) (w 0xe5417e800f0062 0xbc54485050002 0x3e0009011007a 0xdc058894d1b19)) (q (w 0xbf4059806b013e 0x1e425d83da804b 0x7c40e87551016 0xc605881f9005f) (w 0x1f443a88f070ae1 0x7c01887c70fc6 0x1d3425d8a4c8063 0x123c3bf878f14d2))) (q (q (w 0x38454440518eea 0x7401280510062 0x7c17e803d001e 0x2c808800700a6) (w 0xdda007c0150002 0x10bc21e8b9f02ca 0x5f406880f109d2 0x1cc06f85e505ae)) (q (w 0x84c1a8801f0102 0x884046803d048e 0x2c808800701f6 0x201ec0150002) (w 0x155c7b140638ca2 0x3342d5861d08ca 0x170c39089ab11e2 0x138c34d869d096a))))) (q (q (q (q (w 0xa7c1a287590876 0x19e6ce8cb70b22 0x1d1c13e864b17e5 0x1d6430857d15a2) (w 0x281403a80671c99 0x7c0318229000e 0x2c282800f007a 0x19401f806e80cf)) (q (w 0x18c033803f97e6 0xf400f8505000e 0x2d32031c00b001e 0x203403c80b108be) (w 0xa7c28f40658f8e 0x351c25a800280cf 0x1f44001c9a70fa6 0x19c3c887db0fc6))) (q (q (w 0x147a032c01d00ca 0x194430857d15a2 0x7433c82110366 0x1e453c406581c2) (w 0x1bdc34d8a99103a 0x2c414086871302 0x1e44001801c80cf 0x1f8c3e8857d0007)) (q (w 0x6cc03387c70fb6 0x8a403280230e32 0x1bf2032c0e1003a 0x123c3c78a3d11ba) (w 0x7411480650eea 0x1f1c058802e80cb 0x19e058909e805f 0xc6018802f199a)))) (q (q (q (w 0x1e3c3a6831500a1 0x19401880518eea 0x19600e822901c2 0x2fcc50280671979) (w 0x18c00e80651512 0x3c114803d003e 0x15400a800b000e 0x3e4ed815a8017)) (q (w 0x2dc43308519186e 0xf6024800a802b 0x32f454483b517e5 0x25a2031c1551196) (w 0x198c0b489db1eca 0x1965b880b10cc2 0x1f8c3e880030f8d 0x7451880650fb6))) (q (q (w 0x143c14f8b5c8007 0x2a245f984e30eb2 0x160c36b4065997a 0x13c0238ffb002e) (w 0x27ec00a823a80cf 0x19c003806f88e6 0x3fc000886d003a 0x7c282803d0016)) (q (w 0x68408340678666 0xec01c809b0346 0xe60008ffb01fe 0x1f8c3e8800f0ea1) (w 0x3e0aa851f0cc2 0x1e3c534824f0e99 0x275c14a800f0efe 0xa7c34d80a68077))))))) (q (q (q (q (q (q (w 0x3c001802f1196 0xe00e80e102aa 0x74022803b00a2 0x2f4c05181b318fe) (w 0x47fd80ff0422 0x19c07080070072 0x3e2007c00b007a 0xa545688275047e)) (q (w 0xc4017800305be 0x1d32001c01d01c2 0xc3bf878f154a 0x43c48a812f00e2) (w 0x86c0838e791336 0xe4003800f0442 0x2c07f8ffb01c2 0x1414000803d00ce))) (q (q (w 0x8840318a048007 0x19c00580ff0136 0x84a007c003007a 0xc01e800b015e) (w 0x36409b8cbc805f 0xb40e1821717e6 0x281401f804f008e 0x3c003802f0442)) (q (w 0x3fc00080670006 0xe02a803d0016 0x3bd472f81bd2129 0x400180970382) (w 0x13d40ae886e8017 0xde41e4871d0922 0x1a7c1dc899511c2 0x8241a283e10d36)))) (q (q (q (w 0xa5400f80110b3e 0x38c0508da30172 0xe0401581a31e56 0x1eac04585350196) (w 0x2d4c2968ead17ee 0x9c02e805f0a0a 0xc00580070382 0x165c39b400f8002)) (q (w 0x25c50c852d14d2 0x269479580a1052a 0x280410880c701b2 0x1c0e08027001e) (w 0x15400080030016 0x2e16283508007 0x30dc06a89f908e5 0x36c075866713f6))) (q (q (w 0x1cf472d80830d8e 0x181c1378459047e 0x3e00e80230c06 0x99c06d823505a1) (w 0xf8c1c0800f059e 0x16c00580230032 0x34ec02e8e2f0f56 0x14140008003003e)) (q (w 0x20c2ef84148017 0x27ea007c02304e2 0x83429983810036 0x7c69d801d0016) (w 0x3a419980010a0a 0x36c0488ae48017 0x2b92007c093001e 0x16c00f800f058a))))) (q (q (q (q (w 0x460818014801f 0x7411d8c3708e6 0x27ea00ac9fb003e 0x8ec61b84730022) (w 0x1c00780148023 0x17471787ab01d2 0x82400189e10a0a 0x2e19980010016)) (q (w 0x14140008b850665 0x35a005c0490016 0x92007c3bf0a52 0x1640d04015809a) (w 0x8dc0428809155e 0x66000800b012e 0xb1402988c3097d 0x16411382170066))) (q (q (w 0x640d581a300ee 0x40018097046e 0x256c5a040198016 0x4c035805300fe) (w 0x1022012c38f12fa 0x8440d9823b0802 0x14cc1c0801a8057 0x5246aa83e10416)) (q (w 0x8a4671802b03fa 0x141411b801500a6 0x2fec4fd401b803a 0x6cc140868b0c8e) (w 0x18240a481fd0422 0x6c430857d10ca 0x54029822900e6 0x141411b8c150026)))) (q (q (q (w 0x40018025003a 0x64006801f0016 0x30dc2598472801b 0x345c3d6401589e6) (w 0x22467180151122 0x4546ee8a3108b2 0xc00387b5115e 0x7200dc5050002)) (q (w 0x4c00d80118022 0x1c0058505046e 0x6400f800d0002 0x27ec00a87ac801b) (w 0x1c3da81151462 0x116400880010006 0xcc132826d0c0a 0x8c02982fd006e))) (q (q (w 0xc0038019001a 0x36199801f0016 0x11c05e8583002d 0x3a008c00d009e) (w 0x1bc00e400f98fe 0x141400f8011001e 0x3407f8001000e 0x25c6a0400d8666)) (q (w 0x2c00681c3042e 0x372005c0550002 0x3ae2006c001014a 0x2142007c26304ba) (w 0x1d644e38a050aca 0xd45f980fd1462 0x14c07f810f0042 0x2540d78459001e)))))) (q (q (q (q (w 0x340d58ebd0b42 0x7c0438e110386 0x2c02a853d0a0a 0x2e0008003000e) (w 0x2741cb80ab0309 0x32c034871903fa 0xb0401480050526 0x17fc5fb8ead1f72)) (q (w 0x84428286d5003e 0xad40ea811b00aa 0x400181c10182 0x15c029400f8016) (w 0x414014800f0186 0x30415a81d50236 0x2c00080030382 0xe5c5828a96801f))) (q (q (w 0x14149871902fe 0x3c4fd8a190142 0x14147dc8ead17ee 0xa54013802900aa) (w 0xad40ea811b0582 0x40e080030182 0x3afc4de400f8016 0xa54013804f05be)) (q (w 0xad40ea800f01fe 0x2c0e080030182 0x7c09740118002 0x4416f8f17000a) (w 0x9c00780ff0086 0x30415a81d5052a 0x400581c10006 0x1410d8940800b)))) (q (q (q (w 0xad40ea811b0422 0x2c0e081050182 0xb5a001c0010006 0x2abc03f400582e2) (w 0xccc005c06113aa 0x1743fb81a0801f 0xc02580410002 0x6ac02e800f0023)) (q (w 0x400180f30132 0x1482c400f80aa 0x340d2800301f6 0x1d92002c00f0356) (w 0x1b4032816b01ca 0x170c5378f9500f6 0x7c65e84e30876 0x6ac0058007003a))) (q (q (w 0x17410d8cf301b2 0x68400280f30132 0x3714008800d0012 0x404c81ab034a) (w 0x154007800301e6 0x1842828fb6800b 0x3cc04c805d1402 0x400281c10006)) (q (w 0xe1b1800180aa 0x2002c3650001 0xc1ef400182b2 0x50002) (w 0x0 0x0 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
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
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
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
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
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
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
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
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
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
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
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
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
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
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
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
  intro h6 h7 h8 h16 h24 h55 h59 h87 h95 h117 h125 h128 h136
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u7 := negOk (f:=f) (i:=7) (fun eq => h7 ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u136 := negOk (f:=f) (i:=136) (fun eq => h136 ((endpointIff z 7 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u4 := (R (R (R (R u8 (R (R Z374 u6 6) u7 7) 8) u16 16) u24 24) u136 136)
  have u40 := (R (R (R (R u8 (R (R Z377 u6 6) u7 7) 8) u16 16) u24 24) u136 136)
  have u18 := Z883
  have u82 := Z884
  have u23 := (R u87 Z1129 87)
  have u34 := Z1712
  have u98 := Z1713
  have u36 := (R u40 (R u34 (R u4 Z1812 4) 34) 40)
  have u104 := (R u40 Z2011 40)
  have u119 := (R u55 Z2806 55)
  have u61 := (R u125 Z3124 125)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u68 := (R u4 Z141 4)
  have good : Claims4 f s2577747 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4064,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u82 Z1119 82),Z2088,(R (R Z3118 u123 123) u128 128)⟩,⟨⟨(R u65 Z452 65),Z4131,(R u65 Z452 65),(R u65 Z452 65)⟩,(R (R Z1367 u31 31) u59 59),Z2262,Z3553⟩,⟨Z621,Z1502,Z2511,Z3849⟩,⟨(R Z825 u72 72),Z1746,(R Z2804 u117 117),Z3972⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4080,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u87 Z1217 87),(R u34 Z2122 34),(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z512,Z4148,Z512,Z512⟩,Z1402,Z2307,Z3618⟩,⟨Z656,Z1533,(R u55 Z2613 55),Z3881⟩,⟨(R u82 Z902 82),(R u98 Z1839 98),(R (R (R Z2910 u104 104) u119 119) u128 128),Z3993⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4099,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1273,(R (R Z2191 u47 47) u59 59),Z3327⟩,⟨⟨Z545,Z4164,Z545,Z545⟩,Z1430,Z2345,Z3718⟩,⟨Z718,(R (R (R Z1629 u16 16) u31 31) u64 64),Z2680,Z3934⟩,⟨(R u87 Z961 87),(R u34 Z1911 34),Z2965,Z4015⟩⟩,⟨⟨⟨(R u87 Z346 87),Z4115,(R u87 Z346 87),(R u87 Z346 87)⟩,(R u82 Z1322 82),Z2230,Z3462⟩,⟨Z564,Z1455,Z2371,Z3763⟩,⟨(R Z771 u95 95),(R u34 (R u1 Z1669 1) 34),(R u55 Z2712 55),Z3952⟩,⟨Z1043,(R (R (R Z2008 u104 104) u111 111) u119 119),Z3010,Z4048⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4068,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u87 Z1158 87),Z2094,(R Z3123 u128 128)⟩,⟨⟨Z472,(R Z4136 u117 117),Z472,Z472⟩,Z1381,Z2268,Z3575⟩,⟨Z632,Z1507,(R u34 (R u18 Z2557 18) 34),Z3860⟩,⟨(R u18 (R u1 Z833 1) 18),Z1778,(R u63 (R u55 Z2817 55) 63),Z3977⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4084,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1235,(R u34 Z2137 34),(R u125 Z3211 125)⟩,⟨⟨Z524,Z4152,Z524,Z524⟩,Z1411,Z2311,Z3633⟩,⟨Z660,Z1540,Z2636,Z3921⟩,⟨(R u82 Z909 82),Z1866,(R (R Z2933 u59 59) u61 61),Z3998⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4103,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1283,Z2198,Z3339⟩,⟨Z550,Z1437,Z2357,Z3726⟩,⟨Z722,Z1643,Z2691,Z3938⟩,⟨(R u18 Z972 18),(R u98 Z1936 98),Z2971,Z4036⟩⟩,⟨⟨⟨(R u1 Z417 1),(R Z4119 u117 117),(R u1 Z417 1),(R u1 Z417 1)⟩,(R u82 Z1329 82),Z2242,Z3488⟩,⟨Z597,(R (R Z1471 u31 31) u61 61),Z2378,Z3799⟩,⟨(R (R Z776 u95 95) u111 111),(R u98 (R u65 Z1695 65) 98),Z2753,Z3958⟩,⟨(R u87 Z1063 87),(R u40 (R u8 Z2020 8) 40),Z3016,Z4052⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4072,(R u65 Z30 65),(R u65 Z30 65)⟩,(R (R (R u87 Z1177 87) u95 95) u119 119),Z2103,(R u127 (R u125 Z3162 125) 127)⟩,⟨⟨Z489,Z4140,Z489,Z489⟩,(R (R Z1392 u95 95) u123 123),Z2273,Z3591⟩,⟨Z646,Z1513,(R u98 (R u82 Z2583 82) 98),Z3866⟩,⟨(R u82 (R u65 Z859 65) 82),Z1790,Z2859,Z3983⟩⟩,⟨⟨⟨(R u8 (R u4 Z158 4) 8),Z4091,(R u8 (R u4 Z158 4) 8),(R u8 (R u4 Z158 4) 8)⟩,Z1256,(R u98 Z2152 98),Z3222⟩,⟨⟨Z531,Z4156,Z531,Z531⟩,Z1421,Z2330,Z3641⟩,⟨Z667,Z1547,(R (R Z2645 u119 119) u123 123),Z3926⟩,⟨(R u82 (R Z916 u66 66) 82),Z1882,(R u125 Z2943 125),Z4006⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u72 72),Z4107,(R (R Z296 u66 66) u72 72),(R (R Z296 u66 66) u72 72)⟩,Z1288,(R (R Z2217 u111 111) u123 123),Z3422⟩,⟨Z556,Z1441,Z2362,Z3739⟩,⟨(R (R (R Z746 u7 7) u16 16) u47 47),(R (R Z1654 u95 95) u128 128),Z2696,Z3944⟩,⟨(R u82 Z998 82),(R u98 Z1949 98),Z2990,Z4040⟩⟩,⟨⟨⟨(R u65 Z437 65),Z4123,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1337,Z2253,Z3496⟩,⟨Z610,Z1481,(R u40 Z2446 40),Z3818⟩,⟨Z809,(R u98 Z1732 98),Z2768,Z3964⟩,⟨(R u18 Z1094 18),(R u40 (R Z2032 u36 36) 40),(R (R Z3092 u59 59) u64 64),Z4056⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4076,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,(R u87 Z1210 87),Z2114,Z3177⟩,⟨⟨Z504,(R Z4144 u117 117),Z504,Z504⟩,Z1398,(R (R Z2297 u47 47) u61 61),Z3613⟩,⟨Z651,Z1528,(R u55 Z2595 55),Z3875⟩,⟨(R u18 Z890 18),Z1795,(R (R (R Z2906 u104 104) u119 119) u128 128),Z3987⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4095,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1264,(R u98 Z2160 98),Z3318⟩,⟨⟨Z541,(R Z4160 u117 117),Z541,Z541⟩,Z1426,Z2336,Z3690⟩,⟨Z671,Z1552,Z2656,Z3930⟩,⟨(R u87 Z950 87),(R Z1903 u117 117),(R u125 Z2955 125),Z4011⟩⟩,⟨⟨⟨(R u87 Z342 87),Z4111,(R u87 Z342 87),(R u87 Z342 87)⟩,(R u18 Z1303 18),Z2223,Z3452⟩,⟨Z560,Z1445,Z2367,Z3758⟩,⟨Z751,Z1659,(R u55 Z2703 55),Z3948⟩,⟨(R u82 Z1011 82),(R u55 (R u40 Z1964 40) 55),Z2995,Z4044⟩⟩,⟨⟨⟨(R u65 Z446 65),Z4127,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1349,Z2257,Z3505⟩,⟨(R Z615 u68 68),(R u125 Z1493 125),(R (R (R Z2485 u104 104) u111 111) u128 128),Z3837⟩,⟨Z816,(R u98 Z1739 98),Z2795,Z3968⟩,⟨(R u82 Z1109 82),Z2070,Z3111,(R Z4060 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4065,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z1120 82),Z2089,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z455,Z4132,Z455,Z455⟩,Z1369,Z2265,Z3559⟩,⟨Z622,Z1503,(R Z2537 u117 117),Z3854⟩,⟨(R Z827 u72 72),Z1763,(R u63 (R u55 Z2808 55) 63),Z3974⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4081,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1223,(R u34 Z2125 34),(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z518,Z4149,Z518,Z518⟩,Z1403,(R u125 Z2308 125),Z3619⟩,⟨Z657,Z1534,Z2623,Z3918⟩,⟨(R u82 Z903 82),(R (R Z1850 u68 68) u104 104),(R (R Z2911 u104 104) u128 128),Z3994⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4100,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1274,(R (R Z2193 u47 47) u59 59),Z3328⟩,⟨⟨Z546,Z4165,Z546,Z546⟩,Z1432,Z2349,Z3719⟩,⟨Z719,(R (R (R (R Z1630 u16 16) u24 24) u31 31) u64 64),Z2681,(R Z3935 u117 117)⟩,⟨(R u87 Z962 87),(R u40 (R u34 Z1916 34) 40),Z2966,Z4016⟩⟩,⟨⟨⟨(R Z348 u72 72),Z4116,(R Z348 u72 72),(R Z348 u72 72)⟩,(R u82 Z1323 82),Z2233,Z3463⟩,⟨Z565,Z1464,Z2374,Z3764⟩,⟨(R (R Z773 u95 95) u111 111),(R u98 (R u65 Z1689 65) 98),(R u55 Z2713 55),Z3955⟩,⟨(R Z1046 u23 23),(R (R (R Z2009 u104 104) u111 111) u119 119),Z3012,Z4049⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4069,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u87 Z1161 87),Z2097,(R u127 (R u125 Z3151 125) 127)⟩,⟨⟨(R Z484 u2 2),Z4137,(R Z484 u2 2),(R Z484 u2 2)⟩,(R Z1388 u95 95),Z2269,Z3578⟩,⟨Z633,Z1508,(R u34 (R u18 Z2560 18) 34),Z3861⟩,⟨(R u18 (R u1 Z836 1) 18),Z1779,(R u63 (R u55 Z2820 55) 63),Z3978⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4085,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1236,(R u98 Z2145 98),(R u125 Z3212 125)⟩,⟨⟨Z525,(R Z4153 u117 117),Z525,Z525⟩,Z1412,(R u125 Z2322 125),Z3635⟩,⟨Z663,Z1541,(R (R Z2641 u119 119) u123 123),Z3923⟩,⟨(R u82 Z910 82),Z1872,(R (R Z2934 u59 59) u61 61),Z4000⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4104,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1285,Z2200,Z3341⟩,⟨Z551,Z1438,Z2358,Z3730⟩,⟨Z723,Z1644,Z2692,Z3939⟩,⟨(R u18 Z974 18),(R u98 Z1937 98),Z2977,Z4037⟩⟩,⟨⟨⟨(R u1 Z424 1),Z4120,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u82 Z1331 82),(R Z2247 u36 36),Z3489⟩,⟨Z598,(R (R Z1473 u31 31) u61 61),Z2379,Z3801⟩,⟨Z804,(R (R u34 (R Z1729 u2 2) 34) u36 36),Z2755,Z3959⟩,⟨(R Z1074 u117 117),(R u40 (R u8 Z2021 8) 40),Z3017,Z4053⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4073,(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R (R u87 Z1179 87) u95 95) u119 119),Z2106,(R u127 (R u125 Z3163 125) 127)⟩,⟨⟨Z491,Z4141,Z491,Z491⟩,(R (R Z1393 u95 95) u123 123),Z2275,Z3593⟩,⟨Z647,Z1515,(R u98 (R u82 Z2586 82) 98),Z3868⟩,⟨(R u82 (R u65 Z862 65) 82),Z1791,(R u55 (R u40 Z2862 40) 55),Z3984⟩⟩,⟨⟨⟨Z194,Z4092,Z194,Z194⟩,Z1259,(R u98 Z2154 98),Z3223⟩,⟨⟨Z532,Z4157,Z532,Z532⟩,Z1423,Z2331,Z3642⟩,⟨Z668,Z1549,(R (R Z2646 u119 119) u123 123),Z3927⟩,⟨Z917,Z1893,(R u125 Z2944 125),(R Z4007 u117 117)⟩⟩,⟨⟨⟨(R (R Z299 u66 66) u72 72),Z4108,(R (R Z299 u66 66) u72 72),(R (R Z299 u66 66) u72 72)⟩,(R u18 Z1296 18),(R (R Z2219 u111 111) u123 123),Z3432⟩,⟨Z557,Z1442,Z2363,Z3741⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),(R (R Z1655 u95 95) u128 128),Z2697,Z3945⟩,⟨(R u82 Z1000 82),(R u98 Z1950 98),Z2991,Z4041⟩⟩,⟨⟨⟨(R u65 Z440 65),Z4124,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1341,Z2254,Z3498⟩,⟨(R Z612 u68 68),(R u125 Z1482 125),(R (R (R Z2458 u16 16) u47 47) u64 64),Z3823⟩,⟨Z810,(R u98 Z1735 98),Z2776,Z3965⟩,⟨(R u82 Z1103 82),Z2064,(R (R Z3093 u59 59) u64 64),Z4057⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4077,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,(R u87 Z1212 87),Z2115,Z3196⟩,⟨⟨(R Z507 u66 66),Z4145,(R Z507 u66 66),(R Z507 u66 66)⟩,Z1399,(R (R Z2299 u47 47) u61 61),Z3614⟩,⟨Z652,Z1529,(R u55 Z2600 55),Z3876⟩,⟨(R u18 Z894 18),Z1796,(R (R Z2907 u119 119) u128 128),Z3988⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4096,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1265,(R u98 Z2161 98),Z3319⟩,⟨⟨Z542,(R Z4161 u117 117),Z542,Z542⟩,Z1427,Z2339,Z3697⟩,⟨(R Z694 u16 16),Z1606,(R Z2670 u36 36),Z3931⟩,⟨Z951,Z1905,(R u125 Z2956 125),Z4012⟩⟩,⟨⟨⟨(R u87 Z343 87),Z4112,(R u87 Z343 87),(R u87 Z343 87)⟩,(R u18 Z1306 18),Z2224,Z3456⟩,⟨Z561,Z1446,Z2368,Z3759⟩,⟨Z752,(R u34 (R u1 Z1663 1) 34),(R u55 Z2704 55),Z3949⟩,⟨(R Z1021 u68 68),(R u55 Z1970 55),Z3003,(R Z4045 u117 117)⟩⟩,⟨⟨⟨(R u65 Z447 65),(R Z4128 u117 117),(R u65 Z447 65),(R u65 Z447 65)⟩,(R (R Z1363 u31 31) u59 59),Z2258,Z3521⟩,⟨(R Z616 u68 68),(R Z1494 u95 95),(R (R (R Z2486 u104 104) u111 111) u128 128),Z3840⟩,⟨Z819,(R u98 Z1740 98),Z2799,Z3969⟩,⟨(R u82 Z1113 82),Z2076,Z3112,Z4061⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4066,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1121 82),Z2091,(R (R Z3120 u123 123) u128 128)⟩,⟨⟨Z459,Z4134,Z459,Z459⟩,Z1370,Z2266,Z3572⟩,⟨Z628,Z1504,(R Z2539 u117 117),Z3858⟩,⟨(R Z828 u72 72),(R Z1769 u36 36),(R u63 (R u55 Z2811 55) 63),Z3975⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4082,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1226,(R u34 Z2126 34),(R u125 Z3208 125)⟩,⟨⟨Z519,Z4150,Z519,Z519⟩,Z1404,Z2309,Z3620⟩,⟨Z658,Z1538,Z2624,Z3919⟩,⟨(R u82 Z906 82),Z1852,Z2912,Z3995⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4101,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1277,(R (R Z2195 u47 47) u59 59),Z3333⟩,⟨⟨Z547,Z4166,Z547,Z547⟩,Z1433,Z2355,Z3722⟩,⟨Z720,(R (R (R (R Z1631 u16 16) u24 24) u31 31) u64 64),Z2682,Z3936⟩,⟨Z963,(R u40 (R u34 Z1917 34) 40),Z2968,Z4034⟩⟩,⟨⟨⟨Z406,Z4117,Z406,Z406⟩,(R u82 Z1325 82),Z2235,Z3465⟩,⟨(R Z588 u16 16),(R (R Z1469 u31 31) u61 61),Z2375,Z3765⟩,⟨(R (R Z774 u95 95) u111 111),(R u98 (R u65 Z1692 65) 98),(R u55 Z2716 55),(R Z3956 u117 117)⟩,⟨(R u87 Z1051 87),(R (R Z2010 u111 111) u119 119),Z3013,Z4050⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4070,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u87 Z1167 87),Z2100,(R u127 (R u125 Z3153 125) 127)⟩,⟨⟨Z486,Z4138,Z486,Z486⟩,(R (R Z1389 u95 95) u123 123),Z2270,Z3579⟩,⟨Z634,Z1509,(R u34 (R u18 Z2561 18) 34),Z3863⟩,⟨(R u18 (R u1 Z838 1) 18),Z1780,(R u63 (R u55 Z2823 55) 63),Z3979⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4086,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1242,(R u98 Z2148 98),(R u125 Z3213 125)⟩,⟨⟨Z529,Z4154,Z529,Z529⟩,Z1413,(R Z2324 u111 111),Z3637⟩,⟨Z664,Z1542,(R (R Z2642 u119 119) u123 123),Z3924⟩,⟨(R u82 Z912 82),Z1875,(R (R Z2935 u59 59) u61 61),Z4004⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4105,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1286,Z2205,Z3412⟩,⟨Z554,Z1439,Z2359,Z3733⟩,⟨Z724,Z1646,Z2693,Z3940⟩,⟨(R u18 (R u4 Z986 4) 18),(R u98 Z1938 98),Z2978,Z4038⟩⟩,⟨⟨⟨(R u1 Z426 1),Z4121,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u82 Z1332 82),Z2250,Z3491⟩,⟨Z604,Z1478,Z2380,Z3816⟩,⟨Z806,(R u98 Z1730 98),Z2762,Z3960⟩,⟨(R u18 Z1081 18),(R u40 (R u8 Z2026 8) 40),Z3071,Z4054⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4074 u117 117),(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R (R u87 Z1180 87) u95 95) u119 119),Z2111,(R u127 (R u125 Z3166 125) 127)⟩,⟨⟨Z492,Z4142,Z492,Z492⟩,Z1394,Z2276,Z3595⟩,⟨Z648,Z1516,(R u98 (R u82 Z2587 82) 98),Z3873⟩,⟨(R u82 (R u65 Z864 65) 82),Z1792,(R u55 (R u40 Z2865 40) 55),Z3985⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4093 u117 117),(R u1 Z211 1),(R u1 Z211 1)⟩,Z1260,(R u98 Z2157 98),(R Z3229 u128 128)⟩,⟨⟨Z533,(R Z4158 u117 117),Z533,Z533⟩,Z1424,Z2332,Z3661⟩,⟨Z669,Z1550,Z2647,Z3928⟩,⟨(R Z940 u23 23),(R Z1899 u117 117),(R u125 Z2945 125),(R Z4008 u117 117)⟩⟩,⟨⟨⟨(R u87 Z340 87),(R Z4109 u117 117),(R u87 Z340 87),(R u87 Z340 87)⟩,(R u18 Z1297 18),(R (R Z2221 u111 111) u123 123),Z3434⟩,⟨Z558,Z1443,Z2364,Z3745⟩,⟨(R (R (R (R Z748 u7 7) u16 16) u31 31) u47 47),(R (R Z1656 u95 95) u128 128),Z2699,Z3946⟩,⟨(R u82 Z1007 82),Z1958,Z2992,Z4042⟩⟩,⟨⟨⟨(R u65 Z441 65),Z4125,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1343,Z2255,Z3500⟩,⟨(R Z613 u68 68),(R u125 Z1483 125),(R (R (R Z2482 u104 104) u111 111) u128 128),Z3833⟩,⟨Z813,(R u98 Z1736 98),Z2793,Z3966⟩,⟨(R u82 Z1107 82),Z2065,(R (R Z3094 u59 59) u64 64),Z4058⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4078,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u87 Z1213 87),Z2116,(R (R Z3198 u61 61) u64 64)⟩,⟨⟨(R Z509 u66 66),Z4146,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1400,(R (R Z2300 u47 47) u61 61),Z3615⟩,⟨Z653,Z1530,(R u55 Z2601 55),Z3878⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1827 98),(R (R Z2908 u104 104) u119 119),Z3991⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4097,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1267,Z2166,Z3323⟩,⟨⟨Z543,Z4162,Z543,Z543⟩,Z1428,Z2341,Z3706⟩,⟨(R (R Z695 u6 6) u16 16),(R (R (R Z1627 u16 16) u24 24) u31 31),Z2678,Z3932⟩,⟨Z952,(R u40 (R u34 Z1906 34) 40),(R u125 Z2957 125),Z4013⟩⟩,⟨⟨⟨Z344,Z4113,Z344,Z344⟩,(R u82 Z1316 82),Z2227,Z3458⟩,⟨Z562,Z1447,Z2369,Z3760⟩,⟨Z755,(R u34 (R u1 Z1666 1) 34),Z2706,Z3950⟩,⟨Z1023,Z1997,Z3004,Z4046⟩⟩,⟨⟨⟨(R u65 Z449 65),Z4129,(R u65 Z449 65),(R u65 Z449 65)⟩,(R (R Z1364 u31 31) u59 59),Z2259,Z3524⟩,⟨(R Z617 u68 68),Z1500,(R (R Z2487 u104 104) u128 128),Z3841⟩,⟨Z822,(R u98 Z1742 98),(R Z2801 u117 117),Z3970⟩,⟨(R u82 Z1114 82),Z2080,Z3113,Z4062⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4067,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u87 Z1156 87),Z2093,(R (R Z3122 u123 123) u128 128)⟩,⟨⟨Z460,Z4135,Z460,Z460⟩,Z1375,Z2267,Z3574⟩,⟨Z630,Z1506,(R u34 (R u18 Z2551 18) 34),Z3859⟩,⟨(R Z829 u72 72),Z1777,(R u63 (R u55 Z2814 55) 63),(R Z3976 u117 117)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4083,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z1234 u72 72),(R u34 Z2131 34),(R u125 Z3210 125)⟩,⟨⟨Z522,Z4151,Z522,Z522⟩,Z1406,(R u125 Z2310 125),Z3632⟩,⟨Z659,Z1539,Z2630,Z3920⟩,⟨(R u82 Z907 82),Z1854,Z2922,Z3996⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4102,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1282,(R (R Z2196 u47 47) u59 59),Z3337⟩,⟨⟨Z548,Z4167,Z548,Z548⟩,Z1436,Z2356,Z3724⟩,⟨Z721,(R (R (R Z1632 u16 16) u24 24) u64 64),Z2690,Z3937⟩,⟨Z967,(R u34 Z1922 34),Z2969,Z4035⟩⟩,⟨⟨⟨(R u1 Z414 1),Z4118,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u82 Z1328 82),Z2236,Z3467⟩,⟨Z592,(R (R Z1470 u31 31) u61 61),Z2376,Z3773⟩,⟨(R (R Z775 u95 95) u111 111),(R u98 (R u65 Z1694 65) 98),(R Z2725 u61 61),Z3957⟩,⟨(R u87 Z1052 87),(R u40 Z2019 40),Z3015,Z4051⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4071,(R u65 Z29 65),(R u65 Z29 65)⟩,(R (R u87 Z1176 87) u95 95),Z2102,(R u127 (R u125 Z3154 125) 127)⟩,⟨⟨Z488,Z4139,Z488,Z488⟩,(R (R Z1390 u95 95) u123 123),Z2271,Z3589⟩,⟨Z645,Z1510,(R u98 (R u82 Z2577 82) 98),Z3864⟩,⟨(R u18 (R u1 Z840 1) 18),Z1789,(R u55 (R Z2829 u23 23) 55),Z3980⟩⟩,⟨⟨⟨(R u8 (R u4 Z146 4) 8),Z4090,(R u8 (R u4 Z146 4) 8),(R u8 (R u4 Z146 4) 8)⟩,Z1248,(R u98 Z2151 98),Z3221⟩,⟨⟨Z530,Z4155,Z530,Z530⟩,Z1414,Z2329,Z3639⟩,⟨Z666,Z1545,(R Z2643 u119 119),Z3925⟩,⟨(R u82 Z914 82),Z1880,(R (R Z2938 u59 59) u61 61),Z4005⟩⟩,⟨⟨⟨Z244,Z4106,Z244,Z244⟩,Z1287,Z2211,Z3417⟩,⟨Z555,Z1440,Z2361,Z3735⟩,⟨(R (R (R Z745 u7 7) u16 16) u31 31),Z1649,Z2694,Z3942⟩,⟨(R u82 Z997 82),(R u98 Z1948 98),Z2989,Z4039⟩⟩,⟨⟨⟨(R u65 Z434 65),Z4122,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u82 Z1334 82),Z2252,Z3495⟩,⟨Z607,(R u125 Z1480 125),Z2435,Z3817⟩,⟨Z807,(R u98 Z1731 98),Z2767,Z3962⟩,⟨(R u18 Z1083 18),(R u40 (R u8 Z2031 8) 40),Z3087,Z4055⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4075,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R (R (R u87 Z1181 87) u95 95) u119 119),Z2112,(R u125 (R Z3175 u117 117) 125)⟩,⟨⟨Z497,(R Z4143 u117 117),Z497,Z497⟩,Z1395,Z2285,Z3596⟩,⟨Z650,Z1527,Z2594,Z3874⟩,⟨(R u82 (R u65 Z866 65) 82),Z1794,Z2898,Z3986⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z4094 u117 117),(R u1 Z212 1),(R u1 Z212 1)⟩,Z1262,(R u98 Z2158 98),Z3317⟩,⟨⟨Z539,(R Z4159 u117 117),Z539,Z539⟩,Z1425,Z2333,Z3670⟩,⟨Z670,Z1551,Z2652,Z3929⟩,⟨(R u87 Z948 87),(R Z1901 u117 117),Z2947,Z4010⟩⟩,⟨⟨⟨Z341,Z4110,Z341,Z341⟩,(R u18 Z1299 18),(R (R Z2222 u111 111) u123 123),Z3437⟩,⟨Z559,Z1444,Z2365,Z3756⟩,⟨(R (R (R (R Z749 u7 7) u16 16) u31 31) u47 47),(R (R Z1657 u95 95) u128 128),(R u55 Z2701 55),Z3947⟩,⟨(R u82 Z1009 82),(R u55 (R u40 Z1961 40) 55),Z2994,Z4043⟩⟩,⟨⟨⟨(R u65 Z443 65),Z4126,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1344,Z2256,Z3503⟩,⟨Z614,(R u125 Z1491 125),(R (R Z2484 u111 111) u128 128),Z3835⟩,⟨Z815,(R u98 Z1737 98),Z2794,Z3967⟩,⟨(R u82 Z1108 82),Z2067,(R (R Z3096 u59 59) u64 64),Z4059⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4079,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u87 Z1215 87),(R u34 Z2119 34),(R (R Z3199 u61 61) u64 64)⟩,⟨⟨(R Z510 u66 66),Z4147,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1401,(R (R Z2302 u47 47) u61 61),Z3616⟩,⟨Z654,Z1532,(R u55 Z2606 55),Z3879⟩,⟨(R u82 Z901 82),(R u98 Z1828 98),(R (R (R Z2909 u104 104) u119 119) u128 128),Z3992⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4098,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1271,Z2170,Z3325⟩,⟨⟨Z544,Z4163,Z544,Z544⟩,Z1429,Z2343,Z3716⟩,⟨Z709,(R (R (R Z1628 u24 24) u31 31) u64 64),Z2679,Z3933⟩,⟨(R u87 Z960 87),(R u34 Z1910 34),(R Z2962 u123 123),Z4014⟩⟩,⟨⟨⟨(R u87 Z345 87),Z4114,(R u87 Z345 87),(R u87 Z345 87)⟩,(R u82 Z1319 82),Z2229,Z3460⟩,⟨Z563,Z1453,Z2370,Z3762⟩,⟨Z761,(R u34 (R u1 Z1668 1) 34),Z2710,Z3951⟩,⟨Z1032,(R (R (R Z2005 u104 104) u111 111) u119 119),Z3007,Z4047⟩⟩,⟨⟨⟨(R u65 Z450 65),Z4130,(R u65 Z450 65),(R u65 Z450 65)⟩,(R (R Z1366 u31 31) u59 59),Z2261,Z3525⟩,⟨Z618,Z1501,Z2488,Z3848⟩,⟨(R Z824 u72 72),(R u98 (R Z1745 u66 66) 98),(R Z2802 u117 117),Z3971⟩,⟨(R u82 Z1115 82),Z2086,Z3117,Z4063⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
