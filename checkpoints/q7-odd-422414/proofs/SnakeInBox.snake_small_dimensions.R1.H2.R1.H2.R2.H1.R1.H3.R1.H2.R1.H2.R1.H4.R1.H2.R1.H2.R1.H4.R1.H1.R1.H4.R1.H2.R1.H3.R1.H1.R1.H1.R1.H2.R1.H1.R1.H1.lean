import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2457315 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3211639) (lf 90119) (lf 90119)) (lf 18144022437905) (lf 118211393151111) (lf 136905372803303)) (node (node (lf 17043571204107) (lf 126454307012636) (lf 17043571204107) (lf 17043571204107)) (lf 102816082649227) (lf 114363102478534) (lf 16443662547)) (node (node (lf 14161240211) (lf 16241770610) (lf 14161240211) (lf 14161240211)) (lf 32439284424723) (lf 16443482325) (lf 16980549869)) (node (node (lf 32437539397643) (lf 138552290541646) (lf 32437539397643) (lf 32437539397643)) (lf 12685107371) (lf 68725718605901) (lf 3506497))) (node (node (node (lf 79187223900077411688054791) (lf 86871082516496) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 352291) (lf 14564335817) (lf 15906726115)) (node (node (lf 113811198713999) (lf 126454441230366) (lf 113811198713999) (lf 113811198713999)) (lf 12685025453) (lf 114912858316945) (lf 9150688575524852891828)) (node (node (lf 17044108140563) (lf 16643981366) (lf 17044108140563) (lf 17044108140563)) (lf 7852236853) (lf 118761685827734) (lf 3547567)) (node (node (lf 102814874558603) (lf 131956025983066) (lf 102814874558603) (lf 102814874558603)) (lf 106115557187741) (lf 139103322218653) (lf 3457359))) (node (node (node (lf 110511187435657) (lf 138548129792016) (lf 110511187435657) (lf 110511187435657)) (lf 1876137) (lf 129207314784459) (lf 139104396091627)) (node (node (lf 97316511015053) (lf 14362001443) (lf 97316511015053) (lf 97316511015053)) (lf 96218677297294) (lf 8855378520966094717072) (lf 8121131097)) (node (node (lf 118208171532435) (lf 12885450816) (lf 118208171532435) (lf 118208171532435)) (lf 3691405335) (lf 136903762043081) (lf 3490077)) (node (node (lf 86322065875085) (lf 16108003440) (lf 86322065875085) (lf 86322065875085)) (lf 35738221944865) (lf 123709823844560) (lf 3408225))) (node (node (node (lf 13624270987) (lf 128653061865496) (lf 13624270987) (lf 13624270987)) (lf 12416524455) (lf 14832771277) (lf 1657386792259289136)) (node (node (lf 1543675923) (lf 16644333688) (lf 1543675923) (lf 1543675923)) (lf 132504104607919) (lf 981902380739747986) (lf 2072811)) (node (node (lf 119309428007063) (lf 15435874371) (lf 119309428007063) (lf 119309428007063)) (lf 136901614280857) (lf 51133398212635) (lf 3162419)) (node (node (lf 1302559) (lf 133057014022256) (lf 1302559) (lf 1302559)) (lf 1679561) (lf 1908965) (lf 3539307)))) (node (node (node (node (lf 1138823) (lf 3449251) (lf 1138823) (lf 1138823)) (lf 53328528793617) (lf 1035941177416278150) (lf 136904835915945)) (node (node (lf 43432789811215) (lf 136349911810076) (lf 43432789811215) (lf 43432789811215)) (lf 8633859947400709554314) (lf 113813011087502) (lf 2007157)) (node (node (lf 15944596496403) (lf 12885426230) (lf 15944596496403) (lf 15944596496403)) (lf 102816485367955) (lf 5973401683) (lf 139104664527037)) (node (node (lf 32437673615371) (lf 15369683030) (lf 32437673615371) (lf 32437673615371)) (lf 35738222026805) (lf 68725987057693) (lf 3195205))) (node (node (node (lf 11208351879) (lf 102264245534736) (lf 11208351879) (lf 11208351879)) (lf 1400995) (lf 14564270217) (lf 15772442827)) (node (node (lf 96217938911367) (lf 136350046027806) (lf 96217938911367) (lf 96217938911367)) (lf 15906349229) (lf 132506252353743) (lf 991335)) (node (node (lf 47832447000599) (lf 113262180548666) (lf 47832447000599) (lf 47832447000599)) (lf 12148170901) (lf 66526963769429) (lf 3326217)) (node (node (lf 120407194820755) (lf 15033213024) (lf 120407194820755) (lf 120407194820755)) (lf 106115557138589) (lf 8265136760400524181660) (lf 3277139))) (node (node (node (lf 900812294652502150) (lf 10939990040) (lf 900812294652502150) (lf 900812294652502150)) (lf 1026919682631073954) (lf 1053955576194228362) (lf 139104396091565)) (node (node (lf 114910844559503) (lf 15033172003) (lf 114910844559503) (lf 114910844559503)) (lf 62125695672337) (lf 1728595) (lf 66528306077785)) (node (node (lf 963857191810515078) (lf 123158187999296) (lf 963857191810515078) (lf 963857191810515078)) (lf 35737953558569) (lf 123709622493337) (lf 3440927)) (node (node (lf 121506572230797) (lf 16644874360) (lf 121506572230797) (lf 121506572230797)) (lf 1441187618644951072) (lf 123709823844560) (lf 3539297))) (node (node (node (lf 9887797121270329483274) (lf 138548666662936) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 11879653513) (lf 14832738445) (lf 132506990739664)) (node (node (lf 3422773267) (lf 12483674170) (lf 3422773267) (lf 3422773267)) (lf 132503030833297) (lf 5973385299) (lf 1990875)) (node (node (lf 119309428007049) (lf 16643981379) (lf 119309428007049) (lf 119309428007049)) (lf 136901614182553) (lf 1558296054712582170) (lf 3359031)) (node (node (lf 1288046537603203086) (lf 138554706460786) (lf 1288046537603203086) (lf 1288046537603203086)) (lf 1876173) (lf 7047274567) (lf 3375473)))) (node (node (node (node (lf 1335435) (lf 3391869) (lf 1335435) (lf 1335435)) (lf 53328528777241) (lf 5973352521) (lf 8855486620552901755048)) (node (node (lf 87420906365067) (lf 10603642910) (lf 87420906365067) (lf 87420906365067)) (lf 4094042157) (lf 62128917192783) (lf 68727597867061)) (node (node (lf 86321931657363) (lf 14630469686) (lf 86321931657363) (lf 86321931657363)) (lf 1089973376418857106) (lf 5839151127) (lf 3195139)) (node (node (lf 50031738707979) (lf 133055269191766) (lf 50031738707979) (lf 50031738707979)) (lf 68723570860085) (lf 139103322218715) (lf 3342661))) (node (node (node (lf 13356032135) (lf 119856431841296) (lf 13356032135) (lf 13356032135)) (lf 434211) (lf 50033081294923) (lf 1941613)) (node (node (lf 7600770206283894702214) (lf 442403) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 97318524510351) (lf 123709085556881) (lf 942167)) (node (node (lf 47830836371463) (lf 12483076154) (lf 47830836371463) (lf 47830836371463)) (lf 16443187381) (lf 66526963769369) (lf 3424531)) (node (node (lf 8043618172539944263818) (lf 131956428636256) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 139101174472861) (lf 1843297) (lf 3359067))) (node (node (node (lf 5033287691) (lf 105563317338136) (lf 5033287691) (lf 5033287691)) (lf 783718705347707014) (lf 6241755211) (lf 9298240007368016167084)) (node (node (lf 114910844559497) (lf 15436374118) (lf 114910844559497) (lf 114910844559497)) (lf 62126769446929) (lf 102158438002440724053245970) (lf 136905641107641)) (node (node (lf 84626873552489231146975240) (lf 131954281152576) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 35737953542169) (lf 136904298930329) (lf 3178789)) (node (node (lf 121508719730837) (lf 131956831289446) (lf 121508719730837) (lf 121508719730837)) (lf 12953551024) (lf 1053968771944571042) (lf 3178857))) (node (node (node (lf 95118293049483) (lf 10469425180) (lf 95118293049483) (lf 95118293049483)) (lf 15637749897) (lf 44535523139599) (lf 1085497268139327664)) (node (node (lf 10134659219) (lf 14362722390) (lf 10134659219) (lf 10134659219)) (lf 132504104607889) (lf 7852433429) (lf 1794235)) (node (node (lf 972878684850667656) (lf 123159127523406) (lf 972878684850667656) (lf 972878684850667656)) (lf 1116994424494424216) (lf 14698504347) (lf 3506491)) (node (lf 10671571094) (lf 43435608825863) (lf 127008828350631) (lf 3482023)))) (node (node (node (node (lf 4764803079) (lf 3539325) (lf 4764803079) (lf 4764803079)) (lf 35736342700049) (lf 14027399367) (lf 59930564976683)) (node (node (lf 96216999387271) (lf 117658348077086) (lf 96216999387271) (lf 96216999387271)) (lf 11879686315) (lf 62128917192777) (lf 136905641320629)) (node (node (lf 954848893111279762) (lf 15435874358) (lf 954848893111279762) (lf 954848893111279762)) (lf 7852171315) (lf 118211661586583) (lf 3326211)) (node (node (lf 102815008792731) (lf 14630559834) (lf 102815008792731) (lf 102815008792731)) (lf 68723839311901) (lf 139103322218709) (lf 3162443))) (node (node (node (lf 84122371432583) (lf 128652524994576) (lf 84122371432583) (lf 84122371432583)) (lf 1417379) (lf 99740291233316286277107722) (lf 68727060930637)) (node (node (lf 44533509398541) (lf 12885426211) (lf 44533509398541) (lf 44533509398541)) (lf 96768768688294) (lf 132505178546321) (lf 712759)) (node (node (lf 118207768879251) (lf 131953878499386) (lf 118207768879251) (lf 118207768879251)) (lf 9002857885867424759956) (lf 119311441764505) (lf 3522841)) (node (node (lf 33537051025429) (lf 15435874405) (lf 33537051025429) (lf 33537051025429)) (lf 9298023808194401697948) (lf 1585320401323032608) (lf 3539291))) (node (node (node (lf 11476770955) (lf 123155503644696) (lf 11476770955) (lf 11476770955)) (lf 3825606697) (lf 14027432139) (lf 1974385)) (node (node (lf 936845489248256140) (lf 16107462768) (lf 936845489248256140) (lf 936845489248256140)) (lf 106114751783081) (lf 133605361361107) (lf 136905573990584)) (node (node (lf 101715094462613) (lf 13825065027) (lf 101715094462613) (lf 101715094462613)) (lf 66524816023577) (lf 9150562459341049888920) (lf 3309861)) (node (node (lf 990895282651873428) (lf 131957099724906) (lf 990895282651873428) (lf 990895282651873428)) (lf 680003) (lf 860261) (lf 3359083))) (node (node (node (lf 112711552966797) (lf 117658213859356) (lf 112711552966797) (lf 112711552966797)) (lf 10994736873683535806474) (lf 1504245711217672206) (lf 7852679219)) (node (node (lf 10403111059) (lf 1876142) (lf 10403111059) (lf 10403111059)) (lf 8855301943827497287824) (lf 14295916693) (lf 1711436585663037500)) (node (node (lf 17044376608779) (lf 128656685744206) (lf 17044376608779) (lf 17044376608779)) (lf 1414163272303001642) (lf 53332555817037) (lf 3375425)) (node (lf 18144022470681) (lf 127007486189767) (lf 127008761233574) (lf 3277173))))) (node (node (node (node (node (lf 155655) (lf 3252619) (lf 155655) (lf 155655)) (lf 35736342749209) (lf 127007486173319) (lf 132506789404873)) (node (node (lf 43431850270731) (lf 128653330300956) (lf 43431850270731) (lf 43431850270731)) (lf 129205167055019) (lf 936862535504150670) (lf 134706483716307)) (node (node (lf 14161436819) (lf 16644423800) (lf 14161436819) (lf 14161436819)) (lf 63225878470707) (lf 14832803989) (lf 16980549853)) (node (node (lf 50031738724379) (lf 119861129461846) (lf 50031738724379) (lf 50031738724379)) (lf 12550758555) (lf 68725718605853) (lf 3522881))) (node (node (node (lf 9597689991) (lf 10939924496) (lf 9597689991) (lf 9597689991)) (lf 417827) (lf 15638077641) (lf 130307900334251)) (node (node (lf 96217938911371) (lf 128653464518686) (lf 96217938911371) (lf 96217938911371)) (lf 11879686285) (lf 123709085573321) (lf 9298262528114529304756)) (node (node (lf 17044108140551) (lf 16912449590) (lf 17044108140551) (lf 17044108140551)) (lf 93091568025198314593337364) (lf 118211594469526) (lf 3383707)) (node (node (lf 120407060603019) (lf 133055537627226) (lf 120407060603019) (lf 120407060603019)) (lf 139101174472891) (lf 139103053717661) (lf 3490127))) (node (node (node (lf 110512261177481) (lf 85772107743256) (lf 110512261177481) (lf 110512261177481)) (lf 1482925) (lf 129207314800843) (lf 132507057873101)) (node (node (lf 114908697059469) (lf 14362632278) (lf 114908697059469) (lf 114908697059469)) (lf 1450033) (lf 8855446076609906966672) (lf 8121131065)) (node (node (lf 118208171532423) (lf 113262583201856) (lf 118208171532423) (lf 118208171532423)) (lf 11437233557518980268054) (lf 119311441666201) (lf 3522845)) (node (node (lf 103914386186389) (lf 16241279077) (lf 103914386186389) (lf 103914386186389)) (lf 1441187618913452080) (lf 15101296856) (lf 3473761))) (node (node (node (lf 11476885643) (lf 131951596797976) (lf 11476885643) (lf 11476885643)) (lf 11342766217) (lf 15906513101) (lf 132507057856689)) (node (node (lf 1812111379) (lf 16912449571) (lf 1812111379) (lf 1812111379)) (lf 132503030849681) (lf 1089990970819895442) (lf 2072795)) (node (node (lf 101715094446217) (lf 15704342595) (lf 101715094446217) (lf 101715094446217)) (lf 106115288604825) (lf 50033349713947) (lf 3309875)) (node (node (lf 1288047087694594070) (lf 136355548954736) (lf 1288047087694594070) (lf 1288047087694594070)) (lf 1745097) (lf 1941733) (lf 3244397)))) (node (node (node (node (lf 1204359) (lf 3187075) (lf 1204359) (lf 1204359)) (lf 53330676293663) (lf 1035945575462789254) (lf 136905372803273)) (node (node (lf 43432789794827) (lf 138548935098396) (lf 43432789794827) (lf 43432789794827)) (lf 8633913990596238000266) (lf 1712209) (lf 68727597867123)) (node (node (lf 29138736029715) (lf 548918) (lf 29138736029715) (lf 29138736029715)) (lf 133602810945683) (lf 5973401623) (lf 1139544861982818492)) (node (node (lf 50029859659787) (lf 126458199326806) (lf 50029859659787) (lf 50029859659787)) (lf 35738222026797) (lf 105181121517887267174711324) (lf 3227973))) (node (node (node (lf 13355835527) (lf 105562780467216) (lf 13355835527) (lf 13355835527)) (lf 1466531) (lf 15638012041) (lf 129207851638955)) (node (node (lf 113810124955783) (lf 138549069316126) (lf 113810124955783) (lf 113810124955783)) (lf 15906218125) (lf 123709085573265) (lf 991319)) (node (node (lf 30238650327059) (lf 117660227125306) (lf 30238650327059) (lf 30238650327059)) (lf 16443154611) (lf 53332287332377) (lf 3326221)) (node (node (lf 102815008776331) (lf 15369764960) (lf 102815008776331) (lf 102815008776331)) (lf 139101174472885) (lf 9298167940976811344028) (lf 3293523))) (node (node (node (lf 1138699) (lf 11678187544) (lf 1138699) (lf 1138699)) (lf 1368103) (lf 1053962173263995018) (lf 132507057627309)) (node (node (lf 97316510998665) (lf 15033720928) (lf 97316510998665) (lf 97316510998665)) (lf 35737416572945) (lf 63228026200147) (lf 66527500640313)) (node (node (lf 1253401) (lf 15369502784) (lf 1253401) (lf 1253401)) (lf 35737953558553) (lf 136903762026649) (lf 3473695)) (node (node (lf 121508719730843) (lf 16912449637) (lf 121508719730843) (lf 121508719730843)) (lf 106115490054320) (lf 1859683) (lf 3162467))) (node (node (node (lf 86321394720907) (lf 86871887822876) (lf 86321394720907) (lf 86321394720907)) (lf 15637815465) (lf 15906480269) (lf 132506990739632)) (node (node (lf 5570256915) (lf 12886327360) (lf 5570256915) (lf 5570256915)) (lf 106114751733905) (lf 7852433491) (lf 1990843)) (node (node (lf 828746454143238280) (lf 16912449603) (lf 828746454143238280) (lf 828746454143238280)) (lf 864792845361676440) (lf 1558295504352788506) (lf 3211577)) (node (node (lf 87421577519247) (lf 138555109113976) (lf 87421577519247) (lf 87421577519247)) (lf 1876181) (lf 128108608643271) (lf 3408241)))) (node (node (node (node (lf 1335443) (lf 3416479) (lf 1335443) (lf 1335443)) (lf 35736342732817) (lf 7047094345) (lf 9150634525732254580904)) (node (node (lf 96216999387275) (lf 102265185058846) (lf 96216999387275) (lf 96216999387275)) (lf 7315267629) (lf 53331750412305) (lf 112434528969722038816768052)) (node (node (lf 99516339626131) (lf 15033172022) (lf 99516339626131) (lf 99516339626131)) (lf 1482805) (lf 119311441748167) (lf 3227907)) (node (node (lf 85231410240267290920763402) (lf 136353804124246) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 68723570860061) (lf 123709890977949) (lf 3162439))) (node (node (node (lf 22541666230281) (lf 123154966773776) (lf 22541666230281) (lf 22541666230281)) (lf 368681) (lf 58829979639883) (lf 68727060930667)) (node (node (lf 7600842263877932630150) (lf 1335350) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 97318524477583) (lf 132505178579089) (lf 942135)) (node (node (lf 47832447049751) (lf 15369453626) (lf 47832447049751) (lf 47832447049751)) (lf 12685058197) (lf 103972048106303450790821912) (lf 3326229)) (node (node (lf 8043618171440365453450) (lf 133055940280416) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 139100905971869) (lf 53332287299617) (lf 3391835))) (node (node (node (lf 2885902347) (lf 113259898847256) (lf 2885902347) (lf 2885902347)) (lf 1035920284480454790) (lf 7315497035) (lf 8855504637150434525356)) (node (node (lf 792713258540826760) (lf 15704342563) (lf 792713258540826760) (lf 792713258540826760)) (lf 106114751783085) (lf 120410953392339) (lf 136904835801273)) (node (node (lf 84628054252200188107210772) (lf 133053792796736) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 66524816023605) (lf 136903761928345) (lf 3195173)) (node (node (lf 121508719730829) (lf 133056342933606) (lf 121508719730829) (lf 121508719730829)) (lf 12953518256) (lf 1089997568963535010) (lf 3211625))) (node (node (node (lf 112710479093899) (lf 102265050841116) (lf 112710479093899) (lf 112710479093899)) (lf 1400875) (lf 1504246261309063238) (lf 1990771)) (node (node (lf 10403094675) (lf 14631157850) (lf 10403094675) (lf 10403094675)) (lf 7084346957107568115856) (lf 14564368595) (lf 1135040162709586106)) (node (node (lf 972878684850651272) (lf 13825253454) (lf 972878684850651272) (lf 972878684850651272)) (lf 1116998273120665752) (lf 990912328639266970) (lf 3522875)) (node (lf 10671571086) (lf 56630151012359) (lf 127558852821190) (lf 3506545)))) (node (node (node (node (lf 1543626759) (lf 3383707) (lf 1543626759) (lf 1543626759)) (lf 53328528744465) (lf 14564270279) (lf 1630362445917470794)) (node (node (lf 113809185431687) (lf 119857371365406) (lf 113809185431687) (lf 113809185431687)) (lf 12684992683) (lf 62128917192721) (lf 139104933028053)) (node (node (lf 954862087250813074) (lf 15704342582) (lf 954862087250813074) (lf 954862087250813074)) (lf 4094107701) (lf 118761685926086) (lf 3350935)) (node (node (lf 120407194837147) (lf 15369715802) (lf 120407194837147) (lf 120407194837147)) (lf 95509714816837451367415836) (lf 123709890928797) (lf 3244363))) (node (node (node (lf 92919001325703) (lf 131951059927056) (lf 92919001325703) (lf 92919001325703)) (lf 1482915) (lf 120410416455883) (lf 68727060930605)) (node (node (lf 82209907429036952849072140) (lf 12886237248) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 792729753094504590) (lf 132506252353681) (lf 13798705061769037660214)) (node (node (lf 87421443301511) (lf 133053390143546) (lf 87421443301511) (lf 87421443301511)) (lf 3825655859) (lf 123709622509769) (lf 3244315)) (node (node (lf 85835946946058649289785356) (lf 15436914790) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 9298023808194401632412) (lf 1585320401054597152) (lf 3244381))) (node (node (node (lf 13624254603) (lf 10201374744) (lf 13624254603) (lf 13624254603)) (lf 7046832169) (lf 14832738507) (lf 1657386792527921232)) (node (node (lf 936845489248256136) (lf 16241279011) (lf 936845489248256136) (lf 936845489248256136)) (lf 97318524493969) (lf 133605361377491) (lf 1121530463204868280)) (node (node (lf 119307280507029) (lf 14362001475) (lf 119307280507029) (lf 119307280507029)) (lf 94300641405253634983526424) (lf 9150593986187708924056) (lf 3326245)) (node (node (lf 990895282651873420) (lf 133056611369066) (lf 990895282651873420) (lf 990895282651873420)) (lf 811075) (lf 893029) (lf 3391851))) (node (node (node (lf 918828891648401546) (lf 119857237147676) (lf 918828891648401546) (lf 918828891648401546)) (lf 102816082665643) (lf 114912858300559) (lf 64329148424243)) (node (node (lf 12013723795) (lf 15436464230) (lf 12013723795) (lf 12013723795)) (lf 8855301943827363070096) (lf 14832836821) (lf 1711436585662906428)) (node (node (lf 32437673631771) (lf 131955220676686) (lf 32437673631771) (lf 32437673631771)) (lf 1414163272303001626) (lf 68725987057755) (lf 3408193)) (node (lf 18144022470673) (lf 127008023060679) (lf 1908841) (lf 3309941))))) (node (node (node (node (node (lf 286727) (lf 3342711) (lf 286727) (lf 286727)) (lf 53328528793625) (lf 127008023044231) (lf 132506789404841)) (node (node (lf 17043571204103) (lf 131951865233436) (lf 17043571204103) (lf 17043571204103)) (lf 129204361715851) (lf 114363102478478) (lf 16309313747)) (node (node (lf 7748434236364146507923) (lf 16912859260) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 63225878437907) (lf 9003002018649834406036) (lf 16980484317)) (node (node (lf 32437673615379) (lf 123159664394326) (lf 32437673615379) (lf 32437673615379)) (lf 846779546229620890) (lf 68725987057749) (lf 3547567))) (node (node (node (lf 13355786375) (lf 11678122000) (lf 13355786375) (lf 13355786375)) (lf 811043) (lf 14027399305) (lf 15906726059)) (node (node (lf 113810124955787) (lf 131951999451166) (lf 113810124955787) (lf 113810124955787)) (lf 15906250925) (lf 132505178595529) (lf 9298276040562678857908)) (node (node (lf 30238650343447) (lf 105565599039546) (lf 30238650343447) (lf 30238650343447)) (lf 12416622771) (lf 1777753) (lf 3424519)) (node (node (lf 120409073885339) (lf 136354072559706) (lf 120409073885339) (lf 120409073885339)) (lf 103916399665309) (lf 139103053652125) (lf 3539279))) (node (node (node (lf 110512261243017) (lf 86871619387416) (lf 110512261243017) (lf 110512261243017)) (lf 1876141) (lf 120410416439435) (lf 132507057873069)) (node (node (lf 97316511015049) (lf 14630469667) (lf 97316511015049) (lf 97316511015049)) (lf 35737416605713) (lf 8855446076609906933904) (lf 8121032793)) (node (node (lf 711652314142883974) (lf 117660629778496) (lf 711652314142883974) (lf 711652314142883974)) (lf 1515577) (lf 136903762043033) (lf 3359007)) (node (node (lf 121506572230805) (lf 16242221170) (lf 121506572230805) (lf 121506572230805)) (lf 1441187618913452064) (lf 15101296848) (lf 3490145))) (node (node (node (lf 13624369291) (lf 133051108442136) (lf 13624369291) (lf 13624369291)) (lf 15637749927) (lf 14027432077) (lf 132507057660081)) (node (node (lf 3422740499) (lf 16912769148) (lf 3422740499) (lf 3422740499)) (lf 106114751766673) (lf 1089990970954113170) (lf 2072763)) (node (node (lf 119307280490633) (lf 16107044931) (lf 119307280490633) (lf 119307280490633)) (lf 136902151184553) (lf 1558296054712647754) (lf 3326259)) (node (node (lf 1288047087694594062) (lf 138554572243056) (lf 1288047087694594062) (lf 1288047087694594062)) (lf 1876169) (lf 2007269) (lf 3342701)))) (node (node (node (node (lf 1335431) (lf 3219847) (lf 1335431) (lf 1335431)) (lf 18143888220177) (lf 5973286983) (lf 136905372803241)) (node (node (lf 43432789794823) (lf 10940039198) (lf 43432789794823) (lf 43432789794823)) (lf 3288703019) (lf 53331750412365) (lf 68727329415221)) (node (node (lf 46731190542357) (lf 13825065014) (lf 46731190542357) (lf 46731190542357)) (lf 837768498751226002) (lf 5839151175) (lf 3162371)) (node (node (lf 50031738740763) (lf 128657222615126) (lf 50031738740763) (lf 50031738740763)) (lf 35738222026781) (lf 123709890978005) (lf 3260741))) (node (node (node (lf 11208417415) (lf 113259361976336) (lf 11208417415) (lf 11208417415)) (lf 1859747) (lf 8560262142083443769480) (lf 15772246187)) (node (node (lf 113811198697607) (lf 1425443) (lf 113811198697607) (lf 113811198697607)) (lf 8707709976289488486540) (lf 132505178595473) (lf 991287)) (node (node (lf 47830836371475) (lf 119859250413626) (lf 47830836371475) (lf 47830836371475)) (lf 12685090997) (lf 66526963769417) (lf 3244303)) (node (node (lf 120407194820747) (lf 126458870415456) (lf 120407194820747) (lf 120407194820747)) (lf 106115557073053) (lf 9298167940976811278492) (lf 3342675))) (node (node (node (lf 1006739467) (lf 10200989720) (lf 1006739467) (lf 1006739467)) (lf 127005338443943) (lf 1053962173398212746) (lf 139104127393965)) (node (node (lf 114908697043081) (lf 1876131) (lf 114908697043081) (lf 114908697043081)) (lf 62126769446953) (lf 63228026216531) (lf 13872496542763149099064)) (node (node (lf 31337759301653) (lf 126456722931776) (lf 31337759301653) (lf 31337759301653)) (lf 66524816023607) (lf 136904298930377) (lf 3490079)) (node (node (lf 103914386137229) (lf 16913309820) (lf 103914386137229) (lf 103914386137229)) (lf 106115490054320) (lf 106994141352965631956762658) (lf 3195235))) (node (node (node (lf 95117487743115) (lf 10940022812) (lf 95117487743115) (lf 95117487743115)) (lf 12416524425) (lf 8707854109071898132620) (lf 132506990543024)) (node (node (lf 5570453523) (lf 1425475) (lf 5570453523) (lf 5570453523)) (lf 132504104607913) (lf 7852466261) (lf 1925339)) (node (node (lf 972861642219094152) (lf 117661569302606) (lf 972861642219094152) (lf 972861642219094152)) (lf 1116998273120764072) (lf 121510733439179) (lf 3359035)) (node (lf 87421510402190) (lf 125358554317000) (lf 128108608643239) (lf 3441009)))) (node (node (node (node (lf 89070240874630) (lf 3473789) (lf 89070240874630) (lf 89070240874630)) (lf 53328528777233) (lf 7047159881) (lf 9150666052578913616040)) (node (node (lf 113809185431691) (lf 105563719991326) (lf 113809185431691) (lf 113809185431691)) (lf 7315365933) (lf 62127843434513) (lf 139104933028083)) (node (node (lf 99516339658901) (lf 827446) (lf 99516339658901) (lf 99516339658901)) (lf 3825639475) (lf 119311441748119) (lf 3260675)) (node (node (lf 87421711769747) (lf 138552827412566) (lf 87421711769747) (lf 87421711769747)) (lf 68723839311925) (lf 121510733455517) (lf 3211591))) (node (node (node (lf 9740205152083120300038) (lf 15369109520) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 10773348927599370633250) (lf 50033081278475) (lf 68726792478797)) (node (node (lf 1187857) (lf 12482723875) (lf 1187857) (lf 1187857)) (lf 96218744414351) (lf 132506252353737) (lf 843863)) (node (node (lf 84023517546404981246148614) (lf 126456320278586) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 16443220149) (lf 123709622509781) (lf 3211543)) (node (node (lf 8043618172539877081226) (lf 136354475212896) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 139100905906333) (lf 1585320401323098192) (lf 3473755))) (node (node (node (lf 9597722763) (lf 117657945423896) (lf 9597722763) (lf 9597722763)) (lf 1035923583015338118) (lf 5436448781) (lf 9298226494919463764140)) (node (node (lf 936828446616682632) (lf 15704809578) (lf 936828446616682632) (lf 936828446616682632)) (lf 97318524526737) (lf 133605092925651) (lf 136905574121688)) (node (node (lf 84628054252200188107210760) (lf 136352327729216) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 35737953443865) (lf 9150593986187843240136) (lf 3227941)) (node (node (lf 846763051944411276) (lf 136354877866086) (lf 846763051944411276) (lf 846763051944411276)) (lf 581699) (lf 1089999767986790562) (lf 3309929))) (node (node (node (lf 95118293082253) (lf 105563585773596) (lf 95118293082253) (lf 95118293082253)) (lf 58827831877675) (lf 1504246261309063182) (lf 7852679267)) (node (node (lf 12013707411) (lf 15033811040) (lf 12013707411) (lf 12013707411)) (lf 8855301943827497320616) (lf 14832804051) (lf 2072701)) (node (node (lf 1269787) (lf 15369617486) (lf 1269787) (lf 1269787)) (lf 1531963) (lf 1810525) (lf 3326269)) (node (lf 10671538318) (lf 98531217821732469624815622) (lf 127558852821158) (lf 3539313)))) (node (node (node (node (lf 4764852231) (lf 83572547584016) (lf 4764852231) (lf 4764852231)) (lf 53330676293657) (lf 15638012103) (lf 1630362445917274154)) (node (node (lf 96217938927759) (lf 123155906297886) (lf 96217938927759) (lf 96217938927759)) (lf 11611234445) (lf 123709085573325) (lf 139104933028021)) (node (node (lf 954862087519248530) (lf 16107044918) (lf 954862087519248530) (lf 954862087519248530)) (lf 7852204085) (lf 972895731106496662) (lf 3482023)) (node (node (lf 102814874558611) (lf 126458467762266) (lf 102814874558611) (lf 102814874558611)) (lf 106115557187765) (lf 139103322218701) (lf 3359055))) (node (node (node (lf 110511187370119) (lf 133050571571216) (lf 110511187370119) (lf 110511187370119)) (lf 1417385) (lf 129206509478091) (lf 110016824868412175078228012)) (node (node (lf 82209907429036952849072136) (lf 13825064995) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 96768768688270) (lf 8855446076609906966728) (lf 2039929)) (node (node (lf 118208171548823) (lf 136351925076026) (lf 118208171548823) (lf 118208171548823)) (lf 3825655847) (lf 136904298930391) (lf 3375389)) (node (node (lf 85837127663781805736280084) (lf 15705350250) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 9298010295745849426076) (lf 12986944727638820388896) (lf 3318163))) (node (node (node (lf 10403045515) (lf 15369175064) (lf 10403045515) (lf 10403045515)) (lf 7046897705) (lf 15906480331) (lf 1657386792527921200)) (node (node (lf 936845489248239752) (lf 16241680498) (lf 936845489248239752) (lf 936845489248239752)) (lf 132503030849705) (lf 120410953375891) (lf 136904768684216)) (node (node (lf 101715094462601) (lf 14630469699) (lf 101715094462601) (lf 101715094462601)) (lf 106115288703129) (lf 1794139) (lf 3244331)) (node (node (lf 8117414155484147122316) (lf 136355146301546) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 696393) (lf 958565) (lf 3457387))) (node (node (node (lf 918828892453707914) (lf 123155772080156) (lf 918828892453707914) (lf 918828892453707914)) (lf 96218878664843) (lf 114912858267791) (lf 7718199347)) (node (node (lf 14161207443) (lf 15704899690) (lf 14161207443) (lf 14161207443)) (lf 1466419) (lf 16443449557) (lf 1711436585126035516)) (node (node (lf 50029859676187) (lf 133054732320846) (lf 50029859676187) (lf 50029859676187)) (lf 1414163272302936090) (lf 53332555816989) (lf 3440961)) (node (lf 35736342749213) (lf 118210990497927) (lf 66528037642313) (lf 3342709))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 3375481) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 35736342749201) (lf 963883583378350214) (lf 136904835915977)) (node (node (lf 43431850270727) (lf 133051376877596) (lf 43431850270727) (lf 43431850270727)) (lf 8633913991695816810658) (lf 114363102445710) (lf 1099011914909499570)) (node (node (lf 1220629) (lf 12482723894) (lf 1220629) (lf 1220629)) (lf 92487031301390908245950482) (lf 1761367) (lf 16980484285)) (node (node (lf 50029859659795) (lf 14362124374) (lf 50029859659795) (lf 50029859659795)) (lf 1548349) (lf 68725987057741) (lf 3178821))) (node (node (node (lf 10134610055) (lf 9664118800) (lf 10134610055) (lf 10134610055)) (lf 1368227) (lf 15638143177) (lf 130307900137643)) (node (node (lf 113811198697611) (lf 133051511095326) (lf 113811198697611) (lf 113811198697611)) (lf 12684992653) (lf 114912858284177) (lf 991347)) (node (node (lf 47830836387863) (lf 12482797626) (lf 47830836387863) (lf 47830836387863)) (lf 12685058227) (lf 66526963769431) (lf 3211529)) (node (node (lf 102815008776339) (lf 138553095848026) (lf 102815008776339) (lf 102815008776339)) (lf 103916399599773) (lf 9298167940976811344076) (lf 3162451))) (node (node (node (lf 900812294115631238) (lf 10200834072) (lf 900812294115631238) (lf 900812294115631238)) (lf 1876149) (lf 129206509461643) (lf 139104396091597)) (node (node (lf 114908697059465) (lf 14631067738) (lf 114908697059465) (lf 114908697059465)) (lf 62126769446957) (lf 8855446076609772716176) (lf 8120901689)) (node (node (lf 963853893275631750) (lf 119859653066816) (lf 963853893275631750) (lf 963853893275631750)) (lf 35737953558581) (lf 136904298930389) (lf 3408159)) (node (node (lf 103914386186381) (lf 16643981413) (lf 103914386186381) (lf 103914386186381)) (lf 1441187618913386528) (lf 15101264080) (lf 3514795))) (node (node (node (lf 13624500363) (lf 136349643374616) (lf 13624500363) (lf 13624500363)) (lf 12416589993) (lf 15906611405) (lf 132506789224625)) (node (node (lf 5570224147) (lf 1425462) (lf 5570224147) (lf 5570224147)) (lf 132504104607917) (lf 1744981) (lf 1990891)) (node (node (lf 119309428007061) (lf 16241279043) (lf 119309428007061) (lf 119309428007061)) (lf 136902151184537) (lf 1558296054712647706) (lf 3473717)) (node (node (lf 1288047087694561294) (lf 136355683172466) (lf 1288047087694561294) (lf 1288047087694561294)) (lf 1745101) (lf 1892455) (lf 3285391)))) (node (node (node (node (lf 1204363) (lf 3375485) (lf 1204363) (lf 1204363)) (lf 35736342732825) (lf 7047028807) (lf 9150666052579048063144)) (node (node (lf 9961593089371192508422) (lf 11678236702) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 4094009387) (lf 53331750412361) (lf 68727597867093)) (node (node (lf 10182981059645553156114) (lf 14362001462) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 1089970077883973778) (lf 47834326425623) (lf 3187075)) (node (node (lf 50031738707987) (lf 131955757547606) (lf 50031738707987) (lf 50031738707987)) (lf 68723839311931) (lf 123709890977997) (lf 3293509))) (node (node (node (lf 13355901063) (lf 117657408552976) (lf 13355901063) (lf 13355901063)) (lf 368675) (lf 1663051) (lf 1062978719843958954)) (node (node (lf 113811198828687) (lf 1425571) (lf 113811198828687) (lf 113811198828687)) (lf 97318524510375) (lf 132506252353741) (lf 942183)) (node (node (lf 30238650327047) (lf 123157785346106) (lf 30238650327047) (lf 30238650327047)) (lf 12416622741) (lf 53332287234073) (lf 3457297)) (node (node (lf 8043618172539944263826) (lf 128657893703776) (lf 8043618172539944263826) (lf 8043618172539944263826)) (lf 139101174472877) (lf 9298154428528259072156) (lf 3211609))) (node (node (node (lf 1812062219) (lf 102264782405656) (lf 1812062219) (lf 1812062219)) (lf 127005338427527) (lf 1679437) (lf 9298240007368016167116)) (node (node (lf 114910844559501) (lf 15435874339) (lf 114910844559501) (lf 114910844559501)) (lf 62125695639569) (lf 63228026183699) (lf 136905641238745)) (node (node (lf 48932092846103) (lf 128655746220096) (lf 48932092846103) (lf 48932092846103)) (lf 66524279136281) (lf 123709622395033) (lf 3522847)) (node (node (lf 121506572181645) (lf 128658296356966) (lf 121506572181645) (lf 121506572181645)) (lf 12953551032) (lf 133606435250403) (lf 3309923))) (node (node (node (lf 112709673787531) (lf 11678220316) (lf 112709673787531) (lf 112709673787531)) (lf 15637881001) (lf 1695823) (lf 132506722107568)) (node (node (lf 82814444134824463330082835) (lf 13825851470) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 132503030800529) (lf 7852499029) (lf 1925307)) (node (node (lf 972878684850667668) (lf 119860592590926) (lf 972878684850667668) (lf 972878684850667668)) (lf 1116998273120764056) (lf 121510733439131) (lf 3391803)) (node (lf 87421510402190) (lf 1630279) (lf 128108608413863) (lf 3457393)))) (node (node (node (node (lf 1105927) (lf 3506557) (lf 1105927) (lf 1105927)) (lf 53330676293661) (lf 5973286921) (lf 1925227)) (node (node (lf 87420906365063) (lf 113260301500446) (lf 87420906365063) (lf 87420906365063)) (lf 7315234829) (lf 62128917192781) (lf 136905641320661)) (node (node (lf 117108525703317) (lf 1876022) (lf 117108525703317) (lf 117108525703317)) (lf 3557187605) (lf 119311441649815) (lf 3293443)) (node (node (lf 87421711769739) (lf 123159932829786) (lf 87421711769739) (lf 87421711769739)) (lf 68723839311917) (lf 121510733389981) (lf 3342663))) (node (node (node (lf 9740205152083657170950) (lf 126453501706256) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 1384611) (lf 58829979607051) (lf 68726792478765)) (node (node (lf 26939175854093) (lf 12483584058) (lf 26939175854093) (lf 26939175854093)) (lf 792729753094504590) (lf 123709085524113) (lf 843831)) (node (node (lf 87421443301523) (lf 128655343566906) (lf 87421443301523) (lf 87421443301523)) (lf 16443154581) (lf 136903762043093) (lf 3424537)) (node (node (lf 1286173) (lf 138553498501216) (lf 1286173) (lf 1286173)) (lf 9298023808194401697964) (lf 1585320401323098144) (lf 3490139))) (node (node (node (lf 10403029131) (lf 119856968712216) (lf 10403029131) (lf 10403029131)) (lf 1384489) (lf 7315628109) (lf 9298240007367613317292)) (node (node (lf 7674638247921714299016) (lf 16107044899) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 132503030849709) (lf 118211795902611) (lf 136905574121656)) (node (node (lf 84122774184073) (lf 138551351017536) (lf 84122774184073) (lf 84122774184073)) (lf 66524816023593) (lf 8265118743802991411352) (lf 3260709)) (node (node (lf 990878240020267148) (lf 138553901154406) (lf 990878240020267148) (lf 990878240020267148)) (lf 614467) (lf 827491) (lf 3342697))) (node (node (node (lf 112710479126669) (lf 113260167282716) (lf 112710479126669) (lf 112710479126669)) (lf 58827831861259) (lf 1504246261309030414) (lf 7852679251)) (node (node (lf 14161191059) (lf 1425509) (lf 14161191059) (lf 14161191059)) (lf 8855301943827497320592) (lf 16443416787) (lf 1711436585663037532)) (node (node (lf 17044376608787) (lf 126457662455886) (lf 17044376608787) (lf 17044376608787)) (lf 33539064422427) (lf 53332555817045) (lf 3350935)) (node (lf 87421510402190) (lf 118211393167559) (lf 127558852591782) (lf 3178869)))) (node (node (node (node (lf 4765048839) (lf 85771570872336) (lf 4765048839) (lf 4765048839)) (lf 53330676293649) (lf 13490512009) (lf 1630361895557480490)) (node (node (lf 113810124972175) (lf 15369224222) (lf 113810124972175) (lf 113810124972175)) (lf 15906218155) (lf 132505178595533) (lf 136905641074869)) (node (node (lf 1237015) (lf 16241279030) (lf 1237015) (lf 1237015)) (lf 4094074901) (lf 118761685926038) (lf 3514795)) (node (node (lf 120407060603027) (lf 128657491050586) (lf 120407060603027) (lf 120407060603027)) (lf 106115557187757) (lf 123709890863261) (lf 3408207))) (node (node (node (lf 92919001391241) (lf 136349106503696) (lf 92919001391241) (lf 92919001391241)) (lf 1482921) (lf 113813212455051) (lf 110016824881924623227781164)) (node (node (lf 79724190736521) (lf 13825761358) (lf 79724190736521) (lf 79724190736521)) (lf 96768768655502) (lf 8265082710607389065360) (lf 8121131113)) (node (node (lf 118207768879239) (lf 138550948364346) (lf 118207768879239) (lf 118207768879239)) (lf 3825655831) (lf 123709622509721) (lf 3391773)) (node (node (lf 85837127663781805736280076) (lf 16107044965) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 1581121) (lf 123709890961617) (lf 3375457))) (node (node (node (lf 11476787339) (lf 126454038577176) (lf 11476787339) (lf 11476787339)) (lf 11879653543) (lf 13758980237) (lf 1657386792527724592)) (node (node (lf 1204243) (lf 16643981347) (lf 1204243) (lf 1204243)) (lf 106114751783057) (lf 133605092909203) (lf 2072819)) (node (node (lf 119307280507017) (lf 15033172035) (lf 119307280507017) (lf 119307280507017)) (lf 136902151184565) (lf 51133398278171) (lf 3309867)) (node (node (lf 990895282651824268) (lf 138554169589866) (lf 990895282651824268) (lf 990895282651824268)) (lf 11953940565911115726914) (lf 1876195) (lf 3506539))) (node (node (node (lf 1171471) (lf 15369207836) (lf 1171471) (lf 1171471)) (lf 129204361732267) (lf 113813078204559) (lf 16443662563)) (node (node (lf 12013756563) (lf 16107552880) (lf 12013756563) (lf 12013756563)) (lf 32439284441139) (lf 14564368533) (lf 14020088509751603462204)) (node (node (lf 50029725442067) (lf 136353267253326) (lf 50029725442067) (lf 50029725442067)) (lf 1414162721943142426) (lf 68725718605909) (lf 3473729)) (node (lf 53328528793629) (lf 127008023109831) (lf 108807751456828358694338600) (lf 3162487))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x23aa4f6c4db0a35 0x11ca4f7c82505a2 0x10841f649f18922 0x27d61f7851a93e7) (w 0x1de44fbc81b0e89 0x1de24fdc1e313f3 0x27e41e349fd9036 0x28060c681e293ff)) (q (w 0x1e023c1c7210f05 0x280e3a683c90e3e 0x17ca502c18d125d 0x150c1f64a078b9e) (w 0x282e10585ba9413 0x1db2506c9f70f7d 0x126c410476d9036 0x99430a4a0f914a))) (q (q (w 0x284e01384869423 0x121c50ac45913e5 0x286640d87e8942f 0x129e25084a707d9) (w 0x1d3a50dc43f07d9 0x200c3f14a1d8e42 0x18f61ef863d0f16 0x16ea3f1c2830581)) (q (w 0x148250fc49b0436 0x6340f24a21827e 0x23c2512c20b1447 0x28a64818a278d56) (w 0x28ae35586b91241 0x28ac4c986ad121d 0x285e50b8488945b 0x28be35486ad1231)))) (q (q (q (w 0x28bc49086b713a9 0x82c10388329463 0x16ec36586609467 0x1de43df87e90792) (w 0x1d8640587608d97 0x28d611a83070ea2 0x1a9251bc38f0785 0xe4437c4a398662)) (q (w 0x118c3354a3b8d22 0x10842904a3d8cde 0x4940f34a3f8832 0xc941864a41840a) (w 0x29163b687789487 0x82c1c783c506f2 0x29262798a14948f 0x292e1e389f903cd))) (q (q (w 0x1f02526c54f0b8d 0x171a527c8111026 0x4f40fa4a518952 0x295609e81f094a7) (w 0x243a52bc88f11e2 0x25b252cc1f1027a 0x7c40f9813d015e 0x297605781f294b7)) (q (w 0x5b252fc8c30029 0x52530c53f027a 0x239c4598a638146 0x2394531890494cb) (w 0x299e391880e94c7 0x1e04534c7c70f89 0x1e82536c5b914d7 0x12d42e347a18fe2))))) (q (q (q (q (w 0x1e8e3e387a294df 0x1dea538ca0d0b71 0x52539c8111026 0x1ec253ac19f0346) (w 0x29e63df8a779036 0x1dc253dc3b103bd 0x204c3b74a7d8e3e 0x1eda53fc7470edf)) (q (w 0x29d44964a7d94fa 0x231c00a4a75916e 0x6940ce81a1118f 0x29dc40741a594ea) (w 0x2a06472801494eb 0x5245dc8bb0029 0x22dc00a48cb9196 0x2a0e0ca8197116f))) (q (q (w 0xf3c1e982a10779 0x2a1e25183ec950b 0x170c2e3859d0b32 0x2a2e1ff84809513) (w 0xfb2543c58f150d 0xf42546c59d0b32 0x14e45044a8f854a 0x25c405788f49413)) (q (w 0x6c400781ae9523 0x6c624e83ec835f 0xfb4466c8cd0029 0x1da640d87689527) (w 0x24323a2ca190e89 0x242254ac97f0d5a 0x226254bc9450d72 0x5254cc8910d72)))) (q (q (q (w 0x9f415e48b39166 0x2a7616983d09537 0xd344c94a9f875e 0x248a550c945121e) (w 0x149c4904aa38d72 0x2042293c913121e 0x1c7c3a64aa59026 0x1d362a286d88e3f)) (q (w 0x244c4a4834d1369 0x261435589b4954f 0xe7416c82489553 0x24ac4c488c311e2) (w 0x2940f94aab8542 0x24141698248955b 0xaf2557c9cd11ca 0xb644824ab1815e))) (q (q (w 0x230c1244aaf955e 0x1e1c1ef48c39312 0x273447282489567 0x14fc2a88a2c91cb) (w 0x224435688a8956b 0x8d438d875a956f 0x1d6e05181f28e37 0x69c55cc13703e1)) (q (w 0x2af653583c69577 0x7da55fc0a303ed 0x1ab44aa4ac1815e 0x1ab44da4ac39212) (w 0xb841e64ac59226 0x299e533879c958f 0x1e72564c1a903e1 0x2b363df8acb9036)))))) (q (q (q (q (q (w 0x12d45464acf88ee 0x2b4e40987b295a3 0x227c4558ad11149 0x275c30089e495ab) (w 0x2b66266856695af 0x2b6e48282e113c9 0x245c4918ad11239 0x2b7634a86d495a3)) (q (w 0x11dc56fc7a10e95 0x263c300898a95c3 0x2b961a286d895c7 0x472573c2e707a1) (w 0x3c4199850303a2 0xe3c1c6888a95d3 0x221c1c6893a95d7 0x2bbe50181e695db))) (q (q (w 0x472578c8af0029 0x2bce0798503038a 0x147a45fc8bf0029 0x264257ac53909ae) (w 0x220257bc6b50d5e 0x2be649a88a102f6 0x2bee2f085e50dad 0x2bf621084270cdd)) (q (w 0x12242108459098d 0x1c743f74aff890e 0x26dc2c189969603 0x118c32b4b0390fa) (w 0xf9c2634b058bc6 0x206c3ec4b0787c6 0x2c2620184869037 0xdbe1b9823f06dd)))) (q (q (q (w 0xdce11e824306e1 0x19aa585c4590895 0x118c32a4b0d8c62 0x904137866f0cd6) (w 0x8f4121836c961f 0x2c4e13382f29623 0x7c258aca730789 0x9bc2164b17832a)) (q (w 0x2c6619683bc885b 0x2c6e0a181410029 0x2c76245866d131d 0xf1258fc5e30ca9) (w 0x29141bd4b218ef2 0x1c32592c3c51647 0x1c3a88b279016 0xb0c3364b29846a))) (q (q (w 0x2cb621480469657 0x1c36387870d000d 0x1872387c4190815 0x2a943f547d98fb2) (w 0x1f6639187d8965f 0x1212598c02f090d 0xa2a387c4890e1e 0xd344334b338532)) (q (w 0x29141be4b358696 0xbb41de83cc966f 0x241a59cc23d047e 0x12941f64b3b8696) (w 0x1c863908772967b 0x174a3b9c39310f5 0x203a2e9c22d0bbe 0x2ac0fa4b3f8eda))))) (q (q (q (q (w 0x2d0e22184889683 0x1dfa3ceca190f39 0x1f7238ec7ef0e3a 0xa8415e47ef8fe2) (w 0x97c15e4a198536 0x1f6e40987da968b 0x1e9a332c6650ca5 0x2d1e3c387a79016)) (q (w 0x2a1a3ccc80b0f31 0x12a42e04a878b1a 0x2ac0578af09693 0x2d3621480dc9697) (w 0x1bf25a7c9ef11fd 0xd3c4aa4b518c66 0x2ac01681f6869f 0xfdc29a83ec96a7))) (q (q (w 0x10225aac5230a3e 0x148c28f8b578836 0x14ec1fb852096b3 0x2d76319865e96b7) (w 0xfb25afc3ff0911 0x163c1f64b6187ee 0x2d961c9887496c7 0x147c5b3c4fb07d9)) (q (w 0x12125b4c461147e 0xfdc2404b6b815e 0x2dbe0d481f696db 0xfb2524ca490a41) (w 0x14ec1f64b7189fa 0x10042914b738a6a 0x2dde2a683ec96eb 0xfb2595c6311655)))) (q (q (q (w 0xcc43514b7989ea 0x2d8a5bdc6d50dba 0x8f417b4b638b1a 0x1a2436a42f785f2) (w 0x18425bec5fb05f3 0x2dfe36a86d904de 0xb025c0c26b0db9 0x128c0d84b83850a)) (q (w 0x2a3e1548a8e8363 0x525c2c0af0911 0xcb41e848499092 0x203c37e4b8787a6) (w 0x2c9c3c347238e46 0xf3a3c3c3df000e 0x2c9e521830d064e 0x2e2617f83011651))) (q (q (w 0x2e2e03883ad03a9 0x2e3628f84f50b85 0xdc211bc2370029 0x2e3e1e883cf04ce) (w 0x2dea5c8c4b507d9 0x7ca5c9c6d50bca 0xeb40ef4b958122 0x171c23085c2972f)) (q (w 0xf841f385591733 0x2e7607c81f49737 0xa841e74b9f83e6 0x10842e14ba187a6) (w 0x60c43c4ba38b8a 0x177c2e84ba59306 0x90402183ec8ba3 0x2e9e20d84068087))))))) (q (q (q (q (q (q (w 0x16b255ecabd0b6d 0x16ea2d5c5ab07ce 0x1f1c3f945ad8936 0x2ea626d851e8fe7) (w 0x1b62510ca091441 0xaf25d5c6d504de 0x28342db4bad85be 0x204c3a34baf83c6)) (q (w 0xdec53f81e49763 0x17125d9c38f040e 0x10d43c34bb58962 0x10642fb44358862) (w 0x29fc1be4bb78846 0x2eee29e851e9773 0x19525dec3990789 0x1c8c3d8465588ce))) (q (q (w 0x145c28247238aca 0xbb43354bbf8a32 0x11d456685b49783 0x18cc30d4bc38922) (w 0x9420f8048978b 0x19ba5e4c26d178f 0x2ec43d94bcb8c02 0x6342b48a010f67)) (q (w 0x153c2a483ec9763 0x2dde2a38b76979b 0x15a25c8c4af1721 0x19525e7c43302fa) (w 0x2f463378669054a 0x1f763ee87f10f69 0x93400a827d0491 0x1b9c2714bd3849e)))) (q (q (q (w 0x28342dd4bd58dda 0x124c5ecc1e517af 0x5ec0f14bdb8112 0x20740fd884297bb) (w 0x364011804897bf 0xffc2914be181ba 0x2f962bd856897c7 0x16da5a2cb450581)) (q (w 0x2fa62b38be794f2 0x7ca3e2c7f30f89 0x99412847f38336 0x2fae45785f30bf2) (w 0x11ca0f6c09103d9 0x2fbe2dd8bed959a 0x78a5f8c6b711f5 0x2fc44734bd797ae))) (q (q (w 0x2fce248865a97e3 0x844447819710dd 0x1adc4734bf5840a 0x2fe635488fa97ef) (w 0x123c2dd4bfb9206 0x2ffe17583d297fb 0xf3a600c49111fd 0x1ad44784c038762)) (q (w 0x301e102884a980b 0x302634b86a91205 0x240c605c6ad11cd 0x1e463c883de981b) (w 0x78a607ca730df9 0x1e0c5de4a0d941a 0xbc28f4c118f92 0x122c2404c138a36))))) (q (q (q (q (w 0x12140158480982b 0x23c435a88fa982f 0x306e1c9837a9833 0x307632d87c50b69) (w 0x204640988110df9 0x146a60fc79d0cb5 0x102a610cc130812 0x2dfa611c481182e)) (q (w 0x14f42e04c258a7a 0x30a653c85b8984f 0x30ae1f684d51809 0x18242fa82610db9) (w 0x30be35c88e6985b 0x1e2c1ef4c3191e2 0x196c59786f68f17 0x17d401884069867))) (q (q (w 0x17e261bc5f3186b 0x1b52508c5f31422 0x1efc2dc4c398c02 0x301e603888e9877) (w 0x22bc00a8b1b0272 0x30fe01c80d4987b 0x1bea620c2650c21 0x6342b44c438d12)) (q (w 0x1e3e3c783de988b 0x52623c53d1841 0x2c6c0fa8195012e 0x223c4378825032e) (w 0x82c10b821f14ae 0x79a457c507115e 0x1d3e3c2811f0e9e 0x22423a8acd0b71)))) (q (q (q (w 0xf7a58dc4930412 0x2b3c2dd4b47968e 0x1ede3e387b6959f 0xf143d8c9fd0f61) (w 0x141608b850493fb 0x171a608cc110b6d 0x146a624c5c509f6 0x2cfc37d4c4b87fe)) (q (w 0x313e3008668989b 0xf22628c08903c9 0x2b840f24c538696 0x8b42e84ae18112) (w 0x94611382508ba3 0x1a8212ac22704a9 0x179435146a18bca 0x175611685d48d47))) (q (q (w 0xa1a187c22b061d 0x8a414542878452 0xa2611482888517 0xc42129c22704a5) (w 0x8ac18643118456 0x28e62f28a38861b 0x194a352c5e50d49 0x178430746538bc6)) (q (w 0x18462f086108c1f 0x195a30ac5e10c29 0x178c32746578bc6 0x19462f186508c9f) (w 0x290a309c5e10c25 0xefc5a74a438456 0x2d2e0528b4a969f 0x9e2599c2291665)))))) (q (q (q (q (q (w 0xf541fa42798442 0x10e61eb843887eb 0x1a4a2ffc5d90bfd 0x88c18346938bba) (w 0x18fe2ed863e860f 0x1732268c3d909a1 0x4e457a45cd844a 0x19962f1866495eb)) (q (w 0x2c9a5c1c0a31705 0x88c51a4b278456 0x31562cd85c2946b 0x10d25e9c22917a5) (w 0x804500443587ae 0x1c5e38b800698af 0x1a38cc719000d 0x1c4c00347118e22))) (q (q (w 0x1e38a80068e27 0x3ba010c7250041 0x1d4411a40ef8e62 0x1c963a982348e2b) (w 0x8d2398c7550469 0x1d6411a47518eae 0xc8e3b38322846b 0xf7a3a9c78907bd)) (q (w 0x200435d43df8f1a 0x1d5e40286ba8eab 0x1cfa35dc7ff0d75 0x202439b473f9026) (w 0x8640480208e6f 0x1cba077c80901dd 0x1f1c3a0472f8fe2 0x1ce63c287388e83)))) (q (q (q (w 0x1f2a3a1c7850e85 0x202c3c947599016 0x1aee40586ba8ecf 0x1c423c2c80d0f99) (w 0x20343924711901a 0x1d4e40687528e4b 0x1cc2389c8030e25 0x200c3c547319006)) (q (w 0x1e3f380068f13 0xf7a3a8c7e70ea1 0x1ef43d543df8fce 0x1c5e3de87168f17) (w 0x1ca23c6c7bd0f1d 0x1ddc39547298eee 0x1cce3bb87328e57 0x1dd23b2c7770ec9))) (q (q (w 0x1ddc38c47758eee 0x89e11380148e33 0x5211dc23b0029 0x8a400a422d845a) (w 0x8ae11580148453 0x5211cc2390029 0x234400a4777911a 0x1e4e46e80148f1f)) (q (w 0x523d5c8d90029 0x238400a47bd90da 0x1f2e46a80148f8f 0x92200ac8230029) (w 0x44124400d801a 0x4e00982488023 0x9262eb83db0b99 0x19922e6c5df0ba9))))) (q (q (q (q (w 0x8245ed45d588c6 0x23ec47c8c2a8baf 0x1f36569879e8ccb 0x306a3f3c76f06f5) (w 0x287462b47f18306 0x290c36c47ff8fea 0x14d428f80fb17f6 0x1a1c47c83ed1832)) (q (w 0x302437385d10dd6 0x199447c83ed11f6 0x200601584088ccb 0x200e008800d0455) (w 0x3012402c38d0789 0x199447d8b990a7a 0x119c336466597f6 0x13443c587629013))) (q (q (w 0xddc30e480b860e 0xf1c38e865e901b 0x15a430c86fe9027 0x1dbc5698aa506fa) (w 0x208e3d981e48dff 0x7923f3c7e70e8d 0x223623c886d95be 0x1fc468c17503e5)) (q (w 0x112a46cc56911ab 0x121c24088dd80c2 0x14d45bb8a2891c3 0x19bc1528b1e97b7) (w 0xe5c38d4bfb8cd2 0x1bf453a8568980b 0x30261c985830306 0x30244378bdb18a9)))) (q (q (q (w 0x10cc47488ff0c66 0x241437488f311de 0x23e41f686eb0dbe 0x30e2437c6e711fa) (w 0x30ae6068c1b8d2e 0x7cc62bc05503ad 0xeb41e84c59832e 0x21bc5ed8c2a98b7)) (q (w 0x21be47c83ed0cca 0x30ae27a8c4b1861 0x31761c7871d078d 0x170a62fc4d51895) (w 0x19944378bdb1856 0x2f3a332c8f907da 0x2c0432f486f8b06 0x2f6e60783c6979f))) (q (q (w 0x2f12615c0fd09c1 0xccc08d4c618b96 0x7c40eb81db01e2 0x31962cf8bb498c7) (w 0x1be2630c7ef18c1 0x2a2c4774c67965e 0xf1a634c42f0866 0x1c643d64c6b8586)) (q (w 0x4c0068af098db 0x28740f34c6f8022 0x21b6436847498e3 0x2c0d94c738112) (w 0x22424a886c98eb 0x31e60ba856a98ef 0x30345cc853d1861 0x18045e846658cca)))))))) (q (q (q (q (q (q (q (w 0x18c41618bda98f7 0x2f6e30086690cde 0x148a63ec6331811 0x151c60d4c7f880a) (w 0x320e1c383d09903 0x7ec5704c858586 0x21c1f98476990f 0x10d6267843487e7)) (q (w 0x159a644c7830789 0x299c2394c8b94ea 0x299e31984330dee 0x1c8a646c6a71205) (w 0x23c2647c6330866 0x1ecc2b34c918d62 0x3256318866c9927 0x23ea64bc2c30dfa))) (q (q (w 0x322c37d4c998d5e 0x326e1c98c8b8306 0x11e264eca770acd 0x19ec2b34c9f8f42) (w 0xf12650c6fb0fe2 0x239a651c1e313f2 0x1994652c9010d66 0x32a608f8520994f)) (q (w 0x2bc2655c029044d 0x25c0fa4af180c2 0x32be24585c4995b 0x1be264dc5831935) (w 0xe7c1e84cb1954a 0x18cc32d4cb385ce 0x19dc62687f0996b 0x30da626c5830cfa)))) (q (q (q (w 0x132428f4cb78c02 0xd1434486d89973 0x160c0c18ca09977 0xf2438e86609943) (w 0x5f42c18566997b 0x330616183d0997f 0x77c0ed80f30235 0x331601585229987)) (q (w 0x2af2637c8f918dd 0x2d1c2684cc7842e 0x13242198564968f 0x332e00e83f49993) (w 0x147a666ca690b69 0x16941f64ccf827a 0x20040fa45a38b46 0x1f92400c13d0a42))) (q (q (w 0x8741e247e58e36 0x334e31986f699a3 0x146a457c8af1095 0x159466ac3ef0992) (w 0x146c07e84e299af 0x180c2f94cd98a42 0x13242b34cdb87f6 0x337e016825099bb)) (q (w 0x22ba670c2f107a1 0xfec2f948af843a 0x339607584d099c7 0x339e33684230cd5) (w 0x924268878b0f9d 0x2f942b2861b01d6 0x1bdc4078a771036 0xbc41e488ea99d3))))) (q (q (q (q (w 0x33942b24ceb8586 0x332c2394ce597ca 0x33ac4124ccb88ea 0x122c2d984930cda) (w 0x1ed43c187a11996 0x1e543d48ce50f72 0x33a431a875307be 0xf7e21988ed11ee)) (q (w 0x332a2d9c2f10cdd 0x1ea43ca84d107ba 0x18d607580070e22 0x15a42b2804f003a) (w 0x2b2c53b847308ea 0x162a47bc5b50f7e 0x422c5c7890f76 0xbc41e947bb8752))) (q (q (w 0x11cc028843899cb 0x4fc6034ceb88ee 0xfd2603cc3d0286 0x1c6c3eb40018002) (w 0x33b652785b6987b 0x29ac2db4cef8df6 0x10742fa4cf1878a 0x10142904cf38bf2)) (q (w 0x33de53881e299eb 0x15a267ccb910b89 0x2ba40b94cfb901a 0x170a574c3cf02e2) (w 0x33fe67c8cfd8a6a 0x34061f1841919b1 0x340e1f183fb19b1 0x34161f0860317f5)))) (q (q (q (w 0x472683c11f1971 0x34260b8817301e2 0x11d2685c53b1451 0x324c0f14d0d95be) (w 0x343e38d87fc9927 0x2c32688c3e316f5 0x16541f64b0d8586 0x1a2436b45958b2e)) (q (w 0xf1437d83451a27 0x1f243e08783154a 0x2f6e5ed848b0b72 0x3456398875d04f1) (w 0x2f6a68bc14319e9 0x86c4124bdb8c02 0x7cc603884b0122 0x23c444781f114ae))) (q (q (w 0x33ac3cc8ab294af 0x11d43ce865e8f33 0x16e452786fc8f3b 0x942675c5890726) (w 0x34662fa85f30062 0x346e1fd85410a41 0xf2268ec5250db1 0x182c1f64d1f868a)) (q (w 0x150429b83ec9a43 0x349630385f29a47 0x30da671c60719c5 0x347a693c5f30836) (w 0x152c1f64d1f8f06 0xd9c1e945538aa6 0x34ae2808b7a9a53 0x27ca696c6011872)))))) (q (q (q (q (q (w 0x2dea4f9c4fb08c2 0x31ba697c3e30c16 0xd9c1e74d3184ce 0x34d61b386dc9a67) (w 0x17fa69bc38f0789 0xe3c1e34d398faa 0xf8c2118b7a9a77 0x34fe2fd85f29a7b)) (q (w 0x158c28d83ef13e1 0x2df432d45638992 0x2a943e18b010dee 0x1a6c36a4b7d8f82) (w 0x19ac13386dc9a83 0x329a320c6410c1a 0x31743304d4387c6 0x35165be85b898bb))) (q (q (w 0x1a6c66c4d478c66 0x10d626584349a93 0x15a2265c38f1579 0x5d40f84d4b94f2) (w 0x353e3738ca49a9b 0x300258acb150df5 0x23b447d88f70c02 0x18cc60e4c01915a)) (q (w 0x2fdc6004d518922 0x10cc65286730a0e 0x303447e85250af6 0x30043008c189803) (w 0x30342fd8d5111fe 0x30062bd852511fa 0x1a643e48d1f0dad 0xbbc10e8c6f0b6e)))) (q (q (q (w 0x19bc47582c305d2 0x124c47f88250b66 0x23b447b848b0922 0x30346528673115a) (w 0x15144258bf71833 0x14942bd8507181a 0xe3c4fe4d1f8866 0x192c174867093fb)) (q (w 0x300468f88fc8ce3 0x347e1c78bda9803 0x30c26a8c4211a09 0x23d46a789051802) (w 0x354e36f8ca49803 0x158c2b44c019802 0x1fa45658a770aca 0x10cc24886330cb6))) (q (q (w 0x18045f845638af6 0x23f4606856311fe 0x13a42b24d558bf6 0x16d44078ce914ee) (w 0x299c5be86f70bd2 0x10cc24886330ac6 0x31ba2b1c5070af6 0x2fec33483690c96)) (q (w 0x23dc60c848b1096 0x19cc60688ad11da 0x15ec47e8433194a 0x18c41ef48ad920a) (w 0x19cc297852b19d2 0xf7e2bd8433194a 0x206c1e48b0d0c35 0x23b63e487bf0f06))))) (q (q (q (q (w 0x124c5fd86711049 0x82c47685b90916 0x172c3418ccf111e 0xd9c68c8c6f11d6) (w 0x22b41ef884b06d2 0x141c2bd843311f6 0x23fc36e83450d32 0x355436a86890ac6)) (q (w 0x329433988fd120a 0xf7e6188bf7181a 0xf7a2b1c3871911 0x23d46528c010dbe) (w 0x4940f143df9a9e 0x22b63748ca48ce3 0xf7e1ef88ed91e6 0x32d247bc1a303ad))) (q (q (w 0x19146984b0d8922 0x2fc25fbc6690cde 0x32941ef86650c0e 0x17a447d4c01981a) (w 0x18cc53385f31866 0x19fc2e388fd0832 0x1b5434489050dce 0x3294332854d1802)) (q (w 0x338a47dcc0d07be 0x23ec4794a678b9e 0x122c2e348ad915a 0xf7c332854d115a) (w 0x2fea456cc0d194a 0x1b5436e869917ee 0x22b447f8b910c16 0x15341f08d4311f2)))) (q (q (q (w 0x30341ef8ca50cca 0x30342a685c2915b 0x32941ef86650aea 0xf7e65286df115a) (w 0x3262456c3931941 0xffc2f948fb9516 0x27c60381f497ef 0x223c52b882517ea)) (q (w 0x308a412c2050436 0x2092447c4810836 0x1a7c36c48258a0e 0x1004509852094af) (w 0x2fd604a84889427 0x18242908cdf0bf1 0x23fa600c3ff17ee 0x30362fd8601196a))) (q (q (w 0x2a2c5098af1090d 0x1f1432f4af187fe 0x2bc407e85209833 0x3362578cc4b07fe) (w 0x1212611c3e307ee 0xa41284c8980be 0x328634586fa9933 0x159460384c90a45)) (q (w 0x1204243842f00c2 0xb1c166871a980f 0x337e18a8a348e37 0x3262674c42f0909) (w 0x303436b85f706ca 0xffc63484890916 0x23ac67d8bf1085e 0x1ba447488f3071e))))))) (q (q (q (q (q (q (w 0x29dc48186330dd6 0x1f0c58087bf1036 0x2a9437b86890dfa 0x30c447e86330f82) (w 0x303648283df11de 0x1fee3c687fb0d25 0xa84135869918dd 0xf4c69a86d9079e)) (q (w 0x212c475854506ce 0x30bc4788825115e 0x16dc48183df11de 0x329447a8d4f181a) (w 0x22be65286df11fe 0x31a2475c45b16cd 0x1afc67d8c1d0916 0x206c55286f70dfa))) (q (q (w 0x18cc3df87c114ee 0x1ed46308a10981b 0x2bc46348c070a86 0x16d4412848b1096) (w 0x23e41ff8c0d0b6e 0x1af447f83df11de 0x23cc47e8a2717f2 0x1bac37486e711d2)) (q (w 0x23d465288af120a 0x3002412cca50dbe 0x14946188c4b0d0a 0x22be48183df11de) (w 0x2fc2474ccb90acd 0x343c34948af915e 0xc8427687fa91e7 0x329445788248643)))) (q (q (q (w 0x1bf419086f689db 0x13b660584ec8643 0x1804545845d0cd1 0x348c5f88825893e) (w 0x30c41ef88ef11f2 0x10f424048af89da 0x23fe24f8b3c91fb 0x30e4625868317ed)) (q (w 0x182c5fd4a278c02 0x2fc2578c3ed094a 0x329427688af144e 0x2db2276c3df11de) (w 0x137c28f44a5894a 0x13b62768c30915f 0x240a513c0fb1485 0x99c33744ed89da))) (q (q (w 0x2a2c46e8486967b 0x302c27648dd87fe 0xf841f3855489db 0x2fc603281f296db) (w 0xc9c1864bf98912 0x301e22d8b789803 0x302e32d87c50b75 0x11a606c60117ed)) (q (w 0x100c2444c1d818a 0x24142bd88ec985f 0x138a276c4ed11ea 0x3f462548ed89e6) (w 0x2f8a482c3ff0a42 0x2842618c10101f2 0x1b72630c5f3084e 0x3492634c60906d2))))) (q (q (q (q (w 0x97c12843f987f2 0x13b66a984ec84a3 0x16b4652c7c50cc1 0x2dcc5144cfb8936) (w 0x14f46464a2996ee 0x323627686b111e2 0x1994685c54d1a15 0x17042768c8d1202)) (q (w 0x13b46a181b11a1f 0x349647c83df11de 0x350c0d88a290b8d 0x167c47c83df11de) (w 0x23c2514c4ed1a4a 0x349633986b11846 0x28a42d7845b11f5 0x350c0d88c8d0b82))) (q (q (w 0x13b41ef88ef11f2 0x34c653e837c91f7 0x146a47dc8fb1921 0x6c41fb84810ada) (w 0x23e41ef88ef1a86 0x170464884ed194e 0x23e46a181b1191a 0x13b447d83df11de)) (q (w 0x16bc68585c08adb 0xf7c4778d430362 0x19941f08a2911f2 0x1ba4276856d1202) (w 0x146a2b6c56d1202 0x2402332c4db07ee 0x349454648fb991a 0x6c448088fb0b82)))) (q (q (q (w 0x23e41ef88ef1a86 0x15b436f84ed0ada 0x23ec2c88d0e91f7 0x13b46a181b10ada) (w 0xf7e47c83df11de 0xfb2276c69d0db1 0x1534546456d8a02 0x1f7a47cc5c70b8a)) (q (w 0x119c33447a38f46 0x18042f948fb87da 0x323624e8b769453 0x1b72648c6e916f5) (w 0x13f43514ca786ca 0x16b2687c6d71a17 0x159a2d6c49b1832 0x173c5084c198306))) (q (q (w 0xb407e82269a4b 0x7f40f988909a87 0x354e04e88e69a9f 0x28c2265c57b0995) (w 0x7ca6aaca2d07fe 0x6544594d579aa6 0x30462c48c109ab3 0x356e1cc85891579)) (q (w 0x21326aec3591241 0xe341e34d5f827a 0x358e03182289ac3 0x35962bd8a6d1a75) (w 0x248429385311abd 0xb7c15f45278b62 0x1224250844a9abf 0x35a61c986fc9acf)))))) (q (q (q (q (q (w 0x285a6b5c2730579 0x2dd4200852109e6 0x35660cb8d589adb 0x2d726b7cc0f1a75) (w 0xd646784d718e3a 0x62438c4d738a62 0xc7437d4d75830a 0x34ea6bbc395078a)) (q (w 0x1c5a59bc38f166e 0xfb26bcc1870316 0xf126bdc59f0b36 0x22ca6bec38906a2) (w 0x35fe48b80130022 0x94601482b304a1 0xae26c0c4df17c5 0x15f45f44d8385c2))) (q (q (w 0x35fe0068d7e9b0b 0xafa6c3c5cb1a7d 0xb8c15e4d898132 0x6346a585b49b17) (w 0x363633382be9a97 0x12226c7c2d70579 0x13cc2704d91814e 0x2d1412982c09b27)) (q (w 0x365e01882c09b2b 0x2cce15f8b330581 0xafa6ccc30b0d0d 0x9342fa4d9b85c6) (w 0x367e0cc81f29b3b 0x30aa6d0c0af090d 0x29e42b24c2b89e6 0x69c4594da38b6e)))) (q (q (q (w 0x2b3423a4da58356 0x35fe48b8d7e9b4f 0xf4a6d4c4ab0b89 0x36b61758dab86c6) (w 0xea46d7c35d079d 0x36ce1728c5a9b63 0x7626dac2df11cd 0xea41e74db7833a)) (q (w 0x3641348bc69b73 0xea46bf4dbb81aa 0x44c6db4dbd875a 0x76c07981de9b6f) (w 0x9c42158be09b7f 0x9941294dc181ba 0x26c04a88b29b87 0x1b2636486f69b8b))) (q (q (w 0x371e0fa802b0a41 0x35fa6e4c24d0571 0x1ea6e5c39f073a 0x37360eb81d9054e) (w 0x373e1ae83631afd 0x21626e8c17d03c9 0x2a9e1a58aa70a8a 0x121a6e9c21510d5)) (q (w 0x1b526eac4010136 0x350c2904d2b9a56 0x5045b74dd78a36 0x3766476852096df) (w 0x8aa6edc1431195 0x8f41454ddd81f6 0x18c5998d9504a6 0x2c2c2434ddf9b2a))))) (q (q (q (q (w 0x2cca6f0cb851617 0x121a6f1c2c100c6 0x5045644a499492 0x379616482349593) (w 0x35c61688d711a75 0xb026f3c4490ae5 0x36526f4c229044e 0x121c24283ff00ce)) (q (w 0x2fe60528bf89bd7 0x37b60a18141118d 0x244a6f7c21d10ad 0x13cc2904aa7954e) (w 0x7c26f8c40116ea 0x5044244df38282 0xffc2fc4df590aa 0x37e60d681f29bef))) (q (q (w 0x2faa6fdc3fb07d9 0x37642914dfd87fe 0x2d743e285bc9bff 0x1a24633865c8b7b) (w 0x319e36e86d90bf6 0x26ea700cafb1391 0x380e2ef85e117ee 0xffc5af8a4917c5)) (q (w 0x381621f84849493 0x1482703c3ff0bed 0x2d5a704c427083a 0x2d5e291851f0056) (w 0x382e014802b0bf1 0x383626b84fb0a3d 0x383e004800f028d 0x17d2674c48b19d1)))) (q (q (q (w 0x166c0d84e118c02 0x112a70ac5c71c27 0x3cc0f846298c52 0x386647585c49c2f) (w 0x102a70dcc8d11f1 0x4240de4e1d883a 0x1adc4bb410982fe 0x198270fc90d02ff)) (q (w 0xa0c1ef4e21892a 0x302e2488c0a8507 0x274648e86b713a1 0x388e4a686b71211) (w 0x369e2488da70b75 0x252444a82091055 0x225c0bd88769c4b 0x5ec4424e279252))) (q (q (w 0x21f2714c939114a 0x302c497889d02f6 0x16da713ce271c52 0x302c4894e298b12) (w 0x38ae13386d69817 0x38b648886b91305 0x254a717c49108e9 0x1e4a718c83d05be)) (q (w 0x38ce4e28011001a 0x38d616c82d30019 0x24cc008800d116d 0x4ec05481f49c6f) (w 0x38ee0d48ab89c73 0x38f62b487cd08e9 0x3411482270571 0x1746554e3f8022))))))))) (q (q (q (q (q (q (q (q (w 0x38da655c2bd0572 0x1bac1874e378026 0x4c71f4e41870a 0x15bc27a84e29c7f) (w 0x3400887768adf 0x390e44f8013113e 0x3400880131175 0xb5c6554e459296)) (q (w 0x392605488ba9c8f 0x19bc725c463163d 0x2a411d4e4d8cd6 0x28c7244e4f8146) (w 0x394667984069c93 0x17d2729c5cf0bf1 0x98415c4e558b9e 0xfbc2fc4e5784ce))) (q (q (w 0x396e27a84e09cb3 0x25ea01ec03d02d9 0x222a72ec4930936 0x19ba72fc57b0afa) (w 0x9841294e619722 0x398e15e82b90152 0x11ca6f2c78d1bc9 0x10cc23a4e658866)) (q (w 0x39a60ca8df29ccf 0x167c2e2846503bd 0x2d6626f8b589cd7 0x526f9c1a71be5) (w 0x39b6054809d0146 0x39be0a180a903ed 0x15941f78c9f0f69 0xd7c1b2800c993f)))) (q (q (q (w 0x24143698bf69ce3 0x39d62f786d49ce7 0x397c43d8589134d 0x37fe3758dfe9cbf) (w 0x39de2e18b990b5d 0x39e61c280fb1c81 0xb0273dc39d079d 0x9a40b54e7d8706)) (q (w 0x3a061c08e569cff 0x7540ec846900f5 0x2d2e5a58de880f7 0x3a0e1f083e30b5d) (w 0x2e8a581ce5f1605 0xd941e94e859d06 0x3a2631988a29d0f 0x3a2e28f8c130289))) (q (q (w 0x1bbc37585cd0be9 0x12c425b83ec9d1b 0x9c01682be9d1f 0x18bc37385d29d23) (w 0x18be5bb86d88ba7 0x130e26183e10989 0x2242262c3e7097d 0x12442dc4e938d72)) (q (w 0xafc02f828a9d2b 0x99c130823d1cae 0x3a66020816c9d2f 0x3a6e1f18b911a09) (w 0x11dc20b8019006d 0xde24980bd0b76 0x146a05ec6010cd5 0x1acc4484e9d8bd6))))) (q (q (q (q (w 0x1702750c8a71d3f 0x1adc4484ea39722 0x1ad444c4ea59142 0x3aa619686d69d4f) (w 0x1c2a755c3650dad 0x15a2754c69d1d52 0x12e41f64ead8866 0x3ac630088a09d5f)) (q (w 0x3ace2e185011ced 0x138c66c800b0811 0x9bc21386148813 0x15ec44d4eb58da6) (w 0x109c20d8a069d6f 0x3aee30485f49d73 0x101e203800b09c1 0x6d275ec60707d9))) (q (q (w 0x2842424ebf80ca 0x90c1dd4ec18956 0xed438543b98772 0xc46eb43bb8b46) (w 0x108c30a4ec38012 0x170c211856c9d8b 0xaf22b6c5c71732 0x3b1e21186110cce)) (q (w 0x3b261f183e70981 0x3b2e6958b7b0b82 0x6a60d481ad044d 0x3082766c43313bd) (w 0xf32767c51b083a 0xae2768c2d3075e 0x10940234ed380be 0xeb41d48e429dab)))) (q (q (q (w 0x37ae0538dea9daf 0x29ba769ced3057d 0x390a76cc3e1179a 0x3ac276dc2ed05ce) (w 0x3ac64488ab70d6e 0x3b761b2835f1c85 0xafa76fc6e7114d 0x37a2770c26b04ca)) (q (w 0x18347264ee38282 0x19c60fc86709dcb 0x39c400880130f95 0x3b9e1b2835f137a) (w 0x28cc410821f1139 0xbb41738d7e9467 0x2474248890c9dd3 0xb941758d7e9dd7))) (q (q (w 0x171429a81b09ddb 0x3bc65b985c69ddf 0x22ca779c11502e5 0x175277ac1370276) (w 0x145461545d5854a 0x15be080856e9857 0x310232ac5e30ca9 0x28cc7124c418bc2)) (q (w 0x36de1d28db69467 0x32b2401c0131005 0x10846804e258276 0x34be1f28d2e9a03) (w 0x2d1a553c3bf154d 0x17743fd4b4787b2 0x37ae0048dea8ff7 0x356a2b6c5e10ad9)))))) (q (q (q (q (q (w 0x9141dd4d5b842e 0x3b9611e8ee48777 0x37fa611c5411845 0x1b8c6484dff8de2) (w 0x31361c98c4c9923 0x37826b9c21d1ae5 0xa7c3294de1815e 0x1c4c396808e9def)) (q (w 0x26dc0ff888a811f 0x38de4998e368e5b 0x7d2662c0271989 0x65403d4ef9805a) (w 0x1ee00783a90226 0x281e50385cf1869 0x370a61ac00918e9 0x16da63ac0310bde))) (q (q (w 0x124c4204efb94d2 0xa7c1454efd9302 0x189e31380671dff 0x3bfe15c8ed31dfd) (w 0x19aa780c4331811 0x2d42781c5e10bc6 0x3c1e3e08f05954a 0x32aa784c21110e9)) (q (w 0x33cc30a4f0b80c6 0x65c0f94f0d8bea 0x1702788c0a31e1f 0xf8c1f384f50982) (w 0x30f661e85fe9e27 0x25c278ac3350dad 0x7d278bc833092a 0x29c3bb4f19813a)))) (q (q (q (w 0x2b45984f1b815a 0x3c7e76b83ce9e3b 0x44790c0131bd1 0x3c8e16982d91c6a) (w 0x3400880130f8d 0x39442fc4f259392 0x3c9e37385d09ca3 0x10cc2b54f298d0e)) (q (w 0x19a42358bfa9e57 0x3cbe2bd89569e5b 0x122686c4331a19 0x167c5b94f318856) (w 0x44009822c9e67 0x89a79ac5df001a 0x3ce60088f378026 0x2692351c4f70d45))) (q (q (w 0x248279dc8890b06 0xb641e64f3d8d16 0x2b46174f3f86ca 0x3d06377891a985f) (w 0x5dc38c4f438c66 0x3c1c74a4f4582f2 0x3d1e09187189e0f 0x3d263e085891e09)) (q (w 0x2d72621cc430db1 0x3a527a5cb51165e 0x1743bb4f4d96fa 0x108c21086dc9e9f) (w 0x3d3e0138f4e9ea3 0x229c7a9c6e71145 0x342e68586dc9eab 0x3d5e1b286090dae))))) (q (q (q (q (w 0xf4c2e1826915d1 0x3d6e2458f4a9eb3 0x1b5c755835f1e69 0x3d76051884a9d57) (w 0x37d628381431be9 0x217400880131091 0x1f2a7afc85d001a 0x26f40098011001a)) (q (w 0x4c00682289ec3 0x4400688be9ec7 0x21ea7b2c9750026 0x7945118f6782f6) (w 0x3dae56383de9ed3 0x344a68cc6011a31 0x360c6374d138bf6 0x4400682270452))) (q (q (w 0xebc35e8e010026 0x2f026c1cf6b0756 0x3dac30686d70e12 0x10cc4cb47099b06) (w 0x6347b34d8392e2 0x3dae54685c29ecf 0x38fa7b6c4331761 0xd7c63782e11e06)) (q (w 0x304a384c70906ca 0xebc5734b7996f2 0x1adc4e947098e12 0x4cc092885498df) (w 0x4c00688ca9edf 0x84440e4f718022 0xb841ef4f73842a 0x279c35989209eeb)))) (q (q (q (w 0x1a9c356891e9eef 0x6344354f779eee 0x5f44394f798306 0x2134093890e9ef7) (w 0x399c48641279ede 0x3bfc1ef4f6f9236 0x80410288329efb 0x3e0600880149eff)) (q (w 0x1e3a7b8c9ab1ee1 0x26ec0088013001a 0x38ce0098e329f07 0x27b27c2c4ad0cdd) (w 0x19c27c3c4190842 0xa141ef4f8982f6 0x28e627e8a389f17 0xf127c6c02703e1))) (q (q (w 0x9e27c7c34b0406 0x3e461bc837b00a6 0x5127c9c609194d 0x3e56007800906c2) (w 0x7640ea80770b4d 0x1a4c3b287fc9f2f 0x26423b2c319060e 0x1b723fec6b30d72)) (q (w 0x15b62a886d90ada 0x31e21280c7008d 0x3e662f285e10da9 0x3e6e4ef8a37129d) (w 0x3ace2e187031d65 0xbd2607cc0f146d 0x1b9c48f42f584ce 0xb7c1e84f9d9236))))))) (q (q (q (q (q (q (w 0x3e8604e8d8a9f3f 0x15a27d1c2e507a1 0xa9406c4d319a62 0x16143c64fa58556) (w 0xe561ca8c049f4f 0x301671c819714bd 0x1e427d4c2df11e1 0x2ff27d5c5870b0a)) (q (w 0x161c7d34bfd8a5a 0x3eb63e782489f4f 0x16ea7d7c09d1b3d 0x3ec624c865b082a) (w 0x297a364c6c90b69 0x1ac0ea4fb3833a 0x2ae60ca8ab89f6b 0x7ca04dc09b1611))) (q (q (w 0x115c31e4b09813a 0x3ede14282bc8c7b 0xaf27dcc57b0b71 0x1e5c1fa4fbb814e) (w 0x65c5ca4fbd8e32 0x3f062228d429f7f 0x2c5440b86c71df5 0x1b046784efb8df6)) (q (w 0x1c32678cefb0d86 0x180436b41898312 0x3f0e2a886d89df7 0x262a75dc24d1d75) (w 0x2cac1e34fc58d6e 0xa7c7264b2b8dfa 0xb0c51b4fc7817a 0xf143d88c449f93)))) (q (q (q (w 0x3f3625585c69f97 0x243a3aec75d1f21 0x166c7474f918ffa 0x171c7e8c5c31f9f) (w 0x3f566328bcd1fa7 0x21e27e2cfc5121d 0x21547ebc82f1faa 0x3f66101820703fa)) (q (w 0x2f6c3bd8f05131d 0x3c16105857b078a 0x171c4178fcf10f1 0x81c0fe85510b86) (w 0x26247c783c510aa 0xd047ec8a009f9f 0x1de44fb876d06f6 0x262c78289851f9e))) (q (q (w 0x243c4c48a2d0d6e 0x2612782c18d071e 0x82c10381fd1fae 0x1f9c5004fcf9312) (w 0x21547e7833f0676 0x26340c68f050696 0x243c37486e71306 0x1f9e44c8945071e)) (q (w 0x3c161018fcf10a9 0x24ac48787e70ff9 0x296e0ba8a5a8fcf 0x16e4217848b16d5) (w 0x1dc43db8a6917ca 0x260c2bd8a5b06f6 0x3f3e5ed898e94b7 0x38827ebc17503ed))))) (q (q (q (q (w 0x2ae443c4e2185a2 0x297c10c821310aa 0x27405480a3105e 0x3f6e0318a5e9fb3) (w 0x2a943988b510eb9 0x1f04163833b0e42 0x124474a8d650f92 0x23044c38bdb131e)) (q (w 0xd1c1a4857b071e 0x1d7616182bc8e63 0x3e415e8e911fb5 0x19bc15985f69183) (w 0x122c24a8ae3131e 0x11e423a8a2d07de 0x2bc417896d0866 0x179c4c1807f013a))) (q (q (w 0x2d447e749879596 0x18642b44ae38af6 0x15440a34fcf8dfa 0x7d40f985c301f2) (w 0xb041278fcf0aea 0x2614468837d04e6 0x2a944c38a2d15c6 0x1de43bd876d14ee)) (q (w 0x23464c1838f078a 0x1cc44b6833b14b5 0xd2c42a856d130a 0x243c46883451542) (w 0x1ba44c18945071e 0x15b67e286e7131a 0x84c42a8c0510f1 0x7d40f980f90432)))) (q (q (q (w 0x32bc5ae47319fb2 0x15d42bd8b01130a 0xe3c51b8c0f0efe 0x65c1dc48d18c66) (w 0x56c71c833914be 0xd2c633869910aa 0x18cc46883451542 0xb5416d898f1186)) (q (w 0xb0c398882f05c6 0x7d40f980f91182 0x260c4c6856d1fb2 0x1bd448786e90dce) (w 0x1f9c4958945071e 0x2eb22b6c90f0ffa 0xeb446148c184e6 0xdf403f8d6a91a3))) (q (q (w 0xd8c461498783ca 0x36c41e883d3075a 0x2a863df8e9494b7 0x3d2a571cd291459) (w 0xb7c4c7882f0936 0x261a602c2c305c2 0x262a4c3ca1d0e42 0x14944c786891872)) (q (w 0x2d4437d8a2d0d6e 0x261c3e488190b6e 0x634487857b180a 0x49c3ff865c981f) (w 0x1b5c2a885fb10aa 0x28b434c835f18ce 0x263c41788c30c66 0xb8416c82df05a6)))))) (q (q (q (q (q (w 0x12a45e547ff8586 0x2e1c74388d098cf 0x319c4c74caf87a2 0x21bc2c1896d16a2) (w 0x1adc4c58caf10f2 0x1ee440c890f145a 0x303c4c287ff130e 0x1ba44c1818d131a)) (q (w 0xd7c51647ff8dce 0xf3c16c82d31186 0x24ac3ff838707a2 0x261e44c856d0fff) (w 0x36c416c82d31185 0xea44684a5b94b6 0xf441e98e9711a3 0x243c4c387fc981f))) (q (q (w 0x21546d88878930f 0x20bc461820103f6 0x319e16c82df05a6 0x15b444c898715c6) (w 0x21e43738c0e9ad7 0x319c6b5885503f2 0x1ff44c3856d1132 0x23ac5b54987921e)) (q (w 0x17142e38a4d12da 0x30142458495130a 0x260c4c685831e96 0x21e41c986e90dce) (w 0x261c49589891b62 0x20bc170898f0586 0xb6416988c305be 0xd7c36c4c058ada)))) (q (q (q (w 0x2cca6b5c699181f 0x65c0a38fdb805a 0x1ec72781f303ea 0x2dac1c98f5a9fbb) (w 0x3024217843312da 0x18cc7ee88790b06 0x1ba43738983131a 0xb0c4c3892b180a)) (q (w 0xb6416988c305be 0x2dae2b682e1131e 0x36e2602c49b1f71 0x2dac3fe4f5b86be) (w 0x2d4458e4b6b921e 0x29dc3d0880f08ea 0x25b421985690f6a 0x28642c1807f015e))) (q (q (w 0x230c43c8ba50552 0x260c4c68e9711a2 0xe1c49586e90dce 0xf441e98b870ffa) (w 0x261c2b6890f16d6 0x234674785c68adb 0x1c324b6c12f0e19 0x12745e64987811a)) (q (w 0x7cc0518ddc963b 0x26325b5ce3903e2 0x31ac15e4ba58dce 0x1db472780630ef2) (w 0x3fc1bd830d14be 0xbf45b58e3902ea 0x24ac4a2838f0ada 0x2a40a34fb98fce))))) (q (q (q (q (w 0x5d40f881f301f6 0xf143bc876d06f6 0x243c7dc88550696 0x25141c7856d05fa) (w 0x37727dcc7e71256 0x2dac71c81f5032e 0x2154417809d16d7 0x85c10e821f10f2)) (q (w 0x3ee43f389450ada 0x160c5a88ba49fbb 0x6b46c58983131e 0x2dac6ee887900c6) (w 0x1db440781f51c72 0xbf40f9817506f6 0x28b4632862e9307 0x260c42a820f10f2))) (q (q (w 0x3fc1868a430656 0x3f6439881f3105e 0x26247dc8fdd130a 0x24ac4a2838f0ada) (w 0x18be48787fd0fce 0x38400d84110f0d 0x1bec22a804d09e2 0x7940f185b70b72)) (q (w 0x29a440781bf037a 0x1dc43b687410e3e 0xe4c0bd858906f6 0x6342bd8cf6809b) (w 0xb4c19288c28823 0x11561e883cf05b2 0x1e1e44c87ff0c5d 0x1ff23f3c29b0579)))) (q (q (q (w 0x28b23c3c90f0f0e 0x2b8c42a47ff995e 0x319c3ff887903f2 0x1e1e31788990f0e) (w 0xc3407d80ff03e1 0x18bc2b68455064e 0x1b7c4ca44558f0e 0xa8c0ea445588aa)) (q (w 0x10ac212866e8adb 0x1e1e5e685c28c5f 0x370a3ffcd1d0b6d 0x6c42e0492b8052) (w 0x2b8e2be8c189307 0xdea22ac4551f21 0x151c2e14b6b82f6 0x15247474ba599f2))) (q (q (w 0xdea633c5c30b8a 0x34761e28caf8676 0x171438586e10ba9 0x600084388bab) (w 0x303a21cca1d18a1 0x122c6274c0f8d3a 0x2bf423383ec9f23 0x6140c44fb98cda)) (q (w 0x626095896c830b 0x29ba4b6c35f079d 0x2ddc2e34a6f96ee 0x166c2cf81b11fb3) (w 0x171c2cf8b769fbb 0x11544784fdf8b8a 0x197420985fe88ab 0xa4614882950cbe)))))))) (q (q (q (q (q (q (q (w 0x2262209c4bb0b89 0x13ec7dc4fe1824e 0x3f0e1b38fc29f73 0x264e4c886a71325) (w 0xdf27f1c5cf1ca1 0x10cc6224fe59f9e 0x1d4c3d785329fcf 0x1ebe68986f88a67)) (q (w 0x19b4337864b1a41 0x344e2598eae8c97 0x3a466f4d218c96 0x362074c37d06f2) (w 0xa2c15c4eaf80ea 0x1f9431f4fe99da6 0x180c25c866e8c7f 0x1f963d684d08c07))) (q (q (w 0x2a327f5cb770b85 0x1cc44784fed896e 0x84c43c47319132 0x1aac35889e69fdf) (w 0x27ac2bd89a49fe3 0x3fd6355883e9fe7 0xf7a7fbc6ab12a9 0xafc1ef4ff984f6)) (q (w 0x3ff665583de9ff7 0xf7a7ffc2b907bd 0x144450650018582 0x324a506cbe90b6e) (w 0x142e50685090a16 0x1bea506c05903b9 0x1ad448c4be98af6 0xaa415080bc9927)))) (q (q (q (w 0x401635c8912a007 0x2472803c32b0db1 0x11a804c9190c02 0x124441d442b8856) (w 0x2eba72ece5d105a 0x18242fb4baf82fa 0x324e35c8c92a017 0x25ba806c6b91239)) (q (w 0x16dc2dd857b0926 0x9ec16a82bca01f 0x2cd46ae884ca023 0x2cd41a788509abb) (w 0x49c0948844869f 0x447b141298a0e 0x1a741b086d89ec7 0x2ebe2be8baea027))) (q (q (w 0x2fca719c9c51c65 0x3a5280ace950f8a 0x2f92652c491194a 0x15ec41850178866) (w 0x118425f50199082 0x22aa80dcce70cda 0x28746e84eb79d6e 0x142e0c6850aa03b)) (q (w 0x407e4b7818310ed 0x408643886ad1111 0x1b7201bc727006d 0xba475747278c02) (w 0x408e2bd8a809d5f 0x3e027d9c1a11f65 0x6d27c0c00d0026 0x241a812c0090016))))) (q (q (q (q (w 0x1dc0eb5027831a 0x11b46df8ebea053 0x40ae2bd850a9d7f 0x3472816c7350269) (w 0x1d1c4fb876f0ef2 0x3afe75f81da9a3b 0x64e389873b0325 0x87c40f471381d6)) (q (w 0x3fc44c9473b842e 0x3b7e3598ede9327 0x10d62b484350acd 0x3fc61b086990db1) (w 0x40be27d850302d9 0x40c64bc863312f5 0x3a52819c9f303ad 0xd344bf4a6b94d6))) (q (q (w 0x45c0b95035921a 0x26565518994a06f 0x1ef2551cc931f89 0x3f16008800d0026) (w 0x2bdc4c586b113a5 0x22a435488a09317 0x7b60cb81ec95ef 0x4400680130f55)) (q (w 0x277c2bd899ea073 0x262e36f898aa077 0x311281ec6990dad 0x7fc43a503f8f9a) (w 0x410e3238c4ea083 0x15aa822c2a90cd5 0x1bda21bc18b086e 0xa647b1504794ea)))) (q (q (q (w 0x4c35987928533 0x41266bf800d0022 0x1acc825c6af1231 0x4134637891ea09b) (w 0x407680e87b898df 0x413e219817d18ed 0x3c92828c2e71e69 0xd741b18dcf0d5a)) (q (w 0x15f45388dd0a0a7 0x26943568910a0ab 0x7fc104881ea0af 0x1cb639688aaa0b3) (w 0x416e49186ad13d5 0x208280ed01d10dd 0x2f726e9d0591ba6 0x3b7c448505d83fe))) (q (q (w 0x417e356883e9dbf 0x418648386ad1279 0x2d42831c1fb10f9 0xe7c7d15065901e) (w 0x218c10e8950a0cf 0x82c1028850a0d3 0x82c10e8844a0d7 0x247435689e2a0db)) (q (w 0x213435b885ea0df 0x4400688c6a0e3 0xb947af50738026 0x41d61048205103a) (w 0x41de10281ff1085 0x41dc422821110d5 0x40e64e09038a0ef 0x41e6429853112fd)))))) (q (q (q (q (q (w 0x41ee4d2818d1279 0x2072839c99b20e5 0x41e4249883f0a62 0x3e0283cc5b70b72) (w 0x86c40f507d906a 0x3f127b9cf731086 0x3e8a83fcf5f0422 0xbc481c5081875e)) (q (w 0xbac743508385ca 0x82410d8844a10b 0x2084102881ca10f 0x16f44ee5089a10e) (w 0x40c44c0508b93c6 0x215c2bd8868a11b 0x2212847d0190436 0x21fa848c8630422))) (q (q (w 0x41fe83f8f5f0422 0x424e4c090310df9 0x7540ed85030235 0xb941738e5ca12b) (w 0x38067008802a12f 0x41ca84cc2e50795 0x15b284dc3ad0752 0xeb484c456d875a)) (q (w 0x24fc0c689a6a133 0x427e6308520a13b 0x156a850c4610b4d 0x1aa44e950a387ce) (w 0xeb43dd49d38d4e 0x429635789e68f77 0x429e4be84931079 0x427e1ff8e03213d)))) (q (q (q (w 0x2a2a5fac44717e9 0x3b146258d031f82 0x380c5fb8c611422 0x284678685e707fe) (w 0x2752786c5e7213d 0x17ca4e9c9d3214a 0x13dc66c49d58bc2 0x14827e0c3ff1896)) (q (w 0x3479b509f87fe 0xffc50b4f378022 0xbb43028e4ca14b 0x117447050a9847a) (w 0x11761ff8a8b0cda 0x2e9e0178517174d 0x416441a8db11f01 0x1eec1e54f818412))) (q (q (w 0x42ae24d8b5ca0b3 0x42b65ee8a0110f5 0x26827e2c87f1f89 0x2446fc50af96a2) (w 0x193c2318fa49bf3 0x2445f8464f8ca2 0xb9c82283d097e3 0x36421280489f4b)) (q (w 0xeb4573504581a6 0x3cc61388f3095cf 0x3c6a063c023018d 0x7ac7a74f1b815e) (w 0x37d609e8df49e9f 0x420a829c36720a5 0x3e64648508385d6 0x3a6e1f28e9a9923))))) (q (q (q (q (w 0x3d5a03dc24300f5 0xd8c7ac4f57847e 0x41d683a906a9eb3 0x30f269ec3e51a79) (w 0x13cc78945d98bb2 0x18f62ed863c987b 0x18fa789c1fb209d 0x7fc026463f8bb6)) (q (w 0xa461198290809b 0x192a111c2231711 0x914690464b848a 0x348607c8f4e9713) (w 0x34f276cc3e51db1 0x3c0c7dc4d3d8842 0x2e261748b889e9f 0x30425d7c1ff175d))) (q (q (w 0x7fc82a4c11842e 0x413e24984749f73 0x3762262c3e30989 0x3d8a6ecccc50056) (w 0x60c6c25055853e 0x20a410d884e9b0b 0x3fd67fa882ea163 0x3272859c633135d)) (q (w 0x31242ac50b582ea 0x60c44545598b8e 0x42e6100881ea16f 0x2112792c3ad1e49) (w 0x7e44454bdf97be 0x7e444250bb9156 0xe7471950bd914a 0xea47b84e33873e)))) (q (q (q (w 0x43065e685c6a17f 0x42e65ef81f92171 0x15262e1854919f1 0x2d362e38b4d17c1) (w 0x430e44081831339 0x2272317c62f008d 0x374e6e9883320c6 0x3b562e38ed502e5)) (q (w 0x320a831c57b0b6d 0xeb454e4c8385be 0x42f685e8862953b 0x21f285dd0bb10d1) (w 0xfbc65450c583f2 0x431e24d90189953 0x432615e827306f9 0x432e2e982b10909))) (q (q (w 0x2842866ca9d07bd 0x2fdc6fb8f0d04ca 0x28461c98b6a84cb 0x12c47478b731719) (w 0x1e8423b909296d7 0x2e363a3874b154a 0x3c362908b991bf5 0xfb2867c5251971)) (q (w 0x1bb42c6858f1d36 0x43460d083849d37 0x2f7c435820d1041 0xb641e94bdfa172) (w 0x26b435489b4a173 0x3a5453c8eaca1a7 0x3ab286ac1830afa 0x2f7444050d78306))))))) (q (q (q (q (q (q (w 0x393c78750d99142 0x3ede0498fb6a1b7 0xa7615e829d2089 0x4376835906d1129) (w 0x437e724821f1cd9 0x4386492821d109d 0x174c24282a51609 0xa1422380a7057a)) (q (w 0x15ec6768be8960b 0x438e354894c99db 0x3992872cfbf0f55 0x6643de50e78922) (w 0x410444a50e9834e 0x85c105886aa083 0x82c44b5041a082 0x82c45050eb9286))) (q (q (w 0x2cb40b550ed929a 0x82c3bb4b2d82de 0x1c8486450ef9176 0x43c602080d4a193) (w 0x3992194c32903b9 0x1b7c51c50f38f9a 0x6ac3e34a398d0e 0x19c64450f5834e)) (q (w 0x43de0498d8a9913 0x33c287cc28107bd 0x305287dc57b071e 0x1a2c6774c15885e) (w 0x43f647f84808d17 0x43fe032805d0e1d 0x440610f821d1039 0x1cec43a82151055)))) (q (q (q (w 0x441621d8b76a207 0x2c6f884e316e9 0x37660058dd89be3 0x174a883c2130f79) (w 0x18424345d38cae 0x3c8c54d80108caf 0x442634b8c249537 0x12740d884d516a9)) (q (w 0x442e29e8f9896ab 0x1302886c39310ed 0x178c334510f9a7a 0x195433651118bc2) (w 0x24a42c18d68a227 0x318288ac96f10ee 0x8b46fb49d593aa 0x24161ff89051bae))) (q (q (w 0x6c2630d0312229 0x3e46f3511589a6 0x9cc3ec4de7801e 0x31fe08f8c7e8fb3) (w 0xfb2094c1291fc1 0x3f8629e853b1392 0x445e545845b11b9 0x241c88cc4951ae1)) (q (w 0x248c486891b104e 0xcc111511b923a 0x4476109881c8067 0x3c62656c1431959) (w 0x15bc0f8511f827a 0x207a890c13d199e 0x22ba891c20f0432 0x447442148af8282))))) (q (q (q (q (w 0x449609d8b40a23b 0x1472893c2d11e95 0xe645a8451d87fa 0x44ae10c8014a253) (w 0x2c526fdcdfb13d9 0x1b7436a83450d12 0x1b645218686a25b 0x2bea521c69709aa)) (q (w 0x2bee123824106d6 0x24344138e211239 0x44c63008d26a25f 0x24dc49c9129127d) (w 0x97c772512990e6 0x44d630085f52267 0x135462351379a32 0x1b72623c53d1836))) (q (q (w 0x30b4300869f06d6 0x140434351399872 0x35ec2e1513b89ea 0x44fe5b98a88a27b) (w 0x13d42808c4b1849 0x36528a0c53d1f32 0x51c0fa51438502 0x50c6e35145973e)) (q (w 0x451e20c851a9b8f 0x1e4a8a4c2d11051 0x32145ae514b835a 0xf441b98b18a29b) (w 0x27041f6514f87a6 0x454e09d81f4a2a3 0x2e5238ec71d0785 0x50470651558356)))) (q (q (q (w 0x40e2706ce770366 0x12dc1c78b4f1e96 0x8e43e58a81096a 0x22dc11b8de90476) (w 0x122c0a181eb1526 0x45660158a92a2af 0x455c51f852103ea 0x15d4706859b032a)) (q (w 0x1fc4438515788c2 0xd0c5688911120e 0xf243bc87690eda 0x44125833905fa) (w 0x3c7238b450582 0x65c1dc805d00c6 0xee61ef8659077e 0xb0c568c2bd07bd))) (q (q (w 0x4476891911c9c8f 0x65c25d8e470772 0xefc1b7805d00c6 0x17c4800436f9aba) (w 0xdec1dcc2fd2276 0x1db4552912915d6 0x15d41e487790ef6 0x456e37586e70dbe)) (q (w 0x2c8e5758b230785 0x4576427820f10e5 0x2c8a8afc6ad1235 0x391c8ad915d0772) (w 0x308428d8d5d06de 0xfac27a8503023e 0x39dc75981f514a6 0x65c031805d1d06)))))) (q (q (q (q (q (w 0x1bac37386df22ae 0xf3a1b7c5c702ea 0x8dc11d88bb06e2 0xee60fa8a530286) (w 0x348451f91590a41 0x166c0ca81cb0772 0xee623081e11c1a 0x3c65582e11585)) (q (w 0xe4c82d4a3f80c6 0x43cc7564d21a042 0x24b4494893722af 0x28fe51f83dea2b3) (w 0x3d2a1a7c34f1211 0x253c4ab89510726 0x32ac16182df10ea 0x260475689a6a2b7))) (q (q (w 0x456c1ef516193be 0xfbc8ac8a3f0982 0x3a0c73b84f50a36 0xee4007819700c6) (w 0x1b9c36f857506de 0x118424581750dd6 0x1a0428d436f8b8e 0xee621184190daa)) (q (w 0x3c28d85eb1485 0x13d462391090daa 0x35ec1f68eb31c1a 0x11841b78f990772) (w 0xdbe37586df0b8e 0x1f1a51fcde907bd 0x8b489d4e0d8d5a 0x5040a1915b9bba)))) (q (q (q (w 0xdbc36f81f11cee 0x2edc1dc8a30a2c7 0x5040a182271526 0x166c2cf85c703e2) (w 0x269a8b1c36f22c6 0x1adc49a50b7a16e 0x1db45905165920e 0x42bc4cf4b2186fa)) (q (w 0x2b4c8b08567215f 0x1d6c1ef5167954a 0xdbe1b7916322d3 0x1d428b1cc751bad) (w 0xa342ee87a904b2 0x13ac2688d3b1aee 0x14828b5c3c50df6 0x3c02015c02b004e))) (q (q (w 0x250c4ab916d8c66 0x254443a8947129e 0x21ec7568882a2df 0x2b4c1be839310ee) (w 0x3d9c85687470ede 0x21ac8b688a4a2e3 0x45ce44d88971146 0xdec11080ed22d5)) (q (w 0x1dbc575837d22ce 0x1d1c4fb8779154a 0x45cc7b38f6922eb 0x459c2b387729ed3) (w 0x2bac595477395a6 0x27dc3bc8747154a 0x26047b689a69657 0x44ea8bbc8ab13be))))) (q (q (q (q (w 0x37740588b330be2 0x5ca8bcc6eb0dce 0xb0c1a28dc90c5e 0x18be5758d3b078a) (w 0xb8489d85f11da5 0x1de43178ac3164e 0x42b48b889f704e6 0xf7c8bc800f1d16)) (q (w 0x2de428186e70aea 0x47c6108b9907d6 0x2adc25d86eb0a3e 0x13d428d8e83188e) (w 0xdbc2e386df1cee 0x81c0fe881e8c5f 0xd747d28f34a2f3 0x3d6489d8ed50bd6))) (q (q (w 0x4e48bc8ac3164e 0x1bac55b862f17be 0xfac5bc850306de 0x146c28f8c211732) (w 0x311c2e384bb09ea 0x18be36f8e771d06 0x222c85b8c871081 0x12ec3178ad51302)) (q (w 0xfbc2e3848b0cb2 0x1b7c73b84f50a36 0x2eb41ef462f86de 0x45bc630847700fe) (w 0x45d41398aa50f42 0x42b48b887470e96 0x2b568bb91731ece 0x2184429916d10ad)))) (q (q (q (w 0x2eb68b981f9217a 0x311e03f8d5f07bd 0x17c46238b8d03d1 0x2eb409c8b272276) (w 0x40841c981fd22de 0x1bac1f7811f15aa 0x141c2ba86730dbe 0x2b5637391731ece)) (q (w 0x17ac52180fb2275 0x147c28d86eb0daa 0x43cc8b04a4389ea 0x277c4c089a7216e) (w 0x15d431784c115aa 0x122c5cc836f0dce 0x146c1f7851f0b8e 0x3a0c27a8c211486))) (q (q (w 0x18be36f8e771d66 0x24b4439817d22b1 0x146c1f7862f1126 0x171c73b848b09ea) (w 0x1bac37386df0aea 0x1ab44e4436f86de 0x26f2317c9171f32 0x2b564cd89751eda)) (q (w 0x21725c6c6ad13b9 0xf12623c917024a 0x2cd61c7911b166a 0x28c2630c18d0acd) (w 0xee428d86850be6 0x35ea1dcc4230832 0xdbc2e383b90c5e 0xee6044884086df)))))))))) (q (q (q (q (q (q (w 0x18be50087b318c1 0xb5c3fd83131ec9 0x132c1ef852f0a56 0xd143368b150586) (w 0x1b64227846108ce 0x3b3c27a86810b4e 0x25fc8968d1f0c1a 0x250c429838f1ae6)) (q (w 0x15d44b8895912de 0x321e1b786df0ce6 0x21846afc38f1ae5 0x3a0e4d7894f13ba) (w 0x1ee43c18d3b1c45 0x3592759c4330aca 0x253c41c8ed58926 0x3ace75990bd935e))) (q (q (w 0x267648886b71339 0x119c33682c31d66 0x308426484f50b4e 0x4282759cc7b0c16) (w 0x132485a50a1898a 0x4f4667877903e2 0xe3c81a8c87078a 0x25bc4168943043e)) (q (w 0x321e1b7857512e2 0xac0cb8e0d1ab1 0x333c0fa81f109be 0x3f243364e0d827a) (w 0x1c8c3dc86310f06 0x11e2391c38f0aca 0x23665658a7711b2 0x1de44078c97146d)))) (q (q (q (w 0x27d446c4c97871e 0x35743918c970992 0x3a0c56190570866 0x15d46438e0d9c1a) (w 0xdbc36f86e70b56 0x7d46a18b32990f 0x90c1798e4f21b6 0xbcc400836a85e7)) (q (w 0x169c36c84670cda 0x3b3c26f84f50d02 0x321c63d860d0c16 0x2f441b785ab0dd6) (w 0xbce37386df2222 0x2b9c32a8f750cd9 0xdbc2d582f31003 0xf7a179c6e70dbe))) (q (q (w 0x35cc6fa8c879e32 0x25c44a1897f071e 0x3efc3738e0d1f93 0x2b9c17891129c1b) (w 0x1c8e2198722a06b 0xa2c85acfa107bd 0x31ec76784f51712 0xbcc7df90351c1a)) (q (w 0x1b9c2ba911117a2 0x1b7c1b785ab0dd6 0x147c0a0915a85e7 0x169c26284f51f7e) (w 0x16ac6e382f308c2 0x3992179c6df06de 0x10cc5658a7719ae 0x255c10f85b899af))))) (q (q (q (q (w 0x2b6c80d4e0d936e 0x1efc7068ae70caa 0x15d44208efd19ae 0x277c4db86590b56) (w 0x2a02706c9a71302 0x406e7df8dc7115e 0x16ac37382f31c1a 0x5fa179c6df06de)) (q (w 0x44444868a9518f6 0x1ee421c883e82ff 0x2adc0c68c4521f6 0x38362198ac51586) (w 0xd3462889f7192d 0x253c4ee8839031a 0x415c70688a31236 0x2f442ba817f1d66))) (q (q (w 0x383651990a12222 0x22544548d5f1089 0xb5c1ef4d5f913a 0x383286dc64b1d67) (w 0x1b9c36f836f05e6 0x21647bf889c9c1b 0x3e047b84f7fa112 0xbb47bf8db11db6)) (q (w 0x16ac4008e0c9db7 0x1b9c36f836f2142 0x22481f904e9003 0x26044d388410866) (w 0x20044db88ab13be 0xdbc37386df0aea 0x4947b6480185e6 0x33c482b88671242)))) (q (q (q (w 0x357c5618ac5071e 0x3cc406a4d5f9d06 0x3e5c81281b500ba 0x11a41b5832f065a) (w 0x13d434085a70db2 0x31ec3068ecf09be 0x16ac37585751abe 0xdbc179817f1002)) (q (w 0x1b9c36f911117a2 0x325c19f89209abf 0x2b1453b8ac321f6 0x38360c68f6d1d5a) (w 0x43dc17191630571 0xd34590827307be 0x246c4a789dd071e 0x2adc82b818d1c1a))) (q (q (w 0x1c8c839434d8dce 0xd141b08e451ec2 0x13d43408b890db2 0x31ec3068ecf0992) (w 0x2f440bf8d5f069a 0xbcc37385752222 0x5fe1b786df1002 0xd364b8841112dd)) (q (w 0x415c7b68411135d 0x47c5218ab7069a 0x13d4280851f1842 0x122c23084b90b4e) (w 0xbcc373857502fe 0x5fe1b786df1002 0x2b0a1a6d0eb12e1 0x253a391cac50416)))))) (q (q (q (q (q (w 0x251a6afc9af0416 0x1c8c7584e0d8416 0x391617183de8e47 0x13d42d384670cda) (w 0x2f443918c7b1d9e 0x1b7c40086e72222 0x3a0e1b782f302fe 0x265a798c18d22ad)) (q (w 0x2adc6af8f311c1a 0x146c61083ef1486 0x12e42d384f50a02 0xd34741848b08c2) (w 0x1b9c36f857502fe 0x5fe40082f306de 0x200c230913b1525 0x3479a801119ce))) (q (q (w 0x393413790350026 0x33947818b870caa 0x1b9c36f82f11b66 0x169c17188088973) (w 0x16e427a83df0916 0x29dc08f87bf0a3e 0x10cc1058c451762 0x277c4c089a712ae)) (q (w 0x12e40bf89b71156 0x1b9c2ba82f31002 0x5fe36f836f0b56 0xd2c416911f10a5) (w 0x1e0c53483c5180a 0x424c40c881707be 0x25bc4a1890d071e 0x35c2179c97112f6)))) (q (q (q (w 0x25244d888331e2e 0x200e66b8c3a9003 0x246a400c8011cba 0xb4485e4a43971a) (w 0x20044a789d91072 0x251c72e8d709003 0x265c4cf88311342 0x335c3df48019002)) (q (w 0x232c3e584911d2a 0x3efc6e388c70f56 0x20b2179c2f31002 0x20064b88943043e) (w 0x20cc1c78f17224d 0x2e364a489b1135e 0xe3c10f8b511075 0x65c3ad89ee9877))) (q (q (w 0x30ec4a888bb16ba 0x251a4f7c7e9101e 0x27ba61dc831043e 0x20e24f7cdc719ae) (w 0x30ec4f7894f043e 0x27be4008b8d1cba 0xe3c61dccd720c9 0x22ec46587cb0922)) (q (w 0x3efc45f88c70f56 0x22bc1798dc713de 0x5fc2d586e70aea 0x28d2179c36f0dbe) (w 0xb1c18a833f01ca 0xf14500837b04b2 0x1e0c50e87211a76 0x6341c790931032))))) (q (q (q (w 0x25cc4bd896f1286 0x29d45a849ef912e 0x360c44e838f188a 0x25244d88997135e) (w 0x1e0c69b895099cb 0x3db462287b9067e 0x200c24888a5123a 0x2df482b4ce78866)) (q (w 0x124474a8e838c66 0x459a673cce71342 0x33dc3e0811f1972 0x6341c784911d2a) (w 0x228c4cf894f13b2 0x1b7c33989ef19ce 0x30ea65cc6e719ca 0xe3c10588a50922))) (w 0x1877 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,54837267154132689459542323985201561671),(3,14794586003383372562438),(6,1026919682631073927),(8,1026919682631073931),(9,1026919682631073939),(10,657604719695413264),(16,127242025229758921382625287),(21,118761685377159),(25,136123914096138966376498872388426949271558),(27,4371425231985412696714233838344356115507191822),(30,7969898747490334834823),(33,954875282531164297),(38,2535548817783202240660741470543901),(61,7121258451406152687760),(71,193138594659002634868287946758),(77,1040445877024596103),(94,1121528814205984944),(99,114910240563337),(116,52174511276858908223245567086349860904),(119,127242468005662085500534803),(132,703177750965524787600633831443),(147,117657944973335),(148,963857191876878359),(191,601711705027769379068824895547),(194,117570471193471488694116358),(196,117570471175457090184601610),(201,1338782645162543749576811622776838),(210,707150362641645626),(212,986380138286637190),(215,981886983952629915),(216,1026944424327389391),(246,716158662482206859),(273,2028404386284037923462673126735878),(275,91819019944070),(276,94018043199622),(277,98416089710726),(278,124804368777350),(282,14905419600110310195234),(283,92918531571846),(284,95117554827398),(285,99515601338502),(292,194621209362531),(296,11879637135),(297,126455112851590),(298,126455515504774),(306,74962330121229603585056975),(316,1342130966025822218),(321,15772115115),(323,1053944579064430763),(324,1053937981860438154),(325,1053944578930204810),(328,111234457600773039487164461),(332,1026919682966642856),(334,435807790716392134604403884166),(377,40379783324296373714329620412135088187),(378,8855301948225745174700),(379,1080969475564880016),(380,136904768684149),(387,11289920813158069854226),(390,102266662445202),(391,133052988022930),(392,133053390676114),(400,517249969341432039186687935647780430217282),(401,128150416794022560659816468),(404,66497856869826268782346380),(422,8265069192108837552161),(423,1116998270905221177),(439,73450545571837270575210702),(441,136351858401432),(458,123617277192009961460531234),(476,9297807599670978142223),(477,9335151509361906786461),(495,174),(505,12322888955985366491143),(506,12027736550504451858438),(508,1121523315976560841),(515,65894353330339971014918343),(516,4908912642396202648349303235002568),(520,309514329630138465305336471574),(521,132506252443793),(533,1049431081818857606),(534,65289669010057027776749704),(538,57491443542417847953778846112267059206),(539,12765628834200420605963),(540,15975236169797300600849),(554,14362820694),(558,596757829619378413292138127536),(594,1085485721589465289),(595,1026937277300465809),(604,8966203108842026541201),(609,1080987069898670224),(610,1008923428546789520),(613,309514329630174497402702397472),(616,12470512451469814947858),(630,1139547609419415733),(642,73752592536779443454320793),(645,29319845736439718850330655),(654,7969961829224621981831),(659,9150301215920327696438),(665,2434136767347830231678982132613144),(676,1085492869623152793),(681,1121521666105114777),(684,9150598488137800417432),(689,1950162546862784544),(694,7121240444704224657556),(695,133055739748507),(709,2515266406971510306941989988876316),(714,1026942225773822109),(721,1139536064882999453),(725,1135030266232520860),(726,34156139337730741036646417),(729,1085495067505336465),(734,2535581007247682056356713288040480),(742,16242262243),(744,15705358563),(745,623994324020014191021168885930),(746,9335151503315935133873),(747,3579064710499651502097),(748,297137347494716228791800496162),(767,13282196222757367775272),(769,1085494517279621265),(775,1117024664621465768),(776,1080992019110232232),(777,1117020816129196200),(778,1117024664621220008),(787,130305752514731),(788,1022436975872401546),(791,27808651527885493341773846),(794,30510117960608411251356660745974163549692723544070),(798,307042076882487431396084695084),(799,307042983687456028022492430370),(800,9335174030111171870889),(805,9187564032779745624237),(807,9298240007368015487118),(808,1135039063399415980),(809,1080994218401956012),(810,1135037413930541228),(811,936862535571259531),(818,8966104026902922125513),(824,10551785325185745502233),(837,309521584070576447957808676896),(841,13724918087124272185396),(848,1117027414004367540),(849,1135041812513841332),(850,1135043461982617780),(861,14352107383980324208694),(868,7708187196958688130282974519984208),(869,1020099166546597742856454406176),(895,8458074324795364698291946002014234),(900,139104932995265),(902,14351864145614343323654),(903,8486466158039661658246),(904,14499438098204019736582),(905,1683603422718953213516427619811334),(906,14315123789751604543522),(907,14942159955973048975366),(908,15089733908562725388294),(909,123616834470152191827386402),(910,1661864000654606384),(911,3514655),(912,3547451),(913,74962293196212408201494561),(914,14499591230488700059682),(915,1121528813870317752),(916,3350793),(917,3350797),(918,9298167906338033598497),(919,3481873),(920,7895593808851984695313),(921,3350805),(923,3449113),(924,3547417),(925,702640713217089569),(927,3416349),(928,3514653),(929,3547421),(930,3023135),(934,1121530462063755417),(935,1950141653927059470),(936,14794739135668052885538),(937,14499591248083033849922),(938,14462787848422581518390),(939,15053083658781287170102),(940,3187043),(941,96217939001483),(942,96218677100593),(944,3186995),(946,36272091640008663909163026),(947,3187015),(948,3383607),(950,3383611),(951,3416379),(953,4650048418401077728180221583527994853920563226),(954,3350845),(955,711649014735487006),(961,3547457),(962,3219811),(963,1026944424864219289),(964,14647165200672710262850),(965,3318099),(966,14942313105852063088706),(967,1035908187906162790),(968,15052993570294320398402),(969,1089951383434608754),(972,454634856505781752285016908601761049657410),(974,34156139261164601313984526),(976,3481935),(977,2974031),(979,3187027),(981,1080944184179867760),(983,114857140170669537115316284),(984,2842945),(985,2842911),(987,3514715),(989,8412584596254762442891),(990,702641815480746012),(994,3023201),(995,1116972981198831736),(997,1053922586415644778),(998,2842959),(1004,1860080661596823626),(1005,3416427),(1006,2974043),(1009,1058448728514674830),(1010,15053056621789152174098),(1011,851277098341736590),(1015,3481963),(1016,11585118278274758623261),(1017,120407194837134),(1021,297140974714950986839901093940),(1022,16242098231),(1023,106394659703615545389318176),(1024,8265069192107898028065),(1025,4381532820947998282513641844105248),(1026,11806208973589243494429),(1028,1085489020191482032),(1029,282276323961615250046836957202),(1030,109411771653769707727052827),(1032,1878069771338743868),(1033,34156139261156903793066016),(1037,3383659),(1041,1562766664964194318),(1042,9187564043225576104141),(1060,684627416971264024),(1078,24181431311140196295327758),(1079,104576695564619044209549341),(1094,23879015370781403396653070),(1095,8486479672687237652682),(1110,940939013525403965817992208413),(1111,1094493471136538771),(1113,80273610948662),(1115,837749804301860922),(1117,864771402066083904),(1119,927821796849270862),(1120,869290945081884715),(1121,963869287847886934),(1123,981864992377716826),(1125,1008886590141939808),(1126,125903880405126),(1128,1026944424595849361),(1130,10670530575),(1132,124827457354207100725182534),(1134,70730683825120790760251596),(1136,8634058125577939419334),(1138,1135006073687965820),(1140,104580053358461655569883162),(1141,1026942225639629000),(1142,1089990971155439762),(1145,2434178864865468816020628893401122),(1147,8117553767072192888971),(1148,1139547610225058000),(1149,72846340947973834312122568),(1150,1058460275534569670),(1151,1085492868750647503),(1154,8523368657784717525126),(1173,128108541042831),(1206,136902151209141),(1217,8412728728488490205391),(1219,963141229284086599958348816394),(1221,16980426966),(1225,16644980950),(1226,16913186940),(1230,15436824666),(1256,16108011632),(1257,16644980966),(1258,9150666051479267909830),(1270,1094495120471548102),(1271,23021327195926065716020356245241204277404448022560),(1272,12322934001327489499206),(1273,125359158403281),(1274,118761685925959),(1275,3383583),(1276,2629919),(1277,1445673074652561430),(1278,12802603372845937917984),(1279,1292568831210160160),(1280,10551947470165694996502),(1281,1292568830941724704),(1282,8264979067335235330075),(1283,73450914556265487358607560),(1284,1026940026482163865),(1285,12986944725439260139551),(1286,66497856824778177679360139),(1287,8855148803293056737310),(1288,11585118260681968443421),(1289,972895730972352647),(1290,1026940026280878283),(1291,8412692695292820635790),(1292,103915594293390),(1293,8412670174545636294795),(1294,3547423),(1295,12987016787981636935697),(1296,8412683683694915035271),(1297,10551947470165694996494),(1298,86441775180659589822799886),(1299,102266997989527),(1300,1121528813870399686),(1301,2031703),(1302,2031830),(1303,1884281),(1304,2031846),(1305,1008911880251637793),(1306,282280554095039643588122443794),(1307,11806479192865622130736),(1308,74962366951659658565591218),(1309,14020088512500382261301),(1310,132506722082992),(1311,80273879416966),(1312,10551974489564368805902),(1313,16644915306),(1314,2629947),(1315,309514328670813196232205615135),(1316,8523422700980246069390),(1317,19647258394216945615552526),(1318,123709018415257),(1319,3121505),(1320,132506252411087),(1321,118208171548814),(1322,118208171557017),(1323,1121515068766748853),(1324,716157013415608374),(1325,7896075754493575372886),(1326,113811198828698),(1327,963850593868234838),(1328,8302003194510626160776),(1329,9297875165764312416380),(1330,716152614698401846),(1331,9187573052624927908041),(1332,3514721),(1333,11843318655411913613344),(1334,1445708812874547232),(1335,9187564041576979726537),(1336,1292586425543950368),(1337,3121473),(1338,3121499),(1339,3383643),(1340,2892123),(1341,9335043399328464011404),(1342,2842939),(1343,2580767),(1344,1134987379708313724),(1345,6862904954082770862138),(1346,9298028310144627409052),(1347,8412728729038447321295),(1348,1139536065151566031),(1349,1040449725382910154),(1350,1139536065151606984),(1351,15906381997),(1352,1008893737302753358),(1353,7822338331537795268742),(1354,16644685902),(1355,14362869824),(1356,14362591262),(1357,68915892971990466314748043),(1358,106114617548957),(1359,139101174358189),(1360,15200626076827052007456),(1361,1884374),(1362,3416445),(1363,8265118744344961491001),(1364,136354475982944),(1365,7896075762191498395706),(1366,113810125045899),(1367,1135013221050491004),(1368,932341891634380959),(1369,14315123807345938333762),(1370,15101272217),(1371,16644292638),(1372,87421711753363),(1373,102815008759955),(1374,29319845722916825407553568),(1375,788217356300238987),(1376,932341340804694166),(1377,16644571200),(1378,16644833376),(1379,1085473625686343855),(1380,120410952949907),(1381,3383631),(1382,2892111),(1383,29319698112943135964528654),(1384,11812552846),(1385,3416411),(1386,4746650889686541225288822415417366),(1387,9298280537558256320614),(1388,12765664863547799822362),(1389,1135013220848730224),(1390,1139547611231748312),(1391,2744607),(1392,24181431293125797785845777),(1393,12765583798204147130397),(1394,136905573990457),(1395,132504104575133),(1396,8154433764214355206280),(1397,1134992872366907451),(1398,8929061886975671803965),(1399,19647110820264355939139598),(1400,623997044324487280414646984908),(1401,121508115734677),(1402,118211795427475),(1403,136354878177310),(1404,8486340030308973068315),(1405,136904567160984),(1406,132505715417264),(1407,72543814295617704243101838),(1408,3481969),(1409,1135030266030686301),(1410,76171182131349388753494155),(1411,1080987070167130256),(1412,96217939001489),(1413,70730204160228680669446282),(1414,111225787599529900205940815),(1415,76171219020309195453202601),(1416,136352328261805),(1417,7084382987553988771984),(1418,37783211921949166198521888),(1419,87421711728787),(1420,9298010295746184970396),(1421,3579082724901046706193),(1422,8412728726838752960665),(1423,1135037413930401964),(1424,19647258443769736394440730),(1425,623968930305139101836910133274),(1426,19647258443769736931311642),(1427,106115355795602),(1428,2028404384168011861222355525255174),(1429,47691166112753945995491317746042888224),(1430,55616786497414924738887814),(1431,3121521),(1432,936862532081139847),(1433,8633913992245169733770),(1434,29232842978113062794627968158018265613440628776992),(1435,37781330205425513064038426),(1436,76171218835662161023672476),(1437,837705268711596057),(1438,1085495067505270953),(1439,3121467),(1440,113810125013127),(1441,1058466322848465038),(1442,96218677321870),(1443,282280555275775397087943393298),(1444,1085491220020134095),(1445,7637740263871517638790),(1446,68009751991583457846370444),(1447,1080959577744744497),(1448,14020088508102268911676),(1449,932336942758183047),(1450,73450656270314461604733078),(1451,8486470663288824971407),(1452,73450730012249808406995078),(1453,1013428127551529110),(1454,13577366650333239574576),(1455,1040449725315760270),(1456,8412683688093565944007),(1457,1026944424931451080),(1458,7084252354570109820987),(1459,1026942225639637192),(1460,8412710711340798976150),(1461,8412728725739240865937),(1462,1117015867454570701),(1463,986406526565638286),(1464,1103507267595632840),(1465,1026944424662982860),(1466,968389382498336903),(1467,1121521666642092236),(1468,68916926151810173283926151),(1469,76171514204269013838266580),(1470,874060931337305936670510252112),(1471,75264635363109006095352008),(1472,1121515066820534441),(1473,1058442130840871051),(1474,932356186829086879),(1475,12953493680),(1476,1121528812594897041),(1477,7121222421509420777611),(1478,39881586512054135041752243399245398075),(1479,1116998823077904536),(1480,1085492869623087313),(1481,9298280542513307254996),(1482,87421510361227),(1483,8117436682278578323596),(1484,15101264077),(1485,1117016417008984216),(1486,87421577486478),(1487,10671513742),(1488,12953518253),(1489,15101296841),(1490,1121528813669064924),(1491,119310837670039),(1492,1094495120471548054),(1493,136905573990569),(1494,326709956585053006364697732129486480351261),(1495,3579078226246335963158),(1496,27808651491856696322809878),(1497,309504657042854804172140847118),(1498,123709823754385),(1499,127007620407462),(1500,1292566082363932698),(1501,1121520016703504534),(1502,11806479192865420607517),(1503,73752592532275843088703636),(1504,1085497268139204777),(1505,34155733486843123370377230),(1506,13356005721448725102666),(1507,109412682498185),(1508,109413823348873),(1509,1121528813870252208),(1510,1026944424662892697),(1511,1914091971287842864),(1512,76171219020335037466517712),(1513,69823878608786598065922194),(1514,129206845071506),(1515,29319698112917294823981078),(1516,29319698112917294823981070),(1517,5050916748228279694518374927663136),(1518,10551803340134145040406),(1519,711654513233231905),(1520,62871522110316104501043340),(1521,1040449725517127830),(1522,12765709902292852490266),(1523,1562802403186245664),(1524,14020088509750865256508),(1525,1040455772025503878),(1526,1589814654229102662),(1527,29319698112943136233275424),(1528,111611101716619),(1529,13577312604388730871887),(1530,1058459725174284427),(1531,1044962122311327951),(1532,113812742332555),(1533,9298244509318241714380),(1534,12987052816778052313120),(1535,106115221495953),(1536,103916332540050),(1537,139101174431901),(1538,106390084321065885076029457),(1539,1026942225236975816),(1540,4612172457219889520669),(1541,554631293739219619095316447264),(1542,9187564043226314367183),(1543,1139547609419489461),(1544,4612122915974116999197),(1545,118761685926023),(1546,113812741693515),(1547,114363102478471),(1548,12765561280206010277917),(1549,9187573055923462799573),(1550,7379494858986439647366),(1551,1508768004824694864),(1552,8486475169637500305608),(1553,9187568539678377894089),(1554,616567892894588977933727752392),(1555,1121520017039089872),(1556,1562802403186180128),(1557,119861331779735),(1558,1121523315976634537),(1559,1040445326933483655),(1560,1040449725315375251),(1561,37783212016548400826384464),(1562,981886983818403975),(1563,8560329705974331457736),(1564,1121530463808970968),(1565,21924933333114075420844537960021314706198862716961),(1566,8855450582408893153424),(1567,7674534665130284777607),(1568,1080992019110232231),(1569,114857140314817161924935740),(1570,12765561280205473407007),(1571,125904282181655),(1572,15101239504),(1573,1040450275608510671),(1574,4612203982417885093917),(1575,1121528814205984976),(1576,10551893412126692425745),(1577,11806208971389683367961),(1578,123709555384477),(1579,8117274542246028501131),(1580,990879339733221515),(1581,106114684657821),(1582,309519165813032273038830600224),(1583,8966158070098450620623),(1584,12765561280206010277919),(1585,66498742214450520209424524),(1586,123708816728209),(1587,1026944424863801489),(1588,1121523315305160857),(1589,1441249191900184608),(1590,12507189738243388162054),(1591,1982694),(1592,1950076232918024206),(1593,24181431311140196295327761),(1594,15637995687),(1595,34155069322960886986653713),(1596,1558330689328922698),(1597,623997044324487282064988283088),(1598,37783101309053012942479389),(1599,1040449725516537879),(1600,9187573055923462873301),(1601,106114617319485),(1602,12952510513),(1603,10671538321),(1604,114363102224523),(1605,309520072064724675183499501597),(1606,9187505493132019638479),(1607,309519165923766794971811274812),(1608,1121523865262686420),(1609,1884247),(1610,132505111232621),(1611,1020135437826193663123146629176),(1612,95668787273871),(1613,4612208486017445355549),(1614,1860037229746470938),(1615,60147454136610015368790030),(1616,14020088512500852293692),(1617,19647258430245742634549270),(1618,34155991763780352463994912),(1619,1121523865061171369),(1620,118761684787223),(1621,792729753094414482),(1622,118208171483271),(1623,11584825526706659319834),(1624,1878069771875745852),(1625,132504104689837),(1626,13577366650333239771216),(1627,75264524642109967228846280),(1628,22199232511316138350574300776209039771648792158240),(1629,136903694131257),(1630,34155991687204313848217632),(1631,12765709898993713274909),(1632,12953550897),(1633,66498742345067553988214924),(1634,118211594018951),(1635,29319845722916825407553565),(1636,12766097217358431739983),(1637,827042477460455760500823244872),(1638,1932097572630626384),(1639,972895731106177177),(1640,11806353092076122865689),(1641,14020088509751939129436),(1642,118761684885575),(1643,1022603762376565184480989020239),(1644,8929206035155875692742),(1645,1085494518957662409),(1646,1558361475721682970),(1647,282280554205729115229634494482),(1648,132504104698001),(1649,1121523315976626377),(1650,326709956706777189055988631770224998973499),(1652,113808983597131),(1653,37782916796570231252451357),(1654,37783211944481459865616416),(1655,37783211944482009621430304),(1656,37783396411922745173442592),(1657,127008761258150),(1658,1040450275608019079),(1659,29319845686869884500394006),(1660,1085492869623152852),(1661,34155991763778151360233489),(1662,123709823836373),(1663,1085492869623152855),(1664,1089990971021205705),(1665,8929264583050610270409),(1666,9298244509318174605513),(1667,118761684885527),(1668,65289816507438526236926088),(1669,76171514217785310546690228),(1670,10588913033502559690766),(1671,76171514204269013099806900),(1672,76171514204269013838266569),(1673,1085492868750647441),(1674,262473513392650549699564290058),(1675,1040450275608092807),(1676,9187564043226314031272),(1677,1121523315238314134),(1678,86742825904327642453377050),(1679,5050916748228279694518374927654944),(1680,1135043456008691771),(1681,1121521666105204940),(1682,614091710584585833374241325254),(1683,8560329705974532849870),(1684,136902151110809),(1685,76171514204269013838307544),(1686,623997044361412295409798979800),(1687,9298280542513911234761),(1688,27808651491857247890653210),(1689,136902151209113),(1690,1121523865061171353),(1691,11806479192865622130720),(1692,14905509701243808317480),(1693,11806479192865622065184),(1694,1135044011537080521),(1695,127008761233513),(1696,1139547610493419733),(1697,116009685147786),(1698,5050854819189338533401534304747552),(1699,5050854819189338528897934677377056),(1700,626472924550668016853850972358),(1701,240188176272918691969226989599),(1702,10671538203),(1703,5682236721587380559901),(1704,9298244509318174679241),(1705,87420906364982),(1706,16644694215),(1707,87421510361142),(1708,716158662817660982),(1709,4612122915974116933661),(1710,136349642924089),(1711,8634085138372831223839),(1712,11806208973588706623517),(1713,94018647244934),(1714,309514329630138468605683433504),(1715,579421832554398342737652990090),(1716,14020088505352482938909),(1717,1121529912375124149),(1718,8412683685340961161351),(1719,309517654212968340240143351840),(1720,309519165923712737481087778833),(1721,4464548965583463874585),(1722,123615100291544634567647238),(1723,114859759342597481028821024),(1724,122407096840658888262115334),(1725,1026944424931295389),(1726,11806208973589042167833),(1727,98967590600758),(1728,8966158069548157419667),(1729,8265123242997524987979),(1730,29319808829438023770046493),(1731,127006881423459),(1732,792729752825897095),(1733,1085463728873414798),(1734,8892380097151891718286),(1735,1085463729074946190),(1736,932356186829086859),(1737,981904030141407378),(1738,1035924132972314758),(1739,896312544523829383),(1740,9003105606938620502163),(1741,1085463728604979342),(1742,1044962122311000233),(1743,102815008792718),(1744,936862535235526815),(1745,29319845736440270149992480),(1746,842260551895662646),(1747,34155733468823776722681870),(1748,123709823770769),(1749,106114684625049),(1750,106114214731921),(1751,106115490029721),(1752,106115020071065),(1753,106114483200145),(1754,106114751537206),(1755,990894734506696851),(1756,106115221594269),(1757,7674741834561635860620),(1758,869298643206905910),(1759,990895282651816076),(1760,8597119583838369095820),(1761,128108541042822),(1762,932325396946477110),(1763,118761685508231),(1764,1040428282691272873),(1765,869298644482064438),(1766,66498447057536491931697290),(1767,869296444452053046),(1768,10551947455322220896270),(1769,1008893188419747873),(1770,968388282986668167),(1771,972895730300936330),(1772,8929206034601757237383),(1773,67707778714526292569571424),(1774,98416425255046),(1775,70730646787495461475434630),(1776,70730204160225930347012234),(1777,8633913992245169840270),(1778,153824246902122092289668271055942659096593),(1779,579422437386256546727319494803),(1780,788210208669253766),(1781,968388282986913931),(1782,8043748777478558138458),(1783,8043465016613079097377),(1784,8929206034605582499975),(1785,118210050646163),(1786,968361341193633816),(1787,1040455773166624934),(1788,120407194738827),(1789,601708682971479263127449272524),(1790,8523413693780991524998),(1791,968382784086392978),(1792,6789212565475876470904),(1793,125908511481958),(1794,936862535705018507),(1795,1044962121573064870),(1796,128107534688406),(1797,127008760782983),(1798,8043645160598173655071),(1799,117657945956491),(1800,1121528813870399654),(1801,8412728729037776216221),(1802,8412728729038245978269),(1803,87421241958547),(1804,8412728726838685819080),(1805,9335174022963675209935),(1806,1049465171377447046),(1807,15436726350),(1808,13577312602188029632529),(1809,15436611648),(1810,87421443252359),(1811,326708294806619842374464943902371619274779),(1812,12987070831177165439005),(1813,1121530463204548777),(1814,14631485530),(1815,12322934001327489499150),(1816,8929021365024385925136),(1817,8929093430319905046642),(1818,8412584591307564245127),(1819,837768498281513018),(1820,96217938993287),(1821,120407194804371),(1822,27808651518889292021841934),(1823,8412526042313250930856),(1824,6936818043812565958802),(1825,810742502202261534),(1826,16174686353),(1827,11409670193),(1828,7084337941660231131200),(1829,1135037413930442924),(1830,9298244509318241452204),(1831,815247750492995727),(1832,8523413693231168536710),(1833,1094503917571063974),(1834,1094503917638443174),(1835,101716571013289),(1836,127008760971335),(1837,995415378779332754),(1838,1080977169931051089),(1839,1135026963334570077),(1840,8892375604000980631728),(1841,8486335536606225973407),(1842,12322906976431257542726),(1843,12322906976431257542670),(1844,118208171581587),(1845,1013422628717961364),(1846,788217355763310608),(1847,968370137823658119),(1848,9187505475537685807239),(1849,75264155684704447117074579),(1850,9187577554024525258919),(1851,9298172442927037055132),(1852,6936818043812565958807),(1853,106115422945461),(1854,842269348727054478),(1855,6789199049178161004692),(1856,851283146326794409),(1857,7160230397232774539627226483867728),(1858,1135030815786868892),(1859,136902151110825),(1860,8633787863964255625246),(1861,7969961829221736317074),(1862,127558852501670),(1863,1026944424327389329),(1864,96768768532615),(1865,10603913246),(1866,12987016787981905813536),(1867,1053944579802652841),(1868,7969898747490334834833),(1869,76171219006822039359824091),(1870,8597223194671640666322),(1871,10604142622),(1872,16241639454),(1873,8892357587952868196564),(1874,15436333086),(1875,117658348216350),(1876,9335174027362191507637),(1877,9187577554575019221164),(1878,12765628834750780792858),(1879,8892267487368790024334),(1880,132506788806686),(1881,16174686381),(1882,131957033476281),(1883,9298140884736309698590),(1884,1094503917571219657),(1885,1121523315976298665),(1886,9187528014429429596364),(1887,39216688545572550453213186462703657100),(1888,1013423729169260689),(1889,118761685573767),(1890,1117024664621293736),(1891,70428415436174596618125454),(1892,1080981022584717456),(1893,41875732786451682386022610691887317136),(1894,9298212923638247186507),(1895,8597218685024632193230),(1896,1139516820946280621),(1897,96768768655499),(1898,2535541388330057441329611268161553),(1899,7121294485151041167390),(1900,132506252288153),(1901,4888615369954854141048401092018209),(1902,9187347845151808798750),(1903,15771877406),(1904,128104850071694),(1905,64986219880867479893917830),(1906,9298280541963685331113),(1907,9187532497135450030186),(1908,1085473625149415478),(1909,1080977166776803382),(1910,869293696008462390),(1911,8412728728488557338831),(1912,1026944424528707788),(1913,7969822201690302128264),(1914,716156463526002742),(1915,1080994218401956011),(1916,91819892392071),(1917,1121530463808970936),(1918,9298086833846011830353),(1919,8744810635517526139046),(1920,37782916841612276182507549),(1921,16175112368),(1922,963817603619627039),(1923,309519165923789313519502458912),(1924,7084252339176946802713),(1925,792729752087707787),(1926,69823878811471124239122582),(1927,87421711663243),(1928,96217939026059),(1929,34156102417216046910119953),(1930,1121523863249158325),(1931,8265069165717538734161),(1932,96217938968721),(1933,932341339932188702),(1934,936862533691826311),(1935,7121271967152904314910),(1936,564555066033151200969620537478),(1937,8412584591307564245134),(1938,74960522110598757613805688),(1939,16309338339),(1940,1099011915177935026),(1941,12765628834200420999194),(1942,9298244509318241714317),(1943,9298023757610624966720),(1944,264946977058590268120166260767),(1945,8412728729038313152669),(1946,124806650757288),(1947,1026919682631073959),(1948,8412526040113757872262),(1949,9150566931049000927325),(1950,1116961434917298230),(1951,1121502422705234089),(1952,12550225974),(1953,842241857379213366),(1954,123615100178952994481725446),(1955,1012654900665982928595003260938),(1956,106692315775975040330727453),(1957,37783101309053563100954672),(1958,41376602678799061265625369024492331040),(1959,1085489020795486384),(1960,136903225057464),(1961,133601266843678),(1962,86869069873182),(1963,9298280542513239957673),(1964,1013428676367556761),(1965,136902151151773),(1966,716155913233326104),(1967,810742502202212376),(1968,1053941280395296874),(1969,1026919682631098536),(1970,927840490828922958),(1971,981870484633411611),(1972,1544935115890903698185823448946537525285407379537719984142),(1973,1139536065151566024),(1974,264946977058585753522872246294),(1975,100953939941839588544659470),(1976,1008905284121591904),(1977,702645114417979425),(1978,16174817457),(1979,2031858),(1980,711654509138894875),(1981,6862891406993494630427),(1982,1067481767030948006),(1983,1008893188151312417),(1985,1035926881885814886),(1986,1085495067438088337),(1987,1094495120404390089),(1988,10551803352778528759833),(1989,15771984011),(1990,87421510344839),(1991,11806208974138932191257),(1992,1121528814205984849),(1993,1121523315305357481),(1994,9187311814154826997899),(1996,16711983320),(1997,792357796103220073476047437872),(1998,7651278902),(1999,106115489980561),(2000,1085463728873529489),(2001,106115489964177),(2002,132506721984685),(2003,122408351372412926619615298),(2004,963876435008823382),(2005,123315045737123898500644930),(2006,222109000056931),(2007,842269348257308817),(2008,111234162421339913628229664),(2009,7896048723000072126550),(2010,6936682921528617214091),(2011,1058442681200550027),(2012,3579078221848289452046),(2013,932341891634380939),(2014,2069018727022511956627962493747206),(2015,87421711687819),(2016,74055635715979087561023695),(2017,1121530462734917785),(2018,810742502202245148),(2019,623997044324487282614945054891),(2020,2765597333345739468928693814946857490814976059),(2021,1866207010990629628061817726304287),(2022,123709555335313),(2023,7708172341677700124820318760296474),(2024,8412728726288996737169),(2025,1026944424595398801),(2026,1026944420635943057),(2027,87421241901083),(2028,1121521666642018508),(2029,70729023424464184121835655),(2030,9187505493132288057501),(2031,1121521666642018461),(2032,8302012232500166361208),(2033,73450914551752541345202310),(2034,63145348290970494991996903881989120026),(2035,104576031414278396255363103),(2036,8633913992795529773222),(2037,1121521666642116812),(2038,9335079445721964486801),(2039,7895909072372920229905),(2040,1121529912375025817),(2041,9298276025712023183453),(2042,136353804320784),(2043,136352327458880),(2044,12550774955),(2045,11812520078),(2046,96768433021074),(2047,11812552870),(2048,11409866894),(2049,1121528813870096557),(2050,15033172055),(2051,1121515066820567219),(2052,1121524407836917814),(2053,1121523314097201318),(2054,16107044951),(2055,871575681714698272472981307409),(2056,842269349196734606),(2057,1139547609419391129),(2058,34156139369260889183739936),(2059,104576695564622343550132250),(2060,9298140877039728304144),(2061,623995230013335048455644651644),(2062,309517351944682983435171766286),(2063,8043708243427744768027),(2064,16644276252),(2065,76167713706561583562072155),(2067,837719562094108699),(2068,8117490716677812420753),(2069,37782510941182860168790047),(2070,118477903405421912725274630),(2071,995412625906122888),(2072,8855491110951476633678),(2073,68916778546300497022845068),(2075,7969952807728763314312),(2076,1080962878159519856),(2077,9298212975316300472413),(2078,1121529913448792245),(2080,864778000343506977),(2081,9335174030110903369933),(2082,53198934853679317580349574),(2083,1562817797959811164),(2084,1089996466230231208),(2085,15435980854),(2086,1884275),(2087,12322861933837510909966),(2088,8892353066758370107560),(2089,106115288629401),(2090,1067478468093370536),(2091,16644784218),(2092,68915892990005414580166795),(2093,16913465468),(2094,10551974491763392094230),(2095,136349105971216),(2096,16644522042),(2097,12987070831177367224352),(2099,106115422855313),(2100,8855301930079440609313),(2101,864774697848676383),(2102,711652310518341665),(2103,16644964464),(2104,15436283928),(2105,981883686357368922),(2106,54408192786748712834834463),(2107,711654513232846881),(2108,871584748658467005220858331168),(2109,9150566947541339070491),(2110,810742502202146832),(2111,54408008319310178454085665),(2112,139101174341777),(2113,869293696008462448),(2114,136902151053457),(2115,711652310518079505),(2117,337599989571837871767520620225228551094304),(2118,9298240005716868702286),(2119,76170370100764090078830625),(2120,8855139800492855271457),(2121,940910601039015841510602686524),(2122,56826155056903920744022156),(2123,7600927850414807457873),(2124,869295894763380881),(2125,8043649714780571410522),(2126,9298140900131283918875),(2127,1040450275608486038),(2128,76170591772482038329360528),(2129,9150593986187239162008),(2130,69823878775441777262977166),(2131,8929151952371149709393),(2132,9298244509318174482601),(2133,111225787599529899735777297),(2134,86446239585456102966550550),(2135,940906974040123966614305194044),(2136,6862873421734660751393),(2137,8634085101539662078048),(2138,132502560956561),(2139,9298140883638609731611),(2140,106115221545129),(2141,9297870667662847082529),(2143,67706967192906584519057504),(2144,1026944424058912921),(2145,8486484144393913065499),(2146,8264843959342521901081),(2147,76170370064718250629636177),(2148,130872714015405558066536474),(2149,584378731421040985658298343599),(2150,12953428125),(2151,118207567044691),(2152,6936818042713054355595),(2153,136354878718048),(2154,279806791223248854758038175773),(2155,104576031414278396255363101),(2156,708171221535739103332985470998),(2157,1121528812595183789),(2158,864778000075071521),(2159,58034896418080613427060769),(2160,7084387477404552478753),(2161,126456723087424),(2162,72541415948638605697663088),(2163,100949475383920686996774982),(2164,6899798441129537486876),(2166,8486367051903113371681),(2167,58034269170230913495998497),(2168,7674750842310646415500),(2170,9150427321111833264248),(2172,12550758539),(2173,37783396411922195417620512),(2174,8892357580805170086086),(2175,8486466158036507517062),(2176,684626314707607585),(2177,864776900026572833),(2178,75264044999738604926918859),(2179,47153494035810481221148689),(2180,5050921702712394336472547949453512),(2181,136904567431383),(2182,7600761188634916790331),(2183,623997044361407779714067169424),(2184,16175112400),(2186,68917073739273562312286415),(2187,70730683838633239379574991),(2188,309519165923708233881460408337),(2190,702645114417717281),(2191,968370137823649937),(2192,8929219545954757370009),(2193,702640711069343769),(2194,113810125037703),(2196,7707939643711617683618049972248634),(2197,44131105699797613446176793),(2198,616564265231213465769741877280),(2199,111230030769521959713120310),(2200,75264524642109967430238414),(2201,9298280541963685273767),(2202,76171514199766513923932329),(2203,76171514199766513923932334),(2204,616566985868164852638690050200),(2205,1094498969097773234),(2206,1026944424595751069),(2207,9335079445721561817292),(2208,616566683415326501548989210824),(2209,8486344543253510054022),(2210,963857741633405062),(2211,972895731106586825),(2212,6862837375893064073265),(2213,73148092476746912555384946),(2214,111228296410770418969477181),(2215,76171477090079192420417688),(2216,1080980472493310064),(2217,87421443227783),(2218,102815008694411),(2222,6862891440529069260833),(2223,15704465514),(2224,856730678146176996341057290266),(2226,15436562490),(2228,10671571083),(2229,284378989985798848779419333305396402693291713761640466),(2230,37783101309053013278023709),(2231,5111761502069282085085689812615227),(2233,4868357726708844398926162876129310),(2234,1759493471626429435725727295678462859329094941042547097626),(2236,702640711069343775)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2457315,get4 s2457315 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2457315 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x103c1c885e90bb1 0x1b245a8828d04b6 0x203c5ae8b0d0c3a 0x3cc458087ef0f7e) (w 0x124431987b514ee 0x22544a888b9188a 0x226a2f4c4331876 0x357c45146c99c1a)) (q (w 0xd3436485e91173 0x15d41798ce51972 0xbce1b7817f0dce 0x82c420901b1155) (w 0x255c2488803043e 0x277c4c089a713ca 0x1b9c2ba82f3136e 0x5fc36f836f0b56))) (q (q (w 0x17a60cb916885e7 0x17a44654c3b917e 0x12448728e5c9973 0x200c74189a099cf) (w 0x17a43e54d5f8b72 0x30ec65c8ce71abe 0x383637388af1b8e 0x147c53b84c918c1)) (q (w 0x10442dc811f0f7e 0x3e4c7ad8f649d07 0x1adc356897712fe 0x3a0c72e8db3121a) (w 0x3e064b8889712de 0x187403f88c107bd 0x28743f788331446 0x6343dc87b518ee)))) (q (q (q (w 0x360c44e8633188a 0x23064d88997135e 0x11a47cbc2df01b1 0x288c2d3807f07be) (w 0x1ee428f8a1d09ea 0x22947b68c45023e 0x10cc24584911cba 0x357a80dc5751006)) (q (w 0x15d480d89a10922 0x27642488e829abf 0x23046af88a3133e 0x1b9c2ba8e0d1f02) (w 0x30ea6afc6df0b56 0x2ba2706c8af1b8e 0x3d94741c03f06c6 0x214c4168db11b66))) (q (q (w 0x383444b82050412 0x86c4314e0d92e2 0x3efc0f8883b027a 0x2d427c0c7ab032e) (w 0x203c32f8c85990a 0x231a80dc6330fd2 0x371c80d8cd70bd2 0x4f410d8860a04b)) (q (w 0x65c7df81f11072 0x339c7c090250f96 0x1b9c4578dc71972 0x3c5c64183de9f03) (w 0x29dc407901b16a2 0x360c44e8c451907 0x40964d88997135e 0x420c81ad05307a5))))) (q (q (q (q (w 0x218c41d8db11b66 0x40fe45282050412 0x40fc2488cd72035 0x2ffe8298bfea0cb) (w 0x20c46d88db320e6 0x226c102820910ae 0x3a0c7b05065a0ca 0x218441c8db11b66)) (q (w 0x419445182050412 0x357c7068f81204a 0x1b7c2d586e70aea 0x2a045318f0e9abf) (w 0x383636f88af1b8e 0x36c46d98bff11c9 0x81410488691082 0x12444018e0d1156))) (q (q (w 0x277c4c089a713ca 0x5fc1798d5f136e 0xdbc2d586e70aea 0x371c45b417f8dbe) (w 0x87c40142f39f7e 0x22bc1794bff8926 0x31ec49e42f38dd6 0x24cc35b86ad126a)) (q (w 0x200c2458d5f920e 0x20a417988930416 0x16ac2ba892517fe 0x1b9c49b8929125a) (w 0x1b7c0bf836f125e 0xbb433642f38dd6 0x2b9c6d886551c6e 0x428424988032162)))) (q (q (q (w 0x15d417984b91052 0x24dc494892d0b56 0x5fc1b7892f0dce 0x2492179c6eb0dbe) (w 0x406c5ae8b510782 0x200c66b87e9101e 0x24fc17989390922 0x24bc4968929126e)) (q (w 0x1b7c2ba836f02fe 0x3f3a0bfc6eb0dce 0x1de43bd8a77154a 0xd6480f8b211a6e) (w 0xe3c4bf88531af6 0x250c29e853f0a76 0x25e44c0897512de 0x3ab2179c57512e2))) (q (q (w 0x2b2c53b847511aa 0x29dc756436f8866 0x34ec81087790306 0xb0c561905b0783) (w 0x14ec8888f4f1af6 0x1b7c2ba85bf0a7a 0xfc446c480382fe 0x13445a387a9000e)) (q (w 0x1bec0c8818f09d6 0x29dc5528ead0aca 0xb0c69d87790ef6 0x113c230838f1e9e) (w 0x26a44af88c91292 0x10cc40185a7136e 0x13ec33985750a0e 0x1b7c373817f05e6)))))) (q (q (q (q (q (w 0x265c29e9056800f 0x290a003c17f000e 0x1c37389af0a7a 0xb8c415400782fe) (w 0x34ec44a8c5107be 0x255a0c7cf790586 0x28740c7888b1ac2 0x3de475687b90f06)) (q (w 0xb8c418418f8586 0x3d9c5958c5107be 0x64644d89a7128e 0x31441ef82e31071) (w 0x228c4ef894f1656 0x35ec0c88f79031e 0x16fc29d91111e9e 0x1e0c69d418f8aea))) (q (q (w 0x31147a787b90586 0x25246c1889d08c2 0x169c4db8997135e 0x13ec2ba8007031e) (w 0x1b7c373817f05e6 0x5040a187bc800f 0x5d40c181f10eb6 0x1ee43c18b34831f)) (q (w 0xf045a7818f1d5a 0xfc604e83de8323 0xf04161819101b2 0x15d42d7916f08d2) (w 0x1ea65398d368323 0x18cc1ac838f0dfa 0x45447f0894b10ba 0x15d40c8859f1af6)))) (q (q (q (w 0x14fc29e85bf09f6 0x1ec475641918a76 0x2bac1ac90b7078a 0x255c4f588691af6) (w 0x14f42ba8191139a 0x35a20c8c53b0a7e 0x18cc1ac887b0f52 0x251c4d288571af6)) (q (w 0x1ec64cd89a71342 0x14fc29e85750322 0x42440541918a76 0x1cfc3b9837b0d5a) (w 0x1a3c3bc877b0eda 0x2c5469b81830d22 0x35ec1c783591106 0x267c4a789dd10c2))) (q (q (w 0x14ec0c889bd13be 0x15d4283853d0a7e 0x5fc37586df0ce6 0x2a9c69b41918dce) (w 0xe3c5a888190f06 0x26dc4d789491362 0x5fc17985750322 0x64600386df0dce)) (q (w 0x1fc1398e470781 0x3de41c78f691a62 0x2b521e0c43322de 0x1a3e6bd889f188e) (w 0x3f2a1e0c5750782 0x22ac6bd8aeb06b2 0x27344ab89eb10d2 0x1ec42ba84330782))))) (q (q (q (q (w 0x3e2448d43598aea 0x35ec7b3888322ea 0x228c4ef894f10c2 0x14fc29d8359137a) (w 0x19cc2ba85070a7a 0xd660bf86e70dbe 0xd641e0cce5136d 0x15d417980070322)) (q (w 0x1e0bf86e70dbe 0x35ec429820f10ed 0x25d44a1853f0a76 0x435c810419192e2) (w 0x416c64b8a7720ae 0xd66107888285e7 0x2b0c6ae82f310c2 0x14fc29d91111af6))) (q (q (w 0x1b7c2ba85bf0a7a 0x244a179c17f0dce 0x31ec348c9ad0d6e 0x169c4d58461158a) (w 0x13ec37386df05e6 0xbce0bf80070322 0x29dc4078b5120dd 0x1dce0c783de8e7f)) (q (w 0xe3c3b9873f1d59 0x215c107887a8ee7 0x1ab448b47738ee6 0x1ec62cf8d7b1fc2) (w 0x14fc27d85750ee6 0x222a3b9c53d0a76 0x27344348d7b041e 0x1dce29d853f0ee6)))) (q (q (q (w 0x200e8b7894b1af5 0x26f44308d7b06b1 0x14fc29d88030ee6 0x1dce58483de86b3) (w 0x203c53b8ead02ea 0x26c45c6838f16a2 0x26dc4cb89af1292 0x1b7c2ba82f306b2)) (q (w 0x5fc00381910dce 0x21440fc88948323 0x39145ef42f390ea 0x14ec8888f4f1af6) (w 0x3d3a1acc5bf0a7e 0x169c51984611c8a 0x210a1acc4fb06b2 0x2eb48b9880b8406))) (q (q (w 0x80c42e487ba176 0x200c43d8d7b113e 0xd641e0853f0a76 0x1b7c2ba80070322) (w 0x34c2003c17f0dce 0x64621981830726 0x16fc1accf751e9d 0x1b4c2ad43c182fe)) (q (w 0xbb47b88db91b62 0xf842308bd11e9e 0x16ac2d389ab15ce 0x13ec37386df0782) (w 0x1cfa401c00702fe 0x63c756473f9a42 0x416c39f905707be 0x14ec3d88a951486))))))) (q (q (q (q (q (q (w 0x63e27d85750a7a 0x7c40a081431971 0x320c756817510f7 0x265c4b889af1362) (w 0x200c0c785ab136e 0x5fc37386df0aea 0xf04003418f800e 0x20cc21c87b88783)) (q (w 0x227425c8c45031a 0x265c4b889af1b06 0x1b7c2ba83c10b56 0xf060c780070dce) (w 0x3d9c39f8ead20ad 0x4944914439a2e6 0x269c43488ab1eda 0x1a3c54a8a430872))) (q (q (w 0x15d429e853f0a76 0x26dc46089708d1f 0x1b7c2ba83c10d1e 0x63c003817f0dce) (w 0x35ec1788bde8783 0x14fc29d91111e9e 0x3b6c7a745bf8b7e 0x169c25c8ae708c2)) (q (w 0x13ec36f85bf0b56 0x10e45d688828973 0x14ec3d88a952176 0x13ec2ba853d0a7e) (w 0x10e481289b68873 0x1c0c783c10972 0x5fc37386df0aea 0x214c2a28fc8800f)))) (q (q (q (w 0x132c400821d1f7e 0x14944c0896f1286 0x63e16186df0b62 0x34ec5618c7b1c45) (w 0x15d42db87c90f06 0x169c23083e90a4a 0xf7a1e0c4fb0b62 0x7d40f8819521be)) (q (w 0x8747114439827a 0x37bc4a344b9a0e2 0x253c10e88608b7f 0x156c63d84b88d1f) (w 0xf842d583c10872 0x16c42d3846107d2 0x151443443c189f6 0x18fc1ab835513d6))) (q (q (w 0xf248b083770c3a 0xe243c18a771036 0x2af43e487bf0716 0x238c4ef85250b6e) (w 0x4f458b8a8086af 0x21044348fbf1c4a 0x10cc1ab821f043a 0xf044ef89a712ae)) (q (w 0x19647a782c3031e 0x113c2d586e70aea 0x13ec2d885a708c2 0x63e36f800702fe) (w 0x38940f881951875 0x8747df88531bea 0x205c53485b71002 0x26044a1838f2126))))) (q (q (q (q (w 0x12442de43778b62 0x23ca1e0c4cb12a2 0x235c4df84eb0c6e 0x2d445f486fd04b2) (w 0x13ae1c78d771a6e 0x25445a886331019 0x10cc2b283c109d6 0x29dc3e487831d5a)) (q (w 0x1f0455287bf1036 0xe3c85743c18b6e 0x43ec56144eb928e 0x18fe29283c10d7a) (w 0xf7c41c809d01b1 0x276426582d10586 0x2a94275863f129e 0x18fe29285b70f82))) (q (q (w 0x12442da836f0f7d 0x10e621c90690e7f 0x12443d8cccd102d 0x1f2a400c9a109d6) (w 0x3efc712813d162e 0x87c10e883910c2 0x18fc4008439129e 0xb4462944398a4a)) (q (w 0x269c39f89e48c7f 0x63c1bb843913be 0x149437386730aea 0x169c23484610b56) (w 0x1c0bf84fb0b62 0xd34265418f8dbe 0x16c44c0896f1286 0x253c7f3889486ef)))) (q (q (q (w 0x1e0c53b8d3b128e 0x10e62db87c90f7e 0x10e486e85450e45 0xb0c1bb85b10dce) (w 0xd5a21cc6df0a4a 0x255c45584330416 0xddc21c89df134e 0x19645e88f4f0586)) (q (w 0xfa429286e70aea 0x16c42d38461089e 0x1b7c003817f09f6 0xd344f74357831e) (w 0x43ec44a43779302 0x29dc21983c1188a 0x45aa1e0c5b70f7e 0x31841c7837d01ce))) (q (q (w 0x234c4a7818d1402 0x29dc55283c11146 0x1f043c18a1d0e42 0xf062db87c90f7e) (w 0x229424887b116a1 0x352a21cc38f0416 0x254444a87238922 0xf0445c84330872)) (q (w 0x1c8a1e0c5b11002 0x269c4f288ab0866 0xddc1e0843993be 0x15d4283818f06ae) (w 0x149437386df0ce6 0x63e00385b102fe 0xd5e2d3846106b1 0xdde36f85b109f6)))))) (q (q (q (q (q (w 0x1afc7b2835f12fd 0xb0c2de865d212e 0xe1c1e783d104ce 0x2c0455290930dee) (w 0x40c42db87c30f82 0xf064bc897b1302 0x36cc7ad90851ec9 0x1514429821b105a)) (q (w 0x14942ba83c1152a 0x25c0a08ce68def 0x5d472e81f103e6 0x1c8e53b8ead06de) (w 0x12441c38cc10b79 0x1cfe39189a1215e 0x33b23d8d15f2115 0xf3c36b83870d12))) (q (q (w 0x20048668ee69003 0x124465285fb0f62 0x3b9c2ad47b193b2 0xf4c1e883ad20a6) (w 0x1cfc4cf87b10586 0x16dc3df87c1154a 0x40e239fc5b10a4a 0x36cc6d890831b56)) (q (w 0x3d6c84290388f63 0x39746d987b10ab6 0x42ba3d8c5b10922 0x200639189a1229a) (w 0x20e46d990851ec1 0x15147ad88610436 0x1efc39f88011486 0x1f0455287c31602)))) (q (q (q (w 0x1cfe29287b10b6a 0x1cfc4ef8723134d 0x1bdc3d885b50f7e 0x1494373857506ee) (w 0x16c42d383e10b56 0x5fc27d86df000e 0x16c41ab4377831e 0x5fc27d86df000e)) (q (w 0x15d41e04357831e 0xbac06e43c18a4a 0x36cc6d88f65007e 0x824102882d10a6) (w 0x11842d588970782 0x13ec2d885a708d2 0x26847f388a48783 0x2d44248914c8def))) (q (q (w 0x2c043df8a770dee 0x16dc3e08aa50f86 0x20e237bc5750a4a 0x31441ef807f1f2e) (w 0x228c4cf818d1446 0x16dc3e48a1d0dee 0x2d7237bc5250aea 0x2c04552873f990a)) (q (w 0x16d43d8c7c30f82 0x290a400d03f0922 0x228c10288610a8a 0x14942ba86f71002) (w 0xddc1ab83c10872 0x169c2308469031e 0x15d400385b10b56 0x13ec29286e70dbe))))) (q (q (q (q (w 0x14f4830400782fe 0x29621abc6eb031f 0xdde49e855b0d5a 0x413c1f980830325) (w 0x50c6ee41938926 0x64c4148fbf03e2 0x1b3c2e889350d0e 0x5d4075837718f6)) (q (w 0x13245658a770ad2 0x141c2db8da30f7e 0x22d427d85250aea 0x24bc0f08433124e) (w 0x2f440db893706ae 0x24cc4f986e70dbe 0x65445b40eb8dd6 0x20a40f881ed1c4a))) (q (q (w 0x2494870821f027a 0x3ac39187be8327 0x24bc1f081930b6e 0x15d41ab85ab0b4e) (w 0x24b40bf84fb0a4a 0x1c49486e7126e 0x357a075c6eb0dbe 0x1b9c0bf893313e6)) (q (w 0x64e37580070dbe 0x21cc8948a7510dd 0xaf21abc93f126e 0x1fc3df82c30fb2) (w 0x2f0c74a85bd07be 0x3ccc497820b0922 0x64c49c863306ae 0x15d449280eb1126)))) (q (q (q (w 0x24fc499817f0a4a 0x24dc49684330dbe 0x1bac00389290dce 0x24cc4f9835881d7) (w 0xdbc80d43578dd6 0x24e40c7892f0922 0x24fc496857506ae 0x1b9c37589370dbe)) (q (w 0xf7c7cb882886af 0x11a45e1807f0112 0x24e40c785a7125e 0x3ac1ab88930326) (w 0x24a449b89f30866 0x13ec0038933125a 0x1b7c2ba817f0a4a 0x27ea003c6eb0dce))) (q (q (w 0x169a075cf8f024a 0x30e20bfc3e107c6 0x864419418f8d32 0x3a1a0c9d10110b2) (w 0x1ecc756435785da 0xdde364899686b3 0xf061bd8a451a6d 0xfce2498a7118a1)) (q (w 0x202221cc3451885 0x3384413455b88c2 0x1adc41345ab9b7a 0xbc45c345bd906e) (w 0x16ac35b88371f06 0x248a2d5c35715ce 0x9e2364c9d70d6e 0x9e61bf837b051e)))))))) (q (q (q (q (q (q (q (w 0x171a147d0e312a9 0xfbc6c346f7896e 0x2c04732861b161a 0x203c40a8acb1036) (w 0x10cc5a886330922 0x273c35b891a8e47 0x18cc8238eac8fb3 0x200e7cc8b7e9003)) (q (w 0x20265a88a751d59 0x3a1a40ace891149 0x30fa41cc3651702 0x30a462248c18056) (w 0x7f440548d38416 0x235685989b09017 0x3a1a46bc0a907bd 0x12444d048d985b2))) (q (q (w 0x36cc7c148e392de 0x23ce41b8f5b210a 0x2f124dfc3632171 0x2f9c62249cf8866) (w 0xff451049ef8416 0x1a3e34789ae93f7 0x408452190d51589 0x7f444e4a45a0de)) (q (w 0x2966820894910fa 0x2bdc147820b21a5 0x29ce1718602851f 0x29d6088813902d9) (w 0x2a821a9c3530e29 0x291482b4aa194ee 0x2a9e29d8a8c948b 0x21aa1e1c2c30785)))) (q (q (q (w 0xbcc4058845041e 0x202e0be867085e7 0x219c44488a91242 0x2c5e0be80ea95ab) (w 0x3ab402780870e25 0x2b2c53b84750aca 0x10cc24985b90f7e 0x20fc35688268e27)) (q (w 0x2cae8888c7a9643 0x79259ac24f1b11 0x132464f435986b2 0x2d3e292851f0a42) (w 0x171a5bfc19914a9 0x1fbc4e74b818a7e 0x10cc6d34b8d8f6a 0x2f9e126900a975b))) (q (q (w 0x2ffe202824f0bf1 0x22fa46ac8d5136d 0x3a5261dc1a1033a 0x13ec6104c3f94d2) (w 0xb445774c4389ea 0x208263dc089188f 0x22a2641c86b0426 0x2242642c9b50416)) (q (w 0x75264bc9130416 0x45e46414c9f8342 0x308462184089907 0x1acc4f34409800e) (w 0x1a9c49049e78d5a 0x35ec7998d029887 0x18043248d0a9973 0x1022660c0bd1df6))))) (q (q (q (q (w 0x34bc696840996c6 0x27144c8853d184e 0x3336219861c9323 0x295a653c60d194d) (w 0x343c6534a5786be 0x1c2411f860d06ca 0x49c094889099af 0x38041cf830c824f)) (q (w 0x192a094c3cd064e 0x42dc49f432785ce 0x60c698464ba2c2 0x22041c9893499cb) (w 0xa60148252926b 0x2ddc52b8fa51c7d 0x2f433784631cc2 0x3c0c38486011eae))) (q (q (w 0x29f653e8c1899cf 0x30661b2835f1c7d 0x24ae15c892b0579 0x33b60f18a011ef5) (w 0x2a2a685c08903cd 0xe4c5a84d0f8876 0x1bb44f4893b13b6 0xf42690c6e30de2)) (q (w 0x1bcc68c8e3305c2 0x12fa698c7090b9a 0x339c3378a3d1a02 0x30347d0860105c2) (w 0x346417080bd0c4a 0xcd41e74ce799ae 0xb9c8248eab06be 0x34c46738621017a)))) (q (q (q (w 0x31bc4e28cd70c02 0x3762310c7fd13ce 0x11643144ce7804e 0x9c01684870bf2) (w 0x31bc3fe83ff1be2 0x375c6fb46298012 0x10ec2218d230b9a 0x18a4698c3ff138a)) (q (w 0x31bc3fe89e70012 0x20f40928c468c53 0x2fac6d080a11d42 0x8741a589e10b9a) (w 0x2194412843d00fe 0x348c4d990a5142a 0x271429e85370a8a 0x31bc3fe83ff13ce))) (q (q (w 0x2b9465e4a158c52 0x2fac03080670eba 0x27842e68bf70bf6 0x122c4f38fc11872) (w 0x18a4482844711c2 0xffc50a8cd907ce 0x221a3aecc6f0ffa 0x1943ae81fd03ae)) (q (w 0x301c314890500b6 0x13e44f38c23138a 0x285462583ff19b2 0x229a3aec7fd18de) (w 0x2fac032875d0eb6 0x241422385cd07fe 0x1ff46378629142a 0x31bc50a8905088a)))))) (q (q (q (q (q (w 0x34c23aec6290ffa 0xacc1e94a15888a 0x17345f58df71ce6 0x14dc69190a5087a) (w 0xffc4e28793120a 0x3aec52b8a9a95cb 0x173469183ed17d6 0x2b94223843f00c2)) (q (w 0x1d744a98a151846 0xffc4f389c50c52 0x2402314cc6f0ffa 0x31bc31483ff1b22) (w 0xac482475d8ffa 0x229c0578900942b 0x287c3e48a1d1482 0x219425089e1107a))) (q (q (w 0x151469189b321fa 0x2714292853d0a6e 0x1fc54583ff13ce 0x1ff4637862916be) (w 0x287c3ae8a14943f 0x31bc3fe862916be 0x1d7619a90488c53 0x122c24885c71365)) (q (w 0xf3c169875c943f 0x1b646378f931a52 0x279c3fe854506ce 0x27a23aec9c507be) (w 0x15f42c489a30dc6 0x308e1cc86fa95cb 0x1c540bc8177130d 0xcfc1a381e303ce)))) (q (q (q (w 0xd0419f8b2482ef 0x5ec68e8bdd02f3 0x261e49d888715da 0x2bb65de86e513d1) (w 0x1bbc4d1886f13b5 0x29dc37289e90de2 0x25f44c38aed0ef2 0x221c3ae89530c52)) (q (w 0x2c96654847695db 0xd242c48a7102ed 0x1efc392803682ef 0x27dc1cb872f0f42) (w 0xb446858a4b0e96 0x2dfc44340378112 0x34ec1e3893b0732 0x161420a8798872f))) (q (q (w 0x16e42dd8c050c72 0x29a47108b5d0cbe 0x1dfc3c08acb1602 0x270c16883970ef2) (w 0xfbc3ae895312ce 0x279c2a2813d0a42 0x18a44be84910ffa 0xe5c643883c872f)) (q (w 0x3c321cbc7fd027a 0x1a8a5bfc5c309ea 0x2f7661c87270662 0x2dfc4d9839713c2) (w 0x31bc4e2813d199e 0x1bd44f387fd0a8a 0x1e4c02e82ba872f 0x75c0ef81010536))))) (q (q (q (q (w 0x1e4c04980d296ff 0x1f22654c0f702c6 0x15bc2dc81d50ac6 0x1d46548b7f0aea) (w 0x32f416182d1107a 0x2bb436a85fb18ea 0xf7c24887fd0a8a 0x18a44be875d12a6)) (q (w 0x279c1b49049068a 0x15145ee89e1138a 0x3a844f38c6f0ffa 0x158e37a86a3072e) (w 0x11c3c982d51da5 0x9c407b8c752092 0x158c0b8816f0db6 0xfec67a89c50d46))) (q (q (w 0x1bd428f83df0a42 0x279c63787fd0a8a 0x5bc19b86d88ac7 0x1ff42a2856306c2) (w 0x29ac4f0456393ce 0x31bc4f38bdb078a 0x24ea2b7c62912fa 0xe641c7888721a2)) (q (w 0x1c447b4a6b870e 0x16242bd88871346 0x1c464f48f78aea 0xe641c788871276) (w 0x412447b856f070e 0xd141b0836902b2 0x1d744a989e7138a 0x158c09f81390f26)))) (q (q (q (w 0x401c73c40718ffa 0x24ec14081a114d6 0xe1c1cc838f110e 0xa04803838491ef) (w 0xd2401b4a6b874a 0x15d4035856f107a 0x236c4e181d903aa 0xf7c47b811f0296)) (q (w 0x3a84637872713c2 0x1c4314897d072e 0x158c09f81390f26 0x1ff42a2875d12a6) (w 0x1ac0eb4aed93ce 0x181c023859516ff 0x268c57683350db6 0x2714535893b0822))) (q (q (w 0x4fc09c8793023e 0x27841ef84910ac6 0xe5c7508c6f0e4e 0xc4c11f862912fa) (w 0x15140388ef3022a 0x268a36dc9e70ffa 0x5d40d18cf70af6 0x47c1cb8ea10db6)) (q (w 0x158c09f81390f26 0x1c439389e10922 0x279c63787fd0a8a 0x2f3a36dc62912fa) (w 0x5dc3e1863b058e 0x270c2c4856f1d2a 0x25f424888db12ce 0x3edc4ed41778c52))))))) (q (q (q (q (q (q (w 0x20f41e38b510586 0x1f0401b8783154a 0x3a541a383490f92 0x52c46d89c30ade) (w 0x27841ef88f7023e 0xe5c7508c6f0e4e 0x1e4c038862912fa 0x254c2b1813f0272)) (q (w 0x279c3fe85450eba 0xb5416d9048806f 0x24c0eb815701a6 0xb44525456f80d6) (w 0x68c2b7883d0112 0xdc2ba857b1346 0x23dc0bb88870db6 0x1c439389e107be))) (q (q (w 0x47c09c813f0f26 0x25f463789c50ac6 0x279c3fe85450c52 0xe5c750875d12a6) (w 0x31d404982c0806f 0xf7c28d87930502 0x35ec27a8af5130e 0x34f45bc910f07da)) (q (w 0x171c5cc8d2b1a5a 0x3a8401b89b30b86 0x31bc4e286f5072e 0x279c3fe85450c52) (w 0x340201bc75d12a6 0x171c54680718b22 0x17320bbc9c50b86 0x31bc140cce30dc2)))) (q (q (q (w 0x1ff44f3803713d2 0x261c89088a6872f 0x254c3fe85450dca 0xe5c2d189e70eba) (w 0xe5e4e2803713d2 0xb5c37085cd1a31 0x41241f6864d017a 0x271461c869d0d36)) (q (w 0x15aa2b1cc6f13ce 0x287456981e31a0e 0x10cc73287a50f3e 0x24ec4d183ef031a) (w 0x1ff437286e319b2 0x41222b7c62912fa 0x27141dd86d906c2 0x1ff42a28c6f18d2))) (q (q (w 0x15bc4ed463b93ce 0x261c31d86e10d36 0x12443ae89530dca 0x31bc634856313c2) (w 0xdc4f481771366 0x25f43fe89e70a8a 0x76c4c3456f8c52 0xfb43728af51956)) (q (w 0x193415582a50552 0x254c1ef856f20aa 0x404c82483970eba 0x31bc01b89e918d2) (w 0x27144f387fd0a8a 0x31bc01b89e90502 0x1e4a01bc9e70ffa 0x7d40f8810100ba))))) (q (q (q (q (w 0xa0668b813d199e 0x15146378037114e 0x31ba01bc9e70ffa 0x279c3fe85450502) (w 0x20f47ea88868503 0x82c10381fd1366 0x254c01b82811d42 0x32e201bc9c50eba)) (q (w 0xaae4e282818b26 0x170a1cbc9f508ed 0x14f463782ab8556 0x2c5a2b7c7fd13ce) (w 0x1bc44f489a30732 0x15bc4c388870dca 0x15be01b88650406 0x17341b586231cad))) (q (q (w 0x30e439391390d3e 0x19bc2318d2307da 0x180453982e3017a 0xefc3fe89e7138a) (w 0x188e63783df006e 0x41c0dc81dd110d 0x1ce47c78153070e 0x11940ba87c90f06)) (q (w 0x348c4f98bd70b76 0x1ff44f389c50a4a 0x2194101834b024a 0x42c0a84107806e) (w 0x1ca438d8719006a 0x234295852f0f22 0x29a45208a0b0116 0x1df43c089f70e6e)))) (q (q (q (w 0x80c1a581250ef2 0x1e420dcc2cd0922 0x2ca231dc52b0a5e 0x22c046831f01c6) (w 0x287439c8a4102a6 0x4945eb85bb0f92 0x27a4372893a82a7 0x1c6c1ca831f8712)) (q (w 0x3e3c0a9863b0db7 0x270c16382cd0372 0x80c1a588db12ce 0x26cc248803710ca) (w 0x113c314897d0ade 0x1bd40c3858a8e73 0x18ec5bd8f450e32 0x282c292852b0a5e))) (q (q (w 0x27dc53481e31d2a 0x2343bc87810bf6 0x2bbc1e48cbd0116 0x27141f3844f0e72) (w 0x279c46d89671386 0x2194101834b024a 0x15bc4d98491006e 0x34e22c5c62912fa)) (q (w 0x14bc1b5878d04ae 0x282c19884570a56 0x1b7436a865f1d2a 0x1e042fd8b0114d2) (w 0xefc1e48cbd0efe 0x3e3a39cc4910406 0x236c0dc863b0db6 0x162c6918739059a)))))) (q (q (q (q (q (w 0x15bc4d987fd138a 0x25f401b88650696 0x1adc4f386ad0c52 0x35120dcc9c312ce) (w 0xe561ca8fab0c72 0x2c04665845317e5 0x12443df87c31596 0x115c60f8cca88a7)) (q (w 0x17fc2298e9508a2 0x114e24887970fae 0x12447c78395063d 0x80c16684530e36) (w 0x348c39c88db0d72 0x26cc4f087fd138a 0xdc432834b0ade 0x279c356862912fa))) (q (q (w 0xc7e4e189670d6e 0x1c6401a80e302a1 0x29040f1808b011a 0x1de43be89f70e6e) (w 0x6e42298729063e 0x49435c88db0a5e 0x348c39c82cd0406 0x26cc3fe89c50b16)) (q (w 0xdc432834b0ade 0x279c356862912fa 0x27844e189670d6e 0x1f243c18f8e806b) (w 0xb3401a85bb02a6 0x162c6918739058e 0x2d431189e10922 0x236c4b389c3138a)))) (q (q (q (w 0x1ab43fe89e70d6e 0x80c1a5862912fa 0x15bc4d9803710ca 0xcc41b540359d42) (w 0x30e43938be701c7 0x19bc23b810707de 0x1d2c16186010f42 0x31ec6858aef13c2)) (q (w 0xd441e90a70112 0x80c2b789b307be 0x31bc4f383bf0696 0x3a84092862912fa) (w 0x173201ac03710ca 0x15ec2f989a30dda 0x124c23b85b907de 0x279c300862912fa))) (q (q (w 0xe5a083c9e918de 0x14f44c88bdd0916 0x1e843df81071366 0x8040f3874b13ee) (w 0x1ae43fe89e70112 0x494314897d18de 0x3462083c03710ca 0x400c32285cd1f3e)) (q (w 0xfb46918a572092 0x16cc30180bd0966 0x335c083883d05e2 0x279c4e286010e12) (w 0x12f2083cc6f0ffa 0x34ac5bd83e70b86 0x23463641539a7a 0x15a423b84d100a2))))) (q (q (q (q (w 0x1d2c56987a10ace 0x37c1f786710e8e 0x268c0a2851b02fa 0x15d45b18b7909ea) (w 0x139c5b585c3110e 0x271425e83ed18aa 0x1ae43fe88db12ce 0xdc432862912fa)) (q (w 0x3a8401a8953020e 0x2cd482240518916 0x20f403f83df1c62 0x1e6c3ca80008373) (w 0x15ec29787890ea6 0x11d474a85bb0b0a 0x1e843df8b0d08ee 0x79c3a589f71602))) (q (q (w 0x11944d981b9040a 0x17ec028844f0962 0x27142458d3d02a6 0x1ae435b89671386) (w 0x2194092862912fa 0x3a8408389e1006e 0x31bc4f38f93107a 0x64f4803512a6)) (q (w 0xf4c59a829d1831 0x271403f83df1c62 0x3442028c83d12a6 0x30641538be11b82) (w 0x27147188f9f07a6 0xdc1ef883d12a6 0x254c63789e71f26 0x3062000c0350002)))) (q (q (q (w 0xf7c71883d3153e 0x254c4f389c50002 0x9340284001806a 0x1fc1ef8e31057e) (w 0x16ec3e48a1d1482 0x14f44d982050922 0x1ff44f380010a4a 0x2194314897d18de)) (q (w 0x254c08389e1006e 0x2ffa000cea1006a 0x3f45ea81450b9a 0x14f428d8521187a) (w 0x2a747ad904880a3 0x26cc74a8ae5110e 0x279c4e28be700a2 0x1efc05a8c6f0ffa))) (q (q (w 0x1e8423b83ef13ee 0x49410081e70e96 0x1254044803710ca 0x254c08389e10002) (w 0x18a44be8ea1006a 0x17ec64840019202 0x1e642b98b0d09a6 0x66c66583f5085e)) (q (w 0x1d4c44389a30f2a 0x15d42c485870af6 0x3a54292852b0a5e 0x270c3e487f50b76) (w 0x1ae44f386b712ce 0x1ff4000803710ca 0xd6314897d0922 0x2ef449d8d9f110d))))))))) (q (q (q (q (q (q (q (q (w 0xdc432834b1a6e 0x5043c940518002 0x41e78781f50286 0x6f438c84f10fc9) (w 0xe4c3f880ed0df6 0x6ac4d1893b0ace 0x5d43c9804b035a 0x7d40f981430282)) (q (w 0x435c88db12ce 0x29dc55281538ffa 0x16242dc87bf0f82 0x1d0c3908107110e) (w 0x1fc3fe8001006a 0xd6314897d0922 0x15ec44387f31345 0xa7482441b98b12))) (q (q (w 0x254c7188f57170e 0x16e43e4878300a2 0x21c41e83df0372 0x271437a8035002e) (w 0x401b8c6f13ce 0x18a44be849100fe 0xd60a081f4802f 0x268c44390d51275)) (q (w 0x1e4c0d68fbf0356 0x7d40f981430282 0x221a14ec6e113b6 0x1b8c4d190d5020e) (w 0x1b94370893b13b6 0x18a44be801713d2 0x5e03f87fd0002 0xfbc2e08ec919b1)))) (q (q (q (w 0x268c6718e65151a 0x1b8437185cd13b6 0xc7e29e897d138a 0xe565cc910f0b8d) (w 0x31bc05a8495063e 0x14f432c862912fa 0x1ff44f380171366 0x276c5c18900863f)) (q (w 0x1e4c1f785ef1cca 0x13d40a089a30a36 0x3a3c5b58d2b16c6 0x5dc50f85c70b86) (w 0x345c18f883d0dee 0x271400b89b30a7a 0x18a44be8c6f13ce 0x240200bc7fd0002))) (q (q (w 0x1e4c02b90451c62 0x7d40f981430282 0x27a402889531eae 0x401b8c6f13ce) (w 0x1e943c1807f0ffa 0x5da18fc83d002e 0xc7c14e89b30a7a 0x18a44be87fd13ce)) (q (w 0xc7e41e807f0002 0x15d41cbc53d0b85 0x60c86a8ead1366 0x1b8c4ed893b1346) (w 0x54a229c6e10dca 0x2a9439087430b06 0x221c22989e9010e 0x1e9418f807f020e))))) (q (q (q (q (w 0x400b879f15a6 0x279c3fe862912fa 0xc7e1cb89b282a7 0x268c69085750b12) (w 0x221c22989e902a6 0x1e7c5698aa5020e 0x25f44f3807f002e 0x5e3fe80010c52)) (q (w 0x7d40f981432295 0xe544d941079592 0x15cc57286e30a2a 0x1e4c0d6806103e2) (w 0x54e0838ac90aea 0x2d40a980a91201 0x41c4f386590c52 0x1e4a05ac7fd0002))) (q (q (w 0x2d441e8df9012e 0x43fe8ac9020e 0x268c2be831e816b 0x279c3fe8575016a) (w 0xb9404880d2816b 0x504824879300da 0x13045b5804914ae 0x345c41c8d0307da)) (q (w 0x271429e8b990b8e 0x401b862918de 0x1fda0a9c9e70ffa 0x43434984d10f4e) (w 0x6f437d810905fe 0xe4c0c187f115c6 0x1b8437789e91276 0x2a9423a843313b6)))) (q (q (q (w 0x1d0c3908acb14ee 0x3a543e487bf0f82 0x268c0a989b30922 0x18a44be86b90d5a) (w 0x5c32c803710ca 0x2a946904109816a 0x18a44be8e950f82 0x2d8a05ac109016a)) (q (w 0x171c0bb85c31a7a 0x2d44d9853d063f 0x279c3fe89c50212 0x412454e8900816b) (w 0x3d6c63789c51eae 0x4264f380b5110e 0xd948248a9f1201 0x221c7ad81091806))) (q (q (w 0x2d64f389c5016a 0xf7c41e809d020d 0x254c00087fd0c7e 0x41e01b8865016a) (w 0xd0c18b8ae5021d 0xc00c801f02a2 0x2acc399876707ea 0x259c4e184510c76)) (q (w 0x14bc29586b90d6e 0x148408f803710ca 0x3a543fe852507de 0x2d44a9834b0b76) (w 0x1cdc3b4803710ca 0x11dc3c08a690efa 0x41c3bc8acb08ea 0xe00b862912fa)))))) (q (q (q (q (q (w 0x2e5441e8d3f1c41 0x173407e8793035a 0x1bb468b851b0a42 0xfbc00189b30a7a) (w 0x25f463789e708ee 0x5c3fe80010c52 0x1de456580b512a6 0xe083877f1602)) (q (w 0x26cc00cc53d0b8d 0x7e4be848b0922 0x2e5416180572089 0x18243c98cbd0122) (w 0x2dac69581410bf6 0x27142e381770b86 0x254c1a58629003e 0x345c01b8865016a))) (q (q (w 0x31bc00089e70a7a 0xfbc6a441078ffa 0x17ec23b8ecb0daa 0xb443bc8cbd1596) (w 0x14f4083883d0c7e 0x5c32c897d138a 0x219405a89530696 0x18a400f8003006e)) (q (w 0x18f2083c9e70ffa 0x103c21982970aee 0x197c05d8c051d2a 0x1cbc534847708ea) (w 0x1e0465e8acb1602 0x18fc16887790efe 0x35044f440bb8696 0xfbc2bd852519b2)))) (q (q (q (w 0x29a423b8e950b76 0x25f43bc87811596 0x7c00189a3002e 0x26cc4f387fd0c52) (w 0xa744f44109820e 0x20f41ef809d00a2 0x268c08389b30176 0x5c05a89530006)) (q (w 0x279c3fe8001003e 0x18a44be803710ca 0xb1c31e405192ce 0x10cc2bd85770a5e) (w 0x2fcc74a85bb197a 0x2c0453485fb08ea 0x1dfc3c081091596 0x25f44b380510ef2))) (q (q (w 0x2d44a9834b002e 0xc4d1803710ca 0x279c3fe8629003e 0xaaa001c1071366) (w 0x83c4d988870a7a 0xc7c0a94017843a 0x254c32c89c50a7a 0xdc4328003002e)) (q (w 0x7e4f387fd18de 0x3d6c8428db32091 0x86c108883d110e 0x5c4a9801f1366) (w 0x31bc4f389c50006 0xe3fe803710ca 0x393425f90031f45 0x336c170866f147a))))) (q (q (q (q (w 0x1c2430085cd1a32 0x5c3768620802f 0x18a463787fd19ae 0x279c00189e10002) (w 0x404472640178b62 0x1c4c41e82e3013a 0x1bbc2e689db1a32 0x2f6c68f83991276)) (q (w 0x25f446d89670af6 0x180400081e10c52 0x31bc4f3800313c2 0x219400b8953043a) (w 0x6e200fc9e9006e 0x2f742b94051813a 0x11cc2dd842f0a4a 0x2b2c5348051214e))) (q (q (w 0x6a42ba87790f02 0x17d468f8d3707de 0x24ec68c8a2917fe 0x268c37686f10b9a) (w 0x18a44be89e9003e 0x254c10e834b0c02 0xc4f08c6f002e 0x21943fe800113ce)) (q (w 0x191c7c8401f806e 0x1462928d2317de 0x28a421983ef0ac6 0x17344ed89a319b6) (w 0x271400f86e10dc6 0x254c10e862912fa 0xc4f08c6f002e 0xdc43287fd13ce)))) (q (q (q (w 0x10cc1f78050803f 0x276c4d18a29185a 0x271437086e30b9a 0x254c10e862912fa) (w 0xc4f08c6f002e 0xdc43287fd13ce 0x44cc7464051803e 0x44d205ac6010dde)) (q (w 0x15ec4d186ed0b9a 0x27a405a893b1a3e 0x254c10e801f00a2 0x279c01b8865002e) (w 0x5e637800313c2 0x1a6c1b582671cc1 0x33fa00fc3310e12 0x30e4393801f1a5a))) (q (q (w 0x180400b89b30a7a 0x31bc01b800313c2 0xe4e289e70ffa 0x5e51189f91a6d) (w 0x247a00fc5cd0bf1 0x3d3c2e340038006 0x13a42848b46806f 0x12342bc85b880a3)) (q (w 0x41e2fd8cfa8177 0x1842084cadf1c5d 0x5ec0f2410f9c12 0x54e090871882a3) (w 0x2f2a0bbc69b1871 0x7c20d4cc4f054a 0x9742ec41b98332 0x75c4f9817284bb))))))) (q (q (q (q (q (q (w 0x5b44f980dc853b 0x7260e480d48557 0x363a18bc0cf03bd 0x2bcc0b6431f8146) (w 0x153c37b43958b86 0x114e0078f0a88a3 0x115e035819703ad 0xf12259c4290091)) (q (w 0x124456744bd8696 0x13a62bd856489cf 0x2142284c0932021 0x2c2c24445638402) (w 0x162e5c6886e8adf 0x124c2dc8acd209d 0x180e73e81f68bb3 0x18860a181411175))) (q (q (w 0x19ba311cd8f07bd 0x372314c60d1c56 0x15aa31cc2a1054e 0x2bc1ef46458f66) (w 0x440068f208ce3 0x1c4e6f583de8db7 0x7e15986df003d 0xace1b483611ec5)) (q (w 0xf7a394cac107bd 0x35741a7472f814e 0x164033846c869f 0x1ce62d085c28e67) (w 0x5b23aec6f71ed5 0x3b3c36a4789823a 0x2e44334478d9872 0x30b432085cc8cd3)))) (q (q (q (w 0x288a320c60d15ba 0x11d23c9c18d0c8a 0x15d43d085c10916 0x10cc0f283590e96) (w 0x2f416b88ee8f2b 0x1a743208f650c92 0xfe454947979872 0x4c008800d0c8e)) (q (w 0x23fc0d48c4f1e6a 0x19042f2869d0f2e 0x31ba1fccc3902ee 0x36541ef47978dbe) (w 0xfe61fc87968f33 0x1e6e8568ced1259 0x3aa3d3c0090add 0x10642f940eb8406))) (q (q (w 0xb4432f47b3986e 0x1f9616983de8faf 0x187a288c51103c5 0x2512112c221044a) (w 0xe761ce83a51fde 0x8344a28daf10a9 0x455452f47f78426 0x20f644c8abb1c4a)) (q (w 0x23c2432cfa9170d 0x21e40fc88991612 0xd8c42a83d10742 0x219446182eb07a6) (w 0x34a443c45520ce 0x69c03e8a5f012e 0x22645cd88870356 0x215410881f9130a))))) (q (q (q (q (w 0xe841b1826d10f2 0xbac74383d107a6 0x115483388651186 0x7f441e8854834f) (w 0x69c4a28455041e 0x11547d788f0907b 0x40a241ec83d10f2 0x3c1444c48658b3e)) (q (w 0x69e0d38945107a 0x390241eca5b07bd 0x66422a48878742 0x2512453c13b03e2) (w 0x229c44c8207107a 0x23c241ec1a7105e 0x21e40fd88991c72 0x20f60d3882f107a))) (q (q (w 0x11540cc8f8d1b3d 0x83410088791132 0x69c417883d10aa 0x66473c81f0907b) (w 0x83410088791132 0xd9c1af88550532 0x11540d3882f1312 0x229e1e883cf04ce)) (q (w 0x2aec52f81ab1c81 0x390246dc455107a 0x3ecc1c2856d01ea 0x236c44c81fb10f2) (w 0x26245c788c30532 0x115441e81a7105e 0x229c1e883cf04ce 0x7c403d814681eb)))) (q (q (q (w 0x21e41008fb31132 0x3d41ae87f710aa 0x20f40d3882f079e 0x2aac6d540f588aa) (w 0x21e4461820d10aa 0x3d41d0839d073e 0x69c417845506ea 0x3b646bd854881eb)) (q (w 0x25141038730873b 0x3d60d3882f01ea 0x40ca0d3c4331635 0x181433740c38186) (w 0x476281811c8adb 0x10861f184210f11 0x229444d90d51145 0x21ac44b8893113a))) (q (q (w 0x263435c891a8e63 0x1fde1968f148f13 0x1ff2417c5eb0da9 0x1ff622a890f0dd6) (w 0x1b7241ec35f2079 0xae2071c6d501c6 0xc3a014c2bd0052 0x114454641038206)) (q (w 0x12442dd430f98ce 0x22662be856890f3 0x121a453c2d12155 0x44bc48448c384a2) (w 0x23be5b185c291b7 0xa62478c45b0901 0x23de1e883cf04ce 0x242244cc1831131)))))) (q (q (q (q (q (w 0x35640f84901958e 0xb141658352921f 0x23aa1a9c3c7078a 0x106e24284870836) (w 0x247e613853d0811 0x31ca49dc54d0b8d 0x27644bd8e5d0866 0x7f440249459076)) (q (w 0x28420d8fcc900b 0xf7c25585c50956 0x26840c6893892a7 0x25f6835894892cf) (w 0x2d7c33380670579 0x26160518deb17ee 0xc0c7c48a7f1421 0x32246e18d8c930f))) (q (q (w 0x180a4c6c0af0012 0x18b470e828b0282 0xafc33384851b42 0x26340578dc30452) (w 0x31d4301828a9323 0x12146d08f1d0c5a 0x18b422549a3815e 0x31d45a984890ae2)) (q (w 0x268c24f8667057e 0x15c6057898d1322 0xb047638c751b41 0x8fc05786010ae2) (w 0x1abc00145718486 0x26461c4871a931b 0x6345d88c1519ed 0x37402a807c9347)))) (q (q (q (w 0x494577407d81b6 0x10a45b349b38696 0x2602214c16b02de 0x31424e1c9b71c5e) (w 0x3d3a4edc2d113fe 0x81442f49e193e6 0x25f24f3c8a1135a 0x437442c889d0406)) (q (w 0x27a6358800292fb 0x27d66bd8c651fd5 0x22824ffce1b1511 0x13dc2714a1f931a) (w 0x295e75b889c9497 0x296e72e8f171361 0x1b6004806d2089 0x234252fc57b034d))) (q (q (w 0x144465f48d19f32 0x144653b89f702fa 0x1bf428886e71029 0x27a43bc877b154a) (w 0x151c3344a6b8b06 0x30e4300889d0c62 0x1a245358bdb0dfa 0x227c4508c230732)) (q (w 0x144455288a9112a 0x1aac35a87790ef6 0x22c43a846698b06 0x13c42ee86930ff2) (w 0x308c6bb86fd052e 0x1cf440781bf037a 0x1ae4749817d0a22 0x9642c186ab0d62))))) (q (q (q (q (w 0x24245de8399078e 0xdaa14bc6b90cd2 0x1a5c60d8efb0a96 0x13c611e82431712) (w 0x3f7a288c49508ed 0x27a22a5c90d0362 0x177635c89070dd6 0x155a334c2df07a5)) (q (w 0x2f2c27e8afd1722 0x155e7818efb0e4e 0x1a4e0578b9d14b9 0x22ca39ec00921fd) (w 0x121a3a8c027014e 0x4623fcc48908b2 0x13b419c84ff01e2 0x3ce208cc69d0756))) (q (q (w 0x3d92276c2eb05ca 0x19ec5f4469d85ce 0x2a941bd867b98c2 0x6343a3876f15a6) (w 0x8a24f4c57b1446 0xb8c3374a6ba1f2 0x2a4e05581f69513 0xfe2555c60d0cdd)) (q (w 0xf7a55dc46f1a46 0x178c82a4ac18132 0xbac1b183ca958f 0x22540fd882a959b) (w 0x2567cc8310ea 0x6ac87440018d66 0x24ee251893a95bf 0x64218fc27d063d)))) (q (q (q (w 0xf8c8a041918b06 0x27ee1f089fa95c7 0x26ca05ac6e50169 0x3c0c4f049b38406) (w 0x1b611e806c93c3 0x4422572d11117a1 0x164474d4aed87c6 0x2bce07e8de695df)) (q (w 0x34521f9c20907e5 0x109421042218442 0x152e48b854a8843 0x121208cc35f0231) (w 0x27ea57ec4ab013e 0xfac57643e587ca 0x2bb61218cc093f7 0x32391c57b0e45))) (q (q (w 0x392a58bc36306ba 0x13c605e8bcb09e2 0xf7a58dc19b03e1 0x2ca61618ab19562) (w 0xf7a59ac9bf07bd 0x4240f34b5385b2 0x248528dd68213 0x37f46fb8e0b07fe)) (q (w 0x2de6341851a96cf 0x27725bdc6831895 0x27ac44489a510de 0x271636f89c4934b) (w 0xb4c4f5ca1907a1 0x2e0e02a90949433 0x33aa1dcc3b91155 0x2e362488b898c66)))))))) (q (q (q (q (q (w 0x265c6c1818d18e5 0x3a9c4504b9588de 0x2e565ca8832973b 0x21625ded0e1125d) (w 0x1e425e7d077218a 0x9dc08680690e56 0xdf40de81bf04ea 0x4360a681bc80d3)) (q (w 0x24420a6c8230acd 0x77a0dec857024a 0x6be0da81af00ae 0x1cae43386ad1099) (w 0x208e6ce826b1b91 0xf7a5e8cbff07bd 0x2a842b34bd5a022 0x22ac6b288949543))) (q (q (w 0x26825f0c89b1126 0x6347954945928a 0x208e41183de983f 0x6d213fc27f0051) (w 0x2e544974c2380ba 0x2e5644e8971135e 0xae2226c0610899 0x3c0584c2d8536)) (q (w 0x425c1e84c378016 0x315676689a6987b 0x270e4c089e51386 0x31b63c786b71165) (w 0x2552639c1db14b1 0x13f43524c7b990a 0x290c219861a89fb 0x25c2352d057152a)))) (q (q (q (w 0x273e2bd89af139e 0x1e8e30d87a308e9 0x219a075c38f01d5 0x347c4544c838d5a) (w 0xe3c3918d73114a 0x224c44a88451ea6 0x226c44e88ab14ae 0x2082642c97d112e)) (q (w 0x2f8444a88a505a2 0x327e2bd898097c3 0xf7a654c0eb1291 0xd8436b4cb985be) (w 0x21cc1cc893e9983 0x6bc0ec4cd795d6 0x327e64f896e835f 0x4232675cf2f128d))) (q (q (w 0x33b6330865d0922 0x3f3267dc38f1add 0x3a142558afd1c32 0x34462548c889a0f) (w 0x34d2022c0451a11 0x27cc47d4d098aa6 0x84c41948fb89f6 0x3456881887d1292)) (q (w 0x34864a884911285 0x7d2695c4911271 0x28ca698c13b0046 0xb745554d39937e) (w 0x16ec2478faa9557 0xa4c38a448f8b6e 0xf1412c86fd1aee 0xa341104293878e))))) (q (q (q (q (w 0x14e1bd837900a6 0xfdc47f86570949 0x34e669c8f7e894b 0x5ca69fc6eb1d41) (w 0x12dc4fa4d418a06 0x2cfc1be49f59fbe 0x2dcc7e84b3f8dfa 0xc42632cc651de2)) (q (w 0x1b3c34340fb81f6 0x352600386f28623 0x2a2a6a5cf1b07bd 0x312c27a81b10cae) (w 0x116c5b0465787fe 0x227c0d88485090e 0x228432b8a1496c3 0x224455b86b70a7a))) (q (q (w 0x195e44f8b63000e 0x312a571cae316c1 0x121c25189f3180e 0x2b8c57b83ff16be) (w 0x23747524ae3913e 0xf84251853b0cca 0x195e5718edf0cae 0x163429d8dfb1d49)) (q (w 0x195c0038b630b1e 0x34b232bca99113e 0x3032332c60111f6 0x23ec36a800716f6) (w 0x227c7588a99156e 0x3a8444f8b630cae 0x14f45288408956f 0x287e55b8a1e95c7)))) (q (q (q (w 0x227c55b8ae31739 0x287c32b8ab715ee 0x287e1d58dae8caf 0xd8c5e680451519) (w 0x16642d0823f0482 0x1acc48840458b3a 0x209c789891a956f 0x3af2571c91d10e2)) (q (w 0x170c2ce8599048a 0x107466c898a8b3b 0x1664122859d151a 0x10762e185910dbe) (w 0x170c20e87030da9 0x5c4197816c883b 0x166635c88708b23 0x21ca2cec09307bd))) (w 0x3d9c496817d1ef2 0xebc20e8b8e8e07 0x1aac3fe441d8486 0x1317))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,16241639479),(1,1982578),(3,1094496220117393614),(6,1026919682631073927),(8,1026919682631073931),(9,1026919682631073939),(10,657604719695413264),(11,309512515282083774287235506190),(12,136904298914000),(15,76473192207292168823758991),(16,127242025229758921382625287),(20,1035924683063902376),(21,118761685377159),(25,136123914096138966376498872388426949271558),(26,118208171499662),(27,1085491220087177392),(30,7969898747490334834823),(33,954875282531164297),(34,9335065932722179743897),(38,2535548817783202240660741470543901),(40,34458075608697675058839570),(41,6368939089060312379133258705018920),(52,1925026923132544780176493977511391988094770153046390546448),(54,6494033120253912924299),(56,76473487328188397346496713),(61,7121258451406152687760),(62,62871669684270893469147272),(71,193138594659002634868287946758),(77,1040445877024596103),(90,1121528813870080169),(93,12986944727088460570656),(94,1121528814205984944),(97,564566249851293671611146838159),(99,114910240563337),(113,9187523502581048737944),(116,52174511276858908223245567086349860904),(117,37781330205429360616488985),(119,127242468005662085500534803),(122,14362001441),(125,133053390676119),(129,133055068405939),(131,70424098393610353373347857),(132,279803768244540444497489870862),(134,5760432126540293277546574053056535),(135,8855486620552029077654),(140,626472922631931891616528400535),(142,995394484165582994),(147,117658348617751),(148,58337460004466084392616056),(166,27808651527870649867649038),(168,10551803340134145040398),(169,1012654900665982928595003195398),(187,9335174030110903435477),(188,19647258443769185967489047),(191,1135030266232520905),(194,117570471193471488694116358),(196,117570471175457090184601610),(199,9187573055923462799541),(200,37782879876059936313393181),(201,1008889889078911009),(210,707150362641645626),(211,32342344757422828875407377),(212,1121528813870252205),(215,544759510679549846363074363538),(216,1026944424327389391),(220,102815008792726),(222,981868287690530839),(228,66800826086393288456257672),(246,716158662482206859),(272,32040223802813787805122570),(273,2028404386284037923462673126735878),(274,199018785882147),(275,91819019944070),(276,94018043199622),(277,98416089710726),(278,124804368777350),(282,14905419600110310195234),(283,92918531571846),(284,95117554827398),(285,99515601338502),(292,194621209362531),(296,11879637135),(297,126455112851590),(298,126455515504774),(302,297137347494716231541116469282),(306,74962330121229603585056975),(316,94911671576630320557146122),(319,8671005639326553186472),(320,73148535509391543813988509),(321,15772115115),(323,1053944579064430763),(324,1053937981860438154),(325,1053944578930204810),(327,9150621011632421322785),(328,111234457600773039487164461),(329,64475265903537215234865257122017591328),(331,58034269075629479643316253),(332,1026919682966642856),(334,4624906904185382819165433150668936),(341,4624936612328326437093035213947016),(345,9187505471138766872729),(377,864778000343957537),(378,8855301948225745174700),(379,1080969475564880016),(380,136904768684149),(387,11289920813158069854226),(390,102266662445202),(391,1139536065151049873),(392,75264598438093461523153074),(395,66498631664601462463430801),(399,1085463729074856075),(400,517249969341432039186687935647780430217282),(401,128150416794022560659816468),(403,9187564032779745763501),(404,66497856869826268782346380),(422,8265069192108837552161),(423,136352327991353),(425,7870367244415686452791706793541649),(427,136905372475561),(428,264946977058585738679398121486),(439,124827457421761645696909391),(441,136351858401432),(443,8265123235304366096417),(458,68010047157495888950247560),(459,136904298954967),(462,1085492869622636697),(476,9297870661063897899023),(477,9335151509361906786461),(480,309504657079788838461712367642),(481,1441249191900184632),(495,174),(498,118210990121095),(504,10671497359),(505,3579082724898160984081),(506,12027736550504451858438),(508,1139547611097399374),(515,65894353330339971014918343),(516,569521335145023207765188395208),(520,309514329630138465305336471574),(521,132506252443793),(525,8412710712440176369806),(526,9335065929973400707224),(528,63173790476715710720688274),(532,68916926097749931902288020),(533,1049431081818857606),(534,65289669010057027776749704),(538,57491443542417847953778846112267059206),(539,12765628834200420605963),(540,114857140314784724117061689),(550,1053962173398212751),(552,123708548259985),(553,96768768565387),(554,14362820694),(555,8117283551094550700171),(558,596757829619378413292138127536),(583,8276094665860160089353458796740640),(594,72846193315469501341966475),(595,1026937277300465809),(601,977373488317800582),(604,1035933477612822561),(606,11806208974138932199449),(609,1080987069898670224),(610,1008923428546789520),(613,309514329630174497402702397472),(616,12470512451469814947858),(627,34155733468823776454246414),(628,12765709902292852555850),(629,7707909931336695836263705259753531),(630,68915892971991565759291526),(632,5111783787710920992413176739266705),(638,1135043461982658740),(642,73752592536779443454320793),(644,842269349196734603),(645,29319845736439718850330655),(648,12322933991431280402446),(654,7969961829224621981831),(659,9150301215920327696438),(665,2434136767347830231678982132613144),(676,1085492869623152793),(677,9187491975182284341302),(681,1121521666105114777),(683,75264524642103368145567896),(684,9150598488137800417432),(685,132505983885488),(689,7084234306634415071249),(694,1085494517749383337),(695,8634058125027579117706),(696,75264524651106718908276895),(709,309519165923793816569373777949),(712,972877035583225992),(714,1026942225773822109),(716,10469695516),(718,9731956875),(721,1139536064882999453),(725,9187564042674343485456),(726,34156139337730741036646417),(729,1085495067505336465),(734,15436218384),(735,8043645190835213647905),(742,16242262243),(744,15705358563),(745,623994324020014191021168885930),(746,9335151503315935133873),(747,3579064710499651502097),(748,29319845682389374684241934),(750,712762),(756,10671595659),(767,13282196222757367775272),(769,6899870504772298784910),(775,1117024664621465768),(776,1080992019110232232),(777,1117020816129196200),(778,1117024664621220008),(784,7932964730244871307328),(785,132502762373262),(787,130305752514731),(788,1121530463808782505),(791,27808651527885493341773846),(794,30510117960608411251356660745974163549692723544070),(796,936852637952909448),(797,123314123386405014953541657),(798,307042076882487431396084695084),(799,96718234826095206831693841),(800,9335174030110903435433),(802,1292583126337929242),(805,7018337715373481954060030478090332),(807,9298240007368015487118),(808,1135039063399415980),(809,1080994218401956012),(810,1135037413930541228),(811,1013431425616298014),(818,623997044361412295409798979784),(820,106115221545105),(824,13892837519),(829,517286689366230118061172669833153459150879),(837,309521584070576447957808676896),(839,8634085138375918829601),(840,15436873824),(841,113811198828691),(846,72845381559633472119963726),(848,1117027414004367540),(849,1135041812513841332),(850,109416937314146673645944930),(861,14352107383980324208694),(868,16913318012),(869,1020099166546597742856454406176),(877,8412526041763293757582),(891,123709555286161),(895,8458074324795364698291946002014234),(897,8043618172539943247899),(900,139104932995265),(902,14351864145614343323654),(903,8486466158039661658246),(904,14499438098204019736582),(905,118211460325515),(906,14315123789751604543522),(907,14942159955973048975366),(908,15089733908562725388294),(909,123616834470152191827386402),(910,1661864000654606384),(911,3514655),(912,3547451),(913,571966081251154743316013768764),(914,14499591230488700059682),(915,1121528813870317752),(916,113810125045910),(917,16644243480),(918,9298167906338033598497),(919,13892706443),(920,39881586512057762335909090680954421278),(921,8707854109071897878667),(923,3449113),(924,139103322177693),(925,702640713217089569),(926,1035945575932190859),(927,940945658153299779342303985744),(928,3514653),(929,3547421),(930,3023135),(934,1121530462063755417),(935,1950141653927059470),(936,7637740259473471168566),(937,14499591248083033849922),(938,14462787848422581518390),(939,15053083658781287170102),(940,3187043),(941,96217939001483),(942,1139536065151565969),(944,3186995),(946,36272091640008663909163026),(947,3187015),(948,3383607),(950,3383611),(951,3416379),(953,10671571089),(954,3350845),(955,711649014735487006),(961,3547457),(962,3219811),(963,1026944424864219289),(964,15705227370),(965,3318099),(966,75264635367604908268863694),(967,1035908187906162790),(968,15052993570294320398402),(969,27506087995559712257204238),(970,4564076983260720467581598351704078),(971,2072806),(972,126455246864518),(973,86446239720617418101612566),(974,34156139261164601313984526),(976,3481935),(977,32644945174223510810738702),(979,8634058125027579117703),(980,14056981969858187427872),(981,1080944184179867760),(983,114857140170669537115316284),(984,106694824587215559564427344),(985,8560329705974331482318),(987,3514715),(989,8412584596254762442891),(990,702641815480746012),(994,3023201),(995,1116972981198831736),(997,1053922586415644778),(998,2842959),(1003,13577312604387119996945),(1004,15705358442),(1005,3416427),(1006,2974043),(1009,1058448728514674830),(1010,12953460909),(1011,851277098341736590),(1015,3481963),(1016,11585118278274758623261),(1017,120407194837134),(1019,136904768463029),(1020,113813212414094),(1021,297140974714950986839901093940),(1022,1753174),(1023,106394659703615545389318176),(1024,309520072839559989372977274906),(1025,9187577558973267247304),(1026,11806208973589243486237),(1028,309519165923766794971609792538),(1029,10551947467966604615705),(1030,109411771653769707727052827),(1032,1878069771338743868),(1033,34156139261156903793066016),(1034,8855491084563197567006),(1037,3383659),(1041,127008761004201),(1042,9187564043225576104141),(1047,9187577554025263595719),(1052,136903694753961),(1054,1121529913448865973),(1060,684627416971264024),(1074,8301958157414907936913),(1078,24181431311140196295327758),(1079,104576695564619044209549341),(1084,12987016787981637378080),(1085,8265109706363475542112),(1091,58337570689430827004280978),(1094,23879015370781403396653070),(1095,8486479672687237652682),(1100,12765583798203610259485),(1107,111225787599529899735916561),(1110,940939013525403965817992208413),(1111,1094493471136538771),(1113,80273610948662),(1115,837749804301860922),(1116,8634085138376321482785),(1117,864771402066083904),(1119,927821796849270862),(1120,65289927295974515405848711),(1121,936862535235543207),(1123,981864992377716826),(1125,1008886590141939808),(1126,125903880405126),(1128,1121520016770629777),(1129,240188176272882659873069162527),(1130,9298240005718076661856),(1131,10671480967),(1132,136902151102633),(1133,111230030769548350676860982),(1134,70730683825120790760251596),(1136,8634058125577939419334),(1137,8855419053355559501905),(1138,1135006073687965820),(1140,104580053358461655569883162),(1141,1026942225639629000),(1142,1089990971155439762),(1143,1026944424797208776),(1144,995409880751382726),(1145,9187514482735060926480),(1147,1026926830530494635),(1148,1139547610225058000),(1149,8892375604000712237256),(1150,1058460275534569670),(1151,1085492868750647503),(1152,8892177421424763863094),(1154,8523368657784717525126),(1159,716158662482116662),(1167,616563661211475943816483684552),(1173,1049465168827113642),(1178,8486340029207381065789),(1181,136904298848457),(1186,39881586497198852799296118438804840474),(1193,125359426756753),(1203,8855419042361449373723),(1206,136902151209141),(1214,1008911880251703329),(1217,8412728728488490205391),(1218,596756922740532746384017973387),(1219,37783174879836731571675161),(1221,1753209),(1222,1982567),(1224,1012669107979486760398422941730),(1225,16644980950),(1226,16913186940),(1230,15436824666),(1233,4198949041531298524770264944992278),(1234,7018337719605312672548291732955167),(1241,2398324453952106733582),(1247,106114617516185),(1249,6774948801943641015287354764525582),(1250,16980418674),(1255,7342811700167736771427242280198235),(1256,16108011632),(1257,16644980966),(1258,9150666051479267909830),(1261,279798327561780294207553093649),(1264,132505983983792),(1267,8486511167094544711713),(1268,2535585955985303143781221217329166),(1269,869291496851218574),(1270,1094495120471548102),(1271,240188176272918688670088126495),(1272,12322934001327489499206),(1273,125359158403281),(1274,1121521666641600657),(1275,3383583),(1276,2629919),(1277,75264598469620858474914005),(1278,12802603372845937917984),(1279,1139547610225057999),(1280,10551947470165694996502),(1281,1292568830941724704),(1282,8264979067335235330075),(1283,73450914556265487358607560),(1284,1026940026482163865),(1285,12986944725439260139551),(1286,66497856824778177679360139),(1287,8855148803293056737310),(1288,11585118260681968443421),(1289,972895730972352647),(1290,8523368657784717566090),(1291,8412692695292820635790),(1292,106114617548942),(1293,8412670174545636294795),(1294,3547423),(1295,139101174407321),(1296,8412683683694915035271),(1297,10551947470165694996494),(1298,86441775180659589822799886),(1299,102266997989527),(1300,1121528813870399686),(1301,2031703),(1302,2031830),(1303,1884281),(1304,2031846),(1305,1008911880251637793),(1306,282280554095039643588122443794),(1307,11806479192865622130736),(1308,74962366951659658565591218),(1309,14020088512500382261301),(1310,132506722082992),(1311,80273879416966),(1312,10551974489564368805902),(1313,16644915306),(1314,5030631863654896818342184473813024),(1315,309514328670813196232205615135),(1316,8523422700980246069390),(1317,1103514964244193426),(1318,123709018415257),(1319,3121505),(1320,132506252411087),(1321,118208171548814),(1322,118208171557017),(1323,9298167939323516395550),(1324,1008911880251736097),(1325,1080987069696835665),(1326,113811198828698),(1327,37782879903088132489469969),(1328,8302003194510626160776),(1329,9297875165764312416380),(1330,716152614698401846),(1331,9187573052624927908041),(1332,3514721),(1333,102815814008966),(1334,1445708812874547232),(1335,9187564041576979726537),(1336,1292586425543950368),(1337,1085494517279613073),(1338,7969961800084342595720),(1339,3383643),(1340,2892123),(1341,9335043399328464011404),(1342,11621863147636018077725),(1343,2580767),(1344,1134987379708313724),(1345,6862904954082770862138),(1346,9298028310144627409052),(1347,8412728729038447321295),(1348,1085495067505189009),(1349,1040449725382910154),(1350,1139536065151606984),(1351,15906381997),(1352,1008893737302753358),(1353,932332544376094855),(1354,16644685902),(1355,14362869824),(1356,14362591262),(1357,68915892971990466314748043),(1358,106114617548957),(1359,139101174358189),(1360,279803768724232379098615513114),(1361,1884374),(1362,3416445),(1363,9335079445721964552407),(1364,136354475982944),(1365,1121528812326477993),(1366,113810125045899),(1367,1135013221050491004),(1368,113811266027679),(1369,14315123807345938333762),(1370,15101272217),(1371,14630674522),(1372,87421711753363),(1373,76473745654666871608828108),(1374,29319845722916825407553568),(1375,788217356300238987),(1376,9731956871),(1377,16644571200),(1378,16644833376),(1379,130304208887976),(1380,120410952949907),(1381,3383631),(1382,869298093518168209),(1383,864778000343892001),(1384,11812552846),(1385,3416411),(1386,86447346399161059162128475),(1387,9298280537558256320614),(1388,12765664863547799822362),(1389,1135013220848730224),(1390,1139547611231748312),(1391,842260551895662620),(1392,24181431293125797785845777),(1393,594281946773462707135102500895),(1394,9298244509318241820880),(1395,132504104575133),(1396,8154433764214355206280),(1397,1134992872366907451),(1398,75264561580636857687212205),(1399,8892371100401353335003),(1400,623997044324487280414646984908),(1401,70730278001249820706267283),(1402,118211795427475),(1403,136354878177310),(1404,8486340030308973068315),(1405,136904567160984),(1406,1013423729169129617),(1407,72543814295617704243101838),(1408,3481969),(1409,1135030266030686301),(1410,76171182131349388753494155),(1411,1080987070167130256),(1412,96217939001489),(1413,70730204160228680669446282),(1414,111225787599529900205940815),(1415,76171219020309195453202601),(1416,136352328261805),(1417,7084382987553988771984),(1418,37783211921949166198521888),(1419,8412584594056007590023),(1420,9298010295746184970396),(1421,120407194837142),(1422,8412728726838752960665),(1423,1135037413930401964),(1424,16644177936),(1425,623968930305139101836910133274),(1426,100953275899579284265820174),(1427,106115355795602),(1428,113810863284273),(1429,76171514199766513923891408),(1430,55616786497414924738887814),(1431,3121521),(1432,936862532081139847),(1433,8633913992245169733770),(1434,12953395353),(1435,37781330205425513064038426),(1436,76171218835662161023672476),(1437,837705268711596057),(1438,1085495067505270953),(1439,37782916774041237999403034),(1440,113810125013127),(1441,1058466322848465038),(1442,96218677321870),(1443,282280555275775397087943393298),(1444,1085491220020134095),(1445,7637740263871517638790),(1446,68009751991583457846370444),(1447,532359555005559852862892752910),(1448,14020088508102268911676),(1449,12953460905),(1450,73450656270314461604733078),(1451,8486470663288824971407),(1452,73450730012249808406995078),(1453,1013428127551529110),(1454,13577366650333239574576),(1455,1040449725315760270),(1457,1026944424931451080),(1458,7084252354570109820987),(1459,69823878815974173909311662),(1460,8412710711340798976150),(1461,8412728725739240865937),(1462,1117015867454570701),(1463,986406526565638286),(1464,1103507267595632840),(1465,1026944424662982860),(1466,968389382498336903),(1467,1121521666642092236),(1468,9039999095636198351046),(1470,874060931337305936670510252112),(1471,8117274542246028517515),(1472,123709488234649),(1473,465519862226156918735029526667),(1474,932356186829086879),(1475,12953493680),(1476,309519165923789306921090285597),(1477,7121222421509420777611),(1478,309519165923789306371334471709),(1479,1116998823077904536),(1480,1085492869623087313),(1481,9298280542513307254996),(1482,38884462676264130927647717288361721888),(1483,8117436682278578323596),(1484,15101264077),(1485,1117016417008984216),(1487,10671513742),(1488,12953518253),(1489,15101296841),(1490,1121528813669064924),(1491,119310837670039),(1492,1094495120471548054),(1493,136905573990569),(1494,279806791223248859707182678030),(1495,3579078226246335963158),(1496,27808651491856696322809878),(1497,309504657042854804172140847118),(1498,123709823754385),(1499,127007620407462),(1500,1292566082363932698),(1501,1121520016703504534),(1502,8265006138415116664865),(1503,73752592532275843088703636),(1504,1085497268139204777),(1505,34155733486843123370377230),(1506,13356005721448725102666),(1507,109412682498185),(1508,109413823348873),(1509,1121528813870252208),(1510,1026944424662892697),(1511,8264852999535111446559),(1512,127008761372807),(1513,69823878608786598065922194),(1514,102815948218510),(1515,29319698112917294823981078),(1516,29319698112917294823981070),(1517,5050916748228279694518374927663136),(1518,76171514204273961841918163),(1519,711654513233231905),(1520,343044507118220237439298888728319677956126),(1521,1040449725517127830),(1522,12765709902292852490266),(1523,1121523314097250473),(1524,14020088509750865256508),(1525,1040455772025503878),(1526,1589814654229102662),(1527,29319698112943136233275424),(1528,111611101716619),(1529,13577312604388730871887),(1530,1058459725174284427),(1531,1044962122311327951),(1532,113812742332555),(1533,9298244509318241714380),(1534,12987052816778052313120),(1535,1040455773166362759),(1536,103916332540050),(1537,139101174431901),(1538,106390084321065885076029457),(1539,1026942225236975816),(1540,4612172457219889520669),(1541,554631293739219619095316447264),(1543,1139547609419489461),(1544,4612122915974116999197),(1545,118761685926023),(1546,113812741693515),(1547,114363102478471),(1548,75264044855604722401665196),(1549,9187573055923462799573),(1550,7379494858986439647366),(1551,104576031409769848825667615),(1552,8486475169637500305608),(1553,8043618172539877081231),(1554,616567892894588977933727752392),(1555,1121520017039089872),(1556,1562802403186180128),(1557,119861331779735),(1558,851277098341736614),(1559,1040445326933483655),(1560,1040449725315375251),(1561,37783212016548400826384464),(1562,981886983818403975),(1563,927828394523099279),(1564,1121530463808970968),(1565,7600900817820719300686),(1566,7600927856462121410641),(1567,15827815375333176762400),(1568,1080992019110232231),(1569,16643940406),(1570,12765561280205473407007),(1571,279794095989244148338743451662),(1572,15101239504),(1573,1040450275608510671),(1574,4612203982417885093917),(1575,1121528814205984976),(1576,10551893412126692425745),(1577,11806208971389683367961),(1578,9298212975317508284491),(1579,8117274542246028501131),(1580,990879339733221515),(1581,106114684657821),(1582,309519165813032273038830600224),(1583,8966158070098450620623),(1584,12765561280206010277919),(1585,66498742214450520209424524),(1586,1026944424528289937),(1587,1026944424863801489),(1588,1121523315305160857),(1589,1441249191900184608),(1590,126453636219014),(1591,1982694),(1592,1950076232918024206),(1593,554663635604325655665584472097),(1594,15637995687),(1595,34155069322960886986653713),(1596,1558330689328922698),(1597,9150593972440189042721),(1598,37783101309053012942479389),(1599,1040449725516537879),(1600,9187573055923462873301),(1601,136349642842136),(1602,343045005842469219465914868074700225052702),(1603,10671538321),(1604,114363102224523),(1605,309520072064724675183499501597),(1606,9187505493132019638479),(1607,309519165923766794971811274812),(1608,1121523865262686420),(1609,1884247),(1610,132505111232621),(1611,1008893182312103969),(1612,95668787273871),(1613,4612208486017445355549),(1614,1860037229746470938),(1615,9298140911124588765262),(1616,14020088512500852293692),(1617,19647258430245742634549270),(1618,34155991763780352463994912),(1619,1121528812863496361),(1620,4543735157975533664551676160458777),(1621,792729753094414482),(1622,118208171483271),(1623,11584825526706659319834),(1624,1878069771875745852),(1625,132504104689837),(1626,13577366650333239771216),(1627,75264524642109967228846280),(1628,12953460881),(1629,136903694131257),(1630,34155991687204313848217632),(1631,12765709898993713274909),(1632,1121530463204581529),(1633,66498742345067553988214924),(1634,118211594018951),(1635,29319845722916825407553565),(1636,12766097217358431739983),(1637,827042477460455760500823244872),(1638,13355929156955451023402),(1639,972895731106177177),(1640,11806353092076122865689),(1641,14020088509751939129436),(1642,118761684885575),(1643,1135009371148263485),(1644,8929206035155875692742),(1645,1085494518957662409),(1646,1558361475721682970),(1647,282280554205729115229634494482),(1648,132504104698001),(1649,1121523315976626377),(1650,27808651491857247890653213),(1651,1089990971020664967),(1652,113808983597131),(1653,9298140903428007370816),(1654,7464550728467797728579036809797680),(1655,37783211944482009621430304),(1656,37783396411922745173442592),(1657,127008761258150),(1658,1040450275608019079),(1659,29319845686869884500394006),(1660,1085492869623152852),(1661,37782916774043986778521632),(1662,123709823836373),(1663,1085492869623152855),(1664,1089990971021205705),(1665,8929264583050610270409),(1666,9298244509318174605513),(1667,623990696873566424110306918545),(1668,9187523509178924015769),(1669,10551893412126692392977),(1670,10588913033502559690766),(1671,8523382168583667310797),(1672,1085491219147350155),(1673,1085492868750647441),(1674,1008911880117420065),(1675,1040450275608092807),(1676,9187564043226314031272),(1677,1121523315238314134),(1678,86742825904327642453377050),(1679,5050916748228279694518374927654944),(1680,8855365002463449587776),(1681,1121521666105204940),(1682,614091710584585833374241325254),(1683,8560329705974532849870),(1684,136902151110809),(1685,8855274878243026100282),(1686,623997044361412295409798979800),(1687,9298280542513911234761),(1688,87421443186823),(1689,136902151209113),(1690,1121523865061171353),(1691,11806479192865622130720),(1692,8264929567876005888033),(1693,11806479192865622065184),(1694,1135044011537080521),(1695,12550651934),(1696,8154433775209471484040),(1697,116009685147786),(1698,5050854819189338533401534304747552),(1699,5050854819189338528897934677377056),(1700,76170960707363512923046074),(1701,113809252540446),(1702,10671538203),(1703,5682236721587380559901),(1704,9298244509318174679241),(1705,87420906364982),(1706,16644694215),(1707,87421510361142),(1708,716158662817660982),(1709,4612122915974116933661),(1713,94018647244934),(1714,309514329630138468605683433504),(1715,579421832554398342737652990090),(1716,14020088505352482938909),(1717,1121529912375124149),(1718,8412683685340961161351),(1720,309519165923712737481087778833),(1722,123615100291544634567647238),(1723,114859759342597481028821024),(1724,122407096840658888262115334),(1725,1026944424931295389),(1726,11806208973589042167833),(1727,98967590600758),(1728,8966158069548157419667),(1729,8265123242997524987979),(1730,29319808829438023770046493),(1731,127006881423459),(1733,1085463728873414798),(1736,932356186829086859),(1737,981904030141407378),(1738,1035924132972314758),(1739,896312544523829383),(1740,9003105606938620502163),(1741,1085463728604979342),(1742,1044962122311000233),(1743,102815008792718),(1744,936862535235526815),(1745,29319845736440270149992480),(1746,842260551895662646),(1747,34155733468823776722681870),(1748,123709823770769),(1749,106114684625049),(1750,106114214731921),(1752,106115020071065),(1753,106114483200145),(1754,106114751537206),(1755,990894734506696851),(1757,7674741834561635860620),(1758,869298643206905910),(1759,990895282651816076),(1761,128108541042822),(1762,932325396946477110),(1765,869298644482064438),(1766,66498447057536491931697290),(1767,869296444452053046),(1768,10551947455322220896270),(1769,1008893188419747873),(1770,968388282986668167),(1771,972895730300936330),(1773,67707778714526292569571424),(1775,70730646787495461475434630),(1776,70730204160225930347012234),(1777,8633913992245169840270),(1778,153824246902122092289668271055942659096593),(1780,788210208669253766),(1781,968388282986913931),(1782,8043748777478558138458),(1785,118210050646163),(1786,968361341193633816),(1787,1040455773166624934),(1788,120407194738827),(1790,8523413693780991524998),(1791,968382784086392978),(1793,125908511481958),(1794,936862535705018507),(1795,1044962121573064870),(1797,127008760782983),(1799,117657945956491),(1800,1121528813870399654),(1801,8412728729037776216221),(1802,8412728729038245978269),(1803,87421241958547),(1807,15436726350),(1808,13577312602188029632529),(1810,87421443252359),(1811,326708294806619842374464943902371619274779),(1812,12987070831177165439005),(1814,14631485530),(1818,8412584591307564245127),(1819,837768498281513018),(1820,96217938993287),(1821,120407194804371),(1822,27808651518889292021841934),(1823,8412526042313250930856),(1824,6936818043812565958802),(1825,810742502202261534),(1826,16174686353),(1828,7084337941660231131200),(1830,9298244509318241452204),(1831,815247750492995727),(1832,8523413693231168536710),(1833,1094503917571063974),(1834,1094503917638443174),(1836,127008760971335),(1837,995415378779332754),(1838,1080977169931051089),(1839,1135026963334570077),(1840,8892375604000980631728),(1841,8486335536606225973407),(1842,12322906976431257542726),(1843,12322906976431257542670),(1844,118208171581587),(1845,1013422628717961364),(1846,788217355763310608),(1847,968370137823658119),(1848,9187505475537685807239),(1850,9187577554024525258919),(1851,9298172442927037055132),(1852,6936818043812565958807),(1853,106115422945461),(1855,6789199049178161004692),(1856,851283146326794409),(1858,1135030815786868892),(1859,136902151110825),(1861,7969961829221736317074),(1863,1026944424327389329),(1864,96768768532615),(1866,12987016787981905813536),(1867,1053944579802652841),(1868,7969898747490334834833),(1870,8597223194671640666322),(1871,10604142622),(1873,8892357587952868196564),(1874,15436333086),(1876,9335174027362191507637),(1877,9187577554575019221164),(1878,12765628834750780792858),(1879,8892267487368790024334),(1881,16174686381),(1882,131957033476281),(1883,9298140884736309698590),(1884,1094503917571219657),(1885,1121523315976298665),(1887,39216688545572550453213186462703657100),(1888,1013423729169260689),(1889,118761685573767),(1890,1117024664621293736),(1892,1080981022584717456),(1895,8597218685024632193230),(1896,1139516820946280621),(1897,96768768655499),(1898,2535541388330057441329611268161553),(1899,7121294485151041167390),(1900,132506252288153),(1902,9187347845151808798750),(1904,128104850071694),(1905,64986219880867479893917830),(1906,9298280541963685331113),(1908,1085473625149415478),(1909,1080977166776803382),(1910,869293696008462390),(1911,8412728728488557338831),(1912,1026944424528707788),(1913,7969822201690302128264),(1914,716156463526002742),(1915,1080994218401956011),(1916,91819892392071),(1917,1121530463808970936),(1918,9298086833846011830353),(1919,8744810635517526139046),(1920,37782916841612276182507549),(1921,16175112368),(1923,309519165923789313519502458912),(1924,7084252339176946802713),(1927,87421711663243),(1928,96217939026059),(1932,96217938968721),(1935,7121271967152904314910),(1937,8412584591307564245134),(1938,74960522110598757613805688),(1939,16309338339),(1940,1099011915177935026),(1941,12765628834200420999194),(1942,9298244509318241714317),(1944,264946977058590268120166260767),(1945,8412728729038313152669),(1946,124806650757288),(1947,1026919682631073959),(1949,9150566931049000927325),(1950,1116961434917298230),(1951,1121502422705234089),(1952,12550225974),(1953,842241857379213366),(1955,1012654900665982928595003260938),(1956,106692315775975040330727453),(1957,37783101309053563100954672),(1958,41376602678799061265625369024492331040),(1960,136903225057464),(1962,86869069873182),(1963,9298280542513239957673),(1964,1013428676367556761),(1965,136902151151773),(1966,716155913233326104),(1967,810742502202212376),(1968,1053941280395296874),(1969,1026919682631098536),(1970,927840490828922958),(1974,264946977058585753522872246294),(1975,100953939941839588544659470),(1976,1008905284121591904),(1977,702645114417979425),(1979,2031858),(1982,1067481767030948006),(1983,1008893188151312417),(1985,1035926881885814886),(1986,1085495067438088337),(1987,1094495120404390089),(1988,10551803352778528759833),(1989,15771984011),(1990,87421510344839),(1991,11806208974138932191257),(1993,1121523315305357481),(1994,9187311814154826997899),(1996,16711983320),(1997,792357796103220073476047437872),(1998,7651278902),(1999,106115489980561),(2000,1085463728873529489),(2001,106115489964177),(2002,132506721984685),(2003,122408351372412926619615298),(2006,222109000056931),(2008,111234162421339913628229664),(2010,6936682921528617214091),(2011,1058442681200550027),(2012,3579078221848289452046),(2013,932341891634380939),(2014,2069018727022511956627962493747206),(2015,87421711687819),(2017,1121530462734917785),(2018,810742502202245148),(2019,623997044324487282614945054891),(2022,123709555335313),(2025,1026944424595398801),(2026,1026944420635943057),(2027,87421241901083),(2028,1121521666642018508),(2029,70729023424464184121835655),(2030,9187505493132288057501),(2031,1121521666642018461),(2033,73450914551752541345202310),(2034,63145348290970494991996903881989120026),(2036,8633913992795529773222),(2038,9335079445721964486801),(2040,1121529912375025817),(2041,9298276025712023183453),(2042,136353804320784),(2043,136352327458880),(2044,12550774955),(2045,11812520078),(2046,96768433021074),(2047,11812552870),(2048,11409866894),(2049,1121528813870096557),(2050,15033172055),(2052,1121524407836917814),(2054,16107044951),(2055,871575681714698272472981307409),(2057,1139547609419391129),(2058,34156139369260889183739936),(2059,104576695564622343550132250),(2060,9298140877039728304144),(2061,124526480426531339891343440),(2062,309517351944682983435171766286),(2063,8043708243427744768027),(2064,16644276252),(2065,76167713706561583562072155),(2067,837719562094108699),(2068,8117490716677812420753),(2069,37782510941182860168790047),(2070,118477903405421912725274630),(2071,995412625906122888),(2072,8855491110951476633678),(2074,106114684649625),(2075,7969952807728763314312),(2076,1080962878159519856),(2077,9298212975316300472413),(2081,9335174030110903369933),(2082,53198934853679317580349574),(2084,1089996466230231208),(2085,15435980854),(2086,1884275),(2088,8892353066758370107560),(2089,106115288629401),(2091,16644784218),(2092,68915892990005414580166795),(2093,16913465468),(2094,10551974491763392094230),(2095,136349105971216),(2096,16644522042),(2097,12987070831177367224352),(2099,106115422855313),(2102,711652310518341665),(2103,16644964464),(2104,15436283928),(2105,981883686357368922),(2106,54408192786748712834834463),(2107,711654513232846881),(2108,871584748658467005220858331168),(2109,9150566947541339070491),(2110,810742502202146832),(2111,54408008319310178454085665),(2112,139101174341777),(2114,136902151053457),(2115,711652310518079505),(2119,76170370100764090078830625),(2120,8855139800492855271457),(2121,940910601039015841510602686524),(2124,869295894763380881),(2125,8043649714780571410522),(2126,9298140900131283918875),(2127,1040450275608486038),(2129,9150593986187239162008),(2130,69823878775441777262977166),(2132,9298244509318174482601),(2136,6862873421734660751393),(2138,132502560956561),(2143,67706967192906584519057504),(2144,1026944424058912921),(2145,8486484144393913065499),(2147,76170370064718250629636177),(2148,130872714015405558066536474),(2149,584378731421040985658298343599),(2150,12953428125),(2151,118207567044691),(2154,279806791223248854758038175773),(2156,708171221535739103332985470998),(2157,1121528812595183789),(2159,58034896418080613427060769),(2163,100949475383920686996774982),(2166,8486367051903113371681),(2167,58034269170230913495998497),(2168,7674750842310646415500),(2170,9150427321111833264248),(2172,12550758539),(2174,8892357580805170086086),(2178,75264044999738604926918859),(2179,47153494035810481221148689),(2181,136904567431383),(2182,7600761188634916790331),(2183,623997044361407779714067169424),(2186,68917073739273562312286415),(2187,70730683838633239379574991),(2188,309519165923708233881460408337),(2190,702645114417717281),(2191,968370137823649937),(2193,702640711069343769),(2194,113810125037703),(2197,44131105699797613446176793),(2198,616564265231213465769741877280),(2200,75264524642109967430238414),(2203,76171514199766513923932334),(2205,1094498969097773234),(2206,1026944424595751069),(2207,9335079445721561817292),(2209,8486344543253510054022),(2210,963857741633405062),(2211,972895731106586825),(2212,6862837375893064073265),(2215,76171477090079192420417688),(2217,87421443227783),(2222,6862891440529069260833),(2226,15436562490),(2228,10671571083),(2230,37783101309053013278023709),(2231,5111761502069282085085689812615227)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2457315 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10e175804300f9 0x1c9a03ec6b108a9 0x3bb441342eb8aa2 0x2dee1d88b8e96c3) (w 0x2e7642b834b128d 0x276a606c06108d9 0x81c41349db840e 0x409c4884d5d9212)) (q (w 0x35866e889109abf 0x1f5a38ec71d0cbd 0x149483147d7892a 0x121c03089049adf) (w 0x1a6b9ca131516 0x2c5ac4d898dd2 0x36363398d2e96b3 0x1acc6c7c6eb0005))) (q (q (w 0x39ea6dcc8271b5f 0x18c46044dc186be 0x1fc733848b0cda 0x1ed417087a1057a) (w 0x202475683df1076 0x6441c9818304e6 0x160c2198db91052 0xcec1e180bc9b73)) (q (w 0x1fc459088270b7a 0x1ee441d87830e42 0x302475688090c62 0xe642c184330306) (w 0x2f2a1e1cdb91056 0x147a41dc0bd08c6 0x4142590c4d50a72 0x28dc5de4db9a152)))) (q (q (q (w 0x85c4284bbd8792 0x21f26e3c84310b2 0xaa47b84dc9841e 0xc43d34dd1865a) (w 0x1e9e05782c11b2a 0x376609c813f1175 0x358a6eecd7b0b89 0x2c247d08e39026e)) (q (w 0x1acc4844d639e32 0x37be15a83de9bcf 0x6343c98c1517b1 0x37c62288b62982b) (w 0x3e0a6fdcd331099 0x133c7de4e0184ce 0x159400e804f099a 0x29dc73384731d5a))) (q (q (w 0x10aa00ec4331596 0x3574448404f84e2 0x20ac1ce856284e3 0x20d41ce442b9296) (w 0x10ac1018207103a 0x158e2238d908857 0x20d637486df19d5 0x33ae04b813b03dd)) (q (w 0x35760cd8f8d0fe5 0x2942704c4f302d9 0x183e3078613084e 0x184e43382031151) (w 0xeda60bc45b182d 0x118460b4e0d8c72 0x38666498454982f 0x27e669b89f91401))))) (q (q (q (q (w 0x76a598c0271661 0xab603c82ad08ce 0xf7a704c4f91c11 0x29c8a14e1b9b22) (w 0x2dac2e34e1d8012 0x7f443f4e239f32 0x2dac32b894b1c57 0x2b3c22885c70b86)) (q (w 0x195e52c82f30a7e 0x227e4a58e2b113d 0x2b3a4a5c0a107bd 0x254e44f8a5912a6) (w 0x171c63384691799 0x23be22888ee96d7 0x1592715c0a307bd 0x170a31acbe50c6a))) (q (q (w 0xd6a58ec5c5163a 0x1c5c3b586a70246 0xc5411a8725146a 0x2f46494a3581ca) (w 0x248437c81350c62 0xd4c39a831d1afa 0xe3c38687110e2a 0xb0c48588b1122a)) (q (w 0x28c218ec2c50596 0x35b452482531dca 0x203c18e812d08aa 0x1db415d890d0ef2) (w 0xdec03f8089010a 0x9cc13b8a351766 0xf7c37a861706ea 0x22c448b8915071e)))) (q (q (q (w 0xb2c161811f1216 0x1a245f44353858a 0x1ba43a68913133a 0x21c46378a31073a) (w 0x115442681bb1492 0xc74096812101c2 0x1fc0408085016e 0x203c62881e5121a)) (q (w 0x1db43a0871f0ef2 0xdd41a9837d0ee2 0xd1408f8917071e 0xc1c3588134816f) (w 0x1c441aa87630e6a 0x39418a8a350e2e 0x1db40f2837b010a 0x1de413b827513ee))) (q (q (w 0xe3c05b83c7166e 0x2de48588b1122a 0x19ac16b82dd1afd 0xc4c18c86f90c62) (w 0x28ac64983070c02 0x29246ca41358d62 0x245c09a84551ada 0x197435f8764826b)) (q (w 0x1be433c84ef05a2 0x4d448e863316a2 0x9cc07287170ec6 0x243403f8081010a) (w 0x31440f2837d06f6 0x27dc3b68aa51602 0xdd43bc877b0efe 0x242c458838f07be)))))) (q (q (q (q (q (w 0x2dc48e4135823e 0x4d469d83c505a2 0x2bb472640b7871e 0x19cc8268f770c02) (w 0x155c2838754826b 0x52c01486bd0bce 0x9cc35e8ee506b6 0x1bd41a281350ed6)) (q (w 0x1ba448841bb8c2e 0x1b0c37c86190ad6 0xc1c07681bb1242 0x24743b081350006) (w 0xb441a287150e4a 0x9d418a82c30596 0xdf41bd8d3b078a 0x1dbc5698aa50ef2))) (q (q (w 0x2dc0f1874713ee 0x1bd430b89151162 0x78a05bc38f07be 0xe3c05b8d1d02f2) (w 0x50c0a087c6816f 0x5e63748002826b 0x1b9c00141bb8d66 0x1f1a183c6b30597)) (q (w 0x3b1218ac197032a 0x37f46f58ee1130a 0x275218cc14317ee 0x844522431d974e) (w 0xc742e19021158a 0x1ae43fe80071462 0x24f44bf86b30006 0x1efc83c431d8d5a)))) (q (q (q (w 0x240c53b8fa106a7 0x2b1458182111132 0x24f418e8cff0dbe 0x7cc81090f500c6) (w 0x25fc00384331e1e 0x4f409a88670632 0x1ae43fe81f50286 0x272451886b30006)) (q (w 0xc1c4ee81bb20ae 0x34541a943198d5a 0x3e8453b8ac505c2 0x240c7568cff08a6) (w 0x3cec5af897f000e 0x4d418a806500c6 0x7d40ba8143027a 0x6ec82b89c903e6))) (q (q (w 0x416c356830713ba 0x1acc0018a310dbe 0x416a18ec6b90ffa 0x1b7c00143538dbe) (w 0xd4a1adc6b306ab 0x10cc3598003178a 0x3ab479d835289df 0x25fc27787df0f6e)) (q (w 0x4d418a806516be 0x7cc0fa81750286 0xc642e5831d13c6 0x1acc00186b90ffa) (w 0x27740dd90571462 0x1f1a18ac6ad060e 0x2ac05281351b02 0x382c3428cc48633))))) (q (q (q (q (w 0x1ff43598003062a 0x176218eca310d72 0x33fc56244ef9fe6 0x1fc4e484ef0aaf) (w 0xc644bf8433000e 0x1acc0018a31062a 0xc1c4ee86b90ffa 0xd6c0dd90570d5a)) (q (w 0x185e0ba8a5489df 0x124c10d8e3d10ce 0x13bc67f8ac51fe6 0x10cc003807f1392) (w 0x28c418a831912fe 0x1ae43fe86b30006 0x415c356830713ba 0x2f92277c35b0376))) (q (q (w 0x11e43cf8ad31a9a 0x1f1c26f852307de 0x104c0488ac5026a 0x1fc18e84ef107e) (w 0xc644bf8433000e 0x1acc0018a31062a 0xc1c4ee86b90ffa 0x416c0dd90570d5a)) (q (w 0xfc418a431d86b6 0x13446a6856a8827 0x17fc3e383dd01be 0x1e2c3e88cb50152) (w 0x4d456987e907be 0x2b2c16787cf0eb2 0x1e741248e2b0f3e 0x20fc24a87a31cce)))) (q (q (q (w 0xc744f186330826 0x25fc219835b20b6 0x277418a807f0632 0x28c40dd9057060e) (w 0x1ff435b86ad1152 0xb3e35980030d72 0xc562458c2714b5 0x1ff42bd8b4f1785)) (q (w 0x35342b443198d72 0xc5423a879f15a6 0xc2ae80070cb2 0x1ae43fe846f0d66) (w 0x104e54e8f7087bb 0x23d44a48ebb107a 0x32d43eb85cb0bf6 0x26bc46a8b03139e))) (q (q (w 0xc5435b8833135a 0xc2ae80070cb2 0x1ae43fe846f0d66 0x1f6c1ee83970dea) (w 0x11d456587e90f3e 0x15740038659062a 0x1ff423786b30006 0xb3c37383190d72)) (q (w 0xf7a18cc6b30006 0x2a040ba83dd957e 0x275c26484050ad6 0x22bc36f851f0a42) (w 0x1acc00186b709df 0x26da35fc6b90ffa 0x1afc29e86f58dbe 0xc5423a879f15a6))))))) (q (q (q (q (q (q (w 0xc2ae80070cb2 0x1ae43fe846f0d66 0x2f0c36f908e8d7f 0xc29285451b4e) (w 0x13bc35c87fd0d66 0x2b4c35b83190d7e 0x196418a84750f3e 0x1acc001855d000e)) (q (w 0x1ae43fe82cf08de 0x3a542f48e5e8633 0x210454088690436 0x11d456587bf0dbe) (w 0x15740038659062a 0x1ff423786b30006 0xe5c4db44ef8d72 0xc36f86b90ffa))) (q (q (w 0x157400384ef0d66 0x1ff423786b30006 0x35ac5e943978d72 0xafc15e894909df) (w 0x1afe4d582c305a2 0x1afc5ae86e7135d 0x20cc4d688cb0146 0x1acc00186b70b86)) (q (w 0x1fa41ef81410286 0x196418a84751596 0x1afe35c87fd08de 0x26bc5e28d871969) (w 0x14f45d389ad0dce 0x1acc00186b70d7e 0x2b2c3f4879f0fb6 0x11bc32c831508ea)))) (q (q (q (w 0x5235fc6b90ffa 0x5040a18df50436 0x3a540ba91690e3f 0xe5c35f857b17ca) (w 0xc640a1813d0282 0x1e7c5658ad30f7e 0xb3c32c831508ea 0x1ff42ae846f000e)) (q (w 0xc6635980030d72 0x21c5658a770c69 0x17643df8083072f 0x20a4858849320c6) (w 0x22d435986b90d6e 0x16d2041c57b124e 0x252441a882b0926 0x1f7c3c18a69177a))) (q (q (w 0x21c31a46bf8fc2 0x1efc1cb85d88c6b 0x250442885b50436 0x1adc4a488351056) (w 0xe5e35980030d72 0x47c1a1803302a9 0xfbc16085230496 0x11d4732807f010e)) (q (w 0x1cdc419885912be 0x1df426587691596 0xe5c51b81930ef2 0x9cc13b8c4f0916) (w 0x89431885db0c6e 0xd1435f861b0c3e 0xb8433f86851df6 0x149435980030dd6))))) (q (q (q (q (w 0x1ae43fe85450a7a 0xf7c2e584330586 0x2e9c0fa40339c8a 0xcc2fa85f304a2) (w 0x255a019c46f0c02 0x1f243c18adb18a6 0x210477e821b0b76 0x21a44db8e450586)) (q (w 0x14f429286590066 0xc23786df0a8a 0xc7435c87fd0d66 0x21e37389de8067) (w 0x26bc34784cb129d 0x20f41738f6082ab 0xcc04381552152 0x151429e85250dbe))) (q (q (w 0xc7430086e70586 0x1ae43fe86b30006 0x29a480788308067 0x34ec1ef878105c6) (w 0x21e16189470b7e 0x42a441e82e720e5 0x265c36f89a7010e 0x149423780330dd2)) (q (w 0x180437385450a7a 0x1ff43598003063a 0x20f434e40338d72 0x132a043c6012152) (w 0x26040438943043a 0x214c374896f0dbe 0x151429e852512e2 0x348a043c6e70586)))) (q (q (q (w 0x348a0aac8251c06 0x21c4ba82259076 0xcc7818224810f 0x1ff435b8155010e) (w 0xc7435980030d72 0xfb433f8cda8067 0x2de466d40879076 0x8965fd83ed0832)) (q (w 0x36e43418ccf01c5 0x1b9c56e818f1872 0x92e39382670c02 0x17d489b82d71e6d) (w 0x1c9c37382670496 0x3e643008add031e 0x306c61c8f99010e 0x1ae43fe831d0066))) (q (q (w 0x892019c6b30006 0x30e456e83ed14ce 0x3c0c41d8d231836 0x3cd470840878c02) (w 0x19fc89b42259e6e 0x99c373822505ae 0x30e40c78add1f32 0x1a1a125c6010e4e)) (q (w 0x250a128c5f30a26 0x251c41a882b034e 0x69e37483c91f36 0x16dc77e900f2031) (w 0x69c3c08a690b76 0x63405b41a78dd2 0x26bc4198949063b 0x32140d38997136e)))))) (q (q (q (q (q (w 0xc9412885cf0dd2 0x1b7c34c8efb068a 0xb847bf8afb044a 0xf7c17182dd05ae) (w 0x149429e854502aa 0x180404382c30496 0xc35c87fd0d6e 0x55601983750d66)) (q (w 0x1ba482d831d20ad 0x81c35980030dbe 0xb8c170883f12aa 0xcc35681551152) (w 0xc2e789dd07be 0x69e35681550d66 0x2fdc6fb86671185 0xe3c82d424b87fe))) (q (q (w 0x25fc62886df1a3a 0x81c82b818d0496 0xb8441f89550dd2 0x1ff40d383df05c6) (w 0x22a435980030d72 0x69e01986ad02aa 0x155a128c38f1a39 0x20fc37389dd14be)) (q (w 0x1acc00186b90ffa 0x1ab445490571392 0xc760aa905b0066 0x26945f28c651589) (w 0x416c4e486b90ffa 0x415c35689dd0866 0xaf4139837e8687 0x288c500807f0682)))) (q (q (q (w 0xd0c3dc8a1d0e42 0x69c35980030dce 0x5544549057031a 0xf021a1c0330d5a) (w 0x9445008341067e 0xd0c18e4397871e 0x22244df8f24863b 0x7fc5c383d110ce)) (q (w 0x33fc5628c7b040a 0x272445486b90ffa 0x1b7c18e43438d5a 0x69c35980030686) (w 0x25fc1ef803302aa 0x35b21e0c6ad02aa 0x37dc6fe8c99005a 0x47c2088ac48833))) (q (q (w 0x121c524848b0952 0x5544e480331152 0x1ae43fe83ff0d5a 0x1efc83185568b7f) (w 0x288c48289f70a4a 0x1ff42df807f014e 0x22a482b89c90d72 0x5540d383430d5a)) (q (w 0x1fe41f645578066 0x2ffc2ab83528b7f 0xf045fb86050832 0x5544e486b30006) (w 0x1ba435c87fd0d5a 0x240a1a9c6b30006 0xd0c1ef431d863a 0x6ec356831c8783))))) (q (q (q (q (w 0x418c562431d82aa 0x312c22e85250952 0x27dc3df831d12fe 0x173c35c87fd0d5a) (w 0x69c1a981bb20ae 0x1acc00186df20b6 0x28f4504431d82aa 0x148c28f88670bd6)) (q (w 0x10664e4811f024a 0x415c0c6831d03c5 0x69c1a984190376 0x1ff40aa80331152) (w 0x240a18ec6ad0d72 0x5540d3831d0686 0xf0218ec0330d5a 0xd0e0aa8033034e))) (q (q (w 0x20fc3528d131929 0x1e4c3da80890fde 0x22a42378433183e 0x173c4ee85cb1392) (w 0xd4c0dd90570d5a 0x13240aa8033034e 0x1ae43fe831d09aa 0x69e1a186b30006)) (q (w 0x121c217807f0f25 0x25fc1ff88ff21fa 0x132426a8343034e 0x1ff40dd9057063a) (w 0x22a435980030d72 0x1ab40aa89c90066 0x445c75c88ea8067 0x1c1ff84811ae6)))) (q (q (q (w 0x23fc4f98c5e834f 0x1ba418ec007034e 0x1ab40aa89c90066 0x1acc00186b90ffa) (w 0x41c42a28cce8067 0x1adc0ff82111142 0xd0e51886b90ffa 0x1adc1a180191359)) (q (w 0xd4e51886b90ffa 0x1a5c36c8a271e51 0xf064f98b6911fe 0x106636c8a270d0d) (w 0xfb47c18eb30ab5 0x183420c86970d32 0xfdc37385d115ca 0x11bc28d851f07f2))) (q (q (w 0x26ec0dd80070782 0xdd40198a310d6e 0x1ae43fe86b30006 0xc2c397822a8903) (w 0x17443438eb31f06 0x27841ba83c10836 0x1b3c3068d23182e 0xc0dd800711f6)) (q (w 0x150435b89bb0d66 0x28c424086b90ffa 0x1acc00186e70066 0x305c6918a128457) (w 0xf0639784848617 0xc2c3c784a5180e 0x8ac26f84d511fe 0x1ae43fe81bb000e)))))))) (q (q (q (q (q (q (q (w 0x1adc4dd86b30006 0xf02115c0331462 0x147a185c49f087e 0xf0626a86970832) (w 0x1b9c240c5d115e2 0x1ff41858d2307f2 0xdd435980030d72 0xcc51886b71376)) (q (w 0xfe4240430b88de 0x26ec373846f1a46 0x421c60a88a087f3 0x16f403f80ab0992) (w 0x37542008d6d16ea 0x149435b89bb1662 0x1ae43fe8a310a8a 0x155e26f8d988903))) (q (q (w 0x1ae43fe84811425 0x155c3148f828903 0x156e55583de8aaf 0x17442ab86991f06) (w 0x2674240878f0dce 0x8ac61389ad0dd2 0xdd451883f9093e 0x1ae43fe86b30006)) (q (w 0xc2e35b830b0066 0xfe41f3849f21b5 0x1ff41ba8a310d6e 0xcc35980030d72) (w 0x1a64700430b8616 0x3b3c3c686dd0cde 0x183459e86dc87f3 0x14ac29787fa8903)))) (q (q (q (w 0x2c543c08a690b6e 0x41c425c8cd1089e 0xd141b0838f07da 0x1b5436c894d0c16) (w 0x3e0c18986991ad6 0x13544ce857b0902 0x26ec35683f909b6 0x309c4d6830b12c2)) (q (w 0x1b7c4eb86b90ffa 0x28c411586b30006 0x3db2189c0330d6e 0x47c0a088a113ce) (w 0x18d21fcc97716b2 0x3efc2de85d90926 0x1e3c44c804b1102 0x1efc0a18acb14ee))) (q (q (w 0x25847b685b71142 0x275c2bd8525119e 0x1ff435980030dbe 0xc2c4bb84330d72) (w 0x155e08f86b70066 0x86c25c88f31101 0x26b451883530bb7 0x22821a9d0710d6e)) (q (w 0x29dc6228ead1fae 0x16dc2ab87bf16ae 0x26742bd843307f2 0x25dc37386e90fb2) (w 0x151429289ad0616 0x1acc00186df13ae 0x1adc51886b90ffa 0x15141a983f98066))))) (q (q (q (q (w 0x8ac35c87fd184e 0x1f622abc0331462 0x182e21986058dce 0x149418589771b46) (w 0x136c4ce857b0992 0xc36f89d70aae 0x309c4d683130d66 0x28c411586b90ffa)) (q (w 0x22022abc6b70066 0x86c25c82110b56 0x151483885570b57 0x1ff461389ad0626) (w 0xcc518822b0d72 0xc9c25c43138d6e 0x309c4d685450a6e 0x28c411586b90ffa))) (q (q (w 0xc9e18986b70066 0x28c435b85ab20e1 0x16ae1738d288aaf 0x3abc0f6802b0f1d) (w 0x87c10b88371102 0x155c09e85ab129a 0x1ae43fe86b7115e 0x7b651886b30006)) (q (w 0xd9c4409099106d 0x279c87681ff0412 0x26b419381ed1142 0x8ac35c87fd184e) (w 0xc4c35b80331462 0x28c41b38ba083db 0x9441a090d8864f 0xdd44408af9009a)))) (q (q (q (w 0x228446789b912c2 0x1fc757460d8d6e 0x94462881e5106e 0x253430688a112ee) (w 0x275c0f6830b064e 0x1acc00183130dbe 0x1ae43fe8c27135a 0xcc35b8a310456)) (q (w 0x186e374899c8c1b 0x1adc450860d031a 0x183601986b30006 0x1e0c3908caf1a6d) (w 0x15ec30b85670f72 0x333c5d484c9133a 0x25341c7860d027a 0x309c4d68545064e))) (q (q (w 0x1b7c4eb86b90ffa 0xc518822b0626 0x7b401986b70d66 0x1a2453487fe864f) (w 0xdac1e28b150f02 0x26b41df838f0696 0x90c35c87fd184e 0xc4c36f89d7047a)) (q (w 0x1acc0018a310456 0xc9c83881ed0d6e 0x24d4034436b8066 0x14bc24988f31102) (w 0x1efc2db85b90176 0x1ee453b87430e42 0x253437387d91d5a 0x25841ba857b06d6)))))) (q (q (q (q (q (w 0x26b418589771372 0x275c35c87fd184e 0xc518822b0dbe 0x41c40f686b70d66) (w 0x430a0f6c033064e 0x253417381ed18b6 0x6ec4ce857b06d6 0x1acc00186df13ae)) (q (w 0x1ae43fe8c27135a 0xcc35b8a310456 0x135461041ed8626 0x14f45c884b50457) (w 0xf8c29b822a85cf 0xc4e8a38c208457 0x35ac65385ab1f05 0x1adc10f8557129a))) (q (q (w 0xc9e51886b30006 0x1efc53b860b0ac9 0xc4c26483270b72 0x25dc36f89d70af6) (w 0x16f417389ad0916 0x28c4185822b1a26 0x1ae43fe86b30006 0xcc35b89bb03da)) (q (w 0xdae1c784bc864f 0x1b9c3ec8cc907f1 0x16ec2bd87bf14ee 0x151436f855713ae) (w 0x122c4bb83270a4a 0x26ec0f682e7135a 0xcc518830b0d6e 0x1ae43fe86b30006)))) (q (q (q (w 0x1acc00180330c36 0x24d42c18c8a8067 0x170a0f6c3751102 0x1ae43fe81bb000e) (w 0x12e2185c6b30006 0x159c74a817514aa 0x203c40b8a7714d2 0x1adc4a6838f0df6)) (q (w 0xcc4e886b90ffa 0xc9e0dd899d0af6 0xd9c56690991f05 0x2fa44f390ed070e) (w 0x20dc3df880f1d2a 0x63463083f314ee 0xfce4d6857b1142 0xd9c151811b03bd))) (q (q (w 0xf4441c83cf1f06 0xc9e344832687f3 0xfe441c83ad1f05 0x27441f988af064e) (w 0x8ac4bb899d0066 0x6ec00386df13ae 0xc2c4d686b90ffa 0xc34c86890d6e)) (q (w 0xfe2193ca310d66 0xdac5f4894d070e 0x1f243e08783154a 0x115c2de821b1d2a) (w 0x333c3c790710236 0x25dc01989d1115e 0xc2c4d6857b0456 0x1c36f89d7133a))))) (q (q (q (q (w 0x1a6434486b70376 0xc9c2648c131462 0x1acc00186b90ffa 0x279c68490ec87e7) (w 0xf841f988a10822 0x147c6108ecf023e 0x26744dd83270992 0x1ff40dd86df13ae)) (q (w 0x28c435980030d72 0x274418589ad0922 0xc9e35b89770066 0x132440b8343187d) (w 0x220449a81ed0df6 0x27441ba8689064e 0x26b42bd89770066 0x1b7c4eb899d0616))) (q (q (w 0x1adc35980030376 0x430c404860483db 0x1acc00186b7126a 0x15ec01989d106ea) (w 0xfe2193c1bb133a 0x3e0c76783ad09be 0xd0e6b58bab0daa 0x321c41b43f38456)) (q (w 0x43b425c821f027a 0x7b419383f3129a 0x1b7c4eb830b135a 0x1ae43fe81bb000e) (w 0x25dc51886b30006 0xcec02943f38d6e 0xf146bb8b51059a 0xcc4e8838f1aca)))) (q (q (q (w 0x26742bd86b71372 0xd0c4a643f98376 0x1e0c3908aa507f2 0xfcc74a87c90f82) (w 0x12442bd81ed064e 0x1b7c4eb830b135a 0x25dc4ce803313a2 0x8ac0dd80070d6e)) (q (w 0x1ff435980031462 0x1cfc30241ed8d72 0x1f0c58086b30006 0xdac4a687c1154a) (w 0x15ec2da87c90f06 0x124429281bb133a 0x26b44bb803313a2 0x7b42a290710a7a))) (q (q (w 0x1adc35c87fd1462 0x26b410885da8457 0x151483886b70a7a 0xc2e35c87fd1462) (w 0xc2c11586df0d91 0x7b6359800303da 0x16b2115c1251401 0x24d41e888f30586)) (q (w 0xdac5a8894d070e 0x1f243e08783154a 0x26b4838857b0b6e 0x149429e85450616) (w 0x28c41ba86b90ffa 0x1f6431981bb133a 0x275c35980030dce 0xcc4e886b706b6))))))) (q (q (q (q (q (q (w 0xfdc21188e0864f 0xc9c40186d507c2 0xc35c87fd0dce 0x6ec51880330d66) (w 0x294702432783da 0x1ff21a1c8af0f1e 0xdae0f686b90e26 0xdd41b5828b1ffd)) (q (w 0x9ac11e8c410dce 0x1a0428d83f70c22 0x7b43598003064e 0x9ae01986b90ffa) (w 0x6c4619857b1359 0x26ec2fd826b0916 0x1a240f681bb133a 0x18cc51883270d2e))) (q (q (w 0x1acc00186e70fb2 0x274435b835b13ae 0xd9c838426b8066 0x16e410f821b129a) (w 0x26b42de857b16fa 0x28c424581b1094e 0x43b21b5c6b71376 0x2874500835306ce)) (q (w 0x26b42bd8cd31032 0x2674518803313a2 0x1a241ad89d70376 0x2e6435b88a1064e) (w 0x9ac36e836b0686 0x18cc08f83f707da 0x1f6428f851b1826 0x1ae43fe86e70d02)))) (q (q (q (w 0x26744dd803313a2 0xd6c4eb81ed0376 0x28c419386970d6e 0x18120f6c6b30006) (w 0x16dc3e08aa519a6 0x14f418589ad0af6 0xc9c34481ed0a4a 0x6ec4ce835b13ae)) (q (w 0x1ff435b89d11462 0xcc35980030d72 0x8b40a08be283db 0x2bc5b3826b8d0a) (w 0x380c50b80ab014a 0x2eb46f6430b87fe 0x50c45f87ab0f96 0x2a3c32843278282))) (q (q (w 0x15469184c308da 0x352422683270122 0x14f429286df0dd2 0x1ccc160405580fe) (w 0x90c41e86510bda 0x348c1ef8be71536 0x5040a18517045a 0xdd43748d4900aa)) (q (w 0xcc26186e70dbe 0xb3c29b830b0a7a 0x1acc00181ed03c2 0xc9e35b86b90ffa) (w 0x4002188c3110be5 0x13b403643438bda 0xd0c41e85f71d56 0x8b419381f300c6))))) (q (q (q (q (w 0x50c28b85450cfe 0x14dc18580550282 0xb3c0f686e70d6e 0x1ff41ba803303c2) (w 0x15635980030d72 0x27944d087f11109 0x1f0c3908b0119da 0x3d6c52d85bb0f92)) (q (w 0x4a418682c305be 0x17ec30486d305fa 0x1542f98beb0622 0xdd435686df0dd2) (w 0x1b9c29e85250066 0x78416785370616 0x1adc359800303da 0x5040a185170a2a))) (q (q (w 0x1a1a02ac6b90ffa 0x91c2ef85e5061a 0x1ff428a814100aa 0xdd435980030d72) (w 0x2a942bd873e80ab 0x1f0c3e089cd1602 0x41cc43c8491138a 0x25d44de89c10dd2)) (q (w 0x4a61238241048a 0x144c2fc8e0b044d 0x65c0ca830d0d0e 0x1a1a193c1f103ea) (w 0x1740d984df01fe 0x424a1a1c1f103ea 0xd4e4e18477221a 0x1ba41ba83270685)))) (q (q (q (w 0x1acc00181ed00aa 0x2a12193c6b90ffa 0x324261436b86ea 0xeb40e3865108da) (w 0x7d41e783d3089a 0x1a54368836b03e2 0x1c691853d064e 0x149437381290dd2)) (q (w 0x14dc18580550066 0x1adc0f681e1059e 0x1acc00186b90ffa 0x1a647ad83428253) (w 0xb3c1ba86e90252 0x1acc001805503c2 0x148a094c6b90ffa 0x3df2193c5eb0d0a))) (q (q (w 0x2c0c1a9434386ea 0x397431c8c3c86a7 0x7d403f83530916 0x1efc3e08acb154a) (w 0xd4e2928b030b6e 0x7c40fa81970165 0x2f241a98a9d1b66 0x1b5c75583ef080a)) (q (w 0x1b7c342867f0a46 0x1b9c2a2853d0066 0x1ba435b85370616 0xb3c02a8129064e) (w 0x1acc00181ed03c2 0x2e5a02ac6b90ffa 0x60c421412980f2 0xcec5ce834b06f6)))))) (q (q (q (q (q (w 0x1f243c18721078a 0x2c0c8b785b715d6 0x149436f830b8066 0x78416785450a7a) (w 0x173c02a86b90ffa 0xc9e0f686b30006 0x429405580a504d5 0x3004194426b8bbe)) (q (w 0x65c631430d861a 0x50c0a0822d00e6 0x1ba400383270a8a 0x14dc13585df1a46) (w 0x1ff40f681e1059e 0xca635980030d72 0x130c226834308d9 0x2afc7df81f705ee))) (q (q (w 0x17c41168073032e 0xcc3428523080a 0xc9c2e780550a7a 0x177c69186e9000e) (w 0x784167853704d6 0xc35c87fd03da 0xf7217bc3290d66 0x9ac3748327032e)) (q (w 0x7b40f082cf0a6e 0x1acc00186b90ffa 0x18fc41643278652 0x11dc4bd88531286) (w 0x1f243df87831596 0x1fc04e8a5b0b76 0xfbc2f883df1666 0xc9c17b84df0a46)))) (q (q (q (w 0xc2e7826b0652 0x7b401983750d66 0x14dc2a2853d0a4a 0x1ae43fe81e1059e) (w 0xb4442042f780aa 0xc9e69b83c913ca 0x21a44308d711039 0xcc193834b10c6)) (q (w 0x1ba47328946864f 0xc2a194c94f1286 0x14940fb8b6f032a 0x1b9c02a85450a7a) (w 0x2f8c0f082cf0dbe 0x1ff426f81ed0282 0x7de35980030d72 0x1e0c56583270651))) (q (q (w 0x296c2dd87c90f7e 0x2f8c1f781f7013a 0x50429186e70dbe 0xcc359800309be) (w 0x151429e852503da 0x1ae43fe81e1059e 0x203439141f780aa 0x251c319843317ca)) (q (w 0x25444ab894f1286 0x1e0c53b881b064e 0x296c2dd87c90f7e 0x4292193c1ed0066) (w 0x1c8a194ce03015e 0x22ec5408343871e 0x22fc3d587cb118e 0x1b7c18583271f7e))))) (q (q (q (q (w 0x7dc37483290dce 0x1acc00186b717fe 0x14f429281ed0066 0x78416785370a8a) (w 0xbdc02a86b90ffa 0x7de7018b6680ab 0x7d202ac05507bd 0xbde04e8fbf1dc6)) (q (w 0x35c44a48f5b0825 0x21f417b8a5b1066 0x1b7c4db88d51812 0x2ffc75d83291b06) (w 0x1adc374899707be 0x14dc0f686b30006 0x14f44d780331362 0x1ae43fe81e1059e))) (q (q (w 0xb0c4f5430b80aa 0x196c33f85fb1d56 0x1fc6b8894916ba 0x25c452d88330632) (w 0x172c5e2881b0fd2 0x265c01989b10c66 0x26bc29b826b1b06 0x7b437a830b0dd2)) (q (w 0xb3c29e86b30006 0x15435c87fd03c2 0xc9c65682f6864f 0x1bd43198c0910fa) (w 0x9ac6c180331362 0x1ba44cb89af0a6e 0x1acc00181ed0616 0x784167853d00aa)))) (q (q (q (w 0x1b9c1ef86b90ffa 0x20ca02ac6b30006 0x2c0c17b8a5b1ae2 0x265c4d88971191e) (w 0xffc3fc430b871e 0x26bc4a483ed0616 0x16fa185c9ab0dea 0xc62193c3ff1c06)) (q (w 0x231c03f809d0866 0x3d3218cc1e11bd2 0x3c3c72f43538922 0xb3c18c80a306a6) (w 0x1544578d1703c2 0x1ae43fe86b30006 0xc9a1a9c63303da 0x24140538deb160e))) (q (q (w 0x345c72f8c9f05ee 0x1c84034436b8b62 0xe4c6b488190e86 0x447c43b901f10a6) (w 0x25cc4ac8a5b1f7e 0xcc35c87fd1bd6 0x39b46f440698916 0x125c24c849b00d2)) (q (w 0x18cc1a9836b1a8a 0x22bc68b80330d6e 0x7841678ce300aa 0x1acc00181ed0dd2) (w 0x1a62d886b90ffa 0xd4e62584d5064d 0x38c13e85ef0581 0x333c34c8a9b0db6))))))))) (q (q (q (q (q (q (q (q (w 0x3aec28f851b0832 0x2a6a1b5c0a31f32 0x34dc4a883dd9ad6 0x1b643dc83450f06) (w 0xdac26486810aca 0x28c1a9897b0866 0x1a44d087ab0af6 0x22bc68b80330d6e)) (q (w 0xc1ba86e919c6 0x1ae43fe8ebb0d66 0xb3c02a8f9903da 0xcbc0ee406983c2) (w 0x4354787888a87e7 0x2a0453183531302 0x1adc03489e5134e 0x1ba44578d170066))) (q (q (w 0x7b40f082cf19c6 0xc35c87fd00aa 0x13bc4a740698d66 0xb0c69b8ed3057a) (w 0x17ec3e48ca50f06 0x1b6436a8e95068a 0xdac1a9868112f2 0x277c81d87cb0146)) (q (w 0x1b9c35b806913b2 0x338c0198d17115e 0x1acc00183750dd2 0x3e640f686b90ffa) (w 0x1a60f082cf00aa 0xd4e41883c3103d 0x28c1ee8b990615 0x1ba40198d170dce)))) (q (q (q (w 0xdd41e083ed1d76 0x13240348ce31f32 0x1ae43fe86b30006 0x1540f082cf03da) (w 0x1f2c18c88be8617 0x1b9c18589050633 0x1ba402a8d17115e 0x1ff4359800303da)) (q (w 0x2e644d8430b8d72 0xf041f680330616 0xb3c6718f9906ea 0x1ff402a81ed03c2) (w 0x1a435980030d72 0xdac18c87aa80d3 0x22bc37380691896 0x78416780551a2e))) (q (q (w 0xdd40f686e90066 0x1ae43fe86b30006 0x19fc417851a80d3 0xb3c36f80690d0a) (w 0xc02a81ed03c2 0x1a635c87fd0d66 0xf02036c09100d9 0x4a185c4d51d3a)) (q (w 0x38a18cc3a9075a 0x2a7471b436b974e 0xf0e0a181f48783 0xf7614d90031255) (w 0x2b121fcccb31c99 0xad42b744138af6 0x38fa15acdf707fe 0xf4c5c38cb304de))))) (q (q (q (q (w 0x23da1fcc3f91e06 0x30641af892b07ba 0xf761e98f030c02 0x79c0f180850309) (w 0x10662fe8de4810b 0x11362e18bb516ed 0x3d6225ac96d11ed 0x2ac1e144b98aa2)) (q (w 0x3b645b18548897b 0x163c5378b628987 0xdc2e244ed974a 0x13be0e78172806f) (w 0x152601680270fc5 0x5465088a7f02a1 0x1eca20dc41b0b8d 0x15ba2abc1a90c02))) (q (q (w 0x18ea2d5c48900ce 0x18047e3415382a6 0xafc63a84868b5b 0x11f42f945bf8cde) (w 0x5a23ecbcb0c02 0x127447e45cb8112 0x17961008d0a8bb7 0x217a2f5cb8303e5)) (q (w 0x1caa2fbc8670d52 0x319440e45fd8a7a 0x19b43c18c6a8c0b 0x60c2b486310f72) (w 0x15a61c785831812 0x170475184d50625 0xf8c25243139692 0x2174189898c894b)))) (q (q (q (w 0x34ba305c85f0bfa 0x217430584091b12 0x29422fbc5f70bfa 0x44ea2fbc5f70bfa) (w 0xffc6b9460b9e4e 0xc764f6831c8c1b 0x13d418e8aef19b1 0x219a18ec5c10a36)) (q (w 0xc69686118d4e 0xc741fd8b63034e 0x17f42fb885d0b82 0xc359884c863b) (w 0x185c60d872a8c2f 0x21742fb831d1722 0x17de36f831d8bfa 0x186e2fb898d10bd))) (q (q (w 0x184230fc6e30639 0x340c5468ea302ee 0x186c2fe831d10ba 0xc762fb861f0006) (w 0x21322fbc6b30005 0x3e1c5b146119b5e 0x187e3ad884a8c37 0x214c430916d10d1)) (q (w 0x218c5af86e70dbe 0x210c42b884f063a 0x1acc001884b1b2a 0x6b40328063032e) (w 0x24308884d0c3e 0x37d40f846119eba 0x3c6442546298c22 0x18de6fa81f48c6b)))))) (q (q (q (q (q (w 0x40442446398c22 0x18a431c802b0a3e 0x18462fe86111bea 0x217417982070c09) (w 0x1816308884510a2 0x69a314c6df10d1 0x181c1f68b6308c2 0xe3c2ba912d0616)) (q (w 0x172c3748856834f 0x260c7478853103a 0x1b5436e8697068a 0x1814308884510ba) (w 0x1704428884f0c2e 0xb4440e45cb8bfa 0x17ec1858c5d1d1e 0x69c2e0848b0b96))) (q (q (w 0x214442e86df10d2 0x218c30b8605109e 0x69e39585fd063a 0xc2e1c784391a6d) (w 0x69e37581a720e1 0x18440d380011099 0x69e30d80068003 0xc760448b251a15)) (q (w 0x17f442e81a70b85 0x443c03884c08873 0x10e42fb407188c2 0x10e62fe85c7109a) (w 0x10e42fe860d20e1 0x312c26a85f68b97 0x10e42e581b120e2 0x10e642685fd10ba)))) (q (q (q (w 0xa2e5c2e31f09 0x65411445f79ca6 0x15e4559461b832e 0x2fb42da46398aee) (w 0x3c4404e86368c7f 0x1ae442a86379096 0xefc6e3906d109a 0x1caa32cc19310b2)) (q (w 0x196e32c885112da 0x2e3c842907507a1 0x214431b88450cb6 0x320a32dc8590cb2) (w 0xea41d68f5f210a 0x1964428865b109a 0x66c30f88488cb7 0x196c7bf8d5d1592))) (q (q (w 0x32b456488488c3f 0x187c83b8f731bf2 0x1cfc314461f90b2 0x203c01988630922) (w 0x3ab43da8a771602 0x2d7c373885310c2 0x15f4426861720e2 0x5d45f8885910ae)) (q (w 0x2440f981ab109e 0x32aa30bccad1092 0x50431a462985be 0x214442190770c2e) (w 0x185e30f88590cb2 0x42146d98f5b1ebd 0x214442686171906 0x22448646358cb2))))) (q (q (q (q (w 0x2244bf465b904e 0x8244da4667907e 0x3f7a337c8a9107e 0x2ca341c59b1722) (w 0x7c40f98e0f004e 0x10240d386648d1f 0x15445a646959f32 0x173234ec8d11d1e)) (q (w 0x1a963009137107a 0x113235fc4a90909 0x7ca369c8f91fda 0x1ff236fcb9f0366) (w 0x1ba629e86e78d62 0x36a41f483eb0b5d 0x1c63343e99a0e 0x2a5c1f5cfcd11de))) (q (q (w 0x14fc1f546eb956a 0x3d2389ca9907d7 0x1c4c0fe83eb0b32 0x29641798acf113e) (w 0x6a40c782248b33 0x227c2cc86ea8e27 0x166652c82f3159e 0x2122375c65910a1)) (q (w 0xb7c69447258436 0x93e12783de8e57 0x17962f280891a19 0x1cce15182a11985) (w 0x1cd641082031039 0x1cd410c82071089 0x1cde32d8f6e8e6b 0x1d060c6838f06f5)))) (q (q (q (w 0x1d662498a711a15 0xa3b0c1ff1711 0x1a6400144db89b6 0x1a1e34380028d33) (w 0x1a822e7c5cf0005 0x19cc2e646a18ce6 0x1a1634280028b9b 0x138a33fc67f0005)) (q (w 0x135400144e38ce6 0x136626c800289ab 0xa272c67309c9 0x1a0400144df89be) (w 0x1bce33986f28d03 0x2e4a34bc6970005 0x19cc66c47638ce6 0x1da660d80028ecb))) (q (q (w 0x340a3b5cc810005 0x19cc69e477d8ce6 0x1e2e3398d008f03 0xa3c6cd250005) (w 0x19cc7ab479d940e 0x1eae33989928f47 0x274a3e3c6732091 0x19cc13247cf8ce6)) (q (w 0x1f464fd800284cb 0x339a3f0ca390005 0x2d5400147e38ce6 0x1fee3398f768fdf) (w 0xa003c0070005 0x22bc001418f831e 0x20363398bdc8fff 0x1a8a40bcd6b0005))))))) (q (q (q (q (q (q (w 0x395400146a38ce6 0x20b641e8002903f 0x23b2278c4f10005 0x19cc525482f8ce6) (w 0x3ee33980fa906b 0x199241bcd890005 0xc4400146658ce6 0x9ae13580028623)) (q (w 0xa37ac6f50005 0x2c8400142e785ce 0x40e3398102907b 0xa02043c0870005) (w 0x3f8c00142818ce6 0xc4e18980029087 0xa305c60b0005 0x19cc03841a7834e))) (q (q (w 0xfae1f5800280e3 0xa339c7130005 0x3fc400145998b32 0x1c4e6f88c668007) (w 0x26dc46a838f0e39 0x363c49748459362 0x212e35b89ad02aa 0x24bc6048e6910f9)) (q (w 0xd5437a8d8f11aa 0xf0a42ac2cb1096 0xc46ff485d8152 0x2a40a1800b0c06) (w 0xfe617083f88063 0x1e3a301c23d161d 0x36bc459478f8d6e 0x217e018875b1be6)))) (q (q (q (w 0x2b2c00e840f1cc9 0x16e431987bf202a 0x244448e891b1246 0x242c4588913121a) (w 0x369200ec6af0d66 0x363c42f80310d66 0x160c1c98fe48063 0xb54008485f8306)) (q (w 0x1a4492488185b6 0x29f43f8488b8062 0x28c1428d948fe3 0x7b449242858012) (w 0x14fc302489f8062 0x21d468a851f041a 0x39244158e690202 0x18160f881f5013a))) (q (q (w 0x20ac171830722dd 0x214443a8b5f041a 0x1d6c0328453035a 0x188409e80a31e22) (w 0x2494445889f0c0a 0x18446e346058062 0x3a3c0d38cfc9117 0x12459180d50606)) (q (w 0x341c0ba8b450586 0x15c03184531d0a 0x21f404e8df91612 0xd2c10e887f0f7a) (w 0x4574445820f2246 0x50c09e81410062 0x86417b80148607 0x50c1818f111bea))))) (q (q (q (q (w 0xe7442442f78282 0x32ac10c88cb05f6 0x437c4668239046e 0x274734861b1cda) (w 0x39b217dc0a90146 0x14fc28f8101220e 0xbec68a91230c22 0x7d404e80a30152)) (q (w 0x1f2217bc2f703e2 0x2af42db82c32192 0xc0e0318a0c85f7 0xb847698dc31c99) (w 0x44c0ee46118012 0x384415785ac8227 0x1944424c7fb0c37 0xa7c143904d0b9a))) (q (q (w 0x198c2fa487f8c4a 0x348c3d9488b9dfe 0x1fec3008bcb1872 0x178c323888b055e) (w 0xa7c143904d0b9a 0x222e43f87010c4a 0x2e545ec86b30cb5 0x296c3988e27113f)) (q (w 0xc0c06b8abf0cae 0xcbc29284b30a2e 0x1b5c36a82b31832 0x2431885e30be6) (w 0x1b8c02f805900c6 0x3aec56387010e0e 0xa1c157904d0b9a 0x21fc3828c27053e)))) (q (q (q (w 0x18944458ef708c6 0x2434605900881af 0x1d6c0a244b38d66 0x31d43b285230a8a) (w 0x138c031800901ae 0x1b8c4458ef707ce 0xa7c143800f10fe 0x12d206bc07d0c4a)) (q (w 0x12d643f87070bc6 0x12cc29290131d15 0x309c25a875b18e6 0x2b1c06b85f51ca2) (w 0x179c2e686311d76 0x1640318009209a 0x1c14383829f050e 0x3bdc1f384e308c6))) (q (q (w 0x21fc37186251116 0x1fea06bc7fb001e 0x1c1c2f183cd1832 0x41342e685f5055e) (w 0x12ce312829f050e 0x1cc452d8703113d 0x191c23180db18e6 0x2e9c5e38d23157e)) (q (w 0xacc2928d270a7a 0xcbc18187fb0daa 0x1c14371805f00b2 0x2f4c6ce85f30e02) (w 0xabc259800f0bc6 0x1c1c2e6904d0bea 0x18c312829f050e 0xc0e43f80d70bf6)))))) (q (q (q (q (q (w 0x17ec18186d70ff5 0x43e443f870101ae 0x1734424828881af 0xa2c3728651209a) (w 0x35e14f862501ae 0xc0e06b817920ad 0x2244259c4c9183d 0x104a25acabf0a46)) (q (w 0x132461585650b82 0x1a2429286cc8827 0x12d420986870a36 0x187418687df0f6e) (w 0x28b40c8843310e2 0x41845218a9520b6 0xd540bc8d8f0d5a 0x3b4c63a85ed001e))) (q (q (w 0x9cc31885fb0cc6 0x18c3288655050e 0x118c6c7828b00b2 0x189414f8355163e) (w 0xc36403830301ae 0x418482d8a371585 0xc3472682c305c2 0x19446c782870ef2)) (q (w 0x35c14f862506aa 0x290c6668a94861b 0x18c4186881b0827 0x28c4181862504e6) (w 0xe1c1c789008607 0x104c40d880f0df2 0x1ab4830905b0d86 0x363c14382730c62)))) (q (q (q (w 0xa7c31283550ca2 0x415c06b8303068a 0x2482181c0d702f2 0x1944181893d0066) (w 0x363c1aa829f0c4a 0x1fdc1f9430381ae 0x3b52186c6011df6 0x244c1618827043e)) (q (w 0x247c4848eff1b36 0xc3430882531546 0x246c486819110e2 0x9cc2f180331246) (w 0x16403180090caa 0x1a641f0828b00be 0x363c1438aab158e 0x19441818b1f08c6))) (q (q (w 0x189406b829f06aa 0x1154613892e861b 0x149417182b30106 0x16b477d84330d72) (w 0x24a449f8907031e 0x178c1869165126e 0x2aac56386990caa 0x2c7c2318d8f050e)) (q (w 0xa7c1aa86510606 0x2442041c62501ae 0x1944041892d0066 0x35c6c7817906aa) (w 0x363a041c29f0c4a 0x127c644828b209a 0xa7c3128083163e 0xad430d87aa81af))))) (q (q (q (q (w 0x1bc46c785cd01ae 0x127c644828b0512 0x20c14f8625163e 0xd545af807c81af) (w 0xa2c041862700be 0x189414f80d70dca 0x1c3c55d87ce831f 0x189c004805f031e)) (q (w 0x1b941aa86470516 0xa7c31285e301ae 0x322414540d78106 0x3bdc32884630dca) (w 0x189414f808301ae 0x36fc0da81da8107 0x1b843728fe881af 0x143c2918454831f))) (q (q (w 0xa1e08f84c907de 0xa26371835b1221 0x196214fc64d0775 0xa7c43842b5843a) (w 0x32b4465429f9afe 0xc362488bee8607 0x244a1ddc6b3120d 0x1acc48e43f38d66)) (q (w 0x2474873890c8827 0x7fc45144639236 0x18a41ef44b59106 0x7cc0a081b300c6) (w 0xfc437186e503ea 0xd52287d0771ee6 0x147c2a285ad8ff6 0x7c402e81b30202)))) (q (q (q (w 0x1b8c3728a53027a 0x7fc448807d0a1e 0x143e372835510e2 0x22ca2f1d0cd1b9d) (w 0x209c7348fbf195a 0x1846102821b1122 0x1f230ec5e31099 0xec41e7861d0c22)) (q (w 0x143e1aa86e50a1e 0x3efc7128ef5121d 0x325c41388710c23 0x242410f82b5042e) (w 0xdb2287c5b10a1e 0x7a230ecd7f153e 0x10148264625811a 0x18c437c46278a46))) (q (q (w 0x32fc37889108c53 0x33bc3df867714ee 0x248c1cc85891c52 0x2f3c43885250dca) (w 0x244c01888910a8a 0x4132326c7fb0a7a 0x19561cc858917b6 0xaf4378807f1ac1)) (q (w 0x37046bf827b05a6 0x41343e487a3143a 0x242437289231c52 0x2f3c43885250c9a) (w 0x244c01888910a8a 0x209a13dc7fb0a7a 0xf7a326c20d176a 0x1b8c488427b84f6)))))))) (q (q (q (q (w 0x4172331c8710afa 0xa22086c17b021a 0x2244194890d21aa 0x20ec1e2891d021a) (w 0xb0c3c18a1d0e86 0x331c3e4904d0d5e 0x151442686630b6e 0xe3429282170ff6)) (q (w 0xf9c13d890710e2 0x1fea086c6e11236 0x19de48986638a7a 0x43649183df021a) (w 0x1b0e48b8d230ff5 0xb1c5a881810441 0x1c84552837906f6 0x1f043468679123a))) (q (q (w 0x33bc12c86550f92 0x30446ad87fb1c52 0x149448a82170b12 0x9ec4838871071a) (w 0x43633b86c3021a 0x38a20c0c3e12145 0x1b8c49183931e92 0x84413d89070a4a)) (q (w 0x246c43886631226 0x20ec17091368443 0x3b4471f46558e12 0x3ad4304801f0232) (w 0x2fdc85281f701f6 0x24345f1892307fe 0x361486a84c9189a 0x195448e82211222)))) (q (q (q (w 0x241c292891b0b9a 0x244c108814b04f6 0x245c69188710cc6 0x43448487fb0a6e) (w 0x1b8400fc6af209a 0x436376891081f7 0x1c8453b8aa5115a 0x38a43e487bf0f82)) (q (w 0x84400f80fb1246 0x9ec48388710a4a 0x1fea00fc6631226 0x7c42680fb8a8a) (w 0xc3c413401f8dce 0x7de16c88e68233 0x318a110c6e90ff5 0x373213dc3ed08ca))) (q (q (w 0x14d427f8e0f0186 0x7cc0f8827b07ce 0x66c2c98ba30b8a 0x198e0b280d48cab) (w 0x22ca07dc0fb0dcd 0x77c2e6807317fe 0x19de6db83370dde 0x5d45458c511219)) (q (w 0x77c0ec845f08ca 0x24744538f4083b3 0x19dc0ec832f1df6 0x2874491882707be) (w 0xeccdc11212 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1013428126544494616),(1,1121515066619011186),(3,995415378846400626),(6,1026919682631073927),(8,1026919682631073931),(9,1026919682631073939),(10,657604719695413264),(11,309512515282083774287235506190),(12,136904298914000),(14,41875550224953372672536278514409275424),(15,119307481538614),(16,127242025229758921382625287),(20,1035924683063902376),(21,118761685377159),(24,118210050777247),(25,16173719607),(26,118208171499662),(27,132506252345520),(30,7969898747490334834823),(33,524949448326762068645235622033),(34,9335065932722179743897),(38,2535548817783202240660741470543901),(39,128102769434758),(40,34458075608697675058839570),(41,6368939089060312379133258705018920),(42,977368534273679392),(52,788217349924118560),(54,6494033124102673408139),(56,5050914270538354700687120524247155),(61,7121258451406152687760),(62,14362820723),(65,1941675),(66,7890565457472423925014783756255249),(67,9187564043225575850098),(71,193138594659002634868287946758),(77,1040445877024596103),(90,1121528813870080169),(91,309517350985362219609727647761),(93,12986944727088460570656),(94,1121528814205984944),(97,564566249851293671611146838159),(99,114910240563337),(107,544759510679549846363074297994),(113,9187523502581048737944),(116,52174511276858908223245567086349860904),(117,37781330205429360616488985),(119,127242468005662085500534803),(122,14362001441),(125,14563876979),(129,116010557792371),(131,70424098393610353373347857),(132,279803768244540444497489870862),(134,15771320374),(135,8855486620552029077654),(137,66497856869814173953056908),(140,9335079445717399814160),(142,995394484165582994),(147,117658348617751),(148,8117490736470296862868),(154,9150553421901131235448),(166,27808651527870649867649038),(168,37781108803955435071840270),(169,136129065463146919049809389030130734678022),(170,1121528813869031479),(187,9335174030110903435477),(188,1794162),(191,1135030266232520905),(192,1117015867454496920),(194,117570471193471488694116358),(196,117570471175457090184601610),(199,1139507474493440166),(200,37782879876059936313393181),(201,1008889889078911009),(210,707150362641645626),(211,68917073748280761432785010),(212,1121528813870252205),(215,544759510679549846363074363538),(216,1026944424327389391),(220,102815008792726),(221,1794103),(222,981868287690530839),(228,66800826086393288456257672),(236,1459358512434965566815300989468630657762596236134383811690260649476127),(246,15435522103),(251,106114751733814),(272,15101272179),(273,2028404386284037923462673126735878),(274,75264524642111064458494120),(275,91819019944070),(276,94018043199622),(277,86441553675610017862246425),(278,124804368777350),(282,14905419600110310195234),(283,92918531571846),(284,95117554827398),(285,99515601338502),(292,194621209362531),(293,8892371099301170503857),(295,15503515783),(296,86745039536134485736423450),(297,126455112851590),(298,126455515504774),(302,297137347494716231541116469282),(306,74962256293718162583183475),(309,571996912696964135681015406706),(312,864777999537848353),(316,94911671576630320557146122),(317,4624934147330646503386432945733784),(319,8671005639326553186472),(320,69823878811473873017741427),(321,15772115115),(322,1058472368014614667),(323,102260152000535),(324,2072666),(325,1053944578930204810),(327,9150621011632421322785),(328,111234457600773039487164461),(329,64475265903537215234865257122017591328),(331,58034269075629479643316253),(332,1026919682966642856),(334,4624906904185382819165433150668936),(335,626471411917464800592325427228),(341,4624936612328326437093035213947016),(342,61964385023750113577902234),(345,9187505471138766872729),(346,1008889885924794401),(357,1925234),(359,16643448862),(371,5050916747929848845422283735023730),(373,9187564043226247004313),(377,864778000343957537),(378,8855301948225745174700),(379,623986766646973886522093658145),(380,136904768684149),(381,29079742750146929419105613692732178458),(385,67707778714523543723393120),(387,1925175),(389,7708108006276379231926934898696224),(390,34155733468823776722993184),(391,1139536065151049873),(392,616563963369107839632469803122),(393,596756620582909862167413710962),(394,75264487699076176057335889),(395,66498631664601462463430801),(396,8412584596254762442899),(398,6775032974612055878588697816588305),(399,1085463729074856075),(400,517249969341432039186687935647780430217282),(401,128150416794022560659816468),(403,69823399137573463825432678),(404,571993890308614609263431770214),(417,4685546137609459657244784793755707),(422,8265069192108837552161),(423,136352327991353),(425,539789010548616072404778049552),(426,2072690),(427,136905372475561),(428,264946977058585738679398121486),(429,2072631),(437,616564264862611905650470617239),(439,124827457421761645696909391),(441,136351858401432),(443,8265123235304366096417),(458,68010047157495888950247560),(459,309512515282083773737479692314),(462,1085492869622636697),(476,9297870661063897899023),(477,12483190842),(480,58337533795945429102469178),(481,118208171458695),(494,9187564044323611082927),(495,174),(498,118210990121095),(500,76170628652453336196546705),(501,8412728725735482728562),(504,10671497359),(505,15033327712),(506,12027736550504451858438),(508,9298244509315624296623),(515,65894353330339971014918343),(516,569521335145023207765188395208),(520,309514329630138465305336471574),(521,16107069552),(524,1349348909589096857882681025443643410027397137),(525,8412728729037709107342),(526,9335065929973400707224),(528,63173790476715710720688274),(532,68916926097749931902288020),(533,72846082531392026856136735),(534,65289669010057027776749704),(538,57491443542417847953778846112267059206),(539,12765628834200420605963),(540,123709487775768),(550,1121521666642116753),(552,123708548259985),(553,96768768565387),(554,14362820694),(555,8117283551094550700171),(558,596757829619378413292138127536),(561,827016490425814922734827257910),(574,75264524642109966758838415),(576,1121528812863619241),(583,8276094665860160089353458796740640),(594,8892357582454437519499),(595,1026937277300465809),(601,104579868404599722252656671),(602,8633787881006215995425),(604,1121520015226773657),(606,118211392823431),(609,1085492869623144601),(610,1008923428546789520),(613,309514329630174497402702397472),(616,12470512451469814947858),(618,118211795902578),(620,120410819158130),(621,120410953375858),(623,118211661160562),(625,981901281160478835),(626,981902380672106611),(627,34155733468823776454246414),(628,12765709902292852555850),(629,7707909931336695836263705259753531),(630,1121528813669064923),(631,66801121355896757796577416),(632,5111783787106199814656589785342066),(638,1135043461982658740),(642,73752592536779443454320793),(644,842269349196734603),(645,29319845736439718850330655),(647,139094730915873),(648,12322933991431280402446),(654,7969961829224621981831),(659,9150301215920327696438),(665,2434136767347830231678982132613144),(676,1058448728514551943),(677,9187491975182284341302),(681,1121521666105114777),(683,75264524642109967228846253),(684,9150598488137800417432),(685,136905372598441),(689,1058459725174530187),(692,4888575735318684794046332956573725),(694,1085494517749383337),(695,8634058125027579117706),(696,75264524651106718908276895),(709,309519165923793816569373777949),(712,972877035583225992),(714,1026942225773822109),(716,864778000343646241),(718,9731956875),(721,1139536064882999453),(725,8634058125027579355278),(726,2072824),(729,1085495067505336465),(734,15436218384),(735,8892267506061763010702),(741,1085495067438080145),(742,15705333875),(743,129208120270962),(744,15705358563),(745,623994324020014191021168885930),(746,9335151503315935133873),(747,3579064710499651502097),(748,29319845682389374684241934),(749,1058469621383405766),(750,712762),(753,869296443445420086),(754,264946674421302464850335809553),(756,10671595659),(757,465519862299957406928664150155),(763,1058472919313989746),(766,1013429227599626264),(767,13282196222757367775272),(769,9298244509315087335593),(770,76170259600460679507083319),(773,1035949424625729650),(774,1040450275608494287),(775,9150634525732053311656),(776,716158662683533366),(777,9150296712871999447073),(778,1117024664621220008),(779,67707778701016043375304728),(781,623997044324487282064853688491),(782,76473708508950754093236278),(783,8265127751547974066200),(784,7932964730244871307328),(785,132502762373262),(786,10551893411576601034759),(787,968389378673008755),(788,1711498158918238268),(791,27808651527885493341773846),(794,8265109702514378547224),(795,7932816110357723619352),(796,117269494288334069109948482),(797,123314123386405014953541657),(798,307042076882487431396084695084),(799,29319845722925073020043334),(800,9335174030110903435433),(802,1292583126337929242),(805,7018337715373481954060030478090332),(806,68010194843982935919665177),(807,9298240007368015487118),(808,1135039063399415980),(809,1080994218401956012),(810,68917073739274658333827224),(811,7932964729695451136033),(812,1008889883777048600),(813,927820691699654671),(817,65591900248760962237186188),(818,623997044324473769616368795763),(819,9150512881256066441231),(820,106115221545105),(823,9150593953747551846433),(824,13892837519),(825,616566985868173859837609050226),(829,517286689366230118061172669833153459150879),(831,16443531378),(832,16443400306),(833,9187564041576979865757),(834,15235440754),(835,1099002567986659442),(837,309521584070576447957808676896),(839,64685132191654785854931088),(840,15436873824),(841,113811198828691),(842,41875732783971268429745876967517438152),(843,136905641074802),(844,136905640812658),(846,616563056637827103821321609356),(848,1117027411990839411),(849,1135041810433212531),(850,623997044324487282062639145134),(861,14352107383980324208694),(863,1085491219147604110),(868,16913318012),(869,1020099166546597742856454406176),(873,1139547610225057937),(877,8412526041763293757582),(879,8043618173089699971210),(883,1753203),(885,1008911879848075288),(889,1135035763589070963),(890,123153624744032),(891,123709555286161),(895,8458074324795364698291946002014234),(897,8043618172539943247899),(900,139104932995265),(902,14351864145614343323654),(904,14499438098204019736582),(905,1026944424796692625),(906,14315123789751604543522),(907,14942159955973048975366),(908,15089733908562725388294),(909,123616834470152191827386402),(910,34156139261156903793131568),(911,64985629549024475609833505),(912,3547451),(913,571966081251154743316013768764),(914,45944568216195854193926161),(915,1121528813870317752),(916,113810125045910),(917,1121502421832638609),(918,9298167906338033598497),(919,13892706443),(920,39881586512057762335909090680954421278),(921,66498742309037108775592088),(922,711652313672458273),(923,827014676003788606187160125471),(924,139103322177693),(925,702640713217089569),(926,1035945575932190859),(927,940945658153299779342303985744),(928,94905288935630121780789279),(929,3547421),(930,3023135),(934,1121530462063755417),(935,1950141653927059470),(936,7637740259473471168566),(937,14499591248083033849922),(938,14462787848422581518390),(939,15053083658781287170102),(940,29319845682366284872990737),(941,96217939001483),(942,1139536065151565969),(944,309519165923789306921090277405),(945,9298280537014675341427),(946,8043753311868605218931),(947,3187015),(948,9187564043225643262066),(949,9187564043226247241842),(950,3383611),(951,3416379),(953,10671571089),(954,3350845),(955,711649014735487006),(958,8523377665534265466995),(960,1135044009322422387),(961,3547457),(962,3219811),(963,1026944424864219289),(964,15705227370),(965,981902930294153331),(966,614090803705735665615608791154),(967,1035908187906162743),(968,15052993570294320398402),(969,27506087995559712257204238),(970,4564076983260720467581598351704078),(971,2072806),(972,126455246864518),(973,86446239720617418101612566),(974,71032952232058840738758770),(976,3481935),(977,9298280536463375671411),(979,70730646931628243079741599),(980,14056981969858187427872),(983,114857140170669537115316284),(984,106694824587215559564427344),(985,8560329705974331482318),(989,8412584596254762442891),(990,702641815480746012),(994,3023201),(995,1026919682631073907),(997,1053922586415644778),(998,2842959),(1000,75264487744117670493724786),(1003,13577312604387052888081),(1004,15705358442),(1005,3416427),(1006,2974043),(1008,74961739721824905826025586),(1009,981902925864427635),(1010,12953460909),(1011,851277098341736590),(1015,68917073721255864999002226),(1016,37782326473739374294351901),(1017,120407194837134),(1019,136904768463029),(1020,113813212414094),(1021,2031731),(1022,1753174),(1023,972895727683526770),(1024,309520072839559989372977274906),(1025,9187577558973267247304),(1026,11806208973589243486237),(1028,309519165923766794971609792538),(1029,10551947467966604615705),(1030,76171514199764863649734771),(1032,1878069771338743868),(1033,34156139261156903793066016),(1034,8855491084563197567006),(1035,1121515067424546930),(1039,1058473471284396146),(1041,127008761004201),(1042,9187564043225576104141),(1046,1121523863517569138),(1047,981904029939548275),(1050,1103501769634365555),(1051,121510464962674),(1052,136903694753961),(1053,1121528813870227632),(1054,968391028141899890),(1057,71032915262005098922950770),(1058,41875550224953368170963243486224515120),(1061,9187564039370506502199),(1066,41376765160919001636205379462625837111),(1070,118209245339783),(1071,940939013525403961419945697309),(1074,8301958157414907936913),(1078,24181431311140196295327758),(1079,104576695564619044209549341),(1084,12987016787981637378080),(1085,8265109706363475542112),(1088,8412526042863006523531),(1091,58337570689430827004280978),(1094,23879015370781403396653070),(1095,8486479672687237652682),(1100,12765583798203610259485),(1110,940939013525403965817992208413),(1113,80273610948662),(1115,837749804301860922),(1116,8634085138376321482785),(1117,864771402066083904),(1120,65289927295974515405848711),(1123,981864992377716826),(1125,1008886590141939808),(1129,240188176272882659873069162527),(1130,9298240005718076661856),(1131,10671480967),(1132,136902151102633),(1133,111230030769548350676860982),(1134,70730683825120790760251596),(1136,8634058125577939419334),(1137,8855419053355559501905),(1138,1135006073687965820),(1140,104580053358461655569883162),(1141,1026942225639629000),(1144,995409880751382726),(1149,8892375604000712237256),(1150,1058460275534569670),(1151,1085492868750647503),(1154,8523368657784717525126),(1159,716158662482116662),(1173,1049465168827113642),(1181,136904298848457),(1186,39881586497198852799296118438804840474),(1189,13892722831),(1193,932350686586437665),(1203,8855419042361449373723),(1214,1008911880251703329),(1219,37783174879836731571675161),(1221,1753209),(1224,1012669107979486760398422941730),(1226,16913186940),(1230,15436824666),(1233,4198949041531298524770264944992278),(1241,2398324453952106733582),(1247,106114617516185),(1249,6774948801943641015287354764525582),(1256,16108011632),(1258,9150666051479267909830),(1261,34155069282443883503108113),(1268,2535585955985303143781221217329166),(1271,240188176272918688670088126495),(1272,12322934001327489499206),(1273,125359158403281),(1274,1121521666641600657),(1275,3383583),(1276,309512515282083774287235506198),(1278,12802603372845937917984),(1279,1139547610225057999),(1280,10551947470165694996502),(1281,1292568830941724704),(1282,8264979067335235330075),(1284,1026940026482163865),(1285,12986944725439260139551),(1287,8855148803293056737310),(1289,972895730972352647),(1290,8523368657784717566090),(1291,8412692695292820635790),(1292,106114617548942),(1293,8412670174545636294795),(1294,3547423),(1295,139101174407321),(1296,8412683683694915035271),(1297,10551947470165694996494),(1298,86441775180659589822799886),(1300,1121528813870399686),(1301,2031703),(1302,2031830),(1303,1884281),(1304,2031846),(1305,1008911880251637793),(1309,14020088512500382261301),(1311,80273879416966),(1312,10551974489564368805902),(1313,16644915306),(1315,309514328670813196232205615135),(1316,8523422700980246069390),(1318,123709018415257),(1319,3121505),(1320,132506252411087),(1321,118208171548814),(1322,118208171557017),(1323,9298167939323516395550),(1324,1008911880251736097),(1325,1080987069696835665),(1326,113811198828698),(1327,37782879903088132489469969),(1328,8302003194510626160776),(1330,716152614698401846),(1332,3514721),(1333,102815814008966),(1334,1445708812874547232),(1336,1292586425543950368),(1337,1085494517279613073),(1338,7969961800084342595720),(1339,3383643),(1340,2892123),(1341,9335043399328464011404),(1344,1134987379708313724),(1345,6862904954082770862138),(1346,9298028310144627409052),(1347,8412728729038447321295),(1348,1085495067505189009),(1349,1040449725382910154),(1350,1139536065151606984),(1352,1008893737302753358),(1353,932332544376094855),(1354,16644685902),(1355,14362869824),(1356,14362591262),(1357,68915892971990466314748043),(1358,106114617548957),(1359,139101174358189),(1360,279803768724232379098615513114),(1361,1884374),(1362,3416445),(1363,9335079445721964552407),(1364,136354475982944),(1366,113810125045899),(1367,1135013221050491004),(1368,113811266027679),(1369,14315123807345938333762),(1370,15101272217),(1371,14630674522),(1372,87421711753363),(1376,9731956871),(1377,16644571200),(1378,16644833376),(1381,3383631),(1383,864778000343892001),(1384,11812552846),(1385,3416411),(1386,86447346399161059162128475),(1387,9298280537558256320614),(1388,12765664863547799822362),(1391,842260551895662620),(1392,24181431293125797785845777),(1393,594281946773462707135102500895),(1394,9298244509318241820880),(1395,132504104575133),(1396,8154433764214355206280),(1401,70730278001249820706267283),(1402,118211795427475),(1403,136354878177310),(1406,1013423729169129617),(1407,72543814295617704243101838),(1408,3481969),(1409,1135030266030686301),(1410,76171182131349388753494155),(1411,1080987070167130256),(1413,70730204160228680669446282),(1414,111225787599529900205940815),(1416,136352328261805),(1417,7084382987553988771984),(1419,8412584594056007590023),(1420,9298010295746184970396),(1421,120407194837142),(1422,1026944424864243865),(1427,106115355795602),(1428,113810863284273),(1429,76171514199766513923891408),(1430,55616786497414924738887814),(1431,3121521),(1432,114363102060679),(1433,8633913992245169733770),(1434,12953395353),(1436,76171218835662161023672476),(1437,837705268711596057),(1439,37782916774041237999403034),(1440,113810125013127),(1441,1058466322848465038),(1443,282280555275775397087943393298),(1445,7637740263871517638790),(1448,14020088508102268911676),(1449,12953460905),(1453,1013428127551529110),(1454,13577366650333239574576),(1455,1040449725315760270),(1456,869293696007716880),(1457,1026944424931451080),(1458,7084252354570109820987),(1461,8412728721887192031373),(1462,1117015867454570701),(1464,1103507267595632840),(1465,1026944424662982860),(1467,1121521666642092236),(1469,9335169500119573962904),(1471,8117274542246028517515),(1472,123709488234649),(1474,932356186829086879),(1475,12953493680),(1477,7121222421509420777611),(1478,309519165923789306371334471709),(1479,1116998823077904536),(1480,1085492869623087313),(1482,38884462676264130927647717288361721888),(1484,15101264077),(1485,1117016417008984216),(1488,12953518253),(1489,15101296841),(1490,1121528813669064924),(1491,119310837670039),(1495,3579078226246335963158),(1496,27808651491856696322809878),(1498,123709823754385),(1499,127007620407462),(1500,1292566082363932698),(1501,1121520016703504534),(1502,6490925728341436600939762757861424),(1503,73752592532275843088703636),(1504,1085497268139204777),(1506,13356005721448725102666),(1509,1121528813870252208),(1510,1026944424662892697),(1512,127008761372807),(1514,102815948218510),(1515,29319698112917294823981078),(1516,29319698112917294823981070),(1517,5050916748228279694518374927663136),(1519,711654513233231905),(1520,343044507118220237439298888728319677956126),(1521,1040449725517127830),(1522,12765709902292852490266),(1523,1121523314097250473),(1529,13577312604388730871887),(1530,1058459725174284427),(1531,1044962122311327951),(1532,113812742332555),(1534,12987052816778052313120),(1535,1040455773166362759),(1537,139101174431901),(1538,106390084321065885076029457),(1539,1026942225236975816),(1540,4612172457219889520669),(1542,71334740861516985543000203),(1543,1139547609419489461),(1550,7379494858986439647366),(1551,104576031409769848825667615),(1553,8043618172539877081231),(1554,616567892894588977933727752392),(1555,1121520017039089872),(1556,1562802403186180128),(1557,119861331779735),(1558,851277098341736614),(1559,1040445326933483655),(1560,1040449725315375251),(1562,981886983818403975),(1563,927828394523099279),(1564,1121530463808970968),(1565,7600900817820719300686),(1569,16643940406),(1570,12765561280205473407007),(1571,279794095989244148338743451662),(1572,15101239504),(1573,1040450275608510671),(1574,4612203982417885093917),(1575,1121528814205984976),(1576,10551893412126692425745),(1578,9298212975317508284491),(1579,8117274542246028501131),(1580,990879339733221515),(1584,12765561280206010277919),(1585,66498742214450520209424524),(1586,1026944424528289937),(1587,1026944424863801489),(1588,1121523315305160857),(1589,1441249191900184608),(1590,126453636219014),(1592,1950076232918024206),(1593,554663635604325655665584472097),(1595,34155069322960886986653713),(1596,1558330689328922698),(1597,9150593972440189042721),(1598,37783101309053012942479389),(1599,1040449725516537879),(1603,10671538321),(1604,114363102224523),(1606,9187505493132019638479),(1607,309519165923766794971811274812),(1608,1121523865262686420),(1611,1008893182312103969),(1612,95668787273871),(1613,4612208486017445355549),(1614,1860037229746470938),(1615,9298140911124588765262),(1616,14020088512500852293692),(1617,19647258430245742634549270),(1618,34155991763780352463994912),(1620,4543735157975533664551676160458777),(1622,118208171483271),(1624,1878069771875745852),(1625,132504104689837),(1626,13577366650333239771216),(1627,75264524642109967228846280),(1628,12953460881),(1629,136903694131257),(1630,34155991687204313848217632),(1632,1121530463204581529),(1633,66498742345067553988214924),(1634,118211594018951),(1637,827042477460455760500823244872),(1639,972895731106177177),(1641,14020088509751939129436),(1642,118761684885575),(1643,1135009371148263485),(1646,1558361475721682970),(1647,282280554205729115229634494482),(1648,132504104698001),(1649,1121523315976626377),(1650,27808651491857247890653213),(1652,113808983597131),(1653,716157013416091783),(1656,37783396411922745173442592),(1657,127008761258150),(1658,1040450275608019079),(1659,29319845686869884500394006),(1660,1085492869623152852),(1661,37782916774043986778521632),(1663,1085492869623152855),(1666,9298244509318174605513),(1668,9187523509178924015769),(1669,10551893412126692392977),(1671,8523382168583667310797),(1672,1085491219147350155),(1673,1085492868750647441),(1674,1008911880117420065),(1675,1040450275608092807),(1676,9187564043226314031272),(1677,1121523315238314134),(1679,5050916748228279694518374927654944),(1680,8855365002463449587776),(1681,1121521666105204940),(1683,8560329705974532849870),(1684,136902151110809),(1685,8855274878243026100282),(1688,87421443186823),(1689,136902151209113),(1690,1121523865061171353),(1691,11806479192865622130720),(1692,8264929567876005888033),(1693,11806479192865622065184),(1695,12550651934),(1696,8154433775209471484040),(1697,116009685147786),(1698,5050854819189338533401534304747552),(1699,5050854819189338528897934677377056),(1701,113809252540446),(1703,5682236721587380559901),(1704,9298244509318174679241),(1705,87420906364982),(1706,16644694215),(1707,87421510361142),(1708,716158662817660982),(1711,981886976972283931),(1713,1085463728135282833),(1714,309514329630138468605683433504),(1715,579421832554398342737652990090),(1718,8412683685340961161351),(1719,12987485177736650776608),(1720,309519165923712737481087778833),(1721,8523368657784785199302),(1722,123615100291544634567647238),(1723,114859759342597481028821024),(1724,122407096840658888262115334),(1725,1026944424931295389),(1726,11806208973589042167833),(1727,98967590600758),(1729,8265123242997524987979),(1733,1085463728873414798),(1734,9298280541962477576307),(1735,1532018),(1736,932356186829086859),(1737,981904030141407378),(1738,1035924132972314758),(1739,896312544523829383),(1743,102815008792718),(1744,936862535235526815),(1748,123709823770769),(1749,106114684625049),(1750,106114214731921),(1751,1531959),(1752,106115020071065),(1753,106114483200145),(1754,106114751537206),(1755,990894734506696851),(1757,7674741834561635860620),(1758,869298643206905910),(1760,136902151200949),(1762,932325396946477110),(1764,8264843959344669401113),(1765,869298644482064438),(1766,66498447057536491931697290),(1767,869296444452053046),(1768,8744765601171123798112),(1769,1008893188419747873),(1771,972895730300936330),(1772,7932964726946336424000),(1773,67707778714526292569571424),(1774,1026944424058880157),(1775,70730646787495461475434630),(1776,70730204160225930347012234),(1777,8633913992245169840270),(1779,12885844032),(1783,11476983951),(1785,118210050646163),(1786,968361341193633816),(1787,1040455773166624934),(1789,1121502422704242712),(1790,8523413693780991524998),(1793,125908511481958),(1795,1044962121573064870),(1796,959382729375531144),(1797,127008760782983),(1798,623984651026852626166946341000),(1799,117657945956491),(1800,1121528813870399654),(1801,8412728729037776216221),(1802,8412728729038245978269),(1803,87421241958547),(1804,15436791994),(1805,113813011087499),(1806,1035941726299480203),(1807,15436726350),(1808,13577312602188029632529),(1809,9187491977385200500881),(1810,87421443252359),(1814,14631485530),(1818,8412584591307564245127),(1819,837768498281513018),(1820,96217938993287),(1821,120407194804371),(1823,8412526042313250930856),(1824,6936818043812565958802),(1825,810742502202261534),(1826,16174686353),(1830,9298244509318241452204),(1831,815247750492995727),(1832,8523413693231168536710),(1836,127008760971335),(1837,995415378779332754),(1839,1135026963334570077),(1840,8892375604000980631728),(1841,8486335536606225973407),(1842,12322906976431257542726),(1843,12322906976431257542670),(1844,118208171581587),(1845,1013422628717961364),(1846,788217355763310608),(1847,968370137823658119),(1848,9187505475537685807239),(1850,9187577554024525258919),(1851,9298172442927037055132),(1852,6936818043812565958807),(1855,6789199049178161004692),(1856,851283146326794409),(1859,136902151110825),(1863,1026944424327389329),(1864,96768768532615),(1866,12987016787981905813536),(1867,1053944579802652841),(1868,7969898747490334834833),(1871,10604142622),(1873,8892357587952868196564),(1874,15436333086),(1876,9335174027362191507637),(1878,12765628834750780792858),(1881,16174686381),(1882,131957033476281),(1883,9298140884736309698590),(1885,1121523315976298665),(1887,39216688545572550453213186462703657100),(1888,1013423729169260689),(1889,118761685573767),(1892,1080981022584717456),(1896,1139516820946280621),(1897,96768768655499),(1899,7121294485151041167390),(1902,9187347845151808798750),(1904,128104850071694),(1906,9298280541963685331113),(1908,1085473625149415478),(1909,1080977166776803382),(1910,869293696008462390),(1911,8412728728488557338831),(1912,1026944424528707788),(1913,7969822201690302128264),(1914,716156463526002742),(1916,91819892392071),(1917,1121530463808970936),(1918,9298086833846011830353),(1920,37782916841612276182507549),(1923,309519165923789313519502458912),(1924,7084252339176946802713),(1927,87421711663243),(1928,96217939026059),(1932,96217938968721),(1935,7121271967152904314910),(1937,8412584591307564245134),(1941,12765628834200420999194),(1942,9298244509318241714317),(1944,264946977058590268120166260767),(1945,8412728729038313152669),(1947,1026919682631073959),(1950,1116961434917298230),(1951,1121502422705234089),(1953,842241857379213366),(1955,1012654900665982928595003260938),(1957,37783101309053563100954672),(1960,136903225057464),(1962,86869069873182),(1964,1013428676367556761),(1965,136902151151773),(1967,810742502202212376),(1968,1053941280395296874),(1969,1026919682631098536),(1970,927840490828922958),(1974,264946977058585753522872246294),(1975,100953939941839588544659470),(1976,1008905284121591904),(1977,702645114417979425),(1983,1008893188151312417),(1988,10551803352778528759833),(1989,15771984011),(1991,11806208974138932191257),(1993,1121523315305357481),(1994,9187311814154826997899),(1996,16711983320),(1998,7651278902),(1999,106115489980561),(2001,106115489964177),(2002,132506721984685),(2003,122408351372412926619615298),(2006,222109000056931),(2008,111234162421339913628229664),(2010,6936682921528617214091),(2011,1058442681200550027),(2012,3579078221848289452046),(2013,932341891634380939),(2015,87421711687819),(2017,1121530462734917785),(2018,810742502202245148),(2022,123709555335313),(2025,1026944424595398801),(2026,1026944420635943057),(2028,1121521666642018508),(2029,70729023424464184121835655),(2030,9187505493132288057501),(2031,1121521666642018461),(2041,9298276025712023183453),(2042,136353804320784),(2043,136352327458880),(2044,12550774955),(2045,11812520078),(2046,96768433021074),(2048,11409866894),(2049,1121528813870096557),(2050,15033172055),(2052,1121524407836917814),(2054,16107044951),(2057,1139547609419391129),(2058,34156139369260889183739936),(2059,104576695564622343550132250),(2060,9298140877039728304144),(2061,124526480426531339891343440),(2062,309517351944682983435171766286),(2064,16644276252),(2065,76167713706561583562072155),(2068,8117490716677812420753),(2069,37782510941182860168790047),(2070,118477903405421912725274630),(2071,995412625906122888),(2072,8855491110951476633678),(2074,106114684649625),(2075,7969952807728763314312),(2076,1080962878159519856),(2077,9298212975316300472413),(2081,9335174030110903369933),(2082,53198934853679317580349574),(2085,15435980854),(2086,1884275),(2089,106115288629401),(2091,16644784218),(2092,68915892990005414580166795),(2093,16913465468),(2095,136349105971216),(2096,16644522042),(2097,12987070831177367224352),(2099,106115422855313),(2103,16644964464),(2105,981883686357368922),(2107,711654513232846881),(2109,9150566947541339070491),(2110,810742502202146832),(2111,54408008319310178454085665),(2112,139101174341777),(2114,136902151053457),(2119,76170370100764090078830625),(2120,8855139800492855271457),(2121,940910601039015841510602686524),(2124,869295894763380881),(2125,8043649714780571410522),(2126,9298140900131283918875),(2127,1040450275608486038),(2130,69823878775441777262977166),(2132,9298244509318174482601),(2138,132502560956561),(2143,67706967192906584519057504),(2144,1026944424058912921),(2147,76170370064718250629636177),(2149,584378731421040985658298343599),(2150,12953428125),(2151,118207567044691),(2154,279806791223248854758038175773),(2159,58034896418080613427060769),(2166,8486367051903113371681),(2167,58034269170230913495998497),(2168,7674750842310646415500),(2172,12550758539),(2174,8892357580805170086086),(2178,75264044999738604926918859),(2181,136904567431383),(2186,68917073739273562312286415),(2187,70730683838633239379574991),(2188,309519165923708233881460408337),(2190,702645114417717281),(2191,968370137823649937),(2194,113810125037703),(2197,44131105699797613446176793),(2198,616564265231213465769741877280),(2200,75264524642109967430238414),(2203,76171514199766513923932334),(2206,1026944424595751069),(2207,9335079445721561817292),(2210,963857741633405062),(2212,6862837375893064073265),(2215,76171477090079192420417688),(2217,87421443227783),(2226,15436562490),(2228,10671571083)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2457315 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6840f18c7f1165 0x76403b81db02ea 0x413400f8db7105e 0x1f0c58087c9143a) (w 0x248c3fd8d2320c6 0x244c29286f11222 0x720ecc9170442 0x2a2c18a801d8dde)) (q (w 0x11ac2328077189e 0x7c0ec8cc308be 0x245c691904d0af6 0x1b9449187fb0a6e) (w 0x213435887fd040a 0x88448986f11222 0x2f6c7a1891c83b3 0xe1c1d086fd1212))) (q (q (w 0x2a943fd904d0af6 0x720edd0630f82 0x2a2c48e890d0922 0x7644f9845b0cca) (w 0x1fec691854103b6 0x1b94491857b209a 0x213410286b10ffa 0x245c378891101f6)) (q (w 0x884489801f0a4a 0x36ec291401d9122 0x1fc32d811f0992 0x2a2c5118a0118c2) (w 0x165c22d84691222 0x287453b85451a46 0x1ac43e487bf08aa 0x244c00f85250b6e)))) (q (q (q (w 0x7448388910442 0x3ee48b89f30aea 0x82c4268d331211 0x3ec82641d9840a) (w 0x3bb401f80dc81f7 0x209c0e983a91b7a 0x8240ec884d1212 0x7c07d82050416)) (q (w 0x27cc44882211226 0xf4207dc7fb122e 0x242484281d39b7a 0x27415f41db843a) (w 0x244a332c24d05b6 0x168c54688710422 0x3e7c4734677922e 0x21c4361c3b10d1b))) (q (q (w 0x86c1088909104e 0x2a9c51646cd843a 0x83441386d30dee 0x1b3448985a110e2) (w 0x19de48b884d0cee 0xf4c1e783ab1dd9 0x239a366d0811b9e 0x287c374cd7f153e)) (q (w 0x209c10a8913008a 0x244a022c6770d9a 0x245c10b82130232 0x46402289088233) (w 0x187447340458cee 0x300c6d8836706c6 0x244c33b821f1212 0x187602288710b42))))) (q (q (q (q (w 0x3a62380cd591aad 0x1c04675813b038a 0x7220e2c9170b46 0x3bd20e4cceb012e) (w 0x1c160f780d500d6 0x7144f981c90e01 0x71648b85a30082 0xf3c0e4cdb31b9d)) (q (w 0x71464b89090762 0x21c42d0861d104e 0x2422022c677008a 0x245c1878c970d86) (w 0x168e7128d58838b 0x24220e2c6110389 0x71443881190d9a 0x2ed45b98a2c8233))) (q (q (w 0x244c369875d038b 0x11448b88710422 0x194a308c119109a 0x1c2c0ef86e108d6) (w 0x33847768331065e 0xec48408c0307a2 0x1ce4110835488d7 0x11ac484821d1226)) (q (w 0x184408c884d008a 0xcc40b38b7a8233 0x170c2ea8e6b0da2 0x1a841aa446b8762) (w 0x21346fd8db1053e 0xf8413383b1036e 0x11ac48941b787ce 0x209c02281b70436)))) (q (q (q (w 0xec41e88c030232 0x170c5b885d4836f 0x244a14fc3b11746 0xf440db829f0a1e) (w 0x6de02289170762 0x244c4268ab50e71 0x6dc484821f0432 0x239a0dbc119104e)) (q (w 0x7c1aa429f937e 0x21c410a89130b86 0x11408c8827036e 0x193455a884c808b) (w 0x239a08cc8711732 0x36d46948a2d223e 0x209c0ff8891036f 0x21c4108884d042a))) (q (q (w 0x46608c846b9226 0x574287cf1911cd 0x11340e285c28bab 0x21341088913122e) (w 0x244a0dbc871036e 0x83410a884d0f0e 0x21c448b81b7104e 0x319c41341198232)) (q (w 0x7fc0fd884d1226 0x245c08c889103f2 0x3f0c516411990e2 0x3446e78172836f) (w 0x333c0db41c585ca 0x2f341f684f50a02 0x372228c91708a2 0x2e646da83d302d2)))))) (q (q (q (q (q (w 0x464228846108d2 0x3a1c34e445188d6 0x8840038b9b1b6a 0x163c2348b9907d2) (w 0x464022891707ce 0x200a2c7c45108d6 0x18463fe86b11086 0x22cc30881411c45)) (q (w 0x27404b8c991236 0x24440c186df1012 0x243448e890700da 0x372c6bf8b630a02) (w 0x12dc74784ab0976 0x245c7ec8b771d0e 0x4642ba80451246 0x2e1c2c7845108d6))) (q (q (w 0x1b643883d1070e 0x312435381a71459 0x46402289170b5e 0x1b4490858f08d6) (w 0x163425b80428b5f 0xfa42d7404396c6 0x1b41b983710086 0x11448b83d3170e)) (q (w 0x163c228846b0232 0x31c8a940439b6a 0x171c5748425008e 0x1b625c855106ce) (w 0x21340368a531459 0x11ac0218827041a 0x171a036c8710232 0x209c106884d156a)))) (q (q (q (w 0xdc6438846b0086 0x4dc1b9c13b14c9 0x1142ae8e77205e 0x27cc0368f59018e) (w 0x834426891706e2 0x4642358043104e 0xdcc21043e990e2 0xfa44888b631c76)) (q (w 0x3d640638ae906ba 0xdc44f9806d08d6 0x83442689170232 0x10e4388043104e) (w 0x7141e983671885 0xfac2e38e8f0a06 0x6da036c9170a7e 0x1b448b8e8f0a02))) (q (q (w 0x7e442681fb104e 0x21c423581190b8e 0x239a036c0431122 0x22440fd88270cd2) (w 0xaaa0dbc8710086 0x5840b381691dda 0x2f3423481b706ba 0x7ec426882700da)) (q (w 0x11ac021889103f2 0x10e43889170232 0x246c3fe86b10595 0xb0c0688f4b14c2) (w 0x39dc281848b0aea 0x171c25d891d18ce 0x1c4c4918399156a 0x7f4448820f109a))))) (q (q (q (q (w 0x244c1098827008a 0x21c40218909042e 0x15c6ab406d922e 0x40bc77a809101a6) (w 0x1c4c55a8e7718ce 0x114107884d122e 0x84c41381fd1122 0x10c48482171226)) (q (w 0x21342ea806d10e2 0x209c0fe8891041e 0x21c402189090426 0xf9c281842880af) (w 0x18c15e88e680db 0x3440638ef51a9e 0x22446338c4900da 0x245c10b891303fa))) (q (q (w 0x84c413803f00ae 0x10c484820f109a 0x57c287411990e2 0x244c38981191cee) (w 0x245c1098827042e 0x7f4448820f109a 0x11443880431212 0x22cc70b816a8233)) (q (w 0x213404880971dea 0x22441098827041e 0x21c4021890903fa 0x3a3a0afc11900ae) (w 0x3520b4c9f31a82 0x4640af816916d6 0x21344138c6700ae 0x85c10782131226)))) (q (q (q (w 0x245c43880431212 0x2f3427785c88087 0x325c6da890880af 0x242208cc16b1dea) (w 0x7047768705192e 0x1ac02b8119022a 0x245c06a80db00ee 0x33ac64b40578086)) (q (w 0x4441e588b31212 0x10c03581cd0382 0x325c1e989088233 0x1ac08c816b1dea) (w 0x3a3a067c0cf0086 0x11940678bcd206e 0x3bb2067c043122e 0x115c77a41198752))) (q (q (w 0xc5c08c8909192e 0x245c0b9816b13e6 0x168c0f9415f8086 0x4547768909192e) (w 0x33c0698fd502be 0x15e021891700ae 0x25e04880971165 0x24241e58dad1b79)) (q (w 0x3240888097192e 0x245c0218fd500ae 0x57e01388b28193 0x5ac0b4c05d01f2) (w 0x245c06780c9053a 0x2f32064c0570086 0x4640ea40cf90ca 0xc6208cc04301ba))))))) (q (q (q (q (q (q (w 0x46406083cb1b5a 0x3e40678c971212 0x10c48b8ef51166 0x5ac01381730192) (w 0x3ec41b40c180ae 0x25402e814903ae 0x304007809100d6 0x10c0b9816b004e)) (q (w 0x24c47340c180ae 0x4667ea8c96819f 0x1ac06e8eed1212 0x25c08a80c9122e) (w 0x15c02180c10222 0x22cc04c88e68193 0x15c06081110192 0xaac0ef40578086))) (q (q (w 0xd741b18eed1b7a 0x59c0b08043122e 0x35468982f48133 0xcb470640c181a6) (w 0x6540f781d50186 0x30e0b381610372 0x10c02289170232 0x35fa064c90900ae)) (q (w 0x77c0cac267065a 0x3a3c2cf8b1101ba 0xf9c021891713ea 0x27cc1508316836f) (w 0x25c06980d50182 0x3240db8c971e32 0x584021891707ce 0x326484805702ce)))) (q (q (q (w 0x325c061809703e9 0x11448b80c9179a 0x242402b81610086 0x2f342878c968187) (w 0x245c48480c300ee 0x30e02b81610086 0x30c6e780750131 0x22ca04cc0570086)) (q (w 0x5b408881c119d6 0x10c03580991dea 0x1d46e789090232 0x30e02b8043122e) (w 0x99c0d0815f01a5 0x3e41968d7f076e 0x166c58881d703be 0x10c022891713ea))) (q (q (w 0x46615083b68193 0x32464b8fbf1de9 0x5640618043077e 0x5a40ea40c980ae) (w 0xd8c7768dbd01a6 0x57e0ac804306ba 0x754588819501b9 0x325c07c89f51d1e)) (q (w 0x10c48b8ef51166 0x57c48480c902b2 0x9c06780570186 0x75415080c0819f) (w 0x3bd409d8d591e22 0x34c06a8e8f192e 0x57c48480c9019e 0x15c021891702b2))))) (q (q (q (q (w 0x7d464b40c18186 0x30c48b80d51d1e 0x264060816d022e 0x99c06e40c98086) (w 0x325c4fa8e8f06da 0x245c1df80c9012e 0x45c2c880c300ae 0x264060816d0222)) (q (w 0x3bb40e940c38086 0x1644061890906c6 0x10c02b80990182 0x44400381d680af) (w 0x242464b809702f2 0x2660218dbd0d4e 0xfb4459805f0559 0x245c0ea81170222))) (q (q (w 0x2645b6405f8086 0x27c0b781d70852 0x325c04b81370222 0x17c6de890906da) (w 0x248402189170486 0x24246a98c9680bf 0x4540ea83a9012f 0x17e021805f1afe)) (q (w 0x24246de81c90795 0x10c02f8d59192e 0x31401f80390082 0x25a02fc057017e) (w 0x15c062805f1a52 0x17e02189171faa 0x25e48b8fd50085 0x325c04ccd5903e5)))) (q (q (q (w 0xe40218dbd1212 0x25c02f8057007e 0x55c7da8ef4817f 0xe40218d5903de) (w 0x30605f805f00ae 0x24240ae8db50795 0x2fc04b80c1192e 0x7240b740c380ae)) (q (w 0x30464b890901f6 0x31602180c3012e 0x1552064cfa31b9d 0x245c064816f00da) (w 0x3646d88eec80db 0x1b4003883d094e 0x22440ec805f018a 0x325c48480bf1226))) (q (q (w 0x10c2ca80970182 0x30c02b8041122e 0x1d46e7842880bf 0x10c48b805f00ee) (w 0x25c0608c971212 0x3bb41e5405f8186 0x1b6021811502c6 0x1d40658dcf0795)) (q (w 0x2424036805f03be 0x25c05f80c1192e 0x36f202bc04300ae 0x10c02fc3cf053e) (w 0x77c15183d080db 0x10c0368dcf075a 0x244c55a85c280db 0x209c0368909043e)))))) (q (q (q (q (q (w 0x3c44473406d80ae 0x10940b68ef5012f 0x244c6bd854f149a 0x245c4848271043e) (w 0x1b402b88270086 0x10942f18172817f 0x15c05f80430982 0x1b4230891713e6)) (q (w 0x5cc5738dce8183 0x3041ce84bf084a 0x27cc05f80570086 0x3060368461122e) (w 0x2b9c6bf8ee91b55 0x3bd2061c0431b62 0x22440b687f3014a 0x131c104842502fe))) (q (q (w 0x118402180451226 0x209c48b89f30186 0x10c48b80c11c26 0x30605f806d00ae) (w 0x22ca061c59f2181 0x2ae48928d59155a 0x30c48982091122 0x209c48b806d0182)) (q (w 0x2242062c04300ae 0x30c4898209012e 0x245c021806d0182 0x1552064c057104e) (w 0x40bc1b387fb000e 0x8c0bf816b02da 0x3bd445981f51636 0x224455c80c50192)))) (q (q (q (w 0x30406189130412 0x11448b806d017e 0x8e02b88270086 0x4444598e3911cd) (w 0x10c04b80430046 0x7442f183ce80db 0x82448982710b86 0x15c413806d1122)) (q (w 0x17a04bc0430046 0x1b4138809702ce 0x8e021802300ae 0x28b202bc9171bb9) (w 0x245c02fcc6513ea 0x239a04bc04300db 0x3ccc51640bf8cca 0x246a060c043122e))) (q (q (w 0x248c39f8a31103e 0x30e40787e9008a 0x18c40618bc11239 0x88402289230dfa) (w 0x30e40785c50916 0x3a1c0608cff1459 0x245c02183d11b7a 0x213441382191212)) (q (w 0x28ec20c40c58046 0x246c3198cb516ba 0x16042bf8a31103e 0x24543f4880f0186) (w 0x2424110890b1162 0x10c32a89110432 0x95c0228923122e 0x22442e2848b1242))))) (q (q (q (q (w 0x30e011884d0402 0x3dbc6ac807f0785 0x28b429a8e0704f6 0x30c48c8acb103e) (w 0x122c062891d0d52 0x24840608ba30b8a 0x9841378e87120e 0xf4c1c38dbd0742)) (q (w 0x864484822107a2 0x80444886551222 0x10c011884d104e 0x7dc6de40c1922e) (w 0x24240608043171e 0x213404b88270432 0x7dc6bf40c38046 0x15342a38d7b0e66))) (q (q (w 0x86448480c10186 0x10c48b8097104e 0x44f204bc023109a 0xb2c2e380c18f02) (w 0x1140218097122e 0x334c21182f88187 0x1fac2ba8d7b154a 0x3162458b5d0b86)) (q (w 0x80c1008b611211 0x246a064c023109a 0xb0c49180c3018a 0x245c02180450b8e) (w 0x1a0c48e40c3812e 0x10c48b85c30186 0x1c34740c3812e 0x36f40e586a705b2)))) (q (q (q (w 0x8642518909171e 0x24844138d7b0b26 0x30c7e985c30b8e 0x10c48b80c91122) (w 0x30e04b8023109a 0x128c35380071459 0x170c2e38d7b0b26 0x25c4908043122e)) (q (w 0xf447438dbc818b 0x3f4c41382191212 0x8c4268043122e 0x25e04b80c3018a) (w 0x248435480bf1231 0x3bb40ed8b8f1b7a 0x814448821b104e 0x25c489821d1212))) (q (q (w 0x25e0218023109a 0x242405fc3a907a1 0x8c4268043043a 0x8847e940c3812e) (w 0x86410e88271226 0x8c4268043122e 0xf3c1af8c42818b 0x31448480430752)) (q (w 0x36d441340c5812e 0x213410e89090436 0x30e48980c30046 0x367c0fa82cb1fb5) (w 0x3147888e4f1166 0x1ec47380970086 0x1ee04b80431b6a 0x242410c805f104d)))))))) (q (q (q (q (q (q (q (w 0x10c48b807b00bf 0x1ee0618023109a 0x2134021891700bd 0x1ec05f80c30046) (w 0x1a3202fc0970086 0x80448488270752 0x25c02f88910406 0x8e0218023109a)) (q (w 0x3bc2021ceef0b85 0x10c6bd859f0946 0x35cc26a81b08087 0x12746ee405f8a36) (w 0x355402f8b730a76 0x245c5168a310ff6 0x1ee61b814480bf 0x1ec02b81eb04f5))) (q (q (w 0x26203dc917198a 0x24442f288910286 0x122c3c681791236 0x47c03d85c519fe) (w 0x213403688270a46 0x28c4110805f121a 0x14d429d89171e66 0x363c483407b945a)) (q (w 0x246c2198793012f 0x196c165890d0046 0x2444264805f00da 0x28b4110807b09b6) (w 0x7c45698c788133 0x3dbc48d879f0866 0x33fc245807f0f1a 0x264448805703ea)))) (q (q (q (w 0x132426d8c2b1222 0x88402f890d00f6 0x14ec48b8f331462 0x288c04b4057945a) (w 0x1e9450e890f1122 0xfbc110802308f2 0x15c28b8a31080a 0x17c4868433145a)) (q (w 0x22446ac81ee80f7 0x244204bc07f0112 0x246c03d809982f2 0x101428b80970442) (w 0x24345168a3100ae 0xb2c036882700be 0x1fec00340578442 0x164c251807b945a))) (q (q (w 0x245c2e185c71af6 0x25c55a8056812f 0x38d473883d2812f 0x24244738f5b153a) (w 0x241c165891b1ae2 0x8c48b8d590332 0x24741aa892318c6 0x151c4f984af08ca)) (q (w 0x1b4413855116ee 0x245c04b8fdf0916 0x334c1b7880e817f 0x15d424582cb1236) (w 0x5e448887391246 0x1a0c48e859b0a96 0x35ec21186d50d12 0x2fc48b8fdf0b86))))) (q (q (q (q (w 0x1ce406040bf812e 0x25c7ef80bf0442 0x38542e14097922e 0x27dc565831c817f) (w 0x17ec30088da8183 0x1ff414085c28187 0x413411089170d62 0x326658877a818b)) (q (w 0x3f7a065c3551245 0x35ec2e18917191a 0x2fa067c9171276 0x3e7207dcfdf191a) (w 0x125406280231ae2 0x1b441380c50196 0x24645f388e6826f 0x35fc03c8cc282bf))) (q (q (w 0x57c6de83cf06be 0x1d2c3d0851107de 0x1ff409386b51a16 0x154429e8b770a8e) (w 0x209c01189170b86 0x1b432d81371212 0x1e648680971122 0x1ff40a6850d15c1)) (q (w 0x164c4888007031a 0x196c24a80790aea 0x8c48e80cf121a 0x241c06280971122) (w 0x31aa03cc06d104e 0x27dc1c7883b0ef2 0xd5468589231546 0x245c2a88b77024e)))) (q (q (q (w 0x224403688270046 0x1b604b80c5121a 0x1c9c730826701c5 0xe74551876b0c02) (w 0x241c48b890900da 0x3ba2036c079018a 0x1dac3008e61105a 0x31448b806d1c32)) (q (w 0x164c003406d80f2 0x3a8c3b58312812f 0x245c036853d012e 0x245c07d8079018a) (w 0x15a03cc05f00db 0x31404b85c30a7e 0x1b4516807900da 0x2a8a02bc0c51b1e))) (q (q (w 0x4182036ca310a7a 0x1ae43fe40798066 0x4de13e8fba819f 0x420afc6b901e9) (w 0xf7a0b1c35d06c6 0x82400a41679f3e 0x4fc46541699196 0x6561af8f7082ff)) (q (w 0xf0c0fa871f1195 0x6e60a08dda836f 0x7062f48e690605 0x25220e2c21d1b91) (w 0x71637581c51e12 0x3f12022c6b30089 0x3dc20e4d07d042a 0x1ad43fe41cb8756)))))) (q (q (q (q (q (w 0x1fec69187fc839b 0x32d20e8c9170d62 0xb8c41d41d38bf6 0x124c48e882703b3) (w 0x22ca0edc90d0922 0xc320d1c19f0346 0x1efc53b856b050e 0x1b8448d41eb90f2)) (q (w 0x248c0f581ef8866 0x9e20f5c0230af6 0x7ac6308ead0cfa 0x1c8453b87170ebe) (w 0x2f5c3e487bf0242 0x76448e849110f2 0x243432d808d0116 0x242c458807f214a))) (q (q (w 0x6341f389170046 0x1b9c2a2884d209a 0x744448801d120e 0x239c29282211226) (w 0x209c05090a483b3 0x2474248849b121a 0x1efc83189232086 0x288c5ec89f70916)) (q (w 0x14940c6904d03b2 0x88448989170046 0x224447381d107ce 0x766373801d120e) (w 0x76e2458d0f03b5 0xb0c1708d3b1211 0x8c371883b1246 0x246a0f5c8e703a2)))) (q (q (q (w 0x7ee5ae81f78dda 0x3ad42f983ef0a21 0xf342e688270cb6 0x1e8c6de86ed1f3e) (w 0x247448688e7003e 0x2c3431987ae83fb 0x1f0455287c31602 0x19e4314846c8407)) (q (w 0x245448d80530882 0xd1441380770406 0xe3c69b82cd05a2 0xb0c0fe89091afa) (w 0x2134448892303f6 0x1c8400f85970a8a 0x1f0c58087bf1596 0x343c48687c1154a))) (q (q (w 0x1f243c181eb123a 0x239c37381db0b76 0x244c292802303a2 0x764488904d0442) (w 0x2444371801d120e 0x74c48e401d83b2 0x15cc2898a290be6 0x246c2e68bff0346)) (q (w 0x2c0400f85970dda 0x239c0ed85bb0f86 0x244c292802303a2 0x116437189230442) (w 0x24440e8904d003a 0x763fd86e703b2 0x39bc0cd882f0c4d 0x239c00e800b0286))))) (q (q (q (q (w 0x39a44594053803e 0x7400f80531e22 0x2f2a029c6e711ce 0x3b8436d41d185c6) (w 0x2a486f88ca83a7 0x3c8c1ef40a98146 0x76e65c8b8683b3 0x3bf456b8a8913c9)) (q (w 0x87c45d41eb8916 0x5aa0fdc0151196 0xcc4112403b8076 0xb7416b87271872) (w 0x80e7f989b483fb 0x84e66b8b6512ad 0xc2a10ac58315b1 0x3cf410bc783101e))) (q (q (w 0x85464d87b914ee 0x31c1ca42158b06 0x87e01883de818f 0x245a12bc53f199d) (w 0x124431f426186b6 0x10cc4e0852507de 0x3e642f989750af6 0x24cc4cd89bd02aa)) (q (w 0x26244e489bb1c06 0x1adc6c781790596 0x177c35986b90d5a 0x98447289170bc2) (w 0x55612382450482 0x2722120cbf91bc1 0x1ae435689892216 0x5560aa89ab122e)))) (q (q (q (w 0x43bc4654245861e 0x129450d90fc848f 0x129c241426182aa 0x634322426f812a) (w 0x171c4be42719402 0x2edc26c83ec84f3 0x2d0c59887f90b9a 0x9ee0aa80270bf2)) (q (w 0xa0602d806503ad 0xa1e4cb8271125d 0x2492137c15504dd 0x2a8a109c21319ae) (w 0x524017802d04f6 0x17dc551429d81fa 0x24244844b053f 0x524013802f005a))) (q (q (w 0xa7427083e709ca 0x1c0c67b429d81fa 0x37345818e9f050e 0x132408f8549036a) (w 0x10bc0a280091efe 0x122c1ef80fd0dc2 0x5140138a130912 0x13d427c83e701fa)) (q (w 0x145428c82cb0eca 0x18bc49741b5853a 0x15ec4d142878b72 0x158c4658a81116e) (w 0xf7a151c6ef07be 0xa8c46382ab8ac6 0xa8c15587768547 0x122402e8c568547))))))) (q (q (q (q (q (q (w 0x5a43bb42ab888e 0xaae6e982ab02d3 0x4fc15586e10545 0x13e407e811f036a) (w 0x1464165876509ea 0x1f1a0dac29d0a2a 0x4fc11b82390476 0x55414e82cb01fa)) (q (w 0xaae82682ca8547 0xaac6fb862b2001 0x51401384891a86 0xa7428c80fd0546) (w 0xab635980228547 0x14640da8bf50545 0x41320dac6ed053a 0xb5e6a182a39bee))) (q (q (w 0xa740da84db0b9a 0xbd614e85191c36 0x173417a844505ad 0xb5e0da829d09b6) (w 0xc9a17ac0270add 0x179c6a18a15176e 0xbe628c85151ae6 0xc9c211868517ed)) (q (w 0x3f46a584d50bce 0x3a9428c85151ae6 0x24fa181ce9f053a 0x241a187c9a704e2) (w 0x3eea18cc91104e2 0x37f412580a70b56 0x16ac6ca424b8b9a 0x375c1258255014e)))) (q (q (q (w 0xc6635983188497 0x1d3212acdfd04a9 0x142413280111f2a 0xb412a8e1d049a) (w 0xb7c7dd431d82aa 0x95418e831914b2 0x10bc033806516fe 0x92c58380950912)) (q (w 0x375c016814511c2 0x20d418184c9023e 0xf9c0da85cd01fa 0x14643b284f509f2) (w 0x92e16b829d0a2a 0xa8a12ac28114b1 0x6d42e6829d0496 0x301a151cd8f0497))) (q (q (w 0x254137806b21e2 0x267218cc155094e 0x364218ed1650c5e 0x15941b7c3df085e) (w 0xa1e14387bf14ee 0x96c16483910e29 0x32d45ae8b51010a 0x427450e8b01154a)) (q (w 0xd543e487c30f82 0x24b44d085b919ee 0x26644cf89971062 0x129c143895d118a) (w 0x132418e8d730916 0x2160aa84d504c2 0x251c1b386810db1 0x129c4d390191ae2))))) (q (q (q (q (w 0x268482b8d7306aa 0x267c4cb892d133a 0x51404284d504c2 0x92c15180fd0012) (w 0x14640da82d70606 0x55408f829d0a2a 0x9861b7827084b7 0x15ec143c355127d)) (q (w 0x132412d8261125e 0xc0c12582a3010a 0x145428c81b505ae 0x1b2212dc11f053a) (w 0x7b41aa89130af6 0x122c3069165133a 0x92c151808504b6 0x14640da82d70606))) (q (q (w 0x21608f829d0a2a 0xa047dd81151e45 0x5540538d910b56 0x96e5198dd307be) (w 0x13540da82d7094e 0x51414e85190496 0x55404280fd0012 0x16c87883ec84c3)) (q (w 0x96c04a826f087e 0x13540da82d704c2 0x51414e85190496 0x55404280fd0012) (w 0xc6421f85a884b7 0x5641e7426184de 0x1942d383b103aa 0x374c519843f00b6)))) (q (q (q (w 0xb5c12d82611c36 0xa7428c824b09aa 0x21407e8009028a 0x2160f6916480b7) (w 0x146407e82f518d9 0x16c17c81b505ae 0x16e14e824b09aa 0x9c50a878f0ea1)) (q (w 0x6d614e851501fa 0x6d42b79115090d 0x55402d829d0a32 0x23f477841b587be) (w 0x16c0da829d0a32 0x1b842e9424b82aa 0x92c254849d08f6 0x9c50a82290472))) (q (q (w 0x16c14e851501fa 0x18b41604027836a 0x6d401383df0912 0x9e14e85191a86) (w 0x121c2518c070b85 0x9c1ef80a71b22 0xa7428a851900b6 0x13cc2e1402782aa)) (q (w 0x16e0aa81b109ea 0x3f40dacb4b07bd 0x2d8c6c94229804e 0x51c52685c70b8a) (w 0xf7a125c15501fa 0x16c01385191b42 0x96c598824a84b7 0x15c41ef405b80b6)))))) (q (q (q (q (q (w 0x1394017829e8497 0x350c22180fd028e 0x1d6c6fe425b888e 0x2d743e28c0484c3) (w 0x2a8c13d8b0a84df 0xbc01380ab005a 0xf9c21d84e0805b 0x383c12d802c84f7)) (q (w 0x4132016c0fd028e 0x136c269844505f2 0x241404288b2828f 0x50c07e8d8f17f2) (w 0x9c28a85190eca 0x98212dc02d028e 0x19c3cc80270286 0x112c2e680a500ca))) (q (q (w 0x51c12d83e709aa 0x19e01680270286 0x19c0a3c4470369 0x9c07e802d0286) (w 0x4ec07e8146805b 0x2ab2033c027005a 0x4f413d844b00ca 0x19c07e8027005a)) (q (w 0x19422281b480cb 0x9c07e802d0276 0x14645c28dfc805b 0x1ac482687fd0286) (w 0x9c0bc86ed0b9a 0x2e141ef4065805a 0x12142458d4480cf 0x22cc2bd8633014a)))) (q (q (q (w 0xd54489891d1246 0x38b435c87891872 0x13dc20582cb1456 0x1ff427284e107c6) (w 0x9c07e8519005e 0x194615802d00b6 0xb6013802d00ce 0xb4017c0cf0045)) (q (w 0x16e11480270286 0x16c707851917f1 0x4f4067405b804e 0xb4011802700b6) (w 0xb624d826e804f 0x1f644ce85bd0d92 0x3c3a02dc69113a2 0x98c82c4065814a))) (q (q (w 0x16416f8ed301a6 0x1660aa827d02c6 0x55428b8539142d 0x241c208892280cf) (w 0x224401189131222 0xb2c2e88686814b 0xf4c6d881d881fb 0x4209dc15500ba)) (q (w 0x7541d483ad166a 0x4ec0aa8a0900e6 0x5140a4815b02c2 0x9a41e9413b8012) (w 0x52615b83de828f 0x240a2815d028d 0x56e0aa87ba828f 0xf3a0b0c4e3000d))))) (q (q (q (q (w 0x5140ae814702b6 0x2e2c0b141478012 0x240a2814702e6 0xf2a0a3c1550276) (w 0x2d4c008415d8fca 0x4540ac83cb02ba 0x5540048145028e 0x2459a8144828f)) (q (w 0x5220a3c14702b6 0x58c0b9826304d2 0x1741d6815b0386 0xf3a0a4c15500c6) (w 0x55415e82d302c6 0x174031814907be 0x240a2813b028e 0x51e0aa8c648277))) (q (q (w 0x2a320a4c15507d9 0x554504415982aa 0x58e0aa81b082bb 0x2dca0b9c1551441) (w 0x5545c841b182aa 0x7560aa8a16836b 0x2dda0ecc1551849 0x554009422982aa)) (q (w 0x460aa80108027 0x348a006c1550019 0x55467f425b82aa 0x98e0aa8cf884c3) (w 0x1652137c15513e5 0x5542a9427b82aa 0xa760aa8c8c8503 0x292214fc1551ad9)))) (q (q (q (w 0x55471a42a382aa 0xb5e0aa8e8e8593 0x23fa17ac155150d 0x55447542f982aa) (w 0xc660aa8e708607 0x3f7218ec1551c7d 0x5547ef436f82aa 0xdce0aa8fd486e3)) (q (w 0x1f1a1c8c1551ec5 0x5543f7439582aa 0xe760aa91048733 0x2a9a1d0c1551535) (w 0x5545b143ab82aa 0xede0aa8f328763 0x35ea1dfc155227d 0x55415943e382aa))) (q (q (w 0xfa60aa8d128567 0x3f4a1f5c1550eb9 0x55420443ed82aa 0x10260aa8ef0880b) (w 0x3cda14cc1550531 0x5544ff440b82aa 0x10860aa8b168833 0x23ea211c1551a11)) (q (w 0x5544fa442982aa 0x106e0aa841a8877 0xb9a112c1550449 0x55458e42e782aa) (w 0x110e0aa84c28883 0x1132225c15509d9 0x5545d2444d82aa 0x115e0aa86d288a3))))))))) (q (q (q (q (q (q (q (q (w 0xc4a22cc1550e25 0x55434e431382aa 0x69e0aa81a688d3 0x1a0a235c1550ce5) (w 0x554440447982aa 0x10e0aa804288f7 0x3ea05fc155017d 0x5540e940fb82aa)) (q (w 0x5560aa81fc83a7 0x2e1c1e98e970639 0xaf450c828a83fb 0x232c788887c8907) (w 0x265c37a88551812 0x1acc562817910ba 0x1ae43fe8031125e 0x2a445af44859226))) (q (q (w 0x121421784331b06 0xd544cb884b11aa 0x1a4435c87fd02f2 0x244c4d78ac50d66) (w 0xf3c16c81ca890b 0x42fa0e5ced107a6 0x2a741e983cf05b2 0x127474b8194893b)) (q (w 0x24bc42f887d153a 0x1acc0bc89971b1e 0x1fac3908a77154a 0x244c4d787f50fd2) (w 0x5e44cb4195936e 0x1dbc5698aa510be 0x24bc4c38f890e8e 0x2a741e8887d073e)))) (q (q (q (w 0xd9442c8f7105a6 0x1276489835f06ce 0x3dc42fd86b31059 0xb0c16c82d30cba) (w 0x23540ca849d07a6 0x121444e8913136e 0x3dc20cac9af1362 0x72c54f835f06ca)) (q (w 0xfe20cacac5032a 0x72e17083d10746 0xa6c56280bd1255 0x3a5c6e88f710cd6) (w 0xf445c383d30396 0x7f20cac19505c2 0x9c84f41cb953a 0xcc49343659896))) (q (q (w 0x96c1b243a39b5e 0x13a2242c82507f3 0xd921ecc3d907ae 0x176c0d8449d8a7a) (w 0x2f143ee83d88947 0x5e44b1896b12ba 0xf6c1eb82cb06aa 0xf6635983a312ca)) (q (w 0x1f6c5e282cb12c5 0x309c24584730f3e 0xf6c1eb83d5000e 0xd944ac83a312ca) (w 0x256c29e835512d6 0x1ab44b486b30d72 0xf644af86b712c2 0xafa1d1c6b302f2))))) (q (q (q (q (w 0x15ec67842dd85ba 0xc2e6b7830a87ab 0x2a2a1d1c3a31215 0x752137c36504de) (w 0xf5e1ff83650a6a 0x7921ecc513080d 0x3d1a0c5c08b0316 0x1732090c3a30242)) (q (w 0xb721edcd8f0dde 0xb5c61342dd849a 0x129635b8022880f 0x1722253ca0303c9) (w 0x1fc51f44af85ae 0x12e614d8390896f 0x78a13fc23d04fd 0x23641ef44bf9772))) (q (q (w 0x20ac10088948987 0x2f82263c73510a2 0x2cec42744d9941e 0x1f243c184cb0792) (w 0x2ed40d844cba0c6 0x2f2c262876289b7 0x7460e883de89c3 0x2752271cb0b16bd)) (q (w 0x151413244e587fe 0x9b40b7426586ca 0x9b6088853f14ea 0x263a274c41302f1) (w 0x96407444eda01a 0x1e0c39083c7078a 0x1543ff898e89df 0x153c1f140558d72)))) (q (q (q (w 0x140e35c898e89ef 0xb3c35985450ffd 0x247435c898f03c2 0x15635980548a13) (w 0x14362bd8a6d1a6d 0x247435c8e69131d 0x41bc26f8bba8a1f 0x140c0a0891d0d66)) (q (w 0x424402a4503923a 0x143c48e85031362 0x87c49c40558a12 0x170a02ac4ed00aa) (w 0x14f41b880bf034e 0xdc635c906f131e 0x4e426f853f0a3d 0x13dc22044ed931e))) (q (q (w 0xdc448e4441817e 0x24e44b380ea86e3 0xdc6209837081d7 0x11c1f084250811) (w 0x1302136ca7504da 0x3d4434b82d702c6 0xd9c7e185c71732 0x403427643e18aa2)) (q (w 0x21bc4f244c18826 0xd941aa89d912f6 0x27444c7853d0596 0x1d1c56986b920de) (w 0x218c4d0891d1016 0x78c0c5812089db 0x221426084ec89ef 0x13a402a88a506e2)))))) (q (q (q (q (q (w 0x169453d40558826 0x13061d1871886e3 0x1e42274c3a31565 0xe8c3a944ed8746) (w 0x14261d1870c8a07 0xc82287c3a30e21 0xe8c6bc43218746 0x14561d18d748a23)) (q (w 0x13228bc3a31f4d 0xe8c0c4404d8746 0x88e1d182228313 0x18f20c2c3a30309) (w 0xe8c31d45198746 0x14ce1d185328a8f 0x123a047c3a3011d 0xe8c31c448f8746))) (q (q (w 0x54e1d181528a93 0x4ea1d1c1e10e05 0x16c415a413b801e 0x8261048758856b) (w 0x1a920b0c1611cb5 0x11e4228454b8e12 0xb9e25482e688f3 0x2f8a2a7c00f0bd5)) (q (w 0x2b3a2a9c365105e 0x94a215ca330856 0x41340bc4253847a 0x29c2228b5f0aab) (w 0x248c6b88826814f 0x247448d8909120e 0x248c3b08912888b 0x157648d890710e2)))) (q (q (q (w 0x29c3fe86b102f1 0x158e3018b38814f 0xa7a053c0a707bd 0xbd42e3429f815a) (w 0x1acc49142f58b86 0x265417b80688adf 0x6ac49f89571246 0x17b461583108ae3)) (q (w 0x7d41608b270bde 0x416c359882d102e 0x3c2b88aaf0d92 0x6ac0d680630146) (w 0x1382051c4531246 0x337a0d5c60102aa 0x52146c259051a 0x2e1c18e43118e4a))) (q (q (w 0x15c677c8b4a89c3 0x41f22bfc2ed1b55 0x224a1d4c3ad0752 0x255a2c0c9250416) (w 0x40522c6c8ab0416 0x29c4511458f8c66 0x94c59945958af6 0x151467a42538516)) (q (w 0x165e1f2813f0c2a 0x21e418d841504b9 0x1de43df83c70792 0x20ec12d8c388637) (w 0x166e0c48548882b 0x15b22d1c6b31219 0x8c41cd456d85de 0x15e42a381530eea))))) (q (q (q (q (w 0x13a2118c1230af6 0x11d41fa84310ece 0x16e43df8acb08ee 0xf241e282c70462) (w 0x288c0f38123029e 0x14ac3c18a1d0316 0x48e2488fb90a5e 0xb1c2ff851917e5)) (q (w 0xa5418d4231859a 0x8c41e386610cbe 0xfd44fb80050ef2 0x15843b387d303ca) (w 0x16e427485030af6 0x11dc23a8e670176 0x48c3d287c90fea 0x16248852f0a56))) (q (q (w 0x1fd473285190cbd 0x28041cd40bb8f4a 0xf1c1e48351029e 0x2ee05d8783143a) (w 0x61c330874503c5 0x8cc09084c10bfe 0x1f4c1fa80bb045e 0x151c28187670eea)) (q (w 0x15ec2be85790a92 0x22c248852f0a56 0x10d205dc005011a 0x1d22090c5b914f2) (w 0xf7a077c10b01de 0x634492410b82aa 0x143c8164123928e 0x288c500808d03cb)))) (q (q (q (w 0xb4c519422f8316 0x4e40bf423185aa 0x4fc01c859082ff 0xa563538c7a8467) (w 0x8c1a8c6ad18f5 0x2a042bd88c68737 0x39a480c8fbf195a 0x8c10282ce87eb)) (q (w 0x5438f8b408863 0x3dfc6d98edc886b 0x13a633483de88eb 0x13a2281d0851e3d) (w 0x11d67bf907708ea 0x143e21882050b62 0x411415381c71631 0xd5465c83d307a2))) (q (q (w 0x32b40f990850d66 0x10d228cc375013e 0x10d67b98e6900ca 0x7cc56f8a8310e5) (w 0x10d404f8cad0a32 0x84410d80230a1e 0x370483f44358862 0x143e842887320ce)) (q (w 0xe4471b8199110d 0x143c7ad8e691b66 0x66621890850422 0x12447568a772035) (w 0x40e454083f50f96 0x1acc01983550596 0x66c73488c71eb6 0x3efc7b2877302ea))))))) (q (q (q (q (q (q (w 0x86c0118f5b1b66 0x6648428cad086a 0xfc482241998862 0x3f147d182a705ca) (w 0x10c48428cad03b6 0x1c7a0ccc1990422 0xf7a0cdc1f51e1e 0x3dcc734819b1cda)) (q (w 0x140a0ccc21b0332 0x11d20edcdb31dba 0x16c410284310332 0x16c47bf86350333) (w 0x16c430b8f72840b 0xeb402e854e8423 0x20e40158f5f0622 0x3d6c31b819b1cd2))) (q (q (w 0x86e0cc82050422 0x19603280ab0621 0x423c2da8c9d0f7d 0x5d40e3837110ae) (w 0xc640f884c9079e 0x4a4188871f198a 0x14dc12d811b18b2 0x1c7ad821b0a4a)) (q (w 0x124c2d8861f055a 0x39a40cd806510a6 0x8141088637103a 0x8140f082cf0332) (w 0x10e442c40658046 0x232c46b81b68157 0x1940e08e69032e 0x65208dc06510f6)))) (q (q (q (w 0x20cc1ef82df1f6e 0x2ac08d887d041a 0x6e4643412980ca 0x21f410688330252) (w 0x46e03280ab0236 0x4a61f583ab09b5 0x66629a83b718c5 0xc0c1768a8b0c1d)) (q (w 0xdc29d853d0852 0x66e2548a5104c2 0x6de444820d107d 0x7840dcc53d059d) (w 0x170c3598096838f 0x1c20e3c043038e 0x6da102c7810d2a 0x69c02282050d4e))) (q (q (w 0x1940558023038e 0x11608d85c30b8e 0x29746ef8b051695 0xd9425e8693015e) (w 0x2e64022819b077e 0x6e41ef80310236 0x11608d81e10046 0x51c09487e71631)) (q (w 0x19a47cf82df013a 0x46c1ef8031008a 0x146c2f782b88063 0x101428084f50daa) (w 0x11a42268fcd0dee 0x8f414d82a70a7a 0xcb416f83bd229e 0x1160a386691f3e))))) (q (q (q (q (w 0x419c0fc8e811f89 0x19405580451a7e 0x19a47cf832d0062 0x5642e14045828e) (w 0x1160948044813b 0xea416c8e8720bd 0x41f41af905e8237 0x46c1e883cf05b2)) (q (w 0x2ac54e80230402 0xc40228bdf00ca 0xf3c76e82ce8157 0x3a1c167411b953a) (w 0x2ac08d8ed705b2 0xc4011804517be 0x11616581948063 0x19401180310d66))) (q (q (w 0x170c37b84048063 0x2ae26d85c280cb 0x25a018c03107bd 0x2c9a08dc3e30f16) (w 0xd9409c860b1b1e 0x170c0d3839902c6 0xab40d3c53f0b8e 0xeb481a41b78062)) (q (w 0x6e665c803107a2 0x3f1472181ff1ee1 0x7e60ca83de838f 0xc40118367059d) (w 0x12d44d7420189d2 0x6dc02283de840b 0x2cbc5f94045855a 0x1a2443b85fb0df2)))) (q (q (q (w 0xd9c3a683651a6a 0x18cc81080850a8a 0xebc39682cb040a 0xe1c0db80310046) (w 0x71a0ffc1ff110a 0xc402281ff166a 0x8040b381b70372 0x36b40e34045855a)) (q (w 0x6e40188045073e 0x71a022c167036e 0x1e20b3ccb30afe 0x59c17880231a52) (w 0x6e40db8031008a 0x15148094045970e 0x11665c804482cf 0x19e151806706c9))) (q (q (w 0x1146e98db10061 0xec00641b9836e 0x2cb201dc13f0842 0x4ec0b441c79a72) (w 0x1146e980310272 0x71c01841ff836e 0x71e0ff81b7008a 0xf62a1813f0079)) (q (w 0x8062a1841f0a41 0x11c1b181c707bd 0x7fc02280310402 0x71e11883de808f) (w 0x5ac1b386ad0cdd 0xc401181ff008e 0xf7a023c1b7008a 0xf4402381b90592)))))) (q (q (q (q (q (w 0x6e4023803b075a 0x6dc02280311ba6 0x3400881688077 0x5a61fd8148808f) (w 0x5c42908025009d 0xeb40e383ca804b 0xec08881b9008e 0x6dc02280311ba6)) (q (w 0x13c59a8030809f 0xd8c8668046809f 0xc401d8111009e 0x6dc02281b91ba6) (w 0x36ac1b18e7e8077 0x8a022c0f30026 0x4f4643404786b6 0x3ce46b8a52809f))) (q (q (w 0x414c1e781c31659 0x11411b88cb0392 0x69c52a8a5300ba 0xec079813d009e) (w 0x30b41e840458062 0x17c413580b305a6 0x151427e87e101fa 0x3fc3ff8a850a46)) (q (w 0x8e46f98ab909be 0x17402780f3008a 0x20f40238a5514a6 0x116018803b027a) (w 0x5ac2a18d311839 0x2e1c1e7833302de 0x8fc01d813d14a6 0x1acc022803106ba)))) (q (q (q (w 0x119406940318046 0x235c0fa403b81b6 0x83443a40458286 0x352059d11d1056) (w 0x10b206dc0771582 0x1d40a4800d07fa 0x171c519407580ee 0x9e402280311182)) (q (w 0x9e2079c0450062 0xf207fc0450062 0xf62e483e3039e 0x5c40b6811700e9) (w 0xf451980390466 0xc407980ff027e 0x171c52c403d808a 0xf60228031007a))) (q (q (w 0x24ba03ad0ed1359 0xe406d40f38b02 0x14fc0ae8a591466 0xf601e80450062) (w 0x36e1798147098d 0xc401e80ff92fa 0xf8c2e1403d808a 0x28cc567853f0287)) (q (w 0x10940228031098e 0x51c179416b807a 0x5ac01c81a792fa 0x36a01cc0450062) (w 0xa6206dc0450062 0x5ae15f82c104ce 0x164c1f181610a39 0x2c08b81630b86))))) (q (q (q (q (w 0x14fc09f816d007a 0x170a01ec03901b6 0x16440b6803d023a 0x2c06d813f0a7e) (w 0x71c006400b8072 0xec119817104ce 0x45c01583e50292 0x25f401c813f02da)) (q (w 0x2c0188a3314b2 0x15141cd400d808a 0xc44be800d0073 0x15ca005c0450016) (w 0x5e2006c4dd033e 0x16344db403b855a 0x11623d83de807b 0xc40e2804f1a29))) (q (q (w 0xf7a06dc1c1009f 0x7d473480a98152 0x188208ec04f0062 0x474018813d056a) (w 0x36e02785e901b6 0x35406c82690091 0x2c73481fa8093 0x13c06d85e90062)) (q (w 0x2fc08d85c2809f 0x36e0598438817f 0x14fc0cb80730331 0x1cc89588ba80e7) (w 0x39a42e4853f0bfa 0x1ce00580310b3e 0xc429f80b30bf9 0x36e01880da8167)))) (q (q (q (w 0x1022059c0b30b8d 0x294a039c0b300e6 0x37d429f8a55018e 0x8ec11b82190002) (w 0x2c01888bb002a 0x603985e91cd2 0x1740d9810104ad 0x36c09e8a5303e2)) (q (w 0x6027803b0002 0x5bc01f823b06d9 0x333c27c8e0909ae 0x388c005803105ae) (w 0x14fc2e3813d0a7e 0x1a9c04b85c4802b 0x188409a820f0f7a 0x10e400580310282))) (q (q (w 0x542e38c870a7a 0x6c422f804880bb 0x2bf42e3800b0a76 0x17600a805d013e) (w 0x8dc10783ed1f89 0xc445d823b0472 0x10e41f880350016 0x5402e84b10362)) (q (w 0x181200ac001009e 0xfac011803105ee 0x41ef84b10362 0x1bc0244035809e) (w 0x2e042e3853b0362 0x5401a80910016 0x1662000c04f0002 0x40188147055a)))))))) (q (q (q (q (q (q (w 0x14fc01d80be802b 0x400a84c7159e 0x295c2b240158062 0x10cc3cf8ad3183e) (w 0xecc00840359cca 0x15141a84049876a 0x2dfa027c03112fa 0xc1c011405d822e)) (q (w 0x1c74166822280df 0x26c419d82750c4a 0xdf44d4889d11aa 0x10cc1c78be506f6) (w 0x2d4445240738066 0x12c039818d0abe 0x147c08f8139048e 0x28743908ad3154a))) (q (q (w 0x1e943cf80330992 0x1bc45c8e65006a 0x122c01e838f009e 0xec1bb80f312fa) (w 0x40188015069a 0x11c011800b07de 0x540278022808f 0x135428d404f8002)) (q (w 0x8a039c6b300df 0x3e5477940918066 0x22e204bc47b01a2 0x5d42b584330596) (w 0x25c069815703ae 0x1ac1a6897d0126 0x3d5204fca3314b2 0x2ce4528a57191e)))) (q (q (q (w 0x142413a82cd0e29 0xbfc18088b9108a 0x1d041be82cb0676 0x1ee450e87210c4a) (w 0x26a44d883df013e 0x2cc105818d1192 0xd6c63d803d071e 0x122c3b281610d5a)) (q (w 0x8c1a6803b06ee 0x2c12380910096 0x1324290811f01e6 0x400a804f0a36) (w 0x8c03980470062 0x1482025c047009e 0x11c027804b0272 0xc4000801512fa))) (q (q (w 0x75c080851e808f 0x3a64066814908c2 0x12e088813914ea 0x25f42a280471585) (w 0x13e0008031002a 0x28cc52c897d0096 0x12e0008031002a 0xf2039c0311bcd)) (q (w 0x22e4798857b06aa 0x122c1f780730596 0x25241a6837701e6 0x5402388950076) (w 0x22e2039c0310002 0x6bc1c382cb191e 0x1fc04b80d302ae 0x1ee450e81e907be))))) (q (q (q (q (w 0xd6c01e857b18c2 0xd341bb80f31586 0x254444a81231292 0x91c035804707d2) (w 0x28cc52c800b0096 0x400a897d0046 0x47c01d80070062 0x13c28d84c90a42)) (q (w 0x13c039876500e6 0x1a5c561403d8076 0xab400384d50a0a 0x2964023803d0a72) (w 0xec018801512fa 0x7b401140158002 0x12840ae836501e6 0x540008a3312fa))) (q (q (w 0x1a5c07e403d8062 0x1104567404789aa 0x5401e84ab098e 0x146a00ac0010062) (w 0x9e5ad83f7004e 0xc42638b811465 0x12e00a85c6807b 0x13e0188001051e)) (q (w 0xc4027853f051d 0xc401e81a70002 0x255201ec0150002 0x11406e404f8c26) (w 0x129403a404582ae 0x40a2039c0310032 0x2bd428f81490202 0x1ca03ac1390222)))) (q (q (q (w 0xf601e8001002a 0x1a039c0310529 0x116c1378091855a 0xf457a803b0292) (w 0x27e2a18e98812f 0x25c03a853f0071 0x4e40008031013e 0x14fc13640398222)) (q (w 0x2c01880391466 0x4e432b81390002 0x24201cc0010062 0x1d601e803b06ca) (w 0x193a037cbbf00dd 0x1bc0a4846d1c8a 0x4419a832d02de 0xfc02082a10092))) (q (q (w 0x308c06a80d90596 0x540eb8255035e 0xe4123806b0076 0x12c5198a590016) (w 0xab403a80310002 0x1ac00a804480df 0x28cc0058039048e 0x12c52c806f022a)) (q (w 0x5c2022c0010062 0x24601f80dd04ce 0x4641548c0d01b1 0x52404880490022) (w 0x54022852107f6 0xe4123806b007a 0x45403a8a330016 0x12c52c806f022e)))))) (q (q (q (w 0x3afa022c0010062 0x1040088149054a 0x308c06a80d9007e 0x45408b804518e6) (w 0x91c035807500de 0xc40258a591466 0x54000803b0016 0x308c33140118072)) (q (w 0x28cc52c8c7303be 0x14fc2a280728083 0x104181826f000e 0xec2a1803d002a) (w 0x2c01c824700d6 0x4429f8a3314b2 0x91a020c0310002 0x28cc00580390b3a))) (q (q (w 0xc400080110a7e 0x11b47228650808b 0x1ac00382cb04aa 0x1cc0188a3314b2) (w 0xfc0b282a10092 0x11419380d501b2 0x91c0a4806b0082 0x150c2a28a591466)) (q (w 0xe4008853f0a72 0x401d800b0062 0x3fc01e85e7002a 0xab46c780310002) (w 0x3 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1761313),(1,1121515066619011186),(2,89804983590398458986859733795285542989484440774975502),(3,995415378846400626),(6,8117553798961654112403),(9,98967590600851),(11,309512515282083774287235506190),(12,136904298914000),(14,119307615756342),(15,119307481538614),(16,127242025229758921382625287),(17,442401),(18,70427898954367077176230032),(19,1013428677844263113),(20,1035924683063902376),(21,118761685377159),(22,309519165923789312967666040849),(23,1753121),(25,16173719607),(26,343041848662144463806124594928179883851835),(27,132506252345520),(33,123709488226461),(35,9187514494833447551090),(38,309515236545769524621889232925),(39,9150449838560012861473),(40,34458075608697675058839570),(41,14563565622),(42,131956496031856),(43,15100780598),(44,477897751978258548609990639755),(45,5111761502069724888022544980246560),(46,66498779098929819039178891),(47,1117016416538828854),(50,8486515702584237998225),(51,1040449725315358862),(52,788217349924118560),(54,15436882137),(56,5050914270538354700687120524247155),(60,136355616604215),(61,136354274689230),(62,14362820723),(65,1941675),(66,15436562487),(67,9187564043225575850098),(71,23575307942155871548686342),(76,7651147830),(77,1040445877024596103),(78,139103322177736),(81,9297947230505981272188),(82,623989487689348250317785317398),(83,14698537099),(84,8265006123571307733025),(85,123709823836305),(90,1121528813870080169),(91,309517350985362219609727647761),(93,735682425572544176020687286822174360813977407936511860761),(94,1121528814205984944),(96,1022603762376443580140264611857),(97,911199133143534076117038268470),(98,123705595158582),(100,1445724207648178236),(101,8322433078),(103,1753143),(107,544759510679549846363074297994),(113,9187523502581048737944),(116,52174511276858908223245567086349860904),(117,4868318102953192130084776423186457),(119,710602367484690443780088840211),(122,14362001441),(125,136904298848413),(129,116010557792371),(131,70424098393610353373347857),(132,279803768244540444497489870862),(133,1121528813870317745),(134,15771320374),(135,8855486620552029077654),(137,66497856869814173953056908),(144,1282428977981034861928598644399261375155879942),(145,8043645209524696244251),(147,117658348617751),(148,139103322169489),(155,932341891634405515),(157,869281600038428811),(161,123709555277981),(163,123709487816849),(164,14228750536),(166,27808651527870649867649038),(168,37781108803955435071840270),(169,16617317561419300461217300369379508230),(170,9187564043225642967215),(172,139103322218696),(173,869298643206905995),(174,119311441690777),(175,14361747489),(179,1139547609352282265),(180,1040449725651321031),(181,833264898855452814),(185,968386083359498375),(187,9335174030110903435477),(188,1794162),(191,8265109703064537874528),(192,1117015867454496920),(194,14351832620417824284678),(196,14351814606019314769930),(197,10551947481160811274251),(199,1139507474493440166),(200,37782879876059936313393181),(201,1008889889078911009),(202,1053965471060451424),(205,1085491219684516033),(209,986374640459890742),(210,707150362641645626),(212,1121528813870252205),(213,41875732783973081929155758403452272755),(218,132506252378321),(221,1794103),(222,981868287690530839),(229,8633945523490546639005),(230,1753191),(232,1121528813870252177),(233,1049437680969285774),(234,977397681265098894),(236,75264635363109005894017224),(237,9187347830307395084318),(242,212942008510136900825406062598),(245,5111783776525921695298741219369041),(246,15435522103),(247,1139460738806014006),(251,14697709622),(252,128657894416480),(254,8633945523490546639020),(257,9298276029017134923869),(260,3579082724898160951313),(265,1135012671697158205),(266,2408650641734266122626039449051283997895925786),(267,8783303496237146274366720655712288),(271,14429937823),(272,15101272179),(274,9187564043223227007144),(275,91819019944070),(276,136904298930380),(277,86441553675610017862246425),(278,124804368777350),(279,389298149470488493894053819065873750753298),(282,14905419600110310195234),(285,99515601338502),(288,8634058125027579388063),(290,139103321661585),(292,194621209362531),(293,9187564044324550647967),(295,15503515783),(296,86745039536134485736423450),(297,579425458483162829202853544070),(301,136903762043084),(302,297137347494716231541116469282),(304,132506252443863),(305,132506252443860),(306,72544072590571531473723507),(309,571996912696964135681015406706),(312,27506087995559712257204246),(317,121510733349021),(319,1058472368081854637),(320,136903761952921),(321,15772115115),(322,1058472368014614667),(323,102262903816250),(324,2072666),(325,1053944578930204810),(326,282280554205729115229970063378),(328,111234457600773039487164461),(329,64475265903537215234865257122017591328),(331,58034269075629479643316253),(334,1121520016837714127),(335,968387731083411591),(337,1040449725315334286),(341,1925350),(342,942113),(345,1121498023584948377),(357,1925234),(359,16643448862),(366,1085494515534733454),(371,75264524637605817912795250),(373,9187564043226247004313),(378,123709756735695),(380,132505379938511),(381,29079742750146929419105613692732178458),(387,1925175),(389,517287690242628605853346771535619414253600),(390,34155733468823776722993184),(391,5111707018196975146580953457221654),(393,72846267147486191104483442),(394,75264487699076176057335889),(395,66498631664601462463430801),(397,4594116865210905763658227894359473756846702624),(398,810744701695393960),(399,1085463729074856075),(400,63140865398124028221031242144504447048),(401,128150416794022560659816468),(404,571993890308614609263431770214),(417,4685546137609459657244784793755707),(423,136352327991353),(425,539789010548616072404778049552),(426,2072690),(427,136905372475561),(428,264946977058585738679398121486),(429,2072631),(434,127008090284239),(437,616564264862611905650470617239),(439,1121520017106133149),(441,123705595469969),(456,98967590625448),(458,98967590600819),(459,309512515282083773737479692314),(461,1117015865776390177),(462,9187491979034602627275),(464,7121253956603356496011),(465,981886983817388059),(472,123709890977992),(476,9297870661063897899023),(477,12483190842),(480,58337533795945429102469178),(481,118208171458695),(490,37783396411922195417628704),(491,1040455223410811022),(492,65894464010804413272228039),(493,1859771),(494,9187564044323611082927),(495,174),(496,9187559536325937012850),(497,123709890822301),(500,132505379938449),(505,15033327712),(508,1121523315238363340),(515,9187491979584224264337),(517,98967590600871),(520,309514329630138465305336471574),(521,16107069552),(522,9187577559523090161840),(524,139104932864207),(525,1013431426153570446),(526,9335065929973400707224),(529,1121523864255864985),(533,8892195421527541555231),(539,12765628834200420605963),(541,136904298438801),(544,123708950945945),(545,132506252435609),(546,5111761502068322764295470989099040),(549,136905372737755),(552,136905372737756),(553,96768768565387),(554,14362820694),(555,139104932864145),(556,123709756219537),(558,596757829619378413292138127536),(561,827016490425814922734827257910),(565,75264524642104469267742834),(572,136905372737693),(574,75264524642109966758838415),(576,1121528812863619241),(577,70729281728434558066606218),(578,1121528813870309583),(583,1010265462141132823407404638240),(590,1121523315909517519),(593,8670983143871089336518),(595,19647110820264355939172366),(599,1013430876934668433),(601,104579868404599722252656671),(603,80273610948623),(604,103915929821352),(606,118211392823431),(607,18136064199188913963876374),(608,1841990940500246534),(609,16711688361),(610,1008923428546789520),(611,864778000075456545),(613,3772904557833664395641168400351264),(616,12470512451469814947858),(618,118211795902578),(620,41875550185329618828039415127968317470),(623,118211661160562),(624,869291496851210408),(625,579425761895389517357620773002),(626,74962256293718162717466831),(627,34155733468823776454246414),(628,12953518225),(629,7707909931336695836263705259753531),(630,1837523629186318408),(631,71946777714161043026866710741162213408),(632,5111783787106199814656589785342066),(635,8296213657101981575848109505986585),(644,1751918947952836614),(645,29319845736439718850330655),(646,309514329630138468605683499040),(648,14942272545964605792262),(650,15089702383366206349318),(651,14942425704640249831496),(659,9150301215920327696438),(665,297135835857889432578000748568),(676,14315123814493904920648),(677,75264524655623513480536238),(679,56826155065912769400471691),(681,69823509831548701609443443),(682,1884379),(683,75264524642109967228846253),(684,9150598488137800417432),(685,136905372598441),(686,5111746643765315294641683496878111),(689,623994626214408963447481245852),(692,4888575735318684794046332956573725),(694,1085494517749325969),(695,16912449651),(696,62568368277671416878448778),(709,309519165923793816569373777949),(711,309519165923820841466545692704),(714,309514329630138465305336471566),(715,72544146400065821831536775),(716,864778000343646241),(717,16617317571327355649384538369299767306),(721,13825368142),(725,8634058125027579355278),(726,2072824),(729,1085495067505336465),(735,8892267506061763010702),(741,1085495067438080145),(742,15705333875),(743,129208120270962),(747,3579064710499651502097),(748,29319845682389374684241934),(750,712762),(756,10671595659),(781,623997044324487282064853688491),(785,132502762373262),(791,27808651527885493341773846),(800,9335174030110903435433),(805,7018337715373481954060030478090332),(812,1008889883777048600),(813,927820691699654671),(819,9150512881256066441231),(824,13892837519),(829,517286689366230118061172669833153459150879),(831,16443531378),(832,16443400306),(837,309521584070576447957808676896),(840,15436873824),(841,113811198828691),(844,136905640812658),(849,1135041810433212531),(861,14352107383980324208694),(863,1085491219147604110),(868,16913318012),(869,1020099166546597742856454406176),(883,1753203),(884,1139516820677787702),(889,1135035763589070963),(891,123709555286161),(895,8458074324795364698291946002014234),(900,139104932995265),(906,14315123789751604543522),(909,123616834470152191827386402),(912,3547451),(913,571966081251154743316013768764),(915,1121528813870317752),(916,113810125045910),(917,1121502421832638609),(919,13892706443),(920,39881586512057762335909090680954421278),(923,827014676003788606187160125471),(925,702640713217089569),(926,1035945575932190859),(927,940945658153299779342303985744),(928,94905288935630121780789279),(929,3547421),(935,1950141653927059470),(938,14462787848422581518390),(939,15053083658781287170102),(945,9298280537014675341427),(946,8043753311868605218931),(947,3187015),(948,9187564043225643262066),(949,9187564043226247241842),(950,3383611),(951,3416379),(953,10671571089),(955,711649014735487006),(958,8523377665534265466995),(960,1135044009322422387),(961,3547457),(962,3219811),(964,15705227370),(969,27506087995559712257204238),(970,4564076983260720467581598351704078),(971,2072806),(972,126455246864518),(973,86446239720617418101612566),(974,71032952232058840738758770),(976,3481935),(977,9298280536463375671411),(979,70730646931628243079741599),(980,14056981969858187427872),(984,106694824587215559564427344),(985,8560329705974331482318),(997,1053922586415644778),(998,2842959),(1000,75264487744117670493724786),(1003,13577312604387052888081),(1004,15705358442),(1005,3416427),(1009,981902925864427635),(1016,37782326473739374294351901),(1019,136904768463029),(1020,113813212414094),(1021,2031731),(1022,1753174),(1024,309520072839559989372977274906),(1026,11806208973589243486237),(1028,309519165923766794971609792538),(1030,76171514199764863649734771),(1032,1878069771338743868),(1033,34156139261156903793066016),(1034,8855491084563197567006),(1035,1121515067424546930),(1041,127008761004201),(1042,9187564043225576104141),(1046,1121523863517569138),(1050,1103501769634365555),(1052,136903694753961),(1053,1121528813870227632),(1054,968391028141899890),(1071,940939013525403961419945697309),(1078,24181431311140196295327758),(1084,12987016787981637378080),(1094,23879015370781403396653070),(1095,8486479672687237652682),(1100,12765583798203610259485),(1110,940939013525403965817992208413),(1113,80273610948662),(1115,837749804301860922),(1117,864771402066083904),(1123,981864992377716826),(1125,1008886590141939808),(1129,240188176272882659873069162527),(1134,70730683825120790760251596),(1136,8634058125577939419334),(1137,8855419053355559501905),(1140,104580053358461655569883162),(1144,995409880751382726),(1150,1058460275534569670),(1181,136904298848457),(1186,39881586497198852799296118438804840474),(1189,13892722831),(1193,932350686586437665),(1203,8855419042361449373723),(1221,1753209),(1224,1012669107979486760398422941730),(1226,16913186940),(1230,15436824666),(1241,2398324453952106733582),(1249,6774948801943641015287354764525582),(1256,16108011632),(1258,9150666051479267909830),(1261,34155069282443883503108113),(1268,2535585955985303143781221217329166),(1271,240188176272918688670088126495),(1272,12322934001327489499206),(1275,3383583),(1276,309512515282083774287235506198),(1278,12802603372845937917984),(1280,10551947470165694996502),(1282,8264979067335235330075),(1285,12986944725439260139551),(1287,8855148803293056737310),(1292,106114617548942),(1294,3547423),(1297,10551947470165694996494),(1298,86441775180659589822799886),(1301,2031703),(1302,2031830),(1303,1884281),(1304,2031846),(1305,1008911880251637793),(1311,80273879416966),(1312,10551974489564368805902),(1313,16644915306),(1315,309514328670813196232205615135),(1319,3121505),(1320,132506252411087),(1322,118208171557017),(1323,9298167939323516395550),(1325,1080987069696835665),(1326,113811198828698),(1327,37782879903088132489469969),(1332,3514721),(1333,102815814008966),(1337,1085494517279613073),(1339,3383643),(1340,2892123),(1345,6862904954082770862138),(1349,1040449725382910154),(1353,932332544376094855),(1354,16644685902),(1355,14362869824),(1356,14362591262),(1358,106114617548957),(1360,279803768724232379098615513114),(1361,1884374),(1362,3416445),(1364,136354475982944),(1368,113811266027679),(1370,15101272217),(1371,14630674522),(1372,87421711753363),(1377,16644571200),(1378,16644833376),(1381,3383631),(1384,11812552846),(1385,3416411),(1386,86447346399161059162128475),(1392,24181431293125797785845777),(1393,594281946773462707135102500895),(1394,9298244509318241820880),(1395,132504104575133),(1401,70730278001249820706267283),(1402,118211795427475),(1403,136354878177310),(1407,72543814295617704243101838),(1408,3481969),(1409,1135030266030686301),(1414,111225787599529900205940815),(1417,7084382987553988771984),(1428,113810863284273),(1429,76171514199766513923891408),(1432,114363102060679),(1433,8633913992245169733770),(1439,37782916774041237999403034),(1443,282280555275775397087943393298),(1445,7637740263871517638790),(1448,14020088508102268911676),(1475,12953493680),(1478,309519165923789306371334471709),(1482,38884462676264130927647717288361721888),(1484,15101264077),(1488,12953518253),(1491,119310837670039),(1495,3579078226246335963158),(1496,27808651491856696322809878),(1502,6490925728341436600939762757861424),(1506,13356005721448725102666),(1509,1121528813870252208),(1512,127008761372807),(1514,102815948218510),(1515,29319698112917294823981078),(1516,29319698112917294823981070),(1521,1040449725517127830),(1522,12765709902292852490266),(1532,113812742332555),(1534,12987052816778052313120),(1535,1040455773166362759),(1540,4612172457219889520669),(1543,1139547609419489461),(1551,104576031409769848825667615),(1555,1121520017039089872),(1556,1562802403186180128),(1559,1040445326933483655),(1560,1040449725315375251),(1562,981886983818403975),(1564,1121530463808970968),(1565,7600900817820719300686),(1570,12765561280205473407007),(1571,279794095989244148338743451662),(1574,4612203982417885093917),(1575,1121528814205984976),(1576,10551893412126692425745),(1578,9298212975317508284491),(1584,12765561280206010277919),(1588,1121523315305160857),(1592,1950076232918024206),(1595,34155069322960886986653713),(1598,37783101309053012942479389),(1603,10671538321),(1604,114363102224523),(1608,1121523865262686420),(1613,4612208486017445355549),(1615,9298140911124588765262),(1616,14020088512500852293692),(1617,19647258430245742634549270),(1618,34155991763780352463994912),(1620,4543735157975533664551676160458777),(1622,118208171483271),(1627,75264524642109967228846280),(1629,136903694131257),(1630,34155991687204313848217632),(1632,1121530463204581529),(1634,118211594018951),(1637,827042477460455760500823244872),(1641,14020088509751939129436),(1642,118761684885575),(1646,1558361475721682970),(1649,1121523315976626377),(1650,27808651491857247890653213),(1652,113808983597131),(1657,127008761258150),(1658,1040450275608019079),(1659,29319845686869884500394006),(1661,37782916774043986778521632),(1666,9298244509318174605513),(1672,1085491219147350155),(1674,1008911880117420065),(1675,1040450275608092807),(1676,9187564043226314031272),(1677,1121523315238314134),(1679,5050916748228279694518374927654944),(1680,8855365002463449587776),(1683,8560329705974532849870),(1685,8855274878243026100282),(1690,1121523865061171353),(1691,11806479192865622130720),(1693,11806479192865622065184),(1699,5050854819189338528897934677377056),(1704,9298244509318174679241),(1706,16644694215),(1708,716158662817660982),(1711,981886976972283931),(1713,1085463728135282833),(1714,309514329630138468605683433504),(1715,579421832554398342737652990090),(1720,309519165923712737481087778833),(1723,114859759342597481028821024),(1727,98967590600758),(1733,1085463728873414798),(1734,9298280541962477576307),(1735,1532018),(1736,932356186829086859),(1738,1035924132972314758),(1739,896312544523829383),(1748,123709823770769),(1753,106114483200145),(1758,869298643206905910),(1762,932325396946477110),(1771,972895730300936330),(1772,7932964726946336424000),(1777,8633913992245169840270),(1783,11476983951),(1787,1040455773166624934),(1790,8523413693780991524998),(1797,127008760782983),(1800,1121528813870399654),(1804,15436791994),(1807,15436726350),(1808,13577312602188029632529),(1814,14631485530),(1819,837768498281513018),(1820,96217938993287),(1824,6936818043812565958802),(1826,16174686353),(1830,9298244509318241452204),(1832,8523413693231168536710),(1836,127008760971335),(1839,1135026963334570077),(1841,8486335536606225973407),(1842,12322906976431257542726),(1844,118208171581587),(1850,9187577554024525258919),(1852,6936818043812565958807),(1864,96768768532615),(1866,12987016787981905813536),(1867,1053944579802652841),(1871,10604142622),(1876,9335174027362191507637),(1878,12765628834750780792858),(1881,16174686381),(1882,131957033476281),(1883,9298140884736309698590),(1885,1121523315976298665),(1888,1013423729169260689),(1889,118761685573767),(1892,1080981022584717456),(1897,96768768655499),(1906,9298280541963685331113),(1909,1080977166776803382),(1917,1121530463808970936),(1920,37782916841612276182507549),(1923,309519165923789313519502458912),(1927,87421711663243),(1941,12765628834200420999194),(1942,9298244509318241714317),(1951,1121502422705234089),(1962,86869069873182),(1965,136902151151773),(1968,1053941280395296874),(1970,927840490828922958),(1974,264946977058585753522872246294),(1989,15771984011),(1991,11806208974138932191257),(1993,1121523315305357481),(1998,7651278902),(1999,106115489980561),(2002,132506721984685),(2006,222109000056931),(2008,111234162421339913628229664),(2015,87421711687819),(2042,136353804320784),(2043,136352327458880),(2044,12550774955),(2045,11812520078),(2046,96768433021074),(2048,11409866894),(2049,1121528813870096557),(2050,15033172055),(2052,1121524407836917814),(2059,104576695564622343550132250),(2062,309517351944682983435171766286),(2064,16644276252),(2065,76167713706561583562072155),(2069,37782510941182860168790047),(2072,8855491110951476633678),(2077,9298212975316300472413),(2081,9335174030110903369933),(2085,15435980854),(2086,1884275),(2091,16644784218),(2093,16913465468),(2096,16644522042),(2097,12987070831177367224352),(2103,16644964464),(2105,981883686357368922),(2109,9150566947541339070491),(2114,136902151053457),(2121,940910601039015841510602686524),(2124,869295894763380881),(2125,8043649714780571410522),(2126,9298140900131283918875),(2132,9298244509318174482601),(2138,132502560956561),(2147,76170370064718250629636177),(2149,584378731421040985658298343599),(2151,118207567044691),(2154,279806791223248854758038175773),(2172,12550758539),(2187,70730683838633239379574991),(2188,309519165923708233881460408337),(2198,616564265231213465769741877280),(2200,75264524642109967430238414),(2203,76171514199766513923932334),(2210,963857741633405062),(2212,6862837375893064073265),(2226,15436562490),(2228,10671571083)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2457315 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22dc005c06907bd 0x32b47348fbf1166 0x359a008c21f0002 0x56004809b0806) (w 0x3d82018c0010f11 0xd9c7c980031742 0x1f643c48a430a8a 0x147a01cc91b0d66)) (q (w 0x2cca01dc4dd0282 0x260048ec30056 0x25e2015c1bb1235 0x122c248842f1516) (w 0x276409284111762 0x40ec03480331146 0x363c1aa893713be 0x267c35987d90f12))) (q (q (w 0x218448d80310056 0x65c2a7402b8072 0xac1ef403182b6 0x1c9c1988c388073) (w 0xfe1c583c6807b 0x18ba020d02b0bb9 0x26ba022c4cd0af6 0x28144cb40498072)) (q (w 0x1ae30085ca8097 0x241c438857d0a15 0x115435c8e2d1226 0x246c5c6891c80df) (w 0x1ce486890710e2 0x14c48d84b30a3d 0xe3c1ea8ac480eb 0x246561892120b6)))) (q (q (q (w 0x1e43fd835520c2 0x24bc80b8936812f 0x7841cd80968137 0x12ec2b44097a0ae) (w 0x15c21988272042 0x2b0c82d8a43016e 0x41840c682cb06aa 0x27e04b87fb00f2)) (q (w 0x171c2d08d5107c5 0x10ac2cc84bb0b8a 0x7843fd82cb013e 0x37da04bd057012e) (w 0x23c4470409f844e 0x25e04b8a948167 0x4e40bf90231889 0x13243a38be315a6))) (q (q (w 0x1fc05687931446 0x121c0c0843f085e 0xffc1b288dd1516 0x2f5c4fc89b6815b) (w 0x13541a78be3023e 0x122c24f82f902ba 0xd941658525015a 0xb0c25340ad831a)) (q (w 0x14fc22e807f069e 0xb2c05684a907ae 0x4184561818d06ca 0x28b404b85ad0ff6) (w 0x28b204bd05707be 0x97204bc0970002 0xe245808e21081e 0x276c3a584a70716))))) (q (q (q (q (w 0x288c168849515c2 0x237c0c68667107e 0x126c03f8bd8815b 0x14944da883f15fe) (w 0xd941ff84a2817f 0x13e1b9804e818f 0x1982066c09720dd 0x80a068c4910636)) (q (w 0x2b14069ccf706aa 0x21e206ad061031a 0x1e843df8e65081a 0x134460f87b514ee) (w 0x62426085490f5a 0x234c43685770116 0x4bc09589dd0866 0x237c49080d50596))) (q (q (w 0x2b142488a2b138e 0x356830818d152a 0x1b2c651899109d9 0x15dc2bc86c70a5a) (w 0x280467b8bd713ee 0x39c02840d9831a 0x1efc60f887917fa 0x1463a389f715a6)) (q (w 0x27c41c487a10645 0xfbc07280e10e36 0x148465e822f09da 0x1b0436385310a5a) (w 0x47c35685250d8a 0x234c2bc857701b2 0x12cc29140db8922 0xc343df83ef14ee)))) (q (q (q (w 0x15e402880db10f2 0xb2c48d843311a6 0x245445880d9023e 0x418424880d50d5a) (w 0x2b1454a8a2d1456 0x14606687fb20ae 0x51c1a788051111 0x9443bc905b048a)) (q (w 0x3564908a2d13ee 0x47c55a883d095d 0x3541158a0110ce 0x28b454a8921015a) (w 0x31f449140ad831a 0x1ab402b887106aa 0x1ec8308433015a 0xb2c5219057152a))) (q (q (w 0x1fec2f380cd00a2 0x2b6272836480a3 0x19c271800f0289 0x3e05080150546) (w 0x1fc413849b17b1 0x41bc05f8aff0d5a 0x5656285251aaa 0x54007c00f07bd)) (q (w 0x28b41b28d5503c2 0x416a00ad057031a 0xd3c00b806786aa 0x541eb8ab500fe) (w 0x35541b289d50b9e 0x25c82b8a2d20c2 0x5656180510ff6 0x1aac554804f1fe9)))))) (q (q (q (q (q (w 0x7842cc800101ea 0x543fd82070416 0x5400080f51fee 0x12342c385b8802b) (w 0xfc3f480d0802f 0x1ae422a403f8ef2 0x13b4294848e809f 0x78a00bc01717fa)) (q (w 0x4bc0f3405184a2 0x3363fd8178812f 0x36a42634015802a 0xe3467240d18882) (w 0x266438a40d58afa 0x1d0206cc18d030a 0x1db453b8aa50cf6 0x36e1c787790ef6))) (q (q (w 0x18c4064c0c90789 0x38614f83de81bb 0x244448d8f2b1219 0x34ec072828c81cf) (w 0x1de43a0837d1a6e 0xe3c3a389f70ede 0x5451840f3831a 0x159c8679062802b)) (q (w 0x1d1c4fb8ad30f7e 0x33a45d840f58af6 0x1c9a07ec57b0822 0x190c12d81ab1626) (w 0x3fe0d48bcb189e 0x2604420909d0bad 0x14c3b14101936e 0x115437080ff098a)))) (q (q (q (w 0x5430086b30d62 0x89412d803c81ff 0x6a4627856d0c86 0x147c08f80a4807b) (w 0x122c1f48537101a 0x1acc3588455007a 0x3fc00a86e103c2 0x96c0bb8148807b)) (q (w 0x3aa4759840a81ff 0x410c323846104be 0x180467180ff1076 0x2c4a07fc0151c22) (w 0x44c45e5872702aa 0x44630087b30aae 0x173408880ff0de5 0x346207fc015007a))) (q (q (w 0x4465e5856d05c6 0xfa43d9853702ed 0x3fc37986010222 0xf600a803d0b9a) (w 0x204207fc48108d5 0x77c3bd8b030426 0x1b5c1a2832f177a 0x892088c6990fee)) (q (w 0x2cac0d481110ab6 0x18c45e582c31e5a 0x18041aa82cb189e 0x45634c8cc08223) (w 0xda477d867f196d 0x4442a28115044a 0x341407f85250202 0xd5416586010352))))) (q (q (q (q (w 0x42c0434111802a 0x45433f87b2822b 0xf408886011872 0x297c49b4115802a) (w 0x34ec414892d1252 0x1f2441d87830586 0x35440808a0b0292 0x13145ca81150a4a)) (q (w 0x7841aa81110916 0x40600a803d0596 0x44608081d10029 0x89403787f7062d) (w 0x13c430082e905de 0x14dc27d84ff06aa 0x40408883e90ed2 0xf600a803d0596))) (q (q (w 0x30a037c69b0291 0x16e435987c31602 0x243406087e88203 0x2512061c0c3104e) (w 0x1acc061411192ce 0x30e3588455002a 0x209c4868d5f15c1 0x1d941f786b3022b)) (q (w 0x30c36a869b00fa 0x30e00a803d14b6 0x30c08bc6b300a5 0x26c41c789da8187) (w 0x25c40258833136e 0x16544834119925e 0x1acc491865b1222 0xf452d80c30232)))) (q (q (q (w 0x4662a485b68187 0xfcc08dc6b31dd5 0x1acc6af411d807a 0x133c18280ee8257) (w 0x54c28484f70e36 0x2ec2bc854909da 0x14ac045808d0242 0x21b2002c52f000a)) (q (w 0x1b8423140bb83de 0x15e43d08533081a 0x280467b874b0aee 0x22cc13e82ba81df) (w 0x79429080df0bde 0x22c04680ef023e 0xe5416a80bb00fe 0x1442681670b2e))) (q (q (w 0x179c35e86b31162 0x2452002c6090a0e 0x1b8403a41218d66 0x1acc3df811f14ee) (w 0x4840028a0b17ae 0x161dd812b156e 0x79428f80df1069 0x2f5a03ac507023e)) (q (w 0x22c046807501de 0x1af4071814b0176 0x22c448886d50a0e 0xb6c0c740758d66) (w 0x48403a823d049a 0x104c00283bb0256 0xf400a80c3023a 0x45c1f983df0b46))))))) (q (q (q (q (q (q (w 0xb341e4400580fa 0x147c53b8cdc80eb 0x16e408f80530f7e 0x15ec20886b308aa) (w 0x362045c18d2056 0x22c55b40bb868e 0xfcc08d83bb0ade 0x24a2002c03d000a)) (q (w 0x27f45f2408b9a56 0x28945008471067e 0x63424889e504a2 0xcfc3d490928187) (w 0x6341288a010596 0x30c64f8981071e 0x30e77588e30116 0xa4a03ac34900e9))) (q (q (w 0x14243ea82350522 0x3be0c38d770a22 0x26a04bc08d012d 0x1d404b80ef0596) (w 0x29dc5808aa50316 0x1f0c3e08783143a 0x15ec2dc87c90f7e 0x24fc4948939120e)) (q (w 0x1d62f38931116a 0xe3c2bd88091f39 0x634491890d123a 0x143419f84108137) (w 0xc3c66a847281df 0x14943d082cb18aa 0x6345008bd70e96 0xfbc01a411781de)))) (q (q (q (w 0x151428f85210992 0xb2c09289df10d2 0x3bc0f08117023e 0x3bc4c080ef132a) (w 0x30c35e80750136 0x293c275403586aa 0x843f640758b72 0x103420b8fb1011a)) (q (w 0xd1c19e853301b2 0x861c78d371f1e 0x25c7d8851509d9 0x1de43bf89f71602) (w 0x2ea010ca0b0042 0x1e0c50e8d37012e 0x161402880210f92 0xb3416380750b0e))) (q (q (w 0xb2c4cf86331026 0x266446280150d7a 0x141c496838f1342 0x24c73a82b68043) (w 0x291c463868904e6 0xd0426f82c30192 0x204c1ef8831067e 0x35c467a851f0a42)) (q (w 0x6f44cf85450c66 0x54010811f0596 0x24b41c789a11222 0xd44b789a71c5a) (w 0xf400283550186 0xe5c4894021802a 0x24bc4cb804b136e 0x1600283550042))))) (q (q (q (q (w 0xd61658021a09a 0x1ee453b8525042d 0x10cc2bd8be513de 0x6343ec8e1f0d92) (w 0x844ce835522ca 0x1a440028015006a 0x1a8c28f4005800a 0x8641d841504b6)) (q (w 0x147a01ac6e30009 0x11dc29287a50e9e 0x363201ec49109ce 0x19246bf40518a82) (w 0x5540718361017a 0x180402986410e4e 0x1a2406e80bc80eb 0x30e40aa838f068a))) (q (q (w 0x23602989230e4e 0x173489b40938d66 0x5437180930dda 0x24e00285550776) (w 0x25e16880c1007d 0x112204dc6ed0b99 0x15cc579814500ba 0x9ec0a484d30a3e)) (q (w 0x34dc65d86f880bb 0x1fd43f58783154a 0xe3c3b185fb161a 0x68c02e83e70c66) (w 0x2ffc376891b0aba 0x209c1ef809b19c6 0x248c48e8eeb012e 0x243448388b100a6)))) (q (q (q (w 0xd404980050d7a 0x1acc0f080150bce 0xd6002855500fa 0xb8c539879d09e1) (w 0x5e4002405d8c02 0x20fa01ac035000b 0x10cc83d8c770156 0x1ab454a906f20ae)) (q (w 0xb2c00380791486 0x2aa049ca2d0ff6 0x407432d8a2d00f6 0x246c43883551246) (w 0x24c488890d00ae 0xec2049c7fb0596 0x24a04bc5c30dee 0x19e43f84093819a))) (q (q (w 0x45204dcc9b0b06 0x115c3848159062a 0x13241f7809b1246 0x2444110851f0a42) (w 0x1ac422a80c510e2 0xfbc3b240ab920e 0xc5461381151d92 0x248c22b870902b2)) (q (w 0x1dbc5698aa5115a 0x2ac08f879b0e8e 0x21c435884550efa 0x3141108911120e) (w 0x170a055c0930d66 0x2f629e80bb800e 0x24c05586b908aa 0x196c6c5891c8187)))))) (q (q (q (q (q (w 0x4074139880900fe 0x248c0c883930b06 0x246c43883df06aa 0x24346af890700ae) (w 0x2ac16580c31222 0x1acc061c1790157 0x21b430c81f68193 0x1be42ba8c270916)) (q (w 0xe4c33c84bf0df6 0x314438817b02a2 0xfbc18a8476819b 0x147c2908575101a) (w 0x33433c811f0df6 0x1b8c49181510726 0x2a943d086b108aa 0x196c62887470e96))) (q (q (w 0x21c404b817b104e 0x314110890d120e 0x24c05580c30192 0xe8c5818cf68127) (w 0x10cc54e9072812f 0x104441840ab8212 0x25c05580890772 0xac0f08a5b0222)) (q (w 0x3db447140ab832a 0xc746d98b03012e 0x65401580ab05be 0xcc049881707be) (w 0x238a015c2cb1f26 0x270c04bc5bb20c6 0x1d2c4fb87a10f7e 0x421484d40ab83ce)))) (q (q (q (w 0x28043cd88311f3e 0x21e404b81ea8187 0x30c4fb87bf0b76 0xf7c0ca80ab0112) (w 0xb2c01980930bce 0x40c2015c02b0a4a 0x1efc2db83210596 0x12643a389f7154a)) (q (w 0x2804208857b092e 0x25cc4b8898112f6 0x1af4049802b12de 0x3d4511402b8066) (w 0x6f4434807f031a 0x1b642f7836702d6 0xf7c0ca86810daa 0x47c40b851f0a42))) (q (q (w 0x3ab453c88788113 0x21a4431818d0af6 0x14942a281bd10b2 0x92044c0490112) (w 0x21dc69a8f652132 0x15140018c6906ce 0x22f44c08853009a 0xd04044897312e2)) (q (w 0xac08f82cb024a 0xe1aa80930066 0x21c0458d471271 0x205c7c98e3705ca) (w 0xf7c16f81ca804b 0x942928baf10e6 0x24a410488290092 0xd5449f892d0af6))))) (q (q (q (q (w 0xae1658093125e 0x297c2a280251051 0xb2c0928049109e 0x24a449f857b0056) (w 0xd54049892f125a 0x34a001c04f0006 0xf42012cac50922 0xaf402c828b0536)) (q (w 0x20fc03f83df05be 0x435463b886d2042 0x4944ee88670866 0x41ec24880250596) (w 0x2a54830905720de 0x24c56280790d5a 0x149407f40038006 0x294831848b1dd6))) (q (q (w 0xd5448889131246 0x28044fb87bf03c2 0x19a012c9071222 0x1367b6802b8af6) (w 0x9402682cb0071 0x241c48689111226 0x209c395884c804b 0x3d452f83df09ee)) (q (w 0x1d5c1aa891b1246 0x24442f385070596 0x1af44588d5f121a 0x13681580ca8073) (w 0x2444489803908aa 0xc012811f120e 0x3941bf40398126 0xaf400b82730982)))) (q (q (q (w 0x6c16f87210f7e 0x209c3dc8a7700fe 0x297c5f283590316 0xd54491857b01ea) (w 0xb2c48d843307be 0x47c01c8921145a 0x24440498913004a 0x241c48a8d5f121a)) (q (w 0x1acc001c0031162 0x15ec550891c802f 0x13240298923101a 0x39c3e68462804b) (w 0x9438486e11222 0x147c29084c907de 0x96029890d1222 0x124c30085b3104d))) (q (q (w 0xe6486848b1dd6 0xf7c3708f9f0e6d 0x33dc2be88711b7a 0x1d2c3d08039014a) (w 0x1154012811f1402 0x14c3fd8f930d62 0x244c4888d5f120e 0x24c0f08003002e)) (q (w 0x148426981688007 0x5e400140178a3e 0x30441340258d66 0x2c3476987e905be) (w 0x248c2fd90090bde 0x1bb4371891b1922 0x137445983df0bce 0x5c290851f07ce)))))))) (q (q (q (q (q (q (q (w 0x16601c890d19ea 0x14c001811f00fa 0x9404989130ff6 0x22e6de8f9e8113) (w 0x25e0bd858919ed 0x34579845f03b9 0x9ec09d88b301e2 0x25c43881a31b7a)) (q (w 0x1734004892319c6 0x241c0f086ed0dc6 0xf7c0298f930072 0x1fec029800300b2) (w 0x22401280931226 0xe001817900fa 0x213a004c22d013d 0x151403f81bd1446))) (q (q (w 0x49422a83650546 0xf3a006c11f0266 0x1f2012c3671b7a 0x1acc01cc05306ca) (w 0x22044c00300b3 0x10bc1ef8c2f1b22 0x1fc26484df0f26 0x5e41518be31222)) (q (w 0xc08f8a2d07fe 0x16da049c9070112 0xae1b285250056 0x246c033c85f00cd) (w 0x2b1402f80c710e2 0x2b4c55287bf0056 0x28043a389f70ede 0x24c51681791222)))) (q (q (q (w 0xae48380890006 0xf8202fc08902f1 0x244a049c36705d6 0x17c4888093009a) (w 0x2240f08455024e 0x209a04bc02b120e 0x24745ec8dc50936 0x209403f84df1226)) (q (w 0x2f8c292853d1abe 0xd940bc83f90546 0x224001811f012e 0x13448340978056) (w 0x32a026c91108aa 0xb2c438891b10be 0x2a94026891301f6 0x28043a3876f15a6))) (q (q (w 0x224001805f1222 0x13604b802b120e 0x27dc24c87bf0231 0x280448e8bd70d76) (w 0x24446af88251226 0x5e41fc85250a7a 0x25c026850706ca 0x2454483802b0d7a)) (q (w 0xae04480030bce 0x7842d8800f017d 0x1ab44f183ff06ca 0x19a026c0ad0b9e) (w 0x1d1c3b78ad3154a 0x10c29f902115aa 0x173c521804d158a 0x415c03c907b015a))))) (q (q (q (q (w 0xd9401581e10d5a 0xc044805f145a 0x13c0154043a0c2 0x10dc24c859a809b) (w 0x13245698bd9029a 0x211c4318747031a 0x6f45f1804910b6 0x47c1658125001a)) (q (w 0x149402f802b0112 0x20941b285450a7a 0x10c1fc87f900fe 0x36001804d07fe) (w 0x12645e285171f59 0x13e4cc89a1134e 0x33145a380df0011 0x272c4f284c90932))) (q (q (w 0x13c831857704e2 0xd5421780610092 0x16dc2458a8b11fa 0x27dc3ed87bf0b76) (w 0x179c00681e70e8e 0x1494283805f0112 0x209422783650a7a 0x10c1fc87f900fe)) (q (w 0x7e4001804d07fe 0x13416583650a7a 0x3600180890086 0x27dc3df9063050d) (w 0x24b4497884f1482 0x15143fc807f001a 0xffc1fc85250a7a 0x10c02f804d06ca)))) (q (q (q (w 0xe00180890056 0x6343e481bd18e1 0x248a006cbd90b76 0xae4898911008a) (w 0xbd41d8829d0b89 0xc000802e8087 0xbe000815e8007 0x1162448d971b29)) (q (w 0x94a026c0030aa9 0xb0c14f82bd026e 0x20b402d865b1afe 0x3cfc438810f0116) (w 0x246435783870726 0x3d4511807f1462 0x248c6af80031546 0x13448883df032a))) (q (q (w 0x387c14f8d94809f 0x13c59f8f0704e6 0x357c07a8a2300fe 0x6542bd80031546) (w 0x18cc026891107be 0x13e48e80491246 0x2a943df832120c5 0x1d1c4fb8499092e)) (q (w 0x13c08f81e3014a 0x784491857b0c66 0x24541ef81950092 0x1346af8911123a) (w 0xc51789190d5e 0xc48c86af06aa 0x2a8a027c003010a 0xc027805b8002)))))) (q (q (q (q (q (w 0xb2c001904c809f 0x212027c04f00bf 0x20c33540618006 0x1c24772802907ba) (w 0x13c17080031462 0x12b405085be809f 0x17c02783de80cf 0xda027c00322ca)) (q (w 0x2b9201bc4bb05e2 0x1b8c2e28559084e 0x110c0cd82f50896 0x21402b40798952) (w 0x23a2041c003009e 0x1d1c53b879b023e 0xe4c66986ff101e 0x21c436486890b06))) (q (q (w 0x2674013835503b2 0x2a8c8b287d900da 0x4134518808513a2 0xe8c02f8003009e) (w 0xc02d804d0106 0x2a8c0368064804f 0x1960138003009e 0x1844888ae31219)) (q (w 0x9c026805f00ca 0xdc02740278106 0x11fc4474037804e 0x29442e280b30836) (w 0x1e52032c4a90336 0x2444486865b00da 0xe8c01b80611236 0x13401380650106)))) (q (q (q (w 0x16c001805f009e 0xb7c24140038006 0xcb41d040278142 0x2840138f9f1d2e) (w 0x378a013c3df09d2 0x297405786930ae2 0x1bb4026c3df006f 0x1e9c0318036809f)) (q (w 0x2202dc3df14ba 0x13cc5fc85230282 0xffc25e8dfd04d6 0x29c026400986ca) (w 0x1a4c1428b4a80bf 0x25488b80d680c3 0xffc3fc84a100ee 0x18c507873e80c7))) (q (q (w 0x217c37e886b070e 0x1c8453b8b01154a 0x1f243df87c30f82 0x295c4529063102a) (w 0x224c44e889b1156 0xd9429280490006 0x18c194800880c7 0xd941f3835502f2)) (q (w 0x115416583f9090a 0xb3c35b86b90d66 0x7d2031c003010a 0x2bc03082e11d22) (w 0xb74270406187be 0x1b605782e11432 0xc44880a7009d 0xb2c02d404f80c6))))) (q (q (q (q (w 0x20e0018891209a 0x261ff82410011 0x209c016c2c30059 0x297401b802708a6) (w 0x248c1ef80031122 0xe41aa82cb1f3a 0x2444489891d0106 0xc0308890804f)) (q (w 0xc448805b004e 0xe401bc063009e 0x3e946bf406180c6 0x42a4516854b0c02) (w 0x1841aa82cb0012 0x13c013803700da 0x9e00180631122 0x23a201bc7e30785))) (q (q (w 0x1fdc1e7404f82ea 0x18047d2822506be 0x1d9c665406186ae 0xb8473183d280c7) (w 0x2e1c25c83d080db 0x1b61ef82e100da 0xb3a041c2e103f9 0xb41e840898006)) (q (w 0x3c1c0ed83871042 0x226c75b87311156 0x1240018897114a 0x22e0058928805b) (w 0x130c1ef80690781 0x2c49c40699eb6 0x2a9439f864a812b 0x1f0c3e08a771602)))) (q (q (q (w 0x397c2488e950f7e 0xb40458069012a 0x12401381bb0112 0xc1c0fc835b060e) (w 0xc0198892805b 0xd5c030806c80d3 0xb4034808900db 0x39a401888b2805b)) (q (w 0x21c47ad8025804a 0x1c8453b8aa5115a 0x1f243df87c1006e 0x1fec74a883908aa) (w 0x1bb4488857b0d62 0x241c02986e11246 0x24740018891121a 0xb2c013802d1226))) (q (q (w 0x413403087fa8063 0xc601882cb006f 0x1fec6078f930dd1 0x1a60168053209a) (w 0x1e8c7ad8d170049 0x413435887fb08aa 0xc448891300e6 0x248c02980270062)) (q (w 0x9601b802d00d2 0x24442bd87b11d29 0x3bac1aa892302f2 0x1244868913123a) (w 0x2b9c04188e6806f 0x17bc2928dd680d3 0xae418f90630cd6 0xf7c3df82e10106))))))) (q (q (q (q (q (q (w 0x30241398a770c62 0x1a443881911132 0x22444838a31145a 0x12448684330006) (w 0x5e403689131222 0x9401b83551246 0x9c01688910062 0x158c01440258006)) (q (w 0x9e13983df05c2 0x4a42e1807106a9 0x10a014c0190a7a 0x4512016c2f50a9a) (w 0x192018c1f3186a 0xac41ef403780f2 0x12615783de8087 0xf7a032ce3907bd))) (q (q (w 0x432c1ef40699d82 0x1e675d83de80db 0xf7a041c7a707bd 0x74c1ef408b9ac6) (w 0x25e17d83de812b 0xf7a04fc61b07bd 0x28c1ef40a184fe 0x1ae03583de8147)) (q (w 0xf7a052c25307bd 0x1141ef406780ce 0x17602e83de808b 0xf7a03ac07507bd) (w 0xbc012408d811a 0x16e02f805a8157 0xa04303806f0db1 0x3ab202fc3670846)))) (q (q (q (w 0x8c012406f9852 0x127454c40258156 0xc01280ab8112 0x21405386ed009a) (w 0x940558084814f 0x2406740ab8006 0x2ac18380a70d66 0x3c3c01840a7810a)) (q (w 0x982018c671009a 0x15445cc40ab800e 0x2f4067405f80be 0x22405381bb0d66) (w 0x1a9c1654089804a 0x412a053c0891242 0x732056c2cb0112 0x246401284190052))) (q (q (w 0x2022014c0891462 0x2ce0c180af8b06 0x2f648681791222 0x21c448383930d5e) (w 0x2474014892300ae 0x22448c80ad1236 0x224448805b004a 0x2442014c0ad0006)) (q (w 0x243449180270322 0xa401b87090896 0x241c51880ad1236 0x94044805710e2) (w 0x24843538354804f 0x2451640298112 0x29c353802702f2 0x22400188911242))))) (q (q (q (q (w 0x248c1c980bd0013 0x241c48e86a70052 0x2484012805710e2 0xa604480a71236) (w 0x5e400480ab1459 0x22449080290d4e 0x313404d4009804a 0x1b8448889230053)) (q (w 0x241c37682cb006f 0x94044805710e2 0x303c20e8d7e8137 0x244202fcf9300be) (w 0x1e041d880a78052 0x170c2e3805f1246 0x7e02b8871003e 0x24c016849d0061))) (q (q (w 0x240138907003e 0xc44880250136 0x3c0448840038112 0x18cc001890d02f2) (w 0x246c00f83551246 0x24030891d0136 0x241c02b8871004e 0x28fa001c0250112)) (q (w 0x19439d8ab90152 0x2610e86590116 0x345200fc2731651 0x19404588cb1572) (w 0x9e1b780d0804b 0x112016c40102e5 0xc6223872f1f16 0x127c21e806d0cd9)))) (q (q (q (w 0x376407040458c86 0x1fc4f4405f9176 0x1ddc46388cb071e 0x2bd4016805f147e) (w 0x17e75980a0805b 0x29a43bc880f0615 0x19a030c7710eda 0x30d454940679c8a)) (q (w 0x194541406d9662 0x136444e406594aa 0x15ec68f40898006 0x9e01389528117) (w 0x3f424d894b1055 0x255c4a889470822 0xd449740939292 0x26ca04dc003124a))) (q (q (w 0x213c03f894b2292 0xffc2a2853703aa 0xc492809b06ca 0x1ae43fe90611272) (w 0x1fe41fc409ba2ca 0x2a633880a187fe 0x1c8c055c1791259 0x1fd43c18bbc815b)) (q (w 0x213c16887d70696 0x84c00880651052 0x224c0548929015a 0x2494359892f0136) (w 0xd6c49f86330006 0x418418389371272 0x1968b286b90ffa 0x127429e81790175)))))) (q (q (q (q (q (w 0x41843fe80650137 0xbc35986b922ca 0xc00a82ce80cb 0x2b62a283648153) (w 0x5e442881250125 0x15ec0374093815a 0x34840bc89470246 0x2a5c44a80931286)) (q (w 0x19435980850016 0x255c183894f0152 0x1be001894906b6 0xc0378001152d) (w 0x1fc623884080df 0x1fe4007834b024a 0xfe41ff886902f2 0xc4558035015a))) (q (q (w 0x10bc4f74093860e 0x126c8638a8b1062 0x149403f800d0916 0xd940bc87f9001e) (w 0xd405683f907fe 0xd6c35983070006 0x1ae43fe808500de 0x36032800b0152)) (q (w 0xffc0bc800f0111 0x2141ad86b3060e 0x19400586b90ffa 0x3c1c0bc8a56801f) (w 0x347aa800f112e 0xd6c3598093071e 0x2c042806f0152 0x3635c87fd00ca)))) (q (q (q (w 0x2b4431817901d5 0x344f288a5006a 0x21400586b90ffa 0xd6c03286b30006) (w 0x32a2006c06f0152 0x2b442c81790096 0x2a403286b30006 0x2274002835b136e)) (q (w 0x40143fe800b03da 0x1943598003001a 0x7b2002c02f00de 0x1ae43fe80650136) (w 0x1605486b3000a 0x2492005c06b00b9 0x3600280030066 0x14942a284cb0155))) (q (q (w 0x24bc04382c30216 0x1ae401987fd127e 0x14054808506b6 0x92007c6b3001a) (w 0x345451985e90012 0x3c000800b0326 0x2141ad80030d66 0x2600680a9000a)) (q (w 0x6d45958c27019d 0xc1c1ad86b30ed6 0x2400280850152 0x14c1b2898a800b) (w 0x2242004c0051242 0x2e0028003002a 0xd540bc80911221 0x1400187fb120e))))) (q (q (q (q (w 0x3e0528798801b 0x23c3a080ed18c1 0x9dc00d872114ee 0x2cfc5118819101e) (w 0x15ec05b80f316a2 0x18cc4888d5f01fa 0x11bc155891b0aaa 0x247448a88b1209a)) (q (w 0x248c1c788911226 0xc48489070f2e 0x359404c401b800a 0x252c41382d10936) (w 0x244c3cb89230036 0xc4848907123a 0x3a200dd04d000a 0x13bc40c402584e6))) (q (q (w 0x15ec67d86fd058e 0x9cc491838f0c66 0x244404183551f3a 0x247448981790596) (w 0xc4848907122a 0x6e00d904d000a 0xce1aa802f80b2 0xc413849b0889)) (q (w 0x262025c005123a 0x252c05084550082 0x244c01989230096 0x3400d802f0596) (w 0x9cc277401b800a 0x206416182c71562 0x18cc2bd8b5119f6 0x5e44918911071e)))) (q (q (q (w 0x246c00d889106aa 0x245448e89130596 0x140018909120e 0x1cf48b4401b805e) (w 0x6a000c001009a 0x2bda00dc0050046 0x10bc034402f802a 0x15544ce8c09104e)) (q (w 0xd544918633016e 0x413402b887102f6 0x2424483891d1236 0x1400d82ab0006) (w 0xcc02d88908067 0xba019c2ab000a 0xaac0198001004e 0x852000c01b0006))) (q (q (w 0x244449184cd0306 0xb2c37686e100a6 0x242400080c708aa 0x15c43889070006) (w 0x1702013c0050036 0x1a4255839d0762 0x2dc14b88271222 0x115402c83551246)) (q (w 0x540bd849d1276 0x15c43880011122 0x241c00189090036 0xbe00280271236) (w 0x600280390001 0x160c59f801f19f5 0x248c48886330306 0xbc000835502f2))))))))) (q (q (q (q (q (q (q (w 0x21c41c680271236 0x2424483891d00ae 0x8c00d80050006 0x53c69b4001800a) (w 0xb406d8097109a 0x357c0a480fd0af6 0xe3c37680511222 0x224400a86e11246)) (q (w 0xc48489070002 0xa4a00dc0051226 0x36c2848a77101e 0x4b4098808118c2) (w 0xac4f484cd0af6 0x6c22a86ed1222 0x19c41389151162 0x1143708923071e))) (q (q (w 0x242448380011122 0xc400289130006 0x1fc4f4810c8037 0x1b84491838f0036) (w 0xc48489071122 0x6e16580051226 0x54022822914a1 0x6c00080031122)) (q (w 0x13c394401b800a 0x1ff4407852714ee 0x24843558ca10d16 0x2424483838f00a6) (w 0x7e2bd80050006 0x7c896824b0129 0x14c33880010af6 0xc4848907071e)))) (q (q (q (w 0x18b43cc401f800a 0x12a402b86bf00da 0x244402f801f1226 0x1b8437682cb1246) (w 0x4002801b0ce2 0x1b8404682ca8037 0x241c00189090002 0xb2a00fc01b000a)) (q (w 0x2600d801f0012 0x248c05b81791abd 0x19c413904d06aa 0x241c00189090002) (w 0x6e00480051236 0xbf4644804705f1 0x18425e8379001e 0xe3c488857b1546))) (q (q (w 0xc48489071246 0x20c3388a3104e6 0x2244826835502f2 0x400480050036) (w 0x3444036800e803f 0x7c48984a900ae 0x19c482681790106 0x4002801b1122)) (q (w 0x6e02c800f8012 0x22c04c401f86aa 0x2424000801f1246 0x5400d800f120e) (w 0x7e00180051122 0x1dac1aa8b2b04c5 0x5400f89130952 0x1400080031122))))) (q (q (q (q (w 0x2600d800f0012 0x1448380030121 0x21c42178568802b 0x7e25480570d7e) (w 0x7c489808b0029 0x5e41aa89111246 0x3c00d80090ce2 0x140018909120e)) (q (w 0x600280230002 0x2244004c0351225 0x400280031212 0x140018908801f) (w 0x11540088870802b 0xb443588029104e 0x1bb449189111aca 0x6e00289070dc2))) (q (q (w 0xfc2a48acb00c5 0x38c168852f0202 0x356452a8827109a 0x435421988710022) (w 0x22c448386bd0006 0x141c000890d122a 0x7e00280531a2e 0x248c025801100e5)) (q (w 0x9e0078001000a 0x209c07182d1020d 0x21c40088d5914aa 0x9c14490d5003e) (w 0x41343578d1700f2 0x14c48387fb0006 0x6c48d85cd121a 0x5448e80011dd6)))) (q (q (q (w 0x3e03e8005001e 0x3e00780051225 0x3c1658355004d 0x24441a189228037) (w 0x246c551817906aa 0x14483890d0596 0x6c00a800f0002 0x144898005123a)) (q (w 0x1f440038406801f 0x7e88c83528037 0x6c013c3150889 0xb2c551800706aa) (w 0x400780050006 0x6e5188555209a 0x248a015c0051121 0xe3448d89110166))) (q (q (w 0x21c4165817906aa 0x241c02b890d0ff6 0x400280031212 0xb6002891d001e) (w 0x309a017c6ed006d 0x346c00b83b10962 0x21c40178906802f 0x2bca017c00500ae)) (q (w 0xec40a28c270962 0x248a00bc459002e 0x5c4888029013a 0xbc2e68bd119c6) (w 0x402986b108aa 0x21c4483801b005a 0x5e002800f00ae 0x1e1449182490b15)))))) (q (q (q (q (q (w 0x179c283875506aa 0xa602b88710d7a 0xa422a82970195 0xb2c48d81791222) (w 0x5ec4ed8827002e 0x24344488871071a 0xc484890700ae 0x3c0168001000a)) (q (w 0x1c42e140178036 0x247200cc53d0032 0x9a00bc017000a 0x338c0d683b10ee6) (w 0xec37185cd1166 0x400280030dda 0x3c016853d1a2e 0x5c00d86b108aa))) (q (q (w 0x21c405389068037 0x4a40a081b30146 0x1464387730876 0x6c00c86b108aa) (w 0x1ac422a80170002 0x21c200cc00f005a 0x24344888f9d015e 0x3e40d980a30426)) (q (w 0x1dcc0bc835502ea 0x40028003190e 0x5c007802d0876 0x640bc40178032) (w 0x3e7400f89228037 0x24244838057121a 0xd5400080050006 0x3c00c80170036)))) (q (q (q (w 0x140118005123a 0x140018008801f 0x1c18940098002 0x24643578aa302f2) (w 0x1e0078001000a 0x1c004c0090029 0x3864004800b0a7a 0xc03a40078056)) (q (w 0x241a00bc00f000a 0x540078005011a 0x1c0058015802e 0x313c2338450802f) (w 0x1dac0da80ff0452 0x2400b800b001e 0x8c0028891000e 0x548264007800a))) (q (q (w 0x263fd80050046 0x984516400b82f2 0x3c000800b00f6 0x360028023001a) (w 0x964162802515a1 0x14346b2807f0586 0x4441384930bb2 0x15ec1c78aa300c2)) (q (w 0xd5421989230116 0x3c00382cb1236 0xc4848009001a 0x24340118915120e) (w 0x2c48889130002 0x241654011800a 0x16e405c8826802b 0x1efc85a83c7037e))))) (q (q (q (q (w 0x29dc13987830e86 0x10cc75680d50f72 0x15f40c180151236 0x21c41c6800b1222) (w 0x1c00789130022 0x8c48380031212 0x1e0028001121a 0x6d43b582e71545)) (q (w 0xd542b489228023 0x8c48380031212 0x246c219847910e2 0x24340058911002a) (w 0x1c00880050002 0x60078009001a 0x1b94000400386ea 0x1e1848000800b))) (q (q (w 0x2004c3a50001 0xa0c000400b8dde 0x3e0d08000801b 0x2008c3830001) (w 0xe140004015833a 0x663788000802f 0x200dc3810001 0x43e4000401f9ff2)) (q (w 0x961d380008047 0x2001c0030349 0x39e400040279b1e 0xae5ea80008053) (w 0x2016cc3b0001 0x29ac000402f816a 0xce10f80008063 0x201ac3db0001)))) (q (q (q (w 0x413401340019c82 0x3c00a823a806f 0xee3fd80268073 0xffc6fb8def0b55) (w 0x2f44373403f801a 0x1161af83cc8083 0xdc00c803f0dcd 0xce201fc00d0b9a)) (q (w 0x148429186cf01ee 0xe442f986e7000e 0x7c00685cd00f2 0x11e01b803b0036) (w 0xcdc69385130209 0x11c2f786d70dba 0x173403c8391000e 0x7c01b803b001a))) (q (q (w 0x1b3c3b286e6808f 0xe4434f80190be6 0xdc00685cd00f2 0x1b72025c03b003e) (w 0xce402585ef174e 0x6c003804701e2 0xdc2e680790722 0x3401f803b003e)) (q (w 0x17cc75a8520808f 0x17bc1ec87628097 0x338c08284d70096 0x17cc75a8dd68097) (w 0x1342f7836a809b 0xcbc35887fd0096 0x1401180470566 0x6c0228019000e))))))) (q (q (q (q (q (w 0x342e680790722 0xfc01d801f006e 0x244c2c7890c800f 0x1acc48e891b1246) (w 0x10ec03b81130aea 0x173403c8391000a 0x7c01b803b001a 0x21c480e890c803f)) (q (w 0x3a7c48d89231222 0x1acc00e40458d66 0x1160068044803b 0x2474486803d1225) (w 0x5243598e9f09ae 0x2c4022843b003e 0x39442fd83ef00fe 0x17d467985f91ff6))) (q (q (w 0x6400d803f000e 0x173401880050046 0x1e01b803b001a 0x10c01d80a10dcd) (w 0x329200dc037000e 0x244448689130af6 0xb0c359891d1246 0x8e33a8800803f)) (q (w 0x24342c5858302fa 0x246c491891110e2 0x50c3598e9f007b 0x6400f80550a7a) (w 0x33cc2fd801b1ca2 0x1400380490bea 0xec00685cd0062 0x10401b4007806e)))) (q (q (q (w 0x1a006c00d0b9a 0x1e008800d055a 0x362a982650289 0x1b9c01b801d06c9) (w 0x6e00e86d88023 0x600080250729 0x40c373801d0a3d 0x4c01280170052)) (q (w 0x2c2e688230002 0xaa000c007006e 0x2434571901d00fe 0x246c491891110e2) (w 0x4e3598e9f072a 0x400585cd1046 0x640038037000a 0xc9400d40018022))) (q (q (w 0xec00480170656 0x2472000c0070002 0x43598e9f007a 0x1400c80110016) (w 0x1b9c618800c8003 0xdc00585cd0032 0x396444640098002 0x1ddc3e584b70866)) (q (w 0x3c001802d044e 0x4c0ba8037002a 0x1400585cd1046 0x400c8009006e) (w 0x8c2c54003800e 0x2444438890d0b06 0x3a7c48e891b1246 0xc01c800b0d66))))) (q (q (w 0x40ba80090032 0xd47054001800a 0x2001c24f2002 0xdc0038003055a) (w 0x3e47fe4001804e 0x11f465b80210052 0x400c75986230f02 0x27c01782250352)) (q (w 0x2c00280270b9a 0x740854003806e 0x2c00182431c9a 0x1400080270c02) (w 0x1b9a000c0370076 0x1380010066 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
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
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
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
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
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
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z886 := (m.upC 17 0 [16, 21] (by decide))
  have Z887 := (m.upC 17 0 [16, 25] (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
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
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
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
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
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
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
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
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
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
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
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
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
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
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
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
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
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
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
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
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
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
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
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
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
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
  intro h23 h59 h80 h91 h95 h97 h111 h119 h128
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u123 := (R u59 Z3018 59)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u125 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u119 119) u123 123) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2457315 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3852,(R u1 Z8 1),(R u1 Z8 1)⟩,Z782,Z1790,Z2678⟩,⟨⟨Z302,Z3955,Z302,Z302⟩,Z1063,(R (R Z2005 u111 111) u119 119),(R u125 Z2944 125)⟩,⟨⟨(R u65 Z450 65),(R Z4031 u23 23),(R u65 Z450 65),(R u65 Z450 65)⟩,Z1247,(R u98 Z2160 98),(R u125 Z3208 125)⟩,⟨⟨Z626,Z4113,Z626,Z626⟩,(R u125 Z1482 125),Z2337,Z3618⟩⟩,⟨⟨⟨Z113,Z3897,Z113,Z113⟩,(R u18 (R u1 Z836 1) 18),(R u98 Z1836 98),(R u125 Z2731 125)⟩,⟨⟨Z336,Z3975,Z336,Z336⟩,(R u82 Z1113 82),Z2041,Z3015⟩,⟨⟨Z513,(R Z4048 u91 91),Z513,Z513⟩,(R u18 Z1306 18),(R (R Z2221 u111 111) u123 123),Z3339⟩,⟨⟨Z652,Z4129,Z652,Z652⟩,Z1529,Z2371,Z3684⟩⟩,⟨⟨⟨Z185,Z3917,Z185,Z185⟩,(R u82 Z909 82),Z1886,Z2781⟩,⟨⟨Z382,Z3995,Z382,Z382⟩,(R (R Z1181 u95 95) u119 119),Z2060,(R u59 Z3074 59)⟩,⟨⟨Z551,Z4065,Z551,Z551⟩,(R u59 Z1357 59),Z2257,Z3456⟩,⟨⟨Z702,Z4146,Z702,Z702⟩,Z1620,(R (R Z2482 u111 111) u128 128),Z3759⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3935,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z998 82),(R u98 Z1942 98),(R (R Z2884 u55 55) u64 64)⟩,⟨⟨(R u1 Z408 1),Z4014,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1217,(R Z2112 u97 97),(R u127 (R u125 Z3152 125) 127)⟩,⟨⟨Z601,Z4091,Z601,Z601⟩,Z1436,Z2285,Z3553⟩,⟨⟨Z724,Z4162,Z724,Z724⟩,(R u98 Z1735 98),(R u98 (R u82 Z2583 82) 98),Z3809⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3861,(R u65 Z24 65),(R u65 Z24 65)⟩,Z786,(R Z1795 u97 97),Z2682⟩,⟨⟨Z309,Z3959,Z309,Z309⟩,Z1072,(R (R Z2010 u111 111) u119 119),Z2965⟩,⟨⟨Z460,(R Z4035 u91 91),Z460,Z460⟩,Z1267,(R u59 Z2173 59),Z3221⟩,⟨⟨Z632,Z4117,Z632,Z632⟩,Z1501,Z2345,Z3633⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3902,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 (R u65 Z862 65) 82),(R u98 Z1840 98),(R u125 Z2743 125)⟩,⟨⟨Z343,Z3979,Z343,Z343⟩,(R u82 Z1120 82),Z2045,(R u63 (R u59 Z3023 59) 63)⟩,⟨⟨Z522,Z4053,Z522,Z522⟩,(R u82 Z1322 82),Z2235,Z3359⟩,⟨⟨Z657,Z4133,Z657,Z657⟩,Z1538,Z2377,Z3703⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3921,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 (R Z916 u66 66) 82),(R Z1901 u97 97),Z2794⟩,⟨⟨Z389,Z3999,Z389,Z389⟩,Z1198,Z2064,Z3085⟩,⟨⟨(R Z564 u91 91),Z4070,(R Z564 u91 91),(R Z564 u91 91)⟩,Z1399,Z2262,Z3463⟩,⟨⟨Z706,Z4150,Z706,Z706⟩,(R (R Z1631 u31 31) u64 64),(R (R Z2487 u80 80) u128 128),Z3764⟩⟩,⟨⟨⟨(R Z270 u2 2),Z3939,(R Z270 u2 2),(R Z270 u2 2)⟩,(R u82 Z1008 82),(R u98 Z1949 98),(R (R Z2906 u119 119) u128 128)⟩,⟨⟨(R u1 Z423 1),(R Z4018 u23 23),(R u1 Z423 1),(R u1 Z423 1)⟩,Z1224,(R u34 Z2119 34),(R u127 (R u125 Z3162 125) 127)⟩,⟨⟨Z611,Z4099,Z611,Z611⟩,Z1440,(R (R Z2300 u47 47) u61 61),Z3572⟩,⟨⟨(R (R Z750 u31 31) u47 47),Z4166,(R (R Z750 u31 31) u47 47),(R (R Z750 u31 31) u47 47)⟩,(R u98 Z1740 98),(R u59 Z2602 59),Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3874,(R u65 Z29 65),(R u65 Z29 65)⟩,Z790,(R u34 Z1810 34),Z2696⟩,⟨⟨Z328,(R Z3964 u91 91),Z328,Z328⟩,(R u18 Z1087 18),Z2019,Z2978⟩,⟨⟨Z486,(R Z4040 u91 91),Z486,Z486⟩,(R Z1287 u91 91),(R u59 Z2186 59),Z3319⟩,⟨⟨Z638,Z4121,Z638,Z638⟩,Z1507,Z2358,Z3641⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3908,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z887 18),Z1854,Z2753⟩,⟨⟨Z348,(R Z3983 u91 91),Z348,Z348⟩,Z1158,Z2052,(R u63 (R u59 Z3030 59) 63)⟩,⟨⟨Z530,Z4057,Z530,Z530⟩,(R u82 Z1329 82),Z2242,Z3405⟩,⟨⟨Z668,Z4137,Z668,Z668⟩,Z1542,Z2435,Z3733⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3925,(R u1 Z207 1),(R u1 Z207 1)⟩,(R Z964 u91 91),(R u34 Z1910 34),Z2801⟩,⟨⟨Z398,Z4006,Z398,Z398⟩,Z1202,Z2088,Z3113⟩,⟨⟨Z586,Z4075,Z586,Z586⟩,Z1406,Z2268,Z3488⟩,⟨⟨Z716,Z4154,Z716,Z716⟩,(R (R (R Z1656 u80 80) u95 95) u128 128),(R Z2537 u97 97),Z3793⟩⟩,⟨⟨⟨Z281,(R Z3944 u91 91),Z281,Z281⟩,(R u82 Z1012 82),Z1962,(R Z2911 u128 128)⟩,⟨⟨(R u65 Z434 65),(R Z4023 u23 23),(R u65 Z434 65),(R u65 Z434 65)⟩,Z1228,(R u34 Z2137 34),(R u127 (R u125 Z3166 125) 127)⟩,⟨⟨(R Z616 u80 80),Z4105,(R Z616 u80 80),(R Z616 u80 80)⟩,(R Z1444 u91 91),(R u125 Z2322 125),Z3595⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),Z1753,Z2636,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z3879,(R u1 Z92 1),(R u1 Z92 1)⟩,Z794,(R u98 Z1826 98),Z2710⟩,⟨⟨Z332,Z3970,Z332,Z332⟩,(R u82 Z1103 82),Z2028,Z2995⟩,⟨⟨(R Z507 u66 66),(R Z4044 u91 91),(R Z507 u66 66),(R Z507 u66 66)⟩,(R u18 Z1297 18),Z2211,Z3327⟩,⟨⟨Z647,Z4125,Z647,Z647⟩,Z1516,Z2367,Z3661⟩⟩,⟨⟨⟨Z172,Z3913,Z172,Z172⟩,(R u82 Z902 82),Z1877,Z2767⟩,⟨⟨Z369,Z3987,Z369,Z369⟩,(R (R Z1177 u95 95) u119 119),Z2056,(R u63 (R u59 Z3037 59) 63)⟩,⟨⟨Z542,Z4061,Z542,Z542⟩,Z1337,Z2253,Z3439⟩,⟨⟨Z677,Z4141,Z677,Z677⟩,Z1549,(R (R Z2459 u47 47) u64 64),Z3741⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3931,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u18 Z981 18),(R u98 Z1932 98),Z2859⟩,⟨⟨(R Z403 u80 80),Z4010,(R Z403 u80 80),(R Z403 u80 80)⟩,Z1213,Z2096,(R (R Z3120 u123 123) u128 128)⟩,⟨⟨Z594,Z4079,Z594,Z594⟩,Z1413,Z2273,Z3495⟩,⟨⟨(R Z720 u80 80),Z4158,(R Z720 u80 80),(R Z720 u80 80)⟩,(R u34 (R u1 Z1668 1) 34),(R u34 (R u18 Z2557 18) 34),Z3801⟩⟩,⟨⟨⟨Z293,Z3950,Z293,Z293⟩,(R Z1046 u23 23),(R (R Z1984 u47 47) u55 55),(R u59 Z2916 59)⟩,⟨⟨(R u65 Z443 65),(R Z4027 u23 23),(R u65 Z443 65),(R u65 Z443 65)⟩,Z1233,(R u98 Z2152 98),(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z620,Z4109,Z620,Z620⟩,(R (R Z1469 u31 31) u61 61),Z2331,Z3614⟩,⟨Z778,Z1778,(R (R Z2646 u119 119) u123 123),Z3847⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3854,(R u1 Z9 1),(R u1 Z9 1)⟩,Z783,Z1791,Z2679⟩,⟨⟨Z304,Z3956,Z304,Z304⟩,Z1064,(R Z2007 u119 119),Z2946⟩,⟨⟨(R u65 Z452 65),(R Z4032 u23 23),(R u65 Z452 65),(R u65 Z452 65)⟩,Z1248,(R u98 Z2161 98),(R u125 Z3209 125)⟩,⟨⟨Z628,Z4114,Z628,Z628⟩,(R u125 Z1493 125),Z2339,Z3619⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3899,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u18 (R u1 Z838 1) 18),(R u98 Z1837 98),Z2733⟩,⟨⟨Z340,Z3976,Z340,Z340⟩,(R u82 Z1114 82),Z2042,Z3016⟩,⟨⟨Z517,(R Z4049 u91 91),Z517,Z517⟩,Z1311,(R (R Z2222 u111 111) u123 123),Z3341⟩,⟨⟨Z653,Z4130,Z653,Z653⟩,Z1530,Z2374,Z3686⟩⟩,⟨⟨⟨Z186,Z3918,Z186,Z186⟩,(R u82 Z910 82),Z1892,Z2782⟩,⟨⟨Z383,Z3996,Z383,Z383⟩,Z1182,Z2061,(R u59 Z3075 59)⟩,⟨⟨Z556,Z4067,Z556,Z556⟩,(R Z1362 u31 31),Z2258,Z3458⟩,⟨⟨Z703,Z4147,Z703,Z703⟩,(R (R Z1628 u31 31) u64 64),(R (R (R Z2484 u80 80) u111 111) u128 128),Z3761⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3936,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z999 82),(R u98 Z1943 98),Z2898⟩,⟨⟨(R u1 Z411 1),Z4015,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1218,(R Z2115 u97 97),(R u127 (R u125 Z3153 125) 127)⟩,⟨⟨Z605,Z4093,Z605,Z605⟩,Z1437,Z2294,Z3560⟩,⟨⟨(R (R Z747 u31 31) u47 47),Z4163,(R (R Z747 u31 31) u47 47),(R (R Z747 u31 31) u47 47)⟩,(R u98 Z1736 98),(R u98 (R u82 Z2586 82) 98),Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3866,(R u65 Z25 65),(R u65 Z25 65)⟩,Z787,(R Z1796 u97 97),Z2690⟩,⟨⟨Z315,Z3960,Z315,Z315⟩,Z1074,Z2011,Z2966⟩,⟨⟨Z462,(R Z4036 u91 91),Z462,Z462⟩,Z1271,(R u59 Z2180 59),(R Z3229 u128 128)⟩,⟨⟨Z633,Z4118,Z633,Z633⟩,Z1502,Z2354,Z3635⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3903,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 (R u65 Z864 65) 82),(R u98 Z1841 98),Z2745⟩,⟨⟨Z344,Z3980,Z344,Z344⟩,(R u82 Z1121 82),Z2046,(R u63 (R u59 Z3024 59) 63)⟩,⟨⟨Z524,Z4054,Z524,Z524⟩,(R u82 Z1323 82),Z2236,Z3380⟩,⟨⟨Z658,Z4134,Z658,Z658⟩,Z1539,Z2378,Z3704⟩⟩,⟨⟨⟨Z194,(R Z3922 u23 23),Z194,Z194⟩,Z917,(R Z1903 u97 97),Z2795⟩,⟨⟨Z391,Z4000,Z391,Z391⟩,Z1199,Z2070,Z3091⟩,⟨⟨Z565,Z4072,Z565,Z565⟩,Z1400,Z2265,Z3464⟩,⟨⟨Z707,Z4151,Z707,Z707⟩,(R (R Z1653 u80 80) u95 95),Z2488,Z3765⟩⟩,⟨⟨⟨Z275,Z3940,Z275,Z275⟩,(R u82 Z1009 82),(R u98 Z1950 98),(R (R Z2907 u119 119) u128 128)⟩,⟨⟨(R u1 Z424 1),(R Z4019 u23 23),(R u1 Z424 1),(R u1 Z424 1)⟩,Z1225,(R u34 Z2125 34),(R u127 (R u125 Z3163 125) 127)⟩,⟨⟨(R Z612 u80 80),Z4101,(R Z612 u80 80),(R Z612 u80 80)⟩,(R Z1441 u91 91),(R (R Z2302 u47 47) u61 61),Z3582⟩,⟨⟨Z761,Z4167,Z761,Z761⟩,(R u98 Z1742 98),Z2623,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3875,(R u65 Z31 65),(R u65 Z31 65)⟩,Z791,(R u34 Z1811 34),Z2697⟩,⟨⟨Z329,Z3965,Z329,Z329⟩,(R u18 Z1089 18),Z2020,Z2989⟩,⟨⟨Z491,(R Z4041 u91 91),Z491,Z491⟩,Z1288,Z2198,Z3321⟩,⟨⟨Z639,Z4122,Z639,Z639⟩,Z1510,Z2359,Z3642⟩⟩,⟨⟨⟨Z158,Z3909,Z158,Z158⟩,(R u18 Z890 18),Z1866,Z2755⟩,⟨⟨Z349,(R Z3984 u91 91),Z349,Z349⟩,Z1161,Z2053,(R u63 (R u59 Z3031 59) 63)⟩,⟨⟨Z531,Z4058,Z531,Z531⟩,(R u82 Z1331 82),Z2247,Z3420⟩,⟨⟨Z669,Z4138,Z669,Z669⟩,Z1545,Z2453,Z3735⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3928,(R u1 Z211 1),(R u1 Z211 1)⟩,(R Z967 u91 91),(R u34 Z1911 34),Z2802⟩,⟨⟨(R Z400 u80 80),Z4007,(R Z400 u80 80),(R Z400 u80 80)⟩,Z1210,Z2091,Z3117⟩,⟨⟨Z588,Z4076,Z588,Z588⟩,Z1407,Z2269,Z3489⟩,⟨⟨Z717,Z4155,Z717,Z717⟩,(R (R (R Z1657 u80 80) u95 95) u128 128),(R Z2538 u97 97),Z3794⟩⟩,⟨⟨⟨Z282,Z3945,Z282,Z282⟩,Z1023,(R (R Z1979 u47 47) u55 55),Z2912⟩,⟨⟨(R u65 Z437 65),(R Z4024 u23 23),(R u65 Z437 65),(R u65 Z437 65)⟩,Z1229,(R u98 Z2145 98),(R u125 Z3175 125)⟩,⟨⟨(R Z617 u80 80),Z4106,(R Z617 u80 80),(R Z617 u80 80)⟩,(R Z1445 u91 91),(R Z2324 u111 111),Z3596⟩,⟨(R (R (R Z774 u80 80) u95 95) u111 111),Z1765,(R (R Z2641 u119 119) u123 123),Z3831⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3881,(R u1 Z99 1),(R u1 Z99 1)⟩,Z795,(R u98 Z1827 98),(R (R Z2721 u55 55) u61 61)⟩,⟨⟨Z333,Z3971,Z333,Z333⟩,(R u82 Z1107 82),Z2031,Z3003⟩,⟨⟨(R Z509 u66 66),(R Z4045 u91 91),(R Z509 u66 66),(R Z509 u66 66)⟩,(R u18 Z1299 18),(R (R Z2217 u111 111) u123 123),Z3328⟩,⟨⟨Z648,Z4126,Z648,Z648⟩,Z1525,Z2368,Z3665⟩⟩,⟨⟨⟨Z175,Z3914,Z175,Z175⟩,(R u82 Z903 82),Z1880,Z2768⟩,⟨⟨Z377,Z3988,Z377,Z377⟩,(R Z1178 u119 119),Z2057,(R u59 Z3042 59)⟩,⟨⟨Z543,Z4062,Z543,Z543⟩,(R u59 Z1345 59),Z2254,Z3445⟩,⟨⟨Z692,Z4142,Z692,Z692⟩,Z1550,(R (R Z2460 u47 47) u64 64),Z3745⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3932,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u18 Z983 18),(R u98 Z1936 98),(R (R Z2880 u55 55) u64 64)⟩,⟨⟨(R Z404 u80 80),Z4011,(R Z404 u80 80),(R Z404 u80 80)⟩,Z1214,Z2102,(R Z3121 u123 123)⟩,⟨⟨Z595,Z4081,Z595,Z595⟩,Z1418,Z2275,Z3496⟩,⟨⟨(R Z721 u80 80),Z4159,(R Z721 u80 80),(R Z721 u80 80)⟩,(R u34 (R u1 Z1669 1) 34),(R u34 (R u18 Z2560 18) 34),Z3803⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3951,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1051,Z1988,Z2922⟩,⟨⟨(R u65 Z446 65),(R Z4028 u23 23),(R u65 Z446 65),(R u65 Z446 65)⟩,Z1234,(R u98 Z2154 98),(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z621,Z4110,Z621,Z621⟩,(R (R Z1470 u31 31) u61 61),Z2332,Z3615⟩,⟨Z779,Z1780,Z2647,Z3848⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3857,(R u1 Z10 1),(R u1 Z10 1)⟩,Z784,Z1792,Z2680⟩,⟨⟨Z305,Z3957,Z305,Z305⟩,Z1065,(R (R Z2008 u111 111) u119 119),(R u125 Z2955 125)⟩,⟨⟨Z455,(R Z4033 u23 23),Z455,Z455⟩,Z1254,Z2166,(R u125 Z3211 125)⟩,⟨⟨Z630,Z4115,Z630,Z630⟩,(R Z1494 u95 95),Z2341,Z3620⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3900 u23 23),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u18 (R u1 Z840 1) 18),(R u98 Z1838 98),(R u125 Z2735 125)⟩,⟨⟨Z341,Z3977,Z341,Z341⟩,(R u82 Z1115 82),Z2043,Z3017⟩,⟨⟨Z518,Z4050,Z518,Z518⟩,(R u82 Z1316 82),Z2223,Z3343⟩,⟨⟨Z654,Z4131,Z654,Z654⟩,Z1532,Z2375,Z3688⟩⟩,⟨⟨⟨Z187,Z3919,Z187,Z187⟩,(R u82 Z912 82),Z1893,Z2783⟩,⟨⟨Z385,Z3997,Z385,Z385⟩,Z1196,Z2062,(R u59 Z3079 59)⟩,⟨⟨(R Z559 u91 91),Z4068,(R Z559 u91 91),(R Z559 u91 91)⟩,Z1394,Z2259,Z3460⟩,⟨⟨Z704,Z4148,Z704,Z704⟩,(R (R Z1629 u31 31) u64 64),(R (R (R Z2485 u80 80) u111 111) u128 128),Z3762⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3937,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z1000 82),(R u98 Z1944 98),Z2901⟩,⟨⟨(R u1 Z420 1),Z4016,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1222,(R Z2116 u97 97),(R u127 (R u125 Z3154 125) 127)⟩,⟨⟨Z606,Z4095,Z606,Z606⟩,Z1438,(R (R Z2297 u47 47) u61 61),Z3561⟩,⟨⟨(R (R Z748 u31 31) u47 47),Z4164,(R (R Z748 u31 31) u47 47),(R (R Z748 u31 31) u47 47)⟩,(R u98 Z1737 98),(R u98 (R u82 Z2587 82) 98),Z3817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3868,(R u65 Z26 65),(R u65 Z26 65)⟩,Z788,(R u34 Z1801 34),Z2691⟩,⟨⟨Z318,Z3962,Z318,Z318⟩,(R u18 Z1077 18),Z2013,Z2972⟩,⟨⟨Z472,(R Z4038 u91 91),Z472,Z472⟩,(R Z1282 u91 91),(R u59 Z2184 59),Z3317⟩,⟨⟨Z634,Z4119,Z634,Z634⟩,Z1503,Z2356,Z3637⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3906,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 (R u65 Z866 65) 82),Z1850,(R u125 Z2746 125)⟩,⟨⟨Z345,(R Z3981 u23 23),Z345,Z345⟩,Z1126,Z2047,(R u63 (R u59 Z3025 59) 63)⟩,⟨⟨Z525,Z4055,Z525,Z525⟩,(R u82 Z1325 82),Z2240,Z3385⟩,⟨⟨Z659,Z4135,Z659,Z659⟩,Z1540,Z2379,Z3706⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z3923 u91 91),(R u1 Z195 1),(R u1 Z195 1)⟩,Z950,(R Z1904 u97 97),Z2799⟩,⟨⟨Z392,Z4004,Z392,Z392⟩,Z1200,Z2076,(R Z3097 u64 64)⟩,⟨⟨Z568,Z4073,Z568,Z568⟩,Z1401,Z2266,Z3465⟩,⟨⟨Z714,Z4152,Z714,Z714⟩,(R (R Z1654 u95 95) u128 128),Z2512,Z3767⟩⟩,⟨⟨⟨Z276,Z3942,Z276,Z276⟩,(R u82 Z1010 82),Z1955,(R (R Z2909 u119 119) u128 128)⟩,⟨⟨(R u1 Z426 1),(R Z4020 u23 23),(R u1 Z426 1),(R u1 Z426 1)⟩,Z1226,(R u34 Z2131 34),(R u127 (R u125 Z3164 125) 127)⟩,⟨⟨(R Z613 u80 80),Z4103,(R Z613 u80 80),(R Z613 u80 80)⟩,(R Z1442 u91 91),Z2307,Z3589⟩,⟨(R (R Z771 u80 80) u95 95),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2624,Z3828⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3877,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z792,(R u34 Z1813 34),Z2699⟩,⟨⟨Z330,Z3966,Z330,Z330⟩,(R u18 Z1094 18),Z2021,Z2992⟩,⟨⟨Z497,(R Z4042 u91 91),Z497,Z497⟩,(R u18 Z1290 18),Z2200,Z3323⟩,⟨⟨Z645,Z4123,Z645,Z645⟩,Z1513,Z2362,Z3644⟩⟩,⟨⟨⟨(R Z164 u2 2),Z3911,(R Z164 u2 2),(R Z164 u2 2)⟩,(R u18 (R Z900 u2 2) 18),Z1867,Z2761⟩,⟨⟨Z353,Z3985,Z353,Z353⟩,Z1167,Z2054,(R u63 (R u59 Z3035 59) 63)⟩,⟨⟨Z536,Z4059,Z536,Z536⟩,(R u82 Z1332 82),Z2250,Z3424⟩,⟨⟨Z670,Z4139,Z670,Z670⟩,Z1546,(R (R Z2456 u47 47) u64 64),Z3738⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3929,(R u65 Z221 65),(R u65 Z221 65)⟩,(R Z969 u91 91),(R u34 Z1918 34),Z2804⟩,⟨⟨(R Z401 u80 80),Z4008,(R Z401 u80 80),(R Z401 u80 80)⟩,Z1211,Z2093,(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z590,Z4077,Z590,Z590⟩,Z1411,Z2270,Z3491⟩,⟨⟨(R Z718 u80 80),Z4156,(R Z718 u80 80),(R Z718 u80 80)⟩,(R u34 (R u1 Z1663 1) 34),(R Z2539 u97 97),Z3799⟩⟩,⟨⟨⟨Z287,Z3946,Z287,Z287⟩,Z1032,(R (R Z1982 u47 47) u55 55),(R u59 Z2914 59)⟩,⟨⟨(R u65 Z440 65),(R Z4025 u23 23),(R u65 Z440 65),(R u65 Z440 65)⟩,Z1230,(R u98 Z2148 98),Z3177⟩,⟨⟨Z618,Z4107,Z618,Z618⟩,Z1447,Z2329,Z3604⟩,⟨(R (R (R Z775 u80 80) u95 95) u111 111),Z1770,(R (R Z2642 u119 119) u123 123),Z3832⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3895,(R u1 Z101 1),(R u1 Z101 1)⟩,Z796,(R u98 Z1828 98),(R (R Z2724 u55 55) u61 61)⟩,⟨⟨Z334,Z3972,Z334,Z334⟩,(R u82 Z1108 82),Z2039,Z3004⟩,⟨⟨(R Z510 u66 66),(R Z4046 u91 91),(R Z510 u66 66),(R Z510 u66 66)⟩,(R u18 Z1303 18),(R Z2218 u111 111),Z3335⟩,⟨⟨Z650,Z4127,Z650,Z650⟩,Z1527,Z2369,Z3680⟩⟩,⟨⟨⟨Z176,Z3915,Z176,Z176⟩,(R u82 Z906 82),Z1881,Z2778⟩,⟨⟨Z378,Z3993,Z378,Z378⟩,(R (R Z1179 u95 95) u119 119),Z2058,Z3071⟩,⟨⟨Z545,Z4063,Z545,Z545⟩,(R u59 Z1350 59),Z2255,Z3451⟩,⟨⟨Z694,Z4144,Z694,Z694⟩,Z1551,(R Z2461 u64 64),Z3756⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3933,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u18 Z985 18),(R u98 Z1937 98),(R (R Z2881 u55 55) u64 64)⟩,⟨⟨(R Z405 u80 80),Z4012,(R Z405 u80 80),(R Z405 u80 80)⟩,Z1215,Z2103,(R (R Z3122 u123 123) u128 128)⟩,⟨⟨Z599,Z4083,Z599,Z599⟩,Z1432,Z2276,Z3521⟩,⟨⟨Z722,Z4160,Z722,Z722⟩,(R u34 Z1720 34),(R u34 (R u18 Z2561 18) 34),Z3806⟩⟩,⟨⟨⟨(R Z298 u66 66),Z3952,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1052,Z1991,(R u59 Z2928 59)⟩,⟨⟨(R u65 Z447 65),(R Z4029 u23 23),(R u65 Z447 65),(R u65 Z447 65)⟩,Z1235,(R u98 Z2157 98),(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z622,Z4111,Z622,Z622⟩,(R (R Z1471 u31 31) u61 61),Z2333,Z3616⟩,⟨Z780,Z1781,Z2664,Z3849⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3858,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z785,(R Z1794 u97 97),Z2681⟩,⟨⟨Z307,Z3958,Z307,Z307⟩,Z1071,(R (R Z2009 u111 111) u119 119),(R Z2962 u123 123)⟩,⟨⟨Z459,(R Z4034 u91 91),Z459,Z459⟩,Z1259,Z2170,(R u125 Z3212 125)⟩,⟨⟨Z631,Z4116,Z631,Z631⟩,Z1500,Z2343,Z3632⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z3901 u91 91),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 (R u65 Z859 65) 82),(R u98 Z1839 98),Z2736⟩,⟨⟨Z342,Z3978,Z342,Z342⟩,(R u82 Z1119 82),Z2044,(R u63 (R u59 Z3019 59) 63)⟩,⟨⟨Z519,Z4051,Z519,Z519⟩,(R u82 Z1319 82),Z2229,Z3352⟩,⟨⟨Z656,Z4132,Z656,Z656⟩,Z1534,Z2376,Z3697⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3920,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u82 Z914 82),Z1894,Z2793⟩,⟨⟨Z386,Z3998,Z386,Z386⟩,Z1197,Z2063,(R u59 Z3081 59)⟩,⟨⟨(R Z562 u91 91),Z4069,(R Z562 u91 91),(R Z562 u91 91)⟩,Z1395,Z2261,Z3462⟩,⟨⟨Z705,Z4149,Z705,Z705⟩,(R (R Z1630 u31 31) u64 64),(R (R (R Z2486 u80 80) u111 111) u128 128),Z3763⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3938,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z1007 82),(R u98 Z1948 98),Z2904⟩,⟨⟨(R u1 Z421 1),(R (R Z4017 u23 23) u91 91),(R u1 Z421 1),(R u1 Z421 1)⟩,Z1223,Z2117,(R u127 (R u125 Z3161 125) 127)⟩,⟨⟨Z607,Z4097,Z607,Z607⟩,Z1439,(R (R Z2299 u47 47) u61 61),Z3568⟩,⟨⟨(R (R Z749 u31 31) u47 47),Z4165,(R (R Z749 u31 31) u47 47),(R (R Z749 u31 31) u47 47)⟩,(R u98 Z1739 98),Z2594,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3873,(R u65 Z28 65),(R u65 Z28 65)⟩,Z789,(R u34 Z1802 34),Z2695⟩,⟨⟨(R Z323 u23 23),(R Z3963 u23 23),(R Z323 u23 23),(R Z323 u23 23)⟩,(R u18 Z1081 18),Z2016,Z2977⟩,⟨⟨(R Z484 u2 2),(R Z4039 u91 91),(R Z484 u2 2),(R Z484 u2 2)⟩,(R Z1285 u91 91),Z2185,Z3318⟩,⟨⟨Z637,Z4120,Z637,Z637⟩,Z1504,Z2357,Z3639⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3907,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 Z886 18),Z1852,(R Z2749 u119 119)⟩,⟨⟨Z346,(R Z3982 u23 23),Z346,Z346⟩,Z1156,Z2051,(R u63 (R u59 Z3029 59) 63)⟩,⟨⟨Z529,Z4056,Z529,Z529⟩,(R u82 Z1328 82),Z2241,Z3395⟩,⟨⟨Z667,Z4136,Z667,Z667⟩,Z1541,Z2380,Z3726⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3924,(R u1 Z205 1),(R u1 Z205 1)⟩,Z962,Z1905,Z2800⟩,⟨⟨Z395,Z4005,Z395,Z395⟩,Z1201,Z2083,Z3111⟩,⟨⟨Z575,Z4074,Z575,Z575⟩,Z1404,Z2267,Z3467⟩,⟨⟨Z715,Z4153,Z715,Z715⟩,(R (R (R Z1655 u80 80) u95 95) u128 128),Z2525,Z3773⟩⟩,⟨⟨⟨Z277,(R Z3943 u23 23),Z277,Z277⟩,(R u82 Z1011 82),Z1958,(R (R Z2910 u119 119) u128 128)⟩,⟨⟨Z429,(R Z4022 u23 23),Z429,Z429⟩,Z1227,(R u34 Z2134 34),(R u127 (R u125 Z3165 125) 127)⟩,⟨⟨(R Z614 u80 80),Z4104,(R Z614 u80 80),(R Z614 u80 80)⟩,(R Z1443 u91 91),Z2309,Z3591⟩,⟨(R (R Z772 u80 80) u111 111),Z1746,Z2630,Z3829⟩⟩⟩,⟨⟨⟨⟨Z88,Z3878,Z88,Z88⟩,Z793,(R u34 Z1814 34),Z2700⟩,⟨⟨Z331,Z3969,Z331,Z331⟩,(R u18 Z1095 18),Z2025,Z2994⟩,⟨⟨Z498,(R Z4043 u91 91),Z498,Z498⟩,(R u18 Z1296 18),Z2205,Z3325⟩,⟨⟨Z646,Z4124,Z646,Z646⟩,Z1515,Z2364,Z3651⟩⟩,⟨⟨⟨(R Z165 u2 2),Z3912,(R Z165 u2 2),(R Z165 u2 2)⟩,(R u82 Z901 82),Z1872,Z2762⟩,⟨⟨Z356,Z3986,Z356,Z356⟩,(R Z1176 u95 95),Z2055,(R u63 (R u59 Z3036 59) 63)⟩,⟨⟨Z539,Z4060,Z539,Z539⟩,(R u82 Z1334 82),Z2252,Z3434⟩,⟨⟨Z671,Z4140,Z671,Z671⟩,Z1548,(R (R Z2458 u47 47) u64 64),Z3739⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3930,(R u65 Z225 65),(R u65 Z225 65)⟩,Z970,(R u34 Z1922 34),Z2805⟩,⟨⟨Z402,Z4009,Z402,Z402⟩,Z1212,Z2094,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z593,Z4078,Z593,Z593⟩,Z1412,Z2271,Z3493⟩,⟨⟨(R Z719 u80 80),Z4157,(R Z719 u80 80),(R Z719 u80 80)⟩,(R u34 (R u1 Z1666 1) 34),(R u34 (R u18 Z2551 18) 34),Z3800⟩⟩,⟨⟨⟨Z288,Z3949,Z288,Z288⟩,Z1043,(R (R Z1983 u47 47) u55 55),(R u59 Z2915 59)⟩,⟨⟨(R u65 Z441 65),(R Z4026 u23 23),(R u65 Z441 65),(R u65 Z441 65)⟩,Z1232,(R u98 Z2151 98),(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z619,Z4108,Z619,Z619⟩,Z1455,Z2330,Z3613⟩,⟨(R (R Z776 u95 95) u111 111),Z1777,(R (R Z2645 u119 119) u123 123),Z3842⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z3896,(R u1 Z104 1),(R u1 Z104 1)⟩,Z797,(R u98 Z1829 98),(R (R Z2726 u55 55) u61 61)⟩,⟨⟨Z335,Z3974,Z335,Z335⟩,(R u82 Z1109 82),Z2040,Z3007⟩,⟨⟨Z512,(R Z4047 u91 91),Z512,Z512⟩,(R u18 Z1305 18),(R (R Z2219 u111 111) u123 123),Z3337⟩,⟨⟨Z651,Z4128,Z651,Z651⟩,Z1528,Z2370,Z3682⟩⟩,⟨⟨⟨Z184,Z3916,Z184,Z184⟩,(R u82 Z907 82),Z1882,Z2779⟩,⟨⟨Z380,Z3994,Z380,Z380⟩,(R (R Z1180 u95 95) u119 119),Z2059,(R u59 Z3073 59)⟩,⟨⟨Z547,Z4064,Z547,Z547⟩,(R u59 Z1351 59),Z2256,Z3452⟩,⟨⟨Z695,Z4145,Z695,Z695⟩,Z1606,Z2472,Z3758⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3934,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z997 82),(R u98 Z1938 98),(R (R Z2883 u55 55) u64 64)⟩,⟨⟨Z406,Z4013,Z406,Z406⟩,Z1216,Z2106,(R u127 (R u125 Z3151 125) 127)⟩,⟨⟨Z600,Z4085,Z600,Z600⟩,Z1433,Z2283,Z3524⟩,⟨⟨(R Z723 u80 80),Z4161,(R Z723 u80 80),(R Z723 u80 80)⟩,(R u34 (R Z1729 u2 2) 34),(R u98 (R u82 Z2577 82) 98),Z3808⟩⟩,⟨⟨⟨Z300,Z3954,Z300,Z300⟩,Z1053,Z1997,(R u125 Z2943 125)⟩,⟨⟨(R u65 Z449 65),(R Z4030 u23 23),(R u65 Z449 65),(R u65 Z449 65)⟩,Z1236,(R u98 Z2158 98),(R Z3202 u61 61)⟩,⟨⟨Z625,Z4112,Z625,Z625⟩,(R (R Z1473 u31 31) u61 61),Z2335,Z3617⟩,⟨Z781,Z1789,Z2671,Z3850⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
