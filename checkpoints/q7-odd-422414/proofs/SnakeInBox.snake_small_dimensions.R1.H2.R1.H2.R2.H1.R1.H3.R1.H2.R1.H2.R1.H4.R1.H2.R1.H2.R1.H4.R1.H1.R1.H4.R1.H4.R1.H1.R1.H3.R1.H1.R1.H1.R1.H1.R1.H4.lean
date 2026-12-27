import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s1314897 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 126455514972206) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 15637749927) (lf 133605092909203) (lf 1990771)) (node (node (lf 96217938911371) (lf 126458870415456) (lf 96217938911371) (lf 96217938911371)) (lf 8855234388183685070992) (lf 136903761928345) (lf 3326211)) (node (lf 88520954929289) (lf 1745091) (lf 12986944727638820388896) (lf 3309923)) (node (lf 999887088878043278) (lf 14832771277) (lf 9150666052578913616040) (lf 133051108442136))) (node (node (node (lf 13355786375) (lf 136351925076026) (lf 13355786375) (lf 13355786375)) (lf 129205167055019) (lf 14564368533) (lf 136905641320661)) (node (node (lf 7674566190327676371080) (lf 138553901154406) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 2007221) (lf 122610245066955) (lf 3522847)) (node (lf 50031738740763) (lf 127008023060679) (lf 106994141370980030466244642) (lf 3178869)) (node (lf 88521357598865) (lf 131405532684431) (lf 1071986469458493610) (lf 133051376877596))) (node (node (node (lf 5033287691) (lf 16913031292) (lf 5033287691) (lf 5033287691)) (lf 26941189349415) (lf 999917878962176198) (lf 136905574121688)) (node (lf 954862087250813074) (lf 102816283967642) (lf 53332555702301) (lf 3547567)) (node (lf 6862900449933387776138) (lf 15638012103) (lf 1612345848116068390) (lf 86871082516496)) (node (lf 1368227) (lf 62127843385361) (lf 132507057627309) (lf 128653464518686))) (node (node (node (lf 918828892453707914) (lf 126458199326806) (lf 918828892453707914) (lf 918828892453707914)) (lf 1071952929991475342) (lf 66526963769369) (lf 2072701)) (node (lf 118207768879239) (lf 1135009372759752860) (lf 9298154428528259072156) (lf 3277139)) (node (lf 8117288054694580748428) (lf 120410282221707) (lf 62129454243913) (lf 136349106503696)) (node (lf 10846892702916925472774) (lf 8855378520966094717072) (lf 8855513644349823500462) (lf 15704809578)))) (node (node (node (node (lf 1597575) (lf 136351119769646) (lf 1597575) (lf 1597575)) (lf 1044931881915957384) (lf 8929206032956583854226) (lf 134706483585203)) (node (node (lf 113811198828687) (lf 136354475212896) (lf 113811198828687) (lf 113811198828687)) (lf 16308936883) (lf 9150562459341049888920) (lf 3514795)) (node (lf 972865490711134356) (lf 1745101) (lf 123710025212065) (lf 3506535)) (node (lf 18144022470681) (lf 14832738445) (lf 7181262891) (lf 10940022812))) (node (node (node (lf 11208417415) (lf 14362001475) (lf 11208417415) (lf 11208417415)) (lf 8633913991695816810658) (lf 1761367) (lf 134706483601589)) (node (node (lf 10134659219) (lf 138554169589866) (lf 10134659219) (lf 10134659219)) (lf 1458326) (lf 999920078253867162) (lf 3326245)) (node (lf 102814874558611) (lf 118211393151111) (lf 8929278099347788546210) (lf 3375481)) (node (lf 15100813471) (lf 8781650092566125297806) (lf 68727060930667) (lf 10940039198))) (node (node (node (lf 11476770955) (lf 13825253454) (lf 11476770955) (lf 11476770955)) (lf 1360113478899384334) (lf 999917878962077846) (lf 16712007896)) (node (lf 47830433718291) (lf 2072763) (lf 139103322218715) (lf 3293509)) (node (lf 8043618171440365453450) (lf 15638143177) (lf 131407277777095) (lf 102264245534736)) (node (lf 827437) (lf 123709085573321) (lf 9298226494919463764140) (lf 138549069316126))) (node (node (node (lf 25840603766799) (lf 136353804124246) (lf 25840603766799) (lf 25840603766799)) (lf 132503030849709) (lf 123709622509769) (lf 1711436585663037532)) (node (lf 14429642899) (lf 614467) (lf 15101321423) (lf 3473751)) (node (lf 1288047087694594062) (lf 129206509461643) (lf 132506789404873) (lf 10939990040)) (node (lf 11342766215) (lf 1728595) (lf 1657386792527921200) (lf 16643981347)))) (node (node (node (node (lf 1335443) (lf 117660227125306) (lf 1335443) (lf 1335443)) (lf 58827831894059) (lf 5704933397) (lf 134156727763122)) (node (node (lf 7600842271574581174406) (lf 16108003440) (lf 7600842271574581174406) (lf 7600842271574581174406)) (lf 16308920467) (lf 6241869907) (lf 3522841)) (node (lf 1269787) (lf 1630279) (lf 123709890961569) (lf 3285391)) (node (lf 53328528793625) (lf 1504246261309063238) (lf 130307900334283) (lf 113260167282716))) (node (node (node (lf 9740205152083120300038) (lf 15033983072) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 11879686315) (lf 1540278906820018198) (lf 9298262528114529304756)) (node (node (lf 12013723795) (lf 136355683172466) (lf 12013723795) (lf 12013723795)) (lf 66524279021593) (lf 1810525) (lf 3326251)) (node (lf 120409073885339) (lf 8486430125394151096454) (lf 958565) (lf 3506553)) (node (lf 10805780625) (lf 62127843434573) (lf 139104396091627) (lf 13087522846))) (node (node (node (lf 11476885643) (lf 131955220676686) (lf 11476885643) (lf 11476885643)) (lf 131403519221927) (lf 66526426882133) (lf 1024091)) (node (lf 47830836371475) (lf 16980074653) (lf 121510733389981) (lf 3244363)) (node (lf 10805813403) (lf 1663051) (lf 131407143297191) (lf 117657408552976)) (node (lf 1417385) (lf 123709085556881) (lf 16175194319) (lf 1597603))) (node (node (node (lf 25840603750407) (lf 15369715802) (lf 25840603750407) (lf 25840603750407)) (lf 16174686383) (lf 119311441666201) (lf 139104597410012)) (node (lf 14429642887) (lf 1663171) (lf 14967070879) (lf 3375457)) (node (lf 88521357615247) (lf 1679437) (lf 128108608430249) (lf 113259898847256)) (node (lf 15503581351) (lf 50033618214931) (lf 132507191877809) (lf 11677491246)))) (node (node (node (node (lf 2617434119) (lf 126456320278586) (lf 2617434119) (lf 2617434119)) (lf 129204361732267) (lf 16443416787) (lf 68727597867093)) (node (node (lf 97316511015049) (lf 128658296356966) (lf 97316511015049) (lf 97316511015049)) (lf 1482931) (lf 6107586587) (lf 3408159)) (node (lf 50029859676187) (lf 47834057990151) (lf 1013431976714698912) (lf 3457393)) (node (lf 53328528777233) (lf 131405666967755) (lf 131407411962027) (lf 15369207836))) (node (node (node (lf 110512261177481) (lf 16241279043) (lf 110512261177481) (lf 110512261177481)) (lf 15906250925) (lf 119311441649815) (lf 1693419988130267192)) (node (lf 14161436819) (lf 12550824107) (lf 68725718605853) (lf 3522863)) (node (lf 120407194820747) (lf 5436416071) (lf 2007269) (lf 3416479)) (node (lf 8264866511433774596240) (lf 53331750412305) (lf 139104127639725) (lf 123155906297886))) (node (node (node (lf 15944059559947) (lf 119861129461846) (lf 15944059559947) (lf 15944059559947)) (lf 792729753094504590) (lf 66526426882121) (lf 942139)) (node (lf 87421443301511) (lf 2072749) (lf 9298167940976811344076) (lf 3440975)) (node (lf 10805813389) (lf 99740291233316286277107722) (lf 1071984270166769830) (lf 126453501706256)) (node (lf 1876141) (lf 132505178546321) (lf 16040943791) (lf 14630469667))) (node (node (node (lf 113809185431691) (lf 133055537627226) (lf 113809185431691) (lf 113809185431691)) (lf 11879653521) (lf 136903762026649) (lf 3187075)) (node (lf 31337759301641) (lf 696397) (lf 8265145767599913156766) (lf 3490145)) (node (lf 87421577519247) (lf 7315628109) (lf 136904835670185) (lf 15369175064)) (node (lf 7046766631) (lf 133605361361107) (lf 1085498367919587504) (lf 119858445107246))))) (node (node (node (node (node (lf 1138823) (lf 128654538260526) (lf 1138823) (lf 1138823)) (lf 11879653513) (lf 133605361344659) (lf 7852679251)) (node (node (lf 113810124955787) (lf 128657893703776) (lf 113810124955787) (lf 113810124955787)) (lf 1466419) (lf 9150593986187843240136) (lf 3350935)) (node (lf 119307817394327) (lf 1679561) (lf 1585320401323098144) (lf 3359079)) (node (lf 999887088878010510) (lf 15906513101) (lf 1925227) (lf 136349643374616))) (node (node (node (lf 10134610055) (lf 138550948364346) (lf 10134610055) (lf 10134610055)) (lf 129204361715851) (lf 16443482325) (lf 136905641320629)) (node (node (lf 7674638247921714299016) (lf 131957099724906) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 12013854871) (lf 120410684874907) (lf 3178789)) (node (lf 85232590957988797898440714) (lf 118210990497927) (lf 133606435250403) (lf 3309941)) (node (lf 10805829785) (lf 8781650092566125297862) (lf 1062978719843958954) (lf 136349911810076))) (node (node (node (lf 5033517067) (lf 117661569302606) (lf 5033517067) (lf 5033517067)) (lf 26941189316623) (lf 8191327264458147414166) (lf 16712106216)) (node (lf 954862087519248530) (lf 1532085) (lf 68725987057693) (lf 3178821)) (node (lf 8043492070650799079562) (lf 13490512009) (lf 1612345298024710182) (lf 9663963152)) (node (lf 1400995) (lf 62128917192721) (lf 139104127393965) (lf 131951999451166))) (node (node (node (lf 918828892453732493) (lf 128657222615126) (lf 918828892453732493) (lf 918828892453732493)) (lf 1450033) (lf 123709622509781) (lf 8389566573)) (node (lf 14429659287) (lf 1450145) (lf 9298167940976408625308) (lf 3342675)) (node (lf 1302559) (lf 129206375243915) (lf 66527500755017) (lf 138548129792016)) (node (lf 10847144904496058220550) (lf 8855446076609906966672) (lf 1974385) (lf 16107462768)))) (node (node (node (node (lf 1204363) (lf 138550143057966) (lf 1204363) (lf 1204363)) (lf 1400875) (lf 1744981) (lf 133605898215603)) (node (node (lf 7600770206283894702214) (lf 138553498501216) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 133603213615283) (lf 9150593986187843141784) (lf 3547567)) (node (lf 972861642219094152) (lf 1876173) (lf 123710025179297) (lf 3178861)) (node (lf 18144022470673) (lf 15906480269) (lf 131407546245347) (lf 95667980976156))) (node (node (node (lf 13355901063) (lf 14362894422) (lf 13355901063) (lf 13355901063)) (lf 8633859947400709554314) (lf 1540279456911474758) (lf 139104933028053)) (node (node (lf 10403094675) (lf 133057014022256) (lf 10403094675) (lf 10403094675)) (lf 1360022) (lf 999920078253801626) (lf 3162407)) (node (lf 120407060603027) (lf 127007486173319) (lf 827491) (lf 3424633)) (node (lf 10805813401) (lf 8781650092566125265038) (lf 68727060930637) (lf 95668115193886))) (node (node (node (lf 10403045515) (lf 15369617486) (lf 10403045515) (lf 10403045515)) (lf 1360112928808026126) (lf 999917328870719638) (lf 136905574121688)) (node (lf 17044108140551) (lf 16980074677) (lf 139103053766869) (lf 3342661)) (node (lf 1286173) (lf 14564270217) (lf 131407277777063) (lf 9664225296)) (node (lf 10773348927599370633250) (lf 132506252353743) (lf 9298240007367613317292) (lf 11677319203))) (node (node (node (lf 43432789811215) (lf 138552827412566) (lf 43432789811215) (lf 43432789811215)) (lf 11879702697) (lf 136904298930391) (lf 139104664527069)) (node (lf 10671546503) (lf 680003) (lf 15101321375) (lf 3490135)) (node (lf 1288047087694561294) (lf 129207314768011) (lf 132506789404841) (lf 95667712540696)) (node (lf 15503532199) (lf 50033618231379) (lf 1657386792527724592) (lf 16644333688)))) (node (node (node (node (lf 1597587) (lf 119859250413626) (lf 1597587) (lf 1597587)) (lf 90068884532266470469812234) (lf 6241853525) (lf 133605831098546)) (node (node (lf 1187857) (lf 16242221170) (lf 1187857) (lf 1187857)) (lf 133603213598867) (lf 6241869899) (lf 3244315)) (node (lf 17044376608787) (lf 47834058006599) (lf 123709622460577) (lf 3375473)) (node (lf 53328528793617) (lf 1504246261309063182) (lf 130307900334251) (lf 117658213859356))) (node (node (node (lf 84122371432583) (lf 1876163) (lf 84122371432583) (lf 84122371432583)) (lf 1417387) (lf 119311441748167) (lf 9298276040562678857908)) (node (node (lf 14161207443) (lf 138554706460786) (lf 14161207443) (lf 14161207443)) (lf 1531963) (lf 53332555817037) (lf 3359023)) (node (lf 102815008776339) (lf 8486466154191170060422) (lf 1876195) (lf 3187075)) (node (lf 123705863905425) (lf 53331750412361) (lf 132507057873101) (lf 113260301500446))) (node (node (node (lf 13624369291) (lf 133054732320846) (lf 13624369291) (lf 13624369291)) (lf 131403519221903) (lf 53332287348809) (lf 1024059)) (node (lf 47830836371463) (lf 1482909) (lf 139103053766813) (lf 3293515)) (node (lf 121506840682651) (lf 50033081294923) (lf 1071984270166999238) (lf 119856431841296)) (node (lf 1482921) (lf 132505178579089) (lf 16175194287) (lf 13825761358))) (node (node (node (lf 43433863667727) (lf 126458467762266) (lf 43433863667727) (lf 43433863667727)) (lf 11879686289) (lf 136903762043033) (lf 1958111)) (node (lf 7895918115861830975622) (lf 1728707) (lf 14967038159) (lf 3408225)) (node (lf 88521357582479) (lf 6241755211) (lf 136905372803273) (lf 117657945423896)) (node (lf 15503515783) (lf 102158438020455122562727954) (lf 132507057660081) (lf 13087653934)))) (node (node (node (node (lf 4765048839) (lf 128655343566906) (lf 4765048839) (lf 4765048839)) (lf 129205167038635) (lf 14295916693) (lf 68727597867061)) (node (node (lf 114909770817679) (lf 131956831289446) (lf 114909770817679) (lf 114909770817679)) (lf 12148170901) (lf 122610379350227) (lf 3440927)) (node (lf 32437539397651) (lf 56630151012359) (lf 1013431976446263456) (lf 3482023)) (node (lf 53328528744465) (lf 131405666967751) (lf 129207851638955) (lf 126454307012636))) (node (node (node (lf 900812294115631238) (lf 16241942642) (lf 900812294115631238) (lf 900812294115631238)) (lf 1941677) (lf 122609976631495) (lf 1693419988130136120)) (node (lf 15944596496403) (lf 12550824091) (lf 68725987057749) (lf 3391803)) (node (lf 120409073901723) (lf 5973286983) (lf 1892455) (lf 3383707)) (node (lf 319523) (lf 62127843434513) (lf 130307900154029) (lf 10604027934))) (node (node (node (lf 24740957921293) (lf 123159664394326) (lf 24740957921293) (lf 24740957921293)) (lf 1071953480082866342) (lf 66526426882073) (lf 876635)) (node (lf 10671562903) (lf 2072733) (lf 8265136760400524181660) (lf 3457359)) (node (lf 14832378013) (lf 120410416455883) (lf 1071983720075411622) (lf 128652524994576)) (node (lf 1876149) (lf 132506252353681) (lf 16040911055) (lf 14631067738))) (node (node (node (lf 87420906365063) (lf 136354072559706) (lf 87420906365063) (lf 87420906365063)) (lf 16174686377) (lf 136904298930377) (lf 3195139)) (node (lf 48929945346057) (lf 11953940565911115726914) (lf 1843297) (lf 3514795)) (node (lf 122606218043535) (lf 14027432139) (lf 9150666052579048063176) (lf 126454038577176)) (node (lf 3825606697) (lf 133604958691475) (lf 1085498367919390896) (lf 123156980039726))))) (node (node (node (node (node (lf 1204359) (lf 131953073193006) (lf 1204359) (lf 1204359)) (lf 15637815465) (lf 8043744303020015894674) (lf 134706483716307)) (node (node (lf 113811198697611) (lf 131956428636256) (lf 113811198697611) (lf 113811198697611)) (lf 12550840499) (lf 8265118743802991411352) (lf 3449251)) (node (lf 119307817394313) (lf 1745097) (lf 1585320401323032608) (lf 3424615)) (node (lf 999886538786652302) (lf 14027432077) (lf 7315742819) (lf 138548666662936))) (node (node (node (lf 11208351879) (lf 13825065027) (lf 11208351879) (lf 11208351879)) (lf 129205167022219) (lf 14832803989) (lf 139104664576213)) (node (node (lf 7674638256168252850316) (lf 133056611369066) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 11946737814) (lf 999920078253867210) (lf 3227941)) (node (lf 87421711769747) (lf 127007083520135) (lf 8634112179769926238370) (lf 3342709)) (node (lf 10805829777) (lf 8191291231262545068174) (lf 1071985919098699946) (lf 138548935098396))) (node (node (node (lf 9597722763) (lf 119860592590926) (lf 9597722763) (lf 9597722763)) (lf 1360113478899417126) (lf 999917878962176150) (lf 16712106200)) (node (lf 1237015) (lf 1532077) (lf 123709890978005) (lf 3227973)) (node (lf 8043618172539944263826) (lf 14564335817) (lf 131407277777123) (lf 10939924496)) (node (lf 1466531) (lf 123709085573325) (lf 9298240007368016167084) (lf 133051511095326))) (node (node (node (lf 1171471) (lf 131955757547606) (lf 1171471) (lf 1171471)) (lf 62125695688721) (lf 136903762043093) (lf 8389501021)) (node (lf 10671546515) (lf 1441952) (lf 15101321435) (lf 3359063)) (node (lf 10551681742394114621454) (lf 129207314800843) (lf 66528037642281) (lf 85772107743256)) (node (lf 11745435815) (lf 8855446076609906933904) (lf 62129722695729) (lf 16241279011)))) (node (node (node (node (lf 1335435) (lf 13087752250) (lf 1335435) (lf 1335435)) (lf 32438747504683) (lf 6241820755) (lf 134156727894226)) (node (node (lf 7600842263877932630150) (lf 15705350250) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 12550824083) (lf 9150593986187708924056) (lf 3211529)) (node (lf 972865490711134344) (lf 1876181) (lf 123710025113761) (lf 3244397)) (node (lf 53328528793629) (lf 8707854109071898132620) (lf 131407546245323) (lf 102265050841116))) (node (node (node (lf 13356032135) (lf 14630469699) (lf 13356032135) (lf 13356032135)) (lf 8633913990596238000266) (lf 1540279456911474710) (lf 139104933028021)) (node (node (lf 12013707411) (lf 136355548954736) (lf 12013707411) (lf 12013707411)) (lf 11946737814) (lf 990912328639266970) (lf 3211559)) (node (lf 102814874558603) (lf 127008023044231) (lf 860261) (lf 3449251)) (node (lf 10805813393) (lf 8781650092016033906830) (lf 68727060930605) (lf 102265185058846))) (node (node (node (lf 11476787339) (lf 126457662455886) (lf 11476787339) (lf 11476787339)) (lf 97318524510351) (lf 1777753) (lf 1024115)) (node (lf 47830836387863) (lf 12550774941) (lf 121510733455517) (lf 3162443)) (node (lf 10478164982626875818004) (lf 15638012041) (lf 131407143526599) (lf 13087408144)) (node (lf 1384611) (lf 132505178595473) (lf 16175194347) (lf 11678277678))) (node (node (node (lf 43433863553039) (lf 123159932829786) (lf 43433863553039) (lf 43433863553039)) (lf 132503030849705) (lf 123709622509721) (lf 16980549869)) (node (lf 118208171532423) (lf 811075) (lf 14967070935) (lf 3539287)) (node (lf 1288046537603203086) (lf 8043708269824413548682) (lf 136904835915977) (lf 102264782405656)) (node (lf 127004935774343) (lf 47834460741651) (lf 1657386792259289136) (lf 16912769148)))) (node (node (node (node (lf 873787397950750854) (lf 123157785346106) (lf 873787397950750854) (lf 873787397950750854)) (lf 102816082665643) (lf 14564368595) (lf 2007157)) (node (node (lf 26940249612303) (lf 16644874360) (lf 26940249612303) (lf 26940249612303)) (lf 8929061900174174208146) (lf 6241869851) (lf 3522845)) (node (lf 17044376608779) (lf 56630151028807) (lf 1013431976714764496) (lf 3408241)) (node (lf 18143888220177) (lf 1504246261309030414) (lf 130307900137643) (lf 119857237147676))) (node (node (node (lf 92919001325703) (lf 15705071722) (lf 92919001325703) (lf 92919001325703)) (lf 15906218155) (lf 119311441748119) (lf 2039929)) (node (node (lf 12013756563) (lf 138555109113976) (lf 12013756563) (lf 12013756563)) (lf 3959775259) (lf 68725987057755) (lf 3457327)) (node (lf 120407194820755) (lf 8486466157489704943750) (lf 1908965) (lf 3219847)) (node (lf 15100813465) (lf 62127843434569) (lf 132507057873069) (lf 117658348077086))) (node (node (node (lf 13624500363) (lf 136353267253326) (lf 13624500363) (lf 13624500363)) (lf 96218744414351) (lf 66526963769431) (lf 942187)) (node (lf 10268893331) (lf 2072757) (lf 139103322218709) (lf 3342667)) (node (lf 10537361557) (lf 58829979639883) (lf 1071984270166999206) (lf 123154966773776)) (node (lf 1876137) (lf 132506252353737) (lf 16040943847) (lf 14362001443))) (node (node (node (lf 87420906365067) (lf 128657491050586) (lf 87420906365067) (lf 87420906365067)) (lf 16174686381) (lf 136904298930389) (lf 1949918)) (node (lf 1253401) (lf 1859779) (lf 14967038111) (lf 3440993)) (node (lf 122606352326807) (lf 7315497035) (lf 136905372803241) (lf 119856968712216)) (node (lf 8486285992611741450374) (lf 120410953392339) (lf 132506789224625) (lf 113261375242286)))) (node (node (node (node (lf 10134560903) (lf 131953878499386) (lf 10134560903) (lf 10134560903)) (lf 129204227498123) (lf 14832836821) (lf 112434676543674628493180980)) (node (node (lf 114910844559497) (lf 133056342933606) (lf 114910844559497) (lf 114910844559497)) (lf 16443154611) (lf 122610379350171) (lf 3473695)) (node (lf 32437539397643) (lf 118211393167559) (lf 1013430876934635680) (lf 3506545)) (node (lf 88521357631641) (lf 122609439695047) (lf 1071986469458690250) (lf 128653330300956))) (node (node (node (lf 900812294652502150) (lf 16643981379) (lf 900812294652502150) (lf 900812294652502150)) (lf 15906218125) (lf 122609976631447) (lf 1693419987324829752)) (node (lf 29139004497941) (lf 12550758555) (lf 53332555767837) (lf 3522875)) (node (lf 120409073868947) (lf 14027399367) (lf 1612345848116297798) (lf 83572547584016)) (node (lf 352291) (lf 62128917192781) (lf 139104396091597) (lf 15369224222))) (node (node (node (lf 86321394720907) (lf 14362124374) (lf 86321394720907) (lf 86321394720907)) (lf 1071953480082866318) (lf 66526963769429) (lf 876603)) (node (lf 118208171548823) (lf 16980025501) (lf 9298167940976811344028) (lf 3490127)) (node (lf 10537312397) (lf 129206509478091) (lf 1908841) (lf 131951059927056)) (node (lf 1026919682631073954) (lf 8855446076609906966728) (lf 16040911023) (lf 15033720928))) (node (node (node (lf 113809185431687) (lf 138553095848026) (lf 113809185431687) (lf 113809185431687)) (lf 132503030800529) (lf 123709622395033) (lf 3227907)) (node (lf 48932092846089) (lf 1646787) (lf 53332555800657) (lf 3539297)) (node (lf 720663361889681550) (lf 14832738507) (lf 8855486620552901755048) (lf 128653061865496)) (node (lf 11879653543) (lf 133605361377491) (lf 1085498367650955440) (lf 11677769774))))) (node (node (node (node (node (lf 1335431) (lf 133052584837166) (lf 1335431) (lf 1335431)) (lf 15637749897) (lf 8929188018558074372242) (lf 134706483716275)) (node (node (lf 113810124955783) (lf 133055940280416) (lf 113810124955783) (lf 113810124955783)) (lf 12148170899) (lf 9150593986187843240088) (lf 3482023)) (node (lf 720660063086346376) (lf 1876169) (lf 1585320401054597152) (lf 3457383)) (node (lf 1318945) (lf 15906611405) (lf 7315742795) (lf 86871887822876))) (node (node (node (lf 13355835527) (lf 13826023502) (lf 13355835527) (lf 13355835527)) (lf 6862972516324592599178) (lf 16443416725) (lf 139104664576181)) (node (node (lf 5570224147) (lf 136355146301546) (lf 5570224147) (lf 5570224147)) (lf 1458342) (lf 8191345281055680184474) (lf 3309861)) (node (lf 87421711769739) (lf 127008023109831) (lf 8929260084949279064226) (lf 3252619)) (node (lf 123705863954577) (lf 8781587041621250719886) (lf 1941613) (lf 10603487262))) (node (node (node (lf 10403029131) (lf 123159127523406) (lf 10403029131) (lf 10403029131)) (lf 1360113478899417102) (lf 972895731106496662) (lf 136905574121688)) (node (lf 17044108140563) (lf 1532061) (lf 123709890977997) (lf 3260741)) (node (lf 8043618172539944263818) (lf 15638077641) (lf 128108608643239) (lf 95667175669776)) (node (lf 1859747) (lf 132505178595533) (lf 8855504637150434525356) (lf 136350046027806))) (node (node (node (lf 43431850270727) (lf 133055269191766) (lf 43431850270727) (lf 43431850270727)) (lf 11879702701) (lf 119311441764505) (lf 68727329366109)) (node (lf 118208171532435) (lf 581699) (lf 15101321431) (lf 3424599)) (node (lf 1288047087694594070) (lf 120410416439435) (lf 136905372803303) (lf 86871619387416)) (node (lf 127005338443943) (lf 8855446076609772716176) (lf 1657386792527921232) (lf 16241680498)))) (node (node (node (node (lf 1597579) (lf 113262180548666) (lf 1597579) (lf 1597579)) (lf 32438747488267) (lf 7852433491) (lf 134156727894194)) (node (node (lf 7600842271574581174410) (lf 16107044965) (lf 7600842271574581174410) (lf 7600842271574581174410)) (lf 16308986035) (lf 1794139) (lf 3522833)) (node (lf 972865490711117960) (lf 1026937276964864194) (lf 123709890961617) (lf 3342701)) (node (lf 18144022437905) (lf 1695823) (lf 131407546245291) (lf 13087506460))) (node (node (node (lf 1122313) (lf 14631329882) (lf 1122313) (lf 1122313)) (lf 7315267629) (lf 1540279456911376406) (lf 9150688575524852891828)) (node (node (lf 10403111059) (lf 138554572243056) (lf 10403111059) (lf 10403111059)) (lf 66524279119897) (lf 999919527894007962) (lf 3309863)) (node (lf 120407060603019) (lf 7896134315035445444742) (lf 893029) (lf 3473785)) (node (lf 15100813469) (lf 1712209) (lf 110016824868412175078228012) (lf 10603749406))) (node (node (node (lf 13624270987) (lf 128656685744206) (lf 13624270987) (lf 13624270987)) (lf 97318524477583) (lf 53332287348821) (lf 1024107)) (node (lf 47830433718279) (lf 16980074669) (lf 139103053766861) (lf 3195211)) (node (lf 10478164982626875817996) (lf 8560262142083443769480) (lf 131407143526567) (lf 113259361976336)) (node (lf 1417379) (lf 132506252353741) (lf 16175194343) (lf 12483584058))) (node (node (node (lf 43432789794827) (lf 14630559834) (lf 43432789794827) (lf 43432789794827)) (lf 11879702673) (lf 136903762043081) (lf 16980549853)) (node (lf 14429708439) (lf 1630403) (lf 14967070927) (lf 3318163)) (node (lf 88521357615255) (lf 8634004080183119200394) (lf 136904835915945) (lf 13087473688)) (node (lf 11745419399) (lf 63228026216531) (lf 132507192107217) (lf 102266258800686)))) (node (node (node (node (lf 1543626759) (lf 15369453626) (lf 1543626759) (lf 1543626759)) (lf 96218878664843) (lf 14832804051) (lf 68727597867123)) (node (node (lf 82209907429036952849072136) (lf 16913309820) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 7852204085) (lf 6107586635) (lf 3359007)) (node (lf 32437673631771) (lf 56630687948871) (lf 1013431976714764448) (lf 3441009)) (node (lf 53328528777241) (lf 1504245711217672206) (lf 131407411962059) (lf 123155772080156))) (node (node (node (lf 92919001391241) (lf 16107724912) (lf 92919001391241) (lf 92919001391241)) (lf 1450157) (lf 122610110881943) (lf 1693419988130267224)) (node (lf 14161240211) (lf 1414162721943142426) (lf 53332555816989) (lf 3506479)) (node (lf 102815008776331) (lf 1646665) (lf 1941733) (lf 3391869)) (node (lf 15100813457) (lf 62128917192783) (lf 139104127639757) (lf 119857371365406))) (node (node (node (lf 7453250302387237781643) (lf 138552290541646) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 131403384971431) (lf 53332287348761) (lf 942171)) (node (lf 118207768879251) (lf 1417373) (lf 139103322218701) (lf 3359055)) (node (lf 14832345243) (lf 50033081278475) (lf 1044962122311188646) (lf 15369109520)) (node (lf 1482925) (lf 123709085524113) (lf 16040943823) (lf 14362632278))) (node (node (node (lf 96216999387275) (lf 131956025983066) (lf 96216999387275) (lf 96216999387275)) (lf 132503030833297) (lf 123709622493337) (lf 3162371)) (node (lf 31338296188951) (lf 696393) (lf 14966972575) (lf 3473761)) (node (lf 122606352326799) (lf 6241787981) (lf 132506789159081) (lf 123155503644696)) (node (lf 1384489) (lf 133605092925651) (lf 1085498367919587536) (lf 117659421818926)))) (node (node (node (node (lf 11208302727) (lf 133053390143546) (lf 11208302727) (lf 11208302727)) (lf 102816082649227) (lf 16443449557) (lf 139104933028083)) (node (node (lf 6493974569610265067656) (lf 136354877866086) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1482901) (lf 121510733439179) (lf 3490079)) (node (lf 50031738724379) (lf 127007486189767) (lf 1859683) (lf 3539313)) (node (lf 10805829789) (lf 131405532717255) (lf 1071986469458690218) (lf 131951865233436))) (node (node (node (lf 1138699) (lf 16644595832) (lf 1138699) (lf 1138699)) (lf 1433647) (lf 118211661586583) (lf 136905641238745)) (node (lf 117108525703317) (lf 102816351084699) (lf 68725987057741) (lf 3350935)) (node (lf 120409073868939) (lf 14564270279) (lf 1612345848116297766) (lf 85771570872336)) (node (lf 811043) (lf 62128917192777) (lf 139104396091565) (lf 126454441230366))) (node (node (node (lf 95117487743115) (lf 15369683030) (lf 95117487743115) (lf 95117487743115)) (lf 1071953480082833550) (lf 66526963769417) (lf 745531)) (node (lf 10268893319) (lf 16979959965) (lf 9298167940976811278492) (lf 3539279)) (node (lf 14832345237) (lf 129207314784459) (lf 66528037642343) (lf 133050571571216)) (node (lf 1368103) (lf 8265082710607389065360) (lf 16040714415) (lf 1876131))) (node (node (node (lf 113810124972175) (lf 15369764960) (lf 113810124972175) (lf 113810124972175)) (lf 16174686353) (lf 136904298930329) (lf 3293443)) (node (lf 84628054144109948558278664) (lf 1679555) (lf 1585320401323098192) (lf 3162467)) (node (lf 999887088878043286) (lf 15906480331) (lf 9150634525732254580904) (lf 131951596797976)) (node (lf 11342766217) (lf 120410953375891) (lf 1085497268139327664) (lf 15369355310))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1fea45bc3fd0881 0x16ba45cc75504ca 0xedc1c848bb8a5e 0x22fe1a2830e917b) (w 0x23061d6833d0751 0x1a5a461c73b0e05 0x157c44448c58e76 0x11843bf48c79102)) (q (w 0x1caa464c8ad110a 0x1cb438b48cb8e5a 0x148c2a948cd8e56 0x2346238830e919f) (w 0x1bd2359c73b0d65 0x141c395c72b0e5a 0x23562af863691a7 0x5ac46bc8c50de1))) (q (q (w 0x236e39d872891b3 0x1ca246ec73b0de1 0x235429e88df9186 0x1a1c38348e18abe) (w 0x23961b284a491c7 0x1292473c2010b01 0xdec45f48e987fa 0x23b639d871291d7)) (q (w 0x1a82477c6f10a0d 0x1c9c38648f18d16 0x16be17d85af0d8a 0xaa2479c22104c1) (w 0x18142ce48f5851e 0x1ace359871291ef 0x23e643b84b70f3d 0x23ee35a871b0d39)))) (q (q (q (w 0x167247ec3110759 0x204a47fc2f105ea 0x5a2480c65b0cba 0x7ac44d49038242) (w 0x1eb41088246920b 0xa4c00a49078f56 0x3bc0c24909838a 0x243647687029217)) (q (w 0x243e12e804f0b41 0x244633a85510891 0x17da489c8fb02d1 0x105447549158b62) (w 0x12ac25485170a32 0x11cc324491789ca 0x246e30f86109233 0x247616d82c71045))) (q (q (w 0x1eac3fb80dd02fd 0x20ac3eb8014923f 0x202c04080149243 0x1f22040c7ed1082) (w 0x1bec37c492385b6 0x249e38d86da924b 0x14e444a847f0c95 0x9ec172464b8a6a)) (q (w 0x24ae37d86dc9253 0x235c282492d8d6e 0x4ac0978014925f 0x204c32888229263) (w 0x1aee39c86ba9267 0x20343e789311025 0x20bc3ed8014926b 0x4c4094812d0fb7))))) (q (q (q (q (w 0x210400a4129926a 0x20c400a49358fda 0x1f3c00a47dd8fba 0x8dc17047cf901a) (w 0x1b2a49cc2e5126f 0x1b2e35482fb0d06 0x135c26a83c9061d 0xe8a49dc5170a36)) (q (w 0xf1428c493d864e 0x11f423b830f09ae 0xc3a49fc4e91276 0x12aa4a0c4d709aa) (w 0x23424a1c4cf06b6 0x100c00a48d188ce 0x132425584a906d6 0x24fc422494589ca))) (q (q (w 0x1ad24a3c82f10e2 0x2c0a246b58d0e 0xf141874145828e 0x3c0098140828f) (w 0x1f7e3ef80149293 0x252e09a81390029 0x253617882f30949 0x253e29b85390ce1)) (q (w 0x132428c84a511d6 0x1cb4373495189ca 0x10bc4aac69b12a7 0x256639d86e492af) (w 0x2576217895b8e52 0x1c7a4afc8ed0d2d 0x41a4b0c5ed0d16 0x1a2c35c496381b6)))) (q (q (q (w 0x259e4a986d892cb 0x25ae1ca8969885e 0xc3a4b6c21704b9 0x2564378496f899e) (w 0x1cde39c873692e3 0x772344c6890d3d 0x24fc411469f8402 0x1ce64068817101e)) (q (w 0x5924b9c26703b9 0x1f5c0ee497592ae 0x1b0c17d47d790be 0x225c3f681dc92ef) (w 0x72c34186a88fdb 0x1aa6372842e8d07 0x19d24bcc61f0c89 0x9ac4b9497b89ce))) (q (q (w 0x14e4311869e92e7 0x1a7e0e086450c92 0x1f724bec13b0309 0xab24bfc7fb043e) (w 0x96a4c0c1c1038a 0xbcc22549838442 0x177c33a498585de 0x262630f860e930f)) (q (w 0x19d24c5c5230b3d 0x1cec36b498d89d2 0xe544c8c6f1131f 0x2656493869c9327) (w 0x16f42fd4997872a 0xa8410281dc9333 0x266e11b86450c92 0x26760e081c5054d)))))) (q (q (q (q (q (w 0x18d423f864b1336 0x30a325c1b505ca 0x57e14f842502be 0x1eac3fa899702d5) (w 0x266e14c82a6884b 0x267e4ce897304a2 0x21d24d0c95702d5 0x268e480881b0cbe)) (q (w 0x26963d589a10fed 0x145c054c0a902bd 0x15a0afc10f021a 0x1cb436c4145828a) (w 0x1ed44b587b2934f 0x7c44cd897292d7 0x5540614973933a 0x5fc210829f0156))) (q (q (w 0x13ac06d896302be 0xd9c25240ab836a 0x1f1414787ac82bf 0x258e3e4864d0ca6) (w 0x267617782f50ab5 0x1b6c21783951085 0x1a7434286870dce 0x1a164b5816b0d36)) (q (w 0x25ae3e687f30029 0x26064c289810029 0x1f4e41387d30029 0x21b24d4c29b0185) (w 0x18324d5c7970232 0x5aa4d6c5330a72 0x7d24d7c24911f6 0x8042fe41f58382)))) (q (q (q (w 0x17e41a3857e9363 0x9ac12f49b38bf6 0x45c3cd49b583ca 0x190a3cdc8190f7e) (w 0xaa24dbc5350a72 0x17f24dcc0d5051a 0x1c624ddc3450692 0x115440446878d0e)) (q (w 0x12e443649bd8fee 0x168225cc7971116 0x172a4dfc2330476 0xf9a4e0c5370706) (w 0x17a24e1c3050612 0x39c00a46b38d66 0x14dc2e449c581da 0x27263998676938f))) (q (q (w 0x1a8e0e580010d46 0x24e5c34b0075 0x5233bc6790cee 0x8b233cc0eb01ca) (w 0x15425749cd8462 0x1a2e34586bc939f 0x149e0e385330a4d 0x169235ec3650759)) (q (w 0x17b24e8c04d009e 0x167a4e9c3c304ca 0x23b436b49d58b62 0x275e30a867091db) (w 0x25ba4ecc5b10ce1 0x276e252896f8996 0x19c24eec31d12dd 0x8dc12e49df8542))))) (q (q (q (q (w 0x7f412e49e18466 0x279620c840693c7 0x12ba4f3c5f30b8d 0x1b324f4c2f105e6) (w 0x2244b546cd8e66 0x256438949eb810e 0x27be1fe84ae93db 0x9224f8c72d0e09)) (q (w 0x176c49e46b38d66 0x27ce263830e927b 0x27d6014802d0895 0x1b5a4fbc41d061d) (w 0xd6c18748db91b6 0x17ec102857e93f3 0xca422549fb8bee 0x27fe23d830e93fb))) (q (q (w 0x27ca46fc8df0a7d 0x15743244a01898a 0x281610286489407 0x27020a3c3c9028d) (w 0x258435c43c98476 0x258605a82a88d73 0x52503c0e502fe 0x11023b4c76f0ed2)) (q (w 0xa04172439b8736 0x2823b7c1d303ae 0x1d40528279007a 0x44e486c29413) (w 0x176429249c985f6 0xa843194a0b8bba 0xb1c2704a0d8cde 0x73400a4a0f8592)))) (q (q (q (w 0x28461ea830e839b 0xab2509c0750301 0xe0428b4a15851e 0xc242448a178a36) (w 0x3940bf4a198606 0x146447585169437 0x287e14782c0943b 0xb92365c6cb0395)) (q (w 0xd1428b4a21846e 0x107c3384a238a32 0xf3c2f7830f144b 0x216408f8792944f) (w 0x14962998524823f 0x137a514c33f065d 0x141a26ec4dd0612 0x197c3fc44df8786))) (q (q (w 0x4dc09c87ef1457 0x28be37d871c945b 0x28c6267835f0955 0x12a4519c4230c19) (w 0x25144054a3587f2 0x197c32988030ff2 0x25163e687f30cba 0xe8a51bc225143d)) (q (w 0x140a51cc5d706ca 0xff443b4a3b88ae 0x28f632c865f1156 0x10b24c5c5d51315) (w 0x171a51fc16712aa 0x18341bf823b0b22 0x235c2814a418ce2 0x4442588a4382ce))))))) (q (q (q (q (q (q (w 0x13b44f78a45894a 0xdf42544a4787fa 0xaec0a04a49895e 0x3340b34a4b816a) (w 0x293e1478612949b 0x1462143c2870551 0x2722528c1b707a2 0x1832529c35306ae)) (q (w 0x8ec3384a558a46 0x1294029836e94af 0x18243174a598952 0xe1c2e44a5b853a) (w 0x157430a86368b93 0x297e2a9860d14bb 0x13fa530c27b0bf1 0x25c42834a639322))) (q (q (w 0x19cc50e4a65885e 0xfc41f589c8943b 0x11f423b830e9393 0x27fe23a89fe94cf) (w 0x1722508c3cf1421 0x17262fe85f70472 0x5a4534c8d70a0d 0x29b603583b914d7)) (q (w 0x18f2537c11702cd 0x234e2af846111a6 0x2934066845712ad 0x1cf40c5876494e3) (w 0x13cc193844a94e7 0x177c4f1826094eb 0x14c02583a893c7 0x29e614787ee94ef)))) (q (q (q (w 0x1be253dc5b70b39 0xa3c3074a7d945e 0x15841df85e694ff 0x201c1fe87f89503) (w 0x18ca541c64d0ca2 0x7743248a858b72 0x1834309829d03d6 0xc141a084050aaa)) (q (w 0x19cc2cf832f1452 0x16d42c04a878a46 0x18a431081dd1513 0x7743228a889517) (w 0x183430784150512 0x2a26100830f1516 0x23d4546c65f0fdd 0x1fcc202843d151f))) (q (q (w 0x2a140ee4a918ff2 0x2a443068613053a 0x80454483050ada 0x1ffc3e685530ab6) (w 0x2a1629186730fe6 0x202a544c8f50fdd 0x2a4e3128a918ca2 0x10ec190860d061e)) (q (w 0xd8c3fc8a85150e 0x16942cf836906d6 0x19cc3f987ff0f9a 0x172a542c00b0a46) (w 0x26fc13f81dd05aa 0xdc543c67305ca 0x141c4c88390806f 0x2842f983dc952b))))) (q (q (q (q (w 0x17f4402409f813e 0xf7633983af0776 0x202a2f9c5b11015 0x17cc4024a97896a) (w 0xf410386428be7 0x157c51785e69533 0xf3428388050df2 0x19cc03c83a7075e)) (q (w 0x28be27487fb1002 0x2a6e216895502d5 0xf2254eca6902cd 0x119432243c985b6) (w 0xedc2f34a9f8c42 0x16c4402855f1543 0x1cec38986511016 0x59a551c5a70d2e))) (q (q (w 0x49c3c5495792ae 0x2a960c881970f56 0x63427c89310f15 0x13ec3f987cd02c6) (w 0x19442af85f29263 0x1fe22f9c7090a7a 0x59c06284ed151e 0x2a8c3d587ef0242)) (q (w 0x139c3fd84f5146e 0x13cc3fa84ed0ff2 0x38c2338446954f 0x2a9c0c884678ed6) (w 0x13cc3f988010662 0x139c3fd84f50f56 0x1552553ca9f1012 0x2aae0f58aa98ad6)))) (q (q (q (w 0x18a431281dd0b96 0x148c542860d043a 0x19cc18487ff0f9a 0x2abe1478a8c955b) (w 0x111c20f8ab18c22 0x111e27687f9018a 0x1eac2238aa302cd 0x1fec27687f909ea)) (q (w 0x44427987f509ce 0x111c5528466888f 0x2a7c4048331154e 0x1fcc27984e70ff6) (w 0x28aa223caad1002 0x9e4172446789de 0x28dc23387ee9457 0xecc06789c888cf))) (q (q (w 0x141c217842b0966 0x1c6c37886e90a06 0x14f438187070e76 0x1f2c3f886430aba) (w 0x27a1d9c3170ffa 0x1d1c3c5807500ba 0xecc0c3819b032e 0x2a6425687f909f2)) (q (w 0x11e420e87fb0ed6 0x147c322844d13fe 0xc243ff86210c1a 0x1fd43fb8801007e) (w 0x2ab422387f308ce 0x1d40d2817c8967 0x294c2b1853c9533 0x19fc37787010a42)))))) (q (q (q (q (q (w 0xc5c06780c90002 0x1940d1817c8193 0x1b5c06483950ed6 0x1bc437d873b0e12) (w 0xee42838a950df2 0x1fc40628a990e8e 0xc5c01f87fd0f96 0x16c454b85028193)) (q (w 0xedc39d88050de2 0x3242178a650dca 0xc5c2c1848f09f2 0x32627d87f70fea) (w 0x132c067c6531015 0x3240bec7f9095a 0x20243f7840b137a 0x25164a287fa8193))) (q (q (w 0x3263f786010192 0xaac54bc1fd03e9 0xb9254fc18705ca 0x17404f8a09013a) (w 0x66c0cb87470f16 0x2a7c06d817b0ed6 0x13ec0c3848f09f2 0x13340c6878a80bb)) (q (w 0x1fe427884ad0f56 0x14f202ec30900ba 0x2512504c7010a42 0x119c25980c900ba) (w 0x20042238a370fde 0x33454e405d955a 0x113423c876b154a 0x1eac08886210c8a)))) (q (q (q (w 0xf9c2d88a908193 0x1fe418485a7145e 0xf22233c4e909de 0x6343a3878b079a) (w 0x20244de84670326 0x1eac3fd83af0192 0x19cc27b84e9074e 0x1eaa064c04b0fee)) (q (w 0xecc3fc894b14e2 0x11e43fd876b154a 0x1884322844d13fe 0xc243f987ff0f9a) (w 0x200418b8111007e 0x7e40f043b3955a 0x1bec38485430a7a 0x1b8c1f9842b0dd6))) (q (q (w 0x1a0437786bf0d5e 0x34c06880010cfe 0x123c4ab87cb0fe2 0x44401f87ab09f2) (w 0x28b43fb87f5062e 0x3ca0f0c4fb137a 0x9ec17282a9036a 0x18944df85cb03ba)) (q (w 0xc2414786110c52 0x1fe454684eb0ce6 0x7840fcc7fb09ca 0x102c30087ff0f9a) (w 0x1442d2851f0016 0x78655688010ce6 0x6643a38037013d 0x1dac3d581270f16))))) (q (q (q (q (w 0x1f3427d8aa51262 0x61c02580470ffe 0x1fd41d981e103f2 0x1442d2851f0192) (w 0x111c3fb833300ba 0xc243f987ff0f9a 0xde556800b0ce6 0x183202ec1910ed5)) (q (w 0xdac2c887f91526 0x197c0be4037806e 0x32632987ee813f 0x19443fc84ad027a) (w 0x184431284231016 0x1fcc01b80150522 0xa4400a417d8f9a 0x1fcc2c886130f9a))) (q (q (w 0x1e2a01bc03702fa 0x12dc405817d85a2 0x1cec35441e1896a 0x13bc55787f883f3) (w 0xb0416381428767 0xc527828f0b26 0x7a415543c9800a 0x1d1c06f8a87088f)) (q (w 0x61c0c881930ed6 0x1fe41e48a8c88cf 0x12ce27784f70793 0x13b427a83c9006d) (w 0x1aa64df81dc8793 0x285430881e90c52 0x4243b546af851e 0x251607b81871263)))) (q (q (q (w 0x13e433c86af1519 0x1fcc3ff87cd0ff2 0x19e627d80030ce6 0x1abc4abc029054d) (w 0x189406746af851e 0x37c22386a8945b 0x27c0888a710ed6 0x1eac33987ff0f9a)) (q (w 0xa2423384f10fde 0x1abc3f78a2d0c22 0x1f3433c84f10f56 0xc5c33983090ffe) (w 0x184204fc7f50fee 0x1fe4546828f1526 0xf2404f87fb09ca 0x27e40080370966))) (q (q (w 0x202c3298a4f0fdd 0x16441e4c60d0c4a 0x7b4554409f813e 0x1552233c1dd0b96) (w 0x7445458553005a 0x1834314862508ce 0xdc04f83090a46 0xde3ff87cd0ce6)) (q (w 0x141204fc5d70ce9 0x6d449f44b3875e 0x1aa62ba86428cf3 0x1834357c58b0ce9) (w 0x179c486853c927f 0x28b62af83b7121b 0xf82484c2251211 0x173428b8515034e)))))))) (q (q (q (q (q (q (q (w 0x145c0d983e0834f 0x59a517c5cd0a2a 0x163433a4a8791ae 0x235446685e69517) (w 0x233640088050abe 0xf2254fc0f10889 0x1abc30943c98c0e 0xdc49f80370792)) (q (w 0xf2618b87f4806f 0x1abe1d480270745 0xeb249fc6210c89 0x2a8e4fe83290046) (w 0x233640283b71199 0x2a9e217871b0dd1 0x2aa62f38a7d09fd 0x1552556c2bf044d))) (q (q (w 0xcc42204aaf83d6 0x2943a34ab3953e 0x19404a818704c6 0xe8c3578332812b) (w 0x2ad646b8168814b 0x4841e181930a0a 0x20c03c87ab0e8e 0xea43578065002a)) (q (w 0x2ade3f787f30f9a 0x1eac0c881211539 0x11cc06280ef0ed6 0x1fbc220844b089a) (w 0x2aee01582aa9573 0x19cc2798333074d 0x2af62db8a908667 0x1fcc01b8abf861e)))) (q (q (q (w 0x24241134ac18ffe 0x11ac3224ac3809a 0x2b1e2358514958b 0x2afe3ff87f3157d) (w 0xa9c154802903e9 0x1c1a565c1d31593 0x3142a1844d154e 0xa9c15481df0d3e)) (q (w 0x2ab60288aac954f 0x322566c6130b4a 0x15744864acf851e 0x20245678aa695a3) (w 0xc5c566851f145a 0x13bc3fb87fb0fea 0x12b433984ed09ca 0x1f3456087f9094a))) (q (q (w 0x16ec1c3837f0b4e 0x20042db880b100a 0x1fcc01b830f0b66 0xedc5544ac18ffe) (w 0x2b4e2b78aae959b 0x184c14e81dd0c66 0x2b0429185d50c1a 0xdc18785b70b76)) (q (w 0xde3f987ff0f9a 0x1054560c4190c89 0x1fcc3ff8abd061e 0x27b42154ad5806e) (w 0x27b61db83170bce 0x251207bc0f71261 0x18f42168507018a 0x1c6c39786e90dee))))) (q (q (q (q (w 0x2941d785e70e32 0x26f44f687f50bae 0xfdc20d84150fee 0x20242af8abd061e) (w 0x1fcc3ff880515aa 0x200401b83e90b4e 0x173433a49318ff6 0x24c65458931128b)) (q (w 0x141c2f580950729 0x1cb437887130db2 0x10ac37286e70e76 0x14845684095876e) (w 0x1b2437787010c92 0x2a2e229844f05f6 0xedc18b8095089a 0x1f2c3f885d70fea))) (q (q (w 0x169c2c186010ffa 0x2014400803707d2 0x30c06f810a95a3 0x5411380350262) (w 0x188c2d281dd00a2 0x12ac20187cd0c0a 0x115c3b5844d070e 0x2943fa8317012a)) (q (w 0xdfc1b885bb15a2 0xe0c1c585b3100a 0x1ffc3f983f9061e 0x1fdc2d383e91002) (w 0xdc49887f907fa 0x157422686470ff6 0x1bbc3808521121a 0x114c22782fb0d92)))) (q (q (q (w 0x160c3f883e9012a 0xc5c3fe87cb0c02 0x2b4405287f5076e 0xdfc1c183710716) (w 0xc3c2d988050ff6 0x1fdc3ff87f307f2 0xdc49887f907fa 0x29201ac5a71002)) (q (w 0x27b43fa80a58bae 0xd440489bd0abe 0xdfc2d98383100a 0xff41fc87f7061e) (w 0x1ffc3fd89310ff2 0xdc1f485a70fe6 0xe0c28a40359002 0x11ac323c30f070e))) (q (q (w 0x4ec3d5493187ee 0x4443298a4d0fde 0x1a6c32887f90956 0x10ac3b586e70e5a) (w 0x14540c3844d08fe 0xe1c1c1880b0a32 0x16343fb83e90b6e 0xc3c4ff8ac08b1b)) (q (w 0x175c1e4858c8dcf 0x24c437386750fee 0x1ffc3f98037006a 0x2a0c40543c99002) (w 0x16340da84888b1b 0xc2401b85190a2a 0x24c61c183870b6e 0xbec37f87330d85)))))) (q (q (q (q (q (w 0xf2449880348d87 0x24c60db83e08793 0x175c4f6c5150a2e 0xc3c20a84170cea) (w 0xdc3f987ff0792 0xaa201ac945006a 0x16dc2c643c98c12 0x1fcc3ff83f7061e)) (q (w 0x19443fc458d806e 0xd456bc4ef15a3 0x26f256cc5b71016 0xc5c04a844d1516) (w 0xe2c56c87f5076e 0x1f2c3f883710706 0x169c2c186010ffa 0x2014400803707d2))) (q (q (w 0x1c8a545c58d0fee 0xbec30e86c90dde 0x18dc31e83bd052e 0x1c4c3948a810bce) (w 0x3145474ad98abe 0x2b6439d86e5085a 0x191440489bd0ca2 0xfe420a84190ff2)) (q (w 0x1fdc545830f0816 0x1ffc3fe87f10b1a 0xfa42d386010fe6 0x16364028801006e) (w 0x1fe2545c55f0a79 0x16343fd84e5157a 0x6cc3a34a8f806a 0x1fd41d783dd0a3a)))) (q (q (q (w 0xed436141b389d2 0x17cc2f385210762 0x1bac39d86fb0e26 0x1ff43e587f10dca) (w 0xf762af85a70b06 0x179c2f482630365 0x6cc171851c8be7 0x1cec36b8391075e)) (q (w 0x1dac52985f30e26 0x116422d80d301a2 0x157c1ee842b0862 0x105420b88090af6) (w 0x2a3c18786e70816 0x1ffc3fe87cb0fe2 0xfa42d386010fe6 0x13943fc8805006e))) (q (q (w 0x1fd418b84eb0f56 0x1fec27387f709d2 0xd640080350b1a 0xb92069c4150c89) (w 0xf763a381b384fe 0x10b22c6c1870326 0xfe456845f392a6 0x16cc18785b11016)) (q (w 0x1ffc3f980350dcf 0x2cc1544035806e 0x2af62ea8674951f 0x15bc3244ad9806a) (w 0xc3c2dd81dc95b7 0x191456ec4190c46 0xa243074adf95b6 0x2b7a571c62315c3))))) (q (q (q (q (w 0x2ab42554adf889a 0xdfc1c385bb0b4a 0x175429183f9061e 0x1b1636282fa955b) (w 0x15bc56e8ae103b9 0x169c04a83110aa6 0xd42ea852307d2 0x1f343ff87f3006e)) (q (w 0xe0c2dd838b15be 0x1fdc18787fb0fea 0xff41fc84e509de 0x1f3456c8ad50ff2) (w 0xd401b87f30ffe 0xa240ee4ad5900a 0x17542918aae95bb 0x541b4832e955f))) (q (q (w 0x16942a98555005a 0x17540e882350b02 0xebc37884fe95bf 0x24243728ab70e76) (w 0x156c188832b0856 0x1f3456e8aaf0402 0x169440287f30ffe 0xcba55bc5230baa)) (q (w 0x2b962a98555005a 0xedc5548ae78aba 0x156a574c7f30fea 0xda400a81ed0656) (w 0x2ba456e8ab715d7 0x20142ea83e90b4e 0x106430789bd0fee 0x2afc1fd83f715be)))) (q (q (q (w 0xd42918ad5006e 0x2ade3e687ff0fe6 0x58437881870a0d 0x144024873b075e) (w 0x2b0c00a86e50752 0x156c188832b0856 0x148c2d28aaf0402 0x148c56e8aeb0baa)) (q (w 0x1ba42154aaf8baa 0x156c38c83110e36 0x15742c082010bce 0x2abc3fa83b715ca) (w 0x2b7c55b84b70f16 0x105c3fb89bd0c1e 0xfec1fb841b0832 0x1fcc3ff87cd157e))) (q (q (w 0x148c01b83e90b4e 0x2b5440280350baa 0x154c473855a8e33 0x16944848a8c91cf) (w 0x148c3f9839d0656 0x15742f3439d8baa 0xe743fa8ae5076e 0x1c4c55f84190c1e)) (q (w 0x26f421586e50e76 0x1fcc38c843b0fee 0x201401b83e90b4e 0x175456a88e70622) (w 0xe763ff80350a46 0x5431b86af15cd 0x12ac30780510c2a 0xe1c20183fd155a))))))) (q (q (q (q (q (q (w 0xc3c1bf85a50706 0x1c6629185d507f2 0x1c6427780950fe9 0xe2c372873b0e52) (w 0x26f4187842b0706 0x1fe41fe83f90fee 0x169c3f987cd073a 0x2024402803707d2)) (q (w 0x175456a88e70622 0x2563ff80350a46 0x10ec1fb84330c8d 0xe7601b87f30ffe) (w 0xcbc2c082011575 0xe7456c84e915ca 0x175456a88e70fe6 0x1fec3ff80350a46))) (q (q (w 0x159c3204035812a 0x1ffc3738034812b 0x1daa01ac0370fe6 0xb455d4037836a) (w 0x27d407882aa873b 0x18441478ab88c8f 0xcc4328880b0c3e 0x20143fa83b70fe6)) (q (w 0x19c2373c6470bae 0x1743d547198c3e 0x544e280d700bb 0x16824e2c7f30f9a) (w 0x19d2546c20b06a2 0x31452346e78dce 0xcc44a5844b0f56 0x1fcc559844d0f9a)))) (q (q (q (w 0x291c0628a149297 0x27d43f7813b0f56 0x2acc226894b0ca6 0x11cc3b581970fe6) (w 0x202c04f87f31566 0x1294268896f0f16 0x1b9c3fc8a4906be 0x1b9e3ff87f3061e)) (q (w 0x11ac4a5c09f1565 0x1b9e3f986e70ff6 0x1944405861f1561 0x1b9e37384ed0ff2) (w 0x145a556c1a90a35 0x2ab655683810352 0x1292557c5990c25 0x1fe4558c35f098e))) (q (q (w 0x15843778a08956f 0x5c00089c90cfe 0x10ac217835707e2 0x1b5c37288bd072a) (w 0x1bc437d873b0e12 0xedc18b84ff0df2 0x1586100857c86af 0x37c154467f8c92)) (q (w 0x1eac0c68a710ed6 0x4f4147813b002a 0x1f3432987ef027e 0xc3c52481110fee) (w 0x1fd418b87ff0fe6 0x13441c0878b014a 0x19443fc835f094a 0x1fdc3ff87f3061e))))) (q (q (q (q (w 0x18424e4c8010dce 0x2ae63118a098512 0x1fec55bc651156d 0x1ffc3f9830f1392) (w 0x1fec1ab87f49393 0x135c22680a50ff2 0x12c41be838112de 0x202c30f87190c8a)) (q (w 0x1ff43e587f11392 0xdc440085830c02 0x1fdc3ff87f3061e 0x272601a88050dce) (w 0x13fa55dc0cd0ed5 0x2a9a4b8c42f12e2 0xc5c064828f0436 0x16742d087f50a3e))) (q (q (w 0x19443fc835f09de 0x1fdc3ff87f3061e 0x19cc40080350dce 0x1341994aa79392) (w 0xd5c11387f50006 0x16843fc87fb0572 0x25bc26b89bf089a 0x1914258837d0702)) (q (w 0x202c30f87190c22 0x1fdc4e48673154e 0x1f343e587f10dce 0xd42c186010ffa) (w 0x1fcc18783711002 0xbea199c8050ffe 0x1bbc18a83578d92 0x72c28f86a70a7a)))) (q (q (q (w 0x186430d81fb0c1a 0x235431e85ed0c2a 0x1bec39887090e3a 0x2aa427f85ad0df2) (w 0x129218ac3b70abe 0x12c425a87f906be 0x1fd4559844d062a 0x1f2c3f887fb013e)) (q (w 0xc3c1b888010ffa 0x202440287ff0fe6 0x147c30646a78666 0xa7431946c98c2a) (w 0x1a9a373c60d0c26 0x1ffc3f9830f156e 0x1fd44de83148d4f 0xe0426380a50ff6))) (q (q (w 0x1fe41af84a50962 0x1f2c3f886a70ca2 0xc3c1b888010ffa 0x202440287ff0fe6) (w 0x124c45e40a58666 0x1cb437886d909fe 0xedc38187050e76 0x1cb625886708d4f)) (q (w 0x185439d86f109fe 0x157c29e88e10e06 0x272640283b71002 0x13fc46a84b113ad) (w 0x1fba4ebc6f10e52 0x2ade32f8aa78592 0xd7c4ed4abf9016 0x116c01b85169587)))))) (q (q (q (q (q (w 0x2adc3fc4ad5889a 0x2944058ac3156f 0x2963ff87f3061e 0x16ba561c0e30551) (w 0x117c22e85af845e 0x1c4c4eb85e70bda 0x202c2af87fd0fe2 0x2b66395863693af)) (q (w 0x2afa56fc2c91015 0x2b9e3fc8abf8ca2 0x6342814ae989da 0x275c33384fe95d7) (w 0x2384381873b0de2 0xc5c1db853d145a 0x16743fa89bd0a3e 0x13941af84ef0ff6))) (q (q (w 0x2ba43fb8abf0ff2 0x20242af80a50ce6 0xd42c188050666 0x1fcc18783711002) (w 0x11ac55940a58ffe 0x111406b876a8667 0x29206bc44d08c2 0x15d40ee49d7928a)) (q (w 0xe0414c89bf0bee 0x187c38c861106fa 0x2ae40ee4abf8b9a 0x17dc2fd85750462) (w 0x314350816a8463 0x2afc54846a18d82 0xd43f9830f014a 0x191255fc7cd0ffe)))) (q (q (q (w 0x3141554aed8c46 0x5f43f74aef83be 0xe4a0bec1210232 0x1b6c2828af18926) (w 0x1a7439d871b0de2 0x202c0be81690d2e 0x1eac0c9806b0ca2 0xfac529417d89ea)) (q (w 0x10ac2b1801907e2 0x1b9429e85430722 0x1bec39d87090dae 0x13fc4b886f90de2) (w 0xb6c3c54019862e 0x12d425b880b07e3 0x5f43fb89bd0032 0x16743fd87470a3e))) (q (q (w 0xdec50883d30fea 0x20244fd83af078e 0x1f2c3f889d7157e 0xc3c40080350ffa) (w 0x2942e687ff0fe6 0x1ffc3e6823082fb 0x1c6c34e81688463 0x1ac1ca83c78db6)) (q (w 0x1d1c08881930a87 0xebc1c083d3095a 0x1fd43d583170462 0x13bc27887f70ff6) (w 0x168433a84ed09ca 0x141a118c5cd06be 0x1d1c0c9806b1326 0xebc1e98455062e))))) (q (q (q (q (w 0x1fdc3fd87f50f56 0x139427784f113f6 0x8c440489d709da 0x2942e6817d0ff2) (w 0xd43f987ff061e 0x27fc32240a59002 0x8c620e84a482fb 0x1c622b1c13f095d)) (q (w 0x298c45e44cb8996 0x1c6420e86448d2f 0x188401a86511016 0x64453246e5814a) (w 0x2b3c40546f9819a 0x184437287f90996 0x132e05280350c42 0x27ea372ca930149))) (q (q (w 0x236c46a49938b9a 0x31407b48db917a 0x1ca4374863b085e 0x1b6c0c3873b0e36) (w 0xebc1c88a950dae 0x236c40285cd13f6 0x2acc3fb89bd062e 0x12941a883650fea)) (q (w 0x1fcc3ff86e50ff2 0x20042658809006a 0x108c213841f0c2a 0x1fcc4a540f7814a) (w 0x3344ae86368c77 0x1eac18b855f08b6 0x69c3fa88050ed6 0x19d42eb85cd145e)))) (q (q (q (w 0x3dc3fd863b0fee 0x200426588090612 0x294211841f0c2a 0x69e2d58aa881ef) (w 0x18342cb84a515a1 0x19c44058675083a 0x3dc0528035083a 0x1fec4de89c88c77)) (q (w 0x1944405867109aa 0x1734306851f1012 0x175c3fa87f7062e 0xedc27f46d79002) (w 0x12c426287fb137a 0x1bc436b87f9094a 0xc5c29e87030e76 0x2acc40287f70abe))) (q (q (w 0x175c2e685970fea 0x29440080350fe6 0x183428f84cb1012 0x3de33a863b01ee) (w 0xdb2231c4631565 0x18ee2cf859d00aa 0x1b5e4008a8b1009 0x157c18a83b7034d)) (q (w 0x28b433388e0834f 0x1c120d3c317034e 0x201436b88bd134e 0x135626a8670862b) (w 0x135454846678c4a 0x202a26ac4e50ff2 0x1fc440281a71392 0x183428f87fd0f96))))))))) (q (q (q (q (q (q (q (q (w 0x202a36dc801062e 0x6425884b50ce2 0x1b963fe87cb0fe2 0x14f428388dd0e05) (w 0x20042fc855d0b1a 0x9f413b8adc8e07 0x1fe427887ab0e06 0x27ec1d783df0dca)) (q (w 0x13543fd89bd0db6 0x1ffc3e687f5062e 0x19cc40488010612 0x183428f86110fee) (w 0x132c07b86110766 0xf821d9c035014a 0x1474172810f013a 0x238422d876b036a))) (q (q (w 0x20043fa8317100a 0x17e413a81dc813b 0x1c2429e855d14c2 0x1ac1ca86dd0df6) (w 0x27ec1ed83af0e8e 0x1eac18b851f013a 0x13a427587f50c76 0x1fcc3ff87cd09ca)) (q (w 0x27633988011012 0x236c28f83510b39 0x2a520d3c317034e 0x19cc2ce83510b1a) (w 0x7721edc4f10f56 0x147c381827d04ee 0x1fe427887ab07b6 0x27ec1d783df1526)))) (q (q (q (w 0x1fd418b81a7100a 0x1ff43e687cb0fe2 0x26f433988010ffe 0x1894405809d0ff6) (w 0x18a420f84270846 0x3dc3fb83b30c2a 0xd405283091012 0x18944058ad70996)) (q (w 0x2ba405280f70766 0x107428d409d81ee 0xedc34b40a58a32 0xd9425887f5062e) (w 0x3de25784a906a2 0x22f20d3c9410ce1 0x8cc113427d862e 0x139433a43b38572))) (q (q (w 0x167402a83b287b7 0x262c29186130baa 0x2763e68035013a 0x27b21d9c3af0a0d) (w 0x19cc1848415082e 0x132e2e6809d0bae 0x69c40584c715a1 0xc3c01a809d0c0a)) (q (w 0x132e3ff87f30996 0x69c26acad11015 0x1fcc01a809d0c0a 0x2b54215451d8ffe) (w 0x1b5c383871b0dd2 0x14741fe87f7062e 0x19cc40083e90996 0x27428f85d70fea))))) (q (q (q (q (w 0x157432144cb8b9a 0x1bac37d87090a7a 0x11343fb83170856 0x132c4048645158a) (w 0x2741f4851f0c0a 0x132e2eb87f51002 0x147605980b90551 0x1d1a34bc95b0855)) (q (w 0x5a236dc06b036e 0x33c3f746dd80d6 0x1ffc30482bf034e 0x255c15440cf8fe6) (w 0x14400a80cf0dd7 0xd7c26385a30956 0x2b9c1fc8403061e 0xd43f987ff0f9a))) (q (q (w 0x33e2658673013a 0x26a2265c2f50a4d 0x71c29240ad815a 0xa560e282948a4b) (w 0x18ba202c2f30809 0x14e431845278a72 0x14a60e385288c5f 0xcba19ac2ef0669)) (q (w 0xbcc204432f85de 0x89e0e182268813 0x8b2114c1c30451 0x70c115422d8386) (w 0xdb6178836c8457 0xcc2203c2f3080d 0x14e4319433185de 0x171e29b85c68c63)))) (q (q (q (w 0x23aa1b7c2f106dd 0x14d42bd463385e2 0x15f629a857c8af7 0x172a2c0c5350b01) (w 0x14dc2e245cb8a6e 0x15fe29a857e8b8b 0x27ba37dc4ef1285 0x13cc49e470389da)) (q (w 0x20e04189ea8e0b 0x2732383c2f313c9 0x71c50547098386 0x1cee1778a288e37) (w 0x28323e6c53914b5 0x13ac55648dd8846 0x23ae2738ac691c3 0xd62298c5310c39))) (q (q (w 0x6f4109435985d2 0x84e17583f2837b 0x14820ddc1bb03c5 0x13bc0af41bf837e) (w 0x78e27989fc82bf 0x111a175c53713cd 0x13bc47243f381be 0x1486274893a888f)) (q (w 0x289a30ec2f11439 0x1c233450f8a1e 0x6622a801888cf 0x2340c6810001) (w 0x19f4000467b8cf6 0x72e35281ca8003 0x1a3a17dc6c705f5 0x1b04348467d8d82)))))) (q (q (q (q (q (w 0x1a4636086948d1f 0x1aaa34ac7330dfd 0x1cd436746a58e66 0x19ee39a867a8d57) (w 0x72a000c7270001 0x1c9c36241cb8e4e 0xbee38882fa8d83 0xd5a362c6ef0da5)) (q (w 0x1afc35843578dde 0x1a0635f86808d63 0x520e0c1c10029 0x70c00a41c7838e) (w 0x7160e280148387 0x520e7c1cf0029 0x1f9c00a46bf8f52 0x1b3e3f180148d8f))) (q (q (w 0x52369c7890029 0x1f8400a46ef8fd6 0x563a280148dff 0x772003c00703b9) (w 0x440ee400d801a 0x7763e881dc8023 0x6fe29582ed037d 0x1492176c8330fbd)) (q (w 0x14cc294452b85ea 0x1c46299871a8a53 0x237238dc4190f99 0xbd40e347278a72) (w 0x77641981dc838f 0x1afa175c38305d5 0x20ec36346bf8f62 0x1b3e41b86ce8d8f)))) (q (q (q (w 0x1bba369c78f0da5 0x20d437f46ef907e 0x563a680148dff 0x29b21eac3d50a1d) (w 0x644538450f8326 0x119e29b84668e67 0x2b9a34bc69711a9 0x156a067c0cf07b6)) (q (w 0x2af4067473583e6 0xc2428e84048e8b 0x139c27484e506da 0x17542ce80550e8a) (w 0x27406785231316 0x196c3fc40cf806a 0x33c3a6c8030e8b 0x1e3e32d88028f13))) (q (q (w 0x15fc2fe47a9819e 0x15fe4e3823903a2 0x107c28a83990ce9 0x131430684a514b2) (w 0x1ffc187878907f2 0xe6606787f30a4a 0x7123e6c0b90c1d 0x10123e8c00d000e)) (q (w 0xe1c2fd47cd8f9a 0xf3c1e285e08fbf 0x1f86119822a879f 0xf3c33a47e38582) (w 0x5440d48140879f 0x146430980b50576 0x2924252836106f6 0x1f9e26387f30a4a))))) (q (q (q (q (w 0x145424481030551 0xc2414783cf0a32 0xe643f383fd098e 0x1fba1ccc789019e) (w 0x200c1cc83cf8cba 0x187c53f4399819e 0x197432787ef1016 0x1fcc29288030732)) (q (w 0x259c1cb4399819e 0x1f9e20b8a328f13 0x1fae30784190c25 0xe64419c4e50e89) (w 0xe5a1ccc0cf1006 0x176c33a48dd878e 0x19d249dc7f511cb 0x250e402893d8b9e))) (q (q (w 0x1d324a5c1690f55 0x29643a244c5898a 0xc3c2628803071e 0x1d3606787f30ffe) (w 0x17dc2fe8239138d 0xe643a6893a92af 0x19d42e789308e9b 0x105428b85150732)) (q (w 0x1ffc18784c50e9a 0x171a262c0cf0fe6 0x2394262474d8476 0x188404a44c58732) (w 0x6040228160812b 0x20cc2624045824e 0x10120b0c0cf1006 0x185453f44c58166)))) (q (q (q (w 0x44003896a9067 0x23c40b54931801a 0xeec1e3839292b7 0x46452643c780d6) (w 0x259e285864492bb 0xaa24d3c18f078d 0x17224d4c29101ca 0x116c2f945c98ace)) (q (w 0x37c0b2876b0d36 0x1ac0f98a15018a 0x1eac4b5878b0316 0x44409d813f0262) (w 0xe640678803079e 0x1fdc3a387a90ff2 0x1fd41f483fd0806 0xdec1e284a50956))) (q (q (w 0x1fe426384e507a2 0xf1640481610f52 0xd6c3fa89a71285 0x2924252811106a2) (w 0x1eac3b5848907fa 0x29440d481b50e8e 0x145428c83090732 0x25aa1e8c4e5098e)) (q (w 0x17da2f9c0e901e2 0xf443fc49438b9e 0xf161e281610f52 0x200a1e8c1fd054d) (w 0xfa425449c98c9e 0x2736526842d0222 0x202a3f0c7e1143d 0x15bc00649d79392))))))) (q (q (q (q (q (q (w 0xb240d486430282 0x28fa4f2c15105aa 0x100c4f249e7819a 0x170c25284ab0a32) (w 0x1c6430f837f0706 0x139426383c513ae 0x33c3ff87a90ff2 0x112a067c1610732)) (q (w 0xc6c1ca4161865a 0x174433a406780ce 0xf1655e88028733 0xe422e1c6570ff1) (w 0x5923d4c5e711da 0x3944b5495592aa 0x169c2ce49d781d6 0x27ae11a85ca93cb))) (q (q (w 0x27be2ce89ed8b4a 0x1e2a473c8e71001 0x169c2f349fd8232 0x63c54d4a0b8ce2) (w 0x60a506c45b019a 0x1ac4ba407b80f6 0x2bc4b54975862e 0x14c50ac445153e)) (q (w 0xfd450ec4a50952 0x28a632a8802944f 0x28b61b285d70759 0x1ffc188831711cd) (w 0x29dc357896a91cf 0x1ac5064a2f8946 0x6d40d4876b0f56 0x1fba528c3e91467)))) (q (q (q (w 0x202c529c2c90cb2 0x17341ed4a5b8c9a 0x296e52d880687b7 0x8141724a63819e) (w 0x16b42d586ca94db 0xb9411b82808d97 0x29de274809e94e3 0x201a545c62b0c89)) (q (w 0x4440b345c38b86 0x18ac3a686709527 0x2a6e31586708e9b 0x89a4f7c36513dd) (w 0xa842934aad857a 0x8dc10182808a4f 0x19c2055c0ab05ca 0xebc37245278a4e))) (q (q (w 0x148c302880113f6 0xd440487ff0a3e 0x24c2372c5cd013a 0x2afe11b89318ffe) (w 0x200429185d511cd 0x2741f4842b062e 0x15ac3138930958f 0x86c4fd85f713b2)) (q (w 0x16742cf837b06fa 0xd43ff87f30c76 0x6341f84acf8b9a 0x2b5e0f582aa95ab) (w 0x1022512c41d1449 0x2b7622484410166 0x18ea574c58d0f55 0xcf42fb4af38606))))) (q (q (q (q (w 0xd1c2fc4af58682 0x17544674af78bf6 0x2be613f85fc919f 0x167257dc5230dcd) (w 0x2bfe2ea8afd8a46 0x14c631e82970a61 0x2c0631283f70c19 0x183a298c5310c6d)) (q (w 0x2c161448b038c4e 0xdde1bb83730721 0xe4402080170d01 0x29c1094b07872a) (w 0xf72584c42b085e 0x1b8a1eec1870332 0x10bc0538213160e 0x15a446740a78856))) (q (q (w 0x2bd44674b0b806a 0xd7c498830f0ad6 0x2bf411982a10c4a 0x1fcc2d886711316) (w 0xbea586c5cf0ffe 0xfa4370809d066e 0x1fc43fe842b1612 0xfe404e42fb900e)) (q (w 0x1b863ff87f3061e 0x2ba2584c32512d5 0x9e44984ae989e2 0x1d1c16c82e505aa) (w 0x25aa587c1870332 0x234450a412b8256 0x1294254836b06be 0x285627687ff0fe6)))) (q (q (q (w 0x2c462d9835f0b39 0x289a589c4ed0ce9 0x16c44ec8527083e 0x1041ac4a2789da) (w 0x245258ac3950722 0x38402e49158b9a 0x58202ec9c501da 0xde42d7416181e2)) (q (w 0xde62af85e70bda 0x8cc1b58aad0951 0x149c2ce859f0832 0x20142e685b113b2) (w 0x1fc43fe858306f2 0x132c40584b11012 0xff450e45af8a76 0xf743c549c589da))) (q (q (w 0xd7c37043dd89a6 0x2c2c2b48afd143b 0x2843a34aad919e 0xee40c38049009a) (w 0xc9427f850312d6 0xd437a8343067a 0x10ac57e85a512a6 0x148c1f48403093e)) (q (w 0x4bc27140a18622 0xc1404e412f8e06 0x287a57dc7ff15f6 0xc140974b1780aa) (w 0xff404e836b0606 0x2854190896e825f 0x13b43ff87f30882 0x2c66587878a942b)))))) (q (q (q (q (q (w 0x2c6e09f836b0955 0x200a58ec6550789 0x180c46a4b1f928a 0x2c8e3268ade9643) (w 0x2c9609f836b0959 0x42a593cb070da9 0xd441c94b29815a 0xd41128b089657)) (q (w 0x17542918afd0b4a 0xdac58486e0965b 0x100c3f78b2d06be 0x2c344058afb0ca6) (w 0x172a584c5d5155a 0x169401a82350606 0x2c362ea852315fa 0x1cd64b583250e69))) (q (q (w 0x2c341af836b0dc2 0x17542918afb0806 0x233a596ca5b1612 0xa4439a4b2f8aba) (w 0x12b239ac5d50a46 0xc542836b00a2 0x148c04e86130e6a 0x179c1888b2e9663)) (q (w 0x1bdc4ac86870856 0x2b542834b2f8de2 0x128457e85a7165e 0x13c43d58b3107d2) (w 0x2cb41db85d5157a 0x26f43fb8b09100a 0x2c2c5864b0994b6 0x2bec24f80a115fa)))) (q (q (q (w 0x12c42ea89bd0fee 0x156c1a085549617 0x2bf41b58734965b 0x25bc309860d0cd6) (w 0x148c2ea87f30ffe 0x157456688048e6b 0x2bf44678aad0b4e 0x2c2c39a849f0142)) (q (w 0x1fdc2ea8b090962 0x2b7a050ca5b137a 0x200c32e87ef0c9e 0x153c15340a18142) (w 0x127e33a828f149e 0x1842556c28f0c21 0x236a566c28f0cde 0x17344028a410c2a))) (q (q (w 0x20041a887ff0cea 0x2afa520c4a511b7 0x245457b86270aee 0xedc40285b113b2) (w 0xbe41ac4abf875e 0x5a405386d500de 0x263c4ac8b070222 0x1bc406884ad11e2)) (q (w 0x141c53283510dfa 0x2afc56a848f152a 0x19cc27887ab01a3 0x202c401809d1482) (w 0x1fc43f786530cba 0x200418b86010f96 0x236c18286309483 0x184429282a1013a))))) (q (q (q (q (w 0x20243f9828f149e 0x29044008317094a 0x1fdc4de8a5b0142 0x2b2c31848db9012) (w 0x27418280d11597 0x293c30885250b06 0x1f2c3f887f3051e 0x290440083170c02)) (q (w 0x1fdc4de8a5b0142 0x13c43d586731012 0x103c46a40d191b6 0x256446580a70856) (w 0x13fc37886f5131e 0x1842207c317076e 0x194c3f7828f0e4e 0xb5449848db9016))) (q (q (w 0x16c457b827504f6 0x290632e88030b9a 0x25bc5208acd0fdd 0x12c4207880511b6) (w 0x1fc43ff87f301a2 0x123c4de88090f96 0x2844008a5b0c02 0xa8431840d18fee)) (q (w 0x12ac160859b0c1e 0x130c5754acd851e 0x4c409d878b0f56 0x296c1fc8acc95bf) (w 0x1fbc56f864f1006 0x254c37a880b0ca6 0xc5c06883e90856 0x26f43fb80a11002)))) (q (q (q (w 0x141c1d785f6959b 0x1b5c29e858d0aba 0xb04307851f0b26 0x2004404828f1596) (w 0x2b3427887ab0ce6 0x194c40187ef15be 0x296c1fc880b0c9e 0x254c37a86e911c6)) (q (w 0x26f406883e90856 0x1fdc0508801062e 0x20142e68abe8b1b 0xd44370827d0722) (w 0x2b2e18b84ab1462 0x17342d888f713b1 0x1c043628b1491ef 0xedc20781bf06ee))) (q (q (w 0x128c47b88050dae 0x1f2c3f888031596 0x238c4938601091e 0xc5c1f4842b0dd2) (w 0x197455343779002 0x179a1bbc377154f 0xedc2af851f13ca 0x200447b88050dae)) (q (w 0x2796553880291ef 0xddc33984a111ee 0x238c52d88090b1a 0xfa421586e90d0e) (w 0x200418b89bd01a2 0x2c7a1bbc7f70142 0xf74405858d8c9e 0x126c2078503100a)))))))) (q (q (q (q (q (q (q (w 0x254c37a83770962 0xc5c06883e90856 0x296c30080a11002 0x20243e587f1091e) (w 0x2002050c9bd0fee 0x2af428f80198032 0x16c40f08abf0c76 0x1fc43fe87f30b9a)) (q (w 0xc0c3fc838f0f96 0x13fc395853081a3 0x194432b849107d6 0x1bd40f084fe86ef) (w 0x1c841bb842b12a6 0x1a9c29e81bf0d2a 0x2af440083170abe 0x2740688805076e))) (q (q (w 0x195c403865f0fde 0x196c40186511016 0x1b9456743778ff2 0x20241c780d107bb) (w 0x197c3f789bd0fee 0x19444058657100e 0x2843fc865b1006 0xe4424984fe81a3)) (q (w 0x1ba44a989270dea 0x196c1e243eb8856 0x20021e2c0a10ff2 0xedc1f583c5062e) (w 0xddc1f480d1100a 0x1fe44de87f71012 0x148c00c40d18142 0x1fcc31d81e10a3e)))) (q (q (q (w 0xe3c3e587f10ffa 0x2a1200cc6730ff2 0x24c40f6896b1212 0x184c596828b0526) (w 0x27433987f30a46 0x157c364890c83c3 0x78440088cd062e 0x169c2d885b9100a)) (q (w 0x2741818abf0032 0x2bcc56740198ce6 0x1fcc2d889d90c0a 0x2e4581801083c3) (w 0xc1431d84050b72 0x233c47385710606 0xc4418b88010a46 0x78440283b707d6))) (q (q (w 0x344339801907d2 0x20241c787ff0fe6 0x197c3f789bd0fee 0x19444058657100e) (w 0x2843fc865b1006 0x2bf41be863a8033 0xb4426d40d18a46 0xf740f0c303060a)) (q (w 0x7b63fc84fb071e 0x1bc44ac81e1158d 0x7b440283b709fe 0x202c40180190962) (w 0x194432d87ef100e 0x2843fc865f0cae 0x6627d87f7137a 0x2a7418880c50895))))) (q (q (q (q (w 0x1e2c3d5818d152a 0x444098813b06a2 0x28627684a9094a 0x24941688b190a0d) (w 0x149c2d385e70e3a 0x2014400855f076e 0x2841fa8b1d1012 0x1fbc5138805076e)) (q (w 0x195440184ed0cb2 0x64403864d1016 0x1c4c2d7850483c3 0xe44493898f0dee) (w 0x63407084430622 0x20043c587ab12d6 0x4c409d813d06a2 0xedc25484a5142a))) (q (q (w 0x13b458d8a27100a 0xcb422441ed9016 0xc3c19184488517 0x202c3ff87f30b6e) (w 0x2c6c4b5844d0c9a 0x200c27686590fde 0x38429388070caa 0x7b41ff83f512d6)) (q (w 0x117c22e84610ed6 0x200c58d81e1089a 0x196432a880b0fde 0x13b440488070c9a) (w 0x2a743d541e18032 0x20144b583b701da 0x245406280af00ba 0xcfc1a283490896)))) (q (q (q (w 0x19744058803013a 0x7b6088844d0ca6 0x202c46286f115bd 0x2014062891502ce) (w 0xd141a483b70896 0x113404e80a1067e 0x1e2c0c68111138a 0x12a409d87ab0262)) (q (w 0x184a050c4ed07fa 0x112c19685250576 0xc0c184848d01c2 0x4f44b580a114b2) (w 0x129402981ed0fde 0x7841fe89c50952 0x13b427d838f0fe6 0x2bd422040a18032))) (q (q (w 0x194c520880a81c3 0x22ec17c853083c3 0xa5c341870f0e4a 0x235431e822f03f6) (w 0x1bd434388cb0bda 0x157c27f8aa90dee 0x7ee497816683db 0x3743d58117031a)) (q (w 0x1184222876b018a 0x20141db81ed089a 0x134c400878b03c2 0x200c1fe873512de) (w 0x194c32e88071016 0x1ff43ff87f30cb2 0x37625884ed0f96 0x7861a283491229)))))) (q (q (q (q (q (w 0x3743f78b23100d 0xa5e40480190142 0x382168c3fd11b5 0x3862e685b103c2) (w 0x184c33589430a49 0xd141a4828f0c22 0x78607087f30882 0xc84292866f0c19)) (q (w 0x78427683fd01c2 0x1ffc3f982d112de 0x2002070c3fd09da 0x184430a88d5093e) (w 0x13fc37a88cb051e 0xedc2588441089a 0x161c2c2831483c3 0x1f2c3fe81ed1552))) (q (q (w 0x2014400855f076e 0x1ea42c2880283db 0x1c0c1a8836b062a 0x7b406b896b027e) (w 0xc8c19088010abe 0x19844b781e10622 0x38440283b705a2 0x1fbc14b860107fa)) (q (w 0x13b405084b101ba 0x6440487ff0fe6 0x2dc203401995ce 0xd7c55880a18956) (w 0x35e2728309098e 0x101206eca110a31 0x10aa070c36d0016 0x86c2e541e1862e)))) (q (q (q (w 0x1fe4272858c83db 0x643fd880b0ca2 0x16940f6859c852f 0x434054810e83db) (w 0xa3c1e889308153 0x1fbc1728a210586 0x202c32688070ca6 0xec42d585e685a3)) (q (w 0xc5c57d8800862b 0xeec519842507d2 0x1dac3a380cd00d6 0x6a40da81b70f56) (w 0xa5c40282d1030e 0x193432788071006 0x1fec404838f0fee 0x255a14bc80b0032))) (q (q (w 0xb4618185cf0ad2 0x147c18883210dad 0x1ffc1fe86e70882 0x201a191c3051012) (w 0x11021bbc80b0c9a 0x202c28d833d1506 0xddc067846909ce 0xf1600c87fb052e)) (q (w 0x33c23489c515a1 0x27c44a2832287bb 0x314292816b0d36 0x1b9c22084450642) (w 0x1ac1ee84e107fa 0x6a40db87ab0e8e 0x11a41e28187035e 0xddc0678303060a))))) (q (q (q (q (w 0x1fcc405829709ce 0xa5e00c87fb0ffe 0x12aa191c5bd0a4d 0x294c14b437786de) (w 0x2aec21643c5900e 0xa9a1eec44d08fa 0x283c3f743f5851e 0xc14181840f8cbe)) (q (w 0x33c51184c90ff2 0xa5c00c87fb078a 0x110c2728ab68887 0x110e00c87fb052e) (w 0xe4a249ca5114b1 0x33401b449f932a 0x6a43d5806b084a 0xe3c4678801062e))) (q (q (w 0xd1c1d78443030e 0x33c1eb8747067a 0xde00c87fb078a 0x14541eb87470926) (w 0x20241c787f309ca 0x1fec1e280cf0606 0x1fea1ebc4430032 0x10962218019036a)) (q (w 0x1a6c29188cb14bd 0xc4418b8a4d1002 0x10b421783e90932 0x200c2218187078a) (w 0x334404845b0cb6 0x6bc4fe81668927 0x33424986ed11e2 0x13ac3d584250ed6)))) (q (q (q (w 0x200c01b85150ce6 0x1fec1eb87f90cb6 0xde22181870032 0xdc3fb89c5156d) (w 0x269201bc297078a 0x3340c383170db6 0x110c22681a90f56 0x11f43b584690fee)) (q (w 0x1fec1e280cf006e 0x2c5c1b743d78032 0xfa44f381110956 0x61c18187f314b2) (w 0x11a43fb850b089a 0x1d14067847d0ed6 0x233c401865d0fde 0x6a43d583d71002))) (q (q (w 0xe3c01b833f0692 0x643fd83c5019e 0x103c3fc40378886 0xc0c18280370992) (w 0x1fec14b83c5019e 0x130c28240198032 0x1eac2788674806f 0x2be43a342978b9a)) (q (w 0x133418743c58772 0xe1c4f543d789a2 0x1d1a207c59d0b4a 0x1743b580750336) (w 0x1eac0bf891f0302 0x25da212c1870fee 0x124e58a84438d9a 0x9f4229831706e6))))))) (q (q (w 0xfc2266c413076e 0x173c2e443f1961e 0x11bc232830e89a3 0x134e028822688cb) (w 0x1922145c0f10515 0x113c27f45718ace 0xcfc57244bb8976 0x11e418745858aa6)) (w 0xebc1e2458d8902 0x78b 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14647012050793696149510),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(12,136351119433774),(26,8966185102140568354862),(27,12987070831176628568093),(34,67103500276667713489895563),(46,64986182951343385609617441),(51,12322888955985366491143),(61,8191075032088662122631),(64,76168193357941247314985006),(65,932332543839166510),(74,9187573055923462799573),(78,8966176081197418266670),(79,15772401871),(80,599230082514666463382942146762),(82,1013431976244936864),(83,3813882065134267505692918882532686877061300258),(84,995414275643351176),(85,72543850995425226544849040),(86,116560246309013),(100,102266259349550),(103,1094498417932353582),(104,4929214864481350121460823431430338),(105,136905573966035),(107,8929282601297611768013),(110,596756016009306079611418329248),(112,65894353330339971014951115),(123,2620639767961050133964522730013912725388451886),(143,8043744272225300602907),(148,707150362641645626),(149,66195108797988961149567022),(151,41875611074658063816857377124459307054),(162,4422065477593258662771390460035211),(163,8412728724089973891266),(175,990912328639307915),(176,1040453574143393927),(190,9187577552375861838018),(211,76473561164708137047490754),(217,16174547089),(221,1324114368224616454),(222,10994736881380184383498),(223,194621209395299),(224,873790146729820294),(225,873792345753075846),(226,873796743799586950),(227,124804368777350),(229,14647165183078376472610),(230,873791246241448070),(231,873793445264703622),(238,107214464712872),(240,12618036865563303231567),(241,968389382498336903),(246,623994324130717185556325417147),(250,1035923583082487942),(252,1860035030454681622),(253,29319845686869884500394006),(265,12470512453668838203410),(275,837765199746654346),(276,1053944579064430763),(277,1053937981860438154),(278,1053944578930204810),(280,8191340776356742578378),(318,100949475365906288218857546),(323,12147933331),(325,1040453574210543751),(330,1089973376486105234),(331,8892389109848636506142),(360,9298244509318174605513),(373,1067481768574460076),(374,125903880405126),(381,465545327549641548490088692914034854903854),(394,13577366650333038239821),(401,76473708765689470978261197),(407,963883583378350214),(408,1035941177416278150),(409,5050889511737605886570319717138626),(410,1035945575865442438),(427,14942313105852063088706),(428,12175328519691929477130),(438,981897982156300426),(439,1053955576194228362),(443,579423041886100374585972310154),(444,4103505916690493054526937070523963172245274690),(460,16175055055),(461,72241509049238551336198351),(462,1630343),(473,1585381974309797920),(482,596759038581893292805417721902),(483,34155069322960886986653713),(484,134706483585174),(487,102266259202094),(488,11946827945),(490,626470506477604812164561510594),(491,8412710713539151020189),(493,132506923573467),(494,6937141223058191794999097934856223),(501,240187873930778821369963077702),(504,1139506369746288673),(505,11342651527),(506,16308986022),(514,981902380739747986),(515,1089988771796639890),(516,1089990970819895442),(519,76171182144862937690120394),(530,549697971397896149572794982430),(545,12212194982943049449538),(547,1058466873409683663),(561,4665511348960878666577369881968834),(562,9187505488733838868674),(563,5111756551216299013700069774164103),(585,454634856505781752285016908601761049657410),(591,1292577078822649870),(601,1585381974309830688),(604,9298167939323382202461),(605,12987070831177098764368),(610,981902380739747991),(613,16242229475),(614,3724378273398822608778589574585425994185302082),(616,623997044324487282064988283088),(617,837765199746654363),(618,138553096257582),(622,1135030266232520860),(623,12987016787981636993041),(647,3579064710499651502097),(654,1728659),(656,76472970819351584162988192),(658,128658297348290),(659,9335169527061367455956),(660,133056612294850),(661,15705358563),(664,931043344219167655751412547668),(673,24181431293125797785845777),(688,8855486620552901755047),(689,8191340772507713495179),(696,136905372786904),(701,1117024664621465800),(702,1080992019110232232),(703,41875712501565594377366083963352350920),(704,1117024664621220008),(706,589329584920792354225089265858),(710,9187505488733100589209),(737,133055538118702),(738,1135039063399415980),(739,1080994218401956012),(741,1135039063399170220),(761,968369587530842158),(782,72241730450702581410390176),(791,1135041812513849524),(792,1135043461982617780),(793,1026940026280878283),(797,589330793994185921993159311554),(803,122060220809351),(805,16711950489),(819,1139544312227045589),(827,14351864145614343323654),(828,9335079445721024839833),(829,14499438098204019736582),(830,3547409),(831,75264487744119319828168871),(832,15089733908562725388294),(834,4340945734233459909459250740641806),(835,3481969),(836,3514655),(837,3547451),(839,3547417),(840,3547421),(843,299616552525258930575983132742),(847,1121529912374952103),(848,1950141653927059470),(849,2028404384168011861222355525255174),(850,3186983),(852,136905574195369),(853,3219787),(855,8781650092566125297799),(856,3350827),(857,34156139369233948128624654),(858,3481903),(860,1364652816480206896),(861,3416379),(862,71939757236704607076925582),(863,711649014735487006),(864,14647165200672710262850),(865,13097638698481107927106),(866,3318091),(867,1089951383434608754),(869,20771479616325677961960456857401491490),(870,3187019),(871,1080944184179867760),(873,702641815480746012),(878,10551893412126692425745),(880,73450914497703847856029742),(883,76171477315282266889027794),(885,1458311),(887,1116972981198831736),(892,29319698144468883111927833),(893,1139531116141191322),(895,1053922586415644778),(897,1094495120404332698),(898,1040449725382910154),(899,1103514963975757970),(900,1053944579265749130),(904,131406874820783),(908,1139547611231781084),(909,136355885244595),(915,16645005533),(918,139104597409885),(921,3579060201952221806617),(923,3416445),(924,68008940262778372371365946),(925,977398780709625990),(930,119858445246510),(934,76473745650166570851934412),(948,684627416971264024),(951,1080963428049485968),(964,1544778107864006670),(967,128654538137646),(973,8486340030308973068315),(998,73753441132045579415355603),(999,837749804301860922),(1000,68915929865480813025755282),(1001,927821796849270862),(1003,963869287847886934),(1005,981864992377716826),(1006,1008886590141939808),(1007,8892402621749313249456),(1008,8966171564951662182538),(1009,8633918497494601515146),(1011,133605831188693),(1013,133605831123122),(1014,1135006073687965820),(1049,133605830910069),(1115,8966117539351138853062),(1116,8264925050529462878257),(1117,13429788191944845393964),(1118,12322934001327489499206),(1119,8412692695292954902722),(1120,8781650092016033931406),(1121,3383655),(1122,3383583),(1123,9150621011627119288416),(1124,9150666047626010296409),(1125,3449209),(1127,1094503917638443206),(1128,8412692696941886718105),(1129,299615645461932312132019552281),(1130,13872496542763753201752),(1131,2892063),(1132,1589788262728384526),(1134,23879015370781403396653070),(1135,1697914241036337190),(1136,123709555318943),(1137,3481959),(1138,15503966415),(1140,8966117539901095993546),(1141,1121520017039089872),(1142,3023183),(1143,1855536378696826912),(1144,3547423),(1145,8781708627814261244046),(1146,16308986006),(1148,8855419025868775497821),(1149,2482463),(1150,8781650092016033448007),(1151,130857723322563),(1152,14631256171),(1153,10551947470165694996494),(1154,1080956830509564006),(1155,747772005199160331514836926478),(1156,73450914385104509913620614),(1157,999917325447807118),(1159,71939794188715908004135051),(1160,8523395679932774670486),(1161,1364608281359892494),(1162,1139543212648366288),(1163,68917073743779359821660314),(1164,136904768675993),(1165,1139547611231568050),(1166,10537107514),(1168,963850593868234838),(1169,86871955701790),(1170,3514721),(1171,3481935),(1172,16174620832),(1173,3514703),(1174,2744623),(1175,1292586425543950368),(1176,810743601982406702),(1177,138553096355898),(1178,1134987379708313724),(1179,1135009372759793820),(1180,1135009372759654556),(1181,1040453571390849070),(1182,16175128798),(1183,136905506881749),(1184,9335079445721964413122),(1186,16175161566),(1187,76472860107331154563776590),(1188,878304192523108507),(1189,86444616280977668955127822),(1190,122060556427459),(1191,16980418780),(1192,626465670036407043956284080288),(1193,3449175),(1194,12654610566797003505678),(1195,76171219038350535755956428),(1196,3383639),(1197,1950076232918024206),(1198,86441553801698162977775641),(1199,3023135),(1200,10403102867),(1201,138550478880798),(1202,3547439),(1203,1121530462735163553),(1204,1508754259519782934),(1205,783706608773414958),(1206,8781442908839042203787),(1207,9335079443522806939842),(1208,29319845722928921377816598),(1209,127008895279279),(1210,2089306092920087586909012038434833),(1212,139104933011672),(1213,15973753047),(1214,8191340759860443791502),(1215,67706745750898610778406958),(1216,8191322725120096682118),(1217,8781708627814328426662),(1218,122060220686486),(1219,14899863727),(1220,1139547611231699122),(1221,1094504467595583658),(1222,15973753039),(1223,3383631),(1224,2892111),(1225,614091105974102072920221810888),(1226,2744607),(1227,1292577078822617102),(1228,9335137999663073435824),(1229,1482918),(1230,130857387450534),(1231,131406941790383),(1232,26599578080260235488051214),(1233,15705260218),(1235,34155069322960336895287313),(1236,16308756627),(1237,8265123215508995563547),(1238,16309330130),(1239,14508844000472858901004302),(1240,8892402614600339890343),(1241,614091106047893552814687125672),(1242,130853629141134),(1243,2040037),(1244,12550611091),(1245,1085498366644265136),(1246,9150548926544216793134),(1247,130857655943341),(1248,1135039063399211180),(1249,1080987070167130256),(1250,73450361095388234645880878),(1251,1135037413930401964),(1252,128654538416174),(1253,977373487780929670),(1254,465553802351932820580244818194991379849238),(1255,8191340772505632850059),(1256,1071985919098216587),(1257,13577312602189237444625),(1258,9335137999664885547178),(1259,783713756471443502),(1260,1139544862318485724),(1261,626466576841461225469628711106),(1262,626466576804567740071324213442),(1263,139104060407989),(1264,130853629173902),(1265,932341341543014542),(1266,139103925813294),(1267,26599578134303431016529945),(1268,122060489121946),(1270,623994324130726197704858894538),(1271,623994324130717185557332091084),(1272,3449191),(1273,68917073748282960657318082),(1274,999917328870465671),(1275,8412710712439907877058),(1276,68916852346815081822617794),(1277,614091106047893552814687387848),(1279,9187505493132019597506),(1280,8412728729038447247554),(1281,16711876713),(1282,136903694622889),(1283,122056529404051),(1284,134156727763125),(1285,111230510556046444047695952),(1286,36573216146123571549315086),(1288,8892357587952331268290),(1289,8191075032088930558091),(1291,1013431976446238880),(1292,74961702850856956909060248),(1293,999887088878043283),(1294,73450914497703298100215854),(1295,133603213525146),(1296,1417376),(1297,1013431976714641568),(1298,139104060383445),(1300,128654538334254),(1301,11342708881),(1302,8670969634171181908110),(1303,39549036111814773608481483881861759022),(1304,9335110969269954388122),(1306,8966135555399117086874),(1307,1094503914617913483),(1308,8670969634171249090758),(1309,12986944727638752886809),(1310,1080982122229792827),(1311,26599578134303431016529942),(1313,29319845722898681519357974),(1314,36890519250730488161581304996241334294),(1315,4929167816411778635369229192519702),(1316,999919527894032538),(1317,806231205188165770),(1318,10551929440923711389721),(1319,133605831098555),(1322,1099011915513651410),(1323,139104597278893),(1324,579423041886100376785130193090),(1325,16241770542),(1326,1693488165703065688),(1328,1085498367919587497),(1329,123708481323054),(1330,29319698144468883111936022),(1331,8412728726838417309849),(1332,1292586425275514912),(1333,29319698112917294823981070),(1334,15637749920),(1335,10551803340134145040406),(1336,1080959579356135568),(1337,5756068777307792465944),(1338,1040449725517127830),(1339,15772426447),(1340,1094473127419133998),(1341,9335124487216131842250),(1342,3023201),(1343,134156727894203),(1344,13577312604388663763017),(1347,1589788262728417302),(1348,1094470377029451822),(1349,139104932790485),(1350,1071986469457453099),(1351,14161428627),(1352,138550142787630),(1353,1288114707726852118),(1355,1035925232752582790),(1356,716157013214765195),(1357,1139547610761887957),(1358,29319698112917294823981078),(1359,999917878962176135),(1360,13577312604388730871887),(1361,71939277589828545434697863),(1362,52593992269952896666443801),(1364,34156139369260889183813712),(1365,1085498367583994025),(1366,134156727763131),(1367,8966194109340494217387),(1368,8670983146620136865997),(1369,569519521424225367597751271618),(1370,1589788262728417294),(1371,139102852071470),(1372,136905506832565),(1374,15772475614),(1376,136903694917843),(1377,14429864089),(1378,136905574064343),(1380,126455783997608),(1384,119858445393966),(1385,1121527164602957993),(1386,9334836180961596809247),(1387,15503532182),(1388,1589837196700745816),(1389,136904701575337),(1390,73148203422957272563351750),(1391,7139950454746297217838071340007470),(1392,134156727894197),(1393,136905506963637),(1394,589329584920792352575284904130),(1395,14631157806),(1396,72846008866022264651759649),(1398,136905506881717),(1399,319511),(1400,12322843926036474355726),(1403,1085498367919333552),(1404,1085498367650955409),(1406,8966189606292300816586),(1407,1094504467595583690),(1408,1139544311555875029),(1410,139104530219189),(1414,623995230898868875571689275438),(1415,9334836180961596809245),(1416,8892402629447102718157),(1417,15973703895),(1418,827043686533867342118183862342),(1421,8670969634721742938251),(1424,113643491673817066601381971),(1426,8670960626972128403595),(1427,6775144348107096136484854834585618),(1428,65289816484907333759189128),(1429,1504313881341321230),(1430,1071983720075436198)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1314897,get4 s1314897 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1314897 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16be20e8381117d 0x19222e4c5b30bed 0x18bc32246838ada 0x28605084a48d2b) (w 0x5aa353c5b7061d 0x282a07dc09701f6 0x190a364c55d0c7e 0xd7c53d46d78c5a)) (q (w 0x16dc15e85a28db7 0x1922372c35f1462 0x190a376c30f0af2 0x19cc372470f8cda) (w 0x175426546e58db6 0x1c962728abc8e43 0x18ba395c6810da9 0x15d432447358542))) (q (q (w 0x22fe1828a628f53 0x23362be81d30c5d 0x24c246dc62d0c89 0x201216ec2dd05be) (w 0xb7e1d783b7122a 0x17220f0c3ef03c1 0x10cc04e45c99422 0x148c2ea833f0b0a)) (q (w 0x17ea219c7f3119e 0xd042204585875e 0x239e1fe84ed013a 0x23de2b68a1d1619) (w 0x1c62486c4030c25 0x17542b6803501a2 0x25bc38c491f8fe6 0x1ffc3f980351263)))) (q (q (q (w 0xedc2d48aa89287 0x170413b85fe92ef 0xb461a282d08b83 0x12924d2c5e10ce9) (w 0x1c624f5c38706fe 0x169c55444cf899e 0x25bc4028719076e 0x1fcc2ae83490ace)) (q (w 0x27f6321844d0ffe 0xff427689eb08c9 0x2c3c49285069417 0xedc364878b0e3a) (w 0x159c2b7880505ba 0xc3a16ec643089a 0x2744e446c98702 0x1fe400c83fd08de))) (q (q (w 0x2c52507ca5b0ca2 0x17343628805076e 0x147c0df859d0e02 0x1ba449388e30a7a) (w 0x2bfc40083170856 0x1b841f4837106be 0x18042c1809d006a 0x15741a489c90ff2)) (q (w 0x296c328844d0ff6 0x3da01aca0f0fee 0x1be43d584f10276 0x113404e84810ed6) (w 0x2c54540844281ef 0x13fc25d83730cca 0x249c34386f504fa 0xfa421586e912a6))))) (q (q (q (q (w 0xedc32987ef01ee 0x11343fd87f10ffa 0xc5c2c186510ff2 0x6401a84331002) (w 0x283c3fb838f14b6 0x1dac066829681ef 0x10bc1f4809d0902 0x12aa13ec44d0856)) (q (w 0xe44258835115d2 0xf1422684ff0a0e 0x1bd432987ef15be 0x9f43748953124e) (w 0xc5c07b88050b9a 0x641c784331002 0x19443fc844d0ff6 0xd450787f714b6))) (q (q (w 0x3de25d80a6806b 0xd640580351391 0x642378943156d 0x14f213eca5b006a) (w 0x183c374851f11c6 0x101418b80b90856 0x27440083e9082a 0xe3c2ae8349123e)) (q (w 0xa5e3fb861f089a 0xfac3f783e91559 0x200418b844d0cbe 0xe3c14b843305be) (w 0xd400c861f0ff6 0x123c13e87f714b6 0x250c1a4864284fb 0x6430f827d0ff2)))) (q (q (q (w 0x1e3c13eca5b006a 0x119450584ce852f 0x187c4fe87fa85bf 0x1fe400c8a5b006a) (w 0x12c416e4297852e 0xd430f87fb052e 0x29e214bc01914b6 0xb76292860f0cba)) (q (w 0x187c13e8803052e 0x6452d87f3006a 0x10ac1f68b26806b 0x263c4ac82fb162a) (w 0x25c455486f10b56 0x200c3e587f109fe 0x1b0c0df427d876e 0x27c4389853d062a))) (q (q (w 0x19a20dfc6d9131e 0x1c5439b86450c2a 0x6fc24985ab062a 0xc5c13e8453089e) (w 0x178c1db88f71002 0x202c30087f10ffa 0x1fe447387f70aba 0x181432241bf9006)) (q (w 0x1734370809d1622 0x3da13ec7f90ae6 0x263c4ac8925099a 0xc5c2f387130e3a) (w 0xedc0df88010cca 0x1fdc13e880511ee 0x1fc43fe855d11ce 0x200c3fc86010f96)))))) (q (q (q (q (q (w 0xd6207bc80b0c9e 0x5c17c83ed0e56 0xe54053842b0082 0x1bc44c78959117a) (w 0x5e1db84ff12e2 0xd454880f70c91 0x25e452d80190ff6 0xd600c8a5b006a)) (q (w 0x2b22020c7cd0c19 0x15b42bc80f7851e 0xd400c8a5b019e 0x6fe40586530fde) (w 0xd4067847b0c91 0x25e40df801914b6 0x296c01a80cf08f6 0x27c3fa40198032))) (q (q (w 0xc2405040358032 0x15f20dfc9ef081e 0x16cc187427d840a 0x1fc02e8182852f) (w 0x1eac2128747154a 0x10a40c381910336 0x194041894a80bb 0x201c01a8a2880ff)) (q (w 0xc5611a822685f3 0x1e603e807912d5 0xe462ba856703e9 0x9de2da82770bf5) (w 0xc3a1e2c0191275 0x2a6c18743eb8e9a 0xd940df43ed92de 0x109653e85ea837f)))) (q (q (q (w 0xea21ebc3d70955 0x175c1b485a5009a 0x12ac05b8a2e8867 0x110e1b285d7088e) (w 0x2dc215807f11f9 0x111c25583e90222 0xb9203fc3650bae 0xc1426d444f8372)) (q (w 0x124e1fd830e88a7 0x133640580351391 0x133e216849902cd 0xd440183c505b9) (w 0x1fcc40484cd0c3e 0x17452342dd85f2 0x3bc3b583670f56 0x643fa80e30be6))) (q (q (w 0xd94586405d818a 0x1fd454887f91392 0xf1617c880b0032 0xc14097812b09c5) (w 0x111c55184af0606 0xff42eb8365013a 0x19443fc89c9013b 0xbe440580190fea)) (q (w 0xe8c18882fa8257 0x186455483af077a 0x256446588d50cc6 0x175c2af86f10dea) (w 0x1e2097c7f906ca 0x12bc1d487470806 0x13fc56f83af0786 0xd9432987ef025e))))) (q (q (q (q (w 0x180400c87f50bae 0x27243fc8801100a 0xf1409587f70ca2 0xb7417c87fb1016) (w 0x4be2eb878e8257 0x197446a88330fdd 0x279216ec6f51196 0x1fd409586750bae)) (q (w 0x3a4222412b8032 0x188430642fb8802 0x27456843a387ee 0xbe400c87f50fee) (w 0x25e4266409d9016 0x2024095844d05f2 0xf1422a809c878b 0x202c4e487fb0256))) (q (q (w 0x22dc4ee89c4813b 0x200c3a287ff0fe6 0x18d44de809d006a 0x1fd4095844d078a) (w 0xd617c87fb0032 0xd400c83990fe9 0x27ec1bf857e806b 0x4ae2b58a60813b)) (q (w 0x2a22149c2930581 0x13bc26a42f9818a 0xf1600c87f5006a 0x170a1abc3570e45) (w 0x133600c87f509de 0x10b426ac0c511e9 0x126426a81668a7b 0x197c3f784f70f56)))) (q (q (q (w 0x643fa84ef0ff2 0x256432f87ef0a7a 0x140c37e86f111e2 0x13bc26687f90fee) (w 0x126600c87f509e6 0x14f622689791379 0x643fa84f30932 0x1fec01a83c5099a)) (q (w 0x13dc3d583c515aa 0x1fec00c87f5006a 0x179c53e8506806b 0x126622a8506878b) (w 0x1bc4478895900fd 0xebc3fd85070dfa 0x13bc01a84b10886 0x19d203fc0190fea))) (q (q (w 0xd944e444cd89de 0x1fd4277880b0956 0x4c4064457f8032 0x130c3fc878b0afe) (w 0x12c43fd880b096a 0x105420440c9806a 0x2dc0578a748263 0x170e56c85068aff)) (q (w 0x28fa191c3090645 0x124424a865f05f2 0x13cc27b87f70f56 0xd452d87f90cea) (w 0x19d217cc0190fea 0x11344bc89bd09e6 0x1fec17c80c914b6 0x1fd409780190fea))))))) (q (q (q (q (q (q (w 0x2a72097c7f90032 0x8c3d583ab075e 0x15fc062896b01da 0x4442ed832714ea) (w 0xc7402e844a85f3 0xbe42928b01091a 0x12a4223835b11a2 0x113416f84a502be)) (q (w 0x1ffc3f989c507fa 0x296c01a84b10ff6 0x1fd409784ef0192 0x1334097405d8032) (w 0xbe600c87f50bb6 0x4bc00c84cd0fe9 0xeae53e85ec863b 0xf3a266c3c309be))) (q (q (w 0x8ec2e386fb0576 0x643fa86710c1e 0x128c3f043cf9006 0x1e418883a506ce) (w 0x293c1f484030d2e 0x141c26f83af0e8e 0x202432e82dd0fde 0x20141e786150c3e)) (q (w 0xc7440185250ba2 0xbe4400853d00fe 0x4bc277805d0fee 0x1fd43f980c914b6) (w 0xd425887fb0032 0x1761f7842c806b 0x1fec01a83f10191 0x643fa898d006b)))) (q (q (q (w 0x1fe0928a1a80f3 0x202c03c85d71391 0x25f2064c0190fea 0x10b43d580c50106) (w 0x293c1f4840307ba 0x197439487ef12b2 0x20141e7861511aa 0x176c2e888010a4a)) (q (w 0x11a440487f700f2 0x200c52d80cf08f6 0x132428a8443089a 0x13a40a380c915ce) (w 0x643fa8035117e 0x150a00cc7ff0fe6 0x18ac3214035862e 0x20e14a82a880f3))) (q (q (w 0x19d2064c1410951 0x107c31740cf8a96 0x137a097c643024b 0x190a0a3c3c3084a) (w 0x26453842dd8542 0x26608681830406 0xbe601480b30381 0x112218ec2230b41)) (q (w 0xcfc4b743cf88da 0xfbe1e9899887bb 0xfc620f84150c19 0x9a412e44258a46) (w 0x110e20a840484d3 0x982236c41d13e5 0x1292251c25f0e12 0x268205bc4ab016e))))) (q (q (q (q (w 0x17244ff4525819a 0x1054262447588ea 0xc5c3c481e0898b 0x167c1bf836c83c3) (w 0x26441c9453d8b4a 0x121c182848a8aff 0xd5e1ab8530890f 0x122e57e852313d9)) (q (w 0x17ea298c1a505c9 0x1bc428145c9846e 0x198e08c81688be7 0x193440a828f110d) (w 0x6643c346978ca6 0x192446686448d87 0x1b662d385ea8d8b 0xf7a35cc6b90491))) (q (q (w 0x1074254437b86f6 0x4c422446e1861e 0x1be605881c48263 0x12bc25584170d91) (w 0xab2380c33d0d93 0xcfc1984709816a 0x1c8e22584450e2b 0x184a395c3fd0c25)) (q (w 0x1d161fe860d053a 0x972370ca490dc1 0x7c4155474d8ba6 0x70c0e082608ed7) (w 0x1e2e2af887a8f13 0x16723c7c09f1105 0x5fa18ac5a5062a 0xc9c2ad40e781ce)))) (q (q (q (w 0xeb438083a88f97 0x1c0609c8180875b 0x7d43e6c1d30105 0x9943a447ef8556) (w 0x1fce4db88948fe3 0x8c21f3c38107cd 0x173418a42318b2e 0x1fe633787348feb)) (q (w 0x112c22280270e29 0x12ac1c385a28e2b 0x9c2ad47fb86be 0xc8437047fd804a) (w 0x1ffe4c2844b088a 0x190a400c48d0889 0x3ac37c48038c3e 0x3ac0728920900b))) (q (q (w 0x202e015855a9013 0x20ce2d383af0bd5 0x158c20384170955 0x22fe4048184917b) (w 0x20161558805054d 0xb82466c417080d 0x239e0e988e383a2 0xaa415380eb03ea)) (q (w 0xa5e4dd829691ef 0x16602c805b0d45 0x16e2cf837f0b49 0x1d0247ec3bb0a85) (w 0x1d3a48fc06d00e6 0x24ee48f87b300d2 0x17b24a1c3170729 0xedc1e2494b8776)))))) (q (q (q (q (q (w 0xedc2bf8506878b 0xd7c26384aa92e3 0x45c3c844c789ca 0x1e7a4bec80f0f66) (w 0x266640e87c3022e 0x26862e685b50b3d 0xe5a4dec3b70725 0xe5e428889b062e)) (q (w 0x224c00680070d8d 0x9ac1338006938b 0x9ac13387d09393 0x2796119822c93bb) (w 0x205c00680070f9d 0x70c0e0825a93db 0x27be0ee800d000e 0x27ba4f6c01113d9))) (q (q (w 0x3435f49ef8022 0x1ef400887bd000e 0x17f41c189c693e7 0x2cb419749fb8bf2) (w 0x282e291855a93fb 0x141a0d0c1a100f5 0x8642514a0f9322 0xf0c428421984c2)) (q (w 0x12dc3d242618772 0x58438a44a3896a 0x1e8c23087648e2b 0x21ec2308774942b) (w 0x289e50885fc943b 0x1e32514c5dd0ce9 0xe4a517c815096e 0x16c42fc4a31931e)))) (q (q (q (w 0x13d409980e69467 0x27d4016813081cf 0x12bc524836e93eb 0x9c09887149483) (w 0x4dc09d8981010e 0x4c62ea8558810f 0x612013c0270309 0x9a38ac6f9011a)) (q (w 0x2002013c4f501da 0x200618183090812 0x21f2523c5990a55 0x294625187950986) (w 0x294e2e685cf0a55 0x285e28b8a1709c1 0x27442d185cd0b95 0x296e027804d0ff6))) (q (q (w 0x1382479c5d911e5 0x12e252fc303060a 0xa412f44b994a2 0x298e3398a518046) (w 0x1be253ac23513e5 0x298e15582a714c6 0x190c32283490ac1 0x107c182867e94f3)) (q (w 0xf9233fca790c5e 0xf7a1f1c3e30606 0xedc28243e58612 0x29f62af85e894f7) (w 0xf3a540c6070995 0x173c2fc43cf89ce 0x14c0a04a838ace 0x19ac13d85fe950b))))) (q (q (q (q (w 0x1ec43d485af0c86 0x27ca544c5750f7a 0x27ca46dc7a911b6 0x27ca548c57505aa) (w 0x2a2654886d71512 0x1eb448a865d0f81 0x16f403c830e952b 0x1ef43d8827b0bf2)) (q (w 0x78203cca95068a 0x2843db81e186aa 0x113a54dc7c50f6a 0x24ec54d84731246) (w 0x1c64319830f07a6 0x1eac3d987c10f7e 0x173c2f785f1144a 0x174c2e885cd07aa))) (q (q (w 0x2a541a280790ce6 0x19843de87b113e6 0x2a4446d844d0592 0x1e654886d71512) (w 0xcc2199c4e70665 0xf562048add000a 0x27ca221c4650885 0x1834311844f83d6)) (q (w 0x2b4c4f945ef8a46 0x148c2ea86230be3 0x10ce277843291b7 0x236c30782890be1) (w 0x124a2f8c5230baa 0x87457e86bf06ba 0x1ef43d885f1046a 0x124e18f832b0baa)))) (q (q (q (w 0xda418783fb0d7d 0x1ec424985a500b6 0xcac29185d50f7a 0x15bc2aa4493863e) (w 0x16ec2f7c5ef13e6 0x188c187835d15fe 0x1ec4249860d0c42 0xc7c29185d50f7a)) (q (w 0x16ee32887b68927 0x10cc20245f18806 0x1f2437385f10d7e 0xd7457f83830b6e) (w 0xd7629187bd0612 0x1694484865f0f59 0xfec3db86bf06d2 0x1fac2ea87b107f2))) (q (q (w 0x2aac4f943fb8a46 0x2bfc2d2848b046a 0x1f22219c5230baa 0xa4435f45f18ca2) (w 0x1894219836911b7 0x1fac1fd860d0c52 0xc7c249835d061e 0x1ef43d883270656)) (q (w 0x13b43ff431f8a46 0xa441ce86be864f 0x14202435d80aa 0x100435f439d865e) (w 0xd7c1ce43fb865a 0x100c35f4401861e 0x100418183250c76 0xd7430987eb07f6)))))))) (q (q (q (q (q (q (q (w 0x1ef43d8859500aa 0xd7618f85230baa 0x384201836b0d7d 0x124e496824881c3) (w 0x1b9c14e85b9089d 0x2cb4070860d0c26 0x1ef41828321064a 0xd7402d859f063e)) (q (w 0xcba2cac5230baa 0x1405a80b1064e 0x7444d08580864f 0x1afc196846715ca) (w 0x18343148625064e 0x167c18f836b07f2 0x16c2ca830f0fd6 0x1ec43de85d506ba))) (q (q (w 0x2c042f843278a46 0x1edc1b68003065e 0x16c2ca830f064e 0x17543de87b106ba) (w 0x10ca193c31f0a46 0xfdc580860d0c52 0xaa2196c5230612 0x2b5c4f9435d8512)) (q (w 0x16dc373843f06ba 0xc197832d061e 0x8d418f87bd0f62 0x175419385a515fe) (w 0x1a9c373435d8a46 0x1ef43d883fb065a 0xcb61938aff0a46 0xc3c1ce85b70dcd)))) (q (q (q (w 0xa24233439d8a46 0x17542d28aff046a 0x10ce29187eb0612 0x179c1da83b106ad) (w 0x1ba44ac86870e52 0x42c3b3845b0856 0x1f0c30683e90836 0x10cc33085b10c4a)) (q (w 0xac1ce840b084a 0x2b94197855d0042 0x1ec41ae832d0f6a 0x18043dd87af0f7a) (w 0x1ecc18885230baa 0x2bfc2d387c7063e 0x1894233435d864e 0xc241fc860d0c52))) (q (q (w 0x114422c86c0873b 0x256458a842b0da2 0xeec2f38713131e 0x8141f480a30e82) (w 0x16dc3e185810dce 0xdc4588838b0706 0x1ff4010839d061e 0x1ed4572832f0aba)) (q (w 0x1eec3d787bd0f62 0xc7c3d983110b06 0x2bfc11a85a70f8e 0x148c2ea83270b4a) (w 0xcb2010c35d091e 0xd74010870300a2 0x148c2ea83270b4a 0x24ec13180a28043))))) (q (q (q (q (w 0x1f0a196c24b048a 0x247c1ca83bb0bfa 0x1f221aec0a30e82 0x183c31383838ca6) (w 0xd740fe89f30512 0x1eb419686b71256 0x88c11280490f56 0x8d43d9831113a2)) (q (w 0xc9c2d2820b15fe 0xc7c1a18341067a 0x17540108b2d03be 0x19ac256439d8a46) (w 0x183430986e7016a 0x189c22743b18806 0x17542d28aff046a 0xbe415443b58a46))) (q (q (w 0x1041da86e70172 0x2cb41ce86bf0762 0x841828321064a 0x1ef43d8832715fe) (w 0x27ca010c5230baa 0x2bfc2d2823515b6 0xc0c19f832501c2 0x188418f85230baa)) (q (w 0x29d2193c0210c46 0x2b9402d8aff0ade 0xfec193830f0802 0x148c2ea87bd0f62) (w 0x843118621063e 0x2bfc11a85ee864f 0xe7601085230baa 0x16c1ce835f0b75)))) (q (q (q (w 0x17543de87b1061e 0x148c01086230c42 0xd7c19288da86bf 0x1f2429183270c26) (w 0xd7e2918ae0864f 0x1004250830906d9 0x175410c8abd062a 0x27cc14785230c1a)) (q (w 0xb4572856f06be 0x2e435f83250ffa 0xc9c306860f07f6 0x148c2ea87bd0f62) (w 0x262a10cc021063e 0x2b4c4f985b90466 0x175430f860f0512 0x15b419743158a46))) (q (q (w 0x110c55e86410876 0xc3de87b10c1a 0x16941b5805b0016 0xc5410c821d0baa) (w 0xc9618f85230042 0x1884187833f0d05 0x27cc10e805b064a 0x1ef43d8828915a6)) (q (w 0x175401083150432 0x24b419643258a46 0x1eac0fe81ff06ba 0x88c02489f31382) (w 0x77c3d9820b046a 0xc3c19080e08093 0x1ef43d885a500b6 0x864001831f0baa)))))) (q (q (q (q (q (w 0x1fac3098021062a 0x122070c523064a 0x2bfc4e8831f0622 0x27cc2b7855500aa) (w 0xc5410c80e1043a 0x84192860f0c46 0x2b6a024c5d50a46 0x1242d9830f1376)) (q (w 0x27cc2b7855503fa 0x38402a821d15fe 0xc9430787eb0c46 0x1ec401083150432) (w 0x8629185d50f7a 0x1262d98569061d 0x1242c083030915 0x183c3f586230c4e))) (q (q (w 0x87457f89f30512 0x8043de87b100aa 0x233c29185d50ab6 0xbe41e440e18042) (w 0x148c2ea80210ab6 0x1afa10cc7b101c2 0xc5605c823583e6 0x38418a82190c1d)) (q (w 0x8429185d50ab6 0x156c14882348433 0x8d410c8612846b 0x8429185d501c2) (w 0x16e458289f281c3 0x84467855b0402 0x175429180e10b3e 0x24ec13286b28433)))) (q (q (q (w 0x27441b480a30e82 0x77c467855d046a 0x169c2d280210ab6 0x175429180e10b3e) (w 0x18c430781f10f56 0x16041828347069a 0x84467855b0402 0x8f411c81d70f86)) (q (w 0x167c10c805b0b96 0x8d62ea852301c2 0xfe411ec5f10f6d 0x15b418786210c1a) (w 0x233c3de87b1046a 0x1754070805b0042 0x1faa10cc2190a46 0x268402489f30512))) (q (q (w 0x8043de87b10432 0x167c01088cf0ab6 0x862ea852301c2 0x1eb2024c3650751) (w 0xb0c16a80e18706 0xe9433983a68433 0xc562e885fc846b 0x15f218fc1c1054d)) (q (w 0x1db2192c5d10bb6 0xb92193c82108b6 0x174c33a432d84e2 0x115422d8776865f) (w 0x1e0c22b888886bb 0x11843b9435d86ba 0x9ac172435f90b6 0x3943848a1a8707))))) (q (q (q (q (w 0xe9605c8294873b 0x1d321d3c29d0c12 0xec61a3857d0bea 0xf821dac6871295) (w 0x21a21e4c3050612 0x210a1afc35d06be 0xa9a1fdc77108ae 0x26044904401853a)) (q (w 0x11041a08ab28817 0x220c22b877c8837 0x1e0422b8886884b 0x10ee026825a8867) (w 0xaac15380b10529 0x110e2ec8674887f 0x1d043c383c3006d 0xde0c381b10356))) (q (q (w 0x113e16b82d313e5 0x97a228c223121d 0x2a343e0443b8876 0xee448382470726) (w 0x1eac3a087b31276 0x9ec13a89f288b3 0x190c20f829688cf 0x102a14bc64913f6)) (q (w 0x3bc48581370266 0x11041a086488267 0x1134324835e8917 0x14d424286408ad3) (w 0x16061838539061a 0x165625884a90971 0x1c4c27f86650bd5 0x13fa2d9c98f0de2)))) (q (q (q (w 0x1ac436a45ef8cca 0x194c0218359037a 0x1bf44b282470ca2 0x17ac2d585ad0bde) (w 0x1ac40e481bc8b57 0xd6436886d50d82 0x12ec27f8043097e 0x249412386510ca6)) (q (w 0x16ac38f871d12ca 0xe4c1ca82e90626 0x29aa0dec3b70b66 0x14a20e4c073076e) (w 0xbd4388431385ea 0x8e611c82ea8977 0x1312175c2f305f1 0x108c3fc42f9886a))) (q (q (w 0x131629a8560897f 0x202227fc4ed116d 0x13d4485452981de 0x16ae0d88a2a8ac3) (w 0x1702095c5cf0255 0x443e845ad87a6 0x1706277809e8b67 0x28ca06cc0d90341)) (q (w 0x176c3e541a18b9a 0x17d60c4895c8bdf 0x1142313c561117d 0x11bc24544518bb2) (w 0x122e4a68a5888df 0x11d2314c9ad0dcd 0x27a436444758b9a 0x19964db8a788c77))))))) (q (q (q (q (q (q (w 0x6fa335c52f0d95 0x13bc1d641bf8bae 0x1a0e0258a5a875b 0x242353c9e90dc1) (w 0xdb2047c08f0006 0x2462ce859f00aa 0x28e21b6c4e51561 0x7742d946b189de)) (q (w 0x4ce27a81328b67 0x6fa068c5d501a1 0x68c01b41bf89de 0xee40368394806f) (w 0xb0c31846b3862e 0x6343d246c98592 0x205c4f646cb9116 0x1fac318860e8dab))) (q (q (w 0xc00281408dc3 0x1ba64f282588dcf 0xe62384c0550459 0xee43b1471189ee) (w 0xee43c8472990ae 0x394143474d8e7e 0xc2c29b8090850f 0xa523ddc5330f57)) (q (w 0x140fa47cb816a 0x14dc2fc47d1852a 0xc5c45047f98a6a 0x7944d947fd90ae) (w 0xaaa3ffc5d303e2 0x7c433248098046 0xaa414e87ca916f 0x7740e047cb830a)))) (q (q (q (w 0xaaa46dc00d117f 0x1be41534907916e 0x97c21d82ab0046 0x1d02484c5dd133a) (w 0xedc1dd87b9036e 0xa1e14380109217 0x243e450855f1169 0x145248fc4b70ea5)) (q (w 0xc14184841707c2 0x257627489869247 0x167c2ce8055044d 0x262e1898552930f) (w 0x190a4d9c1fd087d 0x7bc0e049e58ace 0xeec42349ed900a 0xa741544a258eaa))) (q (q (w 0x190c3e34a338c86 0x172a51cc55d0abe 0x22c252cc59f00b6 0x1e2252dc89d0abe) (w 0x272400687898022 0x29d6133826b03ba 0x1c00680110ddd 0x27f42ad4895912a)) (q (w 0x2586072896093fb 0x15c253838900c5 0x14a427a898480c7 0x1c4a1c4c0091242) (w 0x4e402041f983f2 0x5941aa849e8273 0x127e1a6803c82cb 0x182253c4e50955))))) (q (q (q (q (w 0xb0c4f740618716 0x107c39a4529858a 0x15d453cc6490c86 0xa3c2d982c91513) (w 0x2a3616289b7050a 0x17fa4d8c50d1361 0x7ac2954a918a26 0xa3c1fa8a958dc2)) (q (w 0x2a8e2af894a9537 0xdac26385cb0b45 0xf061e0866a954b 0x19ae07b81fd07e9) (w 0x1c0068011038d 0xa142d94aa78a66 0x3400881c09553 0x10643174ab183ba))) (q (q (w 0x1d7c1dd8852956f 0x2afe0f285289577 0x7b2563c4230d89 0x7b617a82f105fe) (w 0x53405d80bd00b1 0xff43064059829e 0x53e1fe8a9e8177 0x9e413982c313e5)) (q (w 0x9e44f94a9f85ca 0x2b361b585629597 0xb3616082cd1551 0x1c862d087210b45) (w 0x2b3e13982791551 0xaa4568c0af0581 0xa41544ad3851a 0xaa256ac28f07ea)))) (q (q (q (w 0xa40f48ad99552 0x15f41a4864495bb 0x1ed44bd87b895bf 0x25ee3b3845b08c2) (w 0x112c4c2833f13ed 0x116c02e49f7888a 0x96012880880bb 0x20261a383450c91)) (q (w 0x11ac570c47f01e5 0xa3c142862e95cf 0x23cc2ec89d095d3 0x2bae132874093a3) (w 0x2352579c0e90551 0x7ac55448df91be 0x27f257ac2a90556 0x166c25649fd83d6))) (q (q (w 0x8ac30987b709c6 0x2c05986510606 0x10dc28580f3090a 0x8aa57dc1030f92) (w 0x293a557c2eb155e 0x3cc2958afd886a 0x19d4557800b044a 0x107c081812515f6)) (q (w 0xb2416386490c86 0x7ac10081e503d2 0x7f417282bd0552 0x2bee16282c313e6) (w 0x1f24112864f0f81 0x2abc32687c49607 0x27cc0f287c91606 0x185446f4aaf8552)))))) (q (q (q (q (q (w 0x1f0c308897b0abe 0x7342fc82eb01aa 0xbd428f8593146e 0x19343e286e11536) (w 0x1f2457d87c7155e 0x7f40f481df0592 0xaa40f587bf0402 0xaf416282c313e6)) (q (w 0x25ee2af853e91bf 0x2bc35f813f0b75 0x1f2415488df0582 0xb0c4f981e90592) (w 0x19222ddc2a7058a 0x237e2ba86bf825e 0x16ee2dd82c912c5 0x4be2b7812f15b5))) (q (q (w 0x1f02053c317014d 0x843e04aaf8bae 0x2bee326864f0f8a 0xb9428b82030151) (w 0x176c4c64b03836a 0x2c1e1508a7e931b 0x1de400680110ed1 0x1bfa3b4c779000e)) (q (w 0x2234008800d000e 0x2c260f282aa8ef3 0x2c2e00880070385 0x2112586caa70dc1) (w 0x1f4a587c4ed09e6 0x212c008800d000e 0x17f42de83de9097 0x197440745bd8bf2)))) (q (q (q (w 0x68458bc84f1623 0x212c2ba827b0592 0x140258cc2d905aa 0x140603683550afe) (w 0x201415580df0371 0x2c7608b87948aff 0xc7a58fc1691206 0x2c9e0068b23800e)) (q (w 0x16cc0ee8b2f8022 0x16cc0088b229663 0x77431a87f3001a 0x2cce16a82d91647) (w 0x18cc33980b71345 0x19b43158a610bfe 0xb2432186490cde 0x9ec2ba81a103aa))) (q (q (w 0x7844084b359666 0x206c40f88191026 0x220c359886283c3 0x92c108875b1132) (w 0x2c7c34e86b5124e 0x200c0c38b1903c2 0x68416c812b00f2 0x6449d8473089a)) (q (w 0x8240ef82c90ba6 0x19b45308649020a 0xb9416d81b90c86 0x1e6599857504f6) (w 0x1e4383867313b5 0x19241ef847305fe 0x29842ff880906f6 0x2cd40ea86430cda))))) (q (q (q (q (w 0x15d417281b91006 0x1e616d8b3304f6 0x1e42e8870f0bf1 0x1e6599857504f6) (w 0x12dc28041058e22 0x20544098749101e 0x1c8a0f0c81b0f1a 0x1406001805702e6)) (q (w 0x73407680270895 0x75431d84090a02 0x5bc0b887ca804f 0x121417f8385004e) (w 0xdec324822907be 0x17fc33985d31012 0x19b43158a610256 0x1e40d181050c86))) (q (q (w 0xb940d082d90592 0x15d44018b3504f6 0xf4c18740279666 0x19b431585ff1012) (w 0x2ccc2ba827b03aa 0x3b60908b1c80f3 0x1f3a082c6a91665 0x2400786c70cb2)) (q (w 0xb24013810500f2 0x2ccc2ba8803166a 0x19243368a90804f 0x15d417280270c86) (w 0x2752013cb3304f6 0x195440d40798b9a 0x1c3ee41058cb2 0x1cf2095c00d0022)))) (q (q (q (w 0x20421c2c199032e 0x10263b687ad019a 0x14060c781910ea9 0x18ae12388fb1205) (w 0x4aa31dc00d0029 0x444e2412b90fe 0x91c49683928d53 0x18ae034862a8e1f)) (q (w 0x13ec40783b903c1 0x6663c687490332 0x12a20f0c3cd0629 0x13b41fe8a4913ee) (w 0xd041a484fe862b 0xcf41a284fe8683 0x29ec03988d8867b 0xe2e1c585ca8e23))) (q (q (w 0x21b23e5c073135d 0x211c27789d58cbe 0x14e429a864093ef 0xbcc18086288c83) (w 0x17642694a9185ea 0x134e2ce85a30dca 0x1b9625d85990455 0x1262eb84ef0091)) (q (w 0x48458cc06902d1 0x13ac0d48180963b 0x28d651a830e9667 0xc3a596cb2d061d) (w 0x88c12e4b3587f2 0xa4454786128447 0x2cde2618792951f 0x284a59cc07302d1))))))))) (q (q (q (q (q (q (q (q (w 0x11fc3224a13824e 0x2cee08b879288ff 0x101630987eb0809 0x145a59ec56b0341) (w 0x21642db84e514ce 0x2cfe32e865f10c6 0x424083801f1395 0x217c59f429f853e)) (q (w 0x15cc51349cb9056 0x289e32e88628ae7 0xea646083e70751 0xb921f3c4b30bf5) (w 0x196443344b38346 0x2cfe2b788029183 0x7823ebc2d90fad 0x172c39041e184fe))) (q (q (w 0x1f5e16a87d69683 0x2d0e2d885cd0bf5 0x175429186251659 0x4c41898556965b) (w 0xb6430284d2968b 0x69c533863312a2 0x145c51185190cce 0x217c0da89cb122e)) (q (w 0x219c32e88631056 0x216427284c90cb2 0xa2456446678cbe 0x10ec52886f8922f) (w 0x1dae0f8876b054e 0x272e332829d0cfd 0x9f2528c43b14c5 0x9f64bc88030692)))) (q (q (q (w 0x1b5e36b862d15bd 0x17b2531c5b71659 0x1cc4814a039406 0x2436148890c9207) (w 0x5aa56fc1e5087d 0xa7c1524aef95de 0x17e214fc29903a6 0x9c45644297852e)) (q (w 0x194443a45f98ace 0x193443c4b2d8c9e 0x23be1dc88ee968f 0x294246cc8d90a0d) (w 0x21525a4c00903de 0x140c28284550772 0x17ec03080a29697 0x48a030c3cd00fa))) (q (q (w 0x92a000c0010d26 0x82c03ec16b11f6 0xb040ef80c50247 0x21b21e6c2a70552) (w 0x2d3609f86938ca2 0x222c15480df0fba 0x13bc3a94b4f9372 0x17f25a8c0691276)) (q (w 0x11342f94b538aea 0x12462488a3e8be7 0x2d1a042c08513c5 0x193445249e38ca2) (w 0x15d414b4b478c9e 0x1e1c278879496ab 0x2a0a5abc4a30986 0x1d82541c23b046e))))) (q (q (q (q (w 0x2d2e5a5850308aa 0x2d663d1874d0931 0x130c45a87290931 0x2d5224ccb4b16b2) (w 0xedc3ae4b4b84f6 0x2aa2130c2610e9e 0x2aa25aac2c50aea 0xa840064b59858a)) (q (w 0x21f432b88b296b7 0x2bd444e49e393c6 0x5ac4a182c5018a 0x1bf437888f1131e) (w 0x1ac261850516bb 0x214c3d0875f0772 0x278c27789b70c9a 0x2bd44504b5f851e))) (q (q (w 0x5ac4a182c5018a 0x1bf437888f1131e 0x272a5b0c06b136e 0x2c9449a857f03e6) (w 0x19145aa870703da 0x2d84283844d0c92 0x1ca445986551152 0x13bc5af876310ae)) (q (w 0x61c214828f13c6 0x26dc4dc81b10356 0x24d432686c6964b 0x1a7c1008b5b16bf) (w 0x40c06f86490c8a 0x2c9415482a7058a 0x27ba592c9b9136e 0x6416289b514ea)))) (q (q (q (w 0x2d724f7c06500d2 0x224c24c83b900d6 0x193427788530ebe 0x1ff25adc28f13c6) (w 0xe5416280c515ea 0x1bc4478898f02d6 0x126442b87290dfa 0x1d8c4f789e309de)) (q (w 0xa3c1428b5b112e 0x28dc54d8aa696b7 0xa9c54884050382 0x140c0888a8696bb) (w 0x1f6c43a8455146e 0x278c327865110f6 0x2d6c15480c50972 0xb0c10f88be950f))) (q (q (w 0x44400c82c1136a 0x5ac0b380651276 0xa9c24c86fd11e2 0x22fe15480c5058a) (w 0x1154521c1191485 0x2a1c3d288b510fa 0x37c45f84ef0972 0x2c945ad82a9018a)) (q (w 0x68c0d881ab030e 0x2a1e0d185bb1372 0x25fa592c6971115 0x27bc160897f879a) (w 0x37c161887f169e 0x1ee459289b90552 0x6c40d18a870eaa 0x15bc2ac49ef830e)))))) (q (q (q (q (q (w 0x67427884dc950f 0x108e2118ae8833b 0x2d541558af50989 0x190c4db81030902) (w 0x2d6c4b144818c8a 0x6740c384230902 0x27bc0d582c50362 0x2d3e25f86448903)) (q (w 0x37c2dd88bf0d3e 0x120415482a70206 0x137427789b9058a 0x6740c381ab0362) (w 0xfcc4bf448193de 0xb0c162812b1372 0x211c0358b250582 0x13743aa84ef093a))) (q (q (w 0x12043dc81ab0362 0x6760c389ef033a 0x1212240c6b310e5 0x190c20e849d8692) (w 0x25c445148bf8c8a 0x86c4d0497f909e 0x334039816a8437 0x7740068b0a9343)) (q (w 0x44006814293df 0x30e061810a8287 0x2c2e45685b1114d 0x214a521c4b71485) (w 0x1aa25aac84f0caa 0x27bc2cf46a99126 0x2cd25b0c673154e 0x15ac295860d05e6)))) (q (q (q (w 0xdac2d04b638aee 0x26ec0614b658ce6 0x253a061c5bd060a 0x16f6185830d09b6) (w 0x22721e6c0730799 0x10bc21683170c06 0x30a301c4550c6e 0xeac53d40c38ce6)) (q (w 0x12d443b43ab876e 0x12d43a94b67915e 0x109c0564b698ec6 0x1a8635086fc884f) (w 0x2dae3cf811910ed 0xb02578c6df15e1 0x8f20a1c9ef0286 0x1aca11ec4f709de))) (q (q (w 0x15742664b6d931e 0x2dbe4bc8803089a 0x10fa5b8c65310f9 0xe443244b7383d6) (w 0xaa415386eb0206 0x2d0c57b837a96eb 0x2dde33985b10b42 0x154e17a82ef0aa5)) (q (w 0x13f622684fd1405 0x133a248c4950921 0x1bf437888f112b2 0x12542488502892b) (w 0x2b540e384048923 0x2aa45644495851e 0x41c21080ac899f 0xb2c0064421821a))))) (q (q (q (q (w 0x50e2d981428597 0x18ee00380110c75 0x1bac155801f0841 0xdec2fd401f81be) (w 0x138c256442195ee 0xbcc18082f105fe 0x2de632687a09407 0x2dee3b1864d0ebd)) (q (w 0x19244bc8201087d 0x2c9e2d98b2696fb 0xaaa18fc1c5063d 0x197c5b84b7f83fe) (w 0x2e06467884c96e3 0x2bc637e8af10a09 0x23725c1c2891585 0xfba173c2e705d2))) (q (q (w 0x19cc13b42e98ce6 0x19cc29189fc84ef 0x169430584ac87df 0xaac15386f906d6) (w 0x2ba432248dd8ce6 0x13bc27b87b693fb 0x1ecc2788844970b 0x19543e24b85970a)) (q (w 0x14f6339853c970f 0x227a2c4c5890725 0x25640534b898d66 0x196c45440a7931e) (w 0x21da596cb2d10fa 0x14f25c5c8af0ca2 0x13dc4f7800d154e 0x44369453d89e2)))) (q (q (q (w 0x1b3a369c00d000e 0x2e3600680070022 0x2564053840d0855 0x157c00b85ed0e26) (w 0x5e18b8455076e 0x19cc2cf8233130d 0x3c17887f4814f 0x2dfc086442b85ea)) (q (w 0x1fd631186428e27 0x1de25bfc6070c85 0x2e4636a8b8f8cba 0x2e4e3d989430f7d) (w 0x41440f865d1149 0x219c32a8862820b 0x190c23c8734972b 0x19544544b978c92))) (q (q (w 0x2e6e08b81689733 0x4641e34b9d831a 0x10125d0c355173f 0x2e425d1c5b30022) (w 0x2c743ad4ba585b2 0x2e7258ec81b0f82 0x213c3e0879d00e6 0x63458f4b9d9036)) (q (w 0x2e9e3db879500e6 0xb6416a827b1721 0x2e9c4224ba985ca 0x1acc3ad4ba79026) (w 0x1acc3a44bab9132 0x2eac32e8bad9032 0xb6416a8aa69757 0x12dc4978662975f))))))) (q (q (q (q (q (q (w 0xb6416a8b90925f 0x208432e88a69763 0x11545dac9791767 0x19743d64bb7889a) (w 0x64c39f4bb98f82 0x16241234bbb831a 0x1bf43788965131e 0x2ef65c987b48b13)) (q (w 0x1bc4478898f02d2 0x2bac3e14bbf8dfa 0x23c4124816915d7 0x16cc2024bc192ca) (w 0x13c427a8ba29787 0xa64150860e9747 0x2f1e32988b4978b 0x194c40d4bc99042))) (q (q (w 0x2f363318ba69797 0x2f3e32e864f1045 0x255a365c6cb0f91 0xc1c185853507be) (w 0x2e8e5538ba292af 0x218a586c5b31619 0x1f225e8c86b0c9e 0x2cb25e9c7c10c9e)) (q (w 0xaaa5eacbd109da 0x45c2874bd781b6 0x1d6c431879d08aa 0x206c42788a70f82) (w 0x16245db84de97b3 0x203c40e87491022 0x2f645dc865d1776 0x38c06d88031276)))) (q (q (q (w 0x7f413082ab087e 0x2ea45d88a2b040a 0xb6c17282d504c6 0x2f64276887497b7) (w 0x1d6c3ce83b9125e 0x2b0a5eec84f0f82 0x822594c0e31652 0x7ac56b856b0202)) (q (w 0x8040ff80c297bf 0x38c56182ab0522 0x2edc5078baa8187 0x203c3a488110772) (w 0x2f7c082865d0186 0x1fe416c82d51662 0x24ec0138bdd0ce6 0x2f6c0c381b10346))) (q (q (w 0x2f6c17182db0032 0x13f453d40c38032 0x231428786870de2 0x2f7413281170d3a) (w 0x1f043ad879d173a 0x24ec40d884f1146 0x2edc2c4850689fb 0x20743a4881104ca)) (q (w 0x13f4082865d101e 0x24ec0618261030e 0x645ed81a30362 0x13b44d140c385b6) (w 0x75c14040c38186 0x6c40d944fd83a6 0x206c32988a8976f 0x30e0618bdb979e))))) (q (q (q (q (w 0x1d024abc67312ad 0x1eb2361cbbb0d86 0xaaa5eec80f00e6 0x36c1728a7103fa) (w 0x1fc440e4bdf8346 0xaac0718bd08fe3 0x27ec1618b310402 0x19cc17282c5033a)) (q (w 0x2cc25e8cbb712ae 0x2f4413a827b0586 0x30c5db82c912ae 0x2f4616480c292af) (w 0xaec5678a9905d9 0x2f7c172801f0552 0xb1c4dc81a301b6 0x1fb43278778803f))) (q (q (w 0x6c451582c3058a 0x210c26187109533 0x38c432886b0f26 0x9943a74be1818a) (w 0x6745ea4be390a2 0x2f825eac67305ca 0xaac1538b9716b6 0xa0410281fd07ea)) (q (w 0x1b0c33982c50b76 0x7c5ea82c71532 0x64061895717a2 0x38c5f087b4803f) (w 0xa0632e88148187 0x2a6600f89579106 0x2e5e164864f1115 0x4aa5e8cb25054d)))) (q (q (q (w 0x2f5615581fd058a 0x7c4418b971531 0x2a6629b80a6803f 0x1f125cbc53d154e) (w 0x2dc44994be18cb2 0x296429b89ee97cb 0x2f9e3398aa7014e 0x29ba5f4c3b7125d)) (q (w 0x18142564beb831a 0x89c4ec832300a2 0x166c119896f07be 0x19cc5bb8b4315ee) (w 0x29c29980270856 0x10844df40518b62 0x252a113c6730b6a 0x2f343c6432384ca))) (q (q (w 0x1eda210cb1f07bf 0xf1a2cdc7ad0cbe 0x1fb22dac11706a2 0x22ca302c6d50ca6) (w 0x207a5bbc6590ca6 0x2f365bb88230c9a 0x169436785b50029 0x1c008800d0da6)) (q (w 0x2a9c4c3853713de 0x19cc36a884b13e6 0x1f2408b83c68b6b 0x215c45787630f4a) (w 0x11cc41546cf8ca6 0x1ea63398b4b0f52 0x1eaa415c6510ea5 0x13c4161853d154e)))))) (q (q (q (q (q (w 0x1eac0a14bed8ce6 0x12623d5caa70ce6 0x64c3ab4bef91ae 0x2fb61628bec97e3) (w 0x1d8a5f9c65110e5 0x130c53d482b9056 0x8dc14c8b9697eb 0x68c06d82e50552)) (q (w 0x16c45d780a6972f 0x1fe41138b3097ef 0x2a642d942278ce6 0xa641138237154e) (w 0x1a240b582189533 0x1694105824b0d6e 0x2bec3e44bf98ce6 0x1bc424c881097f7))) (q (q (w 0x2fec0b588c516ee 0x2fe649d8bf90a46 0x222a5f7cbef02d5 0x2ffe40a8bfd8ca6) (w 0x61c0d58b7517f2 0x2fdc00c82e5044e 0xdac0ef80c51592 0x35415386eb0382)) (q (w 0x2b0c27c842b0552 0x7c5cb8bb71532 0x113c5f88b26844f 0x2fea593c6c305a6) (w 0x24ec5938b75935e 0x2c9e33989bf176e 0x1f2c169818b0f2d 0x211c3dc812b0eaa)))) (q (q (q (w 0x26fc1138263164e 0x3540ef81c106d6 0x2b2437584f9018a 0x2a6456182a9054e) (w 0x19cc2158bb717ee 0x89e00f8b970032 0x2ebc05385371661 0x194c3c64a9985aa)) (q (w 0x1b2c57d818d164f 0x2fc632988568d97 0x2dd45ee8bfb0f96 0x31413180190d96) (w 0x92447d816c8d97 0x1ee43cb8073022e 0x3143658847102a 0xa640ef82a91592))) (q (q (w 0x2a645f382d31336 0x64113801f172e 0x2a620b6c23704c6 0x2fbc57546cb85b2) (w 0x40c0618b750c8a 0x77c1548ac9018a 0x61c4cd82a10532 0x2e5c0d8893b0356)) (q (w 0x264401b48fb8032 0x1ecc3e487c30726 0x70201bc1b104c2 0xaa415386eb01aa) (w 0xaac2bf86f89323 0x1d2408b873e8aff 0x2dd64cc82651533 0x1b7c1c986cf101d))))) (q (q (q (q (w 0xe4a5f7c93b1782 0x2fbc4be8b750926 0xdc4c8857f03be 0x26fc5b2835105e2) (w 0x23ec5f3823b0466 0x61c113867304c2 0xb940d8893b0356 0x13e4365801902da)) (q (w 0x1b2c5ff801f172e 0x28c44be4037803e 0x9842828bef0de2 0x6c449d81ab030e) (w 0x1d544d583c68927 0x124c42387b9110a 0x26fc16c83510972 0xaac14c81df0b6a))) (q (q (w 0xdc27680e31586 0xb940c381ab0362 0x64339822702da 0x204201bc01f172e) (w 0x5a424c816d9676 0x2b22113c689124a 0x2c4c572859f0572 0x1eac18385350a6e)) (q (w 0xb145988aa703ba 0xb1c5f686730586 0x2f7a01bc01f006e 0x124e2d584b304f6) (w 0x12ce39f892f0ea5 0x14d63cf892f10ed 0x2e9c58f8a2f0a09 0x92435b8689124a)))) (q (q (q (w 0x166c259853504ca 0x2052259c93b04c2 0x684259853593aa 0xb940c381ab05c2) (w 0xaac0ef81fd0402 0x74c00f84f901c6 0xdc24985ab03a2 0x194c3b1457f8032)) (q (w 0x258c2cfc1930e92 0xbd40aa88dc8b6b 0x12c42268a59021e 0x91c28285070416) (w 0x1a7446286b50de2 0x9844b185b502d6 0xa9c21f80c517fe 0x9ec10181fd0556))) (q (q (w 0x6ac16d82e504c6 0xfcc0e881d30ce6 0x18422dac5ab1276 0x132c33685b7166a) (w 0x19cc2d285a105ea 0xbc41b581cc8f57 0x24ac0b58bbc91bb 0x82c12586b70d12)) (q (w 0xcd41a788dd0f56 0x4040ef820103d6 0xa9c06280d50206 0x13b41f981d50552) (w 0x115426647ab830e 0x1f0c3a087b50f8e 0x2a8444748fb95d6 0xd6436886c10a5e)))))))) (q (q (q (q (q (q (q (w 0x14be173839306e6 0x98449d8b7517c6 0x21444cc852e911f 0x141c209888f0bda) (w 0x1a1c49386f10a0a 0x23ec0b5869d118a 0xbf419b86f9007e 0x2df4104855d0af6)) (q (w 0x314081810107de 0x74c2c182ab087e 0x9840c3893b07e6 0x9244968b928203) (w 0xcde49d8aeb0f6a 0x223c368852d0d81 0xe541b9833b06b2 0x98449d82e70726))) (q (q (w 0x1414283841316ea 0x92c5f183930086 0x1a7436f871f0d6a 0x2dd40b48bc1177e) (w 0x98419b893b0b06 0x5b44a1879a8087 0x1a24495816912fa 0xcdc02182490d6e)) (q (w 0x1eac08081df03d6 0x13b4247893b04c2 0x61c0e981d105c2 0xfbc443404387c6) (w 0x150c18b88810cb2 0x216c3cb8a25022e 0x20543dc88850eaa 0x1440c38043108e)))) (q (q (q (w 0x13b42d583f305ca 0x642bf85b505c2 0x74c0e8801f0926 0x5c3e34043806e) (w 0x1ebc3e187b50f7e 0x226a028c7b30f4e 0x21443ae88650d66 0x82c2d085a70bd6)) (q (w 0x1a1c35a8927048e 0x984028816b0d3a 0x24ec2c186730d86 0x45c0c580348203) (w 0x216c3cb8881144a 0x20543dc88850eaa 0x200c46e8101108e 0x31406a860107de))) (q (q (w 0x8140fe82ab087e 0xb84021826304f6 0x15fc24784ed0b6a 0xfcc0e881d3003e) (w 0x6401b84930b56 0xdec1828b28806b 0x16c2fe82f111a2 0xb2415c8a590b4a)) (q (w 0x7f410081ff0996 0x2b0c1558ad7051e 0x7540e8867301c6 0x219a021c2c70b56) (w 0x4fc51b805b8c9a 0xb940ce886b1242 0x26e41f9867304f6 0x356164804309f2))))) (q (q (q (q (w 0x8945b2838b00ad 0x3540f681cd027e 0x23740e886730592 0xfcc4dc804309f2) (w 0x16ac249808f006a 0x21d200fc01f006e 0xb140a14035963a 0x194443840378586)) (q (w 0x278c3f68b0d0087 0xf0c034892e81ab 0x1ed442c88650203 0x6740a1c7510f26) (w 0x7b633981870362 0xb82173c26516dd 0x19cc17281ab033a 0xcde164859a833b))) (q (q (w 0x2cc219dc4f709de 0x16f41b9c2d905aa 0xe2e00f84ef05b6 0x24ba0a1c1430fed) (w 0x1e345a18069075e 0xf0e32f89a30e92 0x268c37883b31685 0x2d4422a8b1f118a)) (q (w 0xcec1e1881310f6 0x13dc27782db0d86 0x20421d9c2c9004e 0xecc1e1c8590cbe) (w 0x13cc13d80190592 0xe2c2d5801f09de 0x1d24173881c8767 0xb9e32b865f103e)))) (q (q (q (w 0x104e26f88d7163d 0x204c43b875316a2 0x74c5be844d05ce 0x40c15542e78d86) (w 0xb6c16482e68927 0x40440e42e78b56 0x40632f87490f1a 0x1d4c5a884550825)) (q (w 0x404409887710f6 0xb2427b86c309de 0x16ac277833b05ce 0xecc1c584f705b6) (w 0xecc0a18019003e 0x13cc1c585ab0d86 0xb6c00f84f709de 0x50e32f88148203))) (q (q (w 0x404277886d0592 0x10c5984101803e 0xb5c173c7ed0087 0x13bc5f2433b85a6) (w 0xcec4db80370717 0x3521d9c4ef09ee 0xde01b81db03b2 0x35642c865110d5)) (q (w 0xcec1d9803717c9 0x7c277810109ee 0x21ac3298810806f 0xcee1638be483b3) (w 0xfd417043b389de 0x192432181250827 0x7440e9820503fa 0xb843d481ec8a5b)))))) (q (q (q (q (q (w 0x74c29682e5033a 0x2f920f6c1d503a2 0x6740fe82a716b6 0x1b0c0e881d30ce6) (w 0x13dc0f6823d0b56 0xecc06a84f309de 0x40427784f3006e 0x19444454037803e)) (q (w 0xdc27780d590da 0x7e00f81010032 0xde32b865f103d 0x4063ba865f0ed9) (w 0xdc409865910f1 0x1db44818766806f 0x12420cec7710eea 0x2f0a0f6c0cd08ae))) (q (q (w 0x1f6a11ec011154e 0xece008800d000e 0x2064248c65f10e5 0x15bc401843e8a5b) (w 0x290c3d1452f83d6 0x2b5c1b9457b90f6 0x21dc2af852c8aff 0xd5c2ae8915119e)) (q (w 0x1964281840d0982 0xce41d780371346 0x279c46586f10622 0x1a6c4628733153a) (w 0x1e544098beb022e 0x15ec0f6882d10de 0x40219cc6610202 0xd7c1e18339019a)))) (q (q (q (w 0x17a219cc2c909f6 0x14fc15b840d8482 0x1574141851f0b4e 0x246c45f860d0ce2) (w 0x27c4343861f1006 0x1a7401b83e90d76 0x2fac4f386990d36 0x1e544098877022e)) (q (w 0x8fc00f810103da 0x130627984ef09f6 0x1024066865f0ee9 0x8fc00f852d0982) (w 0xf0c27984ef09f6 0xdcc5be852f089a 0x9c2de82c905aa 0x13bc27982db0672))) (q (q (w 0xce627d823f003e 0x13bc19c85bb0b35 0x6440c687648673 0x1d9c0cb87868983) (w 0xb6c19c85a58982 0xce627d823f003e 0x29a22d5c8911719 0x1a264d085b5876e)) (q (w 0x19743b646b79622 0x1b4632e881c8d83 0x7c1af86c10d6e 0x2e0235bc4fb047e) (w 0x12f41ab855d0abe 0x232c37888531476 0xefc1de86590622 0x2a74399869b118a))))) (q (q (q (q (w 0x21544be884f17d6 0x203c42488250f22 0x226a1abc0cd0d12 0xc5c45589051416) (w 0x266439986590622 0xd5c42888a3103a 0x45c53543bd8ce6 0x1dc43b68073076e)) (q (w 0xef21dfc7650efe 0x7c1af83bf0d6e 0x7221dec4fb047e 0xef4421886502da) (w 0x13ec11f801f06be 0x20642b585fc8393 0x10bc2838317075e 0x231432e89530de2))) (q (q (w 0x33458889a10d36 0x7c1af86730d82 0xef613d84fb047e 0x19b41008b63087d) (w 0x19cc2fd85fd1686 0x9ec0ea82d50592 0x132c31289d8897b 0x10ac053896f061e)) (q (w 0x10ae0ea8b3d0b62 0x210c312c16d1671 0x23c42158b9d077a 0xebc1ec85070dfa) (w 0xb940dc82e9097a 0x13e433081c904f6 0x13ec11f801f06be 0x1b2c5c841c98592)))) (q (q (q (w 0xb2416c82d50392 0x230440841c9847e 0x14fc2d3840c877b 0x157428f82b70e32) (w 0x187c30682830962 0x214c48d85031006 0x1aec4f886870de2 0x1a74462865907d2)) (q (w 0x29bc4f386990d36 0x21443c8897d109a 0x7c1df80cd101e 0x226a206c4fb047e) (w 0x1a2434cc525062e 0xefc20686b780e6 0x103627d823f003e 0xedc35dcbbf0a0d))) (q (q (w 0x21940b686cb80e6 0x14bc226840d1086 0xb2416a837316fa 0x7c0e48581004e) (w 0xd5a0e4c4fb047e 0x2152206c8511622 0x2fa22c0c77108c2 0x197c587479b80e6)) (q (w 0x18323d3c2c9101e 0xaac21f852b087a 0x2d0c33682010ad6 0x23e413d85fb0bfa) (w 0x140c28383af076e 0x1cc21088c50de2 0xb5416486730f4e 0x72427685bd06e6))))))) (q (q (q (q (w 0x11843be442189f6 0x9ec2fd8b431616 0x24bc1d783b71192 0x160450e80730cb6) (w 0x19cc1b98421142a 0x13b42de823f003e 0xda210c4fb0392 0x10dc15582011006)) (q (w 0xb2416a837316fa 0x72427685bd0842 0x2e1c3e041c989f6 0x10f65f087ac8843) (w 0x157c121c2430a81 0x1efc5c98051062e 0x263c46187c50042 0x1bc45dc865d0cb2))) (q (q (w 0x1ecc3e183b70a0e 0x1463da87c70f5a 0x12f41ec842b1771 0x119c17281b905d2) (w 0x16ec27c848f00a2 0x11843de837305aa 0x7c0e487670f8e 0x166a174c4fb047e)) (q (w 0x7242dd82e909da 0x10dc49884f885d3 0x15e455082ab0b4e 0x1f14401855d0402) (w 0x141c37b86590d0e 0x2df43e1844d076e 0xdcc3d682e9004e 0x1ecc3d885bb05aa)))) (w 0x169427d81c90f7a 0x72627d823f003e 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1825580289944514897476308764278790),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(11,1349350272047914278927141900867209149658038306),(12,1425454),(15,123160269013145),(16,1094503917570736158),(18,1171591),(19,16980582641),(26,5801348568476083368658189708288032),(27,16242131130),(32,9003105606939157643476),(33,981883686357368957),(34,67103500276667713489895563),(36,1058466322915647630),(40,2765619111251068894661656512825666083146170398),(44,3166841946425577551089311086220187494791651334),(45,133055269281878),(46,103367622207080622914215958),(48,40047821099066635115381167250486657159),(49,302207133701984164160302314837997052346507),(51,12322888955985366491143),(60,1139543212648317098),(61,8191075032088662122631),(62,14206428078128464511811598),(63,999887088878067859),(64,76168193357941247314985006),(65,1089973376485867666),(66,932341341543014539),(67,4908892834447809554164738505719951),(71,927837191354318991),(72,71939794188743398680805580),(74,9187573055923462799573),(76,4868328015542368800895770899456150),(78,41875712501565594266667604023073923272),(79,15772401871),(80,73148203431966121018425546),(82,1013431976244936864),(83,8707921672963121168558),(84,995414275643351176),(85,72543850995425226544849040),(86,116560246309013),(91,999920078253801619),(93,1099011914909573335),(97,343044506874747133205679354757001410633760),(100,4503239691824393495605553306681482),(103,128108608602279),(104,601710194387062244390360170690),(105,136905573966035),(106,138553499271264),(107,8929282601297611768013),(108,999886538719502471),(110,596756016009306079611418329248),(112,138550948642846),(115,968376734960574611),(118,981870484633411611),(123,1094501165839007912),(125,47525417885100442990887960881211252750),(128,119859250921496),(130,16242262202),(143,8043744272225300602907),(145,51683312953622706023219214),(146,1135041812513890484),(148,707150362641645626),(149,1008905284121591904),(151,9298280542513239851177),(152,1058473471284658342),(153,7932942212246130442326),(156,604188189753699371069014761611),(161,123157785346139),(162,4422065477593258662771390460035211),(163,34156139337730741036646417),(167,8966117539351138852999),(175,990912328639307915),(176,1040453574143393927),(178,2170443156859309796560849382588430),(182,7896044218846057586715),(190,9187577552375861838018),(204,38884340952089902338810253204984905775),(206,5801308950768048777649899499159576),(208,1139543212648366256),(211,76473561164708137047490754),(217,16174547089),(221,1324114368224616454),(222,20771479608897131179524977966769889294),(223,623994928667413969166757707983),(224,873790146729820294),(225,873792345753075846),(226,873796743799586950),(227,124804368777350),(228,76472786266310564886880303),(229,14647165183078376472610),(230,873791246241448070),(231,873793445264703622),(236,138552827920470),(238,107214464712872),(240,132506722099345),(241,968389382498336903),(246,3579078225696647274521),(250,1035923583082487942),(252,1661876646850379798),(253,29319845686869884500394006),(265,12470512453668838203410),(268,12147998750),(269,1085496717980688557),(273,8781708621766947094667),(275,4783852890921083784905673160797584533101993998),(276,1053944579064430763),(277,1053937981860438154),(278,1053944578930204810),(280,591806371546135859858295660754),(282,936862535504150670),(284,130307833077937),(286,73450656238788712510881960),(289,108202698242185890537791503),(304,1080977169931051089),(308,8892402596458196713614),(315,8892389112049942503569),(318,9335174031211019157681),(320,123157785436256),(323,1026915284316053651),(325,1040453574210543751),(329,1094477525197996179),(330,1089973376486105234),(331,5111783787106347393132571506639020),(335,815239503753166992),(357,9335079424827954888843),(358,8412557564211637756058),(360,9298244509318174679241),(366,16712007861),(367,626472924476817990714052501698),(371,1135026964945797288),(373,116009685147786),(374,125903880405126),(380,119861331779735),(381,1094496769738989715),(393,16242262243),(394,8966144560948835467414),(398,8781713157803979694219),(399,106662426919046),(401,13577312602188029485073),(402,1076488417939357864),(403,9150422813659485626426),(406,16174669984),(407,16175055023),(408,1035941177416278150),(409,616563661100750440629039333570),(410,1035945575865442438),(411,139102851940382),(412,9335056917823994208303),(413,16913219741),(414,1094495120404390089),(416,1094502817254269129),(427,1520389741031372817683301658100825681863934705696833265689),(428,12175328519691929477130),(430,1117015863091470423),(431,1117015867252736089),(438,1058469622188753101),(439,1053955576194228362),(443,579423041886100374585972310154),(444,4103505916690493054526937070523963172245274690),(445,8265082710607321956496),(449,11745435808),(450,684626314707345437),(452,878289348310679638),(453,138553432072378),(456,9187564044322335940742),(459,827016490278240978391219650574),(460,16175055055),(461,72241509049238551336198351),(462,999890387480076435),(465,1121529913046393045),(466,1089987120784113843),(467,134704335896755),(468,4868367632043137990955483775762574),(469,34155991763780352463994912),(470,589328375552165305186285469838),(472,70428415436174596618125454),(473,8412697181297912905818),(474,15680241426590918377489),(478,133055269781590),(479,326705303637906856022794843715073139269656),(480,20771479616320842147974504603294384145),(481,119861130248278),(482,34156139369260888915304480),(483,34155069322960886986653713),(484,1080981022584717456),(486,56523849801471930996621343),(487,1013428126947156118),(488,11946827945),(490,40213812376413816909377341111314006216),(491,564567761377705758646892470426),(493,132506923573467),(494,76472970801338835592077506),(495,3189303323845227978463814813693004512841949198),(497,1080987069898670224),(498,8265100726655300206736),(499,871582634219252620298099064864),(501,5132066196407620016681475903127746),(502,626472924218563573681246240962),(503,601709892007997355497274810502),(504,133605831155925),(505,11342651527),(506,16308986022),(509,7896134288640320413774),(512,16443154598),(514,8966135553199758000274),(515,1089988771796639890),(516,7896044219949998620695),(517,8191029988944757440598),(518,1520415184679064733865285894759848518409733480508679249945),(519,76171182144862937690120394),(521,9298253486826655629468),(525,576949579732942313738684973250),(528,133056611729438),(529,1135041811104358579),(530,8634085116382599127127),(531,134702188167317),(537,8929233021562488823895),(541,1071953480082833547),(542,133053390503966),(543,133053390684326),(545,15772401839),(547,1058466873409683663),(551,92369581219870),(552,1062978716488294539),(553,8265136760399987286172),(556,3724635548803174591655555377533704620600590366),(561,4665511348960878666577369881968834),(562,9187505488733838868674),(566,68917073748282960992862402),(567,1121518367436062921),(570,616566986015765833424005963970),(575,136905574064281),(576,6774894325927765439244225722310673),(579,1117015867454570648),(581,70730351792736862400528588),(584,126458467762235),(585,119308153004185),(586,8966099522201903579274),(588,7140032177226189398194071995605024),(590,8597191663976556691608),(591,1049431082355728518),(593,1134992874514653275),(595,1013430877135913114),(601,2676394353050077459926312097171100559504359456),(604,1135030266030686301),(605,16040878255),(607,16443654365),(608,702645111263338527),(610,1080992019110232231),(611,1058469622188712090),(613,16242229475),(614,34155991763778151360233489),(615,8486529197437449765032),(616,623997044324487282064988283088),(617,5132034008455146133830219586699419),(618,16308985879),(622,1135030266232520860),(623,12987016787981636993041),(638,1080963428250927248),(639,1094495120471548102),(640,1008885483583037465),(647,3579064710499651502097),(654,1728659),(656,76472970819351584162988192),(658,26599578080260235488075790),(659,9335169527061367455956),(660,8781677102616936833192),(661,15705358563),(662,126458468450406),(663,9335174024610325102761),(664,11812462737),(666,123159933567072),(670,71032804622058760063746207),(673,24181431293125797785845777),(681,130857454854339),(688,118208171557006),(689,8191340772507713495179),(692,1044958273214808153),(696,136905372786904),(697,5050916750347700484649892280025264),(701,5030577370715277311384546957320214),(702,1080992019110232232),(703,139103724929174),(704,9150512885652569923662),(706,1085498367919128657),(708,106691651544554202632413198),(710,9187505488733100589209),(714,76170591776981236353024093),(717,119859250970654),(719,9297996761851651956767),(722,711654513232846881),(725,1080962878159519856),(726,1085495067303846033),(727,1026942225639678146),(729,1026919683100868776),(730,10588940058399395668000),(733,12550651934),(734,1139536614840287388),(736,15772377295),(737,36574286156395326617550880),(738,1135039063399415980),(739,1080994218401956012),(740,1085498367919390893),(741,1135039063399170220),(759,1040455773166624934),(760,138549069045790),(761,1855602349998571552),(762,10551947485558790660121),(764,9187564044322604458152),(769,62480652985207991611096309552948830230),(770,1135009372759752872),(782,72241730450702581410390176),(786,5801299041201998267590826514448415),(787,8191070525739718754390),(788,9298276039463033012434),(789,225322920576877649162462814225),(791,1135041812513849524),(792,1135043461982617780),(793,1026940026280878283),(797,8412526040113757683728),(800,16711983320),(803,122060220809351),(805,16711950489),(817,10551947455322220896270),(818,1121530463741853863),(819,9335065928871204012091),(821,1094501165839032494),(827,14351864145614343323654),(828,9335079445721024839833),(829,14499438098204019736582),(830,3547409),(831,623997044361407791260415459495),(832,15089733908562725388294),(833,623992812530662258855233314955),(834,4340945734233459909459250740641806),(835,3481969),(836,2292152472179838242480248364195865),(837,3547451),(839,3547417),(840,3547421),(841,123159933067360),(842,9298280542512233480372),(843,123157315821664),(844,39881505105081484449357693885744357390),(847,1121529912374952103),(848,1589853683737419790),(849,2028404384168011861222355525255174),(850,3186983),(851,68916963058810219499421850),(852,1089970077414260850),(853,3219787),(855,8781650092566125297799),(856,1058466322915647686),(857,100949106403997718168330257),(858,3481903),(859,39881505067943283270796293885174997017),(860,34155991687194967395319822),(861,38219645824550565137971339855149613070),(862,71939757236704607076925582),(863,1135044011537268916),(864,102264782807064),(865,711654512695975969),(866,623997044361407791259610415304),(867,1089951383434608754),(868,136355885252795),(869,2564877013767931776584061517822902703501860890),(870,3187019),(871,5111761493604587513288065292918816),(872,131953878499435),(873,8412526040113757782044),(874,837768498281513018),(875,9335174029561080225960),(876,1657454962584191024),(877,9335124487216131956941),(878,10551893412126692425745),(880,9298276039463032750258),(882,1076485117055426698),(883,837756402579759239),(884,70729023428980979499384970),(885,1458311),(886,75264044959202359117365417),(887,1116972981198831736),(892,873796744135131270),(893,1139531116141191322),(895,1053922586415644778),(896,8191340745017036750987),(897,1094495120404332698),(898,1040449725382910154),(899,1103514963975757970),(900,1053953925718573227),(903,24181431311148993462222862),(904,279803768724178316658479456278),(905,972870438983245974),(906,36890255539784608810526375036708798598),(908,1139547611231781084),(909,136355885244595),(912,1090000867967975594),(913,69521425950599287017750662),(914,129208120254683),(915,16645005533),(916,9298086833846011830353),(917,1094498968963571890),(918,139104597409885),(921,3579060201952221806617),(922,138554908754132),(923,3416445),(924,68008940262778372371365946),(925,977398780709625990),(930,1094498968963571893),(934,7600761199081552486428),(948,810742502202212376),(949,1071983717927747759),(951,1080963428049485968),(956,1053941280395296874),(964,39549157744366023161490262293113553030),(965,9150566907408158613594),(967,1008928376214077536),(973,279803768687284828511060353053),(989,1071985919300157646),(997,23878056036510077672480790),(998,1089973375747670162),(999,837749804301860922),(1000,599232499111751435999570624679),(1001,927821796849270862),(1003,139102583586902),(1005,981864992377716826),(1006,1008886590141939808),(1007,8892402621749313249456),(1008,8966171564951662182538),(1009,8633918497494601515146),(1011,133605831188693),(1013,133605831123122),(1014,1135006073687965820),(1015,73148498426724169733521542),(1016,8855274904080005603375),(1017,1876088),(1018,136905507012789),(1020,132507124932784),(1021,71032730830600308289519770),(1022,9298194954321929101383),(1023,74962293209725405033259175),(1024,41210976767120716790848391944898527378),(1025,139104933011688),(1026,106663769268362),(1028,16711819465),(1029,8781690634855624401031),(1045,138553096011792),(1049,1657454969026912304),(1061,927840490828922958),(1098,1116991675178483832),(1115,1121530463741403303),(1116,8264925050529462878257),(1117,13429788191944845393964),(1118,4908892835657731691631724427624587),(1119,9187577550176570228888),(1121,3383655),(1122,3383583),(1123,9150621011627119288416),(1124,9150666047626010296409),(1125,3449209),(1126,1089992620221554834),(1127,1094503917638443206),(1129,299615645461932312132019552281),(1130,13872496542763753201752),(1131,2892063),(1132,29319698112917294823948302),(1133,68915413320611904489668742),(1134,8670956114573656211590),(1135,9298280542513910939817),(1136,123709555318943),(1137,1135009372759728284),(1138,15503966415),(1139,138550948733084),(1140,8966117539901095993546),(1141,1121520017039089872),(1142,3023183),(1143,15200554014284338954257),(1144,3547423),(1145,1058448728514674830),(1146,16308986006),(1147,76170812975762943304261788),(1148,8855419025868775497821),(1150,34155069304946488477171729),(1151,130857723322563),(1152,14631256171),(1153,86441553765684210439553055),(1155,1121530463741403286),(1156,127005405601958),(1157,5940563222603443593246),(1158,133605831172243),(1159,9298276032309361516649),(1160,8523395679932774670486),(1161,1364608281359892494),(1162,1139543212648366288),(1163,1094501165436354728),(1164,136904768675993),(1166,10537107514),(1167,8043428987816261165072),(1169,594279229125663118201359810704),(1170,3514721),(1171,3481935),(1172,16174620832),(1176,626472924476854024459007885506),(1177,138553096355898),(1178,1134987379708313724),(1179,1135009372759793820),(1180,1135009372759654556),(1181,927828394320977935),(1182,16175128798),(1183,136905506881749),(1184,9335079445721964413122),(1185,12322888959833724805134),(1186,16175161566),(1187,76472860107331154563776590),(1188,878304192523108507),(1189,13577312602188029493265),(1190,122060556427459),(1191,16980418780),(1192,626465670036407043956284080288),(1193,3449175),(1194,12654610566797003505678),(1195,128657894359136),(1196,3383639),(1197,1950076232918024206),(1198,15101190319),(1199,3023135),(1200,10671579283),(1201,138550478880798),(1202,3547439),(1203,1121530462735163553),(1204,1508754259519782934),(1205,783706608773414958),(1206,8781442908839042203787),(1207,9335079443522806939842),(1208,34155733468823776722681870),(1209,127008895279279),(1210,2089306092920087586909012038434833),(1211,309519165923820841466545766479),(1212,139104933011672),(1213,13208413754460270772262),(1214,7600896314770914394139),(1215,4868357723078377316510569353969678),(1216,8191322725120096682118),(1217,8781708627814328426662),(1218,122060220686486),(1219,71939794188743396533059756),(1220,1139547611231699122),(1221,8929296117045168758982),(1222,15503990991),(1223,3383631),(1225,614091105974102072920221810888),(1226,2744607),(1227,1292577078822617102),(1229,1482918),(1230,130857387450534),(1231,131406941790383),(1232,86441406191725022686732313),(1233,15705260218),(1234,8855491124152126521518),(1235,34155069322960336895287313),(1236,16308756627),(1238,16309330130),(1239,14508844000472858901004302),(1240,596759038323859595591840751777),(1241,1089973376486088873),(1242,130853629141134),(1243,2040037),(1244,12550611091),(1245,1085498366644265136),(1246,12322934001327489499150),(1247,130857655943341),(1248,1135039063399211180),(1249,1080987070167130256),(1250,8929034874177625145458),(1251,1135037413930401964),(1252,1026919682966675591),(1253,623997044361407791260415451303),(1254,465553802351932820580244818194991379849238),(1255,8191340772505632850059),(1256,8670987630975357599883),(1257,13577312602189237444625),(1258,123159932829755),(1259,783713756471443502),(1261,626466576841461225469628711106),(1262,68915929865480813361356946),(1263,139104060407989),(1264,130853629173902),(1265,16913416410),(1266,136905574195431),(1267,26599578134303431016529945),(1268,122060489121946),(1269,1067475172176052429),(1270,873794545648812170),(1271,1026919682631098536),(1273,810742502202261534),(1274,599230082440861446846909923463),(1275,1008928918520578107),(1276,68916852346815081822617794),(1277,76171219038350535755694252),(1278,9298280528218313679027),(1279,9187505493132019597506),(1280,8412728729038447247554),(1281,9298167939875755753626),(1282,136903694622889),(1283,122056529404051),(1284,134156727763125),(1285,8966189605742276296870),(1286,36573216146123571549315086),(1287,1508759207389298720),(1288,8892357587952331268290),(1289,8191075032089131884683),(1291,623989790068521253647527706780),(1292,74961702850856956909060248),(1293,999887088878043283),(1294,9150566928848098377817),(1295,133603213525146),(1296,1417376),(1297,1013431976714641568),(1298,8265069165717538734161),(1299,128657222451259),(1300,15503966383),(1301,11342708881),(1302,8670969634171181908110),(1305,136904768397462),(1306,4929190102657770195420293478498458),(1307,1094503914617913483),(1308,9002722738840839970846),(1310,1080982122229792827),(1311,26599578134303431016529942),(1312,70730351788228314701971594),(1313,29319808829410534100279318),(1314,36890519250730488161581304996241334294),(1315,131407076417707),(1316,999919527894032538),(1317,806231205188165770),(1318,10551929440923711389721),(1319,133605831098555),(1320,8781654588467090677926),(1321,16175194339),(1322,1099011915513651410),(1323,139104597278893),(1324,76171182144862937689718954),(1325,9150675058121249792105),(1326,1693488165703065688),(1327,1135028616763613340),(1328,1085498367919587497),(1329,5132056293794110810345937164583078),(1330,29319698144468883111936022),(1331,8412728726838417309849),(1334,15637749920),(1336,1080959579356135568),(1337,5756068777307792465944),(1338,8781677098768713244814),(1339,15772426447),(1340,138555177189608),(1341,12987016787981905813536),(1342,13577348635934797389872),(1343,134156727894203),(1344,134705611301043),(1345,136905372786861),(1346,7490215850328657715346),(1347,9187550532425552830630),(1348,1135044011537342633),(1349,139104932790485),(1350,136905372426419),(1351,16309305491),(1352,138555110088899),(1353,1288114707726852118),(1354,623996742166819326661630435495),(1355,1035925232752582790),(1356,6862891436128740794384),(1357,76171477315285562806403241),(1358,29319698112917294823981078),(1359,842261101852893214),(1360,13577312604388730871887),(1361,111225640025575109828149265),(1362,41875550227429857472329841547200905355),(1363,124806650757288),(1364,1026923531391565992),(1365,1085498367583994025),(1366,134156727763131),(1367,1076474120999092254),(1368,8412526040113757872262),(1369,569519521424225367597751271618),(1370,1589788262728417294),(1371,1135041812513841332),(1372,136905506832565),(1373,8929151952371149840465),(1374,15772475614),(1375,8781677102616936833191),(1376,136903694917843),(1377,14429864089),(1378,136905574064343),(1379,5111783788315420822729688700616904),(1380,126455783997608),(1381,6641625098238087536670),(1382,8670969634171383144587),(1383,1026923531391606929),(1384,842270998262898835),(1385,12550750355),(1386,16308985991),(1388,1026923530921771158),(1389,136904701575337),(1390,1026923530921762951),(1391,1089973376486072489),(1392,616562149648323484972597002374),(1393,136905506963637),(1395,75263934283211826116313222),(1396,1135041810500378803),(1397,8855148803289835233310),(1398,136905506881717),(1399,1288050936052441102),(1400,130567567596601802378969102),(1401,14429864083),(1402,1040456870798917782),(1403,1085498367919333552),(1404,1085498367650955409),(1405,127004197232670),(1406,8966135552650069368983),(1407,1094504467595583690),(1408,1139544311555875029),(1409,1013431976445943961),(1410,139104530219189),(1411,133605830910133),(1412,11745435798),(1413,9335169524304802873450),(1415,122609975640142),(1418,827043686533867342118183862342),(1419,128656686399566),(1420,10551749296938616569873),(1421,8670969634721742938251),(1423,86446239585456102966550542),(1424,113643491673817066601381971),(1425,136901278662824),(1426,138553498951776),(1427,102265051389980),(1428,7969961830321113735304),(1429,1504313881341321230),(1430,16913350874),(1431,8412589094907258699944),(1432,125356406571176),(1433,123705729695886),(1435,7895909093815544946774),(1439,1139547611231740073),(1440,623994928667413957070988607658),(1441,1139543212648169648),(1442,1089998668676251814),(1443,16242262141),(1444,1071979318673268871),(1445,623997044324505294811948220585),(1446,8264983603373677715552),(1447,136905439813848),(1449,9187564047073396785321),(1450,133056612122702),(1451,76170554586208780323364894),(1452,125356876390568),(1454,2810231495502566553944532611409169228804276358),(1455,1135040156803350662),(1456,71335294353921087464898728),(1459,9298239996914467348573),(1460,9298140877039728304144),(1461,8855419025868774957083),(1462,124825391341386644368777233),(1464,16913219643),(1465,1089998115900391593),(1466,4868238866329340970683740094455835),(1467,16913416251),(1468,133051376967708),(1469,138554706624528),(1470,9335174016363987894441),(1471,1121529913449144499),(1473,133605092663449),(1474,122601586933790),(1476,6774938895396805753530597645869073),(1477,138554573013104),(1479,1053941280395296827),(1480,1053944579467083944),(1482,133056612188246),(1484,138554169589875),(1485,10551803340134145040398),(1486,5801348564849305909820899254345775),(1487,279801954855811022553727868945),(1488,279806791001833856837592784913),(1489,73450656261288018413158559),(1490,1139539361068908712),(1491,5801308950768048777652101878333487),(1492,1139543212580880544),(1493,6774904233078140944775310712889391),(1494,6774894316258092907795318414196783),(1495,16980402344),(1496,139103925911720),(1497,136355146842232),(1498,9335147004663841636472),(1499,16174489745),(1500,128655343992862),(1501,702640713216827423),(1503,7160260107192243054133586220498958),(1504,8782877617357913024862267493269518),(1506,16309305525),(1507,138555109081147),(1508,138555109621880),(1509,128655343722602),(1510,16913416378),(1511,16912957547),(1512,138553498845280),(1513,138554169868318),(1514,8264983617120123404384),(1515,11141374105),(1516,41210814483080249907650583517463396449),(1517,16913350842),(1518,7600896314764337471503),(1520,133051510644766),(1521,8855364976073895190575),(1522,16913219770),(1525,10551974491763392094230),(1528,138552290164795),(1529,126458467950694),(1530,106390084321065884270723101),(1534,138553498271803),(1535,138553499009120)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1314897 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2082174c8710765 0x674481837388c2 0x9220ceca1d0b02 0xece4b288f115de) (w 0xee43b084610e79 0xf6628185050b02 0x722215c55f0999 0x19f407d41c985b6)) (q (w 0xce40e440fb91e2 0x1de432a89c48393 0xb6429e8ba30022 0x13c427d82db0b7a) (w 0x12043a9433985aa 0xf0c5d6865f08cf 0x12064c782c90afe 0x13c40cc83ef1759))) (q (q (w 0x4c20ccc4f709ea 0x10bc4d188730622 0x66432f87530d66 0x7f4102843f0786) (w 0x3140ba80eb05ca 0x7540e984f10902 0x13d419c82c905b6 0x4c63788959131e)) (q (w 0x4c40ccc1a51455 0x197c40741318672 0x13dc0b183c3970a 0xee448f874c8903) (w 0x120409883d90a0e 0x66416482db09e2 0x8fc00f84f70672 0x19c02c413189f6)))) (q (q (q (w 0x47c3a88861096e 0x1f54414885d1022 0x2eb202cc7730f26 0x8fc00f80590cbe) (w 0x216202cc98f09f6 0xf0c4c7805908ce 0x141c37e86f10d22 0x4c4013852f04c2)) (q (w 0xb6c0fb81d309e2 0x13dc19c81990592 0xd7a02cc16309ea 0xb2402c844d16fa) (w 0x7c27a833903a6 0x18ea02cc4fb047e 0x66c39f40678eae 0x66408fc3850eca))) (q (q (w 0x7c02c833905b6 0x1660e484fb047e 0x4c63c284611169 0x58e3d68bdd07bd) (w 0x1db20ccc48f17c9 0x2c3c42141c986e6 0x1e144d087c88673 0xd7c2768a1c86e7)) (q (w 0x18943da438589f6 0xf0e19c8ba709da 0x12e42768b3710d5 0x13cc42c43d989f6) (w 0x23c41e1c3c309de 0xf7e1ec85030dfa 0x194c3d689a10ed9 0x119e37e88f106e6))))) (q (q (q (q (w 0x12063b8897d1499 0x204c3ca80cd17d5 0x2e1424084ef0eea 0xf7c37e88f108ce) (w 0x13ec11f801f070a 0x2d5c4d0876488cf 0x8fc00f83730986 0x130c3d144b789f6)) (q (w 0x22a413b88ae897b 0x9dc2618b2684ef 0xebc1db8bcf0c0a 0x1e44261885684ef) (w 0x5aa13bc27709ef 0x13b43a8453d80d2 0x150619c83b90ea6 0x203a2bfc6530e91))) (q (q (w 0x130c3cf46258ca6 0x13dc344863b915e 0x1e023a6c503077e 0x1e9e3b687738cb2) (w 0x1ecc3e18b5714f5 0x194c40e47a98f92 0x1eb23d7c8af0f57 0x137c5b347d58ca6)) (q (w 0x140c13084ef16d2 0x169c0a347f78a0e 0xecc3a087c308b2 0x2594339823f1276) (w 0x1e1422b886a8767 0x16aa40fc65108b3 0x22d2412c27304fe 0x33429e44bd897a)))) (q (q (q (w 0x1d4458c87b48a7b 0x1dc406683389093 0xce60b4816700e6 0x172c256898706dd) (w 0xc2420a800b015e 0x121427c80f3117e 0x151c4f2856d086e 0x2b2437586450c86)) (q (w 0xa64150899b0552 0x140a1b7c67303ae 0x1d32438c3fb09ee 0x19cc1ef85070b0a) (w 0x161627d823f003e 0x1d363b28bf50efd 0x115c43283d914f5 0x280a3a6c4590e9a))) (q (q (w 0x18845bc488f9292 0x223c282830f0986 0x17ec57b83af07a6 0x13b443884590e9a) (w 0x13ec11f801f0ce6 0x1614226864517ca 0x7c17281b9136e 0xf9a1e9c4fb047e)) (q (w 0xf4c3e487a916ae 0x45c3b643d38ce6 0xce424089a10eca 0x1bf447883c301c2) (w 0x13ec11f801f07a6 0x66411d823705ae 0x7c4db836f1662 0x1e321b7c4fb047e)))))) (q (q (q (q (q (w 0x18445bb88230986 0x140c21480f30166 0x8fc00f838507be 0x119a1e1c19909f6) (w 0xaa437583c30332 0xf0e16982990542 0x1b5429b80a7171d 0xf4e11f8b31154e)) (q (w 0xe1428382770a05 0x13ec11f801f08ce 0x8dc17281b90332 0xdbc1e183d305ae) (w 0xe2c27d823f003e 0xdbe326889284ef 0x1fb4553853914fe 0x9dc16182c51662))) (q (q (w 0xb5c0c8876884ef 0x9dc2d282d3089e 0x9de27d823f003e 0x19cc1e1c27b16a5) (w 0x9e40d682e487a7 0x1fdc1d783c287bf 0x25fa1e1c6730a0e 0xd4446e89bb179e)) (q (w 0x13ec27684ad090a 0xa440ad8be50ce6 0x1afc172841f074e 0x7a40fe86490c86) (w 0x31415582a90402 0x7c19c816b0222 0xb1c0e984fb047e 0xeca1f3c3df1276)))) (q (q (q (w 0xf9c3d88b4b15d6 0x1bf437888f1131e 0x7540e886730786 0xece13b83df058e) (w 0x13b42568b2b07f5 0x1d4c19188768787 0x1a1c49383c3108a 0x98427d823f003e)) (q (w 0x115c27687b48647 0x1a740b587670f6e 0x54406283a70646 0xb9415582a702b6) (w 0x157410282010aea 0xecc22686450c92 0xb1c27d823f003e 0x66413b83df1276))) (q (q (w 0x194c4104323858e 0x164430686150c6e 0x10b41f484ad013a 0x5ac34d88cb12a6) (w 0x24ec2a08729018a 0x5440d682ab087e 0x1574100856b0aee 0x9ec2fd85fd05ca)) (q (w 0x9dc0ea81d30ce6 0x12c428383af058e 0x7c19183850a06 0xf7c3fb84fb047e) (w 0x7c191838504ee 0x92a04ec4fb047e 0xaac0ef824b856a 0x5ac0b480c50812))))) (q (q (q (q (w 0x27437e896511e2 0xb1c27d823f003e 0x13b413b83df1276 0xb1c5f282c701c2) (w 0xb1c1c582c70332 0x8141fa86be813b 0x18ea15ac1d303fa 0x141c1db83af07a6)) (q (w 0x13da191c8710a06 0x215a1d9c3d9096e 0x14fa1b9c86b06e6 0x147c33482450bca) (w 0x184c42686150416 0x77c0f586650582 0x10b41fa828f07d2 0x210c4288853019a))) (q (q (w 0x272c15542458ee2 0xa3c062812f0787 0x91403983cd02d6 0x2d2c1d983730c9a) (w 0x1cdc19c81111406 0x259447889591186 0xc8c37e86f10de6 0x75411f801f0ce6)) (q (w 0x74c04e82e10b76 0x13b427d827703a2 0x1cc35082aa848b 0xfec10085750e9a) (w 0x7c27682450ad2 0x27417085bb047e 0x13ec13b81d103a6 0x2bd414789ca848b)))) (q (q (q (w 0x1c4406282ab0552 0x12e44178b4b10ee 0x7543398245108a 0x74c04e82e10b76) (w 0x91627d827703a2 0x192410083f513c5 0x74c1708503089a 0x123c04e84a303a2)) (q (w 0x1afa191c277048a 0x15d417a82f3149e 0x7440e986731696 0x1cc33143d383aa) (w 0xf9e32887a510ae 0x91419186fd11e2 0x74c04e82e10b76 0x3fa122c27703a2))) (q (q (w 0x84c17b84110062 0x19ec21686e30d1a 0x44c038864d0d02 0x2564526816b022a) (w 0x1bf437888f10d1e 0x216406684570a06 0x21f43ec8775105a 0x7dc11f801f0f2a)) (q (w 0x1e92018c4fb0972 0x19443c2886b0bea 0x207c28186fd11e2 0x13bc27984b90062) (w 0xb940dc8093048a 0x16ec11f801f056a 0x7440e9809d05c2 0x180a018c4fb04ee))))))) (q (q (q (q (q (q (w 0x15ac15583f5018a 0x19cc57c855d0402 0x1a6c46589530c76 0x12f41d983af0932) (w 0x140c28383b707b2 0x74c04e82e110e2 0xe14276827703a2 0x8fc00f8031091e)) (q (w 0x164c530407189f6 0xa3c10082c10dc2 0x74c429884f07ea 0x219c4d087808127) (w 0x193404983cd051e 0xdcc01886730c9e 0x23c419c811109da 0xb842dd80710dfa))) (q (q (w 0x9dc0e881d3013a 0x13ec11f801f091e 0x213428f897a8127 0xa3c0ef81eb0dc2) (w 0x2154428885307ea 0x1a243c040ff83a6 0xf3414788ab10ce 0x444049864d01fe)) (q (w 0x23c4461833906e6 0xe1403886fd0de2 0x8fc00f848f09da 0x74c04e82e10b76) (w 0xc427d827703a2 0xe14328813080e3 0x24e46286f10a06 0x44443c828f0799)))) (q (q (q (w 0x211443e83390c9a 0x74c17085bb07ce 0x12e413b809303a2 0x7c018809d00e2) (w 0x2322038c4fb047e 0x140c2828581076e 0xc030409389f6 0xaac15380b101e6)) (q (w 0x6e40f08201040e 0x1860e8827b05ca 0x18dc46a8bf3121d 0x14742bd8aad0c2a) (w 0x7ac15480f3018a 0x278c1fa828f15aa 0x1bd446580611716 0x13cc25c835f0a06))) (q (q (w 0x16ec018807109de 0x7c339809d05c2 0x7440e984fb047e 0x66c3b3403184ee) (w 0x64439e40618326 0xf7c038c0610e82 0x7c13b80310b4a 0x2cc2018c4fb047e)) (q (w 0x26dc04ec2d305ae 0xc4278833a81ff 0xc42788be48227 0xb0c299800c822b) (w 0xa3c24a82c5080a 0x45427a84f11352 0x45601884f113c6 0x66e422806d0ea5))))) (q (q (q (q (w 0x1d4c0cd82650491 0xb1457a419b90ee 0xa3c33f41e182ea 0x5d40f082ab0552) (w 0x74c1e982b505ca 0x4dc5ae41e183aa 0x26a41478ad5092a 0x74417081e113c6)) (q (w 0x13c4089811503a6 0x10fa018c03109ea 0x2e2443441139336 0x16401841158ec2) (w 0x2884169884a8063 0x7cc0794059835a 0x84e56482a70552 0x2c9c0d681b30f55))) (q (q (w 0x18941dc83b70afe 0x24ea0d9c5070986 0x1204066816b00b2 0x1f5202cc0f50f66) (w 0x1bf447880591342 0x16ca0d9c1b300b3 0x2f3c5e542458fe6 0x6ce0d985c104ef)) (q (w 0xd9425586af0251 0x1744247865304ee 0x3344e642f7964e 0x1bc44ac86fd11e2) (w 0x64422743238a0e 0x3d40d983398b4a 0x6cc02c85028367 0xdce0d68a2080b3)))) (q (q (q (w 0x10bc1888a2d04ed 0x19428186f112b2 0x1bf447880cd02d6 0x1f5402c81b30a06) (w 0x1ff202cc0f50672 0x1a2429288af127a 0x6ce0c8885700e6 0x12ac357804b1269)) (q (w 0xd942eb8049016e 0xc8c1d78bcf1152 0x1941d640b78322 0x5ac1b285d70222) (w 0x2f3c47888a9149a 0x2dc25885030dfa 0x1f240c880cd0366 0x16602c88971082))) (q (q (w 0x236219cc68910ed 0x26221c2c93b04c2 0x295c16a8baf0b66 0x1a2445543ad8c3e) (w 0xece22b819110a6 0x200c4bc83490649 0x15e424243cd8cea 0xf4e401897907e2)) (q (w 0x84c2a78ae30021 0xa3c1fa80f7058a 0x1f82109c675136e 0x2bc1498a4f0b32) (w 0xaa4079800b0a3a 0xa4e1478ad50cea 0x115c018805917c9 0x12145d783f087cf)))))) (q (q (q (q (q (w 0x104640189790692 0x119e40786891039 0x1044240c3b30cb2 0x3d427d83e7004e) (w 0x125622b84290322 0xf3404f80591659 0x16624a84570062 0xf3601b85c10209)) (q (w 0x228a02cc49500b2 0x103434484958da2 0x64455e893d05b6 0x128e018866108ae) (w 0x149225bc9451761 0x1cc34c4541862e 0xb6c2c1840d06ae 0x8fc25184b70bc2))) (q (q (w 0x198402c84570322 0x1661f380310cea 0xd5e22b81910d6d 0xf9c02c809f1761) (w 0x16c44c340598062 0xb6426583e78b9a 0x24f407b44b7927a 0x1b841628aa68ad3)) (q (w 0x84c14782c30ad7 0xc407a842900b2 0x25144524577847e 0x6cc326864f0766) (w 0x15021d9c4570062 0x2e64459457b80e6 0x161604f857f968e 0xb242bb80310766)))) (q (q (q (w 0xce4422405980b2 0xce622b819103da 0x115c0d9894504ed 0x194c23345778062) (w 0x64401881b30aee 0x2bc25741b388ae 0x7a4079851d08cf 0x103a2bbc2a70552)) (q (w 0x103e25584af0c16 0x2a7418883af0d61 0x15dc20781110e66 0x64407a83650bae) (w 0xe6406684570852 0x16401881b317b6 0xbdc05b41b397ca 0x56c0a58323075e))) (q (q (w 0xc413d82e505c2 0x7440e984570322 0x2de02c81b30766 0x52e0e98b730995) (w 0xecc05b81bf0209 0x1640d9814b0852 0x100c07940b797ca 0xa9c154861303d2)) (q (w 0x206432e88988367 0x1cc292831705ef 0xc8e4a285cf162e 0x19c430685910949) (w 0x279c30f83e9117e 0x17541ab897d081a 0x10a40c880f509f6 0x128a1abc66108ae))))) (q (q (q (q (w 0xb6c1ab85e1167e 0x115c0c8823f0646 0xc405b867500b2 0x171c396850286af) (w 0x4444ac86fb0de2 0xfa438d8a3f085a 0x19bc0af80c88807 0xf4c16d84030c1a)) (q (w 0x174429581b30522 0x13ec1ab809f0bb6 0x115c214819101ea 0x19d402c81d1019a) (w 0xce2064c0b70062 0xc8e0c884570646 0xc8c19cc09f1345 0x32601886750192))) (q (q (w 0x8fc08283e70901 0x52c1e684570322 0x1640e880b70192 0xc411f8292816f) (w 0x32605b842901ea 0x3cc19580250d79 0x7ac57a82a70162 0x7442eb81bf0996)) (q (w 0x3d41cc857f03aa 0x3241d989e30852 0xb2405b80590062 0x18fc2d64059816e) (w 0x11bc1d18ab3061e 0xc2424540b78a72 0x6e405b86310e4e 0x16cc51082d7111e)))) (q (q (q (w 0x76405d83fd0a72 0x14ac27d8ac90512 0x24a05bc945127a 0x28c378803d08de) (w 0x7ec0b383af118a 0x17c0258723018a 0x6e40a086e704e6 0x129408884b102a6)) (q (w 0x73a064c4fb095e 0x324178836b0c8e 0xff44d685b31442 0x112c01687228193) (w 0x235c04941bf8556 0x129408884b102ce 0xa9c2a78612839f 0xcae2a28b7e8647))) (q (q (w 0xd5e324854909fd 0xece15585510895 0x18fc15184390aad 0xc8c19580bb06ae) (w 0x73c257432b87fa 0x6b420e84e2839f 0xd5e27d844d070a 0x13fc190854d1469)) (q (w 0xd84029848b06ae 0x16cc37c8a21039e 0xcac54883230512 0x5844d683b3018a) (w 0x19d42f081d907fa 0x25f2190c031047e 0xd5e0b5816700e6 0x7621e6c5970949)))))))) (q (q (q (q (q (q (q (w 0x2b2414482910192 0x16405b8321157a 0x8fc01880f50322 0xff413b886a816f) (w 0xb840a8815b0952 0x74c13d894505ca 0x165c2bb40c983a2 0x1640ec41518366)) (q (w 0x23142f984fe8367 0x12c423781670662 0x1c0c25281cf0222 0x31407880e911ba) (w 0x9de1fe8abd037e 0x1cc49d83df12f9 0x1bf4478816b02ce 0x14c25484b10126))) (q (q (w 0xcac0e78a910df2 0x5841d98323018a 0xff411f86750bc2 0x3240d9803104ee) (w 0x64407a8031016e 0x9cc05140b780b2 0x16bc023804b007a 0x223c0a086e70372)) (q (w 0xff438184a502a6 0x50617889f88193 0xe8c19286490192 0x16cc510829108de) (w 0x1d141fe89ad0e56 0xe7c25240c98cea 0xff41f887e709fe 0x54c064862882a7)))) (q (q (q (w 0xff433a88e50a56 0x1292064c4fb013e 0x5041fe870302ae 0x54c314846f11ce) (w 0x19d42e088e50a56 0x1be20a0c3fd135a 0x504064415382be 0x3d401880b703b2)) (q (w 0x8ec2d140b780b2 0x2dc5f240c9843a 0xbe42a58648816f 0x21120a0c2a9054e) (w 0x294c30941578cbe 0x8041d3864282c3 0x6ce15482ab037e 0x8761b982d311b5))) (q (q (w 0xc860e98a95054d 0x16644788a93143d 0x10d42818a4f0dfa 0xc9633a80c5089a) (w 0x1bf451b88f11525 0x192454880930382 0x3a416384b9064a 0x3dc14982770402)) (q (w 0x251427d809f157a 0xaa40628ad507ea 0x5041914325851e 0xa3c1098ac90656) (w 0xa3c161856b0cea 0x3c40e3414191ea 0xff417c421381d2 0x14ac3248a4f0526))))) (q (q (q (q (w 0x7ac1008a9b0552 0xc941618141054e 0xc411f80b7051e 0x24d205bc19101ea) (w 0x29120a0c7cf0ca6 0x24f21cfca4906c2 0x28cc35f43a38062 0x103601889448807)) (q (w 0xedc27b440f820a 0x2f72237c5030a0e 0x1206124807317e2 0x1fba251c07312e1) (w 0x112428e82ab005a 0x2dca25cc44d088a 0x2dc5e6454983a6 0x26dc16284ce8ad7))) (q (q (w 0x1aa432687ec899f 0x2b2414282c50aef 0x25142bf4599847e 0x15ac1d185988b5b) (w 0xedc46c43a3816e 0x1796432884300e6 0x19d4161854b0d7d 0xa9c16288da8be7)) (q (w 0xdbc44b45f596b2 0xdbc16185f486df 0x3142f280f101d2 0x15ac1d1819100b2) (w 0x2d1c44b436f816e 0x2af41b782a916b2 0x239405b856b0062 0x2d64153436f8062)))) (q (q (q (w 0x2dc2cc856a8beb 0xf0c564436f86de 0xd2434a43c3936e 0xa1435f857d060a) (w 0xc42d646039592 0x18a655e857e8c4b 0x193445546318062 0x23745a0463b915e)) (q (w 0x3c4323c9e30ff6 0x132c0e885e10bca 0x1614334c0c5047e 0xae415d828d0cea) (w 0xc433f82ab054e 0x189431881d503a6 0x89409f86688cf7 0x19d40e782f3039a))) (q (q (w 0x3a44f1857f11ba 0xc406285e501e2 0x73633d86250c62 0xaec33a86470bc1) (w 0xaa40f4828d0572 0x74401881cd0556 0x1894318823f0996 0x64402c856b06de)) (q (w 0xc42c280b701ea 0x193442b41cd816e 0x23c40b5807310a6 0xb1c31d846f0dfa) (w 0x26dc2f985f486df 0x2cac255446f8062 0x1a7450e8129124e 0x5ac25884b5097a)))))) (q (q (q (q (q (w 0x1cc09882b30e22 0xffc2054129876e 0x12d40008a1d007e 0x1bc40b480930986) (w 0xe5436f898f11e2 0x32c22284490622 0xedc09480c5018e 0x22b42c0828b00e6)) (q (w 0x4c41af883d0fd2 0x3d401884fb08de 0x15ac15980b70322 0x1640e68461089a) (w 0x601888e50746 0x4c401fc64d1161 0xe8c00086030127 0x15ac05b80f5047e))) (q (q (w 0x1892000c1cd08c2 0x27043904131816e 0xc4c1b482250e0a 0x1be409488550bde) (w 0x20fc45680c501e2 0x2b6c57a82a706be 0x74422684fb03d6 0x12a44f1412983aa)) (q (w 0x12fc15d8419044b 0x191433f862f054e 0x7540e9844d0062 0x409881290126) (w 0x2dc2b581cd08c2 0x60c880f50062 0x122a049ca271021 0xff439581c5073e)))) (q (q (q (w 0x253404980f101d2 0x1bc428184b11346 0x2de0628357118a 0x24c094c3fd037d) (w 0x251416d80b71346 0x19d452985d10b9e 0xa5205bc2c90062 0x2514082413185aa)) (q (w 0x405b840e839b 0x4164819100b2 0xa2e4a28bb2816f 0x118416480270062) (w 0xbe205bc001016e 0x1044155860d0656 0x25e42b7854b0a8a 0x1be2195c61f1006))) (q (q (w 0x73e0e784a900a6 0x3144a683fd0646 0x290c3c8436981e2 0xe7e47c83b7108a) (w 0x140c28384b106d2 0xb6c1ab88c50de2 0xcac47280c50bca 0xda627d80310cea)) (q (w 0x19d43eb83fd0765 0x128a1d1c2ab03d6 0x210c42c83ff86aa 0x16ca205c86510c6) (w 0x1234183840f85b2 0xe8c20584491602 0xa240f585510a9e 0xcac1b482a90556))))) (q (q (q (q (w 0x239455e867509f6 0x48442243698062 0x5ac0b3807317ba 0x64407a83688747) (w 0xda600080b700b2 0xff44a681cf1591 0x17840628277075a 0x73e4a780f10cea)) (q (w 0x140c28384b1073e 0xb6c1ab88c50de2 0x314018823f0bca 0x1c9c4a6815284ef) (w 0xff439580bb0c3e 0x25e417c860c82a7 0x54c4d1440b8c3e 0x27c295809301e2))) (q (q (w 0x3d40a9c03104ee 0x405b80590322 0xb6c0b6427786d2 0x1cc1db8507177e) (w 0xc409488651086 0x216409086ca8833 0x11be43288111086 0xedc0abc157101d)) (q (w 0x21ec3cd87a28917 0x2072251c855115a 0x197c5d344b5947a 0x141c37e88f102c6) (w 0x6fc16d84b50916 0x1640c8841908de 0xda40008031016e 0xcfc246416384ee)))) (q (q (q (w 0x187c20cc4450896 0x24c05d83fd1602 0x187c332446f8a56 0x27c23783388917) (w 0x16407a84fb02c6 0x9dc1b480010062 0x13ec1958bb282c7 0x3d40188abd0cea)) (q (w 0x2bc450e427788c2 0x5ac25888f1039e 0x160403983b70e22 0x8fc4bc88c906be) (w 0x314226803109f6 0x27c2268bb48673 0xce6018833906d3 0xff418889970339))) (q (q (w 0x6fc2248073076e 0x25e4464835f0b02 0xda40cec44d09f6 0x118413b83390062) (w 0x40c880f502c6 0x17540824163816e 0xce601882778cea 0xe7c283436982c6)) (q (w 0xb6c46286f10a06 0xffc3bc439f8746 0xe8e42582e90b56 0x12ac02580470145) (w 0x7fc0fe81c111ba 0x253409882a71592 0x140c28384b1075e 0xb6c1ab88c50de2))))))) (q (q (q (q (q (q (w 0x3c40748385073e 0xe7e018823f018a 0xaa40df851d0261 0xe7e018839f0263) (w 0xebe018823f134a 0xffe35486590da9 0xa521d7c3af0779 0x8040fa8ac9000a)) (q (w 0x1924322862d087e 0x72432c88b088df 0xebc226846108de 0x1640c880f5047e) (w 0xda40b180b70002 0x57c4a681c080b3 0xc404f8104816f 0x4164816300b2))) (q (q (w 0x113a02cc0e10003 0x1694030874107be 0x2b2414489f280c3 0x58e195867482bf) (w 0xda60188abd1771 0x24c42cd43af8002 0x1ec43de83c50b4e 0x102c16f83d2878b)) (q (w 0xf143d9809f0a56 0x11341a482ab0afa 0x200c4bc848b1472 0x1ec43de84fb0c3e) (w 0x1efc01387c300c2 0x3d401883af17c2 0x18602c80010f5a 0x2ee21e2c2db0b49)))) (q (q (q (w 0x90415b444f928a 0xa0c2f681110a7e 0x230c34384af0a3e 0x237430686110d16) (w 0x185437e86f10dee 0x170c28380e901e2 0x1ecc1fe83b7037e 0xb6404f805102be)) (q (w 0x8fc2cd8bb90cbe 0x1f0c2af84610f5a 0x1efc0188059089e 0x403087c7075e) (w 0x2f8402c80f5078a 0x42dd80010f5a 0x16654484ce8003 0x1863b686530f09))) (q (q (w 0x2ad426f40f58002 0x1e743ad811700d2 0x33c32142419036 0xac21c873a819f) (w 0xade55e8bda8507 0x5b442443af8062 0x10e608c8812878b 0x33e4cd82a1019d)) (q (w 0x1d8c3a881bd0e9d 0x3141c281930eba 0x98c10282ab1232 0x6ac07f82e503fa) (w 0x2dd424041939276 0x23c4155816903be 0xe1437e80c512ca 0x64c36181bd8a0e))))) (q (q (q (q (w 0x3fa0c9c2611276 0x1412230c1ab14da 0x231402986f10b2a 0x37c37c83570192) (w 0xbf41a6810b018a 0x15f41d38a81084e 0x26dc27d8ac90b66 0x1b0c576864504c2)) (q (w 0x64c226864908c2 0x8fc0188945013e 0x238c1d780f50b06 0x11343248aed08c2) (w 0x25142c1809f0326 0x1afa064c03101ea 0x10fa085c2d308c2 0x19120c9c9b70cfe))) (q (q (w 0xa841e18a710206 0x2514064819303a6 0xebc018823f01ea 0xb8414c8ac88193) (w 0xb9413c8273013a 0x26dc06480610362 0x1861d78001047e 0x1fba04ec55f13a5)) (q (w 0x1114155802d0172 0x3260718ac30892 0xaac062859f0709 0x27c53882e503fa) (w 0xd362068031047e 0xd32194c32903e9 0x15a1a6c0f50356 0xc3c1b1838d0b1e)))) (q (q (q (w 0x5740aa8335069e 0x43c07186f9017e 0x80c15582a70152 0x7541f9820503fa) (w 0x29c417283e3011e 0x11340d58675013e 0x3d401884fb069a 0x2a4411f83af081a)) (q (w 0x9840de405780c2 0xc404f86c31276 0x272047c057081a 0x89c3a888610e3a) (w 0x77c0fa84b3029e 0x2f2422a80c30556 0xc427d823f0f5e 0x24ec22686c3075e))) (q (q (w 0x3d4018809f11ce 0x23c02b840d00c2 0xfdc0ff8b2880af 0x18607184450556) (w 0x2f32047c9b305c9 0x9e4302405780ae 0x6c41b982d305ca 0x9e448b82e08153)) (q (w 0x2a405fc2e51442 0x3d40d883af047e 0x1f4421f40a980ae 0xb4c515810f9592) (w 0xa6408741558362 0x2a40aa88e71592 0x15c1d7823f01ea 0x194c450405797b6)))))) (q (q (q (q (q (w 0x15c07040a99032 0x3d632e877c80af 0x4018876d128a 0x57616d805682ab) (w 0x54c295842907a5 0xefc2be82ab013e 0x58c22683490cca 0x13ec40189790c3e)) (q (w 0x1d9c26080570062 0x54e0aa815d0002 0x1dd438884b1039d 0xd7c0ce865f018a) (w 0x2af404f8771077e 0x15c01884fb047e 0x5743b384c10eda 0x54c00081550efe))) (q (q (w 0x1dcc000876d01ea 0xb9207ac0010eda 0x25e413e848b0926 0x4a6071812882a7) (w 0xeb20aac44d00c1 0x183402082f312de 0x15b42a2847908e6 0x25e430f81530ade)) (q (w 0x9c14541539006 0x21a422684fe833b 0xe544a185070622 0x1a7446289270de2) (w 0x128c03983b702d2 0x2af404f889f10aa 0x2ecc3d1818d115a 0x54c41087a3022e)))) (q (q (q (w 0x3d40ae87f3033a 0x67602b80310cea 0x19744d1812917b1 0x115450741298c6a) (w 0xc520e7cbab037b 0x7fe088816d01c6 0x7fc40881550a1d 0xee432d8813039e)) (q (w 0x206c3a4880f0daa 0x1b0c5828129102e 0x25142e78a530ba2 0x3d40ae8bb705b2) (w 0x67402b80310cea 0x113416c83a28253 0xecc0f5891107fa 0x19d40718b830556))) (q (q (w 0x11542da415591ca 0x24c4518b9d109e 0x6c43a441ff8cba 0x1624131826505ca) (w 0x20441db84550a0e 0x207440d880f17ba 0x2af4472815503fe 0x15c01880f502ba)) (q (w 0x212a0aac129033a 0xb9451082d504f2 0x24ec35d41ff8362 0x7fe4be81ff04c2) (w 0xb5413c83b71049 0x6c437882e50a0e 0x89e1ab8385118a 0x1bf45df89650495))))) (q (q (q (q (w 0x9e42d9424b8a0e 0x6c444882e51442 0x77c1258261076e 0x31415482ab0512) (w 0x5740ff8073044e 0x554094805701ea 0x1a74343837883ff 0x1cc5df816914f6)) (q (w 0x21744218861076e 0x11540b688651052 0x19840ff845d08be 0x554094819d02ba) (w 0xc402b809f0b06 0x9e401981f482db 0x12cc0d882e5020e 0x77c1fb83fd015a))) (q (q (w 0x38c56182ab037e 0x250a019c4fb047e 0x206440883b7037a 0x5b440e880f17ba) (w 0x574018809f0066 0x554094819d01ea 0xb9413c8bb0815b 0x228c12081078362)) (q (w 0x3d40ae84550cba 0x2b4094819d00ae 0x13320b6c0ad0126 0x41c3a441bd84ca) (w 0x20442af8455037a 0x3d40b6881d1032 0x554094819d00ae 0xf7405b4107815a)))) (q (q (q (w 0xff40f1844b088a 0x261432e89a3111a 0x184194844882db 0x2da030c0e30556) (w 0x24041fe896f03c6 0x11c40b688171036 0x2b0c155829100c2 0x178408380e3130a)) (q (w 0x57411f8155015a 0x15c018867501ea 0x9e436940ad8252 0x28843cc82d5016f) (w 0x61c0c68bbb05ca 0x57402b80ad020f 0x8fc25b8104815b 0x2b419c41298062))) (q (q (w 0xb540fe824482ab 0x250a0b6c2e51442 0x214c039819d876e 0x6720f1c8ab113a) (w 0x207440c880f17ba 0x9220cec1e30cb2 0x6c449d816916ea 0xaa415581df02da)) (q (w 0x25944788357018a 0x1b7c0ce83bc82db 0x2b4094815502da 0x5b602b815d01ea) (w 0x326064844d073d 0xc411f809f02da 0x55407a80ad0252 0x2b4082412980ae))))))))) (q (q (q (q (q (q (q (q (w 0x32407a41298252 0x8fc05684b702aa 0x3260188057013e 0x214c08b84550d95) (w 0x196445587a110ce 0x1154507819c82db 0x20744078811076e 0x57404f80c902da)) (q (w 0x4a402b84b702aa 0x41411f8031015a 0x57402b8107015a 0x9c0a98674815b) (w 0x41e05683688193 0x11543da80610065 0x1863e3823f089a 0x197c04f803300a1))) (q (q (w 0x32422780611772 0x3d40ae80570062 0x2b408387ad0f7a 0xb545654033887a) (w 0x1460d882e505b2 0x2b402886c30065 0xce02b815d01ea 0xc455e864f0ef9)) (q (w 0x1a7a028c0010f0a 0xaa4149852b15fa 0xa3c1fa8325058a 0x186326878080af) (w 0x1e143c1805100ae 0xcc0008031047e 0xc8c00682ea80a3 0x1fcc33a82c50586)))) (q (q (q (w 0xfd40f5828f0552 0xc4019862900af 0x28dc09f84a2815b 0xc84377809f0b9a) (w 0x80417281030c92 0x19ac33a89b90552 0xa3c1fa8ad501ee 0xb1c0568031047e)) (q (w 0x89207ac03300a2 0x38c32287070846 0xa9c15582bb0206 0x74c15a867f05ca) (w 0x26dc02c89b90c06 0x41e0198031047e 0x41c01fc03f1169 0x146056805101ea))) (q (q (w 0xb0c16282b50da5 0x2b616389b705ca 0x63405682c70f45 0x1460198051030e) (w 0xb0c16283210ed1 0x8fc0308325051e 0x1e1431a80330062 0xca000c0510002)) (q (w 0x600084c1058e 0x19d4161854f0dc1 0x15fc030c28f07ea 0xcc55e80510c6a) (w 0x195437f40ad8062 0x2c6c4668acc81eb 0xe12083c9e30afe 0x17340d880c308aa))))) (q (q (q (q (w 0xc8417280c5013e 0x3dc33586750552 0x18d4018823f051e 0x416380ad00a2) (w 0x2b42cc41298066 0x16b20aac0330252 0x172a0aec0310252 0xae415d85a30ff6)) (q (w 0xdba0b6c1d10552 0x5b406280c308aa 0xc404f89e311ba 0x4a426582c700a2) (w 0xfcc01989b9015a 0x15fc0ae800102aa 0x244c12340018252 0x2b63cc86d280a3))) (q (q (w 0x126442b8b6d0de1 0x1b0a061c8a10ec6 0x4a60198001058e 0xb9416182c5016d) (w 0x4a40c682c70f32 0x2de0198001030e 0x2de05b82c90065 0xca094c26500a1)) (q (w 0x189a019c0b70b76 0x7d400180250292 0x3bc0df82ab07fa 0x2f6a05bc9a90852) (w 0x5760188155928a 0x5b63bf845710c9 0x1140c0868309b1 0xbf41818805024e)))) (q (q (q (w 0x188454084850182 0xb4c4d486430c92 0xaac077819f05ae 0x13c1eb8be4808b) (w 0xd3c40281270302 0xcd402284871522 0xebc018809f07c6 0x3ac15381d50406)) (q (w 0x13ec0fe82ab01de 0x67c53882e5040a 0x2f6c11f815d0066 0x20445d6880e808b) (w 0x228435988568183 0x304329876310d6 0x141c378898f075e 0x574018809f04c2))) (q (q (w 0x2da0cec045023e 0x20420d9c0ef0366 0x1164329876d08ae 0x11404f81b3033a) (w 0x8fc0188033075e 0x76432980c2833b 0x2da061c11f0182 0x2de47b828911c6)) (q (w 0x141c37b89270185 0x9840ce80b706be 0xcc01884fb013e 0x47c11f815d075e) (w 0x1165e68bdb008a 0x60c0938025063d 0x3bc4c280c382fe 0x3ac18f412780fe)))))) (q (q (q (q (q (w 0x772061c9a90186 0x30c17282d304f2 0x30e0d283731426 0xb8414482b711ed) (w 0x69411f82e504e6 0xc401980450186 0x1d603a8700808b 0x57618f81f31009)) (q (w 0x2f3203dc0eb00f5 0x7f41724045808a 0x1c4c01d40ff81fe 0x3fc49b403b821a) (w 0xc0401d848305ca 0xc7c144898105fa 0x26a415482ab004a 0x36c0bf81830096))) (q (q (w 0x120c084403b8346 0xa5414d82fd0602 0xaa4012831f024e 0x36c0bf81830096) (w 0x1fe0d1810b00fe 0x1fc172829f126d 0xee06d81a30076 0xbc417f84e30949)) (q (w 0xc7c0a482f30602 0x3645e689a90186 0x5fc0c1804b0076 0x13ec02281a301b6) (w 0xfc201dc0330062 0xff40a784190462 0x140fa839c808b 0x20244e385fe80ff)))) (q (q (q (w 0x15d434f84850606 0x133c16282a70cd6 0x1b843f580ef01b6 0x25141618a5311ea) (w 0x30e1478675127a 0x53a06cc207093d 0x173c55540ff89da 0x42e00783888213)) (q (w 0x2d22086c4290265 0xb245d841278ce6 0x1d627880748267 0x1daa097c1d3025d) (w 0x15d42fc41498bba 0x6763398a50829f 0x41a0d9c0271511 0x105449141078016))) (q (q (w 0x7ce182857283c7 0x2e820ffc53914c5 0x26dc33f42038316 0x8964db89ca840f) (w 0xa5a07dc18f01f5 0x4c08542278ff2 0x41e0838bcc8217 0x2df20f9c2fd03e5)) (q (w 0x74c297423183a6 0x92e2db84d28483 0xc401d80c30b59 0x9ce01984fb047e) (w 0xe4a08ac11510a9 0x13c45e428b8772 0xa6e18283e4852f 0x39c0bf80870305))))) (q (q (q (q (w 0x15411a85e0810f 0xcfc404831f146e 0x1994310848505fa 0x2b5431a869f00ae) (w 0xa3c16282c107ea 0x291c37040e78cea 0xb0c33a80e700c2 0x26a40b9816f0582)) (q (w 0x39e14781a30552 0x3ac072810716bd 0x13ec139823f01ce 0x8d6019803b0062) (w 0x61401281070119 0x39c0d2809f046a 0x9cc27d80330062 0x70a046c03b047e))) (q (q (w 0x15fa072c0eb01ca 0x13ec01880e7011a 0xcc01d8273047e 0x105c1848376811b) (w 0x278a083ca41080e 0x9cc073808d0276 0x13ec01880330076 0x340ae408d847e)) (q (w 0x3940e282c082bb 0x5fc50d8023052e 0x278c09d89e90302 0xcc01d808d01cb) (w 0x28dc19041858062 0x18418f80f7026e 0x26a456a828f1522 0x15c33582e48387)))) (q (q (q (w 0x8fc0c281c30c6a 0x23401d80330062 0x4ec4fa810c811b 0x2002086c0ef02e2) (w 0x1c842e583870956 0x68c27d857f058a 0x940e0804d009e 0x4342b084290216)) (q (w 0x3bc15582a9051a 0x1342f98206809b 0x3bc15482ab050a 0x9cc01d80330062) (w 0xec0188087011a 0x23d4019808d01de 0xcc01d808d01de 0x414026c2c90077))) (q (q (w 0x20740a38748810f 0x436132842a811b 0x207440c88210e92 0x22c404e889c8277) (w 0x1964343875f1156 0x8d628181858dee 0xd9413081850a0d 0xdc11a84b10956)) (q (w 0x8fc25b8abd0276 0x21c0c2c03b0062 0xd7c0d28187009a 0x8d627d80330346) (w 0x4d43e682d507fd 0x8d40b7804d006e 0x4d601d82d90066 0x304407898f11dd))))))) (q (q (q (q (q (q (w 0xd7c06d8098846b 0xffa04cc2e5089a 0xb9402682d91366 0x4d601d813505aa) (w 0x5760ee828702b9 0x1d7c44e86b310a5 0x263c06083bd0cb2 0x98422685070de2)) (q (w 0x21c55e809f08de 0xcc018823f034a 0xec09a8027009a 0x7f40ae810e8183) (w 0xb9416a82d9087e 0x61c060415d936e 0x8fc026813502ba 0x2262026c03b0066))) (q (q (w 0x2ecc3ad88a3021a 0x61c060c13b0cba 0xd7c01d82c9034a 0x43627d80330346) (w 0x1d24407806d0515 0x213c036897e826b 0xd4409a865d0eb6 0x10b418f83e900c6)) (q (w 0x25644d1809313d2 0x3ac28386f1131e 0x984062817302de 0x4340f588e50556) (w 0x61c11f81d10452 0xc416481a5033e 0x13ec0d1835f0076 0x4cc02680331352)))) (q (q (q (w 0x99404640638076 0x1d22046c749103a 0xee40e7410d846a 0x2ecc049875b109e) (w 0x24f41cc810d0cba 0xc416481a5030e 0xcc0d1835f0076 0x5a031c06309f6)) (q (w 0x157c4a183170486 0x1d2c3a187590e9e 0x5e13087510eba 0x43644d86b310a1) (w 0x576432809d10c1 0xbc2d18209175d 0x25c1a881df0416 0x1b41c98249048e))) (q (q (w 0x51c426855d0b4e 0x259404e81bd04ca 0x1bc44c786fd0cfa 0xb8c28386f70d0e) (w 0x45400b815d021a 0x197c4c788c30d0e 0x98428386f10dee 0x2af404f89450276)) (q (w 0x13ec1af80630b06 0x68c0d281870c02 0xec02680310592 0x162c295402f8066) (w 0x104445f83d30e32 0xbc195861f00c7 0x19d401984fb0346 0xbe018803b009a))))) (q (q (q (q (w 0x30601d82c90181 0x206c04685870269 0xd6435586ac811b 0xdd418c81bb041e) (w 0xe4c1ca8249048e 0x15940a3813580da 0x228c42781bd04ca 0x123c046865d0eb6)) (q (w 0x263c4d18bb30126 0x141c37e86f112ca 0x30429d88e504c2 0x236018803b0592) (w 0x29c408f81fd17ad 0x234060c2db05ca 0xec01784fb0132 0x23611f80310066))) (q (q (w 0x23416c89291721 0xec01782c905aa 0xb645158b90811b 0xbc16a82c9011a) (w 0x159409a408d8076 0x2740de8147109a 0x5c0ae810d04ca 0x230c343865f022a)) (q (w 0x1bc437b8965131e 0x98409d85070dfa 0xb242c186010182 0x251404c8abd013e) (w 0xec017804d011a 0x8fc27d80310066 0xba403a831e802f 0x77436a807f0cbe)))) (q (q (q (w 0x5c03d82d91456 0x8fc0468abd0592 0xbc16a80310066 0xcac13e40178076) (w 0x9c4db82e502a6 0x13433a802f002e 0x5e01d803109f6 0x268a017c65f1439)) (q (w 0x136580841907fa 0xb240d180ef0a56 0xc404384fb0066 0x2e9203ac03b002e) (w 0x1d416a82ab03d6 0x5c01982c901de 0x258404140758076 0xb541648187030a))) (q (q (w 0x1d401980ef034a 0xb2425c803b002e 0x3bc03a8031157a 0x8fc01d80170066) (w 0xff432f819a80f7 0x259415581bf03be 0x1fe13085070dfa 0x1161fe80450e45)) (q (w 0x72203fc07f0275 0x1ec022807f005e 0x27c55e86750592 0xec01884fb00ea) (w 0x6940c3801701de 0x6fa017c0330346 0x4c203ac2a9074a 0x14ac02682c90732)))))) (q (q (q (q (q (w 0xb244a281a309f6 0x5c01980ef005e 0xbc49e80310076 0xe8433a402f8062) (w 0x2e42b087150896 0xa54002800b016a 0xaa4214810b0592 0x1360d282d501de)) (q (w 0x13433a832b0915 0x68c01780270556 0xec01884fb047e 0xbe019801701de) (w 0x12c50380251301 0x136077817f0306 0xc40198017005e 0x16a43c78846802f))) (q (q (w 0x1cbc3438a7d1296 0x222446388810c6e 0x1ee3278882805f 0x22e43aa802f157a) (w 0x22244458617047e 0x216c1ae8887034a 0x22140d480170346 0xf02017c1a9002e)) (q (w 0x17b430d86190562 0x1fe31b863d0bd2 0x39c041c6531029 0x6a4445823f005e) (w 0x1934443402f802e 0x2360d480879116 0x30c4ab4099802e 0x8fc0178099128a)))) (q (q (q (w 0x2052017c0170352 0x27616480998cb2 0x17b4060c8ed1285 0x2204463810b80da) (w 0x27c55e8847144a 0x8fc45c865d1106 0x1974441410d8eaa 0x4344428945022b)) (q (w 0x216c01782c9102a 0xbe00b81a9034a 0x1492086c017010d 0x1f243c287fd1276) (w 0x15fc3268a77157a 0x2af452d807e8263 0x1a745a388cb0d0e 0x994066816b0d36))) (q (q (w 0x1f943c088ab00d2 0x1f1441c88b30ebe 0x16c435407f8262 0x1fe01f807f00b7) (w 0x116c3c0864d0f09 0xfc03f805b0263 0x4d61e586b080ff 0x1a429283110ffa)) (q (w 0x24f43e487630f0a 0x1fc4f1857f0c9a 0xc5c09a88528277 0x278c2bf893d113a) (w 0x1e0403485250622 0x1fc09d87c50ebe 0x6d401f805b0262 0xbc0c3810d036e))))) (q (q (q (q (w 0x194c163881480b7 0x194c14988148263 0x16c017823f1116 0x22e44d74135802e) (w 0x251406281df110a 0x1a5c44182a9054e 0x6c43aa80690c9e 0x8fc3dc888b026a)) (q (w 0x4d60178187002e 0x19d43db81511591 0x19445e9896315f6 0x14aa09dc23f0f92) (w 0xb0c14786e100c2 0xc5c407414797b6 0x1ff432982931032 0x5ac34d8953085e))) (q (q (w 0x51c2ea8a771276 0x10220a3c675047e 0x3343c286530526 0x22d422d878482a3) (w 0x51c14983270ca6 0x6d409d823f02a2 0xbc02d8135036e 0xa4c408413b830e)) (q (w 0x8fc09d886b0ca6 0x4d40da805b005e 0xb2432c87ac80b7 0x4d601787c500b6) (w 0x2ee209dc4c90081 0x51e02d802f0592 0x242c060c0c11295 0x1f0c3d9893b0abe)))) (q (q (q (w 0x251453b87bf15d6 0x1d0409a81470042 0x1ed43dc87c7036e 0x16a010c02f002e) (w 0x51e08281358592 0x5c44381350131 0x1d7c32c87488133 0x2064590842c82a7)) (q (w 0x19641938821103a 0xfa4223885282bb 0x296c50682651296 0x1a1c0ae88b11156) (w 0x1a6c34e88cb12a6 0x1a401b80cd02d6 0xdc26481530f4e 0x4d425b8abd077a))) (q (q (w 0x51c04c81b7036a 0x8402d8187047e 0x220c55e88808133 0x220c1648280826b) (w 0x1dda0a3c01700b6 0x57642d835f0a4a 0x28943cb81170a85 0x5740d881ab0eaa)) (q (w 0xb240398317102a 0x27c09a8885108e 0x216c0a38583128a 0x16c0108187002e) (w 0x283454c89e6828f 0x5fe360877c82bb 0x12a425282911509 0x1a454c41838c26)))))))) (q (q (q (q (q (w 0x61622d89e702ba 0x71c05a80af0559 0x1b9c029852b0a9e 0xfa425484a50306) (w 0x2ecc264817f030a 0x19d416480931346 0x1d2432f8752837b 0x203c24b8b9e839f)) (q (w 0x83e3c68813103a 0x2114132878b1295 0x83c32f887710e6 0x165c0c1420f839e) (w 0xfa410784c9094a 0x227c18b8854841f 0x1a1c10781850862 0xd5c34d869d12a6))) (q (q (w 0xc5c47e4185819a 0x1db43bf8771022e 0x6143b2873d0ef6 0x83e13283b4830b) (w 0x2184421869d0abe 0x21a43a883c510ca 0x2af453b82c9030a 0x6dc0da81bd128a)) (q (w 0x26433a8147035e 0x16c01781870042 0xbe326888a8043 0x5c443809d0219) (w 0xa4c06180e680b7 0xaa4162869f0206 0x222c041828f07ea 0x5c010805b047e)))) (q (q (q (w 0x187c0b180628133 0x16c04c80c90cea 0x2aba02dc021136e 0x252c2f487b30b52) (w 0x18e3e4874115d6 0x5f41f084230a29 0x15fc06b85c113fe 0xa34079800913c6)) (q (w 0x8042bc82a70556 0x8fc02c8a790c06 0x8432581b7136e 0x18a45e6805b0352) (w 0x26623a857080b3 0xfb204ec2c900b1 0x41401b80d7129a 0x199423d85110cda))) (q (q (w 0x26dc04e843f08de 0x16c010802705aa 0x41202cc23f00b2 0x16602c8abd013a) (w 0x17b43a483bb101d 0x12bc1a883970d9e 0x5f432486090aba 0x2437384c713fe)) (q (w 0xa9c155829101e6 0x6bc4db89af03be 0x1a1c1498be5128a 0x5440b5869d124e) (w 0x24ec0c3823f0c96 0x6a40db8021013e 0x994457409d80b6 0x30e3f886530ec6))))) (q (w 0x384061809d03b1 0xa4c0db8bdb128a 0x16c32581a900b2 0xa4c15b823f0042) (w 0x16c32581a900b2 0x4ec23f0042 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,9297870635220206878751),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(11,794671),(12,1425454),(15,123160269013145),(16,1117014767741181999),(18,1171591),(19,16980582641),(23,138553498427488),(24,14966071343),(25,10603995183),(26,5801348568476083368658189708288032),(27,16242131130),(29,16912228399),(31,138555110080632),(32,9003105606939157643476),(33,981883686357368957),(34,2765623198793897731588261419991804979512017046),(36,1058466322915647630),(38,122060220399775),(40,14508844018487257410519054),(43,1094501717943738488),(44,1089993169976959023),(45,1008928376684290095),(46,103367622207080622914215958),(48,9298276039463368638651),(49,61149599567609708379046173292934586398),(51,810742502202146832),(56,711652313672720417),(58,599232500440074650137828688022),(60,1139543212648317098),(61,128657893859424),(62,14206428078128464511811598),(63,2810231495336859294727958683534028262770860064),(64,76168193357941247314985006),(65,123157785583712),(66,932341341543014539),(67,138554707279968),(70,1135040157810155616),(71,1089973376486023328),(72,71939794188743398680805580),(73,128657223270486),(74,9187573055923462799573),(76,616566986015765835073474797762),(78,1135029166250663983),(79,15772401871),(80,73148203431966121018425546),(82,1013431976244936864),(83,8707921672963121168558),(84,138553901662310),(85,72543850995425226544849040),(86,810742502202245148),(91,41875611062278058739674275438291837084),(93,1099011914909573335),(95,623995230529713286376856977553),(96,2292169807873860065880149244125198),(103,136904701624501),(104,601710194387062244390360170690),(105,136905573966035),(106,138553499271264),(108,128103306305670),(110,596756016009306079611418329248),(112,138550948642846),(114,76171255859770091000561823),(118,981870484633411611),(122,1053922586415644787),(123,1094501165839007912),(125,1072082975572320985181528924174),(127,1094495120471548039),(128,119859250921496),(130,16242262202),(131,4908922547125553426963671872061578),(132,132506655146153),(133,2292169807873860065880149244370961),(134,138554707279919),(135,8929260061856380600488),(137,16241868966),(138,128657893621819),(143,702645114417979425),(145,51683312953622706023219214),(146,1135041812513890484),(147,122607359090823),(148,279788655306547048443858264078),(149,1008905284121591904),(151,1135044011537260713),(152,123155839426656),(153,16980459688),(154,1008928369436049504),(156,604188189753699371069014761611),(157,626471413319534468527132688596),(160,1135009370477772934),(161,123157785346139),(162,4422065477593258662771390460035211),(164,127006613569711),(165,133056142196905),(167,1121528814004224177),(169,133053390389264),(170,138554640154810),(171,119860593377358),(174,253196003856062613691198069545271805812750),(175,73450729827583533195182110),(176,1094507216642916530),(178,2170443156859309796560849382588430),(182,8855401009271242760281),(190,9187577552375861838018),(191,128655343943704),(193,4929185149688613447311567464153244),(201,76171514204273412018749620),(204,16912957531),(205,747788327321254800621033611302),(206,1004409381344108710),(208,1139543212648366256),(211,76473561164708137047490754),(217,136905439977641),(221,1324114368224616454),(223,8486502191235264528534),(224,873790146729820294),(225,76171477315278965736587423),(226,873796743799586950),(227,124804368777350),(228,9150422813660022513722),(229,14647165183078376472610),(230,133057082015930),(231,119859250855952),(236,138552827920470),(238,107214464712872),(240,9298280532064926507167),(241,72543851211627149206864016),(246,3579078225696647274521),(249,75264524673636264870224048),(250,1035923583082487942),(252,1661876646850379798),(253,29319845686869884500394006),(255,626471715551038917278556504230),(257,34156102417216046910119953),(259,76171514204273412018700455),(263,15680241426590918369297),(265,124808999395466),(268,12147998750),(269,1085496717980688557),(270,68914970576230088600330374),(273,8781708621766947094667),(274,76171514204273412018692263),(275,623997044324505297010971508908),(277,1053937981860438154),(278,1053944578930204810),(280,1139547609419432105),(284,130307833077937),(286,73450656238788712510881960),(288,1139547610426065065),(290,810746350761476216),(293,626468692609219500911581560987),(304,1080977169931051089),(308,8892402596458196713614),(315,133056410927290),(318,9335174031211019157681),(320,123157785436256),(321,119310837670039),(325,12322861933837510909966),(329,73450434859830585677037720),(330,1089973376486105234),(333,1008923428546789520),(346,1135044007845830825),(347,138553969066170),(357,9335079424827954888843),(358,8412557564211637756058),(360,9298244509318174679241),(366,16712007861),(367,626472924476817990714052501698),(371,1135026964945797288),(372,981883686357368922),(373,116009685147786),(374,125903880405126),(379,128658297012326),(380,119861331779735),(381,1094496769738989715),(393,16242262243),(398,8781713157803979694219),(399,106662426919046),(400,9298276039463569604777),(403,9150422813659485626426),(406,16174669984),(407,16175055023),(408,1035941177416278150),(409,616563661100750440629039333570),(411,139102851940382),(413,16913219741),(414,1094495120404390089),(416,1094502817254269129),(427,5801279234161443803717103689916438),(431,1117015867252736089),(438,1058469622188753101),(445,8265082710607321956496),(449,11745435808),(453,138553432072378),(456,9187564044322335940742),(459,827016490278240978391219650574),(460,16175055055),(461,72241509049238551336198351),(467,134704335896755),(468,4868367632043137990955483775762574),(469,34155991763780352463994912),(470,9335174031210213769384),(472,70428415436174596618125454),(483,34155069322960886986653713),(484,1080981022584717456),(486,72241988714127912647483602),(487,1013428126947156118),(488,11946827945),(489,626472924476808986263375126680),(490,40213812376413816909377341111314006216),(492,9298163401634934923350),(493,132506923573467),(495,11342684305),(497,1080987069898670224),(499,76473450479738993033724076),(501,5132066196407620016681475903127746),(503,601709892007997355497274810502),(504,133605831155925),(505,11342651527),(506,16308986022),(509,7896134288640320413774),(511,1089973376486047912),(512,16443154598),(513,1135044011537268886),(514,8966135553199758000274),(515,1089988771796639890),(516,7896044219949998620695),(517,9335174031210079535255),(519,1139536062131364008),(521,9298253486826655629468),(525,576949579732942313738684973250),(528,133056611729438),(530,8634085116382599127127),(533,299615645461932316529529192465),(537,8929233021562488823895),(540,8043618117555973234715),(541,1071953480082833547),(543,133053390684326),(545,15772401839),(552,1062978716488294539),(553,8265136760399987286172),(561,4665511348960878666577369881968834),(562,9187505488733838868674),(563,8191340772507713200275),(566,68917073748282960992862402),(575,136905574064281),(581,9335174031211019157671),(584,126458467762235),(586,131957100331120),(588,7140032177226189398194071995605024),(590,8597191663976556691608),(595,1013430877135913114),(602,1080982122230399088),(605,16040878255),(607,16443654365),(610,1080992019110232231),(613,16242229475),(614,34155991763778151360233489),(615,1121522763603230888),(616,623997044324487282064988283088),(618,16308985879),(622,1135030266232520860),(635,9298086840441269624910),(638,1080963428250927248),(639,1094495120471548102),(640,1008885483583037465),(654,1728659),(656,76472970819351584162988192),(658,26599578080260235488075790),(659,9335169527061367455956),(660,8781677102616936833192),(661,15705358563),(662,126458468450406),(664,11812462737),(666,123159933567072),(670,86441406047601588206510097),(672,255042247670909129261354000398),(673,24181431293125797785845777),(676,133056410632361),(681,130857454854339),(689,8191340772507713495179),(692,8966203109391379841192),(696,136905372786904),(699,1135040159085330600),(701,255042247670909137507758366745),(702,1080992019110232232),(703,16913416426),(710,9187505488733100589209),(714,76170591776981236353024093),(717,119859250970654),(722,711654513232846881),(725,1080962878159519856),(726,138554707419358),(727,1026942225639678146),(729,1026919683100868776),(733,12550651934),(734,1139536614840287388),(738,1135039063399415980),(739,1080994218401956012),(740,1085498367919390893),(741,1135039063399170220),(760,138549069045790),(770,1135009372759752872),(782,72241730450702581410390176),(788,138554707337438),(789,225322920576877649162462814225),(793,1026940026280878283),(797,138554707411056),(800,16711983320),(805,16711950489),(817,10551947455322220896270),(818,1121530463741853863),(819,9335065928871204012091),(821,1094501165839032494),(827,14351864145614343323654),(828,9335079445721024839833),(830,3547409),(834,4340945734233459909459250740641806),(835,3481969),(840,3547421),(841,123159933067360),(843,123157315821664),(847,1121529912374952103),(849,2028404384168011861222355525255174),(850,3186983),(851,68916963058810219499421850),(852,1089970077414260850),(858,3481903),(860,34155991687194967395319822),(863,1135044011537268916),(865,711654512695975969),(866,623997044361407791259610415304),(867,1089951383434608754),(868,136355885252795),(870,3187019),(874,837768498281513018),(875,9335174029561080225960),(876,1657454962584191024),(877,9335124487216131956941),(878,10551893412126692425745),(880,9298276039463032750258),(882,1076485117055426698),(883,837756402579759239),(884,70729023428980979499384970),(885,1458311),(886,75264044959202359117365417),(892,873796744135131270),(895,1053922586415644778),(897,1094495120404332698),(900,1053953925718573227),(903,24181431311148993462222862),(908,1139547611231781084),(912,1090000867967975594),(914,129208120254683),(915,16645005533),(917,1094498968963571890),(922,138554908754132),(924,68008940262778372371365946),(925,977398780709625990),(948,810742502202212376),(951,1080963428049485968),(956,1053941280395296874),(964,39549157744366023161490262293113553030),(967,1008928376214077536),(981,131953878605936),(983,138554572750960),(989,1071985919300157646),(997,23878056036510077672480790),(999,837749804301860922),(1001,927821796849270862),(1005,981864992377716826),(1006,1008886590141939808),(1007,8892402621749313249456),(1009,8633918497494601515146),(1011,133605831188693),(1013,133605831123122),(1014,1135006073687965820),(1015,73148498426724169733521542),(1016,8855274904080005603375),(1017,1876088),(1018,136905507012789),(1023,74962293209725405033259175),(1025,139104933011688),(1028,16711819465),(1029,8781690634855624401031),(1045,138553096011792),(1049,1657454969026912304),(1061,927840490828922958),(1098,1116991675178483832),(1115,1121530463741403303),(1116,8264925050529462878257),(1117,13429788191944845393964),(1118,4908892835657731691631724427624587),(1119,9187577550176570228888),(1121,3383655),(1122,3383583),(1123,9150621011627119288416),(1125,3449209),(1127,1094503917638443206),(1129,299615645461932312132019552281),(1134,8670956114573656211590),(1135,9298280542513910939817),(1136,123709555318943),(1137,1135009372759728284),(1138,15503966415),(1139,138550948733084),(1140,8966117539901095993546),(1141,1121520017039089872),(1144,3547423),(1145,1058448728514674830),(1146,16308986006),(1151,130857723322563),(1155,1121530463741403286),(1156,127005405601958),(1157,5940563222603443593246),(1158,133605831172243),(1159,9298276032309361516649),(1162,1139543212648366288),(1166,10537107514),(1170,3514721),(1171,3481935),(1172,16174620832),(1176,626472924476854024459007885506),(1177,138553096355898),(1180,1135009372759654556),(1181,927828394320977935),(1182,16175128798),(1183,136905506881749),(1184,9335079445721964413122),(1185,12322888959833724805134),(1186,16175161566),(1187,76472860107331154563776590),(1189,13577312602188029493265),(1190,122060556427459),(1191,16980418780),(1192,626465670036407043956284080288),(1193,3449175),(1194,12654610566797003505678),(1195,128657894359136),(1196,3383639),(1197,1950076232918024206),(1198,15101190319),(1199,3023135),(1201,138550478880798),(1203,1121530462735163553),(1204,1508754259519782934),(1205,783706608773414958),(1206,8781442908839042203787),(1207,9335079443522806939842),(1209,127008895279279),(1210,2089306092920087586909012038434833),(1211,309519165923820841466545766479),(1212,139104933011672),(1217,8781708627814328426662),(1219,71939794188743396533059756),(1220,1139547611231699122),(1221,8929296117045168758982),(1222,15503990991),(1223,3383631),(1225,614091105974102072920221810888),(1226,2744607),(1229,1482918),(1230,130857387450534),(1231,131406941790383),(1233,15705260218),(1234,8855491124152126521518),(1235,34155069322960336895287313),(1236,16308756627),(1238,16309330130),(1239,14508844000472858901004302),(1240,596759038323859595591840751777),(1242,130853629141134),(1243,2040037),(1246,12322934001327489499150),(1247,130857655943341),(1249,1080987070167130256),(1251,1135037413930401964),(1252,1026919682966675591),(1255,8191340772505632850059),(1256,8670987630975357599883),(1258,123159932829755),(1259,783713756471443502),(1261,626466576841461225469628711106),(1262,68915929865480813361356946),(1263,139104060407989),(1264,130853629173902),(1265,16913416410),(1266,136905574195431),(1267,26599578134303431016529945),(1268,122060489121946),(1269,1067475172176052429),(1270,873794545648812170),(1271,1026919682631098536),(1273,810742502202261534),(1275,1008928918520578107),(1277,76171219038350535755694252),(1278,9298280528218313679027),(1279,9187505493132019597506),(1280,8412728729038447247554),(1282,136903694622889),(1284,134156727763125),(1285,8966189605742276296870),(1286,36573216146123571549315086),(1288,8892357587952331268290),(1291,623989790068521253647527706780),(1292,74961702850856956909060248),(1295,133603213525146),(1296,1417376),(1297,1013431976714641568),(1298,8265069165717538734161),(1300,15503966383),(1301,11342708881),(1307,1094503914617913483),(1311,26599578134303431016529942),(1317,806231205188165770),(1319,133605831098555),(1321,16175194339),(1322,1099011915513651410),(1324,76171182144862937689718954),(1325,9150675058121249792105),(1326,1693488165703065688),(1327,1135028616763613340),(1330,29319698144468883111936022),(1331,8412728726838417309849),(1336,1080959579356135568),(1337,5756068777307792465944),(1338,8781677098768713244814),(1339,15772426447),(1341,12987016787981905813536),(1343,134156727894203),(1345,136905372786861),(1347,9187550532425552830630),(1349,139104932790485),(1350,136905372426419),(1351,16309305491),(1352,138555110088899),(1355,1035925232752582790),(1359,842261101852893214),(1360,13577312604388730871887),(1361,111225640025575109828149265),(1362,41875550227429857472329841547200905355),(1363,124806650757288),(1364,1026923531391565992),(1366,134156727763131),(1368,8412526040113757872262),(1369,569519521424225367597751271618),(1371,1135041812513841332),(1372,136905506832565),(1373,8929151952371149840465),(1374,15772475614),(1375,8781677102616936833191),(1376,136903694917843),(1377,14429864089),(1378,136905574064343),(1379,5111783788315420822729688700616904),(1380,126455783997608),(1383,1026923531391606929),(1384,842270998262898835),(1385,12550750355),(1386,16308985991),(1388,1026923530921771158),(1389,136904701575337),(1390,1026923530921762951),(1391,1089973376486072489),(1392,616562149648323484972597002374),(1393,136905506963637),(1395,75263934283211826116313222),(1396,1135041810500378803),(1397,8855148803289835233310),(1398,136905506881717),(1401,14429864083),(1402,1040456870798917782),(1403,1085498367919333552),(1407,1094504467595583690),(1408,1139544311555875029),(1409,1013431976445943961),(1410,139104530219189),(1411,133605830910133),(1412,11745435798),(1413,9335169524304802873450),(1418,827043686533867342118183862342),(1419,128656686399566),(1421,8670969634721742938251),(1423,86446239585456102966550542),(1425,136901278662824),(1426,138553498951776),(1427,102265051389980),(1430,16913350874),(1431,8412589094907258699944),(1432,125356406571176),(1433,123705729695886),(1441,1139543212648169648),(1442,1089998668676251814),(1446,8264983603373677715552),(1447,136905439813848),(1450,133056612122702),(1452,125356876390568),(1456,71335294353921087464898728),(1461,8855419025868774957083),(1464,16913219643),(1469,138554706624528),(1473,133605092663449),(1477,138554573013104),(1480,1053944579467083944),(1482,133056612188246),(1485,10551803340134145040398),(1492,1139543212580880544),(1495,16980402344),(1497,136355146842232),(1500,128655343992862),(1504,8782877617357913024862267493269518),(1506,16309305525),(1507,138555109081147),(1508,138555109621880),(1510,16913416378),(1512,138553498845280),(1514,8264983617120123404384),(1517,16913350842),(1518,7600896314764337471503),(1521,8855364976073895190575),(1522,16913219770),(1528,138552290164795),(1534,138553498271803),(1535,138553499009120)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1314897 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12ac1f4811113cd 0x5fc4d1809313d6 0x30e2e3837f1772 0x27fc064c2f30c19) (w 0x8ec06185b70b16 0x187c22685110ce2 0x274013867512f2 0x61c11f80590526)) (q (w 0x6a4010864b136e 0x195c436402180b6 0x146c052848880b3 0x204202dca1907c2) (w 0xb0c2bb409d864e 0x30e51582c5014b 0x35e01080e51799 0x1d9a072c18f0e7d))) (q (q (w 0x6243d240e794e6 0x1fc073864d0f92 0x30c08680d7058e 0x63c03f40c38042) (w 0x1fe3e287810ebe 0x28ac16282c30d51 0x35c01080c300fe 0x18cc050407f821a)) (q (w 0x193442040c38a32 0x11f423b80c308da 0xb142bb81d51606 0x11b406140d78586) (w 0x1aa4581847d08ee 0xb0c06b88931076 0x84086807f058a 0x39203fcbcd13c6)))) (q (q (q (w 0x2f32061c0e70312 0x24a41728237014a 0x2cba03fc07f0042 0xb0c15a81dd048a) (w 0x29611b89b70c6a 0x35e0e982050d7d 0x10fc00380110439 0x33c56440e585c2)) (q (w 0x29453880e50532 0xb9406b89b7046e 0x33e03f823f0042 0xa64150814f0c85) (w 0x1afc2b3810e81cb 0x29406b80cf01ca 0x8411f807f05ca 0xb54164808e80ff))) (q (q (w 0xb641ff802100fe 0x1fe03f82d50592 0x19aa047c3bb1285 0x1fc5ed80cf80c2) (w 0xeec0604147847e 0x203c2af80c180da 0x208440e87491032 0x30442b41519022)) (q (w 0x21ac3b1890f1142 0x8451581510ca6 0x33c0a38abd013e 0x306131823f00fe) (w 0x5440608653115d 0x33c13180211456 0x51c55e809f047e 0xa2430240c180fe))))) (q (q (q (q (w 0x51c55e80c11592 0x1fc11f8237019e 0x552060c02105ca 0x30401089290ad2) (w 0x1df2060c23f00fe 0x1020a3c86308b6 0xc3c51184c90e4e 0x5562908a1907e2)) (q (w 0xe3c330880d0e72 0x20d433c815482c7 0x14ac2f081630cba 0x268a0aac2c9047e) (w 0x58e02d8a230992 0x187430589db1025 0x2ee426b85570406 0x11dc533847d0e76))) (q (q (w 0x58c58183f30156 0x206c3a4878d101e 0xb6c515823f101a 0x5544728495040a) (w 0xa9c00b82c912ae 0x19d40ea82e503fa 0x58e03f80c10042 0xf240d3860912a1)) (q (w 0x146428b8a230472 0x197441a89a30992 0x19d40aa88e502c6 0xa9c4ab8a2b03aa) (w 0xb2403f82e503fa 0x4cc00b80210182 0x42c3aa41338182 0x4d44638847144a)))) (q (q (q (w 0x252a085c85b110a 0x116c2af831703f2 0x21ec43b8873108a 0x73c080865f10b2) (w 0x54402d8a230992 0x62c08b897480b7 0x166c3ca894710e6 0x55633381cf0cbe)) (q (w 0x276c1f0860b0495 0x23742538519129a 0x113423e81550992 0x16c58183f30156) (w 0xaac14880c50216 0x98c0fe8151054e 0x75451582e505b6 0x160c010801703a2))) (q (q (w 0x4cc55e809f0592 0x16e11f80c100fe 0x14e4186813b129d 0x1c9c30e85a28157) (w 0x16cc3f5860f0cda 0x2ebc09580ab13de 0x5c099805b05b2 0x30416a807f0cea)) (q (w 0x132406e405b8042 0x16cc00887eb080a 0x294c09581dd0156 0xb5402d82d91252) (w 0x8400b80c10cea 0x4644aa401180fe 0x7942ec89828043 0x204422a881480b7)))))) (q (q (q (q (q (w 0x64221857e80ff 0x110c00c40c18022 0x42e0f8890881bb 0x4ce12f81730549) (w 0x6209dc32f0031 0xb0c3704151865a 0xa3c00c84bb02ab 0x110c5ed41638cea)) (q (w 0x222c22a886a830b 0x7e60c28018837b 0x306060801102c6 0x2b220b1c26f05c9) (w 0x19d414785d30642 0xb142d9421d928a 0x3bc27e8bd48453 0x18f211ac1a50352))) (q (q (w 0x232c0b5809701f2 0x1c5c478867d01f6 0x3e61dd894b0e3e 0x1f143af8a5b10a6) (w 0x3e442b40fb8f02 0x1e1448787c90ec6 0xfe01f80fb0c9a 0x3ee0db893b0c76)) (q (w 0x27c0c38235010e 0x98c00b80c10afe 0x2a940c78014846b 0xa344b180f101ce) (w 0xaac01f82b90576 0x28ac0fe893b054e 0x4344f1863b0aee 0x13451082c3058e)))) (q (q (q (w 0x27c2658263046a 0x43201fc0c10afe 0x2dea07dc18701f6 0x21c0db863b04ca) (w 0xfc172808d01f6 0xfe00b857f013e 0x1f1c3df855f00c5 0x3f431b40638f86)) (q (w 0x19f446580970c72 0xeec4a5871f0e2e 0xfe01f8018811b 0x25e147852b02a9) (w 0x26bc5c582651055 0x24ec5e0871f00c6 0x61c00b80d5036e 0x28dc088813f0032))) (q (q (w 0x7040ef82e5018a 0x33c0e18af30552 0x25c04f8ad507ea 0xfc33a828f1522) (w 0x157c046403f8182 0x23608c816480c7 0x14ac2bf828f02a9 0x15fa01fc03f0886)) (q (w 0x30401f8ac3051e 0xf3c0868018812f 0xaac0fe81f5005a 0x404340cf81c6) (w 0x68c0da85bb0032 0x110c06782e5030e 0xfc561828f012e 0x7f408740018182))))) (q (q (q (q (w 0xb5c095403f887e 0x33e0008bda812f 0xd5a06ac0011799 0x1c7c0df88f1018a) (w 0x1fc45f2894b07fa 0x20740c381b70e92 0x5c40a87ad101e 0x1dbc17040fb8032)) (q (w 0x2fe22180bf1442 0x207440c855f01f5 0x27c05b80bf0ca6 0x406080d50886) (w 0x83c34e40d5819e 0x45c0db81690ec6 0x5c3e480731116 0x6405b8857030e))) (q (q (w 0x2f34221809f017e 0x22bc48788230f4a 0x33c00080c101aa 0x2fe0e98ade816f) (w 0x35600b81af0261 0x252c0c7895b0e3d 0xaac3a480fb818a 0x2f742af81fd04f2)) (q (w 0x1db436a880f0f5a 0x289207ec2631032 0x3f2086c12b04f2 0xb4c02680190ca6) (w 0xb41e7413185ca 0xaac0fe81f50256 0x4c43d5402d81c6 0xb9451082d3005a)))) (q (q (q (w 0x2dc00c801701aa 0x33c22180c1013e 0x3ec3b140d58002 0x7f413c87850556) (w 0x98c03987ed005a 0xb9451087c905a6 0x5c44581af009a 0x354457890f10ae)) (q (w 0x2dc221809f0032 0x45e480cf0182 0xada05bc6290003 0x600080b700c2) (w 0x1ee2030c26b0291 0x16b400040b7802e 0x251410e8bda8183 0x449e80010182))) (q (q (w 0x414060c2c90003 0x205432c8886819f 0x145438f883281ab 0x10d45e0852704ca) (w 0x129408881e3096a 0x54c26488dd0956 0x3540db893b006e 0x3bc07880e903be)) (q (w 0x61c03a8113021e 0x44067809f002e 0x416a80c10032 0x1d401f82e480eb) (w 0xfe060800105aa 0x2b2203ac4c90305 0xff403a40fb87a2 0x1d0403187b280eb))))))) (q (q (q (q (q (q (w 0x1f0c3e387bf0ece 0x255a031c93b15d6 0x268a087c0170352 0x5564ab813180ea) (w 0x4400b852b021e 0x11429a410f8032 0x5c07781a90346 0xe405140458022)) (q (w 0x276c0258047067a 0x6e43ee88dd0e06 0x6fc07180f101d2 0x4ac32f886d07fa) (w 0xe643f88151062 0x1d24407855f01f1 0x20643b687ad0fe2 0x11e49d8821103a))) (q (q (w 0x132403a858b0ce1 0x12e03186150b36 0x21dc42282651545 0x1a1c32f81cf10f6) (w 0x1d2031cb1f0d3a 0x3a61fe84c9079a 0x3a449d80630095 0x27c0238491008e)) (q (w 0x6dc023c67501d2 0x27c0228039036a 0xb5416c82e3021e 0x4400b818705b6) (w 0xfc33a80c10032 0xb6c0aa40398002 0x640088017009a 0xfc29580010182)))) (q (q (q (w 0x257c36e40458072 0x45c28085ed0eaa 0x1ddc08688c704f2 0x211c3dc812b0f2e) (w 0x12e1318815110a 0x18e41080fd1039 0x11c13c865f05d1 0x18c16d804b01d2)) (q (w 0x19d45108017005a 0x11404f804d05ca 0x401c82d5007e 0x11606080190022) (w 0x39c3c381950e81 0x62405640478186 0x11c13c815f0ed2 0x288416d802d008a))) (q (q (w 0xb5400b804d05ca 0x6400880010072 0x270c050402d807e 0x2241b280490752) (w 0x10ac40c40398bb2 0x133201fc821103a 0xfc32c88ab14b6 0x203c32c8852807f)) (q (w 0x2e425783510516 0x4cc0328171052a 0xb541ff81e5136a 0x1bc44c7803f04c6) (w 0xe4130850702a6 0x33c2ec82d9006e 0x6940d1835f0002 0x30401681870352))))) (q (q (q (q (w 0xe606081a901aa 0xb54172826b07fd 0x416c80c10072 0xfa44e74039805a) (w 0x10b44f48259063e 0x3140b7817301d6 0x9ac0f289590556 0x24c4d18b910de2)) (q (w 0x6940c382610a0e 0x6a40d1835f12ae 0x177c4d482d90182 0x110c2958b050cea) (w 0xfe0008039005a 0x14e4186813913d9 0x94c4cf81dd0302 0x2c1401f82e504d6))) (q (q (w 0x110c33a89a90a56 0xb400082d90072 0xb422180ce8073 0x86010805c807f) (w 0x11618b83b714c9 0x220a023c815101e 0x11c32e884f008a 0xaac0f28b90808b)) (q (w 0xbdc02280c505b2 0x14ac58281870126 0x1fc4104045892a 0x197422a8882808f) (w 0x1140238bb30126 0x129c3848258808b 0x9ac0f2811100ca 0xfa45c88a3f02ba)))) (q (q (q (w 0x1324066818305b2 0x24c5dc89a302fe 0x2c1422181871766 0x6dc0da81af0002) (w 0x19d42ef80450a56 0xb401c803f0886 0x51a01cc0010182 0xe404e8bb30cba)) (q (w 0x19d42ef8045036a 0x304000803f0886 0x110c5c84039805a 0xb416c83830182) (w 0xe6000803905aa 0x12c40d681a50305 0x61c283850304c2 0x18dc398892512ae))) (q (q (w 0xff405d855f0c2a 0x3045d989a305ee 0x177c01c84430a56 0x1254016803f0cea) (w 0x11601684430182 0xb5416c83831721 0x110c06080450093 0x16ca022c001005a)) (q (w 0xd041a189dd0412 0xa8c19882ef05b2 0x3fc27f89ad088a 0xbec58283fd0e56) (w 0x12c22189a28097 0x30401f86750bbe 0xb401c84430a56 0x116022844d0002)))))) (q (q (q (q (q (w 0x14ac0608131007d 0x401680390886 0x12402281af0352 0x401684430182) (w 0xb44a28956805b 0xe60608019002e 0x6a40d781310399 0x400889450a56)) (q (w 0xe40608019005a 0x30400089451752 0xb6016832f005a 0x6400b82810269) (w 0xe6016853b0182 0xfe06082770059 0x12940888351134d 0x204c1fe84c90952))) (q (q (w 0x1db43a4880f0406 0x207440d87ad0f1a 0xff426484a4808b 0x1c3c1a883550f6e) (w 0x1f0c3d9890b15d6 0x1260d481b71276 0x12e07681290ea5 0x153402982130895)) (q (w 0x132403a84a9094a 0x12c43b405387fa 0x61c10880490cb6 0x6a40db893b035e) (w 0x6ec352870a8093 0x92400d88bb0aca 0x8341a9894b0bd6 0x269c34386b50a86)))) (q (q (q (w 0x1a7413283bb0c56 0x1f043be875b0242 0xd445188a7109e 0x114029804910ea) (w 0xfc33a898d1276 0x6dc06080190022 0x61c0d481af036a 0xb455e853b0cc2)) (q (w 0x268a00dc0390002 0x4433a804d00a6 0x2af400d82c90032 0x401f8039005a) (w 0xb4514800105b6 0x88a008c02d127a 0xb3c165401b80ee 0x214c32b8844806b))) (q (q (w 0x1f3c32f87da8073 0x14ac4868104807f 0x1260f2825a808b 0xf9a025c5d304da) (w 0x22f2026c0790466 0x1fba029c00b06d6 0x19543c0405d8a3a 0x195444c40638efa)) (q (w 0xd6c4ff4075913a 0xc0c2db81a680f3 0xa9c52f84c480ff 0x32044c1af0c92) (w 0x2b12049ca7512da 0x4fc45e409d8c42 0xbbc22040a18016 0x20241f040ad85e6))))) (q (q (q (q (w 0xd8409f84aa8173 0x1e617880788177 0x2b2060c3670141 0x2b1c32240c388d6) (w 0x46c08e8676819f 0x2541fb833281cf 0x14043dc409588d6 0x1382038c0710eee)) (q (w 0x34429183870fce 0x3e61c087de81d3 0x3f61c083871325 0x211a07fc9dd04b5) (w 0x2814172410d802e 0x37601980dc821f 0x136a088c2b31345 0x34429183871602))) (q (q (w 0x46e181845281a3 0x5c441865b10d9 0x14ac0308bae823b 0x9c407c84db0fce) (w 0x6207cc4e70ce6 0x139c5b880f9023a 0x197c00b886c81f3 0x684100819d0032)) (q (w 0x24414d827f175e 0x3f42d8899309b6 0x16f433980f901a2 0x246273811b16e2) (w 0x2e0c584840f0551 0xac435140e381c6 0x234c037822f055e 0x2c7c2f380c70196)))) (q (q (q (w 0x38c47886870202 0x7ec37e86f70756 0x29ec076855f0032 0x21cc00b818d076e) (w 0x21b43ca88770f6e 0x21bc3ec884510f6 0x444068865f105a 0xacc25885bd0122)) (q (w 0x4427a84e716e2 0x25e4037cb7105b6 0x11a44a0409196e2 0xc6c073814c818f) (w 0x1b340e58b15017a 0x8bc45d870b0e1a 0x1a1c2ae8aa10756 0x1bdc4018691131e))) (q (q (w 0x29ec0fb86fd0de2 0xb5443b82e9076e 0x21cc0cb802705b2 0x211443687750f2a) (w 0x197c416886f0fb2 0x12c406884db06e2 0x2dc4235841d0cc2 0x160c048806f08e6)) (q (w 0x1be5b882db0222 0x240078013007d 0x118a01fc2b300de 0x2037c4e7082e) (w 0x133a000c4dd09ce 0x24cc048c6490aea 0x25450884d1065e 0x19042738a5f007e)))))))) (q (q (q (q (q (q (q (w 0x25600084dd08d6 0x20743d682030e91 0x15c407881b0f1a 0x193c43a40578c6a) (w 0x6dc273805710fa 0x226304808880af 0x238402b86450666 0x25404e84e1142e)) (q (w 0x11ac2738a5f007e 0x251402bc4dd0002 0x191204ac4dd09ce 0x1bc50b80950112) (w 0x11ac02b80e90666 0x297c26e84e70002 0x17740f38a868003 0x105c20e8ab280af))) (q (q (w 0x619d800080df 0x136c1be83870b39 0x9ac2d940899602 0x9c43ff819c812b) (w 0x77c0ce409d8b62 0x157c2f6853f04c6 0x206404e881d076e 0x203c04480d10a3e)) (q (w 0x1a1c37888c30ce6 0x6440e485030dee 0xc400c80e30eda 0x13d43d688171042) (w 0x206c00884e7102a 0xfc00088130cb6 0x22600082db0962 0x22604482c90001)))) (q (q (q (w 0x2ab44bc82f90551 0x14aa04ec61f051e 0x9ac205821308a2 0x6436a890700c2) (w 0xe1c00b82d505b2 0x19140638465102a 0x187c04e8817004e 0x601f80010112)) (q (w 0xbd41798a4f1019 0xf52000c03f0002 0x28040008ab300de 0x18617a80c8807f) (w 0x1492037c2890489 0x26540b5408980e6 0x2f65a78514813b 0x2aec035809d1285))) (q (q (w 0x219c4558853113a 0x5aa04ec7c50ebe 0x2b0419940c780d6 0x52400c40c99422) (w 0x31a065c26304ca 0x100432240d1818a 0x23c406882aa81c7 0x252c35c871f03be)) (q (w 0x1cec2ab40d180e6 0x9a2073c56f15b6 0x2c07940e98ba6 0x16fc2e440f98006) (w 0x406324801081fb 0x14a01ec34b0079 0x2654047405389e2 0x46e1468ad08223))))) (q (q (q (q (w 0x41e14682bf020d 0x25e2073c1eb01cd 0x220208ec40b05be 0x19cc18883170ab2) (w 0x17ec10288948243 0x1e2207ec0fd0bee 0x154a006c00d000e 0x672094c5670b9e)) (q (w 0xb2442b413183ca 0x139442281570ca2 0x29d412f413389d2 0x9ac09841358ce6) (w 0x25e403f89fe8273 0xe20a3c8570c3e 0x282201cc4e509d2 0x10ec045414d8542))) (q (q (w 0x10a0a9c9b503ca 0x334063404389ca 0x6dc0da873f0eca 0x7c2424155830e) (w 0x5761f8893e82af 0xb920afc1330ce9 0x11ac01f40a5814a 0x2b6201fc4e711d6)) (q (w 0xaac0f28891058a 0xb0c16285aa82cb 0xb20b7c2a703ca 0xa8c07f86730bba) (w 0x224441b816f050a 0x293a07fc1650236 0xfd40f882eb0a56 0x320b7c21f0442)))) (q (q (q (w 0x224441b82c3136a 0xb2006c0ff042a 0x954126819d0292 0x3607f8837001a) (w 0x3412b82b9054d 0xa842d5400d81fe 0xa9c0f2802d916e 0xb140b288370df2)) (q (w 0xae412c40ff801a 0xa9c142817193ba 0x3fc00280290046 0x160b28891106e) (w 0x132c4e886551145 0x3fe1fa88ab000a 0x3fc56d828300ad 0x1410f8165010a))) (q (q (w 0xa9c4488b59001a 0x794162802c800b 0x10ea002c00d000a 0x14a2006c673157e) (w 0x5400981310ce6 0x26d40128757001a 0xb0c162806704d6 0xd242be400d8ce6)) (q (w 0x2d0c1028914802b 0x278c1648036805b 0x21603489ae80af 0xe0c0f281ab0825) (w 0x11445ed40ff8fda 0x3641d880a282cb 0xe3423286ec81b3 0x5741f180f3009e)))))) (q (q (q (q (q (w 0x177c011808b0b8a 0x96c12c84430976 0x67c0d7815b0262 0xe0c4ee80ff02b2) (w 0x12c170843f07be 0x16cc0f282ab0162 0x33a07fc841136e 0x22f425584af086a)) (q (w 0x15e40c3808d10fa 0x247435f83830f4a 0x1dc02787630776 0x8c04086f90f92) (w 0x2c4062823f00ca 0xa3c15988af1082 0x176445486730576 0x96c12c85df10ae))) (q (q (w 0x3fc14786bf040a 0x16cc0f282ab0096 0x11fc079404b936e 0x25dc3ee408188d6) (w 0x1dc2ca87d30dfe 0x20407981b9086a 0xe0c16381730206 0x16c2ae844d024a)) (q (w 0x8c2ba8005040a 0x1635f82010556 0x172c02787210afd 0xae418083090df2) (w 0x2b6c2bc82c90d8a 0x8c14781d10366 0x26dc14282290c92 0x16e4db8b58809f)))) (q (q (q (w 0x2c92046c2c9025d 0x204067c0190076 0x13c14282c9024a 0x3fe147828d0046) (w 0x96c21b85df0009 0xae415d804b01e6 0xe0c13581030592 0x16c0e8808d01fe)) (q (w 0xa14146828f009e 0x27f2002c0230546 0x1afc2be83050692 0x15a011c285051e) (w 0xa3c0bd817913d2 0x12e002828d038a 0x13e21b8ae102ad 0x16e273864b01e5))) (q (q (w 0x7c07984ed00ad 0x4d4146828f00b6 0xa3417682a3050a 0x30c079405b8096) (w 0x5c3ee408d8c96 0xa340e2896b011a 0xb1404a405b80b6 0xa1402d82b904b2)) (q (w 0x12c14682ed0546 0x20c415d8b3280b7 0xa3402581c5002e 0x3d202dc05b13ae) (w 0xa3436382a311e6 0x12e025805b051e 0x9415182850269 0x1dda02dc9b70096))))) (q (q (q (q (w 0x22043dc885b0a82 0x1c400c8017011b 0x13bc13c893b021a 0x113410480570032) (w 0xb3c00340958692 0x2d1435f80950187 0x3ac151828f0692 0x26dc015801d01e2)) (q (w 0xa1402580df00b6 0x2ba42bc80c2803b 0x7404ac6450c92 0xa140258305136e) (w 0x744ff8094803b 0x241428303060a 0x15a00ec9b70096 0x22204ac28f09ca))) (q (q (w 0x201c21983170322 0x1f14443878110ce 0x2b3c1724089913a 0x2a2a061c18700e2) (w 0x1b6c046830f089a 0xc43dc888b00e6 0x3d61c784f90ce6 0x2e5403184250af5)) (q (w 0x195407a842100ea 0x2404480190c9a 0x254061801d00b6 0x132c07580df136e) (w 0x76147804b01e2 0xa3c02b84ef16a9 0xc44234063803a 0x7600e809509de)))) (q (q (q (w 0x1e1203ac2c910f9 0x222c3e4886b03da 0x26dc06180750592 0x3c4075801d01be) (w 0x1a00ec0950096 0x2962003c5750436 0x1c01181d10572 0x18c00e86610d7e)) (q (w 0x132c4db8673050a 0x16c00c828f0096 0x761478056800f 0x641678031010d) (w 0x156c5a2856f154e 0x19cc02d8095000e 0xac1518285051e 0x34c20340078096))) (q (q (w 0xb240174023956e 0xae1478017110e 0x27742ef810704b1 0xa14146828f11e6) (w 0xa8c4db86750032 0x12c07880250012 0x221a015c02b000e 0x64147801700b2)) (q (w 0x944db81710056 0xa14151804b0012 0x2804254402b851a 0x8c15d857900ae) (w 0xb1416482450d7e 0x244db80f10c6a 0x1c015828d050a 0x3ca003c28f0096))))))) (q (q (q (q (q (q (w 0xb32004c4650b1a 0x5b44424023825a 0x5cc0b889a48057 0xa8c142828d014a) (w 0x2d640738a8d001e 0xa3c18980070006 0x782017c2c901de 0xbe5ac802f0592)) (q (w 0x55c45f830907d5 0x26dc01740318c7e 0x13c4060813700a6 0x1c00e828f01de) (w 0xa141468170803b 0x1c4db800f0546 0xbe00c801d000a 0x202025c4350ac5))) (q (q (w 0x2e44754053824a 0x12c050405981e6 0x15bc01a802309ba 0x13c39086750bc2) (w 0x10741a4837d070e 0x191432180090102 0x26dc0078003097e 0x7c27680f28047)) (q (w 0x191401a8ab68097 0x12a42f0800915b6 0x12c33a80bb1636 0x15c4db800f0006) (w 0x8fc15d82b90046 0x1c546801d005e 0x26147828d050a 0x192c05281b700b1)))) (q (q (q (w 0x14c3228ae90612 0xae40118003050a 0x2a3400e802f047e 0x24147828d000e) (w 0x8e04086448013 0x3ca004c2c90011 0x2f433a8ab70736 0x13a40118ae70c96)) (q (w 0x640198b24805f 0x5c40048003005e 0x3c4db801d000a 0xa3c14682a3000e) (w 0xaac002c2c9050a 0xaac57a8224800f 0xa1414785b311be 0x19343544009800a))) (q (q (w 0x15dc1358048803b 0x33c142828f0ce6 0xbe16482c50572 0xd616181e51661) (w 0x1a4a024c04b0d25 0x1f4039884709de 0x222c0248ad30416 0x5d400c85bb0076)) (q (w 0x2cc40fe82e5030e 0xb1401a82c90586 0x31415381df0dd6 0x72017c02f0552) (w 0xb140ed853314fe 0x14e4164889703aa 0x126c020401d805e 0x2a9a017c7e70c1a))))) (q (q (q (q (w 0x19bc030802f0272 0x8b2017c2d505b2 0x10ec12d819d11fe 0xee339826b03ca) (w 0x2cc44a7802f07fd 0x16f427682d905aa 0xb6c16a803b1662 0x672017c01d05b2)) (q (w 0x9ac0f280bf00c2 0xb6433682d51662 0x7401780418a6e 0x11602289a2805f) (w 0x74410802f178d 0x13e13785308093 0xa6415480db0d85 0x61c172893904de))) (q (q (w 0x47c02785a480a7 0x2a440ce404f80a6 0x14e13581e5017e 0x7400c802f0331) (w 0xb940bb89e080b3 0x13a02dc2670ce6 0x594045406385ae 0x7416c838a80eb)) (q (w 0xdec4df8bda80fb 0x19cc57b85fb0136 0x26f41cb40818476 0xfea043c3d909ee) (w 0x140c282802b076e 0x22c1a881b1010e 0x2f6c0b284ed137e 0x1a74493808117ca)))) (q (q (q (w 0xb9416b88c50de2 0x18c11d805b024e 0x2784032801d05b2 0x19cc119825b03e2) (w 0x1f22015c07d04ce 0x1f641187a51736 0x13b420481b100e9 0x1eb4331816b1026)) (q (w 0x8ec13382e50ca6 0x19cc4f0806500fa 0x2c9c16c82d700b6 0x19cc4f0806500fa) (w 0xe2c16c82d700b6 0x7416c812700c6 0x2ff2015c02b04ce 0xac02dc81505b2))) (q (q (w 0xec095402b803a 0x194c44582d50082 0x18e00e88150056 0x14ac250831d05d5) (w 0x1d63398bc5029a 0xaa4144802f1799 0x10ac3b1407d803a 0x10aa040c1bd115e)) (q (w 0x194c40e8749008e 0x2f9427680a90102 0x18c00e802f0092 0x11e137827104c6) (w 0x13b41fc81030939 0x2f9455c8aed0fea 0x762024c01d179a 0x5ac46286f10932)))))) (q (q (q (q (q (w 0xbac12e801b00ca 0x53403a84ef0b26 0x2f345f28bdb178a 0x18c00e86730432) (w 0xb8c16a82d31336 0x61c03e80c502ea 0x6e16a807d0092 0xb5400d84ed17c9)) (q (w 0x25cc0a4401b803a 0x19cc00d81f1133a 0x1994023401b83b6 0x13c4cd82a112e6) (w 0xb54169815105ca 0x8fc00e81db0036 0xac591401b80c6 0xbc30240478036))) (q (q (w 0xac00d8383003a 0x49c1ef81528093 0x9ac01d804105c2 0x19cc31a87f31662) (w 0xba2027c4f309ea 0x13c017805900a6 0xac11f801d09da 0x14c302404f8036)) (q (w 0x6c015801d005e 0x4c0d580f2805f 0xb8409382ab02f6 0x26d401d81390082) (w 0xbc023826b03ca 0xac00d8049009e 0x2ffa009c01d0ce6 0xb840cf80190066)))) (q (q (q (w 0x45200dc013003a 0x205418185cb014e 0x5c21b8607090a 0xa9c15586430c42) (w 0x24a40fe820501ae 0x6400d810f05ca 0x2cc4009801f003a 0x10fa00dc6350fe6)) (q (w 0x904015c1fd04fa 0xce00b8534805f 0x182c38c8591095a 0x1842bc80311496) (w 0x200c07c83d3117e 0x10fc0ba84370c3e 0x7c00c82a70556 0xb6c17282310026))) (q (q (w 0x1fcc5988027005e 0xbe00d801d0c6a 0x19b40a580a70209 0x90401786650916) (w 0x4c598801b004e 0x6e31a87f3003a 0x5c00d801d00b5 0x255a00dc0130032)) (q (w 0x13c4019402f802e 0xc600e80130032 0x1c2019c4ed13a9 0x282a020c1871456) (w 0x1cc046831103d6 0x211c1af885b085e 0x13bc276888312a6 0x21b406a865d0d36))))) (q (q (q (q (w 0x2054339865f02ce 0x2dc02d812b0082 0x7400c801b002e 0x11e009801f0062) (w 0x11c066803310b5 0x1e5c08b801f0eee 0x2dc02d812b07be 0x6400b88150062)) (q (w 0x482019c01d0026 0x234292855d03d6 0x28941af885b01a2 0x21b427784ed108e) (w 0x22e43aa80690cbe 0x16c09580410066 0x5c40a8777110a 0x6c01880b7003e))) (q (q (w 0xce00e80130032 0x11e2a485230211 0x220c023805b0255 0x7440a80330cba) (w 0x13b400f835f011a 0x2dc277884700e6 0x4c00c801b0062 0x10404b87968067)) (q (w 0x6401880b70312 0x7e009801f0eee 0x7440a803313a9 0x4c00c8017003e) (w 0xc649d89ae803f 0x7a019c2d5003d 0xcc5fe401f8542 0x7400c8017102a)))) (q (q (q (w 0x188c4f240418026 0x1260db8162808f 0x19d2027c2c90149 0x14e2ef895d0026) (w 0xaa416281e51551 0x110c58b40598556 0x114573405380a6 0x80408089570352)) (q (w 0x176c54b8ac905ca 0x6400b80110bae 0x1ee2022c2a30052 0x16e44288b9135e) (w 0x1ba022c0450ce9 0x28ac1728113046e 0x1e3a031c2a70c6a 0x6dc034c8150cba))) (q (q (w 0x18e008801700c6 0x144403c86e70955 0x187c4bc840b0046 0x6a4472852b17b6) (w 0x2c400889b7035e 0x44c04f802f013e 0x1c600c8045054e 0x81404f880317b5)) (q (w 0x1c41728a710226 0x64008804500c6 0x1eb42048084808b 0x14f43c940638e92) (w 0x1c63c3873f0eca 0xaac08288e50915 0x1160088bdb008a 0x1d617281fd14e1))))))))) (q (q (q (q (q (q (q (w 0x112031c7f100c5 0x6400b806914ee 0x194c0a38852808b 0x209c32e884f0cb2) (w 0x211c00889b7101e 0x14c00c8045002e 0x6a401887b2808b 0xc60c3884717c6)) (q (w 0x1312029c1a915cd 0x2bb43fa82a70692 0x2e6c03840698512 0x1e61cc804480e3) (w 0x1c60b580710811 0x2fc402280270021 0x2052022c079101e 0x4c00c801713ee))) (q (q (w 0xb24022c0450266 0x7404f807a80f3 0x211c00c80171116 0x11403c8019002e) (w 0x1f601a82a680f7 0x26dc03d82c50012 0x11400e80790022 0x164002807c80f3)) (q (w 0x4402cc9b7058a 0x1ee03c8133008a 0x1f603c81330021 0xa9a040c15f00f1) (w 0x152c2014007800e 0x20400282c9044a 0x16022807d000e 0x176c16182c9040d)))) (q (q (q (w 0x1415480c50062 0x1ec00c84fb0102 0x77c03c804f036e 0x16022807d000e) (w 0x3e4057809f0fc5 0x31423580530062 0x2b5416282a90d3e 0x1c0ef8005051e)) (q (w 0x13c32581b70352 0x4cc03d801900fa 0x16022807909f6 0x173442b864f109d) (w 0xc600280270ba2 0xc433a850b0039 0xb14003804f0d3e 0xb0c5584031808a))) (q (q (w 0xb1456e80310366 0x1402289b7000e 0x212a03cc0110063 0x11400e84e90586) (w 0x11401c801c80f7 0x26c4153403980f2 0x1e6339827b1252 0x7403c82c500f5)) (q (w 0x11401c828f000a 0x183c3f586c880f3 0xa3c03c867514a6 0x11400280310072) (w 0xc6119811a800b 0x2cc01886e5149d 0xe647a800b0236 0x102022c5791591))))) (q (q (q (q (w 0x1ac342407989ca 0xb242bf407b862e 0x13c4025407d820a 0x292025c4a70956) (w 0x220c34f804b0a22 0x5c1538b2d0642 0xc00580550592 0x8cc47a87e30ef2)) (q (w 0x64161807d057a 0x4f456a86fe8103 0x1f40408a1f027e 0x2161648b2c8103) (w 0x4fc59640818102 0x46c3bc86ff059e 0x2b541fa82a903ca 0xaf404082c300fa))) (q (q (w 0x23d40b78a1e810f 0x20603e8081010e 0x7c408d80310455 0xbac527852b038e) (w 0xb0c553403180fa 0x27ba043c1eb0466 0x21c3078b070a72 0x1f411983f503d6)) (q (w 0x1924288804a810f 0xb943648b2d1116 0xc400582c9002e 0x6403e8ad507ea) (w 0x3ec30787eb0402 0x154043852b01ee 0x20432782bd043e 0x2b541fa82a90062)))) (q (q (q (w 0x4fc042404b80fa 0xaa4018804b143e 0xc603e8ad507ea 0x14ac4b7856f0759) (w 0x26244db834905ea 0x2f6c03e89791006 0xca025c0311346 0x2f6c025801109ca)) (q (w 0x42018c0311346 0x13b4474403380f2 0x15618381f28097 0x1fa03cc5330155) (w 0x74401d407f8616 0x206056841a8077 0x112042c5710121 0x33401040458ada))) (q (q (w 0xde15980368043 0xaac2ab82830c91 0x15bc0f585550bb6 0x1fe17f807e810f) (w 0x54a010c1890041 0x159c113408984d6 0x6400b8bfe811b 0x25602080108123)) (q (w 0x2540d48033066d 0x6a401987b70be2 0x5543c94097812a 0x1ea04dc4e7035e) (w 0x1dd43a98873019a 0x26a03dc38f10b2 0x6204dc1870cc6 0x77c01a811b0246)))))) (q (q (q (q (q (w 0xaa415380f3018a 0xb14147806b0dd6 0x2cb45f2882b0f76 0xcc002838f00ae) (w 0x6dc0d481b5030e 0x442738673012e 0xb645b04035812a 0x251428682d5005a)) (q (w 0x27e42f88650b62 0x22b458582d501f9 0x2d82050c5830ce6 0x277c1648aff0a92) (w 0x26fc06585eb0b4e 0xf1c0478351113e 0x1a1c49380a10776 0x21a408c86630d3a))) (q (q (w 0x20fc3d1876110f6 0x6bc0c38033000a 0x139c3398097036e 0x254284894f0a1a) (w 0x18a050c011006a 0x1ad40ef819b0cbe 0x52c303869d054e 0xec00c898700e2)) (q (w 0xb2433882d91662 0x6d40c38033071e 0x25c0db81af0352 0x14244a784e70ce6) (w 0x178c0088035012a 0x23c408403b800a 0x197c16481cf0a5a 0xd427381b70066)))) (q (q (q (w 0x4404d869d124e 0x1c60028095012e 0xfbc291880b0555 0xe3c11e807103d6) (w 0x139c3398033000a 0x4404a8509129e 0x15c01a803b0b72 0x7ac0ff40718066)) (q (w 0x15c1f4807b14aa 0xba422d8a0d0776 0x20bc42c87750ea6 0xcc01d85b900e2) (w 0x6dc0d481b5030e 0x442738035012e 0xb5400280a1012a 0x84455403b806a))) (q (q (w 0x21dc3bf879f10ca 0x841718b428043 0x25c0d781b50066 0x4428684e7006a) (w 0x8601d80a1012a 0x2d0c01682750479 0x295452e88ce805b 0xfa446583111136)) (q (w 0x283434d852512ea 0x1d7404d845b019a 0x61c43b8b6b0efe 0x1c60db81af036a) (w 0x27c03882d50059 0x14050803b0042 0x143427380970066 0xd404a8509129e))))) (q (q (q (q (w 0xa3c4d140218022 0x1f401980210062 0x340e740218042 0x1ac03987470022) (w 0xcc04b80050042 0x27ca006c095036e 0x2f92010c06700d6 0xcc01082d50586)) (q (w 0x13ac49d80190706 0x2540088005071e 0x24ec00c89e1001a 0x19cc0328005071e) (w 0x8604a801109d6 0xb601080490129 0x8416a8a9f01c1 0xb400c8073001a))) (q (q (w 0x25400884eb000a 0xb1416c80e08063 0x84515803113e6 0xb400c8073001a) (w 0x25400884eb000a 0xb60068a208043 0x2f9416180430fd9 0x24a401980950022)) (q (w 0x2e42018c00d005a 0x2a9c11f82c9009a 0x544494803105aa 0xb9a016c00d005a) (w 0x15a018c0330592 0x28ac1c1807507ea 0xcc16182c50062 0x2f92018c02d001a)))) (q (q (q (w 0xd601880330cc2 0xee018800d1271 0x268a021c03300ad 0x8f2026c0330062) (w 0x340198a2b05b2 0x19604a84e700f2 0x82c34386d90b41 0xf1c028869d06a2)) (q (w 0x14613283bb02d2 0x2072033c0ed0871 0x19c02888770cbe 0xc401680210316) (w 0x143398033009a 0x1e5432f878c8043 0x166c01880330042 0x25427580310066))) (q (q (w 0x860188033039e 0x845f282d500c9 0x8601880330086 0xec16c80370da9) (w 0x641c180310066 0x208a016c00d0042 0xcc01682d5006e 0x2f92016c0350062)) (q (w 0xd6018803305aa 0x2f9416c80790479 0x641c1802d006a 0xc400680330042) (w 0x2f92006c09509ce 0x34018803305b6 0x74c015800d8022 0x86120800c8023))))))) (q (q (q (q (q (q (w 0x42015cb230019 0xb5401580118042 0xb64015402d85ca 0x8b412c85e08063) (w 0xc012867500fe 0x184011896702fa 0xaac21f80b10c3e 0x1fcc002838f054e)) (q (w 0xac01081a90c6a 0xce00682d905aa 0x40c1a4811d0909 0x25e440183f10556) (w 0x8405f81e50a56 0x1fcc16c84430056 0xf4a01ac00d0c6a 0x445f4037823a))) (q (q (w 0xdc2c587191262 0x200c33a83490bc2 0xaac21f861f12f2 0x18d43f98005071e) (w 0x1840818021001a 0x10fc015861f12f2 0x1c16c802d0556 0x187c0304001801a)) (q (w 0x25a4047402d806a 0x151c5718bcc806b 0x266c15082dd0cca 0xb9411b804f0056) (w 0x21044ff4037801a 0x2f945ed865306da 0xe9c31a87f30077 0x7f415382050c86)))) (q (q (q (w 0x13c01b810f05ca 0xc5c01a4043801a 0x1d2440c881100da 0x181c04387af0086) (w 0xa9c1558643018a 0x81400c844d08d6 0xe0c08781fd01ae 0x13c17280371456)) (q (w 0xea01ac00d000a 0x239a01bc643074e 0x2b2201dc035035e 0x8fc01d857d006e) (w 0x3423d86350fe6 0xde01a850b03f2 0x1b142be806911c5 0x141c783c9068e))) (q (q (w 0x34201dc00d0c92 0x643b182650776 0x38400281850ca6 0x15740db81a9030e) (w 0xdc01a800d0c92 0xdc2728be4806f 0xfc0c28044806f 0x204322803b074e)) (q (w 0x1fcc273846b0202 0x6bc0db800d0c6a 0xee002838f006a 0x10244088111018d) (w 0x20643d6806b0076 0x1401b880d0e92 0x6a40c3800d0c96 0xde3d78035036e))))) (q (q (q (q (w 0xdc5f2872517b5 0xb0c162802a806f 0x1c021c1eb0077 0xaa022c037001a) (w 0xe433a404d8586 0xaa4285805300a3 0x2410382010c92 0xb14161803b15ba)) (q (w 0xd401b8007008a 0xd600686350fe6 0x18c06286590139 0x640d481b70c96) (w 0x122c235818703be 0xac0f282010c92 0xb9401982d505b2 0xe3c00680350592))) (q (q (w 0x1a9c02b4037800a 0xaa43f7805d016a 0x7a423d850b006e 0x122c10081e50c92) (w 0xb2416c80330056 0x18d43f982e505aa 0xc2019c00d006a 0xb2400680110dae)) (q (w 0xaa019c0350066 0xb5416482d90042 0x352019c0350066 0x6400080170916) (w 0xac01080330036 0x3416482d505b2 0x401680be8003 0xb2416c801b0056)))) (q (q (q (w 0xcc00682e505aa 0x4416a80308003 0x20a000c2c90002 0x75c0e8820701ee) (w 0x400c80171116 0x892008c00d0066 0x3431a8ac900de 0x1440a140218002)) (q (w 0x7a4103801b0fba 0x34008802103a6 0xcc0008019002e 0x14ac2cb84668023) (w 0x147448686750552 0x7a410387dd0522 0x1994000801f03a6 0x2b2200fc033001a))) (q (q (w 0x44436801f0d2e 0x400c80171116 0x1a5c15340118066 0x6400b888b0022) (w 0x2f42008c0010066 0x40198019002e 0x7ac01d8082803f 0x5c4458011003e)) (q (w 0x4600080330032 0x4401980130885 0x38c00a86428043 0x40c980bf053a) (w 0x4401980131452 0x560068007054e 0x9401089c90dd1 0x1a400386350fe6)))))) (q (q (q (q (q (w 0xcc0098a29002a 0x2c40a0800d0022 0x3415380070556 0x2a3c0a040158002) (w 0x34034802b058a 0x540f781e50002 0xcc0098a290a56 0xa8433240218022)) (q (w 0x4c5148021040e 0x400a80110066 0x440098443001a 0x45f240118066) (w 0x400b81f8802b 0xcc5ff801509e2 0x3745ff40158002 0x2f345ed80690036))) (q (q (w 0x540008033001a 0x81c26a805a802b 0x6415080171276 0x40198005071e) (w 0x54003866503be 0x794026401b801a 0x1c00d8021858a 0x3200dc00d002a)) (q (w 0x28dc2f0402d80b2 0xb415082070cea 0x74332801b026e 0x141c78015000e) (w 0x440008033001a 0x17845a68a36802b 0x74c44582070cea 0xe3c00c81f5002e)))) (q (q (q (w 0x440018001000a 0x34019801d000e 0x6e00680070042 0x18cc242804b0289) (w 0xf405183450b5e 0x95c02f80d90c92 0x64c049802b0c42 0x1fcc33281e50542)) (q (w 0xc00080330c6a 0x4403b801b001e 0xb940d881ad0a62 0x7600a800d04de) (w 0x266c12c821705c1 0x1dc17281ad003a 0x54008800104de 0xcc00d80910036))) (q (q (w 0xa8404940158002 0x2a5c128824f03fa 0xc31a87f30cca 0x266c4ee80ce8007) (w 0x61c1728003054e 0x3431a87f3002a 0x2c00780010066 0x4c51440038022)) (q (w 0x460018033003e 0xc00881f10121 0x42000c0330002 0x600080030086) (w 0xb444e380fb0bfd 0x401383031012 0x58439a4003801a 0x1ee43e5826313f6))))) (q (q (q (q (w 0xc24280ef086a 0xe440818643083e 0x2b74002823f010a 0x1c0ef8041128a) (w 0xaa4062804f030e 0x401382c50012 0x5c00686350fe6 0x232001c02d0032)) (q (w 0x251400040079506 0x24001802e8013 0xa0c4c540038082 0x53c2e78571008e) (w 0x141c782a901f6 0x9d413d802b001a 0x9ec03740098002 0x4006863504ea))) (q (q (w 0x104001813a8023 0x24fc50840038002 0xac11d85fb0a26 0x18d43f98299052a) (w 0xb9401685d30006 0x4e006800104e2 0x14c07980c9007d 0x3c00580130552)) (q (w 0x42c0d480890116 0x9c4024805505ca 0x1fcc002838f0ba6 0xc32580010c6a) (w 0xaa002c00d004a 0x24a4172823701ca 0x262007c001001a 0x3ec0a780090252)))) (q (q (q (w 0xc00686350fe6 0x2f32004c00104e2 0x40068027151a 0x3a2004c0090022) (w 0x461198001000a 0x4e5f283db17b5 0x4c0068a8d0001 0x340008003004e)) (q (w 0x4a42e780068027 0xb8401c85fc800f 0xb7435f851300a6 0x6bc00080270c92) (w 0xa40048003001e 0x3400982a9054e 0x2c4a2822c802b 0xa8412e89670046))) (q (w 0xec01585d3000a 0x400a85750722 0x24001800f0352 0x4c15482a70052) (w 0x445644003801a 0x4c003800303a2 0x3400080270012 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1.H4 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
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
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z896 := (m.upC 17 0 [21, 49] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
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
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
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
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2293 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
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
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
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
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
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
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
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
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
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
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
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
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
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
  intro h55 h61 h91 h92 h94 h96 h123 h125 h128
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u27 := (R u91 Z1341 91)
  have u30 := (R u94 Z1500 94)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u59 := (R u63 (R u61 Z3237 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u95 := (R u127 (R u96 (R u91 Z1586 91) 96) 127)
  have good : Claims4 f s1314897 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4028,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z1000 82),Z2106,Z2912⟩,⟨⟨Z340,Z4135,Z340,Z340⟩,Z1231,Z2269,Z3327⟩,⟨Z596,(R u98 Z1732 98),(R Z2457 u47 47),Z3773⟩,⟨(R Z774 u95 95),(R u98 Z1942 98),Z2699,Z3937⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4063,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1064,(R u98 Z2158 98),Z2994⟩,⟨⟨Z401,Z4157,Z401,Z401⟩,(R u94 (R u82 Z1332 82) 94),Z2313,Z3467⟩,⟨Z634,Z1780,Z2513,Z3842⟩,⟨Z808,Z2003,(R Z2750 u125 125),Z3958⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4102,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1130,(R Z2217 u123 123),(R (R Z3118 u123 123) u128 128)⟩,⟨(R Z509 u66 66),(R (R Z1499 u95 95) u125 125),Z2344,Z3620⟩,⟨Z665,(R u98 Z1828 98),(R (R Z2619 u55 55) u59 59),Z3897⟩,⟨(R u82 (R u65 Z859 65) 82),Z2030,Z2795,Z3976⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4118,(R Z298 u66 66),(R Z298 u66 66)⟩,(R Z1181 u95 95),Z2242,Z3177⟩,⟨Z547,(R u94 Z1551 94),Z2380,Z3703⟩,⟨Z719,Z1887,Z2653,Z3916⟩,⟨(R Z938 u27 27),Z2060,Z2855,Z4008⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4032,(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z1021 u92 92),Z2115,Z2948⟩,⟨⟨Z346,Z4139,Z346,Z346⟩,(R u91 Z1265 91),Z2273,Z3337⟩,⟨(R Z614 u92 92),(R u98 Z1739 98),Z2465,Z3791⟩,⟨Z778,(R u98 Z1949 98),(R u61 Z2720 61),Z3942⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4081,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1071,Z2170,Z3001⟩,⟨⟨(R u65 Z434 65),Z4161,(R u65 Z434 65),(R u65 Z434 65)⟩,(R (R (R (R u91 Z1390 91) u92 92) u95 95) u123 123),(R Z2325 u125 125),Z3496⟩,⟨Z650,Z1790,Z2539,Z3858⟩,⟨(R u96 Z813 96),Z2008,Z2755,Z3962⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4106,(R u65 Z226 65),(R u65 Z226 65)⟩,(R (R Z1154 u31 31) u55 55),(R Z2221 u123 123),(R (R (R Z3122 u92 92) u123 123) u128 128)⟩,⟨Z516,(R u96 (R u94 Z1530 94) 96),Z2358,Z3639⟩,⟨Z669,(R u98 Z1839 98),Z2626,Z3902⟩,⟨(R u18 Z896 18),Z2042,Z2804,Z3980⟩⟩,⟨⟨⟨Z308,Z4122,Z308,Z308⟩,Z1212,Z2254,(R (R Z3203 u30 30) u64 64)⟩,⟨(R u91 Z554 91),(R u34 (R u1 Z1666 1) 34),(R u127 Z2416 127),Z3721⟩,⟨(R (R Z748 u31 31) u47 47),Z1894,Z2679,Z3921⟩,⟨(R u91 Z951 91),Z2064,(R (R Z2881 u55 55) u64 64),Z4013⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4054,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1038,(R u34 Z2126 34),(R (R Z2961 u123 123) u125 125)⟩,⟨⟨Z351,Z4146,Z351,Z351⟩,(R u91 Z1277 91),(R u61 Z2282 61),Z3439⟩,⟨Z618,Z1746,Z2474,Z3823⟩,⟨Z784,(R (R Z1979 u47 47) u55 55),Z2732,Z3949⟩⟩,⟨⟨⟨(R Z164 u2 2),Z4086,(R Z164 u2 2),(R Z164 u2 2)⟩,(R u82 Z1103 82),(R (R Z2196 u47 47) u59 59),Z3016⟩,⟨⟨(R u65 Z446 65),Z4165,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1414,Z2329,Z3525⟩,⟨Z654,Z1795,(R u34 (R u18 Z2561 18) 34),Z3863⟩,⟨(R u96 Z820 96),Z2014,Z2781,Z3968⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4110,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1162,Z2226,(R u63 (R u61 Z3127 61) 63)⟩,⟨Z525,(R u94 Z1536 94),Z2364,Z3665⟩,⟨(R u94 Z700 94),Z1852,Z2639,Z3907⟩,⟨(R u82 Z906 82),Z2052,(R u127 Z2840 127),Z3992⟩⟩,⟨⟨⟨Z317,Z4126,Z317,Z317⟩,(R u96 Z1217 96),Z2258,(R (R Z3224 u125 125) u128 128)⟩,⟨(R u91 Z558 91),(R u98 (R u65 Z1692 65) 98),(R u127 Z2424 127),Z3758⟩,⟨Z752,Z1905,Z2683,Z3928⟩,⟨(R u91 Z961 91),Z2077,Z2895,Z4020⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4059,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1053,(R u98 Z2151 98),Z2977⟩,⟨⟨Z385,Z4153,Z385,Z385⟩,(R u94 (R u82 Z1319 82) 94),(R u61 Z2295 61),Z3462⟩,⟨Z622,Z1764,(R Z2485 u128 128),Z3829⟩,⟨Z792,Z1987,Z2739,Z3954⟩⟩,⟨⟨⟨Z186,Z4097,Z186,Z186⟩,(R u82 Z1115 82),Z2205,(R (R Z3093 u59 59) u64 64)⟩,⟨(R u65 Z452 65),(R u94 Z1478 94),Z2339,Z3543⟩,⟨Z659,(R u34 Z1800 34),(R u98 (R u82 Z2587 82) 98),Z3875⟩,⟨Z825,Z2020,Z2788,Z3972⟩⟩,⟨⟨⟨Z249,Z4114,Z249,Z249⟩,(R Z1176 u95 95),Z2231,(R u63 (R u61 Z3137 61) 63)⟩,⟨Z543,(R u96 (R u94 Z1541 94) 96),Z2376,Z3683⟩,⟨(R u94 Z711 94),Z1877,(R Z2645 u123 123),Z3912⟩,⟨(R u82 Z912 82),Z2056,(R u127 Z2847 127),Z3997⟩⟩,⟨⟨⟨Z330,Z4130,Z330,Z330⟩,(R u96 Z1225 96),Z2265,Z3318⟩,⟨Z573,(R u34 Z1723 34),Z2430,Z3762⟩,⟨Z761,(R u34 Z1922 34),Z2693,Z3933⟩,⟨(R u18 Z974 18),Z2096,(R Z2907 u128 128),Z4024⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4029,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1008 82),Z2109,(R u61 Z2918 61)⟩,⟨⟨Z341,Z4136,Z341,Z341⟩,Z1235,Z2270,Z3328⟩,⟨Z598,(R u98 Z1735 98),(R (R Z2458 u47 47) u64 64),Z3784⟩,⟨(R Z775 u95 95),(R u98 Z1943 98),Z2700,Z3938⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4064,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1065,(R u98 Z2160 98),Z2995⟩,⟨⟨Z402,Z4158,Z402,Z402⟩,(R u91 Z1381 91),Z2320,Z3488⟩,⟨Z643,Z1781,Z2525,Z3848⟩,⟨(R u96 Z809 96),Z2005,(R Z2751 u125 125),Z3959⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4103,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1135,Z2218,(R (R (R Z3119 u92 92) u123 123) u128 128)⟩,⟨(R Z510 u66 66),(R u96 (R u94 Z1527 94) 96),Z2345,Z3632⟩,⟨Z666,(R u98 Z1829 98),(R (R Z2620 u55 55) u59 59),Z3898⟩,⟨(R u82 (R u65 Z862 65) 82),Z2031,Z2799,Z3977⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4119,(R Z299 u66 66),(R Z299 u66 66)⟩,Z1182,Z2250,(R u61 Z3182 61)⟩,⟨(R u91 Z548 91),(R u96 (R u94 Z1646 94) 96),Z2381,Z3706⟩,⟨Z724,Z1888,Z2655,Z3917⟩,⟨(R Z941 u27 27),Z2061,Z2859,Z4010⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4033,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1023,Z2117,Z2958⟩,⟨⟨Z348,Z4140,Z348,Z348⟩,Z1268,Z2274,Z3339⟩,⟨(R Z615 u92 92),(R u98 Z1740 98),Z2468,Z3810⟩,⟨Z779,(R u98 Z1950 98),Z2727,Z3943⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4082,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1072,(R (R Z2191 u47 47) u59 59),Z3003⟩,⟨⟨(R u65 Z437 65),Z4162,(R u65 Z437 65),(R u65 Z437 65)⟩,(R (R (R (R u91 Z1392 91) u92 92) u95 95) u123 123),(R Z2326 u125 125),Z3498⟩,⟨Z651,Z1791,(R u34 (R u18 Z2551 18) 34),Z3860⟩,⟨(R u96 Z815 96),Z2009,Z2767,Z3963⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4107,(R u65 Z231 65),(R u65 Z231 65)⟩,(R (R Z1155 u31 31) u55 55),(R Z2222 u123 123),(R (R Z3123 u92 92) u128 128)⟩,⟨Z517,(R u94 Z1533 94),Z2361,Z3641⟩,⟨Z671,(R u98 Z1840 98),Z2627,Z3904⟩,⟨(R u18 (R Z900 u2 2) 18),Z2045,Z2805,Z3981⟩⟩,⟨⟨⟨Z309,Z4123,Z309,Z309⟩,(R u96 Z1213 96),Z2255,Z3220⟩,⟨(R u91 Z555 91),(R u34 (R u1 Z1668 1) 34),(R u127 Z2418 127),Z3722⟩,⟨(R (R Z749 u31 31) u47 47),Z1898,Z2680,Z3922⟩,⟨(R u91 Z952 91),Z2065,(R (R Z2883 u55 55) u64 64),Z4014⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4055,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1048,(R u34 Z2128 34),(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z353,Z4148,Z353,Z353⟩,Z1280,(R u61 Z2284 61),Z3445⟩,⟨Z619,Z1751,Z2479,Z3826⟩,⟨Z786,(R (R Z1982 u47 47) u55 55),Z2733,Z3950⟩⟩,⟨⟨⟨Z172,Z4090,Z172,Z172⟩,(R u94 (R u82 Z1107 82) 94),Z2198,Z3017⟩,⟨⟨(R u65 Z447 65),Z4166,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1447,Z2331,Z3536⟩,⟨Z656,Z1796,(R u98 (R u82 Z2577 82) 98),Z3866⟩,⟨Z821,Z2016,Z2782,Z3969⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4111,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1165,Z2228,(R u63 (R u61 Z3128 61) 63)⟩,⟨Z530,(R u96 (R u94 Z1538 94) 96),Z2365,Z3668⟩,⟨Z701,Z1854,(R Z2641 u123 123),Z3908⟩,⟨(R u82 Z907 82),Z2053,(R u127 Z2841 127),Z3994⟩⟩,⟨⟨⟨Z320,Z4127,Z320,Z320⟩,(R u96 Z1222 96),Z2259,(R u127 Z3260 127)⟩,⟨Z560,(R u98 (R u65 Z1694 65) 98),(R u127 Z2425 127),Z3759⟩,⟨Z755,(R u34 Z1910 34),Z2690,Z3929⟩,⟨(R u91 Z963 91),Z2089,Z2901,Z4021⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4060,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1058,(R u98 Z2152 98),Z2978⟩,⟨⟨Z388,Z4154,Z388,Z388⟩,(R u82 Z1322 82),Z2303,Z3463⟩,⟨Z624,Z1765,(R Z2486 u128 128),Z3830⟩,⟨Z795,Z1990,Z2745,Z3955⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4098,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u94 (R u82 Z1120 82) 94),Z2207,(R (R Z3094 u59 59) u64 64)⟩,⟨Z460,(R u94 Z1479 94),Z2341,Z3591⟩,⟨Z660,(R u34 Z1801 34),Z2594,Z3881⟩,⟨(R u18 (R u1 Z833 1) 18),Z2021,Z2789,Z3973⟩⟩,⟨⟨⟨Z261,Z4115,Z261,Z261⟩,(R Z1177 u95 95),Z2233,(R u63 (R u61 Z3138 61) 63)⟩,⟨(R u91 Z544 91),(R u96 (R u94 Z1542 94) 96),Z2377,Z3684⟩,⟨(R u94 Z713 94),Z1880,(R Z2646 u123 123),Z3913⟩,⟨(R u82 Z914 82),Z2057,(R u127 Z2849 127),Z3998⟩⟩,⟨⟨⟨Z331,Z4131,Z331,Z331⟩,(R u96 Z1226 96),Z2266,Z3319⟩,⟨Z574,(R u34 (R Z1729 u2 2) 34),Z2435,Z3763⟩,⟨Z768,(R u98 Z1932 98),Z2694,Z3934⟩,⟨(R u18 Z981 18),Z2100,(R Z2909 u128 128),Z4025⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4030,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1009 82),Z2112,Z2946⟩,⟨⟨Z342,Z4137,Z342,Z342⟩,(R u91 Z1262 91),Z2271,Z3333⟩,⟨Z609,(R u98 Z1736 98),(R (R Z2459 u47 47) u64 64),Z3787⟩,⟨(R Z776 u95 95),(R u98 Z1944 98),(R u61 Z2705 61),Z3939⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4079,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1069,(R u98 Z2161 98),Z2997⟩,⟨⟨Z403,Z4159,Z403,Z403⟩,(R (R (R u91 Z1388 91) u92 92) u95 95),(R Z2323 u125 125),Z3491⟩,⟨Z645,Z1782,Z2537,Z3849⟩,⟨(R u96 Z811 96),Z2006,(R Z2752 u125 125),Z3960⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4104,(R u65 Z221 65),(R u65 Z221 65)⟩,(R (R Z1151 u31 31) u55 55),(R Z2219 u123 123),(R (R (R Z3120 u92 92) u123 123) u128 128)⟩,⟨Z512,(R u96 (R u94 Z1528 94) 96),Z2356,Z3635⟩,⟨Z667,(R u98 Z1836 98),Z2621,Z3899⟩,⟨(R u82 (R u65 Z864 65) 82),Z2039,Z2801,Z3978⟩⟩,⟨⟨⟨Z300,Z4120,Z300,Z300⟩,Z1192,Z2252,(R u61 Z3185 61)⟩,⟨(R u91 Z550 91),(R (R u96 (R (R Z1657 u92 92) u95 95) 96) u128 128),(R u127 Z2411 127),Z3716⟩,⟨(R Z746 u47 47),Z1892,Z2665,Z3918⟩,⟨(R u91 Z948 91),Z2062,Z2872,Z4011⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4052,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1025,(R u34 Z2122 34),(R (R Z2959 u123 123) u125 125)⟩,⟨⟨Z349,Z4144,Z349,Z349⟩,(R u91 Z1273 91),Z2275,Z3352⟩,⟨(R Z616 u92 92),(R u98 Z1742 98),Z2470,Z3813⟩,⟨Z781,Z1955,Z2729,Z3945⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4083,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1074,(R (R Z2193 u47 47) u59 59),Z3004⟩,⟨⟨(R u65 Z440 65),Z4163,(R u65 Z440 65),(R u65 Z440 65)⟩,(R (R (R u91 Z1393 91) u95 95) u123 123),(R Z2327 u125 125),Z3500⟩,⟨Z652,Z1792,(R u34 (R u18 Z2557 18) 34),Z3861⟩,⟨(R u96 Z817 96),Z2010,Z2768,Z3965⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4108,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1158,Z2223,(R u63 (R u61 Z3125 61) 63)⟩,⟨Z519,(R u94 Z1534 94),Z2362,Z3661⟩,⟨(R Z694 u30 30),(R u98 Z1841 98),Z2632,Z3905⟩,⟨(R u82 Z901 82),Z2047,(R u127 Z2834 127),Z3982⟩⟩,⟨⟨⟨Z310,Z4124,Z310,Z310⟩,Z1215,Z2256,(R u94 Z3221 94)⟩,⟨Z556,(R u34 (R u1 Z1669 1) 34),(R u127 Z2420 127),Z3724⟩,⟨(R (R Z750 u31 31) u47 47),Z1900,Z2681,Z3924⟩,⟨Z953,Z2068,(R (R Z2884 u55 55) u64 64),Z4016⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4056,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z1051,(R u98 Z2145 98),Z2965⟩,⟨⟨Z361,Z4150,Z361,Z361⟩,Z1286,(R u61 Z2286 61),Z3458⟩,⟨Z620,Z1752,(R Z2482 u128 128),Z3827⟩,⟨Z788,(R (R Z1983 u47 47) u55 55),Z2736,Z3951⟩⟩,⟨⟨⟨Z175,Z4094,Z175,Z175⟩,(R u82 Z1109 82),Z2200,Z3071⟩,⟨⟨(R u65 Z449 65),Z4167,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u61 Z1467 61),Z2332,Z3540⟩,⟨Z657,Z1798,(R u98 (R u82 Z2583 82) 98),Z3868⟩,⟨(R u96 Z822 96),Z2017,Z2783,Z3970⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4112,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1167,Z2229,(R u63 (R u61 Z3135 61) 63)⟩,⟨(R u91 Z541 91),(R u96 (R u94 Z1539 94) 96),Z2367,Z3670⟩,⟨(R u94 Z703 94),Z1866,(R Z2642 u123 123),Z3909⟩,⟨(R u82 Z909 82),Z2054,(R u127 Z2843 127),Z3995⟩⟩,⟨⟨⟨Z328,Z4128,Z328,Z328⟩,(R u96 Z1223 96),Z2261,(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128)⟩,⟨Z565,(R u98 (R u65 Z1695 65) 98),(R u127 Z2427 127),Z3760⟩,⟨Z757,(R u34 Z1911 34),Z2691,Z3930⟩,⟨Z966,Z2091,Z2904,Z4022⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z4061,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1059,(R u98 Z2154 98),Z2990⟩,⟨⟨Z398,Z4155,Z398,Z398⟩,(R u82 Z1323 82),Z2306,Z3464⟩,⟨Z626,Z1777,(R Z2487 u128 128),Z3831⟩,⟨Z804,Z1995,(R Z2747 u125 125),Z3956⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4099,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 Z1121 82),Z2209,(R (R Z3096 u59 59) u64 64)⟩,⟨Z471,(R u94 Z1481 94),Z2342,Z3596⟩,⟨Z663,(R u98 Z1826 98),(R (R Z2615 u55 55) u59 59),Z3895⟩,⟨(R u18 (R u1 Z836 1) 18),Z2025,Z2793,Z3974⟩⟩,⟨⟨⟨Z275,Z4116,Z275,Z275⟩,(R Z1179 u95 95),Z2235,(R u63 (R u61 Z3139 61) 63)⟩,⟨Z545,(R u94 Z1545 94),Z2378,Z3686⟩,⟨(R u94 Z714 94),Z1881,Z2647,Z3914⟩,⟨(R u82 (R Z916 u66 66) 82),Z2058,(R u127 Z2850 127),Z4000⟩⟩,⟨⟨⟨Z333,Z4132,Z333,Z333⟩,Z1227,Z2267,Z3321⟩,⟨Z585,(R u98 Z1730 98),Z2446,Z3764⟩,⟨(R Z771 u95 95),(R u98 Z1936 98),Z2696,Z3935⟩,⟨(R u82 Z997 82),Z2102,(R Z2910 u128 128),Z4026⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4031,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z1012 82),Z2114,Z2947⟩,⟨⟨Z344,Z4138,Z344,Z344⟩,(R u91 Z1264 91),Z2272,Z3335⟩,⟨(R Z612 u92 92),(R u98 Z1737 98),(R (R Z2460 u47 47) u64 64),Z3789⟩,⟨Z777,(R u98 Z1948 98),(R u61 Z2708 61),Z3940⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4080,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1070,(R u98 Z2163 98),Z2998⟩,⟨⟨(R u1 Z421 1),Z4160,(R u1 Z421 1),(R u1 Z421 1)⟩,(R (R (R (R u91 Z1389 91) u92 92) u95 95) u123 123),Z2324,Z3495⟩,⟨Z646,Z1789,Z2538,Z3854⟩,⟨Z812,Z2007,Z2753,Z3961⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4105,(R u65 Z225 65),(R u65 Z225 65)⟩,(R (R Z1153 u31 31) u55 55),(R Z2220 u123 123),(R (R Z3121 u92 92) u123 123)⟩,⟨Z513,(R u96 (R u94 Z1529 94) 96),Z2357,Z3637⟩,⟨Z668,(R u98 Z1837 98),Z2624,Z3900⟩,⟨(R u82 (R u65 Z866 65) 82),Z2040,Z2802,Z3979⟩⟩,⟨⟨⟨Z307,Z4121,Z307,Z307⟩,(R u96 Z1210 96),Z2253,Z3194⟩,⟨Z551,(R u34 (R u1 Z1663 1) 34),(R u127 Z2414 127),Z3719⟩,⟨(R (R Z747 u31 31) u47 47),Z1893,Z2678,Z3919⟩,⟨Z950,Z2063,(R (R Z2880 u55 55) u64 64),Z4012⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4053,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1037,(R u34 Z2125 34),(R (R Z2960 u123 123) u125 125)⟩,⟨⟨Z350,Z4145,Z350,Z350⟩,(R u91 Z1274 91),Z2276,Z3399⟩,⟨(R Z617 u92 92),(R u98 (R Z1745 u66 66) 98),Z2472,Z3817⟩,⟨Z782,Z1958,Z2730,Z3948⟩⟩,⟨⟨⟨Z141,Z4084,Z141,Z141⟩,(R u18 Z1089 18),(R (R Z2195 u47 47) u59 59),Z3015⟩,⟨⟨(R u65 Z443 65),Z4164,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1410,(R Z2328 u125 125),Z3505⟩,⟨Z653,Z1794,(R u34 (R u18 Z2560 18) 34),Z3862⟩,⟨(R u96 Z819 96),Z2011,Z2778,Z3967⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4109,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1161,Z2224,(R u63 (R u61 Z3126 61) 63)⟩,⟨Z521,(R u94 Z1535 94),Z2363,Z3663⟩,⟨(R Z695 u30 30),Z1850,Z2633,Z3906⟩,⟨(R u82 Z902 82),Z2051,(R u127 Z2837 127),Z3986⟩⟩,⟨⟨⟨Z315,Z4125,Z315,Z315⟩,(R u96 Z1216 96),Z2257,(R u94 Z3222 94)⟩,⟨(R u91 Z557 91),(R u98 (R u65 Z1689 65) 98),(R u127 Z2422 127),Z3756⟩,⟨Z751,Z1901,Z2682,Z3927⟩,⟨(R u91 Z960 91),Z2076,Z2888,Z4018⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4058,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1052,(R u98 Z2148 98),Z2966⟩,⟨⟨Z378,Z4152,Z378,Z378⟩,(R u18 Z1303 18),(R u61 Z2293 61),Z3460⟩,⟨Z621,Z1763,(R Z2484 u128 128),Z3828⟩,⟨Z790,(R (R Z1984 u47 47) u55 55),Z2738,Z3952⟩⟩,⟨⟨⟨Z184,Z4096,Z184,Z184⟩,(R u94 (R u82 Z1113 82) 94),Z2203,(R (R Z3092 u59 59) u64 64)⟩,⟨(R u65 Z450 65),(R (R Z1468 u30 30) u31 31),Z2333,Z3542⟩,⟨Z658,Z1799,(R u98 (R u82 Z2586 82) 98),Z3874⟩,⟨(R u96 Z823 96),Z2019,Z2787,Z3971⟩⟩,⟨⟨⟨Z244,Z4113,Z244,Z244⟩,Z1168,Z2230,(R u63 (R u61 Z3136 61) 63)⟩,⟨Z542,(R u96 (R u94 Z1540 94) 96),Z2369,Z3680⟩,⟨(R u94 Z707 94),Z1867,(R Z2644 u123 123),Z3911⟩,⟨(R u82 Z910 82),Z2055,(R u127 Z2846 127),Z3996⟩⟩,⟨⟨⟨Z329,Z4129,Z329,Z329⟩,Z1224,Z2262,Z3317⟩,⟨Z571,(R u34 Z1720 34),(R u127 Z2428 127),Z3761⟩,⟨Z759,(R u34 Z1916 34),Z2692,Z3931⟩,⟨Z970,Z2093,(R Z2906 u128 128),Z4023⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4062,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1063,(R u98 Z2157 98),Z2992⟩,⟨⟨Z400,Z4156,Z400,Z400⟩,(R u94 (R u82 Z1331 82) 94),Z2307,Z3465⟩,⟨Z628,Z1778,Z2488,Z3832⟩,⟨(R u96 Z806 96),Z1996,(R Z2748 u125 125),Z3957⟩⟩,⟨⟨⟨Z194,Z4100,Z194,Z194⟩,Z1129,Z2211,Z3111⟩,⟨Z498,Z1490,Z2343,Z3613⟩,⟨Z664,(R u98 Z1827 98),(R (R Z2616 u55 55) u59 59),Z3896⟩,⟨(R u18 (R u1 Z840 1) 18),Z2028,Z2794,Z3975⟩⟩,⟨⟨⟨Z276,Z4117,Z276,Z276⟩,(R Z1180 u95 95),Z2240,(R u63 (R u61 Z3140 61) 63)⟩,⟨(R u91 Z546 91),(R u94 Z1546 94),Z2379,Z3688⟩,⟨(R u94 Z716 94),Z1886,Z2652,Z3915⟩,⟨Z917,Z2059,(R u127 Z2852 127),Z4004⟩⟩,⟨⟨⟨Z335,Z4134,Z335,Z335⟩,(R u96 Z1228 96),Z2268,Z3325⟩,⟨Z587,(R u98 Z1731 98),(R (R Z2456 u47 47) u64 64),Z3765⟩,⟨(R Z773 u95 95),(R u98 Z1937 98),Z2697,Z3936⟩,⟨(R u82 Z999 82),Z2103,(R Z2911 u128 128),Z4027⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
