import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2456446 : Store4 := (node (node (node (node (node (node (lf 286727) (lf 3506539) (lf 286727) (lf 286727)) (lf 53328528777241) (lf 118211393151111) (lf 7047274567)) (node (node (lf 43432789794823) (lf 128653061865496) (lf 43432789794823) (lf 43432789794823)) (lf 8633859947400709554314) (lf 936862535504150670) (lf 1695919)) (node (node (lf 29139004497941) (lf 16912449571) (lf 29139004497941) (lf 29139004497941)) (lf 3825639445) (lf 5973401623) (lf 1121530463204868280)) (node (node (lf 102815008792731) (lf 119861129461846) (lf 102815008792731) (lf 102815008792731)) (lf 68723839311931) (lf 68725987057755) (lf 3195187))) (node (node (node (lf 13355786375) (lf 3342709) (lf 13355786375) (lf 13355786375)) (lf 368675) (lf 14564335817) (lf 62129454243881)) (node (node (lf 113811198697607) (lf 126454307012636) (lf 113811198697607) (lf 113811198697607)) (lf 12684992653) (lf 132506252353741) (lf 13651113095330339110962)) (node (node (lf 87421443301523) (lf 16912859260) (lf 87421443301523) (lf 87421443301523)) (lf 12416508055) (lf 53332287348821) (lf 3187075)) (node (node (lf 8043618172539944263826) (lf 133055537627226) (lf 8043618172539944263826) (lf 8043618172539944263826)) (lf 139101174472885) (lf 139103053766869) (lf 3195205))) (node (node (node (lf 110511187435657) (lf 85771570872336) (lf 110511187435657) (lf 110511187435657)) (lf 11342766215) (lf 129207314800843) (lf 1630362445917274154)) (node (node (lf 114910844559497) (lf 15369224222) (lf 114910844559497) (lf 114910844559497)) (lf 97318524526737) (lf 118211795902611) (lf 136905641320629)) (node (node (lf 7895918115861830975622) (lf 117660629778496) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 12953526441) (lf 123709622509721) (lf 3457297)) (node (node (lf 121508719730837) (lf 16241279077) (lf 121508719730837) (lf 121508719730837)) (lf 1441187618913386528) (lf 9298154428528259072156) (lf 3277139))) (node (node (node (lf 7453250302387237781643) (lf 133050571571216) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 12416524425) (lf 13758980237) (lf 139104127639725)) (node (node (lf 5570256915) (lf 14362001443) (lf 5570256915) (lf 5570256915)) (lf 63225878437907) (lf 7852466261) (lf 2039929)) (node (node (lf 972878684850651272) (lf 15704342595) (lf 972878684850651272) (lf 972878684850651272)) (lf 1414163272303001626) (lf 51133398212635) (lf 3408159)) (node (node (lf 10671571094) (lf 136355548954736) (lf 10671571094) (lf 10671571094)) (lf 1876169) (lf 1859683) (lf 3408225)))) (node (node (node (node (lf 1204359) (lf 3342701) (lf 1204359) (lf 1204359)) (lf 35736342700049) (lf 1646665) (lf 128108608643271)) (node (node (lf 113809185431691) (lf 138548666662936) (lf 113809185431691) (lf 113809185431691)) (lf 3020251149) (lf 53331750412361) (lf 1657386792527921200)) (node (node (lf 117108257235091) (lf 1425475) (lf 117108257235091) (lf 117108257235091)) (lf 93091568025198314593337364) (lf 12617969311018801217558) (lf 1711436585663037532)) (node (node (lf 102814874558603) (lf 126458199326806) (lf 102814874558603) (lf 102814874558603)) (lf 68723839311901) (lf 68725718605901) (lf 3391803))) (node (node (node (lf 11208417415) (lf 3424633) (lf 11208417415) (lf 11208417415)) (lf 1384611) (lf 14564270217) (lf 136904835915977)) (node (node (lf 7600842263877932630150) (lf 136349911810076) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 97318524510375) (lf 132506252353681) (lf 134156727894226)) (node (node (lf 10671562903) (lf 117660227125306) (lf 10671562903) (lf 10671562903)) (lf 101167016493206) (lf 48934106505241) (lf 3293443)) (node (node (lf 1286173) (lf 15369764960) (lf 1286173) (lf 1286173)) (lf 139100905971869) (lf 139103053766813) (lf 3342661))) (node (node (node (lf 1812062219) (lf 102264245534736) (lf 1812062219) (lf 1812062219)) (lf 15503515783) (lf 981897982156300426) (lf 1062978719843958954)) (node (node (lf 936845489248256140) (lf 133051511095326) (lf 936845489248256140) (lf 936845489248256140)) (lf 106114751783057) (lf 120410953375891) (lf 139104933028021)) (node (node (lf 48932092846103) (lf 15369502784) (lf 48932092846103) (lf 48932092846103)) (lf 16711622825) (lf 136904298930389) (lf 3162391)) (node (node (lf 990895282651873420) (lf 16912449637) (lf 990895282651873420) (lf 990895282651873420)) (lf 106115490054320) (lf 53332555800609) (lf 3424599))) (node (node (node (lf 112709673787531) (lf 86871619387416) (lf 112709673787531) (lf 112709673787531)) (lf 58827831877675) (lf 15906611405) (lf 132507057627309)) (node (node (lf 10403094675) (lf 15033172003) (lf 10403094675) (lf 10403094675)) (lf 16308936883) (lf 14832804051) (lf 8121032793)) (node (node (lf 32437673631771) (lf 16912449603) (lf 32437673631771) (lf 32437673631771)) (lf 103916399648923) (lf 1558295504352788506) (lf 3522847)) (node (node (lf 18144022470681) (lf 138555109113976) (lf 18144022470681) (lf 18144022470681)) (lf 125358554317000) (lf 1089997568963535010) (lf 3514795)))) (node (node (node (node (lf 1335443) (lf 3457393) (lf 1335443) (lf 1335443)) (lf 319523) (lf 4899528713) (lf 15504007367)) (node (node (lf 96217938927759) (lf 102265050841116) (lf 96217938927759) (lf 96217938927759)) (lf 7315365933) (lf 62128917192781) (lf 16175145137)) (node (node (lf 954862087519248530) (lf 15033811040) (lf 954862087519248530) (lf 954862087519248530)) (lf 12685090997) (lf 118211661586583) (lf 139104664527069)) (node (node (lf 120407194820755) (lf 136353804124246) (lf 120407194820755) (lf 120407194820755)) (lf 106115557187741) (lf 53332555767837) (lf 3350935))) (node (node (node (lf 1122313) (lf 3375485) (lf 1122313) (lf 1122313)) (lf 1482921) (lf 50033081294923) (lf 136904835670185)) (node (node (lf 1187857) (lf 102265185058846) (lf 1187857) (lf 1187857)) (lf 11745452175) (lf 50033618231379) (lf 133605831098546)) (node (node (lf 14429659287) (lf 126456320278586) (lf 14429659287) (lf 14429659287)) (lf 35737953542169) (lf 53332287234073) (lf 3514795)) (node (node (lf 85837127537679366701088780) (lf 133055940280416) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 9298023808194401697948) (lf 123709890863261) (lf 3408201))) (node (node (node (lf 10403029131) (lf 117657408552976) (lf 10403029131) (lf 10403029131)) (lf 7046897705) (lf 6241755211) (lf 62129722712109)) (node (node (lf 1543675923) (lf 1425571) (lf 1543675923) (lf 1543675923)) (lf 132503030833297) (lf 981902380739747986) (lf 9298276040562678857908)) (node (node (lf 84628054252200188107210760) (lf 133053792796736) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 136901614280857) (lf 123709622395033) (lf 3424537)) (node (node (lf 18144022454287) (lf 133056342933606) (lf 18144022454287) (lf 18144022454287)) (lf 581699) (lf 1585320401054597152) (lf 3359067))) (node (node (node (lf 112710479126669) (lf 105563317338136) (lf 112710479126669) (lf 112710479126669)) (lf 96218878664843) (lf 1695823) (lf 1974503)) (node (node (lf 14161207443) (lf 15704342563) (lf 14161207443) (lf 14161207443)) (lf 16308986035) (lf 16443449557) (lf 13872496542763149099064)) (node (node (lf 32437673615379) (lf 13825253454) (lf 32437673615379) (lf 32437673615379)) (lf 103366643826858) (lf 120960977617098) (lf 3260709)) (node (lf 18144022437905) (lf 56630687948871) (lf 893029) (lf 3309923)))) (node (node (node (node (lf 4764852231) (lf 3539315) (lf 4764852231) (lf 4764852231)) (lf 1368227) (lf 14027399367) (lf 1044962122311188646)) (node (node (lf 113810124955787) (lf 117658213859356) (lf 113810124955787) (lf 113810124955787)) (lf 11611234445) (lf 123709085573325) (lf 7852679251)) (node (node (lf 47830836387863) (lf 15704899690) (lf 47830836387863) (lf 47830836387863)) (lf 16443220149) (lf 972895731106496662) (lf 139104597278908)) (node (node (lf 120409073868947) (lf 15369715802) (lf 120409073868947) (lf 120409073868947)) (lf 103916399599773) (lf 123709890978005) (lf 3506497))) (node (node (node (lf 9740205152083120300038) (lf 3506557) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 1876149) (lf 99740291179273090748661770) (lf 59930564976683)) (node (node (lf 82209907429036952849072140) (lf 117658348077086) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 62126769446957) (lf 63228026183699) (lf 112434528969722038816768052)) (node (node (lf 10671546503) (lf 136351925076026) (lf 10671546503) (lf 10671546503)) (lf 11511308765289616048152) (lf 136903762043093) (lf 3244301)) (node (node (lf 103914386186389) (lf 15436914790) (lf 103914386186389) (lf 103914386186389)) (lf 1581121) (lf 9298167940976811344076) (lf 3457359))) (node (node (node (lf 13624270987) (lf 15369109520) (lf 13624270987) (lf 13624270987)) (lf 15637749927) (lf 7315496973) (lf 110016824881924623227781164)) (node (node (lf 1812127763) (lf 12886237248) (lf 1812127763) (lf 1812127763)) (lf 132504104607889) (lf 5973385299) (lf 942183)) (node (node (lf 828746454143238280) (lf 14362001475) (lf 828746454143238280) (lf 828746454143238280)) (lf 9150449853405299277976) (lf 8265118743802991411352) (lf 3391773)) (node (node (lf 1288047087694561294) (lf 133056611369066) (lf 1288047087694561294) (lf 1288047087694561294)) (lf 696393) (lf 15101296856) (lf 3539291))) (node (node (node (lf 1171471) (lf 119856968712216) (lf 1171471) (lf 1171471)) (lf 102816082649227) (lf 1504246261309030414) (lf 1925327)) (node (node (lf 7748434236364146507923) (lf 16241279011) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1482805) (lf 9003002018649834406036) (lf 136904835801273)) (node (node (lf 50031738740763) (lf 131955220676686) (lf 50031738740763) (lf 50031738740763)) (lf 1548349) (lf 120410617757850) (lf 3244331)) (node (lf 53328528793617) (lf 118211393167559) (lf 1941733) (lf 3342697))))) (node (node (node (node (node (lf 155659) (lf 3539307) (lf 155659) (lf 155659)) (lf 35736342732817) (lf 127008023044231) (lf 6913024071)) (node (node (lf 9961593089371192508422) (lf 131951596797976) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 8633913990596238000266) (lf 1712209) (lf 1080992568866095278)) (node (node (lf 46731190542357) (lf 16912769148) (lf 46731190542357) (lf 46731190542357)) (lf 7852204085) (lf 5839151175) (lf 136904768684216)) (node (node (lf 120407194837147) (lf 123159664394326) (lf 120407194837147) (lf 120407194837147)) (lf 33539064504349) (lf 53332555816989) (lf 3473717))) (node (node (node (lf 10134610055) (lf 3252619) (lf 10134610055) (lf 10134610055)) (lf 434211) (lf 15638077641) (lf 66528037642313)) (node (node (lf 113811198828687) (lf 128653330300956) (lf 113811198828687) (lf 113811198828687)) (lf 15906349229) (lf 123709085556881) (lf 134706483716307)) (node (node (lf 10268893331) (lf 105565599039546) (lf 10268893331) (lf 10268893331)) (lf 12013854871) (lf 53332287348809) (lf 3195139)) (node (node (lf 8043618172539944263818) (lf 136354072559706) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 106115557073053) (lf 121510733455517) (lf 3227973))) (node (node (node (lf 900812294115631238) (lf 86871082516496) (lf 900812294115631238) (lf 900812294115631238)) (lf 15503532199) (lf 120410416439435) (lf 1630361895557480490)) (node (node (lf 792713258540826760) (lf 126454441230366) (lf 792713258540826760) (lf 792713258540826760)) (lf 132503030849709) (lf 133605361361107) (lf 139104664576213)) (node (node (lf 1253401) (lf 119859653066816) (lf 1253401) (lf 1253401)) (lf 12953526425) (lf 136903762043081) (lf 3490065)) (node (node (lf 846763051944411276) (lf 16242221170) (lf 846763051944411276) (lf 846763051944411276)) (lf 1441187618644951072) (lf 9298167940976408625308) (lf 3293523))) (node (node (node (lf 9887797121270329483274) (lf 136349106503696) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 15637881001) (lf 14832771277) (lf 130307900154029)) (node (node (lf 5570453523) (lf 14362632278) (lf 5570453523) (lf 5570453523)) (lf 11289920812058490978322) (lf 5973385237) (lf 8121131113)) (node (node (lf 1269787) (lf 16107044931) (lf 1269787) (lf 1269787)) (lf 1414163272302936090) (lf 1558296054712647754) (lf 3440927)) (node (node (lf 10671571086) (lf 138554572243056) (lf 10671571086) (lf 10671571086)) (lf 1745101) (lf 106994141352965631956762658) (lf 3440993)))) (node (node (node (node (lf 1335431) (lf 3285391) (lf 1335431) (lf 1335431)) (lf 53328528744465) (lf 5436416071) (lf 128108608643239)) (node (node (lf 87420906365063) (lf 86871887822876) (lf 87420906365063) (lf 87420906365063)) (lf 7315234859) (lf 62128917192783) (lf 1657386792527724592)) (node (node (lf 99516339658901) (lf 13825851470) (lf 99516339658901) (lf 99516339658901)) (lf 12416622771) (lf 119311441748167) (lf 1711436585663037500)) (node (node (lf 120407060603019) (lf 128657222615126) (lf 120407060603019) (lf 120407060603019)) (lf 95509714816837451367415836) (lf 51133398229021) (lf 3506491))) (node (node (node (lf 13355901063) (lf 3449251) (lf 13355901063) (lf 13355901063)) (lf 1417379) (lf 15638012041) (lf 136904835915945)) (node (node (lf 7600842271574581174410) (lf 138548935098396) (lf 7600842271574581174410) (lf 7600842271574581174410)) (lf 11879702695) (lf 8855446076609906966728) (lf 134156727894194)) (node (node (lf 118208171548823) (lf 119859250413626) (lf 118208171548823) (lf 118208171548823)) (lf 12349390998) (lf 66526963769429) (lf 3326211)) (node (node (lf 51129237069837) (lf 126458870415456) (lf 51129237069837) (lf 51129237069837)) (lf 139100905906333) (lf 139103322218709) (lf 3162439))) (node (node (node (lf 5033287691) (lf 105562780467216) (lf 5033287691) (lf 5033287691)) (lf 8486285992611741450374) (lf 1053955576194228362) (lf 1941613)) (node (node (lf 936845489248256136) (lf 136350046027806) (lf 936845489248256136) (lf 936845489248256136)) (lf 132504104607919) (lf 133605092909203) (lf 9298276040563618513076)) (node (node (lf 48932092846089) (lf 126456722931776) (lf 48932092846089) (lf 48932092846089)) (lf 16711622809) (lf 123709622493337) (lf 3211543)) (node (node (lf 8117414155484147122316) (lf 16913309820) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 12953551032) (lf 1585320401323098192) (lf 3178841))) (node (node (node (lf 95118293049483) (lf 10939990040) (lf 95118293049483) (lf 95118293049483)) (lf 58827831861259) (lf 14832738445) (lf 139104127393965)) (node (node (lf 14161191059) (lf 15033720928) (lf 14161191059) (lf 14161191059)) (lf 102816485367955) (lf 16443416787) (lf 8121032761)) (node (node (lf 50029859676187) (lf 117661569302606) (lf 50029859676187) (lf 50029859676187)) (lf 103916399583387) (lf 121510733439179) (lf 3178789)) (node (lf 18144022470673) (lf 1630279) (lf 1089999767986790562) (lf 3539297)))) (node (node (node (node (lf 89070240874630) (lf 3482023) (lf 89070240874630) (lf 89070240874630)) (lf 352291) (lf 5973352521) (lf 15504007335)) (node (node (lf 113810124972175) (lf 105563585773596) (lf 113810124972175) (lf 113810124972175)) (lf 7315234829) (lf 62127843418129) (lf 1085497268139327664)) (node (node (lf 1237015) (lf 1425509) (lf 1237015) (lf 1237015)) (lf 12416622741) (lf 118761685926086) (lf 139104664395965)) (node (node (lf 102815008776331) (lf 138552827412566) (lf 102815008776331) (lf 102815008776331)) (lf 139101174472891) (lf 68725987057741) (lf 3375425))) (node (node (node (lf 13745036271623) (lf 3391869) (lf 13745036271623) (lf 13745036271623)) (lf 1876137) (lf 58829979639883) (lf 8855486620552901755048)) (node (node (lf 44531361898509) (lf 105563719991326) (lf 44531361898509) (lf 44531361898509)) (lf 11745419407) (lf 63228026200147) (lf 2007157)) (node (node (lf 10671546515) (lf 128655343566906) (lf 10671546515) (lf 10671546515)) (lf 35737953443865) (lf 66526963769369) (lf 3547567)) (node (node (lf 85837127663781805736280084) (lf 136354475212896) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 9298023808194401632412) (lf 139103322218653) (lf 3342667))) (node (node (node (lf 13624254603) (lf 119856431841296) (lf 13624254603) (lf 13624254603)) (lf 11879653543) (lf 7315529805) (lf 68726792478797)) (node (node (lf 1812111379) (lf 12482723875) (lf 1812111379) (lf 1812111379)) (lf 106114751733905) (lf 1089988771796639890) (lf 991347)) (node (node (lf 84122774184073) (lf 136352327729216) (lf 84122774184073) (lf 84122774184073)) (lf 106115288604825) (lf 136904298930329) (lf 3522841)) (node (node (lf 17044242358287) (lf 136354877866086) (lf 17044242358287) (lf 17044242358287)) (lf 614467) (lf 12986944727638820388896) (lf 3391835))) (node (node (node (lf 112711552966797) (lf 10201096216) (lf 112711552966797) (lf 112711552966797)) (lf 102815948431499) (lf 43435743043599) (lf 1974479)) (node (node (lf 12013756563) (lf 15704809578) (lf 12013756563) (lf 12013756563)) (lf 16308920467) (lf 14564368533) (lf 136905641238745)) (node (node (lf 50029859659795) (lf 15369617486) (lf 50029859659795) (lf 50029859659795)) (lf 103366643826842) (lf 990912328639266970) (lf 3309861)) (node (lf 35736342749209) (lf 47834057990151) (lf 958565) (lf 3342691)))) (node (node (node (node (lf 4764917767) (lf 3178869) (lf 4764917767) (lf 4764917767)) (lf 1400995) (lf 14564270279) (lf 1908841)) (node (node (lf 113811198697611) (lf 119857237147676) (lf 113811198697611) (lf 113811198697611)) (lf 15906218155) (lf 123709085573321) (lf 7852679219)) (node (node (lf 47830836371475) (lf 16107552880) (lf 47830836371475) (lf 47830836371475)) (lf 16443154581) (lf 118761685827734) (lf 139104060407996)) (node (node (lf 120409073868939) (lf 126458467762266) (lf 120409073868939) (lf 120409073868939)) (lf 139100906021037) (lf 123709890977997) (lf 3522881))) (node (node (node (lf 84122371432583) (lf 3539325) (lf 84122371432583) (lf 84122371432583)) (lf 1026919682631073954) (lf 120410416455883) (lf 58830516477995)) (node (node (lf 82209907429036952849072136) (lf 119857371365406) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 62126769446953) (lf 102158438002440724053245970) (lf 112434676543674628493180980)) (node (node (lf 118208171532423) (lf 138550948364346) (lf 118208171532423) (lf 118208171532423)) (lf 12953526453) (lf 119311441764505) (lf 3293453)) (node (node (lf 121506572230805) (lf 15705350250) (lf 121506572230805) (lf 121506572230805)) (lf 35738221944865) (lf 8265136760400524181660) (lf 3490127))) (node (node (node (lf 11476885643) (lf 126453501706256) (lf 11476885643) (lf 11476885643)) (lf 12416589993) (lf 14027432139) (lf 132507057873101)) (node (node (lf 3422740499) (lf 1335363) (lf 3422740499) (lf 3422740499)) (lf 8855234388183685070992) (lf 6241820755) (lf 942167)) (node (node (lf 972861642219094152) (lf 14630469699) (lf 972861642219094152) (lf 972861642219094152)) (lf 1531963) (lf 9150562459341049888920) (lf 3490077)) (node (node (lf 1288046537603203086) (lf 136355146301546) (lf 1288046537603203086) (lf 1288046537603203086)) (lf 11953940565911115726914) (lf 15101296848) (lf 3244381))) (node (node (node (lf 43431850270727) (lf 123155503644696) (lf 43431850270727) (lf 43431850270727)) (lf 129205167055019) (lf 1504245711217672206) (lf 1925295)) (node (node (lf 1220629) (lf 16241680498) (lf 1220629) (lf 1220629)) (lf 3825639475) (lf 1761367) (lf 136905574121688)) (node (node (lf 85231410240267290920763402) (lf 133054732320846) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 35738222026805) (lf 1810525) (lf 3309867)) (node (lf 53330676293663) (lf 127008023060679) (lf 2007269) (lf 3359083))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 3244397) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 53328528777233) (lf 1035941177416278150) (lf 13208337187768711561254)) (node (node (lf 87420906365067) (lf 133051108442136) (lf 87420906365067) (lf 87420906365067)) (lf 1417261) (lf 53331750412365) (lf 1974385)) (node (node (lf 10182981059645553156114) (lf 12483674170) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 7852236853) (lf 5839151127) (lf 1121530463204868280)) (node (node (lf 102814874558611) (lf 14362124374) (lf 102814874558611) (lf 102814874558611)) (lf 68723570860061) (lf 68725718605909) (lf 3211577))) (node (node (node (lf 11208351879) (lf 3309943) (lf 11208351879) (lf 11208351879)) (lf 368681) (lf 14027399305) (lf 108807751456828358694338600)) (node (node (lf 6420178585566483398790) (lf 131951865233436) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 15906218125) (lf 132506252353737) (lf 134706483585203)) (node (node (lf 118207768879251) (lf 12482797626) (lf 118207768879251) (lf 118207768879251)) (lf 12349489318) (lf 66526963769431) (lf 3227907)) (node (node (lf 8043618171440365453450) (lf 138553095848026) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 139101174472877) (lf 139103053766861) (lf 3260741))) (node (node (node (lf 900812294652502150) (lf 10939924496) (lf 900812294652502150) (lf 900812294652502150)) (lf 11745419399) (lf 129207314768011) (lf 15906726115)) (node (node (lf 936828446616682632) (lf 128653464518686) (lf 936828446616682632) (lf 936828446616682632)) (lf 106114751783081) (lf 133604958691475) (lf 139104664576181)) (node (node (lf 48929945346069) (lf 123158187999296) (lf 48929945346069) (lf 48929945346069)) (lf 16711688377) (lf 119311441666201) (lf 3424531)) (node (node (lf 990878240020267148) (lf 16643981413) (lf 990878240020267148) (lf 990878240020267148)) (lf 11806208974138999439392) (lf 1843297) (lf 3342675))) (node (node (node (lf 86321394720907) (lf 138548129792016) (lf 86321394720907) (lf 86321394720907)) (lf 15637749897) (lf 15906513101) (lf 139104396091597)) (node (node (lf 82814444134824463330082835) (lf 14630469667) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 12550840499) (lf 7852433429) (lf 8121131097)) (node (node (lf 17044376608787) (lf 16241279043) (lf 17044376608787) (lf 17044376608787)) (lf 1414162721943142426) (lf 1558296054712647706) (lf 3473695)) (node (node (lf 10671538318) (lf 136355683172466) (lf 10671538318) (lf 10671538318)) (lf 1876173) (lf 133606435250403) (lf 3473761)))) (node (node (node (node (lf 1204363) (lf 3375473) (lf 1204363) (lf 1204363)) (lf 53330676293657) (lf 5973286983) (lf 15638257863)) (node (node (lf 96216999387271) (lf 10940022812) (lf 96216999387271) (lf 96216999387271)) (lf 4094042157) (lf 53331750412305) (lf 1657386792259289136)) (node (node (lf 117108525703317) (lf 14362722390) (lf 117108525703317) (lf 117108525703317)) (lf 12685058227) (lf 119311441748119) (lf 1711436585662906428)) (node (node (lf 120409073885339) (lf 131955757547606) (lf 120409073885339) (lf 120409073885339)) (lf 106115557187765) (lf 68725718605853) (lf 3522875))) (node (node (node (lf 13356032135) (lf 3187075) (lf 13356032135) (lf 13356032135)) (lf 1482915) (lf 8560262142083443769480) (lf 136905372803273)) (node (node (lf 7600842271574581174406) (lf 10940039198) (lf 7600842271574581174406) (lf 7600842271574581174406)) (lf 96218744414351) (lf 8855378520966094717072) (lf 134156727763122)) (node (node (lf 10268893319) (lf 123157785346106) (lf 10268893319) (lf 10268893319)) (lf 11946737814) (lf 53332287332377) (lf 3350935)) (node (node (lf 51131384569883) (lf 128657893703776) (lf 51131384569883) (lf 51131384569883)) (lf 7084401006900703232156) (lf 123709890928797) (lf 3211591))) (node (node (node (lf 5033385995) (lf 9664225296) (lf 5033385995) (lf 5033385995)) (lf 3825606697) (lf 1679437) (lf 68727060930667)) (node (node (lf 936845489248239752) (lf 138549069316126) (lf 936845489248239752) (lf 936845489248239752)) (lf 106114751766673) (lf 133605361344659) (lf 9150688575524852891828)) (node (node (lf 84628054144109948558278664) (lf 128655746220096) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 106115288703129) (lf 136903762026649) (lf 3277079)) (node (node (lf 990895282651824268) (lf 128658296356966) (lf 990895282651824268) (lf 990895282651824268)) (lf 12953551024) (lf 1585320401323098144) (lf 3211609))) (node (node (node (lf 112710479093899) (lf 11678187544) (lf 112710479093899) (lf 112710479093899)) (lf 10994520700901422022666) (lf 15906480269) (lf 8855504637150434525356)) (node (node (lf 10403111059) (lf 15435874339) (lf 10403111059) (lf 10403111059)) (lf 133603213615283) (lf 14295916693) (lf 8120901689)) (node (node (lf 50029725442067) (lf 119860592590926) (lf 50029725442067) (lf 50029725442067)) (lf 102816351084699) (lf 121510733439131) (lf 3195173)) (node (lf 35736342749213) (lf 47834058006599) (lf 827491) (lf 3162467)))) (node (node (node (node (lf 1105927) (lf 3506545) (lf 1105927) (lf 1105927)) (lf 417827) (lf 7047159881) (lf 127008828350631)) (node (node (lf 113811198713999) (lf 10469531676) (lf 113811198713999) (lf 113811198713999)) (lf 11879686315) (lf 62128917192777) (lf 1990771)) (node (node (lf 17044108140563) (lf 1876142) (lf 17044108140563) (lf 17044108140563)) (lf 16443187381) (lf 972895731106496662) (lf 139104597410012)) (node (node (lf 120407194820747) (lf 123159932829786) (lf 120407194820747) (lf 120407194820747)) (lf 103916399665309) (lf 68725987057693) (lf 3408193))) (node (node (node (lf 40133852274697) (lf 3416479) (lf 40133852274697) (lf 40133852274697)) (lf 1482925) (lf 50033081278475) (lf 9150666052578913616040)) (node (node (lf 26940249612303) (lf 10603749406) (lf 26940249612303) (lf 26940249612303)) (lf 792729753094504590) (lf 63228026216531) (lf 68727597867123)) (node (node (lf 118208171532435) (lf 131953878499386) (lf 118208171532435) (lf 118208171532435)) (lf 66524816023593) (lf 103972048106303450790821912) (lf 3383707)) (node (node (lf 85837127663781805736280076) (lf 138553498501216) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 9298010295745849426076) (lf 139103053717661) (lf 3359055))) (node (node (node (lf 10403045515) (lf 123154966773776) (lf 10403045515) (lf 10403045515)) (lf 12416524455) (lf 5436448781) (lf 68726792478765)) (node (node (lf 3422724115) (lf 12483584058) (lf 3422724115) (lf 3422724115)) (lf 132504104607913) (lf 1089990970819895442) (lf 991335)) (node (node (lf 119309428007061) (lf 138551351017536) (lf 119309428007061) (lf 119309428007061)) (lf 136902151184553) (lf 136903761928345) (lf 3244315)) (node (node (lf 1288047087694594070) (lf 138553901154406) (lf 1288047087694594070) (lf 1288047087694594070)) (lf 680003) (lf 123709890961617) (lf 3473755))) (node (node (node (lf 918820095555379338) (lf 113259898847256) (lf 918820095555379338) (lf 918820095555379338)) (lf 129205167038635) (lf 1504246261309063238) (lf 1974447)) (node (node (lf 14161240211) (lf 16107044899) (lf 14161240211) (lf 14161240211)) (lf 133603213598867) (lf 16443482325) (lf 136905641238713)) (node (node (lf 32437673615371) (lf 126457662455886) (lf 32437673615371) (lf 32437673615371)) (lf 103366643761306) (lf 120960977617050) (lf 3326245)) (node (lf 53328528793625) (lf 56630151012359) (lf 1876195) (lf 3359079)))) (node (node (node (node (lf 9597689991) (lf 3277173) (lf 9597689991) (lf 9597689991)) (lf 1466531) (lf 15638012103) (lf 66528037642343)) (node (node (lf 96217938911367) (lf 123155772080156) (lf 96217938911367) (lf 96217938911367)) (lf 12685025453) (lf 123709085573265) (lf 7718330451)) (node (node (lf 47830836371463) (lf 16241770610) (lf 47830836371463) (lf 47830836371463)) (lf 12416606375) (lf 118211594469526) (lf 1139544861982818492)) (node (node (lf 6862900449933387776138) (lf 128657491050586) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 139100906021021) (lf 139103322218715) (lf 3547567))) (node (node (node (lf 110511187370119) (lf 3383707) (lf 110511187370119) (lf 110511187370119)) (lf 1324080283297005574) (lf 129207314784459) (lf 1630362445917470794)) (node (node (lf 114908697059465) (lf 123155906297886) (lf 114908697059465) (lf 114908697059465)) (lf 62126769446929) (lf 120410953392339) (lf 139104933028083)) (node (node (lf 14429708439) (lf 12885450816) (lf 14429708439) (lf 14429708439)) (lf 12416622745) (lf 123709622509769) (lf 3326221)) (node (node (lf 121508719730843) (lf 16107044965) (lf 121508719730843) (lf 121508719730843)) (lf 1441187618913452080) (lf 9298167940976811344028) (lf 3539279))) (node (node (node (lf 13624369291) (lf 128652524994576) (lf 13624369291) (lf 13624369291)) (lf 11879653513) (lf 14832738507) (lf 132507057873069)) (node (node (lf 5570224147) (lf 13825064995) (lf 5570224147) (lf 5570224147)) (lf 1466419) (lf 7852433491) (lf 843863)) (node (node (lf 972878684850667668) (lf 15033172035) (lf 972878684850667668) (lf 972878684850667668)) (lf 33539064422427) (lf 9150593986187708924056) (lf 3522845)) (node (node (lf 87421577519247) (lf 138554169589866) (lf 87421577519247) (lf 87421577519247)) (lf 1679561) (lf 15101264080) (lf 3318163))) (node (node (node (lf 43432789811215) (lf 15369175064) (lf 43432789811215) (lf 43432789811215)) (lf 129204361715851) (lf 14027448519) (lf 1892559)) (node (node (lf 15944596496403) (lf 16643981347) (lf 15944596496403) (lf 15944596496403)) (lf 3557187605) (lf 5973401683) (lf 136905574121656)) (node (node (lf 87421711769747) (lf 136353267253326) (lf 87421711769747) (lf 87421711769747)) (lf 35738222026797) (lf 53332555817045) (lf 3326251)) (node (lf 18143888220177) (lf 118210990497927) (lf 1892455) (lf 3391851))))) (node (node (node (node (node (lf 1138823) (lf 3260781) (lf 1138823) (lf 1138823)) (lf 53330676293661) (lf 1035945575462789254) (lf 15638257891)) (node (node (lf 96216999387275) (lf 136349643374616) (lf 96216999387275) (lf 96216999387275)) (lf 3288703019) (lf 62127843434573) (lf 1657386792527921232)) (node (node (lf 86321931657363) (lf 12886327360) (lf 86321931657363) (lf 86321931657363)) (lf 7852171285) (lf 5839052823) (lf 2072701)) (node (node (lf 120407060603027) (lf 15369683030) (lf 120407060603027) (lf 120407060603027)) (lf 68723839311925) (lf 51133398294557) (lf 3359035))) (node (node (node (lf 13355835527) (lf 3342711) (lf 13355835527) (lf 13355835527)) (lf 10773348927599370633250) (lf 15638143177) (lf 136905372803303)) (node (node (lf 7600770206283894702214) (lf 133051376877596) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 8707709976289488486540) (lf 123709085524113) (lf 133605898215603)) (node (node (lf 87421443301511) (lf 113262180548666) (lf 87421443301511) (lf 87421443301511)) (lf 12349489302) (lf 53332287348761) (lf 3260675)) (node (node (lf 8043618172539877081226) (lf 15033213024) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 139101174472861) (lf 121510733389981) (lf 3293509))) (node (node (node (lf 1138699) (lf 11678122000) (lf 1138699) (lf 1138699)) (lf 15503581351) (lf 1053962173398221003) (lf 15772442795)) (node (node (lf 7674638247921714299016) (lf 131951999451166) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 97318524493969) (lf 133605361377491) (lf 139104933028053)) (node (node (lf 48929945346057) (lf 12885729344) (lf 48929945346057) (lf 48929945346057)) (lf 12416524441) (lf 136903762043033) (lf 3277077)) (node (node (lf 990895282651873428) (lf 16644874360) (lf 990895282651873428) (lf 990895282651873428)) (lf 106115557171377) (lf 53332555800657) (lf 3359063))) (node (node (node (lf 95117487743115) (lf 85772107743256) (lf 95117487743115) (lf 95117487743115)) (lf 1400875) (lf 14027432077) (lf 139104396091565)) (node (node (lf 10134659219) (lf 14631067738) (lf 10134659219) (lf 10134659219)) (lf 12148170899) (lf 14564368595) (lf 8121131065)) (node (node (lf 17044376608779) (lf 16643981379) (lf 17044376608779) (lf 17044376608779)) (lf 103916399648939) (lf 1558296054712582170) (lf 3490079)) (node (node (lf 87421510402190) (lf 138554706460786) (lf 87421510402190) (lf 87421510402190)) (lf 1876181) (lf 1053968771944571042) (lf 3490145)))) (node (node (node (node (lf 1335435) (lf 3408241) (lf 1335435) (lf 1335435)) (lf 53330676293649) (lf 7047028807) (lf 128108608413863)) (node (node (lf 113809185431687) (lf 11678220316) (lf 113809185431687) (lf 113809185431687)) (lf 3288702989) (lf 62127843434513) (lf 16175145169)) (node (node (lf 954862087250813074) (lf 14631157850) (lf 954862087250813074) (lf 954862087250813074)) (lf 16443154611) (lf 119311441649815) (lf 1711436585126035516)) (node (node (lf 102815008776339) (lf 133055269191766) (lf 102815008776339) (lf 102815008776339)) (lf 106115557187757) (lf 68725987057749) (lf 3326269))) (node (node (node (lf 7305658333200028598407) (lf 3219847) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1417385) (lf 1663051) (lf 136905372803241)) (node (node (lf 7600842271574514024582) (lf 11678236702) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 11745452199) (lf 1728595) (lf 1099011914909499570)) (node (node (lf 118207768879239) (lf 15369453626) (lf 118207768879239) (lf 118207768879239)) (lf 1515577) (lf 66526963769417) (lf 3482023)) (node (node (lf 85835946946058649289785356) (lf 131956428636256) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 9298023808194401697964) (lf 139103322218701) (lf 3342663))) (node (node (node (lf 9597722763) (lf 113259361976336) (lf 9597722763) (lf 9597722763)) (lf 7046832169) (lf 5436448843) (lf 62129722712141)) (node (node (lf 1204243) (lf 1425443) (lf 1204243) (lf 1204243)) (lf 132504104607917) (lf 1089990970954121427) (lf 9298262528114529304756)) (node (node (lf 84628054252200188107210772) (lf 131954281152576) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 136902151184565) (lf 136904298930377) (lf 3375385)) (node (node (lf 1302559) (lf 131956831289446) (lf 1302559) (lf 1302559)) (lf 12953518256) (lf 1585320401323032608) (lf 3277145))) (node (node (node (lf 95118293082253) (lf 102264782405656) (lf 95118293082253) (lf 95118293082253)) (lf 102816082665643) (lf 8707854109071898132620) (lf 1974507)) (node (node (lf 12013723795) (lf 15436374118) (lf 12013723795) (lf 12013723795)) (lf 12550824083) (lf 14832836821) (lf 66527500640313)) (node (node (lf 50031738724379) (lf 123159127523406) (lf 50031738724379) (lf 50031738724379)) (lf 846779546229620890) (lf 121510733373595) (lf 3227941)) (node (lf 53328528793629) (lf 56630151028807) (lf 860261) (lf 3260771)))) (node (node (node (node (lf 1543626759) (lf 3539313) (lf 1543626759) (lf 1543626759)) (lf 811043) (lf 99135754527527676485877768) (lf 15503777959)) (node (node (lf 96217938911371) (lf 113260167282716) (lf 96217938911371) (lf 96217938911371)) (lf 12684992683) (lf 62128917192721) (lf 7852679267)) (node (node (lf 17044108140551) (lf 15436464230) (lf 17044108140551) (lf 17044108140551)) (lf 12685058197) (lf 118761685926038) (lf 139104597409980)) (node (node (lf 120409073901723) (lf 14630559834) (lf 120409073901723) (lf 120409073901723)) (lf 139100906021045) (lf 105181121517887267174711324) (lf 3473729))) (node (node (node (lf 40134926082057) (lf 3473789) (lf 40134926082057) (lf 40134926082057)) (lf 1876141) (lf 58829174300683) (lf 59930565173323)) (node (node (lf 44533509398541) (lf 113260301500446) (lf 44533509398541) (lf 44533509398541)) (lf 1450033) (lf 50033618214931) (lf 68727329415221)) (node (node (lf 14429642899) (lf 133053390143546) (lf 14429642899) (lf 14429642899)) (lf 66524816023577) (lf 123709622509781) (lf 3293449)) (node (node (lf 85837127663781805736230924) (lf 15435874405) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 9298023808193998979228) (lf 139103053652125) (lf 3408207))) (node (node (node (lf 11476787339) (lf 9664503824) (lf 11476787339) (lf 11476787339)) (lf 11342766217) (lf 7315628109) (lf 110016824868412175078228012)) (node (node (lf 5570207763) (lf 12885426211) (lf 5570207763) (lf 5570207763)) (lf 132503030800529) (lf 1744981) (lf 991319)) (node (node (lf 119309428007049) (lf 13825065027) (lf 119309428007049) (lf 119309428007049)) (lf 136902151184537) (lf 9150593986187843240136) (lf 3375389)) (node (node (lf 1288047087694594062) (lf 131957099724906) (lf 1288047087694594062) (lf 1288047087694594062)) (lf 811075) (lf 123709823844560) (lf 3490139))) (node (node (node (lf 918828892453707914) (lf 117657945423896) (lf 918828892453707914) (lf 918828892453707914)) (lf 129204227498123) (lf 1504246261309063182) (lf 1925351)) (node (node (lf 14161436819) (lf 16107462768) (lf 14161436819) (lf 14161436819)) (lf 8929061900174174208146) (lf 14832803989) (lf 136905641107641)) (node (node (lf 50029859659787) (lf 128656685744206) (lf 50029859659787) (lf 50029859659787)) (lf 102816283967642) (lf 120960977551514) (lf 3309863)) (node (lf 35736342749201) (lf 98531217821732469624815622) (lf 1908965) (lf 3211625)))) (node (node (node (node (lf 11208302727) (lf 3309941) (lf 11208302727) (lf 11208302727)) (lf 1859747) (lf 13490512009) (lf 62129454243913)) (node (node (lf 113810124955783) (lf 15369207836) (lf 113810124955783) (lf 113810124955783)) (lf 15906250925) (lf 132505178595473) (lf 7718330419)) (node (node (lf 10256777027746147745798) (lf 16644423800) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 12416606359) (lf 1777753) (lf 3162371)) (node (node (lf 8043492070650799079562) (lf 131956025983066) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 106115557138589) (lf 123709890977949) (lf 3178821))) (node (node (node (lf 92919001391241) (lf 83572547584016) (lf 92919001391241) (lf 92919001391241)) (lf 11745435815) (lf 120410282221707) (lf 1630362445917470762)) (node (node (lf 97316510998665) (lf 10604027934) (lf 97316510998665) (lf 97316510998665)) (lf 106114751783085) (lf 133605092925651) (lf 136905641320661)) (node (node (lf 14429642887) (lf 113262583201856) (lf 14429642887) (lf 14429642887)) (lf 16711622837) (lf 136904298930391) (lf 3162383)) (node (node (lf 121506572181645) (lf 16108003440) (lf 121506572181645) (lf 121506572181645)) (lf 1441187618913452064) (lf 9298167940976811278492) (lf 3162451))) (node (node (node (lf 13624500363) (lf 131951059927056) (lf 13624500363) (lf 13624500363)) (lf 15637815465) (lf 15906480331) (lf 139104127639757)) (node (node (lf 3422773267) (lf 13825761358) (lf 3422773267) (lf 3422773267)) (lf 63225878454323) (lf 6241853525) (lf 1684412238985478230)) (node (node (lf 972878684850667656) (lf 15435874371) (lf 972878684850667656) (lf 972878684850667656)) (lf 1414163272303001642) (lf 1794139) (lf 3359007)) (node (node (lf 87421510402190) (lf 133057014022256) (lf 87421510402190) (lf 87421510402190)) (lf 1745097) (lf 123709823844560) (lf 3375457))) (node (node (node (lf 43432789794827) (lf 126454038577176) (lf 43432789794827) (lf 43432789794827)) (lf 129205167022219) (lf 13893198023) (lf 1892527)) (node (node (lf 29138736029715) (lf 16644333688) (lf 29138736029715) (lf 29138736029715)) (lf 4094107701) (lf 5973401671) (lf 136905573990584)) (node (node (lf 87421711769739) (lf 138552290541646) (lf 87421711769739) (lf 87421711769739)) (lf 35738222026781) (lf 53332555817037) (lf 3162419)) (node (lf 35736342732825) (lf 127008023109831) (lf 7047274595) (lf 3457387))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x241a4f5c4c70a25 0x11d24f6c847057a 0x26cc4be89ef8916 0x1a9428b49f193c2) (w 0x10841f449f3864e 0x27de36e899093eb 0x1d7a3fac83d0fe9 0x27ee3c989f9907a)) (q (w 0x1e4a4fec53310fd 0x27ec1e049ff907a 0x26bc29988829403 0x5e40ea4a0393c2) (w 0x232c49c81fb140b 0x1ccc3cd4a079346 0x274c4fe89aa8f37 0xf0c398879893fb))) (q (q (w 0x58c1b94a098ece 0x20a641588289417 0xfa2506c1791259 0x7ec2e84a0f8a8a) (w 0x266c0bc89309423 0x28564fc87de9427 0x216a3c3c83d0f0d 0x1dca50bc9cf092e)) (q (w 0x286611387a70fba 0x9541934a1b87b6 0x11062208570943b 0x27d250fc32f064d) (w 0x20f44064a2188b6 0x1da639987689447 0x2012512c17903ae 0xf6c32b87a31046)))) (q (q (q (w 0x1d0e3f487428caf 0x20164cf85831149 0xc9a513c37f1149 0x4bc28d4a298226) (w 0x1b5436b89889457 0x28b44fb89d2945b 0x28be0bc81d693ef 0x1b5c4864a3183f6)) (q (w 0x7dc42a4a33923e 0x1bbc3464a3583f6 0x1f7c40683c30ba2 0xbd400946ef8f26) (w 0x20b43bf4a37843a 0x1dfe11382e30ed6 0x1b4251cc13d03cd 0x7c0224a3b862a))) (q (q (w 0x1064210851a803f 0x28fe30b851a947b 0x290614b829b0e2d 0x2882521c7870f25) (w 0x15d42ec85db09ce 0x1af43564a458aee 0xf044fd81d8948f 0x292e2a885dc9493)) (q (w 0x293641988350fc1 0x782527c12b03c9 0x22bc4868a518256 0x295609481e094a7) (w 0x4a52bc8e30025 0x29664818921012e 0x1f9a52dc7351061 0x297e3cc8a5d8fd2))))) (q (q (q (q (w 0x204c3dc4a618b9e 0xd5c2a987048f73 0x1c162fb85fb138e 0x177216ac2d5079d) (w 0x1fa43dd4a63894a 0x299650a85ce8f77 0x299e41988350f29 0x29a60c3818b0025)) (q (w 0x1f7c535c83d0fa1 0x29be398878a94db 0x1d843c4c8350f11 0x29be53787d694e3) (w 0x20c2473c8e70025 0x240c0094a7394d6 0x236646c801294eb 0x4a475c8eb0025))) (q (q (w 0xa741da48d591aa 0xfa253bc3cb079e 0x17742d785ab0936 0x12642ed4a798bb2) (w 0x15442a583e90b5e 0x16ac1f44a7b94f2 0xa7c1e64a7d8b5e 0x283a53fc3a50e36)) (q (w 0xeb438b4a0f8a76 0x8dc11c85f90bf6 0x68c00681a09503 0x24fc34089068343) (w 0x2a0e24c83e88347 0x2a160c881950025 0x1f22543c2dd06c1 0x20f43e347c99056)))) (q (q (q (w 0x1d7e511875e8f8f 0x2a261a1812902b1 0xe94545c2bf0799 0x2a3e123832c951b) (w 0x1f7a548c5a507d1 0x20d441947c78f8e 0x1cc639887669527 0x1db23b3c2590475)) (q (w 0x2a561138785105e 0x8ea54bc2bf0475 0xf6a471c98711c6 0x17ec38b4a998f3e) (w 0x240c11d4a9b8bf2 0x1b5c46549039396 0x1cb43ba4a9d9172 0xc0450c472d844e))) (q (q (w 0x25c0f1430187b6 0x286609081e08eeb 0x1af437f4a9f831e 0x2a5e1628a969543) (w 0x1c0c2fd86c10ecd 0x1aaa3b3c2190dfe 0x15c1bb4aa38bf6 0x2a9e0c981e3154b)) (q (w 0x79a554ca5f0781 0x132428b4aab832e 0x86410e832c955b 0x2ac604b81e6955f) (w 0x2542559c0a303cd 0x1aaa55ac9410db6 0x296c3da4ab78d7a 0x2ae60c881e094b7)))))) (q (q (q (q (q (w 0x1f7c55dc83d0f69 0x1f4a55fc479157b 0x12842eb4ac1906a 0x1b1c3168a7d07d2) (w 0x1bea561c6ff0e06 0x1ee43b24ac58d7a 0x8ea564c479158f 0x1bfc381831904be)) (q (w 0x8741924acb853a 0x1c145658acd8432 0xf2c1e786e10aa6 0x70408847058686) (w 0x7620e0c31709ee 0xc341924acb9592 0x2a5e5668a970556 0x17640e0c0e70381))) (q (q (w 0x442566c16102be 0x13cc18b80e90372 0x4a45448acd03c2 0x15c20dcc3430796) (w 0xdfc4554a898886 0xdfc4504acd8702 0xdfc49b4acf9262 0xe244904ad1914e)) (q (w 0x28240ec4ad3911e 0x2a5654a833895ab 0x23440094ad7938a 0x2abe557801295b3) (w 0x3a427b81bb0221 0x237e46f80128377 0x2b6e2fa85fb0d51 0x2b7629d84c10a2d)))) (q (q (q (w 0x263a56fc2190495 0x2282570c6dd0db2 0x2b8e49888c302d2 0x2b961c682e506e1) (w 0x2b9e2fb85fb0df9 0x247a574c72f1021 0x2652575c90d0a4a 0x2bb644e89b50b1a)) (q (w 0x112a3fdc83d0ff5 0x20f62ba857908ba 0x10b2577ca67077d 0x4d4009442d84c6) (w 0xc441b94af18276 0x1e4c1df4af38616 0xefc521836095eb 0x2be6416871e95ef))) (q (q (w 0x2bee11380050ed6 0x1c7e390871f0009 0x1c2a390ca93101d 0xa541414afd8d66) (w 0x290e521836295ff 0x17a2399c7330f19 0x20c22f4c21f0bea 0x288c3da478d8f0e)) (q (w 0x204439787968f6b 0x204602b81e28e5f 0x1b322d0c5a11521 0x204c3ff4a2389e2) (w 0x1ff641a87fc9523 0x1efa580c4f50e35 0x29d23dfc79f105a 0x28c56c4b038322))))) (q (q (q (q (w 0x27b448d409f813e 0x2c1e326870e960b 0x145c584c41b0809 0x131c2bc4b0b8a3a) (w 0x2c3e326868a961b 0xfa250eca1d15bd 0xe144494b118b36 0xa4016851c9627)) (q (w 0x2c5e27783e8962b 0xfa258cc4f107d1 0x147258dc5370a7a 0x153c1f44b1d8802) (w 0x2c861178358963f 0x1bec38183150d9d 0x2c9618683ac9647 0x1bea593c5991621))) (q (q (w 0x1c0a594c61b0d66 0x98c3194b2b8c36 0x1c0a596c6fb0dfe 0x126c5414b2f84be) (w 0x2a0e0c88ad88937 0x4a598ca1d0659 0xc441e6486b90d6 0x8d416d8b33879e)) (q (w 0x20c43874b358462 0x11406247358e6a 0x2cde04280c905a6 0xf6c0028af90f3d) (w 0x3f401a803315f3 0x7f40a781510206 0x19fc33d85e68067 0x1c4c18c86d0806b)))) (q (q (q (w 0x145c27485d89673 0x8a611480129677 0x2c8a252c4a507d1 0x78a59ec6fb0bf6) (w 0xbc41964b3f810a 0x177423185d89683 0xf741f1855b1687 0x2d1e1788376968b)) (q (w 0xf2a5a4c38f06e9 0x17625a5c3cf053a 0xb6a5a6c5db0842 0xf3c37e8b4b04be) (w 0x2d4631886fa969f 0x17322f3c5f50bcd 0xf8c2df4aa99552 0x125c2e845bd8b7a))) (q (q (w 0x2d4e3f488148b7f 0x28aa5aac4c70a2d 0x13d43544a2b941e 0x2d66261857516af) (w 0x1bfa5adc59d0e31 0x145a5aec6fb04c6 0x4a5afc51d0836 0x17325b0c137027e)) (q (w 0x15ec5b1c1d5142a 0x131c586857102c6 0x15e422e857496cb 0x3cc1b4819c96cf) (w 0x2dae08c81d496d3 0x1d825b6c2f10d61 0x128c2ed4b6f906a 0x10c421a8af896e3))))))) (q (q (q (q (q (q (w 0x2dce2f286a8886b 0x145a5baca7106c5 0xa8c38a4b778a7e 0x15c402e844a96f3) (w 0xe241df4b7b8aea 0xc3c35286cc96fb 0x158c39a87d096ff 0x11dc55e85ca8e6b)) (q (w 0x193431e4b818916 0x8420f80449707 0x2dbc3e9402184c2 0x5e42b38a050fa7) (w 0x15442a583e896df 0x2c7e2a48b1e970b 0x159a252c4a10949 0x1f525c3c43302d6))) (q (q (w 0x190c2b187ff1026 0xc641b847ff8866 0x28542e84b89861e 0x12345c6c1d71717) (w 0x5a40ea4b8f80fa 0x20fc0f588669723 0x32400e80449727 0xffc28e4b95819a)) (q (w 0x2e662c08566972f 0x15945cdca6d0b99 0x2d4e5a987e6973b 0x1a1a5cfc2f10d55) (w 0x243a5d0c61f092a 0x2140ef4ba3898e 0x174455e8474974b 0x11dc56381d8974f)))) (q (q (q (w 0xc2c32e823a9753 0x197637f8b5d165a 0x1ab25c5cb8b03a9 0x197635f85390cba) (w 0x223a5d5c48b0d0d 0x7d410088af02fe 0x1afc5b9865c975b 0x2dce13f8b468cbb)) (q (w 0x247c5d7c6d5122d 0x2ece245891a9763 0x21b25dac6dd1219 0x1b5448f4bb783ea) (w 0x17325ddc6bf1773 0xe744474bbd8fc2 0x234432e8bb4977f 0xcaa32ec917122a))) (q (q (w 0x1ea41ed4bc1868e 0x245c32e8bb88f53 0x2f0e098886c8cbb 0x1aa25e2ca670e1d) (w 0x120c23a4bc78c8a 0xd843c6870e9793 0x4c0cd8905070a 0x223c0b182dd01e6)) (q (w 0x752534c8d114d2 0x1e6c5be4a15942a 0x7944574bcb8fd6 0x144c0158516979b) (w 0x2f4632286b0979f 0x24345e9c6dd122d 0x2f5e1a586fe97ab 0xd825ecc381120d))))) (q (q (q (q (w 0x2d4c2e54bdb870a 0xdc44824bdd8d0e 0x2f861bc838517bf 0x27bc5f1c7b50d0d) (w 0x19dc32e4be58916 0x2f3c20285128cbb 0x122c2e5851f17cf 0x211a5f4c6791216)) (q (w 0x1e405a82b70192 0x122c23c85cf0d16 0x243433c890b07e2 0x1f843db880f17d2) (w 0x1acc3848833106a 0x2d648b89210d52 0x22bc0fa81791715 0x151c089813d10da))) (q (q (w 0x2414289851d0a3e 0xb4015832a97d3 0xd243814beb880a 0x192c32280b497db) (w 0x196c48d846d08ca 0xfa432f89210b02 0x2f7205ac9150cba 0xd2437e851f0c36)) (q (w 0x14fc596465b965a 0x2fc629f85d697df 0x245418786d1176a 0x2d44888917178e) (w 0xfa432f846908ca 0x2b7a05ac65d122a 0xc941938bc78052 0x2d605a8bd097e7)))) (q (q (q (w 0xc941938231178d 0x2d42b8890e978f 0x19741f4846908be 0x8ea05ac677122a) (w 0x196e35282e90cb6 0x1d9c3f0851f0b95 0x20cc1a48835064a 0x1acc36087090476)) (q (w 0x242c245865b0d56 0x245446886450cf2 0x191648d80b50c96 0x159432dca6d0b9d) (w 0x2f7a32ec17903f6 0x21b2419c3790702 0x16043224bd18696 0x191632f86631242))) (q (q (w 0xfa427384eb1659 0x2ee405a89150c8a 0x19163378911122e 0x191448784c71769) (w 0x175a322c917016a 0xfa4331c46908ca 0x19145da84bf0a7e 0x2d648b8915016a)) (q (w 0xf6c3f6882d0f3d 0x245c05a8bb88c8b 0xfa425f8bb4816b 0x1fb607883268f3f) (w 0x2f7e36082e90d55 0xf6a5e8c52717a1 0x1c8438447a38f46 0x1ba43728bf58d0e)))))) (q (q (q (q (q (w 0x2d633b80b497ef 0x1bea5fcc4c71465 0xd141954bfb8c4e 0x1014016802b120e) (w 0xbc44828be90702 0x1fa441c870d17fb 0x160435986b10fce 0x122c35486bd1242)) (q (w 0x172c48d86791216 0x242c2458be70a3e 0x24842c0891b0cf2 0x22ba5ffc6a90d7a) (w 0x4f40b18bad1716 0x2fa428e8b730226 0x147c46884050026 0x2fa65f3854710da))) (q (q (w 0x1fa43cc8bfd077d 0x147c2c085cb0fce 0x2f9c2a3886d041a 0xde43cc83be97fb) (w 0x24843f387170fd2 0x241c1068bfd0ba2 0xcb419786f7068a 0x2fa458a813f0656)) (q (w 0x151c436851f016a 0x246c485848b17ce 0x5e44824be98cf2 0x22bc1bb81f51716) (w 0x44c077813501da 0x2fa400484050a3a 0x122c28f854710da 0x19e4323890b17ce)))) (q (q (q (w 0x1c525f4cbff1236 0x1f7c2e74bfd8d7a 0x2ede5db88ae97ff 0x23440098af1024a) (w 0x22bc0898b649803 0x23442028a850a3a 0x241a542cbe70a3e 0xcac197834516fa)) (q (w 0x8045428b15027e 0x1e645f3854710da 0x147c2e587e70fd2 0x19e44858be70916) (w 0x169c2d0888f1242 0x2d9c21e85710af6 0x24541f48be9121e 0x19e45f347e79236))) (q (q (w 0x1f9c488853f150b 0x2c5637b83268fcf 0x8ec1a487670649 0x2fa601d80c48ecf) (w 0x10f621e859b0ae1 0x1f9e48b87e71769 0x1c0c601c2590c65 0x301e359870c980b)) (q (w 0x22ba604c4830bb5 0xba43564c0b80fa 0x300c1954c0d8d82 0x30460bc8566981f) (w 0x144c28e81310ab9 0x1e9e3d383da9827 0x1aa4358830f0da1 0x245c3f38bb8982b))))) (q (q (q (q (w 0x305e29f8be68fcf 0x4a3f3c66f0fcd 0x2bc40f2817d0116 0x22bc447884702fe) (w 0x7ec103820f14a6 0x173a578c4fb11a2 0x306e23b8c19957a 0x5e40b58bbf1209)) (q (w 0x1efe3df83da977f 0x2a1255fcabf0ba1 0x1fa43eb4a858a72 0x1f9c5428bd48faf) (w 0x2a160cd85788fcf 0x1f461df89ff0fa1 0x173227cc10d09f1 0xcdc5e149ff9796))) (q (q (w 0x16ac38a4bc3920e 0x160438a89209797 0x1f9c5dc4c1d8af6 0x13bc2ee47e7922e) (w 0x19dc3f34c1f8bb6 0x78402a81e48fcf 0x247c5f78bb49843 0x1f9c48a86a3175e)) (q (w 0x92a611c66f122e 0x92e193832d04aa 0x2ee2612c1e7115d 0x192422e845b17e2) (w 0xfa46118917016a 0x24543f38bd5097e 0x1a945f78bb8984f 0x92a614c915122e)))) (q (q (q (w 0x92e28d832d005a 0x11e2615c07d03ad 0x9dc3b34c2d87d6 0x247c360824b16c2) (w 0x245c48a88d10daa 0x92c29f8bb88497 0x2f546138c290d56 0x308c33789170fce)) (q (w 0xc9c01483248ecf 0x1f456481d691a3 0x2d861a286fe9593 0x179a00fc257003d) (w 0x87417b45e7843e 0x1b362fd86cc85ef 0x17aa367c5fb0d9d 0x86c14145eb843e))) (q (q (w 0xa0610d82808507 0x28ea365c5fb0d95 0x17ec3684a3b8bf6 0x19b62fc866c8da3) (w 0x18d2319c5f70c65 0xee458246358bee 0x27e04c809e960b 0x2bfa511c5fb1445)) (q (w 0x87c01a4aff8436 0x2dfe2fd8b7e806b 0x1aea59cc4f51671 0xf441fb46bb8be6) (w 0x10e61e9843887ef 0x1ae2312c5ef0c49 0x85417146b98be6 0x846108823c85c7)))))))) (q (q (q (q (q (q (q (w 0x12ea11ec5f10cb1 0x84c13644bb87aa 0x9b610b85e28427 0x1dfa2f1c12515b9) (w 0x23f456b4215842a 0x1dfe2d685d88cb3 0x2b0a21ac3d30869 0x1ca40024ac395ce)) (q (w 0x1cae39580048e53 0x12391c7230009 0x1c9c00247258e4a 0x3963a280e4800b) (w 0x89a393c76b044d 0x1dbc11347458eda 0x1db63b882268ed7 0xc22113c773044d))) (q (q (w 0x1e841ed43098f06 0xf6e3d283da8edf 0x1b7a20bc7b1082d 0x209c36f4771904a) (w 0x1d6641a87588dbf 0x3923a8c82b0ea1 0x204c3a040e59056 0x1d6e3f4875a8e83)) (q (w 0x1d723a9c79d0ea5 0x20b43d5475d8f3a 0x1cfe416873e8ee7 0x1e023a4c82d0e91) (w 0x20bc3914781905e 0x1d1641787448e47 0x1c923b7c82f0edd 0x208c3b547259046)))) (q (q (q (w 0x1e0e41187a28ed7 0x201a3cec80b0fdd 0x202c00247a19016 0x1db6405876c800b) (w 0x1cda1edc80b07b5 0x1f7439d47378fba 0x1e8e3ee87c28e77 0x1e9a394c7dd0e51)) (q (w 0x1e4439e47a58fba 0x1df63c8877c8e7b 0x1caa3c7c7910f1d 0x864009472b8f22) (w 0x8b611680128433 0x4a10fc21f0025 0x874009421b8436 0x8ae1158012843b))) (q (q (w 0x4a3c8c8db0025 0x23bc00947a7915a 0x1ec647d80128f57 0x4a3e1c8f70025) (w 0x23fc00947dd911a 0x1fbe47980128fd3 0x8ea009c8450025 0x3c11d400b8016)) (q (w 0x46008823a801f 0x8ee2f683d704d9 0xd2136c5f50bd5 0x13ac5bf40358bea) (w 0x201e2fd8b388bd7 0x2e3a1e3c3c7152d 0x24543cf480b83f2 0x87420184d08f3f))))) (q (q (q (q (w 0x19dc3b3481381ee 0x1e7e3cf89168ecf 0x2f6a411cac10f6d 0x179c354482582de) (w 0xfa448b8bbb0ece 0x8723cfc79f122a 0xefa413c00f0016 0x5bc447482b86fe)) (q (w 0x20be29f8bb4905b 0x2ec44178b430f3d 0xd74320479f922e 0xf04397868a905f) (w 0x2d5a422c381106b 0x13ac358488d89d2 0x2b1c0eb48ad8d56 0x78a477c47b11b7))) (q (q (w 0x181c37d48f382c6 0x23de27d86079466 0x246a47dc67d1215 0x184428948ff8ce2) (w 0x23de47b8a97921a 0x13bc27484f5111a 0x14dc58f8a3295af 0x2a5a47bc91511ee)) (q (w 0x13c435f891f0dae 0x1e7c48a83e911ee 0x2b5c27885d891ef 0xfa43cf88f70d52) (w 0x13ac30348f7922a 0xfa447b84e7097e 0x19b2303c79f122a 0x2b7638c8a978546)))) (q (q (q (w 0x163439a4b399796 0x24844838acd0c9a 0x2ce41a28905111e 0x1bfc178891b0efe) (w 0x242c2198a3317f6 0x22b433e8ad71232 0x139c275890f0c0e 0x23dc25784c3097e)) (q (w 0x1d9c3cf891507d2 0x1c3c53985668c0f 0x1dfe1c2858d02de 0xfce1f983ed15f1) (w 0xf3247bc2490431 0x16345c34ad78746 0x2d5e5a1860695f3 0x1c3c13382f117c1))) (q (q (w 0x2e3e07884d096ff 0x13425ddc5e11705 0x4f40f04bcb81ee 0x2f862b3816317b7) (w 0x7240738317021d 0xcaa073c1e1038a 0x1cac3f943178492 0x1fc08a87f38476)) (q (w 0x75c0ea8b830102 0x1f643ea87691522 0x16340b58b8703d2 0x99c5a34c238866) (w 0x75c613c64102c6 0x1ef43db87690ffa 0x30a603e81f108ee 0x1ef2617c5b116e1)))))) (q (q (q (q (q (w 0x30a423b8905144a 0x30bc423807d03e2 0x308c44785b11812 0x2424519854110da) (w 0x246c3268695119e 0x2ea2512c9190866 0x30bc423807d03e2 0x308c44785b11812)) (q (w 0x14fc436890d0232 0x233c4848a250aa6 0x2464219891b0d2a 0xe3c02b8280944b) (w 0x2ea60f1837306ee 0x1f543588a911775 0x58c0c7856709a2 0x16342af82f11752))) (q (q (w 0x2464326877f120a 0x1fec61385669753 0xe24387883114d6 0x16341f18ba9120e) (w 0x2464326877f120a 0x2ea63b3891b0c0e 0x2a444188b7f0c81 0x2ea45f087d514d6)) (q (w 0x19342c6877f120a 0x22bc48c84331236 0x17f43038b57144a 0x1c2a5bfc7670f3e) (w 0xadc359868b0e42 0x2c1aa83cf169e 0x43c0e683790746 0x8244224b35966a)))) (q (q (q (w 0x2b6459a890713da 0x6040bf817d120a 0x24542a9886d01ce 0x15a2422c8471236) (w 0x1e425784771046 0x100c09d81e50a3a 0x58c0bf817d15b2 0x2114519854101ce)) (q (w 0x302461785db08ce 0x22bc5bf888f0b62 0xf8c3cf85fd144a 0x246c3268b570c0e) (w 0x23ec3b389190866 0x93410a48458f3e 0x2cd639587c4944b 0x3c008800b15b1))) (q (q (w 0x2dfe25786ac96af 0x19c44224ba985ba 0x11942ed479f8f3e 0x16bc519884597fa) (w 0x2eee303879f1242 0x1f446dc8db08ed 0x692611cbbf17c3 0x30840548c278012)) (q (w 0x22bc09e81e503c2 0xe9c44781fd1846 0x242c423855f0726 0x11dc03c81e49853) (w 0x1e4c4578abb027a 0x27b410483c11846 0x15044368c29120e 0x242c1bc84331686))))) (q (q (q (q (w 0x1264423871b1236 0x120c25184650942 0x2eec2d787671232 0x2eee303879f1242) (w 0x308e03e848f11b5 0x181c2d78bbb0bb5 0x10a3cfc79f1242 0x7c4611425784ae)) (q (w 0xbcc09983269777 0x287e16e8a1e9853 0x30c6192824915b1 0x15c2619c7fd0c79) (w 0x243c2cd845b17f2 0x2b625fcc6070f3e 0x176a61ac137027e 0x1e7c4878c378b36))) (q (q (w 0x24125fccbf90c0e 0xefc4478381031a 0x60c4574c3996fa 0x30f612983249877) (w 0x2d2c5a782db0d4a 0x15c416dc345079e 0x166c5b8845b0942 0x2b4a5a5c59b0bb6)) (q (w 0x8241e08b6b1876 0x154c5a14b4f82c6 0x1e6c3b48b4f10da 0x2c14326868b102e) (w 0x128442385771236 0x246424184a308b6 0x241c61b89210b36 0x116c2b844a19696)))) (q (q (q (w 0x2d2e2cd8bf1098e 0x2d2c48688450941 0x1e7c487859b17f2 0x1472250c6070ece) (w 0x100c28e46078996 0xadc1bc83cc8ecf 0x10d625c84348f3f 0xefa422c3eb08e9)) (q (w 0x296c23a4b4f8f36 0x296e32684330e12 0x247a533ca670e19 0x2fe648e8b718da6) (w 0x30cc3db4c378942 0x13d42778b2c9867 0x30ee61b891507d2 0x1cd632684330e69))) (q (q (w 0x1b6c486860d0a25 0x310636d890c987f 0x13bc61d8c3f0df5 0x24541f484f509d2) (w 0x30ee61b84a1123a 0x24541a7835516ad 0x310e3e98564987f 0x2fec622c6d9122d)) (q (w 0xfa427a84ef1876 0x128448e8c37122a 0x311e09e88ae9877 0xf12624c7b908f5) (w 0x24721e2c83b0f36 0x27ec1df4c4b9882 0x1ed423a4c4d83aa 0x21142894c4f8d0e))))))) (q (q (q (q (q (q (w 0x314e089851a98a3 0x315638a864b0d0d 0x79262bc2dd1451 0x3b456c4c598116) (w 0x2b6262dc517179e 0x15c42ba80ed00ba 0x12f462ec517179e 0x2a0e0ca8a8298bf)) (q (w 0x1a1a630ca930e15 0x30ec2ec4c638c9a 0x24541f48c370a92 0x247433b8c44986f) (w 0x319633e8c449877 0x1b1c56ecadd0e29 0x31a6217857098cf 0x2fd2635c4af0a2d))) (q (q (w 0x1cbc3464c6d8d66 0x16342b24c6f8786 0x9c28e4c7182d6 0x1c6405a8a9698e7) (w 0xfa4361857b183a 0x6459a4a97922a 0x11dc13580e10976 0x11d448285630ace)) (q (w 0x178417884330c86 0x1f9c35486ad1232 0x1fec51986d7097e 0x172c3ef8abb14d6) (w 0xfa426b86c3152e 0x247c4678909122a 0x2cd648d848b123a 0x21b41d383430795)))) (q (q (q (w 0x31d60fd81f5120e 0x4c409e8bb7174d 0x122c289851707d6 0x146c409832c98ef) (w 0x204e09e8c21147e 0x58c5df806d0391 0x29ac09f856915b2 0x17441f587df0a36)) (q (w 0x204c4578c75174e 0x223c63b84af0996 0x246c245857b0b06 0x10cc48f8baf07c6) (w 0xf6425d4a3f921e 0x1cac3d787c507ee 0x159c00c804901c2 0x29ac63bc9ef0ac6))) (q (q (w 0x172c5c087df1576 0x233c4848433147e 0x2cd448d848b123a 0x247c5d785fd121e) (w 0x19dc48c4a3f89f6 0x2ebc5198a3f18f3 0x8f251fc90b123e 0x27ca63dc63d0516)) (q (w 0x307438d83a71786 0x223c2bd832f0cca 0x24545ab49f38b06 0x2f0e1038aa896af) (w 0x245a3dfc7bf0975 0x31fe36a8c7d8ce2 0x10cc2b14c81923e 0x28fa642c4af1907))))) (q (q (q (q (w 0xfda51fc9211902 0x11dc4f78c878032 0x29742e54c898916 0x24443698a3e9917) (w 0x1cac3d74a3f923e 0x322425c80490032 0x158c2b389ef08ee 0x4ac28b47af8916)) (q (w 0x16d42db83e8991b 0xe9c648c71b191f 0x7bc0fd888f120e 0x32444474c93922a) (w 0x2efe48a816b177e 0x12bc5df8c8d115d 0x158a5dfc5630ace 0xfac5358519095e))) (q (q (w 0x1a1c6278131101a 0x2d448c84330dd2 0x122c299886d0c96 0x24642198bbe8a33) (w 0x12fc4094bbf8cee 0x173c64988af191a 0x245c5df8ac10fc2 0x243c24585190daa)) (q (w 0x246a28cc53310da 0x242c28c881398fe 0x2dc448e891f15d6 0x2f8c64445199242) (w 0x246421986d50dd2 0x1494297864b016a 0x2f8e33b8bae977f 0x32241df879b0f79)))) (q (q (q (w 0x246421986d50dda 0xde41d3890717c6 0x149448d8bbf0e36 0x171c2e4857b123a) (w 0x1dbc3d68583111e 0x14ac48489130afe 0x12fc27c4bbf8a5e 0x27cc1df44f98d86)) (q (w 0x1c6c1d3890706f2 0x160c447857b0cca 0x11d436a8c8693e7 0x27cc3c98abb08ee) (w 0xfa433789190866 0x223c3d68bbf09f2 0x17242e385830ede 0x247428c857b0afe))) (q (q (w 0x14ac299886d16e2 0x28fc575852f0a4a 0x24444848913122a 0x2484487890b123e) (w 0xfac257851c89f3 0x246421989ef0ac6 0xf8c2ae81310cee 0x1b545198b35122e)) (q (w 0x1b4c3ef8a6b1576 0x244428f848b0b96 0x202228cc91f1236 0x1464490452b8e5a) (w 0x322411d8c328a33 0x1dbc3d287ad0fe2 0x1e463a8bcc8b93 0x2aec52e84770ba2)))))) (q (q (q (q (q (w 0x188c343880d102a 0x10cc36a81310b92 0x244c32580b51232 0x122c490891f1212) (w 0x202648e84fb1236 0x2d5c09882431781 0x1c6c36283ab175e 0x15742ab8809183a)) (q (w 0x2dc448e8a9707c6 0x15fc2be8583111e 0x247c48885190af6 0x320428f89211216) (w 0x21b227cc90f09f2 0x8341df4519841a 0x2026369891c8aaf 0x21b24f9c64d0e11))) (q (q (w 0x12bc2894a3f95e2 0x2a5e4f7856307d6 0x146c28980f109a9 0x2cd6257856495e3) (w 0x294c6468bc182c6 0xb641e64bcd915e 0x241c423888f074e 0xb66106820b0402)) (q (w 0x146a51fc20d147d 0x11c427c4be38262 0x146a619c55f0b8a 0x4c46198c7587f6) (w 0x2bac28f86d5122e 0x30ce48f853310da 0x2fdc48b864d18f1 0x122c48f8c330daa)))) (q (q (q (w 0x1e8c3f84c339236 0x18f4070823b0976 0x29ac3fd8b990ac6 0x11d23d1c7091062) (w 0x30ca643c477190e 0x31dc5c04c339902 0x29ac33b89190866 0x1b5c3ef89171576)) (q (w 0x242424585cb0daa 0x30cc5b8891f119e 0x31de2f28c149867 0x12400c80e10fe5) (w 0x11dc2b385630c7a 0x29ac3fd84750fe7 0x10cc2e587df1576 0x12ec1ec8c869913))) (q (q (w 0x1439187c10f5a 0x158c024801901c2 0x29ac23a84770ace 0x32462e587df1576) (w 0x204e48f8c331025 0x2482619c43318f1 0x147c63a8581177e 0x245c0988671122e)) (q (w 0x2bac299886d0daa 0x2efe4098b71123e 0x324e36184bf0d51 0x244c48b85c918f1) (w 0x1b1435545c99212 0x172263cc2e90d8b 0x192c48b84091866 0x157c2e2847109f2))))) (q (q (q (q (w 0x16042be857f16e2 0x247c36b86d51026 0x321a2e4cc811236 0x28fc21985d1157a) (w 0xe9c48386771232 0x1eb438d89170812 0x242448984090ede 0x13e25b8c91b0916)) (q (w 0x2dc42c0855f0b8a 0x28cc36b8c810b92 0x24844478bbf0daa 0x15fc2c0857d0b06) (w 0x247c23888130af6 0xe841698b5689f3 0x211c53f83cb079e 0x17261038205120e))) (q (q (w 0x165e3c187db0b2d 0x15dc264818b15b1 0x118406247838ae2 0x4ec0978bb68fb7) (w 0x4fc3b348139802 0x11840ab80c48ecf 0x28845bd855d0652 0x179420d8615108e)) (q (w 0x1ac428e880b09e2 0x4dc45780af0d5a 0x1d9c56c8a8301e6 0x15d40b1805d18b6) (w 0x245c48e84c70ae2 0x11c448a86d50da6 0x28cc2bd85c5123e 0x2b62057c4f9121e)))) (q (q (q (w 0x131c62e41578992 0x2bc28f88091443 0x243c48f857b1466 0x1cb43fc40af89f2) (w 0x2c340c585c29013 0x2dc61fd851294ff 0x1c345dbca4d0b99 0xefc52f85cc977f)) (q (w 0x31dc1ef87e69803 0x1b8c3844c5d922a 0x317448c864d0d0e 0x1f943f08ae91526) (w 0x31fc48d848b0b96 0x1b5448b80af0e0e 0x247c369891d098e 0x317627c890f1466))) (q (q (w 0xf8c21788451825 0x11c45bd857107ba 0x241402f8b46908b 0x7545c88b6502c6) (w 0x21b44578ad903ea 0x283c089813d026e 0xfec44785130a3a 0x21142d085a50b52)) (q (w 0x1f7c3b48abb0cee 0x246c24585cb0fd6 0x1d9c62e89210ce2 0x1b4c48b891d098e) (w 0x247c48a8a330daa 0x2bc27c890f0b8a 0xf741ef8a7e80bf 0x2be26387e7088a))))))))) (q (q (q (q (q (q (q (q (w 0x2d52422c18b1619 0x21b4369891d0262 0x17c28f8aeb0a66 0x17e48f84f9121e) (w 0x13e6356871306e5 0x29fe3688a3b178d 0x1b425e1c37f1785 0x100c28d4bc78632)) (q (w 0x317653281d49827 0x9fc63bc18906e9 0x3206079832698ff 0x58264ac4a50bb5) (w 0x5861e5815f0382 0x7061ef841915e1 0x325e1ef83fb15e1 0x11da64cc677122d))) (q (q (w 0x1f543dc813d1816 0x19dc48c84330ac6 0x131c48786d5122e 0x28f44238513095e) (w 0x15ec24184a70832 0x14f448f85d90bba 0x24445198bf90942 0x112c2bb405f80be)) (q (w 0x134c00680f50897 0xbc41924a3396f6 0x302e62181d497f3 0xefa621c72d1041) (w 0x168c1f44c9b865e 0x10745914c9d8b4e 0x2141058846993f 0x294c0f1881310da)))) (q (q (q (w 0x294e48688af03c2 0x1a2a650c3fd0a35 0xf223dac4770f6a 0x29343874ca3868a) (w 0x32962ca83850b9e 0xcb4195830b05ed 0x64409c8249194f 0x4f40f081971506)) (q (w 0x22bc48e86db121a 0x32a6487891d188a 0x223a655c48b11fd 0x84c2048ca5193a) (w 0x1fe43bc84370c4a 0x1cb43b58b830c7e 0x93c14686b70d2e 0x1a1c34587090e1e))) (q (q (w 0x233c48989150c9a 0x1f9457487df0ff6 0x15ec2e787e11526 0xfec2a1851a8ed7) (w 0x146c03c8c2c8ef3 0x14e41f447f983ce 0x4fc6094c2d8a86 0x163c29085ca995b)) (q (w 0x15542a683e8995f 0x32c627a8b228a9b 0x27d6277846313e9 0x3274659c6291645) (w 0x24540f7888f0b46 0x10bc2b58c50996b 0x10fc0ab851298a3 0x18a45f283e907d6))))) (q (q (q (q (w 0x1e0c591842f0c36 0xefa0abc91518be 0x55c4474cb78702 0x243465685cf0b2a) (w 0x17c490848b0db6 0x183c1954157923a 0xd2c09887030a36 0x2c8a65cc1f510da)) (q (w 0x2ba4343861b18be 0x243465c81570fca 0x19c448d848b0db6 0x55e48e805f122a) (w 0x132465dc1870ae9 0x1e0e3c1843f15b2 0x19c448d864d02ad 0xe041e041579242))) (q (q (w 0x142c6348ba6997b 0x1bf265fc51f07d6 0x2b4c3598907068a 0x223c2ca870f0e12) (w 0x32fc30c82490f06 0x24343438c2d0c36 0x1f8436d8ae91526 0x248448a85d10fca)) (q (w 0x2b4e245851f00be 0x7d443685471881 0x19345698cc180be 0x24740ab86711236) (w 0x3114490891904da 0x32a4488890f123a 0xc8430c41579876 0x10fc62d4ad38a36)))) (q (q (q (w 0x2bea62dc5710aea 0xbec0408cc385c2 0x1ccc1df81d706c2 0x330a662c79b0ed2) (w 0x18dc04086a105be 0x194424589ef08f2 0x4c402280c28c6f 0x206431b83eb0a36)) (q (w 0xaec0b48cc50f7a 0xe6c48389ed120a 0xde45ab83a50542 0x1c5438d86b30d92) (w 0x1a343258651056e 0x233c48489130d0e 0x223c488848b00be 0x1836306851a8c6f))) (q (q (w 0x24143b48b910226 0x15431b819b102e 0x2b64023843f0aee 0x223c62d84af0992) (w 0x18a431583e90f06 0x32b462f89150c36 0x18de02f89111972 0x1c6c196839b05ed)) (q (w 0x316c33584c90a22 0x2d5c1fd861707d2 0x1bec18a8ad30692 0x19c448d86370e06) (w 0x1b64486891718be 0x32a448e89150db6 0x17c61d826d1232 0x174230bc90f02ae)))))) (q (q (q (q (q (w 0x18de245851f1982 0x1a8630d86f318a9 0x2066364833f0df9 0xf0415d826b1989) (w 0x241c482816906c6 0x1c6c1bc83a50736 0x20645ab82850cd6 0x9241218783111e)) (q (w 0x7d465f86a10c32 0x2434616854710da 0x1e6c3998ae90db6 0x122c31b87eb0fca) (w 0x244c48a86711236 0x311402f88cf1212 0x243c48e81570c2e 0x24641368ca91222))) (q (q (w 0x1dac48d41579876 0x17f46558671196a 0x246448e805f0dc2 0x9ae48e8c451242) (w 0x21b40fa876b11fd 0x32ac36d890d0a8e 0x246402f86e10bfa 0x24741358c451242)) (q (w 0xfec569870284d7 0x243448b8c2d0c52 0x16842d286db0db2 0x30ec136815704d6) (w 0x243c48e805f122a 0x1c6a0abcca91222 0x17a2135c6610736 0x108c59145e98cee)))) (q (q (q (w 0x17640ab461787be 0x245c36c891c8c6f 0x16642cd8c371966 0x17c0ab890f0c6e) (w 0x16742ec4637922a 0x18de0ab890f0c6e 0x18dc3b5c53f1881 0x55e48e805f02ae)) (q (w 0x4f428b8bc10ff1 0x144c1f589ee8c6f 0x2b4e177832c8f07 0x2ba43848b290d0d) (w 0x2ca63f08a930fca 0x1b3a5e0c33f0dfd 0x29ac31b4c418632 0xd245ab46379576))) (q (q (w 0x2fb63158bec98ab 0x241a62dc03f02bd 0xf8c61b45198a32 0x11745f84c5f87be) (w 0x8c43674ca988b6 0x1fec5c14cb38c66 0x2fd44068697196b 0x246c245864d0d0e)) (q (w 0x186c36c89170c4e 0x2464219891d00be 0x173a34bc1570b02 0x246c245864d1652) (w 0x21b4483820d0ce2 0x1c0c48b834b068a 0x246448e805f0db2 0x248434b81570b02))))) (q (q (q (q (w 0x2d5a34bcc3b1222 0x84a660c3a90756 0x19b2661c8af02f2 0xf8c56c81cb00d6) (w 0x2bc465684ed0982 0x1a742b481630a26 0x203453587fb0c7a 0x192c5f2868707d6)) (q (w 0x243448c84330abe 0x247436c89170db6 0x330438d891b0916 0x186c2bd8583111e) (w 0x1b6448b862b0c4e 0x29ac3d744ed923a 0x2f74406840d1576 0x122c2198be50d0e))) (q (q (w 0x32e46238516998b 0x1f942b185cf095e 0x311e3db87b91582 0x1eb43b784d715e1) (w 0x1f842e5840d190e 0x27bc1f58a971582 0x13b4662864f188e 0x245c313891b0916)) (q (w 0x186c36d86d9121a 0x157c46789091226 0x30ec48c8433123a 0x17c34b891102ae) (w 0x13b6335871a881b 0x33045ab8c9707d2 0x245c36386c917da 0x1b6c36c86fb121a)))) (q (q (q (w 0x24542bd8583111e 0x24440ab855f123a 0x1a5e206805f0d2e 0x1f7c3d6ca6b152d) (w 0x246c24585cf188e 0x21b4483820d0ce2 0x1b6c486834b068a 0x2464219891d0e06)) (q (w 0x17c48881571876 0x24746228697081a 0x325c5a18c36881b 0x157c48e86db121a) (w 0x2474622840d02ae 0x10d62598434881b 0x5440a682ff0209 0x4f4457816b03a2))) (q (q (w 0x1d1c54c84110226 0x1438f851d0e1a 0x12bc34c84b30972 0x158c1f580190092) (w 0x2a4c23a84771732 0x1f843a98abb14d6 0x244c2e587eb0fbe 0x24342c088cf1212)) (q (w 0x41628f891d0db6 0x4120e8c3811551 0x11344368cab1866 0x1b6c4868c2d0a8e) (w 0x103448e8157122a 0x4f4661410580be 0x1ca428e86430ef6 0x12425784b90d3a))))))) (q (q (q (q (q (q (w 0x159c2b183eb0032 0x2aec53587fb08ea 0x2f742e586510fbe 0x243446789091702) (w 0x1c6200cc48b0db6 0x15ec2c1888f1982 0x19dc48c80190823 0x1bcc313862b1236)) (q (w 0x248428f81570c36 0x17c48e8911020a 0x103c3d744b3881a 0x1f7c55d8a6b08ea) (w 0x233c48485cb0032 0xfac5d340198db6 0x241c121820d0c32 0xcaa207c3a71982))) (q (q (w 0x2d5c12186190a1e 0x1c6c38c866b0dee 0x15ec2c1888f081e 0x21b448a8c2d0a3e) (w 0x23fa207c8190a8e 0x17f428f840f0032 0x9b465586db121a 0x55c25986771232)) (q (w 0x247448881051242 0x159a00cc05f081a 0x30cc00c410594da 0x1dac48e8c4502ae) (w 0x6602f891d081a 0x2434286866f181d 0x245433b89170dba 0x55e21387e70df2)))) (q (q (q (w 0x103648686dd1931 0xd7a207cb150d55 0x1bf4482834517b2 0x103c16e86a505e2) (w 0x143405a864904ce 0x3092207c5430fce 0xd2456f8179004a 0x2d1c193832d120a)) (q (w 0x58c20786470d4e 0x29ac2b18565085e 0x172c3f587df0e66 0x147c337891b0916) (w 0x150c3f3850d095e 0x19dc48b86dd121a 0x160400c805f02ae 0x24342a187e71746))) (q (q (w 0x6433b89170dba 0x1074289440f80be 0x2f02328c7e70967 0xd141e746978d82) (w 0x173c15b8a3f120e 0x2b0457487e10d1a 0x2d745ab46998faa 0xbc45a382750496)) (q (w 0x18dc5ff424b8d2e 0x24140bc88af14a6 0x1a642b281630496 0x246c2458651095e) (w 0x160420784fb0cde 0x6433b861b1242 0x19dc48b8bb500be 0x18de577870c8497))))) (q (q (q (q (w 0x1a66178827506e1 0x18dc1bc8381120a 0x241c5ab886d041a 0xcbc1a283490696) (w 0x1bec38186b30d82 0x6402f85810496 0x1942125c921081e 0x30d428b4747898e)) (q (w 0x2be51084c7015e 0x10323b5c4cd0d61 0x103c125890f015e 0x2be00c89111242) (w 0x16dc482882d1739 0x3074257839b041a 0x2d5c4838bfd0e2e 0xd1432f87e710da))) (q (q (w 0x150c2a388190692 0x245c36e890d185a 0x147c0ab86770dfa 0x16ea0abc6bd122a) (w 0x194459684bf07ba 0x1c5c33b866f0756 0x1a5c5ab866117fa 0x2d7437d855f122a)) (q (w 0x243435e891102ae 0x55e33b89170dba 0x2d4125c5a117f9 0x150c20640b5922a) (w 0x1d1c3148bd4881f 0x243c05a840f0df6 0x6405786bd02ae 0x189c5d940af80be)))) (q (q (q (w 0x233c48489171922 0x122c3268bdc816b 0x103e286832682af 0x12340398b95108d) (w 0x1f8441285cb111e 0x2d5c3ec8ac10e66 0xbc41748563120a 0x1aa435584af05ba)) (q (w 0x17f42f386910d1e 0x13ec6168547016a 0x10cc00c8695122a 0x246c31786f3084e) (w 0x147c2c0861b02ae 0x2f52328c05f1232 0x55c48d86510c4e 0x147c48c805f0c36))) (q (q (w 0x32ac64846518b02 0x1a544678909122e 0x32d43ef465f8032 0x122c0ab85cb0bfe) (w 0x180c1ae86428d23 0x2a4c23a85670e1a 0x1f8455d8a6b0ff6 0x160421985cb0fbe)) (q (w 0x8341c087d08e8f 0x1dee4838563120a 0xcbc1a284af05e2 0x6437e86a90d56) (w 0x1a4a3d7c58100be 0x294a334c66905a2 0x159c2e6816302f2 0x20c441c8a6b14ba)))))) (q (q (q (q (q (w 0xb5c349864b0e12 0x1234423866916ae 0x1a4448d87470906 0x103a348c4330b02) (w 0x1a444828b6d05e2 0x1ebc35986c10dee 0x197c48a8c2d0032 0x13ec02f854710da)) (q (w 0x179c219851f0b02 0x10cc27d865f0bfa 0x19442c0851f1232 0x122c3268c88881f) (w 0x246428f88ff0b02 0x6448488cf0d2a 0x103c48686dd122e 0x103e48880af1242))) (q (q (w 0x245c05a862b0821 0x2b0416c8bbc816b 0x12bc28f85630d06 0x307433286828ca3) (w 0x17f42f386a90ca2 0x194648c843308e2 0x1a461df8a5f0ba1 0xe9c2458907041a)) (q (w 0x1c64447891b06f2 0xcbc2bd85830ce2 0x245c05a86fd0cbe 0x30b42a3886d0ca2) (w 0x10cc34a891509f6 0x17c35e851f1232 0x140c2b140b58032 0x1f7c55d8a6b13de)))) (q (q (q (w 0x1044328c48b0b96 0x245c313862b1236 0x194447f465f8dba 0x10cc28f86dd122e) (w 0x103c05a890d1232 0x1c623a3c911015e 0x15ec60e87af8546 0x20641a48b570e8e)) (q (w 0x2d4486865f0dfa 0x6428f840f0d7a 0x2464219891100be 0x1dec43640b5815e) (w 0xd2c1a284af05e2 0x1bfc35486ab065e 0x103e2c0805f0032 0x1a1c4068abb0f59))) (q (q (w 0x1604219848b0c9a 0xc9409f8ade8e8f 0x1bd45f386a5064e 0x18bc31685e7081e) (w 0x11c43a3891b0c4e 0x2464219805f0032 0x13642b1440f8c36 0x172c41887a314d6)) (q (w 0x296c59487090c02 0x10cc245864d0e8e 0x246a3a3c4fb0b02 0x1bec359874718fa) (w 0x1a5448c8921081e 0x2f223bdc05f0032 0x1ffc34987b90c06 0x99c14d82950faa))))) (q (q (q (q (w 0xbc425788330ac6 0x18dc1c0890516da 0x2d5c4368907041a 0x179c1a4834b068a) (w 0x1d1c48d877b0bfa 0x1c0c35986c1065e 0x17c00c86950df6 0x103c2c089190866)) (q (w 0x13fc627440f9242 0x246c245864d0ca2 0x1604219861b0c4e 0x282a328c6dd122e) (w 0x29ac482856705e2 0x18dc3ef83790702 0x241c293820d0b9a 0xcbc1a5834510da))) (q (q (w 0x6437d87030d66 0x2434328858100be 0x10cc02f8921081e 0x192c38b440f9232) (w 0x2ba41df868706f2 0x173c3f587e50f36 0xd144368907041a 0x241a328c32f0696)) (q (w 0x2d5c44783a5040e 0x19423a3c3111982 0x1bec30d86ff0916 0x194602f80190d7a) (w 0x1f6416c8379169d 0x158c43689070e2e 0x12bc1a583450cca 0x179c64986a907d2)))) (q (q (q (w 0x194448d86270c5a 0x1bec48c8433122a 0x103c35e86ff065e 0x197a16cc05f0032) (w 0x104416c890d17a2 0x1af437d86ff16ba 0x6421980b5081e 0x2bc48c891100be)) (q (w 0x246c31385e6816b 0x186c37981570d52 0x189216cc51f1232 0x1fdc2fe86b907b2) (w 0x1db43a285e7103a 0x1acc182828d0d52 0x1a2c384870f049e 0x1f943f08ae91526))) (q (q (w 0x122c32681570b96 0x19c42f343d98d2a 0x30d2328c6a9081f 0xfac447851d0316) (w 0x2aec1b08475070a 0x172c3f587df0e66 0x197e0b18019098e 0x117e234845f0ae1)) (q (w 0x211c16b866916ad 0xb5e241848d0d26 0x2a4c1b286390e11 0x197c3f587e10e66) (w 0xbc448282d70b96 0x19c42f386b105ba 0x246c32886b30d82 0x233c48982d907b2)))))))) (q (q (q (q (q (q (q (w 0x58c28f89190dc2 0x17c616845f16ce 0xb6600c84c7122a 0x24841b2c5a517f9) (w 0x131c616845f05b2 0xb6600c805f122a 0x186c31381571235 0x156420486248cbf)) (q (w 0x1bf43a2834b0fee 0x93c14686b3060a 0x2a4c34587090e1e 0x139c3f287e115d2) (w 0x19340ab83d90b96 0x23fc28f86e10916 0x197c00c88cf1226 0x243436e89171242))) (q (q (w 0x147c05a890f05b2 0x17c48880af1232 0x122c3258bdc82af 0x189c2d0891b17fa) (w 0x147c48a861b084e 0x10a40668b04849f 0x16844fa8667054a 0xadc1bc87190e2e)) (q (w 0x1fac3cd83c3077e 0x241c5ab820d0b9a 0xd2c1a2834910da 0x93c40c86fd065e) (w 0x1b7448b81570d7a 0x17c48a82d9121a 0x2d448780af1222 0x2e2a0abc51f0032)))) (q (q (q (w 0x147448d81130916 0x1aa42f386090c4e 0x21b40fa851f0de6 0x44c28e424f8a8e) (w 0x58c28f8cbf1716 0x1b0416b428d8aea 0xa34245891b0ca2 0x60c45781f5049e)) (q (w 0x15d422f886d02c6 0x24542638c2d0a8e 0x17846348b82849f 0x8ea146c6f30d52) (w 0x313c5c183ed0c8a 0x4b418b42d78c9a 0x15dc0c582d995b2 0x13342ac82d7085e))) (q (q (w 0x20343fd828d09ce 0x186c37c84270d0e 0x163c34a89091226 0x243436e89170b26) (w 0x15ec2ca888f049e 0x6405a890f02ae 0x1934488848b00be 0x1a42146c0af1232)) (q (w 0x241c482820d0702 0xd2c1a282f110da 0x6437e86ad065e 0xb642ac431780be) (w 0x15d41ee818b030e 0xc5c37b86bf16f6 0x1b7448b851f08e2 0x1654447824f121a))))) (q (q (q (q (w 0x2d448781570af6 0x122c02f8019015e 0x84a16cc28d1222 0x2e0c31f8381086e) (w 0x8ec3cd87fb077e 0x1df43f887eb0fbe 0xa143d487a50ba2 0x241c5ab8409041a)) (q (w 0xd141a4886d0ab2 0x244c197833f0696 0x163c28f86951212 0x93c48686dd0b26) (w 0x55c2bd8595111e 0x17c00c80b5121e 0x246432689110916 0x43c0e24213815e))) (q (q (w 0x15dc21f83e90aaa 0x2d5c56c818b00d6 0x1a9419282430492 0x133410986fd0d82) (w 0x245c48a82d909ce 0x223c127890d0dba 0x243c0ab857b0b2a 0x244402f8019016a)) (q (w 0x2002109c28d015e 0x8342e8428d94ba 0x245c10988fe85b3 0x223c127890d0dba) (w 0x17c00c89210b2a 0x2d448780af1222 0x30b2109c1570af6 0x1742127c4c708be)))) (q (q (q (w 0x20542e4831794ba 0x330424586a1111e 0x1be4313862b1236 0x315437e43d98a3e) (w 0x1b7448b83d91032 0x1c64151824f121a 0x15ec10986bd17fa 0x244402f891502ae)) (q (w 0x55e00c80b5121e 0x246c354864d18d9 0x2f9c65586270c12 0x2464238861b083a) (w 0x84e289857b1242 0x2a0c44781ef115d 0x2aec6288b0d0316 0x173c38488131062))) (q (q (w 0x15ec37d8b290d66 0x131c28b8bcf1442 0xf66490864d0916 0x1ac221bc46307d1) (w 0x19c42f385c9863e 0x84c1ec891b0e06 0x246451084c70a2e 0x1acc5eb886c8427)) (q (w 0x186c32f8bf50a4e 0x189c48d864d0916 0x10bc2bd857087b3 0x244c1ec859305ae) (w 0x1fec00c86951212 0x205452e8caf101a 0x122c30d864d0d0e 0x245c02f86271236)))))) (q (q (q (q (q (w 0x241c29382d885af 0xb661a5834510da 0xde40e4818b1861 0x1bfc35986a50e16) (w 0x15ec2ca888f00e6 0x18ac34b83d916ae 0xfa4266880f1526 0xb6448a86290986)) (q (w 0x1934343881514ba 0x189c48d848b0c36 0x245c00c805f05ae 0xf66178837285af) (w 0x30e41bc8381120a 0x1fac106879b077e 0xd1416c886d120e 0x6402f832f0696))) (q (q (w 0x1b7416b848b0e06 0x17c00c8213121a 0x245c47f89191242 0x64109890d0dba) (w 0x12cc2d0421380be 0xb5e48a8a21098e 0x2d5c2d087af17f9 0x1b7448b86970c52)) (q (w 0x1bec5ae82d7121a 0x243c0ab82130d7a 0x6448a80af016a 0x318a057c91100be) (w 0xbb435640b58916 0x93c1b241578d82 0xd4428c4213985a 0x1c5a127cb57187e)))) (q (q (q (w 0x2f2c35542d78cce 0x108c2ee42d98d52 0x2bc250854f06cb 0xf22259c05f0032) (w 0x1f452444c3871e 0x211c4f6883303e6 0x4f42538277115e 0x17743528113186a)) (q (w 0x24842a785130a36 0xd14483834b10da 0x1b04250834916ae 0x146620c85dc84ef) (w 0x64250854f04ee 0x1bec206805f015e 0x2bc250854f0e06 0x1fca13bc05f0032))) (q (q (w 0x20c455d8a6b0ff6 0x296c5fa87090c02 0x9dc48c864d0866 0x248434a88cf1212) (w 0x153c25986fb0d66 0x17c05780190942 0x14644f54277921e 0x103620684a10a9e)) (q (w 0x27b431fc4a70bb9 0x20dc574868b068a 0x103448c864d0e12 0x1c0c37d86b31242) (w 0x64250854f0966 0x9de057827700be 0x153c13b84830bb9 0x17c00c80af0942))))) (q (q (q (q (w 0x9dc531891a84ef 0x2bc00c84a10a9e 0x153c2ec427780be 0x2bc250857b00be) (w 0x1bea13bc2770032 0x153c13b86bd06ca 0x17c00c80af0942 0x22bc04981e28033)) (q (w 0x242a02fc16302f2 0x18ca057c0190cf2 0x19f448b427784be 0x64632890a86cb) (w 0x204c0f2440d923a 0x294c4238bad0126 0x13ec0fa820b115e 0xf7c3638b2c8967))) (q (q (w 0x23c0448ad88c8b 0x194663383e8811f 0x15da32fc0ef06e5 0xfe45784669993a) (w 0x6447d469187be 0x42608480f88d43 0x1cb23a2c3df0b75 0xf0c3bdc2b90576)) (q (w 0x1e8e17d82148efb 0x22bc09e809f03cd 0x2e740b1809f82f2 0x132c178890f120a) (w 0x1aa435584af098e 0x1c24359867d0bce 0x246432687e11526 0x243436e83648f5b)))) (q (q (q (w 0x6448587ad06cb 0xd141e547ad9242 0x151c0bc8bcc8f5f 0x243c482886d0aca) (w 0x12bc26382f10966 0x1b7435486ab121a 0x1eb433e89170bce 0x29ac54987090d66)) (q (w 0x6448587df0fc2 0x248448c864d123e 0x1e9440f86b88f5b 0x100401f8ade8fa3) (w 0x4c428d832b02be 0x12cc43685470696 0x64485867d0fcf 0x172c24b884706ca))) (q (q (w 0x242c05787ad0b9a 0x246c20689110032 0x27c4824365923e 0x243c2b2816305e2) (w 0x1aac25784c70996 0x29ac33e85e70d52 0x1af400c890b0fbe 0x103448f8365015e)) (q (w 0x23c15280c4813f 0x1d1c21584cb0e2e 0x2d7459686a9049e 0x151c2f386ff0df6) (w 0x125c436867d108e 0x17342e584b30906 0x644858915013e 0xd9405786bd1236))))))) (q (q (w 0x27e488840d123e 0x93e48686a117a5 0x12cc5b2409f813e 0x4f44368443115e) (w 0x644858131186a 0x1a845d743658226 0x1da4502409f813e 0x310c35c47479076)) (q (w 0xc1427087d08f5b 0x1c3c3848491060b 0x24643268b291742 0x147c48489130cf2) (w 0x2a4c3f28ae9123e 0x1a5400c890b0fc2 0x1a8448b89211236 0x1fce488840d013e))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14794586003383372562438),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,657604719695413264),(12,1425487),(15,109962371203209),(16,109413823348873),(25,3122240455364105195389349438561857214248787978),(26,1859759),(47,7637735752571617239067),(71,932340790176391311),(79,1080987067548926040),(87,1925294),(90,111225787599529900205940815),(114,127242468005662085500534803),(115,66498742214450520209424524),(130,1589821252104175642),(132,64383048328715367900954771),(171,1121529911972421813),(176,8154433764214355206280),(208,981886983952629915),(209,12885540928),(220,1013416029702004872),(221,121508115734677),(224,8929206035155875668169),(232,309514329667067985550121500704),(264,161630893957126),(265,76473745663674071132086487),(266,34458075442046894512341010),(268,91819019944070),(269,94018043199622),(270,98416089710726),(271,124804368777350),(275,14905419600110310195234),(276,92918531571846),(277,95117554827398),(278,99515601338502),(285,194621209362531),(286,13429788193594314162220),(293,76473745663678469782593736),(295,1753262),(299,900811744359817350),(309,1139539913106481325),(310,16242262243),(315,1080992019110232241),(320,1053937981860438154),(321,1053944578930204810),(326,2974049),(362,132504104665257),(363,1139544862318100653),(364,9003105606939157643476),(365,75264598469610410966630544),(369,1378164161628233746),(379,1089973376486105234),(384,16617053857906804222971012032785301525),(386,2434178864865468838551823049048125),(388,128150416794022560659816468),(395,1932097572362125344),(434,73450324183862594677514328),(482,14056711751131564736544),(483,1026926830597578927),(492,133603280773274),(493,14794739153262386675778),(505,16617114724944771795730637837180223498),(507,12027736550504451858438),(518,1982638),(519,16175153379),(520,76473560885451966210875483),(523,125732122559049518329413640),(534,65289669010057027776749704),(538,2332724719933924086383570313297926),(539,1026942225304133832),(540,12175328513094859710474),(542,1058469622188753101),(544,1058466873409683663),(549,70730278001249820706291850),(559,130306826453197),(589,1026944424327389391),(592,133605763907758),(594,1085492869623087313),(601,7933032292481994334233),(605,12470512451469814947858),(609,869297544769175725),(630,1139531665762648237),(636,76473524203656097062863002),(652,123709555286215),(661,13466573562360965169186),(678,1121521666105114777),(683,11806353092076122865689),(715,2515266406971510306941989988876316),(720,1139536064883155144),(734,1135030266232520860),(735,12987016787981636993041),(740,1094498968359346327),(753,118211795427475),(755,15705358563),(756,16242270435),(757,136355885244595),(771,1094492920239800467),(774,1049465721267609750),(779,76171514204266814009647305),(786,13282196222757367775272),(793,1080992019110232232),(794,1117024664621220008),(795,37783211921949166198521888),(799,123709555286161),(802,76473745650164372365574357),(808,626472924366164552817562976456),(811,2515288693821595292415957181939756),(812,74957828291418468139728920),(813,1562802403186180128),(814,240188176272891670370858786847),(815,846779544618852499),(817,130307229155533),(820,8412701696994047139994),(822,1080994218401956012),(840,8929206035155875651785),(843,136905506881717),(844,1094503914685292717),(848,1892526),(860,13724918087124272185396),(861,13724936101522781667380),(866,1139544311555596466),(869,1135043461982863540),(870,1117027414004367540),(871,1135041812513849524),(872,1135043461982617780),(879,1837534626316075094),(887,1020099166546597742856454406176),(898,136904298733721),(911,14351864145614343323654),(912,3121521),(913,14499438098204019736582),(914,14647012050793696149510),(915,14315123789751604543522),(916,14942159955973048975366),(917,15089733908562725388294),(918,15089887040847405711394),(919,3023169),(920,3514655),(921,3547451),(922,309519165923766794971811274812),(923,3318025),(925,3318029),(926,3350797),(927,3186959),(928,3481873),(929,3514641),(930,8265136760399987286172),(931,14056828844170509803542),(932,3186967),(936,3449113),(937,3547417),(940,3416349),(941,3514653),(942,3547421),(943,3023135),(947,127008023134343),(948,3547423),(949,1094498968963268755),(950,14794739135668052885538),(951,14499591248083033849922),(952,1819520227806593110),(953,3187015),(954,96217939001483),(956,1121523315238314134),(957,123616834470152191827386402),(958,8296297843674519892463142905856032),(959,4612172457219889520669),(960,3219763),(961,827009236169938983353821290570),(963,3383611),(964,3416379),(966,3121467),(967,3350845),(968,80273610948675),(973,3547457),(974,3285347),(975,12952510513),(976,3285357),(977,34458075464564892649193490),(978,14942313105852063088706),(979,711649014735487006),(980,15052993570294320398402),(981,1035908187906162790),(982,2434178864865468816020628893401122),(983,16711688380),(984,1089951383434608754),(986,34156139261164601313984526),(988,3481935),(989,3514703),(991,2312442308819152052944432278290450),(993,1080944184179867760),(995,2892119),(996,3449175),(1000,2434178864865468816033824912195636),(1001,2842911),(1003,3514715),(1005,7674768884196946591880),(1006,702641815480746012),(1011,616563660731779510562525552673),(1012,1116972981198831736),(1014,116010826219667),(1015,1053922586415644778),(1017,106697001820991241830989916),(1018,3383655),(1020,827009236169709322316370542671),(1021,3383659),(1022,3416427),(1026,8855419025868775497821),(1027,136355885326525),(1028,13318999609771288756258),(1029,3579064710499651502097),(1032,94018915745931),(1036,139104932921525),(1041,2842959),(1042,11585118278274758623261),(1043,8412526043962317013138),(1044,3449209),(1045,11806208973589243494429),(1047,109411771653769707727052827),(1050,34156139261156903793066016),(1054,8634062630277010899082),(1058,8966104026352293486731),(1077,684627416971264024),(1094,133605831188693),(1110,133605831123122),(1128,12349489287),(1130,837749804301860922),(1132,864771402066083904),(1133,24181431311140196295327758),(1135,927821796849270862),(1137,963869287847886934),(1139,981864992377716826),(1141,1008886590141939808),(1143,23879015370781403396653070),(1145,10671472667),(1147,127004801384586),(1153,1135006073687965820),(1269,1094495120471548102),(1270,864786795631353905),(1271,12322934001327489499206),(1272,827018908498896205596313862214),(1273,14020088509751939129436),(1274,125359158403281),(1275,16644882646),(1276,3383583),(1277,2629919),(1278,9150621011629736509529),(1279,309514329667067985549920043037),(1280,1292568831210160160),(1281,9150666047626010296409),(1282,10551947470165694996502),(1283,5801383230797183359292692140400662),(1284,1292568830941724704),(1286,8264979067335235330075),(1287,1026940026482163865),(1288,12986944725439260139551),(1289,8486484160886587252763),(1290,1589788262728417302),(1291,8855473062466563088465),(1292,87421510426771),(1293,2028448957264014187371642338213922),(1294,8486304010308785717382),(1295,10066796595),(1296,8966108532151884112046),(1297,1117027414004408500),(1298,282280554205720108030715330578),(1299,8855139778499468304443),(1300,12349489175),(1301,8412683683694915035271),(1302,15436791929),(1303,10551947470165694996494),(1304,86441775180659589822799886),(1305,599233709292125307270466224332),(1306,1008885485730537503),(1307,1094477525801844870),(1308,118208171557006),(1309,1135043461982617785),(1310,118211527385238),(1311,968369583906365473),(1312,139104596893867),(1313,1445688469694529562),(1314,1026944424864342170),(1315,1139547611231568050),(1316,19647258394216945615552526),(1317,123709018415257),(1318,3121505),(1319,118208171548814),(1320,118208171557017),(1322,10671571097),(1323,963850593868234838),(1324,9297875165764312416380),(1326,3514721),(1328,1445708812874547232),(1329,132506252411081),(1330,1292586425543950368),(1331,1445724207648047164),(1332,542271843057589384330219454556),(1333,3383643),(1334,2892123),(1335,2842939),(1336,2580767),(1337,3121499),(1338,1134987379708313724),(1339,9298028310144627409052),(1340,1139536065151566031),(1341,1139536065151492249),(1342,1139536065151606984),(1343,76171477324290564715593902),(1344,1139536612692541596),(1346,986403780672577675),(1347,1414228693312036890),(1348,990912328639307915),(1349,106115489980589),(1350,139101174358189),(1351,127005539819670),(1352,3481963),(1353,3416445),(1354,297135834677144667480610062360),(1356,14315123807345938333762),(1357,16980418748),(1358,136353804435486),(1359,102815008759955),(1360,1139547611231617208),(1361,133606032556210),(1362,842270997189091467),(1363,102816283877515),(1364,29319845722916825407553568),(1365,986391133402873998),(1366,986407080079573139),(1367,82473171107974),(1368,788217356300238987),(1369,932341340804694166),(1370,133055269830720),(1371,1139547611231699122),(1372,120407194779795),(1373,3383631),(1374,2892111),(1375,29319698112943135964528654),(1376,3416411),(1377,9335174030110500782264),(1378,1139547611231748312),(1379,2744607),(1380,24181431293125797785845777),(1381,24181431293125797785813006),(1382,1134992872366907451),(1383,8486340029205837258813),(1384,8929061886975671803965),(1385,102815478497427),(1386,19647110820264355939139598),(1387,106114684657821),(1388,95667310641286),(1389,16309330130),(1390,9335151511563212128460),(1391,1035923583082487942),(1392,16242098279),(1393,8486340030308973068315),(1394,106115422920874),(1395,16711983288),(1396,3481969),(1397,1117010367009792089),(1398,9298167939323382202461),(1400,8929206035155875692742),(1401,102816753819802),(1402,1855518784631537696),(1403,19647258443769736931311642),(1404,104576695564619044209549341),(1405,2028404384168011861222355525255174),(1406,1711502556964683836),(1407,1053944579265749130),(1408,1139545411738575036),(1409,76170407025783484955279484),(1411,14020088508102268911676),(1412,1035947225132884102),(1413,8486470663288824971398),(1414,1094495120404332698),(1415,13577366650333239574576),(1416,8412728729038447345864),(1417,7084252354570109820987),(1419,1026942225639637192),(1420,1103507267595632840),(1421,1026944424662982860),(1422,968389382498336903),(1423,1121521666642092236),(1424,9150449853405299318936),(1425,76171514204269013838266580),(1426,7084401006900636123292),(1427,1026944424931451080),(1428,874060931337305936670510252112),(1429,136903694680169),(1430,75264635363109006095352008),(1431,1121515066820534441),(1432,1035925782508257414),(1433,12953493680),(1434,1558361475721682970),(1435,4219236431911799145939152583876742),(1436,626471413208890032881827225804),(1437,1013428677844312214),(1438,9298280542513307254996),(1439,87421510361227),(1440,133603213492374),(1441,15101264077),(1442,1117016417008984216),(1443,133603213525146),(1444,869297544030929050),(1445,9187573047126564462797),(1446,15101296841),(1448,1121530462131003561),(1449,3023201),(1450,1094495120471548054),(1452,1094498968963555482),(1453,1139544861244612796),(1454,136905573990569),(1455,118211594494102),(1456,136905573990593),(1457,29319845722898681519357974),(1459,120410617782426),(1460,6973675491067398676618),(1461,10551929440923711389721),(1462,133605831098555),(1463,27808651491856696322809878),(1464,1040450275608510665),(1465,1094503914617913483),(1466,1292566082363932698),(1467,1121520016703504534),(1468,1139544860908822701),(1469,8634067138824709456076),(1470,11806479192865420607517),(1471,134156727500883),(1472,34155733486843123370377230),(1473,13356005721448725102666),(1474,1026944424662892697),(1475,104576031414278396255133725),(1476,134702725243050),(1477,29319698112917294823981078),(1478,29319698112917294823981070),(1479,981902380739747991),(1480,10551803340134145040406),(1481,5756068777307792465944),(1482,62871522110316104501043340),(1483,1040449725517127830),(1484,12765709902292852490266),(1485,1562802403186245664),(1486,29319845736440270149648410),(1487,134156727894203),(1488,13577312604388663763017),(1490,716157013214765195),(1491,29319698112943136233275424),(1492,134156726722611),(1493,13577312604388730871887),(1496,16644882606),(1499,1715924790516842528),(1500,16644423783),(1501,34155069322960336895287313),(1502,1873550777474809888),(1503,37783211944482009621430304),(1505,29319845722916825340444701),(1506,1445724207111176252),(1507,1135043461982617789),(1511,118761685926023),(1512,9187311810302442152023),(1517,14429708442),(1519,136905506963637),(1520,24181431311140196295327761),(1521,118761685827737),(1522,34156139369260888311283782),(1523,8486475169637500305608),(1524,7674534665130284777607),(1525,1035941177416278200),(1527,616567892894588977933727752392),(1528,1121520017039089872),(1529,1035929081311772840),(1531,37783396483989137116569680),(1532,133603213639846),(1533,1121530463808970968),(1534,1139547611231781084),(1536,29319845722916825407619104),(1537,8855486620552901755047),(1538,616566683599825468032359530663),(1539,1711502556964552764),(1540,15101296721),(1541,27808651527870649867649046),(1542,136905506832565),(1543,72544146395569371177484438),(1544,12765561280205473407007),(1545,1040450275608019079),(1546,76171477315282266889027794),(1547,75264118786712700272099528),(1548,1508759207657734176),(1549,29319845686895725909377038),(1551,15101239504),(1552,10671538315),(1553,34155069322960886986653713),(1555,8043618171440365387911),(1556,133603012108435),(1557,10551893412126692425745),(1558,1121521666105204940),(1559,123708816728209),(1563,123708749971630),(1566,101167016583337),(1568,1135041812513849533),(1572,1914073277308387342),(1573,16242098350),(1574,19647258430245742634549270),(1575,34156139369251542462447686),(1577,118761685827607),(1579,12348448791),(1580,87421241925767),(1581,7969822195092963901585),(1582,29319845686869884500394006),(1583,15101239470),(1584,1878069771875745852),(1589,118761685434451),(1591,34155991687204313848217632),(1592,12765709898993713274909),(1593,968389378673074311),(1594,1040450275608436886),(1595,846779545692643467),(1596,139104530219189),(1597,7383693401798483610300883088785451),(1599,1058449279075721355),(1600,101165472858259),(1601,12765628834750780817487),(1602,12766097217358431739983),(1605,1932097572630626384),(1606,972895731106177177),(1607,1139536064882999453),(1609,1139544311555875029),(1610,1085492869623152852),(1611,8929264583050610270409),(1613,1441253589946695712),(1614,1026942225773822109),(1615,623997044361353740367232049351),(1616,972895730502123655),(1617,136902151209136),(1618,37782916796570231252451357),(1619,1089973375546343570),(1620,1121520016703463627),(1622,127008090284167),(1624,623997044472097264001439473880),(1625,623995835435588178280642674888),(1627,11806479192865622130720),(1629,990912328638898323),(1630,11806479192865622065184)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2456446,get4 s2456446 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2456446 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x145a3ffc19b16e5 0x145a409c4cb026e 0x21b4483813105b6 0xb6e2598a3f0fce) (w 0x241445787470e11 0x2db4089813d0d66 0x1c22259c5170d52 0x2d02182c70f060a)) (q (w 0x14443a3c2f1143a 0x17c24089050802 0x12bc2b18565085e 0x17e409808f0966) (w 0x11fc3588a691619 0x243c4f584c70802 0xc144188a6b00be 0x104c24b8491108e))) (q (q (w 0x193416d85cf0906 0x243433c89190bce 0x1a5448489130dba 0x245c48f851f1236) (w 0x242c49086a10fe6 0x27c20689110032 0x1aac18f851a80bf 0x1a8459685e7083a)) (q (w 0x244448a8bd1121a 0x17c35e86fb0dfe 0x247c04f851f081a 0xffc5f1405f815e) (w 0x6448586d5122e 0x2bac299886d0a3e 0x17c488809f0dc2 0x23e265851680bf)))) (q (q (q (w 0x76a04fc2f506ed 0x19cc02f40af8fa6 0x1aaa02fc0191216 0x2d4c2e841db85ba) (w 0x4fc58e42db8d0e 0x2a242ba818715b2 0x1654447857b098e 0x243c20680191216)) (q (w 0x244402f89210b02 0x10062668cba860b 0x2ec2182c305049d 0x303c37e447f8d7a) (w 0x2ee45ae83490a1a 0x1aa41d5866d07ba 0x245438a87190822 0x223c182840d0af6))) (q (q (w 0x179c488805f0b06 0x11fc1824411922e 0xf8c336447f881a 0x10441d582d90967) (w 0x179c23f87150e32 0x242c33c867d0ce6 0xc14206857b0032 0x17c4878583111e)) (q (w 0xd9428e44119222 0x179c649855d07f2 0x110421d8a0f0cfa 0x131c28f82130ae2) (w 0x15ec48889151442 0x1044182840d00be 0x1a3202fc0191216 0x125c2df830596a6))))) (q (q (q (q (w 0x17e02f824e86cb 0x782127ca3706e5 0x29bc1b144118266 0x11fe2b585128883) (w 0x1034250854f0bb9 0x245402f8c5f0936 0x245c5dc80191216 0x6600c890b0cfa)) (q (w 0x29f202fc4f507d1 0x10362ee85db0a9e 0x2c7a266c7bb1001 0x13c4367456b8932) (w 0x7923f3c6fd0d43 0x5bc2b247f38252 0xa40788218903f 0x7462c081d0905b))) (q (q (w 0xc02419c27906e9 0x934147845509c6 0x27fa147c1b50366 0x2aec23c43018b2a) (w 0x138e02d821a88ab 0x32f2423c3850e1d 0x1cbc587488f978a 0x14cc19b8c008e5f)) (q (w 0x5c40ba872a919f 0xefc181870c91f7 0x16b41f44387870e 0x160c5e148ff8b62) (w 0xdec19883be920b 0x13c427386a89217 0x5e408285ca9223 0x244e27384d0820b)))) (q (q (q (w 0x2c4248ac0e30429 0x6040f1491989de 0x282e2738b8e93ff 0x173450eca6d0ac5) (w 0x28fe55e84769443 0x294e1698353079d 0x296e1cf834d0795 0xdca52fc2cd15ad)) (q (w 0xe7c1e54a6985ea 0x72407481cc94df 0x9942158b9481d3 0x9c28d4a83819a) (w 0x3cc1b84a9783ca 0x5ac0eb4abd86ea 0x2b6665886fa95af 0x2bae5918cb31659))) (q (q (w 0xdda577c30d076d 0x3bc10e4b058646 0x15dc27484369623 0x4d455c44378af2) (w 0x2c562648b0a9573 0x1ac258ec4c70d61 0x2c8e26386a9061e 0x2d3e15e872f1979)) (q (w 0x21e25abc2470655 0x80c1e04b65841a 0x4d40f04b7386fe 0x21dc09a886a971f) (w 0x2e8e0ca81e2972b 0x174e5878b530ba5 0x1c6438b84690b75 0x2ebe57389c6975b)))))) (q (q (q (q (q (w 0x2bea5d8c51f0df5 0x146a2f6c3d70bda 0x310257dc427083a 0x9c5844bb38e26) (w 0x295a584c51d0a2e 0x2c425dac1390266 0x2ee619583250272 0x126a5e0c4e909a5)) (q (w 0x101a5e1c5dd0b5a 0x3f40d944078836 0x1af45cf40fd82da 0x2f16247868c82db) (w 0x174216dc48b05b5 0x19ec00c4a3f947e 0x2f2e1c4889c9793 0x251445981f91095))) (q (q (w 0x22f41f88be4979b 0x22e446388c3116e 0x2f46245847687e3 0x270c007800b0f61) (w 0xb1415f800a97a7 0xb1415f8bd297ab 0xb1415f882697af 0x3c00588d497b3)) (q (w 0x65c1bb4bdd925e 0x49c04e81e497cb 0x2f760088bdc97db 0xdd25fac2790435) (w 0x13a426a4bff8326 0xf145834c0f8ada 0xf161c482030b1a 0x2c007801111b1)))) (q (q (q (w 0x4b41964c1d9292 0x22b451d4c25848a 0x27446c4c318d56 0x30d64838c33812e) (w 0x1b3261cc4e909a1 0xf40ad4b019602 0x30ee079832c807b 0x30fe12d82550569)) (q (w 0x25e2365cb010d95 0x22aa580c48d092e 0x2c22621c5810b06 0x940f24c458ece) (w 0x63c1b6821b065a 0x692623c12900b6 0xd43554c51898e 0x317e57d86fa98ab))) (q (q (w 0x1aa2631c6490d05 0x2c2a632c5170dee 0x10cc23a4c678cfe 0x31b6219847698d3) (w 0x2c2a63ec17d171d 0x63c5c74c878996 0x24404b8012971f 0x2740f34c89813a)) (q (w 0x31243ea4c918276 0x2aba624c56307d6 0x9141964c99827a 0x2140458aae9957) (w 0x16544d24caf827a 0x103a621cc431136 0x2d0c2e0440f8cde 0x1af438b4cb18bb2))))) (q (q (q (q (w 0x32d6234866c9967 0x17025bfc6b316fd 0x2bb22e0c3dd07be 0x17045a64aed9886) (w 0x32e61aa83ce9887 0x29a653480f50d59 0x1c6265dc64d1189 0xad265ac717196a)) (q (w 0x129c1f44cbf811a 0x16842dd4cc18946 0x13d4647846314fa 0x1bfc2138c029987) (w 0xf7c6024cc58dfa 0x301666286cf09e2 0x2a72663c18b0aed 0x122c2e74cc98696))) (q (q (w 0x187630e86889997 0xf22666c04102b5 0x18b43494ccf8726 0x1c5c661871a8c5b) (w 0x334602e819c9987 0x159a669c6dd1171 0x242024cd58866 0x18d266bc4d515e2)) (q (w 0x98e37c8263084e 0x1c6a31ac5811175 0x18a41f446f98af6 0x336e02e81a699b3) (w 0xec61d882350765 0xf3a1d9c3450649 0xd1438143c7878e 0x4e4122802e99bb)))) (q (q (q (w 0xd041e7402f813a 0x30ec2084cdf858a 0x108c02f4ce18266 0x17e2ee8b430bb2) (w 0xc3c35280f705ed 0xf7c1f184ac99c7 0x339e21989dc99cb 0x1e9a674c30f0649)) (q (w 0x10745f34ceb826e 0x149c4d84ced8a26 0xe941e44cef910a 0x3bc17b4cf1857e) (w 0x1c72679c32b064a 0x1c761f185ab0cda 0x298e1ee8b8514c5 0x28e40c9818f155d))) (q (q (w 0x10743814cf5827a 0x9e45884cf78a26 0x22f267cc37306ea 0x28d651a8843041e) (w 0x1772522c59f1489 0x14f448c4cfb9636 0xf741f185589233 0x282e2868a0a99fb)) (q (w 0x303a5d9c4f51765 0x17dc6014c0f81ea 0x2ed609e8bb49807 0x209a51aca351799) (w 0x49c62c48278022 0x32ae09f8caa979b 0x17b20e0c4210381 0x150c67b4217842e))))))) (q (q (q (q (q (q (w 0x305656d8c148bdb 0x19123dfc3d50f7d 0x17cc3e8464587ce 0x17e2fb805e8fa3) (w 0x3112662cae71989 0x1c59b4c458046 0x2ac00380ac966f 0x2b62a186908157)) (q (w 0x29a2348c68118cd 0x83446742f585ea 0xf1615e83c4919f 0x29a64da81ef1155) (w 0x1aaa5eec92f17b9 0x31ca633c8ad0da2 0x9146534c738046 0x1c004819c99ef))) (q (q (w 0x33fe1c48636833b 0x309a680c2911435 0x1732613c1e7000e 0x2c7c5b04d0394ba) (w 0x341e219877e9a0b 0x22644c18ca51325 0x342e2578b0a9a13 0xcaa686c4050a35)) (q (w 0x2a4c5834d0f8046 0x5f42084d118fc2 0x34561238cc49a27 0x345e09982f30659) (w 0x4f467989110ab1 0x3454319832b0462 0x1bf4213867f006a 0x346e68a832a9a33)))) (q (q (q (w 0x224a68ec4af0d61 0x32042084d1f8402 0x5fc0f14c818266 0xce02380329a43) (w 0x1aaa404c8090c49 0x91410c4d238c26 0x123c4b74bb99772 0x2440f24d2590aa)) (q (w 0x3c00887aa9a4f 0x2f5616282bf17aa 0x2c00780110fd1 0xcec1a28d29938e) (w 0x79a695c25b057e 0x10cc2b44c3b9876 0x190e21986429a5b 0x31c4697ca730e19))) (q (q (w 0x34ce21580449a63 0x30c269ac131064d 0x1b2c16b4c3185e2 0x167438d42d78cce) (w 0x34e62d88b1a9a6f 0x34ee15a831d06e1 0x2c0078011043d 0xb944134d3d8bea)) (q (w 0x3c00882189a7f 0x350e15f84c29a83 0x277a6a2c4eb0d9d 0x268a35ac9e30d6a) (w 0xf226a3c8a90b1a 0xaa61c68ae50552 0x2b961aa82c50791 0x67a6a4c67f0bcd))))) (q (q (q (q (w 0x352e55e837500ba 0x1aa26a6c4f515d5 0x131c5e74d4f898e 0x59c0b2872a9aa3) (w 0x59e6888cca82cb 0x45c3954d118b2a 0x2c1c3908b0e9aa7 0xdd41cc8d3e8e43)) (q (w 0x17a43244d5586ee 0xb341698d3e8bd3 0x355e17883708c93 0xc9a1b7c18506dd) (w 0x35661788bf90052 0xa41208d3f064d 0x356e3bd87a88053 0x2c5a365c6cb0e2d))) (q (q (w 0x2c5e28b851d0836 0x33aa457c681115d 0x12cc3664ceb9956 0x352a259ccb50d96) (w 0x94687456f8ade 0x108c21087029a1f 0xbc417286ce9a97 0x357609b83268d9f)) (q (w 0xf226afc2470649 0x2dfc3864d6186ce 0x1f9c66e4b7f8aca 0x358e33b88c48fcf) (w 0x359637e86a10e05 0xf3c2ec825d02c1 0xcfc1a48d3c82c3 0x35a61cb83729acf)))) (q (q (q (w 0x2e526b5c09710d9 0x7625cac4fb0276 0x2de438c4d6d8a0e 0x3c00587ee96f3) (w 0x2f126b7c9bb0022 0x1d945648ae90c02 0x1f42478a2f02f2 0x35c61378abc9593)) (q (w 0x35ce008800b0435 0x44007800b11bd 0xb9c1924d7592e6 0x35e60b4889a9aef) (w 0x626bdc1d7145e 0x1af437e4d7d8cea 0x25bc21989949aff 0x35e60bc8d789b03))) (q (q (w 0x360e37d85d50e29 0x360c2fd86c70949 0x10cc5b74d838d26 0x4400588ea96df) (w 0xb2c00c4d85801e 0x5bc0bc888a9b0f 0x7c40fa88549b13 0x363600780129b17)) (q (w 0x1eaa6c2c9a91b09 0x26e400780110016 0x36461d083ca9b1f 0x15d25e9c01117a5) (w 0x364e2638b67162e 0x365620e842713d5 0x365e20c842113d5 0x1c0a6ccc4f11475)))))) (q (q (q (q (q (w 0x17e2a986ff00be 0x10e21280bd0085 0x2f62fd85f70df5 0x34c61c4858d1a61) (w 0xa026cdc2f10d59 0xf32323c0350c8e 0x8d45904d9d859a 0x110622085669643)) (q (w 0x1e926cfc79b0aad 0xcdc2ab4da18b1e 0x2fb40bf8a569b47 0x369e164890c9b4b) (w 0x1f426d4c77b1041 0xefc2c9858f0606 0x36ae3268b070e16 0x36b62c9858f0f51))) (q (q (w 0x163c1818da90d71 0x297454985cf0e16 0x203e3438815101e 0x36820edc6b303b5) (w 0x2444ff48158b26 0x1a1c20a85d09b43 0x8fc4714da9892a 0x28660be8a189b5f)) (q (w 0x78a6d8c51f1421 0x115c32b4db38122 0x36d62c085ce8caf 0x2cfa6dbc72b1b59) (w 0x1bb46814db982fe 0x340e38686371072 0x340c37386e51801 0x340e0ba871e9803)))) (q (q (q (w 0x1bfa313c6270df9 0x12742ee4dbb8aa6 0x17642d68cc09b7b 0x2e146e0c5dd1b7f) (w 0x214444c8dc3985e 0x7ec0fb81ed1306 0x37160f98877130e 0x22625e2c2bd1789)) (q (w 0x82410188771432 0x27404b885114ae 0x22b42684a198122 0x18e42b34dc78d62) (w 0x369444c4dc98e1e 0x3b4104820310ee 0x369650c81e503c6 0x2dfe5498ac116fd))) (q (q (w 0x238a6e5c3a311c5 0xf341e783a306a6 0xafc4714dcd94b6 0x37366e68a5b058a) (w 0x36d26e5c39f1b95 0xd3c5374db5892e 0x373e66085dc94df 0x26345808b4f1315)) (q (w 0x374633a86810cf6 0x31726e9c4991709 0x238a6eac1790b02 0x1be26ebc3a90756) (w 0x297434585cf0c96 0x1be63cb879915d2 0xd826ecc583103d 0xa8c5924ddb82d2))))) (q (q (q (q (w 0x377635e8c54964b 0x3302279c4f30399 0x377e2ec85db0a96 0x2c966ee8b2517f9) (w 0x238a6f0c6bd0e31 0x5c46814de3874a 0x37962cd8b1e9a07 0x16c424d8b1f0bb9)) (q (w 0x16c458f4de78b5a 0x35fa6f4c5db0bba 0x378a6f5c61b065e 0x22343284de38742) (w 0x22626f6c3df07c6 0xde41bf8de10b66 0x16040bc8b7e9bdf 0x37ce33f89f69be3))) (q (q (w 0x77c5d2808b14ad 0x37de6f9890c9beb 0x37e64c786d31321 0x260444c818314a9) (w 0x37c26fdc5810b2a 0xd8a6f8c179150e 0x10cc6084dfd9b92 0x1acc30d8bb09bff)) (q (w 0x29743858bab0ba2 0x1e5c3cc8a9315d2 0x20e25d8c48b0f2a 0x1c0c6d5851f062e) (w 0xcbc407861b0c3e 0x19345d883bf197a 0x26244c6898b0916 0x256433f86750cf6)))) (q (q (q (w 0x264c1c088e1130a 0x1a546fb86e11252 0x1a044b5898303f6 0xcfc1a488e2862f) (w 0x1dbc3e68534901f 0x243418b88b891c3 0xd7c06f87a2862f 0x19d448640df86c6)) (q (w 0x78c0bf8bb8930b 0x34241df8d13065e 0x122c32680911762 0x37444b5898b10a2) (w 0xe044c186810cf6 0xc5c6fb89291326 0x2ec64868985131a 0x9244188c071989))) (q (q (w 0x5fc1b08a570f0e 0xcac6fa82dd02c6 0x4a46fd8c29064e 0x226443b88510696) (w 0x2ec4103820d041e 0xe044c18317130a 0xc5e6fb89291326 0x3225d8c1131409)) (q (w 0x2b844c44c0780de 0xc5c486867f1a13 0xc3c60243179282 0x315c1b04c05998a) (w 0x1e4c4fc8787140a 0x33ca62bc1790782 0x109c13b4dab9b5e 0x1bfa13bcaa11afe)))))))) (q (q (q (q (q (q (q (w 0x20643648633084e 0x8f6295823c9033 0x22640b48a551171 0xb62295c1631252) (w 0x1af46f68de10b52 0x2f3402a8a569b5f 0x4a46898a5503ca 0x18a42aa87029ba3)) (q (w 0x19ec48645558696 0xb6c325824a9beb 0xb6428f861b084e 0x1af46f68aa11afe) (w 0xea41a4823f19e6 0x92e4c689871bae 0x5a437f8d191171 0xefc1b0832f0a56))) (q (q (w 0x332c3f5879b0e66 0x377459282dd0af6 0x92c44c8ae10d7a 0x262401a892906f2) (w 0x37dc33f868112d6 0x25044c183171bea 0x36ba125c675131a 0x186c6bf43a9930e)) (q (w 0xefc6f58baa8a57 0x1fac3f2879b15d2 0x15ec44c8ccb06fe 0x32cc6f083a90c96) (w 0x26344b5824b1a12 0x19d401a867f0d02 0x37dc4c18df51252 0x92e4868941062e)))) (q (q (q (w 0x226443b8dd110a1 0x81c106820f1172 0x25044c1824b03f6 0xc3418883248497) (w 0xea617d8914862f 0x199c58f880f1585 0xb62332c9870cca 0x245635e89871bda)) (q (w 0x36aa561c23f19e5 0x17fc3444b25901e 0x1e5c3fd8ae91706 0x33ce3268cbd0f26) (w 0x30bc6f48b1f1b7d 0x33cc15e88511a33 0x10cc326877f1132 0x19ec4c4896b1316))) (q (q (w 0x26344c3867f0d02 0x92c4c0890d130a 0x37dc4a089291326 0x176c6f285dc99e7) (w 0x2c7c2cc85d89b57 0x36ae6d584a31982 0x2c1c587857b1811 0x1e543cb8a9315d2)) (q (w 0x37d44c58381197a 0x264c49489410496 0x2142604c985131a 0x30246d5c2bd1b56) (w 0x261c6798985131a 0x30266fb824b1282 0x19fc33d89151a11 0x37dc4868675006a))))) (q (q (q (q (w 0x14ac34449159812 0x2ba45bc864b101e 0x2b843cb86bd17fa 0x19ac592452b8782) (w 0x1c6c36386c91466 0x14ac1bc8def16b6 0x19fc340867b1312 0x26342ce89411252)) (q (w 0x302448a8df7130a 0x175a295c90d0496 0x360c38a868f0de6 0x36ac4c646658cca) (w 0x37dc29582b70cca 0x25044c389150b3a 0x2262295cc090496 0x2ed443b817f03fe))) (q (q (w 0x21440f281e31bbe 0x22e44c38da51432 0x2432332c90d1b8a 0x292a347c8b91b4a) (w 0x80c43b88511982 0x166c44c83e903fe 0x203e4c3859f0b32 0x250412586650a55)) (q (w 0x79450c890c8ccb 0x14ac6e288b90252 0xd448649159282 0x2644369898f182a) (w 0x16b42688cc11bd2 0x214444c85b31a26 0x245443b820903fe 0x92c4c38665101e)))) (q (q (q (w 0x14ac4a08dc51172 0x372c6ce88e28497 0x14ae125833b0682 0xf2c1e782d31b95) (w 0x3672295c24b0a56 0xcec1a088e31bc6 0xb4c6f146658496 0x92c33283cb079e)) (q (w 0x1b5c36d89e48ccb 0x24561378d3e901f 0x218a494c27918ed 0xa5c1db49858dae) (w 0x624c8c37306ee 0x141450a4a1984de 0x302a50acb9d0b9a 0x13f650a84fd0a02))) (q (q (w 0x1da455d8d6d08f1 0x2b2a50ac7eb0fbe 0x28542e8850109fe 0x28562c0870c89ff) (w 0x217a525c67f0031 0x2b2e580884f0916 0x2d8a580c6db13bd 0x2ecc37f4b2582d6)) (q (w 0x13bc213855896c7 0x35ca604c6ff0dfa 0x1af416c4c77801e 0x44007819e99e7) (w 0x2c962c18b249a13 0xc925e9c9c317a5 0x2c0078d6d8432 0x332c5a98baa9ae7)))))) (q (q (q (q (q (w 0x122c1828cca96a7 0x2e662198b98860b 0x72a31ac6351199 0xe244f14d838af6) (w 0x5ac4cf4da5914a 0x5e427e4dab914a 0x25b40b7889689fb 0x2a5617d8a949b5f)) (q (w 0x371a168c2d1180d 0x1bc0e44c07843e 0x3c69f8d689ba3 0x66c0cc88de9baf) (w 0x2c0088d8c9bbb 0xb4624f82d09b1b 0x374224fc0710389 0x4340e24dd18756))) (q (q (w 0x42c0ac4de58b46 0x35ce4138d729bd7 0x13f26b6c21d1ad9 0x1c2024ded8b02) (w 0x316e1a38c5a9bdf 0x34d23a5c74b023d 0x3126fac33d05d2 0x1b3c37f4df780ca)) (q (w 0x1c943aa817a8d9f 0x10cc45140e181c2 0x81c107884082f7 0x203e4078df88eab) (w 0x87a6fcc1230f4d 0x15926fdc5e70492 0x1bfa21ac567086a 0x25e21a8c3510d82)))) (q (q (q (w 0x2782700c9770c9a 0x443ee4e039996 0x2742702c00f0016 0x381e57089890db6) (w 0x382646586d51185 0x1f0a5d2c17f1749 0x382e007800b0022 0x1ea2706c207112d)) (q (w 0xa840e24e0f8afa 0x32cc7034e11875e 0x385636086fc9c27 0x2e1a70bc1ef1125) (w 0x13345c14e198b06 0x387653987089c37 0x387e219816b1845 0x29962c18a6515ad))) (q (q (w 0xe8611a83a11969 0x2fe06080bf08dd 0x35ca060ca691199 0x1b644e6446f8022) (w 0x2b5e0f78b9094d3 0x253a6b9c38f1b39 0x21c26cec883041a 0x21a2710c1fb03ea)) (q (w 0x239a711c1fb041a 0x3896008800f0016 0x25f2705c9bf1c15 0x3892713c8750a66) (w 0x82c4284e259332 0x21646c64e2990ee 0x97c5fc87e690b3 0x94e1a0823104a6))))) (q (q (q (q (w 0x280a01cc0390299 0x17342e78e270916 0x82c434414d8b8a 0x7d441f47e783f2) (w 0xb523f3c7e71086 0x1b744cd42d58682 0x1b744ea4a039302 0x1b5c44c4d8d9326)) (q (w 0x1b5c4f04e279152 0x8044524e2b931a 0x38043874e2d9106 0x13dc0874e2f92fe) (w 0x2542718c1c30392 0x2b2a719c94b0db2 0x209a167c2cd059e 0xe7c7124e35975e))) (q (q (w 0x209c55b4e378746 0x244431885589c73 0x2d022accd7f1542 0xb45854e3b8046) (w 0x305271ec32b0a3a 0x13d45bd4e3f9222 0x1472720ca3b07c6 0x5e44d24e438c2a)) (q (w 0x1b544f04e459276 0x391e2e885bf142e 0x392649886d51271 0x11401084290a35) (w 0x4dc09f821e8043 0x1b4c36a89d09c97 0x285c36a88629c9b 0x27e43ef85d11c8e)))) (q (q (q (w 0x391e36c89e4942f 0x393e4bd848d10c1 0x274a728c6d313bd 0x2782723ce4d1c8e) (w 0x1b4c4f04e519ca2 0x395636c89ce9ca7 0x1b644bd4e5793be 0x282c3544e5992ea)) (q (w 0x266a72dc6bd1542 0x1572592c8a1164a 0x397628b851d0836 0xeca72fc3fb18a5) (w 0x2c730c0110432 0x296c1d1800f104e 0x266a731cae70796 0x227c7024e65898e))) (q (q (w 0x399e36a89b89c0b 0x39a64e686dd1315 0x2632735c0070349 0x267a736c8830a4e) (w 0x1b744c64e6f960e 0x1b7444c4e71939e 0x343c6b64e739142 0x4f40f081e502fe)) (q (w 0x2145d14e759a26 0x39de09c8c589747 0x32bc73cc13d03c9 0x266c36a89a29cf7) (w 0x65456d8d929cfb 0x1b544ed4e7f898e 0x3a0e35386189d03 0x30c06484250089))))))) (q (q (q (q (q (q (w 0x9961328d329d0b 0x2e52021c01d0085 0x26e45ea4b958256 0x5861a9816097ab) (w 0x2ce2675c13d19d5 0xf8430b4b398b56 0x17be2f788088c2f 0x195a16bc23505ad)) (q (w 0x7ac70f46578be2 0x8f62f8823c9013 0x30122b7c56f06e9 0xf8453145f195ce) (w 0x1b0e3618b3894c7 0xaa2210c4210c2d 0x81c18042a98676 0x185e0f78a648603))) (q (q (w 0x299609c81330435 0x134c27483e30895 0x2614428444b907a 0x261619d8d9089a7) (w 0x2ce65848c271615 0x1546408d0f155d 0x301609e81e103ca 0x3342613c64d1359)) (q (w 0x1ac42ba857105e6 0x34ce08c8b9099a3 0x307e2ee8c1f0ab5 0x11262f486790891) (w 0x22426c8c16f1155 0x176270fc92b0b1a 0x2102279c5ad09e6 0x2e4c4344e8783e2)))) (q (q (q (w 0x23340f488aa9727 0x231c0f488a49d13 0x3a360f48b909d17 0x1772747c39f1a51) (w 0x166c6608e91970a 0x3a1a2cccddf0b32 0x3252743cb9303d2 0x39822a5c5d90a96)) (q (w 0x94c71a800b001e 0xd1457386e1071a 0x193430e4253853a 0x22840b7899a871b) (w 0x3256177821c8c3b 0x2fe21c6c38d17a9 0x62154cc670552 0x34cc4614df39be6))) (q (q (w 0x2624498887f1142 0x34ce36a89d49313 0xafc1cf838d1add 0xf3c1e582b7058a) (w 0xb1415f8e8e871b 0x382a71ac3cf0796 0xf2c16282bf073e 0xe8c5454e61879e)) (q (w 0x3a2e74588829517 0xaa2629c3eb18a5 0x179c7238c3105e2 0x391a154c0190cf6) (w 0x187c50d4e8f85e2 0x1acc6a74a1b8c42 0x1634385899b1d27 0x6274ac385108e))))) (q (q (q (q (w 0xf2c1cf8e9797aa 0x1b544988e951142 0x44c0194e998c9a 0x357443f84930f56) (w 0x37d442d8cab064e 0x645ea82c905d2 0x1d4c4db895f11da 0x22841c680188067)) (q (w 0x2c3c37486eb0066 0x20ec41b8ae90d12 0x19342f382b71d32 0x27541e786d5139a) (w 0x391c1548df30daa 0xe3636a89ce8067 0x1b5474b40338066 0x25d2249c0330676))) (q (q (w 0x1a047204e978d02 0x3a5a720cd4f098e 0x266c30e858d19aa 0x20c448b8a6b1c82) (w 0x363c1d188a11d2a 0x24c44e6864d079a 0x37cc24986d513aa 0xcec72382a90bce)) (q (w 0xce1c680330682 0x211c3858e931a8d 0x62249c8a9070a 0x7f407e48479c6a) (w 0x8546a389a3110e 0x2c8c6fa826910c6 0xd84164862105f2 0x247c34483b506c6)))) (q (q (q (w 0x232c15b829d02d2 0x1a5460283cb079e 0x1d744548385138a 0x20dc574883b0e66) (w 0x27844ed864d0926 0x3f66f989e91272 0x335417cc68112f9 0x39046a389a302de)) (q (w 0x20c453580fd123e 0x24e46f988a90926 0x27a44f089db0c9a 0xf34695801881fb) (w 0xcec1a08d290746 0xcc4e980fd108e 0x2f2415485e71c8e 0xd845d4881e8067))) (q (q (w 0x2f9a07ec78714d6 0xaa6263843d1636 0xf221dac2311585 0x6921e4c3a3057e) (w 0x15c2249c1e11842 0x2c6c59d4621898e 0x31ca423c4a31982 0x245e02a800918a2)) (q (w 0x147430a8d990d5d 0x132c670881305e6 0x79402a8917155e 0xcb230ac13d03c2) (w 0x92420182631d06 0x7945578c731826 0x301468981e102fe 0x2dc41f44263827a)))))) (q (q (q (q (q (w 0xce52580328807 0x98e60282630c29 0x2ec230ac51f18d5 0xd0c1e749178ed2) (w 0x33444468c148687 0xd041da4ac3898e 0xce6be80329677 0x210a5b8cc3d17e5)) (q (w 0x3a1c5c9888b03fa 0x26ac36a89b29727 0x2ec61c689e09753 0x337c6c786d51a51) (w 0x33524c2c985151a 0x5bc2c18ccb14da 0xcc4c28018951b 0x230c5c888a0930b))) (q (q (w 0x2616525898497e7 0x3572609c2ef1ab9 0x13c472e4c3d85e6 0x204c17981370d5a) (w 0x4dc5564c518996 0x388471188b2955b 0x82e105884a98d7 0x3386619820f1911)) (q (w 0x34ae491820d10dd 0x319c5fc82af1711 0xbc401a8c551862 0x366672380191a8f) (w 0x266c5498afd1a9d 0x233c6d185810f2a 0x21fc4e6864d0702 0x1b544ea894b139e)))) (q (q (q (w 0x6433d85e71c92 0x36644fb8e47130a 0x4a467081e495fb 0x38d60988aae9b47) (w 0x390610f8c311ad9 0x3a0e19680f7194d 0x1a42743c6d51295 0x4c42c0899b098e)) (q (w 0xe0451686d51802 0x4a46934e939c92 0x1b5474ac85b1186 0x34ca74cc20f03f6) (w 0x647438e991d26 0x261457e8d991c8e 0x36662458c6895fb 0x3a4e1ba839b1bad))) (q (q (w 0x342411f8c3f17f1 0xe5c1cd819b00aa 0xbc413c8d5706ee 0x3a4c1398dd69a13) (w 0x3ee07d8d829baf 0xdd41b982ef0435 0x37e60948df89b07 0x173439584951c1d)) (q (w 0x383e29981150ba2 0x562105c20b10e1 0x37e40f04e93820e 0x21c26fcc86b0f4e) (w 0x79444981290402 0x22ca74cc05502fe 0x145c1254e179c2e 0x2aba74dc51f0a4a))))) (q (q (q (q (w 0x27da74ec191176a 0x3a7e00c80971472 0x3a3e13c8e8f06ed 0x3ea750c73f1531) (w 0xefc0a785cd06f2 0x1d443c987df00ca 0x1d8c4fc8a17066e 0x4c459281d510fe)) (q (w 0x50c72e40fb8226 0x1d3425d811f09ae 0x37439580050f8a 0x1da45028a2f002e) (w 0x17345ce87eb095e 0x1df2002c1790b8a 0x12543c987a91216 0x135e0ea8b8b13f2))) (q (q (w 0x188c48586bb0de1 0x206c54c879b1052 0x383c38f87eb0fc6 0xcdc26b8115022e) (w 0xfc00744d782f2 0x1946e880c50c47 0x2e2c50b8483010e 0x37446c746bb83aa)) (q (w 0xcac1b2823f10b6 0x1b541e1832f0dd6 0xd965168e4d1bea 0x1946e886230185) (w 0x26e415b82bd10b6 0x125475080828c47 0x29742e885bf0916 0x5c31183650f32)))) (q (q (q (w 0x26dc4af804700f2 0x28b47268df50daa 0x21c3118364892b 0x28bc4fc8a170f26) (w 0x21fc6fa86bb092a 0x160c2be88a109ae 0x3ec002857b0afe 0x11c383899b02f2)) (q (w 0x1b5c3698e4d145a 0x26e44db895f11da 0x2b3c46740fb8daa 0x4c42bd85a910fe) (w 0x26e42638d930aea 0x20c39f872686cb 0xaec15c837b002e 0x28145178ccb057a))) (q (q (w 0x1da43ef83c3077e 0x15943ec8a6b0f36 0x21c42d401782f2 0x228463782bd0c46) (w 0x5c2bd85c70b06 0x4c46fa8e9b095e 0x3ec37486ed13fa 0x23b44db83651336)) (q (w 0x393472486d51c12 0x17144c28e87145a 0x2bf474f8e8f008e 0x3a5443f40838032) (w 0x24142c182bd119e 0x1b544508acf1336 0x3ee4c28e871c92 0x3ec2928e790495))))))))) (q (q (q (q (q (q (q (q (w 0x73c0c9817f032a 0x3a5a07dc055130a 0x342472343658916 0x12560c486d51372) (w 0x12bc2b484731d2d 0x39946cc83eb0a3a 0x19ec3488975139a 0x2aec53581d70d02)) (q (w 0x1fac3ef81130ed2 0x17445c58a2d1c9a 0x28f4064447382c6 0x216c340840509af) (w 0x1bb463782b7057a 0x92c098851b0dd2 0x11cc28f852513fa 0x3a1c36a88c306ca))) (q (q (w 0x17144c280fb092a 0x154028801915fa 0x38d443540838106 0x31440aa80f881f7) (w 0xbcc2658813187a 0x17144fb81371c9a 0xd9604186d50f56 0x8a4116814306b1)) (q (w 0x1eaa07dc0fb1ada 0x1a444fb44738daa 0x6423980ed01ea 0x222a041c3650106) (w 0xd9670b820703f6 0x11ce49f81fb116d 0x101224ac5a90ae9 0x7ec4614525947a)))) (q (q (q (w 0x171e36a85bf9296 0x8346fc46238eea 0x188e31188d903f6 0x261431184110b8d) (w 0x219a311c0830032 0x3a640bf8207041a 0x1aee2e3800d1b46 0x1eac1038d131141)) (q (w 0x188c35d86d51296 0x188e4c280190106 0x1aee46c81fb0f4d 0x20c4c286230b8d) (w 0xdfc467438d871a 0x1bae1c6891e8c47 0x8fc00846f19d1e 0x27c5a08af304de))) (q (q (w 0x27dc72381371826 0xe344e386f10fd2 0xdec50d409f8dd6 0x2ba41e0868d06fa) (w 0x1fac3f2879b0de3 0x1a0437547278ba2 0x1d3604b8a388e7f 0x44c5358b351615)) (q (w 0x122c6658c5d0fbe 0x18413e89da8efb 0x12bc2b4842f0866 0x218c5358b0b00ca) (w 0x2e2c40587df0226 0x1d9213ec97d0ba2 0x1bc64fc87930de2 0x1f8e298890b1ab5))))) (q (q (q (q (w 0x146c06484190809 0x1943f188870262 0x1bc415b82bd10c6 0x259c47e89f90f26) (w 0x25f424589d3138a 0x45429a47e38a3e 0x1dbc3d487cd0e56 0x20428d84050812)) (q (w 0x1f8c5038a2f0226 0x259c47e827d0a3e 0x11c4c28953138a 0x15fc24589d30dba) (w 0x1df42c188a90afa 0x232c39f897d02f2 0x24e44fb86eb0e9a 0xe344d189e1013e))) (q (q (w 0x218c15e86f084fb 0x9f403c8087145e 0x5e43be857f0afa 0x268c39f897d0916) (w 0x27844e2896711fa 0x24e44c2895313a6 0x27dc3a688cb013e 0x22a213ec38d0dd6)) (q (w 0x317436881690b52 0x122c5918d4f16b2 0x11142bd897d0bce 0x2c342ba81130886) (w 0x232c13e84c71b26 0x271c4fb8e470e9a 0x27c49c86eb13c2 0x4cc559409f871a)))) (q (q (q (w 0x1cfe179876a84fb 0x8fc189815506b1 0x30f4409832d01f2 0x391c09b82f30996) (w 0x1bac04f87e913ee 0x247a04fc38d130a 0x2e7c5c48c671a12 0x25f20aac2f1138e)) (q (w 0x179c33c876b8efa 0x160c4fb8e4702aa 0x66c46588a91346 0xe344f081930312) (w 0x55604f805b02c6 0x22a448f8a8d05f1 0x1daa17cc93902fe 0xbe446586eb0d02))) (q (q (w 0x5544fb89a313b6 0xe344f0809f02c6 0x1dae33d891e85f3 0x31a217cc38d05f2) (w 0xfac2b4877d9046 0x44c28b851b095e 0x1bc43938a070a3e 0x24e44e2896711fa)) (q (w 0x1bc64d184330916 0x24e450387e31715 0x1c9e4be848b1196 0xfa4393811309ad) (w 0x34a41d582a70cd6 0x1bc415b82b5047e 0x25f42198c2310c6 0x31e464986eb0d02)))))) (q (q (q (q (q (w 0x274c4e385e713b6 0x16c02a805102c6 0x26144a9815513ee 0x232c2bf857d13c2) (w 0x27c2c188a902fe 0xbe42c089e91c8e 0xe343b5838d1346 0x4c452e814c85f3)) (q (w 0xd8458b878b0d02 0x334416e857b0b4a 0x391c2638b1d1586 0xdfc4e385e7123e) (w 0x26144a989391152 0xbe40ca818b0ed6 0x58c1c6815513ee 0x19ec2f34155813e))) (q (q (w 0x1bac72386b105f3 0x5543f480f501e6 0x1fa204fc38d013e 0x218c4658d131b72) (w 0x81c10781fb1152 0x26141c68953013e 0xf7c2738d0c813f 0xfc063415589aa)) (q (w 0x135e13c8018871b 0x27a273c6d51335 0x55458545a59afa 0x19ae1c08c0082ab) (w 0x245c3f546eb8b02 0x360a378c5cd000a 0x3dc3f647279066 0x252c33589d48ed7)))) (q (q (q (w 0x295a335ce490daa 0x19d459847cd81f6 0x13ec0ca8e9c8fc7 0x3cc07a86b08fdb) (w 0x83c106883e9017 0x224c102884a9037 0x7ec4a447558eaa 0xe046f848239182)) (q (w 0x4dc6c948298f12 0xefc50f83609067 0x3562482c7990f16 0x9e41bb49179862) (w 0x14dc5058c149373 0x1afc5f749fd8a7e 0xbcc26586b0940f 0x1496292851a942f))) (q (q (w 0x15c250dc53f0179 0x1645574a1f887e 0x2c2c0f385770992 0xd62559c13d0fda) (w 0x8746b6832d0252 0x2b0e11682290432 0x15da57ec1371629 0x181a58ac43f0336)) (q (w 0x9b6136821f1c96 0x2a92303ca1f16f5 0x287e67a82f10326 0x2c6a552c64b1069) (w 0x3534596443b8876 0x2c962478b4e9647 0x20fa598c6750941 0x4ec62c4b358406))))) (q (q (q (q (w 0x2e260958d2696f7 0x304e0ff82091081 0x219a047c135011d 0xaf43904b35966a) (w 0x30f61fe85148e43 0x4a62cc389160d 0x316449d4cd18412 0x31664488933126a)) (q (w 0x1f0a67ac5410bb1 0x29e2686c18f0326 0x10642894a799636 0x1e7e3cf8b0e9a53) (w 0xfa26a6c3890e41 0x3ac0874d5b937e 0x36660c98b3e9b07 0x335259acc131669))) (q (q (w 0x33544d2477d8efa 0x2692609c9dd12fe 0x11742234d919b22 0x22441e28934888f) (w 0x24ac49988491276 0xd8c3c38af4878b 0x368e737899c95eb 0x2a4c5608c130aca)) (q (w 0x37d63ba80189ba3 0x17cc3e0824d0ed9 0x12ec65e8387050e 0x17ce1df870d09ba) (w 0x9e01380230a35 0x2554683c64d1a0d 0x224c4a1894d127e 0x341c4634df9929e)))) (q (q (q (w 0x22ec45b88c51116 0x385e07185f29c1f 0x38d60fb81ed1081 0x220443a8d0710f1) (w 0x341e70781e91d16 0x25d2726c1790ac9 0x3932732c97d0daa 0x1012737ca050fa6)) (q (w 0x4f451c851b004e 0x3a5669380189d1f 0x1f9c43d8d8b1179 0x11ce239896e8fcf) (w 0x362e4d681fb1299 0x1df274bc1fb1285 0x3494390477d82f2 0x26bc4d688550702))) (q (q (w 0x83c4a14721928a 0x36c10a4e9990a6 0x93415c8e9d85f6 0x32f41df8a0506c2) (w 0x20ec3cd87690e66 0x24fc0bc83811c5e 0x22dc4b8897912da 0x30445398b069d3f)) (q (w 0x26b46c088bd0702 0x3a864a289af132a 0x44c751c7d71209 0x3a5e74b88ba9d4b) (w 0x37d26c5cd8b1189 0x29646904df582fe 0x2a4c6e44ea794ea 0x32dc3c9879514d6))))))) (q (q (q (q (q (q (w 0x23fc19b8daf15ea 0x14f41c0897d10ea 0x25b449f853f0a82 0x25bc4bb897f12e6) (w 0x24400c4af58af6 0x21d40ff88969b93 0x24fc2a0853d11fe 0x22ca754c96f12e6)) (q (w 0x3aae449887103d2 0x383c756c1f310cd 0xe142204d079a0e 0x250a220c43302de) (w 0x151c4444b6596ca 0x8f419a833313d2 0xf0c609835d0c82 0xdec3cd8a6b0ff6))) (q (q (w 0x2aa43f587df06fa 0x24044ee851f0b9a 0x253c24585d2847b 0x19543d641d183a2) (w 0x93447a89bd09ba 0x32dc5838a150e1e 0x20ba19ac381070e 0xcd44a78b070c9a)) (q (w 0x3354219856303a2 0x1fec53587eb0f36 0x17343f08a930fbe 0x250c1c08da283a3) (w 0xd766458838866b 0x13764cf83350916 0x19064bf84731d3d 0x74460886eb1165)))) (q (q (q (w 0x17343ef8a6b0866 0xd8c06e85f28dd7 0x5e45028e4d0702 0x1bac46288f1129a) (w 0x1da43998a6b1526 0x1fac3ef87e10f36 0xd7458345f38b9a 0xe040fd88c70916)) (q (w 0x22cc245810486bb 0x362c219835d129e 0x4162e284dd0be6 0x1b8c6ba834f12f9) (w 0xadc2e98689059e 0xde41e583cd04b6 0x2ba45498e2f0e12 0x38042e687e50fc2))) (q (q (w 0xb3e4bb897912fe 0xb3a1aec79f1b45 0x332167c51f0af6 0x296c6ba803f05a6) (w 0x7d4427887514be 0x16f445b82cf03f2 0x17142dc846b08c6 0x37fc46342cf89de)) (q (w 0x5f446a45d3933e 0x21240f08ba5179a 0x248c695820f0256 0x1e4c35980fc8be7) (w 0x3f61c28cb70c6e 0x16e2344ca8716fd 0x2152371c3dd07be 0x1bae40d887b0412))))) (q (q (q (q (w 0x1a223cfc7d319a9 0x1a263c987950f0e 0x26b45b78ea519a9 0x1b544d5481b82f2) (w 0x285633b8e7c905f 0x2d82554c6771a65 0xe047174ba589ea 0x2b6c2014c8b927e)) (q (w 0x3a3c73584048807 0x34ae09e851b0b82 0x784013817f1585 0x362e09e8d2b03ca) (w 0x76e1b081db0e19 0xe046d1ce8712a5 0x29ac399883103b6 0x38240bc8e4d0fb2))) (q (q (w 0x12bc2658d8b1bff 0x292c2f3888d182a 0x98a6c5c35b0af6 0x91c1944e2f86b6) (w 0xb7400c832f0226 0xd840f68b7d1722 0x2e461c08d791136 0x7cc735c337196d)) (q (w 0xfec28d813110f2 0x38bc45d8b9111fe 0x1da439986d51336 0xcd44d1883b0f36) (w 0x15ec6c589991286 0x98c7324b919afa 0x19061ad86950c82 0x144c55d83eb18d1)))) (q (q (q (w 0x1cd458384af1062 0x2a5c2024d8b8916 0x4f428d8e2f152f 0x19342458bf69d3f) (w 0x3abe46288c71196 0x7ec60087e11c05 0x3a840828eaf1052 0x13ec1c086411d3e)) (q (w 0x19062bd86e30d2a 0x252c7178bf70209 0x253424586d50c9a 0x24fc4a2894f12a6) (w 0x1a542bd84fb0c82 0x2ba437480b48c83 0x268c4ce84dd106e 0x26544b6899f066a))) (q (q (w 0x35f42bd8b910c82 0x292c73240b5930a 0x20de33b8e648c83 0x2d25c8c7e11995) (w 0x91c00c40b59792 0xd8c70b836097ef 0x1fac3f087331ba2 0x380e6658a4d1996)) (q (w 0x173c70bc4890f7d 0x1e645358a5d0ac6 0x9343d64e2f8f26 0x38bc65b8cbd070e) (w 0x195421981d109c2 0x1386387870d0ca6 0x173c26c84851c2d 0x20e45358a5d0ac6)))))) (q (q (q (q (q (w 0x10cc0e884e11062 0x1ccc06d836089b3 0x1f643b08a0509b2 0x174c0bc882903f6) (w 0x1a5447a89bd118e 0x7ec3448e0289b3 0x275c4a688c502f2 0x23fa270c69511e2)) (q (w 0x4f4695851b0a32 0x292c329c35b011e 0x393232ac0b5017a 0x2cb425786b31a5e) (w 0x15ec2e08e0f182e 0xb7468e49bd817a 0x1ccc53583611c9a 0x22dc41d883102f2))) (q (q (w 0x20c40ed4d1d9916 0x34ae3ec8a6b0e66 0x34be46385d302f2 0x172628b85c90bd9) (w 0x3932697c7351a5d 0x34bc46281791a56 0x23fc68e85c9095e 0x35f42bd85e7137a)) (q (w 0x195405a80bd1496 0x2f42118de8937b 0x26f65e489bc9a3b 0x34ae3268e1d19a9) (w 0x2532055c0ab00c1 0x1bec3598d2b1792 0x224c0bc88ff1a3a 0xe1449f894f1166)))) (q (q (q (w 0x2f432a89bd0702 0x26f605a8d7d0af6 0x2a5e09e8a970a35 0x2a5a68ec2bd10b5) (w 0x26f4695c6e31496 0x5740df80c89a5f 0x524427848310ea 0xcbc15b80790226)) (q (w 0x28142e68db50b9e 0x1f8465b8cbd1462 0x5e441486890ec2 0x24fc45b84730702) (w 0x28c62bd896f12f2 0x31a431e86030b7d 0x2ca455d87fb1996 0x2c1c326848b1062))) (q (q (w 0x3a84270843309b2 0x34d226cc6e109f6 0x2ca663584e18696 0x16f45188bc909b1) (w 0x2d452589bd1a5e 0x2cb226cc57b1afa 0x29cc66a4b2d817a 0xb745944a73960e)) (q (w 0x1ccc52e83611996 0x1acc386883b1072 0x25140bc8b2d0af6 0x2d426c894f1166) (w 0x34bc51886e31496 0x13666be89bd0b7a 0x1f7c2708e211995 0x12bc6718e4d14d6))))) (q (q (q (q (w 0x1b8c5f3835b0af6 0x2cb44a28d7d129e 0x28c426c83811166 0x26f42de86e31a5e) (w 0x136605a8d7d1496 0x34aa4decba51961 0x11ac54146558caa 0x18243544a3188c6)) (q (w 0x32ec46346098df6 0x17741a28d4a9507 0x26f426c4b2991fe 0x136405e8b29016a) (w 0x38747264cbb816a 0x1eba695c8b71c02 0x23146c58d2f86f2 0x76a69ac8c7117a))) (q (q (w 0x29ac39988311a5e 0x34d40bc8e4d0fb2 0x12bc3518bc91a56 0x76e59686b317ce) (w 0x2cbe1aa8b2f1971 0x292c65d86e303b5 0x13646be857b0caa 0x182428941db816a)) (q (w 0x182627484f509b3 0x26642e08a071961 0x2d40ed8a4b1afa 0x1e4c30084548cab) (w 0x1acc53383bc88ab 0x214c37d832f057a 0x177466084231a96 0x15ec32a85ad11fe)))) (q (q (q (w 0x35f44cf8999016a 0x19560ed89430702 0x1f845498bc90669 0x9c5f44a678b9e) (w 0x4ac28d840517d3 0x299c74b8e9916ca 0x13a42dc846308d6 0x1b8c525857b17ce)) (q (w 0x25b432a89950916 0x118e6be81db133e 0x76c4cc8b291379 0x318a32ac0b508c6) (w 0x38941e68a8b052a 0x2f9c3518b2f1c6e 0x2cb436081db0b7a 0x16e422e84691afa))) (q (q (w 0x118c3718a4b174a 0x39ba05ac655016a 0x4f444488cd03e6 0x30420edc1130262) (w 0x6222ec1fb0cb6 0x146c20284639956 0x1ccc1b082dd03b6 0x2f9c257881f0fb2)) (q (w 0x17044558d91159a 0x292c4aa89a50af6 0x1b544f441db816a 0x272c329465593aa) (w 0x2b22329c0b51496 0x330443282bd03ee 0x16b432988cd0bba 0x26944bf89cb03b6)))))))) (q (q (q (q (q (q (q (w 0x27546be89e312aa 0x23320edc0b51496 0x122c2578a970cba 0x76c37189b517ce) (w 0x25544bf89a50af6 0x292c6be80b513c6 0x2f9c2748cb083b7 0x4ec75346538b82)) (q (w 0x106428984cb147a 0x196e4e588ff0bba 0x5e403e80af1c99 0x44c257865b119a) (w 0x106451e88650a26 0x16b447f85dd1982 0x25fc4e5857b0ca6 0x2be52580b5134a))) (q (q (w 0xd5c4908cdf1cc5 0x1b540fa89e91112 0x393453587df1996 0x2f9c2578a97119a) (w 0x2bc2de86e3136a 0x26942bd8a4b13aa 0x2d44bf8d7d13c6 0x296c48140af83b6)) (q (w 0x2bd205aca5f14a6 0x14fc2e288371d52 0x132c24941db815e 0xd6c2f389fd182a) (w 0x5bc07e43578a7e 0x220c452833703fe 0xd5a07ec94f13c2 0x39ac44043579792)))) (q (q (q (w 0x3ab2249cd0713b6 0x2f24249465383da 0xd5c6c48a730d12 0x35f407e8da30702) (w 0x76c73e853f0a82 0x2bc29f84ef0af6 0x399c4e340fd9496 0x292c07e8d3903b7)) (q (w 0x14fc4c280af0a7e 0x41475040fd815e 0x20a40fd8bbc820b 0xd5e4a989b31196) (w 0x21d4645820d176d 0x26ba249c96f127e 0x13744ca465b984e 0x29cc04888f289bb))) (q (q (w 0x19764d78721135a 0x2b0c344c09d0031 0x1a8e0f081e502fe 0x39f435185e71bfd) (w 0x30542578a0b0996 0x20a45de46a38bce 0x216a390c8b708e6 0x7946898caf041e)) (q (w 0x3a1c1ad866b0daa 0xcbc1de4829905e 0x1e6c33d8c0513da 0x1fac0f28d13195e) (w 0x26cc24583810b96 0x19bc41489e112a6 0x157428f857b0256 0xd6c33543bd89de))))) (q (q (q (q (w 0xef41ab882f0b8e 0x285428f857b1cca 0x1b8c2de857b0d46 0x292c07e80af09de) (w 0xef66be849286af 0x25141c0865d0031 0x346c19785568927 0x1fac440879b027a)) (q (w 0x2efc2e681d10d66 0x39ea0e8c3810dc2 0x640e886eb142e 0x151c28f86950af6) (w 0x1e473c41d18bce 0x25344a784331702 0xef46be849303a2 0x3f41ab85471496))) (q (q (w 0x7462bd80af0a3e 0xef40e88d7d09b9 0x151c07e851f0af6 0x24fa0e8c0af06ae) (w 0xd5e4b7896d0e42 0x4121decc831189 0x13ec0e883571afa 0x3f428f86950af6)) (q (w 0x32e2082cbc9015e 0x2a2c6c281d1858a 0x16f44c28a6f0032 0x124e4c2810486af) (w 0xb3a26ec3451ce9 0x37c41bc8ca31b0e 0x17343f587e10e66 0x15ec43a88b703ea)))) (q (q (q (w 0xadc58742cf8a3e 0xf1c5728ca31ade 0x122c2e587e515d2 0xd41e48bdf1cc2) (w 0x35f400c83450af6 0x16f428f84dd059e 0xd5c27785b907ca 0x2a4c1ae42cf8a8e)) (q (w 0x172c3f287e115d2 0x15ec6be899f0916 0x124c167896d133a 0x2bc07e851f06ae) (w 0x122c4cf40fd820a 0x2f2407e410592da 0xb3e2e989d681fb 0x304a1abc4331705))) (q (q (w 0xefc3c98a6b1552 0x15ec566833703fe 0x25521aecd911156 0x27a4444835d130a) (w 0x2bc29f85411a72 0x30421aec0fd1396 0x98a1e3c1fb1736 0xf1c466835b0ce2)) (q (w 0x25544bf89dd0866 0x2aa432a89a5136a 0x2bc28f857b13d2 0x1a4a131c35d01fa) (w 0x179c15b86a90de6 0x12bc3428671047a 0x25fc4ee84330ac6 0x17343ef8a6b134a)))))) (q (q (q (q (q (w 0x147c2a38889041a 0x1e451c423d8af6 0x233411e89e31702 0x304c219816302f2) (w 0x29ac4d2897f13ba 0x222410685cd0fbe 0x2f242bd851f0a8e 0x1134234895504c6)) (q (w 0x27d44da84ef0b72 0x3f41ae80af1396 0x58c609423d930a 0x1e43ef81e314d6) (w 0x278c2458b810b96 0x2774219857b1afa 0x2e6a0f1c97f134a 0x78c4668c1103ea))) (q (q (w 0x26944ee84330af6 0x151c444851f12fe 0x78c33d892083c7 0x3f41ae89b5047a) (w 0x4f428b40af815e 0xdfc36a88a881fb 0xd6c48281e3959e 0x177409e8a3c847b)) (q (w 0xd6c2d98a8114fa 0x39bc45b4263815e 0x44c11e435d92da 0x3a044e6423d8fae) (w 0x335411e8b6e87cb 0x35e46d183e51cfa 0x8f65258e651c12 0x8f611e863f1725)))) (q (q (q (w 0x8f42ee81311479 0x2a0453e857b04c6 0x8f6057835b0b66 0x146a131c3fd1455) (w 0x3a3c09e81a51bde 0x146c03c8c4888d3 0xf9409e8e790866 0x253a249ce7d0af6)) (q (w 0x13764a68893151a 0x25bc4b68dd9112d 0x12bc2498e648b73 0x5a07eca4b01fa) (w 0x11c25780050dda 0x204c09888df0a2e 0x233c7328875195a 0x22dc239897906fe))) (q (q (w 0x237449f897d112e 0x13ec4b7897112ae 0xdfc40d40058d2a 0x5e4a2889d117a) (w 0x228c4ed86231101 0x5343ef8a6b19aa 0xdfc37683be88e7 0x1f7c66588a513c2)) (q (w 0x2e743ec8a6b0f36 0x4c428b84af0aca 0x362400b84dd08e6 0x22740f688bc802f) (w 0x121b2c365128a 0x2412002c365002e 0x11ce52e80178226 0x35e42458ccb18ba))))) (q (q (q (q (w 0x265445d899f06fe 0x144b689431136 0x8f42bd8d7d06ca 0x397c5b7400581fa) (w 0x25bc4d688bd191e 0x323a249c57b1352 0x15ec4b9835d1cbe 0xef672683bc86bb)) (q (w 0x332c0988c751ab5 0xef453587df029a 0x100c257849306ba 0x15ec05785b70b6a) (w 0x26ac4f789ce829b 0x1ee41f589f10daa 0x335408987d50a36 0xf940bc843316de))) (q (q (w 0x15ec0a68e651c12 0xfec5f1887a829b 0x251445e8c8f03e6 0xfec5f1435d9352) (w 0xd744118c6b191e 0x368c0fd8ba886bb 0x5341ae83bd9c12 0x1407e823d015e)) (q (w 0x292c4cd40059afa 0x1407ec9a30daa 0x21a40988904800b 0xdfc66a88cf0fae) (w 0x222c45988cb118a 0x4940ad414d9b12 0x2f24002423d820e 0x78e1ad81e2800b)))) (q (q (q (w 0x32821aec3dd0e89 0x352455b43fb827e 0x1f64399836105ba 0x1032201c01919aa) (w 0x1bec05e8a7d0846 0x4f430644938d7a 0x23c23486bd0df6 0x28c4055822a811f)) (q (w 0xd2c2358cad0cfe 0xc441d6829d1482 0x132c27485bb175a 0x1bec550844709b2) (w 0xd7404781a10d7a 0xd6c05780050926 0x23c6be8b2c811f 0x14249835d0d7a))) (q (q (w 0xc7c355408f815e 0x323c3148afb0bce 0x1bec05e8aa1011e 0x1605780050d7a) (w 0x23e375820b1289 0x2614002cbc90009 0x2ac35e8b608157 0x29f2002c0af000a)) (q (w 0x383449f40ab8a7a 0x6433f89aa8417 0x2aa223c9b30daa 0x1422384699502) (w 0x2412235c35b015e 0xdfc26cc5cd14ba 0x24fc6d788970416 0xf946428b3889bb))))))) (q (q (q (q (q (w 0x172c3ef8a6b0cfe 0x4c428f8d271596 0x1fc47886f08b6b 0x1da45358d7b19aa) (w 0x5343f587df07aa 0xd946c485cd173a 0xd6c34a84fb0b6a 0x53628f813109ba)) (q (w 0x6226eca27129d 0x35f42bd846b029a 0x11a4277835d0aba 0x2f24002835b015e) (w 0xcac1228082829b 0xefc197813116ae 0x17343f580190f36 0x226c4cf820706fe))) (q (q (w 0x5344d18943132a 0x15ec234835d0aba 0x13bc28f80af06b6 0x111a041cd7d000a) (w 0x53605780830b66 0x10cc01783c71c11 0x19fc1f28da3013e 0x10a420d86410032)) (q (w 0x13bc28f857b0aba 0x208c61088f6878f 0x142c2198a210c32 0x76c2578a0b0996) (w 0x17dc4b98adb1376 0x15ec1e38a0f0bea 0x16cc6be80050a3e 0x53405780830b6e)))) (q (q (q (w 0x38240178018878f 0x1f7c2578a6b1c9a 0x122c09f85cb162e 0x19dc5d88e65013e) (w 0x15741f084290836 0xbe277851f0af6 0xbc507867703b5 0x35f4002814d078e)) (q (w 0x2bc04185b70b66 0x100a017c98501fa 0x25bc4d6889d02de 0x122c6ce40838a7e) (w 0x3f62e685cb0416 0x207c2b1817b0b71 0x19fc2f386a9095e 0x3f43ef8a6b0032))) (q (q (w 0x20c2a3851f1afa 0x1af42778bad06f2 0x2bc002802f0a7e 0x396c68d40838af6) (w 0x19fc1a280fd8bce 0x20c00c86bd1afa 0x3f2041c02f015e 0xcbc6be80190cfe)) (q (w 0x17343f5879b0aae 0xde428f857b1286 0x2bc35e84ef175a 0x151c43c889b0402) (w 0xbc29f8083132a 0x396c19540fd800a 0x35fc31582590bce 0xe841d28e2506aa))))) (q (q (q (q (w 0x2eb404180fd1afa 0x1af4002853f09de 0x1f62041c0af005e 0xe9c2b189491b3e) (w 0x12bc197843306f2 0x2b9c4dd887d1536 0x26a44cc897315b6 0x2bc2bd8083191e)) (q (w 0xbc2a185470a7e 0x29fa002cbc9000a 0xd5a017cb9f05e2 0x12bc3fd8c150bc2) (w 0xe2462c87351062 0x24ec4488923126a 0x1282041c9271266 0x2be2e085bd0cfe))) (q (q (w 0x194c43481ff1115 0x351c01740fd9d56 0x35f404180af0bce 0x2f9a017c57b000a) (w 0x223429b85130c22 0x16f42e0802f09d2 0x7b44aa402f9792 0x19fc27340839156)) (q (w 0x268c2de85c10942 0x1704598402f805e 0xcc01740af8b7a 0x5362478d4c805f) (w 0x5ee09e8a1f155d 0x14fc05e8609140d 0x14fc2e080af1962 0x209a017c5bd005e)))) (q (q (w 0x93a057c2ed04de 0x1ec070420b9252 0x11dc2b18cd50092 0x173c3ef8abb14d6) (w 0xdca024c433091a 0x75a03dc375015e 0x4fc5a040af8f3e 0x61410d40e18492)) (w 0x9266ab83d900b6 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,8966113035201688485947),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,657604719695413264),(11,129357461045743319318216727),(12,174),(15,109962371203209),(16,64986588856281901023961222),(19,118761685377159),(20,8412557571908487667847),(23,76171292748756839694975132),(25,16913465537),(26,1859759),(28,381160117260342301880228378392609048100870),(30,7969898747490334834823),(33,114910240563337),(36,1193221912967721508610925180425908607009390609),(47,136904298659993),(61,73450656103665879947215002),(65,9298023790048297885727),(71,1008911879848984609),(79,1117024664419352673),(85,9335079445721964552407),(86,9187568539678377894089),(87,264946977058585738679398121486),(90,9298028294199628144764),(94,16711983320),(95,71334740848004539675189385),(96,9298167906338033598497),(111,6368958896100940945220405467365416),(112,1094501717473976455),(114,127242468005662085500534803),(115,66498742214450520209424524),(116,990895282651816076),(125,9150553440042737549446),(126,864778000343957537),(130,8855419053355559501905),(132,64383048328715367900954771),(166,309519165923766788373600247825),(170,599232500292500697545736077446),(171,1121529911972421813),(176,1013428676367556761),(178,123615100178952994481725446),(179,309519165923789313519502458912),(182,1139547611231699131),(189,8966085996557735444614),(206,837756402579759239),(208,981886983952629915),(209,12885540928),(220,1013416029702004872),(221,121508115734677),(224,1089990971021205705),(232,136902151102633),(237,16644882661),(241,9150620974240502358075),(261,73449180359629785277874310),(264,161630893957126),(265,76473745663674071132086487),(266,34458075442046894512341010),(267,29922832695026112912244742),(268,91819019944070),(269,94018043199622),(270,98416089710726),(271,124804368777350),(275,14905419600110310195234),(276,92918531571846),(277,95117554827398),(278,99515601338502),(285,194621209362531),(286,7969961800084342595720),(292,1094478076094685318),(293,117660630597718),(297,9298280515572386455729),(299,900811744359817350),(305,8412683683695116361863),(306,128103306305670),(309,1139539913106481325),(310,8634098661822271930502),(315,76473745663680668939780273),(318,932341340804694163),(320,1053937981860438154),(321,1053944578930204810),(326,2974049),(327,212523165492200682788326650029407069528578917757329434),(340,4929207435027467398317500863725768),(359,7018308004812538888719964559761467),(360,8892262983769162653838),(362,16174817449),(363,9335169527061702738093),(364,9003105606939157643476),(365,34156139369260888915304480),(369,1378164161628233746),(378,1099011912359174291),(379,1089973376486105234),(380,15436898479),(384,4612122915974116999197),(386,34155991763780352463994912),(388,128150416794022560659816468),(395,12685058214),(410,7707909931336695836263705259753531),(417,12953452697),(424,1121529912375025817),(427,109412398870107956041179215),(430,1008927827197239452),(434,1008911880251736097),(439,6936818042713054355603),(451,114859759342597481028821024),(454,62870636635067122243977356),(464,9335151511563211907253),(468,34458075581661781965504552),(472,1135012671898730652),(473,136902151127206),(474,1089973376754507945),(478,9150621011632421322785),(482,41875550224951558102990071812973871160),(484,869295894897729693),(492,133603280773274),(493,14794739153262386675778),(498,136355147202666),(504,39881505382418138803281651981928185886),(505,16617114724944771795730637837180223498),(507,12027736550504451858438),(509,118761685852295),(512,1094495670428213395),(515,1035947225669755014),(518,1139547610225058000),(519,1974499),(520,10671571091),(523,125732122559049518329413640),(528,1135044011537080521),(534,65289669010057027776749704),(538,57491443542417847953778846112267059206),(539,8412701700842472407194),(540,12175328513094859710474),(541,68917073739274662092333259),(542,1058469622188753101),(544,309517351981630540618521722909),(548,73148720008353628869181578),(549,599233709255209296722970951818),(554,11843282629912624226318),(558,240188176272882659873069162527),(559,130306826453197),(561,14429864071),(567,1026921882191233192),(569,106690101927969022292475927),(575,8154447287659701821638),(585,9335174031210012451032),(586,1139531116342124698),(589,1026944424327389391),(591,8117490716677812420753),(594,1085492869623087313),(601,626472622208523650349258932396),(605,12470512451469814947858),(609,869297544769175725),(614,2974031),(617,136353804320784),(619,12550758539),(620,3042601628723912698225827109928986),(622,8855301932278463569979),(624,136903627522201),(625,94018647244934),(630,1139531665762648237),(633,1013427026764472460),(636,76473524203656097062863002),(638,29319845736439718850330655),(639,29319661219454985995280398),(652,123709555286215),(658,69521204589669852747317382),(661,963872585375948886),(677,1085492869623152793),(678,1121521666105114777),(682,136904701452441),(683,11806353092076122865689),(684,5132066197314019215469570044534936),(693,9187505493132019638479),(695,66800641758581733673123996),(715,2515266406971510306941989988876316),(716,1026944424796692625),(720,1139536064883155144),(722,136354877980769),(735,8486367051903113371681),(740,75264598406562766439203017),(753,118211795427475),(755,15705358563),(756,1090000867967975594),(757,136355885244595),(758,1121514518809747640),(759,297137347494716228791800496162),(760,623997044361407791257462661287),(761,532372252194959974485887238177),(771,8634067138824709456011),(778,118207567044691),(779,3579078221848289452046),(782,8486484144393913065499),(784,1094495670428688586),(786,13282196222757367775272),(787,1121530463808970936),(790,9187564045973885362352),(793,1080992019110232232),(794,9298140884736309698590),(795,37783211921949166198521888),(799,123709555286161),(801,13355924648408021327914),(802,9335174029561080512725),(803,124806113878154),(804,8412584595155989176465),(808,626472924366164552817562976456),(810,138555109982332),(811,307042076882487431396084695084),(812,74957828291418468139728920),(813,8855491120847081283680),(815,846779544618852499),(817,130307229155533),(818,1139528365952344150),(820,8412701696994047139994),(822,1080994218401956012),(836,10671480967),(839,7895593808851984695313),(840,968389380350853254),(843,136905506881717),(844,1094503914685292717),(848,1135041812513890484),(858,9298249016208954138736),(860,13724918087124272185396),(861,58034269170230913495998497),(865,76473524289237686672859340),(866,1139544311555596466),(869,9335169527061367193780),(870,1117027414004367540),(871,76171514087164425658630323),(872,1135043461982617780),(879,1837534626316075094),(885,1008889889078911009),(887,1020099166546597742856454406176),(892,794833976715789493584905240608),(898,136904298733721),(910,626471413208890032881357258924),(911,14351864145614343323654),(913,14499438098204019736582),(914,14647012050793696149510),(915,846779546028163206),(916,14942159955973048975366),(917,15089733908562725388294),(918,15089887040847405711394),(919,11843372707404541722672),(920,3514655),(921,3547451),(922,309519165923766794971811274812),(923,3318025),(925,3318029),(926,3350797),(927,133605831172243),(928,3481873),(929,3514641),(931,8966153550553152667782),(932,3186967),(933,14462634676551925514246),(934,968370137823658123),(936,3449113),(937,3547417),(938,864776900026572833),(940,3416349),(941,3514653),(942,3547421),(943,3023135),(947,127008023134343),(948,3547423),(949,14161477779),(950,14794739135668052885538),(951,14499591248083033849922),(952,1819520227806593110),(953,3187015),(954,96217939001483),(956,1121523315238314134),(957,123616834470152191827386402),(958,264946977058590268120166260767),(959,4612172457219889520669),(960,3219763),(961,827009236169938983353821290570),(963,3383611),(964,3416379),(966,3121467),(967,3350845),(968,80273610948675),(973,3547457),(974,3285347),(976,3285357),(977,34458075464564892649193490),(978,14942313105852063088706),(979,711649014735487006),(980,15052993570294320398402),(981,1035908187906162790),(982,2434178864865468816020628893401122),(983,16711688380),(984,1089951383434608754),(986,34156139261164601313984526),(988,3481935),(989,3514703),(991,282280555275775397087943393298),(993,1080944184179867760),(995,2892119),(996,3449175),(998,9150449831962003685462),(1000,297140974714950986839901093940),(1001,2842911),(1003,3514715),(1005,7674768884196946591880),(1006,702641815480746012),(1009,1085493965980090502),(1011,1008893188151312417),(1012,1116972981198831736),(1014,986406526565703814),(1015,1053922586415644778),(1017,10671562894),(1018,3383655),(1020,827009236169709322316370542671),(1021,3383659),(1022,3416427),(1023,1094503916765667467),(1026,8855419025868775497821),(1027,136355885326525),(1028,34156102417216046910119953),(1029,133605830647955),(1031,16644980950),(1032,94018915745931),(1033,133605160050835),(1034,122408351372412926619615298),(1036,76473745650164369412497576),(1041,1031429878388105249),(1042,11585118278274758623261),(1043,1026919683100868776),(1045,11806208973589243494429),(1046,116009685147786),(1047,126458870571104),(1049,8966144560948835467411),(1050,34156139261156903793066016),(1054,8634062630277010899082),(1058,8966104026352293486731),(1059,8412728725739240865937),(1068,810742502202146832),(1077,684627416971264024),(1095,309517654212968340240143351840),(1110,133605831123122),(1111,13892829214),(1128,12349489287),(1130,837749804301860922),(1132,864771402066083904),(1133,24181431311140196295327758),(1135,927821796849270862),(1136,2434136767347830231678982132613144),(1137,963869287847886934),(1139,981864992377716826),(1141,1008886590141939808),(1143,23879015370781403396653070),(1145,10671472667),(1149,123615100291544634567647238),(1151,1026944424931295389),(1153,1135006073687965820),(1154,129360597014754399646646298),(1157,11806208973589042167833),(1160,133605831155925),(1161,981904030141407378),(1162,8412557569159909957800),(1163,9298276039463032807559),(1164,8412728729038447386839),(1172,846779546028187787),(1218,2031809),(1220,5801338663746843266007961497813024),(1224,76169411027718040785748122),(1244,842270998598467723),(1269,1094495120471548102),(1271,12322934001327489499206),(1273,14020088509751939129436),(1274,125359158403281),(1275,16644882646),(1276,3383583),(1277,2629919),(1279,102815008792718),(1280,1292568831210160160),(1281,126458468679770),(1282,10551947470165694996502),(1283,5050921702712394336472547949453512),(1284,1292568830941724704),(1285,119861331779735),(1286,8264979067335235330075),(1287,1026940026482163865),(1288,12986944725439260139551),(1289,8486484160886587252763),(1291,133605831139475),(1292,12550774955),(1293,136904567431383),(1294,1589821252104241226),(1296,29319845736440270149992480),(1297,1117027414004408500),(1298,282280554205720108030715330578),(1300,12349489175),(1302,15436791929),(1303,10551947470165694996494),(1305,599233709292125307270466224332),(1306,1008911880251637793),(1307,1094477525801844870),(1308,118208171557006),(1309,1135043461982617785),(1310,118211527385238),(1311,29319698112943136232964110),(1313,1445688469694529562),(1314,1026944424796725402),(1315,1139547611231568050),(1316,19647258394216945615552526),(1317,231),(1318,3121505),(1319,118208171548814),(1320,118208171557017),(1321,106114214731921),(1322,10671571097),(1323,963850593868234838),(1324,9297875165764312416380),(1326,3514721),(1328,1445708812874547232),(1329,132506252288153),(1330,94018915721354),(1332,128658296430698),(1333,3383643),(1334,2892123),(1336,2580767),(1337,309519165923766794971609792538),(1338,1134987379708313724),(1339,9298028310144627409052),(1340,9335079445721561817292),(1341,1139536065151492249),(1342,1139536065151606984),(1345,8855491084563197567006),(1346,986403780672577675),(1347,1414228693312036890),(1348,990912328639307915),(1350,279806791223248854758038175773),(1351,127005539819670),(1352,3481963),(1353,3416445),(1354,297135834677140163880982691864),(1356,14315123807345938333762),(1357,16980418748),(1358,136353804435486),(1359,102815008759955),(1360,1139547611231617208),(1361,133606032556210),(1362,71633024136651145304473632),(1363,102816283877515),(1365,986391133402873998),(1366,120411020517523),(1367,82473171107974),(1368,788217356300238987),(1369,69521352181640139468169350),(1370,133055269830720),(1371,1139547611231699122),(1372,120410952949907),(1373,3383631),(1374,103366643761299),(1375,29319698112943135964528654),(1376,3416411),(1377,9150449839109366169734),(1378,1139547611231748312),(1379,2744607),(1380,2292167328366708793777896890294289),(1381,1080977169931051089),(1382,1134992872366907451),(1383,8486340029205837258813),(1384,8929061886975671803965),(1385,102815478497427),(1386,19647110820264355939139598),(1387,10551974491763392094230),(1388,76171514204269013838307544),(1390,9335151511563212128460),(1391,1035923583082487942),(1392,16242098279),(1393,8486340030308973068315),(1394,1121502422705234089),(1395,16711983288),(1396,3481969),(1397,5111783787408652626005325860470984),(1398,1135030266030686301),(1399,9298023808193931870364),(1400,8929206035155875692742),(1401,102816753819802),(1403,19647258443769736931311642),(1404,104576695564619044209549341),(1405,128107534688406),(1406,8486488680436113498246),(1407,1053944579265749130),(1408,133057014005847),(1409,76170407025783484955279484),(1410,842266600015085719),(1411,14020088508102268911676),(1412,8486470663288824971407),(1413,8486470663288824971398),(1414,1094495120404332698),(1415,13577366650333239574576),(1416,98416425255046),(1417,7084252354570109820987),(1418,990912328303599755),(1419,8412710711340798935190),(1420,1103507267595632840),(1421,1026944424662982860),(1422,1094498968963571890),(1423,1121521666642092236),(1424,1116998273120706712),(1425,5111783787408652626005326196048072),(1426,309519165923708233881460408337),(1427,1026944424931451080),(1429,136903694680169),(1430,9187577558973267247304),(1431,136903694753961),(1433,12953493680),(1434,702645114417717281),(1435,515043509754858294182025461899),(1437,1089977225179422889),(1438,9298280542513307254996),(1439,87421510361227),(1440,133603213492374),(1441,15101264077),(1442,1117016417008984216),(1443,133603213525146),(1444,869297544030929050),(1445,9187573047126564462797),(1446,15101296841),(1447,309519165923712737481087778833),(1448,1121530462131003561),(1449,34156139369260889183739936),(1450,1094495120471548054),(1451,127005942472854),(1452,1094498968963555482),(1453,1139544861244612796),(1454,136905573990569),(1455,118211594494102),(1456,136905573990593),(1457,9187568541327712297144),(1459,120410617782426),(1460,6973675491067398676618),(1461,10551929440923711389721),(1462,133605831098555),(1463,264946977058585753522872246294),(1464,1035929081311797422),(1465,11806208973588706598929),(1466,1292566082363932698),(1467,1121520016703504534),(1468,139104597278893),(1469,118208171483271),(1470,11806479192865420607517),(1471,1032515441575152628765896966170),(1473,13356005721448725102666),(1474,1026944424662892697),(1475,104576031414278396255133725),(1476,968370137823649937),(1477,29319698112917294823981078),(1478,29319698112917294823981070),(1479,118210050646163),(1480,15348200029416728420384),(1482,968361341193633816),(1483,1040449725517127830),(1484,104576695564622343550132250),(1487,134156727894203),(1488,13577312604388663763017),(1489,120407194738827),(1491,29319698112943136233275424),(1492,136354878718048),(1493,13577312604388730871887),(1494,76473561110659443088392348),(1495,15369437304),(1496,136355549855856),(1497,134706416558269),(1498,87421308977238),(1500,828758549375107210),(1501,34155069322960336895287313),(1504,1089992620221554834),(1505,8412728729038245978269),(1506,13577312602188029632529),(1507,1135043461982617789),(1508,235),(1509,8264843975289668640829),(1510,87421443252359),(1511,118761685926023),(1512,12322934001327489499150),(1513,1089970077414260850),(1514,8486371567602402451558),(1515,73147133340642768407642226),(1516,68915892971992665942253714),(1517,14429708442),(1518,837768498281513018),(1519,136905506963637),(1520,24181431311140196295327761),(1521,118761685827737),(1522,986391134678106271),(1523,8486475169637500305608),(1524,65289927295974515405848711),(1525,1035941177416278200),(1526,96217938993287),(1527,616567892894588977933727752392),(1528,1121520017039089872),(1529,708171221535739103332985470998),(1530,842269349062525062),(1531,1892519),(1532,133603213639846),(1533,1121530463808970968),(1534,1139547611231781084),(1535,846779545692659851),(1536,37783396411922745173442592),(1537,1080992019110232231),(1539,73450287285873046319087750),(1540,75264635291046463315312792),(1541,27808651527870649867649046),(1542,136905506832565),(1543,133055739748507),(1546,9298276039463033012434),(1547,75264118786712700272099528),(1548,1508759207657734176),(1549,29319845686895725909377038),(1550,864790096045736000),(1551,9150598488137800417432),(1552,10671538315),(1553,34155069322960886986653713),(1554,97868280176775),(1556,133603012108435),(1557,10551893412126692425745),(1558,1121521666105204940),(1559,123708816728209),(1560,9298276039463032807609),(1561,7084337941660231131200),(1562,864778549428609088),(1563,123708749971630),(1564,995415378779332754),(1565,747684959385444494),(1566,7969961829224621981831),(1567,833262149740863630),(1568,1135041812513849533),(1569,1135030815786868892),(1570,968389382431170695),(1571,842267149234036889),(1573,16242098350),(1574,19647258430245742634549270),(1575,34156139369251542462447686),(1576,9150679558429120594067),(1577,118761684787223),(1578,134156727500975),(1579,455589439917763151975300726815),(1581,972870438513459345),(1582,29319845686869884500394006),(1583,9187577545778120958102),(1584,1878069771875745852),(1586,75264598406562216347639958),(1587,9298276039463032750258),(1588,12322906976431257542726),(1589,864778000075071521),(1590,12322906976431257542670),(1591,34155991687204313848217632),(1592,12765709898993713274909),(1593,118211594018951),(1595,1026919682631098536),(1596,139104530219189),(1597,7383693401798483610300883088785451),(1598,118208171581587),(1599,1058449279075721355),(1600,12349333651),(1603,73450730012249808406995078),(1604,788217355763310608),(1606,972895731106177177),(1607,1139536064882999453),(1608,968370137823658119),(1609,1139544311555875029),(1610,102816350814342),(1611,8929264583050610270409),(1612,968361340858089606),(1613,1441253589946695712),(1614,1026942225773822109),(1615,623997044361353740367232049351),(1617,136902151209136),(1618,37782916796570231252451357),(1619,1089973375546343570),(1620,1121520016703463627),(1621,118209446797447),(1624,9298172442927037055132),(1625,1139547611231781052),(1626,9335151511563211866284),(1627,11806479192865622130720),(1628,136902151110825),(1630,11806479192865622065184),(1631,6494042137350181625991),(1632,1026944424327389329),(1633,9335115476167445512380),(1634,9187577558973266985127),(1635,990912328102027403),(1636,963872035687309342),(1637,12987016787981905813536),(1638,7969898747490334834833),(1639,1139516821147680944),(1640,44131105699797613446176793),(1641,117658348216350),(1642,12765628834750780792858),(1643,4908912642396202648349303235002568),(1644,9187528014429429596364),(1645,8043694749126906568850),(1646,136904768684225),(1647,12953444521),(1648,58034896418080613427060769),(1649,134704335896755),(1650,1080981022584717456),(1651,9298212923638247186507),(1652,134702523916454),(1653,7932901688646181142558),(1654,8597218685024632193230),(1655,8929233021562488823895),(1656,1139516820946280621),(1657,76473745663672971553325268),(1658,123709823836313),(1659,8929061897423448850567),(1660,6936818041062713122950),(1661,1026944424528707788),(1662,1008925627905581208),(1663,37783211921949165929889821),(1664,18112759891526742782501747786997104674),(1665,117570471193471488694116358),(1666,9187577552375861838017),(1668,626471110534501574781065986187),(1669,8486470661086043488339),(1670,8855279415932480438384),(1671,12349202567),(1672,309519165923789306371401580573),(1673,10671595667),(1674,9187577558970179903655),(1675,133601804148883),(1676,1121521666641600657),(1677,9187577558970179903638),(1678,8486150854381987700785),(1679,7084252339176946802713),(1680,87421711663243),(1681,1099011915244781735),(1682,8265069165717538734161),(1683,96217938968721),(1684,972895731106586825),(1686,12765628834200420999194),(1688,37783211917454912755327005),(1689,138553901154425),(1691,1139540463198101692),(1692,8412728729038313152669),(1693,56826413437433838415724686),(1694,124806650757288),(1695,1026923531391565992),(1696,8412526040113757872262),(1697,869297544769167533),(1698,1135041812513841332),(1699,1135043461848195247),(1700,15705333935),(1701,136903225057464),(1703,1099011914909573335),(1704,1094495120471548039),(1705,1012654900665982928595003260938),(1706,8412557564211637756058),(1707,133603280773290),(1708,133603213639815),(1710,118209849475219),(1711,127005942497455),(1712,7121285486749288890539),(1713,127004197077022),(1714,9298280542513306992820),(1715,136904432885932),(1716,1139513522210095258),(1717,716155913233326104),(1718,101164868780166),(1720,846779546028318867),(1721,106115422855313),(1722,927840490828922958),(1723,101167217819795),(1726,241),(1727,1139547611231748280),(1728,8265123242997524987979),(1729,954879131560116373),(1730,1008905284121591904),(1734,138553901891708),(1735,1035926881885814886),(1737,8966144560948835467414),(1738,1094502817254269129),(1739,1094495120404390089),(1740,102815008694411),(1741,134156727763131),(1744,842269348257308817),(1745,136354878455872),(1746,9298239962829606625341),(1747,963876435008823382),(1748,111234162421339913628229664),(1749,8855419025868774957083),(1750,123315045737123898500644930),(1752,12987485162342346924063),(1753,96217939001489),(1755,20771215915288153484462596383238602758),(1756,87421711687819),(1757,1121530462734844057),(1758,123709555335313),(1759,8412728726288996737169),(1760,1026944424595398801),(1761,1026944420635943057),(1762,963817603619627039),(1763,8966135553199758000274),(1764,10671497359),(1765,7896075762190894997590),(1766,7896075754493575372886),(1767,1026944424595849361),(1768,69291121041790809157195973726378098714),(1769,8412728726838752960665),(1770,309514329630138465305336471574),(1771,9335079424827686338699),(1772,12765583798204147130397),(1773,11584825526706189361181),(1774,8080601748622762098766),(1775,1026944424863801489),(1776,1139547611231649980),(1777,9335016377732847435862),(1778,8080633257327412322444),(1779,9187505493132288057501),(1780,1121521666642018461),(1781,6789217056979600720008),(1782,37782510941182860168790047),(1785,2031830),(1786,10671595659),(1787,7674552679528794251400),(1788,5111761502069282085085689812615227),(1789,1053967118582825098),(1790,63145348290970494991996903881989120026),(1792,8855491110951476633678),(1794,810742502202245148),(1795,16242229462),(1796,136354878177310),(1797,1080962878159519856),(1800,5111711971772919562686222809907348),(1801,9335174027362057240764),(1802,1121529913448792245),(1804,104576031436796394391986205),(1805,12359881541468409315402),(1807,8043618171438351753274),(1808,864774697848676383),(1809,711652310518341665),(1811,136353804419100),(1812,7895891089862395871265),(1813,136355549724784),(1814,8855139800492855271457),(1816,56826155056903920744022156),(1817,133056343572544),(1818,702640711069343775),(1820,626472924476817994559859818664),(1821,1094477524929470599),(1822,8486470663288825249942),(1823,9298276039463033053394),(1824,76171477315259721531342982),(1825,8523418197380820164758),(1826,9298140900131283918875),(1827,16644980966),(1828,136354878406714),(1829,124808999395466),(1830,12765561280206010277919),(1831,8929151952371149709393),(1832,136355684155504),(1833,136355548913776),(1834,131956831314032),(1835,133057014972528),(1836,133056343687246),(1837,76473745663672971553079447),(1838,74961665925842512922214550),(1842,136354878570574),(1844,128658297241706),(1846,8855401009271242760281),(1848,131956832125040),(1849,126458199769116),(1851,10671497351),(1852,14429708430),(1853,118208171491473),(1854,136354878668890),(1855,8966104026349407748235),(1857,1089987120783999126),(1858,53198934853679317580349574),(1860,9297870667660967288857),(1861,8855148809893817745441),(1862,10551803339584254976022),(1863,69521204589668203077296282),(1864,1026944424058912921),(1865,6789108968389319221384),(1866,10671538321),(1869,63475689917244338323857497),(1870,34458075464564892649193495),(1873,104879849167558158858846234),(1874,104876713198547078530416663)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2456446 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x87a127c5410bb9 0x36e443542ed830a 0xe9624589d686ab 0x203466583bb161d) (w 0x122c40087fb14ba 0x61410d8370874f 0x82e494820b146e 0xe92176c18905d9)) (q (w 0xe9623d84790866 0xc921ddc65b1369 0x90e1788d670486 0xf1e0c4818511bd) (w 0x179c72489170415 0x100e002802f1496 0x106e2f38807173d 0x392420d84030031))) (q (q (w 0x2bea201c0051496 0x1aac37f86fb063e 0x29ac41887090d66 0x23fc2e484af0ac6) (w 0x322220dc57b0a7e 0x73c73c85f30092 0x249446981a90af6 0x27bc30183568093)) (q (w 0x332c3ef8abb0ff6 0x285c02488b103f6 0x10cc2bd89230032 0x24ec49a89271266) (w 0x337c5ee4049925a 0xd145ef80190792 0x10cc326841b0092 0x24cc49d89351262)))) (q (q (q (w 0x1262f3892f124e 0x9240de8bf506ed 0x640dec2f11956 0x35f42018049142e) (w 0x292c2f38005005e 0xbc50b81bc8093 0x179c00280491256 0x19ec024890f1496)) (q (w 0x13bc5f3402f8032 0x7dc615404989d2 0x1f415e8ad4837b 0x222c10188428793) (w 0x26cc0fd88ca8807 0x10a629f84928837 0x22f213bc25b04ed 0x26b44d788551012))) (q (q (w 0x38e2223c995113a 0xd400c44699a7a 0x12365258e4888d7 0xfec2714493800a) (w 0x29f405583d91aae 0x285c5cf85fb100e 0x2ae249802f08d6 0x67c6ac8c471641)) (q (w 0x355c02d80fb0502 0x285c5cf880707b2 0x355a07dc675081e 0x1f34140c3d900b6) (w 0x1a0c5cf8cab100e 0xbc427d8a4b0bce 0x2c2a07dc49301f6 0x48c50b826d0c22))))) (q (q (q (q (w 0x240068c510996 0x922055c0ab01f6 0xbc4055839d08c6 0x2ae5e4802f0926) (w 0x2aa07dc39b0d31 0x326c55040ab930a 0x28843ec851f0f36 0x2eb425783790ac6)) (q (w 0x292c2f380490d52 0x15ec448835d040e 0x24cc21989230d7a 0x10a449689271256) (w 0x9b6002802f0156 0x2bec2f3831f156d 0x30b455086fb0c52 0x1af413685b7191e))) (q (q (w 0x14497802f0156 0x90c69e40059792 0x87c14083970736 0x366c265816d01c2) (w 0x282c19342438d7a 0x3ec6b38aa104db 0xbc46cd82430bce 0x396a07dc6bd02da)) (q (w 0x6468d867f05f2 0x3ec00283451afa 0x1601780ab0d7a 0x335a017ce350805) (w 0x2ae0028be70092 0x3ee47f8d39192d 0xcb465581370435 0xcbc16e8af68487)))) (q (q (q (w 0xd761238b57065a 0x12bc5f881c1182d 0x38642b4857b1362 0x25ec219816b170e) (w 0x391c4e88ae11342 0xefc1b98ad08807 0x1dac37d832f1766 0x303c26a8afb01ee)) (q (w 0x120c2eb84e90156 0x146c28b83eb18d2 0xdce4bd89a10a7e 0x332c207c67513bd) (w 0xdcc4d844298b06 0x75408980190852 0x1e6c3b487b90fbe 0x100c3ec87d514d6))) (q (q (w 0x27440d48ae11c8e 0x25ec4d0816b03da 0x100e59380aa86e7 0x1aba214c6751239) (w 0x2b0457c426d84da 0x12865b185d68927 0x2472271c07d03b1 0x33e449b44e78cfe)) (q (w 0x13be1c4870c89d3 0x11e2285c26f054d 0xc6c37f455d98a6 0x16d603281c48637) (w 0x29222dbc5811341 0x3ea2dcc07d057a 0x14c43d440fb8b3e 0x4d40f245bb8a5a)))))) (q (q (q (q (q (w 0x276433d891c8b7b 0x28bc4fd8cb68b83 0x17262ce8bf08b8f 0x172e4e18a7d1645) (w 0x381a2e9c6810031 0x33a437f45e18cfa 0x2cec31945f3867e 0x12846208d4b0726)) (q (w 0x180e5b08cdd068a 0x328c5eb82ab0be5 0xd143b584290c06 0x381c29f8b6109d6) (w 0x174c66e8ced123a 0x180e2738e070a7e 0x2fc45d98c5f0b95 0x146c1f584790906))) (q (q (w 0x25ec21481d90226 0x139c703853f0ba6 0xefc3c98abb13f2 0x23241a5888503e6) (w 0xcbc1bc860312a2 0x1f406388608c13 0x8428d84050832 0x1e415a82450642)) (q (w 0xa7414b82a10c12 0xcfc1a4834b17a6 0x14fc2e9897b1192 0x182600c84e71c0e) (w 0x10dc1ce8b1516d1 0x13541da83251952 0x35143198c0307d2 0x33b4211876b09d6)))) (q (q (q (w 0x1c0c25083191766 0x270c00c86090dfe 0x381c29f85d30852 0x1194661442389ce) (w 0x270c6a58aeb07d2 0x3a342748018886f 0xe24386883b0ed2 0x16742cf89e7114e)) (q (w 0x44c0988af1110a 0x303c1fd8afb083a 0x10dc5f8857b0b96 0x1c0c3598ced09d6) (w 0x174c46484290dfe 0x25442738e070a7e 0x3a3221bc4230c06 0x2df449b879313f2))) (q (q (w 0x167c4f38991114e 0x44c18f8af116b6 0x1bd457d841d181e 0xcbc21185d319da) (w 0xd2c44281f3067e 0x180c4a888c9086e 0x381c29f85cb07be 0x1702211c42909ce)) (q (w 0x16742d988a706e6 0x174c4e1842315b2 0x23242738e070a7e 0xf221b9c60312a2) (w 0x129c51e88610226 0xf0c22a8c6e8847 0x3304430807d057a 0x108c60b8bef09d6))))) (q (q (q (q (w 0x7cc1b98bf10906 0x10dc197834b110a 0x2744703860312a2 0x23242e9897b09ce) (w 0xdce21489df1386 0xb426a8197194d 0x126c747840501ea 0x270c51e8bef09d6)) (q (w 0x4f428b851b0852 0x1774703853f06e6 0xdce2738e070a7e 0x310c68284a3166d) (w 0xdcc5258e468847 0x10a633f8e4686e7 0x75a21bc7311209 0x11560b48b7313f6))) (q (q (w 0x2452173c2e71ab9 0xcac65382b50692 0x2409f82451956 0x31c190802089cf) (w 0x2f4c1388067056a 0x270c273833f0696 0x18cc21580ca818f 0xad2215c0c70e06)) (q (w 0xd2411f83b504f2 0x292c703442b8856 0x1a2a274c4fb09cf 0x1f7c40685cf08ae) (w 0x15fc2e745c18922 0x125c05d45cb890a 0xe64037850a8c07 0x340c0b28937114e)))) (q (q (q (w 0x192c22b8a990f52 0x25944e085cf0d16 0xb041b989b111f2 0x122c340897a82cb) (w 0x180c43081650a17 0x2ba43a08a5d03ae 0x1e6408b814713f2 0x2f4c44287930f2e)) (q (w 0xcfc1a583c315aa 0xdcc4d881fb065e 0x26c428589de828f 0x3404345416586e6) (w 0xcc41998ae90b82 0x2b54524876513f2 0x31ba285c1fb03b2 0x270428581491656))) (q (q (w 0x7ec28f88f912ca 0x10a40a383731362 0x232400c8d7d13be 0x59600c8d7d02ca) (w 0x18cc1f484eb0e01 0x25ec28b851b07f2 0x36408f801b08f2 0x27e455d81d903ae)) (q (w 0xf6c22684910b82 0x1f2c3e78b570e92 0x59444285350262 0x27044e181fb028e) (w 0x147c1b989b112ca 0x277c274898f1192 0x646be84290dc2 0x3666788bd28037))))))) (q (q (q (q (q (q (w 0x2d5c19385f1061e 0x47e1a280190656 0xeca0a3c67f1c0d 0xc641878ca30556) (w 0x1a820b2c9510032 0x18cc37e816501b2 0x645258e070a86 0x3664a883450d0a)) (q (w 0x33c466783b517a5 0x1a0467641658032 0x4dc5eb81651a8a 0x33745b083450032) (w 0xcac11f811e82cb 0x59208fc3450032 0x2d8408f80190cfe 0xc641558ca2823f))) (q (q (w 0x1a1400c811f0be6 0x640a3895116c2 0x47c0e880d8823f 0x6421489510032) (w 0x1ec206cc019081e 0x52c2e8411f826e 0xf243a087df0176 0x25ec3b289f9057a)) (q (w 0x26c0ec88611c9e 0xdcc4d88079010e 0x1f400d40bb81b2 0x52e46480d9057a) (w 0xed445380651d09 0x1ec405d835b02d2 0x2e2c442813f026e 0x1fac3b484e310c2)))) (q (q (q (w 0x19d44ef848b1422 0x44c464868112f6 0x3641dc813118d6 0x26c433f8e07027a) (w 0x2c1415a416586e6 0x59449b827903a3 0x1ec405d8b8b02c6 0xee4635813f026e)) (q (w 0x2324098888501b2 0x44c33f8e07027a 0x26c4340897b0916 0x59633a89df06e6) (w 0x74613c819b03a1 0x18cc4308d4b0855 0x2bc40e883b50296 0x1bfc676851109d6))) (q (q (w 0x147c298852d0e06 0x2ec340897b02ca 0x23244428c6b0f62 0x4f4098813f026e) (w 0xee41b989b10226 0x277c33f8e0701b2 0xc3c66240bb8cea 0xc9c195867505ee)) (q (w 0x596006867f0176 0x5542f8819b1bad 0x19d44e181650d02 0x8fc33f8e07064e) (w 0x3405d832b048a 0xf6e5638bd082cb 0x59410c876b0d21 0x381c05d832b048a))))) (q (q (q (q (w 0xaac19540bb8cfe 0x59409e814682cb 0x4fc08f442b8176 0x34c01c411f828e) (w 0x187c11387290e6e 0xbfc19980810522 0x764271868b0d1a 0x1d4c57483c10786)) (q (w 0x1fac3f2879b0ed2 0x122c0fd8b8b1422 0x19418d81ca8073 0xde40d68163114e) (w 0x1da45e983c103aa 0x205c2bd82c10f36 0x1f4346830510c2 0x1c0c285861b04be))) (q (q (w 0xe428f852d0a62 0x23e44b289c10916 0x23240fd80bb056e 0x25ec1b989b101b2) (w 0x51c0988885008e 0x10ac0898681023e 0x277a01cc67f13a2 0x2ea01cc0391afa)) (q (w 0x1a4201cc03902ca 0x2418f831d1d06 0x51c01c833f05ee 0x34e08f832c8177) (w 0x72a08fcafb0c65 0x11742bd871b054a 0x2a3421988c9114e 0x276424589a11472)))) (q (q (q (w 0x25ec57e80f501d6 0x1a04348867b0566 0x864703867513be 0x34c12382450642) (w 0xd2419f8bd30176 0xe41a58885041a 0x24dc06c83731362 0x277c54689a08177)) (q (w 0x1a043f1897b15fa 0x276470383731362 0xeac453820d0cf6 0x22141a4833f17a6) (w 0xdcc4d880390696 0xc8418e821901b2 0x2ec49b8247048a 0x1a4470340bb8072))) (q (q (w 0xbdc33f8e830012 0xcfc05d80d3063e 0x1be41e140bb8072 0x34ec046886081d7) (w 0x122c07582b7057a 0x1ec44ef868112f6 0x9bc1cd8d710cea 0xcfc5e9832f0176)) (q (w 0xd2c442820d0692 0x3641b989b10072 0x19fc0aa8e068177 0xdc40cd831f0d02) (w 0x1c4e1839b1bae 0xcfc5e98271001a 0x12aa0b2c0390692 0xa9c2328321147a)))))) (q (q (q (q (q (w 0x21c03380c7056a 0x3ac15b82bd10c2 0xcbc33a89df0916 0x26c41a58885041a) (w 0x2ec13880d906e6 0xe41a4833f17a6 0x1a0433f8e0712f6 0x6b60b481d681d7)) (q (w 0xa9603c80971192 0x2acc0a580c310c1 0x17442bd85910a62 0x25ec0aa848b1996) (w 0xdcc4d88885041a 0x1a0470388a701b2 0x19d419089df0042 0xa9433f82b51c0e))) (q (q (w 0x1e4c3cc89f914ba 0xeac1508557114e 0x24dc0758379053a 0x1c006827102ca) (w 0xcfc5e9832f0176 0xd2c442820d0692 0x3641b989b10072 0x2cc51c801a8043)) (q (w 0x6dc0b18063016e 0x1f4439e81010366 0x1c3c2e784530b76 0x1e643ac8a9314ba) (w 0x14c429686370f2a 0xe24180859516fa 0x26c410689651382 0x393a00dc0d906e6)))) (q (q (q (w 0x31a059c0b10d02 0x120c05988610582 0x19fc70383731362 0xe41a4833f17a6) (w 0x43c14e81ca8167 0x144c19084bd056a 0x1ac138800d0a36 0xf7c64f40b78316)) (q (w 0x18422180b7080a 0x15ec2c089a10316 0x270c2e885cf0a3e 0x3641b989b1041a) (w 0x6c453806b000e 0x11c138867f1c0e 0x2214142802113ce 0x2f4c370832f0696))) (q (q (w 0x2cc01c8349067e 0x24dc1bc8d3a8037 0xf0c65b83bf056e 0xcbc00d87eb0f36) (w 0x26c41a58885041a 0x844f380d906e6 0xd2419f8bd304e2 0xde4718401b8072)) (q (w 0x8345be83bf114e 0x3641b989b1110a 0x45c2988db680c3 0x138c2e885cf022a) (w 0x1e4c3cc89f914ba 0x25ec72788c900c2 0x154027809710c2 0x11c00d80870136))))) (q (q (q (q (w 0x23e44b289c1001a 0x2214106833f065e 0xdcc4d880390696 0x6e01089e701b2) (w 0x36b4030c1150e55 0x75c0ec804d0a62 0x232423b85d10b9e 0x274046897b1c9e)) (q (w 0x25944e080150142 0xdcc4d8820d11f2 0x2aec4fc807901b2 0x563cc8a5d0f26) (w 0x29a035c2bd13bd 0x1fe44c740a78d02 0x393c2e8851f19de 0x29c13e813312f6))) (q (q (w 0xe41a58885041a 0x2aec06c83731362 0x1ec43cc8a5d0f26 0x36b4026872a8167) (w 0x103a026c5cf08ee 0x2704298804d0916 0x221410688f912ca 0xdcc4d880390696)) (q (w 0x13601089e701b2 0x1dc44d085fd15f9 0x173424488150b02 0x76408b804d1422) (w 0x25ec46484fb03ae 0x270404a8091028e 0x26c410686e112ca 0x27e403c80d906e6)))) (q (q (q (w 0x1e6452e87931576 0x279c00a87b1019e 0xe41a588850042 0x2bb42e7404d8036) (w 0x28c0be81911c9e 0x1ec402680a70166 0x8343cc8a5d002a 0x26c401c834b110a)) (q (w 0x844f380d906e6 0xbbc1b740158036 0x19d40358860809b 0x9bc02687b1011a) (w 0xefc453893706f2 0x541e18b7d196e 0xd2419f8bd3065e 0xe41a58885041a))) (q (q (w 0x279c06c83731362 0x1cba00ac01b0042 0xb041e189df1c9e 0x1a044ec82b70586) (w 0xcbc137867b1a76 0x8341a4833f17a6 0x26c401c834b110a 0x844f380d906e6)) (q (w 0xbdc069404d802a 0x1ec41228039067e 0x13414e82b480d7 0x1ec4122806b04de) (w 0xe41a4833f17a6 0x2c1a026c0150036 0x27645498afd0b6e 0x19ec3ca8e0713be)))))))) (q (q (q (q (q (q (q (w 0x155c33f86810cea 0x3641b989b106f2 0xe41a58885065e 0x134004802113ce) (w 0x2bf42db8cca80d7 0x241b989b112f6 0x221410686811c0e 0xdcc4d880390696)) (q (w 0x13401089e701b2 0x1363cc8a5d0cfe 0x32dc15b8d3b126d 0x19d44ef804d0786) (w 0xd2c442820d065e 0x3641b989b10072 0x1ac00a802113ce 0xb7415780d2802b))) (q (q (w 0x32dc3c9878706be 0x99c13789370702 0x844f3801b002a 0xd2419f8bd3065e) (w 0xe41a58885041a 0x5606c83731362 0x10a200dc18d1aa9 0x17ba00ac91d002a)) (q (w 0x27d4066402184a2 0x6ec0ad403982b6 0x154431f404d8bb2 0x2460448df680d7) (w 0x2afa04ac2870e59 0x1c1401940a78916 0x2ce2b785e88067 0x2de17780ed06ed)))) (q (q (q (w 0xc9c12282ef0431 0x13e44c840bb8656 0x4d446c40c782ae 0xa341ab40d38276) (w 0x3ae3e9856881b3 0x1592080c07d10bd 0xe6c1ba410f82c6 0xa4414583628297)) (q (w 0x5962ce8a3282af 0x17620dbccc10bb5 0x33b437d41bb8b66 0x9c666b84ce84a3) (w 0x9f6217816311dd 0xa2e0bc80eb145d 0x1ee42eb848308ed 0x75c05787650af6))) (q (q (w 0x1b646c7428d8866 0x26ac36c89b08543 0xb0e36c8930854b 0x1a2a180c57b0b9d) (w 0x16345bf4305857a 0x25ac36e89748637 0xd7e1cd84ec8643 0xe641df81ed112d)) (q (w 0x14140ea436f86f2 0x103e6b8801886e7 0x92a214cd150031 0x366452b43438686) (w 0x10ae45c8a9f179a 0x260c221c03310ed 0x7be44c81ef03d2 0x6443b82c90685))))) (q (q (q (q (w 0xb2629588990402 0x2cfc0288ba30845 0x320453b8a570632 0xcc73b87af068a) (w 0x22e41648983130a 0x261c295866503de 0x7be6d38b328067 0x7a445c8db31219)) (q (w 0x21dc1e683911132 0x238c16983cf06a6 0xb260198d7303de 0x1dc52b808b0185) (w 0x2d141648193031e 0x8040f489831172 0xd4c130889910ee 0x32e41e683cf0722))) (q (q (w 0x35cc0f788e305a6 0x10ac43b40338066 0x250412581ff03da 0x368448640778066) (w 0x1dc44c80330496 0x22e2d8849e80ef 0x250403b8dc51171 0x373400c40338066)) (q (w 0x2504102889900ef 0x260c7148851041e 0x6e412541e98066 0x7940f0801d0302) (w 0x261200ec1e9024e 0x2502093c1e90aa6 0x7445c81f700ee 0x243200ec03310a2)))) (q (q (q (w 0x22640f588b917da 0x760198851003a 0x250403bc7af1309 0x214400e88770412) (w 0xd0468741ef8066 0x2ed40f281ef1b96 0x7c44a088991172 0x7443b820903fa)) (q (w 0x760198851000e 0x1c0c2ea8ce501cd 0x13c04c89851bd2 0x344c52b8d2100aa) (w 0x6e443b81fd1132 0x7a40198851130e 0x97c12e82d5003a 0x58200ec341079e))) (q (q (w 0x22e40f88877024e 0x7a40198851003a 0x22640fe8442803b 0x214400e8dcb1bc6) (w 0x7603b81e90066 0x13e53188ff0a95 0x744a081f70d1d 0x44200ec03310a2)) (q (w 0xd3c70a403389ee 0x26624b85ce80ef 0x4466ef806b14f9 0x2f12093c48b0ba1) (w 0x1b1c24d41618c36 0x159a0dcc5d70e32 0x1b2465a41e98b06 0x2c9c2ec41ef846a)))))) (q (q (q (q (q (w 0x148429187a88403 0x7a60b781e884c3 0x6c608184db0361 0xb265f8853f0805) (w 0x20aa16ac67f013d 0x355c72b434183da 0x2ec21a7c2470687 0x9ec1378c7703de)) (q (w 0x91c11f89bf069e 0xe5c1cd8e0a83df 0xc9a0f7c23f03de 0x26fc69f8e0b0622) (w 0x2c747384391847e 0x275c57c899f1cae 0x1a0433d803512f2 0xcbc5be879314d6))) (q (q (w 0x343446381ed064e 0x278c122824706d2 0x22941c7894f03de 0x395a1b4c3910732) (w 0xa5c1b4838f968e 0x395a1b4c2470722 0xe461b4824707b2 0xe5e0c281890f85)) (q (w 0xd3e1b4826f069d 0x33fa1e6c05b0685 0x253c17a89e10d6a 0xcec18a833f1d16) (w 0x22944f1832f067a 0x6644cf858d0176 0xd3c70583cd0f86 0x7bc4f1823f048e)))) (q (q (q (w 0xe5c4528d0d06d2 0x395a0f7c2450722 0x7bc5a082f58cfe 0xcf41a38e0a83df) (w 0x1f0c68689b8869f 0xda60f781330272 0x382a1c8c67f1761 0xe461c8833f0692)) (q (w 0xde40b181f31899 0xda41b88377118e 0x7bc18f832f0226 0xd144a7839104de) (w 0xbd21b4c34b1106 0xdc41b4839b1a8e 0x7bc18f839104de 0x2ec21c8c32506d3))) (q (q (w 0x39421c8c391048e 0x2db21c8c39105e2 0x2fe4123882d0bce 0x1f0a13dc27904f6) (w 0x7bc6ac827b016e 0x4fc3e1439786d2 0x1b6c4c643cd826e 0xe5c4ef81ef079a)) (q (w 0x108e18c8d14872f 0x34344c68b471601 0x9e400381ef027a 0x2fe417a442b872e) (w 0x1541c742f586d2 0xbd4123839704f2 0x278c2498760871f 0x382c0f6839b03aa))))) (q (q (q (q (w 0x6244cf8319114a 0x74468a89d702c6 0x1a0433d897906ee 0x9e41c883690226) (w 0x7bc19188c7072e 0x10ac4a782f5047e 0x108c70541ef871e 0xe441b481ef053a)) (q (w 0x9e41a182f5047e 0x7be17a8247072e 0x345470586c11cad 0x91c11f81ef1a86) (w 0x7be1b4839105ea 0xbd64a981ed1151 0xd0e4cf81791269 0xf3a1b4ce211289))) (q (q (w 0x94e1a287af04a6 0xf4c1eb863d12c1 0xe4636c8014871f 0x15a21cbc37b0ef5) (w 0x116c3ed4423895e 0x110e076865e8857 0x176a22dc4870f49 0x6140e144918b66)) (q (w 0x12ae13f8bfe8927 0x30aa267c6dd1325 0xeba276c2bd1402 0x13de573882719be) (w 0x255227cc1f70b71 0x21c43284f919be 0x8c52c8b11119a 0x278c077811306f2)))) (q (q (q (w 0x97c15a868112fe 0x19d427b82f11aca 0x2b9c413823f0656 0x13e62dc885a89ef) (w 0x142e1c88e591296 0x144629f8dbb0281 0x2a0c45b82db1179 0x1eaa16dca350a16)) (q (w 0x144416d80870722 0xb6e28f80230226 0x337c16d813d1c0d 0xde4315861b0d42) (w 0xcac31781ef0cf6 0x6212ccd6504b2 0xb9459788271a86 0x2d2216dc31f15ce))) (q (q (w 0xa5432480a500aa 0xb9441384c31a86 0x29618f8ae70046 0xd9c27b868104b1) (w 0x641628ae5199e 0xbc416d80a5045e 0x29618f82e505de 0x1a04393825909ed)) (q (w 0x8c177827900aa 0xbc4172831f045e 0x2bac67284a084b3 0x359431882590e4e) (w 0x8c18f82e505e2 0x1a0404380550466 0x10cc1f842db8cea 0x2a0c45d88c5116e))))))) (q (q (q (q (q (q (w 0x3514285866919da 0x13dc577861b0c62 0x1c9c6b286ff06f2 0x8c18f811305ca) (w 0x21c51a805500b2 0x19d40f78097014a 0xbc433d809b04f2 0x19fc12c8233045e)) (q (w 0xf7c21386ce8047 0xb941788d650c66 0x19fc33a831f04b3 0xb6a011c02307e3) (w 0x8e01183f10cfe 0xda216dc649079d 0x31ac43d88bd03e6 0xb6e3f382db06d3))) (q (q (w 0xbc464a813f09cd 0x2f646b082b487e3 0x130e0f7891a8943 0x5021afc5af06bd) (w 0x312a27bcc2d0a9a 0x39b44d7450b827a 0x1dd4178850a8a23 0x2d42285c3f10326)) (q (w 0x375c2d087130a1a 0x1640118577150a 0xfc40cd80070e4e 0x13dc5d98b148047) (w 0x209c12f87030dfa 0x1c9c01181d1053a 0xb9417782f10336 0x2b9c28583f1000e)))) (q (q (q (w 0x13e44614023863e 0x74672c83911296 0xde414e8827058e 0x35f417881ef0226) (w 0xc7c57384a10cfe 0xad428582ef05ca 0x128619183f104f2 0x122c1c88b8b1185)) (q (w 0x1c0c28f8e59088e 0x230a12fc25f058e 0x122c62e84f98722 0x1c6c2bd8e59088e) (w 0x209c12c829f0582 0x33e4494816304be 0xb9433f82b50942 0x142c00383230226))) (q (q (w 0x9e40f7831f15ce 0x35f4178802307e2 0x19fc1bc81d084b3 0x15405280870e4e) (w 0xfc4003811304b2 0xbc46be81ef0a16 0x19ec18f8ae705b6 0x142c1f880070282)) (q (w 0x13ac26a40a585de 0x74433f8cec83a3 0x29429f86ff0e06 0x50418f82f10046) (w 0xbbc28583f1000e 0xbc40a340238032 0x8e00c80230262 0xa9a052c27f0165))))) (q (q (q (q (w 0x18d445e40b384e6 0x9665e58944828f 0x26ba12fc8231351 0x2bb213ccacb1a4a) (w 0x8a13fc19b0312 0x19c74240238ba6 0x10cc46d4067800e 0xd145d7846e85b7)) (q (w 0x2f46e743f18dc2 0x5ac1b98c70888f 0x2a0a1b9ca6b13f2 0x2a4c38783730cee) (w 0x19c42c687930f2a 0xdcc45988c30712 0x1eb2237c6dd0f26 0xe1c387829309ca))) (q (q (w 0x20c40da81b309de 0x26dc0b583730eae 0x93452588ed1186 0x1b6c1c48b7d0782) (w 0xe1e2c686d70dba 0x21c408c803702a1 0x2fec197834b0a3e 0x2534326894f0c4e)) (q (w 0x1f4440e876d0cee 0x139418386b30d72 0x1c3c386829308b2 0x254c2c681b50366) (w 0x5ac4a3893d11ae 0x25344f9894e806f 0x1ab42f286710d66 0xa040cf80f51016)))) (q (q (q (w 0xe1449182f107b2 0x1d5c418803706f2 0x22cc4a583730e9e 0x6a42c6846f070e) (w 0x1b5c36e86db09d2 0x2bcc63b40378abe 0x2a3c00c415184aa 0x1b0413686968527)) (q (w 0x1c0a136c33f05d2 0x1da183c34b0aa6 0x337c1658bd50c66 0x13a42a78345079e) (w 0x1de27d89f70dba 0x1dc34b8bd5079d 0x27dc1a286dd09d2 0x2a1c5b8407789f6))) (q (q (w 0x1dc1e583cf06f2 0x21fc5b587610f12 0x26ac0bc83450e0a 0x13ec4fb86dd1bda) (w 0x14241f6843880ef 0x1ea438585290c72 0x15a42c285890d72 0x208400184b71c9a)) (q (w 0xa1c39682150f66 0x32dc65e890b049a 0x2b0454987c90f26 0x2dac3b0876313f2) (w 0x5e436b86db0232 0x93454a40038702 0x1c2c65b8cbd02ae 0x1d844fc8a930f26)))))) (q (q (q (q (q (w 0x1b744db88ed0dae 0x28a450241578702 0xd2c6dd86b302ae 0x27dc1b1800310fe) (w 0x26dc4af88ed09f6 0xe046f689ab02f2 0xb7436e80771296 0xb8c3c087848007)) (q (w 0x46c12682fb0672 0x28145b58cb7197a 0x1e2c3c387310f26 0x5e436b86db0006) (w 0xe36e80771296 0xc424184170f51 0x186c0af85df0e56 0x15ec2c285890096))) (q (q (w 0x39342b483070aa6 0x474282887f065e 0x44c283811b0a02 0x28bc5028b6b196e) (w 0x1e2439887d70f26 0xc1b0878b0f0e 0x5e44db895f11da 0x13ec4fb8ded1356)) (q (w 0x1b7403b894b0702 0x1c0a001c6dd1186 0x2b4c46f4031963e 0x101a025c09d0566) (w 0x1b744b540778a1e 0x338c34089751616 0xc9c68d8b57048a 0x46e4c283450656)))) (q (q (q (w 0x26141a282bf079d 0x35d43608390823b 0x91c11f8d1512ea 0x47608e8985068a) (w 0x1bf4213867f0c65 0xb145ec85f3061e 0xecc077834515ce 0xd1408e83cf130a)) (q (w 0x2752077c11b130a 0xe36e8a030006 0x3be00c868101dd 0xe8208dc23f0031) (w 0xd146788d750d92 0xcec18b83ca823b 0x3be6be80ee82af 0x1a044c28ae50239))) (q (q (w 0x6407783930cf6 0x4741298984823b 0x183c60140ef81de 0x94e011832a823b) (w 0x1472077cd7d01dd 0xace1ff84cb026e 0xb6016802b1681 0x38ea162c2450031)) (q (w 0xa5c2214025804a 0x34f455142cb816e 0xbc45a3829702a2 0x86a0a8c31104aa) (w 0x2db2171cd570886 0x2dc07882cb0c8e 0x5441ec42cb801a 0x5461788327065a))))) (q (q (q (q (w 0x202c01a86130e8d 0x24165832d02a2 0x34c445b42cb85e2 0xe6c0c9896d12fe) (w 0x35041e38ddd112e 0x1a040d18d570432 0xc5400c82af048a 0x1aac25786b30bf6)) (q (w 0x54412a846b16da 0xbc4077832d064e 0xcbc6ac41a38596 0x1e4c4b6836f1bba) (w 0x7543b089f90636 0x225c4bf88b703da 0x26440b18379127e 0x8d41cd82f10732))) (q (q (w 0x95608985d301de 0x65c09c813d180d 0xe644c882550326 0xbc407782350736) (w 0x348c56f42558596 0x8c418c831718aa 0xc6e4088b46861f 0x2d1c19cc4d70435)) (q (w 0x2d1c18d821a8677 0x64c0cb8c068637 0xbc409c813d0636 0x237a18dc1a30596) (w 0x342400c436f8ba6 0xedc23586ab0bf6 0xc6c12a80ef0312 0xdbc0d182f1061e)))) (q (q (q (w 0x3be165833b0596 0x95633f86810641 0x68c077813f0032 0xb8c09f825481df) (w 0x640d180ef0502 0x2c7c0dc816481df 0x94c19241658b3a 0x27409c81e68347)) (q (w 0x30b41fd41b9832e 0xd240d1425387d2 0x23400c42418482 0xc3e03e886284ab) (w 0x2c742638e430bcd 0xc8624a83648637 0x224c45981eb1095 0x1af4354433b805e))) (q (q (w 0xdce1f186c286df 0xb8a1c3c00915f9 0x2a2430342e38502 0xe862c684408727) (w 0xb52131c3dd04c5 0x8bc03342d58cea 0x8be05e8ad880cf 0x1221d9c3df140d)) (q (w 0x7b422a404987be 0x12e340804a878f 0x2921e5c0bd1645 0x1dc6de40a598fe) (w 0x12040f2867d0056 0x1692015c49d0126 0xf8413140778dc2 0xece1f383b284c7))))))))) (q (q (q (q (q (q (q (q (w 0x20621e4c1f70791 0x25c02543e1867e 0x29625580a48097 0x2a1f6c5471aa1) (w 0x49a1a6c353069a 0x18ac2f3435394ba 0x101e0cd89b887ff 0x1c521edc3db03b1)) (q (w 0x17ec2fc89c3000a 0x109e66f8018882f 0x4721f8c3f11309 0xc64214411d883a) (w 0xf3c14e83f102ae 0x109c4c287af068a 0xd163268ca482af 0x55e00c867502ad))) (q (q (w 0x2c7a1e7ccd31185 0x1440e643f1846e 0x71a0d0c1a70342 0x5e469644279c22) (w 0x10e602a81a68853 0x2692220c4330515 0xa8c413444399ce 0x115655b8de117fa)) (q (w 0x1b4220dc41b12a5 0xa8c5fe445989e2 0x133423b42a39bc2 0x494749446f8c7a) (w 0x1286507823c8903 0x3e2255c58112fd 0xe2449d40f9824a 0x71a25bcacd1122)))) (q (q (q (w 0x12ac4b641a18342 0x15dc5e085788957 0x13961c0888e899b 0x6460ca819111b1) (w 0x92a1fdc3fb0455 0x80c42a424b82ae 0x13be3aa889d128a 0x13c64a7848b127d)) (q (w 0x24d2282c4451089 0x87c35845078916 0x145c2ba8b1101da 0x18842638bcf088a) (w 0x17442448dac81db 0x104c14744898b9a 0x104e0c68a44851f 0x2c62249c1070925))) (q (q (w 0x6ee2d981bb169a 0x30bc67d8b1b1b7d 0xacc2f386b08a17 0x33ea159c2f30996) (w 0x14593859b1b2e 0x2df2287c8c1115e 0x1486459888b01fa 0x12c43f8845b18d1)) (q (w 0xd5c2b1823b0a06 0x14842cf88bb0866 0x1e6c55d8a6b0ff6 0x1acc4f9883b1062) (w 0x1c0c37d88cd065e 0x10242aa8629158a 0x15ec34a88bf116a 0x116e0ab8d630dba))))) (q (q (q (q (w 0x12bc0b182f1018d 0x1dfc39a8a731162 0x222c219864d0712 0x29f447f88bb119a) (w 0x22cc2bd88c1164e 0x153c22d40c782ae 0x22da063cd63018e 0xf3c54e80c70ba6)) (q (w 0x31e463850f1172 0x13e222dc34b1b75 0x35f406344b19496 0xa7c38d44b18962) (w 0x8dc66c44f9853a 0x140e27c85af0b56 0xa7414f8cb309d1 0x10745788e1289d3))) (q (q (w 0x16ac11b850314fa 0x167414e829f1966 0x17844b5450389f2 0x10bc2f4898b19aa) (w 0xf0c3c98a6b0ace 0xcbc0ab8941003a 0x26041ba870302c6 0xa5415b84e90496)) (q (w 0x140c2ce8cb30af6 0xa5627c829f053a 0xa54578851914f9 0xa7414f82371966) (w 0xa5627c859d0b56 0xc4e0af831302b5 0x2d72274c62914f9 0x1b6c12544f98d7a)))) (q (q (q (w 0x143e36e824a8a07 0x2b72276c1f709d9 0x14661ee83df0d9a 0xc94089832f1899) (w 0x231c0f688a48a43 0xc1624783048a47 0x2de40e88b7709cd 0xa6c1b88023157a)) (q (w 0xfea0e8c39b0e36 0x66c0b28651163e 0xd7c11b86c703a2 0x2af4333826b16f2) (w 0xe6c38d829b06ea 0x30da0e8c80f02cb 0x144c23e84050cfe 0x14642eb81d1179e))) (q (q (w 0x8d40b285eb1446 0x199c1358b7906be 0xe6c38d829b06e2 0x9d4052844882cb) (w 0x16741cd835f0cc2 0xa5405940a582ca 0xd7c11b8051163e 0x1bdc0d140b38736)) (q (w 0x1d415382950556 0x8c059819f1a4e 0x35c4137837106ea 0x8d436587170d06) (w 0x16742d9839b06be 0x1d62e980a502ca 0x239c059c4330f69 0x27415e848f0fde)))))) (q (q (q (q (q (w 0x1e4619804b1912 0x1a0c0f78d1b1a76 0x2af41b881570046 0x8dc58b89f68097) (w 0xc8c0ee82b483a3 0x67c025868303a2 0x12e1ba8371157a 0x34ec1918e3d1c0d)) (q (w 0x1541b88683056a 0x2af426a804b06ea 0x1c4414f829b0b56 0x2942e980750c96) (w 0xe6c0b285b30b3a 0x2c6c64b404b86be 0x12c33f8c4a80eb 0x29403a8a7c814b))) (q (q (w 0x16741af82370096 0x1294316404b82ca 0xfc414a85ab14fa 0x59402582d70cce) (w 0x12e1cd835f046e 0x2c840cf812d03c9 0x356401285b30b3a 0xa6c10d871b1966)) (q (w 0x355c14083d90596 0x12e0ab839b0096 0xefc2e7828f0b99 0x1d643c987df0782) (w 0x2961bf876113f2 0xa2406a82fd1449 0x6d40d983bf0782 0x1206ac75d0f36)))) (q (q (q (w 0x246434165961a 0x2a3c09e833a833f 0x1b54373885b16fa 0x212c0d4886309a6) (w 0x13bc22d883e8367 0x6a442b80d503fe 0x1acc34d81b31096 0x20c4412870d05ba)) (q (w 0x1f64535879b0e66 0xe840b78cd50032 0x55c42583890b1a 0x113c229863c81ab) (w 0x2640d580b88367 0x26624b874314ba 0x13e405e831108d1 0x15c205ccde11542))) (q (q (w 0xd0205ec57504fa 0x145a0d5c37f1486 0x21c20dac4bf0a76 0x746433887b040e) (w 0xeb20eec1ff1139 0x31e41518de102da 0x86e156801883df 0x2e2135c4c718e5)) (q (w 0x7dc46340b98546 0x15a213ec94f10be 0x2ec00c428982f2 0x32dc4fd8a048177) (w 0xa560048cf6851f 0xa6e38c8b790759 0x371c07a80f102a1 0x227a151c2f116da))))) (q (q (q (q (w 0x12c44a482a783da 0xcec2ee85d9108e 0xaae1b280fd0a82 0xa9e4a482a71181) (w 0x55c07e81310555 0x1ae03582008557 0x13d422d84fb1c4d 0xa9c0888ddf1962)) (q (w 0xee41b2802f01fa 0x80604b8018805f 0x1762156ce3f179d 0x1fa216bc5db1ba6) (w 0x9e217ec13b026a 0x62188c48317e2 0x14fc2ee435f9562 0x14e425f8be68743))) (q (q (w 0x34a45f343f187be 0xd7e0bf835e87f7 0x2152224cb4f107d 0x2102227c279169e) (w 0x4206ac85301aa 0x7921cfc39f0746 0xe746ab43a38276 0x308c33a89e088a7)) (q (w 0x24e44d181790866 0x218c5a38b0d03ee 0x164043805512fa 0x254c50b87e90136) (w 0x55c46585e713b6 0xacc04d87e888d3 0x11a623489e48137 0x25c09e819f0fd1)))) (q (q (q (w 0x26e4f2809b08d2 0x12bc4d181f70881 0x232c431893912fa 0x940508c4504d6) (w 0x1e404d809d011a 0x276c4f2815712a6 0x327426380bc811b 0x31bc45489a30c02)) (q (w 0x26e24783c71592 0xb04431807d03ee 0xadc1ac882704c6 0x254c4e382b5187e) (w 0x286197830b1196 0x1f40fb82bd0135 0x26e4658953138e 0x26c431803b0185))) (q (q (w 0xa0c14c8b2104c6 0x19d44f080a115fe 0xcbc49c868112fa 0x4fc655832b1682) (w 0x26e0ab8007048a 0x25f4050c4291345 0x8543408b1d01c6 0x247c16e82fb049a)) (q (w 0xd841e083bf04d2 0x1e24560879306c6 0x27944e2876113f2 0x55c46585e712a6) (w 0x131c05040bd93b6 0x241458587d7095e 0x254c4be80190136 0x276c0ab88cb13a6))))))) (q (q (q (q (q (q (w 0x1a0448f40a180f2 0x75c0ea81130142 0x391c4658695017a 0x25f4285830e8143) (w 0x22a416a86811366 0x55c4a989c706fe 0x2d6424a8c14817b 0x5e445489a3098e)) (q (w 0xc12071c16302d2 0x142c38d88630c96 0x25f44f08ae90b66 0x1a0433a87651366) (w 0x271c05e81d705aa 0xdfc45483791196 0x55c4a9838113d2 0x26c158808c817b))) (q (q (w 0x2844e98695017a 0x23646585e701c6 0x6ec279806f0e39 0x16cc2ed8c2f1982) (w 0x10bc2bd8c1a8137 0x15c2050c5790aea 0x27e421787df0602 0x2840b181d711b6)) (q (w 0x2f61a583268143 0x16ea071c2670569 0x16cc5a6406180c2 0x55c33f89068377) (w 0x99e0f884e2842b 0x55c09f813711b1 0xac636a887e8533 0x20fa16ac67f10d9)))) (q (q (q (w 0xb5415843018a16 0x21b2158c53f110e 0xe4443f43058cea 0x2e42748ac4861f) (w 0x11066b58e788723 0x11a62208b9503c1 0x9c28b80f510d5 0x11045ca84691cf2)) (q (w 0x292c43f44418562 0xc02234c0150db2 0x21c443e80fd03ee 0x1c0a180c44110d2) (w 0x36545aa8b1d063e 0x112223ec403000a 0x175c44484831982 0x22042f3847d0172))) (q (q (w 0xecc2e980190cf6 0x21c443e86d5110e 0xc14441830110de 0x11a416a887f0562) (w 0x2c1c5e4888085ab 0x3f40ea87611526 0xac45aa859f0226 0x110443483051106)) (q (w 0x11c407743018af6 0xb541808305800a 0xc12180c4691112 0x21aa182c2d50b3e) (w 0x354440982f1080e 0x219c0b588790032 0xac416a844110d2 0x5ae1808469060a))))) (q (q (q (q (w 0x5ac1c4830510cd 0xc3a16ac88910e2 0xe2443382d501f6 0x21c443e888902d6) (w 0x16bc03a830e81f7 0x3ec2ce887d14fa 0x1d453c800480eb 0x21f407d85af0b3a)) (q (w 0x1d415885d880eb 0x1f42ae84e280eb 0x5ae0ab807481f7 0xb562be857f1531) (w 0x388c73b8d1306a9 0x1bac43d83b903a2 0xc0658e801483a3 0x52182c59d0ae9))) (q (q (w 0xb7c1b0430f8d62 0x291c00a42df8706 0xe0e098835886ab 0x2ad20cfc19f0029) (w 0x373a1c4c6950556 0xbd42a9845b0d7e 0xd6c155824b0dae 0x3f419d82a71166)) (q (w 0x146ef43b986ca 0x52220cdbd00d6 0x11021c4c3890772 0x154c03543b98a82) (w 0xcec153859880d7 0xaac54e444181fa 0x330435f86fe8893 0x154c1dc85df1992)))) (q (q (q (w 0x72063c0c70892 0xa9c07e83b9005e 0x1ac1b2833b03da 0x7b41dc8e270aa6) (w 0x3f419d82a7018e 0x154c2ee402f86ca 0xcec1b284a901fa 0x7436b82f4818f)) (q (w 0x31c1dc81ed953a 0xd9407e833b054e 0x7b615581ec818f 0xa8c4a5860b0345) (w 0x7436e834b060e 0x248c0f6806b0772 0xa9c063802f0712 0xbe1b280fd0676))) (q (q (w 0x248a035c1d110e1 0x1bc25640c79bf2 0x7cc41f407380e6 0x7dc43441ed9086) (w 0xd820f6c1ed0412 0x34f20fbc1790702 0x131c00a42a7872a 0xbde34a82f685eb)) (q (w 0x52174c2e90029 0x1aa400a43078d56 0xee635680148713 0x52224c5e50029) (w 0x1a9c00a4469946e 0x125e34a84d488fb 0x52252c6bd0029 0x132c00a44a9898a)))))) (q (q (q (q (q (w 0x12fe35280148963 0x52178c2f10029 0xbcc00a44c58d7e 0x131e586801485e7) (w 0x52265c6951679 0x305400a44d396da 0x138e5fe801489ab 0x52273cb410029)) (q (w 0xdcc00a44e9981a 0x13ce5a5801486e7 0x5227cc69515e1 0x30a400a45199926) (w 0x14ae45680148a53 0x5229ac695192d 0x84c00a453993d6 0x108634a84208427))) (q (q (w 0x520e0c6950381 0x204c00a42d985b2 0x152e48880148a77 0x52056c6950159) (w 0x1a5465344018802 0x5b60b680148a9b 0x52117c695045d 0x2adc00a455598ca)) (q (w 0x159661880148aaf 0x522b3cc670029 0x353c00a456f9aa2 0x15e634a86b48ae3) (w 0x522c4cd590029 0x355c00a4591973e 0x168665980148b37 0x12ca2d2c6c50029)))) (q (q (q (w 0x35fc00a44b38d2a 0x16be6c980148b57 0x522dbcde10029 0x2f7c00a45b998f2) (w 0x17566e380148b83 0x203a2f0c6950be1 0x1a5470345e58d2a 0x17ae34a8e468bd3)) (q (w 0x522f7c6951cb1 0x156400a42a98552 0x17c673f80148ab3 0x38ca1dac6950769) (w 0xecc00a45f38d2a 0x180e50b80148767 0x3a0a303c73f0029 0x1a540aa46098d2a))) (q (q (w 0x182e48b801482ab 0x52306ce410029 0x20cc00a460f9a12 0x184e40580148c23) (w 0x52002c0050029 0x82c00a40e181c2 0x186631080148417 0x52140c2810029)) (q (w 0x1ec00a42498492 0x5ee0bd801480f7 0x521e5c6950795 0x2d1c00a427784ee) (w 0x112e34a844a8c43 0x52138c69504e1 0xdbc00a462399e6 0x9ee13d801486df))))) (q (q (q (q (w 0xa921ecc3d90029 0x3bc00a42a58d2a 0x5460a8801481df 0x52171c2e30029) (w 0xfb400a431b8636 0xb2e165801487db 0x52012c0250029 0xb400a426d84da)) (q (w 0x133634a84cc805b 0x52076c0ed0029 0x115400a416582ca 0x1416282801488ab) (w 0x52159c2b30029 0x23400a445388a6 0xa5634a8294811b 0x5205cc0b90029))) (q (q (w 0x2d5400a46278ffe 0x6d60da80148c53 0x52156c2ad0029 0xfc400a41ef83de) (w 0xa8e151801487e3 0x52315cd170029 0xe4400a426b84d6 0xbe01780148723)) (q (w 0x24d200ac3510029 0x4cc61d435189ba 0x79c152861289bb 0x4cc26e8247006a) (w 0x1b640cf898283cf 0x4cc33f89ab0dba 0xe8a051c1e70146 0x63c0bd81e7813a)))) (q (q (q (w 0x73c675815482f7 0x5ec10e81970d02 0x19fc0f3818f0326 0xe8e17a883c82f7) (w 0x326226ec51f0e01 0x5ec3ba81e7171e 0x16341c28dfc82f7 0xb0400741e782de)) (q (w 0x2ac410c42c7858e 0x1e3438543859922 0x18be25784288c5b 0x722318c6d91141) (w 0xf82074c0e9034e 0x8340e841a78462 0x8c660e8d8503a3 0x2e9a1f0cb7b11d5))) (q (q (w 0x22c5c246358916 0xebe14e83ae8c6f 0x2912059c64d0165 0x2f0c2ec46398306) (w 0x27e455d80fa8c83 0x191e630879481f7 0x1c6a324c59f0009 0xe761ce849108ca)) (q (w 0xf8207dc0fb0f25 0x7721f0cdf518fa 0x347c4a241dd841a 0xc820eec06b03ba) (w 0x33844754305860a 0x236204ec097013a 0xc8600988eb041e 0x194e25b8b1312a9)))))))) (q (q (q (q (q (q (w 0x62021c0430099 0x286c4c3404d82f6 0x292c6c781db0dba 0x5ee11b82330472) (w 0x323232dcdb30031 0x19fc150465d8a82 0x197e11c82370466 0xeb42d4841705b1)) (q (w 0x8e434087151536 0xf9c11b85fb0bea 0xa5216cc0190bf2 0x2e2442c4295827e) (w 0x3074107825f0462 0x26a411b82390466 0x197c16c420f82f6 0xcbc26e42318032))) (q (q (w 0x1e6c52e8cb70b9a 0x83c583883b1072 0x261c2b889990b02 0x17d46c781db0dba) (w 0x5ec4d485f70bf6 0x240c1c08d7d137e 0x8e41198c1d0462 0x2f244dd892f046e)) (q (w 0x5ee00c867f0cbe 0x17d400c865f0b21 0x5ee0ab817b0bf6 0x1aec47541118222) (w 0x83e51a808903b7 0x3aa118ca1d0b9d 0xda2075ca0502f2 0x1740e242338bba)))) (q (q (q (w 0x12dc491405d80a6 0x3ac49d42378ca6 0x1741b24239934a 0x248c1a2895480bb) (w 0x224c4a2894d129e 0x17443e3850884bf 0xf7c2758b2c85b3 0x3c60788a0b09a2)) (q (w 0x1215ac2b50031 0x5ec28543ad892e 0xfa60bd83e887cf 0x29f220bc17b14f5) (w 0x5ec50744b782f6 0x126e0bd849a89a3 0x2fba26ec17b1635 0x5ec008450982f6))) (q (q (w 0x3e0bd800e8023 0x1942005c17b0015 0x5ec109450b82f6 0x17460bd8c9c8427) (w 0x15aa206c17b0819 0x5ec647456b82f6 0x17de0bd88268beb 0x34fa2fcc17b1981)) (q (w 0x5ec01445fb82f6 0x16be0bd85ae8053 0x377a328c17b1bcd 0x5ec6f4465382f6) (w 0x19860bd8dc28cbf 0x211a332c17b18ed 0x5ec154466782f6 0x19a60bd86688553))))) (q (q (q (q (w 0x10ea308c17b0c21 0x5ec03d443b82f6 0x19ae0bd8b2680f7 0x23fa337c17b1a71) (w 0x5ec01c467182f6 0x1a0e0bd8dc08073 0x100a0dbc17b036d 0x5ec00d440382f6)) (q (w 0x13e0bd804e8037 0xb22342c17b19f5 0x5ec27b42c982f6 0xd360bd834c89ef) (w 0x1152129c17b04a5 0x5ec209445582f6 0xc60bd80308827 0xe7a347c17b1a31))) (q (q (w 0x5ec16b439f82f6 0x26e0bd809a85af 0x16621c8c17b0721 0x5ec307459982f6) (w 0x1a460bd8e908c1f 0x18da163c17b058d 0x5ec31c463782f6 0x19060bd86408c73)) (q (w 0x2462250c17b0941 0xa40d1417b82f6 0xa22014c235067e 0x242211ac3d507a6) (w 0x81c60c42898cea 0x257444a89ef0916 0xf442bd859d0b52 0x19fc484469387a6)))) (q (q (q (w 0xe3a34bc95f0d2b 0x25a42ce84e30c96 0x25841eb83d31706 0x17b618f85ec8d33) (w 0xbd418082c916ee 0x11d424186dd12b2 0x255c34c88010f76 0x179c36a89670d02)) (q (w 0x19d44b183d307a2 0x242433d869512be 0x257c33e89568d33 0x138a34dc9590dba) (w 0x18f44b4864b0d26 0x55c49e83d71706 0x25744f787b70ffa 0x18f61e883d30d32))) (q (q (w 0x1a6c31e867712c1 0x1b5c36e896712be 0x225231ec96312b2 0x141445a892515ae) (w 0x1e44089813d0c4e 0xbd434c895d1616 0x83431a4505870e 0x15bc1f6851f10e6)) (q (w 0x55c49e83d307a2 0x258c31e869912ba 0x2e0c1b7896887db 0xf5c28289610bce) (w 0x1da4238863d05ea 0x27bc3db87fd0f7a 0x258c1e9869912ba 0x2e21f6c3ed07a2)))))) (q (q (q (q (q (w 0x2e0c4b482130d26 0xf5c1f6867712c2 0x1ff431e8157127a 0x1a644ae89ef0f6e) (w 0xfb61e8896307a6 0x1e4445a8db10a75 0x1a4c2ba83930fda 0x24f44b08b8312d2)) (q (w 0x1edc3fe848b02ae 0x257c3b38abb0fbe 0x27bc1f689670daa 0xf441e9869912ba) (w 0x18f417a83d712c6 0x259c36a895f0cee 0x1a0448443ed87da 0xa241f6850592ae))) (q (q (w 0x65e0cb815087db 0x8c61ea83d30461 0x1592313c5811801 0x1b744ac463d806a) (w 0x25a470d84748d27 0x14fc5f880b90906 0x258c1eb83d307a2 0xfb423880050512)) (q (w 0x160405c89688d33 0x7445d382310a3e 0x1434c895d0916 0x24f41e983d109c2) (w 0xa244b1895b02ae 0x2584077847105e2 0x149c5d3423187da 0xf444ae848b03a2)))) (q (q (q (w 0x258c0ab893d07a6 0x2422293c8730512 0xfb411882a3006a 0xd433d8908806b) (w 0x259c36a8696806b 0x16844b44035806a 0x25841c78b830c96 0xa244b183d707a6)) (q (w 0x25640028bf08463 0x257c36a86dd12ce 0x11d44ae84830d2a 0x8d43ea87b913de) (w 0xfb44ad83d307a2 0x14142388035124a 0x22d21c7c28912c6 0x1a4c1ebc38f1cf2))) (q (q (w 0x149c09481de8b43 0x15a40b18a3912b2 0x25744f787b71582 0x256c1ea83d307a2) (w 0xa244b1850507da 0x22d20efc38f116a 0x8c21c7c38f11e6 0x19dc206868f0762)) (q (w 0x120c2478967109a 0x1ee454884750dae 0x25641c785690faa 0x16844af81df07ae) (w 0x55c1ea83d307a2 0x14141f6895b006a 0x1e420efc28912c6 0x78468981391bea))))) (q (q (q (q (w 0x15a40b7889502c6 0x2b0411a88b507aa 0x77c03c847b0f6e 0x256c1e983d10a0a) (w 0xd601a892507da 0xd601a86d90d2d 0x19920efc37f1bb5 0x12b2014c0290482)) (q (w 0x105c1ce85db009e 0x13e2d98b4d0222 0x5de03f817703ad 0x8c601a81151aa5) (w 0x2fc211ac2a700f5 0x36e446c42898bf2 0x2a153cd131cee 0x18f400c42418482))) (q (q (w 0x1482120c5890482 0x21ac10c8aaf03e6 0x236430685d509c2 0x6140b182ed0f4e) (w 0x55c0c08189031a 0xe541cc824105e2 0x6062cd845306f2 0x75a120c2c1197d)) (q (w 0x1242ba437f9412 0x12f41f44049897a 0x14741fc819e871f 0xf9c0f6439d8962) (w 0x4221d8c36901fa 0x31f473d41098982 0xf4e5ba81d487a3 0x21c442581f11165)))) (q (q (w 0x82c12c41ed83da 0x16aa105c379136a 0x188a12cc55907fe 0xf9c43243d58a96) (w 0x3a240fa81f1136a 0x10f426e41f1919a 0x37ea076c2f501da 0xa8c27381850892)) (q (w 0x4b6096828107b2 0x242c1e083330129 0xd41f940958682 0xc043038a5687af) (w 0x180c10e43ed88d2 0x1b641f6824b0602 0x11ac30343ed8dba 0xfce52589cf0db2))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,623991301078203773051583553568),(2,995415378846400626),(5,98967590600839),(7,98967590600843),(8,98967590600851),(9,657604719695413264),(10,1121515066619011186),(11,129357461045743319318216727),(12,174),(13,986391134141218973),(14,14362001441),(15,109962371203209),(16,297137347494716231541116469282),(17,136901748482199),(18,102813934870642),(19,118761685377159),(20,1121499123096576135),(21,1013423729169129617),(22,109413957427314),(23,864778000343646241),(24,1121523865665241272),(25,995394484165582994),(26,67),(27,58034269075629479643316253),(28,547222695745580433061920735368),(30,7969898747490334834823),(33,4564077014091612789087757596278927),(36,8486488680436583743642),(37,139103321940141),(38,14429937823),(39,1139534413333504153),(46,554663636010172039685301428257),(47,136904298659993),(48,136129065463146919049809389030130734678022),(51,6494033120253912924299),(53,1008911879848075288),(57,72543260843752047087165581),(58,1013428126544494616),(59,126452830773345),(61,6936818041063652671602),(65,9298023790048297885727),(69,8301958157414907936913),(70,41210814522697050842048495815045373984),(71,1008911879848984609),(72,7674777866107433869448),(74,4560937971145839686183611232787326504962072601),(76,8701433523733667265032464413892622),(77,76473413581746696365514897),(78,67706930236360894014677025),(79,1117024664419352673),(80,542281209391555010140188172302),(81,1008902534469935200),(82,390660774542806199975480254115423709274138),(83,34155733468823776454246414),(85,69521389070625237620080840),(86,9187460451637516640371),(87,264946977058585738679398121486),(89,309519165923762285324668370958),(90,9298028294199628144764),(91,102815746941075),(92,1139547609688113266),(93,102816686456970),(94,136901144289430),(95,71334740848004539675189385),(96,9298167906338033598497),(99,5111761502069282085085691826634816),(105,7932964730244871307328),(106,539789010548616072404778049552),(108,106692315775975040398090319),(111,6368958896100940945220405467365416),(112,1040449723973034098),(113,792729752825872427),(114,127242468005662085500534803),(115,66498742214450520209424524),(116,544759510679549846363074297994),(117,27506087995559712257204246),(118,8670983145520625279090),(119,12550291534),(120,75264487744113822135902359),(124,64987511238522682488291475),(125,794822795147933609558825754641),(126,864778000343957537),(128,8855085735304879136783),(130,8855419053355559501905),(132,64987621918987124745617555),(135,1558330689396105298),(136,139103321661585),(141,1384615),(142,131957033328807),(143,8855486620552029077654),(147,12987016787981637378080),(150,4685776424985132461145498953244786),(163,9298167939323516395550),(165,1139513521673158810),(166,309519165923766788373600247825),(168,102814673191026),(170,569518312461471699435135221875),(171,193),(176,13577853039091116417041),(178,8154429267762761384050),(179,309519165923789313519502458912),(181,123709487775768),(182,1139547610090528882),(187,10551947481160811274251),(189,1013431426891849943),(192,842266599344005234),(200,8080538682834816122944),(203,986391133402873970),(206,837756402579759239),(207,8486470661086043594866),(208,544759510679549846363074363538),(209,136901748523174),(211,1139547611030405301),(213,19647221536763092773609498),(214,10551803340134145040398),(216,703175635050066454381190127628),(217,1630361895557537869),(218,968391028141899890),(219,123709823811729),(220,986391134476689543),(221,139103322054813),(222,10551893430268634284049),(224,981902930294153331),(232,1008889885924794401),(237,67706930159792552986853409),(238,1008911880117485601),(239,11584848044704326213661),(241,9150620974240502358075),(243,940939013525403961419945697309),(244,12765583798203610259485),(246,864778000075456545),(247,76473745587108477607837810),(248,9298127373939239034905),(251,94905288935630121780789279),(256,10671480971),(261,5111721875293160009187239610023997),(263,554659706595276793534137548833),(264,161630893957126),(265,9335174018015335997554),(266,1892416),(267,29922832695026112912244742),(268,91819019944070),(269,11476983951),(270,98416089710726),(271,124804368777350),(275,14905419600110310195234),(276,92918531571846),(277,95117554827398),(278,99515601338502),(279,9298280537015010918515),(280,15089589791725851959306),(281,7969930294128740073505),(282,562081301574764766021884788850),(283,1135012671697158205),(284,5111707018196975146580953457221654),(285,194621209362531),(286,7969961800084342595720),(288,6457139642003507781767),(289,7932901688647523549322),(292,846779544820039794),(293,14362820694),(295,123709488234649),(296,75264635318065312367788238),(297,1121514518943989895),(298,9731956871),(299,900811744359817350),(300,5132066194593862289307869608345714),(303,41875550224953371713215537228148113440),(304,123314123386405015691821122),(305,118210990121095),(306,128103306305670),(307,10551893411576533925905),(309,986406525491798130),(310,1121520566660407410),(312,569518312498392242719450267763),(315,76473745650164368942637170),(316,1080987069696835665),(317,6899911042117552758898),(318,8855301933380123099169),(319,9298167922280885215325),(320,103366643507314),(321,1053944578930204810),(324,9187491979584224264337),(325,27506087995559712257204238),(326,4564076983260720467581598351704078),(327,309512515282083774287235506198),(329,15503605910),(330,968376186211197043),(332,118207634554944),(333,76473561092630749182853276),(336,1035926881885814899),(337,1017933376915988594),(338,126458870521952),(339,864778550166822976),(340,581901340000777810079152406642),(341,118208104464417),(342,76171477238713925323776114),(344,1013429227599626264),(345,1053960524197421170),(346,96768433111182),(353,126456320385082),(354,1368199),(355,810745251450986635),(356,75264118786712700137881800),(357,12550561906),(359,7018308004812538888719964559761467),(360,8892262983769162653838),(362,117269494288334069109948482),(363,123709823770777),(364,240186967199498103152342990870),(365,264946674421302465400494309390),(367,11585073224685896048666),(369,846779544417386610),(371,118209849499795),(372,12148170866),(374,1022419930287661190),(376,12550824050),(377,12013690994),(378,120410953375858),(379,837768498751094899),(380,15436898479),(382,9150553421901131235448),(384,1017933926738837618),(386,76472638710391065552306209),(387,134155586650226),(388,128150416794022560659816468),(391,124258908258418),(392,75264487699076176057335889),(393,972877035583225992),(395,12685058214),(397,70730241089731879131857010),(400,67706930105748257946779681),(410,7707909931336695836263705259753531),(412,102815814008966),(413,864778000343892001),(416,11806208973589243486237),(417,8855419042361449373723),(418,309519165923789306921090285597),(422,869296444452053127),(423,1080965626938466416),(424,8855301948774091194429),(425,15827815375332908326944),(426,1139547609016713330),(427,109412398870107956041179215),(430,571981194188769816107741872154),(431,87421711728779),(434,1008911880251736097),(436,1008911880251703329),(439,1139547610090717298),(441,9335133493865563725938),(447,19647110820264355939172366),(449,74961333780851549300654231),(450,64986219916900675764797586),(451,1035948325248549011),(452,134155586912370),(454,62870636635067122243977356),(455,986406530055766216),(456,9335174024612942643314),(457,1053963273782313099),(459,1012669107979486760398422941730),(462,8486470658337264525426),(463,869298643206906003),(464,136904298914000),(465,70730241089747271422132338),(466,827016490425324027076103684110),(467,7362824205291480153206371719323709),(468,34458075581661781965504552),(470,66801195282514881545879698),(471,9298023808194401697969),(472,7932964729695182004257),(473,75264487744117670493724786),(474,837770697506103411),(476,134154512908402),(477,9298240005718076661856),(478,9150621011632421322785),(482,41875550224951558102990071812973871160),(483,19647221500728248306376718),(484,34155069282441684479819793),(485,623997044287575774020696080499),(486,1080982118203474032),(487,126458199785502),(488,118208171581585),(489,18136064199188913963876374),(490,76473745587107379774406770),(491,2028456387322359838346022978994186),(492,103366643630194),(493,279803768244540444497489870862),(496,8265109706363475468384),(498,136355147202666),(499,123709487816849),(500,14228750536),(502,1017933921571094631),(504,9187514494833447780466),(505,131956093378672),(507,12027736550504451858438),(509,8486475169637500330190),(512,990912325082046578),(513,69521536658088626178605256),(515,986391134678147211),(519,103366643785875),(520,10671571091),(521,123709756498077),(523,139103322103961),(525,9150593972440189042721),(528,1135044009322422387),(529,1558361475654434842),(531,623988277804297955955510034580),(532,104576031409769848825667615),(533,923349533773119624),(534,65289669010057027776749704),(538,57491443542417847953778846112267059206),(539,86745961873338721238253594),(540,8043618172539877081231),(541,8302021240799134081227),(544,8302021227051413110817),(545,9298212975317508284491),(547,1121520016770629777),(549,579422134970316159343226077299),(551,326708294806515845435940535640251162910752),(554,76473745587108476802629746),(556,1135043461982658740),(557,136905574064281),(558,240188176272882659873069162527),(559,130306826453197),(561,14429864071),(565,227),(567,32644945174223510810738702),(569,106690101927969022292475927),(574,124808731189362),(575,8154447287659701821638),(576,7932928700348475007112),(580,8276094665860160089353458796740640),(582,16644522042),(584,139103322112157),(585,6936818031167041331340),(586,1139531116342124698),(587,981901281160478835),(589,123709286916303),(591,8117490716677812420753),(592,7933018772341022417032),(594,139104933027954),(596,117112149532786),(597,9298140911124588765262),(600,118211661160562),(601,626472622134709627167352127603),(603,139103322218696),(605,12470512451469814947858),(607,134704335839346),(609,16107659376),(610,136905641074802),(611,986406529451376754),(613,9298280537014675341427),(614,8080637785666051260531),(615,138552827412583),(616,119311441690777),(617,124258908332146),(618,9298276030116244635762),(619,12550758539),(620,3042601628723912698225827109928986),(622,123709622509772),(624,136903627522201),(625,1139547610761887858),(626,37782916774043986778521632),(627,102815478497394),(628,136903292002418),(630,34155069282443883503108113),(631,1008911880117420065),(632,8855365002463449587776),(633,9187491979034468393074),(635,75263639076759851607670918),(636,8043753311868605218931),(638,29319845736439718850330655),(639,29319661219454985995280398),(641,14362820723),(643,8855274878243026100282),(644,75264635363109005894017224),(645,76473745650166570851860680),(647,14362820711),(648,8855446079355061403737),(652,1139534964968824946),(657,8855148809891133005857),(658,69521204589669852747317382),(660,101165741269106),(661,124259109585010),(666,8523377665534265466995),(668,986407080079966322),(669,118761685409906),(678,837760800223543411),(682,75263971167721363864731762),(683,1139547610090455154),(686,100953275899579284265820174),(690,9298276030114566709362),(691,9298276030114096889970),(693,1121520016837714127),(695,986407080079450226),(696,1099002568590942322),(700,9298239943588489093232),(708,102816686334066),(712,134155586723954),(715,2515266406971510306941989988876316),(716,123709756219537),(717,103366643761266),(722,1139534962686836850),(727,986406526230118514),(730,8117274542246028517515),(731,1139547609687883890),(732,139103388999794),(733,123314123386405014953541657),(734,118208171499662),(735,8486367051903113371681),(736,136904365744242),(739,309512515282083774287235506190),(740,9335174021314005098704),(741,12986944727088460570656),(744,121510733349021),(745,207),(752,623997044287575753677247668339),(753,118211795427475),(754,16644751475),(755,15705358563),(756,15436791923),(757,16644882547),(758,9187446938089452626071),(759,126457662562382),(760,8080642265625910141042),(761,126456723038272),(762,139103053611165),(763,98968060395688),(764,123709286916241),(765,102816351092904),(769,124259243548786),(771,124259511984242),(772,950361787097858163),(773,9298276030114566299762),(774,76171477063035601873322098),(775,76471457961125669351022706),(776,986406526230093938),(777,124255217016946),(778,118207567044691),(779,3579078221848289452046),(780,990912328974811250),(782,8486484144393913065499),(784,102815746965618),(785,76473745587107379573063794),(786,13282196222757367775272),(787,37783396411922195417628704),(788,986407080079573106),(789,91270136619122),(790,1418702609883955260),(791,104579868404599722252656671),(792,126454307119132),(793,1080992019110232232),(794,34155733468823776722993184),(795,68010083947400695183999121),(796,123709756268701),(799,123709555286161),(800,123709555335325),(801,13355924648408021327914),(802,9335174029561080512725),(803,1445724207648178236),(804,8302030246898272804978),(808,1121520017106133149),(809,123709823328401),(810,138555109982332),(811,307042076882487431396084695084),(812,74957828291418468139728920),(813,10671571089),(814,1013428127752511641),(815,136904298856605),(816,123705595469969),(817,130307229155533),(818,98967590625448),(819,1013428127685329041),(820,986399382491603098),(821,123709890977992),(822,1080994218401956012),(823,1013431426757615773),(824,123709890822301),(833,123709554925713),(834,123709488234700),(836,10671480967),(839,136904298438801),(840,123709018439833),(879,1837534626316075094),(887,1020099166546597742856454406176),(911,14351864145614343323654),(913,14499438098204019736582),(914,14647012050793696149510),(915,846779546028163206),(916,14942159955973048975366),(917,15089733908562725388294),(918,15089887040847405711394),(920,3514655),(921,3547451),(922,309519165923766794971811274812),(925,3318029),(933,14462634676551925514246),(934,968370137823658123),(936,3449113),(940,3416349),(941,3514653),(943,3023135),(947,127008023134343),(948,3547423),(951,14499591248083033849922),(953,3187015),(956,1121523315238314134),(957,123616834470152191827386402),(958,264946977058590268120166260767),(959,4612172457219889520669),(961,827009236169938983353821290570),(963,3383611),(964,3416379),(966,3121467),(967,3350845),(973,3547457),(974,3285347),(976,3285357),(977,34458075464564892649193490),(980,15052993570294320398402),(981,1035908187906162790),(986,34156139261164601313984526),(988,3481935),(989,3514703),(991,282280555275775397087943393298),(1000,297140974714950986839901093940),(1003,3514715),(1006,702641815480746012),(1012,1116972981198831736),(1014,986406526565703814),(1017,10671562894),(1018,3383655),(1020,827009236169709322316370542671),(1022,3416427),(1026,8855419025868775497821),(1047,126458870571104),(1050,34156139261156903793066016),(1128,12349489287),(1130,837749804301860922),(1132,864771402066083904),(1133,24181431311140196295327758),(1136,2434136767347830231678982132613144),(1141,1008886590141939808),(1143,23879015370781403396653070),(1149,123615100291544634567647238),(1153,1135006073687965820),(1154,129360597014754399646646298),(1157,11806208973589042167833),(1161,981904030141407378),(1220,5801338663746843266007961497813024),(1224,76169411027718040785748122),(1271,12322934001327489499206),(1275,16644882646),(1276,3383583),(1279,102815008792718),(1281,126458468679770),(1282,10551947470165694996502),(1286,8264979067335235330075),(1289,8486484160886587252763),(1292,12550774955),(1296,29319845736440270149992480),(1302,15436791929),(1303,10551947470165694996494),(1306,1008911880251637793),(1308,118208171557006),(1309,1135043461982617785),(1311,29319698112943136232964110),(1317,231),(1318,3121505),(1319,118208171548814),(1320,118208171557017),(1321,106114214731921),(1322,10671571097),(1326,3514721),(1328,1445708812874547232),(1330,94018915721354),(1332,128658296430698),(1333,3383643),(1334,2892123),(1336,2580767),(1337,309519165923766794971609792538),(1338,1134987379708313724),(1345,8855491084563197567006),(1350,279806791223248854758038175773),(1351,127005539819670),(1353,3416445),(1356,14315123807345938333762),(1362,71633024136651145304473632),(1363,102816283877515),(1365,986391133402873998),(1366,120411020517523),(1367,82473171107974),(1372,120410952949907),(1373,3383631),(1376,3416411),(1377,9150449839109366169734),(1383,8486340029205837258813),(1387,10551974491763392094230),(1390,9335151511563212128460),(1393,8486340030308973068315),(1396,3481969),(1398,1135030266030686301),(1401,102816753819802),(1403,19647258443769736931311642),(1404,104576695564619044209549341),(1409,76170407025783484955279484),(1411,14020088508102268911676),(1412,8486470663288824971407),(1413,8486470663288824971398),(1416,98416425255046),(1424,1116998273120706712),(1426,309519165923708233881460408337),(1430,9187577558973267247304),(1434,702645114417717281),(1439,87421510361227),(1441,15101264077),(1446,15101296841),(1447,309519165923712737481087778833),(1449,34156139369260889183739936),(1455,118211594494102),(1459,120410617782426),(1463,264946977058585753522872246294),(1466,1292566082363932698),(1467,1121520016703504534),(1475,104576031414278396255133725),(1477,29319698112917294823981078),(1478,29319698112917294823981070),(1480,15348200029416728420384),(1482,968361341193633816),(1483,1040449725517127830),(1484,104576695564622343550132250),(1488,13577312604388663763017),(1492,136354878718048),(1493,13577312604388730871887),(1496,136355549855856),(1500,828758549375107210),(1501,34155069322960336895287313),(1507,1135043461982617789),(1508,235),(1512,12322934001327489499150),(1517,14429708442),(1520,24181431311140196295327761),(1521,118761685827737),(1522,986391134678106271),(1524,65289927295974515405848711),(1525,1035941177416278200),(1526,96217938993287),(1528,1121520017039089872),(1529,708171221535739103332985470998),(1531,1892519),(1540,75264635291046463315312792),(1541,27808651527870649867649046),(1551,9150598488137800417432),(1552,10671538315),(1553,34155069322960886986653713),(1554,97868280176775),(1559,123708816728209),(1562,864778549428609088),(1564,995415378779332754),(1566,7969961829224621981831),(1567,833262149740863630),(1569,1135030815786868892),(1574,19647258430245742634549270),(1575,34156139369251542462447686),(1579,455589439917763151975300726815),(1581,972870438513459345),(1582,29319845686869884500394006),(1588,12322906976431257542726),(1590,12322906976431257542670),(1591,34155991687204313848217632),(1593,118211594018951),(1597,7383693401798483610300883088785451),(1598,118208171581587),(1600,12349333651),(1606,972895731106177177),(1608,968370137823658119),(1610,102816350814342),(1612,968361340858089606),(1618,37782916796570231252451357),(1621,118209446797447),(1624,9298172442927037055132),(1627,11806479192865622130720),(1630,11806479192865622065184),(1634,9187577558973266985127),(1635,990912328102027403),(1637,12987016787981905813536),(1638,7969898747490334834833),(1640,44131105699797613446176793),(1645,8043694749126906568850),(1649,134704335896755),(1650,1080981022584717456),(1654,8597218685024632193230),(1658,123709823836313),(1662,1008925627905581208),(1665,117570471193471488694116358),(1669,8486470661086043488339),(1670,8855279415932480438384),(1672,309519165923789306371401580573),(1673,10671595667),(1677,9187577558970179903638),(1678,8486150854381987700785),(1688,37783211917454912755327005),(1689,138553901154425),(1691,1139540463198101692),(1700,15705333935),(1701,136903225057464),(1711,127005942497455),(1716,1139513522210095258),(1718,101164868780166),(1723,101167217819795),(1726,241),(1728,8265123242997524987979),(1729,954879131560116373),(1730,1008905284121591904),(1734,138553901891708),(1735,1035926881885814886),(1745,136354878455872),(1746,9298239962829606625341),(1748,111234162421339913628229664),(1749,8855419025868774957083),(1750,123315045737123898500644930),(1756,87421711687819),(1764,10671497359),(1768,69291121041790809157195973726378098714),(1770,309514329630138465305336471574),(1772,12765583798204147130397),(1778,8080633257327412322444),(1781,6789217056979600720008),(1782,37782510941182860168790047),(1785,2031830),(1786,10671595659),(1789,1053967118582825098),(1792,8855491110951476633678),(1794,810742502202245148),(1796,136354878177310),(1807,8043618171438351753274),(1813,136355549724784),(1814,8855139800492855271457),(1822,8486470663288825249942),(1826,9298140900131283918875),(1828,136354878406714),(1829,124808999395466),(1830,12765561280206010277919),(1833,136355548913776),(1834,131956831314032),(1838,74961665925842512922214550),(1842,136354878570574),(1844,128658297241706),(1848,131956832125040),(1849,126458199769116),(1851,10671497351),(1853,118208171491473),(1854,136354878668890),(1861,8855148809893817745441),(1866,10671538321),(1869,63475689917244338323857497),(1870,34458075464564892649193495),(1873,104879849167558158858846234),(1874,104876713198547078530416663)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2456446 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf041df824d01bd 0x77a06fc79b0e66 0x19c21fccad714e2 0x31b44eb43ff8aa2) (w 0x3a6c26c440d92f2 0x229449a8805040e 0x27840ab8351129e 0x26bc32e8e2a840f)) (q (w 0x5f407980bd040e 0x10440b180f51a1a 0x2f6090800907e6 0x1732079c2470c55) (w 0x32da090c8051c5a 0x39520bec58114c2 0x19e415942078cfa 0x19f47388207048f))) (q (q (w 0x26bc2888120840f 0x3ce07980188567 0x10464c68e710db6 0x16941ac443d98fa) (w 0x18546ec44498aae 0x267c4d782b30242 0x2a451c4121914a 0x145c72a80f506ba)) (q (w 0x81c00680090a76 0x7fc0b7835b06a2 0x220c4528157129e 0x2f421e8133133e) (w 0x394c07940a987e6 0x484054853f1762 0xd4448287d714ba 0x253c0ff816f06b6)))) (q (q (q (w 0x267c44188a502ae 0xfcc05e843d0266 0x2a60998e950822 0x1044054804d1269) (w 0x12c42a085168153 0xb5a05ec98d024a 0x137471540f387fe 0x4862ed84990ad6)) (q (w 0xe0419b81191899 0x19bc4f189e1131a 0x7cc09085b30ca2 0xd0c49a8157129e) (w 0x2a4463847101de 0x38aa090c64107e6 0x10320b7c3e70d1e 0x197c103c6770906))) (q (q (w 0xace4cf8e2b1ce2 0x19240cf82070bb5 0x1d943dc82b3079a 0x5bc42f807d037a) (w 0x4844bc82cb0686 0x231c1f9899f001a 0x220c0ab894f0152 0x25e407986408243)) (q (w 0x24d442f85c700fa 0xfcc4cf82cb0cc2 0x55c4a780a9118e 0x95a079c9e30242) (w 0x56419486610aa2 0x41c179800902ba 0x33341f441598246 0x3d4254808b0c6e))))) (q (q (q (q (w 0x41c054827d0772 0x16cc1d587188117 0xbcc0ab808b01e6 0x5641a7832f0246) (w 0x1cc074408b8242 0x105c2d981bb0756 0xfcc006804f0922 0x13d42ec404f8152)) (q (w 0x22c19e8a3b08b2 0x4840ac834f009e 0x13e09081590696 0x3952039c35d0031) (w 0x394a027c04f1496 0xd7472a408b8a7e 0xf3426189350032 0xfcc4638dab001a))) (q (q (w 0x13c6d280a90a46 0x2782074c157129e 0x1acc2bc888308b6 0x12d46058d310232) (w 0x278c2c680e9131a 0x231c6d588a5133e 0x55c4a7852307e6 0x2632074c0a9009e)) (q (w 0x3952045c6db0116 0x26341f984b70a6a 0x22c2ec80e90db6 0x13ec2a98e2a8117) (w 0xdc1c889e281d3 0xbc0748e2b1ce2 0x229405483f3133e 0x22c05e84fb009e)))) (q (q (q (w 0x31ec321403782ae 0x5dc11840bd8866 0x200c3b480e983aa 0x1e743d0823b017a) (w 0xd5205ec7c10f8a 0x12ec27d8e2b05e6 0x161c2c584af017a 0x2be45c3856913c6)) (q (w 0x36ac45288f5019e 0x13c7458883118e 0x275c21985fd0152 0xfcc4cf808b0cee) (w 0xbcc14940bd92f2 0x1f643b481d50226 0xfcc4638dab017a 0x2a40278e8b0116))) (q (q (w 0x67a05ece71009f 0x13c05e80cf826e 0xde2e9808b006e 0x1ca2027c0350e49) (w 0xd4395408b806a 0x3ce01a8596817b 0x1ea2090c0351531 0xd43b74123806a)) (q (w 0x57601a871e82b3 0x1f420b7c0350e45 0xd447d41bb806a 0x81e01a8dac837b) (w 0x195a11dc0351a05 0xd42dd4257806a 0xa4e01a88e084fb 0x1222130c03504c1)))))) (q (q (q (q (q (w 0xd405242b3806a 0xb5601a82d4814b 0x188201ac03500c1 0xd6c12540618302) (w 0xb5e0e782aa8303 0x30e20e8c5c503a1 0x55c15342f3875a 0x7be0ab81ee854f)) (q (w 0x2b0a194c1571d35 0xc0c0434f82ae 0x26610280988007 0x173c3f5876917e5) (w 0x222405a89548303 0x7d40fd80c110ca 0x7d64da88cd03f2 0x302102c2f50ae9))) (q (q (w 0x145c53a8541030e 0x7c4444805518e6 0xbd42d780551606 0xec215426b84d6) (w 0x61c432861914ea 0x26d406081f90ba2 0x18a45af84d10a82 0x233417a826b0b5e)) (q (w 0x37aa135c1f11112 0xb4c1668903069a 0x255401d80710186 0x3040fc81fb10ca) (w 0x2d0a166c8cd136a 0xfa416682d38a82 0x22240da8a7504c6 0x294c1cf42cd83e2)))) (q (q (q (w 0x13521a6c107039a 0x2e5c33c83518bce 0x2554038834d000a 0x3040fc81fb10ca) (w 0xfa42a08547136a 0xd362588b5f0a2e 0x22240da88cd059a 0x2332166c26b03e2)) (q (w 0x7c444481b5069a 0x7e412a8864836b 0x29d40138541136a 0x222413582cd036a) (w 0x22220dac8cd03e2 0x7d60fa81f105a6 0x1a4205ac0b50181 0x2d60fa80b50cce))) (q (q (w 0x20c0fd86831369 0x134446680b512aa 0x20e0fa81f11112 0x106411e84970a29) (w 0x167c33885ad084a 0x22ac4da85d90d22 0x20c43281eb03f2 0x7d40f8888909a2)) (q (w 0x1d9a041c8cd036a 0x1cb205ac5e708fa 0x48c3cd82bb1216 0x18041f787eb18de) (w 0x288431a81270afa 0x26d428f820d0916 0x19d44f18509165a 0x1b544f489011392))))) (q (q (q (q (w 0xa144d2844313aa 0xbd425f83dd089a 0x94c44485f7095e 0xfc41a583490aaa) (w 0xcbc4ea86d513d2 0xba405a832b0cfe 0x55c655824512aa 0x4fc340897f1276)) (q (w 0x6d600c80c18cf6 0xbc4193827b0031 0x38409641eb80c2 0x179c1ec8249031a) (w 0x159c4818275052e 0x7ac1a5833d068e 0x7cc017888900c2 0x55c4aa82f1039e))) (q (q (w 0x15946a48018805f 0xc3a070cbc91276 0x19ec2f384430846 0x101c3b089a51582) (w 0x2dc0b18a7503aa 0x357c089827b0c42 0x641788589064e 0x26942218422816f)) (q (w 0x264c122831b1616 0x46453584e7151e 0xefc62687930226 0xdc4310837902c6) (w 0x240c444826f1792 0x38419f834b0692 0xd6c23880b7065e 0x640ab895505e2)))) (q (q (q (w 0x1bdc28d40b781de 0x37ec01685910546 0x5440c9818f14ea 0x2f2405b88cd09ce) (w 0x2642016c35b01c2 0xb8c53a83990326 0xbc40ab81330272 0x4640cb802c8233)) (q (w 0x38419f83491206 0xb605b88cd06b6 0x14a42c48aa714e9 0x2dc466802d01c3) (w 0xbc4070402d85e2 0x2de016802f119a 0x299402b89ff1321 0xbc41bb815115e6))) (q (q (w 0xb401788cd02ae 0x4e40f24057816e 0x64c0c78a75004a 0xb401788cd00ae) (w 0x64c0bf8236805b 0x275409e84ce805f 0x15e04b81e50cfe 0x25e12682870f45)) (q (w 0x2de0998247033d 0x38646681fb12a9 0x2d4a08cc48b0141 0x1054010412d8c9a) (w 0xf041e1812705fe 0xe2a010c7930fbe 0x9f401a878f0446 0x54608b85810afe))))))) (q (q (q (q (q (q (w 0xfdc21887730241 0x1f7c55d847908ee 0xefc15c81510b9e 0x76408b81490786) (w 0x1e6c3b48177145e 0x122c30b85310a5a 0x189412b8baa82a3 0x820c6c2bb0572)) (q (w 0xf04346868b0522 0x27e40008793031a 0x1dcc3fb81d707ee 0x4840ac85810ac2) (w 0x11dc63685cb0b9e 0x1ef43f5881708f2 0x122c298852d02a2 0x31a412b868a8003))) (q (q (w 0xe2a0a8c7bd102e 0xf0c1988149140a 0x5443cd87690782 0x1a343af81d482a3) (w 0x8c405e862502e6 0xfdc0a88221044a 0x5643b9878f0fee 0x160c2bf82d504fa)) (q (w 0x122c298852d0b02 0x546000808100fe 0x5662e78a6d0869 0x39607f80e50ec5) (w 0x3fe1d2810508f1 0x5ce4a181791245 0x2814040816f0e95 0x28d20b7c177145e)))) (q (q (q (w 0xc4a0c6c2c1057e 0xee20c7c12f0076 0x21ea0c9c3150616 0x19bc073419782d6) (w 0x70432440e78a6e 0x4bc01e419f8ce2 0x63400c403d8a8a 0x7ae21f8668831b)) (q (w 0x18a417a845f09a1 0x7ce0958e9483e3 0x7d606584670185 0x4ec0fcc68903c9) (w 0x212c0fe88928277 0x95406241fb966a 0xff421641fd80e2 0x1c403783e90016))) (q (q (w 0x2fa42ee8a348443 0x55c119813b02ae 0x55c11942238276 0x6fc01e42258276) (w 0x88201ec5df0ce2 0x63c0af815b021a 0x4bc01e8a350076 0x4ec0ab8223044a)) (q (w 0xf42ee8364807b 0x26aa01ec13b02ae 0xec0fe41bf8b7e 0x15042688365146a) (w 0xf601e813b02ae 0x3f40fec3e703d9 0x55c01e83690443 0x19c42ec403d8276))))) (q (q (q (q (w 0x7b451a833b0a82 0xf4212813b02ae 0xda41f380fc8447 0x55c111803b044b) (w 0x55c110403b8276 0xbcc61e42238276 0x126c2ec859f0ce2 0x56c01e8009021a)) (q (w 0xec1118541025e 0xf401985d8807b 0x4bc2a0831302b6 0x2601d80090446) (w 0x57c12d818d0015 0x98c1f481f5031e 0x4bc0ad810d004e 0x28d41b283690076))) (q (q (w 0x2e09d800902ae 0x106c36a8a4b037d 0xda400580278a8e 0x2609d81570012) (w 0x2e26481870ae5 0x240058cc703b5 0x1de2005c15706ca 0x1b6420d81bf0262)) (q (w 0x174c0c581650da6 0xda400481db0ba2 0xce005815706ca 0x41c2e884d11999) (w 0x169c019803b824a 0x28d41b283690016 0xc14041400b82ae 0x3409284c9030e)))) (q (q (q (w 0x360ab836506d2 0x62019c0e11369 0x104061803d858e 0x10fc085810d07d2) (w 0x16a4032805d00b2 0x24006803303b6 0x55c51a836506d2 0x42c1d7400d8016)) (q (w 0xce03285b50392 0x314061841908fe 0x379426883e90082 0xda40328059087e) (w 0x1c1c0ab8a3506ca 0xee2d3803a80bb 0xec0e3830d084d 0x76c08384c901f2))) (q (q (w 0xd941b4800900ba 0xee3838157146a 0xec0c5818703b5 0x55c1b2800b001a) (w 0x167c67a400b8012 0x2c0ab81fd0016 0x340ab8440801b 0x2e5474a400b8016)) (q (w 0x1f7410181ff0026 0x2f6c0ca81830322 0x2c55c800902ae 0x7740f984ee8017) (w 0xee1f0800d82ae 0x79463e809d0031 0x34a02ec00d02ae 0x1740ab812b03a2)))))) (q (q (q (q (q (w 0xee0068df50076 0x314064825d0089 0x1765af83e8808b 0x55c0048c7d0641) (w 0x36006803b1bea 0xee320819f0bb1 0x7ec0b5408389ba 0x5fc03680e6813b)) (q (w 0x334446c406d8a82 0x177c2a082b100da 0x240ab85b118fa 0x15040fd82b080db) (w 0x55c04e40e182ae 0x38607085dc813b 0x1b6070806d0d09 0x15045288043149d))) (q (q (w 0x8a41048075172a 0x55c46c8013045a 0x1b46fa8c7d0012 0x69407a865c8027) (w 0x4ac52781e100aa 0x340058013013a 0x32342608e7a8027 0x15042ee85410bf2)) (q (w 0x1b4c32485da8087 0x34c17e81ff0fba 0x5ac0048157026a 0x10c2ee8e950a7e) (w 0x1374230804480db 0xac2ee80090a7a 0xae021806d0126 0x8a40ff86831c09)))) (q (q (q (w 0x55c46c822d0456 0x5ac6e485bd0012 0x10c01584a309ba 0x1762015c013001a) (w 0x1374253867f0806 0x3400980190946 0x137403480448087 0x2412785dd0a7a)) (q (w 0x12740214069810a 0x34009802b00d2 0x341f382aa801b 0x1504005803a8027) (w 0x3400981ed0676 0x292c202401382ae 0xda2015c4190012 0x4c013c157004e))) (q (q (w 0xda40158be3001a 0x4e0ab800d0026 0x4a015c6d9037d 0x93c51a40138ba6) (w 0x177201dc15703da 0x55c00683bd0026 0x1a625885168087 0x55c02185410779)) (q (w 0x55c01d8225001a 0x33201dc013001a 0x1940858153007a 0x18cc1a587028087) (w 0xfc020800f05a2 0xd941b480890122 0x494034406d946a 0x1400a806d03b6))))) (q (q (q (q (w 0xe841b485470012 0x19cc1e5406982ae 0x151c1b280ad0bea 0x1a40ab83a106d2) (w 0x1284098815480db 0x1b405583dd0082 0x28d41b2800900d2 0x55c1d083690a8e)) (q (w 0xfa407a849e80d3 0x49408385e30a2e 0x55c1d0802a80db 0xae00680130076) (w 0xa7c08680bf07d1 0xcc00781cd19b6 0x32401f8041075e 0x76c10780650122))) (q (q (w 0x10651a836506d2 0x1b6092839d00d9 0x16d41d784390191 0xca044c0650342) (w 0x107c06680c50872 0x224021851b080a 0x1b40ed804100ca 0x1a401580b9002a)) (q (w 0x28d41b2800b0012 0x4c1d083690a8e 0x2e01d8157001a 0xd2c381811d0a99) (w 0x2a006c13117c6 0xe540e1400b9496 0x9cc1ba40138216 0xe6424981db0312)))) (q (q (q (w 0xda4005800900de 0x560ab8a3506ca 0x28d4013813118b5 0xd940c48013001e) (w 0x54005815706d2 0x120412d8038804f 0x4c0e28011007e 0x76c0c28125020e)) (q (w 0xda40058009004e 0x540ab8a3506ca 0x4417581088027 0x41c666803f07d2) (w 0x13442508185024a 0x4c032807103b6 0xda41b28a35002a 0x26005800902ae))) (q (q (w 0x55c00481430441 0x561f380088027 0x55c00a82d71165 0x9e2098082802b) (w 0xcec2a085dd1686 0x240098075002a 0xaaa009c1570016 0x15042ee8b43004e)) (q (w 0x2400581570762 0x26005804d0026 0x2e28f83eb0a35 0x1ea009c37d0781) (w 0x6200ac2350732 0x28344ca40279772 0xce36e81be8057 0x24ca01cc3eb11dd)))))))) (q (q (q (q (q (q (q (w 0x1a3201dc92d1732 0x48a010c48b0042 0x14bc3778c4d072e 0x27e42be857f0dda) (w 0x5e45028c5d1716 0xdec3dc8308807f 0x36c068877b13de 0x31bc0b7812307d6)) (q (w 0x1bb4299852f0a36 0x44c28f86e90dca 0x11742bf857d007e 0x18bc28e403f8916) (w 0x18d43ef83eb14d6 0x173a01fc03f024e 0xaca020c4850b26 0x104198872d04fa))) (q (q (w 0xf0a021c6590083 0xaf41bf80990f32 0x2034010406580fa 0xe3a009c7930026) (w 0x860c5857503d6 0xe4c10e821f0601 0x1a617a85a90802 0x1862036c5410c51)) (q (w 0xa5404f406f8876 0x26c42d40718032 0x6cc327868680f7 0x22632383be8107) (w 0x307a048ca4b0bd5 0x4441f385f9169a 0x5e473e40938b66 0x26e525848d0133)))) (q (q (q (w 0x22a42d4820513ed 0x2760b4816313d2 0xbd44ea849515c5 0x2740b18a2d0daa) (w 0x292c0e7809b091a 0x4fc03b409b8122 0x232055c5af013b 0x27dc0e780190cf6)) (q (w 0x2b624680911496 0x26ac43f811110b5 0x35c19b814e817f 0x1efc05f81130a3e) (w 0x121c3a8851d0a26 0x136c1f5840b0916 0x23bc46d8763095e 0x13ec0eb80af0516))) (q (q (w 0x2be2198c23136e 0x26ac04e8329024d 0xb740ef88a107ce 0x1f7c21484af061e) (w 0x1d844fc87891582 0x10cc27d803e813b 0x10a40d884ba807f 0x9a43ad87d700c6)) (q (w 0x6ac482844d0e72 0x78c26e87c5009e 0xcdc07481151142 0x2fc04985f90bae) (w 0x754089803f1356 0x2bc03f8081013a 0x266c2198c2310b6 0x39941f289b711da))))) (q (q (q (q (w 0x1427d86d51762 0x292c5e485e70a32 0x26c24680ad1afa 0x174c52589f70122) (w 0x12ec05e87c4807f 0x2b401f8d32809f 0x23400c403f9496 0xe428e408d839e)) (q (w 0x1a430c813f085e 0x1e240ef88a10b52 0xb7417a81d70ec2 0x397201cc5e70602) (w 0x1ec38d813f03e2 0x22841bc85a900d2 0x146417a81df06c2 0x1a62f3830105ba))) (q (q (w 0x67461781271355 0x18a4585805d0a3e 0x29740ea81130b5e 0x216c034878b0e62) (w 0x23436a803900fa 0x39945e485e70a32 0xbd46be8bb1039e 0x87201cc5d313ee)) (q (w 0x195202ec30f0726 0x244525848d0072 0x25a01cc03f0136 0xd8c65b8cbd01b6) (w 0x27e43c4879303ee 0xfe0bc83810ec2 0x1a61c08627105d 0x1dfc42d83e71141)))) (q (q (q (w 0x19d45d8864d09da 0x266c1c084330032 0x174c732407b8daa 0x1b544cd806900f6) (w 0x123404c83e5011a 0x2445e480391496 0x62034ca4b13ee 0x235203dc2ad05f2)) (q (w 0x131c1c3813f088a 0x11141a8408d8b5e 0x24e45487e90b46 0x2b8c4d585d30c91) (w 0x4fc04980ab0daa 0x18442d784c7040a 0x5a44fb816305ea 0x1a404887071496))) (q (q (w 0x24e01c848d039e 0xbec12682870085 0x1e4c3ef8361197a 0xf4c3b089f90f12) (w 0x27141c081d5189a 0x1ec585404391fa 0x1c1c23880430226 0x174c4be404385ea)) (q (w 0x15ec38640438086 0xee42f386b301da 0x2a4c1b082dd0602 0x38f204bc2f50f12) (w 0x1bc4be409988e2 0x44c314817b0132 0x1d8465b81d5065e 0x10c4d980970f2a)))))) (q (q (q (q (q (w 0x1da021c2f50702 0x65a037c2f500f6 0x75419b811300da 0x25c3ca8761196e) (w 0x1c1c36a806f1356 0x24c4fb80430702 0xe40488a4b091a 0x2940eb403980d2)) (q (w 0xbd45af82a88087 0x292c01c8da280d3 0xe40048df28073 0x1b600489f68073) (w 0x1dec25c82e101c9 0x48c01a815d01d2 0x5640a8857f05aa 0x4296807f0102))) (q (q (w 0x141c49340018a62 0x173c526833480df 0x24619f82e680f7 0x1012049c6d91335) (w 0xd428d82930812 0x332c2398dd4812f 0x44c68540998916 0x27e45358a050852)) (q (w 0x101432284f88137 0x147c00082930812 0x15fc04d87df024e 0x122c219845d0afa) (w 0x395453489b711da 0x5e427d86e10db2 0x10cc2c0845c8003 0x29a400089d50916)))) (q (q (q (w 0xe416186d91caa 0x2f2400c82950bde 0x292c2f48d7d1496 0x762000ca4b0126) (w 0x2aec3f587690aba 0x37b46c640938fbe 0x8fc286832a813b 0x2e422a836f0692)) (q (w 0x173c2ff80d8814b 0x29449d8581025a 0x1b7400c824b000a 0x249c49a806f1266) (w 0x2ae2f3826d1262 0x1d9425787b90f05 0x25a056ca050472 0x49c28f80ad0226))) (q (q (w 0x272427d809b0fbe 0x1fc04080c11202 0x117446d857d0afe 0x277422189e30916) (w 0x3a945b7409782f2 0x5e40e789d7059e 0x25c1c085810132 0x179c13686e1014a)) (q (w 0x6400280ab02f2 0x281474e81f6812f 0x1e6c3b48733196e 0x139441d82bb0572) (w 0x12ac1c08e01160e 0x25dc4bc897112fe 0x26e05280188133 0x9b400280970132))))) (q (q (q (q (w 0x2e204bc0ab0bce 0x13f42bd809d07aa 0x179c05580970496 0x35f401c8a4b1792) (w 0xc0c0dd40978002 0x1e4c3858da9196e 0x1d944fc8a9315d2 0xe040ec80930ec2)) (q (w 0x1fd431d86048133 0x313c40b880d01be 0x187c1f78ba10422 0x8ec04581210eee) (w 0x5d441a82b90576 0x36a4149408b82e2 0x264049880d022e 0x3fc053851f1576))) (q (q (w 0x26627d808107ea 0x1f7c098804110f1 0x75462689f9086e 0x1061c0899711ca) (w 0xa4c1a5840917d5 0x147c01a851b10f2 0x75c52e807f024e 0x1040898437120a)) (q (w 0xaec15c80990116 0x19342c9858f106a 0x2944d2838100f6 0x24ac37084fb000a) (w 0x4144b6899f0032 0x26744cd88e5132e 0xe45e485e704da 0x35f400080971406)))) (q (q (q (w 0xaec1d440019496 0x9a43c48c5703ee 0xf4c0758761065e 0xd61c08a05051e) (w 0x20421480dd009d 0x241451781770fae 0x161401a8113007e 0x2944da838114e6)) (q (w 0x1427d89a711d2 0x9b46c0899512de 0x35f44d780190a1e 0x2f242f389ad054a) (w 0x449689ab0056 0x10a000ca4b0072 0x26dc47688a115c6 0x1654450402b839e))) (q (q (w 0x2dd40eb403f8056 0x15ec2d4802a8083 0x24c2a180208087 0x10c2458ccb0056) (w 0x9f43c980948057 0x6b40208b8d13f2 0x113456788a115c6 0x26dc0e7850b0042)) (q (w 0x85a020c04311da 0xaec15c869f0612 0x45c0a4814506f2 0x72c3da846f0f72) (w 0x14c22b8bd107b6 0x2b8c2bb80f3085e 0x73c0b1816902e2 0x122c36c89b70abe))))))) (q (q (q (q (q (q (w 0x1dea027c4df008e 0x4c09180f305be 0x1d844fc84510f12 0x137c02781d711b6) (w 0x2b7404986b3024e 0x1041ee84090a86 0x21fc6c180430056 0x28417b84bd09c2)) (q (w 0x157c3708707034e 0x395424588ed136e 0xa543d5867b14d2 0x150c049402b8db2) (w 0x122c2bd85d11996 0x1adc19880888083 0x81c006877b10fe 0x8601084090a86))) (q (q (w 0xfc41a804102ce 0xac4ea83810c9a 0x395424588ed136e 0xa543d5867b14d2) (w 0x602015c3870db2 0x332c5678ae308e6 0xfe245857b0b52 0x19a020c3490769)) (q (w 0xbdc163800f09c2 0x1b6414a87ab034e 0x15ec010400f8082 0xd140b388351142) (w 0x3c4ea83810c9a 0xac03c807d10b6 0xa543d5867b14d2 0x41c382c30072)))) (q (q (q (w 0x122c36c88ed136e 0x646be8a4b1caa 0x292c2f78a4b0bd2 0x8617c836e801f) (w 0xfec163841f0195 0x13dc1d183e90a72 0x16bc0468b67027e 0xbd427483f1019e)) (q (w 0x147c2b7805c8057 0xbd462e8b8b0af6 0x44c2aa8e3c8087 0x13e33d85e70086) (w 0x1f4424802b02c6 0xbd4067811900f2 0x24d403786dd0496 0xe433a81cf1262))) (q (q (w 0x2040de804e8057 0x273c36f848b0232 0x13ec33a86e111da 0xc02027c2f5019e) (w 0x174433d85e70bda 0x15d42d78b670b86 0x14e17a802107e2 0xfe4021848b1149)) (q (w 0x2c2c1f681130316 0xc0416e816305ea 0x1bdc71e40438bce 0x15c4021856f027e) (w 0x13c029867b0bce 0xe433a82f5019e 0x4525800f0056 0x33f413b838c8087))))) (q (q (q (q (w 0x2b7422a846d08ca 0xfc38a85e70172 0x19d425281a70cf6 0x58c3168360807f) (w 0xe242ba82dd0d66 0x98416c404f861e 0x5c40e981bd07ae 0xd8202ec07f0102)) (q (w 0x1d843bd878905f6 0x2e2c0ea8c4d04c2 0x14041a9890480cf 0x12bc02e80670226) (w 0x15ec2c78593009e 0x27343268167106a 0x36341c0867b0bce 0x1e403e885b007e))) (q (q (w 0x122c4db88ed09fe 0x10c1258e710dba 0x19d452581cf0056 0x6401c8001001e) (w 0x129410982508057 0x14c00c403f85ea 0xd82029c1630087 0xb742bd870d0f1a)) (q (w 0x15c4187804f0d66 0x25fc17a85e71c02 0xe040298bc9007e 0xe46be803f12fe) (w 0xac4ba850f124e 0x3e0008a4b001e 0xae0078a4b0549 0x2c44191808701c5)))) (q (q (q (w 0x38f442a80df027e 0xcbc15b82bd0572 0x1c2c04484e51076 0xc0402786b30af6) (w 0x19ec2f383bb0ae2 0xe0417a89af134e 0x64496803f136a 0x26ac6be850f1496)) (q (w 0xe4007802b1496 0xabc00c40018002 0xae6128018801f 0x62029cbed0031) (w 0x346c00c405d987e 0x1be3a6801880cf 0x6203dc7270031 0x101c00c407f8486))) (q (q (w 0x21e0dc80188103 0x62044cc910031 0xe1400c408b8c1e 0x24e0518018811b) (w 0x6200ac0150031 0x82c00c40958482 0x15e02b8018812f 0x62020c0410031)) (q (w 0xa5400c40218042 0x76004801c8033 0x10841e540998dba 0x27629f83a10bb2) (w 0x196a050c6db0039 0x110c5f040a38306 0x3914466897f10ca 0xe470440a5919a)))))) (q (q (q (q (q (w 0x2ae00485e8814f 0x2272053c157014d 0x2b604788eb1b72 0x2e2057c1570be5) (w 0x17a05cc9131872 0x854057405f8696 0x1b6452588c2815f 0x2bc2e981570002)) (q (w 0x5cc16d8942817b 0x2fe0ab85d3127e 0x92c01f80050135 0x252c2e985b90dba) (w 0xcaa01fc157042a 0x236414c82c50aaa 0xe417a80430316 0x55c0008215019e))) (q (q (w 0x18043be40438ba6 0x10c4a18581025a 0x255412f86dd0496 0x8544a585e7007e) (w 0x24fc4a2894d09e2 0xe40008923129e 0x2f42e98bc902ae 0x45258e088003)) (q (w 0x26c2b88004807f 0x292c23581a7079e 0x1cc2f34043894a 0xe4c02781631c96) (w 0x13e1c082f5040a 0x51c0278a4b079d 0x2a0c1c081670af6 0x231401f8043119a)))) (q (q (q (w 0x22cc45b88c7117a 0x2f240ab80011162 0x1c2000c0bd0ba6 0x4a01fc5e51496) (w 0x18c455d83d11a3a 0x4e54688ed18d2 0x1e4009800b147d 0x55421980f51472)) (q (w 0x2e09e8b0b1336 0x4f41c387ed0119 0x29a400589308027 0x372413c85ef0db2) (w 0x4c0aa80f51472 0x1b840578b0b0c12 0x642e98bc9007e 0x2e5258001027a))) (q (q (w 0x140a01fc1291d29 0x4c0aa400b8016 0x6409e854d17ee 0x2a428180138ba6) (w 0x4a005c0010016 0x400585030126 0x33c61a81e48017 0x55c09e85d3042a)) (q (w 0x252c287800b0002 0x172021c157042a 0x13e59083590506 0x118c01382e900a6) (w 0x27c00386891792 0x14e5258157016e 0x2f240d385e70135 0x2f2405a846280bb))))) (q (q (q (q (w 0xbd471e8b0b0aaa 0x12bc087806e80e3 0x1ce09e8b0b155e 0x2245e481630075) (w 0x332c3ef8a6b00e6 0x249c49d892b0b02 0x25b201dc0b70ba6 0x1f5c52e80731996)) (q (w 0xbc0b18aed120a 0x55c557806f06be 0x2bda017c13d0ba6 0x58c16e8381065e) (w 0x22423181b5004e 0x17401d802f000e 0x174c05b8071000a 0x2c029813d0086))) (q (q (w 0x27dc017ca4b0002 0x15b40f0403b9496 0x1294033834908aa 0x964604845480cf) (w 0x2e40338129063e 0x842f3830701ee 0x19e5e484a5034e 0x2d3c73980a310b5)) (q (w 0x25d4326848b194a 0x1b747348d8d1262 0x19c12580430ba6 0x4005802f0076) (w 0x16040b3406f9792 0x280c49889750702 0x1bc36e8e691b1a 0x92c02185d31792)))) (q (q (q (w 0x2c017803b00ce 0x38aa017ca4b0002 0x4017800b00a6 0x29ac00380728077) (w 0x173c19787df004e 0x7a2021c58102fa 0x28e445281631d46 0x10c13c8dc907a2)) (q (w 0x17421989e30702 0x4f40388005133e 0x253c73889790152 0x2c000893502ae) (w 0x2f244eb85d30076 0x26aa017ca4b005e 0x113a01dc02f0a1e 0x36043bf889d07a2))) (q (q (w 0x26d45e489ad0776 0x26bc002899500ba 0x10c09e80708087 0x25144968ba90076) (w 0xbc00085d302ae 0x4a000ca4b0016 0x132a005c5d3070e 0x12f420284190b92)) (q (w 0x14fc5bb811f0a36 0x18c08181ae805f 0x1a7c04184090246 0xd8439d861b0c66) (w 0x2ba4113872d0e06 0xccc3ac87890ffa 0x1d94134832f0662 0x2fcc1e98c4d0ec2))))))))) (q (q (q (q (q (q (q (w 0xf9c5718acf1142 0x252c461853f0162 0x26dc476893102ae 0x584381403b8002) (w 0xf243b2832f15d2 0x11c01d885b04ce 0x252c4ba87ab139a 0x44c5e486d91186)) (q (w 0x2ab40068075005e 0x6429f804102ae 0x3600085d30bd6 0x16cc7268acf1d45) (w 0x10642658bf10af6 0x146c25784c104e2 0x174c5bb811f02aa 0x55c4a580010a7e))) (q (q (w 0xbe509899b1262 0x10cc01d8bbb10b5 0x1d40238bc9139a 0x44c09b81310f56) (w 0x25d44cd8a13005e 0x6400686d91186 0x42e9804102ae 0x16644c4400d8bd6)) (q (w 0x342f440198d1e 0x2e005800d9caa 0x4e409981950f55 0x17a2017ce950cb6) (w 0x1eec3fc400b8016 0x216c07a8905091e 0x3a545bb861d159e 0x14fc009813d1a26)))) (q (q (q (w 0x252c49889750bd2 0x40ab800b0db2 0x395400685eb0ba6 0x33b418f80308017) (w 0x1c417a84f30602 0x7ba006c46b0a7e 0x3428740138b3a 0x42e9800b014e)) (q (w 0xb7446881408063 0xd040ef8905065e 0x39cc56787890f26 0x1d844fc873115c6) (w 0x252c00c868f0b32 0x55c46180391262 0x138c1bc8aa48033 0x22844ea859f0b6e))) (q (q (w 0x1f424783c7169e 0x181c00c885b057a 0x345e4846b139a 0x252c49889750072) (w 0x174c0ab80311186 0x39c200cc0010016 0x231c01c8031801a 0x174c00081570032)) (q (w 0x1414440198016 0x1f405f403b8766 0x22cc49f884b129a 0x2ca020c5d302ae) (w 0x212449982bd00fa 0x174c45889271256 0x213c5a789768087 0x1f5c00b8034808f))))) (q (q (q (q (w 0x21740bc84290866 0xe04421885310ae 0x32f407d88c4802f 0x11c00b82bd169e) (w 0xfec25780410086 0x26c5f88311014a 0x174c29f80050076 0x45e485e704da)) (q (w 0x188a00bc0190016 0x5c287403586e6 0x4041464041814e 0x267c4bc853f0076) (w 0x231c4eb83431ce2 0x40538bc90082 0x10600c800b0ba6 0x2f242f380350005))) (q (q (w 0x273c4988039002e 0x55c00c80411186 0x13a001c00b0002 0x2c2403485f10326) (w 0xbd409e865d1c7a 0x44fb85d302ae 0x216a00bc0030016 0x24c44ba802f164a)) (q (w 0x4c36e8d8d1296 0x3431c824b1cd2 0x11ac5e485d302ae 0x174c00080170062) (w 0x7e2006c0030016 0x37d41a780138272 0x69404440179a26 0x46c2244019869e)))) (q (q (q (w 0xa6c671832d064e 0x352017c1570b72 0xbc02b4031964a 0x8045858a4f0062) (w 0x179c1f28019000e 0x2dc74a80171792 0x2ec47248005027a 0x55c73289f71b46)) (q (w 0x34001800b0ba6 0xd430182f2802f 0x179c010837303de 0x7c15a40199792) (w 0x14402d8c430186 0x7e100865b007e 0x4c64c850f0f55 0x31a009cd131bea))) (q (q (w 0x860ab85d3078a 0x3632017c0891931 0x280c7348e7303ce 0x29ac5498021005e) (w 0xefc3c987950f0e 0x9c0d2832f0cb6 0x4c00c80c7046e 0x55c2e98003001a)) (q (w 0x400b800b1792 0x92c01d88488043 0x24ec70f86dd029a 0x249c49889331122) (w 0x55c2e980c7126a 0x7e01e801e805f 0x1409e852517e1 0xc473840058a7e)))))) (q (q (q (q (q (w 0x39a46c686dd12ea 0x1c00f80050496 0x55c06385e704da 0x4c2e98019005e) (w 0x3400b8bc90006 0x25d2002c0010016 0x363474a86dd0062 0x4cc01b824b1cd2)) (q (w 0xbc0028021019e 0x55c0098019018e 0x2f2400680030ba6 0x292c00080170016) (w 0x18fc33585d88003 0x153c33581b68007 0x2001c0030a92 0xca002ca4b00da))) (q (q (w 0x1e000801d02ae 0x111a005c099037d 0x154c22d865309ea 0x55c003868f01fa) (w 0xfa2003c001000a 0xd2c6728d4b1686 0xcec0f6865f0aa6 0x142e98157146a)) (q (w 0x292c003400d8002 0x1546b64007801a 0xd2c52a87f31902 0xa9c10680ac801b) (w 0x1ac0ee81a91a26 0x9a00bce77001a 0x344c52a817f0696 0x55c00b84ef011e)))) (q (q (q (w 0x660508000802f 0x9942a485f90189 0x11200ec6fd0dfe 0x131425285f91886) (w 0x21459f8051003a 0x1a3c0018c811ada 0x111a006ce77001a 0xee200ec4c50dee)) (q (w 0x7474a80f1063e 0xc0048019001a 0x40028007002e 0x4c00340039496) (w 0x7ec438400d9496 0xc02f800d166a 0x55c0028007002e 0x23aa000cd7d0002))) (q (q (w 0xb94000400380ee 0x1e0cd8000800b 0x2006c1990001 0xdc4000401386da) (w 0x661ba8000802f 0x200ec3770001 0x2864000401f85e2 0x9e26b80008043)) (q (w 0x2017c2ef0001 0xe6c000403186ce 0xd61b580008067 0x201bc4d30001) (w 0x17ec000403982da 0xf62c880008077 0x201fc59b0001 0x103c00040419ad2))))) (q (q (q (q (w 0x11630580008087 0x2023c60d0001 0xbb4000404f80f6 0x14e140800080a3) (w 0x202ac6210001 0x6c00040578176 0x16e26180008037 0x202ec3d90001)) (q (w 0x204000405f81de 0x19e043800080c7 0x2034c1a30001 0x9fc00040238046) (w 0x96012800080d7 0x2025c04b0001 0x22c000406d8546 0x1c65f2800080df))) (q (q (w 0x2039c3390001 0x3254000404d809a 0xa6014800080eb 0x200ac0150001) (w 0x2aac000406180c2 0x1e604b800080ef 0x203dc14b0001 0xb4000407d8596)) (q (w 0x7c18089f68003 0xb65e485e70bd6 0x2061a4811b00d1 0xcfc6bb83191989) (w 0x1cc006804f0cca 0xb404080210052 0x1b6423187aa809f 0x74031800d0bd2)))) (q (q (q (w 0x34444ea4083809e 0x21600c807b06f2 0x254197806510b5 0x1c03a8057058a) (w 0x252c46188a1010a 0xec36c85ef14d2 0x55c5e480830046 0x174c040801b00b6)) (q (w 0x25202bc02d009e 0x15c1524065858a 0xb1401282b480af 0xedc012c22b053a) (w 0x181c01f85c100c6 0x6c02b801f0072 0x179c0168081009e 0x55c00581571792))) (q (q (w 0xc3f4400b9afa 0x1840378bc68007 0x33c001807300a6 0xf4238852b08c6) (w 0x17ac02f801f00da 0xe0058bc90bce 0x86c332833f00d1 0x1ca00dc0810042)) (q (w 0x10a014c0210052 0x552008c0110066 0x2f84011885b00ca 0x1ec0198163002e) (w 0x266c6c7848b0866 0x1b642f78a691186 0x44014805b1792 0x462f48081034e))))))) (q (q (q (q (q (w 0xd5c535869d0ac5 0x59c66583a70fbe 0x27544a584330b02 0x1b642f78a691336) (w 0x2c0ab805b0022 0x35f40018bc90ba6 0x2e42008c0ab054a 0x58c1bc8aed1ba2)) (q (w 0xa402a803f00c2 0x1b401b80cf095e 0x2c5e485e70aae 0x16c02f8471003e) (w 0xb600180111afa 0x1e402a806b0e69 0x118c25780210456 0xdc6c28001019e))) (q (q (w 0x26b42e0855700da 0xb44ca8bc90bce 0x7c04081570016 0x35f402d805f08e2) (w 0x52000c0030022 0xd94036802b00a2 0x7c000800906d2 0x55c00180810022)) (q (w 0x1344fb40018016 0x1da004c0010007 0x2e013801b14ca 0x1c40118c2100e9) (w 0x1b2005c0670016 0x465e485e70bd2 0x4004800b009a 0x2601884b28003)))) (q (q (q (w 0xc400acbc7060d 0x5600a80168037 0x5e0e0827107f5 0xfec00b84eb0a11) (w 0x13e200bc53f0382 0x2fc41ef822f083a 0x5e29f80170592 0x7a016c31d0bc1)) (q (w 0x27da002c0050012 0x104332811b00fe 0x9c0108bc9000a 0x174295801a800b) (w 0x2f242f385eb003e 0x17ac02a4005800a 0x2442f44005800a 0x84014866500fa))) (q (q (w 0x47c26540098102 0xad200dc53f0092 0x13342258059005a 0xec025829d0036) (w 0x6400e802f0046 0x7200cc0550102 0x17a200dc04b0076 0x15400c801b002e)) (q (w 0x400280810012 0xe0a002cbc90ba6 0x55c192832d062e 0x166be80048033) (w 0xf8c331802b0ab5 0x1cc336846307ba 0x845e4800d1a6e 0x400280350026))))) (q (q (q (w 0x1b4007807e8037 0x2f242f3801b0bd6 0x3e0028013004e 0x17ac0228613008d) (w 0x9c5e485e7001e 0x62007cd7d000a 0x27dc23182190452 0xfc030861300de)) (q (w 0x142f385eb003e 0x52009cbc9001e 0x4c2f5801f0a56 0x3e0078bc90bce) (w 0x69c15040098012 0x1eaa009c0810096 0x5a003c00d000e 0x1b6423180070ba6))) (q (q (w 0x1400080130bd2 0x9401f4007801e 0x1b429f8cb0801b 0x184c1db800d00c6) (w 0x17042ab852b00c2 0x179c0ab8007007e 0x3c00080051792 0x2742f440058012)) (q (w 0x7c040803b0096 0x35f40028001001e 0x42001c0030003 0x402680030016) (w 0x1496 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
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
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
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
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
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
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2937 := (m.lowC 56 0 [57, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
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
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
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
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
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
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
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
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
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
  intro h23 h59 h80 h91 h95 h97 h119 h128
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u27 := (R u91 Z1341 91)
  have u34 := Z1712
  have u98 := Z1713
  have u55 := (R u119 Z2806 119)
  have u123 := (R u59 Z3018 59)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u125 := (R u127 (R u119 Z3254 119) 127)
  have u111 := (R u127 (R u119 Z3260 119) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2456446 := ⟨⟨⟨⟨⟨⟨(R u1 Z10 1),Z3808,(R u1 Z10 1),(R u1 Z10 1)⟩,Z790,Z1790,(R u59 Z2602 59)⟩,⟨⟨Z318,Z3935,Z318,Z318⟩,Z1072,(R Z2006 u111 111),(R u127 (R u119 Z2852 119) 127)⟩,⟨⟨Z471,Z4015,Z471,Z471⟩,(R u18 Z1302 18),(R u59 Z2180 59),(R Z3121 u123 123)⟩,⟨⟨Z647,Z4114,Z647,Z647⟩,Z1504,Z2332,Z3555⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3849,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u18 Z886 18),(R u98 Z1836 98),Z2654⟩,⟨⟨Z345,Z3955,Z345,Z345⟩,(R u82 Z1119 82),Z2051,(R Z2937 u61 61)⟩,⟨⟨Z539,(R Z4033 u23 23),Z539,Z539⟩,(R u91 Z1375 91),Z2224,Z3318⟩,⟨⟨Z667,Z4130,Z667,Z667⟩,Z1539,Z2361,Z3633⟩⟩,⟨⟨⟨Z185,Z3896,Z185,Z185⟩,(R u91 Z951 91),Z1892,(R (R Z2724 u55 55) u61 61)⟩,⟨⟨Z398,Z3974,Z398,Z398⟩,Z1211,Z2094,Z2995⟩,⟨⟨Z560,Z4068,Z560,Z560⟩,(R u91 Z1425 91),Z2256,Z3395⟩,⟨⟨Z716,Z4147,Z716,Z716⟩,(R (R Z1630 u31 31) u64 64),Z2380,Z3703⟩⟩,⟨⟨⟨Z244,Z3915,Z244,Z244⟩,(R u82 Z1010 82),(R u98 Z1938 98),Z2788⟩,⟨⟨(R u1 Z424 1),Z3995,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1254,(R u34 Z2131 34),Z3071⟩,⟨⟨(R Z617 u80 80),Z4093,(R Z617 u80 80),(R Z617 u80 80)⟩,(R (R Z1470 u31 31) u61 61),Z2285,Z3462⟩,⟨⟨(R (R (R Z773 u80 80) u95 95) u111 111),Z4163,(R (R (R Z773 u80 80) u95 95) u111 111),(R (R (R Z773 u80 80) u95 95) u111 111)⟩,(R u98 Z1737 98),Z2488,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3817,(R u65 Z25 65),(R u65 Z25 65)⟩,Z794,Z1799,Z2623⟩,⟨⟨Z330,Z3939,Z330,Z330⟩,(R u18 Z1082 18),Z2016,(R (R Z2881 u55 55) u64 64)⟩,⟨⟨Z489,(R Z4020 u23 23),Z489,Z489⟩,Z1311,(R Z2192 u47 47),(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z652,Z4118,Z652,Z652⟩,Z1516,Z2337,Z3591⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3860,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z901 82),(R u98 Z1840 98),Z2681⟩,⟨⟨Z349,Z3959,Z349,Z349⟩,Z1156,Z2057,(R (R Z2959 u123 123) u125 125)⟩,⟨⟨(R u91 Z544 91),Z4054,(R u91 Z544 91),(R u91 Z544 91)⟩,(R (R u91 Z1391 91) u123 123),Z2232,Z3325⟩,⟨⟨Z671,Z4134,Z671,Z671⟩,Z1545,Z2365,Z3641⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3902,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u91 Z963 91),(R Z1900 u97 97),(R Z2751 u125 125)⟩,⟨⟨(R Z403 u80 80),Z3978,(R Z403 u80 80),(R Z403 u80 80)⟩,Z1216,Z2103,Z3004⟩,⟨⟨Z575,Z4072,Z575,Z575⟩,(R u91 Z1429 91),Z2261,Z3422⟩,⟨⟨(R Z721 u80 80),Z4151,(R Z721 u80 80),(R Z721 u80 80)⟩,(R (R Z1654 u95 95) u128 128),Z2448,Z3719⟩⟩,⟨⟨⟨Z277,Z3919,Z277,Z277⟩,Z1032,(R u98 Z1948 98),Z2795⟩,⟨⟨(R u65 Z437 65),Z3999,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u91 Z1265 91),(R u98 Z2148 98),(R u59 Z3079 59)⟩,⟨⟨Z621,Z4101,Z621,Z621⟩,Z1479,(R (R Z2302 u47 47) u61 61),Z3467⟩,⟨⟨Z778,Z4167,Z778,Z778⟩,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R Z2538 u97 97),Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3829,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u18 (R u1 Z833 1) 18),(R u34 Z1803 34),(R u119 Z2632 119)⟩,⟨⟨Z334,Z3945,Z334,Z334⟩,(R u18 Z1094 18),Z2025,(R u119 Z2892 119)⟩,⟨⟨(R Z510 u66 66),(R Z4025 u23 23),(R Z510 u66 66),(R Z510 u66 66)⟩,(R u82 Z1325 82),Z2211,Z3220⟩,⟨⟨Z657,Z4122,Z657,Z657⟩,Z1529,Z2342,Z3613⟩⟩,⟨⟨⟨Z141,Z3873,Z141,Z141⟩,(R u82 Z907 82),Z1854,Z2693⟩,⟨⟨Z353,Z3965,Z353,Z353⟩,(R u119 Z1171 119),Z2065,(R (R Z2964 u123 123) u125 125)⟩,⟨⟨(R u91 Z548 91),Z4059,(R u91 Z548 91),(R u91 Z548 91)⟩,Z1406,Z2241,Z3337⟩,⟨⟨Z693,Z4138,Z693,Z693⟩,Z1549,Z2370,Z3653⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3907,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u18 Z985 18),(R u34 Z1910 34),Z2757⟩,⟨⟨(R u1 Z408 1),(R Z3982 u23 23),(R u1 Z408 1),(R u1 Z408 1)⟩,Z1224,(R Z2112 u97 97),Z3017⟩,⟨⟨Z590,Z4076,Z590,Z590⟩,Z1436,Z2267,Z3434⟩,⟨⟨Z726,Z4155,Z726,Z726⟩,(R u34 (R u1 Z1663 1) 34),(R (R Z2460 u47 47) u64 64),Z3733⟩⟩,⟨⟨⟨Z288,Z3925,Z288,Z288⟩,Z1052,Z1958,(R u127 (R u119 Z2837 119) 127)⟩,⟨⟨(R u65 Z447 65),Z4007,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u91 Z1274 91),(R u98 Z2157 98),(R Z3097 u64 64)⟩,⟨⟨Z630,Z4106,Z630,Z630⟩,(R (R Z1495 u95 95) u125 125),(R (R Z2323 u111 111) u125 125),Z3493⟩,⟨Z782,Z1763,(R u34 (R u18 Z2560 18) 34),Z3773⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3841,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 (R u65 Z859 65) 82),(R u98 Z1826 98),(R Z2644 u123 123)⟩,⟨⟨Z341,Z3950,Z341,Z341⟩,(R u82 Z1108 82),Z2039,(R u59 Z2915 59)⟩,⟨⟨Z519,(R Z4029 u23 23),Z519,Z519⟩,(R u82 Z1332 82),(R Z2220 u123 123),(R (R Z3226 u125 125) u128 128)⟩,⟨⟨Z663,Z4126,Z663,Z663⟩,Z1534,Z2356,Z3618⟩⟩,⟨⟨⟨(R Z164 u2 2),Z3878,(R Z164 u2 2),(R Z164 u2 2)⟩,(R u82 Z914 82),Z1875,Z2710⟩,⟨⟨Z377,Z3970,Z377,Z377⟩,Z1197,Z2083,Z2989⟩,⟨⟨(R u91 Z555 91),Z4063,(R u91 Z555 91),(R u91 Z555 91)⟩,(R Z1418 u27 27),Z2252,Z3375⟩,⟨⟨Z703,Z4142,Z703,Z703⟩,Z1606,Z2376,Z3684⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3911,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z1000 82),(R u34 Z1924 34),Z2779⟩,⟨⟨(R u1 Z417 1),Z3988,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1228,(R u34 Z2119 34),(R u63 (R u59 Z3029 59) 63)⟩,⟨⟨(R Z612 u80 80),Z4081,(R Z612 u80 80),(R Z612 u80 80)⟩,Z1446,Z2271,Z3452⟩,⟨⟨(R (R Z749 u31 31) u47 47),Z4159,(R (R Z749 u31 31) u47 47),(R (R Z749 u31 31) u47 47)⟩,(R u34 Z1720 34),(R (R (R Z2484 u80 80) u111 111) u128 128),Z3741⟩⟩,⟨⟨⟨Z300,Z3930,Z300,Z300⟩,Z1063,(R (R Z1983 u47 47) u55 55),(R u127 (R u119 Z2846 119) 127)⟩,⟨⟨Z455,Z4011,Z455,Z455⟩,Z1288,Z2166,Z3117⟩,⟨⟨Z634,Z4110,Z634,Z634⟩,Z1500,(R (R Z2328 u111 111) u125 125),Z3521⟩,⟨Z786,Z1777,(R u98 (R u82 Z2586 82) 98),Z3800⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3809,(R u1 Z12 1),(R u1 Z12 1)⟩,Z791,Z1792,(R u59 Z2608 59)⟩,⟨⟨(R Z323 u23 23),Z3936,(R Z323 u23 23),(R Z323 u23 23)⟩,Z1074,Z2011,(R u119 Z2855 119)⟩,⟨⟨Z472,Z4016,Z472,Z472⟩,(R u18 Z1303 18),(R u59 Z2184 59),(R (R Z3122 u123 123) u128 128)⟩,⟨⟨Z648,Z4115,Z648,Z648⟩,Z1506,Z2333,Z3568⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3854,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u18 Z887 18),(R u98 Z1837 98),Z2664⟩,⟨⟨Z346,Z3956,Z346,Z346⟩,(R u82 Z1120 82),Z2052,Z2946⟩,⟨⟨(R u91 Z541 91),Z4050,(R u91 Z541 91),(R u91 Z541 91)⟩,(R u91 Z1381 91),Z2228,Z3319⟩,⟨⟨Z668,Z4131,Z668,Z668⟩,Z1540,Z2362,Z3635⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3897,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u91 Z952 91),Z1893,(R (R Z2726 u55 55) u61 61)⟩,⟨⟨(R Z400 u80 80),Z3975,(R Z400 u80 80),(R Z400 u80 80)⟩,Z1212,Z2096,Z2997⟩,⟨⟨Z565,Z4069,Z565,Z565⟩,(R u91 Z1426 91),Z2257,Z3397⟩,⟨⟨(R Z718 u80 80),Z4148,(R Z718 u80 80),(R Z718 u80 80)⟩,(R (R Z1631 u31 31) u64 64),Z2381,Z3704⟩⟩,⟨⟨⟨(R Z270 u2 2),Z3916,(R Z270 u2 2),(R Z270 u2 2)⟩,(R u82 Z1011 82),(R u98 Z1942 98),Z2789⟩,⟨⟨(R u1 Z426 1),Z3996,(R u1 Z426 1),(R u1 Z426 1)⟩,(R Z1259 u27 27),(R u34 Z2132 34),(R u59 Z3073 59)⟩,⟨⟨Z618,Z4095,Z618,Z618⟩,(R (R Z1471 u31 31) u61 61),(R (R Z2297 u47 47) u61 61),Z3463⟩,⟨⟨(R (R (R Z774 u80 80) u95 95) u111 111),Z4164,(R (R (R Z774 u80 80) u95 95) u111 111),(R (R (R Z774 u80 80) u95 95) u111 111)⟩,(R u98 Z1739 98),Z2512,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3823,(R u65 Z26 65),(R u65 Z26 65)⟩,Z795,(R u34 Z1800 34),Z2624⟩,⟨⟨Z331,Z3940,Z331,Z331⟩,(R u18 Z1083 18),Z2019,(R (R Z2883 u55 55) u64 64)⟩,⟨⟨Z497,(R Z4022 u23 23),Z497,Z497⟩,(R u82 Z1316 82),Z2198,(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z653,Z4119,Z653,Z653⟩,Z1525,Z2338,Z3595⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3861,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z902 82),(R u98 Z1841 98),Z2682⟩,⟨⟨Z350,Z3960,Z350,Z350⟩,(R u119 Z1162 119),Z2058,(R (R Z2960 u123 123) u125 125)⟩,⟨⟨Z545,Z4055,Z545,Z545⟩,(R (R (R u91 Z1392 91) u95 95) u123 123),Z2235,Z3327⟩,⟨⟨Z680,Z4135,Z680,Z680⟩,Z1546,Z2367,Z3642⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3903,(R u1 Z207 1),(R u1 Z207 1)⟩,Z966,(R Z1901 u97 97),Z2753⟩,⟨⟨(R Z404 u80 80),Z3979,(R Z404 u80 80),(R Z404 u80 80)⟩,Z1217,Z2106,Z3013⟩,⟨⟨Z585,Z4073,Z585,Z585⟩,(R u91 Z1430 91),Z2262,Z3424⟩,⟨⟨Z722,Z4152,Z722,Z722⟩,(R (R (R Z1655 u80 80) u95 95) u128 128),(R (R Z2456 u47 47) u64 64),Z3725⟩⟩,⟨⟨⟨Z281,Z3921,Z281,Z281⟩,Z1043,(R u98 Z1949 98),Z2799⟩,⟨⟨(R u65 Z441 65),Z4000,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1267,(R u98 Z2151 98),(R u59 Z3080 59)⟩,⟨⟨Z622,Z4103,Z622,Z622⟩,Z1481,Z2307,Z3488⟩,⟨Z779,Z1746,(R Z2539 u97 97),Z3764⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3830,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u18 (R u1 Z836 1) 18),(R u34 Z1810 34),(R u119 Z2633 119)⟩,⟨⟨Z335,Z3946,Z335,Z335⟩,(R u18 Z1095 18),Z2027,(R Z2911 u128 128)⟩,⟨⟨Z512,(R Z4026 u23 23),Z512,Z512⟩,(R u82 Z1328 82),(R (R Z2217 u111 111) u123 123),Z3222⟩,⟨⟨Z658,Z4123,Z658,Z658⟩,Z1530,Z2343,Z3614⟩⟩,⟨⟨⟨Z146,Z3874,Z146,Z146⟩,(R u82 Z909 82),Z1866,Z2696⟩,⟨⟨Z357,Z3966,Z357,Z357⟩,(R u119 Z1174 119),Z2070,Z2965⟩,⟨⟨(R u91 Z550 91),Z4060,(R u91 Z550 91),(R u91 Z550 91)⟩,Z1411,Z2242,Z3339⟩,⟨⟨Z694,Z4139,Z694,Z694⟩,Z1550,Z2371,Z3670⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3908,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u82 Z997 82),(R u34 Z1917 34),Z2761⟩,⟨⟨(R u1 Z411 1),Z3985,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1225,(R Z2114 u97 97),(R u63 (R u59 Z3019 59) 63)⟩,⟨⟨Z593,Z4077,Z593,Z593⟩,Z1437,Z2268,Z3439⟩,⟨⟨Z735,Z4156,Z735,Z735⟩,(R u34 (R u1 Z1666 1) 34),(R Z2461 u64 64),Z3735⟩⟩,⟨⟨⟨Z293,Z3926,Z293,Z293⟩,Z1057,Z1971,(R u127 (R u119 Z2840 119) 127)⟩,⟨⟨(R u65 Z449 65),Z4008,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u91 Z1277 91),(R u98 Z2158 98),Z3111⟩,⟨⟨Z631,Z4107,Z631,Z631⟩,(R (R Z1496 u95 95) u125 125),(R Z2324 u111 111),Z3495⟩,⟨Z783,Z1764,(R u34 (R u18 Z2561 18) 34),Z3774⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3842,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 (R u65 Z862 65) 82),(R u98 Z1827 98),Z2647⟩,⟨⟨Z342,Z3951,Z342,Z342⟩,(R u82 Z1109 82),Z2042,(R u59 Z2916 59)⟩,⟨⟨Z525,(R Z4030 u23 23),Z525,Z525⟩,(R u82 Z1334 82),(R (R Z2221 u111 111) u123 123),(R (R Z3227 u125 125) u128 128)⟩,⟨⟨Z664,Z4127,Z664,Z664⟩,Z1535,Z2357,Z3619⟩⟩,⟨⟨⟨Z172,Z3879,Z172,Z172⟩,(R u82 (R Z916 u66 66) 82),Z1880,Z2719⟩,⟨⟨Z378,Z3971,Z378,Z378⟩,Z1200,Z2088,Z2990⟩,⟨⟨Z556,Z4064,Z556,Z556⟩,(R u91 Z1421 91),Z2253,Z3378⟩,⟨⟨Z704,Z4144,Z704,Z704⟩,Z1620,Z2377,Z3686⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3912,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1007 82),(R u98 Z1932 98),Z2782⟩,⟨⟨(R u1 Z420 1),Z3991,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1231,(R u34 Z2122 34),(R u63 (R u59 Z3030 59) 63)⟩,⟨⟨(R Z613 u80 80),Z4083,(R Z613 u80 80),(R Z613 u80 80)⟩,Z1447,Z2273,Z3456⟩,⟨⟨(R (R Z750 u31 31) u47 47),Z4160,(R (R Z750 u31 31) u47 47),(R (R Z750 u31 31) u47 47)⟩,(R u34 (R Z1729 u2 2) 34),(R (R (R Z2485 u80 80) u111 111) u128 128),Z3745⟩⟩,⟨⟨⟨Z307,Z3931,Z307,Z307⟩,Z1064,(R (R Z1984 u47 47) u55 55),(R u127 (R u119 Z2847 119) 127)⟩,⟨⟨Z459,Z4012,Z459,Z459⟩,(R u18 Z1290 18),Z2170,(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z639,Z4111,Z639,Z639⟩,Z1501,Z2329,Z3524⟩,⟨Z787,Z1780,(R u98 (R u82 Z2587 82) 98),Z3801⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3813,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z792,(R Z1795 u97 97),(R Z2617 u55 55)⟩,⟨⟨Z328,Z3937,Z328,Z328⟩,Z1076,Z2013,Z2859⟩,⟨⟨(R Z484 u2 2),(R Z4018 u23 23),(R Z484 u2 2),(R Z484 u2 2)⟩,(R u18 Z1306 18),(R u59 Z2186 59),(R Z3123 u128 128)⟩,⟨⟨Z650,Z4116,Z650,Z650⟩,Z1510,Z2335,Z3582⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3856,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u18 Z890 18),(R u98 Z1838 98),Z2671⟩,⟨⟨Z347,Z3957,Z347,Z347⟩,(R u82 Z1121 82),Z2054,Z2948⟩,⟨⟨Z542,Z4051,Z542,Z542⟩,(R (R (R u91 Z1389 91) u95 95) u123 123),Z2229,Z3321⟩,⟨⟨Z669,Z4132,Z669,Z669⟩,Z1541,Z2363,Z3637⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3899,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u91 Z960 91),Z1898,(R u119 Z2727 119)⟩,⟨⟨(R Z401 u80 80),Z3976,(R Z401 u80 80),(R Z401 u80 80)⟩,Z1213,Z2100,Z2998⟩,⟨⟨Z569,Z4070,Z569,Z569⟩,(R u91 Z1427 91),Z2258,Z3405⟩,⟨⟨(R Z719 u80 80),Z4149,(R Z719 u80 80),(R Z719 u80 80)⟩,(R Z1632 u64 64),Z2435,Z3706⟩⟩,⟨⟨⟨Z275,Z3917,Z275,Z275⟩,(R u82 Z1012 82),(R u98 Z1943 98),Z2793⟩,⟨⟨Z429,Z3997,Z429,Z429⟩,(R u91 Z1262 91),(R u34 Z2137 34),(R u59 Z3074 59)⟩,⟨⟨Z619,Z4097,Z619,Z619⟩,(R (R Z1473 u31 31) u61 61),(R (R Z2299 u47 47) u61 61),Z3464⟩,⟨⟨(R (R (R Z775 u80 80) u95 95) u111 111),Z4165,(R (R (R Z775 u80 80) u95 95) u111 111),(R (R (R Z775 u80 80) u95 95) u111 111)⟩,(R u98 Z1740 98),Z2525,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3826,(R u65 Z28 65),(R u65 Z28 65)⟩,Z796,(R u34 Z1801 34),(R u119 Z2626 119)⟩,⟨⟨Z332,Z3942,Z332,Z332⟩,(R u18 Z1087 18),Z2020,(R (R Z2884 u55 55) u64 64)⟩,⟨⟨Z498,(R Z4023 u23 23),Z498,Z498⟩,(R u82 Z1319 82),Z2200,(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z654,Z4120,Z654,Z654⟩,Z1527,Z2339,Z3596⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3866,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z903 82),Z1850,Z2690⟩,⟨⟨Z351,Z3962,Z351,Z351⟩,Z1167,Z2060,(R (R Z2961 u123 123) u125 125)⟩,⟨⟨(R u91 Z546 91),Z4056,(R u91 Z546 91),(R u91 Z546 91)⟩,(R (R (R u91 Z1393 91) u95 95) u123 123),Z2236,Z3328⟩,⟨⟨Z681,Z4136,Z681,Z681⟩,Z1547,Z2368,Z3644⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3904,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u18 Z981 18),Z1905,Z2755⟩,⟨⟨(R Z405 u80 80),Z3980,(R Z405 u80 80),(R Z405 u80 80)⟩,Z1222,Z2109,Z3015⟩,⟨⟨Z587,Z4074,Z587,Z587⟩,Z1432,Z2265,Z3427⟩,⟨⟨(R Z723 u80 80),Z4153,(R Z723 u80 80),(R Z723 u80 80)⟩,(R (R (R Z1656 u80 80) u95 95) u128 128),(R (R Z2458 u47 47) u64 64),Z3726⟩⟩,⟨⟨⟨Z282,(R Z3922 u23 23),Z282,Z282⟩,(R Z1044 u23 23),(R u98 Z1950 98),Z2802⟩,⟨⟨(R u65 Z443 65),Z4005,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1268,(R u98 Z2152 98),(R u59 Z3081 59)⟩,⟨⟨Z625,Z4104,Z625,Z625⟩,Z1490,Z2309,Z3489⟩,⟨Z780,Z1751,(R u34 (R u18 Z2551 18) 34),Z3765⟩⟩⟩,⟨⟨⟨⟨Z88,Z3831,Z88,Z88⟩,(R u18 (R u1 Z838 1) 18),(R u34 Z1813 34),Z2636⟩,⟨⟨Z336,Z3947,Z336,Z336⟩,(R u82 Z1103 82),Z2028,Z2912⟩,⟨⟨Z513,(R Z4027 u23 23),Z513,Z513⟩,(R u82 Z1329 82),(R Z2218 u111 111),(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z659,Z4124,Z659,Z659⟩,Z1532,Z2345,Z3615⟩⟩,⟨⟨⟨Z159,Z3875,Z159,Z159⟩,(R u82 Z910 82),Z1867,Z2699⟩,⟨⟨Z361,Z3967,Z361,Z361⟩,(R Z1176 u95 95),Z2076,Z2966⟩,⟨⟨Z551,Z4061,Z551,Z551⟩,Z1412,Z2247,Z3341⟩,⟨⟨Z695,Z4140,Z695,Z695⟩,Z1551,Z2374,Z3680⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3909,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 Z998 82),(R u34 Z1918 34),Z2762⟩,⟨⟨(R u1 Z414 1),Z3986,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1226,(R Z2115 u97 97),(R u63 (R u59 Z3023 59) 63)⟩,⟨⟨Z607,Z4078,Z607,Z607⟩,Z1438,Z2269,Z3445⟩,⟨⟨(R (R Z747 u31 31) u47 47),Z4157,(R (R Z747 u31 31) u47 47),(R (R Z747 u31 31) u47 47)⟩,(R u34 (R u1 Z1668 1) 34),Z2472,Z3738⟩⟩,⟨⟨⟨(R Z295 u66 66),Z3928,(R Z295 u66 66),(R Z295 u66 66)⟩,Z1058,(R (R Z1979 u47 47) u55 55),(R u127 (R u119 Z2841 119) 127)⟩,⟨⟨(R u65 Z450 65),Z4009,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1280,(R u98 Z2160 98),Z3112⟩,⟨⟨Z632,Z4108,Z632,Z632⟩,(R (R Z1497 u95 95) u125 125),(R (R Z2325 u111 111) u125 125),Z3496⟩,⟨Z784,Z1765,(R u98 (R u82 Z2577 82) 98),Z3784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3847,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 (R u65 Z864 65) 82),(R u98 Z1828 98),Z2652⟩,⟨⟨Z343,Z3952,Z343,Z343⟩,(R u82 Z1113 82),Z2046,(R u59 Z2926 59)⟩,⟨⟨Z530,(R Z4031 u23 23),Z530,Z530⟩,(R u91 Z1369 91),(R (R Z2222 u111 111) u123 123),(R Z3229 u128 128)⟩,⟨⟨Z665,Z4128,Z665,Z665⟩,Z1536,Z2358,Z3620⟩⟩,⟨⟨⟨Z176,Z3881,Z176,Z176⟩,(R (R Z938 u23 23) u27 27),Z1886,(R (R Z2721 u55 55) u61 61)⟩,⟨⟨Z386,Z3972,Z386,Z386⟩,Z1202,Z2091,Z2992⟩,⟨⟨(R u91 Z557 91),Z4065,(R u91 Z557 91),(R u91 Z557 91)⟩,(R u91 Z1423 91),Z2254,Z3380⟩,⟨⟨Z707,Z4145,Z707,Z707⟩,(R (R Z1628 u31 31) u64 64),Z2378,Z3688⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3913,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z1008 82),(R u98 Z1936 98),Z2783⟩,⟨⟨(R u1 Z421 1),Z3993,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1235,(R u34 Z2125 34),(R u63 (R u59 Z3035 59) 63)⟩,⟨⟨(R Z614 u80 80),Z4085,(R Z614 u80 80),(R Z614 u80 80)⟩,Z1455,Z2275,Z3458⟩,⟨⟨Z761,Z4161,Z761,Z761⟩,(R u98 Z1735 98),(R (R (R Z2486 u80 80) u111 111) u128 128),Z3756⟩⟩,⟨⟨⟨Z309,Z3933,Z309,Z309⟩,Z1065,(R u119 Z1990 119),(R u127 (R u119 Z2849 119) 127)⟩,⟨⟨Z460,Z4013,Z460,Z460⟩,(R u18 Z1296 18),(R u59 Z2173 59),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z645,Z4112,Z645,Z645⟩,Z1502,Z2330,Z3525⟩,⟨Z788,Z1781,Z2594,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3814,(R u65 Z24 65),(R u65 Z24 65)⟩,Z793,(R Z1796 u97 97),(R u119 Z2621 119)⟩,⟨⟨Z329,Z3938,Z329,Z329⟩,(R u18 Z1077 18),Z2014,(R (R Z2880 u55 55) u64 64)⟩,⟨⟨Z486,(R Z4019 u23 23),Z486,Z486⟩,(R u18 Z1308 18),(R u59 Z2190 59),Z3177⟩,⟨⟨Z651,Z4117,Z651,Z651⟩,Z1513,Z2336,Z3589⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3857,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u18 (R Z900 u2 2) 18),(R u98 Z1839 98),Z2678⟩,⟨⟨Z348,Z3958,Z348,Z348⟩,Z1126,Z2055,Z2958⟩,⟨⟨Z543,Z4053,Z543,Z543⟩,(R (R (R u91 Z1390 91) u95 95) u123 123),Z2230,Z3323⟩,⟨⟨Z670,Z4133,Z670,Z670⟩,Z1542,Z2364,Z3639⟩⟩,⟨⟨⟨Z194,(R Z3900 u23 23),Z194,Z194⟩,(R u91 Z961 91),(R Z1899 u97 97),(R u119 Z2739 119)⟩,⟨⟨Z402,Z3977,Z402,Z402⟩,Z1214,Z2102,Z3003⟩,⟨⟨Z574,Z4071,Z574,Z574⟩,(R u91 Z1428 91),Z2259,Z3417⟩,⟨⟨(R Z720 u80 80),Z4150,(R Z720 u80 80),(R Z720 u80 80)⟩,Z1643,Z2446,Z3716⟩⟩,⟨⟨⟨Z276,Z3918,Z276,Z276⟩,Z1023,(R u98 Z1944 98),Z2794⟩,⟨⟨(R u65 Z434 65),Z3998,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u91 Z1264 91),(R u98 Z2145 98),(R u59 Z3075 59)⟩,⟨⟨Z620,Z4099,Z620,Z620⟩,Z1478,(R (R Z2300 u47 47) u61 61),Z3465⟩,⟨⟨(R (R Z776 u95 95) u111 111),Z4166,(R (R Z776 u95 95) u111 111),(R (R Z776 u95 95) u111 111)⟩,(R u98 Z1742 98),(R Z2537 u97 97),Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3827,(R u65 Z29 65),(R u65 Z29 65)⟩,Z797,(R u34 Z1802 34),Z2630⟩,⟨⟨Z333,(R Z3943 u23 23),Z333,Z333⟩,(R u18 Z1088 18),Z2021,(R u119 Z2891 119)⟩,⟨⟨(R Z509 u66 66),(R Z4024 u23 23),(R Z509 u66 66),(R Z509 u66 66)⟩,(R u82 Z1323 82),Z2205,(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z656,Z4121,Z656,Z656⟩,Z1528,Z2341,Z3604⟩⟩,⟨⟨⟨Z139,Z3868,Z139,Z139⟩,(R u82 Z906 82),Z1852,Z2691⟩,⟨⟨Z352,(R Z3963 u23 23),Z352,Z352⟩,(R u119 Z1168 119),Z2064,(R Z2962 u123 123)⟩,⟨⟨Z547,Z4058,Z547,Z547⟩,Z1394,Z2240,Z3335⟩,⟨⟨Z692,Z4137,Z692,Z692⟩,Z1548,Z2369,Z3651⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3906,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u18 Z983 18),(R u34 Z1906 34),Z2756⟩,⟨⟨Z406,(R Z3981 u23 23),Z406,Z406⟩,Z1223,(R Z2111 u97 97),Z3016⟩,⟨⟨Z588,Z4075,Z588,Z588⟩,Z1433,Z2266,Z3432⟩,⟨⟨Z724,Z4154,Z724,Z724⟩,(R (R (R Z1657 u80 80) u95 95) u128 128),(R (R Z2459 u47 47) u64 64),Z3729⟩⟩,⟨⟨⟨Z287,Z3924,Z287,Z287⟩,Z1051,Z1955,(R u127 (R u119 Z2834 119) 127)⟩,⟨⟨(R u65 Z446 65),Z4006,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u91 Z1273 91),(R u98 Z2154 98),Z3091⟩,⟨⟨Z628,Z4105,Z628,Z628⟩,(R Z1494 u95 95),Z2311,Z3491⟩,⟨Z781,Z1752,(R u34 (R u18 Z2557 18) 34),Z3771⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3832,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 (R u1 Z840 1) 18),Z1824,(R u119 Z2639 119)⟩,⟨⟨Z340,Z3949,Z340,Z340⟩,(R u82 Z1107 82),Z2031,(R u59 Z2914 59)⟩,⟨⟨Z517,(R Z4028 u23 23),Z517,Z517⟩,(R u82 Z1331 82),(R (R Z2219 u111 111) u123 123),(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z660,Z4125,Z660,Z660⟩,Z1533,Z2354,Z3617⟩⟩,⟨⟨⟨Z161,Z3877,Z161,Z161⟩,(R u82 Z912 82),Z1868,Z2706⟩,⟨⟨Z369,Z3969,Z369,Z369⟩,Z1182,Z2077,Z2972⟩,⟨⟨(R u91 Z554 91),Z4062,(R u91 Z554 91),(R u91 Z554 91)⟩,Z1413,Z2250,Z3357⟩,⟨⟨Z697,Z4141,Z697,Z697⟩,Z1552,Z2375,Z3682⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3910,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z999 82),(R u34 Z1922 34),Z2778⟩,⟨⟨(R u1 Z415 1),Z3987,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1227,Z2117,(R u63 (R u59 Z3024 59) 63)⟩,⟨⟨Z611,Z4079,Z611,Z611⟩,Z1439,Z2270,Z3451⟩,⟨⟨(R (R Z748 u31 31) u47 47),Z4158,(R (R Z748 u31 31) u47 47),(R (R Z748 u31 31) u47 47)⟩,(R u34 (R u1 Z1669 1) 34),(R (R Z2482 u111 111) u128 128),Z3739⟩⟩,⟨⟨⟨(R Z298 u66 66),Z3929,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1059,(R (R Z1982 u47 47) u55 55),(R u127 (R u119 Z2843 119) 127)⟩,⟨⟨(R u65 Z452 65),Z4010,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1286,(R u98 Z2161 98),Z3113⟩,⟨⟨Z633,Z4109,Z633,Z633⟩,(R (R Z1499 u95 95) u125 125),(R (R Z2326 u111 111) u125 125),Z3505⟩,⟨Z785,Z1770,(R u98 (R u82 Z2583 82) 98),Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3848,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 (R u65 Z866 65) 82),(R u98 Z1829 98),Z2653⟩,⟨⟨Z344,Z3954,Z344,Z344⟩,(R u82 Z1115 82),Z2047,(R u59 Z2927 59)⟩,⟨⟨(R Z536 u27 27),(R Z4032 u23 23),(R Z536 u27 27),(R Z536 u27 27)⟩,(R u91 Z1370 91),Z2223,Z3317⟩,⟨⟨Z666,Z4129,Z666,Z666⟩,Z1538,Z2359,Z3632⟩⟩,⟨⟨⟨Z184,Z3895,Z184,Z184⟩,(R u91 Z948 91),Z1887,(R (R Z2722 u55 55) u61 61)⟩,⟨⟨Z391,Z3973,Z391,Z391⟩,Z1210,Z2093,Z2994⟩,⟨⟨(R u91 Z558 91),Z4067,(R u91 Z558 91),(R u91 Z558 91)⟩,(R u91 Z1424 91),Z2255,Z3382⟩,⟨⟨Z715,Z4146,Z715,Z715⟩,(R (R Z1629 u31 31) u64 64),Z2379,Z3697⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3914,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z1009 82),(R u98 Z1937 98),Z2787⟩,⟨⟨(R u1 Z423 1),Z3994,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1242,(R u34 Z2128 34),(R u59 (R Z3042 u27 27) 59)⟩,⟨⟨(R Z616 u80 80),Z4091,(R Z616 u80 80),(R Z616 u80 80)⟩,(R (R Z1469 u31 31) u61 61),Z2276,Z3460⟩,⟨⟨(R (R Z771 u80 80) u95 95),Z4162,(R (R Z771 u80 80) u95 95),(R (R Z771 u80 80) u95 95)⟩,(R u98 Z1736 98),(R (R Z2487 u80 80) u128 128),Z3758⟩⟩,⟨⟨⟨Z315,Z3934,Z315,Z315⟩,Z1069,(R u119 Z1996 119),(R u127 (R u119 Z2850 119) 127)⟩,⟨⟨Z462,Z4014,Z462,Z462⟩,(R u18 Z1299 18),(R u59 Z2178 59),(R (R Z3120 u123 123) u128 128)⟩,⟨⟨Z646,Z4113,Z646,Z646⟩,Z1503,Z2331,Z3553⟩,⟨Z789,Z1789,(R u59 Z2596 59),Z3806⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
