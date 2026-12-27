import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2242575 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 12953526455) (lf 134156727763122) (lf 9518817198302440800262)) (node (lf 7674638247921714299016) (lf 8486430125394151096454) (lf 3457327) (lf 7674638247921714299016)) (node (lf 86322065875085) (lf 14564384979) (lf 113259361976336) (lf 86322065875085)) (node (lf 102816082649227) (lf 15101305049) (lf 123157516910646) (lf 102816082649227))) (node (node (lf 13355835527) (lf 3959775259) (lf 136905641238745) (lf 13355835527)) (node (lf 86321931657363) (lf 129207314800843) (lf 3227973) (lf 86321931657363)) (node (lf 10671579287) (lf 136903762043081) (lf 128653061865496) (lf 10671579287)) (node (lf 96768768688294) (lf 1612345848116068390) (lf 126456722931776) (lf 96768768688294))) (node (node (lf 10403045515) (lf 1581121) (lf 745531) (lf 10403045515)) (node (lf 118209782161559) (lf 114912858300559) (lf 3359079) (lf 118209782161559)) (node (lf 6509797393) (lf 14832853203) (lf 105563719991326) (lf 6509797393)) (node (lf 16174817457) (lf 130307900334251) (lf 119860592590926) (lf 16174817457))) (node (node (lf 25840603750407) (lf 1646787) (lf 3482023) (lf 25840603750407)) (node (lf 1269787) (lf 133605092925651) (lf 3342709) (lf 1269787)) (node (lf 127005338427527) (lf 8265136760400524181660) (lf 105564793733166) (lf 127005338427527)) (node (lf 7852236853) (lf 1657386792527921232) (lf 138553095848026) (lf 7852236853)))) (node (node (node (lf 1204363) (lf 16711622839) (lf 139104933028083) (lf 1204363)) (node (lf 1204243) (lf 15638012103) (lf 3359031) (lf 1204243)) (node (lf 121506572181645) (lf 14430134423) (lf 128652524994576) (lf 121506572181645)) (node (lf 102266259726474) (lf 1859683) (lf 119859250413626) (lf 102266259726474))) (node (node (lf 7305658333200028598407) (lf 102816351084699) (lf 136905574121656) (lf 7305658333200028598407)) (node (lf 1237015) (lf 14027432139) (lf 3490127) (lf 1237015)) (node (lf 2080612377) (lf 123709622493337) (lf 95667980976156) (lf 2080612377)) (node (lf 1450033) (lf 127008761233574) (lf 136352327729216) (lf 1450033))) (node (node (lf 13624369291) (lf 12953551032) (lf 139104664527037) (lf 13624369291)) (node (lf 118209782145159) (lf 132505178595533) (lf 3539303) (lf 118209782145159)) (node (lf 6510092305) (lf 53332555817037) (lf 119857371365406) (lf 6510092305)) (node (lf 1466419) (lf 129758144315562) (lf 14631485530) (lf 1466419))) (node (node (lf 113809185431691) (lf 1745097) (lf 3211543) (lf 113809185431691)) (node (lf 87421711769747) (lf 133605361344659) (lf 3449251) (lf 87421711769747)) (node (lf 1368201) (lf 1843415) (lf 14362722350) (lf 1368201)) (node (lf 1396146674501730326) (lf 132507057660081) (lf 133055940280416) (lf 1396146674501730326)))) (node (node (node (lf 1105927) (lf 136902151184537) (lf 136355885498580) (lf 1105927)) (node (lf 10134659219) (lf 15638143177) (lf 3522871) (lf 10134659219)) (node (lf 990878240020267148) (lf 1777753) (lf 86871619387416) (lf 990878240020267148)) (node (lf 7315365933) (lf 133056343859394) (lf 138550948364346) (lf 7315365933))) (node (node (lf 10268844169) (lf 102816283967642) (lf 1024107) (lf 10268844169)) (node (lf 87421443301523) (lf 14832771277) (lf 3440993) (lf 87421443301523)) (node (lf 2080579601) (lf 136904298930329) (lf 119857237147676) (lf 2080579601)) (node (lf 62126769446959) (lf 16175145191) (lf 14631329882) (lf 62126769446959))) (node (node (lf 112710479093899) (lf 680003) (lf 139104597278908) (lf 112710479093899)) (node (lf 119307280507029) (lf 132506252353737) (lf 3285391) (lf 119307280507029)) (node (lf 1368103) (lf 139103322218709) (lf 131951999451166) (lf 1368103)) (node (lf 102816619585683) (lf 110016824868412175078228012) (lf 15705227370) (lf 102816619585683))) (node (node (lf 6420178585566483398790) (lf 56630151012359) (lf 3522847) (lf 6420178585566483398790)) (node (lf 102814874558603) (lf 16443416787) (lf 3416479) (lf 102814874558603)) (node (lf 1908913) (lf 1794255) (lf 126455514972206) (lf 1908913)) (node (lf 101167352135846) (lf 132506722107568) (lf 138554169589866) (lf 101167352135846)))) (node (node (node (lf 11208302727) (lf 4094124083) (lf 1693419988130267224) (lf 11208302727)) (node (lf 12013723795) (lf 50033081294923) (lf 3375425) (lf 12013723795)) (node (lf 990895282651824268) (lf 136903762043093) (lf 13087473688) (lf 990895282651824268)) (node (lf 1360113478899417102) (lf 958565) (lf 14362869824) (lf 1360113478899417102))) (node (node (lf 1138699) (lf 139101174472891) (lf 942171) (lf 1138699)) (node (lf 100615985504407) (lf 1695823) (lf 3162467) (lf 100615985504407)) (node (lf 6509813777) (lf 9150593986187708924056) (lf 138548935098396) (lf 6509813777)) (node (lf 16174686383) (lf 16175145161) (lf 16107724912) (lf 16174686383))) (node (node (lf 25840603766799) (lf 1728707) (lf 3293443) (lf 25840603766799)) (node (lf 972878684850667668) (lf 8855446076609906966728) (lf 3482023) (lf 972878684850667668)) (node (lf 15503581351) (lf 139103322218653) (lf 11677319203) (lf 15503581351)) (node (lf 102266796662930) (lf 139104396091597) (lf 16913186940) (lf 102266796662930))) (node (node (lf 7600842271574514024582) (lf 127007083520135) (lf 3375405) (lf 7600842271574514024582)) (node (lf 102815008776331) (lf 14564368533) (lf 86871082516496) (lf 102815008776331)) (node (lf 1044936280432230536) (lf 1695903) (lf 136351119769646) (lf 1044936280432230536)) (node (lf 1515577) (lf 134706483716275) (lf 1515577) (lf 1515577))))) (node (node (node (node (lf 1138823) (lf 106115288719513) (lf 133605831098546) (lf 1138823)) (node (lf 936845489248256140) (lf 1646665) (lf 3506479) (lf 936845489248256140)) (node (lf 103914386186389) (lf 14564384967) (lf 14362476560) (lf 103914386186389)) (node (lf 129205167055019) (lf 15101305041) (lf 105565599039546) (lf 129205167055019))) (node (node (lf 11208417415) (lf 11584825526706189451290) (lf 136905641238713) (lf 11208417415)) (node (lf 117108525703317) (lf 129207314768011) (lf 3293509) (lf 117108525703317)) (node (lf 10671579279) (lf 119311441666201) (lf 133051108442136) (lf 10671579279)) (node (lf 96768768688270) (lf 127558852821190) (lf 128655746220096) (lf 96768768688270))) (node (node (lf 11476787339) (lf 1441187618913452080) (lf 2072701) (lf 11476787339)) (node (lf 100615985488019) (lf 1712209) (lf 3424615) (lf 100615985488019)) (node (lf 6510092317) (lf 14698569931) (lf 13087522846) (lf 6510092317)) (node (lf 16174686353) (lf 130307900137643) (lf 123159127523406) (lf 16174686353))) (node (node (lf 43433863536647) (lf 1679555) (lf 3514795) (lf 43433863536647)) (node (lf 32437673631771) (lf 133605361361107) (lf 3252619) (lf 32437673631771)) (node (lf 127005875298439) (lf 9298167940976811344028) (lf 11677491246) (lf 127005875298439)) (node (lf 7852171285) (lf 1657386792527921200) (lf 126458870415456) (lf 7852171285)))) (node (node (node (lf 1597579) (lf 136901614297241) (lf 136905641320661) (lf 1597579)) (node (lf 1812127763) (lf 13490512009) (lf 3408183) (lf 1812127763)) (node (lf 121508719730837) (lf 118211661586583) (lf 133050571571216) (lf 121508719730837)) (node (lf 128654538793098) (lf 106994141370980030466244642) (lf 123157785346106) (lf 128654538793098))) (node (node (lf 84122371432583) (lf 103366643826858) (lf 136905573990584) (lf 84122371432583)) (node (lf 30238650327059) (lf 14832738507) (lf 3539279) (lf 30238650327059)) (node (lf 2080612369) (lf 136903762026649) (lf 102265050841116) (lf 2080612369)) (node (lf 26941189365777) (lf 1908841) (lf 138551351017536) (lf 26941189365777))) (node (node (lf 13624500363) (lf 12953551024) (lf 139104664395965) (lf 13624500363)) (node (lf 6715326495144419672198) (lf 132506252353741) (lf 3342697) (lf 6715326495144419672198)) (node (lf 417827) (lf 139103053766869) (lf 123155906297886) (lf 417827)) (node (lf 32439284441139) (lf 1062978719843958954) (lf 15034138720) (lf 32439284441139))) (node (node (lf 96216999387271) (lf 1745101) (lf 3293463) (lf 96216999387271)) (node (lf 102815008792731) (lf 8043744303020015894674) (lf 3506553) (lf 102815008792731)) (node (lf 1908903) (lf 1843407) (lf 119858445107246) (lf 1908903)) (node (lf 1396146124410372118) (lf 132506990739664) (lf 136354475212896) (lf 1396146124410372118)))) (node (node (node (lf 1543626759) (lf 16711622809) (lf 138554908754132) (lf 1543626759)) (node (lf 10403094675) (lf 14564270217) (lf 3391803) (lf 10403094675)) (node (lf 990895282651873428) (lf 66526963769429) (lf 95667712540696) (lf 990895282651873428)) (node (lf 90673421238059478307651596) (lf 827491) (lf 12885450816) (lf 90673421238059478307651596))) (node (node (lf 110511187435657) (lf 1548349) (lf 1024091) (lf 110511187435657)) (node (lf 100615582834835) (lf 15906513101) (lf 3473761) (lf 100615582834835)) (node (lf 4362330137) (lf 136903761928345) (lf 123155772080156) (lf 4362330137)) (node (lf 62125695688721) (lf 16712016103) (lf 15033983072) (lf 62125695688721))) (node (node (lf 112710479126669) (lf 811075) (lf 139104060407996) (lf 112710479126669)) (node (lf 119307280507017) (lf 123709085524113) (lf 3375473) (lf 119307280507017)) (node (lf 56628540203047) (lf 123709890928797) (lf 133051511095326) (lf 56628540203047)) (node (lf 133603213631667) (lf 139104396091627) (lf 16107880560) (lf 133603213631667))) (node (node (lf 7600770206283894702214) (lf 127007486189767) (lf 3178789) (lf 7600770206283894702214)) (node (lf 120407060603019) (lf 14295916693) (lf 3383707) (lf 120407060603019)) (node (lf 1515657) (lf 1794207) (lf 128654538260526) (lf 1515657)) (node (lf 101167352135830) (lf 1085497268139327664) (lf 133057014022256) (lf 101167352135830)))) (node (node (node (lf 13355786375) (lf 4094124075) (lf 1693419988130267192) (lf 13355786375)) (node (lf 12013756563) (lf 58829979639883) (lf 3473729) (lf 12013756563)) (node (lf 1302559) (lf 119311441764505) (lf 14362542104) (lf 1302559)) (node (lf 1360113478899384334) (lf 1892455) (lf 119859653066816) (lf 1360113478899384334))) (node (node (lf 10403029131) (lf 139100906021021) (lf 942139) (lf 10403029131)) (node (lf 118208171548823) (lf 1504246261309063238) (lf 3260771) (lf 118208171548823)) (node (lf 6510092319) (lf 1794139) (lf 95668115193886) (lf 6510092319)) (node (lf 106114751783057) (lf 16712016073) (lf 16241942642) (lf 106114751783057))) (node (node (lf 43433863553039) (lf 1859779) (lf 3326211) (lf 43433863553039)) (node (lf 7969822186296669536392) (lf 8265082710607389065360) (lf 3506545) (lf 7969822186296669536392)) (node (lf 12282290311) (lf 139103053717661) (lf 12885426211) (lf 12282290311)) (node (lf 133053122240658) (lf 131957302051020) (lf 123159932829786) (lf 133053122240658))) (node (node (lf 114908697043081) (lf 127008023109831) (lf 3359023) (lf 114908697043081)) (node (lf 120409073901723) (lf 16443482325) (lf 95667175669776) (lf 120409073901723)) (node (lf 1400875) (lf 1008926177661403294) (lf 138550143057966) (lf 1400875)) (node (lf 66524279136309) (lf 134706483585203) (lf 66524279136309) (lf 66524279136309))))) (node (node (node (node (lf 1204359) (lf 136902151184567) (lf 2007157) (lf 1204359)) (node (lf 936845489248256136) (lf 14027399367) (lf 3522863) (lf 936845489248256136)) (node (lf 121506572230805) (lf 14564384919) (lf 119856431841296) (lf 121506572230805)) (node (lf 129204361715851) (lf 15101272273) (lf 13087752250) (lf 129204361715851))) (node (node (lf 13355901063) (lf 103916399648939) (lf 136904835801273) (lf 13355901063)) (node (lf 116558434312338) (lf 8043708269824413548682) (lf 3359055) (lf 116558434312338)) (node (lf 10671546511) (lf 136903762043033) (lf 138548666662936) (lf 10671546511)) (node (lf 96768768655502) (lf 127558852821158) (lf 131954281152576) (lf 96768768655502))) (node (node (lf 13624270987) (lf 106115490054320) (lf 68727329366077) (lf 13624270987)) (node (lf 100615985488007) (lf 62128917192783) (lf 3457383) (lf 100615985488007)) (node (lf 6509764625) (lf 1810525) (lf 113260301500446) (lf 6509764625)) (node (lf 132504104607889) (lf 129758144512202) (lf 133054732320846) (lf 132504104607889))) (node (node (lf 43433863667727) (lf 1745091) (lf 3547567) (lf 43433863667727)) (node (lf 32437673615379) (lf 133605361377491) (lf 3375481) (lf 32437673615379)) (node (lf 1450151) (lf 9298167940976811278492) (lf 13087653934) (lf 1450151)) (node (lf 31339772796951) (lf 1657386792527724592) (lf 128657893703776) (lf 31339772796951)))) (node (node (node (lf 1597587) (lf 12953526425) (lf 139104664576213) (lf 1597587)) (node (lf 3422740499) (lf 14564335817) (lf 3424567) (lf 3422740499)) (node (lf 121508719730829) (lf 14430036119) (lf 138548129792016) (lf 121508719730829)) (node (lf 4094042157) (lf 133606435250403) (lf 128655343566906) (lf 4094042157))) (node (node (lf 10268778631) (lf 103366643826842) (lf 136904768684216) (lf 10268778631)) (node (lf 30238650327047) (lf 15906480331) (lf 3293523) (lf 30238650327047)) (node (lf 4362330141) (lf 136904298930377) (lf 105563585773596) (lf 4362330141)) (node (lf 62125695688749) (lf 66528037642343) (lf 1753155) (lf 62125695688749))) (node (node (lf 1155085) (lf 12953518256) (lf 139104597410012) (lf 1155085)) (node (lf 7895918115861830975622) (lf 123709085556881) (lf 3244397) (lf 7895918115861830975622)) (node (lf 811043) (lf 139103053766861) (lf 126454441230366) (lf 811043)) (node (lf 32439284424723) (lf 129207784521898) (lf 1753189) (lf 32439284424723))) (node (node (lf 96217938927759) (lf 116561924391106) (lf 3473695) (lf 96217938927759)) (node (lf 102814874558611) (lf 14564368595) (lf 3187075) (lf 102814874558611)) (node (lf 1515697) (lf 1843359) (lf 123156980039726) (lf 1515697)) (node (lf 101717107957911) (lf 132506990739632) (lf 138553498501216) (lf 101717107957911)))) (node (node (node (lf 4764917767) (lf 1116998273120780440) (lf 138555110105300) (lf 4764917767)) (node (lf 12013707411) (lf 8560262142083443769480) (lf 3522875) (lf 12013707411)) (node (lf 990895282651873420) (lf 66526963769417) (lf 102264782405656) (lf 990895282651873420)) (node (lf 1433647) (lf 860261) (lf 13087801408) (lf 1433647))) (node (node (lf 13490069641) (lf 33539064438813) (lf 1024059) (lf 13490069641)) (node (lf 118207768879251) (lf 15906611405) (lf 3490145) (lf 118207768879251)) (node (lf 6509813785) (lf 9150593986187843240136) (lf 128653330300956) (lf 6509813785)) (node (lf 12953460911) (lf 15638257865) (lf 15436636262) (lf 12953460911))) (node (node (lf 112159850864778) (lf 1630403) (lf 3162371) (lf 112159850864778)) (node (lf 828746454143238280) (lf 132505178546321) (lf 3441009) (lf 828746454143238280)) (node (lf 12282355879) (lf 139103322218701) (lf 136350046027806) (lf 12282355879)) (node (lf 133602945163411) (lf 132507057873101) (lf 16242098290) (lf 133602945163411))) (node (node (lf 7600842271574581174410) (lf 127008023060679) (lf 3309861) (lf 7600842271574581174410)) (node (lf 120409073885339) (lf 14832836821) (lf 83572547584016) (lf 120409073885339)) (node (lf 1908921) (lf 1761487) (lf 131953073193006) (lf 1908921)) (node (lf 101167352037526) (lf 1990771) (lf 138554706460786) (lf 101167352037526)))) (node (node (node (lf 10134610055) (lf 3959840811) (lf 1693419988130136120) (lf 10134610055)) (node (lf 14161436819) (lf 50033081278475) (lf 3547567) (lf 14161436819)) (node (lf 17044242358287) (lf 136904298930391) (lf 119856968712216) (lf 17044242358287)) (node (lf 1360112928808026126) (lf 1612345848116297798) (lf 123158187999296) (lf 1360112928808026126))) (node (node (lf 11476770955) (lf 139101174472861) (lf 876635) (lf 11476770955)) (node (lf 100615582834823) (lf 1504246261309063182) (lf 3309923) (lf 100615582834823)) (node (lf 4362313753) (lf 6241869899) (lf 100066161770526) (lf 4362313753)) (node (lf 132503030849681) (lf 1117024664621465800) (lf 16644595832) (lf 132503030849681))) (node (node (lf 25840603750411) (lf 696397) (lf 3350935) (lf 25840603750411)) (node (lf 972878684850667656) (lf 8855378520966094717072) (lf 3277173) (lf 972878684850667656)) (node (lf 15503646887) (lf 139103053652125) (lf 1753123) (lf 15503646887)) (node (lf 4094074931) (lf 138554371817676) (lf 128657491050586) (lf 4094074931))) (node (node (lf 792713258540826760) (lf 127008023044231) (lf 3408175) (lf 792713258540826760)) (node (lf 8043492070650799079562) (lf 14832803989) (lf 102264245534736) (lf 8043492070650799079562)) (node (lf 32438747504683) (lf 1843297) (lf 105565330604086) (lf 32438747504683)) (node (lf 66524816023607) (lf 134156727894226) (lf 66524816023607) (lf 66524816023607))))) (node (node (node (node (lf 1597575) (lf 12416639129) (lf 112434676543674628493180980) (lf 1597575)) (node (lf 936845489248239752) (lf 14564270279) (lf 3195187) (lf 936845489248239752)) (node (lf 121506572230797) (lf 14430134471) (lf 123154966773776) (lf 121506572230797)) (node (lf 129205167022219) (lf 123709823844560) (lf 14362820666) (lf 129205167022219))) (node (node (lf 13356032135) (lf 103916399648923) (lf 136905574121688) (lf 13356032135)) (node (lf 116558702747794) (lf 7315628109) (lf 3457359) (lf 116558702747794)) (node (lf 87421510402190) (lf 136904298930389) (lf 86871887822876) (lf 87421510402190)) (node (lf 96218677297294) (lf 127558852591782) (lf 133053792796736) (lf 96218677297294))) (node (node (lf 11476885643) (lf 106115490054320) (lf 139104664527069) (lf 11476885643)) (node (lf 118209782210711) (lf 62127843434513) (lf 3506535) (lf 118209782210711)) (node (lf 6510092313) (lf 53332555817045) (lf 14362591262) (lf 6510092313)) (node (lf 1080969475564880016) (lf 129758144512170) (lf 138552290541646) (lf 1080969475564880016))) (node (node (lf 96216999387275) (lf 1679561) (lf 3391763) (lf 96216999387275)) (node (lf 32437673615371) (lf 133605092909203) (lf 3424633) (lf 32437673615371)) (node (lf 1515687) (lf 1843419) (lf 113261375242286) (lf 1515687)) (node (lf 1396146674501828646) (lf 1657386792259289136) (lf 131956428636256) (lf 1396146674501828646)))) (node (node (node (lf 106662426919046) (lf 16711688377) (lf 139104933028053) (lf 106662426919046)) (node (lf 82814444134824463330082835) (lf 15638077641) (lf 3473719) (lf 82814444134824463330082835)) (node (lf 846763051944411276) (lf 972895731106496662) (lf 85772107743256) (lf 846763051944411276)) (node (lf 7315267629) (lf 128658297348290) (lf 133053390143546) (lf 7315267629))) (node (node (lf 110511187370119) (lf 103366643761306) (lf 1024115) (lf 110511187370119)) (node (lf 10256524826167014998022) (lf 13758980237) (lf 3318163) (lf 10256524826167014998022)) (node (lf 6509813789) (lf 123709622395033) (lf 14362574876) (lf 6509813789)) (node (lf 35737416622097) (lf 13282160193960349040712) (lf 1753283) (lf 35737416622097))) (node (node (lf 86321394720907) (lf 614467) (lf 139104597409980) (lf 86321394720907)) (node (lf 1253401) (lf 132505178579089) (lf 3342701) (lf 1253401)) (node (lf 1315106070263595042) (lf 139103053766813) (lf 128653464518686) (lf 1315106070263595042)) (node (lf 92487031319405306755432466) (lf 1941613) (lf 15436791910) (lf 92487031319405306755432466))) (node (node (lf 96217938911371) (lf 1630279) (lf 3490079) (lf 96217938911371)) (node (lf 120407060603027) (lf 14832804051) (lf 3219847) (lf 120407060603027)) (node (lf 1450121) (lf 1794263) (lf 11677769774) (lf 1450121)) (node (lf 100617327796375) (lf 132506990543024) (lf 133056611369066) (lf 100617327796375)))) (node (node (node (lf 10134560903) (lf 1531963) (lf 2039929) (lf 10134560903)) (node (lf 10403111059) (lf 1663051) (lf 3350935) (lf 10403111059)) (node (lf 8117414155484147122316) (lf 66526963769369) (lf 105563317338136) (lf 8117414155484147122316)) (node (lf 1360113478899417126) (lf 893029) (lf 113262583201856) (lf 1360113478899417126))) (node (node (lf 900803498022609030) (lf 106115557187741) (lf 942187) (lf 900803498022609030)) (node (lf 87421443301511) (lf 15906480269) (lf 3514795) (lf 87421443301511)) (node (lf 4362330129) (lf 8265118743802991411352) (lf 133051376877596) (lf 4362330129)) (node (lf 11879702673) (lf 16712081641) (lf 15705071722) (lf 11879702673))) (node (node (lf 1171471) (lf 1663171) (lf 3187075) (lf 1171471)) (node (lf 972861642219094152) (lf 132506252353681) (lf 3457393) (lf 972861642219094152)) (node (lf 11745419399) (lf 123709890863261) (lf 138549069316126) (lf 11745419399)) (node (lf 133603213598867) (lf 139104127639757) (lf 16644751480) (lf 133603213598867))) (node (node (lf 7600842271574581174406) (lf 118210990497927) (lf 3326245) (lf 7600842271574581174406)) (node (lf 102815008776339) (lf 16443449557) (lf 85771570872336) (lf 102815008776339)) (node (lf 1908873) (lf 1761439) (lf 133052584837166) (lf 1908873)) (node (lf 100617260679318) (lf 134706483716307) (lf 100617260679318) (lf 100617260679318)))) (node (node (node (lf 11208351879) (lf 3959840795) (lf 1693419987324829752) (lf 11208351879)) (node (lf 7748434236364146507923) (lf 129207314784459) (lf 3178821) (lf 7748434236364146507923)) (node (lf 1288046537603203086) (lf 123709622509721) (lf 123155503644696) (lf 1288046537603203086)) (node (lf 792729753094504590) (lf 1612345848116297766) (lf 12885729344) (lf 792729753094504590))) (node (node (lf 13624254603) (lf 138551351550138) (lf 876603) (lf 13624254603)) (node (lf 118207768879239) (lf 1504246261309030414) (lf 3342691) (lf 118207768879239)) (node (lf 6509797401) (lf 6107521051) (lf 102265185058846) (lf 6509797401)) (node (lf 12953460881) (lf 1925227) (lf 14362984526) (lf 12953460881))) (node (node (lf 43433863536651) (lf 11953940565911115726914) (lf 3449251) (lf 43433863536651)) (node (lf 972878684850651272) (lf 12470512453668838203458) (lf 3309941) (lf 972878684850651272)) (node (lf 15503515783) (lf 9298167940976811344076) (lf 102266258800686) (lf 15503515783)) (node (lf 7852204085) (lf 138554573168844) (lf 133055537627226) (lf 7852204085))) (node (node (lf 936828446616682632) (lf 7896134315035445444742) (lf 3440943) (lf 936828446616682632)) (node (lf 8043618172539877081226) (lf 16443416725) (lf 105562780467216) (lf 8043618172539877081226)) (node (lf 32438747488267) (lf 1585320401323098192) (lf 14362787894) (lf 32438747488267)) (node (lf 66524279136281) (lf 134156727894194) (lf 66524279136281) (lf 66524279136281))))))
set_option maxRecDepth 65536 in
private def p2242575 : Prog := (q (q (q (q (q (q (q (q (q (w 0xaea1cbc39707a1 0x13cc26045f7858a 0x17ee274847e8bf3 0xeb42f545fd8986) (w 0x10c03845ff8bc6 0x180e27484e68c03 0x139e27384e909a9 0x9b2302c38d0745)) (q (w 0x13cc23d43238646 0x181e1d6841888f7 0x134a262c4610989 0x1194238460989e6) (w 0x128427184cc88e3 0x69a1e8c25f07a2 0x11ec26944a18306 0x10f421f8588899b))) (q (q (w 0x4ec09b850689c7 0x18360eb800e8c17 0x1302307c1fd03cd 0xb2413644c18c12) (w 0xfaa164c2850502 0xc94216461187a6 0x16ac11b85908c27 0x8f411d85828c2b)) (q (w 0x16bc00746158c2a 0x186625b84b48c2f 0x932253c4d9094d 0x12dc25444d98382) (w 0x123230dc4830953 0x3cc007445f88be 0x10cc2c840ef81de 0x13c424940f38b12)))) (q (q (q (w 0x162c11d85ec8927 0x161407785888c3b 0x16162d8800e81df 0x3bc07a80ed01e2) (w 0x187e2ca800e81df 0x9b2310c5b3001d 0xc8a1a8c35506a2 0x118424043238636)) (q (w 0x120624d819b06ab 0x1212244c4f30911 0xd34136448588ca 0x118e231846e869b) (w 0x16042ce81fd0bd5 0x126e24f825e88df 0x11760a7845d08ed 0x10aa23bc041034d))) (q (q (w 0x11c11544f38812 0xf641f74623845a 0x12362fd848c8c4b 0x93419881710859) (w 0x42c05345fb8406 0x11042ee410b85fa 0xea2271c4e30b1a 0x8ba313c25504b6)) (q (w 0x3a23bc18108ee 0x41405346298aca 0x68a315c09305fa 0xb241f8462d8302) (w 0x2cc0e881f28593 0xa3414883f08c5f 0x118623084d68c63 0x92a26bc2b307bd))))) (q (q (q (q (w 0xf8a319c21502da 0xacc1ee44cd899a 0x14ba31ac3f107da 0x72411546378286) (w 0x13b422a463982f6 0x53c00084730c77 0x18fe09585068c7b 0x29a20ec3170839)) (q (w 0x1154000464185f2 0x4a428f445588ae 0x190e09f852688af 0x1072232c4650929) (w 0x1241e6441d83fe 0xf3c1e34495808e 0x1141e6464582f6 0xa842df46478086))) (q (q (w 0x192e1e983c68c93 0x1132252c6090949 0xd2c1a6460987a6 0x13362668198869b) (w 0x1936293814109f1 0x193e2a581310a0d 0xf6a328c1650345 0x51428143e987d2)) (q (w 0x195611c84508ca7 0xfba261c4e90985 0x9b2274c3eb02e2 0x9b232bc2f70526) (w 0x104c213432d865a 0x196e24484d28cb3 0x197621381750855 0x127a28cc519001d)))) (q (q (q (w 0x18ee12f80010c76 0x197e0e581cd0c79 0x1986125816d0491 0x7da168c2d104d9) (w 0x74c11841f783a6 0x199617b844c8cc7 0x9b2333c1530b9d 0x9ac1b24035806a)) (q (w 0x12dc26d436386c6 0x12de17d83fc86cb 0x18ea334c1d30805 0x9b231dc299053a) (w 0xcb2194c32f0652 0xb2c1684327864e 0x69e32881a685a3 0x12d2196c3d70789))) (q (q (w 0x74c1ff432f86ca 0x13ec018851286cb 0x15b429d8139026a 0x19461bb8568896b) (w 0xda42b444b5896a 0x15b225ac4b50cd7 0x14ec2b48369026a 0x14a2336c6510a26)) (q (w 0x19be09780df0146 0x834338c13b0ac1 0xda418d856d0cde 0x19b425a853b0ad2) (w 0xdbc2b4431b8ca2 0x19461ba8568896b 0x198a336c2c507c1 0xec41d24663830e)))))) (q (q (q (q (q (w 0x19ce0df824c8cdf 0x92233ac12f0a51 0x81c0fa4677847a 0x8dc124467982b6) (w 0xf7c0af866e8cf7 0xf84260839c8cdf 0x18321cec3ad058a 0x240c444c1830e)) (q (w 0x834126467d83b2 0x124624e84908cff 0xcbe1f0832f06fd 0xf9224ec2090859) (w 0x10cc2bd4681858a 0xc6c13683d70d07 0x19ac2b6431b8aca 0x1a1e25a856a8d0b))) (q (q (w 0x13b424f431b8636 0x19fa24fc25f0972 0x158427d8513038a 0x12e609d8139026a) (w 0xecc1d281670859 0xecc0ae83a489db 0xe94013827e8d13 0x5ac1d4468b8746)) (q (w 0x1132347c3a30d1b 0x128c12f46918812 0x128e20a83fc84bf 0xf42338c2390ce1) (w 0xd2c22643d1831e 0xf1402582a48697 0x8c0f84693878e 0x96c1c8469583e6)))) (q (q (q (w 0x1a5e04a80a68723 0x9fa175c25905d5 0x95c152427f84aa 0xa0612a8280854b) (w 0x101a1cac395075d 0x52c0e743998732 0x73e12882de8297 0x19e20a6c14d0715)) (q (w 0x93c31d4251817a 0xb2612a82c8849f 0x216fc4590001 0x119c047400188b6) (w 0xe2e239814e811f 0x64a0a7c475029d 0x13c4047419388f2 0xebe2778486811f))) (q (q (w 0x11aa203c4d10975 0x12bc2564459895e 0xb7e25782de88b7 0x212fc4af04bd) (w 0x94c0a64001892e 0x96c1c7414d8726 0xe3e12d800e84a7 0x3a1c9c2b307d1)) (q (w 0x16d400743e98a86 0x11ae2dd800e88cf 0x3a239c5b9001d 0x11c0c544758b6e) (w 0x8b402380fc88f3 0x125e1ec84e8890f 0x100a256c2ef096d 0x8b2178c3ff05e2))))) (q (q (q (q (w 0x27417544af81d6 0x600084be896f 0xaea25dc23908a5 0x92215dc3e1094a) (w 0xf7c1e244d1841a 0x13c600f800e89df 0x13a22dac3770a75 0x9b2274c3c50552)) (q (w 0x114c1adc35b06ba 0x4ec2948561047a 0x16d41aec565025e 0x10f42b9831b0af6) (w 0x19922dac5690ad6 0xc1c34745b985ea 0xddc25c853a8b77 0x19960e2824a8c77))) (q (q (w 0x19e61f7828f07d9 0xe6234cc38d0789 0xff234dc41f03be 0x106234ec40d05c2) (w 0xed430244198d36 0x158433984fa876b 0xf1234dc1430282 0x144a34fc3d5053e)) (q (w 0x4fc34d8561041a 0xa9c1e8469b8286 0xa9e1d683e107ce 0x4521e8c6750a75) (w 0xa241d24675809e 0x8e411742898752 0x1a8e07a822c8d43 0x113a19ec33d06fd)))) (q (q (q (w 0x9b2352c22d07f2 0x97420c46a784ee 0x117426784e1072e 0x181c20f818f03be) (w 0x12c4230860307ce 0xeb41bf832f0966 0xa341488610831f 0x137c301841883bf)) (q (w 0xd1c153825f09aa 0x9761d6818f0692 0xaec0a68299093d 0x97e16283ad073a) (w 0x97c1e7867108a5 0xa9e13a83b484bf 0x3c4027823b0229 0x1a6c09c852909f6))) (q (q (w 0x10cc2bd84410abe 0x2fc31480bb0a76 0x2ee18b8513016a 0x4ec06e820d0ac1) (w 0x3c433a402f805e 0x4ec29484fb0c2a 0xbc314869b0272 0xb9c21984410abe)) (q (w 0x15dc1bb853b061e 0x97a15dc56b0872 0x144c05d82bb04de 0x9741888313062e) (w 0x16d414182a70ae2 0x14ec31d8575058a 0x15642b1856f06ee 0x15ec220855f0af2))))))) (q (q (q (q (q (q (w 0x15dc21e85730866 0x15a425a856b0872 0x9761fb844e8177 0x61c12fc0f1045d) (w 0x15ec18d835c8577 0x15ac21e85730866 0x15a41bb853b096a 0x2fc05a8628865f)) (q (w 0x3b4050809e868f 0xc3c13b86290c1a 0xc4418b8513068e 0x12e42ba82c5031e) (w 0x15e42ac856f0aca 0x15c41bb853b068a 0x15a421c8577054e 0x10cc2bd823b0576))) (q (q (w 0x9a41be826706c2 0x10f42b980bb065e 0x12d42b584410abe 0x97612e8692813f) (w 0x63c18b802f0a25 0x9741e98575058a 0xb9c18483010c52 0x15c411d82bb013e)) (q (w 0x99c13482a706c2 0xd141bb853b065e 0x15dc2bd85730176 0x10e4219843d0abe) (w 0x15a425a856b0882 0x15642b7856506fa 0xbaa017c5790572 0x8b204fc2a50012)))) (q (q (q (w 0x74c0f840bb88f2 0x37c04880a6831f 0xbc342409181ba 0x97625283e4805f) (w 0x9de190831904d9 0xa9e199832b04d9 0x158411e82110491 0x4d409d85290a26)) (q (w 0xf5c13642b9825e 0xc6614f832c8613 0x8ac117809b03b5 0x9a414786588643) (w 0xcbe3418686865b 0x15a41bb82b90a75 0x19ac017856d065e 0xae618183a2805f))) (q (q (w 0x1972197c34d0d21 0x12dc1ff43458812 0xb8c1fe434787fa 0x77c2dc826c8693) (w 0x9ac19a41df87a6 0x75c118433584ce 0xbc32885668463 0xd7613583da805f)) (q (w 0x8b20f0c1e10835 0x10841f5437f8c1a 0x104a1cbc3d9089a 0xe8e214839d85ee) (w 0xf321dac023001d 0xd4c13643eb871a 0xb3c312435386ae 0xbdc17683fc87ef))))) (q (q (q (q (w 0xbde03581a485db 0xa9220cc1590749 0x11e61e683c7055a 0x46224fc1bf0cfd) (w 0x1a62252c1150126 0x5640d044b187be 0x8bc04d822a8967 0x14cc096854a8137)) (q (w 0x12de04c800e896b 0x147225cc1d90805 0x9f41d444cf828e 0x137e0c483cc89ab) (w 0x138624c848903cd 0xea2225c44b0825 0x185a27dc01f0042 0x18f2061c0c50186))) (q (q (w 0x762062c17d02fe 0x113c15583cb044a 0x1142155c3d7089a 0xd0c1e682250682) (w 0x96413b834703b2 0xffc1fe809d0556 0x102432e82ed0812 0xf1c15683cc8557)) (q (w 0xd061808346855b 0xf2e17683fd053e 0x11362cc81b10999 0x16e02d806509f1) (w 0x16c2a280590a01 0x21c2e9844d00b3 0xc6c1a3837106e6 0xf1418083cf056e)))) (q (q (q (w 0x964176826d0756 0xa440b8817707fa 0x60c11282470796 0xbb4136842502f6) (w 0xa440ec817104b2 0xc6e1ff83fd013a 0x16742a0813909fd 0x9b418d82ac8797)) (q (w 0xbb41fe82590522 0x99c10983368637 0x10941a184ee884b 0xbb415582e506ce) (w 0xd041fe831b0852 0xb62172c2ed07fa 0xd0c1b883c50566 0xff41808385068e))) (q (q (w 0xace172828d05da 0xeec318816d0851 0xc041a3869f04da 0xff412c82ed0566) (w 0xb1415e42b38cba 0xb960a1852685b3 0xc6e15683df078d 0xd062cb80650a81)) (q (w 0xa5c1e7825d0bed 0x97616283cd078e 0x13c21a1c36d0a9d 0x26c0d181a10082) (w 0x5242a54425845e 0x113c17d8410889b 0xddc2cc44cd88a6 0x1406144827e89e3)))))) (q (q (q (q (q (w 0x682289c38d0749 0xbaa294c16d02ce 0xddc228840105de 0xb4616883f085df) (w 0xaf22acc3d307d9 0x1024227424f849e 0x37432080d48abf 0x9322b1c0b7005a)) (q (w 0xf6a2b2c20d036a 0x6040d34567856a 0x3dc0588126834f 0x15be0c184788ad7) (w 0x9322b8c1830799 0x159c2284573841e 0x60c31a4567889e 0x15de0ab82f68aeb))) (q (q (w 0x6dc0ab806b033d 0x138627082428af3 0xb3616682d304d9 0x12dc00e80230349) (w 0xd822bdc1f503e2 0xd6c1588351069a 0xeb41f1435185f6 0x91a2dcc1b10b6b)) (q (w 0x10e42a445f78472 0xd4422946158aa6 0x51c2a04351889e 0x51c28846258a22) (w 0x18d610785f68c53 0xe5a172c23b05c9 0x1442165c3270596 0x190c2884145828a)))) (q (q (q (w 0xe5e16a826c864f 0x18ee14882870c09 0x5640ec800909bd 0x13041d883a502ba) (w 0xe342a183cd0962 0x9ee13d85468963 0x18f6220836f0a91 0x6240ac828904fe)) (q (w 0x14fc025827b071a 0x9f42a34641800a 0x12c32083e90c87 0x1904321860c8c83) (w 0xbaa320c04b0a86 0xfa2321c27f000a 0x190a328c27d05ce 0xfa214fc26d053e))) (q (q (w 0x99c13c869305d2 0x100c1788651053e 0x150c1e1804b0c82 0xfa214fc27b071a) (w 0x27e04f82e90546 0x24024822f03b1 0x15040d8825c8093 0xa941b382470a96)) (q (w 0x5740ac853b0092 0x11242a8816702ca 0xff420184a307a6 0x9d413c8289013e) (w 0x9ec2a2826f04d2 0xe3414f82ad078e 0x141b7827e8093 0x97433783e884bb))))) (q (q (q (q (w 0xa8c17183fd081a 0x12413683c704f6 0xe342a1829f055a 0x9e6219855684bb) (w 0xa94001827f0d3a 0x124136825d0a92 0xe342a1829f055a 0x1a74258404984f6)) (q (w 0x9761c6826b05e2 0x5741d2817503e9 0xc2c20a83ff03b2 0x97413683d70946) (w 0xc004818704fe 0xf3434c827b0a86 0x128a14fc38d0092 0x9f4328825d0612))) (q (q (w 0x12434c838d0a86 0x202024c29f0a8e 0x6740cb80590352 0xb1c1f8855080b3) (w 0x20427c805b057e 0x20613a854680b7 0xa1c27640498092 0xa7e024838d04bb)) (q (w 0x194414f83b30d15 0x12413d838d0a86 0x5642608188853f 0x150c1d983a5004e) (w 0x9b41568049071a 0x100c024840b0a86 0x20614f8081071a 0x2041fe86510a8d)))) (q (q (q (w 0x1a241554081871a 0x1a24024429f871a 0x97413642a3871a 0x102c0ec84c1055a) (w 0x24001838d0a86 0xacc15180490102 0x976024838d0546 0x5a402d861b00b1)) (q (w 0xf426b853b02ca 0x5442a2817b030a 0x9b413a809e80b3 0x9ec2a183cd055a) (w 0xbc420180810006 0x16202dc38d04ba 0x1a64323827b04de 0x16c1d983a50096))) (q (q (w 0xe34024829f0102 0x9b431884ec80b3 0xe940b2805907aa 0x16c02586990766) (w 0x124040825d05e2 0x1812024c38d0a86 0x1261c680490d1a 0x146a02cc2050859)) (q (w 0x93202dc5cb062e 0x27e0da80818402 0x68202dc05b0bad 0x2fc06e425d8086) (w 0x9740d2427b805a 0x5c40b581a484bb 0x1be037862c853f 0x8b41178181096d)))))))) (q (q (q (q (q (q (q (w 0x846108867a8547 0xb1e305844d09f1 0x112a171c3d708a5 0x31c06142e985f6) (w 0xbee16383ca8187 0x1da184c40d0695 0xa9203ac0750006 0x1de1e283c70096)) (q (w 0xbba185c0050ac5 0x12fc0a642ef86e6 0xd2e15482a4862f 0x6221e1c4ad068d) (w 0x12e1e383c50096 0x3f21e3c5010751 0x25c11640fd812e 0xf2e0da8246812f))) (q (q (w 0x13ba1e6c1830849 0x102e12d825704c6 0x13e40a186730a81 0x74c115444b8282) (w 0x4f609e8526889b 0x159c266835d0821 0x94c13e83a686bb 0x104619880cc84fb)) (q (w 0xea2209c1d30825 0xe8c02c44b1861a 0x112c106851080b3 0x152c11b8527027e) (w 0x10a41ce842c8747 0x120624082428897 0x12de103815503e9 0x135e1b783750b81)))) (q (q (q (w 0x10a2277c5fd0335 0xb3c13645018812 0x15160e085728a77 0x1522b1c2390455) (w 0xee08c81130076 0x147a02ac06b05f5 0x159e2a581198266 0x7aa2e0c15b03e9)) (q (w 0x3a045c08b039a 0x172a2fec0b5017e 0xca2305c54b06ee 0xc7c29783570b5e) (w 0x20c0b7807e863f 0x6ee0dd824a8c37 0x18b628181390a8d 0x6b4320c1fb08b9))) (q (q (w 0x194607686168c87 0x111620d844507c5 0x9b232cc0850a05 0xdc42df466b8512) (w 0x6160c281a28cdf 0x11521e3c4fb078d 0xcc421544fb81ce 0x19d609d85ca8ce3)) (q (w 0x161a341c3b70859 0x3a40934685886a 0xbc417540b18162 0xdcc2e440e98806) (w 0x115605684548d0f 0x14bc094867f0a35 0xf4c21f85d08d13 0x11042e4468b88a6))))) (q (q (q (q (w 0x172c348c3670d1b 0x16642c385470276 0x1a361b9868c8d27 0x1142349c6930b0e) (w 0x11042c3469b8812 0x19fc09f851a8d3f 0x1aa62e5823d0a5e 0x151c125823d0d11)) (q (w 0x1aa4125468986da 0x1a142ec8693036a 0x1a142ec81b50d12 0x10d42ec46858d26) (w 0x12b408b46898b0e 0x12e41b882eb05e6 0x137c0048047007a 0x11e342838d07d6))) (q (q (w 0x19ba08bc1a90cfd 0x39427d42eb80ca 0xbce055845481cb 0x47a1b8c14d073d) (w 0x1a342a3445585e6 0x16642e5813b095b 0x10341a444fb8b0e 0xd260a8828904da)) (q (w 0x183a346c38d0555 0x16e60a985b90cb6 0x2a408e81270a8d 0x65a08ec05701c2) (w 0xdcc2a34117822e 0xf8e1f185d28cb7 0xfbc33c83090a75 0x6ac2e9850307a6)))) (q (q (q (w 0x6ae0d485af035a 0x197c02ec05d0cb5 0x6740cb80130356 0x54c2ae85cd0b5a) (w 0x174c0e08558835b 0x2184c3ab075a 0xe7c1d0814d002a 0x101c26e83988003)) (q (w 0x106c20f814d0626 0x180c2618399873e 0x54c0d681e8880f 0x13142728398835b) (w 0x11fc0d6848f0912 0x17442eb8443080e 0x6b60e581530baa 0x6ac32f80610cb5))) (q (q (w 0x16b40ce819700ba 0x19ba030c55d0b9a 0x161c22085c904e2 0x17408f865a84e3) (w 0x53425e827105be 0x130c231839f0742 0x16b4030847f0906 0x87c0e681530aba)) (q (w 0xc2410e81ad03ca 0x11042e485d10baa 0x172c27d843f0876 0x161c34285690d12) (w 0xffa030c57f0bae 0x16b4000808903b2 0xe7c1c485d50aba 0x1a142b4857f02a6)))))) (q (q (q (q (q (w 0x9c404782de8113 0x45c0bf82210112 0x78c25e845b039e 0x534202805b0626) (w 0xe8420d841f0732 0xd5426284e5073e 0x79c247848b0912 0x172c221855d0b5a)) (q (w 0x15a42bf81530882 0x174421d83090d0a 0x13ec2eb8587087e 0x88a02dc0610d12) (w 0x124423281eb023a 0x12fc0a6839f0992 0x6740cb81ab0c82 0x17542e8855d0b9a))) (q (q (w 0x1164057408982a6 0x53400084bd01ce 0xe7c1d0808b002a 0x117c261822303d6) (w 0x22423e847f0926 0x7fc0a9855d0b5a 0x7ac179865a8003 0x5341cf84c90922)) (q (w 0x5f4320838b097e 0x16c0fd800102fe 0x16b40a9830900c2 0x15a42bf855d0b9a) (w 0x175c27d86890d0a 0x11042e4843f0ba2 0x197a000c5870876 0x16b40f4805d0026)))) (q (q (q (w 0x196200ac55d0b9a 0x18140d9828b050a 0x139420d83ab072a 0x117426580150912) (w 0x65c02b81a90356 0x15a42ae85cd033a 0xa0c2bf81cb0b9e 0xa2c10680dc802b)) (q (w 0xeac28d80a90c0a 0x117c20d841d03d2 0x15fc00a847f0c06 0xe3418c826d0c76) (w 0x16fa00ac5cf0b5e 0x15a4031868f04e6 0x17c32484de80b7 0x6ac02d865f0072))) (q (q (w 0x17342d6819d032e 0x15a42bf85870aba 0x724178826d0d0a 0x16bc1c686890632) (w 0x8f415080468073 0x4bc032852f0b7e 0xe42418463023e 0xbc4202801503ca)) (q (w 0x72410f821d07fe 0x1a2434285690afe 0xdcc2a3838d0b96 0x175421f85d10b9e) (w 0x161c22085c90876 0xbac2b4401589f6 0xbcc0fd838a8073 0x11c4248811f03ce))))) (q (q (q (q (w 0x174c2df82d90956 0xfac32582970542 0x6ac0bd817f0442 0x17342d6819b033a) (w 0x11042e485cb0aba 0x175421f85d1071a 0x1340c940478876 0x6ac2298115079e)) (q (w 0x14bc1c5823d069e 0x88c07080e301ca 0x3142ae85cd0b5a 0x7ac0fd80ad0156) (w 0x11ec249845f03ce 0x54023847d08fe 0x15fc2ae85cd0b5a 0xe42eb86890ad2))) (q (q (w 0x173c27d83730a8e 0x172421d85d50002 0x161c21f85d10882 0xe3418c83490d0a) (w 0x17242ea80010b9e 0x10fc220843b0ba2 0x634485870b5e 0x19ba00ac09d03b1)) (q (w 0x17e41e784d30cda 0xeac148839f065e 0x54c10784f30a02 0xaac34683890b9e) (w 0x10ec2e885c90baa 0x15142e9843f0882 0x15fc2c385af0002 0x172c34486850ad2)))) (q (q (q (w 0x5f40cb400189f6 0xc241b8404d831a 0x114202dc3f5077e 0x17e1a6826d081a) (w 0x12b2030c6870a8d 0x1a2c1f140638156 0x14bc23d834f09a6 0x6340c88235009a)) (q (w 0x7841cc404d8466 0x123c24484c509ca 0x4c16f408983ce 0x6740f5805d00c6) (w 0x16c26484850922 0x7ec320814f097e 0x54c184804d0112 0x15fc2ae85cd0b5a))) (q (q (w 0x4e2ea85d10886 0x79c0fc81bf0489 0x11fc09c845f0a06 0x86411985cb008e) (w 0x544144805e808f 0xc642a38039008e 0x4c2e7838d06e6 0x1a142b4857f0b5e)) (q (w 0x8cc27d85cb0d12 0x1744000821b0432 0x175422085c9087e 0xd32009c5870876) (w 0x1a6c27985010522 0x175400985d7041e 0x8cc220843b0b92 0x161c2d784fb0002))))))) (q (q (q (q (q (q (w 0xf4c1f740018d12 0xe61d883f08027 0x11e1c6840d0cd5 0x161a026c36d0a8d) (w 0xe5a02dc0010d22 0x9742bd405d859e 0xfbc33c835080bf 0x1a6c148835a80c7)) (q (w 0x11a045c4f30a02 0xeec216404787ae 0x16c1008692811f 0x1772062c6930ce6) (w 0x177a071c4310866 0x60412f40e5885e 0x39621980e481cf 0x45e29383730a61))) (q (q (w 0x17d208ec1b70aed 0x39607285e10872 0x17ba0a6c3b3074d 0x7ca0a7c439087a) (w 0x10f42f2417d840e 0x2ee05d822a82ff 0x94c12d83d7054d 0x140419583b3068e)) (q (w 0x63620482130cba 0x17020c8c1b10d01 0xd720c9c20b017a 0x29a0d5c22f030e) (w 0x1a5a049c09305fe 0xa0418741ad85fe 0x674246860e8367 0x73621a85e08397)))) (q (q (q (w 0x53c2ee84370bbd 0x7860788650839f 0x37406a82f90d2d 0x8b415d860c83c7) (w 0x7d400c81e283cb 0x37a00cc0bd0d2a 0x14c08841e3835a 0x7ae019808683cf)) (q (w 0x5f20e6c4410399 0x96c03b41fb83a6 0x101422785ec83ff 0x16d420d8445079e) (w 0x8cc20b85e30bfe 0x3c40768620841f 0x16cc109808a8433 0x180c269820e8117))) (q (q (w 0x66c240847f08f6 0xe92107c39b02a6 0x79210dc17502ce 0x135210cc5b30432) (w 0x8761c6815f82be 0x179c1e981c300c5 0x86410e85e3041e 0x187404585eb08de)) (q (w 0x46c09682c70a66 0xdd42e180650b66 0x10cc2f6858b005e 0x10f42f284390bd2) (w 0x160433a836f0bb6 0x42c06f40638276 0x1824018817503ae 0xd44170840d0802))))) (q (q (q (q (w 0x4c33c832304da 0x141c1e9855907ee 0x6a40d881af0bce 0x3040fd408b8b66) (w 0x17a42f2808b00c6 0x10cc21c843d0bda 0xdbc2ed802f0b16 0x176c220813b0cea)) (q (w 0x18e09d867506de 0x14c2045c4410bb5 0x18c030410b8286 0x46e031854680c3) (w 0x17620d7c0b70c2d 0x866030820f8866 0x3ac09380b703c9 0x87e109830a83cb))) (q (q (w 0xeb42a881c30ab1 0x72427080890756 0x15341fa81fd0886 0x157a044c54f0092) (w 0x3ac10f418d831a 0x15ac30b80b7024e 0xd6c171421f830e 0x11aa110c333054e)) (q (w 0x14da111c007001a 0x362110c2210286 0x76c1098221012a 0x49411684390446) (w 0x53c0c3821f0246 0x151c19d818d0642 0x18da06cc06300c2 0x10f42e8412581d6)))) (q (q (q (w 0xb417a80d6843f 0x114415a862b06c2 0x11e41c783f9089e 0x26c09080eb01f2) (w 0x26e1bc822b045e 0xf3c1e985b908e5 0x72434783c508ce 0x1c12a82570b7a)) (q (w 0x3ac0f2822d04b6 0xcd406b41e58ad6 0xe3c229802d06c2 0x3a420680930782) (w 0x61c090822905de 0x6bc09340938136 0x61c2b581e50126 0x36410f833b0136))) (q (q (w 0x18c01780610a8e 0x11441e083c28127 0xf1c2e74121889e 0x5440a9812107f2) (w 0x8b40e485d70396 0x5ec04980570246 0xde419d821f0136 0x18c01780610a8e)) (q (w 0x76c116409381b2 0x17ca04dc56b024a 0x134c21c85c50322 0xf3c1e9819908f6) (w 0x5ec04d8057099a 0x364049814f0642 0x18c017854706f2 0x1972030c57f00c2)))))) (q (q (q (q (q (w 0x10242af83d7054e 0x86403086928127 0x641c7847880c3 0x2e40fd80e48033) (w 0xfa204dc54706e6 0x61c0be80bd0166 0xe3a059c44d03a6 0x3dc074825302c6)) (q (w 0x74c0fb822d0c46 0xdcc05c81cf06e6 0x6206cc0630a8e 0xde407580f90452) (w 0x2e40f9862f06e6 0x161421c846a8033 0x8bc0c3819301d3 0x82c0c6862f0032))) (q (q (w 0x18c2a383730136 0x6ac07440f781b2 0x744266801907a6 0x7ec0be820704a2) (w 0xdcc05c80d901ee 0x1a4c031809b0a8e 0x10f42a7401980c2 0xddc1b7854900c3)) (q (w 0xdbc13c85488137 0x10e42a940d986ee 0x15242a1809301d3 0x183a049c37706de) (w 0x11ec24481970c72 0x52c1d7846881ef 0x7a404681dd015e 0x11fc008845f0c1e)))) (q (q (q (w 0x5ec076819707d2 0x22415d822b045a 0x90c0a182c70a4e 0x15340a980f70932) (w 0x7f421c85530092 0xefc06c80930aaa 0x14fc067853d0136 0x461bb836f0a92)) (q (w 0x4404d80b301d1 0xddc1b7853f0a92 0x46031802f0032 0x174a00cc2130d05) (w 0x10f42f840898362 0x1722046c0e30bc2 0x24e08d8373043e 0x7fa00cc2a70031))) (q (q (w 0xa3c22983510562 0x2242ac801307a6 0x440d4802f0432 0x24c08d837306f2) (w 0xf4c14783508113 0x36403085590026 0x6c42a885430352 0x2241bb836f0a92)) (q (w 0x46031802f0022 0x18da030c20f0b91 0x86400886930476 0xddc17280d88113) (w 0x2241bb853f00c6 0xffa008c01100c6 0x1a4a00ac3fd002a 0x1522044c011042e))))) (q (q (q (q (w 0xddc31e40938882 0x4600880630112 0x1da044c3ab0ab1 0x2be1e9809b89d2) (w 0x4603180110c15 0x18e20f864307cd 0x1662059c01109e1 0xdbc2cc40cf86ea)) (q (w 0x168c21e80e38b36 0x186419e82d881d3 0xc5a07bc2c50952 0x131c26d839f00c6) (w 0x10e40a980f709d6 0x126a031c3ad058a 0xa6414e833f08aa 0x3de23184a905b2))) (q (q (w 0x136c0ce864507c1 0xc4c18a80f70906 0x169416283ad00c6 0x167c15585a9015e) (w 0x16840a985930ab6 0x169c2cb83bf0afa 0xd12057c59b0872 0x8ec35240f9864a)) (q (w 0x47c09780e10a5a 0x12a419e82bc8237 0x13bc1cf41218c32 0x184400983ab0352) (w 0xe7c0d480888027 0x48424184c70336 0x18c2d280130586 0xefc0a9855b0b3e)))) (q (q (q (w 0x2ac056824e80c7 0xf4c009811b0586 0x118c25480f70b4a 0x54c2c9855b0b3e) (w 0x10e42d384410b06 0x15642d240138712 0xe7c0d483ab075a 0x4c24184c70336)) (q (w 0x16a40318313062a 0x169c057838901f2 0x165c1a0859b0872 0x16742cc837506de) (w 0x15f42d081530a82 0x16ac21980e28027 0x2cc074801300c7 0x3a2009c0110ac2))) (q (q (w 0x10e407140898022 0x100c26082ac8157 0x1a3c13a830704da 0xdec2c1869d043a) (w 0xe342ca833b0882 0x18c05585a701c6 0x22400980110166 0x166a009c011019e)) (q (w 0x2ac2d340638872 0x7ec2c140898022 0xdbc060859b0882 0x4400980890b32) (w 0x4e097852c8023 0x2262ea84370ba1 0x92a055c3770001 0x4bc29f40ad837e))))))))) (q (q (q (q (q (q (q (q (w 0x2ce0b78090815f 0x33e2a7843f0a7d 0x38e097813909ed 0x1642074c4350b19) (w 0x92a07bc43f0862 0x10c42ab40f98382 0x10fc2c5411b8a9e 0x932091c5e50243)) (q (w 0x38c32641258406 0x52e24f801081c7 0x53e126816503e9 0x38a05cc2030172) (w 0x52c07141638cf6 0x52e00886770156 0x141c055812b0a95 0x19dc0a58533093e))) (q (q (w 0x73407940ab8022 0x6055800106de 0x14ca049c0930a7d 0x38c2a580ab8c7e) (w 0x44106800081c7 0x171c21984d68003 0xdcc1bb806081e7 0x410682490472)) (q (w 0x8340b140618022 0x83433d80ab093e 0x4403083a3093e 0x4410682490002) (w 0xdec060814e8003 0x4400080b90406 0x127c31685ca80c3 0x405c806106de)))) (q (q (q (w 0xde431640018022 0x4008849f06ea 0x600083750b96 0x4621c84410b1d) (w 0x18609d81350a2d 0x442c4843b0bbd 0x2ae09d86288023 0x2e628e84390a45)) (q (w 0x143a0a5c2b909d9 0x53e1938135025e 0x146a0b1c0610a81 0x63c02c417d8ca6) (w 0x166100816502e2 0x13d20a2c1390289 0x5160a284f9026a 0x65400082010ce6))) (q (q (w 0x80426c418d86fa 0x646075822e831f 0xddc100867302f9 0xdf40ca8001031a) (w 0x6540008163031b 0xbf4052416386fa 0x58a0c9c10f022a 0x3a20b1c18d09e2)) (q (w 0x3a607b85f101ee 0x3ca07bc0a101a9 0xecc0a540f386ea 0x25e04c80968297) (w 0x2020cbc28d0659 0x10fc28a4081837e 0x4a429c419b8a42 0xa6c2e841ab8aae))))) (q (q (q (q (w 0x16d42738606835f 0x55412e41c9879e 0x19e03381848397 0x1502030c0610c49) (w 0x11042cd40138026 0x4ec29341858b06 0xfa2009c0130286 0x6120edc61f0276)) (q (w 0x125c13641858276 0x72e0dc81ca83bb 0x796143828b01b5 0xd61dc80350529) (w 0x24a0f4c2c10549 0x10140e44093830a 0x6920c2c45108a6 0xb9c20141c982da))) (q (q (w 0xb720eac1d503e7 0x3425c4197832e 0x1202006c25b04b2 0x193c28f41f78466) (w 0x4ec2d14145828a 0x4ec2cd41fb8bca 0x176c267859a83fb 0x46608c859c83ff)) (q (w 0x17b42ab813b0b55 0x7f60fe85488403 0x14c2101c1fb0a9d 0x8662a4820b825a) (w 0x14b428b81290a81 0x886099850e843b 0x82e2a4820b0b35 0x6ca111c1fd0bb5)))) (q (q (q (w 0x127204cc0050132 0xddc0fe41b3876e 0x1472115c3690bb6 0x4b41104235826a) (w 0x90e2b3859c8443 0x1594000424580c2 0x4c25a859c849f 0x94606084b68027)) (q (w 0x35a12fc3690002 0x166a138c0a1016a 0xda4045410b8216 0x22e10b83770126) (w 0x9ce1bb83690025 0x152a13ac49f01c5 0x9e60a7853308ae 0x9e41b4837704e9))) (q (q (w 0x9d6045836906ee 0xa0e26881bb0289 0x9d4143c23d0cc1 0x8d2045c1cd0116) (w 0xddc13c41cd8002 0x50c29a427586d2 0x2040a242798b46 0xa2e1bb814e8103)) (q (w 0x98c132836906bd 0x88409e851084c7 0xda41b1413d843a 0x886073837e843b) (w 0x162c09d83770a7d 0xa3604583690b06 0x3a0b0c16105ed 0xa3e07880ed81da)))))) (q (q (q (q (q (w 0x88a14bc00100c1 0x5640a6422386d2 0x39c0768220829b 0x886000824481db) (w 0x198214cc1350a31 0x4d428a429b846e 0xddc29f8565053b 0x22c14683690b16)) (q (w 0xa76000829c8543 0xda42c583770a7e 0x802150c08b0542 0x1092100c3770866) (w 0xda410081b5046e 0xa84046821d0306 0x16ac05585ec8403 0x8041bb80010866))) (q (q (w 0xa8410e829b06d2 0xa8609a85248403 0x8aa152c0ab0485 0x8dc141422b8402) (w 0x15241b485db039a 0x162410e822b06ee 0xa720e6c2010116 0x14fc09c84fd0376)) (q (w 0x2ba100c23d06ee 0xda42c5852b06ee 0x73414682010116 0x22e04583690b16) (w 0x3b2057c25d0c19 0x159a076c23b023a 0xbec07680010156 0x9cc045837706b2)))) (q (q (q (w 0x3b414b40ab839a 0x15042ce813909fe 0x9cc1ac80ab06ee 0x1472055c1cd0116) (w 0x158a076c521087a 0x1982100c239090e 0x22c055821d8472 0x6d4212408b839a)) (q (w 0xbea055c2390306 0xf142db41cd80fa 0x111c12d8257087a 0x9642d8826307fa) (w 0x972045c08b04b6 0x55424e822b82e2 0x98e1b485d484b3 0x17a2141c1c9005d))) (q (q (w 0x13c088428d8276 0x103c0b682d0852f 0x2661ba8098853b 0x142a146c2630519) (w 0x429142ab8292 0xca41c342ad828e 0x7a615481e88563 0x1672156c2ad0bd1)) (q (w 0x194141416382c6 0xa74216405780ae 0xb2a14ec3b7084e 0x1da14ec29d0702) (w 0x612154c3c50552 0x16fa0c2c3870622 0xe4215ac36b06d2 0x3c2b7828f0462))))) (q (q (q (q (w 0x6dc25980670af2 0x8c62d780c50306 0xa3e035802b0109 0x185c018817501ed) (w 0xfc42d780e70546 0xae60de828f03c2 0x4b4160c04d0b95 0xae429782c58286)) (q (w 0xf7215cc1bb0b32 0x21c0d082b70306 0x14bc11d803102d6 0xae433f8599058a) (w 0xae60de83f107de 0x496349812500b5 0x49a163c1bd0cfd 0x1bc05881a5076a))) (q (q (w 0x14bc2a380eb00da 0xb1c2cc81430276 0x49415c82d70b96 0xb02037c1bd0b5e) (w 0x15d2092c1470266 0x8e4126852902ea 0x6f409285990cca 0x16a037c06f0a36)) (q (w 0x16e0378693031e 0x146c09f81290581 0x93411b852f041a 0x3140e2866500df) (w 0x63c0928598831f 0x6f61b68000824b 0x416b817507e1 0x716092851b00b6)))) (q (q (q (w 0x63c15cc2c50b31 0x13c0188086831f 0xcc1a982b08583 0x20e0418085056e) (w 0xdac0de82c100f1 0xb162d780010106 0x21c06e82b70651 0x20c162802b003a)) (q (w 0x14bc00082d707de 0x49428d81c5031e 0x16e0e1805b0b5e 0x3140df806f0495) (w 0xca2041c2b900df 0x87a062c38103ce 0x14bc2e480790462 0xd5c0f340798106))) (q (q (w 0xe0c0db81ea824b 0x63e2d7811106a6 0x43401982a301ad 0x59c06f41c586a6) (w 0xac40db807b034a 0x1e4349818f038a 0xd9c1b585af018a 0x146c30b80a1024a)) (q (w 0x16641b685470266 0x63e041852f00de 0x12041d386670afd 0x7e40ba8167040e) (w 0xb4c03d827f01be 0x16bc08982b10466 0x35a03dc0a1024a 0xd4c0868033012e))))))) (q (q (q (q (q (q (w 0x314349836b00f6 0x4cc28d86170142 0x6c42d780830a5e 0x63c2b480650ba6) (w 0x16641b68547056a 0x186a03dc05b00de 0x1e403d81110706 0x20c29786170142)) (q (w 0x4cc28d836b06ce 0x1bc2cc836d0a8e 0xb040b680de80f3 0x4441a983830066) (w 0x4cc28d85af018a 0x151c041852f009e 0xce037859906da 0x8bc03dc23b041d))) (q (q (w 0xb040b7807f0086 0x13c01980a3059a 0x14bc34985af00f2 0x1724099851b0106) (w 0x16641b6854706ce 0x1ec08a403380de 0x1bc1b385c90d26 0x37203cc0830a5e)) (q (w 0x7403c831f02da 0xcc015807f010e 0x4cc28d80a3059a 0x1bc2cc836d0a8e) (w 0x1e62d780830a5e 0x1e402981090561 0x14bc2d780a3059a 0x151c099851b0106)))) (q (q (q (w 0x1e6037859906da 0x173c089815303ed 0x2141d381b10706 0x15fc0b681750ad2) (w 0x7405e81c900ae 0x35c0fc8023004a 0xac03c80c501be 0x4cc15a851b0066)) (q (w 0x174c2d7836d0a8e 0x14bc037859900b6 0xf240d740258106 0x66415e83cf02f6) (w 0x11841aa84a707ca 0x6c4032811f08da 0x2a4011801d0506 0xe141a580df01ae))) (q (q (w 0x3c407085d30586 0x16c15a80f50b92 0x4cc28d802b06d6 0x7842cc80eb0a8e) (w 0x1a4c041852f004a 0x5b406a403380de 0x14c03f8087003a 0xac2d780330562)) (q (w 0x3ac2a381330a36 0x14bc01281e10b32 0xce03786930106 0x41c06b801d00fd) (w 0xac019831f0706 0x3ac2a381330a36 0x14bc01281e10b32 0xce03786930106))))) (q (q (q (q (w 0xe9c2e78185041d 0x6a419885d702e2 0x21c1c38021003e 0x41408182cd00fe) (w 0xac01980a30202 0x151c2e481330a36 0x940f080eb01ea 0x1a4c02d85d30b5e)) (q (w 0x20c297806f0b32 0x2dc0d38616803f 0x3ac03681270162 0x4ec28d8547037a) (w 0x14bc00f85cb028e 0x1bc34985990106 0x5f41278598803f 0x7c28185cb0292))) (q (q (w 0x1a7c0b6867a804b 0x4c4297851b0cfe 0xd9c2a385c90256 0x9400f850306da) (w 0x166409b804c8057 0x7c28180250056 0xae0008336804b 0x11e2019c0630b4d)) (q (w 0x164126404d871a 0x8ec3304057840a 0x68c0b284a080b3 0x1b4155405b8306) (w 0x73c13185e900b6 0x18e14685530022 0x18e03182630559 0xca036c23b0321)))) (q (q (q (w 0x3940088063043a 0x50c036811680c7 0x1b612081fd0276 0x8ec28281b70799) (w 0xdb430a8219026e 0x16c4072806d0bb6 0x73c0c180630872 0x2ac019406d8022)) (q (w 0x73c072801100da 0xce03184390b62 0x1b61b681bd03fd 0x1b2022c04503d1) (w 0x1b601980630872 0x6f2037c23b095d 0x4fc2ed40338066 0x1b402c853106da))) (q (q (w 0x39400880330172 0x1722019c0630872 0x10e409a85db06d2 0x2e4019861500c6) (w 0x4411c8249041a 0x88c2e4401181ca 0x18c21c80110066 0xc7433880cc8023)) (q (w 0x1c402086a08067 0x15c31a81bf0c02 0x112a020c09f003a 0x7bc0f681d30456) (w 0xc14208802a80b3 0x18e1b486168057 0x18c31080010531 0x11d2031c1d107d2)))))) (q (q (q (q (q (w 0xe3c0318571086e 0x3c12b81d308d6 0x92031c0c303a2 0x912031c0630192) (w 0x7b4036c1450ce6 0x67c112824680e3 0x6342e54079836a 0x151414e82fa80f7)) (q (w 0xfca03fc00b0386 0x195c01b83d9059e 0x1fc0bc829301a6 0x7bc1db81b30852) (w 0x7b4031800b0006 0x9dc15380cc806f 0xdc1db844a80ff 0x9201bc1ed03a6))) (q (q (w 0xde01b8083818e 0x1c202bc6a100ad 0xc06683690106 0x1c60e8808300c6) (w 0x84403c83d10ad9 0x20c0f780410bf6 0x18a020c07103da 0x39c009405980b2)) (q (w 0x20c020802f00c6 0x21611d801280f3 0x104017805900f2 0x96403140418106) (w 0x1c40208331005e 0x10b40bb80908083 0x4f43388331081e 0x45415b83da80b3)))) (q (q (q (w 0xaec1ac80f108a6 0x20c01b806300b2 0xe1a038c1ed0492 0x144027807f032e) (w 0xc0788353022a 0xcc40f140518016 0x5dc028813d0ce2 0x74c038844b0776)) (q (w 0xdc041806303a2 0x7a028c1ed0492 0x14403682fb0182 0x1460f680830492) (w 0x64c068808f06b5 0xca038c10f022a 0xa440154033873a 0xba4215842905ea))) (q (q (w 0x4036402b8006 0x7b40418041032a 0x65c1b4801e80db 0x654028802b070e) (w 0x104c13580370082 0x20c03680330856 0x74c0e880630006 0x8ec02c401f83da)) (q (w 0x144036801f0472 0xa5a00fc08303da 0xae00982fb01e2 0x13c0bb817100f9) (w 0x732019c01305f6 0x112c0bb817106d6 0x10c00f808303a6 0xde0f68063007a))))) (q (q (q (q (w 0x1c4020c0590025 0x744114803d006e 0x92404180630016 0xdac009403783da) (w 0x7a01ec22f01e2 0xdc01e404386d6 0x7c04180630492 0x1a4019403783da)) (q (w 0x74c225804305f6 0x7c041806303da 0x7c11d8040803f 0x15c01b81ed0106) (w 0x7e01b8225044e 0x22a019c1870635 0xddc03d403786de 0x4040809f005e))) (q (q (w 0x7c0fa403d813e 0x1061b78088803f 0x56c104801f03e1 0x10602081ce803f) (w 0x10e2c1843f0b45 0x10c0fd813b0241 0x13f421f85088087 0x1461b384e2809f)) (q (w 0x15e295843f0a69 0x13c000823d0375 0x4bc09c819b00ae 0xdcc0678043026a) (w 0x138c07480510246 0x13e11d86a28087 0x3ec07180ad0025 0x13c0098239045a)))) (q (q (q (w 0x13e021837306ce 0x146085843d04f1 0x80a02bc17f0bb5 0x14403781fd087a) (w 0x146027804306fa 0x2ec252811d08e9 0xb3415880530c46 0x4dc20685210a12)) (q (w 0xd642a784510266 0x10c020823b00de 0x4b41a140538b6e 0x15c2d180530a6a) (w 0x82a029c04f00a2 0x6dc147405986da 0x3b428282cd0176 0x4cc09b840d01de))) (q (q (w 0xd642a48451045a 0x166c02c823b00de 0x15c029843d0b62 0x10c10b804100a2) (w 0x106021821d009e 0x148409483730235 0x6aa027c535041a 0x8dc106852506e6)) (q (w 0x144218804e80a3 0x10c11b8041011a 0x17941b6811a809f 0x6fc28481410256) (w 0x155a028c0410a6a 0x50409585ed06da 0x10c429c81bf0a1a 0x8dc027824d00a2)))))))) (q (q (q (q (q (q (q (w 0x10e33080430082 0x46c09d83670bd9 0x10404685ab06e6 0xd9c0fd404f8086) (w 0x10404683730236 0x106021804f0862 0x262021c40907f9 0x9a401a404f813a)) (q (w 0x99c1de403585aa 0xf41b4802480a3 0x15bc323805a807b 0x1661d8841880a7) (w 0x1da02dc0330add 0xf5404d406387be 0x11401f807c80d3 0x6740bd83eb009a))) (q (q (w 0x19415f84ab090a 0xe416182db01e6 0x5440b4816504de 0xbc1d885130c0a) (w 0xda434e826900b2 0x124135837506de 0x1dc34e83df06ee 0xe6135837506de)) (q (w 0xdbc03b869d07bd 0xa9201fc26b06ea 0xddc0ca81630002 0xc3a022c03d06d2) (w 0x17c00781ed0042 0x6e40aa81cb034a 0xb841328045005e 0x9a41788039009e)))) (q (q (q (w 0x4f2017c03f05da 0x12611480458226 0x16623c8495045d 0x402c80f90091) (w 0x32c187406580a6 0x89423c80030502 0x12e4029800100ca 0xe4027803f005e)) (q (w 0xda41bb836f06ea 0xbc41768269006e 0xbe17083fd05fe 0x8401381c901b5) (w 0x6e05f830f0036 0x60423b81650849 0xdbc017808c804f 0xdbc046402f8d3a))) (q (q (w 0x18414d814e8073 0x2ba027c377007f 0x56420c81710c4e 0x13e1b4804f0002) (w 0x60420c81710965 0xda402786210002 0x874251406583ae 0xddc34783070056)) (q (w 0x52c017803706d2 0x13c3108065014a 0x57c0eb802f06d2 0x13e2dd84028057) (w 0x4440a7402b8056 0x7640ae83a880cb 0x13c01582e7060e 0x57425881f4809f))))) (q (q (q (q (w 0x21c039406d8436 0xaa434c829f055e 0x11c0bb81710096 0x9b41d2800d09c6) (w 0xdbc1ba800d0512 0x24002802f06ee 0xff4015806d0972 0x1342714005809e)) (q (w 0xdd400281590312 0x1b425c800906de 0x128a002c02b009e 0xbc02780050296) (w 0xae2b98060800b 0xae01585730485 0x11e2ed84330bd9 0xda400081710055))) (q (q (w 0x6dc015404b86ee 0x1361b48377028a 0x13e0d681f3014d 0x3402685fd01b9) (w 0x9741ba836f00b6 0x12c0b8816b02ee 0x12e15984210846 0x1b615b82af0789)) (q (w 0x132037c1b70289 0x84c02640718c26 0x5b4015404d80e2 0x192038c36906ee) (w 0x19f40eb8229014a 0x1c421683010806 0xc6c031806d008e 0xbc01b836f06ea)))) (q (q (q (w 0xddc02683690002 0xfc023404b8096 0x5402d8001009b 0xdbc1ba804b082a) (w 0x12e1b4802f06ee 0xd94007801f0829 0x11200fc0330816 0xdc0c4823f092a)) (q (w 0x40528377007a 0x12c0ea801f06d2 0x3fa00fc31b005e 0x2940224033892a) (w 0x754019802f006e 0xdbc02d823f06ee 0x12c01e801f06ea 0x7e025801f04a2))) (q (q (w 0x100a019c23f0089 0x622025c2e703ae 0xdbc1ba8479009a 0x1361bb83690002) (w 0xdc01e86630065 0x24052849506ee 0x13401783690002 0xc1c01a81448067)) (q (w 0xda400083770602 0x1a4017800b04da 0x13400f836f06ea 0xc3c0b682c880b7) (w 0x16c2518277085a 0x9b41dc80330196 0x134001800b0012 0xbc1b483770002)))))) (q (q (q (q (q (w 0xdd400f8069000a 0x64015400986de 0xda40068015082a 0x14c0dc8377005e) (w 0xdbc00f80690012 0x1ac0a2400d86ea 0xddc02f800f040e 0x6940e581d506d2)) (q (w 0x240dc800d02aa 0x4ec2ca4009803e 0xf400485430b66 0xe41b48377001a) (w 0x29404a81f28013 0xda4127814e801b 0x56004867706ee 0x5410682870515))) (q (q (w 0xddc1b780930012 0x176c220858a802b 0xda41b780150033 0x18401e8242802b) (w 0x197200fc36904be 0x2420480430602 0xddc04284508057 0x2400a80370caa)) (q (w 0x8ec139403386d2 0x402980408073 0xdd41b7801506d2 0x4a01ec03307f6) (w 0x241b483770402 0x10600a804b06de 0xea021c03f0231 0xd61ec826d006a)))) (q (q (q (w 0x198401f80430a95 0xddc01e80410476 0xfec00a800906d2 0xa1416d40338066) (w 0xfb41f883d900ba 0x14a4000403b84aa 0x114c25d8225042a 0xf6c0c38058807b)) (q (w 0xfe001828104ce 0x724000824b0429 0xec01f860d0042 0x14017836904aa) (w 0x100c015837506de 0x2422480150cd2 0x2fc319402187fa 0x112401580150cd2))) (q (q (w 0x8418783fd0012 0x188410681da8083 0xda41bb80410196 0xc3c00a86690096) (w 0x406540418042 0xc3c020800308ee 0x5d401e84490042 0xda41bb816d02ce)) (q (w 0xac0258009006e 0xcc33483fd0806 0x8ec0594021802a 0xf6000847704ba) (w 0xdbc2c2843d08e9 0x242020c0150096 0xf401381690476 0x2fc02980410016))))) (q (q (q (q (w 0xda41b783750002 0x8400a8009005e 0xd402883da8017 0x9e0c5822f01fa) (w 0x9c01ac04900b1 0x6940bc803908a6 0xdbc00480370bee 0x14015840306ea)) (q (w 0xbc006830d0042 0x7401180070006 0x19a400580cb002e 0xddc00a804b0066) (w 0xdd41b780348007 0xddc017800d002a 0x186c0e34023806e 0xa5413681dd056e))) (q (q (w 0x114c01780230726 0xc3433080370012 0x32c00b801d000e 0x5402586690016) (w 0xcc201800302e2 0x8e401c400786ee 0x540048007002f 0xddc005800300de)) (q (w 0xee401d400386d2 0x9541ec81b904da 0x2e0308056800f 0x1641eb86a70981) (w 0x541ba836f005e 0xdc004845304aa 0x74330800a803b 0xda41bb836f002e)))) (q (q (q (w 0xc3c00a84030012 0x183200ec0330006 0x114c003803f04f6 0x740008005006e) (w 0xc187825506d2 0x5401984030042 0xbc1ba836f0012 0x79400d8280800f)) (q (w 0x4003823b009e 0x84001830f003a 0xbc1b4803307fa 0x541ba8009000a) (w 0x5400b80088007 0x1e10683ca800b 0xb40ab80550051 0x1c13980e70082))) (q (q (w 0xc0c182836906ee 0x5402980050006 0x18c2003c37506de 0xce413383db0372) (w 0xdbc1ba8053000e 0xac00a802f06d2 0x2400284530006 0x40224007806e)) (q (w 0xf6c02c82290cc2 0x541ba836f0c62 0xdc004800508a6 0x341bb83010806) (w 0x1c000833904ce 0xc1b4802b005e 0x1d40df8044802f 0x16426082290052))))))) (q (q (q (q (w 0x6e0b2800107b6 0x6c0ef81c10015 0x9841338293002e 0x1c000800d0672) (w 0xc0c201800508a6 0xddc0018301060a 0x24017803706d2 0xac00a837506de)) (q (w 0xdbc04980188007 0x6840c1836906ee 0x2d407b4005836e 0xda41228013000f) (w 0x96c08e800f06ee 0xc002816702d2 0xddc17d81b700ce 0xddc1b4822106d2))) (q (q (w 0x261bb801e800b 0xecc0a683030859 0x974003800e8017 0x9140db81610062) (w 0xda41bb82fb0026 0x14129825b02b2 0x9c400940078006 0xe9c13e8303071e)) (q (w 0x5d40b9821504ba 0xddc1b4800702da 0x1412981590012 0x84c12240078006) (w 0x1c1bb800b06d2 0x884001800504a6 0x1594001c37706d2 0x9d2000c3690002)))) (q (w 0x40018661047a 0xa82002c0d90007 0x41b782350866 0xc02380050006) (w 0xdbc008836906de 0x4a 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2242575 : (runProg 5 (evenMask 217) (s2242575,get4 s2242575 0) p2242575).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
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
  have Z2085 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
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
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h16 h31 h43 h61 h84 h86 h95 h111 h128
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u84 (R u82 Z901 82) 84)
  have u90 := (R u84 (R u82 Z907 82) 84)
  have u114 := (R u84 (R u82 Z909 82) 84)
  have u20 := (R u84 Z970 84)
  have u34 := Z1712
  have u98 := Z1713
  have u47 := (R u111 Z2382 111)
  have u125 := (R u61 Z3124 61)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u59 := (R u63 (R u61 Z3237 61) 63)
  have u55 := (R u63 (R u61 Z3238 61) 63)
  have u123 := (R u127 (R u111 Z3258 111) 127)
  have u119 := (R u127 (R u111 Z3260 111) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2242575 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u84 Z1425 84),(R (R Z2961 u123 123) u125 125),(R (R u1 Z18 1) u2 2)⟩,⟨Z402,Z1795,Z3540,Z402⟩,⟨Z702,(R u111 Z2197 111),Z3906,Z702⟩,⟨Z1063,(R u111 Z2462 111),Z4041,Z1063⟩⟩,⟨⟨(R u65 Z127 65),(R u61 Z1467 61),Z3111,(R u65 Z127 65)⟩,⟨Z486,Z1892,Z3635,Z486⟩,⟨(R u111 Z763 111),Z2257,Z3935,(R u111 Z763 111)⟩,⟨(R (R Z1177 u95 95) u119 119),(R (R Z2619 u55 55) u59 59),Z4073,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z231 65),Z1606,(R u63 (R u61 Z3140 61) 63),(R u65 Z231 65)⟩,⟨Z548,Z1988,Z3784,Z548⟩,⟨(R u16 Z792 16),(R u111 Z2303 111),Z3966,(R u16 Z792 16)⟩,⟨(R u84 Z1226 84),Z2733,Z4104,(R u84 Z1226 84)⟩⟩,⟨⟨Z317,(R u98 Z1730 98),Z3335,Z317⟩,⟨Z618,Z2093,Z3849,Z618⟩,⟨Z962,Z2377,Z4019,Z962⟩,⟨(R u18 Z1306 18),(R (R Z2880 u55 55) u64 64),Z4132,(R u18 Z1306 18)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u84 Z1429 84),Z2992,(R u65 Z28 65)⟩,⟨Z406,(R u98 Z1828 98),Z3572,Z406⟩,⟨Z715,(R u111 Z2209 111),Z3913,Z715⟩,⟨(R (R Z1070 u81 81) u86 86),Z2488,Z4055,(R (R Z1070 u81 81) u86 86)⟩⟩,⟨⟨Z139,Z1490,(R (R Z3119 u123 123) u128 128),Z139⟩,⟨Z512,(R u98 Z1932 98),Z3686,Z512⟩,⟨(R u16 Z778 16),Z2262,Z3943,(R u16 Z778 16)⟩,⟨Z1182,(R (R Z2646 u119 119) u123 123),Z4077,Z1182⟩⟩,⟨⟨(R u65 Z238 65),(R (R (R Z1655 u80 80) u95 95) u128 128),Z3221,(R u65 Z238 65)⟩,⟨Z558,Z2040,Z3792,Z558⟩,⟨(R u16 Z797 16),Z2331,Z3971,(R u16 Z797 16)⟩,⟨Z1235,(R (R Z2750 u119 119) u125 125),(R Z4114 u43 43),Z1235⟩⟩,⟨⟨Z330,(R u98 Z1736 98),Z3424,Z330⟩,⟨Z645,Z2109,Z3861,Z645⟩,⟨(R u84 (R u82 Z999 82) 84),(R u127 (R u111 Z2414 111) 127),(R Z4023 u43 43),(R u84 (R u82 Z999 82) 84)⟩,⟨(R (R Z1366 u31 31) u59 59),Z2901,Z4138,(R (R Z1366 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨Z88,Z1439,(R (R Z3015 u90 90) u114 114),Z88⟩,⟨(R u65 Z434 65),(R u98 Z1839 98),Z3579,(R u65 Z434 65)⟩,⟨(R Z719 u80 80),Z2223,Z3919,(R Z719 u80 80)⟩,⟨(R u18 Z1094 18),(R (R Z2538 u81 81) u114 114),Z4064,(R u18 Z1094 18)⟩⟩,⟨⟨(R u84 Z184 84),(R (R Z1499 u95 95) u125 125),(R u63 (R u61 Z3126 61) 63),(R u84 Z184 84)⟩,⟨Z539,(R u98 Z1942 98),Z3760,Z539⟩,⟨(R u16 Z782 16),Z2268,Z3951,(R u16 Z782 16)⟩,⟨Z1191,(R u84 Z2680 84),Z4084,Z1191⟩⟩,⟨⟨Z282,(R u34 (R u1 Z1668 1) 34),(R (R Z3226 u125 125) u128 128),Z282⟩,⟨Z595,Z2054,Z3823,Z595⟩,⟨Z917,Z2367,Z3977,Z917⟩,⟨Z1273,Z2778,(R Z4119 u43 43),Z1273⟩⟩,⟨⟨Z347,Z1765,Z3467,Z347⟩,⟨Z652,(R u98 Z2151 98),Z3875,Z652⟩,⟨(R u84 (R u82 Z1009 82) 84),(R u127 (R u111 Z2422 111) 127),Z4028,(R u84 (R u82 Z1009 82) 84)⟩,⟨(R (R Z1389 u95 95) u123 123),(R (R Z2910 u119 119) u128 128),Z4161,(R (R Z1389 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u61 Z1454 61),(R (R Z3092 u59 59) u64 64),(R u65 Z117 65)⟩,⟨(R u65 Z446 65),Z1854,Z3614,(R u65 Z446 65)⟩,⟨(R Z723 u80 80),Z2252,Z3927,(R Z723 u80 80)⟩,⟨(R (R Z1153 u31 31) u55 55),(R u34 (R u18 Z2561 18) 34),(R Z4068 u43 43),(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨Z194,Z1530,(R u63 (R u61 Z3136 61) 63),Z194⟩,⟨Z544,Z1958,Z3765,Z544⟩,⟨(R u16 Z786 16),Z2275,Z3960,(R u16 Z786 16)⟩,⟨(R u84 Z1215 84),(R u84 Z2692 84),Z4096,(R u84 Z1215 84)⟩⟩,⟨⟨Z308,(R u98 (R u65 Z1694 65) 98),Z3325,Z308⟩,⟨(R Z614 u80 80),Z2058,Z3830,(R Z614 u80 80)⟩,⟨(R u84 Z950 84),Z2371,Z3981,(R u84 Z950 84)⟩,⟨(R (R Z1282 u81 81) u90 90),Z2793,(R Z4123 u43 43),(R (R Z1282 u81 81) u90 90)⟩⟩,⟨⟨Z352,Z1782,Z3527,Z352⟩,⟨Z658,(R u98 Z2158 98),Z3897,Z658⟩,⟨(R u84 Z1021 84),(R u127 (R u111 Z2428 111) 127),Z4032,(R u84 Z1021 84)⟩,⟨Z1394,Z2947,Z1394,Z1394⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1426,(R (R Z2964 u123 123) u125 125),(R u65 Z24 65)⟩,⟨(R Z403 u80 80),Z1799,Z3542,(R Z403 u80 80)⟩,⟨Z703,(R u111 Z2201 111),(R Z3907 u43 43),Z703⟩,⟨Z1064,(R u111 Z2463 111),Z4050,Z1064⟩⟩,⟨⟨(R u65 Z128 65),(R Z1468 u31 31),Z3112,(R u65 Z128 65)⟩,⟨Z498,Z1898,Z3639,Z498⟩,⟨(R u111 Z765 111),Z2258,Z3937,(R u111 Z765 111)⟩,⟨(R (R Z1179 u95 95) u119 119),(R (R Z2641 u119 119) u123 123),Z4074,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z1628 u31 31) u64 64),Z3177,(R u65 Z232 65)⟩,⟨Z550,Z2011,Z3787,Z550⟩,⟨(R u16 Z793 16),(R u111 Z2313 111),Z3968,(R u16 Z793 16)⟩,⟨(R u84 Z1227 84),Z2736,Z4105,(R u84 Z1227 84)⟩⟩,⟨⟨Z319,(R u98 Z1731 98),Z3337,Z319⟩,⟨Z621,Z2096,Z3854,Z621⟩,⟨Z963,Z2378,Z4020,Z963⟩,⟨(R u18 Z1308 18),(R (R Z2881 u55 55) u64 64),Z4135,(R u18 Z1308 18)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1430,Z2994,(R u65 Z30 65)⟩,⟨(R u1 Z417 1),(R u98 Z1829 98),Z3574,(R u1 Z417 1)⟩,⟨Z716,Z2211,Z3915,Z716⟩,⟨(R (R Z1072 u81 81) u86 86),Z2513,Z4056,(R (R Z1072 u81 81) u86 86)⟩⟩,⟨⟨Z172,(R (R Z1495 u95 95) u125 125),(R (R Z3120 u123 123) u128 128),Z172⟩,⟨Z524,(R u98 Z1936 98),Z3688,Z524⟩,⟨(R u16 Z779 16),Z2265,Z3945,(R u16 Z779 16)⟩,⟨Z1185,Z2647,Z4078,Z1185⟩⟩,⟨⟨(R u65 Z239 65),(R (R (R Z1656 u80 80) u95 95) u128 128),Z3222,(R u65 Z239 65)⟩,⟨Z559,Z2051,Z3800,Z559⟩,⟨(R u18 (R u1 Z838 1) 18),Z2361,Z3972,(R u18 (R u1 Z838 1) 18)⟩,⟨Z1236,(R Z2751 u125 125),(R Z4115 u43 43),Z1236⟩⟩,⟨⟨Z332,(R u98 Z1739 98),Z3428,Z332⟩,⟨Z647,Z2112,Z3863,Z647⟩,⟨(R u84 (R u82 Z1000 82) 84),(R u127 (R u111 Z2416 111) 127),Z4024,(R u84 (R u82 Z1000 82) 84)⟩,⟨(R (R Z1367 u31 31) u59 59),(R (R Z2906 u119 119) u128 128),Z4139,(R (R Z1367 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u84 Z1440 84),(R (R Z3016 u90 90) u114 114),(R u1 Z99 1)⟩,⟨(R u65 Z437 65),(R u98 Z1840 98),Z3591,(R u65 Z437 65)⟩,⟨(R Z720 u80 80),Z2235,Z3922,(R Z720 u80 80)⟩,⟨Z1100,(R u34 (R u18 Z2551 18) 34),Z4065,Z1100⟩⟩,⟨⟨Z185,Z1500,(R u63 (R u61 Z3127 61) 63),Z185⟩,⟨Z541,(R u98 Z1943 98),Z3761,Z541⟩,⟨(R u16 Z783 16),Z2269,Z3952,(R u16 Z783 16)⟩,⟨Z1192,(R u84 Z2682 84),Z4086,Z1192⟩⟩,⟨⟨Z288,(R u34 (R u1 Z1669 1) 34),(R (R Z3227 u125 125) u128 128),Z288⟩,⟨Z600,Z2055,Z3826,Z600⟩,⟨Z935,Z2368,Z3978,Z935⟩,⟨Z1274,Z2781,(R Z4120 u43 43),Z1274⟩⟩,⟨⟨Z348,Z1778,Z3488,Z348⟩,⟨Z653,(R u98 Z2152 98),Z3881,Z653⟩,⟨(R u84 (R u82 Z1010 82) 84),(R u127 (R u111 Z2424 111) 127),Z4029,(R u84 (R u82 Z1010 82) 84)⟩,⟨(R (R Z1390 u95 95) u123 123),(R Z2911 u128 128),Z4162,(R (R Z1390 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u61 Z1456 61),(R (R Z3093 u59 59) u64 64),(R u65 Z118 65)⟩,⟨(R u65 Z449 65),Z1866,Z3617,(R u65 Z449 65)⟩,⟨Z724,Z2253,(R Z3929 u43 43),Z724⟩,⟨(R (R Z1154 u31 31) u55 55),Z2594,Z4069,(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z225 65),Z1536,(R u63 (R u61 Z3137 61) 63),(R u65 Z225 65)⟩,⟨Z545,(R (R Z1979 u47 47) u55 55),Z3771,Z545⟩,⟨(R u16 Z787 16),Z2276,Z3963,(R u16 Z787 16)⟩,⟨Z1216,(R u84 Z2693 84),Z4098,Z1216⟩⟩,⟨⟨Z310,(R u98 (R u65 Z1695 65) 98),Z3327,Z310⟩,⟨Z615,Z2059,Z3831,Z615⟩,⟨(R u84 Z951 84),Z2374,Z3987,(R u84 Z951 84)⟩,⟨(R (R Z1285 u81 81) u90 90),(R (R Z2802 u86 86) u114 114),Z4124,(R (R Z1285 u81 81) u90 90)⟩⟩,⟨⟨Z392,Z1789,Z3536,Z392⟩,⟨Z660,(R u98 Z2160 98),Z3900,Z660⟩,⟨Z1023,(R u111 Z2430 111),Z4033,Z1023⟩,⟨Z1398,Z2948,Z1398,Z1398⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1427,Z2965,(R u65 Z25 65)⟩,⟨(R Z404 u80 80),(R u98 Z1826 98),Z3543,(R Z404 u80 80)⟩,⟨Z704,(R u111 Z2203 111),Z3908,Z704⟩,⟨Z1065,(R u111 Z2466 111),Z4052,Z1065⟩⟩,⟨⟨(R u65 Z129 65),Z1478,Z3117,(R u65 Z129 65)⟩,⟨(R (R Z509 u66 66) u90 90),Z1900,Z3680,(R (R Z509 u66 66) u90 90)⟩,⟨(R u111 Z768 111),Z2259,Z3939,(R u111 Z768 111)⟩,⟨(R (R Z1180 u95 95) u119 119),(R (R Z2642 u119 119) u123 123),Z4075,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z1653 u80 80) u95 95),Z3195,(R u65 Z233 65)⟩,⟨Z555,Z2019,Z3789,Z555⟩,⟨(R u16 Z795 16),Z2329,Z3969,(R u16 Z795 16)⟩,⟨Z1228,(R (R Z2747 u119 119) u125 125),Z4111,Z1228⟩⟩,⟨⟨Z320,(R u98 Z1732 98),Z3339,Z320⟩,⟨Z630,Z2102,Z3858,Z630⟩,⟨(R u84 (R u82 Z997 82) 84),Z2379,Z4021,(R u84 (R u82 Z997 82) 84)⟩,⟨Z1344,(R (R Z2883 u55 55) u64 64),Z4136,Z1344⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u84 Z1437 84),Z2997,(R u65 Z32 65)⟩,⟨(R u1 Z420 1),(R u98 Z1836 98),Z3575,(R u1 Z420 1)⟩,⟨Z717,(R u111 Z2214 111),Z3917,Z717⟩,⟨(R u18 Z1087 18),Z2525,Z4060,(R u18 Z1087 18)⟩⟩,⟨⟨(R u84 Z175 84),(R (R Z1496 u95 95) u125 125),(R (R Z3122 u123 123) u128 128),(R u84 Z175 84)⟩,⟨Z529,(R u98 Z1937 98),Z3704,Z529⟩,⟨(R u16 Z780 16),Z2266,Z3946,(R u16 Z780 16)⟩,⟨Z1186,Z2652,(R Z4081 u43 43),Z1186⟩⟩,⟨⟨Z247,(R (R (R Z1657 u80 80) u95 95) u128 128),(R (R Z3224 u125 125) u128 128),Z247⟩,⟨Z560,Z2052,Z3813,Z560⟩,⟨(R u18 (R u1 Z840 1) 18),Z2363,Z3975,(R u18 (R u1 Z840 1) 18)⟩,⟨Z1247,(R (R Z2752 u119 119) u125 125),(R Z4116 u43 43),Z1247⟩⟩,⟨⟨Z334,(R (R u98 (R Z1745 u66 66) 98) u114 114),Z3464,Z334⟩,⟨Z650,(R u98 Z2145 98),Z3866,Z650⟩,⟨(R u84 (R u82 Z1007 82) 84),(R u127 (R u111 Z2418 111) 127),Z4025,(R u84 (R u82 Z1007 82) 84)⟩,⟨Z1370,(R (R Z2907 u119 119) u128 128),Z4140,Z1370⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z1443 u90 90),(R (R Z3017 u90 90) u114 114),(R u1 Z103 1)⟩,⟨(R u65 Z440 65),Z1850,Z3596,(R u65 Z440 65)⟩,⟨(R Z721 u80 80),Z2240,Z3924,(R Z721 u80 80)⟩,⟨Z1129,(R u34 (R u18 Z2557 18) 34),Z4066,Z1129⟩⟩,⟨⟨(R u84 Z186 84),Z1508,(R u63 (R u61 Z3128 61) 63),(R u84 Z186 84)⟩,⟨Z542,(R u98 Z1948 98),Z3762,Z542⟩,⟨(R u16 Z784 16),Z2270,Z3956,(R u16 Z784 16)⟩,⟨(R u84 Z1213 84),(R u84 Z2683 84),Z4092,(R u84 Z1213 84)⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),(R u98 (R u65 Z1689 65) 98),Z3317,(R (R Z296 u66 66) u86 86)⟩,⟨(R Z612 u80 80),Z2056,Z3828,(R Z612 u80 80)⟩,⟨(R u84 Z948 84),Z2369,Z3979,(R u84 Z948 84)⟩,⟨Z1277,Z2782,(R Z4121 u43 43),Z1277⟩⟩,⟨⟨Z350,Z1780,Z3495,Z350⟩,⟨Z654,(R u98 Z2154 98),Z3895,Z654⟩,⟨(R u84 (R u82 Z1011 82) 84),(R u127 (R u111 Z2425 111) 127),Z4030,(R u84 (R u82 Z1011 82) 84)⟩,⟨(R (R Z1392 u95 95) u123 123),Z2912,Z4166,(R (R Z1392 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u61 Z1465 61),(R (R Z3094 u59 59) u64 64),(R u65 Z125 65)⟩,⟨(R u65 Z452 65),Z1867,Z3620,(R u65 Z452 65)⟩,⟨Z735,Z2255,Z3930,Z735⟩,⟨(R (R Z1155 u31 31) u55 55),(R (R Z2615 u55 55) u59 59),Z4070,(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z226 65),Z1542,(R u63 (R u61 Z3138 61) 63),(R u65 Z226 65)⟩,⟨Z546,(R (R Z1982 u47 47) u55 55),Z3773,Z546⟩,⟨(R u16 Z789 16),(R u61 Z2284 61),Z3964,(R u16 Z789 16)⟩,⟨Z1218,(R Z2694 u114 114),Z4100,Z1218⟩⟩,⟨⟨Z314,(R u34 Z1723 34),Z3328,Z314⟩,⟨(R Z616 u80 80),Z2060,Z3847,(R Z616 u80 80)⟩,⟨(R u84 Z952 84),Z2375,(R Z3995 u43 43),(R u84 Z952 84)⟩,⟨(R u18 Z1293 18),(R (R Z2804 u86 86) u114 114),Z4128,(R u18 Z1293 18)⟩⟩,⟨⟨(R Z400 u80 80),Z1792,Z3538,(R Z400 u80 80)⟩,⟨Z666,(R u98 Z2161 98),Z3902,Z666⟩,⟨Z1025,Z2435,Z4035,Z1025⟩,⟨Z1401,(R (R Z2959 u123 123) u125 125),Z1401,Z1401⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u84 Z1428 84),Z2990,(R u65 Z27 65)⟩,⟨(R Z405 u80 80),(R u98 Z1827 98),Z3555,(R Z405 u80 80)⟩,⟨Z706,(R u111 Z2207 111),Z3909,Z706⟩,⟨Z1069,(R (R Z2487 u80 80) u128 128),(R Z4054 u43 43),Z1069⟩⟩,⟨⟨(R u65 Z130 65),Z1479,(R (R Z3118 u123 123) u128 128),(R u65 Z130 65)⟩,⟨(R (R Z510 u66 66) u90 90),(R u34 Z1922 34),Z3684,(R (R Z510 u66 66) u90 90)⟩,⟨(R (R Z771 u80 80) u95 95),Z2261,Z3940,(R (R Z771 u80 80) u95 95)⟩,⟨(R (R Z1181 u95 95) u119 119),(R (R Z2645 u119 119) u123 123),Z4076,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z1654 u95 95) u128 128),Z3220,(R u65 Z237 65)⟩,⟨Z557,Z2021,Z3791,Z557⟩,⟨(R u16 Z796 16),Z2330,(R Z3970 u43 43),(R u16 Z796 16)⟩,⟨(R Z1232 u86 86),(R (R Z2748 u119 119) u125 125),Z4113,(R Z1232 u86 86)⟩⟩,⟨⟨Z329,(R u98 Z1735 98),Z3403,Z329⟩,⟨Z632,Z2106,Z3860,Z632⟩,⟨(R u84 (R u82 Z998 82) 84),(R u127 (R u111 Z2411 111) 127),Z4022,(R u84 (R u82 Z998 82) 84)⟩,⟨(R (R Z1363 u31 31) u59 59),(R (R Z2884 u55 55) u64 64),Z4137,(R (R Z1363 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),(R u84 Z1438 84),Z3003,(R (R (R u65 Z34 65) u66 66) u81 81)⟩,⟨Z429,(R u98 Z1837 98),Z3577,Z429⟩,⟨(R Z718 u80 80),(R Z2220 u123 123),Z3918,(R Z718 u80 80)⟩,⟨(R u18 Z1089 18),(R (R Z2537 u81 81) u114 114),Z4062,(R u18 Z1089 18)⟩⟩,⟨⟨Z176,(R (R Z1497 u95 95) u125 125),(R u63 (R u61 Z3125 61) 63),Z176⟩,⟨(R Z534 u43 43),(R u98 Z1938 98),Z3756,(R Z534 u43 43)⟩,⟨(R u16 Z781 16),Z2267,(R Z3950 u43 43),(R u16 Z781 16)⟩,⟨Z1190,(R Z2670 u20 20),(R Z4082 u43 43),Z1190⟩⟩,⟨⟨Z275,(R u34 (R u1 Z1666 1) 34),(R (R Z3225 u125 125) u128 128),Z275⟩,⟨Z565,Z2053,Z3817,Z565⟩,⟨(R (R u18 (R Z900 u2 2) 18) u20 20),Z2365,Z3976,(R (R u18 (R Z900 u2 2) 18) u20 20)⟩,⟨Z1260,Z2753,(R Z4118 u43 43),Z1260⟩⟩,⟨⟨Z340,Z1746,Z3465,Z340⟩,⟨Z651,(R u98 Z2148 98),Z3868,Z651⟩,⟨(R u84 (R u82 Z1008 82) 84),(R u127 (R u111 Z2420 111) 127),Z4026,(R u84 (R u82 Z1008 82) 84)⟩,⟨Z1381,(R (R Z2909 u119 119) u128 128),Z4159,Z1381⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1447,Z3071,(R u65 Z116 65)⟩,⟨(R u65 Z443 65),Z1852,Z3613,(R u65 Z443 65)⟩,⟨Z722,Z2242,Z3925,Z722⟩,⟨(R (R Z1151 u31 31) u55 55),(R u34 (R u18 Z2560 18) 34),Z4067,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨(R Z189 u66 66),Z1529,(R u63 (R u61 Z3135 61) 63),(R Z189 u66 66)⟩,⟨Z543,(R u98 Z1950 98),Z3763,Z543⟩,⟨(R u16 Z785 16),Z2271,Z3958,(R u16 Z785 16)⟩,⟨(R u84 Z1214 84),(R u84 Z2691 84),Z4094,(R u84 Z1214 84)⟩⟩,⟨⟨Z300,(R u98 (R u65 Z1692 65) 98),Z3318,Z300⟩,⟨(R Z613 u80 80),Z2057,Z3829,(R Z613 u80 80)⟩,⟨(R u84 Z949 84),Z2370,Z3980,(R u84 Z949 84)⟩,⟨Z1280,Z2787,(R Z4122 u43 43),Z1280⟩⟩,⟨⟨Z351,Z1781,Z3496,Z351⟩,⟨Z656,(R u98 Z2157 98),Z3896,Z656⟩,⟨(R u84 (R u82 Z1012 82) 84),(R u127 (R u111 Z2427 111) 127),Z4031,(R u84 (R u82 Z1012 82) 84)⟩,⟨(R (R Z1393 u95 95) u123 123),Z2946,(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u61 Z1466 61),(R (R Z3096 u59 59) u64 64),(R u65 Z126 65)⟩,⟨Z455,Z1886,Z3632,Z455⟩,⟨(R (R Z750 u31 31) u47 47),Z2256,Z3931,(R (R Z750 u31 31) u47 47)⟩,⟨(R Z1176 u95 95),(R (R Z2616 u55 55) u59 59),Z4071,(R Z1176 u95 95)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z1548 u86 86) u90 90),(R u63 (R u61 Z3139 61) 63),(R u65 Z227 65)⟩,⟨Z547,(R (R Z1983 u47 47) u55 55),Z3774,Z547⟩,⟨(R u16 Z790 16),(R u61 Z2296 61),Z3965,(R u16 Z790 16)⟩,⟨(R u84 Z1225 84),Z2700,(R Z4103 u43 43),(R u84 Z1225 84)⟩⟩,⟨⟨Z316,(R u34 (R Z1729 u2 2) 34),Z3333,Z316⟩,⟨(R Z617 u80 80),(R Z2085 u43 43),Z3848,(R Z617 u80 80)⟩,⟨(R u84 Z953 84),Z2376,Z4018,(R u84 Z953 84)⟩,⟨(R u18 Z1303 18),(R (R Z2805 u86 86) u114 114),Z4130,(R u18 Z1303 18)⟩⟩,⟨⟨(R Z401 u80 80),Z1794,Z3539,(R Z401 u80 80)⟩,⟨Z670,(R u98 Z2163 98),Z3903,Z670⟩,⟨Z1037,(R (R Z2456 u47 47) u64 64),(R Z4039 u43 43),Z1037⟩,⟨Z1404,(R (R Z2960 u123 123) u125 125),Z1404,Z1404⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2242575 ok2242575)
