import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1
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
private def s2082321 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 101167352135846) (lf 7852679251) (lf 1335374)) (node (lf 5570224147) (lf 1679555) (lf 139104597278908) (lf 15705071722)) (node (lf 8117414157133615939724) (lf 12470512450370236071954) (lf 3162443) (lf 8117414157133615939724)) (node (lf 129204227498123) (lf 53332555800609) (lf 1179726) (lf 129204227498123))) (node (node (lf 4764852231) (lf 136901614297257) (lf 68727597867061) (lf 12215238710)) (node (lf 954862087519248530) (lf 127007083520135) (lf 3293455) (lf 786518)) (node (lf 6509830173) (lf 14564368533) (lf 3244381) (lf 6509830173)) (node (lf 96218677297294) (lf 1941733) (lf 13087473688) (lf 96218677297294))) (node (node (lf 1812062219) (lf 103366643826842) (lf 1693419988130267192) (lf 13087719478)) (node (lf 100065692762246) (lf 58829174300683) (lf 3260709) (lf 15436914790)) (node (lf 1482921) (lf 66526426882073) (lf 3309929) (lf 1482921)) (node (lf 133603213631667) (lf 7047274569) (lf 10469687324) (lf 133603213631667))) (node (node (lf 43432789794827) (lf 139100905906333) (lf 876603) (lf 12483076154)) (node (lf 102814874558611) (lf 15906611405) (lf 3391803) (lf 136355683172466)) (node (lf 127005338427527) (lf 1663131) (lf 3473785) (lf 127005338427527)) (node (lf 12685058227) (lf 129758144315562) (lf 704542) (lf 12685058227)))) (node (node (node (lf 1597575) (lf 1515577) (lf 13651113095330339110962) (lf 1335392)) (node (lf 12013707411) (lf 1876169) (lf 3162371) (lf 16644595832)) (node (lf 1288047087694594070) (lf 1744981) (lf 3359055) (lf 1288047087694594070)) (node (lf 129205167022219) (lf 1585320401054597152) (lf 15704653930) (lf 129205167022219))) (node (node (lf 11208351879) (lf 1116994424628740264) (lf 136905641320629) (lf 1425486)) (node (lf 30238650343447) (lf 7047094345) (lf 3522841) (lf 15704342614)) (node (lf 319523) (lf 48934106488855) (lf 3440993) (lf 319523)) (node (lf 11745411214) (lf 1612345848116297798) (lf 15369175064) (lf 11745411214))) (node (node (lf 13624254603) (lf 1548349) (lf 136905641107641) (lf 12214640694)) (node (lf 6789122479188201341064) (lf 15772246155) (lf 3211559) (lf 16242221170)) (node (lf 1876149) (lf 136903762026649) (lf 3457393) (lf 1876149)) (node (lf 8929061901273753084066) (lf 128108608430249) (lf 128653330300956) (lf 8929061901273753084066))) (node (node (lf 96216999387271) (lf 175925887434784) (lf 8389566525) (lf 133053390143546)) (node (lf 12550643867) (lf 1504246261309063182) (lf 3440961) (lf 12550643867)) (node (lf 12416524455) (lf 53332555767837) (lf 3219847) (lf 12416524455)) (node (lf 16443187381) (lf 8389501005) (lf 15704342558) (lf 16443187381)))) (node (node (node (lf 1335443) (lf 66524279136281) (lf 133605898215603) (lf 15704342563)) (node (lf 14161207443) (lf 1026937276964864194) (lf 3293443) (lf 786510)) (node (lf 18144022470681) (lf 7852466261) (lf 3539279) (lf 18144022470681)) (node (lf 8633913991695749628042) (lf 8634112179769926238370) (lf 85772107743256) (lf 8633913991695749628042))) (node (node (lf 13356032135) (lf 4094124059) (lf 139104933028053) (lf 1876142)) (node (lf 47830836371475) (lf 15638012103) (lf 3522845) (lf 827488)) (node (lf 1368227) (lf 1540278906820018198) (lf 3539297) (lf 1368227)) (node (lf 63225878470707) (lf 128108608643239) (lf 136349643374616) (lf 63225878470707))) (node (node (lf 11476885643) (lf 4094074909) (lf 136905573990584) (lf 133053121708086)) (node (lf 7969822190145161560200) (lf 7315497035) (lf 3277107) (lf 16913309820)) (node (lf 1324114368157466630) (lf 1810643) (lf 3359091) (lf 1324114368157466630)) (node (lf 1482805) (lf 1925227) (lf 286750) (lf 1482805))) (node (node (lf 720655664502898824) (lf 811075) (lf 68727329235005) (lf 1597518)) (node (lf 1286173) (lf 53331750412361) (lf 3547567) (lf 1286173)) (node (lf 15637749897) (lf 12839492372788570325020) (lf 3383707) (lf 15637749897)) (node (lf 1396146674501828646) (lf 130307900154029) (lf 1425443) (lf 1396146674501828646)))) (node (node (node (lf 1006706695) (lf 8120639513) (lf 133605831098546) (lf 16643981347)) (node (lf 7748434236364146507923) (lf 56630687899719) (lf 3482023) (lf 15704342606)) (node (lf 53328528793625) (lf 14832804051) (lf 3424599) (lf 53328528793625)) (node (lf 15906349229) (lf 860261) (lf 11678187544) (lf 15906349229))) (node (node (lf 110511187435657) (lf 103916399648923) (lf 9298262528114529304756) (lf 16644423800)) (node (lf 47832447049751) (lf 15638143177) (lf 3473695) (lf 16241279072)) (node (lf 160535408967714) (lf 53332287348809) (lf 3359079) (lf 160535408967714)) (node (lf 133602945179827) (lf 127558852591782) (lf 11678220316) (lf 133602945179827))) (node (node (lf 95118293082253) (lf 103916399599773) (lf 1024107) (lf 13087752250)) (node (lf 32437673631771) (lf 14832738507) (lf 3424567) (lf 138553901154406)) (node (lf 100616656707719) (lf 14832787611) (lf 3252619) (lf 100616656707719)) (node (lf 7852204085) (lf 130307900137643) (lf 12482723870) (lf 7852204085))) (node (node (lf 936836693155233928) (lf 1859779) (lf 139104664395965) (lf 1597536)) (node (lf 85837127663781805736280076) (lf 1728595) (lf 3260741) (lf 85837127663781805736280076)) (node (lf 102816082665643) (lf 14832738461) (lf 1179683) (lf 102816082665643)) (node (lf 101717107957927) (lf 860241) (lf 12482723875) (lf 101717107957927))))) (node (node (node (node (lf 1138823) (lf 101167352135830) (lf 7852679219) (lf 704547)) (node (lf 3422773267) (lf 1745091) (lf 139104060407996) (lf 16241279043)) (node (lf 8117414155484147122316) (lf 16309199059) (lf 3244363) (lf 8117414155484147122316)) (node (lf 102816082649227) (lf 1585320401323098192) (lf 1179734) (lf 102816082649227))) (node (node (lf 4765048839) (lf 136901614297241) (lf 112434676543674628493180980) (lf 12483674170)) (node (lf 1237015) (lf 109964519030918) (lf 3375385) (lf 827478)) (node (lf 6509830169) (lf 16443482325) (lf 3318163) (lf 6509830169)) (node (lf 11745444006) (lf 2007269) (lf 10201186328) (lf 11745444006))) (node (node (lf 5033287691) (lf 103366643761306) (lf 1693419988130136120) (lf 12214452278)) (node (lf 1253401) (lf 12175328511995280900106) (lf 3309861) (lf 15704342629)) (node (lf 1876137) (lf 66526963769429) (lf 3244397) (lf 1876137)) (node (lf 133602945163411) (lf 13282196222757368004680) (lf 10469769244) (lf 133602945163411))) (node (node (lf 43432789794823) (lf 851282596235411612) (lf 1702428836518248506) (lf 15369453626)) (node (lf 10537361555) (lf 15906480269) (lf 3350935) (lf 138554706460786)) (node (lf 127005875298439) (lf 120960373571738) (lf 3506553) (lf 127005875298439)) (node (lf 12148170901) (lf 1062978719843958954) (lf 786462) (lf 12148170901)))) (node (node (node (lf 1204363) (lf 3825655861) (lf 134706483716307) (lf 1876131)) (node (lf 14161191059) (lf 1745101) (lf 3187075) (lf 16912449603)) (node (lf 1288047087694594062) (lf 6241820755) (lf 3440975) (lf 1288047087694594062)) (node (lf 6862972516324592599178) (lf 1859683) (lf 16241524850) (lf 6862972516324592599178))) (node (node (lf 13355835527) (lf 1116994424494424216) (lf 139104664576213) (lf 1425494)) (node (lf 47830836387863) (lf 7047159881) (lf 3244315) (lf 16241279062)) (node (lf 352291) (lf 1540279456911474758) (lf 3473761) (lf 352291)) (node (lf 96218677297294) (lf 1612345848116297766) (lf 126454038577176) (lf 96218677297294))) (node (node (lf 10403045515) (lf 4094124085) (lf 136904835801273) (lf 15369420854)) (node (lf 7969822190145161576596) (lf 1053954476615417994) (lf 3309863) (lf 16643981413)) (node (lf 1026919682631073954) (lf 136903761928345) (lf 3482023) (lf 1026919682631073954)) (node (lf 8929043885775664726162) (lf 136904835670185) (lf 133051376877596) (lf 8929043885775664726162))) (node (node (lf 79174434898054) (lf 581699) (lf 8389501021) (lf 136351925076026)) (node (lf 12550627475) (lf 1504246261309030414) (lf 3473729) (lf 12550627475)) (node (lf 11342766217) (lf 68725987057741) (lf 3309947) (lf 11342766217)) (node (lf 16443220149) (lf 13429788191944845590604) (lf 16241279006) (lf 16443220149)))) (node (node (node (lf 1597587) (lf 3825639449) (lf 134156727894226) (lf 15704809578)) (node (lf 12013756563) (lf 1630279) (lf 3326211) (lf 827470)) (node (lf 2214846493) (lf 7852499029) (lf 3277139) (lf 2214846493)) (node (lf 12684992683) (lf 8929260084949279064226) (lf 10200793112) (lf 12684992683))) (node (node (lf 7305658333200028598407) (lf 3959840795) (lf 139104933028021) (lf 15436464230)) (node (lf 47832446984211) (lf 13490512009) (lf 3359007) (lf 1876064)) (node (lf 1400995) (lf 1777753) (lf 3162467) (lf 1400995)) (node (lf 92487031319405306755432466) (lf 127008828350631) (lf 138548666662936) (lf 92487031319405306755432466))) (node (node (lf 13624369291) (lf 8389107741) (lf 1121530463204868280) (lf 136351656640566)) (node (lf 1269787) (lf 6241787981) (lf 3309875) (lf 128658296356966)) (node (lf 100617059377319) (lf 1810635) (lf 3195253) (lf 100617059377319)) (node (lf 3825639475) (lf 7181459531) (lf 1335326) (lf 3825639475))) (node (node (lf 7674566190327676371080) (lf 1630403) (lf 14020088509751603462204) (lf 704579)) (node (lf 33537051025429) (lf 6510223439) (lf 3178821) (lf 33537051025429)) (node (lf 1044936279962468488) (lf 16980353237) (lf 10201727000) (lf 1044936279962468488)) (node (lf 1396146674501828630) (lf 139104127393965) (lf 1425571) (lf 1396146674501828630)))) (node (node (node (lf 4764803079) (lf 101717107974297) (lf 2007157) (lf 16644333688)) (node (lf 86321931657363) (lf 56630687948871) (lf 3514795) (lf 16241279054)) (node (lf 6509830175) (lf 16443416787) (lf 3473751) (lf 6509830175)) (node (lf 15906218125) (lf 958565) (lf 100065759117336) (lf 15906218125))) (node (node (lf 1138699) (lf 103916399583387) (lf 9298276040562678857908) (lf 16912859260)) (node (lf 100615582834835) (lf 14564270217) (lf 3490079) (lf 16643981408)) (node (lf 1384611) (lf 66526963769431) (lf 3424615) (lf 1384611)) (node (lf 133603213615283) (lf 127008761233574) (lf 102265050841116) (lf 133603213615283))) (node (node (lf 918828891648401546) (lf 139100906021037) (lf 1024059) (lf 12482887738)) (node (lf 32437673615379) (lf 15906480331) (lf 3506487) (lf 133056611369066)) (node (lf 127005875314855) (lf 14832722075) (lf 3375481) (lf 127005875314855)) (node (lf 4094074901) (lf 129207851638955) (lf 548894) (lf 4094074901))) (node (node (lf 1204243) (lf 696397) (lf 139104127525053) (lf 1876163)) (node (lf 121506840682645) (lf 63227757764691) (lf 3293509) (lf 121506840682645)) (node (lf 129204361732267) (lf 16980353181) (lf 1425552) (lf 129204361732267)) (node (lf 101717107957911) (lf 202317388120144) (lf 12483584058) (lf 101717107957911))))) (node (node (node (node (lf 1204359) (lf 101167352037526) (lf 64329148424243) (lf 1335382)) (node (lf 5570256915) (lf 1679561) (lf 1139544861982818492) (lf 16241942642)) (node (lf 8117414157133615890572) (lf 16309182611) (lf 3293515) (lf 8117414157133615890572)) (node (lf 129205167055019) (lf 1585320401323098144) (lf 1179744) (lf 129205167055019))) (node (node (lf 13355786375) (lf 136901614280857) (lf 139104933028083) (lf 1425475)) (node (lf 17044108140563) (lf 1646665) (lf 3424537) (lf 1876054)) (node (lf 88521223381137) (lf 16443416725) (lf 3375457) (lf 88521223381137)) (node (lf 96218677297294) (lf 1892455) (lf 10201251864) (lf 96218677297294))) (node (node (lf 5033385995) (lf 846779546229620890) (lf 1693419987324829752) (lf 12214517814)) (node (lf 84628054252200188107210772) (lf 15772262603) (lf 3326245) (lf 15705350250)) (node (lf 1482925) (lf 66526963769417) (lf 3285391) (lf 1482925)) (node (lf 133603213598867) (lf 136904835915977) (lf 15369207836) (lf 133603213598867))) (node (node (lf 1215988393071165446) (lf 1135011022027194524) (lf 2072701) (lf 126456320278586)) (node (lf 102814874558603) (lf 44535523106831) (lf 3375425) (lf 138555109113976)) (node (lf 6715398561535624495238) (lf 1810525) (lf 3539321) (lf 6715398561535624495238)) (node (lf 16443154611) (lf 129207784521898) (lf 1875998) (lf 16443154611)))) (node (node (node (lf 1335435) (lf 3825655833) (lf 134706483716275) (lf 15435874339)) (node (lf 10403111059) (lf 1876173) (lf 3227907) (lf 16913031292)) (node (lf 1288047087694561294) (lf 7852433491) (lf 3457359) (lf 1288047087694561294)) (node (lf 8633859947400709554314) (lf 106994141370980030466244642) (lf 16644178040) (lf 8633859947400709554314))) (node (node (lf 11208417415) (lf 1531963) (lf 139104664576181) (lf 1425504)) (node (lf 47832447000599) (lf 14027399367) (lf 3326235) (lf 16643981398)) (node (lf 417827) (lf 1540279456911474710) (lf 3490145) (lf 417827)) (node (lf 1466419) (lf 1612345848116068390) (lf 128653061865496) (lf 1466419))) (node (node (lf 11476787339) (lf 4094124061) (lf 136905574121688) (lf 126456051843126)) (node (lf 7969822186296669536392) (lf 1679437) (lf 3326247) (lf 16644874360)) (node (lf 1368103) (lf 136354006204616) (lf 3506545) (lf 1368103)) (node (lf 8929061900174174208146) (lf 1049465172316979368) (lf 136349911810076) (lf 8929061900174174208146))) (node (node (lf 95667109314694) (lf 614467) (lf 8389369917) (lf 138550948364346)) (node (lf 12550627467) (lf 1504245711217672206) (lf 3506497) (lf 12550627467)) (node (lf 15637749927) (lf 53332555702301) (lf 3391869) (lf 15637749927)) (node (lf 16443154581) (lf 139104127639757) (lf 16643981342) (lf 16443154581)))) (node (node (node (lf 873787397950750854) (lf 8120639541) (lf 134156727894194) (lf 16241279011)) (node (lf 14161240211) (lf 47834058006599) (lf 3350935) (lf 1876046)) (node (lf 53328528793629) (lf 7852433429) (lf 3342675) (lf 53328528793629)) (node (lf 15906218155) (lf 8929278099347788546210) (lf 10200834072) (lf 15906218155))) (node (node (lf 84122371432583) (lf 11584825526706189451290) (lf 9298276040563618513076) (lf 15704899690)) (node (lf 30238650327047) (lf 14564335817) (lf 3408159) (lf 15435874400)) (node (lf 1466531) (lf 53332287348821) (lf 3309923) (lf 1466531)) (node (lf 102816619602099) (lf 127558852821190) (lf 10469228572) (lf 102816619602099))) (node (node (lf 13624500363) (lf 103916399665309) (lf 136904768684216) (lf 138550679928886)) (node (lf 17044376608787) (lf 7315628109) (lf 3326259) (lf 133056342933606)) (node (lf 96218610196615) (lf 1810587) (lf 3309941) (lf 96218610196615)) (node (lf 4094074931) (lf 130307900334283) (lf 1425438) (lf 4094074931))) (node (node (lf 936828446616682632) (lf 1663171) (lf 139104664527069) (lf 1597526)) (node (lf 51129237069845) (lf 6510223437) (lf 3195205) (lf 51129237069845)) (node (lf 1400875) (lf 14832803997) (lf 10470162460) (lf 1400875)) (node (lf 1396146674501730326) (lf 1067481769849749676) (lf 12214255651) (lf 1396146674501730326)))) (node (node (node (lf 1543626759) (lf 136901614297269) (lf 68727597867123) (lf 16912449571)) (node (lf 99516339658901) (lf 47834057990151) (lf 3547567) (lf 16643981390)) (node (lf 2214830105) (lf 14832836821) (lf 3490135) (lf 2214830105)) (node (lf 1062952877763674252) (lf 1876195) (lf 102264782405656) (lf 1062952877763674252))) (node (node (lf 1006739467) (lf 102816351084699) (lf 2039929) (lf 102266795671606)) (node (lf 100615582834823) (lf 15638012041) (lf 3522847) (lf 16912449632)) (node (lf 1417379) (lf 53332287348761) (lf 3457383) (lf 1417379)) (node (lf 133602810945683) (lf 1908841) (lf 13087506460) (lf 133602810945683))) (node (node (lf 918828892453707914) (lf 139100906021021) (lf 942187) (lf 12482953274)) (node (lf 32437673615371) (lf 13758980237) (lf 3522871) (lf 136355146301546)) (node (lf 100617059360903) (lf 1728715) (lf 3424633) (lf 100617059360903)) (node (lf 7852236853) (lf 129758144512202) (lf 1597470) (lf 7852236853))) (node (node (lf 1812111379) (lf 11953940565911115726914) (lf 139104597410012) (lf 15436636262)) (node (lf 8117288054694580748428) (lf 47834460741651) (lf 3342661) (lf 8117288054694580748428)) (node (lf 102815948431499) (lf 1135028616360984732) (lf 12214992950) (lf 102815948431499)) (node (lf 101717107859607) (lf 1990771) (lf 1597603) (lf 101717107859607))))) (node (node (node (node (lf 1335431) (lf 100617260679318) (lf 7718199347) (lf 786467)) (node (lf 10403094675) (lf 1745097) (lf 1139544861982818492) (lf 16643981379)) (node (lf 17044242358287) (lf 1089987672217763986) (lf 3342667) (lf 17044242358287)) (node (lf 129204361715851) (lf 1585320401323032608) (lf 15436218470) (lf 129204361715851))) (node (node (lf 10134610055) (lf 136901614182553) (lf 136905641320661) (lf 1597614)) (node (lf 47830433718291) (lf 5436416071) (lf 3490073) (lf 15435874390)) (node (lf 10805805200) (lf 9003002018649834406036) (lf 3408225) (lf 10805805200)) (node (lf 11745443982) (lf 57731273252903) (lf 10201333784) (lf 11745443982))) (node (node (lf 11476770955) (lf 102816283967642) (lf 136905641238745) (lf 12214599734)) (node (lf 84628054252200188107210760) (lf 13758980235) (lf 3162407) (lf 16241279077)) (node (lf 1876141) (lf 66526963769369) (lf 3375473) (lf 1876141)) (node (lf 6863008549520194945170) (lf 136904835915945) (lf 126454307012636) (lf 6863008549520194945170))) (node (node (lf 96216999387275) (lf 499769) (lf 8389566557) (lf 128655343566906)) (node (lf 10537361547) (lf 1504246261309063238) (lf 3408193) (lf 10537361547)) (node (lf 8486322021408760414342) (lf 68725987057749) (lf 3187075) (lf 8486322021408760414342)) (node (lf 12685090997) (lf 1941613) (lf 15435874334) (lf 12685090997)))) (node (node (node (lf 1597579) (lf 8120639543) (lf 134706483585203) (lf 15436374118)) (node (lf 12013723795) (lf 1876181) (lf 3285391) (lf 704590)) (node (lf 1318945) (lf 6241853525) (lf 3490127) (lf 1318945)) (node (lf 8633913990596238000266) (lf 133606435250403) (lf 16912613500) (lf 8633913990596238000266))) (node (node (lf 13355901063) (lf 4094124083) (lf 134706483601589) (lf 1425509)) (node (lf 30238650327059) (lf 14564270279) (lf 3391773) (lf 16912449622)) (node (lf 811043) (lf 1540279456911376406) (lf 3514795) (lf 811043)) (node (lf 32439284441139) (lf 1612345298024710182) (lf 133051108442136) (lf 32439284441139))) (node (node (lf 13624270987) (lf 8389107771) (lf 136905574121656) (lf 128655075131446)) (node (lf 7969822190145161576584) (lf 6241755211) (lf 3309867) (lf 16912449637)) (node (lf 1324087979878400006) (lf 119311240331416) (lf 3539313) (lf 1324087979878400006)) (node (lf 8929061901273685835922) (lf 1117020815994978472) (lf 138548935098396) (lf 8929061901273685835922))) (node (node (lf 88520417992841) (lf 680003) (lf 68727329366109) (lf 639043)) (node (lf 837755303000948874) (lf 5436465229) (lf 3522881) (lf 837755303000948874)) (node (lf 15637881001) (lf 68725987057693) (lf 3416479) (lf 15637881001)) (node (lf 1499191) (lf 139104127639725) (lf 16912449566) (lf 1499191)))) (node (node (node (lf 1105927) (lf 66524279119897) (lf 134156727763122) (lf 16241680498)) (node (lf 14161436819) (lf 56630151028807) (lf 3449251) (lf 15435874382)) (node (lf 2214846489) (lf 14564368595) (lf 3359063) (lf 2214846489)) (node (lf 12684992653) (lf 827491) (lf 10939990040) (lf 12684992653))) (node (node (lf 92919001391241) (lf 103916399648939) (lf 9150688575524852891828) (lf 16241770610)) (node (lf 47830836371463) (lf 15638077641) (lf 3440927) (lf 15704342624)) (node (lf 1859747) (lf 66526426882133) (lf 3342691) (lf 1859747)) (node (lf 100617462112403) (lf 127558852821158) (lf 10940022812) (lf 100617462112403))) (node (node (lf 86321394720907) (lf 139100906021045) (lf 1024115) (lf 12482797626)) (node (lf 17044376608779) (lf 14027432139) (lf 3359031) (lf 136354877866086)) (node (lf 127005338443943) (lf 14832787659) (lf 3342709) (lf 127005338443943)) (node (lf 7852171315) (lf 130307900334251) (lf 12214255646) (lf 7852171315))) (node (node (lf 936836693155233932) (lf 1728707) (lf 139104664527037) (lf 786499)) (node (lf 51131384569883) (lf 6510223433) (lf 3227973) (lf 51131384569883)) (node (lf 1342130965958639626) (lf 16980353229) (lf 1179678) (lf 1342130965958639626)) (node (lf 1396146124410372118) (lf 1135037413527748780) (lf 12215148598) (lf 1396146124410372118)))) (node (node (node (lf 2617368583) (lf 101717107875993) (lf 68727597867093) (lf 16912769148)) (node (lf 117108525703317) (lf 98531217821732469624815622) (lf 3383707) (lf 16912449614)) (node (lf 53328528777241) (lf 16443449557) (lf 3539287) (lf 53328528777241)) (node (lf 96218744414351) (lf 1908965) (lf 10201096216) (lf 96218744414351))) (node (node (lf 2885787659) (lf 103366643826858) (lf 1693419988130267224) (lf 12214362166)) (node (lf 83573018345606) (lf 1663051) (lf 3178789) (lf 15435874405)) (node (lf 1417385) (lf 66526426882121) (lf 3506535) (lf 1417385)) (node (lf 102816619585683) (lf 8121032807) (lf 10469621788) (lf 102816619585683))) (node (node (lf 1171471) (lf 139100905971869) (lf 942139) (lf 12483035194)) (node (lf 10404224881745549475850) (lf 15906513101) (lf 3359035) (lf 138554169589866)) (node (lf 127005875364007) (lf 1728667) (lf 3449251) (lf 127005875364007)) (node (lf 12416622771) (lf 129758144512170) (lf 639006) (lf 12416622771))) (node (node (lf 3422724115) (lf 1646787) (lf 139104597409980) (lf 15704342595)) (node (lf 8117414157133615939732) (lf 63227757748243) (lf 3162439) (lf 8117414157133615939732)) (node (lf 129205167038635) (lf 53332555800657) (lf 12483428410) (lf 129205167038635)) (node (lf 100617327796375) (lf 7852679267) (lf 639011) (lf 100617327796375))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa42373c2f305cd 0x15c429c42b5856a 0x12ce2b884b28dd3 0x1bb608486eb89ca) (w 0x1bbe35a83bf0d75 0x13ba378c08d0481 0x34c12044ef893a 0x1bd62af855c8de7)) (q (w 0x1be622086f789d2 0x14a237dc38f0769 0x15762ae86fd8abe 0x1c0622186ff8712) (w 0x10fa381c11b0711 0x12cc2924705877e 0x1c262b8855a8e0f 0x156a385c5710a49))) (q (q (w 0xefc38283a90dd2 0x137e2b884de8e1b 0x135a387c4990a79 0x9e41ee47118e12) (w 0x5b41e7471384ea 0xad616b82b48e2b 0x158a16bc5710a8d 0x127425e47178936)) (q (w 0x13dc2ac8542893b 0x6aa1f5c27d07d6 0x57410244bd830a 0x34c1214543817a) (w 0x1c6e0e0823e8e33 0x1c762ea81850bb1 0x161238fc0bb0405 0x71400a47218236)))) (q (q (q (w 0x83c0f84723826a 0x1c9e0f4843a8e4b 0x1ca61fd82d70a71 0x71a379c2490de5) (w 0x65423f472b83be 0x57c1db472d8326 0x1cc621284168e5f 0x52399c6eb0219)) (q (w 0x14b239ac6750c0a 0x1ce627687378a5e 0x152c286473b870e 0x143e297850e8a1b) (w 0xe1a24bc49709b1 0x39c00a44d98e0e 0x15bc27040e781c6 0x19642fd80e689c3))) (q (q (w 0x1a3400a473d81d2 0x19e400a473f8c3e 0x17ec00a46098c12 0x57c0d145fb8cb2) (w 0xe8c131847e8e83 0x1d0e0a381490742 0x182e148860b0029 0x7d23a2c57109ad)) (q (w 0x1c5c22147478e22 0x1bde37b84428e2f 0x136a3a4c74509c9 0xe8c23e474b8936) (w 0x157c28c474d8742 0xcbc3a8c4b70e9f 0x1d562b885168ea7 0x125c25b47578ab6))))) (q (q (q (q (w 0x12ec3a581f68eb3 0x30604680c08eb7 0x17de32085f70029 0x142a38bc7170a39) (w 0x83c356475d8e9e 0x57c103475f8c8a 0x1d8e1bb82908ec3 0x191c322833b0ca5)) (q (w 0x1d9e3aa85248ecb 0x12ea2b6c56f0ad9 0x5b40a5449b8936 0x191c10786ba8977) (w 0x6cc24784d08ed3 0x18140a5448f8982 0x13cc13e44c18d4a 0xe841d1847e89a3))) (q (q (w 0x1b4430f814a8c0b 0x4e424a84c48c3f 0x131602581aa892b 0x12ea3b5c42508a1) (w 0x114422a83a30852 0xe8c20a44bb8262 0x8fa3b7c39d0edb 0x68a3b8c24100a2)) (q (w 0x6141f04773830a 0x1dde21284148eeb 0x14223bcc38f07bd 0x1df6292877b8ae2) (w 0x1094226477f85d6 0x1e0e28684b88f03 0x4323c2c70f0a35 0x57c1dc47878ea6)))) (q (q (q (w 0x1e2e0af81aa8f13 0x116c2f581c10bb1 0x173a3c6c5ef08ae 0x19a23c7c24f049a) (w 0x18ea3c8c5cb049a 0xeea3c9c5b904a6 0x90a3cac27304f2 0x523cbc183098a)) (q (w 0x523ccc5f30c4e 0x282300c6710c02 0xe8c209479b83c6 0x60c0d3479d873a) (w 0x179c06c85c68f3f 0xe8c22745c78cca 0x6fc10147a1873e 0x12642a447a38176))) (q (q (w 0x18ac19d86388933 0x64c0cc83e08a93 0x15462b885508f4b 0x8a609f81450451) (w 0x1e9e0ef81e70481 0x12223d4c179034d 0x425f87ab8ace 0xef422047ad8272)) (q (w 0x1ec61a384428f5f 0x2190c3210141 0x7ca244c48b0912 0x1112245c49f09ae) (w 0x9a224fc1f50e22 0x83c2d847118492 0x83c31047b3841a 0x1ede10884428f6b)))))) (q (q (q (q (q (w 0x1ec23dcc20f0d39 0xe741c947b18422 0x13c1f24393826e 0xefc22247bb809a) (w 0xb5e16b85088f7b 0x1efe20d82490901 0x1d8a3e0c20f0d11 0x1d240f9476386e6)) (q (w 0x11f23e1c2690e93 0x69a3e2c48303d6 0xc6c18347c78326 0x1f2e19184828f93) (w 0x902280c5670a01 0x157c29d47118e22 0x1d1e3a384408a77 0xa42384c7090a11))) (q (q (w 0x8aa15dc31f0576 0x78413147cd827e 0x1f461a084428f9f 0x1134228816f0799) (w 0x16842cb80148fa7 0x1f5624b81f28b2f 0x9f400087ab09e5 0x11e40f5843a8f57)) (q (w 0x4ee09d80148faf 0x81a3ecc38b0829 0x70412347db8382 0x1f7e18f847c8fbb) (w 0xa8a1c8c39d0721 0x14bc2a647e1855e 0x1f9619e83848fc7 0x1f9e226816f08a1)))) (q (q (q (w 0x100c247c48f0271 0x1d4419647e983ae 0xfd23f6c1090fd7 0x104c16d819907aa) (w 0x4223f7c48108fa 0x70420c47f18156 0x6de0db82028fe7 0x1fd60f987590219)) (q (w 0x11f40f381990295 0x9a23fbc4510fce 0x103c21b47f984a6 0x1bdc13447fb83ca) (w 0xef420d843e8def 0xe223fec3b50826 0x200619787ff8ece 0x8fa401c14f075d))) (q (q (w 0xe22402c1e503d6 0x36408447078e0e 0xd1c37f8444900f 0xcf43a946ff877e) (w 0xf72404c7f10156 0x1f8c296480b87da 0x203626181388fc7 0xfea407c1c10829)) (q (w 0xf3a1e0c3c105ee 0xb241f24811884e 0x10bc0e34813871e 0x204c20984190312) (w 0x205600585f3071e 0x205e1c4877d05cd 0x7cc3a5c74b0a39 0x1d663ac81f29033))))) (q (q (q (q (w 0xefc1d4481b8212 0x113c10481f2903b 0x136c29f83a9077a 0x207e197851d0a5e) (w 0x1662410c1ad0c42 0xa6c4108349015a 0xe2c3e983330c56 0x18c42138413082e)) (q (w 0xe12410c6330c42 0xcbc08a85190dfa 0xa6c2a480b90b72 0x18b42ea836506ea) (w 0x18a441083630c56 0x1bf631088150c66 0xfea410c7070211 0x46c084482385e6))) (q (q (w 0x1664056881e904b 0x6b43e983330692 0x18cc3188427082e 0x1d4c084481f8c42) (w 0x1754414c0b9104f 0x4842dc482b81a6 0x20be08c85d4905b 0x17cc08a80e70b71)) (q (w 0x20ac073c5d50c4e 0x207c316862b0a92 0xe2c310862b0536 0x18a437e805107ca) (w 0x1f7237ec8150c66 0x10ac1fb48158312 0xe3c40984130302 0xe2240fc28b0c62)))) (q (q (q (w 0x116c31d482b85e2 0x20ce1b183731063 0x4542dc48358c46 0x1bf440a8834906f) (w 0x20ee05588209073 0x166441788090ba9 0x109c3e983490c5a 0x18cc14d80d30c62)) (q (w 0x14fc401482f903e 0xc04195851d0a5e 0x148c27184cb0a2a 0x2c400084910926) (w 0x209c2f88625016e 0xa6c069803b0baa 0x18b42a4862b0c52 0xe2c0f7830907fa))) (q (q (w 0x207c319805107ca 0xec073862c8077 0x18ac41c8629105e 0x40c2dc403b8dfa) (w 0xee164803a81cf 0x1c8c20c83d7048d 0x188a184c627106a 0x18ec07586fd88b6)) (q (w 0xc2404984170856 0x17cc313803b002a 0x106439186fc8613 0xf54209842b0c76) (w 0xee01d83090c4e 0xd8c2ea80d31011 0x18a414d862d0246 0xd2418e85990c56))))))) (q (q (q (q (q (q (w 0x18cc31884270fa6 0x56410f82048613 0x207e17983869007 0x99227ec4fd04f9) (w 0x10bc21587a501d2 0xf5c20b823f048e 0x20c2417c7f30382 0x66c08248318856)) (q (w 0x27c092814b0f4a 0x16642bd80bd1006 0x34c07783551012 0xc31885f31066) (w 0x46c31185d5000a 0x188c41884170372 0xa6c31085d5105e 0xe0a04fc6290c56))) (q (q (w 0x20dc08440ef85e6 0xe12417c0d301d2 0x20ce1b28375106e 0x20cc1b180d31049) (w 0x15c42af8525096e 0x2e419785170a32 0xa6c2a4809f0baa 0xc2431686290c56)) (q (w 0x188a04fc6330076 0xc2620987f31062 0x15c42ad87b50885 0x188405c832f0a2e) (w 0x175414d85490612 0x18e4315862d0c52 0xf54209841b084e 0xeda04fc633013e)))) (q (q (q (w 0x20441da83098062 0x104c21583f7027e 0xec04f828b071e 0x86437f403b8c62) (w 0x135e38584d6813f 0x2a408c81f3070a 0x1ca639483a89023 0x209605681231001)) (q (w 0x20c61df82f30e51 0x1c8a28ec52f0a39 0x2c0c548338312 0x13bc3fc4835838e) (w 0x13c426e48398a62 0x20e641c838489bb 0x146a41ec1c10df9 0xe0a2a5c32f0a96))) (q (q (w 0x62a41fc3fb0fc6 0xb5c1fd4841847a 0x7da16bc2f30dce 0x1dc2bd484389ba) (w 0x14f203bc05f021e 0xebc199853d8a96 0x80c0a684bb0146 0x10a40a582210402)) (q (w 0xf9402888408a97 0x3a42dc48418832 0x116c08a8623108b 0x211e06980b91042) (w 0xccc423883d0c41 0x18b4318840d0fa6 0x1ca241ec62b0baa 0x89c22a8849877a))))) (q (q (q (q (w 0x211c199833d0b32 0x10a42a5814b0c42 0x20c431c883d082e 0xa6c17988410716) (w 0x18ac31686290baa 0xb6c1f385f306c6 0xfb431d83f105c2 0x189c01d82910c66)) (q (w 0xbcc41f483d8c62 0x56c41988349083 0xf1c1da83b70062 0xf940f2814b0876) (w 0x20f41c784130832 0xa4416d83ed07e2 0x189c31885f30076 0xe2403b82ea8077))) (q (q (w 0x15c42af85250a16 0xbcc19585170a32 0x11541c6884880ef 0x52c29182270a6a) (w 0x166413e842909f6 0xce419e83350fa6 0x146605c81088a2f 0x9f4299856709e5)) (q (w 0x14ce181829089e7 0x43c08a80fd0b71 0xccc28b854881fb 0x18a4179829b00ee) (w 0xb3416f83f105c6 0x18bc2f985f10c4a 0xf9c1e883fd0c62 0x18ac319803b05f2)))) (q (q (q (w 0xec31386310a66 0xbc10345178c5a 0x5a422a48358776 0x52a41ec3c7076e) (w 0xc6c214829107e2 0xe3c41e8451108f 0x21061de88409097 0xf1c426c15b076d)) (q (w 0x10a40dc8414909f 0xc643fb848090a3 0xfb42128291062e 0x13de27b827c8633) (w 0x1fde2ac8339066a 0x10540f181e101cd 0x20fc423814b06de 0xa4c1da83bd078e))) (q (q (w 0xe3c17c83e700ee 0xec18c863b0a2e 0xbcc2f986310c4e 0x1664112814a81cf) (w 0xccc19e883d1096 0xb7c1f882e301ce 0x18ac148862d0c52 0x17cc1af830306a2)) (q (w 0xe3c01d86270c62 0xc415140e78a2e 0xeea0f1c3b5076e 0xfea18cc3b50e2a) (w 0x1dc3144715877a 0x152414882df05c6 0xbe431383030c56 0x39c18c82930076)))))) (q (q (q (q (q (w 0x18b43188517071e 0x1de212847c8077 0xe1a073c2090ff1 0x1d8c03b45178236) (w 0xf32425c63b108f 0x6e420b485382da 0x1d9c1c148558852 0x149428b4857865e)) (q (w 0xef41d485390ae2 0x10a40a5822708aa 0xccc19e87d30b32 0x18cc31885f310ae) (w 0xdbc42283628a2f 0x188c0bf851706ca 0xa6c17980b908b6 0x152c20b45178c66))) (q (q (w 0x188437e81c102fe 0x17541c5829b0a2e 0x18b41ee83e10c52 0x189c14885f3058a) (w 0x18cc01d862b0c62 0x18c4313803b1096 0x13ee27d827c8a2f 0x130c1d48523052e)) (q (w 0x108420981390716 0x14fc382841b083e 0xe0c296852f0ac6 0x10ea14bc2f3077e) (w 0x107e209841903ca 0xfaa210c5250e05 0x10841fd83450686 0xefc31786250a8e)))) (q (q (q (w 0x130e2ae843e8843 0x1494210846f0705 0x20c438685390ae2 0xe2c14d82f30752) (w 0xf7431485d50a92 0xefc31582c50c5a 0xec1e885170c72 0x189c14882cd0c66)) (q (w 0x1dfc1c444218c62 0x2ac08c88008a2f 0xccc1a485990a5b 0xa6c31887d305e6) (w 0x2e40f9454b8c66 0x18a42a585d48ac7 0x1084213862b0c5a 0x1b9c38487048a97))) (q (q (w 0x1bf61f4883e8be7 0x1bf23bfc37308f9 0xa5e1df829705e6 0xa5c418846f0e19) (w 0x1dfc31d42978536 0x18bc2f88625052e 0x11be31984130716 0x14e237ec47d0c75)) (q (w 0x152423745398e16 0x18ac31c86290c5a 0x11be01d84210a96 0x17cc1c582bf07b9) (w 0x1894314829b052e 0x1524319862f0be2 0x106c215863b0c5a 0x108431c862b08de))))) (q (q (q (q (w 0x1b9a14bc54b0076 0x64c0c544218536 0xb14148446f846e 0x15241de843e8a97) (w 0x156c31c862703c6 0x18a437385090ae2 0x18c418c8293057e 0xf74209841b084e)) (q (w 0x18b414b803b071e 0xf7431386310a96 0xa5e01d8297071e 0x802284c2190ded) (w 0xe4a2b8c203005a 0x2243cd439384f2 0xe4609b83908be7 0x5920e6c1350399))) (q (q (w 0xe8c21b41658262 0x10e61d18438886f 0xa8a1cac1370729 0x4d40e542a384e6) (w 0x62e099818a8397 0x6320c7c133031d 0x9dc183418d8266 0x59e0988166860f)) (q (w 0x10d20e7c135039d 0x4d40e444358746 0x71e09a81c68393 0x10ea385c3a30e4d) (w 0x4cc0c8443b8746 0xfd61d083f48323 0xad2165c2750595 0xe7c1e642b584ea)))) (q (q (q (w 0xf3e1cf83ce879b 0x1caa1fbc3a107ed 0xe8c15d470d826a 0x1c9e13b87c88577) (w 0x1fea395c2730fc1 0xc8c3eb479b8746 0x11be09a846e8f93 0x108a095c12b02ed)) (q (w 0x9ac14f41778736 0xb0e13682c2853f 0x6ca1e1c3990785 0x4a40a741b3825a) (w 0xc061378300829f 0xe320a8c12902a1 0x2f4401412f825e 0x108e1cd87e8871b))) (q (q (w 0x23ebc33d1049 0x124c00044918922 0x624680008927 0x9f209cc4bf0271) (w 0x13e413e448d89ea 0x118e2b5846284fb 0x1292257c56f095d 0x14bc25344a58abe)) (q (w 0x12a627884a8894f 0x13fa258c4f10961 0x159c26344bf8ace 0x13c62b48552898f) (w 0x2246c5690919 0x156427b40018ab2 0x9f62a2827c89eb 0x1412250c5230941)))))))) (q (q (q (q (q (q (q (w 0x148c24844f78a46 0x13e629184fa8923 0x1332256c4e30959 0x138c26a44cd89c6) (w 0x124e271849289ab 0x52098c1310029 0x4cc00a4137826e 0x4d609a80148267)) (q (w 0x5209ec13d0029 0x183c00a44e38ba6 0x13fe30b801489f7 0x52282c5b70029) (w 0x184c00a45238c36 0x1e003814a802b 0x52a006c00d0295 0x17f40a540118022))) (q (q (w 0xe5c138812e8297 0x9c613c8390825f 0x1e6a1cac39d0729 0xe8c3e443978636) (w 0x4de13c81368a5f 0x138a0a5c67b0295 0x19f427d44e38bba 0x13fe34284fe89f7)) (q (w 0x148a282c5bd0a09 0x1a0400a45238d12 0x108e0968422802b 0xea22a2c1191011) (w 0x14cc14b45538f0a 0x14ca2acc6310c4e 0xa5c3188627058a 0x3400381348a67)))) (q (q (q (w 0x159e12682688abf 0x632132c19304c9 0x15a612382410326 0xcb22b5c49109a5) (w 0x7ca2b7c4430eae 0xc6c20c45b789ba 0x6641fa431b882a 0x1dc40c645bd8902)) (q (w 0x4400387988ba7 0xbe420b45fd801a 0x5341dc460f835a 0x185e0d687d88c27) (w 0x113c30dc3b10401 0x1d5e0b187988cf7 0x1e160e080ed0402 0x9a22b7c0ad0add))) (q (q (w 0xf9c1ee479b8dd6 0x1f6612e84808f93 0xf943f0c19507ed 0x1fee18c86328fd3) (w 0xfea401c0ad0659 0x4c2404c47d07ce 0x8442b748258052 0x150627c85408adf)) (q (w 0x20c613487bf0885 0x1d5427788458ab6 0xa6c3fd484b8a3e 0x11f23fdc6310526) (w 0x79c2fe45bd8b7a 0x114423e848107de 0x216631884310fce 0x146242dc43108f9))))) (q (q (q (q (w 0x107437e485d81a6 0x18c42fe441d8836 0xa7e010829e8bfb 0x9a237ec31d0fbd) (w 0xa7c17347df8246 0xe3c20f429f85d2 0x21861c783dc90bf 0x10fc22281d902ed)) (q (w 0x218e216841483b3 0xb3c17348658372 0x74249486785a6 0x21a617582e70086) (w 0xcac19780810601 0xc04434851490d7 0x206195832f0102 0x9f2436c2db0595))) (q (q (w 0xbe42898297054a 0x1894317832b10d6 0x14841b8427d8c6e 0x10c161437189ea) (w 0xfaa289c2eb05ce 0xfae1df83fb05aa 0x11c02680730af5 0xa841c28799021e)) (q (w 0xec29482b3055a 0xcac43083e50e9e 0xe3c17c830506ae 0x1ce41c240478526) (w 0xa1c14b407384d2 0x1d5a156c63110be 0xef41dc85218f46 0x1d5e221843f0412)))) (q (q (q (w 0x100c1de86130e49 0x18843da8443088a 0xcac20087048c27 0x149429487550dea) (w 0x56c01b817290df 0x17f41de857b043e 0xf9c1f7825707f6 0x18ec20d841d0902)) (q (w 0x18d422f862308ae 0xb241b1417388ba 0x5cc3ab441d81da 0x1074309845f0c46) (w 0x117c311845d0c6a 0x21ce434850690e3 0x219c17f88758a26 0x21c4149832b065e))) (q (q (w 0x1dec3aa84990dea 0x1494295852909ba 0x18941b287030a62 0x219e179845d0be2) (w 0x110c10485210409 0x28c05c84010c42 0x21c414988570656 0x18d422f8623083a)) (q (w 0x1d5429884dd08ba 0x1bd429584990a4a 0xed2290c3830a52 0xfec12183bd07ae) (w 0x80a438c3e708f6 0x11bc05185fd043e 0x100423f832d04ae 0x115c31d87570836)))))) (q (q (q (q (q (w 0x117c311817f0312 0xf84309845d0c6a 0x115c31d863910e2 0x117431a845f0c46) (w 0x17cc066446f8c6e 0x188422182090406 0xcac05180b90802 0xa4c15782b310ae)) (q (w 0xdec1a9835508de 0x1bd429083730ec6 0x14a426e87550932 0xe0c29885250a56) (w 0x18e4318862710ce 0x115c31d85490c56 0xace17985d50c6e 0x122422182170271))) (q (q (w 0xcb4020840105fe 0x12743aa86f5021a 0xa7429885250a52 0x46440088210712) (w 0x102210bc2f30156 0xf94123838b035a 0x18840b987570312 0xcb419580b90526)) (q (w 0x1d542a884990dea 0x1c0c292852b0a52 0xbe41a8835d06be 0xbcc10b85990566) (w 0x18e42f886250c5e 0x117c31185490c56 0x175431b845d0c6a 0xbcc437870282e7)))) (q (q (q (w 0x17540b986330536 0x18dc2a4862b0c72 0x85e265815082e7 0xcb2159c49103ee) (w 0xa141fb43738802 0x21841f2803b032a 0xa841dd4409871e 0x14861de86fa88df)) (q (w 0x1e64237c16308dd 0x1ff22a8c38f0386 0x1dec37a86e70526 0xafc38185250a52) (w 0x1064179809306c6 0x1441b14613871e 0x71c2a888130592 0x106420981e50c26))) (q (q (w 0x15462ea838f052e 0xcac1fd82930a41 0x149429587550932 0xd7443083e70e06) (w 0x17542a8852185f2 0x534421455185e6 0x2e43fe83bb0aca 0x6b439186210542)) (q (w 0xa5c20c87f3083a 0x1754290838f0c4e 0x18ac31c82f30aa2 0x1022290c1730a92) (w 0xeda156c2ad06ae 0x21822a8c3bb0562 0xe3c209847506a6 0x1bec1f388408c27))))) (q (q (q (q (w 0x184c1ab804710c2 0x18ac2908365055a 0x632023c1730a92 0xd84241824704b6) (w 0x422156c2cb05b6 0x1f6c2b280a3093a 0x1e6410481630886 0xd8c06980eb0f0a)) (q (w 0x46c20b841b055a 0x205a290c5d50382 0xa14206811b0ff6 0xafc16582ad0fde) (w 0x17542a4862b0c62 0x20dc41042ad85e6 0xab41b180d301d2 0x18ec29086210172))) (q (q (w 0x18d4230862308b2 0x15240b980470baa 0xab617986390c56 0x2843da80fd0ded) (w 0x10b40e0824904ba 0x91c121841b0856 0xd8c02a80490fde 0x1754156800b01da)) (q (w 0x5cc2a486390c62 0x118431184590c76 0x212a07ec0470c6a 0x2e419687b50236) (w 0x80410f80be855b 0x17f4001815b0fb6 0x91c12d8257031a 0x902290c1c10482)))) (q (q (q (w 0x1882309c481081e 0xd7c2ea8521055a 0x18e407e82f9060a 0x18ec0b985490c56) (w 0x18d4230862308b2 0x15416540fd808e 0x105c23c8240855b 0x18c24882168a43)) (q (w 0x4340fb80d701aa 0x70431080b90a32 0x127426e8521035a 0x175408a83850a62) (w 0x18ac2f8862506aa 0x188c0b983a50a92 0xdec2dc836508c2 0x18d422c863b01fa))) (q (q (w 0x11e07e8351008e 0xb0a07ec2f3102d 0x204283806104f6 0x1d5443480d30216) (w 0x2c41b1849d0ef6 0x200415f85310a4a 0xbcc08d88170712 0x188c23085d5042f)) (q (w 0xa6c1fe85f10c4a 0xf4410b47578c66 0x189431387f30722 0x18cc14d83fd0be2) (w 0x15240b980470eae 0x108210bc5d50c56 0x1ed61b18785857e 0x146c24e850d105e))))))) (q (q (q (q (q (q (w 0x188405c832f0a3e 0x15243ab85d5042e 0x11c319829b02e6 0xc3438242178c56) (w 0x1d5437a80810656 0xe0c29285290ef6 0x9023abc29b05e6 0xd943ab47ef81d2)) (q (w 0x18e42f88625042e 0x18cc0b983fd0a92 0x1c0a0b9c62b008e 0x1d3c29485d505e6) (w 0x15240b982f90656 0x18ac02386330536 0x5ce0f081ca808f 0x42210bc2470486))) (q (q (w 0x6b40f944d989b2 0x18e637c82688a93 0x1be621681bb0829 0x262072c0e50485) (w 0x1bec31947578136 0xf740bf83f68ff7 0x5fc12147fd87ca 0xbbc1f483fa9027)) (q (w 0x11e023862c906f 0x9a2420c1c10401 0xab412347bf8f7e 0x210e24a8556855b) (w 0xdd4148486782ee 0xb843f0437586f2 0x13423f0c3dd07ca 0x21be28985018a02)))) (q (q (q (w 0x108419c829b059e 0xf0a187c30f05e6 0xc40b243c38a82 0xcc22a0c3b7076a) (w 0xe0a17fc2ff0162 0x78a43bc367066a 0xa4243cc3b5055e 0x21f61a5887b8692)) (q (w 0x166406981191075 0xccc18b834906c6 0x20ee0f385fc8693 0x21fe1f787a50905) (w 0xf0a440c24f04d1 0x2022155c3fb0556 0x113a1e1c3bd088e 0x202a441c433043a))) (q (q (w 0x96c241480b858a 0x95c240488587de 0x18aa444c433110f 0x18841dc82930fae) (w 0x89c11081690b32 0x22242fe83c708aa 0x2042445c2f3110a 0x8842cc8621067a)) (q (w 0x5fc0d685fd044e 0xd4c1aa83e10482 0x18ac02383650412 0x11340f4847508f2) (w 0x222c3b183c508aa 0x204602386310c4e 0x8842cc87d70c41 0x202c148488b844e))))) (q (q (q (q (w 0x189c42c84550796 0xbcc44586350c62 0x18cc1c9862b0536 0x221444485fd1022) (w 0x188c023862d0c6a 0x24c0e548598c76 0x11dc446c23f0486 0x117c22e8858911f)) (q (w 0x17f242cc63708ae 0xf8c0bf888b9116 0x113422a843308ea 0x141c28982d10e2a) (w 0xafc03080630926 0xa6c17382eb05fe 0x204431985f10c4a 0x126429287550ef6))) (q (q (w 0x16e408a83870a56 0x11c31a82f306f6 0xe4c42c862b06ca 0x188c2ea862d1022) (w 0x18ec22e863508be 0x1c6238ac63708ae 0x2ac227882108ee 0xee42cc81690232)) (q (w 0xd2414882af0696 0x189c1f683d507ae 0x17f41e383330c62 0x1d21a4c889110a) (w 0xba415d805d00be 0xafc16282c9056a 0x2e4101862080bb 0xbe4183832d0122)))) (q (q (q (w 0xf8411d823706c6 0x1dec3aa857b00ba 0x112412e87030a4a 0xd2423e84830dfa) (w 0x189c1e3887905e6 0x22142fe83330c62 0x17631580471112 0x16641a5880b10f5)) (q (w 0xe4c14d82f30a5a 0x189c315805d0c66 0x17619980470c62 0xd4c15dc17f07c1) (w 0x220c0ad88710bfa 0xee40a681f70c42 0xa6c41784070c66 0x13743aa8499065a))) (q (q (w 0x14ac055852d093a 0x166431585310a4a 0xabc1a582b90706 0x1741b2876305e6) (w 0x188c31a87150666 0x115c22f845d0c76 0x18c4313862d0baa 0x141a02ec637008e)) (q (w 0x18403183078926 0xa6c17f82eb0a26 0xd260df820685ff 0x120a37ec21d08a1) (w 0x1c661f7871584c2 0x89c2cc80ad0c41 0x9842fe48118442 0x6fc3cc482f84be)))))) (q (q (q (q (q (w 0x2166017872a8f33 0x21c6313838f10f1 0x8fa37ec4290df9 0x102243dc1c102fe) (w 0x1062299c3c50a66 0xec4234891860a 0x1202449c6310c4e 0x1f8c1c348958332)) (q (w 0x20b6417882c912f 0x1dc17983e7107d 0x189c1de82b90ec6 0xd8a44cc3330c62) (w 0x1cdc1c442cb8596 0xf0c2dc854d0242 0xccc1e3882f05e6 0x20be0e082408787))) (q (q (w 0x144a44dc4590c69 0x4bc29a84f705e6 0x146c286870f0752 0x2184319829b0656) (w 0x156417c82cd058a 0xff41e882970076 0x18b41de82b91136 0xee315805d0666)) (q (w 0xd2c2cc852d0ba9 0x140214bc333052e 0xb3c23585130782 0x14a4210838310ee) (w 0x146c3a7850d0932 0xbcc14b82f90656 0xccc31686250c5e 0x21c4319829b07a2)))) (q (q (q (w 0x18ac02e80470076 0x10a40dd84168077 0x13de43b8080852f 0xee31d803b1135) (w 0x1406283827b0a25 0x1dec3aa88690102 0xe0c42b8525014e 0xfbc0f3888a814f)) (q (w 0x29c1b280770902 0x113c43886330536 0xd2c15c82f30b32 0x18941e8862b1126) (w 0xccc31683fd0be2 0x17401d8047084a 0x21c609f83f4814f 0x18840f980b90ba9))) (q (q (w 0x21de10481ad0382 0x1dc44483f30bf9 0x18c431387630522 0x166405585d48c63) (w 0xcb440886310696 0x21dc20b82f9062e 0x14c429284dd0eaa 0x3bc31584250666)) (q (w 0x226422784610c46 0xec21283330c5a 0x29c31a804700ba 0x7cc307832c81df) (w 0x9a427287450eaa 0x8842cc86210246 0x79c2fe82271022 0x6641e1844f0412))))) (q (q (q (q (w 0xd9403b84810492 0x1094199862d01de 0x11c02e803b0c56 0xea41e986e681df) (w 0x188c43b844f077a 0x1374286870f08c2 0xbe4195851f0a36 0xe4414d8413082a)) (q (w 0x18d431580ef0c66 0xccc01d8425014e 0x18b4023805d0c4e 0xa4c14d87fa8077) (w 0x140c19c84f4814f 0xf44053851304fa 0x3be1fe86250c5e 0x29c077837f04f9))) (q (q (w 0xbf443940ef87fa 0x1d5413e85130656 0x20fc29283e90ef6 0x17c4312838310ae) (w 0x1921bfc2f30c6a 0xe1c250801f0236 0x1ba439b8535075a 0x1ca42a3854d025e)) (q (w 0x10c43783e9106e 0x1894317842105d6 0xdfc19a833905e6 0x13cc09740658536) (w 0x14ec2a383a9106e 0xcd4032850b0ef6 0x18cc14d837f0672 0xff4312862f0a66)))) (q (q (q (w 0x18d431583bd0c76 0x1cdc18784f680cb 0x151c2a6877b0eaa 0x18cc235829b07f6) (w 0x18ac29982f300ca 0x17c4312862f077a 0x18ec22c863507fa 0xbf418382c280cb)) (q (w 0xcac021801d04f6 0x1d5437382eb0102 0xe0c42b85250ef6 0x164038401d85e6) (w 0x1e4c01c8125060f 0x1154113857b0bfa 0x113420d842908e6 0xe631d85270ada))) (q (q (w 0xe1a187c11b0ba9 0xfa418785590072 0xbac437805f059a 0xcd419c82f30c5e) (w 0x29c00e833d0b32 0x18ac31285f107fa 0x19431d84590c6a 0x11c02e803b0c5a)) (q (w 0x14ac1878386803b 0x18b4179801d0a1a 0xf042048632803b 0x1264373886f057e) (w 0x18d4312862f0a1a 0x2104310403985e6 0x53424a82090416 0xaac09783af04d2))))))))) (q (q (q (q (q (q (q (q (w 0x13e429d85470a6a 0xe04285877b09fa 0x146c13e80ef0672 0x18bc179803909d6) (w 0xff421e85f10c4a 0x11ac236845b0c46 0x18ac053836b06ce 0x18ec22c8635003a)) (q (w 0x174023862d00ca 0x20b439d8268803b 0x225a01cc2090492 0xf9c2dc83fb0242) (w 0xe4240847f06f6 0x11443f3862d05e6 0xec212844d077a 0xe6023801d00ba))) (q (q (w 0x1dc24081991075 0x1f9c228803906ca 0x17401d801d084a 0x6540c5401d808e) (w 0xa1c21887d28073 0x11e19e88028077 0x1763b1885b0521 0xe12032c08f0481)) (q (w 0x10140f940a78aba 0x9f605c810c81df 0x104a155c0ed1029 0xa2c1a6430f884e) (w 0x7840e3434d850a 0xe060e2824686ff 0xe221e0c4f90aa9 0xe221e1c3fb0fc6)))) (q (q (q (w 0x89c22a43d38986 0xfd2202c3c707d3 0x106c40444098516 0x1286391824088e7) (w 0x114200ec01d0c51 0x10b424044c38866 0x13d6216847e89e7 0x13de227831f0871)) (q (w 0x16a293c38f0829 0xe3c18c42dd85ba 0xb404881308633 0x6a40b083908a57) (w 0x60c1214391830a 0x15361b788388a67 0x91a2acc2190ca5 0xe3c1f2455d830a))) (q (q (w 0x15ee22d863c8adb 0x1ce1a3821900e5 0x84e125821304d1 0x166612181e1048d) (w 0x192c008800d0bed 0x17c607482428b73 0x104a2dcc0070b71 0x6a22fec31f062e)) (q (w 0x614121460f80d2 0x188e1c785fc8c43 0x1c0a313c1e10901 0x2ac3c346298ece) (w 0x18be20d87168c5b 0xba2318c02d0351 0xf040ec46338efa 0xf0632585b883b3))))) (q (q (q (q (w 0x1fa22dcc1c50481 0x224231ac861071e 0x19042fb863b8e46 0x6ec21484148e1f) (w 0x1ca60ab81a28e2f 0x1cee1218093047d 0x5da3bec5250709 0x134c2aa81b308b6)) (q (w 0xb441fd44d383ae 0x14fc28782ef05ce 0x692168c6e90a8e 0x53424f42ef829a) (w 0x127e1da83bb077a 0x71a2aac08f0269 0x1e1e20c841303ca 0x69a3c9c15d0341))) (q (q (w 0x57c10247d3830e 0x4cc09881aa8fd3 0xeec0b681648ff7 0xb841fb4165876a) (w 0xf9401c83dc9007 0x20260cc83f68073 0x2046014802b0775 0x7841f18237038d)) (q (w 0xfb423e847f05b2 0xd5c11b83e285b3 0x120240ac47d08fe 0xf9411b882d86a2) (w 0xae4227870d06ba 0x25c16c82770522 0x17f421284150826 0xe8440a81c685b3)))) (q (q (q (w 0x104c04b82d90292 0x11fa16cc425082a 0xe7c2af83ef04b6 0x1f9c226870d03be) (w 0x9dc04b82d908a2 0xb6621284150826 0x20561ef82db07c9 0x7241bc2f30b01)) (q (w 0x5040e38839830a 0x104c04b82b9079a 0xbcc1e1483b882a 0xbcc31983888787) (w 0x20fe05c832c8c67 0x205242bc2530b85 0x17f415c82911076 0x20ee1cf841304ee))) (q (q (w 0x157c1f8817f07c5 0xa34162834f044e 0x1ff2146c1df050a 0x9dc16c828d06ba) (w 0x20ec227870d0bfa 0xa3620a8413012e 0x62c001872b02c9 0x177c06c85be87c7)) (q (w 0x3642e1483b8cb6 0x20ec1e1865f0bc6 0x20440b081a890b7 0x6ec1f18187026a) (w 0xe841f883c70abe 0x218431a83e510f2 0x25c13b82d906ba 0xa3614684150826)))))) (q (q (q (q (q (w 0x177c2f1829b05ad 0x1fd21f1c5e10bce 0xd74209486f8172 0x157c386817f07ca) (w 0xe7c3f3845103be 0x9dc04b828d089a 0xba2146c4150826 0x2024121487385e6)) (q (w 0x133a404c81507be 0x1c27f44cf8922 0x17ea43bc6c9001a 0x222e331800d000e) (w 0x1c09981310345 0x2092449c14b001a 0x20960d381a30096 0x2092445c0111115))) (q (q (w 0x4444948978e76 0x225e44b82429127 0x1794449889982f2 0x34271489b8bba) (w 0x179400885e5000e 0x11fc1918436913b 0x57405e8206913f 0x105418d870a9143)) (q (w 0x29e05384428e17 0x228e12381930481 0xeda452c5510545 0x79c11f48a7871e) (w 0x22ae0b481a29153 0x96c1f7889f1109 0x22b612d888c913f 0xfd23e5c7cb086d)))) (q (q (q (w 0x22be240847f05c2 0x11f2458c19507e9 0xfbc1ef4895912a 0x90a45ac17b1167) (w 0x22a245bc1790f8e 0x1f2c21a48a983be 0x1f2e212847e886b 0x32245cc29b0c85)) (q (w 0x8fa190c0cf0642 0x6141f248bb84ae 0x22fe0c288aa917b 0x2274460c1550c1d) (w 0x5e40c181331187 0x19c09848c58bba 0x23140d381a300d2 0x9c31848c58bba))) (q (q (w 0x231e0ca889c8c63 0x804464c6310aa9 0x5fc2ec48cb840a 0x233622c845b0bd2) (w 0x66409f81451135 0x114415c88529137 0x214c22a48cf889e 0x233c21c831f050e)) (q (w 0x2014028824090a7 0x68a468c1e503d6 0x1340c748d3832a 0x4fc45588d58352) (w 0x1d7417348d782d2 0x9742f842e78656 0x1d7611084548be3 0x1bea46cc25f0901))))) (q (q (q (q (w 0xe246dc2b9055e 0x56c0ab81c70016 0x10642148833113a 0x23761c785dd0826) (w 0x237e44e81570ba9 0x1752470c3c7076d 0x23961f288e3830e 0x4fc0bd83cf0a81)) (q (w 0x23a60ab81a891cf 0x22740c581571149 0x239a475c055071e 0x4fc0bd85410562) (w 0x140de81c311d6 0x5bc10242b1871e 0x22740bd85d48a83 0x10bc0e3854111cf))) (q (q (w 0xb1414883030826 0xa84018802f03c6 0x17942ee82b109c6 0x1c72158c055071e) (w 0x138a158c2b1045a 0xc6c2a582a1060a 0x177402a82b10832 0x138a158c38f0bca)) (q (w 0x237a2a0c3050592 0x106420f81e507de 0xa842a885410826 0xac41ef85e5050e) (w 0x4fc1e748df871e 0x104c21583f703c6 0x237c14883df0606 0x17742f282b1102a)))) (q (q (q (w 0xe3c47282b1871e 0x104c21583f691bf 0x15da472c28b0606 0xb8c16f807580ea) (w 0x204401288e50522 0x6542f285dd0546 0xe3c15883e510c2 0x24c23a8362804b)) (q (w 0xc142098419083e 0x15be1a0856e85bf 0xa8446f82df09c5 0xac44308025050e) (w 0x18d2012c38f0bca 0xac614282a10a82 0x205443083c7118d 0xac4148854b03c6))) (q (q (w 0x109c1c785e50bba 0x2372158c0250852 0x22741e383b70062 0x941c78861032a) (w 0x17741488815058a 0x9421484270bca 0x116c2ec42df871e 0x106416f82a10e46)) (q (w 0x17bc1c785dd0562 0x6a41ae80388563 0xa3201cc38f0826 0x204401880390382) (w 0x104c20a809709c6 0xe6012838f0562 0x22741f7872d0ef1 0xb6420a81b9109e))))))) (q (q (q (q (q (q (w 0x1752158c38f084a 0xe40c087bb034e 0x22741c780250562 0xe3c01281b9109e) (w 0xf94029880885bf 0x177421481c71066 0xe40058003071e 0xa3416f80250562)) (q (w 0x14e012838f05be 0xe4001854107c9 0x14c20c80250562 0xac401c88e3071e) (w 0xa1431a4025804a 0x1054214842d079e 0x6040b2889d0372 0x5b40018055030e))) (q (q (w 0x9437d838f0776 0x138c0b0818a8073 0x104c20a80970376 0x17bc22d871c80a7) (w 0xeec0a28053085a 0x239c01c8025071e 0x1bec1c783bb02da 0x12403a4039804a)) (q (w 0x17540b084e30f76 0xac41e782b7057a 0x9437d83bb02da 0x14e1c7803907ca) (w 0x5140af889b038d 0x10ec20a80758baa 0xeec0b683cf050e 0xfdc0a280250df6)))) (q (q (q (w 0xe41ef8053102a 0x1d418d42b1871e 0xfdc15883c50522 0xeec37d85e50bba) (w 0xe440a83df004a 0xc62029c053071e 0xa4203ac287084e 0xfbc03a841f078a)) (q (w 0x25c0de8413113a 0xeec0b685e50bba 0x20541ef80250df6 0x14e029838f0072) (w 0x1d644e83ef0875 0x1d40a2842d07ed 0x105418d8291078a 0xe41ef881500a6))) (q (q (w 0x9437d83bb02da 0x962f285dd071e 0xe62ec845b0bdd 0xccc19d84550bd9) (w 0x19ac1a0859c80a7 0xcec1a085a680eb 0x16c419e86ba837b 0xd1c2d242b1837a)) (q (w 0x25c0e642b78d42 0x1ab215ec1e5081e 0x16b2158c2b1056e 0x1ae216fc6b7067a) (w 0x68a18cc5af067a 0x23c0e6404d809a 0x6a20e6c2050402 0xb8c02d404d809a))))) (q (q (q (q (w 0x150601285ea80b7 0x20022a5c16d0351 0x55c44945d58536 0x15da396c39d04e2) (w 0x61440247218e42 0xa14145834e9013 0xe5613c83949067 0xb72295c2770a55)) (q (w 0x6f415b40498092 0xade215877e837b 0x134a16ec0110abd 0x51444f44d38806) (w 0x107e3ce841e8abf 0x14b201dc28f0075 0x1e84467428f867a 0xb760a582dc8a5b))) (q (q (w 0xe42039c12300e5 0x4542e743918012 0x198c445477f8d7a 0xc6c21d8414909f) (w 0xe3c18482a29117 0x8c0a743098df6 0x1340ca818e829f 0xa6c36c489b8346)) (q (w 0x57c296489f8d3e 0xedc2a883ce918f 0x23761498788919f 0x1b922eac2f30ba9) (w 0x113a46fc6d9077e 0xefc2f648e383d6 0x231c10048e58bce 0xfda463c1b90852)))) (q (q (q (w 0x1b82473c3df102a 0x1fea475c6d5077e 0x4429148ed8022 0x23be3668007001a) (w 0x8fa452c8a50775 0x4409b48f1832a 0x23ce1ce8007001a 0x4c247ac1b505b9)) (q (w 0xefc22048f78022 0x23ee0c2889691f3 0x9e413a82810ff9 0x35c06a84928503) (w 0x90c12c88f481ab 0x1a40d54493848e 0xbe01782048ffb 0x704420802d0405))) (q (q (w 0x56447a820291fb 0x5e40d148ff805a 0x10d621a847e9203 0x22bc21a8409086d) (w 0x7040da84388813 0x91c02587c6886f 0x2341234903847e 0x241e0df8203120b)) (q (w 0x802484c7bb0979 0x56c47a490b82be 0x2292486c203040a 0x3ac412490f82b6) (w 0x244e14d85de9223 0x23ca040c29b0101 0x23ca48ac8a91156 0x90248bc21d0442)))))) (q (q (q (q (q (w 0x442cb491984ae 0x16a400385a9001a 0x3400380148b53 0x81248dc6c50022) (w 0x1cea48ec21f02a6 0x1c099473b82f2 0x1c300491f8022 0x180634a8011001a)) (q (w 0x199a490c425089d 0x1692491c45f08ba 0x1822492c0b90152 0x249e0068011000e) (w 0xc014818f034d 0x1764055865c9253 0x2ac322492b8b3a 0x249a492c9250b36))) (q (q (w 0x125c28549278d66 0x4400384fa925b 0x21da360c6c1001a 0x2e40fa48778022) (w 0x1d6e05c875a925f 0x1c941d5841b0c2d 0x1bd424b853b0882 0x22ce0bf88b28c2f)) (q (w 0x24c6106811704d1 0x7ac46886f10261 0x7a41008203005a 0x2e435046f183ca) (w 0x13542ab48d18bc6 0xe8c1cf844c89ab 0x9dc141841e8aaf 0x70420b428384f2)))) (q (q (q (w 0x24ce14d82ea883f 0x234a3e6c1450f99 0x5540d448d382be 0xd9e1b384f8926b) (w 0x17c23efc2190fbd 0xfac1c34937830a 0x13f449dc2f51273 0x13e249ec343068a)) (q (w 0xffc09785351276 0x11142208343068a 0x13b437a84990e6e 0xefc13484e909d6) (w 0x14dc24a82150496 0x1a4391412f825e 0x1aba1ffc04d0352 0x774433453588b2))) (q (q (w 0x9a422284410686 0x219e22d865c8a6f 0xd9a415c3451055 0xff40e6436786d6) (w 0xedc2a588ce9277 0x240e0c18902927f 0x1aaa4a0c2f30d1d 0x53c1d5494388ae)) (q (w 0x1cd20a7c3bf103a 0x219c357481d80d2 0x251e3dd87d2928b 0x53c22284cd1279) (w 0x1ba437a84990e6e 0x139427484eb09da 0x131c0a744cd877e 0x92c2ad81390dd2))))) (q (q (q (q (w 0xefc26682690a6e 0x151c49e8388899b 0x53c29f86e90e6e 0x85424a8139098e) (w 0x117c355414f899a 0x225a263c38f042b 0x19c3cf44cd84b6 0x1e7e40888a48a6f)) (q (w 0x12224a4c305082d 0x55c470494b81ba 0x13044a6c38f11c3 0x25460a681f6929f) (w 0x207a4a9c05f0351 0x68a4aac4b30a4a 0xd9c4064957829a 0x256e092858292b3))) (q (q (w 0x249410687491261 0x12223a4c6450b4a 0x9842604931816a 0x106c3d7495d84be) (w 0x1341c7818e8f5f 0x1a9c3948157076e 0x1bd422083bd077e 0x1ab43af826909d2)) (q (w 0x1abc23e80770836 0x149c353495f90ce 0x1aa44a083fb077e 0x9a427584610932) (w 0x226a293c6ad0ebe 0x248443e816d07da 0x1a824b0c2270fce 0xf9c23b89610a4e)))) (q (q (q (w 0x197433a86a512be 0x1abc4ae82610492 0x219c357837b10ce 0xfbc23086a892bf) (w 0x55c1c7855092c7 0x25041fd45518d4e 0xefc22085610932 0x1a941f682910aa2)) (q (w 0x154635083e70cea 0x5ac08080c1019d 0x226c171834d1252 0x10ac2a883f511ae) (w 0x109435689630982 0x10b432e84830836 0x1d7c43386af0902 0x219c3578481084a))) (q (q (w 0x1abc4ad895f06f6 0xec444d40c190ce 0x114415c83cd071e 0x1ddc112892112c2) (w 0xf9c0cc852704c6 0x1abc33a86a508fa 0x19742e0824d10ce 0x250449c86a682d7)) (q (w 0x1aa424c87370ef2 0xd141a184eb09da 0x1bdc134819308c2 0x11dc356875f04c6) (w 0x19cc20d8425085a 0x93443386af0d46 0xb8e350865d0b82 0x1224085803d01f1)))))))) (q (q (q (q (q (q (q (w 0x2bc05a849d0962 0x25041c384d90a62 0x180c35186730272 0x19140e880d9049a) (w 0x42c4aa868e807b 0xf413187c700be 0x1a84171816b06ca 0x19742f085c101b2)) (q (w 0xfbc260403d8182 0x1184354855102d7 0x10ac21686ad0ebe 0x1204241841b084a) (w 0xd361a8841685c7 0x25041c344b185c6 0x1d7c13484ed0e6e 0xd9435084b1084a))) (q (q (w 0xf42e0824d05c6 0x197406088670d5e 0x159411785b6807b 0x106c21286ad0f62) (w 0x30635085a50c8a 0xb8e25982330211 0x249413484e50e92 0x19142d2820d0bc2)) (q (w 0x12dc11787d48963 0x83425882310212 0x16942f089250c8a 0x9c201ec65d007a) (w 0x13cc26044b187da 0x10cc26044f392ba 0x154610a865c8a4f 0x17c4394561807a)))) (q (q (q (w 0xafc0d486a10fab 0x25c04983630d1e 0x5342798141038e 0x1dec35487250e32) (w 0x9a427284610e8a 0x191432e86ad0ebe 0x13ce43386af035a 0x21f420983c70961)) (q (w 0x89c3f380971242 0x120412f895d038e 0x1544279842500ee 0x158435786750d4a) (w 0x5d40d244b190ce 0x1c9411a805f029a 0x12cc3a284df0216 0x1ab43af826909ca))) (q (q (w 0x1f3a0d2c0d90c8a 0x109403b84810332 0x12c42e08215034a 0x15840d685e10d5e) (w 0x16a0d2c65d10ce 0x3fc0818487024a 0x24c044814503ca 0x7260e781c90016)) (q (w 0x40c092819b00b5 0x2c049808901fe 0x120c20682bd0f0e 0x9342e081c90902) (w 0x19742b081a50492 0x1aaa02dc8670d5e 0x19740d681b1007a 0x1d242f0403d8c8a))))) (q (q (q (q (w 0x1abc0608480834b 0x169410685e1124a 0x16c0d282490c8a 0x85432e8867007a) (w 0x2d4267405b8cba 0xfc403812b015e 0x12bc11a80f908c2 0x139427384b309be)) (q (w 0xddc43e403f81b2 0x19d4352842508a2 0x9a4104875f042a 0x19cc1bd85c1007e) (w 0xd942f086450c06 0x9341bd85c0807f 0x9343e1403f807e 0x2494106837b0b82))) (q (q (w 0xf402d803f0b4a 0x219c35786450cba 0x46c350403d8bc2 0x120201ec5e1007a) (w 0xbcc37f403f884a 0x2d61e2845480b7 0x30609c80db1295 0x18aa057c0af1261)) (q (w 0xe3c16c403d807a 0xafc439868e81f3 0x69604b81c68257 0x71a0d8c9250bc1) (w 0x22920e4c413060a 0x88426041cf871e 0x17c095424d843a 0x2322095c1a707c2)))) (q (q (q (w 0x57c3f48201009a 0x7a40f3847e857b 0x79c4168416890f 0x232a257c1e903be) (w 0x12bc10a44b1809a 0x5ec09544af8cba 0x169410f84c107de 0xf43bd89410dfe)) (q (w 0x125449e412b8412 0x156c13484450496 0x4ac27285250a8e 0x19cc35383bf095e) (w 0x1a8432e86030d46 0x1ab41e8820908ca 0x5bc263872e8257 0x68c0bd84af0982))) (q (q (w 0xf432e812b02be 0x1aa4230865c8257 0x18ac4a2812b095f 0x2504097814e8257) (w 0x1a8c33986a708be 0xf40f7865d0c06 0x19d415e83d10d5a 0x119401e862b0d42)) (q (w 0x4ae4a2812b095e 0x5ec1f0835300ed 0x1d041c9412f87de 0xfbc0bd83df025e) (w 0x149a0a7c03d049a 0x69c0a9852d02f6 0x5ac1ef44c78352 0x54c296819f0866)))))) (q (q (q (q (q (w 0x131c33a87bb1196 0x109429684b082d7 0xf433a816b0726 0x4bc4a7416b829e) (w 0x1d8c240412f918e 0x10cc0f083c5098f 0x242c09781cd1106 0x1a940a7816b02be)) (q (w 0x4ac257803d0cea 0x2132095c9450c56 0xe3c432412f82de 0x9241b28480829f) (w 0x1114188817682d7 0x46c2f043118882 0x4ae350812b099f 0x137e0f081e70401))) (q (q (w 0x732273c1c31121 0x116437244f382a6 0x83c13445278dba 0x15ae2b581b28ac3) (w 0x156c13484710885 0x240ae84b088e3 0x3960c180e48dff 0x1c0068131040d)) (q (w 0x1c9647a814b0022 0x91a397c0670bed 0x37a132c24104ca 0x90a000c0010956) (w 0x1d260cc84ab832a 0x1a7a3ddc1790039 0x115c37047cf85e6 0x37c2568514905b)))) (q (q (q (w 0xcc206fc0850602 0x72256c26b04de 0x17c0a6884d8352 0x4b4041856a90cf) (w 0x17c0d3801c8ad7 0x2e43ac85189123 0xfc61f883e08eb3 0x226e22c84570db5)) (q (w 0x1b7a463c0370199 0x82c09c48c988ba 0x92441c82429197 0x184031800091af) (w 0x1ff60c287fc9253 0x91a498c3cb08a9 0xbc440049399072 0x254214ac2950672))) (q (q (w 0x9f2178c4b7092e 0xcec2c6493d80be 0x251622c86b69283 0x7ca4a5c3c70771) (w 0x115c2f744d789ae 0x254622c8654929f 0x1b8a426c05f1099 0x20b437248c99192)) (q (w 0x83405687c2905b 0xc7415c834e92ab 0x166a4adc451089e 0x164a2acc7b30ab2) (w 0x6a23d9c925015a 0x3448f495d82a6 0x894228491f8296 0x95c493495f8866))))) (q (q (q (q (w 0x86c392496184b6 0x96c4784963843e 0x258e4b1820291e3 0x90a3cec79d0d91) (w 0x96c0ca889506aa 0x25e04b836292cb 0x259e34c845d0d35 0x9022e9c5d3047d)) (q (w 0x1da4b4c48306aa 0x21da1a6c425069a 0x96c40948778d92 0x12ae12d84aa9027) (w 0x16344b5c20f0af9 0x1541ec818c92db 0x120c1cb84ab06c6 0x97407484810482))) (q (q (w 0x21b21cbc5f106f6 0xf821ecc05507b2 0x4c4100486d8592 0x25c6003800d12df) (w 0xb740e084ab0869 0x52255c6050482 0x1174362497388ba 0x207c3f1882292eb)) (q (w 0x17ce19285f28fc7 0x25de16e891f048d 0x25e61b6836909f9 0x1fe24b1c8f512c5) (w 0xe6421f497b8dd6 0xfbc479439b8736 0x8fc478891e92fb 0x9e413983b491e3)))) (q (q (q (w 0x2606214861e92ff 0x11b623684670ded 0x1d263a4817f07bd 0x260e00688f51231) (w 0x25de12b825b12ed 0x6724c2c1e505b9 0x117c34d419d8492 0x1c7e049871e930f)) (q (w 0x11543b5816d0399 0x25c616e89709313 0x4ca4b7c13512dd 0x262e11f87710ae2) (w 0x1142487c38f121d 0x5a41db498d886e 0x11742f5498f82de 0x10d40f2847e9323))) (q (q (w 0x9c40b18136886b 0x265621484509327 0x1d540404997844a 0xcec22240818ef6) (w 0x95444e4999841e 0x1ee4321499b84b2 0x26761e3844e8f73 0x267e130825f109d)) (q (w 0x69620981a50829 0xd8a4d0c19907bd 0x1f2441149a385f2 0x213c230891a8f93) (w 0x19a423086da934b 0x117435446db9246 0x118434c49238d56 0x118436e49a78cb6))))))) (q (q (q (q (q (q (w 0x11842ec49a98cd6 0x4542ba49ab8bd2 0x18144788968935b 0x7840f5841491e3) (w 0x199e22d8666935f 0x26c623084590cd9 0x193a3bfc77f0bdd 0x17ba4d9c63d08c2)) (q (w 0x25c24dac5e908b2 0x15da4b8c14b0022 0x117c2f549ad935a 0x26e608a8806936f) (w 0x26ee427845b0c3d 0x26f622f845b0dc5 0x26f433684570cd1 0x15c405d8130937b))) (q (q (w 0x4ea2b8c2030402 0x22ba164c2750592 0x164a4dfc145085a 0x26724e0c11b0246) (w 0x24840e6499d8442 0x16420e6c15b078e 0x16d24e1c119022a 0x47e4e18593023e)) (q (w 0x21824c8c9910bd1 0x1fc24e1c56d032a 0x17324e2c5a31076 0xcf4357436f86de) (w 0xdbc37249c78b66 0x199e4d8866686df 0xd3a4e4c2dd0eed 0x24843b585fd0796)))) (q (q (q (w 0x272e14d862c8bfb 0x23224e6c0270fb5 0x199c36f48c99136 0x118436946679362) (w 0x115c30f49b18cca 0x6260c483e4939f 0x340a5800711ed 0x2746212852c91ef)) (q (w 0x1aba0dbc0bb036d 0xb7c35449d388ae 0x167419e865c85bf 0x1ece0f787b293ab) (w 0x26224cfc25d133d 0x8840e649898442 0x214e3d08852839b 0x104a0ecc39b03b1))) (q (q (w 0x5044c449d7871e 0x7360a081cc9313 0x247a2a6c1210a99 0x244c2f34195832a) (w 0x199414d865a9227 0x276e22f857e93b3 0x117c2ce49dd8b16 0x16724f0c5af13bf)) (q (w 0x201a4f1c5ad08c2 0x9dc20949e58156 0x1d603a865c93cf 0x239a256c4ad0ce5) (w 0x4c445249e98332 0x52c003800d0022 0x1aa41a085ac93d7 0x27be0a9877293db))))) (q (q (q (q (w 0x233a4f8c1bf0269 0xcec32f49f382be 0xa0444b465d8cba 0x1e5415e4281830a) (w 0x26b42c249f582be 0x1af419d86ae935b 0x27e60bd81a693ef 0x196a279c14109e5)) (q (w 0x23540d14987930e 0x23bc19d892691ab 0x27142ef49fb8982 0x26de4db85d8938b) (w 0x27f6427845f10ed 0x1b544ffc45f0cc9 0x197c22f86b89403 0x281622f866a9407))) (q (q (w 0x85432e4a078dc2 0x8565018a070676 0x19aa504c2f31001 0x11844f64a0b8cba) (w 0x1ada03ac0751352 0x283e32f8a0d88c2 0x239a3e9c0670fa5 0x8642cb4a118266)) (q (w 0x90c12d89829427 0x60c0768246942b 0x231e10f88c6942f 0x5f650a817d1305) (w 0x90c12081bf0265 0x25d64ba86c89307 0x32604d81250191 0xc4250ac49512f1)))) (q (q (q (w 0xbcc4d348439086 0x6fc1234a198712 0x54c48f4a1b830a 0x203c04883a30692) (w 0x11742d743498fe6 0x117c32d4a1d8b5a 0x48408d85b4943f 0x288e08d85de9443)) (q (w 0x260a512c11b0bcd 0x46c2714a2784ba 0xf9413a81349453 0x286e50d8185048e) (w 0x189a299c5331305 0x250c357462783ca 0x1b5422e86d29287 0x227c22d89d89307))) (q (q (w 0x5423085fa9457 0x24c04a8418945b 0x25622d869e8127 0x1792517c3170521) (w 0x1ecc0d845e58236 0x4dc09e8a108363 0x9dc00987868f67 0x288c3484a1184f2)) (q (w 0x28c608d86b69447 0x17a2519c1170b4d 0x45c2c84a359462 0x28e6108849e946f) (w 0x178a51bc113146d 0x28ee51085c30226 0x177a51ec04d0279 0x68c00e4a3f85e6)))))) (q (q (q (q (q (w 0x164c08e85b49483 0x8dc20a45b5946e 0x6ec0bc82dc9487 0x128607284a0948b) (w 0x29161218a450481 0x252a307c1610c1d 0x4cc11f494b82ae 0x394250872301c2)) (q (w 0x12860c1813281c3 0x291e1348249112d 0x210a30bc20f0c2d 0xefc30b4a498dea) (w 0x46c2f64a4b89d2 0x28cc2f14a4d8d76 0x23cc4e44a339382 0x20bc028871a9393))) (q (q (w 0x293e1de83c280a3 0x4340fa805f05dd 0x80a177c49d09ba 0x294639288f51152) (w 0x29440a988ab0409 0x294e013879294a3 0x175a4f3c27913cd 0xcaa0d8c9250362)) (q (w 0xc401745538aa6 0xc63a88330805f 0x1a3c321886f0bbd 0x59e0148166924b) (w 0xe2252ac05f1265 0xaf400e4a578e72 0xe5252cc2690412 0x183c0d188a502f6)))) (q (q (q (w 0x9a4375810a94b7 0x297e21988ae94bb 0x21ca530c0ed02f9 0x66c08147838f06) (w 0x2996034858a94c7 0x124a533c0d90215 0xbcc34d449381d2 0x2c05f4a698712)) (q (w 0x2143d54a6b8006 0x1f408447ab8616 0x120203ec0a5018a 0x86c43b40a583d2) (w 0x295e1798a5694db 0x1bd427287bf0fa1 0x29be10c84b70966 0x12cc37a84e51061))) (q (q (w 0x13944224831896e 0x145e1798516908b 0x5de0bb84d50365 0x1b820d9c1850cd1) (w 0xccc18c833b12be 0x1e2c36a44d58d72 0x434197805f0536 0x14c4292849d0eaa)) (q (w 0x29c617983888f17 0x16bc18c80ab0f16 0x1072539c1850d72 0x1c9c27f84390646) (w 0x11442a187a3100a 0xccc19d86e10446 0x251a191c6ab030a 0x1e8c3f484ff0726))))) (q (q (w 0x124c2e580e70a86 0x1e2c27780a3123a 0x29cc1918a710a62 0x61434d86ab0bd6) (w 0x1b24232889b137a 0x22ac2af887681cf 0xc8e0c282231152 0x13fc4a382bd0725)) (w 0x1a1419185430f46 0x647 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,163425615864559321056148537350),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,1053922586415644778),(14,174),(18,133606435250206),(23,109413756493959),(24,1292580927314640918),(28,16912957470),(29,1139547610359202005),(30,12483739734),(31,1139547611231649980),(35,12618009843415447429145),(36,111611974123661),(38,11745411211),(40,1094478076094898315),(41,8560117965864955469854),(45,36573806509514315025088537),(46,76473745632148872733720770),(50,846779544618852499),(57,544988887400284185),(58,1117021362931826777),(59,1139547611231781084),(62,708186330525489717430808944659),(64,68623707732133345900019043124610875426),(73,133605830647955),(74,16912072763),(75,990902980709662867),(79,4464575989931013570585),(82,1139531664621772981),(83,36574286124867380446691360),(87,117570471175457090184601610),(90,1121523315305423032),(96,247607957310049702933336121350),(100,55616380669045303061651592),(106,123615100178952994481725446),(111,34457485285851971472023562),(112,73449401725068867697614982),(114,846779546028187787),(115,73146764383214704683393056),(119,93696068076206599713513494),(124,9335174031210683621558),(126,3579064710502537543712),(143,85772108308513),(149,1523798),(151,1040455771153162409),(152,873790146729820294),(153,873792345753075846),(154,873796743799586950),(155,124804368777350),(156,213311967100962),(157,873791246241448070),(158,873793445264703622),(165,107214464712872),(167,9335147005214604058805),(168,161635054706694),(178,8523413684433464967302),(179,1035927981128999055),(181,139104596238397),(185,1089975025887764626),(187,307044495029234019142147137554),(190,76472970648196653763477643),(196,1058470170803527819),(197,837765199746654346),(198,1053937981860438154),(199,1053944578930204810),(200,1053944579064422538),(202,1067478468093370536),(206,1062944631224893501),(210,9003105606937009897652),(216,12215058455),(217,8929282573806599028794),(219,828762948898070675),(222,10201538649),(227,837769598330101906),(228,73753441132027985081565363),(229,1089971177462849682),(230,9335174024610325127337),(231,1094503917570801798),(236,62476231120297846563851675032787419202),(241,1044962122311205058),(265,1441184319908610073),(266,136355683713113),(267,8929066404872709161106),(276,136351858475181),(294,1121498024323154006),(306,9298001285247925452954),(312,15705358563),(318,10551929453568162258958),(320,1135036311331627183),(321,138555110088899),(326,9187577560622870315190),(327,3579060207452397232153),(330,3579060206902842753046),(331,1121529911972421813),(335,827042477460455760500823244872),(337,13423403142),(341,1094503914618151051),(342,8633995072433034772634),(344,16644243545),(345,51509653805869772305923205497452838918),(346,1026940026280878283),(347,139104530301141),(349,1062978718233223341),(350,1040438178900009135),(353,1486246156249423882),(356,1058457524204880006),(357,8634067133876504051850),(360,1616849446132883526),(363,3984965147614125834310),(364,9335174031210683580598),(366,1026919683100868776),(367,128653061865561),(369,15237276345301798739990),(371,26599578134329822517215302),(375,1072108970797892674968132771862),(376,1292624905967648790),(383,3813882065300745560857892824355396323750723615),(384,1522279351851835410),(387,6383294111765278867592),(388,1094503917638443208),(391,1121529913046376658),(392,931043344219167655751412285492),(396,1089954680358510679),(397,133605831123122),(400,455616342022563348727372857480),(401,626470808561301092554893369458),(420,4929185139109147290962479818301587),(422,1139547611231781042),(435,122408351372412926619615298),(439,9298275991627162722397),(440,307039356319737415769300418588),(441,12618099930801560543254),(442,1026942224498704541),(447,851282596369686674),(448,1094477525197996179),(454,100616656593031),(456,8375664078813198925959),(457,16242229475),(458,16242262243),(459,1139547057717362845),(461,206716307021912),(480,819754099772031030),(481,3984965147614729855008),(486,128108541313192),(487,136355079848104),(489,36574286156395326617550880),(492,15906463915),(497,1035887294903042078),(500,1121523865060974745),(501,500916249595990120877827675837286534676546),(504,1058458625931321514),(506,130307833036972),(507,138554371571884),(511,73449401720560870023807121),(514,1121523315305160857),(516,76473708765685620539818156),(527,1099011913835569335),(528,12322888965331752706122),(529,64325322956818),(538,9335169527061367193779),(539,9298262511619103187123),(541,1135043461982617780),(561,1819522426829881402),(566,4612231005115496464416),(567,1040455772226904199),(568,1020159311048953521966351319072),(569,13577943169910086369360),(579,139104060121269),(580,14351864145614343323654),(581,1860017436120989718),(582,14499591248083033849922),(583,34458075469069042502090770),(584,14942159955973048975366),(586,224856839192610),(587,3449143),(588,3481969),(589,3514655),(590,3547423),(591,571996609764109550677930729494),(592,7158178969948368552070),(594,3449113),(595,3514649),(596,3547417),(597,626472620216036571570293244058),(598,22951780374),(599,15704997974),(600,873799495061987494),(601,3383583),(605,9187573042176412975271),(606,1058448728514674830),(607,3187015),(608,98967590600790),(609,1139547609419415733),(610,788223404419539083),(611,9335151504963860447420),(614,9334926302440825659562),(615,6510264353),(616,14315123807345938333762),(617,1819518576525467666),(618,9335142471920310231127),(619,1589801458478759958),(620,29319845686869884500394006),(622,3547447),(623,103916131229862),(624,3416379),(625,80273610948638),(627,133605830877331),(631,3547457),(632,3219829),(633,8929061902373466005673),(634,1139544312226742453),(635,76171514204269013099806900),(636,14942313105852063088706),(637,1035908187906162790),(638,15052993570294320398402),(639,1089951383434608754),(640,123322756503161708915318854),(642,702641815480746012),(644,4464634531777024884761),(646,3481935),(647,3514703),(649,100957481266335730660638790),(651,3579064710502268796942),(652,10551929453568162258970),(654,3514711),(656,76473524203656097062863002),(657,1116972981198831736),(659,138555110015096),(661,116009685147786),(662,1121530463070388391),(663,136355885326525),(665,58639839069354977142194310),(666,16912310358),(667,102816082436235),(668,2941281),(669,3449191),(670,1616840650576674838),(672,129208119345182),(673,828762948495417479),(674,3579060201952221806617),(676,1396214294534086678),(677,128104850071694),(678,563003285641297949),(680,16241868886),(681,31435871780660690543067206),(682,873796744135131270),(683,16711983320),(684,136351656902713),(686,1058448728716075162),(687,9335169527061300076717),(688,1441218405239021600),(689,11437373169657520209951),(691,1441184320109936669),(692,8633918497494601515146),(693,282270278373146871828672757766),(694,1094503917571096746),(695,4464634531228745654297),(696,7158165463548002771082),(701,102266796220470),(715,684627416971264024),(716,102816485294234),(724,810742502202212376),(730,10470228001),(731,1950089428668399638),(732,1094478076094660755),(734,1139544861848600780),(739,1035930179346415643),(745,8633923006042299809964),(746,31133418919791602167971862),(754,15368724513),(760,139100771664029),(761,134702188167317),(763,819735405792378934),(765,837749804301860922),(766,76473745663672969271255192),(768,98967590600782),(770,16980418748),(772,80273610948704),(773,64080595611984007657504902),(775,127005338247303),(777,76473524199153047258488986),(779,127248408177052279909048358),(781,8597223194669492920498),(783,1135006073687965820),(784,1058449279075868826),(785,1094503917571219669),(787,139102986346675),(788,1544788004408262687),(790,26599578080260235488075790),(791,1544869370483376184),(792,11745288327),(793,3579064710502537232398),(794,9298253517067185127626),(796,4464634540573118103584),(797,73450582343711180993937542),(814,102262702284858),(819,16913350842),(829,75264635322574957228515506),(864,1035926881885814886),(877,16242262202),(883,1504255607157899334),(884,3383655),(885,2629919),(886,1445673074652561430),(887,136354877743200),(888,1103488573884522677),(889,102816283074587),(890,3449209),(891,4464634531777025081376),(892,1139544311555645621),(893,1094503917638443206),(894,1121529912375042229),(895,101167352111239),(896,36574286124865180886564896),(897,1585320401054597151),(898,1693419988130259032),(899,1292586425275514912),(900,3088719),(901,9298276039463032791218),(902,837771247731761298),(903,73450582312183234219262006),(904,11806758478171301412896),(905,15839617219),(906,1139540462862180509),(907,1121529913046163637),(908,1139539913106366621),(909,1094478076094898346),(910,129204092354590),(911,828762947153240211),(912,1179681),(913,8965991420966902775942),(914,68915671624575129729958038),(916,127005338452137),(917,14564253830),(918,8634098642579275219111),(919,55012581810496695578968118),(920,1139547611231568050),(921,1445673074652528654),(922,80273610948694),(923,3514721),(924,2892097),(925,846779546028318867),(926,86322065752122),(927,1134987379708313724),(928,127005875364010),(929,139103590367388),(930,3383607),(931,36574286156372784414244886),(932,1058470169796780186),(933,2810167),(934,16980418780),(935,3449175),(936,2810143),(937,1292581477405999126),(938,3383639),(939,63475173277808086433841299),(940,26296202859679909463449626),(941,10588822941716789379103),(942,1121523865061089449),(943,136351656362041),(944,1040432131183337622),(945,1139536064882999490),(946,136351656386614),(947,2892119),(948,136351656443961),(949,1139547611231617208),(950,133606032556210),(951,16309330098),(952,103366643826827),(953,129205167055014),(954,1062978718233223343),(955,1139547611231699122),(956,1094504467595583658),(957,3383631),(958,1855536378965327904),(959,138548935098401),(960,1139547611231748312),(961,1292586424671485966),(962,12323339328593695793231),(963,8966135548799832473746),(964,1044962120432017583),(965,3936410951281474699108347446648331000822882326),(966,138550747488286),(967,138548934582331),(968,1089973374874959933),(969,824254950485901447),(970,15503745190),(971,846779546028261515),(972,6899906540717149864070),(973,157783945576480),(974,15369650290),(975,127008760971407),(976,16711983288),(977,842274297670213779),(978,129206173802669),(979,102816753819802),(980,102816082665614),(981,16617236416925606785221221818539524102),(982,30225580694789332557447174),(983,1693488165703065656),(984,13872496542762679066649),(985,9298217465724473000070),(986,827010444911038950169209659471),(987,13872496542762075086873),(988,136351656296505),(989,12550774955),(990,1693419987257720888),(991,11807055738833969020960),(992,136352528539703),(993,2213861520664204410902),(994,139104060407989),(995,103915594293390),(996,111229846392185101002481743),(997,1139547611231781052),(998,136351858401432),(999,138546787393617),(1000,13872496542762007986201),(1001,129204361502859),(1002,1504280897133338698),(1003,3579060207452397428761),(1004,1139544860908806301),(1005,1094477526070509718),(1006,1094477526070542490),(1007,1441218407722090521),(1008,1135036313882042570),(1009,3984965147614998290464),(1010,12986944727638752886809),(1011,136905573990569),(1012,1040432681274695830),(1013,1292581477406097430),(1014,26599578134303431016529942),(1015,103366643826845),(1016,10551929440923711389721),(1017,1094498968359362743),(1018,16926990841650492131688462),(1019,119989577382464785461379138),(1020,1441220603993653277),(1021,7158124910807975280774),(1022,8670811983992216232071),(1023,1544788004408262688),(1024,29319698144468883111936022),(1025,138554371711148),(1026,134702725243050),(1027,10551803340134145040406),(1028,1103511113872875695),(1029,139103993348301),(1030,222108060123170),(1031,1099011914909311159),(1032,127008760782983),(1033,1139539910891774106),(1034,129207784546474),(1035,29319698112943136233275424),(1036,1544765462205054998),(1037,16926990841650492131721238),(1038,6457018031068129869910),(1039,1585320401323024416),(1040,29319698112917294823981078),(1041,1657384043480358991),(1042,873794546387083410),(1043,26599578080260235488083990),(1044,26599578080272879938953242),(1045,12987052816778052313120),(1046,138555110080632),(1047,1094478076094898330),(1048,86749762600709384699314208),(1049,14564303000),(1050,8523413676186859257991),(1051,9664471121),(1052,15772115115),(1053,102265051004955),(1054,1121523315976634537),(1055,12617969311018801094687),(1056,1094477526137757862),(1057,7626493056676983223133020365422626),(1058,124528694463666546408882208),(1059,76473745663678469782438082),(1060,8596669183739833221190),(1061,103674724075314193145200672),(1062,1359887),(1063,837768498281513018),(1064,1121529913046130869),(1065,76171514204267911373553831),(1066,1121529911972389045),(1067,85770296361021),(1068,14564253847),(1069,56220806482677194270441499),(1070,10552235715936553009183),(1071,623996742166823858302160109778),(1072,1094504467595583690),(1073,1139544311555596466),(1074,1139544311555612853),(1075,319503),(1076,8296332496021207130562548075782162),(1077,103375628089503363965288518),(1078,129758144053387),(1079,26296202859679909463449614),(1080,130307833036969),(1081,1504255607157899278),(1082,55497418957532510145617503549334413330),(1083,1089970077414260850),(1084,1044962122311344322),(1085,8966176069101918019757),(1086,9187505488733100589209),(1087,1139539913106604205),(1088,1441220604195176480),(1089,1139547610493149365),(1090,1139539913106481325),(1091,1139544860908806325),(1092,1139547609687875765),(1093,9298276039463032750258),(1094,8929070911221921120426),(1095,626471715514145402739569885354),(1096,1392655),(1097,1026919682832433320),(1098,139104597278893),(1099,873801694353678506),(1100,873801694353678509),(1101,16242262141),(1102,98967590600734),(1103,1135033558256771143),(1104,824256600088977543),(1105,102816283992218),(1106,127008760971398),(1107,1094503917638443174),(1108,102816753819818),(1109,101716571013289),(1110,76473487157030168680571050),(1111,1139544861848338604),(1112,130307833036971),(1113,1139539913509134509),(1114,1139539913509036205),(1115,842269349196808334),(1116,819711762869313590),(1117,1139513522210095274),(1118,1058470170803527855),(1119,1058448729185837225),(1120,96218610016391),(1121,6641616091037960298526),(1122,6899893027717365506078),(1123,65288746528713412862705809),(1124,16913416426),(1125,1747451634826797090),(1126,95119232442398),(1127,1117019716348870822),(1128,6442901527),(1129,1067480117562171565),(1130,1053944579131539622),(1131,129205166882877),(1132,1139544860908757149),(1133,1094503917571219657),(1134,1044962119425318983),(1135,1135043460975263849),(1136,1121523315976298665),(1137,1121523863249158325),(1138,136354877743134),(1139,1135036313881641130),(1140,127005338443918),(1141,1117025763930816617),(1142,4624869764775942602002249773301894),(1143,1116991675178483832),(1144,9334899280843397021864),(1145,124806650757288),(1146,8412557571359201657000),(1147,1026919682631073959),(1148,1693419988130259000),(1149,1058452577677959343),(1150,1094477526137757831),(1151,68915671629080378624761991),(1152,102816082665638),(1153,842270998598623371),(1154,842270998262898835),(1155,842274297670353043),(1156,8670987630975357599883),(1157,1040432681274720431),(1158,69823878640316744065187990),(1159,8966176092741149466758),(1160,873801143792517275),(1161,126449676247070),(1162,8375664084311025746090),(1163,1121521114201645228),(1164,1139513522210095258),(1165,1053941280395296874),(1166,824254950418882710),(1167,1026919682631098536),(1168,1139547611231748280),(1169,16242262102),(1170,6714966154390892969998),(1171,98967590600800),(1172,1602473784304346536324238242103311),(1173,102264782405655),(1174,2744631),(1175,11437373169657520111647),(1176,1121515067961442473),(1177,12322888959833724805134),(1178,96218609991815),(1179,1139539910891790493),(1180,129205167079578),(1181,6863017558368784269427),(1182,10552181672741024563231),(1183,9150625516330419536014),(1184,1116971878935371863),(1185,16913416278),(1186,15704498272),(1187,129207784300683),(1188,134156727500947),(1189,1121523314097250473),(1190,9187573052624927580329),(1191,16912375838),(1192,138550679789622),(1193,11745411087),(1194,3210003715043029680153),(1195,11745443879),(1196,309515236545922659105995391010),(1197,1121530462466408600),(1198,100617059377294),(1199,1139547609419391129),(1200,1139514622124294240),(1201,68915671624570731414888598),(1202,1139544862049657005),(1203,16242262094),(1204,1139540460714811570),(1205,100065222795321),(1206,136351656837177),(1207,7158165463545855164550),(1208,8412544060560386654376),(1209,1053922586415644787),(1210,16242262245),(1211,9335079425928473149594),(1212,123314123386407213708361757),(1213,1292601816290426909),(1214,9335119983616571375784),(1215,15571148995),(1216,76171514217785856275841148),(1217,133056612319334),(1218,1103507265045233832),(1219,16241868878),(1220,9335174016363987919017),(1221,58639839069355527435075730),(1222,623997043402050974995499638963),(1223,127008761127081),(1224,16242262046),(1225,8634098644228005576842),(1226,1121529912375050421),(1227,1121529912375025817),(1228,13872496536165609562167),(1229,851283145185796126),(1230,1121530463137489065),(1231,1139514620849135674),(1232,1058470169930997930),(1233,120959836307539),(1234,1053944579467083944),(1235,15704997966),(1236,136355146842232),(1237,15704997918),(1238,10470162465),(1239,133605830926517),(1240,128658297012326),(1241,128655344189494),(1242,16913350686),(1243,16241868830),(1244,10551974491763392094230),(1245,1135009372759752872),(1246,16913416378),(1247,1139544312092524725),(1248,10201341985),(1249,1094503917571096749),(1250,86445058993886516537311264),(1251,1134990677303369817),(1252,76473745663674068514472104),(1253,255042247670909129261354000398),(1254,8965959893569615552647),(1255,1135006073687965811),(1256,9335174031210347692199),(1257,16912375894),(1258,837753100084912186),(1259,1099011915513651410),(1260,1035930174715650106),(1261,12483428467),(1262,16241868944),(1263,102264782872600),(1264,133053390454808),(1265,128655343943704),(1266,86441406101644783734988825),(1267,16376553667),(1268,9298226495469085237418),(1269,8523422707025748263080),(1270,1053925883809448025),(1271,1058448729051619497),(1272,7158178974346951868550),(1273,9150625516330956480680),(1274,127005942538415),(1275,138546787590233),(1276,129204361732238),(1277,1116991675178483801),(1278,1089973376486047912),(1279,126456320385126),(1280,133056343523430),(1281,16241868896),(1282,136351925076083),(1283,136355683713144),(1284,29319698144468333356122134),(1285,136351924822074),(1286,15704260667),(1287,15704997984),(1288,133603750527158),(1289,5608467799828595679289),(1290,247617327739620402907832401949),(1291,102816284008587),(1292,12987561772465420697632),(1293,581900129672843494267743715462),(1294,133056611680280),(1295,12483190862),(1296,10469777441),(1297,639009),(1298,126450683093025),(1299,626456299680560257235109888134),(1300,657601420891791393),(1301,1135033562417520711),(1302,1053944577185104006),(1303,8412692694742863511746),(1304,128649974259743),(1305,1245217),(1306,15704342561),(1307,85772107784223),(1308,571996609764109550677863374870),(1309,1277985),(1310,7158124925652992934022),(1311,6510223390),(1312,1392806),(1313,9003105606937211265195),(1314,73450656103665879947215002),(1315,96721223748140282277199904),(1316,8539201488841308392210646673293346),(1317,11843904136558349312038),(1318,16643981345),(1319,8596669180440627240992),(1320,68915671624572380950904982),(1321,824254950485975175),(1322,12323069112615382417487),(1323,1445708812606103584),(1324,11806956645352944926752),(1325,8929264559408224190609),(1326,2213861508018545573902),(1327,9335174026259726770348),(1328,9335079424828693086347),(1329,71636972226331059042861204),(1330,1089967326688764018),(1331,10551803340134145040398),(1332,12987597761680021061664),(1333,10201784459),(1334,73146838206245638688153714),(1335,86749762600709384632008729),(1336,1585320401054588960)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2082321,get4 s2082321 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2082321 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f941b6836909f1 0xc64055878b052a 0x17ac2e583230b5e 0x1b1c2f884630d56) (w 0x8b407386e30d06 0x22ea073c18507a2 0xc8e364887711ea 0x221420ec3551025)) (q (w 0x6144f783228873 0x22ac25844398872 0x1334342832302a6 0x29940d443238d0a) (w 0x23d40df81530266 0x5e40c186850d92 0x47c18c862c88c7 0x2ec14d8a270b5e))) (q (q (w 0x1e7c27f86d501d6 0x6a4103805f004e 0x17ac355869b0d0a 0x3ac48c411f8d72) (w 0x54c0ae887709fe 0x60c0bc8463023e 0x47e21c8323072a 0x17ac35c811b01cd)) (q (w 0x39e08f88c90d36 0x10cc1e182bd11d5 0x120c24083e703d2 0x1ae4342825f09aa) (w 0x2ac537810c823f 0x88402f85af0dc2 0x54c27981a9043e 0xdec38c811f10ee)))) (q (q (q (w 0x46c355869b0db6 0x39c4de85eb0d72 0x82402f8a5c823f 0xc8e0a984f30352) (w 0x1b84240836500e5 0x8740f481e70b5e 0x15142d744398436 0x13fc36a81b70536)) (q (w 0x1f4c21c86ff057a 0x1e4419188770b16 0x1aac34d86db0d0a 0x3644de86b90236) (w 0x17ac334811f0b96 0x57c1c9411f81ce 0x5ec1f781a307be 0x39c4de86db023e))) (q (q (w 0xcb208fc63701cf 0x19c3d443238eaa 0x118e17c841e8873 0x240a249c1bf1209) (w 0x4c2266c04d03f2 0x814101815d037e 0x1c9e3b3832e8dc7 0xcb4231c41b08c5)) (q (w 0x1e4611082028f17 0x80a45dc15f0775 0x58c41a49038436 0x24160f38480906b) (w 0x1142513c43308a2 0x23b252ec433090e 0x247a476c00d000e 0x11440f387e70326))))) (q (q (q (q (w 0x89c112891e94cb 0x2d605a839294e7 0x7253ac2b9089d 0x25fc0f14a77897a) (w 0x29e60d6892483c7 0x10cc53dc8a908a1 0x8840a984b094fb 0x11ce239844094ff)) (q (w 0xcb2540c1530039 0xeda541c3410156 0xede467879f0a96 0x1bcc542c1170fe1) (w 0x45c277849d04d2 0x7ac0f084168de7 0x26860bd89a0950f 0x2a26102885908a9))) (q (q (w 0xe22267c4cf0d41 0x1bd4292844507f2 0x238a545c4b70966 0xac15148e383ce) (w 0x291c02f8732951b 0x14d2399c1790f52 0x1aa42148145115e 0x2a3e01e8717071e)) (q (w 0x1aa454782570a69 0x2a3e01e8717071e 0x1aa4260825b0a69 0xabc54681a88a6b) (w 0x11643578781055f 0x14d41e381571296 0x268447345358d52 0x14d41c780f9030a)))) (q (q (q (w 0x14d63158a8f007a 0x11643578425115d 0x4fc00e894d0d52 0x5e44124a8d8a6a) (w 0x13043158a450e76 0x19d45478535151a 0x1aa229ac03d0d4a 0x160a546c6af08b2)) (q (w 0x90407587350c1e 0x60c0ab83b7081a 0x5e445789bf0982 0x19d444b4a8f803a) (w 0x2a4e259810a9523 0x2a3e5478a910c55 0xbac057886703e9 0xee414f82930582))) (q (q (w 0x11cc26883bd097e 0x20ac1b2836d06d2 0x55c35082f3103e 0x1bd424c8737003a) (w 0x13ac27687450ef6 0x13042e084e509d2 0x95c12d825d04d2 0x1a8c3478a8f0492)) (q (w 0x191426786730c06 0x1aa435683a5007a 0x178429a875f151a 0x9041af8418815f) (w 0xa0214fc1bb135e 0x1302160c1991166 0x6143bc82c10e52 0x2bc1c7829f0c56)))))) (q (q (q (q (q (w 0x255c30b40af807a 0x1d7c1df8a4709d2 0x61447382d90d5a 0xf432284cf0cea) (w 0x2a341b4c0af0d4e 0x16e440e436d827e 0x127408580d30b06 0x106c0c184410aca)) (q (w 0x133c33a88af112e 0x290c0d1447380be 0x185c220814d0836 0x92413484e90dea) (w 0x1ab43af83bf08e6 0xda41b68645099e 0x2bc353803d027e 0x22ac4e881a288e7))) (q (q (w 0x10943bb88af046e 0x18ec3fd44bf827e 0x11cc0d389350306 0xdb425f86750bc2) (w 0xf4057813f06d2 0x69c0b381a286d3 0x13041b6c17902cf 0x2bc01e829f06d2)) (q (w 0x11ce488855c86d3 0x134633a84bf830a 0x1a8440f846b1045 0x1ba439b85470d1e) (w 0xeae26783ab0a7e 0x1ab4296840d09a1 0xe2c35383ab077e 0x9c40c281a3029a)))) (q (q (q (w 0x1ab45258a468757 0xeac35789d10ebe 0x1a9c32284cf0cea 0x59c0d18169029a) (w 0xf41b48271030a 0x21f43b540af815e 0x9a40ea848e86d3 0x108c220856509de)) (q (w 0x108e0c28a468757 0x11ae31580af0d55 0x123e1f682c50ee9 0x1761ef80b500b9) (w 0x2d62288a7d111d 0x172268c185034d 0x614247887d016a 0x18ac35286751246))) (q (q (w 0x16943af820907fa 0x250c01e8645041a 0x248a05ac46b07fa 0x133c33a84e50846) (w 0x18ac23583fd016a 0x6b423944cf807a 0x1d1449181f1030a 0x18ac3228675099e)) (q (w 0x2d423583fd007a 0x7c60a28a5e816b 0x18ac1e880af1245 0x11ac3b986a888d7) (w 0xf431580b5029a 0xce01a8032807b 0x13f205ac61306c5 0x21aa19ac3350672))))) (q (q (q (q (w 0x1454195830d0802 0x11ce22f863c88d7 0xcac13d82fd10e9 0x11843bd87550102) (w 0xbf614d83890a4a 0x31400c81db0f59 0x76e08680c700fa 0x1552267c1130acd)) (q (w 0x131605e81ff098a 0x9a20edc1db04d1 0x9c43f944fd8dda 0x614420815f0a56) (w 0x13dc22a452d8306 0x14d608985cc89ef 0x27f22b3c0d90b95 0x23403245838796))) (q (q (w 0x180e3ff832c80cb 0x184e24088051119 0x32a30bc05f09a1 0x15ba037c0cd00de) (w 0x11a065c403080e 0xe84242456f8eaa 0xc413e462b8746 0x242446440318172)) (q (w 0x18ee0e081ff0726 0xf8421b828b07ed 0xf1c1ca885908a6 0x4fc31d88e11296) (w 0x13c0c181fb0382 0xa2e00782bc809f 0xf3414382b91319 0x7ec0da81c109ee)))) (q (q (q (w 0x13e0fd804f0516 0x4dc03688bd12e5 0x4d413a81c109fe 0x12f44b9406d837e) (w 0x13fc03681ff0f32 0x7ec37f81c1037e 0x115c2d7406d803a 0xc05f428b8b66)) (q (w 0x14ca15ec1bf00da 0xaf40078003098a 0xaf600e806d0306 0x60c0ff804f0341) (w 0x29fc0be404f80da 0x1e8400782bd0472 0x74027806d03f6 0x1b62f286b2809f))) (q (q (w 0x214a0fdc8370b09 0x7fe02684cd02be 0x29443d081f90099 0x6d40e0818303fe) (w 0xf7a0ffc01d009e 0xd442094239830a 0xfde0dc8902857b 0x1b6221bc37b0e31)) (q (w 0x72229c66508b6 0x1e9c48f44c582be 0x20440d444cd82d2 0xcba27bc15f114a) (w 0x18ee19e85e5815a 0x72322c04f0409 0xa44e646a382ba 0x124c0c980648d4b))))))) (q (q (q (q (q (q (w 0x1bfe479876c8ddb 0x7043ee8193099a 0x1fca266c1e702d2 0x1d7e099813704ee) (w 0x20ba032c71b00ca 0x7041018207099a 0x13360c1801c840f 0x14623b6c23b1221)) (q (w 0x51445647759062 0x83c19d87748f33 0x1c1619d87048eeb 0xfd6458879907e9) (w 0x21424488cb125d 0x9f441f806110ce 0xa7424e84dd0eaa 0x200441085310a4a))) (q (q (w 0x1b1c34186150712 0x15aa3ccc0b90236 0x219c49781f70416 0x137413e806100c6) (w 0xfea3d0c0b9093a 0x12541de833505aa 0xccc104820b08aa 0x260c52a854a85ab)) (q (w 0x21dc11388e108aa 0x153c1c382d50e66 0x1b6c1ca85110a62 0x1a1436386830c2a) (w 0x135419980b90236 0xcec37083191192 0x7407386510f32 0x248c4b3899105e6)))) (q (q (q (w 0x1e8428c42d58d72 0x1b6c11682d5093a 0x46c49189670d06 0x39c32889910d72) (w 0x10c426342d5803a 0xcec1c24319850e 0x135619d838887f7 0x814371815314c1)) (q (w 0xccc20282de8a9f 0x149449983891306 0x9f425c84b30a1a 0x1b8e16a845d0d6e) (w 0x260c1fa82cd05fd 0xb7c1b284050906 0x14941c4881f0666 0x12e4259874f0a1a))) (q (q (w 0x1adc33f8611096e 0x1b6c44681791236 0x23240f882d508ba 0x82c12887c285ff) (w 0x1ec49484890272 0x34c12081ad0396 0x18403182ff0a32 0x22340bc891b0dc6)) (q (w 0x184436186db045a 0x2e446481f10cfe 0x7416a845d0c9e 0x1a0444c891a8273) (w 0xbfe36d82d508ba 0x54c463804f0401 0x88c36d81f105fe 0x150c299404f9192))))) (q (q (q (q (w 0xccc02780a101d2 0x1e8c4c1829b1002 0x7c418c822313ea 0x23244ba86810d6e) (w 0x13e36d82d508ba 0x34c4c1860f0a65 0xb7c14788210536 0x1a0435b804f143a)) (q (w 0x4e42c4801d0db6 0x153a027c2d508ba 0x28c05585ad0446 0x232409c801d009e) (w 0x117434086db12ea 0x1914100404f85aa 0x246c1108a810273 0x95c16a845d04b6))) (q (q (w 0xdca0f8c6db1192 0x272c4c142ff8eaa 0x87c4c7884d143a 0x1adc51d833b0962) (w 0x54c4b389231322 0xe540f886dd003a 0x96c48d825d0d02 0x232412b82d508ba)) (q (w 0xb7c19641f18db6 0x248c4aa80ad080e 0x9a427287550186 0x4740f8864f041a) (w 0xb5422e825d0b92 0x30e36d88c90492 0xf208ec1210d6d 0x100c4c887c30172)))) (q (q (q (w 0x1b74107811d0dee 0x232412e85c90492 0x11740f8864f0db6 0x2e42ea431985aa) (w 0x259c47089911306 0x96c48d83951246 0xc640f8864f04ae 0x117412e85c90242)) (q (w 0x7436d88c905aa 0xc6616a845d0d6e 0x1b0c24a82f50669 0xe1a19ac67f0c22) (w 0x9a41058335142a 0x9f425984e50a4a 0x184436189230672 0x9742e482490cfe))) (q (q (w 0x7c432788c90db6 0xb5422e86b70632 0x246c2a583e8866b 0x16b4464825704b6) (w 0x1b6c18c83330186 0xb5422e833500be 0xbcc1f5881e8187 0x13ac27684990e6e)) (q (w 0x83c1a2834304d2 0x226c4c180c30dba 0x193c124867f0d86 0x11744b3831903e2) (w 0x96c48d88e905aa 0x232412b82d508ba 0x1adc19a805f0db6 0x30e4c882d508ba)))))) (q (q (q (q (q (w 0x7208ec11d0b91 0x232412e811d0186 0x30e16a845d0db6 0x4760ac82210271) (w 0x25a0acc2f3009d 0x25e31381cb047a 0x13c410833b0db9 0x34c07485c9022a)) (q (w 0xb6c30980970482 0x23241fa82f306ee 0x1adc4b380c30db6 0xb5422e864f0172) (w 0x10d204bc9231322 0x28c404b896902b2 0x259c06186db1192 0x117435b89911246))) (q (q (w 0x226400e409785aa 0xbcc027840902b3 0x259c06186811192 0x1b6c51886b71246) (w 0x13e4c882d508ba 0x3ac1aa80a51315 0x25c02781b50482 0xb5422e86810186)) (q (w 0x107a027c8c90db6 0x13c41781e906be 0x25c2968202812f 0x514027871b0ba6) (w 0x203c2628270812f 0x13c04b81eb09be 0x1aa44f6832c812f 0x543528792814b)))) (q (q (q (w 0x13c11d80ed01d6 0xbe405240c3803a 0x139420d8755083e 0x45c4f682690dee) (w 0x87c2f486dd0b5a 0x14b448d82090442 0x81c3ee80a302f2 0x13c124801d0186)) (q (w 0x1a940d440a5812e 0x246c0a987db00ca 0x1c6c028809702f2 0x25e00e804f014a) (w 0x632028c05100c9 0x4dc0af84930dda 0x13c29587f304e2 0x210410184cd00cb))) (q (q (w 0x1f72052c04f11fa 0x80c03280a501da 0x19602788fd1082 0x138c282811309f9) (w 0x924116873d01da 0x82427e40a581a6 0x1bd43c584428187 0x139427483410eaa)) (q (w 0x178411082690bda 0x16d40618593113a 0x30e124820904b6 0x16cc088879b0fe1) (w 0x30c4da85cf0d5e 0x82404b8459009e 0x2f4074824900ca 0x22a424980d3014a))))) (q (q (q (q (w 0x824027871b0fba 0x187a052c0a300ca 0x1a94001818d126a 0x632061c04f0f76) (w 0x30c0a281b58352 0x1940fe809708b2 0x13c3528003014a 0x218c1c8818c8187)) (q (w 0x13c3528003028a 0x1940fe81b48397 0x29402786a50006 0x2f605e80650f9a) (w 0x1f2c0cac3a10329 0x30c0e580bd023a 0x2f6052804f0476 0x1a9405e81a90ad1))) (q (q (w 0x1940fe804f0006 0xa8c14282ca817b 0x23cc290816f0f12 0x1d7c1a4809104e2) (w 0x8ec03281e70306 0x13c05e80510326 0x247a048c01d014a 0xc8c27240c38dfe)) (q (w 0x6d618280be82df 0x14bc2b4805506c5 0x17c0da841f0352 0x9a427284b3021a) (w 0x2442d989b5022e 0x64c0618221043e 0x14412481e70476 0x28c0fe80a5017a)))) (q (q (q (w 0x82404b8459009e 0x1a8c098405580ca 0x3ac4c987f304ee 0x1543ed820701da) (w 0x13141004055809e 0xcec5068a0a80cb 0x2048c43d0256 0x6407985f90cae)) (q (w 0x31c06282310082 0x12a4134810d00fa 0xcb428f84ef093a 0x25e05581170fda) (w 0x6407985f90001 0x31c06282310082 0x12a4084810d00fa 0x110c37b8565093a))) (q (q (w 0x105c20d84251352 0x2ac04b82f904de 0x26ac08b8667009e 0x278c095801980aa) (w 0x1d8a052c20900aa 0x9c444a80bd878a 0x245c3c0855704f2 0xccc03a8777084a)) (q (w 0x154333804f014a 0x1ddc30d8270814b 0x199c02780c39242 0x62052c0a500aa) (w 0x278c25780750432 0x6602a80a51352 0x199c02782230185 0x197a03ac01900aa)))))))) (q (q (q (q (q (q (q (w 0x296518811b08c2 0x30e2bf84610b11 0x28f208bc06504e1 0x57c3b088a10176) (w 0x87c10d89a5003a 0x6413c8271022e 0x1494538401980aa 0x2445078755022f)) (q (w 0x1544d380751352 0xa6c3b089b08397 0x72c196832b0146 0x26a400e8091134e) (w 0x12bc20c82f900ea 0x6602a804f0032 0x12bc50780910c05 0x26ac052801880eb))) (q (q (w 0x2944d5401980aa 0x16ec23085c880ab 0x28ec12e87ee814b 0x46c35e41cb80aa) (w 0x7f60e589b503e3 0x11640e58a311369 0x116439f41cb83fa 0x11640f841fd802a)) (q (w 0x109420941f19462 0x44608889e48403 0x8e20dbc21b036d 0x25fc43c423b8582) (w 0xb2e0a588ec8583 0x1dd216ac26f0f55 0x155c53242db8236 0x6428c803c8633)))) (q (q (q (w 0x183c2c443238396 0xa6c34c4335803a 0x1b4c20c82f90662 0xf405c833504e2) (w 0x193c19184b70e9e 0x7f40698019009e 0xcd633380ed01d6 0x106417c889f0661)) (q (w 0x12dc3a7804f04e2 0x195405c80d30646 0xc8e00c833508b2 0xc8c00e860f0b1d) (w 0x199c07680eb03fa 0x6401e833508b2 0xcd64a8864e8647 0x1b9412489f70ded))) (q (q (w 0x105c10782410836 0xcd433381cb009e 0x99219cc6e50032 0x42b580f103a2) (w 0x9f404180410042 0x1f0c27284b30a32 0x83c120824904d2 0x187434580b9045a)) (q (w 0x1c42132c0b90662 0x99428f84ef041e 0xc8c372833905f2 0xcd402783fd0cce) (w 0x7da132c1cb0032 0xff4105856b10ce 0x1a2c05c822d009e 0x72c28c827d0082))))) (q (q (q (q (w 0x11643338019066a 0xf1c44f433989ba 0x9040c9861f08aa 0xcc41998995048e) (w 0x82419c851f107e 0xbe422c82650172 0x6419a8323009e 0x9240e582690cce)) (q (w 0xce633383230482 0xd0e000804104f9 0x199c2b4860f03f9 0x7f401581a8868b) (w 0x60c470872d1296 0x127419c43498cce 0x260418c433989de 0xa4c44f83331296))) (q (q (w 0x64c05c8331107e 0x9c41a488f28633 0x199c0278419052e 0xce428f83188693) (w 0x5c2b4834905f2 0x1b7c0278003000a 0x91c120819304ca 0x199c00c83350646)) (q (w 0xc1426681fc8633 0x145a19cc667009e 0x1cac20289c7109a 0x740ab894b0526) (w 0x106414b827111e6 0x1af434f83190672 0x72c12082470326 0x13c13283230cce)))) (q (q (q (w 0x15ac259851884cb 0x83c3fc87c309ca 0x1c5c12a86dd0b92 0x8b402783fd03a2) (w 0x92422c867f0172 0x105c182834483a3 0x91c0c1824103d6 0x162400e86670646)) (q (w 0x7ae027826508b2 0xa5440f820b12b1 0x139429286b704d2 0x17c08686990966) (w 0x7ac48f81570352 0x184436280b90396 0x64c124867f0d86 0xcd419182470482))) (q (q (w 0x116400e86670032 0x23040fe41eb84ca 0x60c0278419060a 0x25ea18cc667048e) (w 0x35c36e8519041e 0x9540e887170b92 0x7f400b83191236 0x7ac1388419060a)) (q (w 0x11640e5804f0b12 0x60c120819304ca 0x6419a8323048e 0x6401e801d0cce) (w 0x35e0b78268802f 0x26d20b7c9450d79 0x1fc0bb4017802e 0x3140f981d7062a)))))) (q (q (q (q (q (w 0xd0405682110f6e 0x156c28f84dd0952 0x13e426941778eaa 0x203432b84f883a3) (w 0x75416983130552 0x110c2228129045e 0x7d40f983850736 0x1d5426e85250ab6)) (q (w 0xcec03a832d0a3e 0x1b0c230866080eb 0x13bc03a826883af 0xcec107832d0a3e) (w 0x19fc230865680eb 0x996425832c83d7 0x29a03fc07f03a1 0xd0404b41d18676))) (q (q (w 0xbe403a8a0e812f 0x26cc4d580b90396 0x7543d640758032 0x21402080210252) (w 0x7d40f9883f065e 0x13743aa851904fa 0x110c2b2855b093a 0x105c20d80910dee)) (q (w 0x72c027820f00ea 0x26ac05c81eb03ae 0x283a03ac0191366 0xcb43aa85251432) (w 0x6644d240858172 0xf14263884703ce 0xccc3b587810fce 0x105c13882f9010a)))) (q (q (q (w 0x1ddc2128a110ede 0x26cc4d580751352 0x5c0e58019009e 0x96c12b88f280eb) (w 0x4a64588244810b 0x12043e5835905c2 0x10943f3808503af 0x1d400b804f0eee)) (q (w 0xddc1ac812883d7 0x4a600b848108fe 0x60c0d480690265 0x742c681570e52) (w 0x214138830504ee 0x5c02784150252 0x4a619981eb00ea 0xc614d89530061))) (q (q (w 0x55401883b70dad 0xd741af80b512ee 0x148c36682f906a2 0x102c34e8305142e) (w 0x17b43298129003a 0x64027833303d6 0xc603a80170396 0x2464291893511dd)) (q (w 0x17c00e8a17116e 0x147c069849d04fa 0x2e441f83050fda 0x6402785ed0ca6) (w 0xbe403a80170396 0x34c38840b58062 0x2e428f87ed09de 0xb843e54129907e))))) (q (q (q (q (w 0xf1404282910902 0x75a0c1c425078e 0x13c00b8075084a 0x89c0d880d683af) (w 0x8240eb8249010a 0x9c418b81831242 0x2d43bb81eb0ede 0x13c13b82f90062)) (q (w 0x1d400b81cb0032 0x1a243b6801c8063 0x35e3c1810c816b 0xb1c0c6872d12a5) (w 0xd8c12382bf01ae 0x1d40e5825b016a 0x17b400c86530172 0x1a7435d8417085a))) (q (q (w 0x13c00b80310e62 0x4dc307858c8307 0x9041f9818d01d6 0x60c2418771047e) (w 0x1b3403a82910ec6 0x1cc420b842b0d12 0xc420c8271002e 0x21c44b44183809e)) (q (w 0xab41b1418d91e2 0x63423c80b503af 0x1cc420b842d00ea 0xa1400b804f0062) (w 0xd5429040318306 0x1ad43b488f8816b 0xee4451872c8307 0x183c2fb82a301d6)))) (q (q (q (w 0xbcc1e983bd0afa 0x10b420d81cb0032 0x10641388017082e 0x285c018833b009e) (w 0x1da4107801d00ea 0x636018843d0032 0xeaa0f5c20f0bad 0x21bc1dc807b077a)) (q (w 0x183c02f82a3026e 0x1ccc47981570352 0xcec30386b10b0a 0x91605c8279045a) (w 0x1594120849d10b9 0x91437b84430492 0x9161fe801d142e 0x1d9432382f30e01))) (q (q (w 0x1c02122c43d048a 0x178c19d82a9947e 0x72c00c818d048a 0x10b420c82710836) (w 0x5c03a8031082e 0x214478418d809e 0x740b083b90792 0x3b407581370542)) (q (w 0x1d40c6828503ae 0x9c400b8417085a 0x13c05a804f0832 0xfea05ac075002e) (w 0xd4405a418d8e72 0x132c14d815083af 0x1d54248892f0662 0x139409680830e8a))))))) (q (q (q (q (q (q (w 0x90412482690f86 0x1464020806301a6 0xc42041c0b904fa 0x1324278848d0732) (w 0x18ac14882cd02a2 0x8c14d824903aa 0x24bc2b1833104d2 0x1bd424b874f09ca)) (q (w 0x119404184b70966 0x4a419f83370172 0xff4094833b0cee 0xc403a80170396) (w 0x2d418182f904ee 0x1efa096c1d7009e 0xbcc298870109de 0x906323815194e2))) (q (q (w 0x64096843d0eca 0x75c01880170396 0x5c0e58240825b 0x1d9400c81d70062) (w 0x906018843d0032 0x11040a683b70ddd 0x7426e855b125e 0x10f4198851f0eaa)) (q (w 0x90405c80b505f2 0x1bba122c0310676 0xef419d843d076a 0x127404142a18526) (w 0x9ac15084410aca 0x16f420d840b048a 0x1d400b81cb009e 0x75c05a82f90062)))) (q (q (q (w 0x4a4120812d050a 0xbe403a81cb0482 0x5442f14083816a 0x4a419d85e28253) (w 0xc400b81cb0106 0x1a4019408383ae 0x7450b85f702c2 0xa4c14d80a30c9a)) (q (w 0x14943aa832b065a 0x25ac323830514e2 0x13c0e5807505f2 0x83c05a843d0ab2) (w 0x1d9400c80310106 0xc4041843d041e 0xcec34840338032 0x1bda041c0330062))) (q (q (w 0x10420d856b03aa 0x9f42b18021082e 0x20c43a2832f05f2 0xb6c422884b04ca) (w 0x5c0e5804f07fa 0x2e40188075045a 0x190c33787b90d22 0xcc018843d0032)) (q (w 0x6432140218106 0x7c2b540838066 0x24bc2b182510082 0x1374134827d0a32) (w 0xfec29884ef093a 0x83c33786910b7e 0x841b2837b0106 0x5c0e5804f07fa))))) (q (q (q (q (w 0xcc0188075045a 0x6401e80330bbe 0x17c4fc801c802f 0x7e13885fc8033) (w 0x8635e845b0cbd 0xc63748a2b0751 0xb72019c33d102d 0x97407040758c4e)) (q (w 0x2d60bd81668107 0x3862d984590b59 0x4a6002800b00d5 0x15aa096c36d0039) (w 0x66416e415183a6 0x72e3bb803f00ee 0x17b20c1c1830d75 0x22ac00e41d383d6))) (q (q (w 0x75e18f843a83ab 0x66601f819900ed 0x4320f5c20f1101 0x1c1c08542418032) (w 0x49e0938320848b 0x434128c6170039 0xab6211801c8543 0x1e3c2dd82530cd9)) (q (w 0xb1e21688d884a7 0xcaa16dc1c51291 0x83c3e143118536 0x113405e8a268633) (w 0xf9205ec1490866 0xcc218fc3dd032a 0x25ba190c1f70e96 0xc8e10d81b70a86)))) (q (q (q (w 0xcc632680b90bcd 0xcde31e845f0ca1 0x5240a1814713f9 0xcfe08d88008673) (w 0x280c17989b70172 0x252c4fe43458666 0xddc00e87c510fe 0x13c4de82c507da)) (q (w 0x37426e82b28693 0x2084298823301b6 0x21f44f0811914e2 0x280c05c82f30692) (w 0xa6c14e86d5136e 0xccc19c83450526 0x19a430a86830d0a 0x47e08f865081b7))) (q (q (w 0x242a06dc55101b6 0x8344ad863d0c4e 0xb2c21981db0412 0x434120805f00c2) (w 0x252c277849d0952 0x29c43328531003a 0xa3c08c82930536 0x21f44f0892b05e6)) (q (w 0xccc19c89bd009e 0x198432b85f90cb2 0x154406d845f0bb2 0x23044ee40619406) (w 0xe4c4fe83490546 0x202c00e887f0f8a 0xa1416283ed06ee 0x261c4de804f00c2)))))) (q (q (q (q (q (w 0xac0d4818a80c3 0x5a41dc82a30006 0x202c1c983c708aa 0xf843e2819313fa) (w 0xb141f683770906 0x1844de804f050a 0x196422f86848057 0xa6c4a58a0081b7)) (q (w 0xcf402f862d0526 0x5a44f08a330352 0xa441e5845514e6 0x5ec4fe87e70862) (w 0x18419c89bd009e 0x26dc4c380db0056 0x27f20c9ca030aa2 0x280424e87290482))) (q (q (w 0x20041c4829b0a62 0x15444db8987009e 0xbcc120c01d1406 0x15444db89870156) (w 0xbcc4c342a39406 0xfbc02e42b39406 0xd16111898912e2 0xcdc05c82b30481)) (q (w 0x13c15189e1068a 0xac0308339137a 0x9062a889b701b6 0xa8e501811b136d) (w 0x10c41f785830521 0x13c22a845100ba 0xac0308339137a 0x1444439405d81b6)))) (q (q (q (w 0x21fc00c82bf05de 0x17410488ab13fa 0x27841a283370172 0xce40278241067a) (w 0x26dc4c380db0056 0x741518a030aa2 0x64c4de8061144e 0x1844de8a27003a)) (q (w 0xf94455897c8057 0x740c9805d07c2 0xac1a989bd009e 0xa6c42d854480bb) (w 0x1134500833d077a 0x2f41f389e1146e 0x17452e895f0866 0x1544501802b06f6))) (q (q (w 0x1844de8987136e 0x101c196402b81b6 0x1862bd865480bb 0x2f62298a2b0aa5) (w 0x279c1bd87430ec5 0x53c07c4193884a 0x9060a088e3079a 0x80439881df11e5)) (q (w 0x257c11389c88547 0x98a159c2890696 0xbbe23d848706f6 0xac00b82710391) (w 0x16cc22d859c8393 0x1b3c22d8660866f 0xe3c1d48452868b 0xcda1a4c6670716))))) (q (q (q (q (w 0x28ac09541238246 0xac14986fb06db 0x25432d43918cce 0xe6608d8038812b) (w 0x1f841c58867075d 0x1dec37486e7057e 0xd941cc881f0a4a 0x116c32c43998cce)) (q (w 0x114000439b8d1a 0x43417480b1016e 0x149424e877b0216 0xe6408d83870a62) (w 0x18d4179845306da 0xdf407883530cce 0xe40108285050e 0x4ac2fc8657012a))) (q (q (w 0x1f92000c3650056 0x81403040458e4e 0xcbc0a680a30172 0x114c5158a73075e) (w 0xf74430817b0716 0xb843aa86e907c2 0x741c282910a4a 0xd94199831d069e)) (q (w 0xd4c333802b0256 0x41ba85bb022a 0xe401086630cb2 0x3c6206831e816f) (w 0x2154101891d08a2 0x24ac030801d0446 0xac09580a30172 0x207a142c0390cce)))) (q (q (q (w 0xef43f083490a72 0x199c1b2802b08aa 0x16ec08a809506a6 0x198c32c800106ea) (w 0xa1e05b80390042 0x88c11280b51375 0xb86333801d044e 0x4ac19b89d50089)) (q (w 0xb841c7831e808b 0xa1c0228227044a 0x454333802b06ca 0x196400083750b76) (w 0xa1401c80210cc6 0x61a88353016e 0x4515838f0fc1 0xac095866706a6))) (q (q (w 0x24ac2db863c8003 0x8241a581f90a62 0x24843c083b9103e 0x6b432f83c5134e) (w 0xe3c02a80170326 0x421282bd06ca 0x1e943e540458056 0x1144ec40b787de)) (q (w 0x722022c12b0526 0xacc11183c5016e 0xd2c1b4878112be 0x1764179828f0b3a) (w 0xddc0c9865f0cb6 0x198c32c812b008a 0xd4c0158001084a 0x1dac3f382a28003))))))))) (q (q (q (q (q (q (q (q (w 0xf5c0ea4045884a 0x256c15182ef0f96 0x279c05b804510fa 0xddc21282bd073a) (w 0x116015835106a6 0x136443e80ab13c5 0xf1417980d90f02 0x269c4d586b7014a)) (q (w 0x64c022805504e2 0xaf41ce837b06ee 0x4ac1b2842513ce 0x11600084610056) (w 0xcdc052c2f3051d 0x28ac0108039012a 0xd4433389d7022b 0x64e022802b0256))) (q (q (w 0xef43bf80310ef9 0xb8443e844f06f2 0x4ac1b283330326 0x422d86d10736) (w 0x114c15e838b0042 0xd44333802b13ae 0x4643be4193808a 0xef419b89c70062)) (q (w 0x64c228844d05c2 0xaf44eb838b08a6 0x116c015812b06ca 0xe41a886670002) (w 0x1bea0c9c0450042 0xa4c5158375078a 0x1d544dc832f0b9e 0xe142988525093a)))) (q (q (q (w 0xcdc4e380ab0232 0x199c015812b06ca 0x422d86d10736 0x72602280210072) (w 0x7561c7883d063d 0x144c1c187f70a05 0x14fc16885250a1e 0xbcc1c583490062)) (q (w 0xb8422a83bd0fc2 0xd940ea84531456 0xd1433384610256 0xd4c000845b0d16) (w 0x10a40228021012a 0xc60e4802b0326 0x36417982fd09b1 0xc242e7877f08a6))) (q (q (w 0xd2c199844706f2 0x64c0e4803110fa 0x1b4404a80390042 0x199c1cd868b0c3a) (w 0x4ac000845b008a 0x601583fd06ca 0x184101891d01e1 0x4ac33380a30172)) (q (w 0xac214801d0072 0x112443e82c5067e 0xccc1cd86670746 0x254179828f066e) (w 0xc601c80210256 0xcdc01882e1089d 0xe401082f3051e 0xc609580951456))))) (q (q (q (q (w 0x5240a181471375 0x740bd83f0808b 0x1141cd887d058a 0x116c2bf40f18cce) (w 0x72646081938b1e 0x1c7c0308a211051 0xc141b180d301c6 0x28ac01c82270002)) (q (w 0x26ec333802b129a 0xc4179884883f3 0x61c1c583e107ce 0x7240fc813b128e) (w 0x2544a684531456 0x4ac199802b003a 0xe6c43e82c50042 0x3c44dd8667008a))) (q (q (w 0x28ac29e834881e3 0x18414680b9071e 0x2f20e4c6670056 0x214417c838b071e) (w 0xe41de81c910aa 0xac2148667089e 0xccc09580f1044a 0x10a4428828c817b)) (q (w 0x726052803881e3 0x2f41a786230229 0xc205ec02b0cce 0xac33382b911b6) (w 0xca018c12b017a 0x25415f83370246 0x4ac01082f30042 0xf141c84033812a)))) (q (q (q (w 0xcc05ec12b1456 0xbb4496892e822b 0x5ec0d18019029a 0x7408a82271376) (w 0xe404a82bf0256 0x11342148667017a 0xc401584550412 0x18411180328033)) (q (w 0x2f401884550032 0xf7c0bd89ba8033 0x14ec1a4801d01e2 0x1b9c16b850b07ce) (w 0x2f400c83bd0796 0x199c04a82bf0056 0xcf419740198042 0x14fc19b851d0156))) (q (q (w 0xef438683a90446 0x1134044845306da 0xe2c1c7841708a2 0xa441878427064e) (w 0xd7401c80210032 0xc40958045058a 0xac00086670736 0x4ac0e480948033)) (q (w 0x752019c3370042 0x116515838f01e2 0x199c018812b0066 0x4aa019c0190056) (w 0xac3338031008a 0xd243e440458032 0x142c3bd853b0a8e 0x152c179805f05d6)))))) (q (q (q (q (q (w 0xac1138455077a 0x11400c80310cce 0x8404a8033003a 0x226078831e808b) (w 0x5ec412871f02cd 0x10a420589bb06c6 0x2241c782e108a2 0x64019801d008a)) (q (w 0xac333839b0062 0xae412040198002 0x289c31388e3002e 0xf5c5204031807e) (w 0x112c0b685fd0067 0x1f9c03b83ed10fa 0x1d340cc80311392 0x6421289e70002))) (q (q (w 0xcc16c40458056 0x11449081690442 0x66401889c900ee 0xac00c80010e9a) (w 0x9244aa89b28067 0x64000812b007e 0x5c0d680550056 0x267400f40458066)) (q (w 0x10944f180450442 0x1d340cc80311392 0xcc01580190002 0x89c5278920803f) (w 0x1544d38a0f003e 0x27243f383330066 0x1d3421281990062 0xac00c807707ce)))) (q (q (q (w 0x28bc20b40018002 0x66216862713ce 0x440a5831b0c15 0x3416e800711e6) (w 0x22e4198400d8032 0x244c196832b107e 0x1d9c18840198656 0x94472401f94e2)) (q (w 0xae4d589b70002 0x28841bd87191185 0x26dc01c842d1356 0x1dec3da80ae8063) (w 0x138c2ad830501c6 0x74c02b84410bbe 0x17b4087895d00e2 0x26ac01285e70002))) (q (q (w 0xdec4db802b0836 0x270401b80391442 0xba4384843e804b 0x178415f833b147e) (w 0x138c18280e306c6 0x9402f80670bbe 0x28841bd8719113a 0x106c00085ed1356)) (q (w 0x26dc01c842d0056 0x23c20b80258062 0xae4db83050192 0x22ac01283db0825) (w 0xc14071802b06c6 0x26dc3e988c109c6 0xe41bd80371356 0x962f18a331476))))) (q (q (q (q (w 0x17ac46289110701 0x17bc4da84570e3a 0x28ea015c22d0bba 0xac2ee88fb04ba) (w 0x714462402b804a 0x94015804f002e 0x177447d40258282 0x28ec012899b136a)) (q (w 0x23ec0f280168057 0x23ec0a288af0bba 0xc1a018c99b0bba 0x138c019c069006a) (w 0x394018889d0e76 0x9451d899b0056 0x72012c10f1466 0x27bc00e402b8472))) (q (q (w 0xd621287e68063 0x4e2022c157076d 0x7a4482405782b6 0x27e41fb88ee80e3) (w 0x4442d889a9140e 0x424051895d0d5a 0x19ac533805f01b2 0x146409540778b9a)) (q (w 0x19ac06c80770ca6 0x258a03bc01d0b9a 0x9d41f24095923a 0x108c057c18504f2) (w 0x1d14077832c817b 0x6ec00b40c98eaa 0x79c4e440e5809e 0xfc3b580350aae)))) (q (q (q (w 0xfe09788ce806b 0xd2078c7230ab9 0x230439140358332 0x5c02780e511ee) (w 0x14dc26887a90352 0x1d63a68074821f 0x2692088c19d04d1 0x98a08ac143028e)) (q (w 0x1422091c481112a 0x1d54195412f837a 0x6f6149863a833b 0x7264088161127d) (w 0xfe0b1803f0409 0x147c3aa84ef08e1 0x7964f483de83ab 0x3020fcc0690b19))) (q (q (w 0x79414040c18426 0x2e435541e5830a 0xbdc17a807e8427 0xe141c480c50626) (w 0x1fe10883470f62 0x90614d833b065d 0x210a12ec6210cd1 0x92c363861504ce)) (q (w 0x99e2aa855c8497 0x9e01680270979 0x1792016c21103e9 0x88c10142818682) (w 0xa1e1168000850b 0xa362f585190d55 0x138437a824b0469 0x23ac14684b5096e))))))) (q (q (q (q (q (q (w 0x8d622d82870dc2 0x18dc11a80e70ca1 0x9a452484e8846b 0x23ac3638615041e) (w 0xa1c22d81af0dc2 0x47e08f8235045e 0x18dc07382130ca1 0x6a40af811e835f)) (q (w 0x42c28c805f0ca2 0x854534411f8c6e 0x47c25985250002 0x47e35586690d72) (w 0x47c109c185009d 0x1f5208fc63702ea 0x22343d287c7057e 0x11420bac637028a))) (q (q (w 0xcec43b86e11012 0x18dc53887290666 0x22ac43b422f8d36 0xf9211ac6371152) (w 0x8bc36a83930f0a 0x14342928175046a 0x42434d84b90966 0x18dc02780e7035e)) (q (w 0x47e355811f0d72 0x29c419d80010dc1 0x12740d7810882eb 0x5d434d422f8a62) (w 0x1ae408f86ab045e 0x8cc2ae8668823f 0x194424b81f7035a 0x43402780e7096e)))) (q (q (q (w 0x68c02f814d035e 0x47c0698637034e 0x1b820bac6b90236 0x19a400082310ac2) (w 0x12cc328818509ca 0x67c08684b1009e 0x47c31b868500be 0x1b820cfc6b90236)) (q (w 0x411882330632 0x39c08786510cd2 0x67c31b86850d92 0x1ae408d811f02ea) (w 0x87c5364175835e 0x3fc1bd89bc833f 0x34c0f3809d0f4e 0x13c11981b2813b))) (q (q (w 0x22ac0d4805f0fea 0x194404e887702d2 0x5d410481af033e 0x46c08f8637024a) (w 0x8d204ec58b0d72 0x36433486370426 0x5d635c811b023e 0x68c0d682f10219)) (q (w 0x43c0c2855d00be 0x19440cfc0b9009e 0x230427f87a30367 0x14dc06986850d92) (w 0x36433486ab0c6e 0x79e35c811b023e 0x79c43b83230365 0x19a429b86ab02ea))))) (q (q (q (q (w 0x162c04e85cb01b2 0x34c31b86850d92 0x27635c811b023e 0x18dc027823104b9) (w 0x37a0bac24901a6 0x5d408f41b38082 0x23ea0f3c6b90236 0x13c4de855d03c2)) (q (w 0x47c06986370d0a 0x19a2109c6b90236 0x8be12b825f0ace 0x1884334823312a9) (w 0x13c07386510d56 0x46c08f80d30c6e 0x8bc11ac5af0d72 0x46c08f81e70426))) (q (q (w 0x8d20f3c09d0d72 0x46c08f8175013a 0x6b42ae41758d72 0x8343e1804f0002) (w 0x1a1453f86510152 0x46c08f80d30c6e 0x21dc04e85af0d72 0x1fc0f941e783ce)) (q (w 0x1bd425287370ca2 0x13b407381af0e8a 0x1f7c10c84e509d2 0x1b1c34181e70dc2) (w 0x16bc35c811b0c6e 0x1fe0ba8249013a 0x27602786211379 0x1e9415f80d70d35)))) (q (q (q (w 0x1ae408d804f035e 0x18dc03f87c700be 0x13c21b809c81cf 0x226433480d90b96) (w 0x47c06986370d0a 0x39c03f86b90236 0x2760ef876080ff 0x298a03fc07f0bd5)) (q (w 0x2ec3e640e7864a 0x42208fc18f027a 0xb6403f41758686 0x6be4e085a6831f) (w 0x26120f3c7450945 0x106403f42138746 0x8d64bf867c845f 0x1632125c73100fd))) (q (q (w 0x7e40d042578a6e 0x134412d85268343 0x6840aa802911de 0x95c39182430b32) (w 0x682014c689048e 0x14014817302ba 0x67c35641738486 0x48426885ed00d6)) (q (w 0x20b42f885cd0d76 0xa434486cd009e 0x5cc29181bf0ca6 0x5cc4a3804e82e7) (w 0xa612380290726 0x14d4356875b04f9 0x5340af86530bda 0xa447782590346)))))) (q (q (q (q (q (w 0x91c0d685990486 0x1ca4268805f030a 0x148a014c1850052 0x12c2c6806901d6) (w 0x1c8c027404b8052 0x1a240058005002e 0x19c291400b8096 0x2e005858d00d2)) (q (w 0x25e2025c38100fd 0x18c08380d5052a 0x41e0d6893881ab 0xd40e583c70581) (w 0x5ce21282bd0e9a 0x22dc0fb814d0f3d 0x147c16e801d09ba 0xb0441f839f078e))) (q (q (w 0x67e05c81ad0666 0x291412481f10f85 0xcd401e80b9035a 0x82400e80170382) (w 0x67c2ab8451107a 0x26d420982f906be 0x3940b98335007a 0x67e00b80010382)) (q (w 0x17c3cf82f104f9 0x3b40fe41a18172 0x5e40d588b702c2 0x6ac0f881a08357) (w 0x6b441e82dd003a 0xcd44da803d038a 0x40e080e502e6 0x5ce0cf83a3002e)))) (q (q (q (w 0x67c0b984470581 0x17c0f8827c82e7 0x23cc00e89b50356 0xcbc14983b902d2) (w 0x158c26d849b0a3a 0x3944da83350172 0x82401e8017035a 0x55c157894a833f)) (q (w 0x2144b2847e8343 0x67c00e81a111e6 0x7040e280e5089e 0x5c0b9840d0002) (w 0x116434c419f8666 0x240400e41a18d3e 0xec41e381ab91e6 0x5cc00080e5033e))) (q (q (w 0x37e07a80de833f 0x11343f383b10355 0x103400080e5033e 0x56207ac01702e6) (w 0x21613c88f3010a 0x824490816d1481 0x6428f84ef04d2 0x92411b83331476)) (q (w 0x1d3401a81cb0fb2 0x80415e82f90902 0x5ce0e0803d084a 0xffc0d487211279) (w 0x13740fb814d003a 0xccc00c851f093a 0x279c20987e705f2 0x70401e80b9035a))))) (q (q (q (q (w 0x6a424e893c833f 0x6ae538801d0a62 0x49c15f80fb06c5 0x18c406b80cd019e) (w 0x8f40fe805f00d2 0x740d1804d0352 0x7c40d5833d01c2 0x5c0b8844702da)) (q (w 0x2e40b7800101ca 0x1b4a066c1a1136a 0x68414d889f08b2 0x89c0668454819f) (w 0x2824199833d01c2 0x7140cf840f03e2 0x26d419a80b902de 0x3940b980cf0342))) (q (q (w 0x70401e80f504e2 0xb72066c0170002 0x3341998557025a 0x5c00080e50382) (w 0x2e40b78a0901ea 0x33c0d089b5066a 0x3d413880e502e6 0x5c00081c1007a)) (q (w 0x9c40b989b503e2 0x5c00080e501ea 0x1c8408d8024819b 0x33e53f801c804b) (w 0x159454184630fa1 0x1fc0e086f30a3e 0x3d612a88f281c3 0x3ee42f842f13ad)))) (q (q (q (w 0x1fa093c77900fd 0x6ec03f412d8372 0x5c6214807e82df 0x1fa0b9c42d00fd) (w 0x104c03f419f882a 0x6e620b807e8343 0x1fa0ddc38f00fd 0xff41ca41cb8e46)) (q (w 0x7e6206807e83e3 0x1fa11bc41100fd 0x10ac03f423d884a 0x956181807e848f) (w 0x1fa12bc30500fd 0x71403f41c18382 0x70e0e1807e838b 0xe4a12ec4bb00fd))) (q (q (w 0x1fcc03f425f87fa 0xa8e42a807e851b 0x1fa157c6fb00fd 0x218403f42b3856e) (w 0xb1637e807e856f 0x1fa168c63500fd 0x16e403f42d78e1e 0xb861fe855e85b3)) (q (w 0x1fa174c70b00fd 0xc2403f42ef9116 0xbde47e807e85e3 0x1fa181c80f00fd) (w 0x107c03f42838506 0xa5e14b807e860b 0x1fa183c78700fd 0x21ec03f4309908e)))))))) (q (q (q (q (q (q (w 0xc4e37c807e861f 0x1fa18cc76b00fd 0x219403f414f829e 0xc76428807e8637) (w 0x1fa07cc0f900fd 0xd3403f43278ada 0xcc61fe888c8657 0x1fa0d2c1a500fd)) (q (w 0x243c03f4335935e 0xd064e1807e867f 0x1fa1a1c9bf00fd 0xff44de434593ae) (w 0xd361fe84f28693 0x1fa1b4c3fd1405 0xff44db436d89ce 0x8561fe821486eb))) (q (q (w 0x1fa049c09300fd 0x284403f4377948a 0xdf63ee807e86f3 0x1fa100c20100fd) (w 0xff452d438193ce 0xa7e14f807e8707 0x1fa1c3c52d00fd 0x2a1c03f438b914e)) (q (w 0xaf615e807e871f 0x1fa1c8c75f00fd 0x14403f4207840e 0x85e1fe821680a3) (w 0xa2a027c3fd009d 0x6d403f428b87fa 0x6660cc807e836b 0x1fa041c08300fd)))) (q (q (q (w 0x272403f40b7816e 0xb1e163807e8727 0x1fa16dc2db00fd 0xff419c400d801a) (w 0x36e1fe80da8673 0x1fa044c08900fd 0x3c403f4035806a 0xaae155807e81e3)) (q (w 0x1fa0e7c1cf00fd 0x265c03f439589ea 0x336066807e8733 0x90a03fc0fb00fd) (w 0x31207dc2d90942 0x46c2eb41e783ce 0xbe40d042d98c8e 0xea60dd81e48737))) (q (q (w 0x26a4507809107a5 0xebe06989a28757 0xed63dc86390d39 0x240078a290cf1) (w 0xf261bd85b4801f 0x8ba1e5c7eb0219 0x7b42f980a10116 0xc34188408b864a)) (q (w 0x2863aa82f30102 0xbf40f6c0010ec9 0xf416c863f0bea 0x672186c2f30c7a) (w 0x207c0c785250eca 0x9ec16782d10602 0x141c28a82c3059a 0xbac43482bf0086))))) (q (q (q (q (w 0xb6431f85f50dce 0x6ec17983d1007a 0x14940f68a708087 0xc3432680430ef6) (w 0x191c01e80b105b2 0x95c1bf84848087 0xadc1a2819f06ae 0xf0c1e983e70836)) (q (w 0x3e4329864705e6 0x6ec19482d900c2 0xa6c32682af077a 0x10e0218293007a) (w 0x2c6144839f03c5 0x68c3cf817b03e1 0x63e0af88930352 0xf3c11a419d843e))) (q (q (w 0xe7405841e384fe 0x27aa0c7c18f0163 0x2c4110821d122e 0x7b60f2804e8163) (w 0x67a0c6c18d0ac1 0xe740154235835a 0x1b400f402b8742 0xbe434a82f10d82)) (q (w 0xce43ce84c113f6 0xe7c144802b0002 0x1acc0a381490286 0x1b602780cc8057) (w 0xd943a6427b8056 0x267c2e28121031a 0x1b4423086b30492 0x192c26086c508b2)))) (q (q (q (w 0x9ec08a83030d9a 0xac1d1804f0292 0x18140a18147073a 0xac36284590da2) (w 0x45651486088057 0xcb2090c9f70dc9 0x8d419041438c52 0x51e0a682930766)) (q (w 0x5c3338627038d 0x71e01582908293 0x1d8a11ac02b0569 0xac008427b8056) (w 0x1e01580068023 0xb7213fc02b10f9 0xac44942898056 0xabe01588f48523))) (q (q (w 0x243215ac02b11fd 0xac18442b78056 0xb3601587248587 0x25c2167c02b12ed) (w 0xac0be42d18056 0xb66015837682fb 0xb2a16ec02b14a1 0xac47b42cb8056)) (q (w 0x256015809485d7 0x32178c02b0725 0xac087400d8056 0x1fe015807e821f) (w 0xb2015c02b0339 0x14bc1b1402d815a 0x133c3758806833b 0x4e2089c1130172)))))) (q (q (w 0xc060a2821d056a 0xc0e33980b90959 0x1a1a184c3d7131d 0x1b9c33b430d8002) (w 0x176c181851b0a1a 0xc0e337826d04d6 0x22cc39482eb119d 0xea40c280f90626)) (q (w 0x28c14240f98376 0xcec256859f0d0e 0x142c173874f067a 0x9b413586e705e6) (w 0x19cc181863f04de 0xc0c31f81c10cde 0x2858cee 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2039994),(3,98967590600839),(5,1116995523670302840),(6,626464158805286995980201558130),(7,13087424545),(8,98967590600851),(10,1053922586415644778),(11,1917106),(12,12618608874393092939858),(14,174),(15,31133418919791602369683488),(16,16912957536),(18,102816082042913),(19,1058448728514551943),(20,9150643509288452178040),(21,69822292202309806973984883),(22,11437526309087280939033),(23,109413756493959),(24,129205167120553),(25,52896887902251792209158279),(26,1139547609688113266),(28,16912957470),(29,1139547610359202005),(30,1491030),(31,9150625516330956275847),(33,581888040229869106081342677015),(34,1117019716348928169),(35,12618009843415447429145),(36,111611974123661),(37,842266599142613106),(38,11745411211),(39,1917043),(40,6936818045460558168178),(41,8560117965864955469854),(42,15704997921),(43,9187518983037966016681),(45,36573806509514315025088537),(46,12618090908758831423510),(48,138550948839478),(50,127005942538418),(54,2040042),(55,65288783350142316842197135),(56,139102986379445),(57,544988887400284185),(58,1139531664017686696),(59,86447346525261846580297759),(62,708186330525489717430808944659),(63,76171477279255118063509618),(64,68623707732133345900019043124610875426),(65,76471716269595242729095282),(66,1139535512845320360),(68,9187537018878160076914),(69,1103506163989913714),(72,128655343689817),(73,124255217016946),(74,6899906538517992513686),(75,56219515116004345651650585),(78,8523229028602338467990),(79,4464575989931013570585),(80,68623768606601371560085135594541826082),(82,3579060206902641418265),(83,36574286124867380446691360),(87,129205704024239),(88,1121523313224900780),(90,8671005642625088069800),(91,9335174026810422042738),(94,11806974655902626807840),(96,53171148235782918179226918447921438726),(97,15704998032),(100,1022573837773095336522956595222),(101,4464630027627306311705),(102,16712024178),(103,136902218277033),(106,1115169304938936697450249158450196148132208655),(107,29319366044502370287796238),(109,13087752307),(111,282278439581799577845237981194),(112,463044887513605116124761153561),(114,15705006261),(115,606662256222175263997708968090),(119,93696068076206599713513494),(120,581890458266250536891381235826),(122,8375673092609590755485),(124,8671010148973964288114),(125,58639839069350577686233202),(126,3579064710502537543712),(131,129205166882867),(135,873801143792312462),(136,96722773211589328304013344),(137,3209999211993493659677),(138,80273610948641),(139,1855536378696818720),(142,1121499123834757255),(143,41210814433556603670356409465697288326),(144,138555109113945),(145,9335151500564874297500),(147,1062978720179241074),(148,9866182799),(149,1523798),(150,100617462112370),(151,5608355197738316726297),(152,873790146729820294),(153,873792345753075846),(154,873796743799586950),(155,124804368777350),(156,1121499123901980838),(157,873791246241448070),(158,873793445264703622),(161,29319698144469983294644246),(163,4949479931739378680936744920473622),(164,1053963271567491218),(165,107214464712872),(167,9335110974215340597362),(168,282270278373169389826809610246),(172,106665245892781),(178,8523413684433464967302),(179,1035927981598785704),(181,139104596238397),(183,102816485367922),(184,136905640812658),(185,139104664068210),(186,3189124992620875076991142087282901425968005126),(187,6957173539756478022558477596229657),(190,9334894775043940892811),(193,13873068562593222656096),(196,1058470170803527819),(197,837765199746654346),(198,36573585126071830688751648),(199,8523220019753413574771),(200,1053944579064422538),(201,16912957584),(202,130304208887976),(204,1139547609687761010),(206,9150688557930921828506),(207,134155586650226),(208,134155586912370),(210,9003029023752843591794),(213,411025412740890719598858731551),(215,10200817688),(216,12215058455),(217,34457485285851971472023567),(218,950343094393421938),(219,100617461899411),(220,134154512908402),(221,129208120270962),(222,12618469216075332902937),(224,102816619585650),(225,100617327632498),(226,102816350888050),(227,116561924391106),(228,1117019716348928135),(229,7158178972145177116786),(230,9335174024610325127337),(231,1058472917166243954),(232,36574286124867380379582496),(233,136351656124446),(234,103670001262959567227519008),(235,1135043461982658740),(236,62476231120297846563851675032787419202),(237,29233222134314316329596796922178171858345584148490),(241,136352529449062),(242,1135036313881764015),(243,93997229354213564211183636),(245,11806479223651947700256),(246,1135031363462094963),(248,15705333875),(252,134705409581170),(253,1179729),(254,1135035758756839558),(255,9298280512273448853643),(256,1139547610090717298),(259,842273745968218226),(265,134702188298408),(266,136351925035097),(267,6899902032168378056819),(276,136351858475181),(279,124258908258418),(282,119311240405195),(283,124808731189362),(284,1062978719843836079),(285,1058470169796796589),(286,139104933027954),(288,103367622153040725921095702),(290,29319698112917294823981070),(291,139104664330354),(293,1139547609016713330),(294,1121498024323154006),(296,15772114959),(297,138550948626493),(298,14295916658),(299,14161174642),(302,9187451427393482580082),(303,15436898419),(306,5131994359914411246737366922297366),(307,581890458266250536892253683846),(312,15705358563),(317,139103053611202),(318,10551929453568162258958),(319,1121515617918664857),(320,12618117929805699014681),(321,138555109695602),(322,12550291523),(323,2039867),(324,98968060395688),(325,138548666589208),(326,1017928977057505394),(327,3579060207452397232153),(328,98967791960232),(330,3579060206902842753046),(331,1121511768487010418),(335,124257364779122),(336,10552596058880780525590),(337,1121511768218574962),(340,36574286124865179275755550),(341,1058448729051324530),(342,11806974659751722811424),(343,842273747646120104),(344,16644243545),(345,139104060350578),(346,6899911046515666509959),(347,8523238036351483216022),(349,1062978718233223341),(350,134155587002482),(352,127558852821209),(353,9335174027360043810930),(354,1121515066753458290),(355,1139531664151781490),(356,1058457524204880006),(357,810744151738220686),(358,6899906541266771706006),(359,1139514622124294298),(360,828762948831117480),(362,2028471242300489109506482273075206),(363,68311208710241123220471862),(364,6936818041063652671602),(365,134152969150578),(366,6899906538517992652950),(367,128653061865561),(368,9335169523209788039283),(369,15237276345301798739990),(371,26599578134329822517215302),(372,9298276030114432434290),(373,98967590600871),(375,9298276030114096889970),(376,9335173996571838972018),(379,842274297670066290),(382,1271282688770091462077457424766480533688680471),(383,15237537589268316872726),(384,1121499123834855559),(385,548919),(386,1098993770350174322),(387,8338874179505261527154),(388,8744815163856769081513),(390,12483231811),(391,8670816494190054449266),(396,1139547609419415666),(397,1139534962821079154),(398,1121520564311597170),(399,1058470170803470504),(401,7158160958848662446218),(403,1058472919582457970),(405,1139547610761543794),(408,6936818044912748806259),(410,124257498996850),(411,138550948593688),(415,8671010146774068281458),(416,1058472919582482546),(417,1139539361203134578),(418,1099007517198532722),(420,16912957555),(422,6863017558368448749683),(435,122408351372412926619615298),(436,12483190880),(438,124257096065138),(439,9298275991627162722397),(440,307039356319737415769300418588),(441,12618099930801560543254),(442,12483190814),(444,107214867447922),(446,842273747041992818),(448,16376160370),(449,8523183987107499745395),(451,56524071293057989585592434),(453,1058473471284396146),(454,100616656593031),(455,115461405974642),(456,56524034345510701504708722),(458,1139540460714762354),(459,1139547057717362845),(460,1121515066619011186),(461,134155586125907),(468,9298217486068189880434),(469,74962034730066814247239712),(471,120959835725851),(474,74960115953424575723175968),(475,1117019716348928166),(480,819754099772031030),(481,3984965147614729855008),(484,139103053217825),(485,26599578134303431016497166),(489,36574286156395326617550880),(492,15906463915),(497,1035887294903042078),(509,12987052816778924843040),(514,1121523315305160857),(526,1139539913173590189),(528,12322888965331752706122),(529,96722736412686121257336864),(540,842269349196734603),(541,1135043461982617780),(553,138553901662310),(565,15054083459546891345990),(566,4612231005115496464416),(567,1040455772226904199),(569,102266796138550),(581,1860017436120989718),(583,1139539912099848367),(586,224856839192610),(587,3449143),(589,3514655),(590,3547423),(591,571996609764109550677930729494),(595,3514649),(596,3547417),(597,626472620216036571570293244058),(598,22951780374),(600,873799495061987494),(601,3383583),(606,1058448728514674830),(607,1058452577610776751),(608,98967590600790),(609,1139547609419415733),(616,129205167054990),(618,12987052816778589241376),(619,1589801458478759958),(622,3547447),(625,80273610948638),(631,3547457),(635,127008761110703),(637,1035908187906162790),(638,2213861508018545573910),(640,123322756503161708915318854),(647,3514703),(652,10551929453568162258970),(654,3514711),(657,1116972981198831736),(659,138555110015096),(667,102816082436235),(672,129208119345182),(673,828762948495417479),(676,1396214294534086678),(678,563003285641297949),(682,873796744135131270),(684,136351656902713),(686,1058448728716075162),(688,1441218405239021600),(689,11437373169657520209951),(695,15237447501882203758617),(696,7158165463548002771082),(715,684627416971264024),(716,102816485294234),(724,810742502202212376),(739,1035930179346415643),(746,31133418919791602167971862),(763,819735405792378934),(765,837749804301860922),(768,98967590600782),(772,80273610948704),(775,127005338247303),(779,129205167054863),(784,1058449279075868826),(790,26599578080260235488075790),(791,1544869370483376184),(793,3579064710502537232398),(797,12618009843414642122777),(814,102262702284858),(819,16913350842),(829,75264635322574957228515506),(864,1035926881885814886),(883,1504255607157899334),(884,3383655),(885,2629919),(887,136354877743200),(888,1103488573884522677),(890,3449209),(896,36574286124865180886564896),(897,1585320401054597151),(898,13872496542763082063959),(900,3088719),(905,15839617219),(906,1139540462862180509),(908,1139539913106366621),(910,129204092354590),(912,1179681),(916,127005338452137),(919,55012581810496695578968118),(922,80273610948694),(923,3514721),(928,127005875364010),(930,3383607),(931,36574286156372784414244886),(932,1058470169796780186),(935,3449175),(936,2810143),(937,1292581477405999126),(938,3383639),(939,63475173277808086433841299),(940,26296202859679909463449626),(942,1121523865061089449),(944,1040432131183337622),(946,136351656386614),(947,2892119),(948,136351656443961),(953,129205167055014),(957,3383631),(966,138550747488286),(968,1121496924475957398),(970,15503745190),(971,846779546028261515),(975,127008760971407),(977,842274297670213779),(978,129206173802669),(979,102816753819802),(980,102816082665614),(983,1693488165703065656),(985,9298217465724473000070),(987,13872496542762075086873),(988,136351656296505),(990,1693419987257720888),(992,136352528539703),(993,2213861520664204410902),(994,139104060407989),(999,138546787393617),(1000,13872496542762007986201),(1001,129204361502859),(1003,3579060207452397428761),(1009,3984965147614998290464),(1010,12986944727638752886809),(1011,136905573990569),(1012,1040432681274695830),(1016,10551929440923711389721),(1018,16926990841650492131688462),(1020,1441220603993653277),(1022,8670811983992216232071),(1024,29319698144468883111936022),(1025,138554371711148),(1026,134702725243050),(1028,1103511113872875695),(1029,139103993348301),(1030,222108060123170),(1033,1139539910891774106),(1034,129207784546474),(1036,1544765462205054998),(1037,16926990841650492131721238),(1039,1585320401323024416),(1040,29319698112917294823981078),(1042,873794546387083410),(1043,26599578080260235488083990),(1048,86749762600709384699314208),(1049,14564303000),(1050,1040455771018903687),(1052,15772115115),(1053,102265051004955),(1054,1121523315976634537),(1055,12617969311018801094687),(1058,124528694463666546408882208),(1061,103674724075314193145200672),(1063,837768498281513018),(1067,85770296361021),(1075,319503),(1076,8296332496021207130562548075782162),(1078,129758144053387),(1089,1139547610493149365),(1090,1139539913106481325),(1091,1139544860908806325),(1092,1139547609687875765),(1096,1392655),(1098,139104597278893),(1102,98967590600734),(1103,1135033558256771143),(1104,824256600088977543),(1105,102816283992218),(1106,127008760971398),(1109,101716571013289),(1113,1139539913509134509),(1114,1139539913509036205),(1117,1040455772025577647),(1118,1058470170803527855),(1119,1058448729185837225),(1120,96218610016391),(1126,95119232442398),(1127,1117019716348870822),(1128,6442901527),(1129,1067480117562171565),(1130,1053944579131539622),(1131,129205166882877),(1134,1044962119425318983),(1135,1135043460975263849),(1144,9334899280843397021864),(1145,124806650757288),(1155,842274297670353043),(1157,1040432681274720431),(1160,873801143792517275),(1161,126449676247070),(1162,8375664084311025746090),(1164,1139513522210095258),(1166,824254950418882710),(1170,6714966154390892969998),(1171,98967590600800),(1173,102264782405655),(1175,11437373169657520111647),(1176,1121515067961442473),(1179,1139539910891790493),(1181,6863017558368784269427),(1184,1116971878935371863),(1187,129207784300683),(1189,1121523314097250473),(1191,16912375838),(1193,11745411087),(1194,3210003715043029680153),(1197,1121530462466408600),(1198,100617059377294),(1200,1139514622124294240),(1202,1139544862049657005),(1206,136351656837177),(1207,7158165463545855164550),(1215,15571148995),(1228,13872496536165609562167),(1232,1058470169931014317),(1235,15704997966),(1236,136355146842232),(1237,15704997918),(1238,10470162465),(1240,128658297012326),(1241,128655344189494),(1242,16913350686),(1250,86445058993886516537311264),(1251,1134990677303369817),(1255,1135006073687965811),(1257,16912375894),(1261,12483428467),(1263,102264782872600),(1265,128655343943704),(1272,7158178974346951868550),(1273,9150625516330956480680),(1276,129204361732238),(1279,126456320385126),(1282,136351925076083),(1284,29319698144468333356122134),(1285,136351924822074),(1287,15704997984),(1289,5608467799828595679289),(1291,102816284008587),(1293,581900129672843494267743715462),(1295,12483190862),(1297,639009),(1298,126450683093025),(1299,1139547609688113333),(1302,1053944577185104006),(1305,1245217),(1306,15704342561),(1308,571996609764109550677863374870),(1309,1277985),(1311,6510223390),(1318,16643981345),(1321,824254950485975175),(1323,1445708812606103584),(1324,11806956645352944926752),(1331,10551803340134145040398),(1333,10201784459),(1335,86749762600709384632008729),(1336,1585320401054588960),(1338,1121530462198112440),(1339,129205166981262),(1340,6715421030048287948814),(1341,9187577545776241746090),(1346,1288077324264357913),(1348,9187523493234663153830),(1349,10588976087196414443552),(1353,1860004240370647054)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2082321 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbcc173833b0619 0x19bc137826d04d6 0x9be3398677050a 0x1b9c285874f0959) (w 0x19dc136826b0cde 0x61411d82dc84d7 0x18fc22f804f0cae 0x9ac051826f0606)) (q (w 0x9ae312826f04be 0x9b624e89530219 0x13c142c15f0ee5 0x9bc22f865704d6) (w 0x9ae31283030c7e 0x2bc50d80eb0261 0x11aa137c15d128e 0xbcc382824110d2))) (q (q (w 0x14742ad8369042a 0xeb429f86e90a1e 0x281409583bf0536 0x17ec0008a1f00f6) (w 0x5340ae826f0bf2 0xe9412f894708be 0x10041e9407b84d6 0xdd408d815d803e)) (q (w 0xefc1b4821505e6 0x287c0958001140a 0xbcc1df815c85bb 0x1ec3b982dc82bb) (w 0x3d607a82d880f7 0x1a3a16ec11d000d 0x1dca173c5a3150a 0x13a181c04f04de)))) (q (q (q (w 0xc0c186c9ff00f6 0x254c122430384be 0x57c1b48a0b05e6 0xa14000845f143e) (w 0x91600e8303009e 0xc0e0278185042d 0x29c1c2840309ad 0x46610880a90232)) (q (w 0xc4602f813114ed 0x2d208cc3470231 0xc400040b5827e 0x1040a84031819a) (w 0x146413e81f7125e 0x546135849d09ba 0x6c20fbc013001d 0xee2102c0a3040a))) (q (q (w 0xf1c110815b1512 0xbe40d6824a82b7 0x1d543a2832d03e6 0xc8645f801c8627) (w 0x20f2194c94b0039 0x9740d143398376 0x97609f88bf030a 0x67a1a3c1bb05dd)) (q (w 0x5c0dd838b0f5e 0x7cc0fa81ad029a 0xb720cfc4970dea 0x5cc1a242dd8602) (w 0x2d4066407f80fe 0x9741484357803a 0xd5c06680010523 0xd5e199801d0732))))) (q (q (q (q (w 0x68411789f90425 0x233c035813104ae 0x6ec0e481e3128e 0xbf441341e3874a) (w 0x15d419d829b01b2 0x16342c3857f0af2 0x26b4095858104d6 0x78a109c57703f6)) (q (w 0x7410981bb008a 0xac1a640458b0a 0x30a015c141003a 0x11600089db008a) (w 0x4e2061c33d0711 0x78e110875d02da 0x84e16b836d0e69 0x13421a6c61704f9))) (q (q (w 0xc0e02783030252 0x5fc1f7835b07c1 0x4741808007110a 0x5fe0bf8330823b) (w 0x9f2180c3db0345 0xdc2198c5610dd6 0x9ac434435b84d6 0x76613581d886e3)) (q (w 0x2021b3c26b06cd 0x9ac0ed408184d6 0xbf613582fc83b7 0x5d2060c26b0181) (w 0x9ac06a417584d6 0x28613580a081ab 0x12aa135c0e906f9 0x2ac1504377859e)))) (q (q (q (w 0xe4e4b6826886ff 0x127408680630181 0x1c0c410853109de 0x16cc4e380ab0f9e) (w 0x4ac34f861d0d9e 0x285a031c11b045a 0x4e43d1813103fe 0x30600e82230a86)) (q (w 0x1a3406082870cd9 0xd3402781508183 0x14c4147849d053a 0x2e434f8a7105e6) (w 0x6aa0a8c11b045a 0x46c34f8151029a 0x6ae02f810e82a3 0x1abc2d989c702a1))) (q (q (w 0xd3403641518bde 0x2e4197851f093a 0xd5c12f81ec8447 0x195408d889f0446) (w 0x20141c189ce83db 0x82422a84510762 0x614202868d0846 0xa1c4888302850f)) (q (w 0xea40c284b309ca 0x54434681e5069a 0x17bc32a801d0236 0xa1e03686bd0d5e) (w 0xd3408bc4b3022d 0x1af434f85ef0d5e 0x7b4143833300da 0x400e811b02a2)))))) (q (q (q (q (q (w 0x1af42f786af0caa 0x9b42988a7082a3 0x1b20f6c69f02be 0x7b444f862d0c2e) (w 0x19b400e86af0156 0x46c2d989c700c6 0x1af42f781510182 0x3060af826c80c7)) (q (w 0xa3c061889f0a62 0x16cc17980ab0236 0x11aa0a8c69f0d5e 0x12541de88df11ba) (w 0x1c04134844503ba 0x776372861d0d9e 0x20843cb82310cd9 0x19412480a30aaa))) (q (q (w 0x1a340af8a590fd2 0x1bd40ee82090a86 0x13bc29287550a52 0x46c1798a710a62) (w 0x1a7c00e81510d5e 0x17bc35e80630242 0x1c140ae80a080cb 0x14a437a80650db2)) (q (w 0x1abc30e8a710a4a 0x18c09086e50d3e 0x19635e85ef0236 0x149429480c9033d) (w 0x195405c83890e02 0x46c2f740c98d5e 0x83c06441518d7a 0x1af434f85ef05e6)))) (q (q (q (w 0x195403181210dca 0x2822064c15100ca 0x2e40a880c9113e 0x18c09080650caa) (w 0x1abc2f7869f0d7a 0x1961c3801c80c7 0x32633681c1002d 0x70434684bf0039)) (q (w 0x80a064c0c90cda 0x1460e082f700a2 0x110a064c22d0191 0xeea077c20f01de) (w 0x1fa4017802703e2 0x171c085402782c6 0xbe17689130536 0x196c2ef8a670b7d))) (q (q (w 0x106c1cd402f805e 0xcbc00d81748217 0x126c28e80c700fa 0x2a42b184db094e) (w 0x1f60dd82e88037 0x412063c11b0bb1 0xc7a02cc05904c2 0x6140b2410591e6)) (q (w 0x4861bc81328237 0x7206dc0db0265 0xd040c541519176 0x36c09088bb0322) (w 0x4cc13a8273026e 0x4cc139815081b7 0x5b41754121826e 0x5944bf83bb02f2))))) (q (q (q (q (w 0x4dc08d80e504e6 0x48406d813304e6 0xa6c19e862c81cb 0x48633881328237) (w 0x17dc3e087590e69 0x5c1c88201035a 0x9dc09b845d03fa 0x7409980af002a)) (q (w 0x54609984e3001e 0x17dc20d87c103a1 0x1b41c881a10d12 0xd8c1b2873508ba) (w 0x4dc304815101a6 0x54007827504ee 0x56099801d015e 0xefc1e1833b0e69))) (q (q (w 0x1c4c344860907ce 0x3c00a8a2d0002 0x39427d81210266 0x560c3886c801f) (w 0x2a610880a91035 0x158204ec09d0fd1 0x88402b40e58492 0x30400e4057839a)) (q (w 0x7a40ef81b88243 0x26c02c80108267 0x5461b3880c80b3 0x59609b813505dd) (w 0x197a0b6ca250d69 0x15240dc40c7818e 0x744298841b09ba 0x119c3db4175870a)))) (q (q (q (w 0x13bc0728480830f 0xe2438085310836 0x874378845081cb 0xf409586750317) (w 0x1b415d80008323 0x736158847506a6 0x77603688850001 0xac42d389c7039a)) (q (w 0x22fc49881c6839b 0x7a600e81df891e 0x7342d4800100da 0xac419984310866) (w 0x7362d389c70b42 0x1f9c51388950b51 0xf9c1ee806c83db 0x168c1e2825f0fc6))) (q (q (w 0x16841e4835304f6 0x7b41b2844d077a 0xac42d389c7039a 0x415841f18666) (w 0x1e9c1ac829683fb 0x9c2042c2bd010a 0x4cc1e28289016e 0xd441a9827b0496)) (q (w 0x1f9c0f681f1057a 0x271c0e6844d08a2 0x169c2d082b10666 0x4ce0ff89f0816f) (w 0x73605b84650515 0xd8406687a5061d 0x16a20f6c1c11146 0xccc16281ed03c6))))))) (q (q (q (q (q (q (w 0x7c60fe81cd0562 0x5c41af87a708a1 0xea405a41ff852e 0x119422c801d05be) (w 0x7c40fe81cd016e 0x96416c801c816f 0x2dc2d441f181d2 0x7340fe833303fe)) (q (w 0xa4400e40b78562 0x7fc05b813f019a 0x734158833303fa 0x5f6076817c816f) (w 0x56208ec11d1025 0x130433a89c704b6 0xf409581e30322 0xccc15880b7067a))) (q (q (w 0x3ac076813c82b3 0x562099c1331146 0x474036415988ae 0x47647881bf026a) (w 0x62c493896102fa 0xccc158867903fa 0x115c031413582b2 0x1e9a09ac1350317)) (q (w 0x64651384c306aa 0x1b40c8817f124d 0x115c19986bd12c2 0x56415881350002) (w 0x1af421881e8826b 0x1f9c036800108ae 0xccc0ac8679026a 0x8f404241358562)))) (q (q (q (w 0x7b426041598632 0xf409582c503c6 0x2dc1588333067a 0x56401a417f826a) (w 0x82442b84fc806b 0x228c17b80d301d2 0x178c33c81c10266 0x12cc1a6415980c6)) (q (w 0x8343fc84e5003a 0x191c0f885c3019a 0xd4493806302b2 0x1a8405b85e30156) (w 0x4d40fe81ff02fe 0x7201ac3330562 0x7f401a80cd04ba 0x28cc09a82b10666))) (q (q (w 0x6144048a7a806b 0xd5446b8072816f 0x20c4150413586ca 0x8642f0812b026a) (w 0x11fc184824282b3 0x1e9c124841b06ee 0xd941aa8073014e 0xc84166417f8432)) (q (w 0x4ac15b817f00e2 0x1ab435781590146 0x64602d86a682b3 0x1abc02782e102b2) (w 0x1a84347821908ae 0xa20acc6ad0256 0x7363f8801d01a6 0x17b433581e3822e))))) (q (q (q (q (w 0x13c01a86bb0d3a 0x3dc1ad41e988be 0x4bc053870105a6 0x91404b82fb0802) (w 0x287c1ba8661052a 0x86422f845706d2 0x1004172870083e3 0x212c132810d065e)) (q (w 0x18c027813514de 0x149209ac21908ae 0x7f63f281d105fe 0xd9413284010551) (w 0x18c01a813503fa 0x1f4209ac21908ae 0x80637a874f06e6 0x13c09a86790559))) (q (q (w 0xd410c820109d2 0x7f407b85be826b 0x1a442ef82e7072e 0x12dc1348135017a) (w 0x7c409ac20109d2 0x13c01a81e90432 0x1d4a0f4c45700c6 0x19ac36b81cd0536)) (q (w 0x720f8c69d0bda 0xc8411541fd817a 0xd415b817f00e2 0x179a038c2e10bda) (w 0x177c2f6807102ba 0x28c055892b0bc6 0x115c22f806303d2 0x1c601a8159009e)))) (q (q (q (w 0x125c3a7805d03e5 0x73425b855900bb 0xf42f6866b0ca6 0x56622f804f0362) (w 0x6c05480d50fe9 0x198406581190422 0x287c23983750bf2 0x4d2065c45f06d2)) (q (w 0x18c0ac80cb0ab2 0xf40d8804f08ae 0x1c6519803500e2 0x13bc24e84a903b5) (w 0x30c410853101ba 0x32e0d6801a8187 0x35625984e50179 0x6040934119869a))) (q (q (w 0x73c19f82eb07de 0x382001c003029e 0x6ec1db40e18432 0x4d60e4801c824f) (w 0x6ec001836d0a46 0x1b5c14d80a4829f 0x1ab42f6869d029e 0x53e03889a9014b)) (q (w 0x19ac0a7845b00c5 0x7040528016829f 0xdbc41c826a814b 0x7342598525070a) (w 0x29429386ad0bda 0x2960388035029e 0x7bc0dd88350425 0x64409582ab0382)))))) (q (q (q (q (q (w 0x29410c80710d1e 0x1c409581c1002e 0x8c407b81b2829f 0xc2c24e87f1021a) (w 0x110c09780a70aca 0x25c17c83450836 0x1504053c0ab0432 0x183406140f7806a)) (q (w 0x16c17986650d7e 0x1802097c0ab0432 0x1c6400e895d058e 0x4344e2805f06f6) (w 0x3dc0558a8b025e 0x1c4052814f0432 0x27c2f34159806a 0x53c07b8159147e))) (q (q (w 0x74204fc071014a 0x864236807308d2 0xd404f806300e7 0x179a04fc14f014a) (w 0x3842ef854100b6 0x294038809f0432 0x484298405b829e 0x27e055803514e2)) (q (w 0x26c40d0862f0481 0x25c17c809f04e2 0x7044d589a70156 0x16c01a8219002e) (w 0x16e03880a5029e 0x91c304846f038d 0xc1a2836d1016 0x170a04fc6790376)))) (q (q (q (w 0x209c42580d906f6 0x2962f186a1065e 0x283c14d809f0d69 0x8404b82f9014a) (w 0x178c05580e10cbe 0x1a8403880350d22 0x28cc02d86bb0432 0x18ec119881880b7)) (q (w 0x28e425b82930a32 0x84405681bb033e 0x137417181f2812f 0x127a04fc5650ab6) (w 0xbe42b740a58376 0x3661c281750a4a 0x2a2c070c34d0039 0x6b4245884481ef))) (q (q (w 0x53e00b812186ca 0xa4c0d688190c75 0x6ec052829f05de 0x30a056c211015a) (w 0xd42ac80c385e6 0x19242fa81b1007a 0x16c32185d70c7a 0x1a7406185ec82b3)) (q (w 0x30e36586190cd6 0x196c34b809f0f79 0x29e01a80a7025e 0x244c097ca3f1001) (w 0x156406180a70a82 0x6c401e8071006a 0x6f2053c15900b6 0x84404b80a502ee))))) (q (q (q (q (w 0x3640a78062812f 0x6c4038855900e6 0xf40ac80a71352 0x1882039c03500b6) (w 0x29e069801d059e 0x4342be81ab0039 0x175c2ac86411516 0x16c0d880350ca6)) (q (w 0x78c34e40c380e6 0x32a04bc465012e 0x2b41a3854d0c32 0x6ec14f809700c6) (w 0x3dc0f84097845a 0x1c401a8559012e 0x8b402d81b1007a 0xe1204bc0c300e6))) (q (q (w 0x5dc292855b030e 0x1504489863b0eaa 0x1c401a80970bda 0x1cc116805b007a) (w 0x3cc0f340978186 0x25543ac81f30036 0x186400b81ad0ab2 0x37a056c22d007a)) (q (w 0x31402387b7062a 0x1d14253851d0ab6 0x1fd40f9804109b6 0x36400b81ad0152) (w 0x1c401a80ad0422 0x8b402d81b1007a 0x10604b80c300e6 0x36400b81211369)))) (q (q (q (w 0x25c02085ed0422 0xf403880350186 0xb62020c05b0362 0x51a023c0f504b2) (w 0x2941a2838b05f2 0x111420d83bd0dde 0x178c32f809f0f6e 0x1ad2039c6bb0422)) (q (w 0x11140168281074e 0x1bd424b874f033e 0x384039402d8422 0x1aec01684b70bc6) (w 0x1cc0878a0e80e7 0x161413e805f003a 0x178c33c802d096e 0x6c402086470d76))) (q (q (w 0x16c01e8071006a 0x9c2aa402d9466 0xadc535801d1216 0x16aa013c9df0b42) (w 0x16c401a804182ba 0xeda02dc02d0b4a 0xb840af8185122a 0x16c0138071803a)) (q (w 0x169c2d189df05c2 0xcb2013c02d035e 0x1bd424b874f01de 0x384039c4b700b7) (w 0x9c145409793be 0x169401a80970b36 0xb40d785930b62 0xdb409a8596804f)))))))) (q (q (q (q (q (q (q (w 0x17542d581bb0006 0x169c2d185a5006a 0xf6c0ce4097805a 0xa34182808d120e) (w 0x14410181b50b2e 0xaac0e0802d05ee 0xe143b3824080a3 0x82403e846d0b56)) (q (w 0x18c19b81c100a2 0x16942d88035012e 0xb40d785a70b46 0x14a4538407d804e) (w 0x16ac04fc19f012f 0x1f42cd85590baa 0x16942d88035004e 0xb40d785a70b46))) (q (q (w 0x27c41648188804f 0xad415781bf04be 0x28c1028203056e 0x1c40d8407d8362) (w 0x9c4ef82e100fa 0xd4020802d0b42 0x169c2d185b10b4a 0x284a020c02d035e)) (q (w 0xbf2038c00302c6 0x70c03885ab05e6 0x81402882030b3a 0x16942ca80350412) (w 0x6bc2d385a30b62 0x9c0d880a3005a 0xfc2cb40718082 0xb40dd800306da)))) (q (q (q (w 0x149405087008007 0xc2d58a7105e6 0x165401a804100e2 0x169c2d185a50b62) (w 0x6c4051802d035e 0xb41454003804e 0x8240288336807f 0x10601681b1007e)) (q (w 0x164419b80e9040d 0x18c01f80410a9a 0x9c05181b10006 0xe01680350b4e) (w 0x230407d4027809e 0x92400e857305b2 0x6c43ac87c301a6 0x6b40e0859b0ab2))) (q (q (w 0x16842c989e3002e 0x6bc01380030b4a 0x29c4104003805a 0x56c095803505e6) (w 0x1a84347803d0006 0xf412682b6804f 0x15342e0402d8256 0x9c036403f8412)) (q (w 0x1ec00e40278006 0x9c353806d0083 0x472013c03d0006 0xb40be814504b6) (w 0x4ac01e800300ae 0x93403e402d8cea 0xb412f806d1166 0xf400180270146))))) (q (q (q (q (w 0x9e4e986750256 0x2462016c0010005 0xabc15b896f011a 0x15c16e80b105a2) (w 0x1b420e81dc80a3 0x15c0be805080e3 0x15e08b837e80a3 0x1ee001806d006a)) (q (w 0x1c402880410d2d 0xc03d867100da 0x18b2020c02d004e 0x14435a829b04a2) (w 0x19e4348806d00e2 0xc01a802d0082 0x256a020c18b004e 0x222421983550f4e))) (q (q (w 0x101c1e540a18006 0x190c1068251124a 0x1b4055803500f6 0x17425b40a58006) (w 0x294323837f041a 0x104016800300da 0x9e01a80270156 0x259410382dd017d)) (q (w 0x92c195835f04ae 0x4ac0e08003047a 0x1944834041807a 0x93416e8203017e) (w 0xf409581c10006 0xbdc074803e80bb 0x32402e81331146 0xc01a86a10082)))) (q (q (q (w 0xf409581c10cea 0xae4006403f804e 0xa8c441883306a2 0x3600182f1058a) (w 0x5c418e812d0cf5 0x71a020c0b105a2 0x20cc22782550572 0xb140b882a3043a)) (q (w 0xc02086c10cfa 0x176448810c8083 0x5c418e82db026d 0x46c49340658556) (w 0x18040a580110622 0x415582dd00ca 0xc40018041019a 0x46013803f0006))) (q (q (w 0xc00881ed0059 0x1e9c53a4011804e 0xa5c18b835f069e 0xc6001817103fe) (w 0x83418984e503f9 0x4066807b0c86 0xfc0558011006a 0x190a020c0270006)) (q (w 0xce2032c03500ae 0x1ee1e381bb0582 0x16fc00d80e9020d 0x8342a680570bfe) (w 0x194031822d006a 0x4400080cd0082 0x6e013803f0006 0x12cc272820d03f9)))))) (q (q (q (q (q (w 0x6c32380cd06fe 0x9c01f80110002 0x5340fa40118006 0x54c168401b84da) (w 0x2844a740278272 0x1c4031403f805a 0x15e001804188ae 0x28fc3eb82930651)) (q (w 0x15c44e815b0bae 0x1784001802d0bc6 0x18a016c011007e 0xc00084570142) (w 0x6c4110807c807f 0x10444e8a3f1002 0x1774489806d0002 0xd401f85e30bc2))) (q (q (w 0xb601680110006 0x44001854100d9 0x214000403f805a 0xc11e819912b6) (w 0xc067800c80af 0x28c097400d8bba 0x1e34018889d0f22 0xc01a800d0002)) (q (w 0x362f089130bc6 0xdf4032c3610f49 0x33400088cd061e 0x3409f80570bde) (w 0xfc01680110006 0x244c51f87d6801b 0x3401e85d70bc6 0x36519803f0022)))) (q (q (q (w 0x14424e80e10b35 0x414585310082 0xd42d18a7100da 0x6bc2d385a10006) (w 0x4600685930b4a 0x3f415f88bd0039 0x168c14d806d0002 0xd400885ab04be)) (q (w 0x6bc2d385a50006 0xc40004011801a 0xd843a4402d8006 0x1ec0dd80890b52) (w 0x3400180cd0002 0x72018c011005a 0x16a41108001004e 0x9e006802d0006))) (q (q (w 0x70418780651145 0x4400180270002 0x9e03680028023 0x428f849d01c1) (w 0x442cd81b1065e 0xc42d5829b004e 0xd40d785a30b26 0xe00685a50006)) (q (w 0x85402782850079 0xa1400e400d803a 0x5840984011809e 0xa425e80eb01da) (w 0x2f2013c0af0016 0xd3425984e50ed2 0x740088765005b 0xcec2f18215009e))))) (q (q (q (q (w 0x13c10a800d004e 0x2740c7400d803a 0xf4008812a804f 0x30405180268063) (w 0xda450f8a710a62 0xc00e80110056 0x281402d80968023 0x61402e402788e6)) (q (w 0x13c01381170057 0x287c039834c804f 0x13c013869d0c86 0x16641aa8886804f) (w 0xb8439483c11012 0x9c05c8473030a 0x9e22b8063009e 0x2f405c805b09d1))) (q (q (w 0x1aec3b486470cbe 0x3400e8011004e 0x46018845f009e 0x13c22f871d0e81) (w 0x74c52b80bc804f 0x178c2ef8375004e 0x74006804f0022 0x23cc175879e801b)) (q (w 0x9fc20280b70596 0x2bc0208063091e 0x34036800108ae 0x31a006c003003a) (w 0x115c22f8063126e 0x34008ca3b009e 0x354015400d803a 0x20841d78142804f)))) (q (q (q (w 0x24ec10f884e8063 0xd642781530006 0x254529806b0979 0xc8c01a818504de) (w 0x85a01ac9470006 0x22f41b084d10252 0xfe12f857f030a 0xfc01a80af0cb1)) (q (w 0x3c1f2403584be 0xd22009c01304ea 0x7401a823b116a 0xd6006845f04be) (w 0x2541b087fd04cd 0x2bc11d88bd04de 0x7418689470006 0x19740ae403f84be))) (q (q (w 0x106332866b0cb6 0x6b431987b91249 0x13442ae833b00be 0x22f415f83610052) (w 0xf412f801d0082 0xa60068035007e 0xa432f802d0c8d 0x3400e803f007a)) (q (w 0x4a014c45f006a 0x401440098012 0xec0ef82888027 0xd4c444827f0aba) (w 0x22f40f2881506c2 0x2400981850476 0xc00e89470052 0xdd4004c00d04be))))))) (q (q (q (q (q (q (w 0x3f445f80528027 0x17844898075077a 0x15741f185df0bc6 0xafc1b0835307ce) (w 0x8ec45e823903ca 0x97c00e80090026 0x72004c04f001a 0x2292004c0090022)) (q (w 0x170a003c00705d6 0x3632387690226 0x6a008c8d30e29 0x8c16a401389ba) (w 0x20fc0fa8389054e 0x3743a28737065e 0x139427681d506d6 0x93c0f5818d09fa))) (q (q (w 0xf5c0b3401b841e 0x5cc15e84808047 0xa7a014c009066a 0xb60048141008e) (w 0x95c19381c901b5 0x6ec03f894706ba 0x5a01ac01d0012 0xd0c333403b83c2)) (q (w 0x400480350076 0x8bc047806e806b 0x22d404581d70262 0x9d41ae89f90452) (w 0x6944a383b70392 0x6ec18f800709ee 0xc022801d0012 0x47c0e187608077)))) (q (q (q (w 0x12c43a0860f027a 0x1e544f988f3009a 0x1a01fc00902be 0x83c04f404191e6) (w 0x269c04889b30172 0xec01f89ab1352 0x28ec022812b003a 0xfe00080350012)) (q (w 0x55c46081cf11a9 0x11e00e8009027e 0x11c01f803b141d 0xee0008035008a) (w 0xd841a980e70875 0x6944d088b507be 0x6ec18f817b09ee 0xfe020801d0012))) (q (q (w 0x199c00e837b0021 0xec01a803f0082 0x11e09481488023 0x49402c88250201) (w 0x11c24181950006 0x120c0ca819b034e 0xde400e837b04c2 0x10400886670012)) (q (w 0x401d8035007e 0xd61bd847c8023 0x740ab8009024d 0x55c09f88d50077) (w 0x460008011003a 0xc6c2a187d3026d 0x74004821b036e 0xd74117403f8006))))) (q (q (q (q (w 0x244798289020a 0x12cc3bd802e808f 0x65c104811109ca 0xd4c0e184830ae2) (w 0x17c0348137057e 0x27e43e9827907c2 0x11c0bd88b507de 0x240228a3b007e)) (q (w 0x440958003003a 0xb1c38c8046805f 0xbe004802f06f6 0x743e9800f0345) (w 0x15dc4a08030801f 0x161401fc72103f6 0xb24007804506f6 0xe340a980a30176))) (q (q (w 0xc00e802f123a 0x1f4c191402f8256 0x740048283009b 0x2a4c01c404f8006) (w 0x26413480d309ca 0x15c421d83250412 0x95c0e180bb0372 0x1f4c02f806902ca)) (q (w 0x94c027804713f2 0xc00e80451476 0x13e004802f0506 0x72028c02f0325) (w 0x1d5a026c003009a 0x95c0e180bb01c6 0x11c3e9803302ca 0x13c0288125009a)))) (q (q (q (w 0xbc1418003003a 0x200c01f40338012 0xb2400780150b0a 0x54c05180bb0f66) (w 0xcc09f891d071a 0x74004802f0506 0x190a007c12b0006 0x163200ac0b90086)) (q (w 0xe4c276873709aa 0x12404d81030492 0x5401f83610592 0x3c09580090006) (w 0xbe0fd80450e42 0x175c0e9833b01c9 0xc0418340338bda 0xfc002815506ba))) (q (q (w 0x740198015005e 0x11c390800f0256 0x1141bd82c70e32 0x162c281fb0012) (w 0xe52017c0b50039 0xa41a8838f0046 0x3c00e802f008e 0x1f1201fc0110012)) (q (w 0x11c014801d0046 0x44007803f005e 0x207c1fd869c8047 0x20ec12085c68053) (w 0x2400a810900ee 0x1d54298849d0256 0xefc4cc403f8a4a 0xfc2f685d70bce)))))) (q (q (q (q (q (w 0xfe09585290dea 0xf641eb809306c5 0x1a72021c00904ae 0xbd41fc830b03b2) (w 0xccc018801914e2 0xd8c043808d00de 0xd9400482570006 0x12dc3a786f50052)) (q (w 0x29e200cc05f021a 0xf5406b822f0f72 0x4ac00a8019057e 0x2451d803f04ae) (w 0x28fc019401980be 0x10c45581a70032 0x91c1f681c7054a 0xa41b281230906))) (q (q (w 0x4ec232812b007e 0x1446083790fa6 0x98c0048a3b003a 0x3c01780230282) (w 0x342f140198022 0x3c09580190cbe 0x1a741df83b4801b 0x8d406840198d2e)) (q (w 0x17c0d4807902d2 0xd420d801901ae 0xdc00e80090566 0xa615f8003024a) (w 0x2423b83d50349 0xcc00a80288063 0x44095801905e6 0xc401a841b0492)))) (q (q (q (w 0x49407f825706c6 0x1f4c09d80e30136 0x14460800906f2 0x5041bd8003003a) (w 0x66006800f0046 0x5b438287090841 0x4ac00c8a4d1446 0xd420d82bf0022)) (q (w 0x3fc12b83630062 0x4ec071809b024a 0x230400483790fa6 0xdec001801d000a) (w 0x3400780230282 0x1dec43382ec8033 0x156c00a829b0e8e 0x1aec32387690dde))) (q (q (w 0x60c2f186b50d22 0xc401a841b0032 0x26c07f8363057e 0x341bd812501c6) (w 0x23043e9813b04ae 0x7400280230282 0xde4008812b0006 0x6a002c009001e)) (q (w 0x17fc32d869d0676 0x116c335400d8d26 0x147c12084528033 0x7400c820f0026) (w 0x4ac00680630256 0x2400a806100c6 0x1400780110256 0x31a006c0050072))))) (q (q (q (q (w 0x14031800d08b6 0xb0a002c0050042 0xe041a5827f07da 0x24001823d0632) (w 0x89c1128046801b 0x36001802f001a 0xeaa002c0010009 0xbcc1df801f0216)) (q (w 0x26a44d389b10676 0x14138812b0012 0x1540028a0f0022 0x147c1204005800a) (w 0x4002400f8026 0xa341af837c8003 0x1600481370722 0x1405d80eb040d))) (q (q (w 0x240e08a171142 0x1a002c003003a 0x6ec01d823b053e 0x1632003c01d0012) (w 0xcec344800b021e 0x46002803d003a 0x25b43e1816b02e9 0x8dc0fc81ad007a)) (q (w 0x127a00ac009002e 0x147c00a832f0526 0x25b422c801300c6 0x742be858d0b12) (w 0x440038005007a 0x1a439740158002 0x43a00cc641021e 0x72a005c6890016)))) (q (q (q (w 0x24087806900ce 0x9cc3e0849e8037 0x64005801b04f2 0x1400e8011002a) (w 0x240038017038a 0x642be40118002 0x5c0e280110172 0x1401e801d0012)) (q (w 0x15da008c001000e 0x177400ac0170036 0x4003801d0022 0x5c00d85848023) (w 0x1c0088679003f 0x3e2003c001003a 0x46002801d0012 0x1a448881cb1145))) (q (q (w 0x240bc84390f52 0x440664021803a 0x1e0008009000e 0x7412087510055) (w 0x6e2008c005007a 0x5bc404859906be 0x8e00e81850012 0x61400c80eb0095)) (q (w 0x142be801d0012 0x230429b82d68033 0x64138829f0782 0x24320857d0042) (w 0x1c0008005003a 0x163400885868033 0x17c12483308023 0x6c087800b047e))))))))) (q (q (q (q (w 0x7405781850022 0xf400c80b9000e 0x3a008c001000a 0x2e42c6858712da) (w 0x1f040074029807a 0xa4005801b0cfa 0x6405c8011002e 0x14003803d003a)) (q (w 0x42c221400b8002 0x9c428f8565065a 0xcec05c81190026 0x2c34e86430f72) (w 0x1c01e801d0012 0x1352005c001000a 0x2f42768737147e 0x54002803d003a))) (q (q (w 0x2c2ee85ed03a6 0x2e0008005003a 0x1da44688027003d 0x2c33c85e30c8e) (w 0x2e0008005003a 0x12cc292835714e1 0xc00e8009069a 0xf400c800b000e)) (q (w 0x240668001000a 0xd5c001400f8016 0x1c00080050012 0xa640a840118016) (w 0x1494008832f070a 0x12dc259820b0e9e 0x341a6811900c6 0x17fc349800b003a)))) (q (q (q (w 0x190c05c80070d2e 0x4002803d001e 0x360058009019a 0x1dec04083710a01) (w 0xe2440085250166 0x174400483d1147e 0xf448985e70bae 0xd5c06685df000a)) (q (w 0x1c0048003001a 0xe0058001000a 0xccc01180b50521 0x191c14d822300da) (w 0xc2f186b50d22 0x7400480070016 0xe0008005007a 0x20c51a845900c5))) (q (q (w 0x1040ab88c10ee6 0xb40fb87210042 0x240018a3b01d2 0x2002c01d0002) (w 0x1e001801d004a 0x3c412b8271045d 0x230429b81150396 0xb40028007124e)) (q (w 0x1c840fb80e90042 0x2400080031476 0x3a 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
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
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2936 := (m.lowC 56 0 [57, 58, 48, 40, 24] (by decide))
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
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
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
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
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
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h24 h32 h56 h59 h61 h95 h109 h111 h125
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u88 := (R u24 Z1182 24)
  have u23 := (R u56 (R u32 (R u24 Z1191 24) 32) 56)
  have u22 := (R u56 (R u32 (R u24 Z1197 24) 32) 56)
  have u20 := (R u56 (R u32 (R u24 Z1200 24) 32) 56)
  have u8 := (R u56 (R u32 (R u24 Z1202 24) 32) 56)
  have u96 := (R u32 Z1606 32)
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u47 := (R u111 Z2382 111)
  have u120 := (R u56 Z2859 56)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u55 := (R u63 (R u61 Z3238 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u128 := (R u127 (R u111 Z3251 111) 127)
  have u123 := (R u127 (R u111 Z3258 111) 127)
  have u119 := (R u127 (R u111 Z3260 111) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u112 := (R u127 (R u111 (R u109 Z2411 109) 111) 127)
  have u107 := (R u127 (R u111 (R u109 Z2420 109) 111) 127)
  have u103 := (R u127 (R u111 (R u109 Z2422 109) 111) 127)
  have u79 := (R u127 (R u111 (R u109 Z2424 109) 111) 127)
  have good : Claims4 f s2082321 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R Z1389 u95 95) u123 123),(R u61 Z2918 61),(R Z3994 u103 103)⟩,⟨(R u1 Z421 1),(R u98 Z1731 98),(R (R Z3226 u125 125) u128 128),Z4094⟩,⟨Z721,(R Z2089 u45 45),Z3661,Z721⟩,⟨Z1059,Z2448,(R (R Z3906 u8 8) u103 103),Z1059⟩⟩,⟨⟨(R u1 Z101 1),Z1429,Z2978,(R Z4017 u23 23)⟩,⟨(R Z510 u66 66),Z1782,Z3388,(R (R Z4115 u107 107) u112 112)⟩,⟨(R u32 Z793 32),(R u98 Z2158 98),Z3745,(R u32 Z793 32)⟩,⟨(R (R Z1176 u88 88) u95 95),(R u98 (R u82 Z2586 82) 98),Z3927,(R (R Z1176 u88 88) u95 95)⟩⟩,⟨⟨(R u1 Z205 1),(R (R Z1496 u95 95) u125 125),(R (R Z3093 u59 59) u64 64),Z4037⟩,⟨(R (R Z564 u79 79) u107 107),Z1868,Z3493,Z4142⟩,⟨(R u82 Z907 82),Z2233,Z3799,(R u82 Z907 82)⟩,⟨Z1274,(R u56 Z2653 56),(R Z3950 u107 107),Z1274⟩⟩,⟨⟨Z315,Z1546,(R u63 (R u61 Z3139 61) 63),Z4057⟩,⟨Z650,(R u98 Z1948 98),Z3591,Z4165⟩,⟨Z962,(R u111 (R u109 Z2317 109) 111),Z3862,Z962⟩,⟨(R u82 Z1319 82),(R (R Z2750 u119 119) u125 125),(R (R Z3970 u79 79) u107 107),(R u82 Z1319 82)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1394,(R Z2936 u59 59),(R Z4000 u112 112)⟩,⟨(R u65 Z440 65),(R u98 Z1737 98),Z3317,Z4100⟩,⟨(R (R Z747 u31 31) u47 47),Z2117,Z3680,(R (R Z747 u31 31) u47 47)⟩,⟨Z1069,(R (R Z2460 u47 47) u64 64),(R Z3913 u8 8),Z1069⟩⟩,⟨⟨(R u65 Z126 65),(R Z1442 u96 96),Z2995,(R (R Z4022 u23 23) u103 103)⟩,⟨Z518,(R u34 Z1811 34),Z3439,(R Z4119 u107 107)⟩,⟨(R u18 (R u1 Z833 1) 18),Z2179,Z3760,(R u18 (R u1 Z833 1) 18)⟩,⟨(R (R (R Z1180 u88 88) u95 95) u119 119),(R (R Z2615 u55 55) u59 59),Z3933,(R (R (R Z1180 u88 88) u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z227 65),Z1500,Z3113,Z4042⟩,⟨Z612,(R u109 Z1898 109),Z3500,Z4148⟩,⟨(R u82 Z914 82),Z2265,Z3829,(R u82 Z914 82)⟩,⟨Z1283,Z2683,Z3956,Z1283⟩⟩,⟨⟨Z332,(R (R u32 (R Z1629 u31 31) 32) u64 64),(R u61 Z3184 61),Z4062⟩,⟨(R u109 Z654 109),(R (R Z1982 u47 47) u55 55),Z3616,(R u109 Z654 109)⟩,⟨(R u82 Z998 82),Z2342,Z3868,(R u82 Z998 82)⟩,⟨(R u82 Z1329 82),(R u56 Z2767 56),(R Z3976 u79 79),(R u82 Z1329 82)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1404,Z2958,Z4007⟩,⟨(R u65 Z447 65),(R u98 (R Z1745 u66 66) 98),Z3325,(R (R Z4105 u103 103) u112 112)⟩,⟨Z778,(R u34 Z2131 34),Z3688,Z778⟩,⟨Z1075,Z2537,Z3918,Z1075⟩⟩,⟨⟨(R u65 Z130 65),(R u61 Z1457 61),Z3003,(R Z4027 u23 23)⟩,⟨Z525,(R u98 Z1828 98),Z3458,(R Z4133 u112 112)⟩,⟨(R u82 (R u65 Z859 65) 82),(R (R Z2196 u47 47) u59 59),Z3764,(R u82 (R u65 Z859 65) 82)⟩,⟨Z1248,Z2624,Z3938,Z1248⟩⟩,⟨⟨(R u65 Z237 65),(R u32 Z1512 32),(R (R Z3120 u123 123) u128 128),Z4047⟩,⟨Z617,(R u34 Z1911 34),Z3559,Z4152⟩,⟨(R (R Z940 u20 20) u23 23),(R u111 (R u109 Z2303 109) 111),Z3833,(R (R Z940 u20 20) u23 23)⟩,⟨Z1288,Z2700,(R Z3961 u79 79),Z1288⟩⟩,⟨⟨(R Z400 u88 88),(R u34 (R u1 Z1669 1) 34),Z3196,(R Z4080 u103 103)⟩,⟨Z671,Z2016,Z3620,Z671⟩,⟨(R u82 Z1012 82),(R Z2354 u45 45),Z3881,(R u82 Z1012 82)⟩,⟨(R (R Z1363 u31 31) u59 59),Z2789,(R Z3981 u23 23),(R (R Z1363 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u32 Z1413 32),(R (R Z2964 u123 123) u125 125),Z4013⟩,⟨Z455,Z1754,Z3335,(R Z4109 u103 103)⟩,⟨Z784,(R u98 Z2148 98),Z3719,Z784⟩,⟨(R u82 Z1120 82),(R u34 (R u18 Z2557 18) 34),(R Z3922 u23 23),(R u82 Z1120 82)⟩⟩,⟨⟨Z185,Z1479,Z3016,(R Z4032 u23 23)⟩,⟨Z531,(R u98 Z1839 98),Z3464,(R Z4138 u112 112)⟩,⟨(R (R (R u18 (R Z900 u2 2) 18) u20 20) u22 22),Z2228,Z3784,(R (R (R u18 (R Z900 u2 2) 18) u20 20) u22 22)⟩,⟨Z1265,(R (R Z2645 u119 119) u123 123),(R Z3943 u23 23),Z1265⟩⟩,⟨⟨Z287,Z1534,(R u63 (R u61 Z3126 61) 63),Z4052⟩,⟨Z621,(R u98 Z1936 98),Z3575,Z4157⟩,⟨Z951,(R u109 Z2309 109),Z3854,Z951⟩,⟨(R u18 Z1303 18),Z2736,(R Z3965 u79 79),(R u18 Z1303 18)⟩⟩,⟨⟨(R Z404 u88 88),(R u98 (R u65 Z1695 65) 98),Z3222,(R Z4086 u112 112)⟩,⟨Z695,Z2064,Z3637,Z695⟩,⟨Z1051,(R u109 Z2364 109),(R Z3898 u8 8),Z1051⟩,⟨Z1369,(R u56 (R u24 Z2878 24) 56),Z3985,Z1369⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z1390 u95 95) u123 123),(R u61 Z2919 61),(R Z3995 u107 107)⟩,⟨(R u1 Z423 1),(R u98 Z1732 98),(R (R Z3227 u125 125) u128 128),Z4097⟩,⟨Z722,(R u109 Z2096 109),Z3665,Z722⟩,⟨Z1063,(R (R Z2456 u47 47) u64 64),(R (R Z3907 u8 8) u107 107),Z1063⟩⟩,⟨⟨(R u1 Z104 1),Z1430,Z2990,(R Z4018 u23 23)⟩,⟨Z512,(R (R Z1794 u103 103) u107 107),Z3432,(R Z4116 u107 107)⟩,⟨(R u32 Z796 32),(R u98 Z2160 98),Z3756,(R u32 Z796 32)⟩,⟨(R (R (R Z1177 u88 88) u95 95) u119 119),(R u98 (R u82 Z2587 82) 98),(R Z3928 u103 103),(R (R (R Z1177 u88 88) u95 95) u119 119)⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z1497 u95 95) u125 125),(R (R Z3094 u59 59) u64 64),(R Z4038 u103 103)⟩,⟨Z565,(R Z1877 u45 45),Z3495,Z4143⟩,⟨(R u82 Z909 82),Z2235,Z3813,(R u82 Z909 82)⟩,⟨Z1277,(R Z2671 u20 20),(R Z3952 u112 112),Z1277⟩⟩,⟨⟨Z318,(R Z1547 u96 96),(R u61 (R Z3149 u45 45) 61),Z4058⟩,⟨(R u109 Z651 109),(R u98 Z1950 98),Z3613,Z4166⟩,⟨Z963,(R (R u109 Z2327 109) u125 125),Z3863,Z963⟩,⟨(R u82 Z1322 82),(R Z2751 u125 125),(R (R Z3972 u79 79) u112 112),(R u82 Z1322 82)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u32 Z1395 32),Z2946,Z4004⟩,⟨(R u65 Z441 65),(R u98 Z1739 98),Z3318,Z4101⟩,⟨(R (R Z748 u31 31) u47 47),(R u34 Z2122 34),Z3683,(R (R Z748 u31 31) u47 47)⟩,⟨Z1070,Z2488,(R Z3915 u8 8),Z1070⟩⟩,⟨⟨(R u65 Z127 65),(R Z1446 u96 96),Z2997,(R (R Z4023 u23 23) u107 107)⟩,⟨Z519,(R u34 Z1813 34),Z3445,(R Z4121 u107 107)⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R Z2191 u47 47) u59 59),Z3761,(R u18 (R u1 Z836 1) 18)⟩,⟨(R (R Z1181 u95 95) u119 119),(R (R Z2616 u55 55) u59 59),Z3934,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z231 65),(R u32 Z1501 32),Z3117,Z4043⟩,⟨Z614,(R Z1901 u103 103),Z3505,Z4149⟩,⟨(R u82 (R Z916 u66 66) 82),Z2269,Z3830,(R u82 (R Z916 u66 66) 82)⟩,⟨Z1285,Z2693,Z3958,Z1285⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),(R u34 (R u1 Z1663 1) 34),(R u61 Z3185 61),Z4063⟩,⟨(R u109 Z663 109),(R (R Z1983 u47 47) u55 55),Z3617,(R u109 Z663 109)⟩,⟨(R u82 Z999 82),Z2343,Z3871,(R u82 Z999 82)⟩,⟨(R u82 Z1332 82),(R Z2778 u22 22),(R Z3978 u79 79),(R u82 Z1332 82)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u32 Z1406 32),(R (R Z2959 u123 123) u125 125),Z4008⟩,⟨(R u65 Z449 65),Z1746,Z3327,(R Z4106 u103 103)⟩,⟨(R u32 Z780 32),(R u34 Z2134 34),Z3703,(R u32 Z780 32)⟩,⟨(R u82 Z1107 82),Z2538,(R Z3919 u79 79),(R u82 Z1107 82)⟩⟩,⟨⟨Z139,(R u61 Z1466 61),Z3004,(R Z4028 u23 23)⟩,⟨Z528,(R u98 Z1829 98),Z3460,(R Z4134 u112 112)⟩,⟨(R u82 (R u65 Z862 65) 82),Z2223,Z3765,(R u82 (R u65 Z862 65) 82)⟩,⟨Z1260,Z2636,Z3939,Z1260⟩⟩,⟨⟨(R u65 Z238 65),(R u32 Z1516 32),(R Z3121 u123 123),Z4048⟩,⟨Z618,(R u34 Z1916 34),Z3560,Z4153⟩,⟨Z948,(R u111 (R u109 Z2304 109) 111),Z3843,Z948⟩,⟨(R u18 Z1290 18),(R u61 Z2717 61),(R Z3962 u79 79),(R u18 Z1290 18)⟩⟩,⟨⟨Z401,(R u98 (R u65 Z1689 65) 98),(R Z3203 u64 64),(R Z4081 u107 107)⟩,⟨Z677,(R u56 Z2019 56),Z3632,Z677⟩,⟨(R Z1021 u88 88),(R u109 Z2361 109),(R Z3895 u8 8),(R Z1021 u88 88)⟩,⟨(R (R Z1364 u31 31) u59 59),Z2799,(R Z3982 u23 23),(R (R Z1364 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z1423,Z2965,Z4014⟩,⟨Z486,Z1763,Z3337,(R Z4111 u103 103)⟩,⟨(R u32 Z787 32),(R u98 Z2151 98),Z3721,(R u32 Z787 32)⟩,⟨(R u82 Z1121 82),(R u34 (R u18 Z2561 18) 34),Z3923,(R u82 Z1121 82)⟩⟩,⟨⟨Z194,Z1481,Z3017,(R Z4033 u23 23)⟩,⟨Z541,(R u98 Z1840 98),Z3465,(R Z4139 u112 112)⟩,⟨(R u82 Z901 82),Z2229,Z3787,(R u82 Z901 82)⟩,⟨Z1268,(R (R Z2646 u119 119) u123 123),Z3945,Z1268⟩⟩,⟨⟨(R Z296 u66 66),Z1535,(R u63 (R u61 Z3128 61) 63),(R Z4053 u103 103)⟩,⟨Z630,(R u98 Z1937 98),Z3578,Z4159⟩,⟨Z952,(R u109 Z2311 109),Z3858,Z952⟩,⟨(R u18 Z1305 18),Z2745,(R Z3967 u79 79),(R u18 Z1305 18)⟩⟩,⟨⟨Z406,(R u34 Z1723 34),Z3223,Z4090⟩,⟨Z710,Z2067,Z3639,Z710⟩,⟨Z1053,(R u109 Z2365 109),(R (R Z3900 u8 8) u23 23),Z1053⟩,⟨Z1370,(R (R u56 (R Z2880 u55 55) 56) u64 64),Z3986,Z1370⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z1392 u95 95) u123 123),Z2922,(R Z3996 u107 107)⟩,⟨(R u1 Z424 1),(R u98 Z1735 98),(R Z3228 u125 125),Z4098⟩,⟨Z723,(R u109 Z2109 109),Z3668,Z723⟩,⟨Z1064,(R (R Z2458 u47 47) u64 64),(R (R Z3909 u8 8) u112 112),Z1064⟩⟩,⟨⟨(R u65 Z118 65),Z1436,Z2992,(R Z4020 u23 23)⟩,⟨Z513,Z1799,Z3434,(R Z4117 u107 107)⟩,⟨Z814,(R u98 Z2163 98),Z3758,Z814⟩,⟨(R (R Z1178 u88 88) u119 119),Z2594,(R Z3929 u107 107),(R (R Z1178 u88 88) u119 119)⟩⟩,⟨⟨(R u1 Z212 1),(R Z1498 u125 125),(R (R Z3096 u59 59) u64 64),(R Z4039 u107 107)⟩,⟨Z588,(R u109 Z1886 109),Z3496,Z4144⟩,⟨(R u82 Z910 82),Z2240,Z3823,(R u82 Z910 82)⟩,⟨Z1280,Z2681,Z3954,Z1280⟩⟩,⟨⟨(R (R Z321 u8 8) u23 23),(R Z1552 u96 96),Z3177,Z4059⟩,⟨Z652,Z1965,Z3614,Z4167⟩,⟨Z964,Z2329,Z3864,Z964⟩,⟨(R u82 Z1323 82),(R (R Z2752 u119 119) u125 125),(R Z3974 u79 79),(R u82 Z1323 82)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u32 Z1400 32),Z2947,Z4005⟩,⟨(R u65 Z443 65),(R u98 Z1740 98),Z3321,Z4102⟩,⟨(R (R Z749 u31 31) u47 47),(R u34 Z2125 34),Z3684,(R (R Z749 u31 31) u47 47)⟩,⟨Z1072,Z2513,(R Z3916 u8 8),Z1072⟩⟩,⟨⟨(R u65 Z128 65),Z1447,Z2998,(R (R Z4025 u23 23) u112 112)⟩,⟨Z522,(R u98 Z1826 98),Z3449,(R Z4122 u107 107)⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R Z2193 u47 47) u59 59),Z3762,(R u18 (R u1 Z838 1) 18)⟩,⟨Z1235,(R (R Z2619 u55 55) u59 59),Z3935,Z1235⟩⟩,⟨⟨(R u65 Z232 65),(R u32 Z1503 32),(R (R Z3118 u123 123) u128 128),Z4044⟩,⟨Z615,Z1905,Z3506,Z4150⟩,⟨Z917,(R (R Z2270 u107 107) u112 112),Z3831,Z917⟩,⟨Z1286,(R Z2696 u120 120),Z3959,Z1286⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R u34 (R u1 Z1666 1) 34),(R u61 Z3187 61),Z4064⟩,⟨(R u109 Z664 109),(R (R Z1984 u47 47) u55 55),Z3618,(R u109 Z664 109)⟩,⟨(R u82 Z1000 82),Z2344,Z3874,(R u82 Z1000 82)⟩,⟨(R u82 Z1334 82),Z2787,(R Z3979 u79 79),(R u82 Z1334 82)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R u32 Z1407 32),(R (R Z2960 u123 123) u125 125),Z4011⟩,⟨(R u65 Z450 65),Z1751,Z3328,(R Z4107 u103 103)⟩,⟨Z781,(R u34 Z2137 34),Z3706,Z781⟩,⟨(R u82 Z1109 82),Z2539,Z3920,(R u82 Z1109 82)⟩⟩,⟨⟨Z172,(R Z1468 u31 31),Z3013,(R Z4029 u23 23)⟩,⟨Z529,(R u98 Z1836 98),Z3462,(R Z4135 u112 112)⟩,⟨(R u82 (R u65 Z864 65) 82),Z2224,Z3773,(R u82 (R u65 Z864 65) 82)⟩,⟨Z1262,(R (R Z2641 u119 119) u123 123),(R Z3940 u79 79),Z1262⟩⟩,⟨⟨(R u65 Z239 65),Z1532,(R (R Z3122 u123 123) u128 128),Z4049⟩,⟨Z619,(R u34 Z1922 34),Z3561,Z4155⟩,⟨Z949,(R u111 (R u109 Z2306 109) 111),Z3848,Z949⟩,⟨(R u18 Z1293 18),Z2732,(R (R Z3963 u23 23) u79 79),(R u18 Z1293 18)⟩⟩,⟨⟨(R Z402 u88 88),(R u98 (R u65 Z1692 65) 98),Z3220,(R Z4082 u107 107)⟩,⟨Z678,(R u56 Z2025 56),Z3633,Z678⟩,⟨Z1023,(R u109 Z2362 109),(R Z3896 u8 8),Z1023⟩,⟨(R (R Z1366 u31 31) u59 59),(R Z2802 u120 120),Z3983,(R (R Z1366 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1424,Z2966,Z4015⟩,⟨Z497,Z1764,Z3339,(R Z4112 u103 103)⟩,⟨(R u32 Z789 32),(R u98 Z2154 98),Z3722,(R u32 Z789 32)⟩,⟨(R Z1126 u88 88),(R u98 (R u82 Z2577 82) 98),Z3924,(R Z1126 u88 88)⟩⟩,⟨⟨(R u1 Z195 1),Z1490,Z3071,Z4034⟩,⟨Z546,(R u98 Z1841 98),Z3467,(R Z4140 u112 112)⟩,⟨(R u82 Z902 82),Z2230,Z3789,(R u82 Z902 82)⟩,⟨Z1271,Z2647,Z3948,Z1271⟩⟩,⟨⟨(R Z298 u66 66),Z1536,(R u63 (R u61 Z3135 61) 63),(R Z4054 u107 107)⟩,⟨Z632,(R u98 Z1938 98),Z3579,Z4160⟩,⟨Z960,(R u111 (R u109 Z2313 109) 111),Z3860,Z960⟩,⟨(R u18 Z1306 18),(R (R Z2747 u119 119) u125 125),(R Z3968 u79 79),(R u18 Z1306 18)⟩⟩,⟨⟨(R u1 Z411 1),(R u34 (R Z1729 u2 2) 34),(R (R Z3224 u125 125) u128 128),Z4092⟩,⟨Z719,Z2068,Z3641,Z719⟩,⟨Z1057,(R Z2381 u112 112),(R Z3901 u8 8),Z1057⟩,⟨Z1375,Z2912,Z3992,Z1375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z1393 u95 95) u123 123),(R u61 Z2931 61),(R Z3999 u112 112)⟩,⟨(R u65 Z437 65),(R u98 Z1736 98),(R Z3229 u128 128),Z4099⟩,⟨Z735,(R Z2114 u107 107),Z3670,Z735⟩,⟨Z1065,(R (R Z2459 u47 47) u64 64),(R Z3912 u8 8),Z1065⟩⟩,⟨⟨(R u65 Z125 65),Z1440,Z2994,(R Z4021 u23 23)⟩,⟨Z516,(R u34 Z1800 34),Z3437,(R Z4118 u107 107)⟩,⟨(R (R (R Z827 u79 79) u96 96) u112 112),Z2166,Z3759,(R (R (R Z827 u79 79) u96 96) u112 112)⟩,⟨(R (R (R Z1179 u88 88) u95 95) u119 119),Z2604,(R Z3931 u112 112),(R (R (R Z1179 u88 88) u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z1499 u95 95) u125 125),Z3111,(R Z4041 u112 112)⟩,⟨Z590,(R u109 Z1887 109),Z3498,Z4147⟩,⟨(R u82 Z912 82),Z2242,Z3826,(R u82 Z912 82)⟩,⟨Z1282,Z2682,Z3955,Z1282⟩⟩,⟨⟨Z329,(R u32 (R u24 Z1617 24) 32),(R u61 Z3183 61),Z4060⟩,⟨(R u109 Z653 109),(R (R Z1979 u47 47) u55 55),Z3615,(R u109 Z653 109)⟩,⟨Z967,Z2341,Z3866,Z967⟩,⟨(R u82 Z1325 82),Z2753,(R Z3975 u79 79),(R u82 Z1325 82)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u32 Z1401 32),Z2948,Z4006⟩,⟨(R u65 Z446 65),(R u98 Z1742 98),Z3324,(R (R Z4103 u103 103) u107 107)⟩,⟨Z777,(R u34 Z2128 34),Z3686,Z777⟩,⟨Z1074,Z2525,(R Z3917 u8 8),Z1074⟩⟩,⟨⟨(R u65 Z129 65),(R u61 Z1454 61),Z3001,(R Z4026 u23 23)⟩,⟨Z524,(R u98 Z1827 98),Z3452,(R Z4123 u107 107)⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R Z2195 u47 47) u59 59),Z3763,(R u18 (R u1 Z840 1) 18)⟩,⟨Z1236,(R (R Z2620 u55 55) u59 59),Z3937,Z1236⟩⟩,⟨⟨(R u65 Z233 65),(R u32 Z1504 32),(R (R Z3119 u123 123) u128 128),Z4045⟩,⟨Z616,(R u34 Z1910 34),Z3524,Z4151⟩,⟨(R (R Z938 u20 20) u23 23),(R (R Z2271 u107 107) u112 112),Z3832,(R (R Z938 u20 20) u23 23)⟩,⟨Z1287,(R Z2699 u120 120),Z3960,Z1287⟩⟩,⟨⟨Z384,(R u34 (R u1 Z1668 1) 34),Z3194,(R Z4079 u103 103)⟩,⟨(R Z665 u79 79),(R u56 Z2014 56),Z3619,(R Z665 u79 79)⟩,⟨(R u82 Z1011 82),Z2345,Z3875,(R u82 Z1011 82)⟩,⟨Z1341,Z2788,(R Z3980 u79 79),Z1341⟩⟩⟩,⟨⟨⟨Z88,Z1410,(R (R Z2961 u123 123) u125 125),Z4012⟩,⟨(R u65 Z452 65),Z1752,Z3333,(R Z4108 u103 103)⟩,⟨(R u32 Z783 32),(R u98 Z2145 98),Z3716,(R u32 Z783 32)⟩,⟨(R u82 Z1119 82),(R u34 (R u18 Z2551 18) 34),Z3921,(R u82 Z1119 82)⟩⟩,⟨⟨Z184,Z1478,Z3015,(R Z4031 u23 23)⟩,⟨Z530,(R u98 Z1837 98),Z3463,(R Z4136 u112 112)⟩,⟨(R u82 (R u65 Z866 65) 82),Z2226,Z3774,(R u82 (R u65 Z866 65) 82)⟩,⟨Z1264,(R (R Z2642 u119 119) u123 123),Z3942,Z1264⟩⟩,⟨⟨Z275,Z1533,(R u63 (R u61 Z3125 61) 63),Z4051⟩,⟨Z620,(R u98 Z1932 98),Z3572,Z4156⟩,⟨Z950,(R u109 Z2307 109),Z3849,Z950⟩,⟨(R u18 Z1297 18),Z2733,(R Z3964 u79 79),(R u18 Z1297 18)⟩⟩,⟨⟨(R Z403 u88 88),(R u98 (R u65 Z1694 65) 98),Z3221,(R Z4085 u112 112)⟩,⟨Z681,(R u56 Z2028 56),Z3635,Z681⟩,⟨(R (R Z1046 u22 22) u23 23),(R u109 Z2363 109),(R (R Z3897 u8 8) u79 79),(R (R Z1046 u22 22) u23 23)⟩,⟨(R (R Z1367 u31 31) u59 59),(R Z2805 u120 120),Z3984,(R (R Z1367 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1428,Z2977,Z4016⟩,⟨Z498,Z1770,Z3341,(R Z4113 u103 103)⟩,⟨Z790,(R u98 Z2157 98),Z3724,Z790⟩,⟨Z1167,(R u98 (R u82 Z2583 82) 98),Z3926,Z1167⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z1495 u95 95) u125 125),(R (R Z3092 u59 59) u64 64),Z4036⟩,⟨(R (R Z560 u79 79) u107 107),Z1852,Z3488,Z4141⟩,⟨(R u82 Z906 82),Z2231,Z3791,(R u82 Z906 82)⟩,⟨Z1273,(R u56 Z2652 56),(R Z3949 u103 103),Z1273⟩⟩,⟨⟨Z300,Z1545,(R u63 (R u61 Z3137 61) 63),(R Z4056 u112 112)⟩,⟨(R Z643 u45 45),(R u98 Z1943 98),Z3589,Z4161⟩,⟨Z961,(R u111 (R u109 Z2315 109) 111),Z3861,Z961⟩,⟨(R u82 Z1316 82),(R (R Z2748 u119 119) u125 125),(R (R Z3969 u79 79) u103 103),(R u82 Z1316 82)⟩⟩,⟨⟨(R u1 Z414 1),(R u98 Z1730 98),(R (R Z3225 u125 125) u128 128),Z4093⟩,⟨Z720,Z2080,Z3642,Z720⟩,⟨Z1058,Z2446,(R Z3902 u8 8),Z1058⟩,⟨Z1381,(R u61 Z2917 61),(R Z3993 u103 103),Z1381⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
