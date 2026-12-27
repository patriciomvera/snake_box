import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2456446 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 10603487262) (lf 155655) (lf 155655)) (lf 53330676293657) (lf 15638012103) (lf 130307900137643)) (node (node (lf 17043571204103) (lf 123157516910646) (lf 17043571204103) (lf 17043571204103)) (lf 3825606697) (lf 114912858316945) (lf 1693419988130136120)) (node (node (lf 47832447000599) (lf 126458467762266) (lf 47832447000599) (lf 47832447000599)) (lf 102816619602099) (lf 53332287348821) (lf 3277117)) (node (lf 102814874558603) (lf 7084382990303170461848) (lf 14832803997) (lf 3375481))) (node (node (node (lf 11208302727) (lf 133051511095326) (lf 11208302727) (lf 11208302727)) (lf 123705863938193) (lf 120410416455883) (lf 1974479)) (node (node (lf 113811198828687) (lf 126456320278586) (lf 113811198828687) (lf 113811198828687)) (lf 129205167038635) (lf 1728595) (lf 16443613405)) (node (node (lf 118209782161559) (lf 16241279077) (lf 118209782161559) (lf 118209782161559)) (lf 7852236853) (lf 136903762043081) (lf 3342667)) (node (lf 1286173) (lf 35738221912093) (lf 1013430876934635680) (lf 102264245534736))) (node (node (node (lf 92919001325703) (lf 15033172003) (lf 92919001325703) (lf 92919001325703)) (lf 1466531) (lf 7315628109) (lf 16175177905)) (node (node (lf 1812127763) (lf 136352327729216) (lf 1812127763) (lf 1812127763)) (lf 11879702699) (lf 981902380739747986) (lf 3449251)) (node (lf 84628054252200188107210760) (lf 101167352135846) (lf 6241869851) (lf 3375457)) (node (lf 10551681742394114621454) (lf 680003) (lf 57731273252903) (lf 11678187544))) (node (node (node (lf 13624270987) (lf 14362722390) (lf 13624270987) (lf 13624270987)) (lf 56628540153895) (lf 1504246261309030414) (lf 2007157)) (node (node (lf 15944596496403) (lf 128656685744206) (lf 15944596496403) (lf 15944596496403)) (lf 132503030849705) (lf 16443482325) (lf 3195173)) (node (lf 7969822190145161560200) (lf 106115288719541) (lf 53332555767837) (lf 3178861)) (node (lf 35736342749213) (lf 113812943986823) (lf 66527500754985) (lf 10940022812)))) (node (node (node (node (lf 1335431) (lf 102265185058846) (lf 1335431) (lf 1335431)) (lf 106113677910173) (lf 14027399305) (lf 1941613)) (node (node (lf 87420906365067) (lf 128655075131446) (lf 87420906365067) (lf 87420906365067)) (lf 11879653543) (lf 123709085573265) (lf 136905641107641)) (node (node (lf 30238650327047) (lf 136354072559706) (lf 30238650327047) (lf 30238650327047)) (lf 102816619585683) (lf 53332287348761) (lf 3473729)) (node (lf 120407194820755) (lf 1531963) (lf 53332555800609) (lf 3506553))) (node (node (node (lf 13355835527) (lf 12214255651) (lf 13355835527) (lf 13355835527)) (lf 123708011454617) (lf 120410282221707) (lf 1925295)) (node (node (lf 82209907429036952849072136) (lf 136351925076026) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 8633859947400709554314) (lf 63228026216531) (lf 1933532)) (node (node (lf 100615985488007) (lf 131956831289446) (lf 100615985488007) (lf 100615985488007)) (lf 12416622741) (lf 136903762026649) (lf 3490127)) (node (lf 121506840682651) (lf 35737953509409) (lf 1053968771944571042) (lf 117657408552976))) (node (node (node (lf 110512261243017) (lf 15704342563) (lf 110512261243017) (lf 110512261243017)) (lf 10773348927599370633250) (lf 13758980237) (lf 1990771)) (node (node (lf 5570256915) (lf 15033172035) (lf 5570256915) (lf 5570256915)) (lf 11745452199) (lf 6241820755) (lf 3178761)) (node (lf 101715631349911) (lf 1515577) (lf 121510733439131) (lf 3514795)) (node (lf 88521357615255) (lf 1679561) (lf 1612345298024710182) (lf 10201096216))) (node (node (node (lf 7453250302387237781643) (lf 1876142) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 96218610196615) (lf 936862535504150670) (lf 136905641320661)) (node (node (lf 99516339626131) (lf 119861129461846) (lf 99516339626131) (lf 99516339626131)) (lf 106114751766673) (lf 48934106488855) (lf 3211559)) (node (lf 32437673631771) (lf 106115288719513) (lf 15101305051) (lf 3285391)) (node (lf 53328528793625) (lf 127008023109831) (lf 136904835915977) (lf 105563585773596)))) (node (node (node (node (lf 89070240874630) (lf 117658348077086) (lf 89070240874630) (lf 89070240874630)) (lf 123705863954585) (lf 8560262142083443769480) (lf 15906726093)) (node (node (lf 96216999387271) (lf 105565599039546) (lf 96216999387271) (lf 96216999387271)) (lf 12416589993) (lf 132506252353737) (lf 136904768684216)) (node (node (lf 87421443301523) (lf 128657893703776) (lf 87421443301523) (lf 87421443301523)) (lf 6863008549520194945170) (lf 66526963769417) (lf 3178821)) (node (lf 120409073868947) (lf 102816351084699) (lf 1585320401054597152) (lf 3244411))) (node (node (node (lf 7305658333200028598407) (lf 12885426211) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 8265006124671624773784) (lf 129207314768011) (lf 1080992568866095278)) (node (node (lf 7674566190327676371080) (lf 119859653066816) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 7315267629) (lf 120410953392339) (lf 3187075)) (node (node (lf 6715326495144419672198) (lf 133056611369066) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 1396146674501828646) (lf 136903761928345) (lf 3342675)) (node (lf 121506572181645) (lf 106115288670369) (lf 860261) (lf 126453501706256))) (node (node (node (lf 1812062219) (lf 16241279011) (lf 1812062219) (lf 1812062219)) (lf 1417385) (lf 15906611405) (lf 134706483716307)) (node (node (lf 12013707411) (lf 16107044931) (lf 12013707411) (lf 12013707411)) (lf 62126769446957) (lf 7852499029) (lf 3522841)) (node (lf 119309428007061) (lf 66524816023607) (lf 120960977617050) (lf 3309923)) (node (lf 720663361889681550) (lf 1876181) (lf 15638257831) (lf 123155503644696))) (node (node (node (lf 95118293082253) (lf 16241770610) (lf 95118293082253) (lf 95118293082253)) (lf 127005875364007) (lf 62128917192783) (lf 16712114389)) (node (node (lf 954862087519248530) (lf 126458199326806) (lf 954862087519248530) (lf 954862087519248530)) (lf 132504104607913) (lf 1540278906820018198) (lf 3277107)) (node (lf 50031738740763) (lf 136901614297241) (lf 14832853197) (lf 3482023)) (node (lf 18143888220177) (lf 1035941177416278150) (lf 8855486620552901755048) (lf 119857237147676)))) (node (node (node (node (lf 2617368583) (lf 15369224222) (lf 2617368583) (lf 2617368583)) (lf 88521223381137) (lf 58829979639883) (lf 15906480301)) (node (node (lf 96217938911371) (lf 119859250413626) (lf 96217938911371) (lf 96217938911371)) (lf 15637749897) (lf 8855446076609906966728) (lf 876635)) (node (node (lf 100615985504407) (lf 15704342629) (lf 100615985504407) (lf 100615985504407)) (lf 4094074931) (lf 119311441764505) (lf 3293509)) (node (lf 8043618172539944263826) (lf 102816283967642) (lf 123709823844560) (lf 86871082516496))) (node (node (node (lf 9740205152083120300038) (lf 14362001443) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 417827) (lf 1679437) (lf 1657386792527921200)) (node (node (lf 7674638256168252833928) (lf 126456722931776) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 15906250925) (lf 133605361377491) (lf 3285391)) (node (node (lf 7896026205551422750854) (lf 136355683172466) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 101717107957927) (lf 9150593986187708924056) (lf 3490135)) (node (lf 990879889489084556) (lf 12953452704) (lf 1908965) (lf 136349106503696))) (node (node (node (lf 11476770955) (lf 12483674170) (lf 11476770955) (lf 11476770955)) (lf 1876141) (lf 44535523139655) (lf 134156727894194)) (node (node (lf 12013756563) (lf 119860592590926) (lf 12013756563) (lf 12013756563)) (lf 106114751783085) (lf 16443416787) (lf 3473695)) (node (lf 7969714099905612644488) (lf 66524816023605) (lf 53332555817045) (lf 3457383)) (node (lf 87421510402190) (lf 56630687948871) (lf 1044962122311188646) (lf 131951596797976))) (node (node (node (lf 918828891648401546) (lf 12214362166) (lf 918828891648401546) (lf 918828891648401546)) (lf 8486285992611741450374) (lf 62128917192777) (lf 2039929)) (node (node (lf 17044108140551) (lf 136353804124246) (lf 17044108140551) (lf 17044108140551)) (lf 8855234388183685070992) (lf 118761685926038) (lf 3424567)) (node (lf 102815008792731) (lf 106115288604825) (lf 123709890928797) (lf 3195253)) (node (lf 53328528777233) (lf 4899528713) (lf 7181459531) (lf 128653330300956))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 10940039198) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 53330676293649) (lf 13490512009) (lf 15772442795)) (node (node (lf 43432789811215) (lf 12214640694) (lf 43432789811215) (lf 43432789811215)) (lf 3288670217) (lf 123709085573321) (lf 1693419987324829752)) (node (node (lf 30238650327059) (lf 128657491050586) (lf 30238650327059) (lf 30238650327059)) (lf 133602945179827) (lf 66526426882133) (lf 3350935)) (node (lf 120407060603019) (lf 9150449853405433594024) (lf 14832738461) (lf 3424633))) (node (node (node (lf 13355786375) (lf 136350046027806) (lf 13355786375) (lf 13355786375)) (lf 123708011454621) (lf 129206509478091) (lf 1974447)) (node (node (lf 1187857) (lf 128655343566906) (lf 1187857) (lf 1187857)) (lf 102816082649227) (lf 50033618231379) (lf 16376496348)) (node (node (lf 100615985488019) (lf 16242221170) (lf 100615985488019) (lf 100615985488019)) (lf 12416622771) (lf 119311441666201) (lf 3359055)) (node (lf 33537051025429) (lf 11658617006051033448476) (lf 1859683) (lf 105562780467216))) (node (node (node (lf 110511187370119) (lf 15033720928) (lf 110511187370119) (lf 110511187370119)) (lf 1859747) (lf 14027432139) (lf 132507057856721)) (node (node (lf 3422740499) (lf 13825065027) (lf 3422740499) (lf 3422740499)) (lf 11879702695) (lf 1089988771796639890) (lf 3482023)) (node (lf 84122774184073) (lf 101167352135830) (lf 6107586587) (lf 3440993)) (node (lf 1288047087694594070) (lf 811075) (lf 1612345848116297798) (lf 100065759117336))) (node (node (node (lf 11476885643) (lf 14631157850) (lf 11476885643) (lf 11476885643)) (lf 10846928731713944436742) (lf 1504245711217672206) (lf 66528305913909)) (node (node (lf 29139004497941) (lf 131955220676686) (lf 29139004497941) (lf 29139004497941)) (lf 106114751783057) (lf 14832803989) (lf 3260709)) (node (lf 1269787) (lf 101717107974297) (lf 53332555702301) (lf 3244397)) (node (lf 53328528793629) (lf 127008023060679) (lf 66528037642281) (lf 11678220316)))) (node (node (node (node (lf 1204363) (lf 105563719991326) (lf 1204363) (lf 1204363)) (lf 123705863954589) (lf 15638143177) (lf 13429720636300764741676)) (node (node (lf 96216999387275) (lf 131953610063926) (lf 96216999387275) (lf 96216999387275)) (lf 12416524455) (lf 132506252353741) (lf 136905574121688)) (node (node (lf 47830836371463) (lf 15033213024) (lf 47830836371463) (lf 47830836371463)) (lf 133603213631667) (lf 66526426882121) (lf 3506497)) (node (lf 102815008776331) (lf 4094124083) (lf 1585320401323098192) (lf 3539321))) (node (node (node (lf 11208417415) (lf 12215148598) (lf 11208417415) (lf 11208417415)) (lf 123708011454609) (lf 129206375243915) (lf 1892559)) (node (node (lf 97316511015053) (lf 12885450816) (lf 97316511015053) (lf 97316511015053)) (lf 8633913990596238000266) (lf 50033618214931) (lf 16376496348)) (node (node (lf 118208171532423) (lf 133056342933606) (lf 118208171532423) (lf 118208171532423)) (lf 16443187381) (lf 136904298930377) (lf 3539279)) (node (lf 86322065875085) (lf 1441187618913452064) (lf 1089997568963535010) (lf 119856431841296))) (node (node (node (lf 900812294115631238) (lf 15704809578) (lf 900812294115631238) (lf 900812294115631238)) (lf 1384611) (lf 14832771277) (lf 7852679267)) (node (node (lf 5570453523) (lf 1876035) (lf 5570453523) (lf 5570453523)) (lf 11745452175) (lf 7852433491) (lf 3457297)) (node (lf 119307817394327) (lf 66524279136309) (lf 121510733373595) (lf 3539297)) (node (lf 88521357615247) (lf 1745097) (lf 15638257891) (lf 113259898847256))) (node (node (node (lf 86321394720907) (lf 15436464230) (lf 86321394720907) (lf 86321394720907)) (lf 100616656707719) (lf 1712209) (lf 136905641320629)) (node (node (lf 99516339658901) (lf 123159664394326) (lf 99516339658901) (lf 99516339658901)) (lf 132504104607917) (lf 1540279456911474758) (lf 3309863)) (node (lf 50029859676187) (lf 136902151184567) (lf 123709890977949) (lf 3375473)) (node (lf 35736342749201) (lf 118211393151111) (lf 136904835915945) (lf 10469531676)))) (node (node (node (node (lf 1105927) (lf 119857371365406) (lf 1105927) (lf 1105927)) (lf 106113677910161) (lf 1663051) (lf 15906726061)) (node (node (lf 113809185431687) (lf 12482797626) (lf 113809185431687) (lf 113809185431687)) (lf 15637815465) (lf 123709085524113) (lf 942187)) (node (node (lf 100615582834835) (lf 131956428636256) (lf 100615582834835) (lf 100615582834835)) (lf 8929043885775664726162) (lf 66526963769369) (lf 3195205)) (node (lf 120409073868939) (lf 12550815914) (lf 12986944727638820388896) (lf 3383707))) (node (node (node (lf 1122313) (lf 12886237248) (lf 1122313) (lf 1122313)) (lf 8265006124671624773776) (lf 981897982156300426) (lf 1974385)) (node (node (lf 7674638247921714299016) (lf 123158187999296) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 11879686315) (lf 133605092925651) (lf 3195139)) (node (node (lf 7896026205551489900690) (lf 136355146301546) (lf 7896026205551489900690) (lf 7896026205551489900690)) (lf 1396146674501828630) (lf 9150593986187843240136) (lf 3359063)) (node (lf 720662262378037388) (lf 106115221553312) (lf 893029) (lf 128652524994576))) (node (node (node (lf 5033287691) (lf 16241680498) (lf 5033287691) (lf 5033287691)) (lf 1482921) (lf 14832738445) (lf 134706483716275)) (node (node (lf 10403111059) (lf 16241279043) (lf 10403111059) (lf 10403111059)) (lf 35737416572945) (lf 7852433429) (lf 3244315)) (node (lf 101715631349897) (lf 66524279136297) (lf 120960977551514) (lf 3342691)) (node (lf 87971601793174) (lf 125358554317000) (lf 15504007367) (lf 15369175064))) (node (node (node (lf 112710479126669) (lf 16644423800) (lf 112710479126669) (lf 112710479126669)) (lf 127005338427527) (lf 53331750412305) (lf 16712114357)) (node (node (lf 1237015) (lf 128657222615126) (lf 1237015) (lf 1237015)) (lf 132503030800529) (lf 119311441748119) (lf 3309875)) (node (lf 85232590957988797898440714) (lf 106115288703129) (lf 121510733389981) (lf 3506545)) (node (lf 35736342732825) (lf 1646665) (lf 1925227) (lf 123155772080156)))) (node (node (node (node (lf 4764852231) (lf 126454441230366) (lf 4764852231) (lf 4764852231)) (lf 106113677893785) (lf 50033081278475) (lf 8855504637150434525356)) (node (node (lf 113810124955787) (lf 123157785346106) (lf 113810124955787) (lf 113810124955787)) (lf 8560118009301034123400) (lf 8855378520966094717072) (lf 876603)) (node (node (lf 118208171548823) (lf 15705350250) (lf 118208171548823) (lf 118208171548823)) (lf 7852171315) (lf 123709622509769) (lf 3342661)) (node (lf 8043618172539944263818) (lf 35738222026805) (lf 123709823844512) (lf 10939924496))) (node (node (node (lf 84122371432583) (lf 14362632278) (lf 84122371432583) (lf 84122371432583)) (lf 811043) (lf 6241755211) (lf 1657386792527724592)) (node (node (lf 1204243) (lf 128655746220096) (lf 1204243) (lf 1204243)) (lf 15906218125) (lf 120410953375891) (lf 3293443)) (node (lf 1253401) (lf 101717107957911) (lf 1794139) (lf 3539287)) (node (lf 990879889489035404) (lf 106115221553312) (lf 1941733) (lf 85772107743256))) (node (node (node (lf 13624254603) (lf 12886327360) (lf 13624254603) (lf 13624254603)) (lf 1876149) (lf 44535523106831) (lf 134156727763122)) (node (node (lf 14161240211) (lf 123159127523406) (lf 14161240211) (lf 14161240211)) (lf 97318524526737) (lf 14832836821) (lf 3490079)) (node (lf 7969822190145161576596) (lf 35737953443865) (lf 53332555817037) (lf 3506535)) (node (lf 1318945) (lf 47834057990151) (lf 1908841) (lf 133051108442136))) (node (node (node (lf 918828892453707914) (lf 113261912113206) (lf 918828892453707914) (lf 918828892453707914)) (lf 8486322021408760414342) (lf 53331750363153) (lf 66527500640313)) (node (node (lf 30238650343447) (lf 123159932829786) (lf 30238650343447) (lf 30238650343447)) (lf 1466419) (lf 118761685827734) (lf 3473719)) (node (lf 120407194837147) (lf 136902151184553) (lf 15101305037) (lf 3309941)) (node (lf 53330676293661) (lf 7047094345) (lf 15906726115) (lf 131951865233436))))) (node (node (node (node (node (lf 1138823) (lf 11678236702) (lf 1138823) (lf 1138823)) (lf 88521357631641) (lf 14564335817) (lf 15772246187)) (node (node (lf 43432789794827) (lf 15369420854) (lf 43432789794827) (lf 43432789794827)) (lf 7046832169) (lf 114912858284177) (lf 136905641238745)) (node (node (lf 47830836371475) (lf 131956025983066) (lf 47830836371475) (lf 47830836371475)) (lf 102816485367955) (lf 53332287348809) (lf 3375425)) (node (lf 120409073885339) (lf 9150418326558640242840) (lf 8265136760400524181660) (lf 3449251))) (node (node (node (lf 10134610055) (lf 1425443) (lf 10134610055) (lf 10134610055)) (lf 106113677861009) (lf 113813212455051) (lf 1925351)) (node (node (lf 44533509398543) (lf 131953878499386) (lf 44533509398543) (lf 44533509398543)) (lf 129205167055019) (lf 63227757764691) (lf 1999084)) (node (node (lf 118208171532435) (lf 16644874360) (lf 118208171532435) (lf 118208171532435)) (lf 12148170901) (lf 136904298930389) (lf 3440975)) (node (lf 33537051025421) (lf 1581121) (lf 106994141370980030466244642) (lf 9664225296))) (node (node (node (lf 92919001391241) (lf 15435874339) (lf 92919001391241) (lf 92919001391241)) (lf 434211) (lf 14832738507) (lf 132507057660081)) (node (node (lf 5570224147) (lf 14362001475) (lf 5570224147) (lf 5570224147)) (lf 11879702671) (lf 1089990970819895442) (lf 3514795)) (node (lf 101715094462613) (lf 101167352037526) (lf 12765561280206010400794) (lf 3473761)) (node (lf 1288047087694594062) (lf 696397) (lf 1612345848116297766) (lf 102264782405656))) (node (node (node (lf 13624369291) (lf 15033811040) (lf 13624369291) (lf 13624369291)) (lf 10847144904496058220550) (lf 14027448523) (lf 13724904574675183108148)) (node (node (lf 46731190542357) (lf 133054732320846) (lf 46731190542357) (lf 46731190542357)) (lf 132504104607919) (lf 16443416725) (lf 3309861)) (node (lf 17044376608787) (lf 136901614297269) (lf 123709890978005) (lf 3309933)) (node (lf 18144022437905) (lf 118210990497927) (lf 108807456308923179341512744) (lf 100066027552796)))) (node (node (node (node (lf 1335435) (lf 10603749406) (lf 1335435) (lf 1335435)) (lf 88521357598865) (lf 14564270217) (lf 16175177963)) (node (node (lf 113809185431691) (lf 133053121708086) (lf 113809185431691) (lf 113809185431691)) (lf 11342766217) (lf 123709085556881) (lf 136905574121656)) (node (node (lf 47832447049751) (lf 15369764960) (lf 47832447049751) (lf 47832447049751)) (lf 133602945163411) (lf 66526426882073) (lf 3522881)) (node (lf 120407194820747) (lf 4094124059) (lf 1585320401323098144) (lf 3187075))) (node (node (node (lf 13355901063) (lf 12482723875) (lf 13355901063) (lf 13355901063)) (lf 7084274890716363292816) (lf 129207314800843) (lf 1892527)) (node (node (lf 97316510998665) (lf 113262583201856) (lf 97316510998665) (lf 97316510998665)) (lf 1417261) (lf 63227757748243) (lf 16376496348)) (node (node (lf 118209782210711) (lf 136354877866086) (lf 118209782210711) (lf 118209782210711)) (lf 16443154581) (lf 123709622395033) (lf 3162451)) (node (lf 121506572230805) (lf 1441187618913386528) (lf 1089999767986790562) (lf 123154966773776))) (node (node (node (lf 1138699) (lf 16107044899) (lf 1138699) (lf 1138699)) (lf 1417379) (lf 15906513101) (lf 7852679251)) (node (node (lf 10134659219) (lf 15435874371) (lf 10134659219) (lf 10134659219)) (lf 792729753094504590) (lf 6241853525) (lf 3522833)) (node (lf 101715094462601) (lf 35737953558569) (lf 120410684874907) (lf 3162467)) (node (lf 88521357582479) (lf 1876169) (lf 128108608643271) (lf 117657945423896))) (node (node (node (lf 95118293049483) (lf 15704899690) (lf 95118293049483) (lf 95118293049483)) (lf 127005875314855) (lf 53331750412365) (lf 16443662549)) (node (node (lf 117108525703317) (lf 14362124374) (lf 117108525703317) (lf 117108525703317)) (lf 132503030833297) (lf 1540279456911474710) (lf 3326247)) (node (lf 32437673615379) (lf 101717107875993) (lf 14832853205) (lf 3441009)) (node (lf 53328528793617) (lf 127008023044231) (lf 136905372803273) (lf 113260167282716)))) (node (node (node (node (lf 1006706695) (lf 123155906297886) (lf 1006706695) (lf 1006706695)) (lf 123705863954577) (lf 50033081294923) (lf 16175177933)) (node (node (lf 96217938927759) (lf 113262180548666) (lf 96217938927759) (lf 96217938927759)) (lf 12416524425) (lf 132505178546321) (lf 942171)) (node (node (lf 118207768879251) (lf 133055940280416) (lf 118207768879251) (lf 118207768879251)) (lf 8929061900174174208146) (lf 123709622509781) (lf 3227973)) (node (lf 6862900449933387776138) (lf 12550815898) (lf 123709890961569) (lf 83572547584016))) (node (node (node (lf 13745036271623) (lf 1335363) (lf 13745036271623) (lf 13745036271623)) (lf 8265006124671490523280) (lf 1053955576194228362) (lf 62129454063665)) (node (node (lf 7674638256168252850316) (lf 12885729344) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 15906218155) (lf 133605361361107) (lf 3227907)) (node (node (lf 7896026202252887867526) (lf 133057014022256) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 1396146674501730326) (lf 8265118743802991411352) (lf 3424599)) (node (lf 8117288054694580748428) (lf 12953518256) (lf 958565) (lf 131951059927056))) (node (node (node (lf 9597722763) (lf 16644333688) (lf 9597722763) (lf 9597722763)) (lf 1876137) (lf 15906480269) (lf 134706483585203)) (node (node (lf 12013723795) (lf 16643981379) (lf 12013723795) (lf 12013723795)) (lf 62126769446953) (lf 14564368595) (lf 3359007)) (node (lf 119309428072601) (lf 66524279136281) (lf 120410617757850) (lf 3359079)) (node (lf 87971601793166) (lf 1630279) (lf 15504007335) (lf 126454038577176))) (node (node (node (lf 112711552966797) (lf 102266795671606) (lf 112711552966797) (lf 112711552966797)) (lf 127005875298439) (lf 62127843434513) (lf 16443416757)) (node (node (lf 17044108140563) (lf 131955757547606) (lf 17044108140563) (lf 17044108140563)) (lf 132504104607889) (lf 118761685926086) (lf 3326259)) (node (lf 87421711769747) (lf 136902151184565) (lf 14832853149) (lf 3539313)) (node (lf 53328528777241) (lf 5436416071) (lf 7315742819) (lf 15369207836)))) (node (node (node (node (lf 4765048839) (lf 128653464518686) (lf 4765048839) (lf 4765048839)) (lf 123705863938201) (lf 58829174300683) (lf 1974507)) (node (node (lf 96217938911367) (lf 12483076154) (lf 96217938911367) (lf 96217938911367)) (lf 102816082665643) (lf 8855446076609906966672) (lf 745531)) (node (node (lf 100615582834823) (lf 16107044965) (lf 100615582834823) (lf 100615582834823)) (lf 7852204085) (lf 136904298930391) (lf 3293511)) (node (lf 8043618171440365453450) (lf 35738222026781) (lf 123709823778976) (lf 11678122000))) (node (node (node (lf 92918464454791) (lf 14630469667) (lf 92918464454791) (lf 92918464454791)) (lf 1368227) (lf 7315497035) (lf 1657386792259289136)) (node (node (lf 1812111379) (lf 131954281152576) (lf 1812111379) (lf 1812111379)) (lf 1062946280693907596) (lf 133605092909203) (lf 3326211)) (node (lf 84626873552489231146975240) (lf 100617327796375) (lf 6241869907) (lf 3539291)) (node (lf 1302559) (lf 581699) (lf 2007269) (lf 86871619387416))) (node (node (node (lf 10403045515) (lf 1425475) (lf 10403045515) (lf 10403045515)) (lf 1026919682631073954) (lf 1504246261309063238) (lf 1099011914909499570)) (node (node (lf 14161436819) (lf 15369617486) (lf 14161436819) (lf 14161436819)) (lf 106114751783081) (lf 16443449557) (lf 3522847)) (node (lf 7969822186296669536392) (lf 66524816023593) (lf 53332555816989) (lf 3539303)) (node (lf 18144022470681) (lf 98531217785703672605851654) (lf 66528037642343) (lf 136349643374616))) (node (node (node (lf 1171471) (lf 117659958689846) (lf 1171471) (lf 1171471)) (lf 1384489) (lf 62128917192721) (lf 1693419988130267224)) (node (node (lf 47830836387863) (lf 14630559834) (lf 47830836387863) (lf 47830836387863)) (lf 63225610002451) (lf 118211594469526) (lf 3506487)) (node (lf 102814874558611) (lf 136902151184537) (lf 123709890863261) (lf 3342709)) (node (lf 35736342700049) (lf 14027399367) (lf 15906726091) (lf 133051376877596))))) (node (node (node (node (node (lf 1204359) (lf 100066161770526) (lf 1204359) (lf 1204359)) (lf 88521357631633) (lf 15638077641) (lf 1062978719843958954)) (node (node (lf 43432789794823) (lf 126456051843126) (lf 43432789794823) (lf 43432789794823)) (lf 7046897705) (lf 132506252353743) (lf 136905641238713)) (node (node (lf 47832446984211) (lf 133055537627226) (lf 47832446984211) (lf 47832446984211)) (lf 133603213615283) (lf 66526963769431) (lf 3440961)) (node (lf 102815008776339) (lf 9150449853405299277976) (lf 1843297) (lf 3473785))) (node (node (node (lf 11208351879) (lf 1425571) (lf 11208351879) (lf 11208351879)) (lf 123705863905425) (lf 129207314784459) (lf 1925327)) (node (node (lf 82209907429036952849072140) (lf 133053390143546) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 129205167022219) (lf 47834460741651) (lf 1999068)) (node (node (lf 118209782145171) (lf 128658296356966) (lf 118209782145171) (lf 118209782145171)) (lf 16443154611) (lf 123709622493337) (lf 3457359)) (node (lf 51131384569877) (lf 35738222010417) (lf 133606435250403) (lf 113259361976336))) (node (node (node (lf 110511187435657) (lf 15436374118) (lf 110511187435657) (lf 110511187435657)) (lf 434221) (lf 15906480331) (lf 1085497268139327664)) (node (node (lf 3422773267) (lf 14630469699) (lf 3422773267) (lf 3422773267)) (lf 96218744414351) (lf 5973385299) (lf 3547567)) (node (lf 119307280507029) (lf 100617260679318) (lf 121510733439179) (lf 3490145)) (node (lf 1288047087694561294) (lf 11953940565911115726914) (lf 1612345848116068390) (lf 105563317338136))) (node (node (node (lf 13624500363) (lf 1425509) (lf 13624500363) (lf 13624500363)) (lf 100617059377319) (lf 14027448519) (lf 16712114419)) (node (node (lf 86321931657363) (lf 136353267253326) (lf 86321931657363) (lf 86321931657363)) (lf 132503030849681) (lf 1761367) (lf 3326245)) (node (lf 17044376608779) (lf 106115288719529) (lf 123709890977997) (lf 3342701)) (node (lf 35736342749209) (lf 127007083520135) (lf 136905372803303) (lf 102265050841116)))) (node (node (node (node (lf 1335443) (lf 113260301500446) (lf 1335443) (lf 1335443)) (lf 106113677910169) (lf 15638012041) (lf 132507057873101)) (node (node (lf 87420906365063) (lf 136351656640566) (lf 87420906365063) (lf 87420906365063)) (lf 15637749927) (lf 132505178579089) (lf 136905573990584)) (node (node (lf 47832446984199) (lf 126458870415456) (lf 47832446984199) (lf 47832446984199)) (lf 133603213598867) (lf 66526963769429) (lf 3547567)) (node (lf 120409073901723) (lf 3959840795) (lf 1585320401323032608) (lf 3219847))) (node (node (node (lf 13356032135) (lf 12483584058) (lf 13356032135) (lf 13356032135)) (lf 8264866511433774596240) (lf 120410416439435) (lf 1695919)) (node (node (lf 6493974569610265067656) (lf 117660629778496) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 4094042157) (lf 102158438020455122562727954) (lf 3162371)) (node (node (lf 118209782145159) (lf 131957099724906) (lf 118209782145159) (lf 118209782145159)) (lf 1499191) (lf 136904298930329) (lf 3277139)) (node (lf 121506572230797) (lf 1441187618644951072) (lf 827491) (lf 15369109520))) (node (node (node (lf 1812045835) (lf 16107462768) (lf 1812045835) (lf 1812045835)) (lf 1482915) (lf 14027432077) (lf 7852679219)) (node (node (lf 10403094675) (lf 15704342595) (lf 10403094675) (lf 10403094675)) (lf 1450033) (lf 7852466261) (lf 3424537)) (node (lf 101715094446217) (lf 35737953558553) (lf 120960977617098) (lf 3260771)) (node (lf 720663361889681550) (lf 1745101) (lf 128108608643239) (lf 119856968712216))) (node (node (node (lf 112710479093899) (lf 16107552880) (lf 112710479093899) (lf 112710479093899)) (lf 100617059360903) (lf 53331750412361) (lf 16443662517)) (node (node (lf 954862087250813074) (lf 15369683030) (lf 954862087250813074) (lf 954862087250813074)) (lf 106114751733905) (lf 1540279456911376406) (lf 3162419)) (node (lf 32437673615371) (lf 136901614297257) (lf 121510733455517) (lf 3457393)) (node (lf 53330676293663) (lf 1035945575865450695) (lf 136904835670185) (lf 117658213859356)))) (node (node (node (node (lf 1543626759) (lf 10604027934) (lf 1543626759) (lf 1543626759)) (lf 123708011454623) (lf 58829174317131) (lf 16175177901)) (node (node (lf 113810124972175) (lf 117660227125306) (lf 113810124972175) (lf 113810124972175)) (lf 15637881001) (lf 132506252353681) (lf 942139)) (node (node (lf 87421443301511) (lf 136354475212896) (lf 87421443301511) (lf 87421443301511)) (lf 1482805) (lf 136903762043093) (lf 3260741)) (node (lf 8043492070650799079562) (lf 12550750362) (lf 123709890896033) (lf 85771570872336))) (node (node (node (lf 40133852274697) (lf 13825761358) (lf 40133852274697) (lf 40133852274697)) (lf 319523) (lf 1053962173263995018) (lf 1657386792527921232)) (node (node (lf 7674638256168252850312) (lf 15369502784) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 11879686285) (lf 120410819158163) (lf 3260675)) (node (node (lf 7896026205551489900678) (lf 136355548954736) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 1396146124410372118) (lf 9150562459341049888920) (lf 3473751)) (node (lf 990879889489084564) (lf 12953518240) (lf 1876195) (lf 133050571571216))) (node (node (node (lf 10403029131) (lf 12215238710) (lf 10403029131) (lf 10403029131)) (lf 1482925) (lf 1695823) (lf 134156727894226)) (node (node (lf 14161207443) (lf 117661569302606) (lf 14161207443) (lf 14161207443)) (lf 62126769446929) (lf 14832804051) (lf 3440927)) (node (lf 6789122479188201341064) (lf 35737953542169) (lf 1810525) (lf 3424615)) (node (lf 87971601760398) (lf 47834058006599) (lf 127008828350631) (lf 128653061865496))) (node (node (node (lf 918820095555379338) (lf 105565330604086) (lf 918820095555379338) (lf 918820095555379338)) (lf 6715398561535624495238) (lf 53331750395921) (lf 9150688575524852891828)) (node (node (lf 47830433718291) (lf 133055269191766) (lf 47830433718291) (lf 47830433718291)) (lf 8855301943827497320616) (lf 972895731106496662) (lf 3359031)) (node (lf 87421711769739) (lf 136901614280857) (lf 15101305045) (lf 3178869)) (node (lf 35736342732817) (lf 7047028807) (lf 7315742795) (lf 126454307012636)))) (node (node (node (node (lf 10134560903) (lf 131951999451166) (lf 10134560903) (lf 10134560903)) (lf 106113677893777) (lf 99740291233316286277107722) (lf 1974503)) (node (node (lf 113810124955783) (lf 15369453626) (lf 113810124955783) (lf 113810124955783)) (lf 102815948431499) (lf 8855446076609906933904) (lf 1702423338423107642)) (node (node (lf 118207768879239) (lf 16108003440) (lf 118207768879239) (lf 118207768879239)) (lf 4094074901) (lf 123709622509721) (lf 3293515)) (node (lf 8043618172539877081226) (lf 35738221977629) (lf 123709555343520) (lf 100065222246416))) (node (node (node (lf 110510650499207) (lf 14631067738) (lf 110510650499207) (lf 110510650499207)) (lf 1400995) (lf 6241787981) (lf 16175177937)) (node (node (lf 3422724115) (lf 133053792796736) (lf 3422724115) (lf 3422724115)) (lf 97318524510375) (lf 133605361344659) (lf 3350935)) (node (lf 84628054252200188107210772) (lf 828762948696850582) (lf 6241869899) (lf 3318163)) (node (lf 17044242358287) (lf 614467) (lf 1892455) (lf 10939990040))) (node (node (node (lf 11476787339) (lf 13825851470) (lf 11476787339) (lf 11476787339)) (lf 1368103) (lf 1504246261309063182) (lf 133605831098546)) (node (node (lf 7748434236364146507923) (lf 126457662455886) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 97318524493969) (lf 14564368533) (lf 3178789)) (node (lf 7969822190145161576584) (lf 66524816023577) (lf 51133398229021) (lf 3342697)) (node (lf 18144022470673) (lf 118211393167559) (lf 62129454243913) (lf 86871887822876))) (node (node (node (lf 43431850270731) (lf 119858981978166) (lf 43431850270731) (lf 43431850270731)) (lf 3288670247) (lf 123709085573325) (lf 1693419988130267192)) (node (node (lf 47830433718279) (lf 15369715802) (lf 47830433718279) (lf 47830433718279)) (lf 92487031319405306755432466) (lf 1777753) (lf 3522871)) (node (lf 120407060603027) (lf 136901614182553) (lf 15101304989) (lf 3252619)) (node (lf 53328528744465) (lf 14564270279) (lf 15906726059) (lf 136349911810076))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x182a49dc4b909e9 0xb5c42d45b38b66 0x11c422e493d8f3a 0xef41e185c2927f) (w 0x8dc11d85c49283 0x251620283d29287 0x1d524a3c93d0c79 0x1e4c36a49498f26)) (q (w 0x70c4a5c7050dab 0x243c2ee8916929b 0x244c28987d8929f 0x1b0c3c34951926e) (w 0x1c324a9c7590cfe 0x1b14385470d8d8e 0xe524aac6db075e 0x1e143c1495782c6))) (q (q (w 0x1db24adc70712b3 0x1e2a4aec7830f0a 0x257e36e86810d8e 0x1e024b0c52307a5) (w 0x1e143a149638daa 0x16444b3c78312cb 0x16424b5c68112d3 0x177433e496d83de)) (q (w 0x25c636a874092df 0x1a024b9c7930f01 0x1e024bac6c10f06 0x25bc2e189779292) (w 0x1cfc37249798bba 0x25ee1e382490e32 0xd0a3acc6c30eb1 0x25cc37b497d8516)))) (q (q (q (w 0x2606216854e92ff 0x25124a9c9530b89 0x1e4c3b549838886 0x120424283d2930b) (w 0x12164b386808903 0x1d8a363c6c70db9 0xf1c30587150efe 0x1c5618583428dbb)) (q (w 0x13ea3b1c11703ad 0x1a6c44c4987823e 0x5c40e249898d32 0x251e2ee894682e3) (w 0x262e0f781eb0f59 0x1f342ae82050fdd 0x163c283851311d2 0x424c6c1db0b22))) (q (q (w 0x75a4c7c241061e 0x1e343774991842a 0x264e09681d88ddf 0x13ea4cac3510661) (w 0x1d524cbc3fd080a 0x71a4ccc637130a 0xc424cdc1e901f6 0xad4352499d8646)) (q (w 0x86c10e88b2933f 0x22c42b488b29343 0x167426a89829347 0x26962a985510b36) (w 0x71a4d3c6670cb5 0x9724a5c3ad1296 0x14b42cf49a986e6 0x26b608d81d69357))))) (q (q (q (q (w 0x21844d7c11b03a5 0x2840ea49b1900a 0x26d641d80109367 0x1c2c4dbc7490e8d) (w 0x1c9e3b887269373 0x1ca24ddc4910b3d 0x1b0437c47298e92 0x1be64b8858e8d83)) (q (w 0x22640bf81830021 0x20fc00849bd905e 0x6140be8181107f 0x20cc00849bd937a) (w 0x210e42180109067 0x5dc417c82f0021 0x120c1e949bf82ea 0x166c2cf857b0aee))) (q (q (w 0x15ec23f859c9383 0x2704296852707a6 0x15ec2bb83d29387 0x271e15c83b8938b) (w 0xde44d449c98d52 0x15c421085529353 0x146628c89609397 0x6660cd800b0331)) (q (w 0x66e456862f10b5 0x1bda4b0c47f07a5 0x25fc19a46f78f26 0x273e4ad8680939b) (w 0x1bf24e8c6f70e09 0x1b6c19a89d38d8a 0x16ec2de86a293ab 0x16742a7898313af)))) (q (q (q (w 0x1e1439a49d98ad2 0x13bc4eec6d713b7 0x27863c9873293bf 0x1b0436b49e38f02) (w 0x20ae415801093cb 0xee24f3c9db0e49 0xd4447c49e985b2 0xd1a4f5c8af10fa)) (q (w 0x15c41e949ed84e2 0x21f4283888e93df 0x27843a049f19102 0x1b1636286da93e7) (w 0x22044598351122d 0x7064ef81c08db7 0x1b8c17f86b90de1 0x23bc41d825c8d73))) (q (q (w 0x27d638883c69077 0x27de11f82410725 0x27e62dd85bd0d49 0x1b9a4d4c9f71352) (w 0x75235fc2490d7e 0x4440e946e78132 0x1a3a4fdc18713ef 0xacc1c949fd8cce)) (q (w 0x16f432c49ff876a 0x762501c5b71403 0xa8c4214a05831e 0x9041a34a0790ca) (w 0x61c41f4a09847a 0x762505c18f0316 0xed2506c18b0132 0x199c32c4a0f85ca)))))) (q (q (q (q (q (w 0x284e0c481d29423 0x1d0450ac7930e45 0x2866333868a942f 0x118450dc7270db1) (w 0x287e3ac8736943b 0x71a510c2eb0771 0x288e402885f143a 0x240a512c9df038d)) (q (w 0x289e4c488a30d3a 0x28a64028a2510c1 0x153a515c7850e49 0xe743fb4a2d885e) (w 0x17742e34a2f9142 0x25564aa81c69463 0x42519c8270021 0x20dc0084a099412))) (q (q (w 0xc9619280f0906f 0x28d62db85bd0cad 0x1fda13cc23d04f1 0x1fde450881b02d2) (w 0x1a3251bc3010725 0xd0a51cc5b90b7a 0x1dba51dc1130612 0x141c4394a3d8d86)) (q (w 0x95c1c24a3f90c2 0x8140e94a4184a2 0x94412b83829487 0x15542228434948b) (w 0x29260508a478aa2 0x164a525c51909ed 0xa5c208459392ce 0x4ac0928010949b)))) (q (q (q (w 0x2946148883a949f 0x1b7c529c78d0d5d 0x1a0252ac2490006 0x10340254a578a26) (w 0x1ac435780028097 0x1ac60c488428d5f 0x29661a783510fb9 0x296e42b835110b5)) (q (w 0x155252ec18f0aa1 0xd543404a5f80ce 0x295e1aa8a5694c3 0x16aa2c9c5130b26) (w 0x75a2d5c2430b6e 0x17743414a63813e 0x26164c2872294cb 0x1a8a361c6c30e11))) (q (q (w 0x1b0c3b74a678cc2 0x1dbe33086a68d87 0x27ba534c3511015 0x29ae2a789ef8ada) (w 0x19da536c0d703a5 0x27441994a6f89ba 0x45427b4a718756 0x18245334a738a32)) (q (w 0x29de2a4839694eb 0x27ba53cc1910aa1 0x83c3e64a7b87be 0x29f619789eb06aa) (w 0x186a53fc4d90985 0x182435446458c8a 0x2a0e27086a89503 0x1c44396c78d0e59))))) (q (q (q (q (w 0x121e2438598950b 0x2a1e04f80a11465 0x21ba544c2cf0c75 0x27843b54a8b927a) (w 0x2a3e1aa88c0951b 0x13e4548c3ff07e1 0xf7c27d4a9389fa 0x12e42aa4a958a36)) (q (w 0x2a663c28756952f 0xf4a4bec97d04f1 0x159c2a74a9b8ace 0x17744e6867e953b) (w 0xbc27e49cd86aa 0x136c1e94a9f8056 0x25ce4b987229543 0xf4a551c18903b1))) (q (q (w 0x11942cc4aa589ba 0x145428d83d2954f 0x2aae1f584fc9553 0xf4a556c20b0b39) (w 0x166427d844307fa 0x2ac629583d2955f 0x1542559c251070d 0x159454d4ab5888a)) (q (w 0x2ae62868680956f 0x2aee1a485db0d21 0x17c21c0c3230701 0x2af6345868f052e) (w 0x19fa55fc2930d21 0x10c42aa4ac18cc2 0x258624189609587 0xd1a562c28b04f1)))) (q (q (q (w 0x1efc0084ac792fa 0x167c23384f48f7f 0x95c17c83b888cf 0x1db431e4ac984a6) (w 0xc52987109597 0xdc01a8a53878e 0x4fc0a080e501c2 0x26741db403583e2)) (q (w 0x18b431485a8806f 0x1b603681b281c3 0xee2072c24b0021 0xa441c2424b858a) (w 0xf4a162c3b9076e 0x2240ea43858922 0x2b3e1858346959b 0x2b462cf844b0b35))) (q (q (w 0x2b4e1e483cf0a6e 0x2b562ce89830b35 0x166a56bc30b0731 0x75256cc59d080a) (w 0x16a256dc089042a 0x11f42c845a98b6e 0x2b7e3a4877295bb 0xe52570cacf10ad)) (q (w 0x12e427c4ae38616 0x2b9e06e839495cb 0x2ba62b884270aa5 0x195a4c3c519130d) (w 0x12d42a88aeb89c2 0x21b4561886295db 0xe5a561c6930d2a 0x1a644368aef854e))))))) (q (q (q (q (q (q (w 0x2bce10889fa95e3 0x1a9a57ac5090b19 0x14843454af78ad2 0xa5c3474af98bde) (w 0xffc27c42978d16 0x27441d74afb89fa 0x216c4398a5b0666 0x1ae412449d190ae)) (q (w 0x2bf618d864f0d73 0x1a6449a84b91209 0x27742764aff8d26 0x25c42c64b018386) (w 0x155c582c1c31607 0x12e454b854f02c6 0x2ad655a8554960f 0x197a584c0fd0385))) (q (q (w 0x12342ce4b0b8616 0x19421a4b0d8456 0x71a587c5510a9e 0x19da588c33313ca) (w 0xeaa589c3270caa 0x88424d49cf939e 0xf3c1e585990b36 0x2c5e0c78394962b)) (q (w 0x164258cca170b15 0x2c762778b1b93e6 0x294a58fc21b076d 0xf4a590c4ab0946) (w 0x2ac2591c52d0a4e 0x122c1c24ab18a4a 0x2c960338434870b 0x1642593c3270725)))) (q (q (q (w 0x11cc0e28b2992e2 0x5a40e14b2b8106 0x144c4b48682965b 0x14244ef49698bba) (w 0x10ca597cb0901fa 0x1eea598c3d30962 0x13f2599c79503be 0x8340eb4b3587d2)) (q (w 0x2b7e56f8746966f 0x75259cc30b0cb1 0x8340e74b3b82f6 0x285c22e4b3d8112) (w 0x1ce25a0c591167f 0xcca4e9c33313a6 0x2d160e18b4393ca 0x259639a89650b19))) (q (q (w 0x2d1e27689dd038d 0x18da594cb290385 0x277c0e14b4988e2 0x1f8a5a5c10d13bf) (w 0x7a40fa880502ee 0x2d3e0358068969b 0xeea56bc2a715ad 0xa2413c4b5185de)) (q (w 0x2d560f187e296a7 0x2d5e3a885a50b85 0x273a5acc1e90f81 0xdb41a24b5b8692) (w 0x155c3534b5d84d6 0x2d86059879c96bf 0x70a38dc71b078d 0x2d560b1818516aa))))) (q (q (q (q (w 0x1f025b1c35f10b5 0x25dc3414b658242 0x21ac43785dd0b86 0x2da604d81d896cf) (w 0x1a2a4ccc9990b85 0x17ec32b46438c86 0x4041008b1c96d7 0x1774238899896db)) (q (w 0x1ce63a487389333 0x126a5b5c66d16d5 0x18742cd8599042a 0x166c113849a96df) (w 0x167a5b8c61d0b32 0x257431b4b73844e 0x21ac43785dd12de 0x1bfe38786fe96eb))) (q (q (w 0x2dde27a802d09f1 0x2dd25bcc62710bd 0x162a5bac86f08e2 0xeda5bdc63715be) (w 0xf40594b7d8452 0x274654589d0807b 0x70c23581db0b39 0x1e143b586d70c6e)) (q (w 0x1cd639987350f26 0x13d25bfc4ff0d21 0x20125c0cb7707e2 0x1a425c1c79d012e) (w 0x18441e94b8586de 0x18ea5b5c86916d6 0x14742cc4b8788e2 0xd0c01582789713)))) (q (q (q (w 0x136455e4b8b8682 0x21a430883d309aa 0x2a342754b8d96d6 0x2a3623883d90c6e) (w 0x12cc4308a3f16f2 0x21cc2ee861107a6 0x1824434886f171a 0x21944358b6b0942)) (q (w 0x4340e14b8f8c3a 0x114422685989723 0x135c32185989727 0x183c1e98ab109b2) (w 0x2e3c5b58869171a 0x1d343c687108c1f 0x1cd42754643878e 0xf6428680fd02d6))) (q (q (w 0x217c40287c10fc6 0x189c5b78b71162a 0x21a41e9886f0bba 0x135426b886310c2) (w 0x18441e984b50966 0x2dac250860910d2 0x21ac3078873171e 0xee442d460f8c3a)) (q (w 0x1c6439f877a8e23 0x170a39ac3c70cca 0x276c2764b6b8bba 0xd9c1a04b6f8e86) (w 0x183e312860e96e3 0x296c1aa82290f81 0x199c32b4b8d90ae 0x2e5634e8858971f)))))) (q (q (q (q (q (w 0x183c5cbc6670d49 0x2e6e33386a29733 0x4545accb591009 0x2e764138011149e) (w 0x2c25cfc42714d5 0x109c54e4ba18076 0x177c39f8b56953b 0x5c0018b210d76)) (q (w 0x13ac277841b0956 0x1c8c399893f08c2 0x1d043a487930eb6 0x11c41ec858b0e8e) (w 0x177e14785f08837 0x13bc391c0fd0f81 0x13bc4f9858a8e67 0x1c6638c83c68e8f))) (q (q (w 0x1c942c5853f127d 0x1d5c3c987850e82 0x2b2a3a4c4710eaa 0x182c3c28acb8562) (w 0x19f45ba87610f06 0x195c3a686610f1a 0x209442e85a30b4a 0x17742f9864910ce)) (q (w 0x182e437847110d6 0x1d042c585570d45 0x25e43aa86610f26 0x11c443585dd0b86) (w 0x155c533475590de 0x1d043c0858b12de 0x1a9432983928ec3 0x1a7442c82a70c0e)))) (q (q (q (w 0x47c08a80110856 0x182c3aa83d509fa 0x217c5c084ff0a72 0x183c41388650c4e) (w 0x21cc43483d30872 0x2714354442b9732 0x21a4307842b0f07 0xf6430587548857)) (q (w 0x183c51f862710be 0x2184439843910d6 0x182c3c188648c17 0x183c5cf88630856) (w 0x10ae5cc886907a6 0x143c305c2b10db9 0x1d8431b863d0a22 0x1774433885d0ed6))) (q (q (w 0x1d864b3867c8dbb 0x1a942ab86610b16 0x80c5c147838d52 0x4543e0479383de) (w 0x25e627f851309f2 0x75c0ba808f0021 0x1f8c3ce8177149e 0x7ec10189b1100a)) (q (w 0x139c41381db03de 0x293e50b858e904f 0x2c860418a6788be 0x2a162578a85078d) (w 0x2e6a215c61d0855 0x21a430e8abd09b6 0x19a621586690c1e 0x24fa5abc1930aa9))))) (q (q (q (q (w 0x4341994b199632 0x2e6630e886e9707 0x25ba5cfc66d0855 0x1a8a4b9c93f12e6) (w 0x2e7c215860f09b6 0x219451f87549747 0x168c43986a30aee 0x21841ec861d0cae)) (q (w 0x2e04435862710be 0x19a4215860f0c4e 0x21ba215cba3173e 0x2d92334c86b16d6) (w 0x1d5642d8a5b06be 0x256e341895b0755 0x19a449f8a2b0ead 0x136c2cf475790de))) (q (q (w 0x11c458c4a2b8b3a 0x10b42ab885f07b2 0x2c662aa85510826 0x1a8a5b2c0d503a5) (w 0xf6449f4b9f938a 0x10ae312842a9747 0x2e960e9805d03ad 0x2e525d3c229128d)) (q (w 0x195426080db072a 0x183c4348b9f09b2 0x13aa5cac8630856 0x15ec1e94ba993c6) (w 0x21a42158b950966 0x2eae04181c4972b 0x1aa25d6c3d508c1 0x7125cac60f172a)))) (q (q (q (w 0x1aa250ec083143a 0x12d41e98baf8ace 0x10ac3078869172a 0x3460688324972b) (w 0xc52192c2430b51 0x8f413b43158482 0x16a62de867684ef 0xc4a2d6c2430b59)) (q (w 0x8fc15543138482 0xaa611f82a88557 0xc4213dc23d04f5 0x16ec30d43118482) (w 0x17c62dc85f08c37 0x2a2a33bc2411339 0x26c543499d874a 0x29be2de8a6e950f))) (q (q (w 0x2c4a070c24301c1 0x16c42f24a8b8b7a 0x19962da86648bcb 0xbfa20fc3bf083d) (w 0x8dc13142ff8472 0x12be1e084ae84c7 0xf72132c23704c9 0x8ec2d243dd877a)) (q (w 0x19162dd86448b4b 0x23e2589c11d16b9 0x90401b4a7d94fa 0x2bc60c58af0806f) (w 0x2bf258ac5791629 0x14245b64afd8b6a 0x1aee35d800296bb 0xa35ec6bd0005)))))))) (q (q (q (q (q (q (q (w 0x1ad400146b38d66 0xe35b80028d6b 0x92235bc6df0491 0x1b8c12446df8dc2) (w 0x92637282488dc3 0xf1a371c713078d 0x1e4434f43c78e2e 0x1b3e3c286ce8d3f)) (q (w 0x1b32365c7710d95 0x1c3c36846cd8e1e 0x1b963c6874c8da3 0x1aca387c78f0ef1) (w 0x1e3c36f46b38f1e 0x1b8e3c786e28dbf 0x1d3a35ac77f0d69 0x1da400147138ed2))) (q (q (w 0x1b863b486e08007 0x1c721e3c769078d 0x1cfc38f47178e7e 0x1aee39f86ba8e3b) (w 0x1bb238cc73f0e31 0x1c0c37a46ed8e06 0x1af638186bc8deb 0x4211ec23d0021)) (q (w 0x90c008424f849e 0x8fe11f80108487 0x42120c2410021 0x20d4008424d849a) (w 0x1c7e40180108e07 0x4239fc8470021 0x213c008474d90a6 0x1da63f080108e9f)))) (q (q (q (w 0x423b8c8550021 0x1e6c00847799096 0x26004825c8023 0x972006c00d04b9) (w 0xf0c2d2400f801e 0x16dc2d6425d8b5e 0x3862db80e08b4b 0x19122d6c4d91515)) (q (w 0x8e457e4645889a 0x1e160f68b2a8eff 0x1c623c6c1e9165d 0x25ba3c7c50b0a06) (w 0x1a6443147919752 0x2e543f0c86d0f37 0x20d634c886c9007 0xcec33b4847972a))) (q (q (w 0xe9e1d3867e9097 0x153c58784dd154d 0x200c25a85650cae 0x2e54192886907a6) (w 0x860108278909f 0x902429c0dd0cb1 0x130242ac00d0012 0xeaa429c65710a6)) (q (w 0x11fc3184a8b873a 0x18c1544aa78916 0xe54031819695fb 0x2cbe06d83949657) (w 0x1bca5b6c70d0759 0x111c35446f38d76 0x159c5d8c54f1753 0x2ed621485529767))))) (q (q (q (q (w 0x201408689d309d9 0x2e3427f85370422 0x215c553859d0b32 0xf3c5ca82fb0616) (w 0x2184250884f0ace 0x2ede43988030972 0x2ee634089e309d9 0xd0c42b8b8d021a)) (q (w 0x554108814b100a 0x16742cc84ff0a6e 0x2edc32c8661154e 0x12842b383cf064a) (w 0x213c5d984b910c2 0x213e4398803172a 0x213c553c69b10b1 0x2bda427cb9510da))) (q (q (w 0x200e401884f0cce 0x2e42427c9e708c5 0x135c5754bb782d6 0x196426c865e95d7) (w 0x2ef650d81c49777 0x18ac42f4bbf88c6 0x2f0e30f886e9783 0x1e6a3f0c5650fc1)) (q (w 0x1f844368457161e 0x2f045ca886907a6 0x12d43cd47e19006 0x21a41e987e110da) (w 0x5e41ca47e1972a 0x75402a81b4978b 0x28f431d4bc782ee 0x2f2e06b84c09793)))) (q (q (q (w 0x15f424682210b39 0x2f3e02f82a8979b 0x3400780091465 0xde41b982eb17a3) (w 0xbae43483b70772 0x11d45decbbd08bd 0x2f560f28bd38106 0x2f5e18681230685)) (q (w 0x28ca2e7c5cf0681 0xc2c0c9834104ea 0x211c5d7886297b3 0x2ebe3f0844d0fc2) (w 0x108442f8bd51785 0x2ad42a781630826 0x20143e085370972 0x2c3410b82290f3a))) (q (q (w 0x16642ce83cf1006 0x2ea42a94bd58ace 0x117c2fb863a97b7 0x1c1450a808308ea) (w 0x296a5eec709147a 0x217c5ee83af0e2a 0x267434d88590c56 0x20143ce861f10de)) (q (w 0x8440aa814b044e 0x200c5ca886d0a6e 0x16740ed8873079e 0x2f5442d85670b32) (w 0x1f844238863175e 0x49c0978a328e2b 0x1c5425c8bb09007 0x1f8442388630ace)))))) (q (q (q (q (q (w 0x2ebe14483408e2b 0x13b40b184a10aa1 0x153a5efcb0917ab 0x159c5c484b90886) (w 0x2f8e07e8b0097c3 0x2f8c402818f154d 0x1f040ed816310da 0x166425084ff0a5e)) (q (w 0x11342a785530b3a 0x2f844308b9b088e 0x211c43185670e2a 0x13f238ac7e1172a) (w 0xfb427e47e1897a 0x2a9e34a8862908f 0xf4c38a88710aca 0x1a54438456590d2))) (q (q (w 0xf5422e4b958e2a 0x2f9630e886c97c3 0x2ee25f3c62510d9 0xdec5e84bb98202) (w 0x11725f4c86906ea 0x2a224c2c637130a 0x13643534a898c12 0x2fb60e1880497d7)) (q (w 0x13ea5f0cbe109e9 0x4042764bef81e6 0x2fce304863697e3 0x2d1a5dcc3551771) (w 0x2d1e28680fd03ca 0x1e045fac76f0d01 0x21aa5fcc9e117ef 0x23c0eb4bfb8c4a)))) (q (q (q (w 0xf6404181c097fb 0x2ffe349886c8383 0x136457b4c019302 0x89c24d8c019802) (w 0x21a41e9850d0f82 0x300e38a88710aca 0x13e45bb80d31465 0x153c2a88065180b)) (q (w 0xf4c604c4b1180f 0x25d2605c56510d2 0x2c245f186d70c9a 0x30365fc84ec92eb) (w 0x25d40b185510942 0x216c3e080fd06be 0x8541158227100a 0x76c38a88710936))) (q (q (w 0x166460588611806 0xf4c60085650b36 0x1c54438856510d2 0x30065ca886310e6) (w 0x1594243861d161d 0x20140418b469807 0x302e11482170f82 0x1364351860d17fd)) (q (w 0x21c443483d31806 0x218c60085650e2a 0x1a5c42c4c01972a 0x300426e8af69807) (w 0x21a41e98b9510c6 0x300617c83b4972b 0x29ce539811f1465 0x1542607c6710d4d))))) (q (q (q (q (w 0x303c5ca4c1182c6 0x159643483d30aca 0x104c5cac1630aa5 0x1284209854e9827) (w 0xebc361863c982b 0x58c17d8394982f 0x74c0a381b49833 0x306e01484fc836b)) (q (w 0xc925e8c86917a1 0x155c3544c1d8c3e 0x30861ec8bfa983f 0x1792611c08714a5) (w 0x46c27c45e5850e 0x16042c183d2984b 0x209c1678710984f 0x11c42ee858f0c7a))) (q (q (w 0x30a610087c08e23 0x178c31e82810cfd 0x209e41387c08bc7 0x13ec27a80d70989) (w 0x1e7417a83b89857 0x76c10081ff10b6 0x209e1008826985b 0x30be1bc837317a1)) (q (w 0x572618c11b09f5 0x5c2314c33865a 0x19921edc3db09de 0x195a61ac683063a) (w 0x19f261bc66d0966 0x19bc32c4c35986a 0x10fc21d845c9873 0x14c00b86bc8877)))) (q (q (q (w 0x216a00bc46108ba 0x1f040ed81fb05d6 0x5c39842eb985a 0x13ac27780c5095e) (w 0x30ee2238434818b 0x179633e85e50d01 0x2f4261ec21f0771 0xedc42d4c3f85de)) (q (w 0x310e0ed81fb1883 0x10c421385191809 0x3016434854f0aa2 0x13f2622c60d0d51) (w 0x107a623c3ed023e 0x14e230845d00a6 0x1f0220fc4490161 0x7d4621885b185e))) (q (q (w 0x47c5ac4c2f83f6 0x211a5accb9d0256 0x46c5f64847825e 0x11043054b9d81e6) (w 0x1774220c6370c7a 0x219c2f98b990c17 0x301a5f6c87310ba 0x18741924c078972)) (q (w 0x13d2624c61f1887 0x29cc27b4c4b87c6 0x313602686ae94e7 0x13d460283e313dd) (w 0x60c54b4c0590d2 0x71404286bc989f 0x4141eb86c70e36 0x16445948b410e96))))))) (q (q (q (q (q (q (w 0x15842b181e30026 0x6443f188051466 0x10c40b18185031e 0x155c2a785510826) (w 0xf5e412885d10ce 0x1a5c42c81931585 0x314613a83469587 0x314e0c984310aa5)) (q (w 0x21c45f3c69317cd 0x315e3498be498ab 0x2564275864d12dd 0x31663a0874313c2) (w 0x1cdc32587590cd1 0xf5c25084eb0f22 0x21bc2388c590b16 0x315443583d918ae))) (q (q (w 0x216451f886110e6 0x21c4349886d0d2e 0x315600b872087af 0x2c3a62ccb911009) (w 0x115c2a78c5b9752 0x2ea421a4c5d8c4a 0x215c1858c5098bf 0x78c58080f3021a)) (q (w 0x6140c787e3100a 0x28cc62f855302c6 0x1284436869b10b2 0xbec4e84c51897e) (w 0x76c107820d0c3e 0x7541cc80f3026a 0x19c1cb49d183b2 0x31440c9855318c3)))) (q (q (q (w 0x1a6c42c8a3f10c2 0x3174312845710da 0x19541ca4c5187ae 0x12142c54c5d8d4e) (w 0x19841a084710692 0x187c32d85d510de 0x2e42242c30b1616 0x63c40281e31606)) (q (w 0xbfc19b4b0382c6 0x1a042f1834b04ca 0x1bac25784cb0bca 0x1aec398875f0de2) (w 0x59422d86bd0006 0x71c27683db09de 0x278451e89590386 0x1d0c36386ff142a))) (q (q (w 0x16343a587410e8a 0x274440281e3021a 0x14005804d00c2 0x1554209843500ce) (w 0x217424288571606 0x21844398457104a 0x16fc324853b147e 0x155c34d885907ae)) (q (w 0x21a44f783f30ae2 0x21b462885750fc6 0x2dbc2c640038c4a 0x296c4ce83ae8bc7) (w 0x76c107820d10b6 0x4343e0880503a6 0x278427680f30202 0x162c3a587410e1a))))) (q (q (q (q (w 0x187c42b886f08e2 0xc250854915c6 0x1a6c42c8c510aae 0x2184439862510da) (w 0x25ca001c3d7147e 0x187443786a70cc2 0x1d7e43585e58826 0x21b443585e50a9d)) (q (w 0x21ac1ec88590d36 0x2c2c3af83248bcb 0x2d2c42b475f90e6 0x1f8c40281e30ebe) (w 0x153c0b18185031e 0x179443583d90aa2 0x218451f83d70006 0x132c4b745e590e6))) (q (q (w 0x27844ac80c509d6 0x162c3a08743142a 0xe523afc3d908e2 0x1a6c5f24973830a) (w 0x21646218b0a93a3 0x1d7c5cc4b6f93a2 0x10d25f2c85d104a 0x2c0c2aa8be518c2)) (q (w 0x15d43f189d110b2 0x115c5b788570ae2 0x17942ab875f10de 0xf5c324800310d6) (w 0x21cc4308a3f0a76 0x14a2f2c85d104a 0x97421d87510e3a 0x21bc33484710ebe)))) (q (q (q (w 0x209442e886d0c3a 0x1d6439386490a76 0xf6425084eb0e6e 0x318462f471d90d6) (w 0x294a581c4570aa6 0x15842378a53810a 0x16342c881c50876 0x4c5aa81e3020a)) (q (w 0x63c51987e3100a 0x2c0c0b18193030a 0x1c742f9869b10b2 0x12fc412885d10ce) (w 0x1cdc393873b0d8e 0x128427589db0e86 0xf5c439886b07b2 0x21840018a3f0bca))) (q (q (w 0x15d417587e28877 0x155c3af858d10de 0x13ac4ed87430876 0x21ac1ec85e50942) (w 0x14ec1eb86490006 0x2184439882510ba 0x259c61a4003947e 0x1a5429e84a30b16)) (q (w 0x1e4453a8a8c85d7 0x974372877705d6 0xf642ee87490b86 0x21bc238862510d6) (w 0x1a6443686950c3a 0x14fc2c542eb90c6 0x276c393874308ba 0x21ca1ebc4eb0e6e)))))) (q (q (q (q (q (w 0xc51f886105d6 0x106c20a8ba285d7 0x1d0450a862510d6 0x187443784710b16) (w 0x2184412885d10ce 0x1a644368695147e 0xbac2ab800310c6 0xf5407984fc8007)) (q (w 0x20140f18b411652 0x6140c784130fc6 0xbae2a8854f02c6 0x1aa4304876f16e9) (w 0x21b46228be710e6 0x163a20dc8710d26 0x28543a2876b17da 0x13dc1ea845d0e4e))) (q (q (w 0x201451981e3023e 0x644209886b0fc6 0x153c6028185031e 0x311443784710aa2) (w 0xf9427d443b98a6 0x21a430883d30947 0x21646298a3309fe 0x21c4349886d0d2e)) (q (w 0x12c4519811f0d52 0x144c3e0843b0976 0x106c27f85110a1e 0x1a4c42c886d18a6) (w 0xc43988710d2e 0x4ac59488048837 0x2d644378a3308e2 0x13f430e80f301a6)))) (q (q (q (w 0x1a6c436842b07fe 0x2e6221dc16309fe 0x13fc17585e588e2 0x216462d84b9180e) (w 0x15442a780650876 0x115c20d84b9180e 0xf1461a42eb8006 0x1afc3b3877d0b66)) (q (w 0x1a0c1588281063a 0x28f44ac863d12de 0x162c5bd87450e86 0x1be40e142818bba) (w 0x20140b481e3063b 0x13e43e080f30236 0x11c414084ff0a26 0x21ac3f189d110de))) (q (q (w 0x21b425c86250aea 0x219c34b869b10e2 0x21c220dc557104a 0x18243c1443b98ae) (w 0x2f9c43585dd0c6e 0x1d1451e886f08e2 0x21bc23886e58b16 0x1d264348a728e3b)) (q (w 0x1dac2c781db0e21 0x24fc3938a150e8a 0x28cc0c885550826 0x21ac3a483d507ca) (w 0x13fc28987c1180a 0x1a4c4368ac30e3a 0x1b92388c86f08e2 0x21bc23888710aae))))) (q (q (q (q (w 0x76c0f189b08dcb 0xa9c4c38a328e3b 0x177431b86090c0e 0x21a4312886b0b56) (w 0x1c742c78745147a 0x181a3a4c55709ce 0x16ac15385dd17e6 0xf941f18a3310d6)) (q (w 0x163c3a28a3d0e92 0x1b9428987c10e3a 0x1c4425d85470a92 0x1f8c21d886f08e2) (w 0x21b44f785710aea 0x139c43488710d26 0xbac20d88590aae 0xcca21dc8730006))) (q (q (w 0xbec185885706aa 0x1b9460e865e8dcb 0x30b42c6874b0dfe 0x13f429180f30f82) (w 0x1c4630e855709ea 0x263c0c98c61152d 0xf941f183250cbe 0x1c4238ec4b90c3a)) (q (w 0x27bc38e84f509fe 0x1c4625c887310d2 0x164c435848510ad 0x1b9432d866112de) (w 0x1d0c0fa86ff12b2 0x3cc2c587c10e96 0x13d427e84ff0a46 0x1d5a242c4710aae)))) (q (q (q (w 0xa045bd85f70bea 0x1774238882510ce 0x21b22c9c86f10d6 0x10c43ab89850bea) (w 0x28cc0c98a970826 0x21ac2ee859312f2 0x12141ea83e507c6 0x11c44f785750fc6)) (q (w 0x192425c871110de 0x155c20d88590876 0xc439886905d6 0x1dec4ac8c3485d7) (w 0x156430587190eda 0x106e2ee82810ab6 0x261412e84150c85 0x10ee23885dd1332))) (q (q (w 0x143c27a83d51502 0x21bc238841b09fe 0x18941f9861d10d6 0x209442e88670856) (w 0x1216438886d10c6 0x19a42d98a991595 0x21b430786a88ab3 0x218c34a88710d32)) (q (w 0x16245ce455b85d6 0x1ac0dc45898a82 0x7b43f1879d0302 0x16242c781db185e) (w 0x1dd43b986c7136e 0x216430486130c6e 0x201434c886d0d3a 0x261c51986a90236))))))))) (q (q (q (q (q (q (q (q (w 0x21c425e886909f6 0x1f0427f88630d2a 0x1941cc45898a26 0xa9c32886550c0e) (w 0x10ec51986090d46 0x143c2c483d507ca 0x189443585dd0836 0x11c42ad83c907e6)) (q (w 0x121425e861d10de 0x21cc412885d10ce 0x21c434e88590006 0x218c34c886d0d2a) (w 0x1b545ce441b85d6 0x201436e816b03c6 0x1f8c27d87c10236 0x10e42c184ff0a26))) (q (q (w 0x12cc43583d30502 0x21a421586250c1e 0x21b4439882510ce 0x1216437855710e2) (w 0xa9c2adc181072d 0x12f44c38a330b13 0x13fc28984f50f82 0x18942c2886b0502)) (q (w 0x21a424283c90796 0x218c439882510ce 0x21b430e886f0aae 0x1562140c58710e2) (w 0x1c643a8876504ba 0x144428784390876 0x21ac2c983d30bba 0x21a421586250966)))) (q (q (q (w 0x21b4439885d10ce 0x11c434a88710d32 0x12f44bc443b90de 0x16142c985891466) (w 0xf241e5862507ca 0x11c414083d50876 0x161c439861d10de 0x1a64436869d10b2)) (q (w 0xbac431869510e2 0xe20d85570006 0xa062a980db0985 0xf3c2b38427153a) (w 0x106e1c2859c85d7 0x10ee27f852d0e65 0x13aa242c27f0d7d 0x1284275455987b2))) (q (q (w 0x130c06e8b2e8b27 0x124424585648c17 0xff4615448b8b32 0x113435444918796) (w 0x2b642ce85650c87 0x1b962b48aa68dbb 0x21c400188650dba 0x1aa43088bfe8dbb)) (q (w 0xc432856510e2 0x20140b18baa8e23 0x16a41938211072a 0xebc1af8af70f82) (w 0x18ec3ba870d0d8e 0x2194439885b127a 0x1c763ce81db0006 0x153c2d48601164d))))) (q (q (q (q (w 0x1cce60584a115ee 0x1a4c42c886d0e3a 0x11ac249879d0d2e 0x21c4245859910de) (w 0x1aa430486dd10e6 0x1c441e5800310ca 0x1d4621a85528e93 0x2c3c261800b01b6)) (q (w 0x3f45ea89748eaf 0x1e7423a871c8ebf 0x2fe43af8805042a 0x18240ed885b06be) (w 0x1a5c42c83cb0d52 0x2194388852d0f82 0x1b743a484ff0006 0x1e723a4c87110e6))) (q (q (w 0x21643a4822b0e66 0x1d5c306886f0d2e 0xc43284570d52 0xf2436e887310e2) (w 0x2a9c43087110796 0x1c74601460d90e2 0xcac600471d90e2 0x184c57b85a904a6)) (q (w 0x182438e869310da 0xf2c36e88710d52 0x124c245886f08d6 0x1c44306851b0b32) (w 0x1664248800310ca 0x2194388860d0a36 0xc43286e50006 0x1c8c276460d90e2)))) (q (q (q (w 0x20d236ec4ff0a5a 0x2b642b488630c3a 0xc432860d0e2a 0x1c4618583408dcb) (w 0x171c1a48a5b04be 0x1dac3868949075e 0x251c49e81f70eea 0x1c762ee879d10b6)) (q (w 0x184c4ac8ac10d49 0xa4431e82f90eda 0xee41db82cf0692 0xebc3aa89968e47) (w 0x1dd41ec870d10c2 0x251c49e871d03ee 0x21ac2ee872310b6 0x11ac24986250f3a))) (q (q (w 0x1c5456c857f0fc6 0x3fc131471d90de 0x171c37682d50202 0x25243a983af09de) (w 0x1e0412e870d13c2 0xd7c3418b670f16 0x21bc43585dd03e6 0x40412f8ae081ff)) (q (w 0x252427785c701e6 0xd24341878113c2 0xf6407f885b076e 0x1f04312886b0bba) (w 0x13fc28d852d10c2 0x2164436871d0b3e 0x1924439869d0d32 0x15a4431857f0fc6)))))) (q (q (q (q (q (w 0x2194306871515b2 0x1b96372886f0006 0x57c0b080cd01e1 0x3fe28680fe819b) (w 0xe6238ec65515ed 0x63c391c553164a 0x1c8e0b187228e67 0x1c74399880517c6)) (q (w 0x218c42c8b0f0942 0x1f0443686990d36 0x146c296861d10c2 0xf2422b848b09fe) (w 0xc432860d0e2a 0x117a3a4c6e503b6 0x3fc42d47559436 0x84410b87e30f82))) (q (q (w 0x1dac5d340ff8416 0x118407e8a150f82 0x3fc40280831446 0x17cc312886b07b2) (w 0x76c324887308ae 0x11ac3a4886f0dca 0x183438a84930f3a 0x1cca07fc00310ca)) (q (w 0x1c541e48b0f0e3a 0xe545ec86308e67 0xebc1a48b8d0616 0x24f4399880517ba) (w 0x12fc42c8c0b10b6 0x21b4587869b0942 0x1664249879d01fe 0x1c541e4887308ae)))) (q (q (q (w 0x76c00188650c1a 0x1cce3a4886f0dca 0x1a6443680ff0b31 0xc432873310c6) (w 0x2bc40958a3281ff 0x18da399c69d10b2 0x71c36c8a3d1502 0x177439988050106)) (q (w 0x21b425e862510d6 0x1a643ce84f501e6 0x11ac24983fd132e 0x2184603859910c6) (w 0x219438a887301fe 0x1b940ed860d0006 0x18ea07fc74910de 0x256451e868114ea))) (q (q (w 0xd7c1d787070e12 0x1e7442d893d08ea 0x1cce0ed8215042e 0x1e74341822b16c5) (w 0x28a44f080830f02 0x76c2ee83d90876 0x13fc399880501fa 0x21cc372874910de)) (q (w 0x14b43e0851b10c2 0x2194306871501fe 0x1c74391443b8006 0xf2458784a117c6) (w 0x146c43084ff03b6 0x1e6c38a852d0f82 0x1894436869b10b2 0x1ccc402843b10d6))))) (q (q (q (q (w 0x3fc27f852d0f82 0x21cc22b874910de 0xc432860d0e2a 0x251c5fd40ff8dca) (w 0x11d41d78709147a 0x76c30e886f133a 0x15a4431869910da 0xd7c10a879d01fe)) (q (w 0x1f04439821710b6 0xc43286e50422 0x21bc23a89468877 0x2eac36c8a3d0c3a) (w 0x76c11482270f3a 0x1df238ec62510d6 0x133c33282af0d7e 0xeac1d782610632))) (q (q (w 0xcd4199867f0d06 0x1b5436089590e0a 0xd7c07d81c30dae 0x1cce0428a548e47) (w 0xe7c16a80f501f2 0xebc0e181c5055e 0x3e638686c70756 0x18dc3b282b10b65)) (q (w 0x105422c87190c7a 0x12842d185450cd2 0x1984267865b0cb2 0x1dd43c5867f0d06) (w 0xc2c07c873d0eba 0x219c1af872310ae 0xfcc324882510ba 0x1c743e0855703b6)))) (q (q (q (w 0x20142bf87e302d6 0x187443785dd0876 0x21b4312886b0dca 0x1a7442c87150d32) (w 0x219407f856910c6 0x3e6439860d0006 0xed435283491581 0x18f431b82cf0c12)) (q (w 0x1b5c36c8959147a 0x8ac3ce8bab08ea 0x21bc2ee80f910b6 0x5ac312886b0c3a) (w 0x1a64436843b100a 0x15fc2b487e310c6 0x219437281db01fe 0xf4a001c8730006))) (q (q (w 0x13ea07cc5730ade 0x2cc451983e50256 0x7fc3ce40ff8862 0x7545ac87c10112) (w 0x218440281d31362 0x12ec07f42b183b6 0x21a42a8855315d2 0x10ee1b583b481ff)) (q (w 0x44443085090f81 0x940448a33024a 0x1a8a22cc1d303aa 0xc8c18a456f8c2a) (w 0x216a2d9c347068a 0x183661781fb1392 0xe5a334c4711785 0x18160c785530c0a))))))) (q (q (q (q (q (q (w 0x164e1ec85931631 0x2ddc27c81251465 0x1f45d646e59586 0x28ca38ec1d909f6) (w 0x12ec38e812b15de 0x63c349886d0dca 0x130a372c69710b2 0x15543e081d90222)) (q (w 0x1184209850900fa 0x21841ec8ba30b26 0x1b922c9c9e1142a 0x187443785930a42) (w 0x2164312886b031e 0x27bc2f2856d0d2e 0x21c4349886d10d2 0x11643ce4593942a))) (q (q (w 0x163c2c581db03f2 0x17943f185930e82 0x63c30285570aea 0x1a5c349885910da) (w 0x218c4388003100a 0x414278445990ca 0x11b452944ad895a 0x117423184a508de)) (q (w 0xf641ed84ad09d6 0x148428b83d287b7 0x14a629483d2894b 0x30445c845938a62) (w 0x308a372c4a10c0b 0xf6c2318501010a 0x11b423783d9095a 0x136c225894487b7)))) (q (q (q (w 0x104c2a38be088db 0xa06140854e88df 0x1a44339837f17a1 0x1f0422085db0d16) (w 0x164426685090a0a 0x110642e88670b1e 0x1172266c17f0aa1 0xf6439c872907b6)) (q (w 0x19cc1b2868c87b7 0x1c8e35d86ea8e3b 0x1a9a3a4c6130d51 0x1d14220475d8ce6) (w 0x2e8c1ed87270ee6 0x11c4412885d10ce 0x1f045ae885687b7 0x2fa41bf836f10b6))) (q (q (w 0x1d7e20982808883 0x21844388c0f07b6 0x1d9603d80b287b7 0x21ac30e83db10dd) (w 0x219443687490c4a 0x2c7c42d43db8006 0x7a40f787e30f82 0x11c422083db03c6)) (q (w 0x21841ec861d10de 0x2f44432862510d6 0xc3ae886d0e92 0x1d9e30886a887b7) (w 0xe4c1cb80d90625 0x1e723bbc5ff0edb 0x1e0e03e8083015e 0x1a441b787770d51))))) (q (q (q (q (w 0x30243b383d30bde 0x1d243ae8bd107b6 0x1a4c436800310d2 0xf6e438869710b2) (w 0x176c2f6863710dd 0xa842208bd090cf 0x1a4433986a10c0e 0x14c21e88670d16)) (q (w 0x21404386bd0e42 0x117423084ad0826 0x21ac412885d07b2 0x1d044f08a150c4a) (w 0x78c2c78745147a 0x27bc2f285750fc6 0xc436886310d2 0x1ec5b0443d8aae))) (q (q (w 0xa84153807d0106 0x3cc30382cf038e 0x21bc27d86090c7a 0x1004207840710ce) (w 0x103e00185db0bda 0x8c442b87831335 0xdbc14882950f82 0x2f445f4807b06fe)) (q (w 0x1a8430382a1054e 0x103c34586910ce6 0x28f421e886108de 0x1d043a286c7142a) (w 0x1f8c0f1858f0e96 0x27bc2b885750bca 0x18942d583db0aae 0x6f4432886310d2)))) (q (q (q (w 0x21b434b885908b2 0xf6e00188710d26 0x103e0f480fd1639 0x1f0429887670a51) (w 0x18744378471081e 0x2184312886b07b2 0x10f627f800310d2 0x1292220c6250b55)) (q (w 0xc434843d0ece 0x2184610840e887b 0x179429885210f82 0xf6c27f843d13de) (w 0x219422c869310da 0x218c438800310d2 0x11741e5875e87b7 0x218417583d90aca))) (q (q (w 0x3fe0e480fe881f 0x99417e807f0e45 0x103c22e845f003a 0x1bdc50a83350666) (w 0x1f041d781010e0a 0xdfc42d893d10ae 0x21741a48be906de 0x21bc2cd81db104a)) (q (w 0x2f4413e846b0916 0x1e74430875d0e92 0x104c00185990926 0xbac2b283cb0502) (w 0x21c42b4869310da 0x101c348886307b6 0x1a4c43682eb0aca 0xc43885690b32)))))) (q (q (q (q (q (w 0x255203fc3db10c6 0x201442d893d0106 0x3cc07f834917d2 0x124c4cb86910f3a) (w 0x1fc3b38565080e 0x122c2cc81db10de 0x21b42b487490b36 0xc43884570d26)) (q (w 0x2ffa03fc86307b6 0x1fc558851d05d6 0xc434886307b6 0xc241a3407f90e2) (w 0x9f6614885a81ff 0xbae1e583cf0ac9 0x1f0417ec10110ad 0x15942f78bd087b7))) (q (q (w 0xf6a207c6110c26 0x15621bfc36f06fe 0x1a5403f43db8952 0x100427a407f90e2) (w 0xc2c1508392887b 0x11be25f865e88b3 0x21a430789ef1735 0x12b656f858e8917)) (q (w 0x153a294c0fb0385 0x2e6a2b2c451088e 0x18245bd45ab8ae2 0x27bc4378b9b08e2) (w 0x21a42ed840b0bce 0x1594252460f89fe 0x10f44f747238972 0x10f64348c070972)))) (q (q (q (w 0x12943a4c6110d49 0x1fc001866710d2 0x1f0418582fc8ebf 0x1284215865b0a62) (w 0xf5c42c853d0e8e 0x21ac1ec84ff0d3a 0x199c43286250bca 0x1d7c430807f0006)) (q (w 0x1c841e2805285fb 0x28544f08017018a 0x162c3a3874101ee 0x189443583d916be) (w 0x122c29885e50f82 0x1d7c43082fd10c6 0x1924412885d0be6 0xc33384ff10ca))) (q (q (w 0xbf641a80f780fe 0xf5e25287230b55 0x267c215c18f072d 0xdfc0868bd1100a) (w 0xc8c18588570666 0x122e1a4866705f6 0x2e6c3ae861917a1 0x16ae43489ef07a6)) (q (w 0x40442b85d5159d 0xdfc2d585310f82 0x128426a84ed01e6 0x278424586590cb6) (w 0x13fc3a587410dfe 0x21a41eb88610cce 0xdfc334858a86ff 0x183c346869b10b2))))) (q (q (q (q (w 0x1fc33384ff10ca 0x218c07b886d0006 0x1fc3338b5f05fa 0x24fc437437f8006) (w 0xf4c2fc8b9b0c2a 0x176c20585c313de 0x1a6c42c848b0d1a 0x1cdc37f87270eb2)) (q (w 0x128426a84eb0e76 0xc941ec86570cb2 0xf5c430837f10d6 0x3dc43682fd10c6) (w 0x1fc43484ff0cce 0x9f207bc8650006 0x9f65e88be906ee 0x75217ec071015d))) (q (q (w 0x7bc3f18805030a 0x12b21bbc1db03f6 0x1824309863704fa 0x218c34c886d172e) (w 0x176c347829710ca 0x1a9213ec6670d16 0x16ae5bd837f8c12 0x1f8c31b81fb0959)) (q (w 0x1a9c35285750c12 0x14243e0837d10b6 0x9f421e88610b56 0x176c347886508e2) (w 0x1fc07b86670d16 0x185c352427d8006 0xf4c30a8b9a887b 0x195c3cd84b513de)))) (q (q (q (w 0x17b430e886d064a 0x21a413e886f0bce 0x1fc07b86670d16 0x1fc3338b5f0006) (w 0x17ec32c40f78006 0x1a3c352840f0646 0x1c5429586670d16 0x18c407b800300fe)) (q (w 0x1a2c2f485ed08ae 0x3dc38a852b0cce 0x752001c00300fe 0x2de203fc097040e) (w 0xa4c2f840f78006 0x25c5ac81d684fb 0x2014158879d169a 0xac60ed81e903fe))) (q (q (w 0x1e740bd809703a9 0x7d40ff88050fc6 0xac204bc1db03d2 0x189c5ff42b189ce) (w 0xa02207c00310be 0x103c43844ad8842 0xf2c3388abc881f 0x24c0468a328b57)) (q (w 0x179630986a48b87 0xf4a2f3c50917e1 0xc5e0460f981e 0xdde3c983768cd3) (w 0x1aaa390c76707a5 0x259c2c646ab8b5a 0x1d7e1e585848e47 0x1e0e16882d50d7d)))))))) (q (q (q (q (q (q (q (w 0x9842e24825875e 0x4340e345e18bc2 0xd241db8a5a90cf 0x251610f83b6927b) (w 0x70a4a3c36b076d 0x1e6a2a1c4ed0a86 0x18ac19286570972 0x21b4333800310be)) (q (w 0x259e207887301ee 0x20144bcca871409 0x3cc1858857021a 0x1a6c276886310b2) (w 0x196425080dd0d32 0x278433483250cae 0x199c001885f0e82 0x2a824ccc0f710da))) (q (q (w 0x151c35349b1888a 0xddc62049d18cce 0x1bfc34d88590916 0x11a41ea84eb0e76) (w 0x170c34c886313a2 0x195c32c84a101ba 0x11f43ce8669064a 0x16342c581db08d6)) (q (w 0x21b44b388611332 0x217c439866701ee 0x21bc20788650006 0x20141588b068917) (w 0x200c09687c1085e 0x3cc001885f0242 0x217c31388349007 0xba44d448358006)))) (q (q (q (w 0x1e744b3c3b70772 0x209c23e87c110b6 0x16342c581db0562 0x1a6c3c48859136e) (w 0xc9432b866112de 0x218c25c862710da 0x21bc001885f106a 0x83c40242b190d6)) (q (w 0x24f4080810d0f82 0xc2c276885714b6 0x198432b86590942 0x1a6c4b7868310b2) (w 0x1d043a189e112b2 0x259c42d48278bba 0x1e7434d885906ee 0x76c04b847d0f82))) (q (q (w 0xc94413858d0b16 0x20d4431862710da 0x19a443582b110c2 0x2194001885f0916) (w 0x13e204bc86f081e 0x1a9a158c4bd024e 0x218c42c837794ee 0x2f444cf86990d36)) (q (w 0xc9432b86590646 0xa5c07b886d0cd2 0x103c43986670d1e 0x301a245c09709fe) (w 0x1e6c434893b14f6 0x19e451f80f710da 0x217c04b84ff0916 0x25e20788650006))))) (q (q (q (q (w 0x196a245c4bd09f1 0x188404b479b8cc2 0x1dea04bc00310be 0x2b7c2c8493d8e32) (w 0x12fc26649678c6e 0x1d863b08590899b 0xf4a4ccc6150d51 0xf3c30d4a23889a)) (q (w 0x20d641a88629453 0x215c0e1896314ad 0x4ac0798803100a 0x3641ef8a3309fa) (w 0x195c32f85390cc2 0x1f043158325186e 0x21cc21081630a32 0x153c51685511302))) (q (q (w 0x301c25c84ff07ae 0x25c2ab886510d2 0xc42f8835081e 0x294e56f863c9007) (w 0x1a9a52dc47d15ba 0x28fe51f8a738cce 0x58c0c78c5910ad 0xe5253ac5511616)) (q (w 0x170c1ea84690a9a 0x128425f86550f22 0x11ac3ce86c714ea 0x21642c88add0f16) (w 0x21cc34d882712de 0x21bc35386610cce 0x3dc43683250c42 0x2184334886b147e)))) (q (q (q (w 0x217c20788351006 0x25c2ab88650006 0x12a625484ec81ef 0x2c7c1dc837905f1) (w 0x80c3e0885b1392 0x30c22a6c79d03fe 0x5d40e845c38a32 0x18360ed860c8cd3)) (q (w 0xee4353832b187d 0x1d8a3c8c9c9076e 0x5d40bb8a330f26 0x7bc3e0880500fe) (w 0x76c3c8885b0402 0x1f8c2a6860d0fc6 0x3dc0ed86210c1a 0x217c43280970aae))) (q (q (w 0x12f427a40978006 0x263c1ca40f787be 0x183609181d28a9b 0x1d8e25c83df09e9) (w 0x25e2390c9c50e41 0x1b74276880501e6 0x278453a84a1097e 0x1e2c3c088590d8e)) (q (w 0x1a9c330896f0d36 0x1884435832510de 0x146c43988610c56 0x21b420787150a56) (w 0x167431384ff03b6 0x258441a85690b32 0xc42f809705d6 0x19cc347400390d2)))))) (q (q (q (q (q (w 0x167429589c4812f 0x3ec58842eb8b3e 0x1b7633786a6881f 0x2ac238ac0dd0985) (w 0x15a4243479188fe 0x1e4e15c86a4890f 0x1e23f1c11903ad 0x35c11e48038892)) (q (w 0x4ac0ec48278056 0x192c2fa825c906b 0x217e04a885690b3 0xe5a434c6991111) (w 0x217c0ea486b8546 0x25e60ba882a90bf 0xe6251fc35f111d 0x28542304a75854a))) (q (q (w 0x29ee031823e94ef 0x1af24bcc17712f1 0xf4a543c16d02de 0x20aa546c57d0af2) (w 0x2a9e442800f001a 0x2a9a561c185072d 0x2c8c1164aa78012 0x137426a86569597)) (q (w 0x62408881d895bf 0x27ce4f9896c95c3 0x153a54dc4db1535 0x2892577c55301b6) (w 0x82c0ea4a2581fa 0x13545e54af182f2 0xf6442783da9607 0x213e183839287b7)))) (q (q (q (w 0x30d2583ca1708bd 0x2214553493d927a 0x2c66244859c954f 0x2c9617783790775) (w 0xee2597c373076d 0xc3c1ca4b3185d2 0x1a0c4bb85c6969b 0x25644b745c78bba)) (q (w 0x20ac4c7846e92ef 0xc1c335865896ab 0xe5c06c839296b3 0xdcc1bc8aa696bb) (w 0x2d860b581c496bf 0x1dee18d877b0cc9 0x11a25b1c1f90fbd 0x15425b3c3eb0126))) (q (q (w 0xc9c1894b6f93de 0x13d441384fa96eb 0x354012824096f3 0xf4c26d855096f7) (w 0x2a8e0928aa2971b 0xc425ccc0d50481 0x2e7632f8657064e 0x2a4a509c1251425)) (q (w 0x256433f4ba78976 0x2f0625c865e975b 0x12e432b83270cbd 0x2f0c188865e9787) (w 0xffc5c64bcb8972 0x2e3627e84f9156a 0x2f461ce81f70759 0xeda358c18d0d61))))) (q (q (q (q (w 0x74a5eac2f90522 0x25fc1994bd9824a 0x1f3409287be92ff 0x2f860c681d497bb) (w 0xf4a5f2c5750371 0x11442c24be787c6 0x24925f4c6a70d4a 0x100427d4bed9472)) (q (w 0x174c1924bf18816 0x13e40148a9097f7 0x27bc5ed4a9189fa 0x16942ec8bf107a6) (w 0x7625ffc029004e 0x154a600c18901ae 0x26d2601c17b0aea 0x154a602c1290246))) (q (q (w 0x301e5ab84c309ae 0x3026002800b0269 0x186a605c66112dd 0x4a45cc4c0f8572) (w 0x2dba608c3450682 0x2dba60ec3d3096a 0x2fae1e5856d17d6 0x30862cf857912c1)) (q (w 0x2ce2611c6190d51 0x17fc1bb4c298cce 0x214c34686770d4a 0x1d241e984a50816) (w 0x199c32c865701ba 0x16ec352437795be 0x21521bbc66706ee 0x1a2c19185b90bca)))) (q (q (q (w 0x3741bb868f052e 0xdde33386590cae 0x20243a4c4751439 0x1182429c8950f42) (w 0x11d431e4c2d87b2 0x30c61528002985f 0x16424b3c47112cd 0xa583c471160e)) (q (w 0x4342764c358c52 0x202c0f687a2987f 0x5a43f64c419166 0x2c423f6c895101e) (w 0x11c422f4c43821a 0x24a41ec8462988b 0xb8c45f4c5191c6 0x243a64c538f6e))) (q (q (w 0x2262bc923001a 0x215262cc2dd05b2 0x20ba62dc2dd05b2 0x317e44f800d0012) (w 0x75a630c18f0731 0x27da631c117013a 0x18b413d4c658312 0x1864587427b859a)) (q (w 0x31a63178b0e98cf 0x8fa62fc00f18bd 0xe5a635c3970546 0x135c2624c6d8316) (w 0x3438f4c6f8a92 0x206400788190012 0x31ce31188bc98e3 0x31d6137811d068d))))))) (q (q (q (q (q (q (w 0x20ca63bc6291175 0x2741274c79813a 0x26463c4c7b8132 0x75a63ec85b18f3) (w 0x32066128c7f82aa 0x9e2391c7230d01 0x2860eb8a630142 0x298e0c3818b1065)) (q (w 0x216a641c0dd0aa9 0xf64457485b8c5a 0x8345fe4c859172 0x322626b84c0990f) (w 0x562541ca830b51 0x188c30d4c8b8086 0x1a941548451191b 0xaa2647c99f0d4e))) (q (q (w 0x1aa415a861b0c46 0x324664783cf09c2 0x324e2d685490d4d 0x169264ac09d03b1) (w 0xe4a64bc5d90c4a 0x11f44714c998646 0x61c4214c9b88e6 0x75a64ec89b0316)) (q (w 0x4646404c9f8422 0x9c63f8b789903 0xe4411f8347005e 0xbe08c8063030e) (w 0x81464084b90339 0x31d4631809d062a 0x19620cec363000e 0x144c3e74b7981c2)))) (q (q (q (w 0x18bc5494c759212 0x320623e896898ff 0x18b463f4ca183fe 0x2f660ba8bd898ff) (w 0x15f42ce844f0375 0x329625e8a929947 0x27404a80990021 0x32a61658396994f)) (q (w 0x2a8a655c12b1929 0x32ac11f84bb1492 0x292615282a3031e 0x22551c26f068d) (w 0xe62656c37506f6 0x17c1cb4caf81ba 0xe52658c18b03aa 0x21ea5bdc1d516f6))) (q (q (w 0x25942544cb387b2 0x25961ec88868953 0xc925bdccb116f5 0x186a65ac65f0c56) (w 0x1a941528cb788a2 0xcac64c8cb98d4e 0x6dc22980789977 0x29b45234cbd8366)) (q (w 0xdec1dd4a6d8016 0x2d3406d865a997f 0x1a9465b86a69983 0x32ee65d83b6996f) (w 0x330e27c8b770261 0x3316048808b0e3d 0x9a4663c0910599 0x124c1e94cc985be))))) (q (q (q (q (w 0x102c2ef4ccb891a 0x127a2efc68d0d1e 0x163a24ec49d0792 0x177431c449f88e2) (w 0x333602381588c73 0x279e27589e708b9 0x1a92667c0650329 0xdec1da4cd18ce6)) (q (w 0x33561c2859899a7 0x154224ac49507a5 0x1c1f84cd7830a 0x2ee2615c4c51856) (w 0x16403d4bb98a1a 0x100c05b80b3043e 0xdac1a040598792 0x22a428687c499b3))) (q (q (w 0x223c28687c299b7 0x141c28687d099bb 0x1f74284891699bf 0x144c3e64cdf99be) (w 0xd9c1dd4ce191d6 0xf3c24d4ce385ba 0x63411e4ce58796 0x338447c4ce78312)) (q (w 0x10045c04cdf99be 0x14243eb4ce189ea 0xb641da4ce99222 0xd0406a831499d7) (w 0x186c3564ced868a 0x1e2356c3cf0aee 0x6ec354805708aa 0x2c8c4dd4cef836e)))) (q (q (q (w 0xdd46384cf18792 0x7742944cf386f6 0x33d61ec8b1c8a53 0xe541cb82a31731) (w 0x1e64101881499ef 0x2a0431d498b9316 0x21ea67cc5571503 0x2a9a67dc88b08e2)) (q (w 0x269267ec2e905de 0x14544b04cff8ad6 0x2aa42cf4d018b3a 0x2f960bd8be49a07) (w 0x20aa54dc51b1535 0x1912682c111022e 0x13cc58146458572 0x2c0e06d8c6e89e7))) (q (q (w 0x3012401c05b1005 0xda45af4c05825a 0x262e4c58c4096bf 0x2c92597c21b165d) (w 0x4646824c41844a 0x2156007885498df 0x321a327c64f0ef5 0x4bc551477b822e)) (q (w 0x124620284909547 0x2faa2d5c3d10b55 0x95c65d43d187a2 0x177e51c85de97d7) (w 0x31a2536c18914d9 0x945ff4c698c52 0x4cc003813697ff 0x4de1878cc08267)))))) (w 0x6723b3c5710ecd 0xad430d419d800a 0x32ee52083b4990f 0x3306032854b086d)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,174),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(11,8296332496021207130562548075782162),(16,1035923583082487945),(23,532370741000900062143799582873),(26,3122240455364105195389349438561857214248787978),(27,7121280982050149761170),(30,62870636635062723996123271),(37,977373487780929670),(41,827043686533867342118183862342),(44,4219238909606520932819894937985166),(54,6383294111765882896523),(63,932332544577454225),(75,136903694680245),(80,69520872336584250657857686),(98,3813882065134267505692918882532686877061300258),(102,534854176828936409132123234440),(104,116560246309013),(112,1859759),(114,92918531571846),(123,8966090515553747280019),(124,1026942225773822109),(127,842273746773524627),(153,963870386419859607),(155,134156727574675),(184,10551947470165694996494),(204,981886983952629915),(205,12885540928),(206,4361178634399294756335854894129287),(218,544759207414955676838149693580),(224,2089306092920087586909012038434833),(286,91819019944070),(287,94018043199622),(288,98416089710726),(289,124804368777350),(292,14905419600110310195234),(293,106114617442447),(294,95117554827398),(295,99515601338502),(302,194621209395299),(305,1324087979945549830),(306,1324114368224616454),(315,819750800968704134),(316,1035923583082487942),(317,55012618834602977764950150),(318,1080992019110232241),(320,8929215044004330766538),(331,136905573990569),(340,1053937981860438154),(341,1053944578930204810),(344,1094493471136735379),(354,9150454355355659141272),(373,1121521666642018464),(382,53199119357155448965939336),(383,11289920815357093109778),(392,837769598330101906),(393,1089971177462849682),(394,1089973376486105234),(398,29319845686869884500394006),(402,15705358563),(443,1121529913650462902),(447,1998957),(448,7084382990303103352984),(450,1085492869623087313),(467,113643491678315715876069425),(483,14794739153262386675778),(488,14698586266),(491,9187573048775831920855),(493,284757342233196325944452268046),(494,12027736546106405347334),(519,16926990841650492131713038),(525,8892357587952868163744),(527,62871706699349633019265160),(533,120409073991839),(541,136902151168176),(542,16376537261),(544,16242270435),(556,1094503914618151085),(563,8302007728900404797600),(566,125359158403281),(567,1094498968963268755),(576,1026937277300465809),(578,123616354638624696635285538),(579,1085491219953025231),(581,1094493471136465043),(584,1089990971021205705),(586,8892357580805304320145),(590,1080987069898670224),(591,12987016787981905813536),(593,972895730502123655),(594,1121521666105204940),(596,284755528881373903497283764246),(598,73148129640483477639520461),(599,12470512453668838203410),(614,1094495670428213395),(633,119861331779735),(652,1026940026482163865),(660,10551785325185745502233),(673,846837428425006340030243004438),(678,1094477524124123270),(684,12618036865563303231567),(685,102815746990219),(690,130306826453197),(695,134156593627341),(708,129205166907531),(713,1121521666105114777),(722,16242262243),(724,1117027414004367540),(725,1121528264047395029),(726,136355885244595),(729,8929061901822569136274),(737,8412683683694915084441),(739,36574175471422335722389542),(743,8597223194669492920498),(751,9187577558973266985127),(752,13208413748962376736809),(753,29319845722928921511723030),(754,16376488109),(755,12618009843415447429145),(760,1080992019110232232),(770,708168201471936029885886365727),(773,1089988771796639931),(774,824246703410593939),(775,1121521666306441416),(781,1080994218401956012),(796,13577348635934797389872),(801,14765662413),(802,130307833077937),(807,222109201236019),(818,1675403390463148084),(820,5903674262249538740366),(827,837771247731761298),(847,1783488131715776570),(853,1117022464725639347),(854,9003092100538791796908),(855,14351864145614343323654),(856,8265127720761850642528),(857,14499438098204019736582),(858,14647012050793696149510),(859,14315123789751604543522),(860,2312442300355490579888528234397714),(861,14942159955973048975366),(862,15089733908562725388294),(863,15089887040847405711394),(864,3449143),(865,3023169),(866,3514655),(867,3547423),(869,3481873),(870,3547409),(871,3449113),(872,3547417),(874,3383583),(877,9150593972441799458873),(878,16309256373),(879,14499591230488700059682),(880,14794739135668052885538),(881,14499591248083033849922),(882,708168201471382084932696539167),(883,788217906391629963),(886,3350823),(887,3186995),(889,11326598117525976858630),(890,3350835),(891,3383607),(892,1292586425543950368),(895,3547447),(897,80273610948675),(902,3547457),(903,3219829),(904,1094477526137757862),(905,3285347),(906,1089988771796639923),(907,3318087),(908,14942313105852063088706),(909,15052993570294320398402),(910,136904768413877),(911,711649014735487006),(912,1058471271858864328),(913,36574286124867380446691360),(915,3481935),(916,3514703),(918,3187027),(921,136126074233601554334350604022784301588486),(922,289712427268365160154757873716),(924,3514711),(927,1035908187906162790),(931,29319845722928921377816598),(932,34155069304946488477171729),(934,1089951383434608754),(935,1080944184179867760),(936,70730278001249820706291850),(938,1292577078822649870),(939,599233709292125307270466224332),(940,3481959),(942,16711909557),(943,8265136760399987286172),(944,36574286156395326617550880),(945,8966104026902922125513),(946,4219246330294658328979492876402824),(947,15772377293),(948,702641815480746012),(950,1089973926376145066),(951,1802357),(952,1116972981198831736),(955,8929291613992276902068),(956,1053922586415644778),(957,87421443252359),(959,4316799350066922192914),(961,123616834470152191827386402),(962,3579064710499651502097),(966,3579060201952221806617),(967,122408203798455938494070850),(968,9187505493132019638479),(969,16376012973),(973,133604757094517),(991,684627416971264024),(1008,1094492920239800467),(1009,824246703410585742),(1014,7600896314770914394139),(1019,8486340030308973068315),(1025,111611974123661),(1042,8296297843674519892463142905856032),(1043,116009685147786),(1045,819735405792378934),(1047,837749804301860922),(1049,864771402066083904),(1050,968361341394993287),(1051,927821796849270862),(1053,963869287847886934),(1055,981864992377716826),(1057,1008886590141939808),(1059,1040449725516931207),(1061,837771247530205330),(1063,133603213615274),(1065,4178636939804741314811721683304474),(1066,1026919683100868776),(1068,194621410746467),(1069,15503720512),(1071,6715335506192166428726),(1075,10551929453568162258958),(1076,128655075008566),(1077,102816082509963),(1181,1094495120471548102),(1182,62476170255734852596722090179832643650),(1183,12322934001327489499206),(1184,196819561537603),(1185,196819561537571),(1186,106115221397649),(1187,136902151168160),(1188,3383655),(1189,19647258394216945615552526),(1190,1445673074652561430),(1191,9150621011627119288416),(1192,9150666047626010296409),(1193,36574286156398625823326246),(1194,19647110820264355939139598),(1195,12550815771),(1196,3449209),(1197,36573843362462369485094944),(1198,3088753),(1199,1292599621294161976),(1200,1026944424327389391),(1201,3088671),(1202,8486321976872633163830),(1203,34156139369260888915304480),(1204,299615645461932312132019552281),(1205,36574286124865180886564896),(1206,12986944725439260139551),(1207,13872496542763753201752),(1208,2892063),(1209,120409074057373),(1210,2454456314850465775970684909076505),(1211,15532703509397612847192),(1212,6715331001493094449206),(1213,2028448957264014187371642338213922),(1214,69519986937908557633470598),(1215,1697887849535651862),(1216,1058466873409683663),(1217,1026940026280878283),(1218,34156139369251542462447686),(1219,8412683683694915035271),(1220,14631256171),(1221,1008911880251637793),(1222,871575682010008341325995057232),(1223,1094477525801844870),(1224,1013397337400287374),(1225,968374535870169230),(1226,11437526296992653131814),(1227,118211527385238),(1228,16175038669),(1229,10551974489564368805902),(1230,1080959577744744497),(1231,16375980203),(1232,725165861937872960),(1233,995401077208334400),(1234,8412728728488691105946),(1235,136905506832562),(1236,869297544836251801),(1237,1013424278857842841),(1238,968361891486441614),(1239,968361891486449817),(1240,1026942225639629000),(1241,932341340871843994),(1242,963850593868234838),(1243,3514721),(1244,2892097),(1245,1085491219751575712),(1246,707150362641645626),(1247,6862904954082770862138),(1248,1026944424595808416),(1249,1026944423991443609),(1250,125359426871496),(1251,130305081319584),(1252,120959232483488),(1253,120410416455834),(1254,299616552525258912430752473110),(1255,36574286084320138514333728),(1256,1121529912576598219),(1257,1544765462205054998),(1258,1292563883072208918),(1259,1876188),(1260,8302021240798932779168),(1261,3449175),(1262,2810143),(1263,26599578080260235488083990),(1264,3383639),(1265,3088727),(1266,2547999),(1267,26599578134329822517215302),(1268,106114617548960),(1269,9150548936445525671993),(1270,1040432131183337622),(1271,125359158419656),(1272,9150593984536427307062),(1273,12654903332112488210463),(1274,14315123807345938333762),(1275,720663361889706131),(1276,229),(1277,842261101920067731),(1278,136905506881720),(1279,869297544769192109),(1280,133606032556210),(1281,16309330098),(1282,986391133402873998),(1283,8264983612170240573536),(1284,824241204979908742),(1285,842260551895662682),(1286,842269348257251467),(1287,132504104665263),(1288,136905506963634),(1289,986406526632845459),(1290,3383631),(1291,2892111),(1292,136905507012824),(1293,2744607),(1294,24181431293125797785845777),(1295,2941271),(1296,132504104575136),(1297,1067478470241165512),(1298,26599578080260235488075790),(1299,15705260218),(1300,1080994218402029740),(1301,123709354016928),(1302,990912328639307915),(1303,8486340029205837258813),(1304,13208413754460270542886),(1305,95667310641286),(1306,16309330130),(1307,102816619602090),(1308,16711983288),(1309,842274297670213779),(1310,3481969),(1311,9150404751430072582169),(1312,1116994424628682904),(1313,716158662750707862),(1314,1116998273120780461),(1315,8634062630277010899082),(1316,8080642281020750913695),(1317,68916704763853643288092822),(1318,65289669010057027776749704),(1319,1508759207657734176),(1320,7896039728446677811286),(1321,1589832797848731696),(1322,2028404384168011861222355525255174),(1323,13872496542762679066649),(1324,1116976274834137143),(1325,34155991763778151360233489),(1326,990912328639144095),(1327,986403778591932555),(1328,13872496542762075086873),(1329,7084391984856363483200),(1330,13872496541113814548536),(1331,29319845686895725909377038),(1332,7084261359569871495198),(1333,1026941125658230984),(1334,8634062628074900676755),(1335,1117027414004408500),(1336,19647258430258388293386262),(1337,16712098012),(1338,1058448728716075162),(1339,1860030631871299598),(1340,990912328639144083),(1341,94018647244934),(1342,74961296747737513472761911),(1343,1103514963975757970),(1344,1657445616735354928),(1345,1117027414004564148),(1346,2312442310028077872559061452996626),(1347,123615100291544634567647238),(1348,1657454966879428688),(1349,11806208973589243494429),(1350,1026944424931295389),(1351,9150449786876590481433),(1352,8486470663288824971407),(1353,8486470663288824971398),(1354,1013428127551529110),(1355,1094495120404332698),(1356,3449191),(1357,8412728729038447386839),(1358,1058469622188753101),(1359,118211594215559),(1360,1026942225639637192),(1361,968374537145409671),(1362,1103507267595632840),(1363,819754099772031030),(1364,1026944424662982860),(1365,968389382498336903),(1366,1013430876397363357),(1367,564568668109027016408521334934),(1368,1121521666642092236),(1369,9150449853405299318936),(1370,120410617782426),(1371,1026944424931451080),(1372,13872496542762007986201),(1373,136903694032953),(1374,75264635363109006095352008),(1375,1121515066820534441),(1376,1693488158186733624),(1377,120409073991837),(1378,1035929630799093894),(1379,8486326530506415587462),(1380,8855306449626147848336),(1381,4624946528242012128239033869631632),(1382,720663361889640587),(1383,1094477526070509718),(1384,123709555318944),(1385,9150598488137598763160),(1386,8412728728488221696160),(1387,8966176068551893532811),(1388,123709823721632),(1389,1013397337668722827),(1390,12987016787981636993041),(1391,133605831155925),(1392,986375739837407374),(1393,133603213631642),(1394,1094495120471548054),(1395,116011027349651),(1396,129207314784410),(1397,133605831188693),(1398,1094498968963555482),(1399,120960977551507),(1400,1013412731167154318),(1401,1013412731167121555),(1402,12986944727638752886809),(1403,16376406235),(1404,1121530462063894697),(1405,118211594494102),(1406,1053937981860438171),(1407,1080982122229792875),(1408,26599578134303431016529942),(1409,133055739748507),(1410,29319845722898681519357974),(1411,34155733468823776722681870),(1412,10551929440923711389721),(1413,1094498968359362743),(1414,1013430876196315281),(1415,8634067138824709456076),(1416,16926990841650492131688462),(1417,100616656593031),(1418,8855450584058294812829),(1419,120409074057375),(1420,1013430876330262673),(1421,1544788004408262688),(1422,29319698144468883111936022),(1423,106115221397657),(1424,240188175867049786649616834577),(1425,1026944424662892697),(1426,869287647553724561),(1427,134702725243050),(1428,29319698112917294823981078),(1429,65893357053015609914392722),(1430,10551803340134145040406),(1431,106115020071065),(1432,106114483224721),(1433,5756068777307792465944),(1434,1040449725517127830),(1435,716156463458951310),(1436,1099011914909311159),(1437,986376289995956366),(1438,5866758253904959512715),(1439,1589814654229102662),(1440,29319698112943136233275424),(1441,1292563883072307222),(1442,16926990841650492131721238),(1443,36573216146123571549315086),(1444,13577312604388730871887),(1445,26599578080272879938953242),(1446,133603213394067),(1447,61057026490673648194666635),(1448,869295894494970001),(1449,1035925232752582790),(1450,601707171482019217629267410998),(1451,986403780672577675),(1452,1121529913046163637),(1453,55917283791708376690819104),(1454,12550750355),(1455,869296444452053046),(1456,10551947455322220896270),(1457,5829873742162616893457),(1458,806232304901111955),(1459,7933036814230610911367),(1460,932332544376094859),(1461,13208413754460270772294),(1462,1950094376806252576),(1463,1026941125658214554),(1464,869295345343209638),(1465,1013428677374058641),(1466,1103514961828012178),(1467,118761685926023),(1468,134156727500975),(1469,842261101920075927),(1470,123708011643033),(1471,136904768421977),(1472,8486475169637500305608),(1473,11437373169657520209951),(1474,1121523865061089449),(1475,13577312604388260962352),(1476,1121520017039089872),(1477,8486331036855090659496),(1478,8412701704141543784598),(1479,136905506963666),(1480,10551929453568162258970),(1481,130307229155533),(1482,120960977551387),(1483,16712098028),(1484,98416425255046),(1485,136905507045596),(1486,8966135548799832473746),(1487,1099008066753142984),(1488,62870046267194771252543623),(1489,100949475365906288218857546),(1490,87971601760395),(1491,69521315270132641979064454),(1492,14765629643),(1493,10551893412126692425745),(1494,1896081971361939512),(1495,828762948696940713),(1496,120960977617101),(1497,123709756686541),(1498,990912328303329419),(1499,86441553801710807428620317),(1500,4464634531228745654297),(1501,133605831123122),(1502,24181431311140196295327758),(1503,23879015370781403396653070),(1504,1094498968963571890),(1505,1094498968963571893),(1506,102816283877533),(1507,8117288055794293702795),(1508,1914091971287842864),(1509,73450582456316567458594962),(1510,123708816728209),(1511,1053937981860438159),(1512,11806208973588706598929),(1513,34155069322960886986653713),(1514,72542670417323005469524112),(1515,1094475876803010707),(1516,968361891486474387),(1517,120960977576090),(1518,48060409819999336426815512),(1519,56830298133711607165589010378511294486),(1520,986376289995833483),(1521,26599578134303431016529945),(1522,986376289995956364),(1523,8523422700980582056135),(1524,1099001469012181148),(1525,8855306452925152616608),(1526,15369437304),(1527,118761685827607),(1528,128107534688406),(1529,1657454962584387664),(1530,1693474414291255352),(1531,1855604000876593208),(1532,1544855626588028984),(1533,15705333959),(1534,720663361621205127),(1535,40213893528338174648425382859871740039),(1536,986404327542382734),(1537,120410080534685),(1538,824246153117778006),(1539,599229175598864247485581377675),(1540,963870386017198219),(1541,13873054991866326212696),(1542,66495384587235043788128278),(1543,1080994218401956017),(1544,828762947891486858),(1545,120960976511003),(1546,120960976576587),(1547,34155991687204313848217632),(1548,12549775387),(1549,968389378673074311),(1550,8966144560948097646746),(1551,1933405),(1552,68917073748281311054004381),(1553,14765629613),(1554,972895731106177177),(1555,125359158263965),(1556,1121529913046163639),(1557,4908912642396202648349303235002568),(1558,12322888959833724805134),(1559,13577312602188029493265),(1560,15772115115),(1561,74054676273597726984421512),(1562,235),(1563,133605831139541),(1564,133605830860978),(1565,1067481768373346442),(1566,106114684526737),(1567,12617969311018801094687),(1568,106114214731921),(1569,26296202859679909463449614),(1570,12322934001327489499150),(1571,1040449725516685447),(1572,1974499),(1573,1040450275608510665),(1574,14352192925980401221638),(1575,8966104026352293486731),(1576,827016490278240978391219650574),(1577,8929021365024385925136),(1578,6775144348107096136484854834585618),(1579,8929034874177625145458),(1580,8412584591307564245127),(1581,68915892971992665942253714),(1582,1094495669891588250),(1583,8412553066109837049914),(1584,986391134678106271),(1585,788217906391621767),(1586,986376289995923603),(1587,71637488879305603310796973),(1588,990912328639283375),(1589,842269347921674374),(1590,102815747006603),(1591,716156463526002742),(1592,810742502202261534),(1593,105564861235264),(1594,9150566928848098377817),(1595,105564861186112),(1596,7084337941660231131200),(1597,815247750492995727),(1598,864778549428609088),(1599,968389380350853254),(1600,299615645461932298936269348881),(1601,986399381082292371),(1602,8486466149785069477952),(1603,1080994218401956011),(1604,995415378779332754),(1605,65289410570967669760229511),(1606,1067481768238899372),(1607,134156123463818),(1608,128657156038794),(1609,1117013118272561307),(1610,788217356300238983),(1611,1089998668676251814),(1612,102816753819818),(1613,1080977166776803345),(1614,8264857502583775559738),(1615,1013397337601654926),(1616,36574175471427282584936465),(1617,1013422626838913172),(1618,73450730012249808406995078),(1619,788217355763310608),(1620,102816082509967),(1621,968370137823658119),(1622,9187505475537685807239),(1623,950362337122140307),(1624,102815075917963),(1625,7600878270131204579382),(1626,1094503366406037682),(1627,134156526633132),(1628,9003092074696912765099),(1629,9150454355355390812312),(1630,51989713908682455394680970),(1631,1121502421899878560),(1632,1053963822531436699),(1633,65289927304997658451706002),(1634,6457072074813548388382),(1635,6494042137350181625991),(1636,788223404620783751),(1637,1026944424327389329),(1638,65289410570967669760229521),(1639,7490215850328657715346),(1640,16712040629),(1641,136902151110825),(1642,8892357587952868196564),(1643,990912328639144093),(1644,1121502422369714342),(1645,9150422813659485626426),(1646,9150404799260976144438),(1647,1117015867252736089),(1648,8597218685024632193230),(1649,869295345141883040),(1650,1080981022584717456),(1651,986380138286637190),(1652,8634085116382599127127),(1653,106115221545133),(1654,8929061902373466046630),(1655,8117342099539577962640),(1656,8892357587951592669337),(1657,9187347845151808798750),(1658,255044967790932805512935505942),(1659,842269347921715334),(1660,1657386791521091632),(1661,8855364996965891448886),(1662,7121262966551994310710),(1663,8412728727934975844506),(1664,68917073743778261719703712),(1665,8412728725739174199456)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2456446,get4 s2456446 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2456446 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x306a44fc89f18bd 0x1c0ca4c1b804a 0x18b44434195800a 0x3a40ba8cbc98bf) (w 0x317c42b40e98016 0x32f6314885698bf 0xed2682c0670555 0x1c13c4d0786c2)) (q (w 0x941a24279862a 0x34260ba860c862b 0x752685c1f50fd1 0x343e04c8d0d82ee) (w 0x307660e89ef1769 0xf3c26b849b0b31 0x4640e94d118796 0x345610483b69a27))) (q (q (w 0x3046608826f0479 0x345e3d6847511b5 0x24e24c8c0951321 0x24ca68cc92b0bba) (w 0x239a68dc9270bba 0x136427c4d1d8c5e 0x348606981969a3f 0x1ea3aac4190ea9)) (q (w 0x34c1ca445588aa 0x28dc57e83949a47 0x15a43544d2584ae 0x185c541843c9a4f) (w 0x1de03b82bc9a53 0xaf616683390725 0x24006800f0485 0xc0442a4d2b8b6e)))) (q (q (q (w 0x34be007823c9a5b 0x34c61648a37001a 0x34ce51b82bf0769 0xed2380c6e10e01) (w 0x65a69ac37b05ba 0x34de5ae839700ca 0xe5269cc5dd0cfd 0x195a641c1911906)) (q (w 0x12e45bb4d3b8972 0x59c0b286bc9a7b 0x35060c285529a7f 0x181a5abc43116ad) (w 0xc2c1c944418882 0x1c4401583428c0f 0xcac32c4d438616 0x2a0e54186a49a8b))) (q (q (w 0x351e2d68b030d4d 0x13e427e83ff1541 0x352e3158b0e9a93 0x16a26a6c5490981) (w 0x28a665b8a831452 0x152c69b4d4f8656 0x35463148cb69a6f 0x1a4218ac0270629)) (q (w 0x2a0a6a9c407080a 0x203a6aaca290572 0xf640624d5787b2 0xd941b78d2a818b) (w 0x18b42ff82a89ab3 0x19c54b4d5b856a 0x4ac5ee4d5d80c6 0x3c3df4bdd89ce))))) (q (q (q (q (w 0x1f4c00487d3001a 0x3400487789abf 0x2d726b0c91b001e 0x2411f4d63853a) (w 0x163448a4d65801e 0x188c0014d678d26 0x35ae333868c9ad3 0x35b646d841911f5)) (q (w 0x291a6b7c9c50b35 0x1a4c4514d7181ba 0x3ec3e64d738d2e 0x3cc27c4d75821a) (w 0x3c00488429aef 0x7d43ca4d79801a 0x15c03c4d7b83f2 0x21f203cc1bb036e))) (q (q (w 0x35d66ba87c301fa 0x35f60f281e90f59 0x35e26bfc00d0021 0x3c62b490d921a) (w 0x2e3625c8b8c98af 0x35e6200840b1275 0x36061fe84051275 0x354120842f19c1)) (q (w 0x34f449d865b0b9a 0xf4c4d884e115d6 0x2ad45c68a971af2 0xcd26c1c4b90aa2) (w 0x84c1dc4d85821a 0x362632585c49b0f 0x74a6c5c3071871 0x79c1d54d8d804a)))) (q (q (q (w 0x47c11f4d8f869e 0x4344754d91822a 0x1bd637a877c9b27 0x36562de85b90d15) (w 0x117c1ec8419124d 0xb8c1dc4d9788c2 0x366e185865a9b33 0xaa26cec0d509f1)) (q (w 0x26aa301c0e10c06 0x95c55949ab8422 0x367e0bb89b49567 0x367c0ea4da198c6) (w 0x368e1528ac29b3f 0x5e45bdcb7b03a5 0x369e17188609b4b 0x2bc26d4c7830ef9))) (q (q (w 0x5f44da4dab812a 0x36be0be83949b5b 0x2b3a4fbc17513ed 0x13fc4b64db181e6) (w 0x36d625f8a789b67 0x2b326dbc09503a9 0x18a44794db982ee 0x36f631188f49b77)) (q (w 0x167c2cd85791995 0x1fbc6dfcbcd1646 0x7ac0f088eb0f52 0x1f3447781db03de) (w 0xb5c6174dc183ce 0x1f344fb87ee985f 0x1ea44da81fd03ee 0x76c04a809d0132)))))) (q (q (q (q (q (w 0x19a608886689b87 0x371632f8bbb0981 0x7dc3e68da10fdd 0x75c0ea80d303fa) (w 0x20ea6d0cdc303b6 0x86c1dc4dc386f2 0xb7416c883a9b8f 0x12b26e3cdc7165e)) (q (w 0x1a3a256c3cf0ace 0x3452335c66b06ea 0x4243574dc986ea 0x11fe23f8b229b97) (w 0x20ea61ec2e31879 0xedc16e82d90646 0xc8c5074dcd8772 0x163c3048c1e9b9f))) (q (q (w 0x1c2c51e89b70c76 0x1a6c4794c1f8e12 0xade15b81b29ba3 0x374644b86291ba1) (w 0x1a9a6e9c62f11ad 0x14942cd4dd5864e 0x137c0dd4dd78836 0x16742938cca9bb3)) (q (w 0xdcc5be4ddb8b36 0x377e19586a69bbb 0x2fca6f0c47112d1 0x19842cc86a308d6) (w 0x1b1c5d54bf389fe 0x372e0818dca9bc7 0x2ac26f2c375076d 0x379e2ce859f0afa)))) (q (q (q (w 0xc426e8cdd110c1 0x19b43534de981ba 0x37b624b859c9bd7 0x12526f7cd751021) (w 0xcac352448f891e 0x35ac205827c892b 0x102c613427d93fa 0x37c64fe8d6b14e6)) (q (w 0x19cc2f8840b0d1d 0xc0c61c4df38e3a 0x1a0c26786648607 0x19bc41d44cf8cfe) (w 0x37d631488609077 0x37de479869b112d 0x18e2237c30d08dd 0x2c3a1d3c5dd074e))) (q (q (w 0x18b44304df989b2 0x37f611087ee9bf7 0x21826edc2271bb5 0x1f926d0c8111b42) (w 0x1bcc17f4dff86a2 0x156e151855a8de7 0x5ca60ccc190665 0x13c20b9c6b50da6)) (q (w 0x1bca369c3bd0782 0xeba063c239018e 0x2e421a6c34d05a6 0xe8a379c10d1686) (w 0x14f458043a38e02 0x1c064f08c3e8a7b 0x326c3d384710f69 0xd3c0808a709c03))))) (q (q (q (q (w 0x136c20585349c07 0x1f0a29ac68f0d1a 0x1f1a346ca59147e 0x1ef251fca59151e) (w 0x2a3e2738d750202 0x65a6b2c00d1ac9 0x24c2702c00f001a 0x2152703c6950d32)) (q (w 0x31a704c2ed05e6 0x1a644884e0b8636 0x238434988e49c1b 0x315e4918c569c1f) (w 0x384646c869911c1 0x384e3dc83510f3d 0x30ea5e4cbc90db1 0xd02300c0670c02))) (q (q (w 0x1a4c48d4c3b847a 0x24e434989329c2b 0x33c27280f09c2f 0x11c4529849e819f) (w 0x139627280d094a7 0x38662b185610e35 0x386e4638699119d 0x33b270ec0cb0efd)) (q (w 0x16c433e426d84da 0x150429e4e1f8b6a 0x1b1c4f085428a7b 0x16322a0c74b0e82) (w 0x241a29ec5410a7a 0x150670389030d26 0x6e22a1c1811b59 0x1c0cb4dad80e2)))) (q (q (q (w 0x34b41ca4e07800a 0x240078d7e9c43 0x388e07581b69aff 0x36ba61dc2411875) (w 0xc640634daf8612 0x389e03580b09c4b 0x2c2714c6931041 0x80c3cb445388a6)) (q (w 0x9d41264e2b83f6 0x38be089871e9c5b 0x38c619282750485 0x38ce50a89e10189) (w 0x38d61a885070d05 0x38de49786991209 0x73a71cc3d90b91 0x1ffa0e7c117011e))) (q (q (w 0xd444734dff9bfe 0x3c3b44e3b90f6 0x2cf271ec00d0012 0x3c3a74b3d82ee) (w 0x25ea71fc00d0012 0x25ee47e883d118e 0x1fa2010c28d0041 0x604419428d83c6)) (q (w 0x390e1598d649c83 0x391644f869b1ac1 0x35cc453869b1261 0x28a417888549c8f) (w 0x1a4c47942f193f2 0x2f4a725c8f71c93 0x2382726c41902d6 0x2d82727c8950d36))))))) (q (q (q (q (q (q (w 0x24ca5b0c55d0df2 0x2022728c8a90d36 0x1e5a729c81d0d36 0x32da72ac1e303da) (w 0x1a644844e5784ae 0x1a644804e599266 0xee272ec9271cb7 0x1a6c4444e5f844a)) (q (w 0x2d8c3cc4e6190ea 0x1a5c4104b639caa 0x202434e88129cab 0x39960ef87f29cc7) (w 0x399e3d081690f2d 0x229e34a869d114d 0x39a60f781e90f8d 0x229c44c8697120d))) (q (q (w 0x7bc10087bc9133 0x1f3c34e87c4914f 0x21fc34e8874920f 0x3f4284853c9cd7) (w 0x1e541748d5e8a7b 0x1eea736c1ed03d2 0x1f7a737c1e903c6 0x39be73787bd03ea)) (q (w 0x24a248fc91f1c7d 0x144c4734e3f87b2 0x38a440e4e718f96 0x39ce1b280969c53) (w 0xe4a73ac2e91b0d 0x27e46968e779aca 0x1f340ff87a89cf3 0x35fe3d78d7e9cf7)))) (q (q (q (w 0x35ec3dd81ff0f2d 0x357c0fa8e3c9af7 0x39fe00084ae9cfb 0x163c738847112a1) (w 0x1ef24a8c5870b1a 0x1e52738c1ed03fe 0x39c6738879903d2 0x3a063ec81f50ff5)) (q (w 0x39f46af81f50fe9 0x238c65088de9cfb 0x3a0e3e588e70f4e 0x6cc0dc84e301dd) (w 0x3a1e5f688549d0b 0x3a2610f82e90765 0x2292745c8551421 0x2f7a746c92f0d36))) (q (q (w 0x1e2c3c086c713c2 0x3f435386611572 0x3a3e0128ace97bf 0x3a46450869b124d) (w 0x335c1ca83d10e29 0x254238ac1850aea 0x58c2ab81c312e2 0x1a24a8c5550a9e)) (q (w 0xec415b4069888a 0x175e2eb84fc856f 0x14e2749c21f1661 0x17541924e95879e) (w 0x49c09782429d2f 0x9b6129826c9d33 0x34ba692c3011a49 0x14e2697c00d0012))))) (q (q (q (q (w 0x13f41ff85d3186e 0x1e4c65b4e9b89f2 0x225434e88d88f27 0x13f41ff853891b3) (w 0x32843d04e9d89f2 0x3a7e45488a1114a 0x1aa42d486191bf1 0x177446f4ea18d4e)) (q (w 0x29bc68f85a89d47 0x3a966a486a69a3f 0x33b217cc2b905f1 0x38f213ccb8b04f2) (w 0x33a44794e3d8fea 0x2f860448be099d3 0x1f12753c12917f9 0x28d45c64e9f9d3e))) (q (q (w 0x1832754c4b9031a 0x11146604eab8312 0x115615d84549983 0x2f72067c32d019d) (w 0x16e46c1432d8236 0x2a3e1978a8e8b73 0x36e2334c2050cd1 0x3546914bdd840e)) (q (w 0x3a612b80e89a47 0x39a25bec37916f9 0x15dc3534d839cda 0x1661fe80589b73) (w 0x3442694c2571a51 0x8646df44d589aa 0x36fe0ef8e4c9a23 0x24f269bcd37072d)))) (q (q (q (w 0x83c4d6493d9c3e 0x39b61048b3a9c9b 0x33c2074c20901d1 0x19b46dc4cf1879a) (w 0x34ce1b08d329b73 0x8fa5b0c1e316c1 0x1d42756c1290246 0x291c26184d7079e)) (q (w 0x1eac2ae87968ea3 0x3ac615a8d649d5f 0x296a73bc8551ced 0xf542084a5b8bba) (w 0x1f5c65089269d67 0x394434d87b3125e 0x3ade15982a89d6b 0x352275cc361076d))) (q (q (w 0x35b41ed4ebb9606 0xed21edc8db11f6 0x355c40d4d6d86ce 0xad41788d6c9aaf) (w 0x27e41cb83951d62 0x119458742f19506 0x15a42cc44658a9e 0x1f6c34b87c49adb)) (q (w 0x2d1c7338be29d7b 0x1f5c34d87c49ccf 0x153c1868cce9d7f 0x1eaa760c65f0aa2) (w 0x1aa2761c7a10d3a 0x303e2b484ad181e 0x28ae2cf8a2b0a6d 0x225a569cad30936)))))) (q (q (q (q (q (w 0x6041204cdb99b6 0x3b161cb839316ba 0x37662bc8dd90b35 0x1ef2763c1e50f2d) (w 0x7743fd4b339666 0x260c1404ec9903e 0x7747634ecb8b3a 0x149c20d4ec79666)) (q (w 0x11d4616441b8b36 0x1b4e36988c49d9b 0x3b3e479850d0fad 0x25ba768c5690b39) (w 0x243a4aec63912ba 0x23ac48a891107b6 0x3b4e16e800287b7 0x8ba76ac3090481))) (q (q (w 0x64c0c2824d0122 0x358c21582bd072e 0x141c44d4ed7853a 0x34c19f4897912e) (w 0xe5415f82a3032e 0x14343ea42bf8726 0x18b40014ed991e2 0x1eb473288149db7)) (q (w 0x3b243ec4b6396c6 0x2fbe1ea8bee9ccb 0x9b2764c62910e5 0x12e42a7426d86ce) (w 0x1f6c0ee87fc9dbb 0x312e62583d29dbf 0x3b866aa82c1146d 0xbc475881cb0579)))) (q (q (q (w 0xed468383671506 0x72419f4ee393f2 0x355469683951a66 0x3b8c1d882d905ba) (w 0x1c542a04ee393f2 0x296a772c2e3045e 0x1cfc3b880110a0e 0x4744da8a070e9e)) (q (w 0xb3c77181db1dca 0x34c51b82a305c6 0xe541d88d33067e 0xb7416c8d2d1aaa) (w 0x1d5a503c9f90006 0xafc60785691762 0x34c53f8a070446 0xe546998675067e))) (q (q (w 0xb746aa87931a5a 0x3b8c4fc83b105b2 0x17744b342bf8006 0x1cfc3b88843106e) (w 0x365c48443b18e9e 0x1d044b58a1511f2 0x380435385910cc2 0x8bc1ed81a91d06)) (q (w 0x337c1d880911dae 0x1f46b1834903b6 0x15a475043b180ba 0x18bc1d88223032e) (w 0x3ac46b182bd00ba 0x2a0c73c82f10c12 0xed4683836906ce 0xc4fc8ee3057e))))) (q (q (q (q (w 0xcec6a38a90857f 0xbc47588393057a 0xed468383671506 0x18a44fc862f1dc2) (w 0xee475c8d54857b 0xc31482bd057e 0xa745b88e78857b 0x181c1928c390592)) (q (w 0x188c15e86290616 0x15a476042bd8006 0xbc65d78b8a857f 0x240215fc4b9057d) (w 0x19621d8c8a10d3a 0x1a9469585bb10aa 0x7c43cc43db8bca 0x17967638b330fbe))) (q (q (w 0xc31482bd1c8d 0x30ec2508a5e8ceb 0x73409484ed059a 0x27841a280f30392) (w 0x39143a082dd04ce 0x38042c88df7144e 0x24420e6c21303b6 0x20de44d873f8d36)) (q (w 0x85c1078cdf039a 0x18bc5eb8ceb057a 0xc31483250606 0x3a7a0e6c3b70cea) (w 0x84c31488371d6a 0xd2400182bd042e 0x3912503c1cd06d2 0x281c4f48a378c52)))) (q (q (q (w 0xaf40e6836106ce 0xb8c1da41cd8006 0x281e72a880886cf 0x296e44d86971229) (w 0x244a52fc6971149 0x2cce49b88f50a0e 0x2dc649c86971151 0x2ebe0ed834917bd)) (q (w 0x2f5e1ec84711639 0x24425efc89b112a 0x2f7c34d88e117ae 0xd141338e4497af) (w 0x3f475f836919d6 0x394c7488bd701e6 0xc9418181db1bee 0x225c4544bdf9d1a))) (q (q (w 0x1a6c2838910912f 0x2f7c44b8e511bee 0x154c68282cc97bf 0xb74133816300fa) (w 0x12847228b011cce 0x2ebc07e8ec119d6 0x394c5138ebf0ad2 0x18a40ed8e511bee)) (q (w 0x8ac11482230606 0x18a43178bdf064a 0xaf400181cd0cea 0x394434d8ece975f) (w 0x8a45d78c0f99b6 0x19d4314862f17be 0x7360e68003057a 0x28da5d7c2dd0775)))))))) (q (q (q (q (q (q (q (w 0xc4f48ce3057a 0x3b020e6c1cd1d72 0x38042ab821f0426 0x20dc0ed85910b1a) (w 0x198433e8789136e 0x3a4425c8d3b0bba 0xc9415e8e51144e 0x19d431781cd0c52)) (q (w 0x2e344844a378006 0xaf451b8e8c97bf 0x391251bc0030c52 0x336e75c89e919c6) (w 0xc31482bd146e 0x316c14d8854946f 0xfc46758d790806 0x28d427c833b067a))) (q (q (w 0x12e45e08d3d1276 0x289a14dc2b10606 0x18bc14d83038c52 0x18a419282bd0cea) (w 0x28dc27f8003039a 0x19d415f8a268537 0x7343148325057a 0xa6c11182170006)) (q (w 0xc31482bd19b6 0xa6e31788e2839b 0x1aa20e6cd690399 0x15fc2ce83b90c8a) (w 0x73676d81cc857b 0x359215fc1ed15b9 0x10c454b43f1853a 0x196c26e8e9c8ceb)))) (q (q (q (w 0x12f4158830d024e 0x39a4453880a946f 0x338e0ff87a299b7 0x329a682c1870c19) (w 0x1efa63ccc790406 0x62c5318d338402 0x336c0ed8c7903aa 0x34160ed8cdb1a0a)) (q (w 0x355644882010f89 0x25f6185897d159d 0x2b1e1848127158d 0x76c08c8c7903ad) (w 0x28ec56280fe9b2f 0x8344fd40ff8226 0x2b164fd8d969477 0x2b1272ac1211411))) (q (q (w 0x25459b4ac583b6 0x399e314892e966f 0x12a273cc9350d26 0x36bc41944a98aba) (w 0x2b146824daf8ab6 0x3a8615186069d3f 0x301c21886931175 0x22bc45f84a91162)) (q (w 0xe5c14f8e208953 0x1fa40be8e40853f 0x298e531880b03c6 0xe5c1ca8309047d) (w 0x39061858dc49c43 0x38ba70ace151245 0x5e43b44e2f8232 0x155c2f14eb5830e))))) (q (q (q (q (w 0x178e2aa85530942 0x20fa671cce30f8d 0x183475cc82f0d3a 0x38bc0e94ec19cc6) (w 0x1332717c7bf0e3e 0x18347608a070aea 0x141c27c8dd0940f 0x7d43e34ec189fe)) (q (w 0x5dc0eb87e90232 0x202a763c05d03b6 0x3014504428d851a 0x4643dd4c058312) (w 0x60c3ef4ed782ee 0x17476b81d69dc3 0x3b5c7708e629daf 0x36bc25487e89daf))) (q (q (w 0x178a254c00b15c6 0x1a6c45888bb0862 0x22bc25488910d3a 0x2640ec80f31326) (w 0xd7c6f088d88953 0x289c1d889070c4e 0x10bc5eb8e9091b3 0x374446c85e30862)) (q (w 0x46466f84a919ee 0x2640ec899301e6 0x12a60018587039a 0xebc1908da9099d) (w 0xd24190c67f0756 0x16bc2d983450c92 0x250c5188b6b04be 0x1a6c63b45af8bba)))) (q (q (q (w 0x10bc5eb48d99122 0x31de2c385e30862 0x18e26d4c6291ca5 0x98c16885c510b2) (w 0xd6435b86e90ea6 0x1abc35986bd06ba 0x250c70f896f0d06 0x252451e89591282)) (q (w 0x17743a087450e86 0x10c42178e4e8d67 0x163423885570aa6 0x414359442f8b22) (w 0x10bc0268c770216 0x25063148ebe90b3 0x391c4918ae90a31 0x13f42e284b90c96))) (q (q (w 0xd141ea825f09f6 0x37444a081210b5e 0x1a0c1a4835f10b2 0x2c19785dd12de) (w 0x1d044a4874b0e1a 0x10be217874312b2 0x10bc2d7c6291d21 0x10be46c83031b52)) (q (w 0x12e4325c6291c8d 0xc0c4a081211d82 0x10bc28385131ba2 0xc0e684a910d6) (w 0x12a6259865a885f 0x3a8442cc6290a81 0x2ba646c89438326 0x2f5e317862917ad)))))) (q (q (q (q (q (w 0x1acc2c884711c9d 0x2f5c729810b020a 0x37442c3862f0c52 0x4844a84105865e) (w 0x391c25c8c7f01e6 0x19431786291ca6 0xc4a18303031a 0x141c0824121885e)) (q (w 0xc0c0c681211ba2 0x250c02681cd15d2 0x250c2d78003085e 0x1efa082c003085e) (w 0xc241cc41219caa 0x39043a6442f854a 0x16be121883f0d2a 0x1ace120823f0731))) (q (q (w 0x1a6c4a8c6290ef1 0x4ec1c34ae9905e 0x48461d80e5049e 0x2f5e3598ae88243) (w 0x31de45d8693117d 0x39063eb86930fb5 0x3956448869d1161 0x3a86192846f1c8d)) (q (w 0x2f5c71083030c52 0x2c02181c1050006 0x2c2c250823d1b62 0x1a4c4a84db18486) (w 0x63c38f8db10e9a 0x58c4da85af0a0e 0x2c2a2d7c12115d2 0x36c0c8885901c2)))) (q (q (q (w 0xd242d1895292a3 0xd0c32f866104be 0x192c2d1c65b068e 0x19845ad464b8bba) (w 0x24ac517865b0686 0x22841d8869702fe 0x2544760864b1172 0x16bc06c80d301b6)) (q (w 0xc0e681050606 0x7ec0f787de820b 0x7bc717428d851a 0x4ec1468daf0ab6) (w 0xc0e0ed8d05158a 0x16be45681ef101d 0x206a325c5750aa1 0xa324a9c8b903de))) (q (q (w 0x28be6828ac50302 0x5dc0fd82010f75 0x2b160058d971d8e 0x12e0ad804b02ad) (w 0x5f45adc1ef0e3d 0x20ca682c28d14c6 0x1b9c5744b5b96b6 0x365c699460d8c1a)) (q (w 0x17742d14ae99066 0x6241d8c8990762 0x2ba406c80d301b6 0x76c74f860d158a) (w 0x23640f78da88b47 0x2362181c00b0606 0x2f5c7108a0703de 0xc0e14681db0606))))) (q (q (q (q (w 0x3b5c306c1ef1ca9 0x6840ed8a2f0306 0x36c0bf83b091b3 0x34145ad80d901a6) (w 0xa3409d830311b2 0x73408285a319b6 0x11c05841058006 0xe641858e788607)) (q (w 0x1a6c73343b18546 0xec61d885a3914a 0xc1d88e210b45 0x25443a743b1820a) (w 0xc1d885a31286 0x2b8c49c4105820a 0xec634e86951152 0x301c34984311265))) (q (q (w 0x24240058ae31272 0x3b2472843b18762 0x21ca1d8c3b111b3 0x396434e88a9085e) (w 0x3882503c7711212 0x2e8a517c1050762 0x10b4473849f142e 0x15442aa85570826)) (q (w 0x28bc7288b71097e 0x23e41d88771140e 0xec6082892d126e 0x1a544548ad71271) (w 0x1a564848e590d3a 0xe5c18582a71c2d 0x19d45b84a07872a 0x19d634a8a071ca2)))) (q (q (q (w 0x22a45b8869d17bd 0x19d43b881271c42 0xec608289250762 0x19d60c3818b0ee1) (w 0x3fa34ac94310e5 0x1f7434a877112a2 0x19d441188f90a7a 0x3fe08289090762)) (q (w 0x1a543b88951158d 0x3fe08283b101fe 0x3fc0c881930ee1 0x41446c83b1020a) (w 0x34245ee877081ff 0x7bc3ff87b91046 0x3fc0ed81fb0406 0x3fe0e681051182))) (q (q (w 0x416033800b180d 0xe5a1d8c86b1c41 0x572082ce21020a 0x22b21ffc3ff0806) (w 0x1a4c493453d990a 0x35a407f46759256 0x9340728e448d2b 0x21ce09089b48fff)) (q (w 0x2496273818d1809 0x24ae06c80db0cbd 0x25463bc869b105d 0x281e10182010f29) (w 0x298c0c581fb1d69 0xa340c08d04945f 0x18363068e6294c7 0x1e8a562c1fb0ed1))))))) (q (q (q (q (q (q (w 0x2b1e71587e903f2 0x1f2a15ec2230579 0x6345b44ad783ce 0x2da6151839895d3) (w 0xc92254c66d0951 0x12f432f4b718c4e 0xc241ca4bd7861a 0x301653f86a697bf)) (q (w 0x301e0058193180d 0xa02682c4290a9d 0xe1a140c3cf088e 0x90461d83470232) (w 0x93e12780e5047a 0x2e9a5dac18d1769 0x64c2a94ba7824e 0x3a643f04c3b8852))) (q (q (w 0x29e22d2c5a50486 0x341458747e18976 0x34163218aa894f3 0x1c82699c2d7182d) (w 0x2a3c6f747218a36 0x365e6dc8960951f 0x2dea6d7c14913f9 0x7dc3ca4db1831e)) (q (w 0x2ff60958bfc9bdf 0x2cda70bc1750371 0x12d45874e218236 0x7f43cb4e2b879e) (w 0x4942454e2f83e6 0x37be6f787ba8917 0xd2731c3e509ed 0x2f9c49d40358d9e)))) (q (q (q (w 0xa5c1c0865897cf 0x30bc44543818d1e 0x166a733c87b0f3e 0x8442cd4e9f8a3e) (w 0x135c270865c9d6b 0x61c0c5874e8cbb 0x270655489c09d83 0x2b6a763c3fd09e9)) (q (w 0x38bc6f74adb8316 0x3b2651f88769bdf 0x3b5e014802509f5 0x1e5e0f581e10f2d) (w 0x204c770c6991039 0x1f446be88149dc7 0x16bc46d4d7d9ce2 0x24440f788ba8b5f))) (q (q (w 0x3b960f788b09ce3 0x204a773c2030f65 0x39c440e4ee59dca 0x204c0f087f09dd3) (w 0x1f1c0ee880a9dd7 0x79c3dd4eed8fd2 0x22ec10087d69ddf 0x363c07d894c9de3)) (q (w 0x3b9e77389109b1f 0x281c3e881fd0f59 0x3bce77288fa940f 0x1be623986f91755) (w 0x167a51aca351895 0x3544254c4b8926 0x2af66ca8abc9097 0x173634585cd0cad))))) (q (q (q (q (w 0x2afe1bd8abf197d 0x2e822e6c5cd09e9 0x7847774ba19dae 0x3bd616e8cbe9ddf) (w 0x170a5d7c379175d 0x2dca2e1c9ab07fa 0xf944c349ab8926 0x2dce7788910930f)) (q (w 0x22c43f881fb11f5 0x1fcc0f088149de3 0x289a146c28d1166 0x27540e14ef78712) (w 0x3bde61a8ef693ab 0x1d7a77cc77d099d 0x11c440f475f8792 0x4bc2514efb901e))) (q (q (w 0x22c40fd87f08947 0x196419d83809dfb 0x2fc419282eb1b5e 0x27f44e285e9080e) (w 0xbae333868b1b2a 0x338e5038ce31165 0x35f2625c22b1895 0x27126d7c1db1b32)) (q (w 0x1a6448d4eff8a36 0x3c0e34683ae9e03 0x1f7a65fc2ef197d 0x3bb477787bd03e6) (w 0x3bbe23a8c169ddb 0x3c16183829d10a9 0x330a590c4731641 0x156c2a64d9d9b3a)))) (q (q (q (w 0xe5c78283948a9b 0x9d40978ace9e0b 0x18c0be823e9e0f 0x167a784c60715c6) (w 0x8246d24f0b8a3e 0x5f411f83929e1b 0x15362ad854d131e 0xe4c1cb8181131d)) (q (w 0x2c860f68b209e1f 0x2e02788c1a90771 0x366a26dc4d709b6 0x3be2789c4d709c2) (w 0xe7c4ac82610d7e 0x363c36b89d50742 0x7841a8852901f6 0x3be661a8a2684c3))) (q (q (w 0x23fa78ac1450365 0x1a6445d4f019e02 0x167c10a87b29e2f 0x167a78cc46b08ea) (w 0x34ca78dc493042a 0x1ecc2ee8f1903e6 0x1fe4493892f0fae 0x3bbe16b8eee9e33)) (q (w 0x24143d585dd03ee 0x3c6434c87f11202 0x3c7678b88b09e33 0x28fc78d8e591e32) (w 0x3bfc4e2857b0b86 0x3bbc3d94f199e02 0x177413087d71356 0x249c49781e102d6)))))) (q (q (q (q (q (w 0x212448c87f9103a 0x3c5c32483510d32 0xb5c4aa4f1f9cb2 0x17d431c4f218106) (w 0x252451e8b6b0beb 0x2554382870908b6 0x17741a88f03182e 0x18e66ce865e88b7)) (q (w 0x71c3bf8bad0dad 0x1c1a5d6c0fb081e 0x38c1d5813d0d9e 0x1b2435b8039073e) (w 0xb545d680870d5e 0x59c790845b05a2 0x1f3c07d826102ca 0x7841a8883d11fa))) (q (q (w 0x1eaa01cc9090bba 0x177401c89ab1dde 0x2404482835103c2 0x240c48488b11026) (w 0x192478c8f1f0fe2 0x38446b48e1b1dee 0x3c044e283f31dfe 0x21a443f40399db6)) (q (w 0x1ada01cc03901c7 0xeac16882d5073e 0x2143868dcb075e 0x127c18e8b610e96) (w 0x2074497816b08e2 0x1a6442489190ff2 0x3c5c72c83511c1a 0x22ea09ece1b051a)))) (q (q (q (w 0x1eca130c7f903f6 0x25a416b87d71c42 0xd442388a530006 0x22ec493892f0bba) (w 0x4f470686991266 0x1444287897a827b 0x25641d58683073e 0x1d0c16882d50e1a)) (q (w 0xd4424f8a530e96 0x240448288fb0bba 0x4f43f889091162 0x1a641308e0c827b) (w 0x161421c813d1de2 0x35a47088325186e 0x38c2ab80391db6 0x1f7c0fb87988073))) (q (q (w 0xe661a8038827b 0x1f5a1f9ce0d11f5 0x1f3a22dc92712d2 0x116c34c890112d2) (w 0x39641f98e3708e2 0x15340014585947e 0x1614434c9870d93 0x15fc2c18d691c22)) (q (w 0xe477c89f9184e 0x161661a80e31db6 0x240648b81ef1045 0x240e44081ef100d) (w 0xfcc0f78ee11dc9 0x161477c81db1b4a 0x241661a80390afe 0x76c6d2886919b5))))) (q (q (q (q (w 0x22dc4598c270b0a 0x15fc77c8583120a 0x11c422d40398072 0x236a2c2ce370d32) (w 0x31d44b548699d06 0xfcc72c8e010b0a 0xb041da834910d2 0x2e0410986550726)) (q (w 0x3846c58539058a 0x92c72645858cc2 0x76c2c24905841e 0x3846c58905058a) (w 0xa8c703823e8b0b 0x12f432a8393072a 0xed40aa83b8920b 0x197c29c830f18b6))) (q (q (w 0x2fa42c289051702 0x188c07084db1b16 0xe44fc89c50c5a 0x1e4c65d45859df2) (w 0x1a643e74909996e 0x1614001497b8fae 0x170c56482c48b0b 0xe5251fc3c9042e)) (q (w 0x242409886551c0e 0x101c32885d894a7 0xee42cf82770f26 0x294c114898716fa) (w 0x28d427d84bd147e 0xf2c1f1862d0c3e 0x27e41e48aa91896 0x85c2e182c484ef)))) (q (q (q (w 0x2cac1c944078792 0x2424482863889f7 0x27a47028f048b87 0x18c42e1822916fa) (w 0xc946c584071ad2 0xf243af8aa904ee 0xe477c89f90b0a 0x222c3a4879e84ef)) (q (w 0x30d413b4407900e 0x102c54f85d884ef 0x195474d8d9d0262 0x6a45a683950ca6) (w 0x15fc484866f058a 0x3c3a2c2c61f07c6 0x261c1dc89a90566 0x160c2c2821b163e))) (q (q (w 0x16164fc8c271e1a 0x39641f98e0112d5 0xed46ce834909fe 0x242416086610caa) (w 0xe5c1ca8d690c62 0xb140ed81a9043e 0xc946c58f0d0afe 0x3be401c82770b0a)) (q (w 0x26a41598ec48b0b 0x86c58f89870772 0x170c61a85848b87 0x27e413b8583184e) (w 0x2c8201ccef90072 0x147417542778832 0x1616148827c85d7 0x244c3d68dbf1029))))))))) (q (q (q (q (q (q (q (q (w 0x170e47d87f31222 0x18b41928c3717d1 0xc01c82eb0cce 0x18e66958e8a85d7) (w 0x2fc2175cc3505d5 0x85c4e28e070262 0x2af426b85cc8ca7 0xee4329875f17d2)) (q (w 0x3ac43c9839716ba 0xa5c1ba837d07b6 0x114425289fd0d16 0xbac6b486a513f2) (w 0xbae01c86671df2 0x52412081810365 0xc3c5f88987028a 0xc9415d8a110702))) (q (q (w 0x17a42f68df1196e 0x199c4fc84a50d16 0x114607080028703 0x309c2c1838106ee) (w 0x3c441cb438193f2 0xdd41ed8eb10f26 0x2be434585ed0702 0x27e461384a51be2)) (q (w 0x199c1758583172e 0x29ea01ccef90072 0x3bfc57186070946 0x2f5c59c85bd138a) (w 0xbae513803908a2 0x65c6a1802f1565 0x181c03181210552 0x188c6248bd715c6)))) (q (q (q (w 0x2b8c0318606805f 0x18c455188730243 0xbc18584e71db6 0x2a4a017c039144e) (w 0x44c5eb85a50ba6 0x1c0058a37097a 0xbe01c82eb005e 0xf4c15489871565)) (q (w 0x27e40908aa31a86 0xbc2c18f090c0e 0xe4513830b1e26 0xbe01c81cd186a) (w 0x30a478381210485 0x44e3338d9b097a 0x35644fe84f30685 0x366c089832508b2))) (q (q (w 0x3be43338c290616 0x4f2017c039005e 0x136c61540398f2e 0x8fa089c02f1702) (w 0x4f61a38aa3024e 0x44a175c6c70385 0x2a3c4034113956e 0x277427843819aea)) (q (w 0x21ec621880e87b7 0x310c443445991ae 0x1f0a26dc8f11036 0x1db2279c7bd1886) (w 0xfc22c1c3b506ea 0x334c2c1837513f2 0x20c0e343f1876a 0x2bdc26a84c08b07))))) (q (q (q (q (w 0x18bc3338657026e 0x1b1c2c1413781c2 0x16965f7846089ab 0x252a2e6cb370005) (w 0x1d32329c08305ae 0x34340eb812b024a 0x18a443847498412 0x21ce04e88708f2f)) (q (w 0x1c121adc35b0d7d 0x8c4057490594ee 0x277650d8c449297 0x70a50dcc1f075d) (w 0x2f607a813f017a 0x1dec0e981750e99 0x2243a640f5967a 0x3d43db4a35811e))) (q (q (w 0x1f6c0fd87fd0406 0x76c0f788210402 0x45c5ee874c81eb 0x1ff43db80f50222) (w 0x7ec10188210fb6 0x21c207ac1ef0402 0x28de0ed8d0d0132 0x44608b81110e99)) (q (w 0x7540bc8b3b1131 0x294e1718870947f 0x1edc0ed8a35147d 0x28dc08887db03fe) (w 0x75404a8870947f 0x7fc3db8a3f01a6 0x76c51b81110fb6 0x11413d8870946f)))) (q (q (q (w 0x18c02b8a53015e 0x45c088808903aa 0x7e43ed87b70232 0x76c51b87fd03ea) (w 0xeea088c0f5117e 0x22fc62980af029a 0xbbc62b4a378f6e 0x51407580af1d12)) (q (w 0x28dc43841438286 0x1edc3ed806b00ba 0x28fe1b98c56946f 0x11b417482ef02c2) (w 0x50c05880af0376 0xdcc4a24a779246 0x1ff403882ef18ae 0x28fe1bc8a3e94f7))) (q (q (w 0x1c453d8a8f8766 0x1d34012801f14ee 0x1f6c45f80d3146e 0x2a3a51bc7fd0f6e) (w 0x294e3fe8a5300e2 0x1ff452981430365 0x315c07581b28287 0x2ae54780ab05de)) (q (w 0x2ac0388f151d11 0x1edc3fe8a370286 0x7a40f681e30fb6 0x22fc0ed81111042) (w 0x2d4462b40ab81ea 0x50e51f811181d6 0xeca51bc1b31662 0x28dc0a18157015a)))))) (q (q (q (q (q (w 0x1edc3fe8b31147e 0x74c41081ed03c6 0x2ac07a88bf03b6 0x1145978c56815b) (w 0x28fc0888a3f02ae 0x78c3db87fd1d26 0x3d445f81db03da 0x21cc3a640f58156)) (q (w 0x4460eb805d02ea 0x7e43db8b3710e1 0x3d441081110ffa 0x2b605581db015a) (w 0x74c0ba8a3503ad 0x7d441087b70ffa 0x2b43ed81e903fe 0x21c2055c1db0156))) (q (q (w 0x6bc05840ad9b32 0x2b60ed80ac81eb 0x2454088c57f0b39 0x315a0a1c1db0156) (w 0x6be4f48dc91dea 0x21ce202862f15a5 0x2742278e170e99 0x21cc3a48aa90132)) (q (w 0x2ac48a81db035e 0x2b43db81e51042 0x50c23686330fb6 0x24d2056c8711246) (w 0x2452056c0ad1ad2 0x2b42cd80ab0afe 0x2b6055891503b6 0x166c0a1c4dd0d4d)))) (q (q (q (w 0x76c4918ccb0aee 0x7c43db80ab122a 0x6be05687db0ffa 0x61c03d8a350161) (w 0x103444c8b7b1962 0x16744e285690af6 0x248c73a81af0b3e 0x2084055891503b6)) (q (w 0x1ff40f887b71dbe 0x21c2056c7db015a 0x21c20d7c74d18c6 0x1d260ed83b905b2) (w 0x76c3a48a3f076d 0x26ac3db40ad815a 0x27143fe852d03ee 0x2ac48a89230afe))) (q (q (w 0x376a3a4c0ad117e 0x1d2405589151246 0x208422781b490e7 0x1edc0fb87fd03d6) (w 0x166c4918b2310e6 0x2ac48a874903b6 0x76c2ce80ad117e 0x6d63a480ab122a)) (q (w 0x6d40bb8175035d 0x7ac0fb88210ffa 0x22fc0ed88730f6e 0x3c6c5464175815a) (w 0x15fc3fe41af8b36 0x22fc0ba87db03e6 0x6d60558915015a 0x6d42ce81431995))))) (q (q (q (q (w 0x20843db87fd035e 0x1f6c0f381fd03e6 0x245405688bf02ea 0x2ae49181db0156) (w 0x2b621184ad0a81 0x1b5c4ac876f1571 0x2ea4554414386be 0x25645fa41759246)) (q (w 0x166448a41af8dae 0x1c820dac46b08e2 0x285c23044239246 0x108a256c4710b22) (w 0x1bd417f44238a2a 0x83c0e946f58cca 0x1d2669b84408e43 0x1e0425089e109d9))) (q (q (w 0x22660f287c690e7 0x22fe18483910ea1 0x10bc0c880d7148d 0xc2411e40d78322) (w 0x10be1a2834304de 0x1d4250bc9e31571 0xdbc1a14a358c5e 0x28fe3148a46946f)) (q (w 0x294e23486271981 0xa53bc3d91259 0x11142194a7b8c5e 0x111664c876c8867) (w 0x70a547c2710005 0xb9c0014abd8702 0x1a363468ec885cf 0x2662569c5690ead)))) (q (q (q (w 0x332c2ce4af98af6 0x8842cd4b21842a 0x13543954b2b8afe 0x104c557845f01e6) (w 0x82c2cd44d58106 0x33843454aaf8afe 0x1a1e34384108d17 0x10ac03382a1148d)) (q (w 0x2ef2033c18f0aaa 0x153c5b7841302c6 0x13c460a84628543 0x1b5c36c89db0e4e) (w 0x2efa215c867021a 0x153c5b7841302c6 0x2ce60c5829e966f 0x1fca59ec9ef0d4d))) (q (q (w 0x2a2e459889b1516 0x2d4648a86931221 0x178a5b0c5570b1d 0x32643474b7b8a12) (w 0x79c6c7468f8ce6 0x2eb671d88ac96fb 0x2efe28680fd09d9 0x15525ebc1e71611)) (q (w 0x37743e64be9885a 0x7e40f888af11d6 0xec05b4bef83ee 0x28ec4da4bf58122) (w 0x204251dc77b17ba 0x2b6c4da4c1f9b82 0x23ac4088af30ef6 0x1f3451d881095b7))))))) (q (q (q (q (q (q (w 0x28ee475820103de 0x2bce0ed8da70771 0x7ec0f08adb0f99 0x2bcc4578dd103e6) (w 0x37446d5886095b7 0x22bc60f8adb0fde 0x2b6c3f78a3b15e6 0x28ee5798dd1115e)) (q (w 0x20440ed86691b3d 0x1ea40fc87ef03da 0x19a651d88eb1cf6 0x17402f83971ba1) (w 0x20444fb8669136a 0x1ea40fc87ef03da 0x76c51d88eb1cf6 0x19a60bc8dd080bf))) (q (q (w 0x204402f81170e42 0x39ec0f688af0fde 0x1ea4475820303f2 0x19a40e9405f9476) (w 0x2182334c1db022e 0x20440f588af1b8e 0x19a651d87a90cd2 0x77c4088c6310c1)) (q (w 0x1ea40ed86690fde 0x363457846699476 0x251c0e6472182f2 0x20443908dd095b7) (w 0x1fbc0ed805f03ca 0x1ea433487cd03e2 0x76c56d405f9476 0x1c860bc83968cd3)))) (q (q (q (w 0x7c40f287ef1022 0xdf41ba87cd1c86 0x374451d87a911de 0x76c1dc83b70522) (w 0x27ec63689b495b7 0x27ee6e8805f03b6 0x77c3f78543072d 0xb1472189fb1022)) (q (w 0x17c51d87a911de 0xedc14886691ba2 0x27ee56d81db0772 0x20440e980e90269) (w 0x1f343f781e50a86 0xedc4fd837317de 0x17c51d87a903b6 0x106a02fc6691ba2))) (q (q (w 0x3682074ccf1151a 0x1ea402f88af03d6 0x940ac405f9476 0xec05c80b70356) (w 0x150e66580b68837 0x1a0c1d786350b21 0x1b544ac87050e82 0x1a6447446358dae)) (q (w 0x3c24fdc1850cd3 0xd245bf44e389c6 0x1c344db83af12da 0x14a23b9c7750ee6) (w 0x21f440883811686 0x164c4fe496d8f9a 0x27ac1a787cd1477 0x2b6e45788ef10fa))))) (q (q (q (q (w 0x155c2b4849f11d5 0x3741894af380be 0x26ae29689aa9687 0x2cc25bfcddb138a) (w 0x1ea25f7c9a9044a 0x85c10988eb1902 0xdcc6e14c1f80be 0xeac18c86b89857)) (q (w 0x1dfc33f878b0e1a 0x1712621c2d505a2 0x1c244a48a3d0bea 0x177462183af0e0a) (w 0xbec0618a1111f2 0x23dc02f883911da 0x17745608cb68187 0x1e0431988f9148a))) (q (q (w 0x2bcc6e945c58692 0x1bdc4db85c514e6 0x18a46fd88f10dfa 0x30c19a45c590c2) (w 0x1a6447485c50662 0xd2431488f3064a 0x23c4457838910fa 0x374443088f71bf6)) (q (w 0x23cc19280c28b8b 0xcc419a862911e2 0xe9c47c40c38712 0x1a9c53986090cc2) (w 0x18bc46b8af30d52 0x23cc34c88e9074f 0x1c143c083ab0c52 0x1bf437b8a3d136e)))) (q (q (q (w 0x23dc02f80c30df6 0x11c42c840c391e2 0x13fc29788eb0beb 0x18244b346fb80be) (w 0x14bc2ed8b9b11d6 0x27f46b5857109fe 0x23cc34c88e915b6 0x1f34317862911ae)) (q (w 0x171406189eb069e 0x21f402f88f71bf6 0x30e4578dd110c2 0x14be43086291c95) (w 0x1bec6e945c58c92 0x171406146fb90c2 0x1a9c33889608187 0x63c33445c58b32))) (q (q (w 0x23bc69a8f051737 0x1f3453e8c1e9887 0x19a253ec8f9041e 0x19a66218a7d1b62) (w 0xee44f48beb14a1 0x20ec3c94a51876e 0x27945d5483b85b2 0x18bc17d88d70662)) (q (w 0xd244d4829d0726 0x3c140b1883b076a 0xed241dc8ef00be 0x8bc41d82dd06f2) (w 0x19a440880a314a2 0x6842c388f30c66 0x23e466f8a648147 0x1bdc782878106f6)))))) (q (q (q (q (q (w 0xe044ea833502c6 0xed440882250692 0x17c1718d871b32 0x37ec47888ef10fa) (w 0x39246e8886111ee 0x25a241dc5870186 0x34d41da88f90692 0x3c124f2c05f05ba)) (q (w 0x371c3e689e513f6 0x1ea423e80a30fde 0x23cc477887d1076 0x218447b8dfb11e2) (w 0x28e0618e491ba2 0x242447c86611399 0x1f346fd88f10c66 0x23ac10b82290702))) (q (q (w 0x4dc43e80c30146 0x374447b86330456 0x23ac0618e4910c2 0x351472140a38146) (w 0xedc1dc83930522 0x37ec19280a31b9a 0x21844778e4911ee 0x218431480c31ba2)) (q (w 0xdf4649854e8147 0xed41a4896d15e6 0x1fbc297830718b2 0x104c20c88e9030a) (w 0x18bc3d488d717a6 0xbec06c89b50122 0x23cc6e8886111de 0x1b543a0805d1bea)))) (q (q (q (w 0x20440b1807d038a 0xb2c1c940c380be 0x30e6e888610186 0x19fc1c082eb0f15) (w 0xb741da83491856 0x198433785dd1aca 0x17c5088cb711f2 0x23c4408863311de)) (q (w 0xa746fa8dfb064a 0x4de4308dd10726 0x3641838c5b0599 0x218447781370722) (w 0x58c051825f1ba2 0x30e6fa8e4b0186 0x37446fa8b9b11e5 0x19a447840c38186))) (q (q (w 0x3744430887d1bf6 0x37d47258df511e6 0x1e045608c8e826f 0x17741c083330dee) (w 0xed447c83491856 0x3c1447882dd1a6a 0xbec477887d1bf6 0xe5c151829d072a)) (q (w 0x4dc6e888610186 0x34d46b240c39bea 0xa7465b83271452 0x37d40618e4a826f) (w 0x95c3398cb68187 0x10664778b7e85d7 0x7c6048c910a85 0x75416680d3026a))))) (q (q (q (q (w 0x23bc04a8991042a 0x28e051825f10c2 0x20441c08c190a51 0xb3c6e8887d0146) (w 0x1f32051c4190f9a 0x27ac1a789fd0df6 0x30c457887d0692 0x4d41d383aa826b)) (q (w 0x1a646fd88e911e2 0x1d043b587811c96 0x22bc430805f0e0a 0x167209ac5f30186) (w 0x1bdc36a80a31bfa 0xb5c3d481350be6 0x30c457805f075e 0x18dc5a4846b11d6))) (q (q (w 0x235c57986a90c12 0x1a6447488610c5e 0x198433f8787147a 0x18bc46b8af30d4e) (w 0x23c42ee869911d2 0x1a9a051c8611bf6 0x19fc3308dd315e6 0x23a4051870712b2)) (q (w 0x37ec47885dd0d32 0x256419040a390c2 0x28c3a587430e1a 0x17c41c88ed0bba) (w 0x37ec4788693115e 0x94478240a38186 0x195c5398549196e 0x23bc05188f90cce)))) (q (q (q (w 0xc9434c88e90c66 0x37444308e4b1bf6 0x15c453940a38be6 0x28c1a489eb15b6) (w 0x17cc725869911d2 0x28e4308dbb0186 0x2a0a061cb270d49 0x8740744135892a)) (q (w 0x28e0518dbc81d3 0x2182027c04f02e5 0x42469f40a38146 0xc8604181c5038e) (w 0xe9e1ca8afd0725 0xe5432f892b1a99 0x152406d84c08833 0x399c43b449589ae))) (q (q (w 0x14be03e81c48983 0x140628085050e35 0x13ac265864d0cc9 0x12e418944cb8efa) (w 0xa4472145058976 0x74a2a1c3b9076e 0x3154029466592f2 0x38cc27583c5094e)) (q (w 0x1a7434d8a1513c2 0x14e1ec85910e82 0x54157831f14a9 0xebc05e813f0506) (w 0x2552141c1c70282 0x27d218fc68d0702 0x21ba1e2c47708f6 0x207c3da80830536)))))))) (q (q (q (q (q (q (q (w 0xe5214dc2170456 0x15a435385510b5a 0x153c667855088ef 0x2d744a1874e88f7) (w 0x129e164826f0762 0x39e2334c36b0399 0x247a37dc4a7159e 0xeaa3e6c36306da)) (q (w 0x3b045b442838506 0x1bec09181290e9e 0x23d450b8bbe8247 0x19645e084a10cc2) (w 0x1a4c71b89350cbe 0x24bc49b834901c2 0xcec091881f0c52 0x48e3e687d90df6))) (q (q (w 0x48c1b2836f123d 0x1f364a683aa8247 0xcec091829d0725 0x1c4473c41238df6) (w 0x22c2091c4a70246 0x39417b44a79dd6 0x39a445942f7849a 0x1fbe53a80028df7)) (q (w 0x20e61a483b50db5 0x15d466b818518b9 0x20545488d929077 0x23ec166818f1926) (w 0xccc34c825f01e6 0x19fc3c586ff0662 0x244c1cb82fb0bba 0xa741c9862f121e)))) (q (q (q (w 0x20e4432862d0c46 0x218644089171222 0x17c2437c5ff191d 0x131c257487d8816) (w 0x8c2263c4ef09e2 0x1ec05a80b3008e 0x23a62b4857513de 0x71a20fc443083d)) (q (w 0x11ac22f872b0d8e 0x117e41080ab0b32 0x117c2958b471271 0xf4c47b87db01fa) (w 0x128425b84bb0452 0x20c4918551134a 0x15a457784131042 0x95c097876c88bf))) (q (q (w 0x1aa430d8c87132e 0x64c72344b7832a 0x16643cb84b70e9a 0x33541e9859b0446) (w 0x248c2b484b11552 0x12dc26a8552896f 0x1664625846b0f6e 0x23944918aa907a6)) (q (w 0x12c441085690156 0x13565c986a8896f 0x107401a472b8ad2 0x14a41aa8bd30dae) (w 0x1ff40e6888d01f6 0x154c49a822302c6 0x2be43ed89311da2 0x108c68281751272))))) (q (q (q (q (w 0x1cac27f851d0a3e 0x214421c8b0d0f6e 0x2394491892111a6 0xd62b488210156) (w 0x15a42a78aef096d 0x1e5c21a4175806a 0x5d60ba803500ca 0x5d42a8845f096d)) (q (w 0x2aa42cd822b0f6e 0x15a44728923006a 0x5d658d84ec806b 0x57220ec5751a81) (w 0x86466644238086 0x12de58a849888bf 0x261a395cc351c8d 0x82c56c47978792))) (q (q (w 0x15fc10e859c91cb 0x332c5ea83b891db 0xa477c5770b2e 0x282c6db485990b2) (w 0x79c20748f18ef6 0x103455048f3869e 0x31b247bc15702b6 0x31d458248f9854e)) (q (w 0x6a407a490983d2 0x248e11280b881eb 0x250e08683db10cd 0x1bea329c1eb0ca5) (w 0x336c3e8881503ce 0xf643c68b50929b 0x19d47258e411c1e 0x18b43a88e2902c6)))) (q (q (q (w 0x474184830b0c5e 0x4a40018629025e 0x255618588591daa 0x1e464b087910b55) (w 0x10de2b4857b086d 0x10dc2cc80ad1561 0x28e4318879108d2 0x2714611860e815b)) (q (w 0x325c2f585e90012 0x1e462bd8c228c1f 0x15ec354856510b1 0xe5a4b6c3cf0986) (w 0x242bf829d032e 0x2b4c6a985ef0b32 0x2ac434885ab07a6 0x183c056862f12da))) (q (q (w 0xcf418083090616 0x28e4016812f062a 0x3b54094833b12aa 0xec2056cd69186a) (w 0x216405680050326 0x1d22056c0030616 0x345c48942a7854e 0x198439143159c02)) (q (w 0xcf67508a268677 0xec6144858519d9 0xa2c2c69d11f5 0x11d423045ab853a) (w 0x21ec4b08de688c3 0x183e4f680028bdf 0x13ba3a4c2e30775 0x255628488fb8202)))))) (q (q (q (q (q (w 0xd0c67582671a59 0x18a4727496d868a 0x199c3c949978c5e 0x27361118946936b) (w 0xa4cbc9970005 0xba421d49e584ce 0x349431282f093d7 0xbc6683830106c2)) (q (w 0xd04133826f1a61 0x28e4675896d015a 0x99e4cb81cd06d6 0x33641b0c0ad0689) (w 0x99c001496d86d6 0x265e137800284cf 0x203a013c0271d1d 0x34ac50049f595ae))) (q (q (w 0x181c691823e93f7 0x3842ea897c9403 0x348c1a38ae31256 0x181a2eac30b000e) (w 0xc2c1a380030592 0x25f615180028593 0x2f8c4574a17847e 0x239a457c80b0f8e)) (q (w 0x35945eb836f0286 0x235c5dd84190656 0x66c46e880f0f96 0xa7431780e116f2) (w 0x58c303830b04ce 0x4bc08e8d4315c6 0xb240908a010252 0xa7c504419b8006)))) (q (q (q (w 0x12945f884a3170a 0x15c45ed429f87a6 0xc24056829e8593 0x187c34a8b50853f) (w 0x323c57b8c87000a 0xc041cb85a91506 0x150416483d1072a 0x29ec45f48d795c6)) (q (w 0x235c14f8105000a 0x150470a83d10592 0x4161cb8ae3072a 0x1e3421783710fb5) (w 0xa7e22b83d90c62 0x58c14f8a7b1c1d 0x2b4725818f1c52 0x19d408285410326))) (q (q (w 0x2ac42e28ad2853f 0x3b6c14f42c98ad2 0x150470a82c9122a 0xdc42c98422853f) (w 0x344010815c87a3 0xdc42c98715068a 0x188c14f4021815a 0x22068c0031c8e)) (q (w 0xdbc06b823f053a 0x97c1a08347059a 0x301c31d85c9059e 0x1f420985f70bf2) (w 0x252451e8c2d1746 0x127c3a08745142a 0x385449a863108e2 0x2ac72385411262))))) (q (q (q (q (w 0x392c33a8e0f07b2 0x58c3c68e4081af 0x2e2c0828e2906e2 0x182c1d3825100ce) (w 0x150438e80d70c46 0x19d470783d91c8e 0x35a033c5571c96 0x19c2f6840b1ce6)) (q (w 0x24541e987570aae 0x3442a08e150592 0xe9a033ca7b1db6 0x3adc1778b2710aa) (w 0x34617a879305d2 0x266458784d90ead 0xa7e0d7852881af 0x141c1a881af1721))) (q (q (w 0x102e12b876c85eb 0x15a46b385071229 0x64c3a644238aae 0xa74160876489b3) (w 0x315c30d80c28b8b 0xed2061ccc90816 0x252a305c3f1026a 0xf242e2807b0926)) (q (w 0x107403dc2c1053a 0x30c1608c870c16 0x10d404187b7007e 0x35a42a0862f1c1e) (w 0xcbc0de83c9000a 0x30e03e8e470006 0x24401f818500f5 0xbec3db83950726)))) (q (q (q (w 0x31dc479834f1e42 0x146b489350a82 0x390407d8e47037a 0x346201fc62f1c1e) (w 0x18ec31b82cf07e2 0x245462284710bee 0x18bc707803f006a 0x71c36c8a3d0e4e)) (q (w 0x261c72080fb0186 0x24d44988e150a82 0x6f41e480ab1ad2 0x16fc7238003065e) (w 0x321c205861a807f 0x2a0c61986a480f7 0xfc05140c3826a 0x18b433a403f865e))) (q (q (w 0xc7201fc003007e 0x155c0b1891508e2 0x31a4707875115a6 0x35a449a85410c5e) (w 0xc1e480050156 0xfc27384c3021a 0xc7201fc3cb000e 0x115c238875102c6)) (q (w 0x130e00380050a82 0x2d0433a85f916d5 0x10c01883d507ce 0x7143ed826f00fa) (w 0x58c07980fd0006 0x383c3a884710986 0x1c0028d69126a 0x15a448a85070aae))))))) (q (q (q (q (q (w 0x1d044a4874b0d8e 0x19c49c8e4b0846 0xfc44683cb0792 0x29ec2a089310156) (w 0x19c53d875680cf 0x19e1e583c90a82 0x19d40488ca10f6d 0x24d4137862d0062)) (q (w 0xd7c001812f1ad2 0x24e40e6891518ee 0x39042528aa9081a 0x19c1f289870946) (w 0xf2470a803f111a 0x1d445ff8630807f 0x4a40ec809f013a 0x19e0c78007000a))) (q (q (w 0xe5415482570625 0x28d21f3c007000a 0x19c1cb83e71492 0xf2c01f8821031e) (w 0x35a47238e150a82 0x1aa201fc007000a 0xfc4f78d6900f6 0x19e72385411c2a)) (q (w 0x385401f89ef0d51 0x27bc03382810a82 0x19e2a08e15007e 0xe5201ec03d0f6d) (w 0x111c351800716ea 0x385401f89ef0aa6 0x1cca1f3ce470a82 0x71416a82d10206)))) (q (q (q (w 0x1c3436383af0386 0x3464330867f0f16 0x24e41a8862d0d4e 0x234c42883170eba) (w 0x2ac6b489351242 0x385401f89ef0026 0x38a40b18003111a 0x31dc2a08e47031e)) (q (w 0x16a435342d19c1e 0x385401f831793de 0xf9c1688541079e 0x1dd46f187b6881b) (w 0x115422686370166 0x3b5c0da86a90c12 0x17c414986850532 0x1405589350bb6))) (q (q (w 0x18ea0dac62d02c6 0xb5c01e42938ee6 0x2e2448a84710526 0x182422a844d1d62) (w 0x1db435482cb0582 0x103435381b5000a 0x35a449a8e0f05a2 0x385401f89ef0156)) (q (w 0x38a40c2800300ce 0x150472383e7031e 0xb041f8403d98ee 0x314c3638320836b) (w 0x143c1da87750e36 0x1d841958b490a22 0x6d449c85a91a32 0x2dd448a839308e2))))) (q (q (q (q (w 0x1a9c01a86090cc2 0xf41d2862d0d52 0x38a43fe862f1c1e 0x10e41f3818f030a) (w 0x234c4288e47079e 0x2ac6b489351242 0x385401f89ef000e 0xc033888d0a82)) (q (w 0xf4c2588c68806b 0x27bc0338003006a 0xd62a08e15007e 0x2a8c18083cf062d) (w 0xdbc6118c56807b 0x2a8c2178301007a 0xfc4f78005025e 0x391c01a85411c2a))) (q (q (w 0xd414086a8806b 0x150470a803f13de 0x2c3c2588c04806b 0xfc4f7800707a6) (w 0xd453d85411c2a 0x6445ef40358006 0xfe0c884d8807b 0x21aa033c5ad0d4d)) (q (w 0xc2a08035007e 0x2b9c2a841b59c8e 0xd401f81b50e9a 0x1402149ce470a82) (w 0x13ac2788417002e 0x1d0450a89e108ba 0xf64238849f0942 0x18bc33a8e0f148e)))) (q (w 0x248446988510c5a 0x2ac6b489351262 0x2ec0018e47007e 0x155c01a81b50e9a) (w 0x392c2a08569122a 0x178526 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,174),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(11,133056612188274),(16,22747317934228863877465833136866061316854677618841),(19,1094477526070321287),(23,1094496220117393614),(26,133056611541106),(27,7121280982050149761170),(28,711654512695713825),(30,120409074098323),(31,8929210522808557289586),(37,455612715245090992391564951686),(39,1825580289944514897476308764303366),(41,1271282688770091462077457424766480533688680471),(44,497712046973484638866670493838),(47,14362001441),(51,136354207522995),(52,66800715464475091397607563),(54,6383294111765882896523),(59,584369360253532965990552436874),(60,66498447125093785481150608),(61,73148867591322213893497014),(63,932332544577454225),(75,136903694680245),(80,69520872336584250657857686),(81,14362787926),(86,1121499123834839191),(94,708186330525489717430808944659),(97,74962330103206953838887048),(98,3813882065134531181969828853543102339344777250),(99,282270278373146871828672757766),(102,534854176828936409132123234440),(103,134700644655253),(104,579424854278561485416410783882),(107,606663768154307626567426818254),(112,1859759),(113,128657491673142),(114,92918531571846),(116,1085492869622636697),(122,66800826086393288456257672),(123,8966090515553747280019),(124,1026942225773822109),(127,9150666050926625734753),(130,128655411306650),(136,123709018079389),(137,569521335145023207765188395208),(144,133603213631627),(145,1080966727188471920),(153,963870386419859607),(154,136355684122809),(155,4908937406033134257178149100314795),(158,64986515114354248252702858),(161,10589421956753596620825),(184,10551947470165694996494),(185,1825580289944514897476308764278790),(186,29319698144469983294652438),(202,837756402579759239),(204,981886983952629915),(205,133603213631566),(206,4361178634399294756335854894129287),(215,1292654047455281208),(218,133056611573874),(224,2089306092920087586909012038434833),(230,16644579511),(231,5903674260600472608903),(286,91819019944070),(287,94018043199622),(288,98416089710726),(289,124804368777350),(292,14905419600110310195234),(293,106114617442447),(294,95117554827398),(295,74960485190077466081837190),(302,194621209395299),(304,8633941003393546592289),(305,1324087979945549830),(306,1324114368224616454),(307,12953509966),(310,8929264569304701395113),(315,32342344757422828875407377),(316,599232499111769452597506064552),(317,55012618834602977764950150),(318,9187573055373639614641),(320,8929291605748087439565),(321,239478555724302879372056982676053456799775627191435274),(326,1008911880251736097),(331,136905573990569),(333,8855450571410420662287),(335,4462429720891308869868042066280473),(336,37887460552264118936836058937628549134),(339,599234314308446429148563603595),(340,1053937981860438154),(341,1053944578930204810),(344,1094493471136735379),(347,58337496888945382551404692),(350,128657961525405),(351,12987016787981636984849),(354,9150454355355659141272),(356,5050919225018853235799662066827468),(371,16174686353),(373,136905305702581),(376,869297544702107822),(378,4462429723612535707182718316175386),(379,72542633523834856305410182),(380,8855504605810728960144),(382,53199119357155448965939336),(383,11289920815357093109778),(385,62871558931738411075223692),(392,837769598330101906),(393,1089971177462849682),(394,1080987069696835665),(398,29319845686869884500394006),(399,337595668729131504088866364965738403586062),(402,15705358563),(406,968361341193633816),(413,74051171000361621958098976),(414,1053968769125638291),(422,11806208971389213605905),(429,1012665177679264893948108488729),(432,9187320823005027131558),(435,106115221545105),(443,1121529913650462902),(447,1998957),(448,963870386419859479),(450,1085492869623087313),(465,247606446115881701997610811420),(467,1053945129088696492),(472,5050914272048220563494363479810217),(482,117269494288329120636485649),(483,14794739153262386675778),(488,5050884553629813284674793236496519),(491,9187573048775831920855),(493,1292580927314640918),(494,12027736546106405347334),(504,75264561364439886183399599),(505,128657894621280),(511,7416487435122425118868),(515,4868228962808583673061341435002906),(517,1089973926376087722),(519,16926990841650492131713038),(524,73450582465323218702393522),(525,4381515510643743258064598974210183),(526,120410080764061),(527,7564079388915934544008),(533,4462672356837625967292844391784462),(535,6899911046515867697290),(537,995415378242396298),(539,1053966022695542922),(541,136902151168176),(542,16376537261),(544,1090000867967975594),(546,1089973926577488042),(552,227),(553,66800826302568819349110920),(554,130302598029450),(556,4340945741489597362302450498011150),(557,38884584207287975284874406033407541280),(559,65289410557456870878118033),(560,12322933991431280402446),(562,8634067138824709480652),(563,8302007728900404797600),(566,125359158403281),(567,1094498968963309715),(571,1117016417344381082),(573,66499000698567076326113426),(575,8412728726838752960665),(576,1026937277300465809),(578,123616354638624696635285538),(579,1085491219953025231),(581,1094493471136538771),(583,1085492868750647441),(584,1089990971021205705),(586,121510397894811),(590,1080987069898670224),(591,12987016787981905813536),(593,972895730502393991),(594,1121521666105204940),(595,8043645194137707954209),(596,133605092925618),(598,34155733468823776454246414),(599,12470512453668838203410),(603,594276508710496062912792690845),(608,911196412064140109638250856502),(611,846853145309220564801958363154),(613,123323051700608133906350132),(614,1094495670428213395),(615,113652751966364216383176756),(618,123709823844557),(621,4665484102188652763256395961466894),(625,995394484165582994),(626,134702188167317),(633,3691789782859409328379071029248014),(637,8043622687134822138002),(642,8080642294215360282803),(652,1026940026482163865),(660,10551785325185745502233),(663,1288108110657085466),(666,75264635291046463315312792),(670,8486466157489234174016),(672,16242262234),(673,1026926829993549984),(678,1094477525533565062),(684,12618036865563303231567),(685,102816082534539),(690,130306826453197),(695,134156593627341),(705,10551893412126692392977),(706,123159932829755),(708,129205166907531),(713,1121521666105114777),(721,131953879015536),(722,100953275899579284265820174),(724,1117027414004367540),(725,12550774955),(726,136355885244595),(727,8265069192108837552161),(729,8929061901822569136274),(732,1094502817254269082),(737,4868357728522675850205876942798927),(739,36574175471422335722389542),(742,87421443293329),(743,8597223194669492920498),(746,133603213631635),(747,8523418197380820164758),(751,9187577558973266985127),(752,13208413748962376736809),(753,542278793642921171429886263318),(754,711654513233231905),(755,12618009843415447429145),(759,5050884559977079661521467146354742),(762,12987016787981637378080),(768,130305953980587),(769,124806113878154),(770,708168201471936029885886365727),(771,133603213631658),(773,73148719819185400613044399),(774,8043645209531005018145),(775,127005875388566),(781,1080994218401956012),(794,710614156725252678529719926816),(796,9187573048773214306472),(801,14765662413),(802,130307833077937),(805,120410617389210),(807,222109201236019),(809,34155069282443883503075345),(814,1094498969097773234),(818,55012028466727876987764790),(820,12953526455),(821,1121529912375124149),(826,133056612319334),(827,837771247731761298),(835,616568194240501072015941640328),(837,75264635318065312367788238),(838,1116998272919207993),(839,1121515067021893802),(842,1117019163707097185),(847,1783488131715776570),(853,1117022464725639347),(854,9003092100538791796908),(855,14351864145614343323654),(856,8265127720761850642528),(857,842257802512646278),(858,14647012050793696149510),(859,14315123789751604543522),(860,2312442300355490579888528234397714),(861,14942159955973048975366),(862,15089733908562725388294),(863,15089887040847405711394),(864,3449143),(865,3023169),(866,3514655),(867,3547423),(868,133603213418630),(869,3481873),(870,3547409),(871,3449113),(872,3547417),(873,188030850195478),(874,3383583),(877,9150593972441799458873),(878,16309256373),(879,14499591230488700059682),(880,14794739135668052885538),(881,14499591248083033849922),(882,708168201471382084932696539167),(883,788217906391629963),(886,3350823),(887,3186995),(889,26296202859679909463449626),(890,35365286459710967164330002),(891,3383607),(892,29319845682366284873023505),(893,8265006119717513207839),(895,3547447),(896,15237406969485557424159),(897,80273610948675),(902,3547457),(903,3219829),(904,1094477526137757862),(905,3285347),(906,1089991520709730461),(907,3318087),(908,14942313105852063088706),(909,15052993570294320398402),(911,711649014735487006),(912,102815747006621),(913,36574286124867380446691360),(915,3481935),(916,3514703),(917,1982650),(918,3187027),(922,289712427268365160154757873716),(924,3514711),(927,128657893621819),(931,29319845722928921377816598),(932,869295894897623185),(934,1089951383434608754),(935,1080944184179867760),(936,599233709255209296722970951818),(938,10588913033502559690766),(940,3481959),(942,16711909557),(943,1008927827197239452),(944,36574286156395326617550880),(945,8966104026902922125513),(947,15772377293),(948,702641815480746012),(950,1089973926376145066),(951,1802357),(952,1116972981198831736),(955,8929291613992276902068),(956,1053922586415644778),(957,87421443252359),(959,4316799350066922192914),(961,123616834470152191827386402),(962,3579064710499651502097),(966,3579060201952221806617),(967,122408203798455938494070850),(968,15101173933),(969,134156526633137),(971,1026938926030594183),(973,133604757094517),(991,684627416971264024),(998,19647258430245742634549270),(1008,990912328974688403),(1009,824246703410585742),(1014,7600896314770914394139),(1015,129205167079578),(1019,8486340030308973068315),(1023,8633913994992606593158),(1025,111611974123661),(1042,8296297843674519892463142905856032),(1043,116009685147786),(1045,819735405792378934),(1047,837749804301860922),(1049,864771402066083904),(1050,968361341394993287),(1051,128657894359136),(1052,9150593966943838666809),(1053,133605361148061),(1055,981864992377716826),(1057,1008886590141939808),(1059,1040449725516931207),(1061,102266997989527),(1063,133603213615274),(1065,4178636939804741314811721683304474),(1066,1026919683100868776),(1068,1982682),(1069,15503720512),(1071,6715335506192166428726),(1072,5030617005350745623562273080377440),(1075,10551929453568162258958),(1076,5030631862445970944682165109637176),(1077,102816082509963),(1079,134156324790410),(1081,1697973063901700118),(1086,1080992019110371496),(1099,9150593984536695742522),(1100,7084234306634415071249),(1103,837768498281513018),(1107,711652310518341665),(1111,4340911071914721138088384624066586),(1132,16644522104),(1138,1013430875927601309),(1140,2542585798636684778683976036230056510271635594),(1142,123709018054809),(1143,594280135930730809413403525292),(1144,56523739148073074083111002),(1147,564567458592767445992035500180),(1148,129205166923915),(1149,12617969311017995788313),(1152,9150593953745940783137),(1153,8264961087019841667105),(1154,1445699466153213966),(1155,119859250921496),(1156,41210489810989079912657948269487530006),(1158,1008905284121591904),(1167,1080962878159519856),(1169,62871263855890825760309384),(1170,8080642278820653785222),(1173,133605830647955),(1181,1094495120471548102),(1182,7626485626920758319577906935300162),(1183,12322934001327489499206),(1184,102266326679576),(1185,26297162157928485549760526),(1186,106115221397649),(1187,136902151168160),(1188,3383655),(1190,1008911880251703329),(1191,9150621011627119288416),(1192,1053944577185104006),(1193,8486367051903113371681),(1194,12618009843414642122777),(1195,12550815771),(1196,3449209),(1197,36573843362462369485094944),(1198,36574286196933771584536624),(1199,1292599621294161976),(1200,1026944424327389391),(1201,3088671),(1202,8486321976872633163830),(1203,34156139369260888915304480),(1204,299615645461932312132019552281),(1205,36574286124865180886564896),(1206,1121502422638190758),(1207,13872496542763753201752),(1208,2892063),(1209,120409074057373),(1210,2454456314850465775970684909076505),(1211,15532703509397612847192),(1212,6715331001493094449206),(1213,128657491427352),(1214,12550758539),(1215,1697887849535651862),(1216,1058466873409683663),(1217,1026940026280878283),(1218,34156139369251542462447686),(1220,14631256171),(1221,1008911880251637793),(1222,871575682010008341325995057232),(1223,1094477525801844870),(1224,1013406134097330321),(1225,968374535870169230),(1226,11437526296992653131814),(1227,12282290311),(1229,10551974489564368805902),(1230,1080959577744744497),(1231,16375980203),(1232,725165861937872960),(1233,995401077208334400),(1234,8412728728488691105946),(1235,136905506832562),(1236,869297544836251801),(1237,123708548259985),(1238,968361891486441614),(1239,968361891486449817),(1240,1026942225639629000),(1241,932341340871843994),(1242,1121529913986072753),(1243,3514721),(1244,2892097),(1245,1085491219751575712),(1246,707150362641645626),(1247,6862904954082770862138),(1248,8412728725739107090592),(1249,1026944423991443609),(1250,125359426871496),(1251,130305081319584),(1252,120959232483488),(1253,120410416455834),(1254,1121520015226888349),(1255,36574286084320138514333728),(1256,1121529912576598219),(1257,1544765462205054998),(1258,16926990787607296603275286),(1259,1876188),(1260,8302021240798932779168),(1261,3449175),(1262,10588940058398791647246),(1263,26599578080260235488083990),(1264,3383639),(1265,3088727),(1266,12282306727),(1267,26599578134329822517215302),(1268,106114617548960),(1269,1121502422369673361),(1270,1040432131183337622),(1271,125359158419656),(1272,9150593984536427307062),(1273,12654903332112488210463),(1274,7600770210677578539041),(1275,720663362091032723),(1276,229),(1277,8966149043105503215784),(1278,136905506881720),(1279,869297544769192109),(1281,16309330098),(1282,986391133402873998),(1283,1008889889078911009),(1284,824241204979908742),(1285,842260551895662682),(1286,842269348257251467),(1287,132504104665263),(1288,136905506963634),(1289,986406526632845459),(1290,3383631),(1291,102815814008966),(1292,136905507012824),(1293,34155733432787281914495008),(1294,24181431293125797785845777),(1295,2941271),(1296,132504104575136),(1297,1067478470241165512),(1298,26599578080260235488075790),(1299,15705260218),(1300,9150675063626861543596),(1301,74961702814824861019668632),(1302,990912328639307915),(1303,58035339139943329654644769),(1304,13208413754460270542886),(1305,95667310641286),(1307,1121496924475957398),(1309,9187573048774825017497),(1310,3481969),(1311,8080619773467974385802),(1312,1116994424628682904),(1313,716158662750707862),(1314,1116998273120780461),(1315,8634062630277010899082),(1317,68916704763853643288092822),(1318,65289669010057027776749704),(1319,1508759207657734176),(1321,8154397743114857177230),(1322,2028404384168011861222355525255174),(1323,13872496542762679066649),(1324,1116976274834137143),(1325,133055940870240),(1326,990912328639144095),(1327,131953878524016),(1328,13872496542762075086873),(1329,58035339135439730027274273),(1331,29319845686895725909377038),(1332,7084261359569871495198),(1333,1026941125658230984),(1334,8634062628074900676755),(1335,1117027414004408500),(1336,19647258430258388293386262),(1337,16712098012),(1339,9150620954450769600583),(1340,8634067138824709456011),(1341,207),(1343,1103514963975757970),(1344,1657445616735354928),(1345,136355684122804),(1346,2312442310028077872559061452996626),(1347,123615100291544634567647238),(1348,1657454966879428688),(1349,792349332072929274772731658272),(1350,1026944424931295389),(1351,15503646887),(1353,8486470663288824971398),(1354,1013428127551529110),(1355,1094495120404332698),(1356,3449191),(1357,8412728729038447386839),(1358,1058469622188753101),(1359,118211594215559),(1361,968374537145409671),(1362,1103507267595632840),(1363,819754099772031030),(1364,1026944424662982860),(1365,968389382498336903),(1366,1013430876397363357),(1367,123709554942109),(1368,1121521666642092236),(1369,1116998273120706712),(1370,120410617782426),(1371,1026944424931451080),(1372,13872496542762007986201),(1373,136903694032953),(1374,708166386717913395039578611738),(1375,1121515067424448672),(1377,120409073991837),(1378,47153494035810483368894497),(1379,864776900026572833),(1380,8855306449626147848336),(1381,4624946528242012128239033869631632),(1382,720663361889640587),(1383,1094477526070509718),(1384,123709555318944),(1386,8412728728488221696160),(1388,123709823721632),(1390,12987016787981636993041),(1391,133605831155925),(1392,986375739837407374),(1393,133603213631642),(1394,1094495120471548054),(1396,986402128519151755),(1397,133605831188693),(1398,1094498968963555482),(1400,1013412731167154318),(1401,106393626573373920718274639),(1402,12986944727638752886809),(1403,16376406235),(1405,118211594494102),(1407,1080982122229792875),(1408,26599578134303431016529942),(1409,133055739748507),(1411,34155733468823776722681870),(1412,10551929440923711389721),(1413,1094498968359362743),(1415,8634067138824709456076),(1416,16926990841650492131688462),(1417,100616656593031),(1419,120409074057375),(1420,1013430876330262673),(1422,29319698144468883111936022),(1423,106115221397657),(1424,8412728728488221335697),(1425,1026944424662892697),(1426,869287647553724561),(1427,134702725243050),(1428,29319698112917294823981078),(1429,123709554925713),(1430,10551803340134145040406),(1431,106115020071065),(1432,106114483224721),(1433,9150666047630171045977),(1434,1040449725517127830),(1435,37887460552264118936831550390198853646),(1436,8412557571358463352971),(1437,986376289995956366),(1438,134155721203912),(1439,1589814654229102662),(1440,29319698112943136233275424),(1441,1089987120515678387),(1442,16926990841650492131721238),(1443,36573216146123571549315086),(1444,13577312604388730871887),(1445,26599578080272879938953242),(1446,133603213394067),(1447,61057026490673648194666635),(1449,1035925232752582790),(1450,601707171482019217629267410998),(1451,1058466323049701515),(1452,1121529913046163637),(1453,58034269170230913495998497),(1454,12550750355),(1455,869296444452053046),(1456,1585388571379499040),(1457,1008893188419747873),(1458,806232304901111955),(1459,7933036814230610911367),(1460,842270998598467723),(1461,13208413754460270772294),(1462,1950094376806252576),(1463,1026941125658214554),(1464,15436898511),(1465,8634085138375918829601),(1466,1103514961828012178),(1467,118761685926023),(1468,134156727500975),(1469,542278793642921170876439404566),(1470,2398346975798534291481),(1471,125359426314385),(1472,8486475169637500305608),(1473,11437373169657520209951),(1475,13577312604388260962352),(1478,8966144560948835467414),(1479,136905506963666),(1480,10551929453568162258970),(1481,130307229155533),(1482,120960977551387),(1483,16712098028),(1484,98416425255046),(1486,8966135548799832473746),(1487,1099008066753142984),(1488,534855084408654759800486330503),(1489,100949475365906288218857546),(1490,87971601760395),(1491,69521315270132644193656966),(1492,14765629643),(1493,10551893412126692425745),(1494,9150512907648506642489),(1495,869290946692645017),(1496,120960977617101),(1497,123709756686541),(1498,990912328303370379),(1499,86441553801710807428620317),(1500,4464634531228745654297),(1501,133605831123122),(1502,24181431311140196295327758),(1504,1094498968963571890),(1505,1094498968963571893),(1506,102816283877533),(1507,8117288055794293702795),(1508,1292595222710714416),(1509,73450582456316567458594962),(1510,123708816728209),(1511,1053937981860438159),(1512,11806208973588706598929),(1515,10551929459065653248025),(1516,968361891486474387),(1518,87421711687819),(1520,986376289995858059),(1521,26599578134303431016529945),(1522,986376289995956364),(1523,601708682971479263127449272524),(1524,1058466323049865370),(1525,8855306452925152616608),(1526,15369437304),(1527,869297544836096145),(1529,111229477430235300407083097),(1530,62870636662092568835793031),(1531,1855604000876593208),(1532,1544855626588028984),(1533,15705333959),(1534,968361891486376071),(1536,986404327542382734),(1537,120410080534685),(1540,963870386017198219),(1541,13873054991866326212696),(1542,66495384587235043788128278),(1543,9150639020532969963609),(1544,6789226074074862731402),(1545,120960976511003),(1546,120960976576587),(1547,34155991687204313848217632),(1549,118211594018951),(1550,8966144560947828834443),(1552,68917073748281311054004381),(1553,14765629613),(1554,972895731106177177),(1555,125359158263965),(1556,1121529913046163639),(1559,13577312602188029632529),(1560,15772115115),(1562,235),(1563,133605831139541),(1564,133605830860978),(1565,990912328303599755),(1566,106114617417873),(1567,12617969311018801094687),(1568,106114214731921),(1571,1040449725516685447),(1572,1974499),(1573,1013428676904624273),(1574,14352192925980401221638),(1575,8966104026352293486731),(1576,827016490278240978391219650574),(1580,8412584591307564245127),(1581,68915892971992665942253714),(1582,1094495669891588250),(1583,12214648886),(1584,986391134678106271),(1585,788217906391621767),(1586,986376289995923603),(1587,71637488879305603310796973),(1589,842269347921674374),(1591,716156463526002742),(1592,810742502202261534),(1593,105564861235264),(1594,9150566928848098377817),(1595,133056612008000),(1596,58034896418080613427060769),(1597,815247750492995727),(1598,864778549428609088),(1599,968389380350853254),(1601,120410080764051),(1602,8486466149785069477952),(1603,1080994218401956011),(1604,995415378779332754),(1605,65289410570967669760229511),(1606,1067481768238899372),(1607,134156123463818),(1609,1117013118272561307),(1610,788217356300238983),(1613,1080977166776803345),(1614,8264857502583775559738),(1615,1013397337601654926),(1617,1013422626838913172),(1618,73450730012249808406995078),(1619,788217355763310608),(1620,102816082509967),(1621,968370137823658119),(1622,9187505475537685807239),(1623,950362337122140307),(1624,102815075917963),(1625,7600878270131204579382),(1626,1094503366406037682),(1627,134156526633132),(1628,9003092074696912765099),(1630,15772074038),(1631,1121502421430042769),(1633,65289927304997658451706002),(1634,6457072074813548388382),(1635,6494042137350181625991),(1636,788223404620783751),(1637,1026944424327389329),(1640,16712040629),(1642,8892357587952868196564),(1643,990912328639144093),(1644,1121502422369714342),(1646,9150404799260976144438),(1647,1117015867252736089),(1649,1008911879848984609),(1650,1080981022584717456),(1651,986380138286637190),(1652,8634085150470546735193),(1653,106115221545133),(1655,8117342099539577962640),(1657,9187347845151808798750),(1658,255044967790932805512935505942),(1659,842269347921715334),(1660,1657386791521091632),(1661,8855364996965891448886),(1662,7121262966551994310710),(1663,8412728727934975844506),(1664,68917073743778261719703712),(1665,8412728725739174199456),(1666,8412728728488557338833),(1668,824246703410618515),(1669,7084252339176946802713),(1670,720663362090942603),(1671,788217906391654539),(1672,1026944420635943057),(1673,824246703410593945),(1674,106115221414045),(1677,9150639029324163661929),(1678,136351186878542),(1679,9150688575523980214422),(1680,8043492070650799120522),(1681,12550594707),(1683,15839535323),(1684,136355684163757),(1687,1026919682631073959),(1689,34155991687204313848086545),(1690,136902151102633),(1692,13872496542763753201720),(1693,1099011914909573335),(1694,1094495120471548039),(1697,1094477526137757831),(1699,1117025762656280731),(1700,8412710711340798935190),(1701,8634116678970970357964),(1703,74962440810706193436057772),(1704,134156526149804),(1706,7084387477404552478753),(1707,8486430102296889712670),(1709,130307631440010),(1710,1094495120404078731),(1711,810742502202212376),(1712,1053941280395296874),(1713,102816082665619),(1714,1026919682631098536),(1716,241),(1717,136905507012792),(1718,123709756735696),(1719,1026944424595751072),(1720,70730241049200031368896650),(1721,15704998003),(1722,963870386016215063),(1723,118761685925911),(1724,1094502817254269129),(1725,702645114417979425),(1726,1008893188151312417),(1727,810742502202146832),(1728,1094495120404390089),(1729,54408192786748712834834463),(1730,11437373169657520111647),(1731,106114684543121),(1732,13208395741161340067878),(1733,133605830910133),(1734,720663361889624199),(1736,968367938397724810),(1738,16711983320),(1739,1094500068877803727),(1740,106114617442449),(1742,65289927304997659861041304),(1745,1058466321506099357),(1746,102815075917981),(1748,102266326728734),(1750,8117346603139205382289),(1751,8265010635967833505825),(1752,120409073909919),(1753,12987485162342346924063),(1754,1094495670428459155),(1755,788217906391629969),(1756,16309297365),(1759,34156102417216046910119953),(1762,8966135553199758000274),(1764,1121502422235340957),(1767,1085473625216540847),(1768,14362820694),(1770,14765433011),(1771,9187564041576979857568),(1772,1013427024885424268),(1773,1026944424863801489),(1774,123708011618457),(1775,14765465781),(1776,299615645461932311582263738393),(1778,136902151151776),(1779,9187505493131415257245),(1780,950361788171845811),(1781,16309256405),(1782,1085491220019675281),(1783,702645114417717281),(1785,75264487744095128357609640),(1787,128657223270486),(1788,74055340518534861861535948),(1791,9150404801458388541468),(1793,26296534923593984359268377),(1795,981871590655615111),(1796,8892357563211104788625),(1797,289712426013869455805281026054),(1799,133056612122702),(1800,128657491869774),(1801,9150404794861318774800),(1802,16242262245),(1804,123314123386407213708361757),(1805,15705260099),(1806,4316911943906366947368),(1807,206716307021912),(1809,8117382631936224346265),(1810,282270278483854357868694290438),(1811,62870046285209169762017416),(1812,133056611729438),(1813,8966171583096624423118),(1814,8523220015904585826442),(1815,702640711069343769),(1816,8634098644228005576842),(1817,562165413741641321675455296180960576946210),(1818,113643491624268673533354039),(1819,131957100593264),(1820,13208332681419566997542),(1821,9150512902143969075257),(1822,810742502202245148),(1823,8855473044873370263623),(1824,133056611680280),(1825,1026919682966642856),(1826,1053944579467083944),(1827,16242262202),(1829,133056612188246),(1830,968380033428299918),(1831,128656686399566),(1832,136355146842232),(1833,128655343992862),(1834,119859653853248),(1835,134156526633141),(1836,136355147104376),(1837,126458467803238),(1838,128658297274470),(1839,106114684493969),(1840,128655344189494),(1841,7969961829224621981831),(1842,8855148809893817745441),(1845,119859251167286),(1846,986394431937814670),(1847,711654513232846881),(1848,8634085138372831223839),(1850,106114483216529),(1851,1026923531458674856),(1854,54408008319310178454085665),(1855,12470512453668838203399),(1856,8855139800492855271457),(1858,54407565547911714012545164),(1859,6789212565475876470904),(1860,869295894763380881),(1862,131957100331120),(1864,128658297012326),(1865,106114483200145),(1866,9150593986187239162008),(1867,15705333927),(1868,1022435325195247754),(1870,74961665925842512922214550),(1871,1013430876867133593),(1873,8486430081957669707854),(1874,9003038046896896180374),(1875,824246703410520199),(1876,8966104026349407748235),(1877,986388934446801043),(1878,824252750724522122),(1879,8043483056850581823504),(1880,1067478468093370536),(1881,8560262142083443261511),(1882,1013430876934234265),(1883,1053939631262097546),(1884,981886983147176070),(1885,73148424797396405465604246),(1886,133053390454808),(1887,128655343943704),(1889,119859250855952),(1891,972895731106586825),(1893,4908907692751813283123541860581536),(1894,100949475365900790123339790),(1895,8634040080387332194393),(1896,123709756670112),(1897,12953460905),(1898,842273747645841542),(1899,118761685377159),(1900,8486466127797655748697),(1901,231),(1902,1094495670428688586),(1905,128657491476510),(1906,8043645194133748531233),(1907,8634085111984552419361),(1908,8634085138376321482785),(1910,864778000343957537),(1911,34155991682700714220716049),(1913,8265123235304366096417),(1916,1786042),(1917,8855364983771751915550),(1918,8043645193034236903457),(1919,1026944424931434711),(1920,15705350362),(1921,96723215973969593341706272),(1925,1013428127618302105),(1926,106115422740637),(1933,1013428676904345745),(1934,128657491755072),(1936,279798327561762279809043578897)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2456446 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12ec055c62f148d 0xc2a0803f002e 0xd40da874d1c8e 0xe5c09b8394802f) (w 0x1aa414082c8806b 0x33e424f403f8ad2 0x19c401f891108e2 0x38542a0892f196e)) (q (w 0x1d2c27380170d26 0xfa0dacd690eea 0x2cf201fcaf70ce2 0x24ba149c3cb0ce2) (w 0x1a9c21e8557093e 0x191c17687b28533 0x24bc23584730bda 0x27bc350849f0b1e))) (q (q (w 0x2e1c49742c98aae 0xb2435486090c2e 0x150401f89110532 0x139c00b86931c2a) (w 0x6d60da87750e96 0x155c14cc5070b19 0x150457b86a71222 0x24ba168c0170d26)) (q (w 0x1634238855701ae 0x139c2a085070b22 0x1a4c499874b08ae 0xa0430d42ed802e) (w 0x24442b486a901ae 0x139c2a082d105da 0x1a4c499874b08ae 0x1e446fc40d7802e)))) (q (q (q (w 0x95c48885a90ad2 0x24cc16880d705da 0x5c3498541036a 0x13a06bc74b08ae) (w 0x29c060810b034a 0x13e5d580830b06 0x10aa053c3610681 0x2dfc3d940c187b2)) (q (w 0x27409481d88217 0x256455c41a5831e 0x390436b835f036b 0xcfc079811d0386) (w 0x32dc49986610656 0x63c714816305d6 0xe9c5518e4b04de 0x64c0c8877904ae))) (q (q (w 0x1a4c2a08e47072a 0x6d436b4317802e 0x3b3c1af8974836b 0x58c00b86931c82) (w 0x1504723818f1c52 0x188c18b43219c96 0xc5e7238257074e 0x474135836d067d)) (q (w 0x15c41e889ee867f 0x267c3548a83019e 0x47419f8d611d62 0x6443bc81850726) (w 0x358219fc3950326 0x5c34983930b56 0xc8449943619c8e 0x9ac51b83a7027a))))) (q (q (q (q (w 0x1de41c9836104a2 0xcfc1ca81930322 0x391c00b8693062e 0xeaa09ec5411c2a) (w 0x2bd41b0c13f034e 0x29c4888ce90692 0x1b3c3828741007e 0xc8436b86d51266)) (q (w 0x4bc01581c31c96 0xcfc720813d01e6 0x1de471487f9062e 0x6440c781850326) (w 0x38542a0839502c6 0x4f672380170d26 0x2b449983210209 0x5c3498e47025e))) (q (q (w 0x4147234317827a 0x347c2b28ea4867f 0x2a0c19f83211a8e 0x1a4c70a85411266) (w 0x391c09e8301002e 0x15c475d43d1862e 0xf4c25284a287cf 0x9ac1b780a6881b)) (q (w 0xf9c611840c84d7 0xd5c1ad440d8526 0xfd457a83611c32 0x2ca436787050e82) (w 0x33a436b86d50f1a 0xfc07e8b091222 0x3584156840d1c96 0x61471487f904d6)))) (q (q (q (w 0xf440828163031e 0x38542a08e41062e 0x1a4c46788491232 0x391c09e8301002e) (w 0x842b88c22855b 0x29c2178d6104ea 0x14180829304d6 0x17746c44021823a)) (q (w 0x34a433a892f12de 0xd146b0825f04ea 0x1a4c499811d1626 0x8454c8959002e) (w 0x5c34982ad0692 0x4f418085411c2a 0xec11942939c8e 0x1394537815d02b6))) (q (q (w 0x24cc149874305a2 0x1a4c70a83490042 0x4f418083a5002e 0x1c5472582ad023a) (w 0x2ca0adc5411c8e 0x1f423587b30076 0x7142c882cf014a 0x1c1c36b8743075e)) (q (w 0x1f44cb8030814b 0xf5402186c7038a 0xb4427589ef0e96 0x1a04330864d0d4e) (w 0x1154052895913b6 0x38542a089331506 0x47400280170d26 0x861b88020814b)))))) (q (q (q (q (q (w 0x3854488815b014a 0xab418080170d26 0x392c09e833f02c6 0x6f42a08e470e2a) (w 0x19d416b895c814b 0x2c3c243862b125e 0x16b453789330f66 0x2dfc14086090cc2)) (q (w 0x15a43548af7007e 0x1a4c70a8541014a 0x391c09e8301002e 0x16b423240a5855a) (w 0x2bdc01f8b930b32 0x38542a085690d52 0x56e05284ff027a 0x244428380211265))) (q (q (w 0x38542a080a502b6 0x4f400b86931c8e 0x347a010ce4b055a 0x2c4c3538d61081a) (w 0x63c714802107ce 0x1504156811d067e 0xc0400b86931c2a 0x412010ce47027a)) (q (w 0xc2401087790326 0x1a4c7238541027a 0x64c7164021802e 0x41401e86311ac2) (w 0x10ec17582c30512 0x7344b684571ad2 0x1a4c723854104ce 0x6143fc403d802e)))) (q (q (q (w 0x39c40f08569134a 0x840ed8db11c52 0x38542a0803d18ee 0x8600b86931c8e) (w 0x3b4426e8d051d95 0xa7c499403d8b36 0x147c28e8e410d1a 0xe94010888909fe)) (q (w 0x1a4c0c287f902c6 0x391c0c78e29002e 0x12c458740a58a82 0x2c3a082cccb0912) (w 0x1ea09ec4f707d6 0x47c09e84b119aa 0x2e4c2cc8105045a 0x63c1d28021014a))) (q (q (w 0x6440c98779030a 0x1a9c01e8e470d52 0x150470a80170d26 0x121c16b892e807b) (w 0x2dfc59183af0f66 0x1b5419083510e0a 0xa045c88933161e 0xf4725803f14fe)) (q (w 0x58c01088891c2a 0x6143fc81e10322 0x63c71480170d26 0x1a9c72386a90a82) (w 0x846b4807a807b 0x8c201fce470d52 0x29605a80b30076 0xb5c05acbc91755))))) (q (q (q (q (w 0x24416080a4820b 0x383c23881050f66 0x24bc1c983a70c5e 0xfc30c844d0c2a) (w 0x11545ba803d1222 0x8435486a70c12 0x64c3bc8163074a 0x6143fc81e10322)) (q (w 0x63c71480170d26 0x1ea01ec5411c8e 0x15c472380210c66 0xa01fc541007a) (w 0xb9c474813d8122 0xfc497843d091e 0x6440c98779074a 0x38542b88e47031e))) (q (q (w 0x5c34985410ada 0x1ea01fc03d0d42 0x1ecc37c88e10c42 0x7840b18021007e) (w 0x63c71481850ff2 0x24442b885571c8e 0x1a4c2a0803d0ad2 0x1204529403f802e)) (q (w 0x292a049c3e10126 0x4343eb80a307ca 0x56e44480f301f6 0x10c061868702b9) (w 0x13fc35284f719d2 0x24cc1a8867e8187 0x383c238892f0bda 0x942088a530bb6)))) (q (q (q (w 0x198444480c3003e 0x11ac01f86a5019e 0x13fc36b8959063a 0x70c36a87410b1a) (w 0x15c44f78b0302b6 0x840c881930ef2 0x1fe40f081631c2a 0x391c0c78e29030a)) (q (w 0xf42b489110aae 0x7e00b86930a82 0xb3c16488e90465 0x383c06b82ed02b2) (w 0x8c0148e4b19d2 0x7c01683e507c2 0x11ac3a0858d09fe 0x70c18e86d50d8e))) (q (q (w 0xfc35280cf02b6 0x27bc2b48b031222 0x78401e85570ae2 0x64c71487f90ef2) (w 0x58c0c8818f030a 0x1a4c7238e150a82 0x7e1d28021002e 0xe545ba886f0d49)) (q (w 0x7c0028007072e 0x1a92012ce470042 0xa61ca807b16ea 0x21ac1ca8d710ef1) (w 0x7c0128a7b0006 0x150472380170d26 0xe545a18550803f 0x34d43118a28804b))))))) (q (q (q (q (q (q (w 0x3ac401281930552 0x96354876d056a 0x1ecc70784750169 0xb8c0ed8e290c5e) (w 0x58c0c7892f059e 0xe9c50783b5076e 0x95c193832b072a 0x1aa43538609004a)) (q (w 0x22ec0108e150a82 0x391c00b8693003e 0x64c350886e804b 0xf62a080251c8e) (w 0xe9c01e82c10c15 0x8400f88bb0726 0xf600b86931c8e 0x1a9472b86410769))) (q (q (w 0x64401e8b750646 0x7c45d80211c8e 0x95c00b86930a82 0xa46e78002807f) (w 0x8401f8395060a 0x15c4723801f1176 0x5c3498541004a 0x188401a80028053)) (q (w 0xc4c0058c83086a 0x15040128571072a 0x22ec0148e150042 0x391c00b8693003e) (w 0x8bc04988e0806b 0x24bc09a837d08e2 0x35a44ff82b5063a 0x38a43bc803d02b6)))) (q (q (q (w 0x63c0c98b030722 0x76c01a81630322 0x2444014876d0a86 0x27bc2b685690aea) (w 0x22ec01285570ae2 0x38542a08021003e 0x5e00b86931c8e 0x90a00fca8f0649)) (q (w 0x5c4138b0b1a46 0x350c38883430242 0x129c3e64021802e 0x5a012c8131162) (w 0x38415440298c0e 0x5c00282571872 0x1ea45f18794806b 0x286c40a403d8f32))) (q (q (w 0xf423a82d71e42 0x16640528cdf115e 0x186c1e4844d0a6e 0x48c3548eed08aa) (w 0x7342508549030a 0x2eec6e286230336 0xaa416080e11616 0x1401080f30692)) (q (w 0x47400b8027000e 0xa409781630252 0x9c3348ab2804f 0x3ac2013c11d0042) (w 0x9ac5cb803d8b76 0xa400b8035004e 0x8fa013c01715c6 0x5c01382a30baa))))) (q (q (q (q (w 0x3592013c0030052 0x2bcc47a402993f6 0x1c2c4f089b709da 0xc9461c40358e0a) (w 0xa2c14e82710052 0x8400b8027159e 0x8600b86070006 0x35a414785d110f9)) (q (w 0xdac66c89fd1ad6 0x3a5c5084027839a 0x1a6c45d4029802e 0x21cc55c403f9122) (w 0xd02049c6610cbe 0x24c32c40b5951e 0xd7c05a83250127 0x3afc0148e51181e))) (q (q (w 0x3cc09681191ba2 0x9c01f83410686 0x30e2061c021002e 0x9c1458387003e) (w 0x4ec33c80c3002e 0x35e76d8324819f 0xd1c0968dd10126 0xd2400b8021019e)) (q (w 0x300c11a40938186 0x7640e980610112 0x12fc13a8e3119ce 0x30e432d832515ee) (w 0xd1c14583870cde 0x5c0108a27004e 0x303c04940cf8186 0x4ec06780f3025a)))) (q (q (q (w 0x225a049c6790042 0x15a42cd40cf8e7e 0x141c06741218422 0x2822067c6791ba2) (w 0x3aa425c82b116ee 0x5c27f8121019e 0xc92091c119144e 0x4b65e084b90bae)) (q (w 0x4d600b8e970cbd 0x1a04330801f0cb1 0x30c1a489e10f02 0x3afc08c83470246) (w 0x7e00b80210126 0x26720adc1190c1d 0x1c3413783af0c42 0x1e2c11e81db041a))) (q (q (w 0x393c3408ae90142 0x3a4432c83d90cc2 0x7c275815b064a 0x374409a84a1097e) (w 0x4641a38123025a 0xfc0498ebf06da 0x8400b8a27004e 0x2a2a00fc0c30692)) (q (w 0x2b34717409395ea 0x27843a0809303b6 0x374427f803509da 0x4a47278a190486) (w 0x12542b4857501e6 0x128425f84b90aae 0xd1c315861f0b96 0x3afc192865b0d4e)))))) (q (q (q (q (q (w 0xdc450886670052 0x30c1a4801f1ca2 0x289c00b8027007e 0x224c0b9401f8042) (w 0x9e00a81a3105a 0x50409f838d00a2 0x1b441d581c7017a 0x13b439d870d0d8e)) (q (w 0xa607e81e71602 0x540d1882d02e5 0x50409f838d00a2 0x1b440e181c7017a) (w 0x1a044e7878b0d8e 0x196c33086671ca2 0x3f401484a10782 0x79c513853b002e))) (q (q (w 0x56010801f1ca6 0x4fc026838d004d 0x3a640e181c70282 0x1b4405e834701e6) (w 0x1a044e7878b0d8e 0x199c1c38e510516 0x12e432d86610656 0x79c00a8dd11782)) (q (w 0x289c29d8017007e 0x8475f801f1ca6 0x27bc53c40278692 0xc9412183e907c6) (w 0xac469e893b0b6e 0x289c00b8bc10972 0x17a44f740358042 0x365419280938d4e)))) (q (q (q (w 0x303c50886671432 0x19a401384ff006a 0x9e0108a27002e 0x35ac50885cf0649) (w 0x9e01380170143 0x37dc607835f0029 0x73401f8e511d7e 0x2f0200ac021004e)) (q (w 0x5c00a802781ae 0x28200ac021144e 0x28600a801706e2 0x2f633684b50cb5) (w 0x226a061c64b0519 0xfc73881ef0d36 0x1e8434d87b28247 0x4d62ab858c825b))) (q (q (w 0x2c3a05ac0b50649 0x1664328815b92c2 0x5c1e4852d0d4e 0xf4a0b9c5690b6e) (w 0x15a42db81a39846 0x27bc0d1417382e6 0xd406741a38b6e 0xd8c722817309fe)) (q (w 0x5c05e80b506da 0x289c00a80a11ca2 0x3cc30740358042 0x12542a38df70bc6) (w 0x198432d86a70972 0x48c41b8325006a 0xd8c7228e5302e6 0x2d400a836906da))))) (q (q (q (q (w 0x84513801f017a 0x19446a54231802e 0x8c439185570d4e 0x20dc09181a30792) (w 0x39441a4836902e6 0xd400f8e530142 0x541b683631c8a 0x289c05e8325016a)) (q (w 0x28c201ac0170042 0x1e04727894907b2 0x97c2ee867f0c5e 0xd1c7468e910692) (w 0x394431189ed0686 0x37dc32c86610142 0x5c51380351782 0x304c23140b58042))) (q (q (w 0x1cdc3638727038a 0x3a320b9c4eb0e76 0x68e3a085f50c3e 0x3cc05ac0b50005) (w 0x20dc31586948463 0x270c0a585988467 0x47451382330ad2 0x16640a58ed08467)) (q (w 0x27840d1423d8ad2 0x20dc067869509da 0x289c1198e4f047a 0x68e08e8df71ca2) (w 0x37dc41b80cf02e9 0x1b6451e8a8082eb 0x4b474682d70b06 0x258466583851c9e)))) (q (q (q (w 0x68c23581750ad2 0x73401f8231016a 0x394400a801f1ca6 0x289c5e080bd0142) (w 0x128432c85bd0042 0x5600b80350cbe 0x73409681eb007d 0x73409140b59996)) (q (w 0x68c05a8ed08347 0x19642de801503b6 0x394c05080bd006a 0x5c0108a27003e) (w 0x7e05e8016802b 0x190c1e94021944e 0x15a44eb8ad90042 0x29cc00b4035944e))) (q (q (w 0x8040668ebe8143 0x2f944e4803f148a 0x1c0205aca2703b6 0x1a0458787810942) (w 0xecc09683490902 0x2d4729812303da 0x19bc31f861b0576 0x28c28386a70cc2)) (q (w 0xf4c20284091b02 0x76c00b844d0c8a 0x394441b8e61144e 0x128458740b593ae) (w 0x2d605a86a8817b 0x1dec0d1cbe112a1 0x28401080b48463 0x2d60ed8035002a)))))))) (q (q (q (q (q (q (q (w 0x8ce3f3869b0ff1 0x3afc5138c650461 0x394c0fc812d03ea 0x2d2118c1db03c6) (w 0x289c11882330aea 0x2d60ed8035106e 0x3a24491814f0375 0x2c9472282e90576)) (q (w 0x5c35486a70cde 0x10d20a7ca270aea 0x1fe039806b00fe 0xbcc047808905ed) (w 0x1fc05c80b105be 0x36b47118e45008a 0x48c729817b1806 0x13342c381db029e))) (q (q (w 0x8c41198575002e 0x5140e94045944e 0x34544e4817b19de 0x80c0f6803f1ca6) (w 0x15d40ed8045025a 0x11651382310466 0x1a9c539832b0589 0x7a401f8e531a2a)) (q (w 0x15d40228ebf0402 0x76c00b82310466 0x3b4441b4045944e 0x5451380b5008a) (w 0x2cc41d3404583b6 0x36c45b1828d1b32 0x2d60ed8ed112e6 0xa346cc80d10771)))) (q (q (q (w 0xe540c9818f16c6 0x11205cc9f903b6 0x77c3d140b5816a 0xe601c87e91016) (w 0x2bdc354866d1445 0x27e405c856915b2 0x2d40ed801712e6 0x1a6413040b5808a)) (q (w 0x1a6477440b99dfa 0x161c05c8bc51dca 0x1f5a068c0b5008a 0x79c0f5810b8216) (w 0x246c0228bc5103a 0x7cc0fb810a8247 0x246c45d81230ff2 0x42e05a80d107e6))) (q (q (w 0x25ec091cb7f0f55 0x23fc3f881f303ee 0xb7c5fa414f9162 0x25ec3d58ccb074e) (w 0x19b44de82b51d62 0xe4c0f381eb0cde 0x1aa440986a7072a 0x22c40a78bc50afe)) (q (w 0xfcc085869911fe 0xe240ed801701a2 0x2faa05ac0b5008a 0x18c75b854305ca) (w 0xe4c1dc89f9072a 0x11602281db016a 0x2ed205acbe10ef1 0x1c5d340d18ace))))) (q (q (q (q (w 0x53e5168a788217 0x1be2106c20d11e1 0x86420d426183da 0xa0632e841884d7) (w 0x17ba147c3cb096d 0x11d40824293910a 0xa7e09d8908820b 0xd82153c589054d)) (q (w 0x7bc17a42a983e6 0x4de1528136855b 0x1a52150c9ef0541 0xf343cb42bb8cf2) (w 0xb460f58f208593 0xa3a173c3651be5 0x7ac082428f879e 0xa9e47c82a6820b))) (q (q (w 0xc92174c51f1a79 0x12e45e084fd07da 0x2e440e180a301e6 0xbb60228015002e) (w 0xcdc179c5c104c9 0x1bb439784af0196 0x158c2648e19078e 0x1a0217ac3f70b1a)) (q (w 0x2217bc4ed1c3a 0x382a180c37906e6 0x36145c186810032 0x20c4a1430580a2) (w 0x45c64a430987b2 0xc5e0708dc48627 0xc6c26980bf0de9 0xd54530813f0666)))) (q (q (q (w 0x1bfc368850d0202 0xc764f087810e76 0xc5a190c6990ef1 0x5c1ca818f030e) (w 0x282a18bc00309ce 0x1a9a0c3c1870642 0x290a190c65b092a 0x4d441b432782f6)) (q (w 0x4d65138af70d4e 0x57427f86810cc2 0xcfe08b800701e2 0x300c0dc807f1005) (w 0xcfc0bd8575040a 0x25644db8251144e 0xa441d787070e16 0xb3203fce51059e))) (q (q (w 0x1fc001809d04d2 0x1402282510556 0x398472883510042 0x171c746407f802a) (w 0x393c748862307b2 0xc4317825f04e6 0x33c0ae853307fe 0x2741938c9f01e2)) (q (w 0x45c0038a2709ce 0x1fc1c180031ca2 0x39441a88021074a 0x1fe00a83171cc2) (w 0x15bc41b8add1d19 0x27bc3408661173e 0x26dc3838959144e 0x48406740f18e16)))))) (q (q (q (q (q (w 0x3a320aeca2709fe 0xebc00182d70c46 0x9641e9861901e2 0xec020812d1c8a) (w 0x84022807f0086 0x57400a8e6106a2 0x10e27383171ca2 0xa03fc2111da1)) (q (w 0x5c33780f196f2 0x94638c864e82bb 0x2842021c15d0085 0x96600b815d81ae) (w 0xd3437040438086 0x227417f870d0de2 0xe7c1d0839d0f16 0x19841198ab9139e))) (q (q (w 0x196c11b80cb02f6 0x128419a83330aa2 0x2c8427686f7025a 0x15a44eb8bf917ee) (w 0x289c02280170c92 0x398475f834f0202 0x303c0108e51002a 0x139c021831704b2)) (q (w 0xaa40bd82328043 0x155c38686d10aa2 0x2ee4391878b0942 0xd3c0808a271572) (w 0xeac1c5833284e7 0x1cec18e870d0dfe 0x198432d84a109da 0x303c010883704e6)))) (q (q (q (w 0x4041a782591ca2 0x5c32480431d7e 0xc5c73084e7008a 0x224c38c4021802a) (w 0x10fc26883fb0492 0x8dc13f838b0632 0x163470f86810d06 0x1d043c083350666)) (q (w 0x13b439d89e10dfe 0x141c2c384e702ea 0x313435b4043855e 0x966416882f02eb) (w 0x1a6c42481750ef1 0x1734096417584b2 0x1840e8425985a6 0x8cc0c182051806))) (q (q (w 0x289c1cd839f105e 0x246434d889c840b 0xeac02183ae84e7 0xd44276873b0e1a) (w 0x1a6c44940438a0e 0x134439a42a9919e 0x16342c883f5087e 0x25644db84eb0d02)) (q (w 0x1c14383870b13c2 0x9640ba42ab8a0e 0xaac1d583af055e 0xaa413980170c92) (w 0x1af4026824282eb 0x10fc748871b0bb2 0x17041ea83f50bb6 0x1a0c2c6859104be))))) (q (q (q (q (w 0x25644db833109d6 0x198c18d86f713c2 0x273c38287070e16 0x5d412282050756) (w 0x404083810f1d7e 0x128425f804301e6 0xaa41398a27002e 0x20ba026c50706a2)) (q (w 0x5ec0c48233073a 0x1c8c2ab814f0aa2 0x13432d8661139e 0x289c02280170a0e) (w 0x398472883510042 0x1ffa026c015062e 0x15440a7866f0312 0x289c2b480170cb6))) (q (q (w 0x84401a807e820f 0x404606407f944e 0x128403f8ebf181e 0x13441b8569020e) (w 0x39842738e5106a2 0x8418b8a27002a 0x4044e885e2809b 0x14ac2c988371d7e)) (q (w 0xf242f48a1909fe 0x12fc121818d183a 0x199c501865b064a 0x5c010804d1422) (w 0x289c00a8e61008a 0xfec1284021862e 0x2ee4341833309a2 0x10fc0508e5106aa)))) (q (q (q (w 0x1e042c685910aae 0x1cec4f086ff0e82 0xaa413980450bce 0x5418b8e610202) (w 0x2fc542404d8a12 0x4fc199895507f2 0x1b4437f89e10282 0x10fc264878b0f02)) (q (w 0x19844b587230d02 0x1924728865b06aa 0x289c29d8045002e 0x398408082a904e6) (w 0x1fe2508509002a 0x5c02684a1134e 0x15c451d404d862e 0x5c1be80a11406))) (q (q (w 0x83c1db4107944e 0x8401f804d1d7e 0x271c352410f862e 0xdcc3918e450cc2) (w 0x155c087834906f2 0x3944283820f008a 0xfc0268ebf020e 0x3912087c3170042)) (q (w 0xedc0a0c37906e6 0xfc107810f1392 0xc5c0268ebf0042 0x43e5d78002809b) (w 0x85c01ac0351da1 0x8401f804d106e 0x289a010c317144e 0x1bfc5c14035806a))))))) (q (q (q (q (q (q (w 0x2f8c39d831d071e 0x5c324807f187e 0x394c00a8e61008a 0x1e4a026c6790042) (w 0x28841dc85570676 0x13475f81411392 0xd2401a8837008a 0x35a44da83b880ff)) (q (w 0x141c03f4141802e 0xd441b81411ca2 0x15242a385e280ff 0x11400b865b0d4e) (w 0x41c29a41418a0e 0x41e00b86670142 0xeda026c3550099 0xb9472b407f80fe))) (q (q (w 0xacc2a183a70cde 0x1fc1c989f90772 0xc841ca407f802e 0x816283872282eb) (w 0x127420889ef1cb2 0x8940aa815310c2 0x172c2e98a410452 0xd2431683a70c56)) (q (w 0x1fc0228015076a 0x155c19286670cc2 0x5c27381751892 0xacc301415393f2) (w 0x9466ad86a8848b 0x18c192824502a6 0xc20a9c393072a 0xc0414a83ef0266)))) (q (q (q (w 0x9a430d83b50792 0x188c3178c590596 0xad401e8d5b074e 0xa0449586a9047e) (w 0x27e4010801502a6 0x19bc1c9839500c6 0x54e00b84e702ea 0x5020bac5691c0d)) (q (w 0x11472882050cc2 0x39840108e53021a 0x15a441b8557002a 0x5061a48153144e) (w 0x3afc2a4854716f5 0x504333837d0cb6 0x394c0868045002e 0x20dc00a8e610042))) (q (q (w 0x5060a98a270ad2 0x1bac19b82f30cf9 0x196c35d80c70cc2 0x128400d834b06a6) (w 0x59c0b28305105a 0x219c5968c3f09de 0x1bfc4f089591722 0x1d2c3a087430d8e)) (q (w 0x41c72885070b1a 0x15d441b82330282 0x5c32485570ad2 0xaa451384e7008a) (w 0x39840108e53021a 0x289a083c01502a6 0x39fc17a41418c0a 0xf143968681050e))))) (q (q (q (q (w 0x13bc2c685910ac2 0x276c3a0867d187e 0x1b5c36a89590d82 0x86c09682330282) (w 0x9cc00b8649044a 0x434513853b0552 0x13473042598a0e 0x2847288507002a)) (q (w 0xf12026c153020e 0x164404085610d5e 0x1b1c3a088670b1a 0x59439d89e1105a) (w 0x2c04276816902ce 0x198412c4081821a 0x8cc04084a10cb6 0x3afc112821b025a))) (q (q (w 0x11400b8507009a 0x9cc00a8e6100fe 0x39440108e530552 0x1360a981070142) (w 0x196c0a086610369 0x847298045002e 0x20dc1148ebf06aa 0x284728807f009a)) (q (w 0x540a98e61020e 0x13b40b4831c8103 0x8cc04084a11602 0x8a41118ebf181e) (w 0x284728804d106e 0x3984729810d020e 0x192400a807f02a6 0x842738045002e)))) (q (q (q (w 0xa62868028809b 0x3a344b082d11c9d 0x303427f8cd50b32 0xa475f8227025a) (w 0x20dc2b4803513ae 0x5c25084b50086 0x434513853b008a 0x39841a880211ca6)) (q (w 0xa6026803f002a 0x153c2cc844302b5 0x289c27f80cf0ad2 0xa432d866d0b7a) (w 0x295201ac01709ce 0x14400d82370632 0x13bc157827f0192 0x219c19a8333187e))) (q (q (w 0x1bfc4f083af1722 0x1e2c3c0870d0d8e 0x198401a89cf0d02 0x5c1a880290cb6) (w 0xfc1548273008a 0x84729810d009a 0x4d2014c0151cc2 0x43427689e10e82)) (q (w 0x286201ac0170cce 0x128401a84ff0126 0x199c501865b064a 0x394c0148e511422) (w 0x5400b8e61144e 0x1962014c021008a 0x64c5b4403581ae 0x1fe4ab8b908087)))))) (q (q (q (q (q (w 0x13c439d80818d8e 0x18b449683d90127 0xc68e810d0942 0x11400a8823111e) (w 0x2c02050c0290042 0x41e08680c992ae 0x5c05084511421 0x4d64ee81c68143)) (q (w 0x5c05080d70cbd 0x5c228865e8143 0x54e53488068283 0xa20adc9b90531) (w 0x139c24a81b5872a 0x135445941c78282 0x22dc1e984ff0a0e 0x9661828866844f))) (q (q (w 0x278436386ff0f02 0x89c2768b010e76 0xe2400b86491156 0xf641324227821a) (w 0x1b8c2d884ce850f 0x10e413286e90e1e 0x9fc18c89d707a6 0xebc1d5801d07b2)) (q (w 0x1c146c28b8309e2 0x1b544ac86c113b6 0x140c086807f0dae 0x1e9200ec1070a16) (w 0x23244a180831bb6 0x741de88cb0f92 0x89c083850d0a0e 0xa402680450c92)))) (q (q (q (w 0x50425a84a10142 0x101a00ec1c7002e 0x33546ed8443172a 0x13fc4f88cdd0b32) (w 0x13aa113c88509ce 0x89e33c822717f2 0xaae238876f12d5 0x89c159c3d918bd)) (q (w 0x5400e888507a6 0x12840508021008a 0x71c00b8141096a 0x89e15984ea803b) (w 0x50425080a117f2 0x2412169c015038e 0xb4404183af09d2 0x1e7c235888b05ae))) (q (q (w 0x33745bf859919aa 0x21dc16984ff13e2 0x1342738045002a 0x50425a80a10cf2) (w 0x741e681c7002e 0x2e4421a8b9485a7 0x1cec00186c70086 0x115c014804509e2)) (q (w 0xf240e381410942 0x10e169810d003a 0x139c5998edb129d 0x24a2179c5070cf2) (w 0x3b6c64287b105a2 0x139c17985990926 0xbce1ec84ff021a 0xbcc33f80810f15))))) (q (q (q (q (w 0x11435386610086 0x71c0508029009a 0x243a021c2d3003a 0x335404983d90c3e) (w 0x128401480450086 0x71c00b8141096a 0xb4c086801d079a 0x41c050850709fe)) (q (w 0x1284014804505a6 0x3b6c6ab401d8282 0x115c5fb89e109d6 0x3b6c40d40438942) (w 0x11ac16b8c170bba 0x2dfc2cc881f0f32 0x141c3de881519aa 0x202c02184ff0a1a))) (q (q (w 0x84022801d1032 0x50425a80a1009a 0xeb200ec1c7002e 0x1c3436386cd009e) (w 0x222c235877505ae 0x19ec66a85990982 0x14ec27384ff13e2 0x20a4442887908ae)) (q (w 0x10e33c8e1306a2 0x10c04182b302e5 0xd4433c83891c26 0x1d044f082268087) (w 0x22046b4888b0bea 0x840a9804316fe 0xa425084b5038e 0x1a344428017008a)))) (q (q (q (w 0xd440a0804d0cf2 0x27c400a80a1003a 0xd44442804316fe 0x128401484e7008a) (w 0x71c00b8141096a 0x740a986790d1a 0x54010804d0142 0x17d463980028087)) (q (w 0x141c61f89e10e82 0x13e45b8b7f1166 0x1e8c1848edb1171 0x54c0218877009e) (w 0x504250801d0d1a 0x1340108045002a 0x166200ec0a10cf2 0x272c59140439b2e))) (q (q (w 0x2c0418e81630f8e 0x13fc08688b7187e 0x108456589d8809f 0x128432d854f0cda) (w 0x15a44b98043009e 0x8402280170c92 0x21dc05080290712 0x7445688b7002a)) (q (w 0xd4c17a404f809a 0x1b043a086810cfa 0x4c36b86d512b2 0x58c4198b911696) (w 0x15440a786610fd2 0x1924250865b19ae 0x22d4455853b008a 0x141c00a8877021a))))))))) (q (q (q (q (q (q (q (w 0x1340148db50142 0x188445e4081802e 0x30fc4f08741057e 0x22b400a88770102) (w 0x22cc28387a3003a 0x24e050804d009e 0x278461f84a11969 0x155c14c81418e82)) (q (w 0x13c45985070126 0x21dc0508045002e 0x13400e88ad002a 0xa642838140809f) (w 0x11400b85571346 0x5443b853b0142 0x24e026801d115a 0x2e4434684ff12bd))) (q (q (w 0x19840b18b7f0086 0x20432d85511166 0x19e402280170942 0x22dc00a88770142) (w 0x13c026801d115a 0x114064404f8126 0xa400a8877021a 0x22ca027c04f009a)) (q (w 0x13c27f85070086 0x5c45b88ad0126 0x13e00e80a1009a 0x13c2040c5c107b9) (w 0xbfc040c0810196 0x1c5c3be86ef099e 0x9fc12486bf0d6e 0xeac1d783190742)))) (q (q (q (w 0x4c4ac89db0e0a 0x210c3f986d70daa 0x6145c886f313aa 0x4340da81630326) (w 0x242c42089f10db6 0x11432480150086 0x19e41c4804d09ce 0x141c27f804f003a)) (q (w 0xa46da80a10a16 0x18b47514093802e 0x238c16b8003182e 0x38ac23583850f4e) (w 0x1f2c71d859916fe 0x141c4eb809311b6 0x5400b84ff0a1a 0x740508679008a))) (q (q (w 0x6bc3724093809e 0x273a064c10d181a 0x14433080c70632 0x219c5c1801b0cb6) (w 0x6bc37b84ef0942 0xab45fb8bf9181a 0xe2402280170c92 0x50608680a10052)) (q (w 0x5443d8e3b0191 0x740508679008a 0x2e42064c093009e 0x19840b1868112c6) (w 0x41c250865b0aa2 0x2840148045002e 0x1c3441241078126 0x1e2c1cf84791c32))))) (q (q (q (q (w 0x1a044e7896b040a 0x6d6605865882e7 0x1afc3c583a116d9 0x11e438d893d0f06) (w 0xa642c8843f0ac2 0x1d0c4ac81b4838f 0xc9444385dd038e 0xd6402280170c92)) (q (w 0xa44b98dff06ba 0x220c41488790cf2 0x2841a880151116 0x71e02780931db6) (w 0x71c353866102e5 0x220c3f286211116 0x11400a88791052 0x25cc049804f0142))) (q (q (w 0x5020b9c0c90052 0x4341a88c0d0782 0x24c02780a102e6 0x2841a881068283) (w 0x2c8c55e4107809e 0x153c2a8842102c6 0x11a40b1852e82e7 0x35d459184211396)) (q (w 0x128427584ed07aa 0x139c5fc81af02e6 0x1e4431783a682e7 0x25840b9868d1646) (w 0x275c08388810086 0x5c04980c90282 0x1340108045002a 0x7c05086790052)))) (q (q (q (w 0x221c0da888a803f 0x5c3158621064a 0xa643a18959002a 0x5443d89f11102) (w 0x28433c84e7008a 0x7c2b48557003a 0x1b1c37f82588087 0x2c042f1873b1192)) (q (w 0x128424a8547187e 0x192434086610cb6 0xe242738045002e 0x43400f85690052) (w 0x284027804306a2 0x14400d8e248127 0x2e445c186d309de 0x1bfc4f083ab10ce))) (q (q (w 0x1e2c3c0870d0d8e 0x11400b86490126 0x434014838909ce 0x284027804306a2) (w 0x14400c80c68037 0x2e446c28b83073e 0x1b1c37f83ab10ce 0x404040198e1a)) (q (w 0x1df437784cf05fe 0x92435f86b70e2e 0xebc13f83190742 0x1c146c28b830756) (w 0x43436b86d50d82 0x1e2c03f808186a2 0x21043f980190e76 0x141c285890b1192)))))) (q (q (q (q (q (w 0x11400b86490036 0x15a400e80290712 0x10c1a8801f0aea 0x203a00dc0a1009e) (w 0x8400e801b14f6 0xe8413f82f68037 0x2041d583af0a16 0x1b5439d878b0e0a)) (q (w 0x2edc00c86f313aa 0x76086835102d6 0xc64157827f0745 0x1c141d5801f875e) (w 0x1bcc4ea8b910daa 0x74021c957021a 0xe2402280170c92 0x5407183510052))) (q (q (w 0x3b8c050804d1e3a 0x246442480210036 0x10a00ec699119e 0xd440148389008a) (w 0x3b8c050804d1e3a 0x5400d80e30042 0x13e34c89191092 0x157c20a84ab0a89)) (q (w 0xbdc378878f05fe 0xe8413f86e10492 0x1c141d583af073e 0x1b5439d873d0f16) (w 0x2edc00c86f313aa 0x233c00e804f02d6 0x192434c88491232 0xa41c48045002e)))) (q (q (q (w 0x2840268f1d06a2 0x38c0108ee3021a 0x13c200ec0150036 0xbfc00080cb050e) (w 0x1b8436f86f10dd2 0x1b5438283af04fe 0x27545c8839f0742 0x20f408680250de6)) (q (w 0x6439d81a111fa 0x48a012c351118e 0xeac38286d50b06 0x1f3c1f986b9073e) (w 0x1dfc17b8ab90a0e 0x23f441e88ff021a 0x231c00c878b0e76 0x5c324838906a2))) (q (q (w 0x21c1cf8a548033 0xd4400c8b1114e2 0x23f4463883d021a 0x13e6b48e368033) (w 0x6c0268f1d05aa 0x1b5404388668103 0xeac5388705018e 0x59c08682470742)) (q (w 0x1c1436a807e8127 0x6203fc351075e 0x59c049807f0102 0x5c324802502ca) (w 0xd440148389008a 0x13478e801501c6 0x231c0108ee30142 0x114021801b003a))))) (q (q (q (q (w 0x3c741a880290712 0x8477180a1009a 0x23f441e801501c6 0x384200cc01b003a) (w 0x6600d801914f6 0x1e0434086610069 0x12f427d401b802e 0xc945e0865f144e)) (q (w 0x1ba419882650b7e 0x28c32486df0d72 0x7600b80150032 0x97432f862315fd) (w 0x19242df85e1064a 0x5c00a80190146 0x249c5e08e5a8043 0x640518017064a))) (q (q (w 0x843168025802a 0xc17f86f10e26 0x7413f82d5132a 0x25240e181030212) (w 0xe8400d86d50dee 0x19241d583af073e 0x6f40d08017008a 0x1a0433080f08037)) (q (w 0x5c00d870712b2 0x64c0c882428037 0xbb40e180f3171a 0x23f43638bc1003b) (w 0x227470f86990f16 0x280c022801b1232 0x5c00a80190146 0x273c25c879a8037)))) (q (q (q (w 0x1141c4839d144e 0x5c00a80190146 0xa61f682428043 0x2e3427e81930322) (w 0x1e2c36381c301e6 0x196c19286610d02 0x21d407184b91782 0x280c02280210036)) (q (w 0x5c00a80190146 0x10a406982428037 0xf8c5f38b6f14d6 0x34f449d84f9064a) (w 0x280c25484b91782 0x5c00a80190146 0x1ba40008264806b 0xe84000c6df0d72))) (q (q (w 0xebc2d88285073e 0x1c1433f83330756 0x1b5c36a89590d82 0x16fc6bb81c313aa) (w 0x196c32f8661064a 0x6405180450c92 0xe2400a80e3002e 0x6c27f8035144e)) (q (w 0x6f40d084fa8087 0x6c27f8035144e 0x640518043097a 0x90a00dc017002a) (w 0x2f040c9819105da 0x20f44168b8d0d8a 0x1a6434d80f30dfa 0x20a442489d5132a))))))) (q (q (q (q (q (q (w 0x11400d8239046e 0x5400c80a31406 0x311c121401b802e 0x14644f78c3b0fc2) (w 0x2f0401a83250a46 0xd4473080e30972 0x640518a030d1a 0xe9433c8017002a)) (q (w 0x64c1f6871e8087 0x13625c8b8d09fa 0xcd4199827f0001 0x640b88010dfe) (w 0x3cc5c681910099 0x192458b88070002 0x62401440018b7e 0x12e47548b8d09fa))) (q (q (w 0x4fc05f86b88053 0xcd41998ebf04fe 0x20b401480f30236 0x473082731ca6) (w 0x1c3436886ff075e 0x273c3c5839f0742 0x13fc33080210d02 0x2f0401a865b064a)) (q (w 0x280c02286490972 0x5c00a80190146 0x1eaa000c0430036 0xfcc59087b30d32) (w 0xb5c35486091692 0x18bc1d78e11005e 0x1e1c001870d147a 0x5c2ee867f0f16)))) (q (q (q (w 0x12a4022804f0043 0x28c02180171406 0x9477180150032 0x35c32c86611db6) (w 0x10c00b801b0002 0x1fe434c87f08003 0x1365138bc50037 0x2c5c0c6864b0465)) (q (w 0xa409581250486 0x13425c8bc1064a 0x5400c80a31406 0x53c1214029802e) (w 0x8cc1768575099a 0x2f0425c8e611ca6 0x5c00a80190146 0x1f7c00e87e4809b))) (q (q (w 0x1e2c363804d12e6 0x196c27f86610d02 0x11425c8bc1006a 0x5400c80a31406) (w 0x40148043002e 0x289c3648016803b 0x11c43118e36806b 0x1ecc29f8260809b)) (q (w 0x1a6403e8091177a 0xb8450d8e36809f 0x1134135407f859e 0x1fc50e83d30f66) (w 0x13c01883d507ca 0x144c4bd811f0082 0x1a64026896b09fe 0x1363178e1104d2))))) (q (q (q (q (w 0x321c0828bcd0f65 0x1341f986231c6e 0x19bc004862f1c22 0x1aa435386090cc2) (w 0x114001829d072a 0x640518a030952 0x289c0218017002a 0x3b8c00d8699006a)) (q (w 0xe4c00e80010052 0x70a026c01d144e 0x3ec2898e370c6a 0xb241f9897b0c42) (w 0x1340178c270afe 0x28c5018045006a 0x38c02180170032 0x6c0148ee3002a))) (q (q (w 0xa7a01ac001003a 0xb241f9897b01f6 0x1362ab8c270afe 0x1b04382801f0665) (w 0x70c4ea86d70daa 0xe9a00fc0fb16fa 0x18bc3548393056a 0x19e400b8a03009a)) (q (w 0x3b8c51380350036 0x7400080e30052 0x13600a80190146 0x6ec16f80eb1c85) (w 0x562027c219015e 0x13c0d580730a32 0x86401d8393072a 0x2eac03e87ab0006)))) (q (q (q (w 0x38da027c11f038a 0x94311867f0bba 0x38432c862d0cc2 0x13c36b8959002e) (w 0x25ec0268e11005e 0xe2441e88fd003e 0x3b8c00d803501c6 0x7451380010052)) (q (w 0x6405180171406 0xc0218045002a 0x74513801b0d92 0x942000c0170002) (w 0x24ac1928b35005e 0x20fc69084bd003b 0x640518a0b137a 0x18c1c48015002e))) (q (q (w 0x7e5138393072a 0x11f470886211c6d 0x1eac63a896b08e6 0x150c10b821307e6) (w 0x5c64786610cde 0x295c1f940258cf2 0x256464782bd0cc2 0x381c07d81c30dae)) (q (w 0x25ec1aa80251dc6 0x86c2a1402580c6 0x28845644029965e 0x1dec04e8bcf0a86) (w 0x13ec01ace4d041e 0x7c00380250052 0x640518a03008a 0xe4c00a80e3002e)))))) (q (q (q (q (q (w 0x289c0008f1d072a 0xa401a8e06803f 0x1aa415a89a8804b 0x2cd4122802f076a) (w 0x1de425e892b064a 0x28c5018d91004a 0x18c00b80150032 0x965138393072a)) (q (w 0x1de425e8d230039 0x5400b80190146 0x289c1c9839500c6 0x1e1200ec01f0d32) (w 0x88c3d983f30a26 0xa67718e07043e 0x1ecc71b8c9b08b5 0x85c109862307e6))) (q (q (w 0x18bc708862d0052 0xe5402282b5074e 0x1a64012897b06aa 0x150c00e80e3003e) (w 0x478e8a270726 0x7600b80151406 0x72014ca4113fd 0xbc35386a90cde)) (q (w 0x9401483a70c5e 0x289c78e801f0d32 0x5400c80a3002e 0x28c01380010cf2) (w 0x600b80150032 0x5400c80270145 0x57472c4019802e 0x255c00b80010032)))) (q (q (q (w 0x3232000c019144e 0x88c2cd401999d6 0x541858a26803b 0x7e4fc8e76802b) (w 0xec2012c0551d09 0x9e12981cd06d6 0xdac2f58d6b04d9 0x34bc1a04035839a)) (q (w 0xdac33c8bed1d0e 0xd40134043839a 0x94c31682e6804f 0xb640014035839a) (w 0x13621d81cc808b 0xb9c0218ceb04f1 0x7341b5827d004e 0x2d4c0ba86a8809f))) (q (q (w 0x390c67582b9072e 0xa2410b86730086 0x13c05389470bbe 0xdac33c8bed009a) (w 0x1a42027c1cd139a 0xbe435485950ba2 0x251c14482710456 0x13c0e6836b014e)) (q (w 0x33ac01a8042809f 0x13c0138003006b 0x73421d81cd06d6 0x7341b58034809f) (w 0x9e001804d004e 0x21b4402827710c5 0x2ce40c988650f3a 0x18942ab89eb04ce))))) (q (q (q (q (w 0xe5c02182b90d52 0x13c16182f11c86 0x29c144867917da 0x9c0e6804d06d6) (w 0x390c5ae82751466 0x19e45f682c305e2 0x7341b580a70512 0x10ca01ac027009a)) (q (w 0x18c422082a70a96 0x181c15c86a9006a 0xbc47218043072e 0x9c05382890586) (w 0x2fb41338457009a 0x9e0e6836b0cf2 0xd60bb86e70005 0x226a013cd69004d))) (q (q (w 0x15c0dd40439aaa 0x22a2026c19f0332 0x27a2027c7c506be 0x144c15540558436) (w 0x38dc70880e306aa 0x230203fc97b1cb2 0x54c41140819202 0x22f41a889368127)) (q (w 0x2a241da40a19116 0xd7c4b440bf8d52 0x1f1c6f088bc818f 0x22cc45688b91182) (w 0x32e16b8a1a8193 0x37a078c3510555 0x1340db40df822a 0x1e043b78a60809b)))) (q (q (w 0x2164000830b01c6 0x19543534103944e 0x41e42c8001020b 0x18b416b80210f61) (w 0xebc30a899d1c6e 0x1a043c5870d0d52 0x35c08386570cc2 0x3b8c59082171e3a)) (q (w 0x40c37b833301f6 0x145427f82fb03b6 0x38c28f897b06aa 0x289c42c80010616) (w 0x2aa477f851d1cb2 0x43 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1917106),(1,174),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(10,133606368034999),(11,1982698),(12,8744810645414271713455),(13,128657491460124),(14,1013430876934512797),(15,102816418201768),(16,70730573176183195766022305),(18,445706776968492761190770008203),(19,1581239),(20,74960522101592658541912216),(23,1094496220117393614),(26,87971601817739),(27,7121280982050149761170),(28,864778000343892001),(30,130304208887976),(31,128655746875456),(33,8265006138415116664865),(34,12953460909),(37,455612715245090992391564951686),(38,544759510605645776477924524178),(39,9150422813657874776121),(41,1271282688770091462077457424766480533688680471),(42,869290946961055897),(44,497712046973484638866670493838),(47,14362001441),(51,136354207522995),(52,66800715464475091397607563),(54,6383294111765882896523),(59,584369360253532965990552436874),(60,66498447125093785481150608),(61,73148867591322213893497014),(63,41210936227059705810264797192760598560),(64,9150593972440189042721),(73,9150449851754554531870),(75,136903694680245),(80,9150666030035837517881),(81,14362787926),(82,37222603098597377640277616519279640711),(83,1121499123901980838),(85,8634062630274930524298),(86,1121499123834839191),(90,579422132977856125801994436714),(92,8634058116778422968353),(94,8634067138824441004115),(95,13577794536283472535632),(96,4462672361673624434188937089769486),(97,67707926518185004035686433),(98,3813882065134531181969828853543102339344777250),(99,299615645461932312132623532057),(100,41210936217157393979016444960349552672),(101,34155733432787281914363921),(102,534854176828936409132123234440),(103,8634085150472828559449),(104,1013430326440222859),(107,1917155),(111,64987511238522682488291475),(112,1859759),(113,128657491673142),(114,92918531571846),(116,1085492869622636697),(120,4462429728448608024118696989876256),(122,66800826086393288456257672),(123,8966090515553747280019),(124,1026942225773822109),(127,9150666050926625734753),(130,133605428453555),(131,128657626185939),(133,8486488680436113793171),(135,106114214789273),(136,123709018079389),(137,569521335145023207765188395208),(144,1013430327178420377),(150,128655343878160),(153,963870386419859607),(154,279803768244540444497489870862),(155,599235522975885525957647655083),(158,9731956871),(161,10589421956753596620825),(167,1053963273782313099),(173,11843354684208932642848),(184,10551947470165694996494),(195,8633918487047965851782),(202,837756402579759239),(205,133603213631566),(206,4361178634399294756335854894129287),(209,579422133937091328381411270790),(210,8080516178032161185927),(224,2089306092920087586909012038434833),(231,5903674260600472608903),(258,36574286124867380379582496),(262,6899870500923605393498),(280,1053944573895909405),(281,128655343976476),(286,1013430326641500311),(287,94018043199622),(288,98416089710726),(289,124804368777350),(293,106114617442447),(294,95117554827398),(295,74960485190077466081837190),(302,194621209395299),(305,1324087979945549830),(317,55012618834602977764950150),(320,8966135554849025515698),(321,239478555724302879372056982676053456799775627191435274),(326,1008911880251736097),(327,8855410050012112601245),(329,616562149463711930147339354166),(331,136905573990569),(332,12987052816778924843040),(333,8855450571410420662287),(336,4624931670845772440949297649016846),(340,15704997955),(344,1094493471136735379),(347,58337496888945382551404692),(349,1035928528602734689),(350,128657961525405),(354,9150454355355659141272),(356,118210990121095),(360,34155069282441684479819793),(372,8966131050149953347719),(373,136905305702581),(382,53199119357155448965939336),(384,8412584594056007590023),(385,62871558931738411075223692),(392,837769598330101906),(393,788217356300263559),(394,1080987069696835665),(398,849263441162063704976221536281),(399,337595668729131504088866364965738403586062),(402,15705358563),(406,968361341193633816),(414,1053968769125638291),(435,106115221545105),(443,1121529913650462902),(447,1998957),(448,963870386419859479),(450,1085492869623087313),(491,9187573048775831920855),(493,1292580927314640918),(504,75264561364439886183399599),(505,128657894621280),(517,1089973926376087722),(519,16926990841650492131713038),(526,120410080764061),(527,7564079388915934544008),(539,1053966022695542922),(546,1089973926577488042),(552,227),(553,66800826302568819349110920),(556,4340945741489597362302450498011150),(559,65289410557456870878118033),(560,12322933991431280402446),(563,8302007728900404797600),(566,125359158403281),(567,1094498968963309715),(571,1117016417344381082),(573,66499000698567076326113426),(575,8412728726838752960665),(576,1026937277300465809),(578,123616354638624696635285538),(581,1094493471136538771),(584,1089990971021205705),(586,121510397894811),(591,12987016787981905813536),(594,1121521666105204940),(596,133605092925618),(598,34155733468823776454246414),(608,911196412064140109638250856502),(611,846853145309220564801958363154),(613,123323051700608133906350132),(614,1094495670428213395),(621,4665484102188652763256395961466894),(625,995394484165582994),(633,3691789782859409328379071029248014),(642,8080642294215360282803),(652,1026940026482163865),(660,10551785325185745502233),(666,75264635291046463315312792),(670,8486466157489234174016),(673,1026926829993549984),(678,1094477525533565062),(684,12618036865563303231567),(685,102816082534539),(690,130306826453197),(705,10551893412126692392977),(706,123159932829755),(721,131953879015536),(722,100953275899579284265820174),(725,12550774955),(726,136355885244595),(727,8265069192108837552161),(729,8929061901822569136274),(732,1094502817254269082),(737,4868357728522675850205876942798927),(742,87421443293329),(754,711654513233231905),(755,12618009843415447429145),(762,12987016787981637378080),(768,130305953980587),(771,133603213631658),(774,8043645209531005018145),(781,1080994218401956012),(796,9187573048773214306472),(801,14765662413),(805,120410617389210),(809,34155069282443883503075345),(818,55012028466727876987764790),(821,1121529912375124149),(827,837771247731761298),(837,75264635318065312367788238),(838,1116998272919207993),(839,1121515067021893802),(847,1783488131715776570),(853,1117022464725639347),(854,9003092100538791796908),(856,8265127720761850642528),(857,842257802512646278),(858,14647012050793696149510),(861,14942159955973048975366),(862,15089733908562725388294),(865,3023169),(866,3514655),(867,3547423),(869,3481873),(871,3449113),(872,3547417),(873,188030850195478),(874,3383583),(877,9150593972441799458873),(878,16309256373),(883,788217906391629963),(889,26296202859679909463449626),(891,3383607),(893,8265006119717513207839),(895,3547447),(897,80273610948675),(902,3547457),(911,711649014735487006),(912,102815747006621),(913,36574286124867380446691360),(915,3481935),(916,3514703),(917,1982650),(924,3514711),(931,29319845722928921377816598),(932,869295894897623185),(935,1080944184179867760),(936,599233709255209296722970951818),(938,10588913033502559690766),(940,3481959),(942,16711909557),(943,1008927827197239452),(944,36574286156395326617550880),(945,8966104026902922125513),(947,15772377293),(948,702641815480746012),(950,1089973926376145066),(952,1116972981198831736),(955,8929291613992276902068),(957,87421443252359),(962,3579064710499651502097),(969,134156526633137),(991,684627416971264024),(1008,990912328974688403),(1009,824246703410585742),(1014,7600896314770914394139),(1015,129205167079578),(1019,8486340030308973068315),(1043,116009685147786),(1045,819735405792378934),(1047,837749804301860922),(1049,864771402066083904),(1050,968361341394993287),(1051,128657894359136),(1052,9150593966943838666809),(1053,133605361148061),(1057,1008886590141939808),(1059,1040449725516931207),(1061,102266997989527),(1063,133603213615274),(1065,4178636939804741314811721683304474),(1066,1026919683100868776),(1068,1982682),(1069,15503720512),(1071,6715335506192166428726),(1076,5030631862445970944682165109637176),(1077,102816082509963),(1100,7084234306634415071249),(1103,837768498281513018),(1107,711652310518341665),(1132,16644522104),(1138,1013430875927601309),(1142,123709018054809),(1143,594280135930730809413403525292),(1147,564567458592767445992035500180),(1149,12617969311017995788313),(1153,8264961087019841667105),(1155,119859250921496),(1158,1008905284121591904),(1167,1080962878159519856),(1170,8080642278820653785222),(1173,133605830647955),(1181,1094495120471548102),(1183,12322934001327489499206),(1184,102266326679576),(1186,106115221397649),(1188,3383655),(1190,1008911880251703329),(1191,9150621011627119288416),(1193,8486367051903113371681),(1194,12618009843414642122777),(1196,3449209),(1197,36573843362462369485094944),(1200,1026944424327389391),(1202,8486321976872633163830),(1203,34156139369260888915304480),(1205,36574286124865180886564896),(1207,13872496542763753201752),(1208,2892063),(1209,120409074057373),(1211,15532703509397612847192),(1212,6715331001493094449206),(1213,128657491427352),(1214,12550758539),(1215,1697887849535651862),(1216,1058466873409683663),(1217,1026940026280878283),(1218,34156139369251542462447686),(1220,14631256171),(1221,1008911880251637793),(1222,871575682010008341325995057232),(1223,1094477525801844870),(1224,1013406134097330321),(1225,968374535870169230),(1226,11437526296992653131814),(1227,12282290311),(1229,10551974489564368805902),(1232,725165861937872960),(1235,136905506832562),(1236,869297544836251801),(1237,123708548259985),(1238,968361891486441614),(1239,968361891486449817),(1240,1026942225639629000),(1241,932341340871843994),(1243,3514721),(1245,1085491219751575712),(1247,6862904954082770862138),(1248,8412728725739107090592),(1249,1026944423991443609),(1250,125359426871496),(1252,120959232483488),(1257,1544765462205054998),(1261,3449175),(1263,26599578080260235488083990),(1264,3383639),(1265,3088727),(1266,12282306727),(1267,26599578134329822517215302),(1268,106114617548960),(1271,125359158419656),(1272,9150593984536427307062),(1273,12654903332112488210463),(1274,7600770210677578539041),(1275,720663362091032723),(1276,229),(1278,136905506881720),(1282,986391133402873998),(1283,1008889889078911009),(1286,842269348257251467),(1287,132504104665263),(1288,136905506963634),(1289,986406526632845459),(1290,3383631),(1291,102815814008966),(1292,136905507012824),(1295,2941271),(1298,26599578080260235488075790),(1299,15705260218),(1301,74961702814824861019668632),(1303,58035339139943329654644769),(1309,9187573048774825017497),(1310,3481969),(1311,8080619773467974385802),(1312,1116994424628682904),(1315,8634062630277010899082),(1318,65289669010057027776749704),(1319,1508759207657734176),(1323,13872496542762679066649),(1324,1116976274834137143),(1325,133055940870240),(1326,990912328639144095),(1327,131953878524016),(1329,58035339135439730027274273),(1331,29319845686895725909377038),(1333,1026941125658230984),(1334,8634062628074900676755),(1336,19647258430258388293386262),(1337,16712098012),(1339,9150620954450769600583),(1341,207),(1347,123615100291544634567647238),(1350,1026944424931295389),(1353,8486470663288824971398),(1354,1013428127551529110),(1355,1094495120404332698),(1356,3449191),(1357,8412728729038447386839),(1358,1058469622188753101),(1359,118211594215559),(1362,1103507267595632840),(1363,819754099772031030),(1364,1026944424662982860),(1365,968389382498336903),(1366,1013430876397363357),(1367,123709554942109),(1368,1121521666642092236),(1370,120410617782426),(1371,1026944424931451080),(1373,136903694032953),(1375,1121515067424448672),(1377,120409073991837),(1378,47153494035810483368894497),(1379,864776900026572833),(1384,123709555318944),(1386,8412728728488221696160),(1388,123709823721632),(1391,133605831155925),(1392,986375739837407374),(1393,133603213631642),(1394,1094495120471548054),(1397,133605831188693),(1398,1094498968963555482),(1400,1013412731167154318),(1402,12986944727638752886809),(1403,16376406235),(1405,118211594494102),(1411,34155733468823776722681870),(1413,1094498968359362743),(1415,8634067138824709456076),(1420,1013430876330262673),(1422,29319698144468883111936022),(1423,106115221397657),(1424,8412728728488221335697),(1425,1026944424662892697),(1427,134702725243050),(1429,123709554925713),(1430,10551803340134145040406),(1431,106115020071065),(1435,37887460552264118936831550390198853646),(1437,986376289995956366),(1439,1589814654229102662),(1440,29319698112943136233275424),(1442,16926990841650492131721238),(1443,36573216146123571549315086),(1446,133603213394067),(1447,61057026490673648194666635),(1450,601707171482019217629267410998),(1451,1058466323049701515),(1452,1121529913046163637),(1453,58034269170230913495998497),(1455,869296444452053046),(1456,1585388571379499040),(1457,1008893188419747873),(1458,806232304901111955),(1459,7933036814230610911367),(1461,13208413754460270772294),(1464,15436898511),(1465,8634085138375918829601),(1467,118761685926023),(1470,2398346975798534291481),(1471,125359426314385),(1472,8486475169637500305608),(1473,11437373169657520209951),(1478,8966144560948835467414),(1479,136905506963666),(1480,10551929453568162258970),(1481,130307229155533),(1483,16712098028),(1484,98416425255046),(1486,8966135548799832473746),(1488,534855084408654759800486330503),(1489,100949475365906288218857546),(1490,87971601760395),(1492,14765629643),(1494,9150512907648506642489),(1495,869290946692645017),(1496,120960977617101),(1497,123709756686541),(1502,24181431311140196295327758),(1504,1094498968963571890),(1505,1094498968963571893),(1507,8117288055794293702795),(1509,73450582456316567458594962),(1510,123708816728209),(1512,11806208973588706598929),(1515,10551929459065653248025),(1516,968361891486474387),(1518,87421711687819),(1520,986376289995858059),(1523,601708682971479263127449272524),(1524,1058466323049865370),(1525,8855306452925152616608),(1527,869297544836096145),(1529,111229477430235300407083097),(1533,15705333959),(1534,968361891486376071),(1536,986404327542382734),(1537,120410080534685),(1540,963870386017198219),(1544,6789226074074862731402),(1546,120960976576587),(1547,34155991687204313848217632),(1549,118211594018951),(1552,68917073748281311054004381),(1554,972895731106177177),(1555,125359158263965),(1556,1121529913046163639),(1559,13577312602188029632529),(1560,15772115115),(1562,235),(1563,133605831139541),(1566,106114617417873),(1567,12617969311018801094687),(1568,106114214731921),(1573,1013428676904624273),(1575,8966104026352293486731),(1576,827016490278240978391219650574),(1581,68915892971992665942253714),(1582,1094495669891588250),(1584,986391134678106271),(1585,788217906391621767),(1586,986376289995923603),(1587,71637488879305603310796973),(1589,842269347921674374),(1591,716156463526002742),(1592,810742502202261534),(1596,58034896418080613427060769),(1597,815247750492995727),(1598,864778549428609088),(1599,968389380350853254),(1603,1080994218401956011),(1604,995415378779332754),(1605,65289410570967669760229511),(1609,1117013118272561307),(1614,8264857502583775559738),(1617,1013422626838913172),(1618,73450730012249808406995078),(1619,788217355763310608),(1620,102816082509967),(1621,968370137823658119),(1622,9187505475537685807239),(1623,950362337122140307),(1624,102815075917963),(1625,7600878270131204579382),(1627,134156526633132),(1628,9003092074696912765099),(1630,15772074038),(1631,1121502421430042769),(1633,65289927304997658451706002),(1634,6457072074813548388382),(1635,6494042137350181625991),(1636,788223404620783751),(1637,1026944424327389329),(1640,16712040629),(1643,990912328639144093),(1646,9150404799260976144438),(1647,1117015867252736089),(1649,1008911879848984609),(1650,1080981022584717456),(1653,106115221545133),(1657,9187347845151808798750),(1658,255044967790932805512935505942),(1659,842269347921715334),(1661,8855364996965891448886),(1662,7121262966551994310710),(1663,8412728727934975844506),(1664,68917073743778261719703712),(1665,8412728725739174199456),(1668,824246703410618515),(1669,7084252339176946802713),(1670,720663362090942603),(1671,788217906391654539),(1672,1026944420635943057),(1673,824246703410593945),(1674,106115221414045),(1677,9150639029324163661929),(1683,15839535323),(1689,34155991687204313848086545),(1690,136902151102633),(1692,13872496542763753201720),(1693,1099011914909573335),(1694,1094495120471548039),(1700,8412710711340798935190),(1703,74962440810706193436057772),(1704,134156526149804),(1707,8486430102296889712670),(1710,1094495120404078731),(1711,810742502202212376),(1712,1053941280395296874),(1713,102816082665619),(1714,1026919682631098536),(1716,241),(1717,136905507012792),(1718,123709756735696),(1719,1026944424595751072),(1721,15704998003),(1724,1094502817254269129),(1725,702645114417979425),(1726,1008893188151312417),(1727,810742502202146832),(1728,1094495120404390089),(1729,54408192786748712834834463),(1731,106114684543121),(1733,133605830910133),(1734,720663361889624199),(1740,106114617442449),(1742,65289927304997659861041304),(1745,1058466321506099357),(1746,102815075917981),(1748,102266326728734),(1751,8265010635967833505825),(1753,12987485162342346924063),(1755,788217906391629969),(1756,16309297365),(1759,34156102417216046910119953),(1762,8966135553199758000274),(1764,1121502422235340957),(1768,14362820694),(1770,14765433011),(1771,9187564041576979857568),(1772,1013427024885424268),(1773,1026944424863801489),(1774,123708011618457),(1775,14765465781),(1778,136902151151776),(1779,9187505493131415257245),(1780,950361788171845811),(1781,16309256405),(1782,1085491220019675281),(1783,702645114417717281),(1791,9150404801458388541468),(1793,26296534923593984359268377),(1795,981871590655615111),(1796,8892357563211104788625),(1800,128657491869774),(1805,15705260099),(1811,62870046285209169762017416),(1813,8966171583096624423118),(1817,562165413741641321675455296180960576946210),(1818,113643491624268673533354039),(1819,131957100593264),(1820,13208332681419566997542),(1822,810742502202245148),(1823,8855473044873370263623),(1831,128656686399566),(1832,136355146842232),(1833,128655343992862),(1834,119859653853248),(1835,134156526633141),(1836,136355147104376),(1838,128658297274470),(1839,106114684493969),(1840,128655344189494),(1841,7969961829224621981831),(1842,8855148809893817745441),(1845,119859251167286),(1846,986394431937814670),(1847,711654513232846881),(1850,106114483216529),(1854,54408008319310178454085665),(1856,8855139800492855271457),(1862,131957100331120),(1864,128658297012326),(1865,106114483200145),(1866,9150593986187239162008),(1870,74961665925842512922214550),(1871,1013430876867133593),(1875,824246703410520199),(1876,8966104026349407748235),(1877,986388934446801043),(1878,824252750724522122),(1879,8043483056850581823504),(1881,8560262142083443261511),(1882,1013430876934234265),(1883,1053939631262097546),(1884,981886983147176070),(1886,133053390454808),(1887,128655343943704),(1889,119859250855952),(1891,972895731106586825),(1894,100949475365900790123339790),(1895,8634040080387332194393),(1896,123709756670112),(1897,12953460905),(1898,842273747645841542),(1899,118761685377159),(1900,8486466127797655748697),(1901,231),(1902,1094495670428688586),(1905,128657491476510),(1907,8634085111984552419361),(1908,8634085138376321482785),(1910,864778000343957537),(1911,34155991682700714220716049),(1913,8265123235304366096417),(1916,1786042),(1917,8855364983771751915550),(1919,1026944424931434711),(1920,15705350362),(1921,96723215973969593341706272),(1925,1013428127618302105),(1926,106115422740637),(1933,1013428676904345745),(1934,128657491755072)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2456446 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2aa401086430b39 0x29ec01740219dfe 0x426354810390b2 0x13d41fe8db907a5) (w 0x42422681070b32 0x216401081030b32 0xd4453840219e02 0xc0b18cf68213)) (q (w 0x25ec6128ee30386 0x1bdc362878114ae 0x2ddc18580e30dfa 0xf8c19286570cc2) (w 0x13d42008a191cb2 0x289c00084f901e6 0x48e01083f310b2 0x641da86410c61))) (q (q (w 0x38c1a483511e3a 0x289c42c80010616 0xc2a6801a8033 0x76c6588ee303c6) (w 0x1aa400c83330246 0xf7c2008a191cb2 0xc2c07182fb07c6 0x2ddc120802107e6)) (q (w 0x13d427c80f3061e 0x21645138001020e 0xf4c5fd8c368033 0x216408384f50032) (w 0x29ec5c040199e02 0xf2435386551db6 0x6642c80010032 0x2e40f78da51dc5)))) (q (q (q (w 0x2e678e8a2703b6 0x396200cc1030031 0xc2c07180f114e6 0x21640178a270002) (w 0xfcc708801909fe 0x55403f40f18042 0x316c05f86670772 0x28f40788f1d0d4e)) (q (w 0xc1c18785f50e8a 0x3c0451380010616 0x2164017801909fe 0xfcc3118e3708e2) (w 0xee200cce110042 0x640ed80b918b6 0x289c0008307061e 0x841f98f0110b2))) (q (q (w 0x2d8a00cca7b0006 0x20ca03fcd7d165e 0x238a05fc18d0312 0x43440d40f19c7e) (w 0x1a5c4464107910e 0x30d400b412390ea 0x32e23e80ca8283 0x27ba024c0490199)) (q (w 0x54e77c80cd93f2 0x289c1b285fb06ed 0x27f414b86390282 0x289c3af86131562) (w 0xf341e481410cce 0x4043ea415582a6 0x4062ac84ed110e 0x32c0018ca70599))))) (q (q (q (q (w 0x9c1868339007e 0x179c07e8e611ca6 0x2bd43a089e109da 0x32e1a480010a12) (w 0x32c6e884b91a91 0x41e685571096 0x321c33387931d1a 0x8c46b481530792)) (q (w 0x5542b488370466 0x32e0a08b97186a 0x199c6b58d790a69 0x35c5c7415d8ad2) (w 0x3afc0ae80cb0942 0x2e5c61a815502a6 0xc945c740cb8282 0x286418885e9097e))) (q (q (w 0x32c2988a3b06e2 0x55461a800105d6 0x54c1e683c91ad2 0x3be2065c141172e) (w 0x20da065c0cb0aea 0x7dc3d640d7986a 0x54e56387f31166 0x55645e84711159)) (q (w 0x22920aec431189d 0x2ebc4c5416b88e2 0x90c32f417383b6 0x13e42a88b9901a6) (w 0x3b7425c8b770862 0x32c539814082eb 0x8042c280428197 0x41a0ccce55120e)))) (q (q (q (w 0x13b42758c3f1966 0x3742083c4eb1aae 0x67e27f85071a7a 0x31c20b9c1731af9) (w 0x335a0d0c2db05be 0x3bb42b48af70caa 0x366400b8ee30002 0xa320d5c1db0c52)) (q (w 0x3b8c5bf8baf1076 0x20640ed8629002e 0x36644a641af9b52 0x36a40d781ab8356) (w 0x61467f41af83b6 0x6ae0ed81aa836b 0x3664146881916fd 0x5a0e3c1db0356))) (q (q (w 0x73631480e11b16 0x1c7c048803b05f9 0x7340d08c711ac6 0x6ac0d781c70ab6) (w 0x125c14741a183b6 0x2b6455241af9996 0x6ba0e3c57f1656 0x2f346818aa90912)) (q (w 0x2c8c02489c4835f 0x15fc129825506f2 0x1aa2024c57b0aee 0x2e5c42c41cd8572) (w 0x7360e685690572 0x2162109cccb0f29 0xcc75942198ad2 0x30bc05484610bb6)))))) (q (q (q (q (q (w 0x11d451e86cb0e4e 0xca40ac403385ae 0x73416240a982be 0x73601382570772) (w 0x2044286831d09dd 0x87e40383810f7a 0xb12113c667052d 0x7ac3cf4231804e)) (q (w 0x7843fd423990ee 0x27d44564245903e 0x9260038ca4848f 0x2128cb230241) (w 0x37aa129c017060e 0x7ec3e342558b02 0x1fca12bc7bb0fa2 0x1bcc071425983e6))) (q (q (w 0x2052130c0a31dc6 0x982132c8810de6 0xbec33b839702c6 0x2a3455642618692) (w 0x9a625c8c1a84cf 0x207a135c9ab156d 0x9b645e87b503d6 0x226211cc239100d)) (q (w 0x9c645b87a301d2 0x7ac3ca87af01d1 0x2cea138c27103ce 0x2162139c17b1b1a) (w 0x79c4114015802a 0x161444d42758fba 0x371406d8ae284ef 0x1fd213cc30b1616)))) (q (q (q (w 0x78645b881903c2 0x1fc213ecbe10ed1 0x11fc2cd427f8d3a 0xe5c5ce42858b3a) (w 0x2240e842878972 0xb5c45d417782ee 0x7fc00841d18f66 0xa26092812b065a)) (q (w 0x6ea147cec71701 0x5da03ac20900ea 0x8246864177840e 0xa5e1058d088413) (w 0x344a14fc2151b6d 0x8840d742a78422 0x376403886ac835f 0x16745e68ccb038e))) (q (q (w 0x37942a142ab8afe 0xf6428384ee855b 0x104c2ab8a66855f 0x153a159c5550aa2) (w 0x1b54209874116c2 0xacc0b181c5177a 0xad630086a88567 0x23ea15cc629002d)) (q (w 0x8a414242bf8a1a 0xb3e1b883428587 0x18b41a2826f0575 0xae615c887084df) (w 0x131a169c9bb1519 0x9c42d42d58e62 0xb9e0f2858285c3 0x1f02012c02503a9))))) (q (q (q (q (w 0x14145d842ed8c52 0x6475f82530616 0x27141768aa90002 0xbb400b851b0fa6) (w 0xbce31187c085e3 0x1f8217ac18b10d5 0x1efc24588590ad2 0xbde17a82f11956)) (q (w 0xbe60c786290031 0x1f044a087c105ee 0xbf66c08ab685ef 0x166a17fc6e70f81) (w 0x76c77683058afe 0x19fc1d4863c860f 0x241c2b481748613 0xc5e75e82f11d7e))) (q (q (w 0x145b38627086d 0x27040cd8131045a 0x115c24180f7152a 0x27142b48219005e) (w 0xbc43e9857b0afe 0x367210cc31705ee 0x25840cd84a90966 0xc5c17b87d308ae)) (q (w 0x8b617882190b32 0x3cc25482d10425 0x1f643e984f91b3a 0xbdc3de87c705e6) (w 0x1a3411687cb0b32 0x84e178821914e6 0x42ee86250fa9 0xb5c3538c170b5a)))) (q (q (q (w 0x84c2598ccb0f2a 0xc1c3e387d30d1a 0x1f642cc846b05ee 0x86453987dd05e6) (w 0x17fc643421385e2 0x84c30386a91726 0x864178831705e6 0x324c01441418282)) (q (w 0x1f845c9861b1986 0x1f3c69384770ad2 0x1f2c15e87bb1b7e 0x1f6417880030c5e) (w 0x6f40a0802705e6 0x35ba014c2ed0fae 0xbc43e9822b1896 0x2fac47742138282))) (q (q (w 0x166c2cf81cd058a 0x1e5401487bd042e 0xbcc17887d30426 0x7a014c141004e) (w 0xab455f81cd0d1e 0x2e4c3bb807a839b 0x9c3548a730eba 0x19ac01e839680f7)) (q (w 0x3dc54a81311c0e 0x9c0178b97044e 0x27142b488590ad2 0x734111821700f6) (w 0x50417982f10fa6 0xbf401740298052 0x20c2d28582807b 0xa6014831680f7))))))) (q (q (q (q (q (q (w 0x343c04a832d03ad 0x36940cc41cd8f82 0x95c3e888a703b6 0x36dc3e04213874a) (w 0x84e29d82128433 0x84c3e7817b0431 0xe9450388a704ae 0xae2109c7d103b6)) (q (w 0xbbc6c142199782 0x25141dc86a70656 0x7343de81db0aea 0x1f4410987c703b6) (w 0x5ec17f87be844f 0x89c6be82731426 0x284c3df422783b6 0x39bc6bd8be117fa))) (q (q (w 0x89e3e881db044e 0x2240ea818b120d 0x1f02044cbfd0f7e 0x22409281d7012a) (w 0x89c3e881db1cde 0x8ae6a78cb68113 0xf6410fc21f1045 0x7043cf422d8146)) (q (w 0x244116840f19ba 0xe0427984db08b2 0x72c02e82fb131e 0xb2c654839302c6) (w 0x19241c480a300fa 0x246316862f03b6 0xc430d83c907dd 0x24ac14080e50d52)))) (q (q (q (w 0x7066c5801f0722 0x13cc2078cdd1449 0x20c43d41cb8146 0x20c473422d8f3e) (w 0x34e476c42578f72 0x13bc66f82570536 0x1bf437b87390f02 0x28c0e5822d1706)) (q (w 0x87c013838103b6 0xc41ea83ef00b2 0x7041ca82fb131e 0xd2432483890266) (w 0x26a401383b903b6 0xa2c65b86670cc2 0xed46c5801f052a 0x1660e081d88063))) (q (q (w 0xfcc4b58a771639 0x7241ca85ad148e 0xc54434805901e6 0xc410b8d8719be) (w 0xa5404882cd0546 0x7c33086670516 0xd2405189a9196e 0x18a41dc81db076a)) (q (w 0x3846c586230c5e 0x2e3a018c0270c5a 0x41202cca73092a 0x319c3544091892a) (w 0x1a842b88076820b 0x195c1308193020a 0x2fbc10d820f0122 0xe5c1c980591482))))) (q (q (q (q (w 0x384018829d1ac6 0x76c1da80270c5e 0x32e2018c6290772 0xb6400f884f0cde) (w 0xc601882e505ba 0x2c9a02cc2e51aa1 0xb7400f80590582 0xa94311822a803f)) (q (w 0x7c1da83f1088a 0x102a00fc031004e 0x9c018801f053a 0x1542018c003003f) (w 0x375418880d901ba 0x16651380010ad2 0x1de2bc83851bcd 0xae2048c5690aa1))) (q (q (w 0x19bc72b41058cbe 0x7064d382b88267 0x1b9a04bc4a5012d 0x263c00b41c9831a) (w 0x72e00580070002 0x3bb2107c2490571 0xa3401c81e116fe 0x76c4f486fa83c3)) (q (w 0x84e10987c6842f 0x1efa0d5c1ab1af9 0x20c3aa421f83fe 0x79c3ca422b85ce) (w 0x7ac3de42498f32 0x24ba124c24903fa 0x9e405142579a36 0x22c5a742619ba2)))) (q (q (q (w 0xc430880968117 0xdd412d82eb19a2 0x96e25c82b8812f 0xae213cc66f0571) (w 0x196c15c42818cae 0xa562d382b88517 0x131214dc98f0571 0x199c15c42a58c92)) (q (w 0xb0633682b8855b 0xae2168c4b50571 0x12f415c42e5897e 0xbb632a82b885cf) (w 0xae2177c30b0571 0xc3415c42f1861e 0xbde54b82b885e7 0xae217ecaed0571))) (q (q (w 0x30dc15c42ff9b72 0xc2e57582b8860f 0xae2186c93b0571 0x1924248430f87ae) (w 0xac615882b8862f 0xae218ccc5d0571 0x3dc15c431b95be 0xc863b182b881ef)) (q (w 0xae2193c4cd0571 0x2f0c15c43359796 0xce632485b2866f 0xae219dcc290571) (w 0x2d5415c433f96b2 0xd0e5a682b88683 0xae21a2ca110571 0x34ec15c434b9a7a)))))) (q (q (q (q (q (w 0xd4e6ae82b8869b 0xae21abc5b90571 0x2e3415c43599b02 0xd866bc82b886b7) (w 0xae21b1ca730571 0x3aa415c436993fa 0xdb63248a5a86d7 0xae21b8c46f0571)) (q (w 0xbc15c43779256 0xe1671582b8805f 0xae21c3cedd0571 0x19243a8438b97ce) (w 0xe8e324876c8737 0x4da1d3cb8f0571 0x66c15c41378c92 0xea632488588337))) (q (q (w 0xae200bc649002d 0x1b7415c417582ea 0x48e3248122875b 0xae21d8c6490e55) (w 0x57415c419f833e 0x95612a82b882bb 0xae2174c2e90571 0xa1c15c43c595ca)) (q (w 0x9a613482b8850f 0xae201ec03d0571 0x98415c41338266 0x9ae1358dda84c3) (w 0xa6a15cc2f91955 0x27e41ca82a3026e 0x4de31182b9072e 0x5a1a1c34318d5)))) (q (q (q (w 0xbe409b43c78c52 0xf2e12d8a46826f 0xf3615c82f90d65 0x7641658caf18fd) (w 0xbe415c83cd024a 0x2d020ecc2f910d6 0x78c40e42b988e2 0x25400142f98ff2)) (q (w 0x1dec6378664812b 0x27a41c143cd97ba 0x30d400b4383954e 0xdd41b3822e879f) (w 0x18bc42b43679bca 0xf5e1e48e9487a3 0x25921eec61d1115 0x2dfc3cf43e18c4a))) (q (q (w 0xf4c22781b887c7 0xf9c26f81b687cf 0x5ec2b588e50b3a 0x368c00143e98416) (w 0xfbe1d883a9002e 0x5d428a861d0931 0x96c2218b0f07a6 0x22021f8c38706b2)) (q (w 0x309c4e287e503ea 0x30f442b43f5910a 0x21dc3cf87e507ef 0xfe610081ff03ea) (w 0x3c6c77f80311cd5 0x77443b879f100e 0x15fc3f281f303e2 0xfd41fc88810ad2))))) (q (q (q (q (w 0xeda1fac8850f86 0x215a1fcce7516be 0x1246ee8aa713d2 0xfe43cf81f91102) (w 0x2202024c3f503b6 0x7ec0fb83e387c6 0x77c1f143fb910a 0x201a1f1c88503c6)) (q (w 0xfec43b83e30092 0xe0c42b404987ea 0x3454597837d06f2 0x7b4101880710ee) (w 0x15fc44083f503b6 0x217a1c1c0490fca 0x6b422f43fd92f2 0x309c1fe81cf022e))) (q (q (w 0x23c07a4117910a 0x45c23683fd039e 0x23e4428c27008e 0x21dc1db8e9316bd) (w 0xe0c3cf808f1206 0xfd402487e50afe 0xfdc43b404983b6 0xf344428b7f1206)) (q (w 0xfe4403408f83b6 0x1f941fd83e310ee 0xbfa047c1db011e 0x201c4408b21079e) (w 0x22143f281dd03ea 0x3d604787c30092 0x34546c38ddf19f9 0x36941f48e6a822f)))) (q (q (q (w 0x21dc10088811656 0x1240ed8885022e 0x45e07a808f0f86 0x22045e681c70d4d) (w 0x3d408b880703d2 0x76c442808f0f86 0x544651408f8092 0x22042cd83b71646)) (q (w 0x8e40f281ed0f86 0x1240ed8885100e 0x8c207ac08f0f3e 0x328c344832b02a2) (w 0x2d7a08bc01d0d4e 0x22020a8c7c31392 0x76c0a881ff022e 0x3454047879f0092))) (q (q (w 0x2a94353411781ea 0x5420d6cad9003a 0x45c0d6888103fe 0x1240ed88851a2a) (w 0x45e07a808f0f3e 0x36944c18c031cd5 0x1f0c2ce8aaf0a4e 0x21dc10181fd1102)) (q (w 0x76c44280f5022e 0x3d6047879f0092 0x27245538baf10ad 0x1f0c44088771bba) (w 0x1f940f881f903ee 0x124047879f01ea 0x1894443404983b6 0x3d63118856811f)))))))) (q (q (q (q (q (q (q (w 0xa0208bc2d30b35 0x5ec67f41518942 0xf3c12a8cca835b 0x4461108111110a) (w 0x71e1118d010039 0x2a342be84831a05 0x201a0e3c223038e 0xf840518049144a)) (q (w 0xe1a0e7c4ff0146 0x22140e78aa9084e 0x335c73041cf879e 0x7761e7856b04b6) (w 0x14dc5a383c90179 0x73c1c281dd0146 0x15ac43d888f0f86 0x38a05ec807079e))) (q (q (w 0xfa405e41cf997a 0x4443cf8885039e 0x2bc473540bd87a2 0x1f4041880707d2) (w 0x4443cf8885017a 0x6b205ec3d110f6 0x6b644281cf0416 0x1ea0e7cc210b35)) (q (w 0xba03dc6d5142a 0x184459141dd8ad6 0x7415e82c50d52 0x2c8a00ec57f0446) (w 0x166c2ce80bd0c86 0x32c11cc57f110a 0xe040a185828503 0x139c140821d0f86)))) (q (q (q (w 0x1e7c43d888f0092 0x6b440383d10222 0x15fc1d6801d10ee 0xa0644280cb07de) (w 0x1c1478182d707b9 0x5c434c86d51112 0x2f42cc83f110fe 0x8b43cf88750092)) (q (w 0x6b440383d10222 0x15fc1d6801d10ee 0x28c44280cb07de 0x87474f401d8502) (w 0x15fc14080a3003a 0x5c632188ec803b 0x15fc2cd88851646 0x2224766808e8503))) (q (q (w 0x11d436c822b0e4e 0xe0414985830106 0x166c28e85250146 0x12444582390afe) (w 0x4443cf81ad100e 0x7444281b510fe 0x375a00ec2810f86 0x744428077110a)) (q (w 0x1dc05e811680ef 0x764428281003a 0xc7c03bc07b0e09 0x1a9c15680bd1e06) (w 0xb5c10e83ef0092 0x8b400e822310ee 0x21ec23a81ad100e 0x1e7c07a888b07a2))))) (q (q (q (q (w 0x1dc781408f8222 0x6b44038049017a 0x88c43b82d7043a 0xf4443d8475003a) (w 0x4443cf80f51116 0xebc55d84c080ef 0x147403d87050ed6 0x6b4403804900ee)) (q (w 0x74111887705ae 0x222c1e8887b08ea 0x1de088879f01ea 0x2a342ca85970065) (w 0xe042c1808f0db2 0xf4443d822d00ee 0x87443b80f51116 0x4443cf801d0446))) (q (q (w 0x6b44038049110a 0x9dc1018ec2803b 0x7ec44d40339caa 0x81203bc8910fce) (w 0xfcc78e80a306a2 0xc203dc32f0032 0x1fc4c5408f826e 0xdcc1bc800c80ff)) (q (w 0x210c0f68010817b 0x4466d7800281eb 0x22ca08bc20104b1 0x45e10981171a16) (w 0x4de6bf81f91c79 0xdfa061c0910185 0x17744b789670cc2 0x1894313888710f6)))) (q (q (q (w 0x1d0c4ac861d1116 0x223c02485570b1a 0xddc06a835a835b 0x3ada0fcc3350432) (w 0xed41cb8c5b06a6 0x220439183490d1a 0x14642528aa9111e 0x198419b804909fe)) (q (w 0x7e410c82f1069a 0x155c55a8325110a 0x2ca100c25b0aa2 0x11cc445879f1c12) (w 0x163a059c88508e2 0x81602480b3167e 0x16c10285691101 0xf54201887b00c2))) (q (q (w 0xd2c18683211056 0x155c20983590402 0x154417b8ab507a6 0xbc419b825b05fa) (w 0x221419281f90432 0x96c5d98aa88403 0x1b5c4bb888a840b 0x17f458781c30c42)) (q (w 0xd842ec88870d52 0xe9c44783d70a72 0x13fc07986610092 0xe1c18682050636) (w 0x29744038163069a 0x64c1a0811f0056 0x13f444281f90aa2 0x2d5c100402b84b6)))))) (q (q (q (q (q (w 0x12941a5838b1056 0x864178825b156a 0x70a109c88503f2 0x1d2c6a486c701e6) (w 0x814440858d0ae2 0xd04403834b09fe 0x96c0248193031e 0x88e2ab888503f2)) (q (w 0x13fc2ec81ad0401 0xd5c1a58a9f005a 0x15a4440888506b6 0xb612d830b0426) (w 0xb44158353050d 0x22140fc821905e2 0xb40b18222805b 0x11240598b40805b))) (q (q (w 0x260c1e9887b1102 0x8c27f831b040a 0x9a41a583e507d6 0x104c0c983d50682) (w 0xb41c385510056 0x12410c833703f2 0x215a015c25b110a 0x1562015c02b01c2)) (q (w 0x31e4421402d8992 0xa04cc099013a 0x2b1441940b385c6 0x1060208156835b) (w 0x20ba0abc3510755 0xa100c189031a 0x56c0ab421383b2 0x88e14f800282b7)))) (q (q (q (w 0x210a115c9f916fd 0x278c341422d96b6 0x23424084688473 0xa062cf894c84b3) (w 0x22f212cc9f904b1 0x27cc276428783de 0x3d607a871e8527 0x109402d830307a5)) (q (w 0x27e4240808d04b2 0x167c26b896080b7 0x2364fc82290586 0x8a60008dd50621) (w 0x13204dc09b0411 0x6040c183a9005e 0x86c0d9404d8436 0x1344fc851900de))) (q (q (w 0x140988139028e 0xa026ca7b004e 0xa940174139859a 0x4c40a68b1e828f) (w 0x2f20a6c027000a 0x86c0a6816100da 0x13401380050262 0x1141d9404d93f2)) (q (w 0x1a40dc40458436 0x3b4c006406980de 0x51410d83b3008a 0x14098804d01d6) (w 0x43a022c9f9004e 0x2f458f404d8436 0x14013827b05b2 0x18c026800313f2))))) (q (q (q (q (w 0x14098804500ba 0x27e40d74045804e 0x27e42528cc2809b 0x1b64fc83d280c7) (w 0x2712037c9f91385 0x27e428c40eb93f2 0x5164fc89608263 0x2b520a6c9f91551)) (q (w 0x27e4007416193f2 0x364fc800c801f 0x1292004c9f90011 0x27e418741af93f2) (w 0x86e4fc846c8413 0x215207cc9f901f1 0x27e4535425993f2 0xa7e4fc8c5a84f7))) (q (q (w 0x26c2152c9f91995 0x27e465642bd93f2 0xb164fc8d488587 0x376a169c9f906b5) (w 0x27e468842d793f2 0xbfe4fc8d6485fb 0x2a32181c9f91381 0x27e459b430b93f2)) (q (w 0xa864fc82a0861b 0x3a2089c9f90225 0x27e468140e993f2 0xc6e4fc88f6861f) (w 0x942180c9f90601 0x27e40da425193f2 0x99e4fc8266836b 0xaaa142c9f90509)))) (q (q (q (w 0x27e413542ab93f2 0xf64fc803c84d7 0xfc218fc9f907cd 0x27e40e3432193f2) (w 0x73e4fc81ce838f 0x7e205ec9f90179 0x27e410241f993f2 0xcae4fc8a9a840b)) (q (w 0x219ac08f106d 0x27a448643238646 0xa441dc43238646 0xf2a191c3b70646) (w 0x156c00b83f3030a 0xcd41918837045e 0x52427c43418c5e 0xa7c15083b50a46))) (q (q (w 0x94c00081cb04b6 0xc5441b81db002e 0x170c40a87ad0106 0xe9419183411342) (w 0xcd4311862f11b6 0x245c4bf8d388543 0xe9c17d86611072 0xfcc000825b069a)) (q (w 0xb8c3e880fb002e 0x243c07082a1044a 0xc8c31189130c5a 0x9c4408335102a) (w 0x295a070c8370062 0x155c1b142a18cc2 0xcc437e89b70b1e 0x3bec17d82cd04be))))))) (q (q (q (q (q (q (w 0x18bc1d18393198a 0x33cc311829d1ac6 0x30f41da83670692 0x2054013880705c6) (w 0x6a41b141ab8356 0x8bc14e83970746 0xed41dc837519e6 0x31c20d4c1ab004e)) (q (w 0x6a416c8097812e 0x25a0d4cd350c46 0xdf46758d35141e 0x1b4a04bc8090352) (w 0x230a0d4c8c5021a 0x188c42e41ab94f6 0x97e316885c845f 0x232214ec0cb11a9))) (q (q (w 0x141c40687c90242 0x13ac0d482bf09fe 0x48646283c1077a 0x4820d4c62f10b9) (w 0x48646a8b6b143e 0x23441e183bd0196 0x5340ba42cd845e 0x24fc4648a9d0ad2)) (q (w 0xb343ad825b0e52 0x1a7446a88c716d6 0x224c34b82a90196 0x23341e183bf077a) (w 0x6a4461822f11a2 0xb36314885c82eb 0x36741e2828f0479 0x64000820504b6)))) (q (q (q (w 0x21740ec832f059a 0xd3211ec85d078e 0xb341928019055a 0x2a645b588d5078e) (w 0x8f4464893f0e4a 0x21741e183bf077a 0x230c11788d1119a 0x293a11ec1750352)) (q (w 0x1fac49f847103f6 0x155c2b485751192 0x482147c3bf077a 0x7c455828f06c6) (w 0xef44678699118e 0x217411788d10786 0x6a446188cd059a 0x21741e38175047a))) (q (q (w 0x23242358d6c803f 0xefc1de893f08ba 0x2174316801e8243 0x8ac1af87c8803f) (w 0x11d427f87a50d06 0x18bc461812108ba 0x1d6c4a487290f02 0xefc1de8b6b0bba)) (q (w 0x234401388ab0786 0x48600f88790c46 0x7c43c833b0551 0x48446a825f064a) (w 0x2174314825f119a 0x235407982ce8243 0x142428386d30f92 0x11c439289e713b6))))) (q (q (q (q (w 0xf041df83bd127e 0x66c462801f10f2 0x232400f887905de 0x141c14e41758242) (w 0xefc1de847113ce 0x23240ba81ab0782 0x5d646888c50242 0x9c455828f06c5)) (q (w 0x66e468801f10f2 0x1c0c4068db30561 0xa3c2a8814f124a 0x1d0423880271156) (w 0x2dac4668847142a 0x1c9454c819b11aa 0xefc09088c9127e 0x21e41e188d1077a))) (q (q (w 0x18940ba825b003e 0x66c46a8b6b119a 0xef449f87251532 0x48446483c3077e) (w 0x386c11781ab11a2 0xf1c42e401f859a 0x50c5eb401f803e 0x1674074849a8243)) (q (w 0x2b64115806f02e2 0x1af416a40e98afe 0x5c616d8cc68287 0x16620bac18f1069) (w 0xf7c107419b854a 0xbda0d4c2e709fa 0x79440541ab885a 0x8be12487c70f46)))) (q (q (q (w 0xfb4120806504f5 0xb4c57d84fd01b2 0x19600c800104b6 0x8dc11d8e391089) (w 0x8ee2838590846f 0x155c2b482991225 0x41778e8c847b 0x30d471b4249802e)) (q (w 0x6440c9874e84bf 0x297c2288370851f 0x64452f429d8322 0x8645b8820e8553) (w 0x50a10cc0d901a6 0x238c0788085010e 0x1d0449b823d1302 0x1b5400080cb13b6))) (q (q (w 0x23d40868b910dae 0x14ec42680bb0432 0x64406d80d902c6 0xa744458189103e) (w 0x238a042c01f0552 0x2ee11e89810182 0x83c0d4842d04f5 0x32c49b80bb11ea)) (q (w 0x71436a87410002 0x3640698163010a 0x62440f819101b6 0xaa414e888b1252) (w 0x244c13587b4810b 0x207c73281e303be 0x62404280bb8ff6 0x216001862d02fe)))))) (q (q (q (q (q (w 0x244c1aa81e90e45 0x13fc290832b126e 0x15ac48940c18aae 0x34e40f80bb03d2) (w 0x30407b8c35148d 0xa2c33084e100da 0x45406a881f0fb2 0x2ad400582d3024a)) (q (w 0x35617280850aa2 0x36e17280850c95 0x2ec59689710531 0x155c48980db0ff6) (w 0x229417280850aa2 0x23d440f810d126e 0xb94042809101aa 0x1f457087d881b7))) (q (q (w 0x18940788c5112aa 0x15542098e8d17d2 0x35447a808505ca 0xa643a089e1142a) (w 0xb9404285510aae 0x244c06d893711ea 0x1f6065888b01aa 0x192c2b48e811225)) (q (w 0xb94042855118ca 0x1f206ac1db01b6 0x21419780d50122 0x1f644580cb05ca) (w 0x244c07f82950001 0x154400381c10ad2 0x1f4179808506e2 0xa6c1ca407d85ca)))) (q (q (q (w 0x2c042807d000e 0x2c0428a3e80fb 0x35653d800301ba 0x35404287ef0395) (w 0x35608a82c4810b 0x1f603e808514bd 0x36da042c52d0615 0x21414240db840e)) (q (w 0x1672042c21d039e 0x97a06ec30f0af6 0xb9c06f40f780fa 0x49600f86b481bf) (w 0x2a1a0a1c01f0d75 0x7c0624191803e 0x6a600f8e32818b 0x14a0e0c01f0505))) (q (q (w 0x3dc3a7401f803e 0xa3c1a9839680a7 0xa029c05304be 0x112c22940f78686) (w 0x1ed4112841f070e 0xba409889130f0a 0x238c1a584ff04d2 0x96c27e80231556)) (q (w 0x1a9c1608e9c8047 0x161c2c685570412 0x14c1a584ff04b6 0x77c102891283bf) (w 0x1f6429486d50e82 0xd2c013888b0046 0x8141a5402380a6 0xa8449b41df80a6))))) (q (q (q (q (w 0x16342ab82090d4e 0x25643a081df1226 0x70c3ec86d70daa 0x13fc01180f3023e) (w 0x1fec0cb834b0176 0x1c00280271116 0x8e0de816300a6 0x8e011818504bd)) (q (w 0x8c40f818f04bd 0x1bfc17d83328047 0x1634330874b0516 0x24dc06983550182) (w 0x18c3ec881f1226 0x4ac2ab82bd0656 0x2ad427f80f3023e 0xd2c2aa82d30aa2))) (q (q (w 0x1c011825f04b6 0x8e013888b00a6 0x7044cd80510385 0x1d2c38686c70da2) (w 0x222c3ec858d14b2 0x4bc08f855700c6 0xb4c2a88ab501e6 0x1f412d884d123a)) (q (w 0x7bc0de834b09fe 0x4fc0d3858c80a3 0x1b5c36a86cf0e82 0xd3c07d8b7d0a52) (w 0x4bc1a3405383de 0xcdc48f406385de 0xc9400182db05be 0x1ed42248427014a)))) (q (q (q (w 0x1e142b8832104f6 0x2aac27e88e307da 0x1f64164811f0262 0x58c0c287fb00a6) (w 0x8c45e81bd00a2 0xd2c27f82691226 0x96c54f80631116 0x8c0ba881e8047)) (q (w 0xa3c07b402384d2 0x8e12f81df0046 0x298a022c00b0089 0x51c6444051945e) (w 0xde013803680a7 0x93a031c1d90339 0x2c012407d804e 0x262c1388038804b))) (q (q (w 0x4341ed8b90814b 0x30612d85508177 0x3b3a04ec09d0005 0x542069c0cf0456) (w 0x3ee4b785590cc2 0x79c48982fd0fb1 0x207c122826d03de 0x87c008413f917a)) (q (w 0x546143881e828f 0x5d644881ef1011 0x262a0cbc4710565 0x2a20cec2db05b2) (w 0x4420d3c11f0076 0x18412141118b0e 0x9cc786855503f2 0x96c013817b1cda))))))))) (q (q (q (q (q (q (q (q (w 0xeb411841c19426 0x284c13e41c3805e 0x76c6bd81c317fa 0x14a0e1c11103ea) (w 0x9e46ef828b0382 0x3c34118803704aa 0x76c0e18bd91a2a 0x377c11841c18222)) (q (w 0xf3c0e041c39a2a 0x3a4c67941c194f6 0x1d2400141df9afa 0x77e6be8e6f03be) (w 0x32fc73a8de51cf9 0x1c8444f41e383b6 0x78c6e48e9305fe 0x78e0ed81c1197e))) (q (q (w 0x32a06dc0db0005 0x78e0e081e30712 0x76c0eb8d0d0511 0x7d4653800283eb) (w 0x76c0f18d7b17b2 0x7a40e081df03fe 0x35ea0e0c58703b6 0xea2044c5870112)) (q (w 0x77e0e08587044e 0x3b5c0a3805d0049 0x76c0e681f517b2 0x70408880891b92) (w 0x26c04f8146804b 0x51c16183b680bb 0x6bc0778bc700ea 0xbc6e480250a2e)))) (q (q (q (w 0x1742c3822703be 0x2240e68bd903ea 0x70c0e0811103b6 0x7d40ef805d005e) (w 0x4440448bd9039a 0x76c2c381c1044e 0x17601487d0804b 0xc03ac62901c1)) (q (w 0x18a402c4089804a 0x224001802703b2 0x534075859a8113 0x76c06e848d0926) (w 0x1e41e781dc8137 0x35fc03cc3291946 0x7941dc83b705ba 0x1740e381db13d2))) (q (q (w 0x22404d85e5004a 0xb7403c8c7080bb 0x71c4f483b9076e 0x76c04d85e500ba) (w 0xc01280750112 0xc2c18b81dc804b 0xf4046846680bb 0xf3c28f859f0b36)) (q (w 0x44a01ec1db004a 0x397c01240759db6 0x38400140798166 0x23617c89108113) (w 0x1e45b18b2f0049 0x104004409b807a 0x12a020c11f0602 0x3d2025c1db02e6))))) (q (q (q (q (w 0x2d8c0128115008a 0x92022c03d00f2 0x11401e80790096 0x3d402a800e8097) (w 0xde40db81bb00ae 0x2d8c01281db0096 0x12e04d803d00f2 0x76c02580550081)) (q (w 0xf403c8b63004a 0x3d2020c0030136 0x12e5b1818302fe 0x15e291811f1915) (w 0xee407a82b70179 0x56420184f70976 0x15c022804b0636 0x76c07c85730a46))) (q (q (w 0xf403c8b63004a 0x67400140458082 0x11408180408097 0x2400680f48083) (w 0x3402583b2801b 0x104073809b03b6 0xf403c802516c6 0x940ed810e808b)) (q (w 0x1540014045808a 0x39c0228379001a 0x26c5b180250082 0x92a01ec03d00f2) (w 0x76c4d6800303b6 0x2ba012c025007a 0x19201ec0b7089e 0x318c00140418c4a)))) (q (q (q (w 0x2740ed81d6808b 0x2740eb40558256 0x3b0c0fe8e5480cb 0x1cc09e80b080f3) (w 0x241f28a4c8137 0x1c6039807100da 0x262a039c1db1741 0x940ed80730b3e)) (q (w 0x940ed828100aa 0x76c140407380aa 0x15a04fc055004a 0x15e2d0830b0362) (w 0x57c0ac80ed00e1 0x15c4c5803b034e 0x76c039809f023e 0xa3202bc055004a))) (q (q (w 0x940ed80570b3e 0x254c487405780aa 0x1ce0ba889a80e3 0xa344c5803b0135) (w 0x940ed851f0262 0x8ba02bc05700aa 0x253404dceed009a 0x1540128057013f)) (q (w 0x147c185859a80af 0x76c117898b0072 0x15c2048055004a 0x25340268eec815f) (w 0x15401280af0076 0x154012809a8077 0xc2c0298e62815f 0x3b40a2859b0ad6)))))) (q (q (q (q (q (w 0x47c0ac8057000e 0xec0ed80af0a3e 0x14c271859a80a7 0x47c28f80a902b2) (w 0xec00381db015e 0xa44025800880a7 0x1b401e81a702be 0x5640768ed70592)) (q (w 0xa344a6803b023e 0x14c0ed80251316 0x183413b400980aa 0x4c410d86428077) (w 0x14c4a6800900ae 0xa004c02500aa 0x5fc061403d8116 0x12e012828d0976))) (q (q (w 0x440a0832d0b99 0x2fc3b481f703e6 0x94048818d02f6 0x460ed8a130012) (w 0x96c00486970401 0xcb40e940538022 0x284c004876903e6 0x2f846f7405583b6)) (q (w 0x1560ed8055135e 0xa40f88be10f45 0x1543f48833135e 0x76c5098009004a) (w 0x239418f826680ab 0x12c402980550ad6 0x1ac2008c1db0022 0xa029c17b035a)))) (q (q (q (w 0x2bec03640558132 0x73c02e859a80af 0x2644001405d829a 0x26613a88c08117) (w 0x3c2a04fc025013d 0x45410740a983b6 0x166c246814c815f 0xc0c01740b18b3a)) (q (w 0xea403c80b10af6 0x940ed80110052 0x15d40604029813e 0x66408b817b0762) (w 0xa6012809f0052 0x284c169836b00a5 0x14e004802503b6 0x3ae40bb827f00ed))) (q (q (w 0x7ec0198627015e 0x14c00c8e5504ee 0x46c00480250082 0x3ad2019c3b10052) (w 0x147c1d4806f005e 0xa40ed80330022 0x76c18281e08023 0xa428f8011004a)) (q (w 0x3ba40ae822c8053 0x1cc01d869b0096 0x441d881e10052 0x389a008c009004a) (w 0x8b4023835900c2 0xbdc55a80d501f2 0x76c0c2825b0182 0x262c146894d0012))))) (q (q (q (q (w 0x37a014c011004a 0x8b414d817d01ce 0xa344a680110012 0x60401e4009804a) (w 0xa34008898b0012 0x25f40044033804a 0xf7c036403d8022 0x1a401780ed00b6)) (q (w 0xcc03081b90366 0x240c0806b007a 0x253400881db0052 0xf3c012898b051a) (w 0x2409d809a8013 0x2a40a04029804a 0xbe01280090052 0xbc244849300e9))) (q (q (w 0x2401481410a3e 0xa40a082d7004a 0x172017c009004a 0x147c2cf8ad1036a) (w 0xa40a0802f0072 0x940ed80110012 0x960d080028013 0x2600882130011)) (q (w 0x6245b240118062 0x76c0088a27006e 0x31046b040118002 0x1ecc3eb8e93165e) (w 0x207404681ed03d2 0x68a008c5870022 0xa65138c6504e6 0xbc405c82730169)))) (q (q (q (w 0x3b9c0fd87f90052 0x4445d8ee916e6 0x76c2c38001002e 0x640188a268023) (w 0xbe00f8b1c8053 0x3c72019c5750fe5 0x304400140378052 0xa8c0c983968073)) (q (w 0x3c006403d8ee2 0x3e0868cbc801b 0x10624f829911cd 0x76c0de8ded0149) (w 0x12e1698dd0808f 0x8ba029c4ff0335 0x16e0ed80851632 0x1a0a02ec2210555))) (q (q (w 0x256451e8d3917e6 0x17741d587070e12 0xa9456c8a2a80c3 0x15fc115804d0442) (w 0x24432587f280d3 0xce2b4803280d7 0x4d2037c12f0575 0x22544528125010e)) (q (w 0x17cc0d5861d0d3e 0x59403781f9064a 0x104c44d87e702ce 0xbdc048864b01e6) (w 0x58c29d825b05a6 0x6fc58e4075905a 0x1e62838471095a 0x30d400082ed0d4d))))))) (q (q (q (q (q (q (w 0x1e444d80910ad2 0x22541ec8d69114a 0x3744450816314f6 0xf3c77c88a900ea) (w 0x1bc16940759db6 0x1fec1ec8078810b 0x1e60de87f70fda 0x2c1c23881bf0525)) (q (w 0x17241ae8262810f 0x97438687590756 0x1d4c375873b0e6e 0x3c40c881430ab2) (w 0x5bc043884d1252 0x4743e5408782da 0xc1a4835f04de 0x238c46f85dd12b6))) (q (q (w 0x154c2508413010e 0x374403c85750c96 0xaec042819f0026 0x4e197816902c6) (w 0x3a4203ccc350465 0xd7c75f4085986a 0x20dc0b08061043a 0x21400185a30c52)) (q (w 0xb442a9803300f2 0x2364009806b0066 0xe340b4869b02c6 0xf3c76d8d6914f6) (w 0x12a009c0751df2 0x1f9453880f3021a 0x187411440339bfe 0x2e8a025c575064e)))) (q (q (q (w 0x1cdc48b80618e4e 0xf643dc84f10456 0x43447387dd0ca6 0x24dc447842d1c06) (w 0x1ae209892d1ca2 0x1d040ab8cfb0475 0x41c39d89e10e1a 0xd444ad40798a0e)) (q (w 0x1e4216888904ae 0x7444040798a0e 0x1e4114800f0212 0xc9c2508dd100d6) (w 0x192c02585530182 0xe3400980330aea 0x1d434d8169071e 0x3b6c0de81631df2))) (q (q (w 0x11f4699400f879e 0x1f5411587b08027 0x53c120401d921e 0x15a444d4033820a) (w 0x96c097806f0066 0xf541864033864a 0x15a4026847a8097 0x1e840cb889b009b)) (q (w 0x71436c8a3d185e 0xae444d406b837a 0x6541ea841300d2 0x2a4c27e84ff04f6) (w 0xc1c16983c515f6 0x1e8431483250066 0x177403580830006 0x96c0858d69114a))))) (q (q (q (q (w 0x225445088a9037a 0x17dc15c403394f6 0xaec0cf806b92ce 0x8ac0908ebe80eb) (w 0x228c03a889b0ad2 0x177442980030c52 0x37441ec8d69114a 0x22a445088950066)) (q (w 0x12a019ca7b037a 0x163457d84fd0aae 0x96c15d819f00de 0x25bc2b480528097) (w 0xc1c0258661106e 0x393c7488325069a 0x34c07d404b94f6 0x30bc3d9804b1ba2))) (q (q (w 0x25644ed8a3d0e82 0x71436b86d90daa 0x29ec7278e91064a 0x67c23887608097) (w 0x13441b405381fe 0x96c1a6866100a6 0x92419e8e51064a 0x7a026ca7b1c9e)) (q (w 0x3afc115883708e2 0x34c1ec89df01fa 0x20c3d9804d1ba2 0x393c12b88490096) (w 0x30d47288e910492 0x3b6c019869b1ad2 0x3be41e78a7b001e 0x17d4494401f837a)))) (q (q (q (w 0x3742019c507055e 0x7e417d83510de6 0xc9472880011cc2 0x3c77c801f186a) (w 0x9ba007c3cf1db6 0x30d401f401f80de 0xea007c00f0097 0x241a01dc00f037a)) (q (w 0x78401d8ec305fa 0x3c0f381eb037a 0x1a8c33083088077 0x285430489590ed6) (w 0x13622e89850e4a 0x14e00781ef01ad 0x2b64672876700d9 0x15ac0ed812d1da2))) (q (q (w 0x104c026406d83c2 0xb442ee83d90a9e 0x4fc2358099048e 0x76c768822b00d2) (w 0x7842b5800900be 0x7842b5804700da 0xec029801d0762 0x7ac0f381ef037a)) (q (w 0x15ac02d8edb001e 0x3c0de81e100a6 0x2252007c04b0076 0x49c107401d82d6) (w 0x11e065800e8077 0x96c15682090d15 0x14e61a8028809b 0xb8c16c807f0019)))))) (q (q (q (q (q (w 0x360ed83bb05ba 0x357a008c0111221 0xdf41bd8375042e 0x360de800d074a) (w 0x2c17280d90155 0x5c00081330622 0xc01386290052 0x8e415f400b9ad2)) (q (w 0x16e61a8058804f 0xe9a034c1c90005 0x1f2a036c3451bd2 0xa037c5e70202) (w 0xb1c00140758596 0x1fe14f800280f3 0xa041ccc90005 0x33dc001406380c6))) (q (q (w 0x21e63d8002810b 0xa046ca0d0005 0x83400140999b6e 0x27e4d980028137) (w 0xa052c1a50005 0xbd400140a98626 0x23e04780028157 0xa04bc0970005)) (q (w 0xf400140af82e2 0x7e00f8002807b 0x17a001c00d0005 0x30d4730400d8012) (w 0x3401680c480bf 0x27844db85f50b16 0x1a0c3c08789142a 0x34cc3d6402d8bba)))) (q (q (q (w 0x337c01340b1862a 0x54a013c8eb0fa2 0x143411c40b393ee 0x177477740b5857e) (w 0x228445288950f42 0x2d61ec80b4816f 0x36a05cc2110089 0x80c02287a1137e)) (q (w 0x226c448804300ee 0x2c03981db0016 0x1540598ce28087 0x1b202ac09503b6) (w 0xec461a832f05d6 0x29ec00e406d88a2 0x38d43c489b70476 0xc942ee81f90146))) (q (q (w 0x229444883b11d22 0x30d445189891ca2 0x3b6c00580cb065e 0xcbc02c401d9136) (w 0x7600e8059986a 0x7600e80590085 0xe74119817b01b5 0x4c06787b312b6)) (q (w 0xd4412b801103f2 0x3a3434d8a271ca6 0xc9401f8e51106e 0xec400e8c35065e) (w 0x1b476d800b001e 0xfe005804a803b 0x766b480590039 0x11a021cc8906c5))))) (q (q (q (q (w 0x11e61a8e530016 0xce2025c01d0245 0x3fc00389970252 0x32c023804b1db6) (w 0x16608c85cc8097 0x322025c04b06d9 0x3fc00f834900c6 0xec63e89931182)) (q (w 0x21dc53d82e10096 0x32c023801d0016 0x141c06588c0803f 0x7c6e8853d005e) (w 0x21dc0aa82e11172 0x2c4488831115a 0x7e0258a7b003a 0x4b2017c01d00bd))) (q (q (w 0x177475f801300b2 0x3a447288471018e 0xd2461a8a7b1c9e 0x3fc00280070072) (w 0x3b6c017801f008e 0x30d474640138196 0x4e06b8013003f 0x3e0078c351ca5)) (q (w 0x1f2017c05b0025 0x22c1118129031a 0x94406880388077 0x22a405b8349009e) (w 0xdc401d803f14f6 0xf3c0178c35064a 0x2f4201cc013008e 0x346c0e88c2f0d86)))) (q (q (q (w 0x1a6c0968e4f0466 0x1f2025ca7b0016 0x13e105806904e6 0xec01f804b0071) (w 0x30d41928371009e 0x4c02383cf005e 0x192009c0cb003e 0xd403e801f8252)) (q (w 0x3be2017c20b052e 0x3a9c03e40138026 0xd610a8eab17c2 0x3a009cedb0025) (w 0x1ac413b400f8016 0xe675380ff0132 0x2c67180550fc5 0x74009804903b6))) (q (q (w 0x7402481db0072 0x289a005c013001e 0x3c0058c35006a 0xd600e80130092) (w 0xa9c5d2837700f9 0xbc01f8def0232 0x7c61a83251ae6 0x3c00e804903b6)) (q (w 0x3b6c01a800b0026 0xe9a005cd690196 0xe24005400f8086 0x192c30086aa8027) (w 0x61420e89730aea 0x2b0c005401d8016 0xe0f48002803f 0x2a017c3970015)))))))) (q (q (q (q (q (q (w 0xa6c00540359862 0xee0c9800a8073 0x2a01fc18f0015 0xe4400540438316) (w 0x12e0bc800a808f 0x2a027c3990015 0x16ac005405985de 0x17e4be800a80b7)) (q (w 0x2a031c3190015 0x4c64e4065867e 0x1ce042800a80db 0x2a03bc08d0015) (w 0x294005407d8136 0x22e053800a810b 0xc72046c0ad0015 0x61c00540958026))) (q (q (w 0x96012800a8137 0x2a052c2530015 0x72c00540318062 0x2b66d2800a814f) (w 0x2a059cc610015 0x285c005405180a2 0x2f607b800a816f 0x2a05fc2130015)) (q (w 0x23c00540ab8156 0x4e0098096811f 0x2a04bced50015 0x107400540c1940a) (w 0x8e011800a8187 0xad2005c03d0015 0x41201ec0c30aea 0x2de05b803905ca)))) (q (q (q (w 0x11c52382ed196d 0x17c53d805b0002 0x32da023cc35079e 0x1fc1da40c3855a) (w 0x239c69c8349175a 0x2a7c09c40c591be 0x1fc01d803904d2 0x31203fc25b005e)) (q (w 0x3163a087810bea 0x15c0668ba904f5 0x1a34199405795f6 0x1bdc02b80f3023e) (w 0xe41a584ff018a 0xc1c12d802b05f6 0xc941a68661009a 0xec05e40c580fe))) (q (q (w 0x3cc5a2403b800a 0x58c40a86db00ae 0x1fc01d83cb018a 0xac12d8307009a) (w 0x11c1e783250046 0xbec05280a714f6 0x2ea011cc350002 0x24b41ec8ba3182a)) (q (w 0x1d0402080330aae 0x2845d689db0e4e 0x1bcc36b86d90daa 0x1aa015c10d1722) (w 0x22244f885dd07b2 0x222c447888710f6 0x141c01640338146 0x206c4118efb0126))))) (q (q (q (q (w 0xb640f8801101e 0xac01dc163005d 0xbec29d8033005a 0x992015c0a30002) (w 0xbec01586db0076 0xd8a015c0a30002 0xac1d3802f0a92 0x30d419280230062)) (q (w 0x8e53d8047079e 0x24018801d03c1 0xc200eca7b0046 0x7c0f040098012) (w 0x8c00e80090057 0xb602d80c2803b 0xac00980030111 0xf3c011801d005a))) (q (q (w 0x1640004003986a 0x30d40018013802e 0xdbc4f2808a8007 0x8e61a8012803b) (w 0xea4001cd690005 0xa601a80288057 0x984283810d19e9 0x384400c8e5d08e2)) (q (w 0x38dc0718ee31cb2 0xc9453d802b0006 0x1a64779402b806a 0xc014802b0022) (w 0xc01a83f3006a 0x30d41f94011805e 0xd4437980a28053 0x38c771801905f6)))) (q (q (q (w 0xae72c8001006e 0x440b18003186a 0x1cdc29f80608023 0x9408682af0e8e) (w 0x262c283847107b2 0x1c477981510b5e 0x124029800d0102 0xa40018a7b0022)) (q (w 0x29c007400d8006 0xc94007c3a90032 0x340018011986a 0x30d400a400d9ad2) (w 0xe0068003002b 0x1e417f83650115 0x3002006c01d00b6 0x291c017839b00ea))) (q (q (w 0x30d4055803f14f6 0xea40018019817e 0x337c054800a803b 0x2e01f80bf0a0e) (w 0x1a3403780f313a5 0x128404e80a90182 0x2fc0518a470072 0x9617d803f186a)) (q (w 0x94002807300ed 0x29ec0478d690066 0x30d4053800b0002 0x2fc051801d007e) (w 0x1f4013400b8006 0x35a4489894f0162 0x22cc36d88db07b2 0x22044878089122e)))))) (q (q (q (q (q (w 0x2fc0518a7b0016 0x2e0018c350a76 0x394126801f026d 0x274043823f1086) (w 0x27c04c81d514da 0x30d400581db00d2 0xafa005c003007e 0x2a405e4025812a)) (q (w 0x132c11b8484804f 0x27844a483af132a 0xe7c2da870d0dfe 0x1ec3a587410742) (w 0x417d829902b6 0x39741ec803706a2 0x1d044c640298a0e 0x1584239883d0352))) (q (q (w 0x1140148eaf0aba 0x10c04d801b0ef6 0x944bd80270096 0x397472c83d90a0e) (w 0x2fc05180e31c22 0x30d453d800b003a 0x2c1f98003011e 0x144036400b986a)) (q (w 0x15408b81d5008a 0x2c0ed808f015a 0xda2005c0230006 0x1a4604814b0292) (w 0x400b803900ee 0x30d4001800b017e 0x7601e801e8037 0x96200fcd690059)))) (q (q (q (w 0x8d400f80af0106 0x754054808f003a 0x2740608a47104e 0x2fc003839b00ca) (w 0x6c000803f000a 0x2c53d8c35064a 0x4400540078006 0x3ab40604007800e)) (q (w 0x25a006c05f001a 0x34059808d00ee 0xc0058015010a 0xd400b4003800e) (w 0x17c05b4007805e 0x15a403380908017 0xc94001800b009e 0x18a005c007186a))) (q (q (w 0x140018a470ad2 0x1c53d8c350016 0x19843c08d38800b 0xd445c18cb70dee) (w 0x38dc07180a305f6 0x396400080371cba 0x1400180211dc6 0xbc6b4805b006a)) (q (w 0xbb42b28b0e800b 0x42b48af70d52 0xc1e78a7b186a 0x140b18c350056) (w 0x3a402e822e800b 0x240f08d6903b6 0x1661a80050006 0xc1e782ad15ed))))) (q (q (q (w 0x30d4228800f000a 0xea400c8005800a 0x2441768af6800f 0x1c61a80030002) (w 0x25ea000c005007e 0xd442ee8027016a 0x39747088e3701c6 0x2fc0518e59006e)) (q (w 0x30d40008007000a 0x25ea003cd6914f6 0xd442ee80b50172 0x384404d8e3701c6) (w 0xc72c80371cba 0x29ec00080bf0146 0x140038043186a 0x400740039ad2))) (q (w 0x4c0018c35064a 0xedb186a 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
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
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z887 := (m.upC 17 0 [16, 25] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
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
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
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
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3869 := (m.bitC 60 2 (by decide))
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
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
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
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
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
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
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
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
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
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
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
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h23 h59 h61 h94 h95 h97 h119 h126 h128
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u55 := (R u119 Z2806 119)
  have u125 := (R u61 Z3124 61)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u123 := (R u127 (R u119 Z3257 119) 127)
  have u111 := (R u127 (R u119 Z3260 119) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2456446 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3961,(R u1 Z9 1),(R u1 Z9 1)⟩,Z796,(R u98 Z1828 98),Z2736⟩,⟨⟨Z305,Z4041,Z305,Z305⟩,(R u18 Z981 18),Z2041,(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z522,Z4127,Z522,Z522⟩,Z1262,Z2224,Z3602⟩,⟨Z652,Z1441,(R u126 Z2374 126),Z3858⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3978,(R u65 Z117 65),(R u65 Z117 65)⟩,Z818,Z1880,(R u127 (R u119 Z2840 119) 127)⟩,⟨⟨Z346,Z4059,Z346,Z346⟩,Z1058,Z2064,(R u126 Z3220 126)⟩,⟨⟨Z548,Z4147,Z548,Z548⟩,(R u18 Z1306 18),Z2257,Z3670⟩,⟨Z671,Z1514,(R Z2487 u128 128),Z3902⟩⟩,⟨⟨⟨Z175,Z3999,Z175,Z175⟩,(R u82 (R u65 Z864 65) 82),(R u34 Z1922 34),(R u119 Z2889 119)⟩,⟨⟨(R u1 Z417 1),Z4077,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u119 Z1159 119),(R Z2112 u97 97),Z3333⟩,⟨Z590,(R (R Z1389 u95 95) u123 123),(R u61 Z2286 61),Z3758⟩,⟨(R Z746 u47 47),(R u34 (R u1 Z1668 1) 34),Z2604,(R Z3922 u23 23)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4023 u23 23),(R u65 Z233 65),(R u65 Z233 65)⟩,Z926,(R (R Z1983 u47 47) u55 55),Z2965⟩,⟨⟨Z460,Z4109,Z460,Z460⟩,Z1215,(R u98 Z2160 98),Z3489⟩,⟨Z617,Z1421,Z2342,Z3810⟩,⟨Z780,Z1779,Z2656,Z3942⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3965,(R u65 Z26 65),(R u65 Z26 65)⟩,Z806,(R u98 Z1838 98),Z2753⟩,⟨⟨Z328,Z4045,Z328,Z328⟩,(R u82 Z997 82),Z2046,Z3113⟩,⟨⟨Z529,Z4131,Z529,Z529⟩,Z1273,Z2230,Z3617⟩,⟨Z657,Z1447,Z2448,Z3863⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3983,(R u65 Z127 65),(R u65 Z127 65)⟩,Z822,Z1887,(R u127 (R u119 Z2847 119) 127)⟩,⟨⟨Z378,Z4063,Z378,Z378⟩,Z1072,Z2076,(R (R u126 (R (R Z3227 u94 94) u125 125) 126) u128 128)⟩,⟨⟨Z555,Z4154,Z555,Z555⟩,(R u82 Z1328 82),Z2265,Z3686⟩,⟨Z701,Z1623,(R Z2537 u97 97),Z3907⟩⟩,⟨⟨⟨Z187,Z4007,Z187,Z187⟩,(R u18 (R Z900 u2 2) 18),(R u98 Z1938 98),Z2912⟩,⟨⟨(R u1 Z424 1),Z4085,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u119 Z1168 119),(R u34 Z2122 34),Z3351⟩,⟨Z597,Z1394,Z2309,Z3763⟩,⟨Z751,(R u98 Z1735 98),(R (R Z2620 u55 55) u59 59),Z3926⟩⟩,⟨⟨⟨Z244,(R Z4027 u23 23),Z244,Z244⟩,Z949,(R Z2006 u111 111),Z2994⟩,⟨⟨Z491,Z4114,Z491,Z491⟩,Z1222,Z2179,Z3500⟩,⟨Z621,Z1426,(R u126 Z2358 126),Z3823⟩,⟨Z784,Z1789,Z2681,Z3946⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3970,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z810,Z1850,(R u126 Z2787 126)⟩,⟨⟨Z332,Z4050,Z332,Z332⟩,(R u82 Z1007 82),Z2054,(R (R Z3122 u123 123) u128 128)⟩,⟨⟨Z539,Z4136,Z539,Z539⟩,Z1282,Z2240,Z3632⟩,⟨Z663,Z1490,(R (R Z2460 u47 47) u64 64),Z3869⟩⟩,⟨⟨⟨Z139,Z3987,Z139,Z139⟩,Z826,Z1898,(R u119 Z2855 119)⟩,⟨⟨Z401,Z4069,Z401,Z401⟩,(R u18 Z1089 18),Z2091,Z3318⟩,⟨⟨Z559,Z4159,Z559,Z559⟩,(R (R Z1363 u31 31) u59 59),Z2269,Z3706⟩,⟨Z715,Z1649,(R u34 (R u18 Z2557 18) 34),Z3912⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4011,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z906 82),(R u98 Z1948 98),Z2946⟩,⟨⟨(R u65 Z440 65),Z4095,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1197,(R u34 Z2134 34),Z3439⟩,⟨Z607,Z1401,(R (R Z2325 u111 111) u125 125),Z3773⟩,⟨(R Z772 u111 111),(R u98 Z1742 98),(R u119 Z2627 119),Z3931⟩⟩,⟨⟨⟨Z287,(R Z4031 u23 23),Z287,Z287⟩,Z961,Z2019,(R u126 Z3003 126)⟩,⟨⟨(R Z510 u66 66),Z4118,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1226,(R (R Z2196 u47 47) u59 59),Z3559⟩,⟨Z634,Z1430,(R u126 Z2363 126),Z3830⟩,⟨Z788,(R Z1795 u97 97),Z2696,Z3951⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3974,(R u1 Z100 1),(R u1 Z100 1)⟩,Z814,Z1866,(R u126 Z2799 126)⟩,⟨⟨Z340,Z4055,Z340,Z340⟩,(R u82 Z1012 82),Z2058,(R u63 (R u61 Z3138 61) 63)⟩,⟨⟨Z544,Z4143,Z544,Z544⟩,(R u18 Z1293 18),Z2253,Z3639⟩,⟨Z667,(R (R Z1499 u95 95) u125 125),(R (R Z2482 u111 111) u128 128),Z3897⟩⟩,⟨⟨⟨(R Z164 u2 2),Z3995,(R Z164 u2 2),(R Z164 u2 2)⟩,(R u18 (R u1 Z838 1) 18),Z1905,(R (R Z2881 u55 55) u64 64)⟩,⟨⟨Z405,Z4073,Z405,Z405⟩,(R u82 Z1115 82),Z2102,Z3324⟩,⟨⟨Z564,Z4165,Z564,Z564⟩,Z1369,Z2275,Z3722⟩,⟨(R Z721 u94 94),(R (R (R Z1656 u94 94) u95 95) u128 128),(R u98 (R u82 Z2583 82) 98),Z3916⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4018 u23 23),(R u65 Z226 65),(R u65 Z226 65)⟩,(R u82 Z912 82),Z1959,(R (R Z2960 u123 123) u125 125)⟩,⟨⟨(R u65 Z449 65),Z4104,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1210,(R u98 Z2151 98),Z3464⟩,⟨Z613,Z1407,Z2330,Z3789⟩,⟨(R (R Z776 u95 95) u111 111),Z1763,(R Z2644 u123 123),Z3936⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4036,(R Z296 u66 66),(R Z296 u66 66)⟩,Z966,Z2028,Z3071⟩,⟨⟨Z517,Z4122,Z517,Z517⟩,Z1231,(R (R Z2219 u111 111) u123 123),Z3575⟩,⟨Z647,Z1437,Z2368,Z3843⟩,⟨Z792,(R u34 Z1803 34),(R u61 Z2717 61),Z3956⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3962,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z797,(R u98 Z1829 98),(R u119 Z2739 119)⟩,⟨⟨Z309,Z4042,Z309,Z309⟩,(R u18 Z982 18),Z2042,(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z524,Z4128,Z524,Z524⟩,Z1265,Z2226,Z3613⟩,⟨Z653,Z1442,(R u126 Z2375 126),Z3860⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3979,(R u65 Z118 65),(R u65 Z118 65)⟩,Z819,Z1881,(R u127 (R u119 Z2841 119) 127)⟩,⟨⟨Z353,Z4060,Z353,Z353⟩,Z1063,Z2065,(R (R u126 (R Z3224 u125 125) 126) u128 128)⟩,⟨⟨Z550,Z4148,Z550,Z550⟩,(R u82 Z1316 82),Z2258,Z3680⟩,⟨Z677,(R Z1525 u62 62),Z2488,Z3903⟩⟩,⟨⟨⟨Z176,Z4000,Z176,Z176⟩,(R u82 (R u65 Z866 65) 82),(R u98 Z1932 98),Z2897⟩,⟨⟨(R u1 Z420 1),Z4079,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u119 Z1162 119),(R Z2114 u97 97),Z3335⟩,⟨Z593,(R (R Z1390 u95 95) u123 123),(R u61 Z2295 61),Z3760⟩,⟨(R (R Z747 u31 31) u47 47),(R u34 (R u1 Z1669 1) 34),(R (R Z2615 u55 55) u59 59),Z3923⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4024 u23 23),(R u65 Z237 65),(R u65 Z237 65)⟩,(R Z938 u23 23),(R (R Z1984 u47 47) u55 55),Z2981⟩,⟨⟨Z471,Z4110,Z471,Z471⟩,Z1216,(R u98 Z2161 98),Z3493⟩,⟨Z618,Z1423,Z2344,Z3813⟩,⟨Z781,Z1780,Z2665,(R Z3943 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3966,(R u65 Z28 65),(R u65 Z28 65)⟩,Z807,(R u98 Z1839 98),(R Z2778 u62 62)⟩,⟨⟨Z329,Z4046,Z329,Z329⟩,(R u82 Z998 82),Z2051,(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z530,Z4133,Z530,Z530⟩,Z1274,Z2231,Z3618⟩,⟨Z658,(R u61 Z1454 61),(R (R Z2456 u47 47) u64 64),Z3864⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3984,(R u65 Z128 65),(R u65 Z128 65)⟩,Z823,Z1888,(R u127 (R u119 Z2849 119) 127)⟩,⟨⟨Z382,Z4065,Z382,Z382⟩,Z1074,Z2077,(R u126 (R (R Z3228 u94 94) u125 125) 126)⟩,⟨⟨Z556,Z4155,Z556,Z556⟩,(R u82 Z1329 82),Z2266,Z3688⟩,⟨Z702,(R (R Z1629 u31 31) u64 64),(R Z2538 u97 97),Z3908⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4008,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u82 Z901 82),(R u98 Z1942 98),(R u61 Z2917 61)⟩,⟨⟨(R u1 Z426 1),Z4088,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u119 Z1171 119),(R u34 Z2125 34),Z3395⟩,⟨Z598,Z1398,Z2311,Z3764⟩,⟨Z752,(R u98 Z1736 98),(R u119 Z2621 119),Z3928⟩⟩,⟨⟨⟨Z275,(R Z4028 u23 23),Z275,Z275⟩,Z951,Z2011,Z2995⟩,⟨⟨Z497,Z4115,Z497,Z497⟩,Z1223,(R (R Z2191 u47 47) u59 59),Z3505⟩,⟨Z622,Z1427,Z2359,Z3826⟩,⟨Z785,Z1790,Z2682,Z3947⟩⟩⟩,⟨⟨⟨⟨Z88,Z3971,Z88,Z88⟩,Z811,Z1852,(R u126 Z2788 126)⟩,⟨⟨Z333,Z4051,Z333,Z333⟩,(R u82 Z1009 82),Z2055,(R u63 (R u61 Z3135 61) 63)⟩,⟨⟨Z541,Z4137,Z541,Z541⟩,Z1285,Z2242,Z3633⟩,⟨Z664,(R (R (R Z1495 u94 94) u95 95) u125 125),(R Z2461 u64 64),Z3881⟩⟩,⟨⟨⟨Z141,Z3988,Z141,Z141⟩,Z827,(R Z1900 u97 97),Z2859⟩,⟨⟨Z402,Z4070,Z402,Z402⟩,(R u82 Z1103 82),Z2093,Z3319⟩,⟨⟨Z561,Z4160,Z561,Z561⟩,(R (R Z1364 u31 31) u59 59),Z2270,Z3716⟩,⟨(R Z718 u94 94),(R (R Z1653 u94 94) u95 95),(R u34 (R u18 Z2560 18) 34),Z3913⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4012,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z907 82),(R u98 Z1949 98),Z2947⟩,⟨⟨(R u65 Z443 65),Z4097,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1199,(R u34 Z2137 34),Z3445⟩,⟨Z608,Z1403,(R (R Z2326 u111 111) u125 125),Z3774⟩,⟨(R (R Z773 u95 95) u111 111),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u119 Z2632 119),Z3933⟩⟩,⟨⟨⟨Z288,(R Z4032 u23 23),Z288,Z288⟩,Z962,Z2020,(R u126 Z3004 126)⟩,⟨⟨Z512,Z4119,Z512,Z512⟩,Z1227,Z2200,Z3560⟩,⟨Z643,Z1432,Z2364,Z3831⟩,⟨Z789,Z1799,Z2700,Z3952⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3975,(R u1 Z101 1),(R u1 Z101 1)⟩,Z815,Z1867,Z2802⟩,⟨⟨Z341,Z4056,Z341,Z341⟩,Z1021,Z2060,(R u63 (R u61 Z3139 61) 63)⟩,⟨⟨Z545,Z4144,Z545,Z545⟩,(R u18 Z1297 18),Z2254,Z3641⟩,⟨Z668,Z1501,(R (R Z2484 u111 111) u128 128),Z3899⟩⟩,⟨⟨⟨Z172,Z3996,Z172,Z172⟩,(R u18 (R u1 Z840 1) 18),(R u34 Z1910 34),(R (R Z2883 u55 55) u64 64)⟩,⟨⟨Z406,Z4074,Z406,Z406⟩,(R u82 Z1121 82),Z2103,Z3325⟩,⟨Z565,Z1370,Z2276,Z3724⟩,⟨(R Z723 u94 94),(R (R Z1657 u95 95) u128 128),(R u98 (R u82 Z2586 82) 98),Z3918⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4019 u23 23),(R u65 Z227 65),(R u65 Z227 65)⟩,(R u82 Z914 82),Z1965,(R (R Z2961 u123 123) u125 125)⟩,⟨⟨(R u65 Z450 65),Z4105,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1211,(R u98 Z2154 98),Z3465⟩,⟨Z614,Z1411,Z2331,Z3791⟩,⟨Z777,Z1764,Z2647,Z3937⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4038,(R Z298 u66 66),(R Z298 u66 66)⟩,Z967,Z2029,Z3091⟩,⟨⟨Z518,Z4124,Z518,Z518⟩,Z1235,(R (R Z2221 u111 111) u123 123),Z3577⟩,⟨Z648,Z1438,(R u126 Z2369 126),Z3848⟩,⟨Z793,(R u34 Z1811 34),(R u119 Z2727 119),Z3957⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z3963 u23 23),(R u65 Z24 65),(R u65 Z24 65)⟩,Z804,(R u98 Z1836 98),(R u119 Z2742 119)⟩,⟨⟨Z315,Z4043,Z315,Z315⟩,(R u18 Z983 18),Z2044,Z3111⟩,⟨⟨Z525,Z4129,Z525,Z525⟩,Z1267,Z2228,Z3614⟩,⟨Z654,Z1444,Z2377,Z3861⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z3981 u23 23),(R u65 Z125 65),(R u65 Z125 65)⟩,Z820,Z1882,(R u127 (R u119 Z2843 119) 127)⟩,⟨⟨Z363,Z4061,Z363,Z363⟩,Z1064,Z2067,(R (R u126 (R (R Z3225 u94 94) u125 125) 126) u128 128)⟩,⟨⟨Z551,Z4150,Z551,Z551⟩,(R u82 Z1322 82),Z2261,Z3683⟩,⟨Z679,Z1606,Z2513,Z3904⟩⟩,⟨⟨⟨Z184,Z4005,Z184,Z184⟩,(R u18 Z887 18),(R u98 Z1936 98),Z2901⟩,⟨⟨(R u1 Z421 1),Z4081,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u119 Z1165 119),(R Z2115 u97 97),Z3337⟩,⟨Z594,(R (R Z1392 u95 95) u123 123),(R Z2298 u47 47),Z3761⟩,⟨(R (R Z748 u31 31) u47 47),(R u34 Z1723 34),(R (R Z2616 u55 55) u59 59),Z3924⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4025 u23 23),(R u65 Z238 65),(R u65 Z238 65)⟩,(R Z940 u23 23),(R u119 Z1987 119),(R Z2990 u62 62)⟩,⟨⟨Z472,Z4111,Z472,Z472⟩,Z1217,(R u98 Z2163 98),Z3495⟩,⟨Z619,Z1424,Z2356,Z3816⟩,⟨Z782,Z1781,Z2670,Z3944⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3967,(R u65 Z29 65),(R u65 Z29 65)⟩,Z808,(R u98 Z1840 98),(R u126 Z2781 126)⟩,⟨⟨Z330,Z4047,Z330,Z330⟩,(R u82 Z999 82),Z2052,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z531,Z4134,Z531,Z531⟩,Z1277,Z2233,Z3619⟩,⟨Z659,(R u61 Z1457 61),(R (R Z2458 u47 47) u64 64),Z3866⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3985,(R u65 Z129 65),(R u65 Z129 65)⟩,Z824,Z1892,(R u127 (R u119 Z2850 119) 127)⟩,⟨⟨Z391,Z4067,Z391,Z391⟩,Z1076,Z2080,(R (R u126 (R Z3229 u94 94) 126) u128 128)⟩,⟨⟨Z557,Z4156,Z557,Z557⟩,(R u82 Z1334 82),Z2267,Z3697⟩,⟨Z704,(R (R Z1630 u31 31) u64 64),(R Z2539 u97 97),Z3909⟩⟩,⟨⟨⟨Z194,Z4009,Z194,Z194⟩,(R u82 Z902 82),(R u98 Z1943 98),(R u61 Z2918 61)⟩,⟨⟨(R u65 Z434 65),Z4091,(R u65 Z434 65),(R u65 Z434 65)⟩,(R Z1176 u95 95),(R u34 Z2128 34),Z3399⟩,⟨Z599,Z1399,Z2320,Z3765⟩,⟨Z755,(R u98 Z1737 98),Z2623,Z3929⟩⟩,⟨⟨⟨Z281,(R Z4029 u23 23),Z281,Z281⟩,Z952,Z2013,(R u126 Z2997 126)⟩,⟨⟨Z498,Z4116,Z498,Z498⟩,Z1224,(R (R Z2193 u47 47) u59 59),Z3506⟩,⟨Z630,Z1428,(R u126 Z2361 126),Z3828⟩,⟨Z786,Z1792,Z2690,Z3949⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3972,(R u1 Z89 1),(R u1 Z89 1)⟩,Z812,Z1854,(R u126 Z2793 126)⟩,⟨⟨Z334,Z4053,Z334,Z334⟩,(R u82 Z1010 82),Z2056,(R u63 (R u61 Z3136 61) 63)⟩,⟨⟨Z542,Z4138,Z542,Z542⟩,Z1286,Z2250,Z3635⟩,⟨Z665,(R (R (R Z1496 u94 94) u95 95) u125 125),Z2474,Z3895⟩⟩,⟨⟨⟨Z146,Z3991,Z146,Z146⟩,Z829,(R Z1901 u97 97),Z2878⟩,⟨⟨Z403,Z4071,Z403,Z403⟩,(R u82 Z1109 82),Z2096,Z3321⟩,⟨⟨Z562,Z4162,Z562,Z562⟩,(R (R Z1366 u31 31) u59 59),Z2271,Z3719⟩,⟨Z719,(R (R (R Z1654 u94 94) u95 95) u128 128),(R u34 (R u18 Z2561 18) 34),Z3914⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4014,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u82 Z909 82),(R u98 Z1950 98),Z2948⟩,⟨⟨(R u65 Z446 65),Z4099,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1200,(R u98 Z2145 98),Z3460⟩,⟨Z610,Z1404,(R (R Z2328 u111 111) u125 125),Z3784⟩,⟨(R (R Z774 u95 95) u111 111),Z1746,(R u119 Z2633 119),Z3934⟩⟩,⟨⟨⟨Z293,Z4034,Z293,Z293⟩,Z963,Z2021,(R u126 Z3010 126)⟩,⟨⟨Z513,Z4120,Z513,Z513⟩,Z1228,(R (R Z2217 u111 111) u123 123),Z3561⟩,⟨Z645,Z1433,(R u126 Z2365 126),Z3832⟩,⟨Z790,(R u34 Z1800 34),(R u61 Z2705 61),Z3954⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z3976,(R u1 Z104 1),(R u1 Z104 1)⟩,Z816,Z1868,(R u127 (R u119 Z2834 119) 127)⟩,⟨⟨Z343,Z4057,Z343,Z343⟩,Z1051,Z2061,(R u63 (R u61 Z3140 61) 63)⟩,⟨⟨Z546,Z4145,Z546,Z546⟩,(R u18 Z1303 18),Z2255,Z3649⟩,⟨Z669,Z1503,(R (R Z2485 u111 111) u128 128),(R Z3900 u23 23)⟩⟩,⟨⟨⟨Z173,Z3997,Z173,Z173⟩,(R u82 (R u65 Z859 65) 82),(R u34 Z1911 34),(R (R Z2884 u55 55) u64 64)⟩,⟨⟨(R u1 Z411 1),Z4075,(R u1 Z411 1),(R u1 Z411 1)⟩,(R Z1126 u94 94),Z2106,Z3327⟩,⟨Z586,Z1381,(R u61 Z2282 61),Z3741⟩,⟨Z724,(R u34 (R u1 Z1663 1) 34),(R u98 (R u82 Z2587 82) 98),Z3919⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z4020 u23 23),(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 (R Z916 u66 66) 82),(R (R Z1979 u47 47) u55 55),(R Z2962 u123 123)⟩,⟨⟨(R u65 Z452 65),Z4107,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1213,(R u98 Z2157 98),Z3467⟩,⟨Z615,Z1412,Z2333,Z3792⟩,⟨Z778,Z1769,Z2652,Z3938⟩⟩,⟨⟨⟨Z300,Z4039,Z300,Z300⟩,Z970,Z2031,(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z519,Z4125,Z519,Z519⟩,Z1251,(R (R Z2222 u111 111) u123 123),Z3578⟩,⟨Z650,Z1439,Z2370,Z3849⟩,⟨Z794,(R u98 Z1826 98),(R u119 Z2729 119),Z3958⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3964,(R u65 Z25 65),(R u65 Z25 65)⟩,Z805,(R u98 Z1837 98),(R Z2751 u125 125)⟩,⟨⟨Z318,Z4044,Z318,Z318⟩,(R u18 Z985 18),Z2045,Z3112⟩,⟨⟨Z528,Z4130,Z528,Z528⟩,Z1268,Z2229,Z3616⟩,⟨Z656,Z1446,Z2435,Z3862⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3982 u23 23),(R u65 Z126 65),(R u65 Z126 65)⟩,Z821,Z1886,(R u127 (R u119 Z2846 119) 127)⟩,⟨⟨Z377,Z4062,Z377,Z377⟩,Z1069,Z2068,(R (R u126 (R (R Z3226 u94 94) u125 125) 126) u128 128)⟩,⟨⟨Z554,Z4153,Z554,Z554⟩,(R u82 Z1323 82),Z2262,Z3684⟩,⟨Z690,Z1617,Z2525,Z3906⟩⟩,⟨⟨⟨Z185,Z4006,Z185,Z185⟩,(R u18 Z894 18),(R u98 Z1937 98),(R Z2911 u128 128)⟩,⟨⟨(R u1 Z423 1),Z4083,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1167,(R u34 Z2119 34),Z3339⟩,⟨Z595,(R (R Z1393 u95 95) u123 123),Z2307,Z3762⟩,⟨(R (R Z749 u31 31) u47 47),(R u34 (R Z1729 u2 2) 34),(R (R Z2619 u55 55) u59 59),Z3925⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4026 u23 23),(R u65 Z239 65),(R u65 Z239 65)⟩,Z948,(R u119 Z1990 119),(R u126 Z2992 126)⟩,⟨⟨Z486,Z4112,Z486,Z486⟩,Z1218,Z2170,Z3496⟩,⟨Z620,Z1425,Z2357,Z3817⟩,⟨Z783,Z1782,Z2678,Z3945⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3969,(R u65 Z31 65),(R u65 Z31 65)⟩,Z809,(R u98 Z1841 98),Z2782⟩,⟨⟨Z331,Z4048,Z331,Z331⟩,(R u82 Z1000 82),Z2053,(R (R Z3120 u123 123) u128 128)⟩,⟨⟨Z532,Z4135,Z532,Z532⟩,Z1280,Z2235,Z3620⟩,⟨Z660,(R u61 Z1466 61),(R (R Z2459 u47 47) u64 64),Z3868⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3986,(R u65 Z130 65),(R u65 Z130 65)⟩,Z825,Z1893,(R u127 (R u119 Z2852 119) 127)⟩,⟨⟨Z400,Z4068,Z400,Z400⟩,(R u18 Z1087 18),Z2089,Z3317⟩,⟨⟨Z558,Z4158,Z558,Z558⟩,Z1341,Z2268,Z3703⟩,⟨Z706,(R (R Z1631 u31 31) u64 64),(R u34 (R u18 Z2551 18) 34),Z3911⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4010,(R u1 Z199 1),(R u1 Z199 1)⟩,(R u82 Z903 82),(R u98 Z1944 98),(R u61 Z2919 61)⟩,⟨⟨(R u65 Z437 65),Z4093,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1182,(R u34 Z2131 34),Z3434⟩,⟨Z605,Z1400,(R (R Z2323 u111 111) u125 125),Z3771⟩,⟨(R Z771 u95 95),(R u98 Z1739 98),Z2624,Z3930⟩⟩,⟨⟨⟨Z282,(R Z4030 u23 23),Z282,Z282⟩,Z960,Z2016,(R u126 Z2998 126)⟩,⟨⟨(R Z509 u66 66),Z4117,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1225,(R (R Z2195 u47 47) u59 59),Z3553⟩,⟨Z632,Z1429,Z2362,Z3829⟩,⟨Z787,(R Z1793 u97 97),Z2693,Z3950⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3973,(R u1 Z99 1),(R u1 Z99 1)⟩,Z813,Z1855,(R u126 Z2794 126)⟩,⟨⟨Z335,Z4054,Z335,Z335⟩,(R u82 Z1011 82),Z2057,(R u63 (R u61 Z3137 61) 63)⟩,⟨⟨Z543,Z4139,Z543,Z543⟩,Z1288,Z2252,Z3637⟩,⟨Z666,(R (R (R Z1497 u94 94) u95 95) u125 125),Z2476,Z3896⟩⟩,⟨⟨⟨Z159,Z3994,Z159,Z159⟩,(R u18 (R u1 Z833 1) 18),(R Z1903 u97 97),(R (R Z2880 u55 55) u64 64)⟩,⟨⟨Z404,Z4072,Z404,Z404⟩,(R u82 Z1114 82),Z2097,Z3323⟩,⟨⟨Z563,Z4163,Z563,Z563⟩,(R (R Z1367 u31 31) u59 59),Z2273,Z3721⟩,⟨(R Z720 u94 94),(R (R (R Z1655 u94 94) u95 95) u128 128),(R u98 (R u82 Z2577 82) 98),Z3915⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4017 u23 23),(R u65 Z225 65),(R u65 Z225 65)⟩,(R u82 Z910 82),Z1958,(R (R Z2959 u123 123) u125 125)⟩,⟨⟨(R u65 Z447 65),Z4103,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1202,(R u98 Z2148 98),Z3463⟩,⟨Z612,Z1406,Z2329,Z3787⟩,⟨(R (R Z775 u95 95) u111 111),Z1751,Z2636,Z3935⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4035,(R Z295 u66 66),(R Z295 u66 66)⟩,Z964,Z2026,Z3015⟩,⟨⟨Z516,Z4121,Z516,Z516⟩,Z1230,(R Z2218 u111 111),Z3572⟩,⟨Z646,Z1436,(R u126 Z2367 126),Z3842⟩,⟨Z791,(R u34 Z1802 34),(R u61 Z2708 61),Z3955⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z3977,(R u65 Z116 65),(R u65 Z116 65)⟩,Z817,Z1877,(R u127 (R u119 Z2837 119) 127)⟩,⟨⟨Z344,Z4058,Z344,Z344⟩,Z1057,Z2062,(R (R u61 Z3149 61) u62 62)⟩,⟨⟨Z547,Z4146,Z547,Z547⟩,(R u18 Z1305 18),Z2256,Z3668⟩,⟨Z670,Z1512,(R (R Z2486 u111 111) u128 128),Z3901⟩⟩,⟨⟨⟨Z174,Z3998,Z174,Z174⟩,(R u82 (R u65 Z862 65) 82),(R u34 Z1916 34),(R u119 Z2888 119)⟩,⟨⟨(R u1 Z414 1),Z4076,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1156,Z2109,Z3328⟩,⟨Z588,(R Z1388 u95 95),(R u61 Z2284 61),Z3756⟩,⟨Z735,(R u34 (R u1 Z1666 1) 34),Z2594,Z3921⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4022 u23 23),(R u65 Z232 65),(R u65 Z232 65)⟩,Z917,(R (R Z1982 u47 47) u55 55),(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z455,Z4108,Z455,Z455⟩,Z1214,(R u98 Z2158 98),Z3488⟩,⟨Z616,Z1413,Z2338,Z3800⟩,⟨Z779,Z1777,Z2653,Z3940⟩⟩,⟨⟨⟨Z304,Z4040,Z304,Z304⟩,(R u18 Z971 18),Z2039,(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z521,Z4126,Z521,Z521⟩,Z1260,Z2223,Z3579⟩,⟨Z651,Z1440,(R u126 Z2371 126),Z3854⟩,⟨Z795,(R u98 Z1827 98),(R u119 Z2730 119),Z3959⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
