import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s2536394 : Store4 := (node (node (node (node (node (node (lf 141838208024582) (lf 117657408552976) (lf 141838208024582) (lf 141838208024582)) (lf 53328528777233) (lf 1035945575865450695) (lf 136904835915945)) (node (node (lf 43432789794827) (lf 136351925076026) (lf 43432789794827) (lf 43432789794827)) (lf 129204361732267) (lf 999913480378728590) (lf 135805995344051)) (node (lf 86321931657363) (lf 106114751733905) (lf 135804250415303) (lf 139104127525053)) (node (lf 102815008792731) (lf 1548349) (lf 1135030266232471756) (lf 3211591))) (node (node (node (lf 13355835527) (lf 128653061865496) (lf 13355835527) (lf 13355835527)) (lf 88521223381137) (lf 15638143177) (lf 130307900334251)) (node (node (lf 96217938911367) (lf 138552290541646) (lf 96217938911367) (lf 96217938911367)) (lf 7315267629) (lf 14027448465) (lf 136905641320629)) (node (lf 10256777027746147745798) (lf 1482805) (lf 53332287348761) (lf 3449251)) (node (lf 121506572230805) (lf 103916399599773) (lf 1585320401054597152) (lf 3375457))) (node (node (node (lf 900812294652502150) (lf 1294366) (lf 900812294652502150) (lf 900812294652502150)) (lf 1417385) (lf 5436448843) (lf 139104127639725)) (node (node (lf 114909770817679) (lf 136355146301546) (lf 114909770817679) (lf 114909770817679)) (lf 3288719375) (lf 118211795902611) (lf 16577880295)) (node (lf 84628054252196339615170568) (lf 16443154581) (lf 123709622395033) (lf 3195173)) (node (lf 1288047087694594062) (lf 1441187618913452064) (lf 63229100089443) (lf 3309933))) (node (node (node (lf 13624500363) (lf 1523770) (lf 13624500363) (lf 13624500363)) (lf 7046897705) (lf 5436465223) (lf 15638077617)) (node (lf 3422740499) (lf 35737416622097) (lf 16443449557) (lf 136905641238713)) (node (lf 7969822186296669536392) (lf 864792845361676440) (lf 1810525) (lf 3359035)) (node (lf 999886538786652302) (lf 14228750536) (lf 135805190037671) (lf 3187075)))) (node (node (node (node (lf 9799024774) (lf 136349106503696) (lf 9799024774) (lf 9799024774)) (lf 53330676293657) (lf 1646665) (lf 136904835670185)) (node (node (lf 87420906365067) (lf 123158187999296) (lf 87420906365067) (lf 87420906365067)) (lf 129205167055019) (lf 53331750412361) (lf 1108019665060905138)) (node (lf 99516339658901) (lf 7084346957107568115856) (lf 135804116164759) (lf 139104060407996)) (node (lf 102815008776331) (lf 68723839311931) (lf 1135028616360984732) (lf 3457357))) (node (node (node (lf 7305658333200028598407) (lf 86871887822876) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 123705863938193) (lf 1663051) (lf 129758144512170)) (node (node (lf 6420178585566483398790) (lf 136353804124246) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 12684992683) (lf 15101206729) (lf 139104933028053)) (node (lf 118208171548823) (lf 3825639445) (lf 136903762043093) (lf 3227925)) (node (lf 121508719763613) (lf 139101174472885) (lf 123710025179345) (lf 3490145))) (node (node (node (lf 5033287691) (lf 117658348077086) (lf 5033287691) (lf 5033287691)) (lf 1324114368224616454) (lf 7315628109) (lf 15906480301)) (node (lf 114909770817673) (lf 97318524510351) (lf 117661972979858) (lf 2039929)) (node (lf 101715631349911) (lf 66524816023605) (lf 8265118743802991411352) (lf 3326245)) (node (lf 122606352326811) (lf 106115557105825) (lf 16242229475) (lf 3391859))) (node (node (node (lf 95118293082253) (lf 1835104) (lf 95118293082253) (lf 95118293082253)) (lf 15637749927) (lf 114912858300615) (lf 15570960560)) (node (lf 10134659219) (lf 106114751783085) (lf 16443416725) (lf 1121531563521933496)) (node (lf 17044376608779) (lf 1414163272303001642) (lf 6510321693) (lf 3522875)) (node (lf 35736342749213) (lf 56630687948871) (lf 1108013067185963174) (lf 3416479)))) (node (node (node (node (lf 2617434119) (lf 95667712540696) (lf 2617434119) (lf 2617434119)) (lf 106113677910173) (lf 7047159881) (lf 7315742795)) (node (node (lf 96216999387271) (lf 136352327729216) (lf 96216999387271) (lf 96216999387271)) (lf 1053944579064430763) (lf 123709085573325) (lf 2007157)) (node (lf 954862087250813074) (lf 1378164161628233746) (lf 9076798002144061571222) (lf 3162371)) (node (lf 837755303000948874) (lf 68723839311917) (lf 14967038159) (lf 3490135))) (node (node (node (lf 92919001325703) (lf 113260167282716) (lf 92919001325703) (lf 92919001325703)) (lf 123708011454617) (lf 7181262859) (lf 129207784521898)) (node (node (lf 44533509398543) (lf 133055940280416) (lf 44533509398543) (lf 44533509398543)) (lf 11879686285) (lf 8265082710607389065360) (lf 1135043461982863572)) (node (lf 963857191877664914) (lf 12685058227) (lf 123709622509721) (lf 3391773)) (node (lf 6936696433977169445004) (lf 139100905971869) (lf 123709890896033) (lf 3195235))) (node (node (node (lf 10403029131) (lf 133051511095326) (lf 10403029131) (lf 10403029131)) (lf 127005338427527) (lf 15906480331) (lf 876623)) (node (lf 7674638247921714299016) (lf 96768768688294) (lf 5973385299) (lf 1693419988130136120)) (node (lf 119307817394325) (lf 66524279021593) (lf 9150593986187708924056) (lf 3309867)) (node (lf 122606218076311) (lf 106115489988768) (lf 6913024071) (lf 3309941))) (node (node (node (lf 918828892453707914) (lf 2031736) (lf 918828892453707914) (lf 918828892453707914)) (lf 12416524425) (lf 114912858267791) (lf 1666395641519816754)) (node (lf 12013723795) (lf 97318524493969) (lf 1540279456911474758) (lf 2072701)) (node (lf 3959660571) (lf 103916399648939) (lf 68725987057693) (lf 3440961)) (node (lf 53328528793625) (lf 118211393167559) (lf 1908841) (lf 3383707)))) (node (node (node (node (lf 11208302727) (lf 113259898847256) (lf 11208302727) (lf 11208302727)) (lf 123705863954585) (lf 13490512009) (lf 7181459531)) (node (node (lf 113811198713999) (lf 126457662455886) (lf 113811198713999) (lf 113811198713999)) (lf 3020251149) (lf 14027448521) (lf 68727597867061)) (node (lf 47830433718291) (lf 133603213598867) (lf 1777753) (lf 3285391)) (node (lf 88521223397525) (lf 106115557187741) (lf 1843297) (lf 3440987))) (node (node (node (lf 110512261243017) (lf 128653330300956) (lf 110512261243017) (lf 110512261243017)) (lf 8265006124671624773784) (lf 128656686547147) (lf 16980484331)) (node (node (lf 88520417992841) (lf 133056342933606) (lf 88520417992841) (lf 88520417992841)) (lf 15906218125) (lf 7718232147) (lf 1135043461982617780)) (node (lf 1253401) (lf 12416622741) (lf 136904298930389) (lf 3440927)) (node (lf 8117414155484147122316) (lf 9298010295745849426076) (lf 1013431976714698912) (lf 3309929))) (node (node (node (lf 11476787339) (lf 105564793733166) (lf 11476787339) (lf 11476787339)) (lf 1384489) (lf 15906611405) (lf 647215)) (node (lf 1204243) (lf 96218677297294) (lf 14832804051) (lf 136905775554745)) (node (lf 119309428072601) (lf 106115288604825) (lf 190221686292554) (lf 3211569)) (node (lf 8191075032088930599054) (lf 178126521466952) (lf 135805324288199) (lf 3424633))) (node (node (node (lf 25840603766799) (lf 123157785346106) (lf 25840603766799) (lf 25840603766799)) (lf 1400875) (lf 122609439694991) (lf 135806129692851)) (node (lf 14161436819) (lf 11879702673) (lf 122610110882003) (lf 1711436585126035516)) (node (lf 3959676955) (lf 103366643826858) (lf 123709890863261) (lf 3178821)) (node (lf 18143888220177) (lf 127008023109831) (lf 16712016103) (lf 1179664))))) (node (node (node (node (node (lf 1138823) (lf 123154966773776) (lf 1138823) (lf 1138823)) (lf 53330676293661) (lf 963883583378350214) (lf 16712016073)) (node (node (lf 25840603750407) (lf 138550948364346) (lf 25840603750407) (lf 25840603750407)) (lf 102815948431499) (lf 999913480378695822) (lf 133605898215603)) (node (lf 99516071190675) (lf 12953460905) (lf 122609976631495) (lf 139104597410012)) (node (lf 102814874558611) (lf 35738222026805) (lf 1008927826794610844) (lf 3342663))) (node (node (node (lf 11208417415) (lf 133051108442136) (lf 11208417415) (lf 11208417415)) (lf 106113677893785) (lf 14564270217) (lf 130307900137643)) (node (node (lf 113810124955783) (lf 123159664394326) (lf 113810124955783) (lf 113810124955783)) (lf 7315365933) (lf 15101206733) (lf 139104664576213)) (node (lf 87421443301523) (lf 3825639475) (lf 66526426882073) (lf 3514795)) (node (lf 103914386186381) (lf 139100906021037) (lf 123710025212121) (lf 3408225))) (node (node (node (lf 1006739467) (lf 102265185058846) (lf 1006739467) (lf 1006739467)) (lf 1482921) (lf 7315497035) (lf 130307900154029)) (node (node (lf 114910844559503) (lf 138554169589866) (lf 114910844559503) (lf 114910844559503)) (lf 3154468879) (lf 133604958691475) (lf 16577880279)) (node (lf 84628054252200188107210760) (lf 9002857885867424759956) (lf 136904298930329) (lf 3227941)) (node (lf 1288047087694561294) (lf 1441187618913386528) (lf 194620672491619) (lf 3285391))) (node (node (node (lf 7453250302387237781643) (lf 1572928) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 11879653543) (lf 5436465167) (lf 15839592656)) (node (lf 5570224147) (lf 35737416605713) (lf 14564368533) (lf 136905641107641)) (node (lf 7969822190145161576584) (lf 1116998273120764072) (lf 6510321749) (lf 3391803)) (node (lf 1318945) (lf 1630279) (lf 127008828350631) (lf 3219847)))) (node (node (node (node (lf 1105927) (lf 138548129792016) (lf 1105927) (lf 1105927)) (lf 53330676293649) (lf 5436416071) (lf 1117020816129196200)) (node (node (lf 96216999387275) (lf 126456722931776) (lf 96216999387275) (lf 96216999387275)) (lf 129204361715851) (lf 53331750412305) (lf 9076897096180008894642)) (node (lf 117108525703317) (lf 1466419) (lf 135804116066455) (lf 1139544861982818492)) (node (lf 711654513434574986) (lf 68723570860077) (lf 15101321431) (lf 3359063))) (node (node (node (lf 22541666230281) (lf 1277980) (lf 22541666230281) (lf 22541666230281)) (lf 123708011454621) (lf 5302231115) (lf 1062978719843958954)) (node (node (lf 7600770206283894702214) (lf 138552827412566) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 11611234445) (lf 123709085524113) (lf 139104933028021)) (node (lf 118207768879239) (lf 7852204085) (lf 119311441764505) (lf 3277077)) (node (lf 103914386137229) (lf 106115557073053) (lf 123710025179297) (lf 3514795))) (node (node (node (lf 5033385995) (lf 123155906297886) (lf 5033385995) (lf 5033385995)) (lf 96218610196615) (lf 100344827939109294114947084) (lf 139104127393965)) (node (lf 114910844690577) (lf 97318524477583) (lf 133055135768722) (lf 66528305946681)) (node (lf 119307817394327) (lf 66524279119897) (lf 9150593986187843240088) (lf 3309863)) (node (lf 88521357582479) (lf 106115288670369) (lf 16242262243) (lf 3424627))) (node (node (node (lf 112710479126669) (lf 1884262) (lf 112710479126669) (lf 112710479126669)) (lf 12416589993) (lf 122609573945547) (lf 1990771)) (node (lf 10403094675) (lf 97318524526737) (lf 9003002018649834406036) (lf 1121531563521802424)) (node (lf 32437673631771) (lf 1414163272303001626) (lf 8389369941) (lf 3350935)) (node (lf 53328528793629) (lf 47834057990151) (lf 1044962122311188646) (lf 3441021)))) (node (node (node (node (lf 4764917767) (lf 1245208) (lf 4764917767) (lf 4764917767)) (lf 123705863954589) (lf 14027399367) (lf 7315742763)) (node (node (lf 113809185431687) (lf 138551351017536) (lf 113809185431687) (lf 113809185431687)) (lf 1053937981860438154) (lf 14027448525) (lf 68727597867123)) (node (lf 954862087519248530) (lf 102816485367955) (lf 9076770979996205891734) (lf 3187075)) (node (lf 837756402512576650) (lf 68723839311901) (lf 14967038111) (lf 3539287))) (node (node (node (lf 110511187370119) (lf 117658213859356) (lf 110511187370119) (lf 110511187370119)) (lf 123708011454609) (lf 12175328513094859710474) (lf 1941613)) (node (node (lf 79724190736521) (lf 136354475212896) (lf 79724190736521) (lf 79724190736521)) (lf 15906250925) (lf 1728595) (lf 1135043461982863540)) (node (lf 963853893275631750) (lf 12148170901) (lf 136903762043081) (lf 3522845)) (node (lf 8117288054694580748428) (lf 139100905906333) (lf 123709622460577) (lf 3309923))) (node (node (node (lf 11476770955) (lf 136350046027806) (lf 11476770955) (lf 11476770955)) (lf 95668787273862) (lf 14832771277) (lf 876591)) (node (lf 7674638256168252850316) (lf 792729753094504590) (lf 6241853525) (lf 1693419987324829752)) (node (lf 101715094446217) (lf 106115288703129) (lf 6241804363) (lf 3326251)) (node (lf 122606218076303) (lf 106115221553312) (lf 135805324288227) (lf 3252619))) (node (node (node (lf 1171471) (lf 2064508) (lf 1171471) (lf 1171471)) (lf 15637881001) (lf 122609573945487) (lf 1666395641519685682)) (node (lf 14161207443) (lf 11879702697) (lf 1540279456911474710) (lf 1711436585663037532)) (node (lf 2080595987) (lf 103916399648923) (lf 139103322218709) (lf 3506497)) (node (lf 35736342749201) (lf 127007486189767) (lf 66527500755017) (lf 83572547584016)))) (node (node (node (node (lf 13355786375) (lf 117657945423896) (lf 13355786375) (lf 13355786375)) (lf 106113677910161) (lf 14564335817) (lf 7181262891)) (node (node (lf 96217938911371) (lf 128656685744206) (lf 96217938911371) (lf 96217938911371)) (lf 7315234859) (lf 114912858284177) (lf 13724936101522781667380)) (node (lf 47830836387863) (lf 102266662445202) (lf 53332287348821) (lf 3293443)) (node (lf 103914654638235) (lf 139101174472891) (lf 1585320401323098192) (lf 3490139))) (node (node (node (lf 756688309946753158) (lf 133051376877596) (lf 756688309946753158) (lf 756688309946753158)) (lf 8265006124671624773776) (lf 113263389532298) (lf 15906726093)) (node (node (lf 97316511015049) (lf 136354877866086) (lf 97316511015049) (lf 97316511015049)) (lf 8707709976289488486540) (lf 5839151123) (lf 16712130803)) (node (lf 48932092846103) (lf 16443187381) (lf 123709622493337) (lf 3490079)) (node (lf 8117414157133615890572) (lf 9298023808193998979228) (lf 1013431976446263456) (lf 3457387))) (node (node (node (lf 13624270987) (lf 113261375242286) (lf 13624270987) (lf 13624270987)) (lf 3825606697) (lf 15906480269) (lf 15906709713)) (node (lf 1812111379) (lf 1450033) (lf 16443416787) (lf 136905775456473)) (node (lf 6789122479188201341064) (lf 136902151184553) (lf 190221686292506) (lf 3162419)) (node (lf 999887088878043286) (lf 1679561) (lf 135805324288167) (lf 3449251))) (node (node (node (lf 43432789811215) (lf 126456320278586) (lf 43432789811215) (lf 43432789811215)) (lf 10994736874783114616842) (lf 122609439662223) (lf 134706483716307)) (node (lf 7748434236364146507923) (lf 106114751766673) (lf 119311441748167) (lf 139104664527069)) (node (lf 3959644171) (lf 103366643826842) (lf 139103322218653) (lf 3195205)) (node (lf 35736342732825) (lf 118211393151111) (lf 15638257865) (lf 102264245534736))))) (node (node (node (node (node (lf 1204359) (lf 126453501706256) (lf 1204359) (lf 1204359)) (lf 35736342700049) (lf 1035941177416278150) (lf 16712016041)) (node (node (lf 43432789794823) (lf 113262583201856) (lf 43432789794823) (lf 43432789794823)) (lf 129205167038635) (lf 999912930287337614) (lf 1108019665061036242)) (node (lf 117108257235091) (lf 11879653521) (lf 122609976631447) (lf 139104597409980)) (node (lf 102814874558603) (lf 35738222026797) (lf 1135030266232471708) (lf 3162443))) (node (node (node (lf 13355901063) (lf 136349643374616) (lf 13355901063) (lf 13355901063)) (lf 123705863938201) (lf 15638012041) (lf 129207851638955)) (node (node (lf 113811198697607) (lf 126458199326806) (lf 113811198697607) (lf 113811198697607)) (lf 7315234829) (lf 123709085556881) (lf 139104664576181)) (node (lf 118207768879251) (lf 4094074931) (lf 66526963769369) (lf 3547567)) (node (lf 121506572230797) (lf 139100906021021) (lf 123710025212113) (lf 3440993))) (node (node (node (lf 2885787659) (lf 105563719991326) (lf 2885787659) (lf 2885787659)) (lf 1482925) (lf 7315529805) (lf 16980484301)) (node (node (lf 114910844559501) (lf 138555109113976) (lf 114910844559501) (lf 114910844559501)) (lf 11142049619144025096206) (lf 133605092909203) (lf 16577781975)) (node (lf 84122774184073) (lf 1515577) (lf 136903761928345) (lf 3260709)) (node (lf 1288046537603203086) (lf 1441187618644951072) (lf 133606435250403) (lf 3482023))) (node (node (node (lf 42333143965709) (lf 1687630) (lf 42333143965709) (lf 42333143965709)) (lf 12416524455) (lf 5302214727) (lf 15839592624)) (node (lf 3422773267) (lf 35737416572945) (lf 16443482325) (lf 136904835801273)) (node (lf 7969822190145161560200) (lf 1116994424494424216) (lf 6510321741) (lf 3473723)) (node (lf 18144022470681) (lf 47834058006599) (lf 135805189808295) (lf 3375485)))) (node (node (node (node (lf 1006706695) (lf 85772107743256) (lf 1006706695) (lf 1006706695)) (lf 88521357631641) (lf 5973352521) (lf 1925227)) (node (node (lf 113809185431691) (lf 128655746220096) (lf 113809185431691) (lf 113809185431691)) (lf 129205167022219) (lf 53331750395921) (lf 1099011914909499570)) (node (lf 117110136316053) (lf 63225878454323) (lf 9076798002144061571270) (lf 2023647)) (node (lf 837756402579759250) (lf 68723570860061) (lf 15101321423) (lf 3408215))) (node (node (node (lf 40134926082057) (lf 102265050841116) (lf 40134926082057) (lf 40134926082057)) (lf 106113677861009) (lf 7181295691) (lf 129758144315562)) (node (node (lf 7600842263877932630150) (lf 126458870415456) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 15906218155) (lf 14027399313) (lf 136905641074869)) (node (lf 118208171532435) (lf 4094074901) (lf 123709622509769) (lf 3211543)) (node (lf 121506572181645) (lf 139101174472877) (lf 123710025113761) (lf 3539297))) (node (node (node (lf 5033517067) (lf 126454441230366) (lf 5033517067) (lf 5033517067)) (lf 127005338443943) (lf 14027432139) (lf 1135037413930401964)) (node (lf 6493974569610265067656) (lf 96218744414351) (lf 133055269986450) (lf 1693419988130267224)) (node (lf 101715094462601) (lf 66524816023593) (lf 9150562459341049888920) (lf 3326247)) (node (lf 122606352326807) (lf 106115490054320) (lf 1892455) (lf 3506547))) (node (node (node (lf 112711552966797) (lf 1917034) (lf 112711552966797) (lf 112711552966797)) (lf 11879653513) (lf 114912858300559) (lf 64329148424243)) (node (lf 12013707411) (lf 11879702701) (lf 1761367) (lf 1121531562716496056)) (node (lf 2080612379) (lf 1414163272302936090) (lf 8389369933) (lf 3375425)) (node (lf 18144022437905) (lf 56630687883271) (lf 1108013067185733798) (lf 3506557)))) (node (node (node (node (lf 9597689991) (lf 102264782405656) (lf 9597689991) (lf 9597689991)) (lf 88521357598865) (lf 14564270279) (lf 59930565173323)) (node (node (lf 96217938927759) (lf 117661569302606) (lf 96217938927759) (lf 96217938927759)) (lf 1053944578930204810) (lf 114912858316945) (lf 66528306159701)) (node (lf 1237015) (lf 133603213615283) (lf 9076798002144061472918) (lf 3195139)) (node (lf 85837127663781805736280084) (lf 106115557187765) (lf 14966972575) (lf 3359067))) (node (node (node (lf 92919001391241) (lf 123155772080156) (lf 92919001391241) (lf 92919001391241)) (lf 7084274890716363292816) (lf 129206509478091) (lf 68726792233005)) (node (node (lf 97316511015053) (lf 138553498501216) (lf 97316511015053) (lf 97316511015053)) (lf 12684992653) (lf 5839167571) (lf 1117027414004367540)) (node (lf 963857191877664902) (lf 16443154611) (lf 119311441666201) (lf 3359007)) (node (lf 8117414157133615939732) (lf 7084401006900703232156) (lf 1013431976714764496) (lf 3342691))) (node (node (node (lf 13624254603) (lf 138549069316126) (lf 13624254603) (lf 13624254603)) (lf 126455112851590) (lf 15906513101) (lf 843855)) (node (lf 7674638256168252850312) (lf 96768768688270) (lf 5973385237) (lf 136905775554793)) (node (lf 119309428007061) (lf 136902151184565) (lf 6241804315) (lf 3359023)) (node (lf 122606218043535) (lf 869298094524989600) (lf 128108608643271) (lf 3375481))) (node (node (node (lf 17043571204107) (lf 105565599039546) (lf 17043571204107) (lf 17043571204107)) (lf 15637749897) (lf 122609439695047) (lf 1666395090623021106)) (node (lf 12013756563) (lf 106114751783057) (lf 1540279456911376406) (lf 1711436585663037500)) (node (lf 32437673615371) (lf 103916399583387) (lf 123709890928797) (lf 3522881)) (node (lf 53328528793617) (lf 113812943986823) (lf 66527500754985) (lf 85771570872336)))) (node (node (node (node (lf 10134610055) (lf 123155503644696) (lf 10134610055) (lf 10134610055)) (lf 123705863954577) (lf 15638077641) (lf 13355929156955920744490)) (node (node (lf 113810124955787) (lf 133054732320846) (lf 113810124955787) (lf 113810124955787)) (lf 4094042157) (lf 15101206735) (lf 139104933028083)) (node (lf 47830836371475) (lf 133053390684339) (lf 53332287348809) (lf 3326211)) (node (lf 121506840682651) (lf 103916399665309) (lf 1585320401323098144) (lf 3539291))) (node (node (node (lf 900803498022609030) (lf 136349911810076) (lf 900803498022609030) (lf 900803498022609030)) (lf 8265006124671490523280) (lf 128656552321162) (lf 15906726061)) (node (node (lf 114908697059465) (lf 138553901154406) (lf 114908697059465) (lf 114908697059465)) (lf 1433647) (lf 7718199315) (lf 16712130791)) (node (lf 48932092846101) (lf 12685058197) (lf 136903762026649) (lf 3522847)) (node (lf 1302559) (lf 1581121) (lf 1013430876934635680) (lf 3178861))) (node (node (node (lf 11476885643) (lf 126455514972206) (lf 11476885643) (lf 11476885643)) (lf 3288670217) (lf 1695823) (lf 15906709681)) (node (lf 5570207763) (lf 35737416622125) (lf 14295916693) (lf 136905775456441)) (node (lf 7969714099905612644488) (lf 136902151184537) (lf 190221686226970) (lf 3277107)) (node (lf 999887088878043278) (lf 1745097) (lf 128108608413863) (lf 3506553))) (node (node (node (lf 43433863553039) (lf 128655343566906) (lf 43433863553039) (lf 43433863553039)) (lf 102816082665643) (lf 999913480378728646) (lf 134706483716275)) (node (lf 10182981059645284720658) (lf 12953460909) (lf 119311441748119) (lf 139104664527037)) (node (lf 87421711769747) (lf 103366643761306) (lf 139103053717661) (lf 3293509)) (node (lf 53328528777241) (lf 127007486173319) (lf 15638257833) (lf 105562780467216))))) (node (node (node (node (node (lf 1204363) (lf 128652524994576) (lf 1204363) (lf 1204363)) (lf 53328528744465) (lf 1035945575462789254) (lf 15638012073)) (node (node (lf 43433863667727) (lf 117660629778496) (lf 43433863667727) (lf 43433863667727)) (lf 102816082649227) (lf 1712209) (lf 1108019665061036210)) (node (lf 117110136283283) (lf 12953460881) (lf 118211661586583) (lf 139104597278908)) (node (lf 102815008776339) (lf 35738222026781) (lf 1135030266232406172) (lf 3342667))) (node (node (node (lf 13356032135) (lf 138548666662936) (lf 13356032135) (lf 13356032135)) (lf 106113677893777) (lf 8560262142083443769480) (lf 129758144512202)) (node (node (lf 113811198828687) (lf 128657222615126) (lf 113811198828687) (lf 113811198828687)) (lf 11879686315) (lf 14027432081) (lf 134706483601589)) (node (lf 87421443301511) (lf 4094107701) (lf 123709622509781) (lf 3383707)) (node (lf 103914654638229) (lf 106115557138589) (lf 123710025212065) (lf 3473761))) (node (node (node (lf 2885804043) (lf 113260301500446) (lf 2885804043) (lf 2885804043)) (lf 12081004712) (lf 5436448781) (lf 16980484269)) (node (lf 97317584773257) (lf 97318524510375) (lf 133055269994707) (lf 1117028513516142806)) (node (lf 101715094462613) (lf 35737953542169) (lf 9150593986187843240136) (lf 3309861)) (node (lf 88521357615247) (lf 11806208974138999439392) (lf 15705358563) (lf 3359091))) (node (node (node (lf 86321394720907) (lf 1753174) (lf 86321394720907) (lf 86321394720907)) (lf 11342766217) (lf 5302214671) (lf 15839396016)) (node (lf 5570453523) (lf 11215841098488869093392) (lf 14832803989) (lf 1121531563521933528)) (node (lf 1269787) (lf 1531963) (lf 8389402717) (lf 3506491)) (node (lf 18144022470673) (lf 56630687899719) (lf 1108013067185963206) (lf 3391869)))) (node (node (node (node (lf 1543626759) (lf 86871619387416) (lf 1543626759) (lf 1543626759)) (lf 88521357631633) (lf 7047094345) (lf 7315742819)) (node (node (lf 87420906365063) (lf 133053792796736) (lf 87420906365063) (lf 87420906365063)) (lf 837765199746654346) (lf 53331750363153) (lf 1108019114164240562)) (node (lf 117110136348821) (lf 1378133375302656018) (lf 8191327264458147414166) (lf 2015454)) (node (lf 837756402579759242) (lf 68723839311925) (lf 15101321375) (lf 3424599))) (node (node (node (lf 84122371432583) (lf 105563585773596) (lf 84122371432583) (lf 84122371432583)) (lf 123705863905425) (lf 5302214667) (lf 1062978719843958954)) (node (node (lf 7600842271574514024582) (lf 128657893703776) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 12685025453) (lf 15101206673) (lf 139104664330421)) (node (lf 118208171532423) (lf 12416622771) (lf 136904298930391) (lf 3522841)) (node (lf 121508719730837) (lf 139101174472861) (lf 123709890961569) (lf 3162467))) (node (node (node (lf 9597722763) (lf 128653464518686) (lf 9597722763) (lf 9597722763)) (lf 127004935774343) (lf 14832738507) (lf 876647)) (node (lf 7674566190327676371080) (lf 792729753094504590) (lf 1744981) (lf 1693419988130267192)) (node (lf 101715631349909) (lf 66524816023577) (lf 9150593986187843141784) (lf 3244331)) (node (lf 122606352326799) (lf 106115490054304) (lf 7047274567) (lf 3539315))) (node (node (node (lf 918828891648401546) (lf 1982578) (lf 918828891648401546) (lf 918828891648401546)) (lf 15637815465) (lf 122609573945543) (lf 1666395641519816786)) (node (lf 10403111059) (lf 106114751783081) (lf 48934106587159) (lf 1121530463204868280)) (node (lf 1946378251) (lf 1414162721943142426) (lf 8389369885) (lf 3408193)) (node (lf 35736342749209) (lf 12027736546106405347334) (lf 1108012517094375590) (lf 3539325)))) (node (node (node (node (lf 10134560903) (lf 105563317338136) (lf 10134560903) (lf 10134560903)) (lf 106113677910169) (lf 15638012103) (lf 59930564976683)) (node (node (lf 113810124972175) (lf 123159127523406) (lf 113810124972175) (lf 113810124972175)) (lf 3288703019) (lf 123709085573321) (lf 68727329415221)) (node (lf 17044108140563) (lf 133602810945683) (lf 9076798001593970114710) (lf 3260675)) (node (lf 85837127663781805736280076) (lf 106115557187757) (lf 1008928926440472734) (lf 3391835))) (node (node (node (lf 110511187435657) (lf 126454307012636) (lf 110511187435657) (lf 110511187435657)) (lf 8264866511433774596240) (lf 129206509461643) (lf 1639370194860736556)) (node (node (lf 114908697059469) (lf 128658296356966) (lf 114908697059469) (lf 114908697059469)) (lf 15906349229) (lf 7718215763) (lf 1135041812513849524)) (node (lf 963857191810515078) (lf 12685090997) (lf 136903762043033) (lf 3408159)) (node (lf 8117414157133615939724) (lf 9298023808194401697964) (lf 1013431976714764448) (lf 3211625))) (node (node (node (lf 10403045515) (lf 1425454) (lf 10403045515) (lf 10403045515)) (lf 126455515504774) (lf 14027432077) (lf 843823)) (node (lf 7674638256168252833928) (lf 96768768655502) (lf 14564368595) (lf 136905775554777)) (node (lf 101715631349897) (lf 136901614280857) (lf 6241738779) (lf 3522863)) (node (lf 720663361889681550) (lf 630857) (lf 128108608643239) (lf 3408249))) (node (node (node (lf 17043571204103) (lf 113262180548666) (lf 17043571204103) (lf 17043571204103)) (lf 8560118009301034123400) (lf 113813078204559) (lf 135806129692899)) (node (lf 14161240211) (lf 12953460911) (lf 1540278906820018198) (lf 1711436585662906428)) (node (lf 2080595979) (lf 102816351084699) (lf 139103322218701) (lf 3547567)) (node (lf 53330676293663) (lf 127008023060679) (lf 1621353597059530792) (lf 86871082516496)))) (node (node (node (node (lf 11208351879) (lf 126454038577176) (lf 11208351879) (lf 11208351879)) (lf 123708011454623) (lf 14027399305) (lf 130307900334283)) (node (node (lf 113811198697611) (lf 136353267253326) (lf 113811198697611) (lf 113811198697611)) (lf 3288702989) (lf 123709085573265) (lf 136905641320661)) (node (lf 47830836371463) (lf 133052988022930) (lf 66526963769431) (lf 3350935)) (node (lf 86322065875085) (lf 139100906021045) (lf 1585320401323032608) (lf 3318163))) (node (node (node (lf 900812294115631238) (lf 138548935098396) (lf 900812294115631238) (lf 900812294115631238)) (lf 160532187676712) (lf 1679437) (lf 139104127639757)) (node (node (lf 97317584773263) (lf 133056611369066) (lf 97317584773263) (lf 97317584773263)) (lf 3288719403) (lf 133605092925651) (lf 16712130775)) (node (lf 84628054252200188107210772) (lf 16443220149) (lf 136904298930377) (lf 3178789)) (node (lf 1288047087694594070) (lf 1441187618913452080) (lf 1859683) (lf 3244397))) (node (node (node (lf 13624369291) (lf 128654538260526) (lf 13624369291) (lf 13624369291)) (lf 7046832169) (lf 5436465227) (lf 15906513073)) (node (lf 1812127763) (lf 35737416622121) (lf 14832836821) (lf 136905641238745)) (node (lf 7969822190145161576596) (lf 136901614182553) (lf 190221015138330) (lf 3326259)) (node (lf 999887088878010510) (lf 1745101) (lf 135805190037703) (lf 3539321))) (node (node (node (lf 25840603750411) (lf 133053390143546) (lf 25840603750411) (lf 25840603750411)) (lf 96218878664843) (lf 936862535504150670) (lf 134706483585203)) (node (lf 10182981059645553156114) (lf 11879686289) (lf 122610110881991) (lf 139104664395965)) (node (lf 87421711769739) (lf 102816283967642) (lf 139103053652125) (lf 3342661)) (node (lf 35736342732817) (lf 127008023044231) (lf 136904835915977) (lf 113259361976336))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1202463c41b07c1 0x1cd2464c4850826 0x23363b688cb8fe2 0x1db2467c525103d) (w 0x5e40df48d18fe2 0x214c44081f711a7 0x235e24a848091ab 0x1c943ba48d98132)) (q (w 0x22b246dc3c50eeb 0x1dca467c8bb119e 0x237639d83c50e46 0x1dc446fc7db0fb1) (w 0x238e2e285e691c3 0x1d5229ac53507c1 0x1f6c3d247558fe2 0x1682473c7d911cb))) (q (q (w 0x7400448e983ee 0x23b646587a091d7 0x1c8639087d90da1 0xf123b0c7f10ec1) (w 0x23aa3ecc6d111c2 0x7424148ef80b2 0x120c22688c691e3 0x1cf6392873c91e7)) (q (w 0x77247ac28905b1 0x49c0ef48f782fa 0x23ee0bc81c091f3 0x23cc24248fd83ee) (w 0x7dc0f9880291e7 0x15a4106883291ff 0x167c28f85251036 0x22480c1e30b42)))) (q (q (q (w 0x1f843ad49038632 0x8fc188873f0eb7 0x105c2ee860a8623 0x241e19d86b8920b) (w 0x1452484c0190081 0x18b2485c4130836 0xbb431e82d500b6 0xcbc18d490d8502)) (q (w 0xaa41568704921f 0x244e3b0876c9223 0x24562c7821f03bd 0x1cac38c8745047d) (w 0x1cae31c86628e33 0x1a22394c7d30e51 0x18e431347458d3a 0xf0c46681c2922f))) (q (q (w 0x246e1a982469233 0xf4a48ec5410b75 0xa1c004491f85ee 0x1f9c3f487a29243) (w 0x249624e85ba9247 0x77a493c6c50e1d 0x29c0ee49298252 0x24b604d80089257)) (q (w 0x24be42b80a710c9 0x1f92496c92d10ad 0xd6412349318e4e 0x1ea63d587a89267) (w 0x24de2cf89358ee6 0x16ea49cc30307a5 0xea4123493b8952 0x1cd64988734927b))))) (q (q (q (q (w 0x1dba498c8ed0b3d 0xf0c49fc7e70fd2 0x60c0c280089283 0x25163f887949287) (w 0x1c8c3b349478f42 0x1d8e3f487629293 0x25243cd494b8e6e 0x25362cf88689293)) (q (w 0xf0a4a7c9450fc9 0x5fc0044951926e 0x1c6407e495382fa 0xf6438f877e81fb) (w 0x125c1f047198e92 0x16dc2dd85770ae6 0x255e1fc847c92ab 0xf842bb84910b71))) (q (q (w 0x16344aa85410a76 0x15dc2b983e092b3 0x1c2415983d092b7 0xd6448d495d875a) (w 0x14d6295853492bf 0x6360c780070319 0x25620c7c49107c1 0x14ec0c749598462)) (q (w 0x25862db85b90a82 0xdaa4b1c8e10da1 0x3bc09b49658616 0x25a63ed878e92cf) (w 0x25b627a896b8e72 0x1f543c5c7f10f15 0x1d5e392875692df 0xeb44b8c2e907a1)))) (q (q (q (w 0x219c28f887092e7 0x1e824bbc86912eb 0x1fa43f349798f16 0x1c8e391873a8fcf) (w 0x77239dc5370dd5 0xe5c4af497b813a 0x25fe174824692fb 0xf624c0c0a705a9)) (q (w 0x1c7c3a449838ef2 0xf64194877f047e 0x1d2604d81dc8e3f 0x61c4c2c12303b5) (w 0x262634e86ea930f 0x25fa4c5c9870011 0xa9c1bc497f85de 0x8fa4c6c397079a))) (q (q (w 0xe6c1bd47418e82 0xdec02e8378931f 0x6240c380089323 0x262e4c588609327) (w 0xb424cac9350785 0xa2431649978512 0x29c2ca81e09333 0x267617b83cc9337)) (q (w 0x1c3a4cfc5c50c51 0x12a44ad49a18b1a 0x26963f487969347 0x26a62ad89a78f1a) (w 0x21ca4d5c5f91179 0x1a7437349a39346 0x17f42f649ad8d76 0xbf41e849af849a)))))) (q (q (q (q (q (w 0x44a4d9c3ad1363 0x6be19e84e7035e 0x16e423e844f07c1 0x26de4b681c2936b) (w 0x211a4dcc0e9035d 0x213a4ddc84d0caa 0x20fa4dec8470ca2 0x21fa4dfc389070e)) (q (w 0x22124e0c83b070e 0x216642c89c38cb2 0xbb433382ad05a1 0x237646e81c2938b) (w 0x44a4e3c5f91375 0x272607584e70342 0x272e44a86551149 0xb524e6c3330225))) (q (q (w 0x274604f89cf850e 0x14ae29584c10a21 0x199c332841d0c15 0x21340b5883693a7) (w 0x108433449d590f6 0x18b42e549d78836 0x15bc45a49d980be 0xadc31649db906a)) (q (w 0xff424149dd8552 0x904122836493bf 0x278e17083c493c3 0xde41be80f5063d) (w 0x1f2e3ed87ca93cb 0x3323edc44d0879 0x1f1a4f3c05300b2 0x1fc63b687c78fe2)))) (q (q (q (w 0x19944f4c4550c99 0x27b613989eb8cd2 0x11544f7c60b0cd1 0x27c64e9864d07b6) (w 0x27ce094820d03b5 0x27d6120824506c5 0xf024fbc26b0611 0xcdc1dc49f9927e)) (q (w 0x27f6096800893f7 0xcdc1bd49ff825e 0x85c4944a01865e 0x1afc43349298e1a) (w 0x281615382469407 0xa4a503c76d0781 0x28261bd837f0552 0x1cfc505c7e10e21))) (q (q (w 0x1b42506c23f0002 0x1fa43e446958d2a 0x283e16d86668f93 0x44a508c66b0d8d) (w 0x108c01f4a1389c6 0x285e3b683c2942b 0x219c50cc6c310dd 0x1c4c38880009437)) (q (w 0x1c4e20984068e23 0x287600180070265 0x782390c7210fd5 0x179412a4a1f943a) (w 0x942414a21804e 0x289634986729447 0x1c4e24287130901 0xb6416b82a70529))))) (q (q (q (q (w 0x244e489836c944f 0x90c18183b90799 0x12641f04a298482 0x1c9639287689457) (w 0x77a3b4c7610fc9 0x17c3184a2d8146 0x16c3184a2f80ba 0x239c3694a3180b2)) (q (w 0x28d631c86289467 0x160a51bc02705ad 0xb5251cc70909ca 0x28e43824a3b8512) (w 0x1a441c087069473 0x28fe31c8702947b 0x22520ca0310e1 0x1640ee4a438142))) (q (q (w 0x1aec2e44a4580ba 0x138435a4a478d7a 0x1eee3e287ba9493 0x292e384833f0e05) (w 0x293615682b305a9 0x293e15482af05a9 0x952528c26305a9 0xb5416c82630046)) (q (w 0x1c0c19f86b494a7 0x12642414a558e12 0x296619a831e94af 0x296e09381230011) (w 0x198a52ec5fb0cc5 0x13943844a5f8c66 0x1e163f0878494c3 0x2282531c21f03b5)))) (q (q (q (w 0x12742da4a658d26 0x1c3405188f894cf 0x29a61cd870691f3 0x782535c3f30bcd) (w 0x20ba536c0a30046 0x137c1f04a6f871a 0x114c485851114e3 0x29ce05384809217)) (q (w 0x182a53ac3f108f9 0x29de331866704de 0xf8253cc4e107c1 0xed253dc5270a5a) (w 0xfec28b4a7d855e 0x2a0610985b894ff 0xf82541c53f07c1 0x18cc5074a85882a))) (q (q (w 0xdf4198831e950f 0xf82545c37f1513 0xcec35b4a8d89b2 0x1b42547c6e70dda) (w 0x9bc3764a918a46 0x2a5610c81329527 0x12120c7c497031d 0x127423e4a97814e)) (q (w 0xf4c19b83d09533 0x1c9c3f286f89537 0x450587788e4f 0xcc41e7477987b2) (w 0x91a505c90f0636 0x9ac1b24a9d84d6 0xf8254fc3d1079e 0x2240ee4aa18952))))))) (q (q (q (q (q (q (w 0x16ec22985b69547 0xf6c1ef854d154b 0x7740778914954f 0x2aa625583e0922b) (w 0x8fa555c39706f9 0x106c2db47198e32 0xe043844aad8b72 0x2ac62708702955f)) (q (w 0x1672559c4150805 0xf7c2c34995932a 0x139434245858b0a 0x15c00f80088b0f) (w 0x262635d8988956b 0x2ade2c78219130d 0x2ae637382730dd5 0x215c55dc0790ff1))) (q (q (w 0x2afe27086b8957b 0x6fc560c8ed0b39 0x2b1608d81be9587 0x1cda563c5e30b91) (w 0xd440a14ac98fd2 0x1b142e4402b8056 0x10bc3bc4acb8d86 0x104c2f6442b8856)) (q (w 0x252c1b6442f883a 0x2b3615b87029297 0xf02567c2b7048d 0x258c1e04ad18726) (w 0x2b4e25787f892c7 0x2b56104820510d2 0x1e5256bc4590c99 0x219a393c5590e4e)))) (q (q (q (w 0x199256cc5930972 0x163454c4adb8606 0x2b762fc86689533 0x13d456fc9790b41) (w 0x2b8e11183ce95c3 0x234c3cbcac90f2d 0x1de2564c1790aba 0x1ba23bcc4bb096a)) (q (w 0x14ec1f04ae58d7a 0x17c43344ae78a82 0x1b4c575c2db15d3 0x2a0a576c34f078a) (w 0x128c5504a838a72 0x10b40b6855c9543 0x198c1598ad695df 0x9fc1234ad78cd2))) (q (q (w 0x2bc6128824d0012 0x2bce19a833f06f1 0x70457ac8ed0b41 0x2be603d848b15ef) (w 0x25b257dc16b037d 0x2bf6562811b0a42 0x2bfe3f981e71019 0x2c062c883f90a2d)) (q (w 0xb62581c5670ab9 0x15c2404a5194a2 0x7dc4314b0580be 0x2c264a3859c960f) (w 0x1eac3e64b0b8ab6 0x1e1a586c79b0cde 0x4219871d0ed6 0x17bc1348252961f))))) (q (q (q (q (w 0xc2c3444b118bce 0x2c5610a81d69627 0x1e3e3c788e50b39 0x70a472c07308fd) (w 0x6fa58bc4f312d6 0x25b40df4af595ea 0x2c662fe85e892db 0xa3a58dc3af079d)) (q (w 0xe645714b1d855a 0x1dfe3bf83d895c7 0x2c66123824f1631 0x167a58fc93f0df1) (w 0x196c3734b21890e 0x2c9649186f29647 0x18143744b278b36 0x1e463d587909653))) (q (q (w 0x782595c28d1205 0x2254ac1dd152a 0x1dd45684b2d886e 0x78c0ee4b2f8f5a) (w 0x143401285109663 0x1204010847c9667 0x2cde1c6836a966b 0xf3a59cc49d1669)) (q (w 0x10142864b3b8462 0x2cd42034b339666 0x23b40e04b3d88fa 0x11fa5a0c59f167f) (w 0x16d25a1c591080e 0xcac34d4b458a5e 0x116422a85b48d37 0x17a413286ec968f)))) (q (q (q (w 0xd5c1234b498c02 0x17a401384029697 0x17ba5a7c5e7169b 0x17e43734b5187fa) (w 0x2d562148b3c96a7 0x2cf25abc69d0e05 0xf840c78b59886a 0x2d7634886f696b7)) (q (w 0x166a5afc1790ab9 0xf625b0c4f512f2 0xcd435c477d8efa 0x2a925b1c6850d1e) (w 0xa9c1474b65843e 0x2da6302824696cf 0x1e523cdc7ab0f35 0x2cbc2ce479591a2))) (q (q (w 0x189c030843a8f57 0x8340c848d18c52 0x2dae2b98702965f 0xcc41234b6d8d46) (w 0x2dc617e824696df 0xbfc1234b738cca 0x137c2dd4b75860a 0x2de63868b778b72)) (q (w 0x1c0a5bdc39906f5 0x16345334b7d92b6 0x2dfe2f886cc94cf 0x14325c0c0f10011) (w 0x1da437b4b8387f2 0x2e1e2fc8662970b 0x24225c4c07b0381 0x3b44e6490984ce)))))) (q (q (q (q (q (w 0x29ce2ca8a72939b 0x2a5a4abc59112ad 0x1af45a94a978b2a 0x2c063628b0096a7) (w 0x2d125b2c58f16c9 0x4942954b458b16 0x29fe2c88a7e8a57 0x2ce2536c59514d9)) (q (w 0x16344aa4b398b1a 0x2e2e2c981e092ab 0x26d25a4c6bd1691 0x1c6c00049b58b1a) (w 0x1c7638e80008e37 0x238ac7150001 0x1cfc11f40018e2e 0x1cfe3a1823e8e2f))) (q (q (w 0xf6211fc747047d 0x1e2422543d98ef6 0x1cc63f487308897 0x1cba225c7c50895) (w 0x1ddc399472f8eee 0x1d0e3f087ae8e67 0x1c523a3c7e30f61 0x1f8c3a047158fc6)) (q (w 0xf663f183d88e83 0x239fc7d30e7d 0x1e7c38d40018f86 0x1dde3cf877c8e37) (w 0x1d4a3a6c76b0e99 0x1dac3af47538ed6 0x1c763b5871c8ebf 0x27623b5c2691209)))) (q (q (q (w 0x7d457c477b80ba 0x1e260f88afc8efb 0x27ba3cfc3e308f9 0x1ebe32682b30482) (w 0x5c459b47b194ee 0x1da63b486f48f87 0x199a3e2c3870781 0xd3c1e247d388b2)) (q (w 0x17cc2fa87188fc3 0x17d602e82928be7 0x7023f1c7750785 0xc0c12347e98f2e) (w 0x29da4ecc2fd120b 0x13642c349ef8c8a 0x1a1c26d868e8b0f 0x2bf6323824695f3))) (q (q (w 0x120c23e805b0879 0x19a4159864c966f 0x253c2ae4b8d8cc6 0xe342b781710df2) (w 0x2e4634f8b52971f 0x5fc0ee804f0365 0x2e561d583d09727 0x2e5e1c4834f0781)) (q (w 0xf0a5ccc52315d9 0x3cc2644b9b963e 0x2e7e07c84c8973b 0x15e425282290b71) (w 0x2e8e02c82929743 0x1cd637c87350381 0x17c41e288e10da5 0x2e96333866305b6))))) (q (q (q (q (w 0xc2c5d3c4b30d11 0x2eae00281909753 0x2b5a5d6c16d1589 0xb6c5cd4baf8bf2) (w 0x17e433186690c66 0x2ec61cd87089737 0x91a5d9c5391721 0x18cc3794bb58bfa)) (q (w 0x2ee64a7855a976f 0x46c2ad89a709e5 0x91a5ddc4b90a46 0x156a5dec35506b6) (w 0x18cc3334bbf8f2e 0x2ee437b4bc18df2 0x1bca5dcc38d02e2 0x1f9c2ac866f0c2a))) (q (q (w 0xc20384828c2b 0x2f1621e8bc380b6 0x19b42ad4bc7967a 0x189a3e1c6f70f86) (w 0x1bda5e4c5bf0c66 0x1a4c2b783931282 0x2f2e1d287069283 0x225e6c1ff1281)) (q (w 0x2c5a5e7c08f0112 0x2f46291811b03da 0x1b425e9c63911a1 0x1dd43ea83c1147a) (w 0x1f0251ec7930f16 0xa8c5eac6370eee 0x1d043db85f697af 0x13c42e8866e8f6f)))) (q (q (q (w 0x2f6e04781de97b3 0x2b125eec03f02c1 0x1db45764bdf83da 0x2f8639c88cb11be) (w 0x91a5dcc56f1771 0xc041578be3874e 0xbf41cb83d097cb 0x2fa619b824697cf)) (q (w 0x14425f5c5f9169d 0x5c43e14bed8966 0x15bc2ad47c38ade 0xcfc3844bef82da) (w 0x2fce3e5879897e3 0x145a586cb0d0ab1 0x17c43314bf58042 0x2fde3cc88df0d9a))) (q (q (w 0x15643d9856b0eed 0x19bc23283e50b86 0x1f543c587c709e2 0x29dc2f885cd0d9a) (w 0x183431d8bf70cc6 0x2fde25c8693087e 0x23445fcc44f0c4d 0x2ff6101899497f7)) (q (w 0x166a5ffc42d0ab1 0x1e8c2788c0188c2 0x300e3cc89a512d2 0x11942cd897909e1) (w 0x300e601855908be 0x300a602c2610bed 0x15fc1f04c078972 0x302e3848c098afa)))))))) (q (q (q (q (q (q (q (w 0x1c12606c2af0e11 0x137c5584c0f8762 0xf02608ca551563 0xebc1e84c138412) (w 0x143407984ca982b 0xa8c31b4c178a2a 0x18da60cc6f30dee 0x17ec2f34c1b8f7e)) (q (w 0x29da60ec3f70d8a 0x17c452f4c1f8d8a 0xf42610c6cd0de6 0xfdc2f34c23860e) (w 0x309e2e28c1c984b 0x30a620b84130cc5 0x30ae333841d0cc9 0x19a2616c391047d))) (q (q (w 0x17145b14c2f860e 0x17143134b638d82 0x1a6e34d86d29863 0x1b0c35184bf0d09) (w 0x1a6e34d86cc9867 0x1b4261ac34d047d 0x91a602c6cd180a 0x30a261bc3a90602)) (q (w 0x2f243794c398c72 0x1f5c3e387e70cde 0x248c2ce4bc98faa 0x1f0460c4c3b8dee) (w 0x98c12947c18eee 0x30fe19a8246987b 0xc6a620c6210bcd 0x105c2f44c43866a)))) (q (q (q (w 0xe6c1be4c458bde 0x312633b8628988f 0x23425fec38717f9 0x312e2e28c31089e) (w 0x1caa626c931037d 0x91a627c41b0842 0x6141be4c5184ca 0x2262ac28d18a7)) (q (w 0x16e2092c12b024a 0x9c129412b9542 0x316608d84f498af 0x1c3a62dc3e909e1) (w 0x1b044714c5d8d82 0x58c4dc816491c7 0xa141be49b9879e 0x16da630c39718bf))) (q (q (w 0x318e2c5812b0a4e 0xf7436283f7182d 0xf6c2fd8b8c982f 0x1f9c46f8c2098cb) (w 0x319e627893a9843 0x1cac46885fb0b91 0x17ec3954c698c72 0x1954328885d10be)) (q (w 0x594074811298d7 0xe8c1234c6d82c6 0xf4a638c39f18df 0x1a445724c73860e) (w 0x1f9c1e086f7068a 0x167c3d687a30eea 0x9ea5cdcb9b090e 0x2e6a3a7c73f0e9e))))) (q (q (q (q (w 0x248c37c4b9b8bf2 0x15c41c6859f18eb 0x31e6322870298ef 0x315e2f48c570bcd) (w 0x1c3a63dc5190dd5 0x2d2462b4c7d8d7a 0x320631d862698ff 0xf82641c60307c1)) (q (w 0x179a294c5330a52 0x17fc6124c858bfe 0x14f41f04c258d7a 0xcd435b4c878a8a) (w 0x322e1ae83d29913 0x1af45a984e5151d 0x114c4634c8d8bf2 0x180c54748c789be))) (q (q (w 0x18ec3314c8f87ba 0x19044ee87089923 0x32561af82469927 0x31fa64bc35d0dd9) (w 0xf0264cc6bd0bf2 0xe241e14c9b8712 0x19041d18708993b 0x1aac1cf8706993f)) (q (w 0xf7420e8a8e9943 0x32962f885e69947 0x1c22653c33f0d6d 0x32ae3208ca98766) (w 0x1994656c26b0dd9 0x91a657c6390c0a 0xa9c1844cb18d56 0x32d62ea86269967)))) (q (q (q (w 0x91a65bcaa10e55 0x265265cc3b10766 0x121c3344cbb8712 0x316e25c8c5a997b) (w 0x1bda65fcaa11921 0xe245cd49f993f2 0x2f8e1d58be29983 0x330e35083150d11)) (q (w 0x166c379848714bd 0x297e2b387a10fca 0x1c12662c0690199 0xcdc6374cc78c8e) (w 0x1a145cf868698df 0x33261cb83cc973f 0x1e7a612c5c51849 0xe343e1479f8852))) (q (q (w 0x25c10781dc8f87 0x13c43cf85589997 0x21723cfc78b128a 0x217642f864f0bf2) (w 0x179a42fc63b07c1 0x25c0ee4ccd87f2 0x11f420a8b3c999f 0x334e21a83e099a3)) (q (w 0x2c3c3c183d707dd 0x4c02580df0e3a 0x13cc27885590ab6 0xb9c3a0875881bf) (w 0xfec478851485cf 0x24c046800887af 0x260c3c284328e3b 0x1d662e486268e83)))))) (q (q (q (q (q (w 0x199a3c1c6410e09 0x1d023c2c63d05fe 0xcfc1bd404b8096 0x6c0b048f1866a) (w 0xfa4c1c407004a 0x4c1f74cd584da 0x29521f7c4f309e2 0x37a66bc3e10c7e)) (q (w 0x2dfc52f40df8972 0x1e8c61087a494bf 0x120266cc59d1843 0x10dc3188cdb80b2) (w 0x313c558854699bb 0x1f5452f4cdf8c72 0x1e2c3e38bd894bf 0x338625c869314be))) (q (q (w 0x1d6621485cd0eb1 0x2832640c4351901 0x1bda021c29f0086 0x239c2ce4ce38d26) (w 0xf661ec878099cb 0x30de1e782fb186d 0x160a673c3ad1279 0x12e43cf4ce987ba)) (q (w 0x37c3ac85588f3f 0x25143c5860d0972 0x33ae19183108eb3 0x91a676c4290901) (w 0x113c5384cef8d42 0x33ce34f868499e3 0x198a46bc43511ad 0x17e44ab8cf588a2)))) (q (q (q (w 0x10d423e4cf78926 0x28ae2498a2a99f3 0x29d267dcac111f5 0xf6c5ac4a758932) (w 0x33f6078890e96b3 0x18e46278ab107c1 0x3406135866899ff 0x340e1ed83df0a8d)) (q (w 0x3416242805f03b9 0xf3a3d7c4510f5d 0x341e35c8907067e 0xbf433382b707a1) (w 0x33d667a8b8c9a13 0xf423d7c7af14ed 0x17f456d4d0b8422 0x29ae2fd8a6a9a1b))) (q (q (w 0x712687c31906fd 0x34460bc855d0f2e 0xa4a546c44f1519 0xdec1be86791222) (w 0x1e2c4a280de9a27 0x345e2ce87a11a2b 0x19d43aec75d061d 0x4c2e886970002)) (q (w 0x13c427986330de6 0x1e2c3e387590fce 0x5dc0bc87a10f46 0x2c2c2ce8d1702e6) (w 0xf8234bc60d0972 0xbec48d47599902 0x1f463bb87d09a33 0x315a68dc51f0b41))))) (q (q (q (q (w 0x347e35e8d1d8bf2 0x2e0a690c4d70995 0x1b142c8851501e6 0x3bc5804d2387f2) (w 0xcec1234d2581ee 0x34a634886729a4f 0x34ae1ef864514a9 0x1af4300835f0dd9)) (q (w 0x32161f98c849a5b 0xf843228b5714ed 0x34c6262831a9a5f 0x13ca699c3ab048d) (w 0x12e42784d358972 0x34e634989629a6f 0x2c5a69dc90306f5 0x13da69ec11b0972))) (q (q (w 0x1f6269fc559134e 0xdb26a0c205069e 0xb6c4a049499292 0x335e4ad8cd69283) (w 0xf6c20a8c4f166d 0x351635586ea9a87 0xf826a3c6ab0e0d 0x1a943834d4989ca)) (q (w 0x353635287049a97 0x353e1f084590cc5 0x2a0a6a8c6471779 0xd6c3764d538922) (w 0x1c0c36f86629aab 0xe541234d578c8a 0x356e27086b69ab3 0xbec1234d5d8dd2)))) (q (q (q (w 0x1c8437b4d5f8602 0x358604b81de8e43 0x156a6b1c259048d 0x1a144374d6582e2) (w 0x21cc1d2882a9acf 0x1fe26b4c5670ad2 0x21926b5c82b041e 0x35be4368d6d8ca2)) (q (w 0x2746b8c65910c9 0x35ce004892d925a 0x3f265dc5671975 0x4f426a832901ba) (w 0x6542ad825b053e 0x25141e083c3032e 0x1eb43d087750e66 0x135438f40dd870e))) (q (q (w 0x65412d829f088e 0x15c43d540fd832e 0x656344886e827b 0xa7e1c985711329) (w 0x204a194c34f10e1 0xa241bf44478252 0x159c49b8c9c89ab 0x25dc29284468e3f)) (q (w 0x18c2223c59910e2 0xe4c43947ab8b8a 0x35d62418864926f 0xfec28a84d711e5) (w 0x2c7c64e4a7f94fe 0x1a443498194963f 0x35e61a783c69aef 0x20aa6bdc28d06fd))))))) (q (q (q (q (q (q (w 0x35f63fc8569041e 0x4b4409852110cd 0xbe43fc4d7f8246 0x360e1ce82469b03) (w 0xe3c1e04d858742 0xcac37b4d878692 0x1c5a195c38f0782 0x32726c4c2dd05be)) (q (w 0x215a6c5c3891226 0x5dc38d4d8d8512 0x15d41f04d8f82e6 0x364e2da8d918af2) (w 0xf025fec56917f9 0x21021a3c383068e 0x168447481e303be 0xcc41bf4d958e1a))) (q (q (w 0xe1c50b4d9786fa 0x18a432f84829b33 0x1954013886d10ca 0x1b1443582550c9e) (w 0xb64131870d1596 0x4344094d9b85aa 0xd141a783810686 0x1a043ba83c50786)) (q (w 0xf8431487ad0d4e 0x126432f820b1b2a 0x1fe41238863090e 0xbb417b84350906) (w 0x21b4432848505f2 0x1b1c3278655004e 0x1c344358a5304aa 0xb6413182db10e2)))) (q (q (q (w 0x366c4bb886905aa 0x15dc49b882a821b 0x15ac1ec49378af2 0x1e2c06f83ef0ada) (w 0x336206fc4b9128a 0x21aa1ecc84103e2 0xf626cac655124e 0x1a4c2b38d950b26)) (q (w 0x14b4409887110d2 0xf6c28c85350a52 0x195443588e310de 0x21b43958873082a) (w 0xf66210841b0ca2 0x21c42e186930cdd 0x21a43bb8a830f66 0x15642b3856d0ad6))) (q (q (w 0x219c25c8d3708ca 0x1e2c4a287c707b2 0x21bc20483db0a32 0x105432a886b11c6) (w 0x1944436872b10e6 0x30121ecc4210836 0x2a0c3dc88710d26 0x15b42b588690eee)) (q (w 0x10241ed85190ace 0x195443588e310de 0x21b43958873082a 0x1f54210841b0ca2) (w 0x1a4c5db456b87b2 0x21a454188710cc6 0xf643f2856b180e 0x238c43783db0a32))))) (q (q (q (q (w 0x21cc20a865510d6 0x106c328886d0e56 0x236c3f743d98842 0x1fe4379834f040a) (w 0xbdc17c863310c6 0x275c331869305b6 0x2a0c2a088711026 0x21bc32c885707b6)) (q (w 0x105432a886b11c6 0x1944436872b10e6 0x1fe22b6c4210836 0x308417c859b0916) (w 0x196442b851913ae 0x21cc349856d10d2 0x238c437841b0e56 0x1954435865110da))) (q (q (w 0x219a2b6c421082a 0x15b4438853307b2 0x132434443d98ad6 0x10f438380070662) (w 0x317423f86a50b22 0x17b42e582cb048e 0x198c159872b0bce 0xb2c2f5456b85e6)) (q (w 0x1c3436088f30b96 0x193c42b886b0ad6 0x1cac43689d70ca6 0x105421083dd07b6) (w 0x15ae1ec88650836 0x15b62b0856710e6 0x236e00f82cb1879 0x21ac2f68c058cd2)))) (q (q (q (w 0x11fc30f8662987b 0xf64432841b187a 0x21ac20a84210bce 0x366e5af8860987b) (w 0x17c3d0837d128a 0x7dc214843d0b3a 0xb1c380886308fe 0x21042b582f70596)) (q (w 0x16545c686690cc6 0x105421083db0a32 0x15b41ec88650836 0x15ae436865310ae) (w 0x15ac47988db13ad 0x10841ee85ed187a 0x21ac1ec8865082a 0x172c60285ea8ad7))) (q (q (w 0x1a4c3958872980b 0x1e043a385c3161a 0x15643cc896907de 0x10a4602860d0972) (w 0x11f4437887110ce 0x1b0435e86c511e6 0x1464435856b0e1a 0x1054210840907ba)) (q (w 0x15b41ec88650836 0x20ac1ce837c87df 0x59c0b68861048e 0x23ec15982c905e6) (w 0x1cf433486630382 0x1fe40fa859d0f5a 0x1cc49780991082 0x10841ee851911e6)))))) (q (q (q (q (q (w 0xf64432841b082a 0xfbc32b88570ada 0x70421488e48813 0xa241be81671606) (w 0x1e84430873d128a 0x16741c083890f5a 0xbdc43181f7132a 0x1654334884105b6)) (q (w 0x215c39588730812 0xfbc327865710da 0x105421085190ada 0xfbe1ec88650836) (w 0x46c0f9834f11b9 0xbdc42087f910c6 0x195c42b892f0132 0x236c30f85eb10d6))) (q (q (w 0x11f4334866305b6 0x2cdc03988650b1a 0x21c4409886711e6 0x2a0c2a0852d0b1a) (w 0xf6443283ef10d2 0xf7421084150836 0x1b042f643d987b6 0x21ac3348c0511b6)) (q (w 0x120c1f7c86d0c9e 0x1026436865110ca 0x1c3c3628d03166d 0x193c43584090bf2) (w 0x15ae436865110ca 0x218a2b6cb791369 0x21cc333882b1282 0x34ac22882250462)))) (q (q (q (w 0x21c41ec83e10a9a 0x1d1e2d781e310de 0x15b43a383df166d 0x219423e83d90d8a) (w 0x21ac20485f90ca2 0x1c3c2b5886d0c9e 0x21b4327886b18ba 0x15ae228847e8813)) (q (w 0x340c2fc83ef0cc6 0x16442c6864f10d6 0x21b432888650812 0xcc43838b8c8adb) (w 0xb6417682470bae 0x10f403082d514a2 0x2714123474788f2 0x242fe85d7062e))) (q (q (w 0x11fc052809f07de 0x215c34486850e8e 0x2194327886b0ca6 0xfbe386886d0ca2) (w 0x1d1e349856719b1 0x5e43c0c5691615 0xe7c1d888611056 0x21cc3238707048e)) (q (w 0x1fe433381f50e8e 0x21ca472c09911b6 0x218c60888ff0e8e 0xb5417b82f90cba) (w 0x239423f843d00c2 0x17bc2fc85fd10e2 0x21bc2e584b90bce 0x137c27084d707de))))) (q (q (q (q (w 0x21a4433856d07c2 0x16542c685911082 0x21ac43284090e1a 0x194c327865110ae) (w 0xfbe1ec851910da 0x199c1e982b71265 0x20ac18383d1074e 0x7ac40987f910c6)) (q (w 0x78c0f881f503ee 0x219460188668813 0x21042ca859315b2 0x15b62b387470812) (w 0x19bc36685bf1949 0x1e343c587c90faa 0x2b9c409811b09e6 0x12e432a8bf710d6))) (q (q (w 0x163c43388651082 0x15b4434858b0b1a 0xf6428c88710d26 0x21aa472c70d07de) (w 0x24ce32a88f38bf2 0x14e45418865197e 0x324429449418b1a 0x301c43588670bf2)) (q (w 0x1a5a4e2c5190caa 0x164442088670812 0x159c4e288650b2a 0x1464472894110d2) (w 0x3602472c86f07de 0x19640b688570efa 0x16442c988651082 0x15fc4348cdf1056)))) (q (q (q (w 0xf6428c8d2b19ae 0x250631c8ab119fe 0x1b7c2e48bf9147d 0x199c4a089c58bf2) (w 0x21cc395863919fe 0x33fa472c3ef11ca 0x25063958639138a 0x271633186db0e1d)) (q (w 0x81c42080970ff1 0x1e7c3d0859d03e2 0x159c60388650906 0x14a4434881310ce) (w 0x271431d8a83190e 0xfbc28c894110e6 0x37a5bcc8e510de 0x297c2b38ce1180e))) (q (q (w 0x30bc43140df8d26 0x204c10382090ff2 0x103c06f88670a6a 0x1fac46f86cd0be2) (w 0x1d1c61086f30b36 0x37e34985190ace 0x34dc2ac846510c9 0x1f943c589450f3e)) (q (w 0x35d2207c4b90de6 0x210469e807300f6 0x20ac11482130ff2 0x219c0f1840f0ade) (w 0x2b9c53d85b91026 0x137c34980df10d2 0x18ec31c83e110e6 0x18341ec85190c66))))))))) (q (q (q (q (q (q (q (q (w 0x103e472886f07de 0x21a44158a811081 0x15842b3856f02ee 0x10a438d85590abe) (w 0x170c07086270f66 0x19bc33980130b7e 0x183425c8d3709e6 0x204c3f088628027)) (q (w 0x16e4298822b03c6 0x159c2b788691056 0x3fc0a0479f8ac2 0x4543e18351005a) (w 0x145c3e0830f0e7e 0x12cc25e84b7064a 0x1ca42e1866f0ce2 0x1ef43df87430eb6))) (q (q (w 0x14c421f88131832 0x1bcc151851914f6 0x218a016c6930dee 0x123c1c487f9060e) (w 0x12dc19287c1061e 0x170c3378671097a 0x30643de87430eb6 0xb4434859b088a)) (q (w 0x307c3cf86f30dee 0x1f9c3d4801310ce 0x1c943c589450f8e 0x1f5c3ee87750e5e) (w 0x1a4c36687df0faa 0x21bc1f7860d0a32 0xb6c33185f111ca 0x103c53b85cd0cce)))) (q (q (q (w 0x4e1ec8b7910e2 0x256c66f8c1f0e1d 0x4c4398cff1a56 0xf645bc8871081e) (w 0x2192009c8e507de 0x176c168402d8caa 0x138426b868481ff 0x19a413482d08283)) (q (w 0x1a3418b824705e6 0x29dc31e861f0c46 0x138426b870f0d76 0x10dc05283e10012) (w 0xf6423e8483086a 0x195443283ef0026 0xc96435865710ae 0x91c5af831510c1))) (q (q (w 0x29443d082ed128a 0x187c312859d0cce 0x21cc34486850ace 0xf8467f84e109ae) (w 0x14642148479086a 0x1c3432b885707b2 0x21042c688690812 0x21ac32a88650b2a)) (q (w 0x159c67d8860881f 0x33fc34488731206 0x14641ef84e109ae 0x199c164862c8e53) (w 0x29439483e10c76 0x103c23f8073013e 0x163442088690812 0x215c192870d0b2a))))) (q (q (q (q (w 0x21ac32a865710ca 0xc9600983ef07b2 0xb1c207c65910ad 0x3204333899f10ca) (w 0x17bc0a083e10c76 0x4c19286c10b8a 0x91a009c3ef07b2 0x188c1d8832594a2)) (q (w 0x20ac55887071956 0x137c2b3856910e6 0x159c68b43ef89c2 0x204a3a1c1f50e53) (w 0x2b9c433875b9a7a 0x21a23cfc51914f6 0xb5a3d9c81315ce 0x365443347bf8122))) (q (q (w 0x21a42b384b31806 0x5e43be47c18a32 0x2414580628fc3 0x4bc09689531ae6) (w 0x219c41586c50a2e 0x1f9c3e08c070f86 0x1e843d18725128a 0x121c2b3859b0f5a)) (q (w 0x210462e886f08ae 0x11344cc88610fc2 0x1fe4251886908aa 0x215c28c8013094e) (w 0x18e32a886b0cb2 0x18c4398c7d1a55 0x195443588c718ba 0xb1c33240638026)))) (q (q (q (w 0x1f8442047c18bda 0x1f042fc85470b26 0x2184031870d0c5a 0x128c3fc88691332) (w 0xf7c2538455089a 0x21ac00983d90a32 0x18e32c88570caa 0x218c41583a707a1)) (q (w 0x1ea42cd88e90ae2 0x3043ee8841048e 0x1a4c16b86cd012a 0x21bc2f885fd0bae) (w 0x121c3138c310cca 0x215c17c865510d6 0x196c62047c18cb2 0x195443582810f82))) (q (q (w 0x2c9a3e0c65910ae 0x171443786930ace 0x1f0431686310c66 0x1f0632a886b090e) (w 0x7dc43085671981 0x25443183791082 0xb541aa8337065e 0x93431e8621048e)) (q (w 0x2b942f385ed0cca 0xbe43e088710bf2 0x28fc43484b110e6 0x231c28c870d0b52) (w 0x1954435845d0026 0xf84270865910ae 0x219a3e0c3d900c6 0x1c3c43786c5180e)))))) (q (q (q (q (q (w 0x21ac28c856718ba 0x138451f88730caa 0x231c1ec806307c2 0x247c43147e18026) (w 0x2f243688345069e 0x1b0443786930972 0x196442b865510d6 0x6045c4884091cb)) (q (w 0x6d4430873d02ce 0x1b441c083890fbe 0x247e56a834f12c6 0x2b6c16886210bd5) (w 0xe9c1b285fd049a 0x218c17b83d107a6 0x1a4c2b7882b123e 0x3174387886f11ca))) (q (q (w 0x21c443388130ff2 0x29ec57385b3095e 0x21cc3f088690a72 0x4c4638519147e) (w 0x196442b865510d6 0x18c1f084e109c6 0x12c23e0c7c107b2 0x1a4c5bf47e185f2)) (q (w 0x31743cf886e91cb 0x204c3fc81ed00f6 0x19544358ae7095e 0x247e17c82d48f3f) (w 0xf643cf8a818962 0x196442b828b0026 0x1174031843b00b6 0x16a4540479f8f82)))) (q (q (q (w 0xb542d987e09503 0x2a043cf884103ba 0x10ec02f828b00b6 0x196442b80630f82) (w 0x18e00983d908ba 0x59c3cfc28906f9 0x21cc38f8b0310c2 0x25141e183810e16)) (q (w 0x16843d687a10eea 0xbdc32f88630416 0x182a3e0c48705b6 0x199436d85db04d2) (w 0xb5c16a86230e1e 0x29c54b84290f82 0x21a42ca88c70a32 0x138425087f9093a))) (q (q (w 0xf64009849307c2 0x297a3f0c06310ca 0x159c43386931a2a 0x31f443986c510e2) (w 0x21bc3068a3f0e1e 0x21942ca886b18ba 0x1f8442b865714bf 0x127443488c70a32)) (q (w 0x4c24983e109c2 0x1f86031886507b2 0x18c432849d0025 0x1fe43a188729503) (w 0x1b1443384a1147e 0x183446385190e1e 0x21bc2e684e110ca 0x1ca4439474398ba))))) (q (q (q (q (w 0x2c0451f88670e53 0x1eb439e81c3022a 0x12843fc81f50b42 0x1734432860d090e) (w 0x18c3a1801295ab 0x2a0443487e11082 0x343c2e486308e87 0x2443081670512)) (q (w 0x27c05288fb0382 0x195c42b807308da 0x28ec6cd4b2790d6 0x121421487c107de) (w 0x1e8439e8945164e 0x1fe40fa85a10f5a 0x21ac32b88570942 0x231c24385190e86))) (q (q (w 0x210403188650026 0x138454088690fc2 0x1d0e32f82d487df 0xdba3e0c2891332) (w 0x1a241c5830b04f6 0x110c43787510df2 0x47458784b90e36 0x2d7c2ad807500ee)) (q (w 0x21840bc88fb11a6 0x1c944a287e70f82 0x1eb43d087a30e7a 0x21cc0fa85670b42) (w 0x215c2508a3f0ff2 0x219430684870cae 0xe2e2e2814080ef 0x1d462cd89470ab5)))) (q (q (q (w 0x159c587ccff10e5 0xf7c24381790ea2 0x21ac1c5886f0972 0x135c235847300ee) (w 0x2104540886909c2 0x146400988c70fc2 0xfbc2c888670e1a 0x21823a8c06310ca)) (q (w 0x11cc23587510f82 0x18c432801307de 0x128455e8ad48ea3 0x21ac1c5886f0ea2) (w 0x11ac239886700ee 0x135c1f7870d0b22 0x4c463851909c2 0x1f84420806310ca))) (q (q (w 0xf8203bca8110d2 0x219400983d90926 0x1a22031c07700c6 0x26bc2f385cb16de) (w 0xea411d815a80ef 0xfc12383370762 0x13cc1268251022a 0x21bc2e584b90bd6)) (q (w 0x1b14360854f10ce 0x196c32380770d7a 0x215c4638ab10e0e 0x138c327886b0ca6) (w 0x124c1f084d709c2 0x1e843c581bd07b2 0x12843fc81f50b42 0x219424e88690a32))))))) (q (q (q (q (q (q (w 0x21b400984870ca2 0x1a4c366407780c6 0x179c2f885f910e2 0x193c435886f0b96) (w 0x186c1b743ef90da 0xb5a3a8c17916be 0x2a062eb87e18cc2 0x91c56ac2ed05a9)) (q (w 0x2a042f68af1164f 0x2940044b6f935e 0xc645b78b79813e 0xc2c3a88861062a) (w 0x215c1f781410d12 0x1384327886b0ca6 0xf6424983e109ae 0x1dc43985670e4a))) (q (q (w 0x1e844a287a511be 0x7d424385a10f5a 0x127443484a10ff2 0x21b432888650026) (w 0x19ba1f7c51900c6 0x1a4c25c86f30c1e 0x1b04438886710de 0x159c1f786bd0d8a)) (q (w 0x1f1c3f3807710e6 0x7d42d087a10f46 0x193c43584870a32 0x12843fc849d10d2) (w 0x21b432888650026 0xe046bc407780c6 0x1eb40dc88710eea 0x204c11e852910c6)))) (q (q (q (w 0x4cc16d82f70b42 0x78416a81e30296 0x17c030805503ba 0x2a5c21e8003000e) (w 0x1dc4208595125e 0x215c46384870a32 0x127443484a10ca6 0x219424983e109c6)) (q (w 0x4c031886d0ca2 0x176c3f0401387b2 0x1de526866480c7 0x1c3a0a5c4d70991) (w 0xb5a1f7c2d90bca 0x2ac4387865f0bca 0x1d443608b128bb7 0x78469b884110de))) (q (q (w 0x454392878b128a 0x166c5b087ad0f42 0x14642ed88730ace 0x1384243801307c6) (w 0x174436886109ae 0x219c1f7828b050e 0x21a404f801307f2 0xf6424983e1093a)) (q (w 0x294412a82d88bb7 0x21b43f0c28b0ea3 0x12042ed886b0c9e 0x1e4a2edc09f0006) (w 0x1c1c69b83810fc6 0x13840a08b8d10de 0xf8c28c83df09be 0x330443047e38026))))) (q (q (q (q (w 0x21cc572856715e6 0x151c2a4864506ae 0x18c433187e307c2 0x178c2ee824710c6) (w 0xb6416d82ed05ee 0x4c1ec8a5105aa 0x21ca3f1c86910ce 0xbdc32288631b16)) (q (w 0x17e456e866305b6 0x13fc1ec83e10a8e 0x5044374a4d8026 0x2e342b685d51627) (w 0x1c34009851910e6 0x16fc30e456d87be 0x167443785530282 0x1e443d484f11a6e))) (q (q (w 0xdb43b287670f76 0x2ac438386330702 0x138429e88710ada 0x1e244098a4d09be) (w 0xa1c436886102f2 0x10243f182790516 0x2d0c38683e30a32 0x27c00183d908de)) (q (w 0x210400984ff10ce 0x176c2c688690b2a 0x15b619887068aa7 0x21ac03083ef0025) (w 0x11d421b886d0c9e 0xfbe009809f0aa6 0x18e4204872910dd 0x18b442088690b8a)))) (q (q (q (w 0x12042ca858d0c62 0x21b421b886b08ba 0x78c29e875a8aa7 0x20ac34981b310e2) (w 0x26943e48bef0cde 0x138c69b84b90f1a 0x21bc1f0887309be 0x16fc2e2863b0c72)) (q (w 0xf8c1ec8cdd0c5a 0x11ec039886d086e 0x274420804f00ae 0x21ac1fc88670aa6) (w 0x215c32986570026 0x34aa2a9c51907de 0x159c4398cff1282 0x14644378d170ac2))) (q (q (w 0xe2c3ac45db90da 0x21a420485db0b8a 0x1c342ca858d1082 0xf642a980590902) (w 0x194c436843708ba 0x195c43583f910ce 0x154e00983ef10ae 0x21021c5c6c10715)) (q (w 0x1e842d081f514be 0xe2c4378d370f16 0x21ac00983e30a32 0x21a43fc83e109c2) (w 0x231c24e84a10926 0xfe44338553090e 0x194c32b886d10d6 0x4c1ec83ef10ae)))))) (q (q (q (q (q (w 0x159c2cd43ef88ba 0x187624e88688aa7 0x1464394c4870aa6 0x2e5c43147598f42) (w 0x78c3adc8711026 0x16e429c853b0456 0x332c3fc476589be 0x11043a08841091e)) (q (w 0x15640b3817902f6 0x21a42b385530ab6 0x117426787590eca 0x1e2c3d087750972) (w 0x1e4c39287c31056 0x34dc3c689a50fce 0x5ee00983e30a32 0x20ac439857f1a5d))) (q (q (w 0x23fc0bc8bfd1b16 0xbe44d0886310d2 0x218413c82db05ee 0x18b43338841148e) (w 0x17245398a771332 0x215c64084930c76 0x10d41ef886b0cae 0x18ec2ea8662899f)) (q (w 0x26a23c8cc810926 0x91a3ddcd370972 0x15bc41547e3849a 0xf643c884ce9283) (w 0x198a267c0130a32 0x2a0c24e887111ca 0x10a465a47918a32 0x159c24385590cc6)))) (q (q (q (w 0x12e43c888690aa6 0x1f543d0878d134a 0xf8c28c8d370f16 0xf8455888730026) (w 0x27123c8c3d9099e 0x189c2348a7708ea 0x21bc1ec87910b92 0x188c16c47918026)) (q (w 0x10242b3869691cb 0x215c4728b3910d2 0x101c32b8021004e 0x1174009851910d6) (w 0x219c3c8886f07b2 0x204c0f885da8d2f 0x176e29c853d10d2 0x1ed43b2875f061d))) (q (q (w 0x21a42e183230b1a 0x37c339866f0da2 0x3642ed88710d26 0x1a5c2e683fd0012) (w 0x1dd430683ef08ba 0x1e2c3ea87c90f26 0x2fbc41587910c66 0x34dc3c689a50972)) (q (w 0xf8c437851910ce 0xf6426783e10026 0x34dc3c587a10e52 0xf8c437851910ce) (w 0x37e2678b0f0026 0x1404191c5910e1d 0x1c3a06fc01301be 0x176e2ca80130a02))))) (q (q (q (q (w 0xa24439817b10c1 0x9c42b82d919fe 0x21ac20386570042 0x133c1f0860d0026) (w 0x219c2ca886f07b2 0x5ee06f88410bb6 0x218a34bc90110d1 0x87c0f1881315da)) (q (w 0x21c443485b915ce 0x117463e8a5f0eb2 0x1dd42ca84e109be 0x34dc3c587d50f26) (w 0x37c42085db10ce 0x21bc28c83d907c2 0x5ec2e6801307c6 0x37e2678cff10e6))) (q (q (w 0x2b9c4338c591025 0x4c1f1851914f6 0x1674243840882f7 0xc42394c5670aa6) (w 0xf0412d82a101ce 0x32741b58b0b0df2 0x159c19581790712 0x1be454383c281cf)) (q (w 0x1b9436988708623 0x1be41c083cd068a 0x19a433385f10c66 0xb62372c51905ee) (w 0x240c0108759804e 0x21841c0828906f2 0x1b9443180e70622 0x159c33580130812)))) (q (q (q (w 0x1f9c3d687250eea 0x1ca43d288df0f46 0xbdc16b43118a32 0x39c2038863004e) (w 0x1fe4430850103ea 0x11c425087c10e1e 0x1f9c188846f08d2 0x1eb43d187750e4a)) (q (w 0xfbc00985190e52 0x215c67f88730cd6 0x37c1c5886b0cae 0x39e26783d907c2) (w 0x101c23b802711c9 0x29ec24e8b3d14ee 0x215c009858d1506 0x37c1c5886b0cae))) (q (q (w 0xc461ec84cf07c2 0x77c0f08289165d 0x14012810d0a9e 0x24bc38784070d76) (w 0x39c42085950bb6 0x195c42b831110d2 0xf8406f838b10d6 0x117400983d9099e)) (q (w 0x19ac56340df87de 0x232c49b8a1681cf 0x5b40f381c110c6 0x1cc3fc82db05ee) (w 0x120446c86671056 0x2e1c2a3858d0af2 0x11642278a731082 0xf6426f88c707c2)))))))) (q (q (q (q (q (q (q (w 0x21ac1fc865310ae 0x4c06f886d0c9e 0x1a4418b868a821b 0x13c4366886f0966) (w 0x1dc43c588df1a6e 0x1c2443943118eda 0xf0c1c083930813 0xb6c17682470622)) (q (w 0x17c42ec85fd0baa 0xc461f186630cce 0x1cc1c9856f0e69 0x1144322848110e6) (w 0x20ac0b683110c66 0x8c4112884110c6 0x1634095821903c6 0x14641ef8d030a9a))) (q (q (w 0x219c329885707b2 0x21ac1fe800907f2 0x4c06f886d0c9e 0xc46438810d07de) (w 0x204c3ba87d51731 0x5ec57387930f16 0x193c43583f910ce 0x10f453988410026)) (q (w 0x21b4329885707de 0xec4383417b81be 0x20ac3238247099f 0x176e2b3856910e6) (w 0x1e843c58d371625 0x17f42ea85db0b3a 0xb6c2edc6690bb2 0x219c1f185190786)))) (q (q (q (w 0x21b4327886b07f2 0x1384086801301be 0xc641b588608dcb 0x155436086890616) (w 0x34dc278859d10de 0x1dcc3b0878b0f52 0x1b9450745558eda 0x5ec43485550786)) (q (w 0xfe443383e30a32 0x193c43583fd0012 0xfbc00980df10da 0xf641f084d709c2) (w 0xb5c23d870e8aab 0xbdc33485d90bba 0xf8c28c85da8dcb 0x193c43583f910ce))) (q (q (w 0x43400980df10da 0x1c1c32645db89c2 0x138408685db05da 0x194c42b83d907c2) (w 0x21ba2edc0df10da 0xd0c3a38729862e 0xbb41a28873048e 0x199c5d2870b0bfa)) (q (w 0x21a41c085db0cc6 0x2428c817b0aaa 0x1384271810d07fa 0x1b9443183d907c2) (w 0x194c42b864f10d6 0x4c1f780df10da 0x7bc0fb87b282f7 0x2104372886302f6))))) (q (q (q (q (w 0x4c188843d14e6 0x21ac329885707de 0x21c406f886d0c9e 0x1b04237870e82f7) (w 0x1e843c58d3710de 0x127443484870aa6 0xf8c28c83f910ce 0x21b4327886b0026)) (q (w 0x3052188c87301be 0x804431882b05ee 0x1e842d081e30416 0x31744378d370f16) (w 0x128443487f90622 0x1464243846f093a 0x219c329885707c6 0x21b4327886b07f2))) (q (q (w 0x176a188c01301be 0x1ba443483370416 0x1af432286ab1506 0xbb41798247170e) (w 0xbe43fc82f710c6 0x193c43585f90cd2 0x194c42b831102f6 0x6e22aac0df10da)) (q (w 0x40c430882b0306 0x152466083810726 0xf642cc85671736 0x4341f7800907f2) (w 0x4c1fe82f3048e 0x116c1ef887305da 0x1144539884103e6 0x1fe45c38555171a)))) (q (q (q (w 0x19a417b886305f2 0x5ec327886b0bf2 0x21b432988570622 0x46c4db410d81be) (w 0x1204409807307df 0x434434858d0a86 0x1144539884103e6 0x218c3fc8555171a)) (q (w 0x2e1c33482f705f2 0x219c188817b0bf2 0x193c42b886b07f2 0x146406f886d0ca6) (w 0x2a0a06fc01307c6 0x1022086c539197e 0x1dd41e18c9d0702 0x218410585a10f5a))) (q (q (w 0xbdc4cc87f910c6 0x231c22684a705b6 0x18ec5c38665090e 0x21a432c88570a32) (w 0x195443585f9021a 0x37c432865110da 0xc4617c82d682f7 0x188416c45558962)) (q (w 0x840138555170e 0x5ec2948403169e 0xf6435e85f9021a 0x21ac328886d0026) (w 0x219432c88570caa 0x1df4420417b81be 0xa241be81670302 0xe041c988611056)))))) (q (q (q (q (q (w 0x1eb43ba83c3193a 0x1fe4245820b0b42 0xb6c17b82f910c6 0x1cac43986690aab) (w 0x215c328886d0a32 0x176e06f88650cb2 0x14d42018021146d 0x1a4c368834f1026)) (q (w 0x4c28c838b10de 0x1954435865110da 0xf641f0817b10e2 0x219432c885705f2) (w 0x146447488e701be 0x137c2708a3f10e6 0x2194328886d07c2 0x16641ec84b1090e))) (q (q (w 0x78c1e8453581be 0x1ea437a85a10702 0x1b963eb87dd0fce 0xe042d089230de9) (w 0xd141e983cd03c6 0x199431986e50da2 0x21bc349853510c6 0x195443585190716)) (q (w 0x28fc439817b10e2 0x21b41f084df09c2 0x12c417c84870ca2 0x215c2cc83d90bb6) (w 0x14d606f88650cb2 0x2d3a372c24d0bd1 0x17942f1870f09fe 0x14d4420809505ae)))) (q (q (q (w 0xf642ed84b105f2 0x215c32a886b0026 0x166406f88650cb2 0x176e27f870e8a6b) (w 0x177416b80211566 0x21cc29a85550bb2 0xf8426f84e1147e 0x21b400983d90a32)) (q (w 0x215c32a886b0ca2 0x14d606f88650cb2 0x166468185010bb5 0x14d60bd85350026) (w 0x155631385df0e1d 0xc2edc44d0875 0x1b142ec84030cc6 0x21ac2aa83d90e1e))) (q (q (w 0x2194328886d0caa 0x2df22aac01301be 0x362c0ad88730682 0x15345d28179068a) (w 0xa241ef81f310c2 0x234443187f904f2 0xbdc17c82d9048e 0x17f42ea82db05da)) (q (w 0x9401080270036 0x100c33186671082 0x13fc2d4858f0b56 0x4c1ec85190aaa) (w 0x1954435865110da 0x5ec438865910ae 0x37c432853510d2 0x218c6a087f88aab))))) (q (q (q (q (w 0xb5c16d82f705f2 0x21bc01080270d26 0x21cc1c584031026 0x18e41f08a7b15ce) (w 0x14d443485550c76 0x21ac42b817b10e2 0x194432a865910da 0xf6400980df10ca)) (q (w 0x29c24140138a32 0x2e720bdc70d01bf 0x1a3436343d989ae 0xbcc12345358b8e) (w 0x16744a385588aab 0x157c4d384f08e17 0x18a4228843a8e6b 0xf742a747478c62))) (q (q (w 0x1f4434d454b8a96 0xdf407888ee8a9f 0x1a6e0ed81dd06f6 0x204c66588f912a5) (w 0x7dc104882b1082 0x1d960f1870d0406 0x1df638689531995 0xc043c8c35907a5)) (q (w 0xf3c68c83d08f67 0x1f463d987c197c6 0x21043e881f11025 0x1d9443181e30efa) (w 0x1af42238b608efb 0x126c2b483e3080e 0x17c5828485090e 0x45409188670012)))) (q (q (q (w 0x25c0ee81df1252 0x7f40f588131082 0x78c386877d1056 0xf3a223c76510c6) (w 0x1df61d3849b86a6 0x20aa3e8c2fb1729 0x23e442081eb0f82 0x1d9443181e30f66)) (q (w 0x12842414765888e 0x7c442081df004a 0x111c04987651026 0xdea049c1e30e1a) (w 0x4c2dd44478632 0x21a4386849f0ecb 0x25da049c1e30126 0xf3a3e0c6bd0d8a))) (q (q (w 0x148452047d7874e 0xacc38447dd8a4a 0x142c09948d9855e 0x9a412a48e5804a) (w 0xc54350868691cf 0x23e610d83d291df 0x3562480c24d05a1 0x3d41bc4923872e)) (q (w 0xabc333492986fa 0x26a622c8a76926f 0x6cc0da82b500dd 0x26de62e886e856b) (w 0x18a24e2c16d0381 0x15c0044a0f948e 0x29061008828942f 0xdea526c49908f9))))))) (q (q (q (q (q (w 0xbb44e94a5f863e 0x7450b4a878482 0x2ac622684b0942f 0xeea489c9130785) (w 0x2c3e1578ac78662 0xa52597cd210a29 0x289c3a882550482 0x1a3c621868496df)) (q (w 0x1f6e3ed848296fb 0xa1c5454b7f952e 0x2e5e04e8d04972b 0x2e661c381ff0785) (w 0x2c763188b1d0c4d 0x17b25cec12d03b5 0xfe42f74bc98842 0x300e1fc8b1097ef))) (q (q (w 0x1c14602c4590b05 0xbf46644c078e0e 0x7c01085ee982b 0x307e34986ce9833) (w 0x295a610c48719d9 0x105c2414a5787ea 0x17a261ec499171a 0x14943904c418bf2)) (q (w 0x138437447218d26 0x17a462b8c7f04ca 0x16ec2ba818e9887 0x277a648c5b718b3) (w 0x192c3844ca58146 0x32d61f9895a8c97 0x101a42fc9d710bd 0x17043384cd7882e)))) (q (q (q (w 0x336630186628b83 0x337631484510c61 0x338638784f9173d 0x1f603e80870fed) (w 0x1f442380790ffd 0x218c47f884080fb 0x504670868491ff 0x5ac4184ce18d76)) (q (w 0x1672676c877108e 0x9ac3744cfb8ae2 0x341631e86289a07 0xcbc1238d15850a) (w 0x3e4375890f1572 0x1aec3428ce10d0e 0x16ec0ce858899c3 0x2840ef4d198b6a))) (q (q (w 0x24a40044d2f824e 0xb54168801f00ae 0x356613e8d4186fa 0x2ad616a8ab505a1) (w 0x10262b0856f0811 0x132a516c5951459 0x139435a44cb89b2 0x35d63848d738e0a)) (q (w 0x2ad26bcc27d048d 0x2be44834d8185da 0x61c0f049078d0e 0x26c5214d958246) (w 0xb5c13f8a429b37 0x1b42521c2ed05a2 0xcbc1b14ce599ca 0x31142014d9d84ca))))) (q (q (q (w 0x36862e285ee9b3f 0xde26d1c5c50bd1 0x9941684da5866e 0x35cc64f4da784d6) (w 0x2f6a6b9c3a30c82 0xe8c4f24bdb842a 0x36ae26c84c89b53 0x2a1a530ca610d69)) (q (w 0x19043144dad8c8e 0xdf26d8c2811b5f 0x36926d9c27d149e 0x29843594da5865e) (w 0x159c2b4883e94c3 0x163c10c81de9b6b 0x36e655086689b6f 0x20aa6ddc6bf0e1d))) (q (q (w 0x18e43324dbd8ad2 0x28413282549b7f 0x1c3a6e0c2d505a2 0x115c0dd4dc38d86) (w 0x2e726e2c5790b72 0xb5a5cec593030e 0xe841234dc784ca 0x164c4fe81e09b93)) (w 0x372e2b3887293fb 0x370a52fca0114bd 0x122c4044dcd8b26 0xdcf913e)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289410566),(9,217),(21,693282995252667918627511648273),(22,1687655),(33,15717843616063284513447942),(37,32039633624114613744893979),(49,9113741038133316018318),(59,1044931882318667918),(62,927828394320977935),(73,135803578753057),(110,874013476313142822083619954714),(111,8191291231262276444319),(115,124807925784691),(126,386576056749472643801173466243810168381466),(127,9113741038131101425834),(134,1121525515402617049),(146,118207768879242),(149,1013431976714731680),(158,37782510927659966457446429),(160,1108019114164297941),(165,119311374639250),(189,9113628434947754025119),(198,102265185861787),(199,123709286916303),(202,1108019662846050418),(215,121508719665298),(287,222104838832168),(335,37782510927659965920575517),(346,544755278406032920444406988938),(371,1918682085339255078928),(392,96218408689806),(401,16510542031),(402,810744151738237070),(404,136343804387353),(405,114859759342597481028821024),(419,11806208973589042167833),(453,1094503917571219669),(491,74357129233564152257699975),(492,119311374639255),(503,26599578080260235488075790),(516,129754989305885),(519,1425487),(533,3099408829990284967942),(535,1108012515953549478),(547,1094478076094660755),(549,128452353245149422426865676),(589,869298094323531929),(613,133055739748498),(615,1139544860908757149),(618,1058448728716075162),(660,136903762043084),(661,9076798001594171072659),(666,614092919657974896442769817778),(677,1117015867454570648),(679,7626493056676983223126425174900808),(681,1585335794821431376),(682,98967926202540),(693,8744693553474032943246),(694,1139544860908757171),(706,138553499295900),(707,1108019114164330709),(736,13651113095330943262770),(749,114912791191690),(761,36573880323514957748928556),(762,1053937981860438171),(778,8458680984928513353354066013159506),(782,14027448416),(805,1139531665762648237),(842,13872496542212319518776),(843,106393737231291230867890256),(845,8191201148272062488730),(882,9076843046387410395305),(901,3579082729849386254368),(904,213856219643910),(905,69521425946094037854437510),(906,216055242899462),(907,213308745809960),(908,3099395317540793450536),(909,222652312666118),(910,113809252556943),(911,37782510891631169639940128),(912,309521584070576447955929595929),(913,3514655),(914,3547451),(915,4612172457770182328380),(916,99517816004722),(917,139103993397456),(919,3547417),(920,3416349),(921,3547421),(922,3247018815225405685786),(925,9187586568370538348697),(926,3547423),(927,218256548134952),(928,32039633624114613744893962),(929,1067468022397354126),(930,9335174032860487762098),(931,1058470171071824010),(932,8191142586633432547467),(934,3350823),(935,32038452888361113923944458),(936,1035924132972314758),(937,3350827),(938,3383599),(939,3547439),(940,896312544523829383),(941,96723216019005593642033184),(942,1801471740275482642),(943,3350835),(944,3383611),(945,3416379),(946,123709957996704),(948,1418702609883955260),(949,136355079839911),(954,3547457),(955,222656742391880),(956,3210107309380807507974),(957,1090000867430719627),(958,869294244623523993),(959,224306009833544),(960,3579064712148986077210),(961,1139544861915447469),(962,129206576324753),(964,3579060201952221806617),(965,3383639),(967,1544788004676763680),(968,869291496448458905),(970,2842945),(971,2842911),(973,3514715),(975,1058449279075868826),(980,3514721),(981,1094503917571096746),(983,76171477274750968546287816),(984,76171477274750968546296008),(985,869287647553724561),(987,3874275662226906251304),(989,4243165516503265624090),(991,792729752825897095),(992,135805190013017),(993,114860719424487788795879453),(994,11806208973589243494429),(995,3383667),(996,3416435),(997,3449203),(1000,869289846577012881),(1001,121509995192496),(1003,869295895300276381),(1004,36574286084320138245832736),(1005,70730351734181270345859210),(1006,135796196319257),(1008,8671005638774582501510),(1009,1040430481714544807),(1011,3416445),(1012,1562766664964194318),(1016,3039553),(1068,113262583988288),(1070,1121524965713494062),(1071,1067482318867431600),(1123,14832836817),(1124,999912930287362190),(1125,3383583),(1126,2629919),(1127,9150621011629736509529),(1128,1062978719843991756),(1129,1288061931168718870),(1130,708176662734954054389416337430),(1131,8670969627573977489550),(1132,139102986313901),(1133,11879637135),(1134,19647110820264355939139598),(1135,3449209),(1136,3088705),(1137,1094503917638443206),(1138,1112498519569260690),(1139,128108541042822),(1140,12986944725439260139551),(1141,83022926962826),(1142,2892063),(1143,9187586567821520756917),(1144,134702725243034),(1145,16712015974),(1146,1058448728514674830),(1147,8191075032089131901070),(1148,869295894964723857),(1149,1288061931168718862),(1150,10551974495063806042126),(1151,1008911880251637793),(1152,1040428282691272873),(1153,1094477525801844870),(1154,106114953126060),(1155,76171477328801312108126386),(1156,109962371203209),(1157,74357129256082150528786582),(1158,129204361732235),(1159,102266997989522),(1160,139104596893867),(1161,19647258443765338347929626),(1162,68010268576974317802381454),(1163,139103993348298),(1164,19647258394216945615552526),(1165,869296444452176025),(1166,8302034746649273958553),(1167,96218677125262),(1168,842269349062525062),(1169,106115557187752),(1170,1013431976446255264),(1171,15503966423),(1172,103366643761299),(1173,8191286710067912761498),(1174,716152614698442886),(1175,87420771614766),(1176,1292586425543950368),(1177,16712015951),(1178,2892097),(1179,129756332269741),(1180,106115221495968),(1181,1013431976446206112),(1182,1139516821281800360),(1183,3121473),(1184,10470006877),(1185,102814874558598),(1186,3383643),(1187,2892123),(1188,1562782060006162458),(1189,1292566082363932698),(1190,1585390220311396384),(1191,3121499),(1192,29319845686888028388589600),(1193,87421711769734),(1194,1139534415280070816),(1195,1040449725382910154),(1196,1139534414675976345),(1197,139103322218696),(1198,1139531664957218976),(1199,106115288629401),(1200,8302034753246746378393),(1201,36574286084320138514333728),(1202,1414228693312036890),(1203,963857192078991494),(1204,3449175),(1205,2810143),(1206,26599578080260235488083990),(1207,3088727),(1208,869298093920985248),(1209,1139516820342284448),(1210,136353803935833),(1211,136354475982937),(1212,2892119),(1213,8191286701821508403339),(1214,869298644482203801),(1215,106114953126063),(1216,932341891634380959),(1217,569517707961641409315949715604),(1218,8191075032088930623635),(1219,8191196629828960985235),(1220,1139547611231617208),(1221,67101286662871968906264634),(1222,869297544769192109),(1223,1139516821147631770),(1224,103366643826827),(1225,102815008776326),(1226,29319845722916825407553568),(1227,1058448728581857446),(1228,1062978718233223343),(1229,932341340804694166),(1230,106115490054319),(1231,1094504467595583658),(1232,16510623951),(1233,123709890895996),(1234,3416411),(1235,2842967),(1236,9150621009984228008136),(1237,1135044010932404326),(1238,1139547611231748312),(1239,1108012515215138985),(1240,106115489964192),(1241,139101174341792),(1242,68009899709672679297040544),(1243,15503966322),(1244,66801121396443998319747208),(1245,126457662914590),(1246,128656686170142),(1247,1134992872366907451),(1248,8929061886975671803965),(1249,113262583087151),(1250,1288047087694618638),(1251,1121524414145609758),(1252,121508115734677),(1253,126458200178774),(1254,116560246309013),(1255,842269899086741643),(1256,932347939015483531),(1257,1117022465396441256),(1258,8486340030308973068315),(1259,14564270256),(1260,12953485489),(1261,1135030261869445213),(1262,129206173802669),(1263,8523395675534191083655),(1264,136351858401432),(1265,11806208971939372072977),(1266,1089974476467503274),(1267,6494024117452704669832),(1268,1135037413930442924),(1269,1135035764528513196),(1270,9298212957179056849065),(1271,9335169520462418518216),(1272,76171477274750966398550184),(1273,8191322730068637335705),(1274,136352328261805),(1275,7084382987553988771984),(1276,37783211921949166198521888),(1277,9298010295746184970396),(1278,7932816108707785031814),(1279,118208171532426),(1280,102816753819802),(1281,16712130646),(1282,98967926169768),(1283,1855518784631537696),(1284,8633918497494601515146),(1285,869296994677686418),(1286,1918659564040838266886),(1287,1121532112740901034),(1288,1117028512710705267),(1289,977380085656101010),(1290,977373487780929670),(1291,85222285787279),(1292,16577650802),(1293,16576823382),(1294,117657945956491),(1295,67103278911232480233242763),(1296,135803042070695),(1297,8191291231259122057351),(1298,13651153631026661179442),(1299,8633913992245169733770),(1300,9298028310144627318940),(1301,14228791503),(1302,932333094467453063),(1303,129207784136843),(1304,129207784038539),(1305,1589837195895308344),(1306,139103993348266),(1307,896313094615187591),(1308,9335115473968086614172),(1309,1058448728581857422),(1310,849303339624973870246088081440),(1311,139104597401820),(1312,5829873742162616893457),(1313,788225053687013522),(1314,999893136259145867),(1315,16712130787),(1316,1117027414004408500),(1317,139104060407989),(1318,999912930287362246),(1319,103915594293390),(1320,96218677321870),(1321,1035924132972388494),(1322,9335169527061367455956),(1323,999912930219769991),(1324,134706416214162),(1325,87421443301514),(1326,129757875929289),(1327,8929070911222122234002),(1328,9150688575525389566132),(1329,8302034738400118128790),(1330,9298086821201158496334),(1331,123709823844559),(1332,1139544860908855483),(1333,1108012517094449353),(1334,932336942758183047),(1335,7084252354570109820987),(1336,121510599164104),(1337,936862535503962271),(1338,999917328669425865),(1339,1117022465396703432),(1340,134704738697416),(1341,123709622509772),(1342,7084401006900703273116),(1343,74357129229056150690971783),(1344,8597223194671170576526),(1345,136904298930380),(1346,119311240364231),(1347,1117022465396433069),(1348,8929066403223441719442),(1349,1089973925570625682),(1350,121510196502728),(1351,76171514222288910174322900),(1352,13872496542762007986201),(1353,9187586552975295127721),(1354,557140120957332356184436490374),(1355,932356186829086879),(1356,123708951314630),(1357,106115020226720),(1358,101716906614956),(1359,9150454358654194024600),(1360,15101231313),(1361,8191075032088930558091),(1362,1013431976446238880),(1363,74961702850856956909060248),(1364,1013426478418329745),(1365,869297544030929050),(1366,1013431976714641568),(1367,139104060407869),(1368,8265082710607321956496),(1369,977398780709625990),(1370,792729753094414482),(1371,1013412731167121555),(1372,1121531563521802409),(1373,79167991570447),(1374,95667175546895),(1375,1135043461982658740),(1376,1292586425544015904),(1377,29319845722898681519357974),(1378,10551929440923711389721),(1379,9298023808193931870364),(1380,3394534208372723671062),(1381,16577749207),(1382,1139544860908822701),(1383,130304812941480),(1384,11806479192865420607517),(1385,15101206544),(1386,96218878656654),(1387,1135035764528881872),(1388,122606217748563),(1389,129757942915241),(1390,136904701509808),(1391,1544788004408262688),(1392,29319698144468883111936022),(1393,869297544769020057),(1394,1121530463204991160),(1395,123709622419609),(1396,13960085609),(1397,13959503921),(1398,931027631282565655659077173273),(1399,12765628834749975093277),(1400,8523206506205483950226),(1401,134702725243050),(1402,29319698112917294823981078),(1403,29319698112917294823981070),(1404,1108019114164265138),(1405,10551803340134145040406),(1406,139104127189160),(1407,5756068777307792465944),(1408,1040449725517127830),(1409,1558314197057093658),(1410,999913480378343563),(1411,105559626096671),(1412,1562802403186245664),(1413,3579082729849385910298),(1414,4280162592940008030282),(1415,9298023808193931911324),(1416,9076838540037124898950),(1417,1108009767711449202),(1418,5866758253904959512718),(1419,26599578134303431016497166),(1420,9076838540035916923015),(1421,1139516820946157725),(1422,8670987639222433071242),(1423,309517654212968340240143351840),(1424,1585381974309830688),(1425,9187586568372015005905),(1426,1589839395724034140),(1427,810744151604002958),(1428,1121531563521540265),(1429,8966176068551625236614),(1430,1058459725509836934),(1431,609139647531816538974129930386),(1432,999886538786586657),(1433,609136020754362200886062203080),(1434,999913480378728583),(1435,8634076139976448901318),(1436,123708951314567),(1437,1013416031648415897),(1438,69521425946094587946287304),(1439,1589788262728417294),(1440,29319845686869884500393998),(1441,569519823360496332880223518854),(1442,1121520017039089872),(1443,1067476821644869837),(1444,1121523315976634537),(1445,1121498023584923801),(1446,609136625549358436973670891719),(1447,74357498236005668575887560),(1448,9076838540037728813191),(1449,136905574113496),(1450,69521425946094587946270795),(1451,1139547611231781084),(1452,71032878404550149388493005),(1453,581901340000791320328681414856),(1454,1711502556964552764),(1455,1558296053571608607),(1456,29319845722928921377816598),(1457,76171477315286115515269330),(1458,1013428677173059743),(1459,837766849148313738),(1460,136904835498156),(1461,1139544861982859477),(1462,1139544312227045589),(1463,70730646787495460602986630),(1464,106114953126056),(1465,1062977068361744552),(1466,12081045649),(1467,1013431976244936864),(1468,113811198722191),(1469,869297544366366874),(1470,9076892583233458749586),(1471,579423041406390436031898960010),(1472,98416425255046),(1473,74357461301979627019452623),(1474,1418702609883824188),(1475,136905037242576),(1476,10551893412126692425745),(1477,968361341395058830),(1478,1135035764528775372),(1479,563009332015751197),(1480,1121529913381945557),(1481,67103500276667713489895563),(1482,8929066401023344656523),(1483,8191286722712296480907),(1484,11806208973588706598929),(1485,616563959642325039907743432736),(1486,968376734960574611),(1487,9076897096180008927444),(1488,1013431975707648145),(1489,1053937981860438159),(1490,71334297747781722267123744),(1491,1108019665060642899),(1492,1108019665059864627),(1493,837755303000883335),(1494,10551929440923711414297),(1495,9298280538115193675984),(1496,1139540462862344379),(1497,1121529913382019285),(1498,128108608258220),(1499,1711498158918238300),(1500,563013730599133213),(1501,36574249208858482286215193),(1502,136902151184556),(1503,157786093273114),(1504,14020462341507164897340),(1505,569519521350406864456052703371),(1506,4746653366775841286068112920764616),(1507,579425459811504063240736440520),(1508,9076838535089524097190),(1509,1139544860908806301),(1510,37783396492972693918031889),(1511,87420973490319),(1512,36573216146123571549315086),(1513,1139539913509290188),(1514,4021867635813772754988),(1515,4021867635813772755005),(1516,916178996508921049908308009042),(1517,8191070525190499868807),(1518,4381495706021261461097490666356870),(1519,10551929440373620023313),(1520,86748101947868244244430873),(1521,106115557032093),(1522,869298643810885777),(1523,106115422855328),(1524,103916265373864),(1525,75264709109550704324362440),(1526,9076798002144061079635),(1527,1558314196050108445),(1528,1139545411738632373),(1529,3039579),(1530,74357129229057799958421639),(1531,9076838540038266020006),(1532,1062978719844114637),(1533,1062978719844114638),(1534,3579064702804949336093),(1535,1558304301116964943),(1536,12986944727638820380743),(1537,74357461319993475235954822),(1538,1067476271821914268),(1539,9335151502765642449052),(1540,139103053611165),(1541,1139540461520126109),(1542,1139540462862213293),(1543,1139544861982498973),(1544,9335169527061367455961),(1545,11806353092076122865689),(1546,106115422945453),(1547,8929264585249633525961),(1548,1108012517093924999),(1549,1783485382936592428),(1550,127008761372873),(1551,13872514559911175979064),(1552,999912926259847243),(1553,106115489857681),(1554,9187573052624927908041),(1555,1094503917571203273),(1556,15839338695),(1557,15839338672),(1558,14905532197248960987176),(1559,127557309046929),(1560,1094504467595583690),(1561,1139544311555875029),(1562,14905514182850183069740),(1563,9334921797192064958609),(1564,139103993143495),(1565,37783211944482009621430304),(1566,76170960711861064498225294),(1567,134702188298408),(1568,1121531562649469094),(1569,75264709114057053536166062),(1570,1108012517094400166),(1571,1139516821147566234),(1572,9113795087927726661802),(1573,8966180598543021744334),(1574,29319845686869884500394006),(1575,139103993274569),(1576,101716906573991),(1577,846779545692643467),(1578,1058449279075721355),(1579,9076843046387410387112),(1580,68010268703105896915665053),(1581,12618090917005236035663),(1582,16309346526),(1583,1058449279075852442),(1584,1058452027854921882),(1585,123709823836320),(1586,1135035764461666505),(1587,9335110970919423123616),(1588,76473487373217246190600393),(1589,9334989360532122361902),(1590,534854176828936409132123234440),(1591,1139514622124433576),(1592,139100906021032),(1593,106115221422225),(1594,1589839395187032124),(1595,37782916796570231252451357),(1596,139104597278925),(1597,1121531563521540185),(1598,16711999710),(1599,75264709114057053536190638),(1600,129207784562893),(1601,136904835760332),(1602,9187586561224451154121),(1603,136903761952921),(1604,1135041812513849523),(1605,1121502421899804825),(1606,9298280542513240187096),(1607,9298280544713001599177),(1608,8302034751047723122845),(1609,1139539913106604205),(1610,1121498024121827481),(1611,9187586561773535764633),(1612,1121523315976634542),(1613,11806479192865622130720),(1614,11806479192865622065184),(1615,1139539913106481325),(1616,1139547609687875765),(1617,76171514222288909100523721),(1618,8523395675534191222919),(1619,1135041812513849533),(1620,1139540462862180509),(1621,1139539913106366621),(1622,9187586561773535633577),(1623,9335174032859950940329),(1624,1139547611365474472),(1625,7084346957107501006992),(1626,9335092956520846581959),(1627,1139539913912099028),(1628,139100905865373),(1629,37782510927659966658904096),(1630,15570698321),(1631,1058473470882119885),(1632,616563959642325039907743424544),(1633,9187586567820447015093),(1634,53199119357155448965939336),(1635,139104597016749),(1636,869297544769175725),(1637,8191286701271618371729),(1638,9076843046387410723023),(1639,8191286701821508403345),(1640,69521425959608685430431946),(1641,1058462474557808840),(1642,900817241917956230),(1643,1049465171377447046),(1644,136905037054153),(1645,8191291231262544846987),(1646,129207784546474),(1647,9335169523212271427798),(1648,1121530463943221474),(1649,14020088512500852293692),(1650,36574286124867380446691360),(1651,139101174472872),(1652,1008927826257715356),(1653,4206114382025037512722),(1654,7600896314770914394139),(1655,1121531013698519208),(1656,121510599155912),(1657,9187586567821520969938),(1658,1135035764528775371),(1659,1121523315238363341),(1660,8670969628123868012742),(1661,12987070831177165439005),(1662,102266997989527),(1663,139103993274572),(1664,127557308981417),(1665,9187586568371679142057),(1666,129207784284330),(1667,9298276040561604960416),(1668,114362162716832),(1669,869298093987979421),(1670,129757875806377),(1671,1094477525197996179),(1672,3394534208372656488462),(1673,5132061245554157059709219137339530),(1674,129207784399021),(1675,2332739578539458082275106189066272),(1676,623989790068512244248981635227),(1677,12987052816778589241376),(1678,9187586561224450883752),(1679,1121523315976290472),(1680,133055471313042),(1681,1040450275608486035),(1682,1040449725315375251),(1683,134702590951592),(1684,1666466560019677234),(1685,1139547061408727245),(1686,1121523315305160857),(1687,8191142586633432539271),(1688,8966086009753687195827),(1689,869298644012302493),(1690,1540294300385599510),(1691,1540294300385599558),(1692,309521584070535900715876286496),(1693,8965964399367460831366),(1694,34759864332708323501744142),(1695,3394592767815082098710),(1696,846779546095444138),(1697,9335052419725281321161),(1698,9335174032858675609781),(1699,1139547609687883957),(1700,134705007132872),(1701,1139544311153000629),(1702,1139544312226742453),(1703,1044956623813607624),(1704,1139547610828775609),(1705,1121520016837714127),(1706,9187586561773535764649),(1707,9335174018565091754189),(1708,846779546095444141),(1709,1135041812513890484),(1710,623997044508990752148120076468),(1711,106114953126033),(1712,8191286701821508370577),(1713,12081004585),(1714,1558296054108479517),(1715,1108019663920054386),(1716,103916398977117),(1717,88521356574736),(1718,1687659),(1719,1917134),(1720,1687599),(1721,76473708765686170228523181),(1722,9335169527061367193780),(1723,9076743938051771670645),(1724,842272098110234792),(1725,1058448728715903115),(1726,725166957691379728),(1727,716155363745603673),(1728,788225053955416210),(1729,851283145454321821),(1730,103916399558813),(1731,11806479223652350337056),(1732,1747432393037717551),(1733,37781330205425513064038426),(1734,129205167022126),(1735,222653185220614),(1736,123709890822301),(1737,8302034751047790559389),(1738,8191196629278802469006),(1739,102816485294234),(1740,15200409883151264120861),(1741,96217938935951),(1742,1116998273120755879),(1743,609136323133382044985236701318),(1744,9076892588182670459046),(1745,9076892588182737838246),(1746,102816753819818),(1747,101716571013289),(1748,9335142475223274987690),(1749,121510397894802),(1750,1139547060603052205),(1751,1139539913509019818),(1752,1139539913509036205),(1753,842269349196808334),(1754,138548934877277),(1755,1013397337601654926),(1756,127558450053296),(1757,16711925975),(1758,10469777501),(1759,139103993397424),(1760,8486335536606225973407),(1761,16309272791),(1762,68010268631032906560807060),(1763,833262699832221838),(1764,851283145991192733),(1765,16912228445),(1766,16309215391),(1767,9150512881256066981969)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2536394,get4 s2536394 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2536394 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xdf2532ca651139 0x37460c481dd00b2 0x2a962db8aa50b11 0x1c126e9c26b1409) (w 0x1aec3874dd58d3a 0x1e3e3c78d349baf 0x1c26ecc3e910d5 0x376e06680d508ae)) (q (w 0x284e0b18a1302b5 0xb5a6eec2890e8d 0x1a3c4374ddf92fe 0x378e14486309bc3) (w 0x2e9a29ac6c10a69 0x172c2f54ba78d22 0x369c1234de58d82 0xe5462883d29bcf))) (q (q (w 0xf6c1ee858898a3 0x276e6da89da9bd3 0xb426f5cde91559 0xf4a628c39718a2) (w 0xc644374ded86b6 0x37c62c5870e9bdf 0x1a2414486c10b8d 0x111c07b89290d1a)) (q (w 0x37d6360886e9be7 0x37de168828913d5 0x1a1c34686c31b55 0x37ee2c584c89bf3) (w 0x30646fec25105ad 0x380612587be9bff 0xb3a701c08b0011 0xb3e178824b0122)))) (q (q (q (w 0xb5a554c4a51551 0x91a702c01d0046 0xbb41234e07855a 0x160a705c2f31c13) (w 0x1394604845312b6 0xab438489111c1b 0xacc6ac4e0f8552 0xa046824e11856e)) (q (w 0x38561ef84b09c27 0xa5270bc26b0cc9 0x369c70cc2d700b2 0x386e13582650482) (w 0xf3270ec03702b9 0x2a846324e1f8736 0x2fc451f4e2187ba 0x38343844bf18c72))) (q (q (w 0x17e43324e0d8e0a 0x1aac1cf87049c47 0x389e55085b49c4b 0x1c0a714c6390e09) (w 0x10b42ae4e2b8cb6 0x38be25683e09c5b 0x38c6210841511c5 0x1322719c6010bd1)) (q (w 0x315a71ac403000a 0x1418d4e3784c6 0x1a1c07c831a9c73 0x17ec1f04e3b8d0a) (w 0x9440044e3d8c76 0x39060028b109c7f 0x239a721c5610e11 0x12e469f4e45800a))))) (q (q (q (q (w 0x21c429188129a7f 0x147c291881c9c8f 0x209429088b29c93 0x149440d4e499c92) (w 0x206e72488a91146 0x22a640c85211129 0xb42567cacf0ccd 0x1ba725c2d700b2)) (q (w 0x6ec384805108b6 0x2b9c49d4e4d836a 0x138442f4e4f87b6 0x217e37689eb0dd2) (w 0x3946137826905ad 0x232261ec3db1879 0x27aa729c3db087a 0x26c4e74e558c0a))) (q (q (w 0x3966189837a9caf 0x1f8c2e34e5b830e 0x397e4bb859c9cbb 0x39861328a01048d) (w 0xdec1be82871701 0x1d4e3a987869cc7 0x20aa3c3c28915e5 0x1ab41f04e6582d6)) (q (w 0x21ba734c6031ccf 0x149c0c74e6b933e 0x29ec2dd4e6d8b72 0x39c600b803e9cdf) (w 0xf82739c10902c9 0x238c4374e758d5e 0xe1c10189509cef 0x321c1ab8e7292a3)))) (q (q (q (w 0x39ee1ef85489cf3 0x287421e8e7d87b6 0xf6627e83d89cff 0x3332265c0f70995) (w 0x1af46424ccd8d8a 0x1df6111877c990b 0x3292740c22d0f65 0x16445c14ca58b2a)) (q (w 0x31ae32c8c6a9707 0x29d2665c5951995 0x126466c4a758b22 0x2f6e0938bda9d07) (w 0xf5a742c28115a9 0x7945d643d78b22 0x350e20d8d42975b 0x35ca5cbc595172d))) (q (q (w 0x80c14f4d73848a 0x39561208e54853f 0x31fa5adc58d16b5 0x16545bf4c7f8d7a) (w 0x4c4002813496ff 0x4d63628b828263 0x2fda477c6bb11dd 0xc646f94b838d8a)) (q (w 0x2e560038b9497ef 0x31a2601c6c51805 0x29c5bf4c6987b6 0x29fe2c88a7e96ff) (w 0x4c206ec17101b9 0x17226f9c21b045a 0x3322743c5e10d02 0x17c21e4e8993c2)))))) (q (q (q (q (q (w 0x2be435c86869d17 0x2fd600e8bf48d73 0x21ca746c2f91b71 0x293c1234e8f8d26) (w 0x24562c789149d23 0x238c36085c51699 0x3a4e22a84b0969b 0x1c3a74ace51048d)) (q (w 0xc5d54e978b2a 0x3a664f083cc9757 0x177601385dd11cd 0x202a74dc7a90b39) (w 0xa5274ec8a10916 0x188c0308e9f855a 0xb447258e9e9d43 0x39ee73d84b09d3f))) (q (q (w 0x394e5bf8e53080d 0x1cd2751c0610e25 0x1cd624083e30852 0x2ad2752c1fd105d) (w 0x163c5314ea780ba 0xb5402e81d694c7 0x253c6714ea98136 0x3ab62c38b9e9d57)) (q (w 0x18a43138061051d 0x30c40308b669d5f 0x84458d4b67933e 0x1f5e10887d69637) (w 0x1de2758c0a314ad 0xcfc37443e787ce 0x3ace04f80088ef3 0x338a75ac0a51445)))) (q (q (q (w 0x367c2f74eb7871a 0x3ae6216855e9b3f 0x101275dcbf11125 0xa246a04ebd87ba) (w 0x3b06077818a9d7f 0x2672761c28105a1 0x253c37b4ec58702 0x127411b494f97de)) (q (w 0x116c0384ec78942 0x3b2e04c80d09d93 0x3b3616b876b0905 0x2aa767c05706f9) (w 0x11b43134ed180ae 0x3bc1bd4ed38cce 0x3b5e31c8bb09dab 0x1c2276cc6210cc9))) (q (q (w 0x29846634edb8c8e 0x15e453d4edd8c8e 0x5b42b78bba9dbf 0x33261748cc89777) (w 0x1212770c4db0d6d 0x21c251bc0a5146e 0x3b964378ee38d26 0x24a41be805f0315)) (q (w 0x3ba672388669dcf 0x3342775c58b1b75 0x28da668c58d0b66 0x16344324a378e1a) (w 0x3bbe75f886c9ddb 0xb625aecb5d0dd5 0x148c69a4ef18122 0x171c1ff85ec9de7))))) (q (q (q (q (w 0x107420d86ec9deb 0x3be651888f49def 0x2e9e2ad8ba70ded 0x240277dcec70cd1) (w 0x1b0c1914efd85de 0x356e6ad86ec9dff 0xd6c35e860115ca 0x16dc13689b89e03)) (q (w 0x3bf2781c23107a6 0x8c41e94efd8512 0x2b92783c3591e0b 0x36946f34f0986b6) (w 0x3c2e1cf837a9bcf 0x17e463f8c431509 0x310e6918008950b 0x3b3263fc3610dd5))) (q (q (w 0x2b343834ecd814e 0x3c3613e8928959b 0x199433486450961 0x3c4618183cc9e1f) (w 0x3c4e32b8653116d 0x215c78ac65310d9 0x267438286391e2f 0xf3417e8f111962)) (q (w 0x2dba78ccce71e23 0xf413b8257014e 0x146df8f0f046e 0x63407d403d800e) (w 0x135c01e821b1be6 0x16cc64383e109c6 0x1bf432286ef13ae 0x1af43328669063a)))) (q (q (q (w 0xebc1cd86bb0d7e 0x3c443028ded0752 0x2b6a01ecf190606 0xf437482578dfa) (w 0xf678c8f110c0a 0x9de35d869d0dd1 0x95c37785451e1d 0xc0c3028ded046e)) (q (w 0x2b6e78883af1e32 0x199437e8c870ddd 0x8dc56d86690926 0xc0c7888ded075e) (w 0x121256dcf190c0a 0x64405181e111ca 0x1c4a5b7c5950012 0x16545b78003013a))) (q (q (w 0x11b473f81e096df 0x16545b7843d00be 0x1ba478486ef0d7e 0x19a424986650dfa) (w 0xf46df83af0736 0x18146f68adb042e 0xf678c83031e22 0x95c37789d71e1d)) (q (w 0x18141818f11007a 0x95c788403d9e32 0x1e2212bcf190c0a 0x3bec453889b07d2) (w 0x1ba478486bf116e 0x20e4410816b04ae 0xebc1cd88af10fa 0x86c420822d1b7e))))))) (q (q (q (q (q (q (w 0xc0c3028ded007a 0x226256dcf111e32 0x37ce3278b6f8ca2 0x37ca73fc64f10f5) (w 0x8b41d78f091df6 0x18146f6803d0436 0x2b6c7888f190606 0x16cc377403d84ae)) (q (w 0xf433286690dfa 0x3c6418186051bda 0x95e6a8803d9e22 0xde22d9c42d1591) (w 0xe6c3824adb8736 0x37ce5de803c9aa3 0x2477dc2551c95 0x19943708cc69e13))) (q (q (w 0x37cc1d682fd007a 0x7f43f9403d84ae 0x14403742578402 0xb526f9c1bb036a) (w 0x3c3e001801f052a 0x3c460b881791051 0x219a78cc16d1059 0x210478dc8130236)) (q (w 0x7b40f888029e3b 0x3c8625086689e3f 0x36ba791c21b07a1 0x13843584daf850a) (w 0x6c403585808d63 0x1e446e4f25836a 0x1a4463d4f2785c2 0x3ca637b859d18f7)))) (q (q (q (w 0x3cae20f80bd007d 0x1964796c6531135 0x3cc62bc8ae69e5f 0xf42799c0070635) (w 0x15bc4a74f3585ea 0x25448f494f8726 0x3ce636089a09e6f 0x157279dc2191239)) (q (w 0x92c16b49499292 0x5e403c81c09e7b 0x163c10f81dc9e7f 0x28409381d69e83) (w 0x3d161a78c129e87 0x91a7a3c2b71a81 0x2d427a4c2eb05e2 0x60c0044b5184a2))) (q (q (w 0x3d362148b5e9e97 0x7727a7c0670361 0xa2c16a4f51812a 0x273a7aaca311ea7) (w 0x30646cf49cf8116 0x3d660528a269eaf 0x2f52551c17f1545 0x1344220840d0542)) (q (w 0x156c2cf859d0df2 0x1d843cd87a90fca 0x362c1b689490ece 0x7dc1c4856702f2) (w 0x2b962fc8ae489a3 0x38ca7adc5430dd5 0x3d762e28e33849a 0x199a39fc73f1835))))) (q (q (q (q (w 0xab44f54c1b9c7a 0x12bc3334f5f9c46 0x18ec21a862c9ec3 0x163424f85ba9ec7) (w 0x16dc2ba8aa89ecb 0x2e845738f678b76 0x127410c85ba9ed3 0x5f40eb4f6b8b2a)) (q (w 0x2be42644f6d8246 0x15842da4f6f8d1e 0x9e416d82d49ee3 0x1be430b855c9ee7) (w 0x3dd65d98aa08c2f 0x2e9e3f389a5174d 0x24027bbc07305ad 0x19444534f799c32))) (q (q (w 0x1a841aa86ea9ef7 0x3dfe20984029efb 0x31327c0c2db0785 0x26727c1c1790ace) (w 0x36fa7c2c331065e 0x30ac6044f878bfa 0x19a27c4c6470e12 0x16da7c5c425083e)) (q (w 0x6450a4f8d95ce 0xcdc19e815f02b6 0x3e463cb8aee9f1f 0x35927c9c01f11cd) (w 0x193c4524f958ad2 0xd7c30286ee9f2f 0x3e6e64386ec9f33 0x16da7cec6031b71)))) (q (q (q (w 0x25427cfc12b0a72 0x14ec55449518ad2 0x1c1a7d0c5b70b72 0xd4c59d4fa38d3a) (w 0x9cc6df8e1a9677 0x2c8659086669f4b 0x34723c8c2170f21 0x32045424fa78b8a)) (q (w 0xf82542c5c511c6 0x3ea633389d708b2 0x3c82542c6bd1509 0x16344924fab860e) (w 0x3eb61aa83ce924b 0x16ea7d7c9451605 0x15e45414fb19506 0x28aa7d9c5b90b76))) (q (q (w 0x1fc38d4fb58d52 0x175423f407f8106 0x1c1a7dbc28f00b2 0x18e43334fb98d46) (w 0x3ea626f8fa89f77 0x37e27dec5190b69 0x19a2346c68d01ee 0x256c2db4df9893a)) (q (w 0x159c0bc8ba69f7f 0x3f0e2e28d9e9f83 0x3f060bc89651f81 0x3f1615382b30c59) (w 0x199c33486491905 0x320e2538e2e8c93 0x3946754e2f8c92 0x34a072c36d06d2)))))) (q (q (q (q (q (w 0x11cc16b436980d2 0x3f1e19b870499d7 0x3f1a7d2c2f31f49 0x30d41e24fc78676) (w 0x3f266158e0c986b 0x19a27e5c4ad14b9 0x302a7e6c5fb095a 0x9cc3324c0b9f96)) (q (w 0x3f4630383e09f9f 0x3e827e9ca830b6d 0x2b0479f4fa1845e 0x217c3324ac18ace) (w 0x1a4c56c867290bf 0x21cc43787a10f8e 0xc2c1be8d79062a 0xa7c4504fd586f6))) (q (q (w 0x216432c82e11062 0x39444f54fd790ae 0x36cc14488711faa 0x16742ca837d1fae) (w 0x22fc328889c9fab 0x3f6e2eb89ea9fb3 0x1c347ec86870b8e 0x1e8c3f3887319c6)) (q (w 0xa2443882d70b3a 0xeec19f859505aa 0xe0416a8db306e2 0x3f7e17089949fbb) (w 0x16547ea8fdd1fad 0x2214328888c9fab 0xdfc14483c31fbb 0x1dd41c083bb0662)))) (q (q (q (w 0x20aa7f0c59d0f5a 0xa244398fdd053e 0x3f866d98fe106fa 0x3f5a7f1c2af0775) (w 0x16547ea82db1fc2 0x7244ed84ed12ee 0x78c11d81cf1fab 0xe7474a89ea9faf)) (q (w 0x3f8616a827d0512 0x9340048313048d 0x21b4327886b04a2 0xa2416b8fe106f6) (w 0x3f8616a827d050e 0x21b27f2c5671189 0x640b04fe78ca2 0xa1c00480131c0a))) (q (q (w 0xb5c7f081830332 0x3fae7eb8fe985aa 0x3fb63d187e71781 0xc4c6b14fef8b3a) (w 0xe441bd8f0d047e 0x47c38d8fef0702 0x7040e180d902ee 0x361c39e88410012)) (q (w 0x1cc2ce87ad0eea 0x218c052847313a2 0x36627685970ace 0x21ca6b1c27d13d5) (w 0x2de42cb40d981b2 0x13b443880d90306 0x13b47f5897701b3 0x2de67eb820d03c6))))) (q (q (q (q (w 0x159c0b38b3f0b39 0x171458c8b2a967f 0xdec142886f062a 0x21b468b886b06fa) (w 0x3f7c32986570702 0x13b42cb845d0ace 0x2cfa595c8630e1a 0x21cc4208b2b00f2)) (q (w 0x2de442b89771657 0x3f5c10681e309da 0x3b9425c8672967f 0xbcc123831510de) (w 0xdf41bd82a70616 0x26543d083810f8e 0x2de616d85670b3a 0x7041a680751419))) (q (q (w 0x12ec3ba873d078a 0x2c2c3d68391071e 0x2c2b3859d132a 0x59c0c281830012) (w 0xb6c431884116f2 0x5cc08f8a0c8017 0x7040e1834d02ee 0xe3c3ba873d078a)) (q (w 0x16747ef87ad0722 0x21045bcc0790ace 0x21cc005885710c6 0x25dc005c87105b6) (w 0x8340f184ed167e 0xa1c6294b3f9fae 0x30b61a68c2c98a7 0x65259fcb3f0ff1)))) (q (q (q (w 0x372c58584b30972 0x9941b1833b0e1a 0xb5416b816706ee 0x2cac42b80d91fc2) (w 0x8ec27689770016 0x3f5206ccb3f03c6 0x78c06c81cf041a 0x17f479040d98ff2)) (q (w 0x193c432886b167f 0x380a7eac86d0ca2 0xa2416a8929059e 0x9041dd82f11faa) (w 0x240c43742cf8486 0x3f5604c85969c07 0x3f5e175827d05aa 0xcfc34484b317dd))) (q (q (w 0x1e844a2870d06f6 0x3f7e18a85710b3a 0x65c08f811d0085 0x3f7c0b381c1037e) (w 0x1ccc3f38ce310de 0x16743d687a30e7a 0x21042b88393053e 0xc8428f834d1056)) (q (w 0x1cce09e882a8087 0x13b47eb82470086 0xaa41dd40438a3e 0x21ca7ebc37b06fe) (w 0x78c43882cf0086 0x10e06c82150442 0x1c6a167c4a11781 0x70408f811d02d2)))))))) (q (q (q (q (q (q (q (w 0xb3c43280870386 0x1e8c11f873d0fce 0xb7c16e83490f5a 0xa7c09e859d05b6) (w 0x147c41585710726 0x21c40b4c8731082 0x78c431804310ae 0x10e06c82150442)) (q (w 0x36615b82ad06f9 0x218c1a2851f0e65 0xb5a14fc87110e6 0x23340e042df814a) (w 0x10e02188688e67 0x1c345e0c0130dd5 0x14645b486ec9fbf 0x1bdc3f687a90b3a))) (q (q (w 0x159c3868fdf0d22 0x1f9c3868f289fc3 0x3ca646587a10e6e 0xe041ce83a11fc1) (w 0x18143344feb86f6 0x347668e8f129fdf 0x34727f8c2e10ff1 0x42c37586b70cfa)) (q (w 0xaac42b81b902a2 0xe841be827d050a 0x3fac3868fe10482 0x2946fe415183c6) (w 0x54419a8bc08d6f 0x78c0218feb0e1a 0x3f8630286ec82a3 0x3fd60098ff38e1a)))) (q (q (q (w 0x3fde13e82851e2d 0x1bac19a8ff9848e 0xe041be8ff50026 0x10c0f18feb02a2) (w 0x2ad442b41518e1a 0x3fee16d82e11fd7 0x2f527fec2e50789 0x156c37984b50c22)) (q (w 0x123c4d287e71606 0x6fc6268737091a 0x195c42b4fff8ace 0xb64801c86b2003) (w 0x6c00a80190bde 0xe4479450058e1a 0x3ffe2b381bf1ffe 0xddc18f867d2009))) (q (q (w 0x40147fb8378a00b 0xc3c3394ff7848e 0x1e643bf87cb0ebe 0x2c2c2ad851d0a36) (w 0x21bc1f084b9087e 0x3fdc19086a10d5a 0x4740b080330062 0x1bac3488fff022a)) (q (w 0x1fe400485670026 0x6140c181990336 0x78c1b3815102ce 0x54638680430442) (w 0x21020ccc27502c1 0x16720a8c20d02a2 0x1ea40df855b09de 0x1db43b988cb128a))))) (q (q (q (q (w 0x1fe42b38ffb078a 0xde2187c16706ee 0x60c0cd830f1ff2 0xaac123430f83c6) (w 0xc3c6e4837d0372 0xd5c1af814f1082 0x8340218151068a 0x14644ca414f8442)) (q (w 0x53e0a7887282a3 0x2732187c5670ded 0x1c3437581610d3e 0x190e321862c8ce7) (w 0x91a3afc0f50315 0xd406480c70c92 0x1c3437586730d3e 0x2d0a064c31f0026))) (q (q (w 0x1514643849515ca 0x165c06483350dd6 0xc02b805f026e 0x8ec27680f50ebe) (w 0x1c3402181c9029e 0x1a2434f8e2e8193 0x31ec58544958e1a 0x20ac43784b9129e)) (q (w 0x19ec37546738e1a 0x13b47b784950296 0x19ee0b386730e1a 0x19cc33d80f70929) (w 0xeec157816713b6 0xa9c717449586f2 0x1d7e00981608cf7 0x1a7c33d8247006a)))) (q (q (q (w 0x3ac339870d0d12 0x276c0c580f701de 0x20c233dc05d02ce 0x181442f477f8726) (w 0x125633d849498f7 0x330c33dc0f70295 0x13b457986eb0ce6 0x19ca7fbc1670e1a)) (q (w 0x1740c580f71986 0x59c38689db1fee 0x10c0f180c9092a 0x21cc0e4814f0476) (w 0x6fc2778bee8193 0x2b443b688cb128a 0x59c09ec82b027a 0x78c064834510e6))) (q (q (w 0x3260e48841029e 0x3bc224acdb310ad 0x13bc74d46738512 0x1a4437b894f0fda) (w 0x5b40df80130dd6 0x15c41c98f290e1a 0x2e6c43544ef9056 0x1a0c67047ed8caa)) (q (w 0x78c277467f8cfe 0xb3a341c14f0086 0x3fe4432837d055e 0x1dbc3f382470fda) (w 0x20ac2b8839315a2 0x1a0c1a2835706be 0x10c0f181bd0476 0x1bb2064c0c9029e)))))) (q (q (q (q (q (w 0x2b42167c3e10c12 0x1bdc3488fdf068a 0x1eb43d187750fce 0x21943fc848b0b3e) (w 0x21041c98595042a 0x78c0648db51056 0x388a021c14f0086 0x3802064c2b7055e)) (q (w 0x1224570414f85e2 0x21ca244c3e50a3a 0x1f2c69440438086 0x156c28c87990dd6) (w 0x38ba341c4b91616 0x5b434147cb85fe 0x10c43146838e1a 0x1fb605282d88087))) (q (q (w 0x2762021c04310d1 0x18b47894ad1862a 0xcd43748ae50cba 0xf347738ad1063e) (w 0x1c341bb80f506e6 0x91a568c85706ba 0xd745558d299fea 0xa9c6944e01862a)) (q (w 0x38041ae8371079a 0x1a0c4374e01862a 0xc2c5688e011056 0x91a341c9db06ba) (w 0x4c37583351fe6 0x1a0c1ae8cc90e1a 0x21040f18223042e 0x23b44e24683842e)))) (q (q (q (w 0x25dc4158abd0b3a 0x2b464ed84ed11db 0xb54004824b1ff1 0xc644bf89d105ae) (w 0x27144378073062a 0x1eb4585873d0972 0x25dc415859d02da 0x13b44ed859715a2)) (q (w 0x85c116822303c6 0x1a0e10b88410d06 0x10a400280a91685 0x2c0c0c585f90c06) (w 0xdec1bc816700ba 0x26941ae8f290702 0x325c2cf84870e6e 0x232c3d0859d0a32))) (q (q (w 0x21cc55e89c50e1a 0x13b44ed85971056 0xd747628f288153 0x3944491899c93a3) (w 0x274464b89c500e6 0x78c41588730026 0x276c1ae82230e1a 0x8b410b86830152)) (q (w 0x31ea054c1e30446 0x2a442049d18606 0x110c39f40a9842e 0xc9c13082a30c22) (w 0x1b4436686f30dee 0x237c2598b031aee 0x1e9458589450fce 0x16740b687a10f46))))) (q (q (q (q (w 0x13b44bb882b10e2 0x21cc4ed870d03c6 0x88c34180a91082 0x12e45f740a9842e) (w 0x196432b889884c3 0x1a0e0b68ac2864f 0x2742021c0a90085 0x10c43449d18e1a)) (q (w 0x3c4c33e8ae48087 0x34742e5870d1a3a 0x9f414288570e1a 0x18042f64ac38482) (w 0x2b0c18a8d289687 0x1bac2728c889587 0x2b0e3868ac30026 0xdf2644c31510dd))) (q (q (w 0x8ec0d4819d1586 0x2946b74ac38086 0xa1c1448fe91206 0x25dc0058b2b10ae) (w 0x6741be81e309da 0x2b0c021823b0352 0x1bcc307886c8017 0x1f1c3f382890ce2)) (q (w 0x2cac3d087a310ae 0x21bc4bb8ee50b3a 0x15840f184ed0016 0x6a40ce837d0616) (w 0x21cc56180430476 0x8842c2400b8ff2 0x2e021800b0c1f 0xdea338c20d0b09)))) (q (q (q (w 0x1614561c1a9033a 0x10c338800b1a53 0x6747fc837c8017 0x10c338823b0352) (w 0x183c005835f06ae 0x37dc42b460f8086 0x1fe44bb8b2b1aef 0x19c40f184ed0442)) (q (w 0x9ac6ce89f50086 0x183c197836304e6 0x2c0f1829f0016 0x2a40218d290c1e) (w 0x159c2ce400b90d2 0x137c21085488087 0x19a2054c6eb0dd2 0xa7e2508605060a))) (q (q (w 0x183e13e82eb05a9 0x70a194c3291025 0x1dd439e83c50582 0x2a12338c59d0f5a) (w 0xd5c3754a858bf2 0x34a63868b2b8d56 0x1a7455c8cc7048d 0x1c341b980f5063e)) (q (w 0x3fe21b9c00b1a52 0xd7c7fa4d9d8482 0x34a46ce82471c03 0x6e431f806e9b3b) (w 0xab400381010526 0x38be7d18709063e 0x36761d28d9d06f9 0xc7c4e680f102c1))))))) (q (q (q (q (q (q (w 0xd7c55c89890d52 0x3a6e694870d006a 0x1a7468ec5cb1a39 0x91c778c911050a) (w 0xdce00983729fbf 0x38ba7f4c69d173d 0x30246504e2f9812 0xdf46ce85451c5e)) (q (w 0x91a6cec3a50442 0x3752717cd291d36 0x38927f9cfa3180a 0x38ba602cca1180a) (w 0x215c3868e9b1de2 0x9041428d1c9c5f 0x91a68ec8570e1a 0x34746028e9b853e))) (q (q (w 0xdf4717853d1fe6 0xe7c74d4c058016 0x8ec6028e2f8746 0x16541b9800b1b3a) (w 0xd7c38682ce86e7 0xa4c123863f190e 0x1c2438382ad0d52 0x2b0c1bc89911942)) (q (w 0xd7c0b042cf874a 0x3bc0758fdf006a 0xdec1bc89910316 0x34a442b85950e1a) (w 0x3a6a6cec519180b 0x189a74dc3a31a52 0x3a6c6ce4ef199a6 0x1a7468e4d9d8a32)))) (q (q (q (w 0x345c4374d1d9222 0x3bc42b085c90b9a 0xa4c306863f0e12 0x3fcc434845d1a3a) (w 0x30142a2853d190e 0x3674717899106f2 0xdcc16785950476 0x18b2167c1e30016)) (q (w 0x165414286411dce 0x30163298d1686e7 0x1cb268ec59110cd 0x3472090c1210e2a) (w 0x93c62242cf859e 0x17147fc80091de2 0x15f46ba837d088e 0x1c143848335033a))) (q (q (w 0x21ac436863918aa 0xe9438686570ca6 0x93e167800b10ae 0x21b443786391861) (w 0x194c25c842910d6 0x25142ad855d0cae 0x15a40b6859d0f42 0x1c562c889771056)) (q (w 0x215c0f1824f1082 0x93e00582cf0b2a 0x20e4396c5691a2d 0xf8c69b4d9d917e) (w 0xab431c82929c5f 0xe9438483791322 0x18e44364e9b9586 0x39027efc6531de3))))) (q (q (q (q (w 0x17146188f6f08ea 0x20aa23ac5910e1a 0x21ac23a886f0e5a 0x147c22e8fdf10da) (w 0x215c32b865310e2 0x2c16781e31d36 0x15a4341424f849e 0x1a442b08ce4859f)) (q (w 0x21a223ac7050e12 0x93e2c88867049e 0x1a0e1bc89910525 0x3cba396c3a318bd) (w 0xe8c76d4c5f8c72 0x3a6e7f883c29c83 0x15845574edb8702 0x3f7e7978856955f))) (q (q (w 0x3fc607584e90225 0x215a7f9c5671015 0x93e1278ff59ae2 0x62a7fbc56710a9) (w 0x1c443de4ffb80ae 0x101428946378c6e 0x3ffe2c988668f7b 0x27127c8cf911389)) (q (w 0x134440550058e7a 0x194c03c82c30ff6 0x21f42fc8da29017 0x230a803c70d10f6) (w 0xe2421488bd0f56 0xdbc1b5855d04f2 0x23ec39b8763134a 0x14129900702f2)))) (q (q (q (w 0x194c32b830b0636 0x401e120824510ae 0x1c3443d8fa710f9 0x3f145c38f129f4f) (w 0x1a2434f86490566 0x167c21484b3090e 0x26943d0855d0ab6 0x5e447d87371196)) (q (w 0x1c3412090071f4e 0x401e42b86530cae 0xcd4804cae510d5 0x215c32b824706ae) (w 0x12cc6778688a017 0x23ec39b89a50ab6 0x1c347d3900b02f2 0x33be42b86530cae))) (q (q (w 0x3e9e386835f1fc1 0x4c7d3900719dd 0x22f454288c29fc3 0x194c32b8fe10ace) (w 0x23ea7f0c8571016 0x401e4308179177e 0x3f8443784b91b96 0x21a4405c8571016)) (q (w 0x3eea7f0c24f03c6 0x10a46778f131f8a 0x15747d38b53090e 0x215c55e80130b3e) (w 0x321c5a94cef8d3a 0x2d5c51f86451e26 0x215c34e8cef0ac2 0x3e9c655824699df)))))) (q (q (q (q (q (w 0x1584009886d1a52 0x33bc43784b9200e 0x1cdc46589a50f42 0x2af4430817911f6) (w 0x33be43388570ca6 0x165411d81e310d2 0x210412788671fc2 0xe4c5cd4fe18b2a)) (q (w 0x2e6e441882d10f6 0x1db41b682bf0785 0x401e39b88cb0ec6 0x70443982c309a1) (w 0x2e6c4df8179200e 0x21a442b86570ca6 0x18e45c344d193b6 0x194c435886d0942))) (q (q (w 0x2e6e26888570cae 0x16547f082211082 0x165a7f0c24f03c6 0xb844a8500b837a) (w 0x21943fc882b0916 0x218442b8597041a 0x4036434824f1fc2 0x3f8480682150b2d)) (q (w 0x40362ca88409fc3 0x15942b1848f0e31 0x23a41c18385069a 0x1e841e189e30b3a) (w 0xb8479f88cb0eda 0x21043fc887112ee 0x218443485638b2a 0x93c7f0885703c6)))) (q (q (q (w 0xb845fe882a8e33 0x21043fc8977041a 0x1c64805886910c2 0x1c667f0824f10ae) (w 0xe1c80382c10381 0x25dc415817917fa 0x210442b886910c2 0x3f8438c8221042a)) (q (w 0x93e431824f03c6 0x1c6628f82e116f1 0x2d9c474c46b0ccd 0x362a5b3c6391862) (w 0x401c47d82c10586 0x2ac25bcc38902f2 0x18e43168fbb1856 0x2ff62c88d709563))) (q (q (w 0x215a79fc59110c9 0x93e1278bfd97fa 0x3eea7f0c5931081 0x17e43764fc99f92) (w 0xd1443580132017 0x215c32b870d13c6 0x7dc0e088cb0eda 0xdf2807cabd0ff2)) (q (w 0xd5c7fc82470742 0x4c2fc8fa70dda 0x215c32b870d10d6 0x397a7fcd00f02ce) (w 0x1c644384e5f8ace 0x18e4721471983ee 0x403e4bb886d0b3a 0x21cc32988cb0f42))))) (q (q (q (q (w 0xb12808c1f70e32 0x9e43a5834d0492 0xdf46c784750eae 0x59c08f86390f5a) (w 0x25dc438886d201e 0x21cc80881c10386 0x194c32b81f70e32 0x11d6433807905c2)) (q (w 0x1dcc3d48e5f10e5 0x11d41c083a50786 0x215c3fc81f705c2 0x13bc4d544759ff2) (w 0x7dc009870d0dda 0x21cc0b6813c89df 0x7dc27783451056 0x44c0af413d8cae))) (q (q (w 0x109401f8005002e 0x1bb437586a918da 0x13be3868fa71a52 0x1db441588cb1389) (w 0x1c6603c81f713c6 0xd14277c01309dd 0x215c127813d0e32 0x4f668e87f908ea)) (q (w 0x4f4415856911d9 0x4f623a81f710ca 0x1bcc37b844517ad 0x11d647986ec888b) (w 0x91c250863d170d 0x195c1ab886b10da 0x3e9c23a874b8ca6 0x215c38686570026)))) (q (q (q (w 0xda617f836888eb 0x33a3abc3150d05 0x11d409e48ed80d6 0x8fc6c781be88eb) (w 0xd243d683910e7a 0x19c42ce8995069a 0x302a338c1f70ace 0x30d25ebc3a50c72)) (q (w 0xe3c1c8807f0eea 0x16744ca811d0f5a 0x2f5c43985670ce2 0x194c160886b10da) (w 0x215c04181f70cae 0x265461683c480ff 0x47c388871b1b12 0x7040e1817702e6))) (q (q (w 0x1eb43ba873d1b0e 0x20e0fb85670b3a 0x194c4358bd710d9 0x1fc04188730cae) (w 0x4f442b897710e2 0x5a203fc86708ea 0x215c0de88710e2a 0x11d403f886703ee)) (q (w 0x6da03fc865027a 0x140c5408380d2 0x147c6ce413d8006 0xaac0d841699182) (w 0x220b9c3a106fa 0x11742cb438f8202 0x1fe0de807f0723 0x219223ac70d0e89))))))))) (q (q (q (q (q (q (q (q (w 0x64a338c1f71016 0x57a38ac003000a 0x202e08087458026 0x1d121b4c4a106d1) (w 0x2341b447458212 0x91c0de880b0326 0x1c544b3829f0e8a 0x19c40de824f0b2e)) (q (w 0xa7c3a5807f10ce 0x219c42b867110ca 0x18f4789436980fe 0x1d1617f866715ba) (w 0x2401788ed1cf1 0xe042b081508e97 0x4dc0d881b302be 0x6f43a5800300ce))) (q (q (w 0x1baa0a8c10903ee 0x39e464380371cce 0x19c16d80d29017 0x54638e874b02a2) (w 0x3c4a3a5c70d1015 0x1ac7b181b3175e 0x544003828f0e96 0x12843a282470212)) (q (w 0x91c1ab8857053e 0x165c250829f0e8a 0x93c3388857037a 0x5461b4807f10ce) (w 0x34a21b4c17910c1 0xa7c3a282470026 0x215c0fb8cef0942 0x54403f81bd0b2e)))) (q (q (q (w 0xa7e00e813682a3 0x1bb2041c3b30105 0x1c3464383e10c06 0x6f41c881508ce3) (w 0xe46084815a82a3 0x1d1608483b10369 0x1fe2268c1f709a1 0x2e6c27783450e32)) (q (w 0x13440fb8857049e 0x6f42cb807f02a2 0x7dc5bc887282a3 0x2fc2127c85710c2) (w 0xbfc68b82470ac2 0x1cac7dd886f0bfa 0x21ac43684a116ce 0x117432b865312ee))) (q (q (w 0x93c43388610ac6 0x6f42cb81f710ae 0x134603380cc849f 0x1fe03f8151049d) (w 0x1fa025c4410095 0xc202407f97fa 0x3f220a8c43b0a26 0x1fc434424f8c72)) (q (w 0x10161828b3e80ff 0x1c3413982650bd1 0x13be62587088883 0x35c203fc07f1081) (w 0x215c03f85638b2a 0x1c663868f5680ff 0x1d2e101820b0fe9 0x195c62f84ef1131))))) (q (q (q (q (w 0x1a8437544ef8cb2 0x159c45e480b86ae 0x137c273815c91db 0x2d9e7d38246967f) (w 0x5925cdcd831061 0x158c42b4bd78216 0x2ff632c88468ac7 0x2192616c63b170d)) (q (w 0xadc4f54c358b2a 0x159c4614cef8cca 0x18a41548eae9a3b 0x1a1c07c890e9b13) (w 0x363e386890f8d0a 0x160a6cec70d1c75 0x1c2461584e51812 0x32043384e3b8e0a))) (q (q (w 0x399e35086e89cbf 0x13d203fc07f10c5 0x20ba1f3c4f307ce 0x15a44174e7983d6) (w 0x3f262b48aee9eaf 0x157a7fcc2b70cc9 0x2772218c1770862 0x9bc50248e991d2)) (q (w 0x40461d68edca01f 0x1e724bec97d07a5 0x3f240f59005a00a 0xf42809c0871f93) (w 0x27641e8501596e2 0x1c1435289d8a02f 0x15a449889c4a033 0x7ac0fa87f4a037)))) (q (q (q (w 0x407e011815ca03b 0x408617e875713b1 0x1c34198833f0d0d 0xe643be9016a047) (w 0x40961ca849aa02f 0xf42813c95f15c5 0xea424d497d92fa 0x31ce1168c728937)) (q (w 0x290680e8a410fed 0x20b280ec5c52045 0x2182814c8fb138a 0x2f9c1234e659cca) (w 0x8b43d9902ba04a 0x17f465e901a8f67 0x40b68128246997b 0x2ff2817c00b10cd))) (q (q (w 0x20d25fec73d0382 0x30fc382503183ce 0x2a6c56750338c72 0x4032567c22d0942) (w 0x124c333503595a2 0xd4c12386471c76 0x88c80a4e3b879a 0x3edc7b150158efa)) (q (w 0x1a942c185c9086a 0xbf475782470efa 0x13945158fbb0e56 0x18e467387090e0a) (w 0x2b3e1838ace9f6f 0x23a2699c77d1a65 0x40d2474c2fd0c7a 0x27ec1dc833f2012)))))) (q (q (q (q (q (w 0x165432b8d331482 0x2b3c2c8886710ae 0x3fd478b88e91f6e 0x1fa474c86900fe) (w 0x1722567c8e9202a 0x397c5158671185a 0x402412386ad0d42 0x290417e900d15a2)) (q (w 0x219c2ca8c73079a 0x23a456786570b22 0x215c7fa8f171f6e 0x8b4568467180fe) (w 0x257c17e83d103c6 0x1654338835d1082 0x3c5c7db859110ce 0x2b3c4748ff500fe))) (q (q (w 0x2f9c4af467190d2 0x2b3e111901691d3 0xe6c7fa90211c75 0x5a2568c67100fe) (w 0x213c568883903d6 0x16542c8845d114e 0x19c4567803d1fea 0x1fc42b86530cae)) (q (w 0x5841ed803e82d3 0xd0409e89670b06 0x257c123837b0d5e 0x337c1b990330e0a) (w 0x16443d98ed70c72 0x2b3c01e839b0b2a 0xdcc0b488ae86e7 0x1fc42b8ff50ca6)))) (q (q (q (w 0x40bc81541698ce2 0x19c40b48ff50b22 0x4dc0b0416980fe 0x28fc0018007035e) (w 0x172431686a3051e 0x362413a846b1456 0x337c7c38dbf1f76 0x9042ca85910c72)) (q (w 0xd641818e1f079a 0x380442b865310da 0x6be03f8ff502d2 0x200445280791979) (w 0xee400588411066 0xf4c1e681e30446 0xd6412082430606 0x16542c886571d02))) (q (q (w 0x1fc0b488571fea 0x62a005c869035e 0x2b0203fc37b1322 0xbf41e6416983ea) (w 0xdce0548706835f 0x19c60fb81f1102d 0x1ece0fb8209101d 0x20060f881eb1019)) (q (w 0x200440781fd1051 0x20ce31c8d0c9003 0xf3c1e68307046d 0x2064292889e9583) (w 0x202429287f2959f 0x16742cf8acf0916 0x2b4617d8f229013 0x95c40682070fe9))))) (q (q (q (q (w 0x32f61d68ad084af 0x34ce41385251189 0x362641885711141 0x16842ce85671d39) (w 0x20242b38d329c03 0x209c29088aa9a67 0x34ce6998e009c77 0x37b2700cec70ccd)) (q (w 0x203a72fc301044e 0x1fca74ec1f5040e 0x3a7674e87f703e2 0x308a7dbc521103d) (w 0x18242a45009844e 0x50613b89890282 0x404280ac0791a79 0x18e47575011848a))) (q (q (w 0x34d44b588d29d5f 0x40862298580a02f 0x1fea3e8c2270fa1 0x70c0df807902f2) (w 0x40be1fc8514a057 0x1e0a0d7c3ad035d 0x17f44f54783875a 0x40d612083032067)) (q (w 0xa3a81bc77d048d 0x17fc2a44a45948a 0xbf47fc83d0a073 0x34c20f80409ff3) (w 0xeac4d8503b819a 0x40f604e81e09363 0x3b22745c44f1d15 0x547954ec98572)))) (q (q (q (w 0x3fc61a08ff09e57 0x37a758c5951d61 0x163c79d40df8b2a 0x3db61068f6c9e77) (w 0x40427aec6bd1eb9 0x83c5515011807a 0x3b560788ed49547 0x3bd2780c2431e01)) (q (w 0xd647814ef59596 0x3e3e1218f8e9e07 0x3b3276ec2451db9 0xf747ce4ecd8b2a) (w 0x3da61108f689f3b 0x3cba793c1f31e4d 0x90478444ef89de 0x274601e89d09e13))) (q (q (w 0x1a12729c5951ca5 0x285a81fc5c50d82 0x87c48a4a1781de 0x330e35d8cc2922b) (w 0xb3a651c41b1945 0x7ac80d42cf83d6 0x3e261d98f88a037 0x2cba70ac3dd1c29)) (q (w 0x1e02597cbf50042 0xa9c1494bf582e2 0x410e392836aa083 0x18564d287c90c29) (w 0x15362dd8b770a99 0x1fd23e4c56f1059 0x2bfc407504583da 0x2bee0f28afa95ff))))))) (q (q (q (q (q (q (w 0x4112823cae70b75 0x4aa822caff03ca 0x1d72095c5b70a76 0x148c40f40018002) (w 0x193c45c453b914a 0x193c45e475d917e 0x3e5c45348b99186 0x22b432a8896914f)) (q (w 0x412632a88a09f2f 0x20127c5cf8b007d 0x212a825c07b0caa 0x40c652088032062) (w 0x413645a851f1155 0x21f24b8c3ab12e1 0x193c41c4e7f9cfe 0x1e4403504f906e))) (q (q (w 0xb5413c836ca0a3 0x41561648480a0a7 0xba41e650578c5a 0x2fb282dc3ab20b3) (w 0x15bc75b4bed8a32 0x412682488bc9d6f 0x2bfc41481f90fed 0x38641684affa08a)) (q (w 0x411617783d29c33 0x1c2282ec1711c59 0xebc2dc83d10cbe 0x22c7a9505f8af6) (w 0xb54155903a9ea7 0x19c43d98844a0c3 0x1ece10387fc8ce3 0x1e3a831c215130d)))) (q (q (q (w 0x8847a750658ad2 0x419e0c0869a9e9f 0x21123d9c7b3102d 0x12fc3444e799cf2) (w 0x41ae11081b0a0d3 0x39e410181f71051 0x222c0fb884c9cf3 0x57c50a815aa0db)) (q (w 0x414e3929052942b 0x41be445864f1119 0x247a66dc06119b5 0xd347fe50718116) (w 0x12043a1862a9ffb 0x18ae1458437013e 0x3b723a1c9ef07c1 0x41ce7578a350552))) (q (q (w 0x11f41ed845114ed 0x18f45435075966e 0x28d41548eae950f 0x41e63498c3aa0ef) (w 0x41ee43d865510ed 0x5822b6c3350ad9 0x22da20cc4150832 0x28ac23e48b796de)) (q (w 0x193c32a889a96df 0x193c427489b916e 0x15c38948b7909a 0x3dc347405780be) (w 0x11b421d507d81ea 0x82c10487f2a0ff 0x213c7168846a103 0x42162c38580a107))))) (q (q (q (q (w 0x1d2c41782010ff9 0x247e04c891e8e97 0x421e3b183891f81 0x2cba82fc22b20bd) (w 0x1a8c8344b2f800a 0x422616a8856a0d3 0x14bc293852d0e85 0x10d453d4527893a)) (q (w 0x29dc31d8a7aa117 0x299c296908b12ae 0x42361f8895aa117 0x2062847cee70c61) (w 0x49c51650918a46 0x42561588070a127 0x289c14a82411441 0x17a41318e54a12f))) (q (q (w 0x91a2f4cd1f0bf2 0x8642db4d1f9536 0x1364272868aa133 0x42761438750a137) (w 0x143284fc6bb13c9 0x27844fd50a18826 0x1a22851c3d307a2 0x28c5c545358a6a)) (q (w 0x4bc5164b8b825e 0x58c19c8112945b 0x113c21c50a582ba 0x429e0b8882a8873) (w 0x1fe2854ce9f0ccd 0x1fd2855c86500f6 0x156a856c1f303d2 0x234c3cb90af82f2)))) (q (q (q (w 0x42ce70a9020a163 0x42d62168b5f1081 0x213c40381791711 0x1e8439e8945216a) (w 0x42d643488090f5a 0x3a7440e8f1f1095 0x3c7e58388689d3b 0x42de45781f71119)) (q (w 0x207278fcf1f1081 0x91a85cc88903de 0x82c3ff50bb84e6 0x201a85ec897110a) (w 0xe9c7d650bf8416 0x10b47888948a183 0x205c0f28844885b 0x7bc40650c3905e))) (q (q (w 0x5c41c68948a18b 0x204c1048862a18f 0x1f5e1aa87d6a193 0x24ea865c12f1701) (w 0x37c2866cd910426 0x25945d350cf8d86 0xf6c1ee8580974f 0x42fe85f88aea1a3)) (q (w 0x200a869c6a116a5 0x4206840881d040a 0x38b286ac3031bd9 0x116484250d78f2e) (w 0x3fb2842cc4b0b8a 0x122c38f859f05b6 0xe2442588470fee 0x1c944b286889fdb)))))) (q (q (q (q (q (w 0x16043f784d909ca 0x158431984590df2 0x1dbc3b08ba692cb 0x199c16d8c9d0eda) (w 0x42cc7f6817912ca 0x21a25d3c3890ac2 0x24c45c44fed83ee 0xd145ae49318916)) (q (w 0x1f4e22987d296bb 0x421c4b287a31641 0x25960bc85610712 0x2c8644286551115) (w 0x7dc5d382f912c9 0xc9c7cb88571642 0x1b0c6b790851376 0x21024b2d0cf1b9a))) (q (q (w 0x2e448104ba79fda 0x40243fc4dcd975e 0x3cb442b4fed97c6 0x114c4d44f2d85ee) (w 0x113c7e287d29353 0x421e8678868a043 0x91a86cc3071535 0x88c4f050c1a182)) (q (w 0x3e1412389b120b6 0x160426c84e50d12 0x40d417b87d31b9a 0x1614797889b10ae) (w 0x1407887bc9b9b 0x3e1486dc31b0f7b 0x160426c84e50d12 0xc9c42b82f70fa6)))) (q (q (q (w 0x43443618dcd210a 0x21cc1b390cf12ca 0x43761548a449b9b 0x1cdc7e0c7631f81) (w 0x1a1c1aa8d30a1bf 0x34c636186eb0d0a 0x37b2870c22b1f65 0x4312549c35b1526)) (q (w 0x2ffc42750c583d2 0x438e4d8824697ff 0x91c822c3592089 0x88c872c77d12e2) (w 0x35bc8428a76a1cf 0x116486886c3118e 0x137c6e185a30b02 0x1b7c34250e99b9a))) (q (q (w 0x11645d786630b8e 0x13e446384df0b02 0x37346e185a321d2 0xc9c42b50e98d86) (w 0x25947d482f721d7 0x168c46390e9210a 0x21cc6e686c31b86 0x7dc5848b5e92cb)) (q (w 0x12ac11785ba83ef 0x20ac82e886c9b9b 0xe1c503505d928a 0x218c82e8329140f) (w 0x39e443450e99056 0x2ffe8578bfe9cf3 0x22ba583cb071081 0xf0a876c8970ca2))))) (q (q (q (q (w 0x2c21680731ee6 0x43a41c38fc90eda 0x20ac431886d20ba 0x158443488651082) (w 0x3f32216c5930b16 0x201c6048f7385f2 0x194442b81791262 0x10b44b28f2f1082)) (q (w 0x162c2c990ed10ca 0x10b644d85611b86 0x43b43388f730015 0x226c2c9858b11fe) (w 0x10b473c89651812 0x10b66e1858b0b26 0x227e4c58b10d1 0x18e46154fcd80ce))) (q (q (w 0x116461985829857 0x33a282ecc4b0b8a 0xd2438b4ce987b6 0xc2c82187aca1d3) (w 0x3834834859f0702 0x26a453b8583090e 0x33a436185610c72 0x166482e8f110b32)) (q (w 0xf82821c59312ca 0x410c2bf857d184e 0x259421690871b86 0x91c3528c0e984f) (w 0xc9c42b8a8705e6 0x15f41f086391856 0x421c6e190430afe 0x303e6138965085a)))) (q (q (q (w 0x19c400582f91855 0x15fc2be83e1210e 0x162c2c988ff1cf2 0x25942168c0f1b86) (w 0x42043d98888885b 0x141467e84748f67 0x2444168800a8a0b 0xcdc1da8361055e)) (q (w 0x175428984d9180e 0x162c3618d8f0bae 0x1b0c34e8ab90dce 0x303e1b389890a0a) (w 0xcbc12382af0fa5 0x30cc3438583180e 0x2ae44c48c0f0b8e 0x303e2c586c30d3a))) (q (q (w 0x17fc613c5c71b1d 0x26241b38c0f1812 0x10b4361869d0dce 0x542607cdc312ca) (w 0x91c4ee844f151a 0x417431c8dd51f8e 0x1a7455c898919d2 0x30220a8c58b0d86)) (q (w 0x141460781510c06 0x1a744c486e71b86 0x25941b386c3085a 0x178c74f866482a3) (w 0xc6c07885130baa 0x160c2c390691f0a 0x162c36182f70fa6 0x219480988408bc7)))))))) (q (q (q (q (q (q (q (w 0x215c434886d1056 0xd9c2c9858b0bc6 0x2df43de868e8bc7 0xd9c36185e30b8e) (w 0x42d22f1c58b19d2 0x3cb417b90310016 0x13642c187d3060e 0x164c0a885610bc6)) (q (w 0x178e6e1858b12ca 0x136483483a921b5 0x26a453b85831c1a 0x1b0c2f1905d0c72) (w 0x33a44b2815106ce 0x21922f1cdc30b16 0x1e84259894517fe 0x3e1443488090d12))) (q (q (w 0x78c11382230d4a 0x3e241e88fa5048e 0x1b0c2b082f7133a 0xebc6e185930b16) (w 0xd9c4b281510bc6 0x202637d86888f7b 0x30aa3dec7bd1fbd 0xebc60486392032)) (q (w 0x1ef45ffc965151b 0xdaa2f1c1510bc6 0x89c79a47bd9e22 0x14342828512844f) (w 0x17fc2ea83e109b2 0x1e0c6ea85c708b2 0x34c41aa824719ce 0x1a744c486e71572)))) (q (q (q (w 0xd9c36181510bc6 0x14b44ad415192ca 0x33a482e89a88a0b 0x54428288688a1b) (w 0xca41e2450592ca 0x2c17b8fa88a5b 0x33a42a8842d1b86 0x54426f858308a6)) (q (w 0x3cb2282c5050b32 0x231c4eb82f718d6 0x14144b2842d1812 0x2ffc282455182a2) (w 0x156a216c42d0aa2 0x1c9478887bd1752 0x14163d089450f5a 0x16722a8c3011bd9))) (q (q (w 0x1c3c2c988010a0a 0x14bc28c86c310d2 0x301c1c085370d3a 0x15844b2869d09be) (w 0x30240a8842d0a5e 0x25940a8842d0a66 0x20ac0fd880e82a3 0x249a216d0c3218a)) (q (w 0x37c42c245058b16 0x1dfc450452f8d86 0x20ac0f488408bc7 0x544430477f90c6) (w 0x20c40f288188f07 0x2ea64e2882a92cb 0xdf45ffc3151af1 0x2b0e0ce81a91586))))) (q (q (q (q (w 0x303e43b865110f9 0x34ea619c2412065 0x2ffc1bd4ce798a6 0x9443df4bff86fa) (w 0x34c686b81c08f7f 0x27ca69dc9031411 0xbf474449f38b26 0xe6410890669bdb)) (q (w 0x314c7a58ce69d13 0x2d0e1268b4299cf 0x3cb61ff82510bdd 0xf0416d83811a81) (w 0x116422789989e97 0x22c8598668a027 0xb54125800911ce 0x2a1c12382f305a2))) (q (q (w 0x139434483150632 0x4214809858109b2 0x35bc3618289219e 0x433c84290eb0f06) (w 0x2e22125c6c31ade 0x36040b9501983e6 0x2ae418c8ac3048e 0x139c2728cc30d12)) (q (w 0x404c2c0852909b2 0x31fa0b9c6c30512 0x13642728cc31572 0x14bc0b990ea8633) (w 0x433c361908510c2 0x5460a88d6f0496 0x16ea0b9c07b0ff5 0x4172125c4ab043a)))) (q (q (q (w 0x1fda282c1510a0a 0x3d4a297c82903fe 0x385421d858185f2 0x2b0e31c8a771332) (w 0x10ec02a805b0199 0x36fc316823904ea 0x2dd412383710016 0xe7c1d190691586)) (q (w 0x29dc70685831c2a 0x33a436186390a1a 0xf1202ac1510b26 0x1546e142399e96) (w 0x433c6b785050f06 0x3cb42fd8ef480ab 0xe943618ce704a2 0x302444d8fdf0a1b))) (q (q (w 0x2b0e0a880550f06 0x215a5bac6391331 0x315421d8b7509de 0x1e0c1d2857f1586) (w 0x3f7a02ac15100aa 0x99461780c105ae 0x41a418a82470bfa 0x8dc1e587d30b06)) (q (w 0xe6c56089e10d86 0x2a7c17b875689df 0x2b044f084ef07a2 0x1542c9858b0736) (w 0x226c6e181510f06 0xbdc6ac895e89df 0x13bc005839b133a 0x162c0a8878300aa)))))) (q (q (q (q (q (w 0x143444d44ef9b86 0x5443c184ef1812 0x383453b44ef9fbe 0x33a4282850d8c72) (w 0x5443c180550736 0x2a342778dc30b16 0x1560a8805509de 0x3f7a18cc4df0631)) (q (w 0x13fc34285c71686 0xe8c1238ab909f2 0x1b0c18c8c07073e 0x350218cc58b0d3a) (w 0xe8c13e8dd50566 0x34a40058ab9048e 0x370c2c583190a6e 0x15434e87830d86))) (q (q (w 0x1814331431982a2 0x2ae427c847489df 0x113c316824706e2 0x160c380839f0746) (w 0x162c34e86c3180e 0x91c1d18cc686e3 0x136426f8cc31572 0x1b0c18c8dc306e2)) (q (w 0x54402a869d0f06 0xc660a88055007a 0x302429486030dcd 0x15434e83190afe) (w 0x14ba02ac1510d86 0x299444f4151a15a 0x227c32888c08633 0x228432888c286e3)))) (q (q (q (w 0x364476f8c1688eb 0x119c22f8b4089f3 0x704231859e89ff 0x1e744a2873d0f42) (w 0x356a231c4ff0aba 0x388c57285f90c8e 0x2cf42288bc489ff 0x2a0a282c49d0cce)) (q (w 0x26942ae452f9aae 0x15fe00f82548a6f 0xd6c6ae86051aa9 0x1a1601e82430c0a) (w 0x431a3abc2f710ad 0x434c12347838ade 0x1bb43508a9c94cb 0x336430182b30dce))) (q (q (w 0x199a546c6bb1f3a 0x157a560c63d1f8a 0x5e4561c737134a 0x5c44a44b4191a6) (w 0x305e4b584f69293 0x2a844ad8a831519 0x26c2546c5730aee 0x1aec7be4c2f8456)) (q (w 0x21f47c8882c98ab 0x375c4374c7f90ee 0x128c32d88d09a53 0x12e40b68bbe9aab) (w 0x356e25c84f69aaf 0x35761688f9305a9 0x3c626c0c5c91aa9 0x34d26ebc1bf11a6))))) (q (q (q (q (w 0x279276fc73912d2 0x3bd670f839b06aa 0x3bd413e8bbd1c3d 0x3c6603d81c29deb) (w 0x2cba7a5c289211d 0xcec1b04b2f803a 0xd841358db89ea7 0x3df619d803d0d52)) (q (w 0x3e4647d88cd1935 0x5ae0b587331731 0x24da399cfa90b75 0x1aa45a949378c8e) (w 0x2e1c1598adc9f27 0x410e31e8e22a067 0x6fa817c591205d 0x36e08b813f01b6))) (q (q (w 0x59208bc9d702b9 0x33a82ec1b3118e 0x3140dd5067834a 0x421e04d8ad4a10b) (w 0x423e2db89c902b9 0x296a6bdc1891af5 0x1c7534aa39546 0x16dc1258d909d4f)) (q (w 0x19c0bf81b2a15b 0x8bc57385bca167 0x148c5f08ac4a16b 0x431603981c2a187) (w 0x41fa863c21703b5 0x251c2ae507f889a 0x404c3bd843a928f 0x327c6d7872d1332)))) (q (q (q (w 0x1fb4759477b8c82 0x36be0f68816993f 0x2a423edc7db0909 0x3ace779869312de) (w 0xc961438db30649 0x2a42809c97909e9 0x61c2cb50cf8d26 0x37746298f4aa1af)) (q (w 0x71286dc58d0b1e 0x36043334c17982e 0x36062c68e230cca 0x22bc877c65310ad) (w 0x11ac23989dd15aa 0x1bb477b8548a1e3 0x1994179826b0016 0x19a2879c70d0c0a))) (q (q (w 0x340e38686051a06 0x3e9a87ad02310dd 0x3df437650f7990e 0x14ba7bec6050dce) (w 0x1c347be85a30b52 0x3df67e88cb68a5f 0x1c1a87cc4b90abd 0x1aac37590fb866e)) (q (w 0x3f1c37550fd8e1a 0x3e9a87fc70d0d56 0x32b2297c52f0a86 0x181433186650b52) (w 0xbcc42b4cad8e1a 0x440e5258246a203 0x2d4a882c58b10cd 0x10ea883c5f9021a))))))) (q (q (q (q (q (q (w 0x3a141235109889e 0x1de17680769d0b 0x1c7642b871d0621 0xa4a885cfc7048d) (w 0xa9c66d843d20aa 0x1bbc135910aa0ab 0x198432f8a2b0d52 0xaa4123510b854e)) (q (w 0xc04f8ea2a21b 0x3a8a148c291052a 0x3a8e1498ba30006 0x2cda887c6bb0dcd) (w 0x2e1c5ac4cb5996a 0x2d667418a2b07c2 0x2792888c2d110ad 0x196c70651139b4a))) (q (q (w 0x181468051158dde 0x19143018bc69a03 0x3eec3338add0cd2 0x19743708704978f) (w 0x34043765117978e 0x446e1ab86eea233 0x207288ec2d910ad 0x2fc2415015a02a)) (q (w 0x2cda05fc6671852 0x1cf46eb511f882e 0x448e00382b4a243 0xa8e151829b06d9) (w 0x34aa892c32910c5 0x1aec7f451278aee 0x15ec11485b69fd3 0x8741258fbea253)))) (q (q (q (w 0x44b647a8856a257 0x3efa897c11302b9 0x1bec3314fbf9276 0x1aa436a8aa11c4e) (w 0x382e7058856a263 0x2e1a5b5c6a916d5 0x29744ad51339542 0x31a289ac5b50df6)) (q (w 0x2faa89bc95b0b62 0x371c1234beb8d7a 0x44e630186689b8f 0x172a654c6471951) (w 0x26b435e8b49195e 0x43ec3774caf8c0a 0x44ee32d82470d56 0x2b0e0bc8ac311f5))) (q (q (w 0x1bba899cf932265 0x390c2cf4e2b9c56 0x216c4f187730f52 0x1ffc44b90bd05da) (w 0x3248998e23090e 0x91c32390330f96 0x1aac6578f93110a 0x1af4805834516a6)) (q (w 0x390e819824690b7 0x32bc355885b1456 0x32c242dcb531f26 0x1bb437386471a02) (w 0x181457e4cb18cc6 0x2da46584afd9962 0x44f6789885696d3 0x37542e48a3505da))))) (q (q (q (q (w 0x199c5b482a7126e 0x4f452f4afd95fa 0x141eb8bc70b2a 0x2da625c855a94bf) (w 0x1cdc3ae88a7134a 0x10b40b380730386 0xdec16b88411e3a 0x1c3c2c885950d06)) (q (w 0x171c84d8a5f04aa 0x256c31c865d180e 0x328471285611812 0x91465886050c06) (w 0x1bac19b832f1656 0x44f252fcafd0d56 0x197430282552152 0x2cae52f86391962))) (q (q (w 0x32c484dcd5d2279 0x2bf41228a5f052a 0xf5c5958fc694bf 0x1aac3758337222e) (w 0x297a854ccb115fa 0x18e432e8b2b0006 0x32c457e90a921fe 0x2bf669f887e94bf)) (q (w 0x2bf40bc894b11a5 0x266c4208f1d085a 0x335c01289831756 0x41dc164848307c6) (w 0x9e41238e2510ce 0x10f41f08a3509ce 0x15846048381126e 0x1c142148bc3089e)))) (q (q (q (w 0x1b7432e8b3d0e06 0x1aec30186050daa 0x1c3435f8bc7148e 0xb6489e46d594be) (w 0x2374837498388ee 0x19c44aa90b895fb 0x260c240467183c6 0x3c743388afd00e6)) (q (w 0x90c51082db1082 0x41541ab8345166e 0x2f1c39586630c8a 0x1b5437786bf0e1a) (w 0x10f2338c6ab14be 0x260e2408e8b143e 0x260c05380970611 0xcdc1ab87070ce2))) (q (q (w 0x2f1c12186ab0dde 0x1cac52f870d0d7e 0x1b5433186450c8e 0x3c4c2aa88568ce3) (w 0x1c3435f8bc70c8e 0x1b5439586630ce2 0x43c2338c85b14be 0x1ea42cf82471c1e)) (q (w 0x127424383c10ee6 0x215a36ac3810932 0x1ff4527901b00f2 0x2114123882f1112) (w 0x127447f84870daa 0x158460484730942 0xd147e38e0d0e06 0x1aa455c86eb1646)))))) (q (q (q (q (w 0x1b5624c870d1456 0x260e456864f115d 0xf043b987a91299 0x127447f848710c6) (w 0x25361c086710942 0x297e32387012275 0x19946ae8f1310b9 0x91c15482af146a)) (q (w 0xd144c485c914be 0x217642d8671129a 0x91c24c86471c19 0x26b432d8dd4929b) (w 0x3024354870694bf 0x253257ec4991456 0x44f242ec67110ba 0x355c453494d9c36))) (q (q (w 0x1cc0e1875d209e 0x25344f28ea305ae 0x128424e88ff15fa 0x26b412088410daa) (w 0x3c741358dbf04ca 0x1afc30286ef06be 0x1d7651586a91572 0x1db416b88cb2189)) (q (w 0x41bc78983c110ae 0x3c743ae8381129b 0x9ac132835f1b7e 0x2ae437786bf068a) (w 0x18144208a2b0d52 0x128424e88ff10ba 0x426a3aec85b0ce2 0x21e242ec6610522)))) (q (q (q (w 0x44843d64b2b9592 0x3e3c78e8b2b0b3e 0x10a416b88e70046 0x21743138ed320ee) (w 0x172435f86610cb6 0x262437586ef0476 0x121c19b83b1073e 0x1b54250849d11fe)) (q (w 0x2cae12288410d56 0x31340b38a011bad 0x121c2cf87ad0e7a 0x3c7435f890a978f) (w 0x2f1c434490b822a 0x445426c83571216 0x28ac5958afd0e0e 0x12643ae86ab1082))) (w 0x1b54250849d11fe 0x36ac67110b6 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2140056527769685803014),(5,123160269013145),(9,217),(21,693282995252667918627511648273),(22,1687655),(30,16980582593),(33,1585335794821431328),(37,32039633637626512138633243),(42,133605495595214),(43,69521425946094034700296326),(49,9113741038133316018318),(59,127555094290574),(62,927828394320977935),(63,6936818042712249041042),(65,76472675437228434505547921),(73,135803578753057),(84,616568497505045712391198146712),(95,71334814648494383785320593),(100,136904701354157),(108,130304678666394),(109,708186330525489717430808944659),(110,106691098182756692148879389),(111,936862535235526815),(114,777460801270952862130324717608),(115,124807925784691),(126,386576056749472643801173466243810168381466),(127,9113741038131101425834),(134,1121525515402617049),(139,60755016410209124877500552),(144,3172948079714691530758),(146,118207768879242),(149,1013431976714305689),(152,117658348617879),(154,1040450275608510671),(158,86871888846983),(160,42041886295829223657404390413010542744),(165,119311374639250),(167,96218610016391),(168,711654512695713825),(180,37782510927656667318575121),(181,160950038533970314825782403086),(185,6862837357200896417807),(189,9113628434947754025119),(198,102265185861787),(199,123709286916303),(202,1108019662846050418),(204,70427898814747242390536340),(215,139101174431917),(251,29319845722921773545512991),(275,869298093920854161),(284,96720965439677298989531168),(287,222104838832168),(293,8302034751047320461457),(295,139103993036976),(299,702645114417979425),(304,12765709912188188352541),(315,1139547611231748280),(328,579425459811504062689571078315),(335,963857191810515087),(337,1414190210337841178),(346,544755278406032920444406988938),(359,436897544447172630),(367,932341891634348167),(371,1918682085339255078928),(391,1711436585662947388),(392,96218408689806),(396,9298276038911934242894),(401,16510542031),(402,6899893027717902352523),(403,15436726319),(404,136349642924089),(405,114859759342597481028821024),(419,11806208973589042167833),(436,12482502683),(440,136355147006072),(441,5132066198221377662967195737981080),(453,1094503917571219669),(455,707149264137044102),(456,55617266144289887205113992),(491,9076770979996071747719),(492,14564352151),(499,846782119958073996655630303238),(503,26599578080260235488075790),(514,127007485927569),(516,129754989305885),(519,1425487),(524,7416487435122425118868),(533,3099408829990284967942),(534,864778000343957537),(535,1108012515953549478),(536,1558304300445458443),(540,128657693196491),(544,1040455773703315625),(546,940872213068874023329333911624),(547,1094478076094660755),(549,128452353245149422426865676),(561,3579082724898228133914),(570,138554170261628),(580,3579060206902842753046),(586,842268248410013742),(589,1139516820744831129),(613,133055739748507),(615,1139544860908757149),(616,53198639728292136364368008),(618,1058448728716075162),(631,136905037054121),(636,73148535495879095664435357),(639,616568497431290240950504652973),(642,579425459922220559778547564720),(646,9335169523212673941692),(659,9335088452920950841551),(660,136903762043084),(661,9076798001594171072659),(662,11807033183448947097632),(663,1139547610023714985),(666,74962403921718345767469234),(667,229254349013018),(669,8486466127797655748697),(677,1117015867454570648),(678,614086269754220192650973413528),(679,7626493056676983223126425174900808),(680,1121502421430042769),(681,1585335794821431376),(682,98967926202540),(689,14966702239),(693,8744693553474032943246),(694,139102986346675),(703,126455112851599),(704,129204361502859),(706,138553499295900),(707,1108019114164330709),(729,32342160231417701283913750),(736,13651113095330943262770),(749,114912791191690),(750,15637995687),(753,9298086840439994327101),(756,76171514222284512060784814),(761,36573880323514957748928556),(762,1053937981860438171),(775,842269349196734606),(778,126035128903324304725999698),(779,940939006552453628516024803354),(782,14027448416),(789,8670987650218958643339),(795,32947139636540033579696134),(801,1058458625931321514),(804,1121512869407883437),(805,1139531665762648237),(824,76473745542065885271294030),(825,8670811983992216232071),(829,119311374639259),(831,1121529913650340019),(833,8633923006042299809964),(834,1121531563387396265),(838,9003105606939358675099),(842,13872496542212319518776),(843,106393737231291230867890256),(845,8191201148272062488730),(856,1135043461982863577),(859,1040445325188653191),(860,76171477328801312108085426),(874,626472923480599220294194528334),(882,9076843046387410395305),(901,3579082729849386254368),(904,213856219643910),(905,69521425946094037854437510),(906,102265185853575),(907,213308745809960),(908,69823805015486530030190735),(909,222652312666118),(910,932336392129880110),(911,37782510891631169639940128),(912,309521584070576447955929595929),(913,3514655),(914,3547451),(915,4612172457770182328380),(916,99517816004722),(917,139103993397456),(918,1139539910891774106),(919,3547417),(920,3416349),(921,8302034753796569432224),(922,4503209977636267161068575451136026),(925,9187586568370538348697),(926,3547423),(927,4021867631414115401768),(928,32039633624114613744893962),(929,9335169520462686978248),(930,76472675473257231524511897),(931,1058470171071824010),(932,8191142586633432547467),(933,864776900026572833),(934,3350823),(935,32038452888361113923944458),(936,1035924132972314758),(937,2711851),(938,3383599),(939,12953460782),(940,896312544523829383),(941,96723216019005593642033184),(943,828746454143238280),(944,3383611),(945,3416379),(946,123709957996704),(948,1418702609883955260),(949,136355079839911),(954,3547457),(955,222656742391880),(956,9187586561771723751605),(957,76473487373216145403666605),(958,106115020071065),(959,105563720744993),(960,3579064712148986077210),(961,562990639311306781),(962,129206576324753),(963,1103511113872875695),(964,3579060201952221806617),(965,3383639),(967,34760196396650438494257174),(968,869291496448450713),(970,2842945),(971,2842911),(973,3514715),(975,1058449279075868826),(980,3514721),(981,1094503917571096746),(983,76171477274750968546287816),(984,76171477274750968546296008),(985,1008911879848984609),(987,3874275662226906251304),(989,4243165516503265624090),(990,11585266932796656934962),(991,1040428282691068039),(992,135805190013017),(993,114860719424487788795879453),(994,11806208973589243494429),(995,3383667),(996,837755300987248698),(997,136903426154641),(1000,106114483200145),(1001,14832738480),(1003,1121502422235340957),(1004,36574286084320138245832736),(1005,8634076139426088599690),(1006,135796196319257),(1008,8671005638774582501510),(1009,1040430481714544807),(1011,3416445),(1012,1562766664964194318),(1014,932341341542989959),(1016,3039553),(1024,711654513232846881),(1028,76473634983214576811262130),(1029,9187586567820849619097),(1037,1117015867252736089),(1049,1139539913844727977),(1068,113262583988288),(1069,9335174024612338466894),(1070,4746660796834223812506897494786220),(1071,76171514222283409394630828),(1101,15705358542),(1107,128658297241686),(1108,7896134288640320413774),(1115,128658296782878),(1116,138554170458236),(1123,14832836817),(1124,999912930287362190),(1125,3383583),(1126,2629919),(1127,9150621011629736509529),(1128,1062978719843991756),(1129,1288061931168718870),(1130,708176662734954054389416337430),(1131,8670969627573977489550),(1132,139102986313901),(1133,11879637135),(1134,19647110820264355939139598),(1135,3449209),(1136,3088705),(1137,1094503917638443206),(1138,1112498519569260690),(1139,128108541042822),(1140,869297544836153497),(1141,83022926962826),(1142,1135033556780458077),(1143,1121529913046163637),(1144,134702725243034),(1145,16712015974),(1146,1058448728514674830),(1147,8191075032089131901070),(1148,869295894964723857),(1149,1288061931168718862),(1150,10551974495063806042126),(1151,1008911880251637793),(1152,1040428282691272873),(1153,1094477525801844870),(1154,106114953126060),(1155,76171477328801312108126386),(1156,109962371203209),(1158,129204361732235),(1159,9076897096180008698041),(1160,139104596893867),(1161,19647258443765338347929626),(1162,1013416029701955726),(1163,139103993348298),(1164,19647258394216945615552526),(1165,869296444452176025),(1166,8302034746649273958553),(1167,113811198918801),(1168,842269349062525062),(1169,106115557187752),(1170,123709555335328),(1171,15503966423),(1172,103366643761299),(1173,8191286710067912761498),(1174,716152614698442886),(1175,87420771614766),(1176,29319845682366284873023505),(1177,16712015951),(1178,2892097),(1179,139102181105837),(1180,106115221495968),(1181,1013431976446206112),(1182,1139516821281800360),(1183,3121473),(1184,10470006877),(1185,102814874558598),(1186,3383643),(1187,194069976924186),(1188,3394534208924291514397),(1189,1292566082363932698),(1190,38884584306339803112872212863633317910),(1191,4612208481068501950493),(1192,3579028674007930372125),(1193,87421711769734),(1194,1139534415280070816),(1195,1040449725382910154),(1196,1139534414675976345),(1197,139103322218696),(1198,1139531664957218976),(1199,106115288629401),(1200,8302034753246746378393),(1201,36574286084320138514333728),(1202,7600761203478323535903),(1203,963857192078991494),(1204,3449175),(1205,2810143),(1206,26599578080260235488083990),(1207,3088727),(1208,869290946961080477),(1209,1139516820342284448),(1210,136353803935833),(1211,136354475982937),(1212,2892119),(1213,8191286701821508403339),(1214,869297544232173721),(1215,106114953126063),(1216,932341891634380959),(1217,128658297323616),(1218,8191075032088930623635),(1219,8191196629828960985235),(1220,1139547611231617208),(1221,67101286662871968906264634),(1222,869297544769192109),(1223,1139516821147631770),(1224,103366643826827),(1225,102815008776326),(1226,29319845722916825407553568),(1227,1058448728581857446),(1228,1062978718233223343),(1229,932341340804694166),(1230,106115490054319),(1231,1094504467595583658),(1232,16510623951),(1233,123709890895996),(1234,3416411),(1235,2842967),(1236,1117019166257815752),(1237,1135044010932404326),(1238,1139547611231748312),(1239,1108012515215138985),(1240,106114483224733),(1241,139101174341792),(1242,68009899709672679297040544),(1243,15503966322),(1244,66801121396443998319747208),(1245,126457662914590),(1246,128656686170142),(1247,1134992872366907451),(1248,8929061886975671803965),(1249,113262583087151),(1250,1288047087694618638),(1251,1121524414145609758),(1252,121508115734677),(1253,126458200178774),(1254,116560246309013),(1255,842269899086766219),(1256,9187482957539481845929),(1257,1117022465396441256),(1258,8486340030308973068315),(1259,14564270256),(1260,12953485489),(1261,138553498763357),(1262,129206173802669),(1263,8523395675534191083655),(1264,136351858401432),(1265,11806208971939372072977),(1266,1089974476467503274),(1267,6494024117452704669832),(1268,1135037413930442924),(1269,1135035764528513196),(1270,9298212957179056849065),(1271,9335169520462418518216),(1272,76171477274750966398550184),(1273,968361341596418201),(1274,136352328261805),(1275,7084382987553988771984),(1276,37783211921949166198521888),(1277,9298010295746184970396),(1278,7932816108707785031814),(1279,118208171532426),(1280,102816753819802),(1281,16712130646),(1282,98967926169768),(1283,15200409883151800991773),(1284,8633918497494601515146),(1285,869296994677686418),(1286,1918659564040838266886),(1287,1121532112740901034),(1288,1117028512710705267),(1289,455616342022563348727372857480),(1290,455612715245090992391564951686),(1291,10403111055),(1292,16577650802),(1293,16576823382),(1294,117657945956491),(1295,67103278911232480233242763),(1296,135803042070695),(1297,8191291231259122057351),(1298,13651153631026661179442),(1299,8633913992245169733770),(1300,9298028310144627318940),(1301,14228791503),(1302,968387730076852359),(1303,129207784136843),(1304,129207784038539),(1305,1589837195895308344),(1306,139103993348266),(1307,9113623928597871190151),(1308,9335115473968086614172),(1309,1058448728581857422),(1310,849303339624973870246088081440),(1311,139104597401820),(1312,711654512695975969),(1313,788225053687013522),(1314,67102245961128243788775583),(1315,16712130787),(1316,1117027414004408500),(1317,139104060407989),(1318,999912930287362246),(1319,103915594293390),(1320,96218677321870),(1321,1035924132972388494),(1322,9335169527061367455956),(1323,999912930219769991),(1324,134706416214162),(1325,87421443301514),(1326,129757875929289),(1327,9335174031209408372924),(1328,9150688575525389566132),(1329,1013416029702013078),(1330,9187573050424897667240),(1331,123709823844559),(1332,1139544860908855483),(1333,1108012517094449353),(1334,932336942758183047),(1335,7084252354570109820987),(1336,121510599164104),(1337,936862535503962271),(1338,118211393175753),(1339,1117022465396703432),(1340,134704738697416),(1341,123709622509772),(1342,7084401006900703273116),(1343,9076766471994505019527),(1344,8597223194671170576526),(1345,136904298930380),(1346,9187573052624927842478),(1347,1117021915640619181),(1348,8929066403223441719442),(1349,1089973925570625682),(1350,1139547611231690973),(1351,76171514222288910174322900),(1352,13872496542762007986201),(1353,9187586552975899041952),(1354,557140120957332356184436490374),(1355,932356186829086879),(1356,123708951314630),(1357,106115020226720),(1358,101716906614956),(1359,9150454358654194024600),(1360,15101231313),(1361,8191070527389724500113),(1362,76170628670472686065156252),(1363,74961702850856956909060248),(1364,123709286916241),(1365,869297544030929050),(1366,1013431976714641568),(1367,139104059367485),(1368,76473229069259516830630032),(1369,977398780709625990),(1370,792729753094414482),(1371,1013412731167121555),(1372,1121531563521802409),(1373,79167991570447),(1374,95667175546895),(1375,1135043461982658740),(1376,129206576562349),(1377,3025599326898532638734),(1378,10551929440923711389721),(1379,9298023808193931870364),(1380,3394534208372723671062),(1381,16577749207),(1382,139104597278893),(1383,9150512885652569923662),(1384,869298093786652817),(1385,15101206544),(1386,96218878656654),(1387,1135035764528881872),(1388,122606217748563),(1389,1139516821147631786),(1390,136904701509808),(1391,1544788004408262688),(1392,29319698144468883111936022),(1393,869297544769020057),(1394,136905574113464),(1395,123709622419609),(1396,13960085609),(1397,13959503921),(1398,931027631282565655659077173273),(1399,12765628834749975093277),(1400,8523206506205483950226),(1401,134702725243050),(1402,29319698112917294823981078),(1403,29319698112917294823981070),(1404,1108019114164265138),(1405,10551803339584254976022),(1407,711654513233231905),(1408,1040449725517127830),(1409,1558314197057093658),(1410,999913480378343563),(1411,105563720261665),(1412,1562802403186245664),(1413,3579082729849385910298),(1414,4280162592940008030282),(1415,9298023808193931911324),(1416,9076838540037124898950),(1417,1108009767711449202),(1418,5866758253904959512718),(1419,26599578134303431016497166),(1420,9076838540035916923015),(1421,1139516820946149533),(1422,8670987639222433071242),(1423,309517654212968340240143351840),(1424,126457663193152),(1425,9187586568372015005905),(1426,1589839395724034140),(1427,810744151604002958),(1428,1121531563521540265),(1430,1058459725509836934),(1431,9076888077435143315591),(1432,999886538786586657),(1433,609136020754362200886062203080),(1434,999913480378728583),(1435,8634076139976448901318),(1436,123708951314567),(1437,1013416031648391321),(1438,69521425946094587946287304),(1439,8154420235271450837128),(1440,3025599326898532638742),(1441,9187586561222571843753),(1442,1121520017039089872),(1443,1067476821644869837),(1444,1121523315976634537),(1445,1121498023584923801),(1446,73450914556265487358607560),(1447,74357498236005668575887560),(1448,9076838540037728886919),(1449,136905574113496),(1450,69521425946094587946270795),(1451,1139547611231781084),(1452,75264340192681429619605711),(1453,71032878418060948539039944),(1454,940909694565930950099722534969),(1455,1558296053571608607),(1456,29319845722928921377816598),(1457,76171477315286115515269330),(1458,1013428677173059743),(1459,9187482970183597129881),(1460,1558308699163516954),(1461,1139547610761928917),(1462,1139544312227045589),(1463,999915679401984198),(1464,106114953126056),(1465,1062977068361744552),(1466,1139539911898521775),(1467,1013431976244936864),(1468,4611978784841914384415),(1469,869297544366366874),(1470,9076892583233458749586),(1471,8634008580482332352650),(1472,98416425255046),(1473,1040455773166624934),(1474,1418702609883824188),(1475,136905037242576),(1476,10551893412126692425745),(1477,968387730009702535),(1478,1135035764528775372),(1479,563009332015751197),(1480,1121529913381945557),(1481,67103500276667713489895563),(1482,1089973925906169995),(1483,932353985255563403),(1484,11806208973588706598929),(1485,62266653421680964301078556),(1486,968376734960574611),(1487,9076897096180008927444),(1488,1013431975707648145),(1489,1053937981860438159),(1490,71334297747781722267123744),(1491,123155906043937),(1492,1288115257482665998),(1493,102265051635847),(1494,1288077324264382489),(1495,9298280538115193675984),(1496,1139540462862344379),(1497,1121529913382019285),(1498,128108608258220),(1499,1711498158918238300),(1500,563013730599133213),(1501,37783396492984787405086745),(1502,136902151184556),(1503,157786093273114),(1504,136905708437688),(1505,569519521350406864456052703371),(1506,4746653366775841286068112920764616),(1508,9076838535089524097190),(1509,1139544860908806301),(1510,37783396492972693918031889),(1511,87420973490319),(1512,36573216146123571549315086),(1513,1139539913509290188),(1514,4021867635813772754988),(1515,65289853400915678606860424),(1516,916178996508921049908308009042),(1517,999886538719502471),(1518,4381495706021261461097490666356870),(1519,10551929440373620023313),(1520,86748101947868244244430873),(1521,106115557032093),(1522,869298643810885777),(1523,106115422855328),(1524,103916265373864),(1525,9187519004480456212680),(1526,9076798001589942689875),(1527,1558314196050108445),(1528,139103993299125),(1529,3039579),(1530,3579064712150798041117),(1531,9003105586046356021395),(1532,1062978719844114637),(1533,1062978719844114638),(1534,130873820743436558292697102),(1535,8965964399368870363290),(1536,12986944727638820380743),(1537,8523413693780991524998),(1538,2332729673507802039258934562644000),(1539,9335151502765642449052),(1540,139103053611165),(1541,9335115477815303315601),(1542,1139540462862213293),(1543,128656686399546),(1544,9335169527061367455961),(1545,11806353092076122865689),(1546,106115422945453),(1547,26297162157915291007500302),(1548,1108012517093924999),(1549,8671019180364488376496),(1550,127008761372873),(1551,13872514559911175979064),(1552,999912926259847243),(1553,106115489857681),(1554,9187573052624927908041),(1555,73753441168080974107852985),(1556,15839338695),(1557,139103993143472),(1558,1121525515335368909),(1559,123708011552925),(1560,1094504467595583690),(1561,1135035764461404329),(1562,14966579278),(1563,9334921797192064958609),(1564,139103993143495),(1565,37783211944482009621430304),(1566,9298212977522102575246),(1567,134702188298408),(1568,1121531562649469094),(1569,8523368657784717525126),(1570,1108012517094400166),(1571,1139516821147566234),(1572,9113795087927726661802),(1573,8966180598543021744334),(1574,29319845686869884500394006),(1575,139103993274569),(1576,58337644507935618977054880),(1577,846779546028187787),(1578,1121529912375124149),(1579,9076843046387410387112),(1580,68010268703105896915665053),(1581,12618090917005236035663),(1582,16309346526),(1583,139104127402031),(1584,1058452027854921882),(1585,123709823836320),(1586,1135035764461666505),(1587,9335110970919423123616),(1588,9335142501613433372873),(1589,1139525068424331343),(1590,534854176828936409132123234440),(1591,1139514622124433576),(1592,139100906021032),(1593,106115221364881),(1594,1589839395187032124),(1595,37782916796570231252451357),(1596,139104597278925),(1597,76171514222257020578660521),(1598,16711999710),(1599,4746593934771482866471222947078158),(1600,129207784562893),(1601,14228791441),(1602,1121523315976560841),(1603,136903761952921),(1604,102816485367922),(1605,1121502421899804825),(1606,9298280542513240187096),(1607,9298280544713001599177),(1608,8302034751047723122845),(1609,1139539913106604205),(1610,1121498024121827481),(1611,9187586561773535764633),(1612,1121523315976634542),(1613,11806479192865622130720),(1614,11806479192865622065184),(1615,7637740269920173834383),(1616,1139547609687875765),(1617,9298280544713001541833),(1618,1040445877024710791),(1619,1135041812513849533),(1620,139102986281117),(1621,1139539913106366621),(1622,1121526064688652457),(1623,1139547610426310825),(1625,7084346957107501006992),(1626,5132029055486026292725938774466764),(1627,1139539913912099028),(1628,139100905865373),(1629,37782510927659966658904096),(1630,1139516820207952017),(1631,1058473470882119885),(1632,616563959642325039907743424544),(1633,1121529911972421813),(1634,53199119357155448965939336),(1635,139104597016749),(1636,869297544769167533),(1637,932332544577454225),(1638,1044962122311327951),(1639,8191286701821508403345),(1640,69521536640073127620591777),(1641,1058462474557808840),(1642,900817241917956230),(1643,1049465171377447046),(1644,136905037054153),(1645,999913480378474635),(1646,129207784546474),(1647,9335169523212271427798),(1648,1121530463943221474),(1649,14020088512500852293692),(1650,36574286124867380446691360),(1651,8965964399368870273158),(1652,123160135016604),(1653,8228189223007846523046),(1654,7600896314770914394139),(1655,1135035764528619696),(1656,121510599155912),(1657,9187586567821520969938),(1658,1135035764528775371),(1659,1121523315238363341),(1660,8670969628123868012742),(1661,12987070831177165439005),(1662,102266997989527),(1663,139103993274572),(1664,136903157817513),(1665,1121530462600822953),(1666,129207784284330),(1667,9298276040561604960416),(1668,114362162716832),(1669,869298093987979421),(1670,129757875806377),(1671,1094477525197996179),(1672,3394534208372656488462),(1673,5132061245554157059709219137339530),(1674,129207784399021),(1675,2332739578539458082275106189066272),(1676,623989790068512244248981635227),(1677,12987052816778589241376),(1678,1135035756072149085),(1679,869291496649851040),(1680,133055471313042),(1681,1040450275608486035),(1682,1040449725315375251),(1683,134702590951592),(1684,16711925874),(1685,1139547061408727245),(1686,1121523315305160857),(1687,8191142586633432539271),(1688,32342160231402857809788942),(1689,871585959134056320822714048544),(1690,1540294300385599510),(1691,1540294300385599558),(1692,309521584070535900715876286496),(1693,73450877460084016599351430),(1694,34759864332708323501744142),(1695,4243165515952637394966),(1696,846779546095444138),(1697,1139532766079738057),(1698,9335174032858675609781),(1699,1139547609687883957),(1700,134705007132872),(1701,1139544311153000629),(1702,1139544312226742453),(1703,1044956623813607624),(1704,1139544861982597307),(1705,1121520016837714127),(1706,8671019177616581730510),(1708,846779546095444141),(1709,1540294300318351382),(1710,1049465168827113642),(1711,106114953126033),(1712,8191286701821508370577),(1713,76170960756886063776391339),(1714,1558296054108479517),(1715,1108019663920054386),(1716,103916398977117),(1717,88521356574736),(1718,1687659),(1719,1917134),(1720,1687599),(1721,9335169527061300076717),(1722,9335169527061367193780),(1723,76170886767241738124050478),(1724,842272098110234792),(1725,1058448728715944075),(1726,725166957691379728),(1727,716155363745603673),(1728,75264561558121061325463728),(1729,851283145454321821),(1730,103916399558813),(1731,11806479223652350337056),(1732,9298086840441269624910),(1733,37781330205425513064038426),(1734,129205167022126),(1735,9003105606939492958393),(1736,123709890822301),(1737,8302034751047790559389),(1738,8191196629278802469006),(1739,102816485294234),(1740,15200409883151264120861),(1741,96217938935951),(1742,9003105606939492958388),(1743,74357461319992925412966534),(1744,9076892588182670459046),(1745,9076892588182737838246),(1746,102816753819818),(1747,101716571013289),(1748,9335142475223274987690),(1749,121510397894802),(1750,1139547060603052205),(1751,7084234306634415071249),(1752,1139539913509036205),(1753,842269349196808334),(1754,138548934877277),(1755,1013397337601654926),(1756,127558450053296),(1757,16711925975),(1758,10469777501),(1759,139103993397424),(1760,8486335536606225973407),(1761,16309272791),(1762,68010268631032906560807060),(1763,6826106051974229491854),(1764,851283145991192733),(1765,16912228445),(1766,8302034751047320412305),(1767,9150512881256066981969),(1768,8191201148272062488715),(1769,101716906614955),(1770,1139547611231781052),(1771,10552375365456609140758),(1772,126449676312647),(1773,435806883542358030672054009992),(1774,8670987641421523443850),(1775,869293695874416782),(1776,1108009767241400434),(1777,1058470170803527855),(1778,9113745542284175786150),(1779,842274846889312426),(1780,138553297805468),(1781,9298172445125053251740),(1782,1116998823010738328),(1783,102816350888050),(1784,16510623959),(1785,544755279439118145865691332752),(1786,16577781874),(1787,76170886767241738325426342),(1788,127558450012336),(1789,1013432525933666450),(1790,1040428282691043463),(1791,9076838540035648512135),(1792,71334261102031692769755288),(1793,842271545871089778),(1794,96768768532615),(1795,130304208887976),(1796,98967926202536),(1797,12081045550),(1798,1139540462124204220),(1800,130304678682797),(1801,129207784300717),(1802,1008923428546789520),(1803,129757942849705),(1804,8633913992795529773222),(1805,1053944579802652841),(1806,65289410570967669760229521),(1807,1139516821147680944),(1808,1135035764461805769),(1809,136905037242544),(1811,1013431976714764500),(1812,139104597401788),(1813,76473745668173272511553720),(1814,1558304301116940314),(1815,1540340481685913687),(1816,1094503917571219657),(1817,9187586561224450891945),(1818,7896161342680993431751),(1819,74357498236005666092597415),(1820,102266662445191),(1821,9298122867041077305433),(1822,1067482319941329108),(1823,1040427732398391434),(1824,139102986395821),(1825,1121523314768380072),(1826,128108541042835),(1827,136349643120727),(1828,1117015863091470423),(1829,96768768655499),(1830,626464157735231702525732356240),(1831,1013431975439237273),(1832,128104850071694),(1833,4746653364357731243776642494054534),(1834,1135044010999939241),(1835,842269899086880907),(1836,846779546430816403),(1837,846779546430857363),(1838,8634098642579275219111),(1839,1121502421430018193),(1840,842274846687944858),(1841,6936818041062713122950),(1842,102265050619931),(1843,9187586567821923385525),(1844,1121531013027692725),(1845,1062978720179241074),(1846,68010268698602847581364384),(1847,8302034750498034778272),(1848,900812294585450633),(1849,65288783476248604570755208),(1850,1139545409590984885),(1851,1058473471284658290),(1852,1008911880251736097),(1853,554662729721712285920464666768),(1854,1008925627905581208),(1855,128658297012282),(1856,106114214731921),(1857,136905037045961),(1858,1058444880223993998),(1859,135804921208999),(1860,999905232698990749),(1861,128657693171867),(1862,1044958822836592785),(1863,138546586230899),(1864,851279297364951182),(1865,8744765612167649624208),(1866,1049437680969285774),(1867,16510476447),(1868,9150454358653925695640),(1869,11806564761258609205280),(1870,1008893188151312417),(1871,8744810635517526139046),(1872,130305752514731),(1873,579425459811504062688765771947),(1874,7084252339176946802713),(1875,96768768565387),(1876,6494042131852153766027),(1877,12802603403636021887036),(1878,9076897096180008984790),(1879,9335110971466762797228),(1880,113812943659143),(1881,37783396492984789082775574),(1882,8191291231260732743815),(1883,14020088512500852023325),(1884,1558304300445851674),(1885,8670960612126774755392),(1886,1035945026109628550),(1887,1058449279075877039),(1888,711654513434615946),(1889,1058442681200779430),(1890,106115221545021),(1891,7711671356454748782744),(1892,130302598029450),(1893,62871780364736984255660168),(1894,74961997935707891241967775),(1895,846779545692528779),(1896,7600770212331275804806),(1897,8707921672962047344783),(1898,103366643605651),(1899,1139539913106530491),(1900,1058473471016042667),(1901,11806767466672885719072),(1902,1139547061408465069),(1903,1292596320880222230),(1904,1135041812513841332),(1905,136347831410803),(1906,136355683213429),(1907,7490224873471770607772),(1908,136353804386393),(1909,16711950551),(1910,15101321294),(1911,846779546095444074),(1912,16980484202),(1913,12618117945200002408470),(1914,76473745659151227903410351),(1915,1121531561172869304),(1916,8670987630975357599883),(1917,8486295003659353809030),(1918,8671010152272834715817),(1919,16309215439),(1920,9298280542513239957673),(1921,8302034751046783672473),(1922,1013416031379914905),(1923,1013416030842986649),(1924,8486295003659689410694),(1925,1139513522210095258),(1926,846779546028318867),(1927,70729023428980979902242951),(1928,86871888060443),(1929,15705358383),(1930,1916975),(1931,1917102),(1932,10551893412126692392977),(1933,117657944973335),(1934,117658348617751),(1935,123158188507169),(1936,127557241798801),(1937,869298093987979409),(1938,5111721881337825933207185560600721),(1939,2398328957001978265617),(1940,5821668117791996939387748397580320),(1941,114910240563337),(1942,9076838540038265757831),(1943,15705161775),(1944,1013431426757140633),(1945,102266662445195),(1946,869298093920878737),(1947,96218677239953),(1948,133606166765775),(1949,1013424278857834649),(1950,792729753027199111),(1951,14967038030),(1952,1013416029702013070),(1953,6457081089160232771719),(1954,11806461196059701379097),(1955,8744598960837414461610),(1956,98967926202513),(1957,71032730677460326759514268),(1958,1558357077674909727),(1959,56825306493165181198278795),(1960,8191142586633432547473),(1961,1103487474238554264),(1962,1058470169058599051),(1963,864776896872423488),(1964,70729798237268071574225031),(1965,9187586568371209437337),(1966,9187573052624927580329),(1967,76171514168240217020301483),(1968,129757473013905),(1969,129206509478058),(1970,1013428677307007121),(1971,8302034751044568981649),(1972,1013431972486389905),(1973,1013428677306998937),(1974,716158662683549838),(1975,9076892583233727119506),(1976,1013431976446263389),(1977,127007083323537),(1978,1121529913382019281),(1979,96768768655375),(1980,579425760714622238660811366566),(1981,128657222451279),(1982,9335110970918752059561),(1983,963885233048445062),(1984,1441249191900184608),(1985,37782510891627869292978198),(1986,106115020251311),(1987,1139539913844588713),(1988,139100033491101),(1989,792725903058739334),(1990,8302034753246545051801),(1991,57128423450335020332531856),(1992,37781330205429910439452686),(1993,1139547610426310869),(1994,1558298802887548957),(1995,126458871267424),(1996,1121530462130741401),(1997,9187586561772730384537),(1998,136904298799280),(1999,1121520017173348512),(2000,1013431976714248337),(2001,1139547611231649980),(2002,1139512972722692265),(2003,1121518917258649753),(2004,121510599196848),(2005,127557241938065),(2006,1121502422705283232),(2007,1860055372090916890),(2008,9187491980683266064544),(2009,9187491980683265704093),(2010,1139547611365777615),(2011,8486186877131357364311),(2012,1139544311153205436),(2013,139103993200816),(2014,1013431976714698841),(2015,1139534415682797728),(2016,1032516350667594072066718392351),(2017,609139950242958847791714320518),(2018,129206173704365),(2019,139104060121269),(2020,14967038048),(2021,129757875871889),(2022,707145415577936006),(2023,129754788659369),(2024,128107333386409),(2025,9187491980684071370912),(2026,67708074110142646372671631),(2027,76169411027718040785748122),(2028,133056612122738),(2029,76170960752404454381551783),(2030,128656686448704),(2031,15705161902),(2032,14967037982),(2033,9298023808193999020188),(2034,1135043453593067613),(2035,1917007),(2036,9335174031210079502548),(2037,792727003308638254),(2038,106114147655696),(2039,136903157743785),(2040,134700644655253),(2041,1134986277444886544),(2042,1687726),(2043,1134993974026280990),(2044,127556302250144),(2045,711654513434574991),(2046,11806461178465904492561),(2047,14966579286),(2048,1425511),(2049,1884334),(2050,1562766664964218894),(2051,86742825904327641916506138),(2052,106115489833105),(2053,1121531562649387192),(2054,14966972446),(2055,128105185681579),(2056,139104462839981),(2057,1589819052812451862),(2058,37221467092992625997538047978169950225),(2059,34759864332723166975877142),(2060,10551893430268634284049),(2061,436893146400661518),(2062,8966176092743833985205),(2063,65288156192370657376403591),(2064,129207449002157),(2065,1094498969231794357),(2066,869297544567718041),(2067,869297543963713689),(2068,10552375365456609140750),(2069,86445058939785592957034518),(2070,7121285480151480795289),(2071,9076838534540707881110),(2072,1008893188419747873),(2073,136904701509805),(2074,1135035764461543593),(2075,869289297358069913),(2076,616564568016516616730908983448),(2077,435805674616520401644369838214),(2078,8191286701271417012363),(2079,1099011915513651410),(2080,1053939631262097546),(2081,1121525515335106733),(2082,869290946692645017),(2083,8302034746649475285145),(2084,138553901826172),(2085,1035907084434268175),(2086,9298167937122211668057),(2087,128658296766492),(2088,8633724803119682150415),(2089,130872714015405558066536474),(2090,70730351738687069399425195),(2091,584378731125893080478945517743),(2092,869298094524981421),(2093,869295894897729693),(2094,4239479217460481894408915371786376),(2095,1139534415682609309),(2096,3570137421548684402711922130141318),(2097,8191196629278802469009),(2098,34760196378635486537949206),(2099,547232367410423296172934414472),(2100,9335160520410459185330),(2101,56825306493165181198278796),(2102,8486367051903113371681),(2103,128658297061440),(2104,96218677125259),(2105,76473708765686172845818030),(2106,74962034928283478948176070),(2107,9335110971466964222126),(2108,309521584070576447957808676896),(2109,126457663143994),(2110,1108019114163789971),(2111,114912589373578),(2112,1008889889078911009),(2113,104580717400720310513418266),(2114,544756790596415182150296567953),(2115,788225053955448971),(2116,96768432914478),(2117,74962071799252529188569295),(2118,9335065932723656450247),(2119,4564091871487704361947860422541448),(2120,7600743172038122463310),(2121,932333094467477639),(2122,918831641232777354),(2123,611613108910067218692724342922),(2124,8302034753247350349977),(2126,8486344543253510054022),(2127,9187591041181961060522),(2128,74357129233564152391934153),(2129,623996740321928744308330168472),(2130,534854175943384603354314457224),(2131,10469466139),(2133,113259361591311),(2134,68010268680557109231984785),(2135,1558296054108479519),(2136,3394570237169742635030),(2137,66496823753066854013345931),(2138,8302025739450220486801),(2139,8634085138372831223839),(2141,128105521250476),(2142,8265069192107898028065),(2143,8634085111984552419361),(2144,9187347838004714799261),(2145,515019629558787757286078234649),(2147,8191223650876633850006),(2148,105563317608481),(2149,968372336846889098),(2150,8302034753797106163869),(2151,113643639274792352479641625),(2152,138553499295945),(2153,1121529913381945525),(2154,136902151053472),(2155,67708074110159690749141139),(2156,106115020095633),(2157,71032730844113305054175407),(2158,67102356695636981086159007),(2159,710651940453395200592946094111),(2160,9187491980683265974429),(2161,869293695404605597),(2162,869290946088640665),(2163,106114617417881),(2164,14315218372491477352488),(2165,15436726446),(2166,128657894522976),(2167,1425515),(2169,616565474452622405421827236009),(2170,1017936124017287282),(2171,1121518916453343385),(2172,1558308698827866138),(2173,1139544860908789941),(2174,9335174020214560587957),(2176,11879653422),(2177,1139540462862172328),(2178,15101321302),(2179,1121530463406317793),(2180,121509860958346),(2181,76473745542066435026985131),(2182,103915929821352),(2183,1121530463943196888),(2184,96768433111086),(2185,1089974476467544234),(2186,626472924513657430167243948216),(2188,9187586561773535887529),(2189,9187577554574280925337),(2190,93469629595694),(2191,70730757630107635750109385),(2193,544755278406032920444407013520),(2194,136352327991353),(2195,1139547061408768205),(2196,9335065933273478963345),(2197,9335065933273478979729),(2198,1058448727910498350),(2199,4381525415372983356216728001593480),(2200,76473745681697815893098712),(2201,9335174027362124439768),(2202,76473598035676636861104336),(2203,76473487373226593046085793),(2204,136903157948592),(2206,15705358510)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2536394 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd8413582651299 0xd141c08561147e 0xf04837475d866e 0xe8c6eb88cb0eda) (w 0x1d741af8cb9048e 0xd141c08561147e 0x2b34123475d866e 0x1afc78e490b8ac2)) (q (w 0x1d744858ab906be 0x1274420833711fe 0x3ed43838e2b0942 0x19c442d86d50ac2) (w 0x181470b86ee8dab 0x239c5d58a6c8ebb 0x217483b8ed305ae 0x1c0433085c90b2a))) (q (q (w 0x262437586ef0d7e 0x91c19b83b1073e 0x1d7638086ff0eba 0x1dd41e086571115) (w 0x7640f1859f0f5a 0x3d467e862d08da 0x161c34485c70636 0x3704515885709b2)) (q (w 0x1c044c486bb068a 0xaa443482af048a 0xe0437f875d0746 0x1bfe24e8595090e) (w 0x172451a89812279 0x1d7415482af0dfe 0x7740a48a1c8dff 0x16540018057207a)))) (q (q (q (w 0x260432f8e0c80af 0x172451a913d0932 0x38323aec6ff14be 0x28843ed485d8c72) (w 0x445416b805704ca 0x29c35f8fb52216 0x126442e85950e1e 0x2c8c35f8ea280af)) (q (w 0x15c7da8e0d198e 0x126437f875d10ba 0x3ed438340578b2a 0x191c32f8dc68dff) (w 0xcdc38786d90e06 0x16540538fb51c56 0x3c4c7da8a3e8db3 0x1b6637f86d910ae))) (q (q (w 0x158436c405780ae 0x216c33886d500ae 0x189c22688d080af 0x1b661768d588dab) (w 0x28d481082a90e11 0x15c43246ff8c8e 0x1d766d286ea80af 0x8e242dc58f2255)) (q (w 0x104c2f3490b8512 0x1bec5cf494d969e 0x16343868c4b0ae6 0x442252fc5c50b16) (w 0x46c2794afd80be 0x408c3f14b2b8a46 0x436c02d8ef9149e 0x16342e287ab0e8e))))) (q (q (q (q (w 0x1d4c13d4bc78512 0x7bc562427b8866 0xcfc19886888867 0xe6411347538e1a) (w 0x32c62508666844f 0xa2417b8c511a81 0x278c485885698a3 0x19842eb82d09973)) (q (w 0x24401780d499fb 0x39cc0d28a009aaf 0x6960358ae7216a 0x4aa4c2c17d1309) (w 0x2b8a095ce4f1b22 0xcec1b14ae386b2 0x17f43344dc78dc6 0x1ac25380d69c1f))) (q (q (w 0x2408081b2894f 0x44e27381129c2f 0x38961ee841b225d 0x287a3bcc3370ef1) (w 0x350250fc2931746 0x2e8e13e839705d2 0x100a715c3551ccd 0x3d4c3764e678042)) (q (w 0x32436c4ea38dce 0x3d4e118800a9df3 0x2be47dac0f70991 0xc54811837b0d1e) (w 0xb542bf82d08d1f 0x408664389888aff 0x3732811c58f0015 0x15067d0895b0a82)))) (q (q (q (w 0xa9c1598dd52225 0x426e12887ec9b9b 0xb5c33484710bd5 0xe7c5798704a153) (w 0x43167e38d74a173 0x256c2b985fb1b71 0x97e12f87b6a1b7 0xb5c2f584131ccd)) (q (w 0x1ede2fe824d1c1e 0x3d1e3328f4713d5 0x29c5bf876b05ad 0x4ae112812a8ed7) (w 0x3542878c8db0905 0x165424150ff8d5e 0x18e42fa510b812e 0x17d67e38da51402))) (q (q (w 0x2fdc18a8dab0a69 0x136626c8fb4a22b 0x171a7daca3319f5 0x3d1a88bc3790512) (w 0x61c0554f479ac6 0x3a9e16a8ea7156a 0x26bc16b842f1ccd 0x2672217c2471cba)) (q (w 0x12e475c4e6786a6 0x3ae6437886510da 0x447a890cc2912b5 0x41d288fc70d07b6) (w 0x44ae38686c50a02 0x1c3459e844f1789 0x44be227847c978b 0x2cf289dca5b03b5)))))) (q (q (q (q (q (w 0x1c342e38a770c3e 0x2bb289ecacb148e 0x21c289fc76d0faa 0x2e028a0c86b0d7a) (w 0x450e47a84d50046 0x1c3a12fc29d04bd 0x374c1e75145839a 0x197c7024dd387a2)) (q (w 0x120c24286231a26 0x1e2c27a83e910ca 0x29a42b0859d0f42 0x1b0433c886b0e0a) (w 0x374c0f181cd228a 0x946238115062a 0x747a088690a42 0xdec86588671702))) (q (q (w 0x344e52d88130736 0x18e41228f85143d 0x432c18f8a590e0a 0xdec0788c471a26) (w 0x1b1444d4a1f8736 0x18450e828d090a 0xdec07888e5143e 0x72c386839b188e)) (q (w 0x17044364a1f842e 0xdf41bd828d0616 0x21c47728ce30702 0x1b0c35f8a1b10d6) (w 0x170650e84ed0d8a 0x454865878f10cd 0x1f1c3d187e70b82 0x204c3ee8cfb0f42)))) (q (q (q (w 0x87c434857103c6 0x287c43982111056 0x280a2e0c86f042e 0xe0483c88710f1e) (w 0x15c408a85c106f6 0x78c10b88130fba 0x844415821f10d2 0x170650f887310de)) (q (w 0x8fc1a586991521 0xf9c032844b0c6a 0x2c0c25d816f0e36 0x120c24284870852) (w 0xfa401583e310ca 0x21c427984f507da 0x1b0435d8a1b10d6 0x251446f85c10cd6))) (q (q (w 0x1e9c3d2872f0f16 0x15c467d87ad0f42 0x1c3408a8a1f10e6 0x86c3fc81cb03c6) (w 0x21a43ee82111056 0xae10b8813043e 0x121421481710ab9 0x1e2c4a284f507c6)) (q (w 0x16720b7c8610e1a 0x184242434b8fba 0x4bc096850b0012 0x1c3408a816f10ce) (w 0xfb632a886a87cf 0x12ee433844b8d8a 0x21ac62e878f10dd 0x1c3425d84f507d2))))) (q (q (q (q (w 0x18c22e0c8130fba 0x2b2c097812d165a 0x21941f3816f10ce 0x20ac0e581150b82) (w 0x1e2c01587dd0422 0x85c409834b0f42 0x5be0f1821f10d2 0xe24772876906d9)) (q (w 0x9e4319863910e6 0x2b2c36186310c4e 0x29da1f3ca0310ce 0x11a41f887510c46) (w 0x1cc259850f07f6 0x7042af8013022a 0x1d9c391879b037e 0x170621486c50e1a))) (q (q (w 0x30ac24c82c90905 0x1c34286863587e2 0x3f3c4e9450d8d8a 0xe2443182f7133a) (w 0xdb41c0850d10e6 0x1b1450182790c46 0x369c2bf450d90ce 0xe2443182f7133a)) (q (w 0x299c43446998702 0x2c0c00985610e47 0x1bd43f289450aba 0x18cc4398ee50d32) (w 0x1b0c3628629146a 0x10a450188671596 0x1fe40fa88688d33 0x78c0498013124a)))) (q (q (q (w 0x219c34c850d0b82 0x29ec53340939406 0x21044ff899a8b83 0x10dc80080930ed3) (w 0x1e9e43386c510d6 0x28844a982651451 0x2a5c09682d71336 0x28dc15e845d125e)) (q (w 0x69c275492f85ee 0xf4c1e68a290352 0x288412182650d66 0x1c3424282d70a02) (w 0x7020d3c2f70d86 0x78c1c085019296 0x1c8a4a5c3d3079a 0x1b4400985610a4a))) (q (q (w 0x1ce43f388df0de6 0x204c0f681c10e6e 0x1fe44a5834512be 0x21040d380730132) (w 0x28dc00484c1125e 0x218c43982f71dca 0x9e41f086330c72 0x18c453a862707ce)) (q (w 0x320450188710d86 0x219c565862b1c26 0x28b20d3c3670e1a 0x20ac38489530336) (w 0x21a4581856910e6 0x1574009856114ce 0x143442087670f36 0x1e9c34c80930c46))))))) (q (q (q (q (q (q (w 0x24e43381a70852 0x24c0b381790ed1 0x1c344338acb0c56 0x4b45ca80088127) (w 0x294a0d3c6c3025e 0xf9e1438b950d82 0x143605386c11ca5 0xf9c8a181a71ca5)) (q (w 0x18ae4c9899b014e 0xf1e3ba82db078d 0x34d42f2879305ae 0x1af4774912516fe) (w 0x218c286886f0c56 0x219c8a18a5b0702 0xf9c73181e30056 0x266c0ee8115034e))) (q (q (w 0xae053870d1326 0x1c344cd91430fb5 0x127434b41a7814e 0x21c429687730f52) (w 0xf9e431848703c6 0x14362d089791a69 0x1e0c439462b8a42 0x84c0c7882b16d6)) (q (w 0x1aec437862b10d2 0x204c43381e307ce 0x20aa1f3c48705b6 0x8441e4816f0812) (w 0x2184513862307ce 0x121413c8429034e 0x947028eb50fda 0x29b408a812f024e)))) (q (q (q (w 0x29c386899b03ba 0x19842f541a78006 0x21cc6048bf08793 0x12748408e851b16) (w 0x64438e82f314ae 0xaf45bf828910c2 0x49c0b380050006 0x381416d81a71d6a)) (q (w 0x9401187ed04f2 0xbdc43180a70e1a 0x18e438443e79c0a 0x204c3ee8cbb10e6) (w 0x66c106886910c6 0x644109819d0422 0x78c0d380050006 0xb6c38683e703be))) (q (q (w 0x29c47a886105ae 0x1a5e17b8a3a8813 0x21a42b489470b3d 0x121c21481e302ce) (w 0x69c0c0882b090a 0x77c204802702f6 0x1274053870d07ce 0x1a66204802702f6)) (q (w 0x2c0c52b885d10e5 0x1f742d087a1128a 0x66c10688691026 0x121c34c81910426) (w 0x9c242817b0852 0x59c00280030812 0xf9c0ef81e3034e 0x21aa0cdc0a70e1a))))) (q (q (q (q (w 0x21b45bf83fd0c9e 0xb620cdc0030336 0x69e05387510bca 0x12040d38061212d) (w 0xf9e053870d0906 0x21a43e0856916c1 0x219c10682191056 0x45428588e50522)) (q (w 0x17481e827f0e92 0xf8c0d39097000e 0xf9c24380a70e1a 0x10f2148c19b0056) (w 0xa44242844d00c2 0xac1f380a70e1a 0x1f045fa44098336 0x86425c882b10d2))) (q (q (w 0x40f450e81e3041a 0x219c21e805f172e 0x1d4436086c510de 0xa44242844d0812) (w 0x2184053870d07ce 0x18a2148c19b0056 0x69c2f0817b0cbe 0x29c4c0875105b2)) (q (w 0x167a0bdc2910336 0x15a40f189450f42 0x21bc3608712834f 0x156c2ae84b90852) (w 0x15a438684ed034e 0xac0b388610126 0x3bc0ef89531056 0xa440bd828b0012)))) (q (q (q (w 0x1874053870d0336 0x173c3694093890e 0x21ac4389125034f 0x1e9436086bb11be) (w 0x18ac2d08ae110de 0x36f40b743e79026 0x78c08a83e70422 0x219c24e88691afe)) (q (w 0x266c0ee8a5b025a 0x29c38684870126 0xa440bd828b0012 0x176466b40938336) (w 0x1e8402188730e56 0x35fc43384f50f16 0xf8c0048115025a 0xe0451c416f83c6))) (q (q (w 0x15a43c1894910e6 0x7721f3c8691056 0xf9c0be899b02de 0x9e4015886110d2) (w 0x120c0cd828b0012 0x120431184350852 0x5ec053870d0126 0x84c47b416f8522)) (q (w 0x4c7b8417d8e1a 0x5f441583871292 0x10a40b7891510c6 0xa2c00480930902) (w 0x2184148817b04f2 0x1c34053819b0056 0x17843a38fe68057 0x219416c8a5104aa)))))) (q (q (q (q (q (w 0x44943e240938056 0x21ca0b7c1e30432 0x3efc43788711d6e 0x21ac36086bd02de) (w 0x4c32a876d0fca 0x24c13c836d0ec2 0x1c34430838702e2 0x218c003802b10ca)) (q (w 0x450c7f34093922a 0x24c4c981e102df 0x1c01588650e1a 0x5ee1f688648127) (w 0x1c3454a417d8056 0x17845178fe68337 0x1b140cd805d05b2 0x24015886502fa))) (q (q (w 0x5bc43240938126 0x5c41b6416f8006 0x2fc4439419b90c2 0x1db43b0819a8523) (w 0x5bc43083871732 0x1fe416c82db04f2 0x8740118e0510c6 0x1c340ee81e11e82)) (q (w 0x3f9a0b7c0930056 0x2eac049419b91ea 0x21ba0b7c82b02de 0x9441f643e79a9a) (w 0x24c0b7819b10ca 0x24e415802b10ca 0x3b9443384b91771 0x1b0435e86c510de)))) (q (q (q (w 0x16dc2dd886b1346 0x219438680130caa 0x21840e3882b0056 0x28404d8009030e) (w 0x3ea42dc416f8126 0x10263498bb88337 0x15842db86391821 0x12e43868eb91aca)) (q (w 0x269c779444d90de 0x5c4438886f089a 0x12e42048872889b 0x21ac360886f089a) (w 0x45443888650caa 0x3f9a226c70d03b6 0x2194226886109aa 0x204c5c0882b0056))) (q (q (w 0x76c096886714b6 0x26c004816f0e1a 0x21b2226c0930142 0x1af40be44f58c9e) (w 0x44dc51f417d889a 0x1a44439865110da 0x3ba489289631a72 0x1b0435e886f10e2)) (q (w 0x8640f1886507da 0x112c10f8863070e 0x112c432444d90ca 0xac6b7444b8056) (w 0x265c1e387ce8a17 0x291c7438675224a 0xc2c25c8ddd0b7e 0x142c3cf84d50702))))) (q (q (q (q (w 0x87c431821903c6 0x1134430844b10ce 0x26c0b7882b02fa 0xfb2049c02b0126) (w 0x5f6432816f8d82 0xac0be809310dd 0x1c3400990cc8127 0x115c0d9417d8126)) (q (w 0xf1e38682b50b72 0xf1a225c16f10dd 0x28400480e902fa 0x7743a48f5103b6) (w 0x3a604982130e1a 0x13dc77983e92281 0x4c2db417d8972 0x26942ad8561078f))) (q (q (w 0x21bc25c817d0f1a 0x454097886702de 0x28469781df1026 0x1c34074816712a6) (w 0x24c109802b10ca 0x4494840890a8127 0xa246288f3710c6 0x21ac32886bd10da)) (q (w 0x24c01588650caa 0xd14867887281d3 0xbdc68583d3075e 0xf14244825e82df) (w 0x8247a286d3068e 0x20ac0b78863224a 0x218435e8f9510e2 0x1f7432a80e910d6)))) (q (q (q (w 0x1dd425c809310d2 0x1f543c689a50f26 0x2194409817d0f16 0x122c6b540e98056) (w 0x25e40f185a120ca 0x1194385416f9a6a 0x8440bec82b0ad2 0x304a12fc4b903c6)) (q (w 0x15642b087070702 0x2a44439842b0d22 0x449408c90cf0d2a 0x218c43884b91026) (w 0x464106817c8233 0xf941f586bd04be 0x237c62d8d3710d6 0x1e943ba878b128a))) (q (q (w 0x12e40f187ad0f42 0x122c6be411982de 0x78c08c85a10b3a 0x5be3e083ec8233) (w 0x21a401588650232 0x18e452a41198126 0x97e4a981da82fb 0x24c015816f10c9)) (q (w 0x11843d0859a82df 0x15a47ca87bb128a 0x12e40b389531056 0xd1c3a4913a868f) (w 0xac432870d1a5e 0x4640b7809310d2 0x76c050834687cb 0xf94074811503be)))))))) (q (q (q (q (q (q (q (w 0xac432870d02de 0x24e08c809310d2 0x76c074c11501d1 0x218408c870d1326) (w 0x3a40ef416f8126 0x464386816f0142 0x262c4c9874881d3 0x24c43080e91a5e)) (q (w 0x219425d870d0232 0x112c43240938056 0x204a015c0930056 0x2832049c82b03fa) (w 0x974006829d065a 0x50c1e280db027e 0x3c7446e400d8386 0xb9487440dba24a))) (q (q (w 0x3a61e183c105c6 0x4663e88e5f2181 0xea09fc5c50e8d 0x99405c801502ae) (w 0x1bb421385ed0906 0x14fc2ff83f30b76 0xf0201dc58d0d7a 0x15bc41c400d801a)) (q (w 0x5b441c40b99186 0x55e0f4882a8287 0x5be4148b5f1059 0x1cfa12ec0131ec9) (w 0x1af4805429d8892 0x35ec1468a8885c7 0xcb6179890085cb 0x2b6a1a3c6c11b45)))) (q (q (q (w 0x1a042e38d510c42 0x15a1f2c6c10cee 0x18ec5ac43eb99fe 0x10ae12985ec884f) (w 0x18c211fc383047d 0xa721c1c4370516 0x13c038429d8542 0x112e5f88246809f)) (q (w 0x1caa226c2211c39 0x40ba244cfbb04de 0x28046e944bb8d8a 0xe941be82111636) (w 0x98c47a450b8302 0x27922cdc28905aa 0x3fea30ec70715e6 0x108c53840f581ea))) (q (q (w 0x41fa211c15b02be 0x674833469580b6 0x32e06590848d33 0x3ea2368c58d0015) (w 0x7c440f4713918e 0xc3a38ec84d115a 0x2122391c3c3127e 0x1d9e428880f0c56)) (q (w 0x36445d082291fa5 0x15dc1d1864a8ed3 0x1e0e14486288c97 0x3ab23c6ceff00a9) (w 0x85c1e947a78e1a 0x78c86c8e9c8f77 0x2b9429e836091bb 0x9143e5869f1722))))) (q (q (q (q (w 0x3dd481947cb8482 0x23de776870e91cb 0x245611982f507a5 0x13844eb8aa10a91) (w 0x24be57282e315ba 0xd1416d813909da 0x379249fc34f10e2 0x26bc48085eb0c42)) (q (w 0x252e686824d0bfa 0x77a4c0cbbd0799 0x29c2ca892b01de 0x2dbc2ef913c9257) (w 0xf7c64084350926 0x343c437498b87b6 0xae015870e9347 0x311c2b6819d1dcd))) (q (q (w 0x6ca4d3c39b15b6 0x350c4ad49ff82ce 0x255624e89550b72 0xc3e857866d061d) (w 0x1d8c4d287e706d6 0x159c47d81790e6e 0x287e1228da8941b 0x1672510cfd11b71)) (q (w 0x28c0f04a2d8a3e 0x28e635e8e32946f 0x78239dc6bf0e75 0x79c3fe4a599daa) (w 0x29c60a8882f108a 0x2d0a53ac3df197d 0x1b147964a898d7a 0x15e01e80569523)))) (q (q (q (w 0x1e9a01dc4970075 0x163c12547a78f1a 0x2a5613f90868497 0x261254bc20f2165) (w 0x107488f4985841a 0x28de2ca8a36883b 0x1a3a338c45d0ce1 0x8bc12e468f8e1a)) (q (w 0x2b86708878295b7 0x2cf24aac58d12a9 0xd6c4e84b439786 0x274624e908a86b7) (w 0x26a2498c1f51261 0x1af427f49a987b6 0x2d662c58e6e89ff 0x17d20b5c1e902d5))) (q (q (w 0x107c71245f5848a 0x2dae35f912a96c3 0x37321f5c03d07d5 0x1af42f44b81855e) (w 0x2e5e65690f28bd3 0x42b205fc4a1017d 0x6241924bb9841e 0xd2e103834a864b)) (q (w 0xb923dbc2f30f6d 0x1aec0a042e5800e 0x2f0e12090608283 0x692609c70d2261) (w 0x1b0c83441a58442 0x316e35d8e2a8443 0xd6a338c03d0ce1 0x91427f435b8482)))))) (q (q (q (q (q (w 0x262e386898a89ff 0x2ee2656c49d1aa9 0x26c1924bb98b1e 0x2f0e1758bc2864b) (w 0x217a282c58d0a09 0x1f2c4f4485f8bf2 0x19323e5ce2315ba 0x29479e49e9856e)) (q (w 0x338e30085c6997f 0x1a2251eca3d09e5 0x29a434684d907ca 0x3392687c39b06f6) (w 0x21a44388d138a3e 0x1c1c22c8dd49a9b 0x18042ff8c7107c2 0x31c438345ff8d3a))) (q (q (w 0x33c446389568c03 0x35ae11585b69aab 0x35f67dd848916e1 0xf426a5c3a91a95) (w 0x217a6bfc2e9149e 0x159c71d485f8192 0x368e27685a10b3e 0x50e23186510285)) (q (w 0x33726d4c16d08c5 0x3d741f082470502 0x1a7c3508c250b8a 0x3736518859a984b) (w 0x19f41d08ddd048e 0x20dc83d84d50f3e 0x215c32a86a1184a 0x2ca26f2c5910cb2)))) (q (q (q (w 0xcc41d082471bce 0x41ec14484d50f3e 0x196442b8655106e 0xcc42e28ce08663) (w 0xcc62c886c31bca 0x267a594c56d048d 0x238c004828b1c7a 0x140c25f8a9111c7)) (q (w 0x267e81f85c5098a 0x1c726e6cdcd1bb9 0x22b40f1906d208a 0xbdc1a983d28e3b) (w 0x215c4cf83ec9bcb 0x140c4714de78cb2 0x1a9c3528b63098a 0x1b92281c5c51522))) (q (q (w 0x238e70982470bfa 0x36c409f8f330d71 0x1714123828115c2 0x171428188e29b63) (w 0x215c3618de707da 0x30944cf45038cb2 0x199c2ed862c933f 0x18f4140890d05da)) (q (w 0x59c0bc8330984b 0x1c742b384631b52 0x1a8434e8247117a 0x267c4568c251bce) (w 0x1644420858b0a06 0x196442b86550b26 0x7ac4b888388663 0x3562281c1e3216e))))) (q (q (q (q (w 0x50c0bc887d0742 0x215c176865108c6 0x3e2441c471d8cb2 0x140c38e8d1d0ad2) (w 0x194432c885705da 0x8841f04503a1da 0x3a7c72586451206 0x199461983f707fe)) (q (w 0x17f417989af049a 0x15a46d442218d86 0xec41d48839216e 0x1c7632886a50e0e) (w 0x5e443e839d17fd 0x215c231814302ce 0x23720a1c6510cb2 0x50c0f190b71bca))) (q (q (w 0x884123871d1a3a 0xcc444d90ed0a06 0x162c32c865110ae 0x164c2c888410f1a) (w 0x88651980428287 0x3cfa198c7e90ab5 0x437c47e41438286 0x58440c471d8712)) (q (w 0x199c80786628f1b 0x1fa666e863b0daa 0x23763a38a2f06f9 0x64c0c680510375) (w 0x57c116803e80a3 0x88c4b848fd82c2 0x28ce1d28ce6933f 0x4fa280c1790a01)))) (q (q (q (w 0xa042bf4c338502 0x2aa6f2c2471ab3 0x218a6f3c005000e 0x2c74e4e1187a6) (w 0x1fa63f48bd29c3b 0x191464184130961 0x3872712c6650cd2 0x38760f187d112e2)) (q (w 0x2d5e7d182b716ad 0x38ae333826f0cc5 0x3de2719c5671141 0x38ee12085c71cba) (w 0x1fa71ecf1705de 0xc541ca8e5397ee 0xcec19b8e529cbb 0xe4c4414e53862a))) (q (q (w 0x133a4dfc9bf105a 0x1440da44cf8d4a 0x39be89f882680a3 0x3a1e44f86551175) (w 0x40c264fcc9f05b1 0x19a274fce9d0efa 0x2c7a756c2cb0bae 0x2fec2de4b1f8712)) (q (w 0xec6a485b497f7 0x127453a9107021a 0x91a01dc5f90b1a 0xe46364d49972e) (w 0x3b966438c969d6b 0x353e26f88c71a9d 0x20d444481ff1005 0x411447f474b8e96))))))) (q (q (q (q (q (q (w 0xbcc7f74f2d83c6 0x13be31d84ee9e67 0xa2670c6a119c1 0x57279ec1270142) (w 0x1c5a7a8c02f042a 0x96c37c832b0542 0x1d3a38bc3c30782 0xe1c3de4f71852e)) (q (w 0x103407e47bd9052 0xf84322870881fb 0x3cb474e440d9812 0x3ecc25587689e5b) (w 0x2440178cc48957 0x44a45568a788123 0x15d451047698af6 0xd425784a7216a))) (q (q (w 0x14fc77b85bc894f 0x22de31c88b69eeb 0x41ba3cbc7971759 0x1cac16d82f70a5a) (w 0x256c33884171bf2 0x12744aa81e30b5e 0x10e461c84008b5f 0x1e743ba85ae8ce3)) (q (w 0x256c61c88208b5f 0x39fa61cc81f0c9e 0x8d40b8899b1cc6 0x16bc74682f70aba) (w 0x3c4c8278e8b10ae 0x30a46fc872b0e02 0x25544ad83f5082e 0x15ec2b08671093a)))) (q (q (q (w 0x4e427684290ae6 0xe1c1be8e7e87eb 0x15743ce87750786 0x413c745906f02da) (w 0x1c0445b82db20aa 0x105c6148df90e56 0x78c118821912b6 0x19c42c6849d12aa)) (q (w 0x158427683f51872 0xfd621485770af6 0xfc420b872b114d 0x17222d7c49d12b6) (w 0x10e44e58bd300aa 0xfd62bb83f50b5e 0x24a44658d991cfd 0x22dc004906f138a))) (q (q (w 0x215c539809f05ee 0xb6c82a8f13209e 0x30a46fc872b0e02 0x13b4039895b19ae) (w 0x2ce42d7848103c6 0x15ec2c6849d12aa 0x44821fac3f50aee 0xfd61fa889b0c72)) (q (w 0x375c82581150f19 0xf0c3b688cb0382 0x26ec0a881792186 0x195440c4151a0f6) (w 0x44945d285230a76 0x3cec2c78c6703c6 0xe041cf833d02a2 0x2c847e386a50e0a))))) (q (q (q (q (w 0xb6c17c82f7048e 0x10947438a871396 0x3df454680551f76 0x2a844ad8cff196e) (w 0x215c31c8bd30b92 0x15cc2bd83271136 0x19dc51a41518aee 0x26841578edd198e)) (q (w 0x37c10f83091966 0x37e24e84891f76 0x21340b690050ab9 0x2b2443a4439906e) (w 0x157229dc5611232 0x21140b883c30f2a 0x45429d88291086 0x40c38281610702))) (q (q (w 0x2433b8fc72172 0x268412382350b92 0xb2417682f7146a 0x10e432b8857014a) (w 0xb6c0f180bf01be 0x33fc1f58955084a 0x10a421b807312b6 0x1cac7dd84890c72)) (q (w 0x127459b8a990906 0x15840a8845d0b1a 0x2fe1fa85770af6 0x35406b808b00e1) (w 0xea41238aa904e2 0x3cd417a891512e6 0x37e2bb85730af6 0x256a0a8c3a91675)))) (q (q (q (w 0x90c1ac8ae71d6a 0xfd62bb85730af6 0xacc46c9133017d 0x14ee2c790988873) (w 0x91a2d7c23112b9 0x40c03f46719d6a 0x19de6368165139a 0x35406b8647009d)) (q (w 0xce40ae404f9ec2 0x2024316478d82c6 0xc2c214885104f2 0x12cc25c908306da) (w 0x5c41c387bd0aba 0x20a442188451aca 0x1e564a287610ac2 0x223a3deca5f017d))) (q (q (w 0x2bbc44687bd16d2 0x20bc443888502da 0x15ec2b0858b0b1a 0x2146634895a9013) (w 0x2272443c58d0b4a 0x15744e284b908ce 0x232c0b681e90ab6 0x194441c4467928a)) (q (w 0x119c4188887111b 0x119e2bd85610b1a 0x2a72443c57b1055 0x3540b1878d0562) (w 0x6fc0398115019e 0x221c0b681e9138a 0x232c2d185a70b4a 0x2102404c9451012)))))) (q (q (q (q (q (w 0x202442048878b1e 0x27d463648098b1e 0x19c2453c2450872 0x1fa338c24704d6) (w 0x2d402748b79daa 0x169c2d285770af6 0x31c4502837c809f 0x5b4788882d1402)) (q (w 0xde205ac26b02ce 0x2ba46cc37d01ea 0x91c002800705d6 0x5ba48ac78d214a) (w 0x91c46c8fc50852 0x18e47e3416f940a 0x2694716883902de 0x245408a81c50e6e))) (q (q (w 0x20c441783bf0702 0xb6c03983450ac2 0x2ba0b7c0b504d6 0x7409b800705f2) (w 0x169c2c5858d0f1a 0xf12057c58f0b46 0xbac63543bf83d2 0x2bc1df8885048e)) (q (w 0x35c16d826b02de 0x15cc2bd858d009e 0x163c2d185a70b4a 0xd1444388090eda) (w 0x1c09b90a4809f 0x33c06a90950006 0x15ec2c5858f009e 0x169c2d285770ae6)))) (q (q (q (w 0xc09b404f8b46 0xa7c12280cf00e2 0x5940b18c6d0206 0x15cc2bd858b009e) (w 0x168c2d385a50aee 0x31fa027c95b0b1e 0x31b433b83411c52 0xd141c0838702ca)) (q (w 0x232c3b683bf0786 0x5cc43b40af938a 0xd141c083870cee 0x232c3b683bf0786) (w 0x91c3c68115037e 0x1f442b82f305da 0x16340b68863015e 0x168c2d385730ac2))) (q (q (w 0xb6c2bd858f14e2 0x16cc41c40af809e 0xd0408a882d1c52 0x5940b18c6d0cee) (w 0xf141e183450702 0x19c408a878c82df 0x15cc4658f19114e 0x163c53885a30b4e)) (q (w 0x20c402787f512b6 0x5ba0b9c57b0b1a 0x20c441781730eda 0x15cc2b0858d015e) (w 0x163c53885a30b4e 0x2be02782db0af6 0x210c3ca876d1731 0x19da0b7c8451052))))) (q (q (q (q (w 0x5ce0b28c6d067a 0xcbc1238b8106c5 0x9ac63788b704d6 0x4294502892885d7) (w 0x9ac63782eb0f1a 0x21243fb816f02e6 0x163c38682db015e 0x15cc2bd858b0b1a)) (q (w 0x2be02785a30b4e 0x1e344e689c906f5 0x381409b42eb82ba 0x40c3828c5f10ae) (w 0x58c636833d0682 0x169c2b9858d02ca 0x2bc2bd858f0b46 0xab433343418b16))) (q (q (w 0xb5c16a8265048e 0x199a1dfc3390b4a 0x16ce2c68c5f0b4a 0xefe2d983bf10ad) (w 0x20ac43187c510c1 0x375c465876d068a 0xd041df815d022a 0x13c53885a30b4e)) (q (w 0x221c057857b0b1e 0xefe2fa90ba8683 0x169433386690c8e 0xbac7608e608b67) (w 0x9f41438be902e6 0x16cc16b82d504ca 0x15cc057834102e6 0x15ec2c785a30b4e)))) (q (q (q (w 0x379c14f90a4815f 0x162c2c6804f015e 0x168c2d385730af6 0x1e54503404f8b1e) (w 0x2be41488451086 0x5ce03d8cb718fd 0xbae0b68f111059 0x21fc03d84b90661)) (q (w 0x256a1a0c8770ff6 0x5cc3fd4671806e 0x210c4ad8425006e 0x15ec2b0858d10ee) (w 0x5ce027858f0ae6 0x1cac16d816b1071 0x1fe403d8d310cd2 0x163c78885a50ac2))) (q (q (w 0x13c01b84250af6 0xb6c7c5416b9dda 0x5ac3fb816f0cef 0x1c3401c80370066) (w 0x13c2bd858d0b1e 0x256c0b9858b10ce 0x19c4538416b90c6 0x272469d416f8af6)) (q (w 0xa1421186ed1aea 0x24a465985b31c0e 0x91c1d18ed51e1a 0x168c2d385770e1a) (w 0xcc0048037084a 0x5bc0b5895b0072 0xf120b9c58f009e 0x1a24233876d0cee))))))))) (q (q (q (q (q (q (q (q (w 0xdec1a2833b09b2 0xc4c76a886702be 0x240b9839f0206 0x168c2d3858b0e1a) (w 0xe42c7816f02d6 0x13c4ad8033006e 0x108e09b842282e7 0xe7c03f89cd065e)) (q (w 0x119c089842288cf 0x15dc2d38033000e 0x256c2bd858b0ae6 0x163c027816f02d6) (w 0x287c4d683628227 0x119c12382830226 0x15ec2c58173000e 0x168c2d385770ae6))) (q (q (w 0xe42c7816f02d6 0x13c4ad8033084a 0x31aa019c863110e 0x16941238eed12e6) (w 0x256c2d383f502a2 0x10e454f40338066 0xe612283ad07a2 0x259404380df1021)) (q (w 0x6fc0e28b2b15fe 0x1e743cc873d12d2 0x3c7443385610ab6 0x15ec2d380331082) (w 0x13e2c7858d0b16 0x219c02784b910dd 0x2d41aa88710b16 0x2a6c42083a9079e)))) (q (q (q (w 0x21e2c7857b0b4e 0x209444081e52161 0x343c259804f107a 0x1c3405a80870d12) (w 0xcc4208f1d0ac2 0xcbc54d858f0af6 0xea41e783550676 0x2caa027c58b0b4e)) (q (w 0x1c04715408792d6 0x13c1238a93153e 0x168c01980390b4a 0xf0a01cc70d0b4e) (w 0x21fc3e289c1127e 0x12e444788231076 0x26943b680bf0ab6 0xbac6eb87371196))) (q (q (w 0x10b42b0858b10ce 0x15ec019858f0072 0x215c3bd8fd8809f 0x2d644e82470cb2) (w 0x20e206fcbbf037d 0x20c412386510e5a 0x12e406f816702da 0x16340278867016a)) (q (w 0xe421685610b16 0x2d62bd80330b1e 0x256c3288c691041 0x2d4882811b1032) (w 0x210401985a50b1a 0x122479740b58b1e 0x5ae25c80de8227 0x256c6228f7d0b95))))) (q (q (q (q (w 0x2fc0898857049a 0x15dc2b9858d0e1a 0x215a05ac0b50b4a 0x3bb41d186590db2) (w 0x199c1768fde8227 0x91c2d2858d0c8e 0x2fec2e280be82df 0x16942c6816f0c82)) (q (w 0x2d412385a30b4e 0x28841798fde82df 0x5bc2bb85730b1a 0x5ce34e8ab882df) (w 0x2d605a87bd02dd 0x163471486a510a1 0x2d41cf80b50b4a 0x716446883082df))) (q (q (w 0x3f6425c80df02da 0x10b44338f1d137a 0xe42b0858b0b1a 0x5bc2bd80330b1e) (w 0x2a3488a86828507 0x5bc14186a5062a 0x2d4122858b073e 0x375c466852c82df)) (q (w 0xb6c78e88411fba 0x10b42c68a8d21b6 0x15ec019858f0072 0x1a945cf85c702de) (w 0x15cc386858b016a 0x13c05742838f7a 0x351478e8345009f 0x10b42d1858d0e1a)))) (q (q (q (w 0x15ec019858f0072 0x162c0b78867016a 0x449402740af8506 0x10b42c6870d1e3a) (w 0x15ec019858f0072 0xa0c2c5816f10ce 0x11947764033815e 0xe625c855f09ee)) (q (w 0x91a027cbf10fd1 0x194477840af8f6e 0x2d601987091dda 0x13e44d85c9009d) (w 0x21b45f88c250769 0x3bb432c865110ae 0x2d605a80330b1a 0x42d20abc1572051))) (q (q (w 0x10bc334416f9552 0x215c2fe86e505e6 0x9041218f2f1136 0xfd6291913e8507) (w 0x2fc45b68aa11af9 0x38aa211c0330c72 0xacc74c442d9542 0x10be01987090b5e)) (q (w 0xf342d682730cd1 0x1a74217824707a2 0xc0c01980b51a96 0xcc6a5842f048e) (w 0x103a217c0b50d3a 0x10b4123443985de 0x1a8c21783ad0dfa 0x10be01980b51a96)))))) (q (q (q (q (q (w 0x119e6ce85c51c79 0x367423384230b8d 0x352c2178acd048e 0x383a211c033016a) (w 0x3bcc438442f8606 0x2bec437873912d2 0x221c43388131056 0x162c2c78f1d0846)) (q (w 0x218405a803d1e0e 0x136632c8eec88cf 0x2d423384391dd9 0x119e26c88568873) (w 0xcc0a885af048d 0x3ae205ac439016a 0x1634409882b0f2e 0x221c175858b10ce))) (q (q (w 0x54605a84230b1e 0x391c64990fd048d 0x157c27984290a32 0x1cdc39c89a512d2) (w 0x21bc4158bad0972 0x219c01981511026 0x3c7421c842305d6 0x163c44380b50b16)) (q (w 0x219c01c886e816b 0x25a439b89a50b16 0x218a01cc1790e72 0xec4383833b079e) (w 0x32ac7ee4151848e 0x357c3fc442392ba 0x218c1d783d10873 0x78c21181510486)))) (q (q (q (w 0x5e421981bf17be 0x219c019858d0072 0x13da01cc0b50b16 0xe4409415188ca) (w 0x21042c5858f1e3a 0xebc54f40398b1e 0x1a8c55084888847 0x1c341418033147e)) (q (w 0x91a219c58b0b1a 0xe426784331952 0x3df201cc0b50066 0x218226cc63916da) (w 0xd412340398072 0x3bc15c806f02ba 0x1440da81bb000e 0x1ad452483df0216))) (q (q (w 0x3934035816e80a3 0xe411280330376 0x32a405a416f816a 0x10cc12341b58066) (w 0x1c1c02881b50867 0x2d401c82250e12 0x10ca028c58f0066 0x6d605a80510766)) (q (w 0x3044135826d17ad 0x17f431c8f87196e 0x1c3402782470506 0x894019858b0b1a) (w 0x2d402883b30072 0x1abc0b74051836a 0x9141d881090e0e 0x5be05a80390066))))) (q (q (q (q (w 0x1c341f08c951ee9 0x150c2de870908aa 0x1aa405a8039044a 0x5bc02880330e0e) (w 0x6d605a80331952 0x5bc028854316cd 0x2d40da83b30072 0x14675f88568073)) (q (w 0xcc650852f048d 0xb1c33440b58072 0x2a841f08c450bf6 0xbcc7c3416f8d5e) (w 0x5ba1d9c283036b 0x2fc438383790b96 0xecc5948247073e 0x16343868d2b009e))) (q (q (w 0x2d401c80330b16 0x13e776865910ae 0x2d6002813d1515 0xa0a0b7c4b90ce9) (w 0x91c26c83b38b1a 0x1c342c5804f073e 0x191421644338072 0xe7c123843307be)) (q (w 0xa24233442d8072 0x19f446e44338072 0x163421984d986f2 0xcc21687070072) (w 0xa0c1234433809e 0x10b438386a50a5f 0x13c219858d0066 0xe4089870d0b16)))) (q (q (q (w 0x13e53a8a7a8073 0x255c241805b1885 0x43ea089c6c507ae 0x33f431443d78676) (w 0x1672216c6650cce 0xf0c1e0859f01fa 0x232c398876d0f42 0x2b7207ec3870e6e)) (q (w 0x19ac64744338eae 0xdf418a8dd28abf 0x1af45ad45a386f6 0x2b7229cc5390a7e) (w 0x109a2d3ce2308aa 0x15f47dc442787be 0x16be0a18c5c8afb 0x1baa2d9d03516e1))) (q (q (w 0x20d2320c6bb121e 0x15fc00541fb83f6 0x19de5c2836c8ce3 0x19f67dd84890611) (w 0x215a344c6c11b41 0x240c26a46a9814a 0x18e45fc8bd28d5f 0x262454180a88d6b)) (q (w 0x1b0634e86bb2042 0x218c3fc81f31081 0x1ff40958dae8e03 0x7cc09587f28e5b) (w 0x572396c72d03de 0x38c41f0477b8202 0x2846fe438b8716 0x1e5e017901e8f2b))))))) (q (q (q (q (q (q (w 0x1ef6047812703b1 0x1f162b085671d75 0x2026410864f103d 0x204645e8393106d) (w 0x1e3c25c80df1095 0x228c80a884a81bf 0x234a412c8031162 0x288a417cc9b119a)) (q (w 0x2de4426483b803a 0xaec22c81b69093 0x336c31642bb80da 0x27c84e4851886e) (w 0xe42a0487f8006 0x1354563879e8a83 0x18b631e862c911f 0x20ea44ec4250bd9))) (q (q (w 0x2240ec48a38942 0x50c6e148a782fe 0x233649a8c9a9163 0x33345c1866121e1) (w 0x415c14748dd87f2 0x10d431d8ac10cce 0x4462147c4931ec6 0x428459946058c0a)) (q (w 0x24567db88ac921f 0x1c3a49ac5210e15 0x2eac0eb493f8392 0x35724abc0a1024e) (w 0x15fa4b2c2a90192 0x25ae120827d1df2 0x278410b822311b1 0x33241cb8ad512d6)))) (q (q (q (w 0x25ae4f5827d17ce 0x85c00f8ecf0155 0x2f9c1cb82d115aa 0x399c123499b84fa) (w 0x40d444d49c19246 0x27024cdc99b1382 0x272672a835d182a 0x20ac4bb8fb510e1)) (q (w 0x5240ac84bb10d2 0x9f46648d5d068a 0x88c0f1896b0be2 0x52637889c912fa) (w 0x121c308859f115d 0x18cc0b686670aba 0x1f9c3d086f9209e 0x276c39b88cb134a))) (q (q (w 0xe044208ba90de2 0x9cc728899d00e6 0x266c0a489c1206a 0x25f40f182170446) (w 0x250a0a4c6f112d6 0x70403982d704a2 0x34cc876461182ce 0x38fc16b8943014a)) (q (w 0x60c30888cb0f42 0x9cc4f089f11082 0xd947c28b7b18a6 0xe644ce82730292) (w 0x882308c6f112d6 0x307c7ec42218a4a 0x34cc3d288df06e2 0x1464691497d8de2))))) (q (q (q (q (w 0x1a4c6898ce510ce 0x208e2b382211046 0x78c0a48611046d 0x31740e48bfe8c23) (w 0x248c4ce834512fa 0x226c0f186f1206a 0x184472b876b10d2 0x524378896b0be2)) (q (w 0x267413e8bbc8293 0x39542fc89230afe 0x526378896b0292 0xf4c54d8be72175) (w 0x208c3288ace8c23 0x208440680091f6a 0x397443488710442 0x91c4f8833b0f7e))) (q (q (w 0x89c0f185f1177a 0x52411689cf0436 0x25ac1398611068a 0x17e46ae42278de2) (w 0x8b4113827d13c2 0x1bc44b586110292 0x394404c889a844f 0x89c4ce8923206a)) (q (w 0x1bc44b586110292 0x27c41348e4a8293 0x89e6ae82a9052a 0xaa407f81cf0e1d) (w 0x26746778227149e 0x1dae0a483d30de2 0x208e43c901b1085 0x213c309872506d9)))) (q (q (q (w 0x167c80d8c770f5a 0x1cdc30d85368c27 0x212c45788fb0a02 0x20ac4118f110c26) (w 0x1cc33384870ed6 0x416c52782b713b6 0x26741e981e30702 0x21b229bc6f10292)) (q (w 0x25143f3836d0c2e 0x1eb43d087a30e4a 0xe0478888690b3e 0x184e43086f113b6) (w 0x1cc47d861b109d 0xdb4581827905aa 0x25144308f1110d2 0x1fbc3f2873d0e4a))) (q (q (w 0x121c33386330df2 0xf4c0f183810c26 0x14dc12383a713b6 0x5246778227206a) (w 0x3b32309c6f1133a 0x186e2cf8d33090e 0x3fc67e868b117d 0x9e430b84b30cda)) (q (w 0x429c1b5836d0ab6 0x1bdc37c86330cce 0x1e8c39289450fce 0x276c30d87ad0f42) (w 0x85c43488610de2 0xe9c19f86130436 0x40d429b82471f0a 0x78c1c08149044e)))))) (q (q (q (q (q (w 0x1bc44ce8cef07a6 0xa540018efa844f 0x39542fc89650afe 0x1bc44ce8cef044e) (w 0x2dfc44d42278292 0x184e2fc889a8a6f 0x21a43b38f831cfd 0x29fc3ed8f1d1b1e)) (q (w 0xb3470285370c26 0x52470d85dd04aa 0x171c36e86e106ba 0xd546e981e304fe) (w 0xab4333848712ca 0x89c5de85f91aba 0x4443e981b88a6f 0x1c5411b8e150962))) (q (q (w 0x30400280a105be 0x2ac239870e8223 0x29c44d40ab8182 0x14dc51381110156) (w 0xab41558dd30cce 0xd546ae896504fe 0x180c1ae8bbd0dba 0x2ae11381490bf2)) (q (w 0x33ea088c61f0bd5 0x3eb46e942278a3e 0x14de1cc90088557 0x249230dc6231531) (w 0x1ccc2dc419b8336 0x6b60d681648d17 0x18e47dd8c0d0cf9 0x19f449b8edc8dbb)))) (q (q (q (w 0x1b860bf87488cfb 0x17f412682f32151 0x52617b81488e67 0x1d26011801d11e9) (w 0x1d9e38683571f35 0xa64022806504f5 0x26940cb836d0aba 0x582022c7310ec6)) (q (w 0x30ac42e406595ce 0x9041348e1884f7 0x1dae13e8a1e8533 0x3b62216c63d0859) (w 0x208e3db832d0bfa 0x213e81985f91299 0x1eea45fc2f31045 0x1843ed47bb85ee))) (q (q (w 0x17e47af47db890a 0x25964cf9036926f 0x19a416b85dd0905 0x17e423885e692d7) (w 0x3afa238c6bd15ba 0xfcc526497d9b0a 0x29ec2488cf89337 0x19ce12886728923)) (q (w 0x272633285d70c51 0x411a4e6c93b1b21 0x19746ae49e18462 0x27be1ed89ee940f) (w 0x3e02511c4b317a1 0x18cc3ce86670eea 0x15bc5c781710aba 0xa643344a278712))))) (q (q (q (q (w 0x389c25f890e9493 0x1b0c2c58a670b6a 0x44e1fc81128d87 0x243e1c48b5d1935) (w 0x234252fc74910ad 0x2d3a539c65b1502 0x354539ca731db2 0xec48684a759212)) (q (w 0x2a1e1ce8ed49503 0x2a3628c8ea31c91 0x75a344c68910dd 0x3f044374a9d92a6) (w 0x110449387b69583 0x2b362e583650e66 0x263a567c0411d95 0x2bbe0e380a11206))) (q (q (w 0x28ac712894b1135 0xd9413986691b72 0x22c4687833b0d46 0xddc1e68ba3177a) (w 0x2bee1cd8ebf1a82 0x391c4a58dd907dd 0x22c44338813177a 0xe6c1e683d103c6)) (q (w 0xb7c01088651082 0x2bec4c78bff1206 0x35041438073059a 0x343a010c39b1746) (w 0x9941bb82470d4a 0x2bbc0104afb9cc2 0x22c41438afb05ae 0xf441e68ba31a82)))) (q (q (q (w 0xf345d1895f0736 0x19a2010c2f70736 0x2bbe139826519d6 0x8dc09e8ec7159d) (w 0xf5c0ce8ce91d92 0x165457782471402 0xe6c1e6895f07a2 0xb5c2f28484959f)) (q (w 0x71c04c823695df 0x29a4745819d15de 0x1b1c5668a010676 0x43141e88acf0e1e) (w 0x444c144828712be 0x8417b83cd1dea 0xcec5344acf8736 0x9cc363824721b6))) (q (q (w 0x3bd45678df91342 0xe6c01082f7079a 0x2bbe86d8a68959f 0x219c78e80df10dd) (w 0xb5a06fc81b03c6 0x37c0e381871c7e 0x59c534856115de 0xf445668a010676)) (q (w 0x444c144895f050e 0x8417b83cd1dea 0x7242cb40df8736 0x165a0e3c0391402) (w 0x91c13282d7039e 0x1b1c3878039038e 0xf4477a8acf01be 0x841cd82f7079a)))))))) (q (q (q (q (q (q (w 0x225a010c0210ed6 0x1a7474c40df8cb2 0x71e1cd8911054e 0xf3c1e88b81153d) (w 0x423a44bc2450736 0x27844ad8ae7083e 0x15ec494813d026e 0x8c42d1895d1ba6)) (q (w 0xe480882450736 0xf46f64a698c96 0x49c5b04a6994d2 0x27840c3890312b6) (w 0x168c6e9889706f2 0x87c285895d1ba2 0xe6c01c864b14d2 0x39022d1d011048a))) (q (q (w 0x168c4338d4d0ac2 0xd741a28be703c6 0x192c3488cc68c97 0x19e4387464b8736) (w 0x263470f82b30e0a 0x841cd800b0c96 0x2aaa325c5a32022 0x31344204679927e)) (q (w 0x3d402080d1090e 0x15841e58ce9027a 0x8dc78e8dd50572 0x3e8c35d8679033a) (w 0x59c120824506ca 0x78c0d785a31556 0x192c0e38379112e 0x168c434839b2022)))) (q (q (q (w 0x3d632b886a81a3 0x343a0e3c0212005 0xf3218ac6a5062a 0xe6c1838fab077e) (w 0x3174832886e877f 0x391c28585951056 0xf2e01e81c710ce 0x3b5c2178b290d05)) (q (w 0x16742d08561090e 0x2af40e188cb0f42 0x1fe410383cb1082 0x71c06880210736) (w 0x219440988671c8e 0x34443283bf007a 0x78c4aa43bf8042 0x210455e8d3c8797))) (q (q (w 0x391c0108955043e 0x3ce4437881310ce 0xefc43481c70796 0x9721e5c03d10ca) (w 0xefc43483cb0466 0x86c6b0423390ca 0x17d454f425d8b2a 0x30121dfc39b079e)) (q (w 0xefc10f88690ad2 0x21bc12e87f903f2 0x142c2ca882b18ba 0x219411981151e3a) (w 0xf472381c70b9a 0x204c010885710ce 0x71c010840e838f 0x8ce31189a6838f))))) (q (q (q (q (w 0x2ec487f844f0b05 0xe465a42338466 0x18e4119862684bb 0x98c09e8252877f) (w 0xf3c10b8e1f204e 0x841cd80d112be 0x353c47e43cb838e 0x17ac09e89670832)) (q (w 0x15b419990b90cba 0x1b1c1df868306ee 0xf41818247062a 0x85c1188e1f204e) (w 0xf3c7a9870f0796 0x841cd80d112be 0x167c06f4315838e 0x1f45fe84870f5a))) (q (q (w 0x13941198b6f0e56 0x2ec43828d750ac2 0x8c40f18857204e 0xf3c7a98217045a) (w 0x841cd80d112be 0x174c2ef8639038e 0xf942e58a470b92 0xf3c7a9870f062a)) (q (w 0x841cd80d112be 0x23f203ec167038e 0x160c674813709be 0x38a432290410006) (w 0xcd418983331aa2 0x263c18189d91652 0x8c410b807d188e 0x409c4af8e1f079e)))) (q (q (q (w 0xe6c01080d1038e 0x287400e80ac8043 0x172a03eca631e82 0x3462fc85e918b6) (w 0x37e2c6849d0335 0x41d20cdc49d0901 0x71e30584170932 0x21ba119c0390e1d)) (q (w 0xc0c78343159896 0x144c386850e8607 0xf2e19d8706877f 0x33ba1f2cc490e05) (w 0x2a6220cc3d10c22 0x142e326845188a2 0x365c2cd8db3048d 0x15dc12e450f8512))) (q (q (w 0x2bcc07b84ea84bb 0x2992083c1071b2e 0x1aec4054513a066 0x15de1448d968adb) (w 0x35ba2d1cf7b1129 0x135442b45df8b1a 0x17d61f68eec8bd3 0x19644508b7910ed)) (q (w 0xf7c32e88d08c4f 0x9445be83470992 0x50c38680051bfe 0x197416a464b8b8a) (w 0xf7c1458a3111a2 0xcd418b8b9f0012 0x3f0c12685c51b62 0x17e418bc1430e1a)))))) (q (q (q (q (w 0x2e7c19a88e28cf3 0x171433c8b4d07ba 0x306a33cc1430e1a 0x4fc1638db9195a) (w 0x19e457c8f6f000e 0x189c42b864b1f86 0x163401c81430e1a 0x34545da46798b8a)) (q (w 0x1a0e2e281430d1e 0xd1c4a682631c1d 0x1a3c68a8683048e 0x16340a1870d0cf2) (w 0x177c42085f50b8a 0x215a33cc8630efe 0x46474e46c79e66 0x4662cc81e31002))) (q (q (w 0x25c412381e321a9 0x46608c81e30fae 0x17e417b8ff913d5 0x46404947d79136) (w 0x42f2049cf172192 0x16641de90bf0ca2 0x1f5c7ee41198b2a 0x3c5c0f185950232)) (q (w 0x3cb470e82468233 0x46447f8a411d3e 0x322a08ccf170b32 0x464583880185ea) (w 0x202e0f18f170126 0x4623e5c7cb1135 0x16543e58f1705f2 0x24c08c88011016)))) (q (q (q (w 0x2a049c1e31e2e 0x1ab412341199faa 0xd5c3568f5a8f97 0x3cac14f815c9003) (w 0x388c193429f9bce 0x91c612863d10ae 0x3e9c38688010bbe 0x226a405c5a90b1a)) (q (w 0x22562c685c90daa 0x10ec00184030855 0x22545f585cb1f8a 0x198432f858d0612) (w 0xa7c593858b0e1a 0x325c373869f09d2 0x3e9c4058661140a 0x1c341ee83df1002))) (w 0x16b42c5858d0b1e 0x17c2ed429f8b52 0x12bc14f8aa080bf 0x53f))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2140056527769685803014),(5,123160269013145),(6,435608955238943130092068502454892681674762),(9,217),(16,139102583791803),(21,14899601567),(22,1687655),(25,139103322235101),(28,16980386015),(29,1121525515335508175),(30,16980582593),(33,1585335794821431328),(34,567608602161244327510371236169081812107281),(37,32039633637626512138633243),(39,1058473470882160855),(40,1058449279075876910),(42,133605495595214),(43,139104932790350),(47,114912791191707),(49,9113741038133316018318),(50,68009604453651418717520008),(59,127555094290574),(62,4564072061425240925225399421698192),(63,6936818042712249041042),(65,76472675437228434505547921),(67,10588976081698453446681),(72,435807790716356108556700885127),(73,76171514208773712640745505),(84,616568497505045712391198146712),(85,616564870321758483486350893181),(87,69823804974949733592588460),(90,8929066398274834104455),(92,1135035759427666013),(95,139103657795805),(100,136904701354157),(101,66498631664601462463430801),(104,76171514168239664714391726),(108,130304678666394),(109,41210408780404306781052505768040062990),(110,106691098182756692148879389),(111,123708951101600),(114,777460801270952862130324717608),(115,124807925784691),(116,117277610963797497126060049),(122,1884207),(126,710606902395427608525661249562),(127,9113741038131101425834),(131,66498890031613984250347667),(134,1121525515402617049),(136,71637525826843542858285222),(137,8523395679932775006415),(139,60755016410209124877500552),(140,67708074110133300188291215),(144,3172948079714691530758),(146,118207768879242),(149,123709957578905),(152,117658348617879),(154,1040450275608510671),(158,86871888846983),(159,8966176092742692978826),(160,5132066197314019215469570044534936),(161,16309280983),(164,8634085138928024019069),(165,119311374639250),(167,96218610016391),(168,12617964804670193491990),(171,10552375365458823733262),(180,37782510927656667318575121),(181,34760011906660913178165270),(183,1666395090623062066),(185,9335174032860487811241),(189,1884366),(190,9335169527061300347092),(198,102265185861787),(199,123709286916303),(202,1108019662846050418),(204,70427898814747242390536340),(205,1013431975842234510),(210,4564057200401929059070350218862728),(211,13872496535615249637432),(214,547234786147519752868272906376),(215,139101174431917),(218,1139539913844580521),(226,128656686153756),(227,74962034941798676816322728),(251,29319845722921773545512991),(253,8264843959344669401113),(272,37783396443450690739896345),(275,106390084357094681826557981),(281,16980558049),(284,96720965439677298989531168),(287,14905261979072161218600),(293,1013428676904345745),(295,139103993036976),(299,702645114417979425),(302,76473192207307015183794383),(303,8191075032089131925638),(304,12765709912188188352541),(315,1139547611231748280),(317,1139539912368292016),(321,1108014165556576425),(327,8670969627573977825418),(328,129207381696636),(332,8634125667475641458857),(334,4021867640759964278824),(335,1121520017240367257),(337,1414190210337841178),(341,1121502422705201312),(346,544755278406032920444406988938),(349,507612242114560930430376452250),(359,436897544447172630),(367,932341891634348167),(369,136904701575352),(370,8929282580402863816843),(371,1918682085339255078928),(373,837756402578743323),(385,123708011520153),(391,63145347823026137458639224880494960671),(392,96218408689806),(394,8707921675711766184050),(395,41210997076768326332452497435196252294),(396,9298276038911934242894),(401,16510542031),(402,842272098110136459),(403,15436726319),(404,136349642924089),(405,114859759342597481028821024),(406,127005338452137),(408,3394570222326268510222),(416,40213325509429276737707840238132650010),(419,1094503917638443174),(421,12987620270331973017617),(429,136904164516009),(436,12482502683),(440,136355147006072),(441,5132066198221377662967195737981080),(449,1058470171138973835),(453,1094503917571219660),(455,707149264137044102),(456,55617266144289887205113992),(473,9076852050287929245865),(479,972895731106496662),(483,123709958095008),(484,8523413690481852686502),(485,1139531664621772981),(491,139102986379445),(492,14564352151),(498,76473671876702175414157482),(499,1139540460714762354),(501,1139547610694647886),(502,1884239),(503,26599578080260235488075790),(506,124527033810824856198184985),(514,127007485927569),(516,4612231017209721741341),(518,1139527267380592797),(519,1425487),(524,9298212961577841590432),(526,1112517766459023561),(529,76473708544979550105477272),(531,9187537016679942447309),(534,8671010142926180556970),(535,127007553233065),(536,1558304300445458443),(537,1121523314768486446),(540,106114953125904),(544,1040455773703315625),(546,940872213068874023329333911624),(547,1094478076094660755),(549,1139539913106358440),(550,65289410557456870878118033),(552,1067476820638146758),(561,3579082724898228133914),(563,15101321390),(568,9187519004479986204815),(570,138554170261628),(580,139103993200809),(584,71032693937111062030180550),(586,842268248410013742),(589,1139516820744831129),(595,68008571368433145332572305),(597,9187491980680044454033),(605,1040450275608486038),(613,133055739748507),(615,1139544311152943261),(616,53198639728292136364368008),(618,1058448728716075162),(620,74055672627475034540564650),(631,1121525513791840425),(634,1917031),(636,73148535495879095664435357),(639,9187568546823122845869),(640,2213875024315052974094),(641,8634085146073909288991),(642,70730646963157290909761712),(645,76171071446378598089932972),(646,34760196378635489759199254),(647,1058448728514576526),(649,9187573050424897962152),(659,9335088452920950841551),(660,136903762043084),(661,9076798001594171072659),(662,11807033183448947097632),(663,9076852044239474163884),(666,74962403921718345767469234),(667,106115422724241),(668,75264746021052700698525903),(669,1013430876934234265),(672,139103321661585),(677,1117015867454570648),(678,614086269754220192650973413528),(679,7626493056676983223126425174900808),(680,1121502421430042769),(681,1585335794821431376),(682,98967926202540),(687,9298280544711256645747),(689,14966702239),(693,8744693553474032943246),(694,1121529912375025817),(699,1058448728917401754),(702,1139544310683238557),(703,1035924683063902376),(704,129204361502859),(706,138553499295900),(707,1108019114164330709),(717,1058448728514699406),(721,128657223434326),(723,136904701485232),(727,16309346519),(729,9298212982468965204145),(736,1013430876867518668),(750,15637995687),(751,15705317599),(753,9298086840439994327101),(756,1058448728715903022),(761,36573880323514957748928556),(762,15436882143),(767,76473745663676820716421307),(768,1139544860908806312),(770,1121531561642688681),(775,842269349196734606),(776,1049444828600205472),(777,136904903041230),(778,126035128903324304725999698),(779,940939006552453628516024803354),(781,8744815160559710814379),(782,9335142493365753831594),(787,76169927531985274314948639),(789,34760196374128038619848726),(790,129206173671594),(794,626468692461627535022840209579),(795,32947139636540033579696134),(800,9187577560622266253498),(801,1058458625931321514),(804,1121512869407883437),(805,601709892007997351097886171271),(824,69521499773585684761477273),(825,8671010148973494280327),(827,37783211921946417352228890),(828,8966131052347433140380),(829,119311374639259),(830,626472622208501118057739305104),(831,1121529913650340019),(833,8966176093843882762427),(834,1121531563387396265),(836,1058472919313989746),(837,1013431975909130400),(838,9003105606939358675099),(839,8966135555948537143477),(842,14027415695),(843,1058452027854938254),(844,66800826086393288456257672),(845,8191201148272062488730),(852,113809051148334),(855,73450914353572713774268550),(856,1135043461982863577),(858,1139539913509413070),(859,1040445325188653191),(860,76171477328801312108085426),(864,76473745663670222505738424),(865,8966153571446961144023),(867,136903157686318),(872,122609439457433),(874,1062978719844016334),(876,103366643802285),(878,76473229051246218906550416),(880,8191142586633432572043),(882,9076843046387410395305),(895,1139539913509281965),(896,105563720646689),(901,3579082729849386254368),(904,213856219643910),(905,14832836784),(906,102265185853575),(907,960756330244797690802749276192),(908,69823805015486530030190735),(909,222652312666118),(910,609139946184071587302062940174),(911,37782510891631169639940128),(912,309521584070576447955929595929),(913,37783211944467164335308832),(914,3547451),(915,4612172457770182328380),(916,99517816004722),(917,139103993397456),(918,68010268572469067900002335),(919,3547417),(920,3416349),(921,1040455772629491881),(922,4503209977636267161068575451136026),(925,1121530462063755417),(926,3547423),(927,4021867631414115401768),(928,32039633624114613744893962),(929,9335169520462686978248),(930,76472675473257231524511897),(931,1058470171071824010),(932,1058448728514551943),(933,1008911880117420065),(934,3350823),(935,32038452888361113923944458),(936,1035924132972314758),(937,1094497319091937461),(938,3383599),(939,12953460782),(940,896312544523829383),(941,96723216019005593642033184),(942,75264709168092000109895850),(943,828746454143238280),(944,3383611),(945,3416379),(946,123709957996704),(947,9187523506430144848025),(948,626471714886888559583406825617),(949,1139543759182487725),(954,3547457),(955,222656742391880),(956,1121531562716274869),(957,65287897924442826694877320),(958,106115020071065),(959,105563720744993),(960,3579064712148986077210),(961,1062978719843836079),(962,129206576324753),(963,1103511113872875695),(964,3579060201952221806617),(965,3383639),(966,7969808679346279465096),(967,34760196396650438494257174),(968,869291496448450713),(970,1040428282691182727),(971,65288156192370657376477319),(973,3514715),(975,1058449279075868826),(979,1099011914909606109),(980,3514721),(981,1094503917571096746),(983,76171477274750968546287816),(984,76171477274750968546296008),(985,1008911879848984609),(987,8523413693231168610473),(989,869295894897615001),(990,67101286662872519668801671),(991,1040428282691068039),(992,135805190013017),(993,114860719424487788795879453),(994,8670834505284257030208),(995,3383667),(996,837755300987248698),(997,1121531011685253288),(1000,106114483200145),(1001,14832738480),(1003,76171514168225920818995360),(1004,36574286084320138245832736),(1005,8634076139426088837262),(1006,135796196319257),(1008,8671005638774582501510),(1009,1040430481714544807),(1011,3416445),(1012,1139539913509290164),(1014,932341341542989959),(1016,3039553),(1028,128658296733720),(1032,9298194926832661831741),(1037,1117015867252736089),(1041,71032915262005099594375337),(1042,40213690662131018121991432803503693856),(1047,37781330205429910439452694),(1049,1139539913844727977),(1053,999913480378310791),(1060,569500175253295125633465442336),(1063,75264709109550704324362413),(1064,8707921670763091452043),(1068,113262583988288),(1069,1139534415279677585),(1070,1139539912368390332),(1071,76171514222282859974426800),(1087,1035941726299480203),(1091,15101321246),(1094,128653330079772),(1095,623992811276126011666770133146),(1098,8929287107646420934865),(1101,15705358542),(1102,9076838526293229486217),(1105,999912926864351367),(1107,67101286662874168734916747),(1108,7896134288640320413774),(1112,1990871),(1115,6936818042712249041047),(1116,138554170458236),(1119,8671010163818981875881),(1123,14832836817),(1124,999912930287362190),(1125,3383583),(1126,13023964301730452537376),(1127,9150621011629736509529),(1128,1062978719843991756),(1129,1288061931168718870),(1130,708176662734954054389416337430),(1131,8670969627573977489550),(1132,6936818038314202529935),(1133,11879637135),(1134,8523413697629819363505),(1135,3449209),(1136,3088705),(1137,9076856557186292547759),(1138,1121529913382019245),(1139,128108541042822),(1140,869297544836153497),(1141,83022926962826),(1142,1135033556780458077),(1143,1121529913046163637),(1144,134702725243034),(1145,16712015974),(1146,1058448728514674830),(1147,16510623822),(1148,869295894964723857),(1149,1288061931168718862),(1151,1008911880251637793),(1152,1040428282691272873),(1154,106114953126060),(1155,76171477328801312108126386),(1156,109962371203209),(1157,96722736381154319414001696),(1158,129204361732235),(1159,63144820787425168969048615455581233184),(1160,139104596893867),(1161,19647258443765338347929626),(1162,8486511163792654278743),(1163,139103993348298),(1164,19647258394216945615552526),(1165,869296444452176025),(1166,8302034746649273958553),(1167,113811198918801),(1168,842269349062525062),(1169,106115557187752),(1170,123709555335328),(1171,15503966423),(1172,103366643761299),(1173,932341340871843987),(1174,716152614698442886),(1175,9187518997881372934296),(1176,3579082724898160984081),(1177,16712015951),(1178,29319845718422572568412185),(1179,9298280538115193307307),(1180,106115221495968),(1181,1013431976446206112),(1182,1139516821281800360),(1184,10470006877),(1185,102814874558598),(1186,3383643),(1187,194069976924186),(1188,3394534208924291514397),(1189,8523287580894716879017),(1190,74357498236005668575912142),(1191,4612208481068501950493),(1192,3579028674007930372125),(1193,87421711769734),(1194,139103322103968),(1195,56221507693169416990826631),(1196,1139534414675976345),(1197,139103322218696),(1198,1139531664957218976),(1199,106115288629401),(1200,8302034753246746378393),(1201,36574286084320138514333728),(1202,869290946625511577),(1204,3449175),(1205,8191291231260800049294),(1206,26599578080260235488083990),(1207,3088727),(1208,869290946961080477),(1209,1139516820342284448),(1210,136353803935833),(1211,136354475982937),(1212,2892119),(1213,8191286701821508403339),(1214,8670811984542576214173),(1215,106114953126063),(1216,1121502422705242284),(1217,128658297323616),(1218,999886538988003475),(1219,8191196629828960985235),(1220,1139547611231617208),(1221,135805458309325),(1224,103366643826827),(1225,102815008776326),(1226,29319845722916825407553568),(1227,1058448728581857446),(1228,1062978718233223343),(1229,1040453573606457545),(1230,106115490054319),(1231,869290946961055897),(1232,16510623951),(1233,842266599142613106),(1234,3416411),(1236,136354878693581),(1237,1135044010932404326),(1238,1139547611231748312),(1239,1108012515215138985),(1240,106114483224733),(1241,139101174341792),(1242,68009899709672679297040544),(1243,15503966322),(1244,66801121396443998319747208),(1245,126457662914590),(1246,128656686170142),(1247,1135009371148263485),(1248,7121285481801016737945),(1249,113262583087151),(1250,1288047087694618638),(1251,1121524414145609758),(1252,8707921675708745990311),(1253,126458200178774),(1254,8302034753797106172061),(1255,842269899086766219),(1256,9150643530182193504463),(1257,1117022465396441256),(1258,8486340030308973068315),(1259,14564270256),(1260,12953485489),(1261,138553498763357),(1262,129206173802669),(1263,8523395675534191083655),(1264,8302034746649475555481),(1265,11806208971939372072977),(1266,1089974476467503274),(1267,6494024117452704669832),(1268,1135037413930401981),(1269,1135035764528513196),(1270,9298212957179056849065),(1271,1139547060603322573),(1272,76171477274750966398550184),(1273,968361341596418201),(1274,136352328261805),(1275,7084382987553988771984),(1276,37783211921949166198521888),(1277,9298010295746184970396),(1278,7932816108707785031814),(1279,8117288054694178029595),(1280,102816753819802),(1281,16712130646),(1282,98967926169768),(1283,1067481220227915946),(1284,8633918497494601515146),(1285,869296994677686418),(1286,309519770017597588028589858830),(1287,1121532112740901034),(1288,1117028512710705267),(1289,455616342022563348727372857480),(1290,455612715245090992391564951686),(1291,10403111055),(1292,16577650802),(1293,16576823382),(1294,117657945956491),(1295,1139543759182471338),(1296,1013426478082556073),(1297,63775301488567738366566414),(1298,13651153631026661179442),(1299,62868754639281254985629725),(1300,9298028310144627318940),(1301,14228791503),(1302,12987052816778924843040),(1303,129207784136843),(1305,9335146978822566682758),(1306,139103993348266),(1307,932332544376094855),(1308,1121523315976298665),(1309,1058448728581857422),(1310,42041297796418856933272514776873041942),(1311,139104597401820),(1313,788225053687013522),(1314,67102245961128243788775583),(1315,16712130787),(1316,8634013077484957196457),(1317,139104060407989),(1318,999912930287362246),(1319,103915594293390),(1320,96218677321870),(1321,1035924132972388494),(1322,9335169527061367455956),(1323,999912930219769991),(1324,67102319806644185816260750),(1325,87421443301514),(1326,129757875929289),(1327,1058448726903808046),(1328,9150688575525389566132),(1329,1013416029702013078),(1331,123709823844559),(1333,1108012517094449353),(1334,932336942758183047),(1335,7084252354570109820987),(1336,864778000343892001),(1337,2743311563229971660030379835406394982795665550),(1338,1508151481191854639991455113980358523606682821368768241806),(1339,1117022465396703432),(1340,134704738697416),(1341,123709622509772),(1342,7084401006900703273116),(1343,9076766471994505019527),(1344,8265136751053131653277),(1345,136904298930380),(1346,9187573052624927842478),(1347,842272646657925267),(1348,1121523314097250473),(1349,1089973925570625682),(1350,609136625290950872262014345303),(1351,76171514222288910174322900),(1352,1040455773166362759),(1353,9187586552975899041952),(1354,96218878566539),(1355,8117283551094550700171),(1356,123708951314630),(1357,106115020226720),(1358,5903674262249538699398),(1359,9150454358654194024600),(1360,15101231313),(1361,8191070527389724500113),(1362,76170628670472686065156252),(1363,74961702850856956909060248),(1364,123709286916241),(1366,1013431976714641568),(1367,139104059367485),(1368,76473229069259516830630032),(1369,977398780709625990),(1370,792729753094414482),(1371,1013412731167121555),(1372,1121531563521802409),(1373,79167991570447),(1374,95667175546895),(1375,1135043461982658740),(1376,1032516346314112931075363135519),(1377,3025599326898532638734),(1378,10551929440923711389721),(1379,9298023808193931870364),(1380,3394534208372723671062),(1381,16577749207),(1384,869298093786652817),(1385,15101206544),(1386,96218878656654),(1387,1135035764528881872),(1388,122606217748563),(1389,123708950913169),(1390,136904701509808),(1391,1544788004408262688),(1392,1058470169796796589),(1393,869297543762387097),(1394,136905574113464),(1395,123709622419609),(1396,13960085609),(1397,13959503921),(1398,931027631282565655659077173273),(1400,8523206506205483950226),(1401,134702725243050),(1402,29319698112917294823981078),(1403,29319698112917294823981070),(1404,1108019114164265138),(1406,121509860958363),(1407,711654513233231905),(1408,1040449725517127830),(1409,1558314197057093658),(1410,999913480378343563),(1412,1562802403186245664),(1413,3579082729849385910298),(1414,4280162592940008030282),(1415,9298023808193931911324),(1416,9076838540037124898950),(1417,1108009767711449202),(1418,5866758253904959512718),(1419,26599578134303431016497166),(1420,9076838540035916923015),(1421,1139516820946149533),(1422,8670987639222433071242),(1423,37782916774043986778521632),(1424,126457663193152),(1425,9187586568372015005905),(1426,1589839395724034140),(1428,1139531664017686696),(1430,1058459725509836934),(1431,9076888077435143315591),(1432,999886538786586657),(1434,999913480378728583),(1435,8634076139976448901318),(1438,69521425946094587946287304),(1439,8154420235271450837128),(1440,3025599326898532638742),(1441,69521425946094587946270859),(1442,1121520017039089872),(1443,1067476821644869837),(1444,1121523315976634537),(1445,1121498023584923801),(1446,73450914556265487358607560),(1447,74357498236005668575887560),(1448,9076838540037728886919),(1449,136905574113496),(1450,69521425946094587946270795),(1451,1139547611231649965),(1452,1013428127618662560),(1455,1558296053571608607),(1457,76171477315286115515269330),(1458,1013428677173059743),(1460,1558308699163516954),(1461,9113745534036764917967),(1462,1139544312227045589),(1463,999915679401984198),(1465,1062977068361744552),(1466,1139539911898521775),(1467,1013431976244936864),(1468,4611978784841914384415),(1470,9076892583233458749586),(1473,1040455773166624934),(1475,136905037242576),(1476,10551893412126692425745),(1477,968387730009702535),(1478,1135035764528775372),(1480,1121529913381945557),(1481,67103500276667713489895563),(1482,1089973925906169995),(1483,75264340138633835910406313),(1484,11806208973588706598929),(1485,62266653421680964301078556),(1486,968376734960574611),(1487,9076897096180008927444),(1488,1013431975707648145),(1489,106115422871725),(1490,71334297747781722267123744),(1491,123155906043937),(1495,9298280538115193675984),(1497,1121529913382019285),(1499,1711498158918238300),(1500,1013428674085757073),(1501,37783396492984787405086745),(1502,136902151184556),(1504,136905708437688),(1505,52896887902249042893193350),(1506,611613110053922998692634812616),(1507,73450914551758589800177839),(1508,9076838535089524097190),(1509,1139544860908806301),(1510,37783396492972693918031889),(1511,87420973490319),(1512,36573216146123571549315086),(1513,1139539913509290188),(1514,4021867635813772754988),(1515,65289853400915678606860424),(1516,916178996508921049908308009042),(1517,999886538719502471),(1518,4381495706021261461097490666356870),(1520,86748101947868244244430873),(1521,106115557032093),(1522,869298643810885777),(1523,106115422855328),(1524,103916265373864),(1525,9187519004480456212680),(1526,9076798001589942689875),(1527,1558314196050108445),(1528,139103993299125),(1529,3039579),(1530,3579064712150798041117),(1531,9003105586046356021395),(1535,8965964399368870363290),(1536,12986944727638820380743),(1537,8523413693780991524998),(1539,9335151502765642449052),(1540,139103053611165),(1541,9335115477815303315601),(1543,128656686399546),(1544,9335169527061367455961),(1545,9335174033410377916632),(1547,26297162157915291007500302),(1548,1108012517093924999),(1549,8671019180364488376496),(1550,127008761372873),(1552,999912926259847243),(1553,106115489857681),(1554,129206442123437),(1555,73753441168080974107852985),(1556,15839338695),(1557,139103993143472),(1558,1121525515335368909),(1559,123708011552925),(1560,1094504467595583690),(1561,73450914551748141218373770),(1562,14966579278),(1563,9334921797192064958609),(1565,37783211944482009621430304),(1566,9298212977522102575246),(1567,134702188298408),(1568,1121531562649469094),(1570,1108012517094400166),(1571,1139516821147566234),(1575,139103993274569),(1576,1058452027854938272),(1577,846779546028187787),(1578,1121529912375124149),(1579,9076843046387410387112),(1580,68010268703105896915665053),(1581,1121529913448865973),(1583,139104127402031),(1584,1058452027854921882),(1585,123709823836320),(1586,1135035764461666505),(1592,139100906021032),(1593,106115221364881),(1594,1589839395187032124),(1596,139104597278925),(1597,76171514222257020578660521),(1598,16711999710),(1600,129207784562893),(1601,14228791441),(1602,1121523315976560841),(1603,136903761952921),(1604,102816485367922),(1605,1121502421899804825),(1606,9298280542513240187096),(1608,8302034751047723122845),(1612,1121523315976634542),(1613,11806479192865622130720),(1614,11806479192865622065184),(1615,932341341542989970),(1616,1139547609687875765),(1617,9298280544713001541833),(1618,1040445877024710791),(1619,1135041812513849533),(1620,139102986281117),(1621,1139539913106366621),(1622,1058474020705149137),(1623,1139547610426310825),(1624,129756265054353),(1627,1139539913912099028),(1628,96722736381093845670297617),(1629,37782510927659966658904096),(1630,1139516820207952017),(1631,932341891634372743),(1632,616563959642325039907743424544),(1633,1121529911972421813),(1634,53199119357155448965939336),(1636,869297544769167533),(1637,932332544577454225),(1639,8191286701821508403345),(1640,69521536640073127620591777),(1641,1058462474557808840),(1642,900817241917956230),(1643,1049465171377447046),(1644,136905037054153),(1646,129207784546474),(1647,9335169523212271427798),(1648,1121529913650462901),(1649,1121524965713928361),(1650,36574286124867380446691360),(1651,8965964399368870273158),(1652,123160135016604),(1654,7600896314770914394139),(1655,1135035764528619696),(1656,121510599155912),(1657,9187586567821520969938),(1658,1135035764528775371),(1659,1121523315238363341),(1662,8597223194671170576554),(1663,139103993274572),(1664,136903157817513),(1665,1121530462600822953),(1666,129207784284330),(1667,9298276040561604960416),(1668,114362162716832),(1669,869298093987979421),(1670,129757875806377),(1672,3394534208372656488462),(1674,129207784399021),(1675,2332739578539458082275106189066272),(1676,623989790068512244248981635227),(1677,12987052816778589241376),(1678,1135035756072149085),(1679,869291496649851040),(1680,133055471313042),(1682,1040449725315375251),(1683,134702590951592),(1684,16711925874),(1686,1121523315305160857),(1687,8191142586633432539271),(1690,1540294300385599510),(1691,1540294300385599558),(1692,309521584070535900715876286496),(1694,34759864332708323501744142),(1695,4243165515952637394966),(1696,846779546095444138),(1697,1139532766079738057),(1698,9335174032858675609781),(1699,1139547609687883957),(1700,616565474415688383778048606380),(1703,127558181658824),(1705,1121520016837714127),(1706,8523391176882903441608),(1707,62870636662092568835793031),(1708,8671005639326553186472),(1709,1540294300318351382),(1710,1049465168827113642),(1711,106114953126033),(1713,76170960756886063776391339),(1715,1108019663920054386),(1716,103916398977117),(1717,8302034753247350628509),(1718,1687659),(1719,1917134),(1720,1687599),(1721,9335169527061300076717),(1722,9335169527061367193780),(1723,76170886767241738124050478),(1724,842272098110234792),(1725,1058448728715944075),(1727,869290946961080462),(1728,75264561558121061325463728),(1729,851283145454321821),(1730,103916399558813),(1731,11806479223652350337056),(1732,9298086840441269624910),(1733,37781330205425513064038426),(1734,129205167022126),(1736,123709890822301),(1737,8302034751047790559389),(1738,8191196629278802469006),(1739,102816485294234),(1741,96217938935951),(1742,9003105606939492958388),(1743,74357461319992925412966534),(1745,106394769969700992501547040),(1746,102816753819818),(1747,101716571013289),(1748,3579082724898228133917),(1749,121510397894802),(1750,1139547060603052205),(1753,842269349196808334),(1754,138548934877277),(1755,1013397337601654926),(1756,127558450053296),(1757,16711925975),(1758,10469777501),(1759,139103993397424),(1760,8486335536606225973407),(1762,68010268631032906560807060),(1763,1103501218603802792),(1764,851283145991192733),(1765,16912228445),(1766,8670987641421523443881),(1767,9150512881256066981969),(1769,869298094256513184),(1771,10552375365456609140758),(1773,435806883542358030672054009992),(1774,8670987641421523443850),(1775,869293695874416782),(1776,1108009767241400434),(1777,1058470170803527855),(1778,8671005641525643567272),(1779,927828394523099279),(1780,138553297805468),(1781,9298172445125053251740),(1783,102816350888050),(1784,16510623959),(1785,544755279439118145865691332752),(1786,16577781874),(1787,76170886767241738325426342),(1788,127558450012336),(1789,1013432525933666450),(1792,71334261102031692769755288),(1793,842271545871089778),(1794,96768768532615),(1795,130304208887976),(1796,98967926202536),(1797,12081045550),(1798,1139540462124204220),(1799,127007553093801),(1800,101166882226240),(1801,129207784300717),(1802,1008923428546789520),(1803,544741980111323183732053065862),(1804,8633913992795529773222),(1805,1053944579802652841),(1808,1135035764461805769),(1809,136905037242544),(1811,1013431976714764500),(1812,139104597401788),(1813,15839396009),(1815,1540340481685913687),(1817,1135020362305347662),(1818,7896161342680993431751),(1819,74357498236005666092597415),(1820,102266662445191),(1821,70730536107033769406750889),(1825,1121523314768380072),(1826,128108541042835),(1829,96768768655499),(1831,1013431975439237273),(1832,128104850071694),(1833,73449143457137738346905756),(1834,1135044010999939241),(1836,846779546430816403),(1837,846779546430857363),(1839,1121502421430018193),(1842,102265050619931),(1843,869298094323654809),(1844,1121531013027692725),(1845,1062978720179241074),(1846,68010268698602847581364384),(1847,8356976741354039034996821630394400),(1848,900812294585450633),(1849,65288783476248604570755208),(1850,1139545409590984885),(1851,1058473471284658290),(1852,1008911880251736097),(1853,554662729721712285920464666768),(1854,1008925627905581208),(1855,128658297012282),(1856,106114214731921),(1857,136905037045961),(1858,1058444880223993998),(1859,136354878570616),(1860,999905232698990749),(1863,138546586230899),(1864,851279297364951182),(1865,8744765612167649624208),(1866,1049437680969285774),(1867,16510476447),(1869,11806564761258609205280),(1871,8265010639266368323617),(1872,130305752514731),(1873,75264709114048804916887704),(1874,7084252339176946802713),(1875,510087819961685794521800114310),(1876,6494042131852153766027),(1877,12802603403636021887036),(1878,8523418193530180657295),(1879,9335110971466762797228),(1880,113812943659143),(1881,37783396492984789082775574),(1883,14020088512500852023325),(1886,1035945026109628550),(1887,1058449279075877039),(1888,711654513434615946),(1889,1058442681200779430),(1890,106115221545021),(1891,7711671356454748782744),(1896,7600770212331275804806),(1897,8707921672962047344783),(1898,103366643605651),(1900,1058473471016042667),(1901,11806767466672885719072),(1902,1139547061408465069),(1903,1292596320880222230),(1904,1135041812513841332),(1905,136347831410803),(1906,9187586561772730458265),(1907,7490224873471770607772),(1908,136353804386393),(1909,16711950551),(1910,15101321294),(1911,846779546095444074),(1915,1121531561172869304),(1916,1121523313359052973),(1918,8671010152272834715817),(1919,16309215439),(1920,9298280542513239957673),(1921,8302034751046783672473),(1922,1013416031379914905),(1924,8486295003659689410694),(1925,1139513522210095258),(1926,846779546028318867),(1927,70729023428980979902242951),(1928,86871888060443),(1929,15705358383),(1930,1916975),(1931,1917102),(1932,10551893412126692392977),(1933,117657944973335),(1934,117658348617751),(1935,123158188507169),(1936,127557241798801),(1937,869298093987979409),(1938,5111721881337825933207185560600721),(1939,2398328957001978265617),(1940,5821668117791996939387748397580320),(1941,114910240563337),(1943,15705161775),(1944,1013431426757140633),(1945,136903157735593),(1946,869298093920878737),(1947,96218677239953),(1950,59848285179034902077702279),(1951,14967038030),(1952,1013416029702013070),(1953,6457081089160232771719),(1954,11806461196059701379097),(1955,9298212983018318332079),(1956,98967926202513),(1957,71032730677460326759514268),(1958,1558357077674909727),(1959,56825306493165181198278795),(1960,65287861012938631364616327),(1962,1058470169058599051),(1963,864776896872423488),(1964,70729798237268071574225031),(1965,9187586568371209437337),(1966,9187573052624927580329),(1969,129206509478058),(1970,1013428677307007121),(1971,8302034751044568981649),(1972,1013431972486389905),(1973,1013428677306998937),(1974,716158662683549838),(1975,9076892583233727119506),(1976,32038452901873012317683722),(1977,127007083323537),(1979,96768768655375),(1983,963885233048445062),(1985,37782510891627869292978198),(1986,106115020251311),(1987,1139539913844588713),(1988,139100033491101),(1989,792725903058739334),(1990,8302034753246545051801),(1991,57128423450335020332531856),(1992,37781330205429910439452686),(1993,1139547610426310869),(1994,1558298802887548957),(1995,126458871267424),(1996,1121530462130741401),(1998,136904298799280),(1999,1121520017173348512),(2000,1013431976714248337),(2001,1139547611231649980),(2002,1139512972722692265),(2005,127557241938065),(2007,1860055372090916890),(2008,9187491980683266064544),(2013,139103993200816),(2014,1013431976714698841),(2015,1139534415682797728),(2017,609139950242958847791714320518),(2019,139104060121269),(2020,14967038048),(2021,129757875871889),(2022,707145415577936006),(2027,76169411027718040785748122),(2029,76170960752404454381551783),(2032,14967037982),(2033,9298023808193999020188),(2034,1135043453593067613),(2035,1917007),(2036,9335174031210079502548),(2037,792727003308638254),(2038,106114147655696),(2040,134700644655253),(2041,1134986277444886544),(2042,1687726),(2043,1134993974026280990),(2044,127556302250144),(2046,11806461178465904492561),(2047,14966579286),(2048,1425511),(2049,1884334),(2051,86742825904327641916506138),(2054,14966972446),(2056,139104462839981),(2057,1589819052812451862),(2059,34759864332723166975877142),(2060,10551893430268634284049),(2062,8966176092743833985205),(2065,122607224742041),(2066,869297544567718041),(2069,86445058939785592957034518),(2070,7121285480151480795289),(2072,1008893188419747873),(2073,136904701509805),(2076,616564568016516616730908983448),(2077,435805674616520401644369838214),(2079,1099011915513651410),(2081,1121525515335106733),(2082,869290946692645017),(2084,138553901826172),(2086,9298167937122211668057),(2088,8633724803119682150415),(2089,130872714015405558066536474),(2091,584378731125893080478945517743),(2092,869298094524981421),(2094,4239479217460481894408915371786376),(2095,1139534415682609309),(2097,8191196629278802469009),(2101,56825306493165181198278796),(2104,96218677125259),(2105,76473708765686172845818030),(2106,74962034928283478948176070),(2107,9335110971466964222126),(2108,309521584070576447957808676896),(2109,126457663143994),(2110,1108019114163789971),(2116,96768432914478),(2118,9335065932723656450247),(2120,7600743172038122463310),(2121,932333094467477639),(2125,1040445325121503367),(2127,9187591041181961060522),(2129,623996740321928744308330168472),(2133,113259361591311),(2135,1558296054108479519),(2136,3394570237169742635030),(2138,8302025739450220486801),(2140,1139540460647653546),(2147,8191223650876633850006),(2153,1121529913381945525),(2155,67708074110159690749141139),(2158,67102356695636981086159007),(2160,9187491980683265974429),(2161,869293695404605597),(2162,869290946088640665),(2163,106114617417881),(2165,15436726446),(2166,128657894522976),(2167,1425515),(2170,1017936124017287282),(2171,1121518916453343385),(2172,1558308698827866138),(2176,11879653422),(2177,1139540462862172328),(2180,121509860958346),(2181,936862535235395729),(2182,103915929821352),(2183,1121530463943196888),(2184,96768433111086),(2185,1089974476467544234),(2186,41211017378985272475168485672222105775),(2187,8486524694388450672815),(2189,9187577554574280925337),(2190,93469629595694),(2193,544755278406032920444407013520),(2194,136352327991353),(2195,1139547061408768205),(2196,9335065933273478963345),(2198,1058448727910498350),(2199,8191349778607792300230),(2202,76473598035676636861104336),(2203,76473487373226593046085793),(2204,136903157948592),(2205,8191075032088930623626)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2536394 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16345d98c2521d5 0x16a43868ab9048e 0xe5c33c442b9542 0xa1426c858f0742) (w 0x1a7c55044d98b1a 0x1c34297442b8856 0x14be215858b0b1a 0x176e120829f06c1)) (q (w 0x16b42978be70a5e 0x1a7c5d98c268a5f 0x10ae297842b1542 0x16a4547827306c1) (w 0x10ac01c870d053e 0x392c2f690ea8a5f 0x163438680090806 0x232c0ab48018b16))) (q (q (w 0x26fc1e0876d1376 0x1004014807310c6 0x162c2c780390b1a 0x202c45f8ff49017) (w 0x2bfc0c680fb1002 0x13a4098831d1be6 0x9c455c8e551dc2 0xd84139826504d6)) (q (w 0x14bc1ef85db076e 0x16942c7858b0b1a 0xd1414f85a90b5a 0xe4386842b1946) (w 0x211c79387fe831b 0x37dc42b88590cb2 0x9cc132826b1e3a 0x163c2c5858d0482)))) (q (q (q (w 0x63401c8345053e 0x388c31e85ca831b 0x6341b0431d97d6 0xaa4155418d853e) (w 0x215c064857e853f 0xbf41e888650cb2 0x16b4549858d053e 0x91c0c685a90e1a)) (q (w 0x16a4386818d1526 0x22520c6c4af0b5a 0x2d4c5918df30cf2 0xce419b84af0946) (w 0x63412283550676 0x16a42d2858f0e1a 0x360444d418d8b5a 0x1bac2c68aa10d3e))) (q (q (w 0x1bb4330865b05c6 0x6360c6870d0b52 0x37ca14fc2a10e7d 0xce419b81bb08ae) (w 0x107c738815e8543 0xaae1218e730212 0xce63fb81ef0fe5 0xce410281f3101d)) (q (w 0xce62328c1683e7 0x13ac26680f72245 0x9140878df3067e 0x208c435442b87be) (w 0x163438682f30506 0x196442b86550b16 0x13a6612886c8947 0x19442c684a3048e))))) (q (q (q (q (w 0x1694215865910ae 0x162c55085ad0b52 0x12e4204882a8947 0x63443784a310e2) (w 0x3dba251c58b10ce 0x379c44d8cfd1416 0x293c6128ff90552 0xbdc1e983d113f6)) (q (w 0xe42c7870d0cf2 0x14be2c685ad0b16 0x215c328858d09d1 0x288c41044e98cb2) (w 0xa8435382ab09d6 0x201c123807b021e 0x1634386828306e2 0x6342d685a90b4a))) (q (q (w 0x221c550858b10ce 0x407440f45db8ca2 0xf7c08782ab1be6 0x163445f886a8557) (w 0x196442b86550b16 0xaac51184ea8cb7 0x196c123810f0d4e 0x219c2d685a90b4a)) (q (w 0x13a42ed86550b16 0x196442b852f1542 0xaae443807b0946 0x18846f3831b15f1) (w 0x9946d3866505ae 0xa8412382f304e6 0x16b42d2858f0e1a 0x2d32150c58d1542)))) (q (q (q (w 0x201232dc5c5195a 0xa8432d8e870556 0x128c29784e90bb6 0x162c32c865510ae) (w 0x163455083dd031a 0xaae0858df28543 0x21cc2c682a110c9 0x79c1a042a18072)) (q (w 0x10ac175882d0f92 0x309445f865b048e 0x1964328885710fa 0x220c43b87fb20f6) (w 0x16b42d485a50b1e 0xf7401c858b10ce 0xbae443858d1542 0x26944b4815121f1))) (q (q (w 0xbaa0a8c7370e72 0xc0c12342a18542 0x27aa175c77d185e 0x2f9c62882f70c22) (w 0x197c02f89988607 0x16340838d97156a 0x17e14485a90b4a 0x207c1dd826717ad)) (q (w 0x22fc6d38d4105a2 0x309402f824705e6 0x16a401c8aa10606 0xa242c5858d0b5a) (w 0x162c4338bd10542 0x1fe403d886d0ff2 0x196442b86510caa 0x21b45e3886a80f7)))))) (q (q (q (q (q (w 0xa8403d84b910de 0x194432a858b10ce 0x91a03dc65910ae 0x22fc5508c2500be) (w 0x215c03d88bb1182 0x163432c86550ca2 0x2104150818d0b16 0x17e2c688650b1e)) (q (w 0x1ee0bc838906d5 0x17a083c03910e5 0x1a9c81f418d895e 0xbb476142a196c6) (w 0xd062e28ce08607 0x10ae18c8d8919c9 0x21ba251c6bb10dd 0x1a9c43744e98d42))) (q (q (w 0x1696352886e8a5f 0x21ba2d4c68710dd 0x19ac2e545ad8b8a 0x172e340886e8b8b) (w 0x21ba18fc66b063d 0x1a8c43745db8d3a 0x12fe25f886e8c23 0x131a261c4c310dd)) (q (w 0x19ac26644c78cd6 0x1316262886e899b 0x21ba32dc66b0d65 0x19ac2e446818d3e) (w 0x1a1e3358a8e8b93 0x21ba34ec66b14a9 0x2d8c437469f96da 0x1a8e5c8886e8d43)))) (q (q (q (w 0x21ba352cbb310dd 0x2be443745878b0e 0x1ace3358c8c8d4f 0x328a35dcc3110dd) (w 0x2e7c43747c98cd6 0x1fde3358c108fe7 0x2e523fdc8ef10dd 0x19ac65347ff8cd6)) (q (w 0x201e3358a609003 0x21ba265c66b0995 0x111c437468d8d1a 0x202e3358d72888f) (w 0x21ba407cbf710dd 0x1ae44374823920e 0x20b65a6886e8d73 0x35d244ac66b1db9))) (q (q (w 0x19ac78048978cd6 0x23be77f886e9183 0x21ba13bc27710dd 0x2df443748fd9986) (w 0x241e7d1886e9207 0x21ba49fc98910dd 0x2a1443749679ede 0x1eae3d5886e9313)) (q (w 0x27924c6cf5d10dd 0x3674437498f8cd6 0x279681f886e934f 0x21ba505c66b2021) (w 0x19ac83941418282 0x28c63358b2e9447 0x21ba520d07d10dd 0x339c437405580aa))))) (q (q (q (q (w 0x29865ff886e94ab 0x21ba532d0d310dd 0x19ac18c467f8cfe 0x1a1633586848633) (w 0x449a27fc66b09fd 0x19ac8894a698cd6 0x2a3e7f4886e950b 0x21ba29ac53510dd)) (q (w 0x315443749ad935a 0x2aae33591369527 0x21ba347c68f10dd 0x2f1c437413f827e) (w 0x5f6335817c956b 0x21ba30ec66b0c39 0x316c4374347868e 0x2b3e88a886e959b))) (q (q (w 0xb923a9c75310dd 0x1e9c43742e58cd6 0x1ac633586b08f4f 0x21ba472c8e510dd) (w 0x19ac54545ff8bfe 0x2bbe3358d209517 0x21ba50fc66b143d 0x2d5c4374af999e6)) (q (w 0x2bfe619886e95f7 0x2d2519ca3310dd 0x133c43740b58cd6 0x2c1e670886e899f) (w 0x21ba591ce5310dd 0x50c437417382e6 0x1c7638e886e8287 0x21ba458c8b110dd)))) (q (q (q (w 0x15f443745af8b5e 0x1b06360886e8afb 0x20921c5c38b10dd 0x19ac33e48258cd6) (w 0x1abe357886e8cfb 0x1daa320c64110dd 0x19ac27c476b8cd6 0x2c9e887886e89f3)) (q (w 0x21ba595cfc310dd 0xf9443746c38d86 0x144e289886e87cb 0x21ba2b6c56d10dd) (w 0xc5c437464b8c96 0x1a0e341886e862f 0x21ba33cc67910dd 0x136443740938126))) (q (q (w 0xc76335831c89b3 0x21ba150c2a110dd 0x19ac21543418682 0x16dc02f85bc8857) (w 0x19ae2c9851480bf 0xf417b885f1339 0x106617b841890bf 0x1682437c24113d9)) (q (w 0x449439049ed8f52 0x3a8a597c8171122 0x185c1b648f391e6 0x185e0b8856f071a) (w 0x1f86001809b0fc1 0x167416d90530f59 0x16546b64b33932a 0x191473a4b3990da))))))) (q (q (q (q (q (q (w 0x3b12322c7090e0e 0x43c0dc4b3b868a 0x2fd406e859e821f 0x22cc448883d0ad2) (w 0x25e469b40dd9102 0x15a428f8a2d12f3 0x22cc7ca883c969b 0x2b1425c808696af)) (q (w 0x14542658a18810f 0x1dac1234515877e 0x2d6e5d182468ed7 0x44925aec5410ff1) (w 0x21ca5b0c21f0432 0x2f8c7914b638042 0x82442088631cbe 0x25416b4b6783e2))) (q (q (w 0x257a5b6c24d05e2 0xebc1e787d18fa2 0x20ac0fe886896e3 0x308a5bdcc0912b6) (w 0x218c3fc882b075e 0x78c104820703fa 0x2104009824a96fb 0x20ac0fc81e50ff2)) (q (w 0x2dec5be88690af6 0x30dc47c424b9026 0x256a5bdccbd12be 0x80443480331c9e) (w 0x92c0f18b7b0ff2 0x2d765ae88688067 0x2d725bec20303fe 0x21025aec1eb03ce)))) (q (q (q (w 0x2df44318b5d0066 0x26cc4af40338496 0x82c42088631636 0x21a412581e303ea) (w 0x2dfe019882b0af6 0x2a8c453838f0899 0x684226438f9812 0x30241c787bd024e)) (q (w 0x1ef404786988343 0x229e0338a5a871f 0x44ea5c0c1d9019e 0xe3c4a98b810112) (w 0x302401b81a1118e 0x33c45381d68343 0x2c04a84ad0d32 0x302401b857b0342))) (q (q (w 0x2e9c5b888628343 0x2dfc3fc81a1071f 0x92c019882b0af6 0x78c1c7403383c6) (w 0x254c70b41a18a82 0x77405b8089011e 0x92e5ed8952816f 0x9ac6e340b7816e)) (q (w 0x296c7a8815b0e0e 0x19c4a9819f0346 0x2dec06a80cf1702 0x296c12f40b7816e) (w 0x22605b8089011e 0x254c0418745048d 0x296a041c02f006a 0x1d140eb8f4909a2))))) (q (q (q (q (w 0x331412340b7812a 0xf5c1c841a39e92 0x254c0e8814f0346 0x2240058095016e) (w 0xcc0f181a10106 0x2dec42040838a82 0x20ac5be8b5d10c6 0x216a041c1e30106)) (q (w 0x7f442088690026 0x20c409882b03ca 0x3c8c1e58d5e8113 0x44a205bc3af1636) (w 0x82443480390026 0x204c01980b710c6 0x1c1a05bc0890106 0xe45d083af0ed2))) (q (q (w 0x7c40f7886910c6 0x204c04480b71082 0x20e01981e30106 0xe457381551b89) (w 0x204c434805f079e 0x1c040f681f5075e 0x1fe401981e31082 0x55421140898106)) (q (w 0x1c1c6e286e30676 0x257a05bc3af1ad6 0x2da0aac81312ba 0x55410388690072) (w 0x20c3fc803303c6 0x1c1a05bc0891636 0xe45568d6b14f2 0x81c0aa41a1875e)))) (q (q (q (w 0x2c6c05b81a110d2 0x20c3fc803303c6 0xe409540898112 0x82c10288691026) (w 0x20c3fc808910c6 0x21a4009853a8113 0x79c10088131082 0x1fe4044882b03f2)) (q (w 0x2d92019c0330106 0x4c2de40838026 0x79c3fc84a50113 0x20ac0f180831082) (w 0x2a6c6bf8246816f 0x3a0417a809502ab 0xadc33341a18016 0x257c6af8ad10347))) (q (q (w 0x7ac4208c7306a6 0x7f440982010ff2 0x320c41580b710d2 0x2dc43482010ff2) (w 0x31ca05bc82b07be 0x3fd20f8c2fb12be 0x257c1548f370942 0x78c0f883d31e46)) (q (w 0x3c8c0d1895e84bf 0x7c412f81e307a6 0x78c2c783c683e3 0x7c440981fd10d2) (w 0x2b9c29d41f19056 0x7e4100881310d2 0x2dc41581f10ff2 0x42d40c68fa083e3)))))) (q (q (q (q (q (w 0x79c40988690ff2 0x7c442081e503d6 0x161205bc82b016e 0x20c0f8c0b70066) (w 0x16242578b768107 0x7c42c780b70066 0x35c2041c1e30106 0x276416a8857124a)) (q (w 0x3c0c01f89b906a6 0x49c0f1858f118e 0x36dc52d8de900ba 0x20c3fc81f91026) (w 0x2dc01981f11e82 0x7c42c787651056 0x163c3b241fd83c6 0x24b2100c1e303e2))) (q (q (w 0x2cfc52d8123024e 0x3c0c7958033154a 0x80446381fd0b1e 0x20c3fc81f91026) (w 0x78c41580b703e2 0x2de0f38ad28107 0x21b463987851235 0x3d9474088650ca2)) (q (w 0x204c0f387f9016e 0x20ac0f181f103ca 0x20e00980831082 0x163c00984af0b75) (w 0x1fe40f181e91082 0x218c101886903fe 0x16f2041c82b0106 0x357a05bcae7035a)))) (q (q (q (w 0x296c5d388630efa 0x6b604181e302b6 0x67c6af8b811e3d 0x19c05b81ad0212) (w 0x78c06780d500d6 0x1ef45d341ad8106 0x4041ea800910c6 0x19c0f181ab033e)) (q (w 0x2e9c70841ab8106 0x78c0d5815b14b6 0x316062808300ce 0x3145738bd71551) (w 0x31604181e308ae 0x218c5d38a9714b5 0x56c46380cb17ca 0x32e04181e302ca))) (q (q (w 0x218c5d3824b1661 0x3da406581091abe 0x78c0d680c5019a 0x3a045f140cb8106) (w 0x2f3c5d3886307aa 0x3da406580c30202 0x56a061c1e30106 0x314061905d142e)) (q (w 0x30e065808303c6 0x3160f1801302c9 0x218c0d6cf69174d 0x6aa0f2c0831abe) (w 0x78c06b806b016e 0x2de06280c30106 0x2dc041810903c9 0x32c0628101179e))))) (q (q (q (q (w 0x320c06740b78106 0x3161358be88187 0x4040cf87bd0011 0x4c0f18a5b02ba) (w 0x218c0d6808300ce 0x2dc041806912be 0x61447580cc8197 0xcdc12383b704d6)) (q (w 0x27d40d981bb01de 0xcc0f184ab0aea 0x2a8c5d3419f8106 0x32c04183bd033e) (w 0x6c20cfc0b7028e 0x357c5f180cd142e 0x20c0f1835306b2 0x31406b40cd828e))) (q (q (w 0x12ac554906b13ea 0x296c0048ba701de 0x67c0a3808303c6 0x2dc06580cd10c6) (w 0x2340458ff4818b 0x67c061801d018a 0x2dc0f180cd10c6 0x77c5d3408b8196)) (q (w 0x42c06580cf1552 0x4c0f1808b02ba 0x9ac06b408d8106 0x2e9c2558aa906c6) (w 0x2dc1de808d179e 0x404085878d0196 0x4c0f1808b02ba 0x1f4405b408b8106)))) (q (q (q (w 0x22e041808b10c6 0xf8400480590575 0x78c0d8810b0202 0x3fd2046c1a30106) (w 0x218c5d38095012e 0x91c084906b074e 0xf52046c083011a 0x2e9c4318be30fa2)) (q (w 0x20c0f1808d12a6 0x2f401a802f006e 0x3da404580b30176 0x3da4041408d8106) (w 0x2e9c4a981dc8167 0x20c0f18be310c6 0x2340458035005e 0x3d3c52d40b78166))) (q (q (w 0x78c4a981d9028a 0x234045802f0106 0x5341e7408d816e 0x2cc0468ba710c6) (w 0x2ee04580b703c6 0x218c00987d102bd 0x2ec059808d174e 0xf5205dc1e30106)) (q (w 0x78c08481531abe 0x2e9c43180bb0106 0x22c05980b7011a 0x9b452d815a8117) (w 0x21a2046c7911726 0x21040fa80b38256 0xf3c5f1808d016f 0x22c3fc808303c6)))))))) (q (q (q (q (q (q (q (w 0x7d47c68868811b 0xac40368d0b1082 0x2344af83ab0376 0x22c3fc808303c6) (w 0x218c10580b280db 0x1fe4041806d011b 0x234041406d8116 0x257a046c08b0ff2)) (q (w 0x12c420f81651362 0x22c04181e30256 0x1b422988c7011a 0x91c4ec87908167) (w 0x7d4420877d1362 0x20c0f1892510d2 0x22c05987f9118e 0x2782059c08d00da))) (q (q (w 0x25ec00440bb8af2 0x78c05ed09312a6 0x21a40fa8841130a 0x1fe403680b30176) (w 0x30e04680830116 0x78c062c6e1081d 0x30c43281f51082 0x23405980bb10d2)) (q (w 0x22c3fc808300da 0x32e009815c8187 0x296c00481df002a 0x7d442089850186) (w 0x23405980bb10d2 0x1fe404181e300da 0x34bc20740158116 0x5443281010012)))) (q (q (q (w 0x78c062808303c6 0x1fe405b88650106 0x16e2036c0830116 0x54085818f03c6) (w 0x3642046c06d0106 0x78c0c7808d123a 0x1b404180150216 0x7d405e8840811b)) (q (w 0x404036808d10d2 0x78c04587f9002a 0x439443140158106 0x1654368858d174e) (w 0x1b600a808303c6 0x22e04181e321c9 0x24328858110d9 0x2547b6806d10ca))) (q (q (w 0x2e9c434820b0ff2 0x54005808b10c6 0x49c065408d8106 0x78c084808d005e) (w 0x2e9c434820b0ff2 0x54005808b10c6 0x2bc4784408d8106 0x3d2404882d705aa)) (q (w 0x78c0468091848e 0x82c3fc80951eda 0x22c4318ba710d2 0x23604180150016) (w 0x294417889e70011 0x3db40468035029e 0x82c5d387f9012a 0x21a4005808b10c6))))) (q (q (q (q (w 0xd600a808303c6 0x20c01a8305094d 0x4114207408d83c6 0x21940f1808d0e02) (w 0x5401a858f00da 0x1c04045840e811b 0xd42c7806d10ca 0x3dc6fd40b3802a)) (q (w 0xbe40368ff4816f 0x12e419c40bb8166 0x3cc0bc8d11032a 0x1cc00e800910c2) (w 0xcbc19d8067034a 0x39cc06b80d5022a 0x15846c88037089a 0x78c08480130b7a))) (q (q (w 0x1b4432870d0106 0x219c2c78841031a 0x2cc00a80350b16 0x364404440678176) (w 0x91c03480d7006e 0x23405980bb00ce 0x78c00a8035031a 0x10e443140158106)) (q (w 0x5440981ef03da 0x163c4e685b6806b 0xd4033c841006f 0xd6009808303c6) (w 0x15e42ba8a211fd9 0x218c3fc84af0b7a 0x20c0f181ef03da 0x78c03380151026)))) (q (q (q (w 0xd600980350106 0x1954437834710d5 0x3eac43282650066 0x2a7c5f183d304e6) (w 0x81c3fc8d5f16ce 0x824431808303c6 0x54409803510d2 0x1a6015885680cf)) (q (w 0xd1403385670e41 0x2a7c1e988710702 0x218c3fc8d5f16ce 0xd44348209040e) (w 0x20c019887303c6 0x2ee2019c0151026 0x21043fc88690026 0x20c0f782050412))) (q (q (w 0x20a01ac0151026 0x19e00981e3006e 0x19c42081ed1fd9 0x20c12180151026) (w 0x19e019803510c6 0x19c43482071fd9 0x204c041803510c6 0x560198243002a)) (q (w 0x21ac42b8f731b21 0x4c32a86590b7a 0x1634432818d0452 0xd617c91388067) (w 0xcc00982291ecd 0x19e00a875a8067 0x1b61158e6d1ad5 0x36442bc849716b1)))))) (q (q (q (q (q (w 0x4002036c22b00da 0x44c59b886b0f3e 0x2cd2046c01307e2 0x314c52a879f087a) (w 0x3c747598f2710ae 0x2104409808d10ce 0x25147a688c8811b 0x19c7c8876d00e6)) (q (w 0x6a4420808d10c2 0x125c68c85bb0426 0x36442bc857510e6 0x1fe400a85610af6) (w 0x4c2c688710066 0x3c72046d12510c6 0x299a059c1150976 0x8ac2dd40bb8026))) (q (q (w 0x2ec6c8808d092e 0x2102046c58d0026 0x2f6433801507de 0xda061cf6d0011) (w 0x17a01bc0130426 0x299c01640c598b2 0x2c7a066c57b0197 0x3a0c43082db0c66)) (q (w 0x21b4046879f1f3a 0x195c327886510ae 0x36440ce81a90caa 0x33443980cb0ac2) (w 0x54115822510c6 0xb2065c86b0026 0x4c43580cb124a 0x89463e808c805b)))) (q (q (q (w 0xd1464d88728197 0x33600a82e31f26 0x21cc067c381049d 0x449403382db0782) (w 0x218c00a80cd0a5a 0x356493802c819b 0x218465c8c7d2249 0x35ac7138863019a)) (q (w 0x21b40168013002a 0x4ac01987f90ca2 0x1acc7748d3c8217 0x232c3b6810b0af6) (w 0x3544338f1d1e32 0x4c00a812b1026 0xcc85587f9005a 0x35601b884110ca))) (q (q (w 0x1acc52e8ee3176d 0xb400985611b22 0x35401c8873031a 0xfd447988708217) (w 0x8ac11288631026 0x543f2810b00be 0x1c3401985cd0026 0x196442b88bf031a)) (q (w 0xb4432865110da 0x42e06a858b10ce 0x23ec0b3857710c1 0x91c08588cb1712) (w 0x3542c588bf184a 0x215c01987f92156 0x2194328865910da 0xb401b8841002a))))) (q (q (q (q (w 0xcc06580c481ab 0xb62c6802d0026 0x1f9c37a40cb81aa 0x354c06240d58ede) (w 0x42e2c6822b21c2 0x91a089c26b1d45 0x215c4728a65131a 0x194432c886b10da)) (q (w 0x32c43280130caa 0x18143018ea2828b 0x1274009812b1b26 0xcc0a2858d0216) (w 0x516065810b8946 0x8944b08f310189 0x2362c68033011a 0x5447d80332155))) (q (q (w 0xb443080371082 0x238c7c58e72818b 0x16b401988bf0c96 0x21b442b812b1bea) (w 0x1954328865910d6 0x219406584ed0026 0x16da0a3c225005a 0x162c02a814d8a62)) (q (w 0xb6c112814710ce 0x326c64e8067068a 0x218c06288cb0eda 0xb40a280cb002a) (w 0x4c6b5406790c2 0xb4065858b00aa 0x21b4350886a818b 0x194432a84b30aea)))) (q (q (q (w 0x204c0098bd100be 0x42ac062886705d6 0x19c11580330ff2 0x32c01b88410de2) (w 0xb4432814510e2 0x31601c905e80cf 0x21cc2bd8039078d 0x334436414780ce)) (q (w 0x21ac3b686511c4e 0x2f478c83e91196 0x204c0098f1d1dd2 0x542768147044a) (w 0x1fe401c886510c2 0x210401680332156 0x21cc2bd80c5006e 0x93a05ec14500ce))) (q (q (w 0xf04296838105b6 0x1944465886d0eda 0x218400a912511f6 0xb401990ab10ca) (w 0x31443180371082 0xb60a2806710e6 0x219c01682250299 0x21cc01c857b017a)) (q (w 0x4c02f402d80ce 0x19a471b834680cf 0x21ac2fd8ab50b5a 0x1c345508fe70caa) (w 0x13a412340bd90ca 0x1b9c56b86050c7a 0x14fc254860319b2 0x128c033857b1b22))))))) (q (q (q (q (q (q (w 0x24ea033c0cb0066 0x17c6c88575017a 0xb4033808d0026 0x215a02fc0330196) (w 0x3c9c32882db1dde 0x6a402a8f1d01b6 0x1fe401680cb002a 0x894115912510c6)) (q (w 0x234855886500be 0x15601b88410066 0x215c436876d1215 0x3c6479386511196) (w 0x19e42080151e3a 0x19c2c589270d85 0x4c892886500aa 0x32c0168037011a))) (q (q (w 0x8ac43180330ff2 0x32c085805f044a 0xce2d6886a805b 0x32c42ee856b0c99) (w 0x26416b84a11e42 0x1562b481c4806f 0x8c46748e0d0ccd 0x91438481af06ca)) (q (w 0xbf401e86470482 0x2c2a02fc3ad1366 0x1b4c1b840678972 0x147c5fa40bd8fbe) (w 0x17c436940c58972 0x90413e857e819b 0x2f4c22e83ea81b7 0xbdc127410b8dfe)))) (q (q (q (w 0x51e1d88d46828b 0xc420a6ce9f11fd 0x2f220a7c00b0232 0x8240fd4153882a) (w 0x574752888882bb 0x7e441a415d9026 0x67e12b8803103a 0x20b20d1cff102bd)) (q (w 0x1dd41e041a587ba 0xbe42d341a98f5a 0x355c7e680d28357 0x135c26340d385f2) (w 0x57c0e88f24835b 0x4246a286ad067e 0x24438686eb0b1e 0x1bb404a8e511eda))) (q (q (w 0x2462c7800b0e1a 0x68e10a81a31629 0x1c3437682e311cd 0x1bac0d181270622) (w 0x1c342c7800b012a 0x6be32c8d168347 0xd540ddc01305c5 0x1aac1d48372838b)) (q (w 0x91c62f8d0c83b3 0x377a0f2ca0b10ae 0x165450581e50fc6 0x51459c41e5839e) (w 0x5160f283a90ac6 0x21a40f2cbf51055 0x2d320f3c86115b2 0x20ac409893508ca))))) (q (q (q (q (w 0x2b64432886910e2 0x276c2c988670b2a 0xbf418e41e98b1e 0x7be46082470abe) (w 0xbf4332841b1d25 0x91c2fc903303de 0x16542c981c51182 0x514386821b0b1e)) (q (w 0x84410b814503d2 0x3bf420c414583c6 0xf4c54d90a306ca 0x309468f41c585ee) (w 0x7be46087d705ee 0x6be43390ef035d 0x276c0d786591151 0x7a40f7886910ae))) (q (q (w 0x5142c985950b9a 0x67e2c7819f0b1e 0x23040d7c0c9048d 0x227a0f4c1451536) (w 0x215c1a286590856 0x7a40e288f91036 0x164c2ca8c23060e 0x20c0cf858f028a)) (q (w 0x2d6a041c58f10d2 0x246a0cfd045204a 0x163c00587bb184a 0x2c8228b390b2a) (w 0x20e0a2858f0106 0x22fa0e2c58f10d1 0x7a659c85950b26 0x7a412382f71535)))) (q (q (q (w 0x3fd40a2808312e2 0x267c12340838b2a 0x438c3be881283d3 0xebc58d8d0b04d6) (w 0x7c6419828283df 0x7d625c881b1615 0xd542b4817104ae 0x203440e88151846)) (q (w 0x91c1d4849b079e 0x1c340f78a0b03e2 0x514433858f0b2a 0x7be2c980830042) (w 0xf3c7e38c5f0ead 0xd920fcca9b0752 0x7e4386803d03e2 0x7bc09c85930b2a))) (q (q (w 0x24120f7c1450106 0x7bc1e783d3075a 0x20c0a2859503f2 0x1e846008d368107) (w 0x5163cc894512d2 0x117c23289790aa5 0x51625c81450ab2 0x7be2c7859312ee)) (q (w 0x7c62c7835710d2 0x7e661288bf048d 0x16542c981ef115e 0x7be328858f0016) (w 0x16540fdcc25048d 0x7bc1af865110da 0x219c2c7800b03e2 0x21a443985670b26)))))) (q (q (q (q (q (w 0x204c2ca88650b1e 0x2b742e2894c83df 0x17120f8c5f9049e 0xb5c16887190502) (w 0x38240d781f083fb 0x204c005835706be 0x163c2ca85930e1a 0x38a47f341af83de)) (q (w 0xbb412383370676 0x7c6135858f0016 0x240470d8621112d 0x1dea0ffc3630882) (w 0x2840ea80091566 0x83416b8e4b0bda 0xed4132827304e2 0x164c38689f506c6))) (q (q (w 0x7fc2c7800b0b2a 0x7fe2c7800b0106 0x7fc19b824f1671 0x7bc0d7881303e2) (w 0x17120d7c59510ca 0x110448081ef8512 0xf5c4ed41f184d6 0x1d2c03341ff8ac2)) (q (w 0x6c876878d0a32 0x264c12883110bde 0x74c14485c503fe 0x59c0e4818103a2) (w 0x1c345008da510ce 0x2c04185950b26 0x3f8c542401b8b1e 0x74c3b58d7905aa)))) (q (q (q (w 0x2c0f880830302 0xeea033c01b0b1e 0xd8c1be8c711df2 0x2c041801b03e2) (w 0x7c46e480670b1e 0xdf400d858f0016 0x7c400d8d7900ce 0x6bc409858f0016)) (q (w 0x19e2b381448037 0x24610a80910345 0x51645f85c50f6d 0x290a0d1c1890ffd) (w 0x6be002824704a2 0x435c004825111e9 0xa241238d9703a6 0x164c0a28b39184a))) (q (q (w 0x163c00581a30b2a 0xb3406141a39026 0xdb41c388628187 0x5c47ca879d0e4a) (w 0x19440fc883883ff 0x51412342019062 0x8040ff8c0f0502 0x51613c88670972)) (q (w 0x2fd4385846510ed 0x15a425c8b4d0a3e 0x3766e780dc8403 0xb8c28c8bf510c1) (w 0x20ac25c820101ba 0x219c041801b0b2a 0x78c2c981390346 0x163c434858f041a))))) (q (q (q (q (w 0x56c0a98cd481bb 0xb2c6cd810102be 0x2c38680a103aa 0x25dc28642018b1e) (w 0x4541718203802a 0xb64128895303ae 0x3742c988670402 0x1654432848b0026)) (q (w 0x6c2c7800b0ff2 0x20aa100c1c50272 0x1fe4245820112a2 0x20c2ca886510c6) (w 0x68c43081c505b6 0xa2c2e242018272 0x2812102c0091b3e 0x57c0b181090062))) (q (q (w 0x57c0758191040a 0x1c340eb805d0026 0x4e40d1801b0b2a 0x2c16482c70b26) (w 0x49c10240318b1e 0x80416380310246 0x2c2ca85930e1a 0xfa018c0dd0b1e)) (q (w 0x39cc0d881b31502 0x14c13f82470212 0x37409c801b0012 0x93409381d10246) (w 0x2c01881d505ae 0x7fc41540538b1e 0x6c613c84b910d2 0x21a4101848701a5)))) (q (q (q (w 0x4c0d880530122 0x73408a88670106 0x48c0ea81390036 0x14e2c7800b0b26) (w 0x14c004828b181d 0x2c2ca8123024e 0x14e09c81a30b1e 0xc410a802f02c5)) (q (w 0x2c050825105ae 0xbe09c801b0b1e 0x17407589530321 0x85404a8b1502be) (w 0x21a202ec58f0016 0x240808103028a 0x374018815f1d52 0x6c2c7800b0b2a))) (q (q (w 0x164c09c81a30106 0xbc02e8053005e 0x14c09c801b0346 0x94416c402f8026) (w 0xbe401840538142 0x163c005802f05aa 0x151c2d383e080bb 0x58a048c4e313ae)) (q (w 0x240450a80911f16 0x2540e781d50062 0x6c017805300ba 0x164c2c781390016) (w 0x21a425c81e48037 0x1a1a017c8670f66 0x2b745468e15195e 0xc6433881b0bf2))))))))) (q (q (q (q (q (q (q (q (w 0x1c34018802f10c1 0x21b41448ab0805f 0x1964328887310ae 0x219c434886500ce) (w 0x14c290886880a7 0x164c433802f1026 0x163c00d80830b2a 0xa242e28718805f)) (q (w 0x184a029c2d105ae 0x9347518d850f3e 0x1c342ca818100a6 0x20c2c9802f0036) (w 0x9342fc8ea2805f 0x188471140538e1a 0xb4416b82950e32 0xbc02981fd1c96))) (q (q (w 0x20c2c9801b0b2a 0x21b406783c0805f 0x1944033887310c6 0x122c2d087ad0eea) (w 0x21943fc8867224a 0x16543868031005e 0x164c2c7801b0f66 0x3fd42c788690106)) (q (w 0x1a72017c0130b2a 0x317c70a8ca91a92 0x38cc36e8bf11062 0x3cbc68b85610ad2) (w 0xaf42e690ef0cb2 0x44a018c7b310d2 0x146440d82e30bf2 0x164c3868fff0062)))) (q (q (q (w 0x163c041801b0b2a 0x349c5a94031805e 0x14e17982ed05c6 0x164c2c785191036) (w 0xc442b802f0036 0x16842308d368063 0x1db43b9878b0f52 0x6ec892405d878a)) (q (w 0x21a4431805d068a 0x20c00d8c350f66 0xbc01882db0b1e 0xbe4017c59310ce) (w 0x21cc00a8d8a8063 0x83c54e405d90c6 0x353c75140cf812a 0x29cc3268e0707ae))) (q (q (w 0x388c49785f9063a 0xb5438681ab15ba 0x206c0f340d39ee6 0x1efc067858f02ba) (w 0x164c00d802f0062 0x2cbc44940dd8106 0x3c2c1c089db0782 0x44940ae83131cb6)) (q (w 0x21a405e87750012 0x17140e48b4f0be2 0x183c51d82471bb6 0x206c89280dd139e) (w 0x33c7b9804101a6 0x20c2c780310f7e 0x164c00d870d0b2a 0x1060178b6d012a))))) (q (q (q (q (w 0x376c03883db1211 0x1efc16b8bc32076 0xbc5b6809505f2 0x164c0208a1d039a) (w 0x4c75140838036 0xb547b98a74817b 0x1ac543829505ae 0x4cc5e1903b048e)) (q (w 0x20c01887bf05aa 0x2db402081cd143a 0x1c342c98595012a 0xbe2b1802f0036) (w 0x22ca018c5c50bcd 0xbfc49740419fca 0x32941fe83c880d7 0x426c0f78b508107))) (q (q (w 0x26fc5378892819f 0x3762b78b6881a7 0x40e797843306e1 0x1b4a089c09d11d5) (w 0x3c4a09cc4f312de 0x2d0443c4145965a 0x215c877905082bb 0x127c11785bc8323)) (q (w 0x6ae508870e8347 0x21d20d8d04d1189 0x13ca069c0d3137e 0x40c20d9c51f15be) (w 0x190453b41bb856a 0x7423f86251d42 0x73601280230d12 0x13cc2cf851f1fc9)))) (q (q (q (w 0x1ce446589690f42 0x6cc46a889083af 0x5e46c541b383ae 0x6cc44488b510f2) (w 0x7342438661164e 0xb6c17b827911fe 0x8c08a8e050fda 0x75c0ae41b38e92)) (q (w 0x78c0dd415da056 0x6ec694815c8377 0xf7c43384b30326 0x136c51f84cd09ba) (w 0x121421488570992 0x52c6d58a670016 0x6cc0058d2882bb 0x136c6d58a67147e))) (q (q (w 0x219c0a584c907ba 0x4c409b84cd0966 0x147c38541d781e6 0x22ec45688bd0ace) (w 0x23a40b241e58cae 0x75c0f281e311fe 0x1214243842902ba 0x6cc42b800b1076)) (q (w 0x4c443384b3022a 0xf7400e80170006 0x28fc0a58a6709ba 0x1a246d584c909b6) (w 0x4dc01284cd0046 0x171c347401781e6 0xbcc3308a050bda 0x2c70287ed1eb2)))))) (q (q (q (q (q (w 0x10f4242847f0e1a 0x7401280230006 0x2114243871e82bb 0x1fb416d82f7039a) (w 0x64c42181bb1c0a 0x212c42a90010e92 0x1a2451f8017109a 0xc0988a6702ba)) (q (w 0x52c09b80250046 0xf7c1ee84cd1b56 0x3cc26484db09ba 0x8c0a788a2802f) (w 0x52c6d580170346 0x5e07981370262 0x5e00b85090645 0x20aa011cb4110c1))) (q (q (w 0x28ac41d413797de 0x1654284870e829f 0x8640a585ba82bb 0x120a0b2c0f30266) (w 0x13f428385bb0396 0x64e24e80170b2a 0x16540c9883b02c9 0x21a40b2c49d002e)) (q (w 0x13cc2438ade8327 0x219c099881b1076 0x165407984b3022a 0x13346948165002e) (w 0x64c00b859501e6 0x64e3a8885682cb 0x22020d1c3df0991 0x5740b241b396ae)))) (q (q (q (w 0x10dc52d415d802e 0x215a0b2c01702ba 0x49c6fa8a53028a 0x10f4030809d099a) (w 0x59407981290346 0x26da04ec01702ba 0x27474b41298b2a 0x44c242409d802e)) (q (w 0x57610686e08227 0x101c2668129002d 0x141c07984c907ba 0x3cc0894129804a) (w 0x5c04e81290b2a 0xd6449c4017802a 0x34342e98b72813b 0x21cc033886481e7))) (q (q (w 0x19e433881b10d2 0xf472a893704a9 0xf441cd84188227 0x17fc2e3412985ee) (w 0x3c441c6804482cb 0x16ca0ddc56f0c2e 0x82068ce2301a2 0x5c25d41cb924e)) (q (w 0x33dc2948017826a 0x240476c86e4826b 0x2ef20e6c70d0bfa 0x75e17b885f2086) (w 0x1fda0f2c9231d7d 0x5c31c8cff19ee 0x7be01c89b683cf 0x16d20fec2f305ad))))) (q (q (q (q (w 0x1fca0ffc58d04ba 0x136418d42019626 0x2c72101c335187e 0x1fcc1ef843b0d06) (w 0x1c3c0a189670406 0x9a42d68df51342 0x1434482511cee 0x19fc18b42038006)) (q (w 0x37d42d6890312ce 0x1ca43538c1a840b 0x2bfc3a38247058e 0x163455a8205000e) (w 0x2c442d789b7031a 0x39dc13485ad1bea 0x16d2101c2030d12 0x144a102c0390df6))) (q (q (w 0x132410286a11692 0xfdc21d87f3000e 0x37d41f083f30826 0x33741c587ab1cd6) (w 0x2be2103c2030b5a 0x37d410386a70cfe 0xc201420b8b5a 0x1eac25f8a670876)) (q (w 0xf741018cdd0716 0x16b46fa82070b0e 0x2c642d78402841f 0x33741c58d0514ce) (w 0x81c2c383dd0406 0x83c15085ad1bea 0x81e6fa82330416 0x38d20c7c18f0da9)))) (q (q (q (w 0xfcc669420b89f6 0x2d1436f882c841f 0x37d41058d670d42 0x82e0f782030b5a) (w 0x100c26c8e391bc1 0x16d412387f31c6a 0x37d45838b49168a 0x8a610582030b5a)) (q (w 0x38d41ff84c50011 0xc541ed82290d42 0x16b40c7820f11a2 0x1aec03081ef0406) (w 0x11a42da4061840e 0x2c4c2c388d10b1a 0x37d435d806107be 0x2c72030c2030b5a))) (q (q (w 0x9c32e868305ae 0x100c41680031832 0xf7410185b50286 0x81c030862314ce) (w 0x37d42d68b130b0e 0x9c0c6870e804f 0x50c2da40279bea 0x82c11486a11c6a)) (q (w 0x80c1f0845908aa 0x186013806103de 0x36e413182c718ad 0x16b46fa8c45082e) (w 0x63e01382070406 0x63c1f08c8100c1 0x62a013c5ad004e 0x5dc0e040619482))))))) (q (q (q (q (q (q (w 0xe7472c40818102 0x63e12681fc82ef 0x165a0f7cd8314c1 0x406440241fd8286) (w 0x166c12a42039132 0x82e42b820791ea 0x83e47b81d707d9 0x3dda114c2411ab1)) (q (w 0x1d4c280814b1c8a 0x91c13c8a93159a 0x2ef41e683810afe 0x8ce26183e0845f) (w 0x1d4c37586030296 0x1c3427483370ef2 0x16f43048d908497 0x163c33c85430dda))) (q (q (w 0x2112126c35f0e1a 0x7cc40b87fd03da 0x7ce179800a83db 0x2840e989a30011) (w 0x97e51d82578512 0xd7c120870d18f5 0x4041da41f383e6 0x18fc004815b0e0a)) (q (w 0x97c79e81d5039e 0x39442008c870f22 0x151413a826f04d2 0x7cc0b985db04ee) (w 0x50c386898d0fc2 0x2c2ca82410486 0x59414c41f386be 0x9dc29e87f304de)))) (q (q (q (w 0x50c38681730bb6 0x2c0f98e5506be 0x2c12082430aaa 0x394400986ec82cb) (w 0x7ce005835f0e1a 0x7f40f984731e65 0x9320b2c00b02ca 0x9bc7828679044a)) (q (w 0x163c0c685430dda 0x596386835f02ca 0x7ce2c7802d0cf1 0x9360a1870d0765) (w 0x9c12fc3270d8d 0x9360c6858d049a 0x5060a08ce304ed 0x21a42d081a910c5))) (q (q (w 0x241c1c08d03090e 0x540a9854909be 0x176c0b9851906b6 0x50413283450e1a) (w 0x5060a18165049a 0x50c3868b13151d 0x54c0a085c682a7 0x39f467f870d02e6)) (q (w 0x5940a1870d02e6 0x1c341004141849a 0x10c43941538286 0x6a665d886082e7) (w 0x10a100c5211025 0x21ca132c567164a 0x18cc59242698282 0x18142438b971b46))))) (q (q (q (q (w 0x2ae434086910ace 0x4c0a188670e1a 0x9a400a81650282 0x37320a0c24d10d2) (w 0x2b84123859b08f2 0x5960a1868f1bc6 0x228446189891179 0xaf432c90ef0cae)) (q (w 0x24840bb824684d3 0x82135c37d1b66 0x33c432142739162 0x244436085c70842) (w 0x2bec3d38277127e 0x1ad45f842758bb6 0x9fe1468a3484ef 0x2792141c02f07d9))) (q (q (w 0x25d2146c2a10b4a 0x330443e42958b26 0x24c23a8d1d1e8e 0x184c32889ad00a6) (w 0xa5443185190b2a 0xbb432440938506 0x1654049889a8533 0x16b41a088e28127)) (q (w 0x15b40fd42a18e1a 0x50404982a1103e 0x14841418655052a 0x164c43385950a32) (w 0xa0e34885a88127 0x1c32e81a50991 0x164c2ca874705aa 0x163c0498868834b)))) (q (q (q (w 0x408c10081c48127 0x30d42c988670126 0xa5648a88a48127 0x14c1ab9043048d) (w 0x14842d042a185c6 0x377451787fe8563 0x196444d8857056b 0x1fa215dc5c908ba)) (q (w 0xa144c7427784ee 0xa9431b42c78742 0x38c00784430092 0x2fbc2ae81970df2) (w 0x251439887e7037e 0x15bc3b6876f1196 0xf0412d80e48093 0x38e3ba87250786))) (q (q (w 0x8946488f3112c1 0x65e0b381be81cb 0x31020a1c1430d1d 0x163c33c42258d7a) (w 0xb2e01c8fbe854b 0x217a16bc58b00d9 0x1af40eb42eb8d7a 0x7ae0f58da883af)) (q (w 0x14e2178c2431c75 0x164446e42fb8d7e 0xc166fa8b2a85ff 0xb1a18ac58b09f1) (w 0x3c3c70c42c7848a 0xc8e01c91348637 0x140a057c0af1135 0x1cb4538433588ba)))))) (q (q (q (q (q (w 0x29453f433991fe 0x18ec428828e868f 0x5b40b5428f8926 0x2e320b5c83f13b6) (w 0x8241e2435f9356 0x91c3ba83551126 0x34dc1a28d010f26 0xe2c270882715ca)) (q (w 0x22d48198519190e 0xf8c56e82db0076 0x1f2a104c3f307c2 0xf841048b530c0a) (w 0x82681986bd07e6 0x17b430f88db08fd 0x2e1c56e82090bce 0x17341af86bd1356))) (q (q (w 0xd7e5268b3c8413 0xdce4ea865519d9 0xe2e590907b1226 0xa321c7c5ad1045) (w 0x16b47358341034a 0x27cc00d88bf048e 0x5fc0ae809b0516 0x45c1f0401b921a)) (q (w 0x1e3a04dc1230202 0xccc0af41018ace 0x19646128856822f 0x37320aec847137a) (w 0x226a0bfc1cd0b92 0x41220d2c5c50dca 0xabc1be43338ace 0x42ac0e04391854e)))) (q (q (q (w 0xa421d5c8cb074f 0x1fe449882918ac2 0xeac3b68c9d10ca 0x22143e284628757) (w 0x3f842c881790756 0xbe41238d6f1f92 0x164417682f305ee 0xeae2c88ff505b6)) (q (w 0x112a1d6c48717c1 0x21cc4368c25039a 0x21ac23185610ace 0x3fd40bc86510caa) (w 0x16447f08fc90756 0xdea1d5c59110ca 0xece5cd88311286 0x240414485fd0349))) (q (q (w 0x6940bf889a834b 0x3d546ee417f8e1a 0x223a0d2c89b0b92 0x25f42318167184a) (w 0x196442b8ebf1246 0x3afc4be8c7113b6 0xed632c885702fe 0xe7c05c81eb1071)) (q (w 0x118a05cc651073a 0xdec0b3894300aa 0x2e46a089210626 0x171419a8a91048e) (w 0x5fc7e48fe1076a 0x7f479f865910ae 0x6942c8858b0b26 0x162c2c9859103fa))))) (q (q (q (q (w 0x218479f865910ae 0x2a4413540558756 0xb242e2888d0172 0xbcc1238d970512) (w 0x7ac2c5859303fa 0x59c1c8865910ae 0x3f241d5886108c6 0x21ac02a85911fc2)) (q (w 0x5fe2c888650caa 0x19120d2c5670521 0x226c05c8d1d183a 0xbcc12381a50b8a) (w 0x162c2c981fd05da 0xeac430817f0ac2 0x16447f080551f92 0x2e632c88570ca2))) (q (q (w 0x171444d8a910765 0x215c17986391652 0xe9438482b318be 0x15a405c8e331062) (w 0x154430817f0ac2 0x16440fe8fc90756 0x191202ac58b0b26 0x3e2205cc3b11812)) (q (w 0x214090417f85da 0x20604088fb11a6 0x2a02ac01500a9 0xcbc0ca40858116) (w 0x28c42d7408b8676 0x1cfa0d2c0550d8a 0x2fcc51241eb8536 0x43746e9429b8ab6)))) (q (q (q (w 0x19ac57785168567 0x247c42b432f80aa 0xeae2ea862e866b 0x26021d9c2f910ad) (w 0x2d3a1dacba31246 0x1c342e2889b1c42 0xede2c6803900aa 0x1c3437386ad0d0d)) (q (w 0x22ac08d816a877b 0x219a0b5c855104e 0x80443443c580aa 0xbb442b4201878a) (w 0xf2613e8856878f 0x1baa1e5c0551dd1 0xf563868a0111e2 0x5e483d86051c85))) (q (q (w 0x54456243d78e1a 0x54625c811b07ae 0x5421ebc9331dd9 0x6341eb8eed077a) (w 0x91a0a8c58d0072 0x271c0ae83bd0c0a 0x1e1c3ae415d8e1a 0xc9a1ebc70d0512)) (q (w 0x184c1eb88570bf2 0xba41da43bd877a 0x1bb40f88361048e 0x196415d88570bf2) (w 0x5740a883bd0e1a 0xf2c1e2818d0b1e 0x146410080390b1a 0x2b720a8c2011dda)))))))) (q (q (q (q (q (q (w 0x195442b881f00a6 0xf2c0a888190cb2 0x8042c6818d0a32 0x9c7434151802a) (w 0x9c4e5415d86e2 0x2a4c0f941f18b46 0x226c42b8c25048e 0x5741268513064e)) (q (w 0x7c40c685190a46 0x20820aec0550b1a 0x1954328881f004e 0x8042c6815d1032) (w 0xbc0bd415182a2 0x158451e415d8b2a 0x320f8c4b90f1e 0x5d43ba873d0e5e))) (q (q (w 0x361588af50f5a 0x3acc3c584871cdd 0xd3c0a88d350c56 0x8061c48d3882eb) (w 0x5d402a81f110cd 0x3c7443381510652 0x2d8c430417580aa 0x21c3c781790ace)) (q (w 0x3c7443391251082 0x21c2ab802283e3 0x8e42084b90f1e 0x218c0108eb310e5) (w 0x3c740ba81f10046 0x21c402a886702a2 0x93a011c86902ba 0x8a0aeca0b127a)))) (q (q (q (w 0x23340214023802a 0x234c1d6800c82eb 0x3d12006c34f1082 0xac41c087ad0eea) (w 0x2e94243849910ba 0x2bd20f8c34f0c72 0x234c0bc8be1090e 0x237c2378aec849b)) (q (w 0x1eb43d28e770eea 0xd3c11080430be2 0xaee2e790128563 0xf8c46f80cd1ced) (w 0x5e4469896d0e72 0x16b413b40cd8236 0x7c4126885486e3 0x154433886102ea))) (q (q (w 0x21c40118f1d03fa 0x936194815100aa 0x219413b86550065 0x544430817510e6) (w 0xca4011824d0b2a 0x21c400688608067 0x15478e815110ce 0xf32006c0331672)) (q (w 0xce7c290f5071e 0x153c3dc85cf0bed 0x10c25a85650eee 0x1e8420584f30b3a) (w 0x1e2457a88df12d2 0x234c0bc87391196 0x9361a888611082 0x1e2443588df034d))))) (q (q (q (q (w 0x234c0bc80cd0e72 0x33612688611082 0x36fc4e984731ca1 0x3320d3c6391f76) (w 0x15443381511e3a 0x91c13b8032819b 0x309417b88bf0b5a 0x196432a885710d6)) (q (w 0x154386886310ca 0x21c406685950067 0x1b4a066c00d0046 0xbdc46f848715d2) (w 0x5e4877873915ea 0x218c420886d11a6 0x3c74438824d10c2 0x154433802302a2))) (q (q (w 0x33459c80cd001a 0x10c15d886a801b 0x7c443982b10442 0x5ca066c05510ce) (w 0x21c20f8c7730f52 0x5440fe8f1d019a 0x33619480550046 0x215c43585ad02c9)) (q (w 0x165443286590caa 0x336011800d019a 0xff4014889d0819 0x28cc2be80a504a2) (w 0x358a014c70d074a 0x14b411c85f105b6 0xa443981f10442 0x193c877882b10d6)))) (q (q (q (w 0x544420886d059e 0x3c7401181fd0652 0x33443880550262 0xa60668b39001a) (w 0x2af2066cb6310c5 0xe6429b81670f3e 0x1cf44158ac50386 0x3c7442087ad059e)) (q (w 0xcc06685950086 0x219c011815110c6 0x8e014800d00aa 0x21b4066814921dd) (w 0x3402a802310c6 0x215a006c8690052 0xe8453040238a1e 0x32019c1ef0053))) (q (q (w 0x3c44043400d802a 0x336016884110c2 0x21044398bbb1055 0x163c01c8871005a) (w 0x17d20a4c00d078a 0x177c0068149004e 0x345a006c813001a 0x159c25c869317b2)) (q (w 0x10c3d087c70f16 0x10c30a87a28293 0x1a0451541ef8ace 0x8868198ae503e3) (w 0x1ac1718ef71cf5 0x3402a870d2066 0x406080888280d7 0x8e625c85672161)))))) (q (q (q (q (w 0x93642b862710b1 0x172473f810b0201 0x309444d410b90f2 0x163412688e50563) (w 0x405c430424d8072 0x2f02194c11b0577 0x25a427984b30116 0x3427481510e1a)) (q (w 0x1ce446988608117 0x219c194811b0116 0x91a045c15100aa 0x504110c3610442) (w 0x6f402a8597001a 0x215c16d822886a3 0x21ec44186570352 0x22e20d4c8791cfe))) (q (q (w 0xbb411489830086 0x54446988cb0f42 0x195c4248268871f 0x9d40d4838f10ae) (w 0x46c0de835110c6 0x5040458361048e 0x54402a88670652 0x22c123824d001a)) (q (w 0x15443383290282 0x1e3a045c00d02a2 0x22b41f5811b91da 0x215c78986571902) (w 0x3400983d68353 0xc4c07d424d8116 0x240d6854909c6 0x3402a83d50ffe)))) (q (q (q (w 0x59c76f8ac481f7 0x9342e28c8501f6 0x3c6c433800d02a2 0x22c38680cf0262) (w 0x33e0de80550b2e 0x91c544847b14a1 0x28e412340fb8512 0x3406780fb0b8a)) (q (w 0x6f402a85970116 0x1c342fc80bc819f 0x82205ec243001a 0x159c0c8872b09de) (w 0x18ac3c78d3d090e 0x2f41238405104a 0x54406788570bf2 0x165c78d8867001a))) (w 0x5ec1bd00aa 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,2140056527769685803014),(5,123160269013145),(6,16644825240),(9,217),(10,33),(11,127008090284239),(13,581901641531058249762264522891),(16,139102583791803),(17,1058448727105191982),(19,129208120254578),(20,56523739206624817309761650),(21,14899601567),(22,1843357),(23,127008559587443),(24,9076852054136756682867),(25,6899870505871676227698),(26,1121510669914857617),(27,76170960644290025711042705),(28,16980386015),(29,1121525515335508175),(30,16980582593),(32,1135043460572577885),(33,1585335794821431328),(34,567608602161244327510371236169081812107281),(36,6510962999820755524364543172231183),(37,32039633637626512138633243),(39,1058473470882160855),(40,1058449279075876910),(41,1121523315305226415),(42,1827031),(43,139104932790350),(46,9298023736716883738650),(47,139101174341788),(48,74357276546275524396269682),(49,9113741038133316018318),(50,68009604453651418717520008),(51,76171477229706176044925043),(52,14899470382),(53,69823731228505835669135512),(54,8302034750497967579293),(59,127555094290574),(61,11585118263981107462175),(62,4564072061425240925225399421698192),(63,6936818042712249041042),(64,708127697291210525387945869330),(65,69823804943408592342737031),(66,1008928925030752289),(67,36574249186310247579598873),(68,123709823778976),(69,67404698830992976680050713),(70,136354543034525),(72,8523404687681718190229),(73,122608432701529),(77,4300375968708822302334909542457480),(78,106114214789273),(84,616568497505045712391198146712),(85,616564870321758483486350893181),(87,70730499339660705473618092),(89,8523368653383382794263),(90,6899847982375913971827),(91,1013432525933666459),(92,139101644169373),(93,15101296847),(94,38386002190219956111258069578790723609),(95,139103657795805),(97,433330701490600300893585883270),(98,36574249231376482302165021),(100,136904701354157),(101,15100780659),(102,557129238558749330036117209113),(104,76171514177248515786809518),(105,1135012671697158205),(106,1445724207648178236),(108,130304678666394),(109,1035930730445004973),(110,12765709912188188336154),(111,123708951101600),(113,1072090530805345312992550797344),(114,1013431975841865881),(115,124807925784691),(116,117277610963797497126060049),(121,9113754548933406236852),(122,1884207),(126,710606902395427608525661249562),(127,9113741038131101425834),(128,5111627768575031486932458081091606),(129,8634116672373028036728),(131,15101321340),(133,338959457301853843143740275715735820697622),(134,1121525515402617049),(135,66498779238556251163148428),(136,71637525826843542858285222),(137,75264266216528658778349702),(139,65288783476259050132545686),(140,67708074110133300188291215),(141,5111736707298673108370334647844886),(144,3172948079714691530758),(146,118207768879242),(148,1053948428227567776),(149,123709957578905),(154,136904701567183),(155,1558331241366437919),(156,36573843362474465589395478),(158,86871888846983),(159,8671010159418519142514),(160,136904164319346),(161,1017936123883069554),(162,8486434630639488647215),(163,1139547609687826589),(164,2535600816706494325581695402229792),(165,119311374639250),(166,1008905832937685025),(167,999915679401566343),(168,14966521945),(169,1099002568859394162),(170,7121235942204847161486),(171,10552375365458823733262),(174,9335110953324149801075),(178,8670987650767372279922),(180,37782510927656667318575121),(181,5111721881941182020352928272769056),(183,1666395090623062066),(185,1585405613809795104),(186,37782510927659966658969632),(187,842272646657949843),(189,1884366),(190,9335169523212002951283),(191,139099966382237),(198,15101321425),(199,127005338443918),(201,1035921382314131502),(202,1108019662846050418),(203,1288114707726852118),(204,70427898814747242390536340),(205,1013431975842234510),(207,869297544165064857),(208,67708074015558807927857297),(209,117661905821842),(210,127008022585479),(211,626472621950224191275012587695),(212,2776755874549864497742443393739243603190087702),(213,1117019166324998259),(215,8523206506205282558087),(216,9298276029016866521177),(217,104581233990634565132025938),(218,1139539913844580521),(221,38094624035527349346500811571492646900915645947921),(226,14966579296),(227,74962034941798676816322728),(229,1139537714217492667),(230,8671010168764770934953),(235,1121525515335245999),(236,5132066198220639748156705941659800),(242,8670839012187721556136),(243,76473229100792413421166707),(244,7121253956603356618905),(245,4021867631414115393576),(246,864778000075456545),(247,309520072913346968416393248800),(248,1121531011417104498),(249,123710024974450),(250,41210611658967890272669133318868172826),(251,29319845722921773545512991),(252,8671010163818981916847),(253,1058459174210756776),(254,1008928925903208562),(255,76473192207307014848250063),(256,309521584070535900715809177632),(257,708171223306572491213976625178),(258,9335156013512968044752),(259,8671005645373866885254),(261,8671005645371652227118),(263,9187586563423407186095),(272,616563962668018958346134683762),(274,136904701657254),(275,106390084357094681826557981),(276,1058472368081854637),(279,22747184120227439743511339021130726170348371574815),(281,950371684984184946),(284,309519770017719185218528862230),(287,14905261979072161218600),(293,75263860482750023713857650),(294,4766918436150781680300592126484505),(295,139103993036976),(299,581899222978442745702012502130),(302,76473192207307015183794383),(303,1121522765012779177),(304,12765709912188188352541),(306,4612208495364301062176),(308,1135044003617456175),(309,465521978510487084133728239750),(313,139101174456434),(314,626472923997180124048473301106),(315,139103993348302),(317,1139539912368292016),(319,1139539913509134475),(321,1108009765093417074),(326,9150643533480057020530),(327,1058467972115964090),(328,129204763983965),(330,8486511197880870289497),(332,1121512869407875245),(333,37783396492987539606880282),(334,4021867640759964278824),(335,4021867631414115442728),(336,75264303281175582538530969),(337,1414190210337841178),(338,1013432524591038578),(341,4462657536922256616090412386558096),(344,126457663053997),(345,549703714976504786934759162015),(346,8670987641421523443827),(349,56219293759581807932858390),(355,1058448728380383347),(357,139103322177696),(359,436897544447172630),(363,1013428127551463581),(367,932341891634348167),(369,136904701575352),(370,8670811975195317854323),(371,1918682085339255078928),(373,1121523313761779887),(376,8634098645877877235881),(381,9187591067023034753231),(383,1040455773166624945),(385,129204361732262),(386,71032915262005098922950770),(391,63145347823026137458639224880494960671),(392,96218408689806),(394,8523409193480435769459),(395,41210834812539132203813296226308243570),(396,9298276019114752237646),(397,8633913992795529773191),(398,616563962926336436768504914035),(399,98968060182643),(401,9335156010214433161424),(402,842272098110136459),(403,15436726319),(405,114859759342597481028821024),(406,127005338452137),(407,74356870898051536812916851),(408,3394570222326268510222),(409,1135033563759779933),(410,113810863169582),(412,8191219146726578593823),(416,1121525515335147634),(419,9076766471996182806663),(421,12987620270331973017617),(429,136904164516009),(431,69521425946094587946287302),(436,12482502683),(440,1139539913844834418),(441,8486430117694817927195),(449,1058470171138973835),(453,38219483530619879556163613757370875936),(456,102816216883354),(467,10552465430852086784026),(469,71335294376443485124878506),(473,11879456814),(475,1053969871254839411),(478,623997043660323416871504617587),(479,972895731106496662),(482,1826902),(483,11879686190),(484,102815948431406),(490,9187482970184066965658),(491,75264303245146786324979887),(492,14564352151),(498,76473671845176427259707506),(499,1139540460714762354),(501,1139547610694647886),(514,127007485927569),(516,4612231017209721741341),(518,1139527267380592797),(526,1112517766459023561),(531,9187537016679942447309),(534,8671010142926180556970),(535,127007553233065),(536,1558304300445458443),(546,940872213068874023329333911624),(547,846779544618819698),(549,1139539913106358440),(552,1067476820638146758),(561,3579082724898228133914),(563,15101321390),(568,9187519004479986204815),(570,138554170261628),(580,139103993200809),(584,71032693937111062030180550),(586,842268248410013742),(613,121510196109427),(615,1139531664151781490),(618,1058448728716075162),(628,136905640812658),(634,1917031),(639,9187518981388161622131),(642,70730646963157290909761712),(645,76171071446378598089932972),(649,9187518998982495109234),(650,67103537422388229118845078),(659,9335088452920950841551),(661,9076798001594171072659),(662,11807033183448947097632),(663,134704470073458),(666,74962403881174953736159346),(672,139103321661585),(677,1117015867454570648),(678,614086269754220192650973413528),(680,1121502421430042769),(687,9298280544711256645747),(694,1121515066619011186),(702,1139527816330846322),(703,1035924683063902376),(706,138553499295900),(717,1058448728514699406),(722,139104664068210),(723,136904701485232),(724,1108019663919792242),(726,129208120270962),(736,1013430876867518668),(738,15705333875),(740,15436898419),(741,135804921208946),(749,139104933027954),(753,9298086840439994327101),(756,1058448728715903022),(761,36573880323514957748928556),(768,1139544860908806312),(776,139104664330354),(777,136904903041230),(779,114860719424487788259008541),(781,8744815160559710814379),(782,9335043396581698388083),(789,34760196374128038619848726),(790,129206173671594),(794,626468692461627535022840209579),(802,1139531665427103925),(805,581901642158387174701452550258),(813,1135043461982355571),(824,69521499773585684761477273),(825,8671010148973494280327),(827,37783211921946417352228890),(829,119311374639259),(830,626472621950125095038565351539),(834,1121531560098865267),(837,1013431975909130400),(838,9003029042994028437618),(842,14027415695),(843,1058452027854938254),(845,8191201148272062488730),(847,1139540463198052466),(849,1121523315305521266),(850,1121523315909501042),(851,1108009767442727026),(852,113809051148334),(855,71031291772857637833588850),(856,1135043461982658675),(859,1040445325188653191),(860,76171477328791963172225138),(867,136903157686318),(874,1062978719844016334),(876,103366643802285),(901,3579082729849386254368),(904,213856219643910),(905,14832836784),(906,102265185853575),(907,960756330244797690802749276192),(909,222652312666118),(910,609104282466564586119798972430),(913,37783211944467164335308832),(914,3547451),(915,4612172457770182328380),(917,139103993397456),(921,1040455772629491881),(922,4503209977636267161068575451136026),(925,1121530462063755417),(926,3547423),(928,32039633624114613744893962),(929,9335169520462686978248),(932,1058448728514551943),(933,1008911880117420065),(934,3350823),(935,32038452888361113923944458),(936,1035924132972314758),(937,1004418178309595250),(938,3383599),(939,12953460782),(940,896312544523829383),(943,828746454143238280),(944,3383611),(945,3416379),(947,9187523506430144848025),(949,9334894773395143327859),(954,3547457),(956,1121531562716274869),(959,105563720744993),(960,3579064712148986077210),(961,1062978719843836079),(963,1103511113872875695),(965,3383639),(967,34760196396650438494257174),(968,869291496448450713),(970,1040428282691182727),(971,65288156192370657376477319),(973,3514715),(979,1099002568859426930),(980,3514721),(983,76171477274750968546287816),(984,76171477274750968546296008),(989,869295894897615001),(991,1040428282691068039),(992,135805190013017),(993,114860719424487788795879453),(995,3383667),(996,9298280544710786883699),(1001,14832738480),(1004,36574286084320138245832736),(1005,8634076139426088837262),(1006,135796196319257),(1008,1058472368014614667),(1011,3416445),(1016,3039553),(1017,9076897086833354768498),(1021,1121520564580032626),(1023,842269347921617011),(1024,1135041810500395123),(1027,9150688572223633391731),(1028,128658296733720),(1029,9335169523209788039283),(1031,9002857887516289294450),(1032,9298194926832661831741),(1037,1117015867252736089),(1047,37781330205429910439452694),(1053,999913480378310791),(1060,569500175253295125633465442336),(1063,75264709109550704324362413),(1070,1139539912368390332),(1087,1035941726299480203),(1091,15101321246),(1098,1139547057784463475),(1101,15705358542),(1115,6936818042712249041047),(1116,138554170458236),(1120,9298280536463375671411),(1125,3383583),(1127,9150621011629736509529),(1131,8670969627573977489550),(1132,6936818038314202529935),(1135,3449209),(1136,3088705),(1138,1121523315909173362),(1143,14430101618),(1146,1058448728514674830),(1148,869295894964723857),(1149,1288061931168718862),(1150,1121511768487010418),(1151,1008911880251637793),(1159,63144820787425168969048615455581233184),(1160,139104596893867),(1161,19647258443765338347929626),(1162,8486511163792654278743),(1163,139103993348298),(1164,19647258394216945615552526),(1168,842269349062525062),(1169,106115557187752),(1170,123709555335328),(1171,15503966423),(1172,103366643761299),(1173,932341340871843987),(1176,3579082724898160984081),(1179,9298280538115193307307),(1184,10470006877),(1185,102814874558598),(1186,3383643),(1187,194069976924186),(1188,3394534208924291514397),(1189,8523287580894716879017),(1191,4612208481068501950493),(1194,139103322103968),(1195,56221507693169416990826631),(1196,1139534414675976345),(1197,139103322218696),(1199,106115288629401),(1201,36574286084320138514333728),(1202,869290946625511577),(1204,3449175),(1205,8191291231260800049294),(1206,26599578080260235488083990),(1209,1139516820342284448),(1211,136354475982937),(1215,106114953126063),(1217,128658297323616),(1219,8191196629828960985235),(1220,9187537021627274739826),(1221,135805458309325),(1223,846779546363838579),(1224,103366643826827),(1225,102815008776326),(1226,29319845722916825407553568),(1227,1058448728581857446),(1228,1062978718233223343),(1229,1040453573606457545),(1230,106115490054319),(1232,16510623951),(1233,842266599142613106),(1234,3416411),(1235,9003029044094077141106),(1236,136354878693581),(1239,1108012515215138985),(1241,139101174341792),(1242,68009899709672679297040544),(1243,15503966322),(1245,126457662914590),(1248,7121285481801016737945),(1249,113262583087151),(1250,1288047087694618638),(1252,8707921675708745990311),(1256,9150643530182193504463),(1257,1117022465396441256),(1261,138553498763357),(1262,129206173802669),(1263,8523395675534191083655),(1264,8302034746649475555481),(1265,11806208971939372072977),(1268,1135037413930401981),(1269,1135035764528513196),(1270,1932097572362125344),(1271,1139547060603322573),(1272,76171477274750966398550184),(1275,7084382987553988771984),(1276,37783211921949166198521888),(1277,9298010295746184970396),(1278,7932816108707785031814),(1279,8117288054694178029595),(1280,102816753819802),(1281,16712130646),(1283,1067481220227915946),(1284,8633918497494601515146),(1285,139101174341747),(1286,309519770017597588028589858830),(1287,1121532112740901034),(1288,1117028512710705267),(1289,455616342022563348727372857480),(1290,455612715245090992391564951686),(1292,16577650802),(1293,16576823382),(1294,117657945956491),(1295,1139513521673158771),(1296,1013426478082556073),(1297,76473708734156024967446643),(1299,62868754639281254985629725),(1300,9298028310144627318940),(1301,14228791503),(1302,12987052816778924843040),(1303,129207784136843),(1305,9334894770645156020338),(1306,139103993348266),(1307,932332544376094855),(1311,139104597401820),(1314,67102245961128243788775583),(1315,16712130787),(1316,8634013077484957196457),(1317,139104060407989),(1319,103915594293390),(1320,96218677321870),(1322,6936818041062914310258),(1323,999912930219769991),(1324,67102319806644185816260750),(1326,129757875929289),(1327,1058448726903808046),(1328,6936818041063652671602),(1329,1013416029702013078),(1331,123709823844559),(1332,1139547060267753587),(1333,1108012517094449353),(1334,932336942758183047),(1336,864778000343892001),(1339,1117022465396703432),(1341,123709622509772),(1342,7084401006900703273116),(1345,136904298930380),(1346,846779546699382899),(1349,842266599142604915),(1353,1121515067424546930),(1354,96218878566539),(1356,123708951314630),(1357,106115020226720),(1360,15101231313),(1363,74961702850856956909060248),(1365,76473229073771364808401011),(1367,139104059367485),(1371,1013412731167121555),(1373,79167991570447),(1375,1135043461982658740),(1376,1032516346314112931075363135519),(1377,3025599326898532638734),(1378,10551929440923711389721),(1379,9298023808193931870364),(1380,3394534208372723671062),(1381,16577749207),(1382,1121523863517569138),(1383,41211017356698422500746382006816202866),(1386,96218878656654),(1387,1135035764528881872),(1389,123708950913169),(1390,136904701509808),(1393,869297543762387097),(1394,136905574113464),(1395,123709622419609),(1397,13959503921),(1401,134702725243050),(1402,29319698112917294823981078),(1403,29319698112917294823981070),(1406,121509860958363),(1408,1040449725517127830),(1409,1558314197057093658),(1410,999913480378343563),(1412,1562802403186245664),(1413,3579082729849385910298),(1414,4280162592940008030282),(1415,9298023808193931911324),(1419,26599578134303431016497166),(1424,126457663193152),(1425,56524108177538936877580402),(1433,29079742750146929419105613692732178458),(1435,8634076139976448901318),(1437,106114616631353),(1438,69521425946094587946287304),(1441,69521425946094587946270859),(1443,1067476821644869837),(1445,1121498023584923801),(1448,9076838540037728886919),(1449,136905574113496),(1450,69521425946094587946270795),(1452,1013428127618662560),(1455,1558296053571608607),(1456,1117016413451837497),(1460,1558308699163516954),(1461,9113745534036764917967),(1463,999915679401984198),(1466,1139539911898521775),(1467,1013431976244936864),(1468,4611978784841914384415),(1473,1040455773166624934),(1475,136905037242576),(1477,968387730009702535),(1484,11806208973588706598929),(1486,968376734960574611),(1489,106115422871725),(1495,9298280538115193675984),(1501,37783396492984787405086745),(1502,136902151184556),(1504,136905708437688),(1506,611613110053922998692634812616),(1509,1139544860908806301),(1510,37783396492972693918031889),(1514,4021867635813772754988),(1518,4381495706021261461097490666356870),(1520,86748101947868244244430873),(1523,106115422855328),(1524,103916265373864),(1526,9076798001589942689875),(1528,139103993299125),(1530,3579064712150798041117),(1537,8523413693780991524998),(1539,9335151502765642449052),(1540,139103053611165),(1541,9335115477815303315601),(1545,9335174033410377916632),(1552,999912926259847243),(1554,129206442123437),(1556,15839338695),(1557,139103993143472),(1558,1121525515335368909),(1565,37783211944482009621430304),(1566,9298212977522102575246),(1571,1139516821147566234),(1575,139103993274569),(1576,1058452027854938272),(1577,846779546028187787),(1584,1058452027854921882),(1585,123709823836320),(1586,1135035764461666505),(1593,106115221364881),(1594,1589839395187032124),(1596,139104597278925),(1598,16711999710),(1600,129207784562893),(1603,136903761952921),(1604,102816485367922),(1605,1121502421899804825),(1612,1121523315976634542),(1613,11806479192865622130720),(1614,11806479192865622065184),(1615,932341341542989970),(1616,1139547609687875765),(1618,1040445877024710791),(1620,139102986281117),(1621,1139539913106366621),(1624,129756265054353),(1627,1139539913912099028),(1629,37782510927659966658904096),(1631,932341891634372743),(1636,869297544769167533),(1637,932332544577454225),(1639,8191286701821508403345),(1640,69521536640073127620591777),(1643,1049465171377447046),(1646,129207784546474),(1647,9335169523212271427798),(1650,36574286124867380446691360),(1652,123160135016604),(1655,1135035764528619696),(1656,121510599155912),(1658,1135035764528775371),(1663,139103993274572),(1667,9298276040561604960416),(1668,114362162716832),(1670,129757875806377),(1674,129207784399021),(1675,2332739578539458082275106189066272),(1676,623989790068512244248981635227),(1677,12987052816778589241376),(1679,869291496649851040),(1682,1040449725315375251),(1684,16711925874),(1686,1121523315305160857),(1690,1540294300385599510),(1694,34759864332708323501744142),(1695,4243165515952637394966),(1696,846779546095444138),(1697,1139532766079738057),(1699,1139547609687883957),(1703,127558181658824),(1706,8523391176882903441608),(1709,1540294300318351382),(1710,1049465168827113642),(1716,103916398977117),(1719,1917134),(1720,1687599),(1723,76170886767241738124050478),(1725,1058448728715944075),(1727,869290946961080462),(1731,11806479223652350337056),(1734,129205167022126),(1738,8191196629278802469006),(1739,102816485294234),(1746,102816753819818),(1750,1139547060603052205),(1753,842269349196808334),(1754,138548934877277),(1757,16711925975),(1758,10469777501),(1759,139103993397424),(1760,8486335536606225973407),(1765,16912228445),(1766,8670987641421523443881),(1771,10552375365456609140758),(1774,8670987641421523443850),(1777,1058470170803527855),(1778,8671005641525643567272),(1780,138553297805468),(1781,9298172445125053251740),(1783,102816350888050),(1784,16510623959),(1788,127558450012336),(1792,71334261102031692769755288),(1793,842271545871089778),(1794,96768768532615),(1795,130304208887976),(1797,12081045550),(1798,1139540462124204220),(1799,127007553093801),(1801,129207784300717),(1802,1008923428546789520),(1804,8633913992795529773222),(1809,136905037242544),(1811,1013431976714764500),(1812,139104597401788),(1813,15839396009),(1815,1540340481685913687),(1831,1013431975439237273),(1832,128104850071694),(1834,1135044010999939241),(1842,102265050619931),(1843,869298094323654809),(1844,1121531013027692725),(1851,1058473471284658290),(1852,1008911880251736097),(1854,1008925627905581208),(1855,128658297012282),(1856,106114214731921),(1858,1058444880223993998),(1859,136354878570616),(1860,999905232698990749),(1863,138546586230899),(1864,851279297364951182),(1866,1049437680969285774),(1869,11806564761258609205280),(1872,130305752514731),(1875,510087819961685794521800114310),(1877,12802603403636021887036),(1878,8523418193530180657295),(1879,9335110971466762797228),(1880,113812943659143),(1883,14020088512500852023325),(1886,1035945026109628550),(1888,711654513434615946),(1891,7711671356454748782744),(1896,7600770212331275804806),(1897,8707921672962047344783),(1898,103366643605651),(1901,11806767466672885719072),(1905,136347831410803),(1906,9187586561772730458265),(1907,7490224873471770607772),(1908,136353804386393),(1909,16711950551),(1910,15101321294),(1916,1121523313359052973),(1925,1139513522210095258),(1926,846779546028318867),(1929,15705358383),(1930,1916975),(1931,1917102),(1933,117657944973335),(1934,117658348617751),(1940,5821668117791996939387748397580320),(1941,114910240563337),(1943,15705161775),(1945,136903157735593),(1946,869298093920878737),(1947,96218677239953),(1952,1013416029702013070),(1953,6457081089160232771719),(1955,9298212983018318332079),(1957,71032730677460326759514268),(1963,864776896872423488),(1965,9187586568371209437337),(1969,129206509478058),(1973,1013428677306998937),(1976,32038452901873012317683722),(1983,963885233048445062),(1985,37782510891627869292978198),(1987,1139539913844588713),(1988,139100033491101),(1989,792725903058739334),(1991,57128423450335020332531856),(1992,37781330205429910439452686),(1995,126458871267424),(1996,1121530462130741401),(1999,1121520017173348512),(2002,1139512972722692265),(2007,1860055372090916890),(2008,9187491980683266064544),(2013,139103993200816),(2014,1013431976714698841),(2019,139104060121269),(2021,129757875871889),(2027,76169411027718040785748122),(2029,76170960752404454381551783),(2037,792727003308638254),(2041,1134986277444886544),(2042,1687726),(2043,1134993974026280990),(2044,127556302250144),(2046,11806461178465904492561),(2048,1425511),(2049,1884334),(2051,86742825904327641916506138),(2054,14966972446),(2059,34759864332723166975877142),(2070,7121285480151480795289),(2072,1008893188419747873),(2073,136904701509805),(2076,616564568016516616730908983448),(2081,1121525515335106733),(2082,869290946692645017),(2084,138553901826172),(2091,584378731125893080478945517743),(2092,869298094524981421),(2097,8191196629278802469009),(2104,96218677125259),(2106,74962034928283478948176070),(2107,9335110971466964222126),(2108,309521584070576447957808676896),(2109,126457663143994),(2116,96768432914478),(2118,9335065932723656450247),(2120,7600743172038122463310),(2121,932333094467477639),(2125,1040445325121503367),(2127,9187591041181961060522),(2129,623996740321928744308330168472),(2135,1558296054108479519),(2136,3394570237169742635030),(2140,1139540460647653546),(2147,8191223650876633850006),(2163,106114617417881),(2165,15436726446),(2167,1425515),(2170,1017936124017287282),(2171,1121518916453343385),(2172,1558308698827866138),(2176,11879653422),(2177,1139540462862172328),(2180,121509860958346),(2181,936862535235395729),(2182,103915929821352),(2184,96768433111086),(2187,8486524694388450672815),(2189,9187577554574280925337),(2190,93469629595694),(2194,136352327991353),(2198,1058448727910498350),(2199,8191349778607792300230)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2536394 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15842b38ca11171 0x54412689830f1e 0x3c6c433808b001a 0x166c12340cf80aa) (w 0x91a07dcde308f2 0x260c31584871e66 0x22c00680cf01f6 0x1542cb8f1b10ce)) (q (w 0x6a405e85c9037a 0x340a880bd0b92 0x165c22e8f1b10ce 0x70a05ec1bd00aa) (w 0x276c0b580731e52 0x263c1c083a1149e 0x6f4006827d143e 0x33e12280551e36))) (q (q (w 0x32427f82a7131d 0x9141208361001a 0x3c4c2e48d148263 0xd8406788570262) (w 0x2f4122824110d2 0x184c1db40bd8116 0x4c1de40cf8b1a 0x3a42098c58d0072)) (q (w 0x263c69e80730b36 0x22c0a882890262 0x2f4067805510ce 0x2f605e8467001a) (w 0x280426b90390dd1 0x1cf4562816707aa 0x23f425984f30f26 0x340a8870d09d2)))) (q (q (q (w 0x4c602a8f1b10ce 0x8820b5cef9048d 0x2f40a0808b0262 0x6f402a8597001a) (w 0x135433d83d68263 0x322447e87fb0b8e 0xbb42bf419180aa 0x6440d4c24704fa)) (q (w 0x2f40a0808b035b 0x4c48018131001a 0x6dc05b88fc8263 0x2a0c22d82470ef2) (w 0x239435285f90b56 0x9c2898b87175e 0xe40c681410e1a 0x215c0c881fa816f))) (q (q (w 0xa9405b889b064e 0x2f40a081310b1a 0x35ba045c00d0116 0x210205bc00d0682) (w 0x5ec04580bd805e 0x2dc098c08b201a 0x91c1b0806a816f 0x21042c78141016e)) (q (w 0x1ae098808b001a 0x13a402a8c790495 0xcdc05440b79a8e 0x15438680b71c52) (w 0x243a054c00d09d2 0x1e8c3ba87e70026 0x4124199859d0f5a 0x91c0c8907b0152))))) (q (q (q (q (w 0x215c7cb8141184a 0x226c59083270b1e 0x544386806b1376 0x4034098808b001a) (w 0x2102035c0150116 0xd540ec408b8576 0x2a600680550e1a 0x218205bc03d0019)) (q (w 0x21e2098c01307aa 0x4c400641018202 0x405c5628167048e 0x1cf400680b71182) (w 0x3c740a88d350f26 0x4c602a806b10ce 0x6464258ff70f1d 0x36cc06c8c6101a1))) (q (q (w 0x4c4039810102ce 0x64469e9017158a 0x54469a87930e7a 0x15478e8867001a) (w 0xc205bc06b016e 0x40cc17e846f2086 0x2a4a018c70d0bf2 0x2dc035800d0026)) (q (w 0x6e438a825281a3 0x1dc35184df09c6 0x28ac76382b90bda 0x3fe4332846f08e6) (w 0x17e481980c905fa 0x165c386800d0282 0x262443640c980aa 0x3240068ef921de)))) (q (q (q (w 0x165c03580d1048e 0x3405b814100aa 0x2b341a08612816f 0x3cbc56a88568193) (w 0x3fe42d68937039e 0xf42fc884f05fa 0xbc2ca80550e1a 0xbc0a080c9048e)) (q (w 0x1ac00680b70b2a 0xbf43e4831c816f 0x154386803d2066 0x34608d88ac8193) (w 0x1c344ce833f1781 0x195c42b800d06aa 0x219c0a88f1d01a2 0x5ea06cc0a900aa))) (q (q (w 0x1ac06c81018b2a 0x405c0c840d9816e 0x15fc123827d0216 0x34432b885705ee) (w 0x340a8803d06b6 0x34602a8f1d10ce 0x3792085c2e90451 0xc9c1ad885712fe)) (q (w 0x36406885951136 0x34605b806b001a 0x22b4402816910f5 0x195c1348595109a) (w 0x23f41838857064e 0x92c26b83cd133a 0x2a473e84210a92 0x1545498acd06aa)))))) (q (q (q (q (q (w 0x1992054c00d02a2 0x8a415688b90156 0x2ae17e803d0afe 0x2dc05482472006) (w 0x344006814100d6 0x17e408682e28153 0x2de00680a9019e 0x2dc1aa80c9048d)) (q (w 0x163401c800d1182 0x215a05bc06b0152 0x2dc064c327041e 0x1ac006870d019e) (w 0x40a05bc0a90b1a 0x32444d40cf804e 0x6342c680b7019e 0x34364870d0152))) (q (q (w 0x36409801500d6 0x165a035c05512ed 0x3a12054c055005e 0x2de5a982e30676) (w 0x3260068d2d0541 0x14c02b807713d5 0xa0421640cf8bf2 0x18fc52540d185da)) (q (w 0x345c0a4829081b3 0x21ca081c51f0c1a 0x5242b08d690c3a 0xa24438851f1a2e) (w 0x34005860d10c2 0x2a4433845d0b9a 0x65c135410d80aa 0x1e4c41580730e7a)))) (q (q (q (w 0x12e469a82cf162e 0x2c2a08dc05510ce 0x3c2c0b381831b7a 0x8ec08b41318626) (w 0x41c44c88c531b4a 0x45409880091242 0x1ac017839f0236 0x17145a888610e66)) (q (w 0x34005870d021a 0x2a443384b90026 0x3b8c0f7411780aa 0x21cc08b876a8237) (w 0x219c43684b90236 0x2184399806b00aa 0x34005810d0b8a 0x40c438410d8152))) (q (q (w 0x45e17981cc8207 0x15844398ca9048e 0x2fd468b81491056 0x25dc43881030972) (w 0x1734006800b0c1a 0x43402a886708ba 0x1c3453541318152 0x20ac05c887282a3)) (q (w 0x21b425c8bf50236 0x21ca0b4c05510ce 0xbb408d882b1f12 0x21b412384b917ea) (w 0x5440b4805510ce 0x4c42e2873300d6 0x2a4086800d0016 0x11cc56e410d90d2))))) (q (q (q (q (w 0x2de08b80b700a6 0x14f46438a2b1859 0x51a05bc00d016e 0x2dc086411b9812) (w 0x2de006800b0152 0x11740298471019d 0x43405b85c50026 0x2104054800d0016)) (q (w 0x60c0bb402f805e 0xbe00a802e8153 0xd5c3b38e690dd5 0x1c3487b8c87048e) (w 0xbc0bd40b7801a 0x43628f8148819f 0x34fc56485d11099 0x45443084b9161a))) (q (q (w 0x42471481610d22 0x15846748fc70762 0x29dc2258247084a 0x33fc1f584890e56) (w 0x18e448b842908d6 0xf14640859508ba 0xbc2e480cf1c26 0x2c2a098c00d0016)) (q (w 0x21520a3c1791b96 0x25dc0a388530292 0x154430860d0972 0x33c1e2859508ba) (w 0x33c64080b70262 0x2c01785c91c26 0x1d7a098c869001a 0x2d43a480190212)))) (q (q (q (w 0x369423c820711ea 0x4c41448de301f6 0x2c06785951c26 0x2d601785c9001a) (w 0x21aa067c2f31491 0xbb406d413189ea 0xbc05a813081b7 0x984415402f802a)) (q (w 0x41c01740b5805a 0x1f343cd80b4820f 0x12e443886930cde 0x41c1e2802f0b7e) (w 0x25047558b68816b 0x51e4388e6501a6 0xe405a82b5005a 0x41c1e2802f0b1a))) (q (q (w 0x32205ac65910ae 0x196442b80b50a86 0xbc776802f001a 0x2d6017858d1ade) (w 0x1024064c02d1055 0x1a444a780c8820f 0x97c12383571eb6 0xad483d81071d0e)) (q (w 0x41245908857184a 0x2d42e483271136 0x634006870d0972 0xf14017858d0072) (w 0xbe017858f1082 0x25dc0ae8db51615 0xbc43384b910d2 0x79401cce6500aa))))))) (q (q (q (q (q (q (w 0x439c0eb82f7022e 0x40c205ac02f001a 0x78c822814d03d2 0x5405a40c9801a) (w 0xbdc6848d1e816b 0x341189045031a 0x2d40a6c02f022f 0x12e44bb8b0a816b)) (q (w 0xea40b4c9db10ce 0x1541a98e6705d6 0x348738e6510d2 0x282c0b44177805e) (w 0x39940bb82470062 0xbc00690e710d2 0x6f402a85970e66 0x263a018c0b50b8a))) (q (q (w 0x248c4e08e6704fa 0xbc00687330062 0x1542cb80b50b8a 0x9f45424031837a) (w 0x2d60178cc9072e 0xbc00680850061 0x2a018c02f022e 0xc6006803108ce)) (q (w 0x2dc87382430071 0x1542cb810b1902 0x172401782f7037a 0xe6006800b0062) (w 0xee412383591339 0x320405b81a70072 0x439c01885c90216 0x34005802f05ee)))) (q (q (q (w 0xe60de80550b2e 0xc6c70c811313e1 0x91473383a90ce2 0x3400582f70486) (w 0x274c1ae9058816f 0x19c41238e070552 0x44e006800b05ee 0xe601880390261)) (q (w 0x3a041168a9b0225 0x5a6006800b05ee 0x439c0b490310071 0x2c01881bd005e) (w 0x44343384039801a 0x411417a8f351536 0x3400581e30192 0x147c83c88b882d3))) (q (q (w 0x2674434838110e2 0x90c342835901f6 0x1c3487389db1382 0xbc01085c910ce) (w 0x3400580b500aa 0x6f40b480390b2e 0xe602a802f0062 0x163401890eb029a)) (q (w 0xe642080318072 0x2c01783530f76 0xc405e40b5801a 0x20a40628852817b) (w 0x1e44342884b1086 0x219c38682f70226 0x2c0188055005e 0x439c05e80b5001a))))) (q (q (q (q (w 0x2d6006800b005e 0x2d40068085005d 0x2c10b819e810b 0xe40178085001a) (w 0x55a017c031110e 0x15a459980fd00e6 0x2c4158977070e 0xc67328055001a)) (q (w 0x341ab84e915c9 0xc44344039805e 0xc4009856c8063 0xbc431800d10c2) (w 0x218c0188860810b 0x17e423980768063 0x50405ac2472066 0x3400580850062))) (q (q (w 0x4c205ec02f03fa 0xbb4006800b0452 0x2140188141048e 0xbc006800b017a) (w 0x21617686668063 0x2d440a882330011 0x16b414683831902 0x11fa05ec02f0e1a)) (q (w 0x2d7c2f684291d5a 0x1e9c1f984990bf6 0x133c2d280b90ac2 0x2b0205cc02f0e1a) (w 0x158458440c58712 0x2e601784cf0172 0x1c343d180c510e5 0x2e4062c173005e)))) (q (q (q (w 0x218c006800b00d6 0x218c03580c48173 0x2e605c8868818b 0x1c340c7847b135d) (w 0x3ec0bf824681f7 0x2e4006800b018a 0x7f4018886110d2 0x18e42e340b9805e)) (q (w 0xec42d287a707ce 0x28aa0a6c02f099e 0xbc406789a70c22 0x36b412382f3034e) (w 0x3140a680cf805e 0xc40fe800d0016 0x21a443080b9005e 0x50401c80b48173))) (q (q (w 0x3400580b5805e 0x31601781fd0172 0x199c16d817900b9 0x3d8c31d8a2b04f2) (w 0x321c0a9811b0b8e 0x15b427485450a7a 0x176430802f001a 0x171c04281f1134d)) (q (w 0xbb433882291c0e 0x91c017800d0016 0x2e40a080c500ba 0x5401781fd0062) (w 0xea47ed40319082 0x399c05e8e1921ea 0x914017800d05ee 0xbc0fe800d0016)))))) (q (q (q (q (q (w 0x185c415405d8062 0x1e8c39289450fce 0x1ac02187ad0f42 0x2184434886d10e6) (w 0x3ec123805f01a2 0x7f4006800b21ce 0x17602e8031005e 0x411417a811902a9)) (q (w 0x2c02a81e30192 0x188487a405f801a 0x399c05b867113a6 0x34005802f05ee) (w 0xc402f805d0486 0x33c1ac8a2880d7 0x3400590e70226 0x17c02e802f03fa))) (q (q (w 0x7f202ec06b0062 0x2c02e802f016a 0x2594006406b801a 0x2ac1178860810b) (w 0xbc0a0806b05ee 0xc402f800d0016 0xc6420805500ba 0x16546b7802f06e1)) (q (w 0xa0c366405d8062 0xf8c73b85f1062e 0x192c25981b309e2 0x251446f85ad051a) (w 0x1e843d28d6f0f16 0x165402e89db0b3a 0x154433870d005e 0xc4006800b0126)))) (q (q (q (w 0x7e202ec01510d2 0x1746b7805f80aa 0x3400580310b2a 0xc14061813e80bb) (w 0x3402a801b0c96 0x16546b7802f0b2a 0x34018805d0016 0x16943d387068037)) (q (w 0x40202ec02f21ea 0xc4200dc0310036 0x1d2c4ab809504aa 0x90c006800b03c6) (w 0xec4714406b8062 0xd4c3dd40ab8b4a 0x34005801b0062 0x175c68387f2816b))) (q (q (w 0x1c346848ff91c2a 0xb444b9802f00aa 0x2c17483d10552 0x165405a8247001a) (w 0x85c00590450342 0x2de00680310036 0x411405b80b50225 0x34005801b042e)) (q (w 0x2d601c801b8062 0x34c0e28c3b08e9 0x26c348874b13b6 0x191c6438e1516a6) (w 0x3cac2d381cf012a 0x1dc33280930012 0x2a540d7903305da 0x3400585f900be))))) (q (q (q (q (w 0xc405a82470b2a 0x17e017801b0282 0x1ac16d89951641 0x3641c085610e26) (w 0x321c2e3811b180e 0x17404985450a7a 0xc42ca800d0ada 0xbc00d85db00be)) (q (w 0x9d41768dc080bb 0x176c02e82471222 0xc402a800d0016 0x17c017801b0282) (w 0x1be412d829e80bb 0x26543ba87e70782 0x2c8482487ad0f46 0x276c069806b0b3a))) (q (q (w 0x24c190805d0b2a 0x1834643843f0062 0x15b427481530b8e 0x17c017801b001a) (w 0x115c4ff836c80d7 0x19c433387d304f2 0x26543d682db0e4a 0x412419983890b3a)) (q (w 0x424590907b002a 0x171c31d806b041a 0x13a40498c8702a6 0xc42ca800d0ada) (w 0x17c017801b0282 0xac4005405d80ba 0x91c02f8595001a 0x6c0a0803100ba)))) (q (q (q (w 0x285202ec869005e 0x15b43a9833d07b2 0x255c1e782e9048e 0x6841ae80851916) (w 0x6c0a0805d042e 0x34005802f0062 0x16b456786008037 0x1540a1839f0b4a)) (q (w 0x236416a4031805e 0x91c13e82ed0746 0x21ca02ec0fb0062 0x1d4c42084b3026e) (w 0x31c01b405f805e 0x151c0af81610476 0x203c2978a2b18ca 0x298403f88b701d6))) (q (q (w 0x322412280fb00aa 0x6c02e80bd1646 0x34005802f03fa 0x16743d0894500be) (w 0x276c3bf805512ee 0x6c01781fd00ba 0x199a01bc00d0016 0x1b6456a82b708e6)) (q (w 0xdc123827d05da 0x6c006800b01f6 0x167201bc02f03fa 0x21ca02ec977128e) (w 0x147c36687d51f5e 0x14d4348805d0082 0x11fc214843d0346 0xbe433085f111fe)))))))) (q (q (q (q (q (q (q (w 0x29435b82510bda 0x314c52a816707fa 0xc41ce85ad0066 0x1c340a18c890152) (w 0xdc02a801b10ce 0x2c01781fd01f6 0xe8436c4031801a 0x7f407d8031048e)) (q (w 0x34005801b005e 0x16b46b74031806e 0x165400d802f0286 0x2440ad40338062) (w 0x3e2c0e781d502c6 0x9f41768f3715aa 0x1541b18247035e 0xde006800b0036))) (q (q (w 0x26bc70780a11efd 0xcc01b818f05e6 0x3400580550e1a 0x5aa018c0310b2a) (w 0xc401781410072 0xc6006801b0016 0x65407b887f0315 0x32242e3878709aa)) (q (w 0xce017870d0286 0xe441578f0d0315 0x91c13e887f0afe 0x1bf40ca40378066) (w 0x380c4cc83bb01ee 0x11e446c80090d5e 0x171c144859b014a 0x904019802f0e1a)))) (q (q (q (w 0x1ae201cc03710fe 0x16a45158e2b0dfa 0x246f784470d4e 0x21fc38682f3197e) (w 0x21fc01c8061005e 0x1c340fe8033006e 0x6c006800b005e 0x52c3cb40398062)) (q (w 0x6540048f8f067a 0x7440e482d906f2 0xa243c3818703a6 0x32242e38d7b09aa) (w 0x3402a870d0286 0x64509405d805e 0x7440e4875105b2 0x15fc1c8818703a6))) (q (q (w 0x34123827d06c6 0x95c2cd405f80ba 0x2ba030c02f0b8e 0xbc192806102ca) (w 0x15402f82410b2a 0x6c018803900ba 0x7f201cc00d0016 0x34005802f006e)) (q (w 0x5040d640378036 0x34005802f0072 0x445a01cc0310036 0xbc0a18c89073a) (w 0xc401c81a900bb 0x17e006800b0036 0x166c05289430d5d 0xbcc65f406b8b8e))))) (q (q (q (q (w 0x7f402f887f0012 0x2c017801b0062 0x28cc35c4077801a 0x1dc002807f9bde) (w 0x17c0a0887f00d6 0x174017870d03fa 0x2c00d80310072 0xa4123405f801a)) (q (w 0x3d0c0064029805e 0x1ac03f800880d7 0xc94014814100c2 0x17402f820d0302) (w 0xbc38680310072 0x21a400d800d0016 0x2c1ca8e668053 0xc6014801b001a))) (q (q (w 0x2e8c01880fb048d 0xbc0fe800d0016 0x212018c01b0052 0x58201cc00d15c6) (w 0x3ac1338195157e 0x13544cb8ec101ee 0x2470186b90b8e 0x5041ac82ef197e)) (q (w 0xc443f80370066 0x84017870d03fa 0x6c014803900aa 0x40b2018c00d0016) (w 0x2e8c0188217208a 0x34005801b0052 0x3663a8a2c8017 0x215c7978027064d)))) (q (q (q (w 0x2c2c6802f022e 0x2e017800b03e6 0x302c40382430611 0x18e444a824f1c52) (w 0xa665491028037 0xc67c3802f8c72 0x20aa019c00b136d 0x118c2b085690052)) (q (w 0x215c0da88690c72 0x11746b781790cb2 0x372c231402990c2 0xa44348179006f) (w 0xe600a802990c2 0x10ec02d85d705a5 0x29f415489dd1b7e 0x2aac5f88709048e))) (q (q (w 0x29a467f82cb005a 0x35bc31c8277036a 0x15632c885708ba 0x12f43f7873d0101) (w 0x20ac0a381071d6e 0x16e1a7802d10e6 0x21cc41580491f21 0xb40bc80d30782)) (q (w 0x218c438865100b6 0x12601c886100aa 0xce425782f90d15 0x6f401c804903c6) (w 0xe6005865910ae 0x35ba01bc03710d1 0x11740148049804e 0x3552014c0150072)))))) (q (q (q (q (q (w 0xe600b81e7189e 0x401a02ac013002d 0x5e447d8331155e 0x139446b858280b7) (w 0x6c71487090fea 0x1e44898381070e 0x16c03982c10586 0x2c0bc88570c72)) (q (w 0x25a4717847c80b7 0x2bdc39c8429090e 0x12e40bc88fb1586 0xa4432405d8016) (w 0x1584655882a80bf 0x40c68b8bf5048e 0x17340da886912ee 0x218a030c4b90c1a))) (q (q (w 0x12e401c806100b6 0x33fc4ad8a6680b7 0x16c24e8a6914ba 0x18e401c886710c2) (w 0x120a02dc05f0052 0x8fa030c00b0e6a 0x1c6c0748ffd070a 0x1eb403a87750e22)) (q (w 0x121c2508d1b0ff2 0x47c02e807300c2 0x25dc80b8869023a 0x218c035c4b902f2) (w 0x4c0ff407790e2 0x1544338077093a 0x16e02f805b10c2 0x12e4035810710e5)))) (q (q (q (w 0x21c402a886710c6 0xa402d886510c2 0x2c8978b368053 0x2c01489b680b7) (w 0x327447086cc8053 0x199c33182db0be2 0x2bac366405f8d26 0x1fac3ba88df193a)) (q (w 0x17c31986f50fde 0xa202fc6930712 0x1cc57b4029802a 0x1e600b886680ef) (w 0x124203fc5190a3e 0x206005801707f2 0x226a042c00b1335 0x24601485c904ee))) (q (q (w 0x24e2b483871291 0xbcc34a8e951b7d 0x2fc41ee824714ee 0x245c709863902fa) (w 0x18d460440958b92 0x2c2e48a35012a 0x2540358866812b 0x21a443880931056)) (q (w 0x10a451a82791446 0xa443085c9122e 0xa4098406b8122 0xc3c03d406b80d6) (w 0x1dbc3b089450fce 0x21ca03dc3890eda 0xd343a7406b80d6 0x27e402382971b0e))))) (q (q (q (q (w 0x2834391867700f6 0xe2434981790ace 0x21c4306806b16f2 0xa4098886910c2) (w 0x16d453386d480d7 0x18e45348cff017e 0x2c03580290b92 0x11e0238f708123)) (q (w 0x2b12048c09110e5 0x146424e8be102f2 0x202405f889b14ce 0x27bc2938ae710ce) (w 0x39fc05f849d14ce 0x21c403580291136 0xa404888b90122 0x24e06a83c08123))) (q (q (w 0x5e415140958c66 0x237c367841117aa 0x1dc426984490ec2 0x326c4fc80930eda) (w 0x1a4c30691250402 0x3ef402f409b8712 0x7ac1c540a18016 0x11242b080a1093a)) (q (w 0x1dbc3f386f50dee 0xd241c48693193a 0x11c1b640b5869a 0x6f419383730382) (w 0x139c0cc860a808f 0x375c2c48de9022a 0x18ec37a87ef0e7a 0x28433485190c66)))) (q (q (q (w 0x1a4c378805f0cce 0x17e16d83450712 0x11e39e8725008d 0x1fbc37a829d0ded) (w 0x2d402f849d008e 0xe24349860d037a 0x1ac04888610136 0x21c41a683490052)) (q (w 0x17e005812a808f 0xa8c18685f30405 0xdcc1b586cf095e 0x232c3b088df0142) (w 0x1dc42b0844914ce 0x24c28c84d30eda 0x11c1008c9b13f2 0x21841c4809b00be))) (q (q (w 0xa40de88710d26 0xa4098809100d6 0x9e433b404790c6 0x24620b8a7680d7) (w 0x1caa049c00b0e1d 0x215a048c6390122 0x1ebc0cd409b868e 0x2c24e8c3d0016)) (q (w 0x156c5f680428143 0x1cdc46589a50f42 0x28fa05ac00b0ace 0x30ac5158c090c22) (w 0x2ac12382f30912 0x2fc34f8e268157 0x2c42cf40b78016 0x1dbc3d189c51732))))))) (q (q (q (q (q (q (w 0xe1c2b4804501fa 0x32c2022c7f91056 0x2ac02240b985f2 0x183415e845d10d2) (w 0x5ec1b486390172 0xa46d6804710c2 0xa480180290262 0x32dc2108742808b)) (q (w 0x18e434f80b71542 0x2d0c21e8cd08157 0x350c4f785b90a4e 0x2ac44d849d14ce) (w 0x11c0148045017e 0x5ea022c8730016 0x195c42440ab8052 0x19dc14b82e6816f))) (q (q (w 0x10c2cf86cb0162 0x2b043b787a3193a 0xd241b485670e3a 0x1dba058c389069a) (w 0x2dc0588c9b1582 0x21a450c8389037a 0xa4430804510e2 0x110c14f40b1808e)) (q (w 0x159c65d800d03ee 0x147c1c4834d0692 0x21c4434851f02ea 0x219c43080450c1a) (w 0x3601481310162 0x20ac6f48b55144d 0x4494009805f14ce 0x2c6005849d0de2)))) (q (q (q (w 0x2b6c41581bb0ff1 0x1d844a287e700be 0x20bc3b6876f1e3a 0x6f405b80b11936) (w 0x11402388ef08ba 0x2ac006802910c2 0xa603981c0801b 0x2b22006c00d10c5)) (q (w 0x2c2b38f831842 0x3600a800c808b 0x11e7998299048d 0x28d475782a7049d) (w 0x14cc2af40aba0ee 0x1a4404a8e228163 0x2d4c0298389068a 0x14e009887305c6))) (q (q (w 0x31f204ac00b1b75 0x1b1404940b78016 0x2f6848889e8173 0x30e18a822b18c5) (w 0x12844d983af0555 0x21cc1118a2b0926 0x15842b3882b00c2 0x3c745858bf500e6)) (q (w 0xda404584b900ba 0x16640de886112ee 0x2c4db805510ce 0x20aa02ecff500ab) (w 0xdc2b085690062 0x21941b4846305ee 0x15402e85991ade 0x21a4013886c8063))))) (q (q (q (q (w 0x10244ac8872804f 0x33441584b91026 0x21a400b808d10ce 0xc4009886110e2) (w 0xde00589b7037a 0xb2a02ac03110d1 0x102440988730462 0x32c41584b9010e)) (q (w 0x174493886680bb 0x154009887106d2 0x21a202ac8610016 0xc401b80550092) (w 0x21ca018c00b18fa 0xc201bc8690472 0x1d643a84031802a 0x4c2024c00b090a))) (q (q (w 0x2644b540558062 0x357202ec00b0942 0x199c334835f1d42 0x21e018817a80c3) (w 0x14444ce84db1001 0xf45018bbd0dd6 0x22e00584ed0026 0x1d407085250241)) (q (w 0x70414d8b0b001e 0x13b428880b50966 0x3e0058567022a 0x23683c8b3b19c9) (w 0x28a41c6806b0afd 0x204c873895f1056 0x3b8c007808d0fba 0xc417b88730ace)))) (q (q (q (w 0x45404588710026 0x36fc7698e50801f 0x23617b863902ba 0x134222866d06dd) (w 0x12dc3a087630fce 0x2b24247848d0e6e 0x159c7c181bf2162 0x1fe40468873001e)) (q (w 0x1834043845d00ba 0xda402a810b05ee 0xb7a007c0310b92 0x5844328f8b0032) (w 0xee42b8833d1262 0x20ac17b88731452 0x31cc3fc899d21ce 0xf40d5401992be))) (q (q (w 0x6478e404d8016 0xdc00cc1bd022a 0x4c0078867009a 0xda401880550216) (w 0x660098018801f 0xea424380771d29 0x267400c8dbf1f76 0xbdc0de8f1d12be)) (q (w 0x219200cc0310216 0x19541f1848700c2 0x25dc00c896d15ea 0x1c3c6948a191436) (w 0xbdc4358369001e 0x400c00580550062 0x218400a88690062 0x3c16b8e64801f)))))) (q (q (q (q (q (w 0x3b8c0358d5c8033 0x42c045838d1bf2 0x2fc42b887305ee 0x21ac41585610cae) (w 0x3c7400c806d0b82 0x218401881bd022a 0x2c007849d13c2 0x1364ce88568033)) (q (w 0x2fc41587c310e5 0x186005806d0b82 0x219c533856116d1 0x26943f380610026) (w 0x640df87370ec6 0x21841b48031001e 0x6601885c91902 0x2947508cd71531))) (q (q (w 0x37e44b58e011aba 0xc40de82f701be 0x186005800f093a 0x400200cc01911dd) (w 0x21ac016801900c2 0xc424e828f13c2 0x54043800b001e 0x6617b90a2801f)) (q (w 0x333a007c00f00a9 0x1f8400440318016 0x3e9412340559256 0x288c17b83d31536) (w 0x126442e4061807a 0x174c079872b0752 0x18631c80610b92 0x15417b8e0503bd)))) (q (q (q (w 0x347a02ac00b014e 0x29c17b8d7f031e 0x210402a900080d7 0x156098886b001e) (w 0x2c4d980610e1d 0x109c772881280c3 0x1f044bb85210bf2 0x18443985671a2e)) (q (w 0x1734434845d0c1a 0x154009801710ce 0x1540358f170016 0x1544db800f1082) (w 0x91452240558016 0x1e52030c00b0566 0x2c694406d85ee 0xae005802a80ef))) (q (q (w 0x2104432865900d1 0x15602a800b001e 0x1a628c8017119d 0x16d2043c00b0b75) (w 0x2c241408b8016 0x2660058484811b 0x782052c00b0901 0x2c0ed40a78016)) (q (w 0x31600581dc817f 0x14aa063c00b130d 0x2c55340c98016 0x3360058b048197) (w 0x2d1a067c00b1679 0x2c59b40d38016 0x3660058a5681ab 0x277a06fc00b1a31))))) (q (q (q (q (w 0x2c34d40e18016 0x3ce0058dea81d3 0x393a07dc00b1b29 0x2c5bb40fd8016) (w 0x40e005854c8203 0x41d2083c00b20ad 0x2c5b741098016 0x44e00590628217)) (q (w 0x431a08bc00b1d11 0x2c52c41198016 0x48600584268237 0x20ea095c00b1f3d) (w 0x2c0e341378016 0x50600587da827f 0x3ec20a1c00b0d15 0x2c0a741478016))) (q (q (w 0x53e0058514829b 0x3920a8c00b0395 0x1a440d400b8016 0x1274090814680d3) (w 0x51e15e825281cb 0x215a0a9c28b10ad 0x94442b41558502 0x2b615e80ac82af)) (q (w 0xc220adc2bd0525 0xa1c42b415d857a 0x58e166885682bf 0x215a04fc09f10ad) (w 0xaf44fb41658592 0x5ae528885682d3 0x215a0b9c2bd1931 0x18c42b40ff81fe)))) (q (q (q (w 0x5d63ff885680c7 0x215a0bbc2bd1805 0x377442b41799a82 0x5fe407885682fb) (w 0x215a0c6cf0d10ad 0xaf40554107820e 0x63e15e8a088157 0x215a0c8c7bf10ad)) (q (w 0x3d2c42b41959aba 0x6667338856832f 0x215a0cdcc5110ad 0x1e0c42b419f9d4e) (w 0x68e2bf88568343 0x215a0d3cf4710ad 0xcb442b41a996ea 0x6b684d88568357))) (q (q (w 0x215a0d7c94b10ad 0x327c42b41b39b9a 0x6de3c38856836b 0x215a0dcc73310ad) (w 0xaf433e40d181a2 0x6f643f88568377 0x215a0e2c69710ad 0x19cc42b41c7940e)) (q (w 0x1f615e807c8393 0x215a0e5ca3310ad 0x248442b41cd8606 0x7465998856839f) (w 0x215a057c0af10ad 0x36c42b41d396a2 0xd601a885681b7 0x215a094c12910ad))))))))) (q (q (q (q (q (q (q (q (w 0x6442b41d58452 0xae01588568033 0x182035c06b10ad 0x17442b4061857a) (w 0x6e15e801a80bb 0x215a024c04910ad 0x1b442b405380a6 0x11e023885680db)) (q (w 0xcc05c8b6910cd 0x1e8432b894510d6 0x5c401580930696 0x1fe410b88130ad2) (w 0x20ac43088690436 0x210400a80550422 0x195c0154055801e 0x1e20ebc86b02e3))) (q (q (w 0x444203cc5190a42 0x18ec1d541d98eae 0x2b9c6a78cf1136a 0x404044892501fa) (w 0xfcc08840fd893a 0x40c2fd808514ba 0x10bc030814701fa 0x20424e806b194a)) (q (w 0x2722030c055043e 0x7340aa806b8c7a 0xf441e9805f13f6 0x3f602a821f0eae) (w 0xd940618403035d 0x50c25480fd0032 0x1d5c03683d31536 0x660308055043e)))) (q (q (q (w 0x21ac00781711081 0x219432c801880db 0xcc00980610596 0x1540078841043e) (w 0x24946b7401980da 0x210400c821f0026 0x1b405b8055001e 0x25c048808c801f)) (q (w 0x26a42c440198942 0x15624e80890202 0x10dc04f81530091 0x10d4083866680c3) (w 0x262036c63b0926 0x156403983e30852 0x1e2c4a281c309ee 0x2463d687a10e7a))) (q (q (w 0x32400481250135 0x10a43198726812f 0x75204fc6310c52 0xecc02e40c3878e) (w 0x326250910a80bb 0x12744aa821d0375 0x4064ad808a81fb 0x321c1718d2d1695)) (q (w 0xf6c6a78c78820f 0x12bc1d981428223 0x17e02f8a70824b 0x50e007800d1081) (w 0x326a0a3c02b1081 0x1ec0e888130276 0xf840228567012e 0xe2435f80b106d2))))) (q (q (q (q (w 0x3422e83eb10e6 0x3c43188611082 0x1f9438b404590d2 0x42bc03d8711128a) (w 0x159c08e811f00ea 0x219c01b8a0d0972 0xe2402e87f9008a 0x117403683eb10e6)) (q (w 0x218c4308841001a 0xde0308869001e 0xe2401b80731419 0x117403683eb10e6) (w 0x218c4308841001a 0x3403b8869001e 0x33a01bc00f1082 0x1ab4513873b0852))) (q (q (w 0x91c6f4858906ae 0x21cc43088630186 0x22c363845d07d6 0x127404382351056) (w 0x3402e806d1506 0xdc016800f1082 0xfac02940378056 0x218c22e81350242)) (q (w 0xde01b8861001e 0xdc006c00d028d 0x14a01bc131001e 0x1174006801300ae) (w 0xdc430800f10c6 0xde0828160801b 0x3d4006c0150019 0x19bc3f88e9a808b)))) (q (q (q (w 0x16fc34884050702 0x2ac51f802f0036 0x15a443985611056 0x219c0a48d170972) (w 0x3422e8013002e 0x3c431860d0b9a 0xbe438804500fe 0xb7415f80e30f59)) (q (w 0x21cc1c48cbb0086 0x3401785ad0156 0x1fc430800f10c6 0xbe4348871008a) (w 0xbc43686530019 0x21cc7748200805f 0x249407e8f6b16c2 0x218c0a1800d0026))) (q (q (w 0xbc0408861001e 0x1143068027008a 0x3478a802f0b32 0x3d2007c01510e2) (w 0x36007800d016e 0x3e22e812107d5 0x27b2013ccf50149 0x5ea017c773090e)) (q (w 0x2dc0a14045801a 0x346b8802b008a 0x32022c367001b 0xc4c006405384e6) (w 0x186644800c80af 0x32036c3950019 0xe740064075873e 0x1fe142800c80f7)))))) (q (q (q (q (q (w 0x32043cd8d0019 0xddc00640978312 0x2ae0c2800c814b 0x32058c1810019) (w 0x60c00640c3830e 0x38e1bc800c819f 0x3207ec37d0019 0xe94006410586f6)) (q (w 0x4ee1bf800c826b 0x320a1c3c90019 0xe6c006414782be 0x54e1d1800c8293) (w 0x320aac3750019 0x264c00640c7818e 0x586500800c82bf 0x320b8cab70019))) (q (q (w 0x2f9c006418195e6 0x616630800c8307 0x320c3cca10019 0x268c00641899ad2) (w 0x746494800c835f 0x320edc9230019 0x311c006417582ea 0x3a6074800c83bb)) (q (w 0x320bcc1790019 0x3ec00641df9aee 0x5f60be800c81f7 0x320f0c80b0019) (w 0x44b4006417f82fe 0x79e24a800c83cb 0x320f4cb9d0019 0x3b5400641eb9b4a)))) (q (q (q (w 0x7c6773800c83df 0x320f9cf0b0019 0x250c006418d831a 0x44e089800c83ef) (w 0x320fccfd70019 0x63c0064117822e 0x7ee4c7800c831f 0x320cbc1970019)) (q (w 0x42e400641fd8bd2 0x66e0cd800c83ff 0x320cfc19f0019 0x14400641a18342) (w 0x69e0d3800c80a3 0x320d4c1a90019 0x427c006420185ca 0x46e08d800c8407))) (q (q (w 0x32103ca8b0019 0x6cc0064209943e 0x83e46c800c8367 0x32108cbcb0019) (w 0x6f400641b7836e 0x60228000837b 0x32022c1c50019 0x8400641c594be)) (q (w 0x7260e4800c8043 0x32110cd970019 0x73c00641cb8396 0x36e06d800c839f) (w 0x32094c1290019 0x2a4006415182a2 0x82e105800c8153 0x32011c0230019))))) (q (q (q (q (w 0xb1c006422384fe 0x5ae0b58246801b 0x10a402441e783ce 0x21cc113882a8093) (w 0x1d4123422790e2 0x2435481e68453 0x5f20d7c1af0442 0x5d40be41e7945e)) (q (w 0x1cc011417583ce 0x5f60df81c302ce 0x91c0b586950911 0x21c31c81a903fe) (w 0x11434a866882d7 0x11dc01141bf8eae 0x15742598167077e 0x5f408a84290ab2))) (q (q (w 0x1f94433873d128a 0x1bcc28c851f0fde 0x21cc349856704ca 0x172431486310c66) (w 0x21c43880db02d6 0x2d4014820a8047 0x71400440298136 0x59c50c802901de)) (q (w 0xa604381bd035e 0x70458180730091 0x1eb43d0873d128a 0x159c0148867145a) (w 0x8c0d7816710e6 0x21c406d816b037a 0x446a011c841010e 0x14841018813036e)))) (q (q (q (w 0x159c04f870b0702 0x1dc00988730972 0x18c421486bf10ce 0x283c0e38087148e) (w 0x5ac04380230126 0x23fa011c86901b6 0x8c0f1819b066a 0x2bf40fe4023810e)) (q (w 0x6a42e485cb07ca 0x21c0498a350c72 0x1262e481748053 0x3042e5819f03f9) (w 0x68c334801f0366 0x764022819b032a 0x12404387570126 0x4c4011817a803f))) (q (q (w 0x1aa406c840c8047 0x11609a81cb0afa 0x26e06d819513d5 0x39545de81db0099) (w 0x186433a404d8eae 0xcac21885590002 0x1f1c3f3811d023e 0x1e8c0488775128a)) (q (w 0x625c87ad0f42 0x24612381530319 0x37e2011c02b0045 0x884705809f832a) (w 0x3060438049016b 0x29a42e0908d01a9 0x268450880d5893a 0x3be01180c101b3))))))) (q (q (q (q (q (q (w 0x47601180c11135 0x47e1df8ebd1441 0x34a077c0ef0239 0x335c3268df116d6) (w 0x58c0b281df0cce 0x127405081090d52 0x3bc0a180230182 0x34e01180c11136)) (q (w 0x26a077c221048d 0x47a08ec1dd0eae 0x3c40488e0b01aa 0x284453d800501f2) (w 0x29a410382210276 0x24601180c10126 0x127409f8ad70175 0x26c880889b0177))) (q (q (w 0x8c06080d30122 0x30603081f28123 0x226c6fc86070a09 0x304123910101a7) (w 0x24c50c8143010e 0x27c2060c0910046 0x226a069c02301a6 0x30406981650142)) (q (w 0x21c0a180931432 0x6ba060c0910046 0x6cc057411f837a 0x382c0d18a190b96) (w 0x4ec08f80db0126 0x24604880c10442 0x2be35483fb0119 0x299c0b287d30f61)))) (q (q (q (w 0x4245b580a107e2 0x24c24e8a1101aa 0x21c44d80870046 0x11dc76083be8183) (w 0x27440c984cb033a 0x28445ac80af009e 0x684049849d038e 0x1724011863119ba)) (q (w 0x364011404f837a 0x26c88080ba815f 0x244011804f015e 0x12444d404f8182) (w 0xfa027c04f0093 0x2b9c0328a671bd2 0x4f402a8ec1046a 0x7ac071807b067a))) (q (q (w 0x1d5c705910100c2 0x5ac7b1805d013e 0x244011808701b6 0x30a201fc1bd009e) (w 0x2b9c203817f040a 0x27bc11a813d0316 0x12740298955008a 0x34a022c02311de)) (q (w 0x42402280a102ca 0x55402e849d11de 0x13c04880230286 0x299a022c03f037a) (w 0x14d434680f70296 0x23bc70580610302 0xfc2e38045013e 0xfe02780910046))))) (q (q (q (q (w 0x68c06782430775 0x21c0ea80511fd6 0x4f4768820a808b 0xecc880824700f6) (w 0x7c2e5804501c6 0x36c04981e70052 0xfc0278091010e 0x7c01f889a803f)) (q (w 0x49402f81ec803f 0x71c0df402983c6 0x172404386310342 0xf601e804c807f) (w 0x47400f80458286 0xfe00f8077007e 0x11600f80870089 0x27a01ec0db0079))) (q (q (w 0xf401181e70eae 0xfc00f85c9008a 0xf403b801e807b 0x1b6c36b8110807b) (w 0x3e6411a403f9506 0x22c1088247095e 0x446c11a4045830e 0x16c401a8603008e)) (q (w 0x1142bd895b0ae6 0x24c01f82cb1826 0x36c01e8023003e 0x7c7758022806b) (w 0xfe04380b4807b 0x1165e2841d15ad 0x299c66886db19e9 0x268424e80450256)))) (q (q (q (w 0xf4011801f006a 0x1bbc5f481f0807b 0x71c533857509ca 0x24c17d803f01be) (w 0x21c3188cdd0342 0x7c24e86c7007a 0xd406d85c90046 0xac00f80770092)) (q (w 0x7ac6f48bdc803f 0x62c123808b01d6 0x2c5738adb1d82 0x1784049400b893a) (w 0x3ba01ad1110047 0x18c046403d8412 0xff435481d30bd6 0x89c434403f82ae))) (q (q (w 0x21a42b89078808b 0x21c4439882b12ee 0x6e412380a9008f 0x2e0c0b181408093) (w 0x122026c08707f2 0x171402683810286 0x11444f44049810e 0x12746fc86670bb2)) (q (w 0x5042ec8026809f 0x12744d0804f02ca 0xfc0e781050092 0x7c0dc824703e6) (w 0x15c0a180870b8a 0x6e4123803f039e 0x21c2e28143003e 0x1261c08046804f)))))) (q (q (q (q (q (w 0x5404380271add 0x382c03581cc804f 0x7c0d58221048e 0x3fc677404f804e) (w 0x3f41108e0b0126 0x201ec1ab007a 0x25dc43480430ace 0xf400f400190ce)) (q (w 0x7c019804f004e 0xf64d280dc804f 0x1f0443484b90f01 0x1912021c8671056) (w 0x127421e825d010a 0x59c049804314d2 0x6e41238155028e 0x73c067804d0286))) (q (q (w 0x7c04385c5007e 0x17642854043804e 0x3b1c0d38667046e 0x4a43ab80930332) (w 0x4431404f803e 0x2b5a000c86d10e6 0xd0a028c05b0bb2 0x224358823502b2)) (q (w 0x1274049805114ce 0x14c000884080a7 0x33c0758043009e 0xfc0268247039e) (w 0x50c00f805d0372 0x171401380a502aa 0x60438d6f010e 0x73a01fc0b9003d)))) (q (q (q (w 0x23fc06783b30322 0x78c09480291cf2 0x21c013801f0002 0x262000c01f0066) (w 0x83c0f881b501ce 0x792014c19703a2 0x6b400440238046 0x5aa021c0cf0156)) (q (w 0x10c00f404d8412 0x8d407981028087 0x127406880cd0016 0xfc7b183350356) (w 0x9c000801f035a 0xa41c081db008e 0x9c026803f0086 0x2e00f80010356))) (q (q (w 0x4005803503cd 0x2da2014c01f004e 0x3b44011403593b6 0x2c0f380290766) (w 0x2102011c01f004e 0x5bc3e7873d074e 0x219c03d80e30616 0x44740e681a5048e)) (q (w 0x8c0e48157027a 0x59c00581e70b7e 0x7c00081ab004e 0x8e11481788017) (w 0x74432f80cd0011 0x8c705807503fe 0x7c0d681ab0412 0x21cc01e882a8047))))) (q (q (q (q (w 0x210443381c10e6e 0x3fac0fb80731a4a 0x7c0d681672112 0xa601380010046) (w 0x268402880130115 0xf61c08047093a 0x447404c85e50125 0x7dc01e820f03e2)) (q (w 0x6b4011802905fe 0x171400f8001004e 0x2c6b740018016 0x7c01980150002) (w 0x6015801f016e 0x5841e6400b81ea 0x4dc0a2401f80da 0x2844614814f03de))) (q (q (w 0xfac67f83e11456 0x24c227910909ca 0x245c0aa87090e0a 0x451a86390446) (w 0x3c5400040238b92 0x3eec114827a804f 0x15040dd40299f0e 0x205c444802b893a)) (q (w 0x224400085230a3e 0xfe05b800a807b 0xc8a021cd710001 0xe044bb8e29093a) (w 0x5444318919162e 0x1c22023c01710ce 0x25dc68b85610312 0xac026c86710d2)))) (q (q (q (w 0x12e416d80470166 0x431c81e10052 0x9c0a8860d0b9a 0x219c22e803f1082) (w 0x4c0058043002e 0x3f2c080804c8057 0xac55d86390942 0xfc021845d002e)) (q (w 0x9c30680131082 0xae00585cd0002 0x11e444810d1121 0x1fc58684290c59) (w 0x204c08385bf0d22 0x1e4090817316a6 0x43425c8d1710e2 0x173400088690ace))) (q (q (w 0x5c433845d10e6 0x2aea026c60d0026 0x12e4409833115b6 0x20ac2b08bbb02da) (w 0xec0168a6710e2 0x219c4398001009a 0x10c78a8013002e 0x4005802b1082)) (q (w 0x5e02388928027 0x6a009c0150025 0x1b41e7401b826a 0x2fc00e80ac8057) (w 0xffc197403b818a 0xc7c122815a808f 0x27f2026c18f040e 0x4c1008001015a)))))))) (q (q (q (q (q (q (w 0x261008008809f 0x1c08980ad01f5 0x14605b817a800f 0x6ea004c0090025) (w 0x64053891708da 0x24c01c812d1596 0xe6078818e8033 0x4bc06186c5008d)) (q (w 0x38342508eda808f 0x4011863901c2 0x4c0518eb108ba 0x124c21e80988047) (w 0x4ea029c0e107fa 0x130407c810b0c4a 0x40bb83f91602 0x4c004812d10d6))) (q (q (w 0x15602180010cae 0x1542e281771e25 0x345a02ac0430002 0x195c4448f57007a) (w 0x10c00086590ca6 0x9b401b8a2a807b 0xa40dd815d02d2 0x1a409180c7042a)) (q (w 0x78402180010cae 0x3a6a014c013016e 0xe042028489005e 0x18e45f88709048e) (w 0x3a6c2028246805f 0x38a43ba838100ea 0x160c2ce84e50f5a 0x784014802f0ac2)))) (q (q (q (w 0xf402180931316 0x21a405b80010036 0x6e05b886719be 0xa62ac804b0b3d) (w 0x1dcc4a287a9006a 0x12e41c98e9b0eda 0x6c40638215107a 0x1474034851f0a36)) (q (w 0x345c6da8867002e 0x31a017c8671b6a 0x3a3c3ec4037841a 0x1060208ff305c2) (w 0x1eb43ba89e30ff1 0x206c89280410b3a 0x195c0178ccb006e 0x219c3298659002e))) (q (q (w 0x4c05b801b10d2 0x284200bc0430002 0x2da200dc093001e 0x1dcc4a287a90052) (w 0x204417083c30eda 0x24540898037100a 0x159c68b851d0a36 0x12e4456801b117a)) (q (w 0x4c00480171116 0x432c86530cae 0x21b402a88670086 0x1e3a00bc0010ca6) (w 0x4e200dc867022a 0x158400d88b30972 0x17f4123807b021e 0x17ac03491250be2))))) (q (q (q (q (w 0x219c08a8a6d044a 0x314093823d1716 0xf7c001806f0146 0x6e51b80250192) (w 0x6c456862b103d 0x134103800d0c4a 0x32404c8487047a 0x49c012813710ce)) (q (w 0x2e2c0628115029a 0xc00280a3146e 0x432b8013002e 0x57c009400d8086) (w 0x1db44a290f8802f 0x2c40b3803d0046 0xff404c8429016e 0x5c02388670146))) (q (q (w 0x6e009800d0086 0xd44a287a10089 0x2dc02388670036 0x3400b80b102ce) (w 0x432b886b0026 0x6c0298f128037 0x3404b80170146 0x5400980010086)) (q (w 0x5e02c8206801b 0x4c027821b03d1 0x544033401b8012 0x240038023816e) (w 0x3400d80010026 0x24c0288a10800f 0x3cbc006801b000e 0x69419340078002)))) (q (q (q (w 0x4c000812f014e 0x23c062401b800e 0xc9a017c21b0053 0xec10b801b0046) (w 0x40038003005e 0x57c003c013001a 0x11c193401b8026 0x6c00980070002)) (q (w 0x91c4af802a800f 0x6e10b809d0306 0x6c03380b7064d 0x4c00080070042) (w 0x2e40eb4007801a 0x48c08c401b8026 0x10bc2758a2a8047 0x3e407682470cb6))) (q (q (w 0x124082402b80ae 0x61405b854b0056 0x8408b80070b0a 0x4c00680230036) (w 0x22b448a8d168057 0x8c015802f8cae 0x1174000800913b6 0x1c00d88670042)) (q (w 0x4c00681170c1a 0x343400f82468047 0x189453681850106 0x28dc01280990c46) (w 0x49c4ed802f0146 0x8c0028a37040e 0x4c000860d022e 0x219c010800708ba)))))) (q (q (q (w 0x7e013800d0036 0x424a011c01302be 0x7d44334025842e 0x2dc14a8d168057) (w 0x21a430688670056 0x844ed845d0cae 0x2c401180251e2a 0x1c00d801f02ce)) (q (w 0x5400680130002 0x3600b804c800f 0x2b1a00bc21d0061 0x4ec0fd86290c7a) (w 0x2f3445e401b8442 0x20dc402801905c2 0x25432b88bb1116 0x1c00b80010102))) (w 0x3c0dd40198026 0x3e003849d0002 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,46),(3,1835123),(4,1058430584626397299),(5,230),(6,8633769861112631549999),(7,76473229024224071386267763),(9,1294451),(10,33),(11,1013423726283407505),(12,581896805864749838937181282419),(13,623992812530527123927303667827),(19,234),(20,720663361889640583),(22,1843357),(25,1892466),(28,8633769863861679243311),(29,62265583384414002365939759),(31,249),(33,206),(38,8633769861112296005679),(40,2040014),(54,12953559221),(62,4564072061425240857668656097787951),(63,15772000427),(70,114363102445710),(73,246),(91,2040039),(92,1892567),(94,9150512885652033036366),(95,87971601793174),(98,87971601793166),(101,9150598488137598763160),(114,9187537018329209888928),(116,103364831731866),(121,1135030814645682332),(129,74961702814824861019668632),(139,12953313437),(141,846764151456030862),(155,114363102060679),(157,11946770586),(164,16980123837),(174,7084346956007787855919),(175,10671579270),(183,1666395090623062066),(184,123705729687699),(194,129205569691802),(244,118208238706835),(252,9298023803246062305434),(253,103366173999219),(256,1058433333942378611),(272,12148097178),(396,9298276019114752237646),(403,15436726319),(662,11807033183448947097632),(680,1121502421430042769),(753,9298086840439994327101),(781,8744815160559710814379),(934,3350823),(938,3383599),(965,3383639),(995,3383667),(1148,869295894964723857),(1201,36574286084320138514333728),(1249,113262583087151),(1288,1117028512710705267),(1294,117657945956491),(1307,932332544376094855),(1329,1013416029702013078),(1365,76473229073771364808401011),(1415,9298023808193931911324),(1477,968387730009702535),(1618,1040445877024710791),(1709,1540294300318351382),(1788,127558450012336),(1952,1013416029702013070),(2194,136352327991353)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2536394 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (q (q (w 0x37e200fc0b710d5 0x7ec00d8b0f0ba6 0x6e04982210276 0x37e433385d90c35) (w 0x1d341244021893a 0x440b785c30f6a 0x1cc1f182c51ab6 0x1f1c185811b0bd6)) (q (w 0xeec31087550f16 0x98c331876d03f2 0x9bc296824304b2 0x1fc01082db02ba) (w 0x2844431801b04f2 0x1274049800f003e 0x400c88670cae 0x1c02180170c1a))) (q (q (w 0x1c01680090026 0x2e4193400f804e 0x3c00980011716 0x5e10e80288023) (w 0x6651b849d026d 0x1c009800f00a2 0x227c05e89628037 0xe0434886591386)) (q (w 0x18e455587090e06 0x6c892801110ce 0x3c00b80030076 0x7e0008013000e) (w 0x2f418c85e312c5 0x7c32c89c3113e 0xc000803b0426 0x444338007002e)))) (q (q (q (w 0x4c007801b224a 0x3c00380130032 0x140018001009a 0x240064003801e) (w 0x5c405f8127000b 0x4c0038219018a 0x35a001c0030002 0x32c1388071095e)) (q (w 0x804180855111f2 0x3a40368247022e 0x7400481e9030a 0x1c10f8a631e82) (w 0x87c072400f8026 0x40a008c013000e 0x1f40798011093a 0x3a40f48149001e))) (q (q (w 0x87c0008009022e 0x4c5318f41003a 0x4b40064009800e 0x4c0008f4114c6) (w 0xe2006c009000e 0x240068133143a 0x298c7a0801d0002 0x12004c0070026)) (q (w 0x3d0400e800902e2 0x1c009800114c6 0x400a80028003 0x2842000c01302be) (w 0x28c652808d07f6 0xfc00980930002 0xcc0218007093a 0x16))))) (w 0x0 0x0 0x0 0x0))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready5 : (runProg 6 (evenMask 217) (bank4,get4 bank4 0) prog5).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1.H4 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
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
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1989 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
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
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h27 h55 h91 h95 h109 h119 h120 h125 h128
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u56 := (R u120 Z2859 120)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u61 := (R u63 (R u55 Z3238 55) 63)
  have u59 := (R u63 (R u55 Z3241 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3983 u27 27) u91 91)
  have u81 := (R (R Z3984 u27 27) u91 91)
  have u33 := (R (R Z4036 u27 27) u91 91)
  have u97 := (R (R Z4037 u27 27) u91 91)
  have u45 := (R (R (R Z4040 u27 27) u91 91) u109 109)
  have u50 := (R (R Z4042 u27 27) u91 91)
  have u114 := (R (R Z4043 u27 27) u91 91)
  have good : Claims4 f s2536394 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z3907,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,Z792,(R Z1793 u97 97),Z2682⟩,⟨⟨Z315,Z4063,Z315,Z315⟩,Z1053,(R Z2008 u119 119),Z2953⟩,⟨Z486,Z1225,Z2204,Z3223⟩,⟨Z647,Z1500,(R Z2376 u109 109),Z3644⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3935,(R u65 Z127 65),(R u65 Z127 65)⟩,Z814,(R u98 Z1839 98),Z2733⟩,⟨⟨Z343,Z4113,Z343,Z343⟩,(R u18 Z1089 18),(R u120 Z2047 120),Z2995⟩,⟨(R Z536 u27 27),Z1288,Z2230,Z3333⟩,⟨Z704,Z1534,(R (R Z2460 u47 47) u64 64),Z3758⟩⟩,⟨⟨⟨(R Z191 u66 66),(R (R Z3964 u27 27) u91 91),(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 Z906 82),(R u34 Z1906 34),Z2788⟩,⟨⟨Z388,Z4160,Z388,Z388⟩,(R u55 Z1139 55),Z2094,(R u127 Z3055 127)⟩,⟨Z589,(R u82 Z1334 82),Z2267,Z3489⟩,⟨(R (R Z748 u31 31) u47 47),(R (R Z1629 u31 31) u64 64),Z2499,Z3816⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z4034 u27 27) u91 91),(R u65 Z239 65),(R u65 Z239 65)⟩,(R u18 Z985 18),(R u55 Z1964 55),(R u120 Z2904 120)⟩,⟨(R u1 Z420 1),Z1190,(R u98 Z2157 98),Z3112⟩,⟨Z615,(R Z1441 u91 91),Z2329,Z3589⟩,⟨(R Z776 u95 95),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2635,Z3866⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z3916,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,Z796,Z1799,Z2693⟩,⟨⟨Z328,Z4070,Z328,Z328⟩,Z1064,Z2016,(R Z2961 u125 125)⟩,⟨Z497,Z1229,Z2212,(R (R Z3227 u125 125) u128 128)⟩,⟨Z658,Z1504,(R Z2380 u109 109),Z3675⟩⟩,⟨⟨⟨Z139,Z3940,Z139,Z139⟩,Z818,Z1852,(R (R Z2748 u119 119) u125 125)⟩,⟨⟨Z347,Z4122,Z347,Z347⟩,(R u82 Z1107 82),(R u120 Z2054 120),Z3003⟩,⟨Z545,(R u18 Z1302 18),Z2252,Z3415⟩,⟨Z713,Z1539,Z2466,Z3762⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3970,(R u1 Z207 1),(R u1 Z207 1)⟩,(R (R Z941 u17 17) u27 27),(R u34 Z1922 34),(R u120 Z2795 120)⟩,⟨Z397,Z1158,(R (R Z2112 u97 97) u109 109),Z3071⟩,⟨Z597,Z1407,Z2271,Z3496⟩,⟨Z754,Z1646,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3835⟩⟩,⟨⟨⟨Z287,(R (R Z4041 u27 27) u91 91),Z287,Z287⟩,(R u82 Z1000 82),Z1985,(R (R u120 (R Z2910 u119 119) 120) u128 128)⟩,⟨(R u65 Z434 65),Z1210,(R u98 Z2163 98),(R Z3119 u128 128)⟩,⟨Z620,(R (R Z1469 u31 31) u61 61),(R u45 Z2333 45),Z3596⟩,⟨Z780,Z1763,(R Z2642 u119 119),Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3922,(R u1 Z102 1),(R u1 Z102 1)⟩,Z806,(R u34 Z1813 34),(R u55 Z2703 55)⟩,⟨⟨Z332,Z4077,Z332,Z332⟩,(R Z1071 u81 81),Z2039,Z2965⟩,⟨(R Z509 u66 66),(R (R Z1259 u17 17) u27 27),Z2219,Z3317⟩,⟨(R Z669 u109 109),Z1515,(R u127 Z2425 127),Z3722⟩⟩,⟨⟨⟨Z175,Z3949,Z175,Z175⟩,Z822,(R u45 Z1872 45),(R (R Z2752 u119 119) u125 125)⟩,⟨⟨Z363,Z4138,Z363,Z363⟩,(R u82 Z1114 82),Z2059,(R Z3012 u114 114)⟩,⟨(R Z561 u91 91),(R u82 Z1319 82),Z2256,Z3452⟩,⟨Z718,Z1545,Z2476,Z3767⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3978,(R u65 Z225 65),(R u65 Z225 65)⟩,Z962,(R u98 Z1937 98),(R u63 (R u55 Z2820 55) 63)⟩,⟨Z402,(R (R Z1177 u95 95) u119 119),(R u34 Z2119 34),(R (R Z3094 u59 59) u64 64)⟩,⟨Z604,Z1414,Z2275,Z3524⟩,⟨Z763,(R (R Z1656 u95 95) u128 128),(R u55 Z2606 55),Z3848⟩⟩,⟨⟨⟨(R Z298 u66 66),(R (R Z4048 u27 27) u91 91),(R Z298 u66 66),(R Z298 u66 66)⟩,(R u82 Z1010 82),Z1991,(R (R Z2934 u59 59) u61 61)⟩,⟨(R u65 Z446 65),Z1214,(R (R Z2191 u47 47) u59 59),Z3177⟩,⟨(R u45 Z628 45),Z1478,Z2345,Z3616⟩,⟨Z784,Z1777,Z2647,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3928,(R u65 Z117 65),(R u65 Z117 65)⟩,Z810,(R u98 Z1829 98),(R u55 Z2712 55)⟩,⟨⟨Z336,Z4108,Z336,Z336⟩,(R u18 Z1082 18),(R u120 Z2043 120),Z2978⟩,⟨Z516,Z1280,Z2223,Z3324⟩,⟨Z698,Z1529,Z2435,Z3737⟩⟩,⟨⟨⟨Z187,Z3956,Z187,Z187⟩,Z826,(R (R Z1899 u97 97) u109 109),(R u120 Z2781 120)⟩,⟨⟨Z384,Z4155,Z384,Z384⟩,(R u82 Z1121 82),(R u45 Z2076 45),(R Z3017 u114 114)⟩,⟨Z565,(R u82 Z1328 82),Z2261,Z3463⟩,⟨Z722,Z1551,(R Z2485 u128 128),Z3799⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4019,(R u65 Z232 65),(R u65 Z232 65)⟩,Z970,(R u98 Z1948 98),(R u63 (R u55 Z2826 55) 63)⟩,⟨Z406,(R (R Z1181 u95 95) u119 119),(R u98 Z2148 98),Z3101⟩,⟨Z610,Z1437,(R (R (R u45 Z2297 45) u47 47) u61 61),Z3546⟩,⟨Z772,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2628,Z3860⟩⟩,⟨⟨⟨Z308,Z4056,Z308,Z308⟩,Z1023,Z1999,Z2942⟩,⟨(R u65 Z452 65),(R u120 Z1218 120),Z2197,(R (R Z3201 u61 61) u64 64)⟩,⟨(R u45 Z634 45),(R (R Z1495 u95 95) u125 125),Z2370,Z3632⟩,⟨Z788,Z1789,(R u120 Z2678 120),(R (R Z3901 u27 27) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3909,(R u65 Z24 65),(R u65 Z24 65)⟩,Z793,(R Z1794 u97 97),(R u120 Z2690 120)⟩,⟨⟨Z317,Z4064,Z317,Z317⟩,Z1057,(R Z2009 u119 119),Z2958⟩,⟨Z488,(R u120 Z1226 120),Z2207,(R (R Z3224 u125 125) u128 128)⟩,⟨Z650,Z1501,(R Z2377 u109 109),Z3651⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3937,(R u65 Z128 65),(R u65 Z128 65)⟩,Z815,(R u98 Z1840 98),Z2736⟩,⟨⟨Z344,Z4115,Z344,Z344⟩,(R u18 Z1094 18),(R u120 Z2051 120),Z2997⟩,⟨Z539,(R u18 Z1290 18),Z2233,Z3337⟩,⟨Z705,Z1535,Z2462,Z3759⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3965,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u82 Z907 82),(R u34 Z1911 34),Z2789⟩,⟨⟨Z389,Z4161,Z389,Z389⟩,(R u55 Z1145 55),Z2100,(R u127 Z3056 127)⟩,⟨Z590,Z1337,Z2268,Z3491⟩,⟨(R (R Z749 u31 31) u47 47),(R (R Z1630 u31 31) u64 64),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3823⟩⟩,⟨⟨⟨Z244,(R (R Z4035 u27 27) u91 91),Z244,Z244⟩,(R u82 Z997 82),(R u55 Z1968 55),(R (R u120 (R Z2906 u119 119) 120) u128 128)⟩,⟨(R u1 Z421 1),Z1196,(R u98 Z2158 98),Z3113⟩,⟨Z616,(R Z1442 u91 91),(R u45 Z2330 45),Z3591⟩,⟨Z777,Z1746,Z2636,Z3868⟩⟩⟩,⟨⟨⟨⟨Z88,Z3917,Z88,Z88⟩,Z797,(R u34 Z1800 34),(R Z2697 u114 114)⟩,⟨⟨Z329,Z4073,Z329,Z329⟩,Z1065,Z2020,Z2962⟩,⟨Z498,Z1235,Z2216,(R Z3229 u128 128)⟩,⟨(R Z666 u109 109),Z1509,(R u127 Z2414 127),Z3716⟩⟩,⟨⟨⟨Z158,(R (R Z3944 u27 27) u91 91),Z158,Z158⟩,Z819,(R u45 Z1854 45),(R Z2749 u119 119)⟩,⟨⟨Z348,Z4123,Z348,Z348⟩,(R u82 Z1108 82),Z2055,Z3004⟩,⟨Z547,(R u18 Z1303 18),Z2253,Z3417⟩,⟨Z714,Z1540,Z2468,Z3763⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3972,(R u1 Z212 1),(R u1 Z212 1)⟩,Z949,Z1929,Z2799⟩,⟨Z399,Z1161,(R (R Z2115 u97 97) u109 109),Z3087⟩,⟨Z598,Z1410,Z2272,Z3505⟩,⟨Z755,Z1649,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3837⟩⟩,⟨⟨⟨Z288,(R (R Z4044 u27 27) u91 91),Z288,Z288⟩,(R u82 Z1007 82),Z1986,Z2912⟩,⟨(R u65 Z437 65),Z1211,Z2166,(R Z3120 u128 128)⟩,⟨Z621,(R (R Z1470 u31 31) u61 61),(R u45 Z2335 45),Z3613⟩,⟨Z781,Z1764,(R Z2643 u119 119),Z3876⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),(R (R Z3923 u27 27) u91 91),(R u1 Z103 1),(R u1 Z103 1)⟩,Z807,(R u98 Z1826 98),(R u55 Z2704 55)⟩,⟨⟨Z333,Z4078,Z333,Z333⟩,(R Z1072 u81 81),(R u120 Z2040 120),Z2966⟩,⟨(R Z510 u66 66),Z1267,Z2220,Z3318⟩,⟨(R Z670 u109 109),Z1516,(R u127 Z2427 127),Z3724⟩⟩,⟨⟨⟨Z176,Z3950,Z176,Z176⟩,Z823,(R Z1875 u33 33),Z2753⟩,⟨⟨Z380,Z4139,Z380,Z380⟩,(R u82 Z1115 82),Z2064,(R Z3013 u114 114)⟩,⟨(R Z562 u91 91),(R u82 Z1322 82),Z2257,Z3458⟩,⟨Z719,Z1546,Z2479,Z3773⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3979,(R u65 Z226 65),(R u65 Z226 65)⟩,(R (R Z964 u81 81) u91 91),(R u98 Z1942 98),(R u63 (R u55 Z2821 55) 63)⟩,⟨Z403,(R Z1178 u119 119),(R u34 Z2128 34),(R (R Z3096 u59 59) u64 64)⟩,⟨Z605,Z1432,(R u45 Z2281 45),Z3525⟩,⟨Z765,(R (R Z1657 u95 95) u128 128),Z2622,Z3854⟩⟩,⟨⟨⟨Z300,(R (R Z4049 u27 27) u91 91),Z300,Z300⟩,(R u82 Z1011 82),Z1993,(R (R Z2935 u59 59) u61 61)⟩,⟨(R u65 Z447 65),(R u120 Z1215 120),(R (R Z2193 u47 47) u59 59),(R (R Z3198 u61 61) u64 64)⟩,⟨(R u45 Z631 45),Z1479,Z2367,Z3618⟩,⟨Z785,Z1778,Z2655,Z3895⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z3929,(R u65 Z118 65),(R u65 Z118 65)⟩,Z811,(R u98 Z1836 98),(R u55 Z2716 55)⟩,⟨⟨Z340,Z4109,Z340,Z340⟩,(R u18 Z1083 18),Z2044,(R Z2990 u50 50)⟩,⟨Z519,(R (R Z1282 u81 81) u91 91),Z2224,Z3325⟩,⟨Z700,Z1530,(R (R Z2456 u47 47) u64 64),Z3739⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3958,(R Z188 u66 66),(R Z188 u66 66)⟩,Z827,(R (R Z1900 u97 97) u109 109),(R u120 Z2782 120)⟩,⟨⟨Z385,Z4156,Z385,Z385⟩,Z1126,(R u45 Z2077 45),(R u127 Z3045 127)⟩,⟨Z575,(R u82 Z1329 82),Z2262,Z3465⟩,⟨Z723,Z1552,(R Z2486 u128 128),Z3806⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4022,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u18 Z981 18),(R u98 Z1950 98),(R u120 Z2897 120)⟩,⟨(R u1 Z411 1),Z1182,(R u98 Z2151 98),Z3105⟩,⟨Z612,Z1438,(R (R (R u45 Z2299 45) u47 47) u61 61),Z3553⟩,⟨(R Z773 u95 95),(R u98 Z1735 98),Z2629,Z3861⟩⟩,⟨⟨⟨Z309,Z4059,Z309,Z309⟩,(R Z1046 u17 17),Z2002,Z2946⟩,⟨Z455,Z1222,Z2198,Z3220⟩,⟨(R u45 Z638 45),(R (R Z1496 u95 95) u125 125),Z2371,Z3633⟩,⟨Z789,Z1790,(R u120 Z2679 120),Z3902⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3912,(R u65 Z25 65),(R u65 Z25 65)⟩,Z794,(R Z1795 u97 97),(R u120 Z2691 120)⟩,⟨⟨Z318,Z4067,Z318,Z318⟩,Z1058,(R Z2010 u119 119),(R Z2959 u125 125)⟩,⟨Z489,(R u120 Z1227 120),Z2209,(R (R Z3225 u125 125) u128 128)⟩,⟨Z652,Z1502,(R Z2378 u109 109),Z3661⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3938,(R u65 Z129 65),(R u65 Z129 65)⟩,Z816,(R u98 Z1841 98),Z2745⟩,⟨⟨Z345,Z4118,Z345,Z345⟩,(R u18 Z1095 18),Z2052,Z2998⟩,⟨Z542,(R u18 Z1293 18),Z2242,Z3339⟩,⟨Z706,Z1536,Z2463,Z3760⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3966,(R u1 Z200 1),(R u1 Z200 1)⟩,(R u82 Z910 82),(R u34 Z1917 34),(R u120 Z2793 120)⟩,⟨⟨Z395,Z4167,Z395,Z395⟩,(R Z1150 u31 31),Z2106,(R u127 Z3061 127)⟩,⟨Z593,Z1394,Z2269,Z3493⟩,⟨(R (R Z750 u31 31) u47 47),(R (R Z1631 u31 31) u64 64),Z2525,Z3830⟩⟩,⟨⟨⟨Z262,(R (R Z4038 u27 27) u91 91),Z262,Z262⟩,(R u82 Z998 82),(R u55 Z1970 55),(R (R u120 (R Z2907 u119 119) 120) u128 128)⟩,⟨(R u1 Z423 1),Z1199,(R u98 Z2160 98),Z3117⟩,⟨Z617,(R Z1444 u91 91),(R u45 Z2331 45),Z3594⟩,⟨Z778,Z1751,Z2640,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3918,(R u1 Z89 1),(R u1 Z89 1)⟩,Z804,(R u34 Z1810 34),Z2700⟩,⟨⟨Z330,Z4074,Z330,Z330⟩,Z1069,Z2026,(R Z2963 u125 125)⟩,⟨Z501,Z1242,Z2217,(R u127 Z3258 127)⟩,⟨(R Z667 u109 109),Z1510,(R u127 Z2416 127),Z3718⟩⟩,⟨⟨⟨Z161,Z3945,Z161,Z161⟩,Z820,(R u45 Z1866 45),(R (R Z2750 u119 119) u125 125)⟩,⟨⟨Z349,Z4135,Z349,Z349⟩,(R u82 Z1109 82),(R u120 Z2056 120),Z3007⟩,⟨Z551,(R u18 Z1305 18),Z2254,Z3424⟩,⟨Z715,Z1541,Z2470,Z3764⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3975,(R u1 Z213 1),(R u1 Z213 1)⟩,Z950,(R u98 Z1932 98),(R Z2804 u114 114)⟩,⟨Z400,Z1167,(R (R Z2116 u97 97) u109 109),(R (R Z3092 u59 59) u64 64)⟩,⟨Z599,Z1412,Z2273,Z3506⟩,⟨Z757,(R (R Z1654 u95 95) u128 128),Z2594,Z3840⟩⟩,⟨⟨⟨Z293,(R (R Z4045 u27 27) u91 91),Z293,Z293⟩,(R u82 Z1008 82),Z1988,Z2922⟩,⟨(R u65 Z440 65),(R u120 Z1212 120),Z2170,(R Z3122 u128 128)⟩,⟨(R u45 Z622 45),(R (R Z1471 u31 31) u61 61),(R u45 Z2337 45),Z3614⟩,⟨Z782,Z1766,(R Z2645 u119 119),Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3924,(R u65 Z115 65),(R u65 Z115 65)⟩,Z808,(R u98 Z1827 98),Z2706⟩,⟨⟨Z334,Z4103,Z334,Z334⟩,(R Z1074 u81 81),Z2041,Z2968⟩,⟨Z512,Z1268,Z2221,Z3319⟩,⟨Z694,Z1527,(R u127 Z2428 127),Z3733⟩⟩,⟨⟨⟨Z184,Z3952,Z184,Z184⟩,Z824,Z1881,Z2773⟩,⟨⟨Z382,Z4140,Z382,Z382⟩,(R u82 Z1119 82),(R u45 Z2065 45),(R Z3015 u114 114)⟩,⟨(R Z563 u91 91),(R u82 Z1323 82),Z2258,Z3460⟩,⟨Z720,Z1547,(R Z2482 u128 128),Z3774⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3980,(R u65 Z227 65),(R u65 Z227 65)⟩,(R (R Z967 u81 81) u91 91),(R u98 Z1943 98),(R u63 (R u55 Z2823 55) 63)⟩,⟨Z404,(R (R Z1179 u95 95) u119 119),(R u34 Z2132 34),Z3099⟩,⟨Z607,Z1433,(R u45 Z2283 45),Z3536⟩,⟨Z768,(R Z1658 u128 128),Z2623,Z3858⟩⟩,⟨⟨⟨Z302,Z4050,Z302,Z302⟩,(R u82 Z1012 82),Z1995,(R (R Z2938 u59 59) u61 61)⟩,⟨(R u65 Z449 65),Z1216,(R (R Z2195 u47 47) u59 59),(R (R Z3199 u61 61) u64 64)⟩,⟨Z632,Z1481,Z2368,Z3619⟩,⟨Z786,Z1779,Z2656,Z3896⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z3931,(R u65 Z125 65),(R u65 Z125 65)⟩,Z812,(R u98 Z1837 98),(R Z2725 u61 61)⟩,⟨⟨Z341,Z4111,Z341,Z341⟩,(R u18 Z1087 18),(R u120 Z2045 120),Z2992⟩,⟨Z525,(R (R Z1283 u81 81) u91 91),Z2228,Z3327⟩,⟨Z701,Z1532,(R (R Z2458 u47 47) u64 64),Z3741⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3959,(R Z189 u66 66),(R Z189 u66 66)⟩,Z829,(R (R Z1903 u97 97) u109 109),(R u120 Z2783 120)⟩,⟨⟨Z386,Z4157,Z386,Z386⟩,Z1129,(R u45 Z2083 45),(R u127 Z3049 127)⟩,⟨Z581,(R u82 Z1331 82),Z2265,Z3467⟩,⟨Z724,Z1606,(R Z2487 u128 128),Z3810⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4028,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u18 Z982 18),Z1958,(R u120 Z2898 120)⟩,⟨(R u1 Z415 1),Z1184,(R u98 Z2152 98),Z3106⟩,⟨Z613,Z1439,(R (R (R u45 Z2300 45) u47 47) u61 61),Z3559⟩,⟨(R Z774 u95 95),(R u98 Z1736 98),Z2630,Z3863⟩⟩,⟨⟨⟨Z310,Z4060,Z310,Z310⟩,Z1051,(R Z2005 u119 119),Z2947⟩,⟨(R Z483 u2 2),(R u120 Z1223 120),Z2200,Z3221⟩,⟨Z645,(R (R Z1497 u95 95) u125 125),Z2374,Z3639⟩,⟨Z790,Z1791,(R u120 Z2680 120),Z3903⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z3913,(R u65 Z28 65),(R u65 Z28 65)⟩,Z795,(R Z1796 u97 97),(R u120 Z2692 120)⟩,⟨⟨Z320,Z4068,Z320,Z320⟩,Z1063,Z2011,(R Z2960 u125 125)⟩,⟨Z495,(R u120 Z1228 120),Z2211,(R (R Z3226 u125 125) u128 128)⟩,⟨Z656,Z1503,(R Z2379 u109 109),Z3670⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3939,(R u65 Z130 65),(R u65 Z130 65)⟩,Z817,Z1850,(R (R Z2747 u119 119) u125 125)⟩,⟨⟨Z346,Z4119,Z346,Z346⟩,(R u82 Z1103 82),(R u120 Z2053 120),Z3001⟩,⟨Z543,(R u18 Z1299 18),Z2250,Z3341⟩,⟨Z709,Z1538,Z2465,Z3761⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3969,(R u1 Z206 1),(R u1 Z206 1)⟩,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u34 Z1918 34),(R u120 Z2794 120)⟩,⟨Z396,Z1156,(R (R Z2111 u97 97) u109 109),(R Z3068 u91 91)⟩,⟨Z594,Z1406,Z2270,Z3495⟩,⟨Z752,(R Z1632 u64 64),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3833⟩⟩,⟨⟨⟨Z275,(R (R Z4039 u27 27) u91 91),Z275,Z275⟩,(R u82 Z999 82),(R u55 Z1974 55),(R (R u120 (R Z2909 u119 119) 120) u128 128)⟩,⟨(R u1 Z426 1),(R Z1205 u56 56),(R u98 Z2161 98),(R Z3118 u128 128)⟩,⟨Z618,Z1447,(R u45 Z2332 45),Z3595⟩,⟨Z779,Z1754,(R Z2641 u119 119),Z3874⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3919,(R u1 Z99 1),(R u1 Z99 1)⟩,Z805,(R u34 Z1811 34),(R u55 Z2701 55)⟩,⟨⟨Z331,Z4076,Z331,Z331⟩,(R Z1070 u81 81),Z2029,(R Z2964 u125 125)⟩,⟨Z504,(R (R Z1256 u17 17) u27 27),Z2218,(R (R u127 (R (R (R Z3263 u95 95) u119 119) u125 125) 127) u128 128)⟩,⟨(R Z668 u109 109),Z1513,(R u127 Z2418 127),Z3719⟩⟩,⟨⟨⟨Z172,Z3946,Z172,Z172⟩,Z821,(R u45 Z1867 45),(R Z2751 u125 125)⟩,⟨⟨Z352,Z4136,Z352,Z352⟩,(R u82 Z1113 82),(R u120 Z2057 120),Z3010⟩,⟨Z556,(R u82 Z1316 82),Z2255,Z3439⟩,⟨Z716,Z1542,Z2474,Z3765⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3976,(R u65 Z221 65),(R u65 Z221 65)⟩,Z953,(R u98 Z1936 98),(R u63 (R u55 Z2817 55) 63)⟩,⟨Z401,(R Z1176 u95 95),Z2117,(R (R Z3093 u59 59) u64 64)⟩,⟨Z603,Z1413,Z2274,Z3521⟩,⟨Z759,(R (R Z1655 u95 95) u128 128),(R u55 Z2600 55),Z3841⟩⟩,⟨⟨⟨(R Z296 u66 66),(R (R Z4047 u27 27) u91 91),(R Z296 u66 66),(R Z296 u66 66)⟩,(R u82 Z1009 82),Z1989,(R (R Z2933 u59 59) u61 61)⟩,⟨(R u65 Z443 65),Z1213,Z2174,(R Z3123 u128 128)⟩,⟨(R u45 Z627 45),(R (R Z1473 u31 31) u61 61),(R u45 Z2339 45),Z3615⟩,⟨Z783,(R Z1769 u33 33),(R Z2646 u119 119),Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z3925,(R u65 Z116 65),(R u65 Z116 65)⟩,Z809,(R u98 Z1828 98),Z2710⟩,⟨⟨Z335,Z4105,Z335,Z335⟩,(R u18 Z1077 18),Z2042,Z2972⟩,⟨Z513,Z1271,Z2222,Z3323⟩,⟨Z695,Z1528,(R Z2430 u109 109),Z3735⟩⟩,⟨⟨⟨Z185,Z3955,Z185,Z185⟩,Z825,Z1894,(R (R Z2776 u50 50) u56 56)⟩,⟨⟨Z383,Z4153,Z383,Z383⟩,(R u82 Z1120 82),(R u45 Z2070 45),(R Z3016 u114 114)⟩,⟨(R Z564 u91 91),(R u82 Z1325 82),Z2259,Z3462⟩,⟨Z721,Z1548,(R Z2484 u128 128),Z3794⟩⟩,⟨⟨⟨(R u65 Z231 65),(R (R Z4017 u27 27) u91 91),(R u65 Z231 65),(R u65 Z231 65)⟩,(R (R Z969 u81 81) u91 91),(R u98 Z1944 98),(R u63 (R u55 Z2824 55) 63)⟩,⟨Z405,(R (R Z1180 u95 95) u119 119),(R u98 Z2145 98),Z3100⟩,⟨Z608,Z1436,(R u45 Z2285 45),Z3543⟩,⟨(R Z771 u95 95),(R u34 Z1719 34),Z2624,Z3859⟩⟩,⟨⟨⟨Z305,Z4053,Z305,Z305⟩,Z1021,Z1997,Z2940⟩,⟨(R u65 Z450 65),(R u120 Z1217 120),(R (R Z2196 u47 47) u59 59),(R (R Z3200 u61 61) u64 64)⟩,⟨(R u45 Z633 45),Z1490,Z2369,Z3620⟩,⟨Z787,Z1780,(R (R Z2670 u50 50) u56 56),Z3897⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z3934,(R u65 Z126 65),(R u65 Z126 65)⟩,Z813,(R u98 Z1838 98),Z2732⟩,⟨⟨Z342,Z4112,Z342,Z342⟩,(R u18 Z1088 18),Z2046,Z2994⟩,⟨Z530,(R (R Z1285 u81 81) u91 91),Z2229,Z3328⟩,⟨Z702,Z1533,(R (R Z2459 u47 47) u64 64),Z3756⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3960,(R Z190 u66 66),(R Z190 u66 66)⟩,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1905,Z2787⟩,⟨⟨Z387,Z4159,Z387,Z387⟩,(R u55 Z1133 55),Z2093,(R u127 Z3050 127)⟩,⟨Z588,(R u82 Z1332 82),Z2266,Z3488⟩,⟨(R (R Z747 u31 31) u47 47),(R (R Z1628 u31 31) u64 64),Z2488,Z3813⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4029,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u18 Z983 18),(R u55 Z1961 55),(R u120 Z2901 120)⟩,⟨(R u1 Z417 1),Z1187,(R u98 Z2154 98),Z3111⟩,⟨Z614,Z1440,(R (R (R u45 Z2302 45) u47 47) u61 61),Z3561⟩,⟨(R Z775 u95 95),(R u98 Z1739 98),Z2634,Z3864⟩⟩,⟨⟨⟨Z314,Z4062,Z314,Z314⟩,Z1052,(R Z2007 u119 119),Z2948⟩,⟨(R Z484 u2 2),(R u120 Z1224 120),Z2201,Z3222⟩,⟨Z646,(R (R Z1499 u95 95) u125 125),Z2375,Z3641⟩,⟨Z791,Z1792,Z2681,Z3906⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
