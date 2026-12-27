import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s2457769 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 786499) (lf 90119) (lf 90119)) (lf 12416589993) (lf 50033618231379) (lf 3162407)) (node (lf 1204243) (lf 133603213631667) (lf 66526963769369) (lf 3260771)) (node (lf 7969822190145161576584) (lf 102816283967642) (lf 1612345848116297798) (lf 117657945423896)) (node (lf 18144022470681) (lf 15638012041) (lf 13724904574675183108148) (lf 15704809578))) (node (node (node (lf 110512261177481) (lf 13825409102) (lf 110512261177481) (lf 110512261177481)) (lf 8633859947400709554314) (lf 981902380739747986) (lf 3375425)) (node (lf 14161240211) (lf 16443154611) (lf 120960977617098) (lf 3441009)) (node (lf 102815008792731) (lf 35738222010417) (lf 66528037642281) (lf 117658213859356)) (node (lf 53330676293657) (lf 129207314768011) (lf 2007277) (lf 1876142))) (node (node (node (lf 24740957888523) (lf 133055537627226) (lf 24740957888523) (lf 24740957888523)) (lf 15906218125) (lf 14295916693) (lf 3342663)) (node (lf 47832447000599) (lf 101167352135846) (lf 121510733389981) (lf 3187075)) (node (lf 1286173) (lf 1630279) (lf 1941613) (lf 113260301500446)) (node (lf 434221) (lf 14832771277) (lf 3318163) (lf 128655075131446))) (node (node (node (lf 113811198713999) (lf 983141) (lf 113811198713999) (lf 113811198713999)) (lf 62126769446929) (lf 118761685926086) (lf 3473751)) (node (lf 118208171532435) (lf 101717040857256) (lf 106994141370980030466244642) (lf 117657408552976)) (node (lf 8117414157133615939724) (lf 126458200129735) (lf 7852679251) (lf 12483584058)) (node (lf 127005338443943) (lf 53331750412365) (lf 3490073) (lf 12483231802)))) (node (node (node (node (lf 1335435) (lf 917571) (lf 1335435) (lf 1335435)) (lf 1400875) (lf 102158438020455122562727954) (lf 3162419)) (node (lf 3422740499) (lf 8929043885775664726162) (lf 119311240331416) (lf 3424615)) (node (lf 17044376608779) (lf 35738222026781) (lf 128108608643271) (lf 128653061865496)) (node (lf 35736342749209) (lf 43435877294091) (lf 66527500640313) (lf 16241680498))) (node (node (node (lf 5033287691) (lf 15369683030) (lf 5033287691) (lf 5033287691)) (lf 4094042157) (lf 5973385299) (lf 3506497)) (node (lf 10182981059645553156114) (lf 16443154581) (lf 120410617757850) (lf 3539313)) (node (lf 102814874558603) (lf 1441187618644951072) (lf 128108407095464) (lf 126454307012636)) (node (lf 88521357598865) (lf 1679437) (lf 1941693) (lf 16241770610))) (node (node (node (lf 112710479126669) (lf 15435874400) (lf 112710479126669) (lf 112710479126669)) (lf 96218744414351) (lf 9003002018649834406036) (lf 3391821)) (node (lf 30238650327047) (lf 1515577) (lf 995415378645057692) (lf 3416479)) (node (lf 51131384569883) (lf 47834057990151) (lf 15906726093) (lf 10604027934)) (node (lf 1482915) (lf 1695823) (lf 3482023) (lf 12482773050))) (node (node (node (lf 113811198828687) (lf 133056342933606) (lf 113811198828687) (lf 113811198828687)) (lf 97318323159184) (lf 1777753) (lf 3539291)) (node (lf 963857191877664914) (lf 4094124075) (lf 1089999767986790562) (lf 9664593936)) (node (lf 17044242358287) (lf 7047028807) (lf 134706483716307) (lf 13825064995)) (node (lf 1035923583082487970) (lf 62128917192783) (lf 3359007) (lf 14630469696)))) (node (node (node (node (lf 1543626759) (lf 119860592590926) (lf 1543626759) (lf 1543626759)) (lf 102815948431499) (lf 133605361361107) (lf 3424567)) (node (lf 5570453523) (lf 7852171315) (lf 51133398212635) (lf 3211625)) (node (lf 32437673615379) (lf 103916399665309) (lf 127558852821158) (lf 86871887822876)) (node (lf 53330676293663) (lf 129206509478091) (lf 1693419987324829752) (lf 12483674170))) (node (node (node (lf 10403045515) (lf 133055269191766) (lf 10403045515) (lf 10403045515)) (lf 7315234829) (lf 7852466261) (lf 3195205)) (node (lf 117108525703317) (lf 1396146674501828630) (lf 53332555816989) (lf 3342709)) (node (lf 120407194820755) (lf 811075) (lf 7181459531) (lf 10469965852)) (node (lf 417827) (lf 7315529805) (lf 15906611389) (lf 12214362166))) (node (node (node (lf 43432789811215) (lf 983136) (lf 43432789811215) (lf 43432789811215)) (lf 96768768688270) (lf 1540279456911474758) (lf 3490127)) (node (lf 84022336846697872777953286) (lf 66524816023607) (lf 1585320401323098192) (lf 86871082516496)) (node (lf 85837127663781805736280076) (lf 98531217785703672605851654) (lf 62129722695729) (lf 10604118046)) (node (lf 1482925) (lf 1504245711217672206) (lf 3457297) (lf 119859250413626))) (node (node (node (lf 927837191354310794) (lf 15704457322) (lf 927837191354310794) (lf 927837191354310794)) (lf 63225610002451) (lf 66526963769431) (lf 3408225)) (node (lf 31338296188951) (lf 103916399648939) (lf 893029) (lf 86871619387416)) (node (lf 1288046537603203086) (lf 7047159881) (lf 134156727894226) (lf 14630469667)) (node (lf 3288670247) (lf 62128917192777) (lf 3490079) (lf 15435874368)))) (node (node (node (node (lf 4764917767) (lf 126457662455886) (lf 4764917767) (lf 4764917767)) (lf 129205167055019) (lf 120410953375891) (lf 3440955)) (node (lf 10403111059) (lf 7852236853) (lf 121510733439179) (lf 3309933)) (node (lf 50031738740763) (lf 12685107357) (lf 1908841) (lf 102265050841116)) (node (lf 53328528777233) (lf 129206375243915) (lf 876635) (lf 14362722390))) (node (node (node (lf 13624369291) (lf 15369715802) (lf 13624369291) (lf 13624369291)) (lf 15906218155) (lf 7852433429) (lf 3162439)) (node (lf 17044108140563) (lf 101717107957911) (lf 12839352759550854397980) (lf 3449251)) (node (lf 120409073868947) (lf 1745097) (lf 129758144512202) (lf 100066161770526)) (node (lf 1466531) (lf 14027432139) (lf 3195139) (lf 12214599734))) (node (node (node (lf 96216999387275) (lf 15705350250) (lf 96216999387275) (lf 96216999387275)) (lf 35737416605713) (lf 1540278906820018198) (lf 3293523)) (node (lf 100615985504407) (lf 66524816023593) (lf 1859683) (lf 102264245534736)) (node (lf 121506572181645) (lf 127008023060679) (lf 1657386792527724592) (lf 1425571)) (node (lf 1368103) (lf 114363102478478) (lf 3326229) (lf 126456320278586))) (node (node (lf 7674566190327676371080) (lf 102816485367955) (lf 66526963769429) (lf 3514795)) (node (lf 6789122479188201341064) (lf 103366643826858) (lf 1941733) (lf 102264782405656)) (node (lf 87971601793166) (lf 13490512009) (lf 2007157) (lf 1876003)) (node (lf 11879653543) (lf 114912858316945) (lf 3227941) (lf 983104))))) (node (node (node (node (node (lf 155655) (lf 1876035) (lf 155655) (lf 155655)) (lf 15637815465) (lf 47834460741651) (lf 3211559)) (node (lf 1812111379) (lf 133602945163411) (lf 103972048106303450790821912) (lf 3309923)) (node (lf 7969822190145161560200) (lf 1548349) (lf 1612345848116297766) (lf 119856968712216)) (node (lf 18144022470673) (lf 8560262142083443769480) (lf 16443662549) (lf 917539))) (node (node (node (lf 1138699) (lf 119861129461846) (lf 1138699) (lf 1138699)) (lf 8633913990596238000266) (lf 1089988771796639890) (lf 3408193)) (node (lf 14161436819) (lf 12685090997) (lf 120960977617050) (lf 3457393)) (node (lf 120407194837147) (lf 1441187618913452080) (lf 108807456308923179341512744) (lf 119857237147676)) (node (lf 53330676293649) (lf 981897982156300426) (lf 2007261) (lf 15436464230))) (node (node (node (lf 42333143932939) (lf 14630715482) (lf 42333143932939) (lf 42333143932939)) (lf 8707709976289488486540) (lf 14832836821) (lf 3162443)) (node (lf 30238650327059) (lf 101167352135830) (lf 14832853149) (lf 3219847)) (node (lf 33537051025429) (lf 47834058006599) (lf 62129722712141) (lf 117658348077086)) (node (lf 10773348927599370633250) (lf 15906513101) (lf 3326211) (lf 12214730806))) (node (node (node (lf 96217938911371) (lf 1876088) (lf 96217938911371) (lf 96217938911371)) (lf 97318524526737) (lf 118761685926038) (lf 3490135)) (node (lf 118209782145171) (lf 101716906541208) (lf 133606435250403) (lf 119856431841296)) (node (lf 8117414155484147122316) (lf 1646665) (lf 7852679219) (lf 524323)) (node (lf 127005875314855) (lf 62127843434573) (lf 3522841) (lf 548928)))) (node (node (node (node (lf 1335443) (lf 16241279043) (lf 1335443) (lf 1335443)) (lf 102816082665643) (lf 120410953392339) (lf 3277107)) (node (lf 5570224147) (lf 8929061900174174208146) (lf 1794139) (lf 3457383)) (node (lf 32437673631771) (lf 35738221977629) (lf 128108608643239) (lf 10201464856)) (node (lf 53328528793625) (lf 50033081278475) (lf 1693419988130267224) (lf 983075))) (node (node (node (lf 10403029131) (lf 126458199326806) (lf 10403029131) (lf 10403029131)) (lf 3288702989) (lf 6241820755) (lf 3522881)) (node (lf 86321931657363) (lf 1499191) (lf 1810525) (lf 3178869)) (node (lf 120407060603019) (lf 581699) (lf 1925227) (lf 128653330300956)) (node (lf 88521223381137) (lf 5436448843) (lf 1810621) (lf 1425528))) (node (node (node (lf 112711552868493) (lf 15704342624) (lf 112711552868493) (lf 112711552868493)) (lf 792729753094504590) (lf 1761367) (lf 3359055)) (node (lf 47830836371463) (lf 35737953558581) (lf 53332555800657) (lf 3383707)) (node (lf 51131384569877) (lf 56630151012359) (lf 15906726061) (lf 15369224222)) (node (lf 1417385) (lf 1504246261309063238) (lf 3514795) (lf 12482797626))) (node (node (node (lf 783713206245908618) (lf 15436021862) (lf 783713206245908618) (lf 783713206245908618)) (lf 1466419) (lf 53332287348821) (lf 3244381)) (node (lf 963870386017198226) (lf 4094124059) (lf 1876069) (lf 133050571571216)) (node (lf 1288047087694594070) (lf 5973352521) (lf 134706483716275) (lf 13825761358)) (node (lf 1035927981128999074) (lf 53331750412305) (lf 3408159) (lf 786496)))) (node (node (node (node (lf 2617368583) (lf 13825212494) (lf 2617368583) (lf 2617368583)) (lf 129205167038635) (lf 120410819158163) (lf 3506487)) (node (lf 10134659219) (lf 4094107701) (lf 6241869851) (lf 3342697)) (node (lf 50029859659795) (lf 12685107381) (lf 1044962122311188646) (lf 10940022812)) (node (lf 35736342732825) (lf 113813212455051) (lf 942187) (lf 1425472))) (node (node (node (lf 11476787339) (lf 14362280022) (lf 11476787339) (lf 11476787339)) (lf 11879686315) (lf 5973385237) (lf 3227973)) (node (lf 954862087250813074) (lf 1396146674501730326) (lf 51133398229021) (lf 3252619)) (node (lf 102815008776331) (lf 696397) (lf 130307900334283) (lf 10603487262)) (node (lf 811043) (lf 5436448781) (lf 134156258083004) (lf 113261912113206))) (node (node (node (lf 43432789794827) (lf 15435874405) (lf 43432789794827) (lf 43432789794827)) (lf 96768768655502) (lf 12617969311018801217558) (lf 3539279)) (node (lf 87421443301523) (lf 66524279136281) (lf 1585320401323098144) (lf 10939924496)) (node (lf 103914386186389) (lf 98531217821732469624815622) (lf 62129454063665) (lf 133051511095326)) (node (lf 1876141) (lf 114912858300615) (lf 3490065) (lf 12483035194))) (node (node (node (lf 82209907429036952849072140) (lf 16241279088) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 92487031319405306755432466) (lf 53332287348761) (lf 3440993)) (node (lf 84628054252200188107210772) (lf 103916399648923) (lf 958565) (lf 10939990040)) (node (lf 720663361889681550) (lf 14027399367) (lf 134156727894194) (lf 14631067738)) (node (lf 3825606697) (lf 53331750363153) (lf 3522847) (lf 15704342592)))) (node (node (node (node (lf 4765048839) (lf 128656685744206) (lf 4765048839) (lf 4765048839)) (lf 129204361715851) (lf 133605092909203) (lf 3473723)) (node (lf 12013723795) (lf 12416622771) (lf 121510733439131) (lf 3342701)) (node (lf 85232590957988797898440714) (lf 12685058205) (lf 66528037642343) (lf 10469507100)) (node (lf 53330676293661) (lf 129207314800843) (lf 876603) (lf 14631157850))) (node (node (node (lf 13624500363) (lf 126458467762266) (lf 13624500363) (lf 13624500363)) (lf 12685025453) (lf 14564368595) (lf 3211591)) (node (lf 47830433718291) (lf 101717107859607) (lf 14832853205) (lf 3473785)) (node (lf 120409073868939) (lf 1876169) (lf 129758144512170) (lf 102265185058846)) (node (lf 1859747) (lf 14832738507) (lf 3227907) (lf 12214640694))) (node (node (node (lf 113809185431691) (lf 1876080) (lf 113809185431691) (lf 113809185431691)) (lf 62126769446957) (lf 119311441748119) (lf 3342675)) (node (lf 118208171548823) (lf 66524816023577) (lf 63229100089443) (lf 9664200720)) (node (lf 6936696433977169445004) (lf 127008023109831) (lf 1657386792259289136) (lf 12214255651)) (node (lf 10846928731713944436742) (lf 114363102445710) (lf 3277079) (lf 128655343566906))) (node (node (lf 7674638247921714299016) (lf 133603213615283) (lf 53332287332377) (lf 3539297)) (node (lf 7969714099905612644488) (lf 103366643826842) (lf 2007269) (lf 10201071640)) (node (lf 87971601760398) (lf 14564335817) (lf 66528306159701) (lf 15435874339)) (node (lf 12416524455) (lf 114912858284177) (lf 3260709) (lf 13825065027))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 15435874371) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 15637881001) (lf 63228026216531) (lf 3309863)) (node (lf 3422724115) (lf 133603213598867) (lf 119311441764505) (lf 3342691)) (node (lf 1269787) (lf 35738222026805) (lf 1612345848116068390) (lf 10201333784)) (node (lf 35736342749213) (lf 1663051) (lf 16443662517) (lf 1335408))) (node (node (node (lf 5033271307) (lf 14362083414) (lf 5033271307) (lf 5033271307)) (lf 8633913991695749628042) (lf 1089990970954113170) (lf 3440961)) (node (lf 7748434236364146507923) (lf 16443187381) (lf 120960977551514) (lf 3482023)) (node (lf 102814874558611) (lf 1441187618913452064) (lf 108807751456828358694338600) (lf 10469769244)) (node (lf 88521357631641) (lf 1053955576194228362) (lf 2007229) (lf 15704899690))) (node (node (node (lf 86321394720907) (lf 827488) (lf 86321394720907) (lf 86321394720907)) (lf 97318524510351) (lf 16443449557) (lf 3293515)) (node (lf 47830836371475) (lf 101167352037526) (lf 14832803997) (lf 3244411)) (node (lf 33537051025421) (lf 56630151028807) (lf 62129722712109) (lf 119857371365406)) (node (lf 1384611) (lf 15906611405) (lf 3350935) (lf 133053121708086))) (node (node (node (lf 113810124955787) (lf 128658296356966) (lf 113810124955787) (lf 113810124955787)) (lf 97318524493969) (lf 118761685827734) (lf 3539287)) (node (lf 118209782210711) (lf 1531963) (lf 1053968771944571042) (lf 9664462864)) (node (lf 8117414157133615890572) (lf 5436416071) (lf 64329148424243) (lf 1335360)) (node (lf 127005875364007) (lf 53331750412361) (lf 3244315) (lf 13825065024)))) (node (node (node (node (lf 10872832138) (lf 983107) (lf 10872832138) (lf 10872832138)) (lf 96218878664843) (lf 133605092925651) (lf 3309875)) (node (lf 3422773267) (lf 1482805) (lf 6241869907) (lf 3506535)) (node (lf 50029859676187) (lf 35738221912093) (lf 127008828350631) (lf 133051108442136)) (node (lf 35736342749201) (lf 99740291233316286277107722) (lf 1693419988130267192) (lf 1335416))) (node (node (node (lf 11476770955) (lf 128657222615126) (lf 11476770955) (lf 11476770955)) (lf 7315267629) (lf 7852433491) (lf 3547567)) (node (lf 117108257235091) (lf 31339772698647) (lf 53332555817045) (lf 3277173)) (node (lf 120409073885339) (lf 614467) (lf 7315742819) (lf 10469900316)) (node (lf 88521156264080) (lf 6241755211) (lf 16443613405) (lf 102266795671606))) (node (node (node (lf 918828891648401546) (lf 917600) (lf 918828891648401546) (lf 918828891648401546)) (lf 96768768688294) (lf 48934106587207) (lf 3440975)) (node (lf 47832447049751) (lf 35737953558569) (lf 53332555800609) (lf 83572547584016)) (node (lf 85835946946058649289785356) (lf 56630687883271) (lf 15906480301) (lf 126454441230366)) (node (lf 1482921) (lf 1504246261309063182) (lf 3547567) (lf 113262180548666))) (node (node (node (lf 927828394321764490) (lf 15704391786) (lf 927828394321764490) (lf 927828394321764490)) (lf 32439284441139) (lf 66526426882133) (lf 3318163)) (node (lf 963870386419851410) (lf 3959840795) (lf 827491) (lf 9664659472)) (node (lf 1288047087694594062) (lf 7047094345) (lf 134706483585203) (lf 14362001443)) (node (lf 1035927981531652258) (lf 62127843434513) (lf 3440927) (lf 827456)))) (node (node (node (node (lf 4764852231) (lf 13825253454) (lf 4764852231) (lf 4764852231)) (lf 129204227498123) (lf 133604958691475) (lf 3522871)) (node (lf 12013707411) (lf 3825639445) (lf 6107586587) (lf 3178861)) (node (lf 32437673615371) (lf 103916399599773) (lf 127558852591782) (lf 11678220316)) (node (lf 53328528777241) (lf 129207314784459) (lf 942171) (lf 1425475))) (node (node (node (lf 13624270987) (lf 14630518874) (lf 13624270987) (lf 13624270987)) (lf 12684992683) (lf 7852499029) (lf 3293509)) (node (lf 954862087519248530) (lf 1396146124410372118) (lf 53332555767837) (lf 3375481)) (node (lf 120407194820747) (lf 11953940565911115726914) (lf 130307900137643) (lf 10940039198)) (node (lf 1368227) (lf 7315628109) (lf 3162371) (lf 117659958689846))) (node (node (node (lf 43432789794823) (lf 15436914790) (lf 43432789794823) (lf 43432789794823)) (lf 96218677297294) (lf 1540279456911474710) (lf 3211601)) (node (lf 100615582834835) (lf 35737953542169) (lf 1585320401323032608) (lf 11678122000)) (node (lf 103914654638221) (lf 118211393167559) (lf 1657386792527921232) (lf 10604183582)) (node (lf 1876149) (lf 113813078204559) (lf 3522833) (lf 12483076154))) (node (node (node (lf 114910844690577) (lf 983152) (lf 114910844690577) (lf 114910844690577)) (lf 102816619602099) (lf 66526426882121) (lf 3473761)) (node (lf 84628054252200188107210760) (lf 103916399583387) (lf 1876195) (lf 11678187544)) (node (lf 720663361889681550) (lf 14564270279) (lf 134156727763122) (lf 786467)) (node (lf 7046832169) (lf 62128917192721) (lf 3178789) (lf 917568)))) (node (node (node (node (lf 92919001391241) (lf 13825343566) (lf 92919001391241) (lf 92919001391241)) (lf 129205167022219) (lf 133605361344659) (lf 3277117)) (node (lf 14161207443) (lf 12685058227) (lf 121510733373595) (lf 3285391)) (node (lf 87421711769747) (lf 12684992669) (lf 62129454243913) (lf 10469531676)) (node (lf 35736342700049) (lf 120410416439435) (lf 745531) (lf 1425504))) (node (node (node (lf 7453250302387237781643) (lf 128657491050586) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 15906250925) (lf 14832804051) (lf 3260743)) (node (lf 30238650343447) (lf 100617327796375) (lf 121510733455517) (lf 3506553)) (node (lf 6862900449933387776138) (lf 1745101) (lf 129758144315562) (lf 10603724830)) (node (lf 434211) (lf 15906480331) (lf 3285391) (lf 15369420854))) (node (node (node (lf 96217938927759) (lf 16241279077) (lf 96217938927759) (lf 96217938927759)) (lf 35737416572945) (lf 119311441649815) (lf 3359063)) (node (lf 118209782161559) (lf 101717107974297) (lf 106993846205060452603936802) (lf 9664225296)) (node (lf 8117288054694580748428) (lf 117661570236615) (lf 1990771) (lf 12215148598)) (node (lf 10847144904496058220550) (lf 113813011087502) (lf 3375385) (lf 12483166266))) (node (node (lf 7674638256168252850312) (lf 133602810945683) (lf 66526963769417) (lf 3162467)) (node (lf 7969822190145161576596) (lf 103366643761306) (lf 1892455) (lf 10201096216)) (node (lf 87421510402190) (lf 15638077641) (lf 66528306159669) (lf 15436374118)) (node (lf 11342766217) (lf 114912656949392) (lf 3309861) (lf 14362001475))))) (node (node (node (node (node (lf 1204363) (lf 15704342595) (lf 1204363) (lf 1204363)) (lf 15637749897) (lf 50033618214931) (lf 3326247)) (node (lf 5570207763) (lf 6863008549520194945170) (lf 119311441666201) (lf 3359079)) (node (lf 17044376608787) (lf 35738222026797) (lf 1612345298024710182) (lf 126454038577176)) (node (lf 53328528793629) (lf 50033081294923) (lf 1103514964915290292) (lf 16241279011))) (node (node (node (lf 1812062219) (lf 14362124374) (lf 1812062219) (lf 1812062219)) (lf 1417261) (lf 1744981) (lf 3473729)) (node (lf 10182981059645284720658) (lf 16443220149) (lf 990912328639266970) (lf 3506545)) (node (lf 120407060603027) (lf 1441187618913386528) (lf 128108608430249) (lf 15369207836)) (node (lf 88521357631633) (lf 1053962173263995018) (lf 1941725) (lf 1425520))) (node (node (node (lf 95118293082253) (lf 1876064) (lf 95118293082253) (lf 95118293082253)) (lf 97318524477583) (lf 16443482325) (lf 3342667)) (node (lf 47832446984211) (lf 100617260679318) (lf 14832738461) (lf 3342715)) (node (lf 51129237069837) (lf 56630687948871) (lf 13429720636300764741676) (lf 10603986974)) (node (lf 1417379) (lf 8707854109071898132620) (lf 3449251) (lf 12214796342))) (node (node (node (lf 113811198697611) (lf 15435956326) (lf 113811198697611) (lf 113811198697611)) (lf 97318457409704) (lf 118211594469526) (lf 3211609)) (node (lf 819742003801809042) (lf 4094124083) (lf 1089997568963535010) (lf 128652524994576)) (node (lf 1302559) (lf 5973286983) (lf 7718199347) (lf 1335363)) (node (lf 819750800968704162) (lf 62127843434569) (lf 3391773) (lf 14362001472)))) (node (node (node (node (lf 1006706695) (lf 117661569302606) (lf 1006706695) (lf 1006706695)) (lf 129204361732267) (lf 118211795902611) (lf 3359031)) (node (lf 5570256915) (lf 4094074931) (lf 6241869899) (lf 3539303)) (node (lf 50031738724379) (lf 11658617006051033448476) (lf 127558852821190) (lf 10201530392)) (node (lf 53328528793617) (lf 120410416455883) (lf 1693419988130136120) (lf 12215238710))) (node (node (node (lf 13624254603) (lf 14362214486) (lf 13624254603) (lf 13624254603)) (lf 7315365933) (lf 6241853525) (lf 3178821)) (node (lf 99516339658901) (lf 1396146674501828646) (lf 53332555817037) (lf 3309941)) (node (lf 102815008776339) (lf 680003) (lf 7315742795) (lf 133051376877596)) (node (lf 319523) (lf 6241787981) (lf 16443482301) (lf 12214337590))) (node (node (node (lf 1171471) (lf 16241279072) (lf 1171471) (lf 1171471)) (lf 792729753094504590) (lf 48934106488855) (lf 3457359)) (node (lf 47832446984199) (lf 35737953558553) (lf 53332287299617) (lf 85771570872336)) (node (lf 85837127663781805736280084) (lf 98530627489893313900199942) (lf 1067481769849749676) (lf 128653464518686)) (node (lf 1876137) (lf 1504246261309030414) (lf 3383707) (lf 117660227125306))) (node (node (node (lf 927837190414786698) (lf 133056611369066) (lf 927837190414786698) (lf 927837190414786698)) (lf 63225878470707) (lf 53332287348809) (lf 3375457)) (node (lf 1253401) (lf 11584825526706189451290) (lf 860261) (lf 85772107743256)) (node (lf 1288047087694561294) (lf 5436416009) (lf 133605898215603) (lf 14362632278)) (node (lf 1384489) (lf 62128917192781) (lf 3473695) (lf 1876032)))) (node (node (node (node (lf 2617434119) (lf 15369617486) (lf 2617434119) (lf 2617434119)) (lf 102816082649227) (lf 133605361377491) (lf 3359035)) (node (lf 14161191059) (lf 7852204085) (lf 12765561280206010400794) (lf 3244397)) (node (lf 50029859659787) (lf 12685107373) (lf 127008761233574) (lf 100066027552796)) (node (lf 35736342732817) (lf 120410282221707) (lf 942139) (lf 13825851470))) (node (node (node (lf 11476885643) (lf 14630559834) (lf 11476885643) (lf 11476885643)) (lf 11611234445) (lf 6241820693) (lf 3342661)) (node (lf 1237015) (lf 101717107957927) (lf 53332555702301) (lf 3424633)) (node (lf 120409073901723) (lf 1679561) (lf 129207851638955) (lf 11678236702)) (node (lf 1400995) (lf 100344827939109294114947084) (lf 3187075) (lf 119858981978166))) (node (node (node (lf 87420906365067) (lf 15704342629) (lf 87420906365067) (lf 87420906365067)) (lf 1450033) (lf 1540279456911376406) (lf 3162451)) (node (lf 118207768879251) (lf 66524816023605) (lf 1585320401054597152) (lf 100065222246416)) (node (lf 103914386137229) (lf 127007486189767) (lf 1657386792527921200) (lf 1425443)) (node (lf 1026919682631073954) (lf 114363102478534) (lf 3293461) (lf 15369453626))) (node (node (node (lf 6493974569610265067656) (lf 16241328242) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 133602945179827) (lf 66526426882073) (lf 3490145)) (node (lf 119309428072601) (lf 102816351084699) (lf 1908965) (lf 100065759117336)) (node (lf 87971601793174) (lf 15638012103) (lf 133605831098546) (lf 1335392)) (node (lf 7046897705) (lf 101553901283135817486237712) (lf 3195173) (lf 16241279040)))) (node (node (node (node (lf 110511187435657) (lf 133054732320846) (lf 110511187435657) (lf 110511187435657)) (lf 6862972516324592599178) (lf 1089990970954121427) (lf 3350935)) (node (lf 12013756563) (lf 12148170901) (lf 120410684874907) (lf 3375473)) (node (lf 87421711769739) (lf 851282596235411612) (lf 66528037642313) (lf 113260167282716)) (node (lf 53328528744465) (lf 129206509461643) (lf 1702423338423107642) (lf 1425509))) (node (node (node (lf 1155085) (lf 14630649946) (lf 1155085) (lf 1155085)) (lf 12684992653) (lf 16443416787) (lf 3293511)) (node (lf 47830836387863) (lf 828762948696850582) (lf 14832853197) (lf 3539321)) (node (lf 8043492070650799079562) (lf 125358554317000) (lf 129207784521898) (lf 10603749406)) (node (lf 434217) (lf 13758980237) (lf 3293443) (lf 126456051843126))) (node (node (node (lf 113810124972175) (lf 16242221170) (lf 113810124972175) (lf 113810124972175)) (lf 62126769446953) (lf 118211661586583) (lf 3424599)) (node (lf 100615985488019) (lf 101717107875993) (lf 106994141352965631956762658) (lf 113259361976336)) (node (lf 8117414157133615939732) (lf 126457663258823) (lf 7852679267) (lf 12482723875)) (node (lf 100617059377319) (lf 1712209) (lf 3424537) (lf 133053390143546))) (node (node (lf 7674638256168252833928) (lf 102816619585683) (lf 53332287234073) (lf 3228003)) (node (lf 7969822186296669536392) (lf 846779546229620890) (lf 57731273252903) (lf 113259898847256)) (node (lf 1318945) (lf 15638143177) (lf 66528305913909) (lf 15704342563)) (node (lf 15637749927) (lf 1728595) (lf 3326245) (lf 14630469699))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x151a43cc41708c1 0x9843c9487b89e2 0x151a43fc6d510fb 0x22062aa855b045a) (w 0x2202441c3e90795 0x1402440c55509e2 0x118a442c32b0662 0x20bc06e82c30ada)) (q (w 0x11a4238870b0f86 0x162c16482db05a2 0x15e443a87f50b1a 0x6bc0d98502910f) (w 0x222e1bd833e9113 0x22361ee83db0722 0x223e1ee837307b1 0x32448c3410a01))) (q (q (w 0xd5423088938836 0x22561cf8391067e 0x219c44bc87f0ab5 0x2266351868b0a02) (w 0x1e8a44dc50110d5 0x1a7c2e786870a02 0x213244ec87f0ab6 0x172435d889d110e)) (q (w 0x1b2c34348879132 0x141c44fc6211133 0x228e36585e89143 0x229e0b588a58c42) (w 0x1f640c881190652 0x162428d883b0e9a 0x21fc3d5851b1092 0xfe444388a98f4e)))) (q (q (q (w 0x86c10e83d907be 0x35c06d800d0066 0x136429e835b0682 0x118c05b85a30942) (w 0xcfc1c885390ad2 0x168427d858306aa 0xfe40d6488788d2 0x2cc1ec817902c6)) (q (w 0xcc01b802d01ce 0xfe445448ab800e 0xbec10f8237078e 0x22ac00680e10132) (w 0x146c42848a9816e 0x120438348ad9092 0xc9a458c51b115f 0xc24459c16b114a))) (q (q (w 0x1f8439881910232 0x22b445888430eaa 0x120438548b190fe 0x22c245ac875109a) (w 0xb41ec816307f2 0x340198037043a 0x22a407180e50166 0x22d405b83910a7a)) (q (w 0x22c608c816a9153 0x210c3aa87e10322 0x1ae019806a916f 0x1ac1ec83df1139) (w 0x22ac006489d916a 0xbea455c0e501c2 0x12c006821f0132 0xfe41ec83c70066))))) (q (q (q (q (w 0x14e426c88a9113a 0x12e1c8853d1156 0x18444ec3f907b1 0x16342e486ba9153) (w 0x140416888b98d16 0x22ee42488510f72 0xca4315c5cd0c55 0xb44130868f117b)) (q (w 0x1bdc36685010322 0x22fe24087070de2 0x230634486b90bd9 0x22ec45f889b116e) (w 0x21ac45788489137 0xca42e58628915f 0xb3c13088bb8be2 0x1c3c37688b70322))) (q (q (w 0x22b428d87c70eaa 0x38c45488af1136 0x12c10d8219001a 0x2dc44388b51156) (w 0x15a42b584630942 0xe4429e853909b2 0xd041ad8355067e 0x168c2d0857909f6)) (q (w 0x11a42c285830b4a 0x221e08282fa8097 0x189444dc6b90d6d 0x1a82457c58d1157) (w 0x156c45bc6b70d72 0x230e1cf800c917f 0x118420d85690a72 0x12e2d084690096)))) (q (q (q (w 0x5ac462c1190fa5 0x2643a382fb0312 0xe6c41a800d01c2 0x1222463c0b7073e) (w 0xf5c2b4846106f6 0x23262c185a10a72 0x17cc2c785cd0d7d 0x15e4006809b118e)) (q (w 0x143a463c39f05b6 0x224c23348cb89c6 0x12c38285a5118e 0x231e464839f10a2) (w 0x341c880330a79 0x121c44680d7067e 0xcfa466c46108ce 0xe4444a88cf890e))) (q (q (w 0x13ec46685690a72 0x1ad2466c5830b42 0x163c0b788d19146 0x235635c867291a7) (w 0x236626b88d78d6e 0x23760c888db8b1e 0x21d43e1875105a2 0x23860c884d691bf)) (q (w 0x1b4428d82610ab5 0x19cc35088e10e9a 0x239628d858a91c7 0x2334464839f1125) (w 0x15dc04d800c9127 0x23241cf889308ce 0x228c3374893919a 0x23a6470816f11cf)))))) (q (q (q (q (q (w 0x238c47080610e6d 0x239435b85c70ce6 0x210c2ce87e091c7 0x163a476c8e511d7) (w 0x23b443a87c305a2 0x5bc2f485cf0d6a 0x167439d48ed8322 0x23b647688ef8e8a)) (q (w 0x234a478c6cb0d69 0x1c1c3a681a105b6 0x38407188ed10d6 0x223405b804f001a) (w 0x14dc230846705f2 0x224c27185690ad6 0x2324463839f0736 0x16942bc84fb119a))) (q (q (w 0x19ba446c04b0b06 0x226435a48938d96 0x146c4728501118f 0x185e36586169193) (w 0x233641f859d0fb9 0x1f62469c8c911d5 0x23ce41d88ed8b3a 0xd6c1a088cd11a6)) (q (w 0x18d433685fc91a7 0x23de19a88f58386 0x14e426c857911a5 0xe442d184a10b42) (w 0x234e27d8355067e 0x1e9a47cc5c90d15 0x1e8c3d588fb9192 0xd042bc88d30432)))) (q (q (q (w 0x14e426c853d06b6 0x13ec1aa833f0722 0x7ec16148d38b42 0x75c10781e891fb) (w 0x23fe16382c303f6 0xe4429c856911a5 0x12c4468355067e 0x12e2c185a109f6)) (q (w 0x22360db81bb0a75 0xa14469c59d0f9d 0xa1c10c87989203 0x79c141800c9207) (w 0x143c0ff81d7041e 0x234a482c3570a2e 0x10842b680a105f6 0xe6c41185830b4a))) (q (q (w 0x1684446804b0a72 0x2426478860e920f 0x2404481828111a5 0xe6c41189070aee) (w 0x12c2c285390a76 0x1282469c5a1111a 0x86417c49018736 0x240e2ce87990f9e)) (q (w 0x241e2c688d102d5 0x208a45cc8b90a05 0x15a42b589011206 0x16942d1804b11a6) (w 0x14a2025c5a1111a 0xf5c1be88d383fe 0x240e1ad85170a1e 0xbec485c0370019))))) (q (q (q (q (w 0x106c2ce87db05f2 0x20b43c085a50aee 0xf7c471490d8096 0x11a41bd848901b6) (w 0x118423383dd07ae 0x1c2406e87c0921f 0x11a424082d108c6 0x244628d88e50b1a)) (q (w 0x12b43a7819109a5 0x1b9c19a805f08f2 0xf7c1fa83f107b2 0x16dc31786951102) (w 0x1a8428084e10cfa 0x173c2e386870ce6 0xea448886b50d6e 0x243c1a08355067e))) (q (q (w 0x15742bc890d0ada 0x215c403877f0b06 0x2194438851b1096 0x21b427d882d1206) (w 0x105c25048818096 0x168c440883d1207 0x32440c04b105a 0x128c1ce890d813e)) (q (w 0x244601a800c921f 0xf6c489c3b91115 0x1184233809b1222 0x245e2ce87da922b) (w 0xcfc1c9800d050a 0x243c41e891506aa 0x160c2d184fb0aee 0x2204025882d0f02)))) (q (q (q (w 0x24561c9800c921f 0x1e0448a4919867e 0x246e365869e922b 0xe448bc2fb122d) (w 0x15b441e8915074e 0x220448784170836 0x2206025882d0b4a 0x12242518337074d)) (q (w 0xd448880d70132 0x119c230891307b6 0x1d3c0d188e8921f 0x12241fc80db0dce) (w 0x13c1ef837b067e 0x2dc48783dd07ae 0xd6c230846708d2 0x20b444084e50ad2))) (q (q (w 0x13ec02587811096 0x1e92025c5830b46 0x22063e0851503ca 0x162c43282d10a32) (w 0x171c35b88e50b1e 0x23a60d184d70ce6 0x243e1fc83fb067d 0xf5c1ef88e90dce)) (q (w 0x70a488c57909f6 0x78c2fe81d7044e 0x1f0431a82c50b82 0xb4416b851f066a) (w 0x2dc43281f70592 0x23942c7858b0802 0x197435b845108ae 0x19bc33985cf0b8e))))))) (q (q (q (q (q (q (w 0xfe437381a309ae 0xf7c1b9833f0752 0x1e043bf857909f6 0xd042388857100e) (w 0xd5c1e3833e8b83 0x23940398865007e 0x171c2e486b70ba2 0x98426b86730cea)) (q (w 0xfe2bc84fb0346 0x174637380610f49 0xfe0278471007e 0x35448ac2830585) (w 0x247e1fa85d0923b 0x24442e083d9007e 0x168c2d084a1107a 0x11c443685850b06))) (q (q (w 0xfe025884b10e2 0xefc00680ab02c9 0x1c240d5833f0726 0xb6c373872b06ae) (w 0x163c1fa84b110ca 0x1ad426b84d311ca 0x1e042bc84fb0cde 0xb4448a87c082cb)) (q (w 0x143416345c18592 0x134a48ac2830aee 0x1adc2e38673091a 0xe4c00685c10b1e) (w 0x23244328357067e 0x18bc2db867d09c2 0x13ec1f883ef066a 0x1e043bf855d0af2)))) (q (q (q (w 0x24861a08857100e 0x21942e083571231 0x171c35b88e50b1e 0x2dc49084d70ce6) (w 0x197422884570802 0x15e427d81650b9e 0x1e042c185a50b46 0x212c438847110da)) (q (w 0x5961a0803f0096 0x1394006809f0aed 0xe741c7833f06ae 0xe400649198946) (w 0x1d3c3958179023a 0x5940bf81910336 0x13ec1ea8919107a 0x212c3c085830b46))) (q (q (w 0xb444404165807e 0x1adc472858f10ca 0x68c26b86730b8e 0xf7c1fd837d0dce) (w 0xd41c983db067e 0x2372440c57909f6 0x4c404c874f0b82 0xf7c1dc83a70946)) (q (w 0x247c47485d08b83 0x220400685c107b6 0x168c2bc803f02ca 0x11c443687810b06) (w 0xfe025884b10e2 0x107405089171079 0x59601f856d0b4a 0xf7c2e7866f09ad))))) (q (q (q (q (w 0x1d3c1ec865d0322 0xd0409a803108a2 0x341ce8911094a 0xfc1ff81650842) (w 0x21b4438884b08e2 0x112c2c185a30f02 0x223c1b0403f8096 0xcc271816587ba)) (q (w 0x17061cf853d0a72 0x17463d5821911d5 0x220622585c10019 0x10822e6c5cd0be5) (w 0x14e42bb88dd8736 0x2446359869691d3 0x17e60e185470bf2 0xcd42a389110c65))) (q (q (w 0x174e33c85d29223 0x239248bc21904a9 0x146c13083f5117e 0x246614082c2917f) (w 0x247e25085690a71 0x24862d185a10736 0xbe2491c10505f9 0x220402549258502)) (q (w 0x220601f85a1111a 0x5b419281490e29 0x18f42de85db01a2 0x134c195801906a2) (w 0x1e74238845108aa 0x17a432e86250ce6 0x1ad435b85cf0b8e 0x3ec0bf87ab0b1a)))) (q (q (q (w 0xb0c16482e301de 0x13c0f381630556 0x75c1ed820f046e 0xffc04e80970142) (w 0x7fc1be838106fe 0x143c28b85770a32 0xcfc1b18357120a 0x13f427185390722)) (q (w 0x168c1e4857909f6 0x22342c285830b4a 0x2042d0844b0b82 0x35414188fe81a3) (w 0x1e8c10c88ec846f 0xe0606889211076 0x8de38182370f6d 0x35404c82fb0df1))) (q (q (w 0x1e3a2e0c28311fe 0x16742e087ad0432 0x223449082370b4a 0xb4427d85850b42) (w 0x210a2e0c0d105b6 0x17042e845db8b3a 0xd041ee45c19242 0xf7c47188de8c7b)) (q (w 0x23ea46fc3dd07ae 0x136429b88df0682 0x264097857711fe 0xa1410c82fb0142) (w 0x16142d2857909f6 0x22c246fc5a1111a 0x1cb2458c191019a 0x2fc11b48e38612)))))) (q (q (q (q (q (w 0xc94175816b019a 0x8de2ce87450322 0x184476c34107b5 0xf7c246879108a2) (w 0x1cec0c888e109a6 0x8de11b87d10db2 0x12341ed834108a1 0x135c26983df11f7)) (q (w 0x5ec04c8178920b 0x17c482817f124f 0x1c8a482c7d10db2 0x5fc0d383250612) (w 0x1674371805f124e 0x233445f8237120a 0x1974312867311be 0x1adc2e785c70bd2))) (q (q (w 0x1744238858f0d6a 0x16142bc84fb0b82 0x34449085a1111a 0x4bc17d42378702) (w 0x16743e94381850a 0x241a2e0c5a50702 0x6143dc82d1019a 0x49404c872511fe)) (q (w 0x1f4c14282fb020a 0x20d42e087470b3a 0x8dc4268851115a 0x16142d2857909f6) (w 0x34449085a1111a 0x1cdc10c873a81a3 0x17c1fd83da846f 0x22fc1a086d90b83)))) (q (q (q (w 0x1f843ee84711192 0x1b8a2e8c7d30fb2 0x22fc1a0859d0b82 0x167441d45c19192) (w 0x176c23885c111bf 0x189419445c18af2 0x24162ce883e91ff 0x167441a45c18b82)) (q (w 0x15e42e885c1120f 0xbe42d0853b09b2 0x35416145c18b4a 0xf6c030879a8ba3) (w 0xd042ce86e307f6 0x11c446f88bf1192 0x95c47f45db8bb6 0x7a435b82510b8e))) (q (q (w 0xb0c16481fb0b1e 0x1f0c05b804f058e 0x11c4458816b02da 0x1f0a458c1190322) (w 0xb6c168870b0ba2 0x173c35a858f0592 0x1d4423888b10bd2 0x241c2ed8875107e)) (q (w 0x134c249816c8ba3 0xf6c2f48673009e 0xd042e785c707f6 0x232435a86b70db2) (w 0x11c40c8858b117e 0x1f443ee873b0a36 0x17443e987d90fc2 0xe4417c833f0b82))))) (q (q (q (q (w 0x14f426c84e30ad6 0x13ec44080d10a76 0x12c2c185a50af2 0xfc49085a1111a) (w 0x12e2ce87c8807f 0x23a42bb80a105f6 0x1706142804a81a3 0x1d942d280d1001a)) (q (w 0x14e41cf89210fd2 0x112c2c187f30b42 0x17042bb40d1807e 0x3443f3800d0836) (w 0x1d942d08539073e 0xfc3f989210fd2 0xf6c030879281a3 0x17061c8833f07f6))) (q (q (w 0x17062e0890f07ad 0x21f439e806904a5 0x135c2ad818f04ae 0x7642e086db07ea) (w 0x1a1c33986a10a06 0x1adc1a085cf0b8e 0x13ec47288c90d6a 0x170628d84d90af2)) (q (w 0x14f4006821d0095 0x1bec231889501ae 0x11a423884810fce 0x138c2b487f10b82) (w 0x1d9449087e901a2 0x1fac3f987f50ff2 0x160c2d084fb007e 0x16642cd87d0807f)))) (q (q (q (w 0x34609884a28097 0x12922e0c11902d9 0x173e1ce83dd0062 0x78c28a82050581) (w 0x176e28d88968ba3 0x17a60c8818d0dc9 0x1c0425881a50e41 0x135423884811046)) (q (w 0x156a43ec17f09ae 0x1a7c19484d70b12 0x322c4c6210cde 0x1822440c1b9050a) (w 0x3940be46098d82 0x225616882ae911b 0x225e1b9837b08c9 0x1554458c91b0d0d))) (q (q (w 0x94401a853c917f 0x62c05e816e91bf 0x1c7c1cd872a91d3 0x10ec48948ff8e46) (w 0x24860f285109227 0xc9c494c8a502dd 0x24b618c87c89257 0x1cdc3cc80db02ed)) (q (w 0x36406d87b4925f 0x1a40bc493182ee 0x24d63b7800c9267 0x24de3c780690f65) (w 0x1e3c3ae80630019 0x24ee33c86769273 0x24fe26a893d8c52 0x1942327c6a50c9d)))))))) (q (q (q (q (q (q (q (w 0x171c30846518cf2 0x184647384d48b8f 0x1f44093812b0019 0x1dcc00649418ec2) (w 0x4b409281290ee7 0x24fc19349419282 0x1d963b2800c927f 0x323bbc7770019)) (q (w 0x47408f87618ec2 0x25161ad83d69287 0x251e25f838f0949 0x2042467c485119d) (w 0x183a4a4c79b00d2 0x36c49a494b8d96 0x253e455858e929b 0xacc4a8c94b0c41))) (q (q (w 0x25562e5861292a7 0x197a4abc5f10566 0x256e2f689598d72 0x1b2c32e495d88ae) (w 0x17b24b0c6b512bf 0x255415a49638b8e 0x1d7400649558be2 0x25964ac864c8ebb)) (q (w 0x1f9c3da82d11065 0x25a60f282c692cf 0x1f1a4b5c4bf067d 0x25b63dc87b508e2) (w 0x17c24b7c95f0cdd 0xb4442845cb8b96 0x5e24b8c7b90fd6 0x9424b9c13300ca)))) (q (q (q (w 0x16f4305497580d2 0x75a2dec5fb04e6 0xcd23b7c8290ede 0x17142ff49778c5e) (w 0xa5447a45c58386 0xc412a4295866a 0xbe404f82b7001a 0x5e22ffc20b05fa)) (q (w 0x34c0bb48f580c6 0x15ca4bdc12f12f3 0x25fe27a897d89f6 0x260617d803705f1) (w 0x5f24c1c93d064d 0x85c3bb4985826e 0x106423149878f3a 0x262e03287649313))) (q (q (w 0x26360da81b9058d 0x4dc099812f0ee5 0x264610c824c931f 0x4cc4c9c06302f9) (w 0x262e4c587e4932b 0x5f24cbc2190a79 0x138c29d499980d2 0x267609881769337)) (q (w 0x192a4cfc1310019 0x268e33789a18d96 0x138c2bb49a5879e 0x26a61aa83da934f) (w 0x19824d5c64f0bdd 0x167441e49ad91f2 0x19324d7c04b0fb6 0xe7425049b18d72))))) (q (q (q (q (w 0x26d60f285149367 0xec4dbc1e504a9 0x19c1ed83d906c2 0x1f6418487289373) (w 0x1cbc18487de9377 0x26fe10b8254937b 0x5ba4e0c51b0a09 0x1d6400649c39176)) (q (w 0x26364c6800c938b 0x15c23b5c76b0019 0x9424e3c4f509f6 0x272e03389c9842e) (w 0x2736242840f08c5 0xb0a0f4c1b503d1 0x1a8a4e7c0d504fe 0x14f427449d18b92))) (q (q (w 0x11c43d549d38072 0x22dc2c849d58f32 0x6940bb49d78aaa 0xb824edc0db13b3) (w 0xe924eec1cb03a2 0x277e25184a90776 0x4740bb49e180d2 0x279635a859093c7)) (q (w 0xbea4f3c0e10019 0x16d24f4c29b0546 0x142fa89eb8d82 0x15ec2c749ed8386) (w 0x27c6240858e93df 0x16d62db85b50009 0x16422dbc1310eed 0x88a484c2b31212)))) (q (q (q (w 0xc0c19242238466 0xb3c168870e93e7 0x1e3c168879293eb 0x27e609b84a293ef) (w 0x27c24fdc03b0601 0x13d427349f185a6 0xe429f44e78376 0x8643ce49fd806e)) (q (w 0xe6c1ee49ff8a76 0xcc01a853e9403 0x281628d85909407 0x189a48dc91b0c95) (w 0x86412845c98b92 0x17262e486a2940f 0x25aa504c2d10e79 0x282e250896b8976))) (q (q (w 0x283609c84190951 0xac2507c09d02ed 0x128a508c32512a2 0xd544b54a138272) (w 0x8d411d8250942b 0x28660fc8250942f 0x3250dc2510f39 0x1b0432b4a1d81a6)) (q (w 0x190e36086428caf 0x27124cfc99f1085 0x27cc17d4a1f80d2 0x288643f87a693e7) (w 0x1fe2511c95f0d3d 0xdd41af4a2585a6 0x1192513c46708c6 0x105c2544a2986aa)))))) (q (q (q (q (q (w 0x28b635c86889457 0xf7247ec8fd03d1 0xc41ec4a2f86b6 0x28ce221833e9463) (w 0x28d61e0889708c6 0x192a51bc37508c5 0xeec25148f191e2 0x28ee098817c9473)) (q (w 0x119251ec1d104d1 0x72c17149139226 0x290623b858e947f 0x1a7a521c26b0601) (w 0x15e42c64a459296 0x292610d8254948f 0x2712525c3a10951 0x1a41ee4a4d8262))) (q (q (w 0x7a60fd81e8949f 0x27c47ec8fd058d 0x32528c0df02ee 0x1a842ad46f38de6) (w 0x144f5862e94a7 0x71400649eb866a 0x295602b8178838b 0xb1a52bc4d90ae5)) (q (w 0xa041804a598502 0x139627a84e494b7 0x860e78021067d 0x135a4c1c98309a5) (w 0x19e43534a5d87ea 0x298620b846294bf 0x298e25f83950949 0x1e6a532c4470ae1)))) (q (q (q (w 0x164c2ca87a51496 0x299e1cd83d69497 0x119a534c47309a5 0x25441944a37946e) (w 0x16f62de81c294d7 0x20fa536c2910ac6 0x165c2ce8873082e 0x5ac4ad845494df)) (q (w 0x29ce47384d294e3 0x128408284ab02d6 0x12a253ac4171456 0xa042bb4a399472) (w 0xdf41b9851494ef 0x128401c83a494f3 0x258c0b74a7b8946 0x15b42c34a7d8562))) (q (q (w 0x253c1924a7f8542 0x2a0609b82fa929f 0xfa41e689a309a1 0x2a164b784d69507) (w 0x10044f54a8788ae 0xec1d24a89880e 0x75a545c4a905fa 0x2a360f0800d041a)) (q (w 0x5b4547c8e709ad 0x2a4e085816a9523 0x146c24088d90b21 0x2a560d3892691b3) (w 0x15d254bc35b08cd 0x286412a4a99807e 0x28c601c8a309433 0x167454c82810f21))))) (q (q (q (q (w 0x152429c4a9b8b32 0xf6a54fc391153b 0x6a40bd4aa180be 0x19da552c05f1547) (w 0x29742ed8a5f94be 0x1e4c36a83f50346 0x287401c8164954f 0x17c0d48aa502f2)) (q (w 0x2aa61c7889c943b 0x5e2555c2810ae5 0x64439b805f0242 0x48c0bc4aad82fe) (w 0x2ac61358574955f 0x5ce02b81a902e5 0x2ace26b89a30795 0x2ac255ac4b10e29))) (q (q (w 0x2ac62c782b10af2 0xbf255bc2fb0f21 0x258c1584ab98606 0x197c46a84d29577) (w 0x5ac24a84548cbf 0x18b436585f30cba 0x3342f9c67b0cde 0x2a3e547816a91ab)) (q (w 0x5aa55ec3e90aa9 0x1c524aec0cd12ba 0x62c0ca8737023e 0x140428d87a6957f) (w 0x296a561c68d1583 0xf9426b4ac5843a 0x2b260c38714958f 0x2b2e34184e10a01)))) (q (q (q (w 0x1e42566c18b0de9 0xc6438a4acf8b3a 0x253a569c4b115a3 0xb7c1624ad58592) (w 0x2b6646a84d295af 0xcd256dca5f0aa9 0x3f437a46378c6e 0x5aa07ec0f102fe)) (q (w 0x2b26082812d1592 0x138c56ec5830ae1 0x2b8606e86f495bf 0x15d4571c281159d) (w 0x231c2c84ae58b06 0x1e8c3d3851b0a02 0x183e449860e95cf 0x2b9a449c06502f9))) (q (q (w 0x2ba616984670682 0x34073806507b9 0x1bd4574809b08ba 0x1e3c3ac8469090a) (w 0x160c2b884d90aea 0xd044fb8ae688bb 0x13c0b74ae988c2 0x15541ef84cf07b2)) (q (w 0x1a1c2f886cb0d3e 0x146c56185010cf2 0x1cdc3d185410f4e 0x2ba424086f501b6) (w 0x11842318341016e 0x160c2b884d908ba 0x11763cd8ae50f56 0x1e722f8c8bf0a01))))))) (q (q (q (q (q (q (w 0x2204567445d88ba 0x63c46a84d6917f 0x1cdc45f805b0daa 0x17c1fe48bf87be) (w 0x27543cc878f117e 0x160c19e857515c6 0x1e741b083d707ba 0x275a22ec79b08ba)) (q (w 0xb4c3d3851b07d2 0x2b8c37a85410f1e 0x12143ce85750f56 0x1e8c2308469088a) (w 0x23560bf8176917f 0x17c628d83e90be1 0x1e9a331c6790cc5 0x160c2b884d90be2))) (q (q (w 0x22024ebc541068e 0x275c3cc4ac3843a 0xd7c45f879d0f56 0x1e8c3cd845d0f2e) (w 0x117425d84a088bb 0xd7c04d88c288bb 0x2b7245fc46108c6 0x155222ec45d0a66)) (q (w 0x1e9c28d88e5116e 0x5fc0bc45338f46 0x18563168614916f 0x14ca4ebc3df07ad) (w 0x1342299c7a707d2 0x248a571c55514be 0x246c2aa49238606 0x1172572c3e91106)))) (q (q (q (w 0xd7c230445d95be 0x1b5402f873695d3 0x2bb61b083d695d7 0x63c26a88e702d9) (w 0x1cdc36a811907ea 0x13c006806500b6 0x2bbe3c8875907b2 0x1174578c549067d)) (q (w 0x2b0c10f445d8f42 0xfa45714af38066 0x2bde0c8873695eb 0xd1c2aa8a2308a1) (w 0x2dc07e4a2387d2 0x164422a84d70592 0x1a9435d86610cea 0x2bb41ef85550d46))) (q (q (w 0x1e644ea8a230f2e 0xcfc20684410876 0x1e9c3d5851b0a92 0x11741ff85410f42) (w 0x1e5a07ec79d0f46 0x275428d8a231186 0x15043ac87a70f56 0x10343cc841507fe)) (q (w 0x11743d083bd067e 0x3f63ce80fd0f46 0x18ba57cc0cd02d5 0x18be19a867d0d82) (w 0x160431a866d0d5d 0x146c2804afb866a 0x2bfe10082c495fb 0x2c06339895908a9))))) (q (q (q (q (w 0xcd2581c1e30a21 0x2b0c14346338c66 0x1e845784b0583c6 0x341cf835c960f) (w 0x8e4294853f0a1e 0x9dc0f34b098396 0x2c2e29481d70a22 0x7342718b050a21)) (q (w 0xf7c33784d0960b 0x2b0c32e8aef0d96 0x7fc28b834108a2 0x1e843ac8b0b160a) (w 0x2bbe271853f0f4e 0x1464586c35d0a1d 0x2c3e3cb83e915c6 0x150458788c315dd))) (q (q (w 0x27543cc87a707fe 0x1034584843f0ae6 0x138c22e8b07082a 0x2bbe3ac87a101fa) (w 0x574337817f09ad 0xdc01686cb07be 0x2bcc006865d07b2 0x7fc28b834108a2)) (q (w 0x230c271853f160a 0x1142461c4e31616 0x1a8c1a086a50cc2 0x14a40ff85550a2e) (w 0x1e5c1f48b0d0a32 0x2bbc25887151186 0x1e644ea85731612 0x1034220843f087a)))) (q (q (q (w 0x1e843ac8b07082a 0x138c22e83ff0a82 0x145a351c7a701fa 0x1292461c50f11a6) (w 0x14fc1e2841d1216 0x138c208833f077a 0x11743ac86a30f36 0xbea07ec7a101fa)) (q (w 0x3f43ce445d854e 0x14f410e8ace81fb 0x35c56687368d47 0x234e3ac800d13ce) (w 0x16fc28e866d1595 0x101c00880051512 0xf3c22884570716 0x1a34325865d1106))) (q (q (w 0x19dc33786790d96 0xe2e1f4834709a2 0x147622b896f09a1 0x15c231ac6350669) (w 0x2a6232ec57909b2 0x14f4567852b1586 0xcfc07e83910cef 0x123c441490b8f42)) (q (w 0x1ae4337864d09a2 0xfa434386890d96 0x294e1168a5293cf 0x1a5435b85470d72) (w 0x15e4360858b0a66 0x136427085710cfa 0x15743cf87570f2a 0xfa43d1851b0a56)))))) (q (q (q (q (q (w 0x279c28045338f4e 0x151e3d387a30a36 0x1a5633788e10f25 0x1a8a35bc21d0a79) (w 0x119c06b800d0732 0x122429985470682 0x242c3cb8ae908d2 0xea407e87590f3a)) (q (w 0x1a8e3d587a1067e 0x2a9a485c3951415 0x1e8c1c88aed07f2 0xd1c299854687f3) (w 0x1e8c4ea83f90f2e 0x1e6c3d587a70752 0x1e743d0890b0f32 0xcfc485879b0d46))) (q (q (w 0x8b448843f98f42 0x156c23e84790a67 0x1e5434f86950aaa 0x162a34ac51b0f3e) (w 0x27dc19246a391ae 0x6440d18aea9217 0x118c06b86f49513 0x32561c4690902)) (q (w 0x1cdc38a811f023a 0x5fc0c8819b125e 0x1352565c44b0eb2 0x2bae1e68acd9346) (w 0x2b443c84aed80a2 0x135a568c119021a 0x2ab438a49a5934a 0x2bbe09d84a8955b)))) (q (q (q (w 0x2392579c0cd0561 0x1e4a478c88311e2 0x2c4224490b9216 0x1b5455286f48163) (w 0x115c1fa80f1016e 0x19bc33084d109a6 0x1a1c34586cb0d4a 0x1e9c28d8ae70a02)) (q (w 0x64456c40f18f46 0x1e8c1a385468d0f 0x1a1c54d878e8a8f 0x2362343c7930f3a) (w 0x1bd41ef82db0342 0x17c50e834107b6 0x1d64343873701e2 0x1e7455387930f32))) (q (q (w 0x2b3a078c7a30f4e 0x3c425585b315a6 0x1e744ea85470f2e 0x1eac07e857109b2) (w 0xec1d140f18f32 0x3c22a3c53b0a72 0x1e8a078c3f90b06 0xb6c57046879582)) (q (w 0x19da345c79313ee 0x3f43ac8ae9117e 0xfe42c1857501e2 0x164445583248cef) (w 0xc0c16d81a10d4b 0x110c46785b30dea 0x1e4c28d867708d2 0x3c42c187a70f3a))))) (q (q (q (q (w 0xfe419e80fd0f42 0x2aca078c7a30f56 0xd1c1f487150336 0x1e4c1c2879702a6) (w 0x128425189010b66 0x3f43d384bb0892 0x1e643ce89d50f46 0x160c1fc80f10f36)) (q (w 0x26c4344415387f2 0x19de3d386871106 0x1e741c28797068e 0x15c4250890109b2) (w 0x1e640a984450886 0x1e6c3d583f90f46 0x2404574415381e2 0x128c1d0890c8d13))) (q (q (w 0x1d6457484430942 0xfe4078879b02a6 0x12ec48048bf8aea 0x3c43cd83f9117e) (w 0x11142238688917f 0x3c43cd8153117e 0xd1c44140f187f2 0xbc411a821e82a7)) (q (w 0x275428c858a87f3 0x1182344c7ab161a 0x2b7c07848bf86b6 0x13440b18ab4921b) (w 0x34561809f012a 0x1b2c33786b50d12 0x230c1a088830c96 0xfa43d087590f56)))) (q (q (q (w 0x15c42bc87970f4e 0x1e6c3ac857707f2 0xe541dd8391077e 0x1e843ce890d067e) (w 0x138c29c803b070a 0x3c607e80f11336 0x5b21fcc96108a1 0xd041e7464b80a2)) (q (w 0xc0401c83a28d13 0x6ec27246cb8a7a 0xa2e0dc828a89cb 0x7b20f3c1b503cd) (w 0x13ec2c341ed836a 0x13a60dd84e88b0f 0x87a144c1b90511 0x6dc110421f836e))) (q (q (w 0x7ae0da81ea8443 0x892143c1b9050d 0x13e42a74225836e 0x14a627b85288a9f) (w 0x88a3acc065143d 0x13ec53f4223836e 0x148e2778522921b 0xd4a2c0c4f30b01)) (q (w 0xcb41c643538656 0x14962778524871b 0x76a139c1b104e5 0xcbc20441db835e) (w 0x7760d781dc8813 0xd3a1a8c32b06a1 0x6cc26f434f8656 0x13760d984dc89bf))))))))) (q (q (q (q (q (q (q (q (w 0x2732270c1b309c1 0x18c52449b181ae 0x267e3c6899e939b 0x2a3250ec4f314d9) (w 0x6ec4e94a1f836e 0x17fe0e385fe93a7 0x122dfc5bf0009 0x16e400245c38b86)) (q (w 0x162dd80048b73 0x70a2ddc5f50385 0x17ec0e145f58bee 0x70e2fe81c28bef) (w 0xeda19ac6310669 0x1b142cf43b78c92 0x167e363859e8bf7 0xeda2f3c6c90bcd))) (q (q (w 0x1ae42ef43b78d92 0x178633c85e08bbf 0x178a2eac62d0ba9 0x1b0433e45e38c5a) (w 0x18b636086388bfb 0x16e2300c6c10c01 0x1b0c2fa45b98d86 0xcd636183348beb)) (q (w 0x12318c6b30cfd 0x1acc31940058d66 0x18e634e86808c67 0x175a2fbc69d0bed) (w 0x19b431f45d78cda 0x191633686448c7f 0x16fa324c66d0cb1 0x19b431a45bf8cda)))) (q (q (q (w 0x176630f85d88c6b 0x170a303c61f0c0d 0x6d400645c38c3e 0x7260e4800c836b) (w 0x320ddc1bb0019 0x6e400641b7836e 0x71e0e3800c8373 0x3230fc7670019)) (q (w 0x1df400646598e6a 0x19e63c4800c8cdb 0x3233ec7850019 0x1e34006467f8e26) (w 0x1a763c0800c8d03 0x75a006c6d30019 0x2c0eb40098012 0x75e19884de8017))) (q (q (w 0x138226ec33109b9 0x13b40eb44df8662 0x137627684dc83af 0x13a226fc4ed09bd) (w 0x10fc48644e189ea 0x1ace0d88a1c89d3 0x18d235cc03713a5 0x2392360c47508da)) (q (w 0x47c4e243f987f2 0x1b162cc879a8d87 0xc92363c0090371 0xdc11046c98612) (w 0xbec01b813e8da7 0xbec11a82208e27 0x17242ac47358602 0x16fc3064767864e))))) (q (q (q (q (w 0x1df61cb84a48c1b 0x1e062c7896108a9 0x29923c2c10d15f1 0x10fc2bb4789887a) (w 0x26ac0b6478d8ae6 0x1cda4b0c3d1121b 0x48417d49d382da 0x29261a088c2943b)) (q (w 0x1e92532c0df0375 0x28c2104a6d8b32 0x2a362bc8aaa94ff 0x2a6e004800b1389) (w 0x1464552c1d90a29 0xf3255ac341154f 0x1441f6890d921a 0x2b661ff84549583))) (q (q (w 0x1e6a56fc0e31389 0x3043c04ae18b2a 0x2b9e07287368f03 0xf2a582c8a50649) (w 0x14e248dc5551236 0x5ac39b4b078a82 0x2c2e46187a29613 0x1e02586c0b708c9)) (q (w 0x1a44291478185a6 0xd44e245238bea 0x2c4609b84a4961f 0x13c4764b138e6e) (w 0x2c5604c89c491db 0x1e841a083471615 0x26401c89c49617 0x2c5e23184a10946)))) (q (q (q (w 0x28c44e24b198816 0x2c7636086829637 0x5da58fc0b702f5 0x4d45264b21816e) (w 0x2c8e08284a2949b 0x2c961ff83850941 0x156a593c10515f1 0x2a6a594c3290b92)) (q (w 0x66c4c14a9b8f42 0x2cb610e89c49657 0x3c420d80fd1336 0x2cc600a8352965f) (w 0x2cce1f483cd1106 0xcfa59ac1d90a21 0x194a59bc4c5098e 0x10340584b398c56))) (q (q (w 0x68419240b18b06 0x2b2e56586f49677 0x2b2a59ecac31389 0x2cc41e54acb8342) (w 0x2b2c3c94b31879a 0x2cfe27185389597 0x220a5a0c35908c9 0x151c1c283371492)) (q (w 0x2d0e1e484e30a72 0x2d162c882970b01 0x2d1e2c1840d0ae1 0x15ca5a2cb450b15) (w 0x2d2e13b8b498b0a 0x2d361d783ad0795 0xf2c01480110b85 0x22c2044011879e)))))) (q (q (q (q (q (w 0x196a5a7c45108ae 0x115c04584090022 0xef41d2408b88a2 0x2d4e1d084a496a3) (w 0x10440784b558256 0x27125abc7a1067e 0x12940bb8035013a 0x1e4a5acc1790946)) (q (w 0x19ac25c4b5b8336 0xa41c644b98c66 0x2c22319c3cf0796 0x14ca335c0b701b6) (w 0x146c2aa855b076a 0x1e7c29587a70a67 0x2c5a5aec7ab0f2a 0x17143494b17882e))) (q (q (w 0xcc03c86d48d27 0x27141f5817f005a 0xde41b984d109a6 0x14fc4ac80fd0ce6) (w 0x107424c8451167e 0xb61a084e307fe 0x1e6192893d09a5 0xd64465837f08c1)) (q (w 0x8c2da4b5f81e2 0x2d8e1ac896a96c3 0x27125b2c12b1455 0x128c1d08b678272) (w 0x2dae2558b698942 0x292a5b6c9cf1389 0x292e2cb87910276 0x2dbe2c782c916d9)))) (q (q (q (w 0x127417d827f1389 0x2dce5b384a896e3 0x165c3c885ab16e2 0x2a9444a4b719496) (w 0x163c2c885630a32 0x2dc4552c78f13ee 0x19ec30a879316d2 0x2dac26886731136)) (q (w 0x1e9c1f485970f22 0x2dca5b8c5930f4a 0x2dc41a08883070a 0x134433789a11496) (w 0xfa42cb879116d6 0x2dc62c987a50f4e 0x5fc39b813702ed 0x115426b88e1016e))) (q (q (w 0x1af44af8b739276 0x8d454d4b758d6a 0xbec18085d10546 0x271405080a3139e) (w 0x198e3318b7296ef 0x1e4a5b9c13b16a5 0x169c29e4aa5954a 0xe845bdcb7316f3)) (q (w 0x2a945bb8b7d843a 0x1e442c987a50f56 0x2c4a5bbc7a90b2e 0x134447083850956) (w 0x256432786731106 0x2ddc1a084510cc2 0xffc5ba86630c26 0x27543d383e916e2))))) (q (q (q (q (w 0x1e443c987ab0f32 0xeda331c7a90b2e 0x16d425b83890086 0x18d41a480bb061e) (w 0x70c22884550c3a 0x158428f85bb0bee 0xa64114825f0aa2 0xca42c7859113de)) (q (w 0x18ac4af889b064a 0x19ec33786710ce6 0x1bd40d082db09ae 0x1e9c1f487930cc6) (w 0x1eac3ab87950f3e 0x1ea42cb89d50f32 0x11442b088e48087 0x19bc339895f1136))) (q (q (w 0x157c47c86868177 0xffc22883f90cc2 0xfa405d84d116d6 0x10c3d183470f4e) (w 0x1e444ea87990f56 0x1ea42c987a50b2e 0x4ec1d084a68087 0xede00886468177)) (q (w 0x129402783850799 0x33439b813702fa 0x2b2439b4551816e 0x11541ff84a3026e) (w 0x17344d0895f0aa2 0x232a2a8c67b0cde 0xa0c4e246638a32 0x15541a086628ce3)))) (q (q (q (w 0x19d44af89d108a2 0x2ec44046638cde 0xa1a05dc4e30aee 0xa8404f83a10ce2) (w 0x15dc25184a10ae2 0x29345a9467189c6 0xe844e24ac9938a 0x23843318541167e)) (q (w 0x27543cc8ac90e6e 0x2b2620e83ff0f4e 0x19c2589c41d1389 0x2ea338c7931592) (w 0xfa43388b731626 0x144205dc0430f4e 0x15c2338c51706ee 0x1e9a564c4e30b46))) (q (q (w 0x232c2a0851915ea 0x2b2424c802d167e 0x27543cc80bb0956 0x4ec5b3402d8086) (w 0x1e942cd87910946 0x27ec25240bb805a 0x27ee14089c50276 0x129402b83a90749)) (q (w 0x4dc0bc86d50972 0x5fc0cd81a3086a 0x135c268851f0e6e 0x15442c8858f11c2) (w 0x2dd44fd878f13ee 0x1e7c3d3879307d2 0x1e643d583c90f2a 0x166c3c8848b13aa))))))) (q (q (q (q (q (q (w 0x10741ff802d0f4a 0x2be205dc0430176 0x4dc39b818714e6 0xa043c78a8b020a) (w 0xf242d185ab0aea 0x1e4402189d50f32 0x1c5425f84ab0b36 0xb43d280bb0986)) (q (w 0x15d42d782fa8aa3 0x2a2e2d582fa94e7 0x2c042694af58502 0x27dc51083289603) (w 0x5dc0bf81a90f26 0x30406686f50e6e 0x18ac4af8455016e 0xfa4268867b0cde))) (q (q (w 0x126c57a878f0f4e 0x2ec255855107fe 0xb43d2859b0f22 0x10c4ea87990f56) (w 0x19dc32e88f0805b 0x1e8c25083850f4e 0x10c01687a3068e 0x2ee3d5879913aa)) (q (w 0x22c228842d11c9 0x19cc4d0895f1136 0xd1c1f484d10cde 0x197609682fa8aa3) (w 0x1e9a478c3091655 0x2ec57ac4ab0aa2 0x10c2ae802d0f46 0x1eac3cc89d50916)))) (q (q (q (w 0x1e9a05dc7950eae 0x2cae252838502a6 0x2d3434186450c65 0x1a1c1f4855109be) (w 0x122c3ab87950f4e 0x198447c864f0aba 0x1e8c1a383ff08a2 0x19843278b2a8aa3)) (q (w 0x191409d89c48c8b 0x10742a8859b0f22 0x1e8c1a383ff08a2 0x275405d80430f56) (w 0x1e8c57a8799005a 0x122c021855d005a 0x1e643d587570f2a 0x16842a3402d93aa))) (q (q (w 0x3c419b84e30ae2 0x134446b8b448087 0x2ee2ca848d0802 0x19cc2d98ad309a1) (w 0x288c4ac85790a82 0x1aac05d845107f2 0x279c28084df0bfa 0x10c3d183470a36)) (q (w 0x1e441e487a707d2 0x1e942ca87a90b3a 0x1342021c79b0b32 0x193c33983cb091e) (w 0x2ee228866112b2 0x10842d080a30ae5 0x2c2c19b83390a8e 0x16543d483c909c6))))) (q (q (q (q (w 0xfa405d85990f4a 0x1eac02183ff0f4e 0x1e644ea802d0f36 0x10041a387a28803) (w 0xffc3d383e90176 0x27543cc87ab0086 0x15c2021c02d0f36 0x10062718b430b5a)) (q (w 0x1e8c1c5838702a5 0x134433789a10802 0x1e7c3d087a707d2 0x27543cc87570f2a) (w 0x16643d285950f52 0x10c255802d0f36 0x2cfc1dd85468717 0x1504331440189c6))) (q (q (w 0x2ec1a387a30802 0xffc3d383e909a2 0x27543cc83c90716 0x16643d285950f52) (w 0x10c255802d0f36 0xd0405b8466805b 0x1cdc0c38ab3151e 0x4b409b83850e2a)) (q (w 0x10e25184a1020a 0x271205dc60103b5 0x2d9c251438b8832 0xbf414e82888aa3) (w 0xe2c5b446458602 0x164c3c887a516e6 0xe2e01687a90b2e 0x3c41ba8b1508cd)))) (q (q (q (w 0x1e9a331c59b0f4a 0x2c5c234804307d2 0xe43318791082e 0x105c58b84a30942) (w 0x2d12021c02d0716 0x1a6c358887b0666 0x8b40f982970b8a 0x226c2ad88e50b22)) (q (w 0x2b8c33a867313a2 0x5aa116c51b09a2 0x42c0c3838b8c22 0x1bd405b80db0e6e) (w 0x8b4234848108c6 0x1e8c38a87a707d2 0x1e9420b8ac90986 0x1e7c2cb859b0f52))) (q (q (w 0x2a92331c4ab0eae 0x50c3d18a8f15ce 0x1bd419280f311b2 0x1e4c24380b70d16) (w 0xfa4565846108ce 0x157c472469b8f4e 0xd041ac86870f46 0x185444c889b0d36)) (q (w 0x19bc339862b0bc6 0x1e9c1f484d10cf6 0x14f234dca4b167a 0x164c3d285a7165a) (w 0x1a6c20c84990f52 0x1ea44b584c30e2a 0x198c3c884ab0f42 0x1a6e3d5802d0086)))))) (q (q (q (q (q (w 0xa043c782d30561 0x168c2ba49e784d6 0x19ec30a89e71497 0x121c05b84d10dea) (w 0x12ac230846708d2 0x14b433b49e787d2 0x1e7c1168ae30a5e 0x1e8c28d83e90eae)) (q (w 0x14b43d24aa58f4e 0xe141d086771236 0x2b0c4e2813b1456 0xd643d1851b154a) (w 0xfa44b589e70682 0x1a6c2ae84170f4e 0x10c25586630f22 0x10e01687ab0f42))) (q (q (w 0x1a84357889b1689 0x12bc25685330c6a 0x18ba331c51b045a 0x17c448d84df070e) (w 0x19da34dc3e90a36 0x151c29e84d9070a 0xd0410e869b0a82 0x11e45618461138a)) (q (w 0x1e9c1f4866308d2 0x2d7c19b83630f46 0x1d5c3ca879f01e2 0x1ea43d2879b0792) (w 0x27141cc86b68cef 0x21ec5168a528733 0xe6419f46b78d0e 0x106c20687a101fa)))) (q (q (q (w 0x1e943d5802d0cee 0x1e442ca87a90b32 0xe66021879b0b3a 0x246e2c2827b0ae5) (w 0x151c293854b1536 0xcdc27183591196 0x124c266866a8a4f 0x11418c8160899b)) (q (w 0x63c38a86d50252 0x133426a817f16b6 0x1aa435385cd1276 0x16743c885410aaa) (w 0x151a266c0db0e6e 0x1334365c6cb0ade 0x1e4423289c5043a 0x106c2cc87a50b3a))) (q (q (w 0x11a43cd85950f52 0x1b2a266c4810dea 0x1a6c4e28541043a 0x198c23c84cd0682) (w 0xd8c29387a30a36 0x1e9c1f48399066e 0x1e543cf86770836 0xb43d583c90eae)) (q (w 0x16543d4859d0f22 0x10c3cd85990f4a 0x61c451866a8733 0x36c39b8695021a) (w 0x120438a84650dea 0x8b41d484c708d2 0x2cbc20687a3067e 0x1d5c3cf87a101e2))))) (q (q (q (q (w 0x12ac3d487a50f56 0x4a417e44cd8f4e 0x271433bc21d0cc7 0x8b423484610836) (w 0x149c26487a30632 0x1e7c26683370672 0x12ac3cd87ab0eae 0x13363d487a50f4e)) (q (w 0x1a0c34c84df0d6d 0x11e41d4869b0c6a 0x2a9419f851b08fa 0x3c4597840d0f46) (w 0x1eac3ca879f0f42 0x16643d2859d0f22 0x1e9c1f485950f52 0x1a6618c86768d2b))) (q (q (w 0x1a644e2841b1585 0xce429384c9154a 0x13341a08695066e 0x1eac1e487a707d2) (w 0x16643d2859d0f22 0x10c3cd85950f52 0xb61cc84ab005a 0x143a021c09f0585)) (q (w 0x10821ccc5190682 0x1142266c3a3000e 0x2602293c95f07fe 0xa0416046958502) (w 0x40c04980b48d37 0xb43ce40938202 0x2d60918714805b 0x12f626084bd067d)))) (q (q (q (w 0x1bd402b819f0da9 0x5dc497817911a6 0x13060bf87990e6e 0x1ade319864312ed) (w 0x1b2e09181a716b1 0xa2a497c1e70a21 0x279e16382c50536 0x1a22529c2c90651)) (q (w 0x2a6e0be8465009e 0x222a552cb2315f1 0x128a445c4430782 0xe5454e4ac3824e) (w 0x2b2630181dc953b 0xbe417e809f0511 0x2b9e28c850e95a7 0xb1a57ac385160d))) (q (q (w 0x2c2e0718b0784fe 0x2c2605b80e51611 0x135258ac41d0aed 0x2f40b54b2394be) (w 0xf141de84a09657 0x2cbe1e0833e965b 0x137a59ec28105f5 0x4b40bc462f8c5e)) (q (w 0x66c0c887150e6e 0x29fc2b94b4382fe 0x17f42dd4a7f8ae2 0x2d42604b4d89be) (w 0x2d60c581950e6e 0x5ea5acc35b0a1d 0x1b5455f805f11a6 0x62c0cf87370982)))))))) (q (q (q (q (q (q (q (w 0x10ec48044c182fe 0x130622584c0957f 0x2d9e027875913a5 0x12a40828a4d13a5) (w 0xd04027845107fe 0x87a4e9c3d707b2 0x16c4e24a4d8472 0x1ae3ac806a96d3)) (q (w 0x2dae223843f1201 0xd6c4a28b0f07b5 0x2dc604d82fa961f 0x1b5454a86c302f1) (w 0x6440d187150e6e 0x1b0e0bf8a890336 0x2d9a544ca891685 0x297c2ac4b43820a))) (q (q (w 0x2dde25e84a496eb 0x1154228801906a1 0x2c3c04e846496ff 0x1192587c8bf06b6) (w 0xcc1ec48d391a6 0x2e0e1cf853f1703 0x16ca55fc443157d 0x2e0c4e24b8589d2)) (q (w 0x2b8657087a8970f 0x240425284191685 0x2740354b898736 0x225c1fd88bf0a7a) (w 0x2e244b5888b0b4e 0x2b2c26a867b0b9a 0x25141ef8a2f0f42 0x1e7401687970736)))) (q (q (q (w 0x28344e2406b95c2 0x14fc11c8b83043e 0x2c8a5c4c39b0a72 0x1e9c28d85551596) (w 0x2e241ef85410f46 0xe6c03584e70a72 0x1e5c3d5879d15c2 0x28458d406b805a)) (q (w 0xe6c48084a51637 0xf5c1ab896b1713 0x1e842ca879b0736 0x2e2e01687970f52) (w 0x2842288b670c79 0x240425283ff020a 0x2db437a463d8736 0xb244fb82db0f22))) (q (q (w 0x21fc019832911e2 0x223c1fd87150a7a 0x18f44b584c30b4e 0x18ac3d087930d86) (w 0x1e6c1cd867b0b9a 0x1344337895f0b2a 0x1e9c016879707be 0x1b0e3cc87a91716)) (q (w 0xe6c29c85a71711 0x1e9c28d8ae291e3 0x14e42a088f107be 0x139c2ca879b0736) (w 0x1ac4ea86c30f46 0x1ea43ce802d0f2e 0x38c54b406b8f56 0xcfc4e281e70816))))) (q (q (q (q (w 0x25141bf838f073a 0x1b0e0ff87a1161e 0x134a052c0ad0149 0x233c46940ad91ae) (w 0x1e841eb838f073a 0x2d622580b50dea 0x1e9231dc3350c75 0x1ea403588d38b26)) (q (w 0x235e19c84c880d7 0x23c612d825f0b89 0x2c3e39b810502d9 0x3c25b6c0cd02dd) (w 0x105419f4b8b86aa 0x1e841ab89c501e2 0x2bde57b879281e3 0x29d25c6c3bb1465))) (q (q (w 0x1bd41ce87370982 0x1e5c06e8adf01ca 0x134253ac0b7005a 0x2e1a56fc0b507be) (w 0x232c461841b06fa 0xd6c3d084e316be 0x2b2e56584d296bf 0x185444d89f71561)) (q (w 0x2ac63c7867b0ce6 0x29d45588adf09a5 0x1e6c20b8a97016e 0xd6c5af87a50b32) (w 0x1e5c03587ab0f3a 0x29242284a75805a 0x15c453f83ff0672 0x1e84337895f007e)))) (q (q (q (w 0x122c3cc802d0f2e 0x230a524c4e30a56 0x1e8419c833d01e2 0xfc53f40f189c6) (w 0x13441ef8b8301e2 0x1e5c29584e31492 0x2926536848b005a 0xd5c465837d07ad)) (q (w 0x138c1cd8a9d16ae 0x41409c8b669563 0x128c4408a7295bf 0x2b7c589859b0f22) (w 0x17344e983db073a 0x1e4c544895f0cf6 0x1e94337859b0f22 0x274e01687971562))) (q (q (w 0x2c4e1ee8adf0951 0x27dc44a8aa70b21 0x1e4c13582810f1e 0xb6c5b786f4954f) (w 0x15d42bc858f13ee 0xb43cb8b13073a 0x51438a4b138f26 0x21fc26180731306)) (q (w 0x2da45b384a50daa 0x2a241ee804f15be 0x27dc19441458f26 0xe744e24adf90fe) (w 0x2c4c20e814516af 0x17344e983df154e 0x226c33d86150baa 0x1e443c98a890ce6)))))) (q (q (q (q (q (w 0x1e5c55887a50b36 0x26cc2a84145805a 0xd5c228896b07fe 0x166c3c881450682) (w 0x1e943d0866f12be 0x51601687971562 0x61c38a84c31585 0x2da402f841d0e6e)) (q (w 0x15d404f84a28aa3 0xcfc4e285830822 0xd5c1ce838f12d6 0x1b542a883db07b2) (w 0x134c26883df07ea 0x1e64524879b028a 0xb43cb87a114ea 0x1ac3d587a70f3a))) (q (q (w 0x27dc3458918828b 0x16742c887910592 0x2b2c345c6731136 0x29263d387a30a36) (w 0xe6c1a089d70459 0x136427286870a56 0x226c47285790ae2 0x1e7c33786731132)) (q (w 0x1e8c3d3855d0eae 0x2c5c1c788ce8d0f 0xd542a8896b07b2 0xfd437a80b50daa) (w 0x134c26884c107be 0x105c3d387a10d0e 0xb43cb8a490f36 0x2a6405b8ad8816b)))) (q (q (q (w 0xb244fb82810586 0x16642ce85910f22 0x19bc339895f1136 0x2ab2260c02d0f2e) (w 0x2b3c4ebc7930336 0x13441fa86d51493 0xb43cb84c109a6 0x1e643d387a30a36)) (q (w 0xab405d4a75816a 0x15140f985030b76 0x8b42aa855b0a5a 0x2ee28d87570f3e) (w 0xfd41ed8b690da9 0xd041a680bb07be 0x164422a8451052e 0x226c1ff841d11ca))) (q (q (w 0x1a1c4af889913a2 0x1e5c33786750ce6 0x1e8c28d855d005a 0x166c3d240bb8f4e) (w 0x275c1ec87910736 0xf7c1fa86d50aa2 0x1e5c05d84d309a2 0x2d43cc87a7005a)) (q (w 0x1eac0a28a750f36 0xf6205ac06b0f3a 0x2da44e280bb873e 0x106c0718462828b) (w 0xfd40a286d4845b 0x2e2c230429787be 0x5161fd8144855b 0xd3620e81390951))))) (q (q (q (q (w 0x1e6c2a2cb5f14d9 0x11a44ea835b10f2 0x22722a8c02d0f2e 0x2da419f86878722) (w 0x2c8a0a2c7a1028a 0x51436a85db0346 0x103420d82970f26 0x5160168797055a)) (q (w 0xa5e281801b069d 0x1e8443c8a15162d 0x1e8c0a287a50d8a 0x11a43d589d50aa2) (w 0xb43cb87a7016a 0x118a035c06b0f3a 0x22f433d40b58836 0xf7401c8178828b))) (q (q (w 0x154614e8286855b 0x15d22edca3102f1 0xa1418046c58af2 0x2276181890a8eaf) (w 0x2ada45ec6350d5d 0x242e0828ad10232 0x275e2aa8a5f09ad 0x18f250ac47109ad)) (q (w 0x19ec33785cd12be 0x2e241ef879d09ae 0xb43cb806b0956 0x29d620e8ac28c7b) (w 0x1e443c7827f1215 0x17060b685c111d2 0xd6c232809d117d 0x28404c8a969217)))) (q (q (q (w 0x2ac0d5815e9513 0x17040b686f515a2 0x1706027805f0e6e 0x2ab6265847d0a65) (w 0x2ade287837f1185 0x1702351c6a309ad 0x13c5b4805f161e 0xf7401889c48b83)) (q (w 0xe6c20c84a51587 0xd6c03584ab1202 0x79a565c02d0f2e 0x128c54b81051612) (w 0x251c5a183dc959f 0x102c20c833f071e 0x2b3e1ad87a1159e 0xcfc1c78ac3128d))) (q (q (w 0x135c2348b191216 0xdf456788a30cde 0x145c36181ff07be 0xd6c56584e116b2) (w 0x1ac255879d0f42 0x1b0e016879715c2 0x2b843ce89d50c79 0x1ea446986c30f32)) (q (w 0x135c2a08ada8d87 0x2e241cd83df0a72 0x1eac3d3851b11a6 0x12ac3ce802d0f2e) (w 0x1e8c2738ae100d6 0xcfa561c7a90d86 0x17343354acb8786 0xcfc3548105112e))))))) (q (q (q (q (w 0xe6c54e8b5d094a 0x1e5c25587a11712 0x2c6437a88d3005a 0x1eac4ea847d0902) (w 0x1e8c57087a90956 0x132c23486c309ce 0x1ac561842f0f3a 0x226414b8500885f)) (q (w 0x11c455684df0d3e 0x1e5a14bc51b08fa 0x1e6c217802d0a8a 0x3f41cf8b3e8997) (w 0xfc53f833901e2 0x132c536852b09c6 0x1e6c217802d0f2e 0xf6c26f889081e3))) (q (q (w 0x173444c85c10b32 0x1abc5a286bf0d6a 0x1b544bb86350bfa 0x135c52e83df07e2) (w 0x1e5c3ca879f0d16 0x10bc2ae84ab005a 0x12c438a84ad095e 0x146c3ce806b0f36)) (q (w 0x1eac3d380f10f46 0x18b42cc829681fb 0x12bc23e89770bfa 0x170447d4297895a) (w 0x1afc35a85cd12be 0x1b5431a86af168a 0x135c52e83df07e2 0xa5c07e87990982)))) (q (q (w 0x1e9c07887a30a36 0x12b425887150f56 0x1e543cf879b095e 0x12ac3ce802d0f2e) (w 0x3c6217855d00d6 0x271207eca891389 0x13062bb8297813e 0x128c48080fd09ca)) (w 0x1ac25584171366 0xb43cb80f1085e 0x1fb 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14647012050793696149510),(4,1026919682631073931),(5,1026919682631073939),(6,80274013634576),(8,8296332496021207130562548075782162),(16,954875282531164297),(22,1425487),(31,134706483552362),(33,828762947153215635),(37,14631256171),(53,1425500),(60,29319845722916825407619104),(69,3813882065134267505692918882532686877061300258),(73,534854176828936409132123234440),(82,64383048328715367900954771),(86,1697910392007360544),(88,73450361081876885873598617),(90,1094493471136465043),(93,1058460275534053515),(104,990912328638914707),(120,14631157792),(126,14429831200),(162,1589806406348177440),(169,100949475365906288218857546),(178,1035945575932575886),(185,5866758253904959512715),(218,11208376458),(219,11476811914),(220,12013682826),(221,15234908298),(225,14905419600110310195234),(226,11342594186),(227,11611029642),(228,12147900554),(235,194621209362531),(237,1324087979945549830),(238,1324114368224616454),(243,100067236446375),(244,126456253759655),(245,126456052383911),(246,126456052433063),(271,837765199746654346),(272,1053937981860438154),(273,1053944579265749130),(274,1053944579064422538),(278,1094493471136735379),(283,1058439931279917086),(313,11289920815357093109778),(323,837769598330101906),(324,1089971177462849682),(325,1089973376486105234),(330,16617053857906804222971012032785301525),(331,98417968898186),(342,7637843847213575422091),(410,14499591248083033849922),(422,1094495119531794579),(423,12027664488512367419398),(424,12027736546106405347334),(425,12027736550504451858438),(448,1094478076094701715),(453,29319845686869884500394006),(454,12175328519691929477130),(460,127008760471623),(475,6775144348107096136484854834585618),(508,299616552525258930575983132742),(512,73450951463264434129682638),(516,12470512453668838203410),(535,16241770528),(558,1103484725191131290),(604,247616118703174372530829410332),(606,1026942225773822109),(608,8966135548799026946186),(614,65894353330339971014951115),(622,194620672491619),(623,194621209395299),(624,16242262243),(626,15705358563),(627,16242229475),(628,16443400371),(654,29319845722928921377816598),(657,2271889873848535090615370251567138),(658,13282196222757367775272),(659,1860102650487038022),(660,15638003880),(665,500915750973232424705161973518060919259202),(675,8707921672962785788108),(679,130307833036972),(680,851282596369686674),(704,1675403390463148084),(707,134706416484532),(708,1020099166546597742856454406176),(719,1837531327244222522),(730,14351864145614343323654),(731,986375739971551328),(732,14499438098204019736582),(733,14315123789751604543522),(734,2312442300355490579888528234397714),(735,14942159955973048975366),(737,15089733908562725388294),(738,15089887040847405711394),(739,3449143),(740,3023169),(741,3514655),(742,3547423),(743,990912328437907595),(744,1040440377856114857),(745,3514641),(746,3547409),(747,3318037),(748,3350805),(749,7674777867757640859787),(751,3449113),(752,3514649),(753,3547417),(755,3416349),(756,79169199546399),(760,299615645646426784365235789894),(761,106691061284777037918363670),(762,14499591230488700059682),(763,14794739135668052885538),(764,269902968788123804504984715298),(765,1783488131715776570),(767,6936818046562217615533),(768,3186983),(771,3350823),(772,3186995),(774,11326598117525976858630),(775,2892087),(776,1292586425543950368),(778,3547447),(779,3383611),(783,9799024707),(789,3547457),(790,3187015),(791,282282369181081207639739269186),(792,3252579),(793,827043686533867342118183862342),(794,14942313105852063088706),(795,15052993570294320398402),(796,3285347),(797,12064621030353373036610),(798,8670956098625301307424),(799,3318087),(801,3187019),(802,8929066404872709161106),(804,3318099),(805,10551893412126692425745),(807,3481935),(808,3514703),(811,3187027),(812,86871217618974),(814,986391685037965469),(815,1544788004676763680),(817,846779545692643467),(822,126453636218982),(824,127008761258150),(827,1058449279075721355),(828,133050705985650),(830,9799024752),(831,85771705991196),(832,9799024760),(835,1058459725644046478),(836,1504311682318065678),(841,13318999609771288756258),(842,1094478076094898315),(844,129205166907531),(845,1094477526137757862),(846,128652659474538),(849,36574286156395326617550880),(850,36573843362462369485094944),(857,4316799350066922192914),(859,454634856505781752285016908601761049657410),(860,8929287106547042967691),(864,122408203798455938494070850),(866,133604757094517),(867,8412526043962317013138),(868,11806208973589243494429),(869,8117553776418780061841),(873,1053937981860438171),(889,83572682735640),(905,539798683541831705747122258066),(922,8633918497494601515146),(939,1094477525197996179),(940,113810124980367),(942,100065357152310),(944,102264380407866),(946,9799024704),(947,34156139261156903793066016),(949,113259496685646),(951,963869287847886934),(953,119856566452314),(955,9799024736),(958,990912328303329419),(960,36574286084332234618626073),(962,86441553801710807428620317),(964,133605831188693),(966,133605831123122),(1084,1094495120471548102),(1085,1639370194860736556),(1086,871575682010008341325995057232),(1087,95667176218673),(1088,133603213598858),(1089,12322934001327489499206),(1090,196819561537603),(1091,103366643826715),(1092,196819561537571),(1093,125359158403281),(1094,968374535870169230),(1095,113813011112078),(1097,932332544376094859),(1098,11437526296992653131814),(1099,118211527385238),(1100,3383655),(1101,3449209),(1102,11806767487570922119200),(1103,2941249),(1104,1445712111812001830),(1105,3383583),(1106,2629919),(1107,1445673074652561430),(1108,932357836364963985),(1109,3088705),(1110,126451421356128),(1111,1445722008624889912),(1112,3023207),(1113,19647258394216945615585302),(1114,10201464921),(1115,87421510336545),(1116,36574286156398625823326246),(1117,1292568830941724704),(1118,13761721485134651785282),(1119,1040450275608510671),(1120,2941215),(1121,1040456873416392902),(1122,837722313356206107),(1123,3088743),(1124,36574286196931022469922886),(1125,1094503917638443206),(1126,14631256176),(1127,1026940026482163865),(1128,3088671),(1130,87421510402081),(1131,995415378108162204),(1132,299615645461932312132019552281),(1133,36574286124865180886564896),(1134,71032288063702145074552978),(1135,8707921645472109117579),(1136,12986944725439260139551),(1137,702623118883528763),(1138,13872496542763753201752),(1139,2892063),(1140,10551974489564368805902),(1141,14631256184),(1142,114363101405199),(1143,119859250970654),(1144,123616834470152191827386402),(1145,126458468450406),(1146,788217906391629963),(1147,2028448957264014187371642338213922),(1148,3481959),(1150,1035928531555958934),(1151,7490080713748104462364),(1152,1058466873409683663),(1153,1094495670428688586),(1154,14630649915),(1155,14630518843),(1156,36573843362457421347078166),(1157,1040450275608486035),(1158,24181431311140196295327758),(1159,1026937277300465809),(1160,269902968788159846498022473772),(1161,68916704768359992030445718),(1162,73450766883216111613165715),(1163,1058448728514674830),(1164,1094477526137757846),(1165,133605830910133),(1166,1094475876802961555),(1167,74055672631994579234283722),(1168,1044962122311065775),(1169,102815746203675),(1170,1094478076094898346),(1171,87971601735822),(1172,1445673074652528654),(1173,19647258394216945615552526),(1174,103914385440826),(1175,8560329705972183711912),(1176,5903674260600472125494),(1177,932341340871843994),(1178,117657543196758),(1179,819742552953045046),(1180,819742553154904118),(1181,3514721),(1182,2892097),(1183,29319845686888028388589600),(1184,86322065391674),(1185,837756952402681914),(1186,1040449725382910154),(1187,120410416455834),(1188,981872139538481230),(1189,3383607),(1190,5866753749205552021590),(1191,36574286084320138514333728),(1192,2629943),(1193,1445686270402805782),(1194,1292563332980850710),(1195,1292563883072208918),(1196,3449175),(1197,2810143),(1198,26599578080272879938953242),(1199,3383639),(1200,23879015370781403396653070),(1201,2547999),(1202,2810191),(1203,117659958689849),(1204,1040432131183337622),(1205,125359158419656),(1206,117659958714422),(1207,2892119),(1208,12214599737),(1209,932347937941610635),(1210,932341891634380959),(1211,14315123807345938333762),(1212,720663361889706131),(1213,842261101920067731),(1214,133606032556210),(1215,16309330098),(1216,103366643826827),(1217,29319845722916825407553568),(1218,986391133402873998),(1219,102815814008928),(1220,986407080079573139),(1221,716152614697943104),(1222,100615381467274),(1223,102815008776282),(1224,1058448728581857446),(1225,788217356300238987),(1226,842269348257251467),(1227,1062978718233223343),(1228,932341340804694166),(1229,1094504467595583658),(1230,986376289995899027),(1231,716157562165067866),(1232,3383631),(1233,2892111),(1234,29319698112943135964528654),(1235,1094503917571162290),(1236,968388282987126926),(1237,2744607),(1238,2941271),(1239,15705260218),(1240,118211795427475),(1241,990912328639307915),(1242,1044962120432017583),(1243,1040432130981970062),(1244,64685206127272410331078795),(1245,8486340029205837258813),(1246,8929061886975671803965),(1247,842269348726947979),(1248,13208413754460270542886),(1249,19647110820264355939139598),(1250,11678138506),(1251,16309330130),(1252,842269899086741643),(1253,932347939015483531),(1254,1058442130840871051),(1255,842274297670213779),(1256,3481969),(1257,58657114511537594761000436721057988695),(1258,117659421909081),(1259,34156139369260888915312672),(1260,716158662750707862),(1261,968361341596418201),(1262,12416630957),(1263,8634062630277010899082),(1264,579422134822602597914417160330),(1265,720663362091008147),(1266,1855549573910167608),(1267,8929061901822569136274),(1268,102816753819802),(1269,2028448957264014187361744988487686),(1270,2028404384168011861222355525255174),(1271,13872496542212319518776),(1272,13872496542762679066649),(1273,96720965453179301778620448),(1274,83567246254135),(1275,100067236061241),(1276,990912328639144095),(1277,73450361095372289579794578),(1278,129207784136843),(1279,1062978719843836000),(1280,1058466322848465038),(1281,129207784038539),(1282,13872496541113814548536),(1283,1058448728581857422),(1284,711635265403674654),(1285,1026941125658230984),(1286,986406529451647123),(1287,950347492976967827),(1288,19647258430258388293386262),(1289,990912328639144083),(1290,12987052816778589241376),(1291,103915594293390),(1292,96218677321870),(1293,96768432914528),(1294,846779546229530781),(1295,69823878608786598065922194),(1296,11678122033),(1297,2292179711696996176202508521848911),(1298,35188197744665),(1299,1035946125889749142),(1300,972895730905194646),(1301,1094495120404332698),(1302,3449191),(1303,1040449725315760270),(1304,114363102093451),(1305,1026942225639637192),(1306,8412710711340798976150),(1307,118211594494102),(1308,120410617782426),(1309,986375739636080782),(1310,99517681959056),(1311,101716906582168),(1312,13872496542762007986201),(1313,102815746965555),(1314,3023159),(1315,1693488158186733624),(1316,7637735752572020154401),(1317,133605495554226),(1318,1067455377946534026),(1319,932356186829086879),(1320,8486326528306452881555),(1321,1441253589946597408),(1322,720663361889640587),(1323,134156727500899),(1324,1094477526070509718),(1325,1094477526070542490),(1326,12987016787981636993041),(1327,3023201),(1328,1094495120471548054),(1329,129207314784410),(1330,1022417731398590602),(1331,1058466322915647686),(1332,12986944727638752886809),(1333,1400655221998616608),(1335,118211660873787),(1336,26599578134303431016529942),(1337,8966113030801762697370),(1338,1094495670428213395),(1339,1094498968359362743),(1340,127007620407462),(1341,8634067138824709456076),(1342,16926990841650492131688462),(1343,9003105606939157643476),(1344,986391685037965471),(1345,34155733486843123370377230),(1346,1544788004408262688),(1347,29319698144468883111936022),(1348,1040449725315375251),(1349,121508585685146),(1350,1094498966815826037),(1351,29319698112917294823981078),(1352,29319698112917294823981070),(1353,10551803340134145040406),(1354,716158662280880270),(1355,1040449725517127830),(1356,1094490172064940138),(1357,827009236169709322316370542671),(1358,129207784661197),(1359,129207784562893),(1360,936862535235395729),(1361,716156463458951310),(1362,708168201471936029885886365727),(1363,62480003950576859908840838654157856856),(1364,986402131606118542),(1365,1099011914909311159),(1367,986376289995956366),(1368,8966176092743565697198),(1369,29319698112943136233275424),(1370,127000640020519),(1371,1040456873416532166),(1372,102815746965565),(1373,1292563883072307222),(1374,13577312604388730871887),(1375,1058466323519676623),(1376,34155069322960886986653713),(1378,8966176068551893532811),(1379,12986944725439193096224),(1380,1765467131706925062),(1381,1067478470241165512),(1382,1508759207657734176),(1385,8929070911221921120426),(1386,55917283791708376690819104),(1387,824251651682672790),(1390,133605831123154),(1391,792336637687551364088191262752),(1393,34156139369260889183813712),(1394,34156139369260888311283782),(1395,127008761233513),(1396,8486475169637500305608),(1397,29319845686895725909377038),(1398,240188175867049786649616834577),(1399,986403780672577675),(1400,1067482319605629128),(1401,11437373169657520209951),(1402,129207783759947),(1403,95668115611681),(1404,10551929453568162258970),(1405,289712427268365160154757873716),(1406,13208413754460270772294),(1407,824256049930616982),(1408,29319845722928921511723030),(1409,1044962122311065769),(1410,1292568831210225696),(1411,842273746773524627),(1413,968376736504135827),(1414,118761685827607),(1416,990912328102273183),(1418,1094498968963268755),(1421,950373884477423771),(1422,107296631053273073810243650),(1423,87971601694743),(1424,87971601793047),(1426,120960976576587),(1427,10552235715936553009183),(1428,34155991687204313848217632),(1429,10551785325735635533849),(1430,130306826453197),(1431,1026942225304133832),(1432,827042477460455760500823244872),(1433,6775131978681189966338375249641544),(1434,127558852821031),(1435,125359158263965),(1436,2744641),(1437,11806353092076122865689),(1438,1094478076094898330),(1439,1094504467595583690),(1440,1040450275608436886),(1442,113652751966364216383438932),(1443,133605831139541),(1444,133605830860978),(1445,133605830877365),(1446,282282369181081190045405478946),(1447,846853145309220565352855535686),(1448,1067481768373346442),(1449,1058466873409224843),(1450,1058466873409249419),(1451,986402131472138386),(1452,1044962122311327951),(1453,95664021446685),(1456,14352192925980401221638),(1457,8523422704279586791623),(1458,8966104026352293486731),(1460,932340790176391311),(1461,1103511116020621519),(1462,10551929453568162258958),(1464,846779544618852499),(1465,1058466873409495179),(1466,1589832798117167152),(1467,8412701696994047139994),(1468,129207448977578),(1469,8670956114025108553867),(1470,129207314636939),(1471,846849518089030855946956030024),(1472,936862535503929483),(1474,1062970472500002995),(1478,1026942225639629000)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2457769,get4 s2457769 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2457769 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe3c4a38b1b0941 0x4e42cd87908997 0x1b545b4841d0946 0xd5c1ed89d314ba) (w 0x1e743d084cb067e 0x3f43cc806b0956 0x3c42178ab10f4a 0x15d2265c02d0f2e)) (q (w 0x10444d984a3052e 0x1e9c03584ab0996 0xb43cb80f1085e 0x16cc4fd889c852f) (w 0x1e441c783c3069a 0xf0e55887a50b36 0x12842ba83d3154d 0x27ec1fd8ade8a8b))) (q (q (w 0x1514208841d067e 0x226c2cd87910786 0x19ec339862b0c2a 0x1e8414b83df09ae) (w 0x1e9403584ab0f3a 0x2ac43d387930f56 0xb43cb80f1085e 0x27ec4e786f4852f)) (q (w 0x1e4416489f705b6 0x19cc44d859b0b1e 0x160c26583df09ae 0x1e4c3d382970af2) (w 0x1ac255879d0f56 0x3c42178ab10f4a 0x1e744ea802d0f2e 0x297c2ad429781fa)))) (q (q (q (w 0x132e1fa8a5d0787 0x223a2a2c6d510fe 0x2da4554833f16ae 0x17063d08411083a) (w 0x17044d984c10945 0x1eac3d3851b0a8a 0x12ac3ce863d09ca 0x1e5c078842f00d6)) (q (w 0x1e6414b87a3005a 0x1e7407e89d501fa 0x3f6202845481e3 0xa5e36a81a30f25) (w 0x1e5c3ce8a4901e1 0x1e6c0788297005a 0x1b2c57b402d8f3a 0x3c40168b5b0e2a))) (q (q (w 0xa5c3ce806b0956 0x1182016c0f10f3a 0xbea035c3550836 0x37c0bb40f19102) (w 0x10be1aa8878852f 0x2972260c0bd14f9 0x5ea2a2c3f516ea 0xefc02645c181b2)) (q (w 0x18f604e81b48bfb 0x19ae2af852d09bd 0x2a540bc811f0eb9 0x34c02b875c8d17) (w 0x1c5c39c86f70d16 0x66c0c881a10dae 0x1eda361c17f0346 0x4d4365c7ad0b3a))))) (q (q (q (q (w 0xfa43e146d58266 0x1ed420b87c48f23 0x19bc4af84550b26 0x1ecc05b879109ae) (w 0xe841ce817d0f82 0x128c25283ff006a 0xbf23cbc6d50956 0x128c3cfc03b0b56)) (q (w 0x12a23d0c4171456 0x11541ff84a30f3e 0x1f143d687a10f6a 0xbf23cfc5930b36) (w 0x165c3d685ab043a 0x11543da84170f8a 0xe8425484a507fe 0x5f405b879f0f82))) (q (q (w 0x134c337895f0daa 0x1e5e3ae89390f2e 0x1e7e25883190e2d 0x95c3c7893904a1) (w 0xc0c3cf89828f43 0x1eb410e87a105fa 0x1edc2cc859d0f82 0x1e5e3ae86d50f2e)) (q (w 0xbf23cfc21b0a79 0x1b543ae47a1842e 0xecc21982948dab 0x5440a781f30456) (w 0x1d7436189e2829f 0x1c5c39c868b00ae 0x68c0cd81910dae 0x8643ab415182fe)))) (q (q (q (w 0x27b20f9c7c10f8a 0xb5c16c822f004a 0xca419380730692 0x18ac2ea83cf079a) (w 0x15142c4867b1342 0xfd4130815109ae 0x1ec43e387c30f72 0x25b404087bb0eb6)) (q (w 0x24dc49c844b009e 0x1ebc3c7805d0dae 0x5dc08e8716804b 0x1f1a0a8c17f0332) (w 0x16543db422b85b6 0xa5620d84190f8a 0x26921a4c0db0ded 0x118c23384690682))) (q (q (w 0x10ce10c83008767 0xfac0a882950765 0x17436b8937009e 0x1ed43c7893901c2) (w 0x1b2a012c7b9004a 0xd220a8c131025e 0xa563e3896d0902 0x1eca1a4c4e30a7d)) (q (w 0x54436a45458f22 0x175650287be82a3 0x1f04345c5990f6d 0x1a2e1ce868a8d87) (w 0x12ac25880d10f6d 0x19bc0d384d30e2e 0x115c1fa895f0dae 0x1ed423987c3150e)))))) (q (q (q (q (q (w 0x34c04e80e10dee 0x5f405b868b0eba 0x1ee40a8817902fe 0x941ec83db0682) (w 0x2a642ca87c48d17 0xe6c3db809b013a 0x1f0405d875d07b2 0x940a8817d0d16)) (q (w 0x1bdc23987b48d17 0x1eda36ac0d301c2 0x1f1427084050736 0x1efc1ee85750a1e) (w 0x23641a085190af2 0x2a1c22a85910b1e 0x1ed44af889b05b6 0x38433786730dee))) (q (q (w 0x135c069809d0136 0x1f1c14a87c30f2e 0x5f405b868b07be 0x940a8817902fe) (w 0x1f12345c7b90f5e 0x163c2bc85750ac2 0x19cc4af889b08aa 0xb6c1f484d70cde)) (q (w 0x5fc05b87c70f86 0x1a2c3d987af02f2 0x1ee436a809b013a 0x3843da80d30dee) (w 0x1a2e012815102fa 0x5fc0be82950f2d 0x1a2c3dc802502f2 0x1e2012c7af02a2)))) (q (q (q (w 0x170a0a8c48105b6 0x94214ac111022a 0xb54192468b80c2 0xe4445442d5860a) (w 0x1e5e14e83008dab 0x243ae47a385fa 0xbf23d2c7bd0016 0x10ec2b84891825a)) (q (w 0x78428a443b888a 0x5a60b48a86913b 0x14fa454c21905f9 0x138c21d48d389ce) (w 0x4c4069817c8877 0x24de03383dc91f7 0x24e650c81eb04a9 0x25bc47049838436))) (q (q (w 0x94c111825493a7 0x129405084a08447 0x278e0f0851093ab 0x27924fbc0250e71) (w 0xef41d149e592be 0xf324fdc53f0a76 0x22f45a24a499346 0x29b614282fa917b)) (q (w 0x141254ac06104a5 0x1d72463c591118e 0x220458a4aa780b6 0x7841264aad8eba) (w 0xbf404f82f89563 0x264518875c9587 0x2b46086816c959f 0x2b664a38357067d))))) (q (q (q (q (w 0x2b6e14886af0b01 0x128a56fc1990e21 0x22c42814ae192d6 0x118431e84649163) (w 0x14640ec890895ef 0x6e2484c50f0a2e 0x110c2514b098136 0xdd4587ca39067e)) (q (w 0x28ea589c46708c6 0xaf41804a3b81c2 0x261c17e4b1784aa 0x254e4a98328930f) (w 0x12a4252843d165d 0xa841434b1986e6 0x88a58dc5770ae2 0xf6a591c255006e))) (q (q (w 0x3844ce49139226 0x2cbe20b8576933b 0x105c2b882a10aed 0x2d0c14385769687) (w 0x85c3224b43882e 0x2d5e0f282c4968b 0x2d6e0db81b504a9 0xab24a9c2cf12a5)) (q (w 0x3843b942ad80ca 0x145c0ff81e696bb 0x6843814b5f8a1e 0x16de09a85b696cf) (w 0x293629f8a4d0a71 0x14525b4c0e102ed 0xd6c28b4b6f86fe 0xf7458c83d896eb)))) (q (q (q (w 0x2e0e09a81789633 0x2d7a5c3c359067d 0xe6c29f4b8986b6 0xcac31d834e9717) (w 0x2e3e1e083fc8c77 0x21525c8c26f055d 0x2e4e27a84f716b2 0xd6c5178913152d)) (q (w 0x2e561ad85149227 0x119c2318359161d 0x4c404e817c961f 0x48c26184a4972f) (w 0x2e6e06f89349733 0x2bbc211843d0949 0x2e7e00380ea973b 0xb145d0cb090581))) (q (q (w 0x2e9621e84229747 0x2b825d3c09d0ae9 0x5f25d4c33f0822 0x34c3b94bab809e) (w 0x14ec1de853e975b 0x2ec61f6855a975f 0x135a4ebc3e913ad 0x1152524c3e91492)) (q (w 0x63c36d4bb3819a 0x1cb25dac7eb0e7a 0x2ede3ee87510216 0xf325dcc0cd14f9) (w 0x2433c4bbb87d2 0x243b04bbd90be 0x4dc1804bbf8fae 0x2f0e09889789783))))))) (q (q (q (q (q (q (w 0x94412680310369 0x2efe0058bbe978b 0xbf45e3c217036d 0xbf45618bc49793) (w 0x2f3611d85fe9797 0x2c3a580090cb1 0xc5c2ff4bcf8e96 0x2f4600587648bff)) (q (w 0x2f4e3f7820b042e 0x2f463f7800917a1 0x2f56069812f02f9 0x1d925ebc0630391) (w 0x2b42c74bd980c6 0x4bc099876497b7 0xa6c15b82e097bb 0x19c41ae42b783f6))) (q (q (w 0x2f7e271851685c3 0x2f863f883470fcd 0xbe25f1c4e30a21 0x7ec1264be58546) (w 0xc5c5694be78402 0x2fae2a5853a97d3 0x285c17e4bed841e 0xa6c5f24bef8416)) (q (w 0x8040fd824a97cb 0xfac1fa881c8497 0x4cc097877697e3 0x12043774bf38fa6) (w 0x12043814bf58e62 0x12c438c4bf79086 0x4745b44bf98fa6 0x2fee20d8a2696d3)))) (q (q (q (w 0x3602e80630019 0x6dc20c89e11475 0x278610c8217026e 0x26325fec0e51319) (w 0xbf25ffc0e500ae 0x300609981790066 0x1eca601cb0905f5 0x197c07e4c05868e)) (q (w 0x30066008c028cbf 0xbe2601c0351455 0x6e41804c078626 0x27ee10c89fa9813) (w 0x2d6a605c2190a7d 0x283c4ef4c0d8eb2 0x15044cb4a0f800e 0x304605182fa981f))) (q (q (w 0x6d2609c1390952 0x2f1c128824d00b2 0x14ec01d8538982b 0x306602d8658982f) (w 0x155a60dc3e909a9 0x7c07d4c1d8a36 0x11444b283ca983f 0x224618c889092cb)) (q (w 0x30863a985950e89 0x128a611c0390279 0x83c39b4c25825a 0x8141bf8528984f) (w 0xdfc1ba88ca9853 0x2f3c0f087369857 0xe442a48b3e985b 0x14fc10d8736985f))))) (q (q (q (q (w 0x105432c839f0e6f 0x14a4497441589c6 0x94a618c1cb041e 0x30ce0f085110406) (w 0x30bc19f841515b9 0x1056271874b06ae 0xd742ce8b0f0e89 0x2f3c10f81e10ce2)) (q (w 0xec20a84e30e96 0xddc6184add8e76 0x2b740e5820f125e 0x9f4141809f0136) (w 0x2f3a56ec4e30146 0x2b7432c4c27984e 0xb9411b4add8076 0x106c32c4add95ba))) (q (q (w 0x151c20e8658985f 0x15dc617835d066e 0x138c29a803b15ba 0xe8432c4add882a) (w 0x13362668c2f883a 0x15dc150854b1859 0xd6433884cd0ae2 0x2ebc29d84150672)) (q (w 0xd72266c4e315ba 0x2ebc266833f168e 0x1054271874b15ba 0x2b762718b46899b) (w 0x1cde27184cd0e6d 0x2cfc3a58add15e1 0x105620a835d099a 0x15dc04f85ad094d)))) (q (q (q (w 0x1e02253c41d0ae2 0x3fc378878188ee 0x15dc1ff863d012e 0x78439c8a4d050a) (w 0x16145e781fb03c6 0x138c29f8b3f0472 0x19642538a7f0af2 0xde433887430e6e)) (q (w 0x105419c837506b2 0x138c3aa84cd167e 0x2d7c5a58bce882b 0x145c0ff821b042a) (w 0x85620a88cb09c6 0x15c42b980a30cb1 0x309c10a84e30b0a 0x232c271851703fe))) (q (q (w 0x16743a24215882a 0x15cc13d873b185e 0x152c5e785850ae2 0x1054465851703fe) (w 0x138c10a853b0a7e 0x10561cd83d8842b 0x129e3f084770df1 0x133623884770e09)) (q (w 0x1334387847310a1 0x209424087008e6f 0x4c409a81b494ff 0x1cdc53f883295bb) (w 0x309e050846295e3 0x1186230837715d1 0x932616c4e50aed 0x26c1454c2f8066)))))) (q (q (q (q (q (w 0x237a145c2c50582 0x30bc12948df8436 0x85610a8752985f 0x7fe10181ff04a5) (w 0x2722595c1811655 0xd1c5434c3580c6 0xbf410b8b08986f 0x15c4a64c3985f6)) (q (w 0x25364bd817902ee 0x17a436881a30e8d 0xc240cd893e8bd3 0x17f601785fc927f) (w 0x2ed25cdc0e51735 0x133453f45e98bd2 0x29fe02f8c18899b 0x2b6a363c00b0d8d))) (q (q (w 0x13d435c4adb8ac6 0x2c624280b08d73 0x2c2507c131141d 0x1c5a240b1898a) (w 0x5460d08150898b 0x2efa11cc2390a9d 0x12ac2514b458fae 0x2efe1ae88ca976b)) (q (w 0x76a60cc39b1631 0xfac38f4c3b8036 0x47414b4c3d8d9e 0x37c14182c6987f) (w 0x71a621cbd91883 0x9dc1418bd1041a 0x31160ca871a841b 0x14a2623c0371789)))) (q (q (q (w 0x15da624c5110ce2 0xfa461b4c4b813a 0x37c0218296986f 0x2ea44b5877c8087) (w 0x31362b784e68efb 0x87a627c0d902ed 0x87e29d85390076 0x1492628c60303b5)) (q (w 0x6d45d146938d26 0x1b941f6881298a7 0x295e52b850298ab 0x315e434851b10ed) (w 0x3166432851b10e1 0x1a0262dc00b16b5 0x317643180090016 0x592170c2e10a2d))) (q (q (w 0xe7458c4c5f873e 0x13842b784a898c3 0x319610c8bca98c7 0x4fa633c0ad0b21) (w 0xc40364c698132 0x2400581ba98d7 0x9d43634c6d89ea 0x2400581b498df)) (q (w 0x18762fb861c98e3 0x15c2639c51b0b19 0x41c2e14c75882e 0x4b42524c778212) (w 0x31ee518830098f3 0x139a63ec3a115dd 0x9946374c7f936e 0x320e47886369903))))) (q (q (q (q (w 0x118c23383751465 0xc040188a169467 0x2641804c8585f2 0x32265018916990f) (w 0x3122628c5f518a1 0x7941604c8b8406 0x2ed61ff8bb4991b 0xb0c16281e318dd)) (q (w 0x324609c8bc4991f 0x22a649c3470e81 0x3945ab408b868e 0x2f945f38c6c992b) (w 0x8145d08c8e992f 0xbea647c1e30a22 0x11745554c998626 0xdc01d8a2a88bb))) (q (q (w 0x2c004869c9937 0x82c5614c9d90b2 0x328600581b6993f 0x205c00580090ed5) (w 0x46408587229947 0x165c2c987da994b 0x32a605b8462994f 0x32ae004800b0eed)) (q (w 0x43e08781190e21 0x19b2655c8471955 0x215642a80090016 0x2c4a5dec00b1779) (w 0xebc4f54b13882e 0x6c1b2808f0856 0x115c22a84d309ae 0x1f543af87cf08e2)))) (q (q (q (w 0xdfc43c4cad8f96 0xdec43c4caf86ee 0xe74230437386e6 0x15d4284809b0372) (w 0x2e34223878910f2 0x2c4c5158caf067e 0x118620b84a31472 0x1dda3c4c0cd0565)) (q (w 0x32be597809f006e 0x32c62b885a30941 0x23941f18b1d09bd 0x23e444d83cb15fa) (w 0x186c30c83470c9e 0x82465782ef104a 0x32c429d8813070a 0x166c41a884b007e))) (q (q (w 0x157442288010b3a 0x4142bc857704d6 0x213442885710b42 0x25c40ec8ba28c33) (w 0x28b42c685050592 0x213445688511136 0x2ac049450589fa 0xc9c0bf87770206)) (q (w 0xb6447881c3060e 0x1ad42c682c905ae 0x1a0c26f8afd1132 0x11b4360801f0c6e) (w 0x21144008469099a 0x22b43f588510eea 0xcfc1b1858509fa 0x18944238583072a)))))))) (q (q (q (q (q (q (q (w 0x19341e58c5507c6 0x167441a83a10a0a 0x20941a385791096 0xfc42683851026) (w 0x24e2cb884f0b36 0xc1c478887b0aad 0x18c430c8697060a 0x136426f84a30d0a)) (q (w 0x24c1fc88c907fe 0x193435083cb07c6 0x21141c283a10a0a 0x167441a88510eea) (w 0x213445687eb1096 0xd1c2d1857909fa 0x166c01f8813104a 0xb2049c597109e))) (q (q (w 0x2643bb410384aa 0x23241a0846707f3 0xe842bc884d10a2 0x136404984170946) (w 0x212c2d085a3123e 0x213c2ce88350b36 0xfe4231446d8b2e 0x11b4657853a87f3)) (q (w 0x105c25183f908d2 0x168c48f83a10126 0x20d42cb884f0b42 0x24e2cd884b0b3a) (w 0x2c4a1fcc09f0eed 0x15d442383f91612 0x213c2ce8835082e 0x12821fcc0930b2e)))) (q (q (q (w 0x326c1d0853d0b4e 0x213c1fc846d882e 0x212c2ce88350b2e 0x9343ce43f98b36) (w 0xc8c44a825703b2 0x2bf4347862b0c2a 0x204c39283470612 0x25c41cd85370986)) (q (w 0xa0c25484a30f72 0x167441a8851013e 0x21343f5859b1096 0x15c426c83f9104a) (w 0x165c427857504d6 0xdc29e40938126 0xe8425084a90b4e 0x20d404987770a0b))) (q (q (w 0x24e2cd884b0b3a 0x213c049841d0eed 0x24e2ce88350b2e 0xc429e85a70949) (w 0xb230cc3a10066 0xe842d3853d0436 0x166c425859d106a 0x95c50d461b8126)) (q (w 0x1404347862b064e 0x1c9426c81850612 0x4d4095853f0e8e 0xd1c30d84a5006e) (w 0xe8430c8c5f1026 0x22b41fc88250126 0x20d442587eb109a 0x24e27e859d0b36))))) (q (q (q (q (w 0x87429f8c4d0601 0x261a1fccaef0276 0x1f4c09d84a50b56 0x1e7230dc0070126) (w 0x9ec0188cab1432 0x16a42a582f905fa 0x212c427821d0a7a 0x186c41a85990b2a)) (q (w 0x32aa30dc0930fa6 0x94412a8bef03f2 0x1e7418082fd053a 0x186c01c80350076) (w 0x220430dc0930fa6 0x1dda34bc0930fa6 0x13943ce84330142 0x13f434b85730aea))) (q (q (w 0x24c3e985a50c36 0x164c4ff884a8d2f 0x16a434b884f09ce 0x1a5e04987d309fa) (w 0x21ee10c8ac30eed 0x213c3bb813914d9 0x212c2cc8593106a 0x1f4c34b879d10f6)) (q (w 0x2faa049c61b0126 0x62419242138426 0x2e9c161461b859e 0x2c245d346978506) (w 0x21ee06b81b68f3b 0x15d2133c20104cd 0xd1c1e748f98502 0x261e0e88a3e923f)))) (q (q (q (w 0x203a47bc1ef11ed 0x29444c649ff9666 0x286e06c817b00ae 0xc8a51fc2db1675) (w 0x18ba455c5911156 0x16342ad855f07de 0x1894313889b13a2 0x18be23e84790646)) (q (w 0x86426f85970f9d 0x150431a853b0d06 0x27442ad855707de 0x136441387fd0c4e) (w 0x47c49a4a51905a 0x1c844988043163b 0x5fc0c8819b0e86 0x259c5288043864e))) (q (q (w 0x2bc431782c905a2 0x209c3fe847908fa 0x20bc419851b104a 0x1a5c21388dc9263) (w 0x22f440785390ae2 0xfbc1f485411062 0x155c2bc855f07e2 0x226c4e888e50ab6)) (q (w 0x209c3fe86250c4e 0x20bc28d882d09b2 0x10c213c8251066 0xb444b382db0e02) (w 0x146c49888ab0592 0x10e4128833105e 0x1744938b1d02f1 0x66c3a186e10e42)))))) (q (q (q (q (q (w 0x22f60bf81910346 0x2d3246ec2191121 0x24d2498c597060e 0x14fc58ec2fd0072) (w 0x24c43e78219139e 0xb2416c896705ae 0x2bc452888bd0652 0x1db4413847908fa)) (q (w 0xc0c412882d09b2 0x20bc419851b0086 0xb24213896694a3 0x146c312889b0b22) (w 0x3202213c833105e 0x14ec5e582f90a96 0xb5c49887cf0432 0xca437082d912ce))) (q (q (w 0x294421388bd0996 0x209c41280430606 0x20b426c876d1052 0x10e419882f0a36) (w 0x68c3a18a1b0dc1 0x30040bb44278322 0x1e62498c1210997 0x18bc45540438086)) (q (w 0x109e0bf84268c5f 0x22ae1f7853309a9 0x286e23c847d0c6e 0x137c34188ab0c69) (w 0x163423c847d0abe 0x226c4e8893b0b22 0xc9431286270c52 0x16a45e548ab8a36)))) (q (q (q (w 0x22aa528c2190a76 0x1a142e282d7060a 0x29443e7859709be 0x97c3cc8825117a) (w 0x1ff4021825704b6 0x20cc26c876d104e 0x10e3f3882f105a 0x1642455c9cb1269)) (q (w 0x1ac2267c329099e 0x29462c089cb91e2 0x16442c684790532 0x24c43904b3b864a) (w 0x5fc0c8819b0e86 0xc8e19183290606 0x29dc2d289810c79 0x1a6c55582811232))) (q (q (w 0xc8a5a6c2c912ce 0x2c522e4c5570b92 0x22ac4074ba3850a 0x226c59d4ba7957a) (w 0x2e9c35486a10c56 0x1e6445e8ba3174f 0x208c5a685c904ae 0x166c29685990f9e)) (q (w 0x209c28d88250fce 0x20c441984d90eda 0x1e62021c04309b6 0x4844a644db917a) (w 0x66c3a1894d8e42 0xc94380817f0322 0x10c4174beb947e 0x98c132876e8087))))) (q (q (q (q (w 0x22f421387009803 0xe8429f44278342 0x2b1e23e8ac6989b 0x1c043a1894d0dc1) (w 0x6840c881a30336 0x72c647494d82fe 0x32060f28c49185e 0x794647cc2f1269)) (q (w 0x24840f28c8a995f 0x26c1604c819902 0x80c1028caf16ae 0x136449081e51892) (w 0x1dba645c0431056 0x9b45a485c5044e 0x7640f0889504d6 0x20c428c85210a22))) (q (q (w 0x209c3fe85970c5e 0x20bc41584d90eda 0x137434287b51066 0xca4310894b0086) (w 0x209445e8c8b12ce 0x11e45c88580844f 0x31242c8858d03b2 0xc142e281ef0a42)) (q (w 0x252c44d8227060e 0x209c19486210c4a 0x20bc41584d90eda 0x1ed441288bd1066) (w 0x1ab43428c8b12ce 0x89e02184dd0c72 0xac4317c01703b9 0xc94310894b112a)))) (q (q (q (w 0x97c478830504da 0x13743428607044e 0x20bc021876d104e 0x1ed441288bd1066) (w 0x1f3c2cd8c8b12ce 0x2b0c58e42278f32 0x86429f853b0b52 0x20b4113879909b2)) (q (w 0x24d41358c8489bb 0x287c44a86398ede 0x2e8c28881d903c2 0x208c4a5891b0a32) (w 0x166431088310b92 0x259c19485930a5a 0x13644148c810f6a 0x253441980431056))) (q (q (w 0x20bc26e8825044e 0x1a2c40745c98f32 0x147c2888b33143e 0x20ac26c88290a32) (w 0x20cc41788250086 0x1a0c5d1863f174e 0x20c40eb88231236 0x164c29685310b32)) (q (w 0x20cc3b688271342 0x95c26e8825129a 0x32044b382610dc2 0x89c41785c90f32) (w 0x20a426c80431056 0x2e8c50f851083af 0x2cec411891b0a32 0x2f2c2c985991062))))))) (q (q (q (q (q (q (w 0x188435a8beb0606 0x1b84640896703ae 0x172412b82610f32 0x209c113894d09ba) (w 0x20ac26c876d1052 0x20cc41788250086 0x14440ff8c488087 0x10e02187e683af)) (q (w 0x2d5a113c2171909 0x81426ecc2f1742 0x24840f28c490406 0xed423c84b88a5b) (w 0xc9c60d84d70612 0x220c315893b068a 0x156c4d086a90d4e 0xe6c40783e90b12))) (q (q (w 0xe143e7859d1046 0x150429d85390432 0x22f428d88270ffa 0xc1c6564531904a) (w 0x17d40b580231912 0x3643018743126a 0x1c040ed809b016e 0x6c0ec82c1058a)) (q (w 0xa4c16482db05b2 0xc9c1948afd0a06 0x17344af88991276 0x1aa434f86a70c56) (w 0x1db441385310aae 0x20cc28d82ab0086 0x14b44158825117a 0xc8c2bc88ae8b93)))) (q (q (q (w 0x1f3c4188b4d1556 0x1724416859b0b26 0x14b4415851b104a 0x156a2e4c7e71066) (w 0x203c1f488830732 0x167441588230736 0x8641c287cf0a62 0x26842a0853b0a72)) (q (w 0xca431389d10c42 0xe664168825117a 0x9ac2ca878d1061 0x1054157833f1046) (w 0x2a7c03081d906ae 0x203c37085110a1e 0xf7c1f483f51056 0x155c2ac85190a36))) (q (q (w 0x252c414882d0732 0xca431389d10c42 0x22aa1ccc825117a 0xfd440786e11802) (w 0x18e4157453187d2 0x14440ec81e1143e 0x156c28c851b1056 0x208c48d8ba30a62)) (q (w 0x164c2cc87cf1062 0x252c4e883990b36 0x22f419486210c4e 0x1ed44198967104a) (w 0xe663f388290b92 0x208a298c12505f5 0x4744bc45c98b3a 0x1a0e05b8a588c73))))) (q (q (q (q (w 0x10ca1ccc3990f31 0x6ec13f8b070132 0x203a345c91700ce 0x1a9e1ef83e914ce) (w 0xb5c16c830718a1 0x1aa43158329064e 0xd0400d86a70ab6 0x20ac28d8afd0a06)) (q (w 0x165c411883109c6 0x10c3b688270b3a 0xbe2353c799117a 0x16a42a5820318de) (w 0xe141a08997136a 0x203c1f48bbb079e 0x26dc345824d009e 0x864412882903ca))) (q (q (w 0x76464b869a8d17 0x146c4928503062e 0x864345882b09ce 0x209441986a70f9e) (w 0x22644d080430556 0x2382345c799105a 0x18437046a788d2 0x22ae1ef83f507b6)) (q (w 0x203c37080610829 0x22be1ef83e907ea 0x138c2ad851b1055 0x165c4118831115e) (w 0xe6c4ff49798b3a 0x25dc4cb862d070a 0x12dc25a851f0a82 0x1c842ad855909aa)))) (q (q (q (w 0x13f441188dd115e 0x1ff441884e70b2a 0x20cc4bc87cf104e 0xfa431d48dd904a) (w 0x10c423e83ef0c77 0x16342c8855b0036 0x20ac28d8afd0a06 0x274449d88dd09c6)) (q (w 0x189431386291136 0x20cc4b388bd0652 0x209c3cc868b104a 0x26841cc87e70086) (w 0x1dba345c82d1132 0x17fe16e82df0bfe 0x15e410b879d0375 0x13344c3858f192e))) (q (q (w 0xca4312889b0bfe 0x79452c869b0592 0x20cc1cc84e509c2 0x133641287e7129a) (w 0x1e622ffc04f07b5 0x166c3e7852b099a 0xd340dd48dd8d16 0x284a1eac3d500ce)) (q (w 0x26fc0dd4979883a 0x1394270851507aa 0x14342e781ba87ab 0x2cc4407897907aa) (w 0x11e425589770c5a 0x150c29785190a3e 0x15642ad84d709aa 0x13f427088270ffa)))))) (q (q (q (q (q (w 0x166c3e7852b09ca 0xf522a1c5991046 0x14241ab8ba90272 0x22ac0308aa90a1a) (w 0xfa41fa880f0dc2 0x139427088290a86 0x1f3c41988250a56 0x1e642cc88230b36)) (q (w 0x189c31489d11276 0x253446e89670652 0x1f9c412859b0f9e 0xf561cc868b1342) (w 0x1841ab89b90445 0x203c1ef81e51156 0x1e641fa86e107d2 0x6ec04c87348a13))) (q (q (w 0xc9c18385f88a87 0x259c16b82d9084e 0x156c2ab83ef099e 0x20c4271882b0a36) (w 0x1f9c3b688270b2e 0x1ad434f86210732 0x20b4419882507aa 0x2ee02d80ba884f)) (q (w 0x1b844e784cf8376 0xfa41fa8701101e 0xb244b382db07be 0x1f3c4a683230b12) (w 0x1f9c4128833084e 0x20b41ea86210732 0xca42848966884f 0xf5431084db0b12)))) (q (q (q (w 0x20cc1cc852b09ca 0x136e41287e7084e 0x133414089810a85 0xb244b383031232) (w 0x136c4a68323064e 0xf5431087e7104a 0xe64213852b09c2 0xe6602e81788647)) (q (w 0x146c57e8c3b0a05 0x76454a880e87ab 0x10c57e8503068a 0xed448843458a36) (w 0x1684107899a884f 0x9ac5a485730ede 0x14440ec81e1112a 0x11f421385550a32))) (q (q (w 0x24ec26a84d708f2 0x189c314894b13a2 0x20b441387fd0c42 0x942266c825117a) (w 0x142650184db8436 0x1c842618a751269 0x22bc26683250612 0x16742cb88231062)) (q (w 0x96c29687b512ce 0x142441288bd1066 0x95c3f38799105a 0x11e421344cd8646) (w 0x16443038a1a8a87 0x226c4e8893b07aa 0x189431386291132 0xf522e7c51b0c42))))) (q (q (q (q (w 0x1ad42dd88990c02 0x173c1928b3b060a 0x173e28d825f04b6 0x1a7c2fcca1b09ad) (w 0xf5434688991276 0xb5c47885bb0c02 0xf5612f825b0b9e 0x16442aa854309a9)) (q (w 0x226c4e8893b068a 0x189431386291132 0x146c41387fd0c42 0x274449d85f88a87) (w 0xc1435d86bd11e2 0xb442a183251676 0x167441188af07aa 0x1334415851b0b2e))) (q (q (w 0x10c3b688270ffa 0x984370825b04ae 0x209445e8833105a 0x13363f383230f32) (w 0x138c2e7c5971061 0x172645785c88bf3 0x1b8412d82570a86 0x1e6445e883304c2)) (q (w 0x17e441587e70646 0x181e4168825099a 0x135c00d83e9069d 0x286c57e8503068a) (w 0x22644e8893b0c82 0x1ad435d86bd11e2 0x181c1928b3b060a 0x10c3b688270ffa)))) (q (q (q (w 0x22f413086e104ae 0x146c3f383230f32 0x17e441585971066 0x6e4168825099a) (w 0x6c16885c907a9 0x13342fc882b0b2e 0x10c3b688270ffa 0x209445e8833105a)) (q (w 0x6e3f383230f32 0x20ac4b3854317d5 0x203c0f081df07d2 0xc5c18980610ede) (w 0x2f2c12682510606 0x22f400d87cf0432 0x96c12b8833104a 0xc8c13086e10f32))) (q (q (w 0xd7200dc82d0fce 0x94c338851700c2 0xd3e2cd801a868b 0x164c2c68a8d1061) (w 0xf565f586251136 0x1f3c5a685931061 0x24d2266c01b069e 0x166441888231746)) (q (w 0xc0c5e582170b26 0x1f3c41284cd07aa 0x14b4415851b069e 0x984370879904ae) (w 0x20cc00d87e70646 0x287c18b8bca87ab 0x208c48d8ba30ede 0x7842c985991062))))))))) (q (q (q (q (q (q (q (q (w 0x1e6412b8829068a 0x1f9c19182610dc2 0xd161a787cf0036 0x226431586b51675) (w 0x323c0ec85030d1e 0x166441888231746 0x146c41288bd0b26 0xd3c3e783451056)) (q (w 0x1db441383d512ce 0xc8c3cc82570086 0x10e419801b0fce 0x25e21a2c0591391) (w 0xa1420e813914e6 0x16644118345126a 0x10c270834f0f9e 0x984370879904ae))) (q (q (w 0x6c29587e70646 0x10e03382508037 0xe6c4ea43238436 0xf561c28bba869f) (w 0x20ba1fcc3a107f1 0x47c52a401b8036 0x14de29b84a8899b 0x14f208ac1150b69)) (q (w 0x1e3421045438722 0x76415a45c98aee 0x181e02782528bf3 0x1a2e451866f1835) (w 0x320a347c0c90b69 0xbb40b546e187de 0x18042dd47019146 0x1cd62cd882c8c03)))) (q (q (q (w 0x1db64478b8f07b1 0x4523ccc3e911b1 0x30c34741118222 0x1a3e27182e0822b) (w 0x14fc50180371631 0xcd433384828f6b 0x8cc11e853c8907 0x13760f284dc8ccf)) (q (w 0x2d2a413c2051605 0x10c42c0482989c6 0xb02455c58d0b22 0x2c52457c29d0546) (w 0x77c14548bd8506 0x244601a866691bb 0x9ca48cc2d10e2d 0x85c331460d8c1a))) (q (q (w 0x142f2811a8cc7 0xcac19784588237 0x2536129802c8bcb 0x259e12b804f03b2) (w 0x18360d8808d0c19 0xb344dcc25d0651 0x33455d8af89393 0xc3e30e830e93ff)) (q (w 0x2862246c48d14e1 0x15408d461d80ce 0xf945434a1b80a6 0x17e21f2c34308de) (w 0x1ba2237c5ed0b8e 0x287e5f886df07d2 0x2842539c60f0561 0x942546c2cf0182))))) (q (q (q (q (w 0x2a7e1058a9584c6 0x8ae4fa822b0ded 0x27d64fa8a250df5 0x289613281df04a5) (w 0x150a554c0091941 0x2409f45438a92 0x16644374abb8016 0xa443064b038b2a)) (q (w 0x2c764e3885e962b 0x207a599c5991095 0x2ef259dc81b0b26 0x166440d4b4d90be) (w 0x14d45a84b8f9022 0x164c43945358076 0x2e461d0853c96a3 0x21c25d0c59310b1))) (q (q (w 0x2af25d1c8770b26 0x306a52fcc1b14be 0x4fa1e1c3e90786 0x2aa41804ba78062) (w 0x12d431b4ba98d8e 0x16644034bbd896e 0xc2c2e24beb8ffe 0x2ef25f8c3250c6e)) (q (w 0x2443594c018b86 0xa2e0f1828a9877 0x314627984ef0b15 0x320641180cd0f6d) (w 0x16ea246c4930919 0x12342694c83861a 0x164c420448d8be6 0x5822f9cb03107a)))) (q (q (q (w 0x31bc64c4161808e 0x4e43b5483d8012 0x4643d64c858276 0x323e024815c9917) (w 0x582650c597103d 0xc6c0af4161863a 0x9fc2984cad815e 0x32be147860c8a63)) (q (w 0x1d4a658cc1b0f85 0x68c3674cb38b26 0x35432c4cb58336 0x26844af808a996f) (w 0xb4423885909973 0x21b42cc883e9977 0x32fe1a38506997b 0x330618a8311179d))) (q (q (w 0x330e193893d1835 0x208248cc9190e61 0x3172662c7b305a2 0x19fa663c7a505a2) (w 0x2d12664c0090016 0x5ca18dc31d0636 0x2c33e4173823e 0x61c38d4ccb8012)) (q (w 0x333e258871a999b 0x1d92668c5970f91 0x8cc5544cd38252 0x2d142cd8c9c99ab) (w 0x1f7c2cd886e99af 0x164c416486f994e 0x166c40d4cd99062 0x31cc4384cdb8f9a)))))) (q (q (q (q (q (w 0x1f8266ec86510da 0x337e3ec87dd18e6 0x1846258861115a1 0x2b463f0859b10e1) (w 0x33863a7859b0e75 0x338e0c3818f0d9d 0x339643885991085 0x1f02673c5991075)) (q (w 0x1b42674c7ad0b36 0x1d4a368cce315be 0x60c3924adf8b2e 0x1c2c0d087f48307) (w 0x16542ce87de99c7 0x6440c586fa99d7 0x1f442cb884099db 0x6843784cef99d6))) (q (q (w 0x167437c46f18322 0x16543864cf18e06 0x11cc2464cf38e06 0x243b9448d817e) (w 0x216c6654cf58016 0x33de1a388669997 0x33e637f84811041 0x33d2659ccb30e9d)) (q (w 0x12043f04cf59072 0x33f650f84d699f7 0x1be267fc51b0fe1 0xfa445a4cfb99f6) (w 0x33e626984d519f2 0x340638581950e59 0x1f72681c39b1499 0x2192682c86d0b36)))) (q (q (q (w 0x33e2683c7d90b36 0x414255816b11ce 0x119a684c4a90942 0xcf42444d0b8a1a) (w 0x343e07181ba9a1b 0x344640f83eb0dd5 0x143a145c1cd0515 0xd6c232450f89ee)) (q (w 0x345610e853e9a27 0x204239ac7350f9d 0x1f7268bc7cd0b3a 0xdd42444a6f94de) (w 0x1f4268cc46308ce 0x4343e84bf997f2 0x78c10185109a37 0x347e0db853e9a3b))) (q (q (w 0x314a664c7271991 0xfd43964d21873a 0x15c5c14d238d9e 0x2ffc072817a9a4b) (w 0x4d44e38b1297ff 0x13dc23049c7882e 0x349e0d2863888c3 0x133218dc3190635)) (q (w 0x9d422e44cd834e 0x1a4e277869288bb 0x15c2213c4f1084d 0x61c3084d2989c6) (w 0x34ae1f583cc8c23 0x6da696c0351739 0x1c6964d2f81be 0x324e649874c9a5b))))) (q (q (q (q (w 0x1bac698c5970db1 0x34d6480881e9a67 0x1c3469bc5970df1 0x1c242cd86f89a73) (w 0x1b642ce86e29a77 0x34fe25387ce9a7b 0x31c20c0c1811525 0xfb448f4d4183f2)) (q (w 0x17962f287fc9a87 0x351641684770e11 0x6e24c8c1df1321 0x7946244d4784fe) (w 0x1f3c23887d29a93 0x352e4ea86788f9f 0x1b4437281830e8d 0x1f8463387d28307))) (q (q (w 0x2c361a08b0c8da3 0x1f3246ec1cd11b9 0x11c46554c679942 0x1cea650c76f18ba) (w 0x165c5a64adf95be 0x165c4274b45968a 0x165c3ee4cab8fa6 0x20bc238884c9a9b)) (q (w 0x165c3f04d4f90ea 0x1f3a6a9c8771aa3 0x32ac6a984710b9e 0x1f4c61b87cc8b9f) (w 0x206c61b884a9aab 0x1f8240dcd550b36 0x166c6a24c378f9e 0x212a69fcd3f15a2)))) (q (q (q (w 0x355e3e98d558b36 0x29726accb131085 0xd0457e4d5b831e 0x3a404c8c389abb) (w 0x35861058aa89abf 0x342620b83a11a11 0x237a6b1c3a11455 0x2f1460148df8a82)) (q (w 0x136a601cc9b04a2 0x111468c4d6580b2 0x8b414180e30aea 0x38c4c44d198836) (w 0x33b4378873c9313 0x67e0cf86da9acf 0x1ee03e815500f5 0x320aac12f052d))) (q (q (w 0x1bca6b4cbd90346 0x4cc5ee8d6b8342 0x359c0bf8d6902f2 0x5560bf8d6702aa) (w 0x35b63e481a10df1 0x35be13f80e311f9 0x5fc06c8d6902f5 0x273c0f48b069ae3)) (q (w 0x25ec6b84d7381aa 0x35d606e898c92f7 0x2a8a4bdc17f12f5 0x30fc6b84aa380ba) (w 0xb1c05189e69aef 0x16e02d8c5e9af3 0x35ee2e485af0949 0xc04272803b1556))))))) (q (q (q (q (q (q (w 0x20f26becac505f6 0x197a6bfc2fd062e 0x32645e9465f8962 0x14c43b24bd38602) (w 0x6b2298c3190cc6 0x25ec0aa4d8180ba 0x77c125869a9b07 0xc5c09d80311576)) (q (w 0x85c49283010626 0x16943ce424b8502 0x164c3f94d859abe 0x1fa45ce83a11b0f) (w 0x197e3f387f70cbe 0x20f26bec2811af9 0x334a41ecd7f0422 0x1cf40c3871b024a))) (q (q (w 0x1c6be4bdd97ba 0x35f618c893099a7 0xbf417d827f036d 0x172614085c89aff) (w 0x362640f85951021 0x1c425d0cba110bd 0x32da6c5c1330252 0x48433f4cb781b2)) (q (w 0x164c4364d8d825e 0xffc2558b009b1f 0x34f2580c4a9094a 0x26bc1ef83f50176) (w 0x67e0cf86fa9b23 0x364e3b0859d0ee5 0x365605581ab01f1 0x365e47782971b25)))) (q (q (q (w 0x1bcc32c8cb702ed 0x2b7c2618a74996f 0x6a6cbc2971b2e 0x3666234847108c6) (w 0x1c6c06c81950df5 0xc40bf811f02f6 0x3336666873c9b37 0x2e6e0988b9b1319)) (q (w 0x367608f80d90ddd 0x5ea6cfc12b0e21 0x23ba6cec0311b3a 0x282a6cecd9d1b3e) (w 0x105462f837314de 0x21b42ce883f10b6 0x1f742cb88730b36 0x14c432f871a9b3f))) (q (q (w 0x2c0232fc00719a6 0x166c3f487f30742 0x1f9c32f87c90b3a 0x18c0be80b7111a) (w 0x2c5e10b8b168cbf 0x368616d87991a2d 0x26bc4798cf118be 0xe7440d8d069b47)) (q (w 0x6c6d18b010742 0x364578865f162e 0x18c0be888d016e 0x32246c3465f805a) (w 0x139c5e887f703be 0x2c5e10b83010502 0x14ec0ef84f91079 0x30ba644c2171912))))) (q (q (q (q (w 0xbf4181832704ae 0xd412a4d87842e 0x306c2558da3894a 0x2cec6c386291276) (w 0x17cc41e81df0c3a 0x139c58b8c891742 0xc0418983170502 0x22aa58bc21705fa)) (q (w 0xc9419482991396 0xb142ae82c90b1a 0x2bf40ec84ed13ce 0x13b628d88891382) (w 0xe84252821b16f1 0x166c3f487f316f3 0x345a6c3c7c90b3a 0x237a6c8c3e91b22))) (q (q (w 0x237e2ad855504ae 0x364426b867513a2 0x36964d788f30a36 0x2c041d0839d1035) (w 0x36a65bc8ce09b4f 0x96c281866b1839 0x16ec301868503b6 0x16e42e182d905ae)) (q (w 0x314447285910b6a 0x274444d88851112 0x19bc33a86731132 0xe7466d41db8a36) (w 0xfa425584a50742 0x76a2dcc4d709a6 0x8c6d380cb018a 0x11b469d466b8b72)))) (q (q (q (w 0x298c46748859a72 0x105c2af886f10be 0x76423284670a06 0x37427682c50682) (w 0xb6c335801b110a 0x146c47285910592 0x19ec31580070556 0x19cc44d866f1132)) (q (w 0x2de468345b98b72 0x361c6d28da90b72 0x226444d84ec8b73 0x1aa434f86a10c56) (w 0x374232834111be 0x23cc6c88cf10a36 0x3132276c007135e 0x139c437866b8436))) (q (q (w 0x221406e8d99082e 0x11c4240801b09da 0x2c5c6c385b908d2 0x20622dcc02d0cbe) (w 0x197e1ef83e91462 0x15d2350c2571789 0x234c2f94885881a 0x4cc094813b0496)) (q (w 0x1f92444c0370072 0x5941ff84711446 0x150423685050fce 0x1fa43f987f70a7a) (w 0x1f242ce859b0b2e 0xc401c87ef1112 0x2c0a282c51b006e 0x13ec41c853f1556)))))) (q (q (q (q (q (w 0xe409d888909ea 0x13b400d4889806e 0x369423484710902 0x76c1318cfc89db) (w 0x2d2c06580c519ae 0x1394670886f1036 0x22c42ab41db8556 0x14f429f854109b2)) (q (w 0x95c0ec81df03b6 0x6c5e2825502ca 0x22642c441db8a36 0x28c41a083df1382) (w 0x206e018803907ba 0x105c59782bd144d 0x139a458c4e510de 0x206c458853f08da))) (q (q (w 0x2f1412a825703b2 0xdc0188039000e 0xb4444850509da 0x11c40ed481b8b72) (w 0x13b409a881b0036 0xe401180070a0a 0x16e444480370062 0x95c3b341db805a)) (q (w 0x4ac5e285411376 0x341c479865f0a7a 0xdc44481db0fe2 0xb400385b90072) (w 0x13b66ba86f283b7 0x864282c27f0601 0x16542e486788b73 0xc022e4c1bb0ee6)))) (q (q (q (w 0x14ea32fc1b9036e 0x6dc379c5730b42 0x165c34e86790372 0x206e0dd87610b36) (w 0x7140e480ef05c5 0x206a276c4ed18a6 0x77c554465f8cbe 0x2aac04e84fb160e)) (q (w 0x164c3fb48b194ee 0x164c38648d38fe6 0x12ac0a888df8e12 0x270606a809d1426) (w 0x270415f82c90d49 0x77c469847104fe 0x17cc66c8ba11552 0x139418183171162))) (q (q (w 0x16e46bf83011932 0x16743f449c184fe 0x3682581c7c91447 0x35404e8cf11532) (w 0x2c5e67782830096 0x345c44c803f14ad 0x231c2c883470d6a 0xb1c16181d90592)) (q (w 0x12c1418b03162e 0x231e238851b19de 0x107452bca4b0945 0x1fdc626c283162f) (w 0x21ba67ec7c90b2e 0x319a6bac4e5117a 0x134c33789a102a6 0x128c1c2839b0956))))) (q (q (q (q (w 0x364605182830952 0x150469983f515c5 0x59429c84ab00c2 0x2b8e273839b13aa) (w 0xd1c4eb8af51565 0x165c3e64af587d2 0x2b8c57a8c669b43 0x364458b8ae389ce)) (q (w 0x6c23888c71aea 0x2e82463c51b1382 0xc5c0ef8aa91162 0x2c1c1808c9909ca) (w 0x38c13f85b91afe 0x106c54c8a269383 0x38c677804b0506 0x12a41cd8a26962f))) (q (q (w 0x270458b84191aea 0x22c44344b1781c6 0x139443283170b26 0x16e46bf83011932) (w 0x168c2514c6784fe 0x165c62688689aeb 0x231c63387d911e6 0x76c016865f162e)) (q (w 0x2c5e66787e8918f 0x29c2633c52b1531 0x29dc1ff81b50d06 0xe6c64246838376) (w 0x1a7410c8af50a7e 0x196434186790b26 0x24d42e48471026e 0x172628d81bb020a)))) (q (q (q (w 0x1dac01f81b90ae5 0x165c34e867915ea 0x172423887610b36 0x19b428d84ed126a) (w 0x2f9c15f44ed8376 0xc5c27c800b03be 0x864561853b0626 0x2b0a15fc4e70be6)) (q (w 0x23e427282190b4a 0x27c09c82bf14ee 0x22e215fc0a10132 0x15e40ec82c909b2) (w 0x15d416382c30aee 0x33bc571801a8b93 0x169c29c468390de 0x1a0c513839b1202))) (q (q (w 0x17242738cef10de 0x2b52341cd990a36 0x26ec2ba82c30af2 0x23cc2cb812710d2) (w 0x366434187f10fb2 0x27c04c80a1057e 0xb40ed88c709da 0x66c0c8871083b7)) (q (w 0x32da341cccd09db 0xc6429886630322 0x5544bd80ef0d06 0x6443a0453182fe) (w 0x130c25148b98fca 0x1fc40c8874c918f 0x26ee18c8d7e926b 0x5544bd81290d05)))))))) (q (q (q (q (q (q (q (w 0x66c0d086ee82ab 0x1c6b88d9b023e 0x2b560c8865892f7 0x2b8e3418bdd024a) (w 0x206a56acad50ec9 0x35aa14bc29711ea 0x172240dc7651ae2 0x172667788f30a36)) (q (w 0x27c04c80a10262 0x360c14b897b1036 0x36a4477429782fe 0x1c2988d870322) (w 0x64467e8b028a63 0x14c432f89bb1b2e 0x2c0a298c68302fe 0x4ac6ce865f8322))) (q (q (w 0x5560a0817f02aa 0x26405081270b91 0x5545718ad5013e 0x359c34180ef0a62) (w 0x55601681db052e 0x139c4398c891b1d 0xa5e10b83010502 0x166c41f8b7910d9)) (q (w 0xa5e14b87dd0b3a 0x139443688b116a1 0x16e418983170602 0x14c633e8d7f04fe) (w 0x165c41f8c4d10e5 0x19f429887dd0b3a 0xa5e0aa802d052e 0x14c623484631a9d)))) (q (q (q (w 0x172644482bf0cf9 0xc9c40dc3471141 0x20740ec84d90612 0x14fc396882f04ae) (w 0x11b45e28d9f04aa 0xe401880370256 0x167441f8867000e 0x166c436859710e6)) (q (w 0xc244a7446d8fba 0x14c439685790592 0x28409385750586 0x11b433e809f0132) (w 0x16742cb883f10e6 0xb414b85c90fba 0x1d4214bc1550fea 0x66c0c8872d1aee))) (q (q (w 0x1fd414b817f19c6 0x58a0aac02d02aa 0x18c4464297853e 0x1f84669887688db) (w 0x21c2298c59d0b2a 0x21dc5ce85930742 0x14c4421800719a6 0x21fc1fa893e8b93)) (q (w 0x317c02d80670dda 0x35943d5405b8ff2 0x24fc12b82610dda 0x1cc402d882107d2) (w 0xe8425284ab0986 0x210c2e487e115a2 0x1eaa02dc7f90a62 0x33942ce87e10b72))))) (q (q (q (q (w 0x22c2298c6811086 0x21c42c988770626 0x8d43d585b909ca 0x1a046bf827f0602) (w 0x17260aa887500b6 0x208460d89a302a5 0x12a425583850736 0x2b446a9841d0946)) (q (w 0x16c34085310b92 0x55443588751066 0x1f84562887680b7 0x210c672859d0b2a) (w 0x164c1fc88708a63 0x17261ce8a2b10ee 0xbf4140821d1745 0x164c43b487f85f6))) (q (q (w 0x2dcc2518871082e 0x1bb41a287aa9143 0x18ac193825704c2 0x22842558c1b0cf6) (w 0x1724410887f0606 0x358c6a945c98a62 0x14c629885c915a2 0x35622e4c9c11add)) (q (w 0x17243f08d530b3a 0x16c298868101c6 0x5543fc887510c6 0x4bc099868080b7) (w 0x172644487aa8a63 0x172434082bf1ae5 0x1d54419848d0e1e 0x554421805b0a62)))) (q (q (q (w 0x1a0415f8d6e891b 0x55402d848d0b92 0x4e409d8680857f 0xafe02d8155057e) (w 0x95c283889f064d 0x95412884d903b2 0x20841a387ab0a7e 0x1236435883318be)) (q (w 0x105405b80dd1a11 0x128419b83731466 0xc2424684171416 0x4d409587550e62) (w 0x218c01c8031006e 0x206c19243738ff2 0x2a6416481d91042 0x1fe441982c3058e))) (q (q (w 0x12fc480448d90d6 0x8b468c8a27119e 0x1cc426c8309091a 0x26405081270aee) (w 0x210c1b98681013e 0x2b446a9859d0b36 0x218c02d82bf0fc2 0x1a0202dc1550ff2)) (q (w 0x1bb43aa8c3f099a 0x66c0d181910e62 0x5543fc805b02fe 0x55601d8b8080b7) (w 0xafe2dc82191811 0x35fa16cc2d91371 0x26641d243738f42 0xde407f43a59326)))))) (q (q (q (q (q (w 0x2f843f240ff86ea 0x21a42c9886486f3 0xe40188164891b 0x112c09a8b9a8b93) (w 0x27c05085768f43 0x1a742cd87608f57 0x68c0d086cc9037 0x4cc0cd8d8c8d9b)) (q (w 0x4a4571487f97ba 0x197c47748898d06 0x227e0cd867e8cbf 0x32d438d81990db5) (w 0x1d2c0c887ee9143 0x25ee0718b129163 0x94c12a82011ac1 0x224e09a88929373))) (q (q (w 0x22124ddc2170601 0x106c2bb48858b06 0x4ec5ce49c18506 0xe5c2504ae3800e) (w 0xb1c06c82e295eb 0x7140da81b918a6 0x4ec2524b798392 0x28c42524b81872e)) (q (w 0x143c55b4b9b873a 0x2bdc0dd8b748a1f 0x284a55bc35b1216 0x2bd453d4af78832) (w 0x29ec1d084a095eb 0xa2e413828a973b 0x132a5d1c39d15c5 0x278418044cb826e)))) (q (q (q (w 0x2f7623b86fe93c3 0x31225f0c0e10169 0x31360da8c09838a 0x2d4a644c41d01a1) (w 0x2e1c43c4b53826a 0x4bc099867c996b 0x333610b8938996f 0x5e2059c0970165)) (q (w 0x13e429c4ccf9406 0x9440164cd389ea 0x27d43d74ce384ae 0x1d142cc874e99fb) (w 0xd7e1af84649a13 0x22e44094d1981ca 0x212c0c887f29173 0x35860c887e89ab3))) (q (q (w 0x358e37181a30fd1 0x1d126b5c1a30dcd 0x35643a74d619ac2 0x1d140c287229adf) (w 0x2d9e5b387e89ae3 0x35ce3f981a10e11 0x5dc0b9811d0ec1 0x35b40d180db0db2)) (q (w 0x229a6bbc7c902fe 0x212a30dc61b017a 0x6743724d6b9ad6 0x20d2366c6cd0e0a) (w 0x249c5ad4d7f9ac2 0x2ffa6c1c05d099a 0xfa441f4bff987e 0x35cc4254d879022))))) (q (q (q (q (w 0x1c940c287469ae7 0x26ba6c7c6830fd6 0x255c0b54d9185ca 0x2ac06b80fa92af) (w 0x366e2d384009b2f 0x138c1e28b470991 0xcdc46b4d9d8802 0x24ec60d883e91af)) (q (w 0xc2416883250c52 0x210c3f487230f6e 0x12ac68c859d1022 0x241c6c88d9d11ae) (w 0xe2c05b835e9b3f 0x1d14652883f07d2 0x235c6cf859d1022 0x241c6c884ab1b3a))) (q (q (w 0x13ec143857286bf 0x346459b81d509ea 0x2774133807e9a33 0x1fd2080c10102b2) (w 0x360a0acc7e507d2 0xb43818d3d034a 0x146c1e188d904c2 0x210c168883f07d2)) (q (w 0x2c0c2ce8d170d96 0x12ac6cd805b11e6 0xd7c4838d9105ca 0x1d041f4875084cf) (w 0x367e16b85ba93bb 0xe2c1758111064a 0xd041a58465016e 0x15042a384d915fa)))) (q (q (q (w 0x274412f825b0aaa 0x19d41e1862b1132 0x306c28d867b0cde 0x20ec3a2883f07d2) (w 0x1dc440888430fd2 0x12ac2ce87ff106e 0xd7c1338d9b098e 0x1c8a088cd91120e)) (q (w 0x1674133c7e90336 0x34621a5c9070222 0x13e4458840117c2 0x40407d435f966e) (w 0x7c6c1805b112e 0x2d9c6b18d6101b6 0xd2c1af8d9b0b3a 0x5fc6c882e5120e))) (q (q (w 0x67c3f541018222 0x166442c41118d9a 0xd2e47187f4833f 0x1edc06e8b5703b5) (w 0x18ac19282c905a2 0xc24269867b005a 0x20d4391883f0336 0x12242ce88430fd2)) (q (w 0x110c23484ab11ae 0x30ac4d741db8202 0x1c0c16d88d91076 0x2cdc46783e916ce) (w 0x210c3f48835107e 0x131c2ce88391022 0x40608082e503b6 0x76e13d820b0d8d))))))) (q (q (q (q (w 0x3c21afc3eb15d9 0x76c17d40f18cc6 0x35dc39d41db85fa 0x10063e487d30322) (w 0x220409281b705f1 0x1daa078c66301e2 0xd7a244c129024a 0x1364526435f831e)) (q (w 0x95c1818bca8a8f 0xeec4cb483b864a 0x110c57443bb878a 0x111c47c43c5887a) (w 0x6343254443887a 0xeee1dd802c888f 0x2fc2325c21b1a1d 0x97c23c847d0c56))) (q (q (w 0xf0c368867b04b6 0xea43ee851b1836 0x1f543e6875f0956 0x1c640cd87e10f96) (w 0x4046ce87d90fa6 0xea41e284c88753 0xb444d788d71b3a 0x4043f087ad0f92)) (q (w 0x337c14c830e8753 0x18ac44d83250da3 0x19ec339825b04be 0x1f7428d8c1b0786) (w 0x12ac6cd87d90802 0x26bc3ea87cd0ebe 0x1eb43e482d10fa6 0xea40a081010fc2)))) (q (q (w 0x67e0cf88388753 0x270a200c5990fe5 0x1a7244bc05104c2 0x18ac1948257186a) (w 0x21b44258c1b0cf6 0xb42d583810b32 0x212a471c2d10956 0x2ba63958a4d8336)) (q (w 0x2d6a471c8e30b32 0x95c1308c35001a 0x18ac19485ab0702 0x66c26a867b0f36) (w 0x1c8c41f883507d2 0x12ac67282d111c6 0x11c7 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,14647012050793696149510),(4,1026919682631073931),(5,1026919682631073939),(6,788217355763310608),(8,8296332496021207130562548075782162),(13,1753174),(16,954875282531164297),(18,12215115830),(22,174),(31,134706483552362),(33,932341891634380939),(37,14631256171),(45,15436537953),(53,8966090515553747280019),(60,29319845722916825407619104),(61,62871116281940435107168392),(69,3813882065134531181969828853543102339344777250),(73,843872),(82,64383048328715367900954771),(86,1697910392007360544),(88,1094492921246490777),(89,954879131560116373),(90,1094493471136465043),(93,1058460275534078091),(104,990912328638914707),(120,1094478076094832797),(126,12618090910408166268950),(127,7416487435122425118868),(128,8966113035201688485947),(129,11409866894),(135,711654509138894875),(136,10201727009),(138,117570471175457090184601610),(141,1825580289944514897476308764278790),(162,1589806406348177440),(167,212523165492200682788326650029407069528578917757329434),(168,4464548965583463874585),(169,100949475365906288218857546),(170,114363102224523),(172,113256207884352),(176,8117346603139205382289),(178,1035945575932575886),(180,1967611635298214628990811881299983),(185,5866771764703841624203),(192,10551803339584254976022),(193,86871888756769),(207,15705350362),(218,11208376458),(219,11476811914),(220,12013682826),(221,15234908298),(225,14905419600110310195234),(226,11342594186),(227,11611029642),(228,12147900554),(235,1040455770481934478),(237,73450656103665879947215002),(238,1324114368224616454),(243,100067236446375),(244,126456253759655),(245,126456052383911),(246,126456052433063),(249,463044587274578749402435633206),(255,128104850071694),(262,73448995856160252103032896),(265,129207784399021),(266,1058472916629209118),(271,8707921672960638042284),(272,1053937981860438154),(273,8633913992245169733770),(274,1053944579064422538),(275,842270998598623371),(277,100065759207481),(278,1094493471136735379),(283,1058439931279917086),(284,130307833036971),(293,601707774764319385980985639051),(307,981870487184031777),(313,11289920815357093109778),(323,837769598330101906),(324,1089971177462849682),(325,8929264587446643253417),(330,123615100291544634567647238),(331,66497856869826268782346380),(342,932353985255563403),(347,12416606375),(351,8670811988390866796682),(362,11806208973589042167833),(364,11806461178465904492561),(368,1040455773099507878),(391,247606446115881701997610811420),(397,103915124400186),(401,1058459723698135179),(410,14499591248083033849922),(418,842269899086766219),(420,1094503917571096746),(421,85769423659067),(422,1094495119531794579),(423,1058466873409659027),(424,12027736546106405347334),(425,12027736550504451858438),(431,3579082724901046706193),(441,846779546565206170),(444,1035945575864393792),(448,1094478076094701715),(453,29319845686869884500394006),(454,12175328519691929477130),(460,788217906391629969),(466,70729687633364822512582806),(468,73450397984372232077918390),(473,532377691032703401500782886926),(475,6775144348107096136484854834585618),(477,129207449002171),(481,34155991763780352463994912),(482,8486497687635838484680),(490,12323339334091253866510),(498,3579060206902842753046),(508,1058472370967634059),(512,15704219712),(516,12470512453668838203410),(522,1058466322915647630),(531,32947139713123221101887532),(535,8966104026902922125513),(537,1058448728716075162),(541,1094503917571219669),(545,1094496219781619895),(547,10551893430268634284049),(558,8966135536155247419546),(560,1094502817254269082),(566,7932924206644854997131),(567,1292624905967648790),(577,2434136767347830231678982132613144),(580,927844338112880718),(582,133056612319334),(595,837753099548024890),(604,247616118703174372530829410332),(606,1026942225773822109),(608,16926990841650492131713038),(610,8929066404873044705419),(613,986391685037818015),(614,87421711687819),(615,8670992146122004381841),(621,1058442681200525451),(622,1040432681274704047),(623,194621209395299),(624,16242262243),(626,15705358563),(627,16242229475),(628,16443400371),(630,711654509541597217),(642,842273747041992851),(644,1058470169058599051),(647,127008761389254),(654,29319845722928921377816598),(657,2271889873848535090615370251567138),(658,13282196222757367775272),(659,1860102650487038022),(660,15638003880),(662,127008761110703),(664,102815008776312),(665,500915750973232424705161973518060919259202),(666,130305953980587),(667,8670992152169519866010),(673,129206509478058),(674,927841585306673206),(675,8670879544034477555811),(679,130307833036972),(680,851282596369686674),(704,1675403390463148084),(707,134706416484532),(708,1020099166546597742856454406176),(719,1837531327244222522),(730,14351864145614343323654),(731,120407194820704),(732,8670811988390866796691),(733,14315123789751604543522),(734,2312442300355490579888528234397714),(735,14942159955973048975366),(736,824246703410585742),(737,15089733908562725388294),(738,15089887040847405711394),(739,3449143),(740,1035945575932190859),(741,3514655),(742,3547423),(743,133055269781593),(744,1040440377856114857),(745,3514641),(746,931000429492393648415188647990),(747,3318037),(748,3350805),(749,7674777867757640859787),(751,3449113),(752,3514649),(753,3547417),(754,188030850195478),(755,3416349),(756,10604380193),(760,299615645646426784365235789894),(761,16242262234),(762,14499591230488700059682),(763,14794739135668052885538),(764,1396207697397170198),(765,1783488131715776570),(766,111611974123661),(767,114363102445583),(768,10884029392041627942946),(771,96768768655375),(772,3186995),(774,282270278373146871828672757766),(775,2892087),(776,3579078221848289452046),(778,3547447),(779,3383611),(780,129207314276491),(781,19647258425742143007178777),(782,932341341543014539),(783,9799024707),(789,3547457),(790,3187015),(791,1324114368224616471),(792,3252579),(793,827043686533867342118183862342),(794,14942313105852063088706),(795,15052993570294320398402),(796,720663362091032723),(797,18777373921608664497711995048570707974),(798,116009685147786),(799,3318087),(801,3187019),(802,8929066404872709161106),(804,3318099),(805,71032767692543465094471831),(807,3481935),(808,3514703),(811,3187027),(812,86871217618974),(814,986391685037965469),(815,981886983952146465),(817,846779546028187787),(819,129206173704365),(821,1058470171944280203),(822,126453636218982),(824,127008761258150),(827,1058449279075721355),(828,133050705985650),(830,9799024752),(831,85771705991196),(832,9799024760),(833,86871888371745),(835,1058459725644046478),(836,1504311682318065678),(837,10588940058399664103456),(839,8966176092743230144678),(841,297137347494716228791800496162),(842,1094478076094898315),(843,1099011912090706067),(844,129205166907531),(845,1094477526137757862),(846,128652659474538),(848,788223403681267761),(849,36574286156395326617550880),(850,36573843362462369485094944),(851,12987485162342346924063),(857,4316799350066922192914),(859,454634856505781752285016908601761049657410),(860,1090000867430719627),(864,122408203798455938494070850),(865,128657491673142),(866,133604757094517),(867,1026919683100868776),(868,11806208973589243494429),(869,119859251167286),(870,83572547919905),(872,511822898926746058105587992600947309428764),(873,1053937981860438171),(874,1058459725644292241),(880,153824247165813226898073070772647151149090),(888,711652310518341665),(889,1094503917235355818),(896,15237276345301798739990),(905,539798683541831705747122258066),(922,128657223270486),(923,10201276503),(939,1094477525197996179),(940,113810124980367),(942,100065357152310),(944,102264380407866),(946,9799024704),(947,34156139261156903793066016),(949,113259496685646),(950,995409330659524750),(951,963869287847886934),(953,119856566452314),(955,9799024736),(958,8966144560947828834443),(960,4464634531228745654297),(962,86441553801710807428620317),(964,11437373169657520111647),(966,133605831123122),(968,819708463931842614),(971,851283146058317978),(972,299615645461932311582263738393),(974,1099011909875818634),(975,1062978718233125003),(976,986406528176349339),(977,102816485294234),(978,819754099772031030),(981,133605830647955),(986,71032804635591001771688075),(999,963872582959571002),(1037,128655343894666),(1043,1040455771153162409),(1044,1094503917570941109),(1053,792338148881836433322239467552),(1054,8412557571358463312011),(1066,1035926881885814886),(1079,16242262202),(1084,1094495120471548102),(1085,968367938397724810),(1086,871575682010008341325995057232),(1087,842260551895359521),(1088,133603213598858),(1089,12322934001327489499206),(1090,133605092925618),(1091,103366643826715),(1092,842260002139545633),(1093,125359158403281),(1094,968374535870169230),(1095,113813011112078),(1096,120409073991837),(1097,986402128519151755),(1098,11437526296992653131814),(1099,279798327561762279809043578897),(1100,3383655),(1101,3449209),(1102,1044962120431952041),(1103,5756041752415788605473),(1104,85771571437601),(1105,3383583),(1106,2629919),(1107,1445673074652561430),(1108,1058449279075868826),(1109,113652751966364216383176756),(1110,126451421356128),(1111,103916131229862),(1112,125904685375521),(1113,19647258394216945615585302),(1114,10201464921),(1115,87421510336545),(1116,113260301500449),(1117,1292568830941724704),(1118,1094498968963309715),(1119,1040450275608510671),(1120,2941215),(1121,1040456873416392902),(1122,837722313356206107),(1123,120410617389210),(1124,36574286196931022469922886),(1125,1094503917638443206),(1126,14631256176),(1127,1026940026482163865),(1128,3088671),(1129,16242262080),(1130,87421510402081),(1131,121510666248348),(1132,299615645461932312132019552281),(1133,36574286124865180886564896),(1134,8929061902373466005673),(1135,133056611680280),(1136,12986944725439260139551),(1137,40380047003049464851437863583584100407),(1138,13872496542763753201752),(1139,2892063),(1140,10551974489564368805902),(1141,14631256184),(1142,114363101405199),(1143,119859250970654),(1144,123616834470152191827386402),(1145,126458468450406),(1146,788217906391629963),(1147,3427974836415235819003942357270562),(1148,1099011913835569335),(1149,986375739837407374),(1150,1035928531555958934),(1151,7490080713748104462364),(1152,1058466873409683663),(1153,1094495670428688586),(1154,14630649915),(1155,14630518843),(1156,571996609764109550677930729494),(1157,1040450275608486035),(1158,24181431311140196295327758),(1159,1026937277300465809),(1160,1058443230822129803),(1161,8523422700980246069390),(1162,73450766883216111613165715),(1163,1058448728514674830),(1164,819740898450939932),(1165,133605830910133),(1166,1094475876802961555),(1167,12322888959833724805134),(1168,1044962122311065775),(1169,102815746203675),(1170,1094478076094898346),(1171,87971601735822),(1172,1445673074652528654),(1173,19647258394216945615552526),(1174,103914385440826),(1175,8560329705972183711912),(1176,846779545021571229),(1177,932341340871843994),(1178,1035914782559707169),(1179,932356186829086859),(1180,1035927981598785678),(1181,3514721),(1182,2892097),(1183,29319845686888028321480733),(1184,86322065391674),(1185,837756952402681914),(1186,1040449725382910154),(1187,120410416455834),(1188,981872139538481230),(1189,3383607),(1190,11812520078),(1191,36574286084320138514333728),(1192,2629943),(1193,19647073926779507122053142),(1194,1292563332980850710),(1195,16926990787607296603275286),(1196,3449175),(1197,2810143),(1198,26599578080272879938953242),(1199,3383639),(1200,23879015370781403396653070),(1201,2547999),(1202,26599578134329822517215302),(1203,3288653839),(1204,1040432131183337622),(1205,125359158419656),(1206,117659958714422),(1207,2892119),(1208,12214599737),(1209,932347937941610635),(1210,932341891634380959),(1211,14315123807345938333762),(1212,1094495670428459155),(1213,73450656243292862095245459),(1214,133606032556210),(1215,16309330098),(1216,103366643826827),(1217,8671005642625087815819),(1218,986391133402873998),(1219,12416557208),(1220,986407080079843475),(1221,716152614697943104),(1222,100615381467274),(1223,102815008776282),(1224,8670811988390934077609),(1225,788217356300238987),(1226,842269348257251467),(1227,1062978718233223343),(1228,932341340804694166),(1229,1094504467595583658),(1230,986406526632845459),(1231,716157562165067866),(1232,3383631),(1233,2892111),(1234,29319698112943135964528654),(1235,1094503917571162290),(1236,968388282987126926),(1237,2744607),(1238,2941271),(1239,15705260218),(1240,118211795427475),(1241,990912328639307915),(1242,1044962120432017583),(1243,1040432130981970062),(1244,68915671633582329186009230),(1245,842270998598467723),(1246,8929061886975671803965),(1247,842269348726947979),(1248,1094498968694874259),(1249,19647110820264355939139598),(1250,11678138506),(1251,8966104026349407748235),(1252,11806208971389213605905),(1253,112736502093620529255030818),(1254,1058442130840871051),(1255,842274297670213779),(1256,3481969),(1257,12654903332112488210463),(1258,120960977551507),(1259,34156139369260888915304480),(1260,716158662750707862),(1261,968361341596418201),(1262,927828391167139870),(1263,8634062630277010899082),(1264,66196621566123641020866714),(1265,1044962122311000233),(1266,1544801199621603384),(1267,8929061901822569136274),(1268,102816753819802),(1269,2028448957264014187361744988487686),(1270,2028404384168011861222355525255174),(1271,13872496542212319518776),(1272,13872496542762679066649),(1273,96720965453179301778620448),(1274,10201014327),(1275,12214255646),(1276,990912328639144095),(1277,71032730812578761746538634),(1278,129207784136843),(1279,26296202859679909463449626),(1280,1058466322848465038),(1281,129207784038539),(1282,13872496541113814548536),(1283,1058448728581857422),(1284,711635265403674654),(1285,1026941125658230984),(1286,986406529451647123),(1287,8634062628074900676755),(1288,19647258430258388293386262),(1289,990912328639144083),(1290,12987052816778589241376),(1291,103915594293390),(1292,96218677321870),(1293,14955417426364607916704153666395979791),(1294,846779546229530781),(1295,113259362132049),(1296,11678122033),(1297,14630256699),(1298,824254950418817166),(1299,1035946125889749142),(1300,972895730905194646),(1301,1094495120404332698),(1302,3449191),(1303,1040449725315760270),(1304,114363102093451),(1305,8412710711340798935190),(1306,8412710711340798976150),(1307,118211594494102),(1308,120410617782426),(1309,986406526565638286),(1310,99517681959056),(1311,11806461196059701379097),(1312,13872496542762007986201),(1313,102815746965555),(1314,3023159),(1315,1693488158186733624),(1316,34155733468823776722681870),(1317,133605495554226),(1318,1053900591283314717),(1319,932356186829086879),(1320,2373324208112046637570627813646370),(1321,1441253589946597408),(1322,720663361889640587),(1323,1094495120068591770),(1324,1094477526070509718),(1325,1094477526070542490),(1326,12987016787981636993041),(1327,34156139369260889183739936),(1328,1094495120471548054),(1329,129207314784410),(1330,1022417731398590602),(1331,1058466322915647686),(1332,12986944727638752886809),(1333,1400655221998616608),(1334,1094478076094660755),(1335,118211661480048),(1336,26599578134303431016529942),(1337,1589801458478759958),(1338,1094495670428213395),(1339,1094498968359362743),(1340,127007620407462),(1341,8634067138824709456076),(1342,16926990841650492131688462),(1343,932325396946477086),(1344,986391685037965471),(1345,34155733486843123370377230),(1346,1544788004408262688),(1347,29319698144468883111936022),(1348,1040449725315375251),(1349,121508585685146),(1350,26296534923593984359268377),(1351,29319698112917294823981078),(1352,29319698112917294823981070),(1353,10551803340134145040406),(1354,788225053955334286),(1355,1040449725517127830),(1356,1094490172064940138),(1357,827009236169709322316370542671),(1358,129207784661197),(1359,842269349196734606),(1360,936862535235395729),(1361,788217356233130129),(1362,708168201471936029885886365727),(1363,7637771781922016583734),(1364,1026919682631098536),(1365,1099011914909311159),(1366,73450582456301174027010102),(1367,986376289995956366),(1368,1040428282691272873),(1369,29319698112943136233275424),(1370,127000640020519),(1371,1040450275608486026),(1372,102815746965565),(1373,564566551012904980684949651611),(1374,13577312604388730871887),(1375,1058466323519676623),(1376,34155069322960886986653713),(1377,103366643761299),(1378,8966176068551893532811),(1379,12987052816778052313120),(1380,1765467131706925062),(1381,1067478470241165512),(1382,1508759207657734176),(1383,7674777879852000403510),(1384,15704998008),(1385,8929070911221921120426),(1386,711649014735183905),(1387,824251651682672790),(1388,69823878784447326914666650),(1389,222109201236019),(1390,120407731724443),(1391,133053390503966),(1392,1026941125658214554),(1393,8929210537655118815371),(1394,34156139369260888311283782),(1395,127008761233513),(1396,1053928081825734689),(1397,29319845686895725909377038),(1399,986403780672577675),(1400,14362542169),(1401,11437373169657520209951),(1402,8634067138824709456011),(1403,990912328974688403),(1404,10551929453568162258970),(1405,289712427268365160154757873716),(1406,13208413754460270772294),(1407,824256049930616982),(1408,542278793642921171429886263318),(1409,14631256128),(1410,1292568831210225696),(1411,842273746773524627),(1412,12013723786),(1413,968376736504135827),(1414,118761684787223),(1415,69823878784448976383066262),(1416,990912328102273183),(1417,8966144560948835467414),(1418,289712426013869455805281026054),(1419,981870487184056384),(1420,8412701699742960402574),(1421,8966135548799832473746),(1422,15369650290),(1423,87971601694743),(1424,87971601793047),(1425,8633913992245169840270),(1426,120960976576587),(1427,10552235715936553009183),(1428,34155991687204313848217632),(1429,10551785325185745502233),(1430,130306826453197),(1431,1094498968963571890),(1432,827042477460455760500823244872),(1433,15704260699),(1434,127558852821031),(1435,125359158263965),(1436,2744641),(1437,133056612122702),(1438,1094478076094898330),(1439,1094504467595583690),(1440,1040450275608436886),(1441,73450582456316567458594962),(1442,1089973376486047912),(1443,133605831139541),(1444,133605830860978),(1445,133605830877365),(1446,1089970077414260850),(1447,846853145309220565352855535686),(1448,16241262699),(1449,1058466873409265803),(1450,1058466873409249419),(1451,1040432681274695830),(1452,1044962122311327951),(1453,96217066487946),(1454,8043748777478558138458),(1455,1040455772025569454),(1456,14352192925980401221638),(1457,8523422704279586791623),(1458,8966104026352293486731),(1460,968361891486474387),(1461,1103511116020621519),(1462,10551929453568162258958),(1463,1040450824424702118),(1464,846779544618852499),(1465,1058466873409495179),(1466,1040455773166624934),(1467,8412701696994047139994),(1468,100615985447050),(1469,8670956114025108553867),(1470,129207314636939),(1471,846849518089030855946956030024),(1472,990912328303599755),(1473,986376289995833483),(1474,1062970472500002995),(1475,8523422700980582056135),(1476,8523413693780991590574),(1477,1058470171944542378),(1478,1026942225639629000),(1479,128657491869774),(1480,1062978719373934731),(1481,125908511481958),(1482,1044962121573064870),(1483,986404327542382734),(1484,120410080534685),(1485,990912328505090187),(1486,8117553796213143863435),(1487,963870386017198219),(1488,16242262245),(1489,8929210537655454359691),(1490,1089992620221554834),(1491,8043492070650799079567),(1492,8412557569709464420506),(1493,87421510402063),(1494,8043496572600890507354),(1495,129207784546474),(1496,13577312602188029493265),(1497,12617969311018801094687),(1498,120406858768467),(1499,837756402579406875),(1500,26296202859679909463449614),(1501,12322934001327489499150),(1502,123314123386407213708361757),(1503,73450914556265487358607560),(1504,986391134678106271),(1505,986376289995923603),(1506,792729753094414482),(1507,102816082649234),(1508,846779546028163218),(1509,846779546095444138),(1510,6899915550115629490349),(1511,810742502202261534),(1512,98967590600768),(1513,6899884020519587233856),(1514,842260551761551502),(1515,815247750492995727),(1516,788217355763310656),(1517,36574286124867380446691360),(1518,7600743172038122463310),(1519,1094503917571063974),(1521,1094503917638443174),(1522,102816753819818),(1523,101716571013289),(1524,8929066404873380405418),(1525,15705260099),(1526,129207784300717),(1527,842269349196808334),(1529,87421577068602),(1530,702645111263797276),(1531,981868288160776281),(1532,981886983817895994),(1533,8966153565948462940307),(1534,968374535870103690),(1535,7932924198398517813393),(1536,16617317571321613030285861654378921990),(1537,73450324183863695800156299),(1538,7600878270131204579382),(1539,102816485359786),(1540,1040455769877790858),(1541,1058470170803527855),(1542,932341340804628618),(1543,1058456975657263213),(1544,950362888018804883),(1545,986399381686542483),(1546,842269899086774417),(1547,129758144512139),(1548,8670996655768945770638),(1549,12987016787981905813536),(1550,13577348635934797389872),(1551,65289410570967669760229521),(1552,133055537987614),(1553,7490215850328657715346),(1554,990912328639144093),(1555,972895727415115923),(1556,15638143161),(1557,1094503917571219657),(1558,1094503367748239538),(1559,96768768655499),(1560,71032915316044996990574763),(1561,1040455770481959054),(1563,117660227149882),(1564,846779546028163223),(1565,4316911943906366947368),(1566,7600761199081552486428),(1567,824246703410618515),(1568,1094475325906346131),(1569,73448995838140904985714752),(1570,702614872478982169),(1571,792729752087707787),(1572,127008760987814),(1573,1094498966211584147),(1574,127008760807562),(1575,824246703410593945),(1576,206716307021912),(1577,101167351873674),(1578,927820695659610193),(1579,1089997561312190569),(1580,1053968764226060393),(1581,68915413334124902462111882),(1582,98967590600824),(1583,8671005660219421343883),(1584,8412701699739739078795),(1585,8634098664021563957402),(1586,1058449279075877039),(1587,1094503916161851570),(1588,8043492070650799120522),(1589,927828395059970191),(1590,124806650757288),(1591,8412557571359201657000),(1592,1026919682631073959),(1593,13872496542763753201720),(1594,1099011914909573335),(1595,123615100178952994481725446),(1596,990912328102273181),(1597,7674777882602323132555),(1598,1058466323049701515),(1599,8929246549407895470222),(1600,8043744286519219970071),(1601,960671696029296936800586317853),(1602,986401580642426958),(1603,842270998262898835),(1604,1094495670428229779),(1605,6863008500583537827867),(1606,1040432681274720431),(1607,66498483964537087903039633),(1608,8080516174183870578843),(1609,8486430102296889712670),(1610,8523364137141049614495),(1611,8375664084311025746090),(1612,102816485359770),(1613,1094495120404078731),(1614,1053941280395296874),(1615,846779546028318867),(1616,963869287847886937),(1617,927840490828922958),(1618,981870484633411611),(1619,15704998003),(1620,118761685925911),(1621,16241868896),(1622,8117382631936224346265),(1623,282270278483854357868694290438),(1624,106392187177829944342790176),(1625,133056611729438),(1626,601708682971479263127449272524),(1627,102815008776304),(1628,562165413741641321675455296180960576946210),(1629,113643491624268673533354039),(1630,15705260144),(1631,13208332681419566997542),(1632,6973711525362110013470),(1633,279803768724178326555963293728),(1634,927841584031473721),(1635,6715425585332478287929),(1636,810742502202245148),(1637,98967590600816),(1638,8486344547104015368331),(1639,8670987616130876784779),(1640,12483190848),(1641,15772459210),(1642,1026919682966642856),(1643,1053944579467083944),(1644,133056612188246),(1645,128656686399566),(1646,13873005512194010202168),(1647,13872987473606244515896),(1648,128655343992862),(1649,11409670193),(1650,15705260152),(1651,126458467803238),(1652,128655344189494),(1653,16241868891),(1654,83569393541151),(1655,16242131130),(1656,119859250921496),(1657,133055537938456),(1658,981883686357368922),(1659,1035889492785487943),(1660,12987435652984156684320),(1661,837753100084912186),(1662,100065759199289),(1663,1035894442332856384),(1664,702645112270495777),(1665,71032730817082911062605962),(1666,15704998000),(1667,128658297012326),(1668,128657491476510),(1669,8523418197380820164758),(1670,119310770569368),(1671,1022435325195247754),(1672,8929151952371149709393),(1673,1040450275608486038),(1674,1058470170803527819),(1675,119860593377358),(1677,8043618117555973234715),(1678,1040455771018895529),(1679,1058470170803191946),(1680,8080606261020429050002),(1681,702640713217220636),(1682,986376289995858059),(1683,87421711753363),(1684,1099011915513651410),(1685,12322861933837510909966),(1686,73148092724462484783751307),(1687,824252750724522122),(1688,102264246001680),(1689,133053390389264),(1690,73148683047312037197529166),(1691,102264782872600),(1692,133053390454808),(1693,128655343943704),(1694,119859250855952),(1695,1053959973032362073),(1696,1026919682966651047),(1697,100949475365900790123339790),(1698,8634040080387332194393),(1699,102816619585674),(1700,1040455771018879144),(1701,8929215044003524853874),(1702,12483190896),(1703,14362214489),(1704,12483231859),(1705,16241868920),(1706,15704260667),(1707,15704997984),(1708,128649974259743),(1709,12987016787981636984849),(1710,13208765039629923311714),(1711,64684468167423723828347031),(1712,981871586695659553),(1714,1058442681200550027),(1715,86871619936289),(1716,6457076578413041164321),(1717,1053921484755968033),(1718,837753100084658209),(1719,128653464518689),(1720,8043492070646436339745),(1721,128653061865505),(1722,134704872964250),(1724,8929174493463661822102),(1725,4969792060065956873201814122741906),(1726,102815075917981),(1727,119857371365409),(1728,6457085592759994351759),(1730,4929155428547909194838865291141258),(1731,981897974974726225),(1732,133055538380878),(1733,842258351797813276),(1734,842260551895695388),(1735,10604478497),(1737,119859250872458),(1738,55616380669045303061651592),(1739,65289927079803932852248712),(1740,945838393240854617),(1741,8966176092743700005070),(1742,601709892007988350497647607964),(1743,960678044181140015910979174434),(1744,113262180851790),(1745,66499000540932293811978379)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2457769 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x238c576c4010fd1 0x16ea471c3a9171e 0xc9412d825f0616 0x14c31581150652) (w 0x306c1c586110cf6 0x1d3c436810d07d2 0x16643bf88570e56 0x100467282d11666)) (q (w 0x5b2200cbeb1b1e 0x9cc082889512ce 0x18240db808114da 0xc2c5e585bb042e) (w 0x95c12d825f0606 0x173430a8329064a 0x306c3cd867b0c56 0x1d1441f883505a2))) (q (q (w 0x1dc439188430fd2 0x10046c7855d106e 0x40425588e3171e 0x1fca200c6c30752) (w 0xca23cdc72b0336 0xeec264483b9076 0x36741d483c511c7 0x20d21e2c8d70802)) (q (w 0x3c401644019666 0x21440c8875491af 0x1ee40c887389667 0x235e18c88d696cf) (w 0xb21d4c3c50752 0xe8c4cb43c5932e 0xc6426386630b4e 0x1c242cc8702898f)))) (q (q (q (w 0x5dc6c0817c97c3 0x343c20d898c97d7 0x168c4c08aab11f2 0xea44d782810b56) (w 0x1f4c6cd805a97e3 0x4060808bf10752 0x4045f8844311c5 0x131c01643a98752)) (q (w 0x4065f881010752 0xea616380e3036d 0x116205ac0d70169 0x2aec5d4444392b6) (w 0x238e028816e898f 0x156c2ac822f0d25 0x256e551802c845f 0x2aee02882611255))) (q (q (w 0x11ee23d847f0c6d 0xb223fc93d09ad 0x2fc612b8ba989ba 0x30d619383250592) (w 0x13840dd83150ced 0x35e462480a318de 0xed42ac4677858e 0xfbc337869f09aa)) (q (w 0x34664d58bba876b 0x5b26b1c09702c5 0x1c0744d778216 0x10dc04189ea81d3) (w 0x27ae20c8a96886f 0x5aa0fbc1f70d25 0x20e05c80f30106 0x5cc0bb811d0cf1))))) (q (q (q (q (w 0x66c39781a30dd6 0x6443a981a10e1a 0x133433c40b982fe 0x1cbc37580b901a6) (w 0x66c0d187530e1a 0x2e63fb81910342 0x5ce07d888b00fd 0x213a349c007188d)) (q (w 0x49c33c40b98172 0xbf410c87a8988f 0x360e0d3804c9b03 0xb46c8c2191431) (w 0x152c2c385b29b37 0x360c0af4d9d83a2 0xfa423f4d8382c6 0x4b460884229b4b))) (q (q (w 0x5ba612c319184a 0xc746ce4da78b9a 0x2d5434c8cee863b 0x102c54e833e8d33) (w 0x367642f896b0942 0x26926d4c3e9109d 0xdd453349a587d2 0x351c1604dab86f6)) (q (w 0x31bc6034dad83be 0x1fe2603c85f169a 0x257c22a4daf88ee 0x36ce35a83ff1b63) (w 0x6e207ec0fd0fd1 0x9fc6434db580ce 0x4e404e89de990f 0x93448882549b6f)))) (q (q (q (w 0x244610b82bd18de 0x6d26dcc4d70fd5 0x36ee16282c304fe 0x226dec2191271) (w 0x36fe10b8a1917de 0xfac26a89a31a55 0x1d603a83fc9347 0x5c21fec99913bd)) (q (w 0x42c4ff4dc18886 0x3716126802c9b87 0xb26e3c2190059 0x2462d4dc980d2) (w 0x372e4db802c98b7 0xb26e6c1e50059 0x19c01e4dcf9332 0xf61ce8a3102aa))) (q (q (w 0x358e0938d630945 0x33f26e8c0670059 0x2484016422b8456 0x26d64da802c99fb) (w 0xf426e9c9170059 0x25643278459164a 0x2db406685ed0bde 0x375e099883c9bab)) (q (w 0x27126ecc9390059 0x12ac26a49c596b6 0x2f40c489529bb7 0x186e0c4861a92a7) (w 0x1f926eec2191075 0x2fc22a4ddf998a 0x19045bf4de188ee 0x2a561078a949bc7)))))) (q (q (q (q (q (w 0x12a26f2cddd0059 0x22ec0b64de78736 0xca42a984d69177 0x226c310866f0b22) (w 0x24a26f4c5ed1146 0x82c54f883b009e 0x1a2634485149253 0x2ac412a8203009e)) (q (w 0x259c1594a9f83c2 0x37b60f5824c9bd7 0x13526f7c0a30511 0xa3c2de4df187ea) (w 0x163435f862b064a 0x37ce12f825b0d66 0x265a6fac3e909ad 0x148a6fbc549072a))) (q (q (w 0x37ac0b7452383ea 0x5bc0648c769bd7 0x1b4c17c4df982da 0x28421046d385f6) (w 0x5b221ec43d0936 0x5bc39c4dfb809e 0x37fe57e87f09bfb 0x38063fb85950fd1)) (q (w 0x16022eac5d50f8d 0x1ac4228842d0ac2 0xf9c1f186369c07 0xf9e584843287c7) (w 0x7ce2cc859503e5 0xccc20183b70c65 0x26844af8cb908a2 0x135c337859d0b36)))) (q (q (q (w 0x9746cf43b7868e 0x966193832504b2 0xf641ed83751719 0x128461184a28807) (w 0x2e360c286c88c67 0x2132611cb5700b5 0x367e0f28cb980b6 0x381609281290cf9)) (q (w 0x332a703cd9f0589 0xa8c1268be70476 0x381c10b8d9f1c13 0x95401883729c0f) (w 0x381e6cf82171c0e 0x381e703827f0cf9 0x382e16e82df1995 0x367e6cf8e07058d))) (q (q (w 0x37c33e8cb71375 0x8046174cb79b3e 0x5bc1818b049c0f 0x2f9c02783a91abe) (w 0xb2405b885b1372 0x1c2c65b87510312 0xaec15c8e070fea 0x2c167058ccb1b3e)) (q (w 0x30bc12a805904d1 0x38360e682171997 0x2f941d48d2f1abd 0xaec58282a31c1a) (w 0x2c167058d9f0572 0xbe2453c8a70649 0xae4582820b1c12 0x22ca582cd9f0576))))) (q (q (q (q (w 0x2f1412b87f5030a 0x1cb408287510606 0x2dc65b83011c0a 0x24aa459cd9f190e) (w 0x1ba43fa8751031a 0x13c02c825700c6 0xaf412a824d1a8e 0x367c05b83031166)) (q (w 0x9540188d469167 0xbe417e8cb7857a 0x29da459cd9f1166 0x1a6c0f2863d09ca) (w 0x2d446afc2170432 0x8644368d9f160a 0x38c33e48b39166 0x2d466b887e8960b))) (q (q (w 0x35c63f082d10f91 0x367e3fc81850e61 0x381641f81190fb9 0xb2676cced0fd5) (w 0x10544374e098866 0x10a42044e0b99de 0x20c2706c45708b2 0x217c05b80cd1226)) (q (w 0xe7c10d853e9c1f 0x1ed61cd87b49c23 0x384e1e783671779 0x21ba5b8c09916e1) (w 0x12f419f8a63184a 0x2a1422a44bd90be 0x107e25e841e950b 0x304225ec4130cf1)))) (q (q (q (w 0x304667784250632 0x21bc18c844102c5 0x2ddc25e83a1005e 0x217c59b841f1822) (w 0x17cc18c8d80883f 0x217c59b84a319de 0x16cc2a58d828883 0x107e20f8440897b)) (q (w 0x110618c86630f51 0x33bc43784c316a9 0x130c6a544418882 0x10644634b7799de) (w 0x30466778679024e 0x1ea40f285d10ced 0x11543a980cd0f8a 0x13c4af8869172e))) (q (q (w 0x29243378341068e 0x213c2e784d712ca 0xffc418885f19de 0x36a443980a3013a) (w 0x207c1c280b910e6 0x108c4378b770736 0x231c608841f0672 0x6ac60f441f99de)) (q (w 0x33bc623841e8847 0x33ec16d88da883f 0x33ac4a045d19a72 0xcfc4a08a628cef) (w 0x231c209876094c7 0x107c2cb8cef0cee 0x33bc4378ceb14c6 0x298e20f85970fae))))))) (q (q (q (q (q (q (w 0x19da07dc0fb1a71 0x1eb233bc41f0b2e 0x186c07d4b778c36 0x1eb40ab837b0c7a) (w 0x289403b807b04a6 0x24340108265009e 0x2b041f4802d1a66 0xcdc65581910fba)) (q (w 0x24b41818a630672 0x1f341c288c70636 0x130c33b84a50736 0x107c2cb8cef10de) (w 0x34e45128b768043 0x34cc48681ab009e 0x32ac56083e9005a 0xc0c010817f0fba))) (q (q (w 0x1f341c2831b125a 0x130c33b84a50736 0x107c2cb8cef10de 0x28fc49e88e08043) (w 0x1de6a98d3919f6 0x106450d85cf1491 0x32ac0c887610102 0x33ac0a080210fba)) (q (w 0x231c496875f0f96 0x12941cd87cd070a 0x33bc43784c30cee 0x1d82010c41f0b2e) (w 0x11fc51f407b9a4e 0x354c67d83e91ada 0x1ec69c87dd1956 0xe6c3e6802115be)))) (q (q (q (w 0xc0c4968677094a 0x165c67784c310de 0x48c6c14021883e 0x6ac1f485d080f7) (w 0x57c1cd804d0f9a 0x354c43784a502c6 0x33bc03d8adf0322 0x3ee2e88d5280f7)) (q (w 0x161c154894100f5 0x1f7465585790f92 0x165c67580210b66 0xce418e8337083e) (w 0x33bc261886f14c6 0x1ee1cd888e8043 0x1320abc5a10041 0x25c6b1815f0356))) (q (q (w 0xcdc26188c70ec2 0xce418e8ceb1282 0x21bc67784c314c6 0x842d4841f0b2e) (w 0x27bc1d784b8809b 0x33ac67d815100ee 0x226c2cb87cb0faa 0x354c16d83250c4a)) (q (w 0xca203bcd390312 0x19ec187862b04b6 0x3ec26b85210afa 0x1d7c3ea83e913ae) (w 0x33ec69c8d5305b6 0x250425240fb8b2e 0x1dc07d87cd0736 0x13465587c90322))))) (q (q (q (q (w 0x33bc2618ceb0282 0x1f742a08a6306c6 0x107c2cb886f0042 0x12f404b8760809b) (w 0x55c53183370986 0x13456f8123118e 0x107c2cb8cef10de 0x33d2010c0210b52)) (q (w 0x2b0a026cb4d0b2a 0x2f44e140778b62 0xe146074097859e 0x16a429d40fb8ab2) (w 0xc5c2638ab109ce 0x86442f8c650632 0x55e0b38cef0be6 0xc642208dad15a5))) (q (q (w 0x1bac1fa86110e5e 0x2d345f3826510e6 0x17cc10c884f1082 0x1ae40dc415f99de) (w 0x327c11e82fd05f2 0x55c0af831717da 0x55e67785f30432 0x41412b82d11175)) (q (w 0xbf463288770f8a 0x7340e88313180e 0x33bc2f9821902ae 0x22520abc84f0322) (w 0x9ac0afc2d114d6 0x301c17c88770f8a 0x213c0c881d10626 0x86412882571b22)))) (q (q (q (w 0x55c027891703b2 0x2fa2154ccef0be6 0xaa462d8bed18fe 0x217c0ab804f1b22) (w 0x55e67785f30432 0x2fa464f8dd716f1 0x86442f81cb062e 0x95c2588cc28553)) (q (w 0xc64558872f10e6 0x68c56184e70606 0x1bac0e28d8913f6 0x364402e806300d2) (w 0x17cc10c884f1082 0xaa4026431d99de 0x19e2154c5f319de 0xc4c17e8ac30266))) (q (q (w 0x55c3a9831d0552 0x55e2f98cef0432 0x48618c812105f9 0x55e70081570059) (w 0x65c3a281210e45 0x263c1cc42a9831a 0xaa43718d7f063b 0x17cc10c81570b2a)) (q (w 0xaa6700817f19de 0x16455884e713f5 0x364410c826500c2 0xfb407d83cc86f7) (w 0x107e018877281f7 0x265c2d488a91586 0x16244d08bbb070a 0xaa4700821907d2)))))) (q (q (q (q (q (w 0x20d441f8cef0be6 0x13c0ab85951086 0x3204467890a8883 0x14ec5f38dad09ce) (w 0xc5c2d4892b009a 0x1dcc56183030626 0x25242a180671842 0x20e402784411b12)) (q (w 0x16541548e010432 0x110667785f302ae 0x33bc18983170099 0x1edc65b8c22809b) (w 0xbe413582b702be 0x245c0ec804d1152 0x380410c84411b22 0x20d467785f30552))) (q (q (w 0xaa60ab85951086 0x3194371837b0099 0x20fc154825704c2 0x55c2ca8cef1c02) (w 0x98441f42a98be6 0x134700837b0dc6 0x55c2ca825718ca 0x3ea15bccef0be6)) (q (w 0x189c4e886211342 0x4142dc87b681f7 0x30843b9816d012e 0xadc6c4894900ce) (w 0x1b8c0ce8d91009e 0x165467785f306f6 0x228c1548cf302ae 0x13c15b862101f6)))) (q (q (q (w 0x17cc1bd86e31b22 0x55c2ca883f19de 0x8645f38dac812f 0xc0c454803115a6) (w 0x1b8c0ce8097064e 0x16540e68d9106f6 0x33bc2f9821902ae 0x25e15b82a919e6)) (q (w 0x22a40ab8595083d 0x86404b804d1586 0x2fb207dccef0be6 0xdee63781e509ce) (w 0x188439181930651 0xabc3a2894b0242 0xdec3db82cf12a6 0x9ac07d891703b2))) (q (q (w 0x20e404b804d05f2 0x17cc10c81570b2a 0xadc1548cf319de 0x27c5d3404d9c02) (w 0x3ee092815a812f 0x11520abc3191439 0x159c3c042a98ac2 0x146c41f42b78ac6)) (q (w 0x11c42b1858e86f7 0xd0c117441f95e6 0x136026802c845f 0xd0e16e82750585) (w 0x107a220c2571299 0x19944af86150d6a 0x128c2558bda883f 0x107c5d983ff0ac2))))) (q (q (q (q (w 0x11c46f48af9020a 0x3342218b6c883f 0x12f60c68aba88ff 0x1c143a3818919d9) (w 0x22cc3d345219ace 0x1fdc07e87e68a87 0x159e458884681fb 0x174650f8c551099)) (q (w 0x2dd4517839f09c1 0x1ae610c853a8cef 0xb23b9c9070fa5 0x89c63447818416) (w 0xfb41e747a792d2 0x7ec4f48aa89083 0x242e6af802c9163 0x115a496c9690059))) (q (q (w 0x2640bd49498182 0x15d20bdc0691266 0x26dc2e449e98b4a 0xee41ed45c9806e) (w 0x38c23343b987ba 0x212250dc35b0836 0x55463d4a1d8126 0x1a5c45882c682ab)) (q (w 0x296c11a82810f3a 0x1a5e47c80a1167a 0x16944c389b90da5 0x26e614085730b0a) (w 0xaec496805b1025 0x8d45b84a258502 0x1a840164a3f990e 0x5ac4518621064e)))) (q (q (q (w 0x4cc38f8741030a 0xc043b581050912 0x2dc3f28281190e 0xb0c181890b0913) (w 0x1daa350c281144a 0x1a84485c98116e2 0x1a861408a250586 0x624512c477129d)) (q (w 0x38c3a08579101e 0x205c3b58d2f0d2e 0xa0448583030fca 0x381c016476b9042) (w 0x328c16f86ff0ed6 0xc0c1518489046a 0x296434d82c91216 0x36e2244c2810d42))) (q (q (w 0x257c315866f186a 0x23e41ff84530cca 0x6c18187370b4a 0x73c4dc84e5145e) (w 0x1a5445780b705c6 0x14441b044538d36 0xb7c06e8c6d0a52 0x114c45b80e88a53)) (q (w 0x73c4dc84e5145e 0x223c1a0852905c6 0x874019803b07ba 0x5541ef82f5046a) (w 0x1a54457869b0502 0x1fac258838a88a7 0x14a639e87e90e36 0x114c18080310205)))))))) (q (q (q (q (q (q (q (w 0x1a4c01644538502 0x1884350c32704ae 0x1d1c25884d48ed7 0x1d1435086291276) (w 0x1dac451816b1b16 0xf7c34a83031b1e 0x4ec0998129020a 0x1a846c785288d43)) (q (w 0x41409481330276 0x2dc140815507be 0x139422f8a7682ab 0x31c2294c3dd02ca) (w 0x14342b9845d09f6 0xec1ee852903c6 0x296c56282350066 0x1a54140845302aa))) (q (q (w 0x78e636897c82ab 0xa0452d82351162 0x15ca229c2a303f6 0x7a222ec2810b4a) (w 0x11742868c6d044e 0x114c01c803107ba 0xb1c16181fb0546 0x556140869502aa)) (q (w 0x7a60dd85a50d2d 0xb2294c4f502aa 0x31b429486a1993e 0x13d40dd8697054a) (w 0xb1c16181fb02aa 0x1eac0da45298502 0xb1c294845d167a 0x6da294c1550502)))) (q (q (q (w 0x7a23b5c92516e2 0x14a43b5845d09ea 0x7a6244815582aa 0xb0c16384531679) (w 0x85c01644538502 0x1226125802c88bb 0x64c3a78c4f0e11 0x2782294c17f030a)) (q (w 0x7445f4480f826e 0x242e09d8678916f 0x18ac30a8deb0651 0xb4465d8de90d7e) (w 0x21dc62b809308e2 0x33405c887311a6 0x4e44854093891a 0x242c2d583729217))) (q (q (w 0x85c41e81df1b46 0x17cc4858ba1098a 0x123241ec86f005a 0x230c4b2897d868e) (w 0x251c1ae8b3b1b52 0x21cc5d084e1066e 0x12941c284a307fe 0x336442784711216)) (q (w 0x20f433c886f15ee 0x1f12461c8770be6 0x19c24dcc05b0126 0x32cc4dc867183c2) (w 0x213c461833f074a 0xbec64c8317169a 0x28c209809d19b2 0x138425184a515ee))))) (q (q (q (q (w 0xb42f9890b1742 0x104e41e867910de 0x28cc66c86710125 0x9e40518cb3169a) (w 0xbec60983a50f8a 0x16ac61c8c9f06e6 0x21bc016890b09c2 0x25ac25f883d0cf2)) (q (w 0x24e20985f31742 0xb21b9c47109a5 0x369461a43a58a5a 0x212c238805b10da) (w 0x2cec438830319b2 0x164c18c872b0a52 0x234c2f9813b0126 0x257c154441390de))) (q (q (w 0x61409b8cb28553 0x1cac46985f30a52 0x21bc04985930632 0x17cc5d184128a53) (w 0x544425441390de 0x4ec6d141518956 0xc0c0a8869d042e 0x77c585887111a6)) (q (w 0x21bc1898317193a 0x24c2c9802d0be6 0x1c2406e8ad68ce3 0x327401681df0ce2) (w 0xc4c0498593062e 0x273c0e2467190de 0x327416f86710826 0xc4c0498593062e)))) (q (q (q (w 0x25f459d441390de 0x146409b89991242 0x37842c880b71966 0x257c44d845108aa) (w 0xc942b086210c4a 0x237c6a282db129e 0x14a43388cd90826 0x234c18185f309c2)) (q (w 0x24c2c9887110de 0xadc4384413805a 0x104c3e08cd9151a 0x164c18c872b0326) (w 0x21bc46983030126 0x158c4f8884a856f 0x203c65980bd1422 0x21c40a88af70512))) (q (q (w 0x226c18985f3056e 0x1f0416783250c4a 0xc6439581930826 0x234c18180930b26) (w 0x1e20a8c02d10de 0xc0c255884b0336 0x21bc18c872b11a6 0x212a03cc0930b26)) (q (w 0x13c3738b3b1a56 0x2dc0be8aa31332 0x158c3108a111342 0x1c24181894f064a) (w 0xe1409b802d02a2 0xb4403c85f31622 0x24c2c984130f82 0x53203cc86f11a6)))))) (q (q (q (q (q (w 0x31dc2e180a70082 0xdb45de85d90b8a 0x164442588e109a6 0x226c49d80c90186) (w 0x18a46598a110bce 0x15f42bd86230c4a 0x253c19280790ac6 0x215c43882d1149a)) (q (w 0x234c18188070efe 0x32740f783190e56 0x1f044378313062e 0x24c2c981510826) (w 0x1e61a38dd48083 0x18dc26a83ef10d9 0x228c49d8df9177a 0x11e419286210c52))) (q (q (w 0x212c43882d108fa 0xc0c403877f10ae 0x1f0418c872b11a6 0x24c2c980410826) (w 0x2c3450842b790de 0x146c2af85630a02 0x226c4f1848d19ba 0x6c31086251132)) (q (w 0x21c41688471064a 0xc0c27081ff10da 0xc4c18b8c9d11a6 0x24c2c984130f82) (w 0x13c437804108d2 0x24c2c9884b056e 0xade5ea81c483ff 0x212c66c847110e1)))) (q (q (q (w 0x1a434e89df0832 0x32cc09b84c5056e 0xc5c64e85f303fe 0x54438484130626) (w 0x21bc02080930b26 0xc644698ae9005a 0x106049859310de 0x13a42d983bd0a9d)) (q (w 0xbec25184a50416 0x14b402d415185fa 0x4e409d869c83ff 0x21bc2f9802d02a2) (w 0x54604985930082 0x7145b884191465 0x21bc5d0841f0036 0x66c25f886d0082))) (q (q (w 0x17cc0a884c30e56 0x21c43e082d11096 0x54646980930b26 0xa240518b7107f9) (w 0x544659813705f6 0x2b4c10b820b193a 0x24c2c9886f0be6 0x212c27081ff0082)) (q (w 0x54601680930b26 0x5fc0c884cb1965 0x234c020886f0be6 0x71604985931096) (w 0xec4280836b0c75 0x15ec5948cbb0b22 0x337428d8c1d0abe 0x76400b8c49091a))))) (q (q (q (q (w 0x215c270815f0562 0x188444c894b10da 0x189c4e886251136 0x164c43882d10652) (w 0x4e40e440178126 0xa2617d898103ff 0x21bc2f9801704d6 0x1f040e6884b0082)) (q (w 0x5e46980930b26 0x2f2c10b81ff0be5 0x21bc020801704ae 0x24e0a881c5005a) (w 0x24c17d82790371 0x5c12b8bcb042e 0x544020886f005a 0x9d41444017838a))) (q (q (w 0x21bc2f98151002e 0x357c16140178082 0x2aac34b81ba8083 0x24943698041054a) (w 0x74442c80170d2a 0x24e6e684e48083 0x10415388af1556 0x351422a4041802e)) (q (w 0xc5c64e4151905a 0x10400b869b03be 0x4a412541c5805a 0x325a0ffc0170266) (w 0x49409784e50f4e 0x1a7400b81390f56 0x216417a81c503fe 0xffc0a841c5805a)))) (q (q (q (w 0x18842bc895f11f2 0x6246a28325129e 0xea43f988710e12 0xb2445882df0e9e) (w 0x85c6af8c9d1a5e 0x114c52d80b70416 0x5c181802d038a 0x29620a8c04110b2)) (q (w 0x82c64e81df0ed6 0x54449286950082 0x1daa020c02d002e 0x28fc11041518d2a) (w 0x13940dd81e5190e 0x71600b863d14ee 0x5c34d82c308ba 0x4ec41c848883ff))) (q (q (w 0x7fc52d898f1282 0x5c34d82c3038a 0x716020859905ca 0x1d143f48b51114d) (w 0x229a110c30303ff 0x196433f8765030a 0x263c4a082210276 0x321c082830305ca)) (q (w 0x166400b892514b6 0x2dc0e282c90082 0x6dc0718d848443 0xb41108017042e) (w 0x78e0f18aa88513 0x2892153cd7b0ae5 0x2f843f488430326 0x16bc4fc87231046))))))) (q (q (q (q (q (q (w 0xc0c00b85790ad2 0x36c431042b78632 0x210c0c9832508ee 0x1c8c4118be10fd2) (w 0x257c22a801a8763 0x2c043f543bd8c42 0x2bc41de83250fce 0xffc1d8817902fe)) (q (w 0xec15382b711f2 0x39406f81b70066 0x1042cc83190512 0xbd418180b70592) (w 0xa8c11a81e305be 0x71400b822102a2 0x8d609c81b48443 0x88452c84530276))) (q (q (w 0xc5c67a4289802e 0x2d22151c92517ca 0x82c0f281e309ca 0x5c1108a5903f6) (w 0xa24151802d038a 0x29640fd80410b32 0x10600b8221038a 0x7163e4859b0fe5)) (q (w 0x15e42bb8db31481 0x8866e682c083c7 0x13940f1c1e30ae5 0x2b4469f82db0442) (w 0x39406c801b1a76 0x5c0e282c3016e 0x24c5a442898082 0xa2400b81fb05c6)))) (q (q (q (w 0x272c29142a381de 0xc1c153c4390b02 0xc9419480f305aa 0x15743ed877f1ae6) (w 0xd8c07781c5002e 0x8a414c82a6856f 0xa9e192832901e6 0x5fc0ce8a550db1)) (q (w 0xadc2cd875f054e 0x1ad42c78c510b22 0x19944af862b0bc6 0x4d40e280170aba) (w 0x295a0cec363135e 0x1df40ce845507fe 0xb2427a81bb026a 0x39400d80df0512))) (q (q (w 0x5c4d782a3058e 0x78c27284fd0082 0xa8c16380e50036 0x67614482c9002e) (w 0xd402b8b990359 0x6ec56e817d02ee 0x16145a48575083a 0x26bc16381fb05c6)) (q (w 0x78e14480170082 0x2dc0728d3f0339 0x3be02080ef03c6 0x6c2388d55186d) (w 0x271c116898c833b 0x26bc00b8469033a 0x342c27241e381b2 0x35d2151cb2f082e))))) (q (q (q (q (w 0x26bc00b857515ba 0x24c2b942a78082 0x257c35a858f0af2 0xb1c0f182890592) (w 0x1040778d3b01b2 0x3644964093802e 0x336c44981b48513 0x11441448d07068e)) (q (w 0xa9c1ff841d0126 0xb1c0f182a30036 0x26bc0778d3b01b2 0x1045688041002e) (w 0x1d7c3e5811a8127 0x9c077c00f0286 0x20c07a80f305d6 0x17342f1832502de))) (q (q (w 0x29c422a86650c56 0x46a0f1c0bf0312 0x9c00781430ebe 0x20c07a80f305d6) (w 0x17342f1816b02de 0x2b442c7894f0d7e 0xffc19785750af2 0x122c00b80bf03c6)) (q (w 0x24c6708189135e 0xbac07740bf8082 0x5bc07a80f30046 0xb1c05b8d0f02d6) (w 0x1afc2e685e30106 0x2b440fd858f129e 0x15d42bc82a505c6 0x2fc00d8b2f082e)))) (q (q (q (w 0x122c00b81c50312 0x34ec0498ce1135e 0x2bd2041c2c90082 0x6ec1ad835912d6) (w 0x8b443c84f509ca 0x26bc00b8b2f082e 0x11a469f80ef8082 0x2fa041c0410106)) (q (w 0x34ec39a8d3f05b6 0x2fe02081c515a2 0x1afc3158bf10651 0x15d423485790b1e) (w 0x2cbc20b80ef09ca 0x7140c482db017e 0x33844d7801715a2 0x20c0208d3b0126))) (q (q (w 0x160c20885748107 0x46e4638d8e817f 0x35640c8859b0fa5 0x166c37341e3838a) (w 0x88427242898db2 0x11a4077819c8443 0x24b2077c04115a2 0xf6a153cb01016e)) (q (w 0x29ec08283571bf6 0x3dc1c142b78946 0x2884285801f00fe 0x2dc1a08969058e) (w 0x16cc22a84510482 0xffc20b85690e6a 0x139427a833f056e 0x253c1818bdb0956)))))) (q (q (q (q (q (w 0x17346ab88db07be 0xca412b86b512be 0x3bc2c786bf0c56 0xb7c16e8cd703c6) (w 0x5c05f82c9038a 0x20c11089af15a2 0x7e020809319c2 0x90c05b89690449)) (q (w 0x4141cb83bf02d6 0x16cc2b48ae11416 0x95c00f83370a9a 0xc0c31585cd0652) (w 0x163c4a784ab0d7e 0x78c27284f517b6 0xb7c16e8cd71aae 0x5c11082c9038a))) (q (q (w 0x24c670808315a2 0x7e0778041135e 0xf7c1e383970375 0xc94314893b09ae) (w 0x15342d98303047e 0xb7466b8d5703c6 0x88416481c505be 0x3bc0498ce10106)) (q (w 0x7c2bc8575083a 0x1fe0208017135e 0x336a07bc92d09c9 0x257c5cd866f1bea) (w 0xaec22a8a79038e 0x1fc19f80f7016e 0x33846ab81e309ea 0x10741ff80ef0126)))) (q (q (q (w 0x15e42ba84170e6a 0xb7466b8d05003e 0x1394110808305be 0x10400b89af017e) (w 0x10f424c82a680ff 0x15d420b873500fe 0x78c272801f0af2 0x24c67080171aae)) (q (w 0x7e0778041135e 0x1044b4805b1aad 0x1ad4573858a80ff 0x2dc03f802c8107) (w 0x2b642ff816e80ff 0x29c433281050b9a 0x355c0ce805b08aa 0x3be39a8ad1135e))) (q (q (w 0x20c1ae837719f9 0x67402d845512be 0x1cd456880ef1aae 0x355c0ce8a848107) (w 0x20c1ef80ef8e6a 0x2b440498ce100fe 0x1044d78b2f017e 0xffc2b984fb0af2)) (q (w 0x78c00b801f0aee 0x7e020809319c2 0x10633285cd02e1 0x322403fcd251035) (w 0x78c0d18ce10512 0x355c4d78017038a 0x166c395408382fe 0x2f0c03f40938e32))))) (q (q (q (q (w 0xa240ca8d3b135e 0x5fc0c38ce10332 0x24c261808280ff 0x1fe6ab89af00fe) (w 0x6da041c3190cb9 0x5e42d5803312f2 0x363c09b82fb0602 0x1fc00b817f0106)) (q (w 0x99c2cc879a81ef 0x35842cc8d6e82e3 0x1fc200817102ae 0x349434e407f81ee) (w 0x1c3ce40f79786 0x6560998d8c830f 0x2e720f1c9b315e9 0x1c6db42219366))) (q (q (w 0x8fe0d4831c844b 0x1722120c2f7196d 0x4cc6df42438062 0xa9e0c6889684cf) (w 0x300a15dc13b1a59 0x18c13342d5800e 0x115461d858e84cf 0xbec2d784a285bb)) (q (w 0x163c0098b1485c7 0xc76013878915e6 0x7c1b1c44b01d5 0x2744f4437782fa) (w 0xbec00b817d06ee 0x3040f987b686ef 0x5c2ba83ff08aa 0x6dc6728477003e)))) (q (q (q (w 0x253c310857912be 0x339423b8aed064a 0x85c181807f17c2 0xbec00f822b0602) (w 0x277c20e81b683e7 0x5c1bb806903e6 0x263a0f9c301042e 0x4cc1bbc69d0b32)) (q (w 0x166434e4383825e 0xb41c181f28763 0x34c20e83fc83e7 0xc040168217036e) (w 0xef60f98017026e 0x18a449d8a1f10f9 0x2bb420082d1064a 0xbec0bb89990606))) (q (q (w 0x7c361844b00fe 0x7cc55183bd19ca 0xdde0978376877f 0x18ac19482611979) (w 0x1b9c25884d30cf6 0xb4403f85990e56 0xf1e672801f0d86 0x10f419e854f0b65)) (q (w 0xfbe00b85750842 0x12d425b83f311ed 0x236c554830d0616 0x15e42c2894f17b6) (w 0x20dc39186e307de 0xf1c41c87710ffe 0x1004576847105a2 0x2a8c1df812f05ea))))))))) (q (q (q (q (q (q (q (q (w 0x7cc0ab844b00fe 0x82c672801f0d86 0x2eb217ac3bd002e 0x85c17a80d30762) (w 0xc020f9c3bd03e6 0x7ce01681f30706 0x1b6217ac12313b1 0x18d21c1c02d1546)) (q (w 0x10d41b681c30f96 0x7c4173828f075e 0x31442c78591035e 0x1ad415982b109a6) (w 0x19944af86150cde 0x11c422580ef08aa 0x2d842dd40ef8452 0xef63af87610763))) (q (q (w 0x166c3bf83b10d39 0x256c14443b1877a 0x5d21dec25d0513 0x4ac0d28b99006a) (w 0xc1418587610126 0x166c3ea43bf935e 0x3bc19443c790ae 0x1154332862b064a)) (q (w 0x1f2a077c47105a2 0x2bea1f7c8070b36 0x135c1b283af086a 0x24ec228858f09a6) (w 0x1894314895f1136 0xec21f9c4710c42 0xc941948229077a 0xf1c00b855d07e6)))) (q (q (q (w 0x8c0dd43b187de 0x341c31b85130b86 0xd041b28519075e 0x134c26b81d909fe) (w 0x24ec15784510b22 0xa444a5895f1136 0x188431286290afe 0x6f41df8325129e)) (q (w 0x31c0678d3b0762 0x107407780b70182 0xf1c4d7801707fe 0x33e23882d107de) (w 0x4c404983090ec1 0x12ac0f184a30246 0x15d42bc894f17b6 0x1fc00b8471019e))) (q (q (w 0x33a456882d1135e 0x7cc6ab801f03e6 0x2f6a067c1f3038a 0x3bc6ab41bd88e2) (w 0x3384066807f07fe 0x71400f8ce9019e 0x7ce225819c81df 0x540d7828f13d9)) (q (w 0x8a40f8808f004e 0xacc1588bb308ae 0x257c1948af916da 0x1ad431585cd0c2a) (w 0x7cc4a7858f0d7e 0xb4407785750af2 0xfbc1e3807f002e 0x33c67080cd038a))))) (q (q (q (q (w 0x23e568801f19d2 0x3be18b831318d9 0x1a040f9c13b1375 0x339420e808f005a) (w 0xcc17f43b1802e 0xe742528b190b5e 0x4144f943bd8276 0x3343328a710c56)) (q (w 0x25e40da43bf9766 0x15dc272851503c6 0x168c1ba837f002e 0x25e40dd437f99ca) (w 0x34640b743fd83c6 0x15dc1fe8ce48827 0x15d404785a3002e 0x1d721d8c0170762))) (q (q (w 0x23c0f9801f1426 0xff61d882d1005a 0x4141a0889d17a5 0x1a8c5478a870a32) (w 0xb423887f507d2 0xff43d7841f819a 0x25c4272857900fe 0x5c04785750aee)) (q (w 0x1ce21fec3b1003e 0x4e40dd44539412 0x7c1fe84528913 0x1faa1fec3b1019e) (w 0x37ca20fc7af083e 0x2ee428a80810a32 0x13c1ae81bb1386 0x31b40f0826504a6)))) (q (q (q (w 0x211415386e51252 0x112c2388d4f0eea 0xa9e06683c905ca 0x1afc17d85cd164d) (w 0xa9c4a7858f0606 0xa9e2ae802d03e6 0x25b43dc879111b5 0xa9e225841f054e)) (q (w 0x1d1c23889dd11b5 0x1fc00f83fd054e 0x16142bb84e50af2 0x23c1d883c90aea) (w 0x29ea153c017019e 0x168c1e482a7066e 0xdca153c0170aea 0x11c43f543fd927a))) (q (q (w 0x123618e8b6c883f 0x1814265c34703b9 0x16fc0df878908b2 0x234306894b12be) (w 0xc9450886210362 0x15408282fb0606 0xb945b68af9004e 0x7cc3ae408d819a)) (q (w 0x23c00f81b1805a 0x13a600b82a7083a 0x11c401681f30eed 0xa9c20e83b1011e) (w 0xefc3f14501802e 0x185435a8b6d063a 0x29c4332895f0b9a 0x13a406685011766)))))) (q (q (q (q (q (w 0xb9403f80170aba 0xa9c1ff83b1011e 0xb40f981ba89d3 0xfa446d85790ae6) (w 0x7ce20e87510e8e 0x13a40f984710e8d 0xec404780cf00fe 0x6c20f9c017054e)) (q (w 0xa9c00b808f083a 0x7c1d881f305a2 0x19bc6fa87f489d3 0x1fac2388bb312be) (w 0x7cc22984e90f5e 0x1fc00f82a707fe 0x1d920f9c3b1019e 0x23c4bc83ff03c6))) (q (q (w 0x356c3fa42a7802e 0xa9c5d9895f0cde 0x11c436d801f0f5e 0x292a274c3b10fd6) (w 0x19bc4af8bb307fe 0x11c427484ab06e6 0xec403f80170fd6 0x115a274c01f0f5e)) (q (w 0x17344af8b6d11da 0x243c238867b0cde 0x12ac25d87eb06e6 0x3343f783b100fe) (w 0x7cc3f2801f0f5e 0xa9e15384e989d2 0x414252839d0ec9 0x1ebc066807f14e2)))) (q (q (q (w 0x23c2748979003e 0xa9c00b81f30fca 0x1dda153c3b1083e 0x23c4bc84a5073a) (w 0x107e1d88471002e 0x11621a8c4ff06a1 0x1dda1a8c3510122 0xec4238841f0276)) (q (w 0x204c00b808f12f2 0x107e0f983b108e2 0x20741ff8de91549 0x1ecc6628813077e) (w 0xec4047807f003e 0x13a620f82a703e6 0x4142c788d115f1 0xffc2ba84a30af2))) (q (q (w 0x23c03f8017077e 0xefe20f82a70762 0x236c19f83df056d 0x15dc2bc838f09ca) (w 0x25fc27485750942 0x1f0c6f48017017e 0xec420f801f077e 0x1d7205fc07f054e)) (q (w 0x2e6c3ae42b7877a 0x147c6f143bd87be 0xca42c8830b11e2 0x18ac4af889b064a) (w 0x238433d866f0ce6 0x15cc27284fd077a 0x1c5c05f83ff056e 0xefc3ad87bb0f86))))) (q (q (q (q (w 0x7cc1d8807f003e 0x13a44bc841f054e 0x23c041801712fe 0xb440d8808e817f) (w 0xa9c05f801f0762 0x2fe00b808f12f2 0xa9c1d882d1077d 0x2fe00f80bf0f72)) (q (w 0x16d412c830b1905 0x32c062810905b2 0x2a9c0b7816d0dae 0x1ec4447834d009e) (w 0x292a0d8c7bb0eb6 0x17340d882598932 0x25ac1b9867b0c56 0x1ef43d987b90e2e))) (q (q (w 0x23c03f801f002e 0x12ac15381f30762 0x12320d8c0bf0986 0x199440085cd0c2a) (w 0x12645d98a711602 0x15e42ba83ff087a 0x1fc00b855d0b1e 0x2fc04782e50896)) (q (w 0xa9c0d882d1019a 0x5465742b78762 0x2bcc2f28457004e 0x257c1928b6d15f2) (w 0x1ad431585cd0c2a 0x5c2ae82b70d7e 0x23c172844b00fe 0xa9c0d882d1019a)))) (q (q (q (w 0x4c30642b78762 0x1e24579830b004e 0x18541928b6d15f2 0x223a1dec62b0b9a) (w 0x5c5b6804f04b2 0x211c4b581b100fe 0x2fc1d882b708e2 0x9cc001835084b3)) (q (w 0x18fc35886091156 0xc340e185c50b76 0xc9419481f1051e 0x171c310878915e6) (w 0xb4406685ed1146 0x199435f825906a3 0x20043ba8725077a 0xadc2388475108a))) (q (q (w 0xb9403f80170aba 0x2fc26181f3011e 0xec415381b105a2 0xdcc1de867a84b3) (w 0x9643fd88130e3e 0x12ac26181b105a2 0x5c2ae82a7017e 0xec404782e500fe)) (q (w 0x254444a40bf83e6 0xc2c14884ff064a 0xffc5a7858116fe 0x15d431686570d5e) (w 0x15e44bb86350972 0x163c1d7843506da 0x1afc1b984d70b22 0x5c2ae86650cf6))))))) (q (q (q (q (q (q (w 0x1ce40f9848b00fe 0x114c3a4873f0e7a 0x11c400f80cf017e 0x27241fb41b18762) (w 0xcd447885c50caa 0x96625a83af177a 0x135c12c83f10ea1 0x1d2439f873306e6)) (q (w 0x1acc44a425988e2 0x11545bf80c709fe 0x190470183ff06d2 0x7d42bc85c50aea) (w 0x257c44d85910b1e 0xc2c12c866f0ce6 0x1ce404782e5002e 0x11c40f987490e66))) (q (q (w 0xc9419482290c2a 0x114c39e81b10c56 0x7c06783b1017e 0x20c388874700fe) (w 0x2fe04780cf017e 0xc34063c1f105b9 0xd44192832908ea 0x228c33286bf0c42)) (q (w 0x1e141de89ff12ae 0x6c606682d1021a 0xa3c11481f1061d 0x228c31083250652) (w 0x3344ff895715f2 0x1cac0f9c319110e 0x5c2ae81b104b3 0xb4404782e500fe)))) (q (q (q (w 0xec4576801f0d86 0x1dfc06780bf1a12 0x6c62cc880710ae 0x23c172807f04b1) (w 0x34241d88aed05a2 0x7c05f86c3019e 0x9662cc88570efe 0x12cc1c38407092d)) (q (w 0xb7430586c104e6 0xc340f885f70386 0x188419283290616 0x228c33286690d7e) (w 0x1e141de89ff12ae 0x201c0d88259021a 0x15742cc877f10ae 0x23c172807f002e))) (q (q (w 0x3341d88aed05a2 0x2fc36180cf1a12 0x132c22c41b1803e 0x180c13980030122) (w 0x7c42fb85f50c16 0xc3445186210652 0x27fc4ab8af90616 0x20dc3b880cd03fe)) (q (w 0x1ffc1de86650282 0x259c3c441c385a2 0xa3e238840084b3 0x1afc33280cd05ba) (w 0xb9416887ff077a 0x27b2153c0170aba 0x29f450880550616 0x1dc406682d1054e))))) (q (q (q (q (w 0x131a153c8370ffe 0x1b8c01689291932 0x23c03f81ef04ba 0x3341d88aed05a2) (w 0x7c36180cf1a12 0x97605f81b11072 0x1834451805516d9 0xc341928a110c42)) (q (w 0xade08480cd0382 0xc74046844d1c19 0x31dc451894b0cb6 0x270c19480550c42) (w 0xef435f8665019a 0x23608382e505a2 0xadc046825d054d 0x70c08281070212))) (q (q (w 0x1fc00b855d0282 0x1b0c168808f05ca 0x34241d88aed003e 0x6c43ff8771019e) (w 0x7cc391408d817e 0xb9403f808d0387 0xec457682d1011e 0x7c36180cf1a12)) (q (w 0x2fc0d888370ee2 0xb9403f81c2811b 0xec457682d1011e 0x7c36180cf1a12) (w 0x2fc0d888370ee2 0x252c147831c8387 0xbec18183250c42 0x1ffc0e183bd0d7e)))) (q (q (q (w 0x1b0c1d882d10362 0x2fc6848aed003e 0x1fc04782e5019e 0x7ce08280170aba) (w 0x11d4192830d05b9 0x228c1a8825d0c42 0x7cc5b689c31772 0x20dc3b880cd020a)) (q (w 0x1afc3328141011a 0x6c43ff81c3077a 0x7c36183b105a2 0x33c05f8d0915da) (w 0x157403f808f05ca 0x31c19441f3802e 0x228c1a8862108ea 0x27fc4ab8af9061a))) (q (q (w 0x199435f81f303fe 0x2340e18141077a 0x6c43b887ff106e 0x2bb41688d09019a) (w 0xb941d880bf0d86 0x157400f80cf011e 0x1002046c07f002e 0x105c2c0843509a6)) (q (w 0x15e42e285750d62 0x1ad42c8858f03ea 0x23400d855d0cde 0x23e03f8329002e) (w 0x106c05fc71305f1 0x13945978577135e 0x180c15781dd09fa 0x6c2ae85f50b7a)))))) (q (q (q (q (q (w 0x339a063c017011a 0x5c2728865165e 0x94a067c08d0036 0x97c0168cbd0546) (w 0x30c064804f018e 0x252c0b5816d016e 0xc3412b808f1146 0xc9419483030616)) (q (w 0x5c046801b00fe 0x3002047c1670282 0x134c56384b10ffe 0x244c5c780530802) (w 0x15d42b9841709ca 0x30c064804f0af2 0x5ac0b6858f016e 0x18a4451889b1276))) (q (q (w 0x1fc04786210c4a 0x5c046801b12fe 0x31e09d8488811f 0x6c60b580b71626) (w 0x1afc41b85cd165e 0x215c3ea8c510b32 0x6c4bf807f011e 0x1b12047c017011a)) (q (w 0xc244d7894f082e 0x23400d807f05ca 0x17340d841c3802e 0x15d42bc858f0d7e) (w 0x1eb43618417165e 0x25fc03f81c3011e 0x5c00f808d0036 0xe5c04c81ba811f)))) (q (q (q (w 0xd6465a8ae11416 0x2cbc43c846309ca 0x6c4bf8885082e 0x7720f9c017011a) (w 0x17d42de86030006 0x7d4185830d0007 0xac4192832909de 0x226c2e386210b1a)) (q (w 0x5ac4ab85ed1146 0x7fe12b860683bb 0x139427e8ca903b9 0x15742ba85770af2) (w 0x5c046801b00fe 0x26bc172801f0d86 0x976047846903e6 0x11945ad850d137d))) (q (q (w 0x30cc263428f8836 0xa3c5a48b5b044e 0x5b405b804f005a 0x59c4bf807f02d6) (w 0x5c20d81f3135e 0xaba113c08d0036 0x7d42de85f51592 0x163406180c909de)) (q (w 0xc34185832903ba 0x30c13941dd864a 0x17dc0f88957112a 0x160435586ad0c12) (w 0xc340ee84f30862 0x188419283290616 0x17b4451889b0b8e 0x5c2ae84fd044e))))) (q (q (q (q (w 0x7c361814100fe 0x11a40f989af05ca 0x32f2061c25d011e 0x2fa0eec58d0a36) (w 0x26bc0b381410606 0x189444d81dc817f 0x33c03f80bf064a 0x5c27285730af2)) (q (w 0x106c047846903e6 0x23400d80c304ba 0x31c597408f802e 0x2dc3b8875f1626) (w 0x1dfc4ab85990b36 0x1fc04781af0eb6 0x7c046801b12fe 0x2bdc0dd408f802e))) (q (q (w 0x121c467896b1702 0x33a43618b2f03e6 0x6c4bf822b05a2 0x2fe00b801f011a) (w 0x30e589813b0cb1 0xacc15881f10005 0xe3a487330c2a 0x2dc58981390185)) (q (w 0x157454087390006 0x4c40dd400389fa 0x16f2061c9c71626 0x34ec0f880f3010a) (w 0x2dc06d82b30562 0xf1c670875f0186 0x1854194800319d2 0xc2c186862b0bc6)))) (q (q (q (w 0x163c4a786bf0606 0x139423485790386 0x105c59781f30aea 0x6c4bf807f0aba) (w 0x23c00b801f011a 0xe040dd4003817e 0x31e2ba85a51302 0x31c20d89810375)) (q (w 0x5c046801b135e 0x6ec133802c819f 0x26bc4bf80c70836 0xc4c00b808d0036) (w 0x6da063c9af019e 0x26bc2d282f91302 0x5c2bb841b0ae6 0x3424063808d0036))) (q (q (w 0xe05f808f0006 0x23e39585990e45 0x24a063c9af02ae 0x2a0409a80cf918e) (w 0x253c07083030376 0x15d423485790186 0x31c20b8b2f03e6 0x23400d897f00fe)) (q (w 0x6ea063c0bf002e 0x24c2618a7503c6 0x23400d8b2f082e 0x6c43884157802e) (w 0x1afc2e681570106 0x15d423485790b1e 0x1fc20b8b2f03e6 0x5c046801b12fe)))))))) (q (q (q (q (q (w 0x2fe00180c7017e 0x2fc4d788d7011d 0x2bb4001c0170006 0x4ec09c8764817f) (w 0x169400180bf05f6 0x23400d84170aea 0xc0e280bf002e 0x78c57b86808007)) (q (w 0x7cc4bf837f12d6 0x6c20b8ad10aea 0x339405fc017011a 0x2b2c1ec40038006) (w 0x221c00140c7911e 0x384c60d4157935e 0x18844d083e91bea 0x27a20d8c6291276))) (q (q (w 0xc0410b81b70836 0x6c4d78157005a 0xc0828017011a 0x1fac0a1832482af) (w 0x1c1431585e301e6 0x163c5ed86bf0e4a 0x11a446380bf00fe 0x128c2558b13016e)) (q (w 0x41451c897f119e 0x15d42bc81f30006 0x23400d8157082e 0xb4c69d407f802e) (w 0x233c03f82e319d2 0x7cc05f8a390aea 0xc0828157082e 0x7c046801b12fe)))) (q (q (q (w 0xa044d74003802e 0x329468d401f803e 0x2fe6b687d280ff 0x50e4fd8a031b21) (w 0x55e38180bd0f6d 0x2ac2078c31901e1 0x1f320e1c9e30406 0x7763a088110232)) (q (w 0x15da0f8c20f1bd9 0x2bfa0f9c41b050a 0x1c03641f583f2 0x97659987f8844f) (w 0x1eb2139c4530ea9 0xb4443a428f9ae2 0x2362153c7c30fea 0x35c6ca42b785b6))) (q (q (w 0xb8e4678d9685bb 0x77c4c882010d35 0xbee169879883bf 0x2842187c34708a1) (w 0xb44508431d816e 0x6444988d08866b 0x2bb44d7817f02e2 0x5c64d781710632)) (q (w 0x22021a8cdb504a9 0xa141a88369842e 0xdfe02689af0006 0x13bc3ff8df90361) (w 0x188459486111146 0x20ec6848257009e 0x99c617808f04aa 0xfa40dc80f1042e))))) (q (w 0x7640d7837f171e 0xb4465e819f050a 0x339414086c315da 0xc13d840102e2) (w 0x6c6016804d135e 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,1917106),(2,14647012050793696149510),(4,1026919682631073931),(5,1026919682631073939),(6,788217355763310608),(8,8296332496021207130562548075782162),(11,1982698),(13,1753174),(15,133606368034999),(16,133053390495882),(18,12215115830),(22,174),(30,8080610766818475344011),(31,134706483552362),(32,1544751716363321358),(33,932341891634380939),(37,14631256171),(38,1982682),(45,15436537953),(53,8966090515553747280019),(58,941364485729689761),(59,1067474620272427155),(60,4462672361673624434188937089769486),(61,1058466322848489614),(63,8043618171432042995739),(65,120409074057373),(69,3813882065134531181969828853543102339344777250),(70,15704932439),(71,128657491460124),(73,128655343976476),(75,8043586647342552670351),(82,64383048328715367900954771),(86,1697910392007360544),(88,1094492921246490777),(89,954879131560116373),(90,1094493471136489619),(92,16241279009),(93,1058460275534078091),(95,102264782405665),(97,73450656279323860284989590),(99,8744783628215493673102),(103,8634062630275668721692),(104,990912328638914707),(116,963857191877664907),(119,124807254859944),(120,133603213566109),(123,70730240842023453326450794),(125,56826413324833400558870668),(126,103372086783084842277404694),(127,7416487435122425118868),(128,1094496220117393614),(129,11409866894),(135,711654509138894875),(136,10201727009),(138,117570471175457090184601610),(141,986403777719517217),(144,102815747006621),(161,71032730812578761746538665),(162,1589806406348177440),(167,212523165492200682788326650029407069528578917757329434),(168,1094478076094898327),(169,100949475365906288218857546),(170,133604555841719),(171,8043600154838469697559),(172,113256207884352),(175,36572404367797585294180384),(176,8117346603139205382289),(178,1035945575932575886),(180,1967611635298214628990811881299983),(184,128657490976801),(185,37887480728195765903539943364824760456),(189,932341340871843987),(192,10551803339584254976022),(193,86871888756769),(195,134156727279763),(202,102815008776220),(206,1053959973032108121),(207,15705350362),(216,15705260071),(218,11208376458),(219,11476811914),(220,12013682826),(221,15234908298),(222,36574286124867380379582496),(225,1040455770481967273),(226,15704997952),(227,11611029642),(228,12147900554),(235,1040455770481934478),(237,73450656103665879947215002),(238,8043708259925788049435),(239,8966176068551893704873),(241,1053963273782313099),(243,100067236446375),(244,133603213631566),(245,126456052383911),(246,126456052433063),(248,71032878224385271357874344),(249,1094498968694907027),(250,100617193595030),(251,297137347494716231541116469282),(255,96218407903247),(262,73448995856160252103032896),(265,129207784399021),(266,1058472916629209118),(271,8707921672960638042284),(272,990912328639283339),(273,8633913992245169733770),(274,8634062628076712550547),(275,927828394523099279),(277,12215058489),(278,1094493471136735379),(279,33615875857147258226051416261281351975910085296162),(282,986391133939785866),(283,1058439931279917086),(284,130307833036971),(287,6899870500923605393498),(288,6899906540717217112215),(289,7896138809287613046923),(293,601707774764319385980985639051),(300,93694961005834405492809743),(302,10604183585),(307,8412557569709665673355),(313,100066161795102),(323,837769598330101906),(324,8633913983448204361744),(325,8929264587446643253417),(327,102266795671609),(330,123615100291544634567647238),(331,66497856869826268782346380),(337,73450877604221746274427030),(339,12214730809),(340,15237537589268316872726),(342,932353985255563403),(347,299615645461932312132623532057),(349,8929210537654111821963),(351,8670811988390866796682),(362,8966104026350548803723),(364,11806461178465904492561),(366,64986551913254707258335368),(368,1040455773099507878),(369,564565645203929936007949082760),(378,986375740105891990),(381,299615645461932311582196629529),(391,12618036865563303231567),(397,103915124400186),(398,45639348037428601246072864),(401,1058459723698135179),(410,36572404390318332344270870),(417,842273747780182166),(418,842269899086766219),(420,1094503917571096746),(421,85769423659067),(422,1094495119531794579),(423,1058466873409659027),(424,7637758287067730985106),(425,12027736550504451858438),(431,3579082724901046706193),(433,819738705199775831),(436,1094477525802148011),(441,12987052816778924843040),(443,1053945127813472394),(444,1035945575864393792),(445,981851246267523162),(449,6862904951883411439632),(453,29319845686869884500394006),(454,12175328519691929477130),(460,788217906391629969),(466,15503999159),(468,7932924208294927843466),(473,532377691032703401500782886926),(474,15200626076826045120544),(475,1271282688770091462077457424766480533688680471),(476,113813212414094),(477,129207449002171),(478,589388002770738417019819339684221330645021),(481,34155991763780352463994912),(482,129758144315579),(490,12323339334091253866510),(497,123314603015258981840576578),(498,3579060206902842753046),(499,8670811983991410974858),(503,15704997955),(505,436942666012363546083359398864183630397472),(508,1058472370967634059),(510,11843354684208932642848),(512,15705260128),(513,8412710712440176369806),(516,12470512453668838203410),(521,279803768244540444497489870862),(522,1058466322915647630),(529,65289410557456870878118033),(531,32947139713123221101887532),(535,8966104026902922125513),(537,1058448728716075162),(539,16617236399593237087901235419493253126),(541,1094503917571219669),(544,11141234737),(545,1292580927314640918),(547,10551893430268634284049),(558,12550758539),(560,1094502817254269082),(566,7932924206644854997131),(567,1292624905967648790),(573,123314123386405014953541657),(575,26297162157928485549760526),(577,2434136767347830231678982132613144),(595,837753099548024890),(606,34155069282443883503075345),(608,16926990841650492131713038),(610,8929066404873044705419),(614,87421711687819),(615,8670992146122004381841),(621,1058442681200525451),(622,1040432681274704047),(623,194621209395299),(624,16242262243),(626,15705358563),(627,16242229475),(630,711654509541597217),(642,842273747041992851),(644,1058470169058599051),(647,127008761389254),(654,29319845722928921377816598),(656,10604445729),(658,13282196222757367775272),(659,1860102650487038022),(662,127008761110703),(664,102815008776312),(665,500915750973232424705161973518060919259202),(666,130305953980587),(667,8670992152169519866010),(673,12550856816),(674,927841585306673206),(675,8670879544034477555811),(680,851282596369686674),(691,15369224225),(707,134706416484532),(708,1020099166546597742856454406176),(719,1837531327244222522),(730,14351864145614343323654),(731,120407194820704),(732,8670811988390866796691),(733,14315123789751604543522),(734,2312442300355490579888528234397714),(736,824246703410585742),(737,15089733908562725388294),(739,3449143),(741,3514655),(742,3547423),(743,133055269781593),(744,13825605713),(745,3514641),(746,113647513365766309310562358),(747,3318037),(748,3350805),(749,7674777867757640859787),(751,3449113),(752,3514649),(753,3547417),(754,188030850195478),(755,3416349),(756,10604380193),(760,299615645646426784365235789894),(762,14499591230488700059682),(764,1396207697397170198),(765,1783488131715776570),(766,111611974123661),(768,10884029392041627942946),(774,282270278373146871828672757766),(775,2892087),(778,3547447),(779,3383611),(780,129207314276491),(781,2398346975798534291481),(782,932341341543014539),(783,9799024707),(789,3547457),(790,3187015),(791,1324114368224616471),(792,3252579),(793,66499000698567076326113426),(795,15052993570294320398402),(796,720663362091032723),(801,3187019),(802,8929066404872709161106),(804,3318099),(805,71032767692543465094471831),(807,3481935),(808,3514703),(812,86871217618974),(815,981886983952146465),(817,846779546028187787),(819,129206173704365),(821,1058470171944280203),(822,126453636218982),(827,73148535450834849361936523),(828,133050705985650),(830,9799024752),(831,85771705991196),(832,9799024760),(833,86871888371745),(835,1058459725644046478),(836,100953866267494516076961806),(837,10588940058399664103456),(839,8966176092743230144678),(841,96768768565387),(842,1094478076094898315),(844,1090000317205160075),(845,1094477526137757862),(846,128652659474538),(848,103366643785875),(849,36574286156395326617550880),(850,36573843362462369485094944),(851,12987485162342346924063),(859,454634856505781752285016908601761049657410),(860,1062978719843836079),(865,128657491673142),(867,1026919683100868776),(868,11806208973589243494429),(869,119859251167286),(870,83572547919905),(872,511822898926746058105587992600947309428764),(874,1058459725644292241),(880,153824247165813226898073070772647151149090),(888,711652310518341665),(889,1094503917235355818),(896,15237276345301798739990),(923,10201276503),(939,1094477525197996179),(940,113810124980367),(942,100065357152310),(944,102264380407866),(946,9799024704),(947,34156139261156903793066016),(950,995409330659524750),(951,963869287847886934),(953,14631256160),(955,9799024736),(960,12550774955),(966,133605831123122),(971,851283146058317978),(972,299615645461932311582263738393),(975,1062978718233125003),(976,986406528176349339),(977,102816485294234),(978,819754099772031030),(981,133605830647955),(986,8670996659618042208395),(999,963872582959571002),(1037,128655343894666),(1043,1040455771153162409),(1044,1094503917570941109),(1053,96720965439677298989531168),(1056,12322933991431280402446),(1066,1035926881885814886),(1084,1094495120471548102),(1085,968367938397724810),(1087,842260551895359521),(1088,133603213598858),(1089,12322934001327489499206),(1090,133605092925618),(1092,842260002139545633),(1093,125359158403281),(1094,968374535870169230),(1095,113813011112078),(1096,120409073991837),(1098,11437526296992653131814),(1100,3383655),(1101,3449209),(1103,5756041752415788605473),(1104,85771571437601),(1105,3383583),(1106,2629919),(1107,19647258430245742634549270),(1108,1058449279075868826),(1110,126451421356128),(1111,103916131229862),(1112,68915671633577930871070874),(1113,102816619552880),(1114,10201464921),(1115,1089973926376087722),(1116,113260301500449),(1117,19647110820264355939172366),(1118,1094498968963309715),(1119,1040450275608510671),(1120,2941215),(1122,837722313356206107),(1123,120410617389210),(1124,36574286196931022469922886),(1125,1094503917638443206),(1126,14631256176),(1127,1026940026482163865),(1130,87421510402081),(1133,36574286124865180886564896),(1134,8929061902373466005673),(1137,10551893412126692392977),(1138,13872496542763753201752),(1139,2892063),(1140,10551974489564368805902),(1141,14631256184),(1143,119859250970654),(1144,123616834470152191827386402),(1145,126458468450406),(1146,788217906391629963),(1149,986375739837407374),(1150,1035928531555958934),(1151,7490080713748104462364),(1152,1058466873409683663),(1153,1094495670428688586),(1154,14630649915),(1155,14630518843),(1156,571996609764109550677930729494),(1157,1089991518897528946),(1158,24181431311140196295327758),(1159,1026937277300465809),(1160,4766930814040091064588401508540555),(1162,73450766883216111613165715),(1163,1058448728514674830),(1164,819740898450939932),(1165,133605830910133),(1166,1094475876802961555),(1167,12322888959833724805134),(1169,102815746203675),(1170,1094478076094898346),(1171,87971601735822),(1173,19647258394216945615552526),(1175,8560329705972183711912),(1177,932341340871843994),(1178,1035914782559707169),(1179,932356186829086859),(1180,1035927981598785678),(1181,3514721),(1183,29319845686888028321480733),(1185,837756952402681914),(1186,1040449725382910154),(1187,120410416455834),(1188,12617969311017995788313),(1189,3383607),(1190,11812520078),(1191,36574286084320138514333728),(1193,2398324453952576544793),(1194,1292563332980850710),(1195,16926990787607296603275286),(1196,3449175),(1197,87421443293329),(1198,26599578080272879938953242),(1199,3383639),(1200,23879015370781403396653070),(1201,2547999),(1202,26599578134329822517215302),(1204,1040432131183337622),(1205,125359158419656),(1206,117659958714422),(1207,2892119),(1208,12214599737),(1209,932347937941610635),(1210,932341891634380959),(1211,14315123807345938333762),(1212,1094495670428459155),(1213,73450656243292862095245459),(1215,16309330098),(1216,103366643826827),(1217,8671005642625087815819),(1218,986391133402873998),(1219,12416557208),(1220,986407080079843475),(1221,716152614697943104),(1222,100615381467274),(1225,788217356300238987),(1226,842269348257251467),(1227,1062978718233223343),(1228,932341340804694166),(1229,1094504467595583658),(1230,986406526632845459),(1231,716157562165067866),(1232,3383631),(1233,29319845682389374684241934),(1234,34155733468823776454246414),(1235,1094503917571162290),(1236,968388282987126926),(1237,2744607),(1238,2941271),(1239,15705260218),(1240,118211795427475),(1242,127558852591799),(1243,1040432130981970062),(1246,8929061886975671803965),(1248,1094498968694874259),(1250,9799057546),(1251,8966104026349407748235),(1254,1058442130840871051),(1255,842274297670213779),(1256,3481969),(1257,12654903332112488210463),(1258,120960977551507),(1259,34156139369260888915304480),(1261,968361341596418201),(1262,927828391167139870),(1263,8634062630277010899082),(1265,1044962122311000233),(1266,1544801199621603384),(1267,8929061901822569136274),(1268,133604757184690),(1269,8523382168583599734931),(1271,13872496542212319518776),(1272,13872496542762679066649),(1274,10201014327),(1275,12214255646),(1276,990912328639144095),(1277,71032730812578761746538634),(1278,129207784136843),(1279,26296202859679909463449626),(1280,1058466322848465038),(1281,129207784038539),(1282,13872496541113814548536),(1283,1058448728581857422),(1285,1026941125658230984),(1286,986406529451647123),(1287,8634062628074900676755),(1288,19647258430258388293386262),(1289,990912328639144083),(1290,12987052816778589241376),(1291,103915594293390),(1292,96218677321870),(1293,8966158069548157690003),(1294,1884256),(1297,14630256699),(1299,1035946125889749142),(1300,972895730905194646),(1301,1094495120404332698),(1302,3449191),(1303,1040449725315760270),(1304,114363102093451),(1305,8412710711340798935190),(1306,8412710711340798976150),(1307,118211594494102),(1308,120410617782426),(1309,986406526565638286),(1310,99517681959056),(1313,102815746965555),(1314,3023159),(1315,1693488158186733624),(1319,932356186829086879),(1320,2373324208112046637570627813646370),(1321,1441253589946597408),(1324,1094477526070509718),(1325,1094477526070542490),(1326,12987016787981636993041),(1327,34156139369260889183739936),(1328,1094495120471548054),(1330,1022417731398590602),(1331,1058466322915647686),(1332,12986944727638752886809),(1334,1094478076094660755),(1335,118211661480048),(1337,1589801458478759958),(1338,1094495670428213395),(1340,127007620407462),(1341,8634067138824709456076),(1343,932325396946477086),(1345,34155733486843123370377230),(1347,29319698144468883111936022),(1348,1040449725315375251),(1349,121508585685146),(1350,26296534923593984359268377),(1351,29319698112917294823981078),(1352,29319698112917294823981070),(1353,10551803340134145040406),(1354,1058442131310518414),(1355,1040449725517127830),(1356,1094490172064940138),(1357,827009236169709322316370542671),(1358,129207784661197),(1359,100953829121806994521063503),(1360,936862535235395729),(1361,788217356233130129),(1364,1026919682631098536),(1365,1099011914909311159),(1366,73450582456301174027010102),(1367,986376289995956366),(1368,1040428282691272873),(1369,29319698112943136233275424),(1370,127000640020519),(1371,1040450275608486026),(1372,102815746965565),(1374,13577312604388730871887),(1375,1058466323519676623),(1376,34155069322960886986653713),(1377,103366643761299),(1379,12987052816778052313120),(1382,1508759207657734176),(1383,7674777879852000403510),(1384,15704998008),(1386,711649014735183905),(1389,222109201236019),(1391,133053390503966),(1393,8929210537655118815371),(1394,34156139369260888311283782),(1397,29319845686895725909377038),(1398,15705260096),(1399,986403780672577675),(1400,14362542169),(1401,11437373169657520209951),(1403,990912328974688403),(1404,10551929453568162258970),(1405,289712427268365160154757873716),(1406,13208413754460270772294),(1408,542278793642921171429886263318),(1409,14631256128),(1410,968374535333167216),(1411,842273746773524627),(1412,12013723786),(1415,69823878784448976383066262),(1417,8966144560948835467414),(1419,981870487184056384),(1420,8412701699742960402574),(1421,8966135548799832473746),(1422,15369650290),(1423,87971601694743),(1424,87971601793047),(1425,8633913992245169840270),(1426,120960976576587),(1428,34155991687204313848217632),(1429,10551785325185745502233),(1430,130306826453197),(1431,1094498968963571890),(1432,827042477460455760500823244872),(1434,127558852821031),(1435,125359158263965),(1436,2744641),(1439,1094504467595583690),(1440,1040450275608436886),(1441,73450582456316567458594962),(1442,1089973376486047912),(1443,133605831139541),(1444,133605830860978),(1445,133605830877365),(1446,1089970077414260850),(1449,1058466873409265803),(1450,1058466873409249419),(1451,1040432681274695830),(1452,1044962122311327951),(1454,8043748777478558138458),(1455,1040455772025569454),(1457,8523422704279586791623),(1458,8966104026352293486731),(1459,819741997962543137),(1460,968361891486474387),(1461,1103511116020621519),(1462,10551929453568162258958),(1463,1040450824424702118),(1464,103366643605651),(1465,1058466873409495179),(1469,8670956114025108553867),(1470,129207314636939),(1473,986376289995833483),(1474,1062970472500002995),(1475,8523422700980582056135),(1476,8523413693780991590574),(1477,1058470171944542378),(1478,11806208973589243486237),(1480,1062978719373934731),(1481,125908511481958),(1482,1044962121573064870),(1483,986404327542382734),(1484,120410080534685),(1485,990912328505090187),(1487,963870386017198219),(1490,1089992620221554834),(1492,127005942538416),(1493,87421510402063),(1494,8043496572600890507354),(1495,129207784546474),(1496,13577312602188029493265),(1497,12617969311018801094687),(1498,120406858768467),(1499,837756402579406875),(1500,26296202859679909463449614),(1501,12322934001327489499150),(1502,123314123386407213708361757),(1503,73450914556265487358607560),(1504,986391134678106271),(1505,986376289995923603),(1506,792729753094414482),(1507,102816082649234),(1508,846779546028163218),(1510,6899915550115629490349),(1511,810742502202261534),(1512,98967590600768),(1515,815247750492995727),(1516,788217355763310656),(1517,36574286124867380446691360),(1518,7600743172038122463310),(1519,1094503917571063974),(1521,1094503917638443174),(1523,101716571013289),(1525,6457076583911337951382),(1526,129207784300717),(1527,842269349196808334),(1529,87421577068602),(1530,702645111263797276),(1531,981868288160776281),(1532,981886983817895994),(1533,8966153565948462940307),(1534,968374535870103690),(1535,7932924198398517813393),(1538,7600878270131204579382),(1540,1040455769877790858),(1541,1058470170803527855),(1542,932341340804628618),(1546,842269899086774417),(1547,129758144512139),(1548,8670996655768945770638),(1549,12987016787981905813536),(1550,13577348635934797389872),(1555,972895727415115923),(1556,15638143161),(1557,1094503917571219657),(1558,1094503367748239538),(1559,96768768655499),(1560,71032915316044996990574763),(1562,11806956639297712128032),(1563,117660227149882),(1564,846779546028163223),(1566,7600761199081552486428),(1567,824246703410618515),(1568,1094475325906346131),(1569,73448995838140904985714752),(1570,702614872478982169),(1572,127008760987814),(1573,1094498966211584147),(1574,127008760807562),(1577,101167351873674),(1579,1089997561312190569),(1580,1053968764226060393),(1581,8412526041763293757582),(1582,98967590600824),(1583,8671005660219421343883),(1584,8412701699739739078795),(1585,8634098664021563957402),(1586,1058449279075877039),(1587,1094503916161851570),(1589,927828395059970191),(1590,124806650757288),(1591,8412557571359201657000),(1592,1026919682631073959),(1593,13872496542763753201720),(1594,1099011914909573335),(1596,990912328102273181),(1598,1058466323049701515),(1600,8043744286519219970071),(1602,986401580642426958),(1605,6863008500583537827867),(1606,1040432681274720431),(1607,66498483964537087903039633),(1608,8080516174183870578843),(1609,8486430102296889712670),(1610,8523364137141049614495),(1611,8375664084311025746090),(1613,1094495120404078731),(1616,963869287847886937),(1618,981870484633411611),(1619,15704998003),(1621,16241868896),(1622,8117382631936224346265),(1624,106392187177829944342790176),(1626,601708682971479263127449272524),(1628,15436537968),(1629,113643491624268673533354039),(1630,15705260144),(1631,13208332681419566997542),(1632,6973711525362110013470),(1634,927841584031473721),(1635,6715425585332478287929),(1636,810742502202245148),(1637,6457135138404014801035),(1638,8486344547104015368331),(1639,8670987616130876784779),(1640,12483190848),(1641,15772459210),(1642,1026919682966642856),(1643,1053944579467083944),(1645,128656686399566),(1647,13872987473606244515896),(1648,128655343992862),(1649,11409670193),(1650,15705260152),(1652,128655344189494),(1656,119859250921496),(1659,1035889492785487943),(1660,12987435652984156684320),(1661,837753100084912186),(1663,1035894442332856384),(1664,702645112270495777),(1665,71032730817082911062605962),(1666,15704998000),(1667,128658297012326),(1668,128657491476510),(1670,119310770569368),(1671,1022435325195247754),(1672,8929151952371149709393),(1673,1040450275608486038),(1674,1058470170803527819),(1675,119860593377358),(1678,1040455771018895529),(1679,1058470170803191946),(1680,8080606261020429050002),(1681,702640713217220636),(1684,1099011915513651410),(1687,824252750724522122),(1688,102264246001680),(1690,73148683047312037197529166),(1691,102264782872600),(1693,128655343943704),(1694,119859250855952),(1696,1026919682966651047),(1697,100949475365900790123339790),(1699,102816619585674),(1700,1040455771018879144),(1701,8929215044003524853874),(1702,12483190896),(1704,12483231859),(1707,15704997984),(1710,13208765039629923311714),(1714,1058442681200550027),(1715,86871619936289),(1716,6457076578413041164321),(1717,1053921484755968033),(1719,128653464518689),(1721,128653061865505),(1722,134704872964250),(1723,10551803340134145040398),(1724,8929174493463661822102),(1726,102815075917981),(1727,119857371365409),(1731,981897974974726225),(1735,10604478497),(1736,1058448728514699406),(1737,119859250872458),(1740,945838393240854617),(1741,129205167005838),(1742,599234011744941140361359196274),(1743,85769960300575),(1744,113262180851790),(1747,1950076232918024206),(1748,1089933789570408527),(1749,1058466323519627465),(1751,48934106431513),(1757,842274297670189194),(1758,8671005645374336917646),(1760,26297162157915291007500302),(1761,215419400557778545337688121373),(1762,11812552870),(1763,15772115115),(1764,13892837519),(1765,127005875323022),(1766,15503646887),(1767,113810125045910),(1768,13892706443),(1769,129205166981262),(1772,126456052400270),(1773,1585388571379499040),(1774,96722736381154319414001696),(1775,113261912113209),(1778,11806974655895244832800),(1779,1058466323049865370),(1780,710614156725252678529719926816),(1782,8486322025807343861928),(1783,1089987120515678387),(1784,12987016787981905428497),(1786,12987016787981637378080),(1787,1058466322714157231),(1788,8296213649545309759541139105619982),(1790,86444911428887246354432014),(1791,108207346902780901425987648),(1792,16242131008),(1794,981886980864598043),(1796,129205167079578),(1797,1089985472926007438),(1798,846853145309220564801958363154),(1799,599232802117798418224710410263),(1800,1058470171138973835)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2457769 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x252c31083691075 0x5c401681b1112a 0x9ac5768ce505a2 0x13400182810d86) (w 0x12a20d8c401135e 0x1d921b4c4a5174a 0xa1bfc1350262 0x1d944cc8de70136)) (q (w 0x2e5c3b2438186fe 0xdfc630838100d2 0x20721c0c0690fde 0x3343a6438799ee) (w 0x165c3e243978f7e 0x74c5a243b18f5a 0x821dfc1d5039e 0x5c02684c30d32))) (q (q (w 0x1f242cb87f68043 0x20e42ce87d6878f 0x1efc060870687ef 0x1b92200c30f08aa) (w 0x228439287eb032e 0x101e1d08b64832f 0x1f7220fc3990059 0x6ec2bb443587d2)) (q (w 0x118c2518b090132 0x10f648184170742 0xf2c1d6832d0d6d 0x68448380be889b) (w 0xc9205fcb0319e2 0x30141cb43f387e6 0x324c22a84511766 0x3074410439788a2)))) (q (q (q (w 0x114e2ac83e91032 0x11d66fa896f061d 0x364a244c21b1995 0x2aba246c0090016) (w 0xdac0a741a5834a 0x98c1328bce829f 0x359453a865886d7 0x23bc2618ce115be)) (q (w 0x363a24bc36b1b1e 0x125c1b58c650632 0xc1428c148963 0x125c1b584b1002e) (w 0x9ec026436b839a 0x3ee05580fa892f 0x5a258c12d1a11 0x33043a584b103b6))) (q (q (w 0x8dc561865883b7 0x330433181db05ca 0x30b20edc36b1b1e 0x8de141841b1436) (w 0xbe21b5c6b90059 0xb204bc2fd012e 0x43c38c44b180b2 0x22a4016410d821a)) (q (w 0x329408687d0821f 0x12ce64587b6821b 0x12e63a881850e59 0x25141ed8035156d) (w 0x132e16d871a898f 0xc9426a814f09a5 0x179c310866f064e 0x53e18485eb1146))))) (q (q (q (q (w 0x402274c19b10a1 0x68c37644ef9456 0x132c37744f390a2 0x5c13d80028997) (w 0x37c40a3807289ff 0x1ce1fa85d31276 0x118a0a3c4e30f55 0x1bea242c40d090a)) (q (w 0x140637787050336 0x1d1a0c9c1930e49 0xcfa285c7b913fe 0x10da289cabf1b56) (w 0x35c3b2451f86de 0x10740988de68a47 0x1fd2294c7e51316 0x56426a454d9776))) (q (q (w 0xf242a689a10cde 0x13be1bf84ee8a9b 0xcc28b824900dd 0x13bc1bc834909c6) (w 0x1162019c3c90682 0x28ac1ff87e71642 0x5fc0cb81230952 0x26844ac866f09aa)) (q (w 0x13c01983cf0c9a 0x1fac36d83eb0956 0x268c26181968067 0x13c36d8033070a) (w 0xb2019c7eb0956 0xce019806f80ba 0x13be2948035094a 0x1d9420e80330945)))) (q (q (q (w 0xce1bf852909de 0xdfe01881270ec9 0x231a277c8810865 0x12c42f4437f86fe) (w 0x1eba23fc04f08fe 0x1cf41bc847f00b6 0x37443f584fd0896 0xdfc1ff841d0eca)) (q (w 0xeac48f437f8066 0x25842f7838d0c9e 0x191c6c7810b1aee 0x370406280cb0b86) (w 0x122c3b187e30216 0x1f221d5c71b0e7a 0x1f941bc83ab07f2 0xd425483ff1ba2))) (q (q (w 0xcc295804f0046 0xeae1bf84fd0896 0xe143f586830a99 0x128c25487e50956) (w 0xeac3b2841d1bce 0xeae1bf8033009e 0x12ac3f583730ff1 0xe1433789d508ff)) (q (w 0x1f246bb89611146 0x13c3f283791b1e 0x1c6c27e844b0e7a 0x19bc23f44b18eca) (w 0x24046c78d771146 0x107409c87c90962 0xeac08280310eca 0x1cf4027837f0e36)))))) (q (q (q (q (q (w 0x152c5e8437f8066 0xa8412481e11336 0x34a42bb82e100e2 0x1d9420e81471bce) (w 0xdfc3f884e31406 0x2c4a038c0330896 0x2cbc3b2809b028e 0x1f9c3f784e31406)) (q (w 0x25ac480424980e2 0x2645308a271b56 0x105c3f780310eca 0x92612480710fce) (w 0x1fac2408d6717b5 0x15d42bc87f90456 0x148c584897b0df6 0x128c01a84ab0eca))) (q (q (w 0x105c1248b131456 0x1fbc01980710fce 0x1c61cf89368067 0xcfa124cab706b6) (w 0x5a150c43b1856 0x281c1bfc0031102 0xe0401643ab868a 0x21ac50a88488703)) (q (w 0x7c026443b9056 0x73c0e98cd6803f 0x6ec09c850488ff 0xe6c5be8dc70a7e) (w 0x5560aa8017009a 0xd5c533837d1369 0x27544b58cab00b6 0x1341df839b036e)))) (q (q (q (w 0xa258c155002e 0x12c4141841d18ce 0x145e02d87728a0b 0xb40aa828312d2) (w 0x12c60db84b10a0a 0x1d842cd8b8b0d39 0x14f2282cd930376 0xe6c48085750b5a)) (q (w 0x14141418003083a 0x55428b81550962 0x1414141800309c6 0x145a291c1550962) (w 0x148c379452982aa 0x12c428282830006 0x169c4ea452382aa 0x5c026839b0a7a))) (q (q (w 0x55425885050a46 0xc468983688963 0xe74003807b1b56 0x15364af84508a47) (w 0x129401b80311b95 0x1ed4273852312d6 0xe740aa8017077e 0x90c01645238962)) (q (w 0xe7448184a50a9f 0xd5c49b802c8abf 0x5544b58d5700b6 0x12c4291855f073a) (w 0x317c24d8a348ad3 0x138c6e88c1907b2 0xe742af85690f6a 0x335a291c5230962))))) (q (q (q (q (w 0x73c0e984f90a72 0xe7429181d509ea 0xb2291c4b102aa 0x12c4291801f1c22) (w 0x12c427185168963 0x554291801f009a 0x148e1cf879e8963 0x12344138d1d1751)) (q (w 0x1341fb84e31052 0x145c0aa801f0a96 0x2c24625451782aa 0x138c59f839f1b26) (w 0x13400f85170a52 0x379a28bc4b102aa 0x1412294c09d0132 0x14a40aa8505836e))) (q (q (w 0x1ea2b4c4b10a2e 0xe6c669896b1ba2 0x15fe2b485170abe 0x16061cd8619145d) (w 0x139c2c0854f06d1 0x14a42b487b50afe 0x145c258839b19a6 0xd5c53c83d68a9f)) (q (w 0x157c4b58d5700b6 0xae469082bd02aa 0xc14185170962 0x11fc40d854f002e) (w 0x5c001828304ee 0x33320aac1550a9e 0x265401642b980ce 0xd5e031802c857b)))) (q (q (q (w 0x1c7a258c59d0e45 0x2fac01643db87b6 0x153e0ec84408a2f 0x28f22afcbef0059) (w 0x1e8c1334569839a 0x125a2bfc217032a 0xc4c17e89810276 0x3324333808e892f)) (q (w 0xc4349825503f2 0x160610b80390276 0x85c29e80351b21 0x9540ec815e8b17) (w 0xa0401a871719c6 0x1cc40478017094a 0x162c10b830104d6 0xc5c2d485ab1992))) (q (q (w 0x363c24b858105fa 0x23e39382170afe 0x954128854b1a81 0x1c8c1d086190a7a) (w 0x1c64393859d0126 0x86c049415f811e 0x57e047815f092f 0x7aa24bc08f092d)) (q (w 0xe841a4854b80b6 0x24c39787230912 0x74424b85970b3a 0x23c38c815f039a) (w 0xe417e408f8e4a 0x57e4cd83490b52 0x23e38d808f0059 0x15c2244c2b90059))))))) (q (q (q (q (q (q (w 0x125e3d5841d1aea 0x167438c85a514d9 0x1c8c3d580a30ae6 0x167438c4571892e) (w 0x1c8c2b88577050a 0x9845944497892e 0x15fe3678d230ae3 0x125e04784970cfd)) (q (w 0x31222bfc57f0e59 0xf6a288c511040a 0xa1edc3df07d2 0x2fea2c0c093050a) (w 0x15d454c85a516e2 0x1bba2c5c41b050a 0x38406b8d8f05f6 0x1ca4398871f17f6))) (q (q (w 0x27c58984b08b47 0x168c01f8a99030e 0x16c38b858b0e32 0x14ac39687270836) (w 0x152a0c3c49709ca 0x9645b641fd83fa 0x18ac2e686150652 0x246448e867e84b3)) (q (w 0x23c39882c90996 0x6c0c3867e8a97 0x1c94047873108e2 0x1846c7857e8b17) (w 0xd1c38a871f00d2 0x23c33f81870e42 0x2bf427e871b0e4a 0x162c2c886b51132)))) (q (q (q (w 0x136439884fd0a36 0x160433f4187892e 0x61c39484e30aff 0x6a0c3c497011e) (w 0x11a42388bf5016a 0x1c94047867f0e62 0xf6c220855a816b 0x2bf4281834103b2)) (q (w 0x1ad435d889913a2 0x1cc428d80b50b22 0x61c392849709b2 0xca42a78894816b) (w 0xf6e493867e830f 0x125c271808f0afd 0x125c05a8728892f 0x119a05ac71b0a96))) (q (q (w 0x2eca24bc41b122a 0x1cb212cc2590cca 0x35c33f40b5816a 0x19fc20c804c8a97) (w 0x152c6cc808f016a 0x23c2388bf50036 0x1c622a5c7250e62 0x2d4397854f8b2e)) (q (w 0x160606f867e8aff 0x9fc58388b10601 0x36ec4c3867f032a 0x9fc10583008b17) (w 0xb7c33f81951992 0x23c2c083431b76 0x1604393858b0e2a 0x2d4397854f011e))))) (q (q (q (q (w 0x65c02e83da832b 0x82e38a808f02fe 0x18ac19482610e59 0x1b3c61e84d70cf6) (w 0xb7e2a5805d00d2 0x1c6409b83e702f9 0x23c02680170b2e 0x82c16f80b50e5e)) (q (w 0x1c6c0ca89190e4a 0x105438f417d8e2a 0x24ec26b8df507be 0x5c6ee86290e4a) (w 0x152c05a857f009a 0x19fa0cac71b0e5a 0x24642a7808f139e 0x1cc40ca82c90996))) (q (q (w 0x1c5438d80b50e5e 0x37d447f84a4832b 0x18a4454893b0b56 0x164c0b68ddd020a) (w 0x37a402680170b2a 0x1c54392872d0afe 0x152c39880b50e5e 0x13c0be87110e36)) (q (w 0x273c2a74195832a 0xb2426589190cfe 0x1cbc0478731032a 0x5f46c7871b016a) (w 0x4c409b8b42811f 0xbf205acb130186 0x128c58d8c750b5e 0x15c0ba417d882e)))) (q (q (q (w 0x85c3cb4057823e 0xcfa0bacc3904ce 0x4d40dd41958772 0x105c05a8a3901c2) (w 0x154414b40b589ea 0x69c02b420b850e 0xd6c5c9819480af 0xb820cac8bf081a)) (q (w 0x27340dc429783ca 0x1a2216fc4330b72 0x1a021a1c04f048e 0x192420443b980ce) (w 0x379c02643db95b6 0x1ed468143e7802e 0x2e6c1cd8d4a8997 0x37d425583df103e))) (q (q (w 0x130c63c454b89ae 0xd1c23884568a9f 0xe142558aea88af 0x12822bfc4a90946) (w 0x228c1c2866f1bb6 0x15fc082816d121a 0x160601089bc8943 0x1f7a2c5c58910ed)) (q (w 0x242c45445a39152 0xc0c02685810b5b 0xaca2dfc7a90fee 0x18ac36445c585a6) (w 0x11de23b89488b93 0x13c034816d0ea5 0x383c0b545d38f52 0x174c70545eb8ba6)))))) (q (q (q (q (q (w 0x24fc1ef83e9103e 0x130c427872f029e 0x217440587870956 0x1343fb887305ca) (w 0x17ce0308e0a8ba7 0x17640a68085014d 0x109c5de84810462 0x179c49d8ac71bea)) (q (w 0xbbc25a86230c52 0x26f449f83270ece 0x162430b80210e5e 0x1fdc439885d1016) (w 0xb9443b852b051a 0x207c6d480a7909e 0xb9443987a90be6 0xb441f98830829b))) (q (q (w 0x16fc42783ff0816 0x55448789010f8a 0x5341ef80a7103e 0x202c02688770ba6) (w 0xa343fb885f10ba 0x95c1348b4d002e 0x1d4c0688678814f 0x207c2c38ac1087e)) (q (w 0x174c1cd83a10b66 0x5c29e8385009a 0x8ec131823d0dd6 0x1ea405381d10466) (w 0x2a7a053c25710e6 0x1c3440f822110f6 0x10fc62b85cf1b32 0x253c4f8833d16d6)))) (q (q (q (w 0x226c2bc85871652 0x18942a085b305a2 0xc9c3b3831f0f8a 0x1ea42df802111ba) (w 0x268402681cb039a 0x21dc3fb884f0b12 0x21cc42783f510e6 0x994375820104ae)) (q (w 0x95c2e982e50f52 0x5ba053c017014e 0x13c126826b08de 0x5c1d582190866) (w 0x5c17585a281a3 0x53618181050f52 0x1ea413182651699 0x8c614d89688443))) (q (q (w 0xa36386848110ed 0x19e45ab809b1919 0x16a14dc7a900b6 0x79402d42ef89ba) (w 0x2cc4000838c863f 0x1adc316864306a6 0x11e425b853312ee 0x24ec26b84d5158e)) (q (w 0x189c31489a113a2 0x1f12000c3e90c42 0x1b2416482d105de 0x19e2177c0b90f52) (w 0x144c514435393d6 0xd4c2738a9d1b3a 0xc8c026839b10be 0x19e21a9c7a9002e))))) (q (q (q (q (w 0x13419183530a52 0x440f87a9002e 0x84397887705de 0x2e442e880b0fbe) (w 0x13424580170a56 0x379a177c44b0fee 0x13400b81551bde 0x19e40f283f88647)) (q (w 0xfa42bf80a31bde 0x10cc14e8323103e 0x864648804f049a 0x2e41778c65140e) (w 0x21cc3d48017009a 0x207c23a886885df 0xb443e2815509ba 0x1ea442e880b07e6))) (q (q (w 0xa6c3e243538172 0xa6e05c86c905a2 0xdcc6fa84ab1a69 0xeae02680170172) (w 0xeac33d862b0535 0x1a4c439835307fe 0x1cbc3ef85810f52 0x1f1214dc8770042)) (q (w 0x1b2412982d1063e 0x19ec541862b009e 0xeac40f84ab070a 0xffc1f384a30952) (w 0x1ea402680b906a6 0x1cbc2c087df0536 0xeaa14dc8770042 0xfcc31483ff1276)))) (q (q (q (w 0x202c14d82c9064a 0x21dc2c080b910ba 0x24ec2a583728537 0xa6c16b83250c52) (w 0x160443b85cf10e6 0x1fdc00b804d0172 0x34214dc2ef1062 0x344402e8753019a)) (q (w 0x16e4051857f0f8a 0xa741918679103e 0xaec648804f0602 0xa6c6328a070432) (w 0x13405c82ef1062 0x21ca14dc7a9002e 0xc4c11042bb87d2 0x73413442218536))) (q (q (w 0xf544cb42d78476 0x1d9c2c585411342 0x2d346c887f7009e 0x5c05c87a905ae) (w 0x88411d830304ae 0x886439829b0576 0x242c219829d0645 0x5c0268221103e)) (q (w 0x5c3d485ad0f52 0xc9c3fb4221809a 0xa6c12b80b905af 0xa3406d8a9a85df) (w 0x24ec26b84690b9e 0xbbc31086291342 0x88405c8105029a 0x4439414d8576)))))))) (q (q (q (q (q (q (q (w 0x18a449d84d708e2 0x14ac05c885d1016 0x1cbc026848b002e 0xaec11088770042) (w 0xbbc17480a6851b 0x1f7c14d80b9029a 0xb5a0a6c28d0442 0x1d4c08580a705d2)) (q (w 0x95c05c828d029a 0x8439787df0536 0x188416b414d8442 0x14fc27385eb1146) (w 0x42c053820905d2 0x1f7c14d82570172 0xe6c11080210e5e 0x5543e2804d002e))) (q (q (w 0x19e2053c14d103e 0x1a460c81350262 0x53440f80a70ea6 0x1ea442f8017009a) (w 0x80c0fc8514814f 0x29e053884e8173 0xb820a6c23b192d 0x196c706420980d2)) (q (w 0x32340a682f88443 0x31ba0a6c1e5049a 0x9343f78201179a 0x2a7a146c21903ca) (w 0x60c1f688e31356 0x16448883190db6 0x2dc1208c531152 0x1f9439e828d16ae)))) (q (q (q (w 0x1fbc13f835117b2 0x8643fa81e5122e 0x2644fe87648307 0x60c4b48433029a) (w 0x199c13441838432 0x32345f381e5049a 0xa364db803500b2 0xa6e5d885190685)) (q (w 0x288a146c28d0ec9 0x1c131806d0a52 0x3f408c80408577 0x15d41e340418fd2) (w 0x27415d8bd1054a 0x9345f3828d01be 0x60c3e481e5136e 0xb8206fc969191a))) (q (q (w 0x7941d48de70a6e 0x86c3b28099013a 0x1f9a07ec96901be 0x269c02041199b5e) (w 0x60c3e480fd0232 0x2740f283a9016e 0x35437d8d2f0e7a 0x25a406f821b0eca)) (q (w 0x3f47004041809e 0x80455482a51a52 0x1d9404e804104a6 0x1fbc06f820f0436) (w 0x106646896903ca 0x137412682050419 0x8f44cd40d583ca 0x3541018cd517a2))))) (q (q (q (q (w 0x7943f78be304ee 0x1e4c0c183c70082 0x1d9206ac0170083 0x37e3c981e5185e) (w 0x9a411d89250389 0x35402082450402 0x310c11380df0f26 0x5543c981e501aa)) (q (w 0x3f634d81c481bf 0x1043c981e501be 0x80407e40df81aa 0x8cc06a804104d2) (w 0x79406f8253136e 0x9dc00140df8f26 0x1e4c131826517a2 0x37e06f80d50082))) (q (q (w 0x30bc3b282830005 0x79402080d501be 0xd6c26340418f26 0x37e5ef80a681ab) (w 0x3f608f811d036d 0x46625684af12ed 0x1bc40bf8d7d017d 0x1bd20c1c5010e0a)) (q (w 0xd5455042058732 0x60a106c90f067e 0x48c10241838916 0x1bc428081830e06) (w 0x60e382817f0d9a 0x1eca102cb2f014d 0x2142119c6d700a2 0x63e3aa86ed031e)))) (q (q (q (w 0x350a11ec577014d 0xe449b424580a2 0x9de544835b0d02 0x210c02685991531) (w 0xa3609c809f0142 0x1014048830d0b79 0x116419382cd0596 0x256431087f9056a)) (q (w 0x255c2f688a30b8e 0x7641a080cd15f2 0x1cc412a83dd0f8e 0x90c4198d9f1086) (w 0x4ec09480670072 0x14c434082770eaa 0xb94082878b10c2 0x21c2048cbc504ae))) (q (q (w 0x29c27385931816 0xf2401c82b903d2 0x331a121c0910d02 0xa345e2823b0626) (w 0x5bc3aa42778ff2 0xc0215dc04f00d2 0x18844a582b304ee 0x76462e8327053a)) (q (w 0x94412a8a1704ae 0x9de3e387f90606 0x9340ec8a430569 0xa3449585c704ae) (w 0xaec34087550bda 0x9dc027806700d2 0x5543fc83030f8e 0x24449c427785fa)))))) (q (q (q (q (q (w 0xa345e28155048e 0xee412a409184ee 0x24613b828d0122 0x1d5c0e683230601) (w 0x91e30e8681051a 0x2a5c04880cd1065 0xc543aa8ded1b3e 0x31743e389990476)) (q (w 0x1e8c13f8b090146 0x1c1468ac30602 0x10c0e34091848e 0x1e8c17e8c5d0476) (w 0x90a021c091048e 0x3172021c0430122 0x2460fa8b57179a 0x17bc4e8864f0535))) (q (q (w 0xfb404880b702de 0x95c027827510ea 0x1d5402c86ed031a 0x3392048c04100c6) (w 0x150441989971456 0xfb425e8767019a 0x1bb43fc8875031a 0x93402c803504ae)) (q (w 0xc0c021882104aa 0x1e8c133875505fa 0x90e52d87c710c6 0x289c2b7814319c9) (w 0x238a0a1c043016e 0x28ac0a1424792aa 0x63412380cd1066 0x1d54180826b1042)))) (q (q (q (w 0x1f1c43187a304ce 0x1bb4128803503b2 0x296c0f581f9068a 0x50e3fc80430486) (w 0x22020c6c31718b9 0x1a020a1c3010286 0x99406841eb9586 0x1d540368833019a)) (q (w 0x27e457b819b1b22 0x1cc462e87f910a2 0x14ec44888b70b62 0x139c021804d002e) (w 0x1f1c13c80a30286 0x3460f5868104fe 0x5a0f5c1430099 0x139c06881eb0cd6))) (q (q (w 0xbf2068c3010286 0x31720a1c7a3031a 0x8643d18d9117de 0x50e10c8142831b) (w 0x2354026857f10a1 0x1b416f8b091bde 0x63402787a30602 0xfb40f0820317c6)) (q (w 0x2ac413286ed10ea 0x10c410814301a2 0x24426241eb8432 0x7841018be303d6) (w 0xc040c681431562 0x864021882101a2 0xc404f86808087 0x27a402640918086))))) (q (q (q (q (w 0xc434080a10272 0x10c10c809105f2 0x24653680168087 0x14c404882f10005) (w 0x24603186810086 0x33944ef80a31781 0x10c03485310122 0xdfa048c0630d02)) (q (w 0x6360218143800e 0x2bba0f5c0590d01 0x5c20b806d006a 0x2440c681eb0086) (w 0x7e6021801680db 0x12f4122822f1081 0x193c43a83ed04c2 0x17bc16682cb13a2))) (q (q (w 0x1f1c0668b6d1772 0x1e2c001826b0502 0x1b441981f91042 0x7ac376818f0ff2) (w 0x1d54021804f031a 0x10c672406d8122 0x1d5c053406d80da 0x6365fd80a68123)) (q (w 0x1b403381430d01 0x2304283406d8086 0x7ae0c186fa831f 0x1fd20fccc5910d9) (w 0x266c05342039bfe 0x90e20b80a6845f 0x29a122c27b014d 0x1614053424784fa)))) (q (q (q (w 0x9de2b980a684eb 0x29a13dc575014d 0x2204053427d89c6 0xa6e2ae84e0851b) (w 0x29a14ec56b014d 0x160c05342bb8ade 0xfe01f80a685af 0x29a174c40d014d)) (q (w 0x157421242ef8822 0xc4e20e80a685e3 0x29a1a1c41b014d 0xa0405343458ada) (w 0xa1614280a68503 0x29a141c283014d 0x157427343539456 0xea652c80a686ff))) (q (q (w 0x29a1d5ca99014d 0x232c05343b9968e 0x2c605880a6878f 0x29a1eac78d014d) (w 0x21e405343e7967e 0x8b611680a687db 0x29a1a6c34d014d 0x10bc053406b80d6)) (q (w 0x101653a80a687f3 0x279a205cb43014d 0x1574262440d8aba 0x105e55680a68823) (w 0x29a20dca6d014d 0x31d4053441d977e 0x10be55580a6884b 0x29a21fc925014d))))))) (q (q (q (q (q (q (w 0x2c6c053446f9692 0x12de64d80a6896b 0x29a25eca61014d 0x2c4c053446188c2) (w 0x131e48d80a6898b 0x29a26ecb4b014d 0x25e405343498692 0x138e69480a689c3)) (q (w 0x32aa273c9c7014d 0x270405345018aba 0x145645e80a68a0f 0x35e2298c885014d) (w 0x157456f45378aba 0x92e12580a68a97 0xa2a16ac2d5014d 0x15742e7428b8aba))) (q (q (w 0x15b62ae8ae28ad7 0x29a2b7c7ab014d 0x240c05341018202 0x15d634a80a68ae7) (w 0x29a2bbccb5014d 0x2f8c053458194b6 0x7a60f480a68b07 0x19120a8c151014d)) (q (w 0xa8c05345858aba 0x1362ae804c8547 0x29a00bc55d002d 0x157433b40c38186) (w 0x162e4bf80a68b0f 0xda22d1c55d116d 0x3c405343698aba 0x10f621e80a681e3)))) (q (q (q (w 0x821d8c55d0761 0x101c05340218aba 0x8de11b80a6880f 0xefa0f9c1f3014d) (w 0x77c05343bf8aba 0x57e0af80a683bf 0x29a0a3c147014d 0xa840534497892e)) (q (w 0xce01980a68543 0x29a0cac195014d 0x121405344ef89de 0x2d605a80a6890b) (w 0x29a0bec17d014d 0x157419145ad9882 0x29e34780a68647 0x157636582d111d5))) (q (q (w 0x65a1a5c34b0fb9 0x106c5e445bf823a 0x30344fd83768837 0x4bc09981bb026e) (w 0x174e12189de8b9f 0x176610c858509dd 0x1d722f3c5ab15ed 0x16e401245eb97fa)) (q (w 0x16e62e785eb0286 0x13bc45485e70099 0x174a2f3c5cf0286 0x30342ec81b1002e) (w 0x173c2dc82ab0bce 0x90c58e81748b73 0x16e42368411132a 0x57c49c45d38b9e))))) (q (q (q (q (w 0x85c20885d30362 0x173c2dc846d00c6 0x994131800888db 0x4c420c8b0e8013) (w 0x173e03189828b73 0x28bc606803b12e9 0x11c442145d380d2 0xfc437045d9906a)) (q (w 0x179e1f48ab287e3 0x1eba2f5c3371a19 0x9ea2f9c02516ce 0x13a439845f7813e) (w 0x13cc3fc44e98ff2 0x1dcc0d18d3c89e7 0x66c3e945ff9606 0x16f2301c7c90e32))) (q (q (w 0xabc15980890522 0xac431782ae8113 0x16f65c38b5e855f 0x132302c37516dd) (w 0x3843bb46078986 0x64e0d081928c13 0x7ac0c98c450fd5 0x136a0f5c6070327)) (q (w 0x7240e681e717ae 0x13642bc84248393 0xd043df8afd11ca 0x136e3de83ed0aee) (w 0xa84467822b0ba9 0x12ec25f87c309b6 0x226c33788990f7a 0x17cc25584d30ce6)))) (q (q (q (w 0x26c26244db8f8e 0x102e20582050ade 0x1ef4205813b082d 0x1d7425b817c882f) (w 0x1ef42058205050a 0x88c3c7417d882e 0x1ecc1518961009e 0x111419f838f072a)) (q (w 0x12f413d834106ea 0x26404f873908ce 0xe43ae84e10262 0x15cc2518385020a) (w 0xa8e12187bd0be6 0x39a1bac7bd12d6 0x1ee426d8225004a 0xcdc519848708d2))) (q (q (w 0x1ef412182a306ea 0x896261871681cf 0x130c38b818113ed 0x1ee46fa867b0b9a) (w 0x1bdc2f984690f66 0xcdc51980b7090e 0x1ef412182a306ea 0x39e3e180e70f5a)) (q (w 0x6ec05b80e11bf9 0x5f424e839d098a 0x1ee4269867b0b9a 0x12ac23485f30f7a) (w 0x60602780e70546 0x5b40dd81310e71 0x6041a981051462 0x222c0be8403009e)))))) (q (q (q (q (q (w 0x1ee4269867b0b9a 0x12ac23485f30f7a 0x1ce2073c0e70546 0x2b3c09a83df0716) (w 0x379c29481050eba 0x17cc45f84e50f72 0xa8c255817d0486 0x60607384bd016e)) (q (w 0x228c3378cb10f71 0x1eb439c87171526 0x1d7463e8135080e 0xa8c25585f30132) (w 0x6043d984bd016e 0x11ea1bac24301ce 0xf8402a80530b86 0x19bc1e583d109a6))) (q (q (w 0xf862f788a30c9e 0x13bc3d68a930449 0x1d6c3dd83e10f1e 0xa8c25585f30f62) (w 0xfb43d980b70682 0x1bdc04083850302 0x6ec070873901ae 0xdd41a983a102fa)) (q (w 0x6063dc80e7097a 0xfb40be8b6309c9 0x60415187bd01ce 0x19bc4b6854c81cf) (w 0xccc1d684091836 0xa4323865b071a 0x1d6c44183cf0022 0x6c24585f30f62)))) (q (q (q (w 0x461f4852b01ce 0x2684337896d1be9 0x4607385f30022 0x1f0a014c42b061d) (w 0x39c00d80c50022 0x15442d940118f72 0x138c13b84990626 0x1a8c2a0857907ce)) (q (w 0x1f1c3dc83e913ae 0x9f422785f30f86 0xd1c3df83c70a32 0x441a080e70036) (w 0x5c289804c8023 0x18c6b48776818b 0x5f6099841080c7 0xb820c0c89f0ec9))) (q (q (w 0x294c5ab42258376 0x325c0978c528547 0xa6c10c82df139a 0x89216fc1e50a5a) (w 0x3022199c9170eb2 0x75a199c3330536 0x325c07f41d78412 0x3bc05c8beb06ba)) (q (w 0x4840348b09012a 0x245c21988a9049a 0x4bc0eb829b0432 0xb416f817d0666) (w 0x3bc2d486b88173 0x5c10c81b51586 0xb7c0be80b903c2 0xb4419240b9805a))))) (q (q (q (q (w 0x4c409a876081ff 0x5f6236802c8243 0x3fa104c9330059 0x13d41b542df87fa) (w 0x2e64393433389f2 0x25940cd8567070a 0xfa442a834708ea 0xa1c0aa8817083a)) (q (w 0xc4c3b78ca107fe 0xefc212858b163a 0x13ec19d84f50666 0x7540e78bd109ee) (w 0xcce42d884703a6 0x13d4199836b07ed 0x4dc4cc433389f2 0x2dc3a58817005a))) (q (q (w 0x257c1588af3061e 0x164435f86b50c2a 0x218c6638ca10a36 0x7540e9876f17a2) (w 0x216c42a87bd039e 0x67c212800304d6 0x2c741ff81cf03a6 0x13d427d8017085e)) (q (w 0xc3e0ea833308fe 0x6fc4a58b350111 0x253c1f986210382 0xc6c393819b01fe) (w 0x1de427b84eb0606 0x21642cd88471006 0x1ef458e83ff0ede 0x2f446638863061e)))) (q (q (q (w 0x754650847f085e 0x67c27d8017084a 0x73c0e984f50666 0x126c20d892e8113) (w 0x10bc18780890b66 0x67c00b847f163a 0x73c27a81d50666 0x22627c84f709f6)) (q (w 0x11520cfcad50eed 0x29e40ca41bf93ca 0x1fd20cac4fd0b0e 0x5c17741c18322) (w 0x74e4e98454839f 0x3b60aa809d01d9 0x2c2429d85a104ed 0x27403381b70376))) (q (q (w 0xfc13b41d5805a 0xf741cf81bb1612 0x14ac22f809d03aa 0x1c401641d581da) (w 0x75602681d480e3 0x1c40db81bb0a7d 0x117c04e81d50736 0x5c121407181da)) (q (w 0x1c40d8807101da 0x3b6606802c80e3 0xd8a0eac071013a 0x6c2187c155013a) (w 0x6c304839d073e 0x3aa187c071061e 0x3762075c155013a 0x1c40ea806502aa))))))))) (q (q (q (q (q (q (q (q (w 0x174c03a88f48637 0x1d65ac8b8906fa 0x12ac159860f09a9 0x2cc50b816313ea) (w 0x15a413481ad004a 0x1942e98a1911ea 0x83401682e907be 0x76403a829b05d2)) (q (w 0x2dc18d80d5032a 0x19422d8155013a 0xec044807103aa 0xe7c01c8393005e) (w 0x1082017c30f03aa 0x3aa03ac33d071e 0xe7c076402f805e 0xcd2059c071013a))) (q (q (w 0x9ac17e8ce50606 0xc36189af15da 0xec01c8155016e 0xbc06d8075074e) (w 0xbe059809d00e2 0x274017839d01d9 0x22458c802f80e2 0x1d6038809d0eb2)) (q (w 0xd0422f84590035 0xb2059c3ff016e 0x4d428240d5949e 0x1c404e8075026e) (w 0x33941688aec80eb 0xc361826b0562 0x199430a8075016e 0x3122059c1550166)))) (q (q (q (w 0x345414381cd03ce 0x9f40db821b07aa 0xd8405980eb8692 0x117c17884210672) (w 0x1d40178155013a 0xbe038802f01aa 0x5545cf845f0559 0x1c40ea802f02fe)) (q (w 0x2ce0bf82ac80eb 0xf4c0758973135d 0x108419c80b306c2 0x7540bf809d05e2) (w 0xbc038807501b6 0x5fc5c1407582aa 0x2760388065005e 0x19404e80750bb5))) (q (q (w 0xbc0bf807103aa 0x196044833e805f 0x28d2038c089119d 0x2244b540758112) (w 0x2e044800a813b 0x2cda059c0891115 0x22458c40d58112 0x58e04486c681d7)) (q (w 0x31ba0cac0891415 0x22451941ad8112 0x75604484c4839b 0x5ca0f3c0890aed) (w 0x22462d41738112 0x99e0448266855b 0x243a178c08919a9 0x2243da430f8112))))) (q (q (q (q (w 0xcce0448c708637 0x31a061c0890185 0x22424640c78112 0xcee0448c188673) (w 0x5d2150c0890541 0x22426541758112 0xcfe0448512867b 0x22125c0890495)) (q (w 0x2242dc40098112 0xb8e04482e286bb 0x8321b1c0890b79 0x224205420d8112) (w 0x22604480c486eb 0x1712062c0af02b5 0x147c07a437d8182 0x17921c6c3af01e6))) (q (q (w 0x344a1c7c7fd019a 0x1ffa1c9c8bf005e 0x11b43ca439f8b3a 0x1d405b838a874f) (w 0xeb628c8a4680eb 0x20021d7c1911001 0xcbc195845108e2 0x36ac1fc43bf8ffa)) (q (w 0xf3e121839b032a 0x90c1cd83f90329 0x309a1cfc7cb073e 0xae4277861f0132) (w 0xe7e3ca82ab073e 0xaac15c81f30c3d 0xf4e1f784e50f2a 0x2841d5439f873e)))) (q (q (q (w 0x13bc30f828d07ab 0x14ac3ca82ab0572 0x15e4464880c8573 0xcc4195809f04f6) (w 0xe7c2348809100a 0x1ffc1a18de70686 0xf4c15c87cb0b3a 0x2cb4291861e87bb)) (q (w 0x1ffc19f83dd0486 0xf4c15c87cb0b3a 0xefa15cc795073e 0xcac4068afd135a) (w 0xae440288090662 0x1341cd8c0a8573 0x1f2a1cfc795002e 0xae41bf839f0b2e))) (q (q (w 0xe7e44188008573 0xf4e57e868d0ca2 0xcc4196832b101a 0xae43fd8809100a) (w 0xfa40cd8acc8573 0x130c400871d1106 0xf76196832b0956 0xe3c330864f073d)) (q (w 0xcb419580b90e7e 0xaac2d182b91012 0x220c59c8ddc871f 0xebc406880105a2) (w 0xe3c236873f0fc6 0x864404832d0656 0x1e542cb87cb002e 0x187c03b834e871f)))))) (q (q (q (q (q (w 0x22412489970ada 0x37dc1c787fb0736 0x5c02687cb0432 0x1de15c87950b2e) (w 0x84c0e183331891 0x22613e8219098e 0x84e196832b073d 0x9260a383131bcd)) (q (w 0x193c10987fb0c3e 0xdd433583bf0cc2 0x1f2c2ce880d0ffe 0x2024155827d0112) (w 0xe7407542138f2a 0xe3e14680670276 0xb4441d8b391105 0x99c3f18d8f1002))) (q (q (w 0xcac14680f1178e 0x20343ca8809065a 0x1ffc3ca838f0ff6 0xc27f81430b32) (w 0x1dc109880707de 0x2241ba40778572 0x11c4406421384fa 0xcac1f489650573)) (q (w 0x1ff41c7c32f065a 0xe3c0aa87fa873f 0x1ff440080770f62 0x1a9c116438f9012) (w 0x78c3d0861f0e7e 0xfa43f183dd0946 0x200444189a10cde 0x1ec4404832b065a)))) (q (q (q (w 0xebe1c7824300ee 0x187c25b83a10691 0x20141d7827d0a2a 0x1934516880d15fa) (w 0xcc4196832b1106 0x202440080770f62 0xf7c03a43af871e 0x19bc26940758956)) (q (w 0x5b411688a308d2 0x1054518804f0c3e 0x1e8439f819100ea 0x24046f384ab020a) (w 0x200403b87b10fc6 0xebc3fd838f0486 0x1d401e8794845b 0xac095873f1b1e))) (q (q (w 0x78c1a981050f42 0x8b411b861f073a 0xe3c12183af0ff6 0xae40080770f62) (w 0x187c18c824b0f29 0x1ec407180e502a2 0xe7c400403d80ee 0xf6404803d0257)) (q (w 0xf403b81e90f61 0x15d424b81ba807b 0xa0416181fb01de 0xc5c2ba41518752) (w 0x7cc26e861f0666 0xa0416181fb02a2 0x1dc3d8803d0752 0xf41e98804807b))))) (q (q (q (q (w 0x2034198832d0656 0x7a4404812b1012 0x14b201ec0770f62 0x16743e5412b84fa) (w 0xae01587ff007a 0xf608f811d0c3d 0x20341f584811565 0x276c37e832d0656)) (q (w 0x5dc0d386dd02fe 0x1dc3d880e5007a 0x1fec0348794823b 0x1ec401e888d023a) (w 0x5543d8403d80ee 0x13c557411d80ee 0x193c0d383d1009a 0x11441f586610dba))) (q (q (w 0xcbc196832b12ca 0x1fec015803d0ffa 0xbd4026411d823a 0x47423986fd01b2) (w 0xf43fe80770f62 0x69c1cc403d8056 0xf601e8800823b 0x5543fd85e71011)) (q (w 0x1f8c0cd832d0656 0x47e15c80770f62 0xac2cb83a70f95 0xf438e811f0ffa) (w 0x17c4406403d9002 0xcac35c85411012 0x5543fd80170662 0x165c3e580770f62)))) (q (q (q (w 0xdfc40087950056 0x251208fc02b100a 0x5ba059c3930166 0x18ac2e6832903fe) (w 0xcac441880882a3 0x248c19341ff865a 0x13c12b862b12c2 0x7fc48b824d0ca6)) (q (w 0xcb419581e50432 0x1f8c01e873f0322 0x5c0aa87fb1002 0xac2cb87cb023e) (w 0xae3ca80770f62 0xf63358235057d 0x146c23a85610d45 0x321415f407787d2))) (q (q (w 0x170c110411f8cd6 0x14c08b816c83ff 0x8b645987dc8443 0xb1419382411571) (w 0x228c16486210582 0x13c12b816d1176 0x10410c8917049a 0x2eec3bb423583ca)) (q (w 0x47c15f822d0272 0xe140b685ef0c9e 0xf448b8c0b009e 0x5c33581550b2e) (w 0x16c280403d809a 0xf61bf803d023f 0x2dc31584410545 0x2a44547867b009e))))))) (q (q (q (q (q (q (w 0xfa40f280411bea 0x262406e840c846f 0x8dc234856b19f6 0x8d46d0822d0a02) (w 0x5c026803d03ca 0xf601681550b2e 0x2f6c269856314e5 0xb4c05e818b045b)) (q (w 0x26140908baa846b 0x9060278597009a 0x4f625289d50279 0x734125c4190ec1) (w 0x165c026813d097e 0x12640e6424d8042 0x36641a085e6839b 0x35446d0824b08ce))) (q (q (w 0x363c28085971a9a 0x90412683850042 0x134126839b009a 0x2712125c241002e) (w 0xe540e68af7009e 0x7361258017009a 0x92c0e68a0d1389 0x374a0e6c04f009a)) (q (w 0x3822125c04f036a 0x2c24125824d8272 0x92e0e68017009a 0x12ac28084810469) (w 0x128c1d8873b1a6e 0x26407180e101ae 0x1346a887610832 0x7360e6824b0b2e)))) (q (q (q (w 0x16d40ec810712ad 0x97c2dd824f022a 0xca4114830b04ae 0x154280800101fe) (w 0xa3c1d88da1030a 0x26dc5178d4d19a2 0xb410d866b06fe 0x112c2c985950e76)) (q (w 0x7341d08023009e 0x1d7c6a88017009a 0x165c01087190faa 0x33ec11640238056) (w 0x7ac1d882d30a02 0x223405b8d370956 0x4d412080db16a6 0x5c0268d510046))) (q (q (w 0x8e0e6804f0b2e 0xe84011821d16f5 0x8e00b804d039a 0x36445f787a30559) (w 0xd0c0db41cd8432 0x119c1aa818c83d7 0xe6c1a942298686 0x29620780a4845b)) (q (w 0x7c211ac1a717fd 0x5146f841cb8396 0x12b457d41458346 0x9da0f8c02b095e) (w 0xc13e8583075a 0xac4159826b03b2 0x652120c5c71136 0x28dc04f81b90072))))) (q (q (q (q (w 0x6c4001824303aa 0x12f454e82a08497 0xa845a0424f84fa 0x7ac23142a180ca) (w 0x81c61480f883d7 0x87c0b1817f13c6 0xd044668c310bce 0x1dcc68b8247012a)) (q (w 0x7cc283823d08ce 0x11a41c283370686 0x2ebc01d81eb0bd6 0x93c2a483e70722) (w 0x92c13e83b90542 0x2ebc1f3803b036e 0x9f41dc82a10a92 0x124c26940958496))) (q (q (w 0x7ae13a84e281f3 0x6bc0d98cbf0ef5 0x13c08281cc835f 0x5aa0d9cb6d15f2) (w 0x962103c2b112c6 0xdcc426421f8322 0x2edc45342478956 0x21d420382db0696)) (q (w 0x1fd43a88189119a 0x1345be8d4c8313 0x8740af8cb88497 0x39405b824b0312) (w 0x37606e870b160a 0x5c00182811a09 0xa0445988fc82bf 0x6260af80dd012a)))) (q (q (q (w 0x2540c48a6f144d 0x3760af80dd02aa 0x37606e85431a99 0x13409c8a8b15ed) (w 0x8642d282f88313 0xd0c13e827b03da 0x3740da818903e6 0xd246de81ec8313)) (q (w 0xc409d8039009a 0x3740c4821d0602 0x31f4126867c8313 0x16c429e41b5809a) (w 0x4ec5b983a105fe 0x6d420c867d043a 0xc3c05d41b5809a 0x38240188dd28177))) (q (q (w 0x7b61a1867d0063 0x6d40f6852b0755 0x26470441f38312 0xc433e81f3031a) (w 0x6d40f6823d04fa 0xee41b140318312 0x224117827d0a92 0x25c2d4853c8313)) (q (w 0x11b46de80f1006a 0xa140dc8189005a 0x32f40268dc70062 0xd6c287403181ba) (w 0x4e409d867c812f 0x3c609c8d4c81bb 0x1ba41cd84471039 0x13c1288a950cce)))))) (q (q (q (q (q (w 0x83c31088a31aee 0xa940fd8333171a 0x1fd416182c70592 0x1454272827b005a) (w 0x28404f8099020a 0x1cb409c87dd0ea2 0x49c09887f50972 0x10520c4c1391a9a)) (q (w 0x139419f89010782 0x26410284bd031a 0x7fa0dac0a1013e 0x20741c3805300aa) (w 0x19bc43a82471202 0x17b4451800312b2 0x6d441780cd15f2 0x122c3c18081009e))) (q (q (w 0x1d44050809f020a 0x3c40c487c30262 0x1e440e40818056 0x65203cc2471202) (w 0x20bc0c682290736 0x19bc001887500f2 0x414040816d1146 0x1d44050809f0132)) (q (w 0x6243e188670262 0x49c0988d8f01e2 0x20625c87f480f3 0x27c03c81470005) (w 0x22d45ed407981e2 0xb4c2558875109a 0x213204cc70b10ea 0x15e404c87510316)))) (q (q (q (w 0x35c04d870b04f6 0x1e425181d501c2 0x1e446340998626 0x239c1b9409b8626) (w 0x26c39680811526 0x1e425184ab109a 0x33443a87dd0626 0x20604c882f0ea2)) (q (w 0x1fd416f88c70695 0x128c25588750f86 0x2134417831300f2 0x213204cc7c30132) (w 0x1e45e188c71a02 0x2640bf80810626 0xa040c7c30556 0x1454426805b04fa))) (q (q (w 0x3822040c0810506 0x1e40408099851a 0x2060408143000e 0x9e4191409b9a9a) (w 0x20604080790136 0x277c01685ab1151 0x28c04d8a130102 0x50a040c079000e)) (q (w 0x1e604080791c12 0x7942d640818136 0x32f427788cc8137 0x25204fc081000e) (w 0x14dc1d940a181c2 0x626040890481e3 0x1f74097809f0059 0x27e040804d0312))))) (q (q (q (q (w 0x163c269829103e1 0x228c1b2889b0cde 0x257454789ff0bda 0x7c20c4c0cd15f2) (w 0x1644269829106da 0x228c44d866f0b1e 0x5ac54782070bda 0xc601888cc836b)) (q (w 0x14ca002c02b0009 0xac4bb41ed8056 0x7ce015863683e3 0xa520fdc02b0b69) (w 0xac04541ff8056 0x45601581148117 0x2ef2107c02b084d 0xac30642198056))) (q (q (w 0x8a60158436843b 0x120a117c02b1bf1 0xac1f142478056 0x93601583b68497) (w 0xfc2127c02b0779 0xac0a742518056 0x60158000829f 0xe3208cc02b0231)) (q (w 0x4cc0ba402b8056 0x96620d802c82eb 0x19bc079814b09a5 0x2cac2f688a30bbe) (w 0x64416780bd0c36 0x1e8c00482d48297 0x1d441af86e9005a 0xe74255881d02fa)))) (q (q (q (w 0x12a425184b7070a 0x90c42680dd0cfa 0x1fa018c0310102 0x59c086407f8282) (w 0x38e071849681bb 0x1ca086c87f1111 0x11b405c40738332 0x28bc01b89388283)) (q (w 0x3ac0aa8067073a 0x2320ccc067073a 0xf641878569050e 0x554003813b0036) (w 0x954286831b0d26 0x6640b28937006e 0x652046c39d00ce 0xc6c447808d039e))) (q (q (w 0x24dc01b82550a1a 0xe74033819902ca 0x3342218af8811b 0x19c04680ea8333) (w 0x347a033c02d073a 0x19c0dd8067069e 0x90c251408d93aa 0x9c40fd81f0839f)) (q (w 0xb20f8c2b113de 0x15941584271940e 0x134a13ac2d10b1e 0x257c49d8455176a) (w 0x8a213dc6210c52 0x135c1b7800f095e 0x24ec07a80f309a6 0x81c01386130bc2)))))))) (q (q (q (q (q (q (w 0x2f40c584c10562 0x3c08b802a804f 0x5ac47484d309ae 0x17842e5893b01ea) (w 0x2b6a007c0bd0316 0x21421c80a90bae 0xae148818b01e6 0x12bc1b681f10439)) (q (w 0x134c26b81170026 0x228c33d816b11d2 0xa4401585dd0bc6 0x184c4f885910566) (w 0x2f4013800f0d7a 0x1bfa007c4810316 0x16ea009c82105a6 0xe6c046402783f6))) (q (q (w 0x17403486de8057 0xb40698aa280bb 0x21613e84b480d3 0x1cea054c1c10ea1) (w 0x128207ac7c90322 0x86c5c8411787d2 0x386070835c8317 0x7065a985a70315)) (q (w 0x37d4149837103ed 0x188433783270652 0x7de1188b5683e3 0x96c292820f1579) (w 0x7ec08c420f84be 0xf2c1e6801506ce 0x5611081130922 0x18ca006c00d0059)))) (q (q (q (w 0x12f41ac80d7013a 0x256a089c24307da 0xd0c2fb411981b6 0x87649a88488437) (w 0xbc207ac0f50fa5 0x88612982550402 0x1dca114c2650059 0x49c08d42318cbe)) (q (w 0x16da08dcd8f0832 0xb2093c1230302 0x61439d406380c6 0x35c0c641858e32) (w 0x95626181ce831b 0x2fc0c981230042 0x139c09340bf8a42 0x49e0bf899d03aa))) (q (q (w 0x17e02f86870419 0x364c02b84b10c05 0x66c2ff805f031a 0x49c0d88b030ee6) (w 0x2fc06d8485012a 0x842cb860280af 0x614668405780ae 0x67a02fc0210b2e)) (q (w 0x166c08d8d6f080e 0x17c6c780f50462 0xc440ad405780ae 0x84417e40af815e) (w 0xc5407d819f0252 0x148402b817f008e 0x15a023c5e91b1e 0xc6402b40bf85fa))))) (q (q (q (q (w 0x363c09480bf1b1e 0x2fe02b845d00ae 0x7416e820102e5 0x2ac057815d0016) (w 0x2fc0cf812501ae 0x363c290805702fe 0x292057c0470bd2 0x74032800b04f2)) (q (w 0x49406b80ab0846 0x1240cf807105c6 0x17a402380af008a 0x15c0bf85211b1e) (w 0x1260ed802c808f 0x11e02b817d008d 0x6ec01083751b25 0x69c5b484cd00af))) (q (q (w 0x35aa052c17d046a 0x5c46b78d7301ee 0x306a057c17f0fe6 0xaa433740bf83da) (w 0xc9a06bca69037a 0x93454340f7860e 0x46e120867281f7 0x1ad430a87010561)) (q (w 0x6cc01641258d7e 0x6ca094c5cd024f 0x56e0168ddd114a 0x11520aec1cd0059) (w 0x226c2e3895904ea 0x226044802c82e3 0xb20b9c0590375 0x77c016418583c2)))) (q (q (q (w 0x67e605802c8337 0x35220d9c8c51069 0x32c0fd41bd8516 0x85c09d80d08197) (w 0x8845ab41cd8d02 0x72e13181ca83b7 0x4606680110f65 0x77e60d83731041)) (q (w 0x76e0f281f703b5 0x6a0f0c47903e5 0x7b605b80cd012a 0x26da0f9c1db0059) (w 0x3c20fbc1db0c96 0x7dc02780591a1e 0x16ea02cc1e50a5a 0xfd42c440f1822a))) (q (q (w 0xe4c61b41f784c2 0x7c42ad420188d2 0x4ac01641f187d2 0x37d2108c9af041b) (w 0x19340b58c1b002a 0x7b412085ed0ce6 0x1eb414787d307d2 0x1343ea875f0fc2)) (q (w 0x13446682110b3a 0xbac0b540159a2e 0x90431285ed01fe 0x210c3db82d103da) (w 0x13410880150fa2 0x25e04b8392802b 0x3e2108c1550029 0x7b412081b50ce6)))))) (q (q (q (q (q (w 0x1eb414787d30402 0x84400a87d50fc2 0x3fa07cc59d009a 0x9040b5862505d6) (w 0x6c2ec81b59bd2 0x9f40f68835012e 0x210c168883f0fa2 0x84407c87b7135e)) (q (w 0x56581804d002a 0x25e00a816701e9 0x11407488af0189 0x26dc0ed8009006e) (w 0x260f282530446 0x59c6bf859d012d 0xc2c0134015802a 0x30d416c8019061a))) (q (q (w 0x268431488e31082 0x9840fb80731146 0x66083810900a2 0x2d5c646818b1611) (w 0xca42ac82c90a82 0x16ec0658150804f 0x6c013825f0642 0x18ac4e881e500b2)) (q (w 0x306c33d8675005a 0xfa4186830b0292 0x6436c81070212 0x1f7401e80210e32) (w 0x663ea875f0fc2 0x18a4000893b1429 0x1c6400c8c350003 0x1f54295848b0042)))) (q (q (q (w 0x1f343e983e90fc2 0xfa400040198fba 0x19ec02a8da68003 0x41c60d811503f6) (w 0x862013c1490212 0xde1c58a8f08fa 0x2a441c4847d03c1 0xdc08a8053121a)) (q (w 0x97c47885bb004e 0x3fc194830d0616 0x8438c8001004f 0x122c00c87ad051e) (w 0x1d7c3ea852b002a 0x1f343e983e90fc2 0x1a7c0f840198fba 0xf60de802c806f))) (q (q (w 0x285200cc5970031 0x11600d81ed0236 0x4ac10987ad051e 0x1f4c3ee83e9005a) (w 0x14600c80150fc2 0x17b407f82eb15f1 0xb4412080598c4a 0x25e00c820c80e7)) (q (w 0x1cc426184050d01 0x3dc01b40c58216 0xb2c50840378c42 0x1a442fa830504da) (w 0xdc107825b04be 0x17bc451846b13a2 0x31457c8a8f0716 0x21d41f4802d0cd6))))) (q (q (q (w 0x13f4430878b0f8e 0xde1f2827d0a56 0xa9c04283ff043d 0x6c23880810f86) (w 0x20600a827d06ea 0x18ac46380ff0e2d 0xffc082810b05d6 0x37d40e98a8f0cf6)) (q (w 0xdc238808107d2 0x5413e83750036 0x25c1ba801b0022 0x14400c827d002a) (w 0x90402c801a806f 0x1ee44b8837503da 0x14401b8851041a 0xde00c827d002a))) (q (w 0x7b400d84710369 0x25c3d98ddf06ea 0x1f344108813103a 0x5400c827d006e) (w 0x1bc1550033 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,53337727782238280354887999100576595997),(1,1917106),(2,1787947744971800582),(4,318542681237272915438433690629870311317646),(5,98967590600851),(6,87420973473808),(7,164713282907300581937537245383196120678425),(8,4766908536861892264854642502131735),(9,927825091356991543),(10,127008224264223),(11,1917043),(12,71032915225965300008878111),(13,1753174),(15,15705260215),(16,12483534963),(17,14429347855),(18,12215115830),(19,239463482126555681854071458515507069612819741176750109),(20,103366958025213128301256783),(21,129207382008015),(22,174),(23,14161666199),(24,118210050277488),(25,1058466318552809536),(27,71032915135891658194026527),(30,1040455771220271219),(31,134704066871402),(32,15503646784),(33,1058448728514486392),(34,38385799113560574759517866094296825887),(35,1761313),(36,842260001467932702),(37,14631256171),(38,1785971),(43,7932937721291893522570),(45,15436537953),(46,788217355561451536),(47,102265185525793),(49,87420973473825),(50,14228750536),(51,14698537099),(52,87421443268753),(53,7969961827575354515570),(54,102816082419832),(55,10671497359),(56,119311441690777),(57,38383912832128113174204519543524810774),(58,547234484875516184432147161114),(59,2454456322406842629050850762940448),(60,120409073803376),(61,1058466322848489614),(63,981886975428763675),(65,120409074057373),(66,71032915243979706371031154),(68,129208119943282),(69,465561775529117575924051373723523234783266),(70,1058466873409659082),(71,1277980),(72,842266599142613106),(73,128655343976476),(74,127008022642802),(76,1058448727105159282),(77,8523220017003560591474),(78,14832853192),(79,10671513712),(80,1040449722094084210),(82,118208171581585),(83,8671010163818981802098),(84,86868935581729),(86,1697910392007360544),(87,128649974784033),(88,968391028410359922),(89,1040453024387555530),(90,68614620905421122489802866),(92,8523359635189951357043),(93,1058462474557333643),(95,33618462754481151593722803553762962172835118252064),(97,8375808215990702096498),(99,1067469673812541582),(103,8634062630275668721692),(104,8486344543255389225080),(106,14832697501),(107,20106906153539448682002546451022028822),(110,981886983817388059),(111,1058472919313989746),(112,1040451924875534483),(113,1040449723704696946),(115,986406528108871734),(117,986402131404865678),(118,113810124980362),(119,124807254859944),(120,2028377149487147582856308617043978),(122,102265185058849),(125,155185875094005305429377127048888541528096),(126,94018915770523),(127,11806461178467179749408),(128,995415378846400626),(129,11409866894),(134,102814739865633),(135,129205234262170),(136,10201727009),(137,4685778901470670061390293984551026),(139,542281209981927381692559122446),(140,118208171548817),(142,788217356501598353),(143,126456320942195),(144,986390583647100986),(146,113943435466711315293397014),(147,86446866914381592246091807),(148,130874890785219214416543775),(158,66499000662538279307149450),(160,8523238031402942586995),(161,15705006227),(162,34155733486830477442940945),(163,1058472916428152946),(165,240186966387719739778397323289),(166,69823841746828046554751146),(167,47688082829932397421023843468236267546),(169,100949475365906288218857546),(170,1695927),(171,8043600154838469697559),(172,113256207884352),(173,581888338956221946707763789855),(174,129205166882958),(175,15704973424),(176,8117346603139205382289),(177,98968060395688),(178,1035945575932575886),(180,1967611635298214628990811881299983),(184,1042382087327481035551121268758),(185,1022413332479615119),(186,842269348257259659),(189,932341340871843987),(190,14429937823),(192,702641815480442913),(193,83567246057496),(194,15503532199),(195,6491138638914222472583497078161440),(196,1349350269887736214376939605601358411091664922),(198,8486470661086244921458),(199,1292589724481404966),(201,10470228001),(202,120410617757896),(203,10470162465),(204,26297162157928485549760538),(205,1058448729051570290),(206,1053959973032108121),(207,129207784521915),(210,986375740105891982),(214,842273747646120104),(215,1612415116274950179),(216,1917146),(217,981886979790856219),(219,11476811914),(220,12013682826),(221,15234908298),(223,36573843362474465589395478),(224,1058466320700661899),(225,1040455770481967273),(226,15704997952),(227,11611029642),(228,71031107332450595076563090),(229,8671005642625088069777),(230,8486488665040870326392),(231,990912328974418034),(233,240186967199498103152007438358),(234,986406526230118514),(235,8523413693229088161951),(237,1040432130981806222),(238,8043708259925788049435),(239,106393072693605826090950688),(241,1053963273782313099),(243,69823546729544850863652978),(244,102816619053134),(245,1058472920119418994),(246,1040394189776609303),(249,127005875159182),(250,100617193595030),(252,128658296356969),(254,126455045496929),(255,15089702383366206349318),(257,13208904651217364893760),(258,1017933926738837618),(259,16926990841650492131721238),(260,113810192195738),(261,544749839051600474697813344396),(262,129208119910514),(265,71032915284528045936205938),(266,1058472916629209118),(268,15052993577442286829597),(269,1098996516981465202),(270,126454441230369),(273,8633913992245169733770),(274,8523359645634909061258),(275,927828394523099279),(276,11879653521),(277,12215058489),(278,8670956121173276180594),(279,1012721392360838498943123038222),(281,7600878292668978028559),(283,38385170492560083569136931201177870362),(284,130307833036971),(286,124258908258418),(287,6899870500923605393498),(288,127247965455200005283831830),(289,120410953375858),(290,102816485367922),(291,297135835857889432578000748568),(292,8671010166567827824754),(293,15053052125886106181711),(294,155185875094005305429377127042839549837335),(295,71946777681974601931646337049015083037),(296,2292159902540046377447467346436130),(298,986406526431477874),(300,103366643630194),(302,10604183585),(307,842272098110136459),(312,129205167063182),(313,100066161795102),(315,134155586650226),(317,794823699591872109683300106262),(318,129208120270962),(320,102816619585650),(323,837769598330101906),(324,8633913983448204361744),(326,102816350814322),(327,102266795671609),(331,8523413693231168676015),(333,15705333875),(334,134705409581170),(339,12214730809),(342,810744151738220686),(343,93702598165047054264844328),(347,299615645461932312132623532057),(349,124808731189362),(350,102815008735371),(363,16443416690),(368,1040455773099507878),(369,64987289796530653948436616),(372,118211795902578),(375,120410819158130),(381,299615645461932311582196629529),(391,116562259992721),(393,120410684416114),(398,45639348037428601246072864),(399,100617059360865),(401,932344090925940851),(409,98967590600871),(410,36572404390318332344270870),(412,981886985429156008),(413,1058466322848104590),(414,8670987648569691291822),(418,134704335839346),(420,1058472919582457970),(422,986399381619105906),(423,1058466873409659027),(424,7637758287067730985106),(425,986406529451376754),(427,10671480971),(436,8080637785666051260531),(437,129758144512187),(441,12987052816778924843040),(442,8338914727845095194738),(443,1053945127813472394),(444,1035945575864393792),(445,981851246267523162),(446,11437526309087280939033),(447,15436898419),(448,120410416078912),(449,6862904951883411439632),(457,127008090284239),(459,846820507706706249576388157522),(466,15503999159),(468,842273746773524594),(472,102266796138550),(474,15200626076826045120544),(476,124259244089458),(477,129207449002171),(481,34155991763780352463994912),(482,129758144315579),(483,1058473471284658290),(487,1058466323385409650),(490,7637753772471443406954),(493,35365286486746860660088850),(498,3579060206902842753046),(502,986407080079966322),(512,846820506821127387566534443087),(514,990912325082046578),(521,279803768244540444497489870862),(522,1058466322915647630),(527,87971601793169),(530,1099002568590942322),(538,837722862441324602),(541,12987543773460409483296),(542,8670960626972531286130),(543,846779546565165170),(550,55497419007054343473973257905663180870),(553,111229661834623443360555056),(555,103367622153040725921095702),(558,12550758539),(560,1049459124130234482),(567,124256962101362),(570,279805582297415733729571758112),(571,12618117929805699014681),(580,1035941726299537547),(592,542281209391555010140188172302),(595,837753099548024890),(601,8043618185727237677083),(603,986406527370879090),(606,986407080079573106),(615,8670992146122004381841),(623,194621209395299),(626,15705358563),(628,10469965857),(630,711654509541597217),(633,9664659489),(639,15705006261),(640,12483190880),(644,1058470169058599051),(645,450657930411919904025178538010),(648,127008761127078),(651,716158112994885782),(654,29319845722928921377816598),(659,1860102650487038022),(662,127008761110703),(664,118211795632242),(666,130305953980587),(667,7785363769252576936051),(674,927841585306673206),(675,8670879544034477555811),(677,102265185525790),(679,120410080764061),(686,981886985562497081),(687,102815948292238),(692,12148154512),(693,117660227362905),(696,34155991687204313848086545),(703,542281211494560396289652293646),(704,842273747041992818),(706,6899902032168378056819),(719,1837531327244222522),(721,842273197487636595),(731,120407194820704),(735,716157562769244193),(736,824246703410585742),(739,3449143),(740,15975173134247602159645),(742,3547423),(743,8671005642625087955083),(744,13825605713),(748,119852807954519),(753,3547417),(755,34155733468823776722993184),(756,10604380193),(760,299615645646426784365235789894),(761,12214255649),(764,1396207697397170198),(765,1783488131715776570),(766,111611974123661),(767,119859250855969),(768,10884029392041627942946),(769,102265050841121),(770,127008157278374),(775,2892087),(778,3547447),(789,3547457),(792,3252579),(796,720663362091032723),(807,3481935),(822,126453636218982),(830,9799024752),(832,9799024760),(837,10588940058399664103456),(848,103366643785875),(850,36573843362462369485094944),(865,128657491673142),(868,11806208973589243494429),(869,119859251167286),(872,511822898926746058105587992600947309428764),(874,1058459725644292241),(923,10201276503),(944,102264380407866),(946,9799024704),(950,995409330659524750),(953,14631256160),(955,9799024736),(960,12550774955),(972,299615645461932311582263738393),(977,102816485294234),(978,819754099772031030),(999,963872582959571002),(1096,120409073991837),(1100,3383655),(1101,3449209),(1105,3383583),(1107,19647258430245742634549270),(1110,126451421356128),(1114,10201464921),(1116,113260301500449),(1117,19647110820264355939172366),(1123,120410617389210),(1126,14631256176),(1133,36574286124865180886564896),(1141,14631256184),(1143,119859250970654),(1144,123616834470152191827386402),(1145,126458468450406),(1149,986375739837407374),(1156,571996609764109550677930729494),(1158,24181431311140196295327758),(1164,819740898450939932),(1181,3514721),(1185,837756952402681914),(1187,120410416455834),(1189,3383607),(1190,11812520078),(1193,2398324453952576544793),(1196,3449175),(1197,87421443293329),(1198,26599578080272879938953242),(1199,3383639),(1206,117659958714422),(1208,12214599737),(1222,100615381467274),(1225,788217356300238987),(1231,716157562165067866),(1232,3383631),(1234,34155733468823776454246414),(1236,968388282987126926),(1239,15705260218),(1240,118211795427475),(1243,1040432130981970062),(1250,9799057546),(1254,1058442130840871051),(1256,3481969),(1259,34156139369260888915304480),(1262,927828391167139870),(1266,1544801199621603384),(1272,13872496542762679066649),(1277,71032730812578761746538634),(1278,129207784136843),(1279,26296202859679909463449626),(1280,1058466322848465038),(1282,13872496541113814548536),(1287,8634062628074900676755),(1288,19647258430258388293386262),(1290,12987052816778589241376),(1292,96218677321870),(1294,1884256),(1299,1035946125889749142),(1302,3449191),(1307,118211594494102),(1309,986406526565638286),(1314,3023159),(1320,2373324208112046637570627813646370),(1326,12987016787981636993041),(1327,34156139369260889183739936),(1330,1022417731398590602),(1341,8634067138824709456076),(1343,932325396946477086),(1347,29319698144468883111936022),(1348,1040449725315375251),(1350,26296534923593984359268377),(1351,29319698112917294823981078),(1355,1040449725517127830),(1367,986376289995956366),(1368,1040428282691272873),(1369,29319698112943136233275424),(1370,127000640020519),(1374,13577312604388730871887),(1384,15704998008),(1386,711649014735183905),(1394,34156139369260888311283782),(1398,15705260096),(1400,14362542169),(1401,11437373169657520209951),(1404,10551929453568162258970),(1406,13208413754460270772294),(1408,542278793642921171429886263318),(1409,14631256128),(1412,12013723786),(1419,981870487184056384),(1423,87971601694743),(1425,8633913992245169840270),(1426,120960976576587),(1428,34155991687204313848217632),(1450,1058466873409249419),(1454,8043748777478558138458),(1461,1103511116020621519),(1474,1062970472500002995),(1482,1044962121573064870),(1483,986404327542382734),(1484,120410080534685),(1487,963870386017198219),(1494,8043496572600890507354),(1497,12617969311018801094687),(1501,12322934001327489499150),(1505,986376289995923603),(1518,7600743172038122463310),(1526,129207784300717),(1529,87421577068602),(1531,981868288160776281),(1532,981886983817895994),(1542,932341340804628618),(1547,129758144512139),(1549,12987016787981905813536),(1563,117660227149882),(1564,846779546028163223),(1567,824246703410618515),(1574,127008760807562),(1585,8634098664021563957402),(1586,1058449279075877039),(1589,927828395059970191),(1590,124806650757288),(1593,13872496542763753201720),(1600,8043744286519219970071),(1607,66498483964537087903039633),(1608,8080516174183870578843),(1610,8523364137141049614495),(1619,15704998003),(1622,8117382631936224346265),(1629,113643491624268673533354039),(1634,927841584031473721),(1639,8670987616130876784779),(1640,12483190848),(1645,128656686399566),(1647,13872987473606244515896),(1648,128655343992862),(1650,15705260152),(1652,128655344189494),(1656,119859250921496),(1660,12987435652984156684320),(1661,837753100084912186),(1663,1035894442332856384),(1666,15704998000),(1667,128658297012326),(1675,119860593377358),(1688,102264246001680),(1691,102264782872600),(1693,128655343943704),(1694,119859250855952),(1699,102816619585674),(1702,12483190896),(1704,12483231859),(1707,15704997984),(1710,13208765039629923311714),(1714,1058442681200550027),(1719,128653464518689),(1727,119857371365409),(1731,981897974974726225),(1735,10604478497),(1741,129205167005838),(1744,113262180851790),(1758,8671005645374336917646),(1761,215419400557778545337688121373),(1762,11812552870),(1763,15772115115),(1764,13892837519),(1765,127005875323022),(1766,15503646887),(1767,113810125045910),(1769,129205166981262),(1775,113261912113209),(1778,11806974655895244832800),(1786,12987016787981637378080),(1794,981886980864598043),(1796,129205167079578)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2457769 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x19cc1d880cd02e1 0x2cc00d847106e6 0xe6c046839b0956 0x370c261872480a3) (w 0x9bc04680b30036 0x1443e987b912e2 0x641cd80371aa2 0x9240db4037802a)) (q (w 0xe6c03380370692 0x334400cc0150032 0x10600c8040806f 0xbb430a85f901bd) (w 0x2a1c547867b0682 0x7b400d8471142a 0x9f402087af06ea 0x1f2400a8159006e))) (q (q (w 0x10600c87eb0ff2 0xcc07581470ec9 0x1041cd8067006e 0x189200cc0150032) (w 0x363a01bc0ff0482 0x59c02f40418986 0x10143bb40518032 0x363c00a804116aa)) (q (w 0x14400c819102ce 0x2d542028ad480b3 0x59c6c780150986 0x14402c80190fd6) (w 0xdcc0ef88748033 0x26dc01d822280a3 0x16614d803c8077 0x2b42040c019002d)))) (q (q (q (w 0x12dc11140978032 0x13c01681e5136e 0x2ce3e682430942 0xffc0f2803b0951) (w 0x74c016804f020a 0x3161f4816f151e 0x13c17082bb0941 0x2dc01681e503b6)) (q (w 0xc33d85cd018a 0x2cc00d8c37142a 0x1f343e987dd07d2 0x25c00a80810032) (w 0x12ec30281e68167 0x6ec0f184bf013a 0x33a04ec24301c6 0xaec11b81050216))) (q (q (w 0x11c466d800302be 0x794296809d0036 0x6e40dd8204813b 0x90c261840503c6) (w 0x5404e802c818b 0x2cc04b80810032 0x14b204ec0191aae 0x1014016800902e6)) (q (w 0x11c6c785e90082 0x640b3809d02fe 0x1ca004c0150102 0x75400d4073819a) (w 0x33ec0628112813b 0x2dc12040b388d2 0x2cc6fa80950ce6 0xfa4022828f0f5a))))) (q (q (q (q (w 0x1f343d6828f0fba 0x20400c801502ce 0xda022c009012e 0x9ac05b820705d6) (w 0x39c1688003012a 0x6c0398ce88167 0x20400a80450166 0x355c00c8009012e)) (q (w 0x166c6b740098032 0x59c004804581ea 0x2ce0aa80098032 0x316224829f050d) (w 0xaca065ca890375 0x12ac0ec84d30c1e 0x32c23081cf172a 0x11a41688a97016e))) (q (q (w 0xdd41c980e70486 0x6467440cb80ce 0x1ad465d40cf8166 0xca450a894b0aa6) (w 0x9ac312867315e6 0x1cc3ee80030482 0x6c06780cd05a2 0x2cc00480190196)) (q (w 0x355c00a8081012e 0x59c00c80450032 0x2400c81c48013 0x1eb414780268013) (w 0x8438c8001023e 0x122c29587cd07d2 0x1d7c3ea804d1aa2 0x51200ac0090fba)))) (q (q (q (w 0x18436c802784c2 0xa3c25584bb018e 0x14e40108155027a 0x5419e80670736) (w 0x1340b3837f0fba 0x5c28085970012 0x1ac02b401599a2 0x40406a80bb090e)) (q (w 0x3fa022c0b1135e 0x96c315889b0da2 0x306c1e1867b0ce6 0xb8a02bc75f0faa) (w 0x2ec3b080ab191e 0x7bc00e80570f9a 0x11465681610672 0x1be469e80b10356))) (q (q (w 0x1eb4147800f004e 0x26bc082801500b6 0x146c3af87d500fe 0x3743e884931c0a) (w 0x7600488f311d6 0x257c0aa8bb30f59 0xdcc23a866f0f9a 0x23ac00e801b186e)) (q (w 0x1254702800911e6 0x763e987d10926 0x9e004805b0365 0x11a426f8d5d08c9) (w 0x226c0ff85910d0a 0x189405b80c91132 0x157407f8a110c42 0x20fc28d80270966)))))) (q (q (q (q (q (w 0x23cc475804b002a 0x1dc417582ed0012 0x157450840278b3a 0x3ea02bc4b31902) (w 0xd1c0d985d91b0e 0x6c02b815503ba 0xbb41758771004e 0x59c479801d0b3a)) (q (w 0x104a00ec0150012 0x1f343ee800500aa 0x1394295822d0bf6 0x424083805b06ea) (w 0x2dc1c287d30e32 0x90c0ea8353118e 0x163af81050916 0x11c41f481691349))) (q (q (w 0xd1c3ee87d3004f 0x6c3ec81550f9a 0x5400e87e1000a 0x231c38c40558012) (w 0x6fc35f83ff049e 0x1f4c06684711976 0x1eb414787dd0a36 0x1f64002801b00aa)) (q (w 0x7400a80090fc2 0x16c50e4005820a 0x27202bc00900ab 0x1c5c50880b7019a) (w 0x193c0a9406b9232 0x1164330885100e7 0xe6c0668821068e 0x21ac56888750f8e)))) (q (q (q (w 0x151450a407f870a 0x257c315866f01fe 0x20623883970cca 0x1f040fc82d10d49) (w 0x287423880810736 0x73c1ff801b00fe 0x1ac26188c7094a 0x42c17682eb00ae)) (q (w 0x41400e80050b36 0x1600a800902ce 0x2fa00ecd650ec1 0x11e423e89d11276) (w 0x3fc35286270c52 0x72035c3e90a36 0x30dc0c4401d831a 0x34f400e807f8036))) (q (q (w 0x2ca4016825704c2 0x1f5417d83e90df2 0x1543d689af0fa2 0x1f643f087dd0a36) (w 0x3a00eca1d0f9a 0x1f5437c8cfb0296 0x15c2007c7e10ebe 0x1d4267408187ea)) (q (w 0x13241dc82e91362 0x192022c9af008a 0x312032c30f1352 0xba416b85311362) (w 0x184038804500ca 0x34f401689af0daa 0x1fc022c51b0102 0x1f443f087d5001e))))) (q (q (q (q (w 0x1f7400e8a1d0f5a 0x143ec8055051e 0x2332007c009002a 0x1634218830514a2) (w 0x18841bd859101fe 0x22ec2f688a31136 0x20dc3b888eb02da 0x3c4103401d8b3a)) (q (w 0xb9c182830704be 0x1dc46c3806b1652 0x287428d859d106e 0x12c68b8053119a) (w 0x1b2c2ae801d11d6 0x3c00488f300aa 0x164200ec015000a 0x1140ab8bf7024a))) (q (q (w 0x146c2ae86cb0b3a 0xb9c103404591d6 0x11450e4053914e 0x14c640805511e6) (w 0x1b2c2ae801d119a 0x24007859d00aa 0x179a007c005002a 0x65200ec9d70a5e)) (q (w 0x53c3984045872a 0x1d61218a2680cb 0x306c23484ab0879 0x114038407f9bea) (w 0x12f451b870f008b 0x17340b580b7017a 0x21d4428807f0cf6 0x1fc3ee40718486)))) (q (q (q (w 0x1d405b80530fa6 0x39c16883c90cde 0x5ac05b8a2680eb 0x39c03880751146) (w 0x113203ac3c90486 0x214402883e507d2 0xd1c0cc895d0852 0x218443588750f8e)) (q (w 0x15c007848b0012 0x19bc2f7864f0792 0x146002816b1146 0x11c422b8df510cd) (w 0x19bc0288a1d012f 0x5ac2f688a312b2 0xf2403a801b0022 0x3c02b80050012))) (q (q (w 0x192028c52b002a 0x1e2c43084ab0986 0x6c57c802b10a2 0x1f843e38821079e) (w 0x28dc02286fe80cb 0x14c05b80bd097a 0x39c1e782d10f9a 0x4402940458486)) (q (w 0x543d987cd1bbe 0xca414c88f08023 0x1f742cf8cdf01fe 0x1f543af87ad051e) (w 0x228c31085ed1136 0x12ac1b987b880eb 0x5ac451866f0056 0x2741688052813b))))))) (q (q (q (q (q (q (w 0x54004816b00ea 0xaa029c52b0916 0x592015c3730956 0x19ec2e6816d009e) (w 0x14c06687b90056 0x11400d80110736 0x14004805100ca 0x4600a800f00ae)) (q (w 0x9ac16889ff0035 0x2b440018ce906ea 0x3c02b801109ca 0x1600a8009000a) (w 0xde4013400f9606 0x1c6c12a87e50036 0x463e481050216 0x119c26c83410405))) (q (q (w 0x5ac02a80b706ea 0x19ec33785cd1132 0x3c008824300fe 0x243f287f5002a) (w 0x2a3a013c0050ff2 0x6a022c471049a 0x5640088045004e 0x1d8c00a87e50fea)) (q (w 0x243f887f90f92 0x4600287eb001e 0x2dac0b2821b0ec9 0xcc19d839b00ce) (w 0x1db41a78764804f 0xe6c20a8027061e 0x54008803300ce 0x7140078009000a)))) (q (q (q (w 0x1842a34005800a 0xf5c1ec834115fa 0x6440048a1c801f 0x465818009800a) (w 0x130c2028b550ec9 0x59c6c7805f038a 0x1600880050012 0x1f32004c25f0651)) (q (w 0xb340044011886a 0x565ee88208013 0x652013c0af1095 0x3c18783fb05de) (w 0xe6c015866f1132 0xd84500400f80ce 0x54502404580f6 0x207440c88210026))) (q (q (w 0x5616985908027 0x1460bd85cf1819 0xb2029c9fd199d 0xe841b440578b9e) (w 0xf6a003c007026a 0x10b407982b1010e 0x29ec2558cf880bf 0x90c06180b501b6)) (q (w 0xd1c07d406186ea 0x30402f89f080cb 0x1004383886b05a6 0x226c00981af00ca) (w 0x178c30a895f1132 0x135c33d866f0ce6 0x1f82009c01b15e2 0x313200ac6f9002a))))) (q (q (q (q (w 0x98c016405f8376 0x1d64e6802c80cb 0xb203fca190059 0x27ec01640879562) (w 0x2ae61c802c813b 0xb2057cc950059 0x142401640b19922 0x2d64c9802c8167)) (q (w 0xb205dcd650059 0x2fb401640bd855a 0x306133802c817f 0xb2061c23f0059) (w 0xd4401640c598ca 0x3260e1802c818f 0xb2065c2970059 0x53401640cf82ea))) (q (q (w 0x346068802c81ab 0xb2036c06d0059 0xc7c01640438086 0x37e0eb802c81bb) (w 0xb2071c1410059 0x84c01640e99646 0x3c66de802c81d7 0xb204dc09b0059)) (q (w 0x70401640f3823a 0x3e60e6802c81ef 0xb202ec05d0059 0x144016403b8076) (w 0xb60e5802c80a3 0x147207dc0470035 0x5dc25180b70956 0xdf2080c3130262)))) (q (q (q (w 0x129c00a8477156a 0x112083c7e10df2 0x17a4020840514fe 0x1af449d802b09da) (w 0x1d1c1e7801b1976 0x23bc3a6851b0e7a 0x143aa87510a96 0x3ec014808a8083)) (q (w 0x257c49d8df509a2 0x164435a86bd1342 0x130c38840298a36 0x1d0c035843d0612) (w 0xa4234847101f6 0x1d044ee88ef0b3a 0x14ac3a8854b0082 0x1d1c3a487330e76))) (q (q (w 0x9cc39e874d0eaa 0x232020c2ab000a 0xdfc1cd85390b4e 0x48420f408b809a) (w 0x20469b8d310352 0x134010860305f6 0x1f643ee87cd0a36 0x165c66882d10fa6)) (q (w 0x22e6a8808b0082 0x3e1e7800f0035 0x2fe467d80ad0029 0x563e980a50232) (w 0x25340d381fd00f9 0x285412b8bf907be 0x18ac49d832909a6 0x1f3c65d86bf0d7a)))))) (q (q (q (q (q (w 0x1b6400780150036 0x1f243e9808b0102 0x1f8428d82ab051e 0x3e0208dc90fb2) (w 0x3c00ac17f00a1 0x3e3ee80410556 0x14602083811605 0xfc076821b1b9d)) (q (w 0xfe29583cf16ba 0x19bc0ca83410a4d 0xe6c015807b1402 0x2c7c158402b88e2) (w 0x1afc3918615034e 0x32ec18482e71a7a 0xb4428d86a50102 0x23cc41f84710b3a))) (q (q (w 0x167401f801b0056 0x15c028800f0116 0x28740208dc90556 0x5602082ab002a) (w 0x1674475803f0089 0x22c1558dc900ae 0x3e00a800f0082 0x2c0c01988fb0ec9)) (q (w 0x1fd43f282fb0df6 0x271200ac7f10fd6 0x1b64037895b01a6 0x146c15b80810df2) (w 0x2712015c7d90022 0x18540c3403f9476 0x1afc17380458c56 0x6c2388cbb0d4a)))) (q (q (q (w 0x15fa028c2d1007e 0x174403dc1310626 0x13c037800d00ba 0xb4428d808100a2) (w 0x19ec2e48728801b 0xfc009843b034a 0x10415580570116 0x3c40c83e90b3a)) (q (w 0x13c03d866c80a3 0x3440c83e900a2 0x22c00a82d10056 0x10400782ab00ae) (w 0x2eb44ad8d3c801b 0x1e6428d8cf10102 0x16740068d1711e6 0x15c00a82d10056))) (q (q (w 0x104045800f0556 0x17442b886e4801b 0x2bc44f28476802b 0x2872015c8250e0a) (w 0x27c33e400d801a 0x1041558057001a 0x2abc0808180801b 0xde42388b030066)) (q (w 0x11c0bf87eb02b2 0x18c4e2405181f6 0x2f0c4ad85fe80bb 0x6840c1805d01a6) (w 0x256c2df405d82fe 0xac3bb80d302ee 0x213440988ad068e 0x144168805d1092))))) (q (q (q (q (w 0x340bf804701f6 0xaac02b800f0116 0xfc009400d8082 0xc4c2bf804f11f6) (w 0x20841f4899f0d02 0x1674475887510a2 0x104045800f00ae 0x3e00687e10556)) (q (w 0x23aa009c04f0afd 0x6840378183034a 0x214400784f309d2 0x36020800d0ff2) (w 0x3ca007c639032d 0x180c0d186d91286 0xcea01fc7d30f92 0x1cec6e4804d0242))) (q (q (w 0x10600685970032 0x128c05b84ab01ad 0x145c5788d370036 0x48403480e1172e) (w 0x34c403780bb138a 0x4194825704c2 0x13401085950e32 0xa3c3ee87cd0e76)) (q (w 0x1f543e987e10f92 0x17a010c0190a56 0x82023c0e101ee 0xaac00680410b2e) (w 0x3400c854a8043 0x11e023804c8083 0x840208597007d 0xacc52285568043)))) (q (q (q (w 0x95c2a08519116a 0x305c1e3890903b2 0x8ac22f80750166 0x2dc06d808500be) (w 0x9f415580950142 0x3400c8021042a 0x2d40d48b9e8083 0x7244fe805304d2)) (q (w 0x7ac23780a30372 0x2fc06f81850666 0x104475405184fa 0x6410a805101d6) (w 0x3601082ab001a 0x329a00cc03f01e9 0x3c0884021801a 0x3e037817f00c6))) (q (q (w 0x32ec03780450d7d 0xdd4040801b0db2 0x8468384e50a36 0x12c56887dd0f92) (w 0x34001826b0fb6 0x1439d82ab051e 0x41c52e8382807f 0x226c49d801b186e)) (q (w 0x18a404a894b12be 0xc9405b86210c4a 0x2b443e987c9006e 0x1cec155828f001a) (w 0x19cc0304041800a 0x2dc584824100ce 0xc01082ab012a 0x373a022c00d15a2)))))))) (q (q (q (q (q (q (q (w 0x1cec0338b090242 0x96c3004051800a 0x18540048329055e 0x236c33d82990c56) (w 0x1443e680111bea 0x13f40208045186e 0x14147873b007e 0xc568804b04d6)) (q (w 0x1f543af82ab0fa6 0x1f743e4800d0fb6 0x3ca004c0190042 0x1a9418480930246) (w 0xdd4040819d0dce 0x338416881f9004e 0x355c682859b135e 0xaac27281c515a2))) (q (q (w 0x140108009001a 0xa1c0e885fc8033 0x2e6420280f30416 0xa2201fc4c30246) (w 0x24ec05b8d3b14ba 0xc243148037151a 0x341401f872b0d92 0xc13580090b36)) (q (w 0xb444d780450036 0xaac010800d038a 0xb440138045033a 0x355c2cd89af19c2) (w 0x1400c81c515a2 0x152a004c009001a 0x554012400d800a 0x240aa87388033)))) (q (q (q (w 0x660048019000a 0x9da010c0090049 0x16a012c1bb0372 0x1439c8747042a) (w 0x3382006c00d0012 0xec2002c00d000a 0x11c02c400d8012 0x14dc009402780b6)) (q (w 0xf4532812103e6 0x4400380770fb2 0x1342b58da101ba 0x6c00c8d510b2e) (w 0x1e002800d004e 0x6414d80cb00b5 0x440038d4c8023 0x1e002800d004e))) (q (q (w 0x256a006c0210009 0x1c280401181b2 0x14441ab81ba800f 0x373404d80af03e6) (w 0x1c00680e500b6 0xd5c4c64013800a 0x16c006402183e6 0x26bc580801a804f)) (q (w 0x3a405b80d90e6e 0x6ec1ab81f30076 0x3734009801b074a 0x3410680050136) (w 0x2874006c007004e 0x3940538d568027 0x6404d8dcd0042 0x2400687b9000a))))) (q (q (q (q (w 0x1dca003c013000e 0x3602d841f0b6e 0x5fc088800f0b81 0x3400480070be6) (w 0x1400485f302fe 0x3f40c9400d800e 0x3c008841f1b96 0x17cc002800d02fe)) (q (w 0x82008c009000e 0x65c0888c3f01b2 0x2400385f302fe 0x16008800d000a) (w 0x8c117400785ca 0x1aa41bc82190b9a 0x2af45728a5f08fa 0x1f943f6876313ae))) (q (q (w 0x1ebc6c7871b19fe 0x1fd439e87f90fd6 0x150444883850736 0x371c1bf836b0a7e) (w 0xcc0784009800a 0x1faa004c009000a 0x942004c00900b6 0x114c2aa857d0af6)) (q (w 0x189c44d89d118e6 0x204c6f2851b0c4a 0x20744108769102a 0xdfc1b58541198a) (w 0x8c5dd400d800a 0x1a7c1a389a10036 0x4628d8abd15ca 0x6c12b80231175)))) (q (q (q (w 0x16140ad81050162 0x1f0c03c8751054e 0x92a009c0051b8e 0x8bc1e68c730af6) (w 0x8c45189a11136 0x379400d86210c4a 0x1dd4392897102b6 0x443dc8747108a)) (q (w 0x20ca008c0051b1e 0x156401186a90252 0x127c1f48257022e 0x3443aa88510162) (w 0x4c00680110f8e 0x150429f83850736 0xdfc4488d8f06d6 0x3600280091b8e))) (q (q (w 0xb44000c0011bc9 0x206442480118e52 0x343df886b10a6 0x22441cd8d8f0026) (w 0x14ac245837f0a7e 0x3600280091b8e 0xe6c1a681bb033d 0x3c2009c0050912)) (q (w 0x1884451822f009e 0x1d043b4871f1bca 0x140098ddf0f66 0x11a41f6801a8027) (w 0x17c44eb8341068e 0x56c41740198a36 0x1f0c0188751054e 0x40474021800a)))))) (q (q (q (q (q (w 0x14ac24580e705a2 0xd1c5594001800a 0xe14000801b08e2 0xfa42a084f1078a) (w 0x49a000c0050032 0x76400d8347031e 0x10c082810300e2 0x43e380d10eaa)) (q (w 0x140108dc71122 0x21ac42980108003 0x8450e80010f7e 0x363c31884df0026) (w 0x122c44885fb0b3e 0x340048dc70a56 0x602a8007000a 0x130c46385351709))) (q (q (w 0x4b418c854f0106 0x9140024009800a 0x466e38004801b 0x12009c28d0009) (w 0x4e400240198276 0x9e09680048047 0x12018c1370009 0xbdc00240338266)) (q (w 0xee1798004806f 0x1201ec12f0009 0xbf4002403f85f2 0x10e18c80048083) (w 0x12022c3010009 0x1e0400240478502 0x14622e80048097 0x12029c27f0009)))) (q (q (q (w 0xea40024059862e 0x1761e2800480b7 0x2fca030c0910009 0x2740024007800e) (w 0x1be6e9800480d3 0x12038c55f0009 0x2ac00240759122 0x1e60d6800480ef)) (q (w 0x1203dc43f0009 0xaf4002407d8d42 0x2161dd80048103 0x12045c5810009) (w 0x3824002408d821e 0x2460608004811f 0x12049c0c30009 0x314002409586d6))) (q (q (w 0x27e6cd8004813b 0x12050c1e90009 0x3bc00240838106 0x29613880048147) (w 0x12053c5850009 0x168c00240ab86ee 0x1260248004815b 0x12057c4ff0009)) (q (w 0x26400240b18336 0x2ce24480048133 0x1205ac0cf0009 0x35400240bb8286) (w 0x3060688004817f 0x12061c7a30009 0x434002406d80da 0x32e12c8004818b))))) (q (q (q (q (w 0x12067c17d0009 0x2e400240d181c6 0x22604480048173 0x12069cd470009) (w 0x57400240d581e2 0x1607c800481af 0x30c038807f0179 0x1fe000801680e3)) (q (w 0x231c11c83450b65 0x10c04184c3128e 0x2ec0db4027804e 0x2f602880010107) (w 0xa041c0510105 0x19c03f80010026 0x78c2d780ca81b3 0x90c21280130032))) (q (q (w 0x4001807f09ca 0x54c592819881b7 0x25c255886b068e 0x2564327866f03be) (w 0x17bc45182a71bbe 0x33457c89ff0bda 0x146c1a3801c812f 0x1efc3d987c112da)) (q (w 0x7600d87c30f8e 0x277413984710051 0x1ccc3a0874d0eaa 0xde455940298ea2) (w 0xcd41c287e502b2 0x10423883031602 0x25c06681050182 0x9ac245801d0052)))) (q (q (q (w 0x102014c01b0006 0xcd42858303020a 0x21443f58971019a 0x9ac01487b90e8e) (w 0x406d801b0006 0xa606c80bd00fe 0xa46c7802700e9 0x363a013c00100fe)) (q (w 0x2601380290012 0xa400480751b1d 0x5c02380028013 0x60008009004f) (w 0x132004c011002d 0x4404140298002 0x17401a81b8808f 0x1fd203ac0d70b52))) (q (q (w 0x1d40d840218042 0x104000804500c2 0xa022c029008e 0xde0228011006e) (w 0x35203ac013007d 0x4fa03fc16d009e 0x4c01f804307aa 0x13401b852b0166)) (q (w 0xa041c001008a 0x13404180750076 0xdc05980450002 0xee4fe8068806f) (w 0x3fc58b8c1b0fc9 0xe8a021c3030086 0x1742d98039010a 0x95c14e84530a82))))))) (q (q (q (q (q (w 0x19bc021809d007e 0x17bc45189d10c42 0xec008810500fe 0x1e94006803e8073) (w 0x8cc04f802d0146 0x1a2a016c011009e 0xb4486816d091e 0xe42a287b70f66)) (q (w 0x272016c03b020a 0x1ac594830304ae 0x2774139873d0a36 0x1ce43a487410e9a) (w 0xb6010852b005a 0x3341b884ad048d 0xad428184d509ae 0x171c516866f04d6))) (q (q (w 0x228c4a9803f076a 0x76405182570bda 0x27c052807f07d2 0x1fe4410884300de) (w 0x1d54036886b0f8e 0x414010802d10c2 0x401d84d90022 0x6c40148037008a)) (q (w 0x123c03940218002 0x33422b851d0cc2 0x11c41f483470092 0x35fc05488b90bd2) (w 0x17cc07d825d043a 0x287400080370042 0xf24051803a8043 0x28404580b100f6)))) (q (q (q (w 0x8400080110052 0x60108001003e 0x2e005805900f9 0xc404a85a90119) (w 0x134000837f002e 0x8602b8098803f 0x373c01780130479 0xc401084e500ce)) (q (w 0x12014c001003e 0xde4543402d88e2 0xc0c13d85d101fe 0x1403b80b70126) (w 0x740098081173e 0xb400180290916 0x7c01880210176 0x1600080cf0036))) (q (q (w 0x22b400a80930055 0x25c44098347109a 0x1ee442488510fd6 0x33c00d8029000a) (w 0x18a002c0010916 0x5fc1048179141e 0x40188021000a 0x372406a4005803e)) (q (w 0x6ec01d40158002 0x15c010803d002a 0x56002801f0002 0x4c181831d0101) (w 0x2aa00dc26b0196 0x3394168801b0066 0x7c0018aed0d86 0x160008015000a))))) (q (q (q (q (w 0x3c0bc80c5000d 0x154000800502fe 0x23c1ab80d28003 0x23c001400581ae) (w 0x8a403280788007 0x1440048012800f 0xc8c11340098006 0x400580870452)) (q (w 0x2405380c301ae 0x102005c0170006 0x6c2007c00900b2 0xa74012803518c6) (w 0x324044807100c2 0xc006800f02c6 0xe00480010016 0x64011805f0001))) (q (q (w 0x2e02680030013 0x22400180090361 0x172001c0010016 0x7d458480350b52) (w 0x15a4020823b18da 0x4405f8dc5000e 0x37341d2829b00de 0x31c63580010006)) (q (w 0x371405f800700a6 0x373414d801100de 0x1e0008003074a 0xe94003827d004d) (w 0x2e2001c0010006 0x402380cf015a 0x24402f40078006 0x4023800700c2)))) (q (q (w 0x22405740078006 0x400381d101a2 0xcc0e340078006 0x17a004c003007a) (w 0x40038033007a 0xa6c17040078006 0x246e580051b92 0xc06780b90096)) (q (w 0x1600080071b9a 0x16c1e480b50449 0x373400280a10136 0x400180cf000e) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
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
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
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
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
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
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1856 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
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
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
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
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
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
  intro h23 h59 h61 h67 h95 h97 h126 h128
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u125 := (R u61 Z3124 61)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u55 := (R u63 (R u61 Z3238 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u124 := (R u128 (R u127 (R u126 Z3291 126) 127) 128)
  have u120 := (R u128 (R u127 (R u126 Z3292 126) 127) 128)
  have u112 := (R u128 (R u127 (R u126 Z3293 126) 127) 128)
  have u96 := (R u128 (R u127 (R u126 Z3294 126) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2457769 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4085 u112 112),(R u1 Z8 1),(R u1 Z8 1)⟩,(R u82 Z1007 82),Z2065,Z3498⟩,⟨Z406,Z1274,Z2242,Z3771⟩,⟨Z616,(R (R Z1499 u95 95) u125 125),(R (R Z2615 u55 55) u59 59),Z3929⟩,⟨Z778,(R u98 Z1841 98),(R Z2990 u62 62),Z4008⟩⟩,⟨⟨⟨Z186,(R Z4112 u124 124),Z186,Z186⟩,Z1072,(R Z2112 u97 97),Z3614⟩,⟨(R u65 Z450 65),(R u82 Z1323 82),(R (R Z2323 u111 111) u125 125),Z3828⟩,⟨Z647,Z1617,Z2665,Z3950⟩,⟨Z796,Z1898,(R u128 (R u126 Z3214 126) 128),(R Z4027 u23 23)⟩⟩,⟨⟨⟨Z255,Z4130,Z255,Z255⟩,(R u82 Z1121 82),(R u98 Z2152 98),Z3651⟩,⟨Z522,(R (R Z1389 u95 95) u123 123),Z2364,Z3866⟩,⟨Z671,Z1746,Z2753,Z3969⟩,⟨(R u18 Z894 18),(R u98 Z1942 98),Z3326,Z4045⟩⟩,⟨⟨⟨Z336,(R Z4149 u124 124),Z336,Z336⟩,Z1202,(R (R Z2217 u111 111) u123 123),Z3721⟩,⟨Z551,(R (R Z1442 u96 96) u124 124),Z2513,Z3907⟩,⟨Z721,(R (R Z1796 u67 67) u97 97),(R u61 Z2918 61),Z3986⟩,⟨Z950,Z2013,Z3437,(R Z4063 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4095 u120 120),(R u65 Z29 65),(R u65 Z29 65)⟩,Z1023,Z2089,Z3553⟩,⟨(R u1 Z420 1),Z1285,(R (R Z2275 u112 112) u124 124),Z3787⟩,⟨Z620,Z1503,Z2623,Z3935⟩,⟨Z783,Z1856,Z3091,Z4012⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4117,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u18 Z1087 18),(R u34 Z2119 34),Z3618⟩,⟨(R Z484 u2 2),(R u82 Z1334 82),(R (R Z2328 u111 111) u125 125),Z3832⟩,⟨Z652,(R (R Z1631 u31 31) u64 64),(R (R Z2699 u120 120) u124 124),Z3955⟩,⟨Z808,Z1905,(R u128 (R u126 Z3218 126) 128),(R Z4031 u23 23)⟩⟩,⟨⟨⟨Z288,(R Z4135 u112 112),Z288,Z288⟩,Z1167,Z2166,Z3672⟩,⟨Z529,Z1394,(R Z2377 u112 112),Z3875⟩,⟨Z681,Z1764,(R u126 Z2787 126),Z3973⟩,⟨(R u82 Z903 82),Z1958,Z3335,(R Z4050 u96 96)⟩⟩,⟨⟨⟨Z346,Z4155,Z346,Z346⟩,(R (R Z1234 u96 96) u120 120),Z2223,Z3741⟩,⟨(R Z560 u67 67),(R u61 Z1456 61),(R Z2539 u97 97),(R Z3914 u120 120)⟩,⟨Z735,(R u34 Z1802 34),Z2946,Z3993⟩,⟨(R Z966 u67 67),Z2019,Z3460,(R Z4069 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4104,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1057,Z2096,Z3575⟩,⟨(R u1 Z426 1),(R u18 Z1297 18),Z2285,Z3794⟩,⟨Z630,Z1532,(R (R Z2642 u119 119) u123 123),Z3940⟩,⟨Z787,Z1881,(R (R Z3096 u59 59) u64 64),(R Z4018 u23 23)⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4121,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u18 Z1095 18),(R u34 Z2131 34),Z3633⟩,⟨Z498,(R (R Z1364 u31 31) u59 59),Z2333,Z3849⟩,⟨Z657,(R u34 (R u1 Z1669 1) 34),(R u61 Z2717 61),(R Z3959 u124 124)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1917 34),(R u126 Z3223 126),Z4036⟩⟩,⟨⟨⟨Z309,(R (R Z4139 u112 112) u124 124),Z309,Z309⟩,(R (R Z1179 u95 95) u119 119),(R (R Z2191 u47 47) u59 59),Z3686⟩,⟨Z533,Z1401,(R (R Z2456 u47 47) u64 64),Z3897⟩,⟨Z695,Z1769,Z2872,(R Z3977 u120 120)⟩,⟨(R u82 Z910 82),(R (R Z1984 u47 47) u55 55),Z3395,Z4055⟩⟩,⟨⟨⟨(R Z352 u67 67),(R Z4160 u124 124),(R Z352 u67 67),(R Z352 u67 67)⟩,Z1251,Z2229,Z3759⟩,⟨Z571,Z1478,(R u34 (R u18 Z2560 18) 34),Z3919⟩,⟨(R (R Z750 u31 31) u47 47),(R u34 Z1813 34),(R (R Z2959 u123 123) u125 125),Z3997⟩,⟨(R u18 Z971 18),Z2028,Z3465,(R Z4073 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4108,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1064,Z2103,Z3593⟩,⟨(R u65 Z443 65),(R u18 Z1306 18),Z2307,Z3816⟩,⟨Z634,(R u126 Z1536 126),Z2647,Z3945⟩,⟨Z792,Z1888,(R u63 (R u61 Z3138 61) 63),(R Z4023 u23 23)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4126,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z1109 82),(R u34 Z2137 34),Z3642⟩,⟨Z513,Z1370,(R Z2354 u62 62),Z3861⟩,⟨Z663,(R u98 Z1736 98),(R (R Z2747 u119 119) u125 125),Z3964⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1932 98),Z3319,(R Z4041 u112 112)⟩⟩,⟨⟨⟨Z329,Z4144,Z329,Z329⟩,Z1196,(R (R Z2196 u47 47) u59 59),Z3704⟩,⟨Z544,Z1412,Z2488,Z3902⟩,⟨Z715,Z1780,(R (R Z2883 u55 55) u64 64),(R Z3982 u23 23)⟩,⟨Z917,(R (R Z2008 u111 111) u119 119),Z3420,Z4059⟩⟩,⟨⟨Z401,Z1267,Z2235,Z3763⟩,⟨Z612,(R (R Z1495 u95 95) u125 125),(R u98 (R u82 Z2586 82) 98),Z3924⟩,⟨(R (R Z774 u95 95) u111 111),(R u98 Z1829 98),Z2965,Z4002⟩,⟨(R u82 Z997 82),Z2041,Z3491,(R (R Z4077 u96 96) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4088,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u82 Z1009 82),Z2068,Z3500⟩,⟨(R u1 Z411 1),Z1277,Z2247,Z3773⟩,⟨Z617,Z1500,(R (R Z2616 u55 55) u59 59),Z3930⟩,⟨Z779,Z1850,(R u126 Z2997 126),(R Z4009 u120 120)⟩⟩,⟨⟨⟨Z194,Z4114,Z194,Z194⟩,Z1074,(R Z2114 u97 97),Z3615⟩,⟨(R u65 Z452 65),(R u82 Z1325 82),(R (R Z2325 u111 111) u125 125),Z3829⟩,⟨Z648,(R (R Z1628 u31 31) u64 64),Z2670,Z3951⟩,⟨Z797,(R Z1900 u97 97),(R u128 (R u126 Z3215 126) 128),(R Z4028 u23 23)⟩⟩,⟨⟨⟨Z256,(R Z4131 u124 124),Z256,Z256⟩,Z1126,(R u98 Z2154 98),Z3661⟩,⟨Z524,(R (R Z1390 u95 95) u123 123),(R u126 Z2365 126),Z3868⟩,⟨Z677,Z1751,Z2756,Z3970⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1943 98),Z3327,(R Z4046 u120 120)⟩⟩,⟨⟨⟨Z340,(R Z4150 u124 124),Z340,Z340⟩,Z1211,(R (R Z2219 u111 111) u123 123),Z3722⟩,⟨Z554,(R (R Z1446 u96 96) u124 124),Z2525,Z3908⟩,⟨Z722,Z1799,(R u61 Z2919 61),(R Z3987 u96 96)⟩,⟨Z952,Z2014,Z3439,(R Z4065 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4097,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1051,Z2091,Z3559⟩,⟨(R u1 Z421 1),Z1286,Z2276,Z3789⟩,⟨Z621,Z1512,Z2624,(R Z3936 u120 120)⟩,⟨Z784,Z1867,(R (R Z3092 u59 59) u64 64),(R Z4013 u124 124)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4118,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u18 Z1088 18),(R u34 Z2122 34),Z3619⟩,⟨Z486,Z1341,Z2329,Z3842⟩,⟨Z653,(R u34 (R u1 Z1663 1) 34),Z2700,Z3956⟩,⟨Z814,(R u34 Z1906 34),(R u128 (R u126 Z3219 126) 128),(R (R Z4032 u23 23) u124 124)⟩⟩,⟨⟨⟨Z289,(R Z4136 u112 112),Z289,Z289⟩,(R Z1176 u95 95),Z2170,Z3680⟩,⟨Z530,Z1395,Z2446,Z3881⟩,⟨Z690,Z1765,(R u126 Z2788 126),Z3974⟩,⟨(R u82 Z906 82),(R (R Z1979 u47 47) u55 55),Z3337,Z4051⟩⟩,⟨⟨⟨(R Z347 u67 67),(R Z4156 u124 124),(R Z347 u67 67),(R Z347 u67 67)⟩,Z1235,Z2224,Z3745⟩,⟨(R Z562 u67 67),(R u61 Z1457 61),Z2541,Z3915⟩,⟨(R (R Z747 u31 31) u47 47),(R u34 Z1810 34),Z2947,Z3994⟩,⟨(R Z967 u67 67),Z2020,Z3462,(R (R Z4070 u96 96) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R Z4105 u112 112),(R u1 Z100 1),(R u1 Z100 1)⟩,Z1058,Z2097,Z3578⟩,⟨(R u65 Z434 65),(R u18 Z1299 18),(R u61 Z2286 61),Z3800⟩,⟨Z631,(R u126 Z1533 126),(R Z2644 u123 123),Z3942⟩,⟨Z789,Z1882,(R u63 (R u61 Z3135 61) 63),(R (R Z4019 u23 23) u96 96)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4122 u124 124),(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z1103 82),(R u34 Z2132 34),Z3635⟩,⟨(R Z509 u66 66),(R (R Z1366 u31 31) u59 59),Z2338,Z3854⟩,⟨Z658,(R u34 Z1723 34),Z2732,Z3961⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1918 34),(R u126 (R Z3228 u125 125) 126),Z4038⟩⟩,⟨⟨⟨Z315,Z4141,Z315,Z315⟩,(R (R Z1180 u95 95) u119 119),(R Z2192 u47 47),Z3688⟩,⟨Z539,Z1404,(R (R Z2458 u47 47) u64 64),Z3899⟩,⟨Z703,Z1770,Z2878,Z3978⟩,⟨(R u82 Z912 82),Z1985,Z3397,(R Z4056 u112 112)⟩⟩,⟨⟨⟨Z377,(R Z4162 u120 120),Z377,Z377⟩,Z1260,Z2230,Z3760⟩,⟨Z588,Z1479,(R u34 (R u18 Z2561 18) 34),Z3921⟩,⟨(R Z771 u95 95),(R u98 Z1826 98),(R (R Z2960 u123 123) u125 125),Z3998⟩,⟨(R u18 Z981 18),Z2029,Z3467,(R Z4074 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4109,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1065,Z2106,Z3594⟩,⟨(R u65 Z446 65),(R u82 Z1316 82),Z2309,Z3817⟩,⟨Z643,(R u126 Z1545 126),Z2652,(R Z3946 u96 96)⟩,⟨Z793,Z1892,(R u63 (R u61 Z3139 61) 63),(R Z4024 u23 23)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4127,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z1113 82),(R u98 Z2145 98),Z3644⟩,⟨Z516,Z1375,(R u126 Z2361 126),Z3862⟩,⟨Z664,(R u98 Z1737 98),(R (R Z2748 u119 119) u125 125),Z3965⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1936 98),Z3321,Z4042⟩⟩,⟨⟨⟨Z330,(R Z4146 u120 120),Z330,Z330⟩,Z1197,Z2200,Z3706⟩,⟨Z545,Z1413,Z2499,(R Z3903 u96 96)⟩,⟨Z718,Z1789,(R (R Z2884 u55 55) u64 64),Z3983⟩,⟨(R Z938 u23 23),(R (R Z2009 u111 111) u119 119),Z3427,Z4060⟩⟩,⟨⟨Z402,Z1268,Z2236,Z3764⟩,⟨Z613,(R (R Z1496 u95 95) u125 125),(R u98 (R u82 Z2587 82) 98),(R Z3925 u96 96)⟩,⟨(R (R Z775 u95 95) u111 111),(R u98 Z1836 98),Z2968,Z4005⟩,⟨(R u82 Z998 82),Z2044,Z3493,Z4079⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4091,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z1011 82),Z2076,Z3505⟩,⟨(R u1 Z414 1),Z1280,Z2253,Z3774⟩,⟨Z618,Z1501,(R (R Z2619 u55 55) u59 59),(R Z3931 u112 112)⟩,⟨Z780,Z1852,(R u126 Z2998 126),(R Z4010 u120 120)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4115 u112 112),(R u1 Z201 1),(R u1 Z201 1)⟩,Z1075,(R Z2116 u97 97),Z3616⟩,⟨Z455,(R u82 Z1329 82),(R (R Z2326 u111 111) u125 125),Z3830⟩,⟨Z650,(R (R Z1629 u31 31) u64 64),Z2671,(R Z3952 u112 112)⟩,⟨Z804,(R Z1901 u97 97),(R u128 (R u126 Z3216 126) 128),(R Z4029 u23 23)⟩⟩,⟨⟨⟨Z275,(R Z4133 u112 112),Z275,Z275⟩,Z1158,(R u98 Z2157 98),Z3668⟩,⟨Z525,(R (R Z1392 u95 95) u123 123),(R u126 Z2374 126),Z3869⟩,⟨Z679,Z1752,Z2757,Z3971⟩,⟨(R u82 Z901 82),(R u98 Z1948 98),Z3328,Z4047⟩⟩,⟨⟨⟨Z341,Z4153,Z341,Z341⟩,Z1214,(R (R Z2221 u111 111) u123 123),Z3724⟩,⟨Z557,Z1447,(R Z2537 u97 97),(R Z3909 u112 112)⟩,⟨Z723,(R u34 Z1800 34),Z2922,(R Z3988 u96 96)⟩,⟨Z961,Z2016,Z3445,(R Z4067 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u97 97),(R Z4099 u124 124),(R (R (R (R u65 Z34 65) u66 66) u67 67) u97 97),(R (R (R (R u65 Z34 65) u66 66) u67 67) u97 97)⟩,Z1052,Z2093,Z3560⟩,⟨(R u1 Z423 1),Z1288,(R u61 Z2282 61),Z3791⟩,⟨Z622,Z1514,Z2636,Z3937⟩,⟨Z785,Z1877,(R (R Z3093 u59 59) u64 64),(R Z4014 u124 124)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4119,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u18 Z1089 18),(R u34 Z2125 34),Z3620⟩,⟨Z489,Z1349,Z2330,Z3847⟩,⟨Z654,(R u34 (R u1 Z1666 1) 34),(R u61 Z2705 61),(R Z3957 u120 120)⟩,⟨(R (R Z829 u96 96) u112 112),(R u34 Z1910 34),(R u126 Z3220 126),Z4034⟩⟩,⟨⟨⟨(R Z296 u66 66),(R (R Z4137 u112 112) u120 120),(R Z296 u66 66),(R Z296 u66 66)⟩,(R (R Z1177 u95 95) u119 119),Z2172,Z3683⟩,⟨Z531,Z1399,Z2448,Z3895⟩,⟨Z692,Z1766,(R u126 Z2799 126),Z3975⟩,⟨(R u82 Z907 82),(R (R Z1982 u47 47) u55 55),Z3339,Z4053⟩⟩,⟨⟨⟨(R Z348 u67 67),(R Z4158 u120 120),(R Z348 u67 67),(R Z348 u67 67)⟩,Z1236,Z2226,Z3756⟩,⟨(R Z564 u67 67),(R u61 Z1466 61),(R u34 (R u18 Z2551 18) 34),(R Z3916 u124 124)⟩,⟨(R (R Z748 u31 31) u47 47),(R u34 Z1811 34),Z2948,Z3995⟩,⟨(R Z969 u67 67),Z2021,Z3463,(R Z4071 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4106,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1059,Z2100,Z3579⟩,⟨(R u65 Z440 65),(R u18 Z1302 18),(R u61 Z2295 61),Z3810⟩,⟨Z632,Z1534,(R (R Z2645 u119 119) u123 123),(R Z3943 u23 23)⟩,⟨Z790,Z1886,(R u63 (R u61 Z3136 61) 63),(R Z4020 u23 23)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4124 u112 112),(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z1107 82),(R u34 Z2134 34),Z3639⟩,⟨(R Z510 u66 66),(R (R Z1367 u31 31) u59 59),Z2342,Z3858⟩,⟨Z659,(R u34 (R Z1729 u2 2) 34),Z2736,Z3962⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1922 34),Z3317,Z4039⟩⟩,⟨⟨⟨Z318,Z4142,Z318,Z318⟩,(R (R Z1181 u95 95) u119 119),(R (R Z2193 u47 47) u59 59),Z3690⟩,⟨Z541,Z1406,(R (R Z2459 u47 47) u64 64),(R Z3900 u23 23)⟩,⟨Z711,Z1777,(R (R Z2880 u55 55) u64 64),(R Z3979 u124 124)⟩,⟨(R u82 Z914 82),Z1997,Z3399,Z4057⟩⟩,⟨⟨⟨Z399,(R (R Z4163 u120 120) u124 124),Z399,Z399⟩,Z1262,Z2231,Z3761⟩,⟨Z590,Z1481,(R u98 (R u82 Z2577 82) 98),(R Z3922 u23 23)⟩,⟨(R Z772 u111 111),(R u98 Z1827 98),(R (R Z2961 u123 123) u125 125),(R Z3999 u112 112)⟩,⟨(R u18 Z983 18),Z2031,Z3488,(R (R Z4075 u96 96) u120 120)⟩⟩⟩,⟨⟨⟨⟨Z184,(R Z4110 u120 120),Z184,Z184⟩,Z1069,Z2109,Z3602⟩,⟨(R u65 Z447 65),(R u82 Z1319 82),Z2311,Z3823⟩,⟨Z645,(R u126 Z1546 126),Z2653,Z3947⟩,⟨Z794,Z1893,(R u63 (R u61 Z3140 61) 63),(R (R Z4025 u23 23) u112 112)⟩⟩,⟨⟨⟨Z244,Z4128,Z244,Z244⟩,(R u82 Z1115 82),(R u98 Z2148 98),Z3647⟩,⟨Z518,Z1381,Z2362,Z3863⟩,⟨Z665,(R u98 Z1739 98),(R (R Z2750 u119 119) u125 125),(R Z3966 u96 96)⟩,⟨(R u18 Z887 18),(R u98 Z1937 98),Z3324,Z4043⟩⟩,⟨⟨⟨Z334,Z4147,Z334,Z334⟩,Z1199,Z2205,Z3716⟩,⟨Z548,Z1423,Z2511,Z3904⟩,⟨Z719,(R (R Z1794 u67 67) u97 97),Z2912,Z3984⟩,⟨(R Z940 u23 23),(R (R Z2010 u111 111) u119 119),Z3432,(R Z4061 u120 120)⟩⟩,⟨⟨Z404,Z1271,Z2240,Z3765⟩,⟨Z614,(R (R Z1497 u95 95) u125 125),Z2594,Z3926⟩,⟨(R (R Z776 u95 95) u111 111),(R u98 Z1837 98),Z2969,Z4006⟩,⟨(R u82 Z999 82),(R (R Z2063 u112 112) u120 120),Z3495,Z4081⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z4093,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1012 82),Z2077,Z3506⟩,⟨(R u1 Z415 1),Z1282,Z2258,Z3784⟩,⟨Z619,Z1502,(R (R Z2620 u55 55) u59 59),Z3934⟩,⟨Z781,Z1854,(R Z3015 u124 124),Z4011⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4116,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1076,Z2117,Z3617⟩,⟨(R Z483 u2 2),(R u82 Z1332 82),(R Z2327 u125 125),Z3831⟩,⟨Z651,(R (R Z1630 u31 31) u64 64),Z2683,Z3954⟩,⟨Z805,(R Z1903 u97 97),(R u128 (R u126 Z3217 126) 128),(R (R Z4030 u23 23) u120 120)⟩⟩,⟨⟨⟨Z287,(R Z4134 u112 112),Z287,Z287⟩,Z1161,(R u98 Z2160 98),Z3670⟩,⟨Z528,(R (R Z1393 u95 95) u123 123),(R u126 Z2375 126),Z3872⟩,⟨Z680,Z1763,(R Z2778 u62 62),(R Z3972 u112 112)⟩,⟨(R u82 Z902 82),Z1955,Z3333,(R Z4048 u124 124)⟩⟩,⟨⟨⟨Z342,(R Z4154 u120 120),Z342,Z342⟩,(R (R Z1230 u96 96) u120 120),(R (R Z2222 u111 111) u123 123),Z3726⟩,⟨(R Z559 u67 67),(R u61 Z1454 61),(R Z2538 u97 97),Z3913⟩,⟨Z724,(R u34 Z1801 34),(R u61 Z2931 61),Z3991⟩,⟨(R Z964 u67 67),Z2017,Z3452,(R Z4068 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4103,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1053,Z2094,Z3572⟩,⟨(R u1 Z424 1),(R u18 Z1293 18),(R u61 Z2284 61),Z3792⟩,⟨Z628,(R Z1525 u62 62),(R (R Z2641 u119 119) u123 123),(R Z3938 u124 124)⟩,⟨Z786,Z1880,(R (R Z3094 u59 59) u64 64),(R Z4017 u23 23)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4120 u120 120),(R u65 Z227 65),(R u65 Z227 65)⟩,(R u18 Z1094 18),(R u34 Z2128 34),Z3632⟩,⟨Z497,(R (R Z1363 u31 31) u59 59),Z2331,Z3848⟩,⟨Z656,(R u34 (R u1 Z1668 1) 34),(R u61 Z2708 61),Z3958⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1916 34),(R u126 Z3222 126),(R Z4035 u96 96)⟩⟩,⟨⟨⟨Z300,(R Z4138 u112 112),Z300,Z300⟩,(R Z1178 u119 119),Z2179,Z3684⟩,⟨Z532,Z1400,Z2453,Z3896⟩,⟨Z694,Z1768,(R Z2802 u120 120),Z3976⟩,⟨(R u82 Z909 82),(R (R Z1983 u47 47) u55 55),Z3341,Z4054⟩⟩,⟨⟨⟨(R Z349 u67 67),Z4159,(R Z349 u67 67),(R Z349 u67 67)⟩,Z1248,Z2228,Z3758⟩,⟨Z565,(R Z1468 u31 31),(R u34 (R u18 Z2557 18) 34),Z3918⟩,⟨(R (R Z749 u31 31) u47 47),(R u34 Z1812 34),Z2958,Z3996⟩,⟨Z970,Z2025,Z3464,(R Z4072 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4107,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1063,Z2102,Z3589⟩,⟨(R u65 Z441 65),(R u18 Z1303 18),(R Z2298 u47 47),Z3813⟩,⟨Z633,(R u126 Z1535 126),(R (R Z2646 u119 119) u123 123),Z3944⟩,⟨Z791,Z1887,(R u63 (R u61 Z3137 61) 63),(R Z4022 u23 23)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4125,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1108 82),(R u34 Z2135 34),Z3641⟩,⟨Z512,Z1369,Z2344,Z3860⟩,⟨Z660,(R u98 Z1735 98),Z2745,(R Z3963 u23 23)⟩,⟨(R u82 (R u65 Z862 65) 82),Z1929,Z3318,Z4040⟩⟩,⟨⟨⟨Z328,Z4143,Z328,Z328⟩,Z1182,(R (R Z2195 u47 47) u59 59),Z3697⟩,⟨Z542,Z1407,(R (R Z2460 u47 47) u64 64),Z3901⟩,⟨Z714,Z1778,(R (R Z2881 u55 55) u64 64),(R Z3981 u23 23)⟩,⟨(R u82 (R Z916 u66 66) 82),(R (R Z2005 u111 111) u119 119),Z3418,Z4058⟩⟩,⟨⟨⟨Z400,(R Z4165 u124 124),Z400,Z400⟩,Z1265,Z2233,Z3762⟩,⟨Z610,Z1490,(R u98 (R u82 Z2583 82) 98),Z3923⟩,⟨(R (R Z773 u95 95) u111 111),(R u98 Z1828 98),(R (R Z2964 u123 123) u125 125),(R Z4000 u112 112)⟩,⟨(R u18 Z985 18),Z2034,Z3489,(R Z4076 u96 96)⟩⟩⟩,⟨⟨⟨⟨Z185,Z4111,Z185,Z185⟩,Z1070,(R Z2111 u97 97),Z3613⟩,⟨(R u65 Z449 65),(R u82 Z1322 82),Z2320,Z3826⟩,⟨Z646,(R Z1547 u96 96),Z2664,Z3949⟩,⟨Z795,Z1894,(R (R u61 Z3149 61) u62 62),(R Z4026 u23 23)⟩⟩,⟨⟨⟨Z247,(R Z4129 u120 120),Z247,Z247⟩,(R u82 Z1119 82),(R u98 Z2151 98),Z3649⟩,⟨Z519,(R Z1388 u95 95),(R u126 Z2363 126),Z3864⟩,⟨Z666,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2752 u119 119) u125 125),Z3967⟩,⟨(R u18 Z891 18),(R u98 Z1938 98),Z3325,Z4044⟩⟩,⟨⟨⟨Z335,Z4148,Z335,Z335⟩,Z1200,Z2211,Z3719⟩,⟨Z550,Z1428,Z2512,Z3906⟩,⟨Z720,(R (R Z1795 u67 67) u97 97),(R u61 Z2917 61),Z3985⟩,⟨Z948,Z2011,Z3434,Z4062⟩⟩,⟨⟨Z405,Z1273,Z2241,Z3769⟩,⟨Z615,(R Z1498 u125 125),Z2604,Z3928⟩,⟨Z777,(R u98 Z1839 98),Z2981,Z4007⟩,⟨(R u82 Z1000 82),Z2064,Z3496,Z4083⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
