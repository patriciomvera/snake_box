import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2077876 : Store4 := (node (node (node (node (node (lf 90119) (lf 132503030849705) (lf 51133398212635) (lf 3162443)) (node (lf 12013723795) (lf 1414163272302936090) (lf 1859683) (lf 1753174)) (node (lf 85837127663781805736280076) (lf 5436416071) (lf 132506722107568) (lf 123157785346106)) (node (lf 11879653543) (lf 63228026216531) (lf 3293443) (lf 11879653543))) (node (node (lf 13355835527) (lf 133603213598867) (lf 53332555817045) (lf 3375457)) (node (lf 30238650327047) (lf 68723839311917) (lf 16175145161) (lf 123155503644696)) (node (lf 1288047087694561294) (lf 58829979639883) (lf 13724918087124272185396) (lf 123159127523406)) (node (lf 102816082649227) (lf 14832804051) (lf 3522845) (lf 102816082649227))) (node (node (lf 11476770955) (lf 1499191) (lf 139103322218701) (lf 3309933)) (node (lf 10805780631) (lf 139101174472861) (lf 129758144315562) (lf 136349911810076)) (node (lf 53330676293657) (lf 7315628109) (lf 942135) (lf 136354072559706)) (node (lf 12684992683) (lf 14564384979) (lf 3326251) (lf 12684992683))) (node (node (lf 43432789794823) (lf 16711606425) (lf 1761487) (lf 3219847)) (node (lf 85232590957988797898440714) (lf 12953460897) (lf 132507057627309) (lf 136351119769646)) (node (lf 1368103) (lf 1504245711217672206) (lf 1711436585663037532) (lf 1368103)) (node (lf 97318524510375) (lf 53332287234073) (lf 3375425) (lf 97318524510375)))) (node (node (node (lf 1204359) (lf 1080961229026328744) (lf 1558296054712582170) (lf 3490127)) (node (lf 14161436819) (lf 103366643826858) (lf 15638225095) (lf 1966192)) (node (lf 121508719763613) (lf 5436416009) (lf 7718199347) (lf 138550948364346)) (node (lf 15637815465) (lf 133605361361107) (lf 3482023) (lf 15637815465))) (node (node (lf 7305658333200028598407) (lf 4094074931) (lf 68725718605853) (lf 3490145)) (node (lf 118207768879239) (lf 106115557187757) (lf 136905372803273) (lf 138548666662936)) (node (lf 10805829775) (lf 129206509478091) (lf 139104664576213) (lf 136353267253326)) (node (lf 837765199746654346) (lf 16443449557) (lf 3473695) (lf 837765199746654346))) (node (node (lf 13624270987) (lf 12282388647) (lf 139103053652125) (lf 3457393)) (node (lf 14563942553) (lf 9298023808194401697964) (lf 68727060930667) (lf 102265185058846)) (node (lf 123708011454621) (lf 15906480331) (lf 8121131113) (lf 133055940280416)) (node (lf 11879686285) (lf 14430134423) (lf 3506479) (lf 11879686285))) (node (node (lf 927837191354310794) (lf 12953395353) (lf 1843297) (lf 3473789)) (node (lf 120409073885339) (lf 1679561) (lf 1135037413930401964) (lf 117659958689846)) (node (lf 100616656707719) (lf 53331750412361) (lf 139104664527069) (lf 100616656707719)) (node (lf 96768768655502) (lf 123709622509769) (lf 3506497) (lf 96768768655502)))) (node (node (node (lf 2617319431) (lf 11289920813158069854226) (lf 14832853147) (lf 3342675)) (node (lf 954862087250813074) (lf 1548349) (lf 15571108038) (lf 85772107743256)) (node (lf 8117414157133615939732) (lf 15638012103) (lf 133605898215603) (lf 123158187999296)) (node (lf 10994520702001000833034) (lf 981902380739747986) (lf 3244301) (lf 10994520702001000833034))) (node (node (lf 109962438189190) (lf 1482931) (lf 105181121531399715324264476) (lf 3211625)) (node (lf 6715326495144419672198) (lf 139100906021045) (lf 1630362445917470794) (lf 105563585773596)) (node (lf 35736342749213) (lf 981897982156300426) (lf 139104933028021) (lf 128657222615126)) (node (lf 1417261) (lf 16443416725) (lf 3195173) (lf 1417261))) (node (node (lf 7453250302387237781643) (lf 12953510069) (lf 9298167940976811278492) (lf 3277173)) (node (lf 50029859676187) (lf 9298023808193998979228) (lf 139104396091627) (lf 119857371365406)) (node (lf 368681) (lf 14027432077) (lf 1693419988130267224) (lf 136355146301546)) (node (lf 15906218125) (lf 48934106603545) (lf 3424567) (lf 15906218125))) (node (node (lf 1812127763) (lf 864791196094234776) (lf 1585320401323032608) (lf 1245208)) (node (lf 120409073868939) (lf 1630279) (lf 1657386792527921200) (lf 131953610063926)) (node (lf 12282355879) (lf 132506252353741) (lf 139104597409980) (lf 12282355879)) (node (lf 35737416622121) (lf 136903762043033) (lf 3195205) (lf 35737416622121)))) (node (node (node (lf 2617434119) (lf 133602810945683) (lf 14698569883) (lf 3490139)) (node (lf 17044108140551) (lf 68723570860085) (lf 1908841) (lf 105563317338136)) (node (lf 1302559) (lf 15638012041) (lf 133605831098546) (lf 136352327729216)) (node (lf 129204361732267) (lf 7852466261) (lf 3522841) (lf 129204361732267))) (node (node (lf 1812062219) (lf 1548469) (lf 121510733389981) (lf 3457387)) (node (lf 10330573015638421454868) (lf 106115557138589) (lf 130307900334251) (lf 123155772080156)) (node (lf 53330676293663) (lf 6241755211) (lf 991347) (lf 138552827412566)) (node (lf 7315267629) (lf 5973401671) (lf 3326245) (lf 7315267629))) (node (node (lf 112161730035853) (lf 12953510041) (lf 1843359) (lf 3309943)) (node (lf 50029859659787) (lf 175926223011872) (lf 139104127639725) (lf 133051511095326)) (node (lf 1417385) (lf 1695823) (lf 16712016089) (lf 138554572243056)) (node (lf 1360113478899417126) (lf 66526426882073) (lf 3506491) (lf 1360113478899417126))) (node (node (lf 10403094675) (lf 1531963) (lf 15101304993) (lf 1490998)) (node (lf 8043618172539877081226) (lf 13893165191) (lf 132506789224625) (lf 105565599039546)) (node (lf 1384489) (lf 1080987069898670284) (lf 3187075) (lf 1384489)) (node (lf 11216124826914795126824) (lf 136904298930329) (lf 3342661) (lf 11216124826914795126824))))) (node (node (node (node (lf 155655) (lf 132504104607919) (lf 1558296054712647754) (lf 3359055)) (node (lf 14161207443) (lf 1414162721943142426) (lf 23757471843) (lf 1785946)) (node (lf 121506840682651) (lf 7047028807) (lf 1085497268139327664) (lf 128655343566906)) (node (lf 1384615) (lf 63228026183699) (lf 3326211) (lf 1384615))) (node (node (lf 11208417415) (lf 837769598330101906) (lf 53332555817037) (lf 3408225)) (node (lf 47832447049751) (lf 68723839311901) (lf 16175145129) (lf 128653061865496)) (node (lf 1288046537603203086) (lf 50033081278475) (lf 139104933028083) (lf 128656685744206)) (node (lf 129205167055019) (lf 16443416787) (lf 3359007) (lf 129205167055019))) (node (node (lf 13624254603) (lf 3691405335) (lf 123709890863261) (lf 3285391)) (node (lf 10268893321) (lf 139100905971869) (lf 1062978719843958954) (lf 138548935098396)) (node (lf 106113677910169) (lf 7315496973) (lf 712759) (lf 138553095848026)) (node (lf 11611234445) (lf 119311441748119) (lf 3359023) (lf 11611234445))) (node (node (lf 43433863667727) (lf 12953493657) (lf 1761439) (lf 3375485)) (node (lf 102815008792731) (lf 106115489988768) (lf 139104127393965) (lf 102266795671606)) (node (lf 1324087979945549830) (lf 936862535504150670) (lf 1711436585663037500) (lf 1324087979945549830)) (node (lf 792729753094504590) (lf 66526963769369) (lf 3408193) (lf 792729753094504590)))) (node (node (node (lf 1204363) (lf 1080969475564863656) (lf 1558295504352788506) (lf 3539279)) (node (lf 7748434236364146507923) (lf 103366643826842) (lf 15638225063) (lf 1982578)) (node (lf 121508719730837) (lf 7047159881) (lf 134706483716307) (lf 113262583201856)) (node (lf 1908905) (lf 133604958691475) (lf 3514795) (lf 1908905))) (node (node (lf 1122313) (lf 4094074901) (lf 68725987057749) (lf 3514795)) (node (lf 118209782161559) (lf 106115557187741) (lf 136905372803241) (lf 86871887822876)) (node (lf 10671579287) (lf 129207314784459) (lf 139104664576181) (lf 138552290541646)) (node (lf 1053944579064430763) (lf 14564368533) (lf 3490079) (lf 1053944579064430763))) (node (node (lf 11476885643) (lf 12282388631) (lf 9298167940976811344076) (lf 3482023)) (node (lf 7969714099905612644488) (lf 9298023808194401697948) (lf 68726792478797) (lf 105563719991326)) (node (lf 1008894837821505688) (lf 13758980237) (lf 8121131097) (lf 136354475212896)) (node (lf 15906250925) (lf 14430036119) (lf 3522863) (lf 15906250925))) (node (node (lf 927837191354310790) (lf 16711688361) (lf 53332555800657) (lf 3506557)) (node (lf 102815008776339) (lf 1745097) (lf 1135039063399170220) (lf 119858981978166)) (node (lf 12282306727) (lf 62128917192783) (lf 139104664395965) (lf 12282306727)) (node (lf 96218677297294) (lf 136904298930391) (lf 3522881) (lf 96218677297294)))) (node (node (node (lf 4764803079) (lf 102816619602099) (lf 121510733439179) (lf 3359067)) (node (lf 954862087519248530) (lf 35738222026805) (lf 15571108006) (lf 86871619387416)) (node (lf 8117414157133615939724) (lf 14564335817) (lf 134156727894226) (lf 128655746220096)) (node (lf 10994736881380184383498) (lf 1744981) (lf 3326229) (lf 10994736881380184383498))) (node (node (lf 1138699) (lf 12685058227) (lf 139103053766869) (lf 3342697)) (node (lf 7895918115861830975622) (lf 103916399599773) (lf 1630362445917470762) (lf 113260167282716)) (node (lf 53328528793629) (lf 1053962173263995018) (lf 1135043461982863540) (lf 131955757547606)) (node (lf 4094009387) (lf 9003002018649834406036) (lf 3227941) (lf 4094009387))) (node (node (lf 1207006484530044938) (lf 12282405017) (lf 1843419) (lf 3309941)) (node (lf 50031738724379) (lf 1581121) (lf 132507057873101) (lf 123155906297886)) (node (lf 434217) (lf 15906611405) (lf 136905641238745) (lf 138554169589866)) (node (lf 8707709976289488486540) (lf 66526963769431) (lf 3506487) (lf 8707709976289488486540))) (node (node (lf 3422740499) (lf 1116998272919437480) (lf 1585320401054597152) (lf 1277980)) (node (lf 8043492070650799079562) (lf 1468220762355195910) (lf 1657386792527724592) (lf 133053121708086)) (node (lf 11745419399) (lf 132506252353737) (lf 139104597278908) (lf 11745419399)) (node (lf 62126769446959) (lf 136904298930389) (lf 3227973) (lf 62126769446959)))) (node (node (node (lf 4765048839) (lf 102816619585683) (lf 14698504347) (lf 3539291)) (node (lf 30238650343447) (lf 68723570860077) (lf 66528037642281) (lf 113259898847256)) (node (lf 17044242358287) (lf 8560262142083443769480) (lf 2007157) (lf 138551351017536)) (node (lf 102815948431499) (lf 6241820693) (lf 3244315) (lf 102815948431499))) (node (node (lf 5033287691) (lf 1482901) (lf 139103053766813) (lf 3506539)) (node (lf 10330573015638421454856) (lf 139101174472885) (lf 130307900137643) (lf 128653330300956)) (node (lf 35736342732825) (lf 6241787981) (lf 991319) (lf 123159932829786)) (node (lf 7315365933) (lf 5973401623) (lf 3211559) (lf 7315365933))) (node (node (lf 1171471) (lf 16711688375) (lf 1794263) (lf 3424633)) (node (lf 50031738740763) (lf 1441187618913386528) (lf 130307900154029) (lf 136350046027806)) (node (lf 1482921) (lf 1504246261309063238) (lf 136905574121688) (lf 136355683172466)) (node (lf 1360113478899417102) (lf 66526963769429) (lf 3522875) (lf 1360113478899417102))) (node (node (lf 12013707411) (lf 33539064422427) (lf 15101272273) (lf 1523770)) (node (lf 1286173) (lf 14430036103) (lf 132506990739664) (lf 113262180548666)) (node (lf 3288670247) (lf 1080987069898670280) (lf 3195139) (lf 3288670247)) (node (lf 106114751783085) (lf 136903761928345) (lf 3162439) (lf 106114751783085))))) (node (node (node (node (lf 141838208024582) (lf 132504104607917) (lf 12765561280206010400794) (lf 3408207)) (node (lf 12013756563) (lf 103916399648939) (lf 16309379299) (lf 1835104)) (node (lf 121506572230805) (lf 5973352521) (lf 1990771) (lf 131953878499386)) (node (lf 15637749927) (lf 12470512451469814947858) (lf 3350935) (lf 15637749927))) (node (node (lf 13355901063) (lf 1089971177462849682) (lf 68725987057755) (lf 3440993)) (node (lf 118207768879251) (lf 95509714816837451367415836) (lf 16712016073) (lf 131951596797976)) (node (lf 10805829787) (lf 58829979607051) (lf 136905641320661) (lf 131955220676686)) (node (lf 129204361715851) (lf 14295916693) (lf 3408159) (lf 129204361715851))) (node (node (lf 10403045515) (lf 3691307031) (lf 139103322218653) (lf 3375473)) (node (lf 10805780629) (lf 139100905906333) (lf 129207784521898) (lf 95668115193886)) (node (lf 106113677893785) (lf 14027432139) (lf 1684412238985347126) (lf 128657893703776)) (node (lf 15906218155) (lf 14564384967) (lf 3408175) (lf 15906218155))) (node (node (lf 113811198697607) (lf 16711688373) (lf 1695903) (lf 3391869)) (node (lf 102814874558611) (lf 696397) (lf 1135039063399416012) (lf 105565330604086)) (node (lf 100617059377319) (lf 1712209) (lf 1711436585662906428) (lf 100617059377319)) (node (lf 96768768688294) (lf 136903762043093) (lf 3440961) (lf 96768768688294)))) (node (node (node (lf 9799024774) (lf 1466419) (lf 14832853203) (lf 3162451)) (node (lf 10182981059645553156114) (lf 103366643761306) (lf 15637995687) (lf 2031736)) (node (lf 6936696433977169445004) (lf 14027399367) (lf 134706483716275) (lf 117660629778496)) (node (lf 1400875) (lf 133605361377491) (lf 3547567) (lf 1400875))) (node (node (lf 22541666164743) (lf 7852236853) (lf 68725987057741) (lf 3539297)) (node (lf 118209782145171) (lf 139101174472891) (lf 1117024664621220008) (lf 100066027552796)) (node (lf 1318945) (lf 129206509461643) (lf 134706483601589) (lf 119861129461846)) (node (lf 1053937981860438154) (lf 16443482325) (lf 3522847) (lf 1053937981860438154))) (node (node (lf 13624369291) (lf 100617327796375) (lf 8265136760400524181660) (lf 3506545)) (node (lf 1269787) (lf 9298023808194401632412) (lf 13429734148749316948012) (lf 113260301500446)) (node (lf 1008911880453079196) (lf 14832771277) (lf 8121032793) (lf 138553498501216)) (node (lf 12684992653) (lf 972895731106496662) (lf 3326257) (lf 12684992653))) (node (node (lf 1543675923) (lf 16711688345) (lf 1585320401323098192) (lf 3539325)) (node (lf 102815008776331) (lf 1745101) (lf 62129722695729) (lf 123157516910646)) (node (lf 11342766215) (lf 62128917192781) (lf 139104127525053) (lf 11342766215)) (node (lf 1450033) (lf 136903762043081) (lf 3547567) (lf 1450033)))) (node (node (node (lf 1543626759) (lf 133602945179827) (lf 121510733439131) (lf 3391835)) (node (lf 1237015) (lf 35738222026781) (lf 15570878630) (lf 100065759117336)) (node (lf 8117414155484147122316) (lf 15638077641) (lf 134156727894194) (lf 131954281152576)) (node (lf 102816082665643) (lf 5973385299) (lf 3375385) (lf 102816082665643))) (node (node (lf 1006739467) (lf 12148170901) (lf 121510733455517) (lf 3359083)) (node (lf 1253401) (lf 139100906021037) (lf 1630362445917274154) (lf 117658213859356)) (node (lf 35736342749209) (lf 1053962173398212746) (lf 1117027414004367540) (lf 133055269191766)) (node (lf 7315234859) (lf 1761367) (lf 3260709) (lf 7315234859))) (node (node (lf 112711552966797) (lf 16711606453) (lf 1843415) (lf 3252619)) (node (lf 50029859659795) (lf 35738221944865) (lf 132507057873069) (lf 128653464518686)) (node (lf 434221) (lf 15906480269) (lf 16712114409) (lf 133057014022256)) (node (lf 1433647) (lf 53332287348761) (lf 3359035) (lf 1433647))) (node (node (lf 5570224147) (lf 1116992775226982552) (lf 15101305049) (lf 1294366)) (node (lf 8043618172539944263826) (lf 13893181639) (lf 1657386792259289136) (lf 136351656640566)) (node (lf 12282290311) (lf 1008921229322191048) (lf 139104060407996) (lf 12282290311)) (node (lf 62126769446957) (lf 136903762026649) (lf 3260741) (lf 62126769446957)))) (node (node (node (lf 10134610055) (lf 133603213631667) (lf 990912328639266970) (lf 3244381)) (node (lf 47830836387863) (lf 68723570860061) (lf 1621361843598065704) (lf 117657945423896)) (node (lf 1288047087694594070) (lf 1663051) (lf 68727597867123) (lf 117661569302606)) (node (lf 129205167038635) (lf 7852433429) (lf 3375389) (lf 129205167038635))) (node (node (lf 2885902347) (lf 2007221) (lf 139103322218709) (lf 3539307)) (node (lf 84122774184073) (lf 106115557073053) (lf 129758144512202) (lf 131951865233436)) (node (lf 53328528777241) (lf 7315529805) (lf 991287) (lf 128657491050586)) (node (lf 7315234829) (lf 5839151175) (lf 3162411) (lf 7315234829))) (node (node (lf 25840603750411) (lf 12282306713) (lf 1794255) (lf 3449251)) (node (lf 50031738707987) (lf 175926222913568) (lf 139104396091597) (lf 138549069316126)) (node (lf 1482925) (lf 1504246261309063182) (lf 2072701) (lf 138554706460786)) (node (lf 1360113478899384334) (lf 53332287332377) (lf 3326269) (lf 1360113478899384334))) (node (node (lf 14161191059) (lf 1414163272303001642) (lf 15101206689) (lf 1572928)) (node (lf 85837127537679366701088780) (lf 963883583378350214) (lf 132506990739632) (lf 117660227125306)) (node (lf 3288670217) (lf 1728595) (lf 3227907) (lf 3288670217)) (node (lf 132503030849709) (lf 9150593986187708924056) (lf 3211591) (lf 132503030849709))))) (node (node (node (node (lf 1138823) (lf 132504104607913) (lf 1558296054712647706) (lf 3457359)) (node (lf 14161240211) (lf 103916399648923) (lf 16242262243) (lf 1917034)) (node (lf 121508719730843) (lf 7047094345) (lf 7852679251) (lf 136351925076026)) (node (lf 1450153) (lf 133605092925651) (lf 3449251) (lf 1450153))) (node (node (lf 13356032135) (lf 1089973376486105234) (lf 53332555816989) (lf 3473761)) (node (lf 100615582834823) (lf 106115557187765) (lf 16712016041) (lf 136349643374616)) (node (lf 10805829783) (lf 12175256455500821782538) (lf 136905641320629) (lf 133054732320846)) (node (lf 129205167022219) (lf 14832836821) (lf 3440927) (lf 129205167022219))) (node (node (lf 11476787339) (lf 1396146124410372118) (lf 139103053717661) (lf 3408241)) (node (lf 14563877013) (lf 7084401006900703232156) (lf 1941613) (lf 100066161770526)) (node (lf 123705863938201) (lf 14832738507) (lf 2039929) (lf 131956428636256)) (node (lf 12685025453) (lf 14430134471) (lf 3457327) (lf 12685025453))) (node (node (lf 927828394254614662) (lf 16711590041) (lf 1008926177661403294) (lf 3416479)) (node (lf 102814874558603) (lf 178126521466952) (lf 1080994218401956012) (lf 113261912113206)) (node (lf 11745435815) (lf 53331750412365) (lf 1711436585126035516) (lf 11745435815)) (node (lf 96768768688270) (lf 119311441764505) (lf 3473729) (lf 96768768688270)))) (node (node (node (lf 1006706695) (lf 32439284441139) (lf 14832853195) (lf 3277139)) (node (lf 99516339658901) (lf 102816283967642) (lf 15235342503) (lf 2064508)) (node (lf 8117288054694580748428) (lf 14564270279) (lf 134706483585203) (lf 119859653066816)) (node (lf 58827831894059) (lf 133605092909203) (lf 3383707) (lf 58827831894059))) (node (node (lf 40134926082057) (lf 7852171285) (lf 68725987057693) (lf 3342691)) (node (lf 118209782145159) (lf 103916399665309) (lf 59930564976683) (lf 102265050841116)) (node (lf 18144022470681) (lf 1053962173398221003) (lf 139104933028053) (lf 123159664394326)) (node (lf 1053944578930204810) (lf 14832803989) (lf 3178789) (lf 1053944578930204810))) (node (node (lf 13624500363) (lf 100617260679318) (lf 9298167940976811344028) (lf 3539313)) (node (lf 32437673631771) (lf 9298010295745849426076) (lf 13429788191944845393964) (lf 117658348077086)) (node (lf 1008911880453079192) (lf 15906513101) (lf 66528306077785) (lf 131957099724906)) (node (lf 15906349229) (lf 1777753) (lf 3162419) (lf 15906349229))) (node (node (lf 1812111379) (lf 16711491737) (lf 1585320401323098144) (lf 3383707)) (node (lf 120409073868947) (lf 14228750536) (lf 1657386792527921232) (lf 128655075131446)) (node (lf 100617059360903) (lf 62128917192777) (lf 139104597410012) (lf 100617059360903)) (node (lf 35737416622125) (lf 119311441666201) (lf 3178821) (lf 35737416622125)))) (node (node (node (lf 4764852231) (lf 133603213615283) (lf 14698569931) (lf 3473755)) (node (lf 17044108140563) (lf 68723839311931) (lf 15168225446) (lf 102264782405656)) (node (lf 8117414157133615890572) (lf 15638143177) (lf 134156727763122) (lf 133053792796736)) (node (lf 96218878664843) (lf 5704933397) (lf 3424537) (lf 96218878664843))) (node (node (lf 2885787659) (lf 16443154611) (lf 139103053766861) (lf 3391851)) (node (lf 10330320810210796666888) (lf 139100906021021) (lf 1630361895557480490) (lf 119857237147676)) (node (lf 53328528793625) (lf 5436448843) (lf 1135043461982617780) (lf 136353804124246)) (node (lf 4094042157) (lf 5973401683) (lf 3309861) (lf 4094042157))) (node (node (lf 112161729912970) (lf 12953510057) (lf 1843407) (lf 3277175)) (node (lf 32437673615371) (lf 175926223011888) (lf 139104127639757) (lf 131951999451166)) (node (lf 160532187676712) (lf 8707854109071898132620) (lf 16712114393) (lf 136355548954736)) (node (lf 26941189349415) (lf 48934106505241) (lf 3391803) (lf 26941189349415))) (node (node (lf 5570453523) (lf 1116998272785121432) (lf 15101305041) (lf 1425454)) (node (lf 8043618172539944263818) (lf 14430052551) (lf 132507057856689) (lf 138550679928886)) (node (lf 819750800968704134) (lf 1080978823360118984) (lf 3162371) (lf 819750800968704134)) (node (lf 62126769446953) (lf 136904298930377) (lf 3293509) (lf 62126769446953)))) (node (node (node (lf 11208351879) (lf 133602945163411) (lf 1810525) (lf 3318163)) (node (lf 30238650327059) (lf 68723839311925) (lf 16712081641) (lf 119856968712216)) (node (lf 1288047087694594062) (lf 50033081294923) (lf 68727597867061) (lf 119860592590926)) (node (lf 129204227498123) (lf 14564368595) (lf 3490077) (lf 129204227498123))) (node (node (lf 10403029131) (lf 16443220149) (lf 123709890928797) (lf 3244397)) (node (lf 10268893333) (lf 139101174472877) (lf 129758144512170) (lf 133051376877596)) (node (lf 53330676293661) (lf 5436448781) (lf 942167) (lf 131956025983066)) (node (lf 11879686315) (lf 5839151127) (lf 3309867) (lf 11879686315))) (node (node (lf 43432789794827) (lf 16711606441) (lf 1794207) (lf 3187075)) (node (lf 50031738707979) (lf 106115557105825) (lf 139104396091565) (lf 119858445107246)) (node (lf 12081004712) (lf 1504246261309030414) (lf 68726792364093) (lf 138555109113976)) (node (lf 1360112928808026126) (lf 66526963769417) (lf 3350935) (lf 1360112928808026126))) (node (node (lf 10403111059) (lf 1414163272303001626) (lf 1013430876934635680) (lf 1687630)) (node (lf 85837127663781805736280084) (lf 1646665) (lf 132506990543024) (lf 119859250413626)) (node (lf 7046832169) (lf 63228026200147) (lf 3260675) (lf 7046832169)) (node (lf 106114751783081) (lf 1794139) (lf 3342663) (lf 106114751783081))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1d8633b81f30cf9 0xbba3b1c36b06b5 0x19bc2d147658626 0x4743b4c5e10ecf) (w 0x1db633785e08ed7 0x1d5c3a383e30d49 0x1dc606d811c8edf 0x19c22f5c58d0bd5)) (q (w 0x162c2f4477387c6 0xa2a3bac5ab05ba 0x197432d4777819a 0x1de63b9868c8cb7) (w 0xbba3bdc4850921 0x19bc2e1477d87de 0x1e0609c84728eff 0x4843c1c7670c41))) (q (q (w 0x175633785d48f0b 0x170a3c3c183049d 0x61425647898eda 0x1e3633786448f17) (w 0x16b23c7c35705dd 0x195431f45ad8b1a 0x133e17384cf0be6 0xa323c8c1a303d5)) (q (w 0x47c0ed80cd031a 0x1e4e2c785a30b86 0xb723cac77f0c89 0x109c35e479783e6) (w 0xa5435e47998e7e 0xb6414a86b68f37 0x1e7e29d868c8f3b 0x1d2a3d0c53b0ead)))) (q (q (q (w 0x36c08f47a38a76 0x1bd23d3c1390f4b 0x1ba23d4c53b0a86 0x1ba63d487370a7a) (w 0x1b243d5c18f03b5 0x4e434246c58d8a 0x1ebe2f082dc8f5b 0x173a3d8c2210019)) (q (w 0x55c10885af0cbe 0x173e11e85368423 0x1dda3d9c1fd09f9 0x16a416c811f0522) (w 0x171c2c785890bc2 0x26c09047778b86 0x8c411147b5826e 0x7040e285708f6f))) (q (q (w 0x1eee2ea85e08f73 0x4e414b82d904fa 0x1efe26884fa8f7b 0x145a3e0c1710925) (w 0x1da409047c38a46 0x1c223e3c2db0f8b 0x57a3e4c71b0556 0xadc37c47cb84c6)) (q (w 0x188a3e4c7c90582 0x18a23e6c6650cce 0x1f462f487cf8c56 0x192c30347d388e2) (w 0x182631586088c0f 0x17423eac2bb02bd 0x1e0c23845878b0e 0x199433385e28ba3))))) (q (q (q (q (w 0x394073800c8faf 0x1f6e33786128fb3 0x162c2ec47dd8c42 0x175e33385d68fbf) (w 0x1f7c30c47e18b4a 0x1f8e3ed86628fbf 0x1f96220843d05dd 0x15d43f3c1cb05c5)) (q (w 0x9a43e547e9857e 0x1df61f3877c8fd7 0x171a3f6c17103c9 0x179c0ee85c78b12) (w 0x163c2e181dc8fdf 0x3dc00580f48b87 0x3de106827e81eb 0x1fc639c853b0ebd))) (q (q (w 0x1b9a2d1c78d0b45 0x1fd639487f38a7a 0x1fde38685430dc9 0xb8a2e5c58d0b95) (w 0x1fee15f87f983f6 0x93a3fec5430ded 0x10dc17747ff82e2 0x19963338664886f)) (q (w 0x1cba2c5c58b0b55 0x7ec0af45ab8f46 0x20062f782e68f47 0xb8a401c26902bd) (w 0x14ec3834805857e 0x14ec36d48078dfa 0x14f436d48098d9e 0x16142dc480b8d8e)))) (q (q (q (w 0x1140f5458582ae 0x1e8e0ff87a28b73 0x2036145804b0511 0x3ae07680eb0019) (w 0x3b6372853d0e31 0x203e376853d0e95 0x1c5e386853f0e2d 0xb6a408c485097d)) (q (w 0x5c40f448138fde 0x180a40bc203102b 0x206631086038cde 0x185240dc47106be) (w 0x121428c481d8cce 0x208624f8758903f 0x16a2411c5230ab5 0x127c39948258c0e))) (q (q (w 0x59c2518494904f 0x57c3d188049053 0x20ae10282e2900b 0x7aa416c1710929) (w 0xa54361482f82e2 0xa8c3a94831852e 0x1dd409048338d76 0x6842dc828c906b)) (q (w 0xebc08280928b73 0x8d4049410580f2 0x1ae4068873a8127 0xc4c18b8500846b) (w 0x20de2c486488627 0x1ae43a684290e75 0x7040e784c09073 0x20f61a784ea9077)))))) (q (q (q (q (q (w 0xa02337c66f0c69 0x9d241fc29d031e 0x892420c15902ba 0xa24112c28d010a) (w 0x1e363c686349087 0x140427e834f09d1 0x18d63b68634908b 0xb62423c21b0515)) (q (w 0x19bc33148498fae 0x8c411c828a9097 0x213e0df815e909b 0x9fa428c5e105b1) (w 0x57a3ddc2d90f76 0x7ac0ca8853830e 0x7040d6485583d2 0x15da42bc28b051e))) (q (q (w 0x142d788598cbe 0x1e2416d485b82ae 0x15dc002478983b6 0x199432345778af2) (w 0x191e0e081ae8af3 0x171242ec1bf035d 0x21740f4485f8cce 0xabc0af485d83d6)) (q (w 0x1c1c0c786e090c3 0x16362c685da8dc3 0x15822edc29d0ac9 0x1342624863885e) (w 0xc541ba48658096 0x1312433c4fd09fe 0x179a434c0470092 0x6340f545898b12)))) (q (q (q (w 0x16262c4864890d7 0x18e2219c433086d 0x8fc2b744378c96 0x71c0f346498aea) (w 0x63c25a486d8382 0x21c6333863690df 0x76a439c4a109f5 0x217c31b47958f2a)) (q (w 0x217e1d685748c6f 0x18362f7865f0c19 0xc9c2f7865f0c01 0xafc0af432785ce) (w 0x21d615685728c03 0x1a2243bc1f30d11 0x13242b348798ec2 0x21f629b851490f7))) (q (q (w 0x13ca43fc0870019 0x71c16348818992 0xfde1fb82ee9107 0x1c4a442c15904ed) (w 0x146c2ad48878982 0x8c413848898932 0x15cc0e784e69117 0x73c3f3488d8ade)) (q (w 0x8e417147e7907a 0x163c3318566907b 0x1442c85ee8b1f 0x8fc29b45ef85ce) (w 0x61c13a48598ad6 0xdcc177488f85c6 0x224610e824e86e7 0xa32449c21d051d))))) (q (q (q (q (w 0xbb422848958552 0x18ac326444f889e 0x19360c1815e88a3 0x3244bc3ad0a25) (w 0x156a44cc045003e 0x2bc006489b8316 0xea429b489d815a 0x4743c1846e913f)) (q (w 0x228e04e811c9143 0x1692452c21d0a31 0xc8c2f746678cce 0x1f841404323863e) (w 0x229e0e7856e8fc3 0xb62454c1cf02bd 0x143c29a48ab8546 0xd4c27448ad846e))) (q (q (w 0x100c2c78612915f 0x22c610384fc8b1f 0xdac1ae881908d9 0x22d626484b09167) (w 0x214a45bc49f0a01 0x199c30a48b98a4e 0x36c20487710c2b 0xfde1f983f68ccf)) (q (w 0x10221b8c37106e5 0x22ba1b9c32101a2 0x22be28084fb0396 0x18e631c864b0c2d) (w 0x192e19084b70806 0x3445dc19702bd 0xbba45ec17302ce 0x22fe18984fd09c2)))) (q (q (q (w 0x47c460c78308e5 0x2316067811c9187 0x11ba463c4250811 0x18a2464c4070fba) (w 0x7dc278445188a2 0x232e10e85148c53 0xd6a24dc49b0c51 0x57a314c4731032)) (q (w 0x230408e48cd84d6 0x23461b584ee919f 0x5ac469c4a30925 0x235e1b4847291ab) (w 0x6a246cc62308dd 0x17e417348db838a 0x237612b815e8bf3 0x57c275816d11a5))) (q (q (w 0x237e3eb856691a7 0x1312470c36508e1 0x1ec2471c4eb038a 0x2c0d448e5834e) (w 0x1e0e3c1811c91cf 0x23a631685eb1155 0x23ae277845108d9 0x11c2476c36b09e5)) (q (w 0x28c08e48ef8fba 0x23c612f815e8147 0x23ce24b8025049d 0x129c47ac1830925) (w 0x23e60b5849291ef 0x23ee29382150a29 0x23f6198800705f9 0x57a2f9c5f305cd))))))) (q (q (q (q (q (q (w 0x15e42b048ff84ce 0x9c17e490189de 0x241624889038926 0x125a483c2f9092d) (w 0x88a3c5c4910f16 0x127c2ad4909850a 0x2436291856e9217 0x1022487c0db0505)) (q (w 0x85428b4911819a 0x36c20449138a4e 0x17de2fb82e6922b 0x14da48bc5370a2d) (w 0x24662898519046e 0x145a329c6530a41 0x1834173491b8462 0x186631586188c1b))) (q (q (w 0xdda309c76d0c25 0x23a4237476d85da 0x12f4027833091d3 0x8140af491d897e) (w 0x248624f84fa923f 0xcc2491c2f106bd 0x1ec0494925809a 0x21e616988788127)) (q (w 0x1242cc3ad10b1 0x160c00245818b02 0x15ee2bd80048b07 0x122bec57d0009) (w 0x16bc0ab40058afe 0x16be2d881568aff 0x55a2d8c5b302ad 0x16dc0ab45b38b6a)))) (q (q (q (w 0x16d62f882e682af 0x1512173c5f505cd 0x19642a245b78cae 0x165e32e85968a8b) (w 0x16622cfc62b0b3d 0x17b42d045998bda 0x17b632f85fa8b43 0x15ea2dec65f0b79)) (q (w 0x19842d7457b8cc2 0x16d633085b48b5f 0x16c22bec6550af9 0x19542f945b18caa) (w 0x1632180048be3 0xb9a2d9c6430b65 0x187c2c042e78c86 0x17ce30f85f68b03))) (q (q (w 0x17022c9c5df0b25 0x177c2e645c18bbe 0x17762ef85dc8b9b 0x22b22c1c5df0b05) (w 0x149c0af45df8746 0x17de0e0815e8beb 0x1eda2fdc81d0c09 0xa5416c461f8496)) (q (w 0x190e1a984fe8c57 0x3ca32ac04b0359 0x215a32bc28b0096 0x12d232cc00b010e) (w 0x81c0af427b84f6 0x197e30a811e8cbb 0x225a32ec2050cb9 0xe8c28c46618742))))) (q (q (q (q (w 0x137c0af43a38a2a 0x22b6412811e912f 0x72c274492786c2 0xa2a274c4fb0a02) (w 0xa842c2492981c6 0x159c3f184089257 0x24b614e842901a6 0x242a497c2f10f15)) (q (w 0x10a41b949318a4a 0x24d624084b09267 0xe4246fc8df05b5 0x2241c849378106) (w 0x24ee1be85169273 0x5ac13b493d841a 0x127c457493f9122 0x131c0f688de9283))) (q (q (w 0x237e24f84fb0a02 0x24c24a1c2ad0ae9 0x128c0af43f387e6 0xe0e1c18322928b) (w 0x163e26483210b1d 0x101a4a3c2651199 0xadc2b949498c2a 0x13342f986409297)) (q (w 0xae40af46418376 0x25360f684f48573 0xb8a4a7c6650ac5 0x13ba4a8c2050552) (w 0x8e40af49538992 0x255e297888c92ab 0x256616e858909e9 0x256e0688429080d)))) (q (q (q (w 0x45c08980790121 0x24d6263893492bb 0xd9c306c60d0709 0xc84201495f86d2) (w 0x258e00b82f292c3 0xdd24b2c7cf08d9 0x160c2ff4967869a 0x11241774969802e)) (q (w 0xc84314496b888e 0x25be0a082d892db 0xb8a4b8c4c90ac1 0x18fc26649738582) (w 0xbdc2508490899b 0x25d612e815e8c7f 0x13f24bbc2f70921 0xd6a4bcc4ff062a))) (q (q (w 0xb724b1c35d12c6 0x121448c497b83da 0x25fe24284bc92fb 0x260629483870a25) (w 0x160a4c1c52b0a29 0xd7c1ad803b002a 0x2616161815e8077 0x11ba4c3c5850c65)) (q (w 0x1f4423747cd8f9a 0x15824c5c2d91313 0x198448c498d8a92 0x264611b815e931f) (w 0x264e24b83110925 0xa324cac1751121 0xd1c48e4997855a 0x4724ccc48512fe)))))) (q (q (q (q (q (w 0x39c146499b8ba2 0x19660448658933b 0x267e154819d0519 0x13a617484a109d1) (w 0x19323dfc4a10f7d 0xad40af464d8472 0x25264a4811c9343 0xbba4d1c2b11341)) (q (w 0xb6221ac439086a 0xd94238862d0bd6 0x9c0bb443991be 0x89a46fc4930922) (w 0xbba113c24f0462 0xf9417749a58952 0x129424849a787da 0x25de25289769353))) (q (q (w 0x26ae248830f1209 0xfd61fd83f505dd 0xfee1d3834d0ec9 0x1d9626c883b0ae9) (w 0xb6a4d6c29705b1 0xad42ba49af852e 0xac42b949b189b2 0x16f40c849b38a62)) (q (w 0x126424849b58afe 0x211e423800c936f 0x13ba4dcc21b049d 0x189c41b85611112) (w 0xa2a444c6230cca 0x15d24ddc2af0426 0x26fe26c89bd858a 0x1344255818709f9)))) (q (q (q (w 0x270e33788b49383 0xe0a444c88908e1 0x86c006437f86fe 0xe0e109815e8437) (w 0x10224e2c25502bd 0x226c0af49c78fba 0x272e42485649393 0x27361b584c911d5)) (q (w 0x4724e7c2970871 0xaf415c49d18136 0x274e3e7863a8573 0x254a4eac21d0515) (w 0x85c28b495386d6 0x20ec14649d78a4e 0x137c2b849d9833a 0xbbc26e890c93b7))) (q (q (w 0x144c49c851493bb 0x46e08d84069273 0xbba4efc32905dd 0x16d42fe495792ae) (w 0x1f5615f87d493c3 0x16124f1c2eb0899 0x194a4f2c1f503ee 0x16b43b846538be6)) (q (w 0x27a61cc865293cf 0x15841b6822d845a 0x149428949eb8ace 0x15824f7c38713db) (w 0x13fa116c567045a 0x128c45849f1840a 0x27ce30a81229163 0x145a4fac0db0812))))) (q (q (q (q (w 0x226c47f49f78432 0x241e0ba890693f3 0x12524fdc1750929 0x1e2a4fec17505f2) (w 0x26a24ffc491062e 0x73402b49a985ea 0xa2a500c10f0222 0x1f7c1404a038f62)) (q (w 0x281604d86668fbf 0x18ea503c52b0ae5 0x197c4994a098c12 0x283626f89469417) (w 0x15c2507c0230161 0xa9c0af4a118396 0x285606984069427 0x7a250bc4850f15))) (q (q (w 0x10bc4744a1982e6 0x206e178881a91d3 0x1f4e21287d3135d 0x262a50dc4850989) (w 0xacc4304a1d87c6 0x287e14f82d890c3 0x15fe0f781f10afd 0x288606a80d90b01)) (q (w 0x101623887dd0809 0x288e221843f05dd 0x55a512c29305b1 0x26da513c1ef03e2) (w 0xe7c28949b78902 0x271c23643a98752 0x12141d44a2981b6 0x28b60fe81e69457)))) (q (q (q (w 0x15ca517c39f0721 0x59c0af4a318466 0x28d609682e29467 0x24da51bc1670925) (w 0x1f74201439f873e 0xd24198493788de 0xd7251cc4c5097e 0x88414548199032)) (q (w 0x44c03c81169477 0x71c0e5857480f3 0x25fc24288e2947b 0x85c293851491c7) (w 0x153e2a78560947f 0x284a520c16703c9 0x2141444a138552 0x71c27f4a43851a))) (q (q (w 0x20fe069883e948b 0x19f2523c0d1023d 0x63c3ca4a4985b6 0xd141ba47959102) (w 0x71c11982d09497 0x144c11b8222949b 0x7140af4a4f8a32 0x294e0e284fc94a3)) (q (w 0x124424b818502ed 0x12f252bc2f714ab 0x12d246dc4c511b6 0xc5c24a46378c6e) (w 0x15c41a9844c94b3 0x16440294a5b8ae6 0x73c2754a5d8afa 0x7c010849694bf)))))))) (q (q (q (q (q (q (q (w 0x298e418867a94c3 0x15d2532c4c10e79 0x16ec0b14a6789c6 0x12a427d4a698af6) (w 0x8cc48484c294d7 0x135c2b78571068e 0xa1420685728987 0x24e43db8417098a)) (q (w 0x144c04484c3134e 0x130e1d485230a2a 0x57c26c82b50ae1 0x130c44d87b70462) (w 0x148c28a85130112 0x12fc1a484c48987 0x19fc03186748693 0xdac40c84729213))) (q (q (w 0x29b641b84f09033 0x1bec36680cf0d65 0x29c62a1872e94df 0x24e422e85591355) (w 0x29ce1d485130782 0xc4a53ac09b1069 0x135425f4a77830e 0x209c05186d694f3)) (q (w 0x1d9c41b84f10de2 0x21e416e85e10bce 0x28e09687f70932 0x209e37585430e59) (w 0x1a0433888a30ce9 0x209c463861b0b5a 0x1ff63fe873894f7 0x29c43764a7b94f6)))) (q (q (q (w 0x4b4051826d14f6 0x11940f380f3022e 0x341988a6108ae 0x130c14680cd009a) (w 0x73c26384c5063a 0x29e425f81cb03a2 0xe941c4866113de 0x57c0ce834905de)) (q (w 0x2243db889b0462 0x144c539855b0a2a 0x144c20b89388147 0xa3423089248713) (w 0x28c1758389071a 0xd2426284bf039e 0x8c40af87b7033a 0x144c0448a731136))) (q (q (w 0xdac1ae40a38a2a 0x12fc52f828c8713 0x18c365438d8692 0x16042df49258e16) (w 0x191c0f24a5f8322 0x29c62fd835c8c8f 0x22660f3889903c9 0x57a539c2a902bd)) (q (w 0x290c44c4a7b832a 0x29fe0ca8a7d851a 0xeb429a4a8182be 0x29c1274a838ae2) (w 0x7041454a8582de 0x9241394a87851e 0xbf2544c1830462 0x121424b4a8b9326))))) (q (q (q (q (w 0x2a3e2428492951b 0x2902548c2390511 0x2a560af8a93830e 0xad426c8a831361) (w 0x2a5e15a88429507 0x14d254cc3a10721 0x66442e453590be 0x136425f485f83d6)) (q (w 0x15a54ec1991537 0x8c45484a9f86aa 0x61c0c181e29523 0x14ce29a853283c7) (w 0x14d621284270d85 0x57a075c0eb0e01 0x57a550c25d04a6 0xf8c3484aa384a2))) (q (q (w 0xf8c34f4aa58d82 0xdc42804aa78e82 0x1e3e1bd878e9553 0x2aae38084270d5d) (w 0x13f2556c60306b9 0x18bc2414aaf89a2 0xc841ad45858b0a 0x2ace190835c9563)) (q (w 0x93a55ac2b302bd 0x21340af4ab782de 0x2aee19086869573 0x1d0a55ec2571545) (w 0x14d629a86b7085e 0x15c255fc187109d 0xd4c2734ac18a46 0x2b160d18a389587)))) (q (q (q (w 0x24ea563c7a303d1 0x14d441c493b8a36 0x20e624084b28a6b 0x2b2651d80870a2d) (w 0x15ca565c4c90da9 0x2a62561c5711586 0x11541c84acd882a 0x8c0f44acf88a6)) (q (w 0x7f40af4ad1803a 0x1f94219844c95a7 0x2b561d6896b069a 0x7040e285750f72) (w 0x73c0e58a7e95af 0x2b6e0cc8a7895b3 0xde61bc82e906f5 0x7921bdc2ed06e9))) (q (q (w 0x11c256ec1c50396 0x7b451a4adf86d6 0x7a402381ae946b 0x564571ca9315c3) (w 0x13a2572c1870306 0x15d2573c2eb06e2 0x13f256ac57115aa 0x61c2814ae9893e)) (q (w 0x2bae0a582e28a07 0x52a576c3210da1 0xc842044aef8206 0x2bce161857295e3) (w 0x15640c583170959 0x76c01c828095eb 0xe60c7877f0baa 0x1b4257bc18f0965)))))) (q (q (q (q (q (w 0xc3c3bd4af9884a 0x129c2494afb862e 0xbf4004839095fb 0x134c25082ee95ff) (w 0xb2c0ae82cc89a7 0xae43fc815e8597 0xf4c1ec86a0859b 0x1a9c1ea874a9603)) (q (w 0xf8c34e4b039602 0xbac3b64b058e5e 0x2c0c58287368edb 0x2c1e19087529607) (w 0x2c2634d83d50e39 0x792585c0ad0019 0x2a7a023c1e9008e 0x44408b8575007e))) (q (q (w 0x2c3624f880a953f 0x19d24e8c12f13a1 0xdac46147ad8f5a 0x45c01f8056961f) (w 0xdac2394b118222 0xe7e1e1839e9627 0x2c121e1c7ad0cf9 0x2bc55b47ad9602)) (q (w 0x2a0e0ae8a82956f 0x1a6034800700d5 0x2872035c2211591 0x7142734a1d8282) (w 0x21f61d1887c9593 0x240a580c2a31395 0x11ba481c77b090a 0x7140d74b058f9e)))) (q (q (q (w 0x24b258ac1e5008e 0x954478492d8642 0x2c6626484b2962f 0x12b24b6c36b12d9) (w 0x2af258dc4931326 0x109c3414b1d857e 0x2c863308938963f 0x12fc25e804f0351)) (q (w 0x261e4c3849c8353 0x13aa591c3b10121 0x125a592c4bf0692 0xc844434a8b9516) (w 0xc842054887863a 0x2ca619084b6964f 0x32595c07f01e5 0x1fc1454b2d81ca))) (q (q (w 0x195632a828a80ff 0xa2432c819b01e5 0x18e425b46598516 0x2ab61908aac8c73) (w 0x196610e86590a2d 0xa22597c4df0ae9 0x1340794b31838a 0x160a026ca43051a)) (q (w 0x15e44404b338132 0xacc1c1457990f6 0xa2259ac28f051a 0x27942fc4b37843a) (w 0x2cee29985709673 0xaa40ce8b371505 0x2c2e55b8b0a9507 0xba411e8ac90ae1))))) (q (q (q (q (w 0x2cf60c584ad04ea 0x234259fc2fb0929 0x1144364b41906e 0x11a5a1c289051e) (w 0x21a43c84b45838e 0x2c940e584be968f 0x101c49d85649693 0x1b5419086cc9277)) (q (w 0x2a565488a949697 0x1c7a453c8a70ae5 0xdd25a6c45b08c2 0x2d3e27e850109ba) (w 0x1e945a8c0cf0d6d 0x18dc3d54b53823e 0xc8439d4637831e 0x36c5a84b558e42))) (q (q (w 0x2d5e190866696a3 0x15c25acc2ad0511 0x81427e4b5b855a 0x251c15f85710aaa) (w 0x4f43384a0d941a 0x34c06d86aa96bb 0x2d8606886ae96bf 0x1a5c364809d0df9)) (q (w 0x1bbc55986e696c7 0x2d9e09b868496cb 0x1afa5b4c5390e91 0x14e434646bf8a72) (w 0x2b7c031878496d7 0x2db603183608f0b 0x2a6a5b7c2171305 0x67459b4a9b833a)))) (q (q (q (w 0x2dce0e381e496e3 0xb625bac1f305b5 0xd542754b77826a 0x2dee031872096f3) (w 0x1c525bec61512b5 0x88a3b0c8770ec2 0x9240f248778016 0x87428b4b7f8512)) (q (w 0x22160ae88849703 0x2b723efc7df0811 0xa7c4954b8382e2 0xf7e1ef88d69257) (w 0x147628e851f0b09 0xdbc277830b08e5 0x153e2a7846c8a3f 0xc9a1edc3db0be5))) (q (q (w 0x1094216842b06d6 0x10ae0d08b42864f 0x21ec440851f064d 0x17a433288370f9e) (w 0x132416d85e30bce 0x10b64c982ee864f 0x133a2c2c9e50bfd 0x13b425943418682)) (q (w 0x13b610b815e899f 0x1ad246bca611515 0x18c08f4b43885e 0x272c2a5898a970b) (w 0x2bf60b38afc9317 0x13fa266c5b10999 0x33c35a45b189a6 0x2ba40e28844970f))))))) (q (q (q (q (q (q (w 0x14641d183909713 0x2e3641e815e9717 0xcdc1ca83050ca5 0x1594238846f041e) (w 0x188413f88c7080e 0x1d9c2eb881d0cca 0xdc25c7c4250b4a 0x207449d4b9187e6)) (q (w 0xaf4401493b8cca 0x16c0f44b9385c6 0x2e4e1318b92972b 0x17ba050c0a10aed) (w 0xe740368015060a 0x11c42b2833f006a 0x3fc08f811d08de 0x162c3e786630202))) (q (q (w 0x9fc2ec85d50b3e 0xd614e80cf085e 0x1b606d84251335 0x137c2ba897912d5) (w 0x167e1b68b38867f 0x10ca59cc61506e5 0x1d9c08f4b9792f2 0x2e6e2138a149733)) (q (w 0x15ca5cec4a91551 0x2abc5724b9f8a46 0x238427f4aaf8316 0xc4c1a982ee9743) (w 0x13242784ba389fe 0x27e04f80a0974b 0x130a050c4250ac9 0x2c1431d44c3890a)))) (q (q (q (w 0x2e9e0448222960b 0x12725d4c5290ae5 0x6ec27984f1060e 0x134427f41bb836e) (w 0x1214294842c860f 0x2e8e1d38ba2885b 0x2eae21280db1275 0x2eaa5d6c4851515)) (q (w 0x24525d5c0db01ee 0x6642604baf8642 0x6fc0e584c09763 0xe419384b49767) (w 0x1784337818f0992 0xe614b81f305b6 0x13fc28084e11349 0x159c2638ba0864f))) (q (q (w 0x178c2f486650f9e 0xda41b389e8934b 0x11c42378a1f0aca 0x22ee45d81e693d3) (w 0x15c25d0c0950ee1 0x8045574bb58472 0x2ed611e8bb4955f 0x25e456a4bb782be)) (q (w 0x1cd629c87349773 0x260a47cc18b11f1 0x135c2164bbb842a 0x135e43884b6885b) (w 0x21ba5dec0630f49 0x6f452e486f8642 0x25c04c8343006e 0x231408082810ace))))) (q (q (q (q (w 0x16b42d0858d0cca 0x33c14e862d0c46 0x14ec29f875a806f 0x26760d0899c8eb7) (w 0xa2c14781c105a1 0x15f42cd80e085a3 0x166e0e2828c81c3 0x10943414a5d839e)) (q (w 0x11bc1df8782977f 0xeec4a447839192 0x19e21ddc783076e 0x9843cf47838a86) (w 0x136c26049498f06 0x150c29f86f289b7 0x2f0615186b28de7 0x38602f806101c1))) (q (q (w 0x2f0e28785110145 0x2f16355845f0d6d 0x2f1e0e781c715d1 0x1e0a5e4c53f0d15) (w 0x67426d4bcb84c2 0x2f3603281ea89b7 0x2f3e33f8adf0d11 0xf4e23783d30d19)) (q (w 0xf4c339842f0d1d 0x2f4624f86f087a7 0x2f4e33f836b0d11 0x1252450c0d11141) (w 0x40c1454bd5894e 0x18c0904bd78212 0x7a25edc09d17b3 0x24e25eec165030e)))) (q (q (q (w 0x119433a4bdf8a46 0x272629189c897c3 0x1a024d0c9a11019 0x11843404bcb9796) (w 0x1d5c268875097c7 0x2f9e29e867897cb 0xad45984be98d1a 0xac411e85709663)) (q (w 0x228621388a097d7 0x8925f6c9490d01 0xa22112c15d038a 0x104414546558caa) (w 0xad42cd44118aea 0x14bc5dc83268b37 0x166c14689db037e 0xad45974327856a))) (q (q (w 0x23b60f988ec8a5f 0x292631685eb1491 0x57c10e859b1675 0x114456f459b8516) (w 0xc84463445191da 0x2cee5df868e918f 0x19d25dcc3b10125 0x259c27f4bef823e)) (q (w 0x2be436e496792f2 0x1af4151875895f3 0x1af4068873e97e3 0x2fd63e8879697e7) (w 0xa8c4c54bf795be 0x1b7436d86ab17f3 0x1a2c291890a97f7 0x1e4c2f04bfd8a82)))))) (q (q (q (q (q (w 0x47c2138b388f27 0x2fcc39f874f00c6 0x291a5ffc6bd0dae 0x1e4c16e4b399672) (w 0x2e5e5cb85748f27 0x100426384af14c9 0xe244768adf063a 0x180c41b87cf023e)) (q (w 0x179c2f4818d0ece 0x7cc16d87890bc2 0x107c23842db80c6 0x6340b081de895f) (w 0x87459b88910eee 0x23b629c868a8eef 0x23b43bbc0ab0eed 0x29962d68a4691db))) (q (q (w 0x1ca43598bf90e55 0x300622d85350e42 0x256c2b2850713d1 0x207433285e10c42) (w 0xa8c52385a50ece 0x1d2c3af87410d82 0x3345cc49e98a6a 0x94c16c82d10bc2)) (q (w 0x2e6610e87770522 0x1afe4c582a30d7d 0x2da435f85390eb9 0x14d403189e91732) (w 0x2fec36946bf88b6 0x118c29a8c010d7e 0xad455046bf88b6 0x36c1dd475d8eee)))) (q (q (q (w 0x1a024f4cb3b0eef 0x117c33a4b998f06 0x30062f482dc97f7 0x1a0a601cb3b08dd) (w 0x2e7c5e449e993d2 0x301e3cf8680980b 0x292a604c18109f9 0x1344260830712f2)) (q (w 0x3036230867e9817 0x1a1a5c7c297171d 0x2ff426187610f56 0x15043458b8f0d1e) (w 0x36c5de85a90b8e 0x116c60686790d06 0x151c23184611212 0x2e3e33b826107e2))) (q (q (w 0x2ff62eb82971755 0x303e356853d0d81 0x2454237831f07b5 0x10842f943db87be) (w 0xf6e1ef83db0846 0x1ab4600858b148d 0xcf432043df8272 0x57a19ec5610aca)) (q (w 0x8940af46419662 0x67442142258c82 0x15d2600c4c302be 0x3002112cb9f044a) (w 0x1952600c26f04ce 0x66c1464c11842e 0x305651382dc9827 0x305e003800901e5))))) (q (q (q (q (w 0x2fc239ac7350e6d 0x57a60cc2d90f2e 0xacc6094c1b8336 0x8964d982249827) (w 0x30764bc8a4b09fd 0x307e003800901f1 0x299a610c0db0cf5 0x15ca611c2c50892)) (q (w 0x27a44034c259322 0x309e370875093d3 0x170a614cc0d17d9 0x170e41a85e1048a) (w 0x30ae031813905ba 0x18c09c82910f25 0xb6c21c86f0985b 0x30ac3758425185a))) (q (q (w 0x1e4a16dc6770272 0x1bac37b83df056e 0x18c22d81391856 0xb6e33b845b05b6) (w 0x2fb41efc45b0d05 0xe544b084cc8f27 0xd9c1b485f9045a 0x1994310846f08e2)) (q (w 0x10942d28767103a 0x47c06c809e899b 0x24ac2bf84cd0242 0x7bc0f980630272) (w 0x19e42a0829f03e2 0x7c63b38850813f 0x99c1468ab517e5 0x77c0c689a51136)))) (q (q (q (w 0x272c2f0851b0efe 0x47c12280cd05b2 0x18c09c81f10242 0x27c33c81f303da) (w 0x27e1f8845b084a 0x140452e84ab11fd 0x2ad436144cd89fe 0x244452e457f9346)) (q (w 0x1d3c561841f0642 0x30042918b9f1582 0x22da3aac7590eaa 0x1d9c310847106ca) (w 0x2084255822491ff 0xd7426a8b069043 0x9bc1b2815f044a 0x208428084fd04ce))) (q (q (w 0x89420f88fe844b 0x169440e85410eaa 0x57a410c5a90c0e 0x2ba247fc89b13b6) (w 0x99c47f82250ad2 0x181c41086f70de2 0x12ba410c3f10b52 0x1d54266822506ca)) (q (w 0x172440e86090f9e 0x150412281df0b8a 0x19e4146818d0cee 0x2084090811f019a) (w 0x15fa112c67700c6 0xb642f08767148e 0x894148826704de 0x18c09c8793013e))))))))) (q (q (q (q (q (q (q (q (w 0x30a416d81f303da 0x1a34130867717da 0x13fc52e8382813f 0x9be29c8726844b) (w 0xb6e33c853d013d 0x23b2257c2b31541 0x133609c867700c6 0x12be23084af0d7d)) (q (w 0x14e4257875d0d15 0x18c2a38139099a 0x27c33b8c0d05b6 0x2ef433d409f97da) (w 0x4e45c7867a85b7 0x12be5f48bed013e 0x12be25782610d19 0x3052266c53d0dd5))) (q (q (w 0x20742f0862107b6 0x2ef21edc5a50ece 0xf6c5de457f83e2 0x4e433d8293181a) (w 0x2fb404f84af07be 0x15fc60642938cee 0x19dc1ef82930cf6 0x1a145f6809f0272)) (q (w 0xa4e17d83cc813f 0x1b421edc18b11e9 0x1c7a257c45d08ca 0x12be25786cd08be) (w 0x15fe35983210d75 0x2c8235fc9090ced 0x1d562b885730972 0x2a8239ac75b0e69)))) (q (q (q (w 0x254c36b475b96e2 0x19d23aec499161a 0xdfc203479388c6 0x135c2e2437f8812) (w 0x135e0b081d90902 0x171639184c90e49 0x1aca410cadf0ead 0x109439e48ed827e)) (q (w 0x73408748f58ea6 0x7040d4410f8592 0x2243db41a9897e 0x1452044c5130a2a) (w 0x11323dbc513174e 0x15d44bc83ad12d6 0x1e4c5f648ff8ae2 0xd1c2ba409f813e))) (q (q (w 0x244648e81a9097a 0xd2204fc09f0cf9 0xba450b48e591ca 0x6a42078574934b) (w 0x4cc358440f897a 0x243e0c7890e9543 0x245255ac42706e5 0x102a31cc18f0c72)) (q (w 0x2442590c0d9064a 0x1f8c2b0440f881e 0x2e3e539828a9223 0x2e9e09980cf023d) (w 0x2fba600c5410cf1 0xf7c3404c15819a 0x4cc532861a87bf 0x30a60318a65956a))))) (q (q (q (q (w 0xb8a615cc010d15 0x9a41318601123e 0x1aec0318ba6985b 0x2e9e38187230daa) (w 0x1adc031813316a5 0x30be37f871f0da2 0x118c618c26d0dd1 0x2d3a61ac09f1867)) (q (w 0xafc15d82df128a 0x15c4295865c85bf 0x30de1c783cc969f 0x1440b6800d014a) (w 0xbdc02c832f092a 0x6ac25182e907de 0x51415f87d505be 0x2834374845b185a))) (q (q (w 0x2a414942df813e 0xe1c28b8219001a 0x1134197877d00a2 0x15cc2b8835300b2) (w 0x8140af81ab0a56 0x116c6168145040e 0x13fc1a688fe80a3 0x1443f584df0aea)) (q (w 0x1ba422d80f505be 0x2834616814500d2 0x14661a8c2b013e 0x16604f82bf0fd5) (w 0x19140d5c4f50d11 0x24245e981dd0efe 0x237c58d849902c2 0xb8c136826903da)))) (q (q (q (w 0x30d433b809f00b2 0x1744523405980a2 0x13343a04293884e 0x133622d829305bf) (w 0x242440586e9181e 0x30e65e9826d11ff 0x23fa61dc12d028a 0x303c0998c3d97a6)) (q (w 0x6aa61fc80b0582 0x33409185a9106e 0x2fc18d810d0932 0xbdc1e680950186) (w 0x30e611896b0efa 0x30c607813311fd 0x2f4c1bc85710a16 0x1fa40e481cb1212))) (q (q (w 0x30fc17187eb03da 0x164136880b0dd2 0x27c61a80511876 0x19ca028cc2b0cee) (w 0xaec56140598266 0x8c06540c382ba 0x2bd425681770632 0x41428688df1636)) (q (w 0x72c44a8b5916b6 0x1fac4a887e9037e 0xb8c136826904c6 0x304432e4105855a) (w 0x259c29741ab840a 0xab40d587eb09be 0x104632084108633 0x237c178850b0799)))))) (q (q (q (q (q (w 0xba430184ad06be 0x14a4238844d0c42 0x23fe4a18b5b083e 0x15cc1e6841f1035) (w 0x5dc58d850d0a22 0x23fc3208a5d182e 0xa4c359481b855a 0x119c40d8b4d0d9a)) (q (w 0x23fe2d68bee9037 0x206c4a1c45b0dd1 0x98c06480c10fd6 0xc645e9826d04d2) (w 0x4b40a281431212 0x1446158677020a 0x8fc28a4051813e 0x20fc3a041058466))) (q (q (w 0x1c1c3a8875f0d82 0x8fe23186e88467 0x2e9c11983730fe5 0x16b42c687db185e) (w 0x11c418cc62d0c42 0x14d44058c0f0266 0x13fc1b28943047e 0x81417182bd039e)) (q (w 0x9b4134826302be 0x1fce0288677013e 0x30ba40dc26d013d 0x176c371483f948e) (w 0x8cc237853d0a96 0x1d9c2eb86650c42 0x10bc22d883f0b4a 0x1a3c339880b0dd2)))) (q (q (q (w 0x5140a189091036 0x19dc04f87f3025a 0x16433a423380a2 0x176e40d86e8885f) (w 0x77409182450cf1 0x1cfa091c5cb0b5a 0x1d64392874f118e 0x48c30d864f09ea)) (q (w 0xbac2258113019a 0x2f4c24c84ad05d2 0x1a3c3ca868883bb 0x2f4c484867b0d0e) (w 0x1fce2318b9303da 0x2f3c60783191015 0x14d44058c0f0266 0x176c231845b0fe6))) (q (q (w 0x8cc33b809f1036 0x50c61c431980a2 0xc642edc12d028a 0x8ce33b809f0466) (w 0x200c41e82a70355 0x21120d5c09f12a2 0x14f43af42a7928a 0x13a417743198dee)) (q (w 0x218c1be851b0766 0x199426384e112b6 0xd942d284ff103a 0xc6416f8293148e) (w 0x116c227880b181e 0xa9c06480c50d02 0x50c0a2812d04da 0x2424131865d1292))))) (q (q (q (q (w 0x19dc04f81ab0286 0x6ae11980511856 0x98c171826914e5 0xece3f5809e854f) (w 0x11b428883cf0799 0x77421284910c5a 0xc6416f82fb0246 0x119c3d880a91016)) (q (w 0x24245e980e901ce 0x16426640a9819a 0x2a440586e9181e 0x2f4c484828d0512) (w 0x56415481bf0392 0xa9c0f6826d0766 0x30ac33b809f1866 0x14602881ab0466))) (q (q (w 0x14202cc64f1101 0x19dc04f81ab0bb6 0x18c36440518d0a 0x96402840a98df6) (w 0x12140824051813e 0x77609988c48357 0x8ce26a8c1d1075 0x2d4c153c83f0d5d)) (q (w 0xc1c4bc8ad68767 0x30b4170815f1816 0xc1e131826909a2 0x247c171823302bd) (w 0x50e13182690286 0x303c22d8133107d 0xd7430585ad0dd2 0x2e4c16744cd80c6)))) (q (q (q (w 0x8ce13182e30466 0x116c29a85d116a5 0xb3e40587a90d02 0x13a6371853d0e0d) (w 0x135427f8365059e 0x51409689090fd6 0x19dc13681430466 0x197404f8051060e)) (q (w 0x9b4407809f04c6 0x12142994143813e 0x57c26c840f0ae2 0x98c13480510faa) (w 0x1fd2119c09f04da 0x1a145e98675099a 0x57c15e883b063a 0x30f434242cf8cee))) (q (q (w 0xb3c171812d028a 0x9a433b8051186a 0x27c136814304c6 0x36c091861a859f) (w 0xb7c21284e9122a 0x1ba433a831908b6 0x1a1433b890903da 0x2ecc18e8c350466)) (q (w 0x9a40a1826d0412 0x48e02882cf013e 0x50e155814505c5 0x210a104c04d1435) (w 0x1fac0ce81cb1022 0x48c1318a130286 0x210a0a1c09f00a2 0x8260ce82630412))))))) (q (q (q (q (q (q (w 0x210c104841b1435 0x50c3e5899f033a 0x9b4131823f1426 0x9a4091809f00a2) (w 0x14ec3944051813e 0x50e3e784708247 0x142104cb870df9 0x1bb2028c09f04b2)) (q (w 0x14ac56142338a86 0x11845cc423f82ba 0x2034079405180a2 0x96402842cf8516) (w 0x14ec3604051813e 0x14ec3a0409f8d6a 0x1a940a08714860f 0x4e409b8698881f))) (q (q (w 0x13362978c248837 0x174609c81410d25 0x1a7c34b8bbd0d25 0x14f43ab45db8d36) (w 0x73c4c247a98de2 0x1f2e291890d0ae6 0x33437c87c913a9 0x1f2a1ddc3bb0eee)) (q (w 0x14ec20f871904be 0x1ac42ae87170776 0x1c3404e83d51142 0x1c3c36586990836) (w 0x117423481d500a2 0x2f2434043bb88c2 0x1f2612d8c068e2f 0x4dc33847cb88c2)))) (q (q (q (w 0x14ec04e86a68fe7 0xe5c02980fc9037 0x1644307838505ca 0x291c02e857d000a) (w 0x232431685ad0b42 0x4cc348400588de 0x4f43554053826e 0xcfa029c0530d26)) (q (w 0x1f2c1dd405d840a 0x2f6c1b588c081fb 0x48e3d0812305cb 0x18c1b580cf1185) (w 0x1a44352869b0d2e 0x2e12091c123072f 0x14409143bb8412 0x2e5a091c46903aa))) (q (q (w 0x48c0af820509be 0x104410e87348247 0x2c0c23381230823 0x1f5423481d500a2) (w 0x48e128825b04ae 0xdac2ba84df0e65 0x18842378473083e 0x1044104811f0ece)) (q (w 0x48c38e815f00c6 0x96c12b8b030faa 0x754028846704a2 0x133c0ec412388d2) (w 0x19bc32d84810aa2 0x63428d81610b96 0x1884312837d0a32 0x2cdc32c88910c5a))))) (q (q (q (q (w 0x25423788c9043a 0x14e445084270e4e 0x1acc3948723169a 0x76622d81d50e4a) (w 0x7640318b0f17fd 0x52c4a841d988b6 0x1a6c1f187288823 0xdac1498aa6899f)) (q (w 0x2a943b784cf00c6 0x2a0c066841103b2 0x754028859b02be 0x944234812308b6) (w 0x26400241d984ae 0x22842138539012e 0x29bc0af8b4d0362 0x161da86b30e52))) (q (q (w 0x11bc239836b0f31 0x18c1d987670c42 0x7540288397000a 0x1a6a1cbc45b08d2) (w 0x11a40ea8051000a 0x107c597815e800b 0xecc3b3862108de 0x116c1cb800500c6)) (q (w 0x57c5f289f0872f 0x2b7c1b2876f0ee6 0x2a9c2138ab50526 0x16943b3881d0c42) (w 0x2a9426780630766 0x75402881d9072e 0x944091845b08d2 0x94412b860104ae)))) (q (q (q (w 0x144029867504b6 0x1c72091c46903aa 0x1a020ecc7290a76 0xb943ab42938a76) (w 0x11a458186a70e6e 0x11a40ea80510526 0x10ec2ba889703b2 0xa4e160846908ce)) (q (w 0x2bc29c89950e4d 0x2f4a172c729001a 0x107c2ba8641099a 0x1d9c310846f08e6) (w 0x3341728063023e 0xb042cd80e501ce 0x92c2ef83cc85cb 0xbc42ba85730c82))) (q (q (w 0xdac56f835f083e 0x14bc0818950872f 0x18841cb876f02be 0x47c2d487670c0e) (w 0xb941e784cf00c6 0x754028859b019a 0x96c12882c108d2 0x2f4c23942e584ae)) (q (w 0x1d9c310805d072f 0x2d3406d8909023e 0x176160815f0df6 0x16b433d8bbd0d05) (w 0x17422d83970c5a 0x814433405d8526 0x57c1cbcc2309be 0x1c1a02ec46900ba)))))) (q (q (q (q (q (w 0x176c5de83b387c6 0x1d42208caa7099e 0x1d9421dc6a307c6 0x2b7c18e8321083e) (w 0xe5c5e9876f06ba 0x18840af84cf08d2 0x10442d487670c0e 0x1742678aa700c6)) (q (w 0x95c149845b05ca 0x754028825104b6 0x11ba02ec12308d2 0x1fcc02e41238ef2) (w 0x19d423481d500a2 0x1cb202ec0fd0cfa 0x118c3e440fd860e 0xb9658f86728527))) (q (q (w 0x19f2183cb5d0ce5 0x25fa02ec05d0526 0x19d21cbca1b038a 0xb6e31685ad05b6) (w 0xb6c208c3ff1805 0x15f65f1867e899b 0x15f22c8c4610df5 0x164437e44cd899a)) (q (w 0x16461da89e88afb 0x13341da846717c2 0x1d7a266c3ff08d2 0x48a2cdc6a907c6) (w 0x133c2cd842505b6 0x1442668b0308c2 0xb6e12d846903aa 0x18b42d68bbd0ce9)))) (q (q (q (w 0x1b2405482a6899b 0x133400286cc854f 0xffc2348467054e 0x16237862d0b5a) (w 0x1a7439c80370d69 0xd642308be10afa 0x11a429a81d500a2 0x14d4237800507fe)) (q (w 0xa9a002c3ff08d2 0xffc31684cd0b5a 0xa9e1d98696806f 0x118426780370245) (w 0x11a40ea80511606 0xde1ff84690a6a 0x1a9a1accb4d0e39 0xed429d880917b6))) (q (q (w 0xf7a1d9c62d0b5a 0xb6e12d82db0f3e 0x11a4581845b154d 0x116c1dd86ce899b) (w 0x1ce21acc359185e 0x11a429a845b1686 0x1174230872c8777 0x11bc31685ad06b2)) (q (w 0x29bc45143598776 0x2740ee457d8d36 0x117434f86ff0d6e 0x16b41d984af0afa) (w 0x14426683590c5a 0xf4c0eec46903aa 0x1fcc33a435986b2 0x75402882db0767))))) (q (q (q (q (w 0x117459d42db88d2 0x15f6239846f17a6 0x168609184250b35 0x176e35483d50e71) (w 0x3a4145891f0449 0xf7c1da83d308ce 0x96c12884690afa 0x144266847306ca)) (q (w 0x96c16d846903aa 0x3a42d0841081d3 0x96c23481d500a2 0x1a0c21287f081d3) (w 0x11742308b0308de 0x754028825b01d2 0x9bc39440e988d2 0xd944918496844b))) (q (q (w 0x121c1128b1b09fe 0x267c124821d037e 0x180c145828d14ba 0x16b40af8c1504b6) (w 0x3a431682510c42 0x301a074c90905b6 0x95c12d80e908c2 0x11a40ea80510766)) (q (w 0x119c1da800481d3 0x11ba01bc3ff006e 0x57c15e853503ba 0x13341ac41dd88d2) (w 0xdc23481d500a2 0x1201bc4690572 0x2c0c0ee82b90b22 0xdc22e846117c2)))) (q (q (q (w 0x29cc23481d500a2 0x16074825104b6 0x14400282b900a5 0x16074846903aa) (w 0x133c01bc36b0edd 0x3a6234846f08e2 0x1cca002c2570009 0xa4c00241dd8f42)) (q (w 0x8962428702800b 0x9be39585c50acd 0x1602e80050cf9 0x43408983af0121) (w 0x14ec12f871880bb 0xa4e1698004821b 0x48a15cc01d1121 0xf8430642db9676))) (q (q (w 0x101c237807707ba 0x175c40e8621121e 0x1b42d28767066e 0x109409b87710cce) (w 0x36c3a1407781b6 0xd3422543378e12 0xebe06d868286b3 0x1c1c3af80350d81)) (q (w 0xf7e031881887a7 0x1046384818f0ea5 0x1c7a1efc32107bd 0x47403180a901b6) (w 0x2844561457d8242 0x168655586fe8b23 0x81c2efc4a31089 0x34437f460182b2)))))))) (q (q (q (q (q (q (q (w 0x1dc435b460f8d5e 0xf543994641918a 0x21ec39f46598d4a 0x1a5c1ea86fc8ccf) (w 0x19c41ea86808dfb 0x1aec43786b28e4f 0xaf4415472d8d6e 0x1d960e88b788e6f)) (q (w 0x304a3b0c1d50ec1 0x20403f477381ce 0x1de61758b9c80ff 0x6ea01ac1330069) (w 0x121428941bb82a2 0x1f2609988a08f43 0xcfa3e5c13f11d1 0xbac1bd433f858a))) (q (q (w 0x1fce578868686f7 0x6b2415c53f0d01 0x13243a2483d837e 0x21161498684907f) (w 0x218e338812f0ce5 0x2c92433c3211385 0x213c1714897839e 0x228612882ad166e)) (q (w 0x2a8a460c1711635 0x1a12462c1fb03fe 0x80c5c648c7885e 0x11ba474c2570cee) (w 0xaf43fc491f884a 0xb8c02386468ff3 0x1ae2323c8c502e2 0x2a9435c48c5825e)))) (q (q (q (w 0xf4e1e9874a9247 0x1f6c13f893d1429 0x95c46049438baa 0x33e067827e9293) (w 0x211433b4967853a 0x2616023889c908b 0x2e824cac7371545 0x2b9c177499f8b5a)) (q (w 0x16ec00181629387 0x8a40bd85af0422 0x243c14081df036e 0x171c001c18f0f56) (w 0x36c2d285a90bae 0x5ee36286d482c7 0x19d2108c20d121d 0x2b840f2422990c6))) (q (q (w 0x2b7c3ee8af08b5f 0x1b422ddc0d3084e 0x2bc2362cb5f16a2 0x58c5de47ab81a6) (w 0x95c45047dd80c6 0x22860b18b5290c7 0x174620d85d10d95 0x1a5e37c81410d2d)) (q (w 0x1f3621287cd0141 0x57a4f4c36b1561 0xac415a804503c6 0x8740d08b37051e) (w 0x634148878883c7 0x1b2a147c28f0516 0xe1c28b47899542 0x4fc09c86aa93e3))))) (q (q (q (q (w 0x4e4366413f8f12 0xa5450e47898e16 0x284e4a185e09423 0x32a2fdc5fb1561) (w 0x8dc51840cb829a 0x28c60a78b10829b 0x297604280870a31 0x1b32537c1410ce1)) (q (w 0x112a539c6d515e2 0x17a416c4a838cc2 0x9dc0d68a909543 0x14a44f84aa3910a) (w 0x22ee3d188ba954b 0x2a9e10f838f0a31 0x1fbe3cb81f30fdd 0x1bea555c1f309e1))) (q (q (w 0x259e36686b312ce 0x145256bc09b0d45 0xb5a445c89b1116 0xa7418c45898b12) (w 0x17ec5784ae1981e 0x1cac57887428bf7 0x199c39e4ae78ea6 0x2c3e58a84fe8ccf)) (q (w 0x24b258fc06710b9 0x1c4c385871b0992 0x24b638a86b10e1e 0x1d9c2f0883105b1) (w 0x4c43394b2f96a6 0x2d3629e87509687 0x18545aec0db080d 0xdec1ac4b798ee2)))) (q (q (q (w 0x2e1e1bd844a970b 0x1a845aa8a050da5 0x2c32502c6ed0e8a 0x1f6c3438321122a) (w 0x1a0c50281230c42 0x1a845b386d2961b 0x26c5ab43b38766 0x2d5c036874496cf)) (q (w 0x1e263c4872080db 0x2e363a281390e25 0x17ea5c9c1390e1d 0x2d3437745fb81b6) (w 0xa5c424826e969b 0x1f8c43d4b978e16 0x2d543698297122a 0x1c443a3873b0e8a))) (q (q (w 0x2e8630c8aa0973b 0x1b525c9cb930da1 0x1f6c5784b8d971a 0x198c43d87a8974f) (w 0x2d7c3ef4bcf8fb6 0x4c435b4be38642 0x4bc3654be58da2 0x1a425ffc6b10d32)) (q (w 0xa743ef4c03826a 0x5043514c0b81a6 0x132413d4c118e26 0xc844d6871510f6) (w 0x1f6c31685eb15e2 0x188c33286210cde 0xa5c3334c1388de 0x25943354c158e1e)))))) (q (q (q (q (q (w 0x1cfc60a836b12cb 0x1cac3c48b96983b 0x304c4d68712972f 0x308e237862d0bd6) (w 0x1b5c1b5896510f5 0x28a24b2c2970272 0x259438a86cb06d6 0x30746118b8d0642)) (q (w 0x2ebc36b496588d2 0x9ec5784a298e7e 0x9ee33787db0642 0x1daa5c6c18f17c5) (w 0x24ea5f1cb770136 0xbac2254c2381ee 0x149c4854c2585d2 0x29be53786849857))) (q (q (w 0x203c616c98b0d19 0x25041e1867d052e 0x2bc2617cb85083e 0x90c0014c338c2a) (w 0x12141a98a828007 0x3dc28b4a839332 0x19b41d083ad0b1a 0x131c1a985670896)) (q (w 0x175461140f7883e 0x26bc336c5e10bc6 0x36c07b84ff03da 0xa5c20f8b850cea) (w 0x118c1e1845508c6 0x3de341867d08aa 0x2bc2321c34d0c85 0x36c3a28ba19742)))) (q (q (q (w 0x190c5c38b0e9847 0xa4c33b820302e2 0x9e4369880b170f 0x263e240898e986b) (w 0xd664a0893106b1 0x3dc2318455186a 0x19dc02d88169263 0x16b45de87a5101e)) (q (w 0x1c843a28af10c36 0x2e1c33c481781b6 0x107c40b868d0a7a 0x2654407481784f2) (w 0x19e414988e8932b 0x265434687370a7a 0x113c3008817025a 0x3dc22a893106b2))) (q (q (w 0x1a3c34184551506 0x205e2318b9681ef 0x202c5a68bcf175d 0x152c2a6890091d3) (w 0x1b6c264836b1203 0x2082498c6d50dae 0x2ff409c898b0c46 0x118c5ce89651262)) (q (w 0x205e20f8297102e 0x1324231890112c9 0x1c5438c871306d6 0x107c40b870b0e22) (w 0x20dc2a68952902f 0x1d0439e8c1d0cd2 0x1cec38f873f182a 0x3dc20f8455102e))))) (q (q (q (q (w 0x23ac332898c8a9b 0x2f4c16d84cf0c46 0x19dc323812d028a 0x1c9439487f50526) (w 0x220240bc7210b8a 0x18843228471146a 0xdac264829104f6 0x203c3d48b4d11d2)) (q (w 0x4b40a280e89043 0x1f6c33b86210c8e 0x9e43a38a290526 0x2454498846c8c8f) (w 0x198c33587db0f9e 0x15242a589cc91d3 0x1a141b588e90ac2 0xc8441086470992))) (q (q (w 0x261a2a4c279102e 0x254c440817f0606 0x21ec41b82990536 0x24542fd88e90c2e) (w 0x1d2c36d875706d6 0x9e440b83210a92 0x115422784630d0e 0x1a0c2a680f7083e)) (q (w 0x152e1c782228a93 0x15242a6c4551505 0xb5e0f982d68a93 0x1832185c30b130d) (w 0x1f3c201847106d2 0x26b42f085e90fb6 0x132c1908c130732 0x257a1b4c5670aca)))) (q (q (q (w 0x1f3c2018471072a 0xda4331866b0fb6 0xc2a1b4c3211826 0x2204236895302fe) (w 0x9ec1b586210c8a 0x1c5438987110992 0xa5c14c829b0e16 0x1634039827e82ff)) (q (w 0x186c2d2877106d2 0x28a406d8bfd0272 0x1ce38a85050dae 0x36c09c866d05b1) (w 0x26da14cc7130daa 0x2ac4258895305e2 0x19a4301866f106e 0x21ec264836b0cc6))) (q (q (w 0xa64039829b8642 0x5fc2318b9d172e 0x107c1da84551506 0x1ce2a4854701ee) (w 0x2bc20bfc0810c3d 0x2bc214cc4c91222 0x2eaa185c87b0fc6 0xe662d283698bae)) (q (w 0x132e2ad84890a25 0x1a6c373809b00ed 0x1de39086cd0e46 0x1324437878d0eb9) (w 0x17ee36b86d30daa 0x12042c682110a29 0xc8457886390c36 0x26c036421181b6))))))) (q (q (q (q (q (q (w 0x1a8c377836b026e 0x17ec108874f0e8a 0x14142ad826d00ee 0x1634121890e80db) (w 0x2bc44fa86f10c36 0x18c06d83210532 0x4dc04d878480ef 0x1de03b86868487)) (q (w 0x1f6c3d28b4b0805 0xdf431686210b5a 0x2b445e983cd08e2 0xecc02d8067140a) (w 0x122c0fd804703d2 0x22433b815f0912 0x156c036826504da 0x9ac13c83b504b6))) (q (q (w 0x17ee56586d680db 0x17ec30fc0db0fe5 0x188c3ed86650ac2 0x1a145e984710c42) (w 0x1dc33b4639825a 0x19d40af87f904b6 0x146c293867f0c72 0x11542278a8300da)) (q (w 0x1cc07b841f04d6 0x152a036c4630a92 0x96c289851504ca 0x1b6036868280e7) (w 0x1de09c88ef1229 0x1da036c06d0d1d 0x4c460140f78642 0x15264b28b9c8273)))) (q (q (q (w 0x23622a5c83f0e8d 0x1c2c366878917fa 0x1b5231cc7210e3e 0x1324437464792c2) (w 0x19ae3d286748cd3 0x19b638f836b0e7d 0x7f40af8253185d 0x18e42a48ba31052)) (q (w 0x118c1e283cf083e 0x30941fe805107f6 0x1d7603683a708ea 0x51413187f91005) (w 0x98c541875c84c7 0x309422783fd00a2 0x1d7603683a708ea 0x18e23c6c5530a25))) (q (q (w 0x28a43a745498a92 0x1fce19088b48c73 0x1b5c378813716cd 0xa6a09bc6a50e9e) (w 0x187c36a85fb04f6 0xdac23686210fb6 0x1a0c12d8685026e 0xfec4a085490cfe)) (q (w 0x1d741f8841f079e 0x4de036847508c6 0x9ee39d8bbd0da5 0x1b423a8a83026d) (w 0x1eac5a6406d8d1e 0x4de3ed82df181e 0x203a2a4cc110e89 0x1ea46078b4d0b76))))) (q (q (q (q (w 0x1d7614a87de8c3f 0x1ae45aa818f01a6 0x16ec38a47ab8e8a 0x1aca3efc7130d62) (w 0x200e390871f1736 0x214240bc53d0d4d 0x3b409b8821852a 0xa546114137981e)) (q (w 0x20fe38886b90da6 0x1aec3a88a110d45 0x3a431087db15e2 0x1ae409886d290a3) (w 0x191a09fc13f0e22 0x20fc390464796ba 0x7f45ca8b52907f 0x974550815f0b16))) (q (q (w 0x1a6c028825302e2 0x1b343fa8295143a 0x118c38587290d66 0xa545d048d988aa) (w 0x2d7c35586cb0daa 0x5c44bd8b0e91d3 0x186c33b83650bd6 0xc8457887dd00ee)) (q (w 0x2d7c13c85050d0e 0x4dc33e824108c6 0x107c41f88d911d2 0xb6209bc46308aa) (w 0x93c28688d99426 0x2ac12e81711182 0xa5450e869b00a2 0x1c2c39486b30fea)))) (q (q (q (w 0x23a62318b5f08aa 0x2e0c3dc8b730ae1 0x23040af824f0a1a 0x94c055825d02e2) (w 0x1f7a475c45500a2 0x23a430f88eb10a2 0x1b420f8137107e 0x4de2318b5f08aa)) (q (w 0xdf4316899f0799 0x1f7e06d88c908de 0x14447584a11059 0x25ac17b87df099e) (w 0x107c39086cd0fea 0x125a267c46308aa 0xf340b8824f0a22 0x1f7404a867705ee))) (q (q (w 0x1b4c4b5853d16ae 0x107c3a5880f0e8a 0xf8c582483f8a0a 0x1440c78693096e) (w 0x18fc41684810cee 0x25ac19082f70942 0x107c36d86d51016 0x21ca428c46308aa)) (q (w 0x10dc4b5863f126a 0x2bc403b861706ca 0x107c0768b4d0642 0x1f7421d407781b6) (w 0x1f7c416867700a2 0x115428282f70942 0x107c42880770482 0x1de22a8463107e)))))) (q (q (q (q (q (w 0x289416e858512c5 0x18b431085eb0c06 0x1b5c190836b15be 0x118c1da86cb0daa) (w 0x2d341b580f68877 0xc8a07bc7a901da 0x2454030839500ea 0x1f6c4cd87a516ba)) (q (w 0x18b4310836b0b5a 0x3dc47580e90ede 0x1dc21d80db0fbe 0x107c4b582ff05ee) (w 0x115423184cf107e 0x11541e1806d026e 0x25e203bc68308c6 0x260422640f789a2))) (q (q (w 0xc8e4cc848506a6 0x2eec407443b80da 0x264c3bd818502be 0x266424282f709b2) (w 0x115421d896b00da 0x278a2c2c07700da 0x11a421d485185d2 0x264c54485148877)) (q (w 0xbbc4cc84850ad2 0x161421d8449088e 0x1f7a03bc06d00ee 0xf2c055899b006e) (w 0xde06d8469012a 0x19f22c2c30d0ef5 0x12943f247df94de 0x25aa439c5230ab6)))) (q (q (q (w 0xa5446c48c9894a 0x1cec38886b916be 0x5fc3e148d9827e 0x132c1e648e98792) (w 0x200c323870e8997 0x18842f587db05b2 0xa445e984710c5a 0x132c1be83a114b6)) (q (w 0x156c20f849f11b2 0x4fc13c88e90a46 0x1b4a401c46308aa 0x1d1439d87210422) (w 0x156c46488028423 0x200e03680770a46 0x200c46484550645 0x1b403b85230ab6))) (q (q (w 0x200e0c7864a80ef 0xb7a32ec65d0c85 0x36c4f948c98c3e 0x2c5427e48d98c8e) (w 0x2041e68489091e 0x198455282310446 0x11541018643089a 0x1fd4614880a91df)) (q (w 0x24064078b4d181e 0x14a4295865d0899 0x19dc48082de8cbb 0x9e4231845511de) (w 0x231c0288b0c91df 0x190c27d867f0406 0xe84226834d06a6 0x118c03b841f11de))))) (q (q (q (q (w 0x1b4191845500da 0x4cc30f48ef88aa 0x203c60787f51016 0x118c191890185be) (w 0x23be477806d08aa 0xdf43ed8647099d 0x281409185170c42 0x4b40a2852b0462)) (q (w 0xcfc1718aaf02be 0x118c22a841f0406 0x1b403b88ef0582 0x15a428b412384f2) (w 0x5dc04088b11223 0xf3424a80230162 0x14423184a105ee 0x2362498c96b08aa))) (q (q (w 0x243c06d80630006 0x172c2c68b4d1016 0xdf43fa86470c36 0x107c09186771262) (w 0x118c03b806d0a0a 0x3a2001c68311de 0x1fec3f541238766 0x1f6c3108123028a)) (q (w 0x1fd44058321122a 0x18823f5c80f169a 0x2f4c484867f155a 0x4b450280e9169a) (w 0x1fac33b8051111e 0xc34182c1047e 0x23bc2318455083e 0x3da001c06d00ee)))) (q (q (q (w 0x22207bc4d1169e 0x9e44cc84850ad2 0x2c3a001c00300da 0x1f540af8add15aa) (w 0x80c128825702e2 0x842044c45510a2 0x22433b865d0526 0x1b42318279083e)) (q (w 0x2d7c13f408988aa 0x1346149873a8423 0x115403683230111 0x19763d188148113) (w 0x1f6c5398b5300b6 0x3a431686210b5a 0x2d7c11f83b30d0a 0x10223f5c45508c6))) (q (q (w 0x18843ed89430afe 0x15ac342805301d2 0x118c5af87eb0522 0x964341841f08aa) (w 0x18c09788a08aff 0x1c8435c86d30d42 0x14400287450e76 0xb4c282857f0cee)) (q (w 0x4be22a824108c6 0x15fe33b80050d09 0x1b40448323025d 0x226001845500ee) (w 0x80c128833f02bd 0x4b44ca412f84ae 0xb4c0028721107e 0x19dc12b846308aa)))))))))) (q (q (q (q (w 0x1dc0448003025e 0x3dc4b5433f80da 0xcfc26840f78582 0x1b4097867701ee) (w 0x224001845500ee 0xe244b4896281ef 0xc8455880df01ba 0x4be1b586d514e6)) (q (w 0x4bc01b82f70799 0x18e41be896b05fe 0x188430187db0c8e 0xecc267883f0246) (w 0x964231841f076a 0x1dc04484550006 0x252201bc06d01ee 0xb4c01b857f090a))) (q (q (w 0x115407b80770006 0x23a41e640038d06 0x129424482ef0742 0x1cc3ea8ac106a6) (w 0xc291855b1136 0xe036827900ee 0x1c4201bc3e90fc9 0x23b438540738f56)) (q (w 0x7b426b849480ef 0x2e8c18b830f0c7e 0x63c19083fb12d6 0x22633b8b4d0fea) (w 0x15ea07bc79b0e29 0x5c2fe80df01ba 0x1f6c3b1896315e2 0x22cc23686210c06)))) (q (q (q (w 0x1fd43d4832106d6 0x2fd433b4017969a 0x1a6c0a0882d08de 0xb7a06fc70b0e4a) (w 0x48e5fb8677105a 0x4fc0368323026d 0x1a0c231800308ea 0xcfe4168676826f)) (q (w 0x1d1440782410fba 0x2bec1f4c6d30e42 0x1c4436986a1026a 0x3b2244c3170a0a) (w 0x6040af821505ba 0x15a40e58517092a 0xfec5d184fb03da 0x4bc5de833e899f))) (q (q (w 0x133c00b80df0c72 0x17ac18b82ff076a 0x1f6c301862d0b5a 0xf3c2e8846f0c42) (w 0x25ac224877d0912 0x11d423183c1026e 0x107c0368003078a 0x1b409b896b15f6)) (w 0xdf8006 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,73450397984372782437875771),(2,100611824025647),(11,2765619114574138874201989577590081304889196603),(26,4612122900030191558685),(27,1139534415615697111),(28,309519165923789298674753200160),(29,123624987840968476690931730),(35,96768768655499),(38,65893947393870761792094364),(40,15033811097),(41,711654513232846881),(44,15938549891768062181424),(46,465519862336850895076083253388),(52,113261375897743),(53,1099011912359174291),(54,76171292748756839694975035),(57,318541518243955762372604826296927750938671),(59,7600923335265207566369),(60,8117414157133615882380),(63,103366643605651),(68,23112760260770606304976557785800292893009390559291),(73,116560246309013),(79,136353804419100),(80,14020088509750865256508),(81,9187577560622870315190),(84,7600896314764337471503),(97,9335151511563211907253),(101,4543794599349214674518097890803848),(103,11584825526706189361181),(111,5030639287365902242464101028290619),(112,222853085496267777941774155791),(116,871584749913088801011032358944),(117,8264857502583775559738),(118,136352328237120),(122,981886983952629915),(123,8855301932278463569979),(126,136354073329754),(130,133605830926517),(134,864791745111187520),(135,41875144472763757057525538908229812372),(141,104575478007447634317598735),(145,337598660019504270323336470830645911232544),(155,5030639287365902242464101028823099),(156,702645109115854879),(159,1008911880251736097),(161,1932097572630560800),(166,139102986346675),(171,222104838832168),(177,5821333838919109726230351664373774),(189,747786512751789650465547075598),(191,12483715223),(212,8707921672960839467182),(213,133606434906293),(221,13578425000094364835885),(236,136353804828750),(238,136355549724784),(241,9335146978823103701131),(248,157784281153568),(260,7896044218846057586715),(264,94906506713487256108621874),(269,842273747645841542),(274,1094499516503900218),(275,8929061901822569136274),(276,86871888822305),(278,7707625170669437038695704552898632),(281,123157516910679),(282,8265123215508995563547),(287,9335147007963584495797),(289,279803768724178321057532600345),(305,106114617417881),(311,940910601039015841510602686524),(317,5801323809674264364125649811922976),(327,463043377573595008880301309966),(329,106115153797167),(332,309520072839559989372977274906),(333,309519165923789313520307920956),(339,9150422813660022513722),(348,8965959893569615552647),(357,1135012671898730652),(358,7121253956603356643485),(359,65893393987040002270527634),(360,76169411027718040785748122),(363,1441214007528095791),(365,106394770402113081544810528),(367,136354073067610),(370,119857237205085),(371,220457719136328),(387,85772108308513),(389,309519165923766794971609792538),(393,132505715417264),(396,138555109589116),(401,5132051339615622351192120289247388),(403,9335174030107950293146),(411,9298140900131283918875),(414,7707625169460437423097580949741640),(415,127556637876270),(416,37480722275694266527842348),(420,129207784546474),(428,5111783787710920992409330395070680),(436,1032515439619671655611281924127),(440,132506252378321),(441,104576031414278396255133725),(444,131956429430990),(445,123159598211278),(447,856689267197407851383156326406),(449,842273747646120104),(452,12322934001327489499150),(454,76171182131347188388020378),(459,133606435012781),(460,710651029405472784137509625887),(463,119861331779735),(465,133605831123122),(468,133605831155925),(471,119850727104539),(473,123155906756641),(477,1134992874514653270),(481,123158188507169),(489,5111781306086415285293226949607455),(493,1851561),(495,2292177233700854658721241505202207),(500,2765610947465390915557152916158509729196761120),(505,1121529914053107925),(506,136903761952921),(507,136904298930380),(509,14832836817),(514,240188176272891670371462545434),(519,8855301930079440609313),(520,9298212957725321977899),(525,864774697848676383),(533,842270998598623371),(534,9335156016812308390054),(535,86871888371745),(537,139103053766856),(538,121510733349021),(539,3481963),(540,616566981956874076480680198176),(541,4929207432307015324259963970003003),(551,1135030266232520860),(552,279807093454708262015361998880),(589,13577348635934797078569),(599,6040436766),(609,1139547611231772854),(613,75264635376612107523604630),(614,1116976276981891161),(617,1085497818096672980),(621,1058458625931436205),(628,136351925583930),(630,1094477525802123432),(641,1085497268139327657),(654,4612231018310374096936),(655,111234162421339913628229664),(663,1139543211641364653),(665,9150688575525389566132),(666,1135030266030686301),(674,1819520227806462006),(676,8634085138375918829601),(677,8855491120847081283680),(678,76171292811808883947004110),(679,7708187196958688130282974519984208),(699,213856219643910),(700,37783101309053563100954672),(702,5801308950768048777592174132060182),(704,222652312666118),(705,224851335921670),(706,1094503917638262985),(707,3449143),(708,202864257892400),(709,3514655),(710,3547451),(711,309519165923766794971811274812),(712,9335151511563211866289),(713,3350805),(715,3449113),(716,3547417),(717,9298275989428407902297),(719,279803768429039432424491483185),(720,8265123232005697019962),(721,3023135),(725,136354475982944),(726,3547423),(727,8633913992795529773222),(728,8892389117547769364656),(729,220455571390504),(730,216059672625224),(731,1801505829296980022),(732,846779546028261515),(733,279806791223248854758038175773),(734,3186987),(736,3350827),(737,794777152295140920940162179086),(738,8855491110951476633678),(739,3481903),(741,3547439),(742,3350833),(743,138555110105300),(744,864778000075071521),(746,3383611),(747,3416379),(749,9298122867041077305433),(750,3350845),(751,9298244509314483323049),(757,3547457),(758,3187015),(759,3099395317538511470598),(760,218258695880776),(761,222656742391880),(762,1121531013698519208),(763,103915929821352),(764,224306009833544),(765,8855491084563197567006),(768,1135039612953567401),(769,3383631),(771,3481935),(772,3514703),(774,34457559077345613054541842),(775,8043618171433854951451),(777,2842945),(778,2842911),(780,3514715),(783,41210936227060913407693608500800741408),(788,29319698112943136233275424),(789,1441187618846146589),(794,2974017),(795,32644945066125572801159182),(799,132506319511753),(800,86446239585456102966550550),(801,132505983885488),(804,139104060407989),(805,32342381650910976496230442),(806,12684984487),(809,36272091640008665385730100),(810,8633923006042299809964),(811,539798683541831705747122258066),(812,8855401009271242760281),(813,3449209),(814,869295345477476494),(815,1562766664964194318),(816,133605831188693),(818,3416445),(819,940906974040123966614305194044),(820,896306371543924372040243961903),(821,10552249228934726811662),(822,8855419053355559501905),(823,3383659),(843,7084387477404552478753),(863,113261375897615),(866,981871590654828571),(880,9150422825756194070571),(884,16644751542),(889,16241836119),(894,7896044216647773003834),(907,1982678),(915,117657945514073),(918,7342811698354348181614135569932316),(922,16644980950),(923,1085473624679514269),(938,626471413319574997075018350763),(941,8966176069101918019737),(942,227808473021317092718367973402),(944,131954280636463),(946,138554573168781),(947,3383583),(948,2629919),(949,1445673074652561430),(950,131955691233486),(951,9150666047626010296409),(952,10551947470165694996502),(953,102815948316811),(954,157784281055264),(955,29319845736439718850330655),(956,1121528813467541680),(957,133606435258566),(958,119311441690777),(959,3383599),(960,12986944725439260139551),(961,1491031),(962,279803768724178316658479456278),(963,100617260703894),(964,8265069192108837552161),(965,1117024664151457990),(966,9187573051525080752338),(967,4868362680282907021925142939369612),(968,1058448728514674830),(969,1761310),(970,309519165923712734181814820878),(971,1441214007527989280),(972,8855419025868775497821),(974,96722109052197495596605472),(975,2031703),(976,134156727967954),(977,106114953126063),(978,10551947470165694996494),(979,86441775180659589822799886),(980,136355549462640),(982,1008923974476701785),(983,226503757791264),(984,1094477525801844870),(985,1085497268139057325),(986,10551974489564368805902),(987,9003105606937009897652),(988,139104596893867),(989,2398346977998832664602),(990,37782510824073876090470431),(991,1139543212648169673),(992,127558516924591),(993,1139547611231568050),(994,1445673074652528654),(995,19647258394216945615552526),(996,3579078226246335963158),(997,563003285641371677),(998,37783211944481459865616416),(999,3514721),(1000,2892097),(1001,309514329630138468605683433504),(1003,3121473),(1004,102814874558598),(1005,3383643),(1006,2312459641490674747247342876098591),(1007,123158188458017),(1008,1292566082363932698),(1009,3121499),(1010,139103322218696),(1011,9298240007366338158752),(1012,1139531664957218976),(1014,100617126535338),(1015,4169256920475211399182),(1016,138555109851260),(1017,109412398870107956041179215),(1018,136353267761230),(1019,117660630564928),(1020,869290946961080477),(1021,1139516820342284448),(1022,138552827887740),(1023,100617260753046),(1024,213310893555784),(1025,264948790484262719457119920175),(1026,9334921794992907550880),(1027,136353804664890),(1028,136353804435486),(1029,136351656951838),(1030,103366643826827),(1031,136354475720800),(1032,133606502391978),(1033,19647258394225192422604814),(1034,100617126535310),(1035,136349642842136),(1036,34155733468823776722681870),(1037,1116976276310319127),(1038,3416411),(1039,133606435078322),(1040,1855518784564232221),(1041,1139547611231748312),(1042,2744607),(1043,119861130215514),(1044,132504440135849),(1045,1753203),(1046,127556637876399),(1047,100617059385486),(1048,1134992872366907451),(1049,9298212941231439749181),(1050,2398292919958622093326),(1051,3481969),(1052,1630427866926506026),(1053,129206173802669),(1054,1053939631262097546),(1056,136351657074840),(1057,8929070911221921120426),(1058,123158255820974),(1059,6936818045460759527558),(1060,209461327659040),(1061,3121515),(1062,12550840474),(1063,98967926169768),(1064,1008927827197239452),(1065,12081045676),(1066,842272098110193806),(1067,8633918497494601515146),(1068,136355885326525),(1069,1918659564040838266886),(1070,8633913992245169733770),(1071,6862977020473640075402),(1072,103916399558813),(1073,9335146982121907085472),(1074,129207784136843),(1075,124826203070194478018682959),(1076,129207784038539),(1077,96218408665131),(1078,103915594293390),(1079,109411771653779054783848495),(1080,3416427),(1081,9335174031210012451032),(1082,1139544860908855483),(1083,837769598330101899),(1084,131953072807985),(1085,14020088508102268911676),(1086,9298276039463032750258),(1087,116008879734918),(1088,13577366650333239574576),(1089,7084401006900703273116),(1090,136352328163480),(1091,71333707672649395509747776),(1092,5050854819189338533401534304747552),(1093,616567893005251421378190950552),(1094,9335151511563212128460),(1095,74960522106096258303393944),(1096,1094477526070509718),(1097,1094477526070542490),(1098,869297544030929050),(1099,76171182140359338062487722),(1100,792729753094414482),(1101,136905573990569),(1102,118209782145162),(1103,1135043461982658740),(1105,10551929440923711389721),(1106,1094498968359362743),(1107,139104597278893),(1108,130304812941480),(1109,1441220604597633053),(1110,1508723469435748366),(1111,9298244509318241820880),(1112,132506990420137),(1114,13356005721448725102666),(1115,136905372598448),(1116,1121531013698560172),(1117,7121253956603356496011),(1118,810744151671103634),(1119,8892375597952793968813),(1120,9150666048727602815144),(1121,29319698112917294823981070),(1122,8264843959342521901081),(1123,123155906789409),(1124,41210936227060914735976311132327993376),(1125,1099011914909311159),(1126,136902151143596),(1127,29319698112917294823981078),(1128,13577312604388730871887),(1129,76171071410338254386724999),(1130,132506319249577),(1131,1017931177355690127),(1133,8670987639222433071242),(1134,106115154477228),(1135,1044959370579132584),(1136,1585381974309830688),(1137,9298253519816232632522),(1138,73450914529229594131062918),(1139,837765199746654355),(1141,76473708770192520514035865),(1144,136901480054956),(1145,1017914133046411399),(1146,9298212975316300472413),(1147,16711958697),(1148,15168102569),(1149,1121529913046130869),(1150,65894353303314524758671559),(1151,1950145502217715726),(1152,41210936227060914736084411822338441275),(1153,8966176093292985958600),(1154,1044959372726878408),(1155,124258706972807),(1156,113260301246479),(1157,136905574195416),(1158,1139547611231781084),(1160,9335147006313444819122),(1161,1121529911972389045),(1162,12765561280205473407007),(1163,76171477315273469722001586),(1164,9298276039463033012434),(1165,134156727763125),(1166,8707921672962785788108),(1167,12987070831177367224352),(1168,136905372827856),(1169,9150593952648576835612),(1170,7600923336362504347663),(1171,23879015370781403396653070),(1172,846779546229530781),(1173,1842040971433844776),(1174,5111761502069282085085689812615227),(1175,1117024664151457863),(1177,104576695564619044209549341),(1179,29319845736440270149992480),(1180,9003105606939157643476),(1181,1032515441575152628765896966170),(1182,134156726722611),(1183,614091708813482203124509900950),(1184,9298280541963685699792),(1186,132506788987052),(1187,16711688364),(1189,1139544860908806301),(1190,1657421977235554384),(1191,1878069771875745852),(1192,1085473625619144864),(1193,111225787599529900205940815),(1194,12684984488),(1195,76473745650166570851860680),(1196,4169432579004432777248),(1197,12765709898993713274909),(1198,544757697290793403921059741836),(1203,777488611213829415970521333810),(1205,139103053611165),(1206,279806791223248859707182989344),(1207,1441205211435073561),(1208,14020088509751939129436),(1209,1139516820409286813),(1210,100617394946201),(1211,136904366022857),(1212,132506990485680),(1213,175933739245600),(1214,9298276039463636992210),(1215,133606502392010),(1216,1139544311555875029),(1217,1139544311555596466),(1218,7932924207195684651159),(1220,1445708812874612768),(1221,37783396411922745173442592),(1223,9298276039462697451619),(1224,134702188298408),(1225,15168250022),(1227,1139516821147566234),(1228,8966180598542350631118),(1229,29319845686869884500394006),(1230,846779546028187787),(1232,9334894773395344654475),(1233,139100906021032),(1234,9150679567226556227782),(1235,136903762043084),(1236,136904365957321),(1237,1044959372928270542),(1238,1441220604597854240),(1239,11806479192865622065184),(1240,1139539913106481325),(1241,1139547609687875765),(1242,17531343052985563827470346),(1244,842273746773524627),(1245,842273747780214938),(1246,1139540462862180509),(1247,1139539913106366621),(1248,1139547611097555113),(1249,9298244509317771985100),(1250,136901479989416),(1251,1589821252104175642),(1252,9335174031209408135340),(1253,4612208486566060326944),(1255,616566981956874076480680189984),(1256,10551785325185745502233),(1257,2974049),(1258,1094478076094898330),(1259,1121529911972421813),(1260,1058456975657246874),(1261,1139544862318100653),(1262,76473745663681218024734920),(1263,1058462474557808840),(1264,179775788908616),(1266,1842034374364004401),(1267,15975290227836303171606),(1268,100949475383920686996774982),(1269,517249969341432040698140380590894528208968),(1270,1121529913046376658),(1271,1121529913046393045),(1272,1099011914171326642),(1275,1099011913835520147),(1276,1121530462130765977),(1277,127556637876359),(1278,127557241856135),(1279,1117024664151597254),(1280,66498447071048940483936394),(1281,8965964399367460831366),(1282,2609492117454485580598184480279985158177120288),(1283,1139544311153000629),(1284,2974031),(1285,2535566147130843000300927109513230),(1286,139104932995265),(1287,6715367030839668039826),(1290,12765561280206010277917),(1291,9150679567226556186822),(1292,96768768458887),(1293,133606435012778),(1294,4464548965583463874585),(1295,1441220604597805088),(1296,1824007878944710662),(1297,123709890822301),(1298,1441187618846318624),(1299,1819489987075645487),(1301,133606435135701),(1302,1085463729074946190),(1303,981904030141407378),(1304,37222846517228019213326998165016215700),(1305,98967791960231),(1307,127558516859049),(1308,8670987648019868237962),(1309,1094478076094660755),(1310,139102986313901),(1311,1121529913046163637),(1312,96768768688297),(1313,103366643761299),(1314,1085497266528559277),(1315,10551947455322220896270),(1316,1589876225604976672),(1317,1008921229322182856),(1318,9298023808193931911324),(1319,8966135548799832473746),(1320,130304208887976),(1321,1085495065357689003),(1322,1017922379652120710),(1323,8338896705749735817350),(1324,119310502117542),(1325,76473561110659443088392348),(1326,133605830647955),(1327,17531121683048928624328710),(1328,15167774855),(1329,1135009371148263485),(1330,32342344752912628957028366),(1331,1139531665762648237),(1332,1992428525387411177478),(1333,1121528814205796553),(1334,1914091971288039472),(1335,123155503390753),(1336,1562793056464879630),(1337,856725236946700783730016108570),(1338,19647073926776208520060942),(1339,132505715417257),(1340,1085496717980573866),(1341,842272098110234792),(1342,846779546095444138),(1343,846779546095444141),(1344,6936818043812968784040),(1346,824256600088977543),(1347,102816283992218),(1348,136352328212647),(1349,1017931177355690118),(1350,133606434980006),(1351,133606435258534),(1352,12550840490),(1353,11745444009),(1354,102816082657450),(1355,76473487157030168680571050),(1356,995415378779332754),(1357,1139539913509134509),(1358,1139539913509036205),(1359,76472675504789026187223188),(1360,235299850911776),(1361,614088988730388065260259180682),(1362,1139544310817661106),(1363,1094498968694874259),(1364,1085495068646342832),(1365,13577312604388730609711),(1368,12322906976431257542726),(1369,12322906976431257542670),(1370,104576031436796394391986205),(1371,968374537145409671),(1372,102815881298074),(1373,128648968003659),(1374,12953510060),(1375,12081045675),(1376,1139547611231781052),(1377,9335151511563211866284),(1378,71032730812578761746538634),(1379,869293695874416782),(1380,1080994218401956011),(1382,995413179554291858),(1383,123709286932626),(1384,96768768532615),(1385,1085466478122492072),(1387,8633760831917237985303),(1388,130304678682797),(1389,1085496717980590253),(1390,130303873360038),(1391,12987016787981905813536),(1392,9298276005923229507643),(1393,70729023428980979902259366),(1394,128655344132265),(1395,856730678146176996341057290266),(1396,136905372827824),(1397,67706967188405183243845784),(1398,8043492043707663343646),(1399,8265136729060818509976),(1400,12765628834750780792858),(1401,1139544860908757149),(1402,16108036313),(1403,13355929156955920621615),(1404,9298140884736309698590),(1405,133606435135689),(1406,136904365695145),(1407,65894353330339971014918343),(1408,4612208486566060097565),(1409,1117015867252736089),(1411,9298212923638247186507),(1412,7896134288640320413774),(1413,7932924208295196156042),(1416,66498447197157976790245524),(1417,12987016787981637378080),(1418,8744810635517526139046),(1419,16711606444),(1420,13356005721448725102634),(1421,1117024664151195814),(1422,139101174472887),(1423,579418204928245138680099979398),(1424,12765628834200420605963),(1425,1103480874954039442),(1426,9298240006267967209642),(1427,12765628834200420999194),(1428,13355924648408021327914),(1429,8043492070650799120522),(1430,842259452384067718),(1431,623987672012677573250080038926),(1432,1139541010403442861),(1433,15089576277628300705802),(1434,6899906535768945041562),(1435,1094478076094898346),(1436,264946977058585738679398146062),(1437,138553095626845),(1438,5132063720527541468421330579054744),(1439,127557778587783),(1440,15680241428791619756111),(1441,85766269313055),(1442,851276548451647627),(1443,8670987630975357599883),(1444,9298240006267967250602),(1446,136355146809450),(1448,981870484633411611),(1449,86446239585456102966550542),(1450,8265123242997524987979),(1451,264946977058585753522872246294),(1452,1139516821147631786),(1453,1139544861982597307),(1454,12765561280206010277919),(1455,711654509138894875),(1456,6862891406993494630427),(1457,7896044219949998620695),(1458,827014676003959742973000204302),(1459,2170445636063934492872013892542489),(1460,133055940337760),(1461,2031731),(1462,12322780866295170981919),(1463,1139544311555645621),(1464,8966176069101918019757),(1466,11806425149670160719904),(1467,1441187618913247257),(1468,27808651527885493341773846),(1469,8265069139324829949967),(1470,10588994098295986184221),(1471,6936818045462236225706),(1472,1099011913835569335),(1473,130304410247341),(1474,9298167940976811319502),(1476,76171514199766513990631595),(1477,8966135553199758000274),(1478,3205006987011381251101328037863471),(1479,7121285484550198460570),(1480,1121529914053107921),(1481,8043645194133748531233),(1482,96768768655375),(1484,1753270),(1487,1139547611231649980),(1489,1085489020795486384),(1490,13577366650333239771184),(1491,15237492540627860709402),(1492,1139544311153205436),(1494,8966176083396844109958),(1496,1062978718233125037),(1497,129206173704365),(1498,16980476085),(1499,139104060014760),(1500,134702188167317),(1502,86441553765684210439553055),(1503,119855156830301),(1504,7600761188634916823101),(1505,9187573052623585460403),(1506,85767947010076),(1507,136905372442797),(1508,1982551),(1509,16711860377),(1510,932341341542989959),(1512,1121524412534620214),(1513,131955220553809),(1514,136902486597798),(1515,995398333932773533),(1516,10551893420373096783894),(1517,86441406191725022686732313),(1518,100617059377294),(1519,76473745663672971553325268),(1520,1695774),(1521,19647258425742143007178777),(1522,8043492070646436339745),(1523,1491065),(1524,2031798),(1525,139104060137653),(1526,1753241),(1527,1288116356994252814),(1528,9298239962829606625341),(1529,8855419025868774957083),(1531,34155733486838174628306976),(1532,37783396411922745173213213),(1533,1794078),(1534,1032515439619671655611617468447),(1535,7084261378817700397089),(1536,1491059),(1538,1139547609687883863),(1539,2031830),(1540,1085497268139008167),(1541,37782326473734976247775261),(1542,1761358),(1543,136351656935452),(1546,7707909931336695836263705259753531),(1547,981871590655615111),(1548,96723363809133160428855328),(1549,842272097841774731),(1551,981886983952621703),(1552,102260688543771),(1554,1135030266232520905),(1555,9150639005139001606187),(1557,1121529914053034165),(1558,74958012939025181972070432),(1560,117660697673881),(1561,10588913034053053702170),(1563,8966090515553142882451)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2077876,get4 s2077876 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2077876 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7b45d181230e7d 0x11bc31685eb05ba 0x1c7c387873b1726 0x4dc4b5831701be) (w 0xf1423a846307f6 0xc1e7806d083e 0xff412c880e81bf 0x37c01b83a710a2)) (q (w 0xfa2091c06d0006 0xc5c18784630766 0xdc091896b07de 0x48e03680030a0a) (w 0xc09180370645 0x2bec4b5403780da 0xc0918037025f 0x80c5d1403780da))) (q (q (w 0x21441fe80df00a2 0xc1d3844d069a 0x2402091c03708d2 0xff4091846304b2) (w 0x37c00183a710a2 0x222091c03708d2 0xc4c1018677000a 0x37c4b5803705a6)) (q (w 0x226001812300da 0x22400b8005067d 0x25ac17f8317061e 0xf3c20f83b50246) (w 0x1b406f82d30006 0x10ec01b4017806e 0x1b400b812f002e 0x145a00bc6830006)))) (q (q (q (w 0x9fc10680378782 0x34c578861b0b1a 0xfac39087450d72 0xdac20740898a46) (w 0x11bc236807701bf 0x84449e840680ef 0x1f6c316858d16be 0x248403b41238c42)) (q (w 0xfc41e784630246 0x2242268353069a 0x148c1d38a5b0522 0x1b4001801707d6) (w 0xafc4a34077883e 0x148c1d38a5b00ee 0xc00b83eb00da 0x18b42f5896e80ef))) (q (q (w 0xf3c20f870f08de 0x148c1d38a5b0522 0x1a7c35b813d00da 0xfac03b873b07e2) (w 0x233203bc003002e 0x1dc50680c3057e 0xc1f583a714b6 0x25ac03680170a46)) (q (w 0xc00b83ed00da 0x1b41f5832280ef 0x25ac03b8003002e 0x1b4001801707da) (w 0x1a4c09d86aa8007 0x1caa00bcbff0272 0x344607406d9782 0x22622a844e80ef))))) (q (q (q (q (w 0x1b72061c0030cf5 0x1cac361875306e6 0x1acc4ad86cc8247 0x1aec4ad86d4825f) (w 0x4be201812f0642 0x4de3598a470d99 0x282a09ec7d716e9 0xc5e3a786d717e6)) (q (w 0xcfe21f84431385 0x30941d3894107f9 0xfae10b8a7a87d3 0x40c0848bd7051a) (w 0x2e1445784a30cf6 0xfb60ac85de8213 0xa2a1f7c99d1405 0x2a521f5c28d07d6))) (q (q (w 0x2ac00688850342 0x5c455b824f015a 0x30c21dcbe9043a 0x22419f8b851282) (w 0x47c6198686887f 0x27541488c2c8887 0x19fc33a8443019a 0x2fa433e868f1212)) (q (w 0x250423186770d0a 0x107c33d833f170a 0x10fe21f80890006 0xd62227cc33023d) (w 0x215a1fdc94107f6 0x2bc44844898f62 0x12c59644cf82ea 0xfa2268cb3713aa)))) (q (q (q (w 0xe9c1f8844b069a 0xa444c5435986b2 0x1d0416f84cf09a2 0xcfc39d83fb0dfe) (w 0x107c21f87430e1e 0xf0a1f4c0890006 0x2241f4833f08c6 0x57c08487f887d3)) (q (w 0xeb428b82310c02 0x1154321844b0742 0x1952084c0030406 0x2754420420389da) (w 0x14410187370206 0x30c1558601067e 0x42604483e90212 0x224084833f06b1))) (q (q (w 0x158424d851c8213 0x20dc21b86630fe6 0x100c15086170fb6 0xcfe26483210b1e) (w 0x1914331854f12a5 0x132431d866f0f9e 0x263c3f9435986d6 0xdf422a870106b2)) (q (w 0x1be43828707067e 0x107c37d87030e12 0x267459683ee867f 0xfbe21d833e87d3) (w 0x3b42e88bf70f51 0x14423187f5101e 0xf2444843fb8cee 0x57c21dcb8102d6)))))) (q (q (q (q (q (w 0x134415782b310b2 0xfbc20f83fb099e 0x224084833f08aa 0xb54440433f8006) (w 0x19bc3e7864515be 0x191216ac36b0c76 0x644440803d174e 0x120c31785c113ca)) (q (w 0xa7c16a88b5096a 0xa6c264836b0542 0x1be438287010642 0x75437d87030e12) (w 0x1fcc425887a807b 0xa7e3a687450e8e 0xa840fb83251369 0xb6416e88b50966))) (q (q (w 0x18842f5866f143e 0x1a6c0a0846f0c5a 0x1c2c39185c50e4a 0x7aa150c7210e56) (w 0x125400e84a714f6 0xfbe17d8173079a 0xf2c0d0808b0019 0x226c24a850d1526)) (q (w 0xacc0af8167094e 0xfbc1f481070216 0x1714259408b93ae 0x2b7a085c72b0e46) (w 0x192c3a2874f0a92 0x99c21b86210216 0x101c0af86170fb6 0xa24066818d032a)))) (q (q (q (w 0x226c43084810516 0x22c1be85110a16 0x19d2045c455083e 0x7ac1e1805b0886) (w 0x57c1f58195019a 0xfa40b98b3f094e 0xfee0b38bd487df 0x57c15983ef0541)) (q (w 0xf041e289d707f6 0x118c04583cf07e2 0x115401e81d50902 0x125a045c41f0a0a) (w 0x57a150c2fb02e6 0xa841f482b315fa 0x107c01e808b147e 0x115408480030a0a))) (q (q (w 0x15e201ec089067e 0x1fcc0f9836b05aa 0x1be438287010cee 0x22e37d87030e12) (w 0x1a6c0a089890f2d 0xfbe390870b0e4a 0x1d1c3f986350f2d 0x10de3a687450e22)) (q (w 0x2ca438987970e9d 0x18842f5866f087f 0x4b421b846f0c5a 0x39c146805d031a) (w 0x39e1e78481001a 0x1a8a221c5fb08a1 0x112e377874f0486 0xf842f186650459))))) (q (q (q (q (w 0x1a6c1f787890f2e 0x1cac38585c50e4a 0x242447f422d8e42 0x334203861b0786) (w 0x574138449b883e 0x152c3a644d79136 0x39c1e783ee89db 0x144428680410996)) (q (w 0xa3400680b1042e 0x13443ec8a3b0516 0x8b41b6888881cf 0x1cac2e287250f12) (w 0x9c2116c5470e42 0xf340118495094e 0x22c26782fb13ae 0x107c02880030902))) (q (q (w 0x142c26b86548a3b 0x133c028851d0a22 0x107c00184810116 0x1a8409a843689af) (w 0x29ca21bc7110da6 0x10fa225caf10896 0x112c066828d031a 0x18842f587db0cde)) (q (w 0x10dc2e8846f0c5a 0x133c26b83cf07de 0x118c028867701ce 0x115401e84810116) (w 0xc0848089067e 0xa3c33e40e7883e 0xa7c2e887611212 0x14444d822d0a1a)))) (q (q (q (w 0x22c33b850508c6 0x8b620f80030902 0xf14147c1830929 0x129c0838291045a) (w 0x39c15982af02be 0x22422a84810116 0xcfc20f80030212 0x14434b408b807a)) (q (w 0x1c0433b84c908a2 0x1c0c38486f90e0a 0x4f443d40e78df6 0x4f626784d0820f) (w 0x18b4116c5eb05b9 0xfbe5248470853f 0x122221bc77302bd 0x126c42b443f8fb2))) (q (q (w 0x8c1e6837d0a1e 0xbec26784971116 0x10fc33b841f01ce 0x118c02888f7086e) (w 0x107c22a80e7147e 0x1a9404d8bd881cf 0x2d92228c6f10dae 0x1e342484245848a)) (q (w 0x22c07383c1078a 0x224001833f007a 0x1f3c56f403d8212 0xf601e86828117) (w 0x1224146884d1835 0xaac17181870fb2 0x34019819081cf 0xa84317838f0b82))))))) (q (q (q (q (q (q (w 0x120c0d986611232 0xd6445a84b50902 0x1c0419084c90536 0x1c0c38487050e0e) (w 0x754282841f0df6 0x12540c584ac8323 0xaac1f482fb02e6 0x13a20c8c4550322)) (q (w 0x6ce38086770526 0x1e1433c809b0ce1 0x19fc33a880f0f52 0x14433b80e7025a) (w 0x6cc15584d108c6 0x42422a8c250322 0x22401e841f0006 0x61c420820281cf))) (q (q (w 0x21040d6420385c6 0x1441018103051a 0xaac0738007099e 0x115461281910366) (w 0xf408480890006 0x7fc0c68a7c81cf 0x2cfc24084ad0966 0xaac1f481730542)) (q (w 0x1b7c14982de8323 0x309439d83590322 0x1cfc3a084c908aa 0x1c7c3a186ff0e7a) (w 0x224001841f01ce 0x251a073c03d0212 0xfac08181918ff2 0x2f620d9c2ab04d6)))) (q (q (q (w 0x16b430181df048a 0x11c431686210b96 0x2f4c101c9090cea 0x174096867f0d0a) (w 0xa2c0c68041042e 0x1f6421f828d1476 0x10633b826d0556 0xa345e9818d0405)) (q (w 0xaac20f812d0206 0x24241d98bee8207 0x80e225861b0b5a 0x80c066883d0519) (w 0x19fc342810305c6 0xaac20f8041000e 0x4f4231867704da 0x115433d82ab0366))) (q (q (w 0x90c23186d08083 0x4f434f86df0dd6 0x1cec155826d0366 0x10438f86ff0e7e) (w 0x107c01e80e708aa 0xe08480890006 0xf61d083ad1701 0x9c2001c54d0005)) (q (w 0xe841d689d71136 0x7cc05481da8083 0x39e031844e8113 0x40e3588b390e25) (w 0x18f2084c0470f61 0x195c5ac41b38b5a 0xe3c2878203855a 0x91657686d48487))))) (q (q (q (q (w 0xcfe5b784b91769 0xfba020c3a70081 0x1a143b0830717a6 0x12ac28143598cee) (w 0xfec1ac43ad82be 0x57c1d6889b078a 0x15b415882b5069a 0x10452d844d0522)) (q (w 0x10622a8523083e 0x65456081cb14f9 0x14444d815f056a 0x115402083f104ce) (w 0xc5f485230186 0x118c60b80b08083 0x115452d83a10996 0x9b452889971486))) (q (q (w 0xd4c4d3889b04ca 0x30c02082ad16b6 0x1060018be90a46 0x148c4d384a50ab5) (w 0x2fa4020896b0892 0x29c420140418006 0x12c59b43598642 0x7f45db404b93aa)) (q (w 0x1445f58276875b 0x190c27d84a3075a 0xd361a9834d08aa 0x5c40f1889d1121) (w 0x26842b5843a83c7 0x3ca1d6c21d101a 0xeb4244893f015a 0x133c47581e317d6)))) (q (q (q (w 0x1154226835308c6 0x1154226834d007a 0x104061803d0006 0x6b4028888483c7) (w 0x134459b804b156e 0x8740f18445056e 0x78e02080030186 0xc8e22a83230005)) (q (w 0x1d6c0b4833f04ed 0x134459b80af1122 0x78c0618323056e 0xf320b4c0410006) (w 0x26e412c848f07fa 0x80c12180ad154e 0xf410e8a5b10a2 0x2f5c431403d855a))) (q (q (w 0x5a422a8463007a 0x104061821d0006 0x12c15a8b16807b 0x2e041c784cf001a) (w 0x10401e80c30a46 0x2d0c33a40038006 0x106585824e807b 0x1eea056c3d30db5)) (q (w 0x30e0b8824f041a 0x4720b4cb450b71 0xc8425a41e38b5a 0x90e2148c0a8407) (w 0x57a191c5f51271 0x22e42ad433f9856 0x1de453584a90396 0xeb6292889a869b)))))) (q (q (q (q (q (w 0xdc43f283f70699 0x1b221a6c43d0882 0x1b3436886d5171a 0x1c0c59c86ae87a7) (w 0x2d821f7c6ff0df6 0x13121fbc11d0ee2 0x1e5a026c1a3009a 0xfee03181f30b86)) (q (w 0xff61ee83e10bf1 0x26b221dc23d04e1 0x11263d2843f8ed2 0xe561ca83b70c19) (w 0x11c2225c06306bd 0xe22226c3670846 0x25c2c14483904a 0x1c00580b28913))) (q (q (w 0xe6c03785ee8167 0x126e26f8a448737 0x12a649081cb116d 0x25c05c806f0239) (w 0x135e11e885480df 0x102a27dc06710d9 0x12043254503903a 0x15260b884968a3b)) (q (w 0x224c4ea81c10c99 0x14388454b9122 0x2b144ce804c800b 0x13622b845308b2) (w 0x15ca2a6c17511e5 0x14c6298854f8472 0xcc22b6c6150815 0x294c5164579868e)))) (q (q (q (w 0x226c2fb457b83fa 0x2a44421457f8472 0x16e6456835c8b1f 0x121a2e1c4df1379) (w 0x12ac41188f71382 0x36c2b687a48957 0x19041fb86fe8bbf 0x1a8411a8be28bdf)) (q (w 0x1c4211ac7110dda 0x29fa2fac30714de 0x4d45f145f783fa 0x17f622b867e8bf3) (w 0x1836482830d0921 0x266421e85691271 0x121422a845308ae 0x18560728b8a8ad3))) (q (q (w 0x2d1c43681051465 0x286c51c804d0092 0x68c2298457090a 0x131c40885c4809b) (w 0x18e609a88a28c5f 0x264a1dfc3bf0239 0x255c39a46418492 0xad42ba84e308aa)) (q (w 0x191e06889d08c87 0x13e627c848b03c9 0xfba326c4a30a01 0x16ec36a45a18b42) (w 0x1b2436986d70da2 0x1bba2ddc6ab0d9a 0x275a32bc7310a86 0x7ec53e469390fe))))) (q (q (q (q (w 0x1fca34bc1950552 0x10ec2ad41b38366 0x1b7e5e385f68877 0xe8c04384190721) (w 0x85c082828b0a32 0x72c560858e820b 0x1284554458f837e 0x145a250c7e5087a)) (q (w 0x56c10b83eb159a 0x21c1c8415b80d6 0x1c3a1f5c3a1082a 0x2afc17144158f3a) (w 0x6dc115885a8e6f 0x1bc05c817d001e 0x5f609080bb05ba 0xb623adc4851471))) (q (q (w 0x1dac16c417d82fa 0x1dce5f2870e8ec7 0x1aac35b89150d5d 0x1bfc3b984148ef3) (w 0x1c6409886c0882b 0x1cfc06d87048263 0x106e20d87108ee7 0x191a21ac9790869)) (q (w 0xaa45bf478d96fa 0x20aa3cdc1fb032a 0xe9408a479d88aa 0x78e04d81e28f57) (w 0x1e42153c2a71625 0x1f560d181e70302 0x1caa3ebc84f15d1 0x190a3f5c74d0712)))) (q (q (q (w 0x1c5a321c9b10a5e 0x2be10e821b015e 0x106a10dc3170e7d 0x1a843698317826a) (w 0x17ec278441b8ba2 0x299a41fc6d70dba 0x2aaa220c441056a 0x210e388874709da)) (q (w 0x24232cc6590e8d 0x7cc38d484b8756 0x2be436948518eb2 0x2f644128b6c90b3) (w 0x1b7442c8442904b 0x1b5c36686d30d96 0x1aa40f98ba48887 0xe3242dc6a50d46))) (q (q (w 0x1c5a0d3c1a710ca 0x1154002438d88c2 0x7cc41f470d8e1a 0x115438b483f8dae) (w 0x21ee3cd884490c7 0x237243fc1a3097d 0x57a109c87b0426 0x1e6e12b82510f36)) (q (w 0x16ac03184610e41 0x12cc31e85ad023e 0x14e43a4887d0902 0x4b40c680cd09da) (w 0x49414987450da6 0x95c1288b8f0e6e 0x2af41548289033a 0x52a259c25b0426)))))))) (q (q (q (q (q (q (q (w 0x9640e2857517ae 0x9445c78737024a 0x2af4154828904ae 0x22742d5414b8426) (w 0x2da443e848b1122 0xa4c0a584b309fa 0xa240df81c5101a 0x94412d8abd0552)) (q (w 0xa4c3a5414b8426 0x1e6c33b825b0296 0x116c23080028297 0x49c09088088007) (w 0x1ffc3fd8127812a 0x1264249850d02be 0x196c563855100b6 0x18b431281710b5a))) (q (q (w 0x2012109c51b08de 0xc5818213025a 0x107c5da853304b2 0x84e12b85710aea) (w 0x1984289840d1271 0x84e58e82128527 0x1a341098b831579 0x12ce12c83068427)) (q (w 0x95c25982510599 0x19ea166c677025a 0x57432e44b38296 0xb8c0e087ec8a67) (w 0x4a4299455183f6 0x2e0c27f45518aa2 0x1d9c310847106ca 0x16ae0fd86750f4a)))) (q (q (q (w 0x166c351818d1631 0x9640f284810ede 0xf8c0b888c1072e 0x188448a846f063a) (w 0x16943b3881d10e2 0x1a2c0fd82570f4a 0x14cc02d85ab0a72 0x19d4109868d0aa2)) (q (w 0xffc1098b3b0aa2 0x19dc1668abd0966 0x77421a841c84af 0x144425b8b19063a) (w 0x93c24080cd0412 0x1cc409388d7023e 0x117422d88090e72 0xeac1e641278252))) (q (q (w 0x45417d8091074a 0x5fc10f80cd001a 0xc0208b53023e 0x57409380fd0da2) (w 0x7040c680471706 0x5c40f281990386 0x49c37f417f8252 0x18842d6866f02fe)) (q (w 0x16c096846f0c5a 0x6340e0819905c6 0x96429981e5099a 0x14ec3458b8302e2) (w 0x84c34681fb0a72 0x13fc5e941278296 0x118407e417f86ca 0x212c08a420988ba))))) (q (q (q (q (w 0x2407e8c1f079a 0xb3422d8c06859b 0x2984010824f0a22 0xeec104806715a2) (w 0x4a429c853b0d16 0x7040e1825905c6 0x5c4563804703ca 0x49c20f81fb02ba)) (q (w 0x52c109868d04ae 0xdac3ac412783aa 0x1594094c4710e56 0x19641b58b088297) (w 0x1a1412d81268413 0x1d1419085b8824f 0x94409388dc8427 0x13243894127908a))) (q (q (w 0x13d4277885103e6 0x1b5c031821a84a3 0x86e39287590d7a 0x1c2c36589250205) (w 0x3441df895a8207 0x19d412bc7db0ece 0x157460c42598bc2 0x97c52887d6859b)) (q (w 0x2cdc0258c170d26 0xa4414b86af13aa 0xb42166c2cd05b2 0x33410e89d50472) (w 0x17843b388a30bde 0x1aac360809d059a 0x5c35686910d62 0xffc29d8bc90a86)))) (q (q (q (w 0x90c37c42cd8aba 0x12140c6831d1196 0x2ea121c81112fe 0xf3c34c809d005e) (w 0x132438a890b04c2 0x19442d982430e26 0x131c28d85210ca6 0x6f41a1839d045e)) (q (w 0x40407f85670aca 0xbe06887190852 0x146c38989710e29 0x213c28b848515d2) (w 0x21c52e825f14a2 0x12c60b80f30d26 0x1be410e8b3713aa 0x198c0178291053a))) (q (q (w 0x1b2c12b85950b3a 0x96445587190dca 0x2f242a180fb0852 0xbe1ff853b0a7e) (w 0x3ee06d8163023d 0x3940c688391715 0x8741da89d5166e 0x47436b40ff9792)) (q (w 0x4062f585ad0f2e 0xd9432c878109d9 0xc7439283630bfa 0x12dc58c8b290bf6) (w 0x2cdc0c6855d01fe 0x2244012801d0902 0xed45c5800d02ea 0x275407283ff043a)))))) (q (q (q (q (q (w 0x1e5a07fcbc90096 0x3fc3a786d50ed6 0x254080862d0c7a 0x340ba82611122) (w 0x2944427867715d2 0x2cdc06680e5032a 0xacc5b889d50096 0x3fe5e4815902ba)) (q (w 0x4063ff842b1655 0x40433b82610599 0x15741ff80ff05a2 0x8740ae867d005e) (w 0x29c44840ff9792 0xacc268817504ee 0xbc29d80ff0d82 0x19e40ac815d1792))) (q (q (w 0x2e4425440ff8a86 0x3343b388a282c7 0x1b6c42686a70bc2 0x215412981ed05ba) (w 0x6f60b881e9162e 0xe8c2e7825f0645 0x6f2117c21d1196 0x12145e441bd8a76)) (q (w 0x95e0b589548487 0x224411c89750165 0x19541da885704ae 0x1b6a12ccbc9043a) (w 0x2c5c04a82d90ed6 0x33412b82cd9122 0x90c32a829104b2 0x87429d805b037a)))) (q (q (q (w 0x5d43ec41bd9792 0x90e29d8b170d82 0x1f640f68ad10359 0x20d40258b37090a) (w 0x25414886db0d82 0x90c44882cd162e 0x8bc0de853b019a 0x90e1da8bc90aba)) (q (w 0x25416c87c50db5 0x2ae212bc891162e 0x275414882570306 0x1e0c11781bd0486) (w 0x14ec5e483b501fe 0x19f4017855d07fe 0x298442f40ff8cf6 0x6f60b88a8b000e))) (q (q (w 0x8be180830309dd 0x90e0af81650b5d 0x1d0a12bc5230b21 0x9fc2048779053a) (w 0x2d4c2d285d7103a 0x71427f425996a2 0x9c0128890859b 0xae600f82b8804b)) (q (w 0x2a5a168c7750c71 0xc0656484e702ba 0x1d3a181c4a50865 0x1e5c33b432395ee) (w 0xf601e867c8687 0x29e205ac0b5062d 0xc1494317833a 0xe7609a8a748527))))) (q (q (q (q (w 0x15f21d5cad910fd 0x71c2c743bb8232 0xc0618084e4877f 0x1cea039c0730e75) (w 0x109414d441d940a 0x15cc1a98ac08537 0x129c25289a305de 0x120c09044298a46)) (q (w 0x120e4d18572886b 0x1b22147c429051d 0x115460344298c6e 0x1d42093c1270967) (w 0x1d7c36087411266 0x249c1de8502899b 0xaec50344e58b4a 0x7ec43682e28577))) (q (q (w 0x13be22a873489cf 0x254a281cac11791 0x96c09345218932 0x96e1a2832e824f) (w 0xf542ed84250d3d 0xcbe1da847308e2 0x1c43f7801914d1 0x1d9c1dd811f0ee6)) (q (w 0x60c286824e8033 0xfbc364407191f2 0xf4c0f88b5287df 0x4fc29a83ef1062) (w 0xed4386845b08aa 0x118423181270cee 0xed4550870c87a7 0x131c3964533824e)))) (q (q (q (w 0x14cc14882950aea 0x2d4c2d2858b10e2 0xc22d84610b42 0x1c3422a8463027e) (w 0x1d72299c127076a 0x2d7c0c78321084e 0x1b4c36a86ab0d92 0xf4a2a8c6cd0da2)) (q (w 0xed438685510a66 0x118c22a81270cee 0xfba1e9c46108b6 0x159209cc139165e) (w 0xd414e820f0ca6 0x1bac1b383e307ba 0xc1438f869f0d6e 0x1aec22786b2806b))) (q (q (w 0x11bc01a8369053a 0x19943108ae708e2 0x16943b3841d103a 0x141433e8b53024e) (w 0x1a8201acb510a6a 0xfba107c053118a 0x4e401ac20f006a 0x1bba09cc6750a6a)) (q (w 0xa761b987c915ae 0x11bc31087db0d06 0xa8c21c866687df 0x116c31186650e1e) (w 0xdcc3e587128a67 0x116c1f781270a66 0x83c23786210fb6 0xfbe23184550f26))))))) (q (q (q (q (q (q (w 0x18843ed83730d0d 0x2e7c148896e86e7 0xdcc3a1869f0e1e 0x1e4c001845b024e) (w 0x1c3a1b9c62d0bd6 0xa442f78b7710ea 0x1a7c3758b9f0136 0xfbc1b9829d0e86)) (q (w 0x16b42f5800308b6 0x11bc31087db0c5a 0x118c22a8793041e 0x18c0308a5e853b) (w 0x2ca425887b5036a 0x144c5c084810d5a 0x24dc06a80d906fa 0xc845788779122a))) (q (q (w 0xa7435d86910d6e 0x1f6c31685ad08b6 0x83c23786210cde 0x6d623184550f26) (w 0x25c19285810a89 0x3443e48409002a 0x1a6c35981370c8e 0xed40da87230e3e)) (q (w 0x151c22d84610a0a 0x18843ed862d0b5a 0x11543c9820f08de 0x21a43ea401588c6) (w 0x2d240a6815e826f 0x20440f384d30396 0x340b381a510d2 0x1454150877b092e)))) (q (q (q (w 0x12141c783c7070e 0x2b120dac0030f42 0x128c51b4137826e 0x21f214ecadb02be) (w 0xeac54e875b10ee 0xa740af88c10332 0x2a94177429d890a 0x2c5402384dd0f62)) (q (w 0x13f41f682f705f6 0x128c100882902ce 0xc9632f84068403 0xa5c4d783690bc5) (w 0xd9416681e686e7 0x188c3d2847100b6 0x1e9a166c1fd0b4a 0x24721ccc2970732))) (q (q (w 0xdd432643ef89d6 0x57c2518a8f0302 0x247422a82eb09aa 0x134e176846108b6) (w 0x2fc4380862d054d 0x204c12c822d00da 0x49c00287611212 0x14433b8535041e)) (q (w 0xa7408a822302c2 0x2c43281a71636 0xc741988159039e 0x134c47184eb0eca) (w 0x83400184630cea 0x11544c089ef0746 0x24741c385130762 0x69e176846108b6))))) (q (q (q (q (w 0x96634f809b0dd5 0xa9e51c88650519 0x2c6a269c0b10799 0x3412e804715a6) (w 0xa844f78aa702e2 0x2c7a299c45500a2 0x14cc527800b1512 0x118c23080510542)) (q (w 0xe1c22a89ef0746 0x27a43d44545834e 0x188430187f5169a 0xc622a8c2df01d2) (w 0x303a2bec2df084a 0x280407683191602 0x2c52e857d029e 0x27bc1768003149e))) (q (q (w 0x144c1d8851b08aa 0x17444c0845b070e 0x1afa2c0c4630a8a 0x44427f813903fa) (w 0x15942b08291098e 0x1b7419b8ae68b1f 0x23542c7815e8b23 0x163c5e9803a8b1f)) (q (w 0xe141e6861105e2 0x259c097809500ea 0x4443c9841507ee 0xe4c0018505076a) (w 0xec41d1820d0752 0x17ac0a7837b0b02 0x180c316858d0b5a 0x1f6c2c885650522)))) (q (q (q (w 0x188c33281a70c42 0x27bc4c0845505b6 0x15142e8846108b6 0xe1c289851b08c6) (w 0x3d401f81168077 0xa4401d803f81f2 0x1f6c33285910aca 0x53c16d86210c46)) (q (w 0x11544f7800308c2 0xe1c28983b10a36 0x17444c0845b034e 0x160455384630a8a) (w 0x19dc03183d28077 0x43c08840758f26 0x1d0c3ee870881eb 0x43e39586dd0ea6))) (q (q (w 0x109437f818f0f79 0x9042e88005021e 0x9da1c2c8f510b2 0x5c400680470312) (w 0xe1433b82a10f82 0x15142c08aa70076 0x118c22d84610a0a 0x8344f7898108aa)) (q (w 0x1e4a01dc1a70746 0x116c22a8461006a 0x154201ac46305a6 0xe1609386010766) (w 0x27bc230857d04ea 0x260422d81a708aa 0x2041e682f108c6 0xe8c01d8127149e)))))) (q (q (q (q (q (w 0x1b8a1c9c3a9070e 0xb7c3fa853d0c3e 0x79c2468a5109fa 0x231c03380ad158e) (w 0x56402887a3024e 0xf4e0a287f8815b 0x2902056c051015a 0x1e8c056815f035e)) (q (w 0x2041e6839300a2 0x49c52780090016 0x118c22d84610076 0x27bc4c083a908aa) (w 0x69c1c383a3041a 0x2b6093880e8077 0x178435080b505b1 0x9fc40785d50a66))) (q (q (w 0x36c0568711052e 0x1b4c3a6873b0e02 0xe8c10684630076 0x260422d845513de) (w 0x11544f7880e8077 0x2b61d1803b043a 0x8044998437181d 0xa6c33187a90fb6)) (q (w 0x202c23087f50142 0x3b213fcb4d08c6 0xfa43d18c0f0546 0xc6413f829114fa) (w 0xb7c3d881a1043a 0x144c28d89ef0542 0x87422d81a7070e 0x2b44c083a30076)))) (q (q (q (w 0x14c155888e84ff 0x1a62155c12d0ba2 0xe4e35486a71316 0x1c621fbca1d01d9) (w 0xe4c1fb875f1396 0x1804497838487ef 0xfdc44a815f070b 0x15f41488285050e)) (q (w 0x9d2143c21d0556 0x20ca1c2c051070a 0x1b40668063089e 0x10dc0cd8103051a) (w 0x125c01183cc8207 0x6041f6441585f6 0x40c1fb453382ee 0xaac2be82df050e))) (q (q (w 0x128c3c9815f043a 0xbc42a885330926 0xe1420a87b114aa 0x14433b857d0556) (w 0xec10e80ad04fe 0x27bc289851b034e 0xe1c1d489810746 0x118c22d846105d6)) (q (w 0x287433e403b88aa 0x17dc148868d0726 0x4bc09140ad8d2e 0x2b407486210fb6) (w 0x57c21b853505be 0x125c52a8167036a 0x14dc3d8837d078e 0x115422d84611232))))) (q (q (q (q (w 0x118c10e82ab0076 0x15d40e58a80815b 0x422074c15f056a 0x40e0b38a370312) (w 0x302424940e981d2 0x14bc26e815f0946 0xbbc47285510213 0x3a452a82f105ee)) (q (w 0xec001845b08c2 0x2b4231821d0556 0xbbc09b8a5681d3 0x118454d88e502be) (w 0x48e10e803b08b6 0x143c17b89ff0799 0x4be001888d05de 0x1bbc37583df0de1))) (q (q (w 0xf8c29e86e70d8e 0x26c1908824826f 0x1b6c39487410ea2 0x1a5209bc1370dea) (w 0x1bc20d3c6a70a7a 0x1b9c37786eb12da 0xfa20dac3e30a7a 0x1d0421386c1056e)) (q (w 0x69c09b8677036a 0x4bc174878b05e2 0x874058845b08c2 0xbba058c4630442) (w 0x48c058863f0212 0x874155803b0006 0x2b607480ad08c6 0x2c628985530799)))) (q (q (q (w 0x57c52a869704e1 0x10ea074c21d11ee 0x144c2aa88df0d2e 0x57c07483c5078e) (w 0x2b610e80ad11ee 0x2ee4018c0310195 0x9b43d883cb086e 0x25dc22a84630922)) (q (w 0x144c2aa88f707e2 0x24c01840cb815a 0xf243d88697086e 0x25dc1f8815f0196) (w 0x14401d846311ee 0x2a22018c455015a 0x115402881690d2e 0xc405687b102be))) (q (q (w 0x115405680510206 0x28dc0c48a408063 0x115401886848127 0x26c1d98bd88063) (w 0x91a056c6d30d42 0x26c05685a70b0e 0x1b4c39086ed0d42 0x3a610682468197)) (q (w 0x174c2c589090f69 0x118c230809b01d2 0x87433c849702c2 0x125c0b080cb0ce2) (w 0xa84028867705f6 0x1154106821d0062 0xc63c9846108c6 0x32e15a8b310ae9))))))))) (q (q (q (q (q (q (q (q (w 0x57c06585550a6d 0xf1c2488497030a 0xc01885190a2a 0x1f4c34140318076) (w 0x2f4c33d867d0d1e 0x36c37d40e98786 0x1452081c6cd0e3e 0x14641e384910aaa)) (q (w 0x1ffc02882768213 0x36c5934123824e 0x126c1b28404826f 0x15d4213813301a2) (w 0x4ce2e184df181e 0x20dc45e894d03cd 0x16c03186170cee 0x5a619083590806))) (q (q (w 0x18403180d514bd 0x2c8409b840b096a 0x180c3ed866f0712 0x15d426388d10c8a) (w 0x5a42138c0f058a 0xc8409987a906d6 0x202c16f8b4d0fea 0xdf422d84610d0a)) (q (w 0x48c0af81b10932 0xf1c2488497030a 0x48e23184550792 0xa7426c81a90ae9) (w 0x57c084887d0246 0xf1c2488497030a 0x116c2308519071e 0x1bea084c0310006)))) (q (q (q (w 0x48e38f872106e6 0x1cfc3a787dd0e09 0x88c12484968267 0xc408483c7071e) (w 0x2c6c126812e826f 0x56426f84e309b2 0x1a6c2138a1c82d3 0x1c7c39087290d66)) (q (w 0x14433b8075000a 0x49c22a845b08c2 0x71c40887ed0313 0x15d414882c50382) (w 0x5a6001852302d2 0x12420d8c5550925 0x9240d840b18162 0xf6c0af424d8a26))) (q (q (w 0xec126853702d2 0x4dc28981090062 0x2d443f08b5282d3 0x138c15f8574849b) (w 0xbbc0c5815f04e6 0xec00189930926 0x4dc289852302d2 0x57c27d817684e7)) (q (w 0x9fc2518c0884ff 0x18fc17784dd0aea 0x138c27d857484ff 0x57c0bb8a9d025e) (w 0x148c139827f07b6 0x144c01d800308c2 0x204005800908c6 0xc409b8169149e))))) (q (q (q (q (w 0x14d401a412f8212 0x21b415e803580b6 0x1762139c45508b6 0x34414c41438286) (w 0x1c2438187050d5e 0xa0a13fc6fb0dfe 0x9fc5a8841d0286 0x4541b285350f26)) (q (w 0x79c0c681c306ae 0x1154001846300ce 0x50e22d8461066a 0x7440f381150069) (w 0x9cc1d9814314a2 0x118c22d827103f6 0xd60bb800308aa 0x2d4449688310f75))) (q (q (w 0x14d409f85bb04fe 0x15427d81148287 0x118401a826d0286 0x118c001845508b6) (w 0x6643ad403582ee 0xd427087b28287 0x11840bb848d0286 0xbbc05881b108b6)) (q (w 0x246447b897702be 0x297403d8081025e 0x5a452780090016 0x83409b85130a36) (w 0xc601d80310212 0x1cfc38283990e29 0xd2c25e40358eb2 0x4a43a6403b86aa)))) (q (q (q (w 0x1d9c33286210ac2 0x183c08f40b18b4a 0x219407c410996a6 0x4be418824c8253) (w 0x1cac3c480390e49 0x18c05487210e46 0xd601a87468073 0x7aa022c04501f1)) (q (w 0x177a054c85d032e 0x1d0c38487530642 0x1c4a09bc72b0dba 0x1b5439e87030732) (w 0x126024833482d3 0x1994310814b09d9 0x2c62d287670162 0x52e004800b00cd))) (q (q (w 0x1d0a0bbc2a31859 0x1d643f58197960e 0x1441d941b18e56 0x2e7c454890c83d7) (w 0x4b4089813e84ff 0xa661b585b8850f 0x1b4c39d82130e41 0x137418683748427)) (q (w 0x39a1a5c4fd0a02 0xc643fa8b4d084a 0xd66405835585be 0x14433b880f0556) (w 0xdd614680cd043a 0xc8414d82d51169 0xc643fa8b4d084a 0xa6e07687a905be)))))) (q (q (q (q (q (w 0x17dc34284850902 0x118424283750d2e 0x8740af845508b6 0xc4286848308c6) (w 0x271c23842d58006 0x1621bac3211676 0x1d0c39f870f045a 0x7b434383c306ea)) (q (w 0x13cc116864e80b3 0x1cac31787250e16 0x7b43428bd300b2 0x1a5c2fb84850786) (w 0x115422d846114fe 0x1434241846302be 0xa3406680030062 0xe16242803080b3))) (q (q (w 0x156c1c4c5210e7d 0x11c41e788f5084a 0x65c41b862108e6 0x47c2dc85a90ece) (w 0x1a145e9867f0cea 0x118c22a89090766 0x2b21c9c46108b6 0x1bb43a287470366)) (q (w 0x6ce39d87210e9a 0xf941388205117d 0xe141c9890b093e 0xb5402c80510cee) (w 0x57c22a828d019a 0xc42868483043a 0x274c23840598006 0x1fd45a684251652)))) (q (q (q (w 0xd94155831905be 0xb5657484ff101e 0x96456f84250361 0x18243e78bd908a2) (w 0x23d20d8c0630b16 0x10d43c281971632 0x116c57a84cb012a 0x2ca43a7439380c6)) (q (w 0x18ec22d83930e7e 0x17240ef8161092a 0x118c22a80630362 0x27aa0b0c46108b6) (w 0x198c238891f0a3e 0x18ec33787cf0c8a 0x1c942e2810b084a 0x14140b0871f0e56))) (q (q (w 0x19d42a3845b08c2 0x115423183b308c6 0xbec16a82750366 0x66c00680510cee) (w 0x6740ca81c5109e 0x116c2308059031a 0x14440af848108aa 0x120c231821d0442)) (q (w 0x16600180310a1a 0x156c0b0c29b0d09 0x122c1bc83570efa 0x14443681e50092) (w 0x874240846104e2 0x73c0e68a4d050a 0xc286848308b6 0x57c02c82a90566))))) (q (q (q (q (w 0xd52024c03108aa 0x1e4c11a82df00ee 0x13f427c80510cee 0x11840248ae909fe) (w 0x29341428291043a 0x1434241845b039e 0x118c159813f0006 0xc40af80590552)) (q (w 0x126018848508aa 0x115402cc05104e1 0x2c408f879280ef 0xe3c02d85170a36) (w 0xa24006829110da 0x118403b81950856 0x32c29a8385019a 0x116c60b84550006))) (q (q (w 0x57c0248a8708c6 0x213c45f843a80ef 0x1b7c144837b00a2 0x2c65e3849f0952) (w 0xacc144819500b1 0x115423080b100ee 0xda03bc15f0092 0x12943c740378aae)) (q (w 0x115428b855b070e 0x118440683350006 0xa240e181c508b6 0x283a058c0370552) (w 0x118c1e6849500fe 0x19bc225810a8337 0xd9423886210c06 0x1f641ab85350f26)))) (q (q (q (w 0xbc417b82fb05de 0x142c29285550336 0x213c57480370162 0xcd40c681c50386) (w 0x19dc028880d0512 0x118403b86970552 0x116c543848108aa 0xc0af80490196)) (q (w 0xa2201bc031070a 0xf0c03bc2a90e6e 0x227c1e640b1825a 0x7941c7848f0a2e) (w 0xacc0e380f31656 0x116c0ca842b0512 0xc065803108c6 0xd6433b40f3950e))) (q (q (w 0x1184058803701e6 0x2a1c066845508c6 0x57c02480cb08b6 0x203a01bc3850006) (w 0x12a43a340b188aa 0x84c43883650fe6 0x19dc05680630b4a 0x1c8439d86d300a2)) (q (w 0x14d418540ad8e8a 0xa243a382910566 0x2c405681950dbe 0x2a1c066848108c6) (w 0x1c8422d873b0062 0xc065874d08c2 0x2b622a87450dda 0x1a84144819500a1))))))) (q (q (q (q (q (q (w 0x1dc09f80b50566 0xdc36980ad025a 0x1240af845508c6 0x39c3a24037870a) (w 0x248a056c73b0e42 0x86c25484cd17f2 0x11c456f846f06ca 0x1d9c40e862115ce)) (q (w 0x2b4031811f0b4a 0x10e439240b18a6a 0x1b450e81070e52 0x2c4391872b0d36) (w 0x19dc3c98005015a 0x14d409f810100a2 0xdc09384cf0fb2 0x33422a846308c2))) (q (q (w 0x124065845b150e 0xde1c2800302be 0xdc231827315d5 0x12622a815f03f6) (w 0x30da056c8c90b41 0x139c45d800d0182 0x188447040b182be 0x42405687670a02)) (q (w 0x123c0b980b100b6 0xdc09384610916 0x9b422d853503f6 0x2c622a803102be) (w 0x6342d08ae10499 0x2d60f481e500b6 0x39e1e083e7122d 0x118405a80b10fe9)))) (q (q (q (w 0x116c0fd8037024e 0x202c22a815f04da 0x118c024826d01ce 0x2d9c33d4049824e) (w 0x2c633c86710d0e 0x1a0c33f80b59676 0x1241e9867501cf 0x118c01b845b08c2)) (q (w 0x1214342815f024e 0x2ca2024c03108aa 0x9ec0c785a510e2 0x1cec39087010e8a) (w 0x81457487f481e7 0x2bdc59484c70216 0xeea080c18f024e 0x1b34373869b0136))) (q (q (w 0x3741828394820f 0x247c4018471089a 0x2ef436e885914e6 0x16b430c87cf020e) (w 0x49c080863d0c76 0x2d437d40dd81e6 0x2c2080c1270d92 0x37436a872311ea)) (q (w 0x3cc09385050202 0x2c407386d08163 0x2c6093848101e6 0x3760288677090a) (w 0x118c22d84610092 0xdc018815f08aa 0x4b43fc81ea8093 0x39e2318455118e))))) (q (q (q (q (w 0x1e4a024c15f0092 0x40622a8463041e 0x52a073c0e702bd 0x1c020cdc46308c2) (w 0x32413a8015083a 0x2b1c24783cd079e 0x1184242819b09ce 0x1444286815f08c6)) (q (w 0xdc11180810062 0x14d40738049024e 0x118406e845508b6 0x57c22a846308b6) (w 0x5607380370062 0xcc433b84c10161 0x70c0e8805503ce 0x4540a5814505c2))) (q (q (w 0x39c00a82bd0222 0x88c005808500f6 0x118c22d84610092 0xc40af800308aa) (w 0xf3200ac127006e 0x9d406482f70182 0x138c285852905de 0x1fa42ba8573173e)) (q (w 0xc0938015057e 0x243200ac03102be 0x1fd2024cb9f039e 0x13f402ac5bb015a) (w 0x4fc0f2805b0916 0xb140e081cf10da 0x2f408a805480f7 0x226414383790636)))) (q (q (q (w 0x123c1e6805b014a 0x1df417781e70916 0x74456e850b0a52 0x15cc26f84e314a2) (w 0x118c230807b0aea 0x116c22a8051002a 0xc40af8049006e 0x57c0018a3d0006)) (q (w 0x1cac091870a80ab 0x36c1ba407b8d9a 0xf0c37c870f0e26 0xcdc1ba87528103) (w 0x3a434240ad8e86 0x1c2a058c1ed03fa 0xdd205ec6fb17fa 0x2ff438140c99842))) (q (q (w 0x188c05e80810192 0x206341842508e2 0x5fc04080ad0e55 0x2c4040c6750d0a) (w 0x19942b38590815b 0x168441885a5103a 0x32629a867d0212 0x1fd45a683210961)) (q (w 0x31408940dd85be 0x52c44c80c9022a 0x7440f3805b0cea 0xf0c05684c714a2) (w 0x14402a80b10006 0x11540af8037002a 0x2b6230845b08c6 0x30405f889901e9)))))) (q (q (q (q (q (w 0x156c28583cd014a 0xdc018800307e2 0x58422a8051002a 0x794245848f09fa) (w 0x2b40e081cf0596 0x116c23080550162 0xdc018815f0902 0x1154028801508c6)) (q (w 0x57a02ac031090a 0x226402e40a58162 0x79c02d814b0192 0x131c0e78a5103a2) (w 0x17624280810cea 0x53c1d9815f014a 0x1a7c1ce870e814b 0x3cc33a80b50dd6))) (q (q (w 0x121448483b30902 0x118403d80a50cee 0xecc01b803108b6 0x118c22a801500aa) (w 0xec411189f0814b 0x74408b80790122 0x116c09c8081039e 0xecc01b815f0006)) (q (w 0x7b422a8055029e 0x29423084631212 0x2060188485002a 0x7b4040805d0ced) (w 0x11841d9814f014a 0xc40af845508b6 0x15400a8463006e 0x2061ce86a080bb)))) (q (q (q (w 0x1cac19b81970531 0x12c4504835c814b 0x19bc3f980bc815b 0x17e205ac6210c46) (w 0x1bec385869b052e 0x2b7a05ec6e70206 0x1bfc3818425016a 0x26c4f3863c816b)) (q (w 0x1c243a986a91652 0x2fe39587430dee 0x309c59440c18822 0x21c416f8b4d0a7a) (w 0x19dc03187b50b4a 0x3ec37740c5902e 0x18c06286eb0dc6 0x131c06e40c98cee))) (q (q (w 0xa442d2857510e2 0x36c04d85f90ee2 0x2f9c16f87070dea 0x120424281a701da) (w 0x12440584610836 0x15402e803102be 0x11540018037002a 0x221202ac45b08c6)) (q (w 0x2ca202ec0030092 0xb3433b40e7831e 0x1ca43a883690fba 0xa5c28289cf0e82) (w 0xe440a867681d3 0xdcc1cc81ed00b6 0x3d44248c1481eb 0x3a6120829701d2))))) (q (q (q (q (w 0x5c40588b95089d 0x1c2c389867701b6 0x2efc074870d0e1e 0x118c22d8461076a) (w 0x3a6242867b08aa 0x2ba402d80a50eb1 0x2e0c0b880b103d2 0x3a4087875f0cee)) (q (w 0x115422d84610a0a 0x296242824108c6 0x1ec1b587950169 0xe40b4803503e6) (w 0x2942a38884806b 0x118c22a86750836 0x5c405889848073 0x36c14b86770186))) (q (q (w 0x1d34380871101e6 0x121433a80390e76 0x116c230841b00ba 0xe6231848108aa) (w 0x45433e812f0b41 0xa1c1e68675018e 0x6340e181c105f6 0x2c402381e5001a)) (q (w 0x87c02d80450ade 0x1ffc054850d0a22 0x11842428b8302e2 0x144231800308b6) (w 0x15401c80ab08aa 0xc40af8037002a 0xde1f283ac802b 0x1d1c0f980810dd9)))) (q (q (q (w 0x1b4a01cc6d30e22 0x3342a5404596f6 0xd40874055812a 0x17607985050886) (w 0x178433a89090031 0x1742b9829105b2 0x641a583ec8033 0x125417d800d0066)) (q (w 0x90c33b818b000a 0x93c448850d043e 0xc22d8461030e 0x9040bc81590902) (w 0x106c018838502d6 0x118c22a801504ba 0xce0c584948033 0x540b580190796))) (q (q (w 0x1bbc3ee86e28033 0x17637386c70dd6 0xf1441180350181 0x141406484a7092a) (w 0x3cc0ea8019002a 0xc4240841b070a 0x118422d846308aa 0x1e5a01ac4630cea)) (q (w 0x1ee39281070ed2 0x5403d81830069 0x118c00c84550836 0x10d201ac46108b6) (w 0x1c5434c809b0642 0x1c2c389892500f7 0x17401a86cb0e1e 0x116c230850501e6)))))))) (q (q (q (q (q (w 0x6401883850902 0xd623184550836 0x5401a8ae50ced 0x2b940284035870a) (w 0xe1400a8455006a 0x303c53282de806b 0x19a040c7f5169a 0x62c42a8047167e)) (q (w 0xd42318461030e 0x1c4a023c01502ce 0x1b2c372870f00f6 0x2d94116860a80cf) (w 0x1e4c0f983fb0dd6 0xe4033846106d6 0x116c23184550836 0x91c106865480f7))) (q (q (w 0x2ca45bb81d70522 0x1d9c43885870bc2 0x26c1ce85a50b4e 0x1d3c35286f108a2) (w 0x19c03d86d70e7e 0x540ac848108b6 0x106c01a8031070a 0x11c02886770072)) (q (w 0xe623184550032 0x1c9434d81f30739 0xe436686e70e16 0x1154028801908c2) (w 0xe623180470cee 0x2e7c146818d0215 0x1ee212872a80cf 0x19c14882b704de)))) (q (q (q (w 0x191c08e86b3019a 0x1fd43b3866f0cca 0x1e5c04d85e10bc6 0x1b3438f86e70d36) (w 0x19c031879280cf 0x249420d800308b6 0x11842318455008a 0x1b5c0318724808b)) (q (w 0x14433b8039008a 0x11542308035008e 0xe1423180310902 0x118448440358032) (w 0xe1401a82010cee 0x195201cc463002a 0xadc4a580458a1a 0x19e0c383ec808f))) (q (q (w 0x134a052c1870029 0x8d2055c5110442 0x2ac32a80810522 0xa3c24a831302da) (w 0xdec26e834b05de 0x1184052850109fa 0x118c20d84a308b6 0x11540288067008e)) (q (w 0xe1401a82010032 0xc018801502b2 0x202a01cc0390f26 0x29dc4ee4047818a) (w 0xc02380370956 0xe402e848101e6 0x19dc22a80510836 0x6400a80350402))))) (q (q (q (w 0x116c23183850062 0xd4033850508c2 0x118433f8015070a 0x21d415680448033) (w 0x4b44b98052806b 0xde09387f50192 0xdc3a28b550159 0x1fd433b84c700c6)) (q (w 0xd9401a8675024e 0x22c4100864d00a2 0x116c230850507da 0x564240800308aa) (w 0x54135820708c6 0xeca01bc0190062 0xda01cc46308aa 0x2b8a01bc031090a))) (q (q (w 0x52022c1591466 0xd7a023c01904d2 0x1e64394860706d6 0x15440d381b50b52) (w 0xbc43c9880f023e 0x16c59f849507d2 0xa2c0f48b3d019a 0xecc0ff8a331482)) (q (w 0xab401a850d0a46 0x118c22d846110ea 0x540ac800308aa 0x11c01b8019024e) (w 0x1ac031070a 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,16309264599),(2,1008911881928704047),(10,133605092655272),(11,864778000343957537),(12,133605092753588),(18,1094484123408851079),(23,58034269075629479643316253),(24,133605831139508),(25,13288939686),(26,1139544310817448116),(27,133606837772468),(28,14429650977),(29,129207784546445),(30,105563720744993),(31,4462669911486872350414054666436754),(32,7932924208295196278922),(34,8633913994994620162217),(35,133605092655257),(36,1139547611231649965),(37,1094478076094898315),(38,1094503917168320687),(40,15033811097),(42,1094477526069370903),(44,8265006136217973407912),(46,38884340952089903298104004776231821344),(52,113261375897743),(53,1099011912359174291),(54,9298086840439994327101),(55,86448526675461624815624211),(56,1103515511650853014),(57,38884462676264131148999612585073926191),(58,601709589186079991250484953167),(59,7121285484550198501536),(60,8117414157133615882380),(61,9298086808005408153678),(63,103366643605651),(68,6125797787819870336855373083172906),(69,15827815375333176762400),(73,124256559382697),(79,136353804419100),(80,14020088509750865256508),(81,9187577560622870315190),(84,8633913992245639692430),(87,842273747645948042),(89,963857191877664907),(94,36225641536942506632260676486966132767),(95,2810212435535938036321318349044951741513334815),(98,2765610945138471131940235713051810478349017119),(100,22655884862574355512854410961910731762490696531999),(101,1139531664554606765),(103,11584825526706189361181),(110,896343550477489550512547004514),(111,72542633411202530060918817),(112,222853085496267777941774155791),(115,109411734719758510718410799),(117,8264857502583775559738),(118,136352328237120),(121,38884462676264130927647691999594012704),(123,8855301932278463569979),(125,2312459641489936854962547059843086),(126,136354073329754),(127,58034269075629479643529248),(128,118207970213921),(130,1094498968627798197),(132,86446239720617418101612558),(134,864791745111187520),(135,343043510197258061073494111458073199894560),(141,104575478007447634317598735),(147,1581239),(148,71032730812567764683939986),(152,9150449837458353037343),(153,326709956585003475463318658877276886925343),(155,41875428490876228158385511650449162254),(158,8966085997109370609821),(159,1008911880251736097),(161,73450914493201346062557322),(166,139102986346675),(171,222104838832168),(173,604188189569231917139658973359),(177,1121529914053107885),(187,74958012939025181971841053),(189,747786512751789650465547075598),(190,53174921293816300059958868924860383242),(196,5030639291294800345130168803885116),(200,1121502421832695965),(203,9298212975317508284491),(212,8707921672960839467182),(213,133606434906293),(221,13578425000094364835885),(222,68312204942533886161051821),(236,136353804828750),(238,136355549724784),(241,15975128083406243708953),(248,157784281153568),(257,13355929156955451023402),(260,594278926599015239825683587153),(264,94906506713487256108621874),(269,41875550224951558840868848560834469920),(274,1094499516503900218),(275,8929061901822569136274),(276,86871888822305),(278,238048629882912),(279,1657386792527667271),(281,123157516910679),(287,9335147007963584495797),(290,8634058098081557733406),(296,7464550728467797665528642026471471),(299,76473745663680669208248497),(300,8043600154838469697559),(301,1053962173599563979),(305,106114617417881),(319,9335174031209676570792),(329,134156727894237),(334,614091710400041817696363733160),(335,194068164771872),(336,124259243778183),(339,71032730812578761813745834),(341,614074783483041177898706542625),(348,1094477526070321287),(349,1139544311153041589),(359,65893393987040002270527634),(360,26296534869538143171985433),(363,1441214007528095791),(365,106394770402113081544810528),(367,136354073067610),(370,119857237205085),(371,220457719136328),(384,73148867591322213893497014),(385,1139547610560569563),(387,85772108308513),(395,1085496717980688557),(396,138555109589116),(401,896341132625372885811989012527),(402,27808651527870649867649038),(403,9335174030107950293146),(407,871585958027008451779867836448),(411,9298140900131283918875),(414,7707625169460437423097580949741640),(415,9187573055922455806120),(416,37480722275694266527842348),(417,1441247545854009376),(420,129207784546474),(422,9335174031211086225629),(440,132506252378321),(447,856689267197407851383156326406),(449,842273747646120104),(450,133606435119284),(452,7464521015790644034521610647715919),(454,1982671),(459,133606435012781),(461,28110329535413350150782982),(463,119861331779735),(465,133605831123122),(469,1058470169796796589),(471,119850727104539),(473,123155906756641),(479,9335174000420800831661),(481,123158188507169),(501,121510397894811),(503,623994324019996184319509495980),(505,1121529914053107925),(506,136903761952921),(510,1837521980254421017),(519,8855301930079440609313),(525,1008911880251703329),(532,3772919407976569945140582282412046),(534,9335156016812308390054),(535,86871888371745),(537,139103053766856),(539,842272097640358027),(543,1292601816894627872),(544,1139534414541709485),(548,37782289463144990367801358),(550,12986944727088460570656),(580,15089576277628300640262),(592,1139543211977187504),(596,136905372598445),(599,6040436766),(601,2031841),(609,1139547611231772854),(615,1094492919501873287),(616,8965964399369407144070),(619,1103484724788379790),(621,1058458625931436205),(626,5821276887632230846348690110758926),(628,136351925583930),(631,16644980961),(641,1139547610761625687),(654,68610488280743178509344810),(663,1139543211641364653),(664,139104932823221),(666,1135030266030686301),(676,124258102993071),(677,1094477526070411414),(678,124257096319111),(679,139104597278901),(692,1139544312159936733),(694,1292583126337929242),(699,213856219643910),(700,995415378242396298),(701,1085495065290580110),(703,1121530462130905259),(705,224851335921670),(706,1094503917638262985),(708,202864257892400),(710,3547451),(713,3350805),(715,3449113),(716,3547417),(719,279803768429039432424491483185),(721,3023135),(726,3547423),(728,8892389117547769364656),(730,216059672625224),(731,1801505829296980022),(734,3186987),(736,3350827),(739,3481903),(741,3547439),(742,3350833),(746,3383611),(747,3416379),(750,3350845),(751,27506087995559712257204238),(757,3547457),(758,3187015),(759,86446239720617418101612566),(760,218258695880776),(761,222656742391880),(762,1008911880117485601),(764,2398346975798534291481),(765,8855491084563197567006),(766,1843278),(769,3383631),(771,3481935),(774,1044959372726902990),(777,2842945),(778,601707171445247329423250923675),(788,29319698112943136233275424),(789,1441187618846146589),(794,2974017),(796,10551929459065653248025),(800,124258304319667),(801,76473487328187846583869613),(804,139104060407989),(805,32342381650910976496230442),(810,8633923006042299809964),(811,128657223237738),(812,8855446079355061403737),(816,133605831188693),(818,3416445),(819,940906974040123966614305194044),(820,896306371543924372040243961903),(821,10552249228934726811662),(822,8855419053355559501905),(823,3383659),(866,981871590654828571),(880,9150422825756194070571),(884,16644751542),(889,16241836119),(894,7896044216647773003834),(907,1982678),(915,117657945514073),(938,626471413319574997075018350763),(945,2398346963154150572054),(946,138554573168781),(947,3383583),(948,2629919),(950,131955691233486),(952,10551947470165694996502),(953,8855419042361449373723),(954,157784281055264),(955,29319845736439718850330655),(957,133606435258566),(959,3383599),(961,1491031),(963,100617260703894),(965,1117024664151457990),(966,37782289539703984942719001),(968,1058448728514674830),(969,1761310),(971,1441214007527989280),(974,1843315),(975,2031703),(976,134156727967954),(980,136355549462640),(981,66498779342142890883367052),(982,1008923974476701785),(983,226503757791264),(987,9003105606937009897652),(988,139104596893867),(991,1139543212648169673),(993,1139547611231568050),(995,19647258394216945615552526),(997,563003285641371677),(998,37783211944481459865616416),(999,3514721),(1000,2892097),(1004,102814874558598),(1005,3383643),(1007,123158188458017),(1009,3121499),(1010,139103322218696),(1011,9298240007366338158752),(1014,100617126535338),(1016,138555109851260),(1017,109412398870107956041179215),(1018,136353267761230),(1019,117660630564928),(1022,138552827887740),(1023,100617260753046),(1024,213310893555784),(1027,136353804664890),(1028,136353804435486),(1029,136351656951838),(1030,103366643826827),(1031,136354475720800),(1032,133606502391978),(1034,100617126535310),(1036,34155733468823776722681870),(1037,1116976276310319127),(1038,3416411),(1039,133606435078322),(1040,1855518784564232221),(1041,1139547611231748312),(1043,119861130215514),(1045,1753203),(1046,127556637876399),(1047,100617059385486),(1050,2398292919958622093326),(1051,3481969),(1053,129206173802669),(1054,1053939631262097546),(1055,7464550728467797512401304276033566),(1056,136351657074840),(1057,7464550728467797809687260811755567),(1059,6936818045460759527558),(1062,12550840474),(1063,98967926169768),(1065,12081045676),(1066,842272098110193806),(1069,7464550728467797485379706511810584),(1071,6862977020473640075402),(1072,103916399558813),(1073,1982689),(1074,129207784136843),(1075,124826203070194478018682959),(1076,129207784038539),(1077,96218408665131),(1079,109411771653779054783848495),(1080,3416427),(1081,9335174031210012451032),(1084,131953072807985),(1089,7084401006900703273116),(1090,136352328163480),(1091,71333707672649395509747776),(1095,74960522106096258303393944),(1096,1094477526070509718),(1097,1094477526070542490),(1098,869297544030929050),(1099,76171182140359338062487722),(1101,136905573990569),(1105,10551929440923711389721),(1106,1094498968359362743),(1107,139104597278893),(1109,1441220604597633053),(1110,1508723469435748366),(1115,136905372598448),(1121,29319698112917294823981070),(1125,1099011914909311159),(1127,29319698112917294823981078),(1128,13577312604388730871887),(1129,76171071410338254386724999),(1133,8670987639222433071242),(1135,1044959370579132584),(1137,9298253519816232632522),(1139,837765199746654355),(1144,136901480054956),(1146,9298212975316300472413),(1147,16711958697),(1149,1121529913046130869),(1150,65894353303314524758671559),(1153,8966176093292985958600),(1155,124258706972807),(1156,113260301246479),(1157,136905574195416),(1160,9335147006313444819122),(1161,1121529911972389045),(1165,134156727763125),(1166,8707921672962785788108),(1167,12987070831177367224352),(1171,23879015370781403396653070),(1172,846779546229530781),(1173,1842040971433844776),(1179,29319845736440270149992480),(1180,9003105606939157643476),(1181,1032515441575152628765896966170),(1186,132506788987052),(1191,1878069771875745852),(1192,1085473625619144864),(1194,12684984488),(1196,4169432579004432777248),(1198,544757697290793403921059741836),(1205,139103053611165),(1213,175933739245600),(1214,9298276039463636992210),(1215,133606502392010),(1217,1139544311555596466),(1224,134702188298408),(1225,15168250022),(1229,29319845686869884500394006),(1233,139100906021032),(1234,9150679567226556227782),(1235,136903762043084),(1236,136904365957321),(1237,1044959372928270542),(1238,1441220604597854240),(1240,1139539913106481325),(1241,1139547609687875765),(1245,842273747780214938),(1247,1139539913106366621),(1250,136901479989416),(1252,9335174031209408135340),(1255,616566981956874076480680189984),(1258,1094478076094898330),(1259,1121529911972421813),(1260,1058456975657246874),(1261,1139544862318100653),(1263,1058462474557808840),(1264,179775788908616),(1270,1121529913046376658),(1275,1099011913835520147),(1276,1121530462130765977),(1277,127556637876359),(1278,127557241856135),(1286,139104932995265),(1290,12765561280206010277917),(1291,9150679567226556186822),(1292,96768768458887),(1293,133606435012778),(1295,1441220604597805088),(1296,1824007878944710662),(1297,123709890822301),(1298,1441187618846318624),(1299,1819489987075645487),(1301,133606435135701),(1303,981904030141407378),(1304,37222846517228019213326998165016215700),(1308,8670987648019868237962),(1311,1121529913046163637),(1315,10551947455322220896270),(1317,1008921229322182856),(1319,8966135548799832473746),(1320,130304208887976),(1322,1017922379652120710),(1324,119310502117542),(1326,133605830647955),(1328,15167774855),(1329,1135009371148263485),(1334,1914091971288039472),(1335,123155503390753),(1337,856725236946700783730016108570),(1340,1085496717980573866),(1343,846779546095444141),(1346,824256600088977543),(1347,102816283992218),(1350,133606434980006),(1351,133606435258534),(1356,995415378779332754),(1359,76472675504789026187223188),(1361,614088988730388065260259180682),(1364,1085495068646342832),(1368,12322906976431257542726),(1369,12322906976431257542670),(1370,104576031436796394391986205),(1373,128648968003659),(1376,1139547611231781052),(1377,9335151511563211866284),(1383,123709286932626),(1384,96768768532615),(1391,12987016787981905813536),(1396,136905372827824),(1399,8265136729060818509976),(1400,12765628834750780792858),(1401,1139544860908757149),(1403,13355929156955920621615),(1405,133606435135689),(1407,65894353330339971014918343),(1409,1117015867252736089),(1416,66498447197157976790245524),(1417,12987016787981637378080),(1418,8744810635517526139046),(1419,16711606444),(1421,1117024664151195814),(1425,1103480874954039442),(1426,9298240006267967209642),(1428,13355924648408021327914),(1429,8043492070650799120522),(1430,842259452384067718),(1433,15089576277628300705802),(1434,6899906535768945041562),(1435,1094478076094898346),(1440,15680241428791619756111),(1446,136355146809450),(1448,981870484633411611),(1451,264946977058585753522872246294),(1454,12765561280206010277919),(1455,711654509138894875),(1457,7896044219949998620695),(1458,827014676003959742973000204302),(1461,2031731),(1464,8966176069101918019757),(1466,11806425149670160719904),(1468,27808651527885493341773846),(1472,1099011913835569335),(1473,130304410247341),(1476,76171514199766513990631595),(1477,8966135553199758000274),(1480,1121529914053107921),(1484,1753270),(1487,1139547611231649980),(1492,1139544311153205436),(1494,8966176083396844109958),(1496,1062978718233125037),(1497,129206173704365),(1505,9187573052623585460403),(1506,85767947010076),(1507,136905372442797),(1508,1982551),(1509,16711860377),(1510,932341341542989959),(1512,1121524412534620214),(1513,131955220553809),(1517,86441406191725022686732313),(1518,100617059377294),(1519,76473745663672971553325268),(1520,1695774),(1524,2031798),(1526,1753241),(1528,9298239962829606625341),(1533,1794078),(1536,1491059),(1538,1139547609687883863),(1539,2031830),(1542,1761358),(1543,136351656935452),(1555,9150639005139001606187),(1557,1121529914053034165),(1560,117660697673881)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2077876 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x202a022c1ff0089 0x4b43fa80f30192 0x49c2828b9f111e 0x3143fa40538cee) (w 0x19e135867701e6 0xb04080879300ba 0xd4022867700a6 0x116c2308505070a)) (q (w 0x1204001845508c6 0x6409380150062 0x49c0334035808e 0x118422d846308aa) (w 0x1184282805d0cea 0x49c023848108b6 0xc400a80450cee 0x11c1d9801908c6))) (q (q (w 0x203a029c45508c6 0x62033c12704d6 0xb7a040c01504d6 0x1ea45a6831910ce) (w 0xaac16d87f50c42 0x120423080670102 0x640938047006e 0x115400a803108c6)) (q (w 0x1214029803508b6 0x115434240158062 0x8f41e485168033 0xc600a82150ffe) (w 0xd600a80030a61 0xde00a826517d1 0x153a023c06b059d 0x303a029c0150006)))) (q (q (q (w 0x6418c80ed02ee 0x14d401b8463027e 0x14c033c45508b6 0x14e00a823d04ce) (w 0x85c11e8239008d 0x541c789f6808f 0xb6431a80dc80d7 0xa4424080ed090a)) (q (w 0x19242b98983098e 0x1184033852b029a 0x4fc00a800308b6 0x19e22a803708c6) (w 0x17bc084811b04b1 0xb3c2f087670fb6 0x145c1be823905b2 0x1e4c01b8463027e))) (q (q (w 0x54293806b00a6 0x116c03380350a6a 0x20600a823108aa 0xa445318217059d) (w 0xd4231845b0102 0x54033852700d6 0x1e341be891a80d7 0x1c3c34c86b10e36)) (q (w 0xd403585270dca 0x116c029879300ce 0x2bca01ac037002a 0x8c400a40538a56) (w 0xfe01f811080cf 0x2d32035c07b0e3d 0x101c578837d103e 0xdf428e8b4c80f7))))) (q (q (q (q (w 0x19dc1e681a30542 0x247c04a8063079e 0x16b4310811d023e 0x109403d861b0fb6) (w 0x1fd416f831905f6 0xc0298675001a 0x118422d84630032 0xa2c07280cd101a)) (q (w 0x541578289031a 0x8b2040c067006a 0x68c50c871303da 0x16c031861b0cee) (w 0x63419284070c96 0x30ac33640a58902 0x1a6a055c2591336 0x29430d86e703c6))) (q (q (w 0xdf451f80ab080e 0x2d0439f40a593ae 0x17e461585a90abe 0x1c3c12c869f023a) (w 0x1ac34784250dd6 0xa2c0668289014a 0x149c2ad849904ce 0x2044eb87d90782)) (q (w 0x19c33a82af0516 0xdc01a800300a6 0x116c23180150032 0x26b437f408188c2) (w 0x14c3878743014b 0x5401b80350006 0x892055c08108b6 0x2b65ae84030642)))) (q (q (q (w 0x1c1429e8c2b0e0d 0x26b407640b18dc6 0x26c35240b58632 0x156c6158bd104ce) (w 0x2b7c0588771016a 0x186c3ed85ad0c42 0x27e405e409b815a 0x26a058c72b0fea)) (q (w 0xf0405880ad0c26 0x57428a851706fa 0xc02980670cea 0x5400c8037006a) (w 0x204230845b08c6 0x1ec3f180a08137 0x3b427480db052e 0x146c29387f50632))) (q (q (w 0x14c03386750136 0x6401b80350006 0x2042308463002a 0x17a4045873e80f7) (w 0x1bfc16f80ab139e 0x1ec38f870f0e86 0xdc00c845b08c2 0xc00a803500a6)) (q (w 0x30ac1c4407b8102 0x12141e088f50ab6 0x179c28a8517106e 0x1d0c16f80ab0a4e) (w 0x14c03d806b00ce 0x640018015006a 0x2fa045c46108b6 0x99c245867710d6)))))) (q (q (q (q (q (w 0x4dc2ad805b00c6 0x1204242837d0782 0xc6429385150a2e 0x1ec035808b084a) (w 0x116c23086750102 0xd402984630032 0xf0c0338003002a 0xd622a8463006e)) (q (w 0x5401a82390279 0xdc0a7803e806f 0x49c22a846308b6 0x8e411d838f04a6) (w 0xde0018015006a 0x62403a806d0009 0x118401884850cee 0x145412a812708aa))) (q (q (w 0xb3c001823d0ae6 0xd410a8239006e 0x116c231838f002a 0xc11e85168007) (w 0xe00a8035042a 0x1625e8a510989 0x5623780df08d9 0xc629388fb0145)) (q (w 0xd604380850f85 0xde35582950421 0xfe02581ad166d 0x19e0e381cb0a05) (w 0x1b42036cac10d15 0x1a0203ac70f05a2 0xa22033c45500ce 0xac410b823f0eaa)))) (q (q (q (w 0x63448884c080f7 0xa04106831d0db2 0x10241be838114e6 0x28540698295006e) (w 0x107c35586c90d96 0xb3a01bc7db0baa 0x11545f6407f80fe 0x21622c86748103)) (q (w 0x1b2c36480371041 0x2d7c35740378d56 0x22e5a886ff01a2 0xafc1718067111d) (w 0x1ba2033c12702ba 0x26e093845504ca 0x26c0af826b180d 0x115423c808100ce))) (q (q (w 0x9dc252882280cf 0x20403387e508ea 0x2d5c3a8409b90c6 0x14ec07e881b100e) (w 0x11542fe80a18d02 0x19c00b841f08a6 0x116422280850102 0x2b6291889a8157)) (q (w 0x5ac1c880831121 0x10f422986e91702 0x26c05680ab08aa 0x93a058c47510c6) (w 0x87401f807f02ca 0x2ac058856b0dd2 0x1114229845508b2 0x218c04d80ad02b2))))) (q (q (q (q (w 0x15a4431409b88ea 0x14ac03d409b8136 0x1a0404d84531792 0x1efc3f2407b88aa) (w 0x195203dc07b08ee 0x218c295821702b6 0x57422a82b100f6 0x2840ec407b8136)) (q (w 0x1a0400b841f006e 0xdc03a869e806f 0x19d200bc681002e 0x12840f680170116) (w 0x19c22b823f069a 0x1ec222808108b2 0x8e422984550136 0x5e43185690136))) (q (q (w 0x4345cf804912a9 0xde29d87f70e32 0xb1c0e081cf1021 0x1d42033c8630356) (w 0x14ec2a1813101f6 0x18c34080fd100e 0x7940b886e880eb 0x1240e080750cee)) (q (w 0x5c22a82c71106 0x218c22985fd0a0a 0x12ca033c23900ce 0x218c00b8067173e) (w 0x1ba2033c4590cea 0x19c09384550a46 0x19dc2a1805c80eb 0x1a0422b8485008a)))) (q (q (q (w 0x141422c845308aa 0x229c0af81270f6e 0x5c03382bb00ea 0x115409386e8808b) (w 0x9b4114405d80ce 0x19c22c804500ba 0x1a0409386f2808b 0x1160338455008a)) (q (w 0x19f202ec453075d 0x223a033c5730582 0x19f403ac1270582 0x228c09680670a46) (w 0x1154340805d0c72 0x5c022886300a6 0x2e7c03a405d810a 0x5c02982c10292))) (q (q (w 0x1d44370820280cf 0x1d626389bf1706 0x12c461384810125 0x1d440d78321096a) (w 0x5ac038842d0166 0x76407e807502be 0x15cc5cf84c70dd2 0x1a0429d80530aea)) (q (w 0x1c414882d880e3 0x16943b388710bc2 0x116422b805d026a 0x1140338037010a) (w 0x114c00b868110c6 0x97c13f403788aa 0x14ec01b86950d4e 0x5c02984550d02))))))) (q (q (q (q (q (q (w 0x1a042a1804510c6 0x2a7a01bc67b08aa 0x11401b8147002e 0xdc0ae82c3011e) (w 0x30143404053808a 0x17600b84b308aa 0x17416289c910c5 0xdc02984b307f2)) (q (w 0x97c5cc4037808a 0x14e0af8455008b 0x17601b80171366 0x2543b1406789de) (w 0x3f410e80d10f0e 0x19f4404809f0dd2 0x19c02e8455007a 0xac40af82b70522))) (q (q (w 0x116401b82ad08a6 0xce0b5803280e3 0x1e1a03ac58909e5 0x1ba403dc21d00fe) (w 0x1fe22c845308aa 0x20602e84550dd1 0x20410e861513a9 0x17422a84b900fe)) (q (w 0x19c2b9852b02be 0x1c42ba8453006e 0x1434153405d802e 0x115c02e807f8512) (w 0x1c42b9803708a6 0x2b4202ec067002e 0xfc03d84d1030e 0x174040821d0f0e)))) (q (q (q (w 0x1c42b9852b02be 0x5c229845900ce 0x874321405d806e 0x5c01b805d0196) (w 0xc045cf86e880cf 0x26c4297844108aa 0x17400b82b50aea 0x121c3204071806e)) (q (w 0x32c038821d00ce 0x5c01b805d1362 0xde09a8670802f 0x1760e681c3166d) (w 0x1a2a033c23d0a9d 0x49c3c140719702 0x2e7c056895480f7 0x23e2238ba88103))) (q (q (w 0x202049c3090735 0x150c5b240818092 0x76c0c684c1104e 0x193c32285cb0c06) (w 0x28ac57d82ee8137 0x2ae093867c8143 0x2b609384650835 0x11c11c82ed1461)) (q (w 0x21541c883a1074a 0x2e04542845708ca 0x6540328127043a 0x19426b816f179a) (w 0x18e4351404782de 0x241a058c7310daa 0x2ce0ba8891090e 0xa2441e81c515d1))))) (q (q (q (q (w 0x21545438b2b0566 0x8c057825502be 0x119400380b3003a 0x82a011c25f08ba) (w 0x5bc5e681e9032a 0x45a057c12700ca 0xfac1d28b2b0566 0x1744488a870722)) (q (w 0x121c58b8b81043a 0x5d44fe89070aaa 0x8c0578051029e 0x1c004812704be) (w 0x8e22b846508ba 0x49c17c80331545 0x8c22b8051000e 0x241c02384868047))) (q (q (w 0x8e22e80090046 0x5d417c8a8d0719 0x217c0af40238046 0x1940b780070046) (w 0x1940b781e9030e 0x18e4352404784aa 0x27f2032c6d70ee6 0x2ce34480af893e)) (q (w 0x2b44fe849912b1 0x19dc05581f304c2 0xa205ac461008e 0xf5412580bb0056) (w 0x210c41f8517013a 0xbb4024839110b6 0x49c1b18333068e 0x5d454686810932)))) (q (q (q (w 0x27f42aa846505f2 0x20dc2f28597162e 0x2d41b287970bce 0x19dc00380090156) (w 0x118413080ad008e 0x2d8a014c0af08ba 0x5ec0908687031e 0x1dfc014805b03b6)) (q (w 0x11943cb85e10ece 0x2a34055802303e6 0x11c33b82f902ea 0x2cc2308261015a) (w 0x11843408bc908ae 0x26b43b487708047 0x1b7419b88a28053 0x10a436a402b8d52))) (q (q (w 0x21c041854a808f 0x20e10e88a51716 0x21e3cb87d11625 0x2c92056c897097d) (w 0xc34540af8756 0x2d633783228167 0x2e2a05ec9ad0d1d 0x68c05740bf842a)) (q (w 0x12a424f860c815f 0x30e11887fe8183 0x2e22062c48907f9 0x21cc04040c7893e) (w 0x32e546868a8193 0x34e21084231001 0x37634083d90d19 0x49c3dc85231081)))))) (q (q (q (q (q (w 0xb8c1df888e81bf 0x3960ae82ad024e 0x2252074c1271861 0x9d45cf8aef024a) (w 0x5c44a815902ba 0x1c5c07480df01ca 0x2b0a06fc127055a 0xab409385230986)) (q (w 0x1a2a06fca0d01be 0x95c34540e58a32 0x3b63e1868a81d3 0x1b92079c4a9067d) (w 0x2ac3fb40f58156 0x1acc017871c81f7 0x1a02080c72b0e3e 0x9544274103805e))) (q (q (w 0x97c0b8882f03d2 0x41e02d80630cee 0x1ce408384e5148d 0x40c3fe87f1032e) (w 0x5c229800301a2 0x42402a81208207 0x22ac2f08767023e 0x209c07e8743020e)) (q (w 0x5c080867d0206 0xf4001845708a6 0x177c1de892680ab 0xc8435686c5020e) (w 0x1b0c35d854301fe 0x15404f86b50d6e 0x115c001803d0202 0x15633a801708a6)))) (q (q (q (w 0x7c408f81070d19 0x115c01e81010a76 0x5c33e8a630d02 0x15424280830116) (w 0x15633a84530006 0x1e2c48e84f703cd 0xbac17681a510d2 0x8dc10c8939001a)) (q (w 0x12340b38485053a 0xfba045c003175a 0x251207ec485134a 0x12140018105062e) (w 0x209c01786ac8203 0x15434085430ffa 0xc01e8453002e 0x9fc25389aa805f))) (q (q (w 0xc29182930102 0x72c53f8058807b 0x37c0af89a30ae2 0x1a6202ac0170006) (w 0x50407d405994de 0x1ec340405980b2 0x14402c800300f7 0x16206fc4690006)) (q (w 0x64202cc4690006 0x16406f8307025a 0x9840018b9880b3 0x253c302400380b2) (w 0x183202ccab30992 0x2e6206fc45508ae 0x11545e5410388aa 0xb5c443870e820b))))) (q (q (q (q (w 0x19142f5860306ba 0x5c22982510c9e 0x4d409941098bfa 0x41c08487150d4a) (w 0x9042fe850508a6 0x7cc03a4109824e 0x1b2c36e86d70bf6 0x15fc3f686770212)) (q (w 0x116400b8291038e 0x156c24c810506ca 0x3e203ac12708f6 0x1e40e98113033e) (w 0x115c1f9876c80f3 0x3e4242893881f3 0xba084c45508a6 0x2ecc41d807905c6))) (q (q (w 0xd3c1a2835109b6 0x11f423b845308b2 0xacc154802e80f3 0x67403f810b88b2) (w 0xdda03fc45308ae 0x115c03c83710b0a 0x2c04840798a4a 0x25741a88b1100ae)) (q (w 0x57c0c18a8e80af 0x1e6084855500f2 0x1745c8876d12b9 0x115c22c802f04e2) (w 0x564082847d08ee 0x156a02ec0530216 0x24623d80df0a1a 0x126410d809b09e9)))) (q (q (q (w 0x2443f382291212 0x7240fd895d0cee 0xb8c340876d03da 0x174093895100ee) (w 0x5c22a80530216 0x11f423b836508b2 0x114c03c825b020a 0x49c081405388ae)) (q (w 0xa5c083805880bb 0x19ec34786890cfa 0x257202cc5fd002e 0xddc1a7835100ea) (w 0x11dc22b855b062a 0xdc4082847d08f6 0x146c02c868280eb 0xdc4343867500ea))) (q (q (w 0x174017827101f2 0x4141b2845902b2 0x166029845300f2 0xbc164852500ad) (w 0x1640af826b1136 0x11dc00b845900a6 0x218c082847b08fa 0x45c0178bc880a7)) (q (w 0x11dc22b837706a2 0x8e411d826508fa 0xc5422c84550d02 0x11ec029823d0ab6) (w 0x11ec029823d1216 0xdc33a40538966 0x25f429687a0806f 0x166408868a80af)))))))) (q (q (q (q (q (q (q (w 0x1a2a018c4850061 0x144c345405d8432 0x1de28b868a80eb 0x121a03cc4850d15) (w 0x148c34540918a0a 0x37e1c3868a8137 0x1a2a07cc38b0d15 0x8743454103871e)) (q (w 0x426292868a820b 0x1a2a085c21f0d15 0x244c345410d9122 0x45e4be868a8223) (w 0x1a2a08dc3f30d15 0x198434541238ef6 0x4be1d1868a824b 0x1a2a098c97f0d15))) (q (q (w 0x285c34541339272 0x4e62828226826b 0x1a2a051c0a30d15 0x240c345413d91c6) (w 0x506465868a827f 0x1a2a0a2cb370d15 0x293c345414993ae 0x5365b8868a8297)) (q (w 0x1a2a0a7cb9f0d15 0x24ec345415d9716 0x59650d868a82c3 0x1a2a0b3c3970d15) (w 0x133c345416994ba 0x12e025868a82d7 0x1a2a0b6c4d10d15 0x224c345416f9786)))) (q (q (q (w 0x5e65ef868a82ef 0x1a2a0bdc8230d15 0x56c345404d809a 0x5fe4ea868a82b7) (w 0x1a2a0c1c2930d15 0xae4345416382c6 0x96012868a830f 0x1a2a0c4c9ed0d15)) (q (w 0xd434540498092 0x50e0a1868a806b 0x1a2a01fc03f0d15 0x2fc345408f811e) (w 0x286050868a817f 0x1a2a040c0810d15 0x32434540838106 0x3ce079868a8193))) (q (q (w 0x1a2a045c08b0d15 0x40434540fd81fa 0xbe017868a8203 0x1a2a01ec03d0d15) (w 0xc345405580aa 0x1fe03f868a8007 0x1a2a02bc0570d15 0xdbc2cf40318062)) (q (w 0x6461b58628831f 0x237a0cdc37d00e9 0xc3c52c40af815e 0x1f603e80e4834f) (w 0x2dd40f98a6d0bcd 0x6be231882a8357 0xd9410484a91389 0x6ce26384f08363))))) (q (q (q (q (w 0x19f20dac0db0ad9 0x6d43b84037806e 0x70637586e3036b 0xb720e1c4131531) (w 0x18f40f985eb0fbe 0x19dc26f8af70e8e 0x49c4168b170e22 0x120418785430dda)) (q (w 0xfd4397817905de 0x26c2ad89a7074e 0x1b41a984c70e8a 0x6ac33b41c9829e) (w 0x1c442fa8b15052a 0x131c380812704c2 0x49424582330d72 0x2cc4b582ef0e5e))) (q (q (w 0x127c252874701d2 0xd4c38081c90932 0x2ea074c14f00da 0x24e19d80b90126) (w 0x33a05cc4d51761 0x1fc11140cf852a 0x236a03fc2371322 0xbb409a83310202)) (q (w 0x57403f813305d6 0x61403c84570166 0x32c0b981750246 0x57209ac0070012) (w 0x4d4051845500fe 0x24091818500f2 0x22a03fc0cb02ea 0x1e40a5815d02de)))) (q (q (q (w 0x4bc2d880fc8117 0x57c0f0805d0062 0x22c00581431472 0x14c22b8017009a) (w 0x61403c8a550166 0x13603f80cb0246 0x42c0b4807d0229 0x12ec006803b0352)) (q (w 0x236c51c83310af2 0x1eaa01dc0b30106 0x2c8a02ecacf0386 0x1f60898115028e) (w 0x49451184a50a6d 0x2b402e807500fa 0x57c021804f14f2 0x2c43280bf000a))) (q (q (w 0x115c00b802f0076 0x61403c80b308b2 0x5c4093807f0246 0x32002c0cb009a) (w 0xbba021c12f0216 0x1e41a4804d8c82 0x23dc07980ae80bb 0x1740a58017022e)) (q (w 0xcc4005815d0722 0xbd4186831105ee 0xd24050816505de 0xba02ec00500f2) (w 0x49c22c8129022a 0x5bc1d281410eca 0x42406480ad01f2 0x28402c811b0312)))))) (q (q (q (q (q (w 0x174092812f0692 0xcb409f407d80f2 0x2c6c2568027001a 0x1fe03c84eb02b2) (w 0x59406f845711f9 0x17417580050692 0x2cc17e408b80f2 0x16453c845711a6)) (q (w 0x17417580050692 0x1f4045805700f2 0x15c059807e80af 0x141a4816500b2) (w 0x1f403c805d05d6 0x2c22b833080af 0x1e41a4816500ae 0xbd44ef400b802e))) (q (q (w 0x4cc2aa813e80af 0x3202ec07908aa 0x45c57f82fb0206 0x15c48e82e900ba) (w 0x13c00b800500f2 0x2472027c00b0262 0x1e402782ed08ae 0x4040f488da809f)) (q (w 0x1c530802709ee 0x1405982fd027e 0xbb409e845705d6 0x2c02784bb002e) (w 0x2cc57f402780f2 0x5c002805d022e 0x20c4734057804e 0x7844c888df02ba)))) (q (q (q (w 0x4f455481330302 0xba44c9831105ee 0x12ec00b800500f2 0x9c005804f038a) (w 0x1422b8056800b 0x150405980fa800b 0x36408f400b81ea 0x25c599402780be)) (q (w 0x15e0598466809f 0x1f64478816b180d 0x1760a282af0566 0x7b403ec775023d) (w 0x68c3c881e500b6 0x11203fc1710156 0x4ec31540458166 0x1e405a86208117))) (q (q (w 0x131c0bc80150902 0x53c036808f083e 0x3dc3ac853f03ba 0xffc1698733052e) (w 0x38c07f40158522 0x7140368bf10eb2 0x20c0a28079035a 0x774378804b02fe)) (q (w 0x1ccc169853f0a86 0x12e382829107fe 0x103c32c81d5002a 0x56234874705a6) (w 0x6c2036c86102d9 0x11bc19785fb08ca 0x17a433287cf0ace 0x1ddc4e789ad0bc6))))) (q (q (q (q (w 0xffc02280b3052e 0x11a40058003084a 0x6c41974003824e 0xb62047c46908de) (w 0x17ac23480ab14de 0x12a438240978c5a 0x2ac40c8815f06ca 0x100c1be83bd0222)) (q (w 0x119402286fb0642 0x1c0c37e80ff100e 0x2cc3408097052e 0x49c0558a6f084a) (w 0x18843ed860308d2 0x19dc3cb804a812f 0x9e458b80c7032a 0x2862025c2dd03da))) (q (q (w 0x22140b6803f030e 0xb740f6804b013e 0x157414882a3028a 0x25c16c80b3024e) (w 0x2ac537862d0bd6 0xf74173403f88d2 0x11a43d685b70d3a 0x12c00180fe8097)) (q (w 0x119418282410aba 0x3cc32c836d0362 0x2c0c1e7804506ca 0xfc23880b308de) (w 0x11a409380ab14de 0x3340b04003884a 0x4140a68a870522 0x12e1ea8472807f)))) (q (q (q (w 0xba02ec05d02ed 0xcdc493402f88b2 0x17ac05e4097832e 0x1c2204fcb290c7a) (w 0x19ea04fc09f01fe 0xb742f087670cd6 0x27c0c681e503da 0x1a434380ab0d06)) (q (w 0x17f4511847f025a 0x12542598559094a 0x115c02984590902 0x1154340801708a6) (w 0x4e4017802100b6 0x49c004801d003e 0x1400f8021092e 0x7400f813908a6))) (q (q (w 0x98425940098012 0x7e12a84b2803b 0x8612285fb008d 0x1a0c5b1863d10dd) (w 0x1a2441a822d0992 0x19dc03188790d0e 0x21e408789090042 0x140b185fd006e)) (q (w 0x116422b80170482 0x1a0429f8127003a 0x19dc22984b308aa 0x26004800710be) (w 0x5d4004801f02bd 0x1154340853f008a 0x12da004c0ab0966 0x47405886cd048a))))))) (q (q (q (q (q (q (w 0xb742f087670cde 0x56c1cf847f025a 0x26ec11e80cd00ee 0x2b4442a81ed0472) (w 0x2ac22b805308b2 0x2540028187020a 0x12040ba810d014e 0x63422a84530106)) (q (w 0x1e74017800900ba 0x3fc367401d824e 0x21e401b8683106a 0x20f444288b71212) (w 0x29c00e8677035a 0xbc002805d012a 0x2ac3ce868f021a 0x5c003812702ea))) (q (q (w 0x115c029845908a6 0x1e004827908aa 0x66a004c127006d 0x3c049401d8a36) (w 0x6941188040801f 0xa3200fc7ed02e2 0x102010c1bf038e 0x5c40ca81a10706)) (q (w 0x3542bb40418fda 0x12a412a8852808f 0x1841bf4053916e 0x1a60688a4700bb) (w 0x1a3202ec05d023d 0x118402b853900a6 0x24e22a846308b6 0x31a04fc3650d12)))) (q (q (q (w 0x2cd40108327033a 0x19ec4dd825f02be 0x1e4c06680db16d6 0x118c22d846100ae) (w 0x15ec0af402188aa 0x2f745b5849f04aa 0x230c02d80630cee 0x15c60687930042)) (q (w 0x1154231845b08c2 0x292c05c86768143 0x18c343825f02be 0x291c55a825505fe) (w 0xb94339805300d2 0x1f6c34480a116d6 0x11cc31686210b5a 0x116c2308057013e))) (q (q (w 0x1154606879308c6 0x1fc067867a80a7 0x18c34385090cee 0x3445238ab5080e) (w 0x18b42c685ad084e 0x1fe58986210fb6 0x10dc0ba8291108d 0x97c24b82d91376)) (q (w 0x27e04887510e06 0x26ec4ec803302bd 0x13040cc8b168067 0x8bc04484c70cee) (w 0x16fc17981bb0326 0x288416c85ff0c66 0x27c0198707009e 0x2acc04c831d05e2))))) (q (q (q (q (w 0xed4090881906be 0x116c23080570a72 0x1154093800b08c6 0x180c2e585eb06d6) (w 0x9c31388370c42 0x3034589862d0b5a 0xce3c980db019a 0x19dc12f884f0081)) (q (w 0x19ec03189bb051a 0x2dac06680db0066 0x1fc33982d90522 0x118c23080570f26) (w 0x1154093800b08b6 0x3034589862d0bd6 0x20bc42781e88067 0x19dc0618bdd02e2))) (q (q (w 0x47402d8063012a 0xdac3c980331186 0x3034589862d0b5a 0x108c062403380a6) (w 0xc7c4f040418132 0x180c1af835d05e6 0x26402084710c42 0xf742d680270242)) (q (w 0x2342020c36b07c2 0x7dc0fa849d0682 0x18c408f87670f5e 0x11c42da84250802) (w 0x193c1ae8ab3089a 0xf74020860b0c5a 0x13ca020c36b07c2 0x182c3278ab10682)))) (q (q (q (w 0x168c08e4053845a 0x160c24e80d509ea 0xbcc0298151009e 0xff42da85ed0c62) (w 0xf74212842301a6 0x18402f836b07c2 0xa7c23840538082 0x2052029c36b00a6)) (q (w 0x18c33b805303da 0x10629c804100b6 0x17840b8897b03d1 0x19dc062811d0ece) (w 0x108c02d806300be 0x14c456835e80a7 0x14c06c804680a7 0xf8406985ed05e6))) (q (q (w 0x66400f815e808f 0x15243f6818b0122 0x116c2308057105a 0x64a00fc45508c6) (w 0x7bc0ef8a27144a 0x1f40f6801f0cee 0x2acc178801b0802 0x181c2f0835f06ba)) (q (w 0x4842d487670b8e 0x11c00080610132 0x1e4c60681270016 0x34c2de85f3076a) (w 0xcc1ee83e10846 0x1a2401086728003 0x1041f0805d00d2 0x3034093800b0066)))))) (q (q (q (q (q (w 0x116c23080570f26 0x16b41da845508c6 0x11c431087db0c5a 0x13c08e40018002) (w 0xa0c382401b804e 0x1364260818d033a 0x1d6412f825502be 0xcf404987570e9e)) (q (w 0x10242838509063a 0x2074332840715e2 0x14e400d85a50bae 0x11ac1b383fd06ca) (w 0x49c00580410002 0xcc1ee83e1076a 0x118402b8793181a 0x6e22a846308b6))) (q (q (w 0x64c16e81df03f1 0x159a00fc15502a6 0x24ac0ab87c70372 0x19943b385e1143e) (w 0x2da010c1210b4a 0x287c0468021005a 0x17842d385970b26 0x7a010c1210ece)) (q (w 0x4c00883610642 0x6dc152822b016e 0x178401082dd05b2 0x1d9c2cb85c70c0e) (w 0x18409085a70b52 0x354068804f0b06 0x10400d80db01b2 0x15c3c981270016)))) (q (q (q (w 0x1154231845b08c2 0xf742f9846b076a 0x17742e685c107c2 0x3034000836707fa) (w 0x118402b8c010066 0x1a0c22a846308b6 0x6130867108b6 0x116c2308b6b00ad)) (q (w 0x622a800108c6 0x11542318c0100ad 0x1a14000846108b6 0x98c217400188aa) (w 0x6400084630786 0x2008c45500a2 0x1da000c0110072 0xd82008c23d0462))) (q (q (w 0x434040139576 0x95452881448033 0x21341f581488037 0x268c2b8801b00aa) (w 0x2cb4543401f8002 0x1c9a010c15f086e 0x7a013c6850002 0x5d4086402d8136)) (q (w 0x202019c0eb0256 0xc0c0bd402d805a 0x5c405440398102 0x26b404584308083) (w 0xce42f085f10c3a 0x6d43b88b790ece 0x406e4047813a 0x14629f8018809f))))) (q (q (q (q (w 0x14e003806d005d 0xee42d486070025 0x6408380050242 0x4e028802708a6) (w 0x1bec38583b7008d 0xf5c22b84690026 0x49c00c809d07a2 0x482009c027009e)) (q (w 0x1bfc3878107087e 0x49c00987430e3e 0x6404e8457002e 0x4e0138453009e) (w 0xedc32b83210381 0x6400080050a86 0x4c2fe882708a6 0x114c00c8001013a))) (q (q (w 0x9c042802700a2 0x414010802e8027 0x114093800704aa 0x863c18018800f) (w 0x9c0278013000e 0x22003c67100a2 0x1e0c003802708b2 0x5f2003c0010d02)) (q (w 0x35c2f585ad0b32 0x2602588cf0c5a 0x4ca009c79f0031 0x403c813f05d6) (w 0x39a013c45f08ca 0x20b424886770902 0x11e1488762805f 0x192027c2550025)))) (q (q (q (w 0x16c4ed81e70686 0xb74090829103da 0x4642f585ad05b2 0x36c02340558f72) (w 0x1cec380807901d2 0x60c02a862d08de 0x1c04d8049083e 0x10c17740478026)) (q (w 0x59c4d48329065a 0xb72021c02300f2 0x28942548759031e 0x1ddc2f083650842) (w 0xcdc3848767119e 0x4c00380030056 0x2ea015c09d0232 0x12a40908667001e))) (q (q (w 0xd943b386650b2e 0x17842f185e501ae 0xa5c4d687630012 0x1c01586ff0e86) (w 0x260098043013a 0x1cec38080290e99 0x13c0af80470012 0x464000800b08ce)) (q (w 0x14412f8019013a 0xef404b40098026 0x3fa007c119026e 0x178405281190892) (w 0x2ac04e81210ece 0x142fe8107001e 0x4c004801708ae 0x28ba002c01900a2))))))))) (q (q (q (q (q (w 0x401680ed006a 0x3fc237873a8013 0x1884004868f0a6a 0x2a1c06688a30ece) (w 0x13c011815f00da 0x6408c800708ce 0x41413c801304be 0x14c0288001000a)) (q (w 0x144009825f000a 0x264e28012800b 0xe2007c25f0025 0x10cc0768249034e) (w 0x3c0048049081a 0x62402640178026 0x59c195841701ca 0x38437d402380f2))) (q (q (w 0x16644d6812100de 0x233c31685eb0b5a 0xa63e5809d0096 0xd94254845d17a5) (w 0x6400980070052 0xa6347845d07fe 0x2f6c02d80410ced 0xb642f087670242)) (q (w 0x1c843808023052e 0x27402880130052 0x1a3c229845d0032 0x5c005800f0012) (w 0x4a004c00500a2 0x15544fd400f962e 0x3c4038800d004a 0x3c54380ef0832)))) (q (q (q (w 0x4c0028009020a 0x642a1867900a2 0x140d78674800b 0x12040de86768013) (w 0x1433a400d8cd2 0xdf420f8936801f 0x5e003801100ce 0x109449b837d0021)) (q (w 0x1b9c19080170ffa 0x42a186570dda 0x640098031000e 0x240078459009e) (w 0x46000804f104e 0x1fb433b87970029 0xb7414881ed13b6 0x11bc31685eb05b2))) (q (q (w 0x26c02487b9083e 0x5e00980070002 0x1f32011c0870eb1 0x1d40c8851b002a) (w 0x109449b837d077a 0x30418e86770046 0x1e40b38083037a 0x2400980070002)) (q (w 0x54001868e802b 0x440af8019002e 0x2c0098009008a 0x1cc3f68676802b) (w 0x1c0407482c5038e 0x1ee420f801f00f2 0x11404d8049007a 0x742b240178026))))) (q (q (q (q (w 0x6cc48e401d8806 0x4cc01382ed0932 0x153200fc0790002 0x67c13e803b041a) (w 0x158c2638059031a 0x7429a801f0a36 0x17543ed8665106e 0xb642f085e30bce)) (q (w 0x19dc3a3829703e6 0x6f4060831d0e02 0x403c81670106 0xba00fc4590e9a) (w 0x180c337835b05e2 0x8e19089ad0bc2 0x6c14481bf15d1 0xd940118701020a))) (q (q (w 0x4c24f84a9178e 0x19bc00687f28047 0x1c0414b82d90bc2 0x4140198a86801b) (w 0x8c3a3800d04f2 0x5c3a6801f0e8a 0x440af8001002a 0x2c0098009008a)) (q (w 0x1c92006c00f08b2 0x7b44ed87ed0686 0x17ac16c82dd0522 0x1ee420f846f0c5a) (w 0x4c003809b0092 0xa5c00e40158e42 0x1f6c332831d0df6 0x188c03c8167007e)))) (q (q (q (w 0x1cac04780030c42 0x34390801500d6 0x440af80190002 0x2c0098009008a) (w 0x44138800f08b2 0xe0098009008a 0x1fb439f80870ced 0xb7414881ed13b6)) (q (w 0x11bc31685eb05b2 0x26c02487b9083e 0x2e39d8013000e 0x7b437f801b15d1) (w 0x18b42f582dd135a 0x12a45e383650096 0x1cec00c8013008a 0x1bfc0828928801b))) (q (q (w 0xa441518297178a 0x2c4c31685eb05b2 0x2c3a1800d0e7e 0x116439d84af000e) (w 0x57c001870f104e 0x4022800f0022 0x2fec00480050026 0xe0028be1000a)) (q (w 0x11643ef4005806e 0x403d80050006 0x98401040018ce2 0x130002) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1.H4 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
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
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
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
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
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
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h8 h59 h72 h92 h95 h111 h115 h125 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u28 := (R u92 Z1394 92)
  have u34 := Z1712
  have u98 := Z1713
  have u47 := (R u111 Z2382 111)
  have u51 := (R u115 Z2594 115)
  have u123 := (R u59 Z3018 59)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u119 := (R u127 (R u111 Z3260 111) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3898 u8 8) u72 72)
  have u81 := (R (R Z3899 u8 8) u72 72)
  have u33 := (R (R Z3904 u8 8) u72 72)
  have u97 := (R (R Z3905 u8 8) u72 72)
  have u50 := (R (R Z3910 u8 8) u72 72)
  have u114 := (R (R Z3911 u8 8) u72 72)
  have good : Claims4 f s2077876 := ⟨⟨⟨⟨⟨(R u1 Z8 1),Z1215,Z2285,Z3661⟩,⟨(R u65 Z446 65),(R (R Z1471 u31 31) u61 61),Z2488,(R (R Z3907 u8 8) u72 72)⟩,⟨Z695,(R u34 Z1800 34),(R (R Z2910 u119 119) u128 128),Z4056⟩,⟨(R u82 Z997 82),Z2076,Z3325,(R u82 Z997 82)⟩⟩,⟨⟨(R u65 Z127 65),Z1280,Z2330,Z3758⟩,⟨Z529,Z1515,(R u115 Z2679 115),Z3931⟩,⟨(R (R Z749 u31 31) u47 47),Z1866,(R Z2989 u50 50),Z4105⟩,⟨Z1063,(R u98 Z2148 98),Z3458,Z1063⟩⟩,⟨⟨(R u65 Z226 65),Z1341,Z2369,Z3816⟩,⟨(R u92 Z597 92),Z1542,(R (R Z2750 u119 119) u125 125),Z3959⟩,⟨Z796,(R u34 Z1922 34),(R u63 (R u59 Z3031 59) 63),Z4131⟩,⟨(R u82 Z1107 82),(R u111 Z2197 111),Z3525,(R u82 Z1107 82)⟩⟩,⟨⟨Z318,(R u92 Z1430 92),(R u127 (R u111 Z2425 111) 127),Z3868⟩,⟨Z643,(R u92 Z1649 92),Z2795,Z4032⟩,⟨Z917,(R (R Z1984 u47 47) u55 55),(R (R Z3198 u61 61) u64 64),Z917⟩,⟨Z1156,Z2241,Z3614,Z1156⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z1231 u72 72),(R (R Z2300 u47 47) u61 61),Z3686⟩,⟨(R u65 Z452 65),(R (R Z1495 u95 95) u125 125),(R u115 Z2623 115),(R (R Z3914 u8 8) u72 72)⟩,⟨Z713,(R u34 Z1812 34),(R u59 Z2928 59),Z4064⟩,⟨(R u82 Z1009 82),Z2096,Z3335,(R u82 Z1009 82)⟩⟩,⟨⟨Z139,(R u18 Z1293 18),Z2339,Z3762⟩,⟨Z547,Z1528,Z2690,Z3939⟩,⟨(R u111 Z759 111),Z1881,Z2997,Z4112⟩,⟨(R Z1070 u81 81),(R u98 Z2157 98),Z3464,(R Z1070 u81 81)⟩⟩,⟨⟨(R u65 Z233 65),(R u92 Z1369 92),Z2375,Z3829⟩,⟨(R u92 Z610 92),Z1548,Z2755,Z3965⟩,⟨Z819,(R u98 Z1937 98),(R u59 Z3073 59),Z4138⟩,⟨(R u82 Z1114 82),(R u111 Z2209 111),Z3542,(R u82 Z1114 82)⟩⟩,⟨⟨(R Z350 u72 72),(R u92 Z1437 92),Z2435,Z3877⟩,⟨Z654,(R u98 Z1735 98),(R Z2804 u114 114),Z4039⟩,⟨Z951,Z2016,Z3220,Z951⟩,⟨(R (R Z1180 u95 95) u119 119),Z2254,Z3618,(R (R Z1180 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z1259 u17 17),(R u111 Z2306 111),Z3706⟩,⟨(R Z509 u66 66),Z1500,(R (R (R u115 Z2641 115) u119 119) u123 123),Z3918⟩,⟨Z720,(R u98 Z1828 98),Z2958,Z4070⟩,⟨(R Z1044 u17 17),(R Z2112 u97 97),Z3375,(R Z1044 u17 17)⟩⟩,⟨⟨(R (R Z190 u66 66) u72 72),(R u92 (R u82 Z1316 82) 92),Z2355,Z3794⟩,⟨Z559,Z1533,(R (R Z2721 u55 55) u61 61),Z3946⟩,⟨Z780,(R Z1900 u97 97),Z3004,Z4119⟩,⟨Z1076,(R u98 Z2163 98),Z3489,Z1076⟩⟩,⟨⟨Z244,(R u92 Z1421 92),Z2379,Z3847⟩,⟨Z622,Z1552,Z2781,Z3971⟩,⟨(R u18 Z890 18),(R u98 Z1944 98),(R (R Z3097 u28 28) u64 64),Z4160⟩,⟨(R u82 Z1121 82),Z2227,Z3575,(R u82 Z1121 82)⟩⟩,⟨⟨(R u1 Z417 1),(R u92 Z1441 92),(R (R Z2459 u47 47) u64 64),(R (R Z3895 u8 8) u72 72)⟩,⟨Z664,Z1746,(R (R Z2881 u55 55) u64 64),Z4046⟩,⟨(R u115 Z961 115),Z2051,(R (R Z3225 u125 125) u128 128),(R u115 Z961 115)⟩,⟨Z1187,Z2259,Z3633,Z1187⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1271,(R u111 Z2315 111),Z3739⟩,⟨Z517,Z1507,Z2647,Z3925⟩,⟨Z724,(R u98 Z1841 98),(R (R Z2964 u123 123) u125 125),Z4077⟩,⟨Z1053,(R u34 Z2131 34),Z3439,Z1053⟩⟩,⟨⟨(R u1 Z205 1),(R u92 (R u82 Z1325 82) 92),Z2364,Z3806⟩,⟨(R Z588 u28 28),Z1538,Z2733,Z3952⟩,⟨Z787,(R u34 Z1910 34),(R u63 (R u59 Z3019 59) 63),Z4123⟩,⟨(R u18 Z1089 18),(R u59 Z2178 59),Z3496,(R u18 Z1089 18)⟩⟩,⟨⟨(R (R Z299 u66 66) u72 72),(R u92 Z1426 92),(R u127 (R u111 Z2418 111) 127),Z3856⟩,⟨Z633,(R (R (R Z1629 u28 28) u31 31) u64 64),Z2788,Z3978⟩,⟨(R u82 Z906 82),Z1958,(R u92 Z3117 92),Z4164⟩,⟨(R (R Z1151 u31 31) u55 55),Z2233,Z3595,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z437 65),Z1447,(R u111 Z2465 111),(R (R Z3901 u8 8) u72 72)⟩,⟨Z670,(R u115 Z1791 115),Z2904,Z4050⟩,⟨Z970,(R Z2061 u72 72),Z3318,Z970⟩,⟨(R Z1205 u8 8),Z2268,Z3641,(R Z1205 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1217,(R (R Z2297 u47 47) u61 61),Z3680⟩,⟨(R u65 Z447 65),(R (R Z1473 u31 31) u61 61),(R (R (R (R Z2512 u17 17) u33 33) u50 50) u51 51),(R (R Z3908 u8 8) u72 72)⟩,⟨Z701,(R u34 Z1802 34),(R Z2911 u128 128),Z4060⟩,⟨(R u92 (R u82 Z998 82) 92),Z2083,Z3327,(R u92 (R u82 Z998 82) 92)⟩⟩,⟨⟨(R u65 Z128 65),(R Z1282 u81 81),Z2331,Z3759⟩,⟨Z531,Z1516,(R u115 Z2680 115),Z3935⟩,⟨(R (R Z750 u31 31) u47 47),Z1867,Z2992,Z4109⟩,⟨Z1064,(R u98 Z2151 98),Z3460,Z1064⟩⟩,⟨⟨(R u65 Z227 65),(R u59 Z1357 59),Z2370,Z3823⟩,⟨(R u92 Z599 92),Z1545,(R Z2751 u125 125),Z3960⟩,⟨Z809,(R u34 Z1924 34),(R u63 (R u59 Z3037 59) 63),Z4132⟩,⟨(R u82 Z1108 82),Z2200,Z3536,(R u82 Z1108 82)⟩⟩,⟨⟨Z320,(R u92 Z1432 92),(R u127 (R u111 Z2427 111) 127),Z3873⟩,⟨Z647,(R (R Z1656 u95 95) u128 128),Z2799,Z4034⟩,⟨(R (R Z941 u17 17) u51 51),(R Z2007 u119 119),(R (R Z3199 u61 61) u64 64),(R (R Z941 u17 17) u51 51)⟩,⟨(R Z1176 u95 95),Z2242,Z3615,(R Z1176 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z1234 u72 72),(R (R Z2302 u47 47) u61 61),Z3688⟩,⟨Z455,(R (R Z1496 u95 95) u125 125),(R u115 Z2624 115),(R (R Z3915 u8 8) u72 72)⟩,⟨Z716,(R u34 Z1813 34),Z2946,Z4067⟩,⟨(R u92 (R u82 Z1011 82) 92),Z2100,Z3337,(R u92 (R u82 Z1011 82) 92)⟩⟩,⟨⟨Z141,(R u18 Z1305 18),Z2341,Z3763⟩,⟨Z548,Z1529,Z2691,Z3940⟩,⟨(R u111 Z763 111),Z1886,Z2998,Z4113⟩,⟨(R Z1071 u81 81),(R u98 Z2158 98),Z3465,(R Z1071 u81 81)⟩⟩,⟨⟨(R u65 Z237 65),(R u92 Z1370 92),Z2376,Z3830⟩,⟨Z613,Z1549,Z2761,Z3966⟩,⟨(R Z825 u72 72),(R u98 Z1938 98),(R u59 Z3074 59),Z4139⟩,⟨(R u82 Z1115 82),(R u111 Z2214 111),Z3543,(R u82 Z1115 82)⟩⟩,⟨⟨(R Z351 u72 72),(R u92 Z1438 92),Z2446,Z3878⟩,⟨Z656,(R u98 Z1736 98),(R Z2805 u114 114),Z4040⟩,⟨(R u115 Z952 115),Z2019,Z3222,(R u115 Z952 115)⟩,⟨(R (R Z1181 u95 95) u119 119),Z2255,Z3619,(R (R Z1181 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z1262,Z2307,Z3733⟩,⟨(R Z510 u66 66),Z1501,(R (R (R u115 Z2642 115) u119 119) u123 123),Z3919⟩,⟨Z721,(R u98 Z1836 98),(R (R Z2959 u123 123) u125 125),Z4074⟩,⟨(R Z1048 u17 17),Z2117,Z3420,(R Z1048 u17 17)⟩⟩,⟨⟨Z194,(R u82 Z1319 82),Z2361,Z3800⟩,⟨Z560,Z1534,(R (R Z2722 u55 55) u61 61),Z3949⟩,⟨Z781,(R Z1903 u97 97),(R Z3013 u114 114),Z4120⟩,⟨(R u18 Z1081 18),Z2166,Z3491,(R u18 Z1081 18)⟩⟩,⟨⟨(R (R Z270 u2 2) u8 8),(R u92 Z1423 92),(R u127 (R u111 Z2411 111) 127),Z3848⟩,⟨Z628,Z1606,Z2782,Z3972⟩,⟨(R u18 Z891 18),(R u98 Z1948 98),Z3111,Z4161⟩,⟨Z1126,Z2229,Z3578,Z1126⟩⟩,⟨⟨(R u1 Z420 1),(R u92 Z1442 92),(R (R Z2460 u47 47) u64 64),(R (R Z3896 u8 8) u72 72)⟩,⟨Z666,(R (R Z1770 u33 33) u51 51),(R (R Z2883 u55 55) u64 64),Z4047⟩,⟨(R u115 Z962 115),Z2054,(R (R Z3226 u125 125) u128 128),(R u115 Z962 115)⟩,⟨Z1191,Z2261,Z3635,Z1191⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1273,(R u111 Z2317 111),Z3741⟩,⟨Z518,Z1509,Z2665,Z3928⟩,⟨Z735,Z1850,Z2965,Z4078⟩,⟨Z1057,(R u34 Z2135 34),Z3445,Z1057⟩⟩,⟨⟨(R u1 Z207 1),(R u92 (R u82 Z1328 82) 92),Z2365,Z3808⟩,⟨(R Z590 u28 28),Z1539,Z2736,Z3956⟩,⟨Z789,(R u34 Z1916 34),(R u63 (R u59 Z3024 59) 63),Z4124⟩,⟨(R u18 Z1094 18),(R u59 Z2180 59),Z3500,(R u18 Z1094 18)⟩⟩,⟨⟨Z300,(R u92 Z1427 92),(R u127 (R u111 Z2420 111) 127),Z3860⟩,⟨Z634,(R (R Z1630 u31 31) u64 64),Z2789,Z3979⟩,⟨(R u82 Z907 82),(R (R Z1979 u47 47) u55 55),(R (R Z3118 u123 123) u128 128),Z4165⟩,⟨(R (R Z1153 u31 31) u55 55),Z2235,Z3596,(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z440 65),Z1455,(R u111 Z2466 111),(R (R Z3902 u8 8) u72 72)⟩,⟨Z671,(R u115 Z1792 115),(R (R Z2906 u119 119) u128 128),Z4053⟩,⟨(R u18 Z971 18),(R Z2062 u72 72),Z3319,(R u18 Z971 18)⟩,⟨Z1210,Z2269,Z3642,Z1210⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1223,(R Z2298 u47 47),Z3682⟩,⟨(R u65 Z449 65),Z1478,(R u115 Z2525 115),(R (R Z3909 u8 8) u72 72)⟩,⟨Z704,(R u34 Z1810 34),Z2912,Z4061⟩,⟨(R u82 Z1000 82),(R Z2088 u33 33),Z3328,(R u82 Z1000 82)⟩⟩,⟨⟨(R u65 Z129 65),(R Z1285 u81 81),Z2332,Z3760⟩,⟨Z542,Z1525,(R u115 Z2681 115),Z3936⟩,⟨(R u111 Z754 111),Z1872,Z2994,Z4110⟩,⟨Z1065,(R u98 Z2152 98),Z3462,Z1065⟩⟩,⟨⟨(R u65 Z231 65),(R u59 Z1361 59),Z2371,Z3826⟩,⟨(R u92 Z603 92),Z1546,(R (R Z2752 u119 119) u125 125),Z3963⟩,⟨Z815,(R u98 Z1932 98),(R u59 (R Z3042 u51 51) 59),Z4136⟩,⟨(R u82 Z1109 82),(R u111 Z2201 111),Z3538,(R u82 Z1109 82)⟩⟩,⟨⟨Z345,(R u92 Z1433 92),(R u127 (R u111 Z2428 111) 127),Z3874⟩,⟨Z650,(R u34 Z1723 34),(R Z2800 u114 114),Z4035⟩,⟨Z948,Z2011,(R (R Z3200 u61 61) u64 64),Z948⟩,⟨(R (R Z1177 u95 95) u119 119),Z2252,Z3616,(R (R Z1177 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1235,(R u111 Z2303 111),Z3697⟩,⟨(R Z484 u2 2),(R (R Z1497 u95 95) u125 125),(R u115 Z2630 115),(R (R Z3916 u8 8) u72 72)⟩,⟨Z718,(R u98 Z1826 98),Z2947,Z4068⟩,⟨Z1023,Z2102,Z3339,Z1023⟩⟩,⟨⟨Z149,(R u18 Z1306 18),Z2343,Z3764⟩,⟨Z554,Z1530,(R Z2699 u114 114),Z3944⟩,⟨Z777,Z1894,Z3001,Z4114⟩,⟨(R Z1072 u81 81),(R u98 Z2160 98),Z3467,(R Z1072 u81 81)⟩⟩,⟨⟨(R u65 Z238 65),Z1381,Z2377,Z3831⟩,⟨Z618,Z1550,(R Z2776 u50 50),Z3969⟩,⟨(R Z827 u72 72),(R u98 Z1942 98),(R u59 Z3079 59),Z4140⟩,⟨(R u82 Z1119 82),(R Z2220 u123 123),Z3551,(R u82 Z1119 82)⟩⟩,⟨⟨(R u1 Z408 1),(R u92 Z1439 92),(R (R Z2456 u47 47) u64 64),Z3879⟩,⟨Z658,(R u98 Z1739 98),Z2872,Z4041⟩,⟨(R u115 Z953 115),Z2025,Z3223,(R u115 Z953 115)⟩,⟨Z1182,Z2257,Z3620,Z1182⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1265,Z2309,Z3735⟩,⟨Z512,Z1503,(R (R (R u115 Z2645 115) u119 119) u123 123),Z3923⟩,⟨Z722,(R u98 Z1837 98),(R (R Z2960 u123 123) u125 125),Z4075⟩,⟨Z1051,(R u34 Z2119 34),Z3432,Z1051⟩⟩,⟨⟨(R u1 Z195 1),(R u82 Z1322 82),Z2362,Z3801⟩,⟨Z565,Z1535,(R (R Z2724 u55 55) u61 61),Z3950⟩,⟨Z783,(R Z1904 u97 97),(R Z3015 u114 114),Z4121⟩,⟨(R u18 Z1083 18),Z2170,Z3493,(R u18 Z1083 18)⟩⟩,⟨⟨Z293,(R u92 Z1424 92),(R u127 (R u111 Z2414 111) 127),Z3854⟩,⟨Z631,Z1620,Z2783,Z3976⟩,⟨(R u18 Z894 18),(R u98 Z1950 98),(R u92 Z3112 92),Z4162⟩,⟨Z1129,Z2230,Z3589,Z1129⟩⟩,⟨⟨(R u1 Z421 1),(R u92 Z1444 92),(R u111 Z2462 111),(R (R Z3897 u8 8) u72 72)⟩,⟨Z667,(R u115 Z1778 115),(R (R Z2884 u55 55) u64 64),Z4048⟩,⟨(R u115 Z963 115),(R Z2059 u72 72),(R (R Z3227 u125 125) u128 128),(R u115 Z963 115)⟩,⟨Z1197,Z2265,Z3637,Z1197⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1274,(R Z2327 u125 125),Z3745⟩,⟨Z519,Z1510,(R (R Z2671 u50 50) u51 51),Z3929⟩,⟨(R (R Z747 u31 31) u47 47),Z1852,Z2966,Z4103⟩,⟨Z1058,(R u34 Z2137 34),Z3451,Z1058⟩⟩,⟨⟨(R u1 Z211 1),(R u92 (R u82 Z1329 82) 92),Z2367,Z3809⟩,⟨Z593,Z1540,(R (R Z2747 u119 119) u125 125),Z3957⟩,⟨Z790,(R u34 Z1917 34),(R u63 (R u59 Z3025 59) 63),Z4128⟩,⟨(R u18 Z1095 18),(R u59 Z2184 59),Z3517,(R u18 Z1095 18)⟩⟩,⟨⟨Z314,(R u92 Z1428 92),(R u127 (R u111 Z2422 111) 127),Z3861⟩,⟨Z637,(R (R (R Z1631 u28 28) u31 31) u64 64),Z2793,Z3980⟩,⟨(R u82 Z910 82),(R (R Z1982 u47 47) u55 55),Z3177,Z4166⟩,⟨(R (R Z1154 u31 31) u55 55),Z2236,Z3604,(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z1469 u31 31) u61 61),(R u111 Z2470 111),(R (R Z3903 u8 8) u72 72)⟩,⟨Z693,(R Z1794 u97 97),(R (R Z2907 u119 119) u128 128),Z4054⟩,⟨(R u18 Z982 18),Z2064,Z3321,(R u18 Z982 18)⟩,⟨Z1212,Z2275,Z3644,Z1212⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1226,(R (R Z2299 u47 47) u61 61),Z3684⟩,⟨(R u65 Z450 65),Z1479,(R (R (R Z2539 u81 81) u97 97) u114 114),(R (R Z3913 u8 8) u72 72)⟩,⟨Z707,(R u34 Z1811 34),(R u59 Z2915 59),Z4063⟩,⟨(R u92 (R u82 Z1007 82) 92),Z2093,Z3333,(R u92 (R u82 Z1007 82) 92)⟩⟩,⟨⟨(R u65 Z130 65),(R Z1286 u81 81),Z2333,Z3761⟩,⟨Z546,Z1527,(R u115 Z2682 115),Z3938⟩,⟨(R u111 Z757 111),(R Z1874 u33 33),Z2995,Z4111⟩,⟨Z1069,(R u98 Z2154 98),Z3463,Z1069⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z1362 u28 28) u31 31),Z2374,Z3827⟩,⟨(R u92 Z607 92),Z1547,Z2753,Z3964⟩,⟨Z816,(R u98 Z1936 98),Z3071,Z4137⟩,⟨(R u82 Z1113 82),(R u111 Z2207 111),Z3540,(R u82 Z1113 82)⟩⟩,⟨⟨(R Z348 u72 72),(R u92 Z1436 92),(R u111 Z2430 111),Z3875⟩,⟨Z652,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R Z2802 u114 114),Z4038⟩,⟨(R u115 Z950 115),Z2013,(R (R Z3201 u61 61) u64 64),(R u115 Z950 115)⟩,⟨(R (R Z1179 u95 95) u119 119),Z2253,Z3617,(R (R Z1179 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z1236,(R u111 Z2304 111),Z3703⟩,⟨Z497,(R (R Z1499 u95 95) u125 125),(R u115 Z2636 115),(R (R Z3917 u8 8) u72 72)⟩,⟨Z719,(R u98 Z1827 98),Z2948,Z4069⟩,⟨Z1038,Z2106,Z3341,Z1038⟩⟩,⟨⟨Z161,(R u18 Z1308 18),Z2345,Z3774⟩,⟨Z558,Z1532,Z2710,Z3945⟩,⟨Z778,(R Z1899 u97 97),Z3003,Z4115⟩,⟨(R Z1074 u81 81),(R u98 Z2161 98),Z3488,(R Z1074 u81 81)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z1393 u95 95) u123 123),Z2378,Z3832⟩,⟨Z621,Z1551,(R Z2778 u50 50),Z3970⟩,⟨(R Z828 u72 72),(R u98 Z1943 98),Z3085,Z4158⟩,⟨(R u82 Z1120 82),Z2223,Z3553,(R u82 Z1120 82)⟩⟩,⟨⟨(R u1 Z411 1),(R u92 Z1440 92),(R (R Z2458 u47 47) u64 64),Z3881⟩,⟨Z663,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z2880 u55 55) u64 64),Z4045⟩,⟨Z960,Z2028,(R (R Z3224 u125 125) u128 128),Z960⟩,⟨Z1184,Z2258,Z3632,Z1184⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1268,(R u111 Z2313 111),Z3738⟩,⟨Z513,Z1504,(R (R (R u115 Z2646 115) u119 119) u123 123),Z3924⟩,⟨Z723,(R u98 Z1839 98),(R (R Z2961 u123 123) u125 125),Z4076⟩,⟨Z1052,(R u34 Z2126 34),Z3434,Z1052⟩⟩,⟨⟨(R u1 Z200 1),(R u82 Z1323 82),Z2363,Z3803⟩,⟨(R Z586 u28 28),Z1536,(R (R Z2726 u55 55) u61 61),Z3951⟩,⟨Z784,(R u34 Z1906 34),(R Z3017 u114 114),Z4122⟩,⟨(R u18 Z1087 18),(R u59 Z2173 59),Z3495,(R u18 Z1087 18)⟩⟩,⟨⟨(R (R Z296 u66 66) u72 72),(R u92 Z1425 92),(R u127 (R u111 Z2416 111) 127),Z3855⟩,⟨Z632,(R (R (R Z1628 u28 28) u31 31) u64 64),Z2787,Z3977⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1955,(R u92 Z3113 92),Z4163⟩,⟨Z1130,Z2232,Z3591,Z1130⟩⟩,⟨⟨(R u1 Z426 1),(R u92 Z1446 92),(R u111 Z2463 111),(R (R Z3900 u8 8) u72 72)⟩,⟨Z668,(R u115 Z1780 115),Z2898,Z4049⟩,⟨(R Z964 u81 81),(R Z2060 u72 72),Z3317,(R Z964 u81 81)⟩,⟨Z1200,Z2266,Z3639,Z1200⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1277,Z2329,Z3756⟩,⟨Z524,Z1513,(R u115 Z2678 115),Z3930⟩,⟨(R (R Z748 u31 31) u47 47),Z1854,Z2978,Z4104⟩,⟨Z1059,(R u98 Z2145 98),Z3456,Z1059⟩⟩,⟨⟨(R u65 Z225 65),(R u82 Z1332 82),Z2368,Z3813⟩,⟨(R u92 Z594 92),Z1541,(R (R Z2748 u119 119) u125 125),Z3958⟩,⟨Z793,(R u34 Z1918 34),(R u63 (R u59 Z3030 59) 63),Z4129⟩,⟨(R u82 Z1103 82),(R u59 Z2186 59),Z3524,(R u82 Z1103 82)⟩⟩,⟨⟨Z315,(R u92 Z1429 92),(R u127 (R u111 Z2424 111) 127),Z3866⟩,⟨Z638,Z1646,Z2794,Z4024⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R Z1983 u47 47) u55 55),Z3197,Z4167⟩,⟨(R (R Z1155 u31 31) u55 55),Z2240,Z3613,(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z443 65),(R (R Z1470 u31 31) u61 61),(R Z2487 u128 128),(R (R Z3906 u8 8) u72 72)⟩,⟨Z694,Z1799,(R (R Z2909 u119 119) u128 128),Z4055⟩,⟨(R u18 Z983 18),Z2070,Z3323,(R u18 Z983 18)⟩,⟨Z1213,Z2276,Z3651,Z1213⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
