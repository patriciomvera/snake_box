import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2394832 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 1417261) (lf 119311441649815) (lf 10939990040)) (node (lf 113809185431687) (lf 16443187381) (lf 6376054815) (lf 1335402)) (node (lf 711652314142883974) (lf 106115490054320) (lf 131957302001836) (lf 16107044931)) (node (lf 53328528793629) (lf 4058707078566841499662) (lf 1056831) (lf 53328528793629))) (node (node (lf 11208417415) (lf 4058562945784431853582) (lf 53332287234073) (lf 86871887822876)) (node (lf 44533509529617) (lf 35737953558553) (lf 63229100089443) (lf 15369355310)) (node (lf 828746454143238280) (lf 125358554317000) (lf 4722875450107926020144) (lf 126458199326806)) (node (lf 53330676293649) (lf 123709085573325) (lf 8657969217) (lf 53330676293649))) (node (node (lf 10403029131) (lf 35737416605713) (lf 136904298930329) (lf 10469998620)) (node (lf 10134659219) (lf 279256166205571098) (lf 127558852591782) (lf 16107044918)) (node (lf 1286173) (lf 7047028807) (lf 68727329415221) (lf 868453)) (node (lf 1876149) (lf 8855446076609906966728) (lf 3211569) (lf 1876149))) (node (node (lf 774704907479523466) (lf 132503030833297) (lf 120960373571738) (lf 10604134430)) (node (lf 954862087250813074) (lf 4362592311) (lf 136905372803273) (lf 12885450816)) (node (lf 1302559) (lf 13758980235) (lf 4722911483303528562776) (lf 1015914)) (node (lf 11342766217) (lf 16443416787) (lf 95667175669776) (lf 11342766217)))) (node (node (node (lf 1204363) (lf 11611234445) (lf 118761685926038) (lf 105563317338136)) (node (lf 96217938911371) (lf 9002857885867424759956) (lf 53332555800609) (lf 16643981347)) (node (lf 963857191810515078) (lf 12953518256) (lf 7584211023) (lf 117661569302606)) (node (lf 35736342749201) (lf 114912858267791) (lf 909407) (lf 35736342749201))) (node (node (lf 84122371432583) (lf 97318524477583) (lf 119311441764505) (lf 10469457948)) (node (lf 97316511015049) (lf 106115288703129) (lf 1908965) (lf 11677876270)) (node (lf 972878684850651272) (lf 127007486189767) (lf 132506990739664) (lf 136353804124246)) (node (lf 1400995) (lf 132505178595529) (lf 3195139) (lf 1400995))) (node (node (lf 11476787339) (lf 91882494582086001678942224) (lf 9150562459341049888920) (lf 10603642910)) (node (lf 10403111059) (lf 68723839311931) (lf 62129454243913) (lf 12885426234)) (node (lf 103914386186381) (lf 13490512009) (lf 136355885383892) (lf 1876082)) (node (lf 88859811084653856798556166) (lf 8855446076609906933904) (lf 3342661) (lf 88859811084653856798556166))) (node (node (lf 1171471) (lf 7084346957107568115856) (lf 68725987057693) (lf 442403)) (node (lf 47830836387863) (lf 4228341807) (lf 8855486620552901755048) (lf 15369502784)) (node (lf 3468267126628559273998) (lf 7315628109) (lf 136905574121688) (lf 16643981426)) (node (lf 15637815465) (lf 14564368533) (lf 113259361976336) (lf 15637815465)))) (node (node (node (lf 2617368583) (lf 15906250925) (lf 1777753) (lf 123155503644696)) (node (lf 113810124955783) (lf 65424767508503) (lf 4722803383716452892704) (lf 11677384750)) (node (lf 101715094462613) (lf 811075) (lf 7449960495) (lf 126457662455886)) (node (lf 35736342732825) (lf 114363102478478) (lf 8658067577) (lf 35736342732825))) (node (node (lf 110511187435657) (lf 792729753094504590) (lf 136903762043081) (lf 117658213859356)) (node (lf 114910844559501) (lf 136902151184553) (lf 4353927054535982596166) (lf 12885426230)) (node (lf 32437673615371) (lf 127008023109831) (lf 1085497268139327664) (lf 126458870415456)) (node (lf 1384611) (lf 132505178595473) (lf 3178773) (lf 1384611))) (node (node (lf 13624500363) (lf 106114751783081) (lf 14832787611) (lf 113260301500446)) (node (lf 7748434236364146507923) (lf 68723839311901) (lf 66528037642281) (lf 15033172026)) (node (lf 121508719730837) (lf 15638143177) (lf 8121147479) (lf 15435907174)) (node (lf 783718705347707014) (lf 14430150867) (lf 3211625) (lf 783718705347707014))) (node (node (lf 43433863553039) (lf 63225878470707) (lf 14832803997) (lf 13825064995)) (node (lf 47832447049751) (lf 4228243487) (lf 495455339820105802) (lf 12885835840)) (node (lf 87421510402190) (lf 13758980237) (lf 136904768684216) (lf 87421510402190)) (node (lf 8560118009301034123400) (lf 1761367) (lf 126453501706256) (lf 8560118009301034123400)))) (node (node (node (lf 13355786375) (lf 8707709976289488486540) (lf 53332287348761) (lf 131951596797976)) (node (lf 7600842271574581174410) (lf 4353710854812276670486) (lf 15101296856) (lf 113261375242286)) (node (lf 119309428007063) (lf 1876169) (lf 1974385) (lf 136353267253326)) (node (lf 53330676293661) (lf 62128917192783) (lf 8658034801) (lf 53330676293661))) (node (node (lf 900812294652502150) (lf 1450033) (lf 123709622493337) (lf 10469851164)) (node (lf 936845489248256140) (lf 1116998273120764072) (lf 128108608413863) (lf 15033172022)) (node (lf 10537361555) (lf 963883583378350214) (lf 531487984525656114) (lf 136354475212896)) (node (lf 1482921) (lf 132506252353737) (lf 3326245) (lf 1482921))) (node (node (lf 112710479093899) (lf 132504104607919) (lf 1728715) (lf 15369224222)) (node (lf 99516339658901) (lf 105565801316508) (lf 132506789404841) (lf 16107044922)) (node (lf 990895282651873428) (lf 1663051) (lf 7986896951) (lf 15436054630)) (node (lf 3825606697) (lf 117661972979858) (lf 83572547584016) (lf 3825606697))) (node (node (lf 96216999387275) (lf 12416622771) (lf 6510338135) (lf 1876131)) (node (lf 118208171548823) (lf 4722659250934311747616) (lf 68727060930667) (lf 14362001475)) (node (lf 87421510402190) (lf 15906611405) (lf 576529479028670524) (lf 87421510402190)) (node (lf 90068884478223274941366282) (lf 4353854988144777674774) (lf 136349106503696) (lf 90068884478223274941366282))))) (node (node (node (node (lf 1138823) (lf 3288703019) (lf 118211661586583) (lf 95667712540696)) (node (lf 96217938927759) (lf 12685058197) (lf 6375989279) (lf 16107462768)) (node (lf 963857191877664914) (lf 106115490054320) (lf 130307430383788) (lf 933955)) (node (lf 18144022437905) (lf 4058707078566841466894) (lf 974959) (lf 18144022437905))) (node (node (lf 13355901063) (lf 4058562945784431820814) (lf 66526963769369) (lf 10940022812)) (node (lf 79724190736521) (lf 66524816023607) (lf 15302680738) (lf 126455514972206)) (node (lf 972861642219094152) (lf 1630279) (lf 4722875450107657584688) (lf 14362165334)) (node (lf 319523) (lf 132505178595533) (lf 8657838145) (lf 319523))) (node (node (lf 11476770955) (lf 62126769446957) (lf 136903761928345) (lf 10603487262)) (node (lf 10403094675) (lf 279255615845777434) (lf 127008761233574) (lf 933942)) (node (lf 86322065875085) (lf 14027399367) (lf 68727597867093) (lf 1876074)) (node (lf 1026919682631073954) (lf 8265082710607389065360) (lf 3350935) (lf 1026919682631073954))) (node (node (lf 918828891648401546) (lf 106114751733905) (lf 1810525) (lf 136350046027806)) (node (lf 954862087519248530) (lf 4362592303) (lf 136905372803241) (lf 113262583201856)) (node (lf 52228882915351) (lf 13893197963) (lf 4722911483303528431672) (lf 16107061360)) (node (lf 15637749927) (lf 14295916693) (lf 9664118800) (lf 15637749927)))) (node (node (node (lf 1335435) (lf 15906218155) (lf 972895731106496662) (lf 10201096216)) (node (lf 113810124955787) (lf 31339772796951) (lf 4722803383716721393744) (lf 16644333688)) (node (lf 1253401) (lf 581699) (lf 7584210991) (lf 123159127523406)) (node (lf 53328528793617) (lf 113813078204559) (lf 909375) (lf 53328528793617))) (node (node (lf 92919001325703) (lf 96218744414351) (lf 123709622509769) (lf 105563585773596)) (node (lf 114908697059465) (lf 136902151184565) (lf 1941733) (lf 136351119769646)) (node (lf 1269787) (lf 113812943986823) (lf 132506990739632) (lf 14362312790)) (node (lf 1466531) (lf 114912858284177) (lf 3293443) (lf 1466531))) (node (node (lf 13624270987) (lf 106114751783085) (lf 9150593986187843141784) (lf 10603675678)) (node (lf 12013723795) (lf 68723570860061) (lf 62129454243881) (lf 548922)) (node (lf 121508719730843) (lf 14564335817) (lf 134705476960436) (lf 16643981413)) (node (lf 96218610196615) (lf 8855446076609772716176) (lf 3162443) (lf 96218610196615))) (node (node (lf 17043571204103) (lf 8855301943827497320616) (lf 15101305045) (lf 1335350)) (node (lf 47832447000599) (lf 4228341791) (lf 9150634525732254580904) (lf 126456722931776)) (node (lf 3468267126078467915790) (lf 14027432139) (lf 136905574121656) (lf 1015922)) (node (lf 12416524425) (lf 16443482325) (lf 117657408552976) (lf 12416524425)))) (node (node (node (lf 9597689991) (lf 12684992653) (lf 53332287348821) (lf 15369175064)) (node (lf 113811198697607) (lf 4353710855362368127014) (lf 4722803382616941264928) (lf 11677417518)) (node (lf 119307280507029) (lf 11953940565911115726914) (lf 7449927759) (lf 13825294414)) (node (lf 53328528777241) (lf 114363102445710) (lf 8658067569) (lf 53328528777241))) (node (node (lf 110512261177481) (lf 96768768688270) (lf 119311441666201) (lf 123155772080156)) (node (lf 114910844559497) (lf 136902151184537) (lf 4353927054535982596134) (lf 548918)) (node (lf 87421711769747) (lf 118211393151111) (lf 531488535422451794) (lf 15033253984)) (node (lf 1417379) (lf 132506252353741) (lf 3178789) (lf 1417379))) (node (node (lf 7453250302387237781643) (lf 97318524493969) (lf 1810635) (lf 117658348077086)) (node (lf 10182981059645553156114) (lf 106115557138589) (lf 108807456308923179341512744) (lf 1876026)) (node (lf 121508719730829) (lf 14564270217) (lf 8121147447) (lf 131956831289446)) (node (lf 1035920284480454790) (lf 118211795902611) (lf 3252619) (lf 1035920284480454790))) (node (node (lf 25840603750407) (lf 12081062050) (lf 14832738461) (lf 13825761358)) (node (lf 87421443301523) (lf 1581121) (lf 495455339820105770) (lf 136352327729216)) (node (lf 10671571094) (lf 14832771277) (lf 576529479565672540) (lf 10671571094)) (node (lf 1400875) (lf 52232641470487) (lf 9664544784) (lf 1400875)))) (node (node (node (lf 10134610055) (lf 1433647) (lf 66526426882073) (lf 10201481240)) (node (lf 7600842271574581174406) (lf 1515577) (lf 15101296848) (lf 117659421818926)) (node (lf 101715094446217) (lf 1745101) (lf 62129856946225) (lf 13825441870)) (node (lf 35736342700049) (lf 53331750412305) (lf 8658034785) (lf 35736342700049))) (node (node (lf 1138699) (lf 35737416622097) (lf 136903762026649) (lf 131951865233436)) (node (lf 936845489248256136) (lf 1116994424494424216) (lf 127558852821190) (lf 1876022)) (node (lf 10537361547) (lf 1035941177416278150) (lf 2007157) (lf 15033401440)) (node (lf 1876137) (lf 123709085524113) (lf 3211559) (lf 1876137))) (node (node (lf 95118293082253) (lf 132503030849681) (lf 14161633435) (lf 126454441230366)) (node (lf 117108525703317) (lf 105565801250972) (lf 136904835915977) (lf 933946)) (node (lf 990895282651873420) (lf 12175202411205714526218) (lf 7986798679) (lf 16107044970)) (node (lf 7046897705) (lf 1744981) (lf 85771570872336) (lf 7046897705))) (node (node (lf 113809185431691) (lf 12685058227) (lf 6510338127) (lf 15435874339)) (node (lf 118207768879239) (lf 4722659250934311682080) (lf 68727060930637) (lf 15033172035)) (node (lf 18144022470681) (lf 14832738445) (lf 1056887) (lf 18144022470681)) (node (lf 96218878664843) (lf 4353854987594686316566) (lf 9664692240) (lf 96218878664843))))) (node (node (node (node (lf 1204359) (lf 11879686315) (lf 118761685926086) (lf 10200989720)) (node (lf 113810124972175) (lf 16443220149) (lf 1843297) (lf 933923)) (node (lf 963853893275631750) (lf 12953551032) (lf 7584211051) (lf 16643981379)) (node (lf 35736342749209) (lf 114912858300615) (lf 974943) (lf 35736342749209))) (node (node (lf 13356032135) (lf 4058562945234340462606) (lf 123709622509781) (lf 95667980976156)) (node (lf 97316511015053) (lf 66524279136281) (lf 860261) (lf 11677810734)) (node (lf 972878684850667668) (lf 56630687948871) (lf 132507057660081) (lf 131955757547606)) (node (lf 352291) (lf 114912858316945) (lf 3162371) (lf 352291))) (node (node (lf 13624254603) (lf 62126769446953) (lf 9150593986187843240136) (lf 10940039198)) (node (lf 12013707411) (lf 1548349) (lf 1908841) (lf 16643981366)) (node (lf 103914386186389) (lf 14564270279) (lf 68727597867061) (lf 16108003440)) (node (lf 1368103) (lf 8855378520966094717072) (lf 3178821) (lf 1368103))) (node (node (lf 918828892453707914) (lf 132504104607913) (lf 68725987057749) (lf 10604216350)) (node (lf 1237015) (lf 4362592287) (lf 136904835670185) (lf 117660629778496)) (node (lf 3468267126628559306774) (lf 113263389532298) (lf 4722911483302723125304) (lf 136355548954736)) (node (lf 12416589993) (lf 14832836821) (lf 9664151568) (lf 12416589993)))) (node (node (node (lf 1335443) (lf 12685025453) (lf 118761685827734) (lf 113259898847256)) (node (lf 113811198697611) (lf 31339772698647) (lf 4722803383716721393696) (lf 1015843)) (node (lf 3246879176145877778452) (lf 614467) (lf 7449960551) (lf 13825253454)) (node (lf 53330676293663) (lf 114363102478534) (lf 778303) (lf 53330676293663))) (node (node (lf 110511187370119) (lf 792729753094504590) (lf 136904298930391) (lf 10469531676)) (node (lf 114910844559503) (lf 136901614280857) (lf 2007269) (lf 11677958190)) (node (lf 32437673631771) (lf 127008023060679) (lf 132506990543024) (lf 15033213024)) (node (lf 1859747) (lf 132506252353743) (lf 3326211) (lf 1859747))) (node (node (lf 11476885643) (lf 97318524526737) (lf 14832787659) (lf 105563719991326)) (node (lf 14161207443) (lf 68723839311925) (lf 66527500755017) (lf 13825065018)) (node (lf 103914386137229) (lf 15638077641) (lf 8121147507) (lf 16644874360)) (node (lf 127005338443943) (lf 1728595) (lf 3162451) (lf 127005338443943))) (node (node (lf 25840603766799) (lf 8855234388183685070992) (lf 15101305037) (lf 1335354)) (node (lf 30238650327059) (lf 4228309039) (lf 9150666052578913616040) (lf 12885770304)) (node (lf 87421577519247) (lf 14832738507) (lf 136905573990584) (lf 16644014200)) (node (lf 15637881001) (lf 14832803989) (lf 123154966773776) (lf 15637881001)))) (node (node (node (lf 10134560903) (lf 15906349229) (lf 53332287348809) (lf 126454038577176)) (node (lf 113811198828687) (lf 4353710855362368126998) (lf 123709890961617) (lf 105564793733166)) (node (lf 101715094462601) (lf 1679561) (lf 7449927727) (lf 131955220676686)) (node (lf 35736342732817) (lf 113813011087502) (lf 8658067553) (lf 35736342732817))) (node (node (lf 110512261243017) (lf 96768768655502) (lf 136903762043033) (lf 15369207836)) (node (lf 792713258540826760) (lf 136901614182553) (lf 4353927054535982366758) (lf 13825065014)) (node (lf 87421711769739) (lf 127007486173319) (lf 531488535422451762) (lf 131956428636256)) (node (lf 1482915) (lf 123709085556881) (lf 3195173) (lf 1482915))) (node (node (lf 86321394720907) (lf 132503030849705) (lf 14832722075) (lf 123155906297886)) (node (lf 86321931657363) (lf 106115557073053) (lf 136905372803303) (lf 15435874362)) (node (lf 846763051944411276) (lf 15638012041) (lf 7986896999) (lf 15435972710)) (node (lf 1035923583015338118) (lf 14295916691) (lf 3187075) (lf 1035923583015338118))) (node (node (lf 43433863667727) (lf 12013813906) (lf 123709890928797) (lf 14362632278)) (node (lf 118207768879251) (lf 35738222010417) (lf 495454789460115498) (lf 12885917760)) (node (lf 10671571086) (lf 15906513101) (lf 576529479565672508) (lf 10671571086)) (node (lf 58827831877675) (lf 4353854988144777773126) (lf 131951059927056) (lf 58827831877675)))) (node (node (node (lf 11208351879) (lf 61026049777679) (lf 66526963769429) (lf 136349643374616)) (node (lf 1187857) (lf 35737953558581) (lf 15101264080) (lf 123156980039726)) (node (lf 119309428007061) (lf 1876173) (lf 4722875450107926216784) (lf 123159664394326)) (node (lf 53328528744465) (lf 62127843434513) (lf 8658034753) (lf 53328528744465))) (node (node (lf 2885902347) (lf 62126769446959) (lf 136904298930377) (lf 10469916700)) (node (lf 936845489248239752) (lf 279256166205636650) (lf 127558852821158) (lf 15435874358)) (node (lf 10671579283) (lf 1035945575462789254) (lf 68727597867123) (lf 15435874405)) (node (lf 1482925) (lf 132505178546321) (lf 3309863) (lf 1482925))) (node (node (lf 112710479126669) (lf 106114751766673) (lf 1728667) (lf 10604068894)) (node (lf 117110136316053) (lf 103915929829532) (lf 136904835915945) (lf 16643981370)) (node (lf 8117414155484147122316) (lf 13893214411) (lf 7986798647) (lf 933994)) (node (lf 11879653543) (lf 14564368595) (lf 86871082516496) (lf 11879653543))) (node (node (lf 87420906365063) (lf 12685090997) (lf 6510338079) (lf 15436374118)) (node (lf 118208171532435) (lf 4722659250934043246624) (lf 68727060930605) (lf 15435874371)) (node (lf 18144022470673) (lf 8707854109071898132620) (lf 1056879) (lf 18144022470673)) (node (lf 95669055742114) (lf 119311441748167) (lf 85772107743256) (lf 95669055742114))))) (node (node (node (node (lf 1335431) (lf 12684992683) (lf 972895731106496662) (lf 10201022488)) (node (lf 113811198713999) (lf 16443154581) (lf 53332690018385) (lf 1335410)) (node (lf 963857191877664902) (lf 12953551024) (lf 7584211047) (lf 1015875)) (node (lf 53328528793625) (lf 114912858300559) (lf 974911) (lf 53328528793625))) (node (node (lf 7305658333200028598407) (lf 97318524510375) (lf 136903762043093) (lf 10469425180)) (node (lf 114908697059469) (lf 66524816023577) (lf 1876195) (lf 131953073193006)) (node (lf 972878684850667656) (lf 118211393167559) (lf 132506789224625) (lf 14362230870)) (node (lf 1368227) (lf 123709085573321) (lf 3187075) (lf 1368227))) (node (node (lf 10403045515) (lf 62126769446929) (lf 8265118743802991411352) (lf 95668115193886)) (node (lf 14161191059) (lf 35738222026781) (lf 66528037642343) (lf 1015862)) (node (lf 121506572230805) (lf 15638012103) (lf 136905641074869) (lf 933989)) (node (lf 56628540203047) (lf 8855446076609906966672) (lf 3195205) (lf 56628540203047))) (node (node (lf 918828892453732493) (lf 132504104607889) (lf 68725987057741) (lf 11678277678)) (node (lf 30238650343447) (lf 4228341815) (lf 9150666052579048063144) (lf 123158187999296)) (node (lf 3468267126628559306766) (lf 1679437) (lf 136904835801273) (lf 16107143280)) (node (lf 11879653513) (lf 16443449557) (lf 105562780467216) (lf 11879653513)))) (node (node (node (lf 89070240874630) (lf 11879686285) (lf 118211594469526) (lf 117657945423896)) (node (lf 96217938911367) (lf 65424767508519) (lf 4722803383716721328160) (lf 1335420)) (node (lf 84122774184073) (lf 680003) (lf 7449960527) (lf 15369617486)) (node (lf 18143888220177) (lf 936862535504150670) (lf 576525630872207422) (lf 18143888220177))) (node (node (lf 92919001391241) (lf 96768768688294) (lf 123709622509721) (lf 113260167282716)) (node (lf 97316510998665) (lf 106115288604825) (lf 1892455) (lf 475190)) (node (lf 32437673615379) (lf 118210990497927) (lf 132506722107568) (lf 15369764960)) (node (lf 10773348927599370633250) (lf 123709085573265) (lf 3350935) (lf 10773348927599370633250))) (node (node (lf 13624369291) (lf 132503030849709) (lf 1810643) (lf 10603749406)) (node (lf 14161240211) (lf 68723839311917) (lf 66528037642313) (lf 14362001466)) (node (lf 121506572181645) (lf 14027399305) (lf 8121147495) (lf 1876092)) (node (lf 127005338427527) (lf 12470386349580669698066) (lf 3318163) (lf 127005338427527))) (node (node (lf 43432789811215) (lf 8855301943827363070096) (lf 15101304989) (lf 12886237248)) (node (lf 30238650327047) (lf 4228309023) (lf 61030211084331) (lf 131954281152576)) (node (lf 87421510402190) (lf 15906480331) (lf 1121530463204868280) (lf 87421510402190)) (node (lf 15637749897) (lf 16443416725) (lf 15369109520) (lf 15637749897)))) (node (node (node (lf 11208302727) (lf 15906218125) (lf 66526963769431) (lf 10201415704)) (node (lf 6420178585566483398790) (lf 4353710855362368028694) (lf 123709823844560) (lf 11677491246)) (node (lf 119307280507017) (lf 1745097) (lf 7449731119) (lf 13825359950)) (node (lf 53328528777233) (lf 1712209) (lf 8658067521) (lf 53328528777233))) (node (node (lf 900812294115631238) (lf 96218677297294) (lf 136904298930389) (lf 126454307012636)) (node (lf 936828446616682632) (lf 864792845361676440) (lf 4353927053985891008550) (lf 14362001462)) (node (lf 10671595675) (lf 127008023044231) (lf 531488535422320690) (lf 15033319520)) (node (lf 1417385) (lf 132505178579089) (lf 3227941) (lf 1417385))) (node (node (lf 95118293049483) (lf 106114751783057) (lf 1810587) (lf 10604027934)) (node (lf 99516339626131) (lf 105565801316524) (lf 132506789404873) (lf 868410)) (node (lf 990878240020267148) (lf 8560262142083443769480) (lf 7986896983) (lf 136354877866086)) (node (lf 3825541159) (lf 14430134419) (lf 3219847) (lf 3825541159))) (node (node (lf 87420906365067) (lf 1482805) (lf 123709890863261) (lf 15033720928)) (node (lf 87421443301511) (lf 4722659250934311747632) (lf 1941613) (lf 13825065027)) (node (lf 10671538318) (lf 14027432077) (lf 576529479565541436) (lf 10671538318)) (node (lf 58827831894059) (lf 4353854988144777773078) (lf 9664610320) (lf 58827831894059)))) (node (node (node (lf 13355835527) (lf 4058562945784431853606) (lf 66526963769417) (lf 10201563160)) (node (lf 44532435656719) (lf 35737953558569) (lf 123709823844560) (lf 11677769774)) (node (lf 119309428007049) (lf 1876181) (lf 4722875450107926216752) (lf 15369683030)) (node (lf 53330676293657) (lf 62128917192721) (lf 8657969249) (lf 53330676293657))) (node (node (lf 9597722763) (lf 62125695688721) (lf 123709622395033) (lf 136349911810076)) (node (lf 5570453523) (lf 279256166205636634) (lf 1044962122311188646) (lf 868406)) (node (lf 10671579275) (lf 5436416071) (lf 68727329415253) (lf 15436914790)) (node (lf 1876141) (lf 132506252353681) (lf 3244331) (lf 1876141))) (node (node (lf 112711552966797) (lf 132504104607917) (lf 1663131) (lf 131951999451166)) (node (lf 117110136348821) (lf 4362592315) (lf 128108608430249) (lf 1015866)) (node (lf 990895282651824268) (lf 113813212455051) (lf 7986667575) (lf 16643981418)) (node (lf 12416524455) (lf 14832804051) (lf 10939924496) (lf 12416524455))) (node (node (lf 96216999387271) (lf 12416622741) (lf 6376054863) (lf 868387)) (node (lf 118208171532423) (lf 106115557171377) (lf 132507057627309) (lf 868419)) (node (lf 35736342749213) (lf 1695823) (lf 1056863) (lf 35736342749213)) (node (lf 94569476931722) (lf 119311441748119) (lf 86871619387416) (lf 94569476931722))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1dbe2f6823f0d39 0x1dc611f82470d29 0x1dc42f0823d0bcd 0x141c28487108ee3) (w 0x1dd61a583208ee7 0x1dde1ca83430721 0x1a8a3bcc7710a45 0x1a9a3bdc7530a16)) (q (w 0x1dee3bd85070a2a 0x1df639884c70e71 0x1dfe04383a50721 0xc823c0c24705f9) (w 0x153c2b047838866 0xb940b44785898e 0x1e26283858e8f0f 0x1e2e17082a30525))) (q (q (w 0xe4a3c6c1e309d9 0xdac3ba478f8036 0x3a3c9c3930f23 0xc9c199832106be) (w 0xe941d5832086bf 0x1e5e0e3821e8f2b 0x15823ccc23d05f9 0x674248479b898a)) (q (w 0x3ec206479d873e 0xb7c17086ae8f3f 0x141428687528f43 0x15442af86c48f47) (w 0x1ca42a986b68f4b 0x1e4c1ca47a58f4a 0x153c2a986bc8f27 0x1b142ae87568f4f)))) (q (q (q (w 0x131c3bc47a78f4e 0x1ea60fb82208ef3 0x1eae0c681890bd9 0x87a3d6c2c905ed) (w 0x14aa3d7c2e9047a 0x10323d8c52f06ea 0x15923d9c3430696 0x1ed62a78591098e)) (q (w 0x5a23dbc3a30641 0x1ee6177818701ce 0x6343ddc2c905f1 0xeb429447bd8b2a) (w 0x1f061ee87908f7f 0xbea3e1c4350ae1 0x10fc24e47c585ca 0x1f261d6849c8f8f))) (q (q (w 0x5ca3e5c0f902ed 0x191c34d87cd81f2 0x1f4604a81748f9f 0x1ad23e9c675001d) (w 0x3a3eac691012a 0x1f5e348866b0112 0xc223ecc2df05f5 0xee424e47db84ca)) (q (w 0x1f7e173864a8fbb 0x1f8609c813b001d 0x1f823f1c5970e75 0x1a3c00747e58cda) (w 0x1fa6337800e8fcf 0x3a3f5c677001d 0x83416e466d8cda 0x1fbe18283090fdb))))) (q (q (q (q (w 0x16e418985af0b91 0x1fce1d383208fe3 0x1fca3fac3310719 0xd8c37147f388da) (w 0x1e0e21487828fef 0x1fe63f5808b0e15 0x19d4384808b001d 0x1c723fdc7f908f2)) (q (w 0x1fec3fec47b08fe 0x1c2c04a869c8ff7 0x1b9c23c86e48fff 0x1c2404a869a9003) (w 0xc823ffc7ff08f2 0x1ba437188038742 0x1994240872a900b 0x19442408708900f))) (q (q (w 0x193424086e49013 0x120c23f86529017 0x19e400748099012 0x3a406c3210cf3) (w 0x19d4407c13d027e 0x19ac007481188fe 0x20560fd82329027 0x1ca240bc24b060d)) (q (w 0x206637286b70546 0x1ae435b84170d89 0x207621a856c9037 0x1ae437382a30e71) (w 0x20862358320903f 0x8ca411c08b02e9 0x19d40e14825812a 0x171418946758e3e)))) (q (q (q (w 0x1d3c34781c28b8b 0x10bc22087a48d1f 0x197c2848650904f 0x6bc2d785b89053) (w 0x16e604481748b5f 0x1952415c0f302e5 0x1b3a416c48108f2 0x1fa2417c6d108f2)) (q (w 0x22434c48318116 0x2240bc48338116 0x20c641886e2906b 0x1bc241bc09502f1) (w 0x1ce241cc6f30a9a 0xc0a41dc6b90aa6 0x4f40b9483d84b2 0x165c2c886f2907f))) (q (q (w 0x1c6c1d687669083 0x1c9426a87209087 0x16542c88738908b 0x73426c84c0908f) (w 0x212e12f83069093 0x213630f85930c31 0xa0c1f6815101c5 0x191c240869a909f)) (q (w 0xe34025809690a3 0x120438f48538726 0x30442748558cb2 0x191c175869290af) (w 0xbc4174864a90b3 0x514071485990b2 0x141432e485b8186 0x144c328485d8cbe)))))) (q (q (q (q (q (w 0x143c32e485f8cb6 0xb1c32048618ca2 0xb1c36d48638592 0x145c37148658c7a) (w 0x120c38c48678d2a 0x120439448698cc6 0x199c007486b8cc6 0x204409e883090db)) (q (w 0xfb40a380e29023 0x19cc00741478186 0x1c7423e86528ce7 0x11f432d482d905a) (w 0x128432e486f8e62 0x128439948718cc2 0x21c6438847d0e6e 0x21ce32c847d0e5d))) (q (q (w 0x19de33b847d0c89 0x88a43ac47302ad 0xd34275487785e2 0x1d6a43cc52d0a56) (w 0x1c9a43dc50d0a0e 0x21fe2ad887d8aaa 0x220625484ad0ad5 0x220e1a583510a5d)) (q (w 0x22163ad85110d4d 0x221428585050d49 0x1a6c20b86aa910b 0x1a742888732910f) (w 0xc5c18d83ca9113 0x223629e85629117 0xb02447c3350725 0x18cc448c2cb03ee)))) (q (q (q (w 0x163409581370da2 0x6dc0de82ba9127 0x225e13882be912b 0x14bc29583750a05) (w 0x147244cc1bb03da 0x101a44dc4f9098e 0x6f415c489d87a2 0xccc013489f836e)) (q (w 0x2286048800e804f 0x15ca451c4230ac5 0x9c429a48a589f2 0x22a60f68356914f) (w 0x3a455c27d05b9 0x140a456c0ff01fa 0x15fc44d48af8956 0xb2c160489b8b12))) (q (q (w 0x22ce13882989163 0x162445ac1f70449 0x14f433148b78b1a 0x14dc1f982949173) (w 0xb142bb43f38b1a 0x22f61a980369177 0x22fe3af82a30dd9 0x88245cc8b90cc9)) (q (w 0x23062c685890476 0x11a4461c2cb0aed 0x169c2d28000918b 0x169e1a1833c8b4b) (w 0x15da451c2a51145 0x13e42bc48c78a7a 0x232e01183929193 0x233629e82a507e5))))) (q (q (q (q (w 0xb02467c53d0a6d 0x4f43f548d18b1a 0x2356152829691a7 0x169e1ca85a70721) (w 0x8d446bc20503fd 0x8e417d48d9846e 0x16342bf87ba91b7 0x237e0e2829691bb)) (q (w 0x238615082a30c39 0x1aaa471c4a109e9 0x1c5a472c6dd03ee 0x1ad2473c73708f6) (w 0x1cea474c6b908f6 0x229a475c71b08f6 0xa942b148ed8942 0x23c6234857691df))) (q (q (w 0x3a479c3a90641 0x89247ac01b0192 0x15fc4624225838e 0x23e6048817691ef) (w 0x225a461c8c30c65 0xd341e148fb8b1a 0xfca47ec52b0a5a 0x11e438448ff8a7a)) (q (w 0x8fc29149018e16 0x240e2c4857f073e 0x241623d847d0ca1 0x241438584830ca9) (w 0x7140f98236920b 0x24261388292920f 0x242e2ff847d0c21 0x1922486c2a30c99)))) (q (q (q (w 0x14e2487c6b908fa 0x1dbc110453984e2 0x244e11f82209223 0x1a72480c7fd1201) (w 0x24462c685891222 0x8962c685890449 0x88a33bc677001d 0x39c14a4915838e)) (q (w 0xa5248cc2a5122f 0x71c45b491b84e2 0x1a7423e8646923b 0x24860728296923f) (w 0x248e399847d0cb9 0x2496103820d0465 0x13c2493c1dd0465 0x11ec339492989ee))) (q (q (w 0x98c05a492b8fd6 0x24be1d48392925b 0x244e2c685891225 0x882498c58909e9) (w 0x2282499c58d0b12 0x19ae33588e90116 0x2286398847b0e21 0x14a22e6c5d50b99)) (q (w 0x17542e549299252 0x175607582948b97 0x1fca49ac53d0e35 0x24de24e87f388d6) (w 0xeb424b49398932 0x24404a886c9277 0x24fe09e866c927b 0x1e024a0c3530179))))))) (q (q (q (q (q (q (w 0x1a523c0c58d0afe 0x17d24a1c80b012a 0x86c11e86a70476 0x1bcc2628568928b) (w 0x11823bcc7790a46 0xe84190846b07aa 0x2444088831074e 0x20043748395071a)) (q (w 0x1b9423f86e31016 0xe240ba880a9023 0x1b9423f86e31022 0x251c1ee8496928f) (w 0x9440784611002 0x251e337880b1022 0x5e403488b51285 0x11844a383d9019a))) (q (q (w 0x1b8c0e2858d0b12 0x9440786ed08fe 0x1b24337880b1022 0x22dc4a148118dca) (w 0xc841d3839100d2 0x1b24408846b08da 0x1b8c40081c50dd2 0x204637686e508fe)) (q (w 0x24c24a3c2a50de5 0x2334379493183ee 0xc8421c84370c12 0x16141c28329092e) (w 0x11fc371835d0dd2 0x2440108178919b 0x23340f184ba9293 0x114c40081d503a2)))) (q (q (q (w 0x1bd4374866f0946 0x1b8c408845f1292 0x1ac4138880b08fe 0x233637286c90de2) (w 0x5e44a5c0e50531 0x1ac413888cd012a 0x1b240e2858d0b0a 0x1b8c408845f0de2)) (q (w 0x204640586e508fe 0x10ac466c35d0641 0x1094190494d884a 0x253e2078409064e) (w 0x5e24a8c80f02e5 0x11740bc445b88b6 0x255627c852092a7 0x20124abc3310729))) (q (q (w 0x125a4acc6e3074e 0xc9c1fe832108da 0x256e4ac838d07a2 0xc824aec3270641) (w 0x11ac24b495f88da 0x11b424d4961884a 0x2596235849892c7 0x22ca4b3c2cb0c55)) (q (w 0x25a636486f101ca 0x1ba42c68585129e 0xe843588811038a 0x84012840e92d7) (w 0x25be1f2832092db 0x25c61b987b30812 0x1bc436482711296 0x19344b6880f08c2))))) (q (q (q (q (w 0x16144b586e708fa 0x71433786e90b1a 0x7524b5c6b11022 0xe441c680950662) (w 0x1b9c4b6847d0c9a 0x25ce4b588110cde 0x1184236895d0719 0x2541c8495d92c2)) (q (w 0xdf43d8850092eb 0xc843f0846d00c2 0x21c193896112ba 0x78c1c8838d011a) (w 0x7540e981b703ba 0x1fd44b9866f0dd2 0xe3a280c81112d6 0x25ac280801d004a))) (q (q (w 0x10ac4a584088a03 0x20440e2858d0b0a 0x1b2413888210d62 0x203c23086f108da) (w 0x11ec32686e712da 0x1ba428086e30906 0x140635888110cde 0x1a523f0c3270719)) (q (w 0x25763f488b70112 0xffc0bc8069003a 0x25724b5c811038a 0x5e42068069003e) (w 0x25ac4a58811038a 0x16342c284830c9a 0x1bb422e83d7038a 0x1bc435886c904e2)))) (q (q (q (w 0x1b8a4a5c8110a02 0x2044374894b12b6 0x244418494b8a02 0x13411948318dc6) (w 0x20441e8894a92b7 0x941ca494b8a02 0x11ec1eb88310dc6 0x252c373847d0c9a)) (q (w 0x5e24aec8110a02 0x257440783950806 0x1b8c32683d71062 0x252c373847b08fa) (w 0x1406408866f0a02 0x22b44a5c13d02f1 0x19bc1198051001e 0xc824aec5011022))) (q (q (w 0x11f4373835d12c2 0x74c0ee895d0c9a 0xcc41c2832703aa 0x1404408866f0dd2) (w 0x203c0bc495d804a 0x1bca4b0c66f004a 0x25ae29d853d0ad2 0x120c326896912c1)) (q (w 0x16342c2895d0dc6 0xd924aec6b1038a 0x12c1c5833b062a 0xdb424d4961804a) (w 0x102421287910642 0x22b41eb8961065a 0x120c23d864d0dce 0xe2c02586e3001e)))))) (q (q (q (q (q (w 0x19bc374802512ba 0x23324aec5011022 0x120c37386e3084a 0x101407e864d08fa) (w 0x204437483d7081e 0x2336007895d0a02 0x258633785010096 0x10ac326847d0dcd)) (q (w 0xf5c207840501fa 0x3c4ae881112c2 0x258633785010096 0xe4a466c66f1199) (w 0x120c37386e312b2 0x25a64b0895d08fa 0x101a4b9c7b30725 0x11ec1eb86e70856))) (q (q (w 0x193445689730dc6 0x3c466831712d2 0x25844ae88110cde 0x10ac22c8404919b) (w 0x14044ae847b0dce 0x233428087f71022 0x1fde23d87f692c3 0xc841e884250809)) (q (w 0x257440886e906c2 0x23343fb86e712c2 0x1f0420647f78a02 0x2044374896d0f83) (w 0x1fdc010895d0a02 0x1fdc00e895d0726 0x204422d896c919b 0x1fdc010801d0a02)))) (q (q (q (w 0x233437184830c9a 0x14b40f484ea88b7 0x163445845018a52 0x109421583208fef) (w 0x22c615286b09023 0x1932466c333081d 0x117c241895d82f2 0x10341a9802692c3)) (q (w 0xf5c1af83210fd2 0xd8c33786e907a2 0x11f44ae402786ba 0x1ba4013894f0dce) (w 0x1b8c1ae845f08b6 0x10f4190402792c2 0x9c0bc880a86bf 0x238c375402788be))) (q (q (w 0x162437884a30986 0xd6422d866f0dd2 0x238e37680270716 0x250c47181f70d91) (w 0x1bb422984971022 0x9c1c386e906ba 0x19341eb883091c7 0x2004373840f08fa)) (q (w 0x9c1bf838b11c6 0x1b9422c840e91c7 0x250e47186e308fe 0x1bc44aec88d0de9) (w 0x10b430486f31162 0x25862048411085e 0x250c00f800f07ae 0x12c33785850afe))))) (q (q (q (q (w 0x1b9423d86e7004e 0x9e47186e308fe 0x2572471c8110819 0x1bc42c2857f1162) (w 0x10b437986090822 0xe52458c40d085e 0x250e230880f0122 0xe544ac83d51061)) (q (w 0x250c4aec6e3071a 0x1b94405847f0dc6 0x22c6013866f1162 0x1b8c32688310729) (w 0x103c23d847d07ae 0x9c45888010dce 0x1ecc1ef83209163 0x22c43748373081e))) (q (q (w 0x25a601386e3071a 0x11ec373846d11c5 0x238e45886e912d2 0x1b8c23589590719) (w 0x238c372880108fe 0x152a458c0271162 0x238e2b485710502 0x25a6378896b0aed)) (q (w 0x25823fbc1f70fed 0x257a4b0c5850afe 0x15fc4b4497388d6 0x22c41a3834508c6) (w 0x11b419086c90596 0x11bc31586e908d6 0x1a524b4c49b0dea 0x15fc3bc47f78fee)))) (q (q (q (w 0x1bbc1cb87710b12 0x3c02682370dd6 0x116c45883890cde 0x5e44b483ad075e) (w 0x10944a783d307c2 0x256437483310666 0x1b8c1d088b10712 0x23643fb43d392d2)) (q (w 0x116c337833d0006 0x203a3bcc6ed0d92 0x18ac37a8779066a 0xf4c0bc812b026e) (w 0xd0c33786e30712 0x8821e9c8b112d2 0x11744b0477980e2 0x23661e9847f0dca))) (q (q (w 0x236423083fd0931 0x9c1e9847f0dca 0xf444a740279162 0x120c37189590742) (w 0x1ba4013864d1016 0xdcc410402792d2 0x1ba44b48343004e 0xccc4a840279162)) (q (w 0x1b8c337847d0c9a 0x200445886e708f6 0x4fc0ba4027804e 0x1934456808b07a7) (w 0x1b9c23d847d0dc6 0x12ca458c0270cde 0xa6c14a44b3838e 0xb2c15e48d98ada)))))))) (q (q (q (q (q (q (q (w 0x1bb447686c892a3 0x1bd4378896b0b0a 0x10141a3832d0dd6 0xc8440886b1089e) (w 0x22c4374846b08da 0x20141ae838e91db 0x101421584251022 0x23d406487e90046)) (q (w 0x2016371866f0dd2 0x204424b83850809 0x1b8c402846106ba 0x1ba4456864d0906) (w 0x23b445880270cde 0xd844088498900b 0x23b445886e908c2 0x1fdc37648b1900a))) (q (q (w 0x1b2431582370dea 0x4ac09d804d008e 0x1fde22d88051162 0x1bac25085390d61) (w 0x1bb425186c90986 0x116c33786e90b0a 0x9c20183cd0de2 0x7b427445398fee)) (q (w 0x15c23fbc5690ada 0x15fc2bc480583d2 0x126c1c381749163 0x1b8c400845308be) (w 0x14e440586e508fe 0x23b627c851c870f 0xeb425e86ef098a 0x8c1c8833d072e)))) (q (q (q (w 0xf644ae8831062e 0x116c2c4857f019a 0x1b8c4058801004e 0x19bc251838708fe) (w 0x1b9437686f50dd2 0x8c407445b8a72 0x1272407c4611286 0x2564190838d068a)) (q (w 0x116c407846b08da 0x202c23f86e3070e 0x9c29c86e51002 0x200a013c6e90cde) (w 0x2141c74387874e 0x2541ca445b875e 0x19be1d6838c8a73 0xc1a300c601001d))) (q (q (w 0x9b4400c30904fa 0x12ca401c1b9037a 0xb540aa44b3898e 0x1614259405780ae) (w 0x6c400744b38b12 0xc140f282ba8363 0xee4190480b860e 0x15a425688e2901f)) (q (w 0x23d603b81749063 0x250e24e83730931 0x256618a831b0892 0x5d44aec0c902ed) (w 0x1c7c23f870e92c3 0x1fc63f881ae92d3 0x25ae184820d0609 0x25de24d834b0931))))) (q (q (q (q (w 0x25e6389847f0e45 0x25ee2f5847f0bd1 0x25f634c847f0d35 0x25fe392847f0e29) (w 0xce0dd80330641 0x2606389847b0e65 0x260e2ca85a30de9 0x1e7a4c2c39f0921)) (q (w 0xb1c3ec479f8f06 0x15a40f6856c930f 0x228e2a988a29313 0x262e24080e902c9) (w 0x263617582c9057d 0x163a4c7c3b50935 0x16542c749918a9a 0xd341a184c09327))) (q (q (w 0x262e096898a932b 0x140a4cbc59d05f1 0x13e4278450386f2 0xd2401c44f18a0a) (w 0x135429749998032 0x267617581649337 0x267e21f84390641 0x203a1afc43706bd)) (q (w 0x844281480f8766 0x70a4d0c52f0a52 0x73c0e6800f03f6 0x269603781669347) (w 0x269e175812d02c9 0x26a62ec817d0bf9 0x2f405c80130071 0x26b6198840e9357)))) (q (q (q (w 0xe42493c927046d 0x163a4d7c04f008e 0x7ac01b49b18a2e 0x26d609b81749367) (w 0x5ba4dbc0eb07f1 0x1bc0b449b980ee 0x26f607883f89377 0x26fe17780f102c9)) (q (w 0x12c24e0c2630611 0xe6c24849c3898a 0x216642c858e938b 0x12324e3c1870c05) (w 0x272e0c089c988d2 0x4822e4c5c90625 0x1e1435349cd8052 0x274608a80b4939f))) (q (q (w 0x5e248bc2ef122d 0xe5c24749d38116 0x275e0c5849093ab 0x10224e7c9cf0d45) (w 0xe324ecc4050046 0x122a4edc391003e 0x6c1ca49dd872e 0x23ba4efc8cd0666)) (q (w 0x8c1ca49e18836 0x279614d830893c7 0x10124f3c3970a39 0x191a4f4c9d90676) (w 0xcf24f5c5e1010a 0x1fda4f6c38d13b6 0x10b424b49ef885a 0x12f40ef857093e3)))))) (q (q (q (q (q (w 0x9419c49f389ba 0x130a19cc4bb097a 0x1e3426149f5866a 0x13542b4478d8976) (w 0x271e4e3864693ef 0x199c00788ad01ea 0x22b617386928ccf 0x15c24fcc0e702c9)) (q (w 0x16642b049fb9386 0x27aa4fec4c70a9e 0x163a4f5c18d0342 0x270c29449ff8b2e) (w 0x280e208848c9403 0x27a2502c3250961 0xf9424e4a07884a 0xcc42024a098936))) (q (q (w 0x28362c9858e9417 0xe0a507c8ad0d21 0xa8417e4a118646 0x7460d381d09427) (w 0x15220eac1a703a9 0x12b42a54549895a 0x128e0d684a28a97 0x7fa0fec1a903f9)) (q (w 0x69c0e941ff8352 0x9d60d5827483a7 0x139a139c1ab04e5 0x12a427444e78952) (w 0x13b625484ec89d3 0x24f2275c4a909d5 0x6a446b493d8116 0x7e60d281f891af)))) (q (q (q (w 0xd6a269c4a509a5 0xc3c1e7435b861a 0x7260d181c8879f 0x20b23dcc47d0f71) (w 0x1fec41647ff8ffe 0x228e2cd88a28ff7 0x1e72335c66b121d 0xb7c3d6479d8b3e)) (q (w 0x26162cf89848f5b 0x23fa1f9c55907e5 0x156429a48ff8aa2 0x268e0d489a2942b) (w 0xa62172c2e50f79 0x156445347bd85ce 0x24661778918914f 0xfe250bc2ef0529))) (q (q (w 0xbac4c54a1988f2 0x286e2d1848c9317 0x269250ec47b0921 0x11f40b249a58906) (w 0x28862cf851c943f 0x26f2511c5070a39 0x10644db49bd8abe 0x28962af858e936f)) (q (w 0x22d5c5ab0001 0x16a400045ad8b5a 0x16a62d981ae8003 0x6ba2d9c5b5035d) (w 0x171c18941af8b6e 0x62eb80008627 0xc4a2d9c5d70b65 0x174c0d743138bae))))) (q (q (q (q (w 0x16ae2e785aa835f 0x3a2d6c5c30b59 0x6d400741a7834e 0x6b60d6800e836b) (w 0x3a0d4c1a9001d 0x6cc00741ab8356 0x16d6322800e8367 0x3a2dbc67d001d)) (q (w 0x1a0c00745c38d0e 0x173e311800e8b8f 0x3a2e9c68b001d 0x177c00745d78d02) (w 0x1e00381c2801f 0x70a005c00b0385 0x129c251400d801a 0x128e3fe87fe8387))) (q (q (w 0x1e2a2efc5970f59 0x12044df46238aa6 0x19f617488908c8b 0x262a340c50b0f5d) (w 0x12044de468382f6 0x1a2e2af89b68d0f 0x14ba3c5c50d0b1d 0x22bc10881b709d6)) (q (w 0x1f623d7c5010f5b 0xd744f647fd8592 0x22460788a168fff 0x22ba4c5c8850b1d) (w 0x846294852f0422 0x55a167c2cf0b5d 0x26de09a8175007e 0x3824dec2d5060d)))) (q (q (q (w 0x55c0ad80c10506 0x11dc4c749bf82e6 0x28a62a9858e944f 0x2c006800710d9) (w 0xc1c15782a904be 0x2682515c6a1060a 0x236c2974a2d89aa 0x3c40b448db89aa)) (q (w 0x28c62508532945f 0x2082502c50d1409 0x24f40ba48218d42 0x28d6284858e9467) (w 0x273a51bc0e50819 0x740d349cf8a7a 0x28ee03e81769473 0x15d251ec53d13f9))) (q (q (w 0x208424c4a3f89f2 0x13f427d87f09483 0xc14106826c89f7 0x66c17e44fd8612) (w 0x143c507858e9487 0x1aac354854d0d32 0x4fc09e886c948b 0xcd42308859148f)) (q (w 0x22144e7878d070a 0x70c3568a45075a 0x1534410849b0d4a 0xf7420886a90d56) (w 0x216635083211482 0xe1419a8a4708c1 0x70c35689cf0f1a 0xf74428897d075a))))))) (q (q (q (q (q (q (w 0x126424d8411084a 0x208435083210d52 0x163a410c8590d56 0x216634d88518aae) (w 0xce24e7c5550b1d 0x10dc5204a4589aa 0x208635083211042 0x55a520c4370931)) (q (w 0x103a524c1730226 0x66450d4a4b803e 0x76e0ed84d29437 0x49a269c0f90811) (w 0x135c25d4a4d83de 0x99c1834a4f865a 0x294e19684ba94a3 0x2956296834d0a55))) (q (q (w 0x158a52bc2670a5d 0xc4c2e8856103b6 0x14dc145869083b7 0x14cc05f83ce8517) (w 0xb4c00540bf8a6a 0x3fc07d89c68627 0xa2c1fb43cf8cce 0xfde29e88a48517)) (q (w 0x14de26183470979 0xbe22e8c3990921 0xcdc20646678536 0x3ec07a886c914b) (w 0x2966407849a938f 0x4a252dc3510421 0x215e182812710ae 0x297652c84250931)))) (q (q (q (w 0x297e18a84d70421 0xafa530c469091d 0x4dc3124a638256 0x299e18b88e294cb) (w 0x29a623984710641 0x236a535c2670611 0x16fc0fc48db93aa 0x3fc45241af835e)) (q (w 0x16fe1cc848e83f3 0x180c03b819d0bc1 0x5cc3e78175079e 0x215a1e7c69b0c8e) (w 0x156434847cf8566 0x1aa4536c58f13ab 0x5ca537c6a50a1e 0x940e84a71826e))) (q (q (w 0xc82539c4bd0976 0x12ea53ac431084e 0x136c5294a7789b6 0x12ec1a2833894a7) (w 0x110c21d832094f3 0x29f6078869094f7 0x238a53fc2b30611 0x13544fb8a8187d6)) (q (w 0xf941b987749507 0xc5c27088e28eeb 0x2a1e1598570950b 0x2862544c9f314e5) (w 0xd344714a8b81d2 0xa142a54a8d862e 0xc5c18d8820951f 0x13a40dc854a9523))))) (q (q (q (q (w 0xe6427c8a209527 0x2a5616488da9443 0x5d254bc34b14bd 0x13543514a99810a) (w 0x2a6e352850d110a 0x64c3238a65079d 0x10d4301848d030e 0xf3e42c841107e2)) (q (w 0x2996354869d1536 0x2a6254ec3310975 0x18942f08a9f826e 0x61c0c9819d0c8e) (w 0x2a8e54783049543 0x27ac34a82b30ad6 0x10ec190835d0722 0x1a8455086030886))) (q (q (w 0xf3e1e786a88887 0x11845238a7d0c8d 0x14a44d0821106de 0x110c5014a478d42) (w 0x180a221ca6f0d32 0xc842f0843b033a 0x280c22183a30762 0x143444286a3152e)) (q (w 0x1a8453286a5079e 0xf3e34e8a6f0d32 0x10ee1c6834513d9 0x1702221c5470ad9) (w 0x1032124c2490b66 0x1a8a2d9c3330f1e 0x70c54d850d153a 0x2a6c54445c18d4a)))) (q (q (q (w 0xf3c35481c314da 0x1a8c3c586a4879f 0xf3e35489d5079e 0x178618481e7006d) (w 0x108c20689c70c05 0xc0e8478f8822 0x740e8478f8f1e 0x78c1988393138f)) (q (w 0x78c3c789dd13ab 0x1a741988a9d0986 0x1a640e183cf0d56 0x15344c54a0394de) (w 0x1a5445d8a2a94cb 0x123455089eb0c06 0xe4453286ad0a7a 0x1a563548a6f0d32))) (q (q (w 0x1ab4108853d0f35 0x1a541ae8a650a9a 0x27743548a6f0d32 0x1aac34e8a03110e) (w 0x1e2c3514695879e 0x153435286950f17 0xf3e35483cf0d56 0x90e12182450b5d)) (q (w 0x25ba2d7c0f31465 0xd1c1c6469586da 0x27761b785289177 0x27ae1d184d50fea) (w 0x842479c3a311e5 0x280e19083a909c2 0x1fd2515c3a90fc1 0x13c0ba4a3386ba)))))) (q (q (q (q (q (w 0xdbc3d6404f872a 0x27764ee82108f5b 0x2752280c7ad0a01 0x2a7426184c513ce) (w 0x22144e747ad8662 0x29bc3d6869893ab 0x13e44ea86a310b2 0x1eb635286a7110a)) (q (w 0x1a8c42cc4d51539 0x27562a685550d56 0xd7425884c50421 0x279e1c983910646) (w 0x2996207838b08c1 0x17064ea85c10b1d 0x1aa435681c30f5a 0x2a72536ca6f0d32))) (q (q (w 0x163c28686a30f36 0x1a9453686ab0a7a 0x1ab40e187ad13aa 0x1e6e53786990d52) (w 0x1a6435481c30b81 0x13643c745c194de 0x1e3e1988a9d0986 0x1e3c35184a1017d)) (q (w 0x14f420f85c50b9a 0x27543cd85c10d56 0x119434b869f0d36 0x1a94537869908ce) (w 0x1a741e781c30f5a 0x1aa205fc6ad0d52 0x29f450c45c190a2 0x2a6c35184bb0646)))) (q (q (q (w 0x70c35285c10a1a 0x28622e0c6a90aae 0x1a7c0ed85610682 0xda2e6c5190d2e) (w 0x29f42e6478f8152 0x1aac29e858f0a1a 0x1a9423384650b82 0x1a741e781c30f5a)) (q (w 0x1aa405f85570d5a 0x2a6c54486a28b83 0x104444388510a1a 0x70c05f83f10b82) (w 0x2fe354869d0d4a 0x24f407e83d714c9 0x262a2e0c13702ea 0xe2452345cd8aae))) (q (q (w 0xfd407283cd02f2 0x1354354855707f2 0x135425d83350646 0x1a6c09b85cd0386) (w 0x189405f86470b82 0x29bc34c846308d2 0x1a7435683cf0d52 0x11841c581788d47)) (q (w 0x12ec1fc83cd01ca 0x158c26283410516 0x1a5c34f856103b6 0x1aac29e84af0aae) (w 0x173428c81c30d46 0x191c2e0869b026e 0x118c2348625017e 0x119c3548a6f0d32))))) (q (q (q (q (w 0x1a7435683cf08ca 0x1a6c2ab86a50f16 0x189405f86470b82 0x29bc34c846308d2) (w 0x1a7435683cf0d52 0x180c2d7817283b7 0x170434d81db0832 0x4dc537869908c6)) (q (w 0x11a431280bf0c8e 0x2fe34e83cf0d5a 0x282a0edc3350981 0xa2e198840d019a) (w 0xd0606780c91359 0xf3e25d83510f19 0x16be26e82b50ae1 0x7422e0c32914ed))) (q (q (w 0x11bc24d462583ba 0x1a5e16981548c8f 0x2a441c389631021 0x1a845378699017e) (w 0x1a7c2e6869a8d3f 0xe1c52d88208b9b 0x118234fc6a11522 0x258c34f46a387b2)) (q (w 0x2fc54883870b9a 0x17363508a6f0d32 0x127234fc6a11509 0x2fc54883870b9a) (w 0x1aa43508a6f0d32 0x17361f58320817f 0x1a9619083790a51 0x1ef23c5c0e50529)))) (q (q (q (w 0x1654356479b84e2 0x12ea443c0bf0f5b 0x11b452c496389aa 0x1a9c355835f086e) (w 0x1ab435085930b22 0x221e05f88870d3a 0x1a9a4c5c3a106bd 0x164435585930d3e)) (q (w 0x11b419080bf0d5a 0x1eb434e849708d6 0x1a7e44380bf0d42 0x164c3538965101d) (w 0x1a74443869f0d42 0x2fe05f86ad0b2a 0x2a3a34fc2b10ae1 0x1a9e2b6830507d6))) (q (q (w 0x2fa356c07707a5 0xf9c2a547ad941e 0x2596142856a910f 0x69a4eac08502ed) (w 0x1ad2507c021019a 0x1e9a523c6bf0a1e 0x204a532c7a50662 0x29be0238a6d8266)) (q (w 0x1b1253bc79d0c09 0x3e43024a7d854e 0x2a4602681a89513 0x1b1440d84231511) (w 0x95c11a4a89890a 0x10341ee8792952f 0x13ea54dc8cd0666 0x2552267c4cf09a2))))))))) (q (q (q (q (q (q (q (q (w 0x4d453644d18a0a 0x11dc23a832089f7 0x34005881294db 0x8443604aa18d76) (w 0xd4418a86bf0a0a 0x8a43124aa58696 0x1b042978625803a 0x1afc0e18505097e)) (q (w 0xe4c35f850d0d7a 0x2a9e35f850f0d6a 0x8540ae88c50c4d 0x22bc357853d042e) (w 0xf941f4845f0d8e 0x1894296836f0642 0x2a942be86bb0986 0x143c35a8393071a))) (q (q (w 0x1b0455384d50d8a 0x1afc28686bd0a0a 0x231635c81c30d86 0x22bc06881bd04e5) (w 0xfa41ee845f020e 0xdbc190899f1022 0x231426186250a5a 0x1b0455286bb0386)) (q (w 0x1f5428686bd0a0a 0x144434880931026 0x1ad41c9838d0096 0x2a82462c6bf0a1e) (w 0x1fc11a4aa1800e 0x2aa612d8232954f 0x204a555c24f0465 0x2ab620780ff01fa)))) (q (q (q (w 0x2abe09e80f302f1 0x204c558c0f702ed 0x70c25d4ab3955e 0x2ab4559844b09aa) (w 0x1a443ea853906c6 0xeb428686bd0a22 0x1b041d1832107ba 0x1aec55288c50a0a)) (q (w 0x112e35f850f0d6a 0x178c22589d70c91 0x1ae420885890762 0x1ad41cb857d075a) (w 0x1afc28286c10a1e 0x2341ca444b918a 0x11a450d86b0918b 0x8cc31386c704b2))) (q (q (w 0xf74230804d0276 0xeb41d186b90642 0x1dd455285890822 0x275e35d808d0722) (w 0x2ace36085050d7d 0x74c11b49d793ae 0xd8c4eb4ab5924e 0x1a4428886be93af)) (q (w 0x13bc2ba49d793ae 0x2ade1d6849a89df 0x2ae635f85050d82 0x8da4afc3e512bd) (w 0x12e455dc23511ae 0x257c55c4abd8422 0x1a4255ccaa50d76 0x14143608511157a))))) (q (q (q (q (w 0x275c35f850d0d7a 0xd7422583850716 0x1ec431284bc957b 0x11141d184d50722) (w 0x1b0455286bb0642 0x70c55c83310a0a 0x1afc28686bd157a 0x272c3134abf8896)) (q (w 0x118409e81390c92 0x2af43638abf07ba 0x204c2c4857d0822 0x1afc28686bd066a) (w 0x2ae435c89d70896 0x1dd451684449397 0x1aec55c89cb07ca 0xcc428286c1154a))) (q (q (w 0x112c35f850d0d7a 0x272e12d82348897 0xe4a225c44b148d 0x8c19e49d7812a) (w 0x2a964bb8448945b 0x126a550c6bb1541 0xabc1844ab9875e 0xc1255fc263157b)) (q (w 0x26f2560c2d30552 0xb4c1824ac384ba 0x2e40f38998958b 0xb4c5504999816e) (w 0xd544d54ac785aa 0x74a564c0bd03de 0x84c0314acb83c6 0x178a566c15702b2)))) (q (q (q (w 0x2322567c6c1073a 0x26bc4094ad18596 0xabc5504ad38192 0xca41904ad58552) (w 0x16342bf82f895af 0xe8c481865e95b3 0x177448f8321098a 0x24c1e887b30982)) (q (w 0x277c00d801d0102 0xcc41ca80470cee 0x20b443983410fea 0x18821a0c47d120a) (w 0x28f44374903832e 0x104453a86630f1a 0x197c4828385080a 0x20b4439832107a2))) (q (q (w 0x2b6e0e186610cca 0x22e41a0878510dd 0x1dd453a84610cc6 0x20b4439857f0822) (w 0x229c4874add8caa 0x131c33187f70a76 0x282c43788711446 0x198427c8adb15ba)) (q (w 0xf44332864b1246 0xeac1d883210cbe 0x21cc2bf8397074a 0x19da56dc905105a) (w 0x1ec56ec4610192 0x21cc3fb839107d6 0x10244ec89050fea 0x121c5114adf905a)))))) (q (q (q (q (q (w 0x131c2bf88b913fa 0x248c27c86610cc6 0x1fd44378655090f 0x197c4168adb120a) (w 0xc843328adb15be 0x29d42434a2390e6 0x1fd443786551446 0x197c4168adb120a)) (q (w 0x1882243c8730cca 0x19dc46881390596 0x276c4d7864b03ee 0x241423089230256) (w 0x192c568892291a3 0x118c53486210afe 0x121c3bf891f11a2 0x2b6c32f88730cca))) (q (q (w 0x241441687e1120a 0x7dc279448795b6 0xe423f0c4f70eff 0x234656d890500f6) (w 0x288e1998081071d 0x11844d088711385 0x1fd443785850b12 0x20b4482838d0646)) (q (w 0x19f44914ad190e6 0x4e4325862115bf 0x247c3328ad10256 0xf5c2438391010e) (w 0x121e4168adb120a 0x288c24388d10ced 0x121e56d8905105a 0x234619980810725)))) (q (q (q (w 0x279e2c2858913cd 0xe4c198886f10e2 0x288e416890515b6 0x140445b81c50985) (w 0x248c52d81c30c96 0x29d4043891f00d2 0xe2c439835d080a 0x234433b83d71446)) (q (w 0x121c1b1882d15b6 0x21c427848b7920a 0xd64416833110de 0x22dc32f8665120a) (w 0x1982511c4871246 0x104453a8663147a 0x19da51ec3d7080a 0x20b44398a3d11a2))) (q (q (w 0x24141b1835d15b6 0x199445b865f090e 0x70c1e74a3d9446 0x234433b828b14ea) (w 0x2346482882d10e6 0x288c4688a3d10dd 0x121c1ae8363116e 0x2b72243c90515b6)) (q (w 0x22de482882d13be 0x21c432588b9114d 0x101453a890f0cc2 0x1182468c873105a) (w 0xe341ca8775008e 0x1dd445b49df86c6 0xd741c689df116f 0x21cc202840f11a2))))) (q (q (q (q (w 0x124a468c905105a 0x83c0304493872e 0x22c2030c52d06fa 0x197c249806109ee) (w 0xb2c0cb84691192 0x1862bf85dd0c42 0x29d4249c8b911ed 0x192c330862100c2)) (q (w 0x195443984610272 0x19dc4918665090e 0x234420889050666 0x280432f4061905a) (w 0x21c432582cb1192 0x29a4190862106f2 0x184231897107ca 0x16142c4857f0802))) (q (q (w 0xc8c491866510e6 0x241441688d1064e 0x14ec46c88b880c3 0x21c43258271114e) (w 0x1024072890f0cc2 0x20b42c2858d00c2 0x229e540856880c3 0x100425884c50926)) (q (w 0xc8c33285850b12 0x24141938a690c42 0x198432a8873105a 0x2b4432f449390e2) (w 0xb2c24989711192 0x248c332857f0c96 0xc9c534862108c6 0x21cc416890511a2)))) (q (q (q (w 0x19f448f449388ae 0x162425b81c5046e 0x199432583230b0a 0x13402388710c42) (w 0x124c230812b0276 0x186468892300c2 0x197a249c9e71209 0xe2c438849309e2)) (q (w 0x23440308359070a 0x1864918665120a 0x124e4718a930fed 0x13c62c288b90a65) (w 0x19f62c4857f0a39 0x7d42a0853f0fe1 0x16142c484f30a66 0x234049867683eb))) (q (q (w 0x132c26481f489e7 0x21cc19083670cfa 0xf4432b864f0c86 0x248c33284f90c96) (w 0x195424385dd073e 0x20b433088710cbe 0xe320fac061079a 0x7d41938431151a)) (q (w 0xf34482887309e2 0x116441688710cc2 0x1f841be41f580c2 0x19dc046803f123e) (w 0xc841d1839113b6 0x116432581f51456 0x24144398589089e 0x21c41e883d71246))))))) (q (q (q (q (q (q (w 0x1032030c82d00c2 0x15820fac405141e 0x104453a86631172 0x12ec26184c503ea) (w 0x16142bf86610386 0x18432d833110e6 0x24141b1835d105a 0x19dc1eb8460890f)) (q (w 0x21cc0fa801d0eea 0x20b419883950fea 0x196c2438341120a 0x130a1a0c65500c2) (w 0xcc41a084c98386 0x20b4030865b120a 0x20b419884c88683 0x132648280610cb6))) (q (q (w 0x163432588b51245 0x23448f80690b12 0xcc424383950682 0x2414030865b105a) (w 0x130a030c4c9038a 0xa940e1834191be 0x10a4213890b0e72 0x243c07285850b1a)) (q (w 0x18423e83311416 0x121e482882d135a 0xc841ae88b70fe9 0x121c0e184bb06a2) (w 0xcc44d68a0b13be 0x121e482882d10e6 0x277c20788b70719 0x21cc482882d080a)))) (q (q (q (w 0x132e13886d08993 0x3942c2858d052a 0x243c53a8739054a 0xd743c1890b081e) (w 0x11f443989050992 0x1cdc416840500c2 0x13d2264c06108fa 0x2b7c31944f183ee)) (q (w 0x1b4439d812b0272 0x140227ac06108fa 0x82c1194501870a 0x21e2292c8af0a4a) (w 0x2ad2299c1b7049e 0xe24292853303fe 0x118427a891f0f5e 0x14f44fe87350a02))) (q (q (w 0x104453a83e50e72 0x1cdc19388730812 0x19dc243886f0636 0x20b448284c90666) (w 0x13d6030847d0e76 0xa52280c53d1429 0x27ea292c5850b1a 0x140439c85250536)) (q (w 0x394200890f04e2 0x162439d86d109ea 0x20b426483230b0a 0x21c4030847d0e6e) (w 0x230a27ac48710de 0x27ea280c46308e2 0x21c419185850b12 0x109c264848710de))))) (q (q (q (q (w 0x15fc51f4525905a 0x1b446045338596 0x97c48f802703ee 0x14ac0f2800b049e) (w 0xec42f6857509ee 0x18cc16585330e6a 0x151c230813b135e 0x15fc2b488a70a76)) (q (w 0xd8c29284270e76 0x18423e882d120a 0x270c49184f510e6 0x21c419185850b12) (w 0x1496264848710de 0x18423e857f0a01 0xd6c49845018a7a 0x171411b85cb123e))) (q (q (w 0x12c425b84cd038a 0x24141bf85850b12 0x18423e872d0df6 0xb2c2bb857506d2) (w 0x11c026813b0c66 0x1ce429e850108c2 0xd8c39d86d10a4a 0x248c43884f50076)) (q (w 0xc8c243886f0afe 0x11f439b89050992 0x243a1adc3db00c2 0x1b44165873711f6) (w 0xda6030847d0e76 0x118409d81390ced 0xc841ae833314d2 0x20b4264832706b6)))) (q (q (q (w 0xda21adc90510e6 0x1b441ad8633025a 0x148a1adc06108fa 0x1e4a1b4c4c1098a) (w 0xf5c482887309e6 0xd6c41683fd07a2 0x12c6268873a890f 0x1ec1c6876f072e)) (q (w 0xff4482857f06c6 0x18423e8923090e 0x12c225bc82d06b6 0x121c3b789230afe) (w 0xe32243c06108fa 0x204243839708b2 0xf5c48284b70cee 0x1e4c416835b07fa))) (q (q (w 0xff41e8890510e6 0x24a2243c35b105a 0xd4443788710b12 0x248c0e18321149e) (w 0x1cd41ac835d0f22 0x241443983d1090e 0xd6c416806108fa 0xe3451587b6896f)) (q (w 0xff42438735096e 0x18423e890510e6 0x121e416835b07a2 0x2343b784b11245) (w 0x10341ca801b0cee 0x20b41ad83d70afe 0x1cd41d28397090e 0x18423e89050746)))))) (q (q (q (q (q (w 0x1df427c867c8963 0xf4443984930e76 0x11f439a882d06b6 0x12c4198892300c2) (w 0x121c48283970746 0x20b41ad83d10642 0x1dfc368449390e6 0xdf4491887109ee)) (q (w 0x21bc046803f123e 0x16cc3fa83910cee 0x21cc2c483210926 0xd6c1e883d7120a) (w 0x121c030847d105a 0x1b440fb89108927 0x19dc046891f1246 0x1cd4034801b0756))) (q (q (w 0x28ac2068395071a 0x11f44828493064e 0x20b41ad83d700c2 0x11641ad4061890e) (w 0x1861ad844f00c2 0x24ac1adc0fd107d 0x86c25180950112 0x5ca1d5c061011e)) (q (w 0x3f44a5448781fa 0x24ac4b68aba8927 0x1844808493027e 0xbe2251c45d0756) (w 0xb1c2c6857f0542 0x12de15082948963 0xeac03084a302e9 0x128e07f87ea8757)))) (q (q (q (w 0x2aea0d5c0cb0355 0x6dc0ff44c18042 0x132655d8ab503a6 0x2aec012845f0a71) (w 0x2ad402684c8899b 0x8dc0268aba8993 0x13d63e0839289e7 0x140619988cd0a72)) (q (w 0x5d407f813f1255 0x2404030849302ee 0x10241a2833a8a4b 0x163425b4533881e) (w 0x4f449544b78b0a 0x1ff229fc061027e 0xd942304541848e 0x1843e883aa8b8b))) (q (q (w 0x190e0e282988b97 0x195e0d481a7046d 0x172c09f813d099a 0xeae03083ab012a) (w 0x133604a80ff0a01 0x14e2280c20b0a55 0x77c02881d30662 0x172e04a82350466)) (q (w 0xe4419880511569 0x22c02746778726 0x130c0f181d0809f 0x7dc39941d18976) (w 0x12c60c884b08cfb 0x1cb611d8195130d 0x234a3bec19b0f01 0x19f4368477f827e))))) (q (q (q (q (w 0x18441508a428cfb 0x16342bf817301e6 0xdfc04887f90d72 0x18404285ed0476) (w 0x1840ba83ab0d3a 0x3dc25886108f03 0x18cc048817700c2 0x18409b877f0da2)) (q (w 0x17b2258c7810d72 0x1b44319807d0e5a 0x1842bf81370a7e 0x12da396c3ab0d3a) (w 0x23a430888e70996 0x1cb40b980e501f2 0x18425889010a4a 0xeac499869c8963))) (q (q (w 0xc1c16282bc896f 0x1b4433e84b70472 0x163447488e70996 0x149403483ab0d3a) (w 0x103a258c4b10dce 0x14fc0b6801f08ba 0x5d4449873a896f 0x1ccc03083ab0d3a)) (q (w 0x29a44a886328997 0x7441c5832908c2 0x70c13882250e62 0x1cec33e86d10e6e) (w 0xeac34e872f0b1a 0x5cc06680690d72 0x24404587eb0efe 0x12c603084b10996)))) (q (q (q (w 0x132e30780fd0c01 0x1e5a29fc3310985 0x1e6c336467d83ee 0xcb4190469d8b0a) (w 0x117c4f187d28e5b 0x5d40bb813f027a 0x29a44a886308f03 0x7441c5832908c2)) (q (w 0x33413882250e42 0x1fec09e81730d6e 0x7dc3c080690122 0x1c8c393872b0386) (w 0x240438f869b105e 0x11e41d580610b1a 0xcc40e847af8962 0x19ac11285b70f6f))) (q (q (w 0x7dc0d680690756 0x22c336893d0bae 0x1843d7835b0122 0x1ebc25b80608f83) (w 0x254431744b78f82 0x100c196846114d2 0x9c411288a103a2 0x6c339866b0096)) (q (w 0x70c0fb84b702e6 0x1b344c088e711d6 0x1a43e0870f0d32 0x12c423d83ab0b1a) (w 0x89603087af06b6 0xcc434e81c70b6d 0x21b41ca88130b86 0x4fc22f80e501fe)))))))) (q (q (q (q (q (q (q (w 0x894292817502ee 0xeac03087af06b6 0x89611e87d880c3 0x1cfa1d5c3730795) (w 0x12c625384a9153a 0xcc44ab84f51359 0xf741fe8792896f 0x7400f84c289eb)) (q (w 0xc00481048a4b 0x1a6613888fe8cd7 0xe4a195c32b125d 0x1a761d48211068e) (w 0xcf23d7c4d50979 0x11d41c347c18752 0x1f8624c849d0fb3 0x223a3f8c0eb11a9))) (q (q (w 0x15fc44647f78122 0x262c24d47f98b0a 0x20b603084990ff7 0x116a417c5851461) (w 0xd1419e445b9332 0x21be09a817490db 0x177229ac4a10a69 0x17a2438c07100ea)) (q (w 0x21c6438865100da 0x1742439c07502d1 0x62c2f345d18b3e 0x18ba43cc6e70c9a) (w 0x22363668651025a 0x1b6432f812d0c75 0x224e2d08766911f 0x22862fb82570de1)))) (q (q (q (w 0x1d2400580070b85 0x94412580069163 0xbbc17586ae916b 0x22de369800c85d7) (w 0x1b4c00580070cd9 0xb9c45bc8b71183 0xb9c33648c39542 0x3dc04487d7119b)) (q (w 0x234610d817302ea 0x234e07b808f02ed 0x4fc466c8cd1025 0x234646888d311ab) (w 0x20aa3efc7df0c91 0x1f7c46888d9827a 0xbb445648d185d6 0x1abc1748690915b))) (q (q (w 0x234646888e7915a 0x1c0d481a7045d 0x11c51c48e98016 0x1f7a475c233045e) (w 0x3447448f785d6 0x1c00585b491d3 0x23ee32c800d0cb2 0x1c005800d0fd1)) (q (w 0x93c47548ff8dd2 0x241604787e89203 0x14ac2978375115d 0x1ac417386c89217) (w 0x22404781b4921f 0x241604489049223 0x247e0f281df045d 0x1c52491c02d0245))))) (q (q (q (q (w 0x24fa494c39b073e 0x16044e2492b827e 0x1b44211892f8b1a 0x181c36685e50dba) (w 0x24ce1eb89ac9263 0x1b3249ec79d0db1 0x254c4b6493f938a 0x25463d0890e9297)) (q (w 0x254e04780891199 0xb9c550496d82ee 0x3fc4b648c19182 0x92c11681fb119a) (w 0xaac15889531182 0x2455d422d92a2 0x159c0e184bc92db 0xf5c00284090a66))) (q (q (w 0x8b407e896d012a 0x2a8417386d2845b 0x10444974533801a 0x10b435c892f8812) (w 0x33c3138409031e 0x1f542f1817314de 0x1407e82330106 0x8ca4b6c2e70436)) (q (w 0x2344302896d12a6 0xac41738aa10496 0x252a4b6c9510556 0x8ac24981a90042) (w 0xb9c550896d03f6 0x8b44a882ab0562 0x24bc21686d08927 0x18a4067818f0812)))) (q (q (q (w 0x3f429982d502e6 0x254c18386cd0bca 0x254431280950106 0x233412588148a67) (w 0x5dc07e80211182 0x8b424986070a66 0x254415582b111a2 0x3fc46a422d91ce)) (q (w 0x5dc0ba80fd0927 0xe745088aac8a67 0x9f418382590d82 0x1a44a8858d0b16) (w 0x5cc06787d50112 0x178c04787d701fa 0xba434885330106 0xb7418348c185ce))) (q (q (w 0x29bc46082bb04a2 0x23c3eb80fd02e6 0x234444a89510a66 0xb9c1748691045a) (w 0x23c0ef81d28a67 0x24fa3ebc233045e 0x22b42c68581012a 0xc0ff48c18846)) (q (w 0x8d246ac1df03a6 0x181c44a88d51182 0x1abc45686dd11a2 0x235604a89309183) (w 0x73c0ff85cb127d 0x160446088d5046a 0x1abc45688950b1a 0x1b742118485013a)))))) (q (q (q (q (q (w 0x23442998607045a 0x172c46a82328b97 0x121404e86af115a 0x172e4688533045a) (w 0x16342e582591279 0x108c35788ad12a2 0x14cc303822d0dba 0x14f436d45cb91a2)) (q (w 0x1b7414d85870ac6 0x1b7c2c0822d0a66 0x134436b48c18a66 0x160413e83070472) (w 0x254c0a5848691ab 0x77c183823505ba 0xe5c46a82bb04a2 0x234444a8499093a))) (q (q (w 0x254435788ad045a 0x121a0a5c5330dbe 0xb744a984878266 0x9440ef8307046a) (w 0x234411688950576 0x254429986af115a 0x3fc09f866c91ab 0x24be0bb817501fa)) (q (w 0xc1c12c814b0db1 0x1abc45688d504fa 0x1b444a888c10822 0x57a0a5c5330b96) (w 0x172e23b849b06ee 0x254c031813302a9 0x9f42e5892f0112 0x1b4431488d504fe)))) (q (q (q (w 0x22540a5819d031e 0x22b44688607045a 0x52e04e85330d5e 0x3f44a9845102e9) (w 0x8b61a187b3080a 0x3f407f895b0cd9 0x95c041817702ea 0x1abc456814b0bca)) (q (w 0x3a0a5c9510a66 0x14ce04780830112 0x17da3d9c9350e2d 0x18a456c5fb0a7a) (w 0x23060aa815906f6 0x40246ac2b10611 0x8d2497c40913b2 0xeec1904931839e))) (q (q (w 0x8411a4935876a 0x142c291493d8036 0xf1c18a83c8927f 0xf2618d83c2878f) (w 0x252e11a804903fd 0x7940ef81b7123e 0x256e0188122923f 0x25b618b880f14bd)) (q (w 0x125a4b8c4d50a55 0xef41904981901e 0x23b62c988ec930f 0x159c0f6835109d9) (w 0x26b626e84bc9333 0xe4228fc23f0a3d 0xb6a4d7c3af010e 0x1db216cc2d9037a))))) (q (q (q (q (w 0xb6e423873b0b36 0x1f8e4c187e30dcd 0x211e362841b0c09 0xc1c16285770d8d) (w 0xaac29d8aa10496 0xd342b885690562 0x127424c84630b02 0x25404183c49307)) (q (w 0x81c3eb892509aa 0xaac550824b060e 0xfac4c485690ada 0x127424c89830642) (w 0x2a824c1c6bb1286 0xc2414281e9041a 0x52c2b68571060a 0x260c35c84190d6e))) (q (q (w 0x7d24e2c8f70822 0x271435849db804a 0xb9c174869105be 0x278e1a684ec938b) (w 0x2a42116c22d11ed 0x282c0ba8ab501fa 0xf7c2668095129e 0x95c1168321078a)) (q (w 0x127424c830904b2 0x1adc35c814b1286 0x271436288470846 0x1aec348860511ee) (w 0xba416f84110d62 0x106c308422d85ce 0x106439c4847882e 0x183a423c8470c3a)))) (q (q (q (w 0x17324a7c71d0846 0x12744a18499069a 0x271609f81788b9b 0x279e09e813f034d) (w 0x253e423894f0e51 0x27f6236836108c1 0x27a2500c36308c1 0x185a508c405068e)) (q (w 0x1cda50ac7330832 0x23a2511c61b0832 0x1241174a31842a 0xcee1c4833a9473) (w 0xda116c8d10459 0xb4c47d4a3d869e 0x23433b4a4385aa 0x28e651c82348cef))) (q (q (w 0x296e18a899f0fb9 0x297e0f481e30469 0x242a34ec3150d39 0x5ec4fc4a6f89c6) (w 0x2a06159830493f3 0xd1e20283470ae1 0x1eac2ee81a10ca9 0x99412f8aa08f57)) (q (w 0x1b041cc86b49527 0x9741318aa0955b 0x126c212838695a3 0x2b76408849c95b7) (w 0xb2c56fc12d057d 0x2b8e06c812895c3 0x1ea2572c5110b1d 0x66417d47a98a22))))))) (q (q (q (q (q (q (w 0xab45714ae7858e 0x10ac4af4ae994f6 0x1aec23f86b715d7 0x3dc4094aed80c2) (w 0x12ac2814aef81e6 0x1eae3d588788a07 0x13423fec5970ff9 0x164446344d18b26)) (q (w 0x231e2c988c890f3 0x23da464c0f71475 0xc64542495392a6 0x28be2408a2e950b) (w 0xd1a2dfc59f0b7d 0x11e434543478862 0x1a2e20c8a8a88f3 0x150233bc0030ced))) (q (q (w 0x12a42e645418b42 0x27862af89e08b9b 0x2ba2537c1b714dd 0x16444c84a8b8382) (w 0x1ffe18a87fe9323 0x15da51ac59f1469 0x129426745778b2e 0x133e2ca88f0894b)) (q (w 0x163a478c2e11425 0x14144764a1385be 0x2ba62cd849091db 0xd023ccc2e30f31) (w 0xb7c54a43418aa6 0x264001809a85bf 0x40c00281068133 0x40e1778a2e8137)))) (q (q (q (w 0xfda083c47b0b7d 0x143c51043f78b32 0x174623d85d08b7f 0x298223dc47b1469) (w 0x165c5094a218b2a 0x16862d087989427 0x236a16fc5a305bd 0x60432047998b46)) (q (w 0x6c52548db8e76 0x1b5428686d6945f 0x292e1688576946b 0x160411c822906d1) (w 0x234430243698b16 0x16342c08491033a 0x1a4404185e3045a 0x298617388f705d2))) (q (q (w 0x41254ac5670a55 0x52c11a88d10042 0x5dc0ba80c90612 0x29da578c8f712a2) (w 0x9642f186c111a2 0x2544116858d04ae 0x8b617382e90d22 0x230a53bc02102ed)) (q (w 0x77c11a4af3924a 0xc24183827d15e6 0xba43488951045a 0xb9c35c8a6105ce) (w 0x35c09988c0845b 0x1af2460c00905a6 0x3f435b832506d2 0x254412c86c111ee))))) (q (q (q (q (w 0xc8c17382e90d22 0x20fc2c5858d0706 0x258403488f712c2 0x2594182436991ee) (w 0x19ac26049658556 0x5dc530c3f1020a 0x1a441b4895311ee 0x1ada579c2e705d2)) (q (w 0x5d40bb8af30926 0x1a441b4895311ee 0x1a421b4c2e705d2 0x258417382e914c2) (w 0x2ad2249c8f702ee 0x2334027804d0662 0x258424986b701fe 0x1ad43ea817702ea))) (q (q (w 0xb9c174869106d2 0x260a1b4c8d111ee 0x247c23682bb06be 0x1aec06480cd08c2) (w 0x254c468830704fa 0x1634034838106b2 0x8b457887d50b16 0x23dc4a883690612)) (q (w 0x20fc17382e90d22 0x1a441b48af112a6 0x8b617388f705d2 0x235a1acc8950605) (w 0x8d41b4c23700a2 0x2b3a1c0c3970722 0x8d4249c25704b2 0x1a444a883810d6a)))) (q (q (q (w 0xe0611682e705d2 0x1a44116849315e1 0x2336173895105d2 0x260e01284b91595) (w 0x940bb8ad302e9 0xe0446686b50726 0x8b41cb82e711ee 0x14bc0f68a30804b)) (q (w 0xc2418388010a5a 0x124c2f1839d0d82 0xe5c01287d50106 0x23dc34886bb045a) (w 0x9617382e912a2 0x8b62c685811391 0x8bc51c820b03fd 0xba6026817485cf))) (q (q (w 0x21e21c0c35f0939 0x1f0429c44938596 0x12ac29547c192ea 0x252c11747d58952) (w 0x252e1cc8a1c919b 0x23aa50ec1930c55 0x14dc27648eb809a 0x22443744ed897a)) (q (w 0x28c610983068a6f 0x133e165853d099d 0x15aa530c23909a1 0xe743854acf89aa) (w 0x20c0bb4ad38bda 0x24c04685b495e3 0x2bd6006865695e7 0x92c12888b50016)))))) (q (q (q (w 0x2c00685d2916b 0xf4a57bc74d000e 0xc8c50c43d38112 0x1c9c29e872a95f3) (w 0xb9e173852c95f7 0x1d3a57ec39d09a1 0x2bfe3a687490a7a 0x174c3f3853d1161)) (q (w 0x2bfc003800b001a 0x2c00681ac9603 0x69a581c4a7000e 0xf842a54b05801a) (w 0x1d9c29e876287c3 0x1b0c29e86c48a97 0xac41288302960f 0x13a41a688ba9613))) (q (q (w 0x22ee2348106869b 0x25ba585c2d1118d 0x103e204840f068a 0x14b2116c1930459) (w 0x221c2b844ff89fe 0x221e15884dd0ad6 0xc2424c81e710ad 0x16cc0258600961b)) (w 0x1014066838d0726 0xb0f881a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14499438098204019736582),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(18,516155),(19,12885680192),(25,954875282531164297),(39,113812742332555),(43,7121222421509420777611),(48,1835103),(76,927837191354318991),(77,117658348617879),(95,95663820357678),(129,391843406298734606),(131,508960090381475872),(163,121508115734677),(165,118209916428351),(211,91819019944070),(212,94018043199622),(213,98416425255046),(214,124804368777350),(215,2150183021712667094620374800023562),(216,92918531571846),(217,95117554827398),(218,99515601338502),(225,227),(228,10847144907794660253702),(232,1040455772025503878),(233,126455112851590),(234,126455515504774),(237,1044962121035858055),(250,972895730300936330),(252,1040450275608092807),(254,11678351531),(255,11544125578),(264,132506722107596),(274,38689795484595757036986400),(278,4612122915973982560281),(289,123616834470152191827386402),(292,2271877479334687806636249575604240),(313,1474739),(314,1466514),(325,1040450275608486035),(359,1012672734756945604285477224482),(364,12886450332),(365,16644833409),(367,41377110001486067257503549450413891616),(370,4612122903329330626591),(371,1085481871218172070),(372,94018915647627),(373,516127),(393,68915893012521213693763723),(405,1085481323139809415),(412,8560329705974331457736),(413,8486443636193032790150),(416,571996609764109536384279568406),(419,1121514518809747640),(422,8855486620551492485288),(428,9150454358653925695640),(429,14429708435),(431,1121521666642092236),(436,914328042880680078),(448,1121521666642018508),(451,1026944424327389391),(469,8855446083207178027152),(483,1080987069898670224),(484,8265100726655300206736),(487,74962256293719262833090758),(489,11745353867),(496,16443400372),(505,35063091947850996377903154),(507,4612231017211802509404),(519,8412710711340798935190),(541,8486479672687237652682),(545,1121515068766748853),(549,14563532854),(557,4564057206447332929401241392496780),(572,436896997308817433),(573,531486884946894910),(579,118208171581587),(585,4612231017210392829981),(593,67707778714526292569571424),(594,2535600816102142132265419658395682),(600,125908511481958),(601,36574175471427834958241839),(603,8523422700980246069390),(608,788212957448323207),(612,1035924131965681798),(613,48060409819999336426815512),(614,8412683685342639022215),(615,4612231017210728374301),(616,563012083009585200),(617,972895731106177177),(627,1117024664621465768),(628,1080992019110232232),(629,1117020816129196200),(630,9150666051479267508390),(631,38690238436165147829960747),(632,4058765635257266298927),(633,96218408771726),(634,8412692696942356586638),(637,716158662817660982),(638,8855306451275415355536),(639,1085481873164337325),(640,1085495065357689003),(641,15906611372),(655,38689795687284131567624209),(658,127008760782983),(665,788217355763310608),(666,4353954082181329248306),(667,96217939026059),(668,932356186829086879),(671,1040455773166624934),(672,4612194960923368357905),(676,16645005524),(677,131949516464240),(699,563013731270271036),(720,508942495779250208),(722,14351864145614343323654),(723,8486466158039661658246),(724,14315123789751604543522),(725,14942159955973048975366),(726,15089733908562725388294),(727,1121523315305160857),(729,972895730972352647),(730,711649014735487006),(731,1035908187906162790),(732,96217939001483),(735,4612194984016132972623),(736,1121523315976560841),(737,80273610948722),(738,8117513261617339646090),(739,1080944184179867760),(740,15052993570294320398402),(741,1013422628717961364),(742,134705812611288),(743,702641815480746012),(744,508960090113040416),(745,1116972981198831736),(746,35666521691354353029759001),(747,80273610948714),(751,562985691509096496),(752,7379566925376637706374),(768,684627416971264024),(785,544971292731129894),(786,11879637135),(801,6161743979463571816470),(802,391843406298734618),(803,15101198493),(811,788210208669253766),(819,6825871803763126665248),(821,117657945956491),(822,80273610948666),(823,1085491219147604166),(825,927821796849270862),(826,963869287847886934),(827,968388282986913931),(828,125903880405126),(830,272379151208766886608579723311),(832,4169256927072885227558),(833,391845605254864921),(835,396364600662482975),(837,4353868498392762802201),(839,98967590600828),(842,1026942225639629000),(843,7121258450306439741580),(844,309521584070567438007828676663),(846,132505044328590),(847,1121523865061171369),(849,8117531279314249793682),(850,72846340947973834312122568),(851,1121517817747218616),(854,10671497355),(918,8523422700980582056135),(951,8264925050529462878257),(952,864786795631353905),(953,126457662546031),(954,125359158403281),(955,113813011112078),(956,33248374904215516744073233),(957,131956831797359),(958,4169392038360845066257),(959,1008893738108371040),(960,963884130382233686),(961,1026940026482163865),(962,4722911482203815600216),(963,3468280637427441385486),(964,4722897969754994884670),(965,5571448169104933314610),(966,74962256293719262832951494),(967,7379494858986439647366),(968,1026940026280878283),(969,8412692695292820635790),(970,1026937277300465809),(971,33249260347934903160397866),(972,41377110001477604666076760561070604320),(973,4353949547791886106646),(974,4169401061505165893649),(975,8412683683694915035271),(976,532543),(977,131956831281259),(978,16644751479),(979,16644882551),(980,3947882487389555646478),(981,1008911880251637793),(982,11677712430),(983,1121528813870399654),(984,132506722082992),(985,113257818792014),(986,4612231016111619637304),(987,8523413693780991524998),(988,436879402505281550),(989,38690238206454625577926688),(990,4353697344013394558998),(991,1085497268139466959),(992,596756620066319953411897024646),(993,1121523864993988761),(994,4722659249833994616863),(995,123709018415257),(996,132506252411087),(997,118208171548814),(998,118208171557017),(999,9187473962985214648456),(1000,113811198828698),(1001,963850593868234838),(1002,16175112368),(1003,8486335536606225973407),(1004,8412728729037776216221),(1005,132504104665257),(1006,132506252411081),(1007,10603716638),(1008,1026944424595808413),(1009,15033958529),(1010,86322065752122),(1011,80273610948732),(1012,864771402066083904),(1013,1008886590141939808),(1014,103915929870492),(1015,106115221586076),(1016,36574359866791184122036249),(1017,1026944424931369167),(1018,1040449725382910154),(1019,1040445877024710791),(1020,4612231017210594394168),(1021,9187505493132221030607),(1022,562985691509030944),(1023,1035945575999725773),(1024,12953493680),(1025,1080970025589129360),(1026,1121515066820534441),(1027,117658348388447),(1028,117661569892447),(1029,1116998823077904536),(1030,7822338331537795268742),(1031,1085492869623087313),(1032,1026944424662982860),(1033,80273610948662),(1034,792729753295634571),(1035,106115489980589),(1036,1117010368217661497),(1037,1117015867252219958),(1038,1121530462063755417),(1039,1117015865775882297),(1040,8301953677456122576942),(1041,113810125045899),(1042,932341891634380959),(1043,123709622001783),(1044,1080977170870689822),(1045,87421510426771),(1046,1121521666306465887),(1047,4280162597888548659282),(1048,136904768684244),(1049,716150965162065966),(1050,788217356300238987),(1051,932341340804694166),(1052,136352327721024),(1053,136354475204704),(1054,1085473625686343855),(1055,10671538323),(1056,136352327803005),(1057,1013424823445880910),(1058,9187528005075795230806),(1059,1117015863091470423),(1060,1085494517078286505),(1061,132504104698029),(1062,131951596937240),(1063,121508719665298),(1064,4722884457306241294398),(1065,62871780463815627174445190),(1066,125908443971679),(1067,8154433764214355206280),(1068,9187564043226314367183),(1069,954867036932235413),(1070,131951999442974),(1071,1035941174596984862),(1072,113260301770782),(1073,85766269542459),(1074,85769557909565),(1075,927847088032440384),(1076,1117005967889727583),(1077,1117010365936238687),(1078,1035947225669755014),(1079,87421711663243),(1080,927828394320977935),(1081,28412671625756449282711574),(1082,923324245609709708),(1083,4058499894839288782862),(1084,563016481593065532),(1085,16107036775),(1086,117655730970710),(1087,14362271847),(1088,16711983288),(1089,132505715417264),(1090,16107552879),(1091,1121523313761747113),(1092,123156980162656),(1093,1080987070167130256),(1094,927828395126538267),(1095,1080950782457413659),(1096,4353823445353052389407),(1097,131950053392449),(1098,136351858401432),(1099,4243030393119402549274),(1100,1085469226834428073),(1101,37783396483988588099002448),(1102,972895731307823254),(1103,136352328261805),(1104,797233348962942992),(1105,544999333096251417),(1106,1040450275608019079),(1107,1121523865866707160),(1108,65289669010057027776749704),(1109,103916265373852),(1110,79172958330896),(1111,15906472108),(1112,810742502202163314),(1113,35667554709024130031992854),(1114,8412584591307564245134),(1115,98967590600762),(1116,1116979576859156510),(1117,4612194978516896579613),(1118,977373487780929670),(1119,1116998267818156087),(1120,58337349292467098156687504),(1121,98967590600767),(1122,932356186829086859),(1123,563012083009683516),(1124,87421443252359),(1125,936862532081139847),(1126,96768768704678),(1127,4612231018861203963954),(1128,1253439),(1129,96217938993287),(1130,136902151110825),(1131,11879669898),(1132,10671562899),(1133,1008892086759727135),(1134,4612113896130075885600),(1135,6161743979463638966294),(1136,1116976274834137143),(1137,1121523865866666196),(1138,1116988373153439787),(1139,1425471),(1140,8412526042313250930856),(1141,792729752087707787),(1142,563012083009781840),(1143,38690090871222504912248857),(1144,4722659247085215547417),(1145,1085492868750647503),(1146,87421510361227),(1147,1294399),(1148,113810125013127),(1149,810742502202261534),(1150,72846488503903778604712080),(1151,864790096045736000),(1152,8892118868581959295122),(1153,5829873742162616893457),(1154,7084337941660231131200),(1155,96216797241383),(1156,35667554709024130099240998),(1157,132506721845420),(1158,7084261359569871495198),(1159,12885426239),(1160,815247750492995727),(1161,4169392028464300826638),(1162,33249260347934903160397838),(1163,4353683833214512390169),(1164,4464643520833666670617),(1165,35667554709024130099240982),(1166,32342566131844918475612174),(1167,12416573609),(1168,5571448169104933314598),(1169,7969898747490334834823),(1170,103915594293390),(1171,96218677321870),(1172,1080977166776803345),(1173,87421577379898),(1174,7121204400513036157064),(1175,7969961829221736317074),(1176,1040428282691043463),(1177,1040449725315334291),(1178,1026944424327389329),(1179,1026944424931426511),(1180,125359426830543),(1181,1085491220020134095),(1182,96768768532615),(1183,4722875446807511826479),(1184,8006823787225169404044),(1185,15101264077),(1186,1080943079768596527),(1187,9150449786876590481433),(1188,932336942758183047),(1189,4722875442959758254112),(1190,8412728726839155613899),(1191,1117015867252736089),(1192,1572927),(1193,96217066496063),(1194,38690238422653799192199216),(1195,1040449725315760270),(1196,1117016417008984216),(1197,7969898747490334834833),(1198,87421577486478),(1199,1026944424931434696),(1200,10671513742),(1201,1121528813870399686),(1202,136904768495797),(1203,7084252354570109820987),(1204,125908444364895),(1205,12953518253),(1206,1085494519091962057),(1207,1026942225639637192),(1208,1121528814205984944),(1209,125359426871496),(1210,936862535503962271),(1211,15101296841),(1212,117661569466463),(1213,963883579619401744),(1214,963883581632667694),(1215,1080981572138434655),(1216,8892357587952868196564),(1217,15637995687),(1218,4169401061505165950993),(1219,8892357580805304320145),(1220,136905573990569),(1221,9187505493132019638479),(1222,4611978784842115702810),(1223,123709823754385),(1224,4612231017211601076286),(1225,4612217503663067480126),(1226,127007620407462),(1227,4464404833902378024992),(1228,131957033476281),(1229,1121528813870252208),(1230,3468253615829677195286),(1231,1026944424662892697),(1232,1085495068847743184),(1233,69823878608786598065922194),(1234,2914864804417272758289),(1235,3468253615829677219862),(1236,5756068777307792465944),(1237,62871522110316104501043340),(1238,1121523315976249510),(1239,1013423729169260689),(1240,4722897959308023545903),(1241,900821639964467334),(1242,10671595662),(1243,990879339733221515),(1244,716157013214765195),(1245,28412671625748202878320657),(1246,106114684657821),(1247,66498742214450520209424524),(1248,106115221495953),(1249,8596714223584733315142),(1250,87421241901195),(1251,95668787273871),(1252,38690238350587407785787421),(1253,1085463728604979342),(1254,6789090952341408063623),(1255,4722884457306845331518),(1256,55919313100224310939861132),(1257,932332544376094859),(1258,113810125013137),(1259,936862535235526815),(1260,118761685926023),(1261,972895728220323975),(1262,132506722107595),(1263,8412692694193309008011),(1264,4722911482202070376473),(1265,1117024664621293736),(1266,12953452601),(1267,91819892498566),(1268,8486475169637500305608),(1269,9187564043225576104141),(1270,8486466158589753508040),(1271,616567892894588977933727752392),(1272,1121520017039089872),(1273,1121523315976634537),(1274,1040455772629418119),(1275,1121530463808970968),(1276,28412044404923949471973401),(1277,616559428347311871236395253830),(1278,1013425378637856907),(1279,4612217503662865915966),(1280,990907380635222155),(1281,9187564041576107335884),(1282,35667259750294327170621519),(1283,69521536631065378811396296),(1284,15101239504),(1285,1040450275608510671),(1286,4612217505313207337022),(1287,116009685147786),(1288,8597218685024632193230),(1289,4612217503662865915963),(1290,1008889886528970839),(1291,4353683833214512390166),(1292,4353868498943659786262),(1293,3579091739248066830365),(1294,7084252339176946802713),(1295,3578947591070816616470),(1296,4612122919273658318877),(1297,1008889887065841751),(1298,4722861930511541452855),(1299,123708816728209),(1300,4722911478904005312567),(1301,1085485721589465289),(1302,1035945575462789271),(1303,118211594018951),(1304,106114684657805),(1305,1040449725382910157),(1306,15435948090),(1307,118761685827607),(1308,96768768655499),(1309,87421241925767),(1310,941344690761965702),(1311,4722929496602325114940),(1312,136904298954965),(1313,7121294485151041167390),(1314,75264524642109967228846280),(1315,13825335350),(1316,66498926681891257304948876),(1317,563013731270271005),(1318,8597155617034575487126),(1319,1085494518957662409),(1320,132504104698001),(1321,1121523315976626377),(1322,132506990485680),(1323,1085495067505336465),(1324,1085492869623152852),(1325,1085492869622997145),(1326,1085492869623152855),(1327,128104850071694),(1328,797205861105492048),(1329,698092031129903154),(1330,136353335009399),(1331,1121523865866666185),(1332,125359158263965),(1333,132504104665233),(1334,1026944424931295389),(1335,136905372336297),(1336,10671595670),(1337,1044962122310992040),(1338,1121521666105204940),(1339,91819892392071),(1340,8560329705974532849870),(1341,1121521666105114777),(1342,1116928445541433369),(1343,136902151110809),(1344,136902151209113),(1345,9187564043226448634072),(1346,136905372664009),(1347,1121523865061171353),(1348,9150301215920327696438),(1349,9187397382547679944840),(1350,1121521666038046921),(1351,16443408573),(1352,94018647244934),(1353,1085473625149415478),(1354,9187564045974489211056),(1355,869290946491195534),(1356,113810125045905),(1357,8412683685340961161351),(1358,1044962122311327951),(1359,113810125070481),(1360,98967590600758),(1361,134704403062968),(1362,74961702841851407526166680),(1363,792729752825897095),(1364,1085463728873414798),(1365,1085463729074946190),(1366,1080977166776803382),(1367,87421443268750),(1368,87421443227783),(1369,16107036726),(1370,1035924132972314758),(1371,132506252443855),(1372,123709823770769),(1373,96218408665226),(1374,106114684625049),(1375,106114214731921),(1376,106115020071065),(1377,106114483200145),(1378,106115221594269),(1379,869298643206905910),(1380,8597119583838369095820),(1381,128108541042822),(1382,66498447057536491931697290),(1383,1121530463808970936),(1384,869293696008462390),(1385,8265069165717538734161),(1386,869296444452053046),(1387,8523422699330979070151),(1388,427877702755090464),(1389,8412728728488557338831),(1390,1026944424528707788),(1391,2287666513556575346717),(1392,4611965274043233591325),(1393,7969822201690302128264),(1394,4722897966455855759407),(1395,38689205188786497842970653),(1396,4464548966684519170080),(1397,1026944424931434711),(1398,995414821036482614),(1399,716156463526002742),(1400,96217938968721),(1401,7637740263321761865758),(1402,564555066033151200969620537478),(1403,1116991675178483832),(1404,7342335619424651501590),(1405,117655865303126),(1406,4612194984014454849553),(1407,16644874357),(1408,1116991675178483829),(1409,124806650757288),(1410,68915413320611904489603206),(1411,136347831410742),(1412,1121502422705234089),(1413,4612194984015327404061),(1414,8302007716804031750297),(1415,65289927296004205776666648)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2394832,get4 s2394832 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2394832 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x147a588c0250c0d 0x18642ec84c709f2 0x275c4d080850c06 0x164430986150726) (w 0x185c24085ff0b12 0x131e307847f0c1a 0x147e03086130fe5 0xca4589c4530719)) (q (w 0x147c235846d0642 0x18228fc0610c26 0x131c30e4b15893a 0x2c541af834506a2) (w 0x184c23583210a3e 0x131e030861f08da 0x147e202844d0719 0x131c1938811161d))) (q (q (w 0x11b4309846b0642 0x18430987f300c2 0x184c4088404898f 0xc841a1844f0c1e) (w 0x184309846d08d6 0x2c54263860d08fe 0x184309846d1022 0x131c306847f0c1e)) (q (w 0xfc407f84ca898f 0x2c00686008997 0x2c3e30980070c26 0x3400580070bad) (w 0x1c0d44b178e86 0x1c3394b19801a 0x2c6e387800d0016 0x1d42160c0250581)))) (q (q (q (w 0x281258ec5150a22 0x1ea2502c5550942 0x13545394b1f804a 0x9417686ae9643) (w 0x15740e389089647 0x1c438b4b2585da 0x2ca62ae8754964f 0x2cae07880e70c1d)) (q (w 0x12d60e3855d0969 0x2cb613885590529 0x1faa597c59b0b1d 0x2cc6005800d000e) (w 0x2cce2e78197001d 0x2cd60cb81930bb1 0x57c0ac804100c5 0x942ac8908966f))) (q (q (w 0x276e00189da9213 0x7459cc1ff0465 0x3a435b4b3b8006 0x17b259ecb2b0c0a) (w 0x3a59fc183030e 0x1cbc5984b418016 0x3400385b69663 0x1cc25a1c73f0016)) (q (w 0x1ae436887330cfa 0x22c233ecb1d1646 0x1842c748b1801a 0x2d161d8852e9647) (w 0xa5a5a3c0251419 0x9415f4b4981e2 0x2d3600d81729697 0x2d3e150818505f1))))) (q (q (q (q (w 0x21da5a8c4dd0d3d 0x1c9a43bc51700ea 0x15c25a9c5590abe 0x1736220856d0b9a) (w 0x2d561a780ab006d 0x12b625684a90ad1 0x1dc64a287710ddd 0x1ea435f81c70ea1)) (q (w 0x144438942238446 0x79413547a98a2e 0x251623b899e84d7 0x1b325abc257060d) (w 0x20c5544b59804a 0x2d7612e830696b7 0x2d7e19285130705 0x25562c9839d12a9))) (q (q (w 0x34e2d880d30219 0xb3a086c1a10ff9 0x8240ff42cd859a 0x16c643f858e859f) (w 0x119623384650b91 0x13b243fc1cf13e9 0x20aa4fac4bd14be 0x1845a34b618266)) (q (w 0x2d96041817496c7 0x8ca5b3c505168d 0x4d447a4b69811a 0x2dae1b18a0e91eb) (w 0x1ec5b6c3630721 0x169609885a496df 0x26b25b8c2390ff9 0x9417c49ad839a)))) (q (q (q (w 0x242a5b9c2c90b2e 0x163a5bac9710416 0x945914b77804a 0x58c15f4b238b2e) (w 0x165c01285b11236 0x1c9c1388b530592 0x16c61d7849c82c7 0x2de624c84751269)) (q (w 0x289c4cf8b7b893a 0x17ac0c4854096fb 0x2df43184b7f875e 0x28fc4224b818bd6) (w 0x11042b685710a76 0x1ffc2358a02947f 0x1ffe38f83ad1276 0x125c5c1c463118d))) (q (q (w 0x11043ff872516fe 0x183c50980611012 0x14340b188190542 0x194c37282c90e42) (w 0x1c720b1c6b716a6 0x6340c4817f1702 0x2dcc0c2860f0e3e 0xe423ffc6e50ca6)) (q (w 0x1ec41d1835d0452 0x1c242b884bd14f6 0x14342878725108a 0x1c8c0e181630a0a) (w 0x183c40c829b0e3e 0x1b9436787ff0542 0x12bc51f42298d6e 0x8a439181631646)))))) (q (q (q (q (q (w 0xa6c40c82a10c1e 0x165c35b8b530ffe 0x58e36786e50592 0x6543078b610c61) (w 0x2242f587d30336 0x5ba114c083011e 0x2dca3ffc0f30266 0x2543c048458546)) (q (w 0x284c391850f0e12 0xa8430785cd00c2 0x1b945b9829b1032 0x5d23c0c6b716a6) (w 0x9c43c0822914c6 0x1b9416481630e4e 0x58e36786b7004a 0x19d2114c2d50ce9))) (q (q (w 0xc1c18482d5055e 0x71411747819582 0x28fe56f86309427 0x19d2531c0250f02) (w 0x1e0456082510496 0x1c94282872295bf 0xb4c1144b2384b2 0x2cf44f28a168453)) (q (w 0x1adc138865314c6 0x1adc3938b531646 0xa6c48d49e58d9e 0x1c8c2828725107a) (w 0xb2c3188adf167a 0x194c01289e5058a 0x1b3c35b872716a6 0xc1413f81589237)))) (q (q (q (w 0x4b4318822908de 0x19d45b182bf0256 0x964128824b0e4a 0xafe35b8271004a) (w 0xc1c184891f0451 0xa4c1038a1293cb 0xc1c184829b1156 0xafc4f28a3e9427)) (q (w 0x1c9c1388b53004a 0x2cda15fc6cf0d6e 0x126c404827f0742 0x2d8c237858f060a) (w 0x92c39286750b26 0x9412c825104ae 0x27941658631058a 0x246c15f82cb0c62))) (q (q (w 0x58c36786b716a6 0x9450942bf8ca6 0x1ca44a78ae89237 0x26d24a7c71d00c2) (w 0x231a460c8c11222 0x2c8c0b148c78596 0x71407287bc93cb 0x19d646086748f7b)) (q (w 0x25439189550e11 0xb2c5a5812b02ea 0x9c44f286750c62 0x92c39285eb0e4e) (w 0x8e412c825104ae 0xafc0b186cf0d6e 0x943c08a128ceb 0x1c741cd894e9183))))) (q (q (q (q (w 0x3042378156929f 0x18e4ac817300c6 0x1c243e98133129e 0x20c04a808f0bd6) (w 0x77c1588a39046a 0xc1c184822905aa 0x1c9c138891a8e13 0x1e065a987810d9e)) (q (w 0x1e0413887091425 0x9433a872716a6 0xafc0b186cf0d6e 0x4cc031871c8e13) (w 0x23c2f587d3033a 0xac451c82350106 0xc2411482d503be 0x17aa031c60f060e))) (q (q (w 0xb740c789250106 0x18e30780630c62 0x9c403188c10d9d 0xc1c400872716a6) (w 0x58c15f87090cea 0xbe2031c6b70d9e 0xe844cf41638522 0xa460128ae08453)) (q (w 0x126215fc20f02a9 0x745654675933e 0x1e062d18ae68e13 0x57a3e9ca4114b1) (w 0x9444b48c187d2 0x126c21c8934912f 0xeac1c8491b8932 0xa6c18243ab8eee)))) (q (q (q (w 0x25562848520929f 0x2796096802513f1 0x1ff2031c0630e55 0x144439149f9847a) (w 0x165c01286669427 0x284c34d46678592 0x944ff872a9427 0x1b3c0308a1316a6)) (q (w 0x27fe37280630d6e 0x220c50bc3790641 0x85c28148838a5a 0xd441a98531017a) (w 0x282452c849d12be 0x8e411d85eb077e 0x71c34087250bbe 0x1c8c0fb872b0e3e))) (q (q (w 0x282450b8a58842f 0x17ac4b683bf0a5a 0x8e411e823b0e4a 0x206410b87210bbe) (w 0x27fc34d86b70e3e 0x1b3c031872b0dca 0x140e235880e842f 0xa6c15085cd0c1d)) (q (w 0x2b2429846818bbe 0xd7c220837906f6 0x17ac1df849d0936 0x8e411e823b0e4a) (w 0x27fc10b86810e3e 0x18c34d86b70dca 0xaf210bc6cf0e56 0x1a0613882bd804a))))))) (q (q (q (q (q (q (w 0x169240cc0631425 0x2d4c2c745a5825e 0x18438e85951032 0x1b3c39586b7004a) (w 0x206609688968e3b 0x17ac11f84d10e45 0xe5c1d683af0e4a 0xd7a4ffc46f0936)) (q (w 0x28fe4168a1788da 0x27fc3184a638b62 0x2ddc40486810596 0x1c9c5a9872b0b22) (w 0x18c423787d293ff 0x1c94161871f025a 0x1adc1388653004a 0x17ac036891295bf))) (q (q (w 0x164c5bb880914c6 0x1c7c4ff872915be 0x1c9c5a986530e56 0xb2c44b45eb8d6e) (w 0x27fe0fb87229227 0x1b3c38e8a130bd6 0xc122f5c0630d36 0x94572471d8556)) (q (w 0x11dc1c383809427 0x11dc1af4a6388ea 0xaf256fc49b093a 0x1adc393827113fe) (w 0x18c43c58a7093ff 0x27fc16282cb129e 0x9c45a9872b004a 0x85c2f586b70e4e)))) (q (q (q (w 0x18e031869b0d9e 0x194a10bc3bf0935 0xf9444145eb967a 0x1a6e1d6852e8ca7) (w 0x8962d182c90449 0x2e23c5c3b7130d 0x944e7488380b6 0x135c1de852e929f)) (q (w 0xa9e15388dc877b 0x126246ec2c90581 0x285c24e498786be 0xed41af49cf8936) (w 0x45e08b80b693ff 0x1e8e3d1887b0ea1 0x2b863ae850f0e2d 0x2142572c2a30c4d))) (q (q (w 0xc3c1fd4ae78a22 0x24c4984b238616 0x22462af889096c7 0x2dfe10a820d12e1) (w 0x40a5c0c5170e15 0x141438a4b8580d2 0x13543604b878a1e 0xd5401b4b898d7a)) (q (w 0x17a41cc85f486ab 0x145438849299252 0x2e362c987349717 0x156e2af855b0d79) (w 0x26c62c789b11715 0x29f64708a7d0c09 0x251e47089470c11 0xfc459e80eb0bfd))))) (q (q (q (q (w 0x183428786169717 0x2c660058b18971f 0x22c248ac5151229 0x142c38a48b18e92) (w 0x19143604b918a2e 0x1b8c03885e69727 0x18ec1688766972b 0x2e660968644972f)) (q (w 0x220a5cdc4d50ae1 0xbc05a426184c2 0x2e761cb80bc9107 0x2d06003800d1681) (w 0x55a5cfc05d02ad 0x1d7a5d0c47101b6 0xa3c43b48e591ca 0x1296252893e851f))) (q (q (w 0x19ca43bca290e71 0x6842ed493f81ee 0xfb40914ba38332 0x13e438a4ba587ca) (w 0x1dd40ab4ba78e26 0x2b96572863e9753 0x1c825d5c0db0251 0x173a2adc55b10fa)) (q (w 0x1c860058007001a 0x171a43ec1351371 0x26e60058007001a 0x175a5d6c1990c5d) (w 0x8544854baf826a 0x84c0ab4bb18a56 0x20e42c74bb385ae 0x2ede0c0862a976b)))) (q (q (q (w 0x14aa5dcc4c50b7d 0x81458c4bbb842a 0x342ac85c2840b 0x2ef655080070016) (w 0x2efe33085590c91 0x2f062ac85550d79 0x2ca65e08b290d85 0x176a5e1c1810c51)) (q (w 0x1d9a5e2c1810316 0x19922cfc59f0b2a 0x6f413648db91b6 0x240c2ee426d8372) (w 0xe642684903978a 0x2f260c089a6978f 0xb025e5c17d0c65 0x67c3774bcd8596))) (q (q (w 0x61c3044bcf8c32 0x67c2ff4bd1831a 0x6042fe4bd3831a 0x64c3104bd5830e) (w 0x26e25eacbd50bfe 0x108c38c49b98e8a 0x17bc5a04bd78c1a 0x17f40ce85da97b3)) (q (w 0x99c4dc4b35966a 0x98c46a4bdb84ba 0x62c0ce85fe97bb 0x17740c385d897bf) (w 0x64c3174bdf97be 0xfb40704be18c1a 0xc02070c15502b6 0xb4c4584be384ba)))))) (q (q (q (q (q (w 0x2f9e0958a1e97cb 0xafa5f4c2dd0609 0xb545f142bf85aa 0x2fae1e7840c97c7) (w 0x1182189c2d50625 0xe142304bed8276 0x2fc625c852e97df 0x2fae19884b117d5)) (q (w 0x2fce36f81f70ec1 0x278c5058b6b0fe9 0xcc42588a9d079e 0x2faa4f1c4ed095e) (w 0x41c3b14b6b895e 0x2fd625484ba97d7 0x2c125fbc3310819 0x1e4a582c00b000e))) (q (q (w 0x13644854bf98662 0x2ff60db826517f7 0x2f142f78ac11681 0x12942904b418316) (w 0x152c29a44a58a16 0x185a29ac7630eb6 0x18d43904bc58a22 0x285650a87228e43)) (q (w 0x1b3a5ffc1351045 0xc1a20cc6070832 0xe25ddc25f1776 0xe605a80b9069e) (w 0x17da600c2d51095 0x4c5aa4b27964e 0x2bce04a8af296ab 0x132a3b8c21b0ee1)))) (q (q (q (w 0x98c5ed44cb81f2 0xb0e01282c297b7 0x2d7a4b6c31912d9 0x11f45e44b5f88fe) (w 0x2d262af8b4888fb 0x2c32443c1b9110d 0xb845a74b0d855e 0x2a3618c8a8c969f)) (q (w 0x24523f8c5530fe1 0x166c2b1491585da 0x88628b82209793 0x21ca111c0250445) (w 0x153c29a48738906 0x12962c884a48a6b 0x2d2252dc31914b5 0x945964b4985de))) (q (q (w 0x300e1a58a8c965b 0x88a3c0c0250f01 0x1f543294223963a 0x301617888728ca7) (w 0x1d4a1e4c3170791 0x2c6229ac7650a6a 0x8fc57e4c078416 0x302e0388b5e9813)) (q (w 0x1122606c8f50fd5 0xf14607c49d1412 0xf742304c1192b2 0x126260ac4991827) (w 0x176a460c4751182 0x26a42ff4c178306 0x197c0bd863a9353 0x306e1698b309833))))) (q (q (q (q (w 0xc0260ec99f0939 0x5ec60b4c1f85a6 0x10e452c4c179352 0xe745af4c218932) (w 0x12744a089aa96bf 0x1b3c20b86d09283 0x1d4c28987149847 0x14343aa47738ee6)) (q (w 0x14343ac4c258eba 0x144c3854c278ec2 0x2f2c32a4c298e62 0x4a25e5c9030bda) (w 0x1caa51ec49d147a 0x205a615c73b082e 0x78c466481785aa 0x18dc2868638985b))) (q (q (w 0x30c660c8618985f 0x17e2619c17b0c65 0xc8c51b4c358306 0xb541258302946f) (w 0x2dac0f189e2986f 0x18f24f1ca9d0a7e 0xc825b5c61b02f6 0x30e6235846d12da)) (q (w 0x177261dc50f0e21 0x305c4d48621031e 0x305e61186dc9353 0x882611c2510611) (w 0xc8c345422180e2 0x30f613183008d17 0x30fe11982090071 0x31065e88bd30c99)))) (q (q (q (w 0x14ca621c19d0bcd 0x1b6a299c9050342 0x310c30449058592 0x311606a81209887) (w 0x18825dbcbb70c99 0x2ede5db8199031a 0x1946371818d0ca1 0x311e375818d0cb5)) (q (w 0x22f609288bd0241 0x31263f4818d0b69 0x1bb2033c3a300cd 0x2aa2625c6eb0a1a) (w 0x14342eb4aa980f2 0x30ec3a84c4d8b6e 0x313e479838c9877 0x1c4a2bbc4690aed))) (q (q (w 0x30ee61d850d0a26 0x314632d850d0cb9 0x314e0d0819f0bb1 0x173a061c0c30245) (w 0x65c2f34c558332 0x1ba262bcba30c56 0x2dba62cc659031a 0x24e40304b6f8762)) (q (w 0x316e1ae835e9273 0x1c3a049c0931575 0x1c4262ec6590906 0x1c5232dc65b0906) (w 0x183262fc65f0906 0x274a630c5ff0906 0x25432b49d3827e 0x1994241871a98c7)))))))) (q (q (q (q (q (q (q (w 0x22d440a800a98cb 0x1d3c1fb874c902b 0x319e3a287490e86 0x13e42bf8aff0ae5) (w 0x120c38b4c698e9e 0x1974241871298d7 0x31ae635866098db 0x1e162bf8aff0f09)) (q (w 0x2842637c49900c1 0x11fc38c4c71889e 0x300c1e247298e52 0xc8263ac49d18e7) (w 0x114c1088a2b0952 0x14a2515c46d08d6 0x18263bc4a90956 0xf344174c798936))) (q (q (w 0xf3e5fa83ce905f 0xa2c0fa81ad0a7d 0x70c3c6428b8662 0x113c20243fd87fa) (w 0x2fd61e883868f1b 0x12043254c7b9416 0x4fc50046cf8d9e 0x1ad2406c80d07b2)) (q (w 0x3182241c6490906 0x1712500c53d11de 0x21a22e2c0090192 0x1044216842f1402) (w 0x1842c2857f0932 0x319463584831012 0x280614d8b2c8907 0x1d12630c0e71659)))) (q (q (q (w 0x18263ec73f0f0a 0x1e143a64c7f870e 0x278c63f873f0e8a 0x10440e1842d084a) (w 0xfca3c2c061075a 0x198c2ff8271054a 0x267c32486611172 0x215436784811316)) (q (w 0x31e41d0878500c6 0x18424c848300c2 0x192424086b687e7 0x14f424086608907) (w 0x9a240c80715f6 0x17aa367c6990546 0xfdc62f45eb9716 0xfcc231806112da))) (q (q (w 0x8423c2cc6518da 0x11b462e88111422 0x317c417806107e6 0x319429e846307ee) (w 0x1e14636865b07e6 0x11b462e846b0642 0x31c232dc06107e6 0x196c43488e309b6)) (q (w 0x2044235832118d6 0xfcc030846d18ba 0x1e1663b8aea8cb7 0x1d0a403ca2b00c1) (w 0xc9c28f482f98d2 0x319c408451f8642 0x10b41f9846d08c6 0xfcc030878500c2))))) (q (q (q (q (w 0x1d14256882e8f0b 0x118c403851f105f 0x196c3c2846b08da 0x1e3228fc06107e6) (w 0x11b41908343092a 0x1841f9865b88d6 0x1fca3c2c51f18ba 0xeb424a8463105e)) (q (w 0xfcc3c2878d80c2 0x23bc263451f8a3e 0x16142bf8411133e 0x11b442a8483098f) (w 0x120e28f806107e6 0x20241f98855126d 0x120424180610a3e 0x114c1a644818a3e))) (q (q (w 0x238c26d8a8509ca 0xc84240886b06be 0xfcc42a846b08da 0xd3628f80611012) (w 0x1aba1f9c4c700c1 0x120636385e30a82 0x28ea241c1950bb1 0x147e1a684c781fe)) (q (w 0x1ad23c2c133137d 0xd6c33c480795da 0x114622881728cf3 0x1c6a404c069163d) (w 0x25cc24d482f88fe 0x1832434c96910ab 0x66c2ed441b8836 0x11541c8486b8322)))) (q (q (q (w 0x17f2471c34d02ea 0x66c30c44838906 0x257c24d49378bea 0x1d22508cb1500c2) (w 0x31dc3a2874307ee 0x126c3a784630e9a 0x23e2508ca1100c2 0x6c42764a2b81ee)) (q (w 0x1fdc0d687f7034e 0x184215849c8fef 0x20bc3954a3b9422 0x18c423f862e905f) (w 0x1c9c23f87168c63 0xc541f9880695db 0x25dc576853d0632 0x1ca45088061162a))) (q (q (w 0x125a1f9ca3b105e 0xd14589444d889a 0x126c1f98a11162a 0x11541c743f380c2) (w 0x1adc23f86b4900f 0x183423f860e8d6f 0x6ec15b88809423 0x135453c4a3b8382)) (q (w 0x12f40ee8a6e95f7 0x21a20eecb2109aa 0xfcc24e843d085a 0x29cc4f6486980c2) (w 0x12a44718453012a 0xd344b984a70376 0x127421e842d0936 0xfce43483f300c2)))))) (q (q (q (q (q (w 0x114e030842f0931 0x13542a382b70ae1 0x27ba434c9f713e6 0x12b41ef83eb1416) (w 0x4140bb48e3885a 0x25cc52e49ed92c2 0x27be1f980610772 0x118c2378a4b0c75)) (q (w 0x4dc0ad4b1380c2 0x24dc4cb82c5172e 0x1094408893506ee 0x152c5898c6f085e) (w 0x27bc36087650546 0xfcc1a680610b1a 0x11bc52586348a97 0x1b4a49bc06108c6))) (q (q (w 0x114c309819b054e 0xefc57f85ef126e 0x1842a5874d0e8a 0x27bc3b342a787e6) (w 0x1012153c2a70e9e 0x196c030454b8686 0x4fc2e3465b87e6 0xff41e78461066e)) (q (w 0x25dc21287910a6a 0x1b64138865b18de 0xfcc4f786c10ec6 0x1841a681c306b6) (w 0x1cfc48e86d28a6b 0x1aec25481bb14e6 0x1f5412c882100e2 0x17bc18c857f063a)))) (q (q (q (w 0x1d141f98061077e 0x70c29a870f0e86 0x1b6a153c2a7004e 0x1df430d45358a82) (w 0x1df430e45418bee 0x1c3e53e87f90bf2 0x109449a85418a82 0x114c24c8a7d0822)) (q (w 0xa9c1f980610cb6 0x1fe609f85c28efb 0xf3c1fe833708c2 0x186c15287b50eaa) (w 0x70c28c86c30ed2 0x1e44208897708a6 0x196c637842507e6 0xf3e030834d06b6))) (q (q (w 0x158c14d8a610611 0xfcc1cb85850afe 0x1afc477861687fb 0x16142bf853d07fa) (w 0x3fc51781768b0b 0x118409f85d30f6b 0x5ca2e9c34d06b6 0x174c410c45d07fe)) (q (w 0x10943c883cf0b0a 0x196c63784530822 0xd34030877d004e 0x1f9a1e7c2a707e6) (w 0xd6c230813f0f6a 0x10943c88821069a 0x1841e7865b18de 0x22aa1e7c3f3069a))))) (q (q (q (q (w 0x114e1848307112a 0xd34356851f0cf1 0xf3c18c831d078a 0xa9e1f982a70a32) (w 0xc761f987f300c1 0x1841d088111271 0x13221e7c2a707e6 0x2540ba817701fe)) (q (w 0x1cfc25084b30d42 0x1d0c3a288b1153a 0x6fc254874d0d76 0xf3c0e084a70376) (w 0xd3403082a7075a 0x300c4b942a787e6 0x10b425683f3079f 0xa9c216849900c2))) (q (q (w 0xfdc57642a780c2 0x25a4417880f12fe 0x118c15389790e52 0xfde030846b07e6) (w 0x1a62259c7450641 0x1d2436987ef0536 0x1d3c31a8b0b004e 0x1c7c3a686bb0e86)) (q (w 0x118c15387f30382 0xeb41d384b308de 0xdcc030846b07ee 0x1a6436643f787e6) (w 0x2844152806308fe 0x1adc4178499133e 0x18457683b30e52 0xa9c1fb83f312d2)))) (q (q (q (w 0xff436786cc8967 0x18c208853d08fe 0x1adc030849915da 0x1ca41fb82a712f2) (w 0x20bc15384b312fe 0xa9430c44b3854e 0x1d8c36c899f0d32 0x1b043a283a11272)) (q (w 0x210c1f98061075a 0x1d94153872506fe 0x1841f984b3075a 0x12cc1d785408a3f) (w 0xa8c28f83f300c2 0x29cc1378b3a8a83 0x12a463e880d09da 0xa9c4cf81bb037e))) (q (q (w 0xe9c1d783ad0742 0x10440e183f30966 0xfdc03084990872 0xbcc2a0834d11b2) (w 0xfdc03084990822 0xe2419a89ec89db 0x226c07587550682 0xd342c6875d0c36)) (q (w 0x12cc15383f3072e 0x1b5a19ac1c30a3e 0xcd429e869907fa 0xcd615380630a3e) (w 0x185c30d853d07f9 0xcd628f8335054a 0x267c3a18aff07f9 0xe842768027066a))))))) (q (q (q (q (q (q (w 0x104428f83f30966 0xcd61fb80610932 0x267c38783fd004d 0x1aec35f86c3160e) (w 0x12cc1d783a1066a 0x1264208851f07e6 0xaea19ac3f700c2 0xc2435583fd923e)) (q (w 0x134411c823f1002 0x1da44cf870f004e 0xcd43a6875f0bf2 0x12cc1d783a1072e) (w 0x1264208851f07e6 0x2cb219ac3f700c2 0x187c15284ed81d6 0x1b1c3b586df133e))) (q (q (w 0x126419a874f0eda 0xe841fb82a700c6 0xcd61f980610966 0x66c24c89ff12f5) (w 0x25cc15082c915b2 0x1adc508882f0d9a 0x28ec153806308fe 0x18419a8c0305e6)) (q (w 0xc7441643f787e6 0xbcc19a8a3b07ee 0x1d143f9882c863b 0xfcc03083ad066a) (w 0x18c4463897e87ef 0x118c235846f101e 0x25a44bc806107e6 0x81c3eb44b3854e)))) (q (q (q (w 0xc1c4be8a791636 0x131440088d50612 0x148428e8239047e 0xd341cb85890afe) (w 0xcd421b893512f6 0xa9c03083f312d2 0x10dc52c897f0386 0x25a403083350932)) (q (w 0x10dc52c8ba7054e 0x20bc36684b30932 0x18c23f833512d2 0x18418e8027054e) (w 0x12ce3c683f288ff 0x147619a8a3f00c1 0x1a8416e80951369 0x70411c823f060e))) (q (q (w 0x17bc3a784d1037e 0x12cc24c851d0e86 0x9c23f83af07ee 0xfcc1cb834d063a) (w 0x1f3c013431d80c2 0x203c1a7897f1616 0x25a441786310642 0x250c15383f312f2)) (q (w 0x1264237846b08c6 0x18418e83350882 0xcd422084990966 0x19d2013c061063a) (w 0x1861dc83b312e6 0x48c093827f01c5 0xc764358482854f 0xcd630381910c51))))) (q (q (q (q (w 0x28a21a6c5530d7d 0x9c2c743f3804e 0x11fe4a386b087ef 0x120e2cc85910ecd) (w 0x12ce5c385090eb5 0x147635789150da9 0x147e00f801b0819 0x14862c885930ec9)) (q (w 0x15060c4817f0bb5 0x1ae22bfc0271769 0x2cfc32a458590ee 0x2cc22c4cbdf0c22) (w 0x1944385458d9682 0x1ccc0c686ec8b1f 0x1b8c0d085e88ba7 0x6842f946318e16))) (q (q (w 0x196e01287ba8ca3 0x1c722e9c5d30cb9 0x5ec326467985a6 0x17f234cc62b0c12) (w 0x9c5a346a1830a 0x1bb40cf86168d57 0x1236013848c8d6f 0xd021a6c34d0ebd)) (q (w 0x1f7453646cf854a 0x194632887328e1f 0x314c308819b0bd9 0x1df65b8852c8e53) (w 0x1bb23c6c26511a9 0x2dda3c8c6e30a1e 0x144c37547b5804e 0x29442f147bb8dc6)))) (q (q (q (w 0x200459847cf958e 0x1f7601389928faf 0x1fbe5c384b30e25 0x175a406c3bb0939) (w 0x157435f482180ee 0x165c377482d8ea2 0x201446a482f8b26 0x120c3b648058562)) (q (w 0x1a860bf86a08907 0x308a421c25111a9 0x1574363486b855e 0x1e7e197879e90ef) (w 0x195235bc6b70e65 0x2edc373863302fe 0x1c2c28787329137 0x596013816491df))) (q (q (w 0x267248ec25b0779 0x1e46244937804e 0x1ca462186e69273 0x25a65d686e2928f) (w 0x21043b6859d0de9 0x17fc0c886208b3b 0x281a34cc6990d42 0x148424146a187be)) (q (w 0x13e42c985728907 0x21060db8bfa8ae7 0x2a9a2c2c0270b09 0x9c0b34979839e) (w 0xcdc0e784c282cf 0x123e013848e866f 0x130e41788930de9 0xf7e1ef83e513d1)))))) (q (q (q (q (q (w 0x1cea417c0271361 0x552449c59f171a 0x9c597497b8222 0x18840ca85dc92fb) (w 0x25a64b4870a92ff 0x264e31d81990e69 0x267639c818d0cc5 0x26c635c818d0c91)) (q (w 0x25fa401c8031015 0x1ecc38c45418a82 0x154c2ac87688f67 0x1b0c2a686c492ff) (w 0x143c3af49ef92fe 0x143c3b049ff8e32 0x9c0b44a078e36 0xfd601383f482d3))) (q (q (w 0x5aa248c0270921 0x9c3ce416b804e 0x122e013848a8f3b 0xfea1fcc02707f1) (w 0x9c1c143fb804e 0x1e1e01387868707 0x26424c2c0271309 0x9c4d34991804e)) (q (w 0x28460138a24934f 0x288216fc02705bd 0x9c3cc4a21804e 0x253e013894e8f33) (w 0x2ba205fc027017d 0x9c4284a25804e 0x286e0138a1a90a3 0x27923d6c0270f59)))) (q (q (q (w 0x9c5b349e5804e 0x284e0138a129453 0x2b9a506c0271419 0x9c5914a3f804e) (w 0x26ee01389ba9497 0x27223c4c0270f11 0x14341fb4027804e 0x29862ca876a9393)) (q (w 0x2a9e24d874912e5 0x10f45424ad9875a 0x2a144b94ad995b2 0x2ba63a489ce95cf) (w 0x1e3460086791161 0x29b4520880e95db 0x74a520c3b90e92 0x249400ec22f003a))) (q (q (w 0x2bfe0db8b7f040e 0x2c1e45888ab0885 0x2c1a271c4e30d3d 0x1bc42718a4115fe) (w 0x203c21b876b0b2e 0x110a34fc74915d2 0xc9425a44438556 0x1b0c24c86a10e4e)) (q (w 0x1a7c354852b098a 0xee456c87170afa 0x22c45bf8755042a 0x203c21b84e30886) (w 0x165c378874915d2 0x110c458825f0ed6 0x2ba4407843709c6 0x1dac2cb86f10e92))))) (q (q (q (q (w 0x14ae0968166896b 0x138c221884b1161 0x12d43a4880f086e 0x2ba43b585970de2) (w 0x11043538498886f 0x17ac32444b58566 0x165c37244e3967a 0x31dc62d45eb8e56)) (q (w 0x10ee21683ad0876 0x1c7c30985d50d75 0x1a7e2c0857b101e 0x1a863ac85970dd5) (w 0x1a9e3a785970dd1 0x17ea372c32307f1 0x2e542cb871b00e2 0x1c6c2cb86e28e3f))) (q (q (w 0x138c1e683fa8e9f 0x165e2cb87609097 0x10b414d82710d3d 0x31dc44086d31542) (w 0x7040df831f095a 0xc7e21b84b50f1a 0xee41d98973130d 0xc7e18f84b5939e)) (q (w 0x126234fc973092d 0xaac47449cf92e6 0x1c241194a418562 0x164c3474709845e) (w 0xac41558ad99372 0x2bfe53a828a95d3 0x29d40e181f50a7d 0x2c1e198874906ba)))) (q (q (q (w 0x2c1a3c3c0e70f0d 0x2ca45a9897f06c6 0x2c2e28f828a960f 0xe943b1879d0bed) (w 0x29d439b8c4f0c36 0x10442168427086a 0x1fd4198897f0e92 0x1e765a98b29160e)) (q (w 0x2314589c1c30f6d 0x255c3ce851f1616 0x2ca45a98331160e 0x8f453f86f08f3b) (w 0xa145de4b078472 0x2c565be863c9617 0xa3e11e828f0b41 0xe5c1cc849d0e6d))) (q (q (w 0x160c2bd85228b43 0x1c5c2d08b070a47 0x1d8c54384c50f3a 0x2d4c21a82b31736) (w 0x2c2a583c97f1652 0x2d4453f83050496 0x10d4159856d1652 0x2c1c05f897f16a6)) (q (w 0x1daa583c5870e92 0x58c4d34b0b88d2 0x161c2bd863d10ca 0x2c1c37881638db6) (w 0x28de51b838290cb 0x1b6a591c5871375 0x14d43784b2f8ffa 0x2cbc3784535960e))))))))) (q (q (q (q (q (q (q (q (w 0x2bc405f4b2f960e 0x14d42fb8b2f047a 0x3e458386f10b0e 0xa041f0453596a6) (w 0x1d8c597c9f71736 0x10d459484d30a6a 0x8c229ac97f16a6 0x33c10385c3008e)) (q (w 0x2d2118c15702be 0x31c08d85c300f2 0x8c4231848e9677 0x91c2fb805b1676) (w 0x15a44c182fd0472 0x2d4c21a857b10ca 0x1bc414780bf0732 0x161c3ce8717160e))) (q (q (w 0x25fc15a8bbd0536 0x10d459787630e92 0x2efc4bf8b2916a6 0x28e2118c3e10a6a) (w 0x2ef401b85c3049a 0x15bc0f780c71306 0xf841188127024a 0x103419688a50e92)) (q (w 0x2cbc3b1828f017e 0x2ca45a984350812 0x2efc58386f112fe 0x161c3ce87170a6a) (w 0x494143856c818f 0x2d4c21a80c7055a 0x15ec17c40c792fe 0x1bc414d89050b0e)))) (q (q (q (w 0x2c8c2fb4231960e 0x2efc072815500aa 0x170c3ce87170a6a 0x2d4c06380fb01ea) (w 0xad602a8156850f 0x15bc26d803714d2 0x170c3a48287050a 0x2ca406380fb01ea)) (q (w 0x8c457180d90372 0x2f9c4bf8b53086a 0x39429a8bbf0b0e 0x22ec38b4287818e) (w 0x2e6c5f543e18f3a 0x8c43ce87171652 0x15be4bf8b53086a 0x2d412682531779))) (q (q (w 0x15403c8157021e 0x17dc12387c480f3 0x15bc231813b00f2 0x24141f0863d050e) (w 0x2e6c3b1828f017e 0x3d407d85c30462 0x161c2bd8749018e 0x10d43ce87171652)) (q (w 0x2c1c378897f16a6 0x58a03cc535177e 0x126424e8c0314da 0x14d45df80790e6e) (w 0x25fc5a984350e92 0x1e63b58b070de2 0x5cc06780470b85 0x7e407c84d302ee))))) (q (q (q (q (w 0x25fc5a984351652 0x1cdc58a85f6818f 0x2efc0c6818902fe 0x2c1c3788079018e) (w 0x26ec2fb40798e92 0x8c62378498818f 0x2d4c4bf8287885a 0x1e430d818502c6)) (q (w 0x1c5c2c3887282c7 0x186c0c280e70f3a 0x70c434428f80f2 0x14bc1ba8a750642) (w 0x135448e825b12e2 0xbcc5a9897f0e92 0x2efc14780bf00f2 0xbf2147cb290b0e))) (q (q (w 0xf860c285870af6 0x123a29ac65b0db5 0x1dac2bd82cd08ca 0x9141cc857b169e) (w 0x1d8c1f08685030a 0x186c15081630e6e 0x1c0c3ce871700f2 0x58c39b84210e8e)) (q (w 0xe6424880790c36 0x1c5c2bd828f0ec6 0x1e430d81850f3a 0x58e5df81630e6e) (w 0x31a122c281056d 0x1c5c2c3818502c6 0x186c5df80e70f3a 0x60c0b440c780f2)))) (q (q (q (w 0x161c147c06f02c7 0x186c073879d0e2e 0x2d5c59042b780f2 0x110c5de8b7f0386) (w 0xef41db832114ea 0xadc2fb826714ae 0x25fc3a484d50f1a 0xf0215bcb2916a6)) (q (w 0xadc3ce8749139e 0xb365df80c70de2 0x2fc45089790071 0x1d62fb806900ea) (w 0x1d40c3858702d1 0xb341da83770e6e 0x1e7438b85871806 0x2efc03c861b01ce))) (q (q (w 0x2ca44bf8b510bee 0x299a03ac0c70de2 0xc02166c9ab1592 0xaac221856d151e) (w 0x1d241668a31177a 0x2ca44bf8b5100f2 0x15c42628522859b 0x8e412e8bbd0556)) (q (w 0x25fc5a88749059a 0xadc3b185a11652 0x1bc42fb879d0e2e 0x1d65df80c700ea) (w 0x10b439b81871295 0x25fc2bd80750822 0x186c3ce871716a6 0x1bc415b876300f2)))))) (q (q (q (q (q (w 0x161c1478bbf018e 0x2efc073879d0e2e 0x14d203ac0790c36 0x1e430d857b0542) (w 0x3fc07e85c2818f 0x1fe2147c86f02ee 0x5dc0ba80ff01fa 0xb364a18c74856f)) (q (w 0x118458583ff0e6e 0x170c09f804b02e6 0xed615b835b08c6 0x104421689850e6d) (w 0x1e7404e83b50a3e 0x1d415b897f0a32 0x1f42e143b596a6 0xed42fb83b78d5a))) (q (q (w 0x1d45a9835b056e 0x1e740838716856f 0xf3c24c4107856e 0x1cdc15bc42d093a) (w 0x25fc5a98749020e 0x4dc1ad80e0820f 0x2ef416a8307041e 0x1e45948749110e)) (q (w 0x41c31e867916a6 0x1daa070c97f00ea 0x31e07086f1018e 0x64439b82870c79) (w 0x1d2415b40e1833e 0x2ef2083c97f16a6 0x18f433c8bdd1586 0x1cdc0ce81930bee)))) (q (q (q (w 0x31c07086f1020e 0x1e430d897f0e92 0x2dfc5ae40c796a6 0x14bc3d8890b0786) (w 0x70c5908a4f04b2 0x2ca45a9878d09aa 0x25fc06387630f3a 0x14d43b540e1890a)) (q (w 0x1bc40cf82a10af6 0x1e603c861b01c2 0x1cdc2168a8314b9 0x2ca4063876300f2) (w 0x1e63a4897f16a6 0x31e1d388e3070d 0x18f2070c06902d1 0x1ff43b5410788de))) (q (q (w 0xade03d8392850f 0x8da1dac6530939 0x2c413742e985d2 0xf061cb8490877b) (w 0x170a03cc0790d85 0x23241e7c1730266 0x142c1fb43e190fa 0x6841f085f68843)) (q (w 0x67c30d81990c7a 0xfda1f0c18d0cc2 0x145c1fb452380f2 0x170a2b7c7170a6b) (w 0xf8407980f711ea 0x198430d863d0bee 0x6340cf81990342 0x2454443875487c3))))) (q (q (q (q (w 0xc1411c820d1162 0x1da41598a7f0cf2 0x239c361807912fa 0x1aa438b861b0a2e) (w 0x1a4044808b033a 0x1bc447a886f0bee 0x3cc2e1458787c2 0x24b445845a181ee)) (q (w 0x196e16a82d30292 0x6742fb83b71369 0x1a162c385a10c36 0x1e4381c7dd0ed5) (w 0x1aa428b82ed0e8f 0x5d454c87170106 0x17dc34280c90d86 0x161c2d0861b033a))) (q (q (w 0x99c4e88a6a8b0f 0x17dc35685a08d0b 0x18f40c981970c36 0x98c45845878b0e) (w 0x36405a8be30f3b 0x22c23d8c10f0222 0x98c09487c58552 0x2d40af877504ba)) (q (w 0x1f763a487b1016e 0x15223fcc47b0e2d 0x4a413a828907ce 0x98c45882a91516) (w 0x50c02e805b0cb6 0xabc3e248658c7a 0x16c43283010f8b 0x6c00a865b0fba)))) (q (q (q (w 0x1bc4064813b0b86 0x5631e85f70c36 0x16c32dc7c50611 0xa2406582748fbb) (w 0x2b8c0ac83e50a92 0x22c406c82d31516 0x1f143ee8263015e 0x32e31e805b00ba)) (q (w 0xb4c45882631105 0x32c3d8815505aa 0x1dd409440cb8c7a 0x36434b454982ae) (w 0x196c05282631162 0xb544bd8be28cb7 0x54065865b00b6 0x60430d85f70c7a))) (q (q (w 0x161c33081870316 0x1fe200ac3e10de2 0x1e2c1908763074a 0x49c05e80250696) (w 0x22c4131802f0db6 0x1e43a480db01b2 0x2f92065cac30f8a 0x32c0908155005e)) (q (w 0x22c2065cac30f8a 0x3640a683a5987a 0x307c45845878f8a 0x161c090802f015e) (w 0x18f456187c50196 0x19840c581810bee 0x541f086f102e6 0xbc56088b08197))))))) (q (q (q (q (q (q (w 0xe922c3c7c50242 0x1f142c3814501b2 0x48c3ba80bc828b 0x161e034816a874b) (w 0x17dc31e8ac30289 0xf84378818b0302 0xeda0a2c0cb002a 0x18f40cb85f7027a)) (q (w 0x5143308177026e 0x5da065c0150196 0x5160b98133076e 0x64c33085f70c7a) (w 0x32c30d8187033a 0x1e741844015802a 0x552065cac3158a 0x2f21f0c0a505fe))) (q (q (w 0x196e1df821702a6 0x196c3b186ab0db5 0x2004458876b03d6 0x30428b83e1060e) (w 0x2141db86a90e2e 0x2b0c03c816d0106 0x16641fb40cb8196 0x51406589b482db)) (q (w 0x32e00a87370cc2 0x1aa20a2c0b102bd 0x194c24d41eb8842 0xf8613383bf076f) (w 0x1cda0b5c12b02d5 0x148a32dc0150c8e 0xbac3b487630b32 0xd7c1d787170a12)))) (q (q (q (w 0x5439b8a2716f6 0xf8432387630e92 0x1cdc3a480cb16f6 0x940f540cb802a) (w 0x24f416988b483d7 0x5dc1f48105166e 0x2541d0838712c2 0x22c2082c8170eea)) (q (w 0xf8640b86791086 0x4161a581051821 0x23c1bb87850b85 0xa3c40884250112) (w 0x5439b83e1020a 0x32c2fb81830cc2 0x196c3ba85190c36 0x4dc4df41058e92))) (q (q (w 0x1cdc408842506ee 0x186c0c18661002a 0x17dc3a4865b0eea 0x4dc566428f8196) (w 0x11241f0c3e9136e 0x198400a873712b2 0x1d243ba861b0306 0x32c2fb865b0696)) (q (w 0x2c7c3ae428f851e 0x1cdc4c58b270db6 0x8fc3a4865b002a 0x32c2fb81050d52) (w 0x25641f04105851e 0x2bb43a48a5d14b2 0x5439b81050ec6 0x32c2fb81830cc2))))) (q (q (q (q (w 0x99432940cb8c36 0xa3e03c856e820b 0x5439b846f0195 0x5423787368197) (w 0x5439b80cb0932 0xf8601286da8197 0x1c5c28484498a46 0x15be2c9876a8a47)) (q (w 0x1d545fc866b0fed 0x1e43a483e10f12 0xdec22d465b8a32 0x282432d835f06da) (w 0x16c455c896102ee 0x15bc2918085075e 0x198400a87370e92 0x18f40c785f716d6))) (q (q (w 0x25021bdc61b0196 0x127408288b10426 0xefc10b8a511002 0x17dc1bd876304ce) (w 0x186c065863d031e 0x2a9a065c0150e6e 0x32c00a873714b6 0x49407b8a3c820b)) (q (w 0xebe0448aaa86f7 0x1cdc3a480610209 0x1da2030c0cb002a 0x1843b182b302da) (w 0x41606588d100f2 0x1c5c0b6c50907ed 0x1664468807908b7 0x1d8c06582b30ed2)))) (q (q (q (w 0x267c061452380c2 0x148c51583a10b86 0x11c065874916aa 0x5439b817702e6) (w 0x25d438b40c3836e 0x4142858509017e 0x12743e3849b0d2a 0x1d8c00a87370e92)) (q (w 0x30c06588d100c2 0x12640a381228187 0x51e268875c820b 0x142405f88331029) (w 0xfdc0db81bd0a16 0x1da42cc80c30b42 0x1e43a488d10566 0x25ac03087630196))) (q (q (w 0x1d7428283f68187 0x1664291c3e100f2 0x15be3b480610ec6 0x215c42780b306f5) (w 0x110424c849d161a 0xc1418480f30ade 0x1cdc06580c30f8a 0x2d5442b437b802a)) (q (w 0x15be24c849d161a 0xa0c09080130f1d 0x216c090465b9162 0x10e432d81b903ce) (w 0x5dc0b9856f087e 0x1f14184830506f6 0x32c00a87370186 0x126c1d0828e8187)))))) (q (q (q (q (q (w 0x18f42cc8151051f 0x4840be876905e2 0x17dc220899f0d52 0x98c586825103ce) (w 0x1843b180cb0e92 0xc1418480c30cc2 0x7aa178c0150e6e 0x1dac0be85931142)) (q (w 0xb4c0f5c6db0c7a 0xc1410682f11162 0x1d8c17980790612 0xbc6061866100c2) (w 0x172c2fb817d0c79 0x267c3e282ff04ba 0x47400a87370e92 0xe9448d437b8196))) (q (q (w 0xb5431e817d0bee 0x47c1bd83070426 0x5439b8749023a 0xbc43e280c30cc2) (w 0x16c422d437b8196 0xb5431e817d0bee 0x41a1d0c66100f2 0xc1c12e85f702fa)) (q (w 0x16641bd84990742 0x234415987c50ed2 0x32c00a873705e2 0x30c33080610ec6) (w 0x18f40b5815485e3 0x1aa42fb817d00da 0xbfc125825d041e 0x234407280c30cc2)))) (q (q (q (w 0x32c17881110f8a 0x17dc2c380b480db 0x1b6c31e812d02fa 0x1b4183821305aa) (w 0x32c46887c5022a 0xbc407280c30cc2 0xbcc03c81ea80db 0x30c33080610ec6)) (q (w 0xa3a061c06d0612 0x164c4cf86a908ee 0x1dac0128b0d04a2 0x30c56086db1162) (w 0x1b41848305041a 0x32c00a87370e92 0x2032030c0610ec6 0x654083406d887e))) (q (q (w 0x18437880150e6e 0x32e35680c38bee 0x32c2d0883f0b85 0x2c52065c0c31192) (w 0x1bc4065866102fe 0x1cdc3a480c300c2 0x2447540c3802a 0x1cdc3a4891a8197)) (q (w 0x29220b5c0c3002a 0x18f40c4866106ee 0x267c0b585f7032a 0x1cdc06184990e92) (w 0x126c03086f1002a 0x4dc06180150e6e 0x62433081950c7a 0x184378816b0bee))))) (q (q (q (q (w 0x32449e85c28187 0x6143308af116ca 0x30c30d819b0bee 0x5ae03086f10472) (w 0xefc10b86530e1d 0x5ac354823d0ec6 0x5439b87490472 0x64431e819b0bee)) (q (w 0x18437880c30c36 0xa842ef876a82d7 0x186c0b586db0d86 0x5ae03086f10186) (w 0x30c30d8191020d 0x5439b80610de2 0x15409a8156820f 0x24d41f4816b03d7))) (q (q (w 0x18f45bd81070936 0x66c0c886610bee 0x1bc4061861b030a 0x1d2400a873700c2) (w 0x18606485c2802b 0x1982061cc2507ed 0x60c30441078f72 0xe44033805282d7)) (q (w 0x8f619183fa80cf 0x2f2147c3971449 0x1672178c20d0426 0x126c3f186a7142e) (w 0x1a9c2ce835f0766 0x24ea17fc7e30986 0xbfc1d686a71342 0x25ca1bdc7e30986)))) (q (q (q (w 0x1a9c49d837b09c2 0xbfc3f1859d0986 0xe862cb86ec86f7 0x17ac4d084c5140a) (w 0x2a0c350837b0e9e 0x1f8c21b86a7092e 0x10fe2ce84c305fe 0x116e005800715e9)) (q (w 0xc8c19289630d41 0x1d3c2f5859d0986 0x70c1c1832586f6 0xefc38f874f0afa) (w 0xe5c1bd87e30986 0x1404555456f887e 0xe0c034845b049e 0xe5c3a7857d123e))) (q (q (w 0x70c2b780bf064a 0x15a42a3858106f6 0x10fc407859d05fe 0x270c3f186a70986) (w 0x1284192857d0af6 0xee40e18a450d42 0x10dc1d0837b087e 0x27ec3f1859d0986)) (q (w 0xc9452286a10942 0xdec17f857d0af6 0x10dc0e1843f0772 0xe843f1859d0986) (w 0x297454183de864b 0x2a1435383ad101e 0x167417f87e3064a 0xbfc542869f0986)))))))) (q (q (q (q (q (q (q (w 0x1f8c261859d0d4e 0x26241038b1885ff 0x2242192c56d04fa 0x29f423f437b84e2) (w 0xb1e16388968707 0x2cb21d0c9350935 0xe0c59643df8542 0x88e111851c887f)) (q (w 0x1cca23fc08b16d9 0x61447844a18a1a 0xce41a184ba8987 0x14062c9871a8687) (w 0xfda28ec3b10a59 0xeec4b9456f8f4a 0x1fc01480ba8b0f 0x167623b8b9e8b2f))) (q (q (w 0x177e52d8a6d1841 0x2ec0a1801b0245 0x2ea22f5c029017a 0xfb407140a7814e) (w 0x1c8c2af86be81c7 0x15a412285708bef 0x7600e8232848b 0xe441c9835d15ad)) (q (w 0x141450645698f2a 0x14bc1c484be8ae3 0xa8c4cb465b846a 0x1a8631283928d2f) (w 0x1e5a353c51107ed 0x94357471f8a2a 0x104c20a85c88e9f 0xc140f282048827)))) (q (q (q (w 0x16540134415860e 0x1b123c2c6c70eab 0xd1434a478f90f2 0x1e5e1c88393068b) (w 0xe4c24d83450939 0x10f424143458722 0x12743a2879d92e6 0x25ac17f47b18936)) (q (w 0x1cd41cb87b08f73 0x1f1621e849c8f63 0x1f1e36e82a30d91 0x16c448d806d12bd) (w 0x198400a81028fbb 0x2f4437347e38d86 0x149c02882328fef 0x22433b8a9d12ae))) (q (q (w 0x13be27782bc8cef 0x1c9a3fcc5590f69 0x1d2407280f1096e 0x213e57083f69067) (w 0x16443b184370ed1 0xbbc3ef485b8b26 0x2f401f806485df 0x137c1ab40658176)) (q (w 0x2196150891689bf 0x484092835312dd 0x194e3ba865290d3 0x184432a81850fed) (w 0x1e2441cc4110e7 0x261a471c3f70aae 0x243a475ca6d144e 0xb8e17f83f705c6))))) (q (q (q (q (w 0x1cd2482cc590e5d 0x1f5248bc92915a6 0x15341fb492984b2 0x1e262a78788925b) (w 0x19b24a5c2570611 0x5dc09f813d0046 0x14e404a80250fa2 0x134436f49598fbe)) (q (w 0x19b422f894892bf 0xda4012836308bf 0x25743e84369812a 0xda61b48949812a) (w 0x14411a802508bd 0x252404a83690466 0x1a4c5ac87df12b2 0xda63a7802505da))) (q (q (w 0x1f4222fcaf90a71 0xda2349c2570196 0xda61fb82eb85d6 0x1f7e1ca836b0725) (w 0x1a3a280c5010e29 0x1daa4accaf70b22 0x164438c485b90b6 0xcae040832a92bb)) (q (w 0x214a4b0c4ab180d 0xabc18042b7856e 0x5f42f3485384c6 0x15062a0862b0c9a) (w 0x23244b1c6ad0bad 0xdfc259496f91b2 0x1d62ac80748967 0x1f1218fc31f05fd)))) (q (q (q (w 0x2ba417f47c5874e 0xebe0fd83ae92f7 0x14aa176c2ed0e3d 0x1534467452b804a) (w 0x1e7e18a879e8e3f 0x194a3c3c1850f0d 0x31dc4d046538faa 0x229e25688a6919f)) (q (w 0x25f22e2c0cd0b89 0x6940d745518aa2 0x6be2ab83f8834b 0x13ba15bc003056d) (w 0x166c01344ef8afa 0x166e0db8c3e804f 0xbea2bfc2ff0afd 0x120a17dc2f305fe))) (q (q (w 0xc643cf497b92f6 0x1e262cc87888633 0x166a192c4ad0649 0x243c2bf459b849a) (w 0xabc15480068aff 0x25f626a890a8f3f 0x1ae2486c90d0c91 0x7d24bfc6c10ba2)) (q (w 0x1494198800317f2 0x17e20fac7b70a7e 0xc1a292c5fb0b22 0x1b7a4c2c24b124a) (w 0x18ea4c3c6dd0b22 0x2d7a4c4c6410b26 0x17ec395875900e2 0x302c3a940718b26)))))) (q (q (q (q (q (w 0x1c42fa87b10e4a 0x1cae5bf897c80e3 0x18423d8c2590611 0x5624becbd51866) (w 0x235462049a19766 0x26ac46a88729357 0x21de43b875890e7 0x1bca46ac15b1135)) (q (w 0x2434331499d933a 0x1f1e3e386ae921b 0x1b0437782a30ec9 0x1abc2ae86d49357) (w 0x270e07a8c448dab 0x1b7a4e8c0f501a1 0xb46431862905a2 0x1624431cac11795))) (q (q (w 0x4fc09e87e893f7 0x281409f84c0940b 0x282604a817502ee 0x283637785070dd5) (w 0x1a961f287750d49 0x18cc37381950bd9 0x80c0d24a2598ae 0xf65a582bd007a)) (q (w 0x69648d806d12e5 0x80e56f83bb11d5 0x16c448d806d0d29 0x1b442a42bd935e) (w 0x2b744088b7890ab 0x10ec34f48eb944e 0x13543528a828d3f 0x1b6428286d6944f)))) (q (q (q (w 0x49c13f81229463 0x17cc0be86389493 0x98c019806494af 0x1ac40c485e28067) (w 0x98e2878b1680cb 0x296632f817f0c75 0x1fd41c9804b0515 0x6842fc428b8b66)) (q (w 0xdd44cd45b38e72 0x664304437592e2 0x18ca533c5fd0c22 0x8545984a7d8322) (w 0x3ec3f44a8384fa 0x29b424d4a8b81ea 0x234c0798a90954f 0x2a465788b6516b6))) (q (q (w 0x1eaa555c79107ed 0xd52564ca25136a 0x62432f41ef83de 0x19221aac6ef0bea) (w 0x177c0b5406580ca 0x177a0b5c6e90bce 0x6140c485d90bde 0x105c147416b82d6)) (q (w 0x24c6047893095a7 0x2b5e03e80f702e1 0x2b8e09b8b4d1369 0x1f22574c5050dd9) (w 0x139e27384eb06a2 0xb5a275c41707e9 0x6c46542f185e2 0x8641bc815a9197))))) (q (q (q (q (w 0x16543b0421980be 0xc5658a3886f3 0x7410381ff1216 0x2bb641e825914de) (w 0x1ba432c817f0c69 0x196603689ce82ff 0x78600b81e103a5 0x2642374c5050c71)) (q (w 0x1ba41fb49cf8a16 0x2bd631f854d0b32 0x8a624d82290931 0x146e2ca851b0af1) (w 0x1eba2bcc55900f1 0x1a82581cb051606 0xcc454e853f0a4e 0x271c0108a9a8d43))) (q (q (w 0xc8254dc53f0f6e 0x152c4f44b078fbe 0x2c2e25881f48a97 0x12c619884b1160d) (w 0x2c1e16982d50019 0x5d42dc808f0cd9 0x22de40b88b6962b 0x1c2233cc679135a)) (q (w 0xfda4d6c20716fe 0x141401285190a42 0x1692290c6dd0ebe 0x940b4816500d6) (w 0x29742818adc963f 0x141442d84489643 0x5b43b14b238ec6 0x1d1e1f0874682db)))) (q (q (q (w 0xc22381c7030e6d 0xd4c2f04b2783ce 0x1d521a9c121024a 0x263c1af45e1882e) (w 0x1c7420a4b3b8932 0x2c362208b0c8e3b 0x1a9e03c83e10d4d 0x296e52d89731841)) (q (w 0x1c0a353c85b0d4d 0x1e41f0875d0a22 0x1a9e354875d0d4e 0x1aa6530885b0e6d) (w 0x126a1dbc3b70f91 0x53c09443b5876a 0x14dc2d083ce829f 0x196a1e7c6a711a6))) (q (q (w 0x136626c81cd04aa 0x1d8a32dc2271215 0x141446584bf0a4e 0x1d740e18ae1184a) (w 0x1a9c49e80210046 0xe4425c89dc897f 0x1c0e0b486608973 0x1c0a224c6a90891)) (q (w 0x16861f080e50b42 0x1d8c26c824f1161 0x70c3ae8ae10a0a 0x12e41c944d98d4e) (w 0x11a439b83ad184a 0x1a9c04a863d0ed6 0x1c0e5f883928973 0x198242dc5050eb9))))))) (q (q (q (q (q (w 0xf84034809502ce 0x1e5c24e41678d4e 0x964591875c927b 0x1a9c16082c5060e) (w 0xd161d683449647 0x2c8c59fc8dd0de1 0xc1c12c816c9647 0x237437882c1058a)) (q (w 0x1a9c1f080790e2e 0x20cc0b2416d8d52 0x51a160c16707c2 0x9644508763073e) (w 0x2c8c39b86a70472 0x59c0b6414785e6 0x205c40088b082cf 0x1a9c0b38235039a))) (q (q (w 0x2f3431e4147828e 0x1e40614147828e 0x51c061c6a907c2 0x30b20a3c76b167e) (w 0x3c43614167836e 0x1da41568b9a82db 0x12142088a23082e 0x228603487e28e2f)) (q (w 0xe4a46ec4d516e9 0x170a591c2351306 0x2cfe3538b631266 0x1c9c38b84b91435) (w 0x8dc12c86a10de2 0x141404a84d90ec6 0x70c3ae8ae1184a 0x5063a386a70282)))) (q (q (q (w 0x96436188f10de1 0x1a9c3ae85050ec6 0x8e43a38a61002a 0x18f41e784b98c36) (w 0x540a381f30282 0x1c5c1b1845e8283 0x1e42e186770e4e 0x1d8c61284d90386)) (q (w 0x12fc072875d0a0a 0x5040958ae1106e 0xf3e3a386a70db6 0x20dc1e780f30971) (w 0x4ac3a386a715c2 0x1f420a0c6db0282 0x7cc00a81470256 0x14ba1e7c6a7104a))) (q (q (w 0xf3c36d445f9646 0x5063a38ae10282 0x23402889570211 0x5521e7cb630012) (w 0x7fc06a82070412 0x4b431e83cf0b86 0x198400a86db028e 0x2b846128b630282)) (q (w 0x12e60f987470d4e 0x29a426b83a90a61 0x81c105820902ba 0x1d8c06a874903fe) (w 0x2d8c2e1875d0a0a 0x1a9c3a38ae1184a 0x1b6c09681468413 0x198400a82090c7a))))) (q (q (q (q (w 0x2862104c1f30282 0x1c9c19188330e2e 0x268c25b83950d86 0x2451c808d00a2) (w 0x1e43a484b90412 0x2b840a086610d4e 0x1d742828763184a 0x1a2c39342098e8e)) (q (w 0x1441e784b7072a 0x1a9c03c8749011a 0x309457081410cc2 0x541e043a98e8e) (w 0x11e436143c194c2 0x186c57083930646 0x3a41e080e10e8e 0x121400a83e11446))) (q (q (w 0x3a630d81410cc2 0x2cfc36180e50d9d 0x1c9c19888590ed2 0x82430d83a901d2) (w 0x2b8461281c307c2 0x1d1c3ae85050ec6 0x41e0a0810681d3 0x266c26a83890975)) (q (w 0x168459f87268413 0x186c0a080150fc6 0x8cc03486c3020e 0x2b8461286a716d2) (w 0x1d1a074c0e90e8e 0xb043614107984a 0x4ac0a08661002a 0x1d1c570810701d2)))) (q (q (q (w 0x8e400a828681d3 0x1b6c35382590de2 0x3a43ae85050ec6 0x297439340e98e8e) (w 0x30e407487370e92 0x41e07487370e92 0x1124083885b0ec5 0x506329870e820f)) (q (w 0x1b0c17982ff169d 0x1d8c2ef863c850f 0x543a48523134e 0xb0630d80e90e6e) (w 0x41c36180f1050e 0x1dac16482f305fe 0x4ac0a342878db6 0x18200ac01502f2))) (q (w 0x540ba86a70196 0x19840f9822b0db6 0x5635381cf050e 0x1e400a8825109d) (w 0xbcc17f86a707c2 0xac2870cc2 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14499438098204019736582),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(10,1040428282153943105),(14,1035924683063902376),(18,516155),(19,4612231007314519523357),(25,524949448326762068645235622033),(28,53198934853679317580349574),(30,2150183024130998385228195511517224),(39,113812742332555),(43,7121222421509420777611),(49,1753174),(50,864777999537848353),(51,40047192331988312521137636160897663115),(54,123708548259985),(56,594280739987465425948097765423),(58,10604175415),(60,974962),(73,932341341274325127),(76,927837191354318991),(77,117658348617879),(83,564566249851293671611146838159),(95,11677450286),(97,1884274),(99,616566683526024983688425119951),(101,96768768565387),(105,64469342855604394662855955021918552082),(112,644048833722179606),(113,995394484165582994),(116,933985),(129,391843406298734606),(130,68010047157495888950247560),(131,15503081558),(134,4612122903329330561041),(139,65591900248762061748813964),(160,8892357587952934977693),(162,66498631664601462463430801),(165,118209916428351),(167,66801121355896757796577416),(177,2287535890473804767246),(178,279240771163602966),(179,128104917229737),(180,279240771163570190),(181,72846082531392026856136735),(182,62678001508375),(191,1031429878388588577),(210,125359426314385),(211,91819019944070),(212,94018043199622),(213,98416425255046),(214,124804368777350),(215,517962341498273814),(216,92918531571846),(217,95117554827398),(218,99515601338502),(225,227),(228,10847144907794660253702),(232,1040455772025503878),(233,126455112851590),(234,126455515504774),(237,1044962121035858055),(238,1121528813870399662),(240,15436406921),(245,8117283551094550700171),(247,128102769434758),(250,69823878815974173909311662),(252,1040450275608092807),(254,11678351531),(255,11544125578),(257,1121521666641600657),(258,1026919682966642856),(260,75264524642109966758838415),(264,132506722107596),(267,132506252443793),(268,61964385023750113577902234),(272,2914864813214439653393),(273,126447058804750),(274,37783101264002722010882080),(276,1026944424864243865),(278,4612122915973982560281),(280,15101264029),(286,896281202871910422),(289,123616834470152191827386402),(290,9187523502581048737944),(292,2271877479334687806636249575604240),(304,8892267487368790024334),(305,810742502201876559),(309,8855301948225745174700),(310,1080963428250927248),(313,1474739),(314,1466514),(323,127001243951135),(325,8523368657784785199302),(327,941318849084194848),(328,562982392370028573),(339,65289816381322892860866696),(346,8117274542246028517515),(347,7674777888649368551563),(350,8412728721338912678033),(351,7121240444704224657556),(352,4722879925664839041046),(353,32438948806682),(355,4243043903368260198426),(358,9187559536327480950928),(359,11476770954),(360,10469515325),(364,12886450332),(365,16644833409),(367,5050916748228279694518374927654944),(369,105561036013615),(370,4612122903329330626591),(371,1085481871218172070),(372,788221204926414987),(373,639039),(374,463901001410535466),(375,10603716663),(376,7674710329707558215816),(381,292768064666468384),(383,1572993),(393,8412584596254762442891),(396,118210990121095),(398,702645114417717281),(399,136905372737665),(402,1121530462130905259),(405,1085481323139833991),(410,702645109116059681),(411,1040455773166362759),(412,8560329705974331457736),(413,8486443636193032790150),(416,571996609764109536384279568406),(417,8560329705974331482318),(418,1085492869623046286),(419,1121514518809747640),(422,16643973226),(425,58337459887358199087628422),(426,8855301933380123099169),(428,9150454358653925695640),(429,14429708435),(431,1121521666642092236),(436,70376663924814),(442,1121528813870227632),(444,8657911905),(445,4243142982560129671199),(448,1121521666642018508),(449,136352327991353),(451,1026944424327389391),(464,1026944424864284817),(466,4624936612328326437093035213947016),(469,72543814313632103021019278),(471,1085463729074856075),(474,132506252345520),(475,1085491219214753968),(478,72543260780689007853240461),(483,1080987069898670224),(484,1008923428546789520),(489,11745353867),(495,4243043903368260165654),(496,933951),(505,576527280139386935),(506,531473140380483654),(507,70376663924798),(508,531473140380385302),(509,531472590289027094),(510,1116994424494481560),(519,8412710711340798935190),(521,123314123386405015691821122),(522,1026926830530494635),(524,963853889651286074),(525,7600743172038122463310),(528,576525631073271855),(539,1121528813466951794),(541,9187564042676491460815),(543,74960485050441682538389526),(545,1121515068766822581),(548,933998),(549,14563532854),(550,1013428677575835851),(552,121510196142230),(553,1116998822272401560),(557,8412526041763293757582),(559,8892267506061763010702),(562,123315045737123898500644930),(573,531486884946894910),(574,436881601528569878),(575,114363102126219),(576,648580473110839328),(577,16644964481),(579,118208171581587),(581,576514084792107088),(582,576514084792107040),(583,576514084792041504),(584,576514084523606048),(585,4612231017210392829981),(592,123152752238688),(593,67707778714526292569571424),(594,20771641885501191638727450233615540258),(598,16711983320),(600,69823399137573463825432678),(601,16107036751),(602,136905372762337),(603,8523422700980246069390),(608,788212957448323207),(609,4722659247085215539225),(611,118208171483271),(612,1035924131965681798),(613,968361341193633816),(614,8412683685342639022215),(615,4612231017210728374301),(616,563012083009585200),(617,972895731106177177),(623,69823436013043914066174088),(625,117658348617751),(627,9150634525732053311656),(628,1080992019110232232),(629,4464643543925894299718),(630,4243142982560129671193),(631,37783212007540648862769202),(632,4058765635257266298927),(633,96218408771726),(634,8412692696942356586638),(637,716158662817660982),(638,8855306451275415355536),(639,1085481873164337325),(640,131955220815950),(641,1085492869623161041),(653,37783101327070711194812465),(654,1085497266461343889),(655,118761685377159),(656,1116961435118649457),(658,136349106577424),(661,265729972281516046),(665,58034896418080613427060769),(666,576525628791570479),(667,96217939026059),(668,932356186829086879),(671,1040455773166624934),(672,864778000343892001),(676,4624906904185382819165433150668936),(677,8486475169637500330190),(680,544996034561630270),(685,15436791927),(692,8523422699330978586766),(695,1117010363922890814),(696,563014832191529022),(697,563013732679901276),(699,4612208489314839396381),(700,974903),(703,136352327647296),(706,9150593937252595531838),(707,1026944424931369105),(708,1008893188151312417),(710,4543737650481146651058823999266847),(711,8265069192108837552161),(715,7674638264415126954119),(717,6457139632106493821062),(718,8301958157414907936913),(719,16107184225),(722,117570471193471488694116358),(723,8486466158039661658246),(724,14315123789751604543522),(725,14942159955973048975366),(726,15089733908562725388294),(727,1121523315305160857),(728,123709555335313),(729,9150593946049359388705),(730,711649014735487006),(731,1035908187906162790),(732,96217939001483),(735,4612194984016132972623),(736,1121523315976560841),(738,990905181410615443),(739,1080944184179867760),(740,15052993570294320398402),(741,1013422628717961364),(742,136904298659993),(743,702641815480746012),(744,508960090113040416),(745,1008911880251326497),(746,35666521691354353029759001),(747,80273610948714),(751,1085492869622636697),(752,4612231007314452414493),(757,534852967607865303783185719431),(763,14362271850),(768,684627416971264024),(785,544971292731129894),(786,11879637135),(792,8265069192107898028065),(801,6161743979463571816470),(802,391843406298734618),(803,15101198493),(808,1008885488482263073),(811,788210208669253766),(812,1026944424595366033),(813,8892375574860365389991),(819,833234654902837280),(821,117657945956491),(822,80273610948666),(823,1085491219147604166),(825,927821796849270862),(826,1026944424864219289),(828,75264155684692350341455930),(830,1035951066040369199),(832,517946946456313898),(833,391845605254864921),(834,72844901764127625510502540),(835,396364600662482975),(839,98967590600828),(841,7637821337461775802507),(842,1026942225639629000),(843,4464404833902378016800),(844,864778000343957537),(845,1085495068646301872),(846,132505044328590),(847,616566985831280376637992591560),(849,8117531279314249793682),(850,8892375604000712237256),(851,1425522),(852,1056882),(853,563014832191553595),(854,10671497355),(859,1008911879848673313),(871,571996609764109536384212213782),(874,15436013626),(882,896281202939060246),(884,85769491177500),(897,72846303964405995347959950),(900,1049465168827113642),(910,1121521664494370987),(911,563016481592983602),(912,810742502202245148),(916,1008889889078911009),(917,1121528813870096560),(918,8523422700980582056135),(935,516150),(938,563003285641101341),(951,8264925050529462878257),(952,1080969473349263407),(953,131956832059503),(954,125359158403281),(955,113813011112078),(956,33248374904215516744073233),(957,131956831797359),(958,72846488431801645016768544),(959,1008893738108371040),(960,436884901942657053),(961,1026940026482163865),(962,436897545990701085),(963,292764214429425678),(964,66528037625918),(965,1085492868750647441),(966,136905372475561),(967,9150148073741452017718),(968,113262583472192),(969,8412692695292820635790),(970,1026937277300465809),(971,8412710712440176369806),(972,5050916748227246654317405447618592),(973,4353949547791886106646),(974,8855464099805516210305),(975,8412584594056007590023),(976,532543),(977,16108011631),(978,16644751479),(979,16644882551),(980,13825335343),(981,1008911880251637793),(982,1425454),(983,1121528813870399654),(984,132504104665263),(985,136353267228750),(986,70376663924795),(987,8523413693780991524998),(988,12349448321),(989,1035941176878686272),(990,6161892629037869097010),(991,1085497268139466959),(992,596756620066319953411897024646),(993,1121523864993988761),(994,136904298848457),(995,136352327221305),(996,132506252411087),(997,118208171548814),(998,118208171557017),(999,8892199930625599651856),(1000,113811198828698),(1001,1121528813669064924),(1002,16175112368),(1003,8265010636518528974944),(1004,8412728729037776216221),(1005,132504104665257),(1006,1026944423991386257),(1007,113813212414094),(1008,1026944424595808413),(1010,86322065752122),(1011,80273610948732),(1012,864771402066083904),(1013,1008886590141939808),(1014,103915929870492),(1015,16107815023),(1016,4464503913093844484121),(1017,1026944424931369167),(1018,1040449725382910154),(1019,8265006119717513207839),(1020,576523981604479031),(1021,9187505493132221030607),(1022,562985691509030944),(1023,716158662683549838),(1024,12953493680),(1025,74962256122560483270262928),(1026,136903694753961),(1027,8154397743114857177230),(1028,644073574545883183),(1029,1116998823077904536),(1030,123709555286161),(1031,1085492869623087313),(1032,1026944424662982860),(1033,80273610948662),(1034,68915892971990466314748043),(1035,106114617548957),(1036,4243021385370123362333),(1037,1117015867252219958),(1038,1121530462063755417),(1039,1117015865775882297),(1040,5866722220709424185450),(1041,113810125045899),(1042,932341891634380959),(1043,123709622001783),(1044,1080977170870689822),(1045,87421510426771),(1046,15436013674),(1047,8486430085806295597103),(1048,136904768684244),(1050,788217356300238987),(1051,932341340804694166),(1052,136352327721024),(1053,136354475204704),(1054,1085473625686343855),(1055,10671538323),(1056,132506654736553),(1057,136902151102633),(1058,4612230989720387510304),(1059,1117015863091470423),(1060,1085494517078286505),(1061,64685316587034078205370438),(1062,131951596937240),(1063,927811899902279742),(1064,576523981604708414),(1065,869298093518168209),(1066,1026944424058495121),(1067,8154433764214355206280),(1070,131951999442974),(1071,1035941174596984862),(1072,113260301770782),(1073,67706967156870089911959585),(1074,4353724365611158724633),(1075,927847088032440384),(1076,68916926097749931902288020),(1077,106114617516185),(1078,1035947225669755014),(1079,87421711663243),(1080,927828394320977935),(1081,75263897205082141758783521),(1082,923324245609709708),(1083,15436054647),(1084,563016481593065532),(1085,16107036775),(1086,716158662482206859),(1087,1040455772629491847),(1088,16711983288),(1089,1008911880251703329),(1090,16107552879),(1091,136904701386921),(1092,123156980162656),(1093,1080987070167130256),(1094,927828395126538267),(1095,1080950782457413659),(1096,391843957598208031),(1097,16107962497),(1098,136351858401432),(1099,517946946456313882),(1100,1085469226834428073),(1101,1008911880251736097),(1102,972895731307823254),(1103,136352328261805),(1104,86871016095831),(1105,544999333096251417),(1106,1040450275608019079),(1107,136904768725208),(1108,65289669010057027776749704),(1109,103916265373852),(1110,79172958330896),(1111,15906472108),(1112,98967590600818),(1113,35667554709024130031992854),(1114,8412584591307564245134),(1115,7121253956603356618810),(1116,1116979576859156510),(1117,4612194978516896579613),(1118,55616786497414924738887814),(1119,1116998267818156087),(1120,1013427026764472460),(1121,98967590600767),(1122,932356186829086859),(1123,4612194984015327354909),(1124,87421443252359),(1125,114363102060679),(1126,96768768704678),(1127,132506722214096),(1128,1253439),(1129,96217938993287),(1130,554663635604325655665584472097),(1131,11879669898),(1132,10671562899),(1133,1008893188419584033),(1134,1121528813869990059),(1135,6161743979463638966294),(1136,1116976274834137143),(1137,70376126865470),(1138,136351119769643),(1139,1425471),(1140,8412526042313250930856),(1141,1026944424528289937),(1142,563012083009781840),(1143,123159127646304),(1144,4722659247085215547417),(1145,1085492868750647503),(1146,87421711687819),(1147,1294399),(1148,113810125013127),(1149,810742502202261534),(1150,72846488503903778604712080),(1151,864790096045736000),(1152,8892118868581959295122),(1153,711654512695975969),(1154,1031447472856350753),(1155,96216797241383),(1156,517946396499173414),(1157,132506721845420),(1158,1116998271307816990),(1159,12885426239),(1160,815247750492995727),(1161,4612203964823819755546),(1162,463901001410535438),(1163,1080987069696835665),(1164,4464643520833666670617),(1165,1026944424863801489),(1166,1085494517279613073),(1167,12416573609),(1168,5571448169104933314598),(1169,7969898747490334834823),(1170,103915594293390),(1171,96218677321870),(1172,132506520658095),(1173,87421577379898),(1174,576527280475324478),(1175,7969961829221736317074),(1176,1040428282691182727),(1177,1040449725315334291),(1178,1026944424327389329),(1179,265729972281491478),(1180,3894655970672827581642032573849633),(1181,1085491220020134095),(1182,8412728729037709107342),(1183,62265546463902608049389646),(1184,68009751991583457846370444),(1185,15101264077),(1186,8412728729038312677529),(1187,1008911879848984609),(1188,113811198828691),(1189,106115221545105),(1190,8412728726839155613899),(1191,576523981604839483),(1192,1572927),(1193,96217066496063),(1194,4722875449006535335984),(1195,1040449725315760270),(1196,1116991675178483841),(1197,7969898747490334834833),(1198,1117005965943611470),(1199,508965587134136368),(1200,130304208887976),(1201,716152614832619626),(1202,136904768495797),(1203,7084252354570109820987),(1204,8265069192108703334433),(1205,12953518253),(1206,132506655137993),(1207,87421443252330),(1208,1121528814205984944),(1209,125359426871496),(1210,936862535503962271),(1211,15101296841),(1212,1040428282691068039),(1213,131953811882113),(1214,8264852999535111446559),(1215,8855446010080929431584),(1216,8892357587952868196564),(1217,15637995687),(1218,106114617548942),(1219,16644055098),(1220,131951865372700),(1221,9187505493132019638479),(1222,4611978784842115702810),(1223,123709823754385),(1224,563016481593212990),(1225,8855446047466539458593),(1226,127007620407462),(1227,4464404833902378024992),(1228,131957033476281),(1229,1121528813870252208),(1230,9150593972440189042721),(1231,1026944424662892697),(1232,8117432182527241699476),(1233,69823878608786598065922194),(1234,2914864804417272758289),(1235,265729972281516054),(1236,711654513233231905),(1237,1117024661869035577),(1238,75264524651096822968082605),(1239,1013423729169260689),(1240,1008893182312103969),(1241,900821639964467334),(1242,10671595662),(1243,990879339733221515),(1244,1080962878159519856),(1245,2914864804417272725521),(1246,106114684657821),(1247,66498742214450520209424524),(1248,106115221495953),(1249,7932928700348475007112),(1250,87421241901195),(1251,95668787273871),(1252,576525630670954558),(1253,1085463728604979342),(1254,6789090952341408063623),(1255,4612231017211802140719),(1256,64987511238522682488291475),(1257,113810125013131),(1258,113810125013137),(1259,936862535235526815),(1260,118761685926023),(1261,118761685573767),(1262,132506722107595),(1263,8412692694193309008011),(1264,4722911482202070376473),(1265,9150666051479267893455),(1266,265742616665235481),(1267,91819892498566),(1268,8486475169637500305608),(1269,9187564043225576104141),(1270,963857741633405062),(1271,2031735),(1272,1121520017039089872),(1273,1121523315976634537),(1274,74962256293718159898493070),(1275,1121530463808970968),(1276,4612194960923368480800),(1277,8265010639266368323617),(1278,1013425378637856907),(1279,136353267253359),(1280,833229156942012438),(1281,9187564041576107335884),(1282,864778550032515136),(1283,13825441903),(1284,932350687727312960),(1285,1040450275608510671),(1286,1080990367291924544),(1287,116009685147786),(1288,576521231281930295),(1289,576525630670594095),(1290,1008923974476578905),(1291,1121521666642125017),(1292,4353868498943659786262),(1294,7084252339176946802713),(1295,3578947591070816616470),(1296,563003285104230429),(1298,1008911880117420065),(1299,9187564043226448634056),(1300,563014832191529019),(1301,113810125037703),(1302,1035945575462789271),(1303,118211594018951),(1304,16107036730),(1305,1040449725382910157),(1306,15435948090),(1307,65289926854581615318982670),(1308,96768768655499),(1309,136904567160984),(1310,557138306461838821665126088838),(1311,4722884455656503885871),(1312,75264044855604722401665196),(1313,7121294485151041167390),(1314,75264524642109967228846280),(1315,13825335350),(1316,972877035583225992),(1317,64877025058838),(1318,8597155617034575487126),(1319,1085494518957662409),(1320,132504104698001),(1321,1121523315976626377),(1322,132506990485680),(1323,702640713820807199),(1324,8855148809891133005857),(1325,132506453811353),(1326,1085492869623152855),(1327,128104850071694),(1329,9187505493132288057501),(1330,136353335009399),(1331,8265006121922442043416),(1332,125359158263965),(1333,132504104665233),(1334,1026944424931295389),(1335,136905372336297),(1336,10671595670),(1337,1044962122310992040),(1338,1121521666105204940),(1339,91819892392071),(1340,8560329705974532849870),(1341,1121521666105114777),(1342,8264843959344669401113),(1343,136902151110809),(1344,136902151209113),(1345,8744765601171123798112),(1346,136905372664009),(1347,1121523865061171353),(1348,9150301215920327696438),(1349,7932964726946336424000),(1350,136903694885065),(1351,16443408573),(1352,1085463728135282833),(1353,1085473625149415478),(1354,9187564045974489211056),(1355,869290946491195534),(1356,113810125045905),(1357,69823878815974173573497000),(1358,1044962122311327951),(1359,113810125070481),(1360,98967590600758),(1361,134704403062968),(1362,74961702841851407526166680),(1363,1026944424058880157),(1364,1085463728873414795),(1365,7600923319873453948990),(1366,1080977166776803382),(1367,87421443268750),(1368,87421443227783),(1369,16107036726),(1370,1035924132972314758),(1371,132506252443855),(1372,123709823770769),(1373,96218408665226),(1374,106114684625049),(1375,106114214731921),(1376,106115020071065),(1377,106114483200145),(1378,106115221594269),(1379,869298643206905910),(1380,1008911879312097313),(1381,128108541042822),(1382,66498447057536491931697290),(1383,1121530463808970936),(1384,869293696008462390),(1385,941318849084186656),(1386,869296444452053046),(1387,716157013416091783),(1388,1080962878159519873),(1389,8412728728488557338831),(1390,1026944424528707788),(1391,1121521666642018461),(1392,13825359983),(1393,10671595655),(1394,1116978473857392668),(1395,9187564041576979865816),(1396,105560700477504),(1397,1026944424931434711),(1398,9187564042674343706799),(1399,716156463526002742),(1400,96217938968721),(1401,932341339932188702),(1402,9150287685331309805596),(1403,1116991675178483832),(1404,7342335619424651501590),(1405,75264524642109967430238414),(1406,4612194984014454849553),(1407,616563963442885807079188152454),(1408,1116991675178483829),(1409,75264524642111064458494120),(1410,1026919682631073959),(1411,8412584596254762442899),(1412,1121502422705234089),(1413,69823804979456633566773350),(1414,1121520015226773657),(1415,810742502202212376),(1416,10201063448),(1417,1040449725315530886),(1418,788217356300206138),(1419,98967590600810),(1420,1026919682631098536),(1421,927840490828922958),(1422,15435948079),(1423,963137300016918435932225585169),(1424,1085492869623111884),(1426,4243215040154167599151),(1427,106115221495945),(1428,1884279),(1429,963853886832238615),(1430,517946396499173398),(1431,1121528813870317779),(1432,1008905284121591904),(1433,47153494062834282639663137),(1434,702645114417979425),(1435,66498447197157976588845200),(1436,792729753228525706),(1437,1121521666642116753),(1438,117657944973335),(1440,477896845173195353846318374943),(1441,1035926881885814886),(1442,1085495067438088337),(1444,391843957598109727),(1448,1121523315305357481),(1450,114910240563337),(1451,106115489980561),(1453,1085463728873529489),(1454,106115489964177),(1456,87421711753363),(1457,1040445325188653191),(1458,96217939001489),(1460,932341891634380939),(1463,132505043869835),(1465,562985691509096480),(1469,1026944424595398801),(1470,1026944420635943057),(1471,1121528813870096557),(1472,1008919573678522415),(1473,995364244709793852),(1474,644062579161038879),(1476,1121524407836917814),(1479,113259899117592),(1480,131955220668463),(1481,8854941606369753817114),(1484,3209999211442194341917),(1485,1121528813870317752),(1486,792713258406576209),(1488,959353042628714636),(1489,702640713217089569),(1490,995412625906122888),(1493,7969952807728763314312),(1495,5866771765803084726378),(1496,132506721951920),(1499,864778000343506977),(1500,8596745750431660777551),(1501,132506721984685),(1504,15436013683),(1505,702614872076328991),(1506,83570333179928),(1507,4612194984015663063088),(1508,4464643554371925901368),(1509,1008893188419747873),(1511,8855301930079440609313),(1513,711652310518341665),(1514,711654513232846881),(1515,9150512885652569923662),(1516,810742502202146832),(1517,869293696008462448),(1518,136902151053457),(1520,7600761203479598972961),(1521,869295894763380881),(1524,869295895233265820),(1526,990907380299702411),(1527,8117513263266808783002),(1529,8321884203),(1530,8412728725739375567055),(1531,1040450275608486038),(1534,132506654875817),(1535,113810125070475),(1536,132504104575133),(1537,16711819465),(1538,355810211233259542),(1540,4612194984014454841361),(1542,67705712670180088998838368),(1543,9150598488137800417432),(1545,990911229328965786),(1546,1013430876733259930),(1547,1117015867252219962),(1548,8855148809891132743705),(1549,67706967192906584519057504),(1550,1026944424058912921),(1555,15436054639),(1556,1035951073422860384),(1557,1008923972597653593),(1559,126454307086364),(1560,8855148809893817745441),(1562,9150233644879191466009),(1563,869295894897729693),(1564,1085494519091962077),(1565,15436726383),(1568,864778000075071521),(1571,8486367051903113371681),(1572,58034269170230913495998497),(1573,126456723005504),(1574,1035908187906162799),(1575,8892357580805170086086),(1576,126454441304094),(1578,47153494035810483368894497),(1584,4243016880121228550169),(1585,7637740263871517638790),(1593,9187559527530716823696),(1597,69823878811471124239098063)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2394832 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5411a8095109d 0xbfc35383e100f2 0x56143866105e6 0x8bc51c820703fd) (w 0x1a9c00a86f1060e 0x2094354884e80c3 0x1840e688b1040e 0xf8403c83071002)) (q (w 0x18600a86f10d4e 0x714184829b1691 0x1b0c08380610cc2 0x8d200ac0150de2) (w 0x18408380151142 0x141422440158d4e 0x5435382590ec6 0x2541a240618eba))) (q (q (w 0xfdc2828ae10ec6 0x1cdc1f080790e92 0xbfc3ae86a701d2 0x130c160407980c2) (w 0x1bc417f82390db6 0x41c00a816d00c2 0x30c36180790cc2 0x18628882e2802b)) (q (w 0x187428689910c3d 0xbac21680150c2a 0xe1c4088a330c2e 0x1e621286130c1a) (w 0x30e29e85910ac1 0xfda074c92d0029 0x185c28781079622 0x153400a407980f2)))) (q (q (q (w 0x1e6216861d00f2 0x187403c85910c3d 0x15342b84079885a 0x41e2cc8106828f) (w 0x9645d883591215 0x16444e4861682db 0x185430e854f0c3e 0x152a0bcc607004a)) (q (w 0x184c4f8898107a2 0x184c573817900f2 0x1a7a143c17900f2 0x5e414383ad150a) (w 0xa2a0bcc0790c26 0x125a143c3ad0662 0x1e40bc86131872 0x2c0c1d7892e8517))) (q (q (w 0x27dc4f9828114e6 0x3a2160c4d51736 0x187430686170a1e 0x17144ec86010582) (w 0x25cc20482870766 0x203c1e881c30772 0x184c03c81790516 0x1804160861d0b22)) (q (w 0xa1c30f81c30b8a 0x10241dc89730766 0xa2c40783d113b2 0x2c440bc80790c26) (w 0xa1e2ac83f682f3 0x5ca145c5050c2d 0x28dc4dd42c18996 0x1e424c406f80de))))) (q (q (q (q (w 0xd161b98c7285c7 0xb8c1a2880d12e5 0x12740bc80790c26 0x1e424e42e380f2) (w 0xd64063849886b3 0x1e4309817905c6 0x1e43098c7a818f 0x18742a9810685c7)) (q (w 0x18342848605018e 0x41e0bc861905c6 0x1854283894f0029 0x18642cc8607020e) (w 0x1274063861d02f2 0x2f14301407980f2 0x3242608600818f 0x14dc5b2808302ee))) (q (q (w 0x4cc0d440c7818e 0x121c3004107826a 0x238a0bcc8f5098e 0x183c58880c70b46) (w 0x299c3088bd30e52 0x2f4c533817905e6 0x31e30882f30e52 0xc24400891f11d1)) (q (w 0x185c509860304ae 0x165456180750c0e 0x184430981790c3e 0x1d606386090c0a) (w 0x187c00a8595050d 0x16e430686030a2e 0x26d409b86010116 0x1d42c48ae306b6)))) (q (q (q (w 0x1d658886050c22 0x1ab4263835b0c01 0x184403a8bd5166a 0x18442ca861e80eb) (w 0x17e40c5873882f3 0xc7c39942878cc6 0x2fca171c75b06f2 0x86c17188e50b22)) (q (w 0xb8c2c9876085c7 0x1b442ca8bf285c7 0x25621acc2e303ee 0x14021bcc1c10376) (w 0x257438d43a98ff6 0xf3e25689728783 0xf862fd85930be9 0x112636385930d81))) (q (q (w 0x261c2c984b50db1 0xb8c0fb86d317e6 0x2cc42ca868e83ef 0x7de0fb835885c7) (w 0xd6633285930cbd 0x11e639885950eb1 0x12e635c85950d8d 0x12fe36385910d89)) (q (w 0xea2260c0e700f1 0x70c0ee44d98442 0x1b442ca86de8a0f 0x14be34080148a47) (w 0x148c16284b903ee 0x141c17684788a63 0xaac18182390436 0x7dc17f853105b6)))))) (q (q (q (q (q (w 0x2c9429142ed8972 0x11e412f83030536 0x70c3c681dd05c6 0xbfc16d84b90436) (w 0xbb600a82ed0a62 0x11e60fb852f097d 0x1a0425fc6bb0969 0xbb40fb8479086e)) (q (w 0x1b4c25a4437858a 0x10de1768437130e 0xbfa1dbc3ad076d 0xe4221bc437060e) (w 0x1cfc25a4479875a 0x86c17681c303ba 0x14bc0e384be8a5f 0x16042be821f05da))) (q (q (w 0x71e0fb84370472 0x87e3b085910ebd 0x8e42c0857d0ef1 0x10dc133852503ee) (w 0x1e5a25fc1c705fe 0xeb43e4849b1012 0x87c4c384bf0782 0x8e412f81c706f2)) (q (w 0x71e17f82ed086e 0x15b210fc42d0599 0x13f41428b3b142e 0x25ec56c8881060a) (w 0x201417f42cd85fe 0xbb424a84d885db 0xc240dd823915be 0x7dc10d858109fa)))) (q (q (q (w 0x71c241809d1126 0x88428042ed85fe 0x8e410788c1070e 0x6fc16a8adf060e) (w 0xbfc2c082ed12f6 0x71c449848303ee 0x70c19c807083ef 0x10b42b3898b0752)) (q (w 0x167c4bb84990936 0x6fc241809d1126 0x224a038c1c712f6 0x25ca110c1c70f3a) (w 0x224c110849d151a 0x71c4bd81bf0906 0x7dc5f4407180e2 0x1c427e81b90f72))) (q (q (w 0x71c17f809d0436 0x6ec0df8ad880e3 0x86c166409d8382 0x7de0e388930906) (w 0xacc10985871281 0x7dc3dc8b5d04ba 0xf8404e82ff1676 0x71c449848300e2)) (q (w 0xbfc03883e117ba 0x1b7a038c1c70906 0x1ee20e3c6d90b26 0xc220fbc9590576) (w 0x6fc1bc42139402 0xac415582e28443 0x130459542cd85fe 0x2fc3d8848285c7))))) (q (q (q (q (w 0xbb617f858100e2 0xbb40f68abd02d9 0x160403880bf04b2 0x7da0b6c48305fe) (w 0x2fc24182591002 0x5b417f858100e2 0x120c11082db14b6 0x7b617f8a7f02db)) (q (w 0x2a0414188d31479 0x224c1ac8ad90882 0x964128824b04ae 0x1c405f82b303da) (w 0x7b60b682ff0b02 0xc14142856d02d9 0x33423041f785fe 0x4f424d817306d6))) (q (q (w 0x2741af891112e6 0x2b644bd81f7087a 0x96444982510496 0xbfc2c08071017e) (w 0x8411b422182da 0x10b4110817713da 0xd6456c897b03ee 0x964128824b1126)) (q (w 0xbfc2c08071017e 0x2fa110c1ed02da 0xb6e2c080710466 0x1604224857b11bd) (w 0xc2414d80e5045e 0xbfc2c08071017e 0x23c04481b3107e 0xd64184897b05b6)))) (q (q (q (w 0xbfc2c08071017e 0x2dfc00e42db8442 0xc1c3c68a4105db 0x1f540b682ff0612) (w 0x1c405f82db0442 0xbb416642218b02 0x5b418483070f1a 0x1c405f82ff04b2)) (q (w 0xb6e0b6831f0b02 0x205c4c489e5038d 0xc2453f897b109a 0xbfc2c08071017e) (w 0xb6c224822102da 0x15ec3cd81c685db 0x11042168b3d0892 0x8840b682db1126))) (q (q (w 0x2a8a19cc1c5002a 0x25ec19c856d0886 0x94416d824b15b2 0x1c405f82ff05da) (w 0x2b1219cc16d0b02 0xb6c1258ad912f6 0x2fc17f82ed04a2 0x71a1afc58100e2)) (q (w 0xd7c4c4817d0a56 0xb6c176825707c2 0xce411b80690442 0x160403880bf05fe) (w 0x9440fb82048443 0x2fc103897b0612 0x88417f858100e2 0x27438e41f7813a))))))) (q (q (q (q (q (q (w 0xbfc0b681f70442 0xa6c596852283ef 0x20f4159817901ce 0x1c405f8221040e) (w 0xc7c25c82ff0b02 0x8160fb801502da 0x12e411081f30d01 0x54291816d063e)) (q (w 0x8141668303058a 0x1c405f82ff04b2 0x5b40fb831f0b02 0xb6e3408522840b) (w 0x8840f982c5002a 0x5b40fb831f0972 0x5e42bd85d485db 0x9c414d820503da))) (q (q (w 0xbb441e84b90a46 0x160403880bf05fe 0x5e60b681f7063e 0x103411a801f0675) (w 0x2cb414980e5038a 0x15ec138817900c6 0x2954296829b0972 0x258418f852312e2)) (q (w 0x9641108b090556 0x2fc0fb82ed107a 0x5b417f858100e2 0x2a5441e4179802a) (w 0x2fc17f82070416 0x8840b6858100e2 0xc2417f41ed82f2 0xc0c16282da83ef)))) (q (q (q (w 0x7b418f82cd0972 0x8840f9816d05fe 0x81c20a41ed802a 0x2740fb897b0556) (w 0x8840b682ff03da 0x235c1e9835883db 0xc1416989890d06 0x8841288b19038e)) (q (w 0x18c04e824b12f6 0x224c220884d085a 0x7b412c816d02f2 0xbfc2c08071017e) (w 0xfda04ec56f00e3 0x5e63d3816d80e2 0x1bd437681470ddd 0x1a6432c889a838f))) (q (q (w 0x21520f6c17f0a82 0x10e42a0817f126a 0x1a6444d817f83da 0x7de038853483db) (w 0x5843fb881712f9 0x82e0638608840b 0x23ea110c0711555 0x95c53f42cd9682)) (q (w 0xbb60388a1085b7 0xbfe2ee81850bb1 0xbfc0cd81890bfd 0x9c414e803c8313) (w 0x604510403d83b2 0xd8c5348bec83b3 0xc7e03887f885ff 0xda219cc0710f69))))) (q (q (q (q (w 0x1c4417433b80e2 0xd7e03883f286b3 0xbda17ec07105f9 0x1c424842f780e2) (w 0xdae038848c86d3 0x15921bcc0710ac5 0x1c42ba43a980e2 0xf86038848e8783)) (q (w 0xbe21f9c0710915 0x1c44f042f980e2 0x105603888f087ef 0x284a21bc07110a1) (w 0x1c451f443980e2 0x112603884c28887 0x238a241c07112a9 0x1c42c2448b80e2))) (q (q (w 0x10860388420891b 0x1cc2038c07101d1 0x15540b640e98942 0x240028afe891f) (w 0x2140998a248923 0x12da24ac17702e6 0x1cac41e44a1812a 0xb8448744b984b2)) (q (w 0x12fe0db889885c3 0x5b2260cb65043d 0x21dc0b644c38ab2 0x14065e0816c89b3) (w 0x30ea291c50f02d9 0x5b2292c7ef09aa 0x2824110452f92a2 0x2092110c57912a2)))) (q (q (q (w 0x2544ab8c6300a2 0x1b3428786d68a63 0x32c49088348a6b 0x156417082fd0472) (w 0x242419a454b838a 0x152c0bb853701f2 0x22417481c50112 0xcd64f7816c85d3)) (q (w 0x186428482f30a5d 0x183441a80f90542 0x3e417982e90542 0x22cc303452f906a) (w 0x156417080e501f2 0x12f415081c5138a 0x152e179808905d2 0x8dc29f804d0a5d))) (q (q (w 0x9c426a8299038a 0x180430380890a96 0x39419b82a10706 0x1e8417980f901fa) (w 0x2cb4336452f8ab2 0x39419b852f05d2 0x242a174c2f301fa 0xc12c8a391596)) (q (w 0x1ebc11388dc8a5f 0x153e32d84bc8a97 0x15862c58511017d 0x1dc22b1c57902d9) (w 0x59a2b2c239060e 0x5b20b3c4e903d2 0x52c47b44e98f46 0x159e2638c0c8297)))))) (q (q (q (q (q (w 0x19722b7c5d10d69 0x5b22b8c6390302 0x15ee3a785758896 0xdaa2bec88502d9) (w 0x13dc1e045818822 0x1616225899089ef 0x162e0c7898f0bc5 0xcd22c8c9ef0671)) (q (w 0x10b419a45938896 0x1e122cac74f0896 0x1ae431384110326 0x10d42c845958b2a) (w 0x112c35785950c0a 0x236435688128b23 0x18142f185959192 0x6040c981970c92))) (q (q (w 0x167e16586ae8b33 0x1d3c2c8843700c5 0x23dc2c245918896 0x10b424580628b0b) (w 0x112c47b85850d8a 0x18c225848a8b0b 0x16162c286c68b43 0x26fa2d1c8270af5)) (q (w 0x2b322e1c32106ee 0x10941f4866b014e 0x5d40b985c30636 0x4dc23789770936) (w 0x164435d85a30bab 0x1d3c2c945858b0a 0x16142c086b88b27 0x2a04358458188c6)))) (q (q (q (w 0x168e0c3818d0c0a 0x2b1c568802f0179 0x1ac42f1815305a6 0x6340c585a30c0a) (w 0x1ae42c88581030e 0x1aec3ba86490b0a 0x54e3a7844b066a 0x1ac45ee8ac7060d)) (q (w 0x20c11a4581833e 0x2b52129c1cd04a6 0x23d440945a39586 0x2bba2ecc4c7090e) (w 0x15457745dd91ea 0x13ea2ffc171016e 0x209c0b646019192 0x250c2c5844b0c0a))) (q (q (w 0x1ae22c5c6270e9e 0x189c2c585998b32 0x1aec59d84528b17 0x165430281930d72) (w 0x129434846038c4e 0x8e4568825704ee 0x1b041cb86c50c06 0x85c24d8b3b07b6)) (q (w 0x18140c986b90742 0x1aec35986690b2a 0x1ae213bc6270d8e 0x63c0cb86050cea) (w 0x189c35d82770bc6 0x246c2f142778b16 0x6040be86050d72 0x1aec13b864902f6))))) (q (q (q (q (w 0x166431342778c4e 0xf6c35d81a487b7 0xf6c2368276894b 0xe062c383808b17) (w 0x162c1ed82770d76 0x11ac1dd80328b0f 0x161c44a82bb12e6 0x9dc35d83091002)) (q (w 0xce2c584a507b6 0x142c3d286ab0d5d 0x203421586c70d82 0xf6c13b86bb12e6) (w 0xcc12b869104ce 0x9dc35d858b0702 0x2d54558403387b6 0x127442b834f006e))) (q (q (w 0xe0658684410566 0x167c1ddc8790029 0xe0436284630d8e 0x63c302827707b6) (w 0xce31380330bc6 0x178c35d87750cb1 0x21540bd860502fa 0x5f42f186bb04ee)) (q (w 0xcc324817b0c0a 0x1812019c3db0c4e 0x6542f18191034a 0xcc35881990d72) (w 0x127a019c6bb0c4e 0x2b420a7c99f029e 0x2bbc4d886b11582 0x1ac213bc0330242)))) (q (q (q (w 0x50c56885ff1362 0x1540a7827701b2 0x1aec05b80bb00ba 0x2b5c4d842778066) (w 0x35418088130d62 0xcc02a814d0286 0x26c418486b08703 0x1541c0812115de)) (q (w 0x24d2058c0b10066 0xddc058899f1756 0x2b42058c0330d76 0x7ac57743db85a6) (w 0x5141ed86b11362 0x1aec09481210eea 0x18040ba41eb8066 0x36456886b11362))) (q (q (w 0x2c405a8b7d03d6 0x7ae01986bb04ee 0x9de03b807d1025 0x1ac41808abf158d) (w 0x2b406a82771362 0x1aec0198b7d03d6 0x32400d8812894b 0x15240908587808e)) (q (w 0xcc35d80b1094a 0x16744cf40b183d6 0x2f41ed8154894b 0x2afc58343db8066) (w 0x1ac41ed80a50602 0x204c06484a51362 0x2c401986bb15de 0x7ac090801b0252)))))))) (q (q (q (q (q (q (q (w 0x55c0a98014814b 0x29403b8055008e 0x2960f580330252 0x1ac40a9cb7d1361) (w 0xf6e01986bb15a2 0x2f402e814f0701 0x29405880330d76 0xcc06c83da8163)) (q (w 0x29406a82770162 0x57a052c03303d6 0xabc5688ac7074a 0x46401986bb0552) (w 0x1e2c13540b1823a 0x9da0a7c0b5016e 0x26c4578814f090e 0x17405886b1113e))) (q (q (w 0x10bc21484350f06 0x29408c80330d76 0x29c13e82f083d7 0x464099817102aa) (w 0xcc35d8153023a 0x2a82053c6b1014a 0x57c135c1e504fa 0x24d423b889f017a)) (q (w 0xc6c01986bb0406 0x1dd4106814485e3 0x9dc05a80b7029e 0x29c17889b115e2) (w 0x46401986bb0636 0x29e35880a5023a 0x29c04eca7b0139 0x7ac225874f0d76)))) (q (q (q (w 0x29c02e809c814f 0x112c019874f0d76 0x16c058409d83d6 0x294019809d15aa) (w 0x50c56b8812813b 0x274577812301aa 0x1ac40a9803300aa 0xcc35d805b15aa)) (q (w 0x9f416b40a7814a 0x80c23a889f02be 0xb5a058c0330d76 0x17744d84119841a) (w 0x29c01982f30162 0x552058c0a50222 0x2b4456380b50b0e 0x44401982a9055e))) (q (q (w 0x227c13580bc8287 0x324101893502aa 0x1aec57788131362 0x1ac405881110066) (w 0x51605280a70286 0x5416284630f1d 0x26c40aa81570406 0x6c0a28077008e)) (q (w 0x44401986c70d76 0x29405381430d62 0x554106814e828b 0x2bbc07b84fb0a6e) (w 0x2d405b89351362 0x50c35880b1028a 0x29401986bb0222 0x5dc4d840b1814e))))) (q (q (q (q (w 0x29c35d80b7126a 0x274058812301b6 0x79405e41438066 0x26c410189350572) (w 0x1aec179814304ee 0x36c52480a7014a 0x274058812301aa 0x168c052409d8066)) (q (w 0x276019809d0d62 0xc84409836106f9 0x56c06d80d5042a 0xcc35d846302ae) (w 0x1b1c16283ba814b 0x204c0248218814f 0x55406d80d50642 0x29405380330d76))) (q (q (w 0x118c05340498d8a 0x2a8406c815502ae 0x12636280330092 0x1ac456385a30601) (w 0xcc02484fb1362 0x2ac01780290062 0x12604e80a30152 0x26c413b84fb1055)) (q (w 0xcc0248a7f0d62 0x2df404e80a90052 0xca024c0330d76 0x5d2051c6bb16fa) (w 0x2b1c35889b109f6 0x27401780290066 0xca017c0a30092 0x27401886bb14d2)))) (q (q (q (w 0x46c56883008093 0xc02052c03301b2 0x57c02d80af15aa 0x26c435880a50092) (w 0x274051802f0b2a 0x2bbc090402f8066 0x12655e89b703ce 0x1ad404ecc090d7d)) (q (w 0x1ae42ef82290d82 0x1a4402486490316 0x1aec1828ac710d6 0xbc2f180330d8e) (w 0x57c10783068093 0xcc0248ad505aa 0x91c26886be8093 0x177c24d86c1072e))) (q (q (w 0x12435881a10d72 0x178c01986c70d76 0x13e42414049805e 0x68423786b88147) (w 0xbc2f180330d62 0x28c35f40a58092 0x205c348823f0147 0xf141a7812915aa)) (q (w 0x29401986c70d82 0x1dd41cb802f0bc6 0x1ad402483730d76 0x4a46008ad4814f) (w 0x29c2ef83c3069e 0x1dd4052802f0066 0x29e02483730d76 0x30045508a931579)))))) (q (q (q (q (q (w 0x2bba055c0331582 0x192409189b50116 0x1ae41e5818b069e 0x1dd405583730066) (w 0x29c3ec85e30d76 0x12401780330d76 0x11dc60e40a7814a 0x13ec41188128157)) (q (w 0x19245b080af9456 0x29c05586b90316 0xbc2f186bb0092 0x27436040b18066) (w 0x2b1c55e809d84ca 0x21bc348803f02aa 0x19243638537026a 0x1ae405886b50316))) (q (q (w 0x12405280a70156 0xbc2f186bb0066 0x2c65778a70814b 0x1ae40c58649014a) (w 0x1aec02480a70156 0x12601785e30066 0x28a052c0b10065 0x177c24e86c1072e)) (q (w 0x1aec0d0823b0d72 0x1a4401785e30d8e 0x1240b981130a6e 0x2b1a051c033026a) (w 0x1ac41828309013a 0x1a440b981110146 0x1b1c0528537026a 0x12401785e30066)))) (q (q (q (w 0x8c435c409d8d6a 0xcc04e86490316 0x1afa051c02f0bc6 0x474184823915fa) (w 0x19402486c70146 0x62c35c85df0d82 0xbc2f1809d0c92 0x19635a86bb0066)) (q (w 0x36c35d83870935 0x2ac03280330092 0x12406d86bb070e 0x192204ec0650066) (w 0x27435c818b015e 0x178c02480d500ca 0x1922017c033005e 0x1e942bd40498baa))) (q (q (w 0xcc35d88eb0406 0x178c0c1804880cb 0x1aec019802f0c0a 0x126019823100ca) (w 0x1af412984210d21 0x17643d2874f0f12 0x16044058ac70d8a 0x19240ce85e315a2)) (q (w 0x1ae40cf86b1030e 0xcc01786050092 0x19425f86c080cb 0x16044058ac70612) (w 0xcc0ce85e315a2 0x12435c819f0d62 0xc1a024c02f0c0a 0xcc0cf86b105a6))))) (q (q (q (q (w 0x196024802f0c0a 0x1ac40cd8b7b0bc5 0x19435c85851002 0xbc30280330d76) (w 0x16145bd40658092 0x66c0cf85e30d72 0xbc30280330d76 0x1b042848990813b)) (q (w 0x29b41d383b90d6a 0x1d3c35d8499093a 0xc1415586c50d8e 0x274358803305a6) (w 0x1a42051c5850092 0x1f3c12b86c1139e 0x28c35c819d0bc6 0xb4c18282ab0d8a))) (q (q (w 0x1d3c032809d0d62 0xbc30280330d8e 0xbe00a80490372 0x1262019c37f0675) (w 0xe9c56e404995b6 0x1260248a6d08ee 0x19611885850029 0x140404ec50d0d7d)) (q (w 0x8c2051c6bd0e9e 0x262c3f040a58b0a 0x25143f040a795be 0xdbc1c740ab8452) (w 0x2d1428e8983115e 0x2be04382350762 0x225a058c8ef02d9 0x2c740b641438256)))) (q (q (q (w 0x53e2d986f2828b 0x2da20a9c4c50751 0xbf437941e783f6 0x4944d98ba483d7) (w 0x27ec3d5420387da 0x1e7c01481288433 0xaa4157800a8477 0x1fac0c5800e847f)) (q (w 0x9ae43588fa848f 0x9de001872d03a1 0x29f215cc0fd0945 0x287437342f1833e) (w 0x1952178c20b05e2 0xd6c3f542fd97aa 0x1c821b7c4c70d5a 0x10821b9cbd9032e))) (q (q (w 0x2b4427e437d8ab2 0xacc56088870612 0x1af43fa8447088a 0xbc4fc848f0d62) (w 0x1a4418d83150896 0x1abc2c286c70a32 0xcd218ac35d0b22 0x70c360844b03ba)) (q (w 0x27bc53a80628703 0x112c0b686bb0aae 0x2c2c5e043a58e9e 0xc542b743a78aaa) (w 0xc561b48397074a 0xc542ba83811781 0x161435c802f0822 0x96c1ba431591ce))))))) (q (q (q (q (q (q (w 0xe641cd86c10bc6 0x1d3c2d043758d6a 0x4e409d88128703 0xe5c51983748753) (w 0xe9418a838106d2 0x161435c8411005e 0x1d3c225816d1782 0x297c22d43158b26)) (q (w 0x23c29987ea86eb 0x9ec13943818112 0xee628486d8874b 0x6ba1ddc53d07ed) (w 0x25fc35a43c381d6 0x14f41bc43c5805e 0xf6e28486c08797 0x4821fbcc550fd1))) (q (q (w 0xa04581402b8056 0x9541278b9b13ee 0x9541318b1a8503 0xa2c30c42638fde) (w 0x1d8428d8732888b 0x71c379445b8a0a 0x291457d8a84838f 0x1b741dd860688eb)) (q (w 0x236458a43bb804a 0x120e469892a88ef 0x128e16889670de9 0x5b2252c5050e85) (w 0x9436944fb8a1a 0x110e22180be89fb 0x1efa280c4fd02d9 0x9a2299c4ab0952)))) (q (q (q (w 0x6ec29487d5077e 0x152625584a9037e 0x110651d84410959 0x11043a685530a01) (w 0x142c3a244418d76 0x12b627e80bf0a92 0x98a252c4a50e89 0x12b425287d50a66)) (q (w 0x98e22081bf0382 0x8e412d810d0bdd 0x98c39788ff0faa 0x7040df81bb0d1e) (w 0x26d4482410d8da6 0x1d3426787fd0c6a 0x1a3c47f82630e5e 0x98e0e081bf0376))) (q (q (w 0x98c440829b05ed 0x1a3c47f82c909fa 0x540e081bf0376 0x1f5411c8269015a) (w 0x1b4c25584a90a52 0x2b608681bf0376 0x1402086c5590d75 0x52056c0ad094a)) (q (w 0x2b6056810d821a 0x2fc53985151685 0x6fc0dd84a70382 0x24a405642638952) (w 0x6fc4618263094a 0x230c0b681bb0382 0x4340e081bf0376 0x43644b8014815b))))) (q (q (q (q (w 0x1ec0ddcc490fd5 0x158432e41bf8f56 0x98e628816c8383 0x2be2134c23d0729) (w 0x51405f42f7882e 0x2ae05680aa828b 0x1db2220c18d0ddd 0xb4436444a59856)) (q (w 0x11641ca42d18946 0x334084801b0046 0x128e12385b48047 0x129e32581870c0d) (w 0x283c29f8bc109d1 0x70c254c37f05d6 0x100c1e88c4f002a 0x5b2255c0ad0046))) (q (q (w 0x12ac4628885074e 0x100c1bf82eb189e 0x8c00a81c307a2 0xd8c25444ab815a) (w 0x8c00a81c30956 0xe4c12380e08953 0xbac25488f31196 0x100c06680e506fe)) (q (w 0x8c255836307a2 0x31340b640e1815a 0x2f041bf82eb0656 0xdfc17580e109d2) (w 0xf441ae8321019a 0xd8c507853f1782 0x8c00a81c30956 0x14fc5e08263015a)))) (q (q (q (w 0x70c2558363141e 0x8c1bf82eb002a 0x554088830481c3 0x5f402485ce848f) (w 0x21c579800f02d2 0xdfc17580690036 0x38401180cd01ca 0x2fd41c94263815a)) (q (w 0x384011840304c6 0x11341c74263815a 0xcae05683d1070e 0xcac00d85b1012d) (w 0x8c20183ff04c6 0x100c15b409781c2 0x8c5fa8023012e 0xcaa131c0ad01c2))) (q (q (w 0x38404b8263011a 0x8e01183ff0806 0x1bd204bc3dd07b1 0x38631586e71442) (w 0x742131c4150c3d 0x39411e83950036 0x74603181c3079a 0x18c0e8809504d1)) (q (w 0x116401183cd01ca 0x100c29c87b683a3 0x8c0e8823d81fe 0x28b20e8c1c308b2) (w 0x2541ca87770806 0xbac0e881450046 0x18a0a2c45906fe 0x5142ab8bc1047a)))))) (q (q (q (q (q (w 0x116401180150386 0x100421487928047 0x10cc2024145815a 0x8c05682ff064e) (w 0x74600181010212 0x2b43c1805910e9 0x40408481130276 0x45459341138006)) (q (w 0xc4a11ec0030202 0xc4e1828269815a 0xc0808115047a 0x4a402b823e822b) (w 0x44c0018101022a 0x9dc1114057815a 0x45605680bf0386 0x452022c045048d))) (q (q (w 0x7f4029405980b2 0x36c0228059022b 0x2c12888e70472 0x2b4088830101b2) (w 0x239c05f809910e2 0x25ac005885304a2 0x4440e881090602 0xc080805701b2)) (q (w 0x1f0c0bc4045815a 0x13940bc405983d2 0xc0ea805903e2 0x23dc05f8b9104d2) (w 0x16419684de80b3 0x16624c83c704d2 0x16419083610229 0x21ac05682d50132)))) (q (q (q (w 0x44c08780db029a 0x444134810903a2 0x15c0a880030202 0x11413489c1008a) (w 0xc08080570222 0x2b447540458276 0x16615787da80af 0x1641898c01047d)) (q (w 0x2b40018101008a 0x2b440b88e8808b 0x43e07d81b28133 0x4460568a75125d) (w 0xc82089c25f09fd 0x2b43c14115815a 0x53605683868253 0x268a0a8c0ad1021))) (q (q (w 0x2b43c94179815a 0x36056800c83a3 0x1a005c0ad0015 0x2b45014007815a) (w 0x7a60568a7483ab 0x1dd20f8c0ad14b9 0x2b453441fd815a 0x8f60568a7a8447)) (q (w 0x1332123c0ad1315 0x2b44ef4277815a 0xc8605684b68627 0x24d2195c0ad09e9) (w 0x2b43f94387815a 0xffe05688f2878f 0x23a2200c0ad0d29 0x2b445a4403815a))))) (q (q (q (q (w 0x103e056840e889b 0x2df222cc0ad14c5 0x2b458c44a9815a 0x12b60568c388957) (w 0x253225bc0ad189d 0x2b440a44cd815a 0x1396056897289bf 0x1e2a274c0ad14d9)) (q (w 0x2b452044f5815a 0xe8605683a089fb 0x2b7227fc0ad0bbd 0x2b43ee4501815a) (w 0x14ce05688688a53 0x140a29cc0ad0f29 0x2b45824503815a 0x7d605681f48a93))) (q (q (w 0x1a7a2aac0ad0f3d 0x2b4352456f815a 0x15a605685688aeb 0x24f215ec0ad0579) (w 0x2b4513457b815a 0x161e0568a9a8b03 0x2c1a2c5c0ad1605 0x2b45534593815a)) (q (w 0x8a605682288b2b 0x12d22ccc0ad14b5 0x2b459044b5815a 0x167e0568b3a8b3b) (w 0x6922d0c0ad0fa5 0x2b40a041a5815a 0xbfe05682fe8283 0x12422d1c0ad1839)))) (q (q (q (w 0x2b42504491815a 0x16c605685c28943 0x1222d9c0ad0ba9 0x2b40534049815a) (w 0x8ee056823a814f 0x2baa11fc0ad047d 0x2b41ba45c3815a 0x2b6056828086eb)) (q (w 0x2cc408983ff0161 0x15e40128801157a 0xce2058c31b0d72 0xa0612c81139112) (w 0x2c635c85790162 0x1b4435c85790501 0x1ae42bc81128503 0xc2448f84028227))) (q (q (w 0x176660085d59002 0x26b447e80b10575 0x2a0c5dd80950106 0x20041838b31124a) (w 0x15e419c40b18226 0x44c48f80b08bbb 0x74a058c2810da2 0xc22089ca6f11ba)) (q (w 0x1b42058c2810162 0x1cd428286b90bba 0x306a140c7330162 0x205c184830504a2) (w 0x18cc4f286d08bbf 0xac43088b31102e 0x17be35c82ab0566 0x542ffc8190da1))))))))) (q (q (q (q (q (q (q (q (w 0xc142ef82c50c66 0xa0432a86b90bde 0xa04177816c8bbf 0x1ccc39a85050d72) (w 0x432177c5df1076 0x1ae404c8633025a 0x1b4416282810caa 0xc1c4008309123e)) (q (w 0x9aa086c2ef04b2 0x13c2135c8171582 0xc4418687ad0ac2 0x13ac37d42818d96) (w 0x117c08983ad0e0a 0xc2c04a8825046a 0x1752089c259061e 0x3c452542ef902e))) (q (q (w 0x15e4089830b8c9e 0x282c0118bf68227 0x128407e8530861b 0x1c1c0138704861f) (w 0xbbc201862d16fe 0xedc08683071002 0xc3420883311092 0x9645b181130df2)) (q (w 0xbbc0c0862c804f 0x193c01383b7021a 0x2d8c08986f9061e 0x148c37b402784b2) (w 0x942bc8281004e 0x143c2b140278d96 0x1bdc01382e10227 0x27ac0f4830c8623)))) (q (q (q (w 0x157c38286f909d7 0x73c4f344f18aa6 0x254072883709e6 0x13c452583110502) (w 0xc44278830b0622 0x4a41d18a328617 0x1a43c344f1861a 0xc2c37c84f10c16)) (q (w 0x148e01386e10622 0x4ac0968acd0c59 0xf941f483b1143e 0x7443ef83930626) (w 0xb8437d85230656 0x614073830d0662 0xc2c37c84f10c16 0x9c37083110d96))) (q (q (w 0x744266866e83a3 0xc2c37c830d0662 0x105430541d18622 0x96c07c83ad0e52) (w 0xc3c25089d70472 0xcc40e8864f04ee 0x1b84140830b0df2 0x262013c311004e)) (q (w 0x26612c886b1582 0x746111813902b1 0x44a013c0270dfd 0xcec37f86cb004a) (w 0x1bf437f850d0aba 0x943654027804e 0x5b428286fe8227 0x15e408980270e02))))) (q (q (q (q (w 0x44e12a8234804f 0xa0618681fd0fe9 0x44a013c0270d65 0x13d42964113839a) (w 0xc2e237849e85c3 0xc4620783d10229 0x18242f381830c99 0x1a1c03143138312)) (q (w 0x542195c3230662 0x86c2be433b931e 0xc3421384b08727 0x12d41fe43e5895e) (w 0xfa612c88010612 0x230c15d89ad1775 0xc1c4008309097e 0xff647388d104b2))) (q (q (w 0x254a207c2511185 0x105647b87cb11b2 0xc5c1e883e713d1 0x10c40b343e7951e) (w 0xdfc1f3856d0ad6 0xf820b3c14b05d6 0x1b441cc84690326 0x19e449586290982)) (q (w 0xbac1bf8167066e 0x1b7c47b83fd0db2 0x9447384150c0e 0x139424c41678386) (w 0x1b7429e83c08733 0xb1436b84f902ce 0x9436f83fd0db2 0x103a0a5c14b060a)))) (q (q (q (w 0x257a0b3c8e70496 0x9436c82eb073a 0x95c2f286d707fa 0x9447383090472) (w 0x18c1dd86de873b 0xeee01286af0296 0xf0626d89990731 0xd0c53c88a7093d)) (q (w 0x106411643438782 0x72116c0250c0e 0x18a411686d10686 0x230c18382d5040e) (w 0xeec15582b102ce 0x239c175837f0386 0x52c01286df07fa 0x120c23b414b873a))) (q (q (w 0x23dc01288e70296 0x5b4012c951002a 0x52a0b3c7910297 0x157c19c422d9876) (w 0x266c1e488308557 0xa56012829485d7 0x278a0a9c41102a5 0x1bba1a1c30d086a)) (q (w 0xe5c1f9439d84ae 0x1fbc49987a28777 0x306407389368783 0x1c921e4c6d90cbe) (w 0x14540a543e78c8a 0xff63d1814a87e7 0x5f439a81a50be9 0x18ec32f8c310302)))))) (q (q (q (q (q (w 0xf045c98724881f 0x4f432f80c90256 0x3242b186c08193 0x9409e8139081e) (w 0x4f62bc86c08193 0x105631d840f134d 0x105220cc0250915 0x314090803103a2)) (q (w 0x197c00280090356 0x1c54259814a818b 0xf040b64415827a 0x1400481ab027a) (w 0xd5408143c1804a 0x10c632f8069010e 0x9bc22480c50c31 0x7fc21882330472))) (q (q (w 0x3c40dc81bd04f2 0x197c36083a504e6 0x1bbc21c80bf106e 0x1400481ab027a) (w 0x32420a875b0db2 0x31601283c10e4a 0xe9413982790609 0x942be40c5818a)) (q (w 0x4f421c875a8357 0x2fe01280bf0db2 0x40c0c582290e69 0x20dc32f83d70e4a) (w 0x6e62fa80cd0192 0x6e401281630c31 0x20dc32f80f10bea 0xf5c39280cd0192)))) (q (q (q (w 0x21c2b487a282c7 0x6e422781628373 0x190c55d416387aa 0x1a4139c0250373) (w 0x3c409e800902c6 0x33406488370cbe 0x9ca066c3d70e4a 0x52a0b1c27101e2)) (q (w 0x4f436c8271019a 0x33605f86c1002a 0x20dc04a80e50371 0x2fc064813d0012) (w 0x9400a86d904e2 0xd7411e856c8373 0x170429d822308c2 0x26ac0b687a309de))) (q (q (w 0x1bbc164875b0536 0x2cb401286d90ece 0x5b636c82710386 0x3940b683df0c31) (w 0x3343778015027a 0x31820b6c6d90192 0x35430c82738542 0x54377816d01a2)) (q (w 0x3140dc865f0db2 0x520b6c0c9019a 0x39c36c8279965a 0x31406880d50c32) (w 0x6e432f80c9019a 0x30dc42189b8874b 0xe9414d82a50eca 0x34406b80d50c32))))) (q (q (q (q (w 0x5b406280cd0192 0xe2c55a40c5817e 0xd740f48491080a 0x30dc11181ff08c2) (w 0x26c1528765068e 0x33400480050c32 0x2fc0b681b90192 0x164a04dc29b018a)) (q (w 0xa6c04d830510d6 0x394596816d017e 0x26e36c8015018a 0xf9a05fc88f0791) (w 0x18640e183fd0686 0x26c207888f017e 0x1b0409e81b90cbe 0x2fe5c8814a8137))) (q (q (w 0x1052062c7ef0295 0x2140b840c98136 0x3460128696819b 0xbb206bc87b0391) (w 0x940b2413d804a 0x5b607a840882cb 0x5a20dcc02505f5 0x9414b4169804a)) (q (w 0xa5e01282f883d3 0xa62149c0250525 0x944cb4299804a 0xbe6012899085db) (w 0x11ea17dc025143d 0x9c2d54347804a 0xf0601385ac874b 0x21e4c0270b91)))) (q (q (q (w 0x944d24001804e 0xf9e012879887bf 0x10da1a0c0250681 0x943f84415804a) (w 0x10de01384648863 0x1e22224c0270b49 0x94367444f804a 0x11de012855088cb)) (q (w 0xd7a209c0270825 0x94246435f804a 0x1086012842088f7 0x2c7a241c02515e9) (w 0x940fb4027804e 0x1be012806e83ef 0x1c20a3c025028d 0x9419a4071804a))) (q (q (w 0xd660128358866b 0x130a245c025091d 0x94221448d804a 0x7ae01281ea8887) (w 0x13620e3c025038d 0x941be448f804a 0x124601284fa86fb 0x1eb2012c0250725)) (q (w 0x3242e34393980a 0x12860b0897c893f 0xbf2022c0090089 0x157c14c42fd8942) (w 0x12c62ac84388943 0xada25fc50f0295 0x2c7401944c18652 0x1eac0b585408067))))))) (q (q (q (q (q (q (w 0x130e58e814a82d7 0x106403144cd8f5a 0xd8c00185a689b3 0x13c63d3814a89b7) (w 0x1a620dbc1b703a5 0xaf644d8541057a 0x255c001804d1569 0x3a227cc08d06c6)) (q (w 0x28d46258c2f0f02 0x13ec43c848e89f7 0x229c144829b03d6 0x118c0fe83eb07da) (w 0xbfc23082d105b2 0x14bc56483d10956 0x2dbc1ff82550a4e 0x2413a83910eee))) (q (q (w 0x13e455a81fb002a 0x234001836312ae 0x545e083fd0472 0x7ae046836312ae) (w 0x13940a683d108c1 0xd8c04683910eee 0x260c48583fc84ab 0x7ec12a81eb1472)) (q (w 0x13e400a8bc1156a 0xd8c4ab88c50006 0x120435841eb811a 0x59432a42558d82) (w 0x22e42bb865484eb 0xa2632686650c42 0x1ae213aca1904e9 0x76631386c703b2)))) (q (q (q (w 0x1e6a16cc85d0295 0x28c455983ed81e2 0x112c52444818aae 0x2c0b2864509c6) (w 0x12045b78901006e 0x4241b187770512 0x71449380030012 0x52c026808d046e)) (q (w 0x7ac031855705a2 0x4fc15e80150256 0x120442e40378276 0x8f427182748513) (w 0xc8c01b80ad0822 0xe8c00185a7118a 0x155c065814b0512 0x8dc0e2813b057a))) (q (q (w 0x4ac09f8015009a 0x2341c881eb00c6 0x52c144847906c6 0x542ab813f06c6) (w 0x8dc0e281eb00c6 0x217201bc04d011a 0x2aca026c14b02ca 0x52c0b2c85d01e2)) (q (w 0x1360318557009a 0x13410c82291351 0xdc12c8257089a 0x4fc22b80150196) (w 0x7ac046812b0276 0x139460a814c806f 0xd8c01b83910eee 0xbbc16e404d811a))))) (q (q (q (q (w 0x32e12b8b571002 0x2444583ab0d45 0xd8c04682378722 0x32a13ac03703d6) (w 0x32e13a825703ce 0x8a40ba884b08c1 0xc8c3bb80cb09ca 0xdc00a8557118a)) (q (w 0x7ac031808d06c6 0xa264c1890a8197 0x32c12c8a3903ce 0x28e2065c363118a) (w 0x1c7c33142898512 0x305c25280f104e2 0x155c1fa83fb1036 0x20dc16ecb2f00c6))) (q (q (w 0xbfc1e6802307ba 0xa24293854f00ce 0x540e188c50646 0x7ac2d3839107fe) (w 0x2dbc23c80030eee 0x19e0468363006e 0x19e033824f03cd 0x79e0fd820f00a5)) (q (w 0x79c02989270779 0x7f46094053811a 0xb440dc80e083f7 0x292413f81550d32) (w 0x4240fd83250ada 0x14e4059854702ea 0x13741ba826f135e 0x10c11384bd13ea)))) (q (q (q (w 0x2411c81e700a6 0xc2d38391072e 0xdc1b181c303d6 0x14e03380cb011a) (w 0x5d401c8ba11135 0x88c06f82b48167 0xe406e812481bf 0xa5c14d85b90212)) (q (w 0x2cc06f82d101c2 0x1ddc4d7853903f6 0x7340658391072e 0x169c0048a3902f2) (w 0x8cc021800303d6 0x2341b1803700a6 0xdc0268274806f 0xf4426c403780ce))) (q (q (w 0x11e4442846b08c2 0xe4201cc03706c6 0xe61b18039029a 0xe41f88363046d) (w 0x1365e0814a8087 0x18c4ab8053802a 0xdc44283630086 0x19e58e804c8087)) (q (w 0x185a046c10912ae 0x110c42386bf0786 0x80c03184db13ee 0xfac0ba808d0622) (w 0xdc3d680090006 0xe5419187770072 0xffc0fd80150746 0x2361b180430722)))))) (q (q (q (q (q (w 0x1bb436b88450ebd 0x136a059c7610d7e 0x8c1e889d305ba 0x7ec0468461079a) (w 0xe4419183ff002a 0xe41b18043072a 0x21b40fe838e8047 0x2f041f280628073)) (q (w 0xe540a5855714ca 0x8c5b7888506c6 0x541b18777006e 0x10e15389a88047) (w 0x2c74046c071050d 0x6fc2c481270566 0xc5c1a480430616 0x1eb41c4833d10da))) (q (q (w 0x24084807b006e 0x10e011808b0006 0xb542b284770cf9 0x49c159823f050e) (w 0x6fc03181090f5a 0x12dc3bd80090006 0x1ec2c48bcb1742 0xd8c011803f0116)) (q (w 0xc12065c0370086 0xd413481550236 0x241ec82fe806b 0x32c1a582b681bb) (w 0x2f2c5d080dd006a 0x2400181bf0b12 0x22c01f807b006e 0x2a92021c0430046)))) (q (q (q (w 0x55c24c80a707c6 0xd8c055846f08c2 0x32e0218023007e 0x8a41e3846d0b45) (w 0x1ec02180cb1352 0x1302021c0230116 0x32e01b84e5078e 0x32c23080970931)) (q (w 0x8c04583630012 0xabc4e38994812f 0xe3401a834b024e 0x2f2c5d080dd0652) (w 0x10c04b81bf0b12 0xd8c00480030212 0x22c01f807b006e 0xc58940098046))) (q (q (w 0xdc3d684c3006e 0xbc00480150ab2 0xd601b84cc8013 0x70c3db83a70985) (w 0xdc3d6800307a2 0xa04033403f802a 0xd8c00a803f08c2 0x197201fc0370f5a)) (q (w 0x10642b086bf0206 0x8c0458069006e 0x2601f80630012 0x2f2a011cb290069) (w 0x4ec1b18b6f08f2 0xd6004813f008e 0x157c01a8421081d 0x4ec01b87ad005e))))) (q (q (q (q (w 0x8c4ab8063027e 0xd6004804706c6 0xdc3d684b10cb9 0x2409f864b0c92) (w 0xfe004813f0cc2 0x1abc021c5610671 0x4ac01b86450d7e 0x18c2ab803f006a)) (q (w 0x11c1b1802312ae 0x1272004c009002a 0xbaa011c499078e 0x52a01ac4d5015a) (w 0x12a430c403f8f52 0xd540c681850e6a 0x19e377865f14b2 0x1ee2f8819d0c29))) (q (q (w 0x22e38c82a50c19 0x17a204bc8010805 0x318a056c083012a 0x17a44a48bff14ee) (w 0x20045ec40cb815a 0x17d40e682591802 0x32c289850900f6 0x42c2428947166a)) (q (w 0x41c0ba407b833a 0xdfc40087bb12f2 0x1e42065c0830466 0x1d4a06ec37f033e) (w 0x37e0ef81cd14d6 0x37c2018c010965 0x1ec0cf80cb01ba 0xe72065c5090a26)))) (q (q (q (w 0x32c31c40dd84b6 0x64c287850901ba 0x318a065c07b033e 0x1a4c06fc9d50042) (w 0x42c3158be11292 0x37a070c19f0326 0x294206fc94917fe 0x1dcc05a816f0292)) (q (w 0x20c0e780170042 0xaea00bc0df04ae 0xc2440081df09fa 0x20c12b80170b36) (w 0x37e50486e2802f 0x1ec06580e1002e 0x37a00bc19f0216 0x8d412b80dd0a12))) (q (q (w 0x13cc3e8407b8106 0x1ec0ce80ad0bd2 0x17ca065c19f002e 0x5c03d80cb0a1e) (w 0x218200bc19f033a 0x1ee12b8235010e 0x217c52881cd1485 0x166c04b40cb9052)) (q (w 0x21c08581cf039a 0x1ec62882570196 0x5c441858905fa 0x5e0c3810b090a) (w 0xaea03dc2b10b15 0x29ac400807b1082 0x1ee08582671802 0x145c03d8a9f0e29)))))))) (q (q (q (q (q (q (w 0x2e203dc7ad0a16 0x21454c83b10292 0x1dec388826714a2 0x1eb428a851700f6) (w 0x7042b081930c72 0x42c35b8187002e 0x17cc24280170ac2 0x5e0ce80170ac2)) (q (w 0x5c30b8b610bad 0x1ee571856117fe 0x5dc63180210125 0x1ec010c0951292) (w 0x2004587407b97fe 0x44c12c8c010127 0x14243d686150c32 0x25e30685170a26))) (q (q (w 0x145c437893f02ed 0x1fba065c7ff0f5a 0x25e04b80cb0132 0x32e33985090b8d) (w 0x264044808f11b2 0x2b0402c8b1a8113 0x1eb428b8b911802 0x1ec04b8b8f0112)) (q (w 0x164166407b802e 0x12142c48c011582 0x17d40c5865e8113 0x205c4358bd8812f) (w 0x12142c4818b1582 0x22404b850b0f5a 0x142c3d6826b00f6 0x1ec2c48089012e)))) (q (q (q (w 0xb4c5ec407b890a 0x2b44c2409785aa 0x2b62f985610a1e 0x158428788250c5d) (w 0x81c05681970c72 0xaa41b9825f060e 0x1ec4818b3500b2 0x18c17b804e815b)) (q (w 0x39407980f91666 0x28ac56788bd0c7e 0x2cd4481862f0c6e 0x13c0cb85f2809f) (w 0x14541b982850506 0x1eb42b0825f0a2e 0x2b43d88309060a 0x1ec59a858300b2))) (q (q (w 0x17d428285f2809f 0x1ba431d4059809e 0x13c02c8197015b 0x2524631404f80f6) (w 0x3a02ccbff1456 0x1eac29b8ae311b2 0x3cc24a407b944a 0x1eac5ff8a2b001e)) (q (w 0x1eb428b85e9144a 0x13c00b820b00f6 0x29c43d5407b890a 0x14dc43340dd944a) (w 0x3dc07987e917fe 0x289403d81a101ba 0x1214027820b0f56 0x110432f407b802e))))) (q (q (q (q (w 0x37e03f893881bb 0x386364818d0c95 0x41e332818d0de9 0x2e42cb80551891) (w 0x1eac06f8bb71882 0x12143d584f5090a 0x5260fb867281bf 0x55e0ff81b71575)) (q (w 0x3ac0e186e508c9 0x14d40a540eb8ab2 0xcc42ac816f965a 0x3ac03182a508ca) (w 0x2f2408641858386 0x1fbc50383e90a7a 0x24cc0d3410b8216 0x123408580370a7e))) (q (q (w 0x70c19b818501ca 0x3ac03182a50ab2 0x42e2a6814a806f 0x61631189070585) (w 0xbb20cec2711231 0x71414941b78592 0x7cc181822f0536 0x9c444b82c3058a)) (q (w 0x93412587aa837f 0x3ec0148a488383 0x37e12d80de839b 0x52a0f3cbc30c95) (w 0xbc2bc81eb802e 0x80e4a587ac83e7 0xbc107c48d0029 0x8be1be802e844f)))) (q (q (q (w 0x162412b88730125 0x12140f980748127 0x7ce03c861080eb 0x1faa11bc4870acd) (w 0x121c5ff82b911f2 0x2c46048734849b 0x1cec11b85ed0e66 0x5cc15c85370f5a)) (q (w 0x1d4126870b026e 0x63c1b785ec8163 0x1d40f980b10c66 0x1b7417c86de8163) (w 0x5425885d6846f 0x131c017835b1256 0x19cc28b85dc849b 0x5d407e80850cda))) (q (q (w 0x131c017824d02e6 0x63c31440858d5a 0x1fd4273424d8bca 0x10b42ba840104ca) (w 0x1f240f883b50856 0x63c31d424f875a 0x113c2f842698bea 0xdb421687f50bf2)) (q (w 0x9ae280849b093a 0x5360a684250045 0x113c31b426b84d6 0xdb421687f50c7e) (w 0x534280849b093a 0x93c134826b031e 0x214058807503e6 0x19046048638829b)))))) (q (q (q (q (q (w 0x534042862f0bb6 0x17ec24985f884d7 0x12742318015068a 0x9b43f6426f8932) (w 0x9bc216880308a6 0x86c28c826b031e 0x7cc042824d0162 0x16720a6c14d00ea)) (q (w 0x9a40f885c31286 0x2c403a81f3029a 0x16cc1184085810a 0x2160588085029b) (w 0x9ae2fd818f0c81 0x9b631f818f0bf1 0x120a137cc03079d 0x114c12c82690926))) (q (q (w 0x54135826f04da 0x2143d6814d049a 0x118c24e807503e6 0x126a126c0b10932) (w 0x9d6058824d0b86 0x13442f9818f0c71 0x9a413584530472 0x54413a83970766)) (q (w 0x7cc0a6824d085a 0x8ca126c0b100ea 0x20c02b88ab040e 0x9344a58b5704ae) (w 0x21605880850f5a 0x167c058c80d09c9 0x15c12b8453085a 0x77c40b88cc849b)))) (q (q (q (w 0x25e04b82510612 0x9fc2e5846f166d 0xc141288bd903bf 0x205c0c18097060e) (w 0x9344d4807503e6 0x77c47d4097810a 0x205c183830504a2 0x20a40a081f083bf)) (q (w 0x290c12885790296 0x26a4024809703be 0x434042802f049a 0x2b0c3eb409780ea) (w 0x21cc23d414180ea 0x25c04280751112 0x83a0a0c0570282 0x15c39a81df8a16))) (q (q (w 0x1d4017814104ce 0xbf20a0c0970f5a 0x9360a0808509ca 0x1262134c42b1019) (w 0xbf4134824d0676 0x26a20a0c0850282 0x2140a0858908de 0x9a661a8662849b)) (q (w 0x10b41348553017d 0x124126849903e2 0x1eb40a089a90b12 0x1d40f98085012e) (w 0x10bc1184049805e 0x216241863a80eb 0x17ec456857314ad 0x192a04bc17d0bf2))))) (q (q (q (q (w 0x25c33186650926 0x1274207826f010a 0x1d4217849908c6 0x140c24e40978092) (w 0x1242178499012e 0x10bc1cc4097802a 0x1b6024809700da 0x25e07d80450361)) (q (w 0x1a3a0a0cabf0091 0xde2118c2d305aa 0xa6c1598af71602 0x5424485590612) (w 0xc1c16982d51662 0x5040368049005e 0x29fc43c8af6849b 0xb4c16a8231002a))) (q (q (w 0x9340a08049058a 0x3ec4e64231860e 0x270c01881d0849b 0x4ec0aa41d181b2) (w 0x9340e881b500aa 0xba0e8c2a901b2 0x9365ed81df83be 0x95c3d6804903a2)) (q (w 0xb4c12641d18462 0x8c412b87ad03a2 0x23ec0c08b3083a3 0x214c5ae82318e42) (w 0x93603681d10092 0x236c0f384cf0029 0x195402482b30cc6 0x9a60e8862100da)))) (q (w 0x9a6134825d0611 0x1241348abf11f5 0x7440a0823084d3 0x15c4399414180da) (w 0x463 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1769933346462318598),(3,98967590600839),(4,1695883),(5,98967590600843),(6,98967590600851),(7,657604719695413264),(10,114),(11,61029405171737),(14,1035924683063902376),(16,113811198828682),(17,15101264079),(18,16107094063),(19,117570212826463366564462609),(21,6789163011584847675527),(23,442401),(25,126457729695791),(26,616566985868155845438965407888),(27,571986635277547517442154487833),(28,569519219229659446838712975494),(30,19109802622433807865576990167013924910),(31,13825392687),(33,95665431339067),(34,869281600038428811),(36,118210453241889),(38,15435980910),(39,869273900369584161),(41,1884270),(43,123709487816849),(44,932341340804718745),(48,105561035989039),(49,1753174),(50,15100780598),(51,1080969474289303585),(54,1013428126611652641),(55,534855080792732592693710151697),(56,991342),(58,123709487816857),(60,123709487775768),(61,79172287078433),(66,1117024659453141020),(68,72844901786648922114760737),(69,9150512885651294593079),(70,9150593953747551764513),(73,5050874646783993717463683927646232),(75,532372553799221076041187647634),(76,1085473624813707417),(77,131955288072304),(78,7449927734),(81,15435980854),(82,123705595158582),(83,136904298848413),(85,123708950945945),(86,131951865225244),(87,8892262985419638276241),(88,123709890953361),(89,136352327614496),(95,131955220725807),(97,4612231018861204144216),(98,16107815030),(99,1008889883777048600),(100,16107331696),(101,8855364977177434046575),(102,932332544376094865),(104,544971293066715168),(105,64469342855604394662855955021918552082),(107,88864902678755475015917574),(110,8855301933377975492641),(111,4888585659091605986984858722508833),(112,864777996383764513),(113,995394484165582994),(116,126458870489184),(117,69819930712773014048923673),(129,391843406298734606),(130,68010047157495888950247560),(131,864777998196023329),(133,8121114734),(134,123158255755360),(135,7932879158553416450186),(136,75263565316830443770937490),(137,1085494515534733454),(138,14228750536),(139,65591900248762061748813964),(140,105565801316529),(148,119311441690777),(158,7382687799),(160,64986884058241271558447137),(161,698121168188039223),(162,8006855315719552426126),(163,563016481593237611),(164,7600716159789227229231),(165,966766),(166,123705729720472),(167,9150593972439249518625),(168,123709622509772),(169,1049458018310078520),(171,8486290497858958344326),(177,3549773297322494098456732171165727),(178,1080950779437309975),(179,113262583529536),(180,17594266599438),(181,8892195421527541555231),(182,972895731106128019),(183,7600590046350042128406),(188,8523206506205483950226),(191,8301899611169642192929),(194,433321935080884247803170537498),(196,711652313672458273),(206,36574359992890324420911129),(210,15100747921),(211,91819019944070),(212,94018043199622),(213,16107552886),(214,124804368777350),(215,517962341498273814),(216,92918531571846),(217,95117554827398),(218,99515601338502),(219,4612230989720387518496),(220,35738154827808),(221,67706930159792552986853409),(223,477898054357111743575000277018),(224,8264938578374802260001),(225,227),(227,1117024661869060160),(228,10847144907794660253702),(230,7969961813278482112647),(232,7932969233295145574433),(233,126455112851590),(234,1121528812595175628),(236,1008892083807109151),(237,1044962121035858055),(238,1121528813870399662),(239,7583686689),(240,15436406921),(243,711654509541539873),(244,531455546046595094),(245,64877695868953),(246,105563720744993),(247,128102769434758),(248,132506252443863),(249,118207701319704),(250,8523413693781327339694),(251,7919493167),(252,1040450275608092807),(253,977398231155163290),(254,14832836817),(255,11544125578),(257,106115221299246),(258,67706303038051334840655903),(260,75264524642109966758838415),(261,1008911879848075288),(263,901175),(264,132506722107596),(265,7121235909212182601750),(267,132506252443793),(268,1008905832937685025),(271,9187559536327413842064),(272,864787346393399351),(273,14832697501),(274,37783101264002722010882080),(275,901153),(276,123709823770777),(278,15436726390),(279,63229502283809),(280,1008893188419436577),(283,136347160264762),(285,65289115477105685801607303),(286,136903761952921),(287,869296444452053131),(289,123616834470152191827386402),(290,9187523502581048737944),(291,1121520016837714127),(292,2271877479334687806636249575604240),(294,64986884094274466623922209),(295,1085491219684516033),(297,1040427732532715665),(298,1080969473349304352),(304,8892267487368790024334),(305,5608368680499316916256),(308,64986884058233574103719966),(309,702640715028766745),(310,9150287701274697932825),(313,4243043903368260214809),(315,968387731083485319),(316,32439351566358),(323,9150593953747551846433),(325,83570467921944),(327,941318849084194848),(328,562982392370028573),(330,531455546046693398),(331,35738154893344),(332,531454995955236886),(341,60478978482231),(346,8117274542246028517515),(350,7637816833862081413153),(351,7121240444704224657556),(352,968361341394960408),(355,4243043903368260198426),(359,11476770954),(360,12886179901),(364,131951999500318),(365,1121502421832638609),(367,5050916748228279694518374927654944),(368,1085497266796888209),(369,1013393482733314071),(370,4612122903329330626591),(371,1085481871218172070),(372,4685796232327512740683547532599351),(374,544971293066723360),(375,106114684674205),(376,1008911880117485601),(381,436866758121570326),(390,127008090284239),(391,69823399115038421580767366),(393,864778000075456545),(394,14563565622),(396,118210990121095),(398,702645114417717281),(399,63229301055543),(400,1040449725315334286),(405,8523328116583991533599),(410,2031726),(411,1040455773166362759),(412,7919747131),(416,69823804902845401987997718),(417,8855477611153751400601),(418,9187559534127987933328),(419,64878770135119),(422,16643973226),(425,58337459887358199087628422),(428,126457662586927),(429,14429708435),(431,8121073719),(436,53332220182560),(437,53332488683552),(444,545000433883217976),(445,4243142982560129671199),(448,67706930236360894014677025),(449,136352327991353),(451,123709286916241),(457,783669768019501078),(464,123709823811729),(466,1823976541990764550),(468,86322065752118),(471,1085463729074856075),(474,132506252345520),(475,132506252337328),(476,131948845064250),(477,114905475416152),(480,1841990940500246534),(482,1080987069696376886),(483,123709890896079),(484,1837523629186318408),(485,4612231018861204013112),(489,11745353867),(493,131948845064246),(495,355801964828901393),(496,53332488618016),(498,9187518998432672448654),(499,616566985867583820107105140768),(502,35667554821614120716255263),(505,7919689775),(507,58034195383254618657792033),(508,531473140380385302),(510,16108011638),(511,132505379938511),(513,810744701695393960),(521,15052993577442018517068),(522,7718420567),(525,7600743172038122463310),(528,7919771695),(536,544983387358937113),(539,15053106169082507141192),(540,64878367170607),(541,9187564042676491460815),(543,74960485050441682538389526),(546,131951596789784),(548,14351832620417824284678),(549,14563532854),(551,8121098343),(552,121510196142230),(553,1116998822272401560),(556,1121520017106133149),(557,8264650312808841838641),(559,8892267506061763010702),(570,9187564043226314358990),(574,436881601528569878),(575,114363102126219),(579,118208171581587),(581,7718420583),(582,7718420535),(584,7919722599),(585,4612231017210392829981),(591,131950657454192),(592,391843407506751510),(593,67705675727151245697269793),(595,711652310518284321),(598,132506655138013),(602,16712081633),(604,9187564043224099520687),(607,7919722575),(609,15436005423),(611,118208171483271),(612,1035924131965681798),(613,968361341193633816),(614,15436464246),(615,4612231017210728374301),(616,563012083009585200),(617,972895731106177177),(620,1753198),(623,7121253956603356496011),(625,117658348617751),(626,15101305032),(628,123709890822301),(629,1121528813870309583),(630,4243142982560129671193),(631,37783212007540648862769202),(632,16644882542),(633,96218408771726),(634,132505379938449),(635,130300517449788),(638,9187347845152077373612),(639,132506251927705),(643,136905372786862),(653,37783101327070711194812465),(654,1085497266461343889),(655,118761685377159),(656,1116961435118649457),(658,136904835711087),(660,123708950913169),(661,265729972281516046),(665,8154379716068944035988),(666,13825335354),(667,96217939026059),(668,116562259992721),(671,1040455773166624934),(672,864778000343892001),(676,98967590600871),(677,9187564043226314039467),(682,869296444452053127),(685,15436791927),(688,11677851755),(692,1040448076047851662),(695,75264524637605817443016904),(696,711654510145839137),(700,974903),(701,1013431426153570446),(703,136352327647296),(704,1121528813870358728),(706,123709621690422),(707,8523413693780991525032),(709,9187564043223227007144),(710,4543737650481146651058823999266847),(711,8265069192108837552161),(712,119307481538614),(714,123709018407069),(716,16175079577),(718,132506252402892),(719,136904298954897),(720,136905372737756),(724,14315123789751604543522),(727,1121523315305160857),(728,544757698065646726459652522136),(730,711649014735487006),(731,1035908187906162790),(735,4612194984016132972623),(736,1121523315976560841),(737,123709890961623),(738,990905181410615443),(739,1080944184179867760),(742,136904298659993),(743,702641815480746012),(744,508960090113040416),(745,1008911880251326497),(746,106114684674220),(747,80273610948714),(748,1085473624880963741),(752,4612231007314452414493),(757,534852967607865303783185719431),(763,14362271850),(767,67704089081934740248059933),(786,11879637135),(792,8265069192107898028065),(802,391843406298734618),(803,15101198493),(808,1008885488482263073),(811,788210208669253766),(819,833234654902837280),(821,117657945956491),(822,80273610948666),(825,927821796849270862),(834,72844901764127625510502540),(841,7637821337461775802507),(844,864778000343957537),(845,1085495068646301872),(846,132505044328590),(854,10671497355),(859,1008911879848673313),(874,15436013626),(897,72846303964405995347959950),(900,1049465168827113642),(938,563003285641101341),(951,8264925050529462878257),(958,72846488431801645016768544),(959,1008893738108371040),(966,136905372475561),(968,113262583472192),(977,16108011631),(978,16644751479),(979,16644882551),(980,13825335343),(981,1008911880251637793),(982,1425454),(983,1121528813870399654),(985,136353267228750),(987,8523413693780991524998),(989,1035941176878686272),(990,6161892629037869097010),(992,596756620066319953411897024646),(993,1121523864993988761),(994,136904298848457),(995,136352327221305),(997,118208171548814),(998,118208171557017),(1000,113811198828698),(1010,86322065752122),(1011,80273610948732),(1012,864771402066083904),(1013,1008886590141939808),(1015,16107815023),(1022,562985691509030944),(1024,12953493680),(1026,136903694753961),(1027,8154397743114857177230),(1033,80273610948662),(1035,106114617548957),(1038,1121530462063755417),(1039,1117015865775882297),(1040,5866722220709424185450),(1046,15436013674),(1048,136904768684244),(1051,932341340804694166),(1052,136352327721024),(1058,4612230989720387510304),(1065,869298093518168209),(1070,131951999442974),(1072,113260301770782),(1073,67706967156870089911959585),(1074,4353724365611158724633),(1077,106114617516185),(1084,563016481593065532),(1086,716158662482206859),(1087,1040455772629491847),(1089,1008911880251703329),(1090,16107552879),(1092,123156980162656),(1094,927828395126538267),(1096,391843957598208031),(1101,1008911880251736097),(1102,972895731307823254),(1105,544999333096251417),(1106,1040450275608019079),(1108,65289669010057027776749704),(1115,7121253956603356618810),(1117,4612194978516896579613),(1119,1116998267818156087),(1123,4612194984015327354909),(1124,87421443252359),(1127,132506722214096),(1129,96217938993287),(1130,554663635604325655665584472097),(1132,10671562899),(1136,1116976274834137143),(1142,563012083009781840),(1143,123159127646304),(1146,87421711687819),(1157,132506721845420),(1158,1116998271307816990),(1161,4612203964823819755546),(1162,463901001410535438),(1163,1080987069696835665),(1166,1085494517279613073),(1167,12416573609),(1169,7969898747490334834823),(1173,87421577379898),(1175,7969961829221736317074),(1176,1040428282691182727),(1177,1040449725315334291),(1179,265729972281491478),(1181,1085491220020134095),(1185,15101264077),(1187,1008911879848984609),(1197,7969898747490334834833),(1201,716152614832619626),(1202,136904768495797),(1204,8265069192108703334433),(1205,12953518253),(1206,132506655137993),(1207,87421443252330),(1210,936862535503962271),(1211,15101296841),(1217,15637995687),(1218,106114617548942),(1222,4611978784842115702810),(1225,8855446047466539458593),(1229,1121528813870252208),(1230,9150593972440189042721),(1232,8117432182527241699476),(1235,265729972281516054),(1237,1117024661869035577),(1246,106114684657821),(1253,1085463728604979342),(1256,64987511238522682488291475),(1258,113810125013137),(1259,936862535235526815),(1260,118761685926023),(1261,118761685573767),(1262,132506722107595),(1265,9150666051479267893455),(1267,91819892498566),(1271,2031735),(1275,1121530463808970968),(1278,1013425378637856907),(1279,136353267253359),(1280,833229156942012438),(1282,864778550032515136),(1283,13825441903),(1284,932350687727312960),(1286,1080990367291924544),(1290,1008923974476578905),(1298,1008911880117420065),(1300,563014832191529019),(1301,113810125037703),(1303,118211594018951),(1304,16107036730),(1306,15435948090),(1308,96768768655499),(1313,7121294485151041167390),(1315,13825335350),(1316,972877035583225992),(1318,8597155617034575487126),(1319,1085494518957662409),(1321,1121523315976626377),(1323,702640713820807199),(1333,132504104665233),(1336,10671595670),(1343,136902151110809),(1347,1121523865061171353),(1348,9150301215920327696438),(1349,7932964726946336424000),(1351,16443408573),(1352,1085463728135282833),(1355,869290946491195534),(1358,1044962122311327951),(1364,1085463728873414795),(1366,1080977166776803382),(1367,87421443268750),(1369,16107036726),(1370,1035924132972314758),(1371,132506252443855),(1372,123709823770769),(1373,96218408665226),(1374,106114684625049),(1375,106114214731921),(1376,106115020071065),(1377,106114483200145),(1379,869298643206905910),(1385,941318849084186656),(1393,10671595655),(1394,1116978473857392668),(1396,105560700477504),(1398,9187564042674343706799),(1400,96217938968721),(1419,98967590600810),(1422,15435948079),(1428,1884279),(1430,517946396499173398),(1432,1008905284121591904),(1436,792729753228525706),(1448,1121523315305357481),(1451,106115489980561),(1453,1085463728873529489),(1456,87421711753363),(1465,562985691509096480),(1471,1121528813870096557),(1472,1008919573678522415),(1473,995364244709793852),(1474,644062579161038879),(1476,1121524407836917814),(1479,113259899117592),(1484,3209999211442194341917),(1485,1121528813870317752),(1486,792713258406576209),(1488,959353042628714636),(1489,702640713217089569),(1495,5866771765803084726378),(1500,8596745750431660777551),(1501,132506721984685),(1504,15436013683),(1507,4612194984015663063088),(1508,4464643554371925901368),(1509,1008893188419747873),(1511,8855301930079440609313),(1515,9150512885652569923662),(1521,869295894763380881),(1527,8117513263266808783002),(1534,132506654875817),(1543,9150598488137800417432),(1547,1117015867252219962),(1555,15436054639),(1556,1035951073422860384),(1559,126454307086364),(1563,869295894897729693),(1565,15436726383),(1571,8486367051903113371681),(1573,126456723005504),(1576,126454441304094),(1585,7637740263871517638790)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2394832 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15640c084bf0c5d 0x17fc319426f805e 0xbc118826f04eb 0x97413482c50a3a) (w 0x5040e8806d042a 0x8bc3d64141849a 0x604042863b05b6 0x50413481d10092)) (q (w 0x744036802f04ea 0x54134824d058a 0x2141548a6a810b 0x60431d41418092) (w 0x200404241818cbe 0x77c0c08734810b 0x95c3d6806d0282 0x218c042c1d1010a))) (q (q (w 0xc320a0c04900da 0x1a0a2c321028a 0xae07d85550056 0x12407a80450945) (w 0x60603680851796 0xb54157858d1485 0x4e425141d19796 0xd4a0efcbcb0276)) (q (w 0xb54015818103a2 0x1b40428bcb0092 0x227408a422f8282 0x4a4091802d0032) (w 0x77c07d802b00be 0x124117815902be 0x50403680851796 0x10cc07d89228057)))) (q (q (q (w 0x128c15f823e805b 0xd2420383d7060e 0x77c299812303a2 0x11cc219802d0302) (w 0x2145e580490446 0xae015814100da 0x2f2c12f80891661 0x2c251402d84ca)) (q (w 0x13c0a5400b800e 0x7461af802e80bf 0x3540168abd0015 0x2145e580490056) (w 0xb44de814100da 0x1b40428bcb0282 0x77e1968114805b 0x1cec2fd818b0cc9))) (q (q (w 0xacc04b8a4c845f 0x7ba04bc435150e 0x66093840d0032 0x2c00c8045021d) (w 0x10d41598a87012e 0x12401580d50282 0x6603680851796 0x25e02480fb0301)) (q (w 0x1cd2087c96b0015 0x154c02f85530842 0x504087405f805e 0x1245e5802b01aa) (w 0xa1a087c06d010a 0x1b4042801900be 0x124087886b0f5a 0x147c251405f805a))))) (q (q (q (q (w 0x232087ca39046a 0x1b4042804f0032 0x1dbc26887328033 0x2c00c8735102e) (w 0xb40a080d5055e 0x17c03680851796 0x43a046c0490056 0x74c48a87ad0382)) (q (w 0x28418683330e62 0x17b40178917013e 0xabc0058019081a 0x2f2c016814101aa) (w 0x17c08e806d010a 0x23404b80490056 0x660368085045e 0x244c495402b86b6))) (q (q (w 0x1f9c538812b0b9e 0x11c015802f002a 0x6407c87cd0f96 0x1174517402b8092) (w 0x17e2178104805b 0xac3e5802d0f99 0x29c200cc0490032 0x6403e8a2501fe)) (q (w 0x17c5388a248057 0x5cc009807d0032 0x10bc015402d81fe 0x4c07f802d1492) (w 0x2ec1bb80b48027 0x3fc00981768057 0x170c0f880be8027 0x23c04889470f5a)))) (q (q (q (w 0xbc2ac817700fa 0x3fc0fc80130032 0x114424c402d802a 0xd62024c0ff0816) (w 0x1e9c04787ad0122 0x251c00f8049085a 0xb400c801300fa 0x1eb2009c0ff02ee)) (q (w 0xc64111401f9576 0x4c00c88831136 0xb42e1849c805b 0x42c4ce402d8936) (w 0x145c024c015086a 0x2042c7807f0f5a 0x226c094805d016e 0x643d588830052))) (q (q (w 0x22a202fc013005a 0x16c08a8007065e 0x147c05b405d80ba 0x48c09380db00ba) (w 0x3ec014805f039a 0xb4441889b0f56 0x1b42016c0130032 0x15c189405d81c2)) (q (w 0x1262036c69900bf 0x1eac2a0842f09d2 0xd3c00980190626 0x15c34c407d805a) (w 0x6403e80291106 0x6403640578026 0x1f603a806d8026 0x48c03e80e30931)))))) (q (q (q (q (q (w 0x1b407d842f1492 0x2352036c057000a 0x8341bb89d908ba 0x73409381e5000e) (w 0x147c18c81150056 0x15c07d812301b6 0x1eac016889b1106 0x11cc009806d0032)) (q (w 0x48c06d8319022a 0x226c441805701f6 0x1e00c801300da 0x13d403385090091) (w 0x1c21485390b1e 0x6401687ab1106 0x174a003c01300da 0x4e42304013828e))) (q (q (w 0x2e74476402b87ae 0x20c440e84c50236 0x19c009899d086a 0x46416b821505c2) (w 0x2e840ad80d9151e 0x15409d85d3056a 0x1c00a802b0376 0x643d5889b1106)) (q (w 0xcb427a83568027 0x1424614873509ae 0x220c018805d0672 0xb600c858f0f56) (w 0x145c06e80df0f59 0x17401683390a12 0x11c400c858f0f56 0x220c11184730252)))) (q (q (q (w 0x1c0dd80130012 0xba016c0191136 0xb600a802d0ab2 0x354111812912b5) (w 0x11cc016804981ea 0x1eac44d88830026 0x41c39d40138032 0x4e00c8013005b)) (q (w 0x19a016c0190059 0xe5c27a823909a2 0x45401880b7016a 0x12c1b08ba10ba6) (w 0x1eac44d888300aa 0x11cc02440318032 0x56413d89a08093 0x3541eb89d10092))) (q (q (w 0x220c00380310376 0xc600c87ab1136 0xc409d81390375 0x6444d8013005a) (w 0x17c03a8013800e 0x1a62016c0130032 0x4c016801902fe 0x9ac43c826c8027)) (q (w 0xf1c00a8387068a 0x1274231846b0b3a 0xb603c84991286 0xe844fe831d0fd1) (w 0xb421281510b86 0x3e40a6835b000e 0x534168801902e6 0xb600c817301f2))))) (q (q (q (q (w 0x173c01782c70029 0x4fc09b8a051256 0x1c00c802d0256 0xb1c017402d86b6) (w 0x4dc502892b0b9e 0x1c00c812b027e 0xb02018c01506b6 0xd6c00385cf0322)) (q (w 0x1f34356831c8093 0x1ab42f340498092 0x1fa43e68079031e 0x1c00c80490c56) (w 0x16c42ca404986b6 0x1243e6846f12ee 0xb601683d10062 0x2bc406681490f59))) (q (q (w 0xbc00784cb0ab2 0x1fa40d0819f002a 0xd6c00380190fd6 0x7da007c013005a) (w 0x21f401786310ab2 0x2400c80f9002a 0x2e02018c5370f5a 0x1eb4105848d002e)) (q (w 0xbc00a80090a6e 0xb400c800f0062 0xfdc3f5400f8026 0x289407c817100ee) (w 0x1c00c800f05e2 0x3e009802d06b6 0x4fc09b83f70efd 0x4c1ad802d001e)))) (q (q (q (w 0x1eb2003c0070032 0xfcc3d6400f807e 0x32c5ad87ac8027 0x6633981a90a2e) (w 0xad2016c5210ed9 0x2aa43d6403181b6 0x12e12d87ac8093 0x1eb42bc83f30b6d)) (q (w 0x6b44098c630f6e 0x15e44094055898e 0x23d402a80190296 0x258a00cc4c7090e) (w 0x1560b980f315c6 0x15409a81330bad 0x19440cc863915c6 0x121437685d30d6e))) (q (q (w 0x6c410810880ab 0x1c4c1a3875a8037 0x2c5a02bc53909ea 0x15416982d5157e) (w 0x95c13381aa80bb 0x16c58b82a90602 0x17442980070bee 0x6c08b405f80aa)) (q (w 0xe419588068037 0x275401480a90cba 0x115435f801b0242 0x4945d781088037) (w 0x1c4a014cbe30476 0x10440fe801b068e 0x1d6c0aa815f0052 0xc0458b826701b2))))))) (q (q (q (q (q (q (w 0x214c00385f717c6 0x6e02f805500ba 0xa60fe811f0179 0x2e42f580470bad) (w 0x57c23180290776 0x1d7c20b805f02aa 0x97400380630566 0x214c00d82a9162e)) (q (w 0x2f2014c05500ba 0xa406d811b00ae 0x6c1548b1704ba 0x17442980070bee) (w 0x55200dc05f00aa 0x17c00d80d50272 0x7ac30b401b80ba 0x6e00385f70036))) (q (q (w 0x6c014c07b0295 0x6aa00dc0070bee 0x1d6c1a387130d26 0x65c2f980070bee) (w 0x6c31c80550ae2 0x5d40bb80410d0a 0x17cc02a857100ee 0x18e40c98617032e)) (q (w 0x2bc400740398036 0xe42eb80f313aa 0x185c00385f71192 0x15c40cb85f30326) (w 0x175a007c01b0c72 0x1c4c51588d90012 0x17cc00783690736 0xa1458b401b92de)))) (q (q (q (w 0xe6182856d100a 0x28ac3e880950991 0x10658e8c3b0f5a 0x229402380cf0bad) (w 0x1f2c07c84d30f9a 0xc141068038808f 0x105c3af82b314fe 0x10420880470e46)) (q (w 0x11a00dc14b0036 0x20b42fb834d086a 0x15e435f401b8036 0x1e8c57687ac8073) (w 0xacc292830d163a 0xe40a58435150e 0x11e01c814a8083 0x1b5c02ac12d037d))) (q (q (w 0x1eb412c80990c72 0x1afc58e87a300af 0x11c01c801b0cba 0x1ea402b87ee80bb) (w 0x1afc023805d061a 0x11e01c801b0cba 0x96404c80550c71 0xe400d865d0d7e)) (q (w 0x7d40fb871280ab 0x70c01c80550f5a 0x1c4a02bc0470852 0x3c3ad83430ba2) (w 0x15c36b405d8386 0x11e023841100ba 0x1d4401c80550025 0x1d6a009c6d7008e))))) (q (q (q (q (w 0x11c3a88013089e 0x4e00a80410ebe 0x197435f837b0dad 0x10600987230036) (w 0x404c85bb01ad 0x75c10e80110f5a 0x4bc098814b0532 0x3c401c800f0c8a)) (q (w 0xa4431c80130e46 0x9c433f801b0cba 0x1043b086bf0dae 0xfe419f83688003) (w 0x4623384370826 0x1c8c00780010205 0x6c32e86bf0026 0x3f42044001802a))) (q (q (w 0x147c55d401387ae 0x52a001c00313b6 0x20c42eb80090a4a 0x542ac892f07a2) (w 0x2b0c485401b8d7e 0x30ec2928259006a 0xe1422f40398fde 0x1e8c01582590716)) (q (w 0xe4193830d0446 0x6c1eb84050296 0x156432e82910c72 0x5436b82710ec2) (w 0x108c3af80030d7e 0x12140008a150c2e 0xf4c2eb401b8822 0x2854001801b0026)))) (q (q (q (w 0x4e00084850822 0x9642a582090465 0x17cc12b82ee8037 0xda43aa839f0c72) (w 0x4c3b0875b001e 0x1d5417786388073 0x3c3b0803904b2 0x39c0b440138026)) (q (w 0x109c0e181f48073 0x130a020c013061a 0x4c3d68041105a 0x1042fb814a8083) (w 0x22142838b1c8083 0xfc00987ad0082 0x1afc2bc80130f5a 0x10607382fa807f))) (q (q (w 0x1afc01f88a30ebd 0x34a023c0010c2e 0x3c33f80730892 0x108c15280130f5a) (w 0x1afc073803f0ebe 0x150c09780010c2e 0x5a43b080470a8a 0x39c01f875f0082)) (q (w 0x430b86bf0cba 0x1b5a009c6d7001e 0x4dc0b980e504f2 0x1d7c35f82a50026) (w 0x18e40008617007e 0x10629e8bc88027 0xdac00984690ec1 0x185c01f875f0846)))))) (q (q (q (q (q (w 0x2e6a000c00f0002 0x1e940a540138cce 0x1560e281e8808f 0x16f201fc03f0e65) (w 0xf202bc1c9074a 0x90c3fe403d85ea 0x17e0e2829880bb 0x19e3ab850d0ebd)) (q (w 0x100a005c00d0015 0x14143b0400d840e 0x22ec360406d8ece 0xd02039c6b50c4e) (w 0x4f403140758646 0x11e003804680ef 0x1df203cc1a70a7d 0x1f629e82c909ee))) (q (q (w 0x1fe18681531539 0x21c12d8261015d 0xc3460b40818762 0xc3403140858822) (w 0xe0c1718294811b 0x246559814a811f 0xdea04bc2d101a1 0x1ad204fc62715ca)) (q (w 0x269c31540a187b6 0x85c0b540a988de 0xb9450340b582c2 0x23bc29a8a470546) (w 0x59a05bc33513fe 0x2de05b80b99072 0x1fa05ec41500c5 0x153418683150546)))) (q (q (q (w 0x30e06186de8197 0x24cc07280f5087d 0x2429f8337034e 0x2bc2fc40cd8d8a) (w 0x2be11c82010482 0x2bc2d480270491 0x3c4344874b0a32 0x6e4362829d053e)) (q (w 0x3c4596876d0592 0x14442b080cd00c6 0x70c36e875f0d8a 0x1b7a057c0b7066a) (w 0x214066c7c70796 0x2bc05b83350b06 0x34e1bd86be819f 0xa8c3638ad300f9))) (q (q (w 0x33c0658063103e 0x35e0e180b7015e 0x35c0db837b0d8d 0x2bc06780cb00c6) (w 0x1d92057c0b70386 0x171a065c75f0a0a 0x34c067c5050136 0x18c43f80cb0546)) (q (w 0x2acc4f18a31110a 0x240e18335015e 0x96c22f40af816e 0xec40238561010e) (w 0x5842e987ab016e 0x14140384047815e 0x634023873501a7 0x584057899d0ba6))))) (q (q (q (q (w 0x24cc5458382808f 0x20e4379800900fe 0xdac2318158815f 0x35409c8417058a) (w 0x13ba06acb990c56 0xe4206bc53d04e2 0x3661ae83a3170a 0x1ac437980d50705)) (q (w 0x18c37a80d71122 0x158443f87e9015e 0x70c3588271066a 0x1bcc36480b70012) (w 0x35602386e70dda 0x226c3d580810085 0x1b2405b816101aa 0x10e02388390dda))) (q (q (w 0x1bb402180d30ddd 0x10e00a80470de6 0x11f2023c12d05f5 0x13940f840b781e2) (w 0x2d2069c1c3149e 0x191c31c40d5895a 0x25b42728ab681af 0x27fc0688a4681b7)) (q (w 0x5ba068c2d1066a 0x29427f838305c6 0x3144f7804301a2 0x2e605c801513de) (w 0x15a2068cab30829 0x33436e40df810e 0x139449d841113de 0x33602180b912da)))) (q (q (q (w 0x10bc0318b99013d 0x33413889ef011e 0x25b4272893b0b0a 0x23a04fc0430172) (w 0x334138809f09fe 0x25b4272893b0b0a 0x23e4f780b90086 0x23c048c9ef0121)) (q (w 0x1b640a386de813f 0x23c066c6dd0dae 0x26ac151802c81c3 0x3c40708b2d005b) (w 0x23c4f18063013e 0x5405c81c313de 0xe0c03a81ae811f 0x70c49d84ff0822))) (q (q (w 0x14142bf407581e2 0x269c31580750dde 0x2bc03180f10152 0x10e43d6887f0fd2) (w 0x2e400480430386 0x1ac437686f30d92 0x1d600a808f1072 0x1e940168b2d0199)) (q (w 0xbc003806301e2 0x71c021807501aa 0x10e03a804301aa 0x1d60558ab90625) (w 0x1c2021c0430029 0x1afa047c6dd146a 0x13c204fc6bd0922 0x27435e40a98086)))))))) (q (q (q (q (q (q (q (w 0x1db46138070813b 0x19c24540af8086 0x27205cc0430eae 0x2bc05c814b108a) (w 0x23e021808f0f4e 0x18a03ec3ad00f9 0x312c054409d8206 0x23e00a8043011e)) (q (w 0x7b423780b50f45 0x5840c680a901d2 0x2ea057c08f0086 0x21c12d89cb03c2) (w 0x14540b583b10f5a 0x1bac0548a0d0f76 0x584021808f015e 0x23e24686ae8087))) (q (q (w 0x1b1a054c6d50295 0x1234009c3150026 0x23e029808f0086 0x1714080803106c9) (w 0x4541e8840908c2 0x2ee441840318446 0x7641d480310636 0x70c52983370d7e)) (q (w 0x1bc2f182250f5a 0xc5436386c1155a 0x10c04786b50d5e 0x28a4346403182c2) (w 0x1234018406f8cfe 0x15a018c05309b2 0x126202bc1d70346 0xf7c2f1408f8162)))) (q (q (q (w 0x1abc313808f025a 0x83c05285850d6a 0x4343d640a5802a 0x10341e881de815f) (w 0x15c14c40b18812 0x15641388b2d025e 0x13142df8b8880af 0x12bc35f88310d8e)) (q (w 0x2d635a80b10636 0xcd418a80e509b2 0x2e610780a50d72 0xac2e2837102b9) (w 0x88c02288130182 0x11c31383a9158e 0x5840e1800314a6 0xe4c18a8b510d5e))) (q (q (w 0xcd418a86b5016a 0x2e410780a50d72 0x1e2001c01509b2 0xc3426c402b835a) (w 0xc2468045862a 0x2643134003802a 0x5840b4852b09c6 0xc35f8ab30ac2)) (q (w 0x964569845e808f 0x1a435f8ab30ac2 0x18c00186c5008e 0xfb203cc09d008f) (w 0x58c2b0409d838a 0xc00485830002 0x18c023807900d2 0x112c01186b8808f))))) (q (q (q (q (w 0x296086888880f3 0x11c031810300f1 0xeb406b40b58006 0x269c0b188850ac2) (w 0x1e407880090b06 0x18c0348003014a 0x8a023c0b5008e 0x1e600087330822)) (q (w 0x1c0a023c0470029 0x40c0348abb051e 0x9643578009082e 0xc36b85611462) (w 0x2941db86d0814b 0x1b5c518856104b2 0x11c36e80630006 0x24499802a808f))) (q (q (w 0x9c406186dc8057 0xcdc01580e50532 0x71426281e30b0e 0x160c0e1853f153a) (w 0x11c186844b0822 0x8d2015c0150006 0x160c081806900be 0x1eb4078825904e2)) (q (w 0x14d43f78a470f52 0xa62023c02b0006 0x106c38c405f843a 0x11e0238062814b) (w 0x2d6001802b0fdd 0x2c205cc3b90d99 0x2643d640b18252 0x1c6c267862f0f52)))) (q (q (q (w 0x1ad438c80e70c1a 0x160c02f81688177 0x2d405d86b504e2 0xc01587ad002a) (w 0x183404c888c80bf 0x2ec02f8037126e 0x2d40b08003002a 0xde01587190d6a)) (q (w 0xf24339803b0781 0x2294204836707ae 0x39407680ef0162 0x24da01dc6710e1a) (w 0xec02f8099111a 0x10445eb841f083a 0x11c35a8719006e 0x2d40b0802b002a))) (q (q (w 0xee2878000806f 0xac01d80370d99 0x6740f940378006 0x1ad438c870b0b32) (w 0x11c01b87ef0b06 0xee001802b002a 0x145c3d680d30219 0x11c01b87ef0076)) (q (w 0x14d4001802b002a 0x33a015c0030056 0x22140e1803f10fe 0xde004802b0006) (w 0x2b411482e3134d 0x28c455980a709ca 0xac00180370f8a 0x77201bc0030fde)))))) (q (q (q (q (q (w 0xdc00dc1c30036 0x1ea43d6403b8056 0x13f2001c03b0006 0xc25c82591776) (w 0xe015803709aa 0xa015c00700ed 0x157c0d54037844e 0xc0038063005e)) (q (w 0x1394123849a8077 0x864005403f8046 0xc2412882570496 0x18c155802e808f) (w 0x1de001805f800e 0x21c5d082cf0465 0x17943f280df04ae 0x79c0c581c310fe))) (q (q (w 0x58403b86d1094e 0x1de004803b0006 0x21c282809b0cad 0x43443f804f001e) (w 0x814049404f8012 0x11c08682b3030e 0x70c02780768127 0x185a027c03b0006)) (q (w 0x185a03bc0ab01d6 0x2b452b817b034a 0x127c282807900ee 0x1c03180cb10fe) (w 0x70c004803b005e 0xee01b8003009e 0x70c01d85c1007d 0x95c201403b809e)))) (q (q (q (w 0x205c560886b0016 0xbc2af80be8017 0xec001800700c6 0xc02f8236809f) (w 0x1eb4049803b0fde 0xc0b082f3009e 0x167c21e84e480ef 0x1fbc02f4079811e)) (q (w 0x22da049c03b0006 0x181c314886b1582 0x1b7204dc18302fa 0x26c2f281d100f2) (w 0x13c3d680930172 0xee001803b00ee 0x13e2b0800f1111 0x11a03bc00300be))) (q (q (w 0x3c40b080771402 0xc0038063005e 0x2c027803680ef 0x1dc36881e7094e) (w 0xde2005c00302c2 0x1c643d9808b014a 0xde2af84b50b32 0x145c3d682590425)) (q (w 0x18c06d803680ef 0x17c03b802f000e 0x1c031802f01e2 0xde005803b0006) (w 0x179431483bf0c8d 0x1664303818302f6 0xc01b803b0016 0x2e00787328007))))) (q (q (q (q (w 0x1cca001c0030029 0x1e8c02940018002 0x13201bc003001f 0x44415d403b8006) (w 0x72c1e881bd186e 0xe8c1ff81ff000a 0x117c119823502ae 0x584031803900d2)) (q (w 0x185461d800904b2 0xc0968c2f0132 0x86c0358056800b 0x1408180e70262) (w 0x30bc2f880990c2a 0x4096803b0a1a 0x9640df8003006e 0x27c0018bc1006e))) (q (q (w 0x1600a80031782 0xec61780811875 0x9640df8003025a 0xc05180031782) (w 0xec4043845e8073 0x1401c80148077 0x15840294005806e 0x160018001000a)) (q (w 0x200448f800d0039 0x58412c8047060e 0x13c0a5400d8006 0xc2ad8037001a) (w 0x2a2002c005000e 0x160018005146a 0x126c6078351119d 0x16641278023096a)))) (q (q (q (w 0x8ac384400d875a 0x964173869b08be 0x133400283ad0006 0x160018b29006e) (w 0xc0028c3b00a5 0x1612c84528007 0x21c12b89851671 0x247c13e84de803b)) (q (w 0x80c043801d16ae 0x1584000401d8f5a 0x178403140378042 0x290c331807f0c42) (w 0xc1c0e1801b0536 0x15845fe82590612 0x52c0008c5110ba 0xc33286550af2))) (q (q (w 0x15e40a58009006e 0xc542ab808c8037 0xdc0a58b29002a 0x6c00186490012) (w 0xde0418a968037 0x145c3d682590805 0x6c40d981b50ce6 0x11e12c89308073)) (q (w 0x13545dd89650b15 0xf5c0b640538f1a 0x156400d80c480af 0x1a62ac822c80bf) (w 0xc7a035c2590ba9 0x1de001864b10c2 0xebc00288d90071 0x964023806b0bb2))))))) (q (q (q (q (q (q (w 0x14c03b848d0ac2 0x17c000801b00d2 0xac45444039802a 0xc1c09b8ac702e6) (w 0x2f1c1e282390612 0x1cc35c86c10d6a 0x400186490d72 0x11e01c86c70036)) (q (w 0x52c5e0805313dd 0x6c01c8a47008e 0x25d43d6401b802a 0x11e43f85c68073) (w 0x17e0018c510295 0xfa034c2570f59 0x8b2011c023087a 0x1384467403f801a))) (q (q (w 0xeb421d856f092e 0xfe2bc803e80d7 0x1de001857905b1 0x1eb203cc1cf0f59) (w 0x20c3d6407f84b2 0x21e04a87ac8107 0x1eb2045c21b1109 0x9dc3d6408d82f2)) (q (w 0x25632b87ac8127 0x1eb204cc8d30f59 0x275c3d6409b906e 0x29e3e087ac814b) (w 0x1eb2054c21b03b9 0x1f443d640b1923a 0x2e64c287ac816b 0x1eb205dca090f59)))) (q (q (q (w 0x2ad43d640bf9522 0x30e29b87ac8183 0x1eb2065c87f0f59 0x94c3d640cd85d2) (w 0x34e11087ac819f 0x1eb206acc630f59 0x17643d640d78702 0x37e27987ac81b7)) (q (w 0x1eb2070c30f0f59 0xaf43d640e38226 0xd601a87ac81cf 0x1eb202cc0590f59) (w 0x86c0274005800a 0xee01d87ac809f 0x1eb201bc0370f59 0x11c3d640218042))) (q (q (w 0x20604087ac808f 0x18a075c1850f59 0x2245e540ed800e 0x760018655003a) (w 0x6c076855f00bd 0x226004802080bf 0x17c044855f0459 0x6a02fc01b01da)) (q (w 0x402f85110056 0x200405c85488003 0x33c0348083006e 0x217400e8860806f) (w 0x6c076813d0006 0xc01b80288007 0x6c076855f015e 0x13c01540018002))))) (q (q (q (q (w 0x6a000c01b0002 0x1664000c001005e 0x6e518820e8007 0x39400ec1c50941) (w 0x278c0bb80df00c6 0x1fbc0e18087016a 0x1e8c00d82710116 0x1fba00dc20f00ee)) (q (w 0x400a801b0046 0x4006801b841e 0x36c0018004801b 0x83c00687a900fe) (w 0x16042d040038036 0xc01f800592da 0x1b1a001c0010036 0x164424c84630926))) (q (q (w 0x27a006c0650c4e 0x126200dc0030f4e 0x5403285911706 0x19431386af0596) (w 0xc35f86c10d8e 0x400d84b50002 0x1b1400680148037 0x3600180010d5e)) (q (w 0x126423188c70d8d 0x1b0403286270b22 0x3400a86bf00a6 0x400186af0036) (w 0x394095809a8003 0x252001cb2d01d6 0x2645d18b6101ae 0x360cf80c7017e)))) (q (q (q (w 0x126a00dcb611449 0x8e1d680870af6 0xa631781950bd1 0x1ff2015c2a109d9) (w 0x116403a40378a36 0xee025803a807f 0x193201ec03d0ff9 0x2c460740538176)) (q (w 0x17e0038189077e 0x30c04c8b610fcd 0x1a616882ec80cb 0x2e6c2d782ad0b15) (w 0xc6c4184075847a 0x1d626a8075086a 0x15a01fc03f01cd 0x15641fe4057886a))) (q (q (w 0x324004804680ef 0x21744328444808f 0x15641a183e5010e 0x1fe0e187ef0b82) (w 0x20c06b801b128d 0x20e57486ee8037 0x1740dc801108b5 0x1bc28287410e66)) (q (w 0xb2414b829d0ab2 0x4405586168023 0x2e6405680470a0a 0x1fc139806302ca) (w 0x1dc0e1885d0086 0x28c4138806d0fde 0x46000848d0106 0x1640568469006d)))))) (q (q (q (q (q (w 0xb2428287330c2e 0x11c3f78b730542 0x1fbc03680110386 0x123451880010106) (w 0xa2c023401180ee 0xb415080110b9a 0x28c40418b730536 0x424687ef00da)) (q (w 0x4603b81c30ab2 0x264c5e7805901b9 0x1fbc00585050e6a 0xfc021402d8106) (w 0x401687ef10ba 0x5dc3de80de805b 0x9c40168087016a 0x4424687ef1462))) (q (q (w 0x542ac80250ab2 0x39402a80de8023 0x400d817702ea 0x8606180208037) (w 0x962f981950c71 0xb604380df0135 0x10c10780530f21 0x1bb403080378002)) (q (w 0x35201fc5790002 0x21c0048aaf0196 0xa029c1c3008f 0xe04382a304e2) (w 0x312c613884500cd 0x309a02aca350002 0x28d40008c4b16e6 0x2c743a0803c80bb)))) (q (q (q (w 0x9e01385a8807b 0x9a030c2410ff9 0x11244c64027851a 0x16a4013829901de) (w 0x19ec39e85f100c2 0xa74138803d0a1a 0x11fc00f4027853e 0xe405289dd1306)) (q (w 0x30bc23483e1072e 0x21c150861700b2 0xec02e802718a2 0x46258a350022) (w 0x30ec58e8579184e 0xf60a1809a8073 0x29c06080510b6d 0xf407c80f701e6))) (q (q (w 0x21c01c850d0c2a 0x174150802718a2 0x28d461d82c90076 0x309c0748c4b163a) (w 0x15e40088001041e 0x311c05f8614804f 0x312c286819f00f6 0x2c107804f01d2)) (q (w 0x9e0088001004e 0x83c61d806b00a9 0x314201cc011004e 0xec01c802302d6) (w 0x9c1078b1d1876 0x53a013c0110002 0x6c15188e1017e 0xefc02583b48037))))) (q (q (q (q (w 0x9e01380148073 0x442bc80010035 0x1b4404280408037 0x14d436f86dd0f8e) (w 0x41078583004e 0x1db40018664807b 0x14c4ff4003940e 0x2dcc48682a311c2)) (q (w 0x10c10780270006 0xe01e803f0002 0x1d843af88bf036d 0xfc01e80030a22) (w 0x1822001c20f0002 0x1b9c00b807b017e 0x20443040178c9a 0x6c02787ab1136))) (q (q (w 0x44001804f002e 0x540008043041e 0x51411c82628007 0x5e043809301c2) (w 0x6e0008065012d 0x714016866b003d 0x18c00d861f0862 0x1db43328087002e)) (q (w 0x10c1078027140e 0x2ca00bc0370002 0x84034401b8a22 0x14d436e87c70c96) (w 0x4021820f0d92 0x193403e8860803f 0x5c06980218cc6 0x83c0218003003e)))) (q (q (q (w 0x27fa016c0010022 0xb45b982a30046 0x83c00f80170042 0x4400180010086) (w 0x440118002802f 0x6c00b8014803f 0x39a00bc20f0002 0x193402f886109fe)) (q (w 0x9428780288037 0x17cc0cd86168043 0x17a40cd860c8047 0x8427f80230a1e) (w 0xe400d801f0f22 0x402180270022 0x6e00b820f0006 0x165460785290049))) (q (q (w 0x14443d486ed075a 0x25b400b80070036 0x4401380010006 0x743d74003841e) (w 0x193407881c304e2 0x76a003c4eb00c6 0x1c00a401780f2 0x4400180010d92)) (q (w 0xf545f74007804e 0x3640ea82110037 0x18c00487e50cda 0x160426a84bb09d6) (w 0x4400181c30b82 0x1eba00ec64b004e 0xffa00fc1c3013a 0x18941c8401b8036))))))))) (q (q (q (q (q (w 0x8626a899b13ba 0x242da81390035 0x83c2c1801d003e 0x12ec00b84eb00c6) (w 0x842e0858109aa 0x9c00181c30f5e 0x11a41f340098022 0x4436f86d10c52)) (q (w 0x41688003004e 0x199405b86408037 0x8f45cd401d8e76 0x2e6414b85fd0536) (w 0x188423482de803f 0x74015801f0caa 0xe8c00482d10036 0x40e187af0042))) (q (q (w 0x4400184eb00c6 0x1e00a8007004e 0x2dfc02d83ef02bd 0x1d44fb80351062) (w 0x122004c4d5086a 0xab401a85cf011a 0x1f0c21a80570012 0x1ebc23a8079171e)) (q (w 0xc26a81c304e6 0x1e444308011004e 0x5410785350002 0x14d416f846308d2) (w 0x1c503879111de 0x83c01380110002 0xe140fd40078006 0x279c0108245088e)))) (q (q (q (w 0x70c3d784bb008e 0x135400b84eb0002 0x21c34e802701c6 0x5ca004c0110006) (w 0x11d403c89e7019a 0x1e4400a81c30f5e 0x83c00080070012 0x1e00880270006)) (q (w 0x401d80090f55 0x32004c0070022 0x23bc2c789690186 0x2c28780090f22) (w 0x83c0088001000e 0x260e180a8800f 0x9c0088003000e 0x440138003000a))) (q (q (w 0x18a002c0910007 0xc18a830d01a2 0x412a4007801e 0x1c00a400b8006) (w 0x5400180a2800f 0x1b1c1c181b6801b 0x10c32486c5008e 0x1c35886af0026)) (q (w 0x70c00680030002 0x3e001802f002a 0xc02287a70066 0x1afc00a800f0a22) (w 0x2400640118006 0x1e0038011001e 0x192435c80a10061 0x1c00180010d62))))) (q (q (q (w 0x640394009802a 0x1c00186c70016 0xc05080bd0012 0xc35c4009800e) (w 0x312004c0150012 0x23c10f400b800e 0x155c031842d000e 0x5400480050016)) (q (w 0x26001802e800b 0x16001802f0009 0x600180010d61 0x1400180130d5d) (w 0x291c03840018002 0xe00380030d8a 0xc00480010099 0x2400380011876))) (w 0x150006 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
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
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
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
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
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
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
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
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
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
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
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
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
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
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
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
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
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
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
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
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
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
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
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
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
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
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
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
  intro h80 h91 h95 h97 h109 h125 h128 h136
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u136 := posOk (f:=f) (i:=136) ((endpointIff z 7 (by decide)).mpr h136)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u61 := (R u125 Z3124 125)
  have u63 := Z3230
  have u127 := Z3231
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u206 := (R u136 Z3392 136)
  have u211 := (R u136 Z3395 136)
  have u213 := (R u136 Z3397 136)
  have u215 := (R u136 Z3399 136)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u212 := (R u211 Z3830 211)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u126 := (R u127 (R u125 (R u109 Z3153 109) 125) 127)
  have u121 := (R u127 (R u125 (R u109 Z3162 109) 125) 127)
  have u117 := (R u127 (R u125 (R u109 Z3164 109) 125) 127)
  have u93 := (R u127 (R u125 (R u109 Z3166 109) 125) 127)
  have u140 := (R Z3436 u212 212)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have good : Claims4 f s2394832 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1076,Z2205,Z3921⟩,⟨Z333,(R u82 Z1329 82),(R u63 Z2401 63),(R Z4008 u117 117)⟩,⟨(R Z559 u91 91),(R (R Z1653 u80 80) u95 95),(R (R Z2801 u117 117) u126 126),Z4095⟩,⟨Z781,(R Z1982 u167 167),(R u63 Z3236 63),Z781⟩⟩,⟨⟨(R u65 Z128 65),(R Z1153 u151 151),Z2241,Z3940⟩,⟨Z373,Z1400,Z2499,Z4027⟩,⟨(R Z612 u80 80),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R Z2883 u184 184),Z4118⟩,⟨Z797,Z2039,(R u63 Z3273 63),Z797⟩⟩,⟨⟨(R u65 Z225 65),Z1196,Z2268,(R Z3960 u126 126)⟩,⟨(R u65 Z434 65),(R (R Z1471 u61 61) u157 157),(R (R Z2645 u119 119) u123 123),(R Z4046 u91 91)⟩,⟨Z671,(R u34 Z1802 34),Z2972,(R Z4143 u117 117)⟩,⟨(R u82 Z914 82),Z2058,Z3546,(R u82 Z914 82)⟩⟩,⟨⟨(R Z294 u66 66),Z1224,(R (R u109 Z2324 109) u111 111),(R Z3978 u121 121)⟩,⟨(R Z509 u66 66),(R u63 Z1560 63),Z2690,Z4065⟩,⟨Z724,(R u109 Z1887 109),(R Z3092 u188 188),(R (R Z4161 u117 117) u126 126)⟩,⟨(R u82 Z999 82),(R u98 Z2151 98),Z3900,(R u82 Z999 82)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u82 Z1108 82),(R (R Z2219 u111 111) u123 123),Z3925⟩,⟨Z340,Z1337,Z2448,Z4013⟩,⟨(R Z564 u91 91),(R (R (R Z1657 u80 80) u95 95) u128 128),(R u63 Z2814 63),Z4103⟩,⟨Z785,Z1991,(R u63 Z3244 63),Z785⟩⟩,⟨⟨Z172,Z1161,Z2253,(R Z3945 u93 93)⟩,⟨Z385,Z1432,(R u98 (R u82 Z2583 82) 98),(R Z4031 u121 121)⟩,⟨(R Z617 u80 80),Z1778,(R (R Z2906 u119 119) u128 128),Z4122⟩,⟨(R u82 (R u65 Z862 65) 82),Z2043,Z3319,(R u82 (R u65 Z862 65) 82)⟩⟩,⟨⟨(R u65 Z232 65),Z1205,Z2273,(R Z3964 u91 91)⟩,⟨(R u65 Z443 65),Z1504,Z2653,(R Z4050 u93 93)⟩,⟨Z705,(R u98 Z1829 98),(R (R Z3012 u121 121) u126 126),(R Z4148 u121 121)⟩,⟨Z940,Z2062,Z3641,Z940⟩⟩,⟨⟨Z300,Z1229,Z2345,(R Z3983 u91 91)⟩,⟨Z519,(R u63 Z1568 63),Z2696,Z4072⟩,⟨(R Z749 u143 143),(R u34 Z1922 34),(R (R Z3118 u123 123) u128 128),(R Z4165 u121 121)⟩,⟨(R u82 Z1009 82),(R u98 Z2158 98),Z3906,(R u82 Z1009 82)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u82 Z1115 82),Z2223,Z3931⟩,⟨Z344,Z1351,(R Z2460 u176 176),(R Z4017 u91 91)⟩,⟨Z594,(R u34 (R u1 Z1669 1) 34),(R u63 Z2821 63),Z4108⟩,⟨Z789,(R (R Z2008 u111 111) u119 119),(R u63 Z3265 63),Z789⟩⟩,⟨⟨Z185,(R Z1178 u119 119),Z2257,Z3950⟩,⟨Z395,Z1438,(R Z2615 u179 179),(R Z4035 u91 91)⟩,⟨Z632,Z1789,(R Z2911 u128 128),Z4135⟩,⟨(R u82 Z901 82),Z2047,Z3412,(R u82 Z901 82)⟩⟩,⟨⟨(R u65 Z239 65),Z1213,(R u109 Z2309 109),Z3969⟩,⟨Z455,Z1516,Z2665,(R Z4056 u93 93)⟩,⟨Z716,(R u98 Z1839 98),(R u63 Z3024 63),(R Z4153 u117 117)⟩,⟨(R Z964 u91 91),(R u109 Z2091 109),Z3794,(R Z964 u91 91)⟩⟩,⟨⟨Z310,Z1248,(R u109 Z2362 109),Z3993⟩,⟨Z531,(R u63 Z1573 63),(R (R Z2721 u61 61) u181 181),(R Z4076 u121 121)⟩,⟨(R (R Z772 u80 80) u111 111),(R u98 Z1938 98),(R (R Z3122 u123 123) u128 128),(R (R Z772 u80 80) u111 111)⟩,⟨Z1021,Z2170,Z3912,Z1021⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1126,Z2230,Z3936⟩,⟨Z350,(R Z1367 u155 155),(R (R (R Z2484 u80 80) u111 111) u128 128),Z4022⟩,⟨Z601,(R u98 Z1737 98),Z2859,Z4112⟩,⟨Z793,Z2019,(R u63 Z3269 63),Z793⟩⟩,⟨⟨(R Z191 u66 66),Z1182,Z2262,(R Z3956 u117 117)⟩,⟨(R Z403 u80 80),(R Z1442 u91 91),Z2630,(R Z4041 u91 91)⟩,⟨(R u109 Z651 109),(R Z1794 u97 97),(R (R Z2938 u61 61) u185 185),Z4139⟩,⟨(R u82 Z907 82),Z2054,Z3496,(R u82 Z907 82)⟩⟩,⟨⟨Z282,Z1217,(R u125 (R u109 Z2319 109) 125),Z3974⟩,⟨Z497,(R (R Z1549 u93 93) u126 126),Z2680,(R Z4061 u93 93)⟩,⟨(R Z720 u80 80),Z1852,(R u63 Z3031 63),(R Z4157 u126 126)⟩,⟨(R u18 Z981 18),(R (R Z2114 u97 97) u121 121),Z3895,(R u18 Z981 18)⟩⟩,⟨⟨Z329,(R u82 Z1316 82),(R u63 Z2388 63),Z4004⟩,⟨Z545,(R Z1629 u160 160),Z2755,Z4081⟩,⟨(R (R Z776 u95 95) u111 111),(R u98 Z1948 98),(R (R Z3201 u61 61) u190 190),(R (R Z776 u95 95) u111 111)⟩,⟨Z1046,(R Z2195 u171 171),Z3916,Z1046⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u18 Z1077 18),Z2211,Z3922⟩,⟨Z334,(R u82 Z1331 82),(R u63 Z2402 63),Z4010⟩,⟨(R Z561 u91 91),(R (R Z1654 u95 95) u128 128),(R (R Z2804 u117 117) u126 126),(R Z4097 u121 121)⟩,⟨Z782,(R Z1983 u167 167),(R u63 Z3241 63),Z782⟩⟩,⟨⟨(R u65 Z129 65),(R Z1154 u151 151),Z2242,Z3942⟩,⟨Z380,Z1401,(R (R (R Z2539 u97 97) u117 117) u121 121),Z4028⟩,⟨(R Z613 u80 80),Z1746,(R Z2884 u184 184),(R Z4119 u117 117)⟩,⟨(R u18 (R u1 Z833 1) 18),Z2040,(R u63 Z3274 63),(R u18 (R u1 Z833 1) 18)⟩⟩,⟨⟨(R u65 Z226 65),Z1197,Z2269,Z3961⟩,⟨(R u65 Z437 65),(R (R Z1473 u61 61) u157 157),(R (R Z2646 u119 119) u123 123),(R (R Z4047 u91 91) u121 121)⟩,⟨Z702,(R u98 Z1826 98),Z2977,(R Z4144 u117 117)⟩,⟨(R u82 (R Z916 u66 66) 82),Z2059,Z3613,(R u82 (R Z916 u66 66) 82)⟩⟩,⟨⟨(R Z296 u66 66),Z1225,Z2329,Z3979⟩,⟨(R Z510 u66 66),(R u63 Z1562 63),Z2691,Z4067⟩,⟨Z737,(R u109 Z1893 109),(R Z3094 u188 188),(R Z4162 u121 121)⟩,⟨(R u82 Z1000 82),(R u98 Z2152 98),(R Z3901 u91 91),(R u82 Z1000 82)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u82 Z1109 82),(R Z2220 u123 123),Z3926⟩,⟨Z341,Z1344,(R Z2456 u176 176),Z4014⟩,⟨Z565,(R u34 (R u1 Z1663 1) 34),(R u63 Z2815 63),Z4105⟩,⟨Z786,Z1997,(R u63 Z3245 63),Z786⟩⟩,⟨⟨Z175,Z1167,Z2254,Z3946⟩,⟨Z386,Z1433,(R u98 (R u82 Z2586 82) 98),Z4032⟩,⟨Z618,Z1779,(R (R Z2907 u119 119) u128 128),(R Z4123 u126 126)⟩,⟨(R u82 (R u65 Z864 65) 82),Z2044,Z3325,(R u82 (R u65 Z864 65) 82)⟩⟩,⟨⟨(R u65 Z233 65),Z1210,Z2274,(R Z3965 u93 93)⟩,⟨(R u65 Z446 65),Z1510,Z2654,(R Z4051 u93 93)⟩,⟨Z707,(R u98 Z1836 98),(R (R Z3016 u121 121) u126 126),Z4149⟩,⟨Z949,Z2063,Z3661,Z949⟩⟩,⟨⟨Z305,Z1230,(R u109 Z2356 109),(R Z3984 u91 91)⟩,⟨Z522,(R u63 Z1569 63),Z2697,Z4073⟩,⟨(R Z750 u143 143),(R u98 Z1932 98),(R (R Z3119 u123 123) u128 128),(R (R Z4166 u121 121) u126 126)⟩,⟨(R u82 Z1010 82),(R u98 Z2160 98),Z3907,(R u82 Z1010 82)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u82 Z1119 82),Z2224,Z3933⟩,⟨Z345,(R Z1363 u155 155),(R Z2461 u176 176),(R Z4018 u93 93)⟩,⟨Z595,(R u34 (R Z1729 u2 2) 34),(R u63 Z2823 63),(R Z4109 u117 117)⟩,⟨Z790,(R (R Z2009 u111 111) u119 119),(R u63 Z3266 63),Z790⟩⟩,⟨⟨Z186,(R (R Z1179 u95 95) u119 119),Z2258,Z3952⟩,⟨Z398,Z1439,(R Z2616 u179 179),(R Z4036 u91 91)⟩,⟨Z645,Z1790,(R (R Z2933 u61 61) u185 185),(R Z4136 u117 117)⟩,⟨(R u82 Z902 82),Z2051,Z3488,(R u82 Z902 82)⟩⟩,⟨⟨Z244,Z1214,(R u125 (R u109 Z2310 109) 125),Z3970⟩,⟨(R Z484 u2 2),Z1538,Z2670,(R Z4058 u93 93)⟩,⟨Z717,(R u98 Z1840 98),(R u63 Z3025 63),Z4154⟩,⟨(R Z967 u91 91),Z2094,Z3854,(R Z967 u91 91)⟩⟩,⟨⟨Z317,(R (R (R Z1283 u91 91) u93 93) u121 121),(R u109 Z2364 109),Z3994⟩,⟨Z539,Z1606,(R (R Z2722 u61 61) u181 181),Z4077⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),(R u98 Z1942 98),(R (R Z3198 u61 61) u190 190),(R (R (R Z773 u80 80) u95 95) u111 111)⟩,⟨Z1023,Z2183,(R Z3913 u117 117),Z1023⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1129,Z2233,(R Z3937 u121 121)⟩,⟨Z351,Z1394,(R (R (R Z2485 u80 80) u111 111) u128 128),Z4023⟩,⟨Z605,(R u98 Z1739 98),Z2863,(R Z4113 u126 126)⟩,⟨Z794,Z2020,(R u63 Z3270 63),Z794⟩⟩,⟨⟨Z194,Z1190,Z2265,Z3957⟩,⟨(R Z404 u80 80),(R Z1444 u91 91),(R (R Z2641 u119 119) u123 123),(R Z4043 u91 91)⟩,⟨(R u109 Z653 109),(R Z1795 u97 97),Z2965,(R Z4140 u126 126)⟩,⟨(R u82 Z909 82),Z2055,Z3500,(R u82 Z909 82)⟩⟩,⟨⟨Z287,Z1218,(R u109 Z2320 109),Z3975⟩,⟨Z498,(R (R Z1550 u93 93) u126 126),Z2681,(R (R Z4062 u93 93) u121 121)⟩,⟨(R Z721 u80 80),(R Z1874 u45 45),(R u63 Z3035 63),(R Z4158 u117 117)⟩,⟨(R u18 Z985 18),Z2117,Z3896,(R u18 Z985 18)⟩⟩,⟨⟨Z330,(R u82 Z1319 82),(R u63 Z2390 63),Z4005⟩,⟨Z547,(R Z1630 u160 160),Z2767,Z4085⟩,⟨Z778,(R u98 Z1949 98),(R u63 Z3233 63),Z778⟩,⟨Z1052,(R Z2196 u171 171),(R Z3917 u126 126),Z1052⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u82 Z1103 82),(R (R Z2217 u111 111) u123 123),(R Z3923 u91 91)⟩,⟨Z335,(R u82 Z1332 82),Z2435,(R Z4011 u121 121)⟩,⟨(R Z562 u91 91),(R (R (R Z1655 u80 80) u95 95) u128 128),(R u63 Z2808 63),Z4099⟩,⟨Z783,Z1985,(R u63 Z3242 63),Z783⟩⟩,⟨⟨(R u65 Z130 65),(R Z1155 u151 151),Z2250,Z3943⟩,⟨Z382,Z1404,(R u34 (R u18 Z2557 18) 34),(R Z4029 u117 117)⟩,⟨(R Z614 u80 80),Z1763,Z2901,Z4120⟩,⟨(R u18 (R u1 Z836 1) 18),Z2041,Z3317,(R u18 (R u1 Z836 1) 18)⟩⟩,⟨⟨(R u65 Z227 65),Z1200,Z2270,Z3962⟩,⟨(R u65 Z440 65),Z1500,Z2647,(R Z4048 u91 91)⟩,⟨Z703,(R u98 Z1827 98),Z2978,Z4146⟩,⟨Z917,Z2060,Z3632,Z917⟩⟩,⟨⟨(R Z298 u66 66),Z1226,Z2341,(R Z3980 u126 126)⟩,⟨Z512,(R u63 Z1563 63),Z2693,Z4068⟩,⟨(R Z747 u143 143),(R (R Z1901 u97 97) u117 117),(R Z3096 u188 188),Z4163⟩,⟨(R u82 Z1007 82),(R u98 Z2154 98),(R Z3902 u93 93),(R u82 Z1007 82)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u82 Z1113 82),(R (R Z2221 u111 111) u123 123),Z3928⟩,⟨Z342,Z1349,(R Z2458 u176 176),(R Z4015 u126 126)⟩,⟨(R Z588 u140 140),(R u34 (R u1 Z1666 1) 34),(R u63 Z2817 63),Z4106⟩,⟨Z787,(R (R Z2005 u111 111) u119 119),(R u63 Z3246 63),Z787⟩⟩,⟨⟨Z176,(R Z1176 u95 95),Z2255,Z3947⟩,⟨Z389,Z1436,(R u98 (R u82 Z2587 82) 98),(R Z4033 u126 126)⟩,⟨Z621,Z1780,(R (R Z2909 u119 119) u128 128),Z4133⟩,⟨(R u82 (R u65 Z866 65) 82),Z2045,Z3327,(R u82 (R u65 Z866 65) 82)⟩⟩,⟨⟨(R u65 Z237 65),Z1211,(R u109 Z2307 109),Z3966⟩,⟨(R u65 Z447 65),Z1513,Z2655,(R Z4053 u93 93)⟩,⟨Z714,(R u98 Z1837 98),(R u63 Z3019 63),Z4150⟩,⟨Z950,Z2064,Z3697,Z950⟩⟩,⟨⟨Z308,Z1231,(R u109 Z2357 109),(R Z3986 u93 93)⟩,⟨Z524,(R u63 Z1571 63),Z2699,(R Z4074 u117 117)⟩,⟨Z761,(R u98 Z1936 98),(R (R Z3120 u123 123) u128 128),(R Z4167 u126 126)⟩,⟨(R u82 Z1011 82),(R u98 Z2161 98),Z3909,(R u82 Z1011 82)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u82 Z1120 82),Z2228,Z3934⟩,⟨Z346,(R Z1364 u155 155),Z2472,Z4019⟩,⟨Z599,(R u98 Z1735 98),(R u63 Z2824 63),Z4110⟩,⟨Z791,(R (R Z2010 u111 111) u119 119),(R u63 Z3267 63),Z791⟩⟩,⟨⟨Z187,(R (R Z1180 u95 95) u119 119),Z2259,Z3954⟩,⟨(R Z400 u80 80),Z1440,(R Z2619 u179 179),(R Z4038 u91 91)⟩,⟨Z646,Z1791,(R (R Z2934 u61 61) u185 185),Z4137⟩,⟨(R u82 Z903 82),Z2052,Z3489,(R u82 Z903 82)⟩⟩,⟨⟨Z275,Z1215,(R u109 Z2311 109),Z3972⟩,⟨Z486,Z1540,Z2678,(R Z4059 u93 93)⟩,⟨(R Z718 u80 80),(R u98 Z1841 98),(R u63 Z3029 63),(R Z4155 u121 121)⟩,⟨(R Z969 u91 91),(R u109 Z2097 109),Z3866,(R Z969 u91 91)⟩⟩,⟨⟨Z320,(R (R (R Z1287 u91 91) u93 93) u121 121),Z2368,Z3996⟩,⟨Z542,Z1617,(R (R Z2726 u61 61) u181 181),(R Z4078 u126 126)⟩,⟨(R (R (R Z774 u80 80) u95 95) u111 111),(R u98 Z1943 98),(R (R Z3199 u61 61) u190 190),(R (R (R Z774 u80 80) u95 95) u111 111)⟩,⟨Z1032,(R Z2191 u171 171),Z3914,Z1032⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1148,Z2235,Z3938⟩,⟨Z353,Z1395,(R (R (R Z2486 u80 80) u111 111) u128 128),Z4025⟩,⟨Z607,(R u98 Z1740 98),(R Z2880 u184 184),Z4115⟩,⟨Z795,Z2021,(R u63 Z3271 63),Z795⟩⟩,⟨⟨(R u1 Z211 1),Z1191,Z2266,(R Z3958 u121 121)⟩,⟨(R Z405 u80 80),(R (R Z1469 u61 61) u157 157),(R (R Z2642 u119 119) u123 123),(R Z4044 u91 91)⟩,⟨(R u109 Z657 109),(R Z1796 u97 97),Z2966,Z4141⟩,⟨(R u82 Z910 82),Z2056,Z3505,(R u82 Z910 82)⟩⟩,⟨⟨Z288,Z1222,(R u125 (R u109 Z2321 109) 125),(R Z3976 u117 117)⟩,⟨Z501,(R (R Z1551 u93 93) u126 126),Z2682,(R Z4063 u93 93)⟩,⟨Z722,(R u109 Z1880 109),(R u63 Z3036 63),(R (R Z4159 u117 117) u121 121)⟩,⟨(R u82 Z997 82),(R u98 Z2145 98),Z3897,(R u82 Z997 82)⟩⟩,⟨⟨Z331,(R u82 Z1325 82),(R u63 Z2392 63),Z4006⟩,⟨Z551,(R Z1631 u160 160),Z2768,Z4091⟩,⟨Z779,Z1955,(R u63 Z3234 63),Z779⟩,⟨(R (R Z1071 u93 93) u117 117),Z2198,Z3918,(R (R Z1071 u93 93) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u82 Z1107 82),(R Z2218 u111 111),(R Z3924 u93 93)⟩,⟨Z336,(R u82 Z1334 82),Z2440,(R Z4012 u121 121)⟩,⟨(R Z563 u91 91),(R (R (R Z1656 u80 80) u95 95) u128 128),(R u63 Z2811 63),(R Z4101 u126 126)⟩,⟨Z784,Z1988,(R u63 Z3243 63),Z784⟩⟩,⟨⟨Z139,Z1156,Z2252,(R Z3944 u91 91)⟩,⟨Z383,Z1413,(R u98 (R u82 Z2577 82) 98),Z4030⟩,⟨(R Z616 u80 80),Z1777,Z2904,(R Z4121 u121 121)⟩,⟨(R u82 (R u65 Z859 65) 82),Z2042,Z3318,(R u82 (R u65 Z859 65) 82)⟩⟩,⟨⟨(R u65 Z231 65),Z1202,Z2271,Z3963⟩,⟨(R u65 Z441 65),Z1503,Z2652,(R (R Z4049 u91 91) u126 126)⟩,⟨Z704,(R u98 Z1828 98),Z3007,(R Z4147 u121 121)⟩,⟨Z935,Z2061,Z3633,Z935⟩⟩,⟨⟨(R Z299 u66 66),Z1228,Z2343,Z3982⟩,⟨Z518,(R u63 Z1566 63),Z2695,Z4070⟩,⟨(R Z748 u143 143),Z1905,Z3117,(R Z4164 u126 126)⟩,⟨(R u82 Z1008 82),(R u98 Z2157 98),Z3903,(R u82 Z1008 82)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u82 Z1114 82),(R (R Z2222 u111 111) u123 123),Z3929⟩,⟨Z343,Z1350,(R Z2459 u176 176),(R Z4016 u126 126)⟩,⟨Z593,(R u34 (R u1 Z1668 1) 34),(R u63 Z2820 63),Z4107⟩,⟨Z788,(R Z2006 u111 111),(R (R u63 (R Z3247 u61 61) 63) u191 191),Z788⟩⟩,⟨⟨Z184,(R (R Z1177 u95 95) u119 119),Z2256,Z3949⟩,⟨Z391,Z1437,Z2594,(R (R Z4034 u91 91) u93 93)⟩,⟨Z630,Z1781,(R (R Z2910 u119 119) u128 128),Z4134⟩,⟨(R u18 (R Z900 u2 2) 18),Z2046,Z3328,(R u18 (R Z900 u2 2) 18)⟩⟩,⟨⟨(R u65 Z238 65),Z1212,(R u125 (R u109 Z2308 109) 125),Z3967⟩,⟨(R u65 Z450 65),Z1515,Z2664,(R Z4054 u93 93)⟩,⟨Z715,(R u98 Z1838 98),(R u63 Z3023 63),(R Z4152 u126 126)⟩,⟨Z962,(R Z2086 u45 45),Z3756,Z962⟩⟩,⟨⟨Z309,Z1234,(R u109 Z2359 109),Z3988⟩,⟨Z529,(R u63 Z1572 63),Z2704,Z4075⟩,⟨(R (R Z771 u80 80) u95 95),(R u98 Z1937 98),(R Z3121 u123 123),(R (R Z771 u80 80) u95 95)⟩,⟨(R u82 Z1012 82),(R u98 Z2163 98),Z3911,(R u82 Z1012 82)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u82 Z1121 82),Z2229,(R Z3935 u117 117)⟩,⟨Z347,(R Z1366 u155 155),(R (R Z2482 u111 111) u128 128),Z4020⟩,⟨Z600,(R u98 Z1736 98),(R u63 Z2826 63),(R Z4111 u121 121)⟩,⟨Z792,Z2011,(R u63 Z3268 63),Z792⟩⟩,⟨⟨(R Z190 u66 66),(R (R Z1181 u95 95) u119 119),Z2261,Z3955⟩,⟨(R Z401 u80 80),(R Z1441 u91 91),(R Z2620 u179 179),(R Z4039 u91 91)⟩,⟨(R u109 Z648 109),Z1792,(R (R Z2935 u61 61) u185 185),(R Z4138 u121 121)⟩,⟨(R u82 Z906 82),Z2053,Z3491,(R u82 Z906 82)⟩⟩,⟨⟨Z281,Z1216,(R u125 (R u109 Z2312 109) 125),Z3973⟩,⟨Z491,(R (R Z1548 u93 93) u126 126),Z2679,(R (R Z4060 u93 93) u117 117)⟩,⟨(R Z719 u80 80),Z1850,(R u63 Z3030 63),Z4156⟩,⟨(R u18 Z972 18),(R u109 Z2103 109),Z3868,(R u18 Z972 18)⟩⟩,⟨⟨Z328,Z1288,Z2370,Z4000⟩,⟨Z543,(R Z1628 u160 160),Z2753,Z4079⟩,⟨(R (R (R Z775 u80 80) u95 95) u111 111),(R u98 Z1944 98),(R (R Z3200 u61 61) u190 190),(R (R (R Z775 u80 80) u95 95) u111 111)⟩,⟨Z1038,(R Z2193 u171 171),(R Z3915 u121 121),Z1038⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z1151 u151 151),Z2240,(R Z3939 u126 126)⟩,⟨Z362,Z1399,(R (R Z2487 u80 80) u128 128),Z4026⟩,⟨Z611,(R u98 Z1742 98),(R Z2881 u184 184),Z4117⟩,⟨Z796,Z2031,(R u63 Z3272 63),Z796⟩⟩,⟨⟨(R u65 Z221 65),Z1192,Z2267,Z3959⟩,⟨(R u1 Z426 1),(R (R Z1470 u61 61) u157 157),(R Z2643 u119 119),(R (R Z4045 u91 91) u117 117)⟩,⟨(R u109 Z659 109),(R u34 Z1800 34),Z2971,Z4142⟩,⟨(R u82 Z912 82),Z2057,Z3521,(R u82 Z912 82)⟩⟩,⟨⟨Z293,Z1223,(R u125 (R u109 Z2322 109) 125),Z3977⟩,⟨Z504,(R u63 Z1557 63),Z2683,(R (R Z4064 u93 93) u126 126)⟩,⟨(R Z723 u80 80),Z1882,(R u63 Z3037 63),(R Z4160 u117 117)⟩,⟨(R u82 Z998 82),(R u98 Z2148 98),Z3899,(R u82 Z998 82)⟩⟩,⟨⟨Z332,(R u82 Z1328 82),(R u63 Z2399 63),(R Z4007 u117 117)⟩,⟨Z556,Z1643,Z2795,(R Z4093 u117 117)⟩,⟨Z780,Z1958,(R u63 Z3235 63),Z780⟩,⟨(R (R Z1074 u93 93) u117 117),Z2200,Z3919,(R (R Z1074 u93 93) u117 117)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
