import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s2574519 : Store4 := (node (node (node (node (node (node (lf 286727) (lf 128657491050586) (lf 286727) (lf 286727)) (lf 15906218155) (lf 62128917192783) (lf 8120901689)) (node (lf 1466523) (lf 4094074931) (lf 66526963769431) (lf 3309923)) (node (lf 86322065875085) (lf 103916399648939) (lf 53332220182560) (lf 128653330300956)) (node (lf 417827) (lf 117661570236615) (lf 129207784521898) (lf 136351656640566))) (node (node (node (lf 95118293082253) (lf 15705350250) (lf 95118293082253) (lf 95118293082253)) (lf 96768768688294) (lf 132505178579089) (lf 68726792364093)) (node (lf 14429659287) (lf 3825655847) (lf 136903762043033) (lf 3219847)) (node (lf 1302559) (lf 68723570860061) (lf 827491) (lf 15369224222)) (node (lf 127005338443943) (lf 14564270217) (lf 1974385) (lf 12885450816))) (node (node (node (lf 113811198713999) (lf 136355146301546) (lf 113811198713999) (lf 113811198713999)) (lf 97318524526737) (lf 16309215443) (lf 3350935)) (node (lf 101715094446217) (lf 66524279136281) (lf 120960977551514) (lf 133050571571216)) (node (lf 53328528793617) (lf 864795044384964764) (lf 127558852821158) (lf 16241279011)) (node (lf 12416589993) (lf 6241755211) (lf 133605898215603) (lf 15033172035))) (node (node (lf 114910844559501) (lf 1466419) (lf 14832803989) (lf 3350935)) (node (lf 50031738740763) (lf 136901614297241) (lf 123709890977949) (lf 131951596797976)) (node (lf 88521357598865) (lf 811075) (lf 136904835915945) (lf 133052584837166)) (node (lf 129205167055019) (lf 43435743043599) (lf 1103514964915290292) (lf 136353267253326)))) (node (node (node (node (lf 2617368583) (lf 14630748250) (lf 2617368583) (lf 2617368583)) (lf 12684992653) (lf 62128917192777) (lf 66527500640313)) (node (lf 1220629) (lf 7852236853) (lf 66526963769417) (lf 3309929)) (node (lf 103914654638229) (lf 846779546229620890) (lf 15101272273) (lf 10469998620)) (node (lf 1417385) (lf 5973352521) (lf 68726792478765) (lf 113262180548666))) (node (node (node (lf 112161730035853) (lf 16242221170) (lf 112161730035853) (lf 112161730035853)) (lf 1450033) (lf 8265082710607389065360) (lf 68726725247036)) (node (lf 12282224791) (lf 100617327796375) (lf 136904298930329) (lf 95667175669776)) (node (lf 87971601793166) (lf 95509714816837451367415836) (lf 1876195) (lf 133051511095326)) (node (lf 126455515512999) (lf 99740291179273090748661770) (lf 62129655382064) (lf 123158187999296))) (node (node (node (lf 113261375783055) (lf 16107143280) (lf 113261375783055) (lf 113261375783055)) (lf 132503030849705) (lf 7852466261) (lf 3227941)) (node (lf 119309428007049) (lf 35737953443865) (lf 53332555817037) (lf 86871619387416)) (node (lf 53328528777241) (lf 35738154893344) (lf 66528037642343) (lf 102266258800686)) (node (lf 15637881001) (lf 14027432139) (lf 1099011914909499570) (lf 16241279043))) (node (node (lf 7674566190327676371080) (lf 102816619602099) (lf 5973401683) (lf 3260741)) (node (lf 12550643867) (lf 136901614182553) (lf 123709890863261) (lf 86871887822876)) (node (lf 123705863954577) (lf 1745101) (lf 1925227) (lf 105565330604086)) (node (lf 128655344124075) (lf 43435675926542) (lf 991319) (lf 14362124374)))) (node (node (node (node (lf 110511187435657) (lf 128657893703776) (lf 110511187435657) (lf 110511187435657)) (lf 1433647) (lf 132505178595533) (lf 16712114361)) (node (lf 12147990677) (lf 12685090997) (lf 123709622509781) (lf 3277173)) (node (lf 121508719730837) (lf 102816283967642) (lf 63229100089443) (lf 102265185058846)) (node (lf 1876141) (lf 14027399367) (lf 132507057873101) (lf 12483076154))) (node (node (node (lf 43433863553039) (lf 1876092) (lf 43433863553039) (lf 43433863553039)) (lf 62125695688745) (lf 120410953392339) (lf 1974497)) (node (lf 1253401) (lf 828762948696850582) (lf 1794139) (lf 9664225296)) (node (lf 18144022470681) (lf 103916399665309) (lf 1892455) (lf 12482723875)) (node (lf 7046766631) (lf 129207314784459) (lf 1085497268139327664) (lf 128655746220096))) (node (node (lf 79724190736521) (lf 106114751766673) (lf 7852433429) (lf 3162407)) (node (lf 7969822186296669536392) (lf 106115288719541) (lf 68725718605853) (lf 105563317338136)) (node (lf 35736342700049) (lf 12953559225) (lf 66528037642281) (lf 117659421818926)) (node (lf 58827026571307) (lf 14832771277) (lf 68727329415221) (lf 119860592590926))) (node (node (lf 7674638256168252833928) (lf 133603213615283) (lf 118211661586583) (lf 3211591)) (node (lf 14698143899) (lf 9150449853405433495704) (lf 995415378645057692) (lf 105563585773596)) (node (lf 123705863938201) (lf 1630279) (lf 58830449360938) (lf 119858981978166)) (node (lf 4094042157) (lf 114363102478534) (lf 942135) (lf 131955757547606)))) (node (node (node (node (lf 5033287691) (lf 15033401440) (lf 5033287691) (lf 5033287691)) (lf 25841342136334) (lf 114912858284177) (lf 16712016057)) (node (lf 954862087519273109) (lf 16443220149) (lf 136904298930391) (lf 3277175)) (node (lf 8117414157133615939732) (lf 35738222026781) (lf 133606435250403) (lf 117658348077086)) (node (lf 56628003282983) (lf 14564335817) (lf 1080994218402152652) (lf 131953878499386))) (node (node (node (lf 43432789794823) (lf 136354877866086) (lf 43432789794823) (lf 43432789794823)) (lf 62126769446957) (lf 14698586323) (lf 3162371)) (node (lf 119307817394327) (lf 35737953558581) (lf 50033282596890) (lf 123154966773776)) (node (lf 18144022437905) (lf 864795044787683500) (lf 128108608643239) (lf 14630469667)) (node (lf 11879653543) (lf 128657491853515) (lf 64329148424243) (lf 12885917760))) (node (node (lf 97316511015049) (lf 132504104607889) (lf 14832836821) (lf 3326251)) (node (lf 32437673631771) (lf 106115288719513) (lf 53332555702301) (lf 123155503644696)) (node (lf 88521357631641) (lf 869298094524989600) (lf 136905372803303) (lf 15369355310)) (node (lf 90068884532266470469812234) (lf 14832738445) (lf 136905641320661) (lf 126457662455886))) (node (node (lf 1728661) (lf 16308953267) (lf 118211594469526) (lf 3162451)) (node (lf 1286173) (lf 32989308665898) (lf 53332555735073) (lf 119857237147676)) (node (lf 123705863905425) (lf 118211393167559) (lf 129758144512202) (lf 126456051843126)) (node (lf 7315234829) (lf 1712209) (lf 13798705061769037660214) (lf 123159932829786))))) (node (node (node (node (node (lf 548871) (lf 131956025983066) (lf 548871) (lf 548871)) (lf 12685025453) (lf 53331750412305) (lf 66528306077785)) (node (lf 1728667) (lf 4094107701) (lf 53332287348761) (lf 3342691)) (node (lf 103914386186389) (lf 103916399648923) (lf 436899747296051232) (lf 131951865233436)) (node (lf 811043) (lf 126457663258823) (lf 1941613) (lf 12214829110))) (node (node (node (lf 112710479126669) (lf 16107044965) (lf 112710479126669) (lf 112710479126669)) (lf 96768768688270) (lf 123709085524113) (lf 68727262249052)) (node (lf 100615985504407) (lf 101717107957927) (lf 123709622493337) (lf 83572547584016)) (node (lf 720663361889681550) (lf 68723839311925) (lf 860261) (lf 126454441230366)) (node (lf 127005875314855) (lf 1663051) (lf 62129722695729) (lf 113262583201856))) (node (node (node (lf 113811198828687) (lf 15704490090) (lf 113811198828687) (lf 113811198828687)) (lf 132503030849709) (lf 16309248211) (lf 3211529)) (node (lf 119307280490633) (lf 35737953542169) (lf 120410617757850) (lf 136349106503696)) (node (lf 53330676293663) (lf 1581121) (lf 127558852591782) (lf 16643981347)) (node (lf 11879653513) (lf 6241787981) (lf 134156727894226) (lf 15435874371))) (node (node (lf 114910844559497) (lf 63225878454323) (lf 16443416725) (lf 3178821)) (node (lf 10671595675) (lf 106115288703129) (lf 121510733455517) (lf 133051108442136)) (node (lf 106113677910169) (lf 11953940565911115726914) (lf 8855486620552901755048) (lf 136351119769646)) (node (lf 102266259734699) (lf 43985767317574) (lf 1117027413064843444) (lf 13825441870)))) (node (node (node (node (lf 4764852231) (lf 15033213024) (lf 4764852231) (lf 4764852231)) (lf 15906349229) (lf 62128917192721) (lf 544999333566283832)) (node (lf 10537345173) (lf 12416622771) (lf 53332287234073) (lf 3342697)) (node (lf 103914654638221) (lf 103366643826858) (lf 15101272225) (lf 10603487262)) (node (lf 1482921) (lf 7047094345) (lf 68727060930637) (lf 117660227125306))) (node (node (node (lf 1171471) (lf 16643981413) (lf 1171471) (lf 1171471)) (lf 35737416622125) (lf 1728595) (lf 2040049)) (node (lf 14429708439) (lf 828762948696850582) (lf 136903761928345) (lf 100065222246416)) (node (lf 87971601760398) (lf 106115557187765) (lf 1908965) (lf 136350046027806)) (node (lf 1384489) (lf 99740291233316286277107722) (lf 62129386946608) (lf 12885729344))) (node (node (node (lf 113261375897743) (lf 136355683172466) (lf 113261375897743) (lf 113261375897743)) (lf 106114751783057) (lf 5973385237) (lf 3260709)) (node (lf 6789122479188201341064) (lf 66524816023593) (lf 68725987057755) (lf 95667712540696)) (node (lf 35736342732817) (lf 35738154827808) (lf 62129454243913) (lf 105564793733166)) (node (lf 8560118009301034123400) (lf 14832738507) (lf 133605831098546) (lf 16643981379))) (node (node (lf 7674638247921714299016) (lf 12282405043) (lf 5973401671) (lf 3293509)) (node (lf 14698127515) (lf 9150449853405433594024) (lf 1008927827197329612) (lf 95667980976156)) (node (lf 123708011454623) (lf 1876173) (lf 59380809351242) (lf 12214362166)) (node (lf 1417261) (lf 114912858300615) (lf 991287) (lf 15369683030)))) (node (node (node (node (lf 109962438246537) (lf 131956428636256) (lf 109962438246537) (lf 109962438246537)) (lf 26391433527334) (lf 114912858316945) (lf 136905641238713)) (node (lf 14295474325) (lf 12416622741) (lf 136903762043093) (lf 3309941)) (node (lf 121508719730829) (lf 1548349) (lf 106993846205060452603936802) (lf 105563719991326)) (node (lf 1876149) (lf 14564270279) (lf 132507057873069) (lf 15369453626))) (node (node (node (lf 25840603750411) (lf 128658296356966) (lf 25840603750411) (lf 25840603750411)) (lf 35737416622097) (lf 133605092925651) (lf 1974465)) (node (lf 3246879176145877778452) (lf 101167352037526) (lf 50583642456138) (lf 113259361976336)) (node (lf 18144022470673) (lf 103916399599773) (lf 7047274595) (lf 12885426211)) (node (lf 3825606697) (lf 129207314800843) (lf 1990771) (lf 131954281152576))) (node (node (lf 97316511015053) (lf 132503030833297) (lf 14564368595) (lf 3326247)) (node (lf 7969822190145161576584) (lf 101717107974297) (lf 68725987057749) (lf 113259898847256)) (node (lf 53328528744465) (lf 12953559217) (lf 62129453998121) (lf 119858445107246)) (node (lf 58827831894059) (lf 15906513101) (lf 68727597867093) (lf 123159127523406))) (node (node (lf 1237141) (lf 16308936883) (lf 118761685926086) (lf 3162443)) (node (lf 120409073901723) (lf 9150449853405299277976) (lf 1008927826794610844) (lf 10469531676)) (node (lf 106113677893777) (lf 47834058006599) (lf 130307900334251) (lf 123157516910646)) (node (lf 3288702989) (lf 114363102478478) (lf 843863) (lf 133055269191766)))) (node (node (node (node (lf 2885902347) (lf 15435874405) (lf 2885902347) (lf 2885902347)) (lf 97318524510375) (lf 123709085573265) (lf 16711884985)) (node (lf 1237015) (lf 9002857885867424759956) (lf 123709622509721) (lf 3309943)) (node (lf 8117414157133615939724) (lf 68723839311931) (lf 128658297356515) (lf 119857371365406)) (node (lf 56628540203047) (lf 15638077641) (lf 1080994218402152620) (lf 133053390143546))) (node (node (node (lf 43433863667727) (lf 15436054630) (lf 43433863667727) (lf 43433863667727)) (lf 62126769446953) (lf 16309199059) (lf 3187075)) (node (lf 101715094462601) (lf 35737953558569) (lf 121510733373595) (lf 126453501706256)) (node (lf 35736342749209) (lf 864795044787683484) (lf 128108608413863) (lf 15435874339)) (node (lf 12416524455) (lf 128657491869899) (lf 134706483716307) (lf 13825065027))) (node (node (lf 114908697059465) (lf 8855301943827497320616) (lf 16443449557) (lf 3162419)) (node (lf 50029859676187) (lf 136902151184567) (lf 68725987057693) (lf 15369175064)) (node (lf 88521357631633) (lf 581699) (lf 132506789404873) (lf 126455514972206)) (node (lf 102816082665643) (lf 15906480269) (lf 136905641320629) (lf 128656685744206))) (node (node (lf 1269911) (lf 16308986035) (lf 1777753) (lf 3211609)) (node (lf 3394471143134332141588) (lf 32989308665882) (lf 53332488683600) (lf 123155772080156)) (node (lf 8265006124671490523280) (lf 127007486189767) (lf 129758144512170) (lf 128655075131446)) (node (lf 11879686315) (lf 53331750412365) (lf 2039929) (lf 14630559834))))) (node (node (node (node (node (lf 1161964990027087878) (lf 133055537627226) (lf 1161964990027087878) (lf 1161964990027087878)) (lf 11879686285) (lf 62127843434513) (lf 66528306077753)) (node (lf 1728691) (lf 3825639445) (lf 66526426882073) (lf 3178857)) (node (lf 121506572230797) (lf 103916399583387) (lf 15101305049) (lf 133051376877596)) (node (lf 368681) (lf 126458200129735) (lf 68727060930667) (lf 105565599039546))) (node (node (node (lf 112711552868493) (lf 16108003440) (lf 112711552868493) (lf 112711552868493)) (lf 96768768655502) (lf 132505178546321) (lf 68727262249020)) (node (lf 118208171548823) (lf 101717107957911) (lf 136903762026649) (lf 85771570872336)) (node (lf 720663361889681550) (lf 68723839311917) (lf 893029) (lf 128653464518686)) (node (lf 127005875364007) (lf 58829979639883) (lf 62129655578704) (lf 117660629778496))) (node (node (node (lf 95668115996815) (lf 133057014022256) (lf 95668115996815) (lf 95668115996815)) (lf 106114751783081) (lf 5973385299) (lf 3178789)) (node (lf 119309428007061) (lf 66524816023605) (lf 1810525) (lf 9664692240)) (node (lf 18143888220177) (lf 35738222010417) (lf 127008761233574) (lf 1015843)) (node (lf 15637815465) (lf 5436448781) (lf 134156727894194) (lf 15704342595))) (node (node (lf 114910844690577) (lf 63225878470707) (lf 9003002018649834406036) (lf 3195205)) (node (lf 102815008792731) (lf 136901614280857) (lf 121510733389981) (lf 136349643374616)) (node (lf 123705863954585) (lf 1679561) (lf 9150634525732254580904) (lf 11677958190)) (node (lf 128654538801323) (lf 43985767317518) (lf 991347) (lf 119861129461846)))) (node (node (node (node (lf 9740205152083657170950) (lf 15369764960) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 15906218125) (lf 101553310987325458780586000) (lf 16712114409)) (node (lf 12147957909) (lf 12685058227) (lf 66526963769369) (lf 3244397)) (node (lf 121508719763613) (lf 103366643826842) (lf 1013430876934635680) (lf 95668115193886)) (node (lf 1876137) (lf 7047159881) (lf 68727060930605) (lf 119859250413626))) (node (node (node (lf 25840603766799) (lf 16644874360) (lf 25840603766799) (lf 25840603766799)) (lf 62125695688749) (lf 63228026216531) (lf 2040033)) (node (lf 14429905047) (lf 101167352135846) (lf 9150593986187843240136) (lf 102264245534736)) (node (lf 87421510402190) (lf 106115557187757) (lf 1941733) (lf 10604216350)) (node (lf 3288670247) (lf 120410416455883) (lf 16175177905) (lf 15369502784))) (node (node (node (lf 1187857) (lf 16241361010) (lf 1187857) (lf 1187857)) (lf 132504104607919) (lf 7852499029) (lf 3309861)) (node (lf 7969714099905612644488) (lf 66524816023577) (lf 53332555816989) (lf 100065759117336)) (node (lf 53328528777233) (lf 35737886392352) (lf 62129454243881) (lf 11677491246)) (node (lf 1400875) (lf 15906480331) (lf 2007157) (lf 1015875))) (node (node (lf 7674638256168252850316) (lf 133602945179827) (lf 119311441748167) (lf 3342661)) (node (lf 120409073885339) (lf 9150449853405433594008) (lf 1008927827197329564) (lf 100066027552796)) (node (lf 88521223381137) (lf 1876181) (lf 59380809351210) (lf 113261912113206)) (node (lf 3288703019) (lf 114912858300559) (lf 942183) (lf 126458199326806)))) (node (node (node (node (lf 109962438312073) (lf 133055940280416) (lf 109962438312073) (lf 109962438312073)) (lf 26391433527310) (lf 123709085573321) (lf 136905641107641)) (node (lf 99516339658901) (lf 16443187381) (lf 119311441764505) (lf 3342709)) (node (lf 6936696433977169445004) (lf 35738222026805) (lf 106994141352965631956762658) (lf 10603749406)) (node (lf 125356406571176) (lf 15638012103) (lf 130307900154029) (lf 126456320278586))) (node (node (node (lf 43432789794827) (lf 131956831289446) (lf 43432789794827) (lf 43432789794827)) (lf 62126769446959) (lf 14430150867) (lf 1843393)) (node (lf 84122774184073) (lf 100617260679318) (lf 50583642456090) (lf 117657408552976)) (node (lf 35736342749213) (lf 106115557138589) (lf 7047274535) (lf 13825064995)) (node (lf 7046832169) (lf 119860593524939) (lf 7852679267) (lf 133053792796736))) (node (node (lf 114908697059469) (lf 106114751733905) (lf 14832804051) (lf 3162411)) (node (lf 7969822190145161560200) (lf 136901614297269) (lf 53332555767837) (lf 117657945423896)) (node (lf 53330676293657) (lf 12953526449) (lf 108807456308923179341512744) (lf 123156980039726)) (node (lf 90067113590792198824411146) (lf 14027432077) (lf 68727597867061) (lf 13825253454))) (node (node (lf 1269909) (lf 12550856883) (lf 118761685926038) (lf 3244363)) (node (lf 14698373275) (lf 1531963) (lf 1843297) (lf 113260167282716)) (node (lf 123705863938193) (lf 56630687948871) (lf 130307900137643) (lf 12214640694)) (node (lf 7315267629) (lf 114363102445710) (lf 843831) (lf 136353804124246)))) (node (node (node (node (lf 5033385995) (lf 15436914790) (lf 5033385995) (lf 5033385995)) (lf 97318524477583) (lf 132505178595473) (lf 136904835801273)) (node (lf 10671562903) (lf 1499191) (lf 136903762043081) (lf 3342711)) (node (lf 8117414155484147122316) (lf 68723570860085) (lf 133056343867619) (lf 123155906297886)) (node (lf 88859811120682653817520134) (lf 14027399305) (lf 1067481769849749676) (lf 136351925076026))) (node (node (node (lf 96217938927759) (lf 131957099724906) (lf 96217938927759) (lf 96217938927759)) (lf 62126769446929) (lf 133605361377491) (lf 3293443)) (node (lf 119309428007063) (lf 35737953558553) (lf 120960977617098) (lf 128652524994576)) (node (lf 53328528793625) (lf 864795044787617948) (lf 127008828350631) (lf 15704342563)) (node (lf 11342766217) (lf 1679437) (lf 134706483716275) (lf 14362001475))) (node (node (lf 97316510998665) (lf 8855234388183685070992) (lf 14564368533) (lf 3211577)) (node (lf 50031738724379) (lf 101717107875993) (lf 123709890978005) (lf 126454038577176)) (node (lf 106113677910173) (lf 614467) (lf 132506789404841) (lf 128654538260526)) (node (lf 129204361732267) (lf 8707854109071898132620) (lf 134706483601589) (lf 131955220676686))) (node (node (lf 1466519) (lf 1482805) (lf 53332287348821) (lf 3318163)) (node (lf 3394471143134332141580) (lf 32989308600346) (lf 53332488683552) (lf 15369207836)) (node (lf 319523) (lf 127008023060679) (lf 1062978719843958954) (lf 131953610063926)) (node (lf 12684992683) (lf 53331750412361) (lf 8121131065) (lf 15369715802))))) (node (node (node (node (node (lf 4764803079) (lf 136354072559706) (lf 4764803079) (lf 4764803079)) (lf 15906250925) (lf 62128917192781) (lf 66528305946681)) (node (lf 945853788618670228) (lf 7852204085) (lf 53332287332377) (lf 3211625)) (node (lf 121508719730843) (lf 102816351084699) (lf 15101304993) (lf 136349911810076)) (node (lf 10773348927599370633250) (lf 1646665) (lf 62129722712141) (lf 12482797626))) (node (node (node (lf 112161729937549) (lf 16241279077) (lf 112161729937549) (lf 112161729937549)) (lf 96218677297294) (lf 8855446076609906966728) (lf 68727262117948)) (node (lf 118209782161559) (lf 101717107859607) (lf 123709622395033) (lf 86871082516496)) (node (lf 87971601793174) (lf 68723839311901) (lf 958565) (lf 131951999451166)) (node (lf 100067236446375) (lf 99739700883462732043010058) (lf 62129655578672) (lf 119859653066816))) (node (node (node (lf 113260302041231) (lf 136355548954736) (lf 113260302041231) (lf 113260302041231)) (lf 97318524493969) (lf 6241853525) (lf 3195173)) (node (lf 119309428072601) (lf 66524279119897) (lf 53332555817045) (lf 85772107743256)) (node (lf 35736342732825) (lf 35738154893360) (lf 1908841) (lf 100067235512366)) (node (lf 12416524425) (lf 7315628109) (lf 134156727763122) (lf 16107044931))) (node (node (lf 6493974569610265067656) (lf 11289920813158069854242) (lf 1761367) (lf 3227973)) (node (lf 120407194837147) (lf 106115288604825) (lf 123709890928797) (lf 10201563160)) (node (lf 106113677910161) (lf 1745097) (lf 9150666052578913616040) (lf 102266795671606)) (node (lf 128655344107691) (lf 43985767284750) (lf 991335) (lf 123159664394326)))) (node (node (node (node (lf 92919001391241) (lf 126458870415456) (lf 92919001391241) (lf 92919001391241)) (lf 8707709976289488486540) (lf 123709085573325) (lf 16712114393)) (node (lf 14295441557) (lf 16443154611) (lf 103972048106303450790821912) (lf 3285391)) (node (lf 121506572181645) (lf 103366643761306) (lf 1859683) (lf 100066161770526)) (node (lf 1482925) (lf 5973286921) (lf 110016824868412175078228012) (lf 123157785346106))) (node (node (node (lf 43432789811215) (lf 1015909) (lf 43432789811215) (lf 43432789811215)) (lf 35737416622121) (lf 12470512451469814947906) (lf 2040001)) (node (lf 118209782210711) (lf 101167352135830) (lf 9150593986187708924056) (lf 105562780467216)) (node (lf 1318945) (lf 106115557187741) (lf 2007269) (lf 12214255651)) (node (lf 3825541159) (lf 129206509478091) (lf 16175145137) (lf 126456722931776))) (node (node (node (lf 2951695242168969052168) (lf 16644014200) (lf 2951695242168969052168) (lf 2951695242168969052168)) (lf 132503030849681) (lf 6241820693) (lf 3326245)) (node (lf 7969822190145161576596) (lf 94300641405253634983526424) (lf 68725718605909) (lf 102264782405656)) (node (lf 53330676293661) (lf 292766964886405152) (lf 66528037642313) (lf 113261375242286)) (node (lf 32438747504683) (lf 13758980237) (lf 68727597867123) (lf 117661569302606))) (node (node (lf 7674638256168252850312) (lf 12550840499) (lf 119311441649815) (lf 3162439)) (node (lf 12550660251) (lf 9150418326558640242840) (lf 1008927827197264028) (lf 102265050841116)) (node (lf 106113677893785) (lf 125358554317000) (lf 59380809154602) (lf 117659958689846)) (node (lf 4094009387) (lf 113813078204559) (lf 942167) (lf 128657222615126)))) (node (node (node (node (lf 2885804043) (lf 136354475212896) (lf 2885804043) (lf 2885804043)) (lf 26391433494542) (lf 132505178595529) (lf 16712016089)) (node (lf 117108525703317) (lf 12685058197) (lf 123709622509769) (lf 3252619)) (node (lf 8117288054694580748428) (lf 35738222026797) (lf 106994141370980030466244642) (lf 113260301500446)) (node (lf 1368103) (lf 13490512009) (lf 132507057627309) (lf 128655343566906))) (node (node (node (lf 25840603750407) (lf 133056342933606) (lf 25840603750407) (lf 25840603750407)) (lf 62125695688721) (lf 133605361361107) (lf 136355549806784)) (node (lf 101715094462613) (lf 1515577) (lf 50583642390554) (lf 119856431841296)) (node (lf 53328528793629) (lf 106115557073053) (lf 128108608643271) (lf 14362001443)) (node (lf 7046897705) (lf 128656686547147) (lf 7852679219) (lf 136352327729216))) (node (node (lf 88520417992841) (lf 132503030800529) (lf 16443416787) (lf 3244331)) (node (lf 1269787) (lf 106115288719529) (lf 68725987057741) (lf 119856968712216)) (node (lf 53330676293649) (lf 12953526433) (lf 108807751456828358694338600) (lf 11677769774)) (node (lf 90068884478223274941366282) (lf 15906611405) (lf 112434528969722038816768052) (lf 15369617486))) (node (node (lf 1466517) (lf 133603213631667) (lf 118761685827734) (lf 3244369)) (node (lf 981886983952629915) (lf 33539064422427) (lf 53332555800657) (lf 117658213859356)) (node (lf 106113677861009) (lf 98531217821732469624815622) (lf 129207851638955) (lf 15369420854)) (node (lf 7315365933) (lf 113813011087502) (lf 712759) (lf 14362312790)))) (node (node (node (node (lf 5033517067) (lf 15704342629) (lf 5033517067) (lf 5033517067)) (lf 96218744414351) (lf 123709085556881) (lf 1121530463204868280)) (node (lf 12282175639) (lf 3825655859) (lf 119311441666201) (lf 3187075)) (node (lf 8117414157133615890572) (lf 68723570860077) (lf 133056612303075) (lf 10604027934)) (node (lf 100617059377319) (lf 15638143177) (lf 1080994217999302828) (lf 12483264570))) (node (node (node (lf 113810124972175) (lf 133056611369066) (lf 113810124972175) (lf 113810124972175)) (lf 106114751783085) (lf 14698602707) (lf 3326211)) (node (lf 119307817394325) (lf 66524816023607) (lf 120960977617050) (lf 131951059927056)) (node (lf 35736342749201) (lf 851282596235411612) (lf 127558852821190) (lf 16107044899)) (node (lf 15637749927) (lf 5436448843) (lf 134706483585203) (lf 14630469699))) (node (node (lf 114908697043081) (lf 8855301943827363070096) (lf 16443482325) (lf 3277117)) (node (lf 32437673615371) (lf 136901614297257) (lf 123709890977997) (lf 128653061865496)) (node (lf 123705863954589) (lf 680003) (lf 136904835915977) (lf 131953073193006)) (node (lf 129205167038635) (lf 1695823) (lf 1117027414004498644) (lf 133054732320846))) (node (node (lf 1728663) (lf 3825639475) (lf 53332287348809) (lf 3162467)) (node (lf 121506840682651) (lf 32438948806682) (lf 53332488618016) (lf 126454307012636)) (node (lf 352291) (lf 127008023109831) (lf 129758144315562) (lf 133053121708086)) (node (lf 11611234445) (lf 62127843434569) (lf 8121032761) (lf 126458467762266))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1d52428c43d08e5 0x163a429c6b9046e 0x8f43a548558a4a 0x8d43574857846e) (w 0xf8a42bc8570d52 0xe641b748598802 0xfdc1c883f290b7 0x217e119834c90bb)) (q (w 0x1b82430c48d0db9 0x218e4238813091a 0xfca432c07b0619 0x21a602088678826) (w 0x218641c8861101d 0xc32435c23d0699 0x3843c7486d81ae 0x21c61cc84ae90df))) (q (q (w 0xdba439c5190a7d 0xb341a64875893e 0x21e60a1850090ef 0x21ee41a840b0d75) (w 0xaba43ec3b30979 0x6fc2b3487f856e 0x220e1e4885a9103 0x10641b7488587ea)) (q (w 0x9e415748878826 0x14f415a4889813e 0x1a32445c2790b96 0xd8c2c786670d2e) (w 0x22360f082268b1f 0xd32447c277055d 0x13343814891846a 0x38c09448939006)))) (q (q (q (w 0x225e18c8702912b 0x2266095807b0251 0x226e1a483190df1 0x227638681e10e21) (w 0x227e20581530a01 0x22862f385e90fd9 0x228441c85f30fe9 0x228e07884be9143)) (q (w 0x22963b185e90ea1 0x229e2f485f70f01 0x229c3fa85eb0edd 0x221644283f69153) (w 0x22ae2f385eb0ef1 0x22ac3c085f51071 0x150c0e482ac9157 0x74c10a48ad8346))) (q (q (w 0x50c09f86b8915f 0x22ce24085009163 0xd3428086090b55 0x22d60b4812a8c13) (w 0x99c322869f0cb5 0x2bc0964267830e 0x11d422d85c28cb7 0xc6c1a348b78866)) (q (w 0x22ee14a85e29173 0x189245ec2350425 0x23062ea88bf863a 0x230e11885510b4d) (w 0xe661c8839908ed 0xd22462c31310d9 0x6942a048c78636 0x232e052812a9193))))) (q (q (q (q (w 0x1c343a880a5024d 0x233e0218128919b 0x23463a380430ed9 0x234e07480eb0f19) (w 0x193c1b186410cd9 0x235e1bf83f091ab 0x1d5243ac49510e9 0xdba46cc7d30086)) (q (w 0x98417d48db881e 0x1fdc2f4884e91bb 0x1f842f5876c91bf 0x1e942fb876891c3) (w 0x1c3c2fb871891c7 0x1dbc15f87f491cb 0x17dc3c148e78f4a 0x23ae0d282b491d3))) (q (q (w 0x1dcc3b784810f01 0x1ea415f881691db 0x1a8432348ef8ee6 0x205a478c1870cba) (w 0x652479c7e70bd2 0x198c1b148f58fd6 0x23e6418819491ef 0x23ee3c585e90f39)) (q (w 0x23f638c85e90e55 0x23fe24d84a91151 0x240638785eb0e55 0x19060c386410c9d) (w 0xa161b182850cda 0x193e18780810615 0x274093490383b6 0x1712483c0ef120b)))) (q (q (q (w 0x10fc23a49098a5e 0x24360f082209217 0x4b2487c1e10afd 0x17943da49118086) (w 0x17ac3db49138f6e 0x17ac40b49158ed2 0x17bc3da49178ee6 0x2ac09349198f4a)) (q (w 0x247628c857a9237 0x172a48fc0f1024d 0x10b425a49218a32 0x6842ae85429247) (w 0x249e0d28542924b 0x1c22494c1a5044d 0x1e6a495c31b0632 0x1d92496c7050632))) (q (q (w 0xb3a497c6eb064e 0x24c641588f191e2 0x24ce294852f0b85 0xebc0ee85950af9) (w 0x24d621a84748afb 0x17b43f94937892a 0x9a418549398be6 0x9d4157493b8656)) (q (w 0x1d8a49fc09f127b 0x1fe24a0c7510902 0x250e37d881909a2 0x25160fe820b0afd) (w 0xbf24a3c3270691 0xbb24a4c32103a6 0xbea176c2f10316 0x16142b6426584ca)))))) (q (q (q (q (q (w 0x2940ac812685e3 0x6240c782ea9297 0x253e2c28622929b 0x16724a8c0e3024d) (w 0xa44186459d8a5a 0xc8431449538516 0x255e0e9821892ab 0x1caa4acc69f0c71)) (q (w 0xc4c186495b8b9e 0x257e1d0801292bb 0x189a4adc95b0e59 0x18e400249618642) (w 0xe441c246398c76 0x258e2c286288c77 0x18ee1fb863b07e5 0xd224b2c1fb03cd))) (q (q (w 0x8a41a649678626 0xaf415f86e492d3 0x1e740e9876292d7 0x25be20b836e92db) (w 0x188a4b8c19b0431 0x160c3144973898a 0x1476294851c92eb 0xd224bbc2bf0699)) (q (w 0xafc38949798632 0x25f6015821492f7 0x49a4bfc5830b51 0x3d425f498180fe) (w 0x7f410182229307 0x140e2058502930b 0x19e6331869f0cf1 0x198c339c69f0ce5)))) (q (q (q (w 0x130a1d3c363074e 0xe540e549878766 0x8cc35f4989872e 0x262e10882350ebe) (w 0x12f44c6c0830981 0x26460e98212931f 0x1eda4c9c8570b51 0xe4c1c142c18582)) (q (w 0x11da4cac47908ea 0x266624b899786f2 0xbca4cdc08308f1 0x10f4261499d852a) (w 0x26862c285a8933f 0xaba4d1c50b024d 0xfda4d2c1a90376 0x137c26049a786fe))) (q (q (w 0x26ae26f836e9353 0x1bc24d6c4df0979 0x11641b749af8642 0xf441cc84751363) (w 0x26ce03d84748733 0x3c409649b5897e 0xe4c23a49b78156 0x124424b836e9373)) (q (w 0x26f604184749377 0x12fa4dfc18905e5 0x160c31149c18796 0x271622a836e9387) (w 0x1eda4e3c4dd1355 0x20c09349c98c5a 0x169a4e6c4751397 0x18b43d449cf8a92))))) (q (q (q (q (w 0x274e287856a93a3 0x15024eac5850b49 0x105446d49d7834e 0x236e02183f6882b) (w 0xad24ecc1bb0351 0x49c04089db934a 0x256433149dd8152 0x178a4acc363000a)) (q (w 0x9dc15a49df8532 0x278e13b831093c3 0x16a246ac8d5030d 0x173431349e5880a) (w 0x27a6268862893cf 0xe0228dc5290a35 0xda427749eb8726 0x102c28044ed89da))) (q (q (w 0x27b621e847489df 0x12fc4f7c45f0b85 0xc641a549f1886e 0x27d60b2890693e7) (w 0x11e24fbc3b307e1 0xb435549b99372 0x27ee26284fc93f3 0x172a4e0c9c10985)) (q (w 0x14f428e49fd84ee 0x280613582ae93ff 0x150a501c31b05f5 0x11d2502c39b0722) (w 0xedc25e4a078932 0x282e20083e49413 0x522b5c5850ad5 0x283e0e38a0d872e)))) (q (q (q (w 0xdba508c0e1096d 0x12da253c4a70946 0x15c2509c3a501b6 0xa641854a15874a) (w 0x100c2804a17851e 0x286e0ad88989433 0x11e250ec01500e1 0x132c25b4a1f86fe)) (q (w 0x288e31a83409443 0x1712512c1610255 0x10242d24a2784ee 0x39c094454b8a96) (w 0x28ae21e87529453 0x17640ca85930acd 0x10042d24a2d8bba 0xbc20183e4945f))) (q (q (w 0x28ce26684fc9463 0x28d60d1855d0a81 0x13f251bc3fd0a01 0x132c27e4a39891a) (w 0x28f609e86ca9477 0x1344189811d0dd5 0x188a51fc6230c4a 0x136c27e4a418996)) (q (w 0x291626587649487 0x291e2e68a410ec9 0x1d52336c66d06c5 0x2b423a4a47948e) (w 0x292e13c85c69493 0x171c526c07d08e9 0x1d6a527c5d90926 0x5541a44a518bce))))))) (q (q (q (q (q (q (w 0xfe427f4a538636 0x295e528876294ab 0x17cc3ad4a4f949e 0x132c27d4a598ea2) (w 0x293e5278a5894b7 0x1d4252ec5e70ec5 0x20425f4a5f8be6 0x298e097812894c3)) (q (w 0x299619080dd05f5 0x13f2533c3f90b49 0x18bc3a54a6982aa 0x280e0708a0294d7) (w 0x2902536c3f909f5 0x53c27e4a418b9a 0x29c60a1834894df 0x69a539c30b0e91))) (q (q (w 0x28b453ac54104f2 0x291a516c5190312 0x1d4c516859f0c62 0x172c3ac83690b06) (w 0x28b652785190b86 0x28b4523c08113e1 0x28b652785190b96 0x188a527c38308e5)) (q (w 0x17d43a34a778b9a 0x1c3253dc75b14f3 0xfc253ec6a9007e 0x9e453d4a7f870a) (w 0x2a0453b85c69503 0x2a063b284cb0b06 0x1692541c4010b51 0x11ec27e4a858a8e)))) (q (q (q (w 0x2a2613d81e2950f 0x2a2e3ad862d14b9 0xab2540ca810eaa 0x12f43a94a8d8352) (w 0xdbc1eb83cd1502 0x1602540c759145a 0x2a0428c85cb1512 0x28b41b783cd0b2a)) (q (w 0x110453f4a2d8eb2 0x1d2c18d82f89503 0x16043a4862f039a 0x28b413085c104ee) (w 0x2a4607084b4951f 0x18a4189831b14e5 0x1d2c52085c50ae6 0x132c53d8a8f0c5e))) (q (q (w 0x1d3a520c5830eca 0x160c1e98a81145e 0x29043b18549145a 0x29ce3ad875f0eaa) (w 0x28bc3a78a6714fd 0x1524539836f0866 0x1d643af8a410ec6 0x1d543ad8a2d0b06)) (q (w 0xdbc2198a5e8a93 0x28b43ac85490b22 0x132c25945498eb6 0x15241d187651483) (w 0x15263aa8a2d0856 0x1524539c4430ea5 0x198a2a4c62d145a 0x198e1b1867f0d3e))))) (q (q (q (q (w 0x15263ad854914b9 0x12ca52ec43b06dd 0x7041594a7b8746 0x2a3e16b82ac9503) (w 0xaba549c40109f5 0x68c2a04a9580fe 0x171254cc561152f 0xd8a54dc5db04da)) (q (w 0xe0429f46678cce 0x14fc4408544953b 0x17142e68a3e9103 0x20c04280790eca) (w 0x1d641b783d707b6 0x152428c8a2d0b06 0x28b45398a2d0876 0x28b60aa85008a93))) (q (q (w 0x28fe2e3860f08e9 0x1d6c53c8279015a 0x2a7e26584fe94e7 0x2ac0508a3d0e19) (w 0x2a8607082fe947b 0x26b2539ca7314b1 0x6fc2b149ad8762 0x176c13685c69547)) (q (w 0x19ae3358362954b 0x178a52bca7314ad 0x29ce2e185cb051e 0x29f2553c5db0b8d) (w 0x1baa53ec14302ae 0x53c466870d01c6 0x2336233812f0286 0x12da33cc67906c5)))) (q (q (q (w 0x25c2324aa981ba 0x2aae2488a4e88cb 0x1d1a556c07d024d 0xed42bc4aaf84f2) (w 0x2ace07781269563 0x275a55ac32f0619 0x78c13c81890ace 0x172c2e185d904f6)) (q (w 0xc040fe81e2956f 0x1d643188ab69573 0x2adc3168a72956f 0x295c48e85190eb2) (w 0x291c2e54ab78a92 0x11ca523c369076a 0x2af64528abb86fe 0x170c22d85d9148e))) (q (q (w 0x295c2a485190af2 0x22041b88858948f 0x2afe3a7875f0eb2 0x183c3068a4d1539) (w 0x18362e585c3157e 0xebc306862b14e5 0x2adc3aa8a4706de 0x14642bc83a30eb2)) (q (w 0xd22306c54914ae 0xdc41f34a47859a 0x2ade15e834c94af 0x17822efc52f0bbd) (w 0x14bc45d45e18a5e 0x178e29785e29177 0x159a2b1c52b0ac5 0x14b42cf45678a56)))))) (q (q (q (q (q (w 0x166629685988b3f 0x15922cdc52d0b35 0x117c4ef45658a56 0x75e0bf81d693bf) (w 0xdda2aac5230aa9 0xd741d5437786b6 0xea61ae83a88757 0x155a0ecc17f03b1)) (q (w 0x149c2eb45578a46 0x10be1af842e8baf 0x6720eac17f03a9 0x60c28a419d82fa) (w 0x144e0c185128a2b 0x24da28bc1830a2d 0x60413349378142 0x99e3a189308303))) (q (q (w 0x1231ec63d0009 0x19140c340058c7e 0x191632381868c7f 0x61a323c649030d) (w 0x19340c346498c96 0x192e3328362830f 0x17e21b1c66906c5 0x1a6c2fc464d8d32)) (q (w 0x17e634e85f88ccb 0x19ba334c69f0cfd 0x1a7c328466f8d3e 0x195634f86548ca3) (w 0x192a322c6a10c89 0x1a5c323464b8d42 0x199e34b86668c8f 0xd8a324c68f0c91)))) (q (q (q (w 0x19f431e43638d1e 0x19ae33e866a8c7b 0x1962329c6610ca5 0x198400246598cc2) (w 0x14561b08514800b 0x145a289c3610a25 0x148428a451786c2 0x144e29085128a2b)) (q (w 0x147a28bc5210a2d 0x14bc4ef451f8a52 0x19f60a08a188cc3 0x183233fc9d90569) (w 0x1a5e52c868f8882 0xa640f180830619 0x2142e285e3031e 0x1d6452e83690c5a))) (q (q (w 0x152428c891d0c1a 0xe9425946978d2e 0x1a6e03f89da8d33 0xc4418681fd03c9) (w 0x12d234fc0830d3b 0xc6c1a546a1918a 0x27661d284b89263 0x27ba4efc0850b89)) (q (w 0x115c2e549ef88aa 0xe942b54a198b8a 0x2afe2b5875e94b3 0x24bc3144ac18eba) (w 0x161426284e71587 0x18c455f4ac58eca 0x1c3255fc75d0eca 0x27f405787491406))))) (q (q (q (q (w 0x286413085eb0e8e 0x229423a8abf0a1e 0x1d8c5048753074a 0x1d3c56287650c5a) (w 0x18d43a586310ebe 0x1a5c3ae875906de 0x2b16287856a957f 0x2202563c75d0ebe)) (q (w 0x1d4c1d28ac70702 0x18b43ac84370866 0x2a2c318874f0eca 0x2292563c6970eba) (w 0xdbc5638abf0922 0x190255fc62d0eb2 0x18b455e4ac7864a 0x171c2fb8aae957b))) (q (q (w 0x2af4248845b0ea2 0xdbc5458abf0876 0xc844f44aaf8eb2 0x2afe2688a12957b) (w 0x264e1fc841f1325 0x2796354885713c9 0x2b0a564c69f0b8d 0x2792561c4c509d2)) (q (w 0x24bc4f449e582ea 0x14344f2892f8dd6 0x1d7c2c289931586 0x2abc31a86310e96) (w 0x22924c9c6970eba 0x279620783cb11ae 0x21da497c92f0e95 0x5c40ba86cb10ae)))) (q (q (q (w 0x4bc3b1874b125e 0x1d7c2c289e50a1a 0x103c31a86310c5a 0x2abc54589930e9e) (w 0x2962497c6970eba 0xc9c31449938a1e 0x279631a874b09a2 0xe8c1d288d70e9d)) (q (w 0x8040ff83dc93d3 0x9dc18581e50776 0x2b0e25883490626 0x1d1c56188c70e91) (w 0x1d8c166813b0bd6 0x2ac4d1474987be 0x2b2e56288809587 0x2b2a561c0e31585))) (q (q (w 0x1c343a4874f06fe 0x126c36589e91586 0x1d2c4f286eb114a 0x18d431685090a0a) (w 0x24bc5578a8b0eb2 0x1a5c3ae875f0b0a 0x24be21585c68e93 0x1d263b286310e91)) (q (w 0x279613c80a9055d 0xf9243fc26110fd 0xe8c4e949e98746 0x229421e84bd14e6) (w 0x18c43b2875f0b0a 0xda434b875d0eb2 0x2abc3a4875309be 0x110423c46978c5a)))))))) (q (q (q (q (q (q (q (w 0x2a2e1bf80ab0e93 0x189a557c0dd0969 0x173c2688ac3864e 0x2b3605481269597) (w 0x1d84567c5e50ec5 0x2b4e2f2876095a3 0x160456ac2010b3d 0x130256cc57915af)) (q (w 0x4c0684adb8766 0x2b7e0b288ca95bb 0xf8a570c5850c49 0x13444b04ae3874a) (w 0x16342c588d495cb 0x2b9e15b89468b1b 0x2b62574c5ef0ea1 0x10ac23a4ad98766))) (q (q (w 0x1a6e042869a95d7 0x2bb608f80750235 0x10ba577c37108f1 0x29ec2bc442f8cf2) (w 0x2bc621586988cf3 0x2a4c3af4af38eba 0x2e005837695eb 0x11d24acc03912b1)) (q (w 0x10ac2594af7814a 0x1464215867895f3 0x173c31146798c1a 0x2bf646686ca95f7) (w 0x2bfe1b8842b08e5 0x11dc580c07f08e5 0xdf42ad853e9607 0x2bf60aa8afc960b)))) (q (q (q (w 0x2c1e319874b09fa 0xaba584c37d0a7d 0x29c16c8475010a 0x23343a585eb0e8e) (w 0x11ec3af840109fe 0x1d8c24686cb1282 0x2c2e28c8b04919b 0x1a3a586c2d3055d)) (q (w 0x2c1f1468f9616 0x1a3c579400b87ca 0x1d6c3a380a708ea 0x1b2c46685e70bd6) (w 0x1d8c23d8941091a 0x2a4c347cacf0ec2 0x2bce28c8a72919b 0x23343af8b071149))) (q (q (w 0x14642bc468f8d1e 0x2c3e0538476919b 0xf8a347ca450d1d 0x12fa522c3c30782) (w 0x260425f4b1181d6 0x16441d885789303 0xf8c00c83aa9627 0x324034401987ce)) (q (w 0x12bc15883cf018e 0x14f435488831412 0x19f422d85190726 0x12c2e385cb08f2) (w 0x3c404080ad0e1a 0x10f425e84bf1366 0x17943ad87470ec2 0xf7c3ac85e70bd6))))) (q (q (q (q (w 0x229426284f50ec6 0x26d233ec68f0ea6 0x11ec56989b3887a 0x1d8c26288a50cfa) (w 0x1a2a33ec68f0ea6 0xdf4239468b8c82 0x19f45838af4936b 0xe7c239467d914a)) (q (w 0x2b4e306837d10e6 0x1d1c3b080a713d9 0x123436585eb0bca 0x1d4c33e847b1282) (w 0x72a33ec7630d1e 0x4f4280468f801e 0xd942cf4af58802 0x23342c085490402))) (q (q (w 0xe542a04b078a32 0x10042804b158a8a 0x2c6615b8348962f 0x2ac258dc2990bc5) (w 0x2c7628c88cd0796 0x216258fc43f1305 0x9ec1884b218746 0x2c9604082ae9647)) (q (w 0x35c46e4b2780f6 0x22e2594c4bf0b8e 0x189a595c23b0596 0x21434f46078c0e) (w 0xb2c11d83468d3f 0x189c2ea85d30b1a 0xdf458145d38c52 0x2cbe2208472965b)))) (q (q (q (w 0x1d8c2f3875b06fa 0x22945688697092e 0x19f633e875515a3 0xab2598c3a30981) (w 0x1cc06a4b3384ee 0xe941f24b3581a6 0x1a563208694966f 0x1baa59cc4db09fd)) (q (w 0x18ac33e4b3b81ce 0x2cfe2f78760967b 0x2d0627284e306dd 0x53c37580e71209) (w 0x4bc386862f0e96 0x16041eb8ad49687 0x10fc25f4ad58af2 0x13fc26d86eb01ce))) (q (q (w 0x2cf43af84010e1a 0x28f40934b458eca 0x2d14078812f168f 0x100427f4b458e1a) (w 0x131459e875f1693 0x1d5459f8751168a 0x5545a186ca968b 0x1c325a1c62f0e96)) (q (w 0x2d1e0978751168e 0x1d5433e8b431689 0x6433988f69687 0x2d162f6875a8033) (w 0x1baa5a1cb430ea5 0x56c4c04b4b9672 0x11ec280498181ce 0x2d3e315875e969b)))))) (q (q (q (q (q (w 0xac52b4b518802 0x220a5a9c12d08ee 0x16442bc4b5588a6 0x1274249836e96af) (w 0x16042ca81e296b3 0x157c29f4b5b8af2 0x2c262af8b0896bb 0x2d7e269847d09f5)) (q (w 0x2d8629f83931539 0x2d8e25584a506dd 0x216a4acc03512b1 0x29aa42dc45907a2) (w 0x100426284ff0286 0x29ae33e8b3d0ebe 0x2d2c59ec43f1621 0x1d44317874b0286))) (q (q (w 0x18ac3af84010bde 0x1d4c33e87650ec2 0x13ea5a5cb430eaa 0x29ac5a54b6596a2) (w 0x752535cb430eaa 0x19f20eac63f0caa 0xad2535ca6b0c5a 0x2bf427f4b4384ea)) (q (w 0x1d7c3a5840115fb 0x1d445a5c62b0c5e 0x1d94265867d167e 0x19f4316875514d6) (w 0x2cfe20089d494d7 0xaca5b3c5590ebe 0x183229cc61d0a72 0x14641c98b6108da)))) (q (q (q (w 0x132c5b24b6990e6 0x1834515867d08f6 0x1d6c2f98751093a 0x29ac1ef861716d2) (w 0x152433c460d8cfa 0x15263b284cb0abe 0x1d942658b4b0cf9 0x15243ad8a5f0cf3)) (q (w 0xaba2a4ca6b0cfa 0xdc45904a2b9632 0x17cc3ad8873160e 0x1d2c2008afd0ea2) (w 0x1524315862f0ebe 0x1d94535867d0996 0x1d6c0568a788a93 0x297e21e8ad308ea))) (q (q (w 0x9e453cc4430b95 0x1d1c3ad851915a7 0x297c3a885f70be6 0x1d9430685490ea6) (w 0x28822a4ca6b0eaa 0x11ac42c460d81c2 0x1d44315875f1526 0x19f43b284cb0cf2)) (q (w 0x15243aa875d074a 0xf5c1e684bc8cf3 0x19f423d8b6494bf 0x2d445a64b078eaa) (w 0x1b2c073870d027a 0x2c8621e84a1097e 0x2a12331c6630a29 0x1d742c287550802))))) (q (q (q (q (w 0xe8c2b54a858a92 0x143c221875d097a 0x1d6c1ef8a8516c2 0x1bac59087510be6) (w 0x1d4c58384c509b6 0x29ac3aa85490cf2 0x19f43b28b4f0cfa 0x18bc57e874a950b)) (q (w 0x2bf64d984c50802 0x2d3a583c3d106dd 0x120c5164afd95fa 0xb8416d86cb0e96) (w 0x19f42a38b66945b 0x9dc1864b218eb6 0x28b6516867c9697 0x16f45a8c07b055d))) (q (q (w 0x282425f8365153a 0x17dc3a3897307be 0x16143a885f30eb6 0x187c22185cd0eba) (w 0x1d1c5908401145a 0x2bf43a885f30bee 0x1d743b2867d14d6 0x1d4c542867d169e)) (q (w 0x15263aa85490cf2 0x16f62ed82710b8d 0x2a3233cc9df0b85 0x18b42a4497384ee) (w 0x2b544c745498cfa 0x1c3459d8b468cfb 0x14fa516c13d0292 0x28f40954a6b86fe)))) (q (q (q (w 0x54c38686a9007e 0x1b2c51d812f027a 0x1d3c574847b0942 0xfc0944a858a92) (w 0x1bac35480e7153b 0x4f40a481530e1a 0x7c1d34afd825e 0x2a165428760874f)) (q (w 0x1aa42558b411301 0x55c36586eb0e1a 0x1d6457e814f0286 0x1d2c542875309fa) (w 0x1d3c23d862f0eca 0x24d2255c7550a92 0x8040f149818156 0x117c22b887c950b))) (q (q (w 0x2c861bf8b0295fb 0x12ac2a4874f168a 0x286c35444ab8ec2 0x50c0ab86eb0e1a) (w 0x2ba2354ca7d029e 0x19f2255c7610956 0xa64186467d8766 0x29f65a084c09437)) (q (w 0x2c0a59dca3d08ed 0x12ac5674b4586f2 0xebc5ab44ab8ec2 0x2d1e49b836e959f) (w 0x26361d9898d10f9 0x10c45a7c0ad143d 0xe7c1d6836f034e 0x6fc3ac8b2111ae))))))) (q (q (q (q (q (q (w 0x23e047808696af 0x11e25b0c5cf0c4d 0xe8c2598a3d0856 0x21d459d4a3d87e2) (w 0x1b2c3ac83f1075a 0x19023acc467145a 0x602516c2390476 0xe8c1f94b3b84fe)) (q (w 0x18bc354874a96cb 0x15243a7875509fa 0x19ac34985d68d53 0x1aa635487628d27) (w 0x28f25b3c3cb1361 0xdfc27e84fb07f2 0x28f63aa85490e9e 0x1d4c27e8a6d0eb1))) (q (q (w 0x1d3c3aa837f147a 0x1aa42fd88a50a92 0x2222354c6a914a2 0x17dc3a3875985c2) (w 0x2c843a884830d96 0x1d8c2a4874f08f6 0x1a5634a85d6947b 0xa2614484490d25)) (q (w 0x170a524c4411491 0xa243114a518bb2 0x29243a842898c52 0x11ec2fa85f30e8e) (w 0x2740664a6d8eb6 0x3d42614b698116 0x28f45364b6b8886 0x12ae35484ab0eaa)))) (q (q (q (w 0x1d6c3a3837f161d 0x123436585e70bd6 0x1d3c23d85fb1282 0x12ac3aa86a90a92) (w 0x1aa61d788668957 0x25ba365c3af07e1 0x110423a48678822 0x25be1dc88d69283)) (q (w 0x28f61b283690959 0x2d5a4e2c3cb1389 0x29ac2a2854714ce 0x152c1d34a6786fe) (w 0x1d5c2888ac10ada 0x1d7c2c285490e9a 0x156453543a78eba 0x17b43b1875b0a97))) (q (q (w 0x13144c645598bca 0x1d5425584cb0ea6 0x1d6a3abc5490e9e 0x147c1d3858514ce) (w 0x15243a787570eba 0x132c3a984d709a6 0x1d7c3b087550956 0xe9e3b08ae90eca)) (q (w 0x15243a785590ea1 0x1d943ab851f0bde 0x12fa1d3c761074e 0x13142a4c0eb0886) (w 0x132c3a984db0dd6 0xe9c3aa84ab0eca 0x12ae03f8aba874f 0x1566041807b143d))))) (q (q (q (q (w 0x1bae29f839f1101 0xdba3a7c37b16b9 0xfe4280475387a6 0x1d5e07181248eab) (w 0xc323adc379165d 0x1d7e074875d84f6 0xe9e1d3862d15a1 0x4aa3b1c37908e5)) (q (w 0xfc0954a678146 0x2b060e6856c94db 0x2b461cf81c50acd 0x2202574c40b09fd) (w 0x63c2cf4b2f8a32 0x2743664b578bc6 0x2d760a181550e1e 0x1e0a5b6c9fb097d))) (q (q (w 0x28ec3c14b6f8996 0xdfc4554b718ee2 0x112c1424b739152 0x3ec0d981f3078a) (w 0xd241a581f381fa 0x1dd4397876b01ba 0x2d744a842858712 0x53c0a186ed0e1e)) (q (w 0x38c48243c5825e 0x11da5aec1590897 0x11ac2804b758936 0x2de61e28b7787ce) (w 0x1bb43b3814b1261 0x229a5bdc0e301de 0x2d743764b7d8c5a 0x13fc24184db0d9a)))) (q (q (q (w 0x18ac3be840b09de 0x1dcc1e284671152 0x2de25bfc78316fa 0x18b43be87730802) (w 0x1bb25bcc8a70c56 0x2e0e0ad8b819486 0x1db25c2c4830a01 0x1aac015803f16f2)) (q (w 0x171c3bf4b7996fe 0x7845914b7f8b9a 0x1da431788a6970f 0x28ec3b848a796f2) (w 0x22aa5bcca1f087e 0x13bc3be8b898c56 0x229c3b780ab16f2 0x136108804d0092))) (q (q (w 0x53409380e30dd9 0x2ac0268b79825e 0x1e02026c8a70ede 0x38c5c04b8b859a) (w 0x2a4a5c0cb83024e 0x18cc376877d09b6 0xf14093876901c6 0xfc3b68b81025e)) (q (w 0x1dbc055804d0d56 0x8d4304404d914e 0x13602687829703 0x2c845c1c5ed0ef1) (w 0x11043bf82110092 0x1dbc055847b08ea 0x1df25c6c04d114e 0x13343c0862b1692)))))) (q (q (q (q (q (w 0x1db436686ed091a 0x2e3401f816102b6 0x10fc0938771025e 0x13423d84750106) (w 0x136453876f0156 0x10fc3bf8acb0ee1 0x57c23a86ed0882 0x1da405581271346)) (q (w 0x18b43c087830c6a 0x2b2c5bf8626971b 0x1dc419384d11597 0x3c404080830dda) (w 0x1e0c3c08b8d01c6 0x1dcc31a862d0ed2 0x136453876f009a 0x11d25bfc0a50d99))) (q (q (w 0x7841884b8f969a 0x1dc45b784fe9723 0x2de45c7843f1727 0xf435588d10806) (w 0x1dbc02687470156 0x2e343b748d1914e 0x2dec4688773114e 0x1da43c1877d047a)) (q (w 0x23443b986350c62 0x1343a3803d0d56 0x229e2468a3a809b 0x234637680e70ee1) (w 0x1e04476848d16fd 0x14642c04b7989ea 0x2dfe193878296f7 0x1da25c6c4d10f05)))) (q (q (q (w 0x11d43b74b958c5e 0x2e34537847b0906 0x1dcc07880830ee2 0x1b340b38769116a) (w 0x4ac0ad86ed02c2 0x2e5e355804d00f6 0xc6427e828509fd 0x1bb43b88767171a)) (q (w 0xa1607180f101de 0x234626d84cb11a1 0x2e5c3198ae90ef9 0xa143b4878311a2) (w 0x3cc4988766850b 0x18c43be823d0f06 0x1dcc31a8769172e 0x20c56548d1850a))) (q (q (w 0x1bb45c683270102 0x1e0c316878101c6 0xa143b986350ed2 0x1dca142c8d10ee2) (w 0x52c0a687690c6a 0x2e5c14280e30dda 0x18cc281877c850b 0x1bb426d81670d56)) (q (w 0x4b45bc878302ba 0xa14094812f0c5e 0x140e31a8773009a 0xc9c166823d069d) (w 0x1df435586ed0d9a 0x57c0b287830f02 0x4bc316863102d2 0x1da402682850252))))) (q (q (q (q (w 0x228c3b8434f8a06 0xd3c3b984c50996 0x134142812d00fe 0x120c094812f09fa) (w 0xd3c3b980ab0ede 0xa14096809d0d9a 0x182a026c783009a 0x8d41a542858aaa)) (q (w 0x37e06f8004869f 0x140e16283230691 0xc8c1a482870c4d 0x8ac117863e8aab) (w 0x13a4273836e91a3 0xc5416183489597 0x8ac117818696f3 0x21a61d78868971b))) (q (q (w 0x2e5e187828d0621 0x1bb25ccc7770329 0x1df25bfc4e916fe 0x5042774b9b8c56) (w 0x2e7e2208a1e973b 0x2e8622d84530b85 0x24c25d1c1e1061d 0x2e9e0ab8ba58466)) (q (w 0x88a5d4c5191741 0x16cc4ff4bab8486 0x26ae22c89aa975b 0x25961128965044d) (w 0x15025d7c24f0449 0x1343874bb18342 0x2ed60af81289767 0xc2a5dbc3c90771)))) (q (q (q (w 0xf341da4bb984e2 0x2ef62c08bbb8af6 0x1a403681c31419 0xcdc19a8b988387) (w 0x233428c8ad6977f 0x29e613d8a7895af 0x2f0613885db0b89 0x882301c6030c45)) (q (w 0x8240134bc38342 0x25225e2c1170232 0xe9425b4bc781ba 0xb8c1738b989793) (w 0x2f361bd836e9797 0x1b625e7c07b0985 0x23be15e88ef0942 0x1ba25e8c14d0dd1))) (q (q (w 0x74c2b64bd38642 0xdbc22c84be97ab 0x2f660cb821697af 0x268220bc41707e1) (w 0x293450c4bdb847a 0x74c2b84ba19742 0x2f7e15e834897bb 0x2f86101828d0681)) (q (w 0x2c1a5f1c07d0619 0x2c1e26184c108aa 0x2edc1fa4be58722 0x11da46dc8db176f) (w 0x18925aac3f516aa 0x2ac48f45898b12 0x2f9e21f8994923f 0x172a5f4c43d0b95))))))))) (q (q (q (q (q (q (q (q (w 0x2fae21e85c3051e 0x2f5a5f6c0c7095d 0x11e423a89c10726 0x2f5e4e08bd697df) (w 0xaca5f8c23d1261 0x2a40964bf3834a 0xc343c54bf58086 0x69a5fbc3130636)) (q (w 0x2fe629f8545037e 0x4aa5fdc155156d 0x55436b4bfd8156 0x30060a589f297ff) (w 0x15c2477c8ef0ee5 0x2a142bc4c038746 0xdfc2a24a858b02 0x301e473834c980b))) (q (q (w 0x2f961fb8be507e5 0x2fe2604c37d06dd 0x151c2d34c0b86fe 0x303e31787a8981b) (w 0x2ada608c6550c7d 0x2ac0964c13846a 0x14ac535881c982b 0x2d5450f4c178a52)) (q (w 0x150a5aac37f134e 0xe5423b4c1986fe 0xc641a74c1b873e 0x307e0e982f8983b) (w 0x167a610c5850add 0xdf45eb4c238416 0x10fc5ebc47908ea 0x309e11a8214984b)))) (q (q (q (w 0x11d2614c47b08ed 0x65c1094c2b810a 0x2d961fc8b64985b 0x2b62617c3a30add) (w 0x1f41564ad996b6 0x171a618c2b316b7 0x98417c4c3380fe 0x30de04e812a986b)) (q (w 0x4a61cc07b0255 0x8cc1a54c3b8316 0x30fe1c98384987b 0xf362bd83cd0b01) (w 0x3106018803b0d4d 0x310438b802d0d65 0x310e20285aa9883 0x1aba622ca3b0f4d))) (q (q (w 0x311e3d487130282 0x1c0a4d4c3b11351 0x31263cc872701b2 0x1f92625c5930af5) (w 0xc3a626c7710bee 0x308e1e6857b1846 0x313e3d1803b0e25 0x2b92482c0f11209)) (q (w 0x240c0ca4c518b9e 0x2d843944c538e42 0x315e20289a098ab 0x258a62cc7210329) (w 0x31761938c5b89a2 0x1eb462fc1db0329 0x318e3d6819498c3 0x22ea632c4d10c45))))) (q (q (q (q (w 0x258a633c5c51432 0xe943d34c698996 0x31b620184fe98d7 0x6ec14582a305d5) (w 0x31c658a838098df 0x31ce15a80811599 0x1512510c3a51441 0xa441854c758a32)) (q (w 0x7040dd822098ef 0x31ee26187a698f3 0x1f7263bc28b18ed 0x1c2263ec4030816) (w 0x4aa63fc4cb099a 0x1e4c0ca4c8182ca 0x26540d280489907 0x1c1c24686c6990b))) (q (q (w 0x201c24686d6990f 0x1e3c26686ee9913 0x190434185149917 0x323e071891a991b) (w 0x246a648c4411329 0x27041db491b81de 0x18745354c938986 0x1240964c959642)) (q (w 0x1be426d8808992f 0xf540144c7f98fe 0x1c9264cc06700de 0x2740914c9b92c6) (w 0x2ab6556830c8247 0xc3264ec40b153d 0x7845de4c9f81d2 0x24be2e6892e977b)))) (q (q (q (w 0x32861b2836709e1 0x1f8a4a1cc7f1285 0x258c4014c7f92c6 0x3296042830c9947) (w 0x171a653c0f50986 0x32ae3ae8ca98106 0xdba656c5850e49 0x3162657c41f0846)) (q (w 0x312a658c2490486 0xda42144cb383ba 0x17dc170870e8853 0x31e265ac71911fa) (w 0x273a65bc18903ce 0x95c62c49cf846a 0x440664cb984a6 0xe3c003800c9977))) (q (q (w 0x100c027850107ce 0x36212836e800f 0x159a027c0ed097d 0xe3e30e81c9073e) (w 0x21ca212c4cb0e35 0x2a1265ec39f0726 0x9ec62c8cbf8342 0x14642e185cb0bb6)) (q (w 0xac613870c9983 0xf4c1f987130342 0x1c9c466862f0a82 0x316456783af0ac2) (w 0x1c842ec85db06de 0xdec28c89df0a32 0xebc52e470d839a 0x1c843868201119a)))))) (q (q (q (q (q (w 0xf3452e470d86f6 0xdec28c87210e1a 0x277e2b085408e1b 0x165452eccc118b2) (w 0x176c1b783af119a 0x1c8438685c30bb2 0x1ba2386c37b0a32 0x20c38d811d18ca)) (q (w 0x17342f182990886 0x1cb453980790cf2 0x23342c183d707b6 0x14643908369075e) (w 0x157465f854087b7 0x2b5c100827b18b2 0x319628c88cd0b02 0x7fc08e8a650dd1))) (q (q (w 0x1c4413081e31572 0x31642ae85b0997f 0x15d465f8cb31962 0x32c44e1857a9963) (w 0x270e318871d0996 0x834105811d0dd1 0x1cb42c1859f157a 0x32ce2b389d69963)) (q (w 0x89265fc18903ba 0x78c0d08541038a 0x32c448e8cbf18b2 0x9e404087111386) (w 0x31941f783eb04f6 0x1774231871b0e5a 0x10ec2e1887d0b9a 0xf6c1b789ef1432)))) (q (q (q (w 0x1464390837b0e1a 0xfae13c890087b7 0x2ac2231c11d17a5 0x11041c083650886) (w 0x14642ba83eb0b96 0x110c1da43eb87b6 0x1c841b38a730e1b 0x14641f583cd07b6)) (q (w 0x1f45eb83809387 0x28641ed84370102 0xfac1e689c306de 0xf341da85190e42) (w 0xfae1ed851907d6 0x10cc2e185dd18c9 0x270e28c83691432 0x29ca5e9cc67055d))) (q (q (w 0x146439084411386 0xfae1ed838107d6 0x23f24e1c6310e39 0x2b5a1f5c3eb06fa) (w 0xf6c1b2870d0c56 0xf6c220838107d6 0x23341008a5c8e1b 0x2a2252ec3eb0a32)) (q (w 0x31642b085410342 0x1c72544c3eb0a32 0x1c5c1b8862d10b2 0x29741d1862b0e4e) (w 0xf6c390836f079a 0x14641f585db0bb2 0x1894262846287b7 0x160c106820b0c46))))) (q (q (q (q (w 0x62453a81dd0af6 0x18ac2cf420d8a32 0x1c441068a890af6 0x157c13d808100ee) (w 0x1c342e583db06ca 0xfac28c85cd0bb6 0xda41da420d8e5a 0x1464106867887b7)) (q (w 0x16442ad836e841b 0x118e2ed867887d7 0x24022c8c2af17f1 0xa54539807f055e) (w 0x118c33c85dd051e 0x1642231c5190e42 0x115c2df85e30c26 0x6fc2318c5903ba))) (q (q (w 0x8342a2807f10e6 0x146404285c50a32 0x16fe13c8bf88b23 0x7742df85910b95) (w 0x15140df846318b2 0x118e10688730a32 0xfac62c82731431 0x15140df87211896)) (q (w 0x118c2bd820d10e6 0x176459745918a32 0x157c1b745bf86ce 0x2142e185bf14e6) (w 0xf3410688730e42 0x16fe2c8851908c6 0x28641b7855f16ad 0xf342c885bf0b8a)))) (q (q (q (w 0x83443984630af6 0xfca106c7210a32 0xcf2231c41b0082 0x159a19dc33b031e) (w 0x121436c433d8736 0x120c40b439b8902 0x1b52242c39b0dca 0x1b222c8c7e7091a)) (q (w 0x2a463945bf891a 0x12142c887f48c27 0x1c362668aae890b 0x205252ec3a51085) (w 0x172a53ac6e30906 0xe740094a898a36 0xcdc19a8c589897 0x31ce106872898cb))) (q (q (w 0x179c2f28cb18e46 0x7140df82249983 0xd941dc885c9987 0x331e11e85a8998b) (w 0x14a428d81a10329 0x131425f89429993 0xeac00f82149997 0x13ec47b84cb0ce6)) (q (w 0x148c2c5835d16be 0xf9c1b985ab0b52 0x6721b9c40107ca 0x1a1c328864b0006) (w 0x148c0d885570d0a 0x1a9c0ab871c8007 0x78450b43ab9162 0x10044d083728b17))))))) (q (q (q (q (q (q (w 0x1df4200876c86e7 0x94412a8b988ce7 0x22c606c89488d0b 0xc844a4c0d905f5) (w 0x333604a80d496bf 0xa6a667c03b0ed9 0x189c04482610b9a 0x22619080fb05f6)) (q (w 0x2a8a4d5c4971355 0xb645e54aa38a56 0xeae1d58c469797 0x2eaa1cdc39b0b21) (w 0xd0c477459183ba 0xfae29683ea91df 0x10ba539c93314e5 0x149c349442f86be))) (q (q (w 0x2eae0a78a428d27 0x2d122c6c5250b19 0x9ec6554b45893a 0x32ae0aa8a46988f) (w 0x1d7246dc04311b5 0x12ec1dc4cd18cc2 0x28642f185c499a7 0x335e316879c99ab)) (q (w 0x2f9266cc38110e5 0x100c3624be58766 0xb440ca4cdb8fc6 0x2d8266fc2d719bb) (w 0x2144ca4ce18642 0xa341574ce3855e 0x339e1c1847699cb 0xad2674c0e31599)))) (q (q (q (w 0x33b60548ceb84f2 0xe12677c2f10f71 0x236e46d8cf1998a 0x159a679c1490de1) (w 0xa267ac541162a 0x33e60368cf7879e 0x33ee0548b251599 0x1c7267ec03d1131)) (q (w 0x2a40954cff8c6a 0x340e05181269a03 0x155a682c1e30af5 0x13145b0468b8d16) (w 0x1ae420287d29a0f 0x22d601e88b49a13 0x167a685c62f0e55 0x652686c57b079a))) (q (q (w 0x31c42a24d0f905a 0x2c960548b2498e3 0x1fda688c0a91222 0x15ba689c7f30b9e) (w 0x7741104d15874a 0x3466020806a9a2f 0x346e0c781e51275 0x319a68ec0a7055d)) (q (w 0x68c28d4d1f84ee 0x9dc5998d2199aa 0x349627489ba9a47 0x349e4b981b91665) (w 0x65266fc52919bd 0x9a40ca4d298a52 0x178622b85e09a57 0x34b642485cf1089))))) (q (q (q (q (w 0x34be38384d1100d 0x34c600f81ef03a9 0x329607a8ca51305 0x170a699c1e10c9d) (w 0x136c5a44d35887a 0x34e661784c09a6f 0x258a69dc0ed0981 0x171c3944d3d864e)) (q (w 0x350613b830a9a7f 0x11d423c83931361 0x351607a871a9a87 0xad26a3c62b0e4d) (w 0xc426a4c1a500f6 0x81c2bd4d4b80f6 0x8dc3534d4d9a1a 0x354613a830c9a9f))) (q (q (w 0xab26a9c0ad055d 0x68c6954d55834a 0x1c6a6abc2af0566 0x335451d857716d6) (w 0xe6c36487290292 0x136c6a9809f16c2 0x18d4395871d03ca 0xcbc37483130c5e)) (q (w 0xb5c157819f0e5a 0xe6e196832b18b2 0x24be25a892f0c4d 0xcac62c82d716a1) (w 0xab41cd8311065a 0xcb41958c5905ae 0x18bc5b0872a8737 0x18d438e84db1ab3)))) (q (q (q (w 0xc4c1cd82770e52 0xe6e396832f0dd2 0x1c8a6adc2451785 0x357e3878d5d8bea) (w 0x834392439b8736 0x83464d4d618e52 0x35643944c9b89b6 0x18cc393839b1936)) (q (w 0x1ba4189871d09b6 0x18921cdc72d065e 0x2fca64dc5850b9e 0x31e46944d59815e) (w 0xb7c6944d6398ee 0x2d6c6ab4d6585aa 0x359e0d185410392 0x65250dca1b144d))) (q (q (w 0x20840ca4d698db6 0xb5c6948cd49ad7 0x1f5c0ca4d6d85b6 0x35c606c86f89adf) (w 0x1fe26b9c1d30add 0x35c26bac7d3074a 0xe945084d7181c2 0x35e62fa88369aef)) (q (w 0x28e63c78a390d9d 0x35ee0a681490d45 0x35f606e80e10dd1 0xf926bfc80d0329) (w 0x20740ca4d818062 0x361601682149b07 0x10f45f74d8783a6 0xe541cf885097df)))))) (q (q (q (q (q (w 0x362603e85c6873f 0x2fbc1cf836f08be 0xe7e21e84bf1382 0x110c188857713f9) (w 0x289a6c5c0f516d6 0x35026c6cd1f0c22 0xb446b68d8f83be 0x18442e34d9186a2)) (q (w 0x365622d88ba9b27 0xaf46cbc13b0691 0x15ec2d68d4c9b33 0xbec00d81d68b5b) (w 0x30cc157401b85f2 0x1f461941d784f2 0x366e01d82169867 0x1fca2efc45b0bbd))) (q (q (w 0x4a6cec5f10bee 0x1eca1cec39d00b6 0x96a6cfc98b10ae 0x16145ea4da18382) (w 0x1b7409d87229b47 0x369e13b85c69b4b 0xf9a6d4c0851499 0x63c4df4dab86ea)) (q (w 0xc541628346937f 0x17fe2ff85a69b5b 0x84c0c4819719e9 0x1e926d7c1cd03c6) (w 0x18c431a87f1139e 0x50c4ee8718939f 0x34cc3c54db1825e 0x19aa6d9c3130636)))) (q (q (q (w 0xc8c5634db589a6 0x1c6467e86b4958f 0x33f6097814302ae 0x1b526dbc0e51559) (w 0x239c1668db9927e 0x82c3274dbb856e 0x36f60f0857b1a1a 0x344e2e68a271a25)) (q (w 0x1bda6dfc5cd03ad 0x50c0a787191b6e 0xd1c1a68313025e 0x223a6dbc8b90f16) (w 0x370e4fe8dc180fe 0x7626e2c5311141 0x17d43b74017802e 0x24c467e8db103b3))) (q (q (w 0x1dba6d8c7f70a62 0x1e2c2fa89391b86 0x143c6db82b71b62 0x18bc3d2862d0fce) (w 0x6a6d8cdc50fee 0x1a0c32c8a2d04fe 0x1e2c1a485ed0a2e 0x1d446d98dbd19fa)) (q (w 0x1fbc6d882350472 0x1f9c28787370fd2 0x1fdc31787a50c5a 0x145e6e2862b0fe2) (w 0xc6c49884f912c5 0xa1c34944f99342 0x18941a484d709a6 0x19b2349c58512c6))))) (q (q (q (q (w 0x1a4a6e3c4d709a6 0x16143de85a50812 0x1a4e11a875119fa 0x37064fe8d8d1b81) (w 0x1dbc349831b0f16 0x1fcc6d885f50a66 0x17ec28785170a22 0x18bc3d2862d0fce)) (q (w 0x371431587f10fee 0x7ac0e68d0c8a2f 0x1a4e5ad8bf28a67 0xadc4738db1834a) (w 0x145c1a187ed1172 0x15ea6e2c78b0c5a 0x36be31686311b5e 0x7ac6e4c1e31a19))) (q (q (w 0x22e459582c50c82 0x1cdc3f4878b1b8a 0x144c34187ef0a1e 0x1fd431887f10a2e) (w 0xd0c6dd41eb8c5a 0x85a595c62d0fea 0x65c00bc213002e 0xc9432081ab19ea)) (q (w 0x1d4459583470646 0x1fa40f582f51b7a 0x1fbc3f6850f0e6e 0x145c28986830cb2) (w 0xab20f5c62d0c62 0x347c6e1465998ce 0x28de2448a369657 0x23d26dac4d71b69)))) (q (q (q (w 0x24143f24dbb84da 0x1dba6e1c6270996 0x73c1094dc599d2 0xae415d82a10c82) (w 0x1d4438c86f71b8a 0x4bc67e8143029e 0x1fa43c58db71262 0x145c28986830e6e)) (q (w 0x1c620e7c1eb0fce 0x5540a186d5120e 0x36e43b74dcb825e 0xc9432082bb0592) (w 0x36dc15b834b0646 0x37366e587370fd2 0x22a42f28b2b0fe5 0x37340e74dcf8fea))) (q (q (w 0x144c34181eb0fce 0x8d43a841cf8a2e 0x373a0f5c7f11b7a 0x1dba0f5c1eb0c56) (w 0xadc15c8dd19b62 0x28b43a88cfd0692 0x18ac3f387f1046a 0x1fb439b87e90c5a)) (q (w 0x69413c86589ba7 0x196628b87ed0a1e 0x53c38c8dc50ded 0x4bc3f38dc58286) (w 0x23443f885030c62 0x1fcc32c8751046a 0x1fd445485eb0bca 0x7ac3c5831b1ba6)))))))) (q (q (q (q (q (q (q (w 0x144c3418669039e 0x143c39b87e90fde 0x173c33141cf8a2e 0x169c1c583c3089a) (w 0x16144d089630c4a 0x173c2ea8c8c83d7 0x8e411d86250a27 0x13e43f345cf8b0a)) (q (w 0x1ef40f544f98c5a 0x1fd418d85170fd2 0x14020f5c1cf09f2 0x10244ea8663871a) (w 0xd241438a2d1b8e 0x1f9c67e89630c4a 0x1cdc3f487bd0c5a 0x374e11a87510b0a))) (q (q (w 0x7ac6e985cf0fe9 0x145c39b87e90fe2 0x7ae3c5831b039e 0xd2a2e7c12f1b89) (w 0x1f9c3f88dcb1ba6 0x359a6e2c62d0c56 0x359e0d28cf50312 0x169c20481b70d15)) (q (w 0x1cdc3f48db71342 0x240ce4dd58b0a 0xc32004c213042a 0xd2a0cec0e904de) (w 0xa1c6464dd799fa 0x198c2d242878b6a 0x17f431246638812 0xaec513876e991b)))) (q (q (q (w 0x17342da82870fe6 0x145c28787370fd2 0xc8c1928dd4850f 0x18b43f38dd70b6b) (w 0x73c3f885170bf6 0x359e6b388a89bab 0x16141a482870c49 0x1f9c6e58239039e)) (q (w 0x7ac6b38dd50c5a 0x1fac28785170fda 0x186415642878fe2 0x2a6446481a51a56) (w 0x1a0c28a85f10ede 0xc8c3278a2d03b6 0x359c6ea82870626 0x143c39b87eb0fd2))) (q (q (w 0x7ac3f885170fda 0x372c2da834a850f 0x145c2fd862d0fce 0x1d4411a81eb039e) (w 0x27f22dac7f1050e 0x17943f98d678d3e 0xa1c2da87f51152 0x73c2b4850f03d6)) (q (w 0xa1e315865883d7 0x17f416585890c81 0x162618d8dad068e 0x234413e8c3519a9) (w 0x1fa418d81d30b12 0x1a0c0e7850f0e6e 0x1d4428b85150cd2 0x1fd42f287f3050e))))) (q (q (q (q (w 0x16260f5862b1152 0xa1c2c48d670f15 0x1fd445485e50fe6 0x73c2b481eb0c56) (w 0x13ea0e7c7f70a1e 0x14cc00b41eb8c06 0x243a842878426 0x6ac6868659039a)) (q (w 0x1fb42878cf50312 0x1fcc2f588a90c66 0x179428a86830ca6 0x73c3d2862f0fea) (w 0x9e466a45338a2e 0x7346868589831e 0x65c0d287510426 0x145c3f6850f0a66))) (q (q (w 0x17943f988a90c66 0x73c3d2862f0fea 0x1d440e980088a67 0x72469186590f16) (w 0x150467a818b0356 0x22a431987ed0a1e 0x1a0c32987f30bd6 0x18bc3fa85e50a2a)) (q (w 0x1fbc28b81cf0f4a 0x24ec22b85e28357 0x74c3c58a2713fa 0x6943a88213039a) (w 0x1fb428781ab032e 0x17943f988a90a2e 0x73c3d2862f0fea 0x36d20d5c5330fde)))) (q (q (q (w 0x168c313860b0912 0x9dc3c588c1063a 0x144c320827d19aa 0x1a0c3a88231045a) (w 0x1fcc28a86590d02 0x1fa43de88a90bca 0x1f9c28b850f0e6e 0x18cc3f887f70c6a)) (q (w 0x73c3d2862f0fea 0x2ae42bd44578356 0x16140bb87ef06b2 0x335431286d50b06) (w 0x1ad413e8283058e 0x1d4411682370c82 0x1fcc28a86590d06 0x6cc45485e50bfa))) (q (q (w 0x6ac1148457056e 0x18bc3fb87f10fea 0x1fa40e787a50c66 0x6ae28b850f0e6e) (w 0x73e0d286191861 0x33f43fb8db30695 0x2322163c62d0fce 0x7c0ea4457981a)) (q (w 0xc8c192854d003f 0xd2c2d3856b0ada 0x115c3f689310b0a 0x33f416387ef0b0a) (w 0x1fa431687e70fee 0x75610881ab0e6e 0x69467a81c90d25 0x75445084579192)))))) (q (q (q (q (q (w 0x1fda0eac7a50b42 0xae4698451789f2 0xd2c2b5856d0576 0x6ac39b87e91b6e) (w 0xb1c3f785170b0a 0x18b43f387f719fa 0xd1a163c76f0422 0x7c2b645179b66)) (q (w 0x154400fc5850ad6 0xd1c19183250b4e 0x145c3f785851172 0x8440d587370fd2) (w 0x284228bc2c70fea 0x145c3fb45338746 0x1e940ea82c711ce 0xb3c24384fc83ab))) (q (q (w 0x61c32e8db50cd6 0x6dc19183250c8a 0x36dc1a5838b080e 0x1fa43de85a70b52) (w 0x1f9c2e785fb0e6e 0x121c2c642c78c5a 0x1b5416484fd0916 0xadc1918621127e)) (q (w 0x24c43c58db70696 0x1f9c2e787370f7a 0x13f2167c29d0c5a 0x19ac31184498892) (w 0x101c28bc1871b6a 0x198c2d385a9036e 0x36dc1a58323064a 0x18b43f385cf059e)))) (q (q (q (w 0xa7439b87e90f7a 0x15363028624859f 0x1636072815f1559 0x36bc2c185ff068d) (w 0xc6c45087f50ea2 0x18dc1678dcf0f16 0x7543d285a1059e 0x370c2e68678859f)) (q (w 0x4bc0a186d50e32 0x36746db834b057a 0x168e31687e70ede 0xa8431f8655050d) (w 0xc6c1928db70576 0x18b43f385a30646 0x1d442d087370fd2 0x2b6a143c76f0fde))) (q (q (w 0xa1c45445a381da 0x7543d287ef059e 0x16142a68346850f 0x234c13a8bf6859f) (w 0x188c1e1866b099e 0x61c3c586f71a26 0xc8c18d8327064a 0x169c461854f059e)) (q (w 0x1ef416387f51342 0x1d443d287370fd2 0xa74143858503aa 0x101c20485168787) (w 0x268415d82b9064a 0x1e2c6e58db71b8a 0x1ef431684f90fce 0x133e2c287370fd2))))) (q (q (q (q (w 0x275c0c481e50c9d 0x169c4e785470fda 0x22e41a3878b0626 0x133c3fa88e70c6e) (w 0x7543a887a50b42 0x1dbc14385850ad2 0x194400441d58786 0x7543fb40098c7e)) (q (w 0x1f942d186f683ab 0xa1e26284cb09b6 0x17d46ce85190fd9 0x13e6432888e8787) (w 0x22842f285190fe5 0x110c4c145178fea 0x168e6df86268a9b 0x13fa2dac3130c9d))) (q (q (w 0x36e22ffc5a90c42 0x1ef46e6866d090e 0x13f46db82b70fd2 0x102420087cf050e) (w 0xd2c3c585ff080e 0x1fdc3b785cf1262 0xf0c28b862d0fce 0xa1e0ea87a50fde)) (q (w 0x1fdc2c284cf058d 0x133e5608d40858f 0xc6c3c583130356 0x3b41d287e48bff) (w 0x7341df830f081a 0x16140d5856d0ad6 0xc6c3c58313027e 0x301c38c83270dee)))) (q (q (q (w 0x191c2c686770bfe 0xc9c192878b0dee 0x153c18983230636 0x13d42d38551059e) (w 0x1fdc31b85851342 0x147c2d087370fd2 0xb1c3fa81d50ad2 0x4a20eac7a5050e)) (q (w 0x195c00d4287807a 0xb1e1e3858e8037 0x2c542a280410701 0x152437b42cf844a) (w 0x131426584db0fca 0xae4323801a881b 0xb3c0d2876f053e 0x8e411487370fd2))) (q (q (w 0x1d4411e86b50476 0x6e3fb831b046a 0xadc00d83c31ba1 0x1f9c67e87ef0692) (w 0x75411a87510c5a 0x6e3fb87a50636 0x10341a482b70b45 0x1fb42fa89390ede)) (q (w 0x33f43fb831b0036 0x8d43a8862d0fce 0x13fa00dc7a503aa 0x1f3c28e8401081a) (w 0x88c3b78041034a 0x36f40f083c30442 0x1fdc67e801b0f16 0x8a42d0862d0fce))))))) (q (q (q (q (q (q (w 0x8f435a82350ea2 0x6e3f787a503aa 0x22a4450851708ad 0x1d442d087ef0036) (w 0x6e3d281d5046a 0x15b4191831b1a61 0x1fdc2c28dd30ad6 0x8d40d587370fd2)) (q (w 0x6c3d281d50476 0xc8c2ea8624859f 0x1cdc3f48585003e 0x8d411d82390356) (w 0x275200fc7a503aa 0x19b43e7854f07fe 0xf04516844d08c6 0x230431486250746))) (q (q (w 0x1cdc3f487bd0ad6 0x1ad411a87510356 0x16143fa81d5047a 0x18dc3d2831b0036) (w 0x7563fb82cf0b42 0x6c167801f0fe9 0x1bda00dc7f703aa 0xc4c193830d01d2)) (q (w 0x7562c28ac0803f 0x16140d58ac10441 0x8fc6dd82ac859f 0x1fbc1678355048a) (w 0x69422b87f30a2e 0x168445488a10bca 0x6c31787f50fee 0x9161d18a0a847f)))) (q (q (q (w 0x145c6e785891b91 0x1fcc454823f0b42 0x6c31787f50bca 0x27841a88864859f) (w 0x133a1ffc2771666 0xffc0d188f5065a 0x16146d1878b1a36 0x17943f982cf0fde)) (q (w 0x8fc3a888a91142 0x6c31787f70fea 0x9ec00f401b8356 0x7e31987a50fee) (w 0x6ae31385fd0691 0x1e942f585cf081a 0x1fd42f287f30c66 0x18c43f387f70c56))) (q (q (w 0x1e2a11fc01b0fe2 0x1fcc11f831b003e 0x1fdc3d287f50bca 0x6c3f886330c56) (w 0x7e0d089de8037 0x4fc5f8423f8a32 0xa7e14f82fa859f 0x231a1ffc09d0ead)) (q (w 0xc8462d440d857e 0x133e26289e6889b 0x24c214fc29f0691 0xc6c58c4517846a) (w 0x8522a8c1430a9f 0x143c5ea45898076 0x16141d28d728b1b 0x22e415082128b1f))))) (q (q (q (q (w 0xc8406c82648b47 0x17f601d82188b9f 0x17fe01b80330c79 0x16a42d3838b0aad) (w 0x24ba301c1f103ee 0x31c2302c4cb01c2 0x2374302460b8a32 0x7742bf460581c2)) (q (w 0x192c33d848e8c33 0x36210800c891f 0x1b217ccb3b05f1 0x144417846218042) (w 0x188e2f287f28a23 0x2d2231ec1c9152d 0xa44156463f898a 0x67c6184651851a))) (q (q (w 0x195601882148ca7 0xd2232bc2d31999 0x31143dc4659857e 0x17a42f7884a8cbb) (w 0x213c26588068cd3 0x19ee51d88068cef 0x250c27e4681909e 0x1d4615b89688d27)) (q (w 0xc3418881fd0681 0x1dbe2058bda8eaf 0x1fa627e84690969 0x15fa45cc4cb0c4d) (w 0xc9c37a45958b2a 0x230e5a4883c9183 0x1afa468c1df0b29 0x1ace63e86b30802)))) (q (q (q (w 0x1de246ec5610a85 0x1f42473c5f70be6 0x13f428084cb0806 0x273e12082229277) (w 0x333c38749d583b6 0x25ac5c586cc93bf 0x25ac16086d0952f 0x25ae51d86d68583)) (q (w 0x2ae6123819f0449 0x86256dc2bf1121 0x20a40ca4b3b8056 0x2f6e58b87269717) (w 0x1952541c2351505 0xc435746558466 0x132c35b4bf78f46 0x10943964c078d8a))) (q (q (w 0x1c0c1938848884b 0x1c0c06d8802981b 0x316e2668a12986b 0x31f626c84d50cd9) (w 0x1fa2666c6010699 0x27cc37a4ccf81c2 0x33f62f7870493e7 0x1f8a686c1a31861)) (q (w 0x2f641594d139262 0x1bb42f587069a63 0x1e32180069acf 0x1882321c1a31665) (w 0x120451d462184a6 0xd244488c0c9b5b 0x36ce0e682149b5f 0x1d9a6dbc313041d)))))) (q (q (q (q (q (w 0x8c08b4db981c2 0x138c04b81169b77 0x370e0de82b29b7f 0x213c6e2c4cb199d) (w 0x25b44204dcb900e 0x373615b834692db 0x366a00ec01d0751 0x373e1a683a98542)) (q (w 0x34726e8c5e50fbd 0x83a6e9c2d304da 0x375601081df0b26 0x1a926ebc5e7101d) (w 0x1fd26ecc14f02ae 0x32c2311c6690c46 0x20ea3fac5f50be2 0x9c41864cb18996))) (q (q (w 0xccc1988c589bb7 0x1f6c2c287dc9bbb 0x378642d81169bbf 0x1fda6f1c09701a9) (w 0x7643f64de591d2 0x17bc41b41d991ce 0x1bda3f6c9390fda 0x179c39148e799fa)) (q (w 0x33a6f3c72b19fb 0x1bd2252c4a5012e 0x1efc46a4de9829e 0x200239cc7fb0e72) (w 0x45a46ac8430996 0x34a6f5c3390412 0x4dc3784dc39b86 0x2a860e98aa09bdb)))) (q (q (q (w 0x6526f7c4cd0de1 0x17c43874df183f6 0x2e0a6fac7291be7 0x35e43bf4b838be2) (w 0x17ac3b84d799706 0x5043524df7900e 0x353c3934df9826e 0x1c1c5e388069a9f)) (q (w 0x37ee3ce8841109e 0x37f63cc81d31079 0x37fe3c185eb109d 0x2682700c50f05e1) (w 0x2f443534e039a12 0x10044d04bd19bf2 0x1e2401d87109bf3 0x1cb44d087269c0b))) (q (q (w 0x38262f688329c0f 0x1c3a705c52d0329 0x14b468247f58fea 0x1d9c2f5879c9c1b) (w 0x38462f487e09c1f 0x1b0a709c5e70e55 0x5543d94e159b0e 0x4f43684e178dc2)) (q (w 0x5543644e198286 0x17ac4234e1b8286 0x17d436e4e1d8efa 0x28cc3834e1f8d9a) (w 0x28cc3f24e21900e 0x388671085e90dee 0x388e09e81370d8d 0x388c36481490dd1))))) (q (q (q (q (w 0x389641281949c47 0x389e369848d0fc1 0x1e72714c7fd0329 0x12343514e2b891a) (w 0x13fc71384030d86 0x54c3524e2d89fa 0x23326bdcd7b0d8e 0x23ea717cb7b0402)) (q (w 0x372e23385e91b96 0x38c6373848d109d 0x1c1a715ce2b0d9d 0x17a446f8e3389b6) (w 0x136c3f14e3588ce 0x132c66d4e378dea 0x1c0a66dc50109fa 0x38c271cc84909b6))) (q (q (w 0x1fda71dce2d0996 0x213a71ec6e70906 0x38ec66d4e339c66 0x23d62f488f499b7) (w 0x13fc713840110c5 0x1b22431c4f509fa 0x1f3a71dc14102a6 0x17cc3ff4e119c22)) (q (w 0x17cc41d4e3f8fca 0x17a43f24e418fee 0x17a437b4e43900e 0x2f1c3f74e458e0e) (w 0x23ec6fd85e90dee 0x33d25e3ce4311be 0x17a442342a38546 0x24745e34e478fe2)))) (q (q (q (w 0x5243814bc79142 0x377c3144e498dc2 0x3640444e4b8fc6 0x5cc12883588113) (w 0x152431786229c9b 0x18bc71a4e4f88ce 0x2a12727c4c51c9e 0x152471a4e518766)) (q (w 0xb6c26284670c46 0x393e72784fc9c6b 0x8340cb89910e49 0x8441368a8d055a) (w 0x4f431788fc9323 0x372a727c4671c9e 0x372e09e8e4f0c5e 0x372a727ca3b0fa1))) (q (q (w 0x33446194dcb8906 0x9dc15780f50a9a 0x334471a84fc99a3 0x119c3118483027a) (w 0xcbc43687e899a3 0x33444038e210996 0x18bc31188df04ee 0x17a42418467027a)) (q (w 0x146459547e99b96 0x2cae1968d8e90db 0x2bcc45b82a917d1 0x10f4499851919ea) (w 0x372e13c8d5299a3 0x38861b3845b149d 0x38d63f48dcb0035 0x2652710ce211175)))))))))) (q (q (q (q (w 0x388671085c7054a 0x117c5044e53887a 0x334452588bb06d2 0xb6c00d843d1ca6) (w 0x394e3f486331c6a 0x38d272ac07d0565 0x394e7298e3585ae 0x2a3272bc40b1341)) (q (w 0x22ea72ac1a91caa 0x39545258e5995fa 0x10f4319862f19a2 0x22dc03e8be89497) (w 0x2d3c45bc51b14e6 0x292e21e8a4b0c5e 0x22dc0eb8afd0bc5 0x62c16b862f169e))) (q (q (w 0x394c00d843d1496 0x1fc245bc7e90422 0x1f3c2658b490c66 0x2d223f2c7e50fee) (w 0x18346414a4b8996 0x218a306ce2911f2 0x1832431c4f51286 0x38a46b78d6b074a)) (q (w 0x2024644893a8c1b 0x24ee7168cdb180e 0x320c57ec4cb1521 0x393a5a7ce2911f2) (w 0x1832668c7e31c4e 0x8a41ac8337066a 0x24ec0b98cd11b36 0x1f92306c2ad032e)))) (q (q (q (w 0x4f445b87e90882 0x1464306886299a3 0xcdc726460d8b96 0x38a629e84789ad7) (w 0x18cc4318d6b1275 0x24ee0ca88638c5e 0x18bc319860d04da 0x116c524460d9266)) (q (w 0x183413c85c71176 0x22dc3f280b119a2 0x1836317813d0fd2 0x4f40588863169d) (w 0x10ac499893a90c7 0x844546826d10c6 0x183409e88b70162 0x218c6688e2090c7))) (q (q (w 0x22dc3f2862f0c1a 0x1722306c13d0fd2 0xb5c6e5486388b6 0x1fa409e87e50c1a) (w 0x384404460d916e 0x179c42347e58f3e 0x22de28084ef10f6 0x1fa449dc0ad0035)) (q (w 0x2d3e3758476951b 0x287c1bf8c170b82 0x18bc0d48cd18a62 0x2a3415782b30c66) (w 0x18343f482110036 0x1c43 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,297137347494770285183347638311),(2,1842008533760032774),(3,7950944748877132174942234143236110),(4,16949685320931284596141119062757670946),(5,98531217821736868208263240),(6,1085492868750647441),(11,90068884532268669761585190),(12,17614299407965097948433072918719152194),(13,1753174),(14,12175328513094859710491),(15,1121523315976298665),(38,12215115830),(39,990912328639144093),(68,3813548622129476497587247121686557),(71,7859258829188887683222),(111,123615100291544634567647238),(145,720663361889706126),(192,34458075451054643992690728),(195,14905419600110310195234),(206,103366643851421),(213,4612231004564197179424),(225,62871485144761566481203340),(231,1121524415823536303),(234,770184263341269090),(235,134156727550135),(236,15436791990),(245,37783396461469490047844432),(249,9135411188751258165245873797788206449078548275226),(262,1094503917570736158),(287,9187573052624927580329),(290,914292853273387022),(306,517946946456313882),(307,614054529363309102598229131288),(322,7301967073867089713559838392778792),(323,788217906391629969),(324,20771621605574722358532351492748804162),(335,2398346977999168208922),(337,614090803558139171387154522280),(352,1116998270905163831),(355,2515288693821595332952751874785324),(359,4612194960923368349713),(374,1116998273120780440),(376,563012083009732650),(380,2312442300960211771139970346336296),(413,105565801365660),(414,1117024664621293736),(423,508942496047685664),(433,14794739153262386675778),(441,2535581004225035443403865492676622),(443,12027736550504451858438),(455,131957033476281),(460,8412710711340798976150),(461,8265010643666361106462),(462,114910240563337),(463,8966167083895043580058),(467,1425454),(468,2914842299064660647967),(469,1008911880251637793),(481,1058470721363820599),(482,819708462857895969),(486,129207784546474),(493,119861063303371),(501,8892398125847945208020),(511,720663362091032718),(518,4612230989720387510304),(522,1026944424327389391),(523,1085481323207401670),(530,981871586695684126),(532,8265100726655300206736),(535,34458075595187426402336840),(548,526974488891007008),(549,87971601817753),(550,4612194984015260246045),(555,9150666051479267631279),(561,1013423729169260689),(562,73752592536779443454320793),(578,1117015867252736089),(583,2434136767347830231678982132613144),(594,75263491412736369298186390),(595,1026944424662892697),(597,1040450275608486039),(615,134705006485564),(630,123160135155868),(631,508960090112655377),(636,8965964399369474465970),(641,563016478237302816),(648,4612203994514123972650),(649,2535600817310809674953263623241762),(650,194621209362531),(651,4612194960923368480800),(653,15705358563),(654,16242229475),(655,16242262243),(665,914281307998478367),(668,75264229494205337832972438),(676,133605428519069),(677,9187564043226314367183),(678,133605428519099),(679,833234654902837280),(680,6825858310556631916575),(682,563000535318700064),(683,13282196222757367775272),(684,127008023109787),(689,1080992019110232232),(690,1117020816129196200),(691,1117024664621220008),(693,563012083009732682),(702,8670987641972487217325),(708,355810761995796511),(709,1103511113872875695),(710,1022376496222134319),(711,37783101309053013278023727),(712,1085496714558021774),(714,1058458625931321514),(716,131957302051020),(717,131957302050988),(718,130307833036972),(719,131957301805228),(721,37781330205429361757511722),(726,129207784317098),(730,12550750269),(734,1121529911972421813),(735,5829855740962542395422),(743,4612203964823819771933),(745,20771641885506027784754795814830178338),(747,13724918087124272185396),(751,136355885498585),(752,134706416476340),(753,136355885252788),(764,15053083658781287170102),(766,355810211904405535),(767,14942159963120948469775),(769,108807751492857153095835688),(770,73446855664506345412321311),(771,4612231004565807792185),(772,36574175444396339576045600),(773,8966176092743230144678),(774,40379479026246248850549292005754920985),(777,100616455323807),(780,1062978718233125037),(784,72845455256526777952116878),(785,16644980950),(796,1751936541212622854),(797,1035945575932575886),(798,1040455771153162409),(799,995357646566055968),(800,15089887040847405711394),(801,8966158054153451397289),(802,14499591230488700059682),(803,14647165183078376472610),(804,14794739135668052885538),(805,14499591248083033849922),(806,14757935753601934344246),(807,12617998506),(808,103916131229862),(809,101167352111273),(810,355820107844632593),(811,65288746582760457151651976),(812,544971293066715168),(813,968374535870169230),(814,8043645160598039691296),(816,136355885326525),(817,508966138030923808),(818,14905509706191610757174),(819,14647165200672710262850),(820,16644980823),(821,14942313105852063088706),(822,15052993570294320398402),(823,3187015),(825,8855364996965891448886),(827,1117012562409168989),(828,16376553698),(829,74961444159539076825546784),(830,1080993118353580239),(831,8486335540454718029974),(832,9150566911255912316960),(834,7121262966551994310710),(837,2434149150677748454006948261855266),(839,70124486732194071539032209),(841,8265123215509063139360),(842,2434178864865468816020628893401122),(843,1094498417932353582),(844,481935743771099215),(845,126457998663854),(846,1053945129088696474),(847,128657021952174),(848,6899883974884686708797),(852,1058459725644046478),(857,1080977169931051089),(869,1058460275534569670),(885,74962256293719262833090758),(902,436899197137412125),(924,539769061058762446553242501160),(932,133605092802710),(935,1121523315976560841),(936,101716704370720),(937,1067478470241165512),(938,114905475383328),(939,7084391996402779259034),(940,136905506611353),(941,1094493471136932041),(942,133603280773274),(943,133603280773277),(945,972895731106570441),(951,4612194984015662948369),(1010,981886981669904411),(1012,58337423016358908652675097),(1014,16242229462),(1018,129204831371294),(1064,1094495120471548102),(1065,8264925050529462878257),(1066,13429788191944845393964),(1067,864786795631353905),(1068,508960089509019718),(1069,125359158403281),(1070,113813011112078),(1071,292764765259038737),(1072,9150621011629736509529),(1073,8966135552649935339698),(1074,103366643826839),(1075,1085492868750647503),(1076,1058459725644292241),(1077,508942495779127313),(1078,9150679564477508575415),(1079,8264979067335235330075),(1080,9150593986187708997784),(1081,1094503917638443206),(1082,1026940026482163865),(1083,544971292261220377),(1084,436897547735801887),(1085,8855473062466563088465),(1086,1058466873409683663),(1087,100615380738099),(1088,74962256293719262832951494),(1089,1026940026280878283),(1090,8412692695292820635790),(1091,1026937277300465809),(1092,133603012305049),(1093,8966158066798841749654),(1094,1058448728514674830),(1095,1094477526137757846),(1096,508942495779250208),(1097,8855419025868775497821),(1098,87971601817742),(1099,8855139778499468304443),(1100,10738720910),(1101,65892212958507991952719904),(1102,8670739917045080899614),(1103,508960090112598033),(1104,16644882646),(1105,120960977617055),(1106,136353804566574),(1107,4612231007314720849945),(1108,16644751542),(1109,16644882614),(1110,1040440377856114857),(1111,481917598943272974),(1112,4612167936026263937053),(1113,544988887064903712),(1114,1013406134097330321),(1115,614090803520876339685402869777),(1116,563013731606028348),(1117,136355885252793),(1118,508942495175229478),(1119,563013732343963701),(1120,7600761188634916823101),(1121,72544182730539139542409248),(1122,102816283074587),(1123,562985691509096480),(1124,1044962122311065775),(1125,968361891486441614),(1126,1094504467595583690),(1127,932341340871843994),(1128,1058458625931436205),(1129,86322065391674),(1130,1053962166686457949),(1131,1040449725382910154),(1132,8264857495984155508782),(1133,579425459663930110099156361358),(1134,1121523314097201318),(1135,16644751484),(1136,136353267761230),(1137,117660630564928),(1138,117659959279646),(1139,133055269535772),(1140,12214829143),(1141,1040432131183337622),(1142,9150593984536427307062),(1143,67707852753721205614714937),(1144,2434136757675242939008448914014232),(1145,136354475982944),(1146,963869287847886969),(1147,14315123807345938333762),(1148,98967590600828),(1149,136353804664890),(1150,136353804435486),(1151,123709622239385),(1152,136351656951838),(1153,103366643802285),(1154,120407261962393),(1155,102815075917977),(1156,133606032556210),(1157,120411020517526),(1158,1058448728581857446),(1159,1062978718233223343),(1160,932341340804694166),(1161,136355683762240),(1162,136352328237120),(1163,136354475720800),(1164,133055269830720),(1165,118210050654367),(1166,1094504467595583658),(1167,120410952958111),(1168,1094503917571162290),(1169,517964540790104090),(1170,1085494517078286505),(1171,1044962120432017583),(1172,1040432130981970062),(1173,85766269542459),(1174,8929061886975671803965),(1175,73448811145479500027363354),(1176,562985691509030944),(1177,16309330130),(1178,118761685950614),(1179,14430150809),(1180,16242098279),(1181,12282159190),(1182,102816686727318),(1183,102816686727321),(1184,133605160050838),(1185,123159933321309),(1186,129206173802669),(1187,562985691307573277),(1188,270248416590946333),(1189,968361341596418201),(1190,1116998273120780461),(1191,563013732679901276),(1192,87971601817750),(1193,102816753819802),(1194,563009333223710749),(1195,481917598876090382),(1196,2028448958170856153064497570111503),(1197,1116979576859156510),(1198,102816283836477),(1199,119308287082633),(1200,563013731270221853),(1201,563012083009683516),(1202,1053944579131490446),(1203,103908211359776),(1204,97311141593120),(1205,65892065542198983366279192),(1206,9150639005139001606187),(1207,70730683825120790760251596),(1208,463901001343385614),(1209,73450729886136926427529384),(1210,130300517253180),(1211,544971292731113504),(1212,292766415130460189),(1213,7084261359569871495198),(1214,78618302996522),(1215,130299711848496),(1216,118761685950623),(1217,120960977617083),(1218,103915594293390),(1219,1058466323049865370),(1220,7416487435123968778406),(1221,1080943079768596527),(1222,129207382008015),(1223,14765744330),(1224,40379032788474656017415498279835525150),(1225,8375384821547146109007),(1226,1035946125889749142),(1227,972895730905194646),(1228,1013428127551529110),(1229,118210788810902),(1230,9150688548034176155800),(1231,1094495120404332698),(1232,563012083009585200),(1233,1013429223841546390),(1234,8486326530506415726742),(1235,1040449725315760270),(1236,1058469622188712090),(1237,8412728729038447386839),(1238,1058469622188753101),(1239,7084252354570109820987),(1240,1026942225639637192),(1241,1094495670428696791),(1242,1040450275608510665),(1243,120410952949902),(1244,118211594494102),(1245,1026944424662982860),(1246,118761685475478),(1247,1116998273120706712),(1248,120410617782426),(1249,132501755133982),(1250,1026942225236975816),(1251,1026944424931451080),(1252,123707944009792),(1253,116009215451286),(1254,972895727750733974),(1255,788225053955334286),(1256,136902083346496),(1257,124801818386506),(1258,842269349196734606),(1259,8560329705972183711912),(1260,481935193411280922),(1261,1035928531555958934),(1262,1035928531287408799),(1263,7600878300365559554063),(1264,1094477526070509718),(1265,1094477526070542490),(1266,133603012305055),(1267,134698563764284),(1268,111605799575566),(1269,119311374598343),(1270,1094495120471548054),(1271,133605831188693),(1272,1094498968963555482),(1273,62265435445620908900089888),(1274,123707608785049),(1275,1058466322915647686),(1276,6715263390866586460175),(1277,121502545149984),(1278,1094498968359362743),(1279,133056142303399),(1280,101167352160406),(1281,4612095881731566354463),(1282,127007620407462),(1283,1121520016703504534),(1284,8634067138824709456076),(1285,508960089509019662),(1286,109412682498185),(1287,109413823348873),(1288,414381198463688735),(1289,3948017612972643049501),(1290,481939042305957930),(1291,134702725243050),(1292,133605831123122),(1293,73450582312183786861117594),(1294,515043509127709532471063355532),(1295,1040449725517127830),(1296,4612167956919938048026),(1297,1013413832088191132),(1298,716156463458951310),(1299,1099011914909311159),(1300,986376289995956366),(1301,6752310054179102490656),(1302,123616834470152191827386402),(1303,508966138500882511),(1304,436892599530545169),(1305,436899197539844125),(1306,1085494518957400233),(1307,544988886527975456),(1308,67706708771828323725033504),(1309,563003285842886688),(1310,1117015867454570701),(1311,9187573041628402040982),(1312,563003285842837578),(1313,563003285641101341),(1314,51132592922694),(1315,544971293066526745),(1316,133605160050871),(1317,4612194978517702271008),(1318,118761685926067),(1319,8486475169637500305608),(1320,1121529913046376658),(1321,4612122903329330626585),(1322,114905475416096),(1323,109406776320014),(1324,4612194984015730270287),(1325,563003285842886736),(1326,1053910488633172043),(1327,130306826453197),(1328,120960977617075),(1329,87421510336545),(1330,562999985160208413),(1331,824246703410585742),(1332,436899747295928345),(1333,1044962122311327951),(1334,932333094467453073),(1335,436899747295928349),(1336,436884902009831455),(1337,1117026313418997970),(1338,8929233021562488823895),(1339,134698563895388),(1340,133605831172283),(1341,111606604980306),(1342,8412701696994047139994),(1343,8486466158589753508040),(1344,824256049930616982),(1345,4169450602749730758703),(1346,1058470170803519662),(1347,119303521927200),(1348,1094503367748239538),(1349,1094501717474140319),(1350,58337423016388596137713689),(1351,869295345343209638),(1352,414381199000559647),(1353,508960090381549647),(1354,116010826260658),(1355,1116992773347090489),(1356,1121523315976364201),(1357,1121529913046130869),(1358,932333094467485841),(1359,563003285842821152),(1360,3948013091778883608607),(1361,1080992019110232231),(1362,1121529911972389045),(1363,1121529911972372658),(1364,414381198463688733),(1365,69521536631065378811396296),(1366,846779545021571226),(1367,414381199000559645),(1368,8707921672962785788108),(1369,102815075917974),(1370,869297544366366874),(1371,292764215570333721),(1372,824254950418817166),(1373,1040450275608510671),(1374,563009333156601885),(1375,4612167953620597465117),(1376,94015492808802),(1377,563013731270271005),(1378,1022385842474016842),(1379,123617277192009961460531234),(1380,9003105611335123484846),(1381,1026944424931295389),(1382,100616052662426),(1383,1085496717980852429),(1384,1117024664621359281),(1385,133605831172279),(1386,1080993118353596618),(1387,8966198612941531087050),(1388,594282251587799614863716073646),(1389,4464621008333423632416),(1390,534850550051423518200377278608),(1391,1013428124329910414),(1392,563013732679901244),(1393,481935193277063238),(1394,563013731203112989),(1395,833234654902616093),(1396,508960090381090833),(1397,118761685434451),(1398,990895282853224588),(1399,118211594076231),(1400,950318351422021711),(1401,74962366992199753001500882),(1402,4169401058206027079705),(1403,972895731106177177),(1404,116004651491402),(1405,563016481593196636),(1406,4612122917624525316127),(1407,118761684885575),(1408,118761685827735),(1409,14497276102),(1410,1085494518957662409),(1411,8412701700842472407194),(1412,1121523315976626377),(1413,8966203116541158547657),(1414,824258249557745814),(1415,972895730301067417),(1416,120960977617053),(1417,1085496717980950733),(1418,127008761258150),(1419,508960090113040416),(1420,101709188136992),(1421,136355885252797),(1422,73450951463264434129682638),(1423,120960977658043),(1424,127008090284239),(1425,133603213525146),(1426,101167351980187),(1427,12349530267),(1428,73753441105024531137265723),(1429,8966176071850697089197),(1430,127008090284233),(1431,614091710584585833374241325254),(1432,120960977158219),(1433,1094477526137757862),(1434,972878685320454280),(1435,481935193277063182),(1436,563003285104230429),(1437,78618235846694),(1438,120960977658013),(1439,4612194984016132972623),(1440,1026942225773822109),(1441,102816619479190),(1442,136903627759817),(1443,1026938926232305817),(1444,508960090381475872),(1445,1094478076094898330),(1446,119303521828896),(1447,614090803558148201128545271958),(1448,101167352135835),(1449,65289927075298683755561039),(1450,8523422700980246069390),(1451,9150688574425945243852),(1452,1121521666105204940),(1453,101167352037527),(1454,10671595673),(1455,562982392370028573),(1456,563016481593065532),(1457,1121521666105114777),(1458,113808983597131),(1459,1026942225639629000),(1460,7969714103204617330824),(1461,133605361270971),(1462,8080619744875437031456),(1463,819708464737247286),(1464,8043600124601765904416),(1465,136353335009462),(1466,1013428126947156118),(1467,3579060207453001220110),(1468,292766414929133593),(1469,1094503917571096746),(1470,15100985431),(1471,68010231737541454230691894),(1472,36574175444396339576037408),(1473,15436529779),(1474,436896997979717657),(1475,1094503914618085530),(1476,16175120566),(1477,1089970077414260850),(1478,122105197422654854925770786),(1479,7933045790086737297440),(1480,1058448728716075162),(1481,8043600124601229033504),(1482,136901411995702),(1483,102816485294234),(1484,819754099772031030),(1485,136901412388918),(1486,508960090112647185),(1487,1094501717474140310),(1488,1094498968695120082),(1489,1058449279075868826),(1490,4611978784841914384401),(1491,4612122903329330552849),(1492,1094503917571219669),(1493,563003285641371677),(1494,124807925784691),(1495,1085463728604979342),(1496,1044962122311000233),(1497,12214255646),(1498,1013397337870123150),(1499,8634058125027915120782),(1500,1094478076094881962),(1501,8670987648019868508330),(1502,8670987648019868377263),(1503,7121294492848293650486),(1504,1121529913046163637),(1505,1040428282691272873),(1506,66498447071048940483936400),(1507,5030639291899374061504364213927983),(1508,481935743771074586),(1509,869296444452053046),(1510,8523422699330979070151),(1511,120410617757847),(1512,711654512695975969),(1513,9150679559526484951190),(1514,486447590205251631),(1515,69823878784448976383066262),(1516,91812442529806),(1517,72541378784902590369103902),(1518,481939041164943407),(1519,292766964819165209),(1520,864795044317896860),(1521,103366643630231),(1522,8670996655768945770638),(1523,1035948325248549014),(1524,1094498968963571890),(1525,1094498968963571893),(1526,74961665934849711506137249),(1527,8966144560948835467414),(1528,4612194960923368357905),(1529,1040432681274695830),(1530,932345739924988058),(1531,7600923328665922953231),(1532,1040455772025569454),(1533,436884901674221593),(1534,118208238706830),(1535,8043465016613079097377),(1536,292766414593564689),(1537,111607611670570),(1538,1040455773166624934),(1539,981863890114289680),(1540,8523422700980582056135),(1541,8523413693780991590574),(1542,1080949679992610877),(1543,136904230830144),(1544,11031603344631304355874),(1545,4169256924873861890073),(1546,118208171557006),(1547,125908511481958),(1548,1044962121573064870),(1549,128107534688406),(1550,4169256927072885145629),(1551,481918149437308975),(1552,563012083009536042),(1553,8855495625550381531290),(1554,8523422703179806228630),(1555,508942495175229454),(1556,118210788769881),(1557,118761685672086),(1558,91812442529834),(1559,111607678853162),(1560,12349530278),(1561,16376553623),(1562,8855419025868774957083),(1563,87971601784974),(1564,87971601801358),(1565,109963310661769),(1566,292766964282294289),(1567,126458401571015),(1568,927828394320977935),(1569,508963937799503889),(1570,65893541281724880130670624),(1571,134156727582907),(1572,8855274911783164182555),(1573,114910240571529),(1574,119861130215514),(1575,7600923336362504347663),(1576,4612231017210325721117),(1577,56826413414915290053197854),(1578,73145841820828837337333790),(1579,4612194984014454849553),(1580,810742502202261534),(1581,3948040130970779901981),(1582,4612194984015260295197),(1583,8412557569709665771688),(1584,58035339234529919429312576),(1585,864790096045736000),(1586,7121294485151041167390),(1587,1117026313418776754),(1588,4612194984015663161404),(1589,8043645166094993940544),(1590,436899746691678225),(1591,1116998273120755879),(1592,1040455773099507878),(1593,1058472916629209118),(1594,1094503917571063974),(1595,102816753819818),(1596,101716571013289),(1597,7748542343646192287808),(1598,123314123386407213708361757),(1599,7600567523956274872380),(1600,1013397337601654926),(1601,837768498281513018),(1602,532377693099126095157727985807),(1603,9150287705671201398812),(1604,9150566928848098377817),(1605,8264979100320718872634),(1606,563016481123041337),(1607,118208238706845),(1608,1094501167718318230),(1609,1053962723422486682),(1610,9187519004480523329721),(1611,7600842272125008134288),(1612,53199082463666751791022216),(1613,4612231017211802509372),(1614,4612194978517701885969),(1615,103366643826845),(1616,121510666248348),(1617,72543592520302671315025980),(1618,120960977436859),(1619,120410080772283),(1620,134156727500955),(1621,544988885588344857),(1622,8633787863964255625246),(1623,1026944424327389329),(1624,1035883995898552411),(1625,614090803558139179633424580776),(1626,963872035687309342),(1627,1053944579802652841),(1628,8892141388778314014750),(1629,65289410570967669760229521),(1630,1094503917571219657),(1631,5030631863957386563715866889134251),(1632,129203220455454),(1633,128104850071694),(1634,1053962173465305230),(1635,508966136890007569),(1636,8634098642579275219111),(1637,1008921775722152029),(1638,544984487541735456),(1639,29319845736439718850330655),(1640,614091710584567810178229362838),(1641,1053963822531436699),(1642,1117026313418735794),(1643,123707541356602),(1644,73450914556265487358607560),(1645,74961001559291691874869280),(1646,8412584594056745943208),(1647,1022423230701822124),(1648,4612231017210392829981),(1649,8486470661088325591190),(1650,851281496925184150),(1651,8486475169637231820950),(1652,100616052662429),(1653,133602945056918),(1654,133602945056927),(1655,7084058689892809965610),(1656,70730646931632093518160014),(1657,7084252339176946802713),(1658,9150666051479267508390),(1659,111611974221965),(1660,515044415822092257841722302606),(1661,101167351988383),(1662,126454441386014),(1663,106113476067358),(1664,100616052662414),(1665,824246703410593945),(1666,8707921672960638042284),(1667,995364245246730300),(1668,8265069165717538734161),(1669,106113476263966),(1670,127005942538409),(1671,1116991675178483832),(1672,932346290217803935),(1673,7600409874877357883424),(1674,486447589735653418),(1675,1058442681200779430),(1676,62871780364736984255660168),(1677,8633945524040772264110),(1678,968375087236792473),(1679,9150679559526753444023),(1680,614091710362990689268201234599),(1681,614091710363008705866069606569),(1682,8412728729038313152669),(1683,73450729886136926427553966),(1684,124806650757288),(1685,8412557571359201657000),(1686,1090003059340124272),(1687,9150566931049000927325),(1688,6789226060323517489166),(1689,129205234262191),(1690,1099011914909573335),(1691,4612194978516896579613),(1692,8117553765420240822314),(1693,990912328102273181),(1694,4612194984015327404061),(1695,9002956961759147999262),(1696,1094478076094898346),(1697,8412710711340798935190),(1698,842260002139488286),(1699,136899801776158),(1700,1040432131183337627),(1701,102816283967639),(1702,1080993118353236138),(1703,8855148803289835233310),(1704,103366643867802),(1705,118209849516210),(1706,1040432681274720431),(1707,69823878640316744065187990),(1708,8523364137141049614495),(1709,1040437628540108969),(1710,126454440845342),(1711,126456052301854),(1712,1040418382992457758),(1713,8375664084311025746090),(1714,1121521114201645228),(1715,136351656935452),(1716,810742502202212376),(1717,869295894763380881),(1718,73449364818067722708861100),(1719,927840490828922958),(1720,981870484633411611),(1721,486447588594638895),(1722,8265123242997524987979),(1723,3948017612972643278879),(1724,16242229430),(1725,702645114417979425),(1726,711654509138894875),(1727,1008905284121591904),(1728,360331405865377809),(1729,1035926881885814886),(1730,216198623455862801),(1731,3947868970543292342289),(1732,134156727763095),(1733,8966176086144348250290),(1734,1094498966815842487),(1735,8966176069101918019757),(1736,73450914380600910689001650),(1737,1121529911972405426),(1738,136355885293753),(1739,292766964886265881),(1740,292766964819157017),(1741,355810761995763743),(1742,16242098231),(1743,8855301942176215605295),(1744,8855301948225745174700),(1745,4612194984015730008111),(1746,8486213926217247629345),(1747,1099011913835569335),(1748,14497276083),(1749,463918595744325646),(1750,4612231007314721300512),(1751,8855139752660340957216),(1752,127005942538415),(1753,94011465785358),(1754,122408351372412926619615298),(1755,8707655931444491026493),(1756,6863008500583537827867),(1757,66498483964537087903039633),(1758,1080993118353318063),(1759,66196547657538609962229900),(1760,133605830910135),(1761,65288783485260751829147798),(1762,37782510941182860168790047),(1763,123315045737123898500644930),(1764,8855495625550314455212),(1765,133605092688055),(1766,101709188137008),(1767,23878683261842879380979743),(1768,133054732378190),(1769,1094492919233421465),(1770,596758130264273693579135918225),(1771,126458870571104),(1772,702640713217089569),(1773,1094478076094881946),(1774,6973711525362110013470),(1775,8855491110951476633678),(1776,564566249851307184059699069068),(1777,65289853400915678606860424),(1778,14362787964),(1779,136354878177310),(1780,7600761173241754034209),(1781,4462605538907061055616509398958228),(1782,7084252339176946802719),(1783,7084252339178893434944),(1784,1026919682966642856),(1785,100066162270238),(1786,133053122068510),(1787,136354073067610),(1788,4612194984015663063088),(1789,74962034874220488720056367),(1790,8855491099955487432747),(1791,16644489340),(1792,1022385842474016810),(1793,554659402592785821868665602096),(1794,7600896314764337471503),(1795,8855148782950950502430),(1796,128658296430698),(1797,130304208896168),(1798,8671001163215454716076),(1799,136351925583930),(1800,136353804828750),(1801,136350045888542),(1802,614061785242755238289490698271),(1803,8855301930079440609313),(1804,864774697848676383),(1805,711652310518341665),(1806,136355549462640),(1807,126456052252696),(1808,330786532045534301110056706564481326768153),(1809,711654513232846881),(1810,1080962878159519856),(1811,9150512885652569923662),(1812,8523418197380820164758),(1813,9150422813660022513722),(1815,1094503917571096749),(1816,1116976278793887833),(1817,1116978477548707933),(1818,601697196515760745641303859225),(1819,927827291655610446),(1820,1080949679992873053),(1821,711652310518079505),(1822,963853891463290969),(1823,126458468679770),(1824,15436791932),(1825,136354073329754),(1826,136353804419100),(1827,136355549724784),(1828,8855139800492855271457),(1829,8855491110949261787196),(1832,8670987648569691291822),(1835,4612194984015662809105),(1836,9150688571675958173881)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574519,get4 s2574519 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574519 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x38b63ca85e70f39 0x5450783a108ed 0x2f4c28c89da802b 0x283c5cf851a941f) (w 0x6c056827917a6 0x1fa41088e2105b6 0xda4257460d8c1a 0x183671a860c941f)) (q (w 0x2a3e0c58d21151d 0x6a5cfc2d11ad9 0x9dc5958b9f1aa6 0x278429e87489657) (w 0x335428d8b9f815a 0x2cac68d801b0c5e 0x8443068b2b84ee 0x179c41b460d8fd2))) (q (q (w 0x179c36148378bca 0x22de28088b710f6 0x348643085ed1095 0x1b046b6c5e50d85) (w 0x213c5af87069c43 0x17944224e358f3a 0xdfc60b8b4e9c9b 0x1e7c0e98842969f)) (q (w 0x39342008dd09c9f 0x1bac2554e538a02 0x12ae298837f182e 0x395642585ed1071) (w 0x211a56cc3b315b1 0x20e4420896d0a22 0x201a288c84f1096 0x114c43889f715fa)))) (q (q (q (w 0x287c1bf842b08ee 0x2c427a8af50fc2 0xec20083e695fb 0x11dc1b8837f1c4e) (w 0x213c4238afd08f6 0x394a57ec0b10f3a 0x2a3457e848d027a 0x1834319801b0c5e)) (q (w 0x4643494e5b8fd2 0x1e4157835706a2 0x1b2c2758559010a 0x11dc229887113ee) (w 0x123472d8a1f06fe 0x4f405884f515fa 0x18bc3f4801b0c66 0x2bd43f04afd951a))) (q (q (w 0x2bd609e8e53108e 0x394e319862f0c1a 0x17f25a7c531169d 0x394c2468e2712da) (w 0x147c67a8197169e 0x1834058821115fa 0x18bc3f4801b0c66 0x2b6433d45fd951a)) (q (w 0x144628e884f0a22 0x1dc15983510231 0x5cc4ed81a90102 0x131427a88b71286) (w 0x844319862f09fa 0x1a6c53089da8cf7 0x4f427e84c50cf6 0x19ee10885fd151a))))) (q (q (q (q (w 0x19ec23d869b08e9 0x84400d8a8d0bfa 0x20dc28845fd8fd2 0x18cc09e862f15ea) (w 0x18342fe82d71a1a 0x18bc69045118422 0xb5c6868511091a 0x183405884f50bfa)) (q (w 0x17f641b8e548a23 0x14fa33dcdd10fc1 0x3934423469b8a56 0xfc42bb864e906f) (w 0x114c49e887106a2 0x2d3c50f84770a3e 0x394c49d801b06fe 0x1fa405884f50c5e))) (q (q (w 0x21c631985110c1a 0x276a45bc5e71039 0x6c530c0ad04ea 0x14443f4821110e2) (w 0x19ec200883690e3 0x2b662f28846951b 0x211457ac5ed1069 0x1f642f687de95fb)) (q (w 0xcbc0b983589a43 0x3936056893c9ba3 0x322446989e90981 0x2d2426284cb1c66) (w 0x100401d8e3105ea 0x2c431788471c4e 0x21c42468511027a 0xdfc23b45118c66)))) (q (q (q (w 0x18bc242893b13d3 0x11ec05884f50a22 0x17f2288c7e910e2 0x144630685110c5e) (w 0x12ba306cd850d85 0x1fa623a84790726 0x1e32438c37f1109 0x5cc08c493b9916)) (q (w 0x394e1898c1e9917 0x2f6a72ac5e50e51 0x2f6e28887170c66 0x31641ac82291321) (w 0x984729499198ca 0x264412a8a8f06b2 0x35ac317820d0e4a 0x18bc39585e70e46))) (q (q (w 0x319a4c8c5110e22 0xb5c2c682a38546 0x83439285851322 0x18bc39585e70e46) (w 0x1cb438886330e4e 0x18bc3958e550a22 0x4bc7118e3b0d4e 0x163628880b117b6)) (q (w 0x14442c6848d1a15 0x143c0568b4e8b1b 0x1c9c39688fd1b46 0x1cac72a820d0e4a) (w 0x1c442c6862f0c66 0x18bc3958cfd0a22 0x2d44186458d8a22 0x2a3e13b839b1323)))))) (q (q (q (q (q (w 0x18bc5a8c5e50e55 0x16345478bdb8e52 0x1c92547c51109ea 0x21b46a0850f03aa) (w 0x1c9c2f287291b1a 0xb4462c832d0c66 0xb6c395858d05ae 0x756288872d151e)) (q (w 0x1ca46c7851b1a3d 0x1cac19681d50bca 0xb4416d82d718b2 0x7562c68511151e) (w 0x388a288c46f13d5 0x37222c6cd69066a 0x9845af49eb8a32 0x35ac66a86c7151f))) (q (q (w 0x13bc35189eb031e 0x1b9c36782110a32 0x1b5a632c6330dc2 0x1b1c26284cb0a92) (w 0x319436f88b109fa 0x75431786e70d9e 0xab40e98c2c98cb 0xd6413686df0452)) (q (w 0x8442c68d6913d6 0x4bc0ea86330d9e 0x1b7a2c6ce231ad6 0x98418989eb183e) (w 0x68c12a82ad06b2 0x388c3518d6b0b1a 0x1b3c632812f0282 0xab631981d50422)))) (q (q (q (w 0x29c2c6c5e90035 0x1e645af870293d7 0xabc13084ef1092 0x222415649eb93d6) (w 0x38cc0448706855b 0x226427879d1a1e 0x34743cd8a8f0e09 0x13f260fc6230bca)) (q (w 0x34743114c2d9c66 0x17943724c65851a 0x1b0a685c6e319fb 0x37264238d6989de) (w 0x179441b84ef0d81 0x9ac68e48379b92 0x37266868d0f0c46 0x131471dc0eb0231))) (q (q (w 0x25451d84fd100e 0x394e686884f1a1e 0x179468e826b1715 0x35ac7298e558c46) (w 0x18bc3198d0d106e 0x382c682483782de 0x382e19a83371a52 0x342c1088d0d106e)) (q (w 0x20de0ea82ad0c5e 0x37266b5862f1b91 0x3722500c09f1401 0x5047108d6b1caa) (w 0x18bc0ea8d0b106e 0x343a41bc2ad1a1a 0x1b026e4cb8b0bca 0x2f4461689eb0bca))))) (q (q (q (q (w 0x179460f884c93d7 0x9446868089183f 0x20dc4f5817706b2 0x18cc31781d51a16) (w 0x17943824089855a 0x394e09b8707185b 0xab431788370112 0x31963178c648113)) (q (w 0x307c68e82611c69 0x12c0364c1f8c46 0x250c1fc83b31c6b 0x251410484fd0a02) (w 0x13d41088c65067e 0x18cc31789eb02ee 0x342c0448e5306a6 0x20dc0ea82ad0c5e))) (q (q (w 0x2d3c6cd867a8113 0xd641148623014e 0x343428f8cf5032e 0xcdc6e4433f82de) (w 0x342c686833f066a 0x2240ea82ad0c5e 0x18bc6858c1f0c66 0x1212044c1d5055a)) (q (w 0x13d431782ad9492 0x33f219fc08908f6 0x75419f86e30c5e 0x20de6d48d1c867f) (w 0x33a19fc889067d 0x27ae0538d1d00ee 0x188a60fc5e50dc5 0xcfc685847b106e)))) (q (q (q (w 0x2260ea80890c5e 0x1b9419fc5e70db9 0x16b2632c1d5106f 0x382c1ac825d03f6) (w 0x18bc0448c6484bb 0x18bc04485fd1112 0x319672b86a68113 0x353c353840b1c0d)) (q (w 0x68c0ca4d0d8e4e 0x353e0538dd30566 0x18cc6868d6b11fa 0x75436487210c5e) (w 0x3436044820d0e4a 0xc8431989630e4d 0x1c9468686e909b6 0x224388872d041a))) (q (q (w 0x384a5edc08917b6 0x2245ed87230c5e 0x14646d186de8113 0xb5c16d82a30a1e) (w 0x18cc37086cf0dce 0xcfc0ea808905b2 0x22416c82db0dca 0xb6c3728c1f03aa)) (q (w 0x2260ea808905b2 0x2f6e0ea862f0dc9 0x2245ed82d9127d 0x307e13b8c9e97b7) (w 0x17942f48b2b0dc5 0x7545ed80890422 0xb6449f808883ab 0x1bf40ca408983aa))))))) (q (q (q (q (q (q (w 0x1b8424187f083ab 0x1a9420587029657 0x327e140818097b7 0x343641a85f30fe1) (w 0x368e37f85f30ded 0x372636784830f15 0x2f6e2808a4317b5 0x2f6c36284ef1091)) (q (w 0x1b1c24186f697b7 0x382e2428bda9c0f 0x2f6a729c9e50111 0x5746744e559af6) (w 0x18cc5ed4e578112 0xdfc3598b3897b7 0x321c24280af08ee 0x13d45ed847b1c62))) (q (q (w 0x35ec044862f0c66 0x394c31785fd1cae 0x321e0b38ce897b7 0x2f6c044816719f5) (w 0x34c6e1801297b7 0x2f6c0b18cfa9af7 0x14641514bdb8112 0x121472b8e548547)) (q (w 0x2f6c16d82d909ea 0x1fa429e88629b87 0x28e43ce486388f2 0x394e1ab8bda9473) (w 0x1226e1c6331b85 0x2bc093812b0ab2 0x2241088dc31cab 0x6a43094dc39ca6)))) (q (q (q (w 0x8447298dc30353 0x370e5ed82d70112 0x59c72bc0f11599 0xda42cc8bc69cb7) (w 0x2b3404185c71176 0x59c10881e904f2 0x2246e18c871cb6 0xb6c16b86330546)) (q (w 0x218c3094bc797b6 0x2bc13c84411492 0xb6c16c84f5178e 0x2246e1816717b6) (w 0x8446e181670352 0x218e5ed82d70112 0x188a557c42b155d 0x2f1e4318bdb05b6))) (q (q (w 0x11d423d8a8d09f5 0x250c0d480830ab2 0x2f1c0578127123e 0x370c0b38633190e) (w 0x2f6c16d82d710c6 0x6a604484f50422 0x367a16dc3cb19a5 0x14ac1cf48638422)) (q (w 0x2a36198819c873f 0x21921e1c5f70785 0x9a450d486580fa 0x2f1e13d8d8a9437) (w 0x3392129c2531ba9 0x148c3454bdb8522 0x60e0c185128d17 0x2b22289c2771b21))))) (q (q (q (q (w 0x14941634ac984f6 0x321e09f885e858f 0x348a0c2c1850c05 0x14642e146038316) (w 0x94e199825299a7 0x10a20c1c5270305 0x18bc705442986ce 0x18cc0b18167025e)) (q (w 0x57627a808902ba 0x6a404480ef1599 0x394c48d415d82ba 0x226044815d0352) (w 0x1b0a0aec2010329 0x343a0b3c6b50bd2 0x161440841a991ea 0x23d64298e028d6b))) (q (q (w 0x1ca211bc23718ad 0x1c2262bc7190bde 0x18d44094ce581ba 0x362e2028daa9a47) (w 0x3646044863511e5 0x205a486c19f1219 0x69467a46818d02 0x1e2c240878e9b3f)) (q (w 0x314662886fa8f17 0x9dc28d8d1b19a9 0x370e2058c069b57 0x200a6eacc9d0d59) (w 0x12ac5a74e039476 0x2d3e21e84bc8957 0x1e3c38e88b11021 0x1722458c8190df6)))) (q (q (q (w 0x9e423c853d1b2a 0x2bc22086131492 0x361e6c388108b93 0x33ea4dac9b506dd) (w 0x11ec57545c98b92 0x1d94044881895d7 0x382e2f288148ecb 0x2f52729c9ef14e5)) (q (w 0x6b40c085210a4a 0xbf410c81f10502 0x3840e988af1542 0x1fc42408812835b) (w 0x1e2c3ce4281908e 0x35f46b8871a8a43 0x2a8606e8bc88f17 0x205a72dc031115d))) (q (q (w 0xec0d64e0b9c16 0x13e613b84f89cbb 0xe9c31a80891c15 0x2b062878ac09c17) (w 0x223a452cd911149 0x36ac2898e5f815a 0x3352289c8a51c16 0x144c4368d1b173e)) (q (w 0x144e7058277114a 0x224436cdd7102d 0x2792452c635074e 0x2a3c1574b9f86ae) (w 0x1d943c786fb015a 0x2e7c38e8357151f 0x22431a8d911c16 0x1e3a68dc513074e)))))) (q (q (q (q (q (w 0x34c26c3c6b91b0e 0x1ae4429802d015a 0x2e7c38e8d1b02e6 0x18cc4098d9106ae) (w 0x382c31a83a70112 0x1724547871c82e7 0x36444528e0b02e6 0x144c1d380890c6a)) (q (w 0x204c4298d8686af 0x6546b588f490a7 0xabc0d18cd104da 0x204c40880ad0566) (w 0x35ac12e48f5901a 0xabc0d1826d032a 0x23d428c80ad0566 0x5cc406876506ae))) (q (q (w 0x364431988a51c16 0x144c1d380890c6a 0x83c1e9859884bb 0x2b400a807103d2) (w 0xd4445888530042 0xb6416b8cdd0546 0x172438e825d06aa 0x203470588a502e6)) (q (w 0x144c1d380891b22 0x17f200ac6350c66 0x354c450417384f2 0xcd40ca417382e6) (w 0x36c400a41e9866e 0x116c3f4417382e6 0x292413c80ad0b8e 0x22842fe820f8882)))) (q (q (q (w 0x9760b982d90c6a 0x1632151c0ad1215 0x147c16c8635041e 0x6941108cdf03ba) (w 0x5412e8d9f06aa 0x83e319817305ae 0x213c42382f11081 0x337c0e681dd041e)) (q (w 0x6946cf82210a1e 0xd5400a863304ba 0x1c4a00ac17305ae 0x1aba0b9ce191c36) (w 0x42c035415382a6 0x554367406b80de 0x286c66a410b8f0a 0x26944f0420f8a36))) (q (q (w 0xc6c655425d84ee 0xcde0ad8acc85b3 0x241a1a8c0ad13b5 0xf4512435582c2) (w 0x144e18d879a86af 0x18da2ccc0850569 0x5ea2e4c4f5002a 0x36cc1884765807a)) (q (w 0x54e0a986d090a7 0x2296045816d0195 0x11ec24084750035 0x23d66f687129163) (w 0x1e224d2c26105fd 0xb3442f49f393e6 0x2a3e0568b42944b 0xc425cfc16d0229))))) (q (q (q (q (w 0x33760f08cd184ea 0x1ba266fcdef0f4d 0x23d647a814f0286 0x346e3d181430e2d) (w 0x34c63d781430e45 0x1ec43d389d90f45 0x361e2f38d309ad7 0x257e067895f0195)) (q (w 0x1a26c8c0e911e9 0x145c4274dab8022 0x37b64b682fc9b67 0xbca6d9cdb30f39) (w 0x21c0cf8293018a 0x11046e58a49056a 0x340a149c0ad04f2 0xc4c6a84def82b2))) (q (q (w 0xc440f0820e9c17 0x27c155420f84ee 0x39862f387fe8557 0x132c731c31b0355) (w 0x9e41a888a09ccb 0x28ec3cf43518bfa 0x39a6463884c9ccf 0x39ae2fe82931141)) (q (w 0x882736c01506a2 0x2a52737c249033e 0xe5c0684a95810a 0x398c41d4e718726) (w 0x39ce71685e70f5e 0x27942e3845f1175 0x219c1f84e7584f2 0x1ee426d86f09cef)))) (q (q (q (w 0x39ee73883849cf3 0x179c7398cb10ffd 0x20404185ca9963 0x17f4736851b1ce7) (w 0x22845308cb09cfb 0xfb41da4e7f802a 0x77411185b10afe 0x34a42b282430b26)) (q (w 0x22ec0cf836706d2 0xabc15a85c7052a 0x20403d80831ce6 0x39f42e48e6d1cfe) (w 0x265445043ed8bfa 0x20c2e382af1cb2 0x39f41f6808100f6 0x1a8a1f6ce6d0bfa))) (q (q (w 0x2b322b2c15702aa 0x546c34e59825e 0x39661f68e591cdb 0xfb273fc12f13b9) (w 0x39b61f68e7f1cda 0x1aba73fc9ef09d5 0x5366ec86f1029a 0x1ec071812b007a)) (q (w 0x5472c8d87025e 0x1eb21f6ce6d07da 0x27926ecc7210286 0x2a42fe82790cfe) (w 0x181233fc0151cd6 0xe8c1f44e598636 0x1e7472c884e9cd7 0x3a060568bee9cdb)))))))) (q (q (q (q (q (q (q (w 0xd2443fc87f05f5 0x17f41078e6c9d07 0x1edc33f872b100e 0x83e1a8801507da) (w 0xd461d98b0713ed 0x1b4a33fc2771159 0x70462f48ad8276 0x1ada4fbc225044e)) (q (w 0x6447064b0790be 0x2e943ce4e0d8a52 0x1e22736c6c3109e 0x124445d4d139a26) (w 0x9e422085ca9d0b 0x2f9e0568be69d0f 0x1d2234dc69b0dd5 0x1d2628f86eb815a))) (q (q (w 0x3a26236851f1101 0x184a745c4331575 0x26ea72ace55034a 0xe8c5624e8d875a) (w 0x3a466d485ca9d1f 0x126424b882d06dd 0x235c1e5896e9d27 0x27bc2208a729d2b)) (q (w 0x2b5274cc51b1d2f 0x2b564f78a73138a 0x1e0c3558bf10ecd 0x3a760a586a29d37) (w 0xd5a74fc44115e5 0x11045274ea1814a 0x2944e58af69d47 0xda421b8a089397)))) (q (q (q (w 0x51c0a886a49d4b 0x3aa605589409d4f 0x228a74ece9d0d8d 0x81401448a38886) (w 0x3ab660488509d57 0x1e5c3cc8d3d0f3d 0x126c4e54eaf8dde 0x3ace1dc83f69d63)) (q (w 0x3ad63608bf10f35 0x258a75bc23d0d59 0x3a9c74e4eb98636 0x1b3c0a386ee9d3b) (w 0x3aee2f5877a9d4f 0x1da275ecbc90f2d 0x2f2440442c18582 0x202275fc8430fc6))) (q (q (w 0x328c4004ce599ca 0x33966728ebe9947 0x1e9c3d8844d0f71 0x1bba226c7b30de2) (w 0x1e343c487971426 0x3b0654b83489d7f 0x210c3f18d771011 0x4d43524ec38e5a)) (q (w 0x179c3ec4ec5827e 0x10ac5484ec78fc2 0x3b2e2fa87ae9d93 0x2bc6734ecd8ed2) (w 0x35d4508871c9d9f 0xb643644ed19022 0xb6638e87130e56 0x1f4a769c9310e25))))) (q (q (q (q (w 0x50c3d84d1b9a36 0x50c3d34ed59022 0x1e8c18d8e4a9daf 0x204c75c88109db3) (w 0x3b443fc4eb98f52 0x3b6e6bb87269da3 0x1c9276bced70e35 0x35c5e44edd9daa)) (q (w 0x3b8611a88ae9dbf 0x3b8e36b81470df1 0x3b9638d81350df1 0x1bc436881310e25) (w 0x3b9e09d86c68263 0x3ba670f81551d99 0x1b7a5ffcbff0f4d 0x328a775c7b102aa))) (q (q (w 0x1f8a776c7a70636 0x3aec4204eef9db2 0x3b6e76d88029d77 0x42c778c0a512a1) (w 0x50c5a44ef3825e 0x3bde5578a4e9deb 0x14641eb89ef09e1 0x74c32a4ef9963a)) (q (w 0xd941b384ea9df7 0x1b640a886b89dfb 0x17d441d45658aca 0x3c060d587e09dff) (w 0x3c0e3898d770f61 0x181c5384f058f46 0x74c2c4460789fa 0x29c66bb8ed48b13)))) (q (q (q (w 0x39fa76aced70ff1 0x39fe58e851907ae 0x1caa764cec9149d 0x2042783c71d1cca) (w 0x3c0472c8f099aee 0x11d2780c31b1e0e 0x24040538af995f2 0x346c39282d9074a)) (q (w 0x346c53884c51e02 0x131478284c51e02 0x2a446f342d98c56 0xb6473f8a4f0856) (w 0x18c47548efd098a 0xc6c30342d98c56 0x1e9c76b880714e3 0x18ac16c87f90e36))) (q (q (w 0xb667548631098a 0xb62729c50f1ca5 0x17d43b842d98c66 0x3b0e2628ec29e03) (w 0x20ec2f3862b109d 0x3aa43188ec31cfe 0x24cc4da42d985b2 0x139c2748c08936b)) (q (w 0x10ac6b3893308e6 0x3aec2c28699157a 0x3b62604c4c51c3a 0x29246044ec3898a) (w 0x1eba604c2d91d86 0x3a62761c7b70bce 0xb642628eed1812 0x38744b18eba9813)))))) (q (q (q (q (q (w 0x24046bb8eba9ddb 0xb6460486369e0b 0x2382783c6351813 0x1d0c3454f0b802a) (w 0x26841c681b503d6 0x14c42c284fb0b4a 0x3aec18e831f0802 0x3bb448b88ab1c3a)) (q (w 0x13147838f0b002a 0x29ea0f5cc0905b2 0x2abc37f45a58856 0x13146508ef9149e) (w 0x2b5a53dc1eb0bce 0x20d457985a58b4a 0x26d2557c4c5104a 0x174a2d2c4c50b4a))) (q (q (w 0x1ebc39d87c31036 0x169440e8acb070e 0x139c2748aaf098a 0xb640f585e714f6) (w 0x63c1548cd4955f 0xdf42cf8b1508ee 0x1ebc5658b1d0a32 0x2abc18d87ad122a)) (q (w 0x7ac2f38a7b09d2 0x3bdc38342a985b2 0x7ac2628ca11df2 0x292445542a98552) (w 0xaa427384e90b4a 0x34c2154c1eb05b2 0x203c65885a59d52 0x1caa53dc2f50bce)))) (q (q (q (w 0x22ac7678aaf9cb2 0x39fc53d88170f6e 0xaa60f582a91dfa 0x29ee0c9852919a9) (w 0x22aa604c6350551 0x302473f8cb1802a 0x2c72154c1eb0552 0xc6c2f387ff12ea)) (q (w 0x39fa4bac807098a 0x25d43d38e610c6a 0x7ae0f582a9100e 0xe3434542a98c5a) (w 0xfec1fe842e92eb 0x6d44ba4b1d888a 0x10044d084fb167e 0x1e8c3d987b10f52))) (q (q (w 0xc6c18e831f0e66 0xc764b18eda836b 0x20f43d88ef50e49 0x3b44777831d863a) (w 0xaa473f81b51d52 0x17ec16c84c50a62 0x17d43b6431f83d6 0x17d43bd49758fb2)) (q (w 0x8f435d48339066 0x396438b4c099262 0x3b4276dc7d30f46 0xb8468e431d863a) (w 0x3b440b98b489da3 0x2a443fa87270e3a 0xf5c1e585790b82 0x293c215845509d6))))) (q (q (q (q (w 0xc7c0f584c5063a 0xaa47548edb1dfa 0x3b24389431d85b2 0x3bf4754831d0636) (w 0xc76262831f0552 0x1c9a3fac13d1691 0x17d43be4cad995a 0x17d43554ec9906a)) (q (w 0x7ac317831c9db7 0x2ffc0528ce6863b 0xc7c26284ff1dae 0xaa43fc84011dfa) (w 0xb6418e88030fa2 0x33920f5c1eb0c5e 0xaa60f584c51df2 0x2bc16cca910e59))) (q (q (w 0xc743168dfe863b 0x26d41be842b08ee 0xaa427384e91596 0x7ac4048831098a) (w 0x2844754872c8553 0xaa473f8843074a 0x7ac40487e3098a 0x20ec2f3884e8553)) (q (w 0xc7e2fa8782863b 0x7ac154862d0639 0x20ec767831e97ff 0x3bf4527842b05b2) (w 0x7ac40484c517fe 0x1a6441041eb8552 0xb6609a8ee68553 0x181a18fc50503d5)))) (q (q (q (w 0x1f4c5ae87171a36 0x2ffe3f087a30636 0x245a672cf090e39 0x255c1d343c5878a) (w 0x3241598bf3032e 0x32e403680710056 0x374c67281430e4a 0x4bc1d583c5014e)) (q (w 0x3c0c2f586371cc6 0x1edc5578816878b 0x2ffc5ae83c5155f 0xf641e884ed098a) (w 0x11642578e7f09d6 0xf160f5831f1dfa 0x2d7438d8ed70c0d 0x201c3d387f90636))) (q (q (w 0x13b426284af078a 0xc7c0f584591dfa 0xf6635a8812878b 0x1ad627e89631c2d) (w 0x3ae435a8a931079 0x12843158ed9036a 0x14c473f83c50bf6 0xc7c0f5847b098a)) (q (w 0xf162f38834836b 0x1ad622c8b5d095d 0x2abc6eb8d871475 0x13f235ac47b0d6a) (w 0x1ad43fc8b5d1dae 0x13b423d84c5095e 0xc7c0f584591dfa 0x29a436946b5836a))))))) (q (q (q (q (q (q (w 0x5cc27e4a938f46 0x17d40eb804c955f 0x2ffe407861b0c1e 0x13f40978ce91dd1) (w 0x2ffc250847b098a 0xc7c0da86b509da 0xadc6e541b583d6 0x4ec6cc8773118e)) (q (w 0x1ea438e86d90636 0x12840da8aaf0942 0xc7c23d84c50d6a 0x5448b41b583d6) (w 0x5be0b78ef08d6b 0x547828f0b0369 0x3bf422c84af02de 0x7ac18f84ed036a))) (q (q (w 0x6d400a8df7098a 0x200a0b7c1b50c5e 0x3612557c7d10802 0x18bc6584bff839a) (w 0xc7c0b78e7f1963 0x3c043ff416f836a 0x50c5ae872c836b 0x11ec26284af09fa)) (q (w 0x116477e881909da 0xc7c0b787b903d6 0x128453486e696bb 0x11ec26287b916ba) (w 0x7ac18f816f1032 0x5bc00a8dfe83d7 0x5be0f5862f03d6 0x13f20f5c6991d75)))) (q (q (q (w 0x275a18fc7f91912 0x275e294818d0a56 0x1bea534ceeb1021 0x4d438e4aa19542) (w 0x23d647a87a90df6 0x3321e2c3c5108d 0x1c9a5aec08b0142 0x20b265cc7170802)) (q (w 0x53c37c48b7916e 0x2a843e94ce58f4e 0x1ea2550c8110ff2 0x1dca0a9c56502a6) (w 0xdf45fc45658bea 0x37a43d14ce78a32 0x225e44b87b29b0b 0x20cc4ba8af10b85))) (q (q (w 0x284c3894af18a36 0x361e3d187b10de2 0x1e126f4c63109d9 0x3b0448a4e639d5e) (w 0x210c509872c9d5f 0x1b240a386e89d73 0x1f8a098c13105b2 0xc9c75c42d99182)) (q (w 0x1c041d28c209183 0x73416c88c10e12 0x3abc60683130c9e 0x246c52484c51b0e) (w 0x13140b78de91cc6 0x308627685050a0e 0x141c610891b0261 0x5bc6f48e6309da))))) (q (q (q (q (w 0x141c2764c21898a 0x3abe7768dfe8a0f 0x253c11d81830ad5 0x1c041928977074a) (w 0xb6446087090e0e 0x361c7578b7f181a 0x2f4a0c1c4ed098a 0xad4460c4770a7a)) (q (w 0x14c40c18277014e 0x60e27689f50936 0x146c4558d1f13d5 0x126c27885070306) (w 0x37a40b78e631842 0x1c9a0c1c4c509da 0x4d439687251a7a 0xe0a283cd871ace))) (q (q (w 0xad423b8bd30a7a 0x60c2838277014e 0x398c610849b13ea 0x13b4650816f098a) (w 0x36246a141839bd2 0xdb41b4845508be 0x115455541838306 0x328477c8ea286db)) (q (w 0x60e27685050306 0x1c6c36b80a51565 0x328a283c135028e 0x1be419384c51bd2) (w 0x25de0c187a71012 0xd3a4f5c12f069d 0x243c34b89eb0a0e 0x200c27883d70796)))) (q (q (q (w 0x25dc77c863106da 0x1e3437c87a7064e 0x32840b781831012 0x60e276863509da) (w 0x1df21b6ceff0f05 0x25c2283c6e1057a 0x25c43b446978076 0x60a4b8cc4f0f5e)) (q (w 0x1e3a0c1c4ed0c5a 0x13b63c486ad18da 0x3bf422c862b095d 0x18c40ac8ea912ef) (w 0x9c462f49eb8306 0x1d741498e0e9557 0x60c07f810d02de 0x389c54942938c56))) (q (q (w 0x1d742764a938fa6 0x434097816f098a 0x2ace0c1863101fe 0x2934549842b03d5) (w 0x5b451c830d04ee 0x4bc0b784c51566 0x18c431580ff021a 0x5b458341eb8306)) (q (w 0x2d2c3b8831f057e 0x7ac3c687a7100e 0x13143158293074e 0x3fc086812f02de) (w 0x383a0f5c1830c62 0x3fc086816f0eba 0x2e40638bf30c56 0x7ac0c1863112ee)))))) (q (q (q (q (q (w 0xa4e27e87f88173 0x8541198a3b0d71 0x2d2c48a830f039a 0x18ac23d84c509da) (w 0xe9c6208293074e 0x11ec4bb816d0172 0x4bc0b784c503d6 0x60c31880ff021a)) (q (w 0x1d743cf40b993d6 0x5bc08680ff0172 0x2b467540b98306 0x18ac3ce41eb834a) (w 0x5bc0f587670bd6 0xa4e63686a683d7 0xc7e51883a51d75 0xc7c36185eb0d55))) (q (q (w 0xa4e48b88e10526 0xc7e1878aab0619 0x7ac48d84c50525 0xad24bbc6310172) (w 0x2a4e0d289eb815a 0x7ac4bb8aab84ee 0x11042e349778c56 0x35fa559cbc30602)) (q (w 0x343c6ee8c630c0e 0x13143308ab311f2 0x1d7419983310626 0x25dc127862b01d2) (w 0x2e40f5891b0c62 0x37646bf49778306 0x18ac3308ab3032a 0x3a43ae83310666)))) (q (q (q (w 0x246c4bb83ab049e 0x60c31880b903d6 0x18ac5558df683d7 0x7ae0f5816f0f1a) (w 0x13b6262863109d9 0x8cc13b8edf10a5 0x20443d486b90526 0x2782429cc410fa6)) (q (w 0x11ec66d80a71182 0x214c149827709fa 0x18c4315891b074e 0x2e40b784c509da) (w 0x33a4707429383d6 0x320c16e8d4e89db 0x452429cdd30f26 0x214c01088c18116))) (q (q (w 0xc4c3b38bc901ae 0x1c4451c86070bd6 0x2e4262879d09da 0x1e7c3c487970526) (w 0x60c318878f0f0a 0x1a7205cc62b02de 0x13b6072829384f6 0x35c30383130eb9)) (q (w 0x214e2628ebb1792 0x12cc1f28b1d09f9 0xe94429882b12ef 0x2384480803b1d76) (w 0xe9c48b85b308ce 0x7ac05c863109da 0x37fc48a84c50306 0xccc0f2831090a7))))) (q (q (q (q (w 0x28e613b8c1f020e 0x2e40f5818310a6 0x234c34e40b98c56 0x18ac3c68df704ee) (w 0x7ac0c1816f0172 0x50c77987108173 0x245a429c7850f1e 0x7ac2764aab8c62)) (q (w 0x50c48044ed8306 0x214c55584ed122a 0x60c05c816f0c62 0x18c405c88531472) (w 0x18ac0b7818303d6 0x252a05cc62b1d32 0x159440741eb81ca 0x2e631980b889db))) (q (q (w 0x139c2748d251369 0x10ac7298a588acb 0x1e5c3cf87990d32 0x392a4dac4c50f12) (w 0x23142e946a18d42 0x21043d8883d096a 0x1a643e2873d103e 0x2b2c1c386a11bfe)) (q (w 0x10ac26285290b82 0x14145968aca870f 0xaa647082a90ba7 0x15941be8749070d) (w 0xaa21c3c5291596 0xe1c539842b098a 0x198460f42a989ce 0x18dc1c382a9144e)))) (q (q (q (w 0x5bc0c180b9136a 0x1a0c51689a08553 0x1004191856b0a2a 0x1e643c783a512c6) (w 0x1e5c3c8879f0f0a 0xe1e29887310f12 0xe1c3af83131c95 0x145626285b30c5a)) (q (w 0x20644088a591025 0x89401589768acb 0x1c9c51886bf048e 0x16cc2338b491046) (w 0x1a0c1d288c28d07 0xba400780d48d07 0x159434183ab02e6 0x444199810d1a52))) (q (q (w 0x16f4239875f0a7a 0x3aa4287862d098a 0x18b41c384410a2a 0x171a088c4c50b66) (w 0x1104088860f04f6 0x13142d9862d070e 0x14560d088dc8223 0x1d7c199801f0329)) (q (w 0x27bc5e084eb06d6 0x16cc26283870222 0xaa431680b902de 0xadc44841118306) (w 0x1b4c0aa8c1286d7 0x1f4c3d187dd0eda 0xf661ec8818870f 0xe9c2b2c2351bf1))))))))) (q (q (q (q (q (q (q (q (w 0x1e7c3c287990f1e 0x1d7c2dec7890f2e 0x41c14946838c5a 0x16f631685bd0d06) (w 0x1ea440988ef1121 0x1ea438e86d90276 0xaa408885bc8d07 0x44605c818302de)) (q (w 0x1e343af83131945 0x5bc26281111012 0x3a5a088c0b90306 0x1e641d2856b0a1e) (w 0xaa63c487970f3e 0xaa42dec32f0ebd 0x60c088816f0172 0xaa42de878c8553))) (q (q (w 0x18bc088818302de 0x17d43b341118222 0x161453b8af08553 0x444419836d1d92) (w 0x3a1a05cc4c50172 0x2e608880b90a36 0x2e43ff8e871e01 0x38b205cc1110a36)) (q (w 0x4460b780b91cfe 0x60c6928a491c1d 0x446088816f0f26 0xd222dec0e51645) (w 0x41c59145b58b6a 0x2e40f081830ebe 0xf5c1e5890e820f 0x115422c8a4e8d43)))) (q (q (q (w 0x41e08381108e63 0x14644eb8ce715a9 0x2e408386311156 0x29ec6928a488e7b) (w 0x4440c1873d04ee 0x1cf473f88aa8e7b 0x39fc53047498172 0x41c39e87490172)) (q (w 0x44631681078222 0x5bc154c2a90f29 0x1cf608880b91cfe 0x4a4096810d10c9) (w 0x16f40e6897d01ca 0x3b2476683a7046a 0x1df434b87268253 0x386c5a445bd906a))) (q (q (w 0x4a42de89710d06 0x131475184a1070e 0x18ac2bf81cd074e 0x41c0c1873d0d42) (w 0x1cc427583cb07ae 0x44477e80b91cfe 0x1e62094c1070c5e 0x1e243c788531692)) (q (w 0x18ac0c1816f098a 0x397a0b7c111020e 0x15e40b788d11aca 0x1cc427583d70796) (w 0x44473f8efd020e 0x41c31781290172 0x1bc450987b08173 0x1ba40a586a6820f))))) (q (q (q (q (w 0x4a66c287d28223 0x5be381814f1025 0x60e40b81430e55 0xe1e3b981430e1d) (w 0x4b21ebc3a515f1 0x4422dec1270eca 0x17c442541119d8a 0x17943c046838bd6)) (q (w 0x1a86341877f0d2f 0x2e2a398c0d70971 0x88c1d3473d8382 0x1d962688aa88e93) (w 0x176c0ca4791874a 0x2afc3b648538cf2 0x1bb43b887830ef6 0x231611283a69187))) (q (q (w 0x16ac2d481f70d15 0x23761d688d691a3 0x104c477cb591641 0x18bc341490f91ae) (w 0x10443586c092e3 0xaf4422851f17f2 0x1b8c31583af02aa 0x12845ac881510e2)) (q (w 0x1a0c41484990926 0xa746bc8d9d06fe 0x367414e8d791642 0x25f631787b492ef) (w 0x1b024bbc68312ee 0x1b8c2098845113e 0x12845ac88151cee 0x20a423d84990926)))) (q (q (q (w 0x25dc46b837f0d06 0x2c846ce829d1af2 0x227e14e8d791b3a 0x25de11a83a91121) (w 0x8f4382816d0d81 0x25c43da834d128e 0x21343158845025e 0x191400349b58d06)) (q (w 0xbc11e834b064a 0x191659c8704800f 0xaec00386c102da 0x1d0441389b50572) (w 0x4bc4b887b50162 0x18b440a8401109a 0x1f7c341862b108a 0x5643224007913e))) (q (q (w 0x213420080070e52 0x18b43158815108a 0x227c3ef8683025e 0x19163158844800f) (w 0x20124dac4c509fd 0x100427f84cb087e 0x1a0c6ce862b108a 0x128423a889f0fbe)) (q (w 0x367405086831b3a 0x284e316881493df 0x2b8a4f7c68313de 0x27bc4264a3986e2) (w 0x367425089ca93df 0x284a003c0070d06 0x27bc0038df50286 0x1a0c14e89710f6a)))))) (q (q (q (q (q (w 0x25c641485d2800f 0x272e243848b0cd9 0x272a4f7c8c70f35 0x14045a48ac70782) (w 0xd3411d83e51b32 0x272a527c2bd0802 0x14045a48ac7148a 0x5cc11d84011b32)) (q (w 0x2114426862f0f6a 0x1a0c31688150c56 0x1f243a080070dc6 0x37d444f87df104e) (w 0xaf41f0834d053a 0x18bc3da8173149e 0x20543158845109a 0x1c37186830c5a))) (q (q (w 0x1f7c41387c90e82 0xf8614e8df5113e 0x135c32586710015 0x14045a484870916) (w 0x21340b9840107c2 0x18ac3178815108a 0x17d43e488270c5a 0x227c3ef85f70d06)) (q (w 0x2a1f0c0070dc6 0x201433880e71662 0x135c265864b0e0a 0x121c24584c509b6) (w 0x1f2441385011692 0x1c37185f70bea 0x227c3ef840107c2 0x2e3418a13109a)))) (q (q (q (w 0x284a338c4cb18d9 0x1a0c005897d02aa 0x1a0c32280070dc6 0x2e15b886a800f) (w 0xadc322cdb1074d 0x227e1a783490d07 0x7dc0d7828311e1 0x169c10b834b069a)) (q (w 0x2b46154a13846a 0x2916003877f13d6 0x217a527c9311099 0x373467d4a7782a2) (w 0x1c3bf80150f6a 0x4bc1a54aab8c5a 0x1dfc00a87b51556 0x2112555c62d000e))) (q (q (w 0x1ed411e8ab38c62 0x18b4003877f002a 0x2ace11a8ab295ab 0x2b5436088b50ec2) (w 0x1dfc05780150f6a 0x2b563168623000e 0x5a4674891b1259 0x2bc472a85fc95e3)) (q (w 0x543da8ad51556 0x1c3bf862d0c46 0x2bc643b86e29557 0x2b54555812f02ca) (w 0x18b400a87b51096 0x2132555c0070efe 0x543da8705064e 0x2b56003877f0c5a))))) (q (q (q (q (w 0x70431e890d0a3d 0x2fcc15a89bf1a56 0xe9c056863d834a 0x20a437182cd190e) (w 0x543da85fd1096 0x1c3bf862d0c46 0x2d0a486caab0e52 0x1dfc0538b07834a)) (q (w 0x18b431185fd000e 0x2c7461e8760963b 0x4fc486817115aa 0x18b400a87b51c42) (w 0x2aac39480070efe 0x24b406c8e8295ab 0x4fc0b880a70e0a 0x18b431180150f6a))) (q (q (w 0x2aac39480070efe 0x4fc734492d8f36 0xb343cd8aab0e52 0x1dfc00a87b50dc6) (w 0x2c76316884b000e 0x18b47108ad5125a 0x38844868b1c925b 0x2c422490d8c5a)) (q (w 0x2dd41be86311af6 0x24b448680a70936 0x1ed42fe8e21027e 0x1dfc3168623002a) (w 0x2e5558729000e 0x8d41d381a51489 0x211424d80150f6a 0x18b42fe86230c62)))) (q (q (q (w 0x1662486c0070efe 0x126c23a85fd034a 0x188c003877f014e 0x2f642cc492d8c5a) (w 0x243449687610076 0x2dd423a837f0fbe 0x188c2fe80a70936 0x1ca4003877f0c5a)) (q (w 0x2acc3da490d9556 0x17f40d28761002a 0xd3431680070efe 0xb3455587290276) (w 0x543da890d0dc6 0x1c3bf862d1096 0x1e6c074811a925b 0x21341a488c70626))) (q (q (w 0x25c428689bb0046 0x2c2fe882902ea 0xb3455587290276 0x543da890d0dc6) (w 0x212c003877f0c46 0x251c42649718c5a 0xb3455587290276 0x1c3bf80150f6a)) (q (w 0x25c4382862d1096 0x2912486c90d0dc6 0x20a44868caf0922 0x24b431686230016) (w 0x24361358d528017 0x1ed2496c0ad1269 0x1c3bf8089046a 0x188a49ac00b102a))))))) (q (q (q (q (q (q (w 0x132c42649718c56 0x20540a1897c948b 0xd3c3224aab8016 0x293e527879a9567) (w 0x1c3bf82e11b61 0xa0c20388d095ab 0x284c44881b10006 0x2b543b08935042e)) (q (w 0x21143a088271566 0x1ed455582e10c56 0x1dfc00588150c5e 0xf1c2d44003800e) (w 0x23dc0d8c40709fe 0xc01b80330c72 0x24d43a087c9104e 0x1ed40a1862b108a))) (q (q (w 0x27c5f987610112 0x2054003877f05c2 0x120c23e87ed0016 0x17a423f866914ea) (w 0x2c40a84670be6 0x333442540038e52 0x1dfc04487b50286 0x2c40a8729000e)) (q (w 0xf1e01d83e68113 0x19a61fd84c909fd 0x1782044c62b0111 0xa3e1578475051e) (w 0x1c3bf80150f69 0x2b43f645e192fa 0x2346003877f1b62 0x213467180411d69)))) (q (q (q (w 0x17840a1862b108a 0x1fb4726800b102a 0x1c3bf88d11b62 0x1dfc67187ec92fb) (w 0x34643604a13800e 0x205428084ef07f2 0x11ec2508a0d0016 0x7fc509847508f2)) (q (w 0x9ac5c5897d0446 0x2c40a8143152a 0x67c31588450bc2 0x1fb446882af0566) (w 0x25f6003877f1b62 0x25f43948d1119c5 0x1dfc6d887ed11a2 0x2c9432d497d800e))) (q (q (w 0xacc5f9821d0fda 0x1dfc05480070efe 0x2d6a506c97d000e 0x39345274a13834a) (w 0x50c4688bf30fda 0x25f41148a0d0e52 0x1dfc2f0800b102a 0x306c2b148d1800e)) (q (w 0x76c529879a8ac7 0xadc2f0800b102a 0x1b8c16f82d51716 0x2344003877f05c2) (w 0xadc4f7497d909a 0x1dfc17086e302aa 0x17840058815000e 0x25f42da884d11a2))))) (q (q (q (q (w 0xadc17086e302aa 0x1784005881511a2 0x194a2dac0070efe 0x5cc57848d18382) (w 0x20545f98d59014e 0x188c2f083430016 0x69411082291096 0x1c3bf85b50bfa)) (q (w 0x29c0b9834c92fb 0x2054003877f015e 0x27be2f083430016 0x90436081570699) (w 0xad40e0828b1716 0x8a44be82b713de 0x178400588150442 0x16d42fe81a50c46))) (q (q (w 0x1cf24bec0070efe 0x39a43cd473d83f6 0x20a416e863d13df 0x69415982b70686) (w 0x1c3bf85b50bfa 0x76c4f7463d8bc2 0x25f42f0863d1716 0xacc15a828b056e)) (q (w 0x1dfc2da85fd034a 0xf4360463d800e 0x18f40a181570e52 0xad4145873d044a) (w 0x178400588150566 0x1dfc2da85fd034a 0x188c056897d000e 0x16d6003877f0b6a)))) (q (q (q (w 0x1b8a31ec62b0bf9 0x50c0aa87290146 0x2c40a80070efe 0x2a4394473d8bc2) (w 0x84a4bec0070efe 0x27c3714213835e 0x1a240c281870592 0x1d043e488270bfe)) (q (w 0x25f42f480070efe 0x24d41a5834d0506 0x178439e85b50ec2 0x21540e98328830b) (w 0x1a342d38db518fa 0x1a2c0c386410cbe 0x6bc0f786490c8e 0xa0c0c28217042a))) (q (q (w 0x1024203834d0696 0x1f24413850109fa 0x178400588150e82 0x48400185e90e7a) (w 0x16d43b0893512fa 0x1fcc49c8971108a 0x616003877f015a 0x287a194c62b1095)) (q (w 0x140440a4647887e 0x371c0d5465f8016 0xb142ea82848d1b 0x371c6da86410d12) (w 0x17f44258531109a 0x20543a087c9104e 0x8ac11785a10016 0x18ac2f085b50ec2)))))) (q (q (q (q (q (w 0x197c3ef83fd09fa 0xca2142c00b102a 0x1d044138ac70596 0x371c2f0834d0696) (w 0x20543e48827109a 0x197c3ef83fd0016 0x13f4142800b102a 0x2052142c00b102a)) (q (w 0x2012162c00b09fa 0x18ac3118647148a 0x18f40c2800b102a 0x18f2142c285058a) (w 0x11ec0c2847706fe 0xb1614280030fe6 0x2262da80890ec1 0x10c440284cb07ad))) (q (q (w 0x165c2c9836f107e 0x11d400588151052 0x144c34643d7830a 0x9f416986411aae) (w 0x1f2441388291716 0x2054003877f0e82 0x10c60c285e10016 0x16c429d8da90569)) (q (w 0x1f7c003877f07ae 0x8a423b837d058a 0x18f423d81850112 0xf5e14280030fe6) (w 0x68c2ae82dd0d1d 0x8bc218884c8a27 0x1b8c28984890456 0x2054315884b091a)))) (q (q (q (w 0x1d8411986c10016 0x22411485e10b6a 0x1c3bf863d050a 0x2241eb884c8113) (w 0x11dc1b883c68113 0xc3f9847b030a 0xfe439485b50ec2 0x22414282c50fbe)) (q (w 0xb3411983468007 0x252c0ad86e30d82 0x136c0788705024e 0xc6c73281ab100a) (w 0x1d842f0800b102a 0x212c00181850b6a 0x226426879b0c56 0xa16072815b024d))) (q (q (w 0xc9c26d81ab0651 0xb162f0800b102a 0x7ac37188771095 0x1c1414286c10466) (w 0xc044884d058a 0x17842da8761030a 0x1a2a001c9710c56 0xadc49e4089836e)) (q (w 0x2244003877f030a 0x21142da87610bc2 0xc6c42641858006 0x6162f081850f36) (w 0xd3a004c2130011 0xc42285e1030a 0x169a001c5b50ec2 0xa3c30f41858a6a))))) (q (q (q (q (w 0xe5455182b28427 0x128417084770426 0xb160718dee851f 0x53c39486e30e0a) (w 0x1784001814302aa 0x1c3bf800b102a 0x1e03e829a8007 0x45c005c85b01a9)) (q (w 0x33442d80708653 0xf5e0828068872b 0x332030c061023d 0xfc44c439d873a) (w 0x165e04580cc8863 0x1c22dac07b022d 0x12f22eac1170186 0xec1f445e19cd6))) (q (q (w 0x197e193834e8c7b 0xfd20b1c163024d 0x104113857b13fe 0x11ec3aa468b83c2) (w 0x1a3e01583e88d1b 0x352a360c95305e5 0x2edc1fb46e384ea 0x3d403f8c928e7b)) (q (w 0x1d8620283e68e83 0x1e9c3bfc4d1125d 0x146a3cdc6f10f72 0x1fc03d89fd19ba) (w 0x1eda3e4cb33034a 0xfb43db47df8c56 0x20162878a148fe7 0x2c5a40ac94f0f65)))) (q (q (q (w 0x68c5a148278906 0x20fe16f82ae9053 0x1ee2425c1a50a89 0x3bc4a9484d9476) (w 0x21de31887b290ab 0x24be101820900e1 0x248a49ac42b1ad5 0x85c1d3493989a2)) (q (w 0x16462c881949297 0xb024b8c3f915c5 0x38425c42c1952e 0x1e3c4bc86fa92fb) (w 0xf2455849ef8f52 0x4ec55b49ff8af2 0x285609a834c941b 0x36724e7c1dd139d))) (q (q (w 0x36ea1e1c3c30b86 0xe945184a4589d2 0x293e02a8de09463 0x1086011842100e1) (w 0x3afa529c08b022d 0x17dc3bd493b9276 0x63c12d4a758fde 0x11ec5d54aa38316)) (q (w 0x76c196864e9557 0x150e52b85429567 0xfcc1fa83ad1799 0x7941854a57910e) (w 0xccc1988194956f 0x226e44d87a695ab 0x2bc623e847f0cd9 0x2aa258ec31b05f9)))))))) (q (q (q (q (q (q (q (w 0xe4c5b34aa9899a 0x25e2598c3f307ea 0xa441574b5b826a 0x67c4128d2b1c4a) (w 0x4d457382ae96ff 0x212418180ef0e4e 0xccc381832d0f66 0x278c57e4ae796fe)) (q (w 0x6945bf81fd15ce 0x20457ecd5115cf 0x2dfe57381db0616 0x311c4238d2d1585) (w 0xb4414a82d50f66 0x134449e87031092 0x2dfc71280f51006 0x1c0c5738849033e))) (q (q (w 0x3892168cafd01d2 0xa441108c790406 0xb461688b42927b 0x389200ac62f0029) (w 0xb42573c2d305ba 0x259c4324afd8152 0x1c9c09d82b716ff 0xb5c3d986e115fa)) (q (w 0xb5e5738e2505a2 0xb5c148886505a1 0x2b9e1898d9685af 0xb5c0ed893d0615) (w 0xa9616882a7054a 0x69403f851b13f9 0xb4216bc1e11666 0x1fc2152c2a50f92)))) (q (q (q (w 0xb4405687c98bde 0x22aa152c2a5108a 0x2b2c008837b0cae 0x25452284a70a1a) (w 0x1041fa862d032a 0xa403442d18836 0x21a32bc3cb0022 0x1a422c0cf0516)) (q (w 0x1a2c19d88450176 0xee449b838519a6 0x1e9a003c04107ea 0x1c034433b9dca) (w 0x117c23081950052 0x167c4e389c506de 0x118c1e58b310cae 0x1e168841b0082))) (q (q (w 0x1a40648a0111fd 0x129c1e781950053 0x10423180070a1a 0x31dc06740078836) (w 0xb4643481e1094e 0x126c1c288eb11fd 0xb4416d8cc50a1a 0x1ec0ca808100ea)) (q (w 0x1041fa846301ee 0x129c28640f78836 0xb6e25d83ad05a3 0x10425380230051) (w 0x36ac56540298836 0x654014850d020a 0x1c61b82db01ee 0x93c02084630836))))) (q (q (q (q (w 0x1e12582470482 0x32447f81d70c45 0x178c24d841b00d2 0xa625484a31546) (w 0xad207bc09f11fd 0x188c13c810597b2 0x3dc06581c105d6 0xac254849b0452)) (q (w 0x31415788fe85b7 0x16407b82db00ee 0xf3c55183a70052 0x1c25386310c6a) (w 0x1e3419d889a8053 0xe14669862281ef 0x27141b7845f126e 0x14341e583b90c5a))) (q (q (w 0x3541028da085b7 0x3284008808b00d2 0x18d400383ef05b6 0x106c014850d0c62) (w 0x368404f894c840b 0x13c216dc0d5019a 0x16416d84610116 0x18d41e5820507ea)) (q (w 0xa4318850d0c5a 0x412014c0070836 0xe9c04f82db00ee 0x2cd40158da1129a) (w 0x271c755801100d2 0x1434316863509c2 0xa41d684a70c62 0xa600382290836)))) (q (q (q (w 0x34c6d081051299 0x141416d807300ee 0xe9c318862d0452 0x150428c862281a7) (w 0x81c12d859b0372 0x129c5688c3f07ba 0x14c069850d0936 0xfcc1f8802b00b2)) (q (w 0x1c20d86310c5a 0x4d438340078052 0x18d400340298f6e 0x200c0708798800f) (w 0x41670c87a881a7 0xa102c2491785 0xc5451642078bda 0xcee24084fc85b7))) (q (q (w 0x324a1c2c97f0af1 0x32ea1dcc0f50d3e 0x8d42d443cf82da 0x12ee11a85aa8953) (w 0x78411181b91119 0x2f0c28e8bbc89e3 0x13c40f082470082 0x33c1d089b08caf)) (q (w 0x3a408a43a18196 0x2116097812a8d17 0x18207fc0ff07ad 0x9a4157406180ca) (w 0x11ec58b406585a6 0x8a411a88c487af 0x206450587e290d3 0x81e103880e911b)))))) (q (q (q (q (q (w 0x88444dc2430329 0x1b7249ec2691cde 0x1b76391880f027a 0x1b6438e813b0209) (w 0x26824bfc173020b 0x17bc00149b1846a 0x2a8e2f787a4938b 0x6a568cb2b1025)) (q (w 0x8d43dc4afd938a 0x109438e4b359092 0x2e2e6ec880c884b 0x1ace3598d091025) (w 0x1e325e6c1e10af5 0x306e3cc879f1baa 0x2a864a18aa10f1d 0x24c418984f90ddd))) (q (q (w 0x36bc11a834f056e 0x351a27cc62b0e06 0x308623388e5113e 0x192439f889f0e5d) (w 0x149c2eb862b0d22 0x155431481f908a2 0x36c07e80fb1586 0x17a42f785f71842)) (q (w 0xc9c1a581b309a2 0x114434a4527928e 0x2b0c2aa822b08a3 0x36c6d883a701f6) (w 0x1cac3c0882b0e86 0x17a42f785f70a4e 0xd2c0d982b709a2 0x1142293c947064e)))) (q (q (q (w 0x2b0c2aa862903f2 0x206c06d80fd01f6 0x6cc293873b0e46 0x17bc19389470696) (w 0x3ee26885e90be6 0xe8c51387650f09 0x1eca07ec8cd0a32 0x3f43d885850c56)) (q (w 0x18a431385830b9a 0x1ec207ec7b709a2 0x146431585cd102a 0x2d2c0418e730b8e) (w 0xc4c190878504ee 0x1edc3b487af01fa 0x27142fb84d101f6 0x1ea207dc5e90be6))) (q (q (w 0x19e207ec7a31462 0x10ac4be41f98a32 0x172a228c3a30e26 0x1e140708451134a) (w 0x38bc38981cd03be 0x2a6c54c87ad032a 0x1da42f487b70a32 0x27142f987af0bee)) (q (w 0xdc431e83a688a3 0x1d3c43988c90f46 0x7e42ec836f0abe 0x38bc1d18451079a) (w 0x146454c8a9b032a 0x1da42f487b7138a 0x1ebc38987ad0bee 0x17a44e441f98be6))))) (q (q (q (q (w 0x3502228cdc50f52 0xb540ca8c610666 0x1eb40d28b3305be 0x175e60f89c48a4f) (w 0x318a321c2df0c85 0x175a348cab70662 0x190c34885d78666 0x11443c282770a4e)) (q (w 0x1da438987af03f2 0x27142fb87b70de2 0x7e607d85e90be6 0xe9a228c333183d) (w 0x1d5c6a484f989f2 0x63c0fc80fb0bae 0x368a293c9c504ee 0x175e4e2846708a2))) (q (q (w 0x175c29384510e0d 0x149e4e280fb0bd2 0x12d42c286750039 0x11a414486670966) (w 0x2d24203840908fa 0x17a42f784ff09fa 0x132c2fb87750ed6 0x1e04315877d003b)) (q (w 0x17dc29387730bd2 0x169c1c58088880f 0x1e0431684068717 0x101e2f485f70a4e) (w 0x17dc5be801d0ee5 0x17dc2f487811736 0x2ccc3a88224803b 0x214a234c51b034a)))) (q (q (q (w 0x1fc54a88bb107e 0x289c4fe8a190a5e 0x3a46d1452784ee 0x119c23485191722) (w 0x369a234c9c504ee 0x1ac443807f0bb2 0x1aec3ec81bd183e 0x2ccc4b982af1a4e)) (q (w 0x1c8c6b2802d0076 0x119c28c88a11b46 0x14a44e282770be6 0x9dc34e406b8056) (w 0x2c6459941bd938a 0x2f6c03f8aa48b4f 0x68c07481950e0e 0x146c18981bd0b4e))) (q (q (w 0x11a41d3806b156e 0x271413b85e90056 0x69427c406b8a52 0x119c0748da30e0e) (w 0x1c1a0dec9c50bd2 0x6f45998d6501d2 0x6f64e285270bd2 0x11a60dd89530329)) (q (w 0xb5c27cc219074d 0x169c0cb8469055e 0x2d2c4f18313039a 0x149c294806b037a) (w 0x2714203801d04ee 0x372200ec1f901f6 0x18b43c78a3b0eb2 0x119c4e285f70ece))))))) (q (q (w 0x31c2035c5e90f3a 0x7403540fb834a 0x3714316880e803b 0x1c8c23388a10be6) (w 0x30e4467406b8be6 0x1ac41d41bd8086 0xfd2035c5f31c7e 0x2a421e4c3f70792)) (w 0x3f7885a 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1982578),(2,1842008533760032774),(3,68917073685209472639901841),(4,16949685328359529442341665865445228578),(5,564567458777234886729130999944),(6,1085492868750647441),(10,1581239),(11,90068884532268669761585190),(12,17614299407965097948433072918719152194),(13,1753174),(14,58034269075629479643529248),(15,1121523315976298665),(20,9150449837458353037343),(38,12215115830),(39,990912328639144093),(48,66498631664601462463430801),(50,842273747780182166),(53,69521278372114502424944672),(68,297137347494716231541116469282),(71,7859258829188887683222),(92,1094496220117393614),(105,8855419042361449373723),(111,123615100291544634567647238),(123,65893541556477997068533816),(125,8523413693231168676015),(126,554659404363592176053975769105),(127,66800826086393288456257672),(130,8265006123021954187297),(131,579413972580698003049355411487),(133,7084387477404552478753),(136,711654512695713825),(145,720663361889706126),(148,8265069192108703334433),(152,864778000343957537),(166,864776900026572833),(169,1008911879848984609),(174,1067478468093370536),(177,869282149592932502),(179,136353804320784),(183,8855446047466539458593),(185,864778000075071521),(192,34458075451054643992690728),(193,9150593953745940783137),(194,508966138433372199),(195,14905419600110310195234),(206,103366643851421),(212,1117010367413059752),(213,4612231004564197179424),(214,282282671080314557490545287182),(216,508960089374588960),(218,126458468417626),(222,113811198836895),(225,62871485144761566481203340),(231,1121524415823536303),(234,810742502202245148),(235,134156727550135),(236,15436791990),(244,1026926830597505181),(245,968376734893449369),(249,9135411188751258165245873797788206449078548275226),(252,58034269075629479643578400),(258,1085494515534741673),(259,133056343834720),(262,1094503917570736158),(263,9150621008333282426977),(265,616567288136468207895427080342),(283,4612194984014454841361),(287,9187573052624927580329),(290,914292853273387022),(297,8892389092256384262289),(302,8966153550553756844182),(306,517946946456313882),(307,614054529363309102598229131288),(320,9150666047630171045977),(322,842260552030011537),(323,788217906391629969),(324,20771621605574722358532351492748804162),(327,616567288431679163469495738518),(329,1094503364862263450),(335,2398346977999168208922),(337,120411020517559),(338,1080966727188471920),(340,126456320933946),(341,828762948696850585),(342,74962366942651907742826585),(352,1116998272919207993),(354,100615985537177),(355,307042076882487431396084695084),(359,4612194960923368349713),(360,68917073743773313178796185),(363,73449143452635238231269527),(364,927827290380312637),(365,1012669107979486760398422941730),(374,1116998273120780440),(376,563012083009732650),(380,2312442300960211771139970346336296),(398,16644882556),(399,73450656103665879947215002),(404,37887237359087562859652910133361606792),(411,824246153520562321),(413,544988887400505376),(414,1117024664621293736),(415,126454038732824),(423,508942496047685664),(424,71032804604059206840533146),(426,102815008759953),(427,788217356233130129),(433,14794739153262386675778),(437,833228057832972320),(438,15436529788),(441,2535581004225035443403865492676622),(443,12027736550504451858438),(450,8670987639217533354032),(451,8264961087019841667105),(453,19940712116484829814986598075997716514),(455,131957033476281),(458,37887480728195765903539943364824760456),(460,8412710711340798976150),(461,8265010643666361106462),(462,534853269544185811960295751823),(463,1094502817254269082),(464,564567458592767445992035500180),(467,1425454),(468,2914842299064660647967),(469,1008911880251637793),(476,1053962723153895598),(481,1099007516057681975),(482,136355549855856),(483,360331405596942367),(484,113813212414094),(486,129207784546474),(487,65289410557456870878118033),(491,977343248056573984),(492,1080992568462647392),(493,119861063303371),(496,133051511095351),(501,8892398125847945208020),(502,1117019163706990689),(507,4243165518152532975647),(511,720663362091032718),(518,4612230989720387510304),(522,1026944424327389391),(523,1085481323207401670),(528,72845344589573134576918664),(530,1008926173902381086),(532,1008923428546789520),(535,34458075595187426402336840),(536,113810192195729),(548,526974488891007008),(549,87971601817753),(550,72544183234994528905068603),(552,1094477526070567069),(555,9150666051479267631279),(561,1013423729169260689),(562,73752592536779443454320793),(564,8412557572458243481754),(578,1117015867252736089),(583,2434136767347830231678982132613144),(594,75263491412736369298186390),(595,1026944424662892697),(596,508966136890007599),(597,9150666051479267893455),(605,508963937866752047),(615,134705006485564),(630,126458871070816),(631,508960090112655377),(632,1058448728514699406),(636,95660330500110),(641,563016478237302816),(643,8855256894083166642233),(648,119310837670039),(649,72846303851798961763590289),(650,1121523314097250473),(651,4612194960923368480800),(653,15705358563),(654,16242229475),(655,16242262243),(656,9150593984536695742522),(659,1094498966815826092),(665,914281307998478367),(668,75264229494205337832972438),(673,8560329672979988996110),(676,133605428519069),(677,9187564043226314367183),(678,133605428519099),(679,833234654902837280),(680,6825858310556631916575),(682,563000535318700064),(683,13282196222757367775272),(684,127008023109787),(689,8855486620552029077654),(690,37783101309056311812956207),(691,1117024664621220008),(693,563012083009732682),(702,8670987641972487217325),(708,3947959048583220944927),(709,1103511113872875695),(710,1753209),(711,37783101309053013278023727),(712,72846451628415734097707150),(714,1058458625931321514),(715,7969714102104837243016),(716,116010759012502),(717,131957302050988),(718,130307833036972),(719,131957301805228),(721,37781330205429361757511722),(722,601708380297284474100893098017),(726,129207784317098),(730,8117288054694379421836),(734,554655172496268449266531500182),(735,5829855740962542395422),(740,136355549470817),(743,4612203964823819771933),(745,8523422706478744264861),(746,36558171682005433899783182154179158156),(751,136355885498585),(752,8117553796204619939854),(753,136355885252788),(764,15053083658781287170102),(766,16644980966),(767,14942159963120948469775),(769,74962366987671961165291689),(770,73446855664506345412321311),(771,309521583406471128460841713695),(772,36574175444396339576045600),(773,8966176092743230144678),(774,74958714018858583900635167),(777,100616455323807),(780,1062978718233125037),(784,72845455256526777952116878),(785,16644980950),(796,1751936541212622854),(797,1035945575932575886),(798,355825057190502431),(799,995357646566055968),(800,15089887040847405711394),(801,9187573050422951600297),(802,127005942538286),(803,1040451924875927702),(804,14794739135668052885538),(805,14499591248083033849922),(806,14757935753601934344246),(807,12617998506),(808,103916131229862),(809,101167352111273),(810,355820107844632593),(811,73148683038287243408384145),(812,544971293066715168),(813,968374535870169230),(814,8043645160598039691296),(815,4612194960922563051549),(816,136355885326525),(817,508966138030923808),(818,14905509706191610757174),(820,436899196936232992),(821,14942313105852063088706),(822,15052993570294320398402),(823,3187015),(824,4612122917624323768337),(825,8855364996965891448886),(827,1117012562409168989),(828,16376553698),(829,136355683876942),(830,1080993118353580239),(831,8966158060200966676649),(832,9150593986731289804832),(833,127005874397230),(834,7121262966551994310710),(837,6936818032816577216652),(838,119311038160928),(839,78620383592518),(841,8265123215509063139360),(843,136351656599606),(844,481935743771099215),(845,9150666051479267909830),(846,1053945129088696474),(847,128657021952174),(848,16644980918),(852,1058459725644046478),(857,1080987069696835665),(858,136354475810912),(864,74960485208106159719006360),(869,1058460275534569670),(878,8486511167094544711713),(881,102816619511959),(885,133605092802743),(902,436899197137412125),(920,85218258731082),(924,539769061058762446553242501160),(926,1053962173465280654),(928,1053962723153895575),(932,96768432914478),(935,1121523315976560841),(937,1067478470241165512),(938,114905475383328),(939,7084391996402779259034),(941,1094493471136932041),(942,133603280773274),(943,133603280773277),(944,508950193299922958),(945,972895731106570441),(951,4612194984015662948369),(959,73448811145478948190920730),(965,981871590654828571),(968,4612167953620597694493),(973,601704752634215261695338053658),(996,131955757572208),(1007,132504037032000),(1010,981886981669904411),(1012,74961665925842512922214550),(1014,16242229462),(1017,9150620994039630798912),(1018,4169401060405050335257),(1026,1022375945392742442),(1043,4169401057656271274009),(1044,1040434330542088342),(1049,128658296979562),(1051,136354878128152),(1055,1121496924475957398),(1058,87421241901089),(1061,1040455772025577647),(1062,7083986623502007926816),(1064,1094495120471548102),(1065,9187573048776301314216),(1066,102816753819807),(1067,864786795631353905),(1068,508960089509019718),(1069,125359158403281),(1070,113813011112078),(1071,292764765259038737),(1072,9150621011629736509529),(1073,1080969473349263407),(1074,12617998487),(1075,1085492868750647503),(1076,747675611052908593),(1077,508942495779127313),(1078,136354878718048),(1079,8264979067335235330075),(1080,69823878775441777262977166),(1081,1094503917638443206),(1082,1026940026482163865),(1083,123707943944256),(1084,436897547735801887),(1085,8855473062466563088465),(1086,1058466873409683663),(1087,6752183903911110189082),(1088,74962256293719262832951494),(1089,1026940026280878283),(1090,8412692695292820635790),(1091,1026937277300465809),(1092,133603012305049),(1093,8966158066798841749654),(1094,8265069154722422276110),(1095,1094477526137757846),(1096,508942495779250208),(1097,8855419025868775497821),(1098,87971601817742),(1099,8855301932278463569979),(1100,10738720910),(1101,8892357563210970554536),(1102,8670739917045080899614),(1103,8523219982912391184416),(1104,16644882646),(1105,133605428519071),(1106,6789108968389319205000),(1107,4612231007314720849945),(1108,16644751542),(1109,16644882614),(1110,7600743148397011410975),(1111,481917598943272974),(1112,945838393240854617),(1113,544988887064903712),(1114,1013406134097330321),(1115,16644882661),(1116,563013731606028348),(1117,136355885252793),(1118,508942495175229478),(1119,563013732343963701),(1120,6936696433977169485964),(1121,70730204155713533350690847),(1122,96768164479022),(1123,562985691509096480),(1124,1044962122311065775),(1125,968361891486441614),(1126,1094504467595583690),(1128,100617193644201),(1129,86322065391674),(1130,1053962166686457949),(1131,1040449725382910154),(1132,8264857495984155508782),(1133,579425459663930110099156361358),(1134,8523382168583667310797),(1135,16644751484),(1136,136353267761230),(1137,117660630564928),(1138,117659959279646),(1139,133055269535772),(1140,12214829143),(1141,1040432131183337622),(1142,9150593984536427307062),(1143,9187519005580034957516),(1144,2434136757675242939008448914014232),(1145,136354475982944),(1146,1008911880251736097),(1147,14315123807345938333762),(1148,98967590600828),(1149,136353804664890),(1150,136353804435486),(1151,123709622239385),(1152,136351656951838),(1153,103366643802285),(1154,120407261962393),(1155,102815075917977),(1156,133606032556210),(1157,120411020517526),(1158,118209849516213),(1159,75264155693711646371954833),(1160,932341340804694166),(1161,136355683762240),(1162,136352328237120),(1163,136354475720800),(1164,133055269830720),(1165,118210050654367),(1166,1094504467595583658),(1167,120410952958111),(1168,1094503917571162290),(1169,517964540790104090),(1170,1085494517078286505),(1171,1044962120432017583),(1172,1040432130981970062),(1173,85766269542459),(1174,118761685950647),(1175,7674696810111240904840),(1176,562985691509030944),(1177,16309330130),(1178,70730204178244728043077658),(1179,14430150809),(1180,4612203982418153283610),(1181,579423646275164647812227350559),(1182,596756014607177867081553363110),(1183,102816686727321),(1184,133605160050838),(1185,123159933321309),(1186,129206173802669),(1187,562985691307573277),(1188,270248416590946333),(1189,95660733153294),(1190,1116998273120780461),(1191,563013732679901276),(1192,87971601817750),(1193,102816753819802),(1194,563009333223710749),(1195,481917598876090382),(1196,2028448958170856153064497570111503),(1197,1116979576859156510),(1198,102816283836477),(1199,55616786528941771532173456),(1200,563013731270221853),(1201,563012083009683516),(1202,1053944579131490446),(1203,103908211359776),(1204,97311141593120),(1205,65892065542198983366279192),(1206,9150639005139001606187),(1207,70730683825120790760251596),(1208,941311152100073542),(1209,73450729886136926427529384),(1210,126457663111246),(1211,34155069282441135797829663),(1212,292766415130460189),(1213,7084261359569871495198),(1214,409872651033993247),(1215,1008911880251703329),(1216,118761685950623),(1217,120960977617083),(1218,103915594293390),(1219,1058466323049865370),(1220,7416487435123968778406),(1221,1080943079768596527),(1222,129207382008015),(1223,14765744330),(1224,846779546632380594),(1225,8375384821547146109007),(1226,1035946125889749142),(1227,972895730905194646),(1228,1013428127551529110),(1229,118210788810902),(1230,9150688548034176155800),(1231,1094495120404332698),(1232,563012083009585200),(1233,1013429223841546390),(1235,1040449725315760270),(1236,1058469622188712090),(1237,8412728729038447386839),(1238,1058469622188753101),(1239,7084252354570109820987),(1240,4612194984014522097711),(1241,1094495670428696791),(1242,121502545084448),(1243,120410952949902),(1244,118211594494102),(1245,1026944424662982860),(1246,118761685475478),(1247,1116998273120706712),(1248,120410617782426),(1249,132501755133982),(1251,1026944424931451080),(1253,123314123386405014953541657),(1254,972895727750733974),(1255,1058442131310518414),(1256,136902083346496),(1257,124801818386506),(1258,842269349196734606),(1259,127008962429102),(1260,481935193411280922),(1261,1035928531555958934),(1262,1035928531287408799),(1263,7600878300365559554063),(1264,1094477526070509718),(1265,1094477526070542490),(1266,133603012305055),(1267,134698563764284),(1268,1040450275608486038),(1269,118209782366374),(1270,1094495120471548054),(1271,67706930285898837292154912),(1272,1094498968963555482),(1273,62266542601553249636319264),(1274,123707608785049),(1275,68915671633582329186009230),(1276,6715263390866586460175),(1277,121502545149984),(1278,1094498968359362743),(1279,8707921672962785812686),(1280,101167352160409),(1281,4612095881731566354463),(1282,127007620407462),(1283,1121520016703504534),(1284,8634067138824709456076),(1285,508960089509019662),(1286,292764215570325529),(1287,9150593986187239162008),(1288,414381198463688735),(1289,1040432681274695831),(1290,292764765326139421),(1291,134702725243050),(1292,133605831123122),(1293,8966135536155247419546),(1294,515043509127709532471063355532),(1295,1040449725517127830),(1296,4612167956919938048026),(1297,1013413832088191132),(1298,4464404825654161514513),(1299,1099011914909311159),(1300,986376289995956366),(1301,6752310054179102490656),(1302,123616834470152191827386402),(1303,508966138500882511),(1304,3948040130970779901969),(1305,436899197539844125),(1306,1085494518957400233),(1307,544988886527975456),(1308,896275155826376783),(1309,563003285842886688),(1310,1117015867454570701),(1311,9187573041628402040982),(1312,563003285842837578),(1313,563003285641101341),(1314,68009641239055374371422353),(1315,544971293066526745),(1316,133605160050871),(1317,4612194978517702271008),(1318,118761685926067),(1319,4624926718781908451817054773846159),(1320,1121529913046376658),(1321,8117288054694580789388),(1322,114905475416096),(1323,69823878784447326914224270),(1324,4612194984015730270287),(1325,563003285842886736),(1326,1053910488633172043),(1327,130306826453197),(1328,1035946124346056878),(1329,87421510336545),(1330,562999985160208413),(1331,824246703410585742),(1332,8634085138375918829601),(1333,1044962122311327951),(1334,932333094467453073),(1335,436899747295928349),(1336,309521583406471128460774604831),(1337,1117026313418997970),(1338,128657223237738),(1339,292764765258981393),(1340,133605831172283),(1341,136355751174322),(1342,8412701696994047139994),(1343,8486466158589753508040),(1344,824256049930616982),(1345,4169450602749730758703),(1346,1058470170803519662),(1347,119303521927200),(1348,1094503367748239538),(1349,1094501717474140319),(1350,12550840477),(1351,118210050842790),(1352,414381199000559647),(1353,1040449723704950959),(1354,14161477815),(1355,1116992773347090489),(1356,1121523315976364201),(1357,1121529913046130869),(1358,932333094467485841),(1359,563003285842821152),(1360,70730425570698809547391072),(1361,117660630016064),(1363,1121529911972372658),(1364,436899196600541213),(1365,977349845126225949),(1366,846779545021571226),(1367,8855419053355559501905),(1368,8707921672962785788108),(1369,106115422871725),(1370,869297544366366874),(1372,824254950418817166),(1373,1040450275608510671),(1374,563009333156601885),(1375,4612167953620597465117),(1376,124806046253163),(1377,563013731270271005),(1378,1022385842474016842),(1379,123617277192009961460531234),(1380,1099011915446182062),(1381,1026944424931295389),(1382,100616052662426),(1383,1085496717980852429),(1384,8855446079355061403737),(1385,133605831172279),(1386,1026924631440031901),(1387,8966198612941531087050),(1388,136355548913776),(1389,4464621008333423632416),(1390,534850550051423518200377278608),(1391,1013428124329910414),(1392,563013732679901244),(1393,481935193277063238),(1394,563013731203112989),(1395,851216067459276825),(1396,508960090381090833),(1397,118207567044691),(1398,990895282853224588),(1399,118211594076231),(1400,123314123386405015691821122),(1401,74962366992199753001500882),(1402,131956831314032),(1403,972895731106177177),(1404,7969961796231957798986),(1405,563016481593196636),(1406,1982678),(1407,118761684885575),(1408,118761685827735),(1409,14497276102),(1410,1085494518957662409),(1411,1040434330542137494),(1412,1121523315976626377),(1413,8966203116541158547657),(1414,824258249557745814),(1415,972895730301067417),(1416,120960977617053),(1417,1085496717980950733),(1418,127008761258150),(1419,508960090113040416),(1420,101709188136992),(1421,136355885252797),(1422,562985691508981786),(1423,120960977658043),(1424,127008090284239),(1425,133603213525146),(1426,101167351980187),(1427,12349530267),(1428,73753441105024531137265723),(1429,8855401009271242760281),(1430,127008090284233),(1431,614091710584585833374241325254),(1432,8412710712440176369806),(1433,1094477526137757862),(1434,1080969472007086127),(1435,481935193277063182),(1436,563003285104230429),(1437,78618235846694),(1438,120960977658013),(1439,4612194984016132972623),(1440,1026942225773822109),(1441,102816619479190),(1442,136903627759817),(1443,1026938926232305817),(1444,508960090381475872),(1445,1094478076094898330),(1446,119303521828896),(1447,1094495670428688586),(1448,136350045986846),(1449,65289927075298683755561039),(1450,8523422700980246069390),(1451,9150688574425945243852),(1452,1121521666105204940),(1453,292766415130451997),(1454,7969961801733878521992),(1455,562982392370028573),(1456,563016481593065532),(1457,1121521666105114777),(1458,113808983597131),(1459,1026942225639629000),(1460,7969714103204617330824),(1461,133605361270971),(1462,8080619744875437031456),(1463,819708464737247286),(1464,8043600124601765904416),(1465,136353335009462),(1466,1013428126947156118),(1467,3579060207453001220110),(1468,292766414929133593),(1469,1094503917571096746),(1470,15100985431),(1471,842256147808714784),(1472,36574175444396339576037408),(1473,15436529779),(1474,436896997979717657),(1475,1094503914618085530),(1476,16175120566),(1477,1031447472856350753),(1478,122105197422654854925770786),(1479,7933045790086737297440),(1480,1058448728716075162),(1481,8043600124601229033504),(1482,136901411995702),(1483,102816485294234),(1484,819754099772031030),(1485,136901412388918),(1486,508960090112647185),(1487,56825306493165181198278796),(1488,1094498968695120082),(1489,1058449279075868826),(1490,4611978784841914384401),(1491,4612122903329330552849),(1492,1094503917571219669),(1493,563003285641371677),(1494,124807925784691),(1495,1085463728604979342),(1496,1044962122311000233),(1497,12214255646),(1498,1013397337870123150),(1499,8634058125027915120782),(1500,1094478076094881962),(1501,8670987648019868508330),(1502,8670987648019868377263),(1503,7121294492848293650486),(1504,1121529913046163637),(1505,1040428282691272873),(1506,66498447071048940483936400),(1507,1094503916765667511),(1508,481935743771074586),(1509,869296444452053046),(1510,1062978719843836079),(1511,120410617757847),(1512,711654512695975969),(1513,9150679559526484951190),(1514,486447590205251631),(1515,69823878784448976383066262),(1516,91812442529806),(1517,103916131229846),(1518,481939041164943407),(1519,292766964819165209),(1520,864795044317896860),(1521,103366643630231),(1522,8670996655768945770638),(1523,1035948325248549047),(1524,1094498968963571890),(1525,1094498968963571893),(1526,74961665934849711506137249),(1527,8966144560948835467414),(1528,4612194960923368357905),(1529,1040432681274695830),(1530,932345739924988058),(1531,7600923328665922953231),(1532,1040455772025569454),(1533,436884901674221593),(1534,118208238706830),(1535,770141927713792017),(1536,292766414593564689),(1537,111607611670570),(1538,1040455773166624934),(1539,981863890114289680),(1540,569495944012976034368622911520),(1541,8523413693780991590574),(1542,1080949679992610877),(1543,136904230830144),(1544,11031603344631304355874),(1545,4169256924873861890073),(1546,118208171557006),(1547,125908511481958),(1548,1044962121573064870),(1549,72543592795042589885022240),(1550,4169256927072885145629),(1551,1094478076094898333),(1553,8855495625550381531290),(1554,8523422703179806228630),(1555,508942495175229454),(1556,118210788769881),(1558,133051376934940),(1559,111607678853162),(1560,12349530278),(1561,16376553623),(1562,8855419025868774957083),(1565,109963310661769),(1569,508963937799503889),(1570,65893541281724880130670624),(1571,134156727582907),(1572,8855274911783164182555),(1573,114910240571529),(1574,119861130215514),(1575,7600923336362504347663),(1576,554644290319046350903282720827),(1577,56826413414915290053197854),(1578,73145841820828837337333790),(1579,133055269552158),(1580,810742502202261534),(1581,3948040130970779901981),(1582,4612194984015260295197),(1585,864790096045736000),(1586,391232578355881277534075486238),(1587,1117026313418776754),(1588,4612194984015663161404),(1589,8043645166094993940544),(1591,1116998273120755879),(1592,1040455773099507878),(1593,1058472916629209118),(1594,1094503917571063974),(1595,102816753819818),(1596,101716571013289),(1597,7748542343646192287808),(1599,7600567523956274872380),(1600,1013397337601654926),(1602,532377693099126095157727985807),(1603,292764765259030545),(1604,9150566928848098377817),(1605,66498041368780108440174737),(1606,563016481123041337),(1607,118208238706845),(1608,1094501167718318230),(1609,1053962723422486682),(1610,9187519004480523329721),(1611,7600842272125008134288),(1612,53199082463666751791022216),(1613,4612231017211802509372),(1614,4612194978517701885969),(1615,34458075482580940895911976),(1617,72544183234957690970783804),(1618,120960977436859),(1619,120410080772283),(1620,134156727500955),(1621,544988885588344857),(1622,8855491084563197567006),(1623,1026944424327389329),(1624,1884353),(1625,614090803558139179633424580776),(1626,963872035687309342),(1627,1053944579802652841),(1628,8855364983771751915550),(1630,1094503917571219657),(1631,5030631863957386563715866889134251),(1632,129203220455454),(1633,128104850071694),(1635,508966136890007569),(1636,8634098642579275219111),(1637,1008921775722152029),(1639,29319845736439718850330655),(1640,102816619511962),(1641,1099011915513651410),(1642,1117026313418735794),(1643,123707541356602),(1644,73450914556265487358607560),(1646,1058448729051619482),(1647,8043645193034236928064),(1648,4612231017210392829981),(1650,8043645193034236903457),(1652,100616052662429),(1654,133602945056927),(1655,7084058689892809965610),(1656,70730646931632093518160014),(1657,7084252339176946802713),(1658,9150666051479267508390),(1659,111611974221965),(1660,515044415822092257841722302606),(1661,101167351988383),(1662,136349643333656),(1663,106113476067358),(1664,100616052662414),(1665,824246703410593945),(1666,8707921672960638042284),(1667,995364245246730300),(1669,136355683434520),(1670,131956832125040),(1671,1116991675178483832),(1672,932346290217803935),(1673,7600896270784342130720),(1674,486447589735653418),(1675,1058442681200779430),(1677,8265069192108837552161),(1678,968375087236792473),(1679,9150679559526753444023),(1680,133056343687246),(1681,131954348261472),(1682,8412728729038313152669),(1684,124806650757288),(1685,8412557571359201657000),(1687,9150566931049000927325),(1688,8486367051903113371681),(1689,129205234262191),(1690,1099011914909573335),(1691,4612194978516896579613),(1692,8117553765420240822314),(1693,990912328102273181),(1695,9002956961759147999262),(1696,1094478076094898346),(1697,8412710711340798935190),(1698,842260002139488286),(1699,136899801776158),(1700,1040432131183337627),(1702,1080993118353236138),(1704,103366643867802),(1705,118209849516210),(1706,1040432681274720431),(1708,8523364137141049614495),(1709,1040437628540108969),(1710,126454440845342),(1711,126456052301854),(1712,1040418382992457758),(1713,8375664084311025746090),(1714,1121521114201645228),(1715,136351656935452),(1716,74958714018894321384357920),(1718,136349106462736),(1719,927840490828922958),(1720,981870484633411611),(1721,486447588594638895),(1722,8265123242997524987979),(1723,3948017612972643278879),(1726,711654509138894875),(1727,1008905284121591904),(1728,360331405865377809),(1729,1035926881885814886),(1732,134156727763095),(1733,4169428079254035374094),(1734,1094498966815842487),(1735,8966176069101918019757),(1736,7084391984306607366177),(1737,1121529911972405426),(1738,136355885293753),(1739,292766964886265881),(1740,292766964819157017),(1741,355810761995763743),(1743,74962256293718160435437736),(1745,126458199769116),(1746,8486213926217247629345),(1747,1099011913835569335),(1748,14497276083),(1750,4612231007314721300512),(1751,8855139752660340957216),(1752,127005942538415),(1753,74960263545396510838874144),(1754,122408351372412926619615298),(1755,8707655931444491026493),(1756,6863008500583537827867),(1757,66498483964537087903039633),(1758,1080993118353318063),(1759,66196547657538609962229900),(1760,133605830910135),(1761,8043428996612623147089),(1762,37782510941182860168790047),(1763,123315045737123898500644930),(1765,133605092688055),(1767,23878683261842879380979743),(1768,7121285486749087408273),(1769,1094492919233421465),(1771,126458870571104),(1773,1094478076094881946),(1774,6973711525362110013470),(1775,8855491110951476633678),(1777,65289853400915678606860424),(1778,14362787964),(1779,136354878177310),(1781,4462605538907061055616509398958228),(1782,614088988508968559886526275610),(1783,824246153520562329),(1784,1026919682966642856),(1785,100066162270238),(1786,133053122068510),(1787,136354073067610),(1788,4612194984015663063088),(1789,74962034874220488720056367),(1790,8855491099955487432747),(1791,16644489340),(1792,1022385842474016810),(1793,72543592520305420429623328),(1794,7600896314764337471503),(1795,7895909108658951888924),(1796,128658296430698),(1797,102816619380797),(1798,129207985717422),(1799,136351925583930),(1800,136353804828750),(1801,136350045888542),(1802,614061785242755238289490698271),(1803,8855301930079440609313),(1805,711652310518341665),(1806,136355549462640),(1807,126456052252696),(1809,711654513232846881),(1812,8523418197380820164758),(1813,9150422813660022513722),(1814,136354878406714),(1816,1116976278793887833),(1817,1116978477548707933),(1818,515045322516465976012992290956),(1819,927827291655610446),(1820,1080949679992873053),(1821,8117553784115428565140),(1822,963853891463290969),(1823,126458468679770),(1824,15436791932),(1825,136354073329754),(1826,136353804419100),(1827,136355549724784),(1828,8855139800492855271457),(1830,118210050850999),(1831,1053944575707963435),(1832,8670987648569691291822),(1835,120408805474463),(1836,73446855664506345747865631),(1837,3947959048583220944913),(1838,282282671080404632232341659679),(1840,126458467917914),(1843,6862625694617493258272),(1846,74960263653486750186463264),(1847,1085468127255675049),(1848,7416487435122425118868),(1849,16309305499),(1850,9150679556779517862047),(1852,864776896872423488),(1853,69521130730622216419066004),(1854,136355147202743),(1856,8966144560948835704986),(1858,9150688566178265882809),(1859,133605831139511),(1860,41210976806738425305113303942096904392),(1861,8966158070098450620623),(1862,68917073739274662092333259),(1863,1022428724232855659),(1864,1094498968762245330),(1865,8302012232500166361208),(1866,70730683838633239379574991),(1869,56221765875503560011464736),(1870,702645114417717281),(1871,74962366992199753001525460),(1872,968370137823649937),(1874,8966171583096624423118),(1875,6862891440529069260833),(1876,133605160050847),(1878,601708682971479263127449272524),(1880,1013428124397068441),(1881,8634058125027982229646),(1883,6862837375893064073265),(1885,136355146809450),(1886,70729023050632425472737306),(1889,136354878455872),(1891,136354878570574),(1892,131956831862896),(1893,126456722620471),(1894,126456723587136),(1896,1121514516997619865),(1897,58034269075611884840026142),(1898,8265123235304366096417),(1901,100065222647824),(1902,8634085138376321482785),(1904,4169446081556575019022),(1905,8043483061248158343201),(1908,8486367065100608348193),(1917,3947959051882494025745)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2574519 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbec54885b91171 0x286a203c4cb01c2 0x169e13b8cd501ea 0x3d45a582911401) (w 0x34a416e86028b73 0x278c5a581fd0b72 0x1f4c1f680f50a32 0x18ac2d387e10c62)) (q (w 0x34a422886f48b4f 0x543d182dd1756 0x28c68d84fc88a3 0x335422882af0b73) (w 0x12043f18277002a 0x175e3e987e10f9e 0x132c2eb85b900c9 0x1f8c00a85a70fa2))) (q (q (w 0x18c43e987cf0902 0x32aa2d3c62b0fc2 0x1bd460f85b98626 0x169c36985d79756) (w 0x18c43e987cf0902 0x1e8c3f1862b0fc2 0x12342eb45a7802a 0x30a22ebc0150f46)) (q (w 0x335415a84510a7a 0x1b4c6e98d1d014e 0x1f842d383ed0bae 0x18c413b87d30fc6) (w 0x36441a444518c56 0x240c66e831301de 0xb7412e851b1a52 0x27c15b8d8d05a6)))) (q (q (q (w 0x1c1a2d3c7b71112 0x3a42e68e331586 0x23ac28c869d1592 0x9dc444809f1b1a) (w 0xbcc2f4884f0f6e 0x6c6d381a3052a 0x156404182b5055e 0xd222ebc27700f6)) (q (w 0x27c15b86d11c36 0x6944758bf51666 0x199e5a5831304ee 0x1a74293c5190a4d) (w 0x2d2c0fe82770cce 0xdfc375466793c6 0x18ac2eb86668ceb 0xfb42d386e48ccf))) (q (q (w 0x369a2d3c62b0cce 0x3d4041894313ce 0x240c5c883330626 0x19428d81bb032a) (w 0x2f4c15a82af04ba 0x27c315827714f6 0x199e2d386d91032 0x173437d89431585)) (q (w 0x1a7456480e901ea 0x27c4758bd30a32 0x1ea440c86d90cce 0x169e31582770b4e) (w 0x68c4df82951afd 0xad4157825d1b4e 0x199e13b807b0106 0xa4c0fe85271bad))))) (q (q (q (q (w 0x205c33389e31696 0x2194573871c8a4f 0xb3413b88eb0152 0x2c42938dd7102e) (w 0x169c31588170f52 0x75c23482b48a4f 0x259c5a541d79866 0x199e0aa82cd0bae)) (q (w 0x278c0fe827703ad 0x153440341d79696 0x1a462e686611172 0x175c5a5831303ae) (w 0x199c427827714f6 0x22e43d346678c56 0xc4c2e686610a9a 0x1ee42eb8b4b03ae))) (q (q (w 0x18ac13b8a7b0cce 0x1a422ebc5270b4e 0x20c0eb46678626 0x2eac38341d79b4e) (w 0xab2333c667183e 0x29ec0eb866708f6 0x1fcc1f6884f04ee 0x169c05885270bae)) (q (w 0x22cc00d42ad8c56 0x18c415684508a4f 0x22441d342ad802a 0x3b1c30881d688a3) (w 0x146434f45a78fae 0x9dc4758a271b4e 0x285438b45d7854e 0xa4c07480ef0dea)))) (q (q (q (w 0x9dc47583a7046a 0xab43ee80150f46 0x363c105891c8ccf 0xa540ca866703be) (w 0xa9c0dd85a70bae 0x21922d3c7d7056e 0x1c5a2ebc6e303fa 0xd2c0548889115a)) (q (w 0x1b8c16b83a7046a 0x543d187dd0626 0xab413b85a7055e 0x9dc2d382af10ca) (w 0x2a46cb87168b4f 0x219418980150f46 0x7f46b782dd0da6 0xadc43282910dc6))) (q (q (w 0x169e2d389e11666 0x2422333c3490f35 0x278c0fe84691a52 0x1a4614881bb04ee) (w 0x974490853d1d65 0xa5469485bb130a 0xad434880f50376 0x75c30888bb06d2)) (q (w 0x16ee13b82af0a52 0x199c097839d0a19 0x18dc45d845b0b76 0xccc06b80f500ea) (w 0xadc18986910cc2 0xa54694861105e6 0xabc0dd852903ae 0x1cf21cec277056a)))))) (q (q (q (q (q (w 0xe9c12e853d1676 0x240c6c780f5039a 0x34a41ce8b4b1a82 0x65c29481d7052a) (w 0x9dc15a82af0376 0xe7613b82af1b1a 0x18ea2ddc07f13f9 0xe9c0f285771676)) (q (w 0x2ccc16b81970346 0x34a437181cd015a 0x14a40eb82990bae 0x1a561ce88650b76) (w 0x18ec53f841b0089 0x18ee0f285190aee 0xd2434fc5e90f6d 0x27dc0208bc5025e))) (q (q (w 0x18dc1b383690c76 0xa9c30886610bc6 0xa643ab8695056e 0x1ec05480730bae) (w 0x2b400d81d70dc6 0x219418985bb0a52 0x9dc00a85a7073a 0x1a445a541d7855a)) (q (w 0xa9e13b82af056a 0x572155c2750555 0x38a428d415d8a5a 0x37f2156cbe9087a) (w 0xb9c1ac439d846a 0x4cc35745a784aa 0x44608886f10e26 0x3a4a099c5f107c1)))) (q (q (q (w 0x5dc2d343e18922 0x16ee1698a008b4f 0x144a19bc0e3066d 0x5d4522425784ae) (w 0x1e0bc80068a27 0xfb20bcc04311b5 0x29c14743ed8bf6 0x175e31a8818851f)) (q (w 0x1c3a2cec20b0b39 0x2c5c3b9463b92f6 0x3c45f746918efa 0x21743a983f28d2b) (w 0x130446986ee8dd7 0x130625884c509b6 0x1ee43d38a3b0f51 0x1d4611986b88deb))) (q (q (w 0x1d4e2f9806b0f29 0x1e3a3acc5010f51 0x337c083410b8216 0x41e3d387a90f46) (w 0x4c23b2c59f1561 0x4623cdc12f0232 0x39743cf47cf9bd6 0x1f8c39688431012)) (q (w 0x1b3c166879c902b 0x33c0bb801290bb 0x7145e1417781a2 0x24c436241c59762) (w 0x1cb2444c6ad0d5e 0x2762456c7111da6 0x38ac58b48cf81c2 0x2426317817291b7))))) (q (q (q (q (w 0x416484862f0209 0x172a484cedb0d75 0x2a024bdc44104f6 0x233c42141b98372) (w 0x1f8c39688090f3e 0x132c5a487a2930b 0x271652e8808934b 0x1f4c40883d91a29)) (q (w 0x271444649c98ff2 0x1622446c7e31092 0x60c3db4589846a 0x18ee31d872a8307) (w 0x178a3aac75507b9 0xc6c6cc49d988b6 0x27f6525878c93cf 0x2062500c5eb0dc9))) (q (q (w 0x38ac51d4a159262 0x1a9a522c5fb0f1a 0x29763898727047a 0x28445248ad915a) (w 0x29fe43a8b5c94f7 0x5ce0978173001e 0x1f8a540cc130da5 0x2a043b64a918996)) (q (w 0x1c9c01d87dc9503 0x2ade4f387a8954b 0x21a564c47b1475 0x12343684ae78142) (w 0x2f161a489149677 0x24ac37783270f3d 0x2a4654887d09257 0x46a44dc2491135)))) (q (q (q (w 0x21325e9c16d0046 0x29244f2847b12fe 0x16025fac7a70f52 0x1ea20aec57902ba) (w 0x2a7c3d345798fe6 0x30860978ce88fe7 0x30a60d082490395 0xe9a615c47b14dd)) (q (w 0x52c35c4c37846a 0x5360a686fb0f52 0x30e63d984010f45 0x6261ec4010f31) (w 0x661f183c106ba 0x371a1e0c6b30a01 0x30fe27e850107fa 0x310636482cd0e55))) (q (q (w 0xadc1578d1d015e 0x7ce1c481f298bf 0x31620f2c1e51a81 0x32a1c4c241048e) (w 0x1f403b830118f2 0x32d415588e498c3 0xe6c2d342ab843e 0x109462a439b8c6a)) (q (w 0x2d8c4c18cd50e56 0x8941ea885b1992 0x624390806f00ce 0xaac1c4800f0e5a) (w 0x229453d80d500fe 0x2e44188808b001e 0x5cc15545a781d2 0x6ec4fb86370842))))))) (q (q (q (q (q (q (w 0x318418885a705d2 0x1c74007872101d2 0x4bc1c4839b11ea 0x5cc62b42ab8626) (w 0x1d7c04581150046 0x23d438e87211b22 0x4620b9c12f0736 0x3a404581bb0016)) (q (w 0x3c0378721044a 0xaac0b9400b8712 0x6240058c9882e7 0x34fa005c389001e) (w 0x1fc57085cd12b6 0x144c39284a7019a 0x3184074808b1722 0x62439083130682))) (q (q (w 0xaae1cd800f0e5a 0x345438d8c2f194d 0x32b402081cd0e2e 0x34cc005864f0e4a) (w 0x18c431687270556 0x2e396812f02e6 0x1dc57d84c50f35 0x3a43af830d0e52)) (q (w 0x18b465681310e56 0x5ce39686310c6a 0x1ca2155cd330016 0x388c39585e50ebe) (w 0x2c155871d020a 0x25fc1978e22820b 0x6846af42ab8e3a 0x31c2197cddd033e)))) (q (q (q (w 0x18b4480442192f6 0x18b447e45a793d6 0x1c6a2d3c5a70f37 0xc042d349839a2a) (w 0xcc41c4832f0442 0xaae15586350262 0x1c5a082c18b0209 0xbba197ccad1306)) (q (w 0x541ac862f151a 0x414097817312fe 0xaac0b941058556 0x416082824b12fe) (w 0xaac08280e91745 0x4c47118cfe820b 0xb8c6294105820a 0xcb462c417386b2))) (q (q (w 0x92c1cd81730656 0x25340d28de682e7 0xaac49f89008557 0x31640ed862d0442) (w 0x4bc082817311ea 0x2d842158d3e8557 0x34e2177c4d10d32 0xc440e68963098a)) (q (w 0x32b4177871b01ea 0x1c9c39683130e4a 0x18c438b862d0e56 0x13442e38c54865b) (w 0x2e4407a871b0106 0x1cac3968313065a 0x10467c432d8c5a 0xa64196841b08c6))))) (q (q (q (q (w 0x1ba4155818f051a 0x4bc082817311ea 0x1044ea8cf88557 0xeda196c41b08c6) (w 0x3292012ccf7004a 0x1c400883bb138e 0xeda1cdcd330e42 0xcb4012839b083e)) (q (w 0x18c439340259a66 0x1c9419384d112c6 0x1c4c3968d330e36 0xaac0128ca702e6) (w 0x4140b988f50dd2 0x62c0054025825e 0x2b04185400b820a 0x256c39482710b8a))) (q (q (w 0x1cb431686250b9a 0x1cb41938725195a 0x37d2155c1730e26 0x2274185826904e2) (w 0x93c17a82110556 0x18ec1a342698712 0x1c4c10d862d0ca2 0x351210dc3130452)) (q (w 0x1cb4316872b05de 0x5cc10d83110e4a 0xc4c39080070e2e 0x86e1c48299051a) (w 0x1cb45b08ca90e51 0x13446a242719722 0x2e44316872b04e2 0xa3414c872d0436)))) (q (q (q (w 0x941c482690626 0x4140b986e911ea 0x672012c00b025e 0x314c012800b1bba) (w 0x2e012800b1bba 0x2a22012c08b0d15 0x41613c84410cea 0x8340b9c62d1bcd)) (q (w 0x12645908722833b 0x41438789010bea 0x2b0c389419d833a 0x125c7568172841b) (w 0x2e44e384df09ba 0x5ce3cd8721033a 0xb8423b853b0565 0x256c106419d814e))) (q (q (w 0x1cb4262862d0c6a 0x1ca43908acb0dd2 0x35f4377420d82e6 0x36e6b8878d01b6) (w 0x86e3b4813f0d55 0x9a60408077022d 0x1c0a138cdb90ee1 0x331a155c727026a)) (q (w 0x7fc6a042ef880a 0x7cc27e41ff8412 0xc641a5834909fe 0xcb64cf80b88413) (w 0x55e40b81570d85 0xe262fe8c911141 0x39ca1cdc2791a91 0x125423a45a78a32)))))) (q (q (q (q (q (w 0x10cc5d0463b8866 0x1a660e985a28d17 0x1b1c36c814f0da1 0x1e6e0a386fa8e53) (w 0xd5a44ec5f50ed1 0x17b43d7495b813a 0x1d661fc87589307 0x13e2544c5f10ed1)) (q (w 0x7345478197043e 0x33440968a890056 0x13e605782a70f6a 0x1eba3dac9f114e5) (w 0x7c464f49f18be6 0x86410a82ff0332 0x2b4c47141f185fa 0x119c2f987af0a32))) (q (q (w 0x1f42d38bee85ff 0x1e943d6851917d2 0x2f9c44e4a8985fe 0xbfc3d2843d130e) (w 0x1ee2560ca890f5e 0x173443e84c512c2 0x1ec3c285c7132a 0x3ac37880f50102)) (q (w 0xbfc3d2843d1582 0x2b444e42ff9512 0x21343d44a898f5e 0x3b0a426c47b0c62) (w 0x1ecc5ce87a9140e 0x11d423d8139109a 0x7342ca8d64909b 0x7c45038bf516b2)))) (q (q (q (w 0x2a142fa8ec30ed2 0x21343578041074e 0x1eac3d685b30056 0x11e41f784750f5e) (w 0x1e9c0708441132a 0x7c6368878505fe 0x171c257861517e9 0x7c2257c44104f2)) (q (w 0x128476141f19512 0x1104544847503e2 0x17d4257876883e3 0x1ebc76184a10926) (w 0xbfc0f887131346 0x265423c837908ea 0x22720f8c4411512 0x26541ef81f103ae))) (q (q (w 0x7c63d784411512 0x1ee43d4897f1475 0x179c3db84990942 0x20c03d847508f6) (w 0x1ebc17f87a703e2 0x12be1958dda83e3 0x1c3a195c32b1771 0x185c34d421b8436)) (q (w 0x32f41b7453f8a7e 0x22cc3db45959752 0x1b4424685008c2b 0x1ecc43189a08c2f) (w 0xad40e48d2a909b 0x1caa44ec52b0566 0x1fc2459c6e50276 0x24bc19c4a89970a))))) (q (q (q (q (w 0x2a161d78a84925f 0x2062560c5171075 0x2b863c788130a2e 0x6a57dc5170d89) (w 0x8a46db47538ea6 0x33425cec34d0692 0x20a428e4ba181ea 0x1fc03d89869053)) (q (w 0x1c8409a86fc9753 0x107c5a347218f5a 0x4c447a81110846 0xa211c0150e42) (w 0x18b401487218bca 0x126c524801511ea 0x2d1e00a88f50262 0x18b4014c5e90051))) (q (q (w 0x6c00a88f51773 0x186c5244bf5968e 0x240c1d34c2f9b96 0x36bc189892b1207) (w 0x381c27e4c538692 0x1bec1578d53013e 0x2a1c6d44c558c5a 0x1bec62a827911ce)) (q (w 0x2b3447a48e78c5a 0x18b466588e7025e 0x239e5938a950c5e 0x18bc37889310e11) (w 0x9943028704964f 0x18b437d86f901b6 0xc6c17a88e70dda 0x48431786f10e12)))) (q (q (q (w 0x28425089ec98ab 0x1bde2fb86f698af 0x1bb46cc86c718ae 0x1bc4384831b11ce) (w 0x4ca62acc550c5e 0x315447386ed0242 0x5845ef86c698ab 0xe9c352803d1132)) (q (w 0x18ac3818235047a 0x1c2418d88e70dda 0x3154374862f0de2 0x11041398aa697bf) (w 0x17dc2f8801b0e0a 0x2f7c5934aa78dda 0x128430783c2964f 0x1d44b180cf0e02))) (q (q (w 0x2744a181270106 0x23d40aa8729120a 0x1bec18d8b27025e 0x1c2431587030c5a) (w 0x239c376862f0de2 0x55448387288787 0x259c5564905825e 0x1bec378890501de)) (q (w 0x1142483c62d0c5e 0x18ac3818b7f0b7a 0xaf437d890501de 0x1bc447386ed0d8e) (w 0x30ea228c62f0c5a 0x1e43ab80d11ce2 0x128423b8af71b52 0x1bdc04e83550c5e)))))))) (q (q (q (q (q (q (q (w 0x239c37680ef08a2 0x1d5a068c3c30dde 0x18bc0998aa704f6 0xf0c37788e70dda) (w 0x28fc00d435581a2 0x1ec04185f70266 0x1bb406883550102 0x8d43a440d191ce)) (q (w 0x18ac62941338452 0xadc31783558de2 0x18b437d890501a2 0x241a1e1c62f0de2) (w 0x6ec4fb803d02f6 0x18b437e81d505d2 0x215406882b70c5e 0x2a9a174c0d10786))) (q (q (w 0xd521e1c0d105aa 0xba447a80d1056e 0x1bb2174c62f0c5a 0x311c16f87050be2) (w 0xf0c174834103aa 0x75606886110c5e 0x18bc378836b01a1 0x18ac38181d5074e)) (q (w 0x75448288f483ab 0x18bc378862d0df6 0x24ac58c80d083ab 0xba60ea862f0de2) (w 0xe9c1aac235068d 0x23d40a68899007a 0x75449582e9025e 0x1bc431587030c5a)))) (q (q (q (w 0x34606882b70c5e 0xd1a0eacc331281 0x1502174c585191a 0x110c3da43c38b5e) (w 0x72467a44519ce6 0x222c23c41c98a82 0x1bfc05685af8882 0x1c1c2f38d671c8a)) (q (w 0x254c06745bd81a2 0x1bde04180790eae 0x1bdc043808d0ead 0x1c1c2de8c2c811b) (w 0x2ac34a40d181a2 0x17c4001882d0b7b 0x1a562f585f70036 0x210237bc03f16a9))) (q (q (w 0x1a2c74f47059792 0x17dc00d85eb105a 0x22ac2f880030a32 0xe9455447b5853a) (w 0x37dc2f587b51082 0x25e242ac29d0d2a 0x5ac56f87b70582 0x38c6b38855122e)) (q (w 0x4ac09780ef0f3a 0x6c5aa87e1025a 0x17ac41688ab0bee 0x17dc00d80ab053a) (w 0x2156052816282d7 0x110423c837107d1 0x1f841d2802b0156 0xc455816b1516))))) (q (q (q (q (w 0x21042fb801b0be2 0x1a546fb85eb0f6a 0x17ac395816b853a 0x1ed63078cd28d2b) (w 0x24c2445c62b02d5 0x1b0c3db8dff027e 0x1cac14e824f049a 0x8a444585eb0c56)) (q (w 0x245412c8e149133 0x1cac14e8dff0d32 0xe9c42082291116 0x17c400185190c56) (w 0x96430648e78bd6 0x2264473460d922a 0x7342d6896c9133 0x16b42d1860c8b5b))) (q (q (w 0x1cac17a829d1bfe 0x8a444585eb0c56 0x37fa2d1c3a71132 0x3842d6c29f0636) (w 0x1edc5f5813f1bee 0x90c12686c31a1e 0x22642d1824f0492 0xc14e85f70036)) (q (w 0x17ac315872b0be2 0xc6c14f424d9116 0xa7c3198914853f 0x17ac3958df701c2) (w 0x18ac14e8dff1116 0x18c431981828b47 0x18ac2d185eb0c1b 0x60c14f45a39116)))) (q (q (q (w 0x17ac3db872b01c2 0x37dc6ff86330c62 0x239e1e4836e9133 0x168c21e8e73097d) (w 0x17c400185f70036 0x220c52f85b08b47 0x11e47528a090a6e 0x146403d855913da)) (q (w 0x6c21e84bd097e 0xc2f5882d0bee 0x9342d188990be2 0x93614e888b0c56) (w 0x2c8474a8cbd16cd 0x168e05c837f07e2 0x168c433885b1d15 0x13f448b45a38172))) (q (q (w 0x934262847b0c62 0x822441c29d0c56 0x359c48b87b701b2 0xdf45a089c70c66) (w 0x222c395888310a2 0x13143a187cb1056 0x18ac416824d0b46 0xa742fb801b0bd6)) (q (w 0x18ac30685f10006 0x2bda126c5eb1116 0x5243918e1f0942 0x17dc00d85f5026e) (w 0x2e220a4c29d1156 0x3242126c29d049a 0x3ba2306c5cb00fa 0x131427d48838c5e)))))) (q (q (q (q (q (w 0x11ec5ac83b1169e 0x17d43ec8401103a 0x183428d824d1d92 0x17c400188ab087a) (w 0x183614e85f70036 0x3aa405086dd1691 0x18344f689b3098a 0x6c1268ec90fb2)) (q (w 0x17c4001829d0bee 0x146a306c5f5101e 0x27b474886dd9752 0x524521488b887a) (w 0x20ec5a78b410dfe 0x11ec24e8b59075a 0x2074455860d1116 0xa742fb801b087a))) (q (q (w 0x17d440785f10006 0x52614e88ab0c5a 0xa7424ec62d1155 0x1bfe31787ae8c1b) (w 0x1834407862f0b49 0x17c400185f70036 0x2d242fa829d1156 0x20ec306880f0996)) (q (w 0x1f640da824d1d92 0x169614e81490bea 0x11ec0a48a5b0369 0x1f641268ec90802) (w 0x22ac2d28499101e 0x17d414e85f70036 0x1264441880e8b4b 0x6c45584a10bea)))) (q (q (q (w 0xdb2306c29d0bee 0x18a22d2c29d0b4a 0x203c0da88838996 0x1ebc18d81490c5a) (w 0x20ec14e88ab0c5e 0x75400d488b8bea 0x7562f880030bee 0x75423d860d09f9)) (q (w 0x22ac316880f0996 0x20ec14e8149036a 0x28ec40741d58bea 0x183623d84990c1a) (w 0x73417e831b0dfd 0x1c8c1d780e10afe 0x20cc3ad8ea906de 0x6c44585830b0a))) (q (q (w 0x20741268ec90bee 0x20ec2d28149036a 0x22ac0ea85d90bea 0x7562f88003053a) (w 0x7522d2c4cb14a9 0x5240da883b0c1a 0x17dc00d85f51156 0x18bc34a4149853a)) (q (w 0x1a4a306c12103ab 0x48434a849908f6 0x16f237fc5f70036 0x9341e045bd8a52) (w 0xce410587548eb7 0x8c08b811b0122 0x11ec17a875b02b6 0xeec05c860d0932))))) (q (q (q (q (w 0x16f437f80e30a32 0x1a54545852916b2 0x17dc00d81490242 0xf0208dc5f10006) (w 0x8f4362460d807a 0x1bfe463834d1092 0x4b44db80e30d25 0x48434a849908f6)) (q (w 0x18342fb801b0156 0xc22080ab143e 0x11ec0a4824d0be2 0x6c09086950932) (w 0x11b429f460d8bee 0x14444a847558f6a 0x524349815b17f2 0x48434a849908f6))) (q (q (w 0x46c14e85f70036 0x2ac5eb45118c1a 0x1a4e21e80f11266 0x1a4c3068c0b0a21) (w 0x17c4001811b0292 0xf0414e85f70036 0x93408d860d1816 0x1a5424c847b0292)) (q (w 0xa742fb801b0242 0x1f4c2c788188237 0x93440983a71816 0x52434987f91022) (w 0x126408d85f10006 0x17dc00d81210d2a 0x56c5fe43c1853a 0x2fc46074511807a)))) (q (q (q (w 0x2af437d85110d72 0x1fe41e0881907b2 0x5242f880030d26 0x1a5424c824d1026) (w 0x46c2fb801b0242 0x93456288128783 0x16f44088a8b1aea 0xc0a488190782)) (q (w 0x48434a84990be2 0x46e08d85f70036 0x6c08d85190ea9 0x9342f880030bee) (w 0x46e09086950292 0xf061bf8c1711cd 0x3aa2288ca4b0f4d 0x6c2f880030236))) (q (q (w 0x1f423c458f8bee 0x170e2e185c70a6e 0x340a306c15f19d1 0x8742a1469382ca) (w 0x19dc5e4421d8056 0xd1417c4543902e 0xd160aa8a2485f3 0x175237dc10f01a9)) (q (w 0x26d425e45d582da 0x231a25ec3e50746 0xafc17c4755859a 0x254172829a85f3) (w 0x1d6e17082ae85cb 0x272a419c28b11d5 0xdec20b488b800a 0x103e20786ca882f))))))) (q (q (q (q (q (q (w 0x3b402789a91d11 0x358a44cc499092e 0x3bc27c48e78406 0x239c18544f9802a) (w 0x239e0d282211aaa 0x101462185470439 0x27ac4908918843b 0x54475807f034a)) (q (w 0x241e00a8918920b 0x241210ec2290439 0x9ac0ca493384f2 0x250600a89050f5a) (w 0x21450f821d0f45 0x9043d986af00fa 0x241449489410486 0x37c210ec8d1002a))) (q (q (w 0x1eb4468821d04d6 0x244a10ec905002a 0xa2c0ee819505be 0x241c10e8db10442) (w 0x6943d689051266 0x31aa10ec0150e96 0x1e8c63883e90546 0xdc410e87b1034a)) (q (w 0x301400a874b1096 0x36c448989190c3a 0x147c46481a50056 0x9ae00a874b043a) (w 0x2592468cc051231 0x1d2c10e81a504d6 0x2f8c44e426b802a 0x9ac0ed8301060e)))) (q (q (q (w 0x87428f88c9034a 0x26fa135c0150e96 0x79e00a81e7013e 0x9ac0d289eb1231) (w 0x2462135c0150e96 0x1e8a482c015015a 0x1ecc357876111a2 0xa2c631889b0482)) (q (w 0xac4828bf311d6 0x9ac4948221038a 0x1eb428f884b06e2 0x5410e874b034a) (w 0x16ac20589d084d7 0x2b4c3d34761802a 0x1ee417881f90a1e 0x31ea178c015039a))) (q (q (w 0x1ee449381f907de 0x88411487610a8e 0x6942f487b705e2 0x4143d2839b0f62) (w 0x1b4409c807f043a 0x9ac13c88eb013e 0x543a580430e26 0x1ecc315869e83f3)) (q (w 0x5408287a503f2 0x11a0fcc26b043a 0x1d2c0d2826b19da 0x7e600a86af03f2) (w 0x97c0dc81c11425 0x7e4112892903f6 0x6e600a874b034a 0x27ac12fc5e90f49))))) (q (q (q (q (w 0x318c136862b0f6e 0x8940fd81b90492 0x1d2c0d281f91252 0x2a4a0dcc01504d6) (w 0x91c631826b04da 0x6e400a874b0482 0x355416a87b704be 0x9041238c6304da)) (q (w 0x6e413580150e96 0x5436081e683f3 0x18ac67787b283f7 0x7346d887b103f6) (w 0x23ac04f821d0736 0x9e44f58c710a1e 0x894020822104d6 0x1d2c0dc81f9034a))) (q (q (w 0xb7c34f41b9802a 0x9e44f587a50372 0x1d2c0d2826b1b62 0x2cdc3d341b9802a) (w 0x171c308899c83f3 0xebc46b833e8483 0x126437286db1376 0x126441b426b8da6)) (q (w 0x147c31884aa85e3 0x1b4c17884990b66 0x184633a86d2867f 0xc30885eb0d99) (w 0x126437282f1067e 0x1b6c369841504d6 0x1264685426b8922 0x2cbc2368af2867f)))) (q (q (q (w 0x125c24c86db067e 0xcfe31882f10922 0x220220ac4051b01 0x264c2d084051472) (w 0xdc434781c2880b 0xe9452c850f0a7e 0x168637386e10046 0x1b1c2d084050d45)) (q (w 0x1b6c4dd849718ba 0x142c284826b0932 0x18c437086350da2 0x9ae19f86df0dce) (w 0x13e027843d1131 0xc6c2a48c9b0005 0x1b6c4dd804f0d9e 0x1b4428284990dca))) (q (q (w 0x1b9c31886e10c6a 0x9ac36b833f0dbe 0xe8c4e98a72809f 0x326c0018b4f087a) (w 0x1b5c02780d1064e 0x1b9c370858504d6 0x18d431885050da2 0x1b7c24c86e50922)) (q (w 0x3552027c2f1067e 0x2c84530426b84c2 0x2bc5a942f18092 0xc3168cfc867f) (w 0x17ac52486cc880b 0x1014027862d0dca 0x10165248002809f 0x23da24bcc750005)))))) (q (q (q (q (q (w 0x1b52282c4c70992 0x33a43668c8f0bee 0xd0c3948e1b025e 0x8c0e143438db2) (w 0x3ab20e1c4130792 0xf2627284e316b2 0x26ca271cbe90005 0x1814001450b8b2a)) (q (w 0x1b0c01787e08b43 0x184627786aa8c0b 0x1cac3618141102d 0x172e2e580028d83) (w 0xf7c45581d70bf9 0x23ac45446c78a62 0x20436388390ab2 0x2c8c35046c780f6))) (q (q (w 0x17f40d28a8e8dab 0x1b1c36a89e30c46 0x228405683888d8f 0x2a3c31143899156) (w 0xe240d2839b0e53 0x116c58d474b8d8e 0x193c23a85c70ec3 0x22a4220807b0102)) (q (w 0x1b543a5c74b0d42 0x278c0d287288dab 0x1d2c36383890daa 0x188a394c1e10dab) (w 0x3d4649843f0886 0x2c8c001474b8e52 0x188c54786a08f5b 0x20dc4028420906f)))) (q (q (q (w 0x1b541c481cd043e 0x21043a588070fc2 0x324400143898e52 0x171c3b088648843) (w 0x9ec220847308f2 0x36c404f81fa8e97 0x2284583839b0cfe 0x20dc394874b1152)) (q (w 0x7ee1c486c7043e 0x20dc0fd81d716e5 0xe24363821f07be 0x286458d875c83f7) (w 0xe2613d8e730b8a 0x1c4c5a38bb90035 0x18b448a46c791ea 0x1b1e47a86c70e53))) (q (q (w 0x5cc24d84230a19 0x18b409788fd1202 0x1d2e09a80d082e7 0x201647a813102e6) (w 0xa647e80290035 0x18b40148b471229 0x23d40988173100a 0x5ce1a186d08053)) (q (w 0x1a8a1a1c44d0f09 0x1b22351c6a70276 0x1a8e3518151027e 0x2c72402c3311a51) (w 0x90c68b483781c2 0x101e18d84069073 0x4dc59c48818ffe 0x234648e80029133))))) (q (q (q (q (w 0xa2dfc5bf0e55 0x9b4001443d887a 0x9ce139800284db 0xa2edc5db0005) (w 0x171400145dd8bba 0x171e2e380028b8b 0xa28cc5190005 0x16cc28f427b84f6)) (q (w 0x17062e080028a3f 0xa219c4330005 0x10ec0014437886e 0x110e22180028877) (w 0xa220c4410005 0x1764001427784ee 0x9e613c80028bb3 0xa482c5b31225))) (q (q (w 0x16cc28e4907933e 0x244e4f080028a3b 0xa48ccaf30005 0x21cc001491d9616) (w 0x24ce4f2800290e7 0xa4a0ca190005 0x214400148cd919a 0x2546594800290a3)) (q (w 0xa33cc6790005 0x2dac001496392e6 0x15262a4800292e7 0xa4c9cad70005) (w 0x29e4001499d9782 0x1d763ae8002933f 0xa4d4cc470005 0x347c00149b598ce)))) (q (q (q (w 0x274666a8002936f 0xa4e9ccd90005 0x289c00149e19a6a 0x27de6a0800293cb) (w 0xa509cb330005 0x369c00146038c06 0x223e44780029433 0xa50dca1b0005)) (q (w 0x27b40014a259b1e 0xe7e1cf800293db 0xa513cbef0005 0x2f1c0014a399b1a) (w 0x29266198002947f 0xa52aca9b0005 0x15340014a5b96f6 0x8fe11f80028a9b))) (q (q (w 0x1fb2311c5b30c45 0x16cc2fe47ed8b66 0x297e2d98d208bfb 0xa33dc5b30cf5) (w 0x3a1c0014a739cea 0x2a4e569800294f3 0xa54dcdcb0005 0x39cc0014aa79d02)) (q (w 0x1a862d986a0955b 0xa05cc0b90005 0x3a44001475f8ebe 0x2b4e7528002957b) (w 0xa56bcb4f0005 0xc7c0014adf983e 0x2bce7568002863f 0xa583cea90005))))))))) (q (q (q (q (q (q (q (q (w 0x228c00142938526 0x278e4f180029147 0xa3a109c5b30425 0x364c001428f8b66) (w 0x214e42980029617 0xa32bc5b30cad 0xb5c00149219242 0x2c765a5800285af)) (q (w 0xa103c5b3040d 0x190c00141d783ae 0x177e2d985de8c87 0xa3bfc77f0005) (w 0xab400142a7854e 0x199e3338002855b 0xa33ac6750005 0x16cc57e4a5194a2))) (q (q (w 0x19fe33f800295fb 0xa4d9c9b30005 0x794001432d865a 0x416082800283cb) (w 0xa4bdc97b0005 0x7fc001425d84ba 0x2c8e72c800283ff 0xa2d1c5a30005)) (q (w 0xcac00144af895e 0x169e2d380028657 0xa2e1c5c30005 0x165400145af8b5e) (w 0x2a2e54580028b2b 0xa17fc2ff0005 0x16cc4144b279b12 0x2ca65c380029053)))) (q (q (q (w 0xa345c68b0005 0xe6c001463b8c76 0x2cbe61780028737 0xa2dec5bd0005) (w 0x11440014b339b82 0x1ed63da800288a3 0xa5a3cced0005 0x182c00141f183e2)) (q (w 0x90612080028c17 0xa2d9c5b30e41 0x142c00143c98792 0xe261c480028a17) (w 0x252a001c0290005 0x225c3cc402990ae 0x215e57087a88e43 0x204a44bce031091))) (q (q (w 0x321400d8d8b0c56 0x2fcc1598a95101e 0x2364021802b0d72 0x27ba159c0a90422) (w 0x3bc59280e3056e 0x2a4095812d025e 0x10843f348d9802a 0x252e40785f30bda)) (q (w 0x17bc3f3861b08e9 0x6944758b47010a 0xacc02180a91296 0x2d52159c8d9007a) (w 0x10f464948d98086 0x42414b80989297 0x11d404380bf08ba 0x246c13d875d0882))))) (q (q (q (q (w 0x3bc2f880878156 0x87c4b383088133 0x13e413a8b43056e 0x4b4097804d1c9a) (w 0x3bc04c80ab1236 0x4260788c24817f 0x47214bc12f191d 0x1e4437840918122)) (q (w 0x1c1a08ec7b10f46 0x16a2184c8170e1a 0x2c5c3b6438b8716 0x27be2f8877c88bb) (w 0x1dca4fdc47b13f5 0x18d43b44ae189fa 0x283e1b28a0e964b 0x2bf25a5c4db19c1))) (q (q (w 0x2d3e2f287810932 0x13145a78a870ee5 0x2d9e0a18b9496a7 0x1c3c5a7877316a6) (w 0x4f45d94b538d42 0x1dcc0a08bb296d7 0x1dcc09b870e8283 0x2dee3768635009a)) (q (w 0x11861b484610741 0x2dec3b481351765 0x1bec2864b7b8dda 0xdcc3b646fb894e) (w 0x1df43a383f513be 0xdbc12c824b0726 0x21d422c87690036 0x48c06a838708f6)))) (q (q (q (w 0x8a43c180ff021e 0x8c37d877300de 0x1ddc0978b7b00d2 0x2efc03d8c8a81ff) (w 0x2741c3876904aa 0x92e5bd812f0196 0x1a1409183870ed1 0x3fc12580950202)) (q (w 0x1a403780230df6 0x1a65bd812f0eee 0x1e0207fc08b16f5 0x21d45b1801b0bd2) (w 0x4bc3bb80ff01aa 0x14246f1410187aa 0xcd43424123995e 0x95604e83868497))) (q (q (w 0x216c030824b0ed2 0x4bc3bb80d50196 0x38c531406196f6 0x2543428769070e) (w 0x404033812300c2 0x2dec097877700d2 0xca403d80ca80c3 0x4bc3bb810101fe)) (q (w 0x144c253406796f6 0x1c41258b9e80d3 0x168207fcb7b025e 0x18bc38787830d2e) (w 0x44c3b384bf0ee2 0x14c1ac8dd10626 0x1dcc1c3876901fe 0x27403f807b00d2)))))) (q (q (q (q (q (w 0x3540338b7b0eee 0x22c030812f0196 0xe5408f405396f6 0xb8c1738685177e) (w 0x2f45bd812f0eee 0x323c1c34061818a 0x21d401180610ed2 0x2dec09787770936)) (q (w 0xa44497406780a6 0x38c0928b9f149e 0x1a606280bd050a 0x20c05ec0810b8d) (w 0x144c5a788bb01ab 0x1ddc03483870c5a 0x14c0628b7b025e 0x2e62034c3690ed2))) (q (q (w 0x22a2062c1c10522 0x1ddc03480ff96c6 0x8c07f406980ce 0x19c5bd877700d2) (w 0x2f2c010806080cf 0x1860298b7b00ce 0x2dec030812f16d1 0x1a6657850c80cf)) (q (w 0x1d9a07fc097021e 0x2194524801b07ee 0x44c27087710142 0x32bc45d850d098a) (w 0x1ddc5bd80ff019a 0x21a41a34101825e 0xa641898b990376 0x1fc03d84650232)))) (q (q (q (w 0x2f2c3b482b716f6 0x143402a812f019a 0x1df407f810109ce 0x1c3c1c3862d0c62) (w 0x845e5876900ce 0x14c5bd812f0eee 0x139c2da405580c2 0xce2033cb7b025e)) (q (w 0x19c12a40ff8406 0x19e02980b700aa 0x2efc080c07b0229 0x2dc5bd812f05ce) (w 0x25340628070821f 0x1ec3168caf173e 0x4bc3bb809d070e 0x1da403380b716f6))) (q (q (w 0x165c0298055021e 0x14e5bd8061025e 0x2dec09784c514a5 0x22c05c811680ab) (w 0x1da41c380a5144e 0x1ddc1898bbf16c2 0x1865bd8783025e 0x19e5bd812f1181)) (q (w 0x1861d080611479 0x22c01f80cf022e 0x1da41758387013a 0x63c02a8067177e) (w 0x1e045bd812f0eee 0x27403080ce80ab 0x13143b48387007e 0x2e7c08b8291066a))))) (q (q (q (q (w 0x1ddc02a8b99012a 0x1563c08b7b025e 0xd6406484751151 0x1da403d8083177e) (w 0x4bc02a80e3070e 0x14402c800f16f6 0x112c1c3405580a6 0x4bc02a862f0ed2)) (q (w 0x2c6c06a405596f6 0x1a5c2ea84a3023e 0x18b4565850d0186 0x16c02c805100aa) (w 0x445bd812f0eee 0xa44175405180a6 0x142403d80ce80ab 0x171a030c12f00da))) (q (q (w 0xa6414680678106 0x1841018b990d2e 0x144007810300aa 0x2dec31a80530c5a) (w 0x25c061806880ab 0xb42030c0111596 0x44565802300be 0x47c02a811680bf)) (q (w 0x1ddc565806100be 0x14c0088b7b025e 0x1da444a838680ab 0x3c5bd812f177e) (w 0x18602a805100a6 0x1445bd812f07fd 0xd6402e810080d3 0xe1c3b480bb016a)))) (q (q (q (w 0x184097805500d2 0x13ea038c05316f6 0x1b423a83f911da 0x20c0678bcb04a2) (w 0xe1c3b4805116a6 0x1dcc034870f16ce 0x45403884c500aa 0x25e097806116f6)) (q (w 0xf441b7845f0179 0x1ddc5e5825100da 0x118425640b5825e 0x1ddc04180b502ee) (w 0x2d60978b7b022a 0xdbc44383cb07e5 0x25c05a80b90c76 0x1c3c5b38051001e))) (q (q (w 0xe1c3b480610ee6 0x2dec5a0805500d2 0x1c402980110eee 0x845e583a080a3) (w 0x4bc3bb80510046 0x1a41c3876916f6 0xd62028c07100aa 0x4bc04a80c10d0a)) (q (w 0x2f2c1ac407196f6 0x14408f802100ba 0x1a41c3876900e2 0x4bc029805500c2) (w 0x18d40a0405196f6 0x86a029c0510d56 0x1460288053009a 0x134387813b1649))))))) (q (q (q (q (q (q (w 0x1dca029c0510d9a 0x144366805316d6 0x1da416088c680a7 0x18b434b405580a6) (w 0x1a627080b880c3 0x1d1c020802300d9 0x24c428b86ab0452 0x1ddc28484a7059e)) (q (w 0x1e0c026870f00a6 0x1c60b886350ed2 0x1c44558b211151 0x18b4318877d0ece) (w 0x1e0c3b3863500aa 0x16c09940718c5a 0x1aac17c8123039a 0x14343be823d0472))) (q (q (w 0x6c034849b0c62 0xadc165817116fa 0x1da4463893100aa 0x18402987770eea) (w 0x1d9c038862d0f02 0x36f202ac7830c6a 0x24dc16040698a32 0x171c1898bc51636)) (q (w 0x22a413d875f0882 0x154316863500a6 0x934707405580c2 0x1c60ab87b680c3) (w 0x1e14377814f0f1d 0x2d62f9801a812f 0x99205bc0dd100d 0x2dc38340bb8f16)))) (q (q (q (w 0x3060aa879a816f 0x5cc0608cf30f51 0x1b0c0a587068183 0x2ab403e8a268187) (w 0x3563bb80c589c6 0xac4ef89650e8d 0xec43b682ad07d2 0xe4c22d836f075a)) (q (w 0x11e44f685c706e2 0x1534078807b0102 0x1ddc56b84bf0746 0x26ac5704101887a) (w 0x131423d80530eee 0x2aec36e41038202 0x40c4f680d5087a 0x40c03d89ec821f))) (q (q (w 0xe401a888a8227 0xf8c1f484fd07f6 0x14c3b5872f0eea 0x1db41b88101098a) (w 0x1b341d1810f10a2 0x241c055870f0142 0x47e08189ed0226 0x1d1c59489610ecd)) (q (w 0x15437687830c7a 0x1c3c2e6811f0ee6 0xe8c03e80ab0b8e 0x131421e8113120e) (w 0x27b442883710202 0x44e087876d0206 0xc8408fc4c50c4d 0xdf43c18b410dda))))) (q (q (q (q (w 0x40c42880d50a36 0x2c9a06ac1010eee 0x10f43b380d50b9a 0x1d04089810313da) (w 0x43c08189ed0226 0x40631688a881ab 0x1df4081c62b0d41 0x1a845ac801a821f)) (q (w 0x2e0a089c7770bde 0x1b2c28f41239816 0xda4443812306fe 0x14c23d86111706) (w 0x44c5a787730eee 0x117408785ef0036 0x1dcc029847b021e 0x104438410f969e))) (q (q (w 0x1004205876d0d56 0x2e0c280862b0efa 0x1dcc3bb805308f6 0x43c0898369169e) (w 0x652087c6a115fa 0x1a443b641139986 0x1794403412380a6 0x4ce4768122824b)) (q (w 0x1c0a0a0ca3b1091 0x205a0a5c7990e1a 0x26bc3dc41578cee 0x179441641739256) (w 0x14bc4f2862d02ef 0xc6c418421b8a52 0x14bc29486788497 0x20b41748820849b)))) (q (q (q (w 0x23243168d0511f2 0x92c296852b0a52 0x64c0c68c630f26 0x18c4412821b0322) (w 0x18b445b8d9f186e 0x318c2948631104a 0x86e0c88193031a 0x1ddc31685eb1059)) (q (w 0x126c57b421b8436 0x5de31581768497 0x1ddc46485ed1b05 0x63429585290be2) (w 0x19e212ac1930322 0x5de297852902ee 0x3834126c2550499 0x1ddc67486fc84b3))) (q (q (w 0x1a64097814f1716 0x9341d382350a2e 0x1e4c47c82591042 0x6440c9818d18c6) (w 0x5dc412821b101a 0x1b6c0f586fc849b 0x318c0aa814f1716 0x20340c88193031a)) (q (w 0x84a0aac24d0436 0x96605382e10942 0x14ac297836b0c3d 0x6440c9818d18c6) (w 0x5541eb8177104a 0x1fac40e8a6b0fae 0x17942f785ed105a 0x14ac297852913ca)))))) (q (q (q (q (q (w 0x2094126821b101a 0x275c40e415582ee 0xe9c0aa87770bea 0xc9c3af86fc82ab) (w 0x1ff447c8c690626 0x1ddc2fb87eb13c2 0x2f3412a882113ca 0x14b4297852902aa)) (q (w 0x6440c9818d18c6 0x5dc412821b101a 0x18bc4164155849a 0x55400a87770bd6) (w 0x5de463872c82ab 0x23ea0c6c62d1881 0x50c3d941919bda 0x86e30a87a88327))) (q (q (w 0x5ce0b9892b0f09 0x936404897d0f3d 0x237a12ac1490551 0x2ce43dc42659262) (w 0x2212142c6f10f52 0xb2e0aa846f092a 0x1dca167c07f0ec5 0x171a168c0531726)) (q (w 0x2dc43b942e99636 0xbe60aa836e85d7 0xe62194c15510e9 0x5544dd433582aa) (w 0xdbe0aa8884868f 0x6521b9c1551231 0x5545ac419582aa 0xe4e0aa885a870f)))) (q (q (q (w 0x2d521ccc1551681 0x5545eb43a182aa 0xffe0aa8cae87ef 0x350a22cc15510cd) (w 0x554513445b82aa 0x11860aa8a7c88bb 0xd42232c155154d 0x554746435182aa)) (q (w 0xc7e0aa831e88df 0x271a251c15515e5 0x55469244a782aa 0x139e0aa8aca895b) (w 0x3227dc1550b21 0x554487400d82aa 0xe560aa83948a13 0x2b52294c15510a5))) (q (q (w 0x554598452b82aa 0x1e0aa80068a5b 0x221a297c1551be1 0x55449e459182aa) (w 0x11a60aa84688b2f 0x226a2dac1550dd5 0x55452b45d582aa 0x1a160aa8be48c2b)) (q (w 0x16522d1c1550b45 0x5540f4459582aa 0x1a460aa86f683d3 0xf22285c1550a15) (w 0x5542e943c982aa 0x1a5e0aa88ee8ba7 0x42236dc15511b1 0x55402f410982aa))))) (q (q (q (q (w 0x1b760aa8a7e80bf 0x26aa062c1550189 0x55408946eb82aa 0x5431789168227) (w 0xd742b587cc82ab 0x18ac3e546f786c2 0x1c5237ec5eb0df7 0x1c361ae835b0c7a)) (q (w 0x38ea330c6610b8d 0x2b3c2ca47418732 0xd744be45958a32 0x117c285474786be) (w 0x247458989e105f2 0xd6c31e450b8a32 0x1f323b1c7bb06ba 0xd7431887c11482))) (q (q (w 0x29023bbc7bf06be 0x1c523c9c35f06ba 0x1d1c3df479b8e8e 0x1f5e2f387ca8e8f) (w 0x15aa3f5c62d0f81 0x1ff63e3836106ba 0x2162406c56b0f89 0x1f0240ec35d06b6)) (q (w 0x1464728482190b2 0x20b624c8b20904b 0x1f5a418c5191815 0x103c1a348538c5a) (w 0x3745da86f290b7 0x1e4c3e6486781ae 0x21d628c80c490e3 0x21c43df87cd101a)))) (q (q (q (w 0x1bf43e3836106ba 0x1f0c2fb87bd0be2 0x17ac3e587eb0bea 0x1fae28c8a928dfb) (w 0x1f1a406c6fd0ed6 0xd7431887cd0ad6 0x221640687c506c2 0x214e44288530f85)) (q (w 0x20343e287fd0f99 0x1ff63de85f30f86 0xd6c1ae88531041 0x207640e87c0901b) (w 0x1012406c80d0f8d 0x3c438a8143150e 0x1e8443e8987098a 0x1f0437e876b002a))) (q (q (w 0x1eec3fe843d10a6 0x20343dd8105101a 0x1ff637e876b0ffa 0xec43e183870fad) (w 0x2b5c3fe850b1366 0x2b42d78be68faf 0x1dac3eb880d820a 0x29bc37947d78dfa)) (q (w 0x101423280eb08f6 0x1bf43b580150f42 0x1f5c26288530f82 0x1ff42f486fa8faf) (w 0x186237dc7d70f7a 0x39bc69446198b26 0x1f022c0c6190b02 0x92411246198f26)))))))) (q (q (q (q (q (q (q (w 0x1f5e26586068f27 0x20823bbc6fb0eed 0xd741ad81d70c5a 0x1bf43b587770f8e) (w 0x208639882a68ffb 0x1ff63fe85e90f95 0x1dac1af835d1041 0x2b437d87bf0dfa)) (q (w 0x1bf43b587fd0f7a 0x2d1c4be87148ffb 0x1efc1af835d034a 0x1dac3fe87870df6) (w 0x1ef42f987c30dfa 0xd841ae8bdc9043 0x25021b0c7fd0f0e 0xebc17c885384f2))) (q (q (w 0x29543a78a9902ba 0x1d341b087c50a32 0x1f2c2f987c31042 0x1bf43b587bd0bd2) (w 0x1bec3a3415d8f76 0x276a1b0c7fd0f0e 0x2bc02182790cea 0x1bf43b583610e2a)) (q (w 0x196a3a3c15d0f76 0x1dac1af835d0e62 0x57437d87bf0dfa 0x1bec3df879b0e8e) (w 0x20740aec7fd0f0e 0x1efa398c7770f8e 0x1ff43c386fb10ce 0x12e439883610e2a)))) (q (q (q (w 0x1bec3df835f06ba 0xd741ad815d0d1e 0x140423d833e82bb 0x4bc0ad86b10806) (w 0x1bf43b580af024e 0x13bc3e3433f81c6 0x1f2c590847b0c56 0x1eec2f685e50f86)) (q (w 0x1ac4097815d067e 0x2bc071812702b6 0x1ef219fc6fd0ed6 0x5743e0833f0bde) (w 0x18ac42c87c6867f 0xd7e3dd835d06b6 0x1f2a1b0c5ef02b9 0x1f041afc5e506be))) (q (q (w 0x21450f44b982ba 0x5742f687c30972 0x1dac1b087bd015e 0x217c35844b98dfa) (w 0x1e8447586910e9a 0x2bc15782b7002a 0x1f0a347c6fd0ed6 0x57434786fb8bda)) (q (w 0xd843de84b906be 0xcfc379814f02ba 0x1bf43b580150f42 0x2a4475433f8f82) (w 0x12e618c894886bf 0x1e6a347c6fb02b9 0x191c3de46f3867e 0x1efc347815d0bde))))) (q (q (q (q (w 0x235c3de46fb8de6 0x131427f85ef07f2 0x57437d807f10fa 0x1e8419f87150286) (w 0x1f0437e876b002a 0x1bcc3df83b30d1e 0xcfc38a87630f0e 0x1bce19f870c80ff)) (q (w 0xe4e590839311ad 0x2d0c54a894508d1 0x1bf43b589871aa2 0x1bcc3dd80f50766) (w 0x21c43df407f80fe 0x1f3203fc7c100fe 0x2ea43df44698c32 0x1fc37987bb08d2))) (q (q (w 0x11a62f287ca80ff 0x1f1437b87c70a96 0x152e0ae851f0d1e 0x1fc2a583610f79) (w 0x1fe19f87150ec6 0x2c8460c80ad0a71 0x1ac21b0c1a5180a 0xbc01587c7175e)) (q (w 0xd843dd83e910b2 0x17942f787cb0f7a 0x1f040ae835d06b6 0x1dac0d2833f0e2a) (w 0x1a3c03f874d0dfa 0x2c84248836e80ff 0x18b403f433f86fe 0x337203fc15d08d2)))) (q (q (q (w 0x87c1fa415d81ea 0x19e41da8b570af6 0xcf41b283671326 0x6fc318862d0ace) (w 0x14645fc849710e6 0x9e40c789d0837f 0x69428c8b3303c6 0x63e3168497037e)) (q (w 0xf341f58b570cf1 0x214c316818f11a2 0x63e28c8873037e 0x296c17c837b0769) (w 0x6fe0c78519079a 0x353411181891965 0xed41f786310b3e 0xf3452d88d104f2))) (q (q (w 0x6fc4a08367031e 0xbe20dfc62d0a32 0xe02111c37b075e 0xcf631683730882) (w 0x14641118ab106ca 0x2ec2111c8cd031e 0x32fc0f181950226 0x9ec316827904e6)) (q (w 0x2504558863107de 0x2334111836706d2 0x44e0df818f0a32 0xda40f1c6311325) (w 0x88e0df81130aea 0x63e111833d031d 0x44c2ba836503c5 0x18b42f141e3837e)))))) (q (q (q (q (q (w 0x2a1459981a70316 0x146433c82f9043e 0x15d40f1818f0b6a 0x69e11181bf0226) (w 0xcf60c585610bc5 0x150419e852919e9 0x63c56781a70cf2 0x80411181e305f2)) (q (w 0x44e28c81bf0226 0xc7a0c7c1a10f25 0x4743dc41a7900a 0x96a08ec3df0ad2) (w 0xce20dfca1d0406 0x6fc0c5818901d2 0x5d401183650422 0x8c0ba8aed0c62))) (q (q (w 0x10fc05683f682eb 0x8062eb87b883c7 0x11d2111c8b1162d 0xecc483425b8882) (w 0x23e21a808e867b 0xd6e275845508b5 0x1b4435781390e25 0x250c5a441398d46)) (q (w 0xd8651d877286bb 0x191a1dac5f70035 0xcdc64b43cd815a 0x8021f5c0a901c6) (w 0x806396813d0276 0x10f44d989ad068d 0x11560a3897887df 0x1464220868b06e5)))) (q (q (q (w 0x96c22087b486e7 0x1464228445b86e6 0x11a62218c9288a3 0x194a24bc17316c1) (w 0x29e406a44eb85be 0x17cc2f685f50036 0x152e5db89a68a73 0x11ec39381430281)) (q (w 0x159c07780868acf 0x159e3d988131006 0x5c45ae81c7019d 0x193a0b8c08b0936) (w 0x11a0e3c33303be 0x169a2bac4f10cae 0x171a2bdc3c515b2 0xc8431385cd0b6e))) (q (q (w 0x263c262884916be 0x15ec23a83870762 0x1e64041808100f6 0x1c9c075870301ea) (w 0x17bc2d3432181e2 0xc8619087f11a1a 0x14e641a851b0a71 0x131426a89590bc1)) (q (w 0x14041fe83fb09fa 0x11ec29c85590fba 0x1cfc23c847506e2 0x4dc041807b1046) (w 0x3c439380eb0e06 0x15c2190c32100fe 0x143c1d383a31bfa 0x387453c839b15ae))))) (q (q (q (q (w 0x211c4d6883d0bca 0x204c2538a07068e 0x20c23a89b90642 0x1c846cc432181ea) (w 0x173c42445398f66 0x3ac3cc87030e4e 0x15ee3be80f101ea 0x35c2d38dfd05f9)) (q (w 0x3ac07a87210f32 0xc843f8459f874e 0x167c03d85ef0643 0x173e10889da8b3f) (w 0x1ecc15782b716b5 0x1c9c040807b002a 0x3c438180f50f32 0x1eca2ebcec901d6))) (q (q (w 0x1c9c15581371a46 0x17dc19042ab8e06 0x543be85d700f6 0x1fc425089ec8643) (w 0x14e437085f71c3a 0x167c475857b0efa 0x3d4040807b0642 0x3c407585d70e4e)) (q (w 0x249c6fe83a68643 0xdec2af831b05fa 0xedc22f82f91092 0x12fc2e38e470a32) (w 0x119454989c10986 0x1e64190844304f2 0x1fc222fc0150f66 0x117c2f781e383c6)))) (q (q (q (w 0xeda22fc3210efa 0x241c4e085190d2e 0x1fc422183b7818a 0xa742fb85f11c3a) (w 0x119222fc32108be 0xc846868ec915ea 0x173408f85488a73 0x9e42e388490636)) (q (w 0x1e6400a87b30886 0x1fc41e485488abf 0x157c3be8e1d0bee 0x78c3be457b8a72) (w 0x15ec0f1c5f10bde 0x14e4190845f1892 0xc840f1445f8242 0xa9434e41e38a72))) (q (q (w 0x252c4e086968af7 0x1df470e85f70fe2 0x110c2e585190af6 0x14e419081e304f6) (w 0x46c58387f08af7 0x20fc120411b8bee 0x11940548e470eb6 0x1df400a893304f2)) (q (w 0x1e6419084430236 0x78c2bd845f0e4e 0x395c2af82aa88bf 0x78c22f812f0af6) (w 0x17dc1db87f08557 0x110c155877d1c3a 0x78e190853903c6 0x1fc2140c28109f9))))))) (q (q (w 0xc863be82ab8bee 0x17c41dbc4a1160d 0xc8422fc1210d2a 0x30ac3d945398efa) (w 0x157e0f188930e06 0x10144f4828f0b91 0xa02147c8130abe 0xa060f188131126)) (q (w 0x9e413a842d0295 0xa3c3f882810eb6 0x4bc04e81631006 0x1a4c4098def159a) (w 0x13fa0a5c1e30a72 0x204c449814b0d66 0x1a4c6f7812f02c2 0x52e0f18539159a))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,864778000343646241),(2,1842008533760032774),(3,1013423727491358865),(4,16949685328359529442341665865445228578),(5,6899870500373311791134),(6,132505379938449),(10,1581239),(11,90068884532268669761585190),(12,2150183034105780239313138958794822),(13,1753174),(14,58034269075629479643529248),(15,1121523315976298665),(18,6936818032816577257612),(20,7084333429812051099662),(38,12215115830),(39,123709487775768),(40,100065826226209),(41,12214255649),(42,123707273224246),(47,68007981018575742002372745),(48,1117025211222769719),(50,842273747780182166),(51,134152365236338),(52,8855495628299160641650),(53,69521278372114502424944672),(56,9150593972439249518625),(63,67),(67,968376734893424754),(68,297137347494716231541116469282),(70,4381475899887696226134034681634966),(71,7933059316282608001174),(72,8117414168678488031372),(75,8265006138415385100321),(76,118210050646071),(90,1753191),(91,9150566931048664883227),(92,995415378846400626),(93,65892287042749350055206967),(94,134154512719986),(95,118210050777247),(96,1008911880117485601),(97,9150287701274698194977),(98,124259512541298),(104,1277980),(105,8855419042361449373723),(106,986406528108871734),(109,8043618172539943247899),(111,123615100291544634567647238),(123,65893541556477997068533816),(125,8523413693231168676015),(126,554659404363592176053975769105),(127,864795044787683505),(128,15101247670),(129,16174727283),(130,1053960524197716082),(131,579423646275164651110762283039),(132,1040451924875534486),(133,8265006138415116664865),(135,119309226369078),(136,864778000343892001),(137,1058472921126355058),(141,72541415754965124251050016),(142,58034195207588390975832123),(143,121504424427580),(145,8855446074959027961910),(146,136354072518746),(148,8265069192108703334433),(152,864778000343957537),(153,74962256262186367517638710),(156,864778000075456545),(160,8854941611871271845920),(164,15435522103),(165,1080951332079345776),(166,1008911880117420065),(169,1008911879848984609),(170,15033966688),(171,1117015867520909405),(174,1058466321506164911),(179,136353804320784),(181,16644300855),(183,8855446047466539458593),(184,8302003200008452776086),(185,105565599793213),(186,37389000026608583168143160737224859695),(187,5829463893707348770846),(188,70730646931632093517963423),(192,34458075451054643992690728),(193,9150593972440189042721),(194,508966138433372199),(195,14905419600110310195234),(198,8301746485477669019678),(199,1085494515534733454),(200,614088989542040300900630102042),(201,8855301908088200896543),(202,12081004712),(206,75264229494199290384801945),(211,562081301574764766021884788850),(212,1117010367413059752),(213,4612231004564197179424),(214,282282671080314557490545287182),(216,508960089374588960),(218,126458468417626),(220,127005874454574),(222,113811198836895),(223,326705636228948679571119993354664251891852),(225,62569475050789542951002254),(226,1040455770481967273),(227,129205167038621),(228,9150666051479267647654),(231,1121524415823536303),(234,12952461342),(235,102816619053134),(236,15436791990),(241,16107921520),(242,70729097265501268822294642),(243,74962034730104752700743831),(244,106115557032093),(245,968376734893449369),(248,581901339631721300074712416320),(249,1115162498626862554142646482961081441754259482),(252,65893541200650740385185806),(253,1116995523670302840),(255,842273747243212914),(256,86869740363801),(258,1085494515534741673),(259,126458870521952),(260,16617317568843919526204783753802522650),(262,1013431425616298014),(263,9150621008333282426977),(265,616564265231618840321659682931),(269,74961665822190993291083808),(270,1058472918306521134),(273,63474140097987828366565408),(283,4612194984014454841361),(287,9187537021625127215218),(288,63475689912756135013843058),(290,914292853273387022),(293,1013428127752511641),(294,8043618153843279872031),(297,8892389092256384262289),(298,126456320933943),(299,8892371075658583056529),(300,9187523502030688821363),(301,118761685434482),(302,8486344547653704138866),(303,117660630065216),(306,9150548866618282606624),(307,614054529363309102598229131288),(308,990890335050899596),(309,1040432681274695731),(310,100617462112370),(312,8043618185727237677083),(313,12148170866),(315,102816619585650),(316,12282388594),(317,12550824050),(322,8265006121917610459168),(323,788217906391629969),(324,20771621605574722358532351492748804162),(329,1053945128820097138),(331,118208171581473),(335,4611978784842451255322),(337,120411020517559),(338,1080966727188471920),(339,842273745968218226),(340,126456320933946),(341,131955757547575),(342,70730241089731879131857010),(345,9187487455640946991200),(352,1116998272919207993),(354,100615985537177),(355,307042076882487431396084695084),(357,8006855315719552426126),(359,972895730905194647),(360,1008926175512887350),(363,56524071293057989585592434),(364,927827290380312637),(365,1012669107979486760398422941730),(370,75264635128894884081279129),(372,9150539939142346096754),(373,8265123229802110042144),(374,1116998273120780440),(375,508966136822898705),(376,65289927201415417851674767),(380,14228750536),(383,1058466321841143872),(388,74961665660079549385949243),(398,16644882556),(399,6936818041063652671602),(400,131955758121072),(404,119311441690777),(405,869297544567799922),(406,8154429267762761384050),(407,4868357726708844398909119237799966),(410,995413729243439254),(411,100615985537169),(413,544988887400505376),(414,8670956121173276180594),(415,1040455223410811022),(417,72544183234994530919088192),(418,4464548950738848653329),(419,123709622509772),(423,508942496047685664),(424,8670956116774760267930),(426,508942496047759407),(427,788217356233130129),(429,8265136760400725508246),(430,67707889381459041935024160),(431,1040432131183337631),(432,67706561076262051166732320),(433,14794739153262386675778),(437,833228057832972320),(438,15436529788),(439,977397681265098894),(441,1117021915708055666),(443,12027736550504451858438),(450,8670987639217533354032),(451,136903762043084),(452,136354609979506),(453,2434168959531839468935591106019362),(455,131957033476281),(457,1040453024387555530),(458,4482848325663525781442146834940040),(460,121510733349021),(461,1040432130981847154),(462,72544183090809514660061227),(463,1049459124130234482),(464,1040449725315334286),(467,1425454),(468,2914842299064660647967),(469,1008911880251637793),(474,1753143),(475,1121514515386802290),(476,1053962723153895598),(480,69823399137573463825432678),(481,1085494518957351078),(482,136355549855856),(483,360331405596942367),(484,75264155662188648540119154),(486,1040451924875927735),(487,65289410557456870878118033),(491,977343248056573984),(492,1080992568462647392),(493,119861063303371),(496,1013429227600052344),(501,927842140230508701),(502,126456119107681),(503,8670983145520625279090),(507,8523382168583801094294),(511,123709286916241),(514,118761685704818),(515,37783175050993310903001119),(518,4612230989720387510304),(519,1058469621383405766),(522,508950193568604177),(523,1085494517682487497),(528,1035946125620854898),(529,7933041304633146048545),(530,1008926173902381086),(532,1008923428546789520),(535,34458075595187426402336840),(536,113810192195729),(537,118211795902578),(539,120410819158130),(541,14295916658),(542,120410953375858),(544,14430134386),(545,14698569842),(548,526974488891007008),(549,87971601817753),(550,72544183234994528905068603),(552,1117021915708088434),(554,292766415130435609),(555,9150666051479267631279),(556,132505379938511),(557,1058472920454709362),(558,986406526230118514),(559,118208171548727),(560,986399382491603098),(561,1013423729169260689),(562,986406528176308338),(564,1053962723153625202),(567,8302021240799134081227),(578,1117015867252736089),(583,2434136767347830231678982132613144),(587,58035302232927889806745692),(590,15436882102),(593,69823546729544850863652978),(594,75263491412736369298186390),(595,123709890977992),(596,508966136890007599),(597,9150666051479267893455),(598,1013431426757615773),(599,869297544567668850),(604,292766414727798813),(605,508963937866752047),(606,66196436693305054948753422),(608,66196141946244982651985978),(615,134705006485564),(625,1017933926738837618),(627,123709890822301),(629,136901480013993),(630,126458871070816),(631,508960090112655377),(632,1058448728514699406),(636,968376736504078400),(637,8892389088408227872910),(641,563016478237302816),(642,117269494288334069109948482),(643,8855256894083166642233),(644,9187518998432672465041),(645,8892389116448727556210),(648,539799890179962280573300899872),(649,8301958157414907936913),(650,1121523314097250473),(651,4612194960923368480800),(652,129208120270962),(653,15705358563),(654,15436898419),(655,15705333875),(656,9150593984536695742522),(659,963836847220981792),(660,1121520563573293170),(661,103916399558813),(662,995414828620832910),(663,98967926169768),(665,914281307998478367),(668,1080963976798609520),(671,1080990919330308294),(673,614085967374767942506377764890),(676,120960977182834),(677,70730683825120790693068942),(678,120960977428594),(679,833234654902837280),(680,6825858310556631916575),(682,563000535318700064),(683,13282196222757367775272),(684,127008023109787),(689,8855486620552029077654),(690,37783101309056311812956207),(691,4868332967908464776415260634398832),(693,563012083009732682),(698,581897712522198554209873543283),(700,9150621011632421527616),(702,8670987641972487217325),(704,72846451511323793389117610),(708,34156102363165156679475231),(709,1103511113872875695),(710,1753209),(711,87415134281760),(712,116562259992721),(714,8892389116448593272946),(715,72844680538322124993282214),(716,116010759012502),(717,131957302050988),(718,130307833036989),(720,37783138157505163148353567),(721,8892371096552592826482),(722,941321048107474976),(723,129208119681138),(726,74960115723716254171922458),(727,1040449723704721522),(729,991347),(730,1067469673812541582),(732,851246856536596505),(733,12282405017),(734,1022437526366052466),(735,9150296712870456139806),(736,124808731189362),(737,9003060573691461648498),(738,134155586650226),(739,134154512908402),(740,136355549470817),(741,124258908258418),(743,1035928531555762223),(745,1040455223813529757),(746,132503232192687),(748,136905641074802),(749,136905640812658),(750,134704470073458),(751,136355885293683),(753,136355885252788),(764,15053083658781287170102),(766,16644882547),(767,14942159963120948469775),(769,74962034734607802572284018),(770,9150512881256066441231),(771,309521583406471128460841713695),(772,36574175444396339576045600),(773,8671010163818981802098),(774,123707340349597),(776,55011437963718945912832032),(777,100616455323807),(778,8523382166934332252302),(779,58034047696689494684598304),(784,72845455256526777952116878),(785,16644751475),(796,1751936541212622854),(797,968391028141899890),(798,355825057190502431),(799,995357646566055968),(800,15089887040847405711394),(801,9187518983037898793074),(802,127005942538286),(804,14794739135668052885538),(805,14499591248083033849922),(806,14757935753601934344246),(807,12617998506),(808,103916131229862),(810,355820107844632593),(812,544971293066715168),(813,968374535870169230),(814,8043645160598039691296),(815,4612194960922563051549),(816,9150580471538992431218),(817,508966138030923808),(818,14905509706191610757174),(819,4422040716374104608891404326010906),(820,436899196936232992),(821,14942313105852063088706),(822,15052993570294320398402),(823,3187015),(824,4612122917624323768337),(825,8855364996965891448886),(826,1040449725315604594),(827,1117012562409168989),(829,136353267212366),(830,1080993118353580239),(831,8523287577596651708530),(832,9150593986731289804832),(833,127005874397230),(834,1058466322848104590),(838,119311038160928),(840,8523364149783822516369),(842,16643448862),(843,1121523315238363340),(844,37782879758955350617096239),(845,9150666051479267909830),(846,1053945129088696474),(847,136352327458880),(848,16644489331),(852,1058459725644046478),(857,1080987069696835665),(858,136354475810912),(864,9150593953747551846433),(867,864778000343236641),(869,1058460275534569670),(874,1116995523670524024),(877,8523364149784896331926),(878,7933018773990558343304),(881,102816619511959),(885,1013431426891849943),(890,8265123235299668262944),(895,8855085709465013911584),(898,74962034432816043828830234),(912,8855301948774091194429),(916,123707944517696),(924,539769061058762446553242501160),(926,1053962173465280654),(928,8080574727575089422484),(932,96768432914478),(933,85766269313055),(935,1121523315976560841),(936,8264789916149141086255),(937,8486484176285388226592),(938,4612230989720387321881),(939,7084391996402779259034),(940,8265082702903021928480),(941,1121496924475826326),(942,103366643630194),(943,103366643654770),(944,136355885293757),(946,72544220164525770350887084),(951,4612194984015662948369),(959,53801811172329814988398618),(965,981871590654828571),(968,4612167953620597694493),(982,102815746965618),(996,131955757572208),(999,544751652587908354480348020884),(1003,309521583406466624861214343199),(1007,132504037032000),(1010,981886981669904411),(1012,74961665925842512922214550),(1013,1058472920723415154),(1014,15436791923),(1017,65893541281724879593799712),(1018,4169401060405050335257),(1030,1053962723757842546),(1034,4746623651378161915589253765972015),(1042,71032915284523648158122098),(1043,4169401057656271274009),(1044,8375664083211111284851),(1046,1121523315909517519),(1048,71032915266509249380204658),(1049,8523229028602338467990),(1051,4612095881731566288927),(1052,1085496714558021798),(1055,1121496924475957398),(1058,87421241901089),(1061,1040455772025577647),(1062,594269252609549336162979020847),(1064,986407080079966322),(1066,968380033428308121),(1067,72543814183016161840848928),(1069,8670983143871089336518),(1070,9150422813657874776121),(1072,9150621011629736509529),(1073,1080969473349263407),(1074,12617998487),(1076,747675611052908593),(1077,508942495779127313),(1078,136354878718048),(1079,8264979067335235330075),(1081,1058473471284658290),(1082,1058472920723677298),(1083,123707943944256),(1084,436897547735801887),(1085,8855473062466563088465),(1086,1058466873409683663),(1087,6752183903911110189082),(1088,4665493988480187696822331388682271),(1089,563009333559517244),(1092,7084387473003217420304),(1094,72544183262030423676387342),(1095,842274297670189170),(1096,508942495779250208),(1097,8855419025868775497821),(1099,8855419001678512980000),(1100,563003285104222237),(1102,8597025012095827361942),(1103,8523219982912391184416),(1104,16644882646),(1105,120960977199218),(1106,6789108968389319205000),(1107,4612231007314720849945),(1108,16644751542),(1109,16644882614),(1110,72542633564358456723636254),(1111,481917598943272974),(1112,945838393240854617),(1113,9150296712871999447073),(1114,1013406134097330321),(1116,563013731606028348),(1117,136355885252793),(1118,508942495175229478),(1119,563013732343963701),(1121,70730204155713533350690847),(1122,96768164479022),(1123,562985691509096480),(1124,1044962122311065775),(1125,968361891486441614),(1126,1062978720179503218),(1127,3948013104425213583391),(1128,1062978720179241074),(1129,86322065391674),(1130,1053962166686457949),(1131,1040449725382910154),(1133,614074480144479855103802032160),(1134,8523382168583667310797),(1135,16644751484),(1136,136353267761230),(1137,117660630564928),(1138,117659959279646),(1139,69823841746828046554751146),(1140,12214829143),(1141,1040432131183337622),(1142,9150593984536427307062),(1144,2434136757675242939008448914014232),(1145,136354475982944),(1146,1008911880251736097),(1147,14315123807345938333762),(1148,98967590600828),(1149,136353804664890),(1150,136353804435486),(1151,123709622239385),(1152,136351656951838),(1153,103366643785774),(1154,136352327688256),(1156,126456052187152),(1157,120411020517526),(1158,118209849516213),(1160,932341340804694166),(1161,842273746773524594),(1162,136352328237120),(1163,136354475720800),(1165,118210050654367),(1167,120410952958111),(1168,1058472920119394418),(1169,517964540790104090),(1170,1085494517078286505),(1171,1044962120432017583),(1172,1040432130981970062),(1174,118761685950647),(1176,562985691509030944),(1177,101167351980146),(1178,70730204178244728043077658),(1179,14430150809),(1180,4612203982418153283610),(1181,579423646275164647812227350559),(1183,102816686727321),(1184,124259109585010),(1185,123159933321309),(1186,129206173802669),(1187,562985691307573277),(1189,8634062633025789968498),(1191,563013732679901276),(1192,73752592550288586625744955),(1193,102816753819802),(1194,563009333223710749),(1195,481917598876090382),(1197,96217938993297),(1198,102816283836477),(1199,55616786528941771532173456),(1201,69520134538887693346340978),(1202,1053944579131490446),(1203,103908211359776),(1204,97311141593120),(1205,65892065542198983366279192),(1206,9150639005139001606187),(1207,70730683825120790760251596),(1208,941311152100073542),(1209,120410080764018),(1210,126457663111246),(1211,34155069282441135797829663),(1212,292766415130460189),(1213,124259243876466),(1214,409872651033993247),(1215,1008911880251703329),(1216,118761685950623),(1217,126456723038272),(1218,70730204155715732508737618),(1219,1058466323049865370),(1220,7416487435123968778406),(1221,1080943079768596527),(1222,129207382008015),(1223,14765744330),(1224,846779546632380594),(1226,1035946125889749142),(1227,972895730905194646),(1228,1013428127551529110),(1229,118210788810902),(1230,1121520564580032626),(1231,124259512311922),(1232,563012083009585200),(1233,1013429223841546390),(1234,510089329237113153976527224864),(1236,134153036587122),(1240,4612194984014522097711),(1241,990912329042026610),(1242,1117016964818419826),(1243,9150602976892477169778),(1246,118761685475478),(1247,1116998273120706712),(1248,120410617782426),(1249,132501755133982),(1250,1053962167894270027),(1252,72544183262030423676157994),(1253,123314123386405014953541657),(1254,972895727750733974),(1255,1058442131310518414),(1256,1117016964482875506),(1257,71032952232058840738758770),(1258,842269349196734606),(1260,136355885293748),(1262,1035928531287408799),(1263,7600878300365559554063),(1265,842273747041992818),(1267,4611978784842451247129),(1269,118209782366374),(1270,986407080079573106),(1271,131953610088560),(1272,126456722808896),(1273,62266542601553249636319264),(1274,123707608785049),(1275,846779546565165170),(1276,6715263390866586460175),(1277,121510598287392),(1278,539798076791232858629538791456),(1279,8707921672962785812686),(1280,136349642842136),(1281,4612095881731566354463),(1282,127007620407462),(1283,1121520016703504534),(1284,8634067138824709456076),(1285,508960089509019662),(1286,292764215570325529),(1287,1117015867454496920),(1288,414381198463688735),(1289,842274297670320242),(1290,8264573726324194410528),(1291,134702725243050),(1292,1098993770350174322),(1293,8338770595064497520754),(1295,1040449725517127830),(1296,4612167956919938048026),(1297,1013413832088191132),(1298,8670816494190054449266),(1300,986376289995956366),(1301,6752310054179102490656),(1302,123616834470152191827386402),(1303,508966138500882511),(1304,3948040130970779901969),(1305,436899197539844125),(1306,1085494518957400233),(1307,544988886527975456),(1308,1017916332539568242),(1309,563003285842886688),(1310,1117015867454570701),(1311,1058466321506164850),(1313,563003285641101341),(1314,539798077787411095000730517536),(1315,544971293066526745),(1316,16375799922),(1317,4612194978517702271008),(1318,118761685926067),(1320,1121520566325100658),(1321,8117288054694580789388),(1324,4612194984015730270287),(1325,1058472919582457970),(1326,8855301933380122583070),(1327,126457662562382),(1328,1035946124346056878),(1330,562999985160208413),(1331,824246703410585742),(1332,8634085138375918829601),(1333,1044962122311327951),(1334,932333094467453073),(1336,309521583406471128460774604831),(1337,9150580471538589622386),(1338,128657223237738),(1339,292764765258981393),(1340,124259243843698),(1341,7932928700348474990728),(1344,510086307918688286936800813088),(1345,4169450602749730758703),(1346,8670987641972487307438),(1347,119303521927200),(1348,72543444887797788118876185),(1349,1040449725315407986),(1350,12550840477),(1351,118210050842790),(1352,981897974974750798),(1353,124259512279154),(1354,14161477815),(1355,1116992773347090489),(1357,118209849516146),(1358,932333094467485841),(1359,563003285842821152),(1360,70730425570698809547391072),(1361,117660630016064),(1362,8855364983772758269967),(1364,436899196600541213),(1365,977349845126225949),(1366,15167873138),(1367,8855419053355559501905),(1369,106115422871725),(1370,869297544366366874),(1371,554655170651310261786093281305),(1372,824254950418817166),(1374,1017932277471658098),(1375,4612167953620597465117),(1376,69517404051404735983771680),(1377,563013731270271005),(1378,1022385842474016842),(1379,123617277192009961460531234),(1380,977349845126438944),(1382,100616052662426),(1383,1085496717980852429),(1384,8855446079355061403737),(1385,8634067138824910782578),(1387,990912328974811250),(1388,136355548913776),(1389,4464621008333423632416),(1390,534850550051423518200377278608),(1391,846779546565058674),(1393,481935193277063238),(1394,563013731203112989),(1395,7933045805483725889684),(1396,508960090381090833),(1397,118207567044691),(1398,990895282853224588),(1399,118211594076231),(1400,123314123386405015691821122),(1402,131956831314032),(1403,972895731106177177),(1404,7969961796231957798986),(1405,43525498763053723174567952),(1406,1753203),(1407,118761684885575),(1408,118761685827735),(1409,14497276102),(1410,1085494518957662409),(1411,118761685508210),(1412,1121523315976626377),(1413,1121511768352768114),(1414,824258249557745814),(1415,972895730301067417),(1416,120960977617053),(1418,127008761258150),(1419,508960090113040416),(1420,101709188136992),(1421,136355885252797),(1422,846779546565034098),(1423,120960977658043),(1424,127008090284239),(1425,37783138157505163483897887),(1427,134154512687218),(1428,1058448728514576498),(1429,8855401009271242760281),(1430,127008090284233),(1431,136903627563122),(1433,124257364795506),(1434,1080969472007086127),(1435,481935193277063182),(1436,563003285104230429),(1437,7084234337974791905344),(1438,120960977658013),(1439,4612194984016132972623),(1441,102816619479190),(1442,136903627759817),(1443,100616455315570),(1444,508960090381475872),(1445,4612231017210728374301),(1446,119303521828896),(1448,136350045986846),(1454,7969961801733878521992),(1455,562982392370028573),(1456,563016481593065532),(1458,113808983597131),(1462,8080619744875437031456),(1463,819708464737247286),(1465,136353335009462),(1466,1013428126947156118),(1467,3579060207453001220110),(1468,292766414929133593),(1471,842256147808714784),(1472,36574175444396339576037408),(1473,15436529779),(1474,436896997979717657),(1476,16175120566),(1478,122105197422654854925770786),(1479,7933045790086737297440),(1480,1058448728716075162),(1483,102816485294234),(1485,136901412388918),(1486,71333006696401531641987104),(1487,56825306493165181198278796),(1488,120409074098346),(1489,1058449279075868826),(1490,4611978784841914384401),(1491,4612122903329330552849),(1492,129207314800791),(1493,563003285641371677),(1494,124807925784691),(1495,1085463728604979342),(1497,12214255646),(1501,8670987648019868508330),(1502,8670987648019868377263),(1505,1040428282691272873),(1508,481935743771074586),(1511,120410617757847),(1512,711654512695975969),(1513,66498484090637877469454481),(1514,486447590205251631),(1516,91812442529806),(1517,103916131229846),(1520,864795044317896860),(1523,1035948325248549047),(1526,74961665934849711506137249),(1528,4612194960923368357905),(1529,1040432681274695830),(1530,824245603696648223),(1531,7600923328665922953231),(1533,436884901674221593),(1535,770141927713792017),(1536,292766414593564689),(1537,111607611670570),(1538,1040455773166624934),(1539,981863890114289680),(1540,569495944012976034368622911520),(1541,8523413693780991590574),(1542,1080949679992610877),(1544,11031603344631304355874),(1545,4169256924873861890073),(1546,118208171557006),(1548,1044962121573064870),(1549,72543592795042589885022240),(1550,4169256927072885145629),(1552,100615985537057),(1553,8855495625550381531290),(1555,508942495175229454),(1556,72846340961464289745772680),(1560,12349530278),(1562,8855419025868774957083),(1563,95665095450673),(1564,8855365002463449587776),(1566,8855274878243026100282),(1567,1010196854678518973768973959200),(1568,9150296712868308394014),(1570,65893541281724880130670624),(1572,8855274911783164182555),(1573,114910240571529),(1574,119861130215514),(1575,7600923336362504347663),(1576,554644290319046350903282720827),(1581,3948040130970779901981),(1582,4612194984015260295197),(1583,74961333740315296645193758),(1586,391232578355881277534075486238),(1588,4612194984015663161404),(1591,1116998273120755879),(1593,1058472916629209118),(1595,102816753819818),(1599,7600567523956274872380),(1600,1013397337601654926),(1603,292764765259030545),(1604,9150566928848098377817),(1607,118208238706845),(1609,1053962723422486682),(1610,9187519004480523329721),(1614,4612194978517701885969),(1617,72544183234957690970783804),(1619,120410080772283),(1621,544988885588344857),(1622,8855491084563197567006),(1624,1884353),(1627,1053944579802652841),(1628,8855364983771751915550),(1632,129203220455454),(1636,8634098642579275219111),(1639,29319845736439718850330655),(1643,123707541356602),(1646,1058448729051619482),(1647,8043645193034236928064),(1648,4612231017210392829981),(1650,8043645193034236903457),(1652,100616052662429),(1656,70730646931632093518160014),(1661,101167351988383),(1664,100616052662414),(1665,824246703410593945),(1667,995364245246730300),(1670,131956832125040),(1671,1116991675178483832),(1672,932346290217803935),(1673,7600896270784342130720),(1674,486447589735653418),(1677,8265069192108837552161),(1678,968375087236792473),(1684,124806650757288),(1687,9150566931049000927325),(1688,8486367051903113371681),(1691,4612194978516896579613),(1693,990912328102273181),(1699,136899801776158),(1704,103366643867802),(1706,1040432681274720431),(1708,8523364137141049614495),(1709,1040437628540108969),(1710,126454440845342),(1711,126456052301854),(1712,1040418382992457758),(1713,8375664084311025746090),(1715,136351656935452),(1716,74958714018894321384357920),(1718,136349106462736),(1721,486447588594638895),(1723,3948017612972643278879),(1729,1035926881885814886),(1738,136355885293753),(1740,292766964819157017),(1741,355810761995763743),(1745,126458199769116),(1746,8486213926217247629345),(1748,14497276083),(1750,4612231007314721300512),(1751,8855139752660340957216),(1752,127005942538415),(1753,74960263545396510838874144),(1754,122408351372412926619615298),(1757,66498483964537087903039633),(1758,1080993118353318063),(1759,66196547657538609962229900),(1761,8043428996612623147089),(1762,37782510941182860168790047),(1767,23878683261842879380979743),(1771,126458870571104),(1774,6973711525362110013470),(1775,8855491110951476633678),(1778,14362787964),(1779,136354878177310),(1783,824246153520562329),(1785,100066162270238),(1787,136354073067610),(1788,4612194984015663063088),(1789,74962034874220488720056367),(1790,8855491099955487432747),(1791,16644489340),(1792,1022385842474016810),(1794,7600896314764337471503),(1796,128658296430698),(1797,102816619380797),(1799,136351925583930),(1800,136353804828750),(1801,136350045888542),(1803,8855301930079440609313),(1806,136355549462640),(1807,126456052252696),(1814,136354878406714),(1816,1116976278793887833),(1817,1116978477548707933),(1818,515045322516465976012992290956),(1819,927827291655610446),(1820,1080949679992873053),(1822,963853891463290969),(1823,126458468679770),(1824,15436791932),(1825,136354073329754),(1827,136355549724784),(1828,8855139800492855271457),(1830,118210050850999),(1831,1053944575707963435),(1832,8670987648569691291822),(1835,120408805474463),(1837,3947959048583220944913),(1838,282282671080404632232341659679),(1840,126458467917914),(1843,6862625694617493258272),(1846,74960263653486750186463264),(1847,1085468127255675049),(1852,864776896872423488),(1853,69521130730622216419066004),(1854,136355147202743),(1858,9150688566178265882809),(1863,1022428724232855659),(1869,56221765875503560011464736),(1870,702645114417717281),(1872,968370137823649937),(1875,6862891440529069260833),(1880,1013428124397068441),(1883,6862837375893064073265),(1885,136355146809450),(1886,70729023050632425472737306),(1889,136354878455872),(1892,131956831862896),(1893,126456722620471),(1894,126456723587136),(1896,1121514516997619865),(1898,8265123235304366096417),(1902,8634085138376321482785),(1904,4169446081556575019022),(1905,8043483061248158343201),(1917,3947959051882494025745)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2574519 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x224c0a788b109f9 0x211c00a87b30e06 0x204c1258e4682c7 0x38c040875b02c6) (w 0x2740f1814b0106 0x52e2fb877c813b 0x2d1a04ec09d0a71 0x2ac22d4163834a)) (q (w 0x224c72484fc8497 0xa3e0ad82868503 0x2bd229cc2b714ed 0x14e435f455f8db6) (w 0x2bd450f8691152a 0x543d9855f074e 0x14e604e86e113de 0x9e42e38b2f1b29))) (q (q (w 0x157e2208b071266 0x14e42208a1f1d92 0x37443f84548a73 0x1ecc17a87030e42) (w 0x2b4451d40dd802a 0x33a40af812f1026 0x15ee04e81e31006 0xadc2bd84550e05)) (q (w 0x1ecc2f789331092 0x1fc404e86e1002a 0x14e415544558a72 0xa0222ac4550efa) (w 0xc82140c81315a2 0x115622a80a90156 0x46a29cc5f10235 0x17dc2f887f1052e)))) (q (q (q (w 0x2a40b184208237 0x6942cc8b8e8af7 0x2a41f5857b15ea 0x204c097811b0efa) (w 0x11540ad815f0d66 0x57c40986b31512 0x274370812f02b6 0x46c3be8ce908aa)) (q (w 0x1b8405480dc8237 0x78c401811b013a 0x38742208a0681bb 0x2ac22ac77d0be2) (w 0x3743be82ab01ba 0x204c72485388557 0x46c06e877d0556 0x2643cc40dd813a))) (q (q (w 0x3bc705409981ba 0xadc1a480dd0f32 0x2643be8e4d09f2 0x3743cc891b025e) (w 0x2ad470b81408133 0x2b442f7827b0502 0x200c40980990fe2 0x1e64077809d03c6)) (q (w 0x18b4723409981ba 0x1264178409d8132 0x1154096816915b2 0x2ac05f891b010e) (w 0x3743cc80ef013a 0x18b470e40878132 0x126c23a4099853a 0x1bc02f806c813b))))) (q (q (q (q (w 0x171a003c41b000e 0x11042028a9b1d0a 0x18b4723862d04f2 0x1e6202fc0990efa) (w 0x2b7c3cc406f93ce 0x543d983130636 0x3763168ad88133 0xe5c5ba405f80be)) (q (w 0x4e5ae81710026 0x9e4515411b8142 0x1c9c00a87b30286 0x27c02f8813010e) (w 0x27c13c875a8503 0x212404c8c0c8557 0x26614080150f66 0x50c140c1e3112d))) (q (q (w 0x21c39380150f66 0x101423d805f1026 0xe5c5688140872f 0x543d981430132) (w 0x21c39381e31006 0xc8404cc05f1026 0xa0614088128643 0x11d204cc0991c39)) (q (w 0xefc25b43978142 0x132c25a84ff085e 0x212409e84870916 0x11ec23a80a10dc2) (w 0x21c39388031046 0x1104233805f1026 0x5021dfc1e30642 0x12841cb442f827a)))) (q (q (q (w 0x2641df842f0dc2 0x78c40183210882 0x17c40980870e4e 0x1603f80048133) (w 0x19aa190c07f06c5 0x1fc47b436380fe 0x10be03f866c877f 0x18e222ac07f0c95)) (q (w 0x1fc14444b780fe 0x37e03f80de8513 0x17fa29cc07f1b69 0x1fc163457b80fe) (w 0x167e03f89ca858f 0x2bc2247c07f091d 0x1fc0f945d780fe 0x178603f8c3e83e7))) (q (q (w 0x1412104c07f0411 0x233441e407f80fe 0x189a282c3a3074a 0x21242e684cb12ba) (w 0x17fe0748a4d0b8e 0x278a30cc4411655 0xd040e6863981d2 0x62c0c488650432)) (q (w 0x284c4b1825d032e 0x5415283a7056e 0x191e55a8c3484bb 0x9ec03d81e30132) (w 0x1172325c0870e4e 0x35c323465381ea 0x192c329827b0132 0x192e04387268c8f)))))) (q (q (q (q (q (w 0x10f45b646478c8e 0x50c0f587268ca7 0x204c3d9816f1c2e 0x191c02f828102df) (w 0x3b220f5c25b08f6 0x292212dc3df03ae 0x17c31b42818c1e 0x191c12d8b210502)) (q (w 0x126470e425b83d6 0xa060f186470ace 0x11142c185050965 0x13fc1fe848f0512) (w 0x119c41180b10cd2 0x30d404c45058996 0x141430c87270bfe 0x5043ee85fb1092))) (q (q (w 0x3b24316881302de 0x191c12d82811c3a 0x50604381e31006 0xb3432485310c99) (w 0x6cc11582c304ba 0xc4c09d834b0692 0xe9c3708727154a 0xa9405380af10ca)) (q (w 0x7ac12d8141053a 0x1cfc41186470f66 0x2a7c424414188ce 0x7ae14e825482df) (w 0x18206dc12101b5 0x2b42d74061853a 0x96e0908bf484ab 0x6a12ec13d1709)))) (q (q (q (w 0x2fc57e406b80d6 0xd2c17b82148503 0x1df474d876885ef 0x1e0c44c87728a0b) (w 0x2ba435545678dda 0x14a2d7c77d0ee6 0x3140ec45ff8be2 0x12fa323cb830c33)) (q (w 0x17b441d44bf887a 0x32606489bc8c93 0x195e215843d1309 0x85a1f4c9c507d1) (w 0xfb229ac5ab0a6a 0x2dfc3dc466b8a62 0xab4404466d802a 0x3a438488df18b6))) (q (q (w 0x210c3368913054e 0x213c335883b0a32 0x28e41a68b350c56 0x543dc8277056e) (w 0x1b8a335c79f03ae 0x284c0cb8219039a 0x75c01d866b111e 0x29c373466b8f3e)) (q (w 0xadc16688df111e 0x18b459a884f069a 0x1ee433588190c62 0x2b7a335c79f002a) (w 0xb4c16e88f903fa 0xc3738639127e 0x543dc81210276 0x19b633583a683fb))))) (q (q (q (q (w 0x2a3a33cc0ef054d 0xa4447c88df0376 0x28c33c468b83ca 0x541af868b137e) (w 0xd7e4db851b04ee 0x9dc33681db11cd 0xd7c39689b70a36 0x2dfc475435f8f3e)) (q (w 0x146c13b80150f72 0x6ec5bf89128d17 0x1a2c0f2829111f2 0xadc00a87b906be) (w 0x199a0f2c79f136e 0x18e418980f501ae 0xe9c0f0830b1722 0x1e7c13b80150cd6))) (q (q (w 0x19e20f2c1e5056e 0x7941afc72d0152 0xbd433641e58f3e 0x19ae13b89908ccf) (w 0x9dc15782d70dc5 0x259c18542d78cce 0xb5416f88f903b6 0xbd416b82b703ca)) (q (w 0x199c00a87b904ee 0x79433c872c83cb 0x7960f2872d0152 0x7960f281fd06bd) (w 0x7f62ab83630d11 0xe9a13bc59f1475 0x64c39342d792b6 0x1e140a187108327)))) (q (q (q (w 0x1cb40a187b885bf 0x199e20084bc86bf 0x2ac084466d8076 0x19e661483a68213) (w 0x2c5c141838d0111 0x2fca044c34b069a 0xb1c517468b9066 0xb1e11d82390aae)) (q (w 0x16ac2d481f70111 0xddc00082c70696 0x1154265866f0d0e 0x2cdc33484ff077e) (w 0x1004245848707ce 0xd2c0fa86288003 0x7d62aa8ac7030e 0x1e120fbcb8d0c89))) (q (q (w 0x14a163c7a701c2 0x4f600a813d0d2a 0xdde13985db0b8d 0x189209ec62f0279) (w 0x542ff43bf8b9a 0xa5414585c688ab 0x5450080528517 0x1b6209ec13d0c5e)) (q (w 0x17943ce4295809e 0x2d8426880d0890f 0x18a631a81548c4b 0xb9c53d413d827a) (w 0xe52173c13d001e 0x845768b9f0192 0xb8c050808b032a 0xb9c097813d06b2))))))) (q (q (q (q (q (q (w 0x2e2064c2e703d2 0x20414d85df0a5a 0x12843a08aed022a 0x4402c805d00c6) (w 0x2540508a7b019e 0x4bc09e819505c6 0x7a4064825105ce 0x754029405d85ce)) (q (w 0x4dc0684063802a 0x176031805d0c52 0x18e1d082cb1641 0x3260c580a112bd) (w 0x14c31785eb0d81 0x17631a805d002a 0x2f20eac5eb00a5 0x18bc2f180bd8882))) (q (q (w 0x174052863b10aa 0x1641ac41e9827a 0x2f406580c90532 0x232c0f482e300ea) (w 0x1740528855025e 0x1ae202cc455027a 0x514378405d980e 0xe9a03ace9d0d5e)) (q (w 0x34c440740c992ca 0x4f616f878e8197 0x89411381c10a5d 0x7a61af8818828b) (w 0x13941cc80110db9 0x46414687ce844b 0x22c21f8ae7044a 0xeac47a897f025e)))) (q (q (q (w 0x16447a80eb00b2 0x4c424d8396844b 0x2c42128c43f00b2 0x89421f825109c2) (w 0x1c1a112c12f123e 0x12842f28905029e 0x164060808315ee 0x184c29e85ca84a3)) (q (w 0xa3422f8052851b 0xfc128842108f2 0x304052814d025e 0x94602c80830102) (w 0x4aa14dc11d0f61 0x304052812f04a2 0x294422425180b2 0x11e414689168597))) (q (q (w 0x179404180810842 0xfc57b84a1102e 0x4bc04182510596 0x16406080a5029a) (w 0x16422f80c0814b 0x4bc0528d0300a6 0xfca052c0590182 0x323c05242518b22)) (q (w 0x1d402740a5825e 0xa5c0978eb100b2 0x4bc7584297814a 0x4bc05589cc8597) (w 0x1e14490844c85bf 0x51c04180810842 0xd1c4d1817501a2 0x13c02c80b90c62))))) (q (q (q (q (w 0xb7c05588b5074e 0x18943dc41758596 0x3440a387a70f6e 0x4bc02c8c8f02e6) (w 0x1edc67087b885c7 0xb8a173c7850de2 0x13c16f81750932 0x5d609784310596)) (q (w 0x107c1a3898107fd 0xa5c052822502ea 0x1bbc09a8710814b 0x5cc21180530176) (w 0x89402c80030d8e 0xd1c49640bb814a 0x1f3a0bac41f07fe 0x171c049807b0bba))) (q (q (w 0xd1c219847500fa 0x16409780b907fe 0x17c405d841f044a 0x312a049c17500a6) (w 0x4bc0508b5d02e2 0x2ee09c81110936 0x24e05280590126 0x5c61e883d514a5)) (q (w 0x4bc0b8892d05f1 0x20c02c897f11ea 0x11b405280930722 0x8944b88ed482eb) (w 0x16404983711a36 0x9a415a4297814a 0xa5c76e89ff0a7a 0xcd419483d507a6)))) (q (q (q (w 0x4bc053817508ea 0x24c11288f512fe 0xe441c180a500b2 0x12842f5818282eb) (w 0x25fa134c05912fe 0x29404980590142 0x109c0418170852f 0x60c14b84750c56)) (q (w 0x23d44bf812f03aa 0x5d402982690722 0x5c6052809300b2 0x1644bf84a10c6d) (w 0x25fc24a83ab001a 0x5d6052809300b2 0x5c40ba80a108ed 0x164052809312fe))) (q (q (w 0x144053863a8127 0x171a028c5f50bda 0x32a0b8c4330bb2 0x16441948b2100a2) (w 0x1644bf83ab0826 0x2ea028c093014a 0x24c05280590836 0xb3c4cc405180a2)) (q (w 0x2ee28684e70127 0x4e41d581110936 0x1b1a0bac059025e 0x83427382698e96) (w 0x164097850d0126 0xe9a049c0a500a2 0x179c0c142978082 0x29404982b58196)))))) (q (q (q (q (q (w 0x16415a409380b2 0x294049849b056b 0x62c0c483388127 0x70c5768041037e) (w 0x6fe1b284e90046 0x18c40df83470175 0x5d4049897f0262 0x1440528059025e)) (q (w 0x2ee45987b68127 0x2bb40bacb1b1491 0x12441a380230842 0x24c11280b90a1a) (w 0x4e4098812f00a2 0x179402c80a512fe 0x70e05280590176 0x143215ac0a50569))) (q (q (w 0x17f405c82b50936 0x89409780930386 0x20c6dd409380a2 0x22c49b847505f2) (w 0x17b422041c38142 0x32c25080a108ea 0x164049862d12fe 0x23ac2ff4093814a)) (q (w 0xa4407f806d0096 0x33c0418085022a 0x24c028812f08ea 0x29402c808b0142) (w 0x12842f2818280db 0xf2c1c980b900da 0x16427382f90046 0x24c49b80a5044a)))) (q (q (q (w 0x33e24f83ce80db 0x35cc1d3839b03a9 0xeec1d283dd0b06 0x346c76a85a71dba) (w 0x156409e81830bca 0x70c08b849b0942 0x33c17c806d0046 0x2941128059025e)) (q (w 0x24c49b80a100a2 0x126c009406d8116 0x164097806d0756 0x832009c0a1014a) (w 0x2cb4068850d026a 0x4c47a86c70936 0x1440528059025e 0x9a410640138126))) (q (q (w 0x4bc2868b2d0ba6 0x24c02880a500b2 0xb840ce821280db 0x166a07fc0a7019f) (w 0x44c1dd83dd0416 0x18c40df8aed0bca 0xd1c05d84ad0046 0x4c409c862d00da)) (q (w 0x144049801312fe 0x1640978225014a 0x25419881148027 0x84199802480a3) (w 0x23d44bf8013025e 0xe52012c0590756 0x6540078a7b0382 0x2840458051022e))))) (q (q (q (q (w 0x25fc009812f01d2 0x9402c83ab11ea 0x654137808e80a3 0x22c1e7800f05f2) (w 0xca436e80e90142 0xeac01280510046 0x164097897f11ea 0x44273400f8026)) (q (w 0x1e428680cd011a 0x11d41ff8083010a 0x16409780a1126e 0x96007849b0026) (w 0x126c012811b0221 0x960078059025e 0x10d41ff8d070a19 0x752028c4750882))) (q (q (w 0xc341898051015a 0x2ec00980e91b52 0x4e4100812f0c5a 0x9402780590262) (w 0x17942e34051801e 0x1dc54689d900f2 0x3a402883470a26 0x4c431680bb0026)) (q (w 0x1640128139001e 0x3e09780131236 0x1c02009c15b191d 0x3b74534814f0896) (w 0x9609784f50f62 0x3c012801514e9 0x1463178eba804b 0x14202cc1bd074d)))) (q (q (q (w 0x28450f4051802a 0x10fc055847480db 0x2362f885bc80ef 0xe9a047c243074d) (w 0x76c1d340939566 0x29627883a6812b 0x2022066c515074d 0xc5c1a54111918e)) (q (w 0x7dc2278362822b 0xd3405984fd0cd2 0x19042f040b396f2 0xd2c115822f16f2) (w 0xccc18f411b8636 0x1a41d34131834e 0x4e618d889e80d3 0x208c08d414f9006))) (q (q (w 0x56e58b87990e7e 0x6760908dc50039 0x204a07dc0fb074d 0x2afc37641a78272) (w 0x6fe43787f8837b 0x7063c685211ccd 0x333a0e1cb6f0969 0x8620eac80111aa)) (q (w 0x333a0bfc17f02fa 0x1e744038707099a 0x76e00d85e911e6 0x1e3a100c14517e5) (w 0x2c8c42741c18382 0x8962fb8772841b 0x90e1a6823d0d71 0x79c134c27911d5)))))))) (q (q (q (q (q (q (q (w 0x1bb469b877c84df 0xbc5bb42b58eda 0x297449842cb8806 0x17dc16586aa859f) (w 0x85a165c5f70eda 0x82216fc219073a 0x1e7438382e3899a 0x20ac3a18807102e)) (q (w 0x48447a85e5120a 0x1a2c100431f81b6 0x2c646d84201834a 0xce610881b9066b) (w 0x24543c186070f01 0x250c0b98339122e 0xce6030812111ea 0x207c38082e31021))) (q (q (w 0x36c49d8107035a 0xdcc09088f502fe 0x7dc1a54107874e 0xadc13f84d906c6) (w 0x28dc26a83190972 0x1dc437c80f70412 0x1fe43c687a7100e 0xec0bf81070ff6)) (q (w 0x76c0308339074e 0x36c09088f507be 0x101c42740db863e 0x201c07bc8170f3a) (w 0x26d2083c5e5120a 0x76e28c845b00fa 0x23ec0d2827913d5 0x7de03080e104e2)))) (q (q (q (w 0x36c426581db1d79 0x1e3c47d8e0f0f3e 0x2c540ed838085c7 0x14640d28db11096) (w 0x245c26581aa863f 0x24543c08dff0636 0xd662a188408673 0xfa411081e715dd)) (q (w 0xd3446382290cae 0x79e15b83df0242 0x2ebc35e805d1aed 0x6c0f3802b005e) (w 0x36c418f83590bd2 0xb8c19c81a50372 0x41c1ef821103ee 0x2f4c194402f80c2))) (q (q (w 0xe945188af90d5a 0xc4c053845b0f2e 0x132c0d58a450172 0x9c43f2879d11f6) (w 0x35c0df82c701c2 0x29c522405d87be 0x23ec707879f08b6 0x1eda05cc78f0f3a)) (q (w 0xb3405941e7841a 0x2c8c4178e310dce 0x229c3dc40b3946e 0x26c05380b30da2) (w 0x17a400d845b03b6 0xb3414a409b83ce 0x206422d88c7014e 0x26c3d488f3102e))))) (q (q (q (q (w 0x1e5a04dc0b90672 0x29c2059c78f1442 0x20443d8884111aa 0x26c40a80b31cba) (w 0xe9c01d805d02fe 0xf7c0908061005e 0x60a017c10701b6 0xbc007801b0bd2)) (q (w 0xc6c19a402f8242 0x26e404878d00bb 0x2ce0538cab0dad 0x8ac51b85030e71) (w 0x20040e98215045e 0xe9c01d80b308b6 0x6ac26984d70136 0x390c6fb88090636))) (q (q (w 0x3b543d388070f1a 0x484083802f0ff2 0xadc135402f8c62 0x9ba04dc8c71406) (w 0x6946d88221063e 0x291c36b40b3849e 0x3dc48240b9900e 0x205a06dc6310bca)) (q (w 0x28ea07bc47b0a02 0x41e318878f0a42 0x76e3f18a910355 0x1f840ed86310fa5) (w 0x1e243d187e30636 0x156c43941e7805e 0x9e44a082f906f6 0x1e3a0fbc519159e)))) (q (q (q (w 0x83623d8a3b0c62 0x93e0f3879f1642 0x93c083c1070f3d 0x36c33a81e6849f) (w 0x6e404d88de84d7 0x17a4420426f8422 0x74c41b88de84e3 0x9bc1d382710d3e)) (q (w 0x7dc127826b0036 0x1e7a127c0db03ce 0x10ac036420d841a 0x235c50783a312fa) (w 0x2062036cb2112de 0xca41608501118e 0x11ec03683f90822 0x9ae3188b210b2a))) (q (q (w 0x1ee43d485a500d9 0x1654106826b0c62 0x93c0f380db1642 0x79e6e2881681b7) (w 0x79c20688ed06c1 0x36b43d441e791d2 0x18c40f387b90f6e 0x36c083824f0036)) (q (w 0x49433a8e4281b7 0xbe06d802f0fa2 0x1dc415f81110f19 0x36c3d38807005e) (w 0x36e0078622805f 0x18c4083c00f11e5 0x6c34f802f0286 0x802017c02f001e)))))) (q (q (q (q (q (w 0x4e44274111815a 0x17940f3c847024b 0x836350802f090e 0x8f611e840b0c11) (w 0x10428f85771251 0x205a127c46308ae 0x6a135c47b1ad2 0x11ec240826f9642)) (q (w 0xf84207851e84e3 0x188c590837f0956 0xdfc42d42958bca 0x17c43b842bf9642) (w 0xb3604f88ea858f 0x18a106c0db0419 0x83448240638056 0x2660698098841b))) (q (q (w 0x88a069c20d005e 0x2fcc47581c90b82 0x236a111c1a50f3a 0x2e041d38223014e) (w 0x1e743c788fb0802 0x2242d542238f12 0x175c2fc40898802 0xc5c18a8089145a)) (q (w 0x13fc28084c9113e 0xb8e200829d0a62 0x205a100c201074d 0x20ac3a187e105c6) (w 0x17a412a801a863f 0x2af2111c223063e 0x2b8a18fc5190882 0xc7c42088cf15fe)))) (q (q (q (w 0x22a448b850108f6 0x238448b84011c1e 0xd2416d842e866b 0x132430084890c12) (w 0x1cbc27f8501098e 0x100419a85eb0eea 0x88c48b88e11c1e 0xb6e28c84568447)) (q (w 0x9a219acc89162d 0x2e041d38335014e 0x1fe47218df7155e 0x88e11187d1100e) (w 0x88a134c2db074d 0x88e069820d005e 0xe942b5850f08ad 0x1e7c089879705b7))) (q (q (w 0x834111802f01a6 0x21740538b74866b 0x8d431e834d06e2 0xe940698335074e) (w 0x83411181130f2e 0x170404e82f2866b 0x1a2c47581c9196e 0x23ea04ec1a517e6)) (q (w 0x2b404e41c9866a 0xbc04d88df013b 0x72410682230226 0x24c47278214866b) (w 0xcd41d382350076 0x834111811301a6 0xc6c3f141c98392 0xce63c48335913e))))) (q (q (q (q (w 0x2720e4c0d30392 0x16241d3409d8226 0x1e344008e43013a 0xbc06981c90fa2) (w 0x27610682230226 0x384069c5ad0f01 0x35dc2688dfe8393 0x7242f580550dda)) (q (w 0x3aec6fb88e11c1e 0x8341118113013a 0x72633a88fa813b 0x12ea004c0091121) (w 0x6a111c4090aa6 0xd7e2f483598cea 0x4921b0c6751c8d 0xbc1b081c906be))) (q (q (w 0x152a092c09d041a 0x17ac30841c98082 0x245c23d8e1d04d6 0xfe45c080f684d7) (w 0x9ac0e483a700da 0x2c845b98e1d122e 0x37fa036cdf71152 0x1b447f82c1118e)) (q (w 0x2dcc590869b0a32 0x83401788a91c1e 0x2cea036c125013a 0x116c3d48b17014e) (w 0x17a43d8801b0226 0x1e9c14e81b91cba 0x8343d189150f0a 0xbc03687b30f6e)))) (q (q (q (w 0xcfc3ac83f4813b 0x14643d881ad0056 0x2c841bf84ab08f6 0x8342c681b9053a) (w 0x1b43db87850f4e 0x1b448a809d005e 0x1b400788fa80db 0x3c08988f2813b)) (q (w 0xe9a092c14301ef 0x213c2c28d7305b6 0x17a47238841074a 0x9ae007801b1c22) (w 0x9aa16dc1a512c9 0x834017809d024a 0x1b40078e4300da 0x49600788a8813b))) (q (q (w 0x1b4007809d1151 0x50c10680f6813b 0x10416d40f780da 0x41e0a1810684d7) (w 0x3b841d3414380da 0x2104003826b0056 0x17a40b388fb0176 0x4fc007801b025e)) (q (w 0xc0a1805f01ee 0xbc036809d041a 0x1b400788a90242 0x1b4007801b0d3e) (w 0x100c21f84bc800f 0x19ec6b688170c0a 0xbe00385e50c46 0x1b66d88551109d))))))) (q (q (q (q (q (q (w 0x2761fd84d709fd 0x190407bc59f0bc1 0x3209fc09d0586 0x5b401086211b7e) (w 0x95c13e8d0f001b 0x12c09f86e504ce 0x8bc115884f118e 0x1d0c415829d05ee)) (q (w 0x36438380d7074e 0x1794036867b0242 0x50e09f82668043 0xbec117822b04c6) (w 0x213c18d8931118e 0x20ac33d829d0042 0x179403683a70e86 0x205c03683a70076))) (q (q (w 0x1c2f2867b0f3a 0x1744274021805e 0x18dc01086a0805f 0x17622b83a68043) (w 0x381411a82450709 0x1a036c4010242 0x142c45480210fd6 0x83631b8021000e)) (q (w 0x125a044c1150111 0x4564c684c50732 0xecc590868d11ad 0x83400388170c46) (w 0xcec00d42458bca 0xecc262839304c7 0x169c4c342c3931a 0x1c10682450886)))) (q (q (q (w 0x916050890a841b 0x163217bc20d1209 0x1edc00382f70a16 0x86c00d433f841a) (w 0x1ea461c800710ea 0x86e17b820d067e 0xecc20b81150f71 0x1ea416187b6822b)) (q (w 0x83610680070436 0x79a10dc173113d 0x79e106879d0c62 0x5cc5878a47009d) (w 0x129c27086eb06fa 0x8340f3898f000e 0xd1c151404f800e 0x1c106804f0762))) (q (q (w 0x1db2027c6a10c46 0x13c22841e78bee 0x836482804f800e 0x1edc00388750b19) (w 0x41c027c20d009e 0xdec20c83f0820f 0x8341cc898e841b 0xb0e06d804e841b)) (q (w 0x34417bc4e10a91 0x1c0278135020e 0x3c2c641078586 0x13e02781070f6e) (w 0x28ba083c4710b31 0x82209ac5230a4a 0x82161c0d909b6 0x188a010c90501b6))))) (q (q (q (q (w 0xcfe3508007079a 0x100c25e40218042 0xd1e3f086c30c0a 0x14e431384490641) (w 0xff41fd864d0cca 0x2cc1d3803b097a 0x10f4427831b068e 0x1e7441585310036)) (q (w 0xc863f0829d102e 0x1e7406c83190321 0xbe017879c81b3 0x2b4c17c802307b9) (w 0xe8c2d8855b0732 0x2f542b883f90b06 0x59c383822916ee 0xec32a80d9042a))) (q (q (w 0x1e7401783a712da 0x119c3f08841102e 0x4840c1850f0642 0x646003804f0042) (w 0x13dc2eb836303e9 0x12c31041f588fa 0x19040b6827d0352 0x7d408d85e10dca)) (q (w 0x2ddc04e83f907fa 0x854383822b045e 0x195401d816701b2 0x213c01783a712da) (w 0x1e743a1882b0242 0x64451a84670fc2 0x60c00380210642 0xbe02788170242)))) (q (q (q (w 0x18da06cc43d1621 0xb0c383402f805e 0x46e3ce87431056 0x110c13c82cd0481) (w 0x105a0c8cdb1196e 0xe642a441a99806 0x213c08d81a90587 0x6444b6850f1082)) (q (w 0x2a4c31b804f000e 0x60c0108007005e 0x1e02017c8170242 0x37fa08dc02f00c2) (w 0x64620087071672 0x22a40c8863f01b1 0x46c42387e1102e 0x4840c18021000e))) (q (q (w 0x35c14f411b805e 0x2c8442789fb097e 0xbc08d87811152 0x4840c1879d102e) (w 0xe9a017c0070042 0xac702811b85b6 0x1e24090843d097a 0x64601082548307)) (q (w 0x1632059c0b3074d 0x6a601781918322 0x22a2166c5eb01a9 0x8400382cd0352) (w 0x22a2010c1a9005e 0x1564329402f859a 0x840c887b68353 0x309a010c021122a)))))) (q (q (q (q (q (w 0x115c1d3896d0076 0x179433d8631108e 0x145c3f141918a3e 0x13c0c88020859b) (w 0x18c40104191920a 0x137c37584a285b7 0x22ec158432189ba 0x2b413c80bd055a)) (q (w 0xab61908ad3097e 0x23ec723813911bd 0x13c16d82ad0563 0xd1e00381910042) (w 0xd1c3db82ad0b19 0x8402780070322 0x48417b8002855b 0xab401080070322))) (q (q (w 0xac2156c33f0323 0x1c0c882db079a 0x74c7008a928323 0x6e43d982b18f72) (w 0xb6c0c887850f62 0x64600382ad009e 0xab40c882f704b5 0x1a840c8c021000e)) (q (w 0x12fc06b80d284b7 0x22a4707802f0642 0x1c12d81910042 0x1852003c191122a) (w 0x11bc56b40218082 0x34e06a88a88083 0x10659083210081 0x1e0c88125000d)))) (q (q (q (w 0x9b458641258bfa 0x273c55c81948323 0x9b6003831c84b7 0x26ca156c43d1329) (w 0x2c5c5a4847b098a 0x8e411d818085b7 0x231c501893104fe 0x205a11cc8470303)) (q (w 0x201c18d85a10c62 0x20ac09282390f3a 0x1e7440388ab053a 0x375a11cc00704da) (w 0x18c4730831b0fae 0x206c0c042f79c5a 0x1ffc14e83c50bce 0x8e471682f70bce))) (q (q (w 0x22ac003812504da 0x1c7164239800e 0x228406b846485ef 0xc7611c8125000e) (w 0x9fc0d981ed0285 0xd2417e82fb1262 0xa743a1882b0636 0x21f426780bc8367)) (q (w 0x1f8453c851b067a 0x6ce21e831b0366 0x146c2e6811f07dd 0xbec13084e30b8e) (w 0x6cc40b811f887a 0x47c40741b38636 0x6cc18d85e707da 0x1c17b831d1142))))) (q (q (q (q (w 0x22ac11c826d024a 0x2bac51d411f800e 0x652092c4cb096a 0x2c8c3b841b38516) (w 0xca44cb82f883db 0x2a7c5b28a108473 0x3b0a0f8c1f10996 0x228208fc007023e)) (q (w 0x47c003826d801e 0x200a08fc62b000f 0x17c43b9416f82de 0xc762f8867285ef) (w 0xe427f84b700fd 0x62458001006a 0x100442484070f31 0x1fe19c87dc806b))) (q (q (w 0x206201acaaf006a 0xc863c781a7834e 0x1e7a11dc23b0699 0xcfe3c68339953e) (w 0x11ec00080ff0dcd 0x26c41787450a02 0x623385310bf6 0x8d449887450111)) (q (w 0x14c42fd8001074e 0x409c88088003 0x1fc57e833f02de 0x1e0a000c321006a) (w 0x2a7c16340358be2 0x417b831d006a 0x1e22000c11f000e 0x36643694035987a)))) (q (q (q (w 0x4e6591884880ff 0xd409c84010669 0x30dc498416f955e 0x1d14171409b8136) (w 0x4e404d87e3105e 0x26e00385fb0672 0x26c3c6814f1011 0x47c000832102de)) (q (w 0x100414f88488137 0x38414f413981c2 0x2abc01a81390fc6 0xaec11d40e18ce6) (w 0x93457f83e28273 0x140423d831f138a 0x1f8c54f8de5153e 0x172a0a7c0e1153e))) (q (q (w 0x146422d807d0882 0x3664331848e82df 0x135c26988790636 0x5bc400858509fe) (w 0x200c3fd80070bf6 0x31343b884670f1a 0x4070814f1012 0x1dca000c09b023e)) (q (w 0x1e3c0df8819053e 0x2432000c09b0002 0x2b4210409b85aa 0x53e2f6879481c3) (w 0x19242658b4915e9 0x6fe08f800114be 0x40df85ed0ffd 0x1e64525879e837f))))))))) (q (q (q (q (q (q (q (q (w 0x3714720423b8f12 0x411d80e10036 0x14d211dc1bf023e 0x38471f424d846a) (w 0x6fe00081bf0476 0x204c2f681811031 0x203c3c7829d023e 0x6fc3fc880b0002)) (q (w 0x6fc0008b82837f 0xaa4591836c8477 0x6fc000823b036a 0x6fe00081bf09da) (w 0x13fc11dc3a30981 0x4441d3429f87ca 0x1e7c14f802b1c0a 0x47c01a87890242))) (q (q (w 0x26c41d3429f837e 0xa7e14f8afc8577 0x3ea0c1c8750305 0x1b63c4851900da) (w 0x2592163c4430ccd 0x1e240d282c70056 0x1e6401a818300da 0x1e5c3cf82bb023e)) (q (w 0xd414f818300da 0x1b60df811f0f32 0x31240c1c2090e05 0xa7e0e783a68413) (w 0x151c0f184010976 0x10040f142bb800e 0x41c01584bc858f 0x4460d289270222)))) (q (q (q (w 0xe9c01d843f0ccd 0xaec16381e30222 0x822088c1bf023e 0x1cfc09084c50732) (w 0x38e40c142099046 0x208c39f81211892 0xaee08385448307 0x1f72088c11115f9)) (q (w 0x47c08882c7866a 0xec08d411180da 0x18ac0f186670056 0xb8e0038875087a) (w 0x73e0e78381124d 0x38d2104c63f0411 0x7d40ad86e102da 0x8c5bb83f907fa))) (q (q (w 0x85435f8229045e 0x21246fe81830caa 0xec090873f1046 0x2dda0adc3bd074e) (w 0x2b4c17c815b0802 0x73c1d3803b0412 0x1c31587eb0036 0x6fc036811105c6)) (q (w 0x13145a481e282b7 0x60c2218a088307 0x1fac315815b06ca 0x4460df8111000e) (w 0x1b4088862b058d 0x2f9c0df406d800e 0x1b43f6811180da 0x17cc070801a82b7))))) (q (q (q (q (w 0x14020e7c7950307 0xe601c80df0bae 0x175c516827f05f5 0x135c01c85010692) (w 0xc6c01ccb490696 0x206c39d8b771c82 0x6c68685f30802 0x18ac03681cf0222)) (q (w 0x1f6206fc00702b6 0x1b40ad80df0306 0x1e3c08f81a680db 0x37e036820700da) (w 0x4463c7862b034d 0x44440780b501c2 0x1b6003806d01be 0x2f3a06fc51d0c8d))) (q (q (w 0xac5d682270aee 0x147c333847508e6 0x1db4087877d087e 0x159c1cc8b3c8223) (w 0x145c1d381111612 0x1d9c3c1877d0ce6 0x1c036811f037e 0x6fc06f8afd0be2)) (q (w 0x1ec4e040df80da 0x27b459385d90946 0x56e5a68111887a 0xf5c0884035806a) (w 0xefc593411183c6 0x60e18d843d13da 0x377c0c184a100fd 0xd408887e30636)))) (q (q (q (w 0x35406285190c56 0x1c06f806d037e 0x1cbc3ba8038806b 0x1d9c3be87830636) (w 0x1db4339801b16ee 0xd400d811f0bee 0x3540ec403580da 0x1fe00a86a08073)) (q (w 0x44657285b714c9 0x1ad4200815709fd 0x1842f588e11c3a 0x1863178635002a) (w 0x19ca0d3c4cb1bfd 0x543b982d10c66 0x70a030c63500c2 0x3ac4a541c38856))) (q (q (w 0x21d420088991ace 0x544548e1d1bfe 0x18d403081550c66 0x18bc00a88e10be2) (w 0x1fe317807e839f 0x5403081cf01a6 0x124c1e040618c5e 0x2bf20e7c5311642)) (q (w 0x82608781f59642 0x89e03080150be2 0x11ec00a81a709f9 0x18d435a41a79642) (w 0xb1e00a88a884ff 0x6a6590847b0351 0x18416380410d6a 0x69c6fb4227844e)))))) (q (q (q (q (q (w 0x89c163827f002a 0x2062030c62f00c2 0x2b2459041a798a2 0x9fe00783b4844f) (w 0x5403082d180a6 0xb8e00a82d080c3 0x22aa012c0251021 0x18600a80610c5e)) (q (w 0xde41948b010471 0x327441d423985f2 0xeb41e88ad685ef 0x4d400c42fb91ba) (w 0x11f42008b4906ea 0x6616d801b08fe 0xc7631780610d29 0x2eca18fca4b0ee1))) (q (q (w 0x1860308015063a 0xc7623d8b2110c1 0x6c190cb45039d 0x161426d8954866b) (w 0xc7618e84848673 0xe9a0cfc19f074d 0x7841d341dd83ba 0x126108804883c3)) (q (w 0xe9a022c2110089 0x9241d342218442 0x6960d283a68493 0xe9a01ec03d074d) (w 0x844025421f843e 0x10e02183a68097 0xe9a0d0c1a1074d 0x15f41d34247848e)))) (q (q (q (w 0xd1e1088962867f 0x302a1afc925074d 0x2f0c1d343618422 0xdce5de83a686c7) (w 0xe9a1baccb7074d 0x34441d343799222 0xe1645a83a68707 0xe9a0bcc179074d)) (q (w 0x23241d343919992 0xe566ac83a68727 0xe9a1cecd63074d 0x27541d3423f847e) (w 0xec61088a608743 0x39421dec21113b9 0x39bc1d343bf8422 0xf1666e83a68783))) (q (q (w 0x1a7200fc01f074d 0x84414943cb8422 0xf3e27d83a68527 0xe9a143c287074d) (w 0x2e441d343d19746 0xa9615283a687a7 0xe9a1dcc2110771 0x8141d343d59d42)) (q (w 0xf766aa83a6840b 0xe9a1f0c597074d 0x2c1d3435786ae 0xf8e2ea83a68017) (w 0xe9a0e2c1c5074d 0x2ebc1d343e98b16 0xfc659483a687df 0xe9a1cdc39b074d))))) (q (q (q (q (w 0x84454243f39b7a 0xffe47383a687eb 0xe9a203c6d5074d 0x20e41d341fb83f6) (w 0xbc610882f08813 0xe9a014c2110051 0x2fc1d342b38566 0xa0614083a6817f)) (q (w 0xe9a206c2111061 0x5741d3440f8b02 0x63e0c783a682bb 0xfaa098c131074d) (w 0x15d41d343eb8422 0x58e0b183a68823 0xe9a147c28f074d 0x356c1d34145828a))) (q (q (w 0x106634583a68827 0xe9a108c2111049 0x13ac1d3425b84b6 0x7260e483a68837) (w 0xe9a127c24f074d 0x9ac1d340218042 0xe9e007801a84d7 0x1fe220fc12f00b1)) (q (w 0x9ba0d3c817034e 0x2c5a137c47b0906 0x18431b40198032 0x109e055845c8847) (w 0xa1a215c44b0299 0x1cb2143c0c101c6 0xe9a218c7270a2e 0x38c14744338bde)))) (q (q (q (w 0x7ac02786948893 0xb5c060404f80c2 0x2eec52d444b829a 0x113e0dd8194889b) (w 0x1e143c780df0e21 0x14dc239445580c2 0x117e078837888af 0x4f6030813d08a9)) (q (w 0x1e22122c4a10489 0x18445644639506 0x11b62c1838a88cb 0xed221dc43b14a1) (w 0xcfc17c446f881a 0x1d3c11f843b0a52 0x13c237823f8a32 0xcfe0f585f1053a))) (q (q (w 0x1843c280350f1d 0x1e9c43a88e288df 0x1ea43dc8c39153e 0x17c443a83b488e3) (w 0x184238800103d6 0x15a46b0833f053a 0xed2000c1eb0be2 0x42f881eb0496)) (q (w 0xbe2000c04f0c5a 0x8fc19fc43b07ea 0x21fac5190e9e 0x6027862b04fe) (w 0x54a027c2cf0e59 0x54e01e812f0856 0xe2a167c62d000d 0x21321c5c585064a))))))) (q (q (q (q (q (q (w 0x10ae3d986af0816 0x2832177c2ef0d59 0xdbc36782971d6e 0x2c841bf84a10926) (w 0x1e64030878508de 0xaa42fb801b1c1e 0x10c190436f853a 0x1bbc07384be8877)) (q (w 0x31a426284db0f1a 0x4c17744719692 0x10ec3c4847102e6 0x17c43c7836f0e22) (w 0x1e7c2c280610f0a 0x383c00087970f32 0xa7415485f70036 0xbbe14e8e0f0c5a))) (q (q (w 0xbec23d8a3b0f19 0x17dc00d86971642 0x1e3c2f881eb08de 0xbbc56d879d0f3e) (w 0xdbe03087850f32 0x118a144c28909f9 0x17dc154801b1516 0x1e7c2c2836f0e22)) (q (w 0x1e5c2f8829d0f1e 0x1e6403087850002 0x2b6c66b42a985de 0x1843c282ef0552) (w 0x1a52154c27f0f32 0xa3a177c061000e 0x18401a40e781ce 0xdbe2508b20851f)))) (q (q (q (w 0x311221dc00f11c5 0x1a5c59082fb08f6 0x30e40ad87f288c7 0x1ea40f588e308c6) (w 0xa742f882ef0f72 0xa74030843b00c2 0x10ee03786e082b7 0x72415e886b0d89)) (q (w 0x1a5c1bf86e705f6 0x184396803506de 0x14cc35b44638002 0xfe42058dc311ae) (w 0xbec0e4847b0a02 0xd434b837f1642 0x56c2f8800100c2 0xbbc2fb801b03d6))) (q (q (w 0x724232440b8552 0x434b837f05f6 0x17dc00d81eb0be2 0x726154858f05de) (w 0x10940628e8f15ad 0x72438b8b49098a 0x17c4231840b1ac2 0x163c0f5815b05de)) (q (w 0x7262fb801b0552 0x1c9c01a836f0875 0x17dc00d81c91092 0xaa403081eb0b1e) (w 0x1b620e4c15b05de 0x1841b7840b956e 0x10ee40c82ef0552 0x6fc0c184a10815))))) (q (q (q (q (w 0x163c0a4871d0876 0xf6440c82250036 0x17c414e80610392 0x56c17780010552) (w 0x1b9c506872c8293 0x1f8a0c1c36f1516 0x17c43a281830112 0x14c417785fb0552)) (q (w 0x5240ad823503d6 0x8d449885f70036 0x7260a4815b0552 0x2a2c370806f0e4d) (w 0x56c17785f106de 0x234062406f9092 0x4c38187911006 0x1bc3ee828f0e4e))) (q (q (w 0x1a644c585f70036 0x7ac0e48849107a 0x5240ad82a90be2 0x1840a488570002) (w 0x18b4177400184fe 0x10c06440018002 0x431582ee80df 0x23607183788003)) (q (w 0x1c3c39583ed0e39 0x31603080070002 0x31402685c910d9 0x330439541498002) (w 0x1320adc061000e 0x2a410041c98002 0x56c02181c903d7 0x174350428f8292)))) (q (q (q (w 0xa3e0a4828f0a3e 0xaa6134804d18e5 0xa3c387867511f9 0x403080070292) (w 0x10c08d81c905df 0x52414782a905de 0x46e0008061000e 0x1ebc41d88810e45)) (q (w 0x19f403085ed0f2a 0x5ea0a4c2070a3a 0xb84147c2d504b6 0x2a4095808d0706) (w 0x1840a480431706 0x94460441498236 0xa8c2498387075a 0x94444187fe84a3))) (q (q (w 0x1e5441d831b0b0a 0x3022128c0610f5e 0x20ec4078251052e 0x1fb42f687950f5e) (w 0x46c0308e0915ea 0x117a0a4cb830292 0x3540f642518152 0x1c3c3b9814903b2)) (q (w 0x1843b487670f06 0x2c2c15741ed8002 0xaa613c8ba90886 0xaa6154851b1525) (w 0x7b41548b2f0ea5 0x1d4a0f6c11b0292 0x7240f642a9820a 0x164046828e85df)))))) (q (q (q (q (q (w 0x18405482ab0706 0x157c0bc408d8086 0x7b41778251011a 0x822046c11b0292) (w 0x5e604681498002 0x6540ee89690441 0xadc16a81b9034a 0x2340bc841b0c8a)) (q (w 0xa7c2a041ed8236 0x5e40d281ed0a3e 0x25420bcc11b011a 0x9845af86ed0732) (w 0xd9c2ec84370b8e 0x4030850483db 0x1dc40f680208413 0xa5c190801b033a))) (q (q (w 0x1da43c1831b0412 0x5e43b9876700c2 0x2ecc000811b011a 0xdd412040218002) (w 0x9e422182ab07ba 0x743c641ed80c2 0x322120c0610f3e 0x23401081a5047e)) (q (w 0x1bfa130c11b02f2 0xa5c13c83dd056e 0x6c0dc824104c2 0x5e411f81ed0cea) (w 0x1bc04680210236 0x5e401081a5047e 0x96a010c11b011a 0xeac4bf82970b76)))) (q (q (q (w 0x46e0a98d00811b 0x14c0978061011a 0x1cf2046c0010042 0x10cc549817999e2) (w 0x107c28d83ab052e 0x14c0078061011a 0x1912046c0010042 0x25fc14b825b05a6)) (q (w 0x46e097811b0756 0x14c08d826b0755 0x3220f6c0610002 0x69408d81ed02a6) (w 0x1840108053011a 0x6043c140218002 0x1df43ba80d50ee2 0x1843b485ed03b2))) (q (q (w 0x2ecc00087790ece 0x18b4010408d8002 0x46e0038de68193 0x60603081538c5a) (w 0x3242fe423f8042 0x26fc0dd81b28193 0x18b41c18b470106 0x2a41bc8c810192)) (q (w 0x184046823f0086 0x10c680408d8042 0x4bc02981530193 0x840008061011a) (w 0x8403082ce811b 0x13a0a9c0011766 0x1c1348711049e 0x54c01081b900c2))))) (q (q (q (q (w 0x13e010862d011a 0x13c0d9c04303d5 0x2312027c153011a 0xd2c1148a5d052e) (w 0x1c388872d0636 0x54c0dc81a500c2 0x1bc010862d011a 0x2340a981a5009e)) (q (w 0x18b400388fc809f 0x4bc01080610192 0x40278053001e 0x18408f870e8043) (w 0x402680010042 0x1c39583ed009f 0x18400389c300c2 0x1be010862b0042))) (q (q (w 0x17f2046c6310189 0x32601080c58c56 0xf3a08fc10502f1 0x20c5a3828b033e) (w 0x10c05483790706 0x54c128811e82a7 0x32403780430042 0x1a0c0bb4043809e)) (q (w 0x18400381b90e22 0x13c0d9804f0086 0x10e010862b0086 0x10c010841f0119) (w 0x16431881ec809f 0x10c0978021009e 0x2eca010c0210c56 0x10e03080070002)))) (q (q (q (w 0x173a027c0610235 0x166057865b0102 0x1be05482790b9d 0x17f40218021009e) (w 0x2062af88a08087 0x1cac2f2810511f9 0x1c000815b0e1e 0x3c47e408d80c2)) (q (w 0x4026808c8193 0x1ee408a8c448237 0x456021827100c2 0xd444c3853d0b31) (w 0xecc054841701e2 0x2340218021077e 0x9c5ed8090823f 0xd6c0bd89bf05e6))) (q (q (w 0x68c09386cb018e 0x166454a808308b2 0x2bc50f84530d22 0x10c030837f1642) (w 0x1b9a013c11f011a 0xcdc6f78c07068a 0x8427e894301c6 0x10c138811f011a)) (q (w 0x246211811b022a 0xadc37c815919f5 0x2d2c4638dad0172 0x70400d80910636) (w 0x45408f808d004e 0x1b62048c4230236 0x206418d82c5148e 0x18404887a9034e)))))))) (q (q (q (q (q (q (w 0x47c04680270382 0xc22048c11b0846 0x10b427e831d058a 0x24440388170cee) (w 0x47c013801b0382 0x46c211808d0a62 0x7dc02140278086 0x9e211811b004e)) (q (w 0x10d40418bed1599 0x12ac5828479152a 0x188c1bf8b21015e 0x46c02180270a3e) (w 0x29cc4514091811a 0xb146fd40b98886 0x10c2988021063a 0x390c51d85e9011a))) (q (q (w 0x6c47980b911be 0x9c08d8091020a 0x8440894027811a 0x17a4545801a8123) (w 0x38e04680430bca 0x8415f86230121 0x992048c0270086 0x211c14a8235020a)) (q (w 0x1e043db80910c62 0x18401380e30f3a 0x9e02180210002 0x18408582c5012d) (w 0x29b2021c00100a6 0x4bc0a680c10146 0x1b92048c12f19d2 0x30c0a3803f14ce)))) (q (q (q (w 0x33a407187b70e0e 0x14c097808d00c2 0x1e0a013c001004e 0x25e3b3808d8a2e) (w 0x1843b4877d00a6 0x9a061c0210002 0x260a061c0c30c56 0x17b456040e380c2)) (q (w 0x53c071802115ea 0xa8c55586ee8217 0x1e14258833d11a6 0x2b24202411580c2) (w 0x17cc00d81150f1a 0x30c3ca878f0f3e 0xd3c17f41158216 0x110c4c380eb02e6))) (q (q (w 0x3ae010806103c6 0x1ee43d381f100d5 0x46e03087130f52 0x204c4248b231005) (w 0x9c1c38404823f 0x30c08580eb00d6 0x2ffc2bf4147822a 0xda435485b50d8a)) (q (w 0x61410b4153875e 0x8540e6857f0b06 0x1cb441d81530056 0x8d44988235075e) (w 0x45407580210236 0x1c9a0a3c1470216 0x3ac08d8147023e 0x112075c10b022a))))) (q (q (q (q (w 0x1a5c19083af0a12 0x9c01085ef0036 0x1d3c19f404581d6 0x3ac022810b8a32) (w 0x9c31680270042 0x164436582f8808b 0x22c25280111cf6 0x3c097809f114a)) (q (w 0x25fc17083ab11ea 0x42c21980448023 0x30c01080610022 0x9c3168045004e) (w 0xc5418b80088023 0x74c39d881b0696 0x2bd470485ed046a 0x53c01080110002))) (q (q (w 0x2a4c061400981c6 0x11600480110a36 0xaa2075c9311085 0x30c0088009008a) (w 0x1c4421887128013 0xac0cb8956808b 0x147c5518321180a 0x1ec43c280270042)) (q (w 0x6743dc411580c2 0x6b401583210036 0x1ea408a82b10f4e 0x1843c287b30f62) (w 0x4406180270002 0xe2a08ac0090042 0xac16f411b8506 0x6c60281cf032e)))) (q (q (q (w 0x9c28f85ef0e9e 0x4400481150042 0x15ac11d894e823f 0x143c2e3879f0b9a) (w 0x51e13c8a930886 0x1e3c0a3824106b1 0x2400880c30f2e 0x185457d4147823e)) (q (w 0x74c10a802b005a 0x110c2e385d901d6 0x8411a802704f2 0x53e0ea881081d7) (w 0x13242638223085d 0xc5c6678005030e 0xdc019857b062a 0xd2c3a2882f1012))) (q (q (w 0x74c50a8931042a 0x3ac33a801b029e 0x440618235028e 0x47c08a80090042) (w 0x140f18098800b 0x840308045023e 0xd3a002c0270c5a 0x10cc002400982e6)) (q (w 0x14155897e8023 0x4403080c3004e 0x9c31580270c5a 0x36a443d8b4c800b) (w 0x2bc02c85cf007e 0x842f687ed101e 0x1bc2008cb83000a 0x2343be4033866e)))))) (q (q (q (q (q (w 0x11041bb40378ece 0x18401b876880b3 0x23601080378002 0x1ee419c80330855) (w 0x1843c287b30f62 0x232019c0050042 0x14010801100de 0x9c0a483f48023)) (q (w 0x65c014406f8022 0x287c0158599010e 0x6c05783210d22 0x4401080610bde) (w 0x42c013806f000a 0xa600880270042 0x2a52037c0af143d 0x414037851f192a))) (q (q (w 0x17bc1b5893280df 0x6c04380210066 0x44014808d00de 0x18442b8027000a) (w 0x46013862b0042 0x8602a8c1d0dd9 0x46013862d0021 0x4029862d0121)) (q (w 0x18401380050022 0x1c3c06f8772800b 0x1400080610ed2 0x4410e80e28023) (w 0x17b444f8722804f 0x1b4393872d0636 0x1403084550053 0xe2013c0270022)))) (q (q (q (w 0x1c3c3b981bf006a 0x1400080610ed2 0x12c42b480188067 0x143d187b30033) (w 0xcc10e87af0f52 0x30e43f98061004e 0x1403087a90f72 0x1400c8716806b)) (q (w 0x6663987230e4e 0x31cc00c80e100d5 0x1403687110e3a 0xd403080270066) (w 0x9e73c8b488033 0x1e9c25e843f1545 0x30e462787b9153e 0x6403087a30f52))) (q (q (w 0x1b42184035800a 0x18409e8011006a 0x199a01ac0050032 0x2a7c3d3806b887a) (w 0x313c5bb801b0f72 0x1ecc3d187a91872 0xd4002801900c2 0x1b4218871080df)) (q (w 0x6401a803300de 0x260a00cc00500c2 0x1be03080358372 0x18400281f90f45) (w 0x19042e888be811b 0x24404e859e8123 0x2c5c23d80ff0da2 0x16144d08231045a))))) (q (q (q (q (w 0x17b455187af0f72 0x1ec461c800700de 0x1ecc38987a30f52 0x4403087330f56) (w 0xa4002801908aa 0x14030801108aa 0xa60dc80e08023 0x6c002806100da)) (q (w 0x1b40dc87af0be6 0x44019800500c2 0x13142a4842480df 0x2ce45a486e90123) (w 0x1c9c38e84010e5a 0x44002806f0e2e 0x234035801a80df 0x1ec461c8c4f16ee))) (q (q (w 0x1b43d987a30f52 0xcc002801900c2 0x1bc022806f0022 0xd43b4401180c2) (w 0x1b3200cc00100c2 0x8f424686ab07aa 0x1df43c081330246 0x6400880050002)) (q (w 0x4c15a40338b92 0x1400087830412 0x13400840138022 0x153c10940358002) (w 0x1e541eb883b015e 0x142b18a5f0bda 0x2bc019841b0032 0x344a022c0350022)))) (q (q (w 0x11ec1108b170452 0x16640ca847503ba 0x1402281a50832 0x2bc019841b0032) (w 0x6657e80350022 0xe4c15d861d08e9 0x2bc02281a5072a 0x147c01980350022)) (q (w 0x28c1ab40198032 0x21c00c8afc8067 0xf412140198022 0x375c1ca8201056e) (w 0x1dcc05782b3102e 0x2bf403087a90002 0x6600880191026 0x0))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1523767),(1,864778000343646241),(2,1695930),(3,136352328269855),(4,58035302232921288978325536),(5,6899793932026177134622),(6,596753294007457792766359249038),(7,1761313),(8,1080987068354773024),(9,72543814286598959042142240),(10,1581239),(11,90068884532268669761585190),(12,8855446063959415046176),(13,1753174),(14,58034269075629479643529248),(15,1121523315976249390),(16,557128027972470516405410062368),(18,128657893703713),(19,58034195234613287274938400),(20,7933027793831310393390),(23,1117013116325929074),(25,824246153252053038),(26,1080987068354969632),(27,1080966177364500512),(28,1035948323033202742),(30,87420906364974),(32,8523409192380924551282),(33,1008908581783158817),(36,113259362508847),(37,113260302032943),(38,12215115830),(39,136354878406814),(40,15705055338),(41,12214255649),(42,123707273224246),(44,136903627546738),(46,9150666051479267631150),(47,16107970672),(48,1581242),(49,1040449725315358735),(50,842273747780182166),(51,134152365236338),(52,8855495628299160141870),(53,542282721176167455619243311118),(56,9150593972439249518625),(58,7084252369418885275673),(59,120411020517535),(63,1581171),(64,1117019163707302002),(67,16107430000),(68,19940712101628038112536572841211215904),(71,132503030833198),(72,8264853000082317615134),(73,106115422855214),(74,102815948431406),(75,56221765735865582545657888),(77,136903627563189),(78,563003285037490208),(82,1058448728111824942),(89,5030634338627616797504768607928366),(90,1753191),(91,9150566931048664883227),(92,1117013116393349234),(93,9150449838560012861473),(94,134154848264306),(95,118210050646062),(96,1008911880117485601),(98,16175120499),(100,136350045315102),(101,8486511185786645037089),(102,1121523314097201198),(103,616563963000163936112596926579),(104,1277980),(105,1117013116325871670),(106,986406528108871734),(108,990912328974442610),(109,16643940385),(110,131956495769712),(115,986375740105826350),(123,1010196854678518968820970029081),(125,8523413693231168675886),(126,554659404363592176053975769105),(128,15101247670),(129,16174727283),(131,968389931717550246),(132,127008291610783),(135,119309226369078),(136,563013181447299101),(137,1058472921126355058),(141,20771621603098540122172050996118028322),(142,58034195207588390975832123),(146,64985297390511716848369690),(148,8265069192108703334433),(152,68613440102104832433602606),(154,62129185759311),(156,508942495712092192),(159,170157800778005888907665418252958143086617),(160,1080982120619196528),(161,185587051221451217597977235684494528300465124765089824),(162,833264898251276334),(165,131953610063959),(166,1008911880117420065),(170,15033966688),(171,1117015867520909405),(174,1058466321506164782),(177,1040432129907769390),(179,136353804320784),(181,16644300855),(183,129208120172658),(184,1121514519010885746),(185,105565599793213),(186,1117009268505239666),(191,3154403342),(192,126458938212510),(193,5050891984594816096091733179686960),(198,8301746485477669019678),(199,1085494515131858990),(200,824258247879999602),(201,8855301933377975492641),(202,12081004712),(208,127004935774254),(210,127005875298350),(212,69823546725036846612226080),(213,4612231004564197179424),(216,508960089374588960),(218,126458468417626),(220,127005874454574),(222,450657327019011344221692411935),(225,7785345707570033508378),(226,1040455770146414638),(227,129205167038621),(228,12483739807),(235,102816619053134),(236,15436791990),(237,539804121272684911145398009888),(240,129205167022126),(242,102816619135090),(243,113261912186958),(244,1008911880251473953),(249,136128234695661931065241579828655627149338),(250,127008090218611),(253,1116995521522630702),(254,297137347494842347175700660264),(255,842273747243212914),(256,1040432129304018990),(258,1085494515199189038),(259,126458870521952),(262,8523382164185217736849),(263,9150621008333282426977),(269,571986333452200229125034090528),(271,94019452526638),(272,96768433111086),(274,123157516910679),(275,69823399115010378799210528),(283,4612194984014454841361),(284,968390482010407065),(290,136903896260761),(291,97318121644078),(292,132503030800430),(293,1058472920454783090),(294,4169428075404805398542),(297,8892389092256384262289),(298,127008022913138),(299,8892371075658583056529),(300,9187523502030688821363),(302,436896997979709465),(303,117660630065216),(305,963836847221080096),(307,614054529363309102598229131288),(310,16644882465),(311,1040445319886348313),(313,12148170866),(315,1010196854678518975418039795737),(316,12282388594),(317,12550824050),(319,450593),(320,102815008448558),(322,8265006121917610459168),(323,554655171942866124855616847905),(324,20771621605574722358554871140153098272),(326,571991774098003852970551402610),(329,1053945127477592111),(331,113809185431598),(333,70729244699791686139117627),(338,1080966727187955758),(339,842273745968218226),(341,136901479833714),(342,8486488680436113522802),(351,1058472921126330575),(352,1116998272919207993),(353,120409946300530),(355,16644751553),(357,62266394973567911268188191),(358,62263849025630569878642720),(360,1490977),(363,87421443252270),(364,927827290380312637),(365,66196621237325128859770912),(369,1581089),(370,75264635128894884081279129),(371,74960485203586613615755328),(372,9150539939142346096754),(373,8265123229802110042144),(374,1116998273120780440),(376,65289927201415415838400559),(379,69517404051422330317176849),(380,14228750536),(381,8523382168583600185458),(398,9150593980686123450457),(399,539796867865413244000364052512),(404,119311441690777),(405,869297544567799922),(406,8154429267762761384050),(407,4868357726708844398909119237799966),(410,1121523314700959830),(411,100615985537169),(413,544988887400505376),(417,72544183234994530919088192),(419,69520134538887692943245359),(423,508942496047685664),(426,508942496047759407),(430,67707889381459041935024160),(431,1085494517078237230),(432,8523413693780991590447),(433,1040428282355720238),(437,833228057832972320),(438,15436529788),(439,1121523315238363289),(441,8670987648019868377134),(443,136903292002418),(450,1013397337400287278),(452,136354609979506),(455,131957033476281),(456,8634098642579073851438),(458,8523364137141049483310),(459,118761685926041),(461,1040432129639333934),(462,8375664084310824402990),(463,1049459124130234482),(464,842268247806033966),(467,704545),(468,2914842299064660647967),(472,1035946124346056751),(474,1753143),(475,1121514515386802290),(476,1053962723153895471),(478,1035928530347876399),(480,1085468126920122414),(481,1085494518957351078),(482,1058448729051447342),(483,360331405596942367),(484,75264155662188648540119154),(485,1053945129088532527),(486,1040451924875927735),(488,1058449279075696686),(489,1058448728715903022),(491,977343248056573984),(493,119861063303371),(494,1040432681274720302),(496,72844680538322124657705006),(497,132503232192558),(500,1103511113872875566),(501,927842139223859247),(502,126456119107681),(503,1085458779393343534),(504,1058448727104962606),(505,1080993118353317934),(507,8523382168583801094294),(511,69823841746828046554710062),(515,1116995523334570030),(516,1085496714423746606),(518,71032915266509249379713071),(519,72846451511323793389076526),(520,581897712522198550910600110126),(521,1040437628204556334),(522,508950193568604177),(524,1040432131384459310),(525,136901479964718),(528,1035946125620854898),(531,986406526565695602),(532,1008923428546789520),(537,942113),(542,120410953375858),(544,14430134386),(545,14698569842),(548,87421711687726),(549,8265006123571978027041),(550,71032915316054894205812850),(551,101716906573991),(552,1117021915708088434),(555,8597223194671640666322),(557,1058472920454709362),(558,986406526230118514),(560,986399382491603098),(564,1053962723153625202),(566,4807228215830792178379554562605090),(578,1117015867252736089),(583,297135835857889432578000748568),(590,15436882102),(596,508966136890007599),(599,869297544567668850),(606,66196436693305054948753422),(607,990912328974418034),(625,1017933926738837618),(630,126458871070816),(631,508960090112655377),(636,968376736504078400),(643,8855256894083166642233),(648,539799890179962280573300899872),(651,4612194960923368480800),(652,129208120270962),(653,15705358563),(654,15436898419),(655,15705333875),(659,963836847220981792),(661,103916399558813),(666,4169428075403664547854),(668,14942425704640249831496),(671,1080990919330308294),(678,120960977428594),(682,563000535318700064),(683,13282196222757367775272),(684,127008023109787),(687,118209782210674),(690,37783101309056311812956207),(700,9150621011632421527616),(716,116010759012502),(718,130307833036989),(719,15052993577442018426905),(721,8892371096552592826482),(723,129208119681138),(727,72543814137957075554582560),(729,991347),(732,851246856536596505),(735,9150296712870456139806),(737,9003060573691461648498),(738,134155586650226),(739,134154512908402),(740,136355549470817),(748,136905641074802),(749,136905640812658),(752,123315045737123898165157920),(764,15053083658781287170102),(766,16644882547),(769,74962034734607802572284018),(771,309521583406471128460841713695),(773,8671010163818981802098),(774,123707340349597),(777,100616455323807),(779,58034047696689494684598304),(780,1035952173807485042),(785,16644751475),(796,842273747042017394),(797,968391028141899890),(798,355825057190502431),(799,995357646566055968),(800,15089887040847405711394),(801,9187518983037898793074),(802,127005942538286),(803,126459005591734),(805,16107044894),(807,12617998506),(808,103916131229862),(812,544971293066715168),(813,968374535870169230),(814,8043645160598039691296),(815,4612194960922563051549),(816,9150580471538992431218),(817,508966138030923808),(821,846779546632380530),(822,542281209981927381693565763615),(824,4612122917624323768337),(825,8855364996965891448886),(828,72846340961464289342849070),(829,136353267212366),(830,1080993118353580239),(831,8523287577596651708530),(832,9150593986731289804832),(834,1058466322848104590),(842,16643448862),(843,1121523315238363340),(847,136352327458880),(848,16644489331),(852,1058459725644046478),(857,1080987069696835665),(858,136354475810912),(890,8265123235299668262944),(898,74962034432816043828830234),(916,123707944517696),(932,96768432914478),(936,8264789916149141086255),(938,4612230989720387321881),(939,7084391996402779259034),(941,1121496924475826326),(942,103366643630194),(943,103366643654770),(944,136355885293757),(946,72544220164525770350887084),(951,4612194984015662948369),(959,53801811172329814988398618),(965,981871590654828571),(982,102815746965618),(996,131955757572208),(1007,132504037032000),(1012,74961665925842512922214550),(1013,1058472920723415154),(1014,15436791923),(1018,4169401060405050335257),(1030,1053962723757842546),(1043,4169401057656271274009),(1044,8375664083211111284851),(1046,1121523315909517519),(1055,1121496924475957398),(1064,986407080079966322),(1073,1080969473349263407),(1074,12617998487),(1076,747675611052908593),(1083,123707943944256),(1092,7084387473003217420304),(1094,72544183262030423676387342),(1096,508942495779250208),(1102,8597025012095827361942),(1103,8523219982912391184416),(1104,16644882646),(1107,4612231007314720849945),(1108,16644751542),(1109,16644882614),(1111,481917598943272974),(1116,563013731606028348),(1117,136355885252793),(1118,508942495175229478),(1121,70730204155713533350690847),(1122,96768164479022),(1128,1062978720179241074),(1130,1053962166686457949),(1135,16644751484),(1136,136353267761230),(1137,117660630564928),(1138,117659959279646),(1144,2434136757675242939008448914014232),(1145,136354475982944),(1146,1008911880251736097),(1149,136353804664890),(1150,136353804435486),(1152,136351656951838),(1153,103366643785774),(1154,136352327688256),(1156,126456052187152),(1161,842273746773524594),(1162,136352328237120),(1163,136354475720800),(1165,118210050654367),(1168,1058472920119394418),(1169,517964540790104090),(1176,562985691509030944),(1177,101167351980146),(1178,70730204178244728043077658),(1179,14430150809),(1180,4612203982418153283610),(1184,124259109585010),(1185,123159933321309),(1186,129206173802669),(1187,562985691307573277),(1189,8634062633025789968498),(1193,102816753819802),(1195,481917598876090382),(1205,65892065542198983366279192),(1207,70730683825120790760251596),(1209,120410080764018),(1210,126457663111246),(1211,34155069282441135797829663),(1212,292766415130460189),(1213,124259243876466),(1215,1008911880251703329),(1217,126456723038272),(1219,1058466323049865370),(1220,7416487435123968778406),(1222,129207382008015),(1229,118210788810902),(1230,1121520564580032626),(1231,124259512311922),(1232,563012083009585200),(1233,1013429223841546390),(1234,510089329237113153976527224864),(1236,134153036587122),(1240,4612194984014522097711),(1242,1117016964818419826),(1243,9150602976892477169778),(1249,132501755133982),(1250,1053962167894270027),(1252,72544183262030423676157994),(1256,1117016964482875506),(1257,71032952232058840738758770),(1260,136355885293748),(1263,7600878300365559554063),(1265,842273747041992818),(1269,118209782366374),(1270,986407080079573106),(1272,126456722808896),(1273,62266542601553249636319264),(1274,123707608785049),(1275,846779546565165170),(1276,6715263390866586460175),(1278,539798076791232858629538791456),(1282,127007620407462),(1285,508960089509019662),(1286,292764215570325529),(1287,1117015867454496920),(1289,842274297670320242),(1290,8264573726324194410528),(1291,134702725243050),(1292,1098993770350174322),(1293,8338770595064497520754),(1295,1040449725517127830),(1297,1013413832088191132),(1298,8670816494190054449266),(1300,986376289995956366),(1304,3948040130970779901969),(1305,436899197539844125),(1306,1085494518957400233),(1308,1017916332539568242),(1309,563003285842886688),(1310,1117015867454570701),(1311,1058466321506164850),(1313,563003285641101341),(1317,4612194978517702271008),(1324,4612194984015730270287),(1326,8855301933380122583070),(1327,126457662562382),(1331,824246703410585742),(1333,1044962122311327951),(1338,128657223237738),(1344,510086307918688286936800813088),(1345,4169450602749730758703),(1347,119303521927200),(1349,1040449725315407986),(1350,12550840477),(1353,124259512279154),(1354,14161477815),(1355,1116992773347090489),(1358,932333094467485841),(1360,70730425570698809547391072),(1361,117660630016064),(1364,436899196600541213),(1366,15167873138),(1370,869297544366366874),(1375,4612167953620597465117),(1377,563013731270271005),(1378,1022385842474016842),(1379,123617277192009961460531234),(1388,136355548913776),(1390,534850550051423518200377278608),(1391,846779546565058674),(1402,131956831314032),(1406,1753203),(1409,14497276102),(1410,1085494518957662409),(1413,1121511768352768114),(1415,972895730301067417),(1419,508960090113040416),(1421,136355885252797),(1422,846779546565034098),(1423,120960977658043),(1424,127008090284239),(1433,124257364795506),(1435,481935193277063182),(1436,563003285104230429),(1439,4612194984016132972623),(1441,102816619479190),(1444,508960090381475872),(1448,136350045986846),(1463,819708464737247286),(1472,36574175444396339576037408),(1473,15436529779),(1476,16175120566),(1483,102816485294234),(1485,136901412388918),(1486,71333006696401531641987104),(1488,120409074098346),(1490,4611978784841914384401),(1491,4612122903329330552849),(1492,129207314800791),(1493,563003285641371677),(1494,124807925784691),(1508,481935743771074586),(1512,711654512695975969),(1516,91812442529806),(1517,103916131229846),(1520,864795044317896860),(1528,4612194960923368357905),(1531,7600923328665922953231),(1533,436884901674221593),(1536,292766414593564689),(1538,1040455773166624934),(1539,981863890114289680),(1544,11031603344631304355874),(1545,4169256924873861890073),(1546,118208171557006),(1548,1044962121573064870),(1549,72543592795042589885022240),(1552,100615985537057),(1553,8855495625550381531290),(1555,508942495175229454),(1560,12349530278),(1564,8855365002463449587776),(1568,9150296712868308394014),(1574,119861130215514),(1575,7600923336362504347663),(1581,3948040130970779901981),(1582,4612194984015260295197),(1583,74961333740315296645193758),(1586,391232578355881277534075486238),(1591,1116998273120755879),(1593,1058472916629209118),(1595,102816753819818),(1599,7600567523956274872380),(1603,292764765259030545),(1609,1053962723422486682),(1617,72544183234957690970783804),(1619,120410080772283),(1622,8855491084563197567006),(1624,1884353),(1628,8855364983771751915550),(1647,8043645193034236928064),(1650,8043645193034236903457),(1652,100616052662429),(1661,101167351988383),(1665,824246703410593945),(1671,1116991675178483832),(1673,7600896270784342130720),(1674,486447589735653418),(1678,968375087236792473),(1684,124806650757288),(1687,9150566931049000927325),(1693,990912328102273181),(1699,136899801776158),(1704,103366643867802),(1710,126454440845342),(1711,126456052301854),(1712,1040418382992457758),(1715,136351656935452),(1718,136349106462736),(1729,1035926881885814886),(1741,355810761995763743),(1745,126458199769116),(1746,8486213926217247629345),(1751,8855139752660340957216),(1753,74960263545396510838874144),(1767,23878683261842879380979743),(1774,6973711525362110013470),(1778,14362787964),(1779,136354878177310),(1783,824246153520562329),(1785,100066162270238),(1787,136354073067610),(1788,4612194984015663063088),(1791,16644489340),(1796,128658296430698),(1800,136353804828750),(1801,136350045888542),(1806,136355549462640),(1807,126456052252696),(1817,1116978477548707933),(1819,927827291655610446),(1822,963853891463290969),(1823,126458468679770),(1824,15436791932),(1825,136354073329754),(1827,136355549724784),(1830,118210050850999),(1835,120408805474463),(1837,3947959048583220944913),(1846,74960263653486750186463264),(1852,864776896872423488),(1854,136355147202743),(1875,6862891440529069260833),(1885,136355146809450),(1889,136354878455872),(1892,131956831862896),(1893,126456722620471),(1894,126456723587136),(1896,1121514516997619865),(1905,8043483061248158343201),(1917,3947959051882494025745)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2574519 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11603080051349 0xa1411b83370d5d 0x11408487a680db 0x4403087af0f72) (w 0x1cec04440458bda 0x5cc1a5406f8f2a 0x11411a806107d6 0xd40088019000a)) (q (w 0x22600289f2808b 0x2bf2004c0610011 0x21c0084045808a 0x28543c74045808a) (w 0x23611a80610f52 0x11440980610f52 0x1401440198032 0x6400080610ed2))) (q (q (w 0x1da40dc87af016a 0xd2014c00100c2 0x11600880190abe 0x2fc46d180e70d75) (w 0x1e543ec84011672 0xa400285f31c82 0xa600880450036 0x390471f8a4b0fb1)) (q (w 0x6c00280290be6 0x4401a8163008a 0x25c3b440298032 0x172401ac00100c2) (w 0xf5c4f640458052 0x18400287a3015e 0x26652587b8812f 0x1843d180970f4e)))) (q (q (q (w 0xa401a80050022 0x2bc15640978032 0x1468940c3800a 0x14d417b87fe81bf) (w 0x1acc44480df0062 0x8d40618009066e 0x440308035012e 0xd600280290032)) (q (w 0x27c201bc0370051 0x25e01a801b00c2 0x30e00285f30fb1 0x8d406185f300dd) (w 0x6c02285fb012e 0x117201ac029006a 0x22ba022c0af01e2 0x47419b886317ee))) (q (q (w 0x1ec402287a700df 0x1e8c3b480af08b6 0x1400080610f0a 0x141668788812f) (w 0x22344988c1a8187 0x2419b88890062 0x2bc022845b0186 0x18404b82350026)) (q (w 0xd400280290022 0x1b43dc40098032 0x6400887eb0f62 0x1da43d180350052) (w 0x1840028c390002 0x1e8c03787848027 0x40308769000a 0x1404c87a280db))))) (q (q (q (q (w 0x4c3d3406f80c2 0x30c009c06100de 0x1fac4fe406f8052 0x26c43cb40978f3e) (w 0x25e200879f012e 0x2c5c04cc5171c79 0x1bc00880970146 0xd40048013006e)) (q (w 0x2222061c0190052 0xac018812b02c2 0x184235809907ce 0x4404b8401046a) (w 0x6c009803700de 0x6401480350012 0x21c0378b170186 0x2d440740098022))) (q (q (w 0x1dcc008855f0012 0x4e00c80010012 0x243b981630021 0x23400980190002) (w 0x18400487a91026 0x462fe862d0013 0x722009c1810011 0x20445540198172)) (q (w 0x2431680130022 0x4e0b48e568023 0xa60af80491451 0x1c4444f831b0e59) (w 0x438787270e26 0xc60088061000e 0x18340dc80610435 0x2401881c90022)))) (q (q (q (w 0xa6a01ac031010e 0xcdc00987a70226 0x1be0b28cfa806f 0x4400487eb0225) (w 0x1e2420a86ac811b 0x843b34097800a 0x8600080610ed2 0x1e9c089806d0f61)) (q (w 0x1edc2f4801b008a 0xc40108061120a 0x1b60048011006a 0x11e204cc5e51b65) (w 0x2d613c8441051a 0x1e5c1d2809702d2 0x114057878d0226 0x84002878911f6))) (q (q (w 0x2640468020808b 0x236004803500da 0x25e0b480af0169 0x8404b851711bd) (w 0xc40368099008a 0x25e0048011006a 0x2d63808c010d79 0xd3c18c8e5b0d49)) (q (w 0xfac11a8089016a 0x1140468097000a 0x24010806d0132 0x17c01880350022) (w 0x26004862d0012 0x1abc3d882370f71 0x4600280610f46 0x2403080070191)))))) (q (q (q (q (q (w 0xc605483848043 0xa1a01ac26d0011 0x248a019c12f0066 0x8d43d487a719be) (w 0x184c72b8197042e 0x299c06b802b07d6 0x14c09780611a06 0x241d380050002)) (q (w 0x169c4ab8024808b 0xac3098197008a 0xcc0608d0314ce 0x4bc19b80610086) (w 0x240298021006a 0x17bc08940338002 0xd40198013074e 0x400480530042))) (q (q (w 0x11621980088087 0xadc1a1817306a9 0x4c19b806100de 0x14c01080330062) (w 0xc602180010012 0x1843c280370f45 0x34bc3824037800a 0x17a470888df016e)) (q (w 0xc401b8ea71dc6 0xcc0098043008a 0xe9c0078005066e 0x2402980350042) (w 0x33a40a640138002 0x14c09780610063 0x4c01080010012 0x4bc0d286128067)))) (q (q (q (w 0x4bc0248a66806f 0x8401a8037000a 0x4c004800100a6 0x4401481128087) (w 0x1403086d100ea 0x54437240118012 0x11400885e902ce 0x4c01980370086)) (q (w 0xe9c0078021006a 0x192c000800900a6 0x32a008c061000e 0x204a009c3a70be6) (w 0xaaa010c1930c5a 0x14c030897f008a 0x18b400880010012 0xb8467d40298022))) (q (q (w 0xcc19b80c08067 0x4bc0308031025e 0xa4316800100a6 0x2d42004c0090022) (w 0x6aa008c061000e 0x1cac396831b0122 0x18400387130e22 0x4600486310022)) (q (w 0x1405380470401 0x100c29380010e1e 0x142f280b28053 0xa435340318012) (w 0x4387872b0062 0x1c02780050e2e 0x1c00489c300c2 0x31044bc402980c2))))) (q (q (q (q (w 0x1c4c38880290063 0x18400380110dd2 0x35c22e878a8053 0x358405381d305fa) (w 0x1c3c39585e511fa 0x1c4c37483190002 0xc403080070e22 0x443748029009e)) (q (w 0x18400387130e22 0x18ac03080070192 0x27407b40078012 0x20643aa86d88023) (w 0x1843c787a9102e 0x130c2bb83c08053 0x10642cc80fb1a52 0x1024054810901e2))) (q (q (w 0x6940038009000a 0xce06382f28063 0xe5420c861300ee 0x147c51a80fb015e) (w 0x1840e481a50062 0x242fe8007000a 0x1bb42468a328063 0x1dcc3c087710d9a)) (q (w 0xb5c22483ef034a 0x1c0048001007a 0x28143f48380806b 0x28d42b985b10852) (w 0xf041af855d05ba 0x10642cc819507c6 0x1420486450152 0xde0d280070012)))) (q (q (q (w 0x11d420c80330c25 0x3ec0578395020e 0xdc28f8a350a8a 0xc401a81c9034a) (w 0x17f4003800500c2 0x39e417340318012 0x395a019c0610f52 0x290c427403582c2)) (q (w 0x42424280290bca 0x17f401a833701a2 0x185a014c0070d42 0x3c401984031bde) (w 0x1843d187b70d5e 0x39b2019c6a1000a 0xa400380330bca 0x2e9440c40338062))) (q (q (w 0xcc3c787a90d72 0xa601880610052 0x201c3838111109d 0x141f585e50f3a) (w 0x1c35080290062 0x14a014c0090c62 0x4bc003800119d2 0x1c030844a8063)) (q (w 0x36c01440318062 0x1a014c0090c56 0xcdc00340338392 0xa40408006806b) (w 0xa400c40378066 0x39e419d4019800e 0x58c003403d8f52 0x10e0198029006e))))))) (q (q (q (q (q (q (w 0x11600380291265 0x1e9c3dc86710d5d 0x1403087a30f52 0x13e0198019006a) (w 0x23ea036c0af08b5 0x237c0b388f3174e 0x1f8c18d81da80df 0x1d600287890fc2)) (q (w 0x1e343cf86710d59 0x210c77d86c480ef 0x235477d8c068103 0x6ac5d386c28113) (w 0x1dc040831b0112 0x3bec408407780ea 0x1dc3c787d30d72 0x10c027806f00da))) (q (q (w 0xdc0148005006a 0x10e00c80070066 0x17a43d8806d0035 0x1e8c3db87a7023a) (w 0x1c00280610f0a 0x31bc305404f8052 0x1464022806d136a 0x1c014800500c2)) (q (w 0x1e740d5879e808b 0x20244e28aa880db 0x2dc382406f8e12 0x1b403781ab100e) (w 0x13c0228aa100ea 0x6402181731286 0xdc00280610066 0x1c2019c0090c62)))) (q (q (q (w 0xe9c03080350bd2 0xd6019800100a6 0x250c67285e90e09 0x35c1de85a71542) (w 0xd406081291a06 0x4bc00280610062 0xa40038019074e 0x18c4000803300a6)) (q (w 0x6004862b0012 0x14741f9400585ea 0xecc4b940078002 0xfc400040098002) (w 0x400380f50033 0x2f4409b800a800f 0xcc4000400b8002 0xc60ef80008053))) (q (q (w 0x2019c1e10001 0x3d4000403584f6 0x10e0768000806f 0x2022c0f30001) (w 0xc0c000404f860e 0x186072800080a7 0x2036c0ef0001 0xc2c000406f81d2)) (q (w 0x1d6187800080e3 0x203bc30d0001 0x25400040818622 0x23613a80008113) (w 0x2048c3010001 0xc1400040958666 0x2664fa8000812f 0x2059c9130001))))) (q (q (q (q (w 0xd1c00040b5942e 0x2e63d68000816f 0x2061c64f0001 0x267400040c79846) (w 0x32e4cf80008193 0x206dc75d0001 0x26a400040df86e6 0x38e5a1800081c3)) (q (w 0x2072c91b0001 0x31dc00040e792a6 0x3ae4db800081d3 0x2076c9f70001) (w 0x180c00040ef9426 0x3ce653800081e3 0x200bc005002d 0x286c00040f59432))) (q (q (w 0x3ee512800081ef 0x207fc9030001 0xe7400041059472 0x4265468000820f) (w 0x2085ca3f0001 0xe8400041118a9a 0x4761298000822b 0x208fcddd0001)) (q (w 0x393400041238762 0x4ae1e280008253 0x2099cd510001 0x2b7c00041378ebe) (w 0x51e3ab8000827b 0x20a4c3cb0001 0x34ec000414d8526 0x5464f18000829f)))) (q (q (q (w 0x20a9c3d10001 0x14ac000415987a6 0x57e55a800082b7 0x20b0c2a50001) (w 0x2940004165963a 0x59e1dc8000814b 0x20b9c8650001 0x1400e40938126)) (q (w 0x7658f8000800b 0x20bbc1d70001 0xf8400041798c86 0x61615380008303) (w 0x2032c0650001 0x25ec00041878cfe 0x6760ff80008327 0x20cfc4af0001))) (q (q (w 0xfa400041a78656 0x6b644e80008357 0x20d9c8290001 0xfcc00041bb9742) (w 0x7065998000837f 0x20e4c4f90001 0xffc00041cf8712 0x756203800083a7)) (q (w 0x20ebcb970001 0xbc400041db83f6 0x2fe05f800083bb 0x20efc2810001) (w 0x574000406980d2 0x4c6098800082bb 0x20f0c6390001 0x104400041c7838e)))))) (q (q (q (q (q (w 0x7960f2800083c7 0x20a0c1410001 0x146c30c40018cd6 0x2a0f5cb83000e) (w 0x138c45040f981f2 0x7ac28d85fd04f2 0x26c3f641ed800e 0x146c0448a93032a)) (q (w 0x7ac0f6841b000e 0x18ac0ddc1eb0376 0xc9c1a541eb9156 0x9e407b89d083db) (w 0x57428d80c50c56 0x31601b81eb0376 0x1c207bc1350fa9 0x4940da4135806a))) (q (q (w 0x1ec06b81d906da 0x2e0c06280330172 0x146c0c981d882bb 0x10820aecb8302ba) (w 0x3c0ec419380f6 0x576276815d0377 0xa4445d83db081d 0x1ec04182af01ea)) (q (w 0x54407683df0c6e 0xcc2fe817704f2 0x39f40ae8015018a 0x18ac0df40f582ba) (w 0x45614b811483d7 0x360c08a876f0d75 0x382441d87af0136 0x106c00a87ed0bda)))) (q (q (q (w 0x18ac0b0851d03d6 0x30c208ac15d01ea 0x22410f819505aa 0x45410341eb8836) (w 0x1ffc525883a822b 0x3140b085ed14be 0x3d4315815d022a 0x7c600787ec822b)) (q (w 0x4560f88115040d 0x5dc01981e106b9 0x7020b0c62b02c2 0x3140b081f18a36) (w 0x5860ae80f5022a 0x34406b83130efd 0x56407681e103ca 0x1fe40f882790066))) (q (q (w 0x57408a80c502c2 0x7040378130818b 0x106c08a80c511ea 0x3160ae801501ea) (w 0x2fc28d87ed0381 0x1b40ae80c50256 0x10fc64940c5818a 0x18c40df40f58066)) (q (w 0x7b43c141158a3a 0x4ae3b480550dda 0x244098cb1b0b89 0x1c94197872c8123) (w 0x58608a80c482bb 0x62098c13100e1 0x1274062401982c2 0xf7c08a817682c3))))) (q (q (q (q (w 0x228208ac161018a 0x37c28e862d0326 0x6408a80c5000e 0x242003c0c50c62) (w 0x17f413c81651282 0x66003851b02c2 0x640a885b303a9 0x66062862d02c2)) (q (w 0x1c28d85fd1559 0x250409840078032 0x31431680068033 0x3e40af80d0800f) (w 0x110c330409182aa 0x27642e140c58222 0x98c5908c190882 0x23140ed80c51286))) (q (q (w 0x67c0af83530722 0x73c03b815902aa 0x24431b40df8c6e 0xba2048c00701be) (w 0x22a459084410922 0x1c35080770122 0x34546fb40918112 0x3aec470894b0b0a)) (q (w 0x5644548e1d1bfe 0x2040e680910d42 0x24435080348123 0x24e04981948123) (w 0x1e9a01ec6590079 0x37e3d886af01fa 0x110459087610b8d 0x1a8406d80351152)))) (q (q (q (w 0x11042e340f9800e 0x16c33c40fd8532 0x24dc2ce82ed0b62 0x11042e38b1b06d2) (w 0x63c2ae8249008e 0x1c31980fd032a 0x1a8403b80890122 0xd407c88a90066)) (q (w 0x16e35080b90d42 0x15644544077806e 0x22e2048c00700b6 0x1dc43b48773064e) (w 0x2afc6fb40f98f06 0x5746ff8ebb11c2 0x73401b813701a2 0x244019805b012e))) (q (q (w 0x25c09b40fd8d42 0x245a088c6a100b6 0x3aec4708df718b6 0xcc08880d11202) (w 0x1dc07e86310122 0x18d4005815480ef 0x292005c00301a2 0x2461b18247008e)) (q (w 0x1bb2052c07b1335 0x17dc3c187711272 0x104c0d3809281fb 0x317448a4093800e) (w 0x38746ff8ebb1bee 0x16c037803701a2 0x1c03480770126 0x1bc00541118d42)))))))) (q (q (q (q (q (q (q (w 0x6c01e80f8822b 0x14f42e384790b9a 0x1ec04180d10626 0x30c0ed8aad006a) (w 0xdc110874900de 0x1c08886310126 0xf602d80770d42 0x65413980b500cd)) (q (w 0x444102803d011e 0x16c03b86a1000e 0xf602d86a1022a 0x147c019808d03a5) (w 0x16e003803d00ba 0x61c1c0836702e9 0x2cc0b280e7032a 0x2240bb83df01de))) (q (q (w 0xe6c0d2827913d6 0x16c13c806783a6 0x16e003803d00ba 0x6540d6865102e5) (w 0x22428f8a350a82 0xf402d81a50066 0x41c1e1405d800e 0x8840c0808f07ba)) (q (w 0xf402d81a500ba 0x19c075405b800e 0xf402d82790c8a 0x2d243b6403d800e) (w 0x37ca02dc77d0ee6 0x43a02ec5f11186 0x2c0c57e40678be2 0xcc28f80070a7e)))) (q (q (q (w 0x1dc1bf8afc80ef 0x3d457e4077800e 0x17c402d408f80ee 0x42403b808f1286) (w 0x147c00f81950c5a 0x224003803d0066 0x18b408488f480ef 0xcc28f801f032a)) (q (w 0xf43178089000e 0x19c23a403380ee 0xcc03d808315fa 0x2141fb8afc8067) (w 0xcc003808100fa 0x65404a807480cf 0x1c74632872480eb 0x1de393872d14ba))) (q (q (w 0x21403e8a1f15f9 0x14fa047c00702b2 0x147c0038b2106fe 0x652047c08f15fa) (w 0x1d2049c1c703c6 0x1c049851f038a 0x1d604780670066 0x8845d6847915f9)) (q (w 0x54c042807d17c2 0xf431781bf02b2 0x1d402e80750066 0xcc0eb808f00ce) (w 0x156407e801a80cf 0x35c003806f006e 0x29457e407580ce 0x34a41018221175a))))) (q (q (q (q (w 0x1c0df80c30122 0x1f6019806700ea 0x1d403e806f00b9 0x115a03ec067006e) (w 0x1dcc00d861f0386 0x17c42f7810f0ee2 0x6fc0d580e90c5a 0x1f4037805d01ae)) (q (w 0xf40338075006e 0x2312019c033000e 0x313202ec297048e 0xb0c033cde5000a) (w 0x18bc1bd837f0036 0x1c019803d019a 0x231402b811680eb 0x8e12380230396))) (q (q (w 0x1dc06f88690695 0xbe40398023008e 0x2c2c30785d908ea 0xcb4220837d0b8e) (w 0x334317862d0282 0x1c01e85610342 0x31345b7805a8047 0x18b400d89c90bee)) (q (w 0x11a41dd8023039a 0xd4189834100ea 0xcc034862f01b6 0x1c01e8089032a) (w 0x1dc16589c88047 0x15e2fb805a808f 0x8e01980230171 0xdc4a185f70b5d)))) (q (q (q (w 0xdfc02e81370036 0xcc0d080970c5a 0x16e003803d019a 0xe0402382471311) (w 0x2c2c30784750036 0x1ec04180e1006e 0x734034862f0c5a 0xf4066804f012e)) (q (w 0xcc02d80070342 0x11e0118089032a 0xd4038806f0681 0x4da027c03d0c5e) (w 0x2b0c471405b812a 0x171c4a185cd1bca 0x18b40298083006e 0xcc02d80d10c5e))) (q (q (w 0x3fc003803d0ab2 0x11c0118033009e 0x14e1a08134809f 0x884556853d0149) (w 0x80c07f405d800e 0x250c02b801a80e7 0x14c039803700ba 0xf4317862d00de)) (q (w 0xcc02780470046 0x15b4287801e8047 0x2e402d81cd032a 0x842c2806f000e) (w 0x8c005802503d2 0x1a401e862f0c5a 0x6a00fc0070066 0x164221802180ce)))))) (q (q (q (q (q (w 0xf400f83770c5e 0xa417240238066 0x176c011800b12fe 0x18b4317801f04e6) (w 0xf4315803d0066 0xd34316897e8017 0xb8415b81b9002a 0x5140f582210452)) (q (w 0x69401e8c3105aa 0x77c005c0070016 0x6c2fb804c803f 0x9600580bf0047) (w 0x2c012801f02c5 0x304400b4007800e 0x4e445e834f03de 0x1bb2005c2b9046a))) (q (q (w 0x136c1d184c5029e 0x1dca00bca0b1692 0x1e0c00b801f8256 0x7a00bc769046a) (w 0x8d400b87711496 0x1a8200bc7830ed2 0x1db43be80170c5e 0x1c4ef8103000e)) (q (w 0x17c408781f50be2 0x2f6461840179706 0x31a00fc891056e 0x11d4018853d0106) (w 0x20fc30d819508ee 0x2b407181290136 0x5431b8025811a 0x2412014cafd002e)))) (q (q (q (w 0xa43168033802a 0xdac094403d802e 0x1c01e805f008f 0x18b431180170052) (w 0x1c09180298052 0x542bc403d802e 0xa401e87ec809f 0x6dc1c681fc8053)) (q (w 0x12a42d584470b0e 0x1004448850109fe 0x1794420882b102e 0xf633d8531046a) (w 0x292c262801d0f4d 0x543dc87a91692 0x8d401d801e803b 0xd2c08d8890803f))) (q (q (w 0x2b1c1a44053846a 0x7600f801c80af 0x1fbc3f38df90fed 0x7455182350bde) (w 0x14c3ed401d802a 0x1cd43f180150f46 0x7400385fb0a62 0x760148007002e)) (q (w 0x17b439d80531075 0x17ec00e89831c12 0xa40038017002a 0x5401e8904803b) (w 0x1c00b801d0bfa 0x33c370401d8052 0x208c2f0859f08f6 0xd243d9403d9026))))) (q (q (q (q (w 0x29c3704059802a 0x208c2f0859f007a 0x16201ec813013a 0x1cfc411803d158e) (w 0x543d9822f1092 0x11da02cc7dd000e 0x128412c80a70a76 0x16c09f86e080b7)) (q (w 0x8bc02c82b71862 0x1cfc41180070456 0x543d988490fba 0x16c37040599026) (w 0x2b1c15b82c91862 0x16401e834b069a 0x21243ee873f1046 0x2b6457a80150f66))) (q (q (w 0x7600b801d0f92 0x1fbc3fb873700a5 0x166316801c807b 0xce02c8033002d) (w 0x21043a18053109d 0x1c29880330bca 0x1642fe80590052 0x1cb200ec01d01ba)) (q (w 0x1c9438e8cb91362 0x5c00a87130052 0x18b4003801d0e4e 0x18ac00ec01d16a2) (w 0xc4c0e680708053 0xce046834b042a 0x8ac117813f00ad 0xff424740118022)))) (q (q (q (w 0x1554133894680a7 0x343c08e8e330e0e 0x1b9412b80a700ca 0x8cc11780111ada) (w 0x2414311829d0456 0x213c4158743002a 0x6bc0a140578bca 0x85c02cc283064a)) (q (w 0xa7402b834d0696 0x20ac3a18015120a 0x1c01d85e5109e 0x201a02bc5e5102e) (w 0x18f41d183a508c2 0x11ec383847706e2 0x190413385e1128e 0x3202dc82b0e86))) (q (q (w 0x343c71981570096 0x205c02d827d0aaa 0x363728007109e 0x35c0928167100d) (w 0x35b437280a7001a 0x8ac119822f0022 0x1d0c00a8905053a 0x210442788171056)) (q (w 0x147c5828a350bca 0xa4311801d00ae 0xd32006c007002e 0x346cd834b00b2) (w 0x544828007053a 0x213c40b882b0e86 0x18c400b80290bca 0xa433d400d803a))))))) (q (q (q (q (q (q (w 0x3601485fd001a 0x36006802916a1 0x48c00b862b0049 0x5c00385ef0036) (w 0x29ac1c78128803b 0x1ebc31580259642 0xa62f680151546 0xf40038bd91809)) (q (w 0x17bc2fd8007046a 0xa628f80290bda 0x17bc01480250fe1 0xac19a40258a3e) (w 0x3400e85ef004a 0x1a00ec62b002e 0x743f680170246 0x188c0238904803b))) (q (q (w 0x7400a800715b2 0x2340a44025802e 0x1a0201ec0070053 0x17943118b2108f6) (w 0x5c31183cd0c62 0x17f40068025003a 0xdc01e400d803a 0x36219800c802f)) (q (w 0x13200ec2e11861 0x3052012c00d0be2 0xf600680070092 0xadc44881c91545) (w 0x23404380a9055e 0x10cc012800d000e 0x11e350862b004b 0x2a41f58bdb028d)))) (q (q (q (w 0x34003808d0266 0x39c56e4049808e 0xd943158a3d0316 0x4340bd84f30682) (w 0x10e403c8127128a 0x2634079803f087e 0x1a144c38ba90766 0x15e1b08b828097)) (q (w 0x13a02cc0a90019 0x28d410a820f0ea2 0x73401881950366 0xfc0258bdb0102) (w 0x4b4099808d0056 0x34003862b00b2 0x11c0038029004a 0x1fc006806d0092))) (q (q (w 0xf40b480e4804b 0xa657e8025001a 0x2e0a01ec1691539 0xa457e8025057e) (w 0xc45ed8a22807f 0x4cc040860d0152 0x94006803f011a 0x1c28f8056807f)) (q (w 0xfe57e8029007e 0x2bc32d89a303b9 0x34012803d000e 0x1b4014803f15fa) (w 0xadc6d7400d801a 0xa64488006804b 0x1ea43688c3904b9 0x2124008834c807b))))) (q (q (q (q (w 0x1f7437088230e7e 0x234201fc8911026 0x7340f7828308da 0x366c10a834b02fa) (w 0x8d4298800d0076 0xaf43b64047800e 0x11c28340498da6 0x1c01e803f0092)) (q (w 0x340b7801b18e6 0x22a42fd862b12fe 0x5bc080800d02de 0x2244766403f801a) (w 0x5044bf8007007e 0x19cc29a4047801a 0xec1d484ed0ef2 0x1c0068141046a))) (q (q (w 0xaf438740498092 0x11c76680490d92 0x76401f8b89007e 0x18c47644047807e) (w 0x11c76680071122 0x18b454b4049807e 0x11c01f8ecd0092 0x2a5201fc03f0376)) (q (w 0x9e428c8921020a 0xb6c2884047801a 0x17cc31587a50282 0x5dc3d487af1d86) (w 0xfc023800d03ca 0x7340f0404992fe 0x6240cb83410432 0x2dc07780010316)))) (q (q (q (w 0x2ca025c007001a 0x73410c819702e6 0xadc1a4831301da 0x340bb803b0096) (w 0x1caa02bc047000e 0xa4393862b07da 0x50202cc71d008e 0xd3c393405b9122)) (q (w 0x3104000862b0626 0x12402b8059056e 0xfc003800d12fe 0x11c3168ec28093) (w 0x228202bc03f0092 0xadc44881410c5a 0x5dc003803b0096 0xa43934059801a))) (q (q (w 0x1640c680298c62 0x124318804700ae 0x309c3704059807e 0x1c0bb803b0276) (w 0x384c00681e1039a 0xc31680571b4a 0x11c024863100b2 0x1e9a01fc00d007e)) (q (w 0x2cdc1b8847b10a2 0x3400383c70a02 0x1243158c388093 0x1ec43d4891511c6) (w 0x1e8c3898c4f007e 0x268202bc97f000e 0x1dec3c187730ce6 0x340a0823512ee)))))) (q (q (q (q (q (w 0x1d0c0084059800e 0x17ac6e7882b0dca 0x1e04453877080bb 0x37fc02e86cd01aa) (w 0x3402c862b122e 0x304c0a04059800e 0x15c4bf800d000e 0x2384315876d0da6)) (q (w 0x15c4bf803f00b2 0xb240e8813e80b3 0x1dcc008834d042a 0x1dd44ef876d0d9a) (w 0x379453a85f70e5e 0x1c01f80590036 0x2fea02cc05712fe 0x1c7c385872d0022))) (q (q (w 0x32b4541814080bb 0x1c3a02fc00d000e 0x1b2438b871d00ba 0x1c4bf805700b2) (w 0x25dc318814080af 0x1dc202cc00d000e 0x1e0c06a8055037a 0x16600680590ef6)) (q (w 0x1ca402c862d11c1 0x2e6a02cc057007e 0x1543768de50cbe 0x6c47188a90bee) (w 0xb4402b800700b2 0x1b2415e802880b3 0x1c4c387827f0e1e 0x3ba014c05700b2)))) (q (q (q (w 0x224410b82b7032e 0x15e0068007046a 0x1bc43d384c501b1 0x12345218a3b09fa) (w 0x12461c862b0f6e 0xfc3d486d10f62 0x5dc003803b03ca 0x126014897f001a)) (q (w 0x12a02cc00d04a9 0x18ac02c851b136a 0xfc02480570282 0x5dc003803b04f2) (w 0x126014897f001a 0x1e942f487df0079 0x44019403d8092 0x79437088131046))) (q (q (w 0xec01e805702fe 0xa44bf800d02ee 0x522008c62b000e 0x28ec0688e430086) (w 0x4424288f31486 0x9e4003803f0092 0x3401481e512fe 0x3402f81768023)) (q (w 0x340f2871d0c56 0x1ba42dc813c8067 0xcc39585bf1756 0x1c74364800d03ca) (w 0x32b454187268067 0x1c7401988fd0c56 0x1c0f280110e26 0x340148177007e))))) (q (q (q (q (w 0x143c52c87a68023 0xf60b380068067 0x15bc28781cd0031 0x21dc1d2858514b2) (w 0x794316803d0f4e 0x340bb82790f62 0x6601f80290022 0x340bb801f000d)) (q (w 0x18b462f8890803f 0x18c40a08019003e 0x3413c8007001e 0x4201ec0110052) (w 0x18c4723403f8c5a 0x17a405d4049803e 0x4401f8049074e 0x4600c8029007a))) (q (q (w 0xf4008803f11f9 0x66006824a8023 0x12fa014c045084d 0x144400780450c7e) (w 0x1e8c00681410f72 0x197201ec62b001e 0x1234007800d0052 0x1b44008803d0f6e)) (q (w 0x1840a640298f52 0xf600680070182 0xa6316802911c5 0x245201fc69f0035) (w 0x72400840298052 0x2a40c240498052 0x27c2022c00d008a 0x70202bc029008e)))) (q (q (q (w 0x1ec40f280450066 0x4400687b300ae 0x1243d280290f46 0x30432e40338c56) (w 0x114054818500c2 0x123400680290022 0x1b443d480330f6e 0x1edc0e4825e8067)) (q (w 0x4401480330c5a 0x4400c84208053 0xce00880ab001a 0x11600685190195) (w 0x12636c8c130ee5 0x15e019804503b1 0x6541b2856113a5 0x146406480310eca))) (q (q (w 0x15c0ec8519089a 0x16a019c00d0066 0x1c014800d001e 0xcc31b40578582) (w 0x16600788908067 0x1e0c2fc8ac7069d 0xaf4164872f0eea 0x5040078467000e)) (q (w 0x159436f405d801a 0x1c02c805d0dce 0x14c400681410bf6 0x50400780070092) (w 0x2a040148033001a 0xa40068141001e 0xaf470f4049800e 0x504024804d00b2))))))))) (q (q (q (q (q (q (q (w 0x3400380290022 0x209c2fb86cc8093 0xf40a5822503ce 0x12400d80330022) (w 0xcc45480570067 0x1a5402640338c56 0x18b400880330242 0xcc0b580108067)) (q (w 0x92019c011009a 0x1c0c282af00c2 0xa4019800d04f2 0xcc00880a90022) (w 0xf661080c0804b 0x1260198011004a 0x614030894701a1 0x9e409080af18be))) (q (q (w 0x18ac450800d03ca 0x1b40a44057808e 0x1660068279000e 0x124014801100ae) (w 0xcc008803d0066 0x11c1de40298c62 0x940978059000e 0x4600880330052)) (q (w 0x441ef81771d99 0x25ac36c4025801a 0xbec4168183141a 0x2c8423d800d0d2e) (w 0x20b41ef817705d6 0x11ec006869705f6 0x304c38740299642 0x1bd411a80290d92)))) (q (q (q (w 0x2c840a082fb08f6 0x5dc003882d0d2e 0xa6006801107be 0x32a019c5190cf9) (w 0x1aac10683a3158a 0x9bc5d584ef0dda 0x1df43b9877b0f06 0xf7c0bb83b50d9a)) (q (w 0xa4471800d0066 0x3400883df02ee 0x1e0c32f86ec8067 0x5dc2fb877d00aa) (w 0x238c003800d07be 0x5dc014801b0066 0x84006801107be 0x441ef81770052))) (q (q (w 0x22014c62b001a 0x191a004c011001a 0x5dc00480338a36 0xa4006801107be) (w 0x9601480248013 0xd2c56381b104ed 0x304c003403d846a 0xb2401e87728093)) (q (w 0x1c11a834d0256 0x6d402487750e5e 0xf7c0bb836d1c3e 0x7640a0800d0022) (w 0x441ef8177004a 0x18ac0048029001a 0xf7c0bb89150013 0x205a012c00d0022))))) (q (q (q (q (w 0x22a401780410352 0xa600683df02ee 0x9400482c100b5 0x1c00683df02ee) (w 0x18c4507403d8022 0x1b0c020c41d12de 0x1aaa024cb210bd6 0x321c01e80490082)) (q (w 0x1c20680250582 0xf7c0bb88a91642 0x440048029001a 0xf7c0bb80091202) (w 0x24455800d0022 0x3400883df02ee 0x3c080897e8013 0x441ef81770012))) (q (q (w 0x2a2c1da4009801a 0xf7c0bb8009009a 0x3b22007c00d0022 0x1347658e1f1826) (w 0xf7c0bb80070c56 0x3400780090022 0xf7c0bb800f1156 0xb42004c011001a)) (q (w 0x2400683df02ee 0x5bc45440098022 0x2400a800d0c5e 0x463178008801f) (w 0x2400a80259156 0x18d4004400f801e 0x1a241188556807b 0x2cfc33185390b52)))) (q (q (q (w 0x16143fa80f70802 0x292c03586d68083 0x126003803b001a 0x97400d80d5063d) (w 0x10202bc00d0802 0x5435a8dff0bd6 0x1b9c02486d88083 0x18cc29881410082)) (q (w 0x1c0048051001a 0x4400780151152 0x2400a88e10012 0x1dc201ec03d0022) (w 0x1543768abf005e 0x1dec3be80570ee6 0x1db436687810f06 0x440078015007a))) (q (q (w 0x240400680090c66 0x22ac0088009002a 0x3e00480150022 0x37fc0148a3b1bed) (w 0x14c418e80150d6a 0x2400786350c5e 0x3e0048015004a 0x3c09080110d29)) (q (w 0x2400a800f009a 0x26004801505a2 0x22007c0270f45 0x3c3d94011848a) (w 0x11400881d8801f 0x11445540118c6e 0x3408580110c56 0x3b2c4bb89748023)))))) (q (q (q (q (q (w 0x960068141000e 0x277c3bc86730499 0x50427680250ed2 0x966af8007001a) (w 0x1c9c448819b0015 0x1c7c389870f0e46 0x340b7400b8e16 0xd32013c0110042)) (q (w 0x5c2014c2170542 0xf63548239006a 0xa4015802d1212 0x8d40ec800d0012) (w 0x23c2016c0071d92 0xd340cc8323064a 0x2c400382170696 0xf44fc40418012))) (q (q (w 0x17ec00480410056 0x1dd43978007001a 0x3b3411a802d0ef2 0x7641b68ec9004a) (w 0x9c0058027000e 0x37fa005c569000e 0x37dc20688e11496 0x1c45489171c3a)) (q (w 0x22ac0058011001a 0x27c3ad400b8016 0x4600682790012 0x18ac005c00b0c6e) (w 0x9401388aa804b 0x164c5ce804e804b 0x414694819d0062 0x12c15b82dd05a6)))) (q (q (q (w 0x5dc00480070076 0x2c00680470c56 0x18ac0238de7004a 0x18b4005c00b004a) (w 0x940068450804b 0xe5a013c0251156 0xae00680090882 0x9401381131155)) (q (w 0x3b0a005c00b001a 0xc407d820b173a 0xb4c0758d29033a 0xec02582b705ba) (w 0x1c00681770012 0x446f38011008e 0xb44005c00b008e 0x9604f80088023))) (q (q (w 0x2cc1578191089d 0x9e40f08031004a 0xc0088009001a 0x238a005c00d0016) (w 0x18ac004800f06de 0x341e484be801f 0x3c47180118086 0x1a007cecd0f52)) (q (w 0x38dc63f40278cda 0x50401387db05b2 0x24006836f087a 0xdbc3e94027876a) (w 0x8d41128dcf0036 0x2400380271026 0x441da40278c56 0x2c0078033004e))))) (q (q (q (q (w 0xd2c08d834c801f 0x8d4298872f0bf6 0x1dec3be8783000e 0xe2008c7690c56) (w 0x2c0078011001a 0x24250802a801f 0x1c5a007c00f0042 0x32b4472836f1506)) (q (w 0x1c00487270e5a 0x2c007871d0e26 0x3c3878d5d0c56 0xa2008c915001f) (w 0x25dc11a88e100c6 0x2400888a91c3a 0x287a008c007001e 0x2400680a10882))) (q (q (w 0x2e0433980219152 0x1da43b987810efa 0x46003800f0022 0x16c426285830511) (w 0x251a013c39f097e 0x38cc1938a4303e6 0x9c06b80431ace 0xbc3a1882b1bfe)) (q (w 0xfec1fe83f90452 0x23846e7803b097a 0x440038915122e 0x9e006843d001e) (w 0x9c59082fb0651 0x3c4548009001a 0x9e007800d01a6 0x1a0404e844500a5)))) (q (q (q (w 0x20ac26584b307ca 0x2c4003803b074a 0xa62f584670012 0xa44708a871641) (w 0x3aec6fb8dff0996 0x2c013800f122e 0x462014c00f1152 0x1aac06b816d0116)) (q (w 0x243b68a311792 0x342d182270996 0xc9c37688a90ee2 0x1dc426586070626) (w 0x1dcc3bd87810f06 0x4401380290ed2 0x3c455800f0016 0x2032007c00f1202))) (q (q (w 0x1400d4011801a 0x18ac4a18ca3000b 0x12c0d1831302b6 0xb8400e8ed10002) (w 0x5dc01d82790012 0x340f28017000e 0x2f200dc00b001e 0x34740c2863b1176)) (q (w 0x3413c8009014e 0x740028e42803b 0x2c0f280170036 0x351a002c00d001e) (w 0xc4c003834b046a 0x3400482e10002 0x4447e40018e26 0x120400e8718802f))))))) (q (q (q (q (w 0x79438d872b1476 0x1c74000800d002e 0x6005800f000a 0x94059400585a2) (w 0x340038219032e 0xb74078400f839a 0x5e004800d02f2 0x4a00dc00d0279)) (q (w 0x40058005002e 0xec08f801a8027 0x5dc0f08013001e 0x1c0008003000a) (w 0x163168001801a 0x22a4004849b0055 0x391a002c0050002 0x4316803f003e))) (q (q (w 0x35c49a4013800a 0x5040c28475003e 0x4c24d80a70022 0xf7c00580010012) (w 0x2e006800502ee 0xc0f0800f0009 0xec00086310016 0x340028177000e)) (q (w 0x2cc29e80ea8007 0x126c0538d1d161e 0x18b400682790012 0x4002862d11fa) (w 0x18b40018de70006 0x6401140018002 0x1b40a640038002 0xc000800d000e)))) (q (q (q (w 0x41db80088007 0x18dc00181d9001a 0x404c80031712 0x1b40c240038012) (w 0x3400080030146 0xe31780018012 0x36a002c2c70001 0xdc0068035018a)) (q (w 0x292c6fb40078006 0x50435a8dff11c2 0x1c00a800d000a 0x431980030002) (w 0x82002c00105c6 0x40028003002a 0xc65880008007 0x10c6a))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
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
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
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
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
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
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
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
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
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
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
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
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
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
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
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
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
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
  intro h59 h67 h69 h73 h95 h126 h128 h143
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u143 := posOk (f:=f) (i:=143) ((endpointIff z 14 (by decide)).mpr h143)
  have u1 := Z1
  have u65 := Z2
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u9 := (R u73 Z406 73)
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
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u205 := (R u143 Z3460 143)
  have u208 := (R u143 Z3462 143)
  have u212 := (R u143 Z3464 143)
  have u213 := (R u143 Z3465 143)
  have u215 := (R u143 Z3467 143)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u181 := (R Z3808 u214 214)
  have u211 := (R u212 Z3830 212)
  have u184 := (R Z3831 u214 214)
  have u188 := (R Z3863 u214 214)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3878 u214 214)
  have u206 := (R u205 Z3881 205)
  have u2 := Z3893
  have u66 := Z3894
  have u136 := (R Z3392 u206 206)
  have u140 := (R Z3432 u206 206)
  have u142 := (R Z3451 u206 206)
  have u151 := (R Z3540 u211 211)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have good : Claims4 f s2574519 := ⟨⟨⟨⟨⟨⟨(R u1 Z10 1),Z4128,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u82 Z1109 82),Z2019,(R u59 Z3081 59)⟩,⟨(R u73 (R u65 Z449 65) 73),(R u18 Z1293 18),Z2229,Z3773⟩,⟨Z702,Z1478,(R (R (R Z2460 u47 47) u64 64) u176 176),Z3956⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R Z1794 u67 67) u97 97),(R (R Z2752 u119 119) u125 125),Z4048⟩⟩,⟨⟨⟨Z287,Z4144,Z287,Z287⟩,(R (R Z1177 u95 95) u119 119),Z2053,Z3197⟩,⟨(R u73 Z542 73),(R u59 Z1350 59),Z2259,Z3868⟩,⟨Z724,Z1510,(R u34 (R u18 Z2551 18) 34),Z3974⟩,⟨Z950,(R u98 Z1840 98),Z2859,Z4065⟩⟩,⟨⟨⟨Z336,Z4160,Z336,Z336⟩,Z1211,(R u73 Z2106 73),Z3328⟩,⟨Z605,Z1404,(R (R Z2326 u111 111) u125 125),Z3915⟩,⟨Z786,(R Z1552 u126 126),(R (R Z2642 u119 119) u123 123),Z4011⟩,⟨(R u82 Z1007 82),(R u34 Z1910 34),Z2958,Z4085⟩⟩,⟨⟨Z395,Z1235,(R u98 Z2161 98),Z3613⟩,⟨Z634,Z1430,Z2359,Z3936⟩,⟨Z808,(R u34 (R u1 Z1669 1) 34),Z2682,Z4031⟩,⟨Z1064,Z1971,(R Z3016 u126 126),Z4112⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R Z4132 u126 126),(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z1119 82),Z2028,Z3091⟩,⟨Z459,(R u18 Z1306 18),Z2240,Z3799⟩,⟨Z709,(R Z1494 u95 95),(R u128 Z2478 128),(R Z3960 u126 126)⟩,⟨(R u82 Z906 82),(R u34 Z1810 34),Z2762,Z4053⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4148,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,Z1182,Z2059,(R (R (R Z3201 u61 61) u64 64) u190 190)⟩,⟨(R u73 Z550 73),Z1381,Z2268,Z3900⟩,⟨(R (R Z774 u95 95) u111 111),Z1525,(R u98 (R u82 Z2577 82) 98),Z3978⟩,⟨(R (R Z966 u67 67) u81 81),Z1875,(R (R (R Z2883 u55 55) u64 64) u184 184),Z4070⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),(R Z4164 u126 126),(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,Z1215,(R u34 Z2131 34),Z3491⟩,⟨Z611,Z1411,Z2331,Z3919⟩,⟨Z790,(R (R (R Z1629 u31 31) u64 64) u160 160),Z2652,Z4018⟩,⟨(R u82 Z1011 82),(R u98 Z1932 98),(R Z2962 u123 123),Z4097⟩⟩,⟨⟨Z401,Z1262,(R u59 Z2173 59),Z3637⟩,⟨(R u73 Z650 73),Z1440,Z2370,Z3940⟩,⟨Z812,(R u98 Z1739 98),Z2700,Z4035⟩,⟨(R (R Z1075 u69 69) u81 81),(R (R (R Z1984 u47 47) u55 55) u167 167),(R u63 (R u59 Z3024 59) 63),Z4116⟩⟩⟩,⟨⟨⟨⟨Z185,Z4136,Z185,Z185⟩,Z1129,Z2040,(R u128 Z3110 128)⟩,⟨(R u73 Z491 73),(R u82 Z1325 82),Z2250,Z3847⟩,⟨Z716,(R (R Z1499 u95 95) u125 125),Z2499,Z3965⟩,⟨(R u82 Z912 82),(R u98 Z1826 98),Z2782,Z4057⟩⟩,⟨⟨⟨Z310,(R Z4152 u126 126),Z310,Z310⟩,Z1189,Z2091,(R u128 (R u127 Z3298 127) 128)⟩,⟨Z565,(R Z1391 u123 123),Z2276,Z3904⟩,⟨Z778,Z1532,Z2594,Z3985⟩,⟨(R u18 Z974 18),Z1886,(R Z2908 u119 119),Z4074⟩⟩,⟨⟨Z380,Z1222,(R u34 Z2137 34),Z3498⟩,⟨Z615,Z1421,Z2339,Z3925⟩,⟨Z794,(R u128 Z1645 128),Z2665,Z4023⟩,⟨Z1027,(R u98 Z1942 98),Z2972,Z4104⟩⟩,⟨⟨Z405,Z1268,Z2211,Z3644⟩,⟨(R u73 Z657 73),Z1445,(R Z2380 u126 126),Z3946⟩,⟨Z816,Z1746,(R (R (R Z2726 u55 55) u61 61) u181 181),Z4040⟩,⟨(R u18 Z1087 18),(R (R Z2005 u111 111) u119 119),(R u63 (R u59 Z3031 59) 63),Z4120⟩⟩⟩,⟨⟨⟨⟨(R u1 Z207 1),(R Z4140 u126 126),(R u1 Z207 1),(R u1 Z207 1)⟩,(R (R (R Z1155 u31 31) u55 55) u151 151),Z2044,(R u128 Z3115 128)⟩,⟨(R Z511 u66 66),(R u82 Z1332 82),Z2255,Z3855⟩,⟨Z720,Z1503,Z2525,Z3970⟩,⟨Z924,(R u98 Z1836 98),(R Z2800 u126 126),Z4061⟩⟩,⟨⟨⟨Z318,Z4156,Z318,Z318⟩,Z1197,(R u73 Z2097 73),Z3317⟩,⟨Z598,Z1395,(R (R (R Z2302 u47 47) u61 61) u173 173),Z3909⟩,⟨Z782,(R Z1548 u126 126),Z2624,Z3997⟩,⟨(R u82 Z997 82),(R (R Z1903 u69 69) u97 97),Z2922,(R Z4078 u126 126)⟩⟩,⟨⟨Z385,Z1228,(R u98 Z2154 98),Z3525⟩,⟨Z621,Z1426,Z2344,Z3931⟩,⟨Z804,(R Z1653 u95 95),Z2678,Z4027⟩,⟨Z1048,(R u98 Z1949 98),Z2994,Z4108⟩⟩,⟨⟨(R u73 (R u65 Z441 65) 73),(R u73 Z1277 73),(R (R Z2222 u111 111) u123 123),Z3697⟩,⟨Z671,(R (R (R Z1469 u31 31) u61 61) u157 157),Z2450,Z3951⟩,⟨Z821,Z1777,(R (R Z2747 u119 119) u125 125),Z4044⟩,⟨(R u18 Z1095 18),Z2011,(R u59 Z3042 59),Z4124⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4129,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u82 Z1113 82),Z2020,Z3085⟩,⟨(R u73 (R u65 Z450 65) 73),(R u18 Z1299 18),Z2230,Z3774⟩,⟨Z703,Z1479,(R (R Z2461 u64 64) u176 176),Z3957⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R Z1795 u67 67) u97 97),Z2753,(R Z4049 u126 126)⟩⟩,⟨⟨⟨Z288,Z4145,Z288,Z288⟩,(R (R Z1179 u95 95) u119 119),Z2055,(R (R (R Z3198 u61 61) u64 64) u190 190)⟩,⟨Z544,Z1369,Z2262,Z3895⟩,⟨(R Z771 u95 95),Z1513,(R u34 (R u18 Z2557 18) 34),Z3975⟩,⟨Z952,Z1852,Z2872,Z4067⟩⟩,⟨⟨⟨Z346,(R Z4161 u126 126),Z346,Z346⟩,Z1212,(R u73 Z2109 73),Z3352⟩,⟨Z606,Z1406,(R (R Z2328 u111 111) u125 125),Z3916⟩,⟨Z787,Z1606,(R (R Z2645 u119 119) u123 123),Z4013⟩,⟨(R u82 Z1008 82),(R u34 Z1916 34),(R (R Z2959 u123 123) u125 125),Z4091⟩⟩,⟨⟨Z398,Z1242,(R u98 Z2163 98),Z3632⟩,⟨(R u73 Z645 73),Z1432,Z2362,Z3937⟩,⟨Z809,(R u34 (R Z1729 u2 2) 34),Z2696,Z4032⟩,⟨(R (R Z1070 u69 69) u81 81),(R (R (R Z1979 u47 47) u55 55) u167 167),(R Z3017 u126 126),(R Z4113 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4133,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z1120 82),Z2031,(R (R Z3097 u64 64) u188 188)⟩,⟨(R u73 Z486 73),(R u82 Z1316 82),Z2241,Z3800⟩,⟨Z711,(R (R Z1495 u95 95) u125 125),(R u128 Z2480 128),Z3961⟩,⟨(R u82 Z907 82),(R u34 Z1811 34),Z2767,Z4054⟩⟩,⟨⟨⟨Z300,Z4149,Z300,Z300⟩,Z1184,Z2064,(R u128 (R u127 Z3295 127) 128)⟩,⟨(R u73 Z551 73),(R Z1388 u95 95),Z2269,Z3901⟩,⟨(R (R Z775 u95 95) u111 111),Z1527,(R u98 (R u82 Z2583 82) 98),Z3979⟩,⟨Z970,Z1877,(R (R (R Z2884 u55 55) u64 64) u184 184),Z4071⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),Z4165,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,Z1216,(R u34 Z2132 34),Z3493⟩,⟨Z612,Z1412,Z2332,Z3922⟩,⟨Z791,(R (R (R Z1630 u31 31) u64 64) u160 160),Z2653,Z4019⟩,⟨Z1021,(R u98 Z1936 98),(R (R Z2964 u123 123) u125 125),Z4099⟩⟩,⟨⟨Z402,(R u73 Z1264 73),(R u59 Z2178 59),Z3639⟩,⟨(R u73 Z651 73),Z1442,(R Z2376 u126 126),Z3943⟩,⟨Z813,(R u98 Z1740 98),(R (R (R Z2721 u55 55) u61 61) u181 181),Z4036⟩,⟨Z1076,Z1985,(R u63 (R u59 Z3025 59) 63),Z4117⟩⟩⟩,⟨⟨⟨⟨(R (R Z190 u66 66) u67 67),Z4137,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,(R (R (R Z1151 u31 31) u55 55) u151 151),Z2041,Z3112⟩,⟨(R u73 Z492 73),(R u82 Z1328 82),Z2252,Z3848⟩,⟨Z717,Z1500,Z2511,Z3966⟩,⟨(R u82 Z914 82),(R u98 Z1827 98),Z2783,Z4058⟩⟩,⟨⟨⟨Z314,Z4153,Z314,Z314⟩,Z1190,Z2093,(R u128 (R u127 Z3299 127) 128)⟩,⟨(R Z588 u140 140),(R (R Z1392 u95 95) u123 123),(R (R (R Z2297 u47 47) u61 61) u173 173),Z3906⟩,⟨Z779,Z1534,(R u59 Z2596 59),Z3987⟩,⟨(R u18 Z981 18),Z1892,Z2912,Z4075⟩⟩,⟨⟨Z382,Z1224,(R u98 Z2145 98),Z3506⟩,⟨Z616,Z1423,Z2341,Z3928⟩,⟨Z795,(R u128 Z1647 128),Z2666,Z4024⟩,⟨Z1038,(R u98 Z1943 98),Z2977,Z4105⟩⟩,⟨⟨(R u73 (R u65 Z434 65) 73),(R u73 Z1271 73),(R (R Z2217 u111 111) u123 123),Z3661⟩,⟨Z660,Z1446,(R Z2381 u126 126),Z3947⟩,⟨Z817,Z1751,Z2733,Z4041⟩,⟨(R u18 Z1088 18),(R (R Z2008 u111 111) u119 119),(R u63 (R u59 Z3035 59) 63),Z4121⟩⟩⟩,⟨⟨⟨⟨(R u1 Z211 1),Z4141,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1156,Z2046,(R u128 Z3116 128)⟩,⟨Z512,Z1337,Z2256,Z3856⟩,⟨Z721,Z1504,(R (R Z2537 u81 81) u97 97),Z3971⟩,⟨Z935,(R u98 Z1837 98),(R Z2801 u126 126),Z4062⟩⟩,⟨⟨⟨Z320,(R Z4157 u126 126),Z320,Z320⟩,Z1200,(R u73 Z2100 73),Z3318⟩,⟨Z599,Z1399,Z2311,Z3912⟩,⟨Z783,(R Z1549 u126 126),Z2630,Z4005⟩,⟨(R u82 Z998 82),(R (R Z1904 u69 69) u97 97),Z2946,Z4079⟩⟩,⟨⟨Z386,Z1230,(R u98 Z2157 98),Z3553⟩,⟨Z622,Z1427,Z2345,Z3933⟩,⟨Z805,(R u34 (R u1 Z1663 1) 34),Z2679,Z4028⟩,⟨Z1051,(R u98 Z1950 98),Z2995,Z4109⟩⟩,⟨⟨(R u73 (R u65 Z443 65) 73),(R u73 Z1280 73),Z2223,Z3726⟩,⟨(R Z694 u142 142),(R (R (R Z1470 u31 31) u61 61) u157 157),(R (R (R Z2456 u47 47) u64 64) u176 176),Z3952⟩,⟨Z829,Z1778,(R (R Z2748 u119 119) u125 125),Z4045⟩,⟨(R u82 Z1103 82),Z2013,Z3071,Z4125⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u9 9),Z4130,(R (R (R u1 Z18 1) u2 2) u9 9),(R (R (R u1 Z18 1) u2 2) u9 9)⟩,(R u82 Z1114 82),Z2021,Z3086⟩,⟨(R u73 (R u65 Z452 65) 73),(R u18 Z1302 18),Z2233,Z3793⟩,⟨Z706,Z1481,(R u128 Z2473 128),Z3958⟩,⟨(R u18 Z890 18),(R (R Z1796 u67 67) u97 97),Z2755,Z4050⟩⟩,⟨⟨⟨Z289,Z4146,Z289,Z289⟩,(R (R Z1180 u95 95) u119 119),Z2056,(R (R (R Z3199 u61 61) u64 64) u190 190)⟩,⟨Z545,Z1370,Z2265,Z3896⟩,⟨(R Z772 u111 111),Z1515,(R u34 (R u18 Z2560 18) 34),Z3976⟩,⟨Z961,Z1866,(R (R (R Z2880 u55 55) u64 64) u184 184),Z4068⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z4162,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,Z1213,(R u34 Z2119 34),Z3488⟩,⟨Z607,Z1407,Z2329,(R Z3917 u126 126)⟩,⟨Z788,Z1617,(R (R Z2646 u119 119) u123 123),(R Z4015 u126 126)⟩,⟨(R u82 Z1009 82),(R u34 Z1918 34),(R (R Z2960 u123 123) u125 125),Z4093⟩⟩,⟨⟨Z399,Z1248,Z2166,Z3633⟩,⟨Z647,Z1436,Z2364,Z3938⟩,⟨Z810,(R u98 Z1735 98),Z2697,(R Z4033 u126 126)⟩,⟨(R (R Z1072 u69 69) u81 81),(R (R (R Z1982 u47 47) u55 55) u167 167),(R u63 (R u59 Z3019 59) 63),Z4114⟩⟩⟩,⟨⟨⟨⟨(R Z165 u2 2),Z4134,(R Z165 u2 2),(R Z165 u2 2)⟩,(R u82 Z1121 82),Z2033,(R u128 Z3108 128)⟩,⟨(R u73 Z488 73),(R u82 Z1319 82),Z2242,Z3813⟩,⟨Z713,(R (R Z1496 u95 95) u125 125),(R Z2483 u111 111),Z3963⟩,⟨(R u82 Z909 82),(R u34 Z1813 34),Z2768,Z4055⟩⟩,⟨⟨⟨Z308,Z4150,Z308,Z308⟩,Z1186,Z2076,(R u128 (R u127 Z3296 127) 128)⟩,⟨(R u73 Z554 73),(R (R Z1389 u95 95) u123 123),Z2270,Z3902⟩,⟨(R (R Z776 u95 95) u111 111),Z1528,(R u98 (R u82 Z2586 82) 98),(R Z3980 u126 126)⟩,⟨(R u18 Z971 18),Z1880,(R u128 Z2900 128),Z4072⟩⟩,⟨⟨⟨Z353,(R Z4166 u126 126),Z353,Z353⟩,Z1217,(R u34 Z2134 34),Z3495⟩,⟨Z613,Z1413,Z2333,Z3923⟩,⟨Z792,(R (R (R Z1631 u31 31) u64 64) u160 160),Z2654,Z4020⟩,⟨Z1023,(R u98 Z1937 98),Z2965,(R Z4101 u126 126)⟩⟩,⟨⟨Z403,Z1265,Z2198,Z3641⟩,⟨Z654,Z1443,(R Z2378 u126 126),Z3944⟩,⟨Z814,(R u98 Z1742 98),(R (R (R Z2722 u55 55) u61 61) u181 181),Z4038⟩,⟨(R u18 Z1077 18),Z1988,(R u63 (R u59 Z3029 59) 63),Z4118⟩⟩⟩,⟨⟨⟨⟨(R (R Z191 u66 66) u67 67),Z4138,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,(R (R (R Z1153 u31 31) u55 55) u151 151),Z2042,Z3113⟩,⟨Z497,(R u82 Z1329 82),Z2253,Z3849⟩,⟨Z718,Z1501,Z2512,Z3967⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R u98 Z1828 98),Z2789,Z4059⟩⟩,⟨⟨⟨Z315,Z4154,Z315,Z315⟩,Z1191,(R u73 Z2094 73),(R u128 (R u127 Z3300 127) 128)⟩,⟨Z593,(R (R Z1393 u95 95) u123 123),(R (R (R Z2299 u47 47) u61 61) u173 173),Z3907⟩,⟨Z780,Z1538,(R u59 Z2603 59),Z3993⟩,⟨(R u18 Z983 18),(R (R Z1900 u69 69) u97 97),(R u59 Z2914 59),Z4076⟩⟩,⟨⟨Z383,Z1225,(R u98 Z2148 98),Z3517⟩,⟨Z617,Z1424,Z2342,Z3929⟩,⟨Z796,(R u128 Z1650 128),Z2670,Z4025⟩,⟨Z1044,(R u98 Z1944 98),Z2978,Z4106⟩⟩,⟨⟨(R u73 (R u65 Z437 65) 73),(R u73 Z1273 73),(R (R Z2219 u111 111) u123 123),Z3665⟩,⟨(R u73 Z663 73),Z1447,Z2435,Z3949⟩,⟨Z818,Z1763,Z2736,Z4042⟩,⟨(R u18 Z1089 18),(R (R Z2009 u111 111) u119 119),(R u63 (R u59 Z3036 59) 63),Z4122⟩⟩⟩,⟨⟨⟨⟨(R u1 Z212 1),Z4142,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1161,Z2047,Z3117⟩,⟨(R u73 Z539 73),Z1341,Z2257,Z3857⟩,⟨Z722,Z1507,(R (R Z2538 u81 81) u97 97),Z3972⟩,⟨Z941,(R u98 Z1838 98),(R Z2804 u126 126),Z4063⟩⟩,⟨⟨⟨Z334,Z4158,Z334,Z334⟩,Z1202,Z2102,Z3325⟩,⟨Z601,Z1400,(R (R Z2323 u111 111) u125 125),Z3913⟩,⟨Z784,(R Z1550 u126 126),Z2636,Z4007⟩,⟨(R u82 Z999 82),Z1905,Z2947,Z4081⟩⟩,⟨⟨Z391,Z1231,(R u98 Z2158 98),Z3582⟩,⟨Z628,Z1428,Z2356,Z3934⟩,⟨Z806,(R u34 (R u1 Z1666 1) 34),Z2680,Z4029⟩,⟨Z1053,Z1955,Z3001,Z4110⟩⟩,⟨⟨(R u73 (R u65 Z446 65) 73),Z1288,Z2224,Z3756⟩,⟨(R Z695 u142 142),(R (R (R Z1471 u31 31) u61 61) u157 157),(R (R (R Z2458 u47 47) u64 64) u176 176),Z3954⟩,⟨(R u18 (R u1 Z833 1) 18),Z1780,(R Z2749 u119 119),Z4046⟩,⟨(R u82 Z1107 82),Z2016,(R u59 Z3075 59),Z4126⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z92 1),Z4131,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u82 Z1115 82),Z2025,Z3087⟩,⟨(R u73 Z455 73),(R u18 Z1303 18),Z2236,Z3794⟩,⟨Z707,Z1490,(R u128 Z2477 128),Z3959⟩,⟨(R u18 (R Z900 u2 2) 18),Z1799,Z2756,Z4051⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4147,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,(R (R Z1181 u95 95) u119 119),Z2058,(R (R (R Z3200 u61 61) u64 64) u190 190)⟩,⟨Z548,Z1375,Z2267,Z3897⟩,⟨(R (R Z773 u95 95) u111 111),Z1516,(R u34 (R u18 Z2561 18) 34),Z3977⟩,⟨(R (R Z964 u67 67) u81 81),Z1874,(R (R (R Z2881 u55 55) u64 64) u184 184),Z4069⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z4163,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,Z1214,(R u34 Z2128 34),Z3489⟩,⟨Z610,Z1410,Z2330,Z3918⟩,⟨Z789,(R (R (R Z1628 u31 31) u64 64) u160 160),Z2647,Z4017⟩,⟨(R u82 Z1010 82),(R u34 Z1922 34),(R (R Z2961 u123 123) u125 125),Z4095⟩⟩,⟨⟨Z400,(R Z1259 u9 9),Z2170,Z3635⟩,⟨Z648,Z1437,Z2368,(R Z3939 u126 126)⟩,⟨Z811,(R u98 Z1736 98),Z2699,Z4034⟩,⟨(R (R Z1074 u69 69) u81 81),(R (R (R Z1983 u47 47) u55 55) u167 167),(R u63 (R u59 Z3023 59) 63),Z4115⟩⟩⟩,⟨⟨⟨⟨Z184,Z4135,Z184,Z184⟩,Z1126,Z2039,(R u128 Z3109 128)⟩,⟨(R u73 Z489 73),(R u82 Z1323 82),Z2247,Z3823⟩,⟨Z715,(R (R Z1497 u95 95) u125 125),Z2488,Z3964⟩,⟨(R u82 Z910 82),(R u34 Z1814 34),Z2778,Z4056⟩⟩,⟨⟨⟨Z309,(R Z4151 u126 126),Z309,Z309⟩,Z1187,(R Z2088 u9 9),(R u128 (R u127 Z3297 127) 128)⟩,⟨Z557,(R (R Z1390 u95 95) u123 123),Z2275,Z3903⟩,⟨Z777,Z1529,(R u98 (R u82 Z2587 82) 98),Z3983⟩,⟨(R u18 Z972 18),Z1881,(R u128 Z2903 128),Z4073⟩⟩,⟨⟨⟨(R Z378 u136 136),(R Z4167 u126 126),(R Z378 u136 136),(R Z378 u136 136)⟩,Z1218,(R u34 Z2135 34),Z3496⟩,⟨Z614,Z1418,Z2335,Z3924⟩,⟨Z793,(R (R Z1632 u64 64) u160 160),Z2664,Z4022⟩,⟨Z1025,(R u98 Z1938 98),Z2966,Z4103⟩⟩,⟨⟨Z404,(R u73 Z1267 73),Z2205,Z3642⟩,⟨(R u73 Z656 73),Z1444,(R Z2379 u126 126),Z3945⟩,⟨Z815,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R (R Z2724 u55 55) u61 61) u181 181),Z4039⟩,⟨(R u18 Z1081 18),Z1997,(R u63 (R u59 Z3030 59) 63),Z4119⟩⟩⟩,⟨⟨⟨⟨(R u1 Z206 1),Z4139,(R u1 Z206 1),(R u1 Z206 1)⟩,(R (R (R Z1154 u31 31) u55 55) u151 151),Z2043,(R u128 Z3114 128)⟩,⟨Z498,(R u82 Z1331 82),Z2254,Z3854⟩,⟨Z719,Z1502,Z2513,Z3969⟩,⟨Z917,(R u98 Z1829 98),Z2795,Z4060⟩⟩,⟨⟨⟨Z317,Z4155,Z317,Z317⟩,Z1192,Z2096,(R u128 (R Z3316 u126 126) 128)⟩,⟨Z594,Z1394,(R (R (R Z2300 u47 47) u61 61) u173 173),Z3908⟩,⟨Z781,Z1540,Z2623,Z3995⟩,⟨(R u18 Z985 18),(R (R Z1901 u69 69) u97 97),(R u59 Z2916 59),Z4077⟩⟩,⟨⟨Z384,Z1227,(R u98 Z2151 98),Z3521⟩,⟨Z618,Z1425,Z2343,Z3930⟩,⟨Z797,(R u128 Z1651 128),Z2671,Z4026⟩,⟨Z1046,(R u98 Z1948 98),Z2989,Z4107⟩⟩,⟨⟨(R u73 (R u65 Z440 65) 73),Z1274,(R (R Z2221 u111 111) u123 123),Z3691⟩,⟨(R Z668 u69 69),Z1455,Z2446,Z3950⟩,⟨Z820,Z1770,Z2745,Z4043⟩,⟨(R u18 Z1094 18),(R (R Z2010 u111 111) u119 119),(R u63 (R u59 Z3037 59) 63),(R Z4123 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z213 1),Z4143,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1167,Z2052,(R Z3121 u123 123)⟩,⟨(R u73 Z541 73),(R u59 Z1345 59),Z2258,Z3866⟩,⟨Z723,Z1509,(R (R Z2539 u81 81) u97 97),Z3973⟩,⟨Z948,(R u98 Z1839 98),(R Z2805 u126 126),(R Z4064 u126 126)⟩⟩,⟨⟨⟨Z335,Z4159,Z335,Z335⟩,Z1210,(R u73 Z2103 73),Z3327⟩,⟨Z604,Z1401,(R (R Z2325 u111 111) u125 125),Z3914⟩,⟨Z785,(R Z1551 u126 126),(R (R Z2641 u119 119) u123 123),Z4009⟩,⟨(R u82 Z1000 82),(R u34 Z1906 34),Z2948,Z4083⟩⟩,⟨⟨Z392,Z1234,(R u98 Z2160 98),Z3602⟩,⟨Z632,Z1429,Z2357,Z3935⟩,⟨Z807,(R u34 (R u1 Z1668 1) 34),Z2681,Z4030⟩,⟨Z1058,Z1958,(R Z3012 u126 126),Z4111⟩⟩,⟨⟨(R u73 (R u65 Z447 65) 73),(R u18 Z1290 18),Z2228,Z3765⟩,⟨Z701,(R (R (R Z1473 u31 31) u61 61) u157 157),(R (R (R Z2459 u47 47) u64 64) u176 176),Z3955⟩,⟨(R u18 (R u1 Z836 1) 18),Z1789,(R (R Z2750 u119 119) u125 125),Z4047⟩,⟨(R u82 Z1108 82),Z2017,(R u59 Z3080 59),Z4127⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
