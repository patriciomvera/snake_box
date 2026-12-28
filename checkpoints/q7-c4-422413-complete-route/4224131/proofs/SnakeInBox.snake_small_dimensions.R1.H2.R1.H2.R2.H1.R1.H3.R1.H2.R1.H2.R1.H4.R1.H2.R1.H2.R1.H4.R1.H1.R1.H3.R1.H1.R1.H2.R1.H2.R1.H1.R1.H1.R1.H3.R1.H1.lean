import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s2399940 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 126458199326806) (lf 90119) (lf 90119)) (lf 96218677297294) (lf 118761685926038) (lf 1139544861982818492)) (node (lf 46731190542357) (lf 66524816023607) (lf 68725718491165) (lf 3522871)) (node (lf 87421711769739) (lf 106115557105825) (lf 1621361844068098088) (lf 3391859)) (node (lf 10846928735012546469894) (lf 13893189830) (lf 16443662547) (lf 117658348077086))) (node (node (node (lf 13356032135) (lf 133055940280416) (lf 13356032135) (lf 13356032135)) (lf 1378131176279400466) (lf 119311441764505) (lf 3162371)) (node (lf 47830836371475) (lf 101717107875993) (lf 9298167940976811278492) (lf 3408207)) (node (lf 8117288054694580748428) (lf 1468220762757849094) (lf 1630362445917470762) (lf 3391869)) (node (lf 11879653543) (lf 50033618214931) (lf 13724918087124272185396) (lf 131953073193006))) (node (node (node (lf 95118293049483) (lf 138555109113976) (lf 95118293049483) (lf 95118293049483)) (lf 12148170901) (lf 9150593986187708924056) (lf 3244315)) (node (lf 118208171532423) (lf 68723839311917) (lf 123709823844512) (lf 3473755)) (node (lf 87971601793166) (lf 15638012103) (lf 68727060930637) (lf 1245208)) (node (lf 128654404575370) (lf 1089990970954113170) (lf 13872528070710125199416) (lf 1572928))) (node (node (lf 1812127763) (lf 11437260579116744491030) (lf 14698504347) (lf 3309867)) (node (lf 119309428072601) (lf 4362592311) (lf 128108608643239) (lf 3342697)) (node (lf 1008911880453079192) (lf 1053955576194228362) (lf 1974385) (lf 105563585773596)) (node (lf 8707709976289488486540) (lf 52232775721043) (lf 1925339) (lf 128655746220096)))) (node (node (node (node (lf 1204363) (lf 136353804124246) (lf 1204363) (lf 1204363)) (lf 132503030849705) (lf 53332287348821) (lf 210015311609918)) (node (lf 954862087250813074) (lf 66524816023605) (lf 123709890977949) (lf 3408193)) (node (lf 120407194820747) (lf 106115489988768) (lf 136904835915977) (lf 3277173)) (node (lf 127005875314855) (lf 113813011087502) (lf 16309313747) (lf 128653464518686))) (node (node (node (lf 2885902347) (lf 131956831289446) (lf 2885902347) (lf 2885902347)) (lf 133602945163411) (lf 136903762043081) (lf 3260675)) (node (lf 87421443301523) (lf 136902151184565) (lf 6510338127) (lf 3162451)) (node (lf 8117414157133615890572) (lf 113812943986823) (lf 15906726091) (lf 3539325)) (node (lf 15637815465) (lf 12470512451469814947858) (lf 136905641320629) (lf 1490998))) (node (node (lf 112161729912970) (lf 16443187381) (lf 12765570287955625001034) (lf 3408159)) (node (lf 7895918115861830975622) (lf 11658900736126696718380) (lf 63229100089443) (lf 3375457)) (node (lf 106113677910173) (lf 50033081294923) (lf 139104396091627) (lf 119856968712216)) (node (lf 7315234859) (lf 7852466261) (lf 136905641238713) (lf 1835104))) (node (node (lf 10134659219) (lf 100617327796375) (lf 53332555817037) (lf 3440943)) (node (lf 972878685320454294) (lf 4228309023) (lf 127558852821158) (lf 3457387)) (node (lf 1417385) (lf 761933) (lf 16175169768) (lf 123155772080156)) (node (lf 166030416928810) (lf 12617996333166656897094) (lf 68727329235005) (lf 138551351017536)))) (node (node (node (node (lf 2617434119) (lf 128657491050586) (lf 2617434119) (lf 2617434119)) (lf 864788446912544936) (lf 53332287348761) (lf 8658067521)) (node (lf 30238247673875) (lf 66524816023577) (lf 123709890928797) (lf 3522881)) (node (lf 51131384569883) (lf 1679561) (lf 136904835670185) (lf 3408249)) (node (lf 127005875298439) (lf 794703) (lf 1099011914909499570) (lf 138549069316126))) (node (node (node (lf 10403029131) (lf 131957099724906) (lf 10403029131) (lf 10403029131)) (lf 1482805) (lf 123709622493337) (lf 3350935)) (node (lf 100615985504407) (lf 136902151184537) (lf 6376087583) (lf 3408215)) (node (lf 10551960982613777399830) (lf 118211393151111) (lf 15772442795) (lf 3441023)) (node (lf 58827026571307) (lf 133604958691475) (lf 136905641074869) (lf 119858981978166))) (node (node (lf 96217938911367) (lf 1499191) (lf 121510733439179) (lf 3522847)) (node (lf 3825410071) (lf 139101174472877) (lf 16242229475) (lf 3514795)) (node (lf 123708011454623) (lf 120410416455883) (lf 139104396091597) (lf 131951596797976)) (node (lf 12684992683) (lf 14295916693) (lf 136905574121656) (lf 1982578))) (node (node (lf 12013723795) (lf 828762948696850582) (lf 51133398294557) (lf 3162419)) (node (lf 17044376608779) (lf 1441187619047702584) (lf 127008761233574) (lf 3342701)) (node (lf 1368103) (lf 13758980237) (lf 132506990739632) (lf 133051376877596)) (node (lf 97318524510351) (lf 12617996333166656798742) (lf 14020102025498287898684) (lf 126457662455886)))) (node (node (node (node (lf 11208351879) (lf 138553095848026) (lf 11208351879) (lf 11208351879)) (lf 1080969475564863656) (lf 66526426865689) (lf 8657969249)) (node (lf 30238247673863) (lf 136901614297269) (lf 139103053717661) (lf 3342661)) (node (lf 121506840682651) (lf 1630279) (lf 1925227) (lf 3539321)) (node (lf 1035927981531652230) (lf 1728595) (lf 66528306159669) (lf 119858445107246))) (node (node (node (lf 13624270987) (lf 136355548954736) (lf 13624270987) (lf 13624270987)) (lf 7852236853) (lf 136904298930329) (lf 3547567)) (node (lf 100615985488019) (lf 9150449853405299277976) (lf 1843297) (lf 3539287)) (node (lf 88521357615255) (lf 1035941177416278150) (lf 68727060930667) (lf 3309953)) (node (lf 129204361732267) (lf 1089990970954121427) (lf 1135043461982617780) (lf 131953610063926))) (node (node (lf 783713206178758790) (lf 30239992635415) (lf 121510733373595) (lf 3309861)) (node (lf 101715631349911) (lf 1135012671898681516) (lf 1612345848116297798) (lf 3424615)) (node (lf 123708011454617) (lf 129207314800843) (lf 1135039063399416012) (lf 86871887822876)) (node (lf 15906250925) (lf 16443482325) (lf 2072811) (lf 117660629778496))) (node (node (lf 14161436819) (lf 35737953558581) (lf 68725987057749) (lf 3359031)) (node (lf 50029859659795) (lf 1441222253865320504) (lf 66527500754985) (lf 3441009)) (node (lf 30239724199943) (lf 1695823) (lf 1666395641519816754) (lf 100066161770526)) (node (lf 96768768688294) (lf 119311441649815) (lf 16980484317) (lf 136353267253326))))) (node (node (node (node (node (lf 141838208024582) (lf 128657222615126) (lf 141838208024582) (lf 141838208024582)) (lf 106114751783085) (lf 118761685827734) (lf 1056863)) (node (lf 117108257235091) (lf 31339772715033) (lf 123709890978005) (lf 3277117)) (node (lf 120407060603027) (lf 106115288670369) (lf 136905372803303) (lf 3424627)) (node (lf 100617059377319) (lf 113813011087502) (lf 16443662515) (lf 119857371365406))) (node (node (node (lf 204807) (lf 136354475212896) (lf 204807) (lf 204807)) (lf 1378164161628233746) (lf 123709622509769) (lf 3187075)) (node (lf 30238650327047) (lf 136901614297257) (lf 9298154428528259072156) (lf 3440975)) (node (lf 8117414157133615939732) (lf 1468229558850871302) (lf 1630362445917274154) (lf 3416479)) (node (lf 12416524455) (lf 63227757748243) (lf 13724936103172250435636) (lf 133052584837166))) (node (node (lf 112711552966797) (lf 16443154611) (lf 1794139) (lf 3391773)) (node (lf 118209782210711) (lf 68723839311901) (lf 15101296800) (lf 3490139)) (node (lf 87971601760398) (lf 15638143177) (lf 68727060930605) (lf 105563317338136)) (node (lf 128654538793098) (lf 5973385299) (lf 13872528070710125068344) (lf 1687630))) (node (node (lf 5570224147) (lf 101717107957927) (lf 990912328639266970) (lf 3391789)) (node (lf 828750302635278484) (lf 4362592303) (lf 128108608413863) (lf 3359083)) (node (lf 1008911880453062808) (lf 1053962173263995018) (lf 8657969257) (lf 113260167282716)) (node (lf 1433647) (lf 48934106587159) (lf 138554707362010) (lf 131954281152576)))) (node (node (node (node (lf 9799024774) (lf 138552827412566) (lf 9799024774) (lf 9799024774)) (lf 132504104607919) (lf 66526426882133) (lf 8658067577)) (node (lf 954862087519248530) (lf 66524279119897) (lf 121510733455517) (lf 3440961)) (node (lf 981870491076804746) (lf 106115221553312) (lf 136904835915945) (lf 3309941)) (node (lf 100617059360903) (lf 6510207053) (lf 16309313715) (lf 131951999451166))) (node (node (node (lf 5033385995) (lf 133056342933606) (lf 5033385995) (lf 5033385995)) (lf 100067639189650) (lf 119311441666201) (lf 3285391)) (node (lf 100615582834835) (lf 136901614280857) (lf 6510338079) (lf 3277139)) (node (lf 1302559) (lf 127008023060679) (lf 15906726059) (lf 3359103)) (node (lf 15637881001) (lf 120410953392339) (lf 134706483601589) (lf 105565330604086))) (node (node (lf 96217938911371) (lf 12685058197) (lf 12765570287955625000986) (lf 3440927)) (node (lf 7896026202252887867526) (lf 106115557138589) (lf 194620672491619) (lf 3408225)) (node (lf 123705863954589) (lf 58829979639883) (lf 132507057873101) (lf 123155503644696)) (node (lf 7315365933) (lf 14564368595) (lf 136905641107641) (lf 1884262))) (node (node (lf 10403094675) (lf 828762948696850582) (lf 68725987057755) (lf 3457327)) (node (lf 972878685320454292) (lf 4228243487) (lf 1044962122311188646) (lf 3506539)) (node (lf 1482921) (lf 893005) (lf 132506990739632) (lf 126454307012636)) (node (lf 166030416928806) (lf 103366625961301253300994070) (lf 14020102025498824900700) (lf 117661569302606)))) (node (node (node (node (lf 4764917767) (lf 131956025983066) (lf 4764917767) (lf 4764917767)) (lf 1080961229026328744) (lf 66526426882073) (lf 8658034801)) (node (lf 17044108140551) (lf 66524279021593) (lf 139103322218701) (lf 3547567)) (node (lf 1279055281468424212) (lf 1745097) (lf 1080992019110232232) (lf 3424633)) (node (lf 819750800968704134) (lf 925775) (lf 2007157) (lf 100067235512366))) (node (node (node (lf 13624254603) (lf 136355146301546) (lf 13624254603) (lf 13624254603)) (lf 4094074931) (lf 136903762026649) (lf 3449251)) (node (lf 118208171548823) (lf 136901614182553) (lf 6376054863) (lf 3424599)) (node (lf 1288081174635470874) (lf 127007486173319) (lf 15772246187) (lf 3473791)) (node (lf 58827026554891) (lf 133605361377491) (lf 139104664330421) (lf 123157516910646))) (node (node (lf 113810124955783) (lf 31339772796967) (lf 14832853203) (lf 3178789)) (node (lf 48932092846103) (lf 139101174472861) (lf 16242262243) (lf 3309923)) (node (lf 106113677893785) (lf 129206509478091) (lf 139104396091565) (lf 133051108442136)) (node (lf 15906218155) (lf 14832836821) (lf 136905573990584) (lf 2031736))) (node (node (lf 14161207443) (lf 101167352037526) (lf 68725718605901) (lf 3277107)) (node (lf 50029859676187) (lf 11806492703664705601592) (lf 1908841) (lf 3285391)) (node (lf 30239724216359) (lf 15906611405) (lf 1990771) (lf 136349911810076)) (node (lf 97318524477583) (lf 12617996332616565440534) (lf 16980549869) (lf 128656685744206)))) (node (node (node (node (lf 13355835527) (lf 126458870415456) (lf 13355835527) (lf 13355835527)) (lf 1466419) (lf 66526963769369) (lf 8657969217)) (node (lf 47830433718279) (lf 106115288719529) (lf 139103053652125) (lf 3162439)) (node (lf 103914386186389) (lf 56630687948871) (lf 59930565173323) (lf 3187075)) (node (lf 3825541159) (lf 50033618231379) (lf 68727329415221) (lf 123156980039726))) (node (node (node (lf 11476885643) (lf 138554572243056) (lf 11476885643) (lf 11476885643)) (lf 7852171285) (lf 136903761928345) (lf 3383707)) (node (lf 118208171532435) (lf 1548349) (lf 12987084341976450695256) (lf 3359067)) (node (lf 88521357615247) (lf 1035945575462789254) (lf 62129722712109) (lf 85772107743256)) (node (lf 129204361715851) (lf 981902380739747986) (lf 2039929) (lf 133053121708086))) (node (node (lf 927828394254614662) (lf 11437260579666835947558) (lf 14698569931) (lf 3326245)) (node (lf 119307817394327) (lf 1135012671898681500) (lf 1612345848116297766) (lf 3457383)) (node (lf 864779649745649816) (lf 120410416439435) (lf 1135039063399415980) (lf 95667980976156)) (node (lf 12684992653) (lf 14832803989) (lf 2072795) (lf 119859653066816))) (node (node (lf 7748434236364146507923) (lf 31339772813337) (lf 68725987057741) (lf 3424567)) (node (lf 50029859659787) (lf 1441222253865304120) (lf 66528037642281) (lf 3457393)) (node (lf 56628540203047) (lf 52232104534087) (lf 1666395641519685682) (lf 1294366)) (node (lf 792729753094504590) (lf 118211661586583) (lf 16980484285) (lf 138552290541646))))) (node (node (node (node (node (lf 1138823) (lf 131955757547606) (lf 1138823) (lf 1138823)) (lf 132503030849709) (lf 118211594469526) (lf 1056831)) (node (lf 99516339626131) (lf 66524279136297) (lf 123709890977997) (lf 3350935)) (node (lf 120407060603019) (lf 106115490054320) (lf 132506789404873) (lf 3506547)) (node (lf 127005338443943) (lf 13893189774) (lf 134706483716275) (lf 123155906297886))) (node (node (node (lf 335897) (lf 138553498501216) (lf 335897) (lf 335897)) (lf 100617462112403) (lf 136904298930391) (lf 3195139)) (node (lf 47830836371463) (lf 136901614297241) (lf 6510338139) (lf 3457359)) (node (lf 8117414157133615939724) (lf 118211393167559) (lf 1630361895557480490) (lf 3441021)) (node (lf 15637749927) (lf 63228026183699) (lf 139104933028083) (lf 136351119769646))) (node (node (lf 94568470126730) (lf 12685090997) (lf 51133398278171) (lf 3522845)) (node (lf 118209782145159) (lf 68723570810909) (lf 15101264032) (lf 3539291)) (node (lf 87421510402190) (lf 127557845983430) (lf 13429734148749316948012) (lf 113259898847256)) (node (lf 1417261) (lf 6241820755) (lf 13872528070709319761976) (lf 1753174))) (node (node (lf 3422773267) (lf 101717107957911) (lf 1810525) (lf 3359023)) (node (lf 7969822190145161576596) (lf 4362592287) (lf 127008828350631) (lf 3391851)) (node (lf 434221) (lf 1679437) (lf 1657395039200706664) (lf 117658213859356)) (node (lf 34637770743847) (lf 52232775721031) (lf 2072701) (lf 133053792796736)))) (node (node (node (node (lf 1105927) (lf 123159932829786) (lf 1105927) (lf 1105927)) (lf 132504104607917) (lf 48934106603545) (lf 8658067569)) (node (lf 1237015) (lf 35737953443865) (lf 121510733389981) (lf 3473729)) (node (lf 981871590588432522) (lf 869298094524989600) (lf 136905372803273) (lf 3252619)) (node (lf 127005875364007) (lf 647245) (lf 16309182643) (lf 133051511095326))) (node (node (node (lf 5033517067) (lf 136354877866086) (lf 5033517067) (lf 5033517067)) (lf 133052988022930) (lf 136903762043033) (lf 3293443)) (node (lf 118207768879251) (lf 106115288604825) (lf 6376087639) (lf 3342675)) (node (lf 1288063580369010710) (lf 118210990497927) (lf 130307900137643) (lf 3383707)) (node (lf 1044936280432255142) (lf 133605092925651) (lf 139104933028053) (lf 113261912113206))) (node (node (lf 113810124955787) (lf 16443220149) (lf 12765570287955624935450) (lf 3473695)) (node (lf 1253401) (lf 139101174472885) (lf 133606435250403) (lf 3440993)) (node (lf 106113677910169) (lf 50033081278475) (lf 132507057873069) (lf 126454038577176)) (node (lf 1351139265865949226) (lf 14832804051) (lf 136904835801273) (lf 1917034))) (node (node (lf 12013707411) (lf 101167352135846) (lf 53332555816989) (lf 3506479)) (node (lf 1269787) (lf 1581121) (lf 1044962122311188646) (lf 3539307)) (node (lf 1482925) (lf 14832738507) (lf 16175169712) (lf 128653330300956)) (node (lf 1360121175480811558) (lf 12617996333166656897046) (lf 14020102025498824900668) (lf 119860592590926)))) (node (node (node (node (lf 4765048839) (lf 133055537627226) (lf 4765048839) (lf 4765048839)) (lf 1080969475564880044) (lf 66526963769429) (lf 8658034785)) (node (lf 30238650343447) (lf 106115288719541) (lf 123709890863261) (lf 3178821)) (node (lf 10478164998020038606868) (lf 1745101) (lf 1117020816129196200) (lf 3449251)) (node (lf 1035923583082487942) (lf 925773) (lf 68727597867123) (lf 1425454))) (node (node (node (lf 10403045515) (lf 138554169589866) (lf 10403045515) (lf 10403045515)) (lf 7852171315) (lf 136904298930377) (lf 3482023)) (node (lf 100615582834823) (lf 7084382990303170461848) (lf 6376054815) (lf 3473751)) (node (lf 1288081174635470870) (lf 127008023044231) (lf 1062978719843958954) (lf 3506559)) (node (lf 1342097980676988938) (lf 120410953375891) (lf 1117027414004367540) (lf 126456051843126))) (node (node (lf 113811198697607) (lf 31339772796951) (lf 121510733439131) (lf 3195173)) (node (lf 48932092846101) (lf 139100905971869) (lf 1892455) (lf 3359079)) (node (lf 123705863938201) (lf 113813212455051) (lf 132507057627309) (lf 136349643374616)) (node (lf 12685025453) (lf 16443449557) (lf 136904768684216) (lf 2064508))) (node (node (lf 12013756563) (lf 100617260679318) (lf 51133398229021) (lf 3309875)) (node (lf 50029725442067) (lf 11806492703664705601592) (lf 66528037642343) (lf 3375473)) (node (lf 56628003282983) (lf 15906480269) (lf 64329148424243) (lf 138548935098396)) (node (lf 96218744414351) (lf 119311441748167) (lf 16980549853) (lf 131955220676686)))) (node (node (node (node (lf 11208417415) (lf 128657893703776) (lf 11208417415) (lf 11208417415)) (lf 63225610018867) (lf 123709622509781) (lf 8657838145)) (node (lf 47832447000599) (lf 106115288719513) (lf 8265136760400524181660) (lf 3211591)) (node (lf 121508719730837) (lf 47834057990151) (lf 58830516477995) (lf 3219847)) (node (lf 7046897705) (lf 63227757764691) (lf 68727597867093) (lf 126455514972206))) (node (node (node (lf 13624369291) (lf 136355683172466) (lf 13624369291) (lf 13624369291)) (lf 12416622771) (lf 8265118743802991411352) (lf 3424537)) (node (lf 118209782145171) (lf 68723839311925) (lf 123709890961569) (lf 3391835)) (node (lf 88521357582479) (lf 1035945575865442438) (lf 68726792478797) (lf 86871619387416)) (node (lf 95669055742090) (lf 1089988771796639890) (lf 66527500640313) (lf 136351656640566))) (node (node (lf 927837190347636870) (lf 11437260579666835947542) (lf 120410684874907) (lf 3211559)) (node (lf 119307817394325) (lf 1135012671898615964) (lf 1612345848116068390) (lf 3506535)) (node (lf 1008894837821505688) (lf 129206509461643) (lf 1080994218401956012) (lf 100066027552796)) (node (lf 15906349229) (lf 16443416725) (lf 1990891) (lf 123158187999296))) (node (node (lf 15944596496403) (lf 35737953558569) (lf 68725987057693) (lf 3473719)) (node (lf 10404098780955983101962) (lf 106115557171377) (lf 1621357445551800360) (lf 3482023)) (node (lf 56628003266567) (lf 1504253957890457670) (lf 1666395090623021106) (lf 105563719991326)) (node (lf 96768768688270) (lf 118761685926086) (lf 139104664527037) (lf 119861129461846))))) (node (node (node (node (node (lf 1204359) (lf 133055269191766) (lf 1204359) (lf 1204359)) (lf 106114751783081) (lf 1777753) (lf 778303)) (node (lf 954848893111279762) (lf 66524279136281) (lf 139103322218715) (lf 3375425)) (node (lf 120407194820755) (lf 106115490054304) (lf 132506789404841) (lf 3539315)) (node (lf 100616656707719) (lf 13893157006) (lf 134706483585203) (lf 126454441230366))) (node (node (node (lf 1138699) (lf 128658296356966) (lf 1138699) (lf 1138699)) (lf 133602945179827) (lf 123709622509721) (lf 3227907)) (node (lf 47832447049751) (lf 106115288703129) (lf 6510338135) (lf 3490127)) (node (lf 8117414155484147122316) (lf 127007486189767) (lf 15906726115) (lf 3473789)) (node (lf 12416589993) (lf 12470404365078758055954) (lf 136905641320661) (lf 138550143057966))) (node (node (lf 112160656171146) (lf 12416622741) (lf 50033349713947) (lf 3359007)) (node (lf 6715326495144419672198) (lf 68723570745373) (lf 1859683) (lf 3318163)) (node (lf 88521357631641) (lf 1663051) (lf 13429788193594314162220) (lf 117657945423896)) (node (lf 4094009387) (lf 7852433491) (lf 136905641238745) (lf 1785946))) (node (node (lf 5570453523) (lf 101717107859607) (lf 53332555817045) (lf 3408175)) (node (lf 972878684850667668) (lf 4228309039) (lf 127558852821190) (lf 3441003)) (node (lf 160532187676712) (lf 630859) (lf 132507057856689) (lf 119857237147676)) (node (lf 1360121175480811558) (lf 52232641470535) (lf 68727329366077) (lf 136352327729216)))) (node (node (node (node (lf 581639) (lf 126458467762266) (lf 581639) (lf 581639)) (lf 132504104607913) (lf 66526963769431) (lf 8658067553)) (node (lf 17044108140563) (lf 66524816023593) (lf 139103322218709) (lf 3506497)) (node (lf 1286173) (lf 21743960140) (lf 136905372803241) (lf 3375481)) (node (lf 127005338427527) (lf 7584096335) (lf 133605898215603) (lf 136350046027806))) (node (node (node (lf 9597722763) (lf 138553901154406) (lf 9597722763) (lf 9597722763)) (lf 133053122240658) (lf 136904298930389) (lf 3326211)) (node (lf 87421443301511) (lf 136902151184553) (lf 6376087631) (lf 3359063)) (node (lf 1288081172555055126) (lf 127008023109831) (lf 15772442827) (lf 3408255)) (node (lf 1400875) (lf 118211795902611) (lf 139104933028021) (lf 117659958689846))) (node (node (lf 113811198697611) (lf 9002857885867424759956) (lf 12765570287405265141786) (lf 3490079)) (node (lf 48929945346069) (lf 106115557073053) (lf 15705358563) (lf 3490145)) (node (lf 123705863954585) (lf 12175328513094859710474) (lf 130307900154029) (lf 128653061865496)) (node (lf 11879686315) (lf 16443416787) (lf 136905574121688) (lf 1966192))) (node (node (lf 10403111059) (lf 101167352135830) (lf 68725718605909) (lf 3522863)) (node (lf 17044376608787) (lf 35738356260921) (lf 127558852591782) (lf 3309933)) (node (lf 12081004712) (lf 15906480331) (lf 16175136944) (lf 131951865233436)) (node (lf 97318524510375) (lf 12617969311018801217558) (lf 14020102025498824769596) (lf 123159127523406)))) (node (node (node (node (lf 10134610055) (lf 136354072559706) (lf 10134610055) (lf 10134610055)) (lf 1080969475564880040) (lf 53332287332377) (lf 8658034753)) (node (lf 47830836387863) (lf 101717107974297) (lf 139103322218653) (lf 3293509)) (node (lf 1279072875734867994) (lf 14228750536) (lf 1117024664621220008) (lf 3473785)) (node (lf 1035927981128999046) (lf 925793) (lf 66528306159701) (lf 113261375242286))) (node (node (node (lf 11476787339) (lf 133057014022256) (lf 11476787339) (lf 11476787339)) (lf 4094107701) (lf 123709622395033) (lf 3514795)) (node (lf 118209782161559) (lf 9150418326558640242840) (lf 6375989279) (lf 3490135)) (node (lf 10551960982613777399830) (lf 963883583378350214) (lf 1941613) (lf 3539327)) (node (lf 96218878664843) (lf 133605092909203) (lf 1135041812513849524) (lf 128655075131446))) (node (node (lf 113811198828687) (lf 31339772698647) (lf 14832853195) (lf 3260709)) (node (lf 10330573028832560988180) (lf 139100905906333) (lf 57731273252903) (lf 3408231)) (node (lf 123708011454621) (lf 120410282221707) (lf 139104127393965) (lf 138548666662936)) (node (lf 11879686285) (lf 14564368533) (lf 2072819) (lf 113262583201856))) (node (node (lf 14161240211) (lf 1515577) (lf 68725718605853) (lf 3326259)) (node (lf 50029725442059) (lf 1441222253865320508) (lf 62129454243881) (lf 3408241)) (node (lf 56628540153895) (lf 1062970472097464460) (lf 1666395641519816786) (lf 95668115193886)) (node (lf 792729753094504590) (lf 119311441748119) (lf 16980549821) (lf 133054732320846)))) (node (node (node (node (lf 13355901063) (lf 131956428636256) (lf 13355901063) (lf 13355901063)) (lf 63225610002451) (lf 136903762043093) (lf 116061638501487749844697152)) (node (lf 30238650327059) (lf 136902151184567) (lf 9298167940976811344028) (lf 3162443)) (node (lf 6936696433977169445004) (lf 56630687883271) (lf 1630362445917470794) (lf 3375485)) (node (lf 860201) (lf 63228026216531) (lf 68727597867061) (lf 128654538260526))) (node (node (node (lf 13624500363) (lf 138554706460786) (lf 13624500363) (lf 13624500363)) (lf 12685058227) (lf 9150562459341049888920) (lf 3522841)) (node (lf 100615985488007) (lf 35738221912093) (lf 15101296856) (lf 3440987)) (node (lf 87971601793174) (lf 14564270279) (lf 68726792478765) (lf 100065759117336)) (node (lf 128654538801323) (lf 1089990970819895442) (lf 13872528070710125199448) (lf 138550679928886))) (node (node (lf 1204243) (lf 11437260579666835849238) (lf 14698569883) (lf 3162411)) (node (lf 119309428007061) (lf 1135011022027194524) (lf 1612345298024710182) (lf 3539303)) (node (lf 1008911880453079196) (lf 981897982156300426) (lf 1135037413930401964) (lf 1277980)) (node (lf 15906218125) (lf 1761367) (lf 1990875) (lf 126456722931776))) (node (node (lf 29139004497941) (lf 35737953558553) (lf 68725718556701) (lf 3506487)) (node (lf 87421711769747) (lf 106115557171361) (lf 1621361843598311464) (lf 3359091)) (node (lf 56628540137479) (lf 113813078204559) (lf 16443662563) (lf 113260301500446)) (node (lf 96768768655502) (lf 972895731106496662) (lf 139104664395965) (lf 123159664394326))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1b52421c3b307f9 0x211634386d58e5a 0x19a2323c72d0c8d 0xe12423c6d90e2a) (w 0x13d44114849806e 0x1cb4343484b9036 0x207c20d8750909b 0x18e4348484f9072)) (q (w 0x1a3a428c2f90d23 0x214e32782f90c6e 0x1a2c42ac7150e25 0x1c4c38a86f890af) (w 0x216e00b838690b3 0x19442e186390e31 0x1996396866490bb 0x1c4c42fc7150d99))) (q (q (w 0x218e27a85be90c3 0x4d4432c6470d91 0x18ec395860890cf 0x21ae396872a90d3) (w 0x1c3a436c6090d92 0x218c26c886f8daa 0x18d436d487189ea 0x1c5c43ac4df10e7)) (q (w 0x21ae435870e90ef 0xe0243cc8630c12 0xc641c0487b87f6 0x21fe197838090fb) (w 0xe1a440c1a50a2d 0xd5418b48838072 0x221e01a8384910b 0x79a444c6390ca1)))) (q (q (q (w 0xe5c409488b82f6 0x223e00c8386911b 0x1cda448c7350c11 0x224e32886090c72) (w 0x225633586fd0c99 0x1f3a44bc319070d 0x226e3e48899872e 0x1ff244ec2e10f51)) (q (w 0x203244fc4a5094e 0x227e44f87ff095a 0x228625284ab0f05 0x228440684b10f09) (w 0x228e17187949143 0x512338c71b0ce1 0xa0412d48a58186 0xd042718514914f))) (q (q (w 0x22ae1aa83809153 0x1592456c2490b71 0x21642b248af89f6 0x22c629c84f50b8a) (w 0x8f411548b38c16 0x22de0a88142916b 0x1f6c3ee84870fd1 0x22ee2a485689173)) (q (w 0x121c45ec1590985 0x23060c684e8917f 0x5ba461c4390ba9 0x10dc26248c5854e) (w 0x1c8439186ca918f 0x232e05981429193 0x2a466c0570281 0x1c7a3c9c7930096))))) (q (q (q (q (w 0x1b4436748cf8c76 0x1a92347c68f0d9f 0x83c18546a58dfa 0x1e1430e877c91a3) (w 0x1a9e36886a691a7 0x1a2233dc6330cf5 0xbdc46ac7210e46 0x2366256878291af)) (q (w 0x1b2446dc72d0d75 0x1f0430e87c891bb 0x2386308882491bf 0x238e406861d0fb5) (w 0x2a472c8db0e3d 0x23a607f88e78202 0xc2c475c1d505bd 0x18c434c48ed860e))) (q (q (w 0x1822477c65b061e 0x124c26147318e62 0x131421b8431062e 0x124c247831691e3) (w 0x23d615688c491e7 0x23de3cc80570fd9 0x23e625784b30ff9 0x23ee005804d0fd9)) (q (w 0x19aa47ec4870985 0x1a340f588ff8c6a 0x2c02687ee9203 0x2416026800a9207) (w 0x241e25484b30ffd 0x24263bf84b50fd5 0x242425b84b30f01 0x242e084800a9213)))) (q (q (q (w 0x1cb433c490d820e 0x244642b85c2921f 0x244e12f890f0d0d 0x19fa42ec85d0259) (w 0x2456327825f0c6e 0x192c48bc7150d65 0x1aba48dc3f11233 0x247638786af8e5a)) (q (w 0x192a48fc5c307e2 0x1bf439949218cf6 0x19ae0f586090cd6 0x248e14e80b101c5) (w 0x7ac31cc6390cdd 0x24960db81fc8cdf 0xb44493c2030611 0x24ae0c682749253))) (q (q (w 0x193a496c7230e41 0x10b42e9492f8c6e 0x24ce0d2816e9263 0x7f249ac20302dd) (w 0x80c3ca493780ae 0x23d63d488f505ce 0x193c0f586370cd9 0x88c31586728c6f)) (q (w 0x1a54187462b8cae 0x59c318865a8ce7 0x196e02581408c63 0x24d249cc0a9027d) (w 0x16a44994935840e 0xbda499c5d30baa 0x129c3e2468f8d1e 0xed4200493b8f92)))))) (q (q (q (q (q (w 0x24fe0258144927b 0xc124a0c0570289 0x41c09f49438416 0x251e39186bc928b) (w 0x252e22589498d62 0x1f9a4a6c60b0f21 0x1e3a4a7c6110c16 0x12fa4a8c77d0c2e)) (q (w 0x2556286895391e6 0xcbc1c349578baa 0x256e444812c92b3 0x20224aec39f0895) (w 0x16942e7495f8c2e 0x184c30d87e692c3 0x259647984c292c7 0x259e307860b1045))) (q (q (w 0x1f9a4b4c5510ad9 0x208a4b5c7dd0c2a 0x25ae4b5861d0c2e 0x13744b6c8730d69) (w 0x2b4073496f87e2 0x25ce027838692e3 0x175412681a902dd 0xc224bac1d50ba6)) (q (w 0x25e61688977841a 0xc1c185843912e9 0x22a4bac29d02b2 0x47612583db023a) (w 0xe1c1c0803900b1 0xe041b6831692f7 0x8fc136497d8986 0x246e48d813492ff)))) (q (q (q (w 0x130408ec0690239 0x1dea4c0c0eb01d2 0x26163ca898385d6 0x261e0c6897f1269) (w 0x92c035811b0115 0x248c4c0813f07ae 0xa740ac83070162 0x1e5c25b87768237)) (q (w 0x236646c87808f2f 0x236425a84b10ff9 0x248e1aa838491b3 0xfc4c0c18d0401) (w 0x13c1c383850676 0xbdc426872a9313 0x2136161872b8c12 0x262e3ad82c30f4d))) (q (q (w 0x26362b681d303f1 0x12c440b498f840a 0x13d426e49918f1e 0x1e3c25b87f89327) (w 0x1e3c25a8808932b 0xb944298134932f 0x1e34264878890a7 0x22e120808a9333)) (q (w 0xbac0f588950269 0x6e42a78534912b 0xb5c093454f86a6 0x15542b4499b8936) (w 0x267e1d78400933b 0x160c11649a18842 0x81c0ff49a38486 0x1b4439a49a58306))))) (q (q (q (q (w 0x4d24d3c64f0e6b 0xd0c2b748939126 0x1bee31a86fa9353 0x1da441284771019) (w 0x1b8e39686e29357 0xccc1c349ad8e1e 0x26c6279856e935f 0x5b415b49b38b8a)) (q (w 0xc0c2b749b582d2 0x240648082f8936f 0x5ec4dcc6070c06 0x1c0e38a87029377) (w 0x26f6303860305f1 0x1702396c72d0dfd 0x6ac2b749bf9362 0x270e19883869383))) (q (q (w 0x27160598147027d 0xbd24e3c1a70421 0x203a46ac5ef11aa 0x1bd24e4c7b102f6) (w 0x233c37f49cb8e5a 0x273612282de919f 0x20124e7c70f0b89 0x18cc39249d1872e)) (q (w 0x2a319c7130bde 0x274e06087138176 0x1c424eac01f070d 0x12bc40649d7925a) (w 0x1c6c31049d98fde 0x59c001865313b7 0x6ce0d881b313bb 0x1e3a4efc5970b85)))) (q (q (q (w 0x1c8c38049e18b2a 0x2796396870e93c7 0x1b5a4f3c5370ad1 0x1e42380c7010e46) (w 0x188400149e193c2 0xd6c1c246218c46 0x27a649686f68c47 0xe1a4f5c20b0add)) (q (w 0x16542bd49ed8042 0x18ec34389bc93df 0x73c0e046798cf2 0x235e46b85ee93e3) (w 0x27ce13f82810ea9 0x83c4fac2df0609 0x27e60b4816b13ef 0x276425284a90fd9))) (q (q (w 0x27ee02b838493b3 0x50a4fec17b09bd 0x18d433e49ff80a6 0x19f61ac83888c6b) (w 0x1faa500c393103d 0x227c1ac87ef094e 0xa0417c4907920e 0x28161cb87f49407)) (q (w 0x502503c4f50b89 0x1fba504c03b006e 0xc941c04a0b940a 0x283e1ea85b4941b) (w 0x7f2508c6fd0dd1 0x7f2509c1d103aa 0x18d436d4a158342 0x1b6e39186e48c6b))))))) (q (q (q (q (q (q (w 0xc12372c3cf0779 0x14142b44a178536 0x1f0c25487c89433 0x240c25288fa9437) (w 0x23ee4ec837900a6 0x28763e384a50f91 0x1c6c3544a1f820e 0x164c2e146a98d2a)) (q (w 0x288e27984d89443 0x4fa34fc71b0d3d 0x16543fd4a2582a2 0x28a6029800a944f) (w 0x6b2515c1070015 0x104c2e241ad8682 0x281e3018a06945b 0x1f9a517c5390be1))) (q (q (w 0x107418b4a31850e 0x28ce2028401064a 0x100451ac33f0671 0x1dc0054a37880a) (w 0x108c19284029473 0xf2c1e684be9477 0x28ec5198317147b 0x29061c987e2947f)) (q (w 0x9ba36cc7150db1 0xe22521c1950346 0x121425f4a45865e 0x121418b4a47862e) (w 0x7401084049493 0x29361e983169497 0x512527c33f0801 0x114425f4a51820e)))) (q (q (q (w 0x15b40d4851488a3 0x108c18b4a538ad2 0x9cc3d54a55883a 0x10123d5c277050e) (w 0x10d418b4a578662 0x27964f285c294b3 0x9d24f4c9e90ac9 0x5a415c4a5b8436)) (q (w 0x18ec37f857694bb 0x295420146ff8992 0x281c43784da94bf 0x298e1e6831694c3) (w 0x173c2ea82490b6d 0x299e2418a4894cb 0x4fa534c4530801 0x170a535c40100ee))) (q (q (w 0x5a410a4a6d8826 0x18d412f4215842e 0x6ac289421789ba 0x175231ac5cf0ba6) (w 0x6dc10c81a70352 0x802537c1ff0402 0x28442914a718376 0x29ce47f81e88a47)) (q (w 0x65253ac0570711 0x290c13a4a778346 0x2e409f80751487 0x29ee21284c494f3) (w 0x29f618582450611 0x29fe0b5816d0426 0x18ee31d871f0be1 0xc3c00189db0d29))))) (q (q (q (q (w 0x20403e80230d2b 0x9342dc408181ae 0x12bc40b45b98bfe 0x12bc3d649db8ff2) (w 0x12bc3a44a818f62 0x5442614a838e8a 0xc5421f84c4950b 0x12b43f54a878622)) (q (w 0x22da47cc8f90fda 0xc1a544c14100de 0x23bc0b34a8b8536 0xc2c0ea830691df) (w 0x1fcc2598802951b 0x201425987f4951f 0x2a4e25687c69523 0x6b419d4a958f8a))) (q (q (w 0x14e423b85f0835b 0x18743f44a978c06 0xcfc19b4a998c1e 0x1a3e34784ba9537) (w 0x127e24f83150941 0x174a250c3590701 0x101254ec5cf0356 0x18ac0b34a4f949e)) (q (w 0x2a7e14a89348c57 0x2a7c550c22504dd 0x1c8c3244aa3926a 0x182443585c2954b) (w 0x12ea553c59510d7 0x251c3974aa990da 0x2ab630484491557 0x2abe252860f08d6)))) (q (q (q (w 0xd261a4834d0d29 0x4d2558c4250801 0xbd2490c25d1242 0xbd2559c6110586) (w 0x157a488c6171222 0x18ec35d4ab586e6 0x164c2df463b8892 0x2ade29c851e8d77)) (q (w 0xc1a55cc5030add 0x2a9435e4abb82a6 0x1a4c32881368d7b 0x1a52328c4b10e6e) (w 0xc5a552c3a10736 0xbe2218c4370862 0x10bc52c4abd8522 0x2afe079844c94b3))) (q (q (w 0x76455a4ac18696 0x1b02561c56f0ad2 0x149422486e90dfa 0x6dc0b746e98696) (w 0x1bf60c781850016 0x26a42b58555062d 0x17842ee83be958b 0x2b261978404958f)) (q (w 0x802565c46b0899 0x644bd4a15942a 0xf44434acd870e 0x237646e84ba910f) (w 0x269c0994acf8896 0x1a8c1be49a78c12 0x12ea568c6b30e2a 0x4d2359c6b310be)))))) (q (q (q (q (q (w 0x2aa242fc3ed1232 0x193c09b491988da 0x141c27441378da2 0x1a64187464f8312) (w 0x2b4e20d84ba8d33 0xc1a56ac1a10329 0x1cd435b4ad785a6 0x1b2c25d47358c12)) (q (w 0x1822365c7210e46 0x11f45544ad98e5e 0x2b762358aa895b7 0x1c8639087230e5d) (w 0x2b7e2f5872f8c12 0x512570c04d0709 0x5644784ae3809a 0x2b9e36886b695cb))) (q (q (w 0x1c8630487210be1 0x1312574c3d9097d 0x19443044aeb829e 0x1a4c340465181e6) (w 0x182412e87370d03 0xff400f840095db 0xe1400d838095df 0x2bce15285d295e3)) (q (w 0xc1a57ac01f0711 0x101c25f4af782b2 0x2bee107830495f3 0x2bf6577833907f9) (w 0xcea57fc40707f9 0x4ca580c38115e2 0x109431a486590ca 0x2c1621284be9607)))) (q (q (q (w 0x9b4137801d0329 0x1e841cb879a960f 0x1e8605381308f37 0x1362584c373097d) (w 0x69c1394b0b89ea 0x1b3448b83ec961b 0x2c4614d826c961f 0x1752589c07304dd)) (q (w 0x2c5628584e90346 0x142c58bc18909d1 0x237646e84489633 0x139c2748021066d) (w 0x2c7619984f09637 0x2206273888109e1 0x2c0258fc5030b9d 0x2c8e18b8b2186a6))) (q (q (w 0x9ba592c1a50a25 0x1a5c1874b27816a 0x2ca60a884c48d2f 0xc3a595c42515f9) (w 0x10cc2e9430f8d52 0x1b0e36886c28d53 0x1b442b486dd1445 0x101c26246b78d6e)) (q (w 0x1824555844a8da3 0x130c1e984c49447 0x2cb619783fc9557 0x136a597c5030ad1) (w 0xa444884b3182e2 0x2cd614f85d29667 0x2282045c06d0115 0x13451448a191f6))))) (q (q (q (q (w 0x16e61ec85b891f7 0x1ea2431c61310c5 0x2b44d04a29853a 0x10e021899a815b) (w 0x2b2a4cdc04b14e1 0x184c45749a1894a 0x21c63098870915f 0x23d2453c2e1114d)) (q (w 0xba43d048f5853a 0x261e17e89868f43 0x24823d5c2910f55 0x1874347492185d2) (w 0x29c62528adc8d1f 0x25f2565c4a5159d 0x18444264acf8622 0x29be0258a6e909b))) (q (q (w 0xa316c62d0005 0x1894001462f8c5e 0x189e31380028c4b 0x59a001c6290005) (w 0x19540b346298ca6 0x195632b81668ca7 0x7320b3c65902cd 0x1cdc30441cd8cc6)) (q (w 0x182639986088caf 0x190a30fc7390c3d 0x1c8c0e646438e46 0x18f638a863c839b) (w 0x191231fc6930c7d 0x1c6c34d46458d26 0x197e38d865e8cb3 0x194a312c71d0c49)))) (q (q (q (w 0x1c3431346538e3a 0xe37980028c4f 0x18b232ac6f30ca9 0x1b1c34b462d8d8e) (w 0x19de34286768cc7 0x22a2317c6850c5d 0x12d43d04685834a 0x1a5e00289888d27)) (q (w 0x198a34dc60f14e1 0x251c350440b8816 0x5a428a856e8d8f 0x294c379c55f03b2) (w 0x1c5637d85648e1b 0x130a38dc4950985 0x251c56c471d88ca 0x1cce1a58aac8e47))) (q (q (w 0x248239bc3730ad9 0x191408b4739812a 0x1e8627c88ee822f 0x22a600380731485) (w 0x9ba4c4c8690d0d 0x18b433a4a7187ee 0x170c48e83ec955b 0x2b7604b8134923b)) (q (w 0x1a4a59bc3511601 0x15445294b3981e6 0x248605389209677 0xd8a59ec949089d) (w 0xe1c1c08b3f8072 0x15bc0ec855e9683 0x11dc31d4b438ad2 0x2d1616086308c77)))))))) (q (q (q (q (q (q (q (w 0x1a525a3c5a7163d 0x2e40054b49863a 0xb3c1844b4b817e 0x2d3e079812e969b) (w 0xeea5a8c4771581 0x25c4494b5380e6 0x2d5e31f808096ab 0x22425acc98905f1)) (q (w 0x215c2e24137826e 0x15a42798b5b85f2 0x13cc0b884ee96bb 0x1c0854b5f8632) (w 0x8a405c826e96c3 0x2d962818ac296c7 0x2a5b3c1d50421 0x9b25b4c0bd018a))) (q (q (w 0xedc2024b6b8342 0x2dbe19a840496db 0x1b5a363c6c70891 0x1a4417a46d7925a) (w 0x112c4a483ec96e3 0x247604e891c96e7 0x1b725bac277060d 0xc6c26c84490d86)) (q (w 0xabc0b74b778696 0x146c2f54b798552 0x146e49684490aee 0x1ca45bdc69105f5) (w 0x2dfe19d838696fb 0xd8c5c0c039000a 0x15b25c2cb011707 0xb0c46b4b878a9a)))) (q (q (q (w 0x2476143891c91af 0xb0c319c6330b85 0x15da5c4c59508ee 0x269a5c5c4c70b26) (w 0x284435a49a781e6 0xc6c26483e90a3e 0x2a5c6c39f0696 0x26b455b4b8f8072)) (q (w 0x26b62ca84c910c6 0x50a5c8c0bf0285 0x15044774b9393aa 0x75410945438a86) (w 0x2cca5cac30b060e 0xe642004b338586 0x2e662a6856a972f 0x2e6e13b85930ba5))) (q (q (w 0x2e7607984770895 0x2aea454c0791151 0x2d5c38c4b9f853a 0x2e8e18c84049743) (w 0xea25d2c01b0809 0x67427e430f861e 0x2e9e059840089fb 0x126624c849b062d)) (q (w 0xefa24dc5390bd5 0x2ea620183fd00e6 0x17ac2f781cb0a89 0xcac28284e68397) (w 0x2eae1a085688a8b 0xdf25d6c5bd05f1 0xdbc1b04baf863a 0x16fc27e85c29763))))) (q (q (q (q (w 0x2dbe0628b6e89fb 0x1b825d9c3190805 0x1b2c2f74bb58c62 0x198c37781ca976f) (w 0x1bbe04681348397 0x39a5dcc5950935 0xd042744bbb8116 0x29c09a4bbd89e2)) (q (w 0x2c3e58784ba977f 0xc5a5e0c3350805 0xd0c45d4bc3865a 0x2f1e03a826e978b) (w 0x2d0a5e4c1570985 0xc6c1f44bcb8686 0x3a408e80ea979b 0x108c262411d860e))) (q (q (w 0xc4c1958ba8979f 0xc442828b4297a3 0x2e5e0468b9697a7 0x2f5610d83990af5) (w 0x122e246848b062d 0x2992246c0c10805 0x15245974bd78682 0x2f6e14f830497b3)) (q (w 0x64a5eec8c90be1 0x2f7e27484e70042 0x9d4139823d0459 0x2f8e05f819117c3) (w 0x2f9613b84070ba5 0xc5a5f3c27705f1 0x107c18b4be98a1a 0x14242734beb8852)))) (q (q (q (w 0x2fbe0628bc097db 0x2fc6273833f1635 0x10ce21d8433062d 0xc2a21dc2430b6d) (w 0xf645324bf38562 0x2fde2818b1f17eb 0x2fe6189850d14c9 0x224a5fdc54b0ad1)) (q (w 0xa642e84bfd811a 0x197c0da4bff8b5e 0x1c0c2bb465f8c52 0x121c25f4c018e62) (w 0x30160d3856e9807 0x174a603c4f309b9 0x9342db4c098532 0x303615185d49817))) (q (q (w 0x143c2b581a70ba9 0x73c1084c0f8a92 0x304e23284be9823 0x16da60ac36d1609) (w 0x2f3260bc51302d6 0x3b409f4bcd873e 0x1cd639a8bcc9833 0x2f7a604c5a91811)) (q (w 0x2540984c1b962a 0x307e15e82f4983b 0xe02428c8510d89 0xd1c43e4c2186a6) (w 0x1abc46d83e90892 0x30962c985d09847 0x2c02613c32f09cd 0x267a614c381067e)))))) (q (q (q (q (q (w 0x132426c4c2b8176 0x30be2d885d2985b 0x216e198885b0805 0xd3e339869f069d) (w 0x140c0ca469f86ce 0xd6c1c04c318a1e 0x216c5c783869867 0xc8a5c7c32f10fe)) (q (w 0x4e1f683e90026 0xcbc5c780730805 0xdac0e54323965a 0xc945d441cb8bd6) (w 0x16542f74b8f8626 0x218643084ba986b 0x136a61bc3990809 0x308a61cc4f902ee))) (q (q (w 0xec418b4c23873e 0x30f614f83069877 0x1686331870b0b41 0x1682385c36d1499) (w 0xe0211cc2390792 0xd741c243c98682 0x30fe05e84008b43 0x8e42f54c41876e)) (q (w 0xdbc2b442398be2 0x3116281887f1887 0x1642623c3f50701 0x14345a14c4984ca) (w 0xedc2004c4b862e 0x2c861888b20989b 0xcbc43f8b3f070d 0xc441928b40967f)))) (q (q (q (w 0x1bce1b786f2989f 0xc22628c20d0ad9 0x310c5a14c5383ba 0x1bce3798a529887) (w 0xe2262ac0b104dd 0xd045a14c57868e 0xc442ef85dd1682 0x298e1b68a6298b3)) (q (w 0x2d0a62dc31907e1 0xdfc2314c5d89e6 0x2b342784c5f880a 0x118c1bf814498c3) (w 0x2c760c88b1c98c7 0x31960c8833309dd 0x2cb2633c3cb077d 0x31a6197840300e6))) (q (q (w 0x31ae03b806f1591 0x2202636c5090689 0x1c12637c4e70686 0xacc2ea4c7195ce) (w 0xc9c5f642b38a16 0x31ce0d0819297db 0xfb263ac329070d 0xe7c1f44c77873e)) (q (w 0x31ee2ca891098f3 0x217e04b839f10bd 0x247263ec0b9027d 0xfca48ec595073e) (w 0xe0263fc4491292 0x320e19f8c8188ae 0x2d02642c3271901 0xcfc5a04c878bba))))) (q (q (q (q (w 0x322e10d826c9913 0xc4419f8bc51681 0x88433b8698978b 0x23ca646c2350cef) (w 0xc12647c4bf171e 0x17ec5bc85d10ace 0x174a648c5f30aa6 0xf6418b4c938b5e)) (q (w 0x325e21a88f2992b 0x15a264cc4c50986 0x5ba64dc31706e6 0x180264ecb791926) (w 0x15a40d485c716ce 0x31861978c6096cf 0x299264fc50309cd 0xabc2ea4ca18bbe))) (q (q (w 0x32962e385689947 0x174c18383d91815 0x2f765ee84ba994f 0xf542db4ca988fa) (w 0x2eda656c5d11957 0x5b41094bb788fa 0xb1c4774caf82d6 0x32c6058814291df)) (q (w 0x18ca5dbc605176d 0x122659c6050b2a 0xa4c2e24cb586e2 0x2a65bc60509f6) (w 0x100a65cc01d00e6 0x109c2014cbb8662 0x32fe1c987ac997b 0x150a660c2910f79)))) (q (q (q (w 0x13c1c24cc389f6 0x307e1448c1e998b 0x331e07c80fb0c59 0x124624a8491062d) (w 0x7cc6394cc9897e 0x11b45654c738032 0x333610281fc9997 0xeea667c04f0711)) (q (w 0x65c1004cd18796 0xe7c4a54cd3942a 0x84100494b98f2 0x29261e98a4899ab) (w 0x335e0ff89f10401 0x246a66cc1c103f1 0x2fec52c491b812e 0x3376295856c99b7))) (q (q (w 0xe1a66fc14b0281 0xf2c5a94ce180ae 0xc6c5688bcc96a7 0xe7c59e8bcc95a3) (w 0x113c4a483e8967b 0x211642284da9293 0xb2c671c2a7060d 0x339e165830699cb)) (q (w 0x33a6172861d1121 0x13725adc4f516b5 0x13d4437c5c510de 0x65a676c29119d7) (w 0x6140fc4cef834a 0x33ce1b98a5299e3 0x33d635c863903d1 0x48409181db0091))))))) (q (q (q (q (q (q (w 0x3cc258813283b7 0x33e602c838499ef 0x136a67dc17103d5 0x2f2c3794cfd8db2) (w 0x2fd65fa85ce9797 0x18d267fc88708c5 0x15da60bca65182e 0x32e42014d018e02)) (q (w 0x12ac3e44d0387fa 0x8142b64d058ef6 0x1c0638085789a0f 0x26ea38ac6030e29) (w 0x19bc36f4d0984fe 0x18e40f64d0b89be 0x294605d8a509a1b 0x19e613f867904b9))) (q (q (w 0xbe2687c35b13f5 0x319c20149139226 0x344e1988a571a23 0x2a68ac0c10015) (w 0x241c66b4d1780e2 0x30400f801d14ea 0x702483cd05000a 0x335c669819702d2)) (q (w 0x346e669803b1a33 0x58a68ec8870289 0x335a68fc441053e 0x58a690c2010076) (w 0x34961818d2381c2 0x2512489c27f1225 0xed451b49458176 0x34a61c987ee9a4f)))) (q (q (q (w 0x19e2695c1c713b9 0x140c4f546798c0e 0x34be1b084629a5b 0x286a698c18d04e5) (w 0x2a687cd051a1e 0x15c687893b14a2 0x5144ea8d051436 0x343e50d8d0500ae)) (q (w 0xcc452b845d14e9 0x41c00589071276 0x286c02b8d0f0212 0x15c4e1445d9a0a) (w 0xc540708d1e920f 0x14cc68c836304de 0x2a8c6914d0f864a 0x343c66981fd04de))) (q (q (w 0x1d403b84050802 0xf40058c6b01fe 0x241c02b81450286 0x129422e84a70ffa) (w 0x27ec6828a1b0f92 0x29d268ccd051436 0x68c01f8197065e 0x29d602b81ff03fa)) (q (w 0xe14197803f19a5 0x2ec0058d1f870e 0x1ff44838d190186 0x341450d8057094e) (w 0x11763e484a508ba 0x139c27881a50325 0x294c1b78384894f 0x2c44381409a33))))) (q (q (q (q (w 0x227c06080bb1206 0x129468289d906f2 0x287c450489f8f8e 0x341444f8143027e) (w 0x134c6108316913f 0x295c1e584029143 0x14c5c849d98662 0x34ce02989ae9a47)) (q (w 0x9d413982950459 0x34de05d813e9a6b 0x137a69cc32f09e1 0xcbc2534d3b8632) (w 0x24ec4a288fa894f 0x12a43e18d05113e 0x42468a44a98f92 0x251425481410286))) (q (q (w 0x12a6682889f1276 0x5ac0d1822d04dd 0x2a44fcbe1032a 0x5d44ee4d15910e) (w 0x287c68a4d3d82fa 0x15da50fc9c31a0a 0xc9460b4d158992 0x35061cb87c89a7f)) (q (w 0x2a6a1c9e30af5 0x188c0054d4586b6 0x294652880c11a8f 0x1f2a6a4c3f5070d) (w 0x294450e4d4b82f6 0x341450f81451a0a 0x2eac1a18402943f 0xd042014a518ad2)))) (q (q (q (w 0xbfc15a4d4d8686 0x2a762e98a9d048a 0x28d250fca1f1435 0x28d620284010036) (w 0x353e44f801917c1 0x13c25d9c4071765 0x286a6a8c0190036 0x23ee6828a1f11f6)) (q (w 0x342a6a9c56d0f9d 0x5ec3e687d10992 0x11743ca85df0c0e 0xed420283190f96) (w 0x341450f813d11f6 0x58a685c7a90952 0x384220829f0916 0xf4c1928d0b04e6))) (q (q (w 0xed462f84050802 0x286c254813d0276 0x122e47d8d05143e 0x100247dc4410801) (w 0x2702685c16301c2 0x122c50e4d55834e 0x122c2f08a1c8917 0x16246a688a08917)) (q (w 0x13c427784030796 0x4f4245832f1592 0x341450f8a1b0952 0x22862b7889a8917) (w 0x2b240ca81a50342 0x122c0058a1d076a 0x286c09e8053009a 0x11742548a1f1a0a)))))) (q (q (q (q (q (w 0x1400480ca88bb 0x12a65a581448917 0x9cc13680bf1a2d 0x275e4eb85ec9437) (w 0xe1a22ec45d1275 0x13a249dcb430682 0x6844fa4a1d8a06 0x2fc0ca816b02d2)) (q (w 0x13124fac26f04da 0x1bc0054a1f8872 0x355e0a5810a9a0b 0x23626acc4c90a41) (w 0x165440c4d5b9696 0xc9c4794d5d902a 0x296e0b88a5a9abf 0x7326b0c36d06c5))) (q (q (w 0x73615f81b10a76 0xcea516c6031459 0x14e42f64d638682 0x359e19f833a9acb) (w 0x281a6b4c1010281 0xa4420982f910ae 0x45242bc6070c06 0x15e26b5c0f500fa)) (q (w 0x14342b44d6d8992 0x35c61c987c29adf 0x24226b9c4f10a25 0x6f26bac45d084a) (w 0x4642514d7782da 0x1f4a08cc4bf098a 0x1ea43e087c912ea 0x18b43304d798e82)))) (q (q (q (w 0x7440e041b5836a 0xba4514466183f2 0x35f602881429af7 0x41c49c4d7f815e) (w 0x360e17387949b03 0xe4c3e74a299452 0x1f0c1c98d529b0b 0x1dec0fe8d5380ae)) (q (w 0x7440ee8a291af6 0xa9c0b781590612 0x103c5654d7b855a 0x361e17487a89597) (w 0x15c6c4c3910f85 0x361c3bd81fd1b17 0x363e1a587cc9b1b 0x53418481d11b19))) (q (q (w 0x1f240b78d870ef6 0xa9c14e8d7b1452 0x1dea47ac8f5055a 0xe4c3bf4a299b0e) (w 0x11541e683be9af7 0x11dc5be8a2e9b1b 0x35ec3c54b7d8586 0x62c05a82749af7)) (q (w 0x1dec17287c09b23 0x2a6cac8f51b27 0x23d43e04d9780a2 0x36660258d9691eb) (w 0x365a6cdc1d30ad9 0x8140fc81ff036e 0x2e9c07081429b3b 0x218643085c29b3f))))) (q (q (q (q (w 0x368600c80570329 0x31f26d1cbbd066d 0x13c26d2c27500ea 0x68c0fc4da7899a) (w 0xe7c5654da9834e 0xf341dd4acb8c0a 0x36b66c487c89b57 0x5140a78daf80ae)) (q (w 0x23d44518d95027e 0x8040dc8cd69b63 0x36d61c887fa9b67 0x20e26dbc3910fed) (w 0x341a6dcc7f90726 0xe443e44dbb8aa6 0x5126dfc14f1b7b 0x1e4c0a04dc180a2))) (q (q (w 0x2c405780a901b2 0xb841718d951b62 0x227447a479391ea 0x28161c88a049b63) (w 0x370e235846d0ee9 0x50a6e2c18b0401 0x372644d8dc7829e 0x36c405881fd040a)) (q (w 0x2e1c6c24dcb9b2a 0x37363e1827503e6 0x1f546e7cdbb0f9d 0x113426e847709ea) (w 0x1a8435189470db2 0x28d43e2831b06fa 0x181c0b8818d0f96 0x1f4c3c980b101da)))) (q (q (q (w 0x15c3e18db1054a 0x1f341a582751b2a 0x1f0c3af87c71b9a 0x3fc03a810700ee) (w 0x372c6d880b100ae 0x12c0058d950f26 0x1a8e6ca8dcb00a2 0x367a6e5cb6f1469)) (q (w 0x1a8c4514d9f8162 0xa8414b816f11ea 0x36746e446a39b62 0x1c451818b00a2) (w 0xa5c150816f0162 0x37266ca88f51b62 0x1f4442a8a210b21 0x12ec56584cf0d9a))) (q (q (w 0x36cc207846d031a 0x181c3028dc70f92 0x1f4c05880ed04ee 0x5bc45181b90f8a) (w 0x36c414b82a50542 0x3fc3af807700ea 0x372400581070f8e 0x1e4c6ca86a30076)) (q (w 0x73c4518d5311ea 0xa5c150816f03a6 0x1a8c6ca88f51b62 0x28861d9810a8543) (w 0x14411681471b3e 0xa5c0038d911afe 0x9d40fa8d9e9597 0x2b2c005807500ee))))))))) (q (q (q (q (q (q (q (q (w 0x1a8c01d82a11146 0x23d43c98db10162 0x31ac02e42a19b2a 0x1d413a81f51486) (w 0x226a351c0c30016 0x1f0427188b70ad6 0x6f452181cf03a6 0x9d43518077080a)) (q (w 0x1e4e061800b00ea 0x50c45b8d0f13f5 0x30c13a818d0672 0x109415c48f5867e) (w 0x68c47a8acb82c6 0x5b406182750286 0x28cc1a989fa91eb 0x5ba687c0c302c6))) (q (q (w 0x7046878d53852a 0x1e4c0c6833911ea 0x100419f810701fe 0x1a8c0a18077080a) (w 0x2c03a82750346 0x1f423c9c0c30542 0x1f545c48d0f8bba 0x70414c87d30bb2)) (q (w 0x1d7c3e388f502de 0x181435187931146 0x41c07f82a104ee 0x101c03a82750346) (w 0x2c03b84050802 0x346451946a38186 0x33b43e787939a4a 0x1f2c0b782990fa6)))) (q (q (q (w 0x3fc15086050e82 0xc6420381a302e2 0x9d40c683390286 0x1014200833f00ea) (w 0xce247ac0c300ee 0x1014200833f0f26 0x1e4c67587e28f27 0x1f7c0b782990fce)) (q (w 0x3fc13b860511ea 0x100420381a302e2 0x63403b84050632 0x50c181807504ea) (w 0x5b456547938186 0xa840fe83030f26 0x1d413a81a301fe 0x1a8c00580770802))) (q (q (w 0x2282351c0c30286 0x1f0427188b70606 0x50c35188a31486 0x1dc202807504ea) (w 0x172351c0c30016 0x36823c9ca35031a 0x1a8c0d187931592 0x2c03b807504ea)) (q (w 0x228c3e046a38186 0x23d63028cca8f27 0x58a519c5d70231 0x1f225c4c2a10972) (w 0xc4c1df8b891466 0x2420183390622 0x28dc01a81430202 0x4240618793031a))))) (q (q (q (q (w 0xb0c31d4a338d46 0x175c3e687d50696 0x29541bb8537158e 0x23d41df87c9097a) (w 0x1f0c51984070796 0xe643e0875f0f8e 0x3b43038605146e 0xc4080803d0012)) (q (w 0x1a8c01a81430212 0x221c3c9818d0186 0xf2c220463b8d46 0x1f4c20d88f49467) (w 0x1f243a0875f0f8e 0x2e2606188b701da 0x332e3b9841b0e75 0x33ae40b841b0e91))) (q (q (w 0x40415083991711 0xd431d829f0212 0x1a144504b898d46 0x22dc1818b89080a) (w 0xd40a1863b053e 0x36b231dc0c30d46 0xd43c988b7110e 0x173a450c0c30d46)) (q (w 0x22825c4cb031a9a 0xd401d863b0402 0x17d4532463b8d46 0xce46a684bf0b9e) (w 0xae40b18acb0806 0x22860a88dbc8d47 0x1f0c150813f0d46 0x9d40d183af076e)))) (q (q (q (w 0x2c02b8a3500f2 0x18ec45280c30096 0x33b66a685148d47 0xa64676856f1b09) (w 0x7cc0d187c30d46 0x15c51a807904ea 0x2294061804b0016 0x355415c46a38c76)) (q (w 0x35c43e74d1982a2 0x1f242128d191a4b 0x8f403c84010722 0x4fc150818d04ea) (w 0x229402b87c30186 0x35560a58dbc9a33 0x4fc3e18d190d46 0x2294025800b00ae))) (q (q (w 0x178a351c0c30c76 0x36b268cc36108c6 0x365603c800b009a 0x3654521832f1b59) (w 0x365606184010806 0x33b41cb856f0f9d 0x2b246d64db18186 0x11044d488989b93)) (q (w 0x1f246d88dc90796 0xa6c0a883031b2a 0x4fc3518793053e 0x30c150863b114a) (w 0x9d42c784f08c77 0x2f8c0c88b6f066a 0x9d2351c0070186 0x1e4c15c818b047a)))))) (q (q (q (q (q (w 0xf2c5624d958542 0x845258d03158b 0x295c6c44db1800a 0x36c413a8d350b1a) (w 0x5bc3e483970f9e 0x365414a81510606 0x1a8c00380c319da 0x1440ff46a38c76)) (q (w 0xa6c0d381a30f26 0x372631d86a31b63 0x372a6e6c2cf02dd 0x37244ff81430b1a) (w 0x365400382751a6a 0x34d6061863b1b62 0x34d400c86a30285 0x1a8e31d8db10186))) (q (q (w 0x14469acdb302dd 0xa7c14c87930316 0x18ec0028db10d46 0x1a8e44e87c08c77) (w 0x1a8c0a1830303fd 0x2c060863b1b32 0x5bc10181f7036e 0x1a8c15482af1b32)) (q (w 0x246d94d958c76 0x1f24236875e9b63 0x5446d78db09b93 0x1a8c10181d10612) (w 0x80c0fc8d950c76 0x1a8c15482af02de 0x117c0854d958c76 0x2c00e8a4b028a)))) (q (q (q (w 0x65c4ac8d889b63 0x6dc6d84dcb800e 0xabc6e5816f03fa 0xc0c0a48d950552) (w 0x18ec35181510f92 0x1a8c0a887c91b16 0x10943e44db18c76 0x4fc03b84010722)) (q (w 0x15c6cc87c30176 0x2c10189249b97 0x50c05d801d02de 0xabc6ca8db11b96) (w 0x365631d86a30552 0x36546d8cd830f51 0x15242b54d958c76 0x1440d181969b97))) (q (q (w 0x360a6e8c1fd03f2 0x14ac0e04d8b9b16 0x68c0cb856d000a 0x374c6c581fe9ba7) (w 0xa844da83970f9e 0x36226c5c7a91b06 0x3622522c533148a 0x63c52281c114ea)) (q (w 0x26d46c58daf03fe 0x12e431d87a91b06 0x2020c7c2a11b2a 0x36bc0fe40998132) (w 0x18ec3d48d83031e 0x82c44c418f8972 0x1ea46c186a3031e 0x27ec6b8418f8c76))))) (q (q (q (q (w 0x13142618a5506da 0x1ea46c189eb0f9e 0x13cc31d86a302a2 0x36543e982770b8a) (w 0x108c4b24a458c0a 0x15c6b84965898a 0x259253ac7a91b06 0x362e31d86a302a2)) (q (w 0x374e31d8b290d45 0xb7c6cc80ff1a6d 0x81c0d1830903fe 0xa846ca89b5056e) (w 0x1a8c0a887a91b06 0x2043af4d378c76 0x30400580270202 0x50c0a0808d0176))) (q (q (w 0x374c52a836514ea 0x18fc150874104ee 0x1f240a88a450e32 0x20631d86a3031e) (w 0xc24040820b0f9d 0x360c6c58d37048a 0x63c3e481510f52 0x544368863b0d46)) (q (w 0x18ec351818f0f92 0x63e0608dc08103 0x18ee5058a051401 0x512500c12702c5) (w 0x23ea505cd1700ba 0x29161888315077e 0x1b1e30386c706f9 0x1fe253ac3910fd9)))) (q (q (q (w 0x11f440c4d378722 0x1fda6c5cdc30ece 0x1e844174a27944e 0x21826cac5950b32) (w 0x1272430c6070c0a 0x181448e449d87a6 0x2dca48ec4130c0e 0x1acc63b4b738c0e)) (q (w 0x370626487b48d67 0x2c3e3038605161d 0x1faa6e1c01d0285 0xe4c3f64dd38722) (w 0xc4418984a29bab 0x26ae6c589aa9baf 0xc2a6eccdd70985 0x14e43c44ddb855e))) (q (q (w 0x119420384c09bbb 0x100457780c69bbf 0x5c00e81fe9bc3 0x3796102816e9bc7) (w 0x17742684de78412 0xd0c5924de98a6a 0x17526f5c5d10ba6 0x16dc1ea8313164a)) (q (w 0x18342b24b259bd6 0x7fc01b81c09bdb 0x68c0b48da91bdf 0x13d42b24da9834e) (w 0x68c0d0830c9be3 0xc36281856a8347 0x1dfa6f9c50f1809 0x143c2b74df58722))))))) (q (q (q (q (q (q (w 0x37e6104856e9bef 0x15a2602cc050ba9 0x9142e84dfb8bf2 0x11326fec5af0c02) (w 0x15468b4dff8696 0x7fc1368273009e 0x380e6eb84be9c03 0xce2680cd0109b1)) (q (w 0x38161df8ba9000e 0x17340d583430a2d 0x382623587829c0f 0x33ba705c50b09d1) (w 0x3836003807304de 0xb72707c03d0219 0x2d0216dc2db02da 0xb76580833b06da))) (q (q (w 0x259c41286151081 0x2a6447087dc92cf 0x2a6614f826c91c3 0x384630e827f16b1) (w 0x21d626488750c11 0x39263fc39f18fd 0x104c3a04e138542 0x846814e158fa6)) (q (w 0x38660ee856c9c2f 0x1d2a70dc29f0ba9 0x208a70ec40f0826 0x387670e87550822) (w 0x387e3ff841b0e8d 0xc2a710c41b0e79 0x3692711c2070536 0x1e41164da58172)))) (q (q (q (w 0x161e12185871c4b 0x12fa713c5f5097d 0xd1c4fd4e2997ea 0x387470f88089c57) (w 0x1d1420887ea9c3b 0x38b6121826c9c3f 0x17b2717c58704dd 0xd5c2314e31919e)) (q (w 0x62c0644e33890a 0xd0457e4e3580e6 0x1b5c26d4e3787fa 0x80c16883048daf) (w 0x15b40ee816e9c73 0x38f601b81f89c77 0x9cc13680710459 0x390670c82de9c7f))) (q (q (w 0x5ba721c0b70f01 0x391e1678e458596 0x7fa68fc04f1a3d 0x10c42624e3d9c7a) (w 0x392e106816e9c93 0x25b426d4e4d841e 0x31dc638857c92db 0x6940ff4c71873e)) (q (w 0x358c1c34e4f8352 0x24ee188893a9ca3 0x394e18883630709 0x5ba72ac2b115ed) (w 0xd042ea4e578552 0x12242614e5987fa 0x397652a84c49cb7 0x48c09480310091))))) (q (q (q (q (w 0x1262118a488063 0xde42598a810f5e 0xc5421e412988ba 0xfdc5a94e5f8622) (w 0x363603b8d8c96a7 0x339265ac0331969 0x182c61a4ce582a6 0x28be3068a2e986b)) (q (w 0x2b0263bc4ad18ed 0x12c45ce4ac1895e 0x398625b8132973b 0x2f325a8c4af16a1) (w 0x182c60f4bcd895e 0x2efe25a8bbe983f 0x37c2255c4ab19d1 0x187417a4ce98c26))) (q (q (w 0x39662148e589be3 0x2f8a567c315159d 0x12bc39a4be3800e 0x347e0028d1e8e6b) (w 0x21e2319c6050c65 0x182c55348798c26 0x1ba625786e8954f 0x2cda5d7c4b3175d)) (q (w 0x184446a4b378622 0x2cf62578b3c91ab 0x217a4a4c4ad1291 0xb84489485f8962) (w 0x246e25a891a9227 0x38425bec61b16f9 0x3845654e1185c2 0x165e2cb8d949597)))) (q (q (q (w 0x2dda5adc2e316b5 0x185c5ae4b778966 0x2af630b8abc96bb 0x2e3a63cc4ad18f1) (w 0xba45df4d958852 0x2ee63098bb8977f 0x1cca650c5db1941 0x12b44a54733895e)) (q (w 0x2b462598ad09297 0x2e3263fc4ad18fd 0x186c5ad4b8d8966 0x398e2568c2296b7) (w 0x2ab2732c1d30ab9 0x26c11a82210056 0x15dc225844900c2 0x13241cf8c770afa))) (q (q (w 0x11641b142358c0e 0x5c5d24e67807a 0x39a60c58be0974b 0xb0c46a4e6b9452) (w 0xe7c47a4e6d8faa 0x39be26484da91eb 0x5145b0c00516c1 0x39ce1ac83849ce3)) (q (w 0x39d601084e319dd 0x32a630386051951 0x39de14a82cd0609 0xe443b14e7982de) (w 0x38f40e981c09cf7 0xa541824e7d83f2 0x3a0629581f89cff 0xb7a741cd630701)))))) (q (q (q (q (q (w 0x354a4bfc30512fe 0x296459a4e858536 0x3a262508e029d0f 0x157a745c0c904dd) (w 0x3a042b64e8d8622 0x3a3e05c8aa09d03 0x9ba568c34b15a1 0x3a140b78305047e)) (q (w 0x3a4e6cd81fc9d23 0x9bc0058079146d 0x1c0ca4e958102 0x8fc74bce3f045a) (w 0x1fec18d882e9d33 0x3a7619c84029d37 0x341a74fce7d0ad9 0x5c1394ea183ba))) (q (q (w 0x3a3674685149d47 0x28ba5dbc607176d 0x3fc63e4ea5925a 0x3aa60c68dea9d4f) (w 0x3aae05c822904e9 0x3ab66708e530675 0x25ba757cea904e5 0x14c4269496f8c0e)) (q (w 0x13a45de85169d63 0x3ad61c987f09d67 0x5ba75bc3930ff1 0x13d44204eb99d1e) (w 0x2f1c63e4ebb905e 0x2c409f4ebd8172 0x60632e81809d7f 0x13fa32ec14915ad)))) (q (q (q (w 0x175c71f44ff976a 0x2ed60d08e3e95af 0x1742760c14919cd 0xc7c5524ec38a06) (w 0x286c0c5800a954b 0x3b1e05f800a9d8b 0x2522764c24d0ba1 0x13c0054ecb873e)) (q (w 0x2752767c0551d9b 0x90c1374ed180aa 0x13d441e4ed38ba2 0x81c0b74ed59056) (w 0x368e6d184f09daf 0x25045e3c0b9178d 0x86276ccec51696 0x31dc3ff4edb9632))) (q (q (w 0x202a406c821101a 0x368a76ec8070b2a 0xd2c2924edf93f6 0x6bc4f385209dc3) (w 0x13640b884f30402 0x279e4398a1109be 0x3b8e18983150e19 0x1642772c08104dd)) (q (w 0x11ac3f44ee78b26 0x3bae29b8ca89dd3 0x15b2776c41b10c1 0xf3c2004eef8aa6) (w 0x9b40c1816e9de3 0xbfc779c2cb059e 0x250c1338e9e9deb 0x3bd6038820b1dea))))) (q (q (q (q (w 0x99c77bc1b903f1 0x250a77cc20b1d0a 0x1c477a8ef91de6 0x3bd615d89429de7) (w 0x3bce0558ef302b9 0x6e477c854912fd 0x82c2b681f91cfa 0x14a41b7855e92ff)) (q (w 0xc6c16687c30702 0x250c4b781dd1c76 0x63413387cb1ac6 0x13cc4bf81710306) (w 0x378c046856f0ada 0x38ea77cc7c50416 0x38544a185d3049a 0x3be40c18267080e))) (q (q (w 0x1f14779815712fe 0x28a410580bd0156 0x361c7508e8492ff 0x3bce105830b0612) (w 0x378c1338e3d0015 0x3a844a14ef98416 0x1dec779897f1df2 0x2e7447285ee9df7)) (q (w 0x157c56383fc9dfb 0x145418883131352 0x109459a4eff8d0a 0x3242b7856d1dfe) (w 0xb34126818d02b2 0x2c71e818302de 0x250c77d820b1bc6 0x1dec779897f1df2)))) (q (q (q (w 0x3c0620f8b349dff 0x1f4c2b6840f1dd5 0x2dc06d87c50ba6 0x1f5477f87c902ba) (w 0x93416582cd0ebe 0x2c71e818302de 0x250c15d820b1bc6 0x1dec779897f1df2)) (q (w 0xe1a4bfca291df6 0x3a42775c1ff0d0a 0x28a40c1897f0416 0x12fa748c9431d42) (w 0x3be61c08ea188ae 0x1c3434289a91682 0x25ba77dc15d0ade 0x1d0418d8e15012e))) (q (q (w 0x3bfc67687c49dff 0x1f0c2b787cb09e6 0x3bee15081711df6 0x1f442c88c591875) (w 0x30ee3ea85930b2a 0x136c2ef84c90fa1 0x15bc3e386d509e6 0x21842e1846b0e1e)) (q (w 0x3624027800b1876 0x3bec0ab87c90836 0x15342aa87cd099e 0x36ec68387d30faa) (w 0xa7c13187411d26 0x3a4413b82a11d0a 0x60c0c5818d0f96 0x3bcc105860502e2)))))))) (q (q (q (q (q (q (q (w 0x30ee514897f0ef6 0x3a4674281d31a0d 0x6b42b6852d0701 0x7e47488272835b) (w 0x25fc5148c3b0416 0x285e1078a1692ff 0x1cf261dc0b704dd 0x15242b64e439c86)) (q (w 0x3a4e4d484be9d23 0x218262ecc5d0b81 0x2612779c41b08fa 0x125452a497f92fe) (w 0x3bfe0d28e3e9df7 0x14e426486d70bd9 0xc6c4b746d78c0a 0x1c742f74f038826))) (q (q (w 0x156402381e09e0b 0x7861c987f6808f 0x3aca2acc3930ff5 0xf3c2db4f07831a) (w 0x20ec2ca88369e13 0x375623b8dd49e17 0x13d42bc89cb0ac9 0x197a4e5c6050992)) (q (w 0x296425f41c7838e 0x1eec2ca87bc9e1b 0xabc10383049e1f 0x3c4e1ec8c169e23) (w 0xf242894f15960a 0x3c5e0f883848793 0x18ba78cc4f50b81 0x9ca78dc0f101de)))) (q (q (q (w 0xfe40644f1d803e 0x3c8601a800a9e3f 0x3c8e303860515a5 0x1004202833f1499) (w 0x3c962098c76949b 0x3c9e2d683d30ba5 0x3a8a794c15d060d 0x10e40644ea38032)) (q (w 0x5c7904f2b884a 0x165427a86d69e43 0x5432981808daf 0x6061cf8b76802b) (w 0x15ba796c1ef0add 0x2f41374e8d9d1a 0x3cc60c6826c9e5f 0x3cce305872f1869))) (q (q (w 0x3cd64cc84f509b5 0x30d279bc20f0add 0x386a464c4bb1192 0x3cee2878f39995a) (w 0x175279ec5931669 0xabc28585d11956 0x56408e84c09957 0xab40ac830a823b)) (q (w 0x3d060618d309e7f 0x260466b803f1dbd 0x2f8c0c68da300ae 0x38c42bc4edf89a6) (w 0xa64151816e9c63 0x31a6634800a9e87 0x13127a2cc85062d 0x4f42014f478296))))) (q (q (q (q (w 0xc9421184c5070e 0x3bae02b8eea9e93 0x36da7a5c5670ba1 0x132418c88210702) (w 0x1b643e584db09ba 0x1ea417381eb0cd2 0x36dc6a587a89b6f 0x3d36112826c9b6f)) (q (w 0x21a6dbcdb70f99 0x1e5206ec24f01ba 0x30c47a64db79b6e 0x5727a7c00702de) (w 0x3d4650d8273016a 0x1f140c0c4c90301 0x1f443e587c70f86 0x2bc47a88a4b0f9a))) (q (q (w 0x36dc7a783bf0016 0x11942ed85d90bae 0x1264385850309e6 0x83479385d10a1a) (w 0x18042e984bd15f6 0x36de4a18305060e 0x36c21e80c302b9 0x8bc06e4f4f913e)) (q (w 0x14004816f1e9e 0x140c25e84991b6e 0x3c9c2e885d30a1a 0x83418385d70c02) (w 0x3d2c4a18afb060a 0x140c5ef40dd860a 0x3742d7816e9b6f 0x376182820d15f6)))) (q (q (q (w 0xb3457dc2d102dd 0x15c27a5c0dd1e4f 0x37428785d10bfa 0x174206ecf4b041e) (w 0x2b443e245a58b4a 0x1f343e887cb0f8e 0x2b46264880e8bfb 0x5ba7a5c2e70f51)) (q (w 0x2de406e4f4f8aa6 0x29c04a874681bb 0x85e0bd82169ea3 0x3766488c5101b9) (w 0x1d0430a841b1551 0x3d2c628c45d0f92 0x354c3ca87d3118a 0x32466e487c6918b))) (q (q (w 0x91c0b748c5918a 0x82c26188c50062 0x385a462c1a70606 0x7040fe4e17800a) (w 0x1dfa7a9c0050032 0x1d7a7aac4af0962 0x25c3e24f5781e6 0x1eba7acc7410ef6)) (q (w 0x3d467a8873f012e 0x154c2a888c50add 0x23162ed80dd0ad2 0xbf47adc5fb0ad5) (w 0x3d746fd88c49ebb 0x23147ad8304918b 0x3d76258877a9eb7 0x3d7e18385fb0ad1)))))) (q (q (q (q (q (w 0x3d764628f5d02a2 0x22527b0c2cd060d 0x1f2c3bd809502f6 0x5640a88f638e82) (w 0x3d6c10587951ebe 0x1f1c7ae87a9118a 0x134c2ed8bdf0f92 0x82c10785d70bb2)) (q (w 0x5d40d94f5d9eb6 0x7ac0f483a502fa 0x19344f188ff0afa 0x13241188cf70c92) (w 0x1f2c0b7877b0ebe 0x5440ab87cd0fa2 0x2c1c10d8e99060e 0x1e5410685d70bb2))) (q (q (w 0x23147ad820f0416 0x1d7c31b8cf682eb 0xc1c0a881570ef6 0x13a40b8816f059a) (w 0x1e542eb85d909a6 0x3d6c107820d0416 0x3d820bac175118a 0x5f64bf816f02a2)) (q (w 0x176c0be81750f8d 0x3d6c106820f118a 0x195a0bacf5d0f92 0x20b20bec17b1a1a) (w 0x1f1231bc7bd02f6 0x139c613831918f2 0x353c4e1889e9a1b 0x1f2c11a87c50186)))) (q (q (q (w 0x236c3968d891a1a 0x3d2c3648e8f0d5e 0x314420d8f2305ce 0xb34183814d0e82) (w 0x1f443e98dc902de 0x176426980dd0f9a 0x1e54106820f0bae 0x3d6c10581750972)) (q (w 0x176c3e388c50cba 0x34f427487ca8cbb 0x3ec07c81b102e2 0x18e409981e903d6) (w 0x8c44488657125e 0x1f4c0b7877b0c2a 0x19744bf87c70f9a 0x5d425c845d0f2a))) (q (q (w 0x3d6c107820d0416 0x17642ed85d709a6 0xf54456417581ba 0x23842d7896a8cbb) (w 0x1936539864c918b 0x2032470c6bd1739 0xb943bd480d95ce 0x34360a78a1e94e7)) (q (w 0x34f630d86171071 0x3d763db85dd0f75 0x3bf27afc28116b1 0x3bf616184770c22) (w 0x231a7b2c0710801 0x5b452e4f67829e 0x3e00789dc94bb 0x1ffa7b4c1510281))))) (q (q (q (q (w 0xa446f84f6b872e 0x2d1615e8b449be3 0x11e623d84790d31 0x9ca23dcb450bd9) (w 0x15cc71f4f6d816a 0x3dc667d84e89edf 0x393e2748e4f1d65 0x15927b5cf6b1009)) (q (w 0x24e22f3c5c10bce 0x4cc3c0493981fe 0x3dd650885209ee7 0x32e27bbc04f03f9) (w 0xa8462a4cb986b6 0xea61e183a898ab 0x382a1e1c4390ba5 0x14b41c24e0b830a))) (q (q (w 0x3dee2a68d069ef3 0x3df6484835911b1 0x26827bfc0ed1281 0x15c73949a19c56) (w 0x3e060108ce09c57 0x33c60c28def19e1 0xc1a018c2470061 0x1c745174def82ae)) (q (w 0x16a415485d29f07 0x3e1e70e8aa89f0b 0x250a310c0a30c41 0x47a7c4c23f047a) (w 0x33bc2b74f8b83ae 0x91412580e29f1b 0x3e4635e8ac09f1f 0xbc434386470259)))) (q (q (q (w 0x168e1e385a2825b 0x2af27c9c50d0add 0x176c47c4f958d0e 0x3e662fc856c9f2f) (w 0x37ee479850d1bf5 0x36a257bc2a715ed 0x39826e5c1ab1b96 0x140426d4e619112)) (q (w 0x26a41b983168a03 0x2f4c18b4f9b8ada 0x188604f86209f3b 0x3a27cfc20d170d) (w 0x296426240e98562 0x3e8e26184851f43 0x3e9626184951f41 0x1727d3c71d1869))) (q (q (w 0x168c2be4fa9802e 0x5ec33545a38af2 0x3eb67a887809f57 0x13027cdc3d31f35) (w 0x15545f44faf8b96 0x345a5f4c56d0ade 0x34c41368e3d1bc6 0x8246e54fb1831a)) (q (w 0x336671e8cd89b97 0x174a7d9c0ab0015 0x2ffc2d785130686 0x2c5e0d58b169f6b) (w 0x14022a3c6f10a8d 0x9b2378c6310dc2 0x38ca7dbc23f048a 0x60c71f4fb9877a))))))) (q (q (q (q (q (q (w 0x3c3659b8f0c9f77 0xa7c281820b160d 0x34de2078d369f7b 0x88a4f7c39f13dd) (w 0xac1a74223955a 0x2ab61cb883a869f 0x39a69bcd370975 0x21d44194fbf80da)) (q (w 0x1941114fc18636 0x88e13e82f880cb 0x17ba50ac04f1429 0xc6c4fe4fc388d6) (w 0x7740ea830c9f8b 0x3f2602a82009f8f 0x36d27e5c5931d85 0x34dc7e6ce7b08fa))) (q (q (w 0x3f461078df69f9f 0x182413988ff19f5 0x207a7eac08d1fa7 0x11ac53a4fd78c1a) (w 0xd0c21e4a758976 0x3f662e985d107a6 0x33064f98cc10e7d 0x27ce4f98a310e85)) (q (w 0xf7c7a8809d0e79 0x3f6e04d83489463 0x112a7eecf1b0d31 0x2f7a1f1c6c307c6) (w 0xf8c09b4fdf8342 0xfb21f1caa91122 0x2aa409b8ae7088a 0x24bc67b44459122)))) (q (q (q (w 0x3f8e28785689fc3 0x34de69b846d1cf5 0x2ec601f852d1761 0x39ee41e8fc11059) (w 0x3f0641d846b1025 0x20ea704ce090f21 0x33da7f2c76f0586 0x18743ec4f919f22)) (q (w 0x3f544494fe78ffe 0x3fa620486989fab 0x9ca7f5c1891c7d 0x7ac17c817104ee) (w 0x3fbe28185d49fdb 0x11e27f8c4d309d1 0x1c0864ff3968a 0xd9c1a74ff5800a))) (q (q (w 0x3fde283856e869f 0x3fe614b82271875 0x4ca7fdc61b0e55 0x190407e4ffd8c9a) (w 0x1c02e40fd8c4e 0xaac2d485d28c4f 0x3ffe155816e8c83 0x40063f985390fe9)) (q (w 0xb5c801c2d502dd 0x20d4235881085af 0x401e0ea8eeea00b 0x2cba804c5a91d85) (w 0x16a42e8500b8aa2 0x403e0ee856aa01b 0x1fe2808c1cf02dd 0x5ec7374e7b9cf6))))) (q (q (q (q (w 0x1fcc5e68826a027 0x1f3c78c87d2a02b 0x33dc3e34f198f96 0x1864307883aa02f) (w 0x338e1668ce2a033 0x2eee05b8bbb1875 0xf8a80bd0170ebd 0x224a1f1cdc91eae)) (q (w 0x8341824dc99306 0x104404b8444a037 0x40761068eee888b 0x106c3fc501f82de) (w 0x260c80b50218e8a 0x40861c89020a047 0x40963a0841b0fa5 0x324a810d0210975))) (q (q (w 0x106c42050278532 0x405c3bd50298eae 0x1d5c56e8790a057 0x40be23e8772a05b) (w 0x40c625d846b1b69 0x40ce41d847d0edd 0x40a27e0c3971f81 0x210281ad02108d6)) (q (w 0x40d4818502fa05e 0x40de0998782a06b 0x1dd2816d02d1015 0xa6c468477599ee) (w 0x40ee18a8b42a073 0x38fa81ec9ab1551 0x3b742f7503f9f6e 0x222820c80b1012)))) (q (q (q (w 0x47e08f812507b6 0x246a092c0971b91 0xb3c0ae43db8636 0x410e1068a8d060a) (w 0x9cc2028021146d 0x2f4619800aa08b 0x30ce5b78ac9065e 0x2cd42e884290a25)) (q (w 0x33ac53a5047853e 0x1f4a53ad0351032 0x26ac32386c915a6 0x260c8158ad38972) (w 0xb3c1818f8a99d7 0x260c4338a749f17 0x9bc824c08d206b 0x16345388b34a097))) (q (q (w 0x13842c84a718b02 0x171c27344e18ba2 0x138c70d504d87fa 0x13842bf904d07f2) (w 0x1386538826f1532 0x413613483f909e1 0x9cc827c4e30809 0x160c59a85d1209a)) (q (w 0x138653884e10b16 0x412a538cad32045 0x3348244ad3819a 0x8348078304a093) (w 0x138c0b78a052097 0x16348248273080a 0x1f142708ad3044e 0x13c2569c1250bbe)))))) (q (q (q (q (q (w 0x15ba824c26707f6 0x1104201904d89c6 0x28142a2c545041a 0x16240b7904904ea) (w 0x1f1406684b9075a 0x2b4c14f8295024a 0x41460669034a093 0x1104829c3d50b21)) (q (w 0x1014200832b09ca 0x33425c904904ea 0x414404681250f8a 0x41262ef8ad3053e) (w 0x49c076886514e9 0x29c44c182cf0082 0x2c1eb83d302de 0x2ef45b784010882))) (q (q (w 0x8a42c5858d04c6 0xa7c828808d2092 0x33425c8ad3052a 0x219609285df0f8a) (w 0x160c0b79043208d 0x78c14f8b07044e 0x4943e280cd0972 0x2348224a7190ca)) (q (w 0x78c583858d20a2 0x219409285df0f8a 0x26a45024a7594e2 0x5bc04484411f16) (w 0x3fd452583ad19d6 0x9d452180071c2e 0x1f1406684b903c6 0x41440468865024a)))) (q (q (q (w 0x177c5388a75052a 0xc543868a0494eb 0x100451b832d0882 0x23453a858d080a) (w 0x17744328a7120a2 0x177c3e280cd0972 0x138481a4865824a 0xa6c0c48273011a)) (q (w 0x29d67e88a0494e3 0x234137858d2089 0xa6c5388a75206a 0x49406687c510ca) (w 0x3f0425d48658bbe 0x2f6a433c86714e3 0x411c53ac20d1c32 0x2c1c113816f0b06))) (q (q (w 0x213a569c1e309c2 0x12e4433884f872e 0xcbc5664f8b819a 0x1f140f18b0704da) (w 0x412a7e0c865024a 0x34e47c58c590a2a 0x89c134858b02de 0x4943e28ad31f82)) (q (w 0x2342ef88651306 0x3f06197897a95a7 0x40d606684b9109d 0x295a821c58d1591) (w 0x9cc82181950b1a 0x31bc201504784de 0x1f145699046a093 0x2b4e432812503c6))))) (q (q (q (q (w 0x1f1406281e31f81 0x25ea7e0c12510ca 0x104093504783c6 0x5bc0058887059e) (w 0x164445683dd07b2 0x33ac3e2904707f6 0x31405e8fc1099e 0x177c09282650f8a)) (q (w 0x1774569829f052a 0x2b3413a404190ca 0x2b32132d043065e 0xf7613a8a430662) (w 0x1634200903b0881 0x31641328ced07ba 0x177406684b903c6 0xa7c3e2804110ca))) (q (q (w 0x2202020c12515a6 0x2b241978c4f0b12 0x40d453842658bba 0xf762ef898310da) (w 0x106569829f0082 0x24cc2038df710cd 0xa6c0b48b110342 0x160c59a4865811a)) (q (w 0x21947e88867080e 0x11ac3e34865811a 0x17c481449338faa 0x15b429b89330976) (w 0x1924323892d0d92 0x83c18282bb026a 0x21947c5829b1306 0x1042ef8983011a)))) (q (q (q (w 0x160c6f54865819a 0x15bc1ee49339fa2 0x6240d281a11266 0xa6c432826f04e6) (w 0xb2c73f40418082 0x21960b8889487bb 0x4d2499c08d1b91 0xd1c2314a719306)) (q (w 0xa7c7698f38959b 0x5c44c1866a95a7 0x33ae14f866b84e6 0x5ba6e4c9330cd5) (w 0x3e2e6e482951f3e 0x202470e8aa7100d 0x34e468c4f9f9016 0x33b42b74d1989a6))) (q (q (w 0x5bc1068d191f83 0xcfc22083d3062a 0x1d403c84050802 0x34665f082750012) (w 0x15141d5904d0809 0x33425c816f041a 0xa5468c85e309a6 0x100a7e8c4b9019a)) (q (w 0x84525820d158a 0x3f440ca8ced02de 0xa547c58f9f1a32 0x12e40f18dc904ee) (w 0x1044998ceb1306 0x2b1644c80cd024a 0x33ae41d8aa7106d 0x21fa6e4c32f2091)))))))))) (q (q (q (q (q (q (w 0x22045968bd11972 0x2cb6759832f18de 0x18e40f680290265 0x7b64488657125e) (w 0x227a65cc69b102d 0x3e2e5f08d4f13da 0x22a45f08021113d 0x3f4620084031f3f)) (q (w 0x3cda7f5c16b1fd5 0x5ac14d8e3f034a 0x1060208ac51e6f 0x2262562c5950bd9) (w 0xc6461b40418082 0x33ae6758838986f 0x3cea81ac29b1fd5 0x406a79dc29b02d6))) (q (q (w 0x1aec300501b85a2 0x215436484bb08ca 0x159c09a864b0c8e 0x5d42798983060a) (w 0x1aec166816e8d77 0x40d406e901b0fa6 0x273e43489ce8d77 0x1aec81dc295203d)) (q (w 0x1aee2eb9035011a 0x3ca42b384990c01 0x5bc1668e7f0486 0x5d4282901b04de) (w 0x12e481a86bb2076 0x159c0ba45058bae 0x39fc12186010d77 0x6947ad4f29859a)))) (q (q (q (w 0x8b40038195041e 0x3d6e13782731e52 0x3d6c14a829b203d 0x141455484651266) (w 0x1042eb898303c6 0x3748124505819a 0x141602080cd0a0a 0x1004202833f0881)) (q (w 0x3d6e2828a049267 0xc1280fc4f5139d 0x40ee1368b070342 0x34e2821c5d70081) (w 0x134c04687c510ca 0x1040928f5b0bb2 0x3c041df4865a086 0x572780c0790b0e))) (q (q (w 0x1d40368c3d0086 0x1744116816f0bee 0x10145f584e317fe 0x3fac2ed8f010802) (w 0x1802823c27304de 0x5b4166855d079a 0x161c1168a45077e 0x411c3e2455d80f2)) (q (w 0x41266e487c4a08f 0x411e2ec84d3208e 0x3d6c823829f2091 0x49406684b910ca) (w 0x1042ec904309a6 0x1c11648658a0a 0x38fc0d28195160e 0x411e70d85d30b5e))))) (q (q (q (q (w 0x1a6431780931125 0x278c3e8857b078a 0x17c56c8aa903da 0x164c2d78365045a) (w 0x86c0b88deb17d6 0x27445fe826f04e6 0x32420f6c1e3208e 0x6540d0830505a6)) (q (w 0x9bc139855d14ae 0x2aa42ed8893011a 0x78c25c85d913a2 0x40920f6c0cd03da) (w 0x3340f68407208e 0x3bc42da41ed83c6 0x49c64843c5941e 0x77c521807500da))) (q (q (w 0x18047c5816f000e 0x2341e28afb08ca 0x274455485db1126 0xa6c14a81e30972) (w 0xa7c81281ed053e 0x410c4328f5b03da 0x10409280cd1306 0xa7c27040418a0a)) (q (w 0x77e062897a824b 0x2d020f6c20f1fed 0xcbc43f856d06de 0x13861d98c32878b) (w 0x3732020c0410ef5 0xfe454d450599ca 0x160c2e8455d803e 0x219602087408b6b)))) (q (q (q (w 0x260c25c85df2079 0x141481e49d19576 0x21944e889830972 0x177c43345058bbe) (w 0xb7c0a9830b041e 0x9cc046874113a2 0x14140b581690312 0x84a282c0411306)) (q (w 0x2b9c63b486783b2 0x1d7c07987c693a3 0x2aea57dc1331537 0x30ce6728abb9b9a) (w 0x1f54554847d0ebd 0x260c3a08c331de3 0x14162828feb0082 0x386a550c0ab1541))) (q (q (w 0x16342004f5b8a06 0x205a7fbc0b71876 0x1f1425c840f07c6 0x7b43a08c331fee) (w 0x3d6c02089830bbe 0x408a1f1c505080e 0x30cc4c18891125e 0x1042f087411fd6)) (q (w 0xeac5dd4ff787c6 0x1f12811c0b70802 0x408c81ec7d3081e 0x3fdc2f188651866) (w 0x101c7ad83e31fd6 0x9345ed43e38a0a 0xf440454505995e 0x2dc61d840101ca)))))) (q (q (q (q (q (w 0x3961f188988117 0x2c1a1f1cb251c7d 0x1e444f4b25847e 0x100c20082730042) (w 0x6527fbc0b71876 0x2ed418550238042 0x3a5e74b8b06a087 0x78c58382271575)) (q (w 0x6845fe82729577 0x2aec0a9830b208f 0x2aee43280e51306 0x5bc1068e190609) (w 0x78c58382272093 0xc12826c89901ca 0x5ac0b482df208e 0x2aec4c1904d208f))) (q (q (w 0x20c47858d6c9577 0x16546b2504d906e 0x20a4417882b104e 0x30cc0b59042a0a3) (w 0x30ce55d886502a6 0x2cd418380db0cd5 0x2c1c74b8243047e 0x3944c181e3208e)) (q (w 0x19ae6198abb10ca 0x3bc42038ff72079 0x3944c181e30cd6 0x1dec6198abb10ca) (w 0x39414e874081cb 0x2e7c43240418082 0x1f1a072c04105a6 0x1d7c4d3866b8bb6)))) (q (q (q (w 0x1064c1804101ca 0x3963af89a70f8d 0x13a2020c0410ef5 0x374a432c1890352) (w 0x269e43486c91f9e 0x2aee55483972065 0x12e455d840f1ed5 0x3b046e68306973f)) (q (w 0x7b40208c338292 0x2f4c2d3843c9ba7 0x17747ad8ec3024a 0x3dae113816e824b) (w 0x3e1a7e7c0c304de 0x3fde25c8f879356 0x9cc825858d209d 0x3f3e0618fcf04de))) (q (q (w 0x3f3c2ef8dd31fed 0x12e4092804103da 0x8e01181b29ba7 0x16ac2c884c70a4a) (w 0x22ac1c48317068e 0xe641d08319009a 0x2c3c01283f10016 0x89c137808d017e)) (q (w 0x1b8c3578b630462 0x31648248f230d92 0x1f143e9846b1b12 0x1d043ea87cd0f8e) (w 0x4947e78e1d1ba6 0x10425c85df03da 0x83c0b741258bba 0xc1c18582cf0b57))))) (q (q (w 0x5ba6e9c1491d82 0x42c2544fcf94ea 0x27da7fbc0051d46 0x89c82489f782d2) (w 0x78c0928dd313ea 0x149c64f41258082 0x30c21e833f1432 0x140c7618ad307aa)) (w 0xd740054dd39eb6 0x374c2f08f86a067 0x7c3c4b90082 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,220453289410566),(7,2619671869839319908362),(9,846849518089057878094811643982),(10,21460425780732100826431527),(17,32340684347767820887728146),(24,544755279439176704206725972125),(32,58337423016375951754510383),(33,9334975834338937225364),(35,41875550224947326936498484848213852298),(36,1013431426891849943),(50,4206091864025759563782),(64,118209916428351),(69,65289927187904618030137497),(76,5679292589441038801361746496929799),(86,118211795427475),(110,139104932995265),(114,8043483048054287220767),(116,9187451432340479484054),(126,1106930760056754487302),(139,1950109220213071898),(140,76170628652458287556034715),(141,1013416031312666777),(142,1013428676367679641),(143,465519862336850895076083253388),(146,343045006045216552943277681609515341692975),(148,8154438261760695328822),(150,19647332235249630121771030),(155,4722789855321559089174),(179,222104838832168),(186,139104396050625),(190,38689426680319771282890794),(192,284758551638698843234070356047),(199,968370137823658119),(209,869298093518282912),(214,328071252449644970427858370765883822096518),(217,32340684347767820887670790),(218,1697298636805591089158),(227,2250736989464842010634),(229,940873120095325174620853338196),(230,126034686140906647232815133),(237,66498447071048940483936394),(239,64987400648146177106362519),(240,133054732320881),(246,132506654875817),(266,131954281685166),(267,257522660594037598166517669910),(273,11806492703664705560617),(282,33801083857721863552019794666867746810705874436121),(284,7707632599821051413454918989324364),(306,614091710584567811828033904790),(336,12416393279),(345,1121523315305160857),(363,139100905865373),(365,138551351550108),(366,579425459774628592790361669766),(390,1121528814205984944),(391,4206245004558790656018),(401,127008090284239),(420,3357685767219580125190),(423,477427745224744987),(468,12470512453119216607250),(481,1121530462734844057),(482,72846414748459278966317232),(484,8855486620551492485288),(493,31133086873890276581302297),(494,869295345544593565),(497,623997044361407791257462694068),(517,1824024375511933004),(536,123709622419609),(537,136903761952921),(541,1135041812513849523),(546,316941969976580766388065656857),(552,1013430327178846411),(558,1835103),(572,224308761469021),(573,1012749804811233951241069928488),(581,963870386017198219),(582,972895730300870791),(584,123709890822301),(588,139103053611165),(589,114852675792886373922201692),(590,8265136760400859725980),(591,1135030266232520860),(592,129207314800838),(595,69823804979453883109982342),(596,824246153319137418),(597,235301998436383),(624,8966158071747718013111),(638,931039717589282765553613455448),(639,4427691511729749327912),(640,891425031574052344718489354278),(642,75264672256576809529155758),(653,4650209049288385189583074884517069763633700946),(657,1914089222441615402),(673,4612194985114302054440),(674,2765620475205551811751204051486628568527732886),(675,15053101672080754704428),(679,8670987641972487217325),(684,138552290541681),(686,119310837670039),(707,16443400371),(715,623991297499098549949783703596),(720,129206508961931),(721,921139219441970303187357696050),(722,1139547611231748280),(725,1085473625149415596),(730,1121529913448792243),(732,136355885326525),(755,7627097173532180577970737516093496),(766,73148646198859336564539471),(772,233105055793214),(783,122106267599560895718228032),(784,1751930493697449994),(785,120410415939723),(786,216055242899462),(787,927837190616113290),(788,213308745809960),(789,4206091864026900660242),(790,222652312666118),(791,224851335921670),(792,224853617901608),(793,309521584107447415906389950520),(794,9187577558973267247304),(795,9150620988537844391975),(796,3547439),(797,16107962574),(798,3449113),(799,3547417),(800,1121529912375025817),(801,3416349),(802,3547421),(803,3383583),(806,157784079720490),(807,1085494518957400233),(808,38689094625415644018090006),(809,216057524879400),(810,220455571390504),(811,237503102304318),(812,3187015),(813,788217906391629963),(814,1135043461982658745),(815,1918668573440794230794),(816,8633927503594411835530),(817,27179778124),(818,3383599),(821,2072666),(823,238048428548134),(824,3186995),(825,26038927436),(827,3099395307645188857874),(828,3505174138220519301142),(829,3449143),(830,1058466322848465038),(832,3547447),(834,136355079839911),(839,29319919527920163474620476),(840,3547457),(841,1288077325875011610),(842,378344151349018630),(843,7896138818633998917771),(844,27381104716),(845,563003285842886718),(847,477427745224744970),(849,12886392895),(850,3481935),(851,3514703),(852,1121530461929537689),(855,3383639),(857,2596433184796368979650289248952342),(859,12655551931824233791558),(861,1139543212782264497),(862,2842911),(865,3514715),(867,27808651527896491276943423),(869,14056995498251604688984),(871,3514721),(872,15100805209),(874,3383655),(875,2535600816706752625042968336105510),(876,3449191),(877,3416427),(881,3383659),(882,1103514963975757970),(884,32342381650910976496230442),(887,1288112512864600095),(888,7261399777570449922909246547361830),(889,76171477306278366437531848),(893,3481969),(894,8523206506205483950226),(895,15237533085669964701778),(896,1616856045618741298),(897,3449203),(901,121510599155912),(902,76171477306278366437540040),(905,968361341193633926),(906,1914091971288039519),(909,123708816752797),(910,15100805213),(912,38690238400127003955544124),(913,190773858123838),(917,576512433712513084),(918,3383667),(919,209465555796030),(920,230906032537662),(921,38689574245281106435366974),(922,316947410474810426097557692478),(923,132505983885488),(924,3468240117676453912601),(954,86447493964088853303640095),(969,12886327359),(971,927837191353917486),(973,131956429144110),(976,36573880323514957748928556),(981,7084297404314104045593),(1030,1062225701984066208323351543830),(1057,1094495120471548102),(1058,1445712661903589414),(1059,2941231),(1060,113813010866315),(1061,9150621011627119288416),(1062,563001634830401565),(1063,9150666047626010173529),(1064,1562819443804323896),(1065,4722789856972504293398),(1066,3449209),(1067,36574175471426185154011161),(1068,3088753),(1069,118761685901447),(1070,2596448045819016551326958003372054),(1071,34759975017706604036612121),(1072,36574286124867380446748728),(1073,13872496542763753201752),(1074,1040455771018895529),(1075,1080994214576505000),(1076,227057741840446),(1077,38690090862203211029659704),(1078,194072393007166),(1079,316949223900487379383126261798),(1080,36574286196931022469922886),(1081,3481959),(1082,316947410622438425180156444710),(1083,1697913690944749606),(1084,36574286196931022201487422),(1085,968389932254576791),(1086,13893189703),(1087,127008023109834),(1088,9150666051479267770566),(1089,113813078196363),(1090,954876934080757899),(1091,13892804747),(1092,3547423),(1093,11142297325370740170794),(1094,131956025860186),(1095,113812742398087),(1096,235304079048766),(1097,576512433510932502),(1098,423364206046470166),(1099,13892698183),(1100,1966177),(1101,1966304),(1102,12214345791),(1103,73148498413213370851410054),(1104,106113677910095),(1105,11677474879),(1106,968374535870169230),(1107,11437526296992653131814),(1108,1035943925054292115),(1109,113813212414091),(1110,1135043461982617785),(1111,1657391190910009385),(1112,316950433453541338962274746424),(1113,37783396483988588098945080),(1114,101717040849042),(1115,1013416029701980302),(1116,8154325639884241059904),(1117,139104396075240),(1118,123709823656089),(1119,1139534415481282713),(1120,1044962122311065775),(1121,1121523865665077401),(1122,1103505066894467201),(1123,123708548317337),(1124,2596457950851484390714305753579580),(1125,968361891486441614),(1126,932341340871843994),(1127,3121523),(1128,1085473625417785504),(1129,1008911880251514910),(1130,37783211921949166332772408),(1131,38690238436154699650940957),(1132,119861130018911),(1133,3383643),(1134,316941969976585272188461531210),(1135,15033958529),(1136,10588994098295986184221),(1137,1008926176184377434),(1138,3121499),(1139,716158662817759366),(1140,87421711769734),(1141,1135011022027235484),(1142,9298028309044847181980),(1143,37782031258268655189032989),(1144,139103321718937),(1145,139103322218696),(1146,284755528844466903999616098330),(1147,8043496567099238236206),(1148,119861130412127),(1149,614085967264501865862002835606),(1150,139103322202272),(1151,3481903),(1152,4722659250934043238438),(1153,67705712620638843091812430),(1154,932332543839166598),(1155,968387731083485319),(1156,117661569892447),(1157,986375739971616902),(1158,120407194820742),(1159,3383607),(1160,36574286084320138648584248),(1161,4722659247084544401430),(1162,10588710352276196474902),(1163,3449175),(1164,38689205319406831901589533),(1165,3247018808627530293273),(1166,309521584070549423609587621913),(1167,2596448045819238029366477877346326),(1168,3468379729814993911839),(1169,113813211955339),(1170,792729753295634571),(1171,869298093920985248),(1172,1139516820342284448),(1173,1040432131183337622),(1174,3416445),(1175,3514655),(1176,1121530462063755417),(1177,74961665925842512922214550),(1178,106114953126063),(1179,932341891634380959),(1180,720663362091032723),(1181,9298244509316563935374),(1182,986407080079573139),(1183,788217356300238987),(1184,932341340804694166),(1185,1085473625686343855),(1186,986406526632845459),(1187,3416411),(1188,27506309415048039130251290),(1189,34760011924706101771681818),(1190,1134993976173994014),(1191,136352327803005),(1192,1116998271308406814),(1193,139103322177736),(1194,9335174030111037726936),(1195,9335174030110500782264),(1196,127008023109774),(1197,1950092725592473622),(1198,104576326571191325424279578),(1199,1117010363989803073),(1200,1139547611231748312),(1201,136352327802993),(1202,139103322169504),(1203,138555109933185),(1204,139104395829424),(1205,136354475802753),(1206,1544791853705740326),(1207,257522661258232982507863982102),(1208,7969961814927749578899),(1209,113812742463627),(1210,1121520015226888345),(1211,1085473625686253728),(1212,1139543209829310624),(1213,932353986195079302),(1214,8301989710103177642144),(1215,132504104452159),(1216,1040432130981970062),(1217,10603716655),(1218,11678236735),(1219,8523265060698026549423),(1220,176480206962750),(1221,9297942725251046023214),(1222,1085464278965002406),(1223,132502896615590),(1224,1117012564959494239),(1225,13208413754460270542886),(1226,1117005967889727583),(1227,1117010365936238687),(1228,8929278060856559296542),(1229,1058442130840871051),(1230,132506722082989),(1231,972895731307430035),(1232,856717075553724774155067023386),(1233,16443138194),(1234,869295345141883022),(1235,5111781303064838606024003596042302),(1236,132505715417264),(1237,1135030266030686301),(1238,309521584070648513799190675530),(1239,127007485706375),(1240,16174678121),(1241,113647919167122581708537912),(1242,1116994424628682904),(1243,1085495066498637985),(1244,427877702486581286),(1245,3800457156886654279727),(1246,175928236318776),(1247,113647919167122581708767288),(1248,132503567728809),(1249,118211392684167),(1250,968361341596418201),(1251,864792845160399020),(1252,8486484158686758821927),(1253,2454458798891753094050231674724402),(1254,1135011022362738844),(1255,38690090808160015501213752),(1256,15827824379233628250134),(1257,118208171532426),(1258,113809588076679),(1259,13909421561056567590972),(1260,968391031765778567),(1261,1117012568180719711),(1262,1918659564040838266886),(1263,113643749955256794804297784),(1264,9298275992726473170974),(1265,3416435),(1266,13688060629973029552184),(1267,1052321877630205010848246415430),(1268,1715941834356523112),(1269,132506721984687),(1270,113810661818503),(1271,111830250545370408986271794),(1272,128654740119690),(1273,1116998270905163831),(1274,5111736730875752244242743737704604),(1275,76171218835661061243609244),(1276,9298244486775031799964),(1277,113813010899103),(1278,13208332681418425950255),(1279,932333094467453063),(1280,4543804502870635784723267683778700),(1281,11806492734451232522295),(1282,16107815009),(1283,113643491664804369251631160),(1284,94018982895755),(1285,62266284428245547189616774),(1286,118211393175753),(1287,1117027414004408500),(1288,3481963),(1289,103915594293390),(1290,932341341543014539),(1291,1085473625686335657),(1292,132506990731465),(1293,828762947891486858),(1294,1121528813870399654),(1295,136904298463385),(1296,73450176591885711155806346),(1297,38689094629935189986885658),(1298,1013416029702013078),(1299,9298248997517256466510),(1300,12215107647),(1301,986375739971551366),(1302,113643491624267574021652505),(1303,14020088508102268911676),(1304,6715326495140123959319),(1305,9150593986187641815192),(1306,8486470663288824971407),(1307,8486470663288824971398),(1308,116008879734918),(1309,1013428127551529110),(1310,15101239507),(1311,1013428127551553686),(1312,131954280882240),(1313,8486326530506415587462),(1314,5030636812392518036413970671386770),(1315,1013430327178854600),(1316,1013431426891849928),(1317,118211594215559),(1318,995413729243398294),(1319,118211594494102),(1320,1085497266998419606),(1321,1117025214578606280),(1322,123709622509772),(1323,968389382498336903),(1324,136904298930380),(1325,100615380688935),(1326,1116998273120706712),(1327,1013428127350177942),(1328,2454451367926602397904283508342822),(1329,121510196502728),(1330,9298280542513307254996),(1331,123709890977992),(1332,995415928669397142),(1333,7969961801734012715155),(1334,113643749955257344492765209),(1335,616566683083154481839636471947),(1336,10552249230583188938774),(1337,10603733055),(1338,1121528811319910573),(1339,1035929630799093894),(1340,69519986919886462005698694),(1341,136904298913952),(1342,106115020226720),(1343,1080970025589129376),(1344,981897980679020598),(1345,981897978665754648),(1346,123709823656095),(1347,9150598488137598763160),(1348,8301904115868982468750),(1349,869298094457823392),(1350,106115221528736),(1351,1053959974374162527),(1352,1080981572138434655),(1353,14630510679),(1354,14631485535),(1355,940872212958198064136441004061),(1356,1121502422369714342),(1357,119857236664347),(1358,75264635255000071962632344),(1359,869296445190447279),(1360,828762948898070675),(1361,7121267468502220062867),(1362,31133197554356918801719306),(1363,37783396492988639521259576),(1364,4722803383716721393726),(1365,15101239456),(1366,138554572243041),(1367,4612122917624525439038),(1368,1121520016703504534),(1369,11806479192865823457309),(1370,1135037413930541228),(1371,13356005721448725102666),(1372,136905372786864),(1373,623994321104969201381947408446),(1374,1441218405574623257),(1375,104575551798932479471247389),(1376,104576031414278396255133725),(1377,1135039612953886941),(1378,114852675792889122835497020),(1379,129206845071506),(1380,1040449725517127830),(1381,537330963897042314827213840540),(1382,990912328638873675),(1383,1013423729370775712),(1384,8486484121854260568154),(1385,76171514204269011489185942),(1386,1035925232752582790),(1387,1139511873076887718),(1388,228707009282110),(1389,38690238350587407786033181),(1390,10551960996359753162777),(1391,38690238436163497690366014),(1392,113813010768011),(1393,932332544376094859),(1394,139103321989273),(1395,3514711),(1396,134705275666645),(1397,123709554942105),(1398,38689094494807957900247062),(1399,118761685926023),(1400,13893189767),(1401,1121530462130856089),(1402,932356183674699911),(1403,1013416031648391321),(1404,15101296729),(1405,10552519480648846000159),(1406,8486475169637500305608),(1407,118211594469465),(1408,1035945575932575944),(1409,75264635363109005894017224),(1410,136904298954967),(1411,8486331036855090659496),(1412,130307229155533),(1413,13208413754460270772294),(1414,824256049930616982),(1415,29319845722928921511976982),(1416,869295345343209638),(1417,950360688727310483),(1418,1121523315976634537),(1419,1040455771153162409),(1420,1121523315976364201),(1421,8560329705974331457736),(1422,1040455772629557383),(1423,1121530463808970968),(1424,1058472370632253645),(1425,8671005660219757420744),(1426,69520208325863988654358696),(1427,828762948696744071),(1428,123709555220639),(1429,75264118786712700272099528),(1430,5030636817228700979763500968902807),(1431,136905372827879),(1432,1612380482799722594),(1433,309521584107429388863429386265),(1434,1121530462130938039),(1435,1035948325181448397),(1436,10551947485560401289245),(1437,9335169526511208865992),(1438,284757342233196325944452268058),(1439,8634116677871190270156),(1440,1053962173465329862),(1441,1135039612953886924),(1442,1842040971433844776),(1443,9187573055923462799573),(1444,26297235985448724523532298),(1445,100615985488010),(1446,869291496716894365),(1447,10551960998556696027158),(1448,104576695564619044209549341),(1449,119861331779735),(1450,4722789869067534852121),(1451,1072082673193328156632066211850),(1452,576512433712513080),(1453,36574175471422335386845231),(1454,72846488039968136470446136),(1455,127000640020519),(1456,119857237680263),(1457,1094475876803010707),(1458,9298280541963685781725),(1459,5132066196709925222530980943110318),(1460,118209782145162),(1461,828762948696940713),(1462,1094492920239800467),(1463,1040449725516931207),(1464,15975456864323064266808),(1465,227808473537925018619830550550),(1466,106115489857593),(1467,2170475350252355925755882562535503),(1468,136902151184556),(1469,1950129011758170168),(1470,37783101309053012338475037),(1471,8486466158039527440518),(1472,8486466158039729242251),(1473,579425459663930110101102878920),(1474,70730646931632093518201032),(1475,132506923172013),(1476,616567892894588976283856330902),(1477,1666466567536140370),(1478,284758853980834210783664201807),(1479,8929206035155875651785),(1480,824246703410495623),(1481,932333094467387527),(1482,8855306451275415355552),(1483,118761684885527),(1484,1085496718383251629),(1485,136903694131257),(1486,12765709898993713274909),(1487,5111761496022365239427596397822014),(1488,933433388793365565843364298762),(1489,118211594076231),(1490,118211594018951),(1491,972895731106177177),(1492,8929206035155875692742),(1493,132506990485703),(1494,96718788480646488867217470),(1495,1504250109599760391),(1496,130305953980587),(1497,118207567044679),(1498,8929052894624254140585),(1499,37783211944479808920453149),(1500,114852565094406983399596124),(1501,65289927314005958895829145),(1502,127008761258150),(1503,157236001693727),(1504,1040450275608019079),(1505,968390481809039495),(1506,9335137988668561154249),(1507,828762947421692051),(1508,123709823656093),(1509,623996742093032377857200455883),(1510,103367400792108542938767439),(1511,123709488177312),(1512,8929264583050610270409),(1513,1135039612953878729),(1514,1666447872617250931),(1515,76171514204260216671379655),(1516,1139547611097555175),(1517,1121502422705299632),(1518,316950432973853928304224698428),(1519,8560329705972183711912),(1520,1089971726278901906),(1521,1089998115698892935),(1522,136905572950073),(1523,1441253594174595134),(1524,1121528812594921645),(1525,136903762043084),(1526,1121523315976560841),(1527,1040450275608289415),(1528,8560329705974532849870),(1529,1121502421899804825),(1530,9298280542513307295960),(1531,76171514204273961841959128),(1532,9298280542513911234761),(1533,132506923630797),(1534,680113918785863711),(1535,1139547610493149365),(1536,38689906390261073732845630),(1537,139103322202328),(1538,1121528813937426601),(1539,1612416766616059942),(1540,1121529912375042229),(1541,1135041812513849533),(1542,1121523865061089449),(1543,9335174030111171870889),(1544,864788446912536744),(1545,15101263965),(1546,1121520016703463627),(1547,623997044361407791259610415304),(1548,87971601760283),(1549,75264192600716640590938286),(1550,86441664369585258934517785),(1551,11806479223652350410805),(1552,129206509478086),(1553,1022601038604063690028279857239),(1554,136904768422005),(1555,1044962122311327951),(1556,1035947225669820618),(1557,972895731307503763),(1558,13208386729564038815814),(1559,1121515068766748853),(1560,9187564044322335940742),(1561,869295894427852957),(1562,14020088512500852293692),(1563,118207566995527),(1564,13208413748962376736809),(1565,968375087236792473),(1566,1121502422705299616),(1567,972895731106373779),(1568,1094493471136735379),(1569,1135039612953886923),(1570,9187564043225576104141),(1571,977399330801049802),(1572,73753441132041179422449815),(1573,9298280541963685626060),(1574,1094493471136465043),(1575,1053962174002225353),(1576,1008889887535628350),(1577,1067459226371465376),(1578,824256599015235647),(1579,113812742193227),(1580,1135040712935071945),(1581,12618469214426132832278),(1582,7626810005599242537875320337236024),(1583,544759813907237043329574289551),(1584,8523413693780991525022),(1585,544759813722756087395885727894),(1586,1044962121035997319),(1587,1089990971155439762),(1588,8523368657784717525126),(1589,1040449725315375251),(1590,1121523315305423046),(1591,9150666051479267909830),(1592,284755831186615783449415794710),(1593,100067437764751),(1594,113812943519879),(1595,12618090910408166268950),(1596,12618090910408166268998),(1597,309521584070535900716010537016),(1598,824246703410593939),(1599,34760011924705551143452694),(1600,121510733406406),(1601,995415928736440521),(1602,1040453024655990985),(1603,1094494570111664326),(1604,8634058130525741744329),(1605,101167352037427),(1606,4316916457401800351762),(1607,76473487328186748146213071),(1608,123159933321309),(1609,1139547609419415733),(1610,134705007132872),(1611,1139547610023698649),(1612,139104932864160),(1613,1085495068377907400),(1614,9335174016364457590952),(1615,1121528813870399686),(1616,1121523865262686420),(1617,1121523865061171369),(1618,1121531013564825817),(1619,623997044361322215168565248160),(1620,37782916796574629567627293),(1621,76171514204268461733347497),(1622,76171514204269013099806900),(1623,131953543487662),(1624,824246703410585742),(1625,309521584070553927758970847288),(1626,13624508557),(1627,113643491664796120766554137),(1628,74961444159539076825546814),(1629,972895730904776839),(1630,1013428126947156118),(1631,113261912399926),(1632,1116992773347090489),(1633,37783396483989687744757812),(1634,113813010899083),(1635,1824007878944710662),(1636,123709555277981),(1637,9150287705671201398812),(1638,1085463729074946190),(1639,932356186829086859),(1640,981904030141407378),(1641,8486322025257252274310),(1642,896312544523829383),(1643,1053938531213361290),(1644,1053939081573400742),(1645,9187564045425740357849),(1646,132506923172011),(1647,1013397337870123150),(1648,113812742463647),(1649,1139516820744831129),(1650,106115020071065),(1651,869295895300276381),(1652,1657391190910009447),(1653,5111781311528573523746344162279480),(1654,9150634525731381903510),(1655,1049465169229701254),(1656,8634116654778761445545),(1657,9150670554528803823816),(1658,188570405298218),(1659,1288079525368029213),(1660,7637861869308599156870),(1661,166037463482415),(1662,1896072624640639014),(1663,8117553796213210955915),(1664,35063091988392191936053318),(1665,972895730300936330),(1666,85222285721734),(1667,132506990272685),(1668,3800457156886587105305),(1669,554662125111151953275046297750),(1670,136904298455193),(1671,1925234),(1672,73148055835491134084399250),(1673,73148055835488931839885447),(1674,13651113095330943262802),(1675,98416425255046),(1676,188591443229079287221924242608454979267223716690591894),(1677,70730646769481062965952646),(1678,932332544107593867),(1679,968387731553378443),(1680,1053938531213467790),(1681,932345738918355079),(1682,1966286),(1683,69521315270132641979064454),(1684,123159127662688),(1685,18438037404183536125165574),(1686,1121528813870129327),(1687,579422437386256546727319519370),(1688,1040432681274695830),(1689,127007485845639),(1690,6641616088840346386570),(1691,7140022261010309208664267222114391),(1692,1040455773166624934),(1693,1612398074918617126),(1694,136355549028417),(1695,41875732786451682312181585703694098631),(1696,1835121),(1697,1878064824006098994),(1698,986402131471908998),(1699,986402127646670982),(1700,977399330801049742),(1701,126447528566823),(1702,128107534688406),(1703,73148498413213370851410063),(1704,127008760782983),(1705,869296445190406312),(1706,88521357631567),(1707,68010120858905990025855114),(1708,13355960682703672369194),(1709,8043744287073070301279),(1710,9298249004114326233178),(1711,9335092956520846581959),(1712,1053963823470960778),(1713,1049465171377447046),(1714,114852675792886373922201660),(1715,1035947225669755014),(1716,720663362090942603),(1717,85837127803408787347546131),(1718,13651113095330943262770),(1719,136905372827849),(1720,1687665),(1721,72544146377539579370864806),(1722,1121515618052587615),(1723,99517480657034),(1724,540484736138002456),(1725,131955221053470),(1726,788217906391597191),(1727,788217906391621767),(1728,986376289995923603),(1729,11677458487),(1730,1966159),(1731,12214329375),(1732,1687649),(1733,1135026963334570077),(1734,133055739748507),(1735,128648968003659),(1736,824256600088977543),(1737,12886196287),(1738,9187568539678377894089),(1739,788217355763310730),(1740,96217938935951),(1741,132502963724459),(1742,8892118868581690892434),(1743,64987511270063823201181838),(1744,8486434611399444652175),(1745,8523413693231168536710),(1746,824250002012627091),(1747,1094503917571063974),(1748,128655277023401),(1749,995415378779332754),(1750,1835214),(1751,123157047664783),(1752,12215238719),(1753,788225053686874250),(1754,138552290541665),(1755,75264524642109965081100456),(1756,136355549659256),(1757,139104395583661),(1758,1835087),(1759,88521357598799),(1760,8486321992267675230262),(1761,752189109372567687),(1762,824254950485901447),(1763,1013397337601654926),(1764,74962256293718162583183510),(1765,1139543209292456105),(1766,869298644012302493),(1767,139099966382192),(1768,69520060742900351029821599),(1769,2810232856466347285652937426597145406673772696),(1770,8043708226387663626269),(1771,1135028616763613340),(1772,9298172442926029996188),(1773,1121502421899878560),(1774,8633787863964255625246),(1775,123705796304985),(1776,65289927304997658451706002),(1777,96768768532615),(1778,1085466478122492072),(1779,132503232192687),(1780,1062978720112394410),(1781,9187577558973266985127),(1782,1657393389933265000),(1783,1013416031648415901),(1784,96718530118121073832067097),(1785,136905372410025),(1786,113260301656094),(1787,136905372336297),(1788,132506721837225),(1789,1139547611097473245),(1790,9335174027362191507637),(1791,104576031423286146071388186),(1792,7637780809464317075622),(1793,9298172442927036965020),(1794,4908912642396202648349303235002568),(1795,131957033476281),(1796,9298140884736309698590),(1797,1121523315976298665),(1798,70428415445186744212054163),(1799,981896329801457810),(1800,436900845263970329),(1801,7969714099905612644415),(1802,136349643120727),(1803,118761685573767),(1804,132503836164269),(1805,1121523865061171383),(1806,1117015867252736089),(1807,7896134288640320413774),(1808,5829855740962542395422),(1809,869295345141883040),(1810,133055068405939),(1811,139104664428760),(1812,9298280542513307328728),(1813,1058466322848276639),(1814,1103483076057931942),(1815,1103497919532032150),(1816,316950433269082905973854011442),(1817,8302021236950171861131),(1818,529902114403423982078102012055),(1819,8597218685024632193230),(1820,1139516820946280621),(1821,1085471426126151848),(1822,96768768655499),(1823,1089972277175812262),(1824,9298244484575740166300),(1825,6752219982737719935000),(1826,869298643475431581),(1827,106115557032093),(1828,123708749643929),(1829,1085473625149415592),(1830,132504104632497),(1831,74962256293718159898493070),(1832,8597218683924583137414),(1833,8634058125027780444298),(1834,1121520015226929305),(1835,1121502422503882920),(1836,1121514518809747640),(1837,123709756276893),(1838,123709488201888),(1839,1008925627905581208),(1840,1950102073521725466),(1841,124829228345221518832894039),(1842,1080994218401956011),(1843,1053963822531436699),(1844,8929048386624566739079),(1845,73146469158762077708410943),(1846,76166606694713642629660701),(1847,13208386729564038815782),(1848,8043496574250090872967),(1849,129207314800782),(1850,128106460790951),(1851,1139516820879220912),(1852,9334921796642242134184),(1853,337600321879096811397787721985908256784422),(1854,1067481766359851174),(1855,869298094457921712),(1856,1085496714625147046),(1857,8597218683924583628934),(1858,106115288719532),(1859,9187577550725185020087),(1860,623992812493741742514926829724),(1861,529893954154155089181849829510),(1862,5111781311226231937892171847663784),(1863,828762948898119827),(1864,139104396075184),(1865,1085491220020011184),(1866,4665486585323208845665267998572607),(1867,73148498417721920294600872),(1868,599232499222449917039696265384),(1869,9298194954321929101383),(1870,69521204589668203077222534),(1871,1085496164869333158),(1872,123709756735691),(1873,101167351849095),(1874,15385147569556775731260),(1875,824246703410618515),(1876,75264635363083714307678375),(1877,1094475325906346131),(1878,38884584370724171464149310769110007942),(1879,75264635363083714307678358),(1880,16242204843),(1881,9150666051479267508390),(1882,126457662546022),(1883,136353267253361),(1884,6789226072426199376019),(1885,9298276032309361516649),(1886,828762947488833683),(1887,824246703410593945),(1888,869295895300268189),(1889,1121530463808970936),(1890,6789226074074862731402),(1891,824246153117843594),(1892,1121523863249158325),(1893,34759975017706604842237978),(1894,932341339932188806),(1895,113811198722191),(1896,113811198763143),(1897,9187523484988258820246),(1898,9150675058121249792105),(1899,869293696008708268),(1900,7637780809464249835658),(1901,616566683636709935785243451564),(1902,9298249001915302977622),(1903,73148646203360735088992415),(1904,13355924648408021327914),(1905,9298276038364058403029),(1906,7932924208294122405951),(1907,1094498968359288949),(1908,9298023757610624966720),(1909,9150634513084380995743),(1910,36574286124867378768969753),(1911,139104395591853),(1912,76168082596386720312918078),(1913,309521584107469920160161439769),(1914,1085473625417834557),(1915,1058442681200779430),(1916,1013430327178813638),(1917,1013431426757615773),(1918,37783211917454912755327005),(1919,8929273571555952459945),(1920,616567287619954868033512988851),(1921,2454429084703073424759330862997526),(1922,114856254618869258408329276),(1923,74962256293718160435437736),(1924,1135041812513841332),(1925,9298249016208954138736),(1926,75264118786715449655214287),(1927,9150675031733708955702),(1928,1121502422705234089),(1929,5111783788315420822729688700616904),(1930,41875732793879927379801612034477056200),(1931,932356185419800747),(1932,113648177709826065356980280),(1933,1841989291971141638),(1934,896317493198766215),(1935,65591568229887283272237190),(1936,85222285787279),(1937,12987052816778924646425),(1938,103367622207080622914215958),(1939,139101174472872),(1940,76473450412166856480039091),(1941,75263934283211826116313222),(1942,1085495065290563751),(1943,968375087236792467),(1944,1040432681274720431),(1945,37783396492988639789695036),(1946,7261701871814302299406950306463774),(1947,1090003613928317097),(1948,623997044361371742119478616244),(1949,76171514204273959291510953),(1950,1121515067424563317),(1951,1013416030842986649),(1952,8523364137141049614495),(1953,136901614297260),(1954,8523391177982213742796),(1955,123709554942109),(1956,1013428127551529119),(1957,12214329391),(1958,828762948898177171),(1959,1139543212782157992),(1960,963870386016215063),(1961,8633868956249298886791),(1962,113260301639771),(1963,85768014127131),(1964,117658348617751),(1965,9187564043225643098295),(1966,100063209406518),(1967,4722911470105966133303),(1968,1139516820946329760),(1969,8486213926216710676527),(1970,972895731106341011),(1971,123708548309145),(1972,1013416029702013070),(1973,1094475326778867880),(1974,828762947891437703),(1975,828762948831068275),(1976,11142878382642879250479),(1977,86446092020529957622497306),(1978,1914089222441812010),(1979,932341891634380939),(1980,1067482318196007054),(1981,132506923163821),(1982,1058463573800632415),(1983,932341340804661275),(1984,932341341341606023),(1985,114856254618867608335507516),(1986,1121529912375124149),(1987,12656120734582185015168297084438243477135750401808406709518383),(1988,1085473625216540847),(1989,73148498521304711321272466),(1990,8892366571509669748870),(1991,851279846114009238),(1992,32342160285471893941903389),(1993,136905372541104),(1994,1855549571292708889),(1995,139102583898207),(1996,139104395960496),(1997,132505983983792),(1998,9298244509318174638284),(1999,73148498539327906527953046),(2000,136904298823840),(2001,136904298946720),(2002,136904298463389),(2003,114856254618867608872443964),(2004,927837190884548746),(2005,4722830405312472080431),(2006,7896026205551489368087),(2007,9187582054325886066848),(2008,1040432681274704047),(2009,824242854582894726),(2010,626472924366146514227314466984),(2011,103916131229862),(2012,4908900263297967448959265700724875),(2013,8929052894624254124201),(2014,616566985941803192001534238888),(2015,7969822200590522040467),(2016,74962293182696660443398294),(2017,114852675792886372848328764),(2018,108202661326189092844003375),(2019,1121528813870096557),(2020,932341341542989959),(2021,1121528813870055541),(2022,1135020366264803421),(2023,9187564022332707471528),(2024,73148498561854700757827734),(2025,55617339886214238890868783),(2026,55617339787116353243439135),(2027,1080987064529297504),(2028,75264635291046463315312792),(2029,225331384385924658203321360402),(2030,3099395294999261437958),(2031,70126220951324129169359015),(2032,1932094272082010141),(2033,136905372827817),(2034,9298239962829606625341),(2035,1008923977161121878),(2036,1837521980254511180),(2037,1089998115766198441),(2038,792372905794208221733038047279),(2039,1121528813870317752),(2040,1089999768255258790),(2041,4612122918722896109608),(2042,119857371897991),(2043,65893246395062568589869191),(2044,1094492919233421465),(2045,508958439301955644),(2046,3468267134875634753562),(2047,1121498023584923801),(2048,8855491110951476633678),(2049,1139514621117661341),(2050,9298212975316300472413),(2051,139104395698349),(2052,9187573055923462537397),(2053,1139547611097522381),(2054,1121529913448792245),(2055,1085495066230128813),(2056,98967926169768),(2057,108203104088588605979025455),(2058,6937163509908092047330395982331991),(2059,1288149350664880159),(2060,138554572284001),(2061,1139543209829400749),(2062,139104395731117),(2063,316949224232528776009641082936),(2064,871584748658466996424765325404),(2065,1035937327380496551),(2066,136349643186265),(2067,1139547609419407541),(2068,9298275989428407902297),(2069,1288149350799867966),(2070,708177872693791354740324155454),(2071,9298275991627162722397),(2072,871585957584178507620251557976),(2073,1058459725509836934),(2074,1089998116370178217),(2075,86446239594482547567345690),(2076,1085473625350676640),(2077,69520355917831526730317998),(2079,1089975026022015142),(2080,7707939646129764596837884078243900),(2081,73147133358660465787740320),(2082,69521167673662056447795350),(2084,1085473625417875624),(2086,7505115548279785466268318564147250),(2088,63143441566239147381290725659529494588),(2089,8966135552649935339698)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2399940,get4 s2399940 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2399940 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x100c1e58079158d 0x408281ec32f1592 0x30c137903d10da 0x40d461989ab1f0e) (w 0x1040928dd30bc2 0x1b8427e4f878972 0xa4c14582c70c62 0x1b347798bb710aa)) (q (w 0x409427ecf230b2a 0x1f543af87d10fa6 0x26ac6e98f870e82 0x158425c85e11866) (w 0x49481a804109aa 0xf541fc843c976f 0x3b0c64f8bd315a6 0x2b4e2698f5b0a06))) (q (q (w 0x351464fc9050709 0x2467d8a1a9ba7 0x195c4d386391ba6 0x40d42f18c3317c6) (w 0x4945db8ad30082 0x30c7e949a78972 0x13f24d3c041134e 0x1f443e9902508fa)) (q (w 0x269c3a087d50ebe 0x40d45db8c3315a6 0x158402084b909aa 0x3e2c82244fd824a) (w 0x1f0a4d3c0c31e02 0x1f1c3e283911846 0x12ec36489a70fa2 0x268c4d58b35080e)))) (q (q (q (w 0x3a5c5838e8f1d82 0x10425c81e31e76 0x269e2f084fd024a 0x3b04185820f1d2d) (w 0x3a3c7fb4ad38292 0x30c1398e97032a 0x1f1439689ee976f 0x1f543e887c70fa6)) (q (w 0x2edc70e84bb0d92 0x27d44d5821b13f2 0x78c2f089a715a6 0x13f409280410972) (w 0x3e2c05f8dd2934f 0x27d67e68aa893df 0x3a3c2f189ef1b11 0x78c56989f91d2e))) (q (q (w 0x11f466549ef8082 0x1b244fa90212052 0x4944f74ad390d2 0x2192092c4fd134e) (w 0x104440244fd8b16 0x49444c48658ea2 0x1d0420887c4824b 0x27be50481bc934f)) (q (w 0x28261858bb51729 0x32a2427c84f1575 0x64450d4bb78a72 0x3a8c0054c238016) (w 0x50c780c0351997 0x53475380b1027e 0xc2c7c788ea9e47 0x2c40a68f23060e))))) (q (q (q (q (w 0x2a092c041024a 0x23ae02081491d4e 0x5040178dcd023d 0xa7414a802f8202) (w 0x3c8e0a48ea70536 0x2fc0a489ff1b11 0x1040928f2311d6 0x21544d987d291d7)) (q (w 0x26ac791c4bb0d9a 0xc0c47582770bbe 0xa7414f84b91c3a 0x30c44c8f87824a) (w 0x38747914fd38082 0x414a791c4b91356 0x9d4202893309ca 0x2c11483b71882))) (q (q (w 0x9dc25c85df1e46 0xc0c475829f053a 0x2a499cfd3024a 0x24cc0ca82750452) (w 0x3f4c092829b03c6 0x13468e49339132 0x362402689589a3b 0x24ce02089331f0e)) (q (w 0x3f4c14d8ced136d 0x49414f8f871266 0x177c08549339132 0x1c0028053028a) (w 0x163413a4f239b12 0x24cc05f8f229f0f 0xc22499c8eb0082 0x5bc791c20d201e)))) (q (q (q (w 0x17147fbc4f31fa7 0x12ec36688550fa6 0x1b3625c89ab1c3a 0xd40858c6b0c4d) (w 0x1b34061813f0286 0x9dc02081e30bbe 0x23ac14d829f052a 0x22644998125053a)) (q (w 0x174635800a8c4f 0x177c3664c6b806a 0x1c0ca8da48d9b 0x408601a810aa01f) (w 0x30c2ef813f0286 0xa7414a82770d9a 0x189c80788eb053e 0x104092829b1266))) (q (q (w 0x31f2313c89903c6 0x26cc81746cd820e 0x23ae4348aa90e1e 0x1f4c3af85951de5) (w 0x24ce3a087d50fa2 0xc0c25c8e1d11d5 0x189c02081491266 0x49413b829d053e)) (q (w 0x118c01c805c9367 0xc541d58a4d1592 0x3bcc2a2816e9de7 0x134c68c890d028a) (w 0x15160618be30bc2 0x178c779cb8702dd 0x12e40f189b30a8a 0xa6c14f829d052a)))))) (q (q (q (q (q (w 0x10431381250606 0x15148128aba8a8b 0x189c02081491266 0x49413b829d053e) (w 0x36846a48e168a8b 0x34645698a771496 0xa6c14a84b903c6 0x24cc2a289b30186)) (q (w 0x189c020814904ee 0x1516092829d053e 0x15b42a2854d02dd 0x494181829b052a) (w 0x12e40a48933109e 0xa7c14e82770082 0x25da2a2c627024a 0x25de0b7884f859e))) (q (q (w 0x23aa4d9c29b052a 0x12e470e816f041a 0x189c499829b052a 0x49413b829d053e) (w 0x4fc635814294ef 0x26cc53b4ad38186 0x189c5f18ad3024a 0x34660f180410a8a)) (q (w 0xbe753802f0015 0x346401789331575 0x78c5f18ad31c3a 0xa5413b80410972) (w 0x49414d829f053a 0x26ca55dc5450c4e 0x26ce53b81250a8a 0x30c8078d4f0285)))) (q (q (q (w 0x29dc4d9889894ef 0x1040f185451576 0x49631381250536 0x31622a2c36d1ccd) (w 0x30c77246278bae 0x28c61288a309367 0x307255dc2991da5 0x5ac6554c1d85d2)) (q (w 0x476156811c98b3 0x3ef2655c61b05f1 0xb8c17c4d198a1e 0x88e17082229ccf) (w 0x3a52769c0dd1e75 0x1c7354e958186 0x248625a89209cd7 0x280a772c4b315b9))) (q (q (w 0xb9c7d54a0385c6 0x85e17382169e77 0x224a7afc2e11ebd 0x12943594fab896e) (w 0x1ace14f8f38894b 0x3c8279cc14d1195 0x5445444f2180de 0x32ae1718caa9513)) (q (w 0x37fa7dec60f1f85 0x1e47064dff895e 0x39ae73589849c1b 0x280a772c2eb1dc9) (w 0x12b46384a038c2e 0x31c630b8f5e895b 0x15c27afc2eb1f55 0x41344144fab86e6))))) (q (q (q (q (w 0xc545a04fc39072 0x2e9400d8d10a07b 0x411e0e9816e9a23 0x1f443e38e631b11) (w 0x324425d86c90f8a 0x38740a485db0972 0x49425c8041029a 0x412e6488aa89cc7)) (q (w 0x406c18582cd0b55 0xa6c0b7504d860e 0x2264742904ca09f 0x22644bc81251cc6) (w 0x2f6a731c1251cc6 0x2262742c1a10bee 0x398e0928e6301ba 0x41361668caf1cfd))) (q (q (w 0x398a7b0c2951ec1 0x282a731c1250bae 0x2403a80791592 0x39c451b4a0b845a) (w 0xa6c77f4a35946a 0x4112738cced02d6 0x5d2712c26f1c4a 0x22642eb90539ce2)) (q (w 0x49473180410186 0x291424e8402a0ab 0x3ae40b78f290d0a 0x30c137901b04e6) (w 0x40d42ed814d0292 0x101224ec1750bae 0x9d434284031466 0x353424e82951416)))) (q (q (q (w 0x41542eb817517c6 0x49425c81e31132 0x1040a68e630186 0x37ac7428e96893b) (w 0x9bc11680071416 0x4134061829f04e6 0x78c24e85d701ba 0x12760208e63024a)) (q (w 0x29dc6a7829b1d79 0x31aa505c0c30286 0x4fc0a18a0b17c6 0x3af46654a338186) (w 0x30c09f8143006a 0x12742eb8a32948b 0x78c02081251cc6 0x49629c881c8083))) (q (q (w 0x54424ec0410f91 0x167414985429467 0x16fc2e285650b3e 0x31ae0a887c894ef) (w 0x146e4a389e30a35 0x195c4448add0e95 0x86c377826e9997 0x1c0c32b88890af2)) (q (w 0x882377c2770e62 0x2d543ab4e63858a 0x3a164c189e10b2a 0x260c3a88add0f15) (w 0x120423f88ee95bb 0x14e45dc828b0bda 0x1e2439e87910eb2 0x1cee5aa873a91df))))))) (q (q (q (q (q (q (w 0x14e45dc81110bd9 0x3ca65aa874e8223 0x1cec79481112059 0x67456e88ef0266) (w 0x2224742886b0b7e 0x21a432b870f0e3e 0x2d543a641119306 0x2b762f087c691df)) (q (w 0x1dec099873b01e6 0x4444c186571112 0x1e345aa87528223 0x4464c18111205b) (w 0x34644980d1154d 0x1d1c4058781100e 0x2022088c9830222 0x2d563c7875516aa))) (q (q (w 0x44608890559306 0x24c1ca8fdd1ee5 0x106432b88931112 0x1d1c3b28781100a) (w 0x260c82a81111c2a 0x13247b888ee8223 0x182447f84d31e52 0x4cc07986ef15ba)) (q (w 0x16fc279877b0e76 0x3a14387888910d6 0x40b44c188690cae 0x342377ce151306) (w 0x4102068c7811306 0xe9c240857b1cc6 0x18b435686990cea 0x3dcc67b80f11e36)))) (q (q (q (w 0x24bc38f87030832 0x1cc40688093011e 0x201c449889110d2 0x202c76e87650f02) (w 0x260c12886ef0e8e 0x24bc7ac8134811f 0x1dec049c9831122 0x346519849d02b2)) (q (w 0x136a078c31b0f85 0x21a4264852103ca 0x33a437a86d50dc6 0x3fac5ca41e58a72) (w 0x19d627a81e48af7 0x1314356caab087d 0x2ed239dcdd90ddf 0xc2c3a3cb95195e))) (q (q (w 0x2a9a477c1e301a2 0x17f43e14bb59bbe 0x398e08d873a9bbf 0x14d41af8d230015) (w 0x75c0e7811f0202 0x3734184821310ce 0x2a1c2f18e631d4e 0x1344068849d0236)) (q (w 0x23bc14a829b03c6 0x1f2c33a87cc86bf 0x19d63e787d30faa 0x32cc477ce150f89) (w 0x178433a4dcd9e66 0x3aca1afc7d106be 0x242c14d8a2504ce 0x1b340f1857b17c6))))) (q (q (q (q (w 0x1bbc0178dd88ceb 0x2f8c08d84d30cea 0x78c2bd82950536 0xa5408f873a805f) (w 0x247a33ac30903ae 0x1f4c3ea85951c2a 0x23413384ef0632 0xd46ec81430a2e)) (q (w 0x178414d82770202 0x19d43e28be30016 0x84c01785e10236 0xd7c2bd829b0612) (w 0x84e0f180d1093a 0x1f1c46d847712b9 0x16542e1870f0ebe 0x3cca33ac7d31c2a))) (q (q (w 0x19d43e2490b88ee 0x31f475380ed0faa 0x15ec13b811b0426 0xd7c01785e103c6) (w 0x3762109c0d1093a 0xa6c0b786ef059e 0x15ec08d8213052a 0xd7c01785e103c6)) (q (w 0xbe3e880d1093a 0x1d7a109c6fb19d1 0x19d63e3835f88ee 0xc1c18482951c95) (w 0xbc4aed039123f 0xd402e4e6381a2 0x3ca638e8f329e37 0xc2c0ea903902dd)))) (q (q (q (w 0x3a8c45b4f7181a2 0x3b0439d4f73817e 0xbc731811b1ee2 0x37327b8c49d01a2) (w 0x26a43564fdd8cea 0xbc08d82fd098a 0x3dc473180d1093a 0xd0c2f08ac28d5b)) (q (w 0x46c26284c30dde 0x15c41a186ee9cc7 0x2ed46e64571898a 0x15c60ee8570976b) (w 0x12740178e630d59 0x2034448402f81a2 0x1e1470e874b012e 0x3cca04bc9830ffe))) (q (q (w 0x208c41088251356 0x1e443ba88188d5b 0x33dc3b847759306 0x20364c1878d102a) (w 0x1f5467bc6d1154d 0x9dc82a87d11306 0x10404b80d1060e 0x78c5044097805e)) (q (w 0x44416582cf209e 0x25e04b802f01a2 0xa7418581e30e8d 0x207204bc09701a2) (w 0x4462f685390bc2 0x10dc3a3ca490985 0x282614e8b95023a 0x1043ff8ccb0f09)))))) (q (q (q (q (q (w 0x3a1453647ff9306 0x9dc67b880b0eae 0x260c434870f060e 0x396c16f4ccba0aa) (w 0x78c18581d5195e 0xbc3ff8ccb012e 0x24c3c84cf781a2 0xaec67b8277176a)) (q (w 0x1ffc4c190551996 0x24e3e880d1005e 0x209440f85950221 0x260c434871f0082) (w 0x78c50483070576 0x24c14e802f012e 0x2824411411181a2 0x34402081e30222))) (q (q (w 0x24e3e88093012e 0x40e40178e47011d 0x25745aa809301a2 0x34401789830126) (w 0x25e4c18f28811f 0x1f42088c7470ee9 0x92c0758111012e 0x224449788c705be)) (q (w 0x1043e4830b03aa 0x23c14e83070576 0x25e068802f1306 0x75404b8ce502dd) (w 0x23c14e83070616 0x25e06880932072 0x1e3c0b78bfd1f1d 0xc1c18581d5012e)))) (q (q (q (w 0xbc4c1808f053a 0xbe04980d12072 0x23e0b581a90d65 0x23c049c1e31729) (w 0xbc068829f0616 0x93468c85d0812f 0x3a5a088c29f047e 0x25c08886b30a06)) (q (w 0xa7c61e830b011e 0xbe06881e3005e 0x23e45b8f1b1449 0x25e3e186d10bf9) (w 0x3440178f612085 0x3d8418382d102de 0x8d2359c0d1005e 0x1abc46d872d0e3a))) (q (q (w 0x1f4427a85c50e1e 0x357c26142358fa6 0x99c04784c518de 0x8d43e58eb317c6) (w 0x1f3c70a87cd0f8e 0x9444c287c50e82 0x134c14d829d04ee 0x3224262423583c6)) (q (w 0x2a1c04b848711e6 0x33ec7594097890e 0x182447f84d3012e 0x130c24385d9046a) (w 0xa6c020829d0f92 0x25e01780d10d66 0x40e411ac97902dd 0xbc04b86b39ec2))))) (q (q (q (q (w 0x6840b7409781a2 0x30f418582d11c7e 0xbc7b08097053e 0x344545402f81a2) (w 0x131464486ee812f 0x2a1c1c987c30e8f 0x1dd62ee87cf0bbe 0x273c2798c5b09dd)) (q (w 0x1ffe39889170826 0x1f2247fc3950cc5 0x344183829d0eea 0x1d1a3bac041005e) (w 0x247c3ba4747950e 0x3e0a04bc0d1012e 0x14e467486f7125a 0x1f2c15d87d50f9a))) (q (q (w 0x25c3e480d10fa6 0x68458884fd0082 0x2e5227ec7cf005e 0x78c17e84fd01a2) (w 0x13f601785dd012e 0x1f2437bc5df0e75 0x5bc167829d0082 0x13f41858a7d0536)) (q (w 0x13f6017809701a2 0x46c4c186510ef5 0x2345e987c70dde 0x9bc583875f0bbe) (w 0x7540b782270596 0x1043e480970616 0x13f406890390bba 0x5ba08dc1e3005e)))) (q (q (q (w 0xa5414e82fd0ae2 0x25c02087c90236 0x175c27e80d12072 0x81c3ca402f805e) (w 0x5ac7dd879a812f 0x38c2068c29b005e 0x14e426481711916 0xb7a08dc6d70b2a)) (q (w 0x5ac06882fd82ae 0xbc04b830502d2 0x216443140978536 0x275c43140d199d2) (w 0x1f1420787c889fb 0x19465cf87c88ae3 0x1b5e4128aa71041 0x34239dc2130e2d))) (q (q (w 0x1dd62ca85390826 0x1d3640084130e99 0x1f443e787750f95 0x1f343a087c50faa) (w 0x1dd644d81590fa6 0x1c3c3578c7715b9 0x3d64209859510c6 0x1f543e887cf0f96)) (q (w 0x1dd43e987410f8a 0x1dd644d815102b2 0x1e6e2698f070f29 0x9b475180710191) (w 0x26040fc83031a62 0x1e540c68f070a62 0x5640a887750f36 0x25e04b802f1136)))))))) (q (q (q (q (q (q (q (w 0x1f243af840f176d 0x1f343e287d50f9e 0x1dd60c6903e8a63 0x14e470a859509f9) (w 0x1f543e887cf0f96 0x1e5227ec7cd0f8a 0x1f223cdc29d1286 0x23ac36b48599266)) (q (w 0x23ae73d88088daf 0x5246d088590dae 0x273a36bc1711c3a 0x25fc5aa88599362) (w 0x15340fc81fd0dae 0xa542b6816f03a6 0x1e544a1820b04ee 0x25c3cd8e1d142e))) (q (q (w 0x366c0b746d7805e 0x82c14a81f90f37 0x1b5c3ca8943031a 0x1b5e04b802f142e) (w 0x1d7a48fce8d0ad9 0x24ce3ea87c91952 0x1c7c4128ac51041 0x15c4aec86913ea)) (q (w 0xbc3ca852b03fa 0x40bc5ee49798a6e 0x25e44d8c8231082 0x247c499815d0a6e) (w 0xaec2b6853703ba 0xbfc4fc8e1d0602 0x7024bcc0970dae 0x38f4751805b035a)))) (q (q (q (w 0x5bc0c189a503f2 0x25e40a482cb059e 0xbc3ca87750602 0x6b604b86d705fe) (w 0x38f41358ea31f65 0x3de40fe426b83fe 0x13c550800a92f3 0x9ac0c5895d12f2)) (q (w 0x247c29b82bb1362 0x1dd42b681dd05be 0x1cbe397904084d7 0x1ab420787211081) (w 0x9ac2f089ab0e5e 0x77416f891f1f12 0x25fc4fc856d0a6e 0x1dd40d6814d02a6))) (q (q (w 0xaec17f83010f2a 0x6b604b802f0dae 0x1c3434289a91df1 0x23bc42c426b8ade) (w 0x178c13588eb0d5b 0x15b40c685550a9a 0x9dc0b7898d02e2 0x56450b89431cfe)) (q (w 0x5444bf87950416 0x9ae04b81ad005e 0x16c1c08d630add 0x7fc71e852d1d46) (w 0x26a4701452d83f2 0x15bc34285150942 0x16c0048e8a8daf 0x62c36b852b03fa))))) (q (q (q (q (w 0xb7c48f8f890a5a 0x1dd44fc856d03ba 0x1e54105826b05fe 0x6b40ab815902a2) (w 0xc1a04bc02f012e 0x81c0b78987052a 0x24b47d341ad8406 0x38542ca88630e22)) (q (w 0x1f543e887cf0f96 0x2a7c18382bb0f8a 0xbc3ca8097035a 0x1a52135c7d31136) (w 0xe741d1831f0902 0x24b41f683f1186a 0x218c38787110d5e 0x1d7c0058595004e))) (q (q (w 0x1f143ea87d10f9e 0xe7602785a0863f 0x1314203831f0f95 0x3e3c04680ab016a) (w 0xc1c15d820305be 0x81c44d8e45053a 0xbc3ca81ad0406 0x25c135829d060e)) (q (w 0x94413580cd1af2 0x33644d84b905da 0x1f4427e85e11fb9 0xb3c3e982bb0faa) (w 0x9dc1848a7d209e 0x25c066830b053a 0x63475881f884d7 0xc2c14d826b1e0e)))) (q (q (q (w 0x25c0178795019a 0x9ae53e816e819b 0xc7e81c87950416 0xe8e1068e190611) (w 0xbc04b80cd063e 0x33627a87ce812f 0x3c0c4b788970f85 0x13d4136817103e6)) (q (w 0x1d047ac8e15044e 0x1f143e7816f0f96 0x33447785be863f 0x164443485930e1e) (w 0x3242ee8073099e 0x89c136826f0316 0x3363e5831f02de 0xc0c44d81510fa6))) (q (q (w 0x25c3ca8203040e 0x56444d4481805e 0x162c13644818902 0x81c2408f07031a) (w 0xbc04b87950606 0x177445987cc8903 0x1f543e787cb1c2a 0x407a27ec7d30f8a)) (q (w 0xa7427e452d91de 0x25c240830504ee 0x1f0c0c18e008daf 0xb2c167838f02de) (w 0x1f3c15d85310f92 0x177c5a787c68e43 0x167434c472f8c8e 0x1cbc3878863072a)))))) (q (q (q (q (q (w 0x1642397c1c50c62 0x89c7db826f1c6a 0xa4c39782df049a 0x1dec7ac84fd0516) (w 0x1c840ab81510ebe 0x1f3c3e5874111de 0x133c24087d30faa 0x25c01787950bba)) (q (w 0x1d02145c6d705fe 0x21a438786f514ee 0x1f543e988ef09ea 0xa2e14587cb0f9e) (w 0x202a149c5310fa5 0x194227ec825081e 0x28ba298c15902a6 0x210441c8833205e))) (q (q (w 0x21a438f85311046 0xa2c0a981590526 0x25c2ee86d70576 0x3ec11d800e8517) (w 0x35c65b8a6d07e2 0x18fc42a8917025e 0x148437686e71112 0x23bc3e687c70a72)) (q (w 0x1f143ea87cf0e82 0x1cf2007c77b0fa6 0x224c3c0878f0ffe 0x2d2c064805f001e) (w 0x162c13a808d1bc6 0xa6c0e28f07098e 0x6bc0e08277053a 0x177c0fc8e3d1f62)))) (q (q (q (w 0x1774240828b031a 0x3e04b802f0f2a 0x81c1018c33063d 0x22cc13b830b0dee) (w 0x23bc3e787d50fa6 0x35043e585dd0f9a 0x25c3e7800f0f2a 0x7440b7423b805e)) (q (w 0xc240fc829b0517 0x6b40c68fb114fa 0x3c01787950476 0xa4e5a6816e8477) (w 0x5040848a3d0775 0x89c6cc800b0b22 0xb7c75e8f73049a 0xc1c1038203019a))) (q (q (w 0x1774267800f0616 0x226c04b802f0f2a 0x9dc80f87ca819b 0x1d3218fc23b019a) (w 0x33418f82770a5a 0x3912066c23b0fa6 0xc2c18382070406 0xc7e368901e8477)) (q (w 0xa5414d8a9f0525 0xbc3ca80cd0476 0x249a066c7cf001e 0x38f4330423b859e) (w 0xa4e0d6818d0612 0x16442ef8cd101d5 0x934113824b1542 0x80c0b7829d060e))))) (q (q (q (q (w 0x33414e830b040e 0x17740078293099e 0x3e04b802f0f2a 0x250c4fc8e19123d) (w 0x5446d740cd8416 0x1ab43e940eb92fe 0x7f4629820b01d6 0xa6c0b7856d03a6)) (q (w 0x82c0668277052a 0x12060d28cd881d7 0x2162296c56f123e 0x32e441145319c3a) (w 0x387413b87d50a62 0x5240ab894312fe 0x14b4075884f059e 0xbc3ca85df0416))) (q (q (w 0x3ae04b800f0bba 0x1e54105818d1d3d 0x3c2ee802f01d6 0xb3c29640eb812e) (w 0x1e541058943019a 0x82c7d845318bba 0x3ac14e85310f2a 0x3e0178097001e)) (q (w 0x209440e884b03c9 0x208440f881b1046 0x260c7ea878e812f 0x260c7ea878a81d7) (w 0x260c7ea8786853b 0x1e440f287888ca3 0x194427a8fd50f1a 0x5444c180eb053a)))) (q (q (q (w 0x9b204bc041012e 0x86c36a80eb9662 0x25c3ca41e58dea 0x1c9a14ec303012f) (w 0x3cd43c342138426 0x6845ca46618f16 0x25e04b830a8d5b 0x1b5e71f81a11d2d)) (q (w 0xc1c36b816b1649 0x33a204bc097053a 0x13d429c89cb03ca 0x1f343e585950992) (w 0x7963ea87d10f9e 0xa7667485390f99 0x1bde43486f50f96 0x30c37b88930f21))) (q (q (w 0x2b644f18fc3011a 0xe4c31190008def 0x21a437a87cb19d2 0x20bc75d8e6e8e43) (w 0x178c390883f106a 0x5c40c581f30016 0x8947e186f717c2 0x278c49a800f0436)) (q (w 0x1bde39886d915b2 0x30c0b888930cc1 0x1986137826d011a 0x1cc436c80970dee) (w 0x400204bc00f03ca 0x79667483931a8e 0x1f2a04bc0970fa5 0x1f443e787cd0236))))))) (q (q (q (q (q (q (w 0x1e45d184dc8237 0x38fc116817104d2 0x1b6427a8661047e 0x1f3c15d811b0e62) (w 0x46c434871f20a2 0xc143ea87d30576 0x261204bc097001e 0x55c262411b8102)) (q (w 0x14e439d8f188cc3 0x1f3c3e687cb0b2a 0x1f4237bc7d50fa2 0x9dc37b47218b2a) (w 0x291204bc7d3012e 0x1e544c2804118d6 0x31471e8d168def 0x1c9e0c1826d04e6))) (q (q (w 0x1d04499841b0f91 0x345c0278d708e5f 0x9b413981f7018a 0x17c42ef867483ef) (w 0x19d41a38abe8e77 0x1f0c2ef83810f8e 0x1b5426e83190726 0x5c439d871f11b6)) (q (w 0x1cbc0a8877b03ee 0x5bc0e882cf0ebe 0xc2c18282bb0e4e 0x14e427a8097126a) (w 0x3c37b87d50f9a 0x113462b87c283ef 0x1d7c33a80f316a2 0xb2c6f747278f8e)))) (q (q (q (w 0x1f2426e83190e4e 0x1bd41cb88db0daa 0x14e427a81f319d2 0x236c5ce472782e2) (w 0x1cec2c8871f0732 0xaec165824d0ebe 0x1f1c3bd8727060a 0x89c2ef826d1366)) (q (w 0x14e404b84cf03ee 0x3c37b87d50f9a 0xc2c0ac8d4083ef 0x1bdc0fb8ff9126a) (w 0x1f520fbc097001e 0x7dc43486f5053a 0x20920fbc7cf0f96 0x33a420384c5024a))) (q (q (w 0x1f2c43486f5203e 0x24d43ca811b0082 0xc0c14a8277001e 0x3124200412583ee) (w 0x177c3e38b9d0732 0x236c42a85c10b26 0x33a420386f50df2 0x14e427a82771166)) (q (w 0x167423f85ea853b 0x54414e877a88ff 0xa7644d81570ebe 0xc2415d82cf0e75) (w 0x25c267800f053a 0xa540b78539024a 0x13d44f481f70536 0x1f2c3ea87cd0a72))))) (q (q (q (q (w 0x3f5204bc7d30f9e 0x4963bd8795130a 0x40ca0fbcf171bd1 0x295451f885b017a) (w 0xe4c3e181f706a6 0x17aa14ec7cf0a6e 0x1f3c14e82138426 0x218a14ec5950f96)) (q (w 0x215408a8f1901aa 0x30d439487250c8a 0x3cc14e83050576 0x4942f087c70cea) (w 0x5640a887410ef6 0x25c00783970f92 0x1f3c3e885950ebe 0x19d414e40d58f96))) (q (q (w 0x2c1c1cb85e10f92 0x7540d082df047e 0x354183830b207e 0x25c00787d10f9e) (w 0x49665786d681ab 0xc1c5468a7f05bd 0x25c2ee80d4853b 0x30dc5ce40d58faa)) (q (w 0x5c413387c709ba 0x46c0dc81f90bc2 0x1c3c46d86d510d2 0x13d40a88f190ef6) (w 0x1d7c44d816f0b2a 0x25c00787d10f96 0xc0c14d829504ee 0x30d237cc7cf01aa)))) (q (q (q (w 0xc242f082bb0cea 0x21a4496811b0406 0x165478c870f0e22 0x3c13b87d102de) (w 0x35414d8295012e 0x25c2ee87d50df2 0x1be60b58fba81ab 0x1c9e16782030609)) (q (w 0x3502397c5431bd9 0x3b5c36b473b82ae 0xc1c18582cf0596 0xc7a167c0d50e76) (w 0x1f240b7823b0236 0x1cec44c82770f96 0xa6c14a800f01aa 0x295206ac7cf059e))) (q (q (w 0x352167c4c50e36 0x25e3e980970bba 0x34e46e481a51659 0x14bc1c040d5984e) (w 0x35c218fc32f01aa 0x35c2297c4d301aa 0x25c007852f063e 0x77c132431f8f9e)) (q (w 0x9920efc5df065e 0x54440f8d2909c2 0x77c6b8471b8186 0xc7c3ca80410e36) (w 0x77e3e7800f012e 0x3ec42c582071d65 0x9d238dc18d04da 0x3c1c71e858b16d2)))))) (q (q (q (q (q (w 0x63438d829b0606 0x25c007831f03be 0x1d6448587828e77 0x25a3a6c7910f1a) (w 0x33aa2bdc73b0af6 0x2b4a3bac81f0da2 0x14bc3ba47ff97c6 0x46c13b873b012e)) (q (w 0x1e54020800f0af6 0x2b3c1338a5e8a5f 0x1dd242cc32f09de 0x376428b88591ae2) (w 0x14bc2f082770f92 0xa6c3ca811b0082 0x1cec04b800f0af6 0x1c5108ba48a5f))) (q (q (w 0x19742c8457b806a 0x3104114840509ca 0x15ec00583b71b4a 0x30c09f8143006a) (w 0x13bc133826489cb 0x145c692832f09c2 0xa7414d87c9179e 0x3c29787950082)) (q (w 0x2732132c73b012e 0xc2c18481f903a2 0x1cec132818d035a 0x55c3e441ad812e) (w 0x10416787c884cb 0x3c0d681df0f2a 0xa6c1038fb0835b 0xc0c71e8b6883bf)))) (q (q (q (w 0x162c38d82750526 0x77c783831f099a 0x25c00781ad031a 0x9bc5ea9044812f) (w 0x2b644f18893011a 0x385c13a41ad8b2a 0xa761cc8acc8527 0x1e52167ca330f29)) (q (w 0x3f544cc431f893a 0x2b644f185950af2 0x2c1c10d86510fa2 0x13864bf879513f2) (w 0x1dec09a808d1fa1 0x22444978aa7080e 0x25fc27082770fa2 0x1f5418f815709c3))) (q (q (w 0x3a5c1128f8a8a2f 0x20344fc8b07035a 0x22444978135011a 0x145c2f0877b0f2a) (w 0xc0c77941ad92fe 0x55c0d682950536 0x25c16785170f92 0x1f543ca8041001e)) (q (w 0x145e14a8ce6835b 0x2c1a270ca0b09c1 0xa54183852f9d32 0x376428a8f2302de) (w 0x25c81c84e10bc2 0x1e540d6800f093a 0xb2c74b449d8faa 0x12744278d53060e))))) (q (q (q (q (w 0x1f4c04b81ad2072 0x9dc18189be835b 0x13861a3887e893b 0x16543bd849d1fa9) (w 0x1f444bf88690e1e 0x2bec3bd449d8faa 0x25c167849c8af7 0x170224ec7d30f2a)) (q (w 0x3f5413b82951fee 0x21a438787d50b2a 0x25fc3bd90350fa2 0x3c0d6849d0ffe) (w 0x145c0b741ad812e 0x12147ce449d909e 0x1f4a28bc5e10906 0x27da0d6c795035a))) (q (q (w 0x392328c16b0536 0x1dec04b815112fe 0x6b418f85df02a2 0x1c6e3ca804104ca) (w 0x50c80785df2041 0x1dea39dc0c3027e 0x1dd64bf80e581ca 0x1c6c81c873b0bbe)) (q (w 0x127400781ad012e 0x1c6e04b871b2072 0x2d4422684e10f85 0x405c0798649128e) (w 0x1f1c33a875f0f9a 0x1cee3bd84e18faa 0x9942ee82cf12fe 0x1392167c7950082)))) (q (q (q (w 0x7b4522829512ee 0x177c2ee873a8fff 0xb3c3ff849d12fe 0x6b438d81ed0bbe) (w 0x15ba0d6c097001e 0x82c06182cf9ce2 0x39f413382ce893b 0x82c2b680cd059f)) (q (w 0x224c3a6878e8e37 0x39fc13782bb011a 0x2e1c0b78f89052a 0x12744bf871b0bc2) (w 0x25c0d6820b0ca2 0xb3c393449d801e 0xb3e105852d1a0e 0x5ba38dc29b0df1))) (q (q (w 0x1274167854d07ba 0x82c007871b0ada 0x3f02167c097035a 0xa6c6838e7d04ce) (w 0xb3c2ee85310a5a 0x6b410581e3001e 0xa543cd400f812e 0x6340fc81df1f62)) (q (w 0x25c0d6820b001e 0x25e1818124801f 0x130c24384970af5 0x2614448892f0f92) (w 0x10400780971416 0x39204bc795005e 0x31ac3e481570bb6 0x10400783050236))))))))) (q (q (q (q (q (q (q (q (w 0x39604b8795005e 0x206c40e884b1cdd 0x1dea08dc81f1042 0x1b6408d81511faa) (w 0x1bdc81f873102e2 0xbc02080e505fe 0xb4482740e58f2a 0x3941848f610616)) (q (w 0x3c2ec800f012e 0x3965b58b06812f 0x25a08dceb51051 0x226a04bc00f0bae) (w 0x3d840b7412582a2 0x38e438d8125035b 0x24320efc097001e 0x175c0ef42cf8316))) (q (q (w 0x24a40b741df801e 0x77c14a829b024a 0x3aa0efc097001e 0x12b435a821b10e6) (w 0x13242ed87c71e4a 0x1f3c27a87cd0fa2 0x136c03f801481d7 0x1b5401280d707e2)) (q (w 0x1c3c0e2863f0d5e 0xa6c2e2816f0e32 0x23bc0758277052a 0x5643af87411eb2) (w 0x132427a889b02ae 0x1f443e787cb0f9a 0x3c12887d30f8a 0x17640ef809703c6)))) (q (q (q (w 0x14dc0684015801e 0x35e2b887d280ff 0x5600785d70029 0x5ba075c2070615) (w 0x77e4948f611c46 0x5604b800f002a 0xc642be8a5b09bd 0xf7620084030732)) (q (w 0x12762ed8c8f1ae1 0x283c16885570c01 0x22ac00544ad82de 0x14c606280bd07f2) (w 0x2a8c00581f31245 0x155e2988e6b04e6 0x9cc398817119f9 0xe4c3e185310aae))) (q (q (w 0x295425682951cee 0x1f34264849d097a 0x176438d81510fa2 0x39ba24ec4f5001e) (w 0x12743e544ad82e2 0x1f4c04b80151136 0x25c0ef800f0bae 0x1dea00ac7cf001e)) (q (w 0x24bc0a8879514e2 0xbc8298891011a 0x175c0a8897f0f2a 0x25e18f8015001e) (w 0x1aca0efcf610469 0x25e00a800f012e 0x39dc2eb871b02dd 0x5404b820b1b76))))) (q (q (q (q (w 0x3546924015801e 0x3c00a85d909a6 0x3c2eb8795005e 0x134c38d8f06805f) (w 0x542ec802f0bae 0x55c3ba402f801e 0xbc2ed831f02a2 0x175c81a81df001e)) (q (w 0x25e00a802f001e 0x39dc0efceef02dd 0x175c81a80970416 0x3e0078015005e) (w 0xf7200ac0811489 0x60c71e402f8992 0x8d61148f2e812f 0x2d6a18fc0bd1279))) (q (q (w 0x2d14395449d8522 0x14c61478aa908f2 0x2dc2008bd51485 0x1fa43f287d90b2a) (w 0xba2abc40f080e 0x1b2c7de402f816e 0x1e45f0457188d6 0x175c44f457b84ea)) (q (w 0x103c20087c48c7f 0x2dc81246b3880e 0x23409b8e428d97 0x3a9c02b8a348def) (w 0x2c515814300ee 0x188a38dc7c51696 0x12c452474d809e 0x1e6e05c89408eeb)))) (q (q (q (w 0x60c12380df0571 0x8d4620827500f6 0x1ee05e8229076e 0x37e2c885d70cb9) (w 0x1d8c63c804d112d 0x103c448873515ce 0x1dac3b2877105c6 0x3afa123c46d0eb6)) (q (w 0xf2c74e42b9828e 0x1a5232ec3bf0626 0x28663b80a50142 0x15e41d2836b0ced) (w 0x3b7415e851b15be 0x1c0c56c904109fa 0x201c434871f0e62 0xe9601f8848814b))) (q (q (w 0x1f943f0802f0e85 0x155c3a1451b8fbe 0x132405245578836 0x1fa42ab869a814b) (w 0x15f42cc86768aaf 0x13241cf805f1802 0x202c41f882f0016 0x1a6c2338469200a)) (q (w 0x19de39887031552 0x201c401846b0149 0x103c20a84fd1002 0x3c12885570cee) (w 0x29639887030972 0x1f7c3f288750fc1 0x155e2988aa689fb 0x1f3429b81c71ab1)))))) (q (q (q (q (q (w 0x13e42ec856905f6 0x170c2e2859909e6 0x1a44508870f0faa 0x1ad4357846b0522) (w 0xfb458787410d72 0x5141cf808d0162 0x1dd402587c501ae 0x1f440f182e50ef6)) (q (w 0x3c3c987c10f96 0x18fa27cc0270972 0x1f440048c77011a 0x1a6c3ea889115ce) (w 0x226427c87c5081e 0x2f34050877e8c7f 0x1cd634d87d48cef 0x2dc3e08abd0e81))) (q (q (w 0x227c406c8690d0e 0x227a40dc00f0012 0x206c31f481d8d96 0xfb231fc89909f2) (w 0x31dc41583f1154a 0x21262ec87d49037 0x212232ec65d146d 0x2126004881d0d36)) (q (w 0x21d433b831912e5 0x212e01387890f1a 0x224457380a10fa1 0x286554846908ce) (w 0x5c402783a50401 0x2843c6884b0cee 0x119c4488ae7004e 0x24fc3e58aa908d2)))) (q (q (q (w 0x2b9c234881b011a 0x103c01388911552 0x21d43b5481b8f8a 0x904093876d0ee2) (w 0xaec13b826f045a 0xc6427e872b05f2 0x5c41c283870066 0x203432e8be1009e)) (q (w 0x24554846508da 0x11b643486871036 0x1cc436c8bad09b9 0x5c43e588690d0e) (w 0x100c28d8be10632 0x11b4203841b0d96 0x2439886d90e06 0x3c44c84f91036))) (q (q (w 0x584091446d8c7e 0x39c14b816e8247 0x40c240dc1fd040a 0x103c1ce884b90da) (w 0x409439a484f8f8a 0x213c1ce865d016e 0x13e431f846d0bb2 0x1f52236c0091132)) (q (w 0x13e63c9869b0bae 0x18fe00787c5081e 0x290a427c00f09f1 0x18fc36586b30b1a) (w 0x18fe236884f08da 0x5ba427cb3b062d 0x9a40ff8d9d0412 0xe642c98591044e))))) (q (q (q (q (w 0x1d0458782911dda 0x2c43e280d7011a 0x1dec3ba804b127e 0x1f0400484b905ca) (w 0xd1c66287c290b3 0x10041cc8aaf0e66 0x314420380d7016e 0x1f5423588590d36)) (q (w 0x133c25c800f0f9a 0x11b444c863f0bae 0x25a236c46d0bba 0x101c1ee40978412) (w 0x1b640528735017a 0x3c3c987310e06 0x1f2c3e684c90016 0x323460040a58fa2))) (q (q (w 0x1cc4381839f0afa 0x213c05687408c7f 0x22a451b8c4f157a 0x11a431f87c5017a) (w 0x1a1c12884bb08ce 0x1f043c988690d92 0x1f34264805f001e 0xf7242cc8990f96)) (q (w 0x216420380d70d96 0x1c0c36c84b9014a 0x2c00787930e62 0x1f443e587cd0992) (w 0x3e7c35940a588da 0x21663e286cb0806 0x13e600784f90149 0x103c3e28c410015)))) (q (q (q (w 0x29423684f9080e 0x13e62078734814b 0x2162436c7930e69 0x3c3c985d909f2) (w 0x3c2ec886d080e 0x29605285dd014a 0x15c4177c2ef10c1 0x1f443ea859508d6)) (q (w 0x1e6c6ef45718f82 0x1f0400582e50ef6 0x17c264863e90b3 0x1f2c00587d10f9a) (w 0xc441b78a528c7f 0x21b65a0838110c3 0x2aa423384690c7d 0x103c42c82510c7f))) (q (q (w 0x3c23680a50f8a 0x103c2ec857090b3 0x3c3e2885909f2 0x1cd227cc8590bb2) (w 0x171239ac00f0ae2 0x16642cb8631051e 0x1dec3cd8e948b2f 0x10ac427485985ca)) (q (w 0xf7455e8741015a 0x1cc434386d90e06 0x1f34264885910d2 0x2f43e087cb0fa2) (w 0x22642ec800f0016 0x11b405284f90e6a 0x5bc1028b9887bb 0x216443a82970f9a))))))) (q (q (q (q (q (q (w 0x1f043e587d1204a 0x5c40c186850632 0x100c03c857b1e5e 0x2f41ee84070d66) (w 0x11b400784f90016 0x36221eec899014a 0x1b3c255877b0f36 0x2c3ea846b0976)) (q (w 0x11b42eb800f0f82 0x2a215c0a507ba 0x103c215407b80f6 0x2941ee807b0f8a) (w 0x180203dc00f08da 0x2961168243047e 0xf76104818303f1 0x202a03dc07b0f8d))) (q (q (w 0x10ae1f688070aae 0x20fc41a802f2051 0x17a43c8402f905e 0xa446f8886b1126) (w 0x1d0443486871552 0x1f32236c08d016e 0x1c843e587d11a2a 0x10ac061846c8957)) (q (w 0xe64454889f011a 0x11944488ae708c6 0x14c44e7442b9552 0x10ac3ea8c4309e6) (w 0x1ec2f088990f82 0x2072215c00f0f26 0x101c20787c5063e 0x2322215c07b0856)))) (q (q (q (w 0x3c2177c59505de 0x13cc6b184d919c2 0x118c4d98c430f8a 0x15dc2bc83990436) (w 0x170c38786d50e5a 0x1d7c15c87410522 0xbbc264846508fa 0x1f543e6877b0b2a)) (q (w 0x1f0417287cb0fa2 0x14dc23d40f18bc2 0xa3c279856908f2 0x1c7c2ca8aa70b7e) (w 0x2aa43e888690e1e 0xbbe03c8b128573 0x10ac07882b90f81 0xae6007889900f6))) (q (q (w 0x2c1f483b50f89 0xe141c0804f0632 0x2b9c2318db50732 0x151a236c4651122) (w 0x13cc0e485bf0b2e 0xd1c621851f0a4a 0x1c3c36d836908da 0x21a456c8aa90992)) (q (w 0xae4417883f106a 0x1f042b085e101e2 0x3c44c807b0856 0xe6436586b281e3) (w 0x178420787c50956 0x1dd453987310e06 0x1f14203831f0016 0x10ac3e080f1081e))))) (q (q (q (q (w 0xba15cc00f00f6 0x1cc415c86d90e06 0x17843e0877514e6 0x103c3e2831f0016) (w 0x10ac00780f1080e 0x22a444f402f80f6 0x1ec2ed802e81e3 0x1f1a017c07b0bbe)) (q (w 0x1b2c32e407b8ae2 0x364c44389f48573 0x364a215c109020a 0x40c778446d9456) (w 0x40e215846d0016 0x146c0af8be70115 0x1a1c36c8703204a 0x106c20388690e62))) (q (q (w 0x364c25c840f0f8a 0x2c0848105001e 0x101c20787c5063e 0xbc00785e30206) (w 0x1f1c2d0884a8117 0x1ec017808b006a 0x21243e34103801e 0xe74061865c820b)) (q (w 0x41400487931b26 0x22c081840f0f8a 0xe7415c4105801e 0x40c20787c5020a) (w 0x3822081c08b0012 0x24bc4d580ff0266 0x3b425c88911552 0x3c081800b00f6)))) (q (q (q (w 0x28e4359407b805e 0xbc081807b1a0a 0x1d8203dc08b0bc2 0x34ea045c7db1232) (w 0x5c43648ccf0daa 0x80426484bb1b12 0x1f2c3e887cd1922 0xd401e84b90f26)) (q (w 0x27ec69b41038076 0xf43e287c7048e 0x1972082c02f0216 0x414061815f910e) (w 0x22c4348aa90d92 0x3c017810b0206 0x1fc2045c02f11ce 0x405433b844f0696))) (q (q (w 0x2843c64103873e 0x1f1c23383850206 0x9c70780ed0f8a 0x2b9c017810d006a) (w 0x2aa41b488910d86 0x286007808b1b26 0x383c1c2880d0cb9 0x364c017810d006a)) (q (w 0x22e050800f0116 0x50c1e8881b02c5 0xec08083bf0306 0x1acc5f0889f006a) (w 0x101c25c80c30016 0x57a050c40f0f8a 0x1f1420d80ed0dee 0x2846c9810d081e)))))) (q (q (q (q (q (w 0x3c44c802f0116 0x1f1c47a875e8117 0x12e43e2904b0fa2 0x290c685871a8143) (w 0x1d400483df1e5e 0x28407f807700de 0x1acc07684b901fe 0xbc045806f00ee)) (q (w 0x18fc81b40a1801e 0x3b41288891125e 0x364c03b86b30012 0xbc045806f0142) (w 0x13f2081c00f0f8a 0x9d413b817105f2 0x21a434383191e5e 0x3c0508d9300ea))) (q (q (w 0x1dc081806f080a 0x1ec2ec802f0116 0x362203dc07b0bb6 0x22b2045c00b110e) (w 0x1dc2c8826f1dc6 0x175c045807500de 0x133c03d802f1132 0x22e06f8f2e805f)) (q (w 0xbe03d85dd005d 0x3984362407b8fa6 0x5c66b40a19bfe 0x142ef85e117c2) (w 0x12842694103800e 0x1f1425987c2820b 0x57e0c58102821b 0x11a123c4610711)))) (q (q (q (w 0x84123404785b6 0x2fc029800717c2 0x12d43e242478bbe 0x91e12382b98ef6) (w 0x432012c02502cd 0x1c5f04247848e 0x100422a8b0485b7 0x117412380c5084a)) (q (w 0x50a215ca95048f 0x42c7fa84558296 0x11b6003800508ba 0x31421284030036) (w 0x91e22e82470856 0x51400c85df17c1 0x10ae1238007017e 0x11e63c484b51005))) (q (q (w 0x2bc223dc35114b1 0x242459b8a591d42 0x134c58e845d0856 0x10ac48485df0bc2) (w 0x12ae25f845c8857 0x100c1d5832d148d 0x10ac06284250802 0x14c254432d88ba)) (q (w 0x91c00288d911f2 0x12dc3f6442b865a 0x12a427ccf550f06 0x109420183310036) (w 0x91c196842b018a 0x1d02123c00508ba 0x1f4c3e787cb10ae 0x177c4f682da865b))))) (q (q (q (q (w 0xb6e05f810d00a6 0x10ae42088570ead 0x340216dc2db0571 0x3421f0c3e107ca) (w 0x353c1c140d18a72 0x1c5438b43e586a2 0xf9452a845c89fb 0xcc420185df000e)) (q (w 0x335a1f2c2db018a 0xf9428dc18b00aa 0xeac5e143e5800a 0x117452a8aef0806) (w 0x289c06887fa8a63 0x34625b87f30fea 0x151e3c384b70fe1 0x12fc20380d11af5))) (q (q (w 0x151c123899508ba 0x176c1f28531090a 0x177c16d80c508ba 0x1e24458879081a3) (w 0x35b21f2c6030f16 0x155e3c6878913c2 0x15c63c584b70fe9 0x3142bbc0071cd1)) (q (w 0x292c22f88a48b2f 0x3140038be11a9e 0x34416d859708bf 0x116c57840d18bbe) (w 0x165e16d80c514ae 0x18fe39e84b70e89 0x1f0a33bc2911371 0x199c4f18557096e)))) (q (q (q (w 0xc0c13781eb0436 0xa4448045578c0e 0x33b42b785570f82 0x180c5f08171030e) (w 0x151c4ca80070c0e 0x91c2ef85db0986 0x121425f84270c7e 0xb6c22e80c50a62)) (q (w 0x34606885970f2e 0x1d7a298c2c318f5 0x1f443ea8c7b0586 0x262c63d45578c0e) (w 0x117a2cbc7a30f4e 0xb6c0af80d10bbe 0x117e26984f081a3 0x6445b783350766))) (q (q (w 0x165a068c2db01a2 0xbe4343866503d6 0x34216dc6070c06 0x11b425440d18bc2) (w 0x356c46c88f900a6 0x1f1a359c0d1000a 0xf961f286cb8962 0x1bde40784b10f0d)) (q (w 0x9cc13b85d707c9 0x34437b82471322 0x3141988403080e 0x12c43c843e58d66) (w 0x646a447159032 0xcc42018a5707ca 0x295c1df86b3018a 0x34427c89d9000e)))))))) (q (q (q (q (q (q (w 0x22921f2c6b3018a 0x344029846d88da 0x2e9238bc6b3018a 0x117445b80191f0e) (w 0x11b238dc6b3018a 0x1c8635980c501a2 0x204c40888b31031 0x1fec45987f48e6b)) (q (w 0x1cd639a84af0fe6 0x1e5e40784af0fe1 0x101c00c87ab0e69 0x6c65e84031506) (w 0x3142eb846d08ba 0x1c6c12389db0d66 0x1c5c068879707ca 0x1c689446d87ca))) (q (q (w 0x1c6e0038d108e2f 0x314068846d0e42 0x1fd21f2c3e50d66 0xf92236c813095e) (w 0x1c8427c43e58bba 0xf94390c7170e36 0xf9635980c501a2 0x1f1a39ac33110d9)) (q (w 0x1cd4401c7c3095e 0xf9435980d1048e 0x289c2578d5c848f 0x1c842ee824687cb) (w 0x91e35980c501a2 0x163c2778e0704e1 0x162427844ef9a72 0x2fbc19a841d077e)))) (q (q (q (w 0x1acc123819116de 0x34622e800701a2 0x91e3038e6d0ebd 0x1fea19ac10915c5) (w 0x1e2a2c7c791096e 0xdda359c8130962 0x12c43bb407f80fe 0xfe41c047218f32)) (q (w 0x1b2e365877a8e6b 0x1dde3a484b10e79 0x1e661fd888310f5 0x1b2a406ccc902b5) (w 0x24940b7481b8186 0x206c54a481d926a 0x254c22e481b8bbe 0x109420e88ac9093))) (q (q (w 0xedc62082350b22 0x1b2a425c45d0452 0x221c45248598bbe 0x212c439c00b009a) (w 0x21642eb85dd099e 0x21662ef8a9501a2 0x281c38c86911379 0x29745658b8890f7)) (q (w 0xec0fe821902da 0x22dc0a18dc70202 0x9bc025893f1b52 0x17742c685811486) (w 0x13e451b83b70016 0x177c54a881b10b2 0x1e1a40dc0d108ba 0x1e2a42cc801096a))))) (q (q (q (q (w 0x1bfa44cc805096a 0x218c438870f07ce 0x1e344cc89e107c2 0x11e44cb84b509ea) (w 0xc641cc8afe87c3 0x21545858d150b7e 0x1c7c39286d50e5a 0xf9e27a84c90c06)) (q (w 0x11e640884b10f11 0x1fda1f3c3e71771 0x12dc3f944b5896e 0x12d43c646ff8f12) (w 0x305c1d58afc896b 0xf9e2ca83e6915b 0x180c2f588cf1a29 0x84e30182129163))) (q (q (w 0x2e3a123c291048d 0x12c43c648cf8846 0x212478a4815902a 0x1f12473c4251606) (w 0x206c42c889907c2 0x21ba1f0c5db0bc2 0x9bc13a827702e2 0x118c01a800b00ea)) (q (w 0x1cd41c0831907ea 0x180c52a8351070a 0x13d420380d108ba 0x11742118a490fa6) (w 0x5c443b85c290b3 0x1d4137827504ee 0xfd462f80350016 0xe141c087350632)))) (q (q (q (w 0x11743018a5506a2 0x1324524840701a2 0x20e44188f0b106e 0x108c2ed85e110b2) (w 0xf8440d87cb08ba 0xff4192831690b3 0x21be242848308a6 0x216422e84bf08ba)) (q (w 0xdec3e1485987c2 0x13242038871135a 0xf9c23284bf0b2a 0x1bfc25a858f132a) (w 0xf8442c85470ae2 0x176c2f0881b08ba 0xdec786845c86f7 0xf861bd845d160a))) (q (q (w 0x117452c8e8314c9 0x109469f83fc90b3 0x120c229845710b2 0x34422e83e1090a) (w 0xf861bd85db1036 0x38da42cc5db1159 0x299425f887788a6 0x24246ba88590626)) (q (w 0x11742ed837b07c2 0x9dc530437b9036 0x1e42bd826f02e2 0x101c27a8b53077e) (w 0x2a1f0c45d083a 0x3444558405017a 0x40aa42cc4f911b2 0x1f0422e81570c0e)))))) (q (q (q (w 0x22243878a070522 0xc6458586df0daa 0x101c52a84c310b2 0xf8422e84270eee) (w 0x20542ec84790992 0x11e21f0c8d90dee 0xe641fa8d151842 0x1f0244cc4f911b2)) (q (w 0x153c0b7829b137a 0x2413b80d100b2 0x8f45f083851157 0x11e4139827506a6) (w 0x21c44c984c902e2 0x226442c831907f2 0x1c3c34886d50e5a 0x1c542ca85bf0e32))) (q (w 0x180c2038a5507c2 0x13e446c84d108ba 0x12fc37b84f5102a 0xdec359881b08ba) (w 0x7c3 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,220453289410566),(7,1116998822741934174),(9,846849518089057878094811643982),(10,968374535937318975),(17,32340684347767820887728146),(18,222104838832153),(23,614087779472288341232139903070),(24,544755279439176704206725972125),(32,7121267441558950232111),(33,9334975834338937225364),(35,41875550224947327084072437437890265226),(36,1013431426891849943),(50,4206091864025759563782),(61,74961887142613322904117342),(63,4462637729275394023059850091356248),(64,118209916428351),(69,5030639288877022623496438497558675),(71,68009678281171655678148742),(73,8855306451275012636719),(75,1085468127255666827),(76,5679292589441038801361746496929799),(80,32342160285471893941903386),(82,9335142502163994271890),(86,118211795427475),(102,5111781311226121239392990652653724),(104,12282028127),(106,74962330121229603585056975),(107,136354475982937),(110,139104932995265),(111,74962366951659658565591218),(114,8486331036855090684078),(116,9187451432340479484054),(117,869295894897696928),(120,73148498539319109830754438),(126,1106930760056754487302),(129,986388935453491335),(130,1089995919091949766),(134,14362984543),(136,75264524470952838343073969),(139,1950109220213071898),(140,76170628652458287556034715),(141,131956832059494),(142,1013428676367556761),(143,465519862336850895076083253388),(145,4543804502870635771214118203359380),(146,131954348662943),(148,8154438261760695328822),(150,19647332235249630121771030),(155,4722789855321559089174),(175,120408805597319),(179,222104838832168),(186,139104396050625),(190,38689426680319771282890794),(192,284758551638698843234070356047),(199,968370137823658119),(209,869298093518282912),(214,9334921796641973665952),(217,32340684347767820887670790),(218,1697298636805591089158),(227,2250736989464842010634),(229,940873120095325174620853338196),(230,126034686140906647232815133),(237,66498447071048940483936394),(239,1139543208956919976),(240,133054732320881),(242,500935525694121074817004306917409889853543),(246,132506654875817),(251,71335294362919492103053487),(265,309521584107542002496365650012),(266,131954281685166),(267,31435871654542306642878486),(273,1441222253865263145),(282,1094492919300546707),(284,7707632599821051413454918989324364),(285,869290946961080477),(291,623968932371431164714435485721),(306,106113677893728),(309,869291496649851040),(325,103915929821352),(329,7969961814379671502983),(334,990912324880195659),(336,12416393279),(345,1121523315305160857),(348,14362591327),(359,8080498159235068321947),(363,139100905865373),(365,41875590641199219943529780021536686118),(366,579425459774628592790361669766),(375,116010826260627),(382,76170628539853451317051553),(390,1121528814205984944),(391,4206245004558790656018),(399,986407080079843475),(401,127008090284239),(406,74962256289173872971538497),(410,986402128519151755),(420,3357685767219580125190),(423,477427745224744987),(431,85770296336475),(445,8855473103703685447775),(462,129206509232267),(465,132504104575136),(466,13892935819),(468,12470512453119216607250),(481,1121530462734844057),(482,72846414748459278966317232),(484,8855486620551492485288),(493,31133086873890276581302297),(494,1085468127255675049),(496,72544035670044190815756383),(497,623997044361407791257462694068),(498,76171255841751290015031391),(499,4361027586369179789662458217226332),(517,1824024375511933004),(533,5111781284323462942300635015077953),(536,123709622419609),(537,136903761952921),(541,1135041812513849523),(546,316941969976580766388065656857),(552,1013430327178846411),(554,1013397337870090382),(558,1835103),(559,1089999768187879590),(566,1080983771161690207),(572,1053962170176192607),(573,9187491979034602627275),(575,114852675792889122365546525),(576,8634125661978016186537),(581,963870386017198219),(582,972895730300870791),(584,123709890822301),(588,139103053611165),(589,114852675792886373922201692),(590,36574175471422335386771481),(591,1135030266232520860),(592,129207314800838),(594,316947410253454002462005059606),(595,69823804979453883109982342),(596,824246153319137418),(597,14765719647),(598,13208620921142909927527),(602,1089984370125455455),(624,5111746645882116336324020418363423),(626,41875712506515238102445837995186839708),(631,330794342172799683370721218246018749218966),(636,119860593147999),(638,1697919189174255711),(639,4427691511729749327912),(640,891425031574052344718489354278),(642,75264672256576809529155758),(651,9298244507668504617179),(653,8634008572235994972295),(657,1914089222441615402),(662,623996742093032377854448754860),(663,73148498440240468388593832),(664,309521584070535900716010504221),(673,4612194985114302054440),(674,128657693171867),(675,1035941174596911199),(679,8670987641972487217325),(683,623994925567847482399228698680),(684,138552290541681),(686,119310837670039),(696,1080977170870698079),(699,1089971726882881671),(701,1089987120582672534),(707,16443400371),(711,1135020366399242335),(715,41875590641199219943498242179560046638),(720,129206508961931),(721,921139219441970303187357696050),(722,1139547611231748280),(725,1085473625149415596),(730,1121529913448792243),(732,136355885326525),(755,7627097173532180577970737516093496),(766,73148646198859336564539471),(772,233105055793214),(783,122106267599560895718228032),(784,1751930493697449994),(785,120410415939723),(786,216055242899462),(787,133606837706953),(788,213308745809960),(789,4206091864026900660242),(790,222652312666118),(791,224851335921670),(792,224853617901608),(793,309521584107447415906389950520),(794,9187577558973267247304),(795,9150620988537844391975),(796,3547439),(797,16107962574),(798,3449113),(799,927828394858242072),(800,1121529912375025817),(801,3416349),(802,3547421),(803,3383583),(806,157784079720490),(807,1085494518957400233),(808,9298244486774964691100),(809,216057524879400),(810,220455571390504),(811,237503102304318),(812,3187015),(813,788217906391629963),(814,599232500292500697545736077446),(815,1918668573440794230794),(816,123709555220637),(817,27179778124),(818,3383599),(821,2072666),(823,238048428548134),(824,3186995),(825,26038927436),(826,119857237434461),(827,4464539943539594018841),(828,3505174138220519301142),(829,3449143),(830,1058466322848465038),(832,3547447),(834,136355079839911),(839,29319919527920163474620476),(840,3547457),(841,1288077325875011610),(842,378344151349018630),(843,7896138818633998917771),(844,27381104716),(845,563003285842886718),(847,477427745224744970),(849,12886392895),(850,3481935),(851,3514703),(852,1121530461929537689),(854,72542670448849852262834336),(855,3383639),(857,1080983767940464735),(859,12655551931824233791558),(861,1139543212782264497),(862,2842911),(865,3514715),(867,27808651527896491276943423),(869,14631026783),(870,986388934446801043),(871,3514721),(872,15100805209),(874,3383655),(875,73148498417721920294625454),(876,3449191),(877,3416427),(881,3383659),(882,1103514963975757970),(884,32342381650910976496230442),(887,9150598488137263218840),(888,7261399777570449922909246547361830),(889,76171477306278366437531848),(891,1035947771666677855),(892,1089972277175771305),(893,3481969),(894,8523206506205483950226),(895,1053955573106425951),(896,1616856045618741298),(897,3449203),(901,121510599155912),(902,76171477306278366437540040),(905,968361341193633926),(906,1135026963469008991),(907,8929206034605582499975),(909,8929206034601757237383),(910,15100805213),(912,981880386882363438),(913,190773858123838),(915,869295894897729693),(917,576512433712513084),(918,3383667),(919,111225787599528249595953192),(920,230906032537662),(921,38689574245281106435366974),(922,977399330532573335),(923,132505983885488),(924,3468240117676453912601),(925,5111746645882116336325124091002942),(931,614088989948012807706387939480),(934,120410416210059),(954,7932924206644854997131),(955,981871590386688024),(969,12886327359),(971,1035947774887903327),(972,968389932254158987),(973,7637776301465502171283),(976,36573880323514957748928556),(981,7084297404314104045593),(1023,41875712506518261007425798414752022687),(1025,14631419999),(1030,68010047247588222999707800),(1034,1089990967195222111),(1037,1094506666282901599),(1038,7121253956603356496011),(1057,1094495120471548102),(1058,1445712661903589414),(1059,2941231),(1060,139102718066783),(1061,76171292771273186416418911),(1062,563001634830401565),(1063,9335169526511208923336),(1064,1562819443804323896),(1065,4722789856972504293398),(1066,3449209),(1067,36574175471426185154011161),(1069,118761685901447),(1070,2596448045819016551326958003372054),(1071,34759975017706604036612121),(1072,1117025214175748299),(1073,13872496542763753201752),(1074,8855401009271242760281),(1075,1080994214576505000),(1076,227057741840446),(1077,38690090862203211029659704),(1078,74962293200719308108980422),(1079,8302030249097967624399),(1080,36574286196931022469922886),(1081,7933032297433958334598),(1082,316947410622438425180156444710),(1083,70428415490241984489775310),(1084,36574286196931022201487422),(1085,36574175471426185221120056),(1086,13893189703),(1087,127008023109834),(1088,9150666051479267770566),(1089,113813078196363),(1090,954876934080757899),(1091,13892804747),(1092,3547423),(1093,11142297325370740170794),(1094,131956025860186),(1095,113812742398087),(1096,235304079048766),(1097,576512433510932502),(1098,423364206046470166),(1099,13892698183),(1101,1966304),(1102,12214345791),(1103,73148498413213370851410054),(1104,106113677910095),(1105,11677474879),(1106,968374535870169230),(1107,11437526296992653131814),(1108,1035943925054292115),(1109,3568439134744695232124535479547185326890016863),(1111,1657391190910009385),(1112,2535588437306175303799484397092946),(1113,37783396483988588098945080),(1114,101717040849042),(1115,1013416029701980302),(1116,8154325639884241059904),(1117,139104396075240),(1118,123709823656089),(1119,1139534415481282713),(1120,1044962122311065775),(1121,1121523865665077401),(1122,1103505066894467201),(1123,123708548317337),(1124,2596457950851484390714305753579580),(1125,968361891486441614),(1126,932341340871843994),(1127,8929237561452778873033),(1128,1085473625417785504),(1129,1008911880251514910),(1130,37783211921949166332772408),(1131,38690238436154699650940957),(1132,119861130018911),(1133,3383643),(1134,316941969976585272188461531210),(1135,15033958529),(1136,10588994098295986184221),(1137,1008926176184377434),(1138,3121499),(1139,616567288431679168969201746015),(1140,87421711769734),(1142,9298028309044847181980),(1143,136353804386393),(1144,139103321718937),(1145,139103322218696),(1147,8043496567099238236206),(1148,119861130412127),(1149,614085967264501865862002835606),(1150,139103322202272),(1151,27180015700),(1152,4722659250934043238438),(1153,67705712620638843091812430),(1154,932332543839166598),(1155,968387731083485319),(1156,117661569892447),(1158,120407194820742),(1159,3383607),(1160,36574286084320138648584248),(1161,4722659247084544401430),(1162,10588710352276196474902),(1163,3449175),(1165,3247018808627530293273),(1166,309521584070549423609587621913),(1167,623996742093032377854448730280),(1168,391843957598208031),(1172,1139516820342284448),(1173,1040432131183337622),(1174,3416445),(1175,3514655),(1176,1121530462063755417),(1178,106114953126063),(1179,932341891634380959),(1180,720663362091032723),(1181,9298244509316563935374),(1183,788217356300238987),(1184,932341340804694166),(1185,1085473625686343855),(1186,986406526632845459),(1187,3416411),(1188,27506309415048039130251290),(1189,34760011924706101771681818),(1190,1134993976173994014),(1191,136352327803005),(1192,1116998271308406814),(1193,139103322177736),(1194,9335174030111037726936),(1195,9335174030110500782264),(1196,127008023109774),(1197,1950092725592473622),(1199,1117010363989803073),(1200,1139547611231748312),(1201,136352327802993),(1202,139103322169504),(1203,138555109933185),(1204,139104395829424),(1205,136354475802753),(1206,1544791853705740326),(1208,7969961814927749578899),(1210,1121520015226888345),(1213,932353986195079302),(1214,8301989710103177642144),(1215,132504104452159),(1216,1040432130981970062),(1217,10603716655),(1218,11678236735),(1220,176480206962750),(1221,9297942725251046023214),(1223,132502896615590),(1224,1117012564959494239),(1225,13208413754460270542886),(1226,1117005967889727583),(1229,1058442130840871051),(1230,132506722082989),(1231,972895731307430035),(1232,856717075553724774155067023386),(1233,16443138194),(1234,869295345141883022),(1235,117657945514073),(1236,132505715417264),(1237,1135030266030686301),(1239,127007485706375),(1241,968374537145278527),(1242,1116994424628682904),(1243,1085495066498637985),(1244,427877702486581286),(1245,3800457156886654279727),(1246,175928236318776),(1248,132503567728809),(1249,118211392684167),(1250,968361341596418201),(1251,864792845160399020),(1252,8486484158686758821927),(1254,1135011022362738844),(1255,38690090808160015501213752),(1256,15827824379233628250134),(1257,118208171532426),(1258,113809588076679),(1260,968391031765778567),(1261,1117012568180719711),(1262,1918659564040838266886),(1263,113643749955256794804297784),(1265,3416435),(1266,13688060629973029552184),(1267,1052321877630205010848246415430),(1269,132506721984687),(1270,113810661818503),(1271,783720904639381663),(1272,128654740119690),(1273,1116998270905163831),(1276,9298244486775031799964),(1277,113813010899103),(1278,13208332681418425950255),(1279,932333094467453063),(1280,4543804502870635784723267683778700),(1281,1441218405574565935),(1282,16107815009),(1283,113643491664804369251631160),(1286,118211393175753),(1287,1117027414004408500),(1288,3481963),(1289,103915594293390),(1290,932341341543014539),(1291,1085473625686335657),(1292,132506990731465),(1293,828762947891486858),(1294,1121528813870399654),(1295,136904298463385),(1297,38689094629935189986885658),(1298,1013416029702013078),(1300,12215107647),(1302,113643491624267574021652505),(1303,14020088508102268911676),(1304,711652309847171095),(1307,8486470663288824971398),(1309,1013428127551529110),(1311,1013428127551553686),(1312,131954280882240),(1313,8486326530506415587462),(1314,968375087236645023),(1316,1013431426891849928),(1318,995413729243398294),(1319,118211594494102),(1320,1085497266998419606),(1321,1117025214578606280),(1322,123709622509772),(1323,968389382498336903),(1324,136904298930380),(1326,1116998273120706712),(1329,121510196502728),(1330,9298280542513307254996),(1331,123709890977992),(1332,995415928669397142),(1333,7969961801734012715155),(1335,616566683083154481839636471947),(1338,1121528811319910573),(1340,69519986919886462005698694),(1341,136904298913952),(1342,106115020226720),(1344,981897980679020598),(1345,981897978665754648),(1346,123709823656095),(1348,1013416029701955726),(1350,106115221528736),(1351,1053959974374162527),(1352,1080981572138434655),(1353,14630510679),(1354,14631485535),(1355,940872212958198064136441004061),(1356,1121502422369714342),(1357,119857236664347),(1358,75264635255000071962632344),(1360,828762948898070675),(1363,37783396492988639521259576),(1364,4722803383716721393726),(1365,15101239456),(1366,138554572243041),(1367,4612122917624525439038),(1368,1121520016703504534),(1369,11806479192865823457309),(1370,1135037413930541228),(1371,13356005721448725102666),(1372,136905372786864),(1373,1121523862846480534),(1376,104576031414278396255133725),(1377,1135039612953886941),(1379,129206845071506),(1380,1040449725517127830),(1381,537330963897042314827213840540),(1383,1013423729370775712),(1384,8486484121854260568154),(1385,69823399006950930005614726),(1386,1035925232752582790),(1387,1139511873076887718),(1388,228707009282110),(1389,38690238350587407786033181),(1391,38690238436163497690366014),(1392,113813010768011),(1394,139103321989273),(1395,3514711),(1396,134705275666645),(1397,123709554942105),(1398,38689094494807957900247062),(1399,118761685926023),(1400,13893189767),(1401,1121530462130856089),(1402,932356183674699911),(1403,1013416031648391321),(1404,15101296729),(1406,8486475169637500305608),(1408,1035945575932575944),(1410,136904298954967),(1411,8486331036855090659496),(1412,130307229155533),(1413,13208413754460270772294),(1414,824256049930616982),(1418,1121523315976634537),(1419,1040455771153162409),(1420,1121523315976364201),(1421,8560329705974331457736),(1422,1040455772629557383),(1423,1121530463808970968),(1424,1058472370632253645),(1425,8671005660219757420744),(1427,828762948696744071),(1428,123709555220639),(1429,75264118786712700272099528),(1431,136905372827879),(1433,309521584107429388863429386265),(1434,1121530462130938039),(1435,1035948325181448397),(1436,10551947485560401289245),(1437,9335169526511208865992),(1438,284757342233196325944452268058),(1439,8634116677871190270156),(1440,1053962173465329862),(1441,1135039612953886924),(1442,1842040971433844776),(1443,9187573055923462799573),(1444,26297235985448724523532298),(1445,100615985488010),(1448,104576695564619044209549341),(1449,119861331779735),(1451,1072082673193328156632066211850),(1452,576512433712513080),(1454,72846488039968136470446136),(1455,127000640020519),(1456,119857237680263),(1457,1094475876803010707),(1458,9298280541963685781725),(1459,5132066196709925222530980943110318),(1460,118209782145162),(1462,1094492920239800467),(1464,15975456864323064266808),(1465,227808473537925018619830550550),(1466,106115489857593),(1467,2170475350252355925755882562535503),(1468,136902151184556),(1469,1950129011758170168),(1470,37783101309053012338475037),(1471,8486466158039527440518),(1472,8486466158039729242251),(1473,579425459663930110101102878920),(1474,70730646931632093518201032),(1475,132506923172013),(1477,1666466567536140370),(1478,284758853980834210783664201807),(1480,824246703410495623),(1481,932333094467387527),(1482,8855306451275415355552),(1483,118761684885527),(1485,136903694131257),(1486,12765709898993713274909),(1488,933433388793365565843364298762),(1491,972895731106177177),(1492,8929206035155875692742),(1493,132506990485703),(1495,1504250109599760391),(1496,130305953980587),(1497,118207567044679),(1500,114852565094406983399596124),(1501,65289927314005958895829145),(1502,127008761258150),(1503,157236001693727),(1504,1040450275608019079),(1506,9335137988668561154249),(1507,828762947421692051),(1508,123709823656093),(1509,623996742093032377857200455883),(1510,103367400792108542938767439),(1512,8929264583050610270409),(1513,1135039612953878729),(1515,76171514204260216671379655),(1516,1139547611097555175),(1517,1121502422705299632),(1519,8560329705972183711912),(1520,1089971726278901906),(1521,1089998115698892935),(1522,136905572950073),(1524,1121528812594921645),(1525,136903762043084),(1526,1121523315976560841),(1528,8560329705974532849870),(1529,1121502421899804825),(1530,9298280542513307295960),(1531,76171514204273961841959128),(1532,9298280542513911234761),(1533,132506923630797),(1534,680113918785863711),(1535,1139547610493149365),(1536,38689906390261073732845630),(1537,139103322202328),(1538,1121528813937426601),(1539,1612416766616059942),(1540,1121529912375042229),(1541,1135041812513849533),(1542,1121523865061089449),(1543,9335174030111171870889),(1544,864788446912536744),(1545,15101263965),(1546,1121520016703463627),(1547,623997044361407791259610415304),(1548,87971601760283),(1549,75264192600716640590938286),(1550,10551960978765486702617),(1551,11806479223652350410805),(1552,129206509478086),(1553,8523224525001234464906),(1554,136904768422005),(1555,1044962122311327951),(1556,1035947225669820618),(1557,972895731307503763),(1558,13208386729564038815814),(1559,1121515068766748853),(1560,9187564044322335940742),(1562,14020088512500852293692),(1564,13208413748962376736809),(1565,968375087236792473),(1566,1121502422705299616),(1567,972895731106373779),(1568,1094493471136735379),(1569,1135039612953886923),(1570,9187564043225576104141),(1571,977399330801049802),(1573,9298280541963685626060),(1574,1094493471136465043),(1575,1053962174002225353),(1576,1008889887535628350),(1578,824256599015235647),(1580,9298280542513239957673),(1582,7626810005599242537875320337236024),(1583,544759813907237043329574289551),(1584,8523413693780991525022),(1585,544759813722756087395885727894),(1586,1044962121035997319),(1587,1089990971155439762),(1588,8523368657784717525126),(1590,1121523315305423046),(1591,9150666051479267909830),(1592,66526762246199),(1593,100067437764751),(1594,113812943519879),(1595,12618090910408166268950),(1596,12618090910408166268998),(1598,824246703410593939),(1599,34760011924705551143452694),(1600,121510733406406),(1601,995415928736440521),(1602,1040453024655990985),(1603,1094494570111664326),(1608,123159933321309),(1609,1139547609419415733),(1610,134705007132872),(1611,1139547610023698649),(1612,139104932864160),(1613,1085495068377907400),(1614,9335174016364457590952),(1615,932356184211603590),(1616,1121523865262686420),(1617,1121523865061171369),(1618,1121531013564825817),(1619,623997044361322215168565248160),(1621,1441214007528063023),(1622,76171514204269013099806900),(1623,131953543487662),(1624,824246703410585742),(1625,309521584070553927758970847288),(1626,13624508557),(1629,972895730904776839),(1630,1013428126947156118),(1631,113261912399926),(1632,1116992773347090489),(1633,37783396483989687744757812),(1634,113813010899083),(1635,1824007878944710662),(1636,123709555277981),(1638,1085463729074946190),(1640,981904030141407378),(1641,8486322025257252274310),(1642,896312544523829383),(1643,1053938531213361290),(1644,1053939081573400742),(1645,9187564045425740357849),(1646,132506923172011),(1647,1013397337870123150),(1648,113812742463647),(1649,1139516820744831129),(1650,106115020071065),(1652,1657391190910009447),(1655,1049465169229701254),(1656,8634116654778761445545),(1657,9150670554528803823816),(1658,188570405298218),(1660,7637861869308599156870),(1663,8117553796213210955915),(1665,972895730300936330),(1667,132506990272685),(1668,3800457156886587105305),(1670,136904298455193),(1671,1925234),(1674,13651113095330943262802),(1676,75264524651099022461124785),(1677,70730646769481062965952646),(1678,113810125013131),(1679,968387731553378443),(1680,1053938531213467790),(1681,932345738918355079),(1682,1966286),(1683,69521315270132641979064454),(1685,18438037404183536125165574),(1686,1121528813870129327),(1687,579422437386256546727319519370),(1688,1040432681274695830),(1689,127007485845639),(1690,6641616088840346386570),(1692,1040455773166624934),(1694,136355549028417),(1696,1835121),(1697,1878064824006098994),(1698,986402131471908998),(1700,977399330801049742),(1701,126447528566823),(1702,128107534688406),(1703,73148498413213370851410063),(1704,127008760782983),(1706,88521357631567),(1707,68010120858905990025855114),(1711,9335092956520846581959),(1712,1053963823470960778),(1713,1049465171377447046),(1714,114852675792886373922201660),(1715,1035947225669755014),(1716,720663362090942603),(1717,85837127803408787347546131),(1718,13651113095330943262770),(1719,136905372827849),(1720,1687665),(1721,72544146377539579370864806),(1723,99517480657034),(1726,788217906391597191),(1727,788217906391621767),(1728,986376289995923603),(1729,11677458487),(1730,1966159),(1731,12214329375),(1732,1687649),(1733,1135026963334570077),(1734,133055739748507),(1735,128648968003659),(1736,824256600088977543),(1737,12886196287),(1738,9187568539678377894089),(1739,788217355763310730),(1741,132502963724459),(1743,64987511270063823201181838),(1745,8523413693231168536710),(1746,824250002012627091),(1747,1094503917571063974),(1748,128655277023401),(1749,995415378779332754),(1750,1835214),(1752,12215238719),(1753,788225053686874250),(1755,75264524642109965081100456),(1756,136355549659256),(1758,1835087),(1759,88521357598799),(1760,8486321992267675230262),(1761,752189109372567687),(1762,824254950485901447),(1763,1013397337601654926),(1765,1139543209292456105),(1767,139099966382192),(1768,69520060742900351029821599),(1769,986402128519118982),(1770,8043708226387663626269),(1771,1135028616763613340),(1773,1121502421899878560),(1774,8633787863964255625246),(1776,65289927304997658451706002),(1778,1085466478122492072),(1779,132503232192687),(1780,1062978720112394410),(1781,9187577558973266985127),(1785,136905372410025),(1786,113260301656094),(1787,136905372336297),(1788,132506721837225),(1789,1139547611097473245),(1790,9335174027362191507637),(1791,12765628834750780792858),(1792,7637780809464317075622),(1794,4908912642396202648349303235002568),(1795,131957033476281),(1796,9298140884736309698590),(1797,1121523315976298665),(1798,8597218682273772396691),(1800,436900845263970329),(1801,7969714099905612644415),(1802,136349643120727),(1803,118761685573767),(1805,1121523865061171383),(1807,7896134288640320413774),(1808,5829855740962542395422),(1810,599232500181779688614419398806),(1811,139104664428760),(1812,9298280542513307328728),(1813,1058466322848276639),(1814,1103483076057931942),(1815,1103497919532032150),(1817,8302021236950171861131),(1819,8597218685024632193230),(1820,1139516820946280621),(1821,1085471426126151848),(1822,96768768655499),(1823,1089972277175812262),(1824,9298244484575740166300),(1827,106115557032093),(1828,123708749643929),(1829,1085473625149415592),(1830,132504104632497),(1831,74962256293718159898493070),(1832,8597218683924583137414),(1833,8634058125027780444298),(1834,1121520015226929305),(1835,1121502422503882920),(1836,1121514518809747640),(1837,123709756276893),(1838,123709488201888),(1839,1008925627905581208),(1842,1080994218401956011),(1843,1441222253865271343),(1849,129207314800782),(1850,128106460790951),(1851,1139516820879220912),(1852,9334921796642242134184),(1854,1067481766359851174),(1856,1085496714625147046),(1859,9187577550725185020087),(1860,623992812493741742514926829724),(1863,828762948898119827),(1864,139104396075184),(1865,1085491220020011184),(1866,569517405434962017292318195775),(1867,73148498417721920294600872),(1869,9298194954321929101383),(1871,1085496164869333158),(1872,123709756735691),(1873,101167351849095),(1874,15385147569556775731260),(1875,824246703410618515),(1876,75264635363083714307678375),(1877,1094475325906346131),(1878,38884584370724171464149310769110007942),(1879,75264635363083714307678358),(1880,16242204843),(1881,9150666051479267508390),(1883,136353267253361),(1884,6789226072426199376019),(1885,9298276032309361516649),(1887,824246703410593945),(1888,869295895300268189),(1889,1121530463808970936),(1890,6789226074074862731402),(1891,824246153117843594),(1892,1121523863249158325),(1893,34759975017706604842237978),(1894,932341339932188806),(1895,113811198722191),(1896,113811198763143),(1897,9187568552321285021865),(1898,9150675058121249792105),(1900,7637780809464249835658),(1901,616566683636709935785243451564),(1902,9298249001915302977622),(1903,73148646203360735088992415),(1904,13355924648408021327914),(1906,10551929466763308425241),(1907,1094498968359288949),(1908,9298023757610624966720),(1909,9150634513084380995743),(1911,139104395591853),(1914,1085473625417834557),(1915,1058442681200779430),(1916,1013430327178813638),(1917,1013431426757615773),(1918,37783211917454912755327005),(1919,8929273571555952459945),(1920,828762947153182863),(1922,114856254618869258408329276),(1923,74962256293718160435437736),(1924,1135041812513841332),(1925,9298249016208954138736),(1927,9150675031733708955702),(1928,1121502422705234089),(1929,5111783788315420822729688700616904),(1934,896317493198766215),(1935,65591568229887283272237190),(1936,10403111055),(1937,1085495066498539680),(1938,103367622207080622914215958),(1939,139101174472872),(1941,75263934283211826116313222),(1942,1085495065290563751),(1943,968375087236792467),(1944,1040432681274720431),(1945,37783396492988639789695036),(1947,1090003613928317097),(1948,968380033428299918),(1949,576517383460937775),(1950,1121515067424563317),(1951,1013416030842986649),(1952,8523364137141049614495),(1953,136901614297260),(1954,8523391177982213742796),(1955,123709554942109),(1956,1013428127551529119),(1957,12214329391),(1958,828762948898177171),(1959,1139543212782157992),(1960,963870386016215063),(1961,8633868956249298886791),(1963,85768014127131),(1964,117658348617751),(1965,9187564043225643098295),(1966,100063209406518),(1967,576504186167091222),(1968,1139516820879220896),(1969,8486213926216710676527),(1970,972895731106341011),(1971,123708548309145),(1972,1013416029702013070),(1973,1094475326778867880),(1974,828762947891437703),(1975,828762948831068275),(1978,1914089222441812010),(1979,932341891634380939),(1981,132506923163821),(1982,1058463573800632415),(1983,932341340804661275),(1984,932341341341606023),(1986,1121529912375124149),(1988,1085473625216540847),(1989,73148498521304711321272466),(1990,8892366571509669748870),(1992,32342160285471893941903389),(1993,136905372541104),(1994,1855549571292708889),(1995,139102583898207),(1996,139104395960496),(1997,132505983983792),(2000,136904298823840),(2001,136904298946720),(2002,136904298463389),(2004,927837190884548746),(2005,1085495068377850032),(2006,7896026205551489368087),(2007,9187582054325886066848),(2008,1040432681274704047),(2010,626472924366146514227314466984),(2011,103916131229862),(2012,4908900263297967448959265700724875),(2015,7969822200590522040467),(2018,108202661326189092844003375),(2019,1121528813870096557),(2020,932341341542989959),(2021,1121528813870055541),(2022,1135020366264803421),(2023,9187564022332707471528),(2025,8892375584756506886304),(2027,1080987064529297504),(2028,75264635291046463315312792),(2029,225331384385924658203321360402),(2031,70126220951324129169359015),(2032,1932094272082010141),(2033,136905372827817),(2034,9298239962829606625341),(2035,1008923977161121878),(2036,1837521980254511180),(2037,1089998115766198441),(2038,792372905794208221733038047279),(2039,1121528813870317752),(2040,1089999768255258790),(2041,4612122918722896109608),(2042,119857371897991),(2045,508958439301955644),(2046,3468267134875634753562),(2047,1121498023584923801),(2049,1139514621117661341),(2051,139104395698349),(2052,9187573055923462537397),(2053,1139547611097522381),(2054,1121529913448792245),(2056,98967926169768),(2057,108203104088588605979025455),(2059,1288149350664880159),(2060,138554572284001),(2061,1139543209829400749),(2062,139104395731117),(2063,316949224232528776009641082936),(2064,981870491076804751),(2065,1035937327380496551),(2066,136349643186265),(2067,1139547609419407541),(2069,1288149350799867966),(2076,1085473625350676640),(2077,69520355917831526730317998),(2078,1053962173868007622),(2079,1089975026022015142),(2082,69521167673662056447795350),(2083,130304208887976),(2084,1085473625417875624),(2086,9335133471322756522158)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2399940 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9cc13a823d1155 0xdc005899302e2 0xc646f486910daa 0xe1439a87190e1e) (w 0x1c2c2df8acf06e6 0x180c20384bd14aa 0x165427a80d108ba 0x15ec0fa8de88b7f)) (q (w 0xc5c05e88a91612 0x298c1e68ac7070a 0x14dc10941f588ba 0x2c1d2835d1bd2) (w 0x16540fa8401017a 0x11941f384790b7e 0x3441f088f30e2a 0x1acc40a845d119e))) (q (q (w 0xdec46c86f709f2 0x2642109c81b09a2 0x13e4467821311ce 0x206c22e837b11b2) (w 0xdee25987448427 0x20241f0c4b30ff1 0x1f0419687c48b7f 0x41c3668a25029e)) (q (w 0xcb6109845d0172 0x374a404c04d0c45 0xcb610980d1065a 0x22a418f84bd18bd) (w 0x25040a2800b027e 0x30c42cc90d066a 0x84c068845d065a 0x3446e9432d9a4a)))) (q (q (q (w 0x11c0b748998426 0x8941f182a3166e 0x28940a581c3042a 0x41c366879b1486) (w 0x34444c80090172 0x84c2f085db1036 0x2a023c45d065a 0x30c2128335063e)) (q (w 0x84c068845d008e 0x70e0868047865a 0x100c1d58bd70671 0x70c0618425146e) (w 0x11742ed832d008e 0x11e109881b01a2 0x15c53c41c3952a 0x34422e8151116e))) (q (q (w 0x1e5424e8740842b 0x101c3e987cb0f9e 0x31f4454814f0802 0x8543e0845d0f36) (w 0xc7e10981c30186 0x7f41c285330381 0x15c0c18a5d0432 0x10045218275084e)) (q (w 0xc7c03b8075178e 0x344005821508ba 0x85610981c30186 0x212431a83cf182d) (w 0x30c10a84250802 0x70c02388cf0426 0x227a10ac45d1036 0x134452803d13f6))))) (q (q (q (q (w 0x70c06182150012 0x70e109881b01a2 0x13d426e8bb3140d 0x1a2c42a86870daa) (w 0x8662fa85ce842b 0x100c19c8341097e 0x26f410a89db084a 0xc7e3cb88f908ba)) (q (w 0x10947148d4d182d 0x8544de432d88ba 0x1f0418f832d13b6 0x9d413b8a2502e2) (w 0xebc03c82ef00ee 0x11b40618a370cba 0x11c0e188f90f2e 0x34422e881b0426))) (q (q (w 0x30a47be8bca808f 0x236422e8b3714b2 0x176c5a18d631df2 0x34446c8b370bc2) (w 0x213a0e1c04708ba 0x84e212841d0846 0x2f41fe87990015 0x84c4248a3b064a)) (q (w 0x3440e1804708ba 0x294c1b9870c842b 0x14b218fc86d064a 0xcb6521827503e6) (w 0x317c01a800b00ea 0x1cd452983f50aaa 0x1bcc2428381070a 0x34421284230e1a)))) (q (q (q (w 0x17840e1804708ba 0x283418b43358bb6 0x12fc242848308ae 0xcd60e1845d066a) (w 0x178c113865102dd 0x212c79b43ab9486 0x13c105800b123e 0x155410a81570756)) (q (w 0xdcc261854b099e 0x294c1b78735070a 0x117452a84250846 0x70c0688335008e) (w 0x221c093815a8757 0x89c00582d90112 0x117426180d10452 0x16544f28d6c8a5b))) (q (q (w 0x180c10d852d102a 0x1ddc3e082910e2a 0xe1439a83ab065a 0xdcc1b7837508f2) (w 0x2644529854b0aaa 0x109c20e842314aa 0x11c22e8407084a 0x85406886f70386)) (q (w 0x2dc0ad432d866a 0xf642008e8706eb 0x332426284a3079a 0x117425f8ac30a1a) (w 0x14b61528bba8757 0x2cd468c85830875 0x2c242b6852d02b6 0x143466483ab062a)))))) (q (q (q (q (q (w 0x8540e1831f1586 0xcb425f84c5066a 0x40aa1d5c45d008e 0x16542f587291112) (w 0x128c1ec8e871322 0x56c29a85370a96 0x2dc00583a506ba 0x33240fa8401017a)) (q (w 0x177426888cf102a 0x131425f84650756 0xcd410a8715065a 0x34430386030386) (w 0x310a0e1c04708ba 0x30a41ac86f30686 0x8563488e6683eb 0x115c25f8a5903e9))) (q (q (w 0x17845a18d630702 0x11740688b370bb6 0x2162196ca95008e 0xcb4061845d01a2) (w 0x84c42443358386 0x212c2f143ab88ba 0x133c1c2804d0016 0x2954529854b06de)) (q (w 0xeac19a80d1084a 0x70c22e80c31476 0x241219ac047065a 0x298c4fd83851152) (w 0x28ec19a84bf0802 0x3440e1832d0186 0xcb67cb81c388ba 0x2cca19ac2c31221)))) (q (q (q (w 0x1fe43a287630b2a 0x1f1425987f70ff6 0x53c0a581510f82 0x10ee484845d0c0e) (w 0x121456183430e19 0x23e422e843b0986 0x81436b452d880e 0x2c2b68e8f1d72)) (q (w 0xd5c1b7850f0b9a 0x178429680d11886 0xcb448488f90bbe 0x15ba1abc0470386) (w 0xbbc2bd85cd03e6 0x41c0a2846300ba 0xd5c068800b0172 0x14b421a842f062e))) (q (q (w 0x242447c85df0bc2 0x117402381c3065a 0x240848fb886af 0x10bc21a831706ae) (w 0x23e42ef85e10a5a 0x11c0e1832d1212 0x14b421a8a4908ba 0x11c19685df0bc2)) (q (w 0xcb60e188f908ba 0x10ec3e2841307c1 0xf86286834486af 0xc5c1f085df06ad) (w 0x1214241814f0e82 0xcb425f84c5090e 0xcf447c845d008e 0x11e06881c31212))))) (q (q (q (q (w 0x53c3e2835706f5 0x349a196c45d1212 0x12dc3bd433d817a 0xdee0e183578f86) (w 0x17842298e371585 0x2c0258d4e87c3 0x243419e83b3114a 0x3441bd80c3146e)) (q (w 0x1fea023c1c3008e 0x200a1bdc819095e 0x2942023c1c3008e 0x70e22e88f30bf2) (w 0xef421f80e105dd 0xd6c67f40e18796 0x16400483bd0767 0x318a21dc4d31182))) (q (q (w 0xecc00580b9020e 0x31bc070c32701c2 0x166c0cf84fe8a5b 0x262c29c85ed0aca) (w 0x7ac3cf87a30f4e 0x714332892d0df6 0x5bc34386890d1a 0x9dc14c817105f2)) (q (w 0x118c1de82ef0af6 0xe1409e813b0f9e 0x181c301847b13f6 0x1f040a585db09aa) (w 0x14b458c842f0b76 0x117425f84c302a2 0x17842ef84d301a2 0x1d020cfc0470572)))) (q (q (q (w 0x1e540b887d30cee 0x12fc06880e109e2 0x17842ef84d31dbe 0x5443e0814f008e) (w 0x38622e82b90986 0x140c2b781d90421 0x54432780e1165e 0x17842618edf09a6)) (q (w 0xae422e819f0bbe 0x3d1402340e1808e 0x38422e8483090a 0x1342d040e1952a) (w 0x386070810c833f 0x134c0058b6916d9 0x84452e82ee8a5b 0x318405c8151080a))) (q (q (w 0x193c0c683c50016 0x14b444084c31a72 0x295438583511842 0x31a421284270846) (w 0x21fc19783870072 0x38402380d108ba 0xff2296c357078b 0x3c1a2aac32b08a6)) (q (w 0xe402e8f411b52 0x134c63783f508c6 0x117425f85df0bc2 0x384296890d114a) (w 0x166e0688047078a 0x4fc2cd84bd14d1 0x117429680c3121a 0x2fd22cdc0e101a2))))))) (q (q (q (q (q (q (w 0xc5c19585091086 0x2c1424384850906 0x11c22e859b084a 0x35c4236459b81c2) (w 0x166e1e2859b0b43 0x19de3b184af0ecd 0x24b4366c6750be1 0x19dc1618ab30d12)) (q (w 0x2d7429b855106f6 0x180c4ed8a830522 0x52c58283c50c0e 0x12fc52a8407029e) (w 0x38426181510f82 0x1d0236bc45d0b36 0x5c43e982db0522 0x30c004804b17c2))) (q (q (w 0x101c0a7814b160a 0x130c0a887c1097e 0x229422e85df0bb6 0x38406886d7121a) (w 0x9d411e8aca85b7 0xb6c02e818d1e82 0x178426988a50c9e 0x54436b85df121a)) (q (w 0x34426184bf0296 0x11c07080c3078a 0x235202ec59b08ba 0xb0c4ed83e50522) (w 0x19dc3a087c117ee 0x52c0a78151097a 0xdec232845d0c0e 0x2fec2718da485b7)))) (q (q (q (w 0xd42f184050016 0x4fc0a18a551b1a 0xf1406882db098a 0x17406181c30a2e) (w 0x11c070859b08ba 0x16342718274806b 0x1392068c4010806 0x12f452a8a45092a)) (q (w 0x17745618b6501a2 0x30c02e81c3006a 0x166c023845d01c2 0x2c5c7f540358a5a) (w 0x1de425b87ac808f 0x5c4276405d806a 0x5643e040e189e6 0xa1c140863f0387))) (q (q (w 0x295216dc05d08ba 0x33402c43c586a2 0x33613b89f302ae 0x3342ca809510b9) (w 0x1f443bd87d30e82 0x117430386030f52 0x3b42f085db006a 0x176c1d984630faa)) (q (w 0xe1422e8af10986 0x21fc1c083f506ae 0x10942038357078a 0x256a066c45d084e) (w 0x1714231871901da 0x20f41e28287012a 0x1d4c3c68ed50f76 0xd43038603106e))))) (q (q (q (q (w 0x109c212840706ae 0xc6443843b388ba 0xf1426485950702 0x1f2c3e687d30f9e) (w 0xd5c06a83b3080e 0x33421285e109a6 0x3362ed87d508ba 0xd5c066845b188d)) (q (w 0x1bc23140cd8572 0x117406684be86af 0xdbc639856c819b 0x21fc69c8959167e) (w 0x1de425887b08767 0x5ec0e344b1806a 0x137c2f6851f005a 0x14dc61c8521043a))) (q (q (w 0x294c2648d6d0632 0x24b41d986f710da 0x1c4436a86e30e5a 0x1ddc14385c30e1e) (w 0x12fc20384270846 0x236401a845d0c06 0x26442ca84b109f2 0x134c0668479102a)) (q (w 0x165427e8862896f 0x1bdc35984f50a72 0x12dc06a8af9102a 0x264427c88d908ba) (w 0x12de26980cd08f2 0x2952276c35314a9 0x21fc52984fd8a96 0x14b625f842309da)))) (q (q (q (w 0xd74276885b18d1 0x18fe22e859b90fe 0x1f040ab804500fd 0x1c64348845d137a) (w 0x153c22e84c310c6 0x5ec3908385009e 0xc6436a8a551326 0x1ddc1c0870f050e)) (q (w 0x101c21384ed10c6 0x13e425888d908ba 0x18fc37b84d1097e 0x236422e852d0d66) (w 0x20544c8859509f2 0x1160668715096e 0xa1c14081c30eed 0x31a03fc4b108ba))) (q (q (w 0x2c1402240d981b2 0x11606688d908ba 0x70e26983b301a9 0x194a109c21308b9) (w 0x81c34e816f0462 0xbe43e083210406 0x149429d81af03f2 0x1c841c083470a3e)) (q (w 0x5c40bd817f0632 0x1b8c26d8b0b1872 0x1c6438786910daa 0x84c3598a0709ea) (w 0x1fc0e186f70992 0x180c25f84c3080e 0x236454980350c0e 0x12c427c8379102a)))))) (q (q (q (q (q (w 0x264423c845d008a 0x236422e8b05019a 0x177c02285d9019a 0x1fe5188fac808b) (w 0x31a2022c0450d95 0x33643f8b3f06aa 0x216c43f835d18d1 0x14e445885468427)) (q (w 0x15c41cc85930a12 0x2fe472c85d30baa 0x117426282db132a 0x163c25a804508ca) (w 0x3842e0423184ee 0x1c94340885504be 0x100c5dc808d0e52 0x180c5e9832b0ae2))) (q (q (w 0x17402284650c0e 0x1762c785950dfe 0x29542438e371685 0x38622e8045090a) (w 0x3454396870f18b9 0xf9c2b880e10732 0x165424284650c06 0x11422e84870b1e)) (q (w 0x121c02e86ff0a8e 0x121452a8483062e 0x21da02ec45d008a 0x265453280e18a12) (w 0x8c426984b500ba 0x295424183170dfe 0x11422e8487090a 0x124022405d8bc2)))) (q (q (q (w 0x11402e886f08ba 0x11615c85df08ba 0x17628884570791 0x10c42e182870e81) (w 0x8c622e8603080e 0xcfc2508bd303e9 0xb6e1938c6c8573 0xc7c43f836d167d)) (q (w 0xdcc43f8a52863f 0x11436543b386da 0xf9e7898634808b 0xdcc29a83a50379) (w 0x16dc18b816d06da 0x243423141bd87b2 0xd43d44479808a 0x52c2ab87d28963))) (q (q (w 0x117402281510f82 0x12de2cb87a4896b 0x101c25889f30969 0x1142618151084e) (w 0x244225ac45d0bb6 0x1cfc78782c30f56 0x181c3df87bd0eba 0x5443e0814b006a)) (q (w 0x20ba27cc45d008a 0x1446415876b0a62 0x1f040a586071376 0x14c622e804502a2) (w 0x1f0429889bb1059 0x12dc22e804502a2 0x14c665f87b8896f 0x14ee7858fe51221))))) (q (q (q (q (w 0x5443e0814b0c0e 0x1f0443d845d008a 0x151e22e804502a2 0xcd225ac5df0969) (w 0xcd6303837b07ca 0x1f04303855116b9 0x117402284c302a2 0x52c33b83350b42)) (q (w 0x276c20387c114aa 0xd425a8a8113e6 0x1142618151084e 0x14dc366433588ba) (w 0x1a2449682c316ba 0x1f04303837b1566 0x175c2a7c6030cee 0x11426181510296))) (q (q (w 0x37542f8455788ba 0x16742cf85430c06 0x404c45718586 0x15c42eb837a8003) (w 0x21542e285c309f6 0x26f4344868b125a 0x27cc19a855708da 0x12d454089db0cee)) (q (w 0x130c0a581510f82 0x101c02280350c06 0x2d7204cc45d084e 0x101c22e860709fa) (w 0x12d62a38510866b 0x52c2038607066a 0x117402281510f82 0xd409487ac866b)))) (q (q (q (w 0x126024845c8253 0x171227ec4af1021 0x23c04686031742 0x11422e8005004e) (w 0x2ec0474547850e 0x155e022845d000e 0x42c00580c1027d 0x82c27985470aae)) (q (w 0x12f42038f9b0ad2 0xd9409484270e82 0x295424a867706e6 0x276c2d0804508ba) (w 0x11b22a3c0990092 0x167c2ce8cc30a9e 0x1a2449685f11222 0x21542e282c308ca))) (q (q (w 0x19dc3038ab30d16 0x151c3e08a55092a 0x180c20388f306f6 0x1d0402489db050e) (w 0x264094845d084e 0x26627e87f28093 0x12560228b2908b9 0xd422e8aeb1981)) (q (w 0x13f624a87c1008a 0x299c255c0490955 0x300c22e454788ba 0x204429f80248a9f) (w 0x17c433187c3095e 0x181c5598689125a 0x1d0433b82c30c06 0x167c2ce8045029e)))))))) (q (q (q (q (q (q (q (w 0x17c404c853d11aa 0x181c5598689125a 0xd45408281098a 0x12ac232860313b6) (w 0x117466486770586 0x21241bd84950f82 0x2352012c5470092 0x177401243e587ca)) (q (w 0x124433b82c307ca 0x21241bd84ab08ca 0x151c54089db0502 0x181c02484950f82) (w 0x23e2012c03508ba 0x1fea024c0250bbe 0x176c196437b8966 0x9447c8a670986))) (q (q (w 0x7aa012c04908ba 0x12630384b11a96 0xf963ae8b7d0f71 0x12634386650091) (w 0x21fc4fd879505f2 0x94303860306da 0x1174022814f1982 0xf947ae44ab806a)) (q (w 0x23410d86790f62 0xf6418f84010b22 0x2cfc25184cf079a 0x12f43a08cc10956) (w 0xd422e814b029e 0xf962b98025008a 0x1d42c88593048d 0x133c09f804d0216)))) (q (q (q (w 0x21fc39a838507ea 0x114385897d0922 0x109c3a08aab08ca 0x941f2845d098a) (w 0x16e418342478faa 0x42c03a859101be 0xfd42678a25009a 0x25f443f8735070a)) (q (w 0x9424a84910e16 0x11422e81511556 0x91e12387c101bf 0x53c1f2ccc11565) (w 0x11401a845d0c0e 0x131421383e48957 0x28bc39486910956 0x20e43b987c10586))) (q (q (w 0x20cc18f849101be 0x117430382471082 0x175c2328025006a 0x12c40248a0281bf) (w 0xdbc43f89fb0f2a 0x3304203860716ba 0x11426181510f82 0x12fc52a8035084e)) (q (w 0x12622e802501be 0x31bc09e85891591 0x209a123c32f12b2 0x1f3c503880f152e) (w 0x1a24345892d10aa 0x5443e082c30956 0x1daa18fc45d008a 0xc7c3b7876d1166))))) (q (q (q (q (w 0x33040a58407048e 0x109c02281510f82 0x94024845d006a 0x117406f84bf0986) (w 0x20bc68487a68093 0x2d741b7887f13f6 0x5443e084070c0e 0x1d5c01a87bf14aa)) (q (w 0x11426184bf084e 0x91c75d431f88ba 0x26f434588550b8a 0x180c024831f1076) (w 0x1f046608407004a 0x109c02284c302a2 0xd422e80df097e 0x178c024c5d70fa6))) (q (q (w 0x198c0e6816681bf 0x1e7427d89df0b32 0x281c2e2876b1056 0x1a2434588550b86) (w 0x736303860305f2 0xcc41fc8d1b1281 0x11401a805719c2 0x209c24e879e848f)) (q (w 0x6ca0e6c1cd0e9e 0x136c048821d09ee 0x132448981e704b6 0x1dcc41686370002) (w 0x1ef4419883d0eaa 0x199448786d50c7a 0x1a1c34581cd0f4a 0x33043e7824705f2)))) (q (q (q (w 0x70c1b287c10756 0x109c52a814b02a2 0x23cc42484c3080e 0xd422e86070c06) (w 0x37c0248025008a 0x12605d8c4c8003 0x26ec3d24091808a 0x1c4c20040df905a)) (q (w 0x70e022819f10b6 0x15c4fd853319a5 0x1e520e6c045006a 0x2c2429a81af03d2) (w 0x117425f860706da 0x84c42d81cd09a2 0x19940e183cd0946 0x181c30182f90d0e))) (q (q (w 0x52c24a87c1097e 0x212422e8045098a 0xd424a87c11982 0x117402284c5029e) (w 0x91e01280010bba 0x14442cb849d0a75 0x1d0424883b30c0e 0x1774012845d0bb2)) (q (w 0x130a12dc0351982 0x2954203825b066a 0x27ec43f85dd0bb2 0x330401284ed008a) (w 0x96e01a845d084e 0x330412d80df0f79 0x27ec43f8427006a 0x94022845d09da)))))) (q (q (q (q (q (w 0x5b44da88ec81bf 0x12441b9853513de 0x37c3e081510986 0x176443f89fb09a2) (w 0x11401a84ed14aa 0x117421385dd004a 0x12fa000c001048e 0x422e80df94ce)) (q (w 0x2bc41fa8478848f 0x11741e28a490702 0x61238001004a 0x12fc5338247952a) (w 0x141b1425b88ba 0xcd62ef8246863f 0x3bac38c82150f29 0x310c27985670b8a))) (q (q (w 0x101c303860316ba 0x96c01282470bc2 0x53c0a887c11982 0x85601a845d008a) (w 0x5c412f8f0f0f7d 0x170c2e284f309d2 0x1a2c046890f10aa 0xdfc4de81450d0e)) (q (w 0x180c23082151102 0x5443e08cc10c0e 0x11e42f084d3006a 0x421f83cb1a66) (w 0x299c261814f066a 0x11740228247004a 0x12d210ac25b080e 0x101c303821503ea)))) (q (q (q (w 0x330412d80010296 0x130c0a781510f82 0x299c19a8035008a 0x1f4c22e8247004a) (w 0x27fa000c2470bb6 0x14c5c94025815e 0x1b5461681e083eb 0x11b44de84f50d0e)) (q (w 0x2643cb83191756 0x17642fc8bd11752 0x23e421183130bae 0x13140a58dd708ba) (w 0x276c27e8045097e 0x23e421184950f82 0x1147a4845d0002 0x2a4c3e2800108ba))) (q (q (w 0x117421185548133 0x8561c9882883c3 0x20ec7f28f0b0bdd 0x91c0f28558848f) (w 0x1a24346892d0df6 0x3adc303860305f2 0x1140a78cc10296 0x46c3e7803508ba)) (q (w 0x293457780bb027a 0xc442ef845307c2 0x119424a87c10a9e 0x108c25f81e1008a) (w 0x1784000809908ba 0x117421184c50132 0x177c196411b8002 0x7961bd880a83c3))))) (q (q (q (q (w 0x78608d81e10131 0x96e3b284b30ec5 0x78604c85db03c1 0x2a44196cea50d11) (w 0xdee2ef8098866b 0xeae40384b30fed 0x4a618882310251 0x215409484fd11a9)) (q (w 0x96c1618c350e4a 0x117430384650912 0x16fc2ca80990002 0xdec1d584c30236) (w 0x46c0f281e108ba 0x2ee42f08a8e8463 0x17ac29b85691522 0x16540948711125a))) (q (q (w 0xd0c232837b0756 0x8c43e084950986 0x264000845d0c06 0x46c0f281e10b7e) (w 0x26422e81e111fa 0x4f422883fe8237 0x2640228381070e 0x46c192845d0846)) (q (w 0x117421184c50002 0x215c3b541298002 0x52c1618fe50eca 0x117402281510f82) (w 0x20bc215883a83c3 0xb0c51742319016 0x46c64280008757 0xd0464043b38132)))) (q (q (q (w 0x121c08d80011586 0x28b21e2c09908ba 0x3b7478588551daa 0xbd446a868b0b2a) (w 0x3304303860303c2 0x1140a781510f82 0x1f04118803508ba 0x1174022814f02a2)) (q (w 0xb0c19684aa83c3 0x21043b988331072 0xecc2f083c503c2 0x26423284870e82) (w 0x1f040a7814b0252 0xdec22e804502a2 0x134c1a184e683c3 0x12dc27c4231867e))) (q (q (w 0x4f411881990bb6 0x1284670838700a6 0x78425f8407067e 0x264000860706f6) (w 0x1f04660814b0236 0x1174022814f02a2 0x281c2884199806a 0x131424382b883c3)) (q (w 0x264000845d0986 0x4a60cc81290236 0x215427581e1048d 0x1a243458171125a) (w 0x134c2cb82f91372 0xd0c19f84a119c2 0x1143038603080e 0x4a408d80990002))))))) (q (q (q (q (q (q (w 0x11940cc84c506f6 0x1f4c04c845d0912 0x1252094c0351982 0x409487c11906) (w 0x1174261811b0132 0x176c04c411b8332 0x2647b3811a8133 0x6022845d0002)) (q (w 0xd43d784b30f59 0x46e2ef88028133 0xeb42e988b50b21 0x305464f41298b4e) (w 0x52c01a81290946 0x3342678091008a 0x12f4000811b10b6 0x1232048c5dd08ba))) (q (q (w 0x4a6022811b8662 0x24654980910f89 0x2a4c0488b050f89 0x175c2ef800108ba) (w 0x2ea41a082188123 0x7866058a9c8333 0x121c5fa80e114cd 0x38622e84bd1006)) (q (w 0x9fc5fc833505e9 0x2645478a670586 0x180c070825b03ca 0x11943e0814b0c0e) (w 0x200c2438741097a 0x1174022814f02a2 0x24400088030bc2 0x3862818bf08133)))) (q (q (q (w 0x404c8b050219 0x30541b1409988ba 0xd422e89fb1a3e 0x15b2086c001008a) (w 0xad429b816d138e 0x164c49685d30be2 0xb0c55988d50d12 0x401a86070c06)) (q (w 0x1140a887c1029e 0x79622e84bd08ca 0x13240bd88451ccd 0x1dc43b5875b0463) (w 0x1e9a123c6030eda 0x20fc41a882f0462 0x52c301824703ca 0x143c5fb84f30f82))) (q (q (w 0x4022815117ea 0x8c622e84bd0122 0x8c43df81e50eb9 0x1145fa850f0296) (w 0x12f40488001006a 0x164c46b41e588ba 0x9fc2e987bf0eba 0x180c08681e504ee)) (q (w 0x11943e0814b0c0e 0x2446ca88490e82 0x1140a781510132 0x117425e80350002) (w 0xad46bb8534821b 0x6f425185d31612 0x70c0e68a63079a 0x143c268810d033e))))) (q (q (q (q (w 0x2fd4094814b17ee 0x54404c8d951092 0x401a8045029e 0xd622e84bd0122) (w 0xd41f382130199 0x2440948d951092 0x422e84bd0132 0x17201aca930f8a)) (q (w 0x2445fa8a670a12 0x120c2f08c4b097a 0x117401a8487090a 0x1f5201ac0010132) (w 0x1d7c3e687cf0756 0xd45828a9480bb 0x37da048c45d0002 0x36dc28184e90342))) (q (q (w 0xfbc04e8740819b 0x9fc3a0410d8d5e 0x43434382f90253 0x4ec25884630732) (w 0xe041c287c50632 0x53c303860308f6 0x26402281510f82 0xd425f8407160a)) (q (w 0xd6048845d0002 0xd426284251529 0x130a022c00108ba 0xd47d1409194ce) (w 0x6022845d0002 0x10945a383ad1655 0xf341ec8590806b 0x2660a884c0808b)))) (q (q (q (w 0xc2c18489b51399 0x70e63887d2821b 0x3443d441cd8002 0x7962ee85d71586) (w 0x1e5413b81711201 0x260413782751366 0x7340f28d3d0a62 0x7963e084010b1a)) (q (w 0x84e344892d00b9 0x84c6558fe505e1 0x39d453787950f82 0x173c13b808101a2) (w 0xce40f28b1f0ba6 0x160408580050076 0x375c2008403076e 0x52c0a8813b0272))) (q (q (w 0x17742eb8465098a 0x184c305883a83cb 0xedc00d800a8427 0x274c2008403028a) (w 0x2624559423183ca 0x33043ea875f129e 0x1f0400086a30bae 0x91e0a8814f0186)) (q (w 0x70e00081c30f51 0xbe43e0425b8f82 0x7ac10986650d0e 0x2b0c13b81711b72) (w 0x96c068826f04ea 0x163419c87950f26 0x91c2008403127e 0x175c6eb80050bba)))))) (q (q (q (q (q (w 0x21343af424782a2 0x54435185d70faa 0x45c362425b8002 0x1f0215ccdff022f) (w 0x173a12dc15104b6 0x100c2c0833901a2 0x91c12d80c30802 0x375c118800503ca)) (q (w 0x3467a384c50bae 0x294a0f2ce751a05 0x162425184f11612 0x175c6eb83fd079a) (w 0x7c39d83388463 0x2b0c0f282311bae 0x17740688a290bae 0x2f0400541e58002))) (q (q (w 0xf342518b0914a6 0x175c6eb8401076e 0x184479d41e583ca 0x1ea43ea87cb0f82) (w 0x3ffc0ad42318002 0xc0c1188795040a 0x2c242c0856d0ba6 0x2d9428784a315fa)) (q (w 0x177456181e5006a 0xd62eb8dd701a2 0x1f3c5a8860d0e45 0x1f0c3e687d50ebe) (w 0x4514877b0f8e 0xd601a8d2483cb 0x160420180d90ba5 0x175c5b28afd0672)))) (q (q (q (w 0x182c39140d98bba 0x1f543af87d316a2 0x1dec3e387c30f9a 0x175c6eb85dd01b2) (w 0x2400280d11452 0xd66928001006a 0x100c2c6868504e9 0x2cd41ba40d98802)) (q (w 0x2bf419c85810806 0x17742eb800516ca 0x182c30688388463 0x96e000800f048f) (w 0x2340078d930261 0x1dec3e980d90c16 0x36600085d70faa 0x2c2c680c50525))) (q (q (w 0x3645b2823115fa 0x31042ee85d71586 0x17ac79e825a81b3 0x17429c860d0f82) (w 0x222438f80d90f9e 0x3cc56086c511b6 0x1f0c3e687d50ebe 0x119401a877b0f8e)) (q (w 0x175c6eb80d10bba 0x44494035898a 0x25413f885281b3 0x55c0aa87c10e82) (w 0x253c5fe42318002 0x55c6a6850d1b26 0x1f543bd84c51586 0x1f0c6c280010922))))) (q (q (q (q (w 0x17742eb80d1006a 0x139452240359b5a 0xa4e14389ce81a3 0x3b0467285cd0881) (w 0x34463887a885eb 0x1f4c25e85d714a6 0xdcc2118491084a 0x2272068c00114aa)) (q (w 0x1ca43488ab3002a 0x1d7c14880d100ba 0x12f424887d30e82 0x119421284270846) (w 0x36f42eb87d50bba 0x3463e087c3006a 0x1d7c148885116a1 0x109c24887d30e82))) (q (q (w 0x1f22196c611084a 0x2b0c1a1832d1552 0x1f1c01a840708ca 0x18443e185dd0f9a) (w 0x1dec2eb87d50f82 0xcb600080d11b26 0x1d7c02e88e516a1 0x1f2202ec7d50f9a)) (q (w 0x17477d8335871e 0x3443bd832d0f9e 0x175c01a84650f82 0x1763e185dd0f8e) (w 0x1ffc3d48f4b0525 0x1f4c52987410c16 0x101c2128427097a 0x2b0c1a184f30faa)))) (q (q (q (w 0x34600085dd0bae 0x1e5406882f5093d 0x159c106820b02de 0x2b0c7cd83430352) (w 0x36141e985dd0bae 0x12442708a5281a3 0x3e6c2b38343084a 0x25fc6de80011586)) (q (w 0x3443bd85dd0bae 0xa4e01a87c300ba 0x108c248825b03c9 0x1f3c19a87d5084a) (w 0x1f0c02e80d10526 0xd62ee85d7006a 0x376a02ec5a9163d 0x40be40d1841e))) (q (q (w 0x7962878c0c82fb 0x96e142817704bd 0x30ea142c1590989 0x23946ff4293854a) (w 0x37743c542f5945e 0xdce0ab8fa4865b 0x2aa2109c2131081 0xab407543758002)) (q (w 0x1f5c30b87f881d7 0x205c30b87da86f7 0x258c69e87e28767 0x448a8130878b) (w 0x186430e87e287c3 0xf9e21188f287cb 0x1caa1f7c0010975 0x91c10943f58002))))))))) (q (q (q (q (q (q (q (q (w 0x1dec470902a8427 0x91e3e387d50ebe 0xffe3b18b9d0efd 0xc3a215cf651bc1) (w 0x109c262430f882a 0xcd619a87ce8883 0x31c2228cefb0989 0xf4c57e44538002)) (q (w 0x3f5c412445d879a 0x245409a4461a032 0x3e443f0446d8002 0x442944798ec2) (w 0x288a246c095090b 0x2d4c13744958002 0x2bf422e8e04893b 0x3bec5e8445d806a))) (q (q (w 0x4098449f8922 0x4d600081348263 0x4ca1f4c00107d1 0x409741338002) (w 0x1136000844c825f 0x1122225c0010895 0x41f844498002 0xfce00083f287e3)) (q (w 0x113a1f6c00107d9 0x41f5444f8002 0xdf6000837c87d7 0x2132255c0011129) (w 0x434744af8002 0x12ce0008aa68963 0x21a225ac00115d9 0x443544b78002)))) (q (q (q (w 0x138600086568977 0x2b62272c0010e61 0x444844eb8002 0x13de000860889db) (w 0x4a09bc001026d 0x443a40138002 0x13f60008c0089f3 0x21e2288c0011c21)) (q (w 0x460e45318002 0x14f60008ade8a77 0x3cca29fc0011ec5 0x479d45478002) (w 0x111600084448a9f 0x3fea2aac0010e71 0x47fe45578002 0x10600080408ab3))) (q (q (w 0x2b6a2b8c001203d 0x400745818002 0x162600088c8801f 0x2d62017c001005d) (w 0x446e458d8002 0x6000807a8b1f 0x13b203dc0171b89 0xdbc5c145979fc2)) (q (w 0x8022ccc56d1602 0x11722ceced91cea 0x143c65145a194ce 0x16fe1548c2e8b73) (w 0x143c1578cad0b71 0x13022e1c0dd02d6 0x5641588439194e 0x180e57383f08be3))))) (q (q (q (q (w 0x1fe7a8807f0ef1 0x181e212847b1851 0x3dac24ec49d0b21 0xa7c2e8850f14ea) (w 0x26dc26146098bbe 0x1dea31bc5cd0c6b 0x38ec4a1463d826a 0x18f231fc20b1f12)) (q (w 0x1fc1f686b91112 0x18143e284c302a2 0x182421c8425080e 0x1ea2327c5dd099e) (w 0x18fc3ca853f8a7e 0x174428784c302a2 0x193c1cc85910c6e 0x177421c84cf0c12))) (q (q (w 0x140c31a8ec28c13 0x1a941be46098c12 0x18de0108f1c8c6b 0x2c751864f870e) (w 0x1f02329c49d0452 0x182432bc7d50c22 0x16ac3e046098bae 0x267452c45ab8ade)) (q (w 0x175c3ea86110b56 0x16ae30485c70b52 0x12fa304c20d17d1 0x35822d5c7d10b56) (w 0x184616e8b01000a 0x2b0a31ac6350d81 0xd12332c50d0bba 0x24843bf43458036)))) (q (q (q (w 0x1ed233bc7eb0f5a 0x19e640087871242 0x1f442d585d70cc9 0xc6c10b87a88ccb) (w 0x7ec3ca86770cf2 0x1c004819700b6 0x9dc308821b116a 0xc1402287c500fe)) (q (w 0x411c0ee84a317b6 0x5b4106856d0e6e 0x2b0c2798b65099e 0x16e40b740458bba) (w 0x1f442eb86571f0a 0xc2c0ab84a283f7 0x169c0fd820d0e6e 0x16ac2eb86570ba6))) (q (q (w 0x10ac2c841fb8fa2 0x2d942d383cd099e 0x5440ab80450946 0xac42ee86650b72) (w 0x83439b81fb053e 0x16ac3e885d70cae 0x3e142dc816f098a 0x177c3e885d70cae)) (q (w 0x3e443af40458fa2 0x7ee3e387c30f9a 0x2d4c003808f048d 0x8fc2c8839919a2) (w 0x1244302830711da 0x171c2e6830b0416 0x2b0c3858c29099e 0x175c32b85dd16ca)))))) (q (q (q (q (q (w 0x12f421a84250fa2 0x1f442ef85ab008a 0x85e00c8196808b 0x130c215c1510a7d) (w 0x37a29fc43514ce 0x3742f8853f17f2 0x134c06680450ae6 0x1e5402285730bc2)) (q (w 0x1dec1ed87408a7f 0x1f2c3e186050f8a 0x384297830702a2 0x3742f885c3080e) (w 0x1142b985e109a6 0x3a5a1edc53f053e 0x3d6c59a8b070486 0x54421d452f853e))) (q (q (w 0x145c0c883850986 0x181c23d850309d2 0x14bc217842507b6 0x134c2e180dd0a7e) (w 0xf6e02285730bc2 0x2ae421dc60701bd 0x3e4c06f45179f26 0xd5a06fc3db0416)) (q (w 0x157c064836f1c1a 0x12f411f856d04de 0x5bc2b78f5302a2 0x2f6c53a830b207e) (w 0x17c42e185e1053e 0xd5e212820b01ba 0x3d4a29fc20b1d3d 0xd5c29f81970c12)))) (q (q (q (w 0x170c2f080df085e 0xf6c10580450ae6 0x37e1ed820b1572 0x640fe8d9b1ea5) (w 0x3a7c6fb8ab9032e 0x647c6435799ba 0xd5c1edc1f903fa 0xe7c1ff43579572)) (q (w 0xffe3f587fb0fda 0x11429fc5730bc5 0x16ae5c380df01ba 0xc5c2b6854b0bc5) (w 0xd5c1268b35085e 0x37410589431f26 0x2ba42db45f181be 0x15cc29785d30be2))) (q (q (w 0x374328829f008a 0x336c2f145f182ae 0x15cc06f80dd0be2 0x4c22f8c503008a) (w 0x2e2c27346099eae 0xfcc2038319163e 0x192c4f1891718ee 0x17c403f86090c92)) (q (w 0x1dec1ef86050a06 0xe7c0a8815702b2 0x2e743b544e7808a 0xf7c1ff8e9b0636) (w 0xd1c22443ff873e 0xffc25f838108ca 0x31dc1f984070632 0x19243258947122e))))) (q (q (q (q (w 0x18141cf84e70c12 0x11406f877b01ba 0x1f1a1ffc15102ae 0x3d641ff44e781be) (w 0x5640a883df09ce 0x2cd2273c7c507ff 0x33e22f8c29f1c5e 0x2422e8a631286)) (q (w 0xefc25f81e1000e 0x17542e98503079e 0x3745fc815902a2 0x1cdc25141e1884a) (w 0xf34582445d897e 0x784181845d0947 0x139c21284010be2 0x15cc06f80dd02ae))) (q (q (w 0x128c1df41e1808a 0x15cc06f80730782 0x16aa251c1e1008a 0x924273c16f0606) (w 0xce42818b1f0baa 0x2bbc1fe85c317f2 0x1f14022857301ba 0x10943e245ab87fe)) (q (w 0x128c1ff85ab0be3 0x11741ec8b348b57 0x37425f820b06ae 0x139c2e9435781be) (w 0xd8c18b81bd0b7e 0x2402c8385182a 0x170c1ab852f018e 0x7840ac815115de)))) (q (q (q (w 0x37c0ab8dd70946 0x16ac25f8bf709a2 0x1f14022857301ba 0x31e1ff85f107fe) (w 0x3c2206fc0170e35 0x6f658f8fef0492 0xad20f0c489093d 0xe4c41b43578492)) (q (w 0x73c7588eda87ff 0xa6471685d2839f 0x38f40e7898088bb 0x89479741cf831a) (w 0x128e05e899e893f 0x1be2273c0c51975 0x193409a452f834e 0xa647168ec28b57))) (q (q (w 0x1400480c88be3 0x440cd8d2a8c9b 0x7ac0f480610052 0x222431c81350266) (w 0xed45644011846e 0x2cbc0ec8ab880c3 0x1c4548a3683b3 0x19de2a6830c8ccb)) (q (w 0xbda27fc19d09fd 0x4634882f90022 0x19e634886391fd9 0x3a344c31907e1) (w 0x12c666468b9c36 0x1a3e49684ea8d1b 0x8b22abc2e30aad 0x4fa359c24100da))))))) (q (q (q (q (q (q (w 0x222409746c1829a 0x1ee03d80c88d97 0x1ac635889470891 0x1252366c18d09e1) (w 0x1af422746d5873e 0x1b5e2648b768d7b 0x1bde2818cdb163d 0x1bee1c083191235)) (q (w 0x333237fc1eb0f29 0x1e52386c16f0372 0x17d41bb47119a3e 0xc94643437786aa) (w 0x121c24988f3119e 0x23140b74713897e 0x237a38ac5530b9e 0x1f72389c6570e26))) (q (q (w 0x1c661f2881f0c36 0x195a38dd00702dd 0x91438d47218bb2 0x1c4c21288de8e37) (w 0x7cc2eb845e8e47 0x401c507860088bf 0x117c10885d702da 0x15442b685690a0e)) (q (w 0xc5c19789590a5a 0x1074211884f11e6 0x1c4c391896b078a 0x185c3e0441d8cae) (w 0x1764436445f8fa6 0x121c4798bab1432 0x195c4b583c5097e 0x1f9430b883c8a0f)))) (q (q (q (w 0x12fc2fc85068a5b 0x702283c96b0cae 0x186c3f24713874a 0xe7c45c4723906e) (w 0xe7c40947258fb2 0x1794392861b100a 0x2d021f2c3e50cae 0x2cbc59047259abe)) (q (w 0x2e12395cd6f062e 0x2ae42b785510a1a 0x195a396ce910ada 0x1764308471b8e36) (w 0x140c2b385c90c02 0x15a2398c72d0a1a 0x107438d87310e2a 0x1c562838df30cae))) (q (q (w 0x1c5438dcdfb097d 0x175238ac6570a0e 0x12fc46f47358ace 0x2e042ec836306da) (w 0x1cd46b78b2f1602 0x107432b872d0e2a 0xd045a047158a0e 0x1c6425f84930b9e)) (q (w 0x23cc2fa86570bb2 0x195c38a8719097e 0x1af459c45078a0e 0x18743f246bd81e6) (w 0x176c28347159042 0x10d438c45078cae 0x185c3f04735878a 0x176c32b47379066))))) (q (q (q (q (w 0x195c39a8bc50e73 0x7cc7f847358a0e 0xf5476189c70bae 0x2cbc0ec8551062e) (w 0xe14396850317b2 0x1cd422f87391602 0x1cee32b841d0a0e 0x1cfe3e7861b0f81)) (q (w 0x2d9c396473b8e76 0x141c20e86570aa2 0x2cec5c147458e72 0x252400f8f7e8e9f) (w 0x101c67083191ace 0xf14390874e8ea7 0x1ce439a841d0cae 0x400c0ad474f8e76))) (q (q (w 0x1f141a3839f0ea6 0x1ce439682050412 0x195c3a785070e76 0x1674670475b883a) (w 0x5bc16a815b11ee 0x17344f886010eb6 0x81410481e30b8e 0x11439687450ad2)) (q (w 0x2e0421c873906f2 0x1c8439a870b083a 0x29641b786571932 0x1f3c39d874f0a0e) (w 0x2a2cec7c10c36 0x1af43d98aa11b22 0x8fc3a9876911a6 0x5bc1cf860105aa)))) (q (q (q (w 0x82438a85c70b9a 0x10f42eb8569040a 0xd8c18a836f0e8a 0x1c2c3908b810e5a) (w 0x167438c8fe711c6 0x195c3e0861d0e9e 0x1ce439a8507083a 0x14b216ac73b068e)) (q (w 0x186c409441d8bae 0x402c39f452d8fb6 0x117c16a850714b2 0x201216ac8df0cae) (w 0x1f62283c7d90c36 0xc7c614459d92be 0xc7e5a08beb1ace 0x1fba35ec6c31bfd))) (q (q (w 0x187616a87d70c3a 0x2e345e685370d6d 0x1c5235bc4c90636 0x175c32b47158bae) (w 0x382c6fe8de48e43 0x25ac32b8503061a 0x119422447358e32 0x237c52c845e8e73)) (q (w 0x1ade35b87cc8e77 0x9fc046826f0f61 0x1a4457382f107e2 0x132426c86df0dba) (w 0x1adc40887db0e92 0x8fc15d86050636 0x1f2c0b782d50f86 0x171c2e68601200e)))))) (q (q (q (q (q (w 0x15b42b484f30352 0x1cec07084930aa2 0x17642ed87c509a6 0x1f4422f84250872) (w 0x237c20382d50cae 0x20b430b87de85e3 0x195c2eb82f08d6f 0x186c41442f18e7e)) (q (w 0x186c3fa473b8fbe 0x12fa39fc2d50fae 0x1d3e38c874585e2 0x20c41a586350891) (w 0x1c8439183e50bb2 0x1d3c243852d08ca 0x1c64520861b0cae 0xc6c636873a87cb))) (q (q (w 0xf1417883e50632 0x1c6432b874f11e6 0xd40cc43e58a0e 0x23cc243848f07ca) (w 0x195c1e287190e9e 0xdf20ccc2f105aa 0x38dc2e743c58d4e 0x1cd460d43e5963e)) (q (w 0x2eac25f8afd0a06 0x195c1f285f30bea 0x117c17883fd05aa 0x1f1426984010186) (w 0x66417886570bb2 0xf961cf85730732 0x117e32b80450e29 0xf9422f841d0cad)))) (q (q (q (w 0x300c1d943e58332 0x1076178865712d6 0x117e32b82f10e35 0x10760cc83e5083a) (w 0xf9420e85db11c5 0x38141dc43e58cae 0x10762fc84be8773 0x195c1788e2711bd)) (q (w 0x237c4aa82f10b9e 0x195c17881990a0f 0x13cc36b859c8a5b 0x2eac2b486b71752) (w 0x123c2fc88f31432 0x1cdc17883e508ca 0x14b42ed83b30bb2 0x66432b85d70fa2))) (q (q (w 0xbc446f84bf11be 0x14b63a2896a87cb 0x119445c85d908f1 0xf944a885e50c0a) (w 0x12fc32b896b0972 0x25ac17884c502aa 0x3cc050873688f3 0x119424383b30bb2)) (q (w 0x11e430b87730a5a 0xf944a8860502aa 0x195c178896b098a 0xf9424b815a8767) (w 0x195c178896b098a 0xbc44b584bf0766 0xf962818b1a8767 0x258458a8c0f09a5))))) (q (q (q (q (w 0x141c1d944798a1e 0x66632b82f10332 0xb541bd845f0c39 0x5ba0ccc1990e7e) (w 0x16bc23c82d583b2 0x17cc2e742f1963e 0x143c7a7437b8ad2 0x143c0b743b386f6)) (q (w 0xf345d3445f86f6 0x16b42e98601056a 0x2e041aa88a5062e 0xad60268887070a) (w 0x664283c2770b19 0x16b41bb83168a5b 0xddc29685d286ef 0x15b4102879303ae))) (q (q (w 0x14341d9845f0016 0xc644bd41d786f6 0x132427286d909b2 0x75c3f087df0fca) (w 0x6640058793056a 0xdec287850d09e6 0x401c2eb85d9040a 0x75e1d9856d08be)) (q (w 0x38fc4548c3f0e61 0x15b456a85d70bb6 0x1f2c2a787a8856b 0x14b63ca819906ef) (w 0x8141bd81d7056a 0xecc2b6845f200e 0x15b4102852c83af 0x39215ac3b308be)))) (q (q (q (w 0x81480385db0e62 0xad4116856d10b6 0x117c2eb81d7000e 0x112a0ebc37b0766) (w 0x16343e042b5873e 0x9dc351837b8332 0x75c2d785d30532 0x1f4463f87c683af)) (q (w 0x117e1cf83f28767 0x1f1a0ebc2f103ad 0x2fc5f042f18c12 0x75c3e1452d800e) (w 0x16b615d83f48b3b 0x17b22f9cae707e5 0x4427046178d1e 0x13b449781328c37))) (q (q (w 0x18d66a184ea8c3b 0x26940c18e3d00b5 0x14ee079853a8caf 0xbe235bcb7109c1) (w 0x13da17cc2ed0332 0x124426145238a46 0x11ac1f74491918e 0x1c561228ec88daf)) (q (w 0x175238cc2a92019 0x13da1abc5cf06ae 0x183430b471b9422 0x85c0fc46178a72) (w 0x53c478421783fa 0x8ce119862a8e43 0x1402248c1550921 0xd2c291462b84a6)))))))) (q (q (q (q (q (q (w 0x19be33784e08a47 0x250a391c94d0f1d 0x2eac47942a7854e 0x1cd61b683808e63) (w 0x130a39bc1a72021 0x180c276473b9f36 0x1c1e5bd87068c07 0xe141c3833f0e15)) (q (w 0x125c7d282128e7f 0x2a340cc47458986 0x2c1421285a08e9f 0xb6e21a82da8b43) (w 0x13aa3a9cd511301 0x1ac23adc1991b26 0x1492358cc79073e 0xa043e0471b8e36))) (q (q (w 0x5c4337475d8fa6 0x14ee470853a8ec3 0x39423b1c60d09d9 0x3b640028887114a) (w 0x1caa3b2c0570532 0xba43bd472b8a96 0x123613f848c8ecf 0x1da621283c30191)) (q (w 0xd8a22fc31b08bd 0x1f023b5c4870926 0x664276876d85c6 0x1dc6432881e8edf) (w 0x174a1dfc3cf077d 0x3f9417b4777884a 0xefc2e9477f8fc6 0x1da42e943bf98ce)))) (q (q (q (w 0x1e3670487848ed3 0xc2a3cbc3f90675 0x3bbc4b34799829a 0x2cd406d815c8f37) (w 0x1e7602087c882bb 0x1f223cfc6150fa5 0x1e963e987a38c2a 0x30223d3c2992011)) (q (w 0xa6411385a9093a 0x12762e3849c8f57 0x36ca3d7c2a51185 0x6346d180051aa2) (w 0x1eee04e83f08f67 0x1dea3ebcb790609 0x5446a047d993f6 0x1f0410581248fbb))) (q (q (w 0x74005412585c2 0x23340a1803d0fbf 0xc2092c057024a 0x23340858ec10596) (w 0x27c41ac83530fba 0x80c0928201007e 0x82c3e78057126a 0x50a018c2e10f82)) (q (w 0x49602b88cd00de 0xc43eeca891a81 0x1f0410587cf00ae 0x15c3ee403185c2) (w 0xb843e0820b0f9e 0xd6c3ef8cd68fbb 0x3da444d47df86b2 0xb843e0820b00ae))))) (q (q (q (q (w 0x52476881428fcb 0x116401e810b0016 0x1f0401887dd0fca 0x2a018c05705c2) (w 0x7f401f81ff1f02 0x15ba22cc0570062 0xe1c3e787dd9cea 0x116454487c9072e)) (q (w 0x15c3ec803103fe 0xb843e082510ef6 0x2c8a018cd830f86 0x2f1c780445998ea) (w 0x22dc3e447d9853e 0x1f66302800f0fb2 0x4044768111195d 0x30f4185800b1932))) (q (q (w 0x1f6405f81390f92 0x1814007829f178e 0x2c0268f688fb3 0x2fc05c87c30f92) (w 0x28943e447e58fb2 0x181402087d90fca 0x1dec3ca87a90eda 0x2ec3e247d98062)) (q (w 0xc601887a88fcb 0xcfe6eb833f097d 0x33840618b4b0d2e 0x26cc6b347eb8886) (w 0x335c03a84bf031a 0x151402b810b16c2 0x110c3f58941110e 0x27ec670810f0bca)))) (q (q (q (w 0xb3c3e345458a32 0x15c4a0888719ae 0x1a5c404833e859f 0x151416780c31696) (w 0x338408785e50a32 0x20444048b4a867f 0x39cc3e34545859e 0x11322a2c0570a8a)) (q (w 0x1fac4a080ed022e 0x1f04161810f0bca 0xcfc2a289fb068e 0xcfe1ce8b4a822f) (w 0x2f8c49580750015 0x26cc756444d9282 0x2504005810700ea 0xc23f5c0571696))) (q (q (w 0x45e3ec877b022e 0x30c4c08d67097d 0x1467082cf074a 0x1f643bd80570062) (w 0x2d2c16747ed88ca 0x1f643bd80310fda 0xb3c28c8544859f 0x1dec018811708ee)) (q (w 0x221c5a541178fb2 0x1dec02b8f69116e 0x15c6b4875e859f 0x1fb60a5875e8a8b) (w 0x45c3bd8b4b0a8a 0x15163ec8031059e 0x45c2a287ed0285 0xc4167877b00ae)))))) (w 0x1178fb2 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,9150620989088540393569),(1,220453289410566),(7,136352395354240),(8,15975456864323064160287),(9,103375185313602399407587406),(10,968374535937318975),(17,32340684347767820887728146),(18,932333094467477639),(23,74961887142613322904313953),(24,100060793135134),(26,1094496220117393614),(32,869295341987176495),(33,9334975834338937225364),(34,1121528813466951794),(35,1089998118584770729),(36,1094493471136538771),(46,9187573055923462799541),(48,8523382168583599734931),(50,4206091864025759563782),(61,529893651627516251548184404114),(63,963870386419859479),(64,118209916428351),(69,5030639288877022623496438497558675),(71,68009678281171655678148742),(72,123709756604576),(73,8855306451275012636719),(75,1085468127255666827),(76,1013430876934512799),(80,32342160285471893941903386),(82,9335142502163994271890),(86,118211795427475),(99,9187564039925564448897),(102,9187564043226314096814),(104,1121528811319795872),(106,74962330121229603585056975),(107,136354475982937),(108,70372905181206),(110,139104932995265),(111,1089990971020664967),(112,75264524642109967430238414),(114,8486331036855090684078),(116,9187451432340479484054),(117,869290946692645017),(120,73148498539319109830754438),(126,1106930760056754487302),(129,986388935453491335),(130,1089995919091949766),(134,623996740321910729909820686488),(136,75264524470952838343073969),(139,8301967147016875663390),(140,76170628652458287556034715),(141,972895730904850567),(142,1013428676367556761),(143,465519862336850895076083253388),(145,4543804502870635771214118203359380),(146,932341340871843987),(148,83567246254135),(150,19647332235249630121771030),(151,157232243359766),(152,1288063580369010710),(153,157234323775514),(154,157234323775510),(155,576494839244472342),(174,5050924173755404367015955112624279),(175,120408805597319),(179,222104838832168),(186,139104396050625),(190,4722830387719816208426),(192,284758551638698843234070356047),(199,968370137823658119),(204,1572993),(207,129206509101195),(209,869298093518282912),(214,9334921796641973665952),(217,32340684347767820887670790),(218,1697298636805591089158),(222,76171514204273961841918163),(225,16644489281),(227,2250736989464842010634),(229,940873120095325174620853338196),(230,16643530807),(231,5050919226832352497047466555850891),(235,9335174030109896728768),(236,136905372786861),(237,66498447071048940483936394),(239,1139543208956919976),(240,8929264586899236511901),(242,1121528812863414441),(246,132506654875817),(250,113810192195719),(251,71335294362919492103053487),(253,70730204155699235404627999),(265,138555110064257),(266,131956831207503),(267,8486322025807343861928),(268,1139547610493460696),(273,1441222253865263145),(280,8301759999029558042655),(281,4206132396423546994706),(282,1094492919300546707),(284,7707632599821051413454918989324364),(285,869290946961080477),(291,9298140884740269031486),(301,93696215596104448922165270),(306,106113677893728),(309,869291496649851040),(322,123709555220633),(325,103915929821352),(329,1121514516997619865),(334,990912324880195659),(336,12416393279),(339,8892199941622327533721),(345,1121523315305160857),(346,12765664863547799822362),(348,32342160285471893807669274),(359,8301967184407318355998),(362,1121528813870022824),(363,139100905865373),(365,1121523315909451977),(366,579425459774628592790361669766),(375,116010826260627),(376,10552519480646698262550),(378,309519165923766794971609792538),(380,175926223028280),(382,76170628539853451317051553),(390,1121528814205984944),(391,299615947471990261408126828562),(399,75264266383184937822576844),(401,127008090284239),(406,8855491084563197567006),(410,16107962447),(414,69521315270132644193656966),(415,8670902060383414247575),(418,1044953874295808135),(420,3357685767219580125190),(423,477427745224744987),(427,75264192533143952200892568),(431,85770296336475),(441,136904298733725),(442,576514084792107070),(443,126456052056111),(445,12885409848),(446,183623744045126),(462,129206509232267),(465,132504104575136),(466,13892935819),(468,12470512453119216607250),(469,114852565058373786924490781),(473,73148055281480201874751510),(476,599232500292505204447992463560),(479,9187568539678109270162),(481,1121530462734844057),(482,235850546364486),(484,8855486620551492485288),(493,8892366571509669814442),(494,1085468127255675049),(496,18740416487081879984619542),(497,623997044361407791257462694068),(498,75264524642109967228846280),(499,1139534415615697111),(500,1540279456911474758),(501,12617969311018801217558),(502,1540279456911474710),(503,1585337444088905816),(504,1540279456911376406),(505,1540278906820018198),(506,70373106761788),(511,133057014022223),(517,1824024375511933004),(526,139104127557848),(533,69521536531969141290237999),(536,123709622419609),(537,136903761952921),(541,9187514500331408580808),(544,123709487841433),(546,38689205305893832251138073),(548,1558296054712647754),(549,1558296054712647706),(550,599232802117983099351517544586),(551,1558295504352788506),(552,1013431426622947485),(553,8120705079),(554,1013397337870090382),(556,71032878368520252790259847),(558,1121515066753458342),(559,103367400792108542871592982),(560,138554573062273),(566,2287648496958237302806),(572,9335174030110903435433),(573,9187491979034602627275),(575,114852675792889122365546525),(576,8634125661978016186537),(578,576496490189676566),(581,963870386017198219),(582,576496490122567705),(584,15100780697),(586,4722780864068645797914),(588,139103053611165),(589,114852675792886373922201692),(590,5050921700596626533153960816468146),(591,968375087236817043),(592,129207314800838),(593,972895731307700371),(594,316947410253454002462005059606),(595,69823804979453883109982342),(596,824246153319137418),(597,25841073643542),(598,13208620921142909927527),(599,68723839320093),(600,3579082729848245305404),(601,4612231017210124419128),(602,4722645736836559159318),(603,27717009470),(605,4722911482202137542712),(624,28992077886),(626,28186771518),(627,972895730905047175),(629,27918336062),(630,28723642430),(631,330794342172799683370721218246018749218966),(635,28455206974),(636,38689869460746876463071270),(638,4722888963654916128830),(639,4427691511730084937772),(640,891425031574052344718489354278),(642,75264672256576809529155758),(643,101713416036414),(648,53330676473881),(651,9187564039927309656240),(653,8634008572235994972295),(657,38689611206323248063561770),(662,1089971726278975623),(663,1089971727017304233),(664,4464634545523806371902),(669,37782289539703984942719001),(670,4722929496601989447742),(671,138554170359923),(673,4612194985114302054440),(675,4612231017210392854588),(679,70375656841263),(682,252231819058208793),(683,62126769537071),(684,279249018239049754),(686,119310837670039),(696,38690090848697359949873208),(699,1089971726882881671),(701,1089987120582672534),(704,4722929486155286560797),(707,16443400371),(708,316950433453550340663233151036),(710,70373106761784),(711,38689205310399632647012426),(715,576510784243490845),(716,596757829582484924594896044208),(717,1058472921126330575),(718,9335174030109896605774),(720,9187514500331140137160),(721,921139219441970303187357696050),(722,1139547611231748280),(725,279249018239049750),(726,103912439291966),(730,1121529913448792243),(732,1121528812863496361),(735,1121515068766822581),(737,1121529364297031849),(755,7627097173532180577970737516093496),(760,9187564043223428407462),(761,1932092074401251350),(766,73148646198859336564539471),(769,4722762847470307754006),(771,9187514500331408662735),(772,10552240221735673389078),(776,70730646945145091893354696),(779,4612208498113751007292),(781,576496490592460831),(782,70372905181210),(783,122106267599560895718228032),(784,1751930493697449994),(785,120410415939723),(786,216055242899462),(787,133606837706953),(788,213308745809960),(789,59822521210098784730594229708680224808),(790,222652312666118),(791,224851335921670),(792,224853617901608),(793,309521584107447415906389950520),(794,4722888963653842223154),(795,109413756493959),(796,3547439),(797,16107962574),(798,157240766480406),(799,8892199939423170060456),(800,1121529912375025817),(801,3416349),(802,3547421),(803,3383583),(806,963857191877664907),(807,932346290217533575),(808,9298244486774964691100),(809,4949509650462452844294346965966986),(810,220455571390504),(811,510089633608674139846841974918),(812,3187015),(813,788217906391629963),(814,599232500292500697545736077446),(815,1918668573440794230794),(816,123709555220637),(817,27179778124),(818,69521167655635012883234963),(821,2072666),(823,70372905312294),(824,3186995),(825,26038927436),(826,119857237434461),(827,9187564045425672847533),(828,130872972157224903070171183),(829,3449143),(830,1058466322848465038),(832,3547447),(834,136355079839911),(836,1540340479873966102),(837,1044953873759264896),(838,8892118868581959327883),(839,25569525822),(840,3547457),(841,1288077325875011610),(842,378344151349018630),(843,7896138818633998917771),(844,27381104716),(845,563003285842886718),(847,477427745224744970),(849,12886392895),(850,3481935),(851,3514703),(852,1121530461929537689),(854,72542670448849852262834336),(855,3383639),(856,34760011924706101771714630),(857,16241811605),(859,576496490592567352),(861,1139543212782264497),(862,15827788350986566361114),(864,869282149592932502),(865,3514715),(867,27808651527896491276943423),(869,238046348001302),(870,1040455772025577647),(871,3514721),(872,15100805209),(874,38689869393186286123597850),(875,12987084357369814802520),(876,3449191),(877,3416427),(881,3383659),(882,1103514963975757970),(884,32342381650910976496230442),(887,9150598488137263218840),(888,7261399777570449922909246547361830),(889,76171477306278366437531848),(891,9187577559523358728417),(892,1089972277175771305),(893,62569364046027438575312921),(894,8523206506205483950226),(895,166037933244454),(896,1616856045618741298),(897,3449203),(899,1670905834861199416),(901,121510599155912),(902,8892389088408227872910),(904,968387731553083438),(905,128656753393835),(906,136904768463029),(907,8929206034605582499975),(908,1121529913448865973),(909,4722848421910810181674),(910,15100805213),(912,139103321710745),(913,1135043456143466526),(914,626468390562259068386314674380),(915,869295894897729693),(917,75264524660117768534352077),(918,76473745654661373983580336),(919,111225787599528249595953192),(920,9335137998564702789831),(921,38689574245281106435366974),(922,121509928083654),(923,101716906614955),(924,1558366973212639306),(925,1085491219818479776),(927,121510599188622),(930,1080987616365748353),(931,614088989948012807706387939480),(934,120410416210059),(935,101166680899713),(937,8523413676186657964167),(941,27918860446),(942,136352327213111),(944,91817811361839),(945,235303877877822),(946,616564567979546548695912013983),(947,10603716663),(948,616567892340979451651708567686),(949,9335106467319728660618),(950,12885418031),(951,28724166703),(952,8855446079355061403737),(954,7932924206644854997131),(955,1121530462735098040),(959,792357796324581029852983722046),(966,9298167939323516395550),(969,12886327359),(971,8486479664990051819654),(972,869295894964723865),(973,9150670551227248779393),(974,1008912431685042223),(975,16644055137),(976,36573880323514957748928556),(977,15033442425),(978,16644833409),(979,9187573055923462529205),(981,9187573047676252905653),(983,1121523865665069209),(985,69823804974949733793915053),(989,12617969311017995788313),(1003,1121502422705242284),(1004,95662746624030),(1006,1085476923818508455),(1007,66196326490274404827807886),(1010,87421309050966),(1013,4746653362241225615735503111372863),(1028,120410416078987),(1030,68010047247588222999707800),(1038,7121253956603356496011),(1059,2941231),(1066,3449209),(1069,118761685901447),(1071,34759975017706604036612121),(1072,1117025214175748299),(1075,1080994214576505000),(1078,74962293200719308108980422),(1081,7933032297433958334598),(1086,13893189703),(1087,127008023109834),(1088,9150666051479267770566),(1089,113813078196363),(1090,954876934080757899),(1091,13892804747),(1092,3547423),(1093,11142297325370740170794),(1094,131956025860186),(1095,113812742398087),(1099,13892698183),(1101,1966304),(1102,12214345791),(1103,73148498413213370851410054),(1104,106113677910095),(1105,11677474879),(1106,968374535870169230),(1107,11437526296992653131814),(1111,1657391190910009385),(1117,139104396075240),(1118,123709823656089),(1119,1139534415481282713),(1120,1044962122311065775),(1123,123708548317337),(1125,968361891486441614),(1126,932341340871843994),(1128,1085473625417785504),(1133,3383643),(1140,87421711769734),(1142,9298028309044847181980),(1143,136353804386393),(1144,139103321718937),(1145,139103322218696),(1149,614085967264501865862002835606),(1150,139103322202272),(1151,27180015700),(1153,67705712620638843091812430),(1155,968387731083485319),(1158,120407194820742),(1163,3449175),(1166,309521584070549423609587621913),(1167,623996742093032377854448730280),(1172,1139516820342284448),(1173,1040432131183337622),(1174,3416445),(1175,3514655),(1176,1121530462063755417),(1178,106114953126063),(1179,932341891634380959),(1180,720663362091032723),(1181,9298244509316563935374),(1183,788217356300238987),(1184,932341340804694166),(1185,1085473625686343855),(1186,986406526632845459),(1189,34760011924706101771681818),(1193,139103322177736),(1195,9335174030110500782264),(1196,127008023109774),(1202,139103322169504),(1203,138555109933185),(1204,139104395829424),(1206,1544791853705740326),(1208,7969961814927749578899),(1210,1121520015226888345),(1213,932353986195079302),(1215,132504104452159),(1216,1040432130981970062),(1217,10603716655),(1218,11678236735),(1223,132502896615590),(1229,1058442130840871051),(1232,856717075553724774155067023386),(1233,16443138194),(1234,869295345141883022),(1235,117657945514073),(1236,132505715417264),(1237,1135030266030686301),(1239,127007485706375),(1241,968374537145278527),(1242,1116994424628682904),(1248,132503567728809),(1249,118211392684167),(1250,968361341596418201),(1251,864792845160399020),(1252,8486484158686758821927),(1256,15827824379233628250134),(1257,118208171532426),(1258,113809588076679),(1260,968391031765778567),(1262,1918659564040838266886),(1267,1052321877630205010848246415430),(1269,132506721984687),(1270,113810661818503),(1276,9298244486775031799964),(1277,113813010899103),(1278,13208332681418425950255),(1280,4543804502870635784723267683778700),(1281,1441218405574565935),(1282,16107815009),(1286,118211393175753),(1287,1117027414004408500),(1288,3481963),(1289,103915594293390),(1290,932341341543014539),(1291,1085473625686335657),(1292,132506990731465),(1293,828762947891486858),(1294,1121528813870399654),(1295,136904298463385),(1298,1013416029702013078),(1300,12215107647),(1303,14020088508102268911676),(1311,1013428127551553686),(1313,8486326530506415587462),(1319,118211594494102),(1321,1117025214578606280),(1322,123709622509772),(1323,968389382498336903),(1324,136904298930380),(1326,1116998273120706712),(1329,121510196502728),(1330,9298280542513307254996),(1331,123709890977992),(1333,7969961801734012715155),(1340,69519986919886462005698694),(1341,136904298913952),(1342,106115020226720),(1346,123709823656095),(1356,1121502422369714342),(1357,119857236664347),(1358,75264635255000071962632344),(1360,828762948898070675),(1365,15101239456),(1366,138554572243041),(1367,4612122917624525439038),(1368,1121520016703504534),(1370,1135037413930541228),(1371,13356005721448725102666),(1372,136905372786864),(1373,1121523862846480534),(1377,1135039612953886941),(1380,1040449725517127830),(1383,1013423729370775712),(1384,8486484121854260568154),(1385,69823399006950930005614726),(1386,1035925232752582790),(1387,1139511873076887718),(1392,113813010768011),(1394,139103321989273),(1395,3514711),(1400,13893189767),(1401,1121530462130856089),(1402,932356183674699911),(1403,1013416031648391321),(1406,8486475169637500305608),(1408,1035945575932575944),(1410,136904298954967),(1411,8486331036855090659496),(1414,824256049930616982),(1418,1121523315976634537),(1419,1040455771153162409),(1420,1121523315976364201),(1422,1040455772629557383),(1423,1121530463808970968),(1424,1058472370632253645),(1425,8671005660219757420744),(1427,828762948696744071),(1428,123709555220639),(1431,136905372827879),(1434,1121530462130938039),(1435,1035948325181448397),(1437,9335169526511208865992),(1438,284757342233196325944452268058),(1440,1053962173465329862),(1442,1842040971433844776),(1444,26297235985448724523532298),(1445,100615985488010),(1451,1072082673193328156632066211850),(1455,127000640020519),(1456,119857237680263),(1457,1094475876803010707),(1460,118209782145162),(1465,227808473537925018619830550550),(1466,106115489857593),(1468,136902151184556),(1471,8486466158039527440518),(1472,8486466158039729242251),(1480,824246703410495623),(1482,8855306451275415355552),(1483,118761684885527),(1485,136903694131257),(1491,972895731106177177),(1492,8929206035155875692742),(1495,1504250109599760391),(1496,130305953980587),(1502,127008761258150),(1503,157236001693727),(1504,1040450275608019079),(1506,9335137988668561154249),(1508,123709823656093),(1510,103367400792108542938767439),(1512,8929264583050610270409),(1513,1135039612953878729),(1517,1121502422705299632),(1519,8560329705972183711912),(1520,1089971726278901906),(1521,1089998115698892935),(1522,136905572950073),(1524,1121528812594921645),(1525,136903762043084),(1526,1121523315976560841),(1529,1121502421899804825),(1530,9298280542513307295960),(1531,76171514204273961841959128),(1532,9298280542513911234761),(1533,132506923630797),(1535,1139547610493149365),(1537,139103322202328),(1538,1121528813937426601),(1539,1612416766616059942),(1544,864788446912536744),(1545,15101263965),(1546,1121520016703463627),(1547,623997044361407791259610415304),(1548,87971601760283),(1551,11806479223652350410805),(1552,129206509478086),(1553,8523224525001234464906),(1554,136904768422005),(1555,1044962122311327951),(1556,1035947225669820618),(1557,972895731307503763),(1559,1121515068766748853),(1560,9187564044322335940742),(1566,1121502422705299616),(1568,1094493471136735379),(1569,1135039612953886923),(1570,9187564043225576104141),(1573,9298280541963685626060),(1575,1053962174002225353),(1576,1008889887535628350),(1578,824256599015235647),(1580,9298280542513239957673),(1586,1044962121035997319),(1587,1089990971155439762),(1595,12618090910408166268950),(1596,12618090910408166268998),(1598,824246703410593939),(1599,34760011924705551143452694),(1608,123159933321309),(1609,1139547609419415733),(1610,134705007132872),(1611,1139547610023698649),(1612,139104932864160),(1613,1085495068377907400),(1614,9335174016364457590952),(1616,1121523865262686420),(1617,1121523865061171369),(1618,1121531013564825817),(1621,1441214007528063023),(1624,824246703410585742),(1625,309521584070553927758970847288),(1626,13624508557),(1630,1013428126947156118),(1634,113813010899083),(1635,1824007878944710662),(1636,123709555277981),(1638,1085463729074946190),(1640,981904030141407378),(1641,8486322025257252274310),(1642,896312544523829383),(1643,1053938531213361290),(1644,1053939081573400742),(1645,9187564045425740357849),(1646,132506923172011),(1647,1013397337870123150),(1648,113812742463647),(1649,1139516820744831129),(1650,106115020071065),(1652,1657391190910009447),(1655,1049465169229701254),(1656,8634116654778761445545),(1657,9150670554528803823816),(1658,188570405298218),(1667,132506990272685),(1670,136904298455193),(1671,1925234),(1676,75264524651099022461124785),(1677,70730646769481062965952646),(1678,113810125013131),(1680,1053938531213467790),(1681,932345738918355079),(1682,1966286),(1686,1121528813870129327),(1687,579422437386256546727319519370),(1688,1040432681274695830),(1689,127007485845639),(1690,6641616088840346386570),(1692,1040455773166624934),(1696,1835121),(1698,986402131471908998),(1700,977399330801049742),(1704,127008760782983),(1706,88521357631567),(1707,68010120858905990025855114),(1714,114852675792886373922201660),(1715,1035947225669755014),(1716,720663362090942603),(1717,85837127803408787347546131),(1719,136905372827849),(1720,1687665),(1721,72544146377539579370864806),(1726,788217906391597191),(1727,788217906391621767),(1728,986376289995923603),(1730,1966159),(1731,12214329375),(1732,1687649),(1733,1135026963334570077),(1735,128648968003659),(1737,12886196287),(1738,9187568539678377894089),(1739,788217355763310730),(1743,64987511270063823201181838),(1745,8523413693231168536710),(1746,824250002012627091),(1747,1094503917571063974),(1748,128655277023401),(1749,995415378779332754),(1750,1835214),(1752,12215238719),(1753,788225053686874250),(1755,75264524642109965081100456),(1758,1835087),(1759,88521357598799),(1760,8486321992267675230262),(1761,752189109372567687),(1763,1013397337601654926),(1765,1139543209292456105),(1767,139099966382192),(1768,69520060742900351029821599),(1771,1135028616763613340),(1773,1121502421899878560),(1779,132503232192687),(1780,1062978720112394410),(1781,9187577558973266985127),(1786,113260301656094),(1787,136905372336297),(1788,132506721837225),(1791,12765628834750780792858),(1792,7637780809464317075622),(1795,131957033476281),(1797,1121523315976298665),(1801,7969714099905612644415),(1802,136349643120727),(1803,118761685573767),(1807,7896134288640320413774),(1808,5829855740962542395422),(1810,599232500181779688614419398806),(1811,139104664428760),(1812,9298280542513307328728),(1813,1058466322848276639),(1817,8302021236950171861131),(1820,1139516820946280621),(1821,1085471426126151848),(1822,96768768655499),(1823,1089972277175812262),(1824,9298244484575740166300),(1827,106115557032093),(1828,123708749643929),(1829,1085473625149415592),(1830,132504104632497),(1831,74962256293718159898493070),(1832,8597218683924583137414),(1833,8634058125027780444298),(1834,1121520015226929305),(1835,1121502422503882920),(1837,123709756276893),(1838,123709488201888),(1839,1008925627905581208),(1842,1080994218401956011),(1851,1139516820879220912),(1852,9334921796642242134184),(1854,1067481766359851174),(1856,1085496714625147046),(1859,9187577550725185020087),(1860,623992812493741742514926829724),(1864,139104396075184),(1865,1085491220020011184),(1866,569517405434962017292318195775),(1867,73148498417721920294600872),(1871,1085496164869333158),(1872,123709756735691),(1873,101167351849095),(1875,824246703410618515),(1876,75264635363083714307678375),(1877,1094475325906346131),(1878,38884584370724171464149310769110007942),(1879,75264635363083714307678358),(1881,9150666051479267508390),(1884,6789226072426199376019),(1887,824246703410593945),(1889,1121530463808970936),(1890,6789226074074862731402),(1891,824246153117843594),(1893,34759975017706604842237978),(1894,932341339932188806),(1895,113811198722191),(1896,113811198763143),(1897,9187568552321285021865),(1900,7637780809464249835658),(1904,13355924648408021327914),(1906,10551929466763308425241),(1907,1094498968359288949),(1908,9298023757610624966720),(1911,139104395591853),(1914,1085473625417834557),(1915,1058442681200779430),(1918,37783211917454912755327005),(1919,8929273571555952459945),(1922,114856254618869258408329276),(1923,74962256293718160435437736),(1928,1121502422705234089),(1935,65591568229887283272237190),(1936,10403111055),(1937,1085495066498539680),(1938,103367622207080622914215958),(1939,139101174472872),(1941,75263934283211826116313222),(1942,1085495065290563751),(1943,968375087236792467),(1944,1040432681274720431),(1948,968380033428299918),(1951,1013416030842986649),(1952,8523364137141049614495),(1953,136901614297260),(1958,828762948898177171),(1959,1139543212782157992),(1963,85768014127131),(1964,117658348617751),(1965,9187564043225643098295),(1967,576504186167091222),(1968,1139516820879220896),(1971,123708548309145),(1972,1013416029702013070),(1973,1094475326778867880),(1974,828762947891437703),(1975,828762948831068275),(1978,1914089222441812010),(1979,932341891634380939),(1981,132506923163821),(1986,1121529912375124149),(1988,1085473625216540847),(1989,73148498521304711321272466),(1993,136905372541104),(1994,1855549571292708889),(1996,139104395960496),(2000,136904298823840),(2001,136904298946720),(2002,136904298463389),(2004,927837190884548746),(2005,1085495068377850032),(2007,9187582054325886066848),(2008,1040432681274704047),(2010,626472924366146514227314466984),(2011,103916131229862),(2015,7969822200590522040467),(2018,108202661326189092844003375),(2019,1121528813870096557),(2020,932341341542989959),(2021,1121528813870055541),(2022,1135020366264803421),(2023,9187564022332707471528),(2025,8892375584756506886304),(2028,75264635291046463315312792),(2029,225331384385924658203321360402),(2031,70126220951324129169359015),(2033,136905372827817),(2036,1837521980254511180),(2039,1121528813870317752),(2041,4612122918722896109608),(2042,119857371897991),(2047,1121498023584923801),(2053,1139547611097522381),(2056,98967926169768),(2057,108203104088588605979025455),(2059,1288149350664880159),(2061,1139543209829400749),(2062,139104395731117),(2064,981870491076804751),(2065,1035937327380496551),(2066,136349643186265),(2067,1139547609419407541),(2069,1288149350799867966),(2076,1085473625350676640),(2077,69520355917831526730317998),(2078,1053962173868007622),(2079,1089975026022015142),(2082,69521167673662056447795350),(2083,130304208887976),(2084,1085473625417875624),(2086,9335133471322756522158)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2399940 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25040c5810316c1 0x40e02b81430296 0x113408185d90fd5 0x250444387d50bae) (w 0x11c0e78eb28207 0x25b479241cf831a 0x29642ea444d89ea 0x5c4133844d0fa6)) (q (w 0xd541008e510f8e 0xe14264803f06b6 0x2343e781cf0f96 0x1d0402b8b4b017e) (w 0x1f3406187c50162 0x73e19f84d30fa2 0xc645e28c130765 0x33844048697068e))) (q (q (w 0x1f142eb81cf13f6 0x2d2c061808d0faa 0xc416781170206 0xe1a081c7d90ef6) (w 0x42ea81179ace 0x8044c08e5104ce 0x30c05f8605007e 0x1f244fd80571696)) (q (w 0x40c3ec877b0062 0xa844438ed8839f 0x17745f042cf9282 0x2c0c58cd7089b) (w 0xb3c0b1810101fe 0x73c02b81431282 0x40c3ec877b0062 0x2aec69887648207)))) (q (q (q (w 0xb3e08b868a839f 0x3b6400280570eca 0x26022a2c00f053e 0x73c0618545074a) (w 0x3c14f8ed9103a 0xc43028103134a 0x1f0c3ec877b00ae 0x40e36587288063)) (q (w 0x73e06d8f1f070d 0x1a2c60b8d951ca1 0x740c681f3039e 0x2a6400746cb801e) (w 0xc40958d930c0a 0x1f247688f2a8fb3 0x1c449a845d072e 0x25fc3e787d91c02))) (q (q (w 0x3c14f89850f86 0xc40958d930c0a 0x16bc3ef86ca8fb3 0x7cc61e85b10b52) (w 0xa7c754824d17b6 0x18146c9800f12fe 0x359c34547df930a 0xe1c3ef80bd1ca2)) (q (w 0x7cc0c6801d070a 0xa7c754824d17b6 0x18146c9800f12fe 0xfe46b347df930a) (w 0x3cc08185ea8fd7 0x1f343e386750a72 0xf8c3af85dd0bbe 0x5bc71c87270faa))))) (q (q (q (q (w 0x60c75485930fbe 0x3c14f87d9031a 0x1f0c4bf87cf011a 0x4ac3028d93130a) (w 0xc417487a90062 0x17ae6c380308207 0x160c0b78e3907c5 0x9cc13782430306)) (q (w 0x3c14f8eaf1a62 0x40c2f589850b07 0xc40958d9312fe 0x40e06c80318c0a) (w 0x17ae0b7818319b1 0x1c7c3c88d650f11 0x164c3e784b701b2 0x7440fc89371d52))) (q (q (w 0x177c26787ab0bd6 0x3ec404685dd0bae 0x3c14f83050576 0x17dc12683e28e4f) (w 0xc14393903f1d52 0x1c9e007829f1f62 0xb3a2a2c0c30a89 0x35141e442cf9ca2)) (q (w 0x3cbc0e7868b0d96 0x16c461e8545059e 0x3aa40f983e3049a 0xa7c00e8269031a) (w 0x2a0e7c207001e 0x8041c3801f074a 0xb3c00b8ecc859f 0x3c0e78a9900e2)))) (q (q (q (w 0x7c02b80c8839f 0x144c2788d39059e 0x11745ff80db0686 0x40fc71f8071187a) (w 0x134c007829f1532 0x16bc49a43e38bb2 0xa7c0e783e31d52 0x24d20e7c207001e)) (q (w 0x3dac54c8ea90b52 0x1c9c1038203039e 0xa7c01885830f86 0x138c1c341cf801e) (w 0x3c14f85d107c7 0x180c255878089e3 0xc64193843d02a2 0x36c1ea838712b2))) (q (q (w 0xc9e0468795080e 0xc9c1f1c3e30d15 0x5bc0ea8c3d09e2 0x3c14f80e50342) (w 0x1e122a2c26902e2 0xc9c27845838956 0xa7c1f1830b02e2 0xb7a193c545001e)) (q (w 0x5a42fb826584ca 0xc141938b071bd6 0x3c14f85450616 0xc9e13487950082) (w 0x654007850509e1 0xc9e00e832702d6 0x17dc185816904c9 0x40ec56a8b071bd6)))))) (q (q (q (q (q (w 0x743ca8041053e 0x21fc326426584d2 0x16401c858312ea 0xa7c0c48b95027a) (w 0xf8e00e8171011a 0x40ec6f5824d04c9 0x1e54020829f07c6 0x996007832704d2)) (q (w 0x268c3b48ea313a9 0xa7c3ce8151064f 0x9940078a9900e2 0xa7c19343e38f2a) (w 0x3c12193c071001e 0x164c3ce87d50d1e 0x40fc0d485d10b4a 0x30f41858b950576))) (q (q (w 0x3c14f826507c6 0x3d6425542658f2a 0x19bc3ca43e38ef6 0xa7c132827302e2) (w 0x1ab41854265801e 0x14163b0827289e3 0xc40e782650f85 0xf5c0348086839f)) (q (w 0x16bc1668c93049e 0xc142fb8dea810f 0x2b5c14d81a10312 0x3caa0c4c29b02d6) (w 0xbf4182424f82a2 0x5ac0c181a109e2 0x16d2132c29b02d2 0x55c16f8bdb0352)))) (q (q (q (w 0x2a640b58e3f02d2 0x6240e7846104ca 0x1d1447642658536 0x73c0c4846104ca) (w 0x1f4a0c4c29b02d6 0x624132c7cf0c26 0x158c26d4189839e 0x130c1f3874685fb)) (q (w 0x131447885d90bb6 0xf9e13281ce87af 0x34e402b81f100f5 0x36c7a68513059e) (w 0x324c7578ea90686 0x3d842d78bff1cee 0x175c269829f209a 0x1c2c1c0407b8bb2))) (q (q (w 0x1f220f8c5c70c02 0x7c459a85f5097e 0xa7c8268e3f09c6 0x17642eb84d317da) (w 0x25d40a883e283e3 0x219c0f88c270f92 0x5c40b782d117b6 0x175c71f8e9709a6)) (q (w 0x2e5482687950bb2 0xf9c0c487c3053e 0x7c60e787cf0c32 0xd0c2ae84d31ae5) (w 0x324c7578ea90bae 0x38e40b785af17fe 0x1ec71f42cf853e 0x1ee2eb829f031a))))) (q (q (q (q (w 0xb3c03d8fb502dd 0x6240f885d91c72 0x18343ea83e7053e 0xe1a03dc1cf0f9e) (w 0x626296813d0f2e 0x73e3ea860f0f91 0x1ec7db8c3d018e 0x7c603d829f2092)) (q (w 0xb3e3ea860b0fa5 0xf8e14a8fb7060d 0xc2a0f8c1f1059d 0x3a1f1c3e31c96) (w 0x3643c243e79f9e 0xf9c1138189064e 0x2cd42e8850d07c6 0x1c404689a31d86))) (q (q (w 0x10414f8a9904e6 0x1ec01881f1001e 0x90c7618f8a8083 0xa7c1348225044e) (w 0x3241fc897a8313 0x67c49d843c83e3 0x2c0f8813d0186 0x310a06dc0db049e)) (q (w 0x2e402c83850a52 0x16c459780db0012 0x346400e8f5b1d86 0xa7c0c4826f01ca) (w 0x9347618b0681b7 0xa7c06d8bdb047e 0x30f4088830a81b7 0x36e14f8fcf01b6)))) (q (q (q (w 0x36c072c2cf001d 0x10603d87950082 0x36e0ca9023111d 0x37dc0c4c967001d) (w 0x1944107903902ae 0x5d2020c07b0082 0x3a127c16b1dfe 0x1043e480dd0f3e)) (q (w 0xa540ef432780f6 0xf5a1f1c29b03bf 0xf5e06e83e30606 0x23f42618bc511e5) (w 0x3140f843e3898a 0x90c21f826f093e 0x159c30083d5141e 0x3742eb830102ea))) (q (q (w 0xc062fd856c83e3 0x23cc25f81f1060a 0xf8c0a883d715ca 0xf5e2ed8bc483e3) (w 0x1d243c184130df5 0x217a1f3c8170ffa 0x1d043bd87c511de 0xe601c83e70fa2)) (q (w 0xd1c7ac83b30f89 0xe60058039070a 0xe400480591ca5 0x2d0418c8329064a) (w 0xf5c25f8c0308ca 0xf8c0a881f10622 0x3742ec832715ca 0x1ec01880410bae))))))) (q (q (q (q (q (q (w 0x115c74940398f86 0x15341c0851510da 0x263c2b68685031a 0xa6c0b7829f0ade) (w 0x5bc3cd820b052a 0xa5414f829b001e 0x38e473c40418416 0x9bc3b2815c80b3)) (q (w 0x3e2438a824d0596 0x1047d8830b1286 0x16471d81890416 0x57610580411286) (w 0x3b4c0078e9112cd 0x5ac0b485eb0bba 0x17aa0aec20b02ba 0x82c0b586510a92))) (q (q (w 0x26a41a08e888313 0x15bc2a58e870a2a 0x12742f141f18ada 0x133c48f8517166a) (w 0x5bc7c4824d03e2 0x15b40ee818900b2 0x3ec40ae856f02ae 0x1f0c02089430616)) (q (w 0xe603d80390416 0x9bc0b8808d0955 0x2f4202404184da 0x37e202cc32f076e) (w 0x103c1f7407b8a1e 0x626029814482bb 0x364a0eecbeb03ad 0x3742ce41f192fe)))) (q (q (q (w 0x31e0638198852b 0x4d214bc2971541 0x1c19e429b85d6 0xc9e0db868c8597) (w 0x1b5a194c2e71115 0xe44018433d8c1e 0xf9e363803087af 0xba207c60b08fd)) (q (w 0x2e04580402f8c2a 0x11fe1c9803088af 0xc224ec2eb0ab1 0x1c53c44e3871e) (w 0xba617483e089e3 0x16aa1f0c31119e5 0x15c75642eb85d6 0x145e30785808a27))) (q (q (w 0x16222a2c9832055 0x6643bf454d8c16 0x13be2778ac88ab3 0x21a123c983048d) (w 0x184c2f340878552 0x4617280108abb 0xbda171c2e30cf1 0x1faa172c2ed0332)) (q (w 0x16ec0174563803e 0x15c63098570805f 0x3ed20bec2e702f9 0x2f433242e78532) (w 0x13be19784ee8b03 0x15322c1c2070cad 0x130220dc47d0836 0x1e8c007454d82ae))))) (q (q (q (q (w 0x39dc77785ea8b13 0x162441145ab8416 0xe22c4c0390722 0x361401c45b58722) (w 0x17d62ed80e48bcf 0x16242fbc1510ef5 0x11d423886628c07 0x11d62eb87d088e3)) (q (w 0x1764072460f81ca 0x193630281fa8c2b 0x18041a185b3087d 0x10fe3268465097e) (w 0x12f424787311751 0x10fc24f8041014a 0x5642fa803906f2 0x15cc301858902ae))) (q (q (w 0x159c3ca86150c1e 0x5bc0728175060a 0x10650b80e52036 0x394020830303bd) (w 0x39430a85ab142e 0xbfc127816e8083 0x39402082cd05a2 0x184c3e7860f0ae6)) (q (w 0x3cc23880a08083 0x2842ec88328143 0x205c2f385610c3e 0xbb430280410ee6) (w 0x55c2fa84b90072 0x3942f286030b12 0x284c184400f801e 0x3c1d140418406)))) (q (q (q (w 0x40e40d680e48143 0xe46c2800f0142 0x2862da87c8801f 0x3c14f863f0bcd) (w 0x9bc2d080c8814b 0x160c02d8009014a 0x3e4c1858fb102a2 0x179c01c83790416)) (q (w 0xa7c75180a112ea 0x4440b7405b801e 0x30f4068830b03aa 0x2962f3800f053e) (w 0xe40468f5f0ef5 0x82c3ca800f018e 0x179c05080a502a2 0xa7c10587950a0a))) (q (q (w 0x5440f8800f018e 0xe62f380a1014a 0x7442f3805b1999 0x326007803917b6) (w 0x37411f81571c81 0x284052803917b6 0x179a072c00f0bce 0x702088c0390ade)) (q (w 0x7f43b4800919ba 0x30c40b7805b049a 0x5442f381110a1e 0xe45ed80a1014a) (w 0x394137826d003a 0x2c1a00ec00f053e 0x2ae400e81690192 0xa7c2f3803901ca)))))) (q (q (q (q (q (w 0x3f341ba400f801e 0xe60fd877a803b 0x16e6c9800f1451 0x2863a480950f61) (w 0x2963a082910fa5 0x12ea064c1530475 0x68458640e5850e 0x6b63ae87a88223)) (q (w 0x7563af82c30fa9 0x13720efc0ff02c5 0x325425f41fb8632 0x2fec37b8cdb05b6) (w 0x86c49541fd8a06 0x15cc26384d10afa 0x9361e98c9a847f 0x3f8a038c0711f7d))) (q (q (w 0x220c506424f8a96 0x32943004291864a 0x172c2c8429f8aa2 0x22c6208229046a) (w 0x8a41db8059099e 0x9345fb40599882 0xa941e1408b8a06 0x31e406983f2846b)) (q (w 0x3ebc30040d3873e 0xbfe28489528587 0x121c2498b410f85 0x60410a43d3897e) (w 0xd0428684f307a6 0x12fc23282ff11e6 0x12fc24387c70f9a 0xffc5a087f68303)))) (q (q (q (w 0x175c25f84870926 0x23cc1a0850d0302 0x2ea43e24181897e 0x123c47983410302) (w 0x176425f84870bae 0x8560408d928303 0x60625f81810431 0xb8a10cc6a509ed)) (q (w 0x2fe2171c00f0332 0xdac28f42ff8ae6 0x66c26d436786ce 0xc54395419b833a) (w 0xeb42108400833b 0x1f3426487ca86d7 0xffe6e087b687a7 0x15c10089ed19a5))) (q (q (w 0x147436c8fc48843 0x8641be817d09ca 0xa947b6417d8636 0x10fe00787c08433) (w 0xbe2238c0bf0311 0xd0c26242f98d22 0x5c4ea448f8a2a 0x62c0028d348973)) (q (w 0x12c43e444db80aa 0x1dc2258c9ab03aa 0x12c43e48505872e 0x47c65a83828a3b) (w 0x19f416c8ff50a3a 0x3b1431b85a502c2 0x6a40d382090a5e 0x3c1bc803109b6))))) (q (q (q (q (w 0x335c6d98007087e 0x1540c581ff000a 0x3c7ec8122823f 0x9b412082431f6e) (w 0x335c31b867d1fea 0xa6476280550316 0x48e0028007023e 0x48c25889a70f91)) (q (w 0x19f421f83790062 0x335c08f82990c6e 0x176402a80050316 0x140c5805519ae) (w 0x2bc208fc18b0432 0x186c3bd412386da 0x47c06d41a98332 0x36e10c81870322))) (q (q (w 0x9dc00781990b19 0x8662818c64830f 0x18f2120cae707d9 0xde401882439eb2) (w 0x177c08242d981b6 0x1c5a082cb1d0666 0x145b48bc109de 0x40f421e436d8322)) (q (w 0x3194284833301b6 0xe0e10c810506da 0x89c04485ad024d 0x6641bc803104e2) (w 0x10bc0828ff5087e 0x3c567815b0246 0x1410c8e071846 0xdc42e38235000e)))) (q (q (q (w 0x369c1c18a5915e2 0x5c63283330322 0x16142e94127935e 0x49c58e819104da) (w 0x1a1c323824284db 0x34cc13682771956 0xde40188795087e 0x4141b680db023e)) (q (w 0x34cc3c542438432 0x207c3a88813088a 0xde401880db0486 0xdb43e2800f0332) (w 0x2d0206dc219020a 0x49c06d84bf0246 0x41419981911b4e 0x1dbc49782d881b7))) (q (q (w 0x36c296811f0f2a 0x864082836d0322 0x8d40ad4105801e 0x12fc664812387b2) (w 0x308418b8a591556 0x36c269852d020a 0xccc6328b1d0a12 0x2c9a06dc00f0322)) (q (w 0xa941e189a3054a 0x1c4d14105800e 0x5c00c8270824f 0x203200bc1270c9e) (w 0x184200cc4c5068a 0x6422c80051ca6 0x5c2e585c9097e 0x41406d800f0b4e)))))))) (q (q (q (q (q (q (q (w 0x133c0c38652802f 0x10fc06d84351646 0xde40188017000a 0x640c385d28033) (w 0x5c21f83790062 0x2bc42ee8362802f 0x5e0028017062a 0x663b7892f0535)) (q (w 0x15dc66b853315e9 0x1402a818b1f92 0x3d6400c877a824f 0x49c3ca8105001e) (w 0x10942734017802e 0x348c6ab84708033 0x640038005002e 0x12fc23d8af0802f))) (q (q (w 0x75417b4019802e 0x1a4400c84870912 0x66400b843f09c2 0x5e1bc8031001e) (w 0x14c1c385070c6d 0xc421f800f0332 0x3c0d4401986f2 0x5c08f8795087e)) (q (w 0x6600c83790062 0x3fd40448121048d 0x319c26785d70f56 0xd4461083710f2a) (w 0x298c029805502c2 0x2fac21684290732 0x295c4ec89c315e2 0x6427380c50662)))) (q (q (q (w 0x5c06d800f000e 0x66002851a802f 0x15bc0028cef1c79 0x37dc10b81d10382) (w 0x1cba044c9430416 0x36e144828f0b7a 0x18ea082c0b30d81 0x143c602411f960a)) (q (w 0xedc05d8ac88243 0x2564029804d0016 0x5860a48d68824f 0x61e0c68be31b45) (w 0x9dc0528fcb0f9d 0x1c7c17d83ab0bde 0x3b8437686e30d22 0x6bc3e6875f0cea))) (q (q (w 0x2c02581d51302 0x181422180bf0162 0x134c75584c70062 0x6462f2805b031a) (w 0x134c0c8858b1255 0x13343e841918f82 0x6463c986a30322 0x2c5c0b782271255)) (q (w 0x368c3d98637003e 0x1b340c6803106f2 0x86610a8f408353 0x24ac11ac23d2021) (w 0x6c00f8b1703fe 0x8646d186370ea6 0x6443c9818d0d9a 0xc41bc805b0d46))))) (q (q (q (q (w 0xde410c81868037 0x16c3c9801f8062 0x8fa0c3c01b0ae6 0x7543e2839f0e0e) (w 0x266c5a582770c0a 0x179402d857309a6 0x63410c899b1436 0x16c0c384d30f26)) (q (w 0x1a8c00d85730f82 0x61e269801e8037 0x646005805119ad 0x1b0c6ff8baf01f9) (w 0x3b841d086eb0d4e 0x12c4c081af0dd2 0x6a42638191004e 0x1f340c3834b1d56))) (q (q (w 0x1f140c6812b0062 0x13340d440278432 0xc7404d83f28323 0x1124225834d01fa) (w 0x17c3828ae70d86 0xe7c5a5800b047e 0x6443e8801f17c6 0x266c50d82a10e82)) (q (w 0x63410c87c5004e 0x1e4c087812b0062 0x7e351801b00b6 0x9e0a0865b1b2d) (w 0x2c02fc0511721 0x52c6d280270202 0x11ac3c9818d0f92 0x16c00d86a3003e)))) (q (q (q (w 0x9d408882348037 0x35540a1401f9d8a 0x2c05f80510062 0x26e02d80ff0202) (w 0x3f604d84a900b5 0x1f2407fc14b1d4d 0x3f4028800b07ae 0x3f63e0889d00b6)) (q (w 0x337c087c3d70f91 0x227404d80fd0096 0x163a04dc7c100b6 0x53c75f40fd8822) (w 0x16442c986328323 0xe6447787d3014a 0xf9c1d987ab044e 0x25c193831b02de))) (q (q (w 0x30c0588b4b0f8a 0x16c0188443011a 0x1eac2f141a9913a 0x1f2417d8dc7014a) (w 0x37fc3628d890d22 0xc9c0b7893f01da 0x1814221804b012e 0x2274018837900b6)) (q (w 0xc210cc51903aa 0x3b40a242358572 0x3b9a11fc05b046a 0x24b43e885ef0452) (w 0xf9c3508399073e 0x2c3e2831b06fa 0x86411f80511d2a 0xde402d86050352)))))) (q (q (q (q (q (w 0x19d43af889d0f96 0x26c2f281d50886 0x133c018834b0f82 0xc46c2801b0a32) (w 0x86610a87768353 0x6ec5a581ef003d 0xd1c10285351d72 0x2964358854b0ada)) (q (w 0x177437c85d3080e 0xa8c7bd816e803f 0x1f1418d801f0532 0x13442ca87d30432) (w 0x16c01885dd0fa2 0x1f0444e801b0f96 0x1f34221809b0cea 0x164c23f87cf0352))) (q (q (w 0x23ba00fc0311b7a 0x29417d4219829e 0x1f042f281d50c0a 0x411403c83be847f) (w 0xde410a80c31366 0x3f6c22440798062 0x2f341cf840d07e6 0x1f4403c87c50636)) (q (w 0x1f2c01884430bba 0x35ac11f87c1113a 0x1abc46d8dbf0e82 0x1ca438f86910c8a) (w 0x6a43e6801f0bde 0x6c02d80310c0a 0x75422186750ebe 0x7e3e0809b0bca)))) (q (q (q (w 0xfca013cc7d004d 0x191448b8115019e 0x252c22586c50d7e 0x8d43e64079873e) (w 0x3b403c87d10bba 0x19d43af8741004e 0xc6c04d81d50886 0x16c00f80150f8a)) (q (w 0x1f2c3e0889d0bca 0x36b203cc0310036 0x2d8c762804b1b8e 0x2c4150803106f2) (w 0x1acc62a40cf913a 0x1f144a584071c26 0x1f4402d80b1002a 0x1e405880cf1832))) (q (q (w 0x7c00a87c50636 0x26c3e5889d0cea 0x1f0402d80310886 0x6e3b687950036) (w 0x7e00d800f1b61 0x50c0a2814916c1 0x20424540798182 0x30623f87ce8137)) (q (w 0x82c6c240cf8416 0x1f1448e8740822b 0x1f443d480810542 0x6c02d800f0bba) (w 0x6a4067830a8353 0x1f2402d81510fa6 0x33e00d801f07ae 0x1ae20d4ce071651))))) (q (q (q (q (w 0x31dc1b280f716ae 0xe7c2038a5916e6 0x85c7e381a91c52 0x6e43af8675013a) (w 0x2de472387410f8a 0x2fcc6ed82770102 0x33c08a830b0612 0x1f240a885dd0fa2)) (q (w 0x16c22183d70f52 0x6c00780310bca 0x2d5c39440cf803e 0x1f3c17a8a2f01ee) (w 0x33c3e680311f56 0x2043e2809d04ee 0x1d7c3d482a10e82 0xd9420382bb0cea))) (q (q (w 0x80c18484c514b2 0xabc154816f0476 0x16c0a8801f001e 0x54426184430036) (w 0x131208ac01b00b6 0x16c0a881150b9a 0x1f3a08ac10f0036 0x6c00f847f13d6)) (q (w 0x3c28180888353 0xc408a81a91b0a 0x456067801f0036 0x82c1858151021d) (w 0x7c02d847f0f9e 0x228453e41a98036 0x3041058da902de 0x4540d482a1136a)))) (q (q (q (w 0x6c007805b0062 0x1cca00dc0cf003e 0x7e00d846f0736 0x1e2067c09505d5) (w 0x231c048411580a6 0x6e639d84c48353 0x3e409b8063089d 0x26ba031c4ed0d86)) (q (w 0x40432d405580aa 0x140c7968a1c8203 0x8ee143825e846b 0x8fe0ff87dd070d) (w 0x1312121c4130f75 0x5a424042478e7e 0x8f611e892a84db 0x3aa138c20b0f31))) (q (q (w 0x56472440eb82a6 0xaa438a830684eb 0xa6e1888b3a8513 0x3cc47d882271bcd) (w 0xabe2ef87d0844f 0x19ca15cc5950c2d 0x1ee216cc46708d2 0x1c9217ac751013a)) (q (w 0x18643e442f7890e 0xcce06e83318f9e 0xd160cc81cf0f4a 0x119424384970071) (w 0x3da42458fa88073 0x32a1a6c00f144a 0xd345b0808f00de 0x10c401c806f801e))))))) (q (q (q (q (q (q (w 0x13142618493092e 0x9941f1896511fa 0x32640cc81e30c0a 0x23e01a84c28073) (w 0x5e410f821d0365 0x181412f825d02e6 0x1efc30687b886db 0x31da1b8c199001e)) (q (w 0xe0e33f8ae70da2 0x9ec141821f0045 0x2741c1825f04c2 0x1d02011c17b0c0a) (w 0x3e8c3e38023143e 0x8e3e582cf008a 0x3340118a7b0f89 0x1f3c022857309a6))) (q (q (w 0x1ea43ea82cf0c1a 0x78c0cc800f0072 0x44a011c3450f9a 0x1a0c03e80ef0592) (w 0xe613d86550366 0x1f63c8860d0f15 0x66417680390aa9 0x5e40b9860d0362)) (q (w 0x4d432486430956 0x11d201cc605012a 0xe412980ef86da 0x4d4255864b0cf6) (w 0x1d7c3bd87d5012a 0x55c0a8860d0e82 0x1ea41a287cf02b2 0x1f340cc800f0c0a)))) (q (q (q (w 0x19ec07740398046 0xb3c14381350c96 0x56406387410fa6 0x1f340cc8605068a) (w 0x1d5201cc0390046 0x259c0ac87570c16 0x3c3d440ef8332 0x1d020d9c1990227)) (q (w 0xe404a834502b2 0xe601181b30332 0x8c129c5f70331 0x404a011c3450072) (w 0x1f4a01cc329108e 0x9863d1819901ba 0x9ee24985510c01 0x2543df860b0f79))) (q (q (w 0x31c077872305d6 0x3be0cc800f02a2 0x1d5a141cbbf0f89 0x2543a042c98c1a) (w 0x10021b6c2eb068b 0x5641b643838b0e 0xdb603e83710332 0xe6e54d80230939)) (q (w 0x140c066871909a5 0x31c0dc43a1801e 0x1dea1d5c2cf039e 0xece302825f068a) (w 0x15cc26980cd0f95 0x66400781cf008a 0x5ec3d443b783c6 0xefe0cc800f076e))))) (q (q (q (q (w 0xd2c18c83810f59 0x149426f87b1068e 0x1edc3da83ff1f46 0xf5e0228199001e) (w 0x13cc0b782890331 0x1f341db80450072 0x19a436d86d907ae 0x3341df81e70cce)) (q (w 0x1814022857309a6 0x83410781e3001e 0x6641d581cf01de 0x23c3e240458046) (w 0x114167408f8fa2 0x1140ba8198808b 0x79e542819881df 0x21b2130c2610089))) (q (q (w 0x1121d5c5150682 0x56415b43b78bae 0x6640078309060a 0x9840cc80dd056f) (w 0x54418443bf808a 0x217c3e243d78332 0x1f1c3a0877b14aa 0x2bdc25f84070c0a)) (q (w 0xefc1eb85db0bf2 0xedc3e882610332 0x66435d80450aa2 0x55c2a243bf808a) (w 0x24bc47984c303ce 0x7a43e5866d1432 0x176c3e687a90072 0x3c30280ef09e6)))) (q (q (q (w 0x11413080230332 0x3c9c1df83b70fa2 0xc0201cc199008a 0x6640228039041e) (w 0xc140d5817481df 0xe40228199041e 0x39541a2403981de 0x3c13287a90ef6)) (q (w 0xe43e740458332 0xbd404e82c881df 0x5d61b88199001e 0xcc20d5cfdf09d1) (w 0x12f430041e78072 0x6042e685c7060e 0x3c0d5850b10ce 0x325c0c041ab8332))) (q (q (w 0xc0c0d388670586 0x10ac18341a78332 0x134c00781ab034e 0x39540f180390bae) (w 0xbaa0d3c19903ce 0xe4011877b008a 0xe419881a707ae 0xe6c45f8740808b)) (q (w 0x6cc1698023019e 0x3262022c199008a 0xe4198804504a6 0xdb2022c03904ca) (w 0xe423081510046 0x2e520d3c0450332 0x1d5c21c82b1023a 0x664077860d019e)))))) (q (q (q (q (q (w 0xdc4109802303c6 0x69c01c804508c2 0x11840d38fa4819f 0x3be01c80450426) (w 0x11423081a70985 0x33d41f8411d8072 0x5d403783810632 0x10d438587c514ce)) (q (w 0x6643028407084a 0x1184109802303c6 0x69c2628039008a 0x3bc23080cf00fa) (w 0x1140cc82130562 0xc1a011c11d0072 0x5ac3a780ef05be 0x78c01c8023172a))) (q (q (w 0x8e0228199034e 0xe63e7860d0fa9 0x1d7c29d806f0ef5 0x1f1c3ea839f1f4a) (w 0x17642f081e30f52 0x1f1401185dd0fa2 0x130a022c199001e 0x17642818cdb17ee)) (q (w 0x2962037c0230bba 0x8c02284c51642 0x176401c8a7b00de 0x8a022c7410046) (w 0x31c01c806f8bb2 0x17fc54e4045808a 0x1f60cc800f097a 0x1160378045059d)))) (q (q (q (w 0xa12067c06f059d 0x11406780ef8872 0x3740e740458332 0x1182067c199008a) (w 0x8c02280cf0bb2 0x8c03789668047 0x17646d44023808a 0x8c3ca8305056e)) (q (w 0xba2022c7a50332 0x3c54d87a9068a 0x1fc4e8406f8332 0xecc52a867f0f8a) (w 0x101c03787790f06 0x5c4132827b097e 0x17642eb8e7d0fa2 0x11412485db0c02))) (q (q (w 0xc1413b83d7001e 0x1e54184815702b2 0x3e643d281990046 0x82c132404584ca) (w 0x6640118795008a 0x109463b87c4808b 0x245c64e806f880e 0x3c4407981310c96)) (q (w 0xd142eb87d10406 0x8c3ca80451caa 0x1d7a03fc1990c0a 0x5bc154830702ae) (w 0x1141018f1100fe 0x6cc0cc80230f2a 0x66402280dd0662 0x114199819880ff))))) (q (q (q (q (w 0xbdc3b583c8819f 0x389c30085cf0926 0xe4c3e18e7d1c7a 0x5c448b87cf00de) (w 0xd1430482e90c96 0xac413b80dd1e22 0xc142eb8f570fa2 0xc240678157008a)) (q (w 0x1814011879500fe 0x176c3e381b30332 0x24a40a8807f8ef6 0x33c0cc80230f2a) (w 0x54472b830681e7 0x3c4406780f300fe 0x66402280230f2a 0x132417e40458bb2))) (q (q (w 0x175c0fc87d102e2 0x1f2c1c987c30e26 0x81c3e785d90f9a 0xb440b780230f2a) (w 0x66402280dd059a 0x33c203fc64b0db2 0xb440b782070bb2 0x1e540cc8045059a)) (q (w 0x1fc5df40cf8046 0x376c0a8877b019e 0x5bc0118795040e 0x37419882cd05a2) (w 0x664022800f0f52 0x109403e84be80ff 0xcc40ac807f0f8a 0x5bc10380dd1bb6)))) (q (q (q (w 0x8c3ca82cd05a2 0x11b203ec199008a 0x39f43bd8171068a 0x1d042b58151050e) (w 0x372c79f826d0616 0x1f413287a50fa6 0x17643d4816f040e 0x3c02282d1059a)) (q (w 0x66430280230f2a 0xf6a03ec2cf008b 0x8c3ca820b001e 0x82c03e8ab90332) (w 0xe40cc80230f2a 0x11401c407f808a 0xc240e88b788073 0x82c03f807d0616))) (q (q (w 0x8e01187950332 0x11401180c7039d 0x40a011c03900fa 0xfd201cc02306f2) (w 0x8c06c40458046 0x1f8415c87e280fb 0x1740b7407f8fd2 0x8c2cb405d83b2)) (q (w 0x33e011861c818f 0xbca06cc01b0fa9 0x165427e40f38046 0x14f2081c023073e) (w 0x47601184730a82 0x1752098c2051ded 0x38843c74175980e 0x69e2b9822c8333))))))))) (q (q (q (q (q (q (q (q (w 0x1f420d5c5a90fa1 0x15cc2db41b38b22 0x7462b984d2839f 0xbea0f3c57f0fa1) (w 0x8c1f741e98046 0x80e01185c483f3 0x1f42103c0230b81 0xec43e84213875a)) (q (w 0x94e2b983bc845b 0x1592130c5730781 0x8c2f642658046 0x9ee01185ee84db) (w 0x1f42117c573045d 0x8a43e842858b4e 0xade01184848453 0x299215cc5730dc9))) (q (q (w 0x8c1ba42c38ae6 0xb3601184b48593 0x12ea167c023096d 0x8c27042d18046) (w 0xba601184e485bf 0x13b2175c02309d5 0x8c27b42f38046 0xbde011873285eb)) (q (w 0x4da17dcb630fa1 0x15cc5fb41378046 0xc062b98bd085fb 0x2f8a11cc0230471) (w 0x15cc6ca43038ae6 0xcc631387d0860f 0x2f82199c573113d 0x15cc60b436d8ae6)))) (q (q (q (w 0xdd62b98bf486e3 0x13f21cdc02309f1 0x15cc62c43ad8046 0xece011853c8763) (w 0x17f21dbc5a50fa1 0x8c2a743bd8ae6 0x72e01181ca877f 0x1292111c0230445)) (q (w 0x15cc06a43c18046 0xf262b98e9681ab 0x1be21ebc5731c49 0x15cc07843db8ae6) (w 0x37e2b980de81e3 0x1c5a1f3c5730af5 0x15cc32e43ef8ae6 0xfd6011858e87e7))) (q (q (w 0x11a000c0230001 0xd43e840478ae6 0xffe0118494806b 0x8c2024c0490fa1) (w 0x15cc2e142318046 0x6f62b981bc8823 0x1b52008c0230021 0x8c2c644138046)) (q (w 0xdde01183768857 0x1f421dcc5730771 0x8c246442f9f0a 0x10d638c87d08863) (w 0x148a21ec0230e35 0x8c0ae44458046 0x11263d387d082bb 0x72225c57318cd))))) (q (q (q (q (w 0x8c31a401d8046 0x11663d587d0889f 0x126a230c0230d6d 0x8c07244698046) (w 0x16602c87d081cb 0x22a236c0230c35 0x49c3e8408b8ae6 0x61e2b98186824f)) (q (w 0x15da0bec02302f9 0xdac3e8446f8ae6 0x3f601180fc86d7 0x18a00fc023003d) (w 0x15cc0f040238046 0x78611387d080c7 0x1f4202ec05d0fa1 0x98c03842278c82))) (q (q (w 0x2dc216838280e3 0x2de15289310526 0x1c68138071034d 0x1f020d3c1490201) (w 0x54453d426385c2 0x11dc35e82f28527 0x9fc230401b8036 0xe0e167870e85c3)) (q (w 0x9ea238c69103d1 0x6ec66944738b26 0x2a23fc0050096 0x3dd20c7c18f127e) (w 0x1fcc240c2f50992 0x1482242c0310fe2 0xbd4508844515a2 0x3da44a183348917)))) (q (q (q (w 0x1f1404088a50d46 0x234373891708be 0xdc2fd893f1dc2 0x1f1c3e583d30076) (w 0x7040df853f00b6 0x122c0e9852b035e 0x247a19ac1af0a6e 0x69c04489f90416)) (q (w 0x16c04087750d46 0x28441e985208113 0xc54129808905ea 0x156c004803b08c6) (w 0x7040df8ab50abe 0x6bc29b83350bb6 0x12145d881d30a56 0x22629b81af0a56))) (q (q (w 0x94a17ac3b915f9 0x2ad42af8463062a 0x240e9852b0bb6 0x2243e643358076) (w 0x117478340898a56 0xdb41fc90470ace 0x2304366804703fe 0xdc00481d1031a)) (q (w 0x11e29581d3037e 0x3bd21dcc52b0f99 0xe0c10343f984ee 0xbb617681ac8707) (w 0xe0a242cf2d09d1 0x22743e9859505da 0xfe413642ed8faa 0x165442a871f040e)))))) (q (q (q (q (q (w 0x1f4c3e082e9059e 0x1d0415d841a8707 0x3ce44a1875f0f92 0x1a8c3e981a71ed2) (w 0x1f541c1805b0102 0x8d424284f305da 0x14fc2ad8335008e 0x2240e88bb10a6e)) (q (w 0x74c0df80370076 0x26c49f40478a56 0x11143b38943054e 0x1f0c3e387a90f82) (w 0xee40d785370dfa 0x17ec2ed803b0012 0x6fc044843f008e 0x13a2004c52b03a6))) (q (q (w 0x1f1a04dce7d0ace 0x22740d3c7c3088a 0xee40d785370012 0x26c0c680470bb6) (w 0x14ac0e981bf03a2 0x17e408f40098112 0x69c3eb86a28137 0x6bc29b818d03de)) (q (w 0x74c0df83b90112 0x14ac02385fb0bb6 0x368c004809a823f 0x2240e88005023e) (w 0xc1204dc52b008e 0x69c02d86a30102 0x22040c681ef066e 0x3994188809b1c9e)))) (q (q (q (w 0x7440d785370012 0xdc00283b90112 0x176c29581d3037e 0x14ac0e080470bf6) (w 0x3643e3400983a6 0x14dc0d387cc806f 0x11d41578037035e 0x1162004c0090a56)) (q (w 0x1c4a023c449099e 0x2600481d30a56 0x16e3e6839b0f95 0x992040c1590689) (w 0x5ac173408989fe 0x1f2c80987a88137 0x324416440d98f9a 0x82c066411f8f92))) (q (q (w 0x52c72d416b9572 0x31dc48b82e8834f 0x6fe07d8132835f 0x55e0ab84511791) (w 0x36da0e9c4890069 0x7be0b4830d040a 0x1f0211ac39f089d 0xa9e80e87d308a6)) (q (w 0x168a0dbc1b71eed 0x18c438486e10c56 0xb9e13c827d0caa 0xba436c87030856) (w 0x7bc3e087cb07a6 0x17640e882a70b76 0x9442f2856108ea 0x40741318553038a))))) (q (q (q (q (w 0x3c0d1819283df 0xe3c20b81ca8327 0x68e364871f03f2 0x1fba009c39f0025) (w 0x9240b742a79c3e 0x8241028fef163e 0xbb623c83568493 0xbca079c28101e5)) (q (w 0x1fc3f343058be6 0xf9407082fe80ff 0xcd623b82b4861b 0xcde517892d05d5) (w 0x12021abc3191681 0x31423743838a72 0x31606283ee871f 0xa4614888850701))) (q (q (w 0xe63bd808d0071 0x33420eac1d50f81 0x3d9c26284c314ce 0xe6e03980cb029e) (w 0xfec262813d070d 0xe6a1dcc03907ee 0xe6e01c83b90972 0x36ac129c253055d)) (q (w 0x30c03984bf079a 0x94a1dcc0390736 0x1cc1dc8cd10796 0x94e01c839b0186) (w 0xe6e01c80c30f89 0xee60398ec70071 0xe1c18c89a707d5 0x1341cc86870d5e)))) (q (q (q (w 0xcc1e88a008797 0xe141dd8dab0282 0xaec0268809110e 0xde401883cb05ca) (w 0x2c4129808d001e 0xe406183b90736 0x3ba407e403380e6 0xd6c13087db08ea)) (q (w 0xe140078399068e 0xee402680330e86 0x30c058800f00e6 0xc12019c39b0072) (w 0xe6404683790062 0xe1c18c839b01fb 0xde405f80331206 0xce129803900e6))) (q (q (w 0xcc03984b90195 0xc541a883ba8067 0xfec14889d28197 0x116c81e80330072) (w 0x274a129c03307f6 0xe4019825306ba 0xd641308d0e8067 0xe401980b300e6)) (q (w 0xc41ab830484a7 0x1f14046839906f2 0xe401980b30196 0x2bc6a2825300e6) (w 0xce01c803300e6 0x3f201cc1470201 0xe041fd87c50632 0x1340b040338066))))))) (q (q (q (q (q (q (w 0x343c26781b280e7 0x2ce15688d0815f 0x8ea064c0c902dd 0x270448f40cb813a) (w 0x586053807c81fb 0x6ce1058057047d 0x8ee6228beb0645 0x3260758ce50191)) (q (w 0xc8a044c2bd0111 0x8240ff40eb884a 0x8fe68780588413 0xb340d7859317c9) (w 0x61410441af889e 0x82634d8aac830b 0x66c12e42538a0a 0x7240da865f0146))) (q (q (w 0x15d4223843d0a3e 0x19ec17586db0992 0x3e407d82e90db2 0x72615082708337) (w 0x29f41858dcb02dd 0x7c480e810f02a2 0x396c08642618416 0x82c00781511f46)) (q (w 0xc413080371b7a 0x3c6d881f10392 0x138c3e4410d8182 0x1f044518dcf1932) (w 0x17640c341c9821a 0x98c3d48d9308ea 0x7c608687c11146 0x3b2a0e4c1c902dd)))) (q (q (q (w 0x1f1c23a831b0696 0x3b408487cd0f96 0xc401385d903e2 0x543e287c11146) (w 0x43413187a91b26 0xa6475c84071d8a 0x228c0e4816d204e 0x98c3d48d930f82)) (q (w 0x17c486416d821a 0x98c3d48d93004e 0x17e08687c11146 0x11d42ec8d8f1679) (w 0x2c01d89810f96 0x50c47780b9017e 0x543e280311962 0x3b402f80370f8e))) (q (q (w 0x228c13187a9004e 0x7260868d930f82 0x542038e1311dd 0x12c005806b1e42) (w 0x1ea401381c900a2 0x364c3e088a304c6 0x1c744a54261821a 0x1f2413084750636)) (q (w 0x1d449587cb005e 0x1440258f210016 0xc401380ed0392 0x543e287c11146) (w 0x4346c982630f52 0x1f4c02f80370f8e 0x5602f803702da 0xdc1ef85d90779))))) (q (q (q (q (w 0x32ca013c0310886 0x243202fc7d503aa 0x98c3d4814508de 0x1f044518d930f8e) (w 0xf4c4f3416d821a 0xfc42f086b50f9a 0x1f2c18d816d011a 0x1f1c3e088a30062)) (q (w 0xa741f4416d821a 0x299c3538ae706fa 0x7cc26f8f930dba 0x228c018831b02e2) (w 0x3a7a0e4c10d0f82 0x72413982991bce 0x98c3d485e107a6 0x4343e088a30f96))) (q (q (w 0x98643083608393 0x17a138c3e708c5 0x17e0868465090e 0xbbc0f98a5d01f9) (w 0x98423182710bb6 0x98c3d4803106f2 0x364c028804b0016 0x178408687c11146)) (q (w 0x7243e980a500be 0x53c0b6813b027a 0x1f1c3e0810f0296 0x9c060810d1b26) (w 0x4240c74027802a 0xf5c112800b07e6 0x30c4d9821508de 0x1ea46c9803106f2)))) (q (q (q (w 0x4343e088a304c6 0x364c10c80d680a3 0x1c0426f405f821a 0x174c0b8821b0b26) (w 0x2fa207ec27304de 0xe4c3e784bf0906 0xc43e088a303e6 0x11c436f4109821a)) (q (w 0x34ba087c10d0f82 0x13cc6508375062a 0x176c0ea810f09b2 0xa640b7810907ce) (w 0x17841e980fd04ee 0x1f2c18d83790296 0x51449f84070062 0x9c02f846f121a))) (q (q (w 0x228c00a80510f8a 0x364c13187a90f82 0x3f60188dbd021a 0xc9c18b85b102dd) (w 0xe4c3e785db05fe 0x99c2e982b91c66 0x4e401887c11146 0x1ea405f80b90016)) (q (w 0x4346c9801504c6 0x5bc19380c08063 0x269c3e4803108ba 0x2e405f80b10016) (w 0x1f044518d9301fa 0x1f14013805f080e 0x98c3d4801500a2 0x101c0c04031821a)))))) (q (q (q (q (q (w 0x2c4038827281fb 0x1f244d38c55054a 0x17c018803701fa 0x1443e28027080e) (w 0x43413187a91b26 0xabc01b4015802a 0xda00ac01508ea 0x9e00a82af03e2)) (q (w 0x7c4018c5e1006d 0x546c98027030e 0x1f0445182630f52 0x60c50d4015821a) (w 0x1f0445180c1012e 0x364c13187a9002a 0x372c0184027821a 0xf7404b81c1004e))) (q (q (w 0x228c13187a90182 0x540b4810d0f82 0x582013c42b002b 0x3d347b74031802a) (w 0x14600a807c806f 0xb8202fc01505d5 0x540224071802a 0x1f600a82ce808b)) (q (w 0x1e52060c0150825 0x4da07ec01508da 0x540f54109802a 0x43e00a8134821b) (w 0x972099c0150265 0x5412f4135802a 0x4e600a84ae826f 0x2aba09dc0150591)))) (q (q (q (w 0x542594145802a 0x5a600a869a82c3 0xb420b6c0150599 0x5416f4183802a) (w 0x70600a82e8830f 0xbda0e4c01505e5 0x5460f41eb802a 0x85600a83ac83e3)) (q (w 0xeca10cc0150a61 0x54628421b802a 0x97600a8546844b 0x145a12fc0150ae1) (w 0x541ff4261802a 0x96e00a825a84c7 0x3e52133c01505e1 0x54063426f802a))) (q (q (w 0x9c600a8616818f 0x1d8a139c0150879 0x5400e4291802a 0xa7600a8558803b) (w 0x392150c01508c1 0x5480b40e5802a 0xae600a846c855b 0x8a0bec01502f9)) (q (w 0x5408e4023802a 0x33e00a80ce823b 0x1bfa081c0150205 0x5407942c9802a) (w 0xb3600a838281e7 0x47a167c0150609 0x5419b411f802a 0x16e00a805a85a3))))) (q (q (q (q (w 0xdea03fc01500fd 0x5406542df802a 0xb8600a82f88197 0x6ba0dfc015037d) (w 0x5409641af802a 0x82600a8208825b 0x8d2129c01504a5 0x540cd4235802a)) (q (w 0x66e3238132802b 0x1672172c08d00a1 0x3740ee42e9801e 0xae4570877a83bb) (w 0x3c3e0835b0f2a 0x11215cc35b198a 0x129c1bb42eb83aa 0xae400285e103a2))) (q (q (w 0xbbe157874d0f2a 0x1dec4978bbf0f51 0xbbc3e2804d0392 0x12b215cc6230572) (w 0x175401b82ef89e6 0xbce0c685f085e3 0x66e0f4819b0d0d 0x5b40e485750481)) (q (w 0x396143809d01ca 0x1e52120c2491571 0xa3c31442f78022 0x7c402280270582) (w 0x1d02147c07d0d0e 0xbe63e1877b1dca 0x9a182c2e3030d 0x1c226432784ee)))) (q (q (q (w 0x43c3be40078316 0x331c3e3418b801e 0xa34160816702be 0x1dec3a087d5025e) (w 0x62c0228027046e 0x23400681871112 0x176400380b5017e 0x366e1800a800f)) (q (w 0x72205ac46b0781 0x1f52097c31b078a 0x62e143815f82c2 0x58211bc23d1a61) (w 0x62c3e9423d850e 0x83c43f848e8317 0x108c212824d0e16 0x83e26284c30372))) (q (q (w 0x972126c28704bd 0x164c136425f86be 0x100c225840484db 0xcde66b8794851b) (w 0xd5e0ff87370401 0xc5a1acc4070645 0xa14057435b949e 0x1e52109c21306bf)) (q (w 0x35242024361877e 0x2e5c131437b8806 0x242b641098212 0x33bc65181968013) (w 0x5d2131c00f1c2e 0x4dc1fe82770632 0x5120bac08d0066 0xac139434f869e)))))))) (q (q (q (q (q (q (w 0x8143ca40298052 0x4be1a5812e840b 0x112150c2770541 0x4ca1c1c13b1fe6) (w 0x2d43ea43938052 0x196416c40b58f8e 0x72409d8ae70026 0x2d605a87c88027)) (q (w 0x1d5a03dc07b0f29 0xbbc2b742d982d2 0xd5e1ab8d3085df 0x1f321ccc0310f89) (w 0xd5a097c7cb025e 0x1a6211bc18d046e 0xc3c0f54357882a 0xcf43e987cd02ba))) (q (q (w 0x3e43ea838b08d6 0x114c3d441eb8f92 0x2960528026861f 0x57a1acc3590f89) (w 0x2d020afc7d3035a 0x35c19e439b8e6a 0x9bc3a043ad8f92 0x2a6c0ea812c84df)) (q (w 0x101c19180d6825b 0x9dc1728d308767 0x61c17b818705c2 0x9720e1c7c10386) (w 0x1f543af81d508fa 0xbde2ed82ea85cb 0x63401bc0370015 0xeee051810e8773)))) (q (q (q (w 0xef6248834500a1 0x1f4c017801901f9 0x1f4c3e48dad061e 0x72a07ec1c30bb2) (w 0xc3e2358169082a 0x1f4c3ea87c70b2a 0x15843e4807d0e3e 0xf0628c85e101fa)) (q (w 0xc3e03e871f061d 0x81a1e2c0d702d1 0x1bd4387841501b6 0x13d42ca807d0432) (w 0x1f4c3e787d50f96 0x1f241e080fd0386 0x866338828e81b7 0xb0420a83670f41))) (q (q (w 0xa04079815f040e 0x19c10c822104a2 0x1c0c36d81f10af2 0x7043ad86910e1e) (w 0x61c2ca821500fa 0x1f343ea87cb07a6 0x70c07e80db0fa6 0xab2033c7c90256)) (q (w 0x72449784910bb6 0x36e3ea8067014a 0x29407ec49105d5 0x1f0406d80670bca) (w 0xbe273802e80cf 0x1f5206dc177114d 0x5de033812b88ea 0x152445d834114a5))))) (q (q (q (q (w 0x6600c87948433 0xbe017840702d1 0x9ba110c0671a1d 0xa0603e826f8922) (w 0x179403e86c903d6 0x7ae3e38a9b0fa6 0x1f0c01782810f91 0x1f1c3e98a9b03d6)) (q (w 0x7ae3798384805f 0x724497802f0265 0x19c11081770386 0x1f4c1378a9a805f) (w 0x24ec0f5422180fa 0xeb4110813283d7 0x24bc03e86c90f8e 0xbe0bb802f0392))) (q (q (w 0x4d612d82330269 0x188403280db0c51 0x3ec07c81350146 0x5a4203810880cb) (w 0x19406740db88d6 0x6b40f880f30582 0x1f4c3e587c70f52 0x1f434381c10cf6)) (q (w 0x19c01781770386 0x66a017c067055e 0x1194239406583aa 0xbe01787c080cf) (w 0x3e612089c71fdd 0x2ae4597854b17d6 0x3e455c410983b2 0x172070c1d901c2)))) (q (q (q (w 0xa6424f405d8242 0x5a41d4814481f3 0x4861ef84750faa 0xc6c0538fe907e1) (w 0x18bc35581210f8a 0xe2c0df83bb0006 0xd2c4978ae70046 0x1f0c3d487cd0392)) (q (w 0xbf2011c7c70f96 0x382045c08b0852 0x38628188bb03a2 0xf6a090c42905fd) (w 0x20413341358546 0x23cc0bbc4c10a9a 0xd14087419b8602 0x24bc0cd81bf884e))) (q (q (w 0x204262419b8392 0x70c33082668387 0x109c0c587408387 0x72449781c3080e) (w 0x72449782830336 0x5da0cdc00f0f52 0xd40e4892f037e 0x3c3d483990336)) (q (w 0x13041958a66806b 0x2340408345197a 0xd40df817780a2 0x1ea41cc81c9125e) (w 0x5640d44035801e 0xa0c21281c282b3 0x1ea401a81c9125e 0x10940bb419b801e)))))) (q (q (q (q (q (w 0x24bc141819b006a 0x36b400787a90392 0x28416c874a806b 0x1a52050c407085a) (w 0x27c3e380fb08ce 0x1f2409d83690146 0x24bc09982ad02ae 0x1f1419184070392)) (q (w 0x7420bbc035014e 0x1840058d510942 0xcbc4ac81770572 0xd404680a70f8a) (w 0x299a030c11300a2 0xa143544177886e 0x6fe03082ae8337 0x44e3e280310225))) (q (q (w 0xc8c20381690255 0x1f1c01a80610226 0x55c1564035837e 0x72449780350f92) (w 0x5aa01ac1bf0226 0x1d02030c00f03a2 0x335466940e581ca 0xf1c1d341138712)) (q (w 0x3a2095c57d0af2 0x286046800f0142 0x16a074c3770f29 0x6d4139405b8642) (w 0x4ac00a844702ca 0x16c12c85790afa 0x1aac34e863b06f2 0x28c04f80030c4a)))) (q (q (q (w 0x1c0c3d487cb014e 0x1f341e980290382 0x78c01a800f00a2 0x5a41ab87d28007) (w 0x1f143e487d50142 0x1ea404a8741014e 0xd9423a87c7001e 0x18bc5028c4f062e)) (q (w 0x2a6c1b5815301f6 0x27c3e287410f8e 0x29c0518095055e 0x3c3e487a9011a) (w 0x24bc09980510006 0xefc3e540038392 0x3c3d48035002b 0xe00187950053))) (q (q (w 0x13cc1b7887d09b9 0x313c2b7856d062e 0x8e157802280b7 0xdac02d81711d3d) (w 0x8c3e28741055e 0x1f2c04680a7012a 0x70436c87c90f52 0x1e541058035001e)) (q (w 0x8e02880030052 0x1e5410582ef1d3d 0x1b643e687cb0052 0xd401180030382) (w 0x3242f082ac8007 0x1d040e4892f0006 0xd8400787a9012a 0x3c3d480350f96))))) (q (q (q (q (w 0x98c740400380a2 0x82c19e8407204a 0x20422087c48047 0x1ea400180a7068a) (w 0x80a001c051001e 0x117c3e14029850e 0x1f4a01ac7cb0f8e 0x16e0bd87410196)) (q (w 0x130c37783431585 0x83c2628fa311fa 0x9343e9408182b2 0x2563e587cf0e82) (w 0xe6c123837f1851 0x27e10784c50986 0x1f1c1d981690fa9 0x5741ac40a18f92))) (q (q (w 0x28e0e486cf0276 0x3482064c0030ef5 0x233402b8125001a 0x4ae0fa890c801b) (w 0x1f3c0ed80cd166d 0x9841cb84650ebe 0x1d044d3818b0276 0x2c6c0894500d2)) (q (w 0x4ac09f814100a6 0xae4006800f0faa 0xabc2f087c903a2 0x1f52029c0c90bb6) (w 0xeca034c7c71342 0x346c08f8ce3010e 0x1cc01d8a15103a 0x1a42ec800d000a)))) (q (q (q (w 0x3b40a1822f0f92 0x3c4668057024a 0xc3a002c1c90d86 0xe7c0a240738b2a) (w 0x5d4535800a810f 0x1b640c38681022a 0xd1c0a241158382 0x4543e28b01073e)) (q (w 0x101c03987d305fe 0xcf40bd819f0f9e 0x1f1c3ea87cb072e 0x14643ca81c90d9e) (w 0x4562938b2e80e7 0xe5c1d887cf1b6e 0x14039800f0142 0x1f2402980c90bb2))) (w 0x27f426b810c80e7 0x3c1e980d90f96 0x1e540e086d90c72 0x12b830e)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1117019163707097185),(1,1581087),(2,554663031694840697906672164979),(3,129204898619527),(4,16174678187),(6,8634008567836942000266),(7,1581239),(8,238048629874719),(9,34760380886610823061626958),(10,15435489327),(11,136903090692231),(12,1053956124540198958),(13,4612167953620597448730),(14,1135020366264803416),(15,4612167953621134778447),(17,479157620384990151410200534717954326798427),(18,932333094467477639),(19,532536),(20,13872496536165005320217),(23,16644571167),(24,5838921759),(25,14161666199),(26,103371644061222677013782550),(27,6789226069125651021939),(28,788217356501590155),(32,869290946961080462),(33,9334975834338937225364),(34,532540),(35,75264524655616365983866994),(36,972895727683526770),(40,253974),(41,8265127747152680058935),(42,127007485976711),(44,8634044614227690414194),(45,93700901289798095025397807),(46,1121528813870317682),(47,416),(48,9187564044875917172851),(49,8523409193480435769459),(50,76169410888043222230360090),(51,1711502563407274044),(52,856730677555831629346369183770),(55,103372345069028722682322966),(56,35738154885145),(57,71032656976055722369245239),(60,8043748796170792714375),(61,136905372278830),(62,413),(63,623996742056138868812214173756),(64,72846414721438230420922528),(67,4612203985716957077578),(68,61147023404446352180229620250758815788),(69,76171514199764863985311859),(71,8302016731148501008470),(72,123709756604576),(73,8855306451275012636719),(74,9150666050924544983095),(75,1085468127255666827),(76,1013430876934512799),(77,9335174029561080242357),(79,596757829582516451991310835872),(80,9298276032865829077199),(81,1040445321497026652),(82,16644243521),(86,118211795427475),(87,1099004767009914994),(89,1085473624411078809),(90,76170591758914606477271062),(91,136903627563161),(96,517964540790104090),(98,8043748803868984664179),(99,6107160605),(100,1581214),(101,11437526309087280939033),(102,9187564043226314096814),(103,253978),(104,1121528811319795872),(105,103367400738063147178860569),(106,74962256293718162583183475),(107,136354475982937),(108,108207494967663784778072111),(109,7932662954980949614618),(110,139104932995265),(111,981902925864427635),(112,626472924403044522468578951283),(114,5608355197190440411191),(116,15436529838),(117,1121523315909517519),(119,136904298733721),(120,69521019978094682364231795),(121,1441218405574606903),(124,1121514516997644435),(126,1135030814041645121),(127,1013410532143898771),(128,788217906391654539),(129,4612231017210795745367),(130,968380033428308121),(132,9187564045425673167040),(134,20267261990),(135,19193389078),(136,100617193595030),(137,69520872489714885332385934),(138,1121528814138876131),(139,8486479672687170011270),(140,76170628652458287556034715),(141,972895730904850567),(142,563013732679770189),(143,123159933321304),(144,9298280541962410467443),(145,5050877131127955068161976922521756),(146,932341340871843987),(147,1040449725315407986),(148,83567246254135),(149,8634112160524915335223),(150,623987673341252977423403966486),(151,1053968762749509711),(152,1085496714558021798),(154,1121496924274630771),(155,1396146674501730326),(156,8389140509),(157,6510313560),(162,563003285842837578),(171,123709488111773),(175,9298276011422532919384),(176,563016481593032760),(179,222104838832168),(180,68725987041368),(182,30790016974870),(186,59489240974911546821687636308655530022),(187,1013431426891849881),(190,3948067150369521066031),(192,139104932864216),(193,66528238829624),(194,1085494515534733454),(195,432),(196,932332544376094855),(197,9298275969085026525209),(199,7932888169051407433874),(200,1013410532143874201),(201,7121289984850552684678),(204,9150296712870456139806),(205,1121513417552896114),(206,9187564045424532250829),(207,129206509101195),(209,1020100375583138363672193785881),(211,123709756268701),(212,123709756276889),(213,136905640812658),(214,136352328237113),(215,616528899539132577154924429334),(217,8892262994765956898975),(219,932341891634405515),(220,132506252083360),(222,76171514199764863649734771),(224,420),(227,2250736989464842010634),(228,428),(229,114852565071887335525417044),(230,16643530807),(231,1135041810500321395),(232,15705333875),(233,8302030246898272804978),(234,138551351279677),(235,9335174030109896728768),(236,136905372786861),(238,9335174030109829619916),(239,67706930173310499835543699),(240,8892371076209278574706),(242,1121528812863414441),(243,16443531378),(244,175926223011896),(245,76171477306278366437564558),(246,132506654875817),(247,139104395567159),(251,71335294362919492103053487),(252,193520556802136),(253,1612398074985766950),(254,9187564045425673248975),(258,132503030833198),(259,1693419988130267192),(260,1135039054003003480),(265,9187514494833447551090),(266,63779392733266),(267,8486322025807343861928),(268,9335169526511544615111),(269,68727262249052),(273,175926222970921),(274,123155503849564),(275,1121515066619011186),(276,100617327632498),(278,117112149532786),(280,1013398437380939807),(282,522480784801194034),(283,1040432130981806222),(284,940872213216484013512659247180),(285,1121528813870309583),(286,4612231017210124361753),(287,968387731620257906),(289,12618117929805699014681),(291,1013431426086076558),(292,9187564043225642967215),(295,1121528814138663081),(297,76171182081800993067769947),(302,563016481593065532),(303,5755947167478973161532),(304,68725987016733),(306,202317723697256),(309,869291496649851040),(310,1711502556964683836),(312,563013732679901244),(314,123708749914265),(317,1711436585662906428),(321,157244524519455),(324,1121523863517569184),(325,103915929821352),(326,8043748798918967836787),(328,28723617905),(329,1121520016703365279),(330,1139547611097399374),(331,100617461899411),(333,1139547061341700301),(334,11807051246234491912304),(335,76473745654662473696518332),(336,12415672380),(339,8265105228602035347534),(342,157244793782303),(343,1794162),(345,1121523315305160857),(346,12765664863547799822362),(347,35737886253078),(348,14698537099),(353,9298280537014675341427),(356,20268302374),(357,8486488680436113793171),(358,4612203994514123972650),(359,47834259308566),(360,563012083009683516),(362,1121528813870022824),(363,139100905865373),(365,1121523315909451977),(366,579425459774628592790361669766),(367,1572920),(368,29058670648),(369,1950159254032228399),(370,9298023790048097230945),(371,4126125166683064173642484422395012804478689324),(372,9335174030109896532046),(373,138551351279681),(374,5132066196709777698117437411999896),(376,7261719197535645616398669905223783),(377,9187564043223428407471),(378,569518312498405754068088193139),(379,120409409421377),(380,10552465438556721700911),(381,828762947421626482),(383,9298280541962477576307),(385,1040432129907941491),(386,100615380803631),(387,9187460451637516640371),(390,623997044324473768516387455091),(399,75264266383184937822576844),(401,127008090284239),(403,1515585),(404,1360143716006092842),(406,8855491084563197567006),(408,132505044328562),(409,69519986919880963575038067),(410,104576695600647841765367834),(411,1053933581800390702),(415,8670902060383414247575),(420,3357685767219580125190),(422,557137702810698355130053640344),(423,309517049934643080448646430747),(429,968390482211733654),(431,9187514493733734596722),(438,824250001341431923),(440,623997044287575771271648575603),(441,136904298733725),(442,9298280537015010918515),(445,968387732626915470),(446,183623744045126),(449,563003285641371688),(455,968374536943755379),(457,1288088323876970507),(460,14361747487),(461,1053963823470993606),(462,129206509232267),(464,75264524655623513480536238),(465,132504104575136),(466,13892935819),(469,614091105900306089425457766568),(472,9298280536463375671411),(473,1117019716214972505),(475,1139547610493157490),(476,69822255308818908292628595),(478,123705594667039),(481,1121530462734844057),(482,9150593984532602167387),(484,69520023853918002194219123),(489,128658296430691),(496,1117025214175879373),(497,1139543211977072800),(499,950360137830416499),(502,1540279456911474710),(505,569518312461471699435135221875),(506,3579082731499056414794),(517,1824024375511933004),(519,14020088512500382474269),(520,1121528811319795827),(526,139104127557848),(528,8486434619096563007647),(535,1121515067424546930),(536,35737819144217),(537,136903761952921),(538,1121523863517569138),(541,9187514500331408580808),(543,1499200),(544,123709487841433),(548,9187564043223428407410),(553,8120705079),(554,1013397337870090382),(555,1035945575932559499),(564,14020088509751939129436),(570,2072690),(573,9187491979034602627275),(575,8671005642625087955083),(584,15100780697),(588,139103053611165),(593,972895731307700371),(604,13892771975),(632,8486326528306452881555),(640,891425031574052344718489354278),(648,53330676473881),(649,4746653365566915461932288912212102),(671,138554170359923),(673,4612194985114302054440),(683,62126769537071),(686,931042135330241528719900909624),(689,126458401448087),(704,8486470661088258408595),(716,596757829582484924594896044208),(717,1058472921126330575),(720,9187514500331140137160),(732,1121528812863496361),(735,1121515068766822581),(757,8633900484195738050732),(771,9187514500331408662735),(784,1751930493697449994),(788,213308745809960),(790,222652312666118),(796,3547439),(821,2072666),(826,119857237434461),(827,9187564045425672847533),(832,3547447),(836,1540340479873966102),(840,3547457),(841,1288077325875011610),(843,7896138818633998917771),(847,477427745224744970),(851,3514703),(865,3514715),(871,3514721),(872,15100805209),(876,3449191),(877,3416427),(888,7261399777570449922909246547361830),(897,3449203),(902,8892389088408227872910),(904,968387731553083438),(912,139103321710745),(918,76473745654661373983580336),(924,1558366973212639306),(931,614088989948012807706387939480),(951,28724166703),(966,9298167939323516395550),(983,1121523865665069209),(1010,87421309050966),(1069,118761685901447),(1081,7933032297433958334598),(1091,13892804747),(1092,3547423),(1094,131956025860186),(1099,13892698183),(1101,1966304),(1111,1657391190910009385),(1118,123709823656089),(1120,1044962122311065775),(1125,968361891486441614),(1126,932341340871843994),(1140,87421711769734),(1143,136353804386393),(1149,614085967264501865862002835606),(1151,27180015700),(1155,968387731083485319),(1158,120407194820742),(1175,3514655),(1176,1121530462063755417),(1180,720663362091032723),(1181,9298244509316563935374),(1184,932341340804694166),(1193,139103322177736),(1195,9335174030110500782264),(1202,139103322169504),(1204,139104395829424),(1208,7969961814927749578899),(1216,1040432130981970062),(1235,117657945514073),(1237,1135030266030686301),(1250,968361341596418201),(1251,864792845160399020),(1252,8486484158686758821927),(1262,1918659564040838266886),(1277,113813010899103),(1278,13208332681418425950255),(1281,1441218405574565935),(1293,828762947891486858),(1294,1121528813870399654),(1311,1013428127551553686),(1313,8486326530506415587462),(1324,136904298930380),(1341,136904298913952),(1342,106115020226720),(1357,119857236664347),(1368,1121520016703504534),(1371,13356005721448725102666),(1372,136905372786864),(1380,1040449725517127830),(1385,69823399006950930005614726),(1386,1035925232752582790),(1394,139103321989273),(1395,3514711),(1401,1121530462130856089),(1403,1013416031648391321),(1406,8486475169637500305608),(1408,1035945575932575944),(1410,136904298954967),(1418,1121523315976634537),(1420,1121523315976364201),(1423,1121530463808970968),(1431,136905372827879),(1435,1035948325181448397),(1442,1842040971433844776),(1444,26297235985448724523532298),(1445,100615985488010),(1455,127000640020519),(1456,119857237680263),(1466,106115489857593),(1471,8486466158039527440518),(1482,8855306451275415355552),(1485,136903694131257),(1491,972895731106177177),(1502,127008761258150),(1506,9335137988668561154249),(1513,1135039612953878729),(1519,8560329705972183711912),(1524,1121528812594921645),(1525,136903762043084),(1535,1139547610493149365),(1544,864788446912536744),(1546,1121520016703463627),(1554,136904768422005),(1556,1035947225669820618),(1557,972895731307503763),(1559,1121515068766748853),(1569,1135039612953886923),(1573,9298280541963685626060),(1595,12618090910408166268950),(1599,34760011924705551143452694),(1612,139104932864160),(1624,824246703410585742),(1636,123709555277981),(1645,9187564045425740357849),(1648,113812742463647),(1649,1139516820744831129),(1652,1657391190910009447),(1667,132506990272685),(1670,136904298455193),(1671,1925234),(1678,113810125013131),(1682,1966286),(1686,1121528813870129327),(1689,127007485845639),(1692,1040455773166624934),(1696,1835121),(1715,1035947225669755014),(1719,136905372827849),(1720,1687665),(1726,788217906391597191),(1727,788217906391621767),(1732,1687649),(1733,1135026963334570077),(1743,64987511270063823201181838),(1750,1835214),(1768,69520060742900351029821599),(1771,1135028616763613340),(1780,1062978720112394410),(1786,113260301656094),(1797,1121523315976298665),(1802,136349643120727),(1813,1058466322848276639),(1829,1085473625149415592),(1830,132504104632497),(1832,8597218683924583137414),(1838,123709488201888),(1839,1008925627905581208),(1872,123709756735691),(1889,1121530463808970936),(1895,113811198722191),(1900,7637780809464249835658),(1918,37783211917454912755327005),(1937,1085495066498539680),(1953,136901614297260),(1959,1139543212782157992),(1964,117658348617751),(1975,828762948831068275),(2000,136904298823840),(2001,136904298946720),(2002,136904298463389),(2025,8892375584756506886304),(2039,1121528813870317752),(2047,1121498023584923801),(2053,1139547611097522381),(2056,98967926169768),(2064,981870491076804751),(2066,136349643186265)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2399940 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x1f1469981931a71 0xde408f801305a6 0x4e26a87c70f92 0x3744d382b11729) (w 0x101c1d98323162a 0x1f240e8812b0026 0x310c1c04013800a 0x1f2c4fe84f30632)) (q (w 0x28206cc3d301b2 0xe5c3e780d9019a 0x1cc0e887c90026 0x1b6400780050f2a) (w 0x1606480530382 0x221c00640139a1e 0x3a60748073919a 0x32095c00508e9))) (q (q (w 0xee46684210076 0x1e543e5817b0591 0x61c31c800f0076 0x4c09580a10077) (w 0x2e52050c0530192 0x94c20382b10566 0x3f4a099c88d0412 0x4cc1d080d10a06)) (q (w 0x2843e48073024e 0x14009812b0076 0x2a002c0530192 0x2a009c12508fe) (w 0x14e0928055033e 0x82c020818504d5 0x143d4404180ae 0x37c03c4005801e)))) (q (q (q (w 0x101c5cd813680ab 0x11ac0b4817b0346 0x1f0c3ea87cb0e82 0x1ce0c3868100fa) (w 0x140c791828902dd 0x3744185407981a2 0xc22050c00f0416 0x82c0508a7d0516)) (q (w 0x160028dac8143 0x37e0598ce302dd 0x232a092d025023d 0x62a095c1052042) (w 0x1e52099c741204a 0x66411e414193f6 0x1f4a0acc73d0f1e 0x26aa014c7410052))) (q (q (w 0x72436781f90bc2 0x5340998d0e82bb 0x4ce2ec80050192 0x13cc201817b03f5) (w 0x8c2e780bb0f2a 0x1f1c0cf85930016 0x11f42f081cb0236 0x1d7c4d387cb082e)) (q (w 0x14642b087d50e82 0x1f438f81c90d9e 0x57420381c10db2 0x3240a4814d1136) (w 0x8e09985d9000a 0x1e5409b80731391 0x4f42e9870d04ee 0x100c1e785bf011a))))) (q (q (q (q (w 0x1a042038afd05ea 0x14640078187003a 0x10440028149029a 0x3242f080550672) (w 0x176444d81330242 0xe4415340558046 0x5340118055003a 0x176400280c90292)) (q (w 0x4545ef401d9a1e 0x4cc2818d2d0762 0x3c00e8d0f0bb2 0x176c092401d9136) (w 0x6ca011c89b01ba 0x5340114055801e 0x8e00280c90292 0x3c06c80550f29))) (q (q (w 0x32444d81c10db2 0x98202ac01d0046 0x1ce3ea875f204a 0x140648149029a) (w 0x8ac10940bb8046 0x5bc024820d17d2 0x16e4217800f134e 0xabc6c5813b080e)) (q (w 0x53444d80550176 0x8c00280c90292 0x56415740499b12 0x1e3423e875902a6) (w 0x1e44002878f0146 0x15600180490046 0x140c21a8e4d1571 0x12402a80a380c2)))) (q (q (q (w 0xc6fa889b003a 0x534011807280ab 0x1600280550292 0x184281843505a9) (w 0x12444d81ed000a 0x2332002c7c9003a 0x252009c01316c2 0x3240a88ae50da2)) (q (w 0x8e4778094803b 0x30200ec01d0009 0x54464c404981da 0x1d0404e803480ab) (w 0x7402a80c880c3 0x2dd42ae401d800a 0x1f4c12f84f50576 0x1f2c02ac7cf0faa))) (q (q (w 0x1f1c03e86f50e1e 0x1ce064815102ae 0x1bd4011849100a9 0x5443e3807d0e1e) (w 0x343c06480730f96 0x8e00e85e1000a 0x33a202ac1510881 0x1e1c3c8878f065a)) (q (w 0x1f437a80030f16 0x2560bb88bc80e7 0x3c039815101d1 0x7400280231a4a) (w 0x4c00a8794803b 0x54400783730bc2 0x54401d8d250192 0x1400e8d250192)))))) (q (q (q (q (q (w 0x7610581b88027 0x54426183e11cb9 0x760a8801c8047 0x9d201dc05b0f29) (w 0x1f1401d88bd07c2 0x740c380230d02 0x4c00280c90f96 0xee040809e8047)) (q (w 0x4142138077174d 0x1f3202dc1510256 0x6747d0407382fa 0x3b436182b4813f) (w 0x27c1a681c90f8e 0x11940778a7b0f8a 0x742618fa31a1e 0x1f2a00ec0c902a2))) (q (q (w 0x1e543e287c300e6 0xec06880a114f6 0x7600e80c902a2 0x4e00280130046) (w 0x1d7a011c0e50fa5 0x23bc011403b8922 0xb142a140238f8a 0x18c10d827b0ebe)) (q (w 0x81c04c84fb08ca 0x165414384070832 0x1f3c3ea87d30316 0x1f438f870f0bb2) (w 0x15602a87411a1e 0x102c0b0825518ed 0x47411a84cb0da6 0x1f4c3e385950206)))) (q (q (q (w 0x72457387cf0faa 0x146426a80550f8a 0x1562ec8d0f0bc2 0x1e52031c1bb0f29) (w 0x78c108407383fe 0x27e10087948133 0x1e52050c18d0f29 0x7cc3ca404b8096)) (q (w 0x13e02787948177 0x65202bc0570f29 0x1a5c3ca40d183c6 0x3760f189c681b3) (w 0x290a072c1e30665 0x241c3ca40e983c6 0x41667087948207 0x1e5208ecd7f0f29))) (q (q (w 0x25043ca41259d9e 0x4ce76c87948257 0x1e520a4c9810f29 0x23043ca414d8a26) (w 0x55e0f183c882a7 0x3c20acc1f70f29 0x78c27840f183c6 0x5961ce879482bb)) (q (w 0x1e520b5c1e315a5 0x78c56a4097812e 0x3360f180cc82e3 0x30420bbce0b0f29) (w 0x1c343ca417d83c6 0x6360f18580830b 0x1e520c9c2170f29 0xcfc3ca41958bd6))))) (q (q (q (q (w 0x40608087948333 0x1e520d1c1e10f29 0xe43ca41318262 0x63e0c787948073) (w 0x1e520d9c2490f29 0x11fc3ca41b5836e 0x6e61798794836f 0x1e520ddcd070f29)) (q (w 0x1c3ca41bf9afa 0x70e7158794800f 0x1e52020c0410f29 0x8dc3ca4135826a) (w 0x7861dc879483b7 0x1e52006c00d0f29 0xe3c3ca41138226 0x14e029879483c7))) (q (q (w 0x6ba034c0690f29 0x12409f41af873e 0x3c00287a88093 0x8c04080d4800b) (w 0x7442628fa3012a 0x17840648151055e 0x2772040c013000a 0x5e40b981c5043a)) (q (w 0x3dc09b816f035e 0x9dc154809d01ea 0x1d7c0498741066a 0x1f141b983b101de) (w 0x1f543e3859b00aa 0x61c34081c90d86 0x3242ec815100a6 0x20400280131a1e)))) (q (q (q (w 0x31dc12b816080a7 0x2b9c3ea87c70fa6 0x1f14203810d0392 0x166c03c84c50082) (w 0x3240a885d900a6 0x1468781870c72 0x1d1a020c0810026 0x1c8464c83e301aa)) (q (w 0x11d40e881510102 0x1400980410192 0x204020853f00a7 0xb1c45781668127) (w 0x11a416888ff0b3e 0x12443af8675081e 0x32a04ac539000a 0x3854014824316be))) (q (q (w 0x38a014c7d30e82 0x914125800b0152 0x91c0b7804d15ee 0x2543e781ed0746) (w 0x1f4c01488bd004a 0x1f3400287d502a2 0xe6c11c8688804b 0x14e404e83950986)) (q (w 0x3bc3e786750e82 0x942dd807906e6 0x1c3c38f8ae70d02 0x1f40e481870dea) (w 0x1f3404981270f8a 0x54402080810faa 0x14c00280130192 0x2bdc7258308804b))))))) (q (q (q (q (q (q (w 0x1f543e9825d0576 0x119400281510166 0x343c02a85d9117a 0x1060648013000a) (w 0x62c23284190395 0x1f4c3a085950986 0x1c7c2b085190faa 0x343c02a85d900fa)) (q (w 0x324009800502a2 0xa4c00240418082 0x13041a4873880a7 0x1bc18e840d043e) (w 0x27416783ed035e 0x1d0402987c5073e 0x54401287c70f86 0x7243618ae7000a))) (q (q (w 0x10468785e11a1a 0x3492020c0050192 0x37c0114053804a 0x5444b2847503de) (w 0x8e02980050192 0x3d41be838d1691 0xd2c00f801b01ee 0x16c3e3875f0f8a)) (q (w 0x72435381a90922 0xc3bd81510f86 0x544048401b800a 0x4c0118bd30ef6) (w 0x14020800300a6 0x14fc014808e803f 0x1f340a8801b003e 0x1c3c012877b0faa)))) (q (q (q (w 0x1a040e48ae700fa 0x8c0028003030e 0x72001c0130082 0x1402080530146) (w 0xe00787a90006 0x1dea002c2190209 0x1f02007c003005e 0x6e22980138006)) (q (w 0xc16f401d8fa6 0x1d0413f8026803f 0xbaa012c4910047 0xa0a014c0030462) (w 0xa44497802914f6 0x17643ea87cf0ef6 0xa6009801d1136 0x9fc020cd0d0e81))) (q (q (w 0x226c00e802700a7 0xa601480558026 0xb8202dc14b1f49 0xaac4b8406f84fe) (w 0x5bc042806f0e82 0x65c38881310016 0x61c06d8a9b10b6 0x1f540b484070026)) (q (w 0x17842ec807b0f8e 0x743e482510ef6 0x3ec34f406f8052 0xe7c3498409028a) (w 0x1f540b4806f0f8a 0x1dec2f087c70bb2 0x22241bc85190f92 0x61c3bd8011030e))))) (q (q (q (q (w 0x31fc3f2406f8026 0xd1c04684b90016 0x4140a0812b0632 0x1f1c034846b01da) (w 0x72436181b70386 0xb0a034c5d90faa 0xc641d784dd09e6 0x5d420184010016)) (q (w 0x1b640c386810236 0x10241a740798382 0x1e43e2839f0182 0x11ac0b48407033e) (w 0x1a42f0817b0f8e 0x9443e487cb0faa 0x742ec83790a32 0x44a034cd0f00de))) (q (q (w 0x1be1ae804f00c6 0x152c1a981590ad9 0x269c04e80b480f3 0x2063e487c50e82) (w 0x2fac0058c2b062d 0x1f1a042c1030242 0x21e3e487d5010e 0x2a6c00180650f81)) (q (w 0xc5c1ec85d304ee 0x176417f877b1992 0x178403c8a59097e 0x19600e802900d2) (w 0x23e25c8b610311 0x375c04780850675 0x1784032805b020a 0x12fc2ec825100de)))) (q (q (q (w 0x1a400e807914b2 0x19600a8d0f0052 0x1f043ea81390ebd 0x36b2037c00300d3) (w 0x4842d0408580ca 0x754038408f8bb2 0x1dec0a7814b0e82 0xc60018fa30062)) (q (w 0x1dec33a814f0091 0x18404680a70922 0x1f5401887c7006a 0xa404787c50bb2) (w 0x2b9c009808500ca 0xa6687801d0392 0x23a2018c03d0281 0xd60a389c5023a))) (q (q (w 0xe408e89390015 0x309410a4039828e 0x1f1c013839f04ee 0x126083812a807b) (w 0x10cc7f782b31ffd 0x17842ec808100c3 0x7444d823b033a 0x45418640658052)) (q (w 0x176401480030212 0x196032801d1136 0xa400e81d91135 0x3bf43af406580ca) (w 0x1d041e184910b26 0x1f0400e827704fe 0x10c43a040818006 0x29c040812d0922)))))) (q (q (q (q (q (w 0x17643ea80030f82 0x1f142f087c7073e 0xa400e806501d6 0x1f0403880408103) (w 0x10600e80650006 0x14e00180530f81 0x1dec02d81d50081 0x1942ec80030102)) (q (w 0x12fa020cd25003a 0x140c66d85d906ea 0x194020801d0052 0xaf40e340299a1e) (w 0xb3455b802d008a 0x88c2ed802d8faa 0xf4c3e687c10f9e 0x1f434380030f96))) (q (q (w 0x106014805f0db6 0x1f0406780251535 0x1c8401140258006 0x1f0402080250ef6) (w 0x88c016889b0006 0xf4c3e687c10f9e 0x1f434380030f96 0x54014805f0db6)) (q (w 0xbc0758d708047 0x75413640258006 0x9fc3a084910786 0x1f5400187c104ee) (w 0x94141402d804e 0x8c3e7877b1136 0x8e02a81871112 0x460c380110ef5)))) (q (q (q (w 0x1f02011c02308e9 0x1f3c29c8003005a 0x1f438f87d50f9a 0x1f3c00e8d410052) (w 0x40400640238046 0xb9c013400d8296 0x176c2a8831e804b 0x5bc16b85af0c02)) (q (w 0x101c09d846500f6 0x7bc014800303ae 0x1f246d68023003a 0x362411d8398805b) (w 0x1f2400e80230ef6 0xe428887408083 0xc3e0802d0082 0xafc022402d8f92))) (q (q (w 0x11d41e9801f05ce 0x1f2c0e086d90e06 0x16ec2f285610052 0x8c00187c1003a) (w 0x2c7a020c02d0ebe 0x5dc203816f0b5e 0x11d42ed81d1023e 0x7bc014802d0082)) (q (w 0xca2016c01d0046 0xf4c01240418362 0x16ec2f280230ac2 0x1040e087030db2) (w 0x1f2c00e81870c72 0xa43e680030f82 0xc9c1db402588ea 0x9428180cd03a2))))) (q (q (q (q (w 0x94400187c1005a 0x9600e80230052 0x124402282bf0ebd 0x7c13f82e70e82) (w 0xc3e083d30f96 0x179401185610052 0x1c0c36c80250b76 0xb623a801d0382)) (q (w 0x402c52c806105d9 0xc012802d0a06 0x7401181ef04a2 0x409401a82e4804b) (w 0x1f4c0af87c901ae 0x1dec01282510006 0x1f4a016c003005e 0xb400187c11406))) (q (q (w 0xe4a016c07d0d0e 0x5b201ac1871112 0x5fc3168621043e 0x59c31486e10a02) (w 0x7a415e82c1168a 0x70436c807d0d0e 0x164c498828280ab 0x1c0c0c388890af2)) (q (w 0x954087405f8382 0x9dc13f874100be 0x1dec111803500aa 0x222403e86870ac2) (w 0x8c01685bb030e 0xf4c00187c10f9a 0x943ea87cb0052 0x1d0401c82ea80bf)))) (q (q (q (w 0x1f0402f802704fe 0x1bc202fc0250006 0x104013827904fa 0x1f041e987cb02f6) (w 0x8c2b080030f9a 0x70436c81870c72 0xb42dd805f0052 0x88c01a8054805b)) (q (w 0x1f434380230ac2 0x943ea80290f9a 0xd6001802f0b76 0xd413f80fd0e81) (w 0x9400983d30f96 0xb4001877b0052 0x10602d82ea806b 0xb40018035039a))) (q (q (w 0x2fa2016c013004a 0x24c41cc4035840a 0x1ec01a816f0356 0x1f0413f87410336) (w 0x8c016801f04ee 0x60a02ac003005e 0xe481282250bd2 0x1f4c0d680f303aa)) (q (w 0x1f0403e868704a2 0x1f2401287d50006 0x1ec00481928073 0x5bc11387408013) (w 0x1ec00482050a22 0xabc3e38169080e 0x1f2402a877b0072 0xc3e0802d04a2)))))))) (q (q (q (q (q (q (q (w 0x2601180250faa 0x1a1c0f483bd03a9 0xc3e0802500fa 0x75403384be805b) (w 0x1d0424884390786 0xbc016827704fe 0xc3e0807d0e3e 0x7a2016c0250faa)) (q (w 0x1f4c02d81d500a6 0x24016877b0036 0x1f04012807d0d0e 0x312a004c0150006) (w 0x101c1c14015966e 0x7c13b827d1fde 0x4c01287d50f92 0x6e004801d0046))) (q (q (w 0x4a200fc3510709 0x6cc012c0270872 0x9440e880cd1572 0x2400d8013003a) (w 0x172014c0230052 0x2400e8029004a 0x2600d80130046 0x6640ed401b8f52)) (q (w 0x8e1d28336803b 0xa605080258292 0xae45a580490015 0xbe0da8194805b) (w 0x18c808829903c1 0x28409a814900e6 0x3d641f38ac88073 0xa943bd82b7011a)))) (q (q (q (w 0xe402781e104ee 0x15c011809e8073 0x1260cc81428047 0x109418384a306e1) (w 0x14c01d8f5880a7 0x1f1c0058051018e 0x17642f081650ef6 0x226c00d8007001e)) (q (w 0x2943e0403b9a1e 0x176403440538006 0x226c02b84550006 0xee01d801b0332) (w 0x602024c0570091 0x305419d405594b2 0xe1c1c280550622 0x15601d80191136))) (q (q (w 0x17e05e83b51561 0x14fc1c2847b1d41 0x15644d803b00aa 0x55424b8b051eb1) (w 0x326406380510ebe 0xc1c4a940618ef6 0x1843354063884a 0x2a030c00f1136)) (q (w 0xc9c1784065809e 0xc3e687c10f96 0x2cdc52c81c10db2 0x18429f806500be) (w 0x6444d800f00aa 0x14a02fc03b0036 0x1c8400d805700aa 0x1fa030c89b00be))))) (q (q (q (q (w 0x15403081d5008a 0xc02f8057001a 0x15601d801b1136 0x17541c384251acd) (w 0x9c132827709e6 0x1f043e787d50a72 0x1f437a80030f9a 0xec44d84750032)) (q (w 0x17e00d8055001e 0x13c00c80590015 0xab42488f5880b3 0x61c444877b00a2) (w 0xec157805f00b2 0x16644d801b00aa 0x1fa202fc23f10e5 0x11414e87e104e2))) (q (q (w 0x2bc2c981870d22 0x4ac04f803304d2 0xe140a68887007e 0x3401681d500be) (w 0x15423a805900ae 0x226c001801b0032 0xe4687400d8076 0x284003843f001e)) (q (w 0x72019c00d0036 0x34019801d80ae 0x56c26240338036 0x78415285cd1992) (w 0x7440148153009e 0x6c01980190006 0x3444d800f05b6 0x1bd416080888053)))) (q (q (q (w 0x1f429c804505c2 0x1f343e787d5030e 0xa423a843f09aa 0xcc006800f0b76) (w 0x28401980230036 0xc5a006c00d0036 0x8e0908beb185e 0xd1c14b89a707e9)) (q (w 0x5941c2839f0016 0x61414c80230f8a 0x11ac09a8079002e 0x1f5400685e10f8e) (w 0xc5a014c01b0bb2 0xce0908beb0946 0x6ec4d3829702dd 0x11ac1a3852907ea))) (q (q (w 0x17643ea85e10f8e 0x30a417f8b008073 0xcc3e2839f0072 0x1f1c014804f0016) (w 0x1e42ec80170f92 0x3400785e1026a 0xf5418b40298036 0x39446b785d10baa)) (q (w 0xa6401183850a52 0x1e42ec8017030a 0x73c04180e68047 0x10cc57982970156) (w 0x48c18b4039854a 0x3e8417f84bf1992 0x176403c802914b2 0x6c0068003001e)))))) (q (q (q (q (q (w 0xb5c24c829e8053 0x4d4014811f063e 0xc0eb8bc5080e 0x3400d800f0bb6) (w 0xfe00c81168077 0x5bc1aa80f90015 0x77420f8035070a 0xfe00c800d007e)) (q (w 0x15a405d85cd006d 0xfc39684570aa2 0x2f1401d8063063e 0x6400181d70bb6) (w 0x3c09a800d0052 0xcc5bf40378036 0x14fc15c800b1276 0x64006800f006e))) (q (q (w 0x14fc00f801b0052 0x14200fc029006e 0xcc01dc77b1eb2 0x3e40b740398072) (w 0xe418a8015006a 0x14fc09a801f024a 0x340078029006e 0x3400280158036)) (q (w 0x6400087c8800b 0x158c20e85688003 0xd8c04b8d1d0756 0x41c281050536) (w 0x340028019005a 0x600a80570036 0x12400580ad03bd 0xdec19283170256)))) (q (q (q (w 0xc406280570332 0x1f52002c1990256 0x70c3e487c7078a 0x23ea00cc0150002) (w 0xc9403b83151b3e 0xdec00580050266 0x15c0018019018a 0x66409580310386)) (q (w 0x462002c01b002a 0x28fc6b3833b0626 0x1c1c2810506a6 0x66409581c3000a) (w 0x400a80570036 0x15c006800103d6 0xfc14a4001802a 0x4d401680230a7e))) (q (q (w 0x5402b8001002e 0x600d800d06f2 0x25c0b78205005d 0x8b41af4005801a) (w 0xd403d816e800f 0xabc0238229000e 0x11c002800b1a1e 0x1600b8d0f055e)) (q (w 0x6c0068001001e 0x11d468781ea800f 0x1c0028057001a 0x600d800d0002) (w 0x400d801d001d 0xcdc02b800e800b 0x74469c8bbd01b2 0x6c00080a1000a))))) (q (q (q (q (w 0x7441028676800b 0x6e409a8a1d02de 0x4050800d000a 0x15c01240058036) (w 0x140508d0f001e 0x3d0a003c01b0002 0x140d1800703b2 0x6006801b0002)) (q (w 0x1605c822901d1 0x61c02980b105c5 0x6c009800f000f 0x2e4171400d8002) (w 0xc00387c0802b 0x660e880cc800f 0x4600980110001 0xbfa00ecc430709))) (q (q (w 0xde4303843b05d2 0x8e05c8304803f 0x37a2012c4090d3d 0x152c127856d02fa) (w 0x30c072803306a6 0x5c00080030476 0x340088d0f0bb2 0x5a401580248053)) (q (w 0x1f1c043846b0182 0x178428c83790faa 0x343c01487c50bb2 0x963e4889b0036) (w 0x58c02181110131 0x574036807512d2 0x39407480f106b6 0xc06180b7083e)))) (q (q (q (w 0xde414a80170002 0xae0088475001a 0x5c472f82a51435 0xac396831f08ae) (w 0x2f1401280170002 0x442ed8379052a 0xae44d800d0036 0x140c58c8bff05a9)) (q (w 0x226c23a81d10056 0xae012800d0036 0x14fc15c80170015 0x5400d8025001a) (w 0x6c00081870026 0x17a00ac02b0022 0x115c005402d802e 0x540168331002e))) (q (q (w 0x34008889b0036 0x5c0088001000a 0x1600a800d0036 0x5c005804d0039) (w 0x6c008802b004a 0x3444d80050a06 0xbec15182d4803b 0xabc0238005003a)) (q (w 0x6c008889b002a 0x102002c025001a 0x4c008800d0006 0x7600285d9002b) (w 0x694061803d0f89 0x3dbc0ab80e50572 0xf4c13b80230016 0x4c000800305be))))))) (q (q (q (q (q (w 0x6c00b8011003a 0x3400d809b001a 0x7400a8004803b 0x155c02d81d4802b) (w 0xc009801d8f9e 0x1423a80110002 0x5600a8025801a 0x79406882a11435)) (q (w 0xa40ea819d14b2 0x400185d9033e 0x44009801700b6 0x1400a800d0036) (w 0xe1c09e82e28053 0xa541f180631ace 0x4014853f030e 0xde400f8013002e))) (q (q (w 0x54006801b0022 0x173450d401f800a 0x166462184bf02e2 0xb4580845705ba) (w 0x11d468782af0662 0x5400f801b002e 0x3400280110002 0x4001801c802b)) (q (w 0x4c00680050022 0x13444b80d2803b 0x1c84335800b0e82 0x5c00e80270046) (w 0x2b9c00980110036 0x1f1400080030ede 0x34002801501d6 0x2c6404c4011804a)))) (q (q (q (w 0x400181d10032 0x1455c81fd03b2 0x16008800d002a 0x3b0c0d081e71439) (w 0x2ae400280dd0132 0xc00a801103b2 0x63a000c00d0002 0xfcc06182cb121a)) (q (w 0x78c061836d0142 0x43e140058002 0x460008d24801b 0x40400580bf037d) (w 0xdb2005c14b01fe 0x63414683f30042 0x36b200ac0010186 0x255c17540178002))) (q (q (w 0x1244001801b054a 0x5c00984390022 0x14341ba4019801e 0x2c142d081d3092e) (w 0x7621280110002 0x3c001815b1f45 0x222400b8019055a 0x3c00b801d030e)) (q (w 0x7400c803a803b 0x1dbc49782f88033 0x1dea00ec0010006 0x4c40b740198032) (w 0x6e4050813503a2 0x44281801b02a6 0x7947a78b2e803f 0x140c5ff900b14b2))))) (q (q (q (q (w 0x840458b048043 0x6400880170036 0x743e24023801e 0x7c00d87af0046) (w 0x4400c800f0a06 0x11243d44023802e 0x764004807b02de 0x1f1400e800f0022)) (q (w 0x8c02e84250872 0x4400c800f002e 0x4c00182f68013 0x3e0048017034e) (w 0x2e00b800b0011 0x1ac013827701c5 0x644658804b0216 0x29400480b1029e))) (q (q (w 0x5c00d800b0026 0x2400d8007001e 0x2e01a816e800f 0x24003805b002d) (w 0x3e4251800a8033 0x4d40088005084a 0x1600380090036 0x1f1a005c01900dd)) (q (w 0x2c2ec801d825e 0x14007800d0f8a 0x16003801f002e 0x2400a801d0f89) (w 0x3c2ec800d0036 0xc00982eb000a 0x58c0b5400b8032 0x6c18180b70006)))) (q (q (w 0x1c00c80050016 0x38417540058012 0x4400080030026 0x2ac421281bc8003) (w 0x406180050042 0x64005801b0022 0x1a423a8009000e 0x1c004801700b6)) (w 0x6 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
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
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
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
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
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
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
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
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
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
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h6 h7 h8 h16 h24 h29 h55 h59 h93 h95 h125 h128 h136
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u7 := negOk (f:=f) (i:=7) (fun eq => h7 ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u136 := negOk (f:=f) (i:=136) (fun eq => h136 ((endpointIff z 7 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u4 := (R (R (R (R u8 (R (R Z374 u6 6) u7 7) 8) u16 16) u24 24) u136 136)
  have u40 := (R (R (R (R u8 (R (R Z377 u6 6) u7 7) 8) u16 16) u24 24) u136 136)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u36 := (R u40 (R u34 (R u4 Z1812 4) 34) 40)
  have u104 := (R u40 Z2011 40)
  have u61 := (R u125 Z3124 125)
  have u63 := Z3230
  have u127 := Z3231
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3985 u29 29) u93 93)
  have u81 := (R (R Z3986 u29 29) u93 93)
  have u33 := (R (R Z4051 u29 29) u93 93)
  have u97 := (R (R Z4052 u29 29) u93 93)
  have u50 := (R (R Z4057 u29 29) u93 93)
  have u114 := (R (R Z4058 u29 29) u93 93)
  have u68 := (R u4 Z141 4)
  have good : Claims4 f s2399940 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4118,(R u1 Z8 1),(R u1 Z8 1)⟩,(R (R Z1181 u95 95) u119 119),(R (R Z2219 u111 111) u123 123),(R Z3229 u128 128)⟩,⟨Z472,Z1401,Z2349,Z3579⟩,⟨Z646,Z1646,(R (R Z2673 u36 36) u50 50),Z3835⟩,⟨(R Z938 u17 17),(R (R (R Z2005 u104 104) u111 111) u119 119),(R u125 Z2944 125),Z3970⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4138,(R u65 Z130 65),(R u65 Z130 65)⟩,(R (R Z1256 u17 17) u29 29),Z2253,Z3317⟩,⟨Z525,Z1428,Z2379,Z3682⟩,⟨Z719,(R (R Z1768 u33 33) u36 36),(R (R Z2722 u55 55) u61 61),Z3874⟩,⟨(R u82 Z997 82),Z2077,(R Z2989 u50 50),Z4030⟩⟩,⟨⟨⟨Z281,Z4167,Z281,Z281⟩,(R u82 Z1322 82),Z2275,Z3445⟩,⟨Z556,Z1515,(R (R Z2484 u111 111) u128 128),Z3738⟩,⟨(R (R Z774 u95 95) u111 111),(R u98 Z1828 98),Z2767,(R (R Z3924 u29 29) u93 93)⟩,⟨(R (R Z1074 u81 81) u93 93),(R Z2116 u97 97),(R Z3093 u59 59),(R (R Z4050 u29 29) u93 93)⟩⟩,⟨⟨(R u1 Z417 1),(R Z1367 u59 59),(R u125 Z2322 125),Z3524⟩,⟨Z610,(R u63 Z1560 63),Z2624,Z3800⟩,⟨(R Z828 u72 72),(R Z1901 u97 97),Z2859,Z3946⟩,⟨Z1126,Z2171,(R u127 (R u125 Z3164 125) 127),Z4074⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4122,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1215,Z2224,(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63)⟩,⟨(R Z509 u66 66),Z1407,Z2359,Z3615⟩,⟨Z659,(R (R Z1656 u95 95) u128 128),Z2681,Z3847⟩,⟨Z952,(R (R Z2010 u111 111) u119 119),(R u125 Z2955 125),Z3976⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4154,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1277,Z2257,Z3323⟩,⟨Z539,Z1433,(R u63 Z2390 63),Z3697⟩,⟨Z723,Z1779,(R u125 Z2734 125),Z3879⟩,⟨(R u82 Z1009 82),(R Z2088 u33 33),Z2995,(R (R Z4034 u29 29) u93 93)⟩⟩,⟨⟨(R (R Z296 u66 66) u72 72),(R u82 Z1329 82),(R Z2297 u61 61),Z3462⟩,⟨Z560,(R Z1522 u29 29),Z2499,Z3758⟩,⟨Z806,Z1854,Z2781,Z3930⟩,⟨(R u18 Z1083 18),(R u34 Z2131 34),Z3112,(R (R Z4056 u29 29) u93 93)⟩⟩,⟨⟨(R u65 Z434 65),Z1381,Z2331,Z3539⟩,⟨(R Z616 u68 68),(R u63 Z1572 63),(R (R Z2642 u119 119) u123 123),Z3806⟩,⟨(R u82 Z906 82),(R u40 (R u34 Z1916 34) 40),(R (R (R Z2906 u104 104) u119 119) u128 128),Z3952⟩,⟨(R (R (R Z1153 u7 7) u24 24) u55 55),(R Z2191 u59 59),Z3196,Z4078⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4128,(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z1229 u72 72),Z2230,(R u63 Z3268 63)⟩,⟨Z515,Z1413,Z2368,Z3619⟩,⟨Z681,(R u98 Z1735 98),Z2693,Z3859⟩,⟨Z963,(R u40 (R u8 Z2020 8) 40),(R Z2962 u123 123),Z3980⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4158,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1288,Z2262,Z3328⟩,⟨Z544,Z1439,(R u63 Z2398 63),Z3718⟩,⟨(R Z747 u16 16),Z1790,(R u125 Z2744 125),Z3883⟩,⟨Z1027,Z2100,Z3007,Z4040⟩⟩,⟨⟨Z343,Z1341,Z2307,Z3467⟩,⟨(R u4 Z573 4),Z1541,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3763⟩,⟨Z813,Z1880,Z2793,Z3936⟩,⟨(R u82 Z1107 82),(R u98 Z2152 98),(R (R Z3119 u123 123) u128 128),(R (R Z4062 u29 29) u93 93)⟩⟩,⟨⟨(R u65 Z446 65),(R Z1391 u123 123),Z2336,Z3553⟩,⟨Z620,(R (R Z1627 u16 16) u24 24),(R (R Z2646 u119 119) u123 123),Z3817⟩,⟨Z917,(R u98 Z1938 98),(R (R Z2911 u104 104) u128 128),Z3958⟩,⟨Z1158,(R Z2195 u59 59),(R Z3201 u61 61),Z4108⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z4132,(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z1234 u72 72),Z2239,(R u63 Z3272 63)⟩,⟨Z520,Z1424,Z2374,Z3641⟩,⟨Z701,Z1746,Z2700,Z3864⟩,⟨(R Z969 u81 81),Z2064,Z2969,Z4024⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4163,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u18 Z1306 18),Z2268,Z3339⟩,⟨Z550,Z1446,Z2435,Z3724⟩,⟨Z751,(R Z1795 u97 97),Z2755,Z3891⟩,⟨Z1053,(R Z2111 u97 97),(R Z3017 u114 114),Z4046⟩⟩,⟨⟨(R Z347 u72 72),Z1355,Z2311,Z3495⟩,⟨Z597,(R Z1548 u93 93),(R (R Z2615 u55 55) u59 59),Z3787⟩,⟨Z822,Z1892,(R Z2800 u114 114),Z3940⟩,⟨(R u82 Z1115 82),(R u98 Z2160 98),(R u127 (R u125 Z3152 125) 127),Z4068⟩⟩,⟨⟨(R u65 Z452 65),Z1395,Z2341,Z3572⟩,⟨Z631,(R (R Z1631 u16 16) u24 24),Z2656,Z3828⟩,⟨Z934,Z1958,(R (R Z2934 u59 59) u61 61),Z3964⟩,⟨(R (R Z1177 u95 95) u119 119),Z2205,(R u125 Z3211 125),Z4112⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z4119,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,Z1210,(R (R Z2221 u111 111) u123 123),(R u63 Z3235 63)⟩,⟨Z489,Z1402,Z2356,Z3602⟩,⟨Z651,Z1649,Z2678,Z3837⟩,⟨Z948,(R (R Z2006 u104 104) u111 111),(R u125 Z2945 125),Z3971⟩⟩,⟨⟨⟨(R u8 (R u4 Z146 4) 8),Z4139,(R u8 (R u4 Z146 4) 8),(R u8 (R u4 Z146 4) 8)⟩,(R (R Z1260 u17 17) u29 29),Z2254,Z3318⟩,⟨Z529,Z1429,Z2380,Z3683⟩,⟨Z720,(R (R Z1769 u33 33) u36 36),(R (R Z2724 u55 55) u61 61),Z3875⟩,⟨(R u82 Z998 82),Z2080,(R Z2991 u50 50),Z4031⟩⟩,⟨⟨Z293,(R u82 Z1323 82),Z2276,Z3452⟩,⟨Z557,Z1516,(R (R (R Z2485 u104 104) u111 111) u128 128),Z3739⟩,⟨(R (R Z775 u95 95) u111 111),(R u98 Z1839 98),Z2768,Z3925⟩,⟨(R (R Z1075 u81 81) u93 93),(R u34 Z2119 34),(R Z3094 u59 59),(R (R Z4053 u29 29) u93 93)⟩⟩,⟨⟨(R u1 Z421 1),Z1369,(R Z2324 u111 111),Z3528⟩,⟨(R Z612 u68 68),(R u63 Z1562 63),Z2630,Z3801⟩,⟨(R Z829 u72 72),(R Z1903 u97 97),(R u40 Z2876 40),Z3949⟩,⟨Z1129,Z2174,(R u125 (R Z3175 u93 93) 125),Z4075⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z4123,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,Z1217,Z2226,(R u63 Z3265 63)⟩,⟨(R Z510 u66 66),Z1410,Z2362,Z3616⟩,⟨(R Z669 u93 93),(R (R Z1657 u95 95) u128 128),Z2682,Z3848⟩,⟨Z960,(R u40 Z2013 40),(R u125 Z2956 125),Z3977⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4155,(R u1 Z212 1),(R u1 Z212 1)⟩,(R (R Z1282 u81 81) u93 93),Z2258,Z3324⟩,⟨Z541,Z1436,(R u63 Z2392 63),Z3703⟩,⟨Z724,Z1780,(R u125 Z2735 125),Z3880⟩,⟨(R u82 Z1011 82),Z2091,Z3001,Z4035⟩⟩,⟨⟨Z340,(R u82 Z1331 82),(R Z2299 u61 61),Z3463⟩,⟨Z562,Z1538,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3759⟩,⟨Z807,Z1866,Z2782,Z3931⟩,⟨(R u18 Z1094 18),(R u98 Z2145 98),Z3113,(R (R Z4059 u29 29) u93 93)⟩⟩,⟨⟨(R u65 Z437 65),(R Z1388 u95 95),Z2332,Z3540⟩,⟨(R Z617 u68 68),(R u63 Z1573 63),(R Z2643 u119 119),Z3808⟩,⟨(R u82 Z907 82),(R u40 (R u34 Z1917 34) 40),(R (R Z2907 u119 119) u128 128),Z3955⟩,⟨(R (R (R Z1154 u7 7) u24 24) u55 55),Z2192,(R Z3198 u61 61),Z4103⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4129,(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z1231 u72 72),Z2233,(R u63 Z3269 63)⟩,⟨Z517,Z1414,Z2369,Z3620⟩,⟨(R (R Z692 u6 6) u16 16),(R u98 Z1736 98),(R Z2696 u114 114),Z3860⟩,⟨(R Z964 u81 81),(R u40 (R u8 Z2021 8) 40),Z2965,Z4017⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4160,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u18 Z1293 18),Z2265,Z3333⟩,⟨Z545,Z1440,(R u63 Z2399 63),Z3719⟩,⟨(R (R Z748 u7 7) u16 16),Z1791,(R u125 Z2746 125),Z3884⟩,⟨Z1039,Z2102,Z3010,Z4041⟩⟩,⟨⟨Z344,Z1343,(R u125 Z2308 125),Z3488⟩,⟨Z575,Z1542,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3773⟩,⟨Z815,Z1881,Z2794,Z3937⟩,⟨(R u82 Z1109 82),(R u98 Z2154 98),(R (R Z3120 u123 123) u128 128),(R (R Z4063 u29 29) u93 93)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z1392 u95 95) u123 123),Z2337,Z3559⟩,⟨Z622,(R Z1628 u24 24),Z2647,Z3823⟩,⟨Z922,(R u98 Z1948 98),Z2912,Z3959⟩,⟨Z1161,(R Z2196 u59 59),(R u125 Z3208 125),Z4109⟩⟩⟩,⟨⟨⟨⟨(R u65 Z127 65),Z4135,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1235,Z2242,(R u63 Z3273 63)⟩,⟨Z521,Z1425,Z2375,Z3642⟩,⟨Z703,Z1763,Z2706,Z3866⟩,⟨(R u18 Z972 18),Z2065,Z2972,Z4025⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4164,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u18 Z1308 18),Z2269,Z3341⟩,⟨Z551,Z1500,(R Z2458 u16 16),Z3733⟩,⟨Z752,(R Z1796 u97 97),Z2757,Z3918⟩,⟨Z1065,(R Z2112 u97 97),Z3071,Z4047⟩⟩,⟨⟨(R Z348 u72 72),(R Z1363 u59 59),(R u125 Z2319 125),Z3496⟩,⟨Z598,(R Z1549 u93 93),(R (R Z2616 u55 55) u59 59),Z3789⟩,⟨(R Z824 u72 72),Z1893,(R Z2801 u114 114),Z3943⟩,⟨(R u82 Z1119 82),(R u98 Z2161 98),(R u127 (R u125 Z3153 125) 127),Z4069⟩⟩,⟨⟨Z455,Z1397,Z2343,Z3575⟩,⟨Z633,(R (R Z1632 u16 16) u24 24),Z2665,Z3829⟩,⟨Z935,Z1969,(R (R Z2935 u59 59) u61 61),(R (R Z3965 u29 29) u93 93)⟩,⟨(R Z1178 u119 119),Z2211,(R u125 Z3212 125),Z4113⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4120,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1212,(R (R Z2222 u111 111) u123 123),(R u63 Z3236 63)⟩,⟨Z491,Z1403,Z2357,Z3613⟩,⟨Z653,(R (R Z1654 u95 95) u128 128),Z2679,Z3840⟩,⟨Z950,(R (R (R Z2008 u104 104) u111 111) u119 119),Z2947,Z3972⟩⟩,⟨⟨⟨(R u8 (R u4 Z158 4) 8),Z4140,(R u8 (R u4 Z158 4) 8),(R u8 (R u4 Z158 4) 8)⟩,Z1264,Z2255,Z3319⟩,⟨Z530,Z1430,(R u63 Z2385 63),Z3684⟩,⟨Z721,Z1777,(R (R Z2726 u55 55) u61 61),Z3876⟩,⟨(R u82 Z1000 82),Z2083,Z2992,Z4032⟩⟩,⟨⟨(R (R Z294 u66 66) u72 72),(R u82 Z1325 82),Z2283,Z3458⟩,⟨Z558,Z1519,(R (R (R Z2486 u104 104) u111 111) u128 128),Z3741⟩,⟨(R (R Z776 u95 95) u111 111),(R (R Z1850 u68 68) u104 104),(R Z2776 u50 50),Z3928⟩,⟨Z1076,(R u34 Z2122 34),(R Z3096 u59 59),(R (R Z4054 u29 29) u93 93)⟩⟩,⟨⟨(R u1 Z423 1),Z1370,Z2329,Z3536⟩,⟨Z614,(R u63 Z1563 63),Z2636,Z3803⟩,⟨(R u18 Z894 18),Z1905,(R (R Z2881 u24 24) u55 55),Z3950⟩,⟨Z1140,Z2175,Z3177,Z4076⟩⟩⟩,⟨⟨⟨⟨Z88,Z4124,Z88,Z88⟩,Z1223,Z2227,(R u63 Z3266 63)⟩,⟨Z512,Z1411,Z2364,Z3617⟩,⟨(R Z670 u93 93),(R Z1658 u128 128),Z2690,Z3854⟩,⟨Z961,(R u40 (R u8 Z2015 8) 40),(R u125 Z2957 125),Z3978⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4156,(R u1 Z213 1),(R u1 Z213 1)⟩,(R (R Z1286 u81 81) u93 93),Z2259,Z3325⟩,⟨Z542,Z1437,(R u63 Z2394 63),Z3706⟩,⟨(R (R Z745 u7 7) u16 16),Z1781,Z2736,Z3881⟩,⟨(R Z1021 u68 68),Z2093,Z3003,Z4038⟩⟩,⟨⟨Z341,(R u82 Z1332 82),(R Z2300 u61 61),Z3464⟩,⟨Z565,Z1539,Z2525,Z3760⟩,⟨Z809,Z1867,Z2783,Z3934⟩,⟨(R (R Z1100 u6 6) u24 24),(R u98 Z2148 98),Z3117,(R (R Z4060 u29 29) u93 93)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z1389 u95 95) u123 123),Z2333,Z3542⟩,⟨Z618,Z1606,(R Z2644 u123 123),Z3809⟩,⟨(R u82 Z910 82),(R u98 Z1936 98),(R (R (R Z2909 u104 104) u119 119) u128 128),Z3956⟩,⟨(R (R Z1155 u7 7) u55 55),(R Z2193 u59 59),(R Z3199 u61 61),Z4104⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4130,(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z1232 u72 72),Z2235,(R u63 Z3270 63)⟩,⟨Z518,Z1421,Z2370,Z3632⟩,⟨(R Z694 u16 16),(R u98 Z1739 98),(R Z2697 u114 114),Z3861⟩,⟨(R Z966 u81 81),(R u40 (R u8 Z2027 8) 40),Z2966,(R (R Z4018 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4161,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u18 Z1297 18),Z2266,Z3335⟩,⟨Z546,Z1441,(R u63 Z2401 63),Z3721⟩,⟨(R (R Z749 u7 7) u16 16),Z1792,(R Z2749 u119 119),Z3885⟩,⟨(R (R Z1044 u17 17) u29 29),Z2103,(R Z3015 u114 114),Z4044⟩⟩,⟨⟨Z345,Z1344,Z2309,Z3489⟩,⟨Z581,Z1545,Z2594,Z3784⟩,⟨Z816,Z1882,Z2795,Z3938⟩,⟨(R u82 Z1113 82),(R u98 Z2157 98),(R (R Z3122 u123 123) u128 128),(R (R Z4064 u29 29) u93 93)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z1393 u95 95) u123 123),Z2338,Z3560⟩,⟨Z625,(R Z1629 u16 16),Z2652,Z3826⟩,⟨Z924,(R u98 Z1950 98),Z2922,Z3960⟩,⟨Z1167,Z2198,(R u125 Z3209 125),Z4110⟩⟩⟩,⟨⟨⟨⟨(R u65 Z128 65),Z4136,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1239,Z2250,(R u63 Z3274 63)⟩,⟨Z522,Z1426,Z2377,Z3644⟩,⟨Z716,Z1764,Z2719,Z3868⟩,⟨(R u18 Z985 18),Z2067,Z2977,Z4028⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4165,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z1316 82),Z2271,Z3434⟩,⟨Z554,Z1513,Z2474,Z3735⟩,⟨Z755,(R Z1798 u97 97),Z2761,Z3919⟩,⟨(R (R Z1070 u81 81) u93 93),(R Z2114 u97 97),Z3091,Z4048⟩⟩,⟨⟨(R Z349 u72 72),(R Z1364 u59 59),Z2320,Z3500⟩,⟨Z604,(R Z1550 u93 93),(R (R Z2619 u55 55) u59 59),Z3791⟩,⟨(R Z825 u72 72),Z1894,(R Z2802 u114 114),Z3944⟩,⟨(R u82 Z1120 82),(R u98 Z2163 98),(R u127 (R u125 Z3161 125) 127),Z4070⟩⟩,⟨⟨Z460,Z1399,Z2345,Z3577⟩,⟨(R Z639 u29 29),Z1643,(R (R Z2670 u36 36) u50 50),Z3830⟩,⟨Z936,(R (R Z1984 u7 7) u55 55),(R (R Z2938 u59 59) u61 61),Z3966⟩,⟨(R (R Z1179 u95 95) u119 119),(R (R Z2217 u111 111) u123 123),Z3221,Z4114⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4121,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1213,Z2223,(R u63 Z3246 63)⟩,⟨(R Z507 u66 66),Z1404,Z2358,Z3614⟩,⟨Z657,(R (R Z1655 u95 95) u128 128),Z2680,Z3841⟩,⟨Z951,(R (R (R Z2009 u104 104) u111 111) u119 119),Z2948,Z3975⟩⟩,⟨⟨⟨Z194,Z4153,Z194,Z194⟩,Z1265,Z2256,Z3321⟩,⟨Z531,Z1432,(R u63 Z2388 63),Z3686⟩,⟨Z722,Z1778,(R u125 Z2731 125),Z3877⟩,⟨(R u82 Z1007 82),(R Z2086 u33 33),Z2994,Z4033⟩⟩,⟨⟨(R (R Z295 u66 66) u72 72),(R u82 Z1328 82),Z2294,Z3460⟩,⟨Z559,Z1520,Z2488,Z3756⟩,⟨Z804,Z1852,(R Z2779 u50 50),Z3929⟩,⟨(R u18 Z1081 18),(R u34 Z2125 34),Z3111,(R (R Z4055 u29 29) u93 93)⟩⟩,⟨⟨(R u1 Z426 1),Z1375,Z2330,Z3538⟩,⟨(R Z615 u68 68),(R u63 Z1571 63),(R (R Z2641 u119 119) u123 123),Z3805⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u40 (R u34 Z1906 34) 40),Z2898,Z3951⟩,⟨(R (R Z1151 u24 24) u55 55),Z2181,Z3195,Z4077⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4127,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,Z1226,Z2229,(R u63 Z3267 63)⟩,⟨Z513,Z1412,Z2367,Z3618⟩,⟨Z671,(R (R (R u34 (R (R Z1729 u2 2) u33 33) 34) u36 36) u50 50),Z2691,Z3858⟩,⟨Z962,(R u40 Z2019 40),Z2958,Z3979⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4157,(R u65 Z221 65),(R u65 Z221 65)⟩,(R (R Z1287 u81 81) u93 93),Z2261,Z3327⟩,⟨Z543,Z1438,(R u63 Z2396 63),Z3716⟩,⟨(R (R Z746 u7 7) u16 16),Z1789,(R u125 Z2743 125),Z3882⟩,⟨Z1023,Z2094,Z3004,Z4039⟩⟩,⟨⟨Z342,Z1337,(R Z2302 u61 61),Z3465⟩,⟨Z569,Z1540,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3762⟩,⟨Z810,(R Z1875 u33 33),Z2789,Z3935⟩,⟨(R u82 Z1103 82),(R u98 Z2151 98),(R (R Z3118 u123 123) u128 128),(R (R Z4061 u29 29) u93 93)⟩⟩,⟨⟨(R u65 Z443 65),(R (R Z1390 u95 95) u123 123),Z2335,Z3543⟩,⟨Z619,Z1607,(R (R Z2645 u119 119) u123 123),Z3816⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u98 Z1937 98),(R (R (R Z2910 u104 104) u119 119) u128 128),Z3957⟩,⟨Z1156,(R Z2194 u59 59),(R Z3200 u61 61),Z4105⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z4131,(R u65 Z125 65),(R u65 Z125 65)⟩,(R Z1233 u72 72),Z2236,(R u63 Z3271 63)⟩,⟨Z519,Z1423,Z2371,Z3639⟩,⟨(R (R Z695 u6 6) u16 16),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R Z2699 u114 114),Z3862⟩,⟨(R Z967 u81 81),(R u40 (R u8 Z2031 8) 40),Z2968,Z4022⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4162,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u18 Z1299 18),Z2267,Z3337⟩,⟨Z548,Z1444,(R u63 Z2402 63),Z3722⟩,⟨(R Z750 u7 7),(R Z1794 u97 97),Z2753,Z3886⟩,⟨Z1052,Z2106,(R Z3016 u114 114),Z4045⟩⟩,⟨⟨Z346,Z1349,(R u125 Z2310 125),Z3493⟩,⟨(R Z588 u16 16),Z1546,Z2604,Z3786⟩,⟨Z819,Z1887,Z2799,Z3939⟩,⟨(R u82 Z1114 82),(R u98 Z2158 98),(R u127 (R u125 Z3151 125) 127),Z4067⟩⟩,⟨⟨(R u65 Z450 65),Z1394,Z2339,Z3561⟩,⟨Z627,(R (R Z1630 u16 16) u24 24),Z2654,Z3827⟩,⟨Z926,(R Z1955 u104 104),(R (R Z2933 u59 59) u61 61),Z3963⟩,⟨(R Z1176 u95 95),Z2200,(R u125 Z3210 125),Z4111⟩⟩⟩,⟨⟨⟨⟨(R u65 Z129 65),Z4137,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1251,Z2252,Z3290⟩,⟨Z524,Z1427,Z2378,Z3661⟩,⟨Z718,Z1766,(R (R Z2721 u55 55) u61 61),Z3873⟩,⟨(R u18 (R u4 Z986 4) 18),Z2076,Z2978,Z4029⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4166,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z1319 82),Z2273,Z3439⟩,⟨Z555,Z1514,(R (R (R Z2482 u104 104) u111 111) u128 128),Z3737⟩,⟨(R (R Z773 u95 95) u111 111),(R u98 Z1827 98),Z2762,Z3923⟩,⟨(R (R Z1071 u81 81) u93 93),(R Z2115 u97 97),(R Z3092 u59 59),Z4049⟩⟩,⟨⟨Z406,(R Z1366 u59 59),(R u125 Z2321 125),Z3517⟩,⟨Z607,(R Z1551 u93 93),(R (R Z2620 u55 55) u59 59),Z3792⟩,⟨(R Z827 u72 72),(R Z1900 u97 97),(R Z2804 u114 114),(R (R Z3945 u29 29) u93 93)⟩,⟨(R u82 Z1121 82),Z2170,(R u127 (R u125 Z3162 125) 127),Z4073⟩⟩,⟨⟨Z471,Z1400,Z2348,Z3578⟩,⟨Z645,Z1644,(R (R Z2671 u36 36) u50 50),Z3833⟩,⟨Z937,Z1997,(R u125 Z2943 125),Z3969⟩,⟨(R (R Z1180 u95 95) u119 119),(R Z2218 u111 111),Z3222,Z4115⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
